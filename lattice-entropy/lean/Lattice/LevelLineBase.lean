module

public import Lattice.LevelBounds
public import Lattice.LevelVolumeBase
public import Lattice.WarmMomentThermal

/-!
# Estimates transverse to an energy band
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical Pointwise ContDiff
open Lattice.Crystal
open Lattice.LevelBand
open scoped ENNReal RealInnerProductSpace
open Lattice.LevelDefs Continuum.ThresholdBand Continuum.ThresholdChart
open Continuum.SinhWindow (Surface)
namespace Lattice.LevelLineBase

variable {d : Type*} [Fintype d] {f : E d → ℝ} {ε : ℝ}
  {H : E d × ℝ → E d × ℝ}

theorem turn_le (y : EuclideanSpace ℝ d) : ‖Angular.turn y‖ ≤ ‖y‖ := by
  have h : ‖y.ofLp‖ ≤ ‖y‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun i => PiLp.norm_apply_le y i)
  have a : 1 ≤ 2*Real.pi := by linarith [Real.two_le_pi]
  rw [Angular.turn,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ a)).trans h

theorem in_band (h : Swap f ε H) (x : carrier f ε) {s : ℝ} (hs : |s| < ε) :
    (x.val,s) ∈ band f (2*ε) := by
  have u : ε < 2*ε := by linarith [h.positive]
  exact ⟨x.property.2.trans u, hs.trans u⟩

theorem coordinate (h : Swap f ε H) (x : carrier f ε) :
    Measurable (point H x) := by
  have w : Continuous (Angular.wrap : E d → UnitAddTorus d) :=
    continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)
  have c : ContinuousOn (fun s : ℝ => Angular.wrap (H (x.val,s)).1) {s | |s| < ε} :=
    fun s hs => (w.continuousAt.comp (((h.smooth _ (in_band h x hs)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).fst)).continuousWithinAt
  exact c.measurable_piecewise (continuousOn_const (c:=0))
    (measurableSet_lt (continuous_abs.measurable) measurable_const)

theorem measurable (h : Swap f ε H) (v : carrier f ε → ℝ) (x : carrier f ε) :
    Measurable (jac H v x) := by
  have c : ContinuousOn (fun s : ℝ => jacobian H (x.val,s)/(jacobian H (x.val,0)*v x))
      {s | |s| < ε} :=
    fun s hs => (((LevelBounds.jacobian_continuousAt h (in_band h x hs)).comp
      (continuousAt_const.prodMk continuousAt_id)).div_const _).continuousWithinAt
  exact c.measurable_piecewise (continuousOn_const (c:=0))
    (measurableSet_lt (continuous_abs.measurable) measurable_const)

omit [Fintype d] in
theorem support {v : carrier f ε → ℝ} {x : carrier f ε} {s : ℝ}
    (z : jac H v x s ≠ 0) : |s| < ε := by
  by_contra hn
  exact z (ite_eq_right hn)

theorem level {g : UnitAddTorus d → ℝ} (h : Swap (g ∘ Angular.wrap) ε H)
    (v : carrier (g ∘ Angular.wrap) ε → ℝ)
    (x : carrier (g ∘ Angular.wrap) ε) (s : ℝ) (z : jac H v x s ≠ 0) :
    g (point H x s) = s := by
  unfold LevelDefs.point
  rw [ite_eq_left (support z)]
  exact h.first _ (in_band h x (support z))

theorem scalar {A V j j₀ v s : ℝ} (a : 2 ≤ A)
    (jpos : 0 < j₀) (vpos : 0 < v) (vle : v⁻¹ ≤ V)
    (lo : 1 ≤ A*j₀) (lip : |j-j₀| ≤ A*|s|) :
    |j/(j₀*v)-v⁻¹| ≤ A*A*V*|s| ∧ |j/(j₀*v)| ≤ (A*A*V*|s|)+V := by
  have ia : j₀⁻¹ ≤ A := (inv_le_iff_one_le_mul₀ jpos).2 lo
  have ca : 0 ≤ A := le_trans (by norm_num) a
  have t : |j/(j₀*v)-v⁻¹| ≤ A*A*V*|s| := by
    calc
      _ = |(j-j₀)*j₀⁻¹*v⁻¹| := by congr 1; field_simp
      _ = |j-j₀| *j₀⁻¹*v⁻¹ := by
        rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr jpos),abs_of_pos (inv_pos.mpr vpos)]
      _ ≤ (A*|s|)*A*V := by gcongr
      _ = _ := by ring
  exact ⟨t, (abs_sub_abs_le_abs_sub (j/(j₀*v)) v⁻¹ |>.trans t |>
    fun L => by rw [abs_of_pos (inv_pos.mpr vpos)] at L; linarith)⟩

theorem jac_estimate (h : Swap f ε H) (hf : Continuous f)
    (v : carrier f ε → ℝ) (pv : ∀ x, 0 < v x) {A V : ℝ}
    (a : 2 ≤ A) (b : 2 ≤ V) (bound : ∀ x, (v x)⁻¹ ≤ V)
    (change : ∀ x : carrier f ε, ∀ s : ℝ, |s| ≤ ε →
      |jacobian H (x.val,s) - jacobian H (x.val,0)| ≤ A*|s| ∧ 1 ≤ A*jacobian H (x.val,0))
    {K : ℝ} (k : A*A*V ≤ K) (k' : A*A*V*ε + V ≤ K) (ko : V/ε ≤ K)
    (x : carrier f ε) (s : ℝ) :
    |jac H v x s| ≤ K ∧ |jac H v x s - (v x)⁻¹| ≤ K*|s| := by
  have ep := h.positive
  have ap : 0 < A := by linarith
  have vp : 0 < V := by linarith
  have kp : 0 ≤ K := le_trans (by positivity) k
  by_cases t : |s| < ε
  · obtain ⟨lip,lo⟩ := change x s t.le
    have jp := LevelBounds.jacobian_pos h hf (in_band h x (s:=0) (by simpa using ep))
    obtain ⟨var,up⟩ := scalar a jp (pv x) (bound x) lo lip
    unfold jac
    rw [ite_eq_left t]
    exact ⟨up.trans (le_trans (by gcongr) k'),var.trans (by gcongr)⟩
  · unfold jac
    rw [ite_eq_right t,abs_zero,zero_sub,abs_neg,abs_of_pos (inv_pos.mpr (pv x))]
    exact ⟨kp,(bound x).trans (((div_le_iff₀ ep).1 ko).trans
      (mul_le_mul_of_nonneg_left (le_of_not_gt t) kp))⟩

end Lattice.LevelLineBase
