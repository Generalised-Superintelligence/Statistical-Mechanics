module

public import Lattice.PulseScaling
public import Lattice.CoolLaw

/-!
# Uniform thermal mass and a quadratic bound for translated energies
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open scoped Classical ContDiff
open Lattice.PulseKernel (edge jump value remainder)
open Lattice.Pulse (decay)
open Lattice.PulseBounds (Model)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.PulseLine (phi mass mass_nonneg)
open Lattice.PulseIntegral (total density majorant dominate)
open scoped RealInnerProductSpace Lattice.Symbol Lattice.Angular ENNReal
open UnitAddTorus
open Lattice.LevelChart (Coordinates lift)
open Lattice.ThresholdVariance (shift)
open Continuum.ThresholdBand (slope Chart)
open Continuum.Directions (Sphere)
namespace Lattice.PulseBand

variable {F G : ℝ → ℝ → ℝ} {x s w q K α : ℝ}
variable {d : Type*} [Fintype d] {g : UnitAddTorus d → ℝ}
  {v : EuclideanSpace ℝ d} {T M : ℝ}

def sample (g : UnitAddTorus d → ℝ) (F : ℝ → ℝ → ℝ) (T : ℝ)
    (v : EuclideanSpace ℝ d) (z : UnitAddTorus d) :=
  F (g z / T) (shift g (T • v) z / T)

def scaled (g : UnitAddTorus d → ℝ) (F : ℝ → ℝ → ℝ) (T : ℝ)
    (v : EuclideanSpace ℝ d) := (∫ z, sample g F T v z) / T

theorem translate (hg : ContDiff ℝ ∞ (lift g)) :
    ∃ M : ℝ, 2 ≤ M ∧ ∀ y z, |g z - shift g y z| ≤ M*‖y‖ := by
  obtain ⟨M,m,l,_,_⟩ := LevelTaylor.estimates hg (LevelChart.periodic g)
  refine ⟨M,m,fun y z => ?_⟩
  obtain ⟨x,rfl⟩ : ∃ x, Angular.wrap x = z :=
    ⟨Wrapped.lift 0 z,(measurableEquivPiIoc (0:d→ℝ)).symm_apply_apply z⟩
  rw [abs_sub_comm]
  exact (l x (Angular.turn y)).trans (mul_le_mul_of_nonneg_left
    (LevelLineBase.turn_le y) (by linarith))

theorem delta (ht : 0 < T) (l : ∀ y z, |g z - shift g y z| ≤ M*‖y‖)
    (v : EuclideanSpace ℝ d) (z : UnitAddTorus d) :
    |g z/T - shift g (T • v) z/T| ≤ M*‖v‖ := by
  rw [← sub_div,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  apply (l _ _).trans_eq
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  ring

theorem tails (h : Model F 0 q K) (s t : ℝ) :
    |F s t| ≤ K*(decay q s+decay q t) := by simpa using h.large s t

theorem bounded (h : Model F 0 q K) (s t : ℝ) : |F s t| ≤ 2*K := by
  exact (tails h s t).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (Pulse.le_one h.pos.le s) (Pulse.le_one h.pos.le t)) h.nonneg).trans_eq (by ring))

omit [Fintype d] in
theorem measurable (mg : Measurable g) (h : Model F 0 q K) (T : ℝ) (v : EuclideanSpace ℝ d) :
    Measurable (sample g F T v) :=
  h.cont.measurable.comp ((mg.div_const T).prodMk
    ((mg.comp (measurable_id.add_const _)).div_const T))

theorem integrable (mg : Measurable g) (h : Model F 0 q K) (T : ℝ) (v : EuclideanSpace ℝ d) :
    Integrable (sample g F T v) :=
  (integrable_const (2*K)).mono' (measurable mg h T v).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs];exact bounded h _ _)

def price (a : Coordinates g) (q : ℝ) := LevelCooling.constant a.haarChart / q

theorem price_nonneg (a : Coordinates g) (p : 0 < q) : 0 ≤ price a q :=
  div_nonneg (LevelCooling.constant_nonneg _ a.lower) p.le

theorem tail (p : 0 < q) (ht : 0 < T) (s : ℝ) :
    decay q (s/T) = LevelCooling.tail (T/q) s := by
  rw [decay,LevelCooling.tail,abs_div,abs_of_pos ht]
  congr 1
  field_simp

theorem volume_bound (a : Coordinates g) (p : 0 < q) (ht : 0 < T) :
    Integrable (fun z => decay q (g z/T)) ∧
    (∫ z, decay q (g z/T)) ≤ price a q*T := by
  simp_rw [tail p ht]
  exact ⟨LevelCooling.tail_on_torus_integrable a.haarChart (div_pos ht p),
    (LevelCooling.tail_volume a.haarChart a.lower (div_pos ht p)).trans_eq (by unfold price;ring)⟩

theorem uniform (a : Coordinates g) (h : Model F 0 q K) (ht : 0 < T) (v : EuclideanSpace ℝ d) :
    |scaled g F T v| ≤ 2*K*price a q := by
  obtain ⟨i,j⟩ := volume_bound a h.pos ht
  let r := Angular.rotate (T • v)
  rw [scaled,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (integrable a.haarChart.regular h T v).abs ((i.add (i.comp_add_right r)).const_mul K)
    (fun _ => tails h _ _)).trans ?_)
  let f := fun z => decay q (g z/T)
  change (∫ z, K*(f z+f (z+r))) ≤ _
  rw [integral_const_mul,integral_add i (i.comp_add_right r),integral_add_right_eq_self f r]
  exact (mul_le_mul_of_nonneg_left (add_le_add j j) h.nonneg).trans_eq (by ring)

theorem quadratic (a : Coordinates g) (h : Model F 0 q K) (ht : 0 < T)
    (l : ∀ y z, |g z - shift g y z| ≤ M*‖y‖) (m : M*‖v‖ ≤ 1) :
    |scaled g F T v| ≤ K*price a q*(M*‖v‖)^2 := by
  obtain ⟨i,j⟩ := volume_bound a h.pos ht
  rw [scaled,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (integrable a.haarChart.regular h T v).abs ((i.const_mul K).mul_const ((M*‖v‖)^2))
    ?_).trans ?_)
  · intro z
    have d := delta ht l v z
    exact (h.small _ _ (d.trans m)).trans (mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_left₀ (abs_nonneg _) d 2)
      (mul_nonneg h.nonneg (Pulse.positive ..).le))
  · rw [integral_mul_const,integral_const_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left j h.nonneg)
      (sq_nonneg _)).trans_eq (by ring)

end Lattice.PulseBand
