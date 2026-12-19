module

public import Lattice.Momentum

/-!
# Two terms uniform in the shift of a convex sample

The relative crossing estimate costs at most O(log R/R), which fits
inside the error in the two-term expansion for the mean. Neither the
logarithmic coefficient nor the area coefficient depends on the shift.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Pointwise ComplexConjugate RealInnerProductSpace
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
open Lattice.Rescale Lattice.ConvexSample Continuum.Dilation Continuum.Cosine
open Continuum.SpectralBody Continuum.ScaleSpectrum Continuum.CosineLaw
open Lattice.Atoms Lattice.Angular Lattice.Wrapped Lattice.Momentum
namespace Lattice.UniformVariance

def allowance (A B C : ℝ) := 2*|A|+|B|+C

theorem growth {A B C R y : ℝ} (c : 0 ≤ C) (p : 1 ≤ R)
    (h : |y-(A*log R+B)| ≤ C / R^(1/3:ℝ)) :
    y ≤ allowance A B C * R^(2/3:ℝ) := by
  have u := zero_lt_one.trans_le p
  have a := Real.one_le_rpow p (by norm_num : (0:ℝ) ≤ 2/3)
  have l := log_le_sub_one_of_pos (by positivity : 0 < R^(2/3:ℝ))
  rw [Real.log_rpow u] at l
  have t : |log R| ≤ 2*R^(2/3:ℝ) := by rw [abs_of_nonneg (log_nonneg p)]; linarith
  have z := (le_abs_self _).trans (h.trans (div_le_self c
    (Real.one_le_rpow p (by norm_num : (0:ℝ) ≤ 1/3))))
  have k := (le_abs_self _).trans ((abs_mul A (log R)).le.trans
    (mul_le_mul_of_nonneg_left t (abs_nonneg A)))
  have w := (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg B) a)
  unfold allowance
  linarith only [z,k,w,le_mul_of_one_le_right c a]

theorem transfer {A B C R x y K : ℝ} (c : 0 ≤ C) (p : 1 ≤ R) (k : 0 ≤ K)
    (h : |y-(A*log R+B)| ≤ C / R^(1/3:ℝ)) (e : |x-y| ≤ K / R * y) :
    |x-(A*log R+B)| ≤ (K*allowance A B C+C) / R^(1/3:ℝ) := by
  have u := zero_lt_one.trans_le p
  have j := e.trans (mul_le_mul_of_nonneg_left (growth c p h) (by positivity))
  have q : K / R * (allowance A B C * R^(2/3:ℝ)) =
      K*allowance A B C / R^(1/3:ℝ) := by
    rw [eq_div_iff (by positivity),mul_assoc, mul_assoc,← rpow_add u,
      show (2/3:ℝ)+1/3=1 by norm_num,rpow_one]
    field_simp
  rw [q] at j
  rw [add_div]
  exact (abs_sub_le _ y _).trans (add_le_add j h)

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {a : UnitAddTorus d → ℝ}
variable (cv : Convex ℝ D) (op : IsOpen D) (bnd : Bornology.IsBounded D) (ne : D.Nonempty)
include cv op ne

theorem averaged (ha : Occupation a) {K : ℝ} (q : Profile (spectrum a) K) :
    ∃ A B C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      |areaInv d R * Surface.average a (sites bnd R) - (A*log R+B)| ≤ C / R^(1/3:ℝ) := by
  let _ := Atoms.finite ha
  have h : volume (region D) < ⊤ := (size op.measurableSet).trans_lt bnd.measure_lt_top
  let _ := spectral (Atoms.opened op).measurableSet h
  obtain ⟨_,k⟩ := Continuum.ConvexSpectrum.profile (Atoms.convex cv) (Atoms.opened op) h (Atoms.nonempty ne)
  obtain ⟨A,B,C,c,w⟩ := Continuum.CosineLaw.expansion q k
  refine ⟨A,B,C,c,fun R p => ?_⟩
  rw [average_eq op bnd ha (zero_lt_one.trans_le p)]
  exact w R p

theorem uniform (ha : Occupation a) {A B C : ℝ} (c : 0 ≤ C)
    (w : ∀ R : ℝ, 1 ≤ R →
      |areaInv d R * Surface.average a (sites bnd R) - (A*log R+B)| ≤ C / R^(1/3:ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ R : ℝ in atTop, ∀ θ ∈ unitCell,
      |areaInv d R * excess a (sites bnd R θ) - (A*log R+B)| ≤ M / R^(1/3:ℝ) := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨b,p,ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  let M := 2^Fintype.card d / b
  have l : 0 < M := by unfold M; positivity
  refine ⟨M*allowance A B C+C,by unfold allowance; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_id.atTop_mul_const p).eventually_gt_atTop 1] with R u g
  intro θ ht
  have v := zero_lt_one.trans_le u
  have e := Relative.variance_error (cv.smul R) (op.smul₀ v.ne') (bnd.smul₀ R)
    (u := (R*b)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ g)
    (c := R • x) (by rw [inv_inv]; exact scale_ball v ball)
    ht (sampled bnd R) ha
  apply transfer c u l.le (w R u)
  have j : 0 < areaInv d R := by unfold areaInv; positivity
  rw [← mul_sub,abs_mul,abs_of_pos j]
  refine (mul_le_mul_of_nonneg_left e j.le).trans (le_of_eq ?_)
  unfold M
  field_simp

theorem expansion (ha : Occupation a) {K : ℝ} (q : Profile (spectrum a) K) :
    ∃ A B C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ θ ∈ unitCell,
      |areaInv d R * excess a (sites bnd R θ) - (A*log R+B)| ≤ C / R^(1/3:ℝ) := by
  obtain ⟨A,B,C,c,w⟩ := averaged cv op bnd ne ha q
  exact ⟨A,B,uniform cv op bnd ne ha c w⟩

theorem projection {S : Set (UnitAddTorus d)} (m : MeasurableSet S) {K : ℝ}
    (q : Profile (atoms S) K) :
    ∃ A B C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ θ ∈ unitCell,
      |areaInv d R * varianceTrace (coeff (filled S)) (sites bnd R θ) - (A*log R+B)| ≤
        C / R^(1/3:ℝ) := by
  have e (s : Finset (d → ℤ)) : excess (filled S) s = varianceTrace (coeff (filled S)) s := by
    rw [excess,variance (sea m),zero_variance m]
  simpa only [e] using expansion cv op bnd ne (sea m) q

theorem convex {Γ : Set (d → ℝ)} {b : d → ℝ} {r : ℝ} (h : Interior b Γ r) (t : 0 < r)
    (cg : Convex ℝ Γ) (og : IsOpen Γ) (fin : volume Γ < ⊤) (ng : Γ.Nonempty) :
    ∃ A B C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ θ ∈ unitCell,
      |areaInv d R * varianceTrace (coeff (filled (block b Γ))) (sites bnd R θ) -
        (A*log R+B)| ≤ C / R^(1/3:ℝ) := by
  obtain ⟨_,k⟩ := Momentum.profile h t cg og fin ng
  exact projection cv op bnd ne (Wrapped.measurable b og.measurableSet) k

omit cv op ne in
theorem periodic_lower {Γ : Set (d → ℝ)} {b : d → ℝ} {r : ℝ} (h : Interior b Γ r) (t : 0 < r)
    (og : IsOpen Γ) (bg : Bornology.IsBounded Γ) (ng : Γ.Nonempty) :
    ∃ K, Continuum.FirstMoment.lower (atoms (block b Γ)) K (min r 1) := by
  obtain ⟨K,k,_,z⟩ := Continuum.PositiveLoss.coercive (Atoms.opened og) (Atoms.bounded bg)
    (Atoms.nonempty ng)
  let c := (2*π)⁻¹
  have p : 0 < c := by unfold c; positivity
  have q : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith [two_le_pi])
  refine ⟨K/c,by positivity,by positivity,fun x w => ?_⟩
  have i := le_min_iff.mp w
  rw [comparison h t og.measurableSet bg.measure_lt_top x i.1,div_mul_eq_mul_div,le_div_iff₀ p,
    mul_comm ‖x‖,← norm_smul_of_nonneg p.le]
  exact z _ (by rw [norm_smul_of_nonneg p.le]
                exact (mul_le_of_le_one_left (norm_nonneg _) q).trans i.2)

theorem positive [Nonempty d] {Γ : Set (d → ℝ)} {b : d → ℝ} {r : ℝ} (h : Interior b Γ r)
    (t : 0 < r) (cg : Convex ℝ Γ) (og : IsOpen Γ) (bg : Bornology.IsBounded Γ) (ng : Γ.Nonempty) :
    ∃ A B C : ℝ, 0 < A ∧ 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ θ ∈ unitCell,
      |areaInv d R * varianceTrace (coeff (filled (block b Γ))) (sites bnd R θ) -
        (A*log R+B)| ≤ C / R^(1/3:ℝ) := by
  let S := block b Γ
  let m := Wrapped.measurable b og.measurableSet
  let _ : IsFiniteMeasure (atoms S) := Atoms.finite (sea m)
  have f : volume (region D) < ⊤ := (size op.measurableSet).trans_lt bnd.measure_lt_top
  let _ := spectral (Atoms.opened op).measurableSet f
  obtain ⟨_,k⟩ := Momentum.profile h t cg og bg.measure_lt_top ng
  obtain ⟨_,l⟩ := Continuum.ConvexSpectrum.profile (Atoms.convex cv) (Atoms.opened op) f (Atoms.nonempty ne)
  obtain ⟨A,B,C,c,w⟩ := Continuum.CosineLaw.expansion k l
  obtain ⟨_,x⟩ := periodic_lower h t og bg ng
  obtain ⟨_,y⟩ := Continuum.PositiveLoss.coercive (Atoms.opened op) (Atoms.bounded bnd) (Atoms.nonempty ne)
  have z := Continuum.FirstMoment.strict y x c w
  obtain ⟨M,p,u⟩ := uniform cv op bnd ne (sea m) c (A := A) (B := B) (fun R q => by
    rw [average_eq op bnd (sea m) (zero_lt_one.trans_le q)]
    exact w R q)
  refine ⟨A,B,M,z,p,?_⟩
  have e (s : Finset (d → ℤ)) : excess (filled S) s = varianceTrace (coeff (filled S)) s := by
    rw [excess,variance (sea m),zero_variance m]
  simpa only [S,e] using u

end Lattice.UniformVariance
