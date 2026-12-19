module

public import Lattice.ColdSymbol
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Refinement into one smaller period cell

Only one scaled copy of the original occupation is retained. The
coefficient formula is a change of variables in Lebesgue measure,
and therefore has exactly the factor N to the negative dimension.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus
open scoped Classical Lattice.Symbol Pointwise
open Lattice.Symbol
namespace Lattice.ColdSymbol

variable {d : Type*} [Fintype d]

def origin (b : d → ℝ) (N : ℕ) : d → ℝ := (N:ℝ)⁻¹ • b

def fineCell (b : d → ℝ) (N : ℕ) : Set (d → ℝ) :=
  {x | (N:ℝ) • x ∈ Wrapped.cell b}

def refine (b : d → ℝ) (N : ℕ) (u : UnitAddTorus d → ℝ) (t : UnitAddTorus d) : ℝ :=
  let x := Wrapped.lift (origin b N) t
  if x ∈ fineCell b N then u (Angular.wrap ((N:ℝ) • x)) else 0

omit [Fintype d] in
theorem wrap_measurable : Measurable (Angular.wrap (d := d)) :=
  Measurable.of_eval fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i)

theorem fineCell_measurable (b : d → ℝ) (N : ℕ) : MeasurableSet (fineCell b N) :=
  (ColdCutoff.cell_measurable b).preimage
    (show Measurable (fun x : d → ℝ => (N:ℝ) • x) by fun_prop)

omit [Fintype d] in
theorem fineCell_scaled (b : d → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    fineCell b N = (N:ℝ)⁻¹ • Wrapped.cell b := by
  have p : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < N))
  ext x
  constructor
  · intro hx
    exact ⟨(N:ℝ) • x,hx,by
      change (N:ℝ)⁻¹ • ((N:ℝ) • x) = x
      rw [smul_smul,inv_mul_cancel₀ p,one_smul]⟩
  · rintro ⟨y,hy,rfl⟩
    change (N:ℝ) • ((N:ℝ)⁻¹ • y) ∈ Wrapped.cell b
    rwa [smul_smul,mul_inv_cancel₀ p,one_smul]

omit [Fintype d] in
theorem fineCell_expanded (b : d → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (N:ℝ) • fineCell b N = Wrapped.cell b := by
  rw [fineCell_scaled b hN,smul_smul,mul_inv_cancel₀ (by exact_mod_cast (Nat.ne_of_gt
    (by omega : 0 < N))),one_smul]

omit [Fintype d] in
theorem fineCell_subset (b : d → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    fineCell b N ⊆ Wrapped.cell (origin b N) := by
  intro x hx i
  have p : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have one : (1:ℝ) ≤ N := by exact_mod_cast hN
  have e := hx i
  change b i < (N:ℝ)*x i ∧ (N:ℝ)*x i ≤ b i+1 at e
  change (N:ℝ)⁻¹*b i < x i ∧ x i ≤ (N:ℝ)⁻¹*b i+1
  rw [← div_eq_inv_mul]
  refine ⟨(div_lt_iff₀ p).mpr (by linarith [e.1]),?_⟩
  calc
    x i ≤ (b i+1)/(N:ℝ) := (le_div_iff₀ p).mpr (by linarith [e.2])
    _ = b i/(N:ℝ)+1/(N:ℝ) := add_div _ _ _
    _ ≤ _ := by linarith [(div_le_one p).mpr one]

theorem refine_occupation (b : d → ℝ) (N : ℕ) {u : UnitAddTorus d → ℝ}
    (hu : Occupation u) : Occupation (refine b N u) := by
  let x := Wrapped.lift (origin b N)
  have m : Measurable x := measurable_subtype_coe.comp (measurableEquivPiIoc (origin b N)).measurable
  have a : MeasurableSet (x ⁻¹' fineCell b N) := (fineCell_measurable b N).preimage m
  refine ⟨?_,fun t => ?_⟩
  · have s : Measurable (fun t => (N:ℝ) • x t) := by
      convert m.const_smul (N:ℝ) using 1
    exact (hu.meas.comp (wrap_measurable.comp s)).piecewise
      a measurable_const
  · change (if x t ∈ fineCell b N then u (Angular.wrap ((N:ℝ) • x t)) else 0) ∈ Icc 0 1
    split
    · exact hu.bounds _
    · exact ⟨le_rfl,zero_le_one⟩

omit [Fintype d] in
theorem vec_neg (h : d → ℤ) : Atoms.vec (-h) = -Atoms.vec h := by
  apply WithLp.ofLp_injective
  funext i
  change ((-(h i):ℤ):ℝ) = -(h i:ℝ)
  push_cast
  rfl

theorem phase_cancel (a : ℝ) (p : a ≠ 0) (h : ColdCutoff.Eucl d) (x : d → ℝ) :
    ColdCutoff.phase (a⁻¹ • h) (WithLp.toLp 2 (a • x)) =
      ColdCutoff.phase h (WithLp.toLp 2 x) := by
  change ColdCutoff.phase (a⁻¹ • h) (a • WithLp.toLp 2 x) = _
  unfold ColdCutoff.phase
  rw [real_inner_smul_left,real_inner_smul_right,mul_inv_cancel_left₀ p]

theorem refine_coeff (b : d → ℝ) (N : ℕ) (u : UnitAddTorus d → ℝ)
    (_hu : Occupation u) (hN : 1 ≤ N) (k : ℕ) (hk : 1 ≤ k) (h : d → ℤ) :
    coeff (fun t => (refine b N u t)^k) h =
      (1/(N:ℝ)^(Fintype.card d) : ℝ) •
        ∫ t : UnitAddTorus d, (u t^k : ℂ) *
          ColdCutoff.phase ((N:ℝ)⁻¹ • Atoms.vec h) (WithLp.toLp 2 (Wrapped.lift b t)) := by
  have p : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let f := fun y : d → ℝ => (u (Angular.wrap y)^k : ℂ) *
    ColdCutoff.phase ((N:ℝ)⁻¹ • Atoms.vec h) (WithLp.toLp 2 y)
  rw [coeff,mFourierCoeff_eq_integral _ _ (origin b N)]
  simp only [Complex.ofReal_pow]
  change (∫ x in Wrapped.cell (origin b N), mFourier (-h) (Angular.wrap x) •
      (refine b N u (Angular.wrap x)^k:ℂ)) = _
  have E : (∫ x in Wrapped.cell (origin b N), mFourier (-h) (Angular.wrap x) •
        (refine b N u (Angular.wrap x)^k:ℂ)) =
      ∫ x in Wrapped.cell (origin b N), (fineCell b N).indicator (fun x => f ((N:ℝ) • x)) x := by
    apply setIntegral_congr_fun (ColdCutoff.cell_measurable _)
    intro x hx
    change mFourier (-h) (Angular.wrap x) • (refine b N u (Angular.wrap x)^k:ℂ) =
      (fineCell b N).indicator (fun x => f ((N:ℝ) • x)) x
    rw [ColdCutoff.character,vec_neg,neg_neg,refine,Wrapped.inverse hx]
    by_cases z : x ∈ fineCell b N
    · rw [ite_eq_left z,indicator_of_mem z]
      simp only [f,phase_cancel (N:ℝ) p.ne',smul_eq_mul]
      ring
    · rw [ite_eq_right z,indicator_of_notMem z]
      simp [zero_pow (by omega : k ≠ 0)]
  rw [E,integral_indicator (fineCell_measurable b N),
    Measure.restrict_restrict (fineCell_measurable b N),
    inter_eq_left.mpr (fineCell_subset b hN),
    Measure.setIntegral_comp_smul_of_pos volume f _ p,
    fineCell_expanded b hN,Module.finrank_pi,one_div]
  congr 1
  rw [integral_preimage _ b]
  apply setIntegral_congr_fun (ColdCutoff.cell_measurable b)
  intro y hy
  change f y = (u (Angular.wrap y)^k:ℂ) *
    ColdCutoff.phase ((N:ℝ)⁻¹ • Atoms.vec h) (WithLp.toLp 2 (Wrapped.lift b (Angular.wrap y)))
  rw [Wrapped.inverse hy]

#print axioms refine_occupation
#print axioms refine_coeff

end Lattice.ColdSymbol
