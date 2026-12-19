module

public import Lattice.ColdCutoffSeries
public import Lattice.FejerSymbolL2

/-!
# Smoothed occupations and the convergent factors

A smooth padding is one on the unperturbed sea and zero near the edge
of the period cell. Positive Fejér averaging and powers preserve
the occupation bounds. Each factor converges to the original sea in
the torus Hilbert space.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus
open scoped Classical Lattice.Symbol
open Lattice.Symbol
namespace Lattice.ColdSymbol

variable {d : Type*} [Fintype d]

def padding (b : d → ℝ) {r : ℝ} (p : 0 < r) (t : UnitAddTorus d) : ℝ :=
  ColdCutoff.cutoff b p (Wrapped.lift b t)

def smoothed (b : d → ℝ) {r : ℝ} (p : 0 < r) (a : UnitAddTorus d → ℝ) (j : ℕ)
    (t : UnitAddTorus d) : ℝ :=
  (padding b p t)^2 * FejerSymbol.approx a j t

def factor (b : d → ℝ) {r : ℝ} (p : 0 < r) (a : UnitAddTorus d → ℝ) (j k : ℕ)
    (t : UnitAddTorus d) : ℝ :=
  (padding b p t)^(2*(k-1)) * (FejerSymbol.approx a j t)^k

theorem padding_occupation (b : d → ℝ) {r : ℝ} (p : 0 < r) :
    Occupation (padding b p) := by
  refine ⟨?_,fun t => ColdCutoff.cutoff_range b p _⟩
  exact (ColdCutoff.cutoff_smooth b p).continuous.measurable.comp
    (measurable_subtype_coe.comp (measurableEquivPiIoc b).measurable)

omit [Fintype d] in
theorem occupation_mul {a c : UnitAddTorus d → ℝ}
    (ha : Occupation a) (hc : Occupation c) : Occupation (fun t => a t*c t) := by
  refine ⟨ha.meas.mul hc.meas,fun t => ⟨mul_nonneg (ha.bounds t).1 (hc.bounds t).1,?_⟩⟩
  have a := mul_le_mul (ha.bounds t).2 (hc.bounds t).2 (hc.bounds t).1 zero_le_one
  simpa only [one_mul] using a

omit [Fintype d] in
theorem occupation_pow {a : UnitAddTorus d → ℝ} (ha : Occupation a) (k : ℕ) :
    Occupation (fun t => (a t)^k) :=
  ⟨ha.meas.pow_const _,fun t => ⟨pow_nonneg (ha.bounds t).1 _,
    pow_le_one₀ (ha.bounds t).1 (ha.bounds t).2⟩⟩

theorem smoothed_occupation (b : d → ℝ) {r : ℝ} (p : 0 < r)
    {a : UnitAddTorus d → ℝ} (ha : Occupation a) (j : ℕ) :
    Occupation (smoothed b p a j) :=
  occupation_mul (occupation_pow (padding_occupation b p) 2) (FejerSymbol.approx_occupation ha j)

theorem factor_occupation (b : d → ℝ) {r : ℝ} (p : 0 < r)
    {a : UnitAddTorus d → ℝ} (ha : Occupation a) (j k : ℕ) :
    Occupation (factor b p a j k) :=
  occupation_mul (occupation_pow (padding_occupation b p) (2*(k-1)))
    (occupation_pow (FejerSymbol.approx_occupation ha j) k)

theorem smoothed_power (b : d → ℝ) {r : ℝ} (p : 0 < r) (a : UnitAddTorus d → ℝ)
    (j k : ℕ) (hk : 1 ≤ k) (t : UnitAddTorus d) :
    (smoothed b p a j t)^k = (padding b p t)^2 * factor b p a j k t := by
  unfold smoothed factor
  rw [mul_pow,← pow_mul,← mul_assoc,← pow_add]
  congr 2
  omega

theorem padding_one {b : d → ℝ} {r : ℝ} (p : 0 < r) {Γ : Set (d → ℝ)}
    (h : Momentum.Interior b Γ r) {t : UnitAddTorus d} (ht : t ∈ Wrapped.block b Γ) :
    padding b p t = 1 :=
  ColdCutoff.cutoff_one p h ht

theorem power_difference {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (k : ℕ) : |x^k-y^k| ≤ (k:ℝ)*|x-y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,show x^k*x-y^k*y = (x^k-y^k)*x+y^k*(x-y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg (pow_nonneg hy.1 _)]
    have a := (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg (x^k-y^k))).trans_eq (mul_one _)
    have b := (mul_le_mul_of_nonneg_right (pow_le_one₀ hy.1 hy.2 (n:=k)) (abs_nonneg (x-y))).trans_eq (one_mul _)
    push_cast
    nlinarith

theorem factor_difference (b : d → ℝ) {r : ℝ} (p : 0 < r) {Γ : Set (d → ℝ)}
    (h : Momentum.Interior b Γ r) (m : MeasurableSet Γ) (j k : ℕ) (hk : 1 ≤ k)
    (t : UnitAddTorus d) :
    |factor b p (filled (Wrapped.block b Γ)) j k t - filled (Wrapped.block b Γ) t| ≤
      (k:ℝ) * |FejerSymbol.approx (filled (Wrapped.block b Γ)) j t - filled (Wrapped.block b Γ) t| := by
  let a := filled (Wrapped.block b Γ)
  have ha := sea (Wrapped.measurable b m)
  let w := (padding b p t)^(2*(k-1))
  have wp : 0 ≤ w := pow_nonneg (padding_occupation b p |>.bounds t).1 _
  have wb : w ≤ 1 := pow_le_one₀ (padding_occupation b p |>.bounds t).1
    (padding_occupation b p |>.bounds t).2
  have ac : w*(a t)^k = a t := by
    by_cases ht : t ∈ Wrapped.block b Γ
    · simp [w,a,filled,ht,padding_one p h ht]
    · simp [w,a,filled,ht,zero_pow (by omega : k ≠ 0)]
  change |w*(FejerSymbol.approx a j t)^k-a t| ≤ _
  rw [← ac,← mul_sub,abs_mul,abs_of_nonneg wp]
  calc
    _ ≤ |(FejerSymbol.approx a j t)^k-(a t)^k| :=
      mul_le_of_le_one_left (abs_nonneg _) wb
    _ ≤ (k:ℝ)*|FejerSymbol.approx a j t-a t| :=
      power_difference ((FejerSymbol.approx_occupation ha j).bounds t) (ha.bounds t) k

theorem factor_limit (b : d → ℝ) {r : ℝ} (p : 0 < r) {Γ : Set (d → ℝ)}
    (h : Momentum.Interior b Γ r) (m : MeasurableSet Γ) (k : ℕ) (hk : 1 ≤ k) :
    let ha := sea (Wrapped.measurable b m)
    Tendsto (fun j : ℕ => FejerSymbol.vector (factor_occupation b p ha j k)) atTop
      (𝓝 (FejerSymbol.vector ha)) := by
  let ha := sea (Wrapped.measurable b m)
  change Tendsto (fun j : ℕ => FejerSymbol.vector (factor_occupation b p ha j k)) atTop
    (𝓝 (FejerSymbol.vector ha))
  have B (j : ℕ) :
      ‖FejerSymbol.vector (factor_occupation b p ha j k)-FejerSymbol.vector ha‖ ≤
        (k:ℝ)*‖FejerSymbol.vector (FejerSymbol.approx_occupation ha j)-FejerSymbol.vector ha‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (FejerSymbol.vector (factor_occupation b p ha j k)) (FejerSymbol.vector ha),
      Lp.coeFn_sub (FejerSymbol.vector (FejerSymbol.approx_occupation ha j)) (FejerSymbol.vector ha),
      (factor_occupation b p ha j k).lp.coeFn_toLp,
      (FejerSymbol.approx_occupation ha j).lp.coeFn_toLp,ha.lp.coeFn_toLp] with t e f g i u
    rw [e,f,Pi.sub_apply,Pi.sub_apply]
    change ‖(FejerSymbol.vector (factor_occupation b p ha j k)) t-(FejerSymbol.vector ha) t‖ ≤ _
    change FejerSymbol.vector (factor_occupation b p ha j k) t = _ at g
    change FejerSymbol.vector (FejerSymbol.approx_occupation ha j) t = _ at i
    change FejerSymbol.vector ha t = _ at u
    rw [g,i,u,← Complex.ofReal_sub,Complex.norm_real,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    exact factor_difference b p h m j k hk t
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have t := tendsto_iff_norm_sub_tendsto_zero.mp (FejerSymbol.L2_limit ha)
  exact squeeze_zero (fun _ => norm_nonneg _) B (by simpa only [mul_zero] using t.const_mul (k:ℝ))

#print axioms factor_limit
#print axioms smoothed_power

end Lattice.ColdSymbol
