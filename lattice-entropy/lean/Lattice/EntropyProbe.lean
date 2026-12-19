module

public import Lattice.GenericSea
public import Lattice.ProbeLaw
public import Lattice.ColdCriterion
public import Continuum.ImageDomain

/-!
# A cold entropy measurement characterizes geometric sampling for all regular dispersions
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ENNReal
open Lattice.Atoms (region)
open Lattice.Symbol (coeff filled)
open Lattice.Crystal (unitCell)
open Lattice.ConvexSample (sites)
open Lattice.Rescale (areaInv)
open Lattice.ColdEntropy (statistic prediction)
open Lattice.ProbeLaw (Universal)
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.GraphArea (area)
namespace Lattice.EntropyProbe

variable {d : Type*} [Fintype d] [Nonempty d] {D Γ : Set (d → ℝ)}
  {L : ℕ → ℝ} {θ : ℕ → d → ℝ}
  {U : Finset (Patch (region D))} {V : Finset (Patch (region Γ))}
  {b : d → ℝ} {r δ α : ℝ}

/-- At zero temperature, use the explicit geometric prediction of the
logarithm and the constant, without averaging over shifts. -/
def Fits (bd : Bornology.IsBounded D) (A : Partition U) (L : ℕ → ℝ) (θ : ℕ → d → ℝ)
    (opΓ : IsOpen Γ) (G : Partition V) (b : d → ℝ) (α : ℝ) : Prop :=
  Tendsto (fun n => areaInv d (L n) * statistic b opΓ.measurableSet α (sites bd (L n) (θ n)) -
    prediction A G b α (L n)) atTop (𝓝 0)

/-- Convergence in a visible mode is necessary. If the sea sees all
modes, one entropy test is equivalent to universal agreement. -/
theorem test (A : Partition U) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (ne : D.Nonempty) (sm : Smooth (region D)) (large : Tendsto L atTop atTop)
    (size : ∀ i, 1 ≤ L i) (cell : ∀ i, θ i ∈ unitCell)
    (opΓ : IsOpen Γ) (bg : Bornology.IsBounded Γ) (sg : Smooth (region Γ))
    (inside : Momentum.Interior b Γ δ) (p : 0 < δ)
    (G : Partition V) (ha : 0 < α) :
    (Fits bd A L θ opΓ G b α ↔
      ∀ h, coeff (filled (Wrapped.block b Γ)) h ≠ 0 → CoolCriterion.exits bd (area A) L θ h 0) ∧
    (Universal bd (area A) L θ ↔ ∀ h, CoolCriterion.exits bd (area A) L θ h 0) := by
  constructor
  · simp only [Fits,CoolCriterion.exits,add_zero]
    exact ColdCriterion.criterion A G op bd sm inside p opΓ bg sg ha large size cell
  exact (ProbeLaw.universal_iff A op bd ne sm large size cell).symm.trans
    (ProbeLaw.exits_iff A op bd sm large size cell)

omit [Nonempty d] in
theorem smooth_scale (op : IsOpen Γ) (bg : Bornology.IsBounded Γ)
    (sm : Smooth (region Γ)) (p : 0 < r) : Smooth (region (r • Γ)) := by
  let e := LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ d) r p.ne'
  rw [ColdFrame.region_smul]
  exact Continuum.ImageDomain.smooth (D := ColdFrame.window op.measurableSet bg) e sm

/-- The exceptional set is fixed before choosing the spatial cut,
sampling sequence, period cell or positive Rényi order. -/
theorem generic (opΓ : IsOpen Γ) (bg : Bornology.IsBounded Γ)
    (ng : Γ.Nonempty) (sg : Smooth (region Γ)) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ r : ℝ, ∀ p : 0 < r, r ∉ B →
      ∀ {b δ}, Momentum.Interior b (r • Γ) δ → 0 < δ →
      ∀ {V : Finset (Patch (region (r • Γ)))}, ∀ G : Partition V,
      ∀ {D : Set (d → ℝ)} {U : Finset (Patch (region D))}, ∀ A : Partition U,
      IsOpen D → ∀ bd : Bornology.IsBounded D, D.Nonempty → Smooth (region D) →
      ∀ {L : ℕ → ℝ} {θ : ℕ → d → ℝ},
      Tendsto L atTop atTop → (∀ i, 1 ≤ L i) → (∀ i, θ i ∈ unitCell) →
      ∀ {α : ℝ}, 0 < α →
      (Fits bd A L θ (opΓ.smul₀ p.ne') G b α ↔ Universal bd (area A) L θ) := by
  obtain ⟨B,count,full⟩ := GenericSea.generic opΓ.measurableSet bg (opΓ.measure_ne_zero volume ng)
  refine ⟨B,count,?_⟩
  intro r p good b δ inside q V G D U A op bd ne sm L θ large size cell α ha
  obtain ⟨a,w⟩ := test A op bd ne sm large size cell (opΓ.smul₀ p.ne') (bg.smul₀ r)
    (smooth_scale opΓ bg sg p) inside q G ha
  rw [a,w]
  exact ⟨fun t h => t h (full r p good b (Momentum.inside inside q) h),fun t h _ => t h⟩

#print axioms generic

omit [Nonempty d] in
/-- Dilations small enough to fit strictly inside a fixed period cell. -/
theorem small (bg : Bornology.IsBounded Γ) :
    ∃ a : ℝ, 0 < a ∧ ∀ r ∈ Ioo 0 a,
      Momentum.Interior (fun _ => -1/2) (r • Γ) (1/4) := by
  obtain ⟨C,c⟩ := isBounded_iff_forall_norm_le.mp bg
  refine ⟨(1/4)/(|C|+1),by positivity,?_⟩
  rintro r ⟨p,u⟩ _ ⟨x,hx,rfl⟩ i
  have w := (lt_div_iff₀ (by positivity : 0 < |C|+1)).mp u
  have v : |r*x i| < 1/4 := by
    rw [abs_mul,abs_of_pos p]
    have k : |x i| ≤ C := by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm x i).trans (c _ hx)
    exact (mul_le_mul_of_nonneg_left (k.trans ((le_abs_self C).trans
      (le_add_of_nonneg_right zero_le_one))) p.le).trans_lt w
  simp only [Pi.smul_apply,smul_eq_mul]
  constructor <;> linarith [(abs_lt.mp v).1,(abs_lt.mp v).2]

/-- Allow the Rényi order, chart and period cell to vary with the
dilation. The sampling sequence itself remains fixed. -/
def passes (opΓ : IsOpen Γ) (bd : Bornology.IsBounded D) (A : Partition U)
    (L : ℕ → ℝ) (θ : ℕ → d → ℝ) (r : ℝ) :=
  ∃ p : 0 < r, ∃ b δ, Momentum.Interior b (r • Γ) δ ∧ 0 < δ ∧
    ∃ V : Finset (Patch (region (r • Γ))), ∃ G : Partition V, ∃ α : ℝ,
      0 < α ∧ Fits bd A L θ (opΓ.smul₀ p.ne') G b α

/-- If universal agreement fails, one failed translation leaves only
finitely many dilations at which even one entropy can agree. -/
theorem finite (opΓ : IsOpen Γ) (bg : Bornology.IsBounded Γ)
    (ng : Γ.Nonempty) (sg : Smooth (region Γ)) (A : Partition U)
    (op : IsOpen D) (bd : Bornology.IsBounded D) (ne : D.Nonempty) (sm : Smooth (region D))
    (large : Tendsto L atTop atTop) (size : ∀ i, 1 ≤ L i) (cell : ∀ i, θ i ∈ unitCell)
    (bad : ¬ Universal bd (area A) L θ) :
    Set.Finite {r | passes opΓ bd A L θ r} := by
  rw [← ProbeLaw.universal_iff A op bd ne sm large size cell,
    ProbeLaw.exits_iff A op bd sm large size cell] at bad
  obtain ⟨h,fail⟩ := not_forall.mp bad
  obtain ⟨B,fin,full⟩ := GenericSea.finite opΓ.measurableSet bg (opΓ.measure_ne_zero volume ng) h
  apply fin.subset
  rintro r ⟨p,b,δ,inside,q,V,G,α,ha,fit⟩
  by_contra good
  have k := test A op bd ne sm large size cell (opΓ.smul₀ p.ne') (bg.smul₀ r)
    (smooth_scale opΓ bg sg p) inside q G ha
  exact fail (k.1.mp fit h (full r p good b (Momentum.inside inside q)))

/-- Agreement for infinitely many distinct dilations of one shape
is necessary and sufficient for the universal sampling law. -/
theorem infinite_iff (opΓ : IsOpen Γ) (bg : Bornology.IsBounded Γ)
    (ng : Γ.Nonempty) (sg : Smooth (region Γ)) (A : Partition U)
    (op : IsOpen D) (bd : Bornology.IsBounded D) (ne : D.Nonempty) (sm : Smooth (region D))
    (large : Tendsto L atTop atTop) (size : ∀ i, 1 ≤ L i) (cell : ∀ i, θ i ∈ unitCell) :
    Set.Infinite {r | passes opΓ bd A L θ r} ↔ Universal bd (area A) L θ := by
  constructor
  · intro inf
    by_contra bad
    exact inf (finite opΓ bg ng sg A op bd ne sm large size cell bad)
  intro all
  obtain ⟨a,pos,t⟩ := small bg
  apply (Set.Ioo_infinite pos).mono
  intro r hr
  have p := hr.1
  obtain ⟨V,⟨G⟩⟩ := Continuum.GraphVariance.chart
    (D := ColdFrame.window (opΓ.smul₀ p.ne').measurableSet (bg.smul₀ r)) (smooth_scale opΓ bg sg p)
  have k := test A op bd ne sm large size cell (opΓ.smul₀ p.ne') (bg.smul₀ r)
    (smooth_scale opΓ bg sg p) (t r hr) (by norm_num) G zero_lt_one
  exact ⟨p,_,_,t r hr,by norm_num,V,G,1,zero_lt_one,k.1.mpr (fun h _ => k.2.mp all h)⟩

#print axioms finite
#print axioms infinite_iff

end Lattice.EntropyProbe
