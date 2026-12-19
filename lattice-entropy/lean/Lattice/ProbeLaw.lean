module

public import Lattice.BoxProbe
public import Lattice.CosineProbe
public import Lattice.FiniteSampling

/-!
# One variance test for all regular Fermi seas on a given sampling sequence
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ContDiff ENNReal
open Lattice.Atoms (region vec)
open Lattice.Crystal (unitCell)
open Lattice.LayerSlice (Directions)
open Lattice.LayerGenerators (planes)
open Lattice.ConvexSample (sites sampled)
open Lattice.Sampling (weight varianceTrace shiftMean)
open Lattice.Symbol (coeff filled hermitian projection)
open Lattice.CoolCriterion (kernel exits)
open Lattice.Rescale (areaInv)
open Lattice.ColdVariance (halfArea)
open Lattice.BoxProbe (side)
open Lattice.CrystalDefect (error Test)
open Lattice.CrystalTrace (Observable)
open Lattice.Cooling (valid)
open Lattice.LevelChart (Coordinates lift)
open Lattice.SlabResponse (Regular)
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.GraphArea (area)
open Continuum.Directions (width)
namespace Lattice.ProbeLaw

variable {d : Type*} [Fintype d] [Nonempty d] {D : Set (d → ℝ)}
  {bd : Bornology.IsBounded D} {U : Finset (Patch (region D))}
  {L T : ℕ → ℝ} {θ : ℕ → d → ℝ} {g : UnitAddTorus d → ℝ}
  {f : ℝ → ℝ} {Q : ℕ → Finset (d → ℤ) → ℝ}
  {τ : Measure (Directions d)}

/-- Compare the variance of the specified sample with the shift mean
at exactly the same size. The cubical sea is fixed at zero temperature. -/
def discrepancy (bd : Bornology.IsBounded D) (L : ℝ) (θ : d → ℝ) :=
  let p := coeff (filled (BoxProbe.sea d side))
  areaInv d L * (varianceTrace p (sites bd L θ) - shiftMean p (sites bd L))

/-- No assumption on the number of normal directions. -/
theorem exits_iff (A : Partition U) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (sm : Smooth (region D)) (large : Tendsto L atTop atTop)
    (size : ∀ i, 1 ≤ L i) (cell : ∀ i, θ i ∈ unitCell) :
    Tendsto (fun i => discrepancy bd (L i) (θ i)) atTop (𝓝 0) ↔
      ∀ h, exits bd (area A) L θ h 0 := by
  obtain ⟨M,model⟩ := ColdVariance.chosen_model A op bd sm
  have w (x : EuclideanSpace ℝ d) :
      |Continuum.Dilation.loss volume (region D) x - width (halfArea A) x| ≤ M*‖x‖^2 := by
    have fin : volume (region D) < ⊤ := (Atoms.size op.measurableSet).trans_lt bd.measure_lt_top
    have v := model.residue x
    rwa [Continuum.SpectralBody.deficit_eq (Atoms.opened op).measurableSet fin] at v
  obtain ⟨C,b⟩ := TubeCounting.smooth_bound D op bd sm
  have m := BoxProbe.measurable d side
  have z := Amplification.variance_criterion (l := atTop) (fun n : ℕ => L n • D)
    (fun n => (op.smul₀ (zero_lt_one.trans_le (size n)).ne').measurableSet)
    (fun n => (bd.smul₀ (L n)).measure_lt_top)
    (fun n => sites bd (L n)) (fun n => sampled bd (L n))
    (coeff (filled (BoxProbe.sea d side))) (hermitian _) (projection m).summable
    (projection m).tsum_eq (fun n => areaInv d (L n))
    (fun n => by unfold areaInv; positivity [zero_lt_one.trans_le (size n)]) θ (fun h => width (halfArea A) (vec h))
    (fun n h => b (L n) (size n) (θ n) (cell n) h)
    (TubeCounting.continuum_ray D op (halfArea A) M w large)
  simp only [exits,add_zero]
  refine z.trans ⟨fun t h => t h ?_,fun t h _ => t h⟩
  exact mt Complex.normSq_eq_zero.mp (BoxProbe.specified h)

/-- All orders and either trace, with no coupling between the
size sequence and the temperature sequence. -/
def Agrees (bd : Bornology.IsBounded D) (τ : Measure (Directions d))
    (L : ℕ → ℝ) (θ : ℕ → d → ℝ) (g : UnitAddTorus d → ℝ) :=
  ∀ (mg : Measurable g) (x : Coordinates g) {f}, Test f →
    ∀ {T : ℕ → ℝ} {Q : ℕ → Finset (d → ℤ) → ℝ},
      (∀ i, 0 ≤ T i) → Tendsto T atTop (𝓝 0) →
      (∀ i, Observable (valid mg 0 (T i)) f (Q i)) →
      Tendsto (error bd x τ f L T θ Q) atTop (𝓝 0)

theorem agreement (A : Partition U) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (ne : D.Nonempty) (sm : Smooth (region D)) (large : Tendsto L atTop atTop)
    (cell : ∀ i, θ i ∈ unitCell) (hg : ContDiff ℝ ∞ (lift g)) (reg : Regular g 0) :
    Agrees bd (area A) L θ g ↔ ∀ h, kernel g h ≠ 0 → exits bd (area A) L θ h 0 := by
  have mg := WarmMoment.measurable_of_smooth hg
  obtain ⟨x⟩ := LevelChart.exists_coordinates hg reg
  constructor
  · intro t
    let T := fun _ : ℕ => (0:ℝ)
    have pos : ∀ i, 0 ≤ T i := fun _ => le_rfl
    have cool : Tendsto T atTop (𝓝 0) := tendsto_const_nhds
    have test : Test LayerTransfer.variance := Or.inl rfl
    let R := fun _ : ℕ => SiteTrace.excess (valid mg 0 0) LayerTransfer.variance
    have obs : ∀ i, Observable (valid mg 0 (T i)) LayerTransfer.variance (R i) :=
      fun _ => Or.inl rfl
    have v := CrystalDefect.result hg (EdgeLaw.smooth mg hg reg x A op bd ne sm)
      test large pos cool cell obs
    exact v.agrees.mp (t mg x test pos cool obs)
  · intro t m y f test T Q pos cool obs
    have v := CrystalDefect.result hg (EdgeLaw.smooth m hg reg y A op bd ne sm)
      test large pos cool cell obs
    exact v.agrees.mpr t

#print axioms exits_iff
#print axioms agreement

/-- All smooth periodic dispersions with a nonempty regular Fermi
level, after subtracting the chemical potential. -/
def Universal (bd : Bornology.IsBounded D) (τ : Measure (Directions d))
    (L : ℕ → ℝ) (θ : ℕ → d → ℝ) :=
  ∀ g : UnitAddTorus d → ℝ, ContDiff ℝ ∞ (lift g) → Regular g 0 →
    (∃ t, g t = 0) → Agrees bd τ L θ g

/-- On a prescribed sampling sequence the shift-mean variance test
for a single cubical sea is necessary and sufficient for agreement
with the geometric formula for every smooth regular dispersion. -/
theorem universal_iff (A : Partition U) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (ne : D.Nonempty) (sm : Smooth (region D)) (large : Tendsto L atTop atTop)
    (size : ∀ i, 1 ≤ L i) (cell : ∀ i, θ i ∈ unitCell) :
    Tendsto (fun i => discrepancy bd (L i) (θ i)) atTop (𝓝 0) ↔
      Universal bd (area A) L θ := by
  rw [exits_iff A op bd sm large size cell]
  constructor
  · intro counts g hg r _
    exact (agreement A op bd ne sm large cell hg r).mpr fun h _ => counts h
  · intro all h
    by_cases n : h = 0
    · exact RationalSampling.automatic A op bd sm large cell (fun a => a.1 n)
    have s := CosineProbe.smooth h
    have r := CosineProbe.regular n
    exact (agreement A op bd ne sm large cell s r).mp
      (all _ s r (CosineProbe.level n)) h (CosineProbe.sees h)

/-- If the probe fails, a single cosine dispersion fails for every
order, both observables and every cooling schedule along the same
sequence of scales and shifts. -/
theorem witness (A : Partition U) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (ne : D.Nonempty) (sm : Smooth (region D)) (large : Tendsto L atTop atTop)
    (size : ∀ i, 1 ≤ L i) (cell : ∀ i, θ i ∈ unitCell)
    (bad : ¬ Tendsto (fun i => discrepancy bd (L i) (θ i)) atTop (𝓝 0)) :
    ∃ h : d → ℤ, h ≠ 0 ∧ ¬ exits bd (area A) L θ h 0 ∧
      ContDiff ℝ ∞ (lift (CosineProbe.energy h)) ∧ Regular (CosineProbe.energy h) 0 ∧
      (∃ t, CosineProbe.energy h t = 0) ∧
      ∀ (m : Measurable (CosineProbe.energy h)) (x : Coordinates (CosineProbe.energy h))
        {f}, Test f → ∀ {T : ℕ → ℝ} {Q : ℕ → Finset (d → ℤ) → ℝ},
        (∀ i, 0 ≤ T i) → Tendsto T atTop (𝓝 0) →
        (∀ i, Observable (valid m 0 (T i)) f (Q i)) →
        ¬ Tendsto (error bd x (area A) f L T θ Q) atTop (𝓝 0) := by
  rw [exits_iff A op bd sm large size cell] at bad
  obtain ⟨h,u⟩ := not_forall.mp bad
  have n : h ≠ 0 := fun t => u (RationalSampling.automatic A op bd sm large cell (fun a => a.1 t))
  have s := CosineProbe.smooth h
  have r := CosineProbe.regular n
  refine ⟨h,n,u,s,r,CosineProbe.level n,?_⟩
  intro m x f test T Q pos cool obs ok
  have v := CrystalDefect.result s (EdgeLaw.smooth m s r x A op bd ne sm)
    test large pos cool cell obs
  exact u (v.agrees.mp ok h (CosineProbe.sees h))

/-- For finitely many relevant axes the criterion can instead be read
from a bounded list of counts chosen using only the spatial cut. -/
theorem counts (A : Partition U) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (ne : D.Nonempty) (sm : Smooth (region D)) (few : (planes (area A)).Finite) :
    ∃ F : Finset (d → ℤ),
      F.card ≤ (planes (area A)).ncard * (Fintype.card d - 1) ∧
      ∀ {L : ℕ → ℝ} {θ : ℕ → d → ℝ},
        Tendsto L atTop atTop → (∀ i, 1 ≤ L i) → (∀ i, θ i ∈ unitCell) →
        ((∀ h ∈ F, exits bd (area A) L θ h 0) ↔ Universal bd (area A) L θ) := by
  obtain ⟨F,c,t⟩ := FiniteSampling.universal A op bd ne sm few
  refine ⟨F,c,?_⟩
  intro L θ large size cell
  rw [t large cell,← universal_iff A op bd ne sm large size cell,
    exits_iff A op bd sm large size cell]

#print axioms universal_iff
#print axioms witness
#print axioms counts

end Lattice.ProbeLaw
