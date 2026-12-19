module

public import Lattice.EllipsoidModes
public import Lattice.BadTranslate
public import Lattice.BadDisk

/-!
# One cold ellipsoid tests all regular dispersions without averaging
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ContDiff
open Lattice.Atoms (region)
open Lattice.Symbol (coeff filled projection hermitian)
open Lattice.CoolCriterion (exits)
open Lattice.Sampling (varianceTrace shiftMean)
open Lattice.Atoms (vec)
open Continuum.Directions (width)
open Lattice.ColdVariance (halfArea)
open Lattice.EllipsoidModes (body)
open Lattice.EntropyProbe (Fits)
open Lattice.Crystal (unitCell)
open Lattice.ConvexSample (sites sampled)
open Lattice.Rescale (areaInv)
open Lattice.ColdEntropy (statistic prediction)
open Lattice.ProbeLaw (Universal)
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.GraphArea (area)
namespace Lattice.EllipsoidProbe

variable {d : Type*} [Fintype d] [Nonempty d] {D Γ : Set (d → ℝ)}
  {L : ℕ → ℝ} {θ : ℕ → d → ℝ}
  {U : Finset (Patch (region D))} {V : Finset (Patch (region Γ))}
  {b : d → ℝ} {δ α : ℝ}
  {T : EuclideanSpace ℝ d ≃ₗ[ℝ] EuclideanSpace ℝ d} {c : EuclideanSpace ℝ d}

omit [Nonempty d] in
theorem smooth (ell : region Γ = body T c) : Smooth (region Γ) := by
  have k := Continuum.ImageDomain.smooth
    (D := Continuum.RoundWindow.reference (EuclideanSpace ℝ d)) T Continuum.RoundWindow.smooth
  rw [ell]
  have e : body T c = (fun x => x + -c) ⁻¹'
      (Continuum.LinearChange.image T (Continuum.RoundWindow.reference (EuclideanSpace ℝ d))).region :=
    by ext x; simp [body,sub_eq_add_neg,Continuum.LinearChange.image,Continuum.RoundWindow.reference]
  rw [e]
  exact BadTranslate.graph_shift (-c) k

variable (dim : 2 ≤ Fintype.card d) (A : Partition U)
  (op : IsOpen D) (bd : Bornology.IsBounded D) (ne : D.Nonempty) (sm : Smooth (region D))
  (large : Tendsto L atTop atTop) (size : ∀ i, 1 ≤ L i) (cell : ∀ i, θ i ∈ unitCell)
  (opΓ : IsOpen Γ) (bg : Bornology.IsBounded Γ) (ell : region Γ = body T c)
  (inside : Momentum.Interior b Γ δ) (p : 0 < δ) (G : Partition V)

include dim op ne sm large size cell opΓ bg ell inside p

theorem counts :
    (∀ h, coeff (filled (Wrapped.block b Γ)) h ≠ 0 → exits bd (area A) L θ h 0) ↔
      Universal bd (area A) L θ := by
  rw [← ProbeLaw.universal_iff A op bd ne sm large size cell,
    ProbeLaw.exits_iff A op bd sm large size cell]
  have gen := EllipsoidModes.generates dim opΓ.measurableSet bg
    (Momentum.inside inside p) ell (area A)
  exact ⟨fun t h => FiniteSampling.determine A op bd ne sm gen large cell t h
    (mem_univ _),fun t h _ => t h⟩

/-- The size and orientation of the ellipsoid need no genericity
assumption. A single positive Rényi order is enough. -/
theorem entropy (ha : 0 < α) :
    Fits bd A L θ opΓ G b α ↔ Universal bd (area A) L θ := by
  have r := EntropyProbe.test A op bd ne sm large size cell opΓ bg (smooth ell) inside p G ha
  exact r.1.trans (counts dim A op bd ne sm large size cell opΓ bg ell inside p)

def VarianceFits (bd : Bornology.IsBounded D) (A : Partition U) (L : ℕ → ℝ) (θ : ℕ → d → ℝ)
    (G : Partition V) (b : d → ℝ) : Prop :=
  Tendsto (fun i => areaInv d (L i) *
    varianceTrace (coeff (filled (Wrapped.block b Γ))) (sites bd (L i) (θ i)) -
    ColdVariance.prediction A G b (L i)) atTop (𝓝 0)

/-- The same criterion can be read from the number variance alone. -/
theorem number :
    VarianceFits bd A L θ G b ↔ Universal bd (area A) L θ := by
  let E := Wrapped.block b Γ
  let q := coeff (filled E)
  have m := Wrapped.measurable b opΓ.measurableSet
  obtain ⟨K,w⟩ := ColdSample.projected op bd sm A
  obtain ⟨C,u⟩ := TubeCounting.smooth_bound D op bd sm
  have z := Amplification.variance_criterion (l := atTop) (fun n : ℕ => L n • D)
    (fun n => (op.smul₀ (zero_lt_one.trans_le (size n)).ne').measurableSet)
    (fun n => (bd.smul₀ (L n)).measure_lt_top)
    (fun n => sites bd (L n)) (fun n => sampled bd (L n))
    q (hermitian _) (projection m).summable (projection m).tsum_eq
    (fun n => areaInv d (L n))
    (fun n => by unfold areaInv; positivity [zero_lt_one.trans_le (size n)]) θ
    (fun h => width (halfArea A) (vec h))
    (fun n h => u (L n) (size n) (θ n) (cell n) h)
    (TubeCounting.continuum_ray D op (halfArea A) K w large)
  have av := (ColdVariance.mean_limit A G op bd sm inside p opΓ bg (smooth ell)).comp large
  have mean : Tendsto (fun i => areaInv d (L i) * shiftMean q (sites bd (L i)) -
      ColdVariance.prediction A G b (L i)) atTop (𝓝 0) := by
    apply av.congr
    intro i
    simp only [Function.comp_apply,ColdVariance.variance_mean op bd m
      (zero_lt_one.trans_le (size i)),TubeAbsolute.projector_mean_eq,q,E]
  rw [← counts dim A op bd ne sm large size cell opΓ bg ell inside p]
  unfold VarianceFits
  simp only [exits,add_zero]
  have y (h) : Sampling.weight q h ≠ 0 ↔ q h ≠ 0 :=
    not_congr Complex.normSq_eq_zero
  simp only [y] at z
  rw [← z]
  constructor
  · intro good
    have k := good.sub mean
    rw [sub_self] at k
    apply k.congr
    intro i
    unfold q E
    ring
  intro good
  have k := good.add mean
  rw [zero_add] at k
  apply k.congr
  intro i
  unfold q E
  ring

#print axioms entropy
#print axioms number

/-- A smooth regular dispersion with ellipsoidal occupied set can
itself serve as the test at any rate of cooling. -/
theorem cooling {g : UnitAddTorus d → ℝ} (mg : Measurable g)
    (hg : ContDiff ℝ ∞ (LevelChart.lift g)) (reg : SlabResponse.Regular g 0)
    (sea : Cooling.seaSet g 0 = Wrapped.block b Γ) (x : LevelChart.Coordinates g)
    {f : ℝ → ℝ} (test : CrystalDefect.Test f)
    {S : ℕ → ℝ} {Q : ℕ → Finset (d → ℤ) → ℝ}
    (pos : ∀ i, 0 ≤ S i) (cool : Tendsto S atTop (𝓝 0))
    (obs : ∀ i, CrystalTrace.Observable (Cooling.valid mg 0 (S i)) f (Q i)) :
    Tendsto (CrystalDefect.error bd x (area A) f L S θ Q) atTop (𝓝 0) ↔
      Universal bd (area A) L θ := by
  have k := CrystalDefect.result hg (EdgeLaw.smooth mg hg reg x A op bd ne sm)
    test large pos cool cell obs
  rw [k.agrees]
  simp only [CoolCriterion.kernel,sea]
  exact counts dim A op bd ne sm large size cell opΓ bg ell inside p

omit dim op ne sm large size cell opΓ bg ell inside p in
/-- The specific disk from the counterexample is already a universal
reference for every smooth planar spatial cut. -/
theorem disk {D : Set (Fin 2 → ℝ)} {U : Finset (Patch (region D))}
    {V : Finset (Patch (region BadDisk.disk))}
    (A : Partition U) (G : Partition V)
    (op : IsOpen D) (bd : Bornology.IsBounded D) (ne : D.Nonempty) (sm : Smooth (region D))
    {L : ℕ → ℝ} {θ : ℕ → Fin 2 → ℝ} (large : Tendsto L atTop atTop)
    (size : ∀ i, 1 ≤ L i) (cell : ∀ i, θ i ∈ unitCell) {α : ℝ} (ha : 0 < α) :
    Fits bd A L θ BadDisk.opened G BadDisk.origin α ↔ Universal bd (area A) L θ := by
  let e := LinearEquiv.smulOfNeZero ℝ BadDisk.Space BadDisk.radius BadDisk.radius_pos.ne'
  have ball : region BadDisk.disk = body e 0 := by
    have k : e '' Metric.ball (0 : BadDisk.Space) 1 = Metric.ball 0 BadDisk.radius := by
      change BadDisk.radius • Metric.ball _ _ = _
      rw [smul_ball BadDisk.radius_pos.ne',smul_zero,Real.norm_of_nonneg BadDisk.radius_pos.le,mul_one]
    rw [BadDisk.region_ball,body,k]
    ext x
    simp
  exact entropy (by simp) A op bd ne sm large size cell BadDisk.opened BadDisk.bounded
    ball BadDisk.interior (by norm_num) G ha

#print axioms cooling
#print axioms disk

end Lattice.EllipsoidProbe
