module

public import Lattice.CoolLimit

/-!
# A power law for the boundary coefficient and the zero-temperature remainder
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ContDiff Lattice.Symbol
open Lattice.Crystal Lattice.Rescale Lattice.ConvexSample
open Lattice.CropBox (Grid)
open Lattice.CropDrift (avgError mean abs_integrable constants)
open Lattice.Cooling (occupation valid)
open Lattice.Atoms (region)
open Lattice.LevelChart (lift Coordinates)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Continuum.GraphWindow (Smooth Patch)
open Continuum.GraphWeights (Partition)
open Lattice.SampleEstimate
open Lattice.EntropySampling (Observable)
open Lattice.CropRemainder (q m)
open Lattice.SlabResponse (Regular)
open Lattice.SampleRemainder (residual Sections)
open Continuum.Directions (Sphere)
open Continuum.Dilation (loss)
open Continuum.FirstVariation (variation)
open scoped ENNReal
open Lattice.SampleDirection (difference prediction variance)
open Lattice.Symbol (Occupation coeff hermitian)
open Lattice.FlowRelative (distance coeff_bound distance_nonneg)
open Lattice.CoolLimit (Match)
open Lattice.SampleRemainder (Warm)
namespace Lattice.CoolEndpoint

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    {L T a b c C B η δ β t₀ : ℝ} {Q R : Finset (Grid d) → ℝ} {P : Prop}
variable {g e : UnitAddTorus d → ℝ} {μ α : ℝ}
    {U : Finset (Patch (region D))} {f : ℝ → ℝ}
    {τ : Measure (Sphere (EuclideanSpace ℝ d))}
variable {s t : UnitAddTorus d → ℝ}
    {mg : Measurable g} {hα : 0 < α} {p n K : ℝ}

theorem passage (op : IsOpen D) (hl : 1 ≤ L) (hp : 0 < p) (u : 0 < t₀)
    (hb : Tendsto f (𝓝[>] 0) (𝓝 b))
    (v : ∀ T ∈ Ioc (0:ℝ) t₀, Error bd P Q L (f T) (C/L^δ+K*L^n*T^p)) :
    Error bd P Q L b (C/L^δ) := by
  have j := ((CoolLimit.tends hp (K*L^n)).const_add (C/L^δ)).add ((hb.sub_const b).abs)
  rw [sub_self,abs_zero,add_zero,add_zero] at j
  have y := (CoolLimit.interval u).mono fun t ht =>
    center (b:=b) op hl (v t ht) (le_refl |f t-b|)
  constructor
  · exact ge_of_tendsto j (y.mono (fun _ e => e.average))
  · intro z θ ht
    exact ge_of_tendsto j (y.mono (fun _ e => e.sample z θ ht))

def Endpoint (mg : Measurable g) (α : ℝ) (bd : Bornology.IsBounded D)
    (P : Prop) (f : ℝ → ℝ) (t₀ b : ℝ) : Prop :=
  Tendsto f (𝓝[>] 0) (𝓝 b) ∧
  (∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧ ∀ T ∈ Ioc (0:ℝ) t₀, |f T-b| ≤ B*T^ρ) ∧
  (∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
    Error bd P (q mg 0 α 0) L b (C/L^δ))

theorem exists_endpoint (hg : ContDiff ℝ ∞ (lift g)) (reg : Regular g 0)
    (op : IsOpen D) (u : 0 < t₀) (w : Warm mg 0 hα bd P f t₀) :
    ∃ b : ℝ, Endpoint mg α bd P f t₀ b := by
  obtain ⟨δ,C,hδ,hC,r⟩ := w
  obtain ⟨p,n,K,hp,hn,hK,v⟩ := CoolSample.cost mg hg reg hα bd
  have z (T : ℝ) (ht : T ∈ Ioc (0:ℝ) t₀) (L : ℝ) (hl : 1 ≤ L) :
      Error bd P (q mg 0 α 0) L (f T) (C/L^δ+K*L^n*T^p) :=
    SampleEstimate.change op hl (r T ht L hl _ (Or.inl rfl)) (v T ht.1 L hl)
  have a : Match (mean bd (q mg 0 α 0)) f C δ K n p t₀ :=
    fun T ht L hl => mean_bound op hl (z T ht L hl)
  obtain ⟨b,b'⟩ := CoolLimit.limit a hδ hp u
  obtain ⟨B,hB,j⟩ := CoolLimit.power a hC hK hδ hp hn u b'
  exact ⟨b,b',⟨_,B,by positivity,hB,j⟩,δ,C,hδ,hC,fun L hl =>
    passage op hl hp u b' (fun T ht => z T ht L hl)⟩

variable [Nonempty d]

theorem smooth (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g)) (reg : Regular g 0)
    (hα : 0 < α) (A : Partition U) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (sm : Smooth (region D)) (u : 0 < t₀) :
    ∃ b : ℝ, Endpoint mg α bd (Sections D)
      (difference (Continuum.GraphArea.area A) g α) t₀ b :=
  exists_endpoint hg reg op u (SampleRemainder.smooth mg hg reg hα A op bd sm t₀)

omit [Nonempty d] in
theorem poly (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g)) (reg : Regular g 0)
    (hα : 0 < α) (A : CrossPoly.Cover (region D)) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (ro : interior (closure (region D)) = region D) (u : 0 < t₀) :
    ∃ b : ℝ, Endpoint mg α bd True (difference (CrossPoly.area A) g α) t₀ b :=
  exists_endpoint hg reg op u (SampleRemainder.poly mg hg reg hα A op bd ro t₀)

#print axioms exists_endpoint
#print axioms smooth
#print axioms poly

end Lattice.CoolEndpoint
