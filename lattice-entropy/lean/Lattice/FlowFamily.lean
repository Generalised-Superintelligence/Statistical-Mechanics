module

public import Lattice.FlowCrops
public import Lattice.CropRate
public import Lattice.CropRemainderPoly

/-!
# Uniformity in temperature for the variance-subtracted trace
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
open Lattice.Crystal Lattice.Rescale Lattice.ConvexSample Lattice.CropBox
open Lattice.CropRemainder Lattice.CropDrift Lattice.CropGeometry
open Lattice.FlowCrops (Rank Response)
open Lattice.Atoms (region)
open Continuum.GraphWindow (Smooth Patch)
open Continuum.GraphWeights (Partition)
namespace Lattice.FlowFamily

universe v
variable {d : Type v} [Fintype d] {e : UnitAddTorus d → ℝ} {D : Set (d → ℝ)}
    {bd : Bornology.IsBounded D} {μ α t₀ β : ℝ} {b : ℝ → ℝ}

/-- The response and the rank estimates can be supplied independently.
The rank constant may depend on both the Schatten order and the loss. -/
structure Bounds (me : Measurable e) (μ t₀ : ℝ) (bd : Bornology.IsBounded D) : Prop where
  rank : ∀ p ∈ Ioo (0:ℝ) 1, ∀ σ : ℝ, 0 < σ → ∃ W ≥ 1, ∀ T ∈ Ioc (0:ℝ) t₀,
    Rank (Cooling.valid me μ T) p σ W
  response : ∃ k n A : ℝ, 0 < k ∧ 0 ≤ n ∧ 0 ≤ A ∧ ∀ T ∈ Ioc (0:ℝ) t₀,
    Response (Cooling.valid me μ T) bd k n A

def Limits (me : Measurable e) (μ : ℝ) (hα : 0 < α)
    (bd : Bornology.IsBounded D) (b : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T →
    Tendsto (mean bd (q me μ α T)) atTop (𝓝 (b T)) ∧
    Tendsto (mean bd (m me μ hα T)) atTop (𝓝 (b T))

theorem inputs (me : Measurable e) (he : ContDiff ℝ ∞ (e ∘ Angular.wrap))
    (hα : 0 < α) (lim : Limits me μ hα bd b) (h : Bounds me μ t₀ bd) :
    ∃ σ K : ℝ, 0 < σ ∧ 0 ≤ K ∧ ∀ T ∈ Ioc (0:ℝ) t₀,
      CropRate.Input bd (uniformConstant α) σ K (q me μ α T) (b T) ∧
      CropRate.Input bd (uniformConstant α) σ K (m me μ hα T) (b T) := by
  obtain ⟨k,n,A,hk,hn,hA,flat⟩ := h.response
  obtain ⟨p,hp,σ,K,hσ,hK,step⟩ := FlowCrops.transfer.{v} hα hk hn hA
  obtain ⟨W,hW,rank⟩ := h.rank p hp σ hσ
  refine ⟨σ,W*K,hσ,by positivity,?_⟩
  intro T hT
  obtain ⟨x,y⟩ := step _ bd hW (rank T hT) (flat T hT)
  obtain ⟨u,v'⟩ := lim T hT.1
  exact ⟨⟨q_empty ..,q_invariant me μ α T,q_subextensive me he hα hT.1,
      fun U => (uniform_abs_bound me μ hα T U).1,x,u⟩,
    ⟨m_empty ..,m_invariant me μ T hα,m_subextensive me he hα hT.1,
      fun U => (uniform_abs_bound me μ hα T U).2,y,v'⟩⟩

def Average (bd : Bornology.IsBounded D) (f : Finset (Grid d) → ℝ) (L a ε : ℝ) :=
  avgError bd f L a ≤ ε ∧ |mean bd f L-a| ≤ ε

theorem average (me : Measurable e) (he : ContDiff ℝ ∞ (e ∘ Angular.wrap))
    (hα : 0 < α) (geom : Regular D bd)
    (lim : Limits me μ hα bd b) (h : Bounds me μ t₀ bd) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ T ∈ Ioc (0:ℝ) t₀, ∀ L : ℝ, 1 ≤ L →
      Average bd (q me μ α T) L (b T) (C/L^δ) ∧
      Average bd (m me μ hα T) L (b T) (C/L^δ) := by
  obtain ⟨σ,K,hσ,hK,est⟩ := inputs me he hα lim h
  obtain ⟨δ,C,p,c,u⟩ := CropRate.average geom (uniformConstant_nonneg α) hσ hK
  exact ⟨δ,C,p,c,fun T ht L hl =>
    ⟨u _ _ (est T ht).1 L hl,u _ _ (est T ht).2 L hl⟩⟩

theorem sample (me : Measurable e) (he : ContDiff ℝ ∞ (e ∘ Angular.wrap))
    (hα : 0 < α) (geom : Regular D bd) (short : Short bd β) (hp : 0 < β) (hs : β ≤ 1/4)
    (lim : Limits me μ hα bd b) (h : Bounds me μ t₀ bd) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ T ∈ Ioc (0:ℝ) t₀, ∀ L : ℝ, 1 ≤ L →
      ∀ θ ∈ unitCell,
      |areaInv d L*q me μ α T (sites bd L θ)-b T| ≤ C/L^δ ∧
      |areaInv d L*m me μ hα T (sites bd L θ)-b T| ≤ C/L^δ := by
  obtain ⟨σ,K,hσ,hK,est⟩ := inputs me he hα lim h
  obtain ⟨δ,C,p,c,u⟩ := CropRate.sample geom short hp hs (uniformConstant_nonneg α) hσ hK
  exact ⟨δ,C,p,c,fun T ht L hl θ hθ =>
    ⟨u _ _ (est T ht).1 L hl θ hθ,u _ _ (est T ht).2 L hl θ hθ⟩⟩

#print axioms average
#print axioms sample

theorem smooth_limits (me : Measurable e) (he : ContDiff ℝ ∞ (e ∘ Angular.wrap))
    (hα : 0 < α) (op : IsOpen D) (sm : Smooth (region D))
    {S : Finset (Patch (region D))} (A : Partition S) :
    Limits me μ hα bd (fun T => coefficient e μ α T A) := by
  intro T ht
  exact ⟨q_mean_limit me he hα ht A op bd sm,m_mean_limit me he hα ht A op bd sm⟩

theorem poly_limits (me : Measurable e) (he : ContDiff ℝ ∞ (e ∘ Angular.wrap))
    (hα : 0 < α) (op : IsOpen D) (A : CrossPoly.Cover (region D))
    (reg : interior (closure (region D)) = region D) :
    Limits me μ hα bd (fun T => CropRemainderPoly.coefficient e μ α T A) := by
  intro T ht
  exact ⟨CropRemainderPoly.q_mean_limit me he hα ht A op bd reg,
    CropRemainderPoly.m_mean_limit me he hα ht A op bd reg⟩

#print axioms smooth_limits
#print axioms poly_limits

end Lattice.FlowFamily
