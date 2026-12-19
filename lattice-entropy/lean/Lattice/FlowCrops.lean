module

public import Lattice.FlowBoth
public import Lattice.CropCurvatureCore

/-!
# From the two strip responses to the discrete second differences
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ComplexConjugate
open Continuum.LogResolvent (ell)
open Continuum.CutTrace (Represents)
open Continuum.PencilBound (Effect)
open Continuum.LogPotential (potential)
open Continuum.SquareFTC (unit)
open Lattice.Symbol
open Lattice.FlowHessian Lattice.CropBox Lattice.FlowVariance
open Continuum.SquareAverage (avg)
open Continuum.RealResolvent (price)
open Continuum.SeparableResponse (model attenuation)
open Continuum.MixedReduction (Controls Conclusion)
open Lattice.FlowSpatial (cut)
open Lattice.FlowResponse (interaction Flat)
open Continuum.RankBound (Cost)
open Continuum.MixedReduction (Criterion)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.FlowMixed (toll)
open Continuum.VarianceResolvent (variance)
open Lattice.OuterTrace (entropyM Exhausts)
open Lattice.FlowExterior (outside remainder)
open Lattice.Crystal Lattice.Rescale Lattice.ConvexSample Lattice.CropSecond
open Lattice.FlowBoth (Both)
open Lattice.Pattern (pattern)
open Continuum.WidthOperator (Valid)
namespace Lattice.FlowCrops

universe v
variable {d : Type v} [Fintype d] {a : UnitAddTorus d → ℝ} {D : Set (d → ℝ)}
  {k m A W q σ K : ℝ}

def Rank (ha : Occupation a) (q σ W : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ w, Valid w → ∀ i : d, ∀ b : ℝ, 1 ≤ b → b ≤ 2 →
    ∃ B : ℝ, toll ha (low w i b r) q B ∧ |areaInv d r| * B ≤ W*(r:ℝ)^σ

def Response (ha : Occupation a) (bd : Bornology.IsBounded D) (k m A : ℝ) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ r : ℕ, 1 ≤ r → ∀ w, Valid w →
    ∀ i : d, ∀ b : ℝ, 1 ≤ b → b ≤ 2 →
    Both ha (low w i b r) (high w i b r) (middle w i b r) (areaInv d r) r k m A ∧
    ∀ l : Grid d,
    Both ha (pattern (low w i b r) id (sites bd L θ) l)
      (pattern (high w i b r) id (sites bd L θ) l)
      (pattern (middle w i b r) id (sites bd L θ) l) (areaInv d r) r k m A

theorem assemble (ha : Occupation a) (bd : Bornology.IsBounded D)
    {F G : Finset (Grid d) → ℝ}
    (step : ∀ {X Y Z S : Finset (Grid d)} {r c B : ℝ}, 1 ≤ r →
      Disjoint X Y → Disjoint X Z → Disjoint Y Z → X ⊆ S → Disjoint Y S →
      toll ha S q B → |c| * B ≤ W*r^σ → Both ha X Y Z c r k m A →
      |c*mixed F X Y Z| ≤ W*K/r^σ ∧ |c*mixed G X Y Z| ≤ W*K/r^σ)
    (rank : Rank ha q σ W) (flat : Response ha bd k m A) :
    CropCurvature.Controls bd F σ (W*K) ∧ CropCurvature.Controls bd G σ (W*K) := by
  suffices h : ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ r : ℕ, 1 ≤ r → ∀ w, Valid w →
      ∀ i : d, ∀ b : ℝ, 1 ≤ b → b ≤ 2 →
      (|areaInv d r*CropCurvature.rawMixed F w i b r| ≤ W*K/(r:ℝ)^σ ∧
       |areaInv d r*CropCurvature.rawMixed G w i b r| ≤ W*K/(r:ℝ)^σ) ∧
      ∀ l : Grid d,
      |areaInv d r*CropCurvature.croppedMixed F (sites bd L θ) w i b r l| ≤ W*K/(r:ℝ)^σ ∧
      |areaInv d r*CropCurvature.croppedMixed G (sites bd L θ) w i b r l| ≤ W*K/(r:ℝ)^σ by
    constructor <;> intro L hl θ ht r hr w hw i b hb ub <;>
      obtain ⟨⟨x,y⟩,u⟩ := h L hl θ ht r hr w hw i b hb ub
    · exact ⟨x,fun l => (u l).1⟩
    · exact ⟨y,fun l => (u l).2⟩
  intro L hl θ ht r hr w hw i b hb ub
  obtain ⟨B,hB,cost⟩ := rank r hr w hw i b hb ub
  obtain ⟨f,g⟩ := flat L hl θ ht r hr w hw i b hb ub
  have small : (1:ℝ) ≤ r := by exact_mod_cast hr
  have xy := disjoint_low_high w i hb r
  have xz := disjoint_low_middle w i b r
  have yz := (disjoint_middle_high w i b r).symm
  have sub (l : Grid d) (X : Finset (Grid d)) :
      pattern X id (sites bd L θ) l ⊆ X := Finset.filter_subset _ _
  exact ⟨step small xy xz yz (Finset.Subset.refl _) xy.symm hB cost f,
    fun l => step small (xy.mono (sub l _) (sub l _)) (xz.mono (sub l _) (sub l _))
      (yz.mono (sub l _) (sub l _)) (sub l _) (xy.symm.mono_left (sub l _)) hB cost (g l)⟩

theorem transfer {α : ℝ} (hα : 0 < α) (hk : 0 < k) (hm : 0 ≤ m) (hA : 0 ≤ A) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∃ σ K : ℝ, 0 < σ ∧ 0 ≤ K ∧
      ∀ {d : Type v} [Fintype d] {a : UnitAddTorus d → ℝ} (ha : Occupation a)
      {D : Set (d → ℝ)} (bd : Bornology.IsBounded D) {W : ℝ}, 1 ≤ W →
      Rank ha q σ W → Response ha bd k m A →
      CropCurvature.Controls bd (remainder (SiteTrace.excess ha (entropy α)) a α) σ (W*K) ∧
      CropCurvature.Controls bd (remainder (entropyM ha hα) a α) σ (W*K) := by
  obtain ⟨q,hq,σ,K,hσ,hK,step⟩ := FlowBoth.transfer.{v} hα hk hm hA
  refine ⟨q,hq,σ,K,hσ,hK,?_⟩
  intro d hd a occ D bd W hW
  exact assemble occ bd (fun hr => step occ hr hW)

#print axioms transfer

end Lattice.FlowCrops
