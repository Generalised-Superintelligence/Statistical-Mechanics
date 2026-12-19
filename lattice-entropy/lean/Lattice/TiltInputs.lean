module

public import Lattice.TiltMass

/-!
# From scalar probes to the two spatial correlation estimates
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp ENNReal
open Lattice.Symbol Lattice.CropBox
open Lattice.WarmCut (Operator cutPoint cutPoint_inner cutPoint_norm mask_rank_sum mask_adjoint)
open Lattice.SiteMask (Space mask mask_apply)
open Lattice.FlowSpatial (cut)
open Lattice.FlowHessian (frame current dressed)
open Lattice.LatticeFourier (Torus op toTorus)
open Continuum.CompressionPair (push pull)
open Lattice.TiltFrame (Data shift root image)
open Continuum.PencilBound (Effect)
open Continuum.ResolventPath (res)
open Continuum.RealResolvent (price)
open Continuum.WavePrice (logWeight)
open Continuum.SquareFTC (unit)
open NormedSpace (exp)
open Lattice.SiteDiagonal (Acts)
open Continuum.SeparableResponse (attenuation)
open Lattice.TiltGram (weights)
open Lattice.TiltProfile
open Lattice.TiltCorners (mass)
open Lattice.FlowVariance (overlap)
open Lattice.HilbertToll (Bound)
open Lattice.TiltTransfer (Orbit Close)
open Lattice.TiltAlgebra (bracket)
open Lattice.TiltConclusion (Setup Approx)
open Lattice.TiltProbes (Probes Edge)
namespace Lattice.TiltInputs

universe v
variable {d : Type v} [Fintype d] {s : UnitAddTorus d → ℝ}
    {X Y Z : Finset (Grid d)} {f S V : Operator (Grid d)} {u t z c a b : ℝ}

def tag (X : Finset (Grid d)) (x : Grid d) : ℝ := if x ∈ X then 1 else 0

structure Separator (X Y : Finset (Grid d)) (χ : Grid d → ℝ) : Prop where
  range : ∀ i, χ i ∈ unit
  low : ∀ i ∈ X, χ i=1
  high : ∀ i ∈ Y, χ i=0

structure Smoothed (X Y : Finset (Grid d)) (w g u v m : Grid d → ℝ) (z : ℝ) : Prop where
  level : Level z g
  x : ∀ i, u i ∈ unit
  y : ∀ i, v i ∈ unit
  mask : ∀ i, m i ∈ unit
  equal : ∀ i, m i ≠ 1 → w i=g i ∧ tag X i=u i ∧ tag Y i=v i

omit [Fintype d] in
theorem contraction {u : Grid d → ℝ} (h : ∀ i, u i ∈ unit) (a : Acts f u) :
    ‖f‖ ≤ 1 :=
  SiteDiagonal.norm a zero_le_one fun i => by rw [abs_of_nonneg (h i).1];exact (h i).2

theorem tagged (X : Finset (Grid d)) : Acts (cut X) (tag X) := by
  intro x i
  by_cases e : i ∈ X <;> simp [cut,tag,e]

theorem probes {w g u v m : Grid d → ℝ} (s : Smoothed X Y w g u v m z)
    {U W M : Operator (Grid d)} (hu : Acts U u) (hv : Acts W v) (hm : Acts M m) :
    Probes (cut X) (cut Y) U W M := by
  refine ⟨SiteMask.norm_mask_le _,SiteMask.norm_mask_le _,contraction s.x hu,contraction s.y hv,
    contraction s.mask hm,?_,?_⟩
  · have h := SiteDiagonal.sub (tagged X) hu
    apply SiteDiagonal.eq (SiteDiagonal.mul h hm) h
    intro i
    by_cases e : m i=1
    · rw [e,mul_one]
    rw [(s.equal i e).2.1,sub_self,zero_mul]
  · have h := SiteDiagonal.sub (tagged Y) hv
    apply SiteDiagonal.eq (SiteDiagonal.mul hm h) h
    intro i
    by_cases e : m i=1
    · rw [e,one_mul]
    rw [(s.equal i e).2.2,sub_self,mul_zero]

theorem screen {w g u v m : Grid d → ℝ} (s : Smoothed X Y w g u v m z)
    {A M : Operator (Grid d)} (hf : Acts f w) (ha : Acts A g) (hm : Acts M m) :
    TiltLocal.Screen f A M := by
  have r := SiteDiagonal.sub (root_acts hf) (root_acts ha)
  have b := SiteDiagonal.sub (shift_acts hf) (shift_acts ha)
  have l : M*(root f-root A)=root f-root A := by
    apply SiteDiagonal.eq (SiteDiagonal.mul hm r) r
    intro i
    by_cases e : m i=1
    · rw [e,one_mul]
    rw [(s.equal i e).1,sub_self,mul_zero]
  have q : M*(shift f-shift A)=shift f-shift A := by
    apply SiteDiagonal.eq (SiteDiagonal.mul hm b) b
    intro i
    by_cases e : m i=1
    · rw [e,one_mul]
    rw [(s.equal i e).1,sub_self,mul_zero]
  exact ⟨l,(SiteDiagonal.commute r hm).eq.trans l,q,(SiteDiagonal.commute b hm).eq.trans q,
    SiteDiagonal.commute hm (root_acts (SiteDiagonal.neg ha))⟩

theorem setup (hs : Occupation s) {w χ : Grid d → ℝ} (sep : Separator X Y χ)
    (h : Level z w) (hz : -1 < z) (hf : Acts f w) (hS : Acts S χ) :
    Setup (op hs) f (TiltResolve.solve (TiltGram.map hs) (shift f)) S (cut X) (cut Y) (price z) := by
  refine ⟨data hs h hz hf,SiteMask.norm_mask_le _,SiteMask.norm_mask_le _,?_,?_,
    contraction sep.range hS,SiteDiagonal.commute hS (shift_acts hf),SiteDiagonal.commute hS (root_acts hf)⟩
  · apply SiteDiagonal.eq (SiteDiagonal.mul (SiteDiagonal.single X) hS) (SiteDiagonal.single X)
    intro i
    by_cases e : i ∈ X
    · simp [e,sep.low i e]
    simp [e]
  · apply SiteDiagonal.zero (SiteDiagonal.mul hS (SiteDiagonal.single Y))
    intro i
    by_cases e : i ∈ Y
    · simp [e,sep.high i e]
    simp [e]

#print axioms setup
#print axioms screen

/-- The input to the small-temperature argument. The smooth functions
need no spectral or differentiability assumptions once these bounds hold. -/
def Transfer (hs : Occupation s) (X Y : Finset (Grid d)) (w : Grid d → ℝ) (S : Operator (Grid d))
    (z a : ℝ) : Prop :=
  ∃ (g u v m : Grid d → ℝ) (F U W M J : Operator (Grid d)),
    Smoothed X Y w g u v m z ∧ Acts F g ∧ Acts U u ∧ Acts W v ∧ Acts M m ∧
    Edge M (bracket S (op hs)) a ∧ Orbit J ∧
    Bound (FlowConjugate.defect F J (op hs)) a ∧
    Bound (J*F-F*J) a ∧ Bound (J*S-S*J) a ∧ Bound (J*M-M*J) a ∧
    Bound (J*U-U*J) a ∧ Bound (J*W-W*J) a

def Estimate (hs : Occupation s) (X Y : Finset (Grid d)) (w : Grid d → ℝ)
    (z a b : ℝ) : Prop :=
  ∃ (χ : Grid d → ℝ) (S : Operator (Grid d)), Separator X Y χ ∧ Acts S χ ∧
    Bound (bracket S (op hs)) b ∧
    (Bound (bracket S (op hs)) a ∨ Transfer hs X Y w S z a)

theorem zero_orbit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Orbit (0 : H →L[ℂ] H) := by
  intro r
  rw [smul_zero,NormedSpace.exp_zero]
  exact norm_id_le

theorem response (hs : Occupation s) (xy : Disjoint X Y) (xz : Disjoint X Z)
    (yz : Disjoint Y Z) (hu : u ∈ unit) (ht : t ∈ unit) (hz : -1 < z)
    (h : Estimate hs X Y (logProfile X Y Z u t z) z a b) (c : ℝ) :
    let r := 500*price z^15*a
    ‖c • (FlowResponse.pair hs X Y Z z u t - attenuation z u t • (overlap s X Y : ℂ))‖ ≤
      |c| * price z^2 * (r*(2*b+r)) := by
  obtain ⟨χ,S,sep,hS,k,alt⟩ := h
  obtain ⟨f,hf⟩ := exists_tilt (level X Y Z hu ht z) hz
  have q := setup hs sep (level X Y Z hu ht z) hz hf hS
  have h0 : Bound (cut X*op hs*cut Y) b := by
    have u := HilbertToll.right (HilbertToll.left k q.x) q.y
    rw [TiltConclusion.reduce q.on q.off,one_mul,one_mul] at u
    exact u
  rcases alt with j|j
  · have hx : Orbit (0 : Operator (Grid d)) := zero_orbit
    exact TiltMass.response hs xy xz yz hu ht hz hf hx (TiltConclusion.screened q j) h0 c
  obtain ⟨g,U,W,m,F,L,R,M,J,sm,hg,hl,hr,hm,e,o,i,j,l,r,x,y⟩ := j
  have w : Approx (op hs) f S (cut X) (cut Y) J F
      (TiltResolve.solve (TiltGram.map hs) (shift F)) L R M (price z) a :=
    ⟨data hs sm.level hz hg,SiteDiagonal.commute hS (shift_acts hg),
      SiteDiagonal.commute hS (root_acts hg),screen sm hf hg hm,probes sm hl hr hm,e,o,i,j,l,r,x,y⟩
  exact TiltMass.response hs xy xz yz hu ht hz hf o (TiltConclusion.comparison q w) h0 c

#print axioms response

end Lattice.TiltInputs
