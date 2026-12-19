module

public import Continuum.AxisSection

/-!
# A common bound for ordinary and unequal box increments
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory Function
open scoped Classical InnerProductSpace ENNReal Pointwise
open Continuum.GraphWindow (Smooth)
open Continuum.GraphTube (Thin)
open Continuum.Band (Window move)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Directions (Sphere)
open Continuum.WindowVariation (Variation)
open Continuum.Rectangles (box)
open Continuum.PlaneMask (mask below)
open Continuum.TwoFaces (flip pair total)
open Continuum.MixedWindow (Cuts combined)
open Continuum.UniformMixed (Gap)
open Continuum.MixedSlice (diff remainder)
open Continuum.MixedBound (Control)
open Continuum.AxisSlab (outer slab first last middle)
open Continuum.WidthOperator (Valid applyAll slope delta)
open Continuum.WidthChange (Curvature second)
open Continuum.AxisSection (axis sectionValue)
namespace Continuum.NormalMix

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X Y Z Γ W : Window E} {n : ℕ} {α η K R M r s t a L : ℝ}
variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
variable {w : ι → ℝ} {i : ι} {u : Sphere E}

def estimate (α : ℝ) (Γ : Window E) (M : ℝ) :=
  ∀ w : ι → ℝ, Valid w → ∀ (i : ι) (x y z : ℝ),
    0 ≤ x → 1 ≤ y-x → y ≤ z → z ≤ 4 →
    |sectionValue b α Γ w i z + sectionValue b α Γ w i (y-x) -
      (sectionValue b α Γ w i y + sectionValue b α Γ w i (z-x))| ≤ M

variable {x y z : ℝ}

omit [FiniteDimensional ℝ E] in
theorem cuts (p : 0 ≤ x) (q : 1 ≤ y-x) (j : y ≤ z) (k : z ≤ 4)
    (v : Valid w) (i : ι) :
    Cuts (outer b) (slab b w i 0 x) (slab b w i y z) (slab b w i x y) := by
  refine ⟨?_,AxisSlab.separate b w i (by linarith),AxisSlab.separate b w i le_rfl,
    (AxisSlab.separate b w i le_rfl).symm⟩
  exact union_subset (union_subset (AxisSlab.cover b w i le_rfl (by linarith) v)
    (AxisSlab.cover b w i (by linarith) k v)) (AxisSlab.cover b w i p (by linarith) v)

omit [FiniteDimensional ℝ E] in
theorem gap (w : ι → ℝ) (i : ι) (q : 1 ≤ y-x) (z : ℝ) :
    Gap (slab b w i 0 x) (slab b w i y z) 1 := by
  intro s h t k
  have j := ((AxisSlab.member b w i 0 x s).mp h).1.2
  have l := ((AxisSlab.member b w i y z t).mp k).1.1
  have u := abs_real_inner_le_norm (b i) (t-s)
  rw [inner_sub_right,b.norm_eq_one,one_mul,← dist_eq_norm,dist_comm] at u
  linarith [le_abs_self (⟪b i,t⟫_ℝ-⟪b i,s⟫_ℝ)]

theorem identity (h : 0 < α) (Γ : Window E) (w : ι → ℝ) (i : ι)
    (p : 0 ≤ x) (q : 1 ≤ y-x) (j : y ≤ z) :
    remainder α Γ (slab b w i 0 x) (slab b w i y z) (slab b w i x y) =
      sectionValue b α Γ w i z + sectionValue b α Γ w i (y-x) -
      (sectionValue b α Γ w i y + sectionValue b α Γ w i (z-x)) := by
  let A := slab b w i 0 x
  let B := slab b w i y z
  let C := slab b w i x y
  have u : Band.union A C = slab b w i 0 y := AxisSlab.join b w i p (by linarith)
  have v : Band.union B C = slab b w i x z := by
    rw [show Band.union B C = Band.union C B from Rectangles.ext (fun _ => or_comm)]
    exact AxisSlab.join b w i (by linarith) j
  have l : combined A B C = slab b w i 0 z := by
    rw [show combined A B C = Band.union A (Band.union B C) from
      Rectangles.ext (fun _ => or_assoc),v]
    exact AxisSlab.join b w i p (by linarith)
  change remainder α Γ A B C = _
  rw [remainder,diff,l,u,v]
  simp only [C,slab,TraceExcess.move h,sub_zero,sectionValue]

theorem uniform (p : 0 < α) (h : Smooth Γ.region) (d : Module.finrank ℝ E = n+1) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧ ∀ {r : ℝ}, 1 ≤ r →
      estimate b α (scale Γ r) (K*r^n*r^(-η)) := by
  obtain ⟨R,_,f⟩ := GrowingMask.radius (outer b)
  have m : (outer b).region ⊆ closedBall (0:E) R :=
    fun x j => mem_closedBall.mpr (by simpa using f x j)
  obtain ⟨η,K,a,k,g⟩ := MixedBound.control p
    (TubeVariation.variation (BoxTube.origin b _ R) m) h d (2*BoxTube.cost E ι R)
  refine ⟨η,K,a,k,?_⟩
  intro r l w j i x y z z₁ z₂ z₃ z₄
  rw [← identity b p _ w i z₁ z₂ z₃]
  have e := cuts b z₁ z₂ z₃ z₄ j i
  have o := e.inside.trans m
  exact g e (TubeVariation.variation (AxisSlab.thin b w i 0 x R)
      (fun _ v => o (Or.inl (Or.inl v))))
    (TubeVariation.variation (AxisSlab.thin b w i y z R)
      (fun _ v => o (Or.inl (Or.inr v))))
    (TubeVariation.variation (AxisSlab.thin b w i x y R)
      (fun _ v => o (Or.inr v))) (gap b w i z₂ z) l

def energy (α : ℝ) (Γ : Window E) (w : ι → ℝ) := value α (box b w) Γ

theorem curvature (e : estimate b α Γ M) (l : 0 ≤ M) :
    Curvature (energy b α Γ) M := by
  refine ⟨l,?_⟩
  intro w j i a p q
  have g := e w j i 1 (a+1) (a+2) zero_le_one (by linarith) (by linarith) (by linarith)
  rw [add_sub_cancel_right,show a+2-1 = a+1 by ring] at g
  exact g

end Continuum.NormalMix
