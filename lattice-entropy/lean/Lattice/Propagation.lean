module

public import Lattice.LayerFactor
public import Lattice.RationalDegree
public import Lattice.CropBox

/-!
# Propagation and symbols of spatially local multipliers
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace ContinuousLinearMap UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp
open Lattice.Symbol Lattice.LatticeFourier
open Lattice.CropBox (Grid)
open Lattice.RationalDegree (Band)
namespace Lattice.Propagation

variable {d : Type*} [Fintype d] {r s : ℕ}
  {A B : Space d →L[ℂ] Space d} {f g : UnitAddTorus d → ℂ}

def Near (r : ℕ) (i j : Grid d) : Prop := ∀ u, |j u-i u| ≤ (r:ℤ)

def Local (A : Space d →L[ℂ] Space d) (r : ℕ) : Prop :=
  ∀ (x y : Space d) (i : Grid d), (∀ j, Near r i j → x j = y j) → A x i = A y i

def Acts (A : Space d →L[ℂ] Space d) (f : UnitAddTorus d → ℂ) : Prop :=
  ∀ x : Space d, ∀ᵐ t, toTorus d (A x) t = f t * toTorus d x t

def Narrow (f : UnitAddTorus d → ℂ) (r : ℕ) : Prop :=
  ∃ A : Space d →L[ℂ] Space d, Acts A f ∧ Local A r

omit [Fintype d] in
theorem near_add {i j k : Grid d} (h : Near r i j) (t : Near s j k) : Near (r+s) i k := by
  intro a
  have g := abs_le.mp (h a)
  have q := abs_le.mp (t a)
  rw [abs_le]
  omega

omit [Fintype d] in
theorem local_mono (h : Local A r) (u : r ≤ s) : Local A s := by
  intro x y i e
  exact h x y i fun j hj => e j (fun a => (hj a).trans (by exact_mod_cast u))

omit [Fintype d] in
theorem local_mul (h : Local A r) (k : Local B s) : Local (A ∘L B) (r+s) := by
  intro x y i e
  exact h _ _ _ fun j hj => k x y j fun l hl => e l (near_add hj hl)

theorem acts_mul (h : Acts A f) (k : Acts B g) : Acts (A ∘L B) (fun x => f x*g x) := by
  intro x
  filter_upwards [h (B x),k x] with t ht kt
  rw [comp_apply,ht,kt,mul_assoc]

theorem mon (h : Narrow f r) (u : r ≤ s) : Narrow f s :=
  let ⟨A,a,b⟩ := h
  ⟨A,a,local_mono b u⟩

theorem mul (h : Narrow f r) (k : Narrow g s) : Narrow (fun x => f x*g x) (r+s) := by
  obtain ⟨A,a,b⟩ := h
  obtain ⟨B,c,e⟩ := k
  exact ⟨_,acts_mul a c,local_mul b e⟩

theorem scalar (c : ℂ) : Narrow (fun _ : UnitAddTorus d => c) 0 := by
  refine ⟨c • (ContinuousLinearMap.id ℂ (Space d)),?_,?_⟩
  · intro x
    rw [smul_apply,id_apply,map_smul]
    filter_upwards [Lp.coeFn_smul c (toTorus d x)] with t ht
    rw [ht,Pi.smul_apply,smul_eq_mul]
  · intro x y i e
    simp only [smul_apply,id_apply,lp.coeFn_smul,Pi.smul_apply,e i (by intro u; simp)]

theorem add (h : Narrow f r) (k : Narrow g r) : Narrow (fun x => f x+g x) r := by
  obtain ⟨A,a,b⟩ := h
  obtain ⟨B,c,e⟩ := k
  refine ⟨A+B,?_,?_⟩
  · intro x
    rw [add_apply,map_add]
    filter_upwards [Lp.coeFn_add (toTorus d (A x)) (toTorus d (B x)),a x,c x] with t ht g₁ g₂
    rw [ht,Pi.add_apply,g₁,g₂,add_mul]
  · intro x y i h
    simp only [add_apply,lp.coeFn_add,Pi.add_apply,b x y i h,e x y i h]

theorem band {a : UnitAddTorus d → ℝ} {p : ℝ → ℝ}
    (h : Narrow (fun t => (a t:ℂ)) r) (hn : Band p s) :
    Narrow (fun t => (p (a t):ℂ)) (r*s) := by
  induction hn with
  | const c => rw [Nat.mul_zero];exact scalar _
  | var => rw [Nat.mul_one];exact h
  | add _ _ i j => simp only [Complex.ofReal_add];exact add i j
  | mul _ _ i j => simp only [Complex.ofReal_mul,Nat.mul_add];exact mul i j
  | mono _ l i => exact mon i (Nat.mul_le_mul_left _ l)

theorem injective (h : Acts A f) (pos : ∀ t, f t ≠ 0) : Function.Injective A := by
  intro x y e
  apply (toTorus d).injective
  apply Lp.ext
  filter_upwards [h x,h y] with t a b
  rw [e,b] at a
  exact mul_left_cancel₀ (pos t) a.symm

theorem unique (h : Acts A f) (g : Acts B f) : A = B := by
  ext x : 1
  apply (toTorus d).injective
  apply Lp.ext
  filter_upwards [h x,g x] with t a b
  exact a.trans b.symm

theorem op_acts {a : UnitAddTorus d → ℝ} (ha : Occupation a) :
    Acts (op ha) (fun t => (a t:ℂ)) := by
  intro x
  rw [intertwine]
  exact multiplier_acts ha (toTorus d x)

#print axioms band

end Lattice.Propagation
