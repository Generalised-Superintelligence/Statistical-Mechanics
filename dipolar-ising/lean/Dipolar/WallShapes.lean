module

public import Dipolar.SixBounds
public import Dipolar.LocalSpectrum

/-!
# Anchored wall excitations of heights two and three
-/

@[expose] public section
noncomputable section
open Real Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.TiedBackground Dipolar.PatternTable Dipolar.WallProfile
open Dipolar.WallSpectrum (energy rate)
open Dipolar.GibbsStability (exchange)
open Dipolar.WallIsolation (anchor)
open Dipolar.SixSpin (price)
open scoped Classical
namespace Dipolar.WallShapes

def rows (k : Bool) : ℕ := if k then 3 else 2

def flip (x : Config) (a : Site) (k : Bool) : Config :=
  fun i => if i ∈ boxAt a 2 (rows k) then !(x i) else x i

def level (w : ℕ) (J : ℝ) (k : Bool) := if k then price w J else energy w

variable {x y : Config} {a b i : Site} {k l : Bool}

theorem different : flip x a k i ≠ x i ↔ i ∈ boxAt a 2 (rows k) := by
  by_cases v : i ∈ boxAt a 2 (rows k) <;> simp [flip,v]

theorem equal (r : reversal x y (boxAt a 2 (rows k))) : y = flip x a k := by
  funext i
  have e := r i
  cases u : x i <;> cases v : y i <;> simp [u,v] at e <;> simp [flip,u,e]

theorem square (x : Config) (a : Site) : flip x a false = BlockDefect.flip x a := by
  funext i
  simp [flip,rows,FirstExcitation.box,BlockDefect.flip]

theorem here (a : Site) (k : Bool) : a ∈ boxAt a 2 (rows k) := by
  cases k <;> simp [boxAt,rows]

theorem unique (e : flip x a k = flip x b l) : a = b ∧ k = l := by
  have h : boxAt a 2 (rows k) = boxAt b 2 (rows l) := by
    ext i
    rw [← different (x := x),e,different]
  have s := here a k
  have r := here b l
  rw [h] at s
  rw [← h] at r
  simp only [boxAt,mem_product,mem_Ico] at s r
  have v : a = b := Prod.ext (by omega) (by omega)
  subst b
  have f := congrArg Finset.card h
  cases k <;> cases l <;> simp [rows,boxAt,Int.card_Ico] at f ⊢

theorem shape {ι : Type} {f : ι → Bool} (p : Function.Injective f) :
    LocalFamily.Shape (fun x a k => flip x a (f k)) := by
  refine ⟨fun x a k => different.mpr (here _ _),⟨2,?_⟩,?_,?_⟩
  · intro x a k i v
    have h := different.mp v
    have u : rows (f k) ≤ 3 := by unfold rows; split <;> decide
    simp only [boxAt,mem_product,mem_Ico] at h
    rw [SpinWindow.inside,Prod.fst_sub,Prod.snd_sub]
    omega
  · intro x a k P q step i d
    have h := different.mp d
    have u : rows (f k) ≤ 3 := by unfold rows; split <;> decide
    simp only [boxAt,mem_product,mem_Ico] at h
    let b : Site := (a.1,a.2+1)
    have r : 2 ≤ rows (f k) := by unfold rows; split <;> decide
    have t : P b := by
      apply step a b q
      · simp [b,GridPotential.coord]
      · simp only [different,boxAt,mem_product,mem_Ico,b]; omega
    exact step b i t (by simp only [GridPotential.coord,b]; omega) d
  · intro x a b k l e
    exact ⟨(unique e).1,p (unique e).2⟩

theorem evaluate {w : ℕ} {D : Finset Site} (t : 2 ≤ w) (J : ℝ) (s : anchor w a)
    (g : Agrees D (phase w) y) (e : y = flip (phase w) a k) :
    difference J D (phase w) y = level w J k := by
  subst y
  cases k
  · apply WallSpectrum.square t J s g
    rw [← FirstExcitation.box]
    exact fun _ => different (k := false)
  · exact SixSpin.evaluate t J s g (fun _ => different (k := true))

end Dipolar.WallShapes
