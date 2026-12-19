module

public import Dipolar.LabelSlope
public import Dipolar.SquareMotion

/-!
# Reflection of a stripe through a lattice site
-/

@[expose] public section
noncomputable section
open Dipolar.PlaneKernel Dipolar.GibbsEnergy Dipolar.SquareMotion
open Thermal.SquareSignal Thermal.Patterns Thermal.StripeSignal
namespace Dipolar.StripeReflection

def negate (b : Bool) (i : ℤ) := if b then -i else i

def offset (b : Bool) (h : ℕ) (a : ℤ) := if b then (h:ℤ)-1-a else a

def plane (b : Bool × Bool) (i : Plane) : Plane := ![negate b.1 (i 0),negate b.2 (i 1)]

def image (b : Bool × Bool) (y : State) : State := fun i => y (plane b i)

theorem reflect_point (b : Bool × Bool) (i : Plane) :
    reflect b (point i) = point (plane b i) := rfl

theorem inverse (b : Bool × Bool) (a : Site) : reflect b (reflect b a) = a :=
  (reflect b).left_inv a

theorem quotient {h : ℕ} (p : 0 < h) (i a : ℤ) (b : Bool) :
    (negate b i + a) / (h:ℤ) = negate b ((i + offset b h a) / (h:ℤ)) := by
  cases b
  · rfl
  have d : (0:ℤ) < h := by exact_mod_cast p
  simp only [negate,offset,ite_true]
  have w := (Int.ediv_eq_iff_of_pos d).mp (rfl :
    (i+((h:ℤ)-1-a)) / (h:ℤ) = (i+((h:ℤ)-1-a)) / (h:ℤ))
  rw [Int.ediv_eq_iff_of_pos d,neg_mul]
  omega

theorem value {h : ℕ} (p : 0 < h) (t : Bool) (i j a b : ℤ) (u v : Bool) :
    stripe h t ![negate u i+a,negate v j+b] = stripe h t ![i+offset u h a,j+b] := by
  unfold stripe phase
  apply decide_eq_decide.mpr
  change ((negate u i+a) / (h:ℤ) + (if t then negate v j+b else 0)) % 2 = 1 ↔
    ((i+offset u h a)/(h:ℤ) + (if t then j+b else 0)) % 2 = 1
  rw [quotient p]
  cases t <;> cases u <;> cases v <;> simp only [negate,ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem permute {h : ℕ} {t : Bool} {y : State} (p : 0 < h)
    (e : orbit h t y) (b : Bool × Bool) : orbit h t (image b y) := by
  obtain ⟨v,a,rfl⟩ := e
  cases v
  · refine ⟨false,![offset b.1 h (a 0),a 1],?_⟩
    funext i
    exact value p t (i 0) (i 1) (a 0) (a 1) b.1 b.2
  · refine ⟨true,![a 0,offset b.2 h (a 1)],?_⟩
    funext i
    exact value p t (i 1) (i 0) (a 1) (a 0) b.2 b.1

end Dipolar.StripeReflection
