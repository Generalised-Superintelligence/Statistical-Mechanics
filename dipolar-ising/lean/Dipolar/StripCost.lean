module

public import Dipolar.StripeStrip

/-!
# The two outer rows and a change of row

Read two rows from left to right. A state consists of the
background phase and two consecutive columns. The tables bound
the cost before a state is reached. Reading a state in reverse
bounds the cost still to come. Both comparisons are finite.
-/

@[expose] public section
open Finset Dipolar.StripeStencil Dipolar.StripeStrip
open scoped Classical
namespace Dipolar.StripCost

abbrev Letter := Bool × Bool
def origin : Letter := (false,false)
def index (a : Letter) := a.1.toNat + 2*a.2.toNat

def ends : List ℕ :=
  [0,120,60,60,766,1402,706,1222,586,245,766,305,716,891,776,831,
   0,591,125,596,490,1321,430,1141,180,310,425,435,180,826,305,831,
   0,120,60,60,831,370,1011,430,245,826,185,646,680,680,740,620]

def jumps : List ℕ :=
  [0,60,60,0,180,360,120,180,180,120,360,180,0,60,60,0,
   0,60,60,0,180,360,120,180,180,120,360,180,0,60,60,0,
   0,60,60,0,180,120,360,180,180,360,120,180,0,60,60,0]

def weight (jump : Bool) (v : ℕ) (a b : Letter) :=
  (if jump then jumps else ends).getD (16*v + 4*index a + index b) 0

def hit (jump : Bool) (b : Letter) := if jump then b.1 != b.2 else b.1
def floor (jump : Bool) := if jump then 240 else 740

def bill (jump : Bool) (v : ℕ) (a b c : Letter) :=
  let x : Row := ⟨a.1,b.1,c.1⟩
  let y : Row := ⟨a.2,b.2,c.2⟩
  if jump then seam v x y
  else score v blank blank x + score v blank x y

def valid (jump : Bool) (v : ℕ) (a b c : Letter) :=
  let z := bill jump v a b c
  decide (weight jump (StripeStencil.next v) b c ≤ weight jump v a b + z) &&
  decide (weight jump v b a ≤ z + weight jump (StripeStencil.next v) c b) &&
  (!hit jump b || decide (floor jump ≤ weight jump v a b + weight jump v b a))

def check (f : Letter → Bool) :=
  f (false,false) && f (true,false) && f (false,true) && f (true,true)

theorem sound {f : Letter → Bool} (h : check f = true) (a : Letter) : f a = true := by
  simp only [check,Bool.and_eq_true] at h
  rcases a with ⟨(_|_),(_|_)⟩ <;> tauto

def accepts (jump : Bool) (v : ℕ) :=
  check fun a => check fun b => check fun c => valid jump v a b c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem certified (jump : Bool) (v : ℕ) (p : v < 3) :
    weight jump v origin origin = 0 ∧ accepts jump v = true := by
  cases jump <;> interval_cases v <;> decide +kernel

theorem inequalities (jump : Bool) (v : ℕ) (p : v < 3) (a b c : Letter) :
    weight jump (StripeStencil.next v) b c ≤ weight jump v a b + bill jump v a b c ∧
    weight jump v b a ≤ bill jump v a b c + weight jump (StripeStencil.next v) c b ∧
    (hit jump b = true → floor jump ≤ weight jump v a b + weight jump v b a) := by
  have e := sound (sound (sound (certified jump v p).2 a) b) c
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true'] at e
  refine ⟨e.1.1,e.1.2,fun t => ?_⟩
  simpa [t] using e.2

end Dipolar.StripCost
