module

public import Dipolar.CheckerTheorem
public import Dipolar.IntegerFilter
public import Dipolar.FirstIntegral

/-!
# Ordinary stripes of arbitrary width

Vanishing mixed differences leave one varying coordinate. We record
the two-sided lines with constant transverse direction as explicit
periodic samples and identify their anti-periods.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open Dipolar.PlaneKernel Dipolar.Stationary Dipolar.AxialSum
open Dipolar.Board (coord rotate Phase coords)
open Dipolar.Neighbours
namespace Dipolar.StripeGeometry

def profile (v : Bool) (x : Config) := ∀ a, x a = x (along v (coord v a))
def flat (x : Config) := ∀ a, D (spin 0) (shift a x) = 0

variable {x : Config} {v : Bool} {k : ℕ}

theorem split (z : flat x) : profile false x ∨ profile true x := by
  have e (i j : ℤ) : (StaircaseChecks.spin (x (i,j)):ℝ) = spin (i,j) x := by
    cases a : x (i,j) <;> norm_num [spin,StaircaseChecks.spin,a]
  have h (i j : ℤ) : StaircaseChecks.spin (x (i+1,j+1)) - StaircaseChecks.spin (x (i,j+1)) =
      StaircaseChecks.spin (x (i+1,j)) - StaircaseChecks.spin (x (i,j)) := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_sub,Int.cast_sub,e,e,e,e]
    have u := z (i,j)
    simp only [D,spin_shift,zero_add,Corners.east,Corners.north,Prod.mk_add_mk,
      add_comm (1:ℤ)] at u
    linarith only [u]
  rcases StaircaseChecks.zero_mixed_difference_rigidity (fun i j => x (i,j)) h with u|u
  · exact Or.inr (fun a => u a.1 a.2)
  · exact Or.inl (fun a => u a.1 a.2)

theorem cancellation (u : profile v x) (i j : ℤ) :
    spin (i,j) x = spin (i,0) x + spin (0,j) x - spin 0 x := by
  have e (a : Site) : spin a x = spin (along v (coord v a)) x := by rw [spin,spin,u a]
  rw [e (i,j),e (i,0),e (0,j)]
  cases v <;> simp [coord,along,show ((0:ℤ),(0:ℤ)) = (0:Site) by rfl]

theorem flat_of_profile (u : profile v x) : flat x := by
  rintro ⟨i,j⟩
  simp only [D,spin_shift,zero_add,Corners.east,Corners.north,Prod.mk_add_mk,
    add_comm (1:ℤ)]
  rw [cancellation u (i+1) (j+1),cancellation u (i+1) j,cancellation u i (j+1),
    cancellation u i j]
  ring

theorem constant (u : profile v x) : LineLaw.frozen (shift (along (!v) 1)) bit x := by
  intro n
  rw [← shift_neg,iterate,iterate,smul_neg,← along_nat]
  have e (i : ℤ) : bit (shift (along (!v) i) x) = bit x := by
    rw [bit,shift_apply,zero_add,u]
    cases v <;> rfl
  rw [← along_neg,e,e]
  trivial

variable (p : 0 < k)

def sample (p : 0 < k) (v : Bool) (y : Phase k) : Config :=
  fun a => ((rotate p ^ coord v a) y).2

theorem coord_along (v : Bool) (i : ℤ) : coord v (along v i) = i := by
  cases v <;> rfl

theorem coord_add (v : Bool) (a b : Site) : coord v (a+b) = coord v a + coord v b := by
  cases v <;> rfl

theorem patterned (v : Bool) (y : Phase k) : profile v (sample p v y) := by
  intro a
  simp only [sample,coord_along]

theorem translate (v : Bool) (a : Site) (y : Phase k) :
    shift a (sample p v y) = sample p v ((rotate p ^ coord v a) y) := by
  ext b
  rw [shift_apply,sample,coord_add,zpow_add,Equiv.Perm.mul_apply]
  rfl

theorem orbit (v : Bool) (y : Phase k) :
    sample p v y ∈ LineLaw.orbit (shift (along v 1)) bit p y := by
  intro m n
  rw [OrbitWidth.full_trace,sample,coord_along,Board.read_phase]

theorem explicit (u : profile v x) {y : Phase k}
    (r : x ∈ LineLaw.orbit (shift (along v 1)) bit p y) : x = sample p v y := by
  funext a
  rw [u a,patterned p v y a]
  obtain ⟨m,n,h⟩ : ∃ m n : ℕ, coord v a = (n:ℤ)-m :=
    ⟨(-(coord v a)).toNat,(coord v a).toNat,by omega⟩
  rw [h,← OrbitWidth.full_trace v x,← OrbitWidth.full_trace v (sample p v y)]
  exact (r m n).trans (orbit p v y m n).symm

theorem anti (v : Bool) (y : Phase k) (a : Site) :
    spin (a + along v k) (sample p v y) = -spin a (sample p v y) := by
  have e (b : Site) : spin b (sample p v y) = Board.color ((rotate p ^ coord v b) y) := rfl
  rw [e,e,coord_add,coord_along,add_comm,zpow_add,zpow_natCast,Equiv.Perm.mul_apply,
    Board.full_turn]
  cases h : ((rotate p ^ coord v a) y).2 <;> norm_num [Board.color,h]

end Dipolar.StripeGeometry
