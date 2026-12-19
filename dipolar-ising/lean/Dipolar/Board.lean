module

public import Dipolar.CheckerLaw

/-!
# Finite orbits of rectangular checkerboards

A phase consists of a position in a run and a sign. One transverse
step advances the phase by exactly one full run. The longitudinal
increment is one in a finite-width pattern and zero in the limiting
stripe. Arbitrary translates permute the finite phase space.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Set Filter
open Dipolar.PlaneKernel Dipolar.AxialSum Dipolar.SpectralGap Dipolar.Stationary
open Dipolar.PlaneEnergy Dipolar.CheckerGeometry
namespace Dipolar.Board

abbrev Phase := UniformRun.Phase

def coord (v : Bool) (a : Site) := if v then a.2 else a.1
def offset (v : Bool) (k : ℕ) (step : ℤ) (a : Site) :=
  step * coord v a + k * coord (!v) a

theorem offset_add (v : Bool) (k : ℕ) (d : ℤ) (a b : Site) :
    offset v k d (a+b) = offset v k d a + offset v k d b := by
  cases v <;> simp [offset,coord] <;> ring

theorem offset_axis (v : Bool) (k : ℕ) (d i : ℤ) :
    offset v k d (along v i) = d*i := by
  cases v <;> simp [offset,coord,along]

theorem offset_cross (v : Bool) (k : ℕ) (d i : ℤ) :
    offset v k d (along (!v) i) = k*i := by
  cases v <;> simp [offset,coord,along]

theorem coords (v : Bool) (a : Site) :
    along v (coord v a) + along (!v) (coord (!v) a) = a := by
  cases v <;> simp [coord,along,Prod.mk_add_mk]

variable {k : ℕ} (p : 0 < k)

def rotate : Equiv.Perm (Phase k) := (UniformRun.shift p).toEquiv
def sample (v : Bool) (d : ℤ) (y : Phase k) : Config :=
  fun a => ((rotate p ^ offset v k d a) y).2

theorem full_turn (y : Phase k) : (rotate p ^ k) y = (y.1,!y.2) := by
  have a (b : Bool) : (rotate p ^ k) (UniformRun.last p,b) = (UniformRun.last p,!b) := by
    have e := UniformRun.from_last p b _ (UniformRun.last p).isLt
    have z : (UniformRun.last p).val+1 = k := Nat.sub_add_cancel p
    rw [z] at e
    rw [Equiv.Perm.coe_pow]
    exact e
  have e (b : Bool) : (rotate p ^ (y.1.val+1)) (UniformRun.last p,b) = (y.1,!b) := by
    rw [Equiv.Perm.coe_pow]
    exact UniformRun.from_last p b _ y.1.isLt
  have h : (rotate p ^ (y.1.val+1)) (UniformRun.last p,!y.2) = y := by
    rw [e,Bool.not_not]
  nth_rw 1 [← h]
  rw [← Equiv.Perm.mul_apply,← pow_add,add_comm k,pow_add,Equiv.Perm.mul_apply,a,
    Bool.not_not,e]

def color (y : Phase k) : ℝ := if y.2 then 1 else -1

theorem turn_sign (j : ℤ) (y : Phase k) :
    color ((rotate p ^ ((k:ℤ)*j)) y) = sign j * color y := by
  have a (z : Phase k) : color ((rotate p ^ k) z) = -color z := by
    rw [full_turn]; cases h : z.2 <;> norm_num [color,h]
  have b (i : ℤ) : color ((rotate p ^ ((k:ℤ)*(i+1))) y) =
      -color ((rotate p ^ ((k:ℤ)*i)) y) := by
    rw [mul_add,mul_one,add_comm _ (k:ℤ),zpow_add,zpow_natCast,Equiv.Perm.mul_apply,a]
  induction j using Int.induction_on with
  | zero => simp [sign_zero]
  | succ i ih => rw [b,ih,sign_add,sign_one]; ring
  | pred i ih =>
    have e := b (-(i:ℤ)-1)
    rw [sub_add_cancel,ih,sub_eq_add_neg] at e
    rw [sub_eq_add_neg,sign_add,sign_neg 1,sign_one]
    linarith only [e]

theorem patterned (v : Bool) (d : ℤ) (y : Phase k) : profile v (sample p v d y) := by
  intro i j
  change color ((rotate p ^ offset v k d (along v i + along (!v) j)) y) =
    sign j * color ((rotate p ^ offset v k d (along v i)) y)
  rw [offset_add,offset_cross,add_comm,zpow_add,Equiv.Perm.mul_apply,turn_sign]

theorem translate (v : Bool) (d : ℤ) (a : Site) (y : Phase k) :
    shift a (sample p v d y) = sample p v d ((rotate p ^ offset v k d a) y) := by
  ext b
  rw [shift_apply,sample,offset_add,zpow_add,Equiv.Perm.mul_apply]
  rfl

theorem longitudinal (v : Bool) (d i : ℤ) (y : Phase k) :
    sample p v d y (along v i) = ((rotate p ^ (d*i)) y).2 := by
  rw [sample,offset_axis]

theorem read_phase (m n : ℕ) (y : Phase k) :
    ((rotate p ^ ((n:ℤ)-m)) y).2 =
      ((⇑(UniformRun.shift p))^[n] ((⇑(UniformRun.shift p).symm)^[m] y)).2 := by
  rw [sub_eq_add_neg,zpow_add,zpow_neg,zpow_natCast,zpow_natCast,← inv_pow,
    Equiv.Perm.mul_apply,Equiv.Perm.coe_pow,Equiv.Perm.coe_pow]
  rfl

theorem orbit (v : Bool) (y : Phase k) :
    sample p v 1 y ∈ LineLaw.orbit (shift (along v 1)) bit p y := by
  intro m n
  rw [OrbitWidth.full_trace,longitudinal,one_mul,read_phase]

theorem constant (v : Bool) (y : Phase k) :
    LineLaw.frozen (shift (along v 1)) bit (sample p v 0 y) := by
  have e (m n : ℕ) := OrbitWidth.full_trace v (sample p v 0 y) m n
  have a (m n : ℕ) :
      bit ((⇑(shift (along v 1)))^[n] ((⇑(shift (along v 1)).symm)^[m] (sample p v 0 y))) =
      y.2 := by rw [e,longitudinal,zero_mul,zpow_zero]; rfl
  exact fun j => ⟨(a 0 j).trans (a 0 0).symm,(a j 0).trans (a 0 0).symm⟩

end Dipolar.Board
