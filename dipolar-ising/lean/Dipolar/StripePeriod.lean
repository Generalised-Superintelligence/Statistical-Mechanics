module

public import Dipolar.TorusHamiltonian

/-!
# Stripe phases on a periodic square

The width-k pattern has two constant runs in a period. The condition
2k ∣ L is both necessary and sufficient for that pattern to fit the
square of side L.
-/

@[expose] public section
noncomputable section
open Dipolar.PlaneKernel Dipolar.Stationary Dipolar.TiledSquare
open Dipolar.StripeGeometry Dipolar.AxialSum
open Dipolar.Board (Phase rotate coord)
open Dipolar.UniformRun (first)

namespace Dipolar.StripePeriod

variable {n k : ℕ} (p : 0 < k)

def stripe (v : Bool) := sample p v (first p,true)

theorem turn : rotate p ^ (2*k) = 1 := by
  rw [two_mul,pow_add]
  ext y <;> simp [Equiv.Perm.mul_apply,Board.full_turn]

theorem repeat_period (r : ℤ) : rotate p ^ ((↑(2*k:ℕ):ℤ)*r) = 1 := by
  rw [zpow_mul,zpow_natCast,turn,one_zpow]

theorem residue (t : ℤ) :
    rotate p ^ (t % ↑(2*k:ℕ)) = rotate p ^ t := by
  calc
    _ = rotate p ^ (t % ↑(2*k:ℕ)) * rotate p ^ (↑(2*k:ℕ)*(t/↑(2*k:ℕ))) := by
      rw [repeat_period, mul_one]
    _ = _ := by rw [← zpow_add,Int.emod_add_mul_ediv]

theorem start (j : ℕ) (t : j < k) (b : Bool) :
    (rotate p ^ j) (first p,b) = (⟨j,t⟩,b) := by
  rw [Equiv.Perm.coe_pow]
  exact UniformRun.from_first p b j t

theorem bits (j : ℕ) (t : j < 2*k) :
    ((rotate p ^ j) (first p,true)).2 = decide (j < k) := by
  by_cases u : j < k
  · rw [start p j u,decide_eq_true u]
  · have e := start p (j-k) (by omega) false
    rw [decide_eq_false u,← Nat.sub_add_cancel (show k ≤ j by omega),pow_add,
      Equiv.Perm.mul_apply,Board.full_turn]
    exact congrArg Prod.snd e

theorem explicit (v : Bool) (a : Site) :
    stripe p v a = decide (coord v a % ↑(2*k:ℕ) < (k:ℤ)) := by
  let d := coord v a % ↑(2*k:ℕ)
  have g : (0:ℤ) < ↑(2*k:ℕ) := by positivity
  have l : 0 ≤ d := Int.emod_nonneg _ g.ne'
  have h : d < ↑(2*k:ℕ) := Int.emod_lt_of_pos _ g
  have e : d.toNat < 2*k := by omega
  rw [stripe,sample,← residue p]
  change ((rotate p ^ d) _).2 = decide (d < ↑k)
  rw [← Int.toNat_of_nonneg l,zpow_natCast,bits p d.toNat e]
  exact decide_eq_decide.mpr (by omega)

theorem reach (v : Bool) (y : Phase k) :
    ∃ a : Site, shift a (stripe p v) = sample p v y := by
  obtain ⟨i,b⟩ := y
  cases b
  · refine ⟨along v ((i.val:ℤ)+k),?_⟩
    rw [stripe,StripeGeometry.translate,coord_along,zpow_add,zpow_natCast,zpow_natCast,Equiv.Perm.mul_apply,
      Board.full_turn,start p _ i.isLt]
    rfl
  · refine ⟨along v (i.val:ℤ),?_⟩
    rw [stripe,StripeGeometry.translate,coord_along,zpow_natCast,start p _ i.isLt]

theorem valid (w : 2*k ∣ n+1) (v : Bool) (y : Phase k) :
    tile n (sample p v y) = sample p v y := by
  obtain ⟨r,e⟩ := w
  have h : (n:ℤ)+1 = ↑(2*k:ℕ)*(r:ℤ) := by exact_mod_cast e
  have g (t : ℤ) : rotate p ^ (t%((n:ℤ)+1)) = rotate p ^ t := by
    calc
      _ = rotate p ^ (t%((n:ℤ)+1)) * rotate p ^ (((n:ℤ)+1)*(t/((n:ℤ)+1))) := by
        rw [h,mul_assoc,repeat_period,mul_one]
      _ = _ := by rw [← zpow_add,Int.emod_add_mul_ediv]
  funext a
  have m : coord v (wrap n a) = coord v a % ((n:ℤ)+1) := by cases v <;> rfl
  simp only [tile,Function.comp_apply,sample,m,g]

theorem minimal (v : Bool) (L : ℕ) (h : shift (along v L) (stripe p v) = stripe p v) :
    2*k ∣ L := by
  let r := L % (2*k)
  have e : r < 2*k := Nat.mod_lt _ (by positivity)
  have g (j : ℕ) : ((rotate p ^ (j+r)) (first p,true)).2 =
      ((rotate p ^ j) (first p,true)).2 := by
    have t := congrFun h (along v j)
    rw [shift_apply,stripe,sample,sample,coord_add,coord_along,coord_along,
      zpow_add,← residue p (↑L),← Int.natCast_emod,zpow_natCast,zpow_natCast] at t
    rw [pow_add];exact t
  have z := g 0
  rw [zero_add,bits p _ e,pow_zero] at z
  have j : r < k := of_decide_eq_true z
  by_contra q
  have a : r ≠ 0 := fun t => q (Nat.dvd_of_mod_eq_zero t)
  have b := g (k-r)
  rw [Nat.sub_add_cancel j.le,bits p k (by omega),bits p _ (by omega),
    decide_eq_true (by omega : k-r < k),decide_eq_false (lt_irrefl k)] at b
  contradiction

theorem necessary (v : Bool) (y : Phase k) {x : Config} (h : tile n x = sample p v y) :
    2*k ∣ n+1 := by
  obtain ⟨a,e⟩ := reach p v y
  have f : wrap n (along v ((n+1:ℕ):ℤ)) = 0 := by
    cases v <;> simp [along,wrap,Prod.ext_iff]
  have j := periodic n x (along v ((n+1:ℕ):ℤ))
  rw [f,shift_zero,h,← e,shift_add,add_comm,← shift_add] at j
  exact minimal p v (n+1) ((shift a).injective j.symm)

theorem compatible (v : Bool) (y : Phase k) :
    (∃ x, tile n x = sample p v y) ↔ 2*k ∣ n+1 :=
  ⟨fun ⟨_,e⟩ => necessary p v y e,fun d => ⟨_,valid p d v y⟩⟩

end Dipolar.StripePeriod
