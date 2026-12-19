module

public import Dipolar.OrbitPair
public import Thermal.CellAverage

/-!
# The period average of the exchange reading in either coordinate convention
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory Dipolar.TiledSquare Dipolar.Stationary
open Dipolar.GibbsEnergy Dipolar.SpinTable
open Thermal Thermal.SquareSignal Thermal.Periodic
namespace Dipolar.OrbitSignal

variable {n : ℕ} {x : Dipolar.Stationary.Config}

theorem repeats (h : tile n x = x) : Periodic.Repeats (n+1) (state x) := by
  intro i j
  have t : wrap n (point (i+(n+1) • j)) = wrap n (point i) := by
    have z (k : Fin 2) : (i+(n+1) • j) k % ((n:ℤ)+1) = i k % ((n:ℤ)+1) := by
      rw [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Int.add_mul_emod_self_left]
    exact Prod.ext (z 0) (z 1)
  have e (a) : x (wrap n a) = x a := congrFun h a
  rw [state,state,← e (point (i+(n+1) • j)),t,e]

theorem mean (h : tile n x = x) :
    ExchangeBox.average (signal (state x)) (n+1) = LabelSlope.slope (law n x) := by
  have e (a : Plane) :
      LocalSignal.read (n+1) (Patterns.move (state x) a) =
        ExchangeBox.average (signal (state x)) (n+1) := by
    have t := CellAverage.shift (Nat.succ_pos n) (repeats_signal (repeats h)) a
    simpa only [LocalSignal.read,funext (CellAverage.signal_move (state x) a)] using t
  rw [← LabelSlope.mean (invariant n x) (n+1) (Nat.succ_pos n),integrate]
  simp only [h,LabelSlope.moved,e,sum_const,nsmul_eq_mul]
  exact (mul_div_cancel_left₀ _ (area_pos n).ne').symm

variable {O : OrbitPair} (c : O.Setup)

theorem exchange (q : O.Label) :
    ExchangeBox.average (signal (state q.val)) (c.n+1) = O.b + O.gap * CellShift.flag (O.kind q) :=
  (mean (c.period _ q.property)).trans (c.data.signal q (c.period _ q.property))

theorem separation :
    ExchangeBox.average (signal (state (O.rep c.data.sep true).val)) (c.n+1) -
    ExchangeBox.average (signal (state (O.rep c.data.sep false).val)) (c.n+1) = O.gap := by
  rw [exchange c,exchange c,c.data.right true,c.data.right false]
  simp [CellShift.flag]

end Dipolar.OrbitSignal
