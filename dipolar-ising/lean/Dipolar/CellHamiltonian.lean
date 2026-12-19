module

public import Dipolar.SpinCutoff

/-!
# Power laws as affine cell models

Subtract the common ground energy at a crossing. Measure the local
exchange reading relative to the lower reading and divide by the
separation. The two pure log weights per cell are then zero and z.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.GibbsStability
open Dipolar.SpinWindow Dipolar.SpinCutoff Dipolar.LabelSlope
open Dipolar.PeriodMark Dipolar.CellScore Dipolar.CellShift
open Thermal.Crossing (separation separation_bounds)
open scoped Classical
namespace Dipolar.CellHamiltonian

variable {A : OrbitPair} (c : A.Setup)

def pivot (J : ℝ) :=
  OrbitPair.origin c - (J-A.J) * A.b

def density (x : Config) :=
  CoreFunctional.value A.R c.n c.B x (A.J) - OrbitPair.origin c

def reading (x : Config) :=
  (CoreFunctional.value A.R c.n c.B x 0 - CoreFunctional.value A.R c.n c.B x 1 -
    A.b) / A.gap

def localTerm (β z : ℝ) (_ : Site) (a : Cell c.d) :=
  -β * density c (patch a) + z * reading c (patch a)

theorem on_cell (x : Config) (i : Site) (J : ℝ) :
    CoreFunctional.value A.R c.n c.B (patch (lift c.d x i)) J =
      CoreFunctional.value A.R c.n c.B (shift i x) J := by
  exact CoreFunctional.same A.R J (fun a e => by simp [patch,lift,shift_apply,c.cell e])

theorem pure_density (q : A.Label) (i : Site) : density c (patch (lift c.d q.val i)) = 0 := by
  rw [density,on_cell,SpinCutoff.tilt c (⟨_,c.data.closed _ q.2 i⟩ : A.Label)]
  ring

theorem reading_pure (q : A.Label) : reading c q.val = flag (A.kind q) := by
  rw [reading,SpinCutoff.tilt c q,SpinCutoff.tilt c q]
  apply (div_eq_iff c.data.sep.ne').mpr
  ring

theorem move_kind (q : A.Label) (i : Site) :
    A.kind ⟨_,c.data.closed _ q.2 i⟩ = A.kind q := c.data.same q i

theorem pure_reading (q : A.Label) (i : Site) :
    reading c (patch (lift c.d q.val i)) = flag (A.kind q) := by
  unfold reading
  rw [on_cell,on_cell]
  exact (reading_pure c (⟨_,c.data.closed _ q.2 i⟩ : A.Label)).trans
    (congrArg flag (move_kind c q i))

def weights (β z : ℝ) : Weights (cells c) Mark where
  localTerm := localTerm c β z
  pure q := z * flag (A.kind q)
  label q i := by
    change localTerm c β z i (lift c.d q.val i) = _
    rw [localTerm,pure_density,pure_reading,mul_zero,zero_add]
  mark := PeriodMark.mark c.n
  clean q i := PeriodMark.vanish (stencil_large c) i (neutral c q.val q.2)
  pair := MarkPair.pair A.R c.n c.B β
  sym := MarkPair.sym A.R c.n c.B β
  vanish := MarkPair.empty A.R c.n c.B β

theorem localized (β z : ℝ) : WindowCost.localized (weights c β z) c.k := by
  intro x i e
  exact (actual (stencil_large c) x i).trans (clean_at c e)

theorem affine (x : Config) (J : ℝ) :
    CoreFunctional.value A.R c.n c.B x J = CoreFunctional.value A.R c.n c.B x 0 -
      J * (CoreFunctional.value A.R c.n c.B x 0 - CoreFunctional.value A.R c.n c.B x 1) := by
  simp only [CoreFunctional.value,TailSplit.localPart,FilterSwap.localExchange,← mul_sum]
  ring

theorem physical {β : ℝ} (b : 0 < β) (z : ℝ) (x : Config) (i : Site) :
    localTerm c β z i (lift c.d x i) = -β *
      (CoreFunctional.value A.R c.n c.B (shift i x) (A.current β z) -
        pivot c (A.current β z)) := by
  simp only [localTerm,density,reading,on_cell]
  rw [affine c _ (A.J),affine c _ (A.current β z)]
  have d := c.data.sep
  unfold pivot OrbitPair.current
  field_simp
  ring

end Dipolar.CellHamiltonian
