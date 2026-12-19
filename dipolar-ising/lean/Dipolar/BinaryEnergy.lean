module

public import Dipolar.CellHamiltonian

/-!
# Physical energy identity on legal windows

This equality holds on every finite domain, at every cutoff and for
every exterior label at the crossing. The right hand side includes
all infinite-exterior bonds.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.GibbsStability
open Dipolar.SpinWindow Dipolar.SpinCutoff Dipolar.LabelSlope
open Dipolar.PeriodMark Dipolar.CellScore Dipolar.CellHamiltonian
open Dipolar.CellLabels Dipolar.TailSplit Dipolar.FiniteChange
open Dipolar.SpinTable

namespace Dipolar.BinaryEnergy

variable {A : OrbitPair} {β : ℝ} (c : A.Setup)
variable {D : Finset Site} {x : Config} {q : A.Label}
variable (v : base (cells c) (lift c.d x) q D)

include v in
theorem supported : DefectChannels.supported (SpectralLaw.box c.n) (c.n+1) D x := by
  intro i b
  have e : read c.n x i = 0 := by
    rw [← actual (stencil_large c),v _ b]
    exact PeriodMark.vanish (stencil_large c) i (neutral c q.val q.2)
  have a := congrArg Mark.scalar e
  change FilteredPairs.mean _ _ _ / 2 = 0 at a
  refine ⟨by linarith,fun u m => ?_⟩
  have l := congrArg (fun w : Mark => w.diff u) e
  change (read c.n x i).diff u = 0 at l
  rwa [jump x i u m] at l

include v in
theorem exact_local (b : 0 < β) (z : ℝ) :
    (∑ i ∈ D, single (weights c β z) q (lift c.d x) 0 i) =
      -β * localPart A.R (A.current β z) (Nat.succ_pos c.n)
        (SpectralLaw.box c.n) c.B (loss D q.val x) := by
  let J := A.current β z
  have f (i : Site) : single (weights c β z) q (lift c.d x) 0 i =
      -β * (CoreFunctional.value A.R c.n c.B (shift i x) J -
        CoreFunctional.value A.R c.n c.B (shift i q.val) J) := by
    rw [single,← (weights c β z).label q i]
    change localTerm c β z i (lift c.d x i) - localTerm c β z i (lift c.d q.val i) + 0 = _
    rw [physical c b,physical c b]
    unfold J
    ring
  have u := (CoreFunctional.change A.R (exterior v) J c.n c.B).mul_left (-β)
  have k : HasSum (single (weights c β z) q (lift c.d x) 0) _ := u.congr_fun f
  refine HasSum.unique (hasSum_sum_of_ne_finset_zero ?_) k
  intro i h
  rw [single,v i h,(weights c β z).label]
  simp

include v in
theorem exact_pair (β z : ℝ) :
    between (weights c β z) (lift c.d x) D (lift c.d x) D / 2 =
      -β * longPart A.R (Nat.succ_pos c.n) (SpectralLaw.box c.n) c.B D x := by
  simp only [between,row,weights,actual (stencil_large c)]
  exact MarkPair.identity A.R _ _ _ _ (supported c v)

theorem physical_energy (b : 0 < β) (z : ℝ) :
    exactEnergy A.R (weights c β z) β (A.current β z) := by
  intro q x D v
  rw [score,exact_local c v b,exact_pair c v,← mul_add]
  exact congrArg (-β * ·) (TailSplit.identity A.R _ (SpectralLaw.point _) _ _
    (neutral c _ q.2) (supported c v) (exterior v)).symm

theorem at_tie (b : 0 < β) : exactEnergy A.R (weights c β 0) β (A.J) := by
  simpa only [OrbitPair.current,zero_div,add_zero] using physical_energy c b 0

theorem physical_flips (b : 0 < β) (z : ℝ) (q : A.Label) :
    FullCells.Flips (code c.large) (weights c β z)
      (A.R.potential (A.current β z)) β q (state q.val) :=
  flips A.R _ _ _ (physical_energy c b z) _

end Dipolar.BinaryEnergy
