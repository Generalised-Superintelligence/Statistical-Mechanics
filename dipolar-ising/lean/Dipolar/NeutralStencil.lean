module

public import Dipolar.TailSplit
public import Dipolar.Peierls

/-!
# A common neutral stencil for all the minimizing patterns

The period need not be minimal. Every translate has mean zero on one
period square because an antiperiod translates the square to one with
the opposite sum. This applies to staggered and ordinary stripes alike.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.SpectralLaw
open Dipolar.TiledSquare Dipolar.PatternTable Dipolar.PeriodizeChange
open Dipolar.AxialSum (along)
open Dipolar.PeriodPath (Move)
open Dipolar.DefectChannels

namespace Dipolar.NeutralStencil

variable {n k : ℕ} {J : ℝ} {x : Config} {t : Bool}

theorem anti (h : shapes t k x) : ∃ a, ∀ b, spin (b+a) x = -spin b x := by
  obtain ⟨p,v,y,rfl⟩ := h
  cases t
  · exact ⟨_,StripeGeometry.anti p v y⟩
  · refine ⟨along (!v) 1,fun b => ?_⟩
    have u : CheckerGeometry.profile v (shift b (Board.sample p v 1 y)) := by
      rw [Board.translate]; exact Board.patterned p v 1 _
    have r := CheckerGeometry.transverse u 1
    rw [spin_shift,spin_shift,zero_add,SpectralGap.sign_one,neg_one_mul,add_comm] at r
    exact r

theorem repeats (h : shapes t k x) : Repeats x := by
  obtain ⟨p,v,y,rfl⟩ := h
  cases t
  · exact ⟨2*k,by positivity,fun _ r => StripePeriod.valid p r v y⟩
  · exact Peierls.rectangular p v y

theorem batch (B : Finset Config) (h : ∀ x ∈ B, Repeats x) :
    ∃ p : ℕ, 0 < p ∧ ∀ n, p ∣ n+1 → ∀ x ∈ B, tile n x = x := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert x B _ ih =>
    obtain ⟨p,a,u⟩ := h x (mem_insert_self ..)
    obtain ⟨q,b,v⟩ := ih (fun y hy => h y (mem_insert.mpr (Or.inr hy)))
    refine ⟨p*q,mul_pos a b,fun n d y hy => ?_⟩
    rcases mem_insert.mp hy with rfl|e
    · exact u n ((dvd_mul_right ..).trans d)
    · exact v n ((dvd_mul_left ..).trans d) y e

theorem common (J : ℝ) : ∃ n, ∀ x, listed J x → tile n x = x := by
  let f := (GroundStates.rows J).1
  have h : ∀ x ∈ f.toFinset, Repeats x := by
    intro x hx
    obtain ⟨_,_,w⟩ := f.mem_toFinset.mp hx
    exact repeats w
  obtain ⟨p,u,r⟩ := batch _ h
  exact ⟨p-1,fun x hx => r _ (by rw [Nat.sub_add_cancel u]) x (f.mem_toFinset.mpr hx)⟩

theorem periodic (hx : tile n x = x) (a : Site) :
    spin (wrap n a) x = spin a x := by
  change spin a (tile n x) = _
  rw [hx]

theorem translates (hx : tile n x = x) (a : Site) :
    (∑ i ∈ SpectralLaw.box n, spin (a+i) x) = ∑ i ∈ SpectralLaw.box n, spin i x := by
  simpa only [periodic hx] using reindex n a (fun i => spin i x)

theorem neutral (hx : tile n x = x) (h : shapes t k x) (b : Site) :
    FilteredPairs.mean (SpectralLaw.box n) x b = 0 := by
  obtain ⟨a,w⟩ := anti h
  have v := translates hx a
  simp only [show ∀ i : Site, spin (a+i) x = -spin i x from fun i =>
    (congrArg (fun z => spin z x) (add_comm a i)).trans (w i),sum_neg_distrib] at v
  rw [FilteredPairs.mean,translates hx,show (∑ i ∈ SpectralLaw.box n, spin i x) = 0 by linarith,zero_div]

theorem plain (hx : tile n x = x) {u : Site} (w : Move (n+1) u) (i : Site) :
    FilteredPairs.step u x i = 0 := by
  have a : wrap n u = 0 := by
    rcases w with rfl|rfl|rfl|rfl <;>
      simp [wrap,PeriodPath.east,PeriodPath.north,Prod.ext_iff] <;>
      exact ⟨-1,by ring⟩
  rw [FilteredPairs.step,← periodic hx (i+u),← wrap_add,a,add_zero,periodic hx,sub_self]

theorem all (J : ℝ) : ∃ n, ∀ x, listed J x → clean (SpectralLaw.box n) (n+1) x := by
  obtain ⟨n,r⟩ := common J
  refine ⟨n,fun x h i => ?_⟩
  have t := r _ h
  obtain ⟨_,_,w⟩ := h
  exact ⟨neutral t w i,fun _ g => plain t g i⟩

end Dipolar.NeutralStencil
