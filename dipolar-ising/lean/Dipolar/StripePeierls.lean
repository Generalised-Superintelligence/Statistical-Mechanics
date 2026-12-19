module

public import Dipolar.PeriodizeChange
public import Dipolar.StripeDefects
public import Dipolar.StripeCounting

/-!
# The Peierls inequality for ordinary stripes

The constant is positive for each fixed finite window. At a crossing
the two widths share the same estimate: the reference configuration
can be any translate or orientation of either pattern.
-/

@[expose] public section
noncomputable section
open MeasureTheory Dipolar.Stationary Dipolar.FirstBand Dipolar.BlockTest
open Dipolar.PeriodizeChange Dipolar.StripeCounting
open Dipolar.StripeLaw (optimal)
open Dipolar.StripeEnergy (reference)
open Dipolar.PlaneEnergy (energy)
open Dipolar.Moments (threshold)

namespace Dipolar.StripePeierls

def excess (J : ℝ) (h : ℕ) (μ : Measure Config) := energy μ J 0 - reference J h

variable {J L R : ℝ} {h : ℕ} {x : Config} {P Q : Config → Prop}

theorem periodic (k : optimal J h x) : Repeats x := by
  obtain ⟨m,p,_,v,y,rfl⟩ := k
  exact ⟨2*m,by positivity,fun _ e => StripePeriod.valid p e v y⟩

theorem apply_test (b : LinePhase.band false J h)
    (t : Witness (optimal J h) (excess J h)) : Peierls J (optimal J h) := by
  refine transfer (E:=reference J h) StripeCell.preserved ?_ (fun _ => periodic) (penalty t)
  exact fun _ _ inv m => StripeMinimum.sufficient inv b m 0

theorem crossing (w : 1 ≤ h) : Peierls (s h) (optimal (s h) h) :=
  apply_test (BandCost.chosen w) (StripeDefects.witness w)

theorem affine (μ : Measure Config) (L R J : ℝ) (h : ℕ) (e : L < R) :
    (R-J)/(R-L)*excess L h μ + (J-L)/(R-L)*excess R h μ = excess J h μ := by
  have p := sub_pos.mpr e
  unfold excess energy PlaneEnergy.bulk reference StripeEnergy.constant StripeLaw.value
    LineRigidity.widthEnergy
  simp only [div_eq_mul_inv]
  field_simp
  ring

theorem interpolate (l : L < J) (r : J < R) (a : Witness P (excess L h))
    (b : Witness Q (excess R h)) (u : ∀ x, P x → Q x → optimal J h x) :
    Witness (optimal J h) (excess J h) := by
  have d := sub_pos.mpr (l.trans r)
  obtain ⟨f,t,p,z,m⟩ := combine (div_pos (sub_pos.mpr r) d) (div_pos (sub_pos.mpr l) d) a b
  refine ⟨f,t,p,fun x g => (z x g).elim (u x),fun μ pr inv => ?_⟩
  exact (m μ pr inv).trans_eq (affine μ L R J h (l.trans r))

theorem widths {k : ℕ} (t : LinePhase.tie false (s h) h k) :
    k = h ∨ k = h+1 := by
  rcases t with e|⟨a,b⟩|⟨a,_⟩
  · exact Or.inl e
  · have q : h = k := (Moments.crossing_order false).injective b
    omega
  · exact Or.inr a.symm

theorem meet (J : ℝ) (a : optimal (s h) h x) (b : optimal (s (h+1)) (h+1) x) :
    optimal J (h+1) x := by
  obtain ⟨i,p,c,v,y,e⟩ := a
  obtain ⟨j,q,d,u,z,f⟩ := b
  have m : i = j := by
    by_contra n
    exact Set.disjoint_left.mp (disjoint p q n)
      ((mem p).mpr ⟨v,y,e⟩) ((mem q).mpr ⟨u,z,f⟩)
  have s := widths c
  have t := widths d
  exact ⟨i,p,Or.inl (by omega),v,y,e⟩

theorem interior (w : 1 ≤ h) (l : s h < J) (r : J < s (h+1)) :
    Witness (optimal J (h+1)) (excess J (h+1)) := by
  refine interpolate l r ?_ (StripeDefects.witness (Nat.succ_pos _)) (fun _ => meet J)
  have e : excess (s h) (h+1) = LocalLoss.gap h := by
    funext μ
    rw [excess,LocalLoss.gap,BandCost.same w]
  rw [e]
  exact StripeDefects.witness w

theorem strict_band (w : 1 ≤ h) (l : s h < J) (r : J < s (h+1)) :
    Peierls J (optimal J (h+1)) :=
  apply_test ⟨Nat.succ_pos h,Or.inr l.le,r.le⟩ (interior w l r)

end Dipolar.StripePeierls
