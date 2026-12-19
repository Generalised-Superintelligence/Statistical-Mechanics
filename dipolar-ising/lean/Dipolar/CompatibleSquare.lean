module

public import Dipolar.FirstUpper

/-!
# Compatible tori at and between successive stripe crossings

The integer n labels side length n+1 throughout. The minimizer set
contains the periodic representatives, so choices outside the cell
never multiply the count.
-/

@[expose] public section
noncomputable section
open Dipolar.Stationary Dipolar.TiledSquare Dipolar.TorusHamiltonian
open Dipolar.StripeLaw Dipolar.StripeCell Dipolar.StripeCounting
open Dipolar.StripeGeometry Dipolar.StripePeriod
open Dipolar.FirstBand (s)
open Dipolar.LinePhase (band tie)

namespace Dipolar.CompatibleSquare

def ground (n : ℕ) (J : ℝ) :=
  {x : Config | tile n x = x ∧ ∀ y : Config, hamiltonian n J x ≤ hamiltonian n J y}

def Fits (n k : ℕ) := 2*k ∣ n+1
def Allowed (n : ℕ) (J : ℝ) (h : ℕ) (x : Config) :=
  ∃ k, ∃ p : 0 < k, tie false J h k ∧ Fits n k ∧ x ∈ patterns p

variable {J : ℝ} {n h k : ℕ} {x : Config}

theorem fits (p : 0 < k) (g : x ∈ patterns p) :
    tile n x = x ↔ Fits n k := by
  obtain ⟨v,y,rfl⟩ := (StripeCounting.mem p).mp g
  exact ⟨necessary p v y,fun t => StripePeriod.valid p t v y⟩

theorem members (l : Moments.threshold ≤ J) (b : band false J h) (w : 2 ≤ n)
    (d : ∃ k, 0 < k ∧ tie false J h k ∧ Fits n k) :
    x ∈ ground n J ↔ Allowed n J h x := by
  obtain ⟨i,p,r,t⟩ := d
  let z := stripe p false
  have e : hamiltonian n J z = area n * value J h := by
    have j := (StripeLaw.minimum b i).2.mpr ⟨p,r⟩
    rw [← j]
    exact stripe_energy w J p false _ (StripePeriod.valid p t false _)
  constructor
  · rintro ⟨g,m⟩
    have u := (sharp w l b x).2.mp (le_antisymm ((m z).trans_eq e) (sharp w l b x).1)
    rw [g] at u
    obtain ⟨k,q,f,v,y,a⟩ := u
    have h' := (StripeCounting.mem q).mpr ⟨v,y,a⟩
    exact ⟨k,q,f,(fits q h').mp g,h'⟩
  · rintro ⟨k,q,f,g,u⟩
    have j := (fits q u).mpr g
    have a := (sharp w l b x).2.mpr
      (by rw [j];exact ⟨k,q,f,(StripeCounting.mem q).mp u⟩)
    exact ⟨j,fun y => a.trans_le (sharp w l b y).1⟩

theorem choose (l : 2 ≤ J) :
    ∃ h, 2 ≤ h ∧ band false J h ∧ s (h-1) < J := by
  classical
  have e : ∃ k, J ≤ s k := by
    obtain ⟨k,_,_,r⟩ := LinePhase.select (J:=J) (alt:=false) (Or.inl rfl)
    exact ⟨k,r⟩
  let h := Nat.find e
  have r : J ≤ s h := Nat.find_spec e
  have t : 2 ≤ h := by
    by_contra! u
    have y : s h ≤ s 1 := (Moments.crossing_order false).monotone (by omega : h ≤ 1)
    exact (FirstUpper.second_regime.trans_le l).not_ge (r.trans y)
  have g : s (h-1) < J := lt_of_not_ge (Nat.find_min e (show h-1 < h by omega))
  exact ⟨h,t,⟨by omega,Or.inr g.le,r⟩,g⟩

theorem one_or_two (p : s (h-1) < J) :
    tie false J h k ↔ k = h ∨ (J = s h ∧ k = h+1) := by
  constructor
  · rintro (t|⟨t,r⟩|⟨t,r⟩)
    · exact Or.inl t
    · have e : k = h-1 := by omega
      exact False.elim (p.ne (by rw [← e];exact r.symm))
    · exact Or.inr ⟨r,t.symm⟩
  · rintro (rfl|⟨r,t⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨t.symm,r⟩)

theorem width_test (b : band false J h) (p : s (h-1) < J) (k : ℕ) :
    value J h ≤ value J k ∧
    (value J k = value J h ↔ k = h ∨ (J = s h ∧ k = h+1)) := by
  obtain ⟨a,t⟩ := StripeLaw.minimum b k
  rw [one_or_two p] at t
  refine ⟨a,t.trans ⟨And.right,fun v => ⟨?_,v⟩⟩⟩
  have j := b.1
  rcases v with v|⟨_,v⟩ <;> omega

end Dipolar.CompatibleSquare
