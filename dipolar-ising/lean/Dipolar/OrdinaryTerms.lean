module

public import Dipolar.CutoffRoom
public import Dipolar.LengthCount
public import Dipolar.SpacingLaw

/-!
# All lengths up to the first contribution from the competing phase
-/

@[expose] public section
noncomputable section
open Filter Topology Finset
open Dipolar.FirstBand (s)
open Dipolar.RunLength (lengths E)
open Dipolar.RunEnergy (U)
open Dipolar.Coexistence (Curve Pattern)
open Thermal.TwinSlopes (Laws)
open Thermal.Crossing (separation separation_bounds)
open Real (exp)
open scoped Classical
namespace Dipolar.OrdinaryTerms

def admitted (h : ℕ) :=
  (RunSeparation.finite (Nat.succ_pos h) (s h) (E h (s h))).toFinset

theorem mem (h n : ℕ) :
    n ∈ admitted h ↔ 0 < n ∧ U (h+1) (s h) n ≤ E h (s h) := by simp [admitted]

def series (h : ℕ) (β : ℝ) :=
  (h+1:ℝ) * (lengths h).card * exp (-(β * E h (s h))) -
    h * ∑ n ∈ admitted h, exp (-(β * U (h+1) (s h) n))

def Expansion (h : ℕ) (J : ℝ → ℝ) :=
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ β : ℝ in atTop,
    |β * (J β⁻¹ - s h) - series h β| ≤ C * exp (-(β * (E h (s h) + r)))

variable {h : ℕ} {a b : ℝ} {J : ℝ → ℝ} {f : Pattern h false → Laws}

theorem multiplicities (p : 0 < h) (β : ℝ) :
    RunActivities.total (lengths h) h (s h) β -
      RunActivities.total (admitted h) (h+1) (s h) β = separation h * series h β := by
  rw [RunActivities.count p, RunActivities.total, ← mul_sum]
  unfold series separation
  push_cast
  field_simp

/-- The remaining error decays faster than the narrow phase's first
Boltzmann factor. The finite sum includes energies equal to the cutoff. -/
theorem expansion (p : 3 ≤ h) (c : Curve h false a b J f) : Expansion h J := by
  have t : 0 < h := by omega
  obtain ⟨X,Y,u,v,w⟩ := CutoffRoom.buffer p
  obtain ⟨l,z⟩ := RunSeparation.order p
  obtain ⟨r,C,i,j,k⟩ := RunTransfer.compare t c w l.le u v z
    (RunActivities.least t (s h)) (mem h)
  have q := (separation_bounds t).1
  refine ⟨r,C/separation h,i,div_pos j q,?_⟩
  filter_upwards [k] with β e
  rw [multiplicities t,show β*separation h*(J β⁻¹-s h) - separation h*series h β =
    separation h * (β*(J β⁻¹-s h) - series h β) by ring,abs_mul,abs_of_pos (Real.exp_pos _),
    abs_mul,abs_of_pos q] at e
  rw [show exp (-(β * (E h (s h) + r))) = exp (-(β*r))/exp (β*E h (s h)) by
    rw [← Real.exp_sub];congr 1;ring]
  field_simp
  rw [one_div]
  linarith only [e]

theorem terms (p : 1000 ≤ h) :
    |((admitted h).card:ℝ) - 2 * Real.sqrt 6 / Real.pi * Real.sqrt h| ≤ 9 := by
  have t : 500 ≤ LengthScale.center h := by
    unfold LengthScale.center
    nlinarith [LengthScale.slope.1,show (1000:ℝ) ≤ h by exact_mod_cast p]
  have g := LengthCount.bound (J := s h) (S := (admitted h : Set ℕ)) t
    (fun n hn e => (mem h n).mpr ⟨hn,e.le⟩) (fun n x => (mem h n).mp x)
  simpa using g.2

theorem all (p : 3 ≤ h) :
    (∃ a b J f, Curve h false a b J f ∧ RunTransfer.location h J ∧ Expansion h J) ∧
      FixedExchange.selected h false (h+1) := by
  obtain ⟨⟨a,b,J,f,c,l⟩,k⟩ := EveryCrossing.shift_and_selection (by omega : 2 ≤ h)
  exact ⟨⟨a,b,J,f,c,l,expansion p c⟩,k⟩

/-- Separation of the two minima to the first nonvanishing order.
The constant is independent of exchange. -/
theorem splitting (l : 500 ≤ LengthScale.center h) (J : ℝ) :
    |E h J - E (h+1) J - 4/(LengthScale.a * h^2)| ≤
      36 / (LengthScale.center h)^3 := by
  let r := LengthScale.center h
  let s := LengthScale.center (h+1)
  let u := LengthScale.a
  have hr : 0 < r := by unfold r; linarith
  have a : 0 < u := LengthScale.pos
  have e : s = r + u := LengthWindow.shift h
  have f : r < s := by linarith
  have hs := hr.trans f
  have t := LengthProfile.optimum l J
  have k := LengthProfile.optimum (LengthWindow.wide l) J
  have m : 16 / s^3 ≤ 16 / r^3 := by gcongr
  have q : 4/(LengthScale.a * h^2) = 4*u/r^2 := by
    have h₀ := BondRounding.width l
    change 4/(u * h^2) = 4*u/(u*h)^2
    field_simp
  have b : 4/r - 4/s - 4*u/r^2 = -(4*u^2/(r^2*s)) := by
    field_simp
    rw [e]
    ring
  have j : 4*u^2/(r^2*s) ≤ 4/r^3 := by
    have y : u < 1 := LengthScale.slope.2
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (show u^2 ≤ 1 by nlinarith) hr.le]
  have p : 0 ≤ 4*u^2/(r^2*s) := by positivity
  change |E h J - (RunRemainder.constant J + 4/r)| ≤ 16/r^3 at t
  change |E (h+1) J - (RunRemainder.constant J + 4/s)| ≤ 16/s^3 at k
  rw [q,abs_le]
  change - (36/r^3) ≤ _ ∧ _ ≤ 36/r^3
  have g : 36/r^3 = 2*(16/r^3)+4/r^3 := by ring
  constructor <;> linarith only [b,j,p,abs_le.mp t,abs_le.mp k,g,m]

end Dipolar.OrdinaryTerms
