module

public import Thermal.LocalSignal
public import Thermal.Crossing

/-!
# Width selection on the two sides of a crossing

For a fixed pair of neighboring widths, let δ be the exchange minus its
zero-temperature crossing. At any nonzero δ in the stated neighborhood,
a window failing to match the favored width costs at least |δ| times
the exact signal separation, after reserving energy to encode the window
errors. The estimate is uniform over translation-invariant Gibbs laws.
-/

@[expose] public section
noncomputable section
open Finset Thermal.Specification Thermal.SquareSignal Thermal.Pure Thermal.Patterns
open Thermal.StripeSignal Thermal.PeriodicDefects Thermal.LocalSignal Thermal.WindowTest
open Thermal.Crossing (separation)

namespace Thermal.TwoSignals

def width (h : ℕ) (δ : ℝ) := if 0 < δ then h+1 else h

variable {h : ℕ} {t : Bool} {J K β δ κ : ℝ} {S : Finset Plane} {μ : Law Plane}

theorem positive (p : 0 < h) : 0 < separation h := by
  unfold separation
  positivity

theorem lower (p : 0 < h) {x : State} (a : orbit h t x) :
    read (period h) x = value h t :=
  CellAverage.mean p a (dvd_mul_right _ _) (period_pos p)

theorem upper (p : 0 < h) {x : State} (a : orbit (h+1) t x) :
    read (period h) x = value (h+1) t :=
  CellAverage.mean (Nat.succ_pos _) a
    ⟨h,by unfold period; ring⟩ (period_pos p)

theorem distinct (p : 0 < h) {x : State} (a : orbit h t x) : ¬orbit (h+1) t x := by
  intro b
  have r : value (h+1) t - value h t = separation h := gap p t
  rw [← lower p a,← upper p b,sub_self] at r
  exact (positive p).ne r

theorem favored (p : 0 < h) (t : Bool) (δ : ℝ) :
    both h t (stripe (width h δ) t) ∧
    Favors (period h) (both h t) (orbit (width h δ) t)
      (stripe (width h δ) t) δ (separation h) := by
  have e : value (h+1) t - value h t = separation h := gap p t
  unfold width
  by_cases a : 0 < δ
  · rw [ite_eq_left a]
    refine ⟨Or.inr (reference _ _),?_⟩
    rintro x (u|u)
    · exact Or.inr (by rw [upper p (reference (h+1) t),lower p u,e,abs_of_pos a])
    · exact Or.inl ⟨u,by rw [upper p u,upper p (reference (h+1) t)]⟩
  · rw [ite_eq_right a]
    refine ⟨Or.inl (reference _ _),?_⟩
    rintro x (u|u)
    · exact Or.inl ⟨u,by rw [lower p u,lower p (reference h t)]⟩
    · refine Or.inr ?_
      rw [lower p (reference h t),upper p u,← e,abs_of_nonpos (le_of_not_gt a)]
      exact le_of_eq (by ring)

def neighborhood (h : ℕ) (S : Finset Plane) := S ∪ cell (period h)

def Price (h : ℕ) (t : Bool) (J : ℝ) (S : Finset Plane) (κ : ℝ) :=
  DefectBound.Pays J (both h t) (enlarge (period h) (neighborhood h S)) κ

theorem price (cost : Stability J (both h t)) (S : Finset Plane) :
    ∃ κ : ℝ, 0 < κ ∧ Price h t J S κ :=
  cost _

theorem bound (p : 0 < h) (cost : Price h t J S κ) (temp : 0 < β)
    (small : (4+separation h) * |K-J| ≤ κ)
    (law : IsGibbs (dipolar K) β μ) (inv : Invariant μ) (i : Plane) :
    |K-J| * separation h * chance μ (orbit (width h (K-J)) t) S i ≤
      CodedPressure.rate β (κ-(4+separation h)*|K-J|) := by
  obtain ⟨hq,f⟩ := favored p t (K-J)
  rw [uniform inv _ _ i]
  exact selection temp (period_pos p) hq (fun _ b => common p b) cost
    subset_union_left subset_union_right rfl (positive p).le f small law inv

theorem exponential (p : 0 < h) (cost : Price h t J S κ) (temp : 0 < β)
    (small : (4+separation h) * |K-J| ≤ κ/2)
    (law : IsGibbs (dipolar K) β μ) (inv : Invariant μ) (i : Plane) :
    β * |K-J| * separation h * chance μ (orbit (width h (K-J)) t) S i ≤
      Real.exp (-(β*κ/2)) := by
  have a : 0 ≤ (4+separation h) * |K-J| :=
    mul_nonneg (by linarith only [positive p]) (abs_nonneg _)
  have r := (bound p cost temp (by linarith only [a,small]) law inv i).trans
    (CodedPressure.exponential temp _)
  rw [le_div_iff₀ temp] at r
  rw [mul_assoc β, mul_assoc β, mul_comm β]
  exact r.trans (Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left small temp.le]))

end Thermal.TwoSignals
