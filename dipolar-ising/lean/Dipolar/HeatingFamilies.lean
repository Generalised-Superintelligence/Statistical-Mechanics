module

public import Dipolar.LatentHeat
public import Dipolar.OrdinaryShift
public import Dipolar.ColumnCriterion
public import Dipolar.StaggeredSelection

/-!
# Distinct leading energies at the fixed-width transitions
-/

@[expose] public section
noncomputable section
open Filter Topology Real Set
open Dipolar.GibbsStability Dipolar.LabelSlope Dipolar.SpinCutoff
open Dipolar.UniformDeletion Dipolar.Coexistence
open Thermal Thermal.ExpClose Thermal.TwinSlopes
open Thermal.Crossing (separation separation_bounds)
open scoped Classical
open Dipolar.LatentHeat
open Dipolar.BlockCount (level_of_isolated)
open Dipolar.FirstBand (s)
open Dipolar.RunLength (lengths E)
open Dipolar.RunTransfer (price mult)
open Dipolar.RunActivities (total)
namespace Dipolar.HeatingFamilies

variable {h : ℕ} {J : ℝ → ℝ} {a b X Y : ℝ}

theorem checker {f : Pattern 1 true → Laws} (k : Curve 1 true a b J f) :
    Law 1 true J f CheckerSelection.cost (1/2) := by
  have p : 0 < (1:ℕ) := by decide
  obtain ⟨γ,i,y,z⟩ := FirstExcitation.spectrum
  rw [show (1:ℝ)/2 = 1-1/2 by norm_num]
  exact isolated k p (LabelSlope.right p true false) (LabelSlope.right p true true) i
    (by norm_num) (by norm_num) (by norm_num)
    (fun c => level_of_isolated c _ BlockCount.full y)
    (fun c => level_of_isolated c _ BlockCount.half z)

theorem staggered {f : Pattern h true → Laws} (l : 2 ≤ h) (k : Curve h true a b J f) :
    Law h true J f (StaggeredSelection.barrier (h+1)) (-(1/↑(h+1:ℕ))) := by
  have p : 0 < h := by omega
  rw [← StaggeredSelection.formula, ← zero_sub]
  exact isolated k p (LabelSlope.right p true false) (LabelSlope.right p true true)
    (WiderCrossing.positive p) le_rfl (by positivity) (by rw [zero_sub]; exact neg_ne_zero.mpr (by positivity))
    (fun c => level_of_isolated c _ WiderCrossing.zero (WiderCrossing.narrow l))
    (fun c => level_of_isolated c _ (WallIsolation.frequency (Nat.succ_pos h)) (WiderCrossing.wide l))

theorem first {f : Pattern 1 false → Laws} (k : Curve 1 false a b J f) :
    Law 1 false J f OrdinarySpectrum.diagonal 1 := by
  have p : 0 < (1:ℕ) := by decide
  obtain ⟨l,i,j,u⟩ := OrdinarySpectrum.order
  have d (w : ℕ) : Differentiable ℝ (OrdinaryDensity.activity w) := by
    intro x
    simp_rw [show OrdinaryDensity.activity w = _ from funext (OrdinaryDensity.sum w)]
    fun_prop
  exact leading k p (LabelSlope.right p false false) (LabelSlope.right p false true)
    l i.le (by linarith only [j] : OrdinarySpectrum.diagonal < 12/5) u
    OrdinaryShift.narrow OrdinaryShift.wide (d 1) (d 2) (funext fun x => by
      rw [Pi.sub_apply,OrdinaryDensity.cancellation,term,one_mul]) one_ne_zero

def contrast (h : ℕ) := -(mult h * (2/↑(h+1:ℕ)))

theorem ordinary {f : Pattern h false → Laws} (p : 0 < h) (v : Curve h false a b J f)
    (t : RunTransfer.Bounds h X Y) (x : price h < X) (y : price h < Y) :
    Law h false J f (price h) (contrast h) := by
  obtain ⟨k,i,o⟩ := RunCatalog.gap p (s h) (price h)
  obtain ⟨m,j,q⟩ := RunCatalog.gap (Nat.succ_pos h) (s h) (price h)
  let Z := min (min X Y) (min k m)
  have e : price h < Z := lt_min (lt_min x y) (lt_min i j)
  obtain ⟨⟨a₀,a₁⟩,a₂,a₃⟩ := show (Z ≤ X ∧ Z ≤ Y) ∧ Z ≤ k ∧ Z ≤ m by
    simp [Z,min_le_iff]
  have w := e.le
  refine leading v p (LabelSlope.right p false false)
    (LabelSlope.right p false true) t.wide.positive le_rfl e
    (show price h < 2*price h by linarith only [show 0 < price h from t.wide.positive])
    (RunActivities.data t.narrow t.first (q := rep p false false) rfl t.wide.positive.le
      (RunLength.wider p _).le w a₀ (fun n g z => o n g (z.trans_le a₂)) (RunActivities.empty p (RunLength.wider p _)))
    (RunActivities.data t.wide t.second (q := rep p false true) rfl t.wide.positive.le
      le_rfl w a₁ (fun n g z => q n g (z.trans_le a₃)) (RunActivities.least (Nat.succ_pos h) _)) ?_ ?_ ?_ ?_
  · simp only [show total ∅ h (s h) = fun _ => 0 by ext; simp [total]]
    fun_prop
  · have t : total (lengths (h+1)) (h+1) (s h) = _ := funext (RunActivities.count (Nat.succ_pos h) (s h))
    rw [t]
    fun_prop
  · ext β
    rw [Pi.sub_apply, RunActivities.count (Nat.succ_pos h)]
    have t : total ∅ h (s h) β = 0 := by simp [total]
    rw [t, term, price, contrast, mult]
    ring
  · have m : 0 < mult h := by
      rw [mult, RunLength.multiplicity]
      split <;> norm_num
    rw [contrast]
    exact neg_ne_zero.mpr (by positivity)

theorem from_columns {f : Pattern h false → Laws} (u : 2 ≤ h) (v : Curve h false a b J f)
    (t : ColumnCriterion.Test h) : Law h false J f (price h) (contrast h) := by
  have l := ColumnCriterion.safe u (.inl rfl)
  have r := ColumnCriterion.safe u (.inr rfl)
  exact ordinary (by omega) v ⟨l.1,r.1,t.1,t.2⟩ l.2.2 r.2.2

end Dipolar.HeatingFamilies
