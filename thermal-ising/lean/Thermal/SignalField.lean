module

public import Thermal.LayerOrder

/-!
# A local observable distinguishing the two widths

Average the exchange signal over one common period and subtract the
midpoint. Wherever the pattern test succeeds, this field is constant
over a nearest-neighbor star and its square is fixed, independently
of the orientation and of the translate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Thermal.Specification Thermal.SquareSignal Thermal.Pure
open Thermal.Patterns Thermal.StripeSignal Thermal.PeriodicDefects Thermal.LocalSignal
open Thermal.WindowTest Thermal.TwoSignals Thermal.TiltedDensity Thermal.StationaryResponse
open Thermal.ResponseLayer
open Thermal.Crossing (separation)

namespace Thermal.SignalField

def stencil (h : ℕ) := steps.biUnion fun a => (cell (period h)).image (· + a)
def window (h : ℕ) := neighborhood h (stencil h)

def sample (h : ℕ) (t : Bool) (i : Plane) : Test Plane :=
  ⟨fun x => read (period h) (move x i) - middle h t,
    ((LocalSignal.cont _).comp (TranslationAverage.cont i)).sub continuous_const⟩

def level (h : ℕ) := (separation h / 2)^2

variable {h : ℕ} {t : Bool} {μ : Law Plane} {i a : Plane} {x : State}

theorem mean (p : 0 < h) (inv : Invariant μ) (t : Bool) (i : Plane) :
    means μ (sample h t i) = response μ - middle h t := by
  have m := StationaryResponse.fixed_of_invariant inv i
    (fun y => read (period h) y - middle h t)
    ((LocalSignal.cont _).sub continuous_const)
  change means μ (sample h t i) = _ at m
  rw [m,integral_sub ((LocalSignal.cont _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (integrable_const _),integral_const,
    probReal_univ,one_smul,LocalSignal.mean (period_pos p) inv]

theorem bound (p : 0 < h) (t : Bool) (i : Plane) (x : State) :
    |sample h t i x| ≤ 4 := by
  change |read (period h) (move x i) - middle h t| ≤ 4
  have u := abs_le.mp (two (period_pos p) (move x i))
  have l := abs_le.mp (LayerOrder.value_bound p t)
  have r := abs_le.mp (LayerOrder.value_bound (Nat.succ_pos h) t)
  rw [middle,abs_le]
  constructor <;> linarith only [u.1,u.2,l.1,l.2,r.1,r.2]

theorem level_bound (p : 0 < h) : level h ≤ 16 := by
  have g : value (h+1) false - value h false = separation h := gap p false
  have l := abs_le.mp (LayerOrder.value_bound p false)
  have r := abs_le.mp (LayerOrder.value_bound (Nat.succ_pos h) false)
  have a : 0 < separation h := TwoSignals.positive p
  have b : separation h ≤ 4 := by linarith only [g,l.1,r.2]
  unfold level
  nlinarith

theorem fit (g : i ∉ defects (both h t) (window h) x) :
    ∃ q, both h t q ∧ ∀ j ∈ window h, x (j+i) = q j := by
  simp only [defects,Set.mem_ofPred_eq] at g
  push Not at g
  exact g

theorem square (p : 0 < h) (g : i ∉ defects (both h t) (window h) x) :
    sample h t i x ^ 2 = level h := by
  obtain ⟨q,b,v⟩ := fit g
  have eq : read (period h) (move x i) = read (period h) q :=
    local_read (fun j hj => v _ (mem_union_right _ hj))
  change (read (period h) (move x i) - middle h t)^2 = _
  rw [eq,middle,level,← show value (h+1) t - value h t = separation h from gap p t]
  rcases b with b|b
  · rw [lower p b]; ring
  · rw [upper p b]; ring

theorem neighbor (p : 0 < h) (g : i ∉ defects (both h t) (window h) x)
    (e : a ∈ steps) : sample h t (i+a) x = sample h t i x := by
  obtain ⟨q,b,v⟩ := fit g
  have l : read (period h) (move x (i+a)) = read (period h) (move q a) := by
    apply local_read
    intro j hj
    rw [move,move,add_comm i a,← add_assoc]
    exact v _ (mem_union_left _ (mem_biUnion.mpr ⟨a,e,mem_image_of_mem _ hj⟩))
  have r : read (period h) (move x i) = read (period h) q :=
    local_read (fun j hj => v _ (mem_union_right _ hj))
  change read _ _ - _ = read _ _ - _
  rw [l,r]
  rcases b with b|b
  · rw [lower p (translates b a),lower p b]
  · rw [upper p (translates b a),upper p b]

end Thermal.SignalField
