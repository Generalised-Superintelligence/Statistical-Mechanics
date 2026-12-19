module

public import Dipolar.WidePowers
public import Dipolar.ProfileBounds

/-!
# Integrating the short and long profiles

These identities use only the central transverse mode. The remaining
modes enter the bounds as a separate nonnegative contribution.
-/

@[expose] public section
noncomputable section
open Dipolar.TailMoments (width)
open Dipolar.WideScale Dipolar.ScaledMoment Dipolar.WideProfile Dipolar.WidePowers
open Dipolar.HermiteWeights Dipolar.ZeroMode Dipolar.PhysicalMix Dipolar.EdgeMean
open Real MeasureTheory

namespace Dipolar.WideIntegrals

variable {m s u y : ℝ} {h n : ℕ}

theorem together (p : 2 ≤ m) (a : 2 ≤ y) (i : 0 ≤ u) (j : u ≤ 1) :
    Has m (fun r => twin m y u r * P (base m r)) (mirror y u) := by
  simp only [twin,add_mul]
  exact (value p (by linarith : 1 ≤ y+u)).add (value p (by linarith : 1 ≤ y-u))

theorem below (p : 2 ≤ m) (a : 0 ≤ s) (l : s < 1) (i : 0 ≤ u) (j : u ≤ 1) :
    Has m (fun r => num m s u r * P (base m r)) (deficit s u) := by
  have k : 0 ≤ u*2⁻¹ := by positivity
  have z : u*2⁻¹ ≤ 1 := by norm_num;linarith
  simp only [num,add_mul,mul_assoc]
  exact (((value p (by linarith : 1 ≤ 2+s)).smul 4).add
    (together p (by linarith) i j)).add
    ((((together p (by linarith : 2 ≤ 3+s) k z).add
      (together p (by linarith : 2 ≤ 3-s) k z)).smul 2).add
      ((value p (by linarith : 1 ≤ 4+s)).add (value p (by linarith : 1 ≤ 4-s))))

theorem above (p : 2 ≤ m) (a : 0 ≤ s) (l : s < 1) :
    Has m (fun r => last m s r * P (base m r)) (WideProfile.long s) := by
  simp only [last,sub_mul]
  exact (value p (by linarith : 1 ≤ 2-s)).sub (value p (by linarith : 1 ≤ 2+s))

def center (f : ℝ → ℝ) := ∫ p in central, weighted f p ∂law false

theorem compare {f g : ℝ → ℝ} (i : IntegrableOn (weighted f) central (law false))
    (j : IntegrableOn (weighted g) central (law false))
    (e : ∀ r, 0 < r → r < 1 → f r ≤ g r) : center f ≤ center g := by
  apply integral_mono_ae i j
  filter_upwards [ae_restrict_of_ae (s := central) (valid false)] with p hp
  exact mul_le_mul_of_nonneg_left (e _ hp.2.1 hp.2.2) hp.1.le

theorem mult {f : ℝ → ℝ} (k : ℝ) : center (fun r => k*f r) = k*center f := by
  simp only [center,weighted,mul_left_comm (amplitude false _) k,integral_const_mul]

theorem multiples {f : ℝ → ℝ} (i : IntegrableOn (weighted f) central (law false)) (k : ℝ) :
    IntegrableOn (weighted (fun r => k*f r)) central (law false) := by
  have e : weighted (fun r => k*f r) = fun p => k * weighted f p := by
    ext p;rw [weighted,weighted,mul_left_comm]
  rw [e]
  exact i.const_mul k

theorem squeeze {f a b : ℝ → ℝ} {A B : ℝ}
    (p : 0 < m) (i : IntegrableOn (weighted f) central (law false))
    (j : Has m a A) (k : Has m b B)
    (l : ∀ r, 0 < r → r < 1 → a r ≤ (high:ℝ)*f r)
    (u : ∀ r, 0 < r → r < 1 → (low:ℝ)*f r ≤ b r) :
    A ≤ (high:ℝ)*(m^2*center f) ∧ (low:ℝ)*(m^2*center f) ≤ B := by
  have α := compare j.1 (multiples i high) l
  have β := compare (multiples i low) k.1 u
  have x : center a = A/m^2 := j.2
  have y : center b = B/m^2 := k.2
  rw [x,mult,div_le_iff₀ (by positivity)] at α
  rw [y,mult,le_div_iff₀ (by positivity)] at β
  exact ⟨by linarith only [α],by linarith only [β]⟩

end Dipolar.WideIntegrals
