module

public import Dipolar.HermiteMoments

/-!
# Calculus of the physical edge measure

An average records absolute integrability and the value of the
integral together. This lets us combine identities before separating
terms whose integrals need not exist individually.
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open Dipolar.PhysicalMix Dipolar.EdgeMean Dipolar.EdgeSeries Dipolar.HermiteWeights
open Dipolar.HermiteMoments Dipolar.Moments

namespace Dipolar.EdgeAverage

def Average (f : ℝ → ℝ) (a : ℝ) :=
  Integrable (weighted f) (law false) ∧ mean f = a

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem Average.congr (v : Average f a) (e : ∀ r, 0 < r → r < 1 → f r = g r) :
    Average g a := by
  have h : weighted f =ᵐ[law false] weighted g := by
    filter_upwards [valid false] with k hk
    exact congrArg (_ * ·) (e _ hk.2.1 hk.2.2)
  exact ⟨v.1.congr h,(integral_congr_ae h).symm.trans v.2⟩

theorem Average.add (v : Average f a) (w : Average g b) :
    Average (fun r => f r + g r) (a+b) := by
  have e : weighted (fun r => f r + g r) = fun p => weighted f p + weighted g p :=
    funext fun _ => mul_add _ _ _
  unfold Average mean
  rw [e,integral_add v.1 w.1,show (∫ p, weighted f p ∂law false) = a from v.2,
    show (∫ p, weighted g p ∂law false) = b from w.2]
  exact ⟨v.1.add w.1,rfl⟩

theorem Average.sub (v : Average f a) (w : Average g b) :
    Average (fun r => f r - g r) (a-b) := by
  have e : weighted (fun r => f r - g r) = fun p => weighted f p - weighted g p :=
    funext fun _ => mul_sub _ _ _
  unfold Average mean
  rw [e,integral_sub v.1 w.1,show (∫ p, weighted f p ∂law false) = a from v.2,
    show (∫ p, weighted g p ∂law false) = b from w.2]
  exact ⟨v.1.sub w.1,rfl⟩

theorem Average.mul (v : Average f a) (c : ℝ) :
    Average (fun r => f r * c) (a*c) := by
  have e : weighted (fun r => f r * c) = fun p => weighted f p * c :=
    funext fun _ => (mul_assoc _ _ _).symm
  unfold Average mean
  rw [e,integral_mul_const,show (∫ p, weighted f p ∂law false) = a from v.2]
  exact ⟨v.1.mul_const _,rfl⟩

theorem Average.times (v : Average f a) (c : ℝ) :
    Average (fun r => c * f r) (c*a) := by simpa only [mul_comm _ c] using v.mul c

theorem Average.sum {ι : Type*} (s : Finset ι) {u : ι → ℝ → ℝ} {c : ι → ℝ}
    (w : ∀ i ∈ s, Average (u i) (c i)) :
    Average (fun r => ∑ i ∈ s, u i r) (∑ i ∈ s, c i) := by
  have e : weighted (fun r => ∑ i ∈ s, u i r) = fun p => ∑ i ∈ s, weighted (u i) p :=
    funext fun _ => mul_sum _ _ _
  have l := fun i hi => (w i hi).1
  unfold Average mean
  rw [e,integral_finsetSum s l]
  exact ⟨integrable_finsetSum s l,sum_congr rfl fun i hi => (w i hi).2⟩

theorem Average.nonnegative (v : Average f a) (p : ∀ r, 0 < r → r < 1 → 0 ≤ f r) :
    0 ≤ a := by
  rw [← v.2]
  apply integral_nonneg_of_ae
  filter_upwards [valid false] with k hk
  exact mul_nonneg hk.1.le (p _ hk.2.1 hk.2.2)

theorem Average.le (v : Average f a) (w : Average g b)
    (p : ∀ r, 0 < r → r < 1 → f r ≤ g r) : a ≤ b :=
  sub_nonneg.mp ((w.sub v).nonnegative fun r l u => sub_nonneg.mpr (p r l u))

theorem width (h : ℕ) : Average (wall h) (D false h) := by
  have e : weighted (wall h) =
      fun p => Moments.weight false p * WidthKernel.profile (ratio false p) h := by
    funext p
    simp only [weighted,wall,Moments.weight,mul_div_assoc',div_mul_eq_mul_div]
  unfold Average mean
  rw [e]
  exact ⟨(data false).integrable h,rfl⟩

theorem line (x : ℝ) :
    Average (fun r => EdgeSeries.line r (cos x) - EdgeSeries.line r 1)
      (FourierSquare.dipole x 0 - FourierSquare.dipole 0 0) := by
  obtain ⟨i,v⟩ := restriction false x 0
  simp only [cos_zero] at i v
  exact ⟨i,v.symm⟩

theorem weight (h n : ℕ) (t : 1 ≤ n) : Average (raw h n) (H h n) :=
  ⟨HermiteWeights.integrable h t,rfl⟩

theorem test (h : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, 1 ≤ i) (v : ℕ → ℝ) :
    Average (fun r => ∑ i ∈ s, raw h i r * v i) (∑ i ∈ s, H h i * v i) :=
  Average.sum s (u := fun i r => raw h i r * v i) fun i hi => (weight h i (hs i hi)).mul (v i)

theorem full (h : ℕ) (v : ℕ → ℝ) :
    Average (fun r => ∑ i ∈ all h, raw h i r * v i) (∑ i ∈ all h, H h i * v i) :=
  test h _ (fun _ k => (mem_Ico.mp k).1) v

theorem high (h : ℕ) (v : ℕ → ℝ) :
    Average (fun r => ∑ i ∈ long h, raw h i r * v i) (∑ i ∈ long h, H h i * v i) :=
  test h _ (fun _ k => le_trans (by omega : 1 ≤ h+1) (mem_Ico.mp k).1) v

end Dipolar.EdgeAverage
