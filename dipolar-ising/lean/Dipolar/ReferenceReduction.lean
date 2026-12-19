module

public import Dipolar.PhysicalNode

/-!
# A finite set of frequency inequalities sufficient for the infinite tail

The hypothesis concerns the 96-site reference mesh alone. There is
no cutoff on the physical stripe width in the conclusion.
-/

@[expose] public section
noncomputable section
open Real Set Dipolar.WindowProfile Dipolar.NodeComparison Dipolar.PhysicalNode
open Dipolar.TailMoments (width)

namespace Dipolar.ReferenceReduction

def Certificate := ∀ q : Zone, ∀ x y : ℝ, Inside q x y → OffsetMix.Reference q x y

variable {h : ℕ} {x y : ℝ}

theorem anchor (w : 32 ≤ h) : width h * first h ∈ Icc (309/100:ℝ) (1571/500) := by
  have a : (h:ℝ) ≥ 32 := by exact_mod_cast w
  have b : 0 < (h:ℝ)+1 := by positivity
  have p := WidePowers.dim h
  have l := mul_le_mul_of_nonneg_left pi_gt_d2.le p.le
  have r := mul_le_mul_of_nonneg_left pi_lt_d4.le p.le
  rw [first,← mul_div_assoc,mem_Icc,le_div_iff₀ b,div_le_iff₀ b]
  unfold width at *
  constructor <;> linarith only [a,l,r]

theorem outer (w : 32 ≤ h) : width h * third h ∈ Icc (927/100:ℝ) (4713/500) := by
  have e : width h * third h = 3*(width h * first h) := by unfold first third;ring
  obtain ⟨l,r⟩ := anchor w
  rw [e]
  exact ⟨by linarith only [l],by linarith only [r]⟩

theorem strip (w : 32 ≤ h) (j : y ∈ Icc 0 (first h)) : (width h*y)^2 ≤ 10 := by
  have t := (mul_le_mul_of_nonneg_left j.2 (WidePowers.dim h).le).trans (anchor w).2
  exact (pow_le_pow_left₀ (mul_nonneg (WidePowers.dim h).le j.1) t 2).trans (by norm_num)

theorem interior (w : 32 ≤ h) (i : x ∈ Icc 0 (third h)) (j : y ∈ Icc 0 (first h)) :
    Inside .near (width h*x) (width h*y) := by
  have t := (mul_le_mul_of_nonneg_left i.2 (WidePowers.dim h).le).trans (outer w).2
  refine ⟨by simp [lowX,sq_nonneg],?_,by simp [lowY,sq_nonneg],strip w j⟩
  exact (pow_le_pow_left₀ (mul_nonneg (WidePowers.dim h).le i.1) t 2).trans
    (by norm_num [topX])

theorem face (w : 32 ≤ h) (j : y ∈ Icc 0 (first h)) :
    Inside .side (width h*third h) (width h*y) := by
  obtain ⟨l,r⟩ := outer w
  refine ⟨?_,?_,by simp [lowY,sq_nonneg],strip w j⟩
  · exact le_trans (by norm_num [lowX]) (pow_le_pow_left₀ (by norm_num) l 2)
  · exact (pow_le_pow_left₀ (by linarith only [l]) r 2).trans (by norm_num [topX])

theorem vertex (w : 32 ≤ h) : Inside .high (width h*first h) (width h*first h) := by
  obtain ⟨l,r⟩ := anchor w
  have a : 9 ≤ (width h*first h)^2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) l 2)
  have b : (width h*first h)^2 ≤ 10 :=
    (pow_le_pow_left₀ (by linarith only [l]) r 2).trans (by norm_num)
  exact ⟨by simpa [lowX] using a,by simpa [topX] using b,by simpa [lowY] using a,b⟩

theorem reduction (r : Certificate) (w : 32 ≤ h) : NodeWindow.Tests h := by
  constructor
  · intro x i y j
    have u := interior w i j
    rw [← center_price]
    exact estimate w u (r _ _ _ u)
  · intro y j
    have u := face w j
    rw [← side_price h (third h)]
    exact estimate w u (r _ _ _ u)
  · have u := vertex w
    rw [← high_price h (first h) (first h)]
    exact estimate w u (r _ _ _ u)

end Dipolar.ReferenceReduction
