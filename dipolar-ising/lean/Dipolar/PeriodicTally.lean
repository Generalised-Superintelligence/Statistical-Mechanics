module

public import Dipolar.TiledSquare
public import Dipolar.EdgeBoundary

/-!
# Boundary discrepancy of an arbitrary periodic weight
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.TiledSquare
open scoped Classical
namespace Dipolar.PeriodicTally

variable {C : ℝ} {n : ℕ} {v : Site → ℝ}

def average (n : ℕ) (v : Site → ℝ) := (∑ a ∈ SpectralLaw.box n, v a) / area n

def factor (n : ℕ) :=
  (∑ a ∈ SpectralLaw.box n, ((LatticeDecay.size a : ℝ) + LatticeDecay.size (-a))) / area n

theorem restrict (v : Site → ℝ) (D U : Finset Site) (p : 0 ≤ C)
    (h : ∀ i, 0 ≤ v i ∧ v i ≤ C) :
    ∑ i ∈ D, v i ≤ ∑ i ∈ D \ U, v i + U.card*C := by
  have e : D \ (D ∩ U) = D \ U := by ext i; simp
  have w := sum_sdiff (inter_subset_left (s₁ := D) (s₂ := U)) (f := v)
  rw [e] at w
  rw [← w]
  refine add_le_add le_rfl ?_
  calc ∑ i ∈ D ∩ U, v i
    _ ≤ ∑ _ ∈ D ∩ U, C := sum_le_sum fun i _ => (h i).2
    _ = (D ∩ U).card*C := by rw [sum_const,nsmul_eq_mul]
    _ ≤ U.card*C := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card inter_subset_right)) p

theorem slide (v : Site → ℝ) (D : Finset Site) (a : Site) (p : 0 ≤ C)
    (h : ∀ i, 0 ≤ v i ∧ v i ≤ C) :
    ∑ i ∈ D, v (i+a) ≤ ∑ i ∈ D, v i + (LatticeDecay.size a : ℝ)*perimeter D*C := by
  have b : (D \ exits D a).image (· + a) ⊆ D := by
    intro i t
    obtain ⟨j,j₁,rfl⟩ := mem_image.mp t
    obtain ⟨r,e⟩ := mem_sdiff.mp j₁
    exact Classical.byContradiction fun z => e (mem_filter.mpr ⟨r,z⟩)
  refine (restrict (fun i => v (i+a)) D (exits D a) p (fun _ => h _)).trans
    (add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ p))
  · rw [← sum_image (add_left_injective a).injOn]
    exact sum_le_sum_of_subset_of_nonneg b (fun i _ _ => (h i).1)
  exact_mod_cast EdgeBoundary.count D a

theorem compare (v : Site → ℝ) (D : Finset Site) (a : Site) (p : 0 ≤ C)
    (h : ∀ i, 0 ≤ v i ∧ v i ≤ C) :
    |∑ i ∈ D, v i - ∑ i ∈ D, v (i+a)| ≤
      ((LatticeDecay.size a : ℝ) + LatticeDecay.size (-a))*perimeter D*C := by
  have k := slide (fun i => v (i+a)) D (-a) p (fun _ => h _)
  simp only [neg_add_cancel_right] at k
  rw [add_mul,add_mul]
  have b (i : Site) : 0 ≤ (LatticeDecay.size i:ℝ)*perimeter D*C := by positivity
  exact abs_le.mpr ⟨by linarith only [slide v D a p h,b (-a)], by linarith only [k,b a]⟩

theorem bound (p : 0 ≤ C) (h : ∀ i, 0 ≤ v i ∧ v i ≤ C)
    (u : ∀ i, v (wrap n i) = v i) (D : Finset Site) :
    |∑ i ∈ D, v i - D.card*average n v| ≤ factor n*C*perimeter D := by
  have t (i : Site) : ∑ a ∈ SpectralLaw.box n, v (i+a) = ∑ a ∈ SpectralLaw.box n, v a := by
    simpa only [u] using reindex n i v
  have k := (abs_sum_le_sum_abs (fun a => ∑ i ∈ D, v i - ∑ i ∈ D, v (i+a))
    (SpectralLaw.box n)).trans (sum_le_sum fun a _ => compare v D a p h)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_comm (s := SpectralLaw.box n) (t := D)] at k
  simp only [t,sum_const,nsmul_eq_mul,← sum_mul] at k
  have e (a b : ℝ) : a - b / area n = (area n*a-b)/area n := by
    rw [sub_div,mul_div_cancel_left₀ _ (area_pos n).ne']
  rw [average,factor,← mul_div_assoc,e,abs_div,abs_of_pos (area_pos n),
    div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right (area_pos n)]
  exact k.trans_eq (by ring)

/-- Count an image using any relation whose fibres contain at most one
source element. No ambient map outside the two finite sets is needed. -/
theorem transfer {α δ : Type*} (S : Finset α) (T : Finset δ)
    (f : α → ℝ) (g : δ → ℝ) (R : α → δ → Prop)
    (k : ∀ i ∈ S, ∃ j ∈ T, R i j)
    (h : ∀ i ∈ S, ∀ j ∈ T, R i j → f i = g j)
    (u : ∀ i ∈ S, ∀ j ∈ S, ∀ t ∈ T, R i t → R j t → i = j)
    (w : ∀ j ∈ T, 0 ≤ g j) :
    ∑ i ∈ S, f i ≤ ∑ j ∈ T, g j := by
  choose b t r using (fun i : S => k i i.property)
  have e : Set.InjOn b (↑(univ : Finset S)) := by
    intro i _ j _ l
    exact Subtype.ext (u _ i.property _ j.property _ (t j) (l ▸ r i) (r j))
  have m : (univ : Finset S).image b ⊆ T := by
    intro a z
    obtain ⟨i,_,rfl⟩ := mem_image.mp z
    exact t i
  have v := sum_le_sum_of_subset_of_nonneg (f := g) m (fun j a _ => w j a)
  rw [sum_image e] at v
  rw [← sum_attach S f]
  exact le_trans (le_of_eq (sum_congr (show S.attach = univ by simp)
    (fun i _ => h _ i.property _ (t i) (r i)))) v

end Dipolar.PeriodicTally
