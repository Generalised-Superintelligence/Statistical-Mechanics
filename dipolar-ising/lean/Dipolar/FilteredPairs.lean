module

public import Dipolar.FiniteFilter
public import Dipolar.FiniteChange

/-!
# Exact correlations after a finite change

Each change in pair energy has finite support in the base site. This
allows arbitrary translations and two discrete differences before
taking the long-range sum. The identities below do not discard the
bonds leaving the altered region.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.FiniteFilter

namespace Dipolar.FilteredPairs

def mean (S : Finset Site) (x : Config) (i : Site) :=
  (∑ j ∈ S, spin (i+j) x) / S.card

def step (u : Site) (x : Config) (i : Site) := spin (i+u) x - spin i x

def second (f : Kernel) (a u v : Site) :=
  (f (a+u+v) - f (a+u)) - (f (a+v) - f a)

def pair (x y : Config) (a i : Site) :=
  spin i y * spin (a+i) y - spin i x * spin (a+i) x

variable {F S : Finset Site} {x y : Config}

theorem raw (p : Agrees F x y) (a : Site) : HasSum (pair x y a) (loss F x y a) := by
  rw [bonds p]
  refine hasSum_sum_of_ne_finset_zero (s := affected F a) ?_
  intro i hi
  have u : i ∉ F := fun e => hi (mem_union_left _ e)
  have v : a+i ∉ F := fun e => hi (mem_union_right _
    (mem_image.mpr ⟨_,e,neg_add_cancel_left ..⟩))
  rw [pair,agrees p _ u,agrees p _ v,sub_self]

theorem shifted (p : Agrees F x y) (a u v : Site) :
    HasSum (fun i => spin (i+u) y * spin (a+i+v) y -
      spin (i+u) x * spin (a+i+v) x) (loss F x y (a+(v-u))) := by
  have h := (Equiv.addRight u).hasSum_iff.mpr (raw p (a+(v-u)))
  simp only [Function.comp_def,show ∀ w, Equiv.addRight u w = w + u from fun _ => rfl,pair,
    show ∀ i : Site, a+(v-u)+(i+u)=a+i+v from fun i => by abel] at h
  exact h

theorem delta (p : Agrees F x y) (a u v : Site) :
    HasSum (fun i => step (-u) y i * step v y (a+i) - step (-u) x i * step v x (a+i))
      (second (loss F x y) a u v) := by
  have h := ((shifted p a (-u) v).sub (shifted p a (-u) 0)).sub
    ((shifted p a 0 v).sub (shifted p a 0 0))
  simp only [sub_neg_eq_add,add_zero,sub_zero,zero_add,show a+(v+u)=a+u+v by abel] at h
  unfold second
  convert h using 1
  ext i
  unfold step
  ring

theorem product (S : Finset Site) (a i : Site) (x : Config) :
    mean S x i * mean S x (a+i) =
      (∑ j ∈ S ×ˢ S, spin (i+j.1) x * spin (a+i+j.2) x) / (S.card:ℝ)^2 := by
  rw [mean,mean,div_mul_div_comm,Finset.sum_product,Finset.sum_mul,pow_two]
  simp_rw [Finset.mul_sum]

theorem box (p : Agrees F x y) (S : Finset Site) (a : Site) :
    HasSum (fun i => mean S y i * mean S y (a+i) - mean S x i * mean S x (a+i))
      (average S (loss F x y) a) := by
  have w (j : Site × Site) :
      HasSum (fun i => spin (i+j.2) y * spin (a+i+j.1) y -
        spin (i+j.2) x * spin (a+i+j.1) x) (loss F x y (a+(j.1-j.2))) :=
    shifted p a j.2 j.1
  have h := (hasSum_sum (s := S ×ˢ S) (fun j _ => w j)).div_const ((S.card:ℝ)^2)
  simp only [sum_sub_distrib,sub_div] at h
  simp_rw [product]
  have e (q : Config) (i : Site) :
      (∑ j ∈ S ×ˢ S, spin (i+j.1) q * spin (a+i+j.2) q) =
      ∑ j ∈ S ×ˢ S, spin (i+j.2) q * spin (a+i+j.1) q := by
    rw [sum_product,sum_product,sum_comm]
  simp_rw [e y,e x]
  exact h

theorem mean_bound (S : Finset Site) (x : Config) (i : Site) : |mean S x i| ≤ 1 := by
  rw [mean,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) S.card)]
  by_cases h : S.Nonempty
  · rw [div_le_iff₀ (by exact_mod_cast card_pos.mpr h : 0 < (S.card:ℝ)),one_mul]
    apply (abs_sum_le_sum_abs ..).trans
    simp [← Real.norm_eq_abs,spin_norm]
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem step_bound (u : Site) (x : Config) (i : Site) : |step u x i| ≤ 2 := by
  rw [step,← Real.norm_eq_abs]
  exact (norm_sub_le ..).trans (by rw [spin_norm,spin_norm];norm_num)

end Dipolar.FilteredPairs
