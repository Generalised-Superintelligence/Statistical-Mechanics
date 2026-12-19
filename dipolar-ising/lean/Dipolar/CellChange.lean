module

public import Dipolar.FiniteChange
public import Dipolar.BlockTest

/-!
# Inserting a change into a periodic cell

Reindex the incoming bonds modulo the cell before restricting the sum
to the sites at which the two configurations differ. The resulting
identity holds for arbitrarily long displacements, including all images.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.OpenHamiltonian Dipolar.SpectralLaw Dipolar.TiledSquare
open Dipolar.FiniteChange Dipolar.BlockTest
open Dipolar.PlaneEnergy (energy)

namespace Dipolar.CellChange

def insertAt (n : ℕ) (b : Site) (x : Config) := shift b (tile n (shift (-b) x))

def average (n : ℕ) (b : Site) (x : Config) := law n (shift (-b) x)

def Fits (n : ℕ) (b : Site) (F : Finset Site) := ∀ i ∈ F, i+b ∈ box n

variable {n : ℕ} {b : Site} {F : Finset Site} {x y : Config}

theorem same (x : Config) {i : Site} (e : i+b ∈ box n) : insertAt n b x i = x i := by
  simp [insertAt,shift_apply,tile,fixed e]

theorem fixed_background (b : Site) (e : tile n x = x) : insertAt n b x = x := by
  have g (i : Site) : x (wrap n i) = x i := congrFun e i
  funext i
  simp only [insertAt,shift_apply,tile,Function.comp_apply]
  rw [add_comm _ (-b),← g (-b + wrap n (i+b)),wrap_add,g]
  simp

theorem translated (x : Config) (i a : Site) :
    spin (a+(i+b)) (tile n (shift (-b) x)) = spin (a+i) (insertAt n b x) := by
  rw [insertAt,spin_shift,add_assoc]

theorem insert_loss (t : Fits n b F) (p : Agrees F x y) (a : Site) :
    loss F (insertAt n b x) (insertAt n b y) a =
      loss (box n) (tile n (shift (-b) x)) (tile n (shift (-b) y)) a := by
  refine sum_of_injOn (fun i => i+b) (fun _ _ _ _ e => add_right_cancel e)
    (fun i hi => t i hi) ?_ ?_
  · intro i hi h
    have u : i+ -b ∉ F := by
      intro v
      exact h ⟨_,v,neg_add_cancel_right i b⟩
    rw [term,inside _ hi,inside _ hi,spin_shift,spin_shift,agrees p _ u,sub_self,zero_mul]
  · intro i _
    rw [term,term,translated,translated,insertAt,insertAt,spin_shift,spin_shift]

theorem reindex_bonds (n : ℕ) (x y : Config) (a : Site) :
    loss (box n) (tile n x) (tile n y) a =
      area n * (pair (law n y) a - pair (law n x) a) := by
  let f (i : Site) := (spin i (tile n y)-spin i (tile n x)) * spin (-a+i) (tile n x)
  have r (i j : Site) (z : Config) :
      spin (j+wrap n i) (tile n z) = spin (j+i) (tile n z) := by
    rw [← spin_shift,periodic,spin_shift]
  have v (i : Site) (z : Config) : spin (wrap n i) (tile n z) = spin i (tile n z) := by
    simpa only [zero_add] using r i 0 z
  have s (i : Site) : f (wrap n (a+i)) =
      (spin (a+i) (tile n y) - spin (a+i) (tile n x)) * spin i (tile n x) := by
    unfold f
    rw [v,v,r,neg_add_cancel_left]
  have m := reindex n a f
  simp_rw [s] at m
  rw [pair_eq,pair_eq,← sub_div,mul_div_cancel₀ _ (area_pos n).ne',← sum_sub_distrib]
  unfold loss term
  simp_rw [mul_add]
  rw [sum_add_distrib,← show ∑ i ∈ box n,
    (spin (a+i) (tile n y)-spin (a+i) (tile n x))*spin i (tile n x) = _ from m,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [inside _ hi,inside _ hi]
  ring

theorem formula (J : ℝ) (t : Fits n b F) (p : Agrees F x y) :
    difference J F (insertAt n b x) (insertAt n b y) =
      area n * (energy (average n b y) J 0 - energy (average n b x) J 0) := by
  have g (z : Config) := weighted (coupling_sum J)
    (SpectralGap.bound_one (correlation (invariant n (shift (-b) z))))
  unfold difference average
  rw [series (invariant n _),series (invariant n _)]
  simp_rw [insert_loss t p,reindex_bonds,mul_left_comm (coupling J _) (area n),mul_sub (coupling J _)]
  rw [tsum_mul_left,(g y).tsum_sub (g x)]
  ring

theorem count (A : Set Config) (m : MeasurableSet A) (y : Config) (t : Fits n b F)
    (k : ∀ i ∈ F, shift i (insertAt n b y) ∈ A) :
    (F.card:ℝ) ≤ area n * (average n b y).real A := by
  let f := A.indicator (fun _ => (1:ℝ))
  let g (i : Site) := f (shift i (tile n (shift (-b) y)))
  have e : (average n b y).real A = (∑ i ∈ box n, g i) / area n := by
    have h := integrate n (shift (-b) y) f
    unfold f at h
    rw [integral_indicator_const _ m,smul_eq_mul,mul_one] at h
    exact h
  have u : ∑ i ∈ F, g (i+b) = (F.card:ℝ) := by
    have l : ∑ i ∈ F, g (i+b) = ∑ _i ∈ F, (1:ℝ) := by
      refine sum_congr rfl fun i hi => ?_
      have v := k i hi
      rw [insertAt,shift_add] at v
      exact Set.indicator_of_mem v _
    simp [l]
  have h : F.image (fun i => i+b) ⊆ box n := by
    intro j hj
    obtain ⟨i,r,rfl⟩ := mem_image.mp hj
    exact t i r
  rw [e,mul_div_cancel₀ _ (area_pos n).ne',← u,← sum_image
    (f:=g) (fun _ _ _ _ e => add_right_cancel e)]
  exact sum_le_sum_of_subset_of_nonneg h fun i _ _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _

end Dipolar.CellChange
