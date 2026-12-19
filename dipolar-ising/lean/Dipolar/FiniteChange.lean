module

public import Dipolar.OpenHamiltonian

/-!
# The energy of a finite spin change

For every displacement a, polarize the bond difference as
  (yᵢ - xᵢ)yᵢ₊ₐ + xᵢ(yᵢ₊ₐ - xᵢ₊ₐ).
After translating the second sum, both terms are based at changed sites.
This works in a finite periodic cell and in the full lattice. The bound
on the series is independent of the cell.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.OpenHamiltonian Dipolar.SpectralLaw Dipolar.TiledSquare
open Dipolar.PlaneEnergy (energy)

namespace Dipolar.FiniteChange

def Agrees (F : Finset Site) (x y : Config) : Prop := ∀ i ∉ F, y i = x i

def term (x y : Config) (i a : Site) :=
  (spin i y - spin i x) * (spin (a+i) y + spin (-a+i) x)

def loss (F : Finset Site) (x y : Config) (a : Site) := ∑ i ∈ F, term x y i a

def difference (J : ℝ) (F : Finset Site) (x y : Config) :=
  (∑' a, coupling J a * loss F x y a) / 2

def affected (F : Finset Site) (a : Site) := F ∪ F.image (fun i => -a+i)

variable {F : Finset Site} {x y : Config} {a b : Site} {n : ℕ}

theorem agrees (p : Agrees F x y) (i : Site) (v : i ∉ F) : spin i y = spin i x := by
  simp only [spin,p i v]

theorem bonds (p : Agrees F x y) (a : Site) :
    loss F x y a = ∑ i ∈ affected F a,
      (spin i y * spin (a+i) y - spin i x * spin (a+i) x) := by
  have r : ∑ i ∈ F, (spin i y-spin i x) * spin (a+i) y =
      ∑ i ∈ affected F a, (spin i y-spin i x) * spin (a+i) y := by
    refine sum_subset (subset_union_left) fun i _ h => ?_
    rw [agrees p i h,sub_self,zero_mul]
  have s : ∑ i ∈ F, (spin i y-spin i x) * spin (-a+i) x =
      ∑ i ∈ affected F a, (spin (a+i) y-spin (a+i) x) * spin i x := by
    refine sum_of_injOn (fun i => -a+i)
      (fun _ _ _ _ e => add_left_cancel e) (fun i hi =>
        mem_union_right _ (mem_image_of_mem _ hi)) ?_ ?_
    · intro i _ h
      have u : a+i ∉ F := fun g => h ⟨a+i,g,neg_add_cancel_left a i⟩
      rw [agrees p _ u,sub_self,zero_mul]
    · intro i _
      rw [add_neg_cancel_left]
  simp only [loss,term,mul_add]
  rw [sum_add_distrib,r,s,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem bound (F : Finset Site) (x y : Config) (a : Site) :
    ‖loss F x y a‖ ≤ F.card * (4:ℝ) := by
  apply le_trans (norm_sum_le _ _)
  have u (i : Site) : ‖term x y i a‖ ≤ 4 := by
    unfold term
    rw [norm_mul]
    have v := mul_le_mul (norm_sub_le (spin i y) (spin i x))
      (norm_add_le (spin (a+i) y) (spin (-a+i) x)) (norm_nonneg _) (by positivity)
    norm_num only [spin_norm] at v
    linarith only [v]
  exact (sum_le_sum (fun i _ => u i)).trans (by simp)

theorem envelope (J : ℝ) (F : Finset Site) (x y : Config) (a : Site) :
    ‖coupling J a * loss F x y a‖ ≤ ‖coupling J a‖ * (F.card * 4) := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (bound _ _ _ _) (norm_nonneg _)

theorem converges (J : ℝ) (F : Finset Site) (x y : Config) :
    Summable (fun a => coupling J a * loss F x y a) :=
  ((coupling_sum J).norm.mul_right (F.card * (4:ℝ))).of_norm_bounded (envelope J F x y)

theorem limit {X Y : ℕ → Config} (J : ℝ) (F : Finset Site)
    (l : ∀ i, ∀ᶠ n in atTop, X n i = x i) (r : ∀ i, ∀ᶠ n in atTop, Y n i = y i) :
    Tendsto (fun n => difference J F (X n) (Y n)) atTop (𝓝 (difference J F x y)) := by
  apply Tendsto.div_const
  refine tendsto_tsum_of_dominated_convergence
    ((coupling_sum J).norm.mul_right (F.card * (4:ℝ))) ?_
    (Eventually.of_forall fun n => envelope J F (X n) (Y n))
  intro a
  have t : ∀ᶠ n in atTop, ∀ i ∈ F, term (X n) (Y n) i a = term x y i a := by
    refine (F.eventually_all).mpr fun i _ => ?_
    filter_upwards [l i,r i,r (a+i),l (-a+i)] with n e f g j
    simp [term,spin,e,f,g,j]
  exact tendsto_const_nhds.congr' (t.mono fun n h =>
    congrArg (coupling J a * ·) (sum_congr rfl h).symm)

end Dipolar.FiniteChange
