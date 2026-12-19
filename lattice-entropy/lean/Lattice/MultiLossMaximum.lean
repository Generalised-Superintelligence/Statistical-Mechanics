module

public import Continuum.ProjectedArea

/-!
# A finite maximum with zero as an additional candidate
-/

@[expose] public section
noncomputable section
open Set Topology InnerProductSpace
open scoped Classical InnerProductSpace
open Continuum.Directions (Sphere)
namespace Lattice.MultiLoss

variable {ι : Type*}

def maximum (V : Finset ι) (f : ι → ℝ) : ℝ :=
  (insert 0 (V.image f)).max' (by simp)

theorem maximum_nonneg (V : Finset ι) (f : ι → ℝ) :
    0 ≤ maximum V f :=
  Finset.le_max' _ _ (by simp)

theorem le_maximum (V : Finset ι) (f : ι → ℝ) {v : ι} (h : v ∈ V) :
    f v ≤ maximum V f :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f h))

theorem maximum_le (V : Finset ι) (f : ι → ℝ) {M : ℝ} (p : 0 ≤ M)
    (h : ∀ v ∈ V, f v ≤ M) : maximum V f ≤ M := by
  apply Finset.max'_le
  intro x hx
  rcases Finset.mem_insert.mp hx with e|e
  · rwa [e]
  obtain ⟨v,vh,rfl⟩ := Finset.mem_image.mp e
  exact h v vh

theorem maximum_mem (V : Finset ι) (f : ι → ℝ) :
    maximum V f = 0 ∨ ∃ v ∈ V, f v = maximum V f := by
  have e := Finset.max'_mem (insert 0 (V.image f)) (by simp : (insert 0 (V.image f)).Nonempty)
  exact (Finset.mem_insert.mp e).imp_right Finset.mem_image.mp

theorem maximum_empty (f : ι → ℝ) : maximum ∅ f = 0 := by
  apply le_antisymm
  · exact maximum_le _ _ le_rfl (by simp)
  exact maximum_nonneg _ _

theorem maximum_insert [DecidableEq ι] (V : Finset ι) (f : ι → ℝ) (v : ι) :
    maximum (insert v V) f = max (f v) (maximum V f) := by
  apply le_antisymm
  · refine maximum_le _ _ ((maximum_nonneg V f).trans (le_max_right _ _)) ?_
    intro w hw
    rcases Finset.mem_insert.mp hw with e|e
    · rw [e]; exact le_max_left _ _
    exact (le_maximum V f e).trans (le_max_right _ _)
  apply max_le
  · exact le_maximum _ _ (Finset.mem_insert_self ..)
  exact maximum_le V f (maximum_nonneg _ _) (fun w hw =>
    le_maximum _ _ (Finset.mem_insert_of_mem hw))

theorem maximum_approx (V : Finset ι) (f g : ι → ℝ) {δ : ℝ}
    (p : 0 ≤ δ) (h : ∀ v ∈ V, |f v-g v| ≤ δ) :
    |maximum V f-maximum V g| ≤ δ := by
  have a : maximum V f ≤ maximum V g+δ := by
    refine maximum_le _ _ (add_nonneg (maximum_nonneg _ _) p) ?_
    intro v hv
    have l := (abs_le.mp (h v hv)).2
    linarith [le_maximum V g hv]
  have b : maximum V g ≤ maximum V f+δ := by
    refine maximum_le _ _ (add_nonneg (maximum_nonneg _ _) p) ?_
    intro v hv
    have l := (abs_le.mp (h v hv)).1
    linarith [le_maximum V f hv]
  rw [abs_le]
  constructor <;> linarith

theorem maximum_scale (V : Finset ι) (f : ι → ℝ) {c : ℝ} (p : 0 ≤ c) :
    maximum V (fun v => c*f v) = c*maximum V f := by
  apply le_antisymm
  · exact maximum_le _ _ (mul_nonneg p (maximum_nonneg _ _)) (fun v hv =>
      mul_le_mul_of_nonneg_left (le_maximum _ _ hv) p)
  rcases maximum_mem V f with e|⟨v,hv,e⟩
  · rw [e,mul_zero]
    exact maximum_nonneg _ _
  rw [← e]
  exact le_maximum V (fun v => c*f v) hv

theorem maximum_continuous {X : Type*} [TopologicalSpace X] (V : Finset ι)
    (f : ι → X → ℝ) (h : ∀ v ∈ V, Continuous (f v)) :
    Continuous (fun x => maximum V (fun v => f v x)) := by
  induction V using Finset.induction_on with
  | empty => simpa only [maximum_empty] using (continuous_const : Continuous fun _ : X => (0:ℝ))
  | @insert v V n ih =>
    simp_rw [maximum_insert]
    exact (h v (Finset.mem_insert_self ..)).max
      (ih (fun w hw => h w (Finset.mem_insert_of_mem hw)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def peak (V : Finset E) (u : Sphere E) : ℝ :=
  maximum V (fun v => ⟪(u:E),v⟫_ℝ)

theorem peak_continuous (V : Finset E) : Continuous (peak V) :=
  maximum_continuous V _ (fun _ _ => continuous_subtype_val.inner continuous_const)

end Lattice.MultiLoss
