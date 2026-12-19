module

public import Thermal.KernelMixing

/-!
# Exchange and volume may vary together

A single-site balance identity in a finite ensemble must hold only once
the site is well inside the box. The parameter in that identity may
change with the box. A uniform estimate for expectations of moving
tests lets both limits pass at once.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open Thermal.Cuts Thermal.Specification Thermal.Pure Thermal.Mixing
namespace Thermal.WeakLimit

variable {I : Type} {ι : Type*} {l : Filter ι}

variable [Countable I]

theorem means_lipschitz (μ : Law I) (f g : Test I) :
    ‖means μ f - means μ g‖ ≤ ‖f-g‖ := by
  unfold means
  rw [← integral_sub (integrable_test μ f) (integrable_test μ g)]
  have h := norm_integral_le_of_norm_le_const (μ := (μ : Measure (Config I)))
    (f := fun x => f x - g x)
    (C := ‖f-g‖) (Eventually.of_forall fun x => (f-g).norm_coe_le_norm x)
  simpa only [probReal_univ,mul_one] using h

variable {ν : ι → Law I} {μ : Law I}

theorem moving_test {E : Type*} [TopologicalSpace E] {u : ι → E} {a : E}
    (h : Tendsto ν l (𝓝 μ)) (hu : Tendsto u l (𝓝 a))
    {G : E × Config I → ℝ} (hG : Continuous G) :
    Tendsto (fun n => ∫ x, G (u n,x) ∂(ν n : Measure (Config I))) l
      (𝓝 (∫ x, G (a,x) ∂(μ : Measure (Config I)))) := by
  let F := (⟨G,hG⟩ : C(E × Config I,ℝ)).curry
  have zero : Tendsto (fun n => means (ν n) (F (u n)) - means (ν n) (F a)) l (𝓝 0) := by
    apply squeeze_zero_norm (fun n => means_lipschitz (ν n) (F (u n)) (F a))
    exact tendsto_iff_norm_sub_tendsto_zero.mp ((F.continuous.tendsto a).comp hu)
  have fixed : Tendsto (fun n => means (ν n) (F a)) l (𝓝 (means μ (F a))) :=
    ((continuous_mean (F a).continuous).tendsto μ).comp h
  change Tendsto (fun n => means (ν n) (F (u n))) l (𝓝 (means μ (F a)))
  simpa only [sub_add_cancel,zero_add] using zero.add fixed

/-- The row, with the spin at its center included, is affine in exchange. -/
def Affine (P : ℝ → Pair I) : Prop :=
  ∀ t i j, (P t).K i j = (P 0).K i j + t * ((P 1).K i j - (P 0).K i j)

omit [Countable I] in
theorem affine_row {P : ℝ → Pair I} (h : Affine P) (t : ℝ) (i : I) (x : Config I) :
    row (P t) i x = row (P 0) i x + t * (row (P 1) i x - row (P 0) i x) := by
  have h₀ := summable_bond (P 0) x i
  have h₁ := summable_bond (P 1) x i
  unfold row
  rw [← h₁.tsum_sub h₀,← tsum_mul_left,← h₀.tsum_add ((h₁.sub h₀).mul_left t)]
  refine tsum_congr fun j => ?_
  unfold bond
  rw [h t i j]
  ring

omit [Countable I] in
theorem row_joint {P : ℝ → Pair I} (h : Affine P) (i : I) :
    Continuous fun z : ℝ × Config I => row (P z.1) i z.2 := by
  have eq (z : ℝ × Config I) := affine_row h z.1 i z.2
  conv => enter [1,z]; rw [eq z]
  have c (t : ℝ) := (continuous_row (P t) i).comp (continuous_snd (X := ℝ))
  exact (c 0).add (continuous_fst.mul ((c 1).sub (c 0)))

variable [DecidableEq I]

theorem gibbs_limit [l.NeBot] {P : ℝ → Pair I} {β t : ℝ} {u : ι → ℝ}
    (aff : Affine P) (h : Tendsto ν l (𝓝 μ)) (hu : Tendsto u l (𝓝 t))
    (balance : ∀ i, ∀ᶠ n in l, balanced (P (u n)) β i (ν n)) :
    IsGibbs (P t) β μ := by
  apply balanced_gibbs
  intro i f hf
  have left := ((continuous_mean (hf.comp (continuous_flip i))).tendsto μ).comp h
  let G (z : ℝ × Config I) := Real.exp (2 * β * row (P z.1) i z.2) * f z.2
  have right := moving_test h hu (G := G)
    ((Real.continuous_exp.comp (continuous_const.mul (row_joint aff i))).mul
      (hf.comp continuous_snd))
  exact tendsto_nhds_unique_of_eventuallyEq left right
    ((balance i).mono fun n hn => hn f hf)

open Thermal.Grid
variable {d : ℕ} [NeZero d] {s : ℝ}

/-- The full power-law interaction on the hypercubic lattice, including
the nearest-neighbor correction and zero diagonal. -/
def inversePower (hs : (d : ℝ) < s) (J : ℝ) : Pair (Site d) where
  K i j := physical d s J (i-j)
  sym i j := by simp only [physical,rad_sub,dist_comm (xy i) (xy j)]
  diagonal i := by
    have neg : -s ≠ 0 := neg_ne_zero.mpr (lt_trans (Nat.cast_pos.mpr (NeZero.pos d)) hs).ne'
    unfold physical
    rw [rad_sub,dist_self,Real.zero_rpow neg]
    norm_num
  finite i := by
    have h := physical_sum d J (q := s-1) (by linarith)
    simpa only [sub_add_cancel,Function.comp_def,Equiv.subLeft_apply] using
      (Equiv.subLeft i).summable_iff.mpr h

theorem inversePower_affine (hs : (d : ℝ) < s) : Affine (inversePower hs) := by
  intro t i j
  simp only [inversePower,physical]
  split <;> ring

theorem inversePower_three (J : ℝ) :
    inversePower (d := 2) (s := 3) (by norm_num) J = dipolar J := rfl

end Thermal.WeakLimit
