module

public import Thermal.GroundField

/-!
# Arbitrary exterior spins

The exterior can be chosen separately for each volume. Keep all pairs with
at least one endpoint in the cube. An internal pair is counted twice with
a factor 1/2 in the score, while a crossing pair is counted exactly once.
The boundary cost per site tends to zero for every summable interaction.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Thermal.Grid

open Replica Cuts

variable {d L : ℕ}

abbrev Outside (i : Box d L) := ↥((↑(displacements i) : Set (Site d))ᶜ)

/-- A displacement is missing exactly when its other endpoint lies outside. -/
theorem outside_iff (i : Box d L) (z : Site d) :
    z ∉ displacements i ↔ loc i - z ∉ Set.range (@loc d L) := by
  simp only [displacements, mem_image, mem_univ, true_and, Set.mem_range]
  simp_rw [sub_eq_iff_eq_add', eq_sub_iff_add_eq]
  exact not_congr (exists_congr fun _ => eq_comm)

def cross (f : Site d → ℝ) (η : Spins (Site d)) (i : Box d L) :=
  ∑' z : Outside i, f z.val * sign η (loc i - z.val)

def exteriorScore (f : Site d → ℝ) (L : ℕ) (η : Spins (Site d)) (a : ℝ)
    (σ : Spins (Box d L)) :=
  score (matrix f L) a σ - ∑ i, sign σ i * cross f η i

def exteriorPressure (f : Site d → ℝ) (β a : ℝ) (η : Spins (Site d)) (L : ℕ) :=
  Gibbs.free β (exteriorScore f L η a) / Fintype.card (Box d L)

def exteriorGround (f : Site d → ℝ) (a : ℝ) (η : Spins (Site d)) (L : ℕ) :=
  best (exteriorScore f L η a) / Fintype.card (Box d L)

def exteriorMean (f : Site d → ℝ) (β a : ℝ) (η : Spins (Site d)) (L : ℕ) :=
  Gibbs.avg β (exteriorScore f L η a) mag / Fintype.card (Box d L)

private lemma unit_spin {ι} (σ : Spins ι) (i : ι) : |sign σ i| = 1 := by
  unfold sign
  split <;> simp

lemma cross_bound {f : Site d → ℝ} (hf : Summable (fun z => |f z|)) (η : Spins (Site d))
    (i : Box d L) :
    |cross f η i| ≤ (∑' z, |f z|) - ∑ j, matrix (fun z => |f z|) L i j := by
  have h : (∑' z, |f z|) - ∑ z ∈ displacements i, |f z| =
      ∑' z : Outside i, |f z.val| := by
    rw [← hf.sum_add_tsum_compl (s := displacements i), add_sub_cancel_left]
  rw [row_sum, h, cross, ← Real.norm_eq_abs]
  have g : Summable (fun z : Outside i => ‖f z.val * sign η (loc i - z.val)‖) := by
    simp only [Real.norm_eq_abs, abs_mul, unit_spin, mul_one]
    exact hf.subtype _
  simpa only [Real.norm_eq_abs, abs_mul, unit_spin, mul_one] using norm_tsum_le_tsum_norm g

lemma exterior_error {f : Site d → ℝ} (hf : Summable (fun z => |f z|))
    (a : ℝ) (η : Spins (Site d)) (σ : Spins (Box d L)) :
    |exteriorScore f L η a σ - score (matrix f L) a σ| ≤
      shortfall (matrix (fun z => |f z|) L) (∑' z, |f z|) := by
  rw [exteriorScore, sub_right_comm, sub_self, zero_sub, abs_neg]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, unit_spin, one_mul]
  exact cross_bound hf η i

lemma best_lipschitz {Ω : Type*} [Fintype Ω] [Nonempty Ω] (h g : Ω → ℝ)
    {c : ℝ} (small : ∀ i, |h i - g i| ≤ c) : |best h - best g| ≤ c := by
  obtain ⟨x,hx,ex⟩ := exists_mem_eq_sup' univ_nonempty h
  obtain ⟨y,hy,ey⟩ := exists_mem_eq_sup' univ_nonempty g
  unfold best
  rw [abs_le]
  constructor
  · rw [ey]
    linarith [(abs_le.mp (small y)).1, le_sup' h hy]
  · rw [ex]
    linarith [(abs_le.mp (small x)).2, le_sup' g hx]

private theorem compare {f : Site d → ℝ} (hf : Summable (fun z => |f z|))
    {g h : ℕ → ℝ} {c : ℝ} (limit : Tendsto g atTop (𝓝 c))
    (small : ∀ L, |h L - g L| ≤ boundary (fun z => |f z|) L) :
    Tendsto h atTop (𝓝 c) := by
  have t := boundary_limit (fun _ => abs_nonneg _) hf
  have t₁ := limit.sub t
  have t₂ := limit.add t
  rw [sub_zero] at t₁
  rw [add_zero] at t₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le t₁ t₂
    (fun n => by linarith [(abs_le.mp (small n)).1])
    (fun n => by linarith [(abs_le.mp (small n)).2])

variable (d : ℕ) [NeZero d] {s β : ℝ} (J : ℝ)

theorem exterior_converges (hs : (d:ℝ) < s) (temp : 0 < β)
    (a : ℝ) (η : ℕ → Spins (Site d)) :
    Tendsto (fun L => exteriorPressure (physical d s J) β a (η L) L)
      atTop (𝓝 (pressureLimit d s J β a)) := by
  have hf : Summable (fun z => |physical d s J z|) := by
    simpa only [sub_add_cancel] using physical_sum d J (show (d:ℝ)-1 < s-1 by linarith)
  refine compare hf (converges d J hs temp a) (fun L => ?_)
  rw [exteriorPressure, boxPressure, pressure, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    (free_lipschitz _ _ temp (exterior_error hf a (η L))) (by positivity)

theorem exterior_ground_converges (hs : (d:ℝ) < s)
    (a : ℝ) (η : ℕ → Spins (Site d)) :
    Tendsto (fun L => exteriorGround (physical d s J) a (η L) L)
      atTop (𝓝 (groundLimit d s J a)) := by
  have hf : Summable (fun z => |physical d s J z|) := by
    simpa only [sub_add_cancel] using physical_sum d J (show (d:ℝ)-1 < s-1 by linarith)
  refine compare hf (ground_converges d J hs a) (fun L => ?_)
  rw [exteriorGround, groundBox, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    (best_lipschitz _ _ (exterior_error hf a (η L))) (by positivity)

/-- Biskup, Chayes and Kivelson, Section 5, Problem 1.
The free energy of (2.7) is C¹ at every real field. -/
theorem problem_one (s J β : ℝ) (hs : (d:ℝ) < s) (upper : s ≤ (d:ℝ)+1) (temp : 0 < β) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ ∀ a : ℝ, ∀ η : ℕ → Spins (Site d),
      Tendsto (fun L => -exteriorPressure (physical d s J) β a (η L) L)
        atTop (𝓝 (F a)) := by
  exact ⟨_, (no_jump d s J β hs upper temp).2.1.neg, fun a η =>
    (exterior_converges d J hs temp a η).neg⟩

end Thermal.Grid
#print axioms Thermal.Grid.problem_one
#print axioms Thermal.Grid.exterior_ground_converges
