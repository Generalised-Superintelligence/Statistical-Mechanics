module

public import Thermal.Boxes

/-!
# Existence of the lattice pressure

Tile an mn cube by m^d copies of the n cube. Removing the bonds between
copies costs at most their missing mass. Comparing two cubes to a common
multiple gives a Cauchy estimate with no leftover strip.
-/

@[expose] public section
open Finset Filter Topology
noncomputable section
namespace Thermal.Grid

open Replica Cuts

theorem free_lipschitz {Ω : Type*} [Fintype Ω] [Nonempty Ω] (h g : Ω → ℝ)
    {β c : ℝ} (temp : 0 < β) (small : ∀ i, |h i - g i| ≤ c) :
    |Gibbs.free β h - Gibbs.free β g| ≤ c := by
  have h₁ := Gibbs.support β g h temp
  have h₂ := Gibbs.support β h g temp
  have t := abs_le.mp (Gibbs.bounded β g small)
  have w := abs_le.mp (Gibbs.bounded β h small)
  rw [Gibbs.sub] at h₁ h₂ t w
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {d m L : ℕ}

def tile (m L : ℕ) : Box d m × Box d L ≃ Box d (m*L) :=
  {
    toFun x u := finProdFinEquiv (x.1 u, x.2 u)
    invFun z := (fun u => (finProdFinEquiv.symm (z u)).1, fun u => (finProdFinEquiv.symm (z u)).2)
    left_inv x := by apply Prod.ext <;> funext u <;> simp
    right_inv z := by funext u; exact finProdFinEquiv.apply_symm_apply (z u)
  }

def splitBox (m L : ℕ) : Spins (Box d (m*L)) ≃ (Box d m → Spins (Box d L)) :=
  ((tile m L).symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry ..)

lemma split_apply (s : Spins (Box d (m*L))) (t : Box d m) (i : Box d L) :
    splitBox m L s t i = s (tile m L (t,i)) := rfl

lemma tile_diff (t : Box d m) (i j : Box d L) :
    loc (tile m L (t,i)) - loc (tile m L (t,j)) = loc i - loc j := by
  funext u
  simp [loc, tile, finProdFinEquiv_apply_val]

lemma sum_tile (f : Box d (m*L) → ℝ) :
    ∑ i, f i = ∑ t : Box d m, ∑ i : Box d L, f (tile m L (t,i)) := by
  rw [← Equiv.sum_comp (tile m L) f, Fintype.sum_prod_type]

private lemma decoupled (m L : ℕ) (h : Spins (Box d L) → ℝ) (β : ℝ) :
    Gibbs.free β (fun s => ∑ t, h (splitBox m L s t)) =
    (Fintype.card (Box d m) : ℝ) * Gibbs.free β h := by
  have id : Gibbs.Z β (fun s => ∑ t, h (splitBox m L s t)) =
      (Gibbs.Z β h) ^ Fintype.card (Box d m) := by
    let p (f : Box d m → Spins (Box d L)) := ∏ t, Real.exp (β*h (f t))
    calc
      _ = ∑ s, p (splitBox m L s) := by simp only [p, Gibbs.Z, mul_sum, Real.exp_sum]
      _ = ∑ f, p f := Equiv.sum_comp _ p
      _ = ∏ _ : Box d m, Gibbs.Z β h :=
        (Fintype.prod_sum (fun (_ : Box d m) (s : Spins (Box d L)) => Real.exp (β*h s))).symm
      _ = _ := by rw [prod_const, card_univ]
  rw [Gibbs.free, id, Real.log_pow, Gibbs.free, mul_div_assoc]

def row (J : Site d → ℝ) (s : Spins (Box d L)) (i : Box d L) :=
  ∑ j, matrix J L i j * pair s i j

lemma partial_row (J : Site d → ℝ) (s : Spins (Box d (m*L))) (t : Box d m) (i : Box d L) :
    row J (splitBox m L s t) i =
      ∑ j : Box d L, matrix J (m*L) (tile m L (t,i)) (tile m L (t,j)) *
        pair s (tile m L (t,i)) (tile m L (t,j)) := by
  simp only [row, matrix, tile_diff, pair, sign, split_apply]
  rfl

private lemma row_error (J : Site d → ℝ) (js : Summable (fun z => |J z|))
    (s : Spins (Box d (m*L))) (t : Box d m) (i : Box d L) :
    |row J s (tile m L (t,i)) - row J (splitBox m L s t) i| ≤
      (∑' z, |J z|) - ∑ j, matrix (fun z => |J z|) L i j := by
  let a := tile m L (t,i)
  let f (v : Box d m) := ∑ j, matrix J (m*L) a (tile m L (v,j)) * pair s a (tile m L (v,j))
  let g (v : Box d m) := ∑ j, |matrix J (m*L) a (tile m L (v,j))|
  have r : row J s a = ∑ v, f v := sum_tile _
  have c : row J (splitBox m L s t) i = f t := partial_row _ _ _ _
  have d : ∑ j, matrix (fun z => |J z|) L i j = g t := by
    simp only [g, a, matrix, tile_diff]
  have gbound : ∑ v, g v ≤ ∑' z, |J z| := by
    have h := row_le (fun z => abs_nonneg _) js a
    rw [sum_tile] at h
    exact h
  have fg (v) : |f v| ≤ g v := by
    have p (j) : |pair s a j| = 1 := by unfold pair sign; split_ifs <;> norm_num
    refine (abs_sum_le_sum_abs ..).trans ?_
    simp only [abs_mul, p, mul_one, g, le_refl]
  change |row J s a - _| ≤ _
  rw [r, c, d, ← sum_erase_eq_sub (mem_univ t)]
  refine le_trans (abs_sum_le_sum_abs ..) ?_
  refine (sum_le_sum (fun v _ => fg v)).trans ?_
  rw [sum_erase_eq_sub (mem_univ t)]
  linarith only [gbound]

private lemma split_score (J : Site d → ℝ) (js : Summable (fun z => |J z|))
    (a : ℝ) (s : Spins (Box d (m*L))) :
    |score (matrix J (m*L)) a s -
        ∑ t, score (matrix J L) a (splitBox m L s t)| ≤
      (Fintype.card (Box d m) : ℝ) *
        Replica.shortfall (matrix (fun z => |J z|) L) (∑' z, |J z|) := by
  let r (t : Box d m) (i : Box d L) := row J s (tile m L (t,i)) - row J (splitBox m L s t) i
  have mid : mag s = ∑ t, mag (splitBox m L s t) := by
    rw [mag, sum_tile]
    rfl
  have id : score (matrix J (m*L)) a s - ∑ t, score (matrix J L) a (splitBox m L s t) =
      -(1/2) * ∑ t, ∑ i, r t i := by
    simp only [score, mid, sum_sub_distrib, ← mul_sum]
    change a * _ - 1/2 * (∑ i, row J s i) - _ = _
    rw [sum_tile (row J s)]
    simp only [r, row, sum_sub_distrib]
    ring
  rw [id, abs_mul]
  have h : |∑ t, ∑ i, r t i| ≤ ∑ _t : Box d m,
      Replica.shortfall (matrix (fun z => |J z|) L) (∑' z, |J z|) := by
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun t _ => ?_)
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
    exact row_error J js s t i
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  rw [abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith [abs_nonneg (∑ t, ∑ i, r t i)]

def boxPressure (J : Site d → ℝ) (β a : ℝ) (L : ℕ) := pressure (matrix J L) β a

lemma tiling (J : Site d → ℝ) (js : Summable (fun z => |J z|)) {β : ℝ}
    (temp : 0 < β) (a : ℝ) (hm : 0 < m) (hL : 0 < L) :
    |boxPressure J β a (m*L) - boxPressure J β a L| ≤ boundary (fun z => |J z|) L := by
  have h := free_lipschitz _ _ temp (split_score (m := m) (L := L) J js a)
  rw [decoupled] at h
  unfold boxPressure pressure boundary
  have eq : (Fintype.card (Box d (m*L)) : ℝ) = Fintype.card (Box d m) * (Fintype.card (Box d L) : ℝ) := by
    rw [count, count, count, Nat.cast_mul, mul_pow]
  have p : 0 < (Fintype.card (Box d m) : ℝ) := by rw [count]; positivity
  have q : 0 < (Fintype.card (Box d L) : ℝ) := by rw [count]; positivity
  rw [eq, abs_le]
  rcases abs_le.mp h with ⟨lo, hi⟩
  constructor <;> field_simp <;> linarith only [lo,hi]

/-- Compare side lengths m and n by tiling a cube of side mn twice. -/
theorem pressure_limit (J : Site d → ℝ) (js : Summable (fun z => |J z|)) {β : ℝ}
    (temp : 0 < β) (a : ℝ) :
    ∃ P, Tendsto (boxPressure J β a) atTop (𝓝 P) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε p
  have h := (boundary_limit (fun _ => abs_nonneg _) js).eventually
    (gt_mem_nhds (by linarith : (0:ℝ) < ε/2))
  obtain ⟨N, cut⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  refine ⟨N, fun m hm n hn => ?_⟩
  obtain ⟨sm, pm⟩ := cut m hm
  obtain ⟨sn, pn⟩ := cut n hn
  have h₁ := (tiling J js temp a pn pm).trans_lt sm
  rw [Nat.mul_comm, ← Real.dist_eq, dist_comm] at h₁
  have h₂ := (tiling J js temp a pm pn).trans_lt sn
  rw [← Real.dist_eq] at h₂
  exact (dist_triangle _ (boxPressure J β a (m*n)) _).trans_lt (by linarith)

end Thermal.Grid
#print axioms Thermal.Grid.pressure_limit
