module

public import Thermal.Shells
public import Thermal.Tiling

/-!
# Continuous field response of the hypercubic Ising model

For every real exponent d < s ≤ d+1 the pressure has a continuous derivative
at every real field. The coupling on a bond of Euclidean length r is
r^(-s), with an additional -J on nearest neighbors. The diagonal is zero.
The finite score is minus the energy, with a half for the ordered pair sum.
-/

@[expose] public section
open Filter Topology Finset
noncomputable section
namespace Thermal.Grid

open Replica

variable (d : ℕ)

def physical (s J : ℝ) (z : Site d) :=
  (rad z)^(-s) - if rad z = 1 then J else 0

def comparison (q J r : ℝ) :=
  if r = 0 then 1 else (q + |J|) * tail q r

def budget (q J : ℝ) := ∑' z : Site d, comparison q J (rad z)

variable [NeZero d] {q R : ℝ} (J : ℝ)

lemma physical_sum (hq : (d:ℝ)-1 < q) : Summable (fun z => |physical d (q+1) J z|) := by
  apply radial_sum (f := fun r => |r^(-(q+1)) - if r = 1 then J else 0|)
    hq (show 0 ≤ 1 + |J| by positivity) (fun _ _ => abs_nonneg _)
  intro r hr
  by_cases h : r = 1
  · simp only [h, Real.one_rpow, ite_true, tail, div_one, mul_one]
    simpa using abs_sub (1:ℝ) J
  have rp : 0 < r := by linarith
  rw [ite_eq_right h, sub_zero, abs_of_pos (Real.rpow_pos_of_pos rp _),
    show -(q+1) = -q-1 by ring, Real.rpow_sub_one rp.ne']
  exact le_mul_of_one_le_left (by positivity) (by linarith [abs_nonneg J])

lemma comparison_pos (hq : (d:ℝ)-1 < q) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ comparison q J r := by
  have qp := exponent_pos hq
  unfold comparison tail
  split <;> have : 0 < q := by linarith
  all_goals positivity

lemma comparison_sum (hq : (d:ℝ)-1 < q) :
    Summable (fun z : Site d => comparison q J (rad z)) := by
  have qp := exponent_pos hq
  apply radial_sum hq (show 0 ≤ q + |J| by linarith [abs_nonneg J]) (comparison_pos d J hq)
  intro r hr
  rw [comparison, ite_eq_right (by linarith : r ≠ 0)]

private lemma shift_cost (hq : (d:ℝ)-1 < q) {r : ℝ} (hr : 1 ≤ r) :
    |coreWeight q r - r^(-q)| ≤ q * tail q r := by
  have hrp : 0 < r := by linarith
  have qq := exponent_pos hq
  let f (x : ℝ) := x^(-q)
  let f' (x : ℝ) := (1:ℝ) * (-q) * x^(-q-1)
  have deriv (x) (hx : x ∈ Set.Icc r (1+r)) :
      HasDerivWithinAt f (f' x) (Set.Icc r (1+r)) x :=
    ((hasDerivAt_id' x).rpow_const (p := -q) (Or.inl (hrp.trans_le hx.1).ne')).hasDerivWithinAt
  have bound (x) (hx : x ∈ Set.Icc r (1+r)) : ‖f' x‖ ≤ q * tail q r := by
    have xp := hrp.trans_le hx.1
    unfold f'
    rw [one_mul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos qq,
      abs_of_pos (Real.rpow_pos_of_pos xp _), tail, ← Real.rpow_sub_one hrp.ne']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hrp hx.1 (by linarith)) qq.le
  have le : r ≤ 1+r := by linarith
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le deriv bound
    (convex_Icc _ _) (Set.left_mem_Icc.mpr le) (Set.right_mem_Icc.mpr le)
  simpa only [f, coreWeight, Real.norm_eq_abs, add_sub_cancel_right, abs_one, mul_one] using h

lemma repair (hq : (d:ℝ)-1 < q) (r : 0 < R) (z : Site d) :
    |kernel q R z - R * (physical d (q+1) J z * (1 - R/(R+rad z)))| ≤
      comparison q J (rad z) := by
  by_cases zero : z = 0
  · subst z
    have e : xy (0 : Site d) = 0 := by ext; simp [xy]
    simp [kernel, comparison, physical, rad, e, coreWeight, r.ne']
  have h := rad_ge zero
  have pos : 0 < rad z := by linarith
  have dif : |coreWeight q (rad z) - rad z * physical d (q+1) J z| ≤
      (q+|J|) * tail q (rad z) := by
    have zsq : rad z * (rad z)^(-(q+1)) = (rad z)^(-q) := by
      rw [show -(q+1) = -q-1 by ring, Real.rpow_sub_one pos.ne']
      field_simp
    rw [physical, mul_sub, zsq, sub_sub_eq_add_sub, add_mul]
    have add : coreWeight q (rad z) + rad z * (if rad z = 1 then J else 0) -
        rad z ^ (-q) = coreWeight q (rad z) - rad z ^ (-q) +
          rad z * (if rad z = 1 then J else 0) := by ring
    rw [add]
    apply (abs_add_le ..).trans
    apply add_le_add (shift_cost d hq h)
    by_cases e : rad z = 1
    · simp [e, tail]
    rw [ite_eq_right e, mul_zero, abs_zero]
    unfold tail
    positivity
  have id : kernel q R z - R * (physical d (q+1) J z * (1 - R/(R+rad z))) =
      (R/(R+rad z)) * (coreWeight q (rad z) - rad z * physical d (q+1) J z) := by
    rw [kernel]
    have p : 0 < R+rad z := by positivity
    field_simp
    ring
  rw [id, abs_mul, abs_of_pos (show 0 < R/(R+rad z) by positivity),
    comparison, ite_eq_right pos.ne']
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (div_le_one_of_le₀ (by linarith) (by positivity))).trans dif

variable (L : ℕ)

def damping (R : ℝ) (i j : Box d L) := R / (R + rad (loc i - loc j))

omit [NeZero d] in
lemma signs (r : 0 < R) : Cuts.Admissible (damping d L R) := by
  unfold damping
  simp only [rad_sub]
  exact (Cuts.euclidean (fun i : Box d L => xy (loc i))).resolvent (fun _ _ => dist_nonneg) r

lemma positive (hq : (d:ℝ)-1 < q) (r : 0 < R) : Cuts.Positive (matrix (kernel (d := d) q R) L) := by
  have h := (Cuts.euclidean (fun i : Box d L => xy (loc i))).weighted (fun _ _ => dist_nonneg)
    (signs d L r) (exponent_pos hq)
  unfold matrix kernel coreWeight
  simpa only [damping, rad_sub] using h

omit [NeZero d] in
lemma symmetric (q R : ℝ) (i j : Box d L) :
    matrix (kernel (d := d) q R) L i j = matrix (kernel (d := d) q R) L j i := by
  simp only [matrix, kernel, rad_sub, dist_comm (xy (loc i))]

theorem finite (hq : (d:ℝ)-1 < q) (r : 0 < R) [NeZero L] {β : ℝ} (temp : 0 < β)
    (a b : ℝ) :
    let m := mean (matrix (physical d (q+1) J) L) β
    mass d q R * (m b - m a)^2 ≤
      4 * budget d q J + 2*R*(b-a)*(m b - m a) + 4 * boundary (kernel (d := d) q R) L := by
  apply finite_estimate (matrix (kernel (d := d) q R) L) (mass d q R) _ _ a b r temp (signs d L r)
    (symmetric d L q R) (positive d L hq r) (fun i => row_le (kernel_nonneg q r) (kernel_sum hq r) i)
  · rw [boundary, mul_div_cancel₀ _ (size (ι := Box d L)).ne']
    exact le_rfl
  · calc
      _ ≤ ∑ _i : Box d L, budget d q J := by
        refine sum_le_sum fun i _ => ?_
        refine le_trans ?_ (row_le (fun z => comparison_pos d J hq _ (rad_nn z))
          (comparison_sum d J hq) i)
        exact sum_le_sum fun j _ => repair d J hq r _
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

def pressureLimit (s J β a : ℝ) := limUnder atTop (boxPressure (physical d s J) β a)

theorem converges {s β : ℝ} (hs : (d:ℝ) < s) (temp : 0 < β) (a : ℝ) :
    Tendsto (boxPressure (physical d s J) β a) atTop (𝓝 (pressureLimit d s J β a)) := by
  have js : Summable (fun z => |physical d s J z|) := by
    simpa only [sub_add_cancel] using physical_sum d J (show (d:ℝ)-1 < s-1 by linarith)
  obtain ⟨p,hp⟩ := pressure_limit _ js temp a
  unfold pressureLimit
  rw [hp.limUnder_eq]
  exact hp

/-- A version allowing the inverse temperature to depend on side length.
This will also be used at zero temperature. -/
theorem response {s : ℝ} (hs : (d:ℝ) < s) (upper : s ≤ (d:ℝ)+1)
    {β : ℕ → ℝ} (temp : ∀ n, 0 < β n) {P : ℝ → ℝ}
    (limit : ∀ x, Tendsto (fun n => boxPressure (physical d s J) (β n) x (n+1)) atTop (𝓝 (P x))) :
    ContDiff ℝ 1 P ∧ Response.Bound (deriv P) (mass d (s-1)) (4 * budget d (s-1) J) := by
  have hq : (d:ℝ)-1 < s-1 := by linarith
  refine Response.regular
    (m := fun n => mean (matrix (physical d s J) (n+1)) (β n))
    (err := fun R n => 4 * boundary (kernel (d := d) (s-1) R) (n+1))
    limit (fun n => supports _ _ (temp n)) (fun n => mean_unit _ _)
    (unbounded hq (by linarith)) ?_ ?_
  · intro R r
    have h := boundary_limit (kernel_nonneg _ r) (kernel_sum hq r)
    simpa only [mul_zero, Function.comp_apply] using (h.comp (tendsto_add_atTop_nat 1)).const_mul 4
  intro n R r a b
  simpa only [sub_add_cancel] using finite d J (n+1) hq r (temp n) a b

/-- Existence of the thermodynamic limit and continuous differentiability
on the entire real field axis, with no hypotheses about the spin phases. -/
theorem no_jump (s J β : ℝ) (hs : (d:ℝ) < s) (upper : s ≤ (d:ℝ)+1) (temp : 0 < β) :
    (∀ a, Tendsto (boxPressure (physical d s J) β a) atTop (𝓝 (pressureLimit d s J β a))) ∧
    ContDiff ℝ 1 (pressureLimit d s J β) ∧
    Response.Bound (deriv (pressureLimit d s J β)) (mass d (s-1)) (4 * budget d (s-1) J) := by
  exact ⟨converges d J hs temp, response d J hs upper (β := fun _ => β) (fun _ => temp)
    (fun a => (converges d J hs temp a).comp (tendsto_add_atTop_nat 1))⟩

end Thermal.Grid
#print axioms Thermal.Grid.finite
#print axioms Thermal.Grid.no_jump
