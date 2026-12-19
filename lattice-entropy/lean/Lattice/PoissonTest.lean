module

public import Lattice.PoissonTestDerivative

/-!
# Positive finite approximations of the Cauchy tests
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical BigOperators
namespace Lattice.PoissonTest

private def mesh (R : ℝ) (N : ℕ) := 2*R/(N:ℝ)

private def node (R : ℝ) (N i : ℕ) := -R+(i:ℝ)*mesh R N

private theorem mesh_positive {R : ℝ} {N : ℕ} (p : 0 < R) (n : 0 < N) :
    0 < mesh R N := by unfold mesh; positivity

private theorem node_first (R : ℝ) (N : ℕ) : node R N 0 = -R := by simp [node]

private theorem node_last (R : ℝ) {N : ℕ} (n : 0 < N) :
    node R N N = R := by
  unfold node mesh
  field_simp
  ring

private theorem node_step (R : ℝ) (N i : ℕ) :
    node R N (i+1)-node R N i = mesh R N := by
  simp [node,Nat.cast_add]
  ring

private theorem node_increasing {R : ℝ} {N : ℕ} (p : 0 < R) (n : 0 < N) :
    Monotone (node R N) := by
  intro i j h
  unfold node
  have e : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast h
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right e (mesh_positive p n).le)

private theorem location_uniform {R η : ℝ} (F : ℝ × ℝ → ℝ) (c : Continuous F)
    (p : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (-R) R, ∀ v ∈ Icc (-R) R,
      |u-v| < δ → |F (x,u)-F (x,v)| ≤ η := by
  have h := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (s:= Icc (0:ℝ) 1 ×ˢ Icc (-R) R) c.continuousOn
  obtain ⟨δ,d,j⟩ := Metric.uniformContinuousOn_iff.mp h η p
  refine ⟨δ,d,fun x hx u hu v hv a => ?_⟩
  have z : dist (x,u) (x,v) < δ := by
    rw [Prod.dist_eq,dist_self,Real.dist_eq,max_eq_right (abs_nonneg _)]
    exact a
  have k := j (x,u) ⟨hx,hu⟩ (x,v) ⟨hx,hv⟩ z
  exact k.le

private theorem cell_error {R : ℝ} {N i : ℕ} {F : ℝ → ℝ} {η : ℝ}
    (h : Continuous F) (p : 0 < R) (n : 0 < N)
    (e : ∀ t ∈ Icc (node R N i) (node R N (i+1)), |F (node R N i)-F t| ≤ η) :
    |mesh R N * F (node R N i) - (∫ t in node R N i..node R N (i+1), F t)| ≤
      η*mesh R N := by
  let a := node R N i
  let b := node R N (i+1)
  have k : a ≤ b := node_increasing p n (Nat.le_succ i)
  have j : b-a = mesh R N := node_step R N i
  have eq : mesh R N * F a - (∫ t in a..b, F t) = ∫ t in a..b, (F a-F t) := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (h.intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul,j]
  rw [eq,← Real.norm_eq_abs,← j,← abs_of_nonneg (sub_nonneg.mpr k)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t l
  rw [uIoc_of_le k] at l
  rw [Real.norm_eq_abs]
  exact e t ⟨l.1.le,l.2⟩

private theorem grid_error {R : ℝ} {N : ℕ} {η δ : ℝ} (F : ℝ × ℝ → ℝ)
    (c : Continuous F) (p : 0 < R) (n : 0 < N) (d : mesh R N < δ)
    (e : ∀ x ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (-R) R, ∀ v ∈ Icc (-R) R,
      |u-v| < δ → |F (x,u)-F (x,v)| ≤ η)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |∑ i ∈ Finset.range N, mesh R N * F (x,node R N i) -
      (∫ t in -R..R, F (x,t))| ≤ η*(2*R) := by
  let f := fun t => F (x,t)
  have h : Continuous f := c.comp (continuous_const.prodMk continuous_id)
  have m := node_increasing p n
  have L := intervalIntegral.sum_integral_adjacent_intervals (a:=node R N) (n:=N)
    (f:=f) (μ:=volume) (fun i _ => h.intervalIntegrable _ _)
  rw [node_first,node_last R n] at L
  change |∑ i ∈ Finset.range N, mesh R N * f (node R N i) - (∫ t in -R..R, f t)| ≤ _
  rw [← L,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range N, η*mesh R N := by
      apply Finset.sum_le_sum
      intro i hi
      apply cell_error h p n
      intro t k
      have j : i < N := Finset.mem_range.mp hi
      have u : -R ≤ node R N i := by rw [← node_first R N]; exact m (Nat.zero_le _)
      have v : node R N (i+1) ≤ R := (m j).trans_eq (node_last R n)
      have l : |node R N i-t| ≤ mesh R N := by
        rw [abs_of_nonpos (sub_nonpos.mpr k.1),← neg_sub]
        linarith [node_step R N i,k.2]
      exact e x hx (node R N i) ⟨u,(k.1.trans k.2).trans v⟩ t
        ⟨u.trans k.1,k.2.trans v⟩ (l.trans_lt d)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      unfold mesh
      field_simp

/-- The same nonnegative coefficients and nodes approximate the two
kernels that determine a C¹ test. -/
theorem finite_kernel_approximation {f : ℝ → ℝ} (h : ContDiff ℝ 1 f)
    (c : HasCompactSupport f) (nonneg : ∀ x, 0 ≤ f x) {ε : ℝ} (p : 0 < ε) :
    ∃ (y : ℝ) (N : ℕ) (u w : ℕ → ℝ), 0 < y ∧ (∀ i, 0 ≤ w i) ∧
      ∀ x ∈ Icc (0:ℝ) 1,
        |∑ i ∈ Finset.range N, w i * kernel y (u i) x - f x| ≤ ε ∧
        |∑ i ∈ Finset.range N, w i * slope y (u i) x - deriv f x| ≤ ε := by
  obtain ⟨y,yp,H⟩ := approximate_both h c (half_pos p)
  obtain ⟨R,r,V⟩ := support_radius c
  let F := fun z : ℝ × ℝ => kernel y z.2 z.1 * f z.2
  let G := fun z : ℝ × ℝ => slope y z.2 z.1 * f z.2
  have fc : Continuous F := (continuous_kernel yp).mul (h.continuous.comp continuous_snd)
  have gc : Continuous G := (continuous_slope yp).mul (h.continuous.comp continuous_snd)
  let η := ε/2 * Real.pi/(2*R)
  have e : 0 < η := by unfold η; positivity
  obtain ⟨a,ap,A⟩ := location_uniform (R:=R) F fc e
  obtain ⟨b,bp,B⟩ := location_uniform (R:=R) G gc e
  let δ := min a b
  have uδ : 0 < δ := lt_min ap bp
  obtain ⟨N,n⟩ := exists_nat_gt (2*R/δ)
  have Np : 0 < N := by
    exact_mod_cast (lt_trans (show 0 < 2*R/δ by positivity) n)
  have d : mesh R N < δ := by
    unfold mesh
    rw [div_lt_iff₀ (by exact_mod_cast Np : (0:ℝ) < N)]
    exact (div_lt_iff₀ uδ).mp n |>.trans_eq (mul_comm _ _)
  let w := fun i => mesh R N * f (node R N i) / Real.pi
  refine ⟨y,N,node R N,w,yp,fun i => div_nonneg
    (mul_nonneg (mesh_positive r Np).le (nonneg _)) Real.pi_pos.le,?_⟩
  intro x hx
  have C : |∑ i ∈ Finset.range N, mesh R N * F (x,node R N i) -
      (∫ t in -R..R, F (x,t))| ≤ η*(2*R) :=
    grid_error F fc r Np (d.trans_le (min_le_left _ _)) A hx
  have D : |∑ i ∈ Finset.range N, mesh R N * G (x,node R N i) -
      (∫ t in -R..R, G (x,t))| ≤ η*(2*R) :=
    grid_error G gc r Np (d.trans_le (min_le_right _ _)) B hx
  have CF : (∫ t, F (x,t)) = ∫ t in -R..R, F (x,t) :=
    trim r fun t k => by simp [F,V t k]
  have CG : (∫ t, G (x,t)) = ∫ t in -R..R, G (x,t) :=
    trim r fun t k => by simp [G,V t k]
  have K : η*(2*R)/Real.pi = ε/2 := by
    unfold η
    field_simp
  have E : |∑ i ∈ Finset.range N, w i * kernel y (node R N i) x -
      (∫ t, F (x,t))/Real.pi| ≤ ε/2 := by
    rw [CF,show (∑ i ∈ Finset.range N, w i * kernel y (node R N i) x) =
      (∑ i ∈ Finset.range N, mesh R N * F (x,node R N i))/Real.pi by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        unfold w F
        ring,
      ← sub_div,abs_div,abs_of_pos Real.pi_pos,← K]
    exact div_le_div_of_nonneg_right C Real.pi_pos.le
  have J : |∑ i ∈ Finset.range N, w i * slope y (node R N i) x -
      (∫ t, G (x,t))/Real.pi| ≤ ε/2 := by
    rw [CG,show (∑ i ∈ Finset.range N, w i * slope y (node R N i) x) =
      (∑ i ∈ Finset.range N, mesh R N * G (x,node R N i))/Real.pi by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        unfold w G
        ring,
      ← sub_div,abs_div,abs_of_pos Real.pi_pos,← K]
    exact div_le_div_of_nonneg_right D Real.pi_pos.le
  constructor
  · have z := abs_sub_le (∑ i ∈ Finset.range N, w i * kernel y (node R N i) x)
      ((∫ t, F (x,t))/Real.pi) (f x)
    exact z.trans (by linarith [E,(H x).1])
  have z := abs_sub_le (∑ i ∈ Finset.range N, w i * slope y (node R N i) x)
    ((∫ t, G (x,t))/Real.pi) (deriv f x)
  exact z.trans (by linarith [J,(H x).2])

def atom (y u x : ℝ) := x*(1-x)*kernel y u x

def combination (y : ℝ) (N : ℕ) (u w : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ Finset.range N, w i * atom y (u i) x

theorem atom_derivative {y : ℝ} (p : 0 < y) (u x : ℝ) :
    HasDerivAt (atom y u) ((1-2*x)*kernel y u x+x*(1-x)*slope y u x) x := by
  have j := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)
  convert j.mul (kernel_derivative p u x) using 1
  · rfl
  change (1-2*x)*kernel y u x+x*(1-x)*slope y u x =
    (1*(1-x)+x*(-1))*kernel y u x+x*(1-x)*slope y u x
  ring

/-- A compactly supported C¹ nonnegative test, multiplied by the
two endpoint factors, is a C¹ uniform limit on [0,1] of positive finite
linear combinations of the Poisson atoms. -/
theorem finite_C1_approximation {f : ℝ → ℝ} (h : ContDiff ℝ 1 f)
    (c : HasCompactSupport f) (nonneg : ∀ x, 0 ≤ f x) {ε : ℝ} (p : 0 < ε) :
    ∃ (y : ℝ) (N : ℕ) (u w : ℕ → ℝ), 0 < y ∧ (∀ i, 0 ≤ w i) ∧
      ∀ x ∈ Icc (0:ℝ) 1,
        |combination y N u w x - x*(1-x)*f x| ≤ ε ∧
        |deriv (combination y N u w) x - deriv (fun t => t*(1-t)*f t) x| ≤ ε := by
  obtain ⟨y,N,u,w,yp,W,H⟩ := finite_kernel_approximation h c nonneg (half_pos p)
  refine ⟨y,N,u,w,yp,W,?_⟩
  intro x hx
  have U : 0 ≤ x*(1-x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have V : x*(1-x) ≤ 1 := by
    calc
      _ ≤ 1*(1-x) := mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.mpr hx.2)
      _ ≤ 1 := by linarith [hx.1]
  have Z : |1-2*x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1,hx.2]
  let A := ∑ i ∈ Finset.range N, w i * kernel y (u i) x
  let D := ∑ i ∈ Finset.range N, w i * slope y (u i) x
  have X : |A-f x| ≤ ε/2 := (H x hx).1
  have Y : |D-deriv f x| ≤ ε/2 := (H x hx).2
  have eq : combination y N u w x = x*(1-x)*A := by
    unfold combination atom A
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have dj : HasDerivAt (combination y N u w) ((1-2*x)*A+x*(1-x)*D) x := by
    have d := HasDerivAt.fun_sum (u:=Finset.range N)
      (fun i _ => (atom_derivative yp (u i) x).const_mul (w i))
    convert d using 1
    · rfl
    unfold A D
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have df : HasDerivAt (fun t => t*(1-t)*f t)
      ((1-2*x)*f x + x*(1-x)*deriv f x) x := by
    have j := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)
    convert j.mul ((h.differentiable (by norm_num) x).hasDerivAt) using 1
    change (1-2*x)*f x + x*(1-x)*deriv f x =
      (1*(1-x)+x*(-1))*f x + x*(1-x)*deriv f x
    ring
  constructor
  · rw [eq,← mul_sub,abs_mul,abs_of_nonneg U]
    exact (mul_le_mul_of_nonneg_left X U).trans
      ((mul_le_mul_of_nonneg_right V (half_pos p).le).trans (by linarith))
  rw [dj.deriv,df.deriv,← show (1-2*x)*(A-f x)+x*(1-x)*(D-deriv f x) =
    (1-2*x)*A+x*(1-x)*D-((1-2*x)*f x+x*(1-x)*deriv f x) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg U]
  have j := mul_le_mul Z X (abs_nonneg _) zero_le_one
  have k := mul_le_mul V Y (abs_nonneg _) zero_le_one
  linarith

end Lattice.PoissonTest
