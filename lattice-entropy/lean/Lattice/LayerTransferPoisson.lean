module

public import Lattice.LayerTransferPositive
public import Lattice.PoissonTest

/-!
# Transfer from the Cauchy tests and a uniform additive estimate
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical BigOperators
namespace Lattice.LayerTransfer

def AtomPositive (L : Functional) : Prop :=
  ∀ y u : ℝ, 0 < y → 0 ≤ L (PoissonTest.atom y u)

theorem smooth_primitive {f : Test} (h : ContDiff ℝ 1 f) :
    Primitive f (deriv f) :=
  primitive_of_deriv (h.continuous_deriv (by norm_num))
    (fun x => (h.differentiable (by norm_num) x).hasDerivAt)

theorem atom_smooth {y : ℝ} (p : 0 < y) (u : ℝ) :
    ContDiff ℝ 1 (PoissonTest.atom y u) := by
  have c := (PoissonTest.continuous_kernel p).comp
    (continuous_id.prodMk (continuous_const (y := u)))
  have d := (PoissonTest.continuous_slope p).comp
    (continuous_id.prodMk (continuous_const (y := u)))
  apply smooth_of_deriv _ (PoissonTest.atom_derivative p u)
  exact ((show Continuous (fun x : ℝ => 1-2*x) by fun_prop).mul c).add
    (variance_smooth.continuous.mul d)

theorem combination_smooth {y : ℝ} (p : 0 < y) (N : ℕ) (u w : ℕ → ℝ) :
    ContDiff ℝ 1 (PoissonTest.combination y N u w) := by
  unfold PoissonTest.combination
  apply ContDiff.sum
  intro i _
  exact (contDiff_const.mul (atom_smooth p (u i)))

theorem combination_positive {L : Functional} (h : AtomPositive L) {y : ℝ} (p : 0 < y)
    (N : ℕ) (u w : ℕ → ℝ) (nn : ∀ i, 0 ≤ w i) :
    0 ≤ L (PoissonTest.combination y N u w) := by
  have eq : PoissonTest.combination y N u w =
      ∑ i ∈ Finset.range N, w i • PoissonTest.atom y (u i) := by
    funext x
    simp [PoissonTest.combination,Finset.sum_apply,smul_eq_mul]
  rw [eq,map_sum]
  exact Finset.sum_nonneg (fun i _ => by
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg (nn i) (h y (u i) p))

theorem constant_bound {g : Test} {ε : ℝ} (c : IntegrableOn g (Ioc 0 1))
    (h : ∀ x ∈ Icc (0:ℝ) 1, |g x| ≤ ε) :
    (∫ t in Ioc (0:ℝ) 1, |g t|) ≤ ε := by
  have i := setIntegral_mono_on c.abs
    (integrableOn_const (C := ε) (by simp : volume (Ioc (0:ℝ) 1) ≠ ⊤))
    measurableSet_Ioc (fun x hx => h x ⟨hx.1.le,hx.2⟩)
  simpa [setIntegral_const,Measure.real,Real.volume_Ioc] using i

theorem poisson_positive_compact (L : Functional) {C : ℝ} (c : 0 ≤ C)
    (db : DerivativeBound L C) (pos : AtomPositive L)
    {f : Test} (s : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (nonneg : ∀ x, 0 ≤ f x) :
    0 ≤ L (fun x => variance x * f x) := by
  let F := fun x => variance x * f x
  have hF : ContDiff ℝ 1 F := variance_smooth.mul s
  have zF : ZeroBoundary F := by simp [F,ZeroBoundary,variance]
  apply le_of_forall_pos_le_add
  intro ε e
  let δ := ε/(C+1)
  have d : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨y,N,u,w,yp,W,A⟩ := PoissonTest.finite_C1_approximation s hc nonneg d
  let G := PoissonTest.combination y N u w
  have hG : ContDiff ℝ 1 G := combination_smooth yp N u w
  have zG : ZeroBoundary G := by simp [G,ZeroBoundary,PoissonTest.combination,PoissonTest.atom]
  have ZZ : ZeroBoundary (F-G) := by simp [ZeroBoundary,zF.1,zF.2,zG.1,zG.2]
  have P := (smooth_primitive hF).sub (smooth_primitive hG)
  have b := db (F-G) _ ZZ P
  rw [map_sub] at b
  have err : (∫ t in Ioc (0:ℝ) 1, |(deriv F-deriv G) t|) ≤ δ :=
    constant_bound P.1 (fun x hx => by
      simpa only [Pi.sub_apply,abs_sub_comm,F,variance,G] using (A x hx).2)
  have E := b.trans (mul_le_mul_of_nonneg_left err c)
  have Q := combination_positive pos yp N u w W
  have K : C*δ ≤ ε := by
    dsimp [δ]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  have H := (abs_le.mp (E.trans K)).1
  change 0 ≤ L F + ε
  change 0 ≤ L G at Q
  linarith

/-- The coefficient of variance can grow as the requested derivative
error decreases, but is uniform in the functional and its bound. -/
theorem additive_estimate {f : Test} (h : AC f) (z : ZeroBoundary f)
    {ε : ℝ} (e : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (L : Functional) (C : ℝ), 0 ≤ C →
      DerivativeBound L C → Positive L → |L f| ≤ M*L variance+ε*C := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨F,G,M,m,_,_,_,pF,zF,bF,err⟩ := approximate hg z (half_pos e)
  refine ⟨2*M,by positivity,fun L C c db pos => ?_⟩
  let V := (2*M) • variance
  have VP := variance_primitive.smul (2*M)
  have zp : ZeroBoundary (V+F) := by simp [V,variance,ZeroBoundary,zF.1,zF.2]
  have zm : ZeroBoundary (V-F) := by simp [V,variance,ZeroBoundary,zF.1,zF.2]
  have np : Nonnegative (V+F) := by
    intro x hx
    have a := (abs_le.mp (primitive_bound m pF zF bF x hx)).1
    change 0 ≤ 2*M*variance x + F x
    linarith
  have nm : Nonnegative (V-F) := by
    intro x hx
    have a := (abs_le.mp (primitive_bound m pF zF bF x hx)).2
    change 0 ≤ 2*M*variance x - F x
    linarith
  have a := pos _ ⟨_,VP.add pF⟩ zp np
  have b := pos _ ⟨_,VP.sub pF⟩ zm nm
  change 0 ≤ L (V+F) at a
  change 0 ≤ L (V-F) at b
  rw [map_add] at a
  rw [map_sub] at b
  have lv : L V = 2*M*L variance := by
    change L ((2*M) • variance) = _
    rw [map_smul,smul_eq_mul]
  rw [lv] at a b
  have fbound : |L F| ≤ 2*M*L variance := abs_le.mpr ⟨by linarith,by linarith⟩
  have zz : ZeroBoundary (f-F) := by simp [ZeroBoundary,z.1,z.2,zF.1,zF.2]
  have est := db _ _ zz (hg.sub pF)
  rw [map_sub] at est
  have er : (∫ t in Ioc (0:ℝ) 1, |(g-G) t|) ≤ ε := by
    exact err.trans_eq (by ring)
  have es := est.trans (mul_le_mul_of_nonneg_left er c)
  calc
    |L f| = |L f-L F+L F| := by rw [sub_add_cancel]
    _ ≤ |L f-L F|+|L F| := abs_add_le _ _
    _ ≤ _ := by linarith

#print axioms poisson_positive_compact
#print axioms additive_estimate

end Lattice.LayerTransfer
