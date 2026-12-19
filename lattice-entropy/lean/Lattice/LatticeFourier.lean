module

public import Lattice.Gram
public import Continuum.Multipliers
public import Continuum.HilbertRows

/-!
# The infinite lattice operator of a torus occupation

The negative-index Fourier basis fixes the coefficient convention:
the entry from j to i is the occupation's Fourier coefficient at j-i.
The construction is on the full Hilbert spaces.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace ContinuousLinearMap UnitAddTorus Function
open scoped Classical ComplexConjugate InnerProductSpace lp
open Lattice.Symbol
open Continuum.Multipliers (Acts)
namespace Lattice.LatticeFourier

abbrev Space (d : Type*) := ℓ²(d → ℤ, ℂ)

def point {d : Type*} (i : d → ℤ) : Space d :=
  lp.single 2 i (1:ℂ)

variable (d : Type*) [Fintype d]

abbrev Torus := Lp ℂ 2 (volume : Measure (UnitAddTorus d))

theorem negative_basis :
    Orthonormal ℂ (fun i : d → ℤ => mFourierLp 2 (-i)) :=
  (orthonormal_mFourier (d := d)).comp (fun i => -i) neg_injective

theorem range_neg :
    Set.range (fun i : d → ℤ => mFourierLp 2 (-i)) =
      Set.range (mFourierLp (d := d) 2) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨-i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨-i,by change mFourierLp 2 (-(-i)) = mFourierLp 2 i; rw [neg_neg]⟩

def basis : HilbertBasis (d → ℤ) ℂ (Torus d) :=
  HilbertBasis.mk (negative_basis d) (by
    rw [range_neg d,span_mFourierLp_closure_eq_top (by norm_num : (2:ENNReal) ≠ ⊤)])

theorem basis_apply (i : d → ℤ) : basis d i = mFourierLp 2 (-i) := by
  rw [basis,HilbertBasis.coe_mk]

def toTorus : Space d ≃ₗᵢ[ℂ] Torus d := (basis d).repr.symm

theorem point_transform (i : d → ℤ) :
    toTorus d (point i) = mFourierLp 2 (-i) := by
  let _ : DecidableEq (d → ℤ) := fun a b => Classical.propDecidable (a = b)
  rw [toTorus,point,HilbertBasis.repr_symm_single,basis_apply]

variable {d} {a : UnitAddTorus d → ℝ}

omit [Fintype d] in
theorem symbol_norm (ha : Occupation a) (t : UnitAddTorus d) : ‖(a t:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha.bounds t).1]
  exact (ha.bounds t).2

def multiplier (ha : Occupation a) : Torus d →L[ℂ] Torus d :=
  (Continuum.Multipliers.exists_map volume ha.meas.complex_ofReal (symbol_norm ha)).choose

theorem multiplier_acts (ha : Occupation a) :
    Acts (multiplier ha) (fun t => (a t:ℂ)) :=
  (Continuum.Multipliers.exists_map volume ha.meas.complex_ofReal (symbol_norm ha)).choose_spec

theorem multiplier_norm (ha : Occupation a) : ‖multiplier ha‖ ≤ 1 :=
  Continuum.Multipliers.bound (multiplier_acts ha) zero_le_one
    (ae_of_all _ (symbol_norm ha))

theorem multiplier_selfAdjoint (ha : Occupation a) : adjoint (multiplier ha) = multiplier ha := by
  apply Continuum.Multipliers.duality (multiplier_acts ha)
  exact Continuum.Multipliers.congr (multiplier_acts ha) (ae_of_all _ (fun t => (Complex.conj_ofReal (a t)).symm))

/-- Infinite lattice occupation operator obtained by unitary conjugation. -/
def op (ha : Occupation a) : Space d →L[ℂ] Space d :=
  (toTorus d).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    multiplier ha ∘L (toTorus d).toContinuousLinearEquiv.toContinuousLinearMap

theorem intertwine (ha : Occupation a) (f : Space d) :
    toTorus d (op ha f) = multiplier ha (toTorus d f) := by
  change toTorus d ((toTorus d).symm (multiplier ha (toTorus d f))) = _
  exact (toTorus d).apply_symm_apply _

theorem contract (ha : Occupation a) (f : Space d) : ‖op ha f‖ ≤ ‖f‖ := by
  rw [← (toTorus d).norm_map (op ha f),intertwine]
  refine ((multiplier ha).le_of_opNorm_le (multiplier_norm ha) _).trans_eq ?_
  rw [one_mul,(toTorus d).norm_map]

theorem op_norm (ha : Occupation a) : ‖op ha‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun f => by rw [one_mul]; exact contract ha f

theorem inner_transfer (ha : Occupation a) (f g : Space d) :
    ⟪f,op ha g⟫_ℂ = ⟪toTorus d f,multiplier ha (toTorus d g)⟫_ℂ := by
  rw [← (toTorus d).inner_map_map f (op ha g),intertwine]

theorem selfAdjoint (ha : Occupation a) : adjoint (op ha) = op ha := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [adjoint_inner_right,← (toTorus d).inner_map_map (op ha g) f,intertwine,inner_transfer,
    ← adjoint_inner_right,multiplier_selfAdjoint]

theorem entry (ha : Occupation a) (i j : d → ℤ) :
    ⟪point i,op ha (point j)⟫_ℂ = coeff a (j-i) := by
  rw [inner_transfer,point_transform,point_transform,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_mFourierLp 2 (-i),multiplier_acts ha (mFourierLp 2 (-j)),
    coeFn_mFourierLp 2 (-j)] with t hi hm hj
  rw [hi,hm,hj,RCLike.inner_apply,smul_eq_mul,← mFourier_neg,neg_neg,neg_sub,sub_eq_add_neg,
    mFourier_add]
  ring

theorem quadratic (ha : Occupation a) (f : Space d) :
    ⟪f,op ha f⟫_ℂ = (↑(∫ t, a t * ‖toTorus d f t‖ ^ 2) : ℂ) := by
  rw [inner_transfer,L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [multiplier_acts ha (toTorus d f)] with t h
  rw [h,RCLike.inner_apply,Complex.ofReal_mul,mul_assoc,RCLike.mul_conj,Complex.ofReal_pow]
  rfl

theorem effect (ha : Occupation a) (f : Space d) :
    (⟪f,op ha f⟫_ℂ).re ∈ Set.Icc 0 (‖f‖^2) := by
  constructor
  · rw [quadratic,Complex.ofReal_re]
    exact integral_nonneg fun t => mul_nonneg (ha.bounds t).1 (sq_nonneg _)
  · calc
      _ ≤ ‖⟪f,op ha f⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖f‖ * ‖op ha f‖ := norm_inner_le_norm f _
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left (contract ha f) (norm_nonneg _)

theorem multiplier_projection {E : Set (UnitAddTorus d)} (m : MeasurableSet E) :
    multiplier (sea m) ∘L multiplier (sea m) = multiplier (sea m) := by
  apply Continuum.Multipliers.unique
    (Continuum.Multipliers.product (multiplier_acts (sea m)) (multiplier_acts (sea m)))
  exact Continuum.Multipliers.congr (multiplier_acts (sea m)) (ae_of_all _ fun t => by
    by_cases h : t ∈ E <;> simp [filled,h])

theorem projection {E : Set (UnitAddTorus d)} (m : MeasurableSet E) :
    op (sea m) ∘L op (sea m) = op (sea m) := by
  apply ContinuousLinearMap.ext
  intro f
  apply (toTorus d).injective
  change toTorus d (op (sea m) (op (sea m) f)) = _
  rw [intertwine,intertwine]
  exact DFunLike.congr_fun (multiplier_projection m) (toTorus d f)

theorem energy_difference {b : UnitAddTorus d → ℝ} (ha : Occupation a) (hb : Occupation b)
    (f : Space d) :
    ‖op ha f - op hb f‖ ^ 2 = ∫ t, (a t-b t)^2 * ‖toTorus d f t‖^2 := by
  rw [← (toTorus d).norm_map (op ha f - op hb f),map_sub,intertwine,intertwine,
    ← Continuum.HilbertRows.square]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (multiplier ha (toTorus d f)) (multiplier hb (toTorus d f)),
    multiplier_acts ha (toTorus d f),multiplier_acts hb (toTorus d f)] with t hd h₁ h₂
  rw [hd,Pi.sub_apply,h₁,h₂,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs]

/-- Strong operator convergence for bounded occupations converging almost everywhere. -/
theorem strong {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {a : α → UnitAddTorus d → ℝ} {b : UnitAddTorus d → ℝ}
    (ha : ∀ n, Occupation (a n)) (hb : Occupation b)
    (h : ∀ᵐ t, Tendsto (fun n => a n t) l (𝓝 (b t))) (f : Space d) :
    Tendsto (fun n => op (ha n) f) l (𝓝 (op hb f)) := by
  let v := toTorus d f
  let g (n : α) (t : UnitAddTorus d) := (a n t-b t)^2 * ‖v t‖^2
  have iv : Integrable (fun t => ‖v t‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hd := tendsto_integral_filter_of_dominated_convergence (l := l) (F := g) (f := fun _ => (0:ℝ))
    (fun t => ‖v t‖^2)
    (Eventually.of_forall fun n =>
      (((ha n).meas.sub hb.meas).pow_const 2).aestronglyMeasurable.mul iv.aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ fun t => by
      have h₁ : |a n t-b t| ≤ 1 := abs_le.mpr ⟨by linarith [(ha n).bounds t |>.1,hb.bounds t |>.2],
        by linarith [(ha n).bounds t |>.2,hb.bounds t |>.1]⟩
      have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
      rw [sq_abs,one_pow] at h₂
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g n t from mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) h₂)
    iv (h.mono fun t ht => by
      have p := ((ht.sub (tendsto_const_nhds (x := b t))).pow 2).mul_const (‖v t‖^2)
      simpa only [g,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul] using p)
  rw [integral_zero] at hd
  rw [Metric.tendsto_nhds]
  intro ε hp
  filter_upwards [hd.eventually (gt_mem_nhds (pow_pos hp 2))] with n hn
  rw [dist_eq_norm]
  have ee := energy_difference (ha n) hb f
  change ‖op (ha n) f - op hb f‖ ^ 2 = ∫ t, g n t at ee
  rw [← ee] at hn
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hp.le (by decide : 2 ≠ 0)).mp hn

end Lattice.LatticeFourier
