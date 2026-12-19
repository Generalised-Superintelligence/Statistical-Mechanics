module

public import Lattice.BadDisk

/-!
# The second horizontal coefficient of the disk

Swapping the two coordinates preserves the disk and its volume. The two
second-harmonic cosines have a strictly positive sum on the disk,
by the quadratic lower bound for cosine.
-/

@[expose] public section
noncomputable section
open scoped Classical Pointwise RealInnerProductSpace
open Set Metric MeasureTheory InnerProductSpace UnitAddTorus
open Lattice.Crystal Lattice.Symbol Lattice.ColdFrame
namespace Lattice.BadDisk

def horizontalSecond : Fin 2 → ℤ := ![2,0]

def coordinateSwap : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0:Fin 2) 1)

theorem coordinateSwap_zero (k : Space) : coordinateSwap k 0 = k 1 := by
  simp [coordinateSwap,Equiv.piCongrLeft']

theorem coordinateSwap_region : coordinateSwap ⁻¹' Atoms.region disk = Atoms.region disk := by
  ext k
  simp [region_ball,mem_ball,dist_zero_right]

theorem coordinateSwap_integral (g : Space → ℝ) :
    (∫ k in Atoms.region disk, g (coordinateSwap k)) = ∫ k in Atoms.region disk, g k := by
  have hp := coordinateSwap.measurePreserving.restrict_preimage
    (opened.measurableSet.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).measurable)
  change MeasurePreserving coordinateSwap (volume.restrict (coordinateSwap ⁻¹' Atoms.region disk))
    (volume.restrict (Atoms.region disk)) at hp
  rw [show (⇑coordinateSwap) ⁻¹' Atoms.region disk = Atoms.region disk from coordinateSwap_region] at hp
  exact hp.integral_comp coordinateSwap.toHomeomorph.measurableEmbedding g

theorem second_inner (k : Space) :
    ⟪(WithLp.toLp 2 (latticeCast horizontalSecond) : Space),k⟫_ℝ = 2*k 0 := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp [horizontalSecond,latticeCast,mul_comm]

theorem second_phase (k : Space) :
    (phaseAt (latticeCast horizontalSecond) k).re = Real.cos (4*Real.pi*k 0) := by
  rw [phaseAt,Continuum.FourierRows.phase,real_inner_smul_left,second_inner,Complex.exp_re]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,
    Complex.I_im,sub_self,Real.exp_zero,Complex.mul_im,mul_one,add_zero,one_mul,Real.cos_neg]
  congr 1
  ring

def harmonic (i : Fin 2) (k : Space) := Real.cos (4*Real.pi*k i)

theorem harmonic_integrable (i : Fin 2) : IntegrableOn (harmonic i) (Atoms.region disk) := by
  refine IntegrableOn.of_bound ?_ ?_ 1 (ae_of_all _ fun k => ?_)
  · rw [region_ball]
    exact measure_ball_lt_top
  · have h : Continuous (harmonic i) := by unfold harmonic; fun_prop
    exact h.aestronglyMeasurable
  · rw [harmonic,Real.norm_eq_abs]
    exact abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩

theorem harmonic_sum_positive {k : Space} (hk : k ∈ Atoms.region disk) :
    0 < harmonic 0 k+harmonic 1 k := by
  rw [region_ball,mem_ball,dist_zero_right] at hk
  have n : ‖k‖^2 = (k 0)^2+(k 1)^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  have h : 0 ≤ ‖k‖ := norm_nonneg _
  have e := pow_lt_pow_left₀ hk h (by decide : 2 ≠ 0)
  rw [n,radius,inv_pow] at e
  have c := (mul_lt_mul_of_pos_right e (show 0 < (2*Real.pi)^2 by positivity))
  rw [inv_mul_cancel₀ (by positivity : (2*Real.pi)^2 ≠ 0)] at c
  unfold harmonic
  nlinarith only [c,Real.one_sub_sq_div_two_le_cos (x := 4*Real.pi*k 0),
    Real.one_sub_sq_div_two_le_cos (x := 4*Real.pi*k 1)]

theorem harmonic_integral_swap : (∫ k in Atoms.region disk, harmonic 0 k) =
    ∫ k in Atoms.region disk, harmonic 1 k := by
  have h := coordinateSwap_integral (harmonic 0)
  simp only [harmonic,coordinateSwap_zero] at h
  exact h.symm

theorem second_integral_positive : 0 < ∫ k in Atoms.region disk, harmonic 0 k := by
  let f := fun k : Space => harmonic 0 k+harmonic 1 k
  have hf : IntegrableOn f (Atoms.region disk) := (harmonic_integrable 0).add (harmonic_integrable 1)
  have hn : 0 ≤ᵐ[volume.restrict (Atoms.region disk)] f := by
    filter_upwards [ae_restrict_mem (opened.measurableSet.preimage
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).measurable)] with k hk
    exact (harmonic_sum_positive hk).le
  have hs : Atoms.region disk ⊆ Function.support f := fun k hk => (harmonic_sum_positive hk).ne'
  have hm : 0 < (volume.restrict (Atoms.region disk)) (Function.support f) := by
    apply lt_of_lt_of_le _ (measure_mono hs)
    rw [region_ball,Measure.restrict_apply measurableSet_ball,inter_self]
    exact Metric.measure_ball_pos volume (0:Space) radius_pos
  have h := (integral_pos_iff_support_of_nonneg_ae hn hf).mpr hm
  change 0 < ∫ k in Atoms.region disk, (harmonic 0 k+harmonic 1 k) at h
  rw [integral_add (harmonic_integrable 0) (harmonic_integrable 1),← harmonic_integral_swap] at h
  linarith

theorem horizontalSecond_re_positive : 0 < (coeff (filled (Wrapped.block origin disk)) horizontalSecond).re := by
  have hs : disk ⊆ Wrapped.cell origin := Momentum.inside interior (by norm_num)
  rw [ColdFrame.coeff_wave opened.measurableSet bounded hs]
  let W := window opened.measurableSet bounded
  let f := phaseAt (latticeCast horizontalSecond)
  have hf : Integrable f (volume.restrict W.region) := by
    refine IntegrableOn.of_bound (Continuum.Band.finite W) ?_ 1 ?_
    · have hc : Continuous f := by unfold f ColdFrame.phaseAt Continuum.FourierRows.phase; fun_prop
      exact hc.aestronglyMeasurable
    · exact ae_of_all _ fun k => (phaseAt_norm _ _).le
  change 0 < RCLike.re (∫ k in W.region, f k)
  rw [← integral_re hf]
  have e : (∫ k in W.region, RCLike.re (f k)) = ∫ k in Atoms.region disk, harmonic 0 k := by
    apply integral_congr_ae
    exact ae_of_all _ fun k => second_phase k
  rw [e]
  exact second_integral_positive

theorem horizontalSecond_nonzero : coeff (filled (Wrapped.block origin disk)) horizontalSecond ≠ 0 := by
  intro h
  have k := horizontalSecond_re_positive
  rw [h,Complex.zero_re] at k
  exact (lt_irrefl _) k

end Lattice.BadDisk
