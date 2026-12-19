module

public import Lattice.ColdFrameWave
public import Lattice.Momentum
public import Continuum.RoundWindow
public import Continuum.ImageDomain

/-!
# A disk strictly inside one period cell

The radius in cycles is 1/(2π), so that the corresponding angular radius
is one. In particular the horizontal Fourier phase has absolute angle
less than one throughout the disk.
-/

@[expose] public section
noncomputable section
open scoped Classical Pointwise RealInnerProductSpace
open Set Metric MeasureTheory UnitAddTorus InnerProductSpace
open Lattice.Crystal Lattice.Symbol Lattice.ColdFrame
namespace Lattice.BadDisk

abbrev Space := EuclideanSpace ℝ (Fin 2)

def radius : ℝ := (2*Real.pi)⁻¹
def disk : Set (Fin 2 → ℝ) := {x | ‖(WithLp.toLp 2 x : Space)‖ < radius}
def origin : Fin 2 → ℝ := fun _ => -1/2

def horizontal : Fin 2 → ℤ := ![1,0]

theorem radius_pos : 0 < radius := by unfold radius; positivity

theorem radius_le : radius ≤ 1/4 := by
  rw [radius,inv_eq_one_div,div_le_iff₀ (by positivity : 0 < 2*Real.pi)]
  linarith [Real.two_le_pi]

theorem region_ball : Atoms.region disk = ball (0:Space) radius := by
  ext x
  simp [Atoms.region,disk,mem_ball,dist_zero_right]

theorem opened : IsOpen disk := by
  have e : disk=(fun x : Fin 2 → ℝ => (WithLp.toLp 2 x : Space)) ⁻¹' ball 0 radius := by
    ext x
    simp [disk,mem_ball,dist_zero_right]
  rw [e]
  exact isOpen_ball.preimage (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))

theorem coordinate_bound {x : Fin 2 → ℝ} (hx : x ∈ disk) (i : Fin 2) : |x i| < radius := by
  have e : ‖(WithLp.toLp 2 x : Space).ofLp i‖ ≤ ‖(WithLp.toLp 2 x : Space)‖ :=
    PiLp.norm_apply_le _ i
  rw [WithLp.ofLp_toLp,Real.norm_eq_abs] at e
  exact e.trans_lt hx

theorem bounded : Bornology.IsBounded disk := by
  refine isBounded_iff_forall_norm_le.mpr ⟨radius,fun x hx => ?_⟩
  refine (pi_norm_le_iff_of_nonneg radius_pos.le).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact (coordinate_bound hx i).le

theorem nonempty : disk.Nonempty := by
  refine ⟨0,?_⟩
  change ‖(WithLp.toLp 2 (0 : Fin 2 → ℝ) : Space)‖ < radius
  simp [radius_pos]

theorem interior : Momentum.Interior origin disk (1/4) := by
  intro x hx i
  have k := abs_lt.mp ((coordinate_bound hx i).trans_le radius_le)
  change -(1:ℝ)/2+1/4 < x i ∧ x i < -(1:ℝ)/2+1-1/4
  exact ⟨by linarith [k.1],by linarith [k.2]⟩

theorem interior_exists : ∃ r : ℝ, 0 < r ∧ Momentum.Interior origin disk r :=
  ⟨1/4,by norm_num,interior⟩

theorem smooth : Continuum.GraphWindow.Smooth (Atoms.region disk) := by
  let L := LinearEquiv.smulOfNeZero ℝ Space radius radius_pos.ne'
  have h := Continuum.ImageDomain.smooth (D := Continuum.RoundWindow.reference Space) L
    (Continuum.RoundWindow.smooth (E := Space))
  have e : (Continuum.LinearChange.image L (Continuum.RoundWindow.reference Space)).region = Atoms.region disk := by
    change radius • ball (0:Space) 1 = Atoms.region disk
    rw [region_ball,smul_ball radius_pos.ne',smul_zero,Real.norm_of_nonneg radius_pos.le,mul_one]
  rw [e] at h
  exact h

theorem horizontal_inner (k : Space) :
    ⟪(WithLp.toLp 2 (latticeCast horizontal) : Space),k⟫_ℝ = k 0 := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp [horizontal,latticeCast]

theorem horizontal_phase (k : Space) :
    (phaseAt (latticeCast horizontal) k).re = Real.cos (2*Real.pi*k 0) := by
  rw [phaseAt,Continuum.FourierRows.phase,real_inner_smul_left,horizontal_inner,Complex.exp_re]
  simp [Complex.mul_re,Complex.mul_im,Real.cos_neg]

theorem horizontal_angle {k : Space} (hk : k ∈ Atoms.region disk) : |2*Real.pi*k 0| < 1 := by
  rw [region_ball,mem_ball,dist_zero_right] at hk
  have h : |k 0| < radius := (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k 0 :
    |k 0| ≤ ‖k‖).trans_lt hk
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact (mul_lt_mul_of_pos_left h (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity : 2*Real.pi ≠ 0))

theorem horizontal_lower {k : Space} (hk : k ∈ Atoms.region disk) :
    (1/2:ℝ) ≤ (phaseAt (latticeCast horizontal) k).re := by
  rw [horizontal_phase]
  have h := (horizontal_angle hk).le
  have e := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,one_pow] at e
  linarith [Real.one_sub_sq_div_two_le_cos (x := 2*Real.pi*k 0)]

theorem volume_positive : 0 < volume.real (Atoms.region disk) := by
  rw [region_ball]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0:Space) radius_pos).ne' measure_ball_lt_top.ne

theorem horizontal_re_positive : 0 < (coeff (filled (Wrapped.block origin disk)) horizontal).re := by
  have hs : disk ⊆ Wrapped.cell origin := Momentum.inside interior (by norm_num)
  rw [ColdFrame.coeff_wave opened.measurableSet bounded hs]
  let W := window opened.measurableSet bounded
  let f := phaseAt (latticeCast horizontal)
  have hf : Integrable f (volume.restrict W.region) := by
    refine IntegrableOn.of_bound (Continuum.Band.finite W) ?_ 1 ?_
    · have hc : Continuous f := by
        unfold f ColdFrame.phaseAt Continuum.FourierRows.phase
        fun_prop
      exact hc.aestronglyMeasurable
    · exact ae_of_all _ fun k => (phaseAt_norm _ _).le
  change 0 < RCLike.re (∫ k in W.region, f k)
  rw [← integral_re hf]
  have h : ∀ᵐ k ∂volume.restrict W.region, (1/2:ℝ) ≤ RCLike.re (f k) := by
    filter_upwards [ae_restrict_mem W.measurable] with k hk
    exact horizontal_lower hk
  have hc : IntegrableOn (fun _ : Space => (1/2:ℝ)) W.region :=
    integrableOn_const (Continuum.Band.finite W).ne
  have hr : IntegrableOn (fun k : Space => RCLike.re (f k)) W.region := hf.re
  have hle := integral_mono_ae (μ := volume.restrict W.region)
    (f := fun _ : Space => (1/2:ℝ)) (g := fun k : Space => RCLike.re (f k)) hc hr h
  rw [setIntegral_const,smul_eq_mul] at hle
  exact (mul_pos volume_positive (by norm_num : 0 < (1/2:ℝ))).trans_le hle

theorem horizontal_nonzero : coeff (filled (Wrapped.block origin disk)) horizontal ≠ 0 := by
  intro h
  have k := horizontal_re_positive
  rw [h,Complex.zero_re] at k
  exact (lt_irrefl _) k

end Lattice.BadDisk
