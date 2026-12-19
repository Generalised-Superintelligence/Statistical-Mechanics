module

public import Lattice.ColdFrameAverage

/-!
# Exact continuum operator from the shift-averaged lattice cut

The sea remains in cycles. The spatial window is reflected and
multiplied by 2π to match the Fourier convention of the lattice.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate RealInnerProductSpace Pointwise Classical
open Lattice.Crystal Lattice.ConvexSample
open Continuum.CountKernel
namespace Lattice.ColdFrame

variable {d : Type*} [Fintype d]

variable {D : Set (d → ℝ)}

omit [Fintype d] in
theorem region_smul (L : ℝ) (D : Set (d → ℝ)) :
    Atoms.region (L • D) = L • Atoms.region D := by
  ext x
  constructor
  · rintro ⟨y,hy,eq⟩
    refine ⟨WithLp.toLp 2 y,hy,?_⟩
    change L • WithLp.toLp 2 y = x
    rw [← WithLp.toLp_smul,show L • y = x.ofLp from eq,WithLp.toLp_ofLp]
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.ofLp,hy,by rw [WithLp.ofLp_smul]⟩

theorem scaled_open (op : IsOpen D) (L : ℝ) (hp : 0 < L) :
    IsOpen ((-(2*Real.pi)) • Atoms.region (L • D)) :=
  (Atoms.opened (op.smul₀ hp.ne')).smul₀ (neg_ne_zero.mpr (by positivity : 2*Real.pi ≠ 0))

def spatial (op : IsOpen D) (bd : Bornology.IsBounded D) (L : ℝ) (hp : 0 < L) :
    Continuum.Band.Window (E d) :=
  ⟨(-(2*Real.pi)) • Atoms.region (L • D),
    (scaled_open op L hp).measurableSet,
    (Atoms.bounded (bd.smul₀ L)).smul₀ _⟩

theorem spatial_region (op : IsOpen D) (bd : Bornology.IsBounded D) (L : ℝ) (hp : 0 < L) :
    (spatial op bd L hp).region = (-(2*Real.pi)*L) • Atoms.region D := by
  change (-(2*Real.pi)) • Atoms.region (L • D) = _
  rw [region_smul,smul_smul]

variable (W : Continuum.Band.Window (E d))

def readout (f : Continuum.Band.Dom W) (p : E d) : ℂ :=
  ∫ k in W.region, Continuum.FourierRows.wave p k * f k

theorem row_scale (x : d → ℝ) (k : E d) :
    Continuum.FourierRows.wave ((-(2*Real.pi)) • WithLp.toLp 2 x) k =
      (↑(Real.sqrt (unitMass (E d))) : ℂ) * conj (phaseAt x k) := by
  unfold Continuum.FourierRows.wave phaseAt Continuum.FourierRows.phase
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    real_inner_smul_left,real_inner_smul_left]
  congr 1
  congr 1
  push_cast
  ring

theorem readout_scale (f : Continuum.Band.Dom W) (x : d → ℝ) :
    readout W f ((-(2*Real.pi)) • WithLp.toLp 2 x) =
      (↑(Real.sqrt (unitMass (E d))) : ℂ) * ⟪wave W x,f⟫_ℂ := by
  rw [readout,wave_pair,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun k => by dsimp; rw [row_scale,mul_assoc])

def weakReadout (f g : Continuum.Band.Dom W) (p : E d) : ℂ :=
  conj (readout W f p) * readout W g p

theorem weakReadout_scale (f g : Continuum.Band.Dom W) (x : d → ℝ) :
    weakReadout W f g ((-(2*Real.pi)) • WithLp.toLp 2 x) =
      (unitMass (E d):ℂ) * weak W f g x := by
  rw [weakReadout,readout_scale,readout_scale,map_mul,Complex.conj_ofReal,
    inner_conj_symm,weak,mul_mul_mul_comm,← sq,← Complex.ofReal_pow,
    Real.sq_sqrt (by unfold unitMass; positivity)]

theorem kernel_weak (X : Continuum.Band.Window (E d)) (f g : Continuum.Band.Dom W) :
    ⟪f,Continuum.Band.kernel W X g⟫_ℂ =
      ∫ p in X.region, weakReadout W f g p := by
  rw [Continuum.Band.kernel,Continuum.FourierTrace.correlation,comp_apply,
    adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Continuum.FourierTrace.integral_form
    (Continuum.Band.finite W) (Continuum.Band.finite X) f,
    Continuum.FourierTrace.integral_form (Continuum.Band.finite W) (Continuum.Band.finite X) g]
    with p hf hg
  rw [hf,hg,RCLike.inner_apply,weakReadout,readout,readout,mul_comm]

/-- Change from cycles to angular units, including the Fourier normalization. -/
theorem spatial_jacobian (op : IsOpen D) (bd : Bornology.IsBounded D) (L : ℝ) (hp : 0 < L)
    (g : E d → ℂ) :
    (∫ x in L • D, g ((-(2*Real.pi)) • WithLp.toLp 2 x)) =
      (unitMass (E d):ℂ) * ∫ p in (spatial op bd L hp).region, g p := by
  let X := spatial op bd L hp
  let S := Atoms.region (L • D)
  have mS : MeasurableSet S := (Atoms.opened (op.smul₀ hp.ne')).measurableSet
  have he := (PiLp.volume_preserving_toLp d).restrict_preimage mS
  change MeasurePreserving (WithLp.toLp 2) (volume.restrict (L • D)) (volume.restrict S) at he
  rw [he.integral_comp ((PiLp.continuous_toLp 2 (fun _ : d => ℝ)).measurableEmbedding
    (WithLp.toLp_injective 2)) (fun y => g ((-(2*Real.pi)) • y))]
  have e := volume.integral_comp_smul (X.region.indicator g) (-(2*Real.pi))
  rw [abs_inv,abs_pow,abs_neg,abs_of_pos (by positivity : 0 < 2*Real.pi),
    Complex.real_smul] at e
  rw [← integral_indicator X.measurable,← integral_indicator mS]
  refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans e
  have mem : (-(2*Real.pi)) • y ∈ X.region ↔ y ∈ S := by
    change (-(2*Real.pi)) • y ∈ (-(2*Real.pi)) • S ↔ y ∈ S
    constructor
    · rintro ⟨z,hz,heq⟩
      have e : z = y := (smul_right_injective (E d) (neg_ne_zero.mpr (by positivity : 2*Real.pi ≠ 0))) heq
      simpa only [e] using hz
    · intro hy
      exact ⟨y,hy,rfl⟩
  by_cases t : y ∈ S
  · rw [indicator_of_mem t,indicator_of_mem (mem.mpr t)]
  · rw [indicator_of_notMem t,indicator_of_notMem (mt mem.mp t)]

/-- The weak shift average of the discrete cut operator equals the continuum
Fourier compression on the same sea at the reflected angular spatial scale. -/
theorem continuum_average (op : IsOpen D) (bd : Bornology.IsBounded D)
    (L : ℝ) (hp : 0 < L) (f g : Continuum.Band.Dom W) :
    (∫ θ in unitCell, ⟪f,R W (sites bd L θ) θ g⟫_ℂ) =
      ⟪f,Continuum.Band.kernel W (spatial op bd L hp) g⟫_ℂ := by
  rw [frame_average W bd L (op.smul₀ hp.ne').measurableSet,kernel_weak]
  have e := spatial_jacobian op bd L hp (weakReadout W f g)
  simp_rw [weakReadout_scale W,integral_const_mul] at e
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by unfold unitMass; positivity)) e

end Lattice.ColdFrame
#print axioms Lattice.ColdFrame.continuum_average
