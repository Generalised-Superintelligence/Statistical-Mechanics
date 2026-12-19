module

public import Lattice.ColdFrameSpectrum
public import Lattice.Wrapped
public import Lattice.SiteTrace
public import Lattice.LatticeFourier
public import Continuum.ZeroExtension
public import Continuum.Band

/-!
# Plane waves on a Fermi sea in one torus cell
-/

@[expose] public section
noncomputable section
open Set MeasureTheory UnitAddTorus ContinuousLinearMap InnerProductSpace Filter
open scoped InnerProductSpace ComplexConjugate RealInnerProductSpace Pointwise Classical MatrixOrder ComplexOrder
open Lattice.Crystal Lattice.Symbol
open Continuum.FiniteKernel Continuum.FourierRows
namespace Lattice.ColdFrame

variable {d : Type*} [Fintype d]

abbrev E (d : Type*) := EuclideanSpace ℝ d

def window {Γ : Set (d → ℝ)} (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ) :
    Continuum.Band.Window (E d) :=
  ⟨Atoms.region Γ,m.preimage (PiLp.volume_preserving_ofLp d).measurable,Atoms.bounded bd⟩

def phaseAt (x : d → ℝ) (k : E d) :=
  phase ((2 * Real.pi) • WithLp.toLp 2 x) k

theorem phaseAt_norm (x : d → ℝ) (k : E d) : ‖phaseAt x k‖ = 1 :=
  phase_norm _ _

theorem phaseAt_bounded : Bounded (fun (x : d → ℝ) (k : E d) => conj (phaseAt x k)) 1 := by
  refine ⟨?_,fun x k => by rw [RCLike.norm_conj,phaseAt_norm]⟩
  apply Continuous.measurable
  unfold Function.uncurry phaseAt phase
  fun_prop

variable (W : Continuum.Band.Window (E d))

local instance : IsFiniteMeasure (volume.restrict W.region) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact Continuum.Band.finite W⟩

def wave (x : d → ℝ) : Continuum.Band.Dom W :=
  row (volume.restrict W.region) phaseAt_bounded x

theorem wave_ae (x : d → ℝ) :
    wave W x =ᵐ[volume.restrict W.region] phaseAt x := by
  unfold wave row
  refine (row_finite (volume.restrict W.region) phaseAt_bounded x).coeFn_toLp.trans (ae_of_all _ fun k => ?_)
  simp

theorem wave_pair (f : Continuum.Band.Dom W) (x : d → ℝ) :
    ⟪wave W x,f⟫_ℂ = ∫ k in W.region, conj (phaseAt x k) * f k :=
  pairing _ phaseAt_bounded f x

theorem pair_measurable (f : Continuum.Band.Dom W) :
    Measurable (fun x : d → ℝ => ⟪wave W x,f⟫_ℂ) := by
  simp only [wave,pairing]
  exact measurable_pair _ phaseAt_bounded f

theorem wave_norm_sq (x : d → ℝ) :
    ‖wave W x‖^2 = volume.real W.region := by
  rw [wave,energy_eq,energy]
  simp only [RCLike.norm_conj,phaseAt_norm,one_pow,integral_const,smul_eq_mul,
    mul_one,measureReal_restrict_apply_univ]

theorem phaseAt_sub (x y : d → ℝ) (k : E d) :
    conj (phaseAt x k) * phaseAt y k = phaseAt (y-x) k := by
  unfold phaseAt phase
  rw [← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I,
    WithLp.toLp_sub,smul_sub,inner_sub_left]
  congr 1
  push_cast
  ring

theorem inner_wave (x y : d → ℝ) :
    ⟪wave W x,wave W y⟫_ℂ = ∫ k in W.region, phaseAt (y-x) k := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [wave_ae W x,wave_ae W y] with k hx hy
  rw [hx,hy,RCLike.inner_apply,mul_comm,phaseAt_sub]

def R (A : Finset (d → ℤ)) (θ : d → ℝ) :
    Continuum.Band.Dom W →L[ℂ] Continuum.Band.Dom W :=
  frame (fun i : A => wave W (latticeCast i.val + θ))

theorem weak_frame (A : Finset (d → ℤ)) (θ : d → ℝ) (f g : Continuum.Band.Dom W) :
    ⟪f,R W A θ g⟫_ℂ =
      ∑ i : A, ⟪f,wave W (latticeCast i.val+θ)⟫_ℂ * ⟪wave W (latticeCast i.val+θ),g⟫_ℂ := by
  unfold R frame
  simp only [sum_apply,rankOne_apply,inner_sum,inner_smul_right,mul_comm]

variable {Γ : Set (d → ℝ)} {b : d → ℝ}

theorem cell_measurable (b : d → ℝ) : MeasurableSet (Wrapped.cell b) := by
  have h : Wrapped.cell b = univ.pi (fun i => Ioc (b i) (b i + 1)) := by
    ext x; simp [Wrapped.cell]
  rw [h]
  exact MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ioc)

theorem lift_preserving (b : d → ℝ) :
    MeasurePreserving (Wrapped.lift b) volume (volume.restrict (Wrapped.cell b)) :=
  (measurePreserving_subtype_coe (cell_measurable b)).comp (measurePreserving_equivPiIoc b)

theorem lifted_preserving (m : MeasurableSet Γ) (sub : Γ ⊆ Wrapped.cell b) :
    MeasurePreserving (fun t => WithLp.toLp 2 (Wrapped.lift b t))
      (volume.restrict (Wrapped.block b Γ)) (volume.restrict (Atoms.region Γ)) := by
  have h := (lift_preserving b).restrict_preimage m
  rw [Measure.restrict_restrict_of_subset sub] at h
  have k := (PiLp.volume_preserving_toLp d).restrict_preimage
    (m.preimage (PiLp.volume_preserving_ofLp d).measurable)
  change MeasurePreserving (WithLp.toLp 2) (volume.restrict Γ) _ at k
  exact k.comp h

def pull (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ) (sub : Γ ⊆ Wrapped.cell b) :
    Continuum.Band.Dom (window m bd) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume.restrict (Wrapped.block b Γ)) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (lifted_preserving m sub)

def torusMap (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ) (sub : Γ ⊆ Wrapped.cell b) :
    Continuum.Band.Dom (window m bd) →L[ℂ] LatticeFourier.Torus d :=
  Continuum.ZeroExtension.pad volume (Wrapped.block b Γ) ∘L (pull m bd sub).toContinuousLinearMap

theorem torusMap_inner (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (sub : Γ ⊆ Wrapped.cell b) (f g : Continuum.Band.Dom (window m bd)) :
    ⟪torusMap m bd sub f,torusMap m bd sub g⟫_ℂ = ⟪f,g⟫_ℂ := by
  unfold torusMap
  rw [comp_apply,comp_apply,Continuum.ZeroExtension.inner (Wrapped.measurable b m)]
  exact (pull m bd sub).inner_map_map f g

theorem torusMap_wave (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (sub : Γ ⊆ Wrapped.cell b) (x : d → ℝ) :
    torusMap m bd sub (wave (window m bd) x) =ᵐ[volume]
      (Wrapped.block b Γ).indicator (fun t => phaseAt x (WithLp.toLp 2 (Wrapped.lift b t))) := by
  unfold torusMap
  rw [comp_apply]
  refine (Continuum.ZeroExtension.extension (Wrapped.measurable b m) _).trans ?_
  apply (ae_eq_restrict_iff_indicator_ae_eq (Wrapped.measurable b m)).mp
  refine (Lp.coeFn_compMeasurePreserving (wave (window m bd) x) (lifted_preserving m sub)).trans ?_
  exact (lifted_preserving m sub).quasiMeasurePreserving.ae_eq_comp (wave_ae (window m bd) x)

omit [Fintype d] in
theorem rotate_toLp (x : d → ℝ) :
    Angular.rotate ((2 * Real.pi) • WithLp.toLp 2 x) = Angular.wrap x := by
  rw [Angular.rotate,Angular.turn,WithLp.ofLp_smul,WithLp.ofLp_toLp,smul_smul,
    inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0),one_smul]

omit [Fintype d] in
theorem vec_neg (i : d → ℤ) : Atoms.vec (-i) = -Atoms.vec i := by
  rw [Atoms.vec,Atoms.vec,map_neg,WithLp.toLp_neg]

theorem character_phase (h : d → ℤ) (x : d → ℝ) :
    mFourier (-h) (Angular.wrap x) = phaseAt (latticeCast h) (WithLp.toLp 2 x) := by
  rw [← rotate_toLp x,Angular.angle,vec_neg,phaseAt,phase,
    inner_neg_left,real_inner_smul_right,real_inner_smul_left]
  rfl

omit [Fintype d] in
theorem wrap_lift (b : d → ℝ) (t : UnitAddTorus d) :
    Angular.wrap (Wrapped.lift b t) = t :=
  (measurableEquivPiIoc b).symm_apply_apply t

theorem coeff_wave (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (sub : Γ ⊆ Wrapped.cell b) (h : d → ℤ) :
    coeff (filled (Wrapped.block b Γ)) h =
      ∫ k in (window m bd).region, phaseAt (latticeCast h) k := by
  rw [coeff,mFourierCoeff,UnitAddTorus.integral_preimage _ b]
  have eq : (fun x => mFourier (-h) (Angular.wrap x) •
    (filled (Wrapped.block b Γ) (Angular.wrap x) : ℂ)) =ᵐ[volume.restrict (Wrapped.cell b)]
      Γ.indicator (fun x => phaseAt (latticeCast h) (WithLp.toLp 2 x)) := by
    filter_upwards [ae_restrict_mem (cell_measurable b)] with x hx
    have mem : Angular.wrap x ∈ Wrapped.block b Γ ↔ x ∈ Γ := by
      change Wrapped.lift b (Angular.wrap x) ∈ Γ ↔ x ∈ Γ
      rw [Wrapped.inverse hx]
    by_cases p : x ∈ Γ
    · rw [indicator_of_mem p,filled,indicator_of_mem (mem.mpr p),Complex.ofReal_one,
        smul_eq_mul,mul_one,character_phase]
    · rw [indicator_of_notMem p,filled,indicator_of_notMem (mt mem.mp p),
        Complex.ofReal_zero,smul_zero]
  have h₁ := integral_congr_ae eq
  change (∫ x in Wrapped.cell b, mFourier (-h) (Angular.wrap x) •
    (filled (Wrapped.block b Γ) (Angular.wrap x) : ℂ)) = _
  rw [h₁,integral_indicator m,Measure.restrict_restrict_of_subset sub]
  have k := (PiLp.volume_preserving_toLp d).restrict_preimage
    (m.preimage (PiLp.volume_preserving_ofLp d).measurable)
  change MeasurePreserving (WithLp.toLp 2) (volume.restrict Γ)
    (volume.restrict ((window m bd).region)) at k
  exact k.integral_comp ((PiLp.continuous_toLp 2 (fun _ : d => ℝ)).measurableEmbedding (WithLp.toLp_injective 2))
    (phaseAt (latticeCast h))

theorem represents (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (sub : Γ ⊆ Wrapped.cell b) (A : Finset (d → ℤ)) (θ : d → ℝ) :
    Continuum.CutTrace.Represents (R (window m bd) A θ)
      (fun f => SiteTrace.trace (sea (Wrapped.measurable b m)) f A) := by
  let ha := sea (Wrapped.measurable b m)
  unfold R SiteTrace.trace
  refine represents_frame _ (Gram.positive ha A).isHermitian (fun i j => ?_)
    (SiteTrace.eigenvalue_mem ha A)
  rw [inner_wave,compression,coeff_wave m bd sub]
  have eq : latticeCast (j.val-i.val) = latticeCast j.val + θ - (latticeCast i.val + θ) := by
    rw [map_sub]; abel
  rw [eq]

end Lattice.ColdFrame
#print axioms Lattice.ColdFrame.represents
#print axioms Lattice.ColdFrame.torusMap_wave
