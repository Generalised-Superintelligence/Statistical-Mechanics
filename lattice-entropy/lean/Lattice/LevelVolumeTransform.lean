module

public import Lattice.LevelVolumeBase
public import Lattice.LevelBoundsCompact

/-! Fubini and the cancellation of the level-coordinate density. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical ENNReal
open Lattice.Crystal Lattice.LevelBand
namespace Lattice.LevelVolume

variable {d : Type*} [Fintype d] {f : E d → ℝ} {ε : ℝ} {H : E d × ℝ → E d × ℝ}

def domain (f : E d → ℝ) (ε : ℝ) : Set (E d × ℝ) :=
  baseSet f ε ×ˢ Ioo (-ε) ε

def rawSlice (H : E d × ℝ → E d × ℝ) (F : UnitAddTorus d → ℝ)
    (ε : ℝ) (x : E d) : ℝ :=
  ∫ s in Ioo (-ε) ε, jacobian H (x,s)*F (Angular.wrap (H (x,s)).1)

def slice (H : E d × ℝ → E d × ℝ) (v : carrier f ε → ℝ)
    (F : UnitAddTorus d → ℝ) (x : carrier f ε) : ℝ :=
  ∫ s, LevelDefs.jac H v x s * F (LevelDefs.point H x s)

theorem jac0_pos (h : Swap f ε H) (hf : Continuous f) (x : carrier f ε) :
    0 < jacobian H (x.val,0) := by
  apply LevelBounds.jacobian_pos h hf
  have hx := x.property.2
  have ep := h.positive
  exact ⟨by linarith,by simpa using (show 0 < 2*ε by positivity)⟩

theorem jac0_measurable (h : Swap f ε H) :
    Measurable (fun x : carrier f ε => jacobian H (x.val,0)) := by
  apply Continuous.measurable
  rw [continuous_iff_continuousAt]
  intro x
  have hx := x.property.2
  have ep := h.positive
  have hb : (x.val, (0:ℝ)) ∈ band f (2*ε) :=
    ⟨by linarith,by simpa using (show 0 < 2*ε by positivity)⟩
  have hc : ContinuousAt (fun y : carrier f ε => (y.val,(0:ℝ))) x :=
    (continuous_subtype_val.prodMk continuous_const).continuousAt
  change ContinuousAt (jacobian H ∘ fun y : carrier f ε => (y.val,(0:ℝ))) x
  exact ContinuousAt.comp (f := fun y : carrier f ε => (y.val,(0:ℝ)))
    (LevelBounds.jacobian_continuousAt h hb) hc

theorem density_measurable (h : Swap f ε H)
    {v : carrier f ε → ℝ} (hv : Measurable v) : Measurable (density H v) :=
  ((jac0_measurable h).mul hv).div measurable_const

theorem density_pos (h : Swap f ε H) (hf : Continuous f)
    {v : carrier f ε → ℝ} (hv : ∀ x, 0 < v x) (x : carrier f ε) :
    0 < density H v x := by
  unfold density
  exact div_pos (mul_pos (jac0_pos h hf x) (hv x)) (by have hp := h.positive; positivity)

theorem sigma_finite_of_swap (h : Swap f ε H) (hf : Continuous f)
    {v : carrier f ε → ℝ} (hv : ∀ x, 0 < v x) {N : ℝ} (hN : 0 ≤ N)
    (vBound : ∀ x, v x ≤ N) :
    IsFiniteMeasure (sigma H v) := by
  obtain ⟨M,hM,hm⟩ := LevelBounds.jacobian_upper h hf
  exact sigma_finite hf.measurable h.positive H v (by linarith) hN hm
    (fun x => ⟨hv x,vBound x⟩)

omit [Fintype d] in
theorem slice_eq (H : E d × ℝ → E d × ℝ)
    (v : carrier f ε → ℝ) (F : UnitAddTorus d → ℝ) (x : carrier f ε) :
    slice H v F x = (jacobian H (x.val,0)*v x)⁻¹ * rawSlice H F ε x.val := by
  let a := (jacobian H (x.val,0)*v x)⁻¹
  have e : (fun s => LevelDefs.jac H v x s * F (LevelDefs.point H x s)) =
      (Ioo (-ε) ε).indicator
        (fun s => a*(jacobian H (x.val,s)*F (Angular.wrap (H (x.val,s)).1))) := by
    funext s
    by_cases hs : |s| < ε
    · have hm : s ∈ Ioo (-ε) ε := abs_lt.mp hs
      simp only [LevelDefs.jac,LevelDefs.point,hs,ite_true,indicator_of_mem hm]
      dsimp [a]
      rw [div_eq_mul_inv]
      ring
    · have hn : s ∉ Ioo (-ε) ε := fun q => hs (abs_lt.mpr q)
      simp [LevelDefs.jac,hs,hn]
  rw [slice,e,integral_indicator measurableSet_Ioo,integral_const_mul]
  rfl

theorem weighted_slice (h : Swap f ε H) (hf : Continuous f)
    {v : carrier f ε → ℝ} (hv : ∀ x, 0 < v x)
    (F : UnitAddTorus d → ℝ) (x : carrier f ε) :
    density H v x * slice H v F x = (4*ε)⁻¹ * rawSlice H F ε x.val := by
  rw [slice_eq,density,div_eq_mul_inv]
  have hn : jacobian H (x.val,0)*v x ≠ 0 := (mul_pos (jac0_pos h hf x) (hv x)).ne'
  calc
    _ = ((jacobian H (x.val,0)*v x)*(jacobian H (x.val,0)*v x)⁻¹) *
      ((4*ε)⁻¹*rawSlice H F ε x.val) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn,one_mul]

theorem fubini {F : UnitAddTorus d → ℝ}
    (hi : IntegrableOn (fun p : E d × ℝ => jacobian H p*F (Angular.wrap (H p).1)) (domain f ε)) :
    IntegrableOn (rawSlice H F ε) (baseSet f ε) ∧
      (∫ p in domain f ε, jacobian H p*F (Angular.wrap (H p).1)) =
        ∫ x in baseSet f ε, rawSlice H F ε x := by
  let A := baseSet f ε
  let B := Ioo (-ε) ε
  let a := (volume : Measure (E d)).restrict A
  let b := (volume : Measure ℝ).restrict B
  let Z : E d × ℝ → ℝ := fun p => jacobian H p*F (Angular.wrap (H p).1)
  have he : a.prod b = (volume : Measure (E d × ℝ)).restrict (domain f ε) :=
    Measure.prod_restrict A B
  have hi' : Integrable Z (a.prod b) := he.symm ▸ hi
  refine ⟨hi'.integral_prod_left,?_⟩
  change (∫ p, Z p ∂(volume : Measure (E d × ℝ)).restrict (domain f ε)) = _
  rw [← he]
  exact integral_prod Z hi'

theorem integral_source (F : UnitAddTorus d → ℝ) (p : 0 < ε) :
    (∫ q in domain f ε, F (Angular.wrap q.1)) =
      2*ε * ∫ x in baseSet f ε, F (Angular.wrap x) := by
  let A := baseSet f ε
  let B := Ioo (-ε) ε
  let a := (volume : Measure (E d)).restrict A
  let b := (volume : Measure ℝ).restrict B
  have he : a.prod b = (volume : Measure (E d × ℝ)).restrict (domain f ε) :=
    Measure.prod_restrict A B
  rw [show (∫ q in domain f ε, F (Angular.wrap q.1)) =
      (∫ q, F (Angular.wrap q.1)*(1:ℝ) ∂a.prod b) by rw [he]; simp]
  have hp : (∫ q : E d × ℝ, F (Angular.wrap q.1)*(1:ℝ) ∂a.prod b) =
      (∫ x, F (Angular.wrap x) ∂a) * ∫ s : ℝ, (1:ℝ) ∂b :=
    integral_prod_mul (fun x => F (Angular.wrap x)) (fun _ => (1:ℝ))
  rw [hp,integral_const,smul_eq_mul,mul_one]
  have hm : b.real univ = 2*ε := by
    unfold b B
    rw [measureReal_def,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hm,mul_comm]

/-- Weighting the level integral by the normalized surface density
cancels both the speed and the initial Jacobian. -/
theorem transformed (h : Swap f ε H) (hf : Continuous f)
    {v : carrier f ε → ℝ} (mv : Measurable v) (hv : ∀ x, 0 < v x)
    (F : UnitAddTorus d → ℝ)
    (hi : IntegrableOn (fun p : E d × ℝ => jacobian H p*F (Angular.wrap (H p).1)) (domain f ε)) :
    Integrable (slice H v F) (sigma H v) ∧
      (∫ x, slice H v F x ∂sigma H v) =
        (4*ε)⁻¹ * ∫ p in domain f ε, jacobian H p*F (Angular.wrap (H p).1) := by
  obtain ⟨hRaw,eqRaw⟩ := fubini hi
  have hRawSub : Integrable (fun x : carrier f ε => rawSlice H F ε x.val) (baseMeasure f ε) :=
    (integrableOn_iff_comap_subtypeVal (base_measurable hf.measurable)).mp hRaw
  have mden : Measurable (fun x : carrier f ε => ENNReal.ofReal (density H v x)) :=
    (density_measurable h mv).ennreal_ofReal
  have fin : ∀ᵐ x ∂baseMeasure f ε, ENNReal.ofReal (density H v x) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have eq (x : carrier f ε) : slice H v F x * (ENNReal.ofReal (density H v x)).toReal =
      (4*ε)⁻¹ * rawSlice H F ε x.val := by
    rw [ENNReal.toReal_ofReal (density_pos h hf hv x).le,mul_comm,weighted_slice h hf hv F x]
  refine ⟨?_,?_⟩
  · unfold sigma
    apply (integrable_withDensity_iff mden fin).mpr
    exact (hRawSub.const_mul ((4*ε)⁻¹)).congr (ae_of_all _ fun x => (eq x).symm)
  · unfold sigma
    rw [integral_withDensity_eq_integral_toReal_smul mden fin]
    have he : (fun x : carrier f ε => (ENNReal.ofReal (density H v x)).toReal • slice H v F x) =
        (fun x => (4*ε)⁻¹ * rawSlice H F ε x.val) := by
      funext x
      rw [smul_eq_mul,mul_comm,eq]
    rw [he,integral_const_mul,eqRaw]
    congr 1
    exact integral_subtype_comap (base_measurable hf.measurable) _

#print axioms transformed

end Lattice.LevelVolume
