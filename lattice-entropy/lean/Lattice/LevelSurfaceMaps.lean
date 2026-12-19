module

public import Lattice.LevelTaylor
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Translating angular coordinates into the periodic energy lift
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Topology Real InnerProductSpace
open scoped Classical ContDiff RealInnerProductSpace
open Lattice.LevelBand
namespace Lattice.LevelSurface

variable {d : Type*} [Fintype d]

def turnMap : EuclideanSpace ℝ d →L[ℝ] E d :=
  (2*Real.pi)⁻¹ • (WithLp.linearEquiv 2 ℝ (E d)).toContinuousLinearEquiv.toContinuousLinearMap

def backMap : E d →L[ℝ] EuclideanSpace ℝ d :=
  (2*Real.pi) • (WithLp.linearEquiv 2 ℝ (E d)).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem turnMap_apply (y : EuclideanSpace ℝ d) : turnMap y = Angular.turn y := rfl

theorem turn_back (x : E d) : turnMap (backMap x) = x := by
  change (2*Real.pi)⁻¹ • (((2*Real.pi) • WithLp.toLp 2 x : EuclideanSpace ℝ d).ofLp) = x
  rw [WithLp.ofLp_smul,WithLp.ofLp_toLp,inv_smul_smul₀ (by positivity : 2*Real.pi ≠ 0)]

theorem norm_comp_turn {F : E d →L[ℝ] ℝ} :
    ‖F‖ ≤ ‖F.comp (turnMap (d := d))‖ * ‖backMap (d := d)‖ := by
  have eq : (F.comp (turnMap (d := d))).comp (backMap (d := d)) = F := by
    ext x
    simp only [ContinuousLinearMap.comp_apply,turn_back]
  calc
    ‖F‖ = ‖(F.comp (turnMap (d := d))).comp (backMap (d := d))‖ := by rw [eq]
    _ ≤ _ := (F.comp (turnMap (d := d))).opNorm_comp_le (backMap (d := d))

variable {f : E d → ℝ} {ε : ℝ} {H : (E d × ℝ) → (E d × ℝ)}

def zeroPoint (H : (E d × ℝ) → (E d × ℝ)) (x : carrier f ε) : E d := (H (x.val,0)).1

theorem at_band (h : Swap f ε H) (x : carrier f ε) : (x.val,0) ∈ band f (2*ε) := by
  have b := x.property.2
  exact ⟨by dsimp; linarith [h.positive],by simp [h.positive]⟩

theorem at_zero (h : Swap f ε H) (x : carrier f ε) : f (zeroPoint H x) = 0 :=
  h.first _ (at_band h x)

theorem continuous_point (h : Swap f ε H) :
    Continuous (zeroPoint (f := f) (ε := ε) H) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have c : Continuous (fun y : carrier f ε => (y.val,(0:ℝ))) :=
    continuous_subtype_val.prodMk continuous_const
  have c' : ContinuousAt (fun y : carrier f ε => (y.val,(0:ℝ))) x := c.continuousAt
  have h' : ContinuousAt H (x.val,0) := (h.smooth _ (at_band h x)).continuousAt
  have hh : ContinuousAt (fun y : carrier f ε => H (y.val,0)) x :=
    ContinuousAt.comp (f := fun y : carrier f ε => (y.val,(0:ℝ))) h' c'
  exact continuous_fst.continuousAt.comp hh

def functional (H : (E d × ℝ) → (E d × ℝ)) (x : carrier f ε) :
    EuclideanSpace ℝ d →L[ℝ] ℝ :=
  (fderiv ℝ f (zeroPoint H x)).comp (turnMap (d := d))

def vector (H : (E d × ℝ) → (E d × ℝ)) (x : carrier f ε) : EuclideanSpace ℝ d :=
  (toDual ℝ (EuclideanSpace ℝ d)).symm (functional H x)

theorem vector_norm (x : carrier f ε) : ‖vector H x‖ = ‖functional H x‖ := by
  unfold vector
  exact LinearIsometryEquiv.norm_map _ _

theorem vector_inner (x : carrier f ε) (y : EuclideanSpace ℝ d) :
    ⟪vector H x,y⟫_ℝ = fderiv ℝ f (zeroPoint H x) (Angular.turn y) := by
  rw [vector,toDual_symm_apply]
  rfl

theorem vector_continuous (hf : ContDiff ℝ ∞ f) (h : Swap f ε H) :
    Continuous (vector (f := f) (ε := ε) H) := by
  have cont : Continuous (fun x : carrier f ε => fderiv ℝ f (zeroPoint H x)) :=
    (hf.continuous_fderiv (by simp)).comp (continuous_point h)
  have hc : Continuous (functional (f := f) (ε := ε) H) := by
    unfold functional
    exact cont.clm_comp continuous_const
  exact (toDual ℝ (EuclideanSpace ℝ d)).symm.continuous.comp hc

end Lattice.LevelSurface
