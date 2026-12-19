module

public import Continuum.SurfaceTransfer
public import Continuum.GeometricExpansion
public import Continuum.ConvexSpectrum

/-!
# Uniform control of a translated graph in normal coordinates
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal Pointwise
open Continuum.GraphWindow (Graph Smooth Patch foot)
open Continuum.GraphAtlas (Atlas)
open Continuum.GraphTaylor (normal)
open Continuum.HeightIntegral (strip fibres)
open Continuum.GraphTube (tube Thin)
open Continuum.Band (Window)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Directions (Sphere)
open Continuum.GraphWeights (Good Partition)
open Continuum.SurfacePatch (base direction jac weight)
open Continuum.GraphLayer (Layer width segment line)
open Continuum.LocalFibres (Fits portion)
open Continuum.GraphArea (area)
open Continuum.Dilation (leave loss)
open Continuum.Band (finite)
namespace Continuum.GraphShift

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {φ ψ : Sphere E → ℝ}

variable {F : E → ℝ} {R A : ℝ}

variable {D Γ : Window E} {v : E} {α : ℝ} {n : ℕ}

def slope (P : Patch U) (y v : E) (t : ℝ) := P.G.g (foot P.G y + t • v) / t

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem width_le (P : Patch U) (h : 0 ≤ R) : R ≤ width P R :=
  le_mul_of_one_le_left h P.one

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem near (a : y ∈ base P) (p : 0 < t) (w : ‖v‖ ≤ R)
    (b : t*width P R ≤ P.r) :
    foot P.G y + t • v ∈ ball P.x (8*P.r) := by
  have i := mem_closedBall.mp a.2
  have k : dist (foot P.G y + t • v) (foot P.G y) ≤ P.r := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos p]
    exact (mul_le_mul_of_nonneg_left (w.trans (width_le P ((norm_nonneg _).trans w))) p.le).trans b
  rw [mem_ball]
  linarith [P.pos,dist_triangle (foot P.G y + t • v) (foot P.G y) P.x]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem side (a : y ∈ base P) (p : 0 < t) (w : ‖v‖ ≤ R)
    (b : t*width P R ≤ P.r) (k : s ∈ segment P R) :
    line P t y s + t • v ∈ U ↔ slope P y v t + s < 0 := by
  have i := mem_closedBall.mp a.2
  have e : line P t y s + t • v = (foot P.G y + t • v) + (t*s) • P.G.e := by
    rw [line,add_right_comm]
  have u := (mul_le_mul_of_nonneg_left (w.trans (width_le P ((norm_nonneg _).trans w))) p.le).trans b
  have k' := (mul_le_mul_of_nonneg_left (abs_le.mpr k) p.le).trans b
  have d : line P t y s + t • v ∈ ball P.x (8*P.r) := by
    have g : dist (line P t y s + t • v) (foot P.G y) ≤ 2*P.r := by
      rw [line,dist_eq_norm,add_assoc,add_sub_cancel_left,two_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rwa [norm_smul,P.G.unit,mul_one,Real.norm_eq_abs,abs_mul,abs_of_pos p]
      rwa [norm_smul,Real.norm_eq_abs,abs_of_pos p]
    rw [mem_ball]
    linarith [P.pos,dist_triangle (line P t y s + t • v) (foot P.G y) P.x]
  rw [P.side _ d,e,P.G.height,slope,iff_comm,← mul_lt_mul_iff_right₀ p,mul_add,mul_div_cancel₀ _ p.ne',mul_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem range (a : y ∈ base P) (p : 0 < t) (w : ‖v‖ ≤ R)
    (b : t*width P R ≤ P.r) : |slope P y v t| ≤ width P R := by
  have q := P.lip.dist_le_mul _ (near a p w b) _ (SurfacePatch.inside P a)
  rw [Real.dist_eq,GraphWindow.level,sub_zero,dist_eq_norm,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_of_pos p] at q
  rw [slope,abs_div,abs_of_pos p,div_le_iff₀ p,width,mul_assoc,mul_comm R t]
  exact q.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w p.le) P.K.coe_nonneg)

omit [MeasurableSpace E] [BorelSpace E] in
theorem quadratic (a : y ∈ base P) (p : 0 < t) (w : ‖v‖ ≤ R)
    (b : t*width P R ≤ P.r) :
    |slope P y v t - jac P (foot P.G y)*⟪(direction P y:E),v⟫_ℝ| ≤ (P.K:ℝ)*R^2*t := by
  have h := SurfacePatch.inside P a
  have k := GraphTaylor.quadratic P (near a p w b) h
  rw [GraphWindow.level,sub_zero,add_sub_cancel_left,real_inner_smul_right,
    GraphTaylor.inner P h, norm_smul,Real.norm_eq_abs,abs_of_pos p] at k
  rw [slope,SurfacePatch.dir P a,SurfacePatch.jac,div_sub' p.ne',abs_div,abs_of_pos p,
    div_le_iff₀ p]
  exact k.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left w p.le) 2)
      P.K.coe_nonneg).trans_eq (by ring))

end Continuum.GraphShift
