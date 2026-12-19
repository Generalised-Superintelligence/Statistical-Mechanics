module

public import Dipolar.MiddleFaces
public import Dipolar.HeatWindow

/-!
# Three rescaled comparisons for fixed heat times
-/

@[expose] public section
noncomputable section
open Real Set Dipolar.StripeContact Dipolar.TriangleLift Dipolar.TriangleSymbol
open Dipolar.SecondPolynomial (X)
open Dipolar.NodeComparison Dipolar.NodeWindow
open Dipolar.TailMoments (width)
open Dipolar.HeatRetained (kept)
open Dipolar.HeatBalance (time)
open Dipolar.ReferenceReduction
open Dipolar.WindowProfile (Zone Inside)
open Dipolar.PhysicalNode (cost)
open Dipolar.EdgeIntervals (Verified Table)
namespace Dipolar.MiddleCosts

variable {h k l : ℕ} {T x y : ℝ} {q : Zone}

def Paid (T : ℝ) (q : Zone) (h : ℕ) (x y : ℝ) :=
  kept T x y + cost q h x y ≤ gain h x y (radial x y)

structure Faces (T : ℝ) (h : ℕ) : Prop where
  side : ∀ y ∈ Icc (0:ℝ) (first h), Paid T .side h (third h) y
  top : Paid T .high h (first h) (first h)

theorem sqrt_bound : √Real.pi ≤ 1773/1000 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [Real.pi_lt_d4]⟩

theorem ceiling (x y : ℝ) : kept (49/2500) x y ≤ 27 * (x^2*y^2) := by
  refine (HeatRetained.ceiling (by norm_num : (0:ℝ)<49/2500) _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [show (49:ℝ)/2500=(7/50:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num
  linarith only [sqrt_bound]

theorem faces {z : Table} (w : 32 ≤ h) (d : Verified h z 0)
    (a : MiddleFaces.face k h z = true) (b : MiddleFaces.tip l h z = true) :
    Faces (49/2500) h := by
  have n : (32:ℝ) ≤ h := by exact_mod_cast w
  have u : first h ≤ 12/125 := by
    rw [first,div_le_iff₀ (by positivity)]
    linarith only [n,Real.pi_lt_d4]
  have v : third h ≤ 2/7 := by
    rw [third,div_le_iff₀ (by positivity)]
    linarith only [n,Real.pi_lt_d4]
  obtain ⟨p,t,_⟩ := location (by omega : 2 ≤ h)
  constructor
  · intro y j
    rw [Paid,PhysicalNode.side_price]
    refine le_trans (add_le_add_left ?_ _) (MiddleFaces.face_ok (by omega) d a y j)
    refine (ceiling _ _).trans ?_
    have r : (third h)^2 ≤ (2/7:ℝ)^2 := pow_le_pow_left₀ (p.le.trans t) v _
    have s : y^2 ≤ (12/125:ℝ)^2 := pow_le_pow_left₀ j.1 (j.2.trans u) _
    linarith only [NodeLocation.cosine j.1,mul_le_mul_of_nonneg_right r (sq_nonneg y),
      mul_le_mul_of_nonneg_right s (sq_nonneg y),sq_nonneg y]
  · rw [Paid,PhysicalNode.high_price]
    refine le_trans (add_le_add_left ?_ _) (MiddleFaces.tip_ok (by omega) d b)
    refine (ceiling _ _).trans ?_
    rw [← pow_add]
    linarith only [pow_le_pow_left₀ p.le u 4]

variable {c r u : ℝ}

theorem paid (w : 32 ≤ h) (p : 32 ≤ r) (t : r ≤ width h)
    (i : 0 < c) (j : 0 < u) (a : u ≤ c * r)
    (m : 1773/1000 / (24 * u^3) ≤ HeatMargin.margin r q)
    (e : Inside q (width h*x) (width h*y)) :
    Paid (c^2) q h x y := by
  have f := WidePowers.dim h
  have g : u ≤ c * width h := a.trans (mul_le_mul_of_nonneg_left t i.le)
  have d : √Real.pi/(24*(c * width h)^3) ≤ HeatMargin.margin r q := by
    refine le_trans ?_ m
    exact div_le_div₀ (by norm_num) sqrt_bound (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ j.le g 3) (by norm_num))
  have k := HeatBalance.paid w p t (mul_pos i f) e d
  rwa [time,mul_div_cancel_right₀ _ f.ne'] at k

theorem early (w : 32 ≤ h)
    (e : Inside .near (width h*x) (width h*y)) :
    Paid (49/2500) .near h x y := by
  rw [show (49:ℝ)/2500=(7/50:ℝ)^2 by norm_num]
  refine paid w (r:=32) (u:=22/5) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) ?_ e
  · unfold width
    linarith only [show (32:ℝ) ≤ h by exact_mod_cast w]
  · norm_num [HeatMargin.margin,OffsetMix.target,HeatMargin.mesh,ProfileMesh.curvature,
      ProfileMesh.edge,width,OffsetMix.chargeError,OffsetMix.penalty,OffsetTaylor.limit,
      OffsetDerivative.bound,OffsetDerivative.lip,HeatMargin.shift,PriceControl.first,
      PriceControl.last]

theorem later (w : 42 ≤ h)
    (e : Inside q (width h*x) (width h*y)) :
    Paid (49/2500) q h x y := by
  rw [show (49:ℝ)/2500=(7/50:ℝ)^2 by norm_num]
  refine paid (by omega) (r:=42) (u:=29/5) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) ?_ e
  · unfold width
    linarith only [show (42:ℝ) ≤ h by exact_mod_cast w]
  · cases q <;> norm_num [HeatMargin.margin,OffsetMix.target,HeatMargin.mesh,ProfileMesh.curvature,
      ProfileMesh.edge,width,OffsetMix.chargeError,OffsetMix.penalty,OffsetTaylor.limit,
      OffsetDerivative.bound,OffsetDerivative.lip,HeatMargin.shift,PriceControl.first,
      PriceControl.last]

theorem last (w : 45 ≤ h)
    (e : Inside q (width h*x) (width h*y)) :
    Paid (1/64) q h x y := by
  rw [show (1:ℝ)/64=(1/8:ℝ)^2 by norm_num]
  refine paid (by omega) (r:=45) (u:=28/5) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) ?_ e
  · unfold width
    linarith only [show (45:ℝ) ≤ h by exact_mod_cast w]
  · cases q <;> norm_num [HeatMargin.margin,OffsetMix.target,HeatMargin.mesh,ProfileMesh.curvature,
      ProfileMesh.edge,width,OffsetMix.chargeError,OffsetMix.penalty,OffsetTaylor.limit,
      OffsetDerivative.bound,OffsetDerivative.lip,HeatMargin.shift,PriceControl.first,
      PriceControl.last]

end Dipolar.MiddleCosts
