module

public import Thermal.Cooling

/-!
# Regularity from two supporting planes

The two pressures agree on a graph. At opposite endpoints of a
chord, use the low branch at one end and the high branch at the
other. A gap of the vertical components first gives continuity
of the graph. Continuous supporting vectors then give its derivative.
No differentiable continuation of either pressure is required.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Thermal.Clapeyron

abbrev Field := ℝ → ℝ

def support (B : ℝ) (P w a d : Field) :=
  ∀ x ∈ Ioi B, ∀ y ∈ Ioi B, P x + ((y-x)*a x + (w y - w x)*d x) ≤ P y

structure Planes (B δ : ℝ) (P w a b d e : Field) : Prop where
  low : support B P w a d
  high : support B P w b e
  pos : 0 < δ
  gap : ∀ x ∈ Ioi B, ∀ y ∈ Ioi B, δ ≤ e y - d x

def ratio (a b d e : Field) (x y : ℝ) := (a x-b y) / (e y-d x)
def velocity (a b d e : Field) (x : ℝ) := ratio a b d e x x

variable {B δ C x y : ℝ} {P w a b d e : Field}
variable (p : Planes B δ P w a b d e)
include p

theorem positive (u : x ∈ Ioi B) (v : y ∈ Ioi B) : 0 < e y - d x :=
  p.pos.trans_le (p.gap x u y v)

theorem lower (u : x ∈ Ioi B) (v : y ∈ Ioi B) :
    (y-x)*(a x-b y) ≤ (w y-w x)*(e y-d x) := by
  linarith only [p.low x u y v,p.high y v x u]

theorem chord (u : x ∈ Ioi B) (v : y ∈ Ioi B) :
    (y-x)*ratio a b d e x y ≤ w y-w x := by
  rw [ratio,← mul_div_assoc,div_le_iff₀ (positive p u v)]
  exact lower p u v

theorem bracket (u : x ∈ Ioi B) (v : y ∈ Ioi B) (h : y ≠ x) :
    min (ratio a b d e x y) (ratio a b d e y x) ≤ slope w x y ∧
    slope w x y ≤ max (ratio a b d e x y) (ratio a b d e y x) := by
  rw [slope_def_field]
  have r := chord p u v
  have t := chord p v u
  rcases h.lt_or_gt with g|g
  · exact ⟨(min_le_right ..).trans ((le_div_iff_of_neg (sub_neg.mpr g)).mpr
      (by linarith only [t])), ((div_le_iff_of_neg (sub_neg.mpr g)).mpr
      (by linarith only [r])).trans (le_max_left ..)⟩
  · exact ⟨(min_le_left ..).trans ((le_div_iff₀ (sub_pos.mpr g)).mpr
      (by linarith only [r])), ((div_le_iff₀ (sub_pos.mpr g)).mpr
      (by linarith only [t])).trans (le_max_right ..)⟩

theorem lipschitz (l : ∀ t ∈ Ioi B, |a t| ≤ C) (r : ∀ t ∈ Ioi B, |b t| ≤ C)
    (u : x ∈ Ioi B) (v : y ∈ Ioi B) :
    |w y-w x| ≤ |y-x| * (2*C/δ) := by
  have m {x y} (u : x ∈ Ioi B) (v : y ∈ Ioi B) : -(w y-w x) ≤ |y-x| * (2*C/δ) := by
    have h : |ratio a b d e x y| ≤ 2*C/δ := by
      rw [ratio,abs_div,abs_of_pos (positive p u v),two_mul]
      exact div_le_div₀ (add_nonneg ((abs_nonneg _).trans (l x u)) ((abs_nonneg _).trans (r y v)))
        ((abs_sub ..).trans (add_le_add (l x u) (r y v))) p.pos (p.gap x u y v)
    exact (neg_le_neg (chord p u v)).trans ((neg_le_abs _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)))
  exact abs_le.mpr ⟨neg_le.mp (m u v),by simpa only [abs_sub_comm x y,neg_sub] using m v u⟩

theorem continuous (l : ∀ t ∈ Ioi B, |a t| ≤ C) (r : ∀ t ∈ Ioi B, |b t| ≤ C)
    (u : x ∈ Ioi B) : ContinuousAt w x := by
  have z : Tendsto (fun y => |y-x| * (2*C/δ)) (𝓝 x) (𝓝 0) := by
    simpa only [id_eq,sub_self,abs_zero,zero_mul] using
      (((tendsto_id (x := 𝓝 x)).sub_const x).abs.mul_const (2*C/δ))
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ z
  filter_upwards [Ioi_mem_nhds (show B < x from u)] with y v
  rw [Real.norm_eq_abs]
  exact lipschitz p l r u v

theorem derivative (u : x ∈ Ioi B) (ca : ContinuousAt a x) (cb : ContinuousAt b x)
    (cd : ContinuousAt d x) (ce : ContinuousAt e x) :
    HasDerivAt w (velocity a b d e x) x := by
  have h := (positive p u u).ne'
  have l : Tendsto (ratio a b d e x) (𝓝[≠] x) (𝓝 (velocity a b d e x)) :=
    (((continuousAt_const.sub cb).div (ce.sub continuousAt_const) h).tendsto).mono_left
      nhdsWithin_le_nhds
  have r : Tendsto (fun y => ratio a b d e y x) (𝓝[≠] x) (𝓝 (velocity a b d e x)) :=
    (((ca.sub continuousAt_const).div (continuousAt_const.sub cd) h).tendsto).mono_left
      nhdsWithin_le_nhds
  have z : ∀ᶠ y in 𝓝[≠] x, min (ratio a b d e x y) (ratio a b d e y x) ≤ slope w x y ∧
      slope w x y ≤ max (ratio a b d e x y) (ratio a b d e y x) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show B < x from u)),
      self_mem_nhdsWithin] with y v m
    exact bracket p u v m
  rw [hasDerivAt_iff_tendsto_slope]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [min_self] using l.min r) (by simpa only [max_self] using l.max r)
    (z.mono fun _ h => h.1) (z.mono fun _ h => h.2)

theorem regular (u : x ∈ Ioi B) (ca : ContinuousAt a x) (cb : ContinuousAt b x)
    (cd : ContinuousAt d x) (ce : ContinuousAt e x) :
    ContinuousAt (velocity a b d e) x :=
  (ca.sub cb).div (ce.sub cd) (positive p u u).ne'

theorem zero_gap {A D F G : ℝ} (aw : Tendsto w atTop (𝓝 0))
    (a₀ : Tendsto a atTop (𝓝 A)) (b₀ : Tendsto b atTop (𝓝 D))
    (d₀ : Tendsto d atTop (𝓝 F)) (e₀ : Tendsto e atTop (𝓝 G)) : A = D := by
  have u : Tendsto (fun y : ℝ => y+1) atTop atTop :=
    tendsto_atTop_mono (fun y => le_add_of_nonneg_right zero_le_one) tendsto_id
  have l : ∀ᶠ y in atTop, a y - b (y+1) ≤ (w (y+1)-w y)*(e (y+1)-d y) := by
    filter_upwards [eventually_gt_atTop B] with y hy
    simpa only [add_sub_cancel_left,one_mul] using
      lower p hy (show y+1 ∈ Ioi B from lt_trans hy (lt_add_one _))
  have r : ∀ᶠ y in atTop, b y - a (y+1) ≤ (w y-w (y+1))*(e y-d (y+1)) := by
    filter_upwards [eventually_gt_atTop B] with y hy
    have s := lower p (show y+1 ∈ Ioi B from lt_trans hy (lt_add_one _)) hy
    rw [show y-(y+1) = -1 by ring,neg_one_mul,neg_sub] at s
    exact s
  have h := le_of_tendsto_of_tendsto (a₀.sub (b₀.comp u)) (((aw.comp u).sub aw).mul
    ((e₀.comp u).sub d₀)) l
  have k := le_of_tendsto_of_tendsto (b₀.sub (a₀.comp u)) ((aw.sub (aw.comp u)).mul
    (e₀.sub (d₀.comp u))) r
  linarith only [h,k]

theorem speed {A r : ℝ} (u : x ∈ Ioi B) (s : |a x-A| ≤ r) (t : |b x-A| ≤ r) :
    |velocity a b d e x| ≤ 2*r/δ := by
  rw [velocity,ratio,abs_div,abs_of_pos (positive p u u),two_mul]
  rw [abs_sub_comm] at t
  have l := (abs_sub_le (a x) A (b x)).trans (add_le_add s t)
  exact div_le_div₀ ((abs_nonneg _).trans l) l p.pos (p.gap x u x u)

end Thermal.Clapeyron
