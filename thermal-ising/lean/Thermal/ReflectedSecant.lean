module

public import Thermal.Clapeyron

/-!
# Recovering the derivative from reflected secants
-/

@[expose] public section
noncomputable section
open Filter Topology Set Real
namespace Thermal.ReflectedSecant

abbrev FunctionR := ℝ → ℝ

variable {F G w R L : FunctionR} {x f g v : ℝ}

/-- The pressure comparison at x uses the value at its reflection
across x. The comparison in the opposite direction uses the
reflection across y. No derivative of a remainder is taken. -/
def below (F G w R L : FunctionR) (x y : ℝ) :=
  F x - F (2*x-y) + (G y - G (2*y-x)) - (w y-w x) ≤
    |y-x| * (R x+R y) + |w y-w x| * (L x+L y)

theorem lower (a : HasDerivAt F f x) (b : HasDerivAt G g x) (c : HasDerivAt w v x)
    (r : ContinuousAt R x) (l : ContinuousAt L x)
    (s : ∀ᶠ y in 𝓝[>] x, below F G w R L x y) :
    f-g-v ≤ 2*R x + 2*L x*|v| := by
  let H := fun y => F x - F (2*x-y) + (G y - G (2*y-x)) - (w y-w x)
  have u := (hasDerivAt_id' x).const_sub (2*x)
  have z := ((hasDerivAt_id' x).const_mul (2:ℝ)).sub_const x
  have m : HasDerivAt (fun y => F (2*x-y)) (f * -1) x :=
    HasDerivAt.comp x (show HasDerivAt F f (2*x-x) by rwa [two_mul, add_sub_cancel_right]) u
  have n : HasDerivAt (fun y => G (2*y-x)) (g * (2*1)) x :=
    HasDerivAt.comp x (show HasDerivAt G g (2*x-x) by rwa [two_mul, add_sub_cancel_right]) z
  have d : HasDerivAt H (f-g-v) x := by
    convert (((m.const_sub (F x)).add (b.sub n)).sub (c.sub_const (w x))) using 1
    ring
  have o : 𝓝[>] x ≤ 𝓝[≠] x := nhdsGT_le_nhdsNE x
  have e := (hasDerivAt_iff_tendsto_slope.mp d).mono_left o
  have j := (hasDerivAt_iff_tendsto_slope.mp c).mono_left o
  have h : H x = 0 := by simp [H, two_mul]
  have k := (tendsto_const_nhds (x := R x) |>.add (r.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi x)))).add
    (j.abs.mul (tendsto_const_nhds (x := L x) |>.add (l.tendsto.mono_left nhdsWithin_le_nhds)))
  rw [← two_mul, ← two_mul, mul_comm |v|] at k
  refine le_of_tendsto_of_tendsto e k ?_
  filter_upwards [s, self_mem_nhdsWithin] with y p t
  have i : 0 < y-x := sub_pos.mpr t
  unfold below at p
  rw [abs_of_pos i] at p
  rw [slope_def_field, h, sub_zero, slope_def_field, abs_div, abs_of_pos i, div_le_iff₀ i,
    add_mul, mul_right_comm _ (L x+L y), div_mul_cancel₀ _ i.ne', mul_comm (R x+R y)]
  exact p

theorem bracket (a : HasDerivAt F f x) (b : HasDerivAt G g x) (c : HasDerivAt w v x)
    (r : ContinuousAt R x) (l : ContinuousAt L x)
    (s : ∀ᶠ y in 𝓝[>] x, below F G w R L x y ∧ below G F (-w) R L x y) :
    |v-(f-g)| ≤ 2*R x + 2*L x*|v| := by
  have p := lower a b c r l (s.mono fun _ t => t.1)
  have q := lower b a c.neg r l (s.mono fun _ t => t.2)
  rw [abs_neg] at q
  exact abs_le.mpr ⟨by linarith only [p],by linarith only [q]⟩

theorem absorb {v u L R : ℝ} (e : |v-u| ≤ 2*R + 2*L*|v|) (p : 0 ≤ L) (k : 4*L ≤ 1) :
    |v-u| ≤ 4*R + 4*L*|u| := by
  have t : |v| ≤ |v-u| + |u| := by simpa only [sub_add_cancel] using abs_add_le (v-u) u
  linarith only [e, mul_le_mul_of_nonneg_left t p, mul_le_mul_of_nonneg_right k (abs_nonneg (v-u))]

end Thermal.ReflectedSecant
