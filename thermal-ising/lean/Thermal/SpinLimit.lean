module

public import Thermal.Exterior

/-!
# Magnetization under arbitrary boundary conditions

Squeeze finite-volume means between secants. The same argument applies to
individual ground configurations and allows a vanishing energy cost per site.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Thermal.Grid

open Replica

theorem squeeze_slopes {p : ℕ → ℝ → ℝ} {P : ℝ → ℝ} {a : ℝ} {m err : ℕ → ℝ}
    (limit : ∀ b, Tendsto (fun L => p L b) atTop (𝓝 (P b)))
    (hd : DifferentiableAt ℝ P a) (small : Tendsto err atTop (𝓝 0))
    (support : ∀ b, ∀ᶠ L in atTop, p L a + (b-a) * m L ≤ p L b + err L) :
    Tendsto m atTop (𝓝 (deriv P a)) := by
  have sl (b : ℝ) : Tendsto (fun L => (p L b + err L - p L a)/(b-a))
      atTop (𝓝 (slope P a b)) := by
    rw [slope_def_field]
    simpa only [add_zero] using (((limit b).add small).sub (limit a)).div_const (b-a)
  have near := hd.hasDerivAt.tendsto_slope
  apply tendsto_order.mpr
  constructor
  · intro c hc
    have left := near.mono_left (nhdsLT_le_nhdsNE a)
    obtain ⟨b,lower,hb⟩ := ((left.eventually (lt_mem_nhds hc)).and self_mem_nhdsWithin).exists
    have neg : b-a < 0 := sub_neg.mpr hb
    filter_upwards [(sl b).eventually (lt_mem_nhds lower), support b] with L hl h
    exact lt_of_lt_of_le hl ((div_le_iff_of_neg neg).mpr (by linarith))
  intro c hc
  have right := near.mono_left (nhdsGT_le_nhdsNE a)
  obtain ⟨b,upper,hb⟩ := ((right.eventually (gt_mem_nhds hc)).and self_mem_nhdsWithin).exists
  have pos : 0 < b-a := sub_pos.mpr hb
  filter_upwards [(sl b).eventually (gt_mem_nhds upper), support b] with L hl h
  exact lt_of_le_of_lt ((le_div_iff₀ pos).mpr (by linarith)) hl

variable {d L : ℕ}

lemma exterior_diff (f : Site d → ℝ) (a b : ℝ) (η : Spins (Site d))
    (σ : Spins (Box d L)) :
    exteriorScore f L η b σ - exteriorScore f L η a σ = (b-a) * mag σ := by
  unfold exteriorScore score
  ring

lemma exterior_support (f : Site d → ℝ) (L : ℕ) {β : ℝ} (temp : 0 < β)
    (a b : ℝ) (η : Spins (Site d)) :
    exteriorPressure f β a η L + (b-a) * exteriorMean f β a η L ≤
      exteriorPressure f β b η L := by
  have h := Gibbs.support β (exteriorScore f L η a) (exteriorScore f L η b) temp
  simp_rw [exterior_diff, Gibbs.scale] at h
  unfold exteriorPressure exteriorMean
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

variable (d : ℕ) [NeZero d]

theorem spin_limit (s J β : ℝ) (hs : (d:ℝ) < s) (upper : s ≤ (d:ℝ)+1) (temp : 0 < β)
    (a : ℝ) (η : ℕ → Spins (Site d)) :
    Tendsto (fun L => exteriorMean (physical d s J) β a (η L) L)
      atTop (𝓝 (deriv (pressureLimit d s J β) a)) := by
  refine squeeze_slopes (fun b => exterior_converges d J hs temp b η)
    ((no_jump d s J β hs upper temp).2.1.differentiable one_ne_zero a)
    tendsto_const_nhds (fun b => Eventually.of_forall fun L => ?_)
  rw [add_zero]
  exact exterior_support _ _ temp _ _ _

omit [NeZero d] in
def spinDensity (σ : Spins (Box d L)) := mag σ / Fintype.card (Box d L)

theorem ground_spin_limit (s J : ℝ) (hs : (d:ℝ) < s) (upper : s ≤ (d:ℝ)+1)
    (a : ℝ) (η : ℕ → Spins (Site d)) (σ : ∀ L, Spins (Box d L))
    (near : Tendsto (fun L => exteriorGround (physical d s J) a (η L) L -
      exteriorScore (physical d s J) L (η L) a (σ L) / Fintype.card (Box d L)) atTop (𝓝 0)) :
    Tendsto (fun L => spinDensity d (σ L)) atTop (𝓝 (deriv (groundLimit d s J) a)) := by
  refine squeeze_slopes (fun b => exterior_ground_converges d J hs b η)
    ((ground_no_jump d s J hs upper).2.1.differentiable one_ne_zero a)
    near (fun b => Eventually.of_forall fun L => ?_)
  have h := le_sup' (exteriorScore (physical d s J) L (η L) b) (mem_univ (σ L))
  have h' : exteriorScore (physical d s J) L (η L) b (σ L) / Fintype.card (Box d L) ≤
      exteriorGround (physical d s J) b (η L) L := div_le_div_of_nonneg_right h (by positivity)
  have e := congrArg (fun v : ℝ => v / Fintype.card (Box d L))
    (exterior_diff (physical d s J) a b (η L) (σ L))
  rw [sub_div, mul_div_assoc] at e
  unfold spinDensity
  linarith

end Thermal.Grid
#print axioms Thermal.Grid.spin_limit
#print axioms Thermal.Grid.ground_spin_limit
