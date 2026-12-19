module

public import Lattice.CoolSample

/-!
# A finite-size criterion for the low-temperature limit of a boundary coefficient
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace Lattice.CoolLimit

variable {C δ n K p L T t₀ a b : ℝ} {f m : ℝ → ℝ}

/-- At fixed L the last term disappears; then the first disappears
as L grows. There is no interchange of unbounded integrals. -/
def Match (m f : ℝ → ℝ) (C δ K n p t₀ : ℝ) :=
  ∀ T ∈ Ioc (0:ℝ) t₀, ∀ L : ℝ, 1 ≤ L → |m L-f T| ≤ C/L^δ+K*L^n*T^p

theorem tends (hp : 0 < p) (K : ℝ) :
    Tendsto (fun t : ℝ => K*t^p) (𝓝[>] 0) (𝓝 0) := by
  have j := Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  simpa only [Real.zero_rpow hp.ne',mul_zero] using
    ((j.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).const_mul K)

theorem sizes (hδ : 0 < δ) (C : ℝ) :
    Tendsto (fun L : ℝ => C/L^δ) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hδ)

theorem interval (u : 0 < t₀) : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) t₀ := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds u)] with t ht i
  exact ⟨ht,le_of_lt i⟩

theorem limit (h : Match m f C δ K n p t₀) (hδ : 0 < δ) (hp : 0 < p) (u : 0 < t₀) :
    ∃ b, Tendsto f (𝓝[>] 0) (𝓝 b) := by
  apply CompleteSpace.complete
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hε
  obtain ⟨L,hl,v⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((sizes hδ C).eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))).exists
  change C/L^δ < ε/4 at v
  refine ⟨{y | |m L-y| < ε/2},?_,?_⟩
  · apply Filter.mem_map.mpr
    filter_upwards [interval u,(tends hp (K*L^n)).eventually
      (gt_mem_nhds (show 0 < ε/4 by positivity))] with t ht w
    change K*L^n*t^p < ε/4 at w
    exact (h t ht L hl).trans_lt (by linarith)
  · intro x hx y hy
    rw [Real.dist_eq]
    change |m L-x| < ε/2 at hx
    change |m L-y| < ε/2 at hy
    exact (abs_sub_le _ (m L) _).trans_lt (by rw [abs_sub_comm x];linarith)

theorem endpoint (h : Match m f C δ K n p t₀)
    (hp : 0 < p) (u : 0 < t₀) (hb : Tendsto f (𝓝[>] 0) (𝓝 b)) (hl : 1 ≤ L) :
    |m L-b| ≤ C/L^δ := by
  have j := (tends hp (K*L^n)).const_add (C/L^δ)
  rw [add_zero] at j
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hb).abs) j
    ((interval u).mono (fun t ht => h t ht L hl))

theorem rate (h : Match m f C δ K n p t₀)
    (hp : 0 < p) (u : 0 < t₀) (hb : Tendsto f (𝓝[>] 0) (𝓝 b))
    (ht : T ∈ Ioc (0:ℝ) t₀) (hl : 1 ≤ L) :
    |f T-b| ≤ 2*C/L^δ + K*L^n*T^p := by
  refine (abs_sub_le _ (m L) _).trans ?_
  rw [abs_sub_comm (f T)]
  exact (add_le_add (h T ht L hl) (endpoint h hp u hb hl)).trans_eq (by ring)

#print axioms limit
#print axioms rate

theorem balance (hT : 0 < T) (hn : 0 < n) (hδ : 0 < δ)
    (C K : ℝ) :
    2*C/(T^(-(p/(n+δ))))^δ + K*(T^(-(p/(n+δ))))^n*T^p =
      (2*C+K)*T^(p/(n+δ)*δ) := by
  have v : 0 < n+δ := by positivity
  have e : -(p/(n+δ))*n+p = p/(n+δ)*δ := by field_simp;ring
  rw [← Real.rpow_mul hT.le,← Real.rpow_mul hT.le,
    mul_assoc K,← Real.rpow_add hT,e,neg_mul,Real.rpow_neg hT.le,div_inv_eq_mul,add_mul]

theorem power (h : Match m f C δ K n p t₀) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (hδ : 0 < δ) (hp : 0 < p) (hn : 0 < n) (u : 0 < t₀)
    (hb : Tendsto f (𝓝[>] 0) (𝓝 b)) :
    ∃ B ≥ 0, ∀ T ∈ Ioc (0:ℝ) t₀, |f T-b| ≤ B*T^(p/(n+δ)*δ) := by
  refine ⟨2*C+K+K*t₀^p,by positivity,?_⟩
  intro T ht
  have z := ht.1
  rcases le_total T 1 with h₁ | h₁
  · have l : 1 ≤ T^(-(p/(n+δ))) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge z h₁
        (show -(p/(n+δ)) ≤ 0 by exact neg_nonpos.mpr (by positivity))
    exact (rate h hp u hb ht l).trans ((balance z hn hδ C K).le.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)))
  · have y := rate h hp u hb ht (le_refl 1)
    rw [Real.one_rpow,Real.one_rpow,div_one,mul_one] at y
    refine y.trans ((add_le_add (le_add_of_nonneg_right hk)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow z.le ht.2 hp.le) hk)).trans ?_)
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h₁ (by positivity))

#print axioms power

end Lattice.CoolLimit
