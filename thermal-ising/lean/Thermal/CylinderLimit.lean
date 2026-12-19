module

public import Thermal.WeakLimit
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Weak limits from local readings

The local means embed the compact space of spin laws in a product
of lines. Thus pointwise convergence of the local readings suffices,
even along a continuously varying parameter.
-/

@[expose] public section
noncomputable section
open Filter Topology Finset MeasureTheory Thermal.Specification Thermal.Pure Thermal.Mixing
namespace Thermal.CylinderLimit

variable {I : Type} [Countable I] [DecidableEq I]

def readings (μ : Law I) (f : {f : Test I // ∃ S, LocalOn S f}) := means μ f.val

theorem embedding : IsEmbedding (readings (I := I)) := by
  have c : Continuous (readings (I := I)) :=
    continuous_pi fun f => continuous_mean f.val.continuous
  refine (c.isClosedEmbedding ?_).isEmbedding
  intro μ ν d
  apply means_injective
  funext f
  exact tendsto_nhds_unique ((restrict_limit μ f).congr fun S =>
    congrFun d ⟨restrictTest S f,S,local_restrict S f⟩) (restrict_limit ν f)

variable {α : Type*} {l : Filter α} {m : α → Law I} {μ : Law I}

theorem weak (a : ∀ (S : Finset I) (g : Test I), LocalOn S g →
    Tendsto (fun i => means (m i) g) l (𝓝 (means μ g))) : Tendsto m l (𝓝 μ) := by
  rw [embedding.tendsto_nhds_iff,tendsto_pi_nhds]
  rintro ⟨g,S,p⟩
  exact a S g p

omit [DecidableEq I] in
def frozen (q : Config I) : Law I := ⟨Measure.dirac q,inferInstance⟩

omit [DecidableEq I] in
theorem value (q : Config I) (f : Test I) : means (frozen q) f = f q := by
  change (∫ x, f x ∂Measure.dirac q) = f q
  rw [integral_dirac]

omit [Countable I] [DecidableEq I] in
theorem local_error {S : Finset I} {g : Test I} (u : LocalOn S g) (q x : Config I) :
    ‖g x - g q‖ ≤ 2*‖g‖ * ∑ i ∈ S, mismatch q i x := by
  have n (i : I) : 0 ≤ mismatch q i x := by unfold mismatch; split <;> norm_num
  by_cases p : ∀ i ∈ S, x i = q i
  · rw [u x q p,sub_self,norm_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => n i)
  push Not at p
  obtain ⟨i,k,v⟩ := p
  have one : 1 ≤ ∑ j ∈ S, mismatch q j x := by
    simpa only [mismatch,ite_eq_right v] using
      (single_le_sum (f := fun i => mismatch q i x) (fun i _ => n i) k)
  exact (norm_sub_le ..).trans ((add_le_add (g.norm_coe_le_norm x)
    (g.norm_coe_le_norm q)).trans ((two_mul ‖g‖).symm.le.trans
    (le_mul_of_one_le_right (by positivity) one)))

omit [DecidableEq I] in
theorem estimate {S : Finset I} {g : Test I} (u : LocalOn S g)
    {q : Config I} {ε : ℝ} (p : ∀ i, errorAt q i μ ≤ ε) :
    ‖means μ g - g q‖ ≤ 2*‖g‖*(S.card*ε) := by
  let m := (μ : Measure (Config I))
  have b (i : I) : Integrable (mismatch q i) m :=
    (continuous_mismatch q i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have d : (∫ _ : Config I, g q ∂m) = g q := by simp [m]
  rw [means,← d,← integral_sub (integrable_test μ g) (integrable_const _)]
  refine (norm_integral_le_integral_norm _).trans (le_trans (integral_mono
    ((integrable_test μ g).sub (integrable_const _)).norm
    ((integrable_finsetSum _ (fun i _ => b i)).const_mul (2*‖g‖)) (local_error u q)) ?_)
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => b i)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [sum_const,nsmul_eq_mul,errorAt,m] using! (sum_le_sum (s := S) fun i _ => p i)

theorem freeze {q : Config I} {ε : α → ℝ} (d : Tendsto ε l (𝓝 0))
    (b : ∀ᶠ j in l, ∀ i, errorAt q i (m j) ≤ ε j) : Tendsto m l (𝓝 (frozen q)) := by
  apply weak
  intro S g u
  rw [value]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have r : Tendsto (fun j => 2*‖g‖*(S.card*ε j)) l (𝓝 0) := by
    simpa only [mul_zero] using (d.const_mul (S.card:ℝ)).const_mul (2*‖g‖)
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (b.mono fun _ h => estimate u h) r

end Thermal.CylinderLimit
