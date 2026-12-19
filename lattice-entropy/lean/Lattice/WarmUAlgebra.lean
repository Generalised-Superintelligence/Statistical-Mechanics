module

public import Lattice.WarmU
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite linear combinations and measurability of the two-point functional
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Polynomial
open scoped Classical
namespace Lattice.WarmU

theorem integrand_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ) :
    integrand (fun t => ∑ i ∈ s, f i t) a b =
      fun t => ∑ i ∈ s, integrand (f i) a b t := by
  induction s using Finset.induction_on with
  | empty =>
    funext t
    simp [integrand]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi,integrand_add,ih]

theorem U_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (integrand (f i) a b) volume 0 1) :
    U (fun t => ∑ i ∈ s, f i t) a b = ∑ i ∈ s, U (f i) a b := by
  rw [U,integrand_sum,intervalIntegral.integral_finsetSum h]
  rfl

theorem polynomial (p : ℝ[X]) (a b : ℝ) :
    U p.eval a b = ∑ n ∈ p.support, p.coeff n * U (fun t => t^n) a b := by
  have e : p.eval = fun t => ∑ n ∈ p.support, p.coeff n * t^n := by
    funext t
    rw [Polynomial.eval_eq_sum,Polynomial.sum_def]
  rw [e,U_finsetSum]
  · exact Finset.sum_congr rfl fun n _ => U_const_mul (p.coeff n) _ a b
  · intro n _
    rw [integrand_mul]
    exact (power_integrable n a b).const_mul _

theorem U_congr {f g : ℝ → ℝ} {u v : ℝ} (h : EqOn f g (Icc u v))
    {a b : ℝ} (ha : a ∈ Icc u v) (hb : b ∈ Icc u v) :
    U f a b = U g a b := by
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  unfold integrand
  rw [h ha,h hb,h (blend_mem ha hb (Ioo_subset_Icc_self ht))]

theorem measurable_integrand {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun q : (ℝ × ℝ) × ℝ => integrand f q.1.1 q.1.2 q.2) := by
  unfold integrand
  have hblend : Measurable (fun q : (ℝ × ℝ) × ℝ => blend q.1.1 q.1.2 q.2) := by
    unfold blend; fun_prop
  exact (((hf.comp hblend).sub
    ((measurable_const.sub measurable_snd).mul (hf.comp (measurable_fst.comp measurable_fst)))).sub
      (measurable_snd.mul (hf.comp (measurable_snd.comp measurable_fst)))).div
    (measurable_snd.mul (measurable_const.sub measurable_snd))

theorem measurable_U {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun q : ℝ×ℝ => U f q.1 q.2) := by
  have e : (fun q : ℝ×ℝ => U f q.1 q.2) =
      fun q => ∫ t in Ioc (0:ℝ) 1, integrand f q.1 q.2 t := by
    funext q
    exact intervalIntegral.integral_of_le zero_le_one
  rw [e]
  exact (measurable_integrand hf).stronglyMeasurable.integral_prod_right'.measurable

def clip (u v x : ℝ) := min v (max u x)

theorem clip_mem {u v : ℝ} (h : u ≤ v) (x : ℝ) : clip u v x ∈ Icc u v :=
  ⟨le_min h (le_max_left _ _),min_le_left _ _⟩

theorem clip_eq {u v x : ℝ} (hx : x ∈ Icc u v) : clip u v x = x := by
  rw [clip,max_eq_right hx.1,min_eq_right hx.2]

theorem clipped_continuous {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hf : ContinuousOn f (Icc u v)) : Continuous (fun x => f (clip u v x)) := by
  rw [← continuousOn_univ]
  exact hf.comp (continuous_const.min (continuous_const.max continuous_id)).continuousOn
    (fun x _ => clip_mem huv x)

theorem measurable_pair {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ} {u v : ℝ}
    (huv : u ≤ v) (hf : ContinuousOn f (Icc u v)) {a b : Ω → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (ra : ∀ x, a x ∈ Icc u v) (rb : ∀ x, b x ∈ Icc u v) :
    Measurable (fun x => U f (a x) (b x)) := by
  let g := fun t => f (clip u v t)
  have h : (fun x => U f (a x) (b x)) = fun x => U g (a x) (b x) := by
    funext x
    exact U_congr (fun t ht => by dsimp [g]; rw [clip_eq ht]) (ra x) (rb x)
  rw [h]
  have mg : Measurable g := (clipped_continuous huv hf).measurable
  change Measurable ((fun q : ℝ×ℝ => U g q.1 q.2) ∘ fun x => (a x,b x))
  exact (measurable_U mg).comp (ha.prodMk hb)

end Lattice.WarmU
#print axioms Lattice.WarmU.polynomial
#print axioms Lattice.WarmU.measurable_pair
