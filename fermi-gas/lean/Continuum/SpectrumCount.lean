module

public import Continuum.VarianceResolvent
public import Continuum.RankExpansion

/-!
# Weighted endpoint control for countable spectra with a possibly large kernel
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (price test)
open Continuum.LogResolvent (ell)
open Continuum.LevelCount (mark count)
namespace Continuum.SpectrumCount

abbrev domain := (volume : Measure ℝ).restrict (Ioo 0 1)

def density {ι : Type*} (e : ι → ℝ) (t : ℝ) : ℂ := count e t

variable {ι : Type*} {e : ι → ℝ} {q : ℝ}

theorem measurable (p : Summable e) : Measurable (count e) := by
  let _ := p.countable_support.to_subtype
  rw [show count e = fun t => ∑' i : Function.support e, mark (e i) t from
    funext (LevelCount.supported e)]
  exact Measurable.tsum (fun _ => measurable_const.indicator measurableSet_Ioo)

theorem density_measurable (p : Summable e) : Measurable (density e) :=
  Complex.continuous_ofReal.measurable.comp (measurable p)

theorem density_finite (p : Summable e) (v : ∀ i, 0 ≤ e i) :
    Integrable (density e) domain :=
  (LevelCount.integrable p v).ofReal.integrableOn

theorem expansion (p : Summable e) (t : ℝ) :
    HasSum (fun i : Function.support e => mark (e i) t) (count e t) := by
  rw [LevelCount.supported]
  apply Summable.hasSum
  suffices s : Summable (fun i => mark (e i) t) from s.subtype _
  by_cases k : 0 < t
  · refine (hasSum_sum_of_ne_finset_zero (s := LevelCount.above p k) ?_).summable
    intro i h
    exact indicator_of_notMem (show t ∉ Ioo 0 (e i) from fun l => h ((LevelCount.mem i).mpr l.2)) _
  simp [mark,show ∀ i, t ∉ Ioo 0 (e i) from fun i h => k h.1]

theorem full (p : Summable e) (v : ∀ i, 0 ≤ e i) (J : Set ℝ) :
    HasSum (fun i : Function.support e => ∫ t in J, mark (e i) t)
      (∫ t in J, count e t) := by
  let _ := p.countable_support.to_subtype
  refine hasSum_integral_of_dominated_convergence (fun i t => mark (e i) t)
    (fun i => (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable)
    (fun i => ae_of_all _ fun t => (Real.norm_of_nonneg
      (indicator_nonneg (fun _ _ => zero_le_one) _)).le)
    (ae_of_all _ fun t => (expansion p t).summable) ?_ (ae_of_all _ (expansion p))
  simp_rw [← LevelCount.supported]
  exact (LevelCount.integrable p v).integrableOn

theorem local_bound (p : Summable e) (v : ∀ i, 0 ≤ e i)
    (a : 0 < q) (b : q ≤ 1) (h : Summable fun i => e i^q)
    {l r : ℝ} (k : 0 < r) :
    (∫ t in Icc l (l+r), ‖density e t‖ ∂domain) ≤ (∑' i, e i^q)*r^(1-q) := by
  let J := Icc l (l+r) ∩ Ioo (0:ℝ) 1
  have u : (∫ t in Icc l (l+r), ‖density e t‖ ∂domain) = ∫ t in J, count e t := by
    simp only [domain,Measure.restrict_restrict measurableSet_Icc,density,Complex.norm_real,
      Real.norm_of_nonneg (LevelCount.nonneg ..),J]
  rw [u,← (full p v J).tsum_eq,← tsum_subtype_eq_of_support_subset
    (s := Function.support e) (f := fun i => e i ^ q) (by
      intro i h' n
      exact h' (by change e i^q=0; rw [n,Real.zero_rpow a.ne'])),mul_comm,← tsum_mul_left]
  refine (full p v J).summable.tsum_le_tsum ?_ ((h.subtype _).mul_left _)
  intro i
  refine le_trans (b := min r (e i)) (le_min ?_ ?_) (LocalShift.capped (v i) k a b)
  · have g : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc l (l+r)) := integrableOn_const (by simp)
    have o : (∫ t in J, mark (e i) t) ≤ ∫ _ in J, (1:ℝ) := by
      have s : Integrable (mark (e i)) :=
        (integrableOn_const (s := Ioo 0 (e i)) (by simp)).integrable_indicator measurableSet_Ioo
      exact integral_mono s.integrableOn (g.mono_set inter_subset_left)
        (fun t => by simp [mark,indicator]; split <;> norm_num)
    refine o.trans ((setIntegral_mono_set (s:=J) g (ae_of_all _ fun _ => zero_le_one)
      (ae_of_all _ fun _ k => k.1)).trans ?_)
    rw [setIntegral_const,Real.volume_real_Icc,add_sub_cancel_left,max_eq_left k.le,
      smul_eq_mul,mul_one]
  · have s : Integrable (mark (e i)) :=
      (integrableOn_const (s := Ioo 0 (e i)) (by simp)).integrable_indicator measurableSet_Ioo
    exact (setIntegral_le_integral s (ae_of_all _ fun _ =>
      indicator_nonneg (fun _ _ => zero_le_one) _)).trans (LevelCount.piece (v i)).le

theorem tails (p : Summable e) (v : ∀ i, 0 ≤ e i) (a : 0 < q) (b : q ≤ 1)
    (h : Summable fun i => e i^q) :
    Tails domain (density e) q (∑' i, e i^q) := by
  refine ⟨ae_restrict_mem measurableSet_Ioo,density_measurable p,density_finite p v,?_,?_⟩
  · intro r k
    simpa only [zero_add] using local_bound p v a b h (l := 0) k.1
  intro r k
  simpa only [sub_add_cancel] using local_bound p v a b h (l := 1-r) k.1

def Light (e : ι → ℝ) : Prop := ∀ q : ℝ, 0 < q → Summable fun i => e i^q

theorem derivative (p : Summable e) (v : ∀ i, 0 ≤ e i) (a : Light e)
    {α : ℝ} (u : 0 < α) :
    Integrable (fun t => Complex.ofReal (deriv (Renyi.entropy α) t) * density e t)
      domain := by
  obtain ⟨δ,b,C,k⟩ := RenyiStrip.test u
  obtain ⟨q,l,r⟩ := exists_between (lt_min k.rate (zero_lt_one' ℝ))
  have x := r.trans_le (min_le_right ..)
  have j := tails p v (half_pos l) (by linarith : q/2 ≤ 1) (a _ (half_pos l))
  exact (ShiftIntegral.formula (EndpointShift.weighted j ⟨l,x⟩) k
    (r.trans_le (min_le_left ..))).1

end Continuum.SpectrumCount
