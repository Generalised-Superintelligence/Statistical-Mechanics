module

public import Lattice.PropagationFourier
public import Lattice.WarmSmooth

/-!
# Rapid uniform truncation of a smooth dispersion
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace ContinuousLinearMap UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp
open Lattice.Symbol Lattice.LatticeFourier
open Lattice.CropBox (Grid)
open Lattice.RationalDegree (Band)
open Lattice.Propagation
open Lattice.PropagationFourier
open scoped ContDiff Lattice.Symbol
open Lattice.Atoms (vec)
namespace Lattice.PropagationSmooth

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

def envelope (a : UnitAddTorus d → ℝ) (k : ℕ) (h : Grid d) :=
  (1+‖vec h‖)^k * ‖coeff a h‖

theorem envelope_nn (a : UnitAddTorus d → ℝ) (k : ℕ) (h : Grid d) :
    0 ≤ envelope a k h := by unfold envelope; positivity

theorem moment (ha : Occupation a) (hs : ContDiff ℝ ∞ (a ∘ Angular.wrap)) (k : ℕ) :
    Summable (envelope a k) := by
  obtain ⟨C,hc,b⟩ := WarmMoment.rapid_decay ha hs (2*Fintype.card d+k)
  refine ((ColdCutoff.product_summable (d:=d)).mul_left C).of_nonneg_of_le
    (envelope_nn a k) (fun h => ?_)
  let X := 1+‖vec h‖
  have xp : 0 < X := by unfold X; positivity
  calc
    _ ≤ X^k*(C*(X⁻¹)^(2*Fintype.card d+k)) :=
      mul_le_mul_of_nonneg_left (b h) (by positivity)
    _ = C*(X^(-(2*(Fintype.card d:ℝ)))) := by
      rw [Real.rpow_neg xp.le,show (2*(Fintype.card d:ℝ)) = ((2*Fintype.card d:ℕ):ℝ) by
        push_cast;rfl,Real.rpow_natCast,pow_add,inv_pow,inv_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (ColdCutoff.product_bound h) hc

def cube (d : Type*) [Fintype d] (n : ℕ) :=
  Fintype.piFinset (fun _ : d => Finset.Icc (-(n:ℤ)) (n:ℤ))

theorem mem_cube {n : ℕ} {h : Grid d} : h ∈ cube d n ↔ ∀ j, |h j| ≤ (n:ℤ) := by
  simp [cube,Fintype.mem_piFinset,abs_le]

theorem beyond {n : ℕ} {h : Grid d} (hn : h ∉ cube d n) : (n:ℝ) ≤ 1+‖vec h‖ := by
  rw [mem_cube] at hn
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  have p : (n:ℝ) < |(h j:ℝ)| := by exact_mod_cast hj
  linarith [ColdCutoff.coordinate_norm h j]

theorem tail {k n : ℕ} (s : Summable (envelope a k)) (t : UnitAddTorus d)
    (h : HasSum (fun i => coeff a i * mFourier i t) (a t:ℂ)) :
    |a t-partialSum a (cube d n) t| * (n:ℝ)^k ≤ ∑' i, envelope a k i := by
  let f := fun i => coeff a i * mFourier i t
  let S := cube d n
  have l : Tendsto (fun U : Finset (Grid d) => (∑ i ∈ U, f i).re) atTop (𝓝 (a t)) :=
    Complex.continuous_re.continuousAt.tendsto.comp h
  apply le_of_tendsto (((l.sub_const (partialSum a S t)).abs).mul_const ((n:ℝ)^k))
  filter_upwards [eventually_ge_atTop S] with U hU
  change |(∑ i ∈ U, f i).re-(∑ i ∈ S, f i).re| * (n:ℝ)^k ≤ _
  rw [← Complex.sub_re,← Finset.sum_sdiff_eq_sub hU]
  calc
    _ ≤ (∑ i ∈ U \ S, ‖f i‖)*(n:ℝ)^k :=
      mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (norm_sum_le ..)) (by positivity)
    _ ≤ ∑ i ∈ U \ S, envelope a k i := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_comm,envelope,show ‖f i‖ = _ from norm_mul _ _]
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (beyond (Finset.mem_sdiff.mp hi).2) _)
        (mul_le_of_le_one_right (norm_nonneg _) (ColdMean.fourier_norm_point i t))
        (by positivity) (by positivity)
    _ ≤ _ := s.sum_le_tsum _ (fun _ _ => envelope_nn ..)

theorem truncation (ha : Occupation a) (hs : ContDiff ℝ ∞ (a ∘ Angular.wrap)) (k : ℕ) :
    ∃ C ≥ 0, ∀ n : ℕ, 1 ≤ n → ∀ᵐ t, |a t-partialSum a (cube d n) t| ≤ C/(n:ℝ)^k := by
  have hc := moment ha hs 0
  have h : Summable (fun i => ‖coeff a i‖) := by
    simpa only [show envelope a 0 = (fun i => ‖coeff a i‖) by funext i; simp [envelope]] using hc
  have s := moment ha hs k
  refine ⟨∑' i, envelope a k i,tsum_nonneg (envelope_nn a k),fun n hn => ?_⟩
  filter_upwards [ColdMean.fourier_series_ae ha h] with t ht
  exact (le_div_iff₀ (by positivity)).mpr (tail s t ht)

#print axioms truncation

/-- Arbitrarily fast approximation by real finite-range dispersions. -/
theorem dispersion (hs : ContDiff ℝ ∞ (a ∘ Angular.wrap)) (k : ℕ) :
    ∃ C ≥ 0, ∀ n : ℕ, 1 ≤ n → ∃ b : UnitAddTorus d → ℝ,
      Continuous b ∧ Narrow (fun t => (b t:ℂ)) n ∧
      ∀ᵐ t, |a t-b t| ≤ C/(n:ℝ)^k := by
  have h := WarmSmooth.continuous hs
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  let M := max 1 B
  have mp : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let u := fun t => (a t+M)/(2*M)
  have hu : Occupation u := by
    refine ⟨(h.measurable.add measurable_const).div_const _,?_⟩
    intro t
    have ht : |a t| ≤ M := (hB t (Set.mem_univ _)).trans (le_max_right ..)
    obtain ⟨l,v⟩ := abs_le.mp ht
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
  have us : ContDiff ℝ ∞ (u ∘ Angular.wrap) :=
    (hs.add contDiff_const).div_const _
  obtain ⟨C,hC,f⟩ := truncation hu us k
  refine ⟨2*M*C,by positivity,fun n hn => ?_⟩
  let v := partialSum u (cube d n)
  have hv : Narrow (fun t => (v t:ℂ)) n :=
    partial_narrow u _ (fun _ hi => mem_cube.mp hi)
  refine ⟨fun t => 2*M*v t-M,(continuous_const.mul (partial_continuous u _)).sub
    continuous_const,?_,?_⟩
  · simp only [Complex.ofReal_add,Complex.ofReal_mul,sub_eq_add_neg]
    exact Propagation.add (scaled hv _) (mon (scalar _) (Nat.zero_le n))
  filter_upwards [f n hn] with t ht
  have eq : a t-(2*M*v t-M) = 2*M*(u t-v t) := by
    unfold u
    field_simp
    ring
  rw [eq,abs_mul,abs_of_pos (by positivity : 0 < 2*M),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

#print axioms dispersion

end Lattice.PropagationSmooth
