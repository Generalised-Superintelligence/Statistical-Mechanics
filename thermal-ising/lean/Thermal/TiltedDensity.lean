module

public import Thermal.TiltedBudget

/-!
# Joint price of window errors and loss of exchange signal

A positive fraction of the energy is reserved for failed windows.
The exchange term has its physical sign. Its mean is taken under the
true infinite-volume Gibbs law, without a restricted pressure.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
open Thermal.Specification Thermal.SquareSignal Thermal.Pure Thermal.Periodic
open Thermal.Patterns Thermal.PeriodicDefects Thermal.WindowTest Thermal.DefectBound
open Thermal.ExchangeError Thermal.CodedPressure Thermal.BulkDensity Thermal.TiltedBudget

namespace Thermal.TiltedDensity

def response (μ : Law Plane) := ∫ x, signal x 0 ∂(μ : Measure State)

variable {P : State → Prop} {A B S : Finset Plane} {J K β κ u : ℝ} {n : ℕ}
variable {q : State} {μ : Law Plane}

theorem signal_mean (inv : Invariant μ) (i : Plane) :
    (∫ x, signal x i ∂(μ : Measure State)) = response μ := by
  have e (x : State) : signal (move x i) 0 = signal x i := by
    simp only [signal,Cuts.pair,Cuts.sign,move,zero_add,sub_add_eq_add_sub]
  have a := integral_map (inv i).measurable.aemeasurable
    (continuous_signal 0).aestronglyMeasurable (μ := (μ : Measure State))
  simp only [(inv i).map_eq,e] at a
  exact a.symm

theorem field_mean (inv : Invariant μ) (A : Finset Plane) :
    (∫ x, field A x ∂(μ : Measure State)) = A.card * response μ := by
  unfold field
  rw [integral_finsetSum A (f := fun i x => signal x i)
    (fun i _ => (continuous_signal i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  simp only [signal_mean inv,sum_const,nsmul_eq_mul]

theorem number_mean (inv : Invariant μ) (P : State → Prop) (B S : Finset Plane) :
    (∫ x, number P S B x ∂(μ : Measure State)) = B.card * chance μ P S 0 := by
  unfold number
  rw [integral_finsetSum B (fun i _ =>
    (WindowTest.continuous P S i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  simp only [PeriodicDefects.expectation,PeriodicDefects.uniform inv,sum_const,nsmul_eq_mul]

theorem score_mean (inv : Invariant μ) (P : State → Prop) (S A B : Finset Plane)
    (u J K : ℝ) (q : State) :
    (∫ x, score P S A B u J K q x ∂(μ : Measure State)) =
    u * (B.card * chance μ P S 0) + (K-J) * (field A q - A.card * response μ) := by
  have a := (continuous_number P S B).integrable_of_hasCompactSupport
    (μ := (μ : Measure State)) (HasCompactSupport.of_compactSpace _)
  have b := (continuous_field A).integrable_of_hasCompactSupport
    (μ := (μ : Measure State)) (HasCompactSupport.of_compactSpace _)
  have d : Integrable (fun x => (K-J) * (field A q - field A x)) (μ : Measure State) :=
    ((integrable_const _).sub b).const_mul (K-J)
  unfold TiltedBudget.score
  rw [integral_add (a.const_mul u) d,
    integral_const_mul,integral_const_mul,number_mean inv,
    integral_sub (integrable_const (field A q)) b,integral_const,probReal_univ,one_smul,field_mean inv]

theorem boundary_limit (J K : ℝ) :
    Tendsto (fun L => boundary J K (ExchangeBox.cube 2 L) / volume L) atTop (𝓝 0) := by
  have a (R : ℝ) : Tendsto (fun L => BlockSupport.leak (dipolar R) (ExchangeBox.cube 2 L) /
      volume L) atTop (𝓝 0) :=
    ExchangeBox.leak_limit (s := 3) (by norm_num : ((2:ℕ):ℝ)<3) R
  simpa only [boundary,mul_div_assoc,add_div,add_zero,mul_zero] using
    ((a J).add (a K)).const_mul 3

theorem estimate (temp : 0 < β) (p : 0 < n) (hq : P q)
    (periodic : ∀ r, P r → Repeats n r) (cost : Pays J P (enlarge n S) κ)
    (lo : 0 ≤ u) (hi : u ≤ κ) (law : IsGibbs (dipolar K) β μ) (inv : Invariant μ) :
    u * chance μ P S 0 + (K-J) * (ExchangeBox.average (signal q) n - response μ) ≤
      rate β (κ-u) := by
  obtain ⟨m,c⟩ := cover S
  let r := fun j : ℕ => j * n - 2*m
  have a (j : ℕ) : j ≤ j*n := Nat.le_mul_of_pos_right j p
  have tr : Tendsto r atTop atTop := by
    apply tendsto_atTop.2
    intro l
    filter_upwards [eventually_ge_atTop (l+2*m)] with j e
    unfold r
    have := a j
    omega
  have t : Tendsto (fun j : ℕ => j*n) atTop atTop := tendsto_atTop_mono a tendsto_id
  let b := chance μ P S 0
  have l := (((fraction m).comp tr).const_mul (u*b)).add
    (((period_limit (repeats_signal (periodic q hq))).sub_const (response μ)).const_mul (K-J))
  have s := ((boundary_limit J K).comp t).add_const (rate β (κ-u))
  rw [mul_one] at l
  rw [zero_add] at s
  apply le_of_tendsto_of_tendsto l s
  filter_upwards [eventually_ge_atTop (2*m),eventually_gt_atTop 0] with j hj hp
  have e : side (r j) m = j*n := Nat.sub_add_cancel (hj.trans (a j))
  have v := TiltedBudget.gibbs temp p hq periodic cost lo hi (c (r j)) law
  rw [e,score_mean inv,inner_size,outer_size] at v
  have pos : 0 < volume (j*n) := by rw [vol]; positivity
  simp only [Function.comp_apply,e]
  have mean : ExchangeBox.average (signal q) (j*n) =
      field (ExchangeBox.cube 2 (j*n)) q / volume (j*n) := by
    rw [ExchangeBox.average,field,ExchangeBox.sum_cube]; rfl
  rw [mean]
  unfold b
  field_simp
  linarith only [v]

end Thermal.TiltedDensity
