module

public import Dipolar.SpectralGap
public import Dipolar.SiteEnergy

/-!
# Stationary Ising laws on the square lattice

All spins, including those on a single line, are read from one random
configuration in the product space. Coordinates are indexed by pairs
of integers. A shift by a sends the spin at a to the origin.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter
open Dipolar.PlaneKernel Dipolar.SpectralDensity
namespace Dipolar.Stationary

abbrev Config := Site → Bool

def shift (a : Site) : Config ≃ᵐ Config where
  toFun x b := x (b+a)
  invFun x b := x (b-a)
  left_inv x := by ext b; simp
  right_inv x := by ext b; simp
  measurable_toFun := Measurable.of_eval fun _ => measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun _ => measurable_pi_apply _

def Invariant (μ : Measure Config) := ∀ a : Site, MeasurePreserving (shift a) μ μ
def bit (x : Config) := x 0
def spin (a : Site) (x : Config) : ℝ := if x a then 1 else -1
def pair (μ : Measure Config) (a : Site) := ∫ x, spin 0 x * spin a x ∂μ
def magnetization (μ : Measure Config) := ∫ x, spin 0 x ∂μ

theorem shift_apply (a b : Site) (x : Config) : shift a x b = x (b+a) := rfl

theorem shift_zero (x : Config) : shift 0 x = x := by ext b; simp [shift_apply]

theorem shift_neg (a : Site) : shift (-a) = (shift a).symm := by
  ext x b
  change x (b + -a) = x (b-a)
  rw [sub_eq_add_neg]

theorem shift_add (a b : Site) (x : Config) : shift a (shift b x) = shift (a+b) x := by
  ext i; simp [shift_apply,add_assoc]

theorem iterate (a : Site) (n : ℕ) (x : Config) : (⇑(shift a))^[n] x = shift (n • a) x := by
  induction n with
  | zero => simp [shift_zero]
  | succ n ih => rw [Function.iterate_succ_apply',ih,shift_add,succ_nsmul,add_comm a]

theorem bit_meas : Measurable bit := measurable_pi_apply _

theorem cast_bit (x : Config) : SpinEnergy.spin bit x = spin 0 x := rfl

theorem spin_shift (a b : Site) (x : Config) : spin b (shift a x) = spin (b+a) x := rfl

theorem spin_norm (a : Site) (x : Config) : ‖spin a x‖ = 1 := by
  unfold spin
  split <;> simp

theorem spin_sq (a : Site) (x : Config) : spin a x * spin a x = 1 := by
  unfold spin
  split <;> simp

theorem spin_meas (a : Site) : Measurable (spin a) :=
  Measurable.ite (measurableSet_eq_fun (measurable_pi_apply a) measurable_const)
    measurable_const measurable_const

variable {μ : Measure Config}

theorem spin_int [IsFiniteMeasure μ] (a : Site) : Integrable (spin a) μ :=
  (integrable_const (1:ℝ)).mono' (spin_meas a).aestronglyMeasurable
    (Eventually.of_forall fun x => (spin_norm a x).le)

theorem pair_int [IsFiniteMeasure μ] (a b : Site) :
    Integrable (fun x => spin a x * spin b x) μ := by
  refine (integrable_const (1:ℝ)).mono' ((spin_meas a).mul (spin_meas b)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by rw [norm_mul,spin_norm,spin_norm,mul_one]

theorem translate (inv : Invariant μ) (a : Site) :
    (∫ x, spin a x ∂μ) = magnetization μ := by
  simpa only [spin_shift,zero_add,magnetization] using (inv a).integral_comp' (spin 0)

theorem centered (inv : Invariant μ) (a b : Site) :
    (∫ x, spin a x * spin b x ∂μ) = pair μ (b-a) := by
  simpa only [spin_shift,zero_add,sub_add_cancel,pair] using
    (inv a).integral_comp' (fun x => spin 0 x * spin (b-a) x)

theorem even (inv : Invariant μ) (a : Site) : pair μ (-a) = pair μ a := by
  rw [← zero_sub a,← centered inv]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

variable [IsProbabilityMeasure μ]

theorem normalized (μ : Measure Config) [IsProbabilityMeasure μ] : pair μ 0 = 1 := by
  simp [pair,spin_sq]

theorem positive (inv : Invariant μ) (B : Finset Site) (v : Site → ℝ) :
    0 ≤ ∑ i ∈ B, ∑ j ∈ B, pair μ (j-i) * (v j * v i) := by
  have i (a b : Site) :
      Integrable (fun x => spin a x * spin b x * (v b * v a)) μ :=
    (pair_int a b).mul_const _
  simp_rw [← centered inv,← integral_mul_const,← integral_finsetSum B (fun b _ => i _ b)]
  rw [← integral_finsetSum B (fun a _ => integrable_finsetSum _ (fun b _ => i a b))]
  refine integral_nonneg fun x => ?_
  have e (a b : Site) : spin a x * spin b x * (v b * v a) =
      spin a x * v a * (spin b x * v b) := by ring
  simp_rw [e,← Finset.mul_sum,← Finset.sum_mul]
  exact mul_self_nonneg _

theorem correlation (inv : Invariant μ) : Correlation (pair μ) :=
  ⟨normalized μ,even inv,positive inv⟩

theorem spectrum (inv : Invariant μ) : ∃ ν, SpectralLaw.Represents (pair μ) ν :=
  SpectralLaw.exists_law (correlation inv)

theorem line (μ : Measure Config) [IsProbabilityMeasure μ] (a : Site) (n : ℕ) :
    LineSeries.correlation (shift a) bit μ n = pair μ (n • a) - 1 := by
  simp only [LineSeries.correlation,LineSeries.centered,cast_bit,iterate,spin_shift,zero_add,
    integral_sub (pair_int _ _) (integrable_const _)]
  simp [pair]

end Dipolar.Stationary
