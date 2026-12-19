module

public import Lattice.RationalSampling
public import Lattice.WaveFrequency

/-!
# A regular dispersion that detects a prescribed lattice translation
-/

@[expose] public section
noncomputable section
open Set MeasureTheory UnitAddTorus Real
open scoped Classical ContDiff Lattice.Symbol Lattice.Angular
open Lattice.Symbol (coeff filled)
open Lattice.Angular (wrap)
open Lattice.LevelChart (lift)
open Lattice.CoolCriterion (kernel)
namespace Lattice.CosineProbe

variable {d : Type*} [Fintype d] {h : d → ℤ}

/-- A band with a single pair of opposite hopping vectors. -/
def energy (h : d → ℤ) (t : UnitAddTorus d) := -(mFourier (-h) t).re

def phase (h : d → ℤ) : (d → ℝ) →L[ℝ] ℝ :=
  ∑ j, (2*π*((-h) j:ℝ)) • ContinuousLinearMap.proj j

theorem formula (h : d → ℤ) :
    lift (energy h) = fun z => -Real.cos (phase h z) := by
  ext z
  change -(mFourier (-h) (wrap z)).re = _
  rw [WaveFrequency.angle,mul_comm,Complex.exp_ofReal_mul_I_re]
  simp [phase]

theorem smooth (h : d → ℤ) : ContDiff ℝ ∞ (lift (energy h)) := by
  rw [formula]
  exact (phase h).contDiff.cos.neg

theorem step (n : h ≠ 0) : ∃ v, phase h v ≠ 0 := by
  obtain ⟨i,k⟩ := Function.ne_iff.mp n
  change h i ≠ 0 at k
  refine ⟨Pi.single i 1,?_⟩
  simp [phase,Pi.single_apply,k,Real.pi_ne_zero]

theorem level (n : h ≠ 0) : ∃ t, energy h t = 0 := by
  obtain ⟨v,u⟩ := step n
  let z := (π/2 / phase h v) • v
  refine ⟨wrap z,?_⟩
  change lift (energy h) z = 0
  have t : phase h z = π/2 := by
    unfold z
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ u]
  rw [formula]
  change -Real.cos (phase h z) = 0
  rw [t,Real.cos_pi_div_two,neg_zero]

theorem regular (n : h ≠ 0) : SlabResponse.Regular (energy h) 0 := by
  intro x zero
  change lift (energy h) x = 0 at zero
  rw [formula] at zero ⊢
  have p : Real.sin (phase h x) ≠ 0 := by
    intro t
    have z := Real.sin_sq_add_cos_sq (phase h x)
    rw [neg_eq_zero] at zero
    norm_num [zero,t] at z
  obtain ⟨v,u⟩ := step n
  have q : phase h ≠ 0 := fun e => u (by rw [e];rfl)
  have deriv := ((phase h).hasFDerivAt (x := x)).cos.neg
  change fderiv ℝ (-(fun y => Real.cos (phase h y))) x ≠ 0
  rw [deriv.fderiv]
  exact neg_ne_zero.mpr (smul_ne_zero (neg_ne_zero.mpr p) q)

/-- Its occupied projector has positive real Fourier coefficient at h.
The integrand is the positive part of a cosine. -/
theorem sees (h : d → ℤ) : kernel (energy h) h ≠ 0 := by
  let A := Cooling.seaSet (energy h) 0
  let B (t : UnitAddTorus d) := max (mFourier (-h) t).re 0
  have c : Continuous B := by unfold B; fun_prop
  have m := Cooling.sea_meas (WarmMoment.measurable_of_smooth (smooth h)) 0
  have int : Integrable (fun t => mFourier (-h) t • (filled A t:ℂ)) := by
    have i : Integrable (mFourier (-h)) (volume : Measure (UnitAddTorus d)) :=
      (mFourier (-h)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine (i.indicator m).congr (ae_of_all _ fun t => ?_)
    change A.indicator (mFourier (-h)) t = mFourier (-h) t • (filled A t:ℂ)
    by_cases y : t ∈ A <;> simp [filled,indicator,y]
  have z : B (wrap 0) ≠ 0 := by
    simp [B,WaveFrequency.angle]
  have pos : 0 < ∫ t, B t :=
    c.integral_pos_of_hasCompactSupport_nonneg_ne_zero (HasCompactSupport.of_compactSpace _)
      (fun _ => le_max_right _ _) z
  have eq : (kernel (energy h) h).re = ∫ t, B t := by
    refine (integral_re int).symm.trans ?_
    apply integral_congr_ae
    apply ae_of_all
    intro t
    change (mFourier (-h) t • (filled A t:ℂ)).re = B t
    have iff : t ∈ A ↔ 0 < (mFourier (-h) t).re := neg_lt_zero
    by_cases y : t ∈ A
    · simp [B,filled,y,max_eq_left (iff.mp y).le]
    · simp [B,filled,y,max_eq_right (not_lt.mp (mt iff.mpr y))]
  intro no
  rw [← eq,no,Complex.zero_re] at pos
  exact (lt_irrefl _ pos)

#print axioms regular
#print axioms sees

end Lattice.CosineProbe
