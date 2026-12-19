module

public import Continuum.ResolventPath
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Coercivity along positive contraction paths
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.SquareFTC (unit)
namespace Continuum.PencilBound

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {C : H →L[ℂ] H} {z : ℝ}

def lower (z : ℝ) := 1 + min 0 z

def Effect (A : H →L[ℂ] H) := ∀ x, quad A x ∈ Icc 0 (‖x‖^2)

omit [CompleteSpace H] in
theorem add (A B : H →L[ℂ] H) (x : H) : quad (A+B) x = quad A x + quad B x := by
  rw [quad,add_apply,inner_add_right,Complex.add_re]
  rfl

omit [CompleteSpace H] in
theorem scale (A : H →L[ℂ] H) (r : ℝ) (x : H) : quad (r • A) x = r * quad A x := by
  rw [quad,smul_apply,← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul]
  rfl

omit [CompleteSpace H] in
theorem identity (x : H) : quad (1 : H →L[ℂ] H) x = ‖x‖^2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

theorem positive (h : -1 < z) : 0 < lower z := by
  unfold lower
  have e : (-1:ℝ) < min 0 z := lt_min (by norm_num) h
  linarith

theorem scalar (z : ℝ) {x y : ℝ} (p : y ∈ Icc 0 x) :
    x * lower z ≤ x + z*y := by
  unfold lower
  rcases le_total 0 z with u|u
  · rw [min_eq_left u,add_zero,mul_one]
    exact le_add_of_nonneg_right (mul_nonneg u p.1)
  rw [min_eq_right u,mul_add,mul_one,mul_comm x]
  exact add_le_add_right (mul_le_mul_of_nonpos_left p.2 u) _

omit [CompleteSpace H] in
theorem form (p : Effect A) (x : H) (z : ℝ) :
    ‖x‖^2 * lower z ≤ ‖⟪(1+z • A) x,x⟫_ℂ‖ := by
  rw [norm_inner_symm]
  refine le_trans ?_ (Complex.re_le_norm _)
  change _ ≤ quad (1+z • A) x
  rw [add,scale,identity]
  exact scalar z (p x)

theorem invertible (p : Effect A) (h : -1 < z) : IsUnit (1+z • A) :=
  isUnit_of_forall_le_norm_inner_map _ (c := ⟨lower z,(positive h).le⟩) (positive h)
    (fun x => form p x z)

omit [CompleteSpace H] in
theorem path (p : Effect A) {t : ℝ} (h : t ∈ unit) : Effect (t • A) := by
  intro x
  rw [scale]
  exact ⟨mul_nonneg h.1 (p x).1,(mul_le_of_le_one_left (p x).1 h.2).trans (p x).2⟩

theorem triple (a : Spectrum A) (b : Spectrum B) (c : Spectrum C)
    (p : ∀ x, quad (A+(B+C)) x ≤ ‖x‖^2) {u v : ℝ} (hu : u ∈ unit) (hv : v ∈ unit) :
    Effect (u • A + (v • B+C)) := by
  intro x
  have r := p x
  rw [add,add] at r
  rw [add,add,scale,scale]
  exact ⟨add_nonneg (mul_nonneg hu.1 (a.nonneg x))
    (add_nonneg (mul_nonneg hv.1 (b.nonneg x)) (c.nonneg x)),
    (add_le_add (mul_le_of_le_one_left (a.nonneg x) hu.2)
      (add_le_add_left (mul_le_of_le_one_left (b.nonneg x) hv.2) _)).trans r⟩

theorem cube (a : Spectrum A) (b : Spectrum B) (c : Spectrum C)
    (p : ∀ x, quad (A+(B+C)) x ≤ ‖x‖^2) (h : -1 < z) :
    ∀ t ∈ unit, ∀ u ∈ unit, ∀ v ∈ unit,
      IsUnit (1+t • (u • (z • A)+(v • (z • B)+z • C))) := by
  intro t ht u hu v hv
  have k := invertible (path (triple a b c p hu hv) ht) h
  rwa [smul_comm z t,smul_add z,smul_add z,smul_comm z u,smul_comm z v] at k

end Continuum.PencilBound
