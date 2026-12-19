module

public import Lattice.HilbertToll
public import Lattice.FlowEstimate

/-!
# Linear evolution in the Hilbert–Schmidt bound
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap
open scoped Classical ComplexConjugate InnerProductSpace
open NormedSpace (exp)
open Lattice.HilbertToll (batch Batch Bound)
open Lattice.FlowConjugate
namespace Lattice.HilbertFlow

universe v
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : H →L[ℂ] H} {a b c : ℝ} {ι : Type v} [Fintype ι]

section
omit [CompleteSpace H]

theorem batch_bound (A : H →L[ℂ] H) (x : ι → H) :
    ‖batch A x‖ ≤ ‖WithLp.toLp 2 x‖ * ‖A‖ := by
  rw [mul_comm]
  have u := HilbertToll.batch_mul (1 : H →L[ℂ] H) A x
  rw [mul_one] at u
  exact u

def evaluation (x : ι → H) : (H →L[ℂ] H) →L[ℝ] Batch ι H :=
  ({ toFun := fun A => batch A x
     map_add' := by intro A B; rfl
     map_smul' := by intro t A; rfl } : (H →L[ℂ] H) →ₗ[ℝ] Batch ι H).mkContinuous
    ‖WithLp.toLp 2 x‖ (fun A => batch_bound A x)

theorem gronwall {R L E : ℝ → H →L[ℂ] H} {t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (zero : R 0 = 0)
    (der : ∀ u : ℝ, HasDerivAt R (L u * R u + E u) u)
    (l : ∀ u : ℝ, |u| ≤ |t| → ‖L u‖ ≤ a) (e : ∀ u : ℝ, |u| ≤ |t| → Bound (E u) b) :
    Bound (R t) (|t| * Real.exp (a*|t|) * b) := by
  refine ⟨by positivity,fun x hx => ?_⟩
  have d (u : ℝ) : HasDerivAt (fun s => evaluation x (R s))
      (evaluation x (L u * R u + E u)) u :=
    (evaluation x).hasFDerivAt.comp_hasDerivAt u (der u)
  apply FlowEstimate.norm_bound ha hb (by rw [zero,map_zero]) d
  intro u hu
  rw [map_add]
  refine (norm_add_le ..).trans (add_le_add ?_ ((e u hu).2 x hx))
  exact (HilbertToll.batch_mul _ _ _).trans
    (mul_le_mul_of_nonneg_right (l u hu) (norm_nonneg _))

theorem variation {R E : ℝ → H →L[ℂ] H} {t : ℝ}
    (hb : 0 ≤ b) (der : ∀ u : ℝ, HasDerivAt R (E u) u)
    (e : ∀ u : ℝ, |u| ≤ |t| → Bound (E u) b) :
    Bound (R t-R 0) (|t| * b) := by
  have d (u : ℝ) : HasDerivAt (fun s => R s-R 0)
      (0*(R u-R 0)+E u) u := by simpa only [zero_mul,zero_add] using (der u).sub_const (R 0)
  have z : R 0 - R 0 = 0 := sub_self _
  simpa only [zero_mul,Real.exp_zero,mul_one] using
    (gronwall (L:=fun _ => 0) (R:=fun s => R s-R 0) (E:=E) (t:=t) le_rfl hb z d
      (fun _ _ => (norm_zero).le) e)
end

theorem transport_bound (X : H →L[ℂ] H) (hx : ∀ t : ℝ, ‖exp (t • X)‖ ≤ 1)
    (h : Bound A a) (t : ℝ) : Bound (transport X t A) a := by
  have u := HilbertToll.right (HilbertToll.left h (hx t)) (hx (-t))
  simpa only [transport,one_mul] using u

theorem transport_comm (X P : H →L[ℂ] H) (t : ℝ) :
    X*transport X t P-transport X t P*X = transport X t (X*P-P*X) := by
  rw [transport_sub,transport_mul,transport_mul,transport_fixed (Commute.refl X)]

theorem displacement (X P : H →L[ℂ] H) (hx : ∀ t : ℝ, ‖exp (t • X)‖ ≤ 1)
    (h : Bound (X*P-P*X) a) (t : ℝ) : Bound (transport X t P-P) (|t| * a) := by
  have d (s : ℝ) : HasDerivAt (fun u => transport X u P) (transport X s (X*P-P*X)) s :=
    by rw [← transport_comm];exact transport_hasDerivAt X P s
  simpa only [transport_zero] using variation (t:=t) h.1 d
    (fun u _ => transport_bound X hx h u)

#print axioms gronwall
#print axioms displacement

end Lattice.HilbertFlow
