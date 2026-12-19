module

public import Thermal.Occupancy

/-!
# Linear response in a finite gas

The derivative of an additive observable under a change of source is
a sum over single occupied objects. The difference multiplying each
occupation probability is measured on a strictly smaller domain.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.FreezeHull
namespace Thermal.HullResponse

variable {I Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq I]
variable (G : Model I Γ) (D : Finset I) (h f z : Γ → ℝ)

def response :=
  ∑ g, f g * (chance G D h g * (pinned G D h z g - avg G D h z))

theorem identity :
    response G D h f z =
    SourceTilt.cov (fun A : ↥(plans G D) => score G h A)
      (fun A => total f A) (fun A => total z A) := by
  rw [response,← Occupancy.weighted,SourceTilt.cov]
  have e : (∑ A ∈ plans G D, prob G D h A * (total f A * (total z A - avg G D h z))) =
      HullGas.expect G D h (fun A => total f A * total z A) -
      HullGas.expect G D h (total f) * avg G D h z := by
    simp only [HullGas.expect,mul_sub,sum_sub_distrib,mul_assoc,sum_mul]
  rw [e,avg,physical,physical,physical]

theorem derivative (t : ℝ) :
    HasDerivAt (fun u => avg G D (shift h f u) z) (response G D (shift h f t) f z) t := by
  have e (u) : (fun A : ↥(plans G D) => score G (shift h f u) A) =
      SourceTilt.tilt (fun A : ↥(plans G D) => score G h A) (fun A => total f A) u :=
    funext fun A => affine G h f u A
  rw [identity,e]
  simp only [avg,physical,e]
  exact SourceTilt.response ..

theorem between :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, avg G D (fun k => h k + f k) z - avg G D h z =
      response G D (shift h f t) f z := by
  obtain ⟨t,ht,r⟩ := exists_hasDerivAt_eq_slope
    (fun u => avg G D (shift h f u) z) (fun u => response G D (shift h f u) f z)
    zero_lt_one (continuous_iff_continuousAt.mpr
      (fun u => (derivative G D h f z u).continuousAt) |>.continuousOn)
    (fun u _ => derivative G D h f z u)
  have e : shift h f 0 = h := by ext; simp [shift]
  have b : shift h f 1 = fun k => h k + f k := by ext; simp [shift]
  exact ⟨t,ht,by simpa [e,b] using r.symm⟩

variable {G D f}

def dominated (G : Model I Γ) (D : Finset I) (f : Γ → ℝ) (c : I → ℝ) :=
  ∀ g, G.body g ⊆ D → |f g| ≤ ∑ i ∈ G.body g, c i

omit [DecidableEq Γ] in
theorem distribute {c : I → ℝ} (u : dominated G D f c) (w : Γ → ℝ) (nn : ∀ g, 0 ≤ w g)
    (support : ∀ g, ¬G.body g ⊆ D → w g = 0) :
    ∑ g, |f g| * w g ≤ ∑ i ∈ D, c i * ∑ g ∈ Occupancy.choices G D i, w g := by
  simp only [Occupancy.choices,sum_filter,mul_sum]
  rw [sum_comm (s := D)]
  apply sum_le_sum
  intro g _
  by_cases b : G.body g ⊆ D
  · have e : D.filter (fun i => i ∈ G.body g) = G.body g := by
      ext i; exact mem_filter.trans ⟨And.right,fun h => ⟨b h,h⟩⟩
    simp only [b,true_and,mul_ite,mul_zero,← sum_filter,e,← sum_mul]
    exact mul_le_mul_of_nonneg_right (u g b) (nn g)
  · simp [b,support g b]

theorem bound {c : I → ℝ} {R : ℝ} (u : dominated G D f c) (v : ∀ i, 0 ≤ c i)
    (m : ∀ i ∈ D, ∑ g ∈ Occupancy.choices G D i,
      chance G D h g * |pinned G D h z g - avg G D h z| ≤ R) :
    |response G D h f z| ≤ R * ∑ i ∈ D, c i := by
  unfold response
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_mul,abs_of_nonneg (nonneg ..)]
  refine (distribute u (fun g => chance G D h g * |pinned G D h z g - avg G D h z|)
    (fun _ => mul_nonneg (nonneg ..) (abs_nonneg _))
    (fun g b => by rw [Occupancy.off G D h b,zero_mul])).trans ?_
  rw [mul_comm R,sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (m i hi) (v i)

end Thermal.HullResponse
