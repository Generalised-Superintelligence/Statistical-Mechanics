module

public import Thermal.HullResponse

/-!
# Conditional means of functions of the full assembly

Read an arbitrary observable after the covering object is revealed.
The tilt is additive in the objects, but the observable need not be.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.FreezeHull
open Thermal.Occupancy
namespace Thermal.ObjectMean

variable {I Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq I]
variable (G : Model I Γ) (D : Finset I) (h : Γ → ℝ) (F : Finset Γ → ℝ)

def pin (g : Γ) :=
  HullGas.expect G (D \ G.fence g) (frozen G h g) (fun A => F (insert g A))

def vacant (i : I) := Z G (D.erase i) h / Z G D h

omit [DecidableEq Γ] in
theorem free (i : I) : 0 ≤ vacant G D h i := (div_pos (positive ..) (positive ..)).le

theorem occupied (i : I) : ∑ g ∈ choices G D i, chance G D h g ≤ 1 :=
  le_trans (le_add_of_nonneg_left (free G D h i)) (ratio G D h i).le

theorem probabilities (i : I) :
    vacant G D h i + (∑ g ∈ choices G D i, chance G D h g) = 1 := ratio ..

theorem split (i : I) :
    HullGas.expect G D h F = vacant G D h i * HullGas.expect G (D.erase i) h F +
      ∑ g ∈ choices G D i, chance G D h g * pin G D h F g := by
  rw [HullGas.expect,partition G D i]
  congr 1
  · rw [HullGas.expect,mul_sum]
    refine sum_congr rfl fun A _ => ?_
    have p := (positive G (D.erase i) h).ne'
    unfold vacant prob
    field_simp
  · exact sum_congr rfl fun g a => conditional h ((allowed G D i g).mp a).1 F

theorem erase (i : I) :
    HullGas.expect G D h F - HullGas.expect G (D.erase i) h F =
      ∑ g ∈ choices G D i, chance G D h g * (pin G D h F g - HullGas.expect G (D.erase i) h F) := by
  rw [split G D h F i]
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  have p := congrArg (fun x => x * HullGas.expect G (D.erase i) h F) (probabilities G D h i)
  rw [add_mul,one_mul] at p
  linarith only [p]

theorem centered (g : Γ) (c : ℝ) :
    ∑ A ∈ present G D g, prob G D h A * (F A - c) =
      chance G D h g * (pin G D h F g - c) := by
  by_cases w : G.body g ⊆ D
  · rw [conditional h w (fun A => F A - c)]
    simp only [pin,HullGas.expect,mul_sub,sum_sub_distrib,← sum_mul,unit,one_mul]
  · have v : present G D g = ∅ := eq_empty_iff_forall_notMem.mpr
      fun A e => w (((mem G).mp (mem_filter.mp e).1).1 g (mem_filter.mp e).2)
    rw [v,sum_empty,off _ _ _ w,zero_mul]

variable (f : Γ → ℝ)

def response :=
  ∑ g, f g * (chance G D h g * (pin G D h F g - HullGas.expect G D h F))

theorem identity :
    response G D h F f =
      SourceTilt.cov (fun A : ↥(plans G D) => score G h A) (fun A => total f A) (fun A => F A) := by
  have r (c : ℝ) : ∑ A ∈ plans G D, prob G D h A * (total f A * (F A - c)) =
      ∑ g, f g * (chance G D h g * (pin G D h F g - c)) := by
    simp only [← centered G D h F,present,sum_filter,mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun A _ => ?_
    simp only [mul_ite,mul_zero,← sum_filter]
    rw [show univ.filter (fun g => g ∈ A) = A by ext; simp]
    simp only [total,sum_mul,mul_sum]
    exact sum_congr rfl fun g _ => by ring
  rw [response,← r,SourceTilt.cov]
  have e : (∑ A ∈ plans G D, prob G D h A * (total f A * (F A - HullGas.expect G D h F))) =
      HullGas.expect G D h (fun A => total f A * F A) -
      HullGas.expect G D h (total f) * HullGas.expect G D h F := by
    simp only [HullGas.expect,mul_sub,sum_sub_distrib,mul_assoc,sum_mul]
  rw [e,physical,physical,physical]

theorem derivative (t : ℝ) :
    HasDerivAt (fun u => HullGas.expect G D (shift h f u) F)
      (response G D (shift h f t) F f) t := by
  have e (u) : (fun A : ↥(plans G D) => score G (shift h f u) A) =
      SourceTilt.tilt (fun A : ↥(plans G D) => score G h A) (fun A => total f A) u :=
    funext fun A => affine G h f u A
  rw [identity,e]
  simp only [physical,e]
  exact SourceTilt.response ..

theorem between :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, HullGas.expect G D (fun k => h k + f k) F - HullGas.expect G D h F =
      response G D (shift h f t) F f := by
  obtain ⟨t,ht,r⟩ := exists_hasDerivAt_eq_slope
    (fun u => HullGas.expect G D (shift h f u) F) (fun u => response G D (shift h f u) F f)
    zero_lt_one (continuous_iff_continuousAt.mpr
      (fun u => (derivative G D h F f u).continuousAt) |>.continuousOn)
    (fun u _ => derivative G D h F f u)
  have e : shift h f 0 = h := by ext; simp [shift]
  have b : shift h f 1 = fun k => h k + f k := by ext; simp [shift]
  exact ⟨t,ht,by simpa [e,b] using r.symm⟩

variable {G D f}

theorem bound {c R : I → ℝ} (u : HullResponse.dominated G D f c) (v : ∀ i, 0 ≤ c i)
    (m : ∀ i ∈ D, ∑ g ∈ choices G D i,
      chance G D h g * |pin G D h F g - HullGas.expect G D h F| ≤ R i) :
    |response G D h F f| ≤ ∑ i ∈ D, c i * R i := by
  unfold response
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_mul,abs_of_nonneg (nonneg ..)]
  refine (HullResponse.distribute u (fun g => chance G D h g * |pin G D h F g - HullGas.expect G D h F|)
    (fun _ => mul_nonneg (nonneg ..) (abs_nonneg _))
    (fun g b => by rw [off G D h b,zero_mul])).trans ?_
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (m i hi) (v i)

end Thermal.ObjectMean
