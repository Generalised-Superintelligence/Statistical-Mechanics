module

public import Lattice.CapFold
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The visible integer frequencies of a ball section generate the entire line
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Asymptotics Set
open scoped FourierTransform Real Classical
open Lattice.CapFold (cap fold)
namespace Lattice.CapFourier

variable {n : ℕ} {R x : ℝ}

def profile (n : ℕ) (R x : ℝ) : ℂ := cap n R x

theorem continuous (n : ℕ) (R : ℝ) : Continuous (profile n R) := by
  unfold profile cap
  fun_prop

theorem vanishes (p : 0 < n) (a : 0 < R) (x : ℝ) (h : x ∉ Icc (-R) R) : profile n R x = 0 := by
  have y : R^2 ≤ x^2 := by
    rcases not_and_or.mp (mt mem_Icc.mpr h) with v|v
    · nlinarith [lt_of_not_ge v]
    · nlinarith [lt_of_not_ge v]
  simp [profile,CapFold.outside p y]

theorem summable (p : 0 < n) (a : 0 < R) (x : ℝ) :
    Summable fun j : ℤ => profile n R (x+j) := by
  obtain ⟨S,k⟩ := CapFold.window R x
  apply summable_of_ne_finset_zero (s := S)
  intro j u
  have h : ¬(x+j+0)^2 ≤ R^2 := mt (k 0 (by norm_num) j) u
  exact vanishes p a _ (fun t => h (by rw [add_zero]; nlinarith [t.1,t.2]))

/-- If the surviving frequencies lie in a proper subgroup of the
integers, they have a common nonintegral period. -/
theorem shift (H : AddSubgroup ℤ) (bad : 1 ∉ H) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ j ∈ H, ∃ k : ℤ, s * j = k := by
  obtain ⟨q,h⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.mp inferInstance
  rw [← Int.zmultiples_natAbs] at h
  rw [← h] at bad ⊢
  have b : q.natAbs ≠ 1 := by
    intro t
    simp [t,Int.zmultiples_one] at bad
  by_cases z : q.natAbs = 0
  · refine ⟨1/2,by norm_num,by norm_num,?_⟩
    intro j u
    rw [Int.mem_zmultiples_iff,z,Nat.cast_zero,zero_dvd_iff] at u
    exact ⟨0,by simp [u]⟩
  have p : 1 < (q.natAbs:ℝ) := by exact_mod_cast (by omega : 1 < q.natAbs)
  refine ⟨(q.natAbs:ℝ)⁻¹,by positivity,inv_lt_one_of_one_lt₀ p,?_⟩
  intro j u
  obtain ⟨k,rfl⟩ := Int.mem_zmultiples_iff.mp u
  refine ⟨k,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,inv_mul_cancel_left₀ (zero_lt_one.trans p).ne']

theorem translate {f : ℝ → ℂ} (s r : ℝ) :
    𝓕 (fun x => f (x+s)) r = 𝐞 (s*r) • 𝓕 f r := by
  rw [Real.fourier_real_eq,Real.fourier_real_eq]
  exact congrFun (Fourier.fourierIntegral_comp_add_right 𝐞 volume f s) r

theorem difference {f : ℝ → ℂ} (i : Integrable f) {s : ℝ} {j : ℤ}
    (agree : 𝓕 f j ≠ 0 → ∃ k : ℤ, s * j = k) :
    𝓕 (fun x => f (x+s) - f x) j = 0 := by
  have conv {g : ℝ → ℂ} (u : Integrable g) :
      Integrable (fun x : ℝ => 𝐞 (-(x*j)) • g x) := by
    simpa only [Real.inner_apply,mul_comm] using
      (Real.fourierIntegral_convergent_iff (j:ℝ)).mpr u
  rw [Real.fourier_real_eq]
  simp_rw [smul_sub]
  rw [integral_sub (conv (i.comp_add_right s)) (conv i),
    ← Real.fourier_real_eq,← Real.fourier_real_eq,translate]
  by_cases z : 𝓕 f j = 0
  · simp [z]
  obtain ⟨k,v⟩ := agree z
  have e : (𝐞 (k:ℝ) : ℂ) = 1 := by
    rw [Real.fourierChar_apply,Complex.exp_eq_one_iff]
    exact ⟨k,by push_cast; ring⟩
  rw [v,Circle.smul_def,e,one_smul,sub_self]

#print axioms shift
#print axioms difference

/-- Apply Poisson summation only to the translation difference. Its
transform is zero at all integers, so no decay estimate on the
transform of the section itself is needed. -/
theorem period (p : 0 < n) (a : 0 < R) {s : ℝ} (l : 0 < s) (u : s < 1)
    (agree : ∀ j : ℤ, 𝓕 (profile n R) j ≠ 0 → ∃ k : ℤ, s * j = k)
    (x : ℝ) : fold n R (x+s) = fold n R x := by
  let f := profile n R
  let g := fun y => f (y+s) - f y
  have c := continuous n R
  have i : Integrable f := c.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc (vanishes p a))
  have z (j : ℤ) : 𝓕 g j = 0 := difference i (agree j)
  have d : Continuous g := by unfold g f; fun_prop
  have decay : g =O[cocompact ℝ] (fun y : ℝ => |y| ^ (-(2:ℝ))) := by
    refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [(isCompact_Icc (a := -R-1) (b := R)).compl_mem_cocompact] with y h
    have v : y ∉ Icc (-R-1) R := h
    have v₁ : y+s ∉ Icc (-R) R := fun w => v ⟨by linarith [w.1],by linarith [w.2]⟩
    have v₂ : y ∉ Icc (-R) R := fun w => v ⟨by linarith [w.1],w.2⟩
    simp [g,f,vanishes p a _ v₁,vanishes p a _ v₂]
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable d
    (by norm_num : (1:ℝ)<2) decay (by simp [z]) x
  simp only [z,zero_mul,tsum_zero] at h
  have k : Summable fun j : ℤ => f (x+j+s) := by
    simpa only [add_right_comm x s] using summable p a (x+s)
  unfold g at h
  rw [k.tsum_sub (summable p a x),sub_eq_zero] at h
  apply Complex.ofReal_injective
  simpa only [fold,Complex.ofReal_tsum,add_right_comm x s,profile,f] using h

/-- Vanishing at individual frequencies is allowed. The nonzero ones
cannot all belong to a proper additive subgroup of the integers. -/
theorem generate (p : 0 < n) (a : 0 < R) (H : AddSubgroup ℤ)
    (incl : ∀ j : ℤ, 𝓕 (profile n R) j ≠ 0 → j ∈ H) : 1 ∈ H := by
  by_contra bad
  obtain ⟨s,l,u,h⟩ := shift H bad
  exact CapFold.no_period p a l u (period p a l u (fun j z => h j (incl _ z)))

#print axioms generate

end Lattice.CapFourier
