module

public import Dipolar.CheckerGeometry

/-!
# Reading the width of a two-sided line at its origin

The phase index is the number of sites since the start of the run.
Moving one step farther back lands on the preceding wall. This fixes
the width even when the origin itself is next to a wall.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Set
open Dipolar.Orbit Dipolar.UniformRun Dipolar.LineLaw Dipolar.WallAverage
open Dipolar.SpinEnergy Dipolar.SiteEnergy
namespace Dipolar.OrbitWidth

variable {Ω : Type*} [MeasurableSpace Ω] {T : Ω ≃ᵐ Ω} {s : Ω → Bool} {x : Ω}
  {k : ℕ} {p : 0 < k} {y : Phase k}

theorem periodic (u : x ∈ orbit T s p y) : atOrigin T s x = k := by
  have a := u (y.1.val+1)
  have inv : LeftInverse (⇑(shift p).symm) (⇑(shift p)) := (shift p).symm_apply_apply
  have e := inv.iterate (y.1.val+1) (last p,!y.2)
  rw [from_last p _ _ y.1.isLt,Bool.not_not] at e
  rw [show (⇑(shift p).symm)^[y.1.val+1] y = (last p,!y.2) from e] at a
  have w := delay a
  have z : k - ((last p).val + 1) = 0 := by change k - (k-1+1) = 0; omega
  rw [z,iterate_zero_apply] at w
  have l : LeftInverse (⇑T) (⇑T.symm) := T.apply_symm_apply
  have r : T.symm x ∈ runSites T (wall T s) (k-1) := by
    refine mem_iUnion.mpr ⟨⟨y.1.val,by omega⟩,_,gap a w,?_⟩
    change (⇑T)^[y.1.val] ((⇑T.symm)^[y.1.val+1] x) = T.symm x
    rw [iterate_succ_apply,l.iterate _ _]
  rw [atOrigin,siteLength_on_runSites T.injective r,Nat.sub_add_cancel p]

theorem constant (u : frozen T s x) : atOrigin T s x = 0 := by
  have n : ¬∃ j, T.symm x ∈ runSites T (wall T s) j := by
    rintro ⟨j,hj⟩
    obtain ⟨i,a,ha,e⟩ := mem_iUnion.mp hj
    have v : LeftInverse (⇑T.symm) (⇑T) := T.symm_apply_apply
    have r : (⇑T.symm)^[i.val+1] x = a := by
      rw [iterate_succ_apply,← e,v.iterate _ _]
    have w : s a ≠ s (T a) := ha.1
    rw [← r,(u _).2,iterate_succ_apply',T.apply_symm_apply,(u _).2] at w
    exact w rfl
  simp [atOrigin,siteLength,n]

open Dipolar.Stationary Dipolar.AxialSum Dipolar.CheckerGeometry Dipolar.SpectralGap

theorem full_trace (v : Bool) (x : Config) (m n : ℕ) :
    bit ((⇑(Stationary.shift (along v 1)))^[n] ((⇑(Stationary.shift (along v 1)).symm)^[m] x)) =
      x (along v ((n:ℤ)-m)) := by
  rw [← Stationary.shift_neg,Stationary.iterate,Stationary.iterate,Stationary.shift_add,
    smul_neg,← along_nat,← along_nat]
  simp only [bit,shift_apply,zero_add]
  cases v <;> simp [along,sub_eq_add_neg,Prod.mk_add_mk]

theorem alternating_phase {v : Bool} {x : Config} (u : profile v x) :
    x ∈ orbit (Stationary.shift (along (!v) 1)) bit (show 0 < 1 by decide)
      (UniformRun.first (by decide),bit x) := by
  let p : 0 < (1:ℕ) := by decide
  let R := UniformRun.shift p
  let r := SpinEnergy.spin (Prod.snd : Phase 1 → Bool)
  have step (z : Phase 1) : r (R z) = -r z ∧ r (R.symm z) = -r z := by
    rcases z with ⟨i,b⟩
    have e : i.val = 0 := by omega
    cases b <;> norm_num [r,R,SpinEnergy.spin,UniformRun.shift,UniformRun.next,UniformRun.prev,e]
  have a (n : ℕ) (z : Phase 1) : r ((⇑R)^[n] z) = sign n * r z := by
    induction n with
    | zero => simp [sign_zero]
    | succ n h =>
      rw [iterate_succ_apply',(step _).1,h,Nat.cast_succ,PlaneEnergy.sign_add,sign_one]
      ring
  have b (n : ℕ) (z : Phase 1) : r ((⇑R.symm)^[n] z) = sign n * r z := by
    induction n with
    | zero => simp [sign_zero]
    | succ n h =>
      rw [iterate_succ_apply',(step _).2,h,Nat.cast_succ,PlaneEnergy.sign_add,sign_one]
      ring
  intro m n
  rw [full_trace]
  have h : Stationary.spin (along (!v) ((n:ℤ)-m)) x =
      r ((⇑R)^[n] ((⇑R.symm)^[m] (UniformRun.first p,bit x))) := by
    rw [a,b,transverse u,sub_eq_add_neg,PlaneEnergy.sign_add,sign_neg,mul_assoc]
    rfl
  change x _ = ((⇑R)^[n] ((⇑R.symm)^[m] (UniformRun.first p,bit x))).2
  have injective (i j : Bool) : (if i then (1:ℝ) else -1) = (if j then 1 else -1) → i = j := by
    cases i <;> cases j <;> norm_num
  exact injective _ _ h

end Dipolar.OrbitWidth
