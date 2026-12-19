module

public import Dipolar.WideProfile

/-!
# Error intervals for the scaled profiles

The short-jump error is absolute. The long-jump interval shrinks
linearly to zero with the distance s from the far end of the mesh.
-/

@[expose] public section
noncomputable section
open Dipolar.WideProfile Dipolar.WideScale Dipolar.RatioCheck

namespace Dipolar.ProfileBounds

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

variable {s : ℝ}

theorem short (a : 0 ≤ s) (l : s < 1) :
    (high:ℝ) * (F s - 13/10000) ≤ deficit s 0 ∧
    deficit s (1/20) ≤ (low:ℝ) * (F s + 13/10000) := by
  let t := s/(1-s)
  have g : 0 ≤ t := div_nonneg a (by linarith)
  have h := variable_at a l
  have z : Holds t 0 0 := by simpa using! nat t 0
  have r : Holds t 20 20 := by simpa using! nat t 20
  have p : Holds t 100000 100000 := by simpa using! nat t 100000
  have e : Holds t 130 130 := by simpa using! nat t 130
  have j := short_eval h z a l le_rfl (by norm_num)
  have k := short_eval h (r.inv (by norm_num)) a l (by norm_num) (by norm_num)
  have c := ((nat t high).mul ((h.eval f).sub e)).le (p.mul j) g (n:=100) (by decide +kernel)
  have d := (p.mul k).le ((nat t low).mul ((h.eval f).add e)) g (n:=100) (by decide +kernel)
  rw [one_div]
  unfold F
  exact ⟨by linarith only [c],by linarith only [d]⟩

theorem long (a : 0 ≤ s) (l : s < 1) :
    (high:ℝ) * (B s - s/2500) ≤ WideProfile.long s ∧
    WideProfile.long s ≤ (low:ℝ) * (B s + s/2500) := by
  let t := s/(1-s)
  have g : 0 ≤ t := div_nonneg a (by linarith)
  have h := variable_at a l
  have p : Holds t 100000 100000 := by simpa using! nat t 100000
  have e : Holds t 40 40 := by simpa using! nat t 40
  have j := p.mul (long_eval h a l)
  have c := ((nat t high).mul ((h.eval b).sub (e.mul h))).le j g (n:=130) (by decide +kernel)
  have d := j.le ((nat t low).mul ((h.eval b).add (e.mul h))) g (n:=130) (by decide +kernel)
  unfold B
  exact ⟨by linarith only [c],by linarith only [d]⟩

theorem size (a : 0 ≤ s) (l : s < 1) :
    1/5 ≤ F s ∧ F s ≤ 3/2 ∧ 0 ≤ B s ∧ B s ≤ 1001/1000*s := by
  let t := s/(1-s)
  have g : 0 ≤ t := div_nonneg a (by linarith)
  have h := variable_at a l
  have c := (nat t 20000).le (h.eval f) g (n:=10) (by decide +kernel)
  have d := (h.eval f).le (nat t 150000) g (n:=10) (by decide +kernel)
  have e := (h.eval b).result g (n:=10) (by decide +kernel)
  have i := (h.eval b).le ((nat t 100100).mul h) g (n:=10) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at c d i
  unfold F B
  exact ⟨by linarith only [c],by linarith only [d],by linarith only [e],by linarith only [i]⟩

end Dipolar.ProfileBounds
