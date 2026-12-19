module

public import Dipolar.LocalizedEnergy
public import Dipolar.SpinWindow

/-!
# Bounded marks for the filtered dipolar interaction

The scalar channel reads one half of the cell mean. The remaining
channels see signed differences only in the four period directions.
Their size bound is intrinsic to the mark space, including marks
used as test arguments of an exterior field.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.SpectralLaw
open Dipolar.FilteredPairs (mean mean_bound step step_bound)
open Dipolar.PeriodPath Dipolar.DefectChannels
open Dipolar.SpinWindow Dipolar.LocalizedEnergy
open scoped Classical

namespace Dipolar.PeriodMark

structure Mark where
  scalar : ℝ
  diff : Site → ℝ
  size : |scalar| ≤ 1
  bound : ∀ u, |diff u| ≤ 2

instance : Zero Mark := ⟨⟨0,fun _ => 0,by norm_num,by intro; norm_num⟩⟩

theorem same {x y : Mark} (a : x.scalar = y.scalar) (b : x.diff = y.diff) : x = y := by
  cases x
  cases y
  congr

def read (n : ℕ) (x : Config) (i : Site) : Mark where
  scalar := mean (SpectralLaw.box n) x i / 2
  diff u := if Move (n+1) u then step u x i else 0
  size := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mean_bound (SpectralLaw.box n) x i]
  bound u := by split; exact step_bound ..; norm_num

theorem value (n : ℕ) (x : Config) (i : Site) :
    (read n x i).scalar = mean (SpectralLaw.box n) x i / 2 := rfl

theorem jump {n : ℕ} (x : Config) (i u : Site) (h : Move (n+1) u) :
    (read n x i).diff u = step u x i := by simp [read,h]

theorem absent {n : ℕ} {x : Config} {i : Site} (u : DefectChannels.zero (SpectralLaw.box n) (n+1) x i) :
    read n x i = 0 := by
  refine same (by simp [read,u.1]; rfl) ?_
  funext a
  change (if Move (n+1) a then step a x i else 0) = 0
  split
  · exact u.2 _ ‹_›
  · rfl

theorem move_mem {n : ℕ} {a : Site} (u : Move (n+1) a) : a ∈ stencil n := by
  rcases u with rfl|rfl|rfl|rfl <;> simp [stencil]

theorem local_read {n : ℕ} {x y : Config} {i j : Site}
    (h : ∀ a ∈ stencil n, x (a+i) = y (a+j)) : read n x i = read n y j := by
  have z (a : Site) (u : a ∈ stencil n) : spin (i+a) x = spin (j+a) y := by
    rw [add_comm i,add_comm j]
    simp [spin,h _ u]
  have q := z 0 (by simp [stencil])
  rw [add_zero,add_zero] at q
  apply same
  · rw [value,value,mean,mean]
    exact congrArg (fun v : ℝ => v/(SpectralLaw.box n).card/2)
      (sum_congr rfl fun a e => z a (mem_union_left _ e))
  · funext a
    by_cases e : Move (n+1) a
    · rw [jump _ _ _ e,jump _ _ _ e,step,step,z a (move_mem e),q]
    simp [read,e]

def patch {d : ℕ} (a : Cell d) : Config := fun i =>
  if h : i ∈ square d then a ⟨i,h⟩ else false

def mark (n : ℕ) {d : ℕ} (_ : Site) (a : Cell d) := read n (patch a) 0

theorem actual {n d : ℕ} (t : stencil n ⊆ square d) (x : Config) (i : Site) :
    mark n i (lift d x i) = read n x i := by
  exact local_read (fun a h => by simp [patch,lift,t h])

theorem vanish {n d : ℕ} (t : stencil n ⊆ square d) {x : Config} (i : Site)
    (h : clean (SpectralLaw.box n) (n+1) x) : mark n i (lift d x i) = 0 :=
  (actual t x i).trans (absent (h i))

end Dipolar.PeriodMark
