module

public import Thermal.HullGas

/-!
# Conditional law given one decorated hull

The replacement is bijective for every allowed hull, even if the
reduced region has holes. The conditional identity below is in
unnormalized form so it can be summed over mutually exclusive
objects without choosing any regular conditional distribution.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas
namespace Thermal.FreezeHull

variable {I Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq I]
variable {G : Model I Γ} {D : Finset I} {g : Γ} (h : Γ → ℝ)

def present (G : Model I Γ) (D : Finset I) (g : Γ) :=
  (plans G D).filter (fun A => g ∈ A)

theorem exchange (w : G.body g ⊆ D) (f : Finset Γ → ℝ) :
    ∑ A ∈ present G D g, f A =
      ∑ B ∈ plans G (D \ G.fence g), f (insert g B) := by
  symm
  refine sum_bij (fun B _ => insert g B) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro B b
    exact mem_filter.mpr ⟨(mem G).mpr (Model.put w ((mem G).mp b)),mem_insert_self ..⟩
  · intro A a B b e
    have u := Model.missing ((mem G).mp a)
    have v := Model.missing ((mem G).mp b)
    simpa [u,v] using congrArg (fun C : Finset Γ => C.erase g) e
  · intro A a
    obtain ⟨b,c⟩ := mem_filter.mp a
    exact ⟨A.erase g,(mem G).mpr (Model.remove ((mem G).mp b) c),insert_erase c⟩

def factor (G : Model I Γ) (D : Finset I) (h : Γ → ℝ) (g : Γ) :=
  exp (G.cost g + h g) * Z G (D \ G.fence g) (frozen G h g) / Z G D h

theorem point {B : Finset Γ} (b : B ∈ plans G (D \ G.fence g)) :
    prob G D h (insert g B) =
      factor G D h g * prob G (D \ G.fence g) (frozen G h g) B := by
  have v := (positive G (D \ G.fence g) (frozen G h g)).ne'
  rw [prob,addition G h (Model.missing ((mem G).mp b)),exp_add,prob,factor]
  field_simp

theorem weight (w : G.body g ⊆ D) : chance G D h g = factor G D h g := by
  change (∑ A ∈ present G D g, prob G D h A) = _
  rw [exchange w]
  calc
    _ = ∑ B ∈ plans G (D \ G.fence g),
        factor G D h g * prob G (D \ G.fence g) (frozen G h g) B :=
      sum_congr rfl fun _ b => point h b
    _ = _ := by rw [← mul_sum,unit,mul_one]

theorem conditional (w : G.body g ⊆ D) (f : Finset Γ → ℝ) :
    ∑ A ∈ present G D g, prob G D h A * f A =
      chance G D h g * HullGas.expect G (D \ G.fence g) (frozen G h g) (fun B => f (insert g B)) := by
  rw [exchange w,weight h w,HullGas.expect,mul_sum]
  exact sum_congr rfl fun _ b => by rw [point h b,mul_assoc]

def pinned (G : Model I Γ) (D : Finset I) (h z : Γ → ℝ) (g : Γ) :=
  z g + avg G (D \ G.fence g) (frozen G h g) z

theorem observation (z : Γ → ℝ) (c : ℝ) (G : Model I Γ) (D : Finset I) (g : Γ) :
    ∑ A ∈ present G D g, prob G D h A * (total z A - c) =
      chance G D h g * (pinned G D h z g - c) := by
  by_cases w : G.body g ⊆ D
  · rw [conditional h w (fun A => total z A - c)]
    have b : HullGas.expect G (D \ G.fence g) (frozen G h g) (fun B => total z (insert g B)-c) =
        pinned G D h z g - c := by
      let U := D \ G.fence g
      let k := frozen G h g
      have e : ∀ B ∈ plans G U, total z (insert g B)-c = total z B + (z g - c) :=
        fun B u => by rw [total,sum_insert (Model.missing ((mem G).mp u)),total]; ring
      unfold HullGas.expect
      calc
        _ = ∑ B ∈ plans G U, prob G U k B * (total z B + (z g - c)) :=
          sum_congr rfl fun B u => by dsimp only; rw [e B u]
        _ = _ := by
          simp only [mul_add,sum_add_distrib,← sum_mul, unit,one_mul]
          change avg G U k z + (z g - c) = z g + avg G U k z - c
          ring
    rw [b]
  · have v : present G D g = ∅ := eq_empty_iff_forall_notMem.mpr
      fun A e => w (((mem G).mp (mem_filter.mp e).1).1 g (mem_filter.mp e).2)
    change _ = (∑ A ∈ present G D g, prob G D h A) * _
    rw [v,sum_empty,sum_empty,zero_mul]

end Thermal.FreezeHull
