module

public import Dipolar.OffsetMass

/-!
# Reflection and inverse temperature

The even envelope averages the two oriented prices. It has exactly
the same total mass as the original. We keep inverse temperature out
of both summability assumptions.
-/

@[expose] public section
noncomputable section
open Dipolar.PlaneKernel Dipolar.LatticeDecay Dipolar.BoundaryBudget
open Dipolar.FiniteFilter Dipolar.DefectCore

namespace Dipolar.HeatKernels

def reflect (v : Site → ℝ) (b : Site) := (v b + v (-b))/2
def atTemp (β : ℝ) (v : Site → ℝ) (b : Site) := β * v b

variable {f v : Site → ℝ} {β : ℝ}

theorem flip_scale (a : Site) : scale (-a) = scale a := by simp [scale,size]

theorem flip_half (a : Site) : HalfMoment.weight (-a) = HalfMoment.weight a := by
  simp [HalfMoment.weight,flip_scale]

theorem even_sum (e : ∀ a, f (-a) = f a) (s : Summable fun b => f b * v b) :
    Summable fun b => f b * reflect v b := by
  have w : Summable (fun b => f (-b) * v (-b)) := (Equiv.neg Site).summable_iff.mpr s
  simp only [e] at w
  exact ((s.add w).div_const 2).congr fun b => by dsimp [reflect]; ring

theorem same (u : Summable v) : mass (reflect v) = mass v := by
  have t : Summable (fun b => v (-b)) := (Equiv.neg Site).summable_iff.mpr u
  have m : (∑' b, v (-b)) = ∑' b, v b := (Equiv.neg Site).tsum_eq v
  unfold reflect
  rw [mass,tsum_div_const,u.tsum_add t,m,mass]
  ring

theorem nonneg (h : ∀ i, 0 ≤ v i) (a : Site) : 0 ≤ reflect v a :=
  div_nonneg (add_nonneg (h _) (h _)) (by norm_num)

theorem even (u : BoundaryBudget.Finite v) : BoundaryBudget.Finite (reflect v) :=
  ⟨nonneg u.nn,even_sum flip_half u.moment⟩

theorem scaling (s : Summable fun b => f b * v b) (β : ℝ) :
    Summable fun b => f b * atTemp β v b := by
  exact (s.mul_left β).congr fun b => by dsimp [atTemp]; ring

theorem finite (u : BoundaryBudget.Finite v) (h : 0 ≤ β) :
    BoundaryBudget.Finite (atTemp β v) :=
  ⟨fun _ => mul_nonneg h (u.nn _),scaling u.moment _⟩

theorem total (β : ℝ) (v : Site → ℝ) : mass (atTemp β v) = β*mass v :=
  tsum_mul_left

theorem full (β : ℝ) (v : Site → ℝ) : first (atTemp β v) = β*first v := by
  simp only [first,atTemp,mul_left_comm (scale _) β,tsum_mul_left]

theorem half (β : ℝ) (v : Site → ℝ) :
    BoundaryBudget.half (atTemp β v) = β*BoundaryBudget.half v := by
  simp only [BoundaryBudget.half,atTemp,mul_left_comm (HalfMoment.weight _) β,tsum_mul_left]

theorem combine (β : ℝ) (v w : Site → ℝ) :
    atTemp β v + atTemp β w = atTemp β (v+w) := by
  ext; simp [atTemp,mul_add]

end Dipolar.HeatKernels
