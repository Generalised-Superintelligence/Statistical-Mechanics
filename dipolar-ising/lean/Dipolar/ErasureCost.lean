module

public import Dipolar.LocalErasure
public import Thermal.Cavity

/-!
# Comparing the filled and erased hull

The retained objects inside the holes are integrated successively.
The competitor is the entire previous ensemble in the body. Its
partition sum enters only once. Equality of the pressures cancels
the bulk cost of changing the labels in the holes.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Thermal.Cavity

namespace Dipolar.ErasureCost

structure Hole (Λ : Type*) where
  label : Λ
  region : Finset Site

variable {Λ Γ Ω : Type*}

def area (j : Hole Λ) : ℝ := j.region.card
def edge (j : Hole Λ) : ℝ := perimeter j.region
def offset (a : Λ → ℝ) (q : Λ) (j : Hole Λ) := (a q - a j.label) * area j

def allowance (c d : ℝ) (F : Finset Site) := c*perimeter F + d*F.card

def cap (a : Λ → ℝ) (c d : ℝ) (j : Hole Λ) :=
  a j.label * area j + allowance c d j.region

theorem add (a : Λ → ℝ) (q : Λ) (c d : ℝ) (l : List (Hole Λ)) :
    (l.map (offset a q)).sum + (l.map (cap a c d)).sum =
      a q * (l.map area).sum + (c * (l.map edge).sum + d * (l.map area).sum) := by
  induction l with
  | nil => simp
  | cons j l h =>
    simp only [List.map_cons,List.sum_cons]
    rw [add_add_add_comm]
    rw [h]
    unfold offset cap area edge allowance
    ring

structure Plan (F : Finset Site) (l : List (Hole Λ)) (j C : ℝ) : Prop where
  nonempty : 1 ≤ j
  space : (l.map area).sum ≤ F.card
  boundary : (perimeter F:ℝ) + (l.map edge).sum ≤ C*j

variable {a : Λ → ℝ} {q : Λ} {C c d M τ B j : ℝ}
variable {F : Finset Site} {l : List (Hole Λ)}

theorem margin (z : 0 ≤ a q) (u : 0 ≤ c) (v : 0 ≤ d) (m : 0 ≤ M)
    (g : Plan F l j C) (e : d*F.card ≤ M) (p : τ + c*C + 2*M ≤ B) :
    -B*j + (l.map (offset a q)).sum + (l.map (cap a c d)).sum ≤
      -τ*j + (a q*F.card - allowance c d F) := by
  rw [add_assoc,add]
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_left g.space z,mul_le_mul_of_nonneg_left g.space v,
    mul_le_mul_of_nonneg_left g.boundary u,e,mul_le_mul_of_nonneg_right p
      (zero_le_one.trans g.nonempty),mul_le_mul_of_nonneg_left g.nonempty m]

variable [DecidableEq Γ] {z : Γ → ℝ} {A : Finset Γ} {g : Γ}
variable {R : Hole Λ → Table Ω → Prop}

theorem estimate (h : 0 ≤ a q) (u : 0 ≤ c) (v : 0 ≤ d) (m : 0 ≤ M)
    (b : Plan F l j C) (e : d*F.card ≤ M) (p : τ + c*C + 2*M ≤ B)
    (shell : z g ≤ -B*j + (l.map (offset a q)).sum)
    (s : peel R z g l A) (r : ∀ j ∈ l, ∀ U, R j U → logSum U ≤ cap a c d j)
    {x : ℝ} (f : a q*F.card - allowance c d F ≤ x) :
    mass A z ≤ exp (-τ*j)*exp x := by
  refine (integrate r s).trans ?_
  rw [← exp_add,exp_le_exp]
  exact (add_le_add shell le_rfl).trans ((margin h u v m b e p).trans (add_le_add le_rfl f))

end Dipolar.ErasureCost
