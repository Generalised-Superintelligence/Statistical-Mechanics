module

public import Thermal.Hulls
public import Mathlib.Data.Fintype.Powerset

/-!
# Gibbs weights on a gas of filled regions

The score is the logarithm of the unnormalized probability. The source
is a one-object score, including any interaction with fixed exterior
marks. Freezing an occupied object adds exactly one row of the pair
interaction to that source.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls
open scoped Classical
namespace Thermal.HullGas

variable {I Γ : Type*} (G : Model I Γ)

def total (z : Γ → ℝ) (A : Finset Γ) := ∑ g ∈ A, z g

def score (h : Γ → ℝ) (A : Finset Γ) :=
  ∑ g ∈ A, (G.cost g + h g + total (G.link g) A / 2)

def frozen (h : Γ → ℝ) (g : Γ) (k : Γ) := h k + G.link g k

def shift (h f : Γ → ℝ) (t : ℝ) (k : Γ) := h k + t * f k

theorem affine (h f : Γ → ℝ) (t : ℝ) (A : Finset Γ) :
    score G (shift h f t) A = score G h A + t * total f A := by
  simp only [score,total,mul_sum,← sum_add_distrib,shift]
  exact sum_congr rfl fun _ _ => by ring

theorem addition [DecidableEq Γ] (h : Γ → ℝ) {A : Finset Γ} {g : Γ} (a : g ∉ A) :
    score G h (insert g A) = G.cost g + h g + score G (frozen G h g) A := by
  simp only [score,total,sum_insert a,G.diagonal,zero_add]
  rw [add_assoc (G.cost g + h g),sum_div,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun k _ => by rw [G.symmetric k g]; unfold frozen; ring

variable [Fintype Γ]

def plans (D : Finset I) : Finset (Finset Γ) := univ.filter (G.legal D)

theorem mem {D : Finset I} {A : Finset Γ} : A ∈ plans G D ↔ G.legal D A := by
  simp [plans]

theorem empty (D : Finset I) : ∅ ∈ plans G D := by
  simp [mem, Model.legal]

instance nonempty (D : Finset I) : Nonempty ↥(plans G D) := ⟨⟨∅,empty G D⟩⟩

def Z (D : Finset I) (h : Γ → ℝ) :=
  ∑ A ∈ plans G D, exp (score G h A)

def prob (D : Finset I) (h : Γ → ℝ) (A : Finset Γ) :=
  exp (score G h A) / Z G D h

def expect (D : Finset I) (h : Γ → ℝ) (f : Finset Γ → ℝ) :=
  ∑ A ∈ plans G D, prob G D h A * f A

def avg (D : Finset I) (h z : Γ → ℝ) := expect G D h (total z)

def chance [DecidableEq Γ] (D : Finset I) (h : Γ → ℝ) (g : Γ) :=
  ∑ A ∈ (plans G D).filter (fun A => g ∈ A), prob G D h A

variable (D : Finset I) (h : Γ → ℝ)

theorem positive : 0 < Z G D h :=
  sum_pos (fun _ _ => exp_pos _) ⟨_,empty G D⟩

theorem live (A : Finset Γ) : 0 < prob G D h A := div_pos (exp_pos _) (positive ..)

theorem unit : ∑ A ∈ plans G D, prob G D h A = 1 := by
  simp only [prob,← sum_div]
  exact div_self (positive G D h).ne'

theorem nonneg [DecidableEq Γ] (g : Γ) : 0 ≤ chance G D h g :=
  sum_nonneg fun A _ => (live G D h A).le

theorem raw : Z G D h = Gibbs.Z 1 (fun A : ↥(plans G D) => score G h A) := by
  simp only [Gibbs.Z,one_mul,Z]
  exact (sum_attach (plans G D) (fun A => exp (score G h A))).symm

theorem physical (f : Finset Γ → ℝ) :
    expect G D h f =
      SourceTilt.mean (fun A : ↥(plans G D) => score G h A) (fun A => f A) := by
  simp only [SourceTilt.mean,Gibbs.avg,Gibbs.weight,one_mul,← raw]
  exact (sum_attach (plans G D) (fun A => prob G D h A * f A)).symm

end Thermal.HullGas
