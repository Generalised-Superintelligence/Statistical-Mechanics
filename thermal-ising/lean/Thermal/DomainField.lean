module

public import Thermal.HullTilt

/-!
# Restriction of a source to allowed objects

Scores on objects that cannot fit in the domain never enter the
partition function or the mean of an additive observable.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas
namespace Thermal.DomainField

variable {I Γ : Type*} {G : Model I Γ} {D : Finset I} {A : Finset Γ}
variable {h k : Γ → ℝ}

def agrees (G : Model I Γ) (D : Finset I) (h k : Γ → ℝ) :=
  ∀ g, G.body g ⊆ D → h g = k g

theorem total_eq (e : agrees G D h k) (l : G.legal D A) : total h A = total k A :=
  sum_congr rfl fun g b => e g (l.1 g b)

theorem score_eq (e : agrees G D h k) (l : G.legal D A) : score G h A = score G k A :=
  sum_congr rfl fun g b => by rw [e g (l.1 g b)]

variable [Fintype Γ]

theorem partition (e : agrees G D h k) : Z G D h = Z G D k :=
  sum_congr rfl fun A m => by rw [score_eq e ((mem G).mp m)]

theorem gain (e : agrees G D h k) : avg G D h h = avg G D k k := by
  unfold avg HullGas.expect
  refine sum_congr rfl fun A m => ?_
  have q := (mem G).mp m
  rw [prob,prob,partition e,score_eq e q,total_eq e q]

end Thermal.DomainField
