module

public import Dipolar.CellPartition

/-!
# Observations on the zero-source spin table

The normalization and each unnormalized integral transport along
the same bijection. The catalogue can be larger than the domain.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.CellLabels Dipolar.CellScore Dipolar.CellTable
open Dipolar.OuterTile Thermal.Cavity
open Thermal.HullGas (plans)
open scoped Classical

namespace Dipolar.CellExpectation

variable {A Λ Ω W : Type} [Zero W] {M : CellLabels.System A Λ}
variable {q : Λ} {n : ℕ} {D Q : Finset Site}

def average (L : Table Ω) (f : Ω → ℝ) :=
  (∑ y ∈ L.states, Real.exp (L.score y)*f y) / mass L.states L.score

variable [Fintype A] (d : Code M Ω) (P : Weights M W)

omit [Fintype A] in
theorem collapse (L : Finset (Tile M q Q n)) (h : TileMap.fits L D) (i : Site)
    (f : A → ℝ) (u : f (M.pure q i) = 0) :
    f (TileMap.join L i) = ∑ g ∈ L, f (g.x i) := by
  by_cases e : ∃ g ∈ L, i ∈ box g
  · obtain ⟨g,b,p⟩ := e
    have t : TileMap.join L i = g.x i := GridAssembly.agree h.2 b p
    rw [t,sum_eq_single_of_mem g b]
    intro k a t
    have z : i ∉ box k := fun w => disjoint_left.mp (h.2 _ a _ b t).disjoint w p
    rw [k.valid.2.1 i z,u]
  · push Not at e
    have t : TileMap.join L i = M.pure q i := GridAssembly.empty e
    rw [t,u]
    exact (sum_eq_zero fun g v => by rw [g.valid.2.1 i (e g v),u]).symm

omit [Fintype A] in
theorem zero (q : Λ) (Q : Finset Site) (n : ℕ) :
    StaticField.score (CellGas.model P q Q n) (CellGas.mark P) 0 = 0 := by
  ext
  simp [StaticField.score]

theorem transport (w : D ⊆ Q) (q : Λ) (n : ℕ) (f : Ω → ℝ) :
    ∑ y ∈ (family d P n q D 0).states, Real.exp ((family d P n q D 0).score y)*f y =
    ∑ L ∈ plans (CellGas.model P q Q n) D,
      Real.exp (Thermal.HullGas.score (CellGas.model P q Q n) 0 L)*f (state d L) := by
  rw [← CellTable.onto d P w 0,sum_image (CellTable.one d P)]
  refine sum_congr rfl fun L x => ?_
  have b := (CellGas.legal P L).mp ((Thermal.HullGas.mem _).mp x)
  change Real.exp (score P q (d.write (d.read (TileMap.join L))) D 0)*_ = _
  rw [d.recover _ (TileMap.law b.2),CellPartition.energy P b (fun _ _ => rfl),zero]

theorem norm (w : D ⊆ Q) (q : Λ) (n : ℕ) :
    mass (family d P n q D 0).states (family d P n q D 0).score =
      Thermal.HullGas.Z (CellGas.model P q Q n) D 0 := by
  simpa only [mass,Thermal.HullGas.Z,mul_one] using transport d P w q n (fun _ => 1)

theorem expectation (w : D ⊆ Q) (f : Ω → ℝ) (g : Tile M q Q n → ℝ)
    (p : ∀ L, TileMap.fits L D → f (state d L) = ∑ b ∈ L, g b) :
    Thermal.HullGas.avg (CellGas.model P q Q n) D 0 g = average (family d P n q D 0) f := by
  rw [average,norm d P w,transport d P w,Thermal.HullGas.avg,Thermal.HullGas.expect,sum_div]
  refine sum_congr rfl fun L v => ?_
  have z := (CellGas.legal P L).mp ((Thermal.HullGas.mem _).mp v)
  rw [p _ z,Thermal.HullGas.prob,div_mul_eq_mul_div]
  rfl

end Dipolar.CellExpectation
