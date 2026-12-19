module

public import Dipolar.BoundaryBudget
public import Dipolar.ContourPressure

/-!
# Dilute gases with a long channel and a short remainder

A general exterior consists of packed objects of arbitrary strength
up to one. The part with only a half moment couples to a cell
average. No symmetry assumption is imposed on the remainder.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.BoundaryBudget
open Thermal Thermal.Hulls Thermal.HullGas Thermal.HullBounds Thermal.RemoteRows
open Dipolar.HullSource
namespace Dipolar.TwoMoments

variable {Γ : Type*} {G : Model Site Γ}
variable {v r : Site → ℝ} {s : Γ → Site → ℝ} {X Y : Site → Γ → ℝ}
variable {D Q : Finset Site} {h : Γ → ℝ} {η : ℝ} {n : ℕ}

structure Channels (G : Model Site Γ) (X : Site → Γ → ℝ) (s : Γ → Site → ℝ)
    (v r : Site → ℝ) : Prop where
  main : BoundaryBudget.Finite v
  positive : ∀ i, 0 ≤ r i
  short : Summable (fun i => LatticeDecay.scale i * r i)
  pair : SoftChannel.Split G X s (matrix v) (matrix r)

def coeff (n : ℕ) (v r : Site → ℝ) (η : ℝ) :=
  (4*n*mass v + first r + 3*(half (v+r))^2)*η

theorem total (a : Channels G X s v r) : BoundaryBudget.Finite (v+r) :=
  together a.main (fromFirst a.positive a.short)

theorem positive (a : Channels G X s v r) (e : 0 ≤ η) (n : ℕ) : 0 ≤ coeff n v r η := by
  have u := BoundaryBudget.positive a.main
  have b : 0 ≤ first r := tsum_nonneg fun i =>
    mul_nonneg (le_trans zero_le_one (LatticeDecay.one i)) (a.positive i)
  unfold coeff
  positivity

theorem cover (a : Channels G X s v r) (p : valid G D h) :
    HullResponse.dominated G D h (incoming (v+r) D) :=
  PairBudget.exterior (G := G) (C := matrix (v+r)) (SoftChannel.both a.pair) p
    (dominates (total a) D)

variable [Fintype Γ] [DecidableEq Γ]

theorem dilute (a : Channels G X s v r) (e : 0 ≤ η)
    (b : (2+3*mass (v+r))*η ≤ 1) (f : PairBudget.rare G η) :
    Dilute G (valid G) η (mass (v+r)) :=
  PairBudget.dilute (C := matrix (v+r)) (SoftChannel.both a.pair)
    (fun _ _ => (total a).nn _) (column (total a)) (BoundaryBudget.positive (total a)) e b f

theorem linear (a : Channels G X s v r) (u : Dilute G (valid G) η (mass (v+r)))
    (g : Neutral G (valid G) Q X Y n) (b : D ⊆ Q) (p : valid G D h) :
    |avg G D 0 h| ≤ (4*n*mass v + first r)*η*perimeter D := by
  have q := fromFirst a.positive a.short
  have z := SoftChannel.linear a.pair u p (row a.main) (dominates q D) (pos q D)
  have x := mul_le_mul_of_nonneg_left (means u (RemoteRows.zero G Q) g b)
    (BoundaryBudget.positive a.main)
  have y := mul_le_mul_of_nonneg_left (BoundaryBudget.absolute a.positive a.short D) u.rare
  exact z.trans ((add_le_add x y).trans (le_of_eq (by ring)))

theorem estimate (a : Channels G X s v r) (u : Dilute G (valid G) η (mass (v+r)))
    (g : Neutral G (valid G) Q X Y n) (b : D ⊆ Q) (p : valid G D h) :
    |log (Z G D h) - log (Z G D 0)| ≤ coeff n v r η * perimeter D ∧
    avg G D h h ≤ coeff n v r η * perimeter D := by
  have t := abs_le.mp (linear a u g b p)
  obtain ⟨f,k,l⟩ := DistributedTest.response u p (cover a p)
  have y := mul_le_mul_of_nonneg_left (squared (total a) D)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) u.rare)
  have x := mul_nonneg (mul_nonneg u.rare (sq_nonneg (half (v+r))))
    (Nat.cast_nonneg (α := ℝ) (perimeter D))
  unfold coeff
  rw [abs_le]
  exact ⟨⟨by linarith only [t.1,f,x],by linarith only [t.2,k,y,x]⟩,
    by linarith only [t.2,l,y]⟩

theorem source (a : Channels G X s v r) (u : Dilute G (valid G) η (mass (v+r)))
    (g : Neutral G (valid G) Q X Y n) :
    HullSurface.Source G Q (coeff n v r η) := by
  intro D b A l
  have k := RemoteRows.cut (HullCut.exterior (D := D) l) D
  have p := estimate a u g ((HullCut.subset ..).trans b) k
  refine ⟨?_,p.2.trans ?_⟩
  · exact (neg_le.mp (abs_le.mp p.1).1).trans' (by rw [neg_sub]; exact le_rfl)
  · exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (positive a u.rare n) (by norm_num)) (by positivity)

end Dipolar.TwoMoments
