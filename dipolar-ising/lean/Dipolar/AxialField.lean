module

public import Dipolar.AxialMinimum

/-!
# The two competitors in the first ordinary band

The symmetrized nearest-neighbor field vanishes at every site.
The single-spin cost is constant in the exchange. The adjacent
pair across the wall has slope four.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.Corners Dipolar.StrongPlaquette
open Dipolar.TiedBackground Dipolar.ReversalEnergy Dipolar.OpenHamiltonian
open Dipolar.PeriodizeChange Dipolar.TiledSquare Dipolar.SpectralLaw
open Dipolar.IntervalPairs (pairs)
open Dipolar.RectangleSplit (side)
open Dipolar.CornerIntegral (corner)
open Dipolar.CheckerSelection (single)
open scoped Classical

open Dipolar.LimitStripe (base read)
open Dipolar.Moments (threshold)
open Dipolar.LimitEnergy
open Dipolar.FirstBand (s)
namespace Dipolar.AxialField

variable {D : Finset Site} {y : Config} {L H J : ℝ} {x : Config}

theorem extend (a : UniformField.constant L H x) (u : ℝ)
    (v : ∀ i, ∑ k ∈ OpenHamiltonian.bonds, mid x i k = u) (J : ℝ) :
    UniformField.constant J (H+(J-L)*u) x := by
  intro i
  have b : HasSum (fun k => (exchange L k - exchange J k) * mid x i k) ((L-J)*u) := by
    rw [← v i,mul_sum]
    have k : ∑ k ∈ OpenHamiltonian.bonds, (L-J)*mid x i k =
        ∑ k ∈ OpenHamiltonian.bonds, (exchange L k - exchange J k)*mid x i k := by
      apply sum_congr rfl
      intro k t
      simp [exchange,t]
    rw [k]
    exact hasSum_sum_of_ne_finset_zero fun k h => by simp [exchange,h]
  have t := (a i).add b
  convert t using 1
  · ext k
    dsimp [coupling]
    ring
  ring

theorem field (J : ℝ) : UniformField.constant J spinCost base := by
  have e (i : Site) : ∑ k ∈ OpenHamiltonian.bonds, mid base i k = 0 := by
    simp only [AxialMinimum.centered i,OpenHamiltonian.bonds,
      sum_insert (by decide : east ∉ ({-east,north,-north}:Finset Site)),
      sum_insert (by decide : -east ∉ ({north,-north}:Finset Site)),
      sum_insert (by decide : north ∉ ({-north}:Finset Site)),sum_singleton]
    norm_num [mid,east,north,Prod.neg_mk,show (0:Site) = (0,0) by rfl,
      LimitStripe.read,SpectralGap.sign_neg,SpectralGap.sign_one,SpectralGap.sign_zero]
  simpa using extend AxialMinimum.field 0 e J

def point (y : Config) := ∃ p, reversal base y (boxAt p 1 1)

theorem point_cost (g : Agrees D base y) (e : point y) (J : ℝ) :
    difference J D base y = spinCost := by
  obtain ⟨p,f⟩ := e
  rw [UniformField.rectangle (field J) (by decide : 0 < 1) (by decide : 0 < 1)
    g f (AxialMinimum.alternating _ _),amount,NeelShapes.dot]
  push_cast
  ring

theorem pair_cost (g : Agrees D base y) (e : AxialMinimum.pair y) (J : ℝ) :
    difference J D base y = pairCost J := by
  obtain ⟨p,f⟩ := e
  rw [UniformField.rectangle (field J) (by decide : 0 < 1) (by decide : 0 < 2)
    g f (AxialMinimum.alternating _ _),NeelShapes.adjacent.2,NeelShapes.pair,pairCost]
  push_cast
  ring

end Dipolar.AxialField
