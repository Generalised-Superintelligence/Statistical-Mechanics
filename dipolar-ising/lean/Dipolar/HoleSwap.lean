module

public import Dipolar.ErasureCost

/-!
# Using the previous cutoff at a nearby exchange

A hole may have a different background label. Its normalized weight
uses the log pressure in excess of the weight of that label. A shift
in the exchange costs at most the volume times a Lipschitz constant.
All comparisons are before passage to infinite volume.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary
open Dipolar.StaticField Dipolar.ErasureCost
open Thermal Thermal.Cavity Thermal.Hulls Thermal.HullGas

namespace Dipolar.HoleSwap

abbrev Family (W Λ Ω : Type*) := Λ → Finset Site → (Site → W → ℝ) → Table Ω

variable {W Λ Ω Γ : Type*} [Zero W]
variable {m : W → ℝ} {v r : Site → ℝ} {c d : ℝ} {a : Λ → ℝ}
variable {P R : Family W Λ Ω}

structure Previous (P : Family W Λ Ω) (m : W → ℝ) (v r : Site → ℝ)
    (a : Λ → ℝ) (c : ℝ) : Prop where
  excess : ∀ q, 0 ≤ a q
  positive : 0 ≤ c
  live : ∀ q D f, allowed m v r D f → (P q D f).states.Nonempty
  fit : ∀ q, RestrictedPressure.close (fun D f => logSum (P q D f)) m v r (a q) c

structure Near (P R : Family W Λ Ω) (m : W → ℝ) (v r : Site → ℝ) (d : ℝ) : Prop where
  pos : 0 ≤ d
  same : ∀ q D f, allowed m v r D f → (P q D f).states = (R q D f).states
  shift : ∀ q D f, allowed m v r D f → ∀ x ∈ (P q D f).states,
    |(R q D f).score x - (P q D f).score x| ≤ d * D.card

theorem perturb {U V : Table Ω} (u : U.states.Nonempty) (same : U.states = V.states)
    {b : ℝ} (p : ∀ x ∈ U.states, |V.score x - U.score x| ≤ b) :
    |logSum V - logSum U| ≤ b := by
  have w : V.states.Nonempty := same ▸ u
  have f : embeds U.states U.score V b :=
    ⟨id,Set.injOn_id _,fun _ k => same ▸ k,fun x k => by
      simp only [id]; linarith only [(abs_le.mp (p x k)).1]⟩
  have g : embeds V.states V.score U b :=
    ⟨id,Set.injOn_id _,fun _ k => same.symm ▸ k,fun x k => by
      simp only [id]; linarith only [(abs_le.mp (p x (same.symm ▸ k))).2]⟩
  rw [abs_le]
  constructor <;> linarith only [compare u V f,compare w U g]

def choices (R : Family W Λ Ω) (m : W → ℝ) (v r : Site → ℝ) (j : Hole Λ) (U : Table Ω) :=
  ∃ f, allowed m v r j.region f ∧ U = R j.label j.region f

variable (u : Previous P m v r a c) (y : Near P R m v r d)
include u y

theorem change (q : Λ) (D : Finset Site) (f : Site → W → ℝ)
    (p : allowed m v r D f) : |logSum (R q D f) - D.card * a q| ≤ allowance c d D := by
  refine (abs_sub_le _ (logSum (P q D f)) _).trans ?_
  unfold allowance
  rw [add_comm (c*_) (d*_)]
  exact add_le_add (perturb (u.live q D f p) (y.same q D f p) (y.shift q D f p))
    (u.fit q D f p)

theorem upper (j : Hole Λ) (U : Table Ω) (t : choices R m v r j U) :
    logSum U ≤ cap a c d j := by
  obtain ⟨f,p,rfl⟩ := t
  unfold cap area
  rw [mul_comm]
  exact sub_le_iff_le_add'.mp (abs_le.mp (change u y j.label _ f p)).2

theorem lower (q : Λ) (D : Finset Site) (f : Site → W → ℝ) (p : allowed m v r D f)
    {V : Table Γ} (e : embeds (R q D f).states (R q D f).score V 0) :
    a q * D.card - allowance c d D ≤ logSum V := by
  have l := compare ((y.same q D f p) ▸ u.live q D f p : (R q D f).states.Nonempty) V e
  rw [mul_comm]
  linarith only [(abs_le.mp (change u y q _ f p)).1,l]

end Dipolar.HoleSwap
