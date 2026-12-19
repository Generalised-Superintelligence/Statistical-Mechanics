module

public import Dipolar.WideMargin
public import Dipolar.StripeReflection

/-!
# Orbits of a stripe and a finite excitation

A symmetry acts simultaneously on the reference phase and the modified
configuration. Among edge intervals, equality of orbits is precisely
equality of lengths.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.FirstBand (s)
open Dipolar.OrdinaryTie (phase)
open Dipolar.MixedStripe (columns)
open Dipolar.RunEnergy (U expense)
open Dipolar.RunLength (first E)
open Dipolar.RunnerUp (second gap)
open Dipolar.LengthScale (center)
open Dipolar.RunAnchors (change allowed)
open Dipolar.StripeFrame (chart pull)
open Dipolar.RunFrame (move)
open scoped Classical
open Dipolar.SquareMotion (toggle reflect)
open Dipolar.RectangleFlip (boxAt)
open Dipolar.PatternTable (run)
namespace Dipolar.EdgeOrbit

def Match (x y x' y' : Config) : Prop :=
  ∃ (f : Site ≃ Site) (b : Bool),
    (∀ i j, radiusSq (f i - f j) = radiusSq (i-j)) ∧
    (∀ i, x' (f i) = toggle b (x i)) ∧ (∀ i, y' (f i) = toggle b (y i))

def standard (w n : ℕ) := change (phase w) 0 n

variable {x y x' y' x'' y'' : Config} {w m n : ℕ} {a : Site}

theorem symm (h : Match x y x' y') : Match x' y' x y := by
  obtain ⟨f,b,c,e,d⟩ := h
  refine ⟨f.symm,b,fun i j => ?_,fun i => ?_,fun i => ?_⟩
  · simpa using (c (f.symm i) (f.symm j)).symm
  · obtain ⟨k,rfl⟩ := f.surjective i
    rw [e,f.symm_apply_apply]
    cases b <;> simp [toggle]
  · obtain ⟨k,rfl⟩ := f.surjective i
    rw [d,f.symm_apply_apply]
    cases b <;> simp [toggle]

theorem trans (h : Match x y x' y') (j : Match x' y' x'' y'') :
    Match x y x'' y'' := by
  obtain ⟨f,b,c,e,d⟩ := h
  obtain ⟨g,l,r,t,u⟩ := j
  refine ⟨f.trans g,b ^^ l,fun i j => (r _ _).trans (c _ _),fun i => ?_,fun i => ?_⟩
  · rw [Equiv.trans_apply,t,e]
    cases b <;> cases l <;> simp [toggle]
  · rw [Equiv.trans_apply,u,d]
    cases b <;> cases l <;> simp [toggle]

theorem distinct (h : Match (phase w) (standard w m) (phase w) (standard w n)) : m = n := by
  obtain ⟨f,b,_,e,d⟩ := h
  have K : (boxAt 0 1 m).map f.toEmbedding = boxAt 0 1 n := by
    ext j
    obtain ⟨i,rfl⟩ := f.surjective j
    rw [show f i ∈ (boxAt 0 1 m).map f.toEmbedding ↔ i ∈ boxAt 0 1 m by simp,
      ← RunAnchors.different (x := phase w),← RunAnchors.different (x := phase w)]
    change standard w m i ≠ phase w i ↔ standard w n (f i) ≠ phase w (f i)
    rw [d,e]
    cases b <;> simp [toggle]
  have q := congrArg Finset.card K
  rw [card_map] at q
  simpa [boxAt,Int.card_Ico] using q

theorem frame (v : Bool) (i : Site) (x y : Config) :
    Match (pull (chart v i) x) y x (pull (chart v i).symm y) := by
  refine ⟨chart v i,false,fun k j => ?_,fun _ => rfl,fun k => ?_⟩
  · rw [show chart v i k - chart v i j = StripeFrame.axis v (k-j) by
      cases v <;> ext <;> simp [chart,StripeFrame.axis]]
    cases v <;> simp [StripeFrame.axis,radiusSq,add_comm]
  · simp [pull,toggle]

private lemma oriented (p : 0 < w) (h : allowed w a) :
    ∃ b, ∀ k : ℤ,
      run w (StripeReflection.negate b k + a.1) = run w k * run w a.1 := by
  rcases h with h | h
  · refine ⟨false,fun k => ?_⟩
    change run w (k+a.1) = _
    rw [WallProfile.offset p,h,add_zero,← WallProfile.quotient p]
  refine ⟨true,fun k => ?_⟩
  unfold WallProfile.right at h
  rw [WallProfile.offset p,h,StripeReflection.quotient p]
  simp only [StripeReflection.offset,ite_true,sub_self,add_zero,StripeReflection.negate,
    SpectralGap.sign_neg,← WallProfile.quotient p]

theorem anchored (p : 0 < w) (h : allowed w a) (n : ℕ) :
    Match (phase w) (standard w n) (phase w) (change (phase w) a n) := by
  obtain ⟨b,hb⟩ := oriented p h
  let f := (reflect (b,false)).toEquiv.trans (Equiv.addRight a)
  let l := decide (run w a.1 = -1)
  have e (i : Site) : phase w (f i) = toggle l (phase w i) := by
    have r : spin (f i) (phase w) = spin i (phase w) * run w a.1 := by
      have v (j : Site) : spin j (phase w) = run w j.1 := OrdinaryTie.read p j.1 j.2
      rw [v,v]
      exact hb i.1
    have q : run w a.1 = 1 ∨ run w a.1 = -1 := by unfold run; split <;> simp
    unfold spin at r
    unfold l toggle
    rcases q with d|d <;> cases u : phase w (f i) <;> cases v : phase w i <;>
      norm_num [d,u,v] at r <;> norm_num [d]
  have k (i : Site) : f i ∈ boxAt a 1 n ↔ i ∈ boxAt 0 1 n := by
    rw [RunEnergy.mem,RunEnergy.mem]
    cases b <;> simp [f,reflect] <;> omega
  refine ⟨f,l,fun i j => ?_,e,fun i => ?_⟩
  · cases b <;> simp [f,reflect,radiusSq]; ring
  · unfold standard change
    simp only [k,e]
    by_cases u : i ∈ boxAt 0 1 n <;> cases l <;> simp [u,toggle]

end Dipolar.EdgeOrbit
