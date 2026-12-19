module

public import Dipolar.CompatibleSquare

/-!
# The compatible-torus stripe conjecture

Fermi and Giuliani, *Periodic striped states in Ising models with
dipolar interactions*, Conjecture 1.1 and its footnote. Here n+1
denotes the side length. The normalization of equation (1.2) is in
TorusHamiltonian, with the aligned energy subtracted. We take J₀ = 2.

A crossing supplies a second family precisely when its period fits.
The limit of ground-state energies also covers incompatible sizes.
-/

@[expose] public section
noncomputable section
open Filter Topology Dipolar.Stationary Dipolar.TiledSquare
open Dipolar.CompatibleSquare Dipolar.StripeCounting Dipolar.StripePeriod
open Dipolar.TorusHamiltonian Dipolar.StripeLaw
open Dipolar.FirstBand (s)
open Dipolar.LinePhase (band)

namespace Dipolar.FermiGiuliani

variable {n h : ℕ} {J : ℝ}

theorem translates (p : 0 < h) (x : Config) :
    x ∈ patterns p ↔ ∃ v a, x = shift a (stripe p v) := by
  rw [StripeCounting.mem]
  constructor
  · rintro ⟨v,y,rfl⟩
    obtain ⟨a,t⟩ := reach p v y
    exact ⟨v,a,t.symm⟩
  · rintro ⟨v,a,rfl⟩
    exact ⟨v,_,StripeGeometry.translate p v a (UniformRun.first p,true)⟩

theorem size (t : 2 ≤ h) (d : Fits n h) : 2 ≤ n := by
  have k := Nat.le_of_dvd (Nat.succ_pos n) d
  omega

theorem energy (w : 2 ≤ n) (J : ℝ) (p : 0 < h) (d : Fits n h) (v : Bool) :
    hamiltonian n J (stripe p v) / area n = value J h :=
  StripeCell.compatibility w d J p v

theorem families (l : Moments.threshold ≤ J) (b : band false J h) (u : s (h-1) < J)
    (t : 2 ≤ h) (d : Fits n h) :
    ground n J = patterns b.1 ∪
      {x | (J = s h ∧ Fits n (h+1)) ∧ x ∈ patterns (Nat.succ_pos h)} := by
  ext x
  rw [members l b (size t d) ⟨h,b.1,Or.inl rfl,d⟩]
  constructor
  · rintro ⟨k,p,a,r,f⟩
    rcases (one_or_two u).mp a with e|⟨e,z⟩
    · subst k;exact Or.inl f
    · subst k;exact Or.inr ⟨⟨e,r⟩,f⟩
  · rintro (g|⟨⟨v,w⟩,g⟩)
    · exact ⟨h,b.1,Or.inl rfl,d,g⟩
    · exact ⟨h+1,Nat.succ_pos h,(one_or_two u).mpr (Or.inr ⟨v,rfl⟩),w,g⟩

theorem list (l : Moments.threshold ≤ J) (b : band false J h) (u : s (h-1) < J)
    (t : 2 ≤ h) (d : Fits n h) :
    ((J = s h ∧ Fits n (h+1)) →
      ground n J = patterns b.1 ∪ patterns (Nat.succ_pos h) ∧
      (ground n J).ncard = 4*h + 4*(h+1)) ∧
    (¬ (J = s h ∧ Fits n (h+1)) →
      ground n J = patterns b.1 ∧ (ground n J).ncard = 4*h) := by
  rw [families l b u t d]
  constructor
  · intro v
    have a : {x | (J = s h ∧ Fits n (h+1)) ∧ x ∈ patterns (Nat.succ_pos h)} =
        patterns (Nat.succ_pos h) := by ext;simp [v]
    rw [a]
    exact ⟨rfl,consecutive b.1⟩
  · intro v
    have a : {x | (J = s h ∧ Fits n (h+1)) ∧ x ∈ patterns (Nat.succ_pos h)} =
        ∅ := by ext;simp only [v,false_and,Set.mem_ofPred_eq,Set.notMem_empty]
    rw [a,Set.union_empty]
    exact ⟨rfl,count b.1⟩

theorem conjecture_1_1 (J : ℝ) (j : 2 ≤ J) :
    ∃ h : ℕ, ∃ p : 0 < h, 2 ≤ h ∧
      (∀ k, value J h ≤ value J k ∧
        (value J k = value J h ↔ k = h ∨ (J = s h ∧ k = h+1))) ∧
      (∀ n, 2*h ∣ n+1 →
        (hamiltonian n J (stripe p false) / area n = value J h) ∧
        ((J = s h ∧ 2*(h+1) ∣ n+1) →
          ground n J = patterns p ∪ patterns (Nat.succ_pos h) ∧
          (ground n J).ncard = 4*h + 4*(h+1)) ∧
        (¬ (J = s h ∧ 2*(h+1) ∣ n+1) →
          ground n J = patterns p ∧ (ground n J).ncard = 4*h)) ∧
      Tendsto (PeriodicLimit.minimum J) atTop (𝓝 (value J h)) := by
  obtain ⟨h,t,b,u⟩ := choose j
  have l := (FirstBand.above.trans FirstUpper.second_regime).le.trans j
  exact ⟨h,b.1,t,width_test b u,fun n d => ⟨energy (size t d) J b.1 d false,
    list l b u t d⟩,PeriodicLimit.limit l b⟩

end Dipolar.FermiGiuliani
