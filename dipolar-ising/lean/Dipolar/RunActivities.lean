module

public import Dipolar.RunCatalog

/-!
# The contribution of a finite list of lengths

Each distinct length contributes separately even if two activities
coincide. Only the boundary term depends on the longest length.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip (reversal boxAt)
open Dipolar.RunSeries (line)
open Dipolar.RunSite (price)
open Dipolar.StaggeredSelection (zetaThree cube)
open Dipolar.OrdinaryTie (phase read)
open Dipolar.WallProfile (wall)
open Dipolar.FlipEnergy (link)
open Dipolar.OpenHamiltonian (coupling)
open scoped Classical
open Dipolar.RunEnergy (expense U)
open Dipolar.RunEnergy (tail)
open Filter Topology
open Dipolar.RunLength (first E lengths)
open Dipolar.FirstBand (s)
open Dipolar.RunSeparation (Safe)
open Dipolar.BlockCount (density places)
open Dipolar.StripeFrame (chart)
open Dipolar.SingleColumn (vertical)
open Dipolar.RunAnchors (allowed change)
open Dipolar.SpinCutoff (Choice)
open Dipolar.LabelSlope (Labels)
open Dipolar.RunCatalog (moves Cut)
open Dipolar.LabelSlope (rep)
open Real (exp)
namespace Dipolar.RunActivities

def total (S : Finset ℕ) (w : ℕ) (J β : ℝ) :=
  ∑ n ∈ S, 2/w * exp (-(β * U w J n))

def Lists (w : ℕ) (J B : ℝ) (S : Finset ℕ) :=
  ∀ n, n ∈ S ↔ 0 < n ∧ U w J n ≤ B

variable {w h : ℕ} {A B C J Y : ℝ} {S : Finset ℕ} {q : Labels h false}

theorem least (a : 0 < w) (J : ℝ) : Lists w J (E w J) (lengths w) := by
  intro n
  constructor
  · intro p
    have t : 0 < n := by
      have r := RunLength.positive w
      unfold lengths at p
      split at p <;> simp only [mem_insert,mem_singleton] at p <;> omega
    exact ⟨t,((RunLength.minimum a t J).2.mpr p).le⟩
  rintro ⟨u,v⟩
  exact (RunLength.minimum a u J).2.mp (le_antisymm v (RunLength.minimum a u J).1)

theorem empty (a : 0 < w) (p : B < E w J) : Lists w J B ∅ := by
  intro n
  simp only [notMem_empty, false_iff]
  exact fun ⟨b,k⟩ => p.not_ge ((RunLength.minimum a b J).1.trans k)

theorem count (a : 0 < w) (J β : ℝ) :
    total (lengths w) w J β = (lengths w).card * (2/w * exp (-(β * E w J))) := by
  rw [total]
  have e (n : ℕ) (k : n ∈ lengths w) : U w J n = E w J := by
    exact (RunLength.minimum a (((least a J) n).mp k).1 J).2.mpr k
  rw [sum_congr rfl (g := fun _ => 2/w * exp (-(β * E w J)))
    (fun n k => by rw [e n k]),sum_const,nsmul_eq_mul]

theorem data (v : Safe w (s h) C) (t : Cut w (s h) C) (p : q.val = phase w)
    (z : 0 ≤ A) (d : A ≤ E w (s h)) (o : A ≤ Y) (r : Y ≤ C)
    (k : ∀ n, 0 < n → U w (s h) n < Y → U w (s h) n ≤ B)
    (l : Lists w (s h) B S) (c : Choice h false) :
    EnergyList.Data c q A Y (total S w (s h)) := by
  have a : 0 < w := lt_of_lt_of_le (by decide : 0 < 2) v.width
  have g : RunCatalog.positive S := fun n b => ((l n).mp b).1
  have f : LocalSpectrum.ListAt (s h) q.val (moves S) (fun _ => allowed w)
      (fun _ => 2/w) (fun i => U w (s h) i.val) A Y := by
    rw [p]
    refine ⟨RunCatalog.shape g,z,o,?_,fun _ => RunAnchors.frequency v.width,fun _ => by positivity,
      ?_,?_⟩
    · exact fun i => d.trans (RunLength.minimum a (g _ i.2) _).1
    · intro D y j i b e x
      exact RunCatalog.price v.width (g _ i.2) e j x _
    intro D y j m b
    obtain ⟨u,n,h₀,h₁,e,_⟩ := (RunCatalog.through v t j m).mp (b.le.trans r)
    rw [RunCatalog.price v.width h₁ h₀ j e] at b
    exact ⟨⟨n,(l n).mpr ⟨h₁,k _ h₁ b⟩⟩,u,h₀,e⟩
  have e : total S w (s h) =
      LocalSpectrum.weight (fun _ : S => 2/w) (fun i => U w (s h) i.val) := by
    ext β
    exact (Finset.sum_attach S (fun n => 2/w * exp (-(β*U w (s h) n)))).symm
  rw [e]
  exact LocalSpectrum.data (q := q) f c

end Dipolar.RunActivities
