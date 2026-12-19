module

public import Lattice.BadAlternation

/-!
# One cut, one phase, two sequences of integer scales
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical Pointwise
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.Directions (width)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.Atoms (region vec)
open Lattice.ConvexSample (sites)
open Lattice.Rescale (areaInv)
open Lattice.Crystal Lattice.Symbol
open Lattice.ShiftTrace (mean)
open Lattice.ColdComparison (model)
open Lattice.Sampling (volumeLoss)
open Lattice.BadDisk (horizontal horizontalSecond)
open Lattice.BadResidual (Available Periodic)
open Lattice.BadTranslate
open Lattice.ColdVariance (halfArea)
open Lattice.BadAlternation (osc Z X)
open Lattice.InsertionLimit (exhaust exhaust_eventually)
namespace Lattice.BadTwo

def close (D : Set X) (j n : ℕ) (s : X) : Prop :=
  0 < n ∧ ∃ A : Finset Z, (∀ i, i∈A ↔ latticeCast i+s ∈ (n:ℝ) • D) ∧
    ∀ h ∈ exhaust Z j,
      |areaInv (Fin 2) n * ((crossings A h:ℝ) - volumeLoss ((n:ℝ) • D) h)| ≤
        1 / ((j:ℝ)+1)

theorem periodic (D : Set X) (j n : ℕ) : Periodic (close D j n) := by
  rintro s k ⟨hn,A,hA,ha⟩
  obtain ⟨B,hB,hb⟩ := shifted_sample D n s k A hA
  exact ⟨hn,B,hB,fun h hh => by rw [hb]; exact ha h hh⟩

theorem available {D : Set X} (op : IsOpen D) (bd : Bornology.IsBounded D)
    (sm : Smooth (region D)) (j : ℕ) : Available (close D j) := by
  intro K
  obtain ⟨n,hn,t,A,st,h⟩ := BadGood.exists_stable_good D op bd sm K
    (by positivity : 0 < 1/((j:ℝ)+1)) (exhaust Z j)
  exact ⟨n,hn,t,st.mono (fun s hs => ⟨by omega,A,hs,h⟩)⟩

/-- A single window exhibits both behaviours at the unshifted lattice.
The good sequence controls each fixed displacement eventually. -/
structure Scales {D : Set X} (bd : Bornology.IsBounded D) (N M : ℕ → ℕ) : Prop where
  largen : Tendsto N atTop atTop
  largem : Tendsto M atTop atTop
  posn : ∀ j, 0 < N j
  posm : ∀ j, 0 < M j
  good : ∀ j, ∀ h ∈ exhaust Z j,
    |areaInv (Fin 2) (N j:ℝ) * ((crossings (sites bd (N j) 0) h:ℝ) -
      volumeLoss ((N j:ℝ) • D) h)| ≤ 1/((j:ℝ)+1)
  bad : ∀ j, M j + 10*crossings (sites bd (M j) 0) horizontalSecond ≤
    20*crossings (sites bd (M j) 0) horizontal

theorem scales :
    ∃ D : Set X, ∃ bd : Bornology.IsBounded D, IsOpen D ∧ IsConnected D ∧
      Smooth (region D) ∧ BadWindow.SmoothInfinite (region D) ∧
      ∃ N M : ℕ → ℕ, Scales bd N M := by
  obtain ⟨f,hf,hb,hs⟩ := BadBumps.exists_bad_bumps
  obtain ⟨D,op,bd,conn,sm,si,st⟩ := BadWindow.exists_window f hf hb
  obtain ⟨c,⟨N,ln,hn⟩,⟨M,lm,hm⟩⟩ :=
    BadResidual.simultaneous_precision (close D) (osc D) (periodic D)
      (BadAlternation.periodic_osc D) (available op bd sm)
      (BadAlternation.available_osc bd hf.continuous st hs)
  refine ⟨shift D c,bounded_shift bd c,open_shift op c,connected_shift conn c,
    smooth_shift sm c,smoothInf_shift si c,N,M,ln,lm,fun j => (hn j).1,
    fun j => (hm j).1,?_,?_⟩
  · intro j h hh
    obtain ⟨A,hA,ha⟩ := (hn j).2
    rw [← sites_phase bd _ _ A hA,volumeLoss_scaled_shift]
    exact ha h hh
  intro j
  obtain ⟨A,hA,ha⟩ := (hm j).2
  rw [← sites_phase bd _ _ A hA]
  exact ha

#print axioms scales

end Lattice.BadTwo
