module

public import Dipolar.PriceTransfer

/-!
# Pairing jumps across the last short index

For the long partner of i+1 the larger leg is h−⌊i/4⌋.
The exact remainder modulo four thus supplies the offset used in
the smooth comparison.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.WindowProfile Dipolar.OddMesh Dipolar.HermiteWeights
open Dipolar.WideEnclosure (loc grid)
open Dipolar.TailMoments (width)
open Dipolar.WidePowers (dim)
open Dipolar.TriangleLift (small legal)

namespace Dipolar.JumpPair

def mate (h i : ℕ) := 2*h+1-(i+1)

variable {h i : ℕ}

theorem short_sum (h : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ short h, f i = ∑ i ∈ range h, f (i+1) := by
  symm
  apply sum_bij (fun i _ => i+1)
  · intro i p;rw [short,mem_Ico];rw [mem_range] at p;omega
  · intro i _ j _ e;omega
  · intro j p;rw [short,mem_Ico] at p
    exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
  · intros;rfl

theorem long_sum (h : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ long h, f i = ∑ i ∈ range h, f (mate h i) := by
  symm
  apply sum_bij (fun i _ => mate h i)
  · intro i p;rw [long,mem_Ico];rw [mem_range] at p;unfold mate;omega
  · intro i p j w e;rw [mem_range] at p w;unfold mate at e;omega
  · intro j p;rw [long,mem_Ico] at p
    exact ⟨2*h-j,mem_range.mpr (by omega),by unfold mate;omega⟩
  · intros;rfl

theorem location (e : i ∈ range h) : mate h i ∈ long h := by
  rw [mem_range] at e
  rw [long,mem_Ico]
  unfold mate
  omega

theorem join (e : i ∈ long h) : small (TriangleLift.split h) i + TriangleLift.split h i = i := by
  rw [long,mem_Ico] at e
  unfold TriangleLift.small TriangleLift.split
  omega

theorem opposite (e : i ∈ range h) : loc h (mate h i) = n (site h i) := by
  have p := dim h
  rw [mem_range] at e
  unfold loc mate n site
  rw [loc,Nat.cast_sub (by omega : i+1 ≤ 2*h+1)]
  push_cast
  field_simp
  unfold width;ring

theorem longer (e : i ∈ range h) :
    loc h (TriangleLift.split h (mate h i)) = b (site h i) (rounding h i) := by
  have p := dim h
  rw [mem_range] at e
  have k : TriangleLift.split h (mate h i) = h-i/4 := by
    unfold TriangleLift.split mate
    omega
  have r : (i:ℝ) = (↑(i%4:ℕ):ℝ)+4*↑(i/4:ℕ) := by exact_mod_cast (Nat.mod_add_div i 4).symm
  rw [k]
  unfold site b rounding residue loc
  rw [Nat.cast_sub (by omega : i/4 ≤ h)]
  push_cast
  field_simp
  unfold width;linarith only [r]

theorem shorter (e : i ∈ range h) :
    loc h (small (TriangleLift.split h) (mate h i)) = a (site h i) (rounding h i) := by
  have k : loc h (small (TriangleLift.split h) (mate h i)) +
      loc h (TriangleLift.split h (mate h i)) = loc h (mate h i) := by
    unfold loc
    rw [← add_div,← Nat.cast_add,join (location e)]
  rw [longer e,opposite e] at k
  unfold a
  unfold n b at k
  linarith only [k]

theorem legal_positions (e : i ∈ range h) :
    a (site h i) (rounding h i) ∈ Set.Icc (0:ℝ) 1 ∧
    b (site h i) (rounding h i) ∈ Set.Icc (0:ℝ) 1 := by
  have t {j : ℕ} (w : j ∈ short h) : loc h j ∈ Set.Icc (0:ℝ) 1 := by
    rw [short,mem_Ico] at w
    obtain ⟨l,r⟩ := grid w.1 (show j ≤ h by omega)
    exact ⟨l.le,r.le⟩
  rw [← shorter e,← longer e]
  obtain ⟨l,r⟩ := legal h _ (location e)
  exact ⟨t l,t r⟩

end Dipolar.JumpPair
