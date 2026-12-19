module

public import Continuum.Rectangles

/-!
# Boundary layers for translated rectangles
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace Metric
open scoped Classical Pointwise ENNReal NNReal
open Continuum.Band (Window move)
open Continuum.GraphWindow (Smooth)
open Continuum.GraphTube (Thin tube)
open Continuum.WindowVariation (Variation)
open Continuum.MixedWindow (Cuts mixed combined)
open Continuum.UniformMixed (Gap)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Rectangles (cell box)
namespace Continuum.BoxTube

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
variable {w v : ι → ℝ}

variable {R K M : ℝ} {S : Set E}

def cost (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ι : Type*) [Fintype ι] (R : ℝ) :=
  Fintype.card ι * (HeightBand.cost E R + HeightBand.cost E R)

theorem half (i : ι) (p q R : ℝ) :
    Thin {x : E | ⟪b i,x⟫_ℝ ∈ Ico p q} R (HeightBand.cost E R + HeightBand.cost E R) := by
  have h := TubeCuts.inter (TubeCuts.compl (TubeCuts.below (b.norm_eq_one i) p R))
    (TubeCuts.below (b.norm_eq_one i) q R)
  convert h using 1
  ext x
  simp only [mem_ofPred_eq,mem_Ico,mem_inter_iff,mem_compl_iff,not_lt]

theorem slab (p q : ι → ℝ) (R : ℝ) :
    Thin {x : E | ∀ i, ⟪b i,x⟫_ℝ ∈ Ico (p i) (q i)} R (cost E ι R) := by
  have a (T : Finset ι) :
      Thin {x : E | ∀ i ∈ T, ⟪b i,x⟫_ℝ ∈ Ico (p i) (q i)} R
        (T.card * (HeightBand.cost E R + HeightBand.cost E R)) := by
    induction T using Finset.induction_on with
    | empty => simpa using TubeCuts.whole (E := E) R
    | @insert i s hi ih =>
      have z := TubeCuts.inter (half b i (p i) (q i) R) ih
      rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm
        (s.card * _ : ℝ)]
      convert z using 1
      ext x
      simp
  simpa [cost] using a Finset.univ

theorem shifted (w : ι → ℝ) (a : E) (R : ℝ) :
    Thin (move (box b w) a).region R (cost E ι R) := by
  convert slab b (fun i => ⟪b i,a⟫_ℝ) (fun i => w i + ⟪b i,a⟫_ℝ) R using 1
  ext x
  change (∀ i, ⟪b i,x-a⟫_ℝ ∈ Ico 0 (w i)) ↔ _
  simp [mem_Ico,inner_sub_right,sub_nonneg,sub_lt_iff_lt_add]

theorem origin (w : ι → ℝ) (R : ℝ) :
    Thin (box b w).region R (cost E ι R) := slab b (fun _ => 0) w R

theorem null (z : Bornology.IsBounded S) (h : ∀ R, ∃ K, Thin S R K) :
    volume (frontier S) = 0 := by
  have a := z.closure.subset frontier_subset_closure
  obtain ⟨R,y⟩ := (isBounded_iff_subset_closedBall (0:E)).mp a
  obtain ⟨K,k⟩ := h R
  have l : volume.real (frontier S) ≤ 0 := by
    have g : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have j := g.const_mul K
    rw [mul_zero] at j
    apply le_of_tendsto_of_tendsto tendsto_const_nhds j
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine (measureReal_mono ?_ (GraphTube.finite S R t)).trans (k.2 t ht)
    exact fun x hx => ⟨(dist_zero_right _).ge.trans (mem_closedBall.mp (y hx)),
      x,hx,(dist_self x).le.trans (le_of_lt ht)⟩
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm l measureReal_nonneg) |>.resolve_right
    a.measure_lt_top.ne

theorem negligible (w : ι → ℝ) : volume (frontier (box b w).region) = 0 :=
  null (box b w).bounded (fun R => ⟨_,origin b w R⟩)

end Continuum.BoxTube
