module

public import Thermal.BlockSupport

/-!
# From arbitrary blocks to thermodynamic pressure

Reindex the physical finite-set law by the lattice cube used in the
tiling theorem. The two boundary costs vanish separately. It is enough
to average the lower bound along a single cofinal sequence of cubes.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
open Thermal.Cuts Thermal.Specification Thermal.Grid Thermal.Pure Thermal.WeakLimit
open Thermal.BlockSupport
namespace Thermal.ExchangeBox

variable {d L : ℕ}

def cube (d L : ℕ) := univ.image (@loc d L)

def index (d L : ℕ) : Box d L ≃ ↥(cube d L) :=
  Equiv.ofBijective (fun i => ⟨loc i,mem_image_of_mem _ (mem_univ i)⟩) (by
    constructor
    · intro i j h
      exact Grid.injective (congrArg Subtype.val h)
    · intro z
      obtain ⟨i,_,hi⟩ := mem_image.mp z.property
      exact ⟨i,Subtype.ext hi⟩)

theorem sum_cube (f : Site d → ℝ) :
    ∑ i ∈ cube d L, f i = ∑ i : Box d L, f (loc i) :=
  sum_image Grid.injective.injOn

def assign (y : Config (cube d L)) := (index d L).symm.arrowCongr (Equiv.refl Bool) y

theorem assigned (y : Config (cube d L)) (i : Box d L) :
    patch (cube d L) (fun _ => false) y (loc i) = assign y i := by
  have hi : loc i ∈ cube d L := mem_image_of_mem _ (mem_univ i)
  rw [patch,dite_eq_left hi]
  rfl

variable [NeZero d] {s β : ℝ} (hs : (d:ℝ) < s) (J : ℝ)

theorem score_cube (y : Config (cube d L)) :
    freeScore (inversePower hs J) (cube d L) y =
      Replica.score (matrix (physical d s J) L) 0 (assign y) := by
  unfold freeScore inside Replica.score
  simp only [sum_cube,bond,sign,inversePower,assigned,matrix,pair,mul_assoc,zero_mul]
  ring

theorem free_cube (β : ℝ) (L : ℕ) :
    Gibbs.free β (freeScore (inversePower hs J) (cube d L)) =
      Gibbs.free β (Replica.score (matrix (physical d s J) L) 0) := by
  unfold Gibbs.free Gibbs.Z
  congr 2
  refine Fintype.sum_equiv ((index d L).symm.arrowCongr (Equiv.refl Bool)) _ _ fun y => ?_
  rw [score_cube]
  rfl

theorem leak_cube (L : ℕ) :
    leak (inversePower hs J) (cube d L) / Fintype.card (Box d L) =
      boundary (fun z => |physical d s J z|) L := by
  unfold leak boundary Replica.shortfall
  rw [sum_cube]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_cube]
  exact congrArg (fun r => r - ∑ j : Box d L, |physical d s J (loc i - loc j)|)
    ((Equiv.subLeft (loc i)).tsum_eq (fun z => |physical d s J z|))

theorem leak_limit :
    Tendsto (fun L => leak (inversePower hs J) (cube d L) / Fintype.card (Box d L))
      atTop (𝓝 0) := by
  simp_rw [leak_cube]
  apply boundary_limit (fun _ => abs_nonneg _)
  simpa only [sub_add_cancel] using physical_sum d J (show (d:ℝ)-1 < s-1 by linarith)

theorem free_limit (temp : 0 < β) :
    Tendsto (fun L => Gibbs.free β (freeScore (inversePower hs J) (cube d L)) /
      Fintype.card (Box d L)) atTop (𝓝 (pressureLimit d s J β 0)) := by
  simp_rw [free_cube]
  exact converges d J hs temp 0

def average (b : Site d → ℝ) (L : ℕ) := (∑ i : Box d L, b (loc i)) / Fintype.card (Box d L)

/-- This pressure is the log partition sum divided by β and volume. -/
theorem thermodynamic_support {J' : ℝ} (temp : 0 < β) {μ : Law (Site d)}
    (gibbs : IsGibbs (inversePower hs J) β μ)
    (b : Site d → ℝ)
    (lower : ∀ i, b i ≤ ∫ x, rowGain (inversePower hs J) (inversePower hs J') i x
      ∂(μ : Measure (Config (Site d))))
    {u : ℕ → ℕ} (cofinal : Tendsto u atTop atTop) {a : ℝ}
    (ha : Tendsto (fun n => average b (u n)) atTop (𝓝 a)) :
    pressureLimit d s J β 0 + a ≤ pressureLimit d s J' β 0 := by
  have right := ((free_limit hs J' temp).comp cofinal).add
    (((((leak_limit hs J).comp cofinal).const_mul 5).add ((leak_limit hs J').comp cofinal)).div_const 2)
  rw [mul_zero,add_zero,zero_div,add_zero] at right
  apply le_of_tendsto_of_tendsto' (((free_limit hs J temp).comp cofinal).add ha) right
  intro n
  have h := row_support (inversePower hs J) (inversePower hs J') (cube d (u n)) temp gibbs b lower
  rw [sum_cube] at h
  have g := div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (Fintype.card (Box d (u n))))
  rw [add_div,add_div,div_right_comm _ (2:ℝ),add_div, mul_div_assoc] at g
  exact g

end Thermal.ExchangeBox
