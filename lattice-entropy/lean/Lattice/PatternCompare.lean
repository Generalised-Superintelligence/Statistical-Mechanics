module

public import Lattice.PatternSupport
public import Lattice.PatternSortLocal
public import Lattice.PatternContrast
public import Lattice.PatternLoss
public import Lattice.PatternCost

/-!
# Comparing a finite statistic with its sorted translates
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal
open Lattice.Pattern
open Lattice.PatternSupport Lattice.PatternContrast
namespace Lattice.PatternCompare

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
    {q : Finset G → ℝ} {B W A : Finset G} {h : G → G}
variable {M : ℝ} (p : q ∅ = 0) (m : 0 ≤ M) (cap : ∀ T, T ⊆ B → |q T| ≤ M)

def bill (W A : Finset G) (y : G) := ∑' m, loss W A y m

include p m cap

theorem smoothing (W A : Finset G) (h : G → G) :
    Summable (fun x => cost q B (fun a => contrast W A (h a) x)) ∧
    |W.card * score q B h A - surrogate q B h W A| ≤
      2*M*(∑ a ∈ B, ∑ b ∈ B, bill W A (h b-h a)) := by
  let u (a b x : G) := loss W A (h b-h a) (x+h a)
  have su (a b : G) : Summable (u a b) :=
    translated (PatternLoss.summable_loss W A _) (h a)
  have s (a : G) : Summable (fun x => ∑ b ∈ B, u a b x) :=
    summable_sum fun b _ => su a b
  have e (a : G) : (∑' x, ∑ b ∈ B, u a b x) ≤ ∑ b ∈ B, bill W A (h b-h a) := by
    rw [Summable.tsum_finsetSum (fun b _ => su a b)]
    simp only [u,translate_sum,bill,le_refl]
  let g (x : G) := ∑ e ∈ W, localValue q B h A (x+e)
  let f (x : G) := cost q B (fun a => contrast W A (h a) x)
  obtain ⟨sub,r⟩ := sum_estimate (F:=fun x => g x - f x) B
    (fun a x => ∑ b ∈ B, u a b x) (fun a => ∑ b ∈ B, bill W A (h b-h a))
    (by positivity : 0 ≤ 2*M) (fun a _ => s a) (fun a _ => e a)
    (fun x => PatternSort.local_sorting p m W A B h x cap)
  have sg : Summable g := blur_summable p B h W A
  have sf : Summable f := by
    simpa only [sub_sub_cancel] using sg.sub sub
  refine ⟨sf,?_⟩
  rw [← blur_sum p]
  unfold surrogate
  rw [← sg.tsum_sub sf]
  exact r

theorem move (W A A' : Finset G) (h : G → G) :
    |surrogate q B h W A - surrogate q B h W A'| ≤
      2*M*(∑ a ∈ B, 2*(crossings W (h a):ℝ)*distance A A') := by
  have s := (smoothing p m cap W A h).1
  have t := (smoothing p m cap W A' h).1
  unfold surrogate
  rw [← s.tsum_sub t]
  exact (sum_estimate B (fun a x =>
    |(contrast W A (h a) x:ℝ)-contrast W A' (h a) x|)
    (fun a => 2*(crossings W (h a):ℝ)*distance A A') (by positivity : 0 ≤ 2*M)
    (fun a _ => difference_summable W A A' (h a))
    (fun a _ => difference_bound W A A' (h a))
    (fun _ => cost_lipschitz q p B _ _ m cap)).2

theorem stretch (W A : Finset G) (h : G → G) :
    |surrogate q B (fun a => h a + h a) W A - 2*surrogate q B h W A| ≤
      2*M*(∑ a ∈ B, 4*(crossings W (h a):ℝ)*(crossings A (h a):ℝ)) := by
  have s := (smoothing p m cap W A (fun a => h a+h a)).1
  have t := (smoothing p m cap W A h).1.mul_left (2:ℝ)
  unfold surrogate
  rw [← tsum_mul_left,← s.tsum_sub t]
  refine (sum_estimate B (fun a x =>
    |(contrast W A (h a+h a) x:ℝ)-2*contrast W A (h a) x|)
    (fun a => 4*(crossings W (h a):ℝ)*(crossings A (h a):ℝ)) (by positivity : 0 ≤ 2*M)
    (fun a _ => second_difference_summable W A (h a))
    (fun a _ => second_difference_bound W A (h a)) ?_).2
  intro x
  rw [← cost_double q p]
  simpa only [Int.cast_mul,Int.cast_ofNat] using
    cost_lipschitz q p B (fun a => contrast W A (h a+h a) x)
      (fun a => 2*contrast W A (h a) x) m cap

end Lattice.PatternCompare
