module

public import Lattice.ColdLocal
public import Lattice.ColdSpectral
public import Lattice.ColdBridge
public import Lattice.ColdRefineMean
public import Lattice.ColdGridRank

/-!
# Stability of a trace difference from matrix entries of cyclic products
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical Pointwise InnerProductSpace ComplexConjugate
open Lattice.Crystal Lattice.Rescale
open Lattice.LatticeFourier Lattice.Symbol
open Lattice.ConvexSample (sites)
open Lattice.ColdTight (Op)
open Lattice.Atoms (region)
open Lattice.ColdSpectral (TraceClass word_finite)
open Lattice.ColdTelescope Lattice.ColdBridge
open Continuum.BlockRotation Lattice.ColdCumulant
namespace Lattice.ColdStability

variable {d ι : Type*} [Fintype d] {ε : ℝ} {A B : Op d}
variable (x y : ι → d → ℤ) (c : ι → ℂ)

def test (W : Op d) : ℂ := ∑' i, c i * ⟪basis d (y i),W (basis d (x i))⟫_ℂ

theorem difference (s : Summable (fun i => ‖c i‖)) (U V : Op d)
    (g : ∀ a b, ‖⟪basis d b,(U-V) (basis d a)⟫_ℂ‖ ≤ ε) :
    ‖test x y c U - test x y c V‖ ≤ ε * ∑' i, ‖c i‖ := by
  have k (W : Op d) : Summable (fun i => c i * ⟪basis d (y i), W (basis d (x i))⟫_ℂ) :=
    rank_context_summable s (fun _ => ((basis d).orthonormal.norm_eq_one _).le)
      (fun _ => ((basis d).orthonormal.norm_eq_one _).le) W
  rw [test,test,← (k U).tsum_sub (k V)]
  simpa only [sub_apply,inner_sub_right,mul_sub] using
    rank_context_tsum_bound_of s (U-V) (x:=fun i => basis d (x i))
      (y:=fun i => basis d (y i)) (fun i => g _ _)

theorem lists (s : Summable (fun i => ‖c i‖)) (u v : List (Op d)) (l : u.length = v.length)
    (g : ∀ j, ∀ h : j < u.length, ∀ a b,
      ‖⟪basis d b, (u[j] - v[j]'(by omega)) (basis d a)⟫_ℂ‖ ≤ ε) :
    ‖(u.map (test x y c)).sum - (v.map (test x y c)).sum‖ ≤
      u.length * (ε * ∑' i, ‖c i‖) := by
  induction u generalizing v with
  | nil => simp only [List.length_nil] at l; simp [List.length_eq_zero_iff.mp l.symm]
  | cons u us ih =>
    cases v with
    | nil => simp at l
    | cons v vs =>
      have e : us.length = vs.length := by simpa using l
      have j := ih vs e (fun i hi => g (i+1) (by simpa using hi))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      rw [add_sub_add_comm]
      exact (norm_add_le _ _).trans ((add_le_add (difference x y c s u v
        (g 0 (by simp))) j).trans_eq (by ring))

theorem word_bound (M P : ℕ → Op d) (l : List ℕ)
    (s : Summable (fun i => ‖c i‖))
    (z : HasSum (fun i => c i • rankOne ℂ (basis d (x i)) (basis d (y i))) (A-B))
    (f : TraceClass A) (t : TraceClass B) (hl : 0 < l.length)
    (g : ∀ j, ∀ h : j < l.length, ∀ a b,
      ‖⟪basis d b, ((cyclicContexts M A B l)[j]'(by simpa using h) -
        (cyclicContexts P A B l)[j]'(by simpa using h)) (basis d a)⟫_ℂ‖ ≤ ε) :
    ‖(tr (word M A l) - tr (word M B l)) - (tr (word P A l) - tr (word P B l))‖ ≤
      l.length * (ε * ∑' i, ‖c i‖) := by
  have k (a : ι → d → ℤ) (i : ι) : ‖basis d (a i)‖ ≤ 1 :=
    ((basis d).orthonormal.norm_eq_one _).le
  rw [word_trace_difference M l s (k x) (k y) z (word_finite f M l hl) (word_finite t M l hl),
    word_trace_difference P l s (k x) (k y) z (word_finite f P l hl) (word_finite t P l hl)]
  simpa only [cyclicContexts_length] using! lists x y c s (cyclicContexts M A B l)
    (cyclicContexts P A B l) (by simp) (fun j h => g j (by simpa using h))

#print axioms word_bound

end Lattice.ColdStability
