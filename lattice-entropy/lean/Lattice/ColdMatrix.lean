module

public import Lattice.ColdRank
public import Lattice.LatticeFourier

/-!
# Recovering matrix entries in the lattice Fourier basis
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical Pointwise InnerProductSpace ComplexConjugate
open Continuum.RankBound (Cost)
open Continuum.RankExpansion (Resolves)
open Lattice.Crystal Lattice.Rescale
open Lattice.ColdRank
open Lattice.LatticeFourier (Torus basis)
open Lattice.Symbol
namespace Lattice.ColdMatrix

universe u
variable {d : Type u} [Fintype d]
variable {V : (d → ℤ) → Finset (d → ℤ)}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [Fintype d] in
theorem matrix_sum (e : (d → ℤ) → H) (a : ∀ i, ‖e i‖ ≤ 1)
    {c : Entry V} (s : Summable fun t => ‖c t‖) :
    HasSum (fun t : Index V => c t • rankOne ℂ (e (t.2.val+t.1.1))
      (e (t.2.val+t.1.2))) (matrix e c) :=
  (s.of_norm_bounded fun _ => rank_norm _ (a _) (a _)).hasSum

variable (e : HilbertBasis (d → ℤ) ℂ H)

omit [CompleteSpace H] in
theorem entry_rank (i j h k : d → ℤ) (z : ℂ) :
    ⟪e i,(z • rankOne ℂ (e h) (e k)) (e j)⟫_ℂ =
      if i=h ∧ j=k then z else 0 := by
  rw [smul_apply,rankOne_apply,inner_smul_right,inner_smul_right,
    orthonormal_iff_ite.mp e.orthonormal,orthonormal_iff_ite.mp e.orthonormal]
  split_ifs <;> simp_all

theorem columns {c : Entry V} (s : Summable fun t => ‖c t‖) (i j : d → ℤ) :
    HasSum (fun t : Index V =>
      if i=t.2.val+t.1.1 ∧ j=t.2.val+t.1.2 then c t else 0)
      ⟪e i,matrix e c (e j)⟫_ℂ := by
  have a := matrix_sum e (fun k => (e.orthonormal.norm_eq_one k).le) s
  have b := (ContinuousLinearMap.apply ℂ H (e j)).hasSum a
  exact ((innerSL ℂ (e i)).hasSum b).congr_fun (fun _ => (entry_rank e i j _ _ _).symm)

/-- Coordinates are indexed by two offsets and a site in the
exceptional set of the first offset. -/
def select (V : (d → ℤ) → Finset (d → ℤ))
    (a : (d → ℤ) → (d → ℤ) → (d → ℤ) → ℂ) : Entry V :=
  fun t => a t.1.1 t.1.2 t.2.val

theorem entry (a : (d → ℤ) → (d → ℤ) → (d → ℤ) → ℂ)
    (z : ∀ h k m, m ∉ V h → a h k m = 0)
    (s : Summable fun t => ‖select V a t‖) (i j : d → ℤ) :
    ⟪e i,matrix e (select V a) (e j)⟫_ℂ =
      ∑' m, a (i-m) (j-m) m := by
  let g : Index V → ℂ := fun t =>
    if i=t.2.val+t.1.1 ∧ j=t.2.val+t.1.2 then select V a t else 0
  have b (t : Function.support g) :
      i=t.val.2.val+t.val.1.1 ∧ j=t.val.2.val+t.val.1.2 := by
    by_contra w
    exact t.property (ite_eq_right w)
  rw [← (columns e s i j).tsum_eq]
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (g:=g) (fun t => t.val.2.val) ?_ ?_ ?_
  · intro t r h
    have x := b t
    have y := b r
    apply Subtype.ext
    rcases t with ⟨⟨⟨u,v⟩,⟨m,hm⟩⟩,a₁⟩
    rcases r with ⟨⟨⟨u',v'⟩,⟨m',hm'⟩⟩,a₂⟩
    change m = m' at h
    subst m'
    have f : u=u' := add_left_cancel (x.1.symm.trans y.1)
    have k : v=v' := add_left_cancel (x.2.symm.trans y.2)
    subst u' v'
    rfl
  · intro m h
    change a (i-m) (j-m) m ≠ 0 at h
    have u : m ∈ V (i-m) := by_contra fun n => h (z _ _ _ n)
    let t : Index V := ⟨(i-m,j-m),⟨m,u⟩⟩
    have k : g t = a (i-m) (j-m) m := ite_eq_left
      ⟨(add_sub_cancel m i).symm,(add_sub_cancel m j).symm⟩
    exact ⟨⟨t,fun h₀ => h (k.symm.trans h₀)⟩,rfl⟩
  · intro t
    rcases b t with ⟨u,v⟩
    rw [show g t.val = select V a t.val from ite_eq_left ⟨u,v⟩,u,v,add_sub_cancel_left,add_sub_cancel_left]
    rfl

#print axioms entry

end Lattice.ColdMatrix
