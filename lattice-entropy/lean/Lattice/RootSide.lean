module

public import Lattice.RootReference

/-!
# Strict normal order and the active side of the cutting plane
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
open Lattice.OrderCost Lattice.SiteChange Lattice.LocalRule
open Lattice.RootOrder Lattice.RootSlices
open Lattice.RootBorel Lattice.RootBits
open scoped Pointwise
open Lattice.RootSelect Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
open Lattice.ShiftTrace (cell_measurable sites_integrable cell_const)
open Lattice.RootMix
open Lattice.RootAverage
open Lattice.RootLimit
attribute [local instance] Lattice.RootLimit.state_borel
open Lattice.PlaneLimit Lattice.Atoms
open Lattice.RootNormal
open Lattice.RootPlane
open Lattice.RootMark
namespace Lattice.RootSide

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}

theorem positive_unit (g : Covector d) (hg : g ≠ 0) :
    ∃ i : d → ℤ, ‖latticeCast i‖ ≤ 1 ∧ 0 < height g i := by
  have nz : ∃ i : d, g (Pi.single i 1) ≠ 0 := by
    by_contra! e
    apply hg
    ext x
    have s : x = ∑ i : d, x i • (Pi.single i (1:ℝ) : d → ℝ) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [s,map_sum]
    simp [e]
  obtain ⟨i,hi⟩ := nz
  let h : d → ℤ := Pi.single i 1
  have eq : latticeCast h = Pi.single i 1 := by
    ext j
    simp [h,Pi.single_apply,Crystal.latticeCast]
  have b : ‖latticeCast h‖ ≤ 1 := by
    rw [eq,pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    simp [Pi.single_apply]
    split <;> norm_num
  have z : height g h ≠ 0 := by rw [eval,eq]; exact hi
  rcases z.lt_or_gt with u|u
  · exact ⟨-h,by simpa using b,by simpa using u⟩
  · exact ⟨h,b,u⟩

theorem high (g : Covector d) (hg : g ≠ 0) (c : ℝ) :
    ∃ i : d → ℤ, c < height g i := by
  obtain ⟨i,_,h⟩ := positive_unit g hg
  obtain ⟨n,p⟩ := exists_nat_gt (c / height g i)
  refine ⟨n • i,?_⟩
  rw [map_nsmul,nsmul_eq_mul]
  exact (div_lt_iff₀ h).mp p

def Realized (D : Set (d → ℝ)) (L : ℕ → ℝ) (m : ℕ → d → ℤ)
    (u : ℕ → d → ℝ) (A : Set (d → ℤ)) :=
  (∀ n, ‖u n‖ ≤ 1) ∧ ∀ i, ∀ᶠ n in atTop, i ∈ A ↔ latticeCast (m n+i) + u n ∈ L n • D

variable {L : ℕ → ℝ} {m : ℕ → d → ℤ} {g : Covector d} {c : ℝ}
  {u : ℕ → d → ℝ} {A : Set (d → ℤ)}

theorem signs (h : Flat D L m g c) (a : Realized D L m u A) (i : d → ℤ)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n in atTop, (i ∈ A → height g i + g (u n) ≤ c+ε) ∧
      (i ∉ A → c-ε ≤ height g i + g (u n)) := by
  filter_upwards [h i ε e,a.2 i] with n t eq
  have j := t (u n) ((a.1 n).trans (by norm_num))
  exact ⟨fun hi => le_of_not_gt fun b => j.2 b (eq.mp hi),
    fun hi => le_of_not_gt fun b => hi (eq.mpr (j.1 b))⟩

theorem ordered (h : Flat D L m g c) (a : Realized D L m u A)
    {i j : d → ℤ} (lt : height g i < height g j) (inJ : j ∈ A) : i ∈ A := by
  by_contra no
  have e : 0 < (height g j-height g i)/3 := by linarith
  obtain ⟨n,w,y⟩ := ((signs h a i e).and (signs h a j e)).exists
  linarith [w.2 no,y.1 inJ]

theorem nonconstant (h : Flat D L m g c) (a : Realized D L m u A) (ng : g ≠ 0) :
    (∃ i, i ∈ A) ∧ ∃ j, j ∉ A := by
  have cap (n) : |g (u n)| ≤ ‖g‖ := by
    rw [← Real.norm_eq_abs]
    exact (g.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (a.1 n))
  obtain ⟨i,hi⟩ := high g ng (‖g‖+1-c)
  obtain ⟨j,hj⟩ := high g ng (‖g‖+1+c)
  refine ⟨⟨-i,?_⟩,j,?_⟩
  · by_contra no
    obtain ⟨n,_,t⟩ := (signs h a (-i) zero_lt_one).exists
    specialize t no
    rw [map_neg] at t
    linarith [(abs_le.mp (cap n)).2]
  · intro yes
    obtain ⟨n,t,_⟩ := (signs h a j zero_lt_one).exists
    linarith [t yes,(abs_le.mp (cap n)).1]

theorem outer (h : Flat D L m g c) (a : Realized D L m u A) (ng : g ≠ 0)
    (no : ¬ ∃ w : d → ℝ, ‖w‖ ≤ 3 ∧ c < g w) :
    ∀ i, height g i ≤ 0 → i ∈ A := by
  obtain ⟨i,b,hi⟩ := positive_unit g ng
  rw [eval] at hi
  intro j hj
  by_contra out
  obtain ⟨n,_,w⟩ := (signs h a j (half_pos hi)).exists
  apply no
  refine ⟨u n + latticeCast i,(norm_add_le _ _).trans (by linarith [a.1 n]),?_⟩
  rw [map_add]
  linarith [w out]

#print axioms outer

end Lattice.RootSide
