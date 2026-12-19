module

public import Lattice.TubeAbsolute

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Real
open scoped Classical Pointwise
open Lattice.Crystal Lattice.Sampling Lattice.Atoms Lattice.Rescale Lattice.ConvexSample
namespace Lattice.PatternSection

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}

/-- Every affine line section can be covered exactly by a family of
at most N convex subsets of the real line. Empty members are allowed. -/
def SectionBound (D : Set (d → ℝ)) (N : ℕ) : Prop :=
  ∀ x v : d → ℝ, ∃ A : Fin N → Set ℝ,
    (∀ i, Convex ℝ (A i)) ∧ {t | x+t • v ∈ D} = ⋃ i, A i

def origin (L : ℝ) (p : d → ℤ) (θ : d → ℝ) : d → ℝ :=
  L⁻¹ • (latticeCast p+θ)

def direction (L : ℝ) (y : d → ℤ) : d → ℝ :=
  L⁻¹ • latticeCast y

omit [Fintype d] in
theorem affine_site (L : ℝ) (p y x : d → ℤ) (θ : d → ℝ) (j : ℕ)
    (h : x+j • y = p) :
    origin L p θ + (-(j:ℝ)) • direction L y = L⁻¹ • (latticeCast x+θ) := by
  have e : latticeCast p = latticeCast x + (j:ℝ) • latticeCast y := by
    rw [Nat.cast_smul_eq_nsmul,← map_nsmul,← map_add,h]
  unfold origin direction
  rw [e]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

omit [Fintype d] in
theorem affine_next (L : ℝ) (p y x : d → ℤ) (θ : d → ℝ) (j : ℕ)
    (h : x+j • y = p) :
    origin L p θ + (1-(j:ℝ)) • direction L y = L⁻¹ • (latticeCast (x+y)+θ) := by
  have e : latticeCast p = latticeCast x + (j:ℝ) • latticeCast y := by
    rw [Nat.cast_smul_eq_nsmul,← map_nsmul,← map_add,h]
  unfold origin direction
  rw [e,map_add]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem sampled_line (bnd : Bornology.IsBounded D) {L : ℝ} (hL : 0 < L)
    (θ : d → ℝ) (hθ : θ ∈ unitCell) (p y x : d → ℤ) (j : ℕ)
    (h : x+j • y = p) :
    (x ∈ sites bnd L θ ↔ origin L p θ + (-(j:ℝ)) • direction L y ∈ D) ∧
    (x+y ∈ sites bnd L θ ↔ origin L p θ + (1-(j:ℝ)) • direction L y ∈ D) := by
  constructor
  · rw [sampled bnd L θ hθ,affine_site L p y x θ j h,
      mem_smul_set_iff_inv_smul_mem₀ hL.ne']
  · rw [sampled bnd L θ hθ,affine_next L p y x θ j h,
      mem_smul_set_iff_inv_smul_mem₀ hL.ne']

/-- The number of exits assigned to any one lattice point on a line
is bounded by the number of convex components of that section. -/
theorem exit_multiplicity {N : ℕ} (hN : SectionBound D N)
    (bnd : Bornology.IsBounded D) {L : ℝ} (hL : 0 < L)
    (θ : d → ℝ) (hθ : θ ∈ unitCell) (p y : d → ℤ) (T : Finset (d → ℤ))
    (hexit : ∀ x ∈ T, x ∈ sites bnd L θ ∧ x+y ∉ sites bnd L θ)
    (hline : ∀ x ∈ T, ∃ j : ℕ, x+j • y = p) :
    T.card ≤ N := by
  obtain ⟨A,hA,hcover⟩ := hN (origin L p θ) (direction L y)
  choose j hj using fun x : T => hline x x.property
  have hin (x : T) : -(j x:ℝ) ∈ ⋃ i, A i := by
    rw [← hcover]
    exact (sampled_line bnd hL θ hθ p y x (j x) (hj x)).1.mp (hexit x x.property).1
  have hout (x : T) : (1-(j x:ℝ)) ∉ ⋃ i, A i := by
    rw [← hcover]
    exact fun h => (hexit x x.property).2
      ((sampled_line bnd hL θ hθ p y x (j x) (hj x)).2.mpr h)
  choose i hi using fun x : T => mem_iUnion.mp (hin x)
  have no_pair (x z : T) (hjlt : j z < j x) (he : i x = i z) : False := by
    have hz := hi z
    rw [← he] at hz
    have hle : (j z:ℝ)+1 ≤ (j x:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjlt
    have middle : 1-(j x:ℝ) ∈ Icc (-(j x:ℝ)) (-(j z:ℝ)) :=
      ⟨by linarith, by linarith⟩
    exact hout x (mem_iUnion.mpr ⟨i x, (hA (i x)).ordConnected.out (hi x) hz middle⟩)
  have hi_inj : Function.Injective i := by
    intro x z h
    by_cases heq : j x = j z
    · apply Subtype.ext
      have hx := hj x
      rw [heq] at hx
      exact add_right_cancel (hx.trans (hj z).symm)
    · rcases lt_or_gt_of_ne heq with hl|hl
      · exact False.elim (no_pair z x hl h.symm)
      · exact False.elim (no_pair x z hl h)
  simpa using Fintype.card_le_of_injective i hi_inj

end Lattice.PatternSection
