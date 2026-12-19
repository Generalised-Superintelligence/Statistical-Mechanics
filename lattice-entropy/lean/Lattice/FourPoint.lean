module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rigidity of the four-point cycle sum

The sum has three terms, one for each unoriented Hamiltonian cycle
through four intervals on a line. A vanishing sum forces the absence
of zeros. This step must precede division by a characteristic function.
-/

@[expose] public section
noncomputable section
open Real Filter Set Topology
namespace Lattice.FourPoint

def line (φ : ℝ → ℝ) (x : ℝ) := φ x / x

def cycles (f : ℝ → ℝ) (a b c : ℝ) :=
  f a * f c * f (a+b) * f (b+c) +
  f b * f (a+b+c) * f (a+b) * f (b+c) -
  f a * f b * f c * f (a+b+c)

def Cancels (φ : ℝ → ℝ) :=
  ∀ a b c, 0 < a → 0 < b → 0 < c → cycles (line φ) a b c = 0

def reciprocal (φ : ℝ → ℝ) (x : ℝ) := x / φ x

def Addition (s : ℝ → ℝ) :=
  ∀ a b c, 0 < a → 0 < b → 0 < c →
    s (a+b)*s (b+c) = s a*s c + s b*s (a+b+c)

variable {φ : ℝ → ℝ}

theorem propagate (h : Cancels φ) {x y : ℝ}
    (p : 0 < x) (q : 0 < y) (a : φ x ≠ 0) (b : φ (x+y) ≠ 0) : φ (x+y+x) ≠ 0 := by
  intro z
  have e := h x y x p q p
  have i : line φ x ≠ 0 := div_ne_zero a p.ne'
  have j : line φ (x+y) ≠ 0 := div_ne_zero b (by positivity)
  have k : line φ (x+y+x) = 0 := by rw [line,z,zero_div]
  rw [cycles,add_comm y x,k] at e
  simp [i,j] at e

theorem progression (h : Cancels φ) {x : ℝ} (p : 0 < x)
    (a : φ x ≠ 0) (b : φ (2*x) ≠ 0) (n : ℕ) :
    φ (((n:ℝ)+1)*x) ≠ 0 := by
  induction n with
  | zero => simpa using a
  | succ n ih =>
    cases n with
    | zero => simpa [one_add_one_eq_two] using b
    | succ n =>
      have k := propagate (y := ((n:ℝ)+1)*x) h p (by positivity) a (by
        rw [show x + ((n:ℝ)+1)*x = (↑(n+1 : ℕ)+1:ℝ)*x by push_cast; ring]
        exact ih)
      rw [show (↑(n.succ.succ)+1:ℝ)*x = x + ((n:ℝ)+1)*x + x by push_cast; ring]
      exact k

theorem no_zeros (h : Cancels φ) (c : Continuous φ) (z : φ 0 = 1) {x : ℝ}
    (p : 0 < x) : φ x ≠ 0 := by
  have t : Tendsto (fun n : ℕ => x / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have u : Tendsto (fun n : ℕ => 2*(x / ((n:ℝ)+1))) atTop (𝓝 0) :=
    by simpa using t.const_mul 2
  obtain ⟨n,a,b⟩ := (((c.tendsto 0).comp t).eventually_ne (show φ 0 ≠ 0 by simp [z]) |>.and
    (((c.tendsto 0).comp u).eventually_ne (show φ 0 ≠ 0 by simp [z]))).exists
  have k := progression h (x := x/((n:ℝ)+1)) (by positivity) a b n
  rwa [mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)] at k

theorem positive (h : Cancels φ) (c : Continuous φ) (z : φ 0 = 1) {x : ℝ}
    (p : 0 < x) : 0 < φ x := by
  by_contra! e
  obtain ⟨t,ht,k⟩ := intermediate_value_Icc' p.le c.continuousOn
    (show 0 ∈ Icc (φ x) (φ 0) from ⟨e,by simp [z]⟩)
  exact no_zeros h c z (lt_of_le_of_ne ht.1 (by rintro rfl; simp [z] at k)) k

theorem relation {a b c : ℝ} (p : 0 < a) (q : 0 < b) (r : 0 < c)
    (w : ∀ x, 0 < x → φ x ≠ 0) :
    cycles (line φ) a b c = 0 ↔
      reciprocal φ (a+b)*reciprocal φ (b+c) =
        reciprocal φ a*reciprocal φ c + reciprocal φ b*reciprocal φ (a+b+c) := by
  have u := w a p
  have v := w b q
  have t := w c r
  have i := w (a+b) (by positivity)
  have j := w (b+c) (by positivity)
  have k := w (a+b+c) (by positivity)
  unfold cycles line reciprocal
  field_simp
  constructor <;> intro e <;> linarith only [e]

theorem addition (h : Cancels φ) (c : Continuous φ) (z : φ 0 = 1) : Addition (reciprocal φ) :=
  fun a b d p q r => (relation p q r fun _ l => no_zeros h c z l).mp (h a b d p q r)

end Lattice.FourPoint
