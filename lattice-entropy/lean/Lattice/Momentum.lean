module

public import Lattice.Wrapped
public import Continuum.LocalProfile

/-!
# The translation estimate at zero temperature

A convex body strictly inside any translate of the period cube has
the required estimate. The first part also applies to general seas
once a local first-order expansion of the periodic loss is available.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Pointwise ComplexConjugate RealInnerProductSpace
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
open Lattice.Rescale Lattice.ConvexSample Continuum.Dilation Continuum.Cosine
open Continuum.SpectralBody Continuum.ScaleSpectrum Continuum.CosineLaw
open Lattice.Atoms Lattice.Angular Lattice.Wrapped Continuum.LocalProfile
namespace Lattice.Momentum

variable {d : Type*} [Fintype d] {S : Set (UnitAddTorus d)}
    {Γ : Set (d → ℝ)} {b : d → ℝ} {r K : ℝ}

def Interior (b : d → ℝ) (Γ : Set (d → ℝ)) (r : ℝ) :=
  ∀ x ∈ Γ, ∀ i, b i + r < x i ∧ x i < b i + 1 - r

def atoms (S : Set (UnitAddTorus d)) := spectrum (filled S)

theorem subadditive (m : MeasurableSet S) (x y : EuclideanSpace ℝ d) :
    deficit (atoms S) (x+y) ≤ deficit (atoms S) x + deficit (atoms S) y := by
  simp only [atoms,loss_eq m,add_angle]
  exact Continuum.ConvexSpectrum.subadditive (measure_lt_top _ _) _ _

theorem profile_of_local (m : MeasurableSet S) (t : 0 < r) (p : 0 ≤ K)
    (f : ∀ x : EuclideanSpace ℝ d, ‖x‖ ≤ r → loss volume S (rotate x) ≤ K*‖x‖)
    (q : ∀ a : ℝ, 1 ≤ a → ∀ x : EuclideanSpace ℝ d, ‖x‖ ≤ r →
      |a*loss volume S (rotate (a⁻¹ • x)) - loss volume S (rotate x)| ≤ K*‖x‖^2) :
    ∃ B, Profile (atoms S) B := by
  let _ : IsFiniteMeasure (atoms S) := Atoms.finite (sea m)
  apply extend (μ := atoms S) (K := K) (r := r) _ (subadditive m)
  unfold atoms
  exact ⟨p,t,fun x h => by rw [loss_eq m]; exact f x h,fun a h x l => by
    rw [loss_eq m,loss_eq m]; exact q a h x l⟩

theorem small (x : EuclideanSpace ℝ d) (i : d) : |turn x i| ≤ ‖x‖ := by
  have c : (2*π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [two_le_pi])
  rw [turn,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < (2*π)⁻¹)]
  exact (mul_le_of_le_one_left (abs_nonneg _) c).trans (by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x i)

variable (h : Interior b Γ r) (t : 0 < r)
include h t

omit [Fintype d] in
theorem inside : Γ ⊆ cell b := by
  intro x p i
  have j := h x p i
  exact ⟨by linarith only [j.1,t],by linarith only [j.2,t]⟩

theorem comparison (m : MeasurableSet Γ) (fin : volume Γ < ⊤) (x : EuclideanSpace ℝ d)
    (u : ‖x‖ ≤ r) :
    deficit (atoms (block b Γ)) x = deficit (angular (region Γ)) ((2*π)⁻¹ • x) := by
  have z : MeasurableSet (region Γ) := m.preimage (PiLp.continuous_ofLp 2 (fun _ : d => ℝ)).measurable
  rw [atoms,loss_eq (Wrapped.measurable b m),deficit_eq z ((size m).trans_lt fin),losses m]
  apply local_loss m (inside h t)
  intro y a i
  have j := h y a i
  have k := abs_le.mp ((small x i).trans u)
  rw [Pi.add_apply]
  exact ⟨by linarith only [k.1,j.1],by linarith only [k.2,j.2]⟩

theorem profile (cv : Convex ℝ Γ) (op : IsOpen Γ) (fin : volume Γ < ⊤) (ne : Γ.Nonempty) :
    ∃ B, Profile (atoms (block b Γ)) B := by
  let S := block b Γ
  have m := Wrapped.measurable b op.measurableSet
  let _ : IsFiniteMeasure (atoms S) := Atoms.finite (sea m)
  obtain ⟨C,k⟩ := Continuum.ConvexSpectrum.profile (Atoms.convex cv) (opened op)
    ((size op.measurableSet).trans_lt fin) (Atoms.nonempty ne)
  have w : Near (angular (region Γ)) C r :=
    ⟨k.nonneg,t,fun x _ => bound k x,fun a p x _ => k.cancel a p x⟩
  have v := transfer w (by positivity : 0 ≤ (2*π)⁻¹)
    (comparison h t op.measurableSet fin) (inv_le_one_of_one_le₀ (by linarith [two_le_pi]))
  exact extend v (subadditive m)

end Lattice.Momentum
