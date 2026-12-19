module

public import Dipolar.CutRemainder
public import Dipolar.LocalizedEnergy

/-!
# Uniform perimeter estimates for the two parts of the tail

The mass channel has a small exterior field in squared norm. The
step channels have a small cost in absolute value, even with a fixed
arbitrary spin configuration on each side of the boundary.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteFilter
open Dipolar.DefectCore Dipolar.EdgeBoundary Dipolar.LocalizedEnergy
open Dipolar.CutRemainder
namespace Dipolar.SurfaceSplit

variable (P : Exponent)

variable {n : ℕ} {S : Finset Site}

def strength (S B : Finset Site) := outside B (fun a => |P.effective S a|)

def part (p : 0 < n) (S B D : Finset Site) (y : Config) :=
  ∑' a, outside B (P.rest S) a * cross p D y a

theorem removed {f : Kernel} (s : Summable f) (C : Finset Site) :
    Summable (outside C f) := by
  refine (s.indicator ((C:Set Site)ᶜ)).congr fun a => ?_
  by_cases h : a ∈ C <;> simp [Set.indicator,outside,h]

theorem small {f : Kernel} (s : Summable f) {ε : ℝ} (e : 0 < ε) :
    ∃ B : Finset Site, ∀ C : Finset Site, B ⊆ C → ∑' a, outside C f a < ε := by
  have h := s.hasSum.eventually (lt_mem_nhds (sub_lt_self (∑' a, f a) e))
  obtain ⟨B,r⟩ := Filter.eventually_atTop.mp h
  refine ⟨B,fun C c => ?_⟩
  have z : ∑ a ∈ C, outside C f a = 0 := sum_eq_zero fun i hi => by simp [outside,hi]
  have d := (removed s C).sum_add_tsum_compl (s := C)
  have k : ∀ a : ↥((C:Set Site)ᶜ), outside C f a = f a := fun a =>
    by simp [outside, show a.val ∉ C from a.property]
  simp only [z,zero_add,k] at d
  have q : (∑' a, f a) - ε < ∑ a ∈ C, f a := r C c
  linarith only [s.sum_add_tsum_compl (s := C),q,d]

theorem first (p : 0 < n) (u : S.Nonempty) (B D : Finset Site) (y : Config) :
    |part P p S B D y| ≤ (∑' a, outside B (price P n S) a) * perimeter D := by
  have z := (removed (series P n u) B).mul_right (perimeter D : ℝ)
  have s : Summable (fun a => outside B (P.rest S) a * cross p D y a) :=
    z.of_norm_bounded (fun a => by rw [Real.norm_eq_abs]; exact bounded ..)
  rw [part,← tsum_mul_right,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm s.norm).trans
    (s.norm.tsum_le_tsum (fun a => by rw [Real.norm_eq_abs]; exact bounded ..) z)

theorem pos (S B : Finset Site) (a : Site) : 0 ≤ strength P S B a := by
  unfold strength outside
  split <;> simp

theorem mass (S B : Finset Site) :
    SurfaceLeak.moment id (strength P S B) =
      outside B (fun a => HalfMoment.weight a * |P.effective S a|) := by
  ext a
  simp [SurfaceLeak.moment,strength,outside]

theorem square (S B D : Finset Site) :
    ∑ i ∈ D, (SurfaceLeak.field D id (strength P S B) i)^2 ≤
      (∑' a, outside B (fun a => HalfMoment.weight a * |P.effective S a|) a)^2 *
        perimeter D := by
  rw [← mass P S B]
  exact SurfaceLeak.square (pos P S B) (by rw [mass]; exact removed (HalfMoment.main P S) B) D

def Control (n : ℕ) (B : Finset Site) (ε : ℝ) :=
  ∀ D : Finset Site,
    (∑ i ∈ D, (SurfaceLeak.field D id (strength P (SpectralLaw.box n) B) i)^2 ≤
      ε^2 * perimeter D) ∧
    ∀ y : Config, |part P (Nat.succ_pos n) (SpectralLaw.box n) B D y| ≤ ε * perimeter D

theorem uniform {J : ℝ} (h : J ≠ Moments.threshold) :
    ∃ n : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ B : Finset Site, ∀ C : Finset Site, B ⊆ C →
        Split J n κ C ∧ Control Exponent.cube n C ε := by
  obtain ⟨n,κ,p,r⟩ := localization h
  refine ⟨n,κ,p,fun ε e => ?_⟩
  obtain ⟨A,a⟩ := r ε e
  obtain ⟨B,b⟩ := small (HalfMoment.main Exponent.cube (SpectralLaw.box n)) e
  obtain ⟨U,v⟩ := small (series Exponent.cube (n+1) (SpectralLaw.point n)) e
  refine ⟨A ∪ (B ∪ U),fun C c => ⟨(a C (union_subset_iff.mp c).1).2,fun D => ?_⟩⟩
  obtain ⟨l,t⟩ := union_subset_iff.mp (union_subset_iff.mp c).2
  refine ⟨(square Exponent.cube _ C D).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ?_ (b C l).le 2) (by positivity)),fun y =>
      (first Exponent.cube _ (SpectralLaw.point n) C D y).trans
        (mul_le_mul_of_nonneg_right (v C t).le (by positivity))⟩
  rw [← mass]
  exact tsum_nonneg fun i => mul_nonneg (HalfMoment.nonneg _) (pos ..)

end Dipolar.SurfaceSplit
