module

public import Lattice.LayerOrthogonal

/-!
# Rational normals and finite tests for their tangent spaces
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical RealInnerProductSpace
open Lattice.RootNormal (Covector height)
open Lattice.Atoms (vec)
open Lattice.Crystal (latticeCast)
open Lattice.LayerSlice (Directions plane)
open Lattice.LayerOrthogonal (misses)
namespace Lattice.LayerAxis

variable {d : Type*} [Fintype d]

/-- Both normal orientations represent the same lattice hyperplanes. -/
def axis (a : d → ℤ) : Set (Directions d) :=
  {u | ∃ t : ℝ, (u : EuclideanSpace ℝ d) = t • vec a}

def represents (g : Covector d) (a : d → ℤ) :=
  ∃ c : ℝ, c ≠ 0 ∧ ∀ h : d → ℤ, height g h = c * ⟪vec a, vec h⟫

def basis (i : d) : d → ℤ := Pi.single i 1

theorem decompose (h : d → ℤ) : h = ∑ i : d, h i • basis i := by
  ext j
  simp [Finset.sum_apply,basis,Pi.single_apply]

/-- A cyclic height group gives integer coefficients up to
a common nonzero scale. -/
theorem integer {g : Covector d} (ng : g ≠ 0) (cyc : IsAddCyclic (height g).range) :
    ∃ a : d → ℤ, a ≠ 0 ∧ represents g a := by
  obtain ⟨c,e⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mp cyc
  have mult (i : d) : ∃ k : ℤ, k • c = height g (basis i) := by
    rw [← AddSubgroup.mem_zmultiples_iff,e]
    exact ⟨_,rfl⟩
  choose a ha using mult
  have eq (h : d → ℤ) : height g h = c * ⟪vec a, vec h⟫ := by
    conv_lhs => rw [decompose h,map_sum]
    rw [PiLp.inner_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,← ha i]
    simp [vec,latticeCast,zsmul_eq_mul]
    ring
  obtain ⟨k,_,pos⟩ := RootSide.positive_unit _ ng
  rw [eq] at pos
  refine ⟨a,?_,c,?_,eq⟩
  · rintro rfl
    simp [vec] at pos
  · rintro rfl
    simp at pos

/-- This displacement is orthogonal to a in the coordinate plane i,j. -/
def tangent (a : d → ℤ) (i j : d) := a i • basis j - a j • basis i

theorem pair (u : EuclideanSpace ℝ d) (a : d → ℤ) (i j : d) :
    ⟪u,vec (tangent a i j)⟫ = a i * u j - a j * u i := by
  have b (l : d) : ⟪u,vec (basis l)⟫ = u l := by
    simp [vec,latticeCast,basis,Pi.single_apply,PiLp.inner_apply]
  have z (k : ℤ) (v : d → ℤ) : vec (k • v) = (k:ℝ) • vec v := by
    ext t
    simp [vec,latticeCast]
  have t : vec (tangent a i j) = vec (a i • basis j) - vec (a j • basis i) :=
    by simp [vec,tangent,WithLp.toLp_sub]
  rw [t,z,z,inner_sub_right,real_inner_smul_right,real_inner_smul_right,b,b]

theorem tied {g : Covector d} {a : d → ℤ} (r : represents g a) (i j : d) :
    height g (tangent a i j) = 0 := by
  obtain ⟨c,_,eq⟩ := r
  rw [eq,pair]
  simp [vec,latticeCast,mul_comm]

theorem parallel {u : Directions d} {a : d → ℤ} {i : d} (p : a i ≠ 0)
    (s : ∀ j, u ∈ plane (tangent a i j)) : u ∈ axis a := by
  refine ⟨(u : EuclideanSpace ℝ d) i / (a i:ℝ),?_⟩
  ext j
  have b : ⟪(u : EuclideanSpace ℝ d),vec (tangent a i j)⟫ = 0 := s j
  rw [pair,sub_eq_zero] at b
  have nz : (a i:ℝ) ≠ 0 := by exact_mod_cast p
  change (u : EuclideanSpace ℝ d) j = ((u : EuclideanSpace ℝ d) i / (a i:ℝ)) * (a j:ℝ)
  field_simp
  simpa only [mul_comm] using b

#print axioms integer
#print axioms parallel

theorem test {a : d → ℤ} (ne : a ≠ 0) {τ : Measure (Directions d)} (null : τ (axis a) = 0) :
    ∃ F : Finset (d → ℤ), misses τ F ∧
      ∀ g : Covector d, represents g a → ∀ h ∈ F, height g h = 0 := by
  obtain ⟨i,p⟩ := Function.ne_iff.mp ne
  let F := Finset.univ.image (tangent a i)
  refine ⟨F,?_,?_⟩
  · rw [misses,ae_iff]
    apply measure_mono_null _ null
    intro u q
    exact parallel p (fun j => by
      by_contra b
      exact q ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,b⟩)
  · intro g t h hh
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hh
    exact tied t i j

#print axioms test

end Lattice.LayerAxis
