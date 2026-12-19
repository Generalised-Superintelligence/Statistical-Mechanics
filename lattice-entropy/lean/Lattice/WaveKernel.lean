module

public import Lattice.TiltInputs
public import Continuum.FiniteKernel

/-!
# Hilbert–Schmidt bounds from kernels in momentum space
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp ENNReal
open Lattice.Symbol Lattice.CropBox
open Lattice.WarmCut (Operator)
open Lattice.LatticeFourier (Torus Space op toTorus point)
open Lattice.HilbertToll (Bound)
open Continuum.FiniteKernel (Bounded pair energy)
namespace Lattice.WaveKernel

universe v
variable {d : Type v} [Fintype d]
    {A B : Operator (Grid d)} {k l : UnitAddTorus d → UnitAddTorus d → ℂ}
    {M a : ℝ} {s : UnitAddTorus d → ℝ}

def Represents (A : Operator (Grid d)) (k : UnitAddTorus d → UnitAddTorus d → ℂ) : Prop :=
  (∃ M, Bounded k M) ∧ ∀ x, toTorus d (A x) =ᵐ[volume] pair volume k (toTorus d x)

theorem bounded (h : Continuous (Function.uncurry k)) : ∃ M, Bounded k M := by
  obtain ⟨M,u⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨M,h.measurable,fun p q => u (p,q) (mem_univ _)⟩

theorem realize (h : ∃ M, Bounded k M) : ∃ A, Represents A k := by
  obtain ⟨M,h⟩ := h
  let T := Continuum.FiniteKernel.operator volume volume h
  let E := (toTorus d).toContinuousLinearEquiv
  refine ⟨E.symm.toContinuousLinearMap ∘L T ∘L E.toContinuousLinearMap,⟨M,h⟩,fun x => ?_⟩
  change toTorus d ((toTorus d).symm (T (toTorus d x))) =ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact Continuum.FiniteKernel.apply_ae volume volume h _

theorem square (h : Represents A k) (x : Space d) :
    ‖A x‖^2 = ∫ p, ‖pair volume k (toTorus d x) p‖^2 := by
  rw [← (toTorus d).norm_map (A x),← Continuum.HilbertRows.square]
  exact integral_congr_ae ((h.2 x).mono fun _ e => by dsimp; rw [e])

def sites (d : Type v) [Fintype d] : HilbertBasis (Grid d) ℂ (Space d) :=
  ⟨LinearIsometryEquiv.refl ℂ _⟩

theorem site (i : Grid d) : sites d i = point i := by
  let _ : DecidableEq (Grid d) := fun a b => Classical.propDecidable (a = b)
  rw [← (sites d).repr_symm_single i]
  rfl

theorem of_sites (ha : 0 ≤ a)
    (h : ∀ F : Finset (Grid d), ∑ i ∈ F, ‖A (point i)‖^2 ≤ a^2) : Bound A a := by
  have t : Bound (adjoint A) a := HilbertToll.of_dual ha (sites d) fun F => by
    simp_rw [site]
    exact h F
  simpa only [adjoint_adjoint] using HilbertToll.dual t

theorem bound (h : Represents A k) (ha : 0 ≤ a)
    (b : (∫ p, energy volume k p) ≤ a^2) : Bound A a := by
  obtain ⟨M,j⟩ := h.1
  have u := Continuum.FiniteKernel.sum volume volume j (LatticeFourier.basis d)
  apply of_sites ha
  intro F
  refine le_trans ?_ b
  have e (i : Grid d) : ‖A (point i)‖^2 =
      ‖Continuum.FiniteKernel.operator volume volume j (LatticeFourier.basis d i)‖^2 := by
    rw [← (toTorus d).norm_map (A (point i))]
    congr 2
    apply Lp.ext
    refine (h.2 _).trans ?_
    rw [LatticeFourier.point_transform, LatticeFourier.basis_apply]
    exact (Continuum.FiniteKernel.apply_ae volume volume j _).symm
  simp_rw [e]
  exact sum_le_hasSum F (fun _ _ => sq_nonneg _) u

theorem congr (h : Represents A k) (e : ∀ p q, k p q = l p q) : Represents A l := by
  rwa [← show k = l from funext fun p => funext (e p)]

theorem row_int (h : Bounded k M) (p : UnitAddTorus d) (f : Torus d) :
    Integrable (fun q => k p q * f q) :=
  ((Lp.memLp f).integrable (by norm_num)).bdd_mul
    (Continuum.FiniteKernel.section_m h p).aestronglyMeasurable (ae_of_all _ (h.bound p))

theorem sub (h : Represents A k) (g : Represents B l) :
    Represents (A-B) (fun p q => k p q - l p q) := by
  obtain ⟨M,u⟩ := h.1
  obtain ⟨N,v⟩ := g.1
  refine ⟨⟨M+N, u.measurable.sub v.measurable,fun p q =>
    (norm_sub_le _ _).trans (add_le_add (u.bound p q) (v.bound p q))⟩, fun x => ?_⟩
  rw [sub_apply,map_sub]
  filter_upwards [Lp.coeFn_sub (toTorus d (A x)) (toTorus d (B x)),h.2 x,g.2 x] with p s a b
  rw [s,Pi.sub_apply,a,b]
  simp only [pair, sub_mul, integral_sub (row_int u _ _) (row_int v _ _)]

theorem add (h : Represents A k) (g : Represents B l) :
    Represents (A+B) (fun p q => k p q + l p q) := by
  obtain ⟨M,u⟩ := h.1
  obtain ⟨N,v⟩ := g.1
  refine ⟨⟨M+N, u.measurable.add v.measurable,fun p q =>
    (norm_add_le _ _).trans (add_le_add (u.bound p q) (v.bound p q))⟩, fun x => ?_⟩
  rw [add_apply,map_add]
  filter_upwards [Lp.coeFn_add (toTorus d (A x)) (toTorus d (B x)),h.2 x,g.2 x] with p s a b
  rw [s,Pi.add_apply,a,b]
  simp only [pair, add_mul, integral_add (row_int u _ _) (row_int v _ _)]

theorem scale (h : Represents A k) (r : ℝ) :
    Represents (r • A) (fun p q => (r:ℂ) * k p q) := by
  obtain ⟨M,u⟩ := h.1
  refine ⟨⟨‖(r:ℂ)‖*M, measurable_const.mul u.measurable,fun p q => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (u.bound p q) (norm_nonneg _)⟩,fun x => ?_⟩
  have g : (r • A) x = (r:ℂ) • A x := by rw [Complex.coe_smul]; rfl
  rw [g,map_smul]
  filter_upwards [Lp.coeFn_smul (r:ℂ) (toTorus d (A x)),h.2 x] with p s a
  rw [s,Pi.smul_apply,smul_eq_mul,a]
  simp only [pair,mul_assoc, integral_const_mul]

theorem left (h : Represents A k) (hs : Occupation s) :
    Represents (op hs*A) (fun p q => (s p:ℂ)*k p q) := by
  obtain ⟨M,u⟩ := h.1
  refine ⟨⟨M,(hs.meas.complex_ofReal.comp measurable_fst).mul u.measurable,fun p q => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (LatticeFourier.symbol_norm hs p)).trans
      (u.bound p q)⟩,fun x => ?_⟩
  change toTorus d (op hs (A x)) =ᵐ[volume] _
  rw [LatticeFourier.intertwine]
  filter_upwards [LatticeFourier.multiplier_acts hs (toTorus d (A x)),h.2 x] with p e a
  rw [e,a]
  simp only [pair,mul_assoc, integral_const_mul]

theorem right (h : Represents A k) (hs : Occupation s) :
    Represents (A*op hs) (fun p q => k p q*(s q:ℂ)) := by
  obtain ⟨M,u⟩ := h.1
  refine ⟨⟨M,u.measurable.mul (hs.meas.complex_ofReal.comp measurable_snd),fun p q => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (LatticeFourier.symbol_norm hs q)).trans
      (u.bound p q)⟩,fun x => ?_⟩
  refine (h.2 (op hs x)).trans (ae_of_all _ fun p => ?_)
  unfold pair
  rw [LatticeFourier.intertwine]
  apply integral_congr_ae
  filter_upwards [LatticeFourier.multiplier_acts hs (toTorus d x)] with q e
  rw [e,mul_assoc]

#print axioms bound

end Lattice.WaveKernel
