module

public import Lattice.RotationLines
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Hyperplane avoidance for almost every rotation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
open scoped RealInnerProductSpace InnerProductSpace
open Lattice.RotationGroup
namespace Lattice.RotationNull

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

theorem hyperplane {n : E} (ne : n ≠ 0) :
    ∀ᵐ v : E ∂Measure.addHaar, ⟪n,v⟫ ≠ 0 := by
  let A := (innerSL ℝ n).toLinearMap.ker
  have a : A ≠ ⊤ := by
    intro h
    have z : n ∈ A := h ▸ Submodule.mem_top
    exact (real_inner_self_pos.mpr ne).ne' (LinearMap.mem_ker.mp z)
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_submodule Measure.addHaar A a

theorem fixed {n h : E} (a : n ≠ 0) (b : h ≠ 0) :
    ∀ᵐ u : Rotation E ∂haar E, ⟪act u n,h⟫ ≠ 0 := by
  let P := fun (u : Rotation E) (v : E) => ⟪act u n,v⟫ ≠ 0
  have m : MeasurableSet {x : Rotation E × E | P x.1 x.2} := by
    have c : Continuous (fun x : Rotation E × E => act x.1 n) :=
      continuous_apply.comp (continuous_fst.prodMk continuous_const)
    exact (isOpen_ne_fun (c.inner continuous_snd) continuous_const).measurableSet
  have t : ∀ᵐ u : Rotation E ∂haar E, ∀ᵐ v : E ∂Measure.addHaar, P u v :=
    Eventually.of_forall fun u => hyperplane ((map_ne_zero_iff _ (act u).injective).mpr a)
  obtain ⟨v,w⟩ := ((Measure.ae_ae_comm (p := P) m).mp t).exists
  have nz : v ≠ 0 := by
    intro z
    have : NeZero (haar E) := ⟨haar_nonzero E⟩
    obtain ⟨u,p⟩ := w.exists
    exact p (by rw [z,inner_zero_right])
  obtain ⟨s,c,hc,e⟩ := RotationLines.proportional b nz
  have f := (measurePreserving_mul_left (haar E) s).quasiMeasurePreserving.ae w
  filter_upwards [f] with u hu
  intro zero
  have k := (act s).inner_map_map (act u n) h
  rw [e,real_inner_smul_right,zero] at k
  exact hu (by
    rw [RotationGroup.mul]
    exact (mul_eq_zero.mp k).resolve_left hc)

theorem inverse {n h : E} (a : n ≠ 0) (b : h ≠ 0) :
    ∀ᵐ u : Rotation E ∂haar E, ⟪n,(act u).symm h⟫ ≠ 0 := by
  filter_upwards [fixed a b] with u hu
  rwa [← (act u).inner_map_map n ((act u).symm h),(act u).apply_symm_apply]

#print axioms inverse

end Lattice.RotationNull
