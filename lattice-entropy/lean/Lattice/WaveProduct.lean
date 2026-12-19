module

public import Lattice.WaveKernel

/-!
# Composition and skew-adjointness of momentum kernels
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
open Lattice.WaveKernel (Represents)
namespace Lattice.WaveProduct

universe v
variable {d : Type v} [Fintype d]
    {A B : Operator (Grid d)} {k l : UnitAddTorus d → UnitAddTorus d → ℂ}
    {M a : ℝ} {s : UnitAddTorus d → ℝ}

def join (k l : UnitAddTorus d → UnitAddTorus d → ℂ) (p q : UnitAddTorus d) :=
  ∫ r, k p r * l r q

theorem major (h : Bounded k M) {N : ℝ} (g : Bounded l N) :
    Bounded (join k l) (M*N) := by
  have j : Measurable (fun z : (UnitAddTorus d × UnitAddTorus d) × UnitAddTorus d =>
      k z.1.1 z.2 * l z.2 z.1.2) :=
    (h.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (g.measurable.comp (measurable_snd.prodMk measurable_fst.snd))
  refine ⟨j.stronglyMeasurable.integral_prod_right'.measurable, fun p q => ?_⟩
  unfold join
  refine le_trans (norm_integral_le_of_norm_le_const (C:=M*N) ?_) (by simp)
  filter_upwards with r
  rw [norm_mul]
  exact mul_le_mul (h.bound _ _) (g.bound _ _) (norm_nonneg _) ((norm_nonneg _).trans (h.bound p r))

theorem product (h : Represents A k) (g : Represents B l) :
    Represents (A*B) (join k l) := by
  obtain ⟨M,u⟩ := h.1
  obtain ⟨N,v⟩ := g.1
  refine ⟨⟨_,major u v⟩,fun x => (h.2 (B x)).trans (ae_of_all _ fun p => ?_)⟩
  let f := toTorus d x
  have i : Integrable (Function.uncurry fun r q => (k p r * l r q)* f q) (volume.prod volume) := by
    have j : Integrable (fun z : UnitAddTorus d × UnitAddTorus d => f z.2) (volume.prod volume) :=
      ((Lp.memLp f).integrable (by norm_num)).comp_snd volume
    refine j.bdd_mul (((Continuum.FiniteKernel.section_m u p).comp measurable_fst).mul
      v.measurable).aestronglyMeasurable (c:=M*N) ?_
    filter_upwards with z
    change ‖k p z.1 * l z.1 z.2‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (u.bound _ _) (v.bound _ _) (norm_nonneg _) ((norm_nonneg _).trans (u.bound p z.1))
  refine Eq.trans ?_ ((integral_integral_swap i).trans ?_)
  · apply integral_congr_ae
    filter_upwards [g.2 x] with r s
    simp only [s,pair,mul_assoc,integral_const_mul,f]
  · simp only [join,pair,integral_mul_const,f]

theorem form (h : Represents A k) (x y : Space d) :
    ⟪x,A y⟫_ℂ =
      ∫ p, ∫ q, k p q * (conj (toTorus d x p) * toTorus d y q) := by
  rw [← (toTorus d).inner_map_map x (A y), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.2 y] with p e
  simp only [e,pair,RCLike.inner_apply]
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with q
  ring

theorem skew (h : Represents A k) (w : ∀ p q, conj (k q p) = -k p q) :
    adjoint A = -A := by
  obtain ⟨M,u⟩ := h.1
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [adjoint_inner_right,← inner_conj_symm,neg_apply,inner_neg_right,form h,form h]
  have j : Integrable (fun p => conj (toTorus d y p)) := by
    refine (((Lp.memLp (toTorus d y)).integrable (by norm_num)).norm).mono'
      (by fun_prop) (ae_of_all _ fun p => ?_)
    simp
  have i : Integrable (Function.uncurry fun p q =>
      k p q * (conj (toTorus d y p) * toTorus d x q)) (volume.prod volume) :=
    (j.mul_prod
      ((Lp.memLp (toTorus d x)).integrable (by norm_num))).bdd_mul
        u.measurable.aestronglyMeasurable (ae_of_all _ fun z => u.bound z.1 z.2)
  rw [integral_integral_swap i,← integral_conj,← integral_neg]
  apply integral_congr_ae
  filter_upwards with p
  rw [← integral_conj,← integral_neg]
  apply integral_congr_ae
  filter_upwards with q
  rw [map_mul,map_mul,w,starRingEnd_self_apply]
  ring

theorem orbit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →L[ℂ] H} (h : adjoint J = -J) : TiltTransfer.Orbit J := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℂ] H)
  intro t
  have s : star (t • J) = -(t • J) := by
    rw [star_smul,star_trivial,star_eq_adjoint,h,smul_neg]
  have r : ‖NormedSpace.exp (t • J)‖ * ‖NormedSpace.exp (t • J)‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self,NormedSpace.star_exp,s]
    erw [
      ← NormedSpace.exp_add_of_commute (Commute.refl (t • J)).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
    exact norm_id_le
  nlinarith

#print axioms product
#print axioms skew
#print axioms orbit

end Lattice.WaveProduct
