module

public import Lattice.WaveKernel
public import Lattice.Angular

/-!
# Finite spatial profiles and their momentum kernels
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
open Lattice.SiteDiagonal (Acts)
open scoped Lattice.Angular
namespace Lattice.WavePacket

universe v
variable {d : Type v} [Fintype d]
    {A : Operator (Grid d)} {w : Grid d → ℝ} {S : Finset (Grid d)}
    {F : UnitAddTorus d → ℂ}

def poly (S : Finset (Grid d)) (a : Grid d → ℂ) (p : UnitAddTorus d) :=
  ∑ i ∈ S, a i * mFourier (-i) p

structure On (S : Finset (Grid d)) (w : Grid d → ℝ) (F : UnitAddTorus d → ℂ) : Prop where
  support : ∀ i, i ∉ S → w i=0
  wave : F = poly S (fun i => (w i:ℂ))

def Plan (w : Grid d → ℝ) (F : UnitAddTorus d → ℂ) : Prop := ∃ S, On S w F

theorem continuous_poly (S : Finset (Grid d)) (a : Grid d → ℂ) :
    Continuous (poly S a) := by
  unfold poly
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (mFourier (-i)).continuous

theorem smooth (h : Plan w F) : Continuous F := by
  obtain ⟨S,h⟩ := h
  rw [h.wave]
  exact continuous_poly _ _

theorem symmetry (h : Plan w F) (p q : UnitAddTorus d) :
    conj (F (q-p)) = F (p-q) := by
  obtain ⟨S,h⟩ := h
  rw [h.wave,poly,poly,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [sub_eq_add_neg,Angular.character]
  simp only [map_mul,Complex.conj_ofReal,mFourier_neg,starRingEnd_self_apply,mul_comm]

theorem vector (a : Grid d → ℂ) (S : Finset (Grid d)) :
    toTorus d (∑ i ∈ S, a i • point i) =ᵐ[volume] poly S a := by
  let v (i : Grid d) := a i • toTorus d (point i)
  have e (i : Grid d) : (v i : UnitAddTorus d → ℂ) =ᵐ[volume]
      (fun p => a i * mFourier (-i) p) := by
    unfold v
    rw [LatticeFourier.point_transform]
    filter_upwards [Lp.coeFn_smul (a i) (mFourierLp 2 (-i)),coeFn_mFourierLp 2 (-i)]
      with p u r
    rw [u,Pi.smul_apply,r,smul_eq_mul]
  rw [map_sum]
  simp only [map_smul]
  filter_upwards [Lp.coeFn_finsetSum S v,ae_all_iff.mpr e] with p u t
  change (∑ i ∈ S, v i) p = _
  rw [u, Finset.sum_apply,poly]
  exact Finset.sum_congr rfl (fun i _ => t i)

theorem entry (x : Space d) (i : Grid d) :
    (∫ q, mFourier i q * toTorus d x q) = x i := by
  have h : ⟪point i,x⟫_ℂ = x i := by
    let _ : DecidableEq (d → ℤ) := fun a b => Classical.propDecidable (a = b)
    rw [point,lp.inner_single_left,RCLike.inner_apply,map_one,mul_one]
  rw [← h,← (toTorus d).inner_map_map (point i) x, LatticeFourier.point_transform,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_mFourierLp 2 (-i)] with q e
  rw [e,RCLike.inner_apply,← mFourier_neg,neg_neg,mul_comm]

theorem acts (h : Plan w F) (u : Acts A w) :
    Represents A (fun p q => F (p-q)) := by
  have c := smooth h
  obtain ⟨S,h⟩ := h
  refine ⟨WaveKernel.bounded (c.comp (continuous_fst.sub continuous_snd)),fun x => ?_⟩
  have eq : A x = ∑ i ∈ S, ((w i:ℂ)*x i) • point i := by
    let _ : DecidableEq (d → ℤ) := fun a b => Classical.propDecidable (a = b)
    apply lp.ext
    funext j
    rw [u,lp.coeFn_sum,Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, point,lp.single_apply,Pi.single_apply,smul_eq_mul,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]
    split
    · rfl
    · next g => rw [h.support j g,Complex.ofReal_zero,zero_mul]
  rw [eq]
  refine (vector _ S).trans (ae_of_all _ fun p => ?_)
  rw [pair,h.wave]
  simp only [poly,Finset.sum_mul,sub_eq_add_neg,Angular.character]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    have r := entry x i
    rw [show (fun q => (w i:ℂ)*(mFourier i q * mFourier (-i) p) * toTorus d x q) =
      (fun q => ((w i:ℂ)*mFourier (-i) p) * (mFourier i q * toTorus d x q)) from by
        funext q; ring,integral_const_mul,r]
    ring
  · intro i _
    apply ((Lp.memLp (toTorus d x)).integrable (by norm_num)).bdd_mul
      (c:=‖(w i:ℂ)‖) (by fun_prop)
    filter_upwards with q
    rw [norm_mul,norm_mul]
    have b (j : Grid d) (t : UnitAddTorus d) : ‖mFourier j t‖ ≤ 1 :=
      ((mFourier j).norm_coe_le_norm t).trans_eq mFourier_norm
    exact mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (b _ _)).trans (b _ _))

#print axioms acts

theorem parseval (S : Finset (Grid d)) (a : Grid d → ℂ) :
    (∫ p, ‖poly S a p‖^2) = ∑ i ∈ S, ‖a i‖^2 := by
  let x := ∑ i ∈ S, a i • point i
  have h : Orthonormal ℂ (point (d:=d)) := by
    have t := (WaveKernel.sites d).orthonormal
    rwa [show (WaveKernel.sites d : Grid d → Space d) = point from funext WaveKernel.site] at t
  have e : (∫ p, ‖poly S a p‖^2) = ‖toTorus d x‖^2 := by
    rw [← Continuum.HilbertRows.square]
    apply integral_congr_ae
    filter_upwards [vector a S] with p g
    rw [show toTorus d x p = _ from g]
  rw [e,LinearIsometryEquiv.norm_map]
  apply Complex.ofReal_injective
  have u : ⟪x,x⟫_ℂ = (‖x‖:ℂ)^2 := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) x
  rw [Complex.ofReal_pow,← u,Complex.ofReal_sum,show ⟪x,x⟫_ℂ = _ from h.inner_sum a a S]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.sq_norm,← Complex.mul_conj,mul_comm]

theorem mass (h : On S w F) :
    (∫ p, ‖F p‖^2) = ∑ i ∈ S, |w i|^2 := by
  rw [h.wave,parseval]
  simp only [Complex.norm_real,Real.norm_eq_abs]

theorem shift (h : On S w F) (v : UnitAddTorus d) :
    (∫ p, ‖F (p-v)-F p‖^2) = ∑ i ∈ S, |w i|^2 * ‖mFourier i v - 1‖^2 := by
  let a (i : Grid d) := (w i:ℂ) * (mFourier i v - 1)
  have eq : (fun p => F (p-v)-F p) = poly S a := by
    funext p
    rw [h.wave,poly,poly,poly,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [sub_eq_add_neg p,Angular.character]
    unfold a
    ring
  change (∫ p, ‖(fun t => F (t-v)-F t) p‖^2) = _
  rw [eq,parseval]
  simp only [a,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]

#print axioms shift

end Lattice.WavePacket
