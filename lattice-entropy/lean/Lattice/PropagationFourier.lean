module

public import Lattice.Propagation
public import Lattice.ColdMeanFourierSeries

/-!
# Each frequency translates the lattice by its own displacement
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace ContinuousLinearMap UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp
open Lattice.Symbol Lattice.LatticeFourier
open Lattice.CropBox (Grid)
open Lattice.RationalDegree (Band)
open Lattice.Propagation
namespace Lattice.PropagationFourier

variable {d : Type*} [Fintype d] {n : ℕ} {h : Grid d}

theorem shift_acts (h : Grid d) : Acts (LayerFactor.shift h) (mFourier h) := by
  obtain ⟨M,a⟩ := Continuum.Multipliers.exists_map volume (mFourier h).continuous.measurable
    (ColdMean.fourier_norm_point h)
  intro x
  have identity : toTorus d (LayerFactor.shift h x) = M (toTorus d x) := by
    apply (toTorus d).symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply]
    apply Subtype.ext
    funext i
    change x (i+h) = ((toTorus d).symm (M (toTorus d x))) i
    have e (j : Grid d) (v : Space d) : v j = ⟪point j,v⟫_ℂ :=
      (LayerFactor.point_inner j v).symm
    rw [e,e i,← (toTorus d).inner_map_map,← (toTorus d).inner_map_map (point i),
      LinearIsometryEquiv.apply_symm_apply,point_transform,point_transform,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [a (toTorus d x),coeFn_mFourierLp 2 (-(i+h)),
      coeFn_mFourierLp 2 (-i)] with t u v w
    rw [u,v,w,RCLike.inner_apply,RCLike.inner_apply,← mFourier_neg,← mFourier_neg,
      neg_neg,neg_neg,mFourier_add]
    ring
  rw [identity]
  exact a _

theorem wave (hn : ∀ j, |h j| ≤ (n:ℤ)) :
    Narrow (fun t => mFourier h t) n := by
  refine ⟨_,shift_acts h,?_⟩
  intro x y i he
  exact he (i+h) (fun j => by simp [hn j])

theorem scaled {f : UnitAddTorus d → ℂ} (a : Narrow f n) (c : ℂ) :
    Narrow (fun t => c*f t) n := by
  simpa only [zero_add] using Propagation.mul (scalar c) a

theorem real_wave (hn : ∀ j, |h j| ≤ (n:ℤ)) (c : ℂ) :
    Narrow (fun t => ((c*mFourier h t).re:ℂ)) n := by
  have u := scaled (wave hn) c
  have v := scaled (wave (h:=-h) (n:=n) (fun j => by simp [hn j])) (conj c)
  have e : (fun t => ((c*mFourier h t).re:ℂ)) =
      fun t => (2:ℂ)⁻¹*(c*mFourier h t+conj c*mFourier (-h) t) := by
    funext t
    rw [mFourier_neg,← map_mul,Complex.re_eq_add_conj]
    ring
  rw [e]
  exact scaled (Propagation.add u v) _

theorem sum {ι : Type*} (F : Finset ι) (f : ι → UnitAddTorus d → ℂ)
    (b : ∀ i ∈ F, Narrow (f i) n) : Narrow (fun t => ∑ i ∈ F, f i t) n := by
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact mon (scalar _) (Nat.zero_le _)
  | @insert i F hi ih =>
    simp only [Finset.sum_insert hi]
    exact Propagation.add (b i (Finset.mem_insert_self ..))
      (ih fun j hj => b j (Finset.mem_insert_of_mem hj))

def partialSum (a : UnitAddTorus d → ℝ) (S : Finset (Grid d)) (t : UnitAddTorus d) :=
  (∑ h ∈ S, coeff a h * mFourier h t).re

theorem partial_narrow (a : UnitAddTorus d → ℝ) (S : Finset (Grid d))
    (b : ∀ h ∈ S, ∀ j, |h j| ≤ (n:ℤ)) :
    Narrow (fun t => (partialSum a S t:ℂ)) n := by
  simp only [partialSum,Complex.re_sum,Complex.ofReal_sum]
  exact sum S _ fun h hh => real_wave (b h hh) _

theorem partial_continuous (a : UnitAddTorus d → ℝ) (S : Finset (Grid d)) :
    Continuous (partialSum a S) :=
  Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (mFourier i).continuous)

#print axioms partial_narrow

end Lattice.PropagationFourier
