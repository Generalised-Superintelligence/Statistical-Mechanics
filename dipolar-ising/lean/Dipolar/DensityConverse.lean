module

public import Dipolar.PeriodizeChange
public import Dipolar.PatchBoundary
public import Dipolar.SwitchMean

/-!
# From finite changes back to stationary defect frequencies

A linear bound for individual finite changes implies the same constant
in the stationary estimate for every box window. Average the cost of
inserting a patch drawn from the test law, and let its side tend to
infinity. This direction does not require periodicity of the background.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.SpectralLaw Dipolar.TiledSquare Dipolar.PeriodizeChange
open Dipolar.OpenHamiltonian Dipolar.OpenPairs Dipolar.BoundaryError
open Dipolar.PatchBoundary Dipolar.BlockTest
open Dipolar.PlaneEnergy (energy)

namespace Dipolar.DensityConverse

variable {J E c : ℝ} {P : Config → Prop} {x : Config} {b : ℕ}

def Test (J c : ℝ) (P : Config → Prop) (b : ℕ) (x : Config) :=
  ∀ F : Finset Site, ∀ y, FiniteChange.Agrees F x y →
    (sites P (box b) y).Finite ∧ c * ((sites P (box b) y).ncard:ℝ) ≤
      FiniteChange.difference J F x y

theorem ratio (b : ℕ) :
    Tendsto (fun n => area n / area (n+b)) atTop (𝓝 1) := by
  have a := (vanishes ((b:ℤ),(b:ℤ))).comp (tendsto_add_atTop_nat b)
  have e (n : ℕ) : SpectralDensity.pairs (box (n+b)) ((b:ℤ),(b:ℤ)) = (box n).card := by
    rw [pairs_eq,SpectralLaw.size]
    simp only [Int.natAbs_natCast]
    rw [show n+b+1-b = n+1 by omega]
  have r := (tendsto_const_nhds (x:=(1:ℝ))).sub a
  simpa only [Function.comp_apply,missing,e,sub_sub_cancel,sub_zero,area] using r

theorem interior {i j : Site} {n : ℕ} (u : i ∈ box n) (v : j ∈ box b) :
    j+i ∈ box (n+b) := by
  simp only [box,interval,mem_product,mem_Icc,Prod.fst_add,Prod.snd_add] at u v ⊢
  omega

theorem retains (x y : Config) {n : ℕ} {i : Site} (u : i ∈ box n)
    (v : shift i y ∈ bad P (box b)) :
    i ∈ sites P (box b) (paste (n+b) x y) := by
  intro z h
  obtain ⟨j,hj,g⟩ := v z h
  exact ⟨j,hj,by rw [shift_apply,paste,ite_eq_left (interior u hj)]; exact g⟩

def total (P : Config → Prop) (b n : ℕ) (y : Config) :=
  ∑ i ∈ box n, (bad P (box b)).indicator (fun _ => (1:ℝ)) (shift i y)

theorem compare (h : 0 < c) (t : Test J c P b x) (n : ℕ) (y : Config) :
    c * total P b n y / area (n+b) ≤
      density (n+b) y J 0 - density (n+b) x J 0 + 4 * error J (n+b) := by
  classical
  obtain ⟨f,g⟩ := t _ _ (PatchBoundary.agrees (n+b) x y)
  refine le_trans (div_le_div_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left ?_ h.le) g)
    (area_pos _).le) (PatchBoundary.estimate J (n+b) x y)
  let B := (box n).filter (fun i => shift i y ∈ bad P (box b))
  have e : total P b n y = B.card := by
    simp only [total,Set.indicator,← sum_filter,sum_const,nsmul_eq_mul,mul_one,B]
  have l : (B : Set Site) ⊆ sites P (box b) (paste (n+b) x y) := by
    intro i hi
    obtain ⟨u,v⟩ := mem_filter.mp hi
    exact retains x y u v
  rw [e,← Set.ncard_coe_finset]
  exact_mod_cast Set.ncard_le_ncard l f

variable {μ : Measure Config} [IsProbabilityMeasure μ]

theorem mean (inv : Invariant μ) (P : Config → Prop) (b n : ℕ) :
    Integrable (total P b n) μ ∧
    (∫ y, total P b n y ∂μ) = area n * μ.real (bad P (box b)) := by
  let A := bad P (box b)
  let f := A.indicator (fun _ => (1:ℝ))
  have m : MeasurableSet A := (closed P (box b)).measurableSet
  have a (i : Site) : Integrable (fun y => f (shift i y)) μ :=
    (SwitchMean.shift_mean (inv i) ((integrable_const 1).indicator m)).1
  have g (i : Site) : (∫ y, f (shift i y) ∂μ) = μ.real A := by
    rw [(inv i).integral_comp' f]
    simp [f,integral_indicator_const _ m]
  refine ⟨integrable_finsetSum _ (fun i _ => a i),?_⟩
  change (∫ y, ∑ i ∈ box n, f (shift i y) ∂μ) = _
  rw [integral_finsetSum _ (fun i _ => a i)]
  simp [g,area,A]

theorem averaged (h : 0 < c) (t : Test J c P b x) (inv : Invariant μ) (n : ℕ) :
    (area n / area (n+b)) * (c * μ.real (bad P (box b))) ≤
      (∫ y, density (n+b) y J 0 ∂μ) - density (n+b) x J 0 + 4 * error J (n+b) := by
  obtain ⟨g,e⟩ := mean inv P b n
  have a : Integrable (fun y => density (n+b) y J 0) μ :=
    Corners.integrable (MeanSquare.continuous_density _ _ _)
  have d : Integrable (fun y => density (n+b) y J 0 - density (n+b) x J 0) μ :=
    a.sub (integrable_const _)
  have v := integral_mono ((g.const_mul c).div_const (area (n+b)))
    (d.add (integrable_const (4 * error J (n+b)))) (compare h t n)
  simp only [Pi.add_apply] at v
  rw [integral_div,integral_const_mul,e,integral_add d (integrable_const _),
    integral_sub a (integrable_const _),integral_const,integral_const,probReal_univ,
    one_smul,one_smul] at v
  exact le_trans (le_of_eq (by ring)) v

theorem converse (h : 0 < c) (t : Test J c P b x)
    (l : Tendsto (fun n => density n x J 0) atTop (𝓝 E)) (inv : Invariant μ) :
    c * μ.real (bad P (box b)) ≤ energy μ J 0 - E := by
  have a := (ratio b).mul_const (c * μ.real (bad P (box b)))
  have r := tendsto_add_atTop_nat b
  have d := (((MeanSquare.converges inv J 0).sub l).add ((tends_to_zero J).const_mul 4)).comp r
  have g := le_of_tendsto_of_tendsto a d (Eventually.of_forall (averaged h t inv))
  simpa only [one_mul,mul_zero,add_zero] using g

end Dipolar.DensityConverse
