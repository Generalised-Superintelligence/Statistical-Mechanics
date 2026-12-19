module

public import Lattice.RowFailure
public import Lattice.FailureGap

/-!
# The section variance for a disk and an explicit error for every two-term fit
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus Real
open scoped Classical Pointwise ENNReal
open Lattice.Symbol Lattice.Angular
open Lattice.BadAlternation (Z X)
open Lattice.BadDisk (radius disk origin radius_pos radius_le)
open Lattice.RowMarginal (Torus vertical mean mass spread)
open Lattice.Wrapped (block cell lift)
open Lattice.Failure (occupied varianceTrace entropyTrace)
open Lattice.RowFailure (FitsPoorly)
open Lattice.RowGap (gap)
namespace Lattice.RowDisk

def I := Ioc (-(1:ℝ)/2) (1/2)

theorem one (f : ℝ → ℝ) (i : Fin 2) :
    (∫ y in cell origin, f (y i)) = ∫ t in I, f t := by
  have eq : cell origin = Set.pi univ fun _ : Fin 2 => I := by
    ext y
    norm_num [cell,origin,I]
  have e : (∫ _ in I, (1:ℝ)) = 1 := by norm_num [I,Measure.real]
  let F : Fin 2 → ℝ → ℝ := fun k t => if k=i then f t else 1
  rw [eq,volume_pi,Measure.restrict_pi_pi]
  have g := integral_fintype_prod_eq_prod (μ:=fun _ => (volume : Measure ℝ).restrict I) F
  fin_cases i <;> simpa [Fin.prod_univ_two,F,e] using g

def height (x : ℝ) := √(radius^2-x^2)

theorem ht (x : ℝ) : height x ≤ radius := by
  exact (Real.sqrt_le_iff.mpr ⟨radius_pos.le,sub_le_self _ (sq_nonneg _)⟩)

theorem member (x y : ℝ) :
    (![x,y] : X) ∈ disk ↔ y ∈ Ioo (-height x) (height x) := by
  let v : BadDisk.Space := WithLp.toLp 2 (![x,y] : X)
  have t : ‖v‖^2 = x^2 + y^2 := by
    simp [v,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  change ‖v‖ < radius ↔ -height x < y ∧ y < height x
  rw [← abs_lt,height,Real.lt_sqrt (abs_nonneg _),sq_abs]
  constructor <;> intro u <;> nlinarith [radius_pos,norm_nonneg v]

theorem slice (x : X) (hx : x ∈ cell origin) :
    mean (filled occupied) (wrap x) = 2*height (x 0) := by
  let J := Ioo (-height (x 0)) (height (x 0))
  let F := J.indicator (fun _ => (1:ℝ))
  have incl : J ⊆ I := by
    intro t ht'
    exact ⟨by linarith [ht'.1,ht (x 0),radius_le],by linarith [ht'.2,ht (x 0),radius_le]⟩
  have m : MeasurableSet (cell origin) := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have val : (∫ y in cell origin, F (y 1)) = 2*height (x 0) := by
    rw [one]
    unfold F
    rw [setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr incl,setIntegral_const]
    have hp : 0 ≤ height (x 0) := Real.sqrt_nonneg _
    rw [Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith),smul_eq_mul]
    ring
  unfold mean
  rw [← integral_add_right_eq_self _ (-wrap x),integral_preimage _ origin,← val]
  change (∫ y in cell origin, filled occupied (wrap x + vertical (wrap y + -wrap x))) = _
  apply setIntegral_congr_fun m
  intro y hy
  have t : (![x 0,y 1] : X) ∈ cell origin := by
    intro i
    fin_cases i
    · exact hx 0
    exact hy 1
  have eq : wrap x + vertical (wrap y + -wrap x) = wrap (![x 0,y 1] : X) := by
    funext i
    fin_cases i <;> simp [vertical,wrap,add_comm,add_assoc]
  dsimp only
  rw [eq]
  have e : wrap (![x 0,y 1] : X) ∈ occupied ↔ y 1 ∈ J := by
    change lift origin (wrap (![x 0,y 1] : X)) ∈ disk ↔ _
    rw [Wrapped.inverse t,member]
  by_cases k : y 1 ∈ J
  · simp [filled,F,k,e.mpr k]
  simp [filled,F,k,mt e.mp k]

theorem second :
    (∫ t, mean (filled occupied) t ^ 2) = 16 * radius^3 / 3 := by
  have m : MeasurableSet (cell origin) := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  rw [integral_preimage _ origin]
  change (∫ x in cell origin, mean (filled occupied) (wrap x) ^ 2) = _
  have a : (∫ x in cell origin, mean (filled occupied) (wrap x) ^ 2) =
      ∫ x in cell origin, (2*height (x 0))^2 := by
    apply setIntegral_congr_fun m
    intro x hx
    exact congrArg (fun z : ℝ => z^2) (slice x hx)
  rw [a,one (fun t => (2*height t)^2)]
  let J := Ioo (-radius) radius
  have incl : J ⊆ I := fun _ h =>
    ⟨by linarith [h.1,radius_le],by linarith [h.2,radius_le]⟩
  have e (x : ℝ) : (2*height x)^2 = J.indicator (fun y => 4*(radius^2-y^2)) x := by
    by_cases h : x ∈ J
    · rw [indicator_of_mem h,mul_pow,height,Real.sq_sqrt]
      · ring
      exact sub_nonneg.mpr (by nlinarith [h.1,h.2])
    rw [indicator_of_notMem h,height,Real.sqrt_eq_zero_of_nonpos]
    · norm_num
    change ¬ (-radius < x ∧ x < radius) at h
    rw [not_and_or] at h
    rcases h with v|v <;> nlinarith [radius_pos]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr incl]
  unfold J
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le
    (show -radius ≤ radius by linarith [radius_pos]),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun x : ℝ => x ^ 2) by fun_prop).intervalIntegrable _ _),intervalIntegral.integral_const,integral_pow]
  norm_num
  ring

theorem formula : gap occupied = (32 - 3*π)/(240*π^3) := by
  have vol : mass occupied = radius ^ 2 * π := by
    rw [occupied,RowStrip.full_mass BadDisk.opened.measurableSet
      (Momentum.inside BadDisk.interior (by norm_num)),← FailureGap.area,
      Measure.real,Measure.real,Atoms.size BadDisk.opened.measurableSet]
  have m : MeasurableSet occupied := Wrapped.measurable origin BadDisk.opened.measurableSet
  rw [gap,RowMarginal.center m,
    second,vol,radius]
  field_simp
  ring

theorem bound : 3/1000 < gap occupied := by
  rw [formula,lt_div_iff₀ (by positivity : 0 < 240*π^3)]
  have h := pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (by decide : 3 ≠ 0)
  linarith [Real.pi_lt_d4]

#print axioms formula
#print axioms bound

/-- For the disk of angular radius one, the same two sequences
separate the limits at every order, irrespective of how both
coefficients are fitted. -/
theorem robust :
    ∃ D : Set X, ∃ bd : Bornology.IsBounded D, IsOpen D ∧ IsConnected D ∧
      Continuum.GraphWindow.Smooth (Atoms.region D) ∧
      BadWindow.SmoothInfinite (Atoms.region D) ∧
      ∃ S : Finset (Continuum.GraphWindow.Patch (Atoms.region D)),
        ∃ A : Continuum.GraphWeights.Partition S, ∃ N M : ℕ → ℕ,
          StrictMono N ∧ StrictMono M ∧ RowFailure.AllSeas bd A N M ∧
          FitsPoorly bd varianceTrace (3/1000) ∧
          ∀ α : ℝ, 0 < α → FitsPoorly bd (entropyTrace α) (3/1000) := by
  obtain ⟨D,bd,op,c,sm,si,S,A,N,M,u,v,_,all,_⟩ := RowFailure.common
  obtain ⟨_,_,_,_,w,t⟩ := all BadDisk.opened BadDisk.bounded BadDisk.nonempty
    BadDisk.smooth BadDisk.interior (by norm_num)
  exact ⟨D,bd,op,c,sm,si,S,A,N,M,u,v,all,fun a b ε h => w.2 a b ε (h.trans bound),
    fun α p a b ε h => (t α p).2 a b ε (h.trans bound)⟩

#print axioms robust

end Lattice.RowDisk
