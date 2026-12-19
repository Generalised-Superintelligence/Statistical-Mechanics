module

public import Dipolar.LocalTriangle
public import Dipolar.NodePenalty
public import Dipolar.ZeroField

/-!
# A local cost at an ordinary stripe crossing

Three tests suffice, regardless of the width. The mixed difference
detects corners. The four binomials restrict the allowed wavelengths.
The triangle term distinguishes the physical stripes from other words
with the same allowed spectrum.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open Dipolar.Torus Dipolar.Stationary Dipolar.SpectralLaw Dipolar.TriangleLift
open Dipolar.TriangleSymbol Dipolar.FirstBand Dipolar.FilterMoments Dipolar.Neighbours
open Dipolar.StripeEnergy (reference)
open Dipolar.PlaneEnergy (energy bulk)
open Dipolar.Corners (east north)
open Dipolar.LocalTriangle (localCost)
open Dipolar.Diagonal (filters)
open Dipolar.IntegerFilter (weight output)

namespace Dipolar.LocalLoss

def gap (h : ℕ) (μ : Measure Config) := energy μ (s h) 0 - reference (s h) h
def signal (h : ℕ) (x : Config) := output (filters h) x ^ 2
def cost (h : ℕ) (x : Config) := defect x + signal h x + localCost h x

def rest (h : ℕ) (k : Space) :=
  FirstIntegral.potential k -
    (reference (s h) h + s h*(mode east k + mode north k) + Q h (split h) k)

@[fun_prop] theorem cont_signal (h : ℕ) : Continuous (signal h) := by unfold signal; fun_prop
@[fun_prop] theorem cont_cost (h : ℕ) : Continuous (cost h) := by unfold cost; fun_prop

theorem nn (h : ℕ) (x : Config) : 0 ≤ cost h x :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (LocalTriangle.cost_nn _ _)

theorem zero {h : ℕ} {x : Config} : cost h x = 0 ↔
    D (spin 0) x = 0 ∧ output (filters h) x = 0 ∧ localCost h x = 0 := by
  unfold cost defect signal
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (LocalTriangle.cost_nn _ _),add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [and_assoc]

variable {μ : Measure Config} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure Space}
  {h : ℕ} {k : Space} {x y : ℝ}

theorem formula (w : 1 ≤ h) (a : Angles x y k) :
    rest h k = Z h (split h) x y := by
  rw [rest,identity a (legal h) w,add_sub_cancel_left]

theorem integral_rest (h : ℕ) (ν : ProbabilityMeasure Space) :
    Integrable (rest h) (ν : Measure Space) :=
  (FirstIntegral.potential_int ν).sub (LinearFilter.integrable (by fun_prop))

theorem decomposition (inv : Invariant μ) (p : Represents (pair μ) ν) (h : ℕ) :
    gap h μ = (∫ x, localCost h x ∂μ) + ∫ k, rest h k ∂(ν : Measure Space) := by
  unfold rest gap
  rw [LocalTriangle.mean inv p,integral_sub (FirstIntegral.potential_int _)
      (LinearFilter.integrable (by fun_prop)),FirstIntegral.split,FirstIntegral.split,
      integral_const,probReal_univ,one_smul,integral_const_mul,FirstIntegral.split,
      p,p,FirstIntegral.integral inv p,energy,zero_mul,sub_zero,bulk] <;> try fun_prop
  ring

theorem response (inv : Invariant μ) (p : Represents (pair μ) ν) (h : ℕ) :
    (∫ x, signal h x ∂μ) = 16 * ∫ k, weight (filters h) k ∂(ν : Measure Space) := by
  have r := IntegerFilter.covariance inv p (filters h) 0
  simp only [IntegerFilter.cov,shift_zero,IntegerFilter.moment,mode_zero,mul_one] at r
  rw [show 2 ^ (filters h).length = (16:ℝ) by norm_num [filters]] at r
  simpa only [signal,sq] using r

theorem charge (w : 2 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
      (∫ x, localCost h x ∂μ) + c * (∫ x, signal h x ∂μ) ≤ gap h μ := by
  obtain ⟨c,hc,t⟩ := NodePenalty.all w
  refine ⟨c/16,by positivity,?_⟩
  intro μ pr inv
  obtain ⟨ν,p⟩ := spectrum inv
  have u (k : Space) : c * weight (filters h) k ≤ rest h k := by
    obtain ⟨x,y,e⟩ := angles k
    rw [NodePenalty.formula h (show Angles x y k from e),formula (by omega) e]
    exact t x y
  have v := integral_mono ((LinearFilter.integrable (ν:=ν)
    (IntegerFilter.continuous_weight (filters h))).const_mul c) (integral_rest h ν) u
  rw [integral_const_mul] at v
  rw [decomposition inv p,response inv p]
  linarith only [v]

theorem estimate (w : 2 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
      (∫ x, cost h x ∂μ) ≤ C * gap h μ := by
  obtain ⟨a,ha,t⟩ := charge w
  obtain ⟨c,hc,u⟩ := CornerReduction.cost (by omega : 1 ≤ h) ZeroField.corners
  refine ⟨1/c + 1/a + 1,by positivity,?_⟩
  intro μ pr inv
  have d : c*(∫ x, defect x ∂μ) ≤ gap h μ := by
    unfold gap
    linarith only [(u μ pr inv).1]
  have q := t μ pr inv
  have f : 0 ≤ ∫ x, localCost h x ∂μ := integral_nonneg (LocalTriangle.cost_nn h)
  have g : 0 ≤ ∫ x, signal h x ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  unfold cost
  rw [Corners.add,Corners.add,add_mul,add_mul,one_mul,one_div,one_div] <;> try fun_prop
  exact add_le_add (add_le_add ((le_inv_mul_iff₀ hc).mpr d)
    ((le_inv_mul_iff₀ ha).mpr (le_trans (le_add_of_nonneg_left f) q)))
    ((le_add_of_nonneg_right (mul_nonneg ha.le g)).trans q)

theorem contact (h : ℕ) (x : ℝ) (n : HermiteEdge.nodes h x = 0) :
    Z h (split h) x 0 = 0 := by
  simp [Z,StripeContact.contact x n,P,price,StripeContact.drop,EdgeSeries.cosine,TriangleSymbol.mixed]

theorem vanish (w : 1 ≤ h) (p : u k = 0) (a : weight (filters h) k = 0) :
    rest h k = 0 := by
  obtain ⟨x,y,e⟩ := angles k
  have z : Angles x y k := e
  rw [formula w z]
  rw [NodePenalty.formula h z] at a
  simp only [u,east,north,e,Int.cast_zero,Int.cast_one,zero_mul,one_mul,zero_add,add_zero,
    div_eq_zero_iff,mul_eq_zero] at p
  have m (v : ℝ) (l : 1-cos v = 0) : SecondPolynomial.X v = SecondPolynomial.X 0 := by
    simp [SecondPolynomial.X,l]
  have t (v : ℝ) (l : 1-cos v = 0) : HermiteEdge.nodes h v ≠ 0 := by
    have d : HermiteEdge.nodes h v = HermiteEdge.nodes h 0 := by
      simp only [HermiteEdge.nodes,CornerChart.same (m v l)]
    rw [d]
    norm_num [HermiteEdge.nodes,EdgeSeries.cosine]
  rcases p with (i|j)|b
  · rw [TriangleSymbol.symmetric,NodeComparison.canonical (x:=y) rfl (m x i)]
    exact contact h y ((mul_eq_zero.mp a).resolve_left (t x i))
  · rw [NodeComparison.canonical (x:=x) rfl (m y j)]
    exact contact h x ((mul_eq_zero.mp a).resolve_right (t y j))
  · norm_num at b

theorem sharp (inv : Invariant μ) (w : 1 ≤ h) (z : ∀ᵐ x ∂μ, cost h x = 0) :
    energy μ (s h) 0 = reference (s h) h := by
  obtain ⟨ν,p⟩ := spectrum inv
  have d : (∫ x, defect x ∂μ) = 0 := by
    have emp : (∫ _ : Config, (0:ℝ) ∂μ) = 0 := by simp
    refine Eq.trans ?_ emp
    exact integral_congr_ae (z.mono fun x e => by simp [defect,(zero.mp e).1])
  have a : (∫ x, signal h x ∂μ) = 0 := by
    have emp : (∫ _ : Config, (0:ℝ) ∂μ) = 0 := by simp
    refine Eq.trans ?_ emp
    exact integral_congr_ae (z.mono fun x e => by simp [signal,(zero.mp e).2.1])
  have c : (∫ x, localCost h x ∂μ) = 0 := by
    have emp : (∫ _ : Config, (0:ℝ) ∂μ) = 0 := by simp
    refine Eq.trans ?_ emp
    exact integral_congr_ae (z.mono fun x e => (zero.mp e).2.2)
  rw [plaquette inv p] at d
  rw [response inv p] at a
  have n (k : Space) : 0 ≤ u k := by
    obtain ⟨x,y,e⟩ := angles k
    simp only [u,east,north,e,Int.cast_zero,Int.cast_one,zero_mul,one_mul,zero_add,add_zero]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (cos_le_one _))
      (sub_nonneg.mpr (cos_le_one _))) (by norm_num)
  have l := (integral_eq_zero_iff_of_nonneg n
    (LinearFilter.integrable (ν:=ν) (by fun_prop))).mp ((mul_eq_zero.mp d).resolve_left (by norm_num))
  have r := (integral_eq_zero_iff_of_nonneg (IntegerFilter.weight_nonneg (filters h))
    (LinearFilter.integrable (ν:=ν) (by fun_prop))).mp ((mul_eq_zero.mp a).resolve_left (by norm_num))
  have b : (∫ k, rest h k ∂(ν : Measure Space)) = 0 := by
    have emp : (∫ _ : Space, (0:ℝ) ∂(ν : Measure Space)) = 0 := by simp
    refine Eq.trans ?_ emp
    exact integral_congr_ae ((l.and r).mono fun k v => vanish w v.1 v.2)
  exact sub_eq_zero.mp (show gap h μ = 0 by rw [decomposition inv p,c,b,add_zero])

end Dipolar.LocalLoss
