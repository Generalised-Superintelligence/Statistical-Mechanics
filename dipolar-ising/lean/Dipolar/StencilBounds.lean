module

public import Dipolar.Stencil
public import Dipolar.LayerCrossing

/-!
# Checking crossing energies with the same coefficient table
-/

@[expose] public section
noncomputable section
open Finset Dipolar.EdgeIntervals
open Dipolar.Stencil (Data c w weights amounts)
open Dipolar.HermiteWeights (short long H)
open Dipolar.TriangleLift (small step)
open Dipolar.FirstBand (s)
open Dipolar.RunLength (E)
open Dipolar.RunEnergy (U)
open Dipolar.RunSeries (line)
open Dipolar.StaggeredSelection (zetaThree)
open scoped Classical
namespace Dipolar.StencilBounds

def lo (z : Table) (i : ℕ) := (atIndex z i).1
def hi (z : Table) (i : ℕ) := (atIndex z i).2
def cap (z : Table) (i : ℕ) := if i = 1 then 2025000 else hi z i
def lower (h : ℕ) (z : Table) : ℤ :=
  (∑ i ∈ short h, (lo z i:ℤ) * i) - ∑ i ∈ long h, (hi z i:ℤ) * i
def upper (h : ℕ) (z : Table) : ℤ :=
  (∑ i ∈ short h, (cap z i:ℤ) * i) - ∑ i ∈ long h, (lo z i:ℤ) * i
def above (j i : ℕ) : ℕ := if j < i then 1 else 0
def credit (h : ℕ) (z : Table) (j : ℕ) : ℤ :=
  let b := TriangleLift.split h
  (∑ i ∈ short h, (lo z i:ℤ) * above j i) -
    ∑ i ∈ long h, (hi z i:ℤ) * (above j (small b i) + (above j (b i):ℤ))

variable {h b i j : ℕ} {z : Table}

theorem one (h : ℕ) : unit * H h 1 ≤ (2025000:ℝ) := by
  have a := LayerCrossing.coefficient h (by decide : 1 ≤ 1)
  norm_num [unit] at a ⊢
  linarith only [a]

theorem bounds (v : Verified h z b) :
    (lower h z:ℝ) ≤ unit * s h ∧ unit * s h ≤ (upper h z:ℝ) := by
  have a (i : ℕ) (e : i ∈ short h) :
      (lo z i:ℝ) ≤ unit * H h i ∧ unit * H h i ≤ (cap z i:ℝ) := by
    obtain ⟨p,t⟩ := mem_Ico.mp e
    have g := v.weights i p (by omega)
    refine ⟨g.1,?_⟩
    rw [cap];split
    · subst i;push_cast;exact one h
    exact g.2
  have d (i : ℕ) (e : i ∈ long h) := v.weights i (by have := (mem_Ico.mp e).1;omega)
    (by have := (mem_Ico.mp e).2;omega)
  rw [LayerCrossing.identity v.width,LayerCrossing.S,LayerCrossing.L,lower,upper,
    mul_sub,mul_sum,mul_sum]
  push_cast
  simp only [← mul_assoc]
  exact ⟨sub_le_sub (sum_le_sum fun i e => mul_le_mul_of_nonneg_right (a i e).1 (Nat.cast_nonneg _))
    (sum_le_sum fun i e => mul_le_mul_of_nonneg_right (d i e).2 (Nat.cast_nonneg _)),
    sub_le_sub (sum_le_sum fun i e => mul_le_mul_of_nonneg_right (a i e).2 (Nat.cast_nonneg _))
    (sum_le_sum fun i e => mul_le_mul_of_nonneg_right (d i e).1 (Nat.cast_nonneg _))⟩

theorem budget (v : Verified h z b) (j : ℕ) :
    (credit h z j:ℝ) ≤ unit * MixedAxis.reserve h j := by
  have r (i : ℕ) : (above j i:ℝ) = step j i := by unfold above step;split <;> simp
  rw [credit,MixedAxis.reserve,TriangleLift.balance,mul_sub,mul_sum,mul_sum]
  push_cast
  simp only [r,← mul_assoc]
  apply sub_le_sub
  · refine sum_le_sum fun i e => ?_
    obtain ⟨p,t⟩ := mem_Ico.mp e
    exact mul_le_mul_of_nonneg_right (v.weights i p (by omega)).1 (by rw [← r];positivity)
  refine sum_le_sum fun i e => ?_
  obtain ⟨p,t⟩ := mem_Ico.mp e
  exact mul_le_mul_of_nonneg_right (v.weights i (by omega) (by omega)).2
    (by simp only [← r];positivity)

theorem residue (v : 2 ≤ h) : HarmonicBounds.err h * (h:ℝ)^2 ≤ 1/50 := by
  induction h,v using Nat.le_induction with
  | base => norm_num [HarmonicBounds.err]
  | succ h p ih =>
    have l : (2:ℝ) ≤ h := by exact_mod_cast p
    have a : ((h:ℝ)+1)^2 ≤ 400*(h:ℝ)^2 := by nlinarith
    rw [HarmonicBounds.err,Nat.add_sub_cancel,Nat.cast_succ]
    have eq : (1/400:ℝ)^h = (1/400:ℝ)^(h-1)*(1/400) := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ h)]
    unfold HarmonicBounds.err at ih
    rw [eq]
    linarith only [ih,mul_le_mul_of_nonneg_left a
      (by positivity : (0:ℝ) ≤ (1/400:ℝ)^(h-1))]

theorem estimate (v : 2 ≤ h) : line h ≤ 659/100/(h:ℝ)^2 := by
  have t : 0 < h := by omega
  have a := (HarmonicBounds.enclosure t).2
  have d := (HarmonicBounds.enclosure (by omega : 0 < 2*h)).1
  rw [Nat.cast_mul,Nat.cast_ofNat] at d
  rw [HarmonicLine.line t]
  field_simp at a d ⊢
  linarith only [a,d,residue v]

theorem cutoff (v : 3 ≤ h) :
    E h (s h) < 4*s h +
      if h ≤ 4 then 1318/100/(h:ℝ)^2-5616/1000 else 1977/100/(h:ℝ)^2-5924/1000 := by
  have t : 0 < h := by omega
  have u := estimate (by omega : 2 ≤ h)
  split
  · refine lt_of_le_of_lt (RunLength.minimum t (by decide : 0 < 2) _).1 ?_
    rw [RunEnergy.succ _ _ 1,RunEnergy.one,EdgeTwo.first_tail]
    simp only [div_eq_mul_inv] at u ⊢
    linarith only [u,CubeBounds.enclosure]
  refine lt_of_le_of_lt (RunLength.minimum t (by decide : 0 < 3) _).1 ?_
  rw [RunEnergy.succ _ _ 2,RunEnergy.succ _ _ 1,RunEnergy.one,EdgeTwo.first_tail,EdgeTwo.second_tail]
  simp only [div_eq_mul_inv] at u ⊢
  linarith only [u,CubeBounds.enclosure]

end Dipolar.StencilBounds
