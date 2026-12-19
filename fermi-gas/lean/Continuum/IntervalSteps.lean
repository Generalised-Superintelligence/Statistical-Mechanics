module

public import Continuum.IntervalTransport

/-!
# The two local responses along expanding intervals
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology InnerProductSpace
open scoped ComplexConjugate InnerProductSpace Classical
open Continuum.SquareFTC (unit)
open Continuum.ResolventPath (res)
open Continuum.PencilBound (Effect)
open Continuum.Band (Window Dom kernel data)
open Continuum.SignedDuality (spec effect weightOf)
open Continuum.MixedWindow (Cuts combined)
open Continuum.WindowHessian (overlap current)
open Continuum.RealResolvent (price)
open Continuum.SeparableResponse (attenuation)
open Continuum.ScaledMixed (scale)
open Continuum.UniformMixed (Gap)
open Continuum.WindowVariation (Variation)
open ContinuousLinearMap
open Continuum.VolumeTransport (pull Valid)
open Continuum.IntervalShells (segment)
open Continuum.RoundWindow (reference)
open Continuum.IntervalShells (inside outside Shell)
open Continuum.IntervalTransport (corrected interior exterior rescale scale_segment)
open Continuum.RemoteInterval (budget)
namespace Continuum.IntervalSteps

variable {r z w : ℝ}

def radius (r : ℝ) (j : ℕ) := r * 2^j

def left (r z : ℝ) (j : ℕ) :=
  corrected (segment 0 (2*radius r j)) (segment 0 r) (reference ℝ) z 1

def right (r z : ℝ) (j : ℕ) :=
  corrected (segment 0 (2*radius r j)) (segment (-r) 0) (reference ℝ) z 0

def thickness (j : ℕ) := 1/(2:ℝ)^j

theorem range (j : ℕ) : thickness j ∈ Icc (0:ℝ) 1 := by
  unfold thickness
  exact ⟨by positivity,div_le_self zero_le_one (one_le_pow₀ (by norm_num))⟩

theorem width (r : ℝ) (j : ℕ) : radius r j * thickness j = r := by
  unfold radius thickness
  field_simp

theorem inner_step (p : 0 < r) (h : -1 < z) (j : ℕ) :
    left r z j - left r z (j+1) =
      RemoteInterval.residual (segment 0 (thickness j)) (segment 2 4)
        (segment (thickness j) 2) (scale (reference ℝ) (radius r j)) z 1 := by
  have b := range j
  have s := (inside b).cuts
  have a : Band.union (segment 0 (thickness j)) (segment (thickness j) 2) =
      segment 0 2 := by
    apply IntervalTransport.ext
    ext x
    simp only [IntervalShells.segment,Band.union,mem_union,mem_Ico,mem_Icc] at *
    grind
  have e : combined (segment 0 (thickness j)) (segment 2 4)
      (segment (thickness j) 2) = segment 0 4 := by
    apply IntervalTransport.ext
    ext x
    simp only [IntervalShells.segment,Band.union,combined,mem_union,mem_Ico,mem_Icc] at *
    grind
  have g : 0 < radius r j := by unfold radius; positivity
  rw [IntervalTransport.interior s,a,e,rescale h g.ne',rescale h g.ne']
  simp only [scale_segment g,mul_zero,width,left,
    show radius r j * 4 = 2 * radius r (j+1) by unfold radius; ring,
    show radius r j * 2 = 2 * radius r j by ring]

theorem outer_step (p : 0 < r) (h : -1 < z) (j : ℕ) :
    right r z j - right r z (j+1) =
      RemoteInterval.residual (segment (-thickness j) 0) (segment 2 4)
        (segment 0 2) (scale (reference ℝ) (radius r j)) z 0 := by
  have g : 0 < radius r j := by unfold radius; positivity
  have a : Band.union (segment 2 4) (segment 0 2) = segment 0 4 := by
    apply IntervalTransport.ext
    ext x
    simp only [IntervalShells.segment,Band.union,mem_union,mem_Ico]
    grind
  rw [IntervalTransport.exterior (outside (range j)).cuts,a,rescale h g.ne',rescale h g.ne']
  simp only [scale_segment g,mul_zero,mul_neg,width,right,
    show radius r j * 4 = 2 * radius r (j+1) by unfold radius; ring,
    show radius r j * 2 = 2 * radius r j by ring]

def outerTail (r z : ℝ) (j : ℕ) :=
  let H := segment (-(2 * radius r j)) (-radius r j)
  corrected (segment 0 0) H (reference ℝ) z 0 -
    corrected (segment 0 (2*r)) H (reference ℝ) z 0

theorem tail_step (p : 0 < r) (h : -1 < z) (j : ℕ) :
    outerTail r z j =
      RemoteInterval.residual (segment (-2) (-1)) (segment 0 (2*thickness j))
        (segment 0 0) (scale (reference ℝ) (radius r j)) z 0 := by
  have g : 0 < radius r j := by unfold radius; positivity
  have a : Band.union (segment 0 (2*thickness j)) (segment 0 0) =
      segment 0 (2*thickness j) := by
    apply IntervalTransport.ext
    ext x
    simp [IntervalShells.segment,Band.union]
  rw [IntervalTransport.exterior (IntervalShells.tail (range j)).cuts,a,rescale h g.ne',
    rescale h g.ne']
  simp only [scale_segment g,mul_zero,mul_neg,mul_one,outerTail,
    show radius r j * (2 * thickness j) = 2*r by rw [mul_left_comm,width],
    show radius r j * 2 = 2 * radius r j by ring]

theorem telescope {f g : ℕ → ℂ} {B : ℝ} (e : ∀ i, f i - f (i+1) = g i)
    (b : Summable g ∧ ‖∑' i, g i‖ ≤ B) :
    ∃ w, Tendsto f atTop (𝓝 w) ∧ ‖f 0 - w‖ ≤ B := by
  refine ⟨f 0 - ∑' i, g i,?_,by rw [sub_sub_cancel]; exact b.2⟩
  have l := (tendsto_const_nhds (x := f 0)).sub b.1.hasSum.tendsto_sum_nat
  simp only [← e,Finset.sum_range_sub',sub_sub_cancel] at l
  simpa only [← e] using l

/-- The same exponent controls the two near intervals when the far endpoint
recedes, and the sum over the entire exterior beyond the near intervals. -/
theorem limits :
    ∃ k A : ℝ, 0 < k ∧ 0 ≤ A ∧
    ∀ r : ℝ, 1 ≤ r → ∀ z : ℝ, -1 < z →
      (∃ w, Tendsto (left r z) atTop (𝓝 w) ∧
        ‖left r z 0 - w‖ ≤ A*r^(-k)*budget z 1) ∧
      (∃ w, Tendsto (right r z) atTop (𝓝 w) ∧
        ‖right r z 0 - w‖ ≤ A*r^(-k)*budget z 0) ∧
      Summable (outerTail r z) ∧ ‖∑' j, outerTail r z j‖ ≤ A*r^(-k)*budget z 0 := by
  obtain ⟨k,A,c,d,b⟩ := IntervalShells.summable
  refine ⟨k,A,c,d,?_⟩
  intro r l z h
  have p := zero_lt_one.trans_le l
  have i : (1:ℝ) ∈ unit := ⟨zero_le_one,le_rfl⟩
  have o : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
  refine ⟨telescope (inner_step p h) ?_, telescope (outer_step p h) ?_, ?_⟩
  · exact b (fun j => segment 0 (thickness j)) (fun _ => segment 2 4)
      (fun j => segment (thickness j) 2) (fun j => inside (range j)) r l z h 1 i
  · exact b (fun j => segment (-thickness j) 0) (fun _ => segment 2 4)
      (fun _ => segment 0 2) (fun j => outside (range j)) r l z h 0 o
  · rw [funext (tail_step p h)]
    exact b (fun _ => segment (-2) (-1)) (fun j => segment 0 (2*thickness j))
      (fun _ => segment 0 0) (fun j => IntervalShells.tail (range j)) r l z h 0 o

end Continuum.IntervalSteps
