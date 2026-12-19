module

public import Continuum.IntervalSteps

/-!
# Interior and exterior parts of the centered interval trace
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
open Continuum.IntervalTransport (corrected sample)
open Continuum.IntervalSteps (radius outerTail)
open Continuum.RemoteInterval (referenceShift budget)
namespace Continuum.IntervalBalance

variable {r z a b c : ℝ}

def core (r : ℝ) := segment 0 (2*r)
def pos (r : ℝ) := segment 0 r
def neg (r : ℝ) := segment (-r) 0

def gain (D X : Window ℝ) (z : ℝ) :=
  (1+z) • sample D X (reference ℝ) z - sample D X (reference ℝ) 0

def loss (D X : Window ℝ) (z : ℝ) :=
  sample D X (reference ℝ) 0 - sample D X (reference ℝ) z

def center (f : ℝ → ℂ) (z : ℝ) :=
  f z - Real.log (1+z) • f referenceShift

def interiorPart (r z : ℝ) (j : ℕ) :=
  center (gain (core (radius r j)) (pos r)) z

def exteriorPart (r z : ℝ) (j : ℕ) :=
  center (loss (core (radius r j)) (neg r)) z

def exteriorSum (r z : ℝ) (j : ℕ) :=
  center (loss (core r) (neg (radius r j))) z

theorem base (D E X : Window ℝ) :
    sample D X (reference ℝ) 0 = sample E X (reference ℝ) 0 := by
  unfold sample
  have h (A : Window ℝ) : (0:ℝ) • kernel (reference ℝ) A = 0 :=
    zero_smul ℝ (kernel (reference ℝ) A)
  rw [h,h]

theorem empty (X : Window ℝ) (z : ℝ) :
    sample (segment 0 0) X (reference ℝ) z = sample (segment 0 0) X (reference ℝ) 0 := by
  let O := segment 0 0
  have e : Band.union O O = O := by
    apply IntervalTransport.ext
    simp [Band.union]
  have j : Disjoint O.region O.region := by simp [O,IntervalShells.segment]
  have h := SignedDuality.union O O (reference ℝ) j
  rw [e] at h
  have k : kernel (reference ℝ) O = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
  unfold sample
  have h' (t : ℝ) : t • (0 : Dom (reference ℝ) →L[ℂ] Dom (reference ℝ)) = 0 := by
    ext x
    simp
  rw [k,h',h']

theorem add (D : Window ℝ) (z : ℝ) (l : a ≤ b) (m : b ≤ c) :
    sample D (segment a c) (reference ℝ) z = sample D (segment a b) (reference ℝ) z +
      sample D (segment b c) (reference ℝ) z := by
  let X := segment a b
  let Y := segment b c
  let Γ := reference ℝ
  have e : Band.union X Y = segment a c := by
    apply IntervalTransport.ext
    ext x
    simp only [X,Y,Band.union,IntervalShells.segment,mem_union,mem_Ico]
    grind
  have h : Disjoint X.region Y.region := by
    simp only [X,Y,IntervalShells.segment,Set.disjoint_left,mem_Ico]
    grind
  have i := SignedDuality.union X Y Γ h
  rw [e] at i
  have j : TraceWeight.Represents (kernel Γ (segment a c)) (weightOf (segment a c) Γ) :=
    SignedDuality.represents _ _
  rw [i] at j
  have u := TraceWeight.unique j (TraceWeight.add (SignedDuality.represents X Γ)
    (SignedDuality.represents Y Γ))
  unfold sample
  rw [u]
  rfl

theorem loss_add (D : Window ℝ) (z : ℝ) (l : a ≤ b) (m : b ≤ c) :
    loss D (segment a c) z = loss D (segment a b) z + loss D (segment b c) z := by
  unfold loss
  rw [add D 0 l m,add D z l m]
  abel

theorem gain_add (D : Window ℝ) (z : ℝ) (l : a ≤ b) (m : b ≤ c) :
    gain D (segment a c) z = gain D (segment a b) z + gain D (segment b c) z := by
  unfold gain
  rw [add D 0 l m,add D z l m,smul_add]
  abel

def offset (X : Window ℝ) (z : ℝ) :=
  center (fun _ => sample (segment 0 0) X (reference ℝ) 0) z

theorem gain_eq (r z : ℝ) (j : ℕ) :
    interiorPart r z j = IntervalSteps.left r z j - offset (pos r) z := by
  unfold interiorPart offset center gain IntervalSteps.left corrected
  simp only [one_mul,smul_sub,core,pos]
  rw [base _ (segment 0 0) (segment 0 r)]
  abel

theorem loss_eq (D X : Window ℝ) (z : ℝ) :
    center (loss D X) z = corrected (segment 0 0) X (reference ℝ) z 0 -
      corrected D X (reference ℝ) z 0 := by
  unfold center loss corrected
  rw [base D (segment 0 0) X,empty X z,empty X referenceShift]
  simp only [zero_mul,add_zero,one_smul,smul_sub]
  abel

theorem tail (p : 0 < r) (z : ℝ) (j : ℕ) :
    outerTail r z j = exteriorSum r z (j+1) - exteriorSum r z j := by
  have u : 0 < radius r j := by unfold radius; positivity
  have e : radius r (j+1) = 2 * radius r j := by unfold radius; ring
  have l : -(2*radius r j) ≤ -radius r j := by linarith
  have m : -radius r j ≤ 0 := by linarith
  unfold outerTail
  rw [← loss_eq]
  simp only [exteriorSum,center,neg,e,loss_add _ _ l m,smul_add]
  abel

theorem exterior_sum (p : 0 < r) (s : Summable (outerTail r z)) :
    Tendsto (exteriorSum r z) atTop (𝓝 (exteriorPart r z 0 + ∑' j, outerTail r z j)) := by
  have h := (tendsto_const_nhds (x := exteriorPart r z 0)).add s.hasSum.tendsto_sum_nat
  have k : exteriorPart r z 0 = exteriorSum r z 0 := by
    simp [exteriorPart,exteriorSum,radius]
  have t (n : ℕ) : exteriorPart r z 0 + ∑ j ∈ Finset.range n, outerTail r z j =
      exteriorSum r z n := by
    simp only [tail p,Finset.sum_range_sub,k]
    abel
  simpa only [t] using h

end Continuum.IntervalBalance
