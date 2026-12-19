module

public import Dipolar.ReferencePolynomial

/-!
# The reference inequality on the closed rectangles

The projective coordinates cover the interior and the lower
boundaries. Continuity of the original trigonometric sums supplies
the two missing edges.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Dipolar.WindowProfile Dipolar.OffsetMix
open Dipolar.OddMesh Dipolar.Frequency

namespace Dipolar.ClosedReference

variable {q : Zone} {x y d : ℝ}

theorem extend {l r : ℝ} {f : ℝ → ℝ} (c : Continuous f) (b : l < r) (h : 0 < r)
    (p : l ≤ x^2) (t : x^2 ≤ r) (e : ∀ z : ℝ, l ≤ z^2 → z^2 < r → 0 ≤ f z) :
    0 ≤ f x := by
  rcases t.eq_or_lt with i|i
  · have k : Tendsto (fun a : ℝ => a*x) (𝓝[<] 1) (𝓝 x) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s:=Iio (1:ℝ)) (tendsto_id.mul_const x : Tendsto _ (𝓝 (1:ℝ)) (𝓝 (1*x))))
    have m : l < x^2 := by rwa [i]
    apply ge_of_tendsto ((c.tendsto x).comp k)
    have a := (k.pow 2).eventually_const_lt m
    have j : ∀ᶠ v : ℝ in 𝓝[<] 1, v < 1 := self_mem_nhdsWithin
    have g := (tendsto_nhdsWithin_of_tendsto_nhds (s:=Iio (1:ℝ))
      (tendsto_id : Tendsto id (𝓝 (1:ℝ)) (𝓝 1))).eventually_const_lt (by norm_num : (0:ℝ)<1)
    filter_upwards [a,j,g] with v l' r' p'
    refine e _ l'.le ?_
    change 0 < v at p'
    rw [mul_pow,← i]
    exact mul_lt_of_lt_one_left (by rwa [i])
      (by nlinarith only [r',p'])
  · exact e _ p i

def margin (q : Zone) (d x y : ℝ) := mean 96 (value q x y d) - target q*area x y

theorem continuous (q : Zone) (d : ℝ) {X Y : ℝ → ℝ} (a : Continuous X) (b : Continuous Y) :
    Continuous (fun z => margin q d (X z) (Y z)) := by
  unfold margin mean sample value price area gap drop z
  cases q <;> simp only [fee,drop] <;> fun_prop

theorem interior (e : d = 0 ∨ d = 1/256) (i : (lowX q:ℝ) ≤ x^2) (j : x^2 < topX q)
    (a : (lowY q:ℝ) ≤ y^2) (b : y^2 < 10) : 0 ≤ margin q d x y := by
  have g : Inside q x y := ⟨i,j.le,a,b.le⟩
  apply sub_nonneg.mpr
  apply TaylorMesh.reference g (by rcases e with rfl|rfl <;> norm_num)
  rcases e with rfl|rfl
  · simpa using ReferencePolynomial.positive (by decide : 0 ≤ 1) i j a b
  · simpa using ReferencePolynomial.positive (by decide : 1 ≤ 1) i j a b

theorem certified : ReferenceReduction.Certificate := by
  intro q x y p d e
  have b : (lowX q:ℝ) < topX q := by cases q <;> norm_num [lowX,topX]
  have v : (lowY q:ℝ) < 10 := by cases q <;> norm_num [lowY]
  apply sub_nonneg.mp
  change 0 ≤ margin q d x y
  refine extend (x:=x) (f:=fun z => margin q d z y) (continuous q d continuous_id' (continuous_const (y:=y))) b
    (by cases q <;> norm_num [topX]) p.left p.right ?_
  intro z i j
  exact extend (x:=y) (f:=margin q d z) (continuous q d (continuous_const (y:=z)) continuous_id') v (by norm_num) p.bottom p.top
    (fun _ => interior e i j)

theorem wide (h : ℕ) (w : 32 ≤ h) : NodeWindow.Tests h :=
  ReferenceReduction.reduction certified w

end Dipolar.ClosedReference
