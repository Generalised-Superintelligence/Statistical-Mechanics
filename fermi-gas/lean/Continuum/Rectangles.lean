module

public import Continuum.EntropyDensity

/-!
# Half-open rectangles in an orthonormal frame
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace Metric
open scoped Classical Pointwise ENNReal NNReal
open Continuum.Band (Window move)
open Continuum.GraphWindow (Smooth)
open Continuum.GraphTube (Thin tube)
open Continuum.WindowVariation (Variation)
open Continuum.MixedWindow (Cuts mixed combined)
open Continuum.UniformMixed (Gap)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
namespace Continuum.Rectangles

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
variable {w v : ι → ℝ}

def cell (w : ι → ℝ) := {x : E | ∀ i, ⟪b i,x⟫_ℝ ∈ Ico 0 (w i)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem coordinates (w : ι → ℝ) :
    cell b w = (WithLp.ofLp ∘ b.repr) ⁻¹' univ.pi (fun i => Ico 0 (w i)) := by
  ext x
  simp [cell,Set.mem_pi,b.repr_apply_apply]

omit [FiniteDimensional ℝ E] in
theorem measured (w : ι → ℝ) : MeasurableSet (cell b w) := by
  rw [cell,ofPred_forall]
  exact MeasurableSet.iInter (fun i => measurableSet_Ico.preimage
    (show Measurable (fun x : E => ⟪b i,x⟫_ℝ) by fun_prop))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_le {x : E} (i : x ∈ cell b w) : ‖x‖ ≤ ∑ j, w j := by
  have q := norm_sum_le Finset.univ (fun j => b.repr x j • b j)
  rw [b.sum_repr] at q
  refine q.trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul,b.norm_eq_one,mul_one,Real.norm_eq_abs,b.repr_apply_apply,
    abs_of_nonneg (i j).1]
  exact (i j).2.le

def box (w : ι → ℝ) : Window E where
  region := cell b w
  measurable := measured b w
  bounded := (isBounded_closedBall (x := (0:E)) (r := ∑ j, w j)).subset
    (fun _ h => mem_closedBall.mpr ((dist_zero_right _).le.trans (norm_le b h)))

omit [FiniteDimensional ℝ E] in
theorem mono (h : w ≤ v) : (box b w).region ⊆ (box b v).region :=
  fun _ hx i => ⟨(hx i).1,lt_of_lt_of_le (hx i).2 (h i)⟩

theorem mass (p : 0 ≤ w) : volume.real (box b w).region = ∏ i, w i := by
  have a := (PiLp.volume_preserving_ofLp ι).comp b.measurePreserving_repr
  have k : MeasurableSet (univ.pi fun i => Ico 0 (w i)) := MeasurableSet.univ_pi
    (fun _ => measurableSet_Ico)
  change (volume (cell b w)).toReal = _
  rw [coordinates,a.measure_preimage k.nullMeasurableSet]
  simpa only [Pi.zero_apply, sub_zero] using Real.volume_pi_Ico_toReal (b := w) p

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem ext {X Y : Window E} (h : ∀ x, x ∈ X.region ↔ x ∈ Y.region) : X = Y := by
  have k := Set.ext h
  cases X
  cases Y
  congr

theorem scale_box (w : ι → ℝ) (p : 0 < t) :
    scale (box b w) t = box b (t • w) := by
  apply ext
  intro x
  change x ∈ t • cell b w ↔ _
  rw [mem_smul_set_iff_inv_smul_mem₀ p.ne']
  apply forall_congr'
  intro i
  simp only [mem_Ico,real_inner_smul_right,Pi.smul_apply,smul_eq_mul]
  rw [inv_mul_lt_iff₀ p]
  rw [mul_nonneg_iff_of_pos_left (inv_pos.mpr p)]

end Continuum.Rectangles
