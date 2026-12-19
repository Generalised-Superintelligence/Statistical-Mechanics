module

public import Continuum.SlabScale

/-!
# Separating the tangential trace limit from the large-width limit
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory Function
open scoped Classical InnerProductSpace ENNReal Pointwise
open Continuum.GraphWindow (Smooth)
open Continuum.GraphTube (Thin)
open Continuum.Band (Window move)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Directions (Sphere)
open Continuum.WindowVariation (Variation)
open Continuum.Rectangles (box)
open Continuum.PlaneMask (mask below)
open Continuum.TwoFaces (flip pair total)
open Continuum.MixedWindow (Cuts combined)
open Continuum.UniformMixed (Gap)
open Continuum.MixedSlice (diff remainder)
open Continuum.MixedBound (Control)
open Continuum.AxisSlab (outer slab first last middle)
open Continuum.WidthOperator (Valid applyAll slope delta)
open Continuum.WidthChange (Curvature second)
open Continuum.AxisSection (axis sectionValue)
open Continuum.NormalMix (energy)
open Continuum.FaceScale (density)
open Continuum.SlabIncrement (sample)
open Continuum.SlabScale (slabValue)
open Continuum.GraphWeights (Partition)
open Continuum.GraphWindow (Patch)
open Continuum.ProjectedArea (half)
namespace Continuum.SlabLimit

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X Y Z Γ W : Window E} {n : ℕ} {α η K R M r s t a L : ℝ}
variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
variable {w : ι → ℝ} {i : ι} {u : Sphere E}

def area (i : ι) (w : ι → ℝ) := ∏ j ∈ Finset.univ.erase i, w j

def sectionBox (w : ι → ℝ) (i : ι) (L r : ℝ) :=
  box b (update (r • w) i L)

def Law (α : ℝ) (Γ : Window E) (n : ℕ) (i : ι) (F : ℝ → ℝ) :=
  ∀ L : ℝ, 1 ≤ L → ∀ w, Valid w →
    Tendsto (fun r : ℝ => value α (sectionBox b w i L r) Γ / r^n) atTop (𝓝 (area i w * F L))

variable {F : ℝ → ℝ}

theorem rescale (p : 0 < α) (Γ : Window E) (w : ι → ℝ) (i : ι)
    (L : ℝ) (l : 0 < r) :
    sectionValue b α (scale Γ r) w i (L/r) = value α (sectionBox b w i L r) Γ := by
  have e : r • update w i (L/r) = update (r • w) i L := by
    ext j
    by_cases a : j = i
    · subst j
      rw [Pi.smul_apply,smul_eq_mul,update_self,update_self,mul_div_cancel₀ _ l.ne']
    simp [a]
  rw [sectionValue,← ScalarChange.dilation l.ne' p,Rectangles.scale_box b _ l,e]
  rfl

theorem volume (p : 0 < α) (d : Module.finrank ℝ E = n+1) (h : Law b α Γ n i F)
    (l : 1 ≤ L) (v : Valid w) :
    Tendsto (fun r : ℝ => sample b α (scale Γ r) i (L/r) w / r^n) atTop
      (𝓝 ((∏ j, w j)*F L)) := by
  have j := ((h L l w v).const_mul (w i)).sub
    ((EntropyDensity.remainder (box b w) Γ p).const_mul L)
  rw [mul_zero,sub_zero,← mul_assoc,area,Finset.mul_prod_erase _ _
    (Finset.mem_univ i),d] at j
  apply j.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r q
  simp only [sample,rescale b p Γ w i L q,energy,pow_succ]
  field_simp

theorem limit (p : 0 < α) (d : Module.finrank ℝ E = n+1)
    (h : Law b α Γ n i F) (l : 1 ≤ L) :
    Tendsto (slabValue b α Γ n i L) atTop (𝓝 (F L)) := by
  let B (r : ℝ) (w : ι → ℝ) := sample b α (scale Γ r) i (L/r) w / r^n
  let G (w : ι → ℝ) := (∏ j, w j)*F L
  have j := WidthOperator.all_limit (B:=B) (F:=G) (f:=atTop)
    (fun w v => volume b p d h l v)
  rw [show G = (fun w : ι → ℝ => (∏ j, w j)*F L) from rfl,WidthOperator.volume] at j
  apply j.congr'
  refine Eventually.of_forall fun r => ?_
  simp only [B,slabValue,applyAll,div_eq_inv_mul,WidthOperator.factor]

theorem compare (p : 0 < α) (s : Smooth Γ.region) (d : Module.finrank ℝ E = n+1)
    (h : Law b α Γ n i F) :
    ∃ η K : ℝ, 0 < η ∧ ∀ L : ℝ, 1 ≤ L →
      |density b α Γ n L (axis b i) - F L| ≤ K*L^(-η) := by
  obtain ⟨η,K,u,k,g⟩ := NormalMix.uniform b p s d
  let C := 4^Fintype.card ι * (5*K)
  refine ⟨η,2^Fintype.card ι*K + C/(1-2^(-η)),u,?_⟩
  intro L j
  have l := zero_lt_one.trans_le j
  have m : |density b α Γ n L (axis b i) - slabValue b α Γ n i L L| ≤
      (2^Fintype.card ι*K)*L^(-η) := by
    rw [density,slabValue,div_self l.ne',← sub_div,abs_div,abs_of_pos (by positivity : 0 < L^n),
      div_le_iff₀ (by positivity)]
    exact (SlabIncrement.compare b p (g j) (by positivity) i).trans_eq (by ring)
  let f (t : ℝ) := slabValue b α Γ n i L (L*t)
  have z : Tendsto f atTop (𝓝 (F L)) :=
    (limit b p d h j).comp (tendsto_id.const_mul_atTop l)
  have a {t : ℝ} (v : 0 < t) (w : 1 ≤ 1*t) :
      |f (2*t)-f t| ≤ (C*L^(-η))*(1*t)^(-η) := by
    rw [one_mul] at w
    have y := one_le_mul_of_one_le_of_one_le j w
    unfold f
    rw [mul_left_comm L]
    refine (SlabScale.step b p Γ i d (by positivity) (mul_pos l v) l.le
      (le_mul_of_one_le_right l.le w) (g y)).trans_eq ?_
    rw [one_mul,Real.mul_rpow l.le v.le]
    unfold C
    field_simp
  have e := BoxLocalization.telescope z u zero_lt_one zero_lt_one (by norm_num) a
  rw [show f 1 = slabValue b α Γ n i L L by simp [f],one_mul,Real.one_rpow,mul_one] at e
  exact (abs_sub_le _ _ _).trans ((add_le_add m e).trans_eq (by ring))

end Continuum.SlabLimit
