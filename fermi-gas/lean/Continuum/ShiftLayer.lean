module

public import Continuum.GraphShift

/-!
# Volume lost under translation, measured on graph lines
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal Pointwise
open Continuum.GraphWindow (Graph Smooth Patch foot)
open Continuum.GraphAtlas (Atlas)
open Continuum.GraphTaylor (normal)
open Continuum.HeightIntegral (strip fibres)
open Continuum.GraphTube (tube Thin)
open Continuum.Band (Window)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Directions (Sphere)
open Continuum.GraphWeights (Good Partition)
open Continuum.SurfacePatch (base direction jac weight)
open Continuum.GraphLayer (Layer width segment line)
open Continuum.LocalFibres (Fits portion)
open Continuum.GraphArea (area)
open Continuum.Dilation (leave loss)
open Continuum.Band (finite)
namespace Continuum.ShiftLayer

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {φ ψ : Sphere E → ℝ}

variable {F : E → ℝ} {R A : ℝ}

variable {D Γ : Window E} {v : E} {α : ℝ} {n : ℕ}

def mark (U : Set E) (w : E) := (leave U w).indicator (fun _ => (1:ℝ))

def flux (v : E) (u : Sphere E) := max ⟪(u:E),v⟫_ℝ 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous (v : E) : Continuous (flux v) := by unfold flux;fun_prop

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable (D : Window E) (w : E) : MeasurableSet (leave D.region w) :=
  D.measurable.diff (D.measurable.preimage (by fun_prop))

theorem mass (D : Window E) (w : E) : (∫ z, mark D.region w z) = loss volume D.region w :=
  integral_indicator_one (measurable D w)

theorem layer (D : Window E) (p : 0 < t) (k : ‖v‖ ≤ 1) :
    Layer D.region 1 t 1 (mark D.region (t • v)) := by
  have m := measurable D (t • v)
  refine ⟨measurable_const.indicator m,(integrable_indicator_iff m).mpr
    (integrableOn_const (measure_ne_top_of_subset sdiff_subset (finite D).ne)),?_,?_⟩
  · intro z
    simp only [mark,indicator]
    split <;> norm_num
  intro z h
  have i : z ∈ leave D.region (t • v) := of_not_not (fun j => h (indicator_of_notMem j _))
  have u : dist (t • v+z) z ≤ t*1 := by
    rw [dist_add_self_left,norm_smul,Real.norm_eq_abs,abs_of_pos p]
    exact mul_le_mul_of_nonneg_left k p.le
  exact (TubeVariation.crossing (y := t • v+z) i.1 i.2 le_rfl u).2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem zero (a : y ∈ base P) (p : 0 < t) (b : t*width P 1 ≤ P.r)
    (k : s ∈ segment P 1) : line P t y s ∈ U ↔ s < 0 := by
  have h := GraphShift.side a p (v := 0) (by simp : ‖(0:E)‖ ≤ 1) b k
  simpa only [GraphShift.slope,smul_zero,add_zero,GraphWindow.level,zero_div,zero_add] using h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem line_loss (a : y ∈ base P) (p : 0 < t) (w : ‖v‖ ≤ 1)
    (b : t*width P 1 ≤ P.r) :
    (∫ s in segment P 1, mark U (t • v) (line P t y s)) = max (GraphShift.slope P y v t) 0 := by
  let c := GraphShift.slope P y v t
  have e : Ico (-c) 0 ⊆ segment P 1 := by
    have i := GraphShift.range a p w b
    intro s j
    exact ⟨(neg_le_neg ((le_abs_self c).trans i)).trans j.1,
      j.2.le.trans (zero_le_one.trans (GraphShift.width_le P zero_le_one))⟩
  have g (s : ℝ) (k : s ∈ segment P 1) :
      mark U (t • v) (line P t y s) = (Ico (-c) 0).indicator (fun _ => (1:ℝ)) s := by
    have i : line P t y s ∈ leave U (t • v) ↔ s ∈ Ico (-c) 0 := by
      rw [leave,Set.mem_sdiff,mem_preimage,zero a p b k,add_comm (t • v),GraphShift.side a p w b k]
      change s < 0 ∧ ¬c+s < 0 ↔ -c ≤ s ∧ s < 0
      constructor <;> rintro ⟨l,m⟩ <;> constructor <;> linarith
    simp [mark,indicator,i]
  calc
    _ = ∫ s in segment P 1, (Ico (-c) 0).indicator (fun _ => (1:ℝ)) s :=
      setIntegral_congr_fun measurableSet_Icc g
    _ = _ := by
      rw [integral_indicator measurableSet_Ico,Measure.restrict_restrict measurableSet_Ico,
        inter_eq_left.mpr e,setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ico,
        zero_sub,neg_neg]

omit [MeasurableSpace E] [BorelSpace E] in
theorem fits (P : Patch U) (p : 0 < t) (w : ‖v‖ ≤ 1) (b : t*width P 1 ≤ P.r) :
    Fits P 1 t (mark U (t • v)) (flux v) (P.K*t) := by
  intro y a
  have q := GraphShift.quadratic a p w b
  rw [one_pow,mul_one] at q
  rw [line_loss a p w b,flux,mul_max_of_nonneg _ _ (show 0 ≤ jac P (foot P.G y) from norm_nonneg _),mul_zero]
  have i := (LipschitzWith.id.max_const (0:ℝ)).dist_le_mul
    (GraphShift.slope P y v t) (jac P (foot P.G y)*⟪(direction P y:E),v⟫_ℝ)
  simp only [id,NNReal.coe_one,one_mul,Real.dist_eq] at i
  exact i.trans q

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem small (S : Finset (Patch U)) (R : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ P ∈ S, t*width P R ≤ P.r := by
  refine (eventually_all_finset S).mpr ?_
  intro P _
  have g : Tendsto (fun t : ℝ => t*width P R) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_right nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).mul_const (width P R))
  exact (g.eventually (gt_mem_nhds P.pos)).mono fun _ i => le_of_lt i

theorem asymptotic {S : Finset (Patch D.region)} (a : Partition S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v : E, ‖v‖ ≤ 1 →
      |loss volume D.region (t • v) / t - ∫ u, flux v u ∂area a| ≤ C*t := by
  obtain ⟨C,c,q⟩ := SurfaceTransfer.bound a zero_lt_one (fun P => (P.K:ℝ))
  refine ⟨C,c,?_⟩
  filter_upwards [self_mem_nhdsWithin,q,small S 1] with t p h b
  intro v w
  rw [← mass]
  exact h (le_of_lt p) (mul_one t).le (layer D p w) (continuous v)
    (fun P j => fits P p w (b P j))

end Continuum.ShiftLayer
