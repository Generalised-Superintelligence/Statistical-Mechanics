module

public import Lattice.MultiLossMaximum

/-!
# Exit sets for a finite family of translations
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal Pointwise
open Continuum.Band (Window finite)
open Continuum.GraphWindow (Patch foot)
open Continuum.GraphLayer (Layer width segment line)
open Continuum.SurfacePatch (base jac direction)
open Continuum.LocalFibres (Fits)
namespace Lattice.MultiLoss

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {P : Patch U} {x y : E} {t s R : ℝ}

def exit (U : Set E) (V : Finset E) : Set E :=
  {x | x ∈ U ∧ ∃ v ∈ V, x+v ∉ U}

def mark (U : Set E) (V : Finset E) : E → ℝ :=
  (exit U V).indicator (fun _ => 1)

omit [InnerProductSpace ℝ E] in
theorem exit_subset (U : Set E) (V : Finset E) : exit U V ⊆ U :=
  fun _ hx => hx.1

omit [InnerProductSpace ℝ E] in
theorem exit_union (U : Set E) (V : Finset E) :
    exit U V = ⋃ v ∈ V, Continuum.Dilation.leave U v := by
  ext x
  simp only [mem_iUnion,exit,mem_ofPred_eq,Continuum.Dilation.leave,Set.mem_sdiff,mem_preimage]
  constructor
  · rintro ⟨a,v,b,c⟩
    exact ⟨v,b,a,by rwa [add_comm]⟩
  rintro ⟨v,b,a,c⟩
  exact ⟨a,v,b,by rwa [add_comm]⟩

theorem mem_scaled (V : Finset E) :
    x ∈ exit U (V.image (fun v => t • v)) ↔ x ∈ U ∧ ∃ v ∈ V, x+t • v ∉ U := by
  constructor
  · rintro ⟨a,v,b,c⟩
    obtain ⟨w,k,rfl⟩ := Finset.mem_image.mp b
    exact ⟨a,w,k,c⟩
  rintro ⟨a,v,b,c⟩
  exact ⟨a,t • v,Finset.mem_image_of_mem _ b,c⟩

theorem exit_scaled (U : Set E) (V : Finset E) (t : ℝ) :
    exit U (V.image (fun v => t • v)) = ⋃ v ∈ V, Continuum.Dilation.leave U (t • v) := by
  ext x
  rw [mem_scaled V]
  simp only [mem_iUnion,Continuum.Dilation.leave,Set.mem_sdiff,mem_preimage]
  constructor
  · rintro ⟨a,v,b,c⟩
    exact ⟨v,b,a,by rwa [add_comm]⟩
  rintro ⟨v,b,a,c⟩
  exact ⟨a,v,b,by rwa [add_comm]⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Window E}

def loss (U : Set E) (V : Finset E) := volume.real (exit U V)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem measured (D : Window E) (V : Finset E) :
    MeasurableSet (exit D.region V) := by
  rw [exit_union]
  exact V.measurableSet_biUnion (fun v _ => Continuum.ShiftLayer.measurable D v)

theorem mass (D : Window E) (V : Finset E) :
    (∫ x, mark D.region V x) = loss D.region V :=
  integral_indicator_one (measured D V)

theorem layer (D : Window E) (V : Finset E) (p : 0 < t)
    (w : ∀ v ∈ V, ‖v‖ ≤ R) :
    Layer D.region R t 1 (mark D.region (V.image (fun v => t • v))) := by
  have m := measured D (V.image (fun v => t • v))
  refine ⟨measurable_const.indicator m,(integrable_indicator_iff m).mpr
    (integrableOn_const (measure_ne_top_of_subset (exit_subset ..) (finite D).ne)),?_,?_⟩
  · intro z
    by_cases h : z ∈ exit D.region (V.image (fun v => t • v)) <;> simp [mark,h]
  intro z h
  have j : z ∈ exit D.region (V.image (fun v => t • v)) :=
    of_not_not (fun k => h (indicator_of_notMem k _))
  obtain ⟨a,v,b,c⟩ := (mem_scaled V).mp j
  have z' : dist (z+t • v) z ≤ t*R := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos p]
    exact mul_le_mul_of_nonneg_left (w v b) p.le
  exact (Continuum.TubeVariation.crossing (y := z+t • v) a c le_rfl z').2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem line_zero (a : y ∈ base P) (p : 0 < t) (r : 0 ≤ R)
    (b : t*width P R ≤ P.r) (k : s ∈ segment P R) :
    line P t y s ∈ U ↔ s < 0 := by
  have h := Continuum.GraphShift.side a p (v:=0) (by simpa using r : ‖(0:E)‖ ≤ R) b k
  simpa only [Continuum.GraphShift.slope,smul_zero,add_zero,Continuum.GraphWindow.level,
    zero_div,zero_add] using h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem line_loss (V : Finset E) (a : y ∈ base P) (p : 0 < t) (r : 0 < R)
    (w : ∀ v ∈ V, ‖v‖ ≤ R) (b : t*width P R ≤ P.r) :
    (∫ s in segment P R, mark U (V.image (fun v => t • v)) (line P t y s)) =
      maximum V (fun v => Continuum.GraphShift.slope P y v t) := by
  let f := fun v => Continuum.GraphShift.slope P y v t
  let M := maximum V f
  have hM : 0 ≤ M := maximum_nonneg V f
  have W : 0 ≤ width P R := r.le.trans (Continuum.GraphShift.width_le P r.le)
  have M_le : M ≤ width P R := maximum_le _ _ W (fun v hv =>
    (le_abs_self _).trans (Continuum.GraphShift.range a p (w v hv) b))
  have e : Ico (-M) 0 ⊆ segment P R := by
    intro s h
    exact ⟨(neg_le_neg M_le).trans h.1,h.2.le.trans W⟩
  have g (s : ℝ) (k : s ∈ segment P R) :
      mark U (V.image (fun v => t • v)) (line P t y s) =
        (Ico (-M) 0).indicator (fun _ => (1:ℝ)) s := by
    have z : line P t y s ∈ exit U (V.image (fun v => t • v)) ↔ s ∈ Ico (-M) 0 := by
      rw [mem_scaled V,line_zero a p r.le b k,mem_Ico]
      constructor
      · rintro ⟨h,v,hv,j⟩
        have q := (Continuum.GraphShift.side a p (w v hv) b k).not.mp j
        have z := le_maximum V f hv
        change ¬f v+s < 0 at q
        exact ⟨by linarith [le_of_not_gt q],h⟩
      rintro ⟨h,k'⟩
      have pos : 0 < M := by linarith
      rcases maximum_mem V f with e|⟨v,hv,j⟩
      · linarith
      refine ⟨k',v,hv,?_⟩
      apply (Continuum.GraphShift.side a p (w v hv) b k).not.mpr
      change ¬f v+s < 0
      linarith
    simp [mark,indicator,z]
  calc
    _ = ∫ s in segment P R, (Ico (-M) 0).indicator (fun _ => (1:ℝ)) s :=
      setIntegral_congr_fun measurableSet_Icc g
    _ = _ := by
      rw [integral_indicator measurableSet_Ico,Measure.restrict_restrict measurableSet_Ico,
        inter_eq_left.mpr e,setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ico,
        zero_sub,neg_neg,max_eq_left hM]

omit [MeasurableSpace E] [BorelSpace E] in
theorem fits (P : Patch U) (V : Finset E) (p : 0 < t) (r : 0 < R)
    (w : ∀ v ∈ V, ‖v‖ ≤ R) (b : t*width P R ≤ P.r) :
    Fits P R t (mark U (V.image (fun v => t • v))) (peak V) ((P.K:ℝ)*R^2*t) := by
  intro y a
  rw [line_loss V a p r w b]
  have j : 0 ≤ jac P (foot P.G y) := norm_nonneg _
  change |maximum V (fun v => Continuum.GraphShift.slope P y v t) -
    jac P (foot P.G y)*maximum V (fun v => ⟪(direction P y:E),v⟫_ℝ)| ≤ _
  rw [← maximum_scale V _ j]
  exact maximum_approx _ _ _ (by positivity) (fun v hv =>
    Continuum.GraphShift.quadratic a p (w v hv) b)

end Lattice.MultiLoss
