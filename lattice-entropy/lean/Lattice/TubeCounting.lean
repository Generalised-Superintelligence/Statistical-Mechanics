module

public import Lattice.Atoms
public import Continuum.TubeVariation
public import Continuum.ProjectedArea
public import Lattice.BoundarySites

/-!
# Counting unstable sites through the boundary tube

All shifts of an unstable lattice site lie in the same enlarged
boundary tube. Exact shift averaging bounds the number of such sites
by the volume of the tube.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical Pointwise RealInnerProductSpace
open Lattice.Crystal Lattice.Sampling Lattice.Atoms
open Lattice.Rescale Lattice.ConvexSample Lattice.Symbol
open Continuum.GraphTube (tube Thin)
namespace Lattice.TubeCounting

variable {d : Type*} [Fintype d]

/-- If every point of each indicated half-open cell belongs to a
measurable region, the number of cells is bounded by its volume. -/
theorem card_le_volume (T : Set (d → ℝ)) (mT : MeasurableSet T)
    (fin : volume T < ⊤) (s : Finset (d → ℤ))
    (cover : ∀ n ∈ s, ∀ ψ ∈ unitCell, latticeCast n + ψ ∈ T) :
    (s.card : ℝ) ≤ (volume T).toReal := by
  have hm : MeasurableSet (unitCell : Set (d → ℝ)) :=
    .pi Set.countable_univ fun _ _ => measurableSet_Ico
  have one : volume (unitCell : Set (d → ℝ)) = 1 := by
    simp [unitCell,volume_pi,Measure.pi_pi]
  have h : (s.card : ENNReal) ≤ volume T := by
    rw [← shiftCount_integral T mT]
    calc
      _ = ∫⁻ _ in (unitCell : Set (d → ℝ)), (s.card : ENNReal) := by
        rw [setLIntegral_const,one,mul_one]
      _ ≤ _ := by
        apply setLIntegral_mono' hm
        intro ψ hψ
        have e : (s.card : ENNReal) =
            ∑ n ∈ s, T.indicator (fun _ => (1 : ENNReal)) (latticeCast n + ψ) := by
          have v (n : d → ℤ) (hn : n ∈ s) :
              T.indicator (fun _ => (1 : ENNReal)) (latticeCast n + ψ) = 1 :=
            indicator_of_mem (cover n hn ψ hψ) _
          rw [Finset.sum_congr rfl v]
          simp
        rw [e,shiftCount]
        exact sum_le_tsum _
  simpa using ENNReal.toReal_mono fin.ne h

private theorem union_card_le_volume (T : Set (d → ℝ)) (mT : MeasurableSet T)
    (fin : volume T < ⊤) (A B : Finset (d → ℤ))
    (cover : ∀ n, (n ∈ A ∧ n ∉ B) ∨ (n ∈ B ∧ n ∉ A) →
      ∀ ψ ∈ unitCell, latticeCast n + ψ ∈ T) :
    ((A \ B).card : ℝ) + (B \ A).card ≤ (volume T).toReal := by
  have disjoint : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro n hA hB
    exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_sdiff.mp hB).1
  rw [← Nat.cast_add, ← Finset.card_union_of_disjoint disjoint]
  apply card_le_volume T mT fin
  intro n hn ψ hψ
  exact cover n (by simpa using hn) ψ hψ

/-- A positive bound on the Euclidean distance between any two shifts
of one lattice site. -/
def cellDiameter (d : Type*) [Fintype d] : ℝ := Real.sqrt (Fintype.card d) + 1

theorem cellDiameter_pos : 0 < cellDiameter d := by
  unfold cellDiameter
  positivity

theorem shift_dist (θ φ : d → ℝ) (hθ : θ ∈ unitCell) (hφ : φ ∈ unitCell) :
    ‖(WithLp.toLp 2 (θ-φ) : EuclideanSpace ℝ d)‖ ≤ cellDiameter d := by
  rw [EuclideanSpace.norm_eq]
  apply (Real.sqrt_le_sqrt ?_).trans (show Real.sqrt (Fintype.card d) ≤ cellDiameter d from by
    unfold cellDiameter; linarith)
  have b (i : d) : |θ i - φ i| ≤ 1 := by
    rcases hθ i (Set.mem_univ i) with ⟨a,b⟩
    rcases hφ i (Set.mem_univ i) with ⟨c,e⟩
    change 0 ≤ θ i at a
    change θ i < 1 at b
    change 0 ≤ φ i at c
    change φ i < 1 at e
    rw [abs_le]
    constructor <;> linarith
  calc
    _ ≤ ∑ i : d, (1 : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (b i) 2
    _ = _ := by simp

def point (L : ℝ) (n : d → ℤ) (θ : d → ℝ) : EuclideanSpace ℝ d :=
  WithLp.toLp 2 (L⁻¹ • (latticeCast n + θ))

omit [Fintype d] in
theorem point_mem {D : Set (d → ℝ)} {L : ℝ} (p : 0 < L) (n : d → ℤ) (θ : d → ℝ) :
    point L n θ ∈ region D ↔ latticeCast n + θ ∈ L • D := by
  change L⁻¹ • (latticeCast n + θ) ∈ D ↔ _
  rw [mem_smul_set_iff_inv_smul_mem₀ p.ne']

theorem point_dist {L : ℝ} (p : 0 < L) (n : d → ℤ)
    (θ φ : d → ℝ) (hθ : θ ∈ unitCell) (hφ : φ ∈ unitCell) :
    dist (point L n θ) (point L n φ) ≤ cellDiameter d / L := by
  rw [dist_eq_norm,point,point,← WithLp.toLp_sub,← smul_sub,add_sub_add_left_eq_sub,
    WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr p.le),
    div_eq_mul_inv,mul_comm (cellDiameter d)]
  exact mul_le_mul_of_nonneg_left (shift_dist θ φ hθ hφ) (inv_nonneg.mpr p.le)

/-- Tube in the original scale of the translated region. -/
def sampleTube (D : Set (d → ℝ)) (R L : ℝ) : Set (d → ℝ) :=
  L • ((WithLp.toLp 2 : (d → ℝ) → EuclideanSpace ℝ d) ⁻¹'
    tube (region D) (R + cellDiameter d) (2 * cellDiameter d / L))

theorem sampleTube_measurable (D : Set (d → ℝ)) (R : ℝ) {L : ℝ} (p : 0 < L) :
    MeasurableSet (sampleTube D R L) := by
  unfold sampleTube
  have e : L • ((WithLp.toLp 2 : (d → ℝ) → EuclideanSpace ℝ d) ⁻¹'
      tube (region D) (R + cellDiameter d) (2 * cellDiameter d / L)) =
      (fun x : d → ℝ => L⁻¹ • x) ⁻¹' ((WithLp.toLp 2 : (d → ℝ) → EuclideanSpace ℝ d) ⁻¹'
      tube (region D) (R + cellDiameter d) (2 * cellDiameter d / L)) := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ p.ne']
    rfl
  rw [e]
  apply MeasurableSet.preimage _ (by fun_prop)
  exact ((Continuum.GraphTube.compact _ _ _).measurableSet).preimage
    (PiLp.continuous_toLp 2 (fun _ : d => ℝ)).measurable

theorem sampleTube_volume (D : Set (d → ℝ)) (R : ℝ) {L : ℝ} (p : 0 < L) :
    volume (sampleTube D R L) =
      ENNReal.ofReal (L ^ Fintype.card d) *
      volume (tube (region D) (R + cellDiameter d) (2 * cellDiameter d / L)) := by
  unfold sampleTube
  rw [Measure.addHaar_smul_of_nonneg volume p.le,Module.finrank_pi]
  congr 1
  exact (PiLp.volume_preserving_toLp d).measure_preimage
    (Continuum.GraphTube.compact _ _ _).measurableSet.nullMeasurableSet

theorem sampleTube_finite (D : Set (d → ℝ)) (R : ℝ) {L : ℝ} (p : 0 < L) :
    volume (sampleTube D R L) < ⊤ := by
  rw [sampleTube_volume D R p]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (Continuum.GraphTube.finite _ _ _).lt_top

/-- An unstable site contributes its entire unit cell to the tube,
independently of the third shift. -/
theorem tube_covers_site (D : Set (d → ℝ)) (R : ℝ)
    (radius : ∀ x ∈ region D, ‖x‖ ≤ R) {L : ℝ} (p : 1 ≤ L) (n : d → ℤ)
    (θ φ ψ : d → ℝ) (hθ : θ ∈ unitCell) (hφ : φ ∈ unitCell) (hψ : ψ ∈ unitCell)
    (inside : latticeCast n + θ ∈ L • D)
    (outside : latticeCast n + φ ∉ L • D) :
    latticeCast n + ψ ∈ sampleTube D R L := by
  have pos : 0 < L := zero_lt_one.trans_le p
  have hi := (point_mem pos n θ).mpr inside
  have ho := fun h => outside ((point_mem pos n φ).mp h)
  have crossing := Continuum.TubeVariation.crossing hi ho (radius _ hi)
    (point_dist pos n φ θ hφ hθ)
  obtain ⟨_,z,hz,distz⟩ := crossing
  have bound : cellDiameter d / L ≤ cellDiameter d :=
    div_le_self (cellDiameter_pos (d := d)).le p
  rw [sampleTube,mem_smul_set_iff_inv_smul_mem₀ pos.ne']
  change point L n ψ ∈ tube (region D) (R + cellDiameter d) (2 * cellDiameter d / L)
  refine ⟨?_,z,hz,?_⟩
  · have a := dist_triangle (point L n ψ) (point L n θ) (0 : EuclideanSpace ℝ d)
    simp only [dist_zero_right] at a
    linarith [point_dist pos n ψ θ hψ hθ, radius _ hi]
  · have a := dist_triangle (point L n ψ) (point L n θ) z
    rw [mul_div_assoc]
    linarith [point_dist pos n ψ θ hψ hθ,distz]

/-- Uniform count of sites whose membership changes between two shifts.
No restrictions on the topology or shape of the cut enter this bound. -/
theorem changes (D : Set (d → ℝ)) (R : ℝ)
    (radius : ∀ x ∈ region D, ‖x‖ ≤ R) {L : ℝ} (p : 1 ≤ L)
    (A B : Finset (d → ℤ)) (θ φ : d → ℝ) (hθ : θ ∈ unitCell) (hφ : φ ∈ unitCell)
    (sampleA : ∀ n, n ∈ A ↔ latticeCast n + θ ∈ L • D)
    (sampleB : ∀ n, n ∈ B ↔ latticeCast n + φ ∈ L • D) :
    ((A \ B).card : ℝ) + (B \ A).card ≤ (volume (sampleTube D R L)).toReal := by
  have pos := zero_lt_one.trans_le p
  apply union_card_le_volume _ (sampleTube_measurable D R pos) (sampleTube_finite D R pos)
  intro n h ψ hψ
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact tube_covers_site D R radius p n θ φ ψ hθ hφ hψ
      ((sampleA n).mp a) (fun c => b ((sampleB n).mpr c))
  · exact tube_covers_site D R radius p n φ θ ψ hφ hθ hψ
      ((sampleB n).mp a) (fun c => b ((sampleA n).mpr c))


/-- The tube volume bound pays only a constant after the standard
area normalization. -/
theorem normalized_tube_bound (D : Set (d → ℝ)) {R K L : ℝ}
    (thin : Thin (region D) (R + cellDiameter d) K) (p : 1 ≤ L) :
    areaInv d L * (volume (sampleTube D R L)).toReal ≤ 2 * cellDiameter d * K := by
  have pos := zero_lt_one.trans_le p
  have ht := thin.2 (2 * cellDiameter d / L) (by positivity [cellDiameter_pos (d := d)])
  rw [sampleTube_volume D R pos,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  have eq : areaInv d L * (L ^ Fintype.card d *
      (volume (tube (region D) (R+cellDiameter d) (2*cellDiameter d/L))).toReal) =
      L * (volume (tube (region D) (R+cellDiameter d) (2*cellDiameter d/L))).toReal := by
    unfold areaInv
    field_simp
  rw [eq]
  apply (mul_le_mul_of_nonneg_left ht pos.le).trans
  apply le_of_eq
  field_simp

variable [Nonempty d]

omit [Nonempty d] in
private theorem area_nonneg {L : ℝ} (p : 1 ≤ L) : 0 ≤ areaInv d L := by
  unfold areaInv
  positivity

private theorem area_le_one {L : ℝ} (p : 1 ≤ L) : areaInv d L ≤ 1 := by
  rw [area_eq d (zero_lt_one.trans_le p)]
  refine Real.rpow_le_one_of_one_le_of_nonpos p ?_
  have h := Fintype.card_pos (α := d)
  have a : 1 ≤ (Fintype.card d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
  linarith

/-- For a smooth Euclidean boundary the normalized displacement discrepancy
is uniformly bounded at all lattice displacements, for every shift and
all scales at least one. -/
theorem smooth_bound (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) :
    ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ h : d → ℤ,
      |crossingDefect (L • D) (sites bnd L θ) (areaInv d L) h| ≤ C := by
  obtain ⟨R,rad⟩ := (Atoms.bounded bnd).exists_norm_le
  obtain ⟨K,thin⟩ := Continuum.GraphTube.thin (Atoms.bounded bnd) smooth (R+cellDiameter d)
  refine ⟨2*cellDiameter d*K+1,?_⟩
  intro L p θ hθ h
  have pos := zero_lt_one.trans_le p
  let V := (volume (sampleTube D R L)).toReal
  let M := ⌈V⌉₊
  have change (φ : d → ℝ) (hφ : φ ∈ unitCell) :
      (sites bnd L θ \ sites bnd L φ).card + (sites bnd L φ \ sites bnd L θ).card ≤ M := by
    have h := changes D R rad p (sites bnd L θ) (sites bnd L φ)
      θ φ hθ hφ (sampled bnd L θ hθ) (sampled bnd L φ hφ)
    have c := h.trans (Nat.le_ceil V)
    exact_mod_cast c
  have v : |(crossings (sites bnd L θ) h:ℝ) - volumeLoss (L • D) h| ≤ M :=
    Lattice.BoundarySites.displacement_bound (L • D) (op.smul₀ pos.ne').measurableSet
      (sites bnd L) (sampled bnd L) (sites bnd L θ) M change h
  unfold crossingDefect
  rw [abs_mul,abs_of_nonneg (area_nonneg (d := d) p)]
  refine (mul_le_mul_of_nonneg_left v (area_nonneg (d := d) p)).trans ?_
  have ceil : (M:ℝ) ≤ V+1 := (Nat.ceil_lt_add_one ENNReal.toReal_nonneg).le
  have loss := normalized_tube_bound D thin p
  have a := (mul_le_mul_of_nonneg_left ceil (area_nonneg (d := d) p))
  rw [mul_add,mul_one] at a
  exact a.trans (add_le_add loss (area_le_one (d := d) p))

omit [Fintype d] [Nonempty d] in
theorem direction_scale (m : ℕ) (h : d → ℤ) :
    vec (m • h) = (m : ℝ) • vec h := by
  ext i
  change (((m • h) i : ℤ) : ℝ) = (m : ℝ) * (h i : ℝ)
  simp

omit [Nonempty d] in
/-- The rescaled continuum volume loss converges to the projected boundary
area. The required quadratic bound comes from the verified graph atlas. -/
theorem continuum_ray (D : Set (d → ℝ)) (op : IsOpen D)
    (σ : Measure (Continuum.Directions.Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ]
    (C : ℝ) (bound : ∀ x : EuclideanSpace ℝ d,
      |Continuum.Dilation.loss volume (region D) x - Continuum.Directions.width σ x| ≤ C * ‖x‖^2)
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) :
    ∀ h : d → ℤ, ∀ m : ℕ, 0 < m →
      Tendsto (fun n => areaInv d (L n) * volumeLoss (L n • D) (m • h))
        atTop (𝓝 ((m:ℝ) * Continuum.Directions.width σ (vec h))) := by
  intro h m hm
  rw [← Continuum.Directions.scale σ (vec h) (Nat.cast_nonneg m),← direction_scale m h]
  let v := vec (m • h)
  have eq : ∀ {l : ℝ}, 0 < l →
      areaInv d l * volumeLoss (l • D) (m • h) =
        l * Continuum.Dilation.loss volume (region D) (l⁻¹ • v) := by
    intro l p
    rw [areaInv,div_mul_eq_mul_div,mul_div_assoc,normalized_loss D p (m • h)]
    congr 1
    symm
    exact Atoms.losses op.measurableSet (l⁻¹ • v)
  have small : Tendsto (fun n => areaInv d (L n) * volumeLoss (L n • D) (m • h) -
      Continuum.Directions.width σ v) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have z : Tendsto (fun n => C * ‖v‖^2 * (L n)⁻¹) atTop (𝓝 0) := by
      simpa only [Pi.inv_apply,mul_zero] using large.inv_tendsto_atTop.const_mul (C * ‖v‖^2)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
    filter_upwards [large.eventually_gt_atTop 0] with n p
    rw [eq p,Real.norm_eq_abs]
    have b := bound ((L n)⁻¹ • v)
    have widen := Continuum.Directions.scale σ v (inv_nonneg.mpr p.le)
    rw [widen,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr p.le)] at b
    have z' := mul_le_mul_of_nonneg_left b p.le
    have lhs : L n * |Continuum.Dilation.loss volume (region D) ((L n)⁻¹ • v) -
        (L n)⁻¹ * Continuum.Directions.width σ v| =
        |L n * Continuum.Dilation.loss volume (region D) ((L n)⁻¹ • v) -
        Continuum.Directions.width σ v| := by
      rw [show L n * |Continuum.Dilation.loss volume (region D) ((L n)⁻¹ • v) -
        (L n)⁻¹ * Continuum.Directions.width σ v| =
          |L n * (Continuum.Dilation.loss volume (region D) ((L n)⁻¹ • v) -
             (L n)⁻¹ * Continuum.Directions.width σ v)| by rw [abs_mul,abs_of_pos p]]
      congr 1
      rw [mul_sub,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
    rw [lhs] at z'
    have rhs : L n * (C * ((L n)⁻¹ * ‖v‖)^2) = C * ‖v‖^2 * (L n)⁻¹ := by
      field_simp
    rwa [rhs] at z'
  simpa only [sub_add_cancel,zero_add] using small.add_const (Continuum.Directions.width σ v)



omit [Nonempty d] in
/-- The graph atlas supplies both a finite measure of normal directions
and the quadratic translation-loss estimate. -/
theorem smooth_width (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) :
    ∃ σ : Measure (Continuum.Directions.Sphere (EuclideanSpace ℝ d)),
      IsFiniteMeasure σ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ x : EuclideanSpace ℝ d,
        |Continuum.Dilation.loss volume (region D) x -
          Continuum.Directions.width σ x| ≤ K * ‖x‖^2 := by
  let W : Continuum.Band.Window (EuclideanSpace ℝ d) :=
    ⟨region D,(Atoms.opened op).measurableSet,Atoms.bounded bnd⟩
  obtain ⟨S,atlas⟩ := Continuum.GraphAtlas.atlas W.bounded smooth
  obtain ⟨a⟩ := Continuum.GraphWeights.exists_partition atlas
  obtain ⟨K,hK⟩ := Continuum.TubeVariation.smooth (D := W) smooth
  obtain ⟨M,m,B⟩ := Continuum.ProjectedArea.quadratic (D := W) a hK
  exact ⟨Continuum.ProjectedArea.half a,inferInstance,M,m,B⟩

/-- Smooth bounded open cuts at arbitrarily chosen lattice shifts and
nonnegative temperatures tending to zero. The surface-order variance
agrees with the shift mean exactly when the normalized individual exit
counts agree with the projected normal widths on the Fermi sea's Fourier
support. Both the uniform site-count bound and the continuum directional
limit follow from the smooth boundary, with no additional geometric
hypotheses. -/
theorem smooth_cooling_criterion (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e) (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0)) :
    ∃ σ : Measure (Continuum.Directions.Sphere (EuclideanSpace ℝ d)), IsFiniteMeasure σ ∧
      (Tendsto (fun n => areaInv d (L n) *
        (Lattice.Surface.excess (Lattice.Cooling.occupation e μ (T n)) (sites bnd (L n) (θ n)) -
         Lattice.Surface.average (Lattice.Cooling.occupation e μ (T n)) (sites bnd (L n))))
           atTop (𝓝 0) ↔
       ∀ h, Lattice.Sampling.weight (Lattice.Symbol.coeff
          (Lattice.Symbol.filled (Lattice.Cooling.seaSet e μ))) h ≠ 0 →
         Tendsto (fun n => areaInv d (L n) * (crossings (sites bnd (L n) (θ n)) h:ℝ))
           atTop (𝓝 (Continuum.Directions.width σ (vec h)))) := by
  obtain ⟨σ,fin,C,_,hC⟩ := smooth_width D op bnd smooth
  let _ : IsFiniteMeasure σ := fin
  obtain ⟨K,hK⟩ := smooth_bound D op bnd smooth
  refine ⟨σ,fin,?_⟩
  exact Lattice.Cooling.criterion (fun n => L n • D)
    (fun n => (op.smul₀ (zero_lt_one.trans_le (size n)).ne').measurableSet)
    (fun n => (bnd.smul₀ (L n)).measure_lt_top)
    (fun n => sites bnd (L n)) (fun n => sampled bnd (L n))
    me null nonneg cool (fun n => areaInv d (L n))
    (fun n => area_nonneg (d := d) (size n)) θ
    (fun h => Continuum.Directions.width σ (vec h))
    (fun n h => hK (L n) (size n) (θ n) (ht n) h)
    (continuum_ray D op σ C hC large)

#print axioms card_le_volume
#print axioms changes
#print axioms smooth_bound
#print axioms smooth_width
#print axioms smooth_cooling_criterion

end Lattice.TubeCounting
