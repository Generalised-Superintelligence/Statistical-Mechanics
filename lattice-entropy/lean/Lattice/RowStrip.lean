module

public import Lattice.RowMarginal
public import Lattice.Momentum

/-!
# A quantitative lower bound when the sea misses an open vertical strip
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus
open scoped Classical Pointwise ENNReal
open Lattice.Symbol Lattice.Angular
open Lattice.BadAlternation (Z X)
open Lattice.BadUniversal (Sea)
open Lattice.RowMarginal (Torus vertical mean mass spread average average_eq center)
open Lattice.Wrapped (block cell lift)
namespace Lattice.RowStrip

variable {E : Sea} {Γ : Set X} {b : X} {r : ℝ}

/-- Horizontal distance r in turns from both ends of the period cell. -/
def band (b : X) (r : ℝ) : Sea :=
  {t | lift b t 0 ∈ Ioc (b 0 + r) (b 0 + 1 - r)}

theorem measurable (b : X) (r : ℝ) : MeasurableSet (band b r) := by
  have l : Measurable (lift b) := measurable_subtype_coe.comp (measurableEquivPiIoc b).measurable
  exact measurableSet_Ioc.preimage ((measurable_pi_apply 0).comp l)

theorem size (b : X) (p : 0 ≤ r) (q : 2*r ≤ 1) :
    volume.real (band b r) = 1 - 2*r := by
  let I : Fin 2 → Set ℝ := ![Ioc (b 0 + r) (b 0 + 1 - r),Ioc (b 1) (b 1 + 1)]
  have eq : cell b ∩ (wrap ⁻¹' band b r) = Set.pi univ I := by
    ext x
    constructor
    · rintro ⟨a,h⟩ i _
      change lift b (wrap x) 0 ∈ Ioc _ _ at h
      rw [Wrapped.inverse a] at h
      fin_cases i
      · exact h
      exact a 1
    intro h
    have a : x 0 ∈ Ioc (b 0 + r) (b 0 + 1 - r) := h 0 (mem_univ _)
    have w : x ∈ cell b := by
      intro i
      fin_cases i
      · change x 0 ∈ Ioc (b 0) (b 0 + 1)
        exact ⟨by linarith [a.1],by linarith [a.2]⟩
      exact h 1 (mem_univ _)
    refine ⟨w,?_⟩
    change lift b (wrap x) 0 ∈ Ioc _ _
    rwa [Wrapped.inverse w]
  rw [Wrapped.volume_cell b (measurable b r),eq]
  have e : b 0 + 1 - r - (b 0 + r) = 1 - 2*r := by ring
  simp [Measure.real,volume_pi,Measure.pi_pi,Fin.prod_univ_two,I,Real.volume_Ioc,e,
    ENNReal.toReal_ofReal (sub_nonneg.mpr q)]

theorem supported (s : E ⊆ band b r) (t : Torus) (h : t ∉ band b r) :
    mean (filled E) t = 0 := by
  have z (y : Torus) : t+vertical y ∉ E := by
    intro hy
    apply h
    have a := s hy
    have e : lift b (t+vertical y) 0 = lift b t 0 := by
      simp [lift,vertical,coe_measurableEquivPiIoc_apply,Matrix.vecHead]
    change lift b (t + vertical y) 0 ∈ Ioc _ _ at a
    rw [e] at a
    exact a
  simp [mean,filled,z]

/-- Completing a square on the support of the marginal. -/
theorem bound (m : MeasurableSet E) (s : E ⊆ band b r) (p : 0 ≤ r) (q : 2*r < 1) :
    mass E ^ 2 * (2*r) / (1-2*r) ≤ spread E := by
  let a := mean (filled E)
  let c := mass E / (1-2*r)
  let f := fun t => (2*c)*a t
  let g := (band b r).indicator (fun _ => c^2)
  have u := average (sea m)
  have hf : Integrable f := u.integral.const_mul _
  have hg : Integrable g := (integrable_const _).indicator (measurable b r)
  have h (t : Torus) : f t ≤ a t^2 + g t := by
    by_cases z : t ∈ band b r
    · simp only [f,g,indicator_of_mem z]
      nlinarith [sq_nonneg (a t-c)]
    simp [f,g,a,supported s t z,z]
  have ig : (∫ t, g t) = (1-2*r) * c^2 := by
    unfold g
    rw [integral_indicator_const _ (measurable b r),size b p q.le,smul_eq_mul]
  have ia : (∫ t, a t) = mass E := average_eq m
  have z : (∫ t, f t) ≤ ∫ t, a t ^ 2 + g t := integral_mono hf (u.square.add hg) h
  have sq : Integrable (fun t => a t^2) := u.square
  unfold f at z
  rw [integral_add sq hg,integral_const_mul,ia,ig] at z
  have pos : 0 < 1-2*r := by linarith
  have eq : mass E ^ 2 * (2*r) / (1-2*r) =
      2*c*mass E - (1-2*r)*c^2 - mass E ^ 2 := by
    unfold c
    field_simp
    ring
  rw [center m,eq]
  change _ ≤ (∫ t, a t^2) - mass E^2
  linarith

theorem inside (s : Momentum.Interior b Γ r) :
    block b Γ ⊆ band b r := fun t h =>
  ⟨(s (lift b t) h 0).1,(s (lift b t) h 0).2.le⟩

theorem full_mass (m : MeasurableSet Γ) (s : Γ ⊆ cell b) :
    mass (block b Γ) = volume.real Γ := by
  have e : cell b ∩ (wrap ⁻¹' block b Γ) = Γ := by
    ext x
    change x ∈ cell b ∧ lift b (wrap x) ∈ Γ ↔ x ∈ Γ
    exact ⟨fun h => by simpa only [Wrapped.inverse h.1] using h.2,
      fun h => ⟨s h,by rwa [Wrapped.inverse (s h)]⟩⟩
  rw [mass,Wrapped.volume_cell b (Wrapped.measurable b m),e]

theorem interior (op : IsOpen Γ) (ne : Γ.Nonempty) (s : Momentum.Interior b Γ r)
    (p : 0 < r) :
    0 < volume.real Γ ^ 2 * (2*r) / (1-2*r) ∧
      volume.real Γ ^ 2 * (2*r) / (1-2*r) ≤ spread (block b Γ) := by
  obtain ⟨x,hx⟩ := ne
  have z := s x hx 0
  have q : 2*r < 1 := by linarith [z.1,z.2]
  have m := Wrapped.measurable b op.measurableSet
  have d := full_mass op.measurableSet (Momentum.inside s p)
  have a : 0 < volume.real Γ := by
    refine ENNReal.toReal_pos (op.measure_ne_zero volume ⟨x,hx⟩) ?_
    have sub := Momentum.inside s p
    have f : volume (cell b) < ⊤ := by
      have e : cell b = Set.pi univ fun i => Ioc (b i) (b i + 1) := by
        ext y; simp [cell]
      simp [e,volume_pi,Measure.pi_pi]
    exact ((measure_mono sub).trans_lt f).ne
  have y := bound m (inside s) p.le q
  rw [d] at y
  exact ⟨div_pos (by positivity) (sub_pos.mpr q),y⟩

#print axioms interior

end Lattice.RowStrip
