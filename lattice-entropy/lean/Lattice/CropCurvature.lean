module
public import Lattice.CropCurvatureCore
public import Lattice.CropSecond

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped Classical Pointwise BigOperators
open Lattice.Crystal Lattice.Rescale Lattice.ConvexSample
open Lattice.CropBox
open Lattice.CropSecond
open Lattice.Pattern
open Continuum.WidthOperator (Valid)
open Continuum.WidthChange (Curvature second)
namespace Lattice.CropCurvature

variable {d : Type*} [Fintype d]

theorem sum_bound (q : Finset (Grid d) → ℝ) (A V : Finset (Grid d))
    (w : d→ℝ) (i : d) {a : ℝ} (ha : 1≤a) (r : ℕ) (c : ℝ)
    (hc : 0 ≤ c)
    (hraw : |areaInv d (r:ℝ)*rawMixed q w i a r| ≤ c)
    (hcrop : ∀ m, |areaInv d (r:ℝ)*croppedMixed q A w i a r m| ≤ c)
    (hquiet : ∀ m ∉ V, CropTube.Quiet A (rect r (update w i (a+2))) r m) :
    |areaInv d (r:ℝ)*(∑' m,localDifference q A w i a r m)| ≤
      (V.card:ℝ)*(2*c) := by
  rw [tsum_eq_sum (s:=V) (fun m hm => inactive_zero q A w i ha r m (hquiet m hm)),
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ V, (2*c) := Finset.sum_le_sum (fun m _ => local_bound q A w i a r m c hc hraw (hcrop m))
    _ = _ := by simp [nsmul_eq_mul]

theorem second_scaled {q : Finset (Grid d) → ℝ} (hq : q ∅=0) (hI : Invariant q)
    (A : Finset (Grid d)) (w : d→ℝ) (i : d) {a : ℝ} (ha : 1≤a)
    (r : ℕ) (hr : 1 ≤ r) (L : ℝ) :
    second (fun w => areaInv d L * value q A r w) w i a =
      (areaInv d L/(r:ℝ))*(areaInv d (r:ℝ)*(∑' m,localDifference q A w i a r m)) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r from hr)
  have he : second (fun w => areaInv d L * value q A r w) w i a =
      areaInv d L*second (value q A r) w i a := by
    unfold second
    ring
  rw [he, second_eq hq hI A w i ha r]
  change areaInv d L * ((∑' m,localDifference q A w i a r m)/(r:ℝ)^Fintype.card d) = _
  unfold areaInv
  field_simp

theorem curvature {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    (geom : CropTube.Uniform D bd) {η K : ℝ} (_hη : 0 < η) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Finset (Grid d)→ℝ), q ∅=0 → Invariant q →
      Controls bd q η K → ∀ L : ℝ, 1≤L → ∀ θ ∈ unitCell, ∀ r : ℕ, 1≤r →
        Curvature (fun w => areaInv d L * value q (sites bd L θ) r w)
          (C/(r:ℝ)^η) := by
  obtain ⟨Cg,hCg,hgeom⟩ := geom
  let C := 2*Cg*K
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) hCg) hK
  refine ⟨C,hC,?_⟩
  intro q hq hI hcontrol L hL θ hθ r hr
  have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r from hr)
  have powp : 0 < (r:ℝ)^η := Real.rpow_pos_of_pos rp η
  have area : 0 ≤ areaInv d L := by unfold areaInv; positivity
  refine ⟨div_nonneg hC powp.le,?_⟩
  intro w hw i a ha ha'
  have hw' : Valid (update w i (a+2)) :=
    Continuum.WidthOperator.change hw i (by constructor <;> linarith)
  obtain ⟨V,hV,hquiet⟩ := hgeom L hL θ hθ r hr _ hw'
  obtain ⟨hraw,hcrop⟩ := hcontrol L hL θ hθ r hr w hw i a ha ha'
  have hc : 0 ≤ K/(r:ℝ)^η := div_nonneg hK powp.le
  have hs := sum_bound q (sites bd L θ) V w i ha r _ hc hraw hcrop hquiet
  rw [second_scaled hq hI _ w i ha r hr L,abs_mul,
    abs_of_nonneg (div_nonneg area rp.le)]
  calc
    _ ≤ (areaInv d L/(r:ℝ))*((V.card:ℝ)*(2*(K/(r:ℝ)^η))) :=
      mul_le_mul_of_nonneg_left hs (div_nonneg area rp.le)
    _ = (areaInv d L*(V.card:ℝ)/(r:ℝ))*(2*(K/(r:ℝ)^η)) := by ring
    _ ≤ Cg*(2*(K/(r:ℝ)^η)) := by
      apply mul_le_mul_of_nonneg_right ((div_le_iff₀ rp).mpr hV)
      positivity
    _ = C/(r:ℝ)^η := by unfold C; ring

end Lattice.CropCurvature
