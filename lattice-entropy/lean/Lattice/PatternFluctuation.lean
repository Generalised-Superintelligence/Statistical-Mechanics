module

public import Lattice.PatternFluctuationSmoothing

/-!
# Area-order fluctuation estimates for arbitrary finite pattern statistics
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Real
open scoped Classical BigOperators Pointwise
open Lattice.Crystal Lattice.Sampling Lattice.Rescale Lattice.ConvexSample Lattice.Atoms
open Lattice.Pattern Lattice.PatternMeasure
open Continuum.Directions Continuum.SpectralBody
namespace Lattice.PatternFluctuation

variable {d : Type*} [Fintype d]

theorem mean_absolute (D : Set (d → ℝ)) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (ν : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure ν] {K H J : ℝ}
    (model : Models (angular (region D)) ν K)
    (hH : ∀ L : ℝ, 1≤L → ∀ θ∈unitCell, ∀ y,
      |crossingDefect (L • D) (sites bd L θ) (areaInv d L) y| ≤ H)
    (hJ : ∀ L : ℝ, 1≤L → ∀ θ∈unitCell, ∀ φ∈unitCell,
      areaInv d L * distance (sites bd L θ) (sites bd L φ) ≤ J) :
    ∃ C : ℝ, 0≤C ∧ ∀ L : ℝ, 1≤L → ∀ R : ℝ, 1≤R → ∀ B : Finset (d → ℤ),
      (∀ a ∈ B, ‖vec a‖≤R) → ∀ M : ℝ, 0≤M → ∀ q : Finset (d → ℤ) → ℝ,
      q ∅=0 → (∀ T, T⊆B → |q T|≤M) →
      (∫ θ in unitCell, |areaInv d L*(score q B id (sites bd L θ)-
        ShiftTrace.mean (score q B id) (sites bd L))|) ≤
        C*M*((B.card:ℝ)+1)^2*R^2/L^(1/4:ℝ) := by
  obtain ⟨C0,hC0,control⟩ := PatternBill.uniform D op bd ν model hH
  have hz : (0:d→ℝ) ∈ unitCell := by intro i _; simp
  have Jpos : 0≤J := by simpa [distance] using hJ 1 le_rfl 0 hz 0 hz
  let C := 36*C0+4*J*(Fintype.card d:ℝ)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro L hL R hR B radius M hM q hq cap
  let E := 18*C0*M*((B.card:ℝ)+1)^2*R^2/L^(1/4:ℝ)
  let P := (4*J*(Fintype.card d:ℝ))*M*((B.card:ℝ)+1)^2*R^2/L^(1/4:ℝ)
  let W := PatternBill.poolBox d L
  let X := smoothingError q B W id L
  let A := sites bd L
  let r := areaInv d L
  let F := score q B id
  have lp := zero_lt_one.trans_le hL
  have hmean : (∫ θ in unitCell, X (A θ)) ≤ E :=
    mean_smoothing_bound op bd hq hM cap hL hR hC0 radius (control L hL)
  have hdev (θ : d → ℝ) (hθ : θ∈unitCell) : |r*(F (A θ)-ShiftTrace.mean F A)| ≤ X (A θ)+E+P := by
    have h := deviation_reduction op bd lp q B W θ (C:=P)
      (fun φ hφ => surrogate_pair hq hM cap hL hR Jpos radius (A θ) (A φ) (hJ L hL θ hθ φ hφ))
    exact h.trans (add_le_add (add_le_add le_rfl hmean) le_rfl)
  have hi := ShiftTrace.sites_integrable op bd lp (fun S => |r*(F S-ShiftTrace.mean F A)|)
  have hx := ShiftTrace.sites_integrable op bd lp X
  have he := ShiftTrace.sites_integrable op bd lp (fun S => X S+E)
  have hp := ShiftTrace.sites_integrable op bd lp (fun S => X S+E+P)
  have hcE := ShiftTrace.sites_integrable op bd lp (fun _ => E)
  have hcP := ShiftTrace.sites_integrable op bd lp (fun _ => P)
  change (∫ θ in unitCell, |r*(F (A θ)-ShiftTrace.mean F A)|) ≤ _
  calc
    _ ≤ ∫ θ in unitCell, X (A θ)+E+P := integral_mono_ae hi hp
      ((ae_restrict_mem ShiftTrace.cell_measurable).mono hdev)
    _ = (∫ θ in unitCell, X (A θ))+E+P := by
      rw [integral_add he hcP,integral_add hx hcE,ShiftTrace.cell_const,ShiftTrace.cell_const]
    _ ≤ E+E+P := by linarith only [hmean]
    _ = _ := by unfold E P C; ring

theorem pointwise (D : Set (d → ℝ)) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (ν : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure ν] {K H J : ℝ}
    (model : Models (angular (region D)) ν K)
    (hH : ∀ L : ℝ, 1≤L → ∀ θ∈unitCell, ∀ y,
      |crossingDefect (L • D) (sites bd L θ) (areaInv d L) y| ≤ H)
    (hJ : ∀ L : ℝ, 1≤L → ∀ θ∈unitCell, ∀ φ∈unitCell,
      areaInv d L * distance (sites bd L θ) (sites bd L φ) ≤ J)
    {β H' : ℝ} (hβ : 0<β) (hβ1 : β≤1/4)
    (hshort : ∀ L : ℝ, 1≤L → ∀ θ∈unitCell, ∀ y, ‖vec y‖≤L^β →
      |crossingDefect (L • D) (sites bd L θ) (areaInv d L) y| ≤ H'/L^β) :
    ∃ C : ℝ, 0≤C ∧ ∀ L : ℝ, 1≤L → ∀ R : ℝ, 1≤R → ∀ B : Finset (d → ℤ),
      (∀ a ∈ B, ‖vec a‖≤R) → ∀ M : ℝ, 0≤M → ∀ q : Finset (d → ℤ) → ℝ,
      q ∅=0 → (∀ T, T⊆B → |q T|≤M) → ∀ θ∈unitCell,
      |areaInv d L*(score q B id (sites bd L θ)-ShiftTrace.mean (score q B id) (sites bd L))| ≤
        C*M*((B.card:ℝ)+1)^2*R^2/L^β := by
  obtain ⟨C0,hC0,control⟩ := PatternBill.uniform D op bd ν model hH
  have hz : (0:d→ℝ) ∈ unitCell := by intro i _; simp
  have Jpos : 0≤J := by simpa [distance] using hJ 1 le_rfl 0 hz 0 hz
  have Hpos : 0≤H := (abs_nonneg _).trans (hH 1 le_rfl 0 hz 0)
  have hh0 : ‖vec (0:d→ℤ)‖ ≤ (1:ℝ)^β := by simp [vec]
  have H'pos : 0≤H' := by
    have h := (abs_nonneg _).trans (hshort 1 le_rfl 0 hz 0 hh0)
    simpa only [one_rpow,div_one] using h
  let C := 4*H'+8*H+36*C0+4*J*(Fintype.card d:ℝ)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro L hL R hR B radius M hM q hq cap θ hθ
  let E := 18*C0*M*((B.card:ℝ)+1)^2*R^2/L^(1/4:ℝ)
  let P := (4*J*(Fintype.card d:ℝ))*M*((B.card:ℝ)+1)^2*R^2/L^(1/4:ℝ)
  let W := PatternBill.poolBox d L
  let X := smoothingError q B W id L
  let A := sites bd L
  let r := areaInv d L
  let F := score q B id
  have lp := zero_lt_one.trans_le hL
  have hmean : (∫ φ in unitCell, X (A φ)) ≤ E :=
    mean_smoothing_bound op bd hq hM cap hL hR hC0 radius (control L hL)
  have hpt : X (A θ) ≤ (4*H'+8*H+18*C0)*M*((B.card:ℝ)+1)^2*R^2/L^β :=
    pointwise_smoothing_bound bd hq hM cap hL hR hC0 Hpos H'pos hβ1 radius
      (control L hL) θ hθ (hH L hL θ hθ) (hshort L hL θ hθ)
  have hdev := deviation_reduction op bd lp q B W θ (C:=P)
    (fun φ hφ => surrogate_pair hq hM cap hL hR Jpos radius (A θ) (A φ) (hJ L hL θ hθ φ hφ))
  have hp : 0<L^β := zero_lt_one.trans_le (one_le_rpow hL hβ.le)
  have hr : L^β ≤ L^(1/4:ℝ) := rpow_le_rpow_of_exponent_le hL hβ1
  have hE : E ≤ 18*C0*M*((B.card:ℝ)+1)^2*R^2/L^β := by
    unfold E
    exact div_le_div_of_nonneg_left (by positivity) hp hr
  have hP : P ≤ (4*J*(Fintype.card d:ℝ))*M*((B.card:ℝ)+1)^2*R^2/L^β := by
    unfold P
    exact div_le_div_of_nonneg_left (by positivity) hp hr
  change |r*(F (A θ)-ShiftTrace.mean F A)| ≤ _
  refine hdev.trans ((add_le_add (add_le_add hpt (hmean.trans hE)) hP).trans_eq ?_)
  unfold C
  ring

#print axioms mean_absolute
#print axioms pointwise

end Lattice.PatternFluctuation
