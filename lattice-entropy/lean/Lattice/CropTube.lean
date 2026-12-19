module
public import Lattice.CropTubeActive
public import Lattice.SamplingPolyTube
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical Pointwise RealInnerProductSpace
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample
open Lattice.CropBox (Grid rect)
open Continuum.WidthOperator (Valid)
open Continuum.GraphTube (Thin)
namespace Lattice.CropTube

variable {d : Type*} [Fintype d]

def Quiet (A U : Finset (Grid d)) (r : ℕ) (m : Grid d) : Prop :=
  (m ∈ A ∧ ∀ i ∈ U, m+i ∈ A) ∨
  (m ∉ A ∧ ∀ i ∈ U, ∀ j ∈ U, m+i ∈ A → m+j ∈ A → ∀ k : d, j k-i k < (r:ℤ))

def Uniform (D : Set (d → ℝ)) (bnd : Bornology.IsBounded D) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ r : ℕ, 1 ≤ r →
    ∀ w, Valid w → ∃ V : Finset (Grid d),
      areaInv d L*(V.card:ℝ) ≤ C*(r:ℝ) ∧
      ∀ m ∉ V, Quiet (sites bnd L θ) (rect r w) r m

theorem active_of_thin (D : Set (d → ℝ)) (bnd : Bornology.IsBounded D)
    {R K : ℝ} (hR : 0 ≤ R)
    (radD : ∀ x ∈ D, ‖x‖ ≤ R) (radRegion : ∀ x ∈ region D, ‖x‖ ≤ R)
    (thin : Thin (region D) (R+reach d*(2*R+1)) K) :
    Uniform D bnd := by
  let B := (volume (closedBall (0 : d → ℝ) (R+2))).toReal
  let C := 2*reach d*K+B
  have hC : 0 ≤ C :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (reach_pos d).le) thin.1)
      ENNReal.toReal_nonneg
  refine ⟨C,hC,?_⟩
  intro L p θ hθ r hr w hw
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  by_cases hsmall : (r:ℝ) ≤ (2*R+1)*L
  · refine ⟨active (sites bnd L θ) (rect r w),?_,?_⟩
    · refine (active_bound D bnd radRegion thin p hθ hr hsmall hw).trans ?_
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hr')
      exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    · intro m hm
      rcases stable hm with h|h
      · exact Or.inl h
      · exact Or.inr ⟨h.1,fun i hi j hj hai haj k => False.elim (h.2 i hi hai)⟩
  · refine ⟨sites bnd L θ,?_,?_⟩
    · have hLr : L ≤ r := by
        have h := lt_of_not_ge hsmall
        nlinarith
      refine (sample_card D bnd radD p hθ).trans ?_
      calc
        _ ≤ (r:ℝ)*B := mul_le_mul_of_nonneg_right hLr ENNReal.toReal_nonneg
        _ = B*(r:ℝ) := mul_comm _ _
        _ ≤ C*(r:ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hr')
          exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (reach_pos d).le) thin.1)
    · intro m hm
      refine Or.inr ⟨hm,?_⟩
      intro i _ j _ hi hj k
      have hb := difference_bound bnd radD p hθ hi hj k
      have hlt : (j k : ℝ)-(i k : ℝ) < r := by
        have hs := lt_of_not_ge hsmall
        linarith [show (2*R+1)*L = 2*R*L+L by ring]
      exact_mod_cast hlt

theorem common_radius (D : Set (d → ℝ)) (bnd : Bornology.IsBounded D) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ x ∈ D, ‖x‖ ≤ R) ∧
      (∀ x ∈ region D, ‖x‖ ≤ R) := by
  obtain ⟨R0,h0⟩ := bnd.exists_norm_le
  obtain ⟨R1,h1⟩ := (Atoms.bounded bnd).exists_norm_le
  let R := max 0 (max R0 R1)
  refine ⟨R,le_max_left _ _,?_,?_⟩
  · intro x hx
    exact (h0 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro x hx
    exact (h1 x hx).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem active_smooth (D : Set (d → ℝ)) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) :
    Uniform D bnd := by
  obtain ⟨R,hR,radD,radRegion⟩ := common_radius D bnd
  obtain ⟨K,thin⟩ := Continuum.GraphTube.thin (Atoms.bounded bnd) smooth
    (R+reach d*(2*R+1))
  exact active_of_thin D bnd hR radD radRegion thin

theorem active_flat (D : Set (d → ℝ)) (bnd : Bornology.IsBounded D)
    (flat : Lattice.SamplingPoly.FlatBoundary (region D)) :
    Uniform D bnd := by
  obtain ⟨R,hR,radD,radRegion⟩ := common_radius D bnd
  obtain ⟨K,thin⟩ := flat.thin (R+reach d*(2*R+1))
  exact active_of_thin D bnd hR radD radRegion thin

end Lattice.CropTube
