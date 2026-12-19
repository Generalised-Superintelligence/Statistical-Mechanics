module

public import Lattice.ColdRefinePad
public import Lattice.ColdGrid

/-!
# The refined operator indexed by the sites of the fine sample
-/

@[expose] public section
noncomputable section
open Set MeasureTheory UnitAddTorus ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate RealInnerProductSpace Classical Pointwise
open Lattice.Crystal Lattice.Symbol Lattice.LatticeFourier Lattice.ConvexSample
namespace Lattice.ColdRefine

variable {d : Type*} [Fintype d] {r : ℝ} {D : Set (d → ℝ)}

def refined (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded D)
    (L : ℝ) (N : ℕ) (θ : d → ℝ) : Torus d →L[ℂ] Torus d :=
  (Fintype.card (d → Fin N):ℂ)⁻¹ • ∑ v : d → Fin N,
    ColdPad.frame b p (sites bnd L (ColdGrid.offset v θ)) (ColdGrid.offset v θ)

def scale (d : Type*) [Fintype d] (N : ℕ) : ℂ :=
  (Real.sqrt ((Fintype.card (d → Fin N):ℝ)⁻¹) : ℂ)

theorem scale_sq (N : ℕ) :
    scale d N * scale d N = (Fintype.card (d → Fin N):ℂ)⁻¹ := by
  unfold scale
  rw [← sq,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_inv,
    Complex.ofReal_natCast]

theorem scale_conj (N : ℕ) : conj (scale d N) = scale d N := Complex.conj_ofReal _

def refinedRow (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded D)
    (L : ℝ) {N : ℕ} (hN : 0 < N) (θ : d → ℝ) (hθ : θ ∈ unitCell)
    (i : sites bnd ((N:ℝ)*L) θ) : Torus d :=
  let v := ColdGrid.siteEquiv hN bnd L θ hθ i
  scale d N • ColdPad.row b p (ColdGrid.offset v.1 θ) v.2.val

theorem scaled_rank (N : ℕ) (x : Torus d) :
    rankOne ℂ (scale d N • x) (scale d N • x) =
      (Fintype.card (d → Fin N):ℂ)⁻¹ • rankOne ℂ x x := by
  ext z : 1
  simp only [rankOne_apply,inner_smul_left,scale_conj,smul_apply,smul_smul]
  rw [← scale_sq (d := d) N]
  congr 1
  ring

theorem refined_frame (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded D)
    (L : ℝ) {N : ℕ} (hN : 0 < N) (θ : d → ℝ) (hθ : θ ∈ unitCell) :
    ColdFrame.frame (refinedRow b p bnd L hN θ hθ) = refined b p bnd L N θ := by
  let e := ColdGrid.siteEquiv hN bnd L θ hθ
  let g := fun v : Σ u : d → Fin N, ↥(sites bnd L (ColdGrid.offset u θ)) =>
    rankOne ℂ (scale d N • ColdPad.row b p (ColdGrid.offset v.1 θ) v.2.val)
      (scale d N • ColdPad.row b p (ColdGrid.offset v.1 θ) v.2.val)
  change (∑ i, g (e i)) = _
  rw [Equiv.sum_comp e g]
  dsimp only [g]
  rw [Fintype.sum_sigma]
  simp only [scaled_rank,← Finset.smul_sum]
  unfold refined
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ColdPad.frame,Finset.sum_coe_sort (sites bnd L (ColdGrid.offset v θ))
    (fun i => rankOne ℂ (ColdPad.row b p (ColdGrid.offset v θ) i)
      (ColdPad.row b p (ColdGrid.offset v θ) i))]

theorem grid_location (bnd : Bornology.IsBounded D) (L : ℝ)
    {N : ℕ} (hN : 0 < N) (θ : d → ℝ) (hθ : θ ∈ unitCell)
    (i : sites bnd ((N:ℝ)*L) θ) :
    let v := ColdGrid.siteEquiv hN bnd L θ hθ i
    location (ColdGrid.offset v.1 θ) v.2.val =
      (N:ℝ)⁻¹ • location θ i.val := by
  let e := ColdGrid.siteEquiv hN bnd L θ hθ
  have h := ColdGrid.siteEquiv_symm_location hN bnd L θ hθ (e i)
  change location θ (e.symm (e i)).val = (N:ℝ) • location (ColdGrid.offset (e i).1 θ) (e i).2.val at h
  rw [e.symm_apply_apply] at h
  change location (ColdGrid.offset (e i).1 θ) (e i).2.val = (N:ℝ)⁻¹ • location θ i.val
  rw [h,inv_smul_smul₀ (by exact_mod_cast hN.ne')]

theorem grid_difference (bnd : Bornology.IsBounded D) (L : ℝ)
    {N : ℕ} (hN : 0 < N) (θ : d → ℝ) (hθ : θ ∈ unitCell)
    (i j : sites bnd ((N:ℝ)*L) θ) :
    let u := ColdGrid.siteEquiv hN bnd L θ hθ i
    let v := ColdGrid.siteEquiv hN bnd L θ hθ j
    WithLp.toLp 2 (location (ColdGrid.offset v.1 θ) v.2.val -
      location (ColdGrid.offset u.1 θ) u.2.val) = (N:ℝ)⁻¹ • Atoms.vec (j.val-i.val) := by
  dsimp only
  rw [grid_location bnd L hN θ hθ j,grid_location bnd L hN θ hθ i,← smul_sub,
    WithLp.toLp_smul]
  congr 1
  unfold Atoms.vec
  congr 1
  rw [location,location,map_sub]
  abel

theorem refined_entry (b : d → ℝ) (p : 0 < r) {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (bnd : Bornology.IsBounded D) (L : ℝ) {N : ℕ} (hN : 0 < N)
    (θ : d → ℝ) (hθ : θ ∈ unitCell) (i j : sites bnd ((N:ℝ)*L) θ) :
    matrix (refinedRow b p bnd L hN θ hθ) (multiplier ha) i j =
      (Fintype.card (d → Fin N):ℂ)⁻¹ *
        ∫ k, (weight b p a k : ℂ) * ColdCutoff.phase
          ((N:ℝ)⁻¹ • Atoms.vec (j.val-i.val)) (WithLp.toLp 2 (Wrapped.lift b k)) := by
  unfold matrix refinedRow
  rw [map_smul,inner_smul_left,inner_smul_right,scale_conj,weighted_inner,
    grid_difference bnd L hN θ hθ i j,← mul_assoc,scale_sq]

end Lattice.ColdRefine
#print axioms Lattice.ColdRefine.refined_frame
#print axioms Lattice.ColdRefine.refined_entry
