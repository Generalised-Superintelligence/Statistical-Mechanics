module

public import Lattice.CrossPolyWalk
public import Lattice.WarmWalkAverage
public import Lattice.WarmWalkPair
public import Lattice.WarmBoundaryPolynomial
public import Lattice.WarmBoundaryApprox

/-! Identifying the polyhedral boundary coefficient by the closed-walk permutation identity. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Topology Filter UnitAddTorus
open scoped Classical BigOperators RealInnerProductSpace InnerProductSpace ENNReal Lattice.Symbol
open Continuum.Directions
open Lattice.Atoms Lattice.Symbol
open Lattice.WarmWalkAverage
open Lattice.WarmBoundary
namespace Lattice.CrossPoly

variable {d : Type*} [Fintype d] {U : Set (EuclideanSpace ℝ d)}

theorem half_area_width (A : Cover U) (v : EuclideanSpace ℝ d) :
    width (halfArea A) v = width (area A) v / 2 := by
  rw [width,width,halfArea,integral_smul_measure]
  simp [div_eq_mul_inv,mul_comm]

theorem integrated_peak {n : ℕ} (A : Cover U) (op : IsOpen U) (bnd : Bornology.IsBounded U) (z : Fin n → (d → ℤ))
    (hz : ∑ i, z i = 0) :
    (∑ σ : Equiv.Perm (Fin n), ∫ u,
      MultiLoss.peak (ColdLoss.vectors (permute σ z) (WarmWalk.blocks n)) u ∂area A) =
        ∑ k ∈ Finset.Ico 1 n, (k:ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n),
            width (halfArea A) (vec (partialSum (permute σ z) k)) := by
  let F : Equiv.Perm (Fin n) → Sphere (EuclideanSpace ℝ d) → ℝ := fun σ u =>
    MultiLoss.peak (ColdLoss.vectors (permute σ z) (WarmWalk.blocks n)) u
  let G : ℕ → Equiv.Perm (Fin n) → Sphere (EuclideanSpace ℝ d) → ℝ := fun k σ u =>
    |inner ℝ (u:EuclideanSpace ℝ d) (vec (partialSum (permute σ z) k))|
  let _ : IsFiniteMeasure (area A) := area_finite A op bnd
  have Fi (σ : Equiv.Perm (Fin n)) : Integrable (F σ) (area A) := by
    change Integrable (MultiLoss.peak (ColdLoss.vectors (permute σ z) (WarmWalk.blocks n))) (area A)
    have hcont := MultiLoss.peak_continuous (ColdLoss.vectors (permute σ z) (WarmWalk.blocks n))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have Gi (k : ℕ) (σ : Equiv.Perm (Fin n)) : Integrable (G k σ) (area A) :=
    finite_width (area A) (vec (partialSum (permute σ z) k))
  have h := integrate_sums (area A) (Finset.Ico 1 n) F G Fi Gi (pointwise_peak z hz)
  change (∑ σ : Equiv.Perm (Fin n), ∫ u, F σ u ∂area A) = _
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  have e : (∑ σ : Equiv.Perm (Fin n),
      width (halfArea A) (vec (partialSum (permute σ z) k))) =
      (∑ σ : Equiv.Perm (Fin n), ∫ u, G k σ u ∂area A)/2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro σ _
    exact half_area_width A _
  rw [e,mul_div_assoc]

theorem identity {a : UnitAddTorus d → ℝ}
    (hc : Summable (fun h => (1+‖vec h‖)*‖coeff a h‖)) (A : Cover U) (op : IsOpen U) (bnd : Bornology.IsBounded U) (n : ℕ) :
    (∑' z : Fin n → d → ℤ, if ∑ i, z i = 0 then ColdWalk.mass (coeff a) z *
      (↑(∫ u, MultiLoss.peak (ColdLoss.vectors z (WarmWalk.blocks n)) u ∂area A):ℂ) else 0) =
      ∑ k ∈ Finset.Ico 1 n, (k:ℂ)⁻¹ *
        ∑' z : Fin n → d → ℤ, if ∑ i, z i = 0 then ColdWalk.mass (coeff a) z *
          (↑(width (halfArea A) (vec (∑ i, if i.val<k then z i else 0))):ℂ) else 0 := by
  let c := coeff a
  let P := fun z : Fin n → (d → ℤ) =>
    (↑(∫ u, MultiLoss.peak (ColdLoss.vectors z (WarmWalk.blocks n)) u ∂area A):ℂ)
  let W := fun k (z : Fin n → (d → ℤ)) =>
    (↑(width (halfArea A) (vec (partialSum z k))):ℂ)
  let _ : IsFiniteMeasure (area A) := area_finite A op bnd
  let _ : IsFiniteMeasure (halfArea A) := halfArea_finite A op bnd
  have hp : @Continuum.BlockRotation.partitions (Fin n) (Classical.decEq _) Finset.univ =
      @Continuum.BlockRotation.partitions (Fin n) (instDecidableEqFin n) Finset.univ :=
    congrArg (fun e => @Continuum.BlockRotation.partitions (Fin n) e Finset.univ) (Subsingleton.elim _ _)
  have hl : WarmWalk.blocks n ∈ @Continuum.BlockRotation.partitions (Fin n) (Classical.decEq _) Finset.univ := by
    rw [hp]
    exact WarmWalk.blocks_partition n
  have hP : Summable (fun z => closedWeight c z * P z) :=
    peak_summable hc (WarmWalk.blocks n) hl (area A)
  have hW (k : ℕ) : Summable (fun z => closedWeight c z * W k z) :=
    width_summable hc n k (halfArea A)
  have eq (z : Fin n → d → ℤ) (hz : ∑ i, z i = 0) :
      (∑ σ : Equiv.Perm (Fin n), P (permute σ z)) =
        ∑ k ∈ Finset.Ico 1 n, (k:ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), W k (permute σ z) := by
    have h := congrArg Complex.ofReal (integrated_peak A op bnd z hz)
    push_cast at h
    exact h
  have ep : @Finset.univ (Equiv.Perm (Fin n))
      (@Equiv.instFintype (Fin n) (Fin n) (Classical.decEq _) (Classical.decEq _) (Fin.fintype n) (Fin.fintype n)) =
      (Finset.univ : Finset (Equiv.Perm (Fin n))) := by
    ext σ
    simp
  have result : (∑' z, closedWeight c z*P z) =
      ∑ k ∈ Finset.Ico 1 n, (k:ℂ)⁻¹ * ∑' z, closedWeight c z*W k z := by
    refine average_identity (Finset.Ico 1 n) (fun k => (k:ℂ)⁻¹) c P W hP (fun k _ => hW k) ?_
    intro z hz
    rw [ep]
    exact eq z hz
  simpa only [c,P,W,closedWeight,partialSum,ite_mul,zero_mul] using result

variable {w : (d → ℤ) → ℂ}

theorem normalSeries_integral (A : Cover U) (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (hw : Summable (fun h => ‖w h‖*‖vec h‖)) :
    (∫ y, normalSeries w y ∂area A) =
      (∑' h : d → ℤ, w h * (width (halfArea A) (vec h):ℂ)).re := by
  let := halfArea_finite A op bnd
  calc
    _ = (1/2:ℝ) * ∫ y, ∑' h : d → ℤ, term w h y ∂area A :=
      integral_const_mul _ _
    _ = ∫ y, ∑' h : d → ℤ, term w h y ∂halfArea A := by
      rw [halfArea,integral_smul_measure]
      norm_num [ENNReal.toReal_inv,smul_eq_mul]
    _ = _ := integral_series (halfArea A) hw


/-- Boundary functional integrated against the oriented face area. -/
def B (a : UnitAddTorus d → ℝ) (f : ℝ → ℝ) (A : Cover U) : ℝ :=
  ∫ y, directional a f y ∂area A

variable {a : UnitAddTorus d → ℝ}

theorem directional_monomial_integrable (ha : Continuous a) (hm : PowerMoments a)
    (n : ℕ) (A : Cover U) (op : IsOpen U) (bnd : Bornology.IsBounded U) :
    Integrable (directional a (fun x => x^n)) (area A) := by
  let := area_finite A op bnd
  have h : directional a (fun x => x^n) = fun y =>
      -∑ k ∈ Finset.Ico 1 n, (k:ℝ)⁻¹ *
        normalSeries (fun h => coeff (fun x => a x^k) h * coeff (fun x => a x^(n-k)) (-h)) y :=
    funext (directional_monomial ha hm n)
  rw [h]
  apply Integrable.neg
  apply integrable_finsetSum
  intro k _
  exact (normalSeries_integrable (σ := area A)
    (mixed_moment (hm k) (hm (n-k)))).const_mul _

/-- The integrated boundary coefficient for every monomial, including
orders zero and one. Only continuity and first moments of Fourier
coefficients of the powers are needed. -/
theorem B_monomial (ha : Continuous a) (hm : PowerMoments a) (n : ℕ) (A : Cover U) (op : IsOpen U) (bnd : Bornology.IsBounded U) :
    B a (fun x => x^n) A =
      -∑ k ∈ Finset.Ico 1 n, (k:ℝ)⁻¹ *
        (∑' h : d → ℤ, coeff (fun x => a x^k) h * coeff (fun x => a x^(n-k)) (-h) *
          (width (halfArea A) (vec h):ℂ)).re := by
  let := area_finite A op bnd
  unfold B
  simp_rw [directional_monomial ha hm n]
  rw [integral_neg,integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul,normalSeries_integral A op bnd (mixed_moment (hm k) (hm (n-k)))]
  · intro k _
    exact (normalSeries_integrable (σ := area A)
      (mixed_moment (hm k) (hm (n-k)))).const_mul _

end Lattice.CrossPoly
#print axioms Lattice.CrossPoly.identity
#print axioms Lattice.CrossPoly.B_monomial
