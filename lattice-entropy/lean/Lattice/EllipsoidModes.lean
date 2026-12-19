module

public import Lattice.BallSection
public import Lattice.EntropyProbe
public import Continuum.RoundWindow

/-!
# Fourier modes of every solid ellipsoid generate each lattice line
-/

@[expose] public section
noncomputable section
open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped Classical Pointwise FourierTransform Real
open Continuum.LinearChange (image action dual)
open Continuum.RoundWindow (reference)
open Lattice.BallSection (wave mass)
open Lattice.CapFourier (profile)
open Lattice.Symbol (coeff filled)
open Lattice.Crystal (latticeCast)
open Lattice.Atoms (region vec)
open Lattice.ColdFrame (phaseAt)
namespace Lattice.EllipsoidModes

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ}

def body (T : E ≃ₗ[ℝ] E) (c : E) : Set E :=
  {x | x-c ∈ T '' ball (0:E) 1}

theorem translate (S : Set E) (m : MeasurableSet S) (c v : E) (j : ℤ) :
    (∫ x in {x | x-c ∈ S}, wave v j x) =
      wave v j c * (∫ x in S, wave v j x) := by
  let U := {x | x-c ∈ S}
  have u : MeasurableSet U := m.preimage (measurable_id.sub_const c)
  rw [← integral_indicator u,← integral_add_right_eq_self (U.indicator (wave v j)) c,
    ← integral_indicator m,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change U.indicator (wave v j) (x+c) = wave v j c * S.indicator (wave v j) x
  have e : x+c ∈ U ↔ x ∈ S := by simp [U]
  by_cases t : x ∈ S
  · rw [indicator_of_mem (e.mpr t),indicator_of_mem t,wave,wave,wave,
      inner_add_right,← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp [indicator_of_notMem t,indicator_of_notMem (mt e.mp t)]

theorem pullback (T : E ≃ₗ[ℝ] E) (c v : E) (j : ℤ)
    (zero : (∫ x in body T c, wave v j x) = 0) :
    (∫ x in ball (0:E) 1, wave (dual T v) j x) = 0 := by
  let X := Continuum.LinearChange.image T (reference E)
  have h := translate X.region X.measurable c v j
  have z : (∫ x in X.region, wave v j x) = 0 :=
    (mul_eq_zero.mp (h.symm.trans zero)).resolve_left (Complex.exp_ne_zero _)
  have b := Continuum.VolumeTransport.integrate (Continuum.LinearChange.valid T (reference E))
    (wave v j)
  have e : (fun x => wave v j (action T x)) = wave (dual T v) j := by
    ext1 x
    have k : inner ℝ (dual T v) x = inner ℝ v (action T x) :=
      LinearMap.adjoint_inner_left T.toLinearMap x v
    rw [wave,wave,k]
  rw [e,z,smul_zero] at b
  exact b

theorem radial (dim : Module.finrank ℝ E = n+1) (p : 0 < n)
    {v : E} (h : v ≠ 0) (j : ℤ)
    (zero : (∫ x in ball (0:E) 1, wave v j x) = 0) :
    𝓕 (profile n ‖v‖) j = 0 := by
  let u := ‖v‖⁻¹ • v
  have pos := norm_pos_iff.mpr h
  have unit : ‖u‖ = 1 := by
    rw [show u = ‖v‖⁻¹ • v from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ pos.ne']
  have k := volume.setIntegral_comp_smul_of_pos (wave u j) (ball (0:E) 1) pos
  have eq : (fun x => wave u j (‖v‖ • x)) = wave v j := by
    ext1 x
    have c : ‖v‖ • u = v := smul_inv_smul₀ pos.ne' v
    rw [wave,wave,real_inner_smul_right,← real_inner_smul_left,c]
  rw [eq,zero,smul_ball pos.ne',smul_zero,Real.norm_of_nonneg pos.le,
    mul_one,BallSection.marginal p pos dim unit,Complex.real_smul] at k
  have a : (↑((‖v‖ ^ Module.finrank ℝ E)⁻¹) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ pos.ne'))
  have b : (mass n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (BallSection.positive n).ne'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_left a)).resolve_left b

#print axioms pullback
#print axioms radial

variable {d : Type*} [Fintype d] {Γ : Set (d → ℝ)} {b : d → ℝ}
  {T : EuclideanSpace ℝ d ≃ₗ[ℝ] EuclideanSpace ℝ d} {c : EuclideanSpace ℝ d}

theorem phase (h : d → ℤ) (j : ℤ) :
    phaseAt (latticeCast (j • h)) = wave (vec h) j := by
  have k : vec (j • h) = (j:ℝ) • vec h := by
    ext t
    simp [vec,latticeCast]
  ext1 x
  change Continuum.FourierRows.phase ((2 * π) • vec (j • h)) x = _
  rw [k,Continuum.FourierRows.phase,wave,real_inner_smul_left,real_inner_smul_left]
  congr 1
  push_cast
  ring

omit [Fintype d] in
theorem vec_ne {h : d → ℤ} (nz : h ≠ 0) : vec h ≠ 0 := by
  intro e
  apply nz
  ext i
  have t := congrArg (fun x : EuclideanSpace ℝ d => x i) e
  simpa [vec,latticeCast] using t

theorem transfer (dim : Fintype.card d = n+1) (p : 0 < n) (m : MeasurableSet Γ)
    (bd : Bornology.IsBounded Γ) (sub : Γ ⊆ Wrapped.cell b)
    (ell : region Γ = body T c) {h : d → ℤ} (nz : h ≠ 0) (j : ℤ)
    (z : coeff (filled (Wrapped.block b Γ)) (j • h) = 0) :
    𝓕 (profile n ‖dual T (vec h)‖) j = 0 := by
  have v := vec_ne nz
  rw [ColdFrame.coeff_wave m bd sub,phase] at z
  change (∫ x in region Γ, wave (vec h) j x) = 0 at z
  rw [ell] at z
  exact radial (finrank_euclideanSpace.trans dim) p
    ((map_ne_zero_iff (dual T) (dual T).injective).mpr v) j (pullback T c _ _ z)

/-- For every nonzero lattice step h, the integers j such that the
occupied coefficient at jh is nonzero generate ℤ. -/
theorem line (dim : 2 ≤ Fintype.card d) (m : MeasurableSet Γ)
    (bd : Bornology.IsBounded Γ) (sub : Γ ⊆ Wrapped.cell b)
    (ell : region Γ = body T c) {h : d → ℤ} (nz : h ≠ 0)
    (H : AddSubgroup ℤ) (test : ∀ j : ℤ, coeff (filled (Wrapped.block b Γ)) (j • h) ≠ 0 →
      j ∈ H) : 1 ∈ H := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Fintype.card d ≠ 0 by omega)
  have p : 0 < n := by omega
  have v := vec_ne nz
  have a := norm_pos_iff.mpr ((map_ne_zero_iff (dual T) (dual T).injective).mpr v)
  exact CapFourier.generate p a H (fun j u => test j (mt (transfer hn p m bd sub ell nz j) u))

/-- The visible modes therefore generate the whole tangent lattice on
each plane, even if some individual coefficients vanish. -/
theorem generates (dim : 2 ≤ Fintype.card d) (m : MeasurableSet Γ)
    (bd : Bornology.IsBounded Γ) (sub : Γ ⊆ Wrapped.cell b)
    (ell : region Γ = body T c) (τ : Measure (LayerSlice.Directions d)) :
    LayerGenerators.Generates τ univ {h | coeff (filled (Wrapped.block b Γ)) h ≠ 0} := by
  intro H plane h y
  let W := Submodule.span ℤ ({i | coeff (filled (Wrapped.block b Γ)) i ≠ 0} ∩ H)
  by_cases z : h = 0
  · exact z.symm ▸ W.zero_mem
  let f : ℤ →+ (d → ℤ) := {
    toFun := fun j => j • h
    map_zero' := zero_smul _ _
    map_add' := fun i j => add_smul i j h }
  obtain ⟨φ,_,_,mem⟩ := LayerBasis.equation plane
  have gen : 1 ∈ W.toAddSubgroup.comap f := by
    apply line dim m bd sub ell z
    intro j nz
    have k : j • h ∈ H := (mem _).mpr (by rw [map_zsmul,(mem _).mp y.2,smul_zero])
    exact Submodule.subset_span (R := ℤ) (s := {i | coeff (filled (Wrapped.block b Γ)) i ≠ 0} ∩ H)
      (show j • h ∈ _ from ⟨nz,k⟩)
  change (1:ℤ) • h ∈ W at gen
  rw [one_smul] at gen
  exact gen

#print axioms line
#print axioms generates

end Lattice.EllipsoidModes
