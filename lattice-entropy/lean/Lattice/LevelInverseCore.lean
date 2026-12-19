module

public import Lattice.LevelBand

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open scoped Classical Pointwise ContDiff
open Lattice.LevelBand Lattice.Crystal
namespace Lattice.LevelInverse

abbrev P (d : Type*) := E d × ℝ

variable {d : Type*} [Fintype d] {f : E d → ℝ} {K : P d → P d}

def radius (f : E d → ℝ) (p : P d) : ℝ := max |f p.1| |p.2|

omit [Fintype d] in
theorem radius_nonneg (f : E d → ℝ) (p : P d) : 0 ≤ radius f p :=
  (abs_nonneg _).trans (le_max_left _ _)

omit [Fintype d] in
theorem radius_zero (f : E d → ℝ) (p : P d) (h : radius f p = 0) :
    f p.1 = 0 ∧ p.2 = 0 := by
  have h₁ := le_max_left |f p.1| |p.2|
  have h₂ := le_max_right |f p.1| |p.2|
  change max |f p.1| |p.2| = 0 at h
  rw [h] at h₁ h₂
  exact ⟨abs_eq_zero.mp (le_antisymm h₁ (abs_nonneg _)),
    abs_eq_zero.mp (le_antisymm h₂ (abs_nonneg _))⟩

omit [Fintype d] in
theorem mem_band_iff {p : P d} {δ : ℝ} : p ∈ band f δ ↔ radius f p < δ :=
  max_lt_iff.symm

omit [Fintype d] in
theorem radius_continuous (hf : Continuous f) : Continuous (radius f) :=
  (hf.comp continuous_fst).abs.max continuous_snd.abs

omit [Fintype d] in
theorem band_open (hf : Continuous f) (δ : ℝ) : IsOpen (band f δ) := by
  change IsOpen {p : P d | |f p.1| < δ ∧ |p.2| < δ}
  exact (isOpen_lt ((hf.comp continuous_fst).abs) continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)

omit [Fintype d] in
theorem band_mono {δ δ' : ℝ} (h : δ ≤ δ') : band f δ ⊆ band f δ' :=
  fun _ hp => mem_band_iff.mpr ((mem_band_iff.mp hp).trans_le h)

def shift (p : P d) (m : d → ℤ) : P d := p + (latticeCast m,0)

omit [Fintype d] in
theorem shift_cancel (p : P d) (m : d → ℤ) : shift (shift p m) (-m) = p := by
  unfold shift
  rw [map_neg]
  ext i <;> simp

omit [Fintype d] in
theorem shift_inj (m : d → ℤ) : Function.Injective (fun p : P d => shift p m) :=
  fun _ _ h => add_right_cancel h

omit [Fintype d] in
theorem radius_shift (hp : Periodic f) (p : P d) (m : d → ℤ) :
    radius f (shift p m) = radius f p := by
  simp only [radius,shift,Prod.fst_add,Prod.snd_add,add_zero]
  rw [hp p.1 m]

omit [Fintype d] in
theorem band_shift (hp : Periodic f) {p : P d} {δ : ℝ} (h : p ∈ band f δ) (m : d → ℤ) :
    shift p m ∈ band f δ := by
  rw [mem_band_iff,radius_shift hp]
  exact mem_band_iff.mp h

omit [Fintype d] in
theorem equivariant_shift (he : Equivariant K) (p : P d) (m : d → ℤ) :
    K (shift p m) = shift (K p) m :=
  he p m

/-- Every point with a bounded last coordinate has an integer translate
whose coordinates lie in the closed unit ball. -/
theorem representative (p : P d) (hp : |p.2| ≤ 1) :
    ∃ m : d → ℤ, ‖shift p m‖ ≤ 1 := by
  refine ⟨fun i => -⌊p.1 i⌋, ?_⟩
  rw [Prod.norm_def]
  apply max_le
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    change ‖p.1 i + ((-⌊p.1 i⌋ : ℤ) : ℝ)‖ ≤ 1
    rw [Real.norm_eq_abs,Int.cast_neg,← sub_eq_add_neg,abs_le]
    constructor
    · linarith [Int.floor_le (p.1 i)]
    · linarith [Int.lt_floor_add_one (p.1 i)]
  · simpa [shift,Real.norm_eq_abs] using hp

/-- A nonnegative continuous function is bounded away from zero on the
closed portion of a compact set outside an open neighborhood of its
zero set. -/
theorem compact_collar {X : Type*} [TopologicalSpace X] {B O : Set X} {r : X → ℝ}
    (hB : IsCompact B) (hO : IsOpen O) (hr : Continuous r) (hn : ∀ x, 0 ≤ r x)
    (hz : ∀ x ∈ B, r x = 0 → x ∈ O) :
    ∃ δ > 0, ∀ x ∈ B, r x < δ → x ∈ O := by
  by_cases h : (B \ O).Nonempty
  · obtain ⟨p,hp,hmin⟩ := (hB.diff hO).exists_isMinOn h hr.continuousOn
    have hpos : 0 < r p := by
      apply lt_of_le_of_ne (hn p)
      intro he
      exact hp.2 (hz p hp.1 he.symm)
    refine ⟨r p,hpos,fun x hx hrx => ?_⟩
    by_contra hxo
    exact (not_lt_of_ge (hmin ⟨hx,hxo⟩)) hrx
  · refine ⟨1,by norm_num,fun x hx _ => ?_⟩
    by_contra hxo
    exact h ⟨x,hx,hxo⟩

def derivativeEquiv (K : P d → P d) (p : P d)
    (h : Function.Bijective (fderiv ℝ K p)) : P d ≃L[ℝ] P d :=
  (LinearEquiv.ofBijective (fderiv ℝ K p).toLinearMap h).toContinuousLinearEquiv

theorem derivativeEquiv_coe (K : P d → P d) (p : P d) (h : Function.Bijective (fderiv ℝ K p)) :
    (derivativeEquiv K p h : P d →L[ℝ] P d) = fderiv ℝ K p := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem local_homeomorph (hK : ContDiff ℝ ∞ K) (p : P d)
    (hd : Function.Bijective (fderiv ℝ K p)) :
    ∃ e : OpenPartialHomeomorph (P d) (P d), (e : P d → P d) = K ∧ p ∈ e.source := by
  have hdf : HasFDerivAt K (derivativeEquiv K p hd : P d →L[ℝ] P d) p := by
    rw [derivativeEquiv_coe]
    exact (hK.differentiable (by simp) p).hasFDerivAt
  let e := hK.contDiffAt.toOpenPartialHomeomorph K hdf (by simp)
  exact ⟨e,rfl,hK.contDiffAt.mem_toOpenPartialHomeomorph_source hdf (by simp)⟩

theorem derivative_shift (he : Equivariant K) (p : P d) (m : d → ℤ) :
    fderiv ℝ K (shift p m) = fderiv ℝ K p := by
  rw [shift, ← fderiv_comp_add_right]
  have e : (fun q => K (q + (latticeCast m,0))) = fun q => K q + (latticeCast m,0) :=
    funext fun q => he q m
  rw [e,fderiv_add_const]

theorem derivative_open (hK : ContDiff ℝ ∞ K) :
    IsOpen {p : P d | Function.Bijective (fderiv ℝ K p)} := by
  have e : {p : P d | Function.Bijective (fderiv ℝ K p)} =
      (fderiv ℝ K) ⁻¹' {T : P d →L[ℝ] P d | T.IsInvertible} := by
    ext p
    constructor
    · intro h
      change (fderiv ℝ K p).IsInvertible
      exact ⟨derivativeEquiv K p h,derivativeEquiv_coe K p h⟩
    · exact ContinuousLinearMap.IsInvertible.bijective
  rw [e]
  exact ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (hK.continuous_fderiv (by simp))

end Lattice.LevelInverse
