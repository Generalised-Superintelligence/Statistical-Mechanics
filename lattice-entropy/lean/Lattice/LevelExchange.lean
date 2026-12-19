module

public import Lattice.LevelBand

/-!
# Exchanging levels by a smooth local coordinate map

The conjugation of the vertical reflection by an equivariant coordinate
map preserves involutivity and exchanges the two energies exactly.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical ContDiff
open Lattice.Crystal Lattice.LevelBand
namespace Lattice.LevelExchange

variable {d : Type*} [Fintype d] {f : E d → ℝ}
  {K : E d × ℝ → E d × ℝ} {δ ε : ℝ}

omit [Fintype d] in
theorem band_open (hf : Continuous f) : IsOpen (band f δ) := by
  exact (isOpen_lt (hf.comp continuous_fst).abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)

omit [Fintype d] in
theorem flip_band {p : E d × ℝ} (hp : p ∈ band f δ) : LevelBand.flip p ∈ band f δ := by
  simpa [band,LevelBand.flip] using hp

omit [Fintype d] in
theorem flip_involutive (p : E d × ℝ) : LevelBand.flip (LevelBand.flip p) = p := by
  simp [LevelBand.flip]

omit [Fintype d] in
theorem band_translate (hp : Periodic f) {p : E d × ℝ} (hx : p ∈ band f δ) (m : d → ℤ) :
    p+(latticeCast m,0) ∈ band f δ := by
  change |f (p.1+latticeCast m)| < δ ∧ |p.2+0| < δ
  rw [hp,add_zero]
  exact hx

omit [Fintype d] in
theorem flip_translate (p : E d × ℝ) (m : d → ℤ) :
    LevelBand.flip (p+(latticeCast m,0)) = LevelBand.flip p+(latticeCast m,0) := by
  simp [LevelBand.flip]

theorem flip_smooth : ContDiff ℝ ∞ (LevelBand.flip : E d × ℝ → E d × ℝ) := by
  exact contDiff_fst.prodMk contDiff_snd.neg

/-- The inverse chosen on an open injectivity set agrees locally with the
smooth inverse supplied by the inverse function theorem. -/
theorem smooth_invFunOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {g : X → X} {S : Set X} {x : X}
    (hg : ContDiff ℝ ∞ g) (hS : IsOpen S) (hi : InjOn g S) (hx : x ∈ S)
    (hder : Bijective (fderiv ℝ g x)) : ContDiffAt ℝ ∞ (invFunOn g S) (g x) := by
  let A := fderiv ℝ g x
  let B : X ≃L[ℝ] X := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hder.1) (LinearMap.range_eq_top.mpr hder.2)
  have hB : HasFDerivAt g (B : X →L[ℝ] X) x := by
    change HasFDerivAt g A x
    exact (hg.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hg' : ContDiffAt ℝ ∞ g x := hg.contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ S := hS.mem_nhds hx
  have hloc : ∀ᶠ y in 𝓝 x, invFunOn g S (g y) = y :=
    hmem.mono (fun _ hy => hi.leftInvOn_invFunOn hy)
  have he := (hg'.hasStrictFDerivAt hB hn).localInverse_unique hloc
  exact (hg'.to_localInverse hB hn).congr_of_eventuallyEq he

def exchange (f : E d → ℝ) (δ : ℝ) (K : E d × ℝ → E d × ℝ) :
    E d × ℝ → E d × ℝ :=
  K ∘ LevelBand.flip ∘ invFunOn K (band f δ)

omit [Fintype d] in
theorem exchange_image (hi : InjOn K (band f δ)) {q : E d × ℝ}
    (hq : q ∈ band f δ) : exchange f δ K (K q) = K (LevelBand.flip q) := by
  change K (LevelBand.flip (invFunOn K (band f δ) (K q))) = _
  rw [hi.leftInvOn_invFunOn hq]

theorem swap_of_K (hf : Continuous f) (hp : Periodic f)
    (hK : ContDiff ℝ ∞ K) (he : Equivariant K)
    (henergy : ∀ p, (K p).2 = f (K (LevelBand.flip p)).1)
    (_hδ : 0 < δ) (hε : 0 < ε) (hi : InjOn K (band f δ))
    (hcover : band f (2*ε) ⊆ K '' band f δ)
    (hder : ∀ p ∈ band f δ, Bijective (fderiv ℝ K p)) :
    Swap f ε (exchange f δ K) := by
  refine ⟨hε,hp,?_,?_,?_,?_,?_⟩
  · intro p h m
    obtain ⟨q,hq,rfl⟩ := hcover h
    rw [← he q m,exchange_image hi (band_translate hp hq m),exchange_image hi hq,
      flip_translate,he]
  · intro p h
    obtain ⟨q,hq,rfl⟩ := hcover h
    have hs := smooth_invFunOn hK (band_open hf) hi hq (hder q hq)
    exact hK.contDiffAt.comp _ (flip_smooth.contDiffAt.comp _ hs)
  · intro p h
    obtain ⟨q,hq,rfl⟩ := hcover h
    rw [exchange_image hi hq,exchange_image hi (flip_band hq),flip_involutive]
  · intro p h
    obtain ⟨q,hq,rfl⟩ := hcover h
    rw [exchange_image hi hq,← henergy]
  · intro p h
    obtain ⟨q,hq,rfl⟩ := hcover h
    rw [exchange_image hi hq,henergy (LevelBand.flip q),flip_involutive]

theorem exists_swap_of_K (hf : Continuous f) (hp : Periodic f)
    (hK : ContDiff ℝ ∞ K) (he : Equivariant K)
    (henergy : ∀ p, (K p).2 = f (K (LevelBand.flip p)).1)
    (hδ : 0 < δ) (hε : 0 < ε) (hi : InjOn K (band f δ))
    (hcover : band f (2*ε) ⊆ K '' band f δ)
    (hder : ∀ p ∈ band f δ, Bijective (fderiv ℝ K p)) :
    ∃ H, Swap f ε H :=
  ⟨exchange f δ K,swap_of_K hf hp hK he henergy hδ hε hi hcover hder⟩

#print axioms swap_of_K

end Lattice.LevelExchange
