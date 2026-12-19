module

public import Lattice.LevelInverseCore

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open scoped Classical Pointwise ContDiff
open Lattice.LevelBand Lattice.Crystal
namespace Lattice.LevelInverse

variable {d : Type*} [Fintype d] {f : E d → ℝ} {K : P d → P d}

omit [Fintype d] in
theorem fixed_of_radius_zero (hfix : ∀ x, f x = 0 → K (x,0) = (x,0))
    {p : P d} (h : radius f p = 0) : K p = p := by
  obtain ⟨h₁,h₂⟩ := radius_zero f p h
  obtain ⟨x,t⟩ := p
  change t = 0 at h₂
  subst t
  exact hfix x h₁

omit [Fintype d] in
theorem derivative_of_radius_zero (hder : ∀ x, f x = 0 → Function.Bijective (fderiv ℝ K (x,0)))
    {p : P d} (h : radius f p = 0) : Function.Bijective (fderiv ℝ K p) := by
  obtain ⟨h₁,h₂⟩ := radius_zero f p h
  obtain ⟨x,t⟩ := p
  change t = 0 at h₂
  subst t
  exact hder x h₁

theorem derivative_band (hf : Continuous f) (hp : Periodic f)
    (hK : ContDiff ℝ ∞ K) (he : Equivariant K)
    (hder : ∀ x, f x = 0 → Function.Bijective (fderiv ℝ K (x,0))) :
    ∃ δ > 0, ∀ p ∈ band f δ, Function.Bijective (fderiv ℝ K p) := by
  obtain ⟨r,hr,hc⟩ := compact_collar (B := closedBall (0 : P d) 1)
    (isCompact_closedBall _ _) (derivative_open hK)
    (radius_continuous hf) (radius_nonneg f)
    (fun _ _ hz => derivative_of_radius_zero hder hz)
  refine ⟨min r 1, lt_min hr zero_lt_one, fun p hp' => ?_⟩
  obtain ⟨m,hm⟩ := representative p ((hp'.2.trans_le (min_le_right _ _)).le)
  have hb := band_shift hp hp' m
  have hd := hc (shift p m) (mem_closedBall_zero_iff.mpr hm)
    ((mem_band_iff.mp hb).trans_le (min_le_left _ _))
  change Function.Bijective (fderiv ℝ K (shift p m)) at hd
  rw [derivative_shift he] at hd
  exact hd

def localPair (K : P d → P d) : Set (P d × P d) :=
  ⋃ V : {s : Set (P d) // IsOpen s ∧ InjOn K s}, V.val ×ˢ V.val

omit [Fintype d] in
theorem localPair_open : IsOpen (localPair K) :=
  isOpen_iUnion fun V => V.property.1.prod V.property.1

omit [Fintype d] in
theorem localPair_injective {p q : P d} (h : (p,q) ∈ localPair K) (he : K p = K q) : p = q := by
  obtain ⟨V,hV⟩ := mem_iUnion.mp h
  exact V.property.2 hV.1 hV.2 he

theorem diagonal_localPair (hK : ContDiff ℝ ∞ K) {p : P d}
    (hd : Function.Bijective (fderiv ℝ K p)) : (p,p) ∈ localPair K := by
  obtain ⟨e,he,hs⟩ := local_homeomorph hK p hd
  have hI : InjOn K e.source := he ▸ e.injOn
  exact mem_iUnion.mpr ⟨⟨e.source,e.open_source,hI⟩,⟨hs,hs⟩⟩

theorem collision_bound {C : ℝ} (hdisp : ∀ p, ‖(K p).1-p.1‖ ≤ C*|p.2|)
    {p q : P d} (hp : ‖p‖ ≤ 1) (hq : |q.2| ≤ 1) (h : K p = K q) :
    ‖q‖ ≤ 1+2*|C| := by
  have hp₁ : ‖p.1‖ ≤ 1 := (le_max_left _ _).trans hp
  have hp₂ : |p.2| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (le_max_right _ _).trans hp
  have hd (v : P d) (hv : |v.2| ≤ 1) : ‖(K v).1-v.1‖ ≤ |C| := by
    calc
      _ ≤ C*|v.2| := hdisp v
      _ ≤ |C| * |v.2| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
      _ = _ := mul_one _
  rw [Prod.norm_def]
  apply max_le
  · calc
      _ = ‖(q.1-(K q).1) + ((K p).1-p.1) + p.1‖ := by
        rw [h]
        congr 1
        abel
      _ ≤ (‖q.1-(K q).1‖ + ‖(K p).1-p.1‖) + ‖p.1‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 1+2*|C| := by
        rw [norm_sub_rev q.1]
        linarith [hd p hp₂, hd q hq]
  · rw [Real.norm_eq_abs]
    linarith [abs_nonneg C]

theorem injectivity_band (hf : Continuous f) (hp : Periodic f)
    (hK : ContDiff ℝ ∞ K) (he : Equivariant K)
    (hfix : ∀ x, f x = 0 → K (x,0) = (x,0))
    (hder : ∀ x, f x = 0 → Function.Bijective (fderiv ℝ K (x,0)))
    {C : ℝ} (hdisp : ∀ p, ‖(K p).1-p.1‖ ≤ C*|p.2|) :
    ∃ δ > 0, InjOn K (band f δ) := by
  let B : Set (P d × P d) :=
    (closedBall (0 : P d) 1 ×ˢ closedBall (0 : P d) (1+2*|C|)) ∩
      {z | K z.1 = K z.2}
  let r (z : P d × P d) := max (radius f z.1) (radius f z.2)
  have hB : IsCompact B :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (isClosed_eq (hK.continuous.comp continuous_fst) (hK.continuous.comp continuous_snd))
  have hr : Continuous r := ((radius_continuous hf).comp continuous_fst).max
    ((radius_continuous hf).comp continuous_snd)
  have hz (z : P d × P d) (hz : z ∈ B) (h : r z = 0) : z ∈ localPair K := by
    have h₁ : radius f z.1 = 0 :=
      le_antisymm ((le_max_left _ _).trans_eq h) (radius_nonneg f _)
    have h₂ : radius f z.2 = 0 :=
      le_antisymm ((le_max_right _ _).trans_eq h) (radius_nonneg f _)
    have hpq : z.1 = z.2 := by
      calc
        z.1 = K z.1 := (fixed_of_radius_zero hfix h₁).symm
        _ = K z.2 := hz.2
        _ = z.2 := fixed_of_radius_zero hfix h₂
    obtain ⟨p,q⟩ := z
    change p = q at hpq
    subst q
    exact diagonal_localPair hK (derivative_of_radius_zero hder h₁)
  obtain ⟨s,hs,hc⟩ := compact_collar hB localPair_open hr
    (fun z => (radius_nonneg f z.1).trans (le_max_left _ _)) hz
  refine ⟨min s 1,lt_min hs zero_lt_one,fun p hp' q hq' h => ?_⟩
  obtain ⟨m,hm⟩ := representative p ((hp'.2.trans_le (min_le_right _ _)).le)
  let p' := shift p m
  let q' := shift q m
  have hb₁ : p' ∈ band f (min s 1) := band_shift hp hp' m
  have hb₂ : q' ∈ band f (min s 1) := band_shift hp hq' m
  have hK' : K p' = K q' := by
    dsimp [p',q']
    rw [equivariant_shift he,equivariant_shift he,h]
  have hqNorm := collision_bound hdisp hm ((hb₂.2.trans_le (min_le_right _ _)).le) hK'
  have hpair : (p',q') ∈ B :=
    ⟨⟨mem_closedBall_zero_iff.mpr hm,mem_closedBall_zero_iff.mpr hqNorm⟩,hK'⟩
  have hr' : r (p',q') < s := max_lt_iff.mpr
    ⟨(mem_band_iff.mp hb₁).trans_le (min_le_left _ _),
      (mem_band_iff.mp hb₂).trans_le (min_le_left _ _)⟩
  exact shift_inj m (localPair_injective (hc _ hpair hr') hK')

theorem covering_band (hf : Continuous f) (hp : Periodic f)
    (hK : ContDiff ℝ ∞ K) (he : Equivariant K)
    (hfix : ∀ x, f x = 0 → K (x,0) = (x,0))
    (hder : ∀ x, f x = 0 → Function.Bijective (fderiv ℝ K (x,0)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, band f ε ⊆ K '' band f δ := by
  let O := interior (K '' band f δ)
  have hz (p : P d) (_ : p ∈ closedBall (0 : P d) 1) (h : radius f p = 0) : p ∈ O := by
    obtain ⟨e,he',hs⟩ := local_homeomorph hK p (derivative_of_radius_zero hder h)
    let V := e.source ∩ band f δ
    have hv : p ∈ V := ⟨hs, mem_band_iff.mpr (h ▸ hδ)⟩
    have hopen : IsOpen (K '' V) := by
      rw [← he']
      exact e.isOpen_image_of_subset_source (e.open_source.inter (band_open hf δ)) inter_subset_left
    have hm : K '' V ⊆ O := interior_maximal (image_mono inter_subset_right) hopen
    exact hm ⟨p,hv,fixed_of_radius_zero hfix h⟩
  obtain ⟨s,hs,hc⟩ := compact_collar (isCompact_closedBall (0 : P d) 1)
    (isOpen_interior : IsOpen O) (radius_continuous hf) (radius_nonneg f) hz
  refine ⟨min s 1,lt_min hs zero_lt_one,fun q hq => ?_⟩
  obtain ⟨m,hm⟩ := representative q ((hq.2.trans_le (min_le_right _ _)).le)
  have hq' := band_shift hp hq m
  have hmem : shift q m ∈ O := hc _ (mem_closedBall_zero_iff.mpr hm)
    ((mem_band_iff.mp hq').trans_le (min_le_left _ _))
  obtain ⟨p,hp',heq⟩ := (interior_subset hmem : shift q m ∈ K '' band f δ)
  refine ⟨shift p (-m),band_shift hp hp' (-m),?_⟩
  rw [equivariant_shift he,heq,shift_cancel]

/-- Equivariance and bounded displacement make the inverse function theorem
uniform in a neighborhood of the periodic zero section. -/
theorem exists_band (hf : Continuous f) (hp : Periodic f)
    (hK : ContDiff ℝ ∞ K) (he : Equivariant K)
    (hfix : ∀ x, f x = 0 → K (x,0) = (x,0))
    (hder : ∀ x, f x = 0 → Function.Bijective (fderiv ℝ K (x,0)))
    {C : ℝ} (hdisp : ∀ p, ‖(K p).1-p.1‖ ≤ C*|p.2|) :
    ∃ δ > 0, ∃ ε > 0, InjOn K (band f δ) ∧ band f (2*ε) ⊆ K '' band f δ ∧
      ∀ p ∈ band f δ, Function.Bijective (fderiv ℝ K p) := by
  obtain ⟨r,hr,hi⟩ := injectivity_band hf hp hK he hfix hder hdisp
  obtain ⟨s,hs,hd⟩ := derivative_band hf hp hK he hder
  let δ := min r s
  have hδ : 0 < δ := lt_min hr hs
  obtain ⟨t,ht,hc⟩ := covering_band hf hp hK he hfix hder hδ
  refine ⟨δ,hδ,t/2,by positivity,hi.mono (band_mono (min_le_left _ _)),?_,
    fun p h => hd p (band_mono (min_le_right _ _) h)⟩
  rw [show 2*(t/2) = t by ring]
  exact hc

end Lattice.LevelInverse
