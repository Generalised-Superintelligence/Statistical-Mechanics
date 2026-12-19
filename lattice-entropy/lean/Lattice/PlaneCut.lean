module

public import Lattice.PlaneCutNull

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology Classical Pointwise
open Lattice.Crystal Lattice.EditWindows Lattice.ConvexSample Lattice.TiedLayer

namespace Lattice.PlaneCut

variable {d : Type*} [Fintype d]

/-- Windows of bounded diameter which admit a common orientation of the
tangent cut, with at most a small exceptional set of shifts. -/
def WindowGood {D : Set (d → ℝ)} (bnd : Bornology.IsBounded D)
    (B : Finset (d → ℤ)) (δ L : ℝ) (z : d → ℤ) (θ : d → ℝ)
    (V : Finset (d → ℤ)) : Prop :=
  ∃ φ : (d → ℤ) →+ ℝ, ∃ c : ℝ,
    Cut B z φ c (crop B z (sites bnd L θ)) ∧
    level φ c (crop B z (sites bnd L θ)) ⊆ V ∧
    ∃ Bad : Set (d → ℝ), MeasurableSet Bad ∧ (volume Bad).toReal ≤ δ ∧
      volume Bad ≠ ⊤ ∧
      ∀ u ∈ unitCell, u ∉ Bad → ∃ t : ℝ,
        Cut B z φ t (crop B z (sites bnd L u)) ∧
        level φ t (crop B z (sites bnd L u)) = ∅

/-- The unstable sites include all sites witnessed to switch under norm-three shifts. -/
def CoversSwitches {D : Set (d → ℝ)} (L : ℝ) (V : Finset (d → ℤ)) : Prop :=
  ∀ (m : d → ℤ) (u v : d → ℝ), ‖u‖ ≤ 3 → ‖v‖ ≤ 3 →
    latticeCast m + u ∈ L • D → latticeCast m + v ∉ L • D → m ∈ V

private def form (g : (d → ℝ) →L[ℝ] ℝ) : (d → ℤ) →+ ℝ :=
  g.toLinearMap.toAddMonoidHom.comp latticeCast

private def threshold (g : (d → ℝ) →L[ℝ] ℝ) (c : ℝ) (z : d → ℤ) (u : d → ℝ) : ℝ :=
  form g z + c - g u

omit [Fintype d] in
private theorem height (g : (d → ℝ) →L[ℝ] ℝ) (c : ℝ) (z x : d → ℤ)
    (u : d → ℝ) :
    form g x - threshold g c z u = g (latticeCast (x - z) + u) - c := by
  rw [map_add, map_sub, map_sub]
  change form g x - threshold g c z u = form g x - form g z + g u - c
  unfold threshold
  ring

private theorem cut_from_signs (g : (d → ℝ) →L[ℝ] ℝ) (c : ℝ) (z : d → ℤ)
    (u : d → ℝ) (B A : Finset (d → ℤ))
    (h : ∀ b ∈ B,
      (g (latticeCast b + u) < c → z + b ∈ A) ∧
      (c < g (latticeCast b + u) → z + b ∉ A)) :
    Cut B z (form g) (threshold g c z u) (crop B z A) := by
  constructor
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro x hx hlt
    have hs := (h (x-z) hx).1
    rw [show z + (x-z) = x by abel] at hs
    exact Finset.mem_filter.mpr ⟨hs (by linarith [height g c z x u]), hx⟩
  · intro x hx
    have hmem := Finset.mem_filter.mp hx
    have hs := (h (x-z) hmem.2).2
    rw [show z + (x-z) = x by abel] at hs
    by_contra! hgt
    exact hs (by linarith [height g c z x u]) hmem.1

private theorem level_from_ties (g : (d → ℝ) →L[ℝ] ℝ) (c : ℝ) (z : d → ℤ)
    (u : d → ℝ) (B A V : Finset (d → ℤ))
    (h : ∀ b ∈ B, g (latticeCast b + u) = c → z+b ∈ V) :
    level (form g) (threshold g c z u) (crop B z A) ⊆ V := by
  intro x hx
  have hm := Finset.mem_filter.mp hx
  have hs := h (x-z) (Finset.mem_filter.mp hm.1).2
  rw [show z + (x-z) = x by abel] at hs
  exact hs (by linarith [height g c z x u, hm.2])

private theorem strictly_positive_small (g : (d → ℝ) →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ w : d → ℝ, ‖w‖ ≤ 1 ∧ 0 < g w := by
  have h : ∃ w, g w ≠ 0 := by
    by_contra! h
    apply hg
    ext w
    exact h w
  obtain ⟨v,hv⟩ := h
  let w := (g v)⁻¹ • v
  have hw : g w = 1 := by
    dsimp [w]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
  have hp : 0 < ‖w‖+1 := by positivity
  refine ⟨(‖w‖+1)⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div]
    exact (div_le_one hp).2 (by linarith)
  · rw [map_smul, smul_eq_mul, hw, mul_one]
    exact inv_pos.mpr hp

private theorem eventual_signs {g : (d → ℝ) →L[ℝ] ℝ} {c : ℝ}
    {D : Set (d → ℝ)} {L : ℕ → ℝ} {z : ℕ → d → ℤ}
    {θ : ℕ → d → ℝ} {u : d → ℝ}
    (hθ : ∀ n, θ n ∈ unitCell) (hlim : Tendsto θ atTop (𝓝 u))
    (b : d → ℤ)
    (plane : ∀ ε > 0, ∀ᶠ n in atTop, ∀ v : d → ℝ, ‖v‖ ≤ 1 →
      (g (latticeCast b+v) < c-ε → latticeCast (z n+b)+v ∈ L n • D) ∧
      (c+ε < g (latticeCast b+v) → latticeCast (z n+b)+v ∉ L n • D)) :
    ∀ᶠ n in atTop,
      (g (latticeCast b+u) < c → latticeCast (z n+b)+θ n ∈ L n • D) ∧
      (c < g (latticeCast b+u) → latticeCast (z n+b)+θ n ∉ L n • D) := by
  have hg : Tendsto (fun n => g (latticeCast b + θ n)) atTop
      (𝓝 (g (latticeCast b + u))) :=
    (g.continuous.tendsto _).comp (tendsto_const_nhds.add hlim)
  rcases lt_trichotomy (g (latticeCast b+u)) c with hlt|heq|hgt
  · let ε := (c-g (latticeCast b+u))/2
    have hp : 0 < ε := by dsimp [ε]; linarith
    have hsmall : g (latticeCast b+u) < c-ε := by dsimp [ε]; linarith
    filter_upwards [plane ε hp, hg.eventually (Iio_mem_nhds hsmall)] with n hn hng
    exact ⟨fun _ => (hn _ (PlaneLimit.cell_norm (hθ n))).1 hng,
      fun h => False.elim (lt_asymm hlt h)⟩
  · exact Eventually.of_forall fun _ => ⟨fun h => False.elim (h.ne heq),
      fun h => False.elim (h.ne heq.symm)⟩
  · let ε := (g (latticeCast b+u)-c)/2
    have hp : 0 < ε := by dsimp [ε]; linarith
    have hsmall : c+ε < g (latticeCast b+u) := by dsimp [ε]; linarith
    filter_upwards [plane ε hp, hg.eventually (Ioi_mem_nhds hsmall)] with n hn hng
    exact ⟨fun h => False.elim (lt_asymm hgt h),
      fun _ => (hn _ (PlaneLimit.cell_norm (hθ n))).2 hng⟩

set_option maxHeartbeats 1000000 in
/-- If an offset switches in a sequence of dilations, a subsequence admits
one order of tangent cuts. Occupied ties at the test shift belong to the
common switching set. Outside a small set of reference shifts there are
no ties at all. -/
theorem sequential_good {D : Set (d → ℝ)} (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (Atoms.region D))
    (B : Finset (d → ℤ)) {δ : ℝ} (hδ : 0 < δ)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {z : ℕ → d → ℤ} {θ : ℕ → d → ℝ} (hθ : ∀ n, θ n ∈ unitCell)
    {V : ℕ → Finset (d → ℤ)} (hV : ∀ n, CoversSwitches (D := D) (L n) (V n))
    (i : d → ℤ) {α β : ℕ → d → ℝ}
    (hα : ∀ n, α n ∈ unitCell) (hβ : ∀ n, β n ∈ unitCell)
    (hin : ∀ n, latticeCast (z n+i)+α n ∈ L n • D)
    (hout : ∀ n, latticeCast (z n+i)+β n ∉ L n • D) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ᶠ n in atTop,
      WindowGood bnd B δ (L (χ n)) (z (χ n)) (θ (χ n)) (V (χ n)) := by
  obtain ⟨ψ,hψ,g,hg,c,plane⟩ := PlaneLimit.subsequential_halfspaces bnd smooth hL
    i hα hβ hin hout
  have hball (n : ℕ) : θ (ψ n) ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact PlaneLimit.cell_norm (hθ _)
  obtain ⟨u,hu,τ,hτ,hlim⟩ := (isCompact_closedBall (0 : d → ℝ) 1).tendsto_subseq hball
  let χ := ψ ∘ τ
  have hχ : StrictMono χ := hψ.comp hτ
  refine ⟨χ,hχ,?_⟩
  have hun : ‖u‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
  have p (b : d → ℤ) (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ v : d → ℝ, ‖v‖ ≤ R →
        (g (latticeCast b+v) < c-ε → latticeCast (z (χ n)+b)+v ∈ L (χ n) • D) ∧
        (c+ε < g (latticeCast b+v) → latticeCast (z (χ n)+b)+v ∉ L (χ n) • D) :=
    hτ.tendsto_atTop.eventually (plane b R ε hR hε)
  have hs : ∀ᶠ n in atTop, ∀ b ∈ B,
      (g (latticeCast b+u) < c → z (χ n)+b ∈ sites bnd (L (χ n)) (θ (χ n))) ∧
      (c < g (latticeCast b+u) → z (χ n)+b ∉ sites bnd (L (χ n)) (θ (χ n))) := by
    apply (Finset.eventually_all B).2
    intro b _
    have hseq := eventual_signs (D := D) (L := L ∘ χ) (z := z ∘ χ)
      (θ := θ ∘ χ) (fun n => hθ (χ n)) hlim b (fun ε hp => p b 1 ε (by norm_num) hp)
    filter_upwards [hseq] with n hn
    let hmem := sampled bnd (L (χ n)) (θ (χ n)) (hθ (χ n)) (z (χ n)+b)
    exact ⟨fun h => hmem.mpr (hn.1 h), fun h hi => hn.2 h (hmem.mp hi)⟩
  obtain ⟨w,hw,hwg⟩ := strictly_positive_small g hg
  have hminus : ‖u-w‖ ≤ 3 := (norm_sub_le u w).trans (by linarith)
  have hplus : ‖u+w‖ ≤ 3 := (norm_add_le u w).trans (by linarith)
  have hties : ∀ᶠ n in atTop, ∀ b ∈ B,
      g (latticeCast b+u) = c → z (χ n)+b ∈ V (χ n) := by
    apply (Finset.eventually_all B).2
    intro b _
    filter_upwards [p b 3 (g w/2) (by norm_num) (by positivity)] with n hn heq
    apply hV (χ n) (z (χ n)+b) (u-w) (u+w) hminus hplus
    · apply (hn _ hminus).1
      rw [show latticeCast b+(u-w) = (latticeCast b+u)-w by abel, map_sub, heq]
      linarith
    · apply (hn _ hplus).2
      rw [show latticeCast b+(u+w) = (latticeCast b+u)+w by abel, map_add, heq]
      linarith
  obtain ⟨ε,hε,Bad,hBad,hvol,hfin,haway⟩ := small_bad g hg B c hδ
  have href := (Finset.eventually_all B).2
    (fun b _ => p b 1 ε (by norm_num) hε)
  filter_upwards [hs,hties,href] with n hn ht hr
  let zn := z (χ n)
  let Ln := L (χ n)
  let A := sites bnd Ln (θ (χ n))
  refine ⟨form g,threshold g c zn u,cut_from_signs g c zn u B A hn,
    level_from_ties g c zn u B A (V (χ n)) ht,Bad,hBad,hvol,hfin,?_⟩
  intro v hv hnotBad
  let A' := sites bnd Ln v
  have hh (b : d → ℤ) (hb : b ∈ B) :
      (g (latticeCast b+v) < c → zn+b ∈ A') ∧
      (c < g (latticeCast b+v) → zn+b ∉ A') := by
    have ha := haway v hv hnotBad b hb
    have hpair := hr b hb v (PlaneLimit.cell_norm hv)
    let hmem := sampled bnd Ln v hv (zn+b)
    constructor
    · intro h
      apply hmem.mpr
      apply hpair.1
      rw [abs_of_neg (sub_neg.mpr h)] at ha
      linarith
    · intro h hi
      apply hpair.2 _ (hmem.mp hi)
      rw [abs_of_pos (sub_pos.mpr h)] at ha
      linarith
  refine ⟨threshold g c zn v,cut_from_signs g c zn v B A' hh,?_⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hsub := level_from_ties g c zn v B A' (∅ : Finset (d → ℤ)) (by
    intro b hb heq
    have ha := haway v hv hnotBad b hb
    rw [heq, sub_self, abs_zero] at ha
    linarith)
  exact Finset.notMem_empty x (hsub hx)

private theorem switch_of_crop {D : Set (d → ℝ)} (bnd : Bornology.IsBounded D)
    (L : ℝ) (B : Finset (d → ℤ)) (z : d → ℤ) {θ v : d → ℝ}
    (hθ : θ ∈ unitCell) (hv : v ∈ unitCell)
    (h : crop B z (sites bnd L θ) ≠ crop B z (sites bnd L v)) :
    ∃ b ∈ B, ∃ α β : d → ℝ, α ∈ unitCell ∧ β ∈ unitCell ∧
      latticeCast (z+b)+α ∈ L • D ∧ latticeCast (z+b)+β ∉ L • D := by
  have hx : ∃ x, ¬ (x ∈ crop B z (sites bnd L θ) ↔ x ∈ crop B z (sites bnd L v)) := by
    by_contra! hall
    exact h (Finset.ext hall)
  obtain ⟨x,hx⟩ := hx
  have heq : z + (x-z) = x := by abel
  by_cases hleft : x ∈ crop B z (sites bnd L θ)
  · have hright : x ∉ crop B z (sites bnd L v) := fun hr =>
      hx ⟨fun _ => hr, fun _ => hleft⟩
    obtain ⟨hs,hb⟩ := Finset.mem_filter.mp hleft
    refine ⟨x-z,hb,θ,v,hθ,hv,?_,?_⟩
    · rw [heq]
      exact (sampled bnd L θ hθ x).mp hs
    · rw [heq]
      intro hi
      exact hright (Finset.mem_filter.mpr ⟨(sampled bnd L v hv x).mpr hi,hb⟩)
  · have hright : x ∈ crop B z (sites bnd L v) := by
      by_contra ho
      exact hx ⟨fun h => (hleft h).elim, fun h => (ho h).elim⟩
    obtain ⟨hs,hb⟩ := Finset.mem_filter.mp hright
    refine ⟨x-z,hb,v,θ,hv,hθ,?_,?_⟩
    · rw [heq]
      exact (sampled bnd L v hv x).mp hs
    · rw [heq]
      intro hi
      exact hleft (Finset.mem_filter.mpr ⟨(sampled bnd L θ hθ x).mpr hi,hb⟩)

set_option maxHeartbeats 1000000 in
/-- The uniform local cut statement at all sufficiently large scales. -/
theorem eventually_good {D : Set (d → ℝ)} (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (Atoms.region D))
    (B : Finset (d → ℤ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ (z : d → ℤ) (θ : d → ℝ) (V : Finset (d → ℤ)),
      θ ∈ unitCell → CoversSwitches (D := D) L V →
      (∃ v ∈ unitCell, crop B z (sites bnd L θ) ≠ crop B z (sites bnd L v)) →
      WindowGood bnd B δ L z θ V := by
  by_contra hf
  have hfreq := Filter.not_eventually.mp hf
  have hswitch : ∃ᶠ L : ℝ in atTop, ∃ b ∈ B,
      ∃ (z : d → ℤ) (θ : d → ℝ) (V : Finset (d → ℤ)) (α β : d → ℝ),
        θ ∈ unitCell ∧ CoversSwitches (D := D) L V ∧
        α ∈ unitCell ∧ β ∈ unitCell ∧
        latticeCast (z+b)+α ∈ L • D ∧ latticeCast (z+b)+β ∉ L • D ∧
        ¬ WindowGood bnd B δ L z θ V := by
    apply hfreq.mono
    intro L h
    push Not at h
    obtain ⟨z,θ,V,hθ,hV,⟨v,hv,hdiff⟩,hbad⟩ := h
    obtain ⟨b,hb,α,β,hα,hβ,hin,hout⟩ := switch_of_crop bnd L B z hθ hv hdiff
    exact ⟨b,hb,z,θ,V,α,β,hθ,hV,hα,hβ,hin,hout,hbad⟩
  obtain ⟨b,hb,hfreqb⟩ := (Finset.frequently_exists B).mp hswitch
  have hlarge (n : ℕ) : ∃ L : ℝ, (n : ℝ) ≤ L ∧
      ∃ (z : d → ℤ) (θ : d → ℝ) (V : Finset (d → ℤ)) (α β : d → ℝ),
        θ ∈ unitCell ∧ CoversSwitches (D := D) L V ∧
        α ∈ unitCell ∧ β ∈ unitCell ∧
        latticeCast (z+b)+α ∈ L • D ∧ latticeCast (z+b)+β ∉ L • D ∧
        ¬ WindowGood bnd B δ L z θ V := by
    obtain ⟨L,hL,hge⟩ := (hfreqb.and_eventually (eventually_ge_atTop (n : ℝ))).exists
    exact ⟨L,hge,hL⟩
  choose L hge z θ V α β hθ hV hα hβ hin hout hbad using hlarge
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono hge tendsto_natCast_atTop_atTop
  obtain ⟨χ,_,hgood⟩ := sequential_good bnd smooth B hδ hL hθ hV b hα hβ hin hout
  obtain ⟨n,hn⟩ := hgood.exists
  exact hbad (χ n) hn

#print axioms eventually_good

end Lattice.PlaneCut
