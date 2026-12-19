module

public import Lattice.ColdPolynomialIntegral
public import Lattice.ShiftTrace
public import Continuum.VarianceBudget

/-! Linearity of the comparison functional on the admissible tests. -/

@[expose] public section
noncomputable section
open scoped Classical Polynomial
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Continuum.CutTrace (Profile Represents)
open Lattice.Symbol Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
namespace Lattice.ColdBasis

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {B : H →L[ℂ] H} {F : (ℝ → ℝ) → ℝ}

theorem profile_zero : Profile.{u} (fun _ => 0) := ⟨rfl,fun _ _ _ => summable_zero⟩

theorem profile_add {f g : ℝ → ℝ} (hf : Profile.{u} f) (hg : Profile.{u} g) :
    Profile.{u} (fun t => f t+g t) := ⟨by simp [hf.zero,hg.zero],fun e he h =>
      (hf.sum e he h).add (hg.sum e he h)⟩

theorem profile_mul {f : ℝ → ℝ} (hf : Profile.{u} f) (c : ℝ) :
    Profile.{u} (fun t => c*f t) := ⟨by simp [hf.zero],fun e he h => (hf.sum e he h).mul_left c⟩

omit [CompleteSpace H] in
theorem represents_zero (h : Represents B F) : F (fun _ => 0) = 0 := by
  obtain ⟨s,v,hs⟩ := h
  rw [← hs _ profile_zero,tsum_zero]

omit [CompleteSpace H] in
theorem represents_add (h : Represents B F) {f g : ℝ → ℝ} (hf : Profile.{u} f) (hg : Profile.{u} g) :
    F (fun t => f t+g t) = F f+F g := by
  obtain ⟨s,v,hs⟩ := h
  rw [← hs _ (profile_add hf hg),← hs _ hf,← hs _ hg]
  exact (hf.sum s.level (Continuum.RankShift.levels s v) v.light).tsum_add
    (hg.sum s.level (Continuum.RankShift.levels s v) v.light)

omit [CompleteSpace H] in
theorem represents_mul (h : Represents B F) {f : ℝ → ℝ} (hf : Profile.{u} f) (c : ℝ) :
    F (fun t => c*f t) = c*F f := by
  obtain ⟨s,v,hs⟩ := h
  rw [← hs _ (profile_mul hf c),← hs _ hf]
  exact (hf.sum s.level (Continuum.RankShift.levels s v) v.light).tsum_mul_left c

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {S : Set (UnitAddTorus d)}

def delta (bnd : Bornology.IsBounded D) (m : MeasurableSet S)
    (G : ℝ → (ℝ → ℝ) → ℝ) (f : ℝ → ℝ) (L : ℝ) :=
  areaInv d L*(ShiftTrace.mean (SiteTrace.trace (sea m) f) (sites bnd L)-G L f)

def RankControl (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (bnd : Bornology.IsBounded D) (m : MeasurableSet S) (G : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  ∀ q ∈ Ioo (0:ℝ) 1, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ L in atTop,
    ∀ θ ∈ unitCell, ∃ A B : H →L[ℂ] H,
      Represents A (fun f => SiteTrace.trace (sea m) f (sites bnd L θ)) ∧
      Represents B (G L) ∧ Continuum.RankBound.Cost (A-B) q (M/areaInv d L)

omit [CompleteSpace H] in
theorem comparison_representation (bnd : Bornology.IsBounded D) (m : MeasurableSet S)
    (G : ℝ → (ℝ → ℝ) → ℝ) (h : RankControl H bnd m G) :
    ∀ᶠ L in atTop, ∃ B : H →L[ℂ] H, Represents B (G L) := by
  obtain ⟨M,hM,e⟩ := h (1/2) (by norm_num)
  filter_upwards [e] with L hL
  obtain ⟨A,B,hA,hB,c⟩ := hL 0 (by simp [unitCell])
  exact ⟨B,hB⟩

theorem delta_integral (op : IsOpen D) (bnd : Bornology.IsBounded D) (m : MeasurableSet S)
    (G : ℝ → (ℝ → ℝ) → ℝ) (f : ℝ → ℝ) {L : ℝ} (p : 0 < L) :
    delta bnd m G f L = ∫ θ in unitCell,
      areaInv d L*(SiteTrace.trace (sea m) f (sites bnd L θ)-G L f) := by
  rw [delta,integral_const_mul,integral_sub
    (ShiftTrace.sites_integrable op bnd p (SiteTrace.trace (sea m) f))
    (integrableOn_const (unitCell_volume (ι := d) ▸ ENNReal.one_ne_top)),ShiftTrace.cell_const]
  rfl

theorem delta_integrable (op : IsOpen D) (bnd : Bornology.IsBounded D) (m : MeasurableSet S)
    (G : ℝ → (ℝ → ℝ) → ℝ) (f : ℝ → ℝ) {L : ℝ} (p : 0 < L) :
    IntegrableOn (fun θ => areaInv d L*(SiteTrace.trace (sea m) f (sites bnd L θ)-G L f)) unitCell :=
  ((ShiftTrace.sites_integrable op bnd p (SiteTrace.trace (sea m) f)).sub
    (integrableOn_const (unitCell_volume (ι := d) ▸ ENNReal.one_ne_top))).const_mul _

omit [CompleteSpace H] in
theorem delta_add (op : IsOpen D) (bnd : Bornology.IsBounded D) (m : MeasurableSet S)
    (G : ℝ → (ℝ → ℝ) → ℝ) {L : ℝ} (p : 0 < L) (h : Represents B (G L))
    {f g : ℝ → ℝ} (hf : Profile.{u} f) (hg : Profile.{u} g) :
    delta bnd m G (fun t => f t+g t) L = delta bnd m G f L+delta bnd m G g L := by
  rw [delta_integral op bnd m G _ p,delta_integral op bnd m G f p,delta_integral op bnd m G g p,
    ← integral_add (delta_integrable op bnd m G f p) (delta_integrable op bnd m G g p)]
  apply integral_congr_ae
  exact ae_of_all _ fun θ => by dsimp only; rw [SiteTrace.trace_add,represents_add h hf hg]; ring

omit [CompleteSpace H] in
theorem delta_mul (op : IsOpen D) (bnd : Bornology.IsBounded D) (m : MeasurableSet S)
    (G : ℝ → (ℝ → ℝ) → ℝ) {L : ℝ} (p : 0 < L) (h : Represents B (G L))
    {f : ℝ → ℝ} (hf : Profile.{u} f) (c : ℝ) :
    delta bnd m G (fun t => c*f t) L = c*delta bnd m G f L := by
  rw [delta_integral op bnd m G _ p,delta_integral op bnd m G f p,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun θ => by dsimp only; rw [SiteTrace.trace_smul,represents_mul h hf c]; ring

omit [CompleteSpace H] in
theorem delta_zero (bnd : Bornology.IsBounded D) (m : MeasurableSet S)
    (G : ℝ → (ℝ → ℝ) → ℝ) {L : ℝ} (h : Represents B (G L)) : delta bnd m G (fun _ => 0) L=0 := by
  simp [delta,ShiftTrace.mean,represents_zero h]

end Lattice.ColdBasis
