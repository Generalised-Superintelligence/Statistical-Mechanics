module

public import Dipolar.HullSource

/-!
# A pressure theorem for dilute gases with periodic backgrounds

The finite catalogue may depend on the comparison box. Pressure is
defined relative to the empty arrangement. Uniform control of one
site and of the price of describing its enclosing object suffices
for a perimeter estimate on every finite set.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary
open Thermal Thermal.Hulls Thermal.HullGas Thermal.HullBounds
open Dipolar.CutSites Dipolar.HullSource

namespace Dipolar.ContourPressure

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {G : Model Site Γ}
variable {Q : Finset Site} {η B M W r : ℝ} {n : ℕ} {L : Finset Site → ℝ}

def price (n : ℕ) (η M W r : ℝ) := HullSurface.bound η (HullSource.rate n η M W) r

structure Data (G : Model Site Γ) (Q : Finset Site) (L : Finset Site → ℝ)
    (n : ℕ) (η B M W r : ℝ) where
  valid : Finset Site → (Γ → ℝ) → Prop
  X : Site → Γ → ℝ
  Y : Site → Γ → ℝ
  localHull : Local G
  dilute : Dilute G valid η B
  zero : valid Q 0
  physical : ∀ D ⊆ Q, L D = log (Z G D 0)
  neutral : Neutral G valid Q X Y n
  exterior : Exterior G valid Q X M W
  code : HullSurface.Affordable G Q η (HullSource.rate n η M W) r

omit [DecidableEq Γ] in
theorem empty (G : Model Site Γ) : log (Z G ∅ 0) = 0 := by
  classical
  have e : plans G ∅ = {∅} := by
    ext A
    rw [mem_singleton]
    constructor
    · intro a
      refine eq_empty_iff_forall_notMem.mpr fun g h => ?_
      exact (G.live g).ne_empty (subset_empty.mp (((mem G).mp a).1 _ h))
    · rintro rfl; exact HullGas.empty ..
  simp [Z,e,score]

omit [DecidableEq Γ] in
theorem nonneg (G : Model Site Γ) (D : Finset Site) : 0 ≤ log (Z G D 0) := by
  apply log_nonneg
  have h := single_le_sum (f := fun A => exp (score G 0 A))
    (fun A _ => (exp_pos _).le) (HullGas.empty G D)
  simpa [Z,score] using h

theorem site (d : Data G Q L n η B M W r) {i : Site} (v : i ∈ Q) :
    |L {i}| ≤ 2*η := by
  have u := singleton_subset_iff.mpr v
  have m := PressureRemoval.site d.dilute (d.dilute.restrict d.zero u) i
  rw [d.physical _ u,abs_of_nonneg (nonneg ..)]
  simpa only [erase_singleton,empty,sub_zero] using m

theorem fit (d : Data G Q L n η B M W r) (m : 0 ≤ M) (w : 0 ≤ W) (a : 0 ≤ r) :
    ∃ f : Site → ℝ, ∀ D ⊆ Q, |L D - ∑ i ∈ D, f i| ≤ price n η M W r * perimeter D := by
  have s := source d.dilute d.zero d.neutral m w d.exterior
  obtain ⟨f,t⟩ := HullSurface.simultaneous d.localHull d.dilute d.zero
    (HullSource.positive n d.dilute.rare m w) s a d.code
  exact ⟨f,fun D h => by rw [d.physical D h]; exact t D h⟩

def realized (L : Finset Site → ℝ) (n : ℕ) (η B M W r : ℝ) :=
  ∀ Q : Finset Site, ∃ (Γ : Type) (_ : Fintype Γ) (_ : DecidableEq Γ) (G : Model Site Γ),
    Nonempty (Data G Q L n η B M W r)

theorem bulk (h : realized L n η B M W r) (m : 0 ≤ M) (w : 0 ≤ W) (a : 0 ≤ r)
    {k : ℕ} (p : 0 < k) (per : EntropySurface.periodic L k) :
    let C := price n η M W r
    ∃ q : ℝ, ∀ D : Finset Site, |L D - D.card * q| ≤
      (C + 4*k*(2*η+4*C)) * perimeter D := by
  have one (i : Site) : |L {i}| ≤ 2*η := by
    obtain ⟨Γ,f,v,G,⟨d⟩⟩ := h {i}
    exact site d (mem_singleton_self _)
  have y : EntropySurface.fits L (price n η M W r) := by
    intro Q
    obtain ⟨Γ,f,v,G,⟨d⟩⟩ := h Q
    exact fit d m w a
  have z : 0 ≤ η := by linarith only [(abs_nonneg _).trans (one 0)]
  have s := HullSource.positive n z m w
  have nn : 0 ≤ price n η M W r := by
    unfold price HullSurface.bound HullSurface.rate
    positivity
  exact EntropySurface.bulk p per y nn one

end Dipolar.ContourPressure
