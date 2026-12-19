module

public import Dipolar.StripCharge

/-!
# An exhaustive list of shapes at the first ordinary crossing
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip (reversal)
open Dipolar.FirstBand (s)
open Dipolar.StripeStencil
open Dipolar.StencilReading (value agrees)
open scoped Classical
open Dipolar.StripeStrip Dipolar.StripBlocks Dipolar.StripBudget
open Dipolar.StripScan Dipolar.StripCharge Dipolar.StripEnumeration
namespace Dipolar.StripCatalog

variable {W : Window} {f : ℤ → Mask} {l k r : ℤ}

def hit (f : ℤ → Mask) (i : ℤ) := ∃ j, f j i = true

theorem active (g : Runs W f l k r) {i : ℤ} (e : hit f i) :
    pack (f l) (f (l+1)) (f (r-1)) (f r) i ≠ 0 := by
  obtain ⟨j,h⟩ := e
  intro z
  obtain ⟨a,b,c,d⟩ := (bits ..).2.2.2.2.2.mp z
  rcases lt_trichotomy j l with t|rfl|t
  · rw [g.before j t] at h
    contradiction
  · exact Bool.false_ne_true (a.symm.trans h)
  rcases lt_trichotomy j r with u|rfl|u
  · rcases lt_or_ge j k with p|p
    · rw [g.first j t p,b] at h
      contradiction
    rw [g.second j p u,c] at h
    contradiction
  · exact Bool.false_ne_true (d.symm.trans h)
  rw [g.after j u] at h
  contradiction

theorem occurs {a : Mask} (e : a ≠ StripeStrip.empty) : ∃ i, a i = true := by
  by_contra! h
  exact e (funext fun i => Bool.eq_false_iff.mpr (h i))

theorem list (g : Runs W f l k r) (a : hit f (W.lo+1)) (b : hit f (W.hi-1)) :
    r = l+3 ∧ text W (f l) (f (l+1)) (f (r-1)) (f r) ∈ catalog (W.phase (W.lo+1)) := by
  have w : W.lo+1 < W.hi := by obtain ⟨j,e⟩ := a; exact (g.pad j _ e).2
  let y := pack (f l) (f (l+1)) (f (r-1)) (f r)
  have v : W.lo + (size W : ℤ) = W.hi - 1 := by unfold size; omega
  have o : y W.lo = 0 := out (g.pad _) (g.pad _) (g.pad _) (g.pad _) (.inl rfl.le)
  have z : y (W.lo + ↑(size W)) ≠ 0 := v.symm ▸ active g b
  have q := StripScan.final z
  rw [o] at q
  have d := StripScan.bound (f := y) (fun _ => (bits ..).2.2.2.2.1) W.lo (size W)
  have c := compress g
  rw [← equality (g.pad _) (g.pad _) (g.pad _) (g.pad _) (by omega)] at c
  have first : (word y W.lo (size W)).any (fun a => StripWord.bit a 0) = true := by
    obtain ⟨i,h⟩ := occurs g.start
    obtain ⟨s,t⟩ := g.pad _ _ h
    exact seen s (by omega) ((bits ..).1.trans h)
  have last : decide (l+2 < k) = true ∨ decide (k+1 < r) = true →
      (word y W.lo (size W)).any (fun a => StripWord.bit a 3) = true := by
    intro h
    have := g.left
    have := g.right
    simp only [decide_eq_true_eq] at h
    obtain ⟨i,e⟩ := occurs (g.last (by omega))
    obtain ⟨s,t⟩ := g.pad _ _ e
    exact seen s (by omega) ((bits ..).2.2.2.1.trans e)
  have act : y (W.lo+1) ≠ 0 := active g a
  unfold text at c ⊢
  change StripWord.run _ _ _ (word y _ _) ≤ _ at c
  change _ ∧ word y _ _ ∈ _
  rw [W.step]
  generalize hn : size W = n at q d c first last ⊢
  cases n with
  | zero => unfold size at hn; omega
  | succ n =>
    simp only [word] at q d c first last ⊢
    obtain ⟨e,u,j⟩ := StripSound.classify (W.bound _) act d q c first last
    simp only [decide_eq_false_iff_not] at e u
    have := g.left
    have := g.right
    exact ⟨by omega,j⟩

end Dipolar.StripCatalog
