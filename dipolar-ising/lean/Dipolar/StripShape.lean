module

public import Dipolar.StripCatalog

/-!
# Reconstruction of the reversed sites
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
open Dipolar.StripCatalog
namespace Dipolar.StripShape

def decode (t : List ℕ) : Finset Site :=
  (Ico (0:ℤ) t.length ×ˢ Ico (0:ℤ) 4).filter fun i =>
    StripWord.bit (t[i.1.toNat]?.getD 0) i.2.toNat

def place (p : Site) (A : Finset Site) := A.image (fun i => p + i)

theorem placed (i p : Site) (A : Finset Site) :
    i ∈ place p A ↔ i-p ∈ A := by
  rw [place,mem_image]
  constructor
  · rintro ⟨a,h,rfl⟩
    simpa using h
  exact fun h => ⟨_,h,add_sub_cancel ..⟩

variable {R : Finset Site} {W : Window} {l : ℤ}

def shape (W : Window) (f : ℤ → Mask) (l : ℤ) :=
  text W (f l) (f (l+1)) (f (l+2)) (f (l+3))

theorem read (f : ℤ → Mask) (l : ℤ) (W : Window) (i j : ℤ)
    (a : W.lo < i) (b : i < W.hi) (c : l ≤ j) (d : j ≤ l+3) :
    StripWord.bit ((shape W f l)[(i-(W.lo+1)).toNat]?.getD 0) (j-l).toNat = f j i := by
  let y := pack (f l) (f (l+1)) (f (l+2)) (f (l+3))
  have h := cell y W.lo (size W) (i-(W.lo+1)).toNat (by unfold size; omega)
  rw [show W.lo + 1 + ↑(i-(W.lo+1)).toNat = i by omega] at h
  change StripWord.bit ((word y W.lo (size W))[_]?.getD 0) _ = _
  rw [h,Option.getD_some]
  obtain ⟨s,t,u,v,_⟩ := bits (f l i) (f (l+1) i) (f (l+2) i) (f (l+3) i)
  rcases (by omega : j = l ∨ j = l+1 ∨ j = l+2 ∨ j = l+3) with rfl|rfl|rfl|rfl
  · simpa [y, pack] using s
  · simpa [y, pack] using t
  · simpa [y, pack] using u
  · simpa [y, pack] using v

theorem physical (g : Span W (StripeStrip.row R) l (l+3)) :
    R = place (W.lo+1,l) (decode (shape W (StripeStrip.row R) l)) := by
  ext ⟨i,j⟩
  simp only [placed,decode,mem_filter,mem_product,mem_Ico,Prod.fst_sub,Prod.snd_sub]
  have n : (shape W (StripeStrip.row R) l).length = size W := StripScan.length ..
  rw [n]
  constructor
  · intro h
    have e : StripeStrip.row R j i = true := decide_eq_true h
    obtain ⟨a,b⟩ := g.pad j _ e
    have c : l ≤ j := le_of_not_gt fun r => by rw [g.before _ r] at e; contradiction
    have d : j ≤ l+3 := le_of_not_gt fun r => by rw [g.after _ r] at e; contradiction
    exact ⟨by unfold size; omega,(read _ _ _ _ _ a b c d).trans e⟩
  rintro ⟨⟨a,b⟩,e⟩
  unfold size at a
  rw [read _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)] at e
  exact of_decide_eq_true e

theorem exhaust {D : Finset Site} {x y : Config} (v : pattern W x)
    (u : StripeLaw.optimal (s 1) 1 x) (a : Agrees D x y)
    (b : reversal x y R) (n : R.Nonempty) (e : difference (s 1) D x y ≤ 12/5) :
    ∃ (p : Site) (t : List ℕ), t ∈ catalog (W.phase p.1) ∧ R = place p (decode t) := by
  obtain ⟨⟨i,j⟩,m,h⟩ := exists_min_image R Prod.fst n
  obtain ⟨⟨k,q⟩,z,c⟩ := exists_max_image R Prod.fst n
  obtain ⟨⟨i',l⟩,m',h'⟩ := exists_min_image R Prod.snd n
  obtain ⟨⟨k',r⟩,z',c'⟩ := exists_max_image R Prod.snd n
  let V : Window := { W with lo := i-1, hi := k+1 }
  let f := StripeStrip.row R
  have g : Span V f l (max (l+3) r) := by
    constructor
    · intro A
      have p : pattern V x := v
      have t := estimate p b u a A
      have : (↑(∑ j ∈ A, layer V f j) : ℝ) ≤ 1920 := by
        change (↑(∑ j ∈ A, layer V f j) : ℝ) ≤ _ at t
        linarith only [t,e]
      exact_mod_cast this
    · intro t d w
      have w' : (d,t) ∈ R := of_decide_eq_true w
      have p : i ≤ d := h _ w'
      have o : d ≤ k := c _ w'
      change i-1 < d ∧ d < k+1
      omega
    · intro t d
      funext s
      have p : (s,t) ∉ R := fun w => d.not_ge (h' _ w)
      simp [f,StripeStrip.row,StripeStrip.empty,p]
    · intro t d
      funext s
      have p : (s,t) ∉ R := fun w => (lt_of_le_of_lt (le_max_right ..) d).not_ge (c' _ w)
      simp [f,StripeStrip.row,StripeStrip.empty,p]
  have top : f l ≠ StripeStrip.empty := fun w => by
    have o : f l i' = true := decide_eq_true m'
    rw [w] at o
    contradiction
  have bot : l+3 < max (l+3) r → f (max (l+3) r) ≠ StripeStrip.empty := by
    intro t w
    have o : f (max (l+3) r) k' = true := by rw [max_eq_right (by omega)]; exact decide_eq_true z'
    rw [w] at o
    contradiction
  obtain ⟨d,o⟩ := runs g (le_max_left ..) top bot
  have a₁ : hit f (V.lo+1) := ⟨j,by change f j (i-1+1) = _; rw [sub_add_cancel]; exact decide_eq_true m⟩
  have b₁ : hit f (V.hi-1) := ⟨q,by change f q (k+1-1) = _; rw [add_sub_cancel_right]; exact decide_eq_true z⟩
  obtain ⟨r₁,t⟩ := StripCatalog.list o a₁ b₁
  rw [r₁,show l+3-1 = l+2 by omega] at t
  rw [r₁] at g
  exact ⟨(V.lo+1,l),shape V f l,t,physical g⟩

end Dipolar.StripShape
