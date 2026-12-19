module

public import Continuum.DressedProjection

/-!
# Balanced comparison of two off-diagonal products
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.TraceForm (Has)
open Continuum.TraceDefect (Diagonal Cross defect)
open Continuum.DressedProjection (Solves Separates left right)
namespace Continuum.BalancedPair

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {P Q L R V X Y χ : H →L[ℂ] H}
variable {τ : (H →L[ℂ] H) → ℂ} {s t : ℂ}

/-- The same cross term occurs on both sides of the comparison. No unitarity
or invertibility is required of an approximating map. -/
def Balanced (A B L R : H →L[ℂ] H) : Prop := ∃ r, Has (L*B) r ∧ Has (A*R) r

omit [CompleteSpace H] in
theorem sandwich (p : Diagonal P τ) (X Y U W B : H →L[ℂ] H) :
    Balanced (Cross X P Y) B (U * Cross X P Y * W) (W * B * U) :=
  TraceDefect.swap p X Y U W B

omit [CompleteSpace H] in
theorem scale (h : Balanced A B L R) (c : ℂ) : Balanced A B (c • L) (c • R) := by
  obtain ⟨r,l,k⟩ := h
  rw [Balanced,smul_mul_assoc,mul_smul_comm]
  exact ⟨_,TraceForm.smul l c,TraceForm.smul k c⟩

omit [CompleteSpace H] in
theorem add {M N : H →L[ℂ] H} (h : Balanced A B L R) (g : Balanced A B M N) :
    Balanced A B (L+M) (R+N) := by
  obtain ⟨r,l,k⟩ := h
  obtain ⟨w,o,p⟩ := g
  rw [Balanced,add_mul,mul_add]
  exact ⟨_,TraceForm.add l o,TraceForm.add k p⟩

omit [CompleteSpace H] in
theorem sum {ι : Type*} {L R : ι → H →L[ℂ] H} (s : Finset ι)
    (h : ∀ i ∈ s, Balanced A B (L i) (R i)) :
    Balanced A B (∑ i ∈ s, L i) (∑ i ∈ s, R i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Balanced,mul_zero,zero_mul]
    exact ⟨0,TraceForm.zero,TraceForm.zero⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self _ _))
      (ih fun _ k => h _ (Finset.mem_insert_of_mem k))

def out (Q V X Y L : H →L[ℂ] H) (c : ℂ) :=
  right Q V * X * (Cross X Q Y - c • L) * Y * left Q V

def back (P X Y R : H →L[ℂ] H) (c : ℂ) :=
  Y * (R - c • Cross Y P X) * X

theorem identity (p : Diagonal P τ) (d : Solves P Q V) (a : Separates χ X Y)
    (w : χ*V = V*χ) (h : Has (Cross X Q Y * Cross Y Q X) s)
    (k : Has (Cross X P Y * Cross Y P X) t)
    (g : Balanced (Cross X P Y) (Cross Y Q X) L R) (c : ℂ) :
    s - c^2*t = defect τ χ (out Q V X Y L c) - c * defect τ χ (back P X Y R c) := by
  obtain ⟨r,l,o⟩ := g
  have f : Has _ _ := TraceForm.sub h (TraceForm.smul l c)
  have j : Has _ _ := TraceForm.sub o (TraceForm.smul k c)
  rw [← smul_mul_assoc,← sub_mul] at f
  rw [← mul_smul_comm,← mul_sub] at j
  have e := TraceForm.unique f (DressedProjection.deformed d w a p _)
  have u := TraceForm.unique j (DressedProjection.undressed a p _)
  unfold out back
  rw [← e,← neg_eq_iff_eq_neg.mpr u]
  ring

end Continuum.BalancedPair
