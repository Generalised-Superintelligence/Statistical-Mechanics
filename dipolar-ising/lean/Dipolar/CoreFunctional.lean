module

public import Dipolar.PureKernel
public import Dipolar.SpinWindow

/-!
# A finite cell functional for the local part

Average each pair over the same period square before evaluating
the finite linear functional. This makes the pure value independent
of the origin. Its sum for a finite edit is exactly the local part
of the energy on the infinite lattice.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.TiledSquare
open Dipolar.FiniteChange Dipolar.FiniteFilter Dipolar.DefectCore
open Dipolar.FilterSwap Dipolar.TailSplit Dipolar.DefectChannels
open Dipolar.OpenHamiltonian (bonds)

namespace Dipolar.CoreFunctional

variable (P : Exponent)

def avg (n : ℕ) (x : Config) (a : Site) :=
  (∑ i ∈ SpectralLaw.box n, spin i x * spin (a+i) x) / area n

def value (n : ℕ) (B : Finset Site) (x : Config) (J : ℝ) :=
  localPart P J (Nat.succ_pos n) (SpectralLaw.box n) B (avg n x)

def range (n : ℕ) (S B : Finset Site) :=
  B ∪ region n ∪ bonds ∪ B.biUnion (fun a => (S ×ˢ S).image (fun i => a+(i.1-i.2)))

def window (n : ℕ) (B : Finset Site) :=
  let S := SpectralLaw.box n
  S ∪ (range (n+1) S B).biUnion fun a => S.image (a+·)

variable {n : ℕ} {S B D : Finset Site} {x y : Config} {f g : Kernel}

theorem local_part (p : 0 < n) (J : ℝ) (h : ∀ a ∈ range n S B, f a = g a) :
    localPart P J p S B f = localPart P J p S B g := by
  have r (a : Site) (e : a ∈ B) : average S f a = average S g a := by
    unfold average
    congr 1
    exact sum_congr rfl fun i u => h _ (mem_union_right _ (mem_biUnion.mpr
      ⟨a,e,mem_image_of_mem _ u⟩))
  have w (a : Site) (e : a ∈ B) : f a = g a :=
    h a (mem_union_left _ (mem_union_left _ (mem_union_left _ e)))
  have b (a : Site) (e : a ∈ region n) : f a = g a :=
    h a (mem_union_left _ (mem_union_left _ (mem_union_right _ e)))
  have c (a : Site) (e : a ∈ bonds) : f a = g a :=
    h a (mem_union_left _ (mem_union_right _ e))
  simp only [localPart,localExchange]
  rw [sum_congr (s₁ := B) rfl (fun a e => by rw [r a e,w a e]),
      sum_congr (s₁ := region n) rfl (fun a e => by rw [b a e]),
      sum_congr (s₁ := bonds) rfl (fun a e => by rw [c a e])]

theorem same (J : ℝ) (h : ∀ a ∈ window n B, x a = y a) :
    value P n B x J = value P n B y J := by
  apply local_part
  intro a e
  apply congrArg (· / area n)
  exact sum_congr rfl fun i b => by
    simp only [spin,h i (mem_union_left _ b),h (a+i) (mem_union_right _
      (mem_biUnion.mpr ⟨a,e,mem_image_of_mem _ b⟩))]

theorem reference (e : tile n x = x) (l : clean (SpectralLaw.box n) (n+1) x)
    (B : Finset Site) (J : ℝ) :
    value P n B x J = P.bulk (pair (law n x)) J := by
  have a : avg n x = pair (law n x) := by
    funext b
    rw [pair_eq,e,avg]
  rw [value,a,PureKernel.identity P e l]

theorem per_site (h : Agrees D x y) (n : ℕ) (a : Site) :
    HasSum (fun i => avg n (shift i y) a - avg n (shift i x) a) (loss D x y a) := by
  have r (b : Site) (_ : b ∈ SpectralLaw.box n) :
      HasSum (fun i => FilteredPairs.pair x y a (b+i)) (loss D x y a) :=
    (Equiv.addLeft b).hasSum_iff.mpr (FilteredPairs.raw h _)
  have u := (hasSum_sum r).div_const (area n)
  have e : (∑ _ ∈ SpectralLaw.box n, loss D x y a)/area n = loss D x y a := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (area_pos n).ne'
  rw [e] at u
  simpa only [avg,spin_shift,FilteredPairs.pair,sum_sub_distrib,sub_div,add_assoc] using u

theorem pairs {F G : Site → Kernel} {d : Kernel}
    (h : ∀ a, HasSum (fun i => F i a - G i a) (d a)) (S : Finset Site) (a : Site) :
    HasSum (fun i => average S (F i) a - average S (G i) a) (average S d a) := by
  simpa only [average,sum_sub_distrib,sub_div] using
    (hasSum_sum (s := S ×ˢ S) (fun j _ => h (a+(j.1-j.2)))).div_const ((S.card:ℝ)^2)

theorem functional {F G : Site → Kernel} {d : Kernel}
    (h : ∀ a, HasSum (fun i => F i a - G i a) (d a))
    (J : ℝ) (p : 0 < n) (S B : Finset Site) :
    HasSum (fun i => localPart P J p S B (F i) - localPart P J p S B (G i))
      (localPart P J p S B d) := by
  have a := hasSum_sum (s := B) fun a _ =>
    ((pairs h S a).mul_left (P.effective S a)).add ((h a).mul_left (P.rest S a))
  have b := hasSum_sum (s := region n) fun u _ => (h u).mul_left (coefficient P p S B u)
  have c := hasSum_sum (s := bonds) fun u _ => (h u).mul_left J
  have v := ((a.add b).sub c).div_const 2
  simp only [localPart,localExchange,mul_sub,sum_add_distrib,sum_sub_distrib] at v ⊢
  refine v.congr_fun ?_
  intro i
  ring

theorem change (h : Agrees D x y) (J : ℝ) (n : ℕ) (B : Finset Site) :
    HasSum (fun i => value P n B (shift i y) J - value P n B (shift i x) J)
      (localPart P J (Nat.succ_pos n) (SpectralLaw.box n) B (loss D x y)) :=
  functional P (F := fun i => avg n (shift i y)) (G := fun i => avg n (shift i x))
    (per_site h n) J _ _ _

end Dipolar.CoreFunctional
