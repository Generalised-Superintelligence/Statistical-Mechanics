module

public import Dipolar.TunedStrip

/-!
# Removing the area cutoff in a finite region

The limiting exchange belongs to every strip. For fixed D the area
cutoff is eventually invisible. Comparison with the center of the
strip then costs at most G |D|/(n+1). A single compactness argument
gives common bulk coefficients for all domains, labels and sources.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Dipolar.PlaneKernel Dipolar.EdgeBoundary
open Dipolar.StaticField Dipolar.HoleSwap Dipolar.StripStep Dipolar.TunedStrip
open Thermal Thermal.SecantRoot

namespace Dipolar.FinalPressure

variable {W Λ Ω : Type*} [Zero W] (A : Data W Λ Ω)

def free (w : ℝ) (q : Λ) (D : Finset Site) (f : Site → W → ℝ) :=
  U A D.card w q D f

def stable :=
  ∀ w, |w| ≤ 1 → ∀ q D f, allowed A.m A.v A.r D f →
    ∀ n, D.card ≤ n → U A n w q D f = free A w q D f

def restored (w : ℝ) (q : Λ) (D : Finset Site) (f : Site → W → ℝ) :=
  free A w q D f + D.card*(if A.phase q then w else 0)

variable {A} {z : ℕ → ℝ} {w : ℝ} {p : ℕ → Bool → ℝ}
variable (b : Rates A) (s : admissible A) (r : Roots A z w)
variable (t : stable A) (h : ∀ n, old A n (z n) (p n)) (k : ∀ n, p n false - p n true = z n)

include b s r t h k

theorem compare (n : ℕ) (q : Λ) (D : Finset Site) (f : Site → W → ℝ)
    (g : allowed A.m A.v A.r D f) (d : D.card ≤ n) :
    |free A w q D f - D.card*p n (A.phase q)| ≤ A.c*perimeter D + A.G*radius n*D.card := by
  have y := s n (z n) (p n) (h n) (k n) (bound b r n)
  have x := change (h n) (y.near w (inside b r n).2) q D f g
  rw [← t w (r.small.trans b.small) q D f g n d]
  exact x

theorem cluster : ∃ u : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun n => p (φ n) false) atTop (𝓝 u) := by
  let D : Finset Site := {0}
  let q := A.rep false
  let l := free A w q D 0
  let B := max (p 0 false) (l + A.c*perimeter D + A.G)
  have u (n : ℕ) : p n false ∈ Set.Icc 0 B := by
    have i := Previous.excess (h n) q
    rw [Function.comp_apply,show A.phase q = false from A.right _] at i
    refine ⟨i,?_⟩
    by_cases g : n = 0
    · subst n; exact le_max_left ..
    have d : D.card = 1 := card_singleton _
    have y := s n (z n) (p n) (h n) (k n) (bound b r n)
    have v := compare b s r t h k n q D 0 (StripStep.zero y (inside b r n).2 D)
      (by omega)
    rw [show A.phase q = false from A.right _,d,Nat.cast_one,one_mul,mul_one] at v
    have a : radius n ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity)
    apply le_trans _ (le_max_right ..)
    unfold l
    linarith only [(abs_le.mp v).1,mul_le_of_le_one_right b.pos a]
  obtain ⟨x,_,φ,m,c⟩ := isCompact_Icc.tendsto_subseq u
  exact ⟨x,φ,m,c⟩

theorem common : ∃ u : ℝ, ∀ q D f, allowed A.m A.v A.r D f →
    |restored A w q D f - D.card*u| ≤ A.c*perimeter D := by
  obtain ⟨u,φ,m,c⟩ := cluster b s r t h k
  have d := m.tendsto_atTop
  have limit : Tendsto radius atTop (𝓝 0) := by
    unfold radius
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨u,fun q D f g => ?_⟩
  have v : Tendsto (fun n => p (φ n) (A.phase q)) atTop
      (𝓝 (u - (if A.phase q then w else 0))) := by
    cases a : A.phase q
    · simpa using c
    · have y (n) : p (φ n) true = p (φ n) false - z (φ n) := by linarith only [k (φ n)]
      simpa [y,Function.comp_def] using c.sub (r.limit.comp d)
  have x := (tendsto_const_nhds (x := free A w q D f) |>.sub
    (v.const_mul (D.card:ℝ))).abs
  have y := tendsto_const_nhds (x := A.c*perimeter D) |>.add
    (((limit.comp d).const_mul A.G).mul_const (D.card:ℝ))
  have j := le_of_tendsto_of_tendsto x y
    ((d.eventually (eventually_ge_atTop D.card)).mono (fun n l => compare b s r t h k _ q D f g l))
  rw [mul_zero,zero_mul,add_zero] at j
  convert j using 2
  unfold restored
  ring

omit h k r in
theorem pressure (i : initial A) :
    ∃ w u : ℝ, |w| ≤ 8*η A ∧ ∀ q D f, allowed A.m A.v A.r D f →
      |restored A w q D f - D.card*u| ≤ A.c*perimeter D := by
  obtain ⟨z,w,r⟩ := construct b i s
  choose p h k using r.balance
  obtain ⟨u,l⟩ := common b s r t h k
  exact ⟨w,u,r.small,l⟩

end Dipolar.FinalPressure
