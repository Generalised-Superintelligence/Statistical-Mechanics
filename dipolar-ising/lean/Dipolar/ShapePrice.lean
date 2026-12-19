module

public import Dipolar.HoleField
public import Thermal.FillingCode

/-!
# One contour estimate pays for the surface comparison

The cost bound needed here is proportional to the excluded area.
The probability estimate is on the unfilled contour, uniformly in
exterior fields. No probability estimate for an individual decoration
with a rate proportional to its area is assumed.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.BoundaryBudget
open Dipolar.StaticField Dipolar.MarkInteraction
open Thermal Thermal.Hulls Thermal.HullGas Thermal.HullBounds Thermal.FillingCode

namespace Dipolar.ShapePrice

variable {W Γ Λ : Type*} [Zero W] [DecidableEq Λ] [Fintype Γ] [DecidableEq Γ]
variable {G : Model Site Γ} {T : Γ → Site → W} {m : W → ℝ} {v r : Site → ℝ}
variable {D Q : Finset Site} {A : Finset Γ} {g : Γ} {h : Γ → ℝ}
variable {s : Γ → Λ} {n : Λ → ℕ} {K L τ c : ℝ}

def Suppressed (G : Model Site Γ) (T : Γ → Site → W) (m : W → ℝ)
    (v r : Site → ℝ) (s : Γ → Λ) (n : Λ → ℕ) (τ : ℝ) :=
  ∀ {D h}, valid m v r G T D h → rare s n τ (chance G D h)

def cost (K L τ c B : ℝ) :=
  (2+τ+(L+B/2+HullSurface.rate (budget K τ) c))*budget K τ

omit [Fintype Γ] in
theorem row (u : System G T m v r) (q : G.legal Q A) (a : g ∈ A) :
    |HullScore.influence G A g| ≤ mass (v+r) * size G g := by
  have e : RemoteRows.Outside G (G.body g) (A.erase g) (fun _ => 1) :=
    ⟨fun _ b _ d n => Model.separate q (mem_erase.mp b).2 (mem_erase.mp d).2 n,
      fun _ b => Model.separate q (mem_erase.mp b).2 a (mem_erase.mp b).1,by simp⟩
  have x : RemoteRows.valid G (G.body g) (RemoteRows.field G (A.erase g) (fun _ => 1)) :=
    ⟨_,_,e,fun _ _ => rfl⟩
  have eq : HullScore.influence G A g = RemoteRows.field G (A.erase g) (fun _ => 1) g := by
    unfold HullScore.influence HullGas.total RemoteRows.field
    rw [← add_sum_erase _ _ a,G.diagonal,zero_add]
    exact sum_congr rfl fun j _ => by rw [one_mul,G.symmetric]
  rw [eq]
  have b := TwoMoments.total (channels u)
  have e' := TwoMoments.cover (channels u) x g (Subset.refl _)
  refine e'.trans ((sum_le_sum (fun i _ => cap b (G.body g) i)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (G.inside g)))
    (BoundaryBudget.positive b)

theorem frequency (l : Layout G s n K) (e : ratio K τ < 1)
    (y : Suppressed G T m v r s n τ) : MarkInteraction.frequency G T m v r (budget K τ) := by
  intro D h p i _
  refine le_trans ?_ (charge l e (fun _ => nonneg ..) (y p) i)
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun k b => mem_filter.mpr ⟨mem_univ _,((Occupancy.allowed ..).mp b).2⟩
  exact fun k _ _ => mul_nonneg (nonneg ..) (zero_le_one.trans (one G k))

theorem code (u : System G T m v r) (l : Layout G s n K) (e : ratio K τ < 1)
    (t : 0 ≤ τ) (a : 0 ≤ L) (z : 0 ≤ c) (p : ∀ g, |G.cost g| ≤ L * size G g)
    (y : Suppressed G T m v r s n τ) (Q : Finset Site) :
    HullSurface.Affordable G Q (budget K τ) c (cost K L τ c (mass (v+r))) := by
  let B := mass (v+r)
  have b : 0 ≤ B := BoundaryBudget.positive (TwoMoments.total (channels u))
  let w := fun g => (L+B/2) * size G g
  have h : 0 ≤ budget K τ := nonnegative l.base e
  have q : 0 ≤ HullSurface.rate (budget K τ) c := by unfold HullSurface.rate; positivity
  refine ⟨fun g => length τ (n (s g)),w,fun _ => nn t _,
    fun g => mul_nonneg (by positivity) (zero_le_one.trans (one G g)),?_,?_⟩
  · intro A d g f
    apply (abs_add_le ..).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (add_le_add (p g) (div_le_div_of_nonneg_right (row u d f) (by norm_num))).trans
      (le_of_eq (by unfold w B; ring))
  · intro i
    have r0 := y (absent u.main (shorter u) m G T Q)
    have k (g : Γ) : w g + HullSurface.rate (budget K τ) c * size G g ≤
        (L+B/2+HullSurface.rate (budget K τ) c) * size G g := (add_mul ..).symm.le
    simpa only [ShapeSum.hit,HullSurface.price,add_assoc,cost,B] using!
      FillingCode.cost l e t (fun _ => nonneg ..) r0 i (by positivity) k

end Dipolar.ShapePrice
