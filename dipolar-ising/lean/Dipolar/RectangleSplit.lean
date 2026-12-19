module

public import Dipolar.ReversalEnergy

/-!
# Separation of straight sides and corners

The correction for the exchange on nearest-neighbor pairs has
zero mixed term. Thus the corner integral involves only the
long-range interaction.
-/

@[expose] public section
noncomputable section
open Dipolar.PlaneKernel Dipolar.Stationary Dipolar.PlaneEnergy
open Dipolar.StrongPlaquette Dipolar.TiedBackground Dipolar.ReversalEnergy
open Dipolar.SpectralGap (sign sign_norm)
open Dipolar.OpenHamiltonian Dipolar.IntervalPairs
namespace Dipolar.RectangleSplit

def straight (m : ℕ) (a : Site) := coupling c₁ a * (loss m a.1 * sign a.2)
def side (m : ℕ) := 2 * ∑' a, straight m a

theorem phase_one (a : Site) : spin a (phase 1) = neel a := by
  obtain ⟨i,j⟩ := a
  rw [read (by decide : 0 < 1),one,mul_comm]
  rfl

theorem field : (∑' a, coupling c₁ a * neel a) = 2 * bulk neel c₁ := by
  have e (a : Site) : mid (phase 1) 0 a = 2 * neel a := by
    simp only [mid,phase_one,add_zero,neel,Prod.fst_zero,Prod.snd_zero,Prod.fst_neg,Prod.snd_neg,
      SpectralGap.sign_zero,SpectralGap.sign_neg]
    ring
  have h := TiedBackground.field (member (.inl (rfl : 1 = 1))) (symm (.inl rfl))
  simp_rw [e,mul_left_comm (coupling c₁ _) (2:ℝ)] at h
  rw [tsum_mul_left] at h
  linarith only [h]

theorem base : Summable (fun a => coupling c₁ a * neel a) := by
  apply weighted_sum (B := 1)
  intro a
  rw [neel,norm_mul,sign_norm,sign_norm,one_mul]

theorem summable (m : ℕ) : Summable (straight m) := by
  unfold straight
  apply weighted_sum (B := m)
  intro a
  rw [norm_mul,sign_norm,mul_one]
  exact bound _ _

theorem symmetric (a : Site) : coupling c₁ a.swap = coupling c₁ a := by
  rcases a with ⟨i,j⟩
  simp only [OpenHamiltonian.formula,Prod.swap_prod_mk,radiusSq,add_comm]
  rfl

theorem zero (m n : ℕ) (a : Site) :
    interaction a * CornerIntegral.weight m n a = coupling c₁ a * CornerIntegral.weight m n a := by
  by_cases e : a ∈ bonds
  · simp only [bonds,Finset.mem_insert,Finset.mem_singleton] at e
    rcases e with rfl|rfl|rfl|rfl <;>
      simp [CornerIntegral.weight,Corners.east,Corners.north,IntervalPairs.zero]
  · simp [coupling,exchange,e]

theorem identity (m n : ℕ) (a : Site) :
    coupling c₁ a * (pairs m a.1 * pairs n a.2) =
    (m:ℝ)*n * (coupling c₁ a * neel a) + n * straight m a + m * straight n a.swap +
      interaction a * CornerIntegral.weight m n a := by
  rw [zero,straight,straight,symmetric,CornerIntegral.weight,neel]
  simp only [Prod.fst_swap,Prod.snd_swap,loss]
  ring

theorem split (m n : ℕ) : amount m n =
    n * side m + m * side n + 2 * CornerIntegral.corner m n := by
  have f : Summable (fun a : Site => straight n a.swap) := (summable n).prod_symm
  have e : (∑' a : Site, straight n a.swap) = ∑' a, straight n a :=
    (Equiv.prodComm ℤ ℤ).tsum_eq _
  have u := base.mul_left ((m:ℝ)*n)
  have v := (summable m).mul_left (n:ℝ)
  have w := f.mul_left (m:ℝ)
  rw [amount,internal]
  simp_rw [identity]
  rw [((u.add v).add w).tsum_add (CornerIntegral.summable _ _),(u.add v).tsum_add w,
    u.tsum_add v,tsum_mul_left,tsum_mul_left,tsum_mul_left,e,field]
  unfold side CornerIntegral.corner CheckerSelection.single c₁
  ring

end Dipolar.RectangleSplit
