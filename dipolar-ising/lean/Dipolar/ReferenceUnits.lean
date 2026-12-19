module

public import Dipolar.ReferenceSeries

/-!
# Common denominators for lengths and cosine coefficients
-/

@[expose] public section
noncomputable section
open Finset Dipolar.Packed Dipolar.ReferenceCode Dipolar.ReferenceSeries
open Dipolar.SeriesTail Dipolar.OddMesh Dipolar.WindowProfile
open Dipolar.TailMoments (width)
open Dipolar.WideEnclosure (loc)

namespace Dipolar.ReferenceUnits

def norm (L : ℕ) := (Nat.factorial (2*L):ℝ) * (M:ℝ)^(2*L)
def height (s : ℝ) (i : ℕ) := s^(2*(i+1)) / fact i

variable {k m i r j a₀ L : ℕ} {u v x D s : ℝ} {d p : Code}

theorem base (i : ℕ) : (siteNum i:ℝ) = M*site 96 i := by
  unfold siteNum site loc M width
  push_cast
  ring

theorem reflected (t : i ∈ range 96) : (mateNum i:ℝ) = M*n (site 96 i) := by
  have a : siteNum i ≤ 2*M := by rw [mem_range] at t;unfold siteNum M;omega
  rw [mateNum,Nat.cast_sub a,base i,n]
  push_cast
  ring

theorem left (t : i ∈ range 96) (h : r ≤ 1) :
    (legA i r:ℝ) = M*a (site 96 i) (r/256) := by
  have l : 384*(i+1) ≤ M := by rw [mem_range] at t;unfold M;omega
  have g : 193*r ≤ M-384*(i+1) := by rw [mem_range] at t;unfold M;omega
  rw [legA,Nat.cast_sub g,Nat.cast_sub l]
  unfold a site loc M width
  push_cast
  ring

theorem right (t : i ∈ range 96) (r : ℕ) :
    (legB i r:ℝ) = M*b (site 96 i) (r/256) := by
  have l : 128*(i+1) ≤ M := by rw [mem_range] at t;unfold M;omega
  rw [legB,Nat.cast_add,Nat.cast_sub l]
  unfold b site loc M width
  push_cast
  ring

theorem clear (h : 2*(j+1) ≤ L) :
    (↑(Nat.factorial L / Nat.factorial (2*(j+1)) * M^(L-2*(j+1)):ℕ):ℝ) *
      (M:ℝ)^(2*(j+1)) = (Nat.factorial L:ℝ) * (M:ℝ)^L / fact j := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_div (Nat.factorial_dvd_factorial h)
    (by positivity : (Nat.factorial (2*(j+1)):ℝ) ≠ 0),mul_assoc,← pow_add,
    Nat.sub_add_cancel h,div_mul_eq_mul_div]
  rfl

theorem coefficient (e : (a₀:ℝ) = M*s) (h : j < L) :
    (↑(Nat.factorial (2*L) / Nat.factorial (2*(j+1)) * M^(2*L-2*(j+1)) *
      a₀^(2*(j+1)):ℕ):ℝ) = norm L * height s j := by
  rw [Nat.cast_mul,Nat.cast_pow,e,mul_pow,← mul_assoc,clear (by omega : 2*(j+1) ≤ 2*L)]
  unfold norm height
  ring

theorem projection (e : (a₀:ℝ) = M*s) (t : 0 < L)
    (a : Gives k m u v d D) (b : Gives k m u v p (D*x^2)) :
    Gives k m u v (delta d p L a₀) (D^L * norm L * MixedTaylor.jump L x s) := by
  have h (j : ℕ) (r : j < L) : Gives k m u v (tcoef L a₀ (j+1)) (norm L * height s j) := by
    rw [← coefficient e r]
    exact constant _
  have w := evaluate a b h t
  rw [delta]
  convert w using 1
  unfold MixedTaylor.jump
  congr 1
  apply sum_congr rfl
  intro j _
  unfold MixedTaylor.row height
  ring

end Dipolar.ReferenceUnits
