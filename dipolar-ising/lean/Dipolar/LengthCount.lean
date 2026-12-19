module

public import Dipolar.LengthWindow

/-!
# A finite-width error bound for the number of contributing lengths
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.RunEnergy (U tail)
open Dipolar.RunLength (E first)
open Dipolar.RunSeries (line)
open Dipolar.FoldedRotation (wave UniformLaw)
open scoped Classical
open Dipolar.LengthScale
open Dipolar.RunRemainder (constant R exact_energy)
open Dipolar.LengthProfile (profile weight)
open Dipolar.LengthWindow
namespace Dipolar.LengthCount

def interval (r b : ℝ) := Finset.Icc ⌈r-b⌉₊ ⌊r+b⌋₊

private lemma mem {n : ℕ} {r b : ℝ} (h : 0 ≤ r+b) :
    n ∈ interval r b ↔ |(n:ℝ)-r| ≤ b := by
  rw [interval, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff h,abs_le]
  constructor <;> rintro ⟨l,t⟩ <;> constructor <;> linarith

theorem cardinality {r b : ℝ} (p : 1 ≤ b) (h : b ≤ r) :
    |((interval r b).card:ℝ) - 2*b| ≤ 1 := by
  have u := Nat.ceil_lt_add_one (show 0 ≤ r-b by linarith)
  have v := Nat.lt_floor_add_one (r+b)
  have e : ⌈r-b⌉₊ ≤ ⌊r+b⌋₊ + 1 := Nat.ceil_le.mpr (by push_cast;linarith)
  rw [interval,Nat.card_Icc,Nat.cast_sub e,Nat.cast_add_one,abs_le]
  have t := Nat.floor_le (show 0 ≤ r+b by linarith)
  constructor <;> linarith [Nat.le_ceil (r-b)]

variable {h : ℕ} {J : ℝ}

theorem coefficient (h : ℕ) : 2 * radius h = 2 * √6 / π * √h := by
  rw [radius,a,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    show (6:ℝ) = 3*2 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  ring

/-- Include any subset of the possible equality cases at the upper cutoff. -/
theorem bound (t : 500 ≤ center h) {S : Set ℕ}
    (l : ∀ n, 0 < n → U (h+1) J n < E h J → n ∈ S)
    (u : ∀ n ∈ S, 0 < n ∧ U (h+1) J n ≤ E h J) :
    S.Finite ∧ |(S.ncard:ℝ) - 2 * √6 / π * √h| ≤ 9 := by
  have b := wide t
  have r := limits t
  let L := interval (center (h+1)) (radius h-4)
  let H := interval (center (h+1)) (radius h+4)
  have d : (L : Set ℕ) ⊆ S := by
    intro n hn
    obtain ⟨p,e⟩ := inside t ((mem (by linarith : 0 ≤ center (h+1)+(radius h-4))).mp hn) J
    exact l n p e
  have g : S ⊆ (H : Set ℕ) := by
    intro n hn
    obtain ⟨p,e⟩ := u n hn
    exact (mem (by linarith : 0 ≤ center (h+1)+(radius h+4))).mpr (outside t p e)
  have f := H.finite_toSet.subset g
  have lo := Set.ncard_le_ncard d f
  have hi := Set.ncard_le_ncard g H.finite_toSet
  rw [Set.ncard_coe_finset] at lo hi
  have x : (L.card:ℝ) ≤ S.ncard := by exact_mod_cast lo
  have y : (S.ncard:ℝ) ≤ H.card := by exact_mod_cast hi
  have v : |(L.card:ℝ)-2*(radius h-4)| ≤ 1 := cardinality (by linarith) (by linarith)
  have w : |(H.card:ℝ)-2*(radius h+4)| ≤ 1 := cardinality (by linarith) (by linarith)
  refine ⟨f,?_⟩
  rw [← coefficient,abs_le]
  constructor <;> linarith only [x,y,abs_le.mp v,abs_le.mp w]

/-- The square-root count holds uniformly in exchange, even if it varies
with the integer width. -/
theorem count (p : 1000 ≤ h) (J : ℝ) :
    |(({n : ℕ | 0 < n ∧ U (h+1) J n < E h J} : Set ℕ).ncard:ℝ) -
      2 * √6 / π * √h| ≤ 9 := by
  have t : 500 ≤ center h := by
    have a : (1000:ℝ) ≤ h := by exact_mod_cast p
    unfold center
    nlinarith [slope.1]
  exact (bound (J := J) t (S := {n : ℕ | 0 < n ∧ U (h+1) J n < E h J})
    (fun _ a b => ⟨a,b⟩) (fun _ m => ⟨m.1,m.2.le⟩)).2

end Dipolar.LengthCount
