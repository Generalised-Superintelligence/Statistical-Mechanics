module

public import Dipolar.SpinWindow
public import Dipolar.ShapeRecord
public import Thermal.MatrixMass

/-!
# The distance paid for by a contour

A filled support still has both coordinate projections in those
of the support. Its fence lies in a square with at most 64^n cells
around every point in the body, where n is the support size.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.GridPath Dipolar.GridOutside
open Dipolar.SupportWalk Dipolar.GridHoles Dipolar.SpinWindow
open Thermal Thermal.FillingCode
namespace Dipolar.FenceRange

def region (j : ℕ) := square (2*(j+1)+1)

theorem width {a b : Site} {l : List Step} (h : b ∈ visits a l) :
    a.1 - l.length ≤ b.1 ∧ b.1 ≤ a.1 + l.length := by
  induction l generalizing a with
  | nil =>
    simp [visits] at h
    simp [h]
  | cons d l ih =>
    have v := d.property
    simp only [CutSites.moves,mem_product,mem_Icc] at v
    rw [visits,mem_insert] at h
    rw [List.length_cons]
    rcases h with rfl|k
    · omega
    · have u := ih k
      simp only [Prod.fst_add] at u
      omega

theorem reach {S : Finset Site} {i k : Site} {j : ℕ} (c : GridPath.connected S)
    (m : i ∈ fill S) (p : k ∈ fence (fill S)) (e : j+1 = S.card) :
    k-i ∈ region j := by
  obtain ⟨u,z,v⟩ := near.mp p
  obtain ⟨x,y⟩ := mem_product.mp (GridOutside.inside (GridOutside.mem.mp m))
  obtain ⟨s,t⟩ := mem_product.mp (GridOutside.inside (GridOutside.mem.mp z))
  obtain ⟨a,da,ea⟩ := mem_image.mp x
  obtain ⟨b,db,eb⟩ := mem_image.mp y
  obtain ⟨r,dr,er⟩ := mem_image.mp s
  obtain ⟨l,dl,el⟩ := mem_image.mp t
  obtain ⟨wa,ma,ha⟩ := code c da
  obtain ⟨wb,mb,hb⟩ := code c db
  have q := width (l := wa) (a := a) (b := r) (ha.symm ▸ dr)
  have f := height (l := wb) (a := b) (b := l) (hb.symm ▸ dl)
  rw [ma,ea,er] at q
  rw [mb,eb,el] at f
  rw [GridPotential.coord] at v
  rw [region,SpinWindow.inside,Prod.fst_sub,Prod.snd_sub]
  omega

theorem cardinal (j : ℕ) : (region j).card ≤ 64^(j+1) := by
  have e : (region j).card = (4*j+7)^2 := by
    rw [region,square,card_product,Int.card_Icc,← pow_two]
    congr 1
    omega
  have t : 4*j+7 ≤ 8^(j+1) := by
    clear e
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ]; omega
  rw [e]
  exact (Nat.pow_le_pow_left t 2).trans (by rw [← pow_mul,mul_comm,pow_mul]; norm_num)

def piece (K τ : ℝ) (i k : Site) (j : ℕ) :=
  if k-i ∈ region j then (K*exp (-τ))^(j+1) else 0

def reachMatrix (K τ : ℝ) (i k : Site) := ∑' j, piece K τ i k j

variable {K τ : ℝ}

theorem nn (a : 0 ≤ K) (i k : Site) (j : ℕ) : 0 ≤ piece K τ i k j := by
  unfold piece
  split <;> positivity

theorem reflect (K τ : ℝ) (i k : Site) (j : ℕ) : piece K τ i k j = piece K τ k i j := by
  have e : k-i ∈ region j ↔ i-k ∈ region j := by
    simp only [region,SpinWindow.inside,Prod.fst_sub,Prod.snd_sub]
    omega
  simp only [piece,e]

theorem section_bound (a : 0 ≤ K) (i : Site) (S : Finset Site) (j : ℕ) :
    ∑ k ∈ S, piece K τ i k j ≤ (ratio K τ)^(j+1) := by
  have e : (S.filter (fun k => k-i ∈ region j)).card ≤ (region j).card :=
    card_le_card_of_injOn (fun k => k-i) (fun k m => (mem_filter.mp m).2)
      (fun k _ l _ h => sub_left_inj.mp h)
  simp only [piece,← sum_filter,sum_const,nsmul_eq_mul]
  have q : ((S.filter (fun k => k-i ∈ region j)).card : ℝ) ≤ (64:ℝ)^(j+1) := by
    exact_mod_cast e.trans (cardinal j)
  rw [show ratio K τ = 64*(K*exp (-τ)) by unfold ratio; ring,mul_pow 64]
  exact mul_le_mul_of_nonneg_right q (by positivity)

theorem finite (a : 0 ≤ K) (e : ratio K τ < 1) (i k : Site) : Summable (piece K τ i k) := by
  apply summable_of_sum_le (c := budget K τ) (nn a i k)
  intro S
  refine le_trans ?_ (ShapeSum.geo (by unfold ratio; positivity) e S)
  exact sum_le_sum fun j _ => by simpa only [sum_singleton] using section_bound (τ := τ) a i {k} j

theorem row (a : 0 ≤ K) (e : ratio K τ < 1) (i : Site) (S : Finset Site) :
    ∑ k ∈ S, reachMatrix K τ i k ≤ budget K τ := by
  unfold reachMatrix
  rw [← Summable.tsum_finsetSum (fun k (_ : k ∈ S) => finite a e i k)]
  apply Real.tsum_le_of_sum_le (fun j => sum_nonneg fun k _ => nn a i k j)
  intro T
  exact (sum_le_sum fun j _ => section_bound (τ := τ) a i S j).trans
    (ShapeSum.geo (by unfold ratio; positivity) e T)

theorem bound (a : 0 ≤ K) (e : ratio K τ < 1) :
    MatrixMass.Bound (reachMatrix K τ) (budget K τ) := by
  refine ⟨fun i k => tsum_nonneg (nn a i k),row a e,fun k S => ?_⟩
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (row a e k S)
  exact fun i _ => tsum_congr (reflect K τ i k)

end Dipolar.FenceRange
