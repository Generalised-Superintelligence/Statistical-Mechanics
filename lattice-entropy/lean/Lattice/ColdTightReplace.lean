module

public import Lattice.ColdTightOccupation

/-!
# Uniform replacement on tight families

Uniform convergence on single Fourier basis vectors extends to all
columns of every tight family. The finite window controls the main
sum, and contractivity controls the omitted tail.
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap UnitAddTorus
open scoped Classical InnerProductSpace lp
namespace Lattice.ColdTight

open Lattice.LatticeFourier (Torus basis multiplier multiplier_norm)
open Lattice.Symbol (Occupation)

variable {d : Type*} [Fintype d]

abbrev Pair (d : Type*) [Fintype d] := Op d × Op d

def PairBasisLimit (R : ℕ → Set (Pair d)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p∈R n, ∀ j : Index d,
    ‖(p.1-p.2) (basis d j)‖ ≤ ε

theorem pair_limit_fixed (F : Set (Op d)) :
    PairBasisLimit (fun _ => {p : Pair d | p.1=p.2 ∧ p.1∈F}) := by
  intro ε hε
  exact Eventually.of_forall fun _ p hp j => by
    rw [hp.1,sub_self,zero_apply,norm_zero]; exact hε.le

theorem pair_limit_single {A : ℕ → Op d} {B : Op d} (h : UniformBasisLimit A B) :
    PairBasisLimit (fun n => {(A n,B)}) := by
  intro ε hε
  filter_upwards [h ε hε] with n hn p hp j
  have he : p=(A n,B) := hp
  rw [he]
  exact hn j

theorem pair_limit_union {R S : ℕ → Set (Pair d)} (hR : PairBasisLimit R) (hS : PairBasisLimit S) :
    PairBasisLimit (fun n => R n ∪ S n) := by
  intro ε hε
  filter_upwards [hR ε hε,hS ε hε] with n h₁ h₂ p hp j
  exact hp.elim (fun h => h₁ p h j) (fun h => h₂ p h j)

theorem pair_limit_finset_union {ι : Type*} (J : Finset ι) (R : ι → ℕ → Set (Pair d))
    (h : ∀ k∈J, PairBasisLimit (R k)) : PairBasisLimit (fun n => ⋃ k∈J, R k n) := by
  induction J using Finset.induction_on with
  | empty =>
    intro ε hε
    exact Eventually.of_forall fun _ p hp _ => False.elim (by simp at hp)
  | insert k J hk ih =>
    have h₁ := h k (Finset.mem_insert_self _ _)
    have h₂ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have he : (fun n => ⋃ i∈insert k J, R i n) = fun n => R k n ∪ ⋃ i∈J, R i n := by
      funext n; rw [Finset.set_biUnion_insert]
    rw [he]
    exact pair_limit_union h₁ h₂

theorem finite_clip_replacement (D : Op d) (v : Torus d) (hv : ‖v‖≤1)
    (S : Finset (Index d)) (j : Index d) {δ : ℝ}
    (hδ : ∀ i : Index d, ‖D (basis d i)‖≤δ) :
    ‖D (localClip S j v)‖ ≤ (S.card:ℝ)*δ := by
  rw [local_clip_sum,map_sum]
  simp only [map_smul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ S, δ := by
      apply Finset.sum_le_sum; intro i _
      rw [norm_smul]
      exact (mul_le_mul ((coefficient_norm_le v (j+i)).trans hv) (hδ (j+i))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp [nsmul_eq_mul]

theorem pair_uniform_on_tight {R : ℕ → Set (Pair d)} (h : PairBasisLimit R)
    (hR : ∀ n, ∀ p∈R n, ‖p.1‖≤1 ∧ ‖p.2‖≤1)
    {F : Set (Op d)} (hF : Tight F) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀ p∈R n, ∀ A∈F, ∀ j : Index d,
      ‖(p.1-p.2) (A (basis d j))‖ ≤ ε := by
  obtain ⟨S,hS⟩ := hF.tail (ε/4) (by positivity)
  let δ := ε/2/((S.card:ℝ)+1)
  have hδ : 0<δ := by positivity
  filter_upwards [h δ hδ] with n hn p hp A hA j
  let v := A (basis d j)
  let D := p.1-p.2
  have hv : ‖v‖≤1 := contraction_apply_basis A (hF.contraction A hA) j
  have hD : ‖D‖≤2 := (norm_sub_le _ _).trans (by linarith [(hR n p hp).1,(hR n p hp).2])
  have hmain := finite_clip_replacement D v hv S j (hn p hp)
  have htail : ‖D (localTail S j v)‖ ≤ 2*(ε/4) :=
    (D.le_of_opNorm_le hD _).trans (mul_le_mul_of_nonneg_left (hS A hA j) (by norm_num))
  have he : D v = D (localClip S j v) + D (localTail S j v) := by rw [← map_add,local_decomp]
  change ‖D v‖ ≤ ε
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add hmain htail).trans ?_)
  have h' : ((S.card:ℝ)+1)*δ = ε/2 := by
    unfold δ; rw [mul_comm,div_mul_cancel₀ _ (by positivity)]
  linarith

set_option maxHeartbeats 600000 in
theorem uniform_replace {a : ℕ → UnitAddTorus d → ℝ} {b : UnitAddTorus d → ℝ}
    (ha : ∀ n, Occupation (a n)) (hb : Occupation b)
    (h : Tendsto (fun n => Lattice.FejerSymbol.vector (ha n)) atTop (𝓝 (Lattice.FejerSymbol.vector hb)))
    {F : Set (Op d)} (hF : Tight F) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀ A∈F, ∀ j : Index d,
      ‖(multiplier (ha n)-multiplier hb) (A (basis d j))‖ ≤ ε := by
  let R (n : ℕ) : Set (Pair d) := {(multiplier (ha n),multiplier hb)}
  have hp : PairBasisLimit R := pair_limit_single (basis_limit ha hb h)
  have hc : ∀ n, ∀ p∈({(multiplier (ha n),multiplier hb)} : Set (Pair d)), ‖p.1‖≤1 ∧ ‖p.2‖≤1 := by
    intro n p hp
    have he : p=(multiplier (ha n),multiplier hb) := hp
    rw [he]
    exact ⟨multiplier_norm (ha n),multiplier_norm hb⟩
  have hh := pair_uniform_on_tight (R := R) hp hc hF ε hε
  filter_upwards [hh] with n hn A hA j
  exact hn (multiplier (ha n),multiplier hb) (by simp [R]) A hA j

def replacementPairs (F : Set (Op d)) (A : ℕ → Op d) (B : Op d) (n : ℕ) : Set (Pair d) :=
  {p | p.1=p.2 ∧ p.1∈F} ∪ {(A n,B)}

theorem replacement_pair_limit {F : Set (Op d)} {A : ℕ → Op d} {B : Op d} (h : UniformBasisLimit A B) :
    PairBasisLimit (replacementPairs F A B) := pair_limit_union (pair_limit_fixed F) (pair_limit_single h)

end Lattice.ColdTight
