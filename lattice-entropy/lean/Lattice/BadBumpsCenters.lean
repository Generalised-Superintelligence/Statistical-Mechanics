module

public import Lattice.BadBumpsState

/-!
# Converting disjoint grid triples into finite sign constraints
-/

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace Lattice.BadBumps

def gridPoint (M : ℕ) (θ : ℝ) (i : ℤ) (j : ℕ) : ℝ :=
  ((i:ℝ)+j+θ)/M

def positiveCenters (M : ℕ) (θ : ℝ) (S : Finset ℤ) : Finset ℝ :=
  S.image (fun i => gridPoint M θ i 0) ∪ S.image (fun i => gridPoint M θ i 2)

def negativeCenters (M : ℕ) (θ : ℝ) (S : Finset ℤ) : Finset ℝ :=
  S.image (fun i => gridPoint M θ i 1)

theorem point_separation {M : ℕ} (p : 0 < M) (θ : ℝ) (S : Finset ℤ)
    (sep : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → 3 ≤ |i-i'|)
    {i i' : ℤ} (hi : i ∈ S) (hi' : i' ∈ S) {j : ℕ} (hj : j ≤ 2) (ne : j ≠ 1) :
    gridPoint M θ i j ≠ gridPoint M θ i' 1 := by
  intro e
  have m : (M:ℝ) ≠ 0 := by exact_mod_cast p.ne'
  have k := congrArg (fun t : ℝ => t*(M:ℝ)) e
  simp only [gridPoint,div_mul_cancel₀ _ m,Nat.cast_one] at k
  have E : (i:ℝ)+(j:ℝ) = (i':ℝ)+1 := by linarith
  have J : i+(j:ℤ)=i'+1 := by exact_mod_cast E
  by_cases X : i=i'
  · subst i'
    omega
  have L := sep i hi i' hi' X
  have V : |i-i'| ≤ 1 := by
    rw [abs_le]
    constructor <;> omega
  omega

theorem centers_disjoint {M : ℕ} (p : 0 < M) (θ : ℝ) (S : Finset ℤ)
    (sep : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → 3 ≤ |i-i'|) :
    Disjoint (positiveCenters M θ S) (negativeCenters M θ S) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i',hi',e⟩ := Finset.mem_image.mp hy
  rcases Finset.mem_union.mp hx with h|h
  · obtain ⟨i,hi,j⟩ := Finset.mem_image.mp h
    exact point_separation p θ S sep hi hi' (j:=0) (by norm_num) (by norm_num) (j.trans e.symm)
  obtain ⟨i,hi,j⟩ := Finset.mem_image.mp h
  exact point_separation p θ S sep hi hi' (j:=2) (by norm_num) (by norm_num) (j.trans e.symm)

/-- All the triples at a newly chosen scale become sign constraints in
the next state. -/
theorem add_grid {n M : ℕ} (s : State n) (p : 0 < M) (θ : ℝ) (S : Finset ℤ)
    (pts : ∀ i ∈ S, ∀ j : ℕ, j ≤ 2 →
      gridPoint M θ i j ∈ Ioo 0 1 ∧ gridPoint M θ i j ∉ s.forbidden)
    (sep : ∀ i ∈ S, ∀ i' ∈ S, i≠i' → 3 ≤ |i-i'|) :
    ∃ t : State (n+1), s.positive ⊆ t.positive ∧ s.negative ⊆ t.negative ∧
      (∀ i ∈ S, ∀ j : ℕ, j ≤ 2 → gridPoint M θ i j ∈ Ioo 0 1 ∧
        (if j=1 then gridPoint M θ i j ∈ t.negative else gridPoint M θ i j ∈ t.positive)) := by
  let P := positiveCenters M θ S
  let Q := negativeCenters M θ S
  have hP (x : ℝ) (h : x ∈ P) : x∉s.forbidden := by
    rcases Finset.mem_union.mp h with a|a
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp a
      exact (pts i hi 0 (by norm_num)).2
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp a
    exact (pts i hi 2 (by norm_num)).2
  have hQ (x : ℝ) (h : x ∈ Q) : x∉s.forbidden := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact (pts i hi 1 (by norm_num)).2
  obtain ⟨t,a,b,c,d⟩ := add_centers s P Q hP hQ (centers_disjoint p θ S sep)
  refine ⟨t,a,b,?_⟩
  intro i hi j hj
  refine ⟨(pts i hi j hj).1,?_⟩
  by_cases e : j=1
  · subst j
    simp only [ite_true]
    exact d (Finset.mem_image_of_mem _ hi)
  rw [ite_eq_right e]
  have v : j=0 ∨ j=2 := by omega
  rcases v with rfl|rfl
  · exact c (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
  exact c (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))

end Lattice.BadBumps
