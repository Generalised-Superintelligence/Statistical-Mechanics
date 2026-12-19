module

public import Lattice.RowWords
public import Lattice.BadBumpsState

/-!
# Encoding many spacings on each grid by the signs of one smooth function
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Classical ContDiff
open Lattice.BadGrid (badSites)
open Lattice.BadBumps (State add_centers measure_small initial smooth_signs)
open Lattice.RowWords (clear clear_spec)
namespace Lattice.RowSigns

def point (M : ℕ) (θ : ℝ) (i : ℕ) : ℝ := ((i:ℝ)+θ)/M

def Pattern (P Q : Set ℝ) (n : ℕ) : Prop :=
  ∃ M : ℕ, n < M ∧ ∃ θ : ℝ, ∃ g : ℕ → Bool, ∃ A : Finset ℕ,
    (∀ i ∈ A, point M θ i ∈ Ioo 0 1 ∧
      (if g i then point M θ i ∈ P else point M θ i ∈ Q)) ∧
    ∀ k : ℕ, 0 < k → k ≤ n → ∃ S : Finset ℕ, M ≤ 5*S.card ∧
      ∀ i ∈ S, i ∈ A ∧ i+k ∈ A ∧ i+2*k ∈ A ∧ g i = g (i+2*k) ∧ g i ≠ g (i+k)

theorem enlarge {P Q R S : Set ℝ} {n l : ℕ} (a : P ⊆ R) (b : Q ⊆ S)
    (e : l ≤ n) (h : Pattern P Q n) : Pattern R S l := by
  obtain ⟨M,p,θ,g,A,f,r⟩ := h
  refine ⟨M,e.trans_lt p,θ,g,A,?_,fun k pk u => r k pk (u.trans e)⟩
  intro i hi
  obtain ⟨x,y⟩ := f i hi
  refine ⟨x,?_⟩
  split at y <;> rename_i h
  · simpa only [ite_eq_left h] using a y
  simpa only [ite_eq_right h] using b y

structure Step {n : ℕ} (s : State n) where
  next : State (n+1)
  pos : s.positive ⊆ next.positive
  neg : s.negative ⊆ next.negative
  paint : Pattern next.positive next.negative (n+1)

theorem extend {n : ℕ} (s : State n) : Nonempty (Step s) := by
  obtain ⟨M,hm,θ,t,g,G⟩ := RowWords.robust s.compact.measurableSet (measure_small s)
    (Nat.succ_pos n)
  have p : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let B := badSites s.forbidden M θ
  let A := Finset.range M \ B
  let y := point M θ
  have inject : Function.Injective y := by
    intro i j h
    have u := (div_left_inj₀ p.ne').mp h
    exact_mod_cast add_right_cancel u
  have free (i : ℕ) (hi : i ∈ A) : y i ∈ Ioo 0 1 ∧ y i ∉ s.forbidden := by
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hi
    have q : (i:ℝ)+1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp a)
    refine ⟨⟨div_pos (by positivity [t.1]) p,(div_lt_iff₀ p).mpr ?_⟩,
      fun v => b (Finset.mem_filter.mpr ⟨a,v⟩)⟩
    linarith [t.2]
  let T (c : Bool) := (A.filter (fun i => g i = c)).image y
  have unused (c : Bool) (x : ℝ) (hx : x ∈ T c) : x ∉ s.forbidden := by
    obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp hx
    exact (free i (Finset.mem_filter.mp a).1).2
  have disj : Disjoint (T true) (T false) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,b,e⟩ := Finset.mem_image.mp hy
    have eq := inject e
    subst j
    exact Bool.noConfusion ((Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp b).2)
  obtain ⟨u,l,r,q,z⟩ := add_centers s (T true) (T false) (unused true) (unused false) disj
  refine ⟨⟨u,l,r,M,hm,θ,g,A,?_,?_⟩⟩
  · intro i hi
    refine ⟨(free i hi).1,?_⟩
    cases e : g i
    · exact z (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,e⟩))
    exact q (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,e⟩))
  intro k pk lk
  refine ⟨clear g M B k,G k pk lk,?_⟩
  intro i hi
  have okay (a : ℕ) (e : a < M ∧ a ∉ B) : a ∈ A :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr e.1,e.2⟩
  obtain ⟨a,b,c,d⟩ := clear_spec hi
  exact ⟨okay _ a,okay _ b,okay _ c,d⟩

def step {n : ℕ} (s : State n) : Step s := Classical.choice (extend s)

def run : (n : ℕ) → State n
  | 0 => initial
  | n+1 => (step (run n)).next

theorem smooth :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, |f x| ≤ 1/4) ∧
      ∀ n : ℕ, Pattern {x | 0 < f x} {x | f x < 0} n := by
  let P := ⋃ n, (run n).positive
  let Q := ⋃ n, (run n).negative
  have p : IsOpen P := isOpen_iUnion fun n => (run n).pos_open
  have q : IsOpen Q := isOpen_iUnion fun n => (run n).neg_open
  have u : Monotone (fun n => (run n).positive) :=
    monotone_nat_of_le_succ fun n => (step (run n)).pos
  have v : Monotone (fun n => (run n).negative) :=
    monotone_nat_of_le_succ fun n => (step (run n)).neg
  have disj : Disjoint P Q := by
    apply Set.disjoint_left.mpr
    intro x a b
    obtain ⟨i,hi⟩ := mem_iUnion.mp a
    obtain ⟨j,hj⟩ := mem_iUnion.mp b
    exact Set.disjoint_left.mp (run (max i j)).disj
      (u (le_max_left _ _) hi) (v (le_max_right _ _) hj)
  obtain ⟨f,hf,bf,a,b⟩ := smooth_signs p q disj
  refine ⟨f,hf,bf,fun n => enlarge ?_ ?_ (Nat.le_succ n) (step (run n)).paint⟩
  · exact fun x h => a x (mem_iUnion.mpr ⟨n+1,by simpa only [run] using h⟩)
  exact fun x h => b x (mem_iUnion.mpr ⟨n+1,by simpa only [run] using h⟩)

#print axioms smooth

end Lattice.RowSigns
