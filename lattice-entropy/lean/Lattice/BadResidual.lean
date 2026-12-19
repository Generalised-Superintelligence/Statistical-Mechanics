module

public import Lattice.BadResidualDensity

/-! One translation selects arbitrarily large scales in both periodic
families, allowing an independent precision index in the first family. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
open Lattice.Crystal
namespace Lattice.BadResidual

variable {d : Type*} [Fintype d]

/-- The set of translations realizing both families at unbounded scales. -/
def simultaneousSet (P : ℕ → ℕ → (d → ℝ) → Prop) (Q : ℕ → (d → ℝ) → Prop) :
    Set (d → ℝ) :=
  {c | (∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      ∀ j, P j (N j) ((N j:ℝ) • c)) ∧
      (∃ M : ℕ → ℕ, Tendsto M atTop atTop ∧
      ∀ j, Q (M j) ((M j:ℝ) • c))}

/-- In fact the simultaneous translations are dense. Each family of
local events contributes a countable family of dense open subsets. -/
theorem simultaneous_dense (P : ℕ → ℕ → (d → ℝ) → Prop) (Q : ℕ → (d → ℝ) → Prop)
    (perP : ∀ j n, Periodic (P j n)) (perQ : ∀ n, Periodic (Q n))
    (availP : ∀ j, Available (P j)) (availQ : Available Q) :
    Dense (simultaneousSet P Q) := by
  let U : Bool × ℕ → Set (d → ℝ) :=
    fun i => if i.1 then hit (P i.2) i.2 else hit Q i.2
  have ho : ∀ i, IsOpen (U i) := by
    intro i
    dsimp [U]
    split <;> exact hit_open _ _
  have hd : ∀ i, Dense (U i) := by
    intro i
    dsimp [U]
    split
    · exact hit_dense _ (perP i.2) (availP i.2) _
    · exact hit_dense _ perQ availQ _
  apply (dense_iInter_of_isOpen ho hd).mono
  intro c hc
  have hP (j : ℕ) : ∃ n, j < n ∧ P j n ((n:ℝ) • c) := by
    apply hit_exists
    have h := mem_iInter.mp hc (true,j)
    simpa only [U,ite_true] using h
  have hQ (j : ℕ) : ∃ n, j < n ∧ Q n ((n:ℝ) • c) := by
    apply hit_exists
    have h := mem_iInter.mp hc (false,j)
    simpa only [U,Bool.false_eq_true,ite_false] using h
  choose N hN hNP using hP
  choose M hM hMQ using hQ
  exact ⟨⟨N,tendsto_atTop_mono (fun j => (hN j).le) tendsto_id,hNP⟩,
    ⟨M,tendsto_atTop_mono (fun j => (hM j).le) tendsto_id,hMQ⟩⟩

theorem simultaneous_precision (P : ℕ → ℕ → (d → ℝ) → Prop) (Q : ℕ → (d → ℝ) → Prop)
    (perP : ∀ j n, Periodic (P j n)) (perQ : ∀ n, Periodic (Q n))
    (availP : ∀ j, Available (P j)) (availQ : Available Q) :
    ∃ c : d → ℝ,
      (∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
        ∀ j, P j (N j) ((N j:ℝ) • c)) ∧
      (∃ M : ℕ → ℕ, Tendsto M atTop atTop ∧
        ∀ j, Q (M j) ((M j:ℝ) • c)) :=
  (simultaneous_dense P Q perP perQ availP availQ).nonempty

/-- A single translation realizes both periodic local predicates on
unbounded integer sequences of spatial dilations. -/
theorem simultaneous (P Q : ℕ → (d → ℝ) → Prop)
    (perP : ∀ n, Periodic (P n)) (perQ : ∀ n, Periodic (Q n))
    (availP : Available P) (availQ : Available Q) :
    ∃ c : d → ℝ,
      (∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
        ∀ j, P (N j) ((N j:ℝ) • c)) ∧
      (∃ M : ℕ → ℕ, Tendsto M atTop atTop ∧
        ∀ j, Q (M j) ((M j:ℝ) • c)) :=
  simultaneous_precision (fun _ => P) Q (fun _ => perP) perQ (fun _ => availP) availQ

#print axioms simultaneous_precision
#print axioms simultaneous

end Lattice.BadResidual
