module

public import Lattice.ColdTelescopeRank

/-!
# Telescoping a word of bounded operators

Only the two complete products are assumed to have summable diagonals.
The differences are finite sums of two-sided rank-one expansions, so
no trace assumption on a bare prefix or suffix is required.
-/

@[expose] public section
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
open ContinuousLinearMap InnerProductSpace
namespace Lattice.ColdTelescope

section Word
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {κ : Type*}

abbrev Operator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

def word (M : κ → Operator H) (A : Operator H) (l : List κ) : Operator H :=
  (l.map (fun k => M k * A)).prod

@[simp] theorem word_nil (M : κ → Operator H) (A : Operator H) : word M A [] = 1 := rfl

@[simp] theorem word_cons (M : κ → Operator H) (A : Operator H) (k : κ) (l : List κ) :
    word M A (k::l) = M k * A * word M A l := rfl

/-- Each pair is the prefix through the replaced site's multiplier, and
the suffix after it. Their cyclic product is the rank-one trace weight. -/
def contexts (M : κ → Operator H) (A B : Operator H) : List κ → List (Operator H × Operator H)
  | [] => []
  | k::l => (M k,word M B l)::(contexts M A B l).map (fun p => (M k*A*p.1,p.2))

def cyclicContexts (M : κ → Operator H) (A B : Operator H) (l : List κ) : List (Operator H) :=
  (contexts M A B l).map (fun p => p.2*p.1)

@[simp] theorem contexts_length (M : κ → Operator H) (A B : Operator H) (l : List κ) :
    (contexts M A B l).length = l.length := by
  induction l with
  | nil => rfl
  | cons k l ih => simp [contexts,ih]

@[simp] theorem cyclicContexts_length (M : κ → Operator H) (A B : Operator H) (l : List κ) :
    (cyclicContexts M A B l).length = l.length := by simp [cyclicContexts]

theorem contexts_get (M : κ → Operator H) (A B : Operator H) (l : List κ)
    (j : ℕ) (hj : j < l.length) :
    (contexts M A B l)[j]'(by rwa [contexts_length]) =
      (word M A (l.take j)*M l[j],word M B (l.drop (j+1))) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons k l ih =>
    cases j with
    | zero => simp [contexts]
    | succ j =>
      have hj' : j < l.length := by simpa using hj
      simp only [contexts,List.getElem_cons_succ,List.getElem_map,List.take_succ_cons,
        List.drop_succ_cons,word_cons]
      rw [ih j hj']
      simp only [mul_assoc]

theorem cyclicContexts_get (M : κ → Operator H) (A B : Operator H) (l : List κ)
    (j : ℕ) (hj : j < l.length) :
    (cyclicContexts M A B l)[j]'(by rwa [cyclicContexts_length]) =
      word M B (l.drop (j+1))*word M A (l.take j)*M l[j] := by
  simp only [cyclicContexts,List.getElem_map,contexts_get M A B l j hj,mul_assoc]

theorem word_difference (M : κ → Operator H) (A B : Operator H) (l : List κ) :
    word M A l-word M B l = ((contexts M A B l).map (fun p => p.1*(A-B)*p.2)).sum := by
  induction l with
  | nil => simp [contexts]
  | cons k l ih =>
    rw [word_cons,word_cons,contexts,List.map_cons,List.sum_cons,List.map_map]
    change _ = M k*(A-B)*word M B l +
      ((contexts M A B l).map (fun p => (M k*A*p.1)*(A-B)*p.2)).sum
    have e : ((contexts M A B l).map (fun p => (M k*A*p.1)*(A-B)*p.2)).sum =
        (M k*A)*((contexts M A B l).map (fun p => p.1*(A-B)*p.2)).sum := by
      simp only [← List.sum_map_mul_left,mul_assoc]
    rw [e,← ih]
    simp only [mul_sub,sub_mul,mul_assoc]
    abel

theorem mul_contract {A B : Operator H} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖A*B‖ ≤ 1 :=
  (norm_mul_le _ _).trans (by simpa only [one_mul] using mul_le_mul hA hB (norm_nonneg _) zero_le_one)

theorem word_contract (M : κ → Operator H) {A : Operator H} (hM : ∀ k, ‖M k‖ ≤ 1)
    (hA : ‖A‖ ≤ 1) (l : List κ) : ‖word M A l‖ ≤ 1 := by
  induction l with
  | nil => exact ContinuousLinearMap.norm_id_le
  | cons k l ih => exact mul_contract (mul_contract (hM k) hA) ih

theorem contexts_contract (M : κ → Operator H) {A B : Operator H} (hM : ∀ k, ‖M k‖ ≤ 1)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (l : List κ) :
    ∀ p ∈ contexts M A B l, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 := by
  induction l with
  | nil => simp [contexts]
  | cons k l ih =>
    intro p hp
    rw [contexts,List.mem_cons] at hp
    rcases hp with rfl|hp
    · exact ⟨hM k,word_contract M hM hB l⟩
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact ⟨mul_contract (mul_contract (hM k) hA) (ih _ hq).1,(ih _ hq).2⟩

end Word

variable {d : Type*} [Fintype d]
open LatticeFourier (Torus basis)

def tr (A : Operator (Torus d)) : ℂ := ∑' j, ⟪basis d j,A (basis d j)⟫_ℂ

def Finite (A : Operator (Torus d)) : Prop := Summable fun j => ⟪basis d j,A (basis d j)⟫_ℂ

theorem tr_of_hasSum {A : Operator (Torus d)} {s : ℂ}
    (h : HasSum (fun j => ⟪basis d j,A (basis d j)⟫_ℂ) s) : tr A = s := h.tsum_eq

theorem finite_of_hasSum {A : Operator (Torus d)} {s : ℂ}
    (h : HasSum (fun j => ⟪basis d j,A (basis d j)⟫_ℂ) s) : Finite A := h.summable

variable {I κ : Type*} {c : I → ℂ} {x y : I → Torus d}

theorem trace_contexts {D : Operator (Torus d)} (hc : Summable (fun i => ‖c i‖))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (h : HasSum (fun i => c i • rankOne ℂ (x i) (y i)) D)
    (C : List (Operator (Torus d) × Operator (Torus d))) :
    HasSum (fun j => ⟪basis d j,((C.map (fun p => p.1*D*p.2)).sum) (basis d j)⟫_ℂ)
      ((C.map (fun p => ∑' i, c i*⟪y i,(p.2*p.1) (x i)⟫_ℂ)).sum) := by
  induction C with
  | nil => simpa only [List.map_nil,List.sum_nil,zero_apply,inner_zero_right] using
      (hasSum_zero : HasSum (fun _ : d → ℤ => (0:ℂ)) 0)
  | cons p C ih =>
    simp only [List.map_cons,List.sum_cons,add_apply,inner_add_right]
    exact (rank_sandwich (basis d) hc hx hy h p.1 p.2).add ih

/-- The difference of the two complete traces is the sum of the cyclic
rank-one terms, one for each replacement in the word. -/
theorem word_trace_difference (M : κ → Operator (Torus d)) {A B : Operator (Torus d)}
    (l : List κ) (hc : Summable (fun i => ‖c i‖))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (h : HasSum (fun i => c i • rankOne ℂ (x i) (y i)) (A-B))
    (hA : Finite (word M A l)) (hB : Finite (word M B l)) :
    tr (word M A l)-tr (word M B l) =
      ((cyclicContexts M A B l).map (fun W => ∑' i, c i*⟪y i,W (x i)⟫_ℂ)).sum := by
  have e := trace_contexts hc hx hy h (contexts M A B l)
  rw [← word_difference] at e
  rw [tr,tr,← (show Summable _ from hA).tsum_sub (show Summable _ from hB)]
  simp only [sub_apply,inner_sub_right] at e
  rw [cyclicContexts,List.map_map]
  exact e.tsum_eq

theorem word_context_summable (M : κ → Operator (Torus d)) {A B : Operator (Torus d)}
    (l : List κ) (hc : Summable (fun i => ‖c i‖))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) :
    ∀ W ∈ cyclicContexts M A B l, Summable (fun i => c i*⟪y i,W (x i)⟫_ℂ) :=
  fun W _ => rank_context_summable hc hx hy W

theorem context_sum_bound (C : List (Operator (Torus d))) (hc : Summable (fun i => ‖c i‖))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) (hC : ∀ W ∈ C, ‖W‖ ≤ 1) :
    ‖(C.map (fun W => ∑' i, c i*⟪y i,W (x i)⟫_ℂ)).sum‖ ≤ C.length * ∑' i, ‖c i‖ := by
  induction C with
  | nil => simp
  | cons W C ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine (norm_add_le _ _).trans ((add_le_add (rank_context_tsum_bound hc hx hy W (hC _ List.mem_cons_self))
      (ih (fun T hT => hC T (List.mem_cons_of_mem _ hT)))).trans_eq ?_)
    ring

/-- The uniform trace-replacement estimate for contractive words. -/
theorem word_trace_bound (M : κ → Operator (Torus d)) {A B : Operator (Torus d)}
    (l : List κ) (hc : Summable (fun i => ‖c i‖))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (h : HasSum (fun i => c i • rankOne ℂ (x i) (y i)) (A-B))
    (hA : Finite (word M A l)) (hB : Finite (word M B l))
    (hM : ∀ k, ‖M k‖ ≤ 1) (a : ‖A‖ ≤ 1) (b' : ‖B‖ ≤ 1) :
    ‖tr (word M A l)-tr (word M B l)‖ ≤ l.length*∑' i, ‖c i‖ := by
  rw [word_trace_difference M l hc hx hy h hA hB,← cyclicContexts_length M A B l]
  apply context_sum_bound _ hc hx hy
  intro W hW
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hW
  have e := contexts_contract M hM a b' l p hp
  exact mul_contract e.2 e.1

theorem context_sum_bound_of (C : List (Operator (Torus d))) (hc : Summable (fun i => ‖c i‖))
    {ε : ℝ} (hC : ∀ W ∈ C, ∀ i, ‖⟪y i,W (x i)⟫_ℂ‖ ≤ ε) :
    ‖(C.map (fun W => ∑' i, c i*⟪y i,W (x i)⟫_ℂ)).sum‖ ≤ C.length * (ε*∑' i, ‖c i‖) := by
  induction C with
  | nil => simp
  | cons W C ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine (norm_add_le _ _).trans ((add_le_add (rank_context_tsum_bound_of hc W (hC _ List.mem_cons_self))
      (ih (fun T hT => hC T (List.mem_cons_of_mem _ hT)))).trans_eq ?_)
    ring

/-- A pointwise estimate on the scalar rank-one responses yields the same
uniform improvement in the trace-replacement bound. -/
theorem word_trace_bound_of (M : κ → Operator (Torus d)) {A B : Operator (Torus d)}
    (l : List κ) (hc : Summable (fun i => ‖c i‖))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (h : HasSum (fun i => c i • rankOne ℂ (x i) (y i)) (A-B))
    (hA : Finite (word M A l)) (hB : Finite (word M B l)) {ε : ℝ}
    (bound : ∀ W ∈ cyclicContexts M A B l, ∀ i, ‖⟪y i,W (x i)⟫_ℂ‖ ≤ ε) :
    ‖tr (word M A l)-tr (word M B l)‖ ≤ l.length*(ε*∑' i,‖c i‖) := by
  rw [word_trace_difference M l hc hx hy h hA hB,← cyclicContexts_length M A B l]
  exact context_sum_bound_of _ hc bound

end Lattice.ColdTelescope
