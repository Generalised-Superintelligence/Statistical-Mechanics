module

public import Thermal.FreezeHull

/-!
# Exact identities at a site

There is one possible covering hull in any legal configuration.
Conditioning on absence gives the smaller region obtained by erasing
one site. Conditioning on presence leaves the frozen gas. Both
identities allow arbitrary symmetric real pair scores.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.FreezeHull
open scoped Classical
namespace Thermal.Occupancy

variable {I Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq I]
variable (G : Model I Γ) (D : Finset I) (h : Γ → ℝ) (i : I)

def choices (G : Model I Γ) (D : Finset I) (i : I) :=
  univ.filter fun g => G.body g ⊆ D ∧ i ∈ G.body g

omit [DecidableEq Γ] in
theorem allowed (g : Γ) : g ∈ choices G D i ↔ G.body g ⊆ D ∧ i ∈ G.body g := by
  simp [choices]

omit [DecidableEq Γ] in
theorem empty : (plans G D).filter (G.legal (D.erase i)) = plans G (D.erase i) := by
  classical
  ext A
  exact ⟨fun a => (mem G).mpr (mem_filter.mp a).2,fun v =>
    mem_filter.mpr ⟨(mem G).mpr (Model.grow ((mem G).mp v) (erase_subset ..)),(mem G).mp v⟩⟩

theorem partition (f : Finset Γ → ℝ) :
    ∑ A ∈ plans G D, f A =
      (∑ A ∈ plans G (D.erase i), f A) + ∑ g ∈ choices G D i, ∑ A ∈ present G D g, f A := by
  classical
  rw [← empty G D i,sum_filter]
  simp only [present,sum_filter]
  rw [sum_comm (s := choices G D i),← sum_add_distrib]
  refine sum_congr rfl fun A ha => ?_
  have v := (mem G).mp ha
  have e : ((choices G D i).filter fun g => g ∈ A) = G.covering A i := by
    ext g
    simp only [mem_filter,allowed,Model.covering]
    exact ⟨fun b => ⟨b.2,b.1.2⟩,fun b => ⟨⟨v.1 _ b.1,b.2⟩,b.1⟩⟩
  rw [← sum_filter,e]
  by_cases z : G.legal (D.erase i) A
  · rw [(Model.none v).mpr z]
    simp [z]
  · have t := mt (Model.vacant v).mpr z
    push Not at t
    obtain ⟨g,b,m⟩ := t
    rw [Model.occupied v b m]
    simp [z]

omit [DecidableEq Γ] [DecidableEq I] in
theorem centered (z : Γ → ℝ) (c : ℝ) :
    ∑ A ∈ plans G D, prob G D h A * (total z A - c) = avg G D h z - c := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,unit,one_mul,avg,HullGas.expect]

theorem ratio :
    Z G (D.erase i) h / Z G D h + (∑ g ∈ choices G D i, chance G D h g) = 1 := by
  have e := partition G D i (prob G D h)
  rw [unit] at e
  exact (congrArg (fun x => x + ∑ g ∈ choices G D i, chance G D h g)
    (show Z G (D.erase i) h / Z G D h = ∑ A ∈ plans G (D.erase i), prob G D h A by
      simp only [prob,← sum_div,Z])).trans e.symm

omit [DecidableEq Γ] in
theorem rescale (z : Γ → ℝ) :
    ∑ A ∈ plans G (D.erase i), prob G D h A * (total z A - avg G (D.erase i) h z) = 0 := by
  let s := Z G (D.erase i) h / Z G D h
  have d : ∀ A, prob G D h A = s * prob G (D.erase i) h A := by
    intro A
    have v := (positive G (D.erase i) h).ne'
    unfold s prob
    field_simp
  simp only [d,mul_assoc,← mul_sum,centered,sub_self,mul_zero]

theorem deletion (z : Γ → ℝ) :
    avg G D h z - avg G (D.erase i) h z =
      ∑ g ∈ choices G D i, chance G D h g *
        (pinned G D h z g - avg G (D.erase i) h z) := by
  rw [← centered,partition G D i,rescale,zero_add]
  exact sum_congr rfl fun g _ => observation ..

theorem weighted (f z : Γ → ℝ) (c : ℝ) :
    ∑ A ∈ plans G D, prob G D h A * (total f A * (total z A - c)) =
      ∑ g, f g * (chance G D h g * (pinned G D h z g - c)) := by
  have e (g : Γ) := observation h z c G D g
  simp only [← e,present,sum_filter,mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun A _ => ?_
  simp only [mul_ite,mul_zero,← sum_filter]
  rw [show univ.filter (fun g => g ∈ A) = A by ext; simp]
  simp only [total,sum_mul,mul_sum]
  exact sum_congr rfl fun g _ => by ring

omit [DecidableEq I] in
theorem off {g : Γ} (w : ¬G.body g ⊆ D) : chance G D h g = 0 := by
  have v : present G D g = ∅ := eq_empty_iff_forall_notMem.mpr
    fun A e => w (((mem G).mp (mem_filter.mp e).1).1 g (mem_filter.mp e).2)
  change (∑ A ∈ present G D g, prob G D h A) = 0
  rw [v,sum_empty]

end Thermal.Occupancy
