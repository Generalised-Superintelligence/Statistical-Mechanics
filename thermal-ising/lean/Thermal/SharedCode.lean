module

public import Thermal.BlockCode
public import Thermal.CutWeights

/-!
# Encoding the objects that cross a boundary

A description consists of an interior configuration in its own
zero-source Gibbs code, plus the list of decorated objects meeting
both sides. The second part is charged only when a crossing occurs,
apart from a deterministic sum of code weights.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullCut
namespace Thermal.SharedCode

variable {I Γ : Type*} [Fintype Γ] [DecidableEq I]
variable (G : Model I Γ) (Q D : Finset I) (b : Γ → ℝ)

def reads (i : I) (A : ↥(plans G Q)) := label G i A

def law (A : ↥(plans G Q)) := prob G Q 0 A

def data (A : ↥(plans G Q)) : ↥(plans G D) × Finset Γ :=
  (⟨inner G D A,(mem G).mpr (interior ((mem G).mp A.property))⟩,shared G D A)

def fee (g : Γ) :=
  if (¬G.body g ⊆ D) ∧ (G.body g ∩ D).Nonempty then exp (-b g) else 0

def allowance := ∑ g, fee G D b g

def mass (p : ↥(plans G D) × Finset Γ) :=
  prob G D 0 p.1 * (∏ g ∈ p.2, fee G D b g) / exp (allowance G D b)

omit [DecidableEq I] in
theorem norm : ∑ A, law G Q A = 1 :=
  (sum_attach (plans G Q) (prob G Q 0)).trans (unit ..)

omit [DecidableEq I] in
theorem pos (A : ↥(plans G Q)) : 0 < law G Q A := live ..

omit [Fintype Γ] in
theorem nn (g : Γ) : 0 ≤ fee G D b g := by
  unfold fee
  split <;> positivity

theorem nonneg (p : ↥(plans G D) × Finset Γ) : 0 ≤ mass G D b p :=
  div_nonneg (mul_nonneg (live ..).le (prod_nonneg fun i _ => nn G D b i)) (exp_pos _).le

theorem budget : ∑ p, mass G D b p ≤ 1 := by
  have u : (univ : Finset Γ).powerset = univ := by ext s; simp
  have w : (∑ S : Finset Γ, ∏ g ∈ S, fee G D b g) ≤ exp (allowance G D b) := by
    rw [← u,← prod_one_add,allowance]
    have t (g) : 0 < 1 + fee G D b g := add_pos_of_pos_of_nonneg one_pos (nn G D b g)
    rw [← log_le_iff_le_exp (prod_pos fun i _ => t i),log_prod (fun i _ => (t i).ne')]
    exact sum_le_sum fun g _ => by linarith only [log_le_sub_one_of_pos (t g)]
  rw [Fintype.sum_prod_type]
  simp only [mass,← sum_div,← mul_sum,← sum_mul]
  rw [show (∑ A : ↥(plans G D), prob G D 0 A) = 1 from norm G D,one_mul]
  exact (div_le_iff₀ (exp_pos _)).mpr (by rwa [one_mul])

omit [Fintype Γ] in
theorem product (A : Finset Γ) :
    ∏ g ∈ shared G D A, fee G D b g = exp (-total b (shared G D A)) := by
  rw [total,← sum_neg_distrib,exp_sum]
  exact prod_congr rfl fun g h => by
    have d := mem_filter.mp h
    simp [fee,outside d.1,d.2]

theorem live_data (A : ↥(plans G Q)) : 0 < mass G D b (data G Q D A) := by
  simp only [mass,data,product]
  exact div_pos (mul_pos (live ..) (exp_pos _)) (exp_pos _)

theorem cost (A : ↥(plans G Q)) :
    -log (mass G D b (data G Q D A)) =
      log (Z G D 0) - score G 0 (inner G D A) + total b (shared G D A) + allowance G D b := by
  simp only [mass,data,product]
  rw [log_div (mul_pos (live ..) (exp_pos _)).ne' (exp_pos _).ne',
    log_mul (live ..).ne' (exp_pos _).ne',prob,log_div (exp_pos _).ne' (positive ..).ne']
  simp only [log_exp]
  ring

variable [DecidableEq Γ]

def entropy := Observation.info (reads G Q) (law G Q) D

theorem upper :
    entropy G Q D ≤ HullGas.expect G Q 0 (fun A =>
      log (Z G D 0) - score G 0 (inner G D A) + total b (shared G D A) + allowance G D b) := by
  have e : ∀ A B, data G Q D A = data G Q D B → A ∈ Observation.cell (reads G Q) D B := by
    intro A B h
    apply Observation.mem.mpr
    exact fun i m => agree (congrArg (fun p => p.1.val) h) (congrArg Prod.snd h) m
  have u := BlockCode.encode (reads G Q) (pos G Q) (norm G Q) D (data G Q D) e
    (mass G D b) (nonneg G D b) (budget G D b) (live_data G Q D b)
  simp only [cost] at u
  refine u.trans_eq ?_
  exact sum_attach (plans G Q) (fun A => prob G Q 0 A *
    (log (Z G D 0) - score G 0 (inner G D A) + total b (shared G D A) + allowance G D b))

end Thermal.SharedCode
