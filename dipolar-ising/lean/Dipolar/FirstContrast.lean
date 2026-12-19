module

public import Dipolar.OrbitCatalogue

/-!
# The first unequal multiplicity fixes the displacement, slope and latent heat
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
open Dipolar.CargoRealization Dipolar.LevelMultiplicity Dipolar.OrbitUniqueness
open Dipolar.CargoRadius (radius)
open Dipolar.TiledSquare (tile)
open Thermal Thermal.ExpClose Thermal.TwinSlopes
open scoped Classical
open Dipolar.OrbitCatalogue Dipolar.OrbitEnergy
namespace Dipolar.FirstContrast

variable {O : OrbitPair} {q r : O.Label} {c : O.Setup} {a b A B Y E d : ℝ}
  {m n : ℕ} {J : ℝ → ℝ} {f : O.Label → Laws} {S : Finset ℝ}

theorem missing (h : ¬(occurs q E ∨ occurs r E)) : contrast q r m n E = 0 := by
  rw [contrast,LevelMultiplicity.zero _ _ (not_or.mp h).1,
    LevelMultiplicity.zero _ _ (not_or.mp h).2,sub_zero]

def term (B d β : ℝ) := d * mode B β

theorem derivative (B d β : ℝ) : HasDerivAt (term B d) (term B (-B*d) β) β := by
  convert (((hasDerivAt_id' β).mul_const B).neg.exp.const_mul d) using 1
  · rfl
  simp only [term,mode,Pi.neg_apply]
  ring

theorem constant (B d : ℝ) : wave B (term B d) = fun _ => d := by
  funext β
  rw [wave,term,mode,mul_left_comm,← exp_add,add_neg_cancel,exp_zero,mul_one]

theorem single (s : covers q r B S) (l : ∀ E < B, contrast q r m n E = 0) :
    summed S (contrast q r m n) = term B (contrast q r m n B) := by
  funext β
  rw [summed,term,sum_eq_single B]
  · intro E h e
    rw [l E (lt_of_le_of_ne ((s E).mp h).1 e),zero_mul]
  intro e
  have k : ¬(occurs q B ∨ occurs r B) := fun w => e ((s B).mpr ⟨le_rfl,w⟩)
  rw [missing k,zero_mul]

theorem lower (l : CostFloor q A) (h : CostFloor r A) (w : occurs q E ∨ occurs r E) :
    A ≤ E := by
  rcases w with ⟨D,y,u,v,rfl⟩|⟨D,y,u,v,rfl⟩
  · exact l D y u v
  exact h D y u v

structure Law (c : O.Setup) (J : ℝ → ℝ) (f : O.Label → Laws) (B d : ℝ) : Prop where
  positive : 0 < B
  unequal : d ≠ 0
  placement : Close (wave B (z O J)) (fun _ => d)
  derivative : Close (wave B (deriv (z O J))) (fun _ => -B*d)
  latent : Close (wave B (heat c J f)) (fun β => -(B + β⁻¹)*d)
  signed : ∀ᶠ β in atTop, d*heat c J f β < 0 ∧ 0 < d*deriv J β⁻¹ ∧
    0 < PowerJump.jump O.R.s (J β⁻¹) β ∧
    ¬ DifferentiableAt ℝ (fun x => Periodic.pressure O.R.s x (J β⁻¹)) β

/-- All lower levels may cancel. Only the first unequal one enters
the leading heat, including its first temperature correction. -/
theorem leading (k : TwoOrbits.Curve O a b J f) (c : O.Setup)
    (i : O.kind q = false) (j : O.kind r = true)
    (l : CostFloor q A) (h : CostFloor r A)
    (s₀ : tile m q.val = q.val) (s₁ : tile n r.val = r.val)
    (x : 0 < A) (u : B < 2*A)
    (prior : ∀ E < B, contrast q r m n E = 0) (e : contrast q r m n B ≠ 0) :
    Law c J f B (contrast q r m n B) := by
  have v := lower l h (Classical.byContradiction (fun t => e (missing t)))
  obtain ⟨S,s⟩ := catalogue ⟨c⟩ l h x v u
  obtain ⟨y,t⟩ := expansion k ⟨c⟩ i j l h s₀ s₁ x v u s
  have g : deriv (term B (contrast q r m n B)) = term B (-B * contrast q r m n B) :=
    funext fun β => (derivative _ _ β).deriv
  rw [single s prior,constant] at y
  rw [single s prior,g,constant] at t
  have k₁ := OrbitEnergy.asymptotic k c y t
  exact ⟨x.trans_le v,e,y,t,k₁,OrbitEnergy.signed k c (x.trans_le v) e k₁⟩

end Dipolar.FirstContrast
