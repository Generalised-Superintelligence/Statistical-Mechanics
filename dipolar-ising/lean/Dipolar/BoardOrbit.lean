module

public import Dipolar.CheckerMinimum

/-!
# The support consists of complete finite translation orbits

The labels use a phase and an orientation. For width one the two
checkerboard orientations coincide, so the statement is in terms of
configurations. No disjointness of the labels is required.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Function Set
open Dipolar.PlaneKernel Dipolar.AxialSum Dipolar.Stationary Dipolar.Board
open Dipolar.CheckerGeometry Dipolar.CheckerLaw Dipolar.CheckerMinimum

namespace Dipolar.BoardOrbit

variable {v : Bool} {x : Config} {k : ℕ} {p : 0 < k} {y : Phase k}

theorem unique (f : profile v x) {z : Config} (g : profile v z)
    (a : ∀ i : ℤ, x (along v i) = z (along v i)) : x = z := by
  ext b
  have e : spin b x = spin b z := by
    rw [← coords v b,f,g]
    simp only [spin,a]
  unfold spin at e
  cases h : x b <;> cases u : z b <;> first | rfl | norm_num [h,u] at e

theorem finite_line (f : profile v x)
    (r : x ∈ LineLaw.orbit (shift (along v 1)) bit p y) : x = sample p v 1 y := by
  apply unique f (patterned p v 1 y)
  intro i
  obtain ⟨m,n,h⟩ : ∃ m n : ℕ, i = (n:ℤ)-m := ⟨(-i).toNat,i.toNat,by omega⟩
  rw [h,← OrbitWidth.full_trace v x,← OrbitWidth.full_trace v (sample p v 1 y)]
  exact (r m n).trans (Board.orbit p v y m n).symm

theorem constant_line (f : profile v x) (r : LineLaw.frozen (shift (along v 1)) bit x) :
    ∃ y : Phase 1, x = sample (show 0 < 1 by decide) v 0 y := by
  let q : 0 < (1:ℕ) := by decide
  let y : Phase 1 := (UniformRun.first q,bit x)
  refine ⟨y,unique f (patterned q v 0 y) ?_⟩
  have e : bit (sample q v 0 y) = bit x := by
    rw [bit,show (0:Site) = along v 0 by cases v <;> rfl,longitudinal,zero_mul,zpow_zero]
    rfl
  have s := Board.constant q v y
  intro i
  rcases le_or_gt 0 i with u|u
  · rw [show i = (i.toNat:ℤ) - (↑(0:ℕ):ℤ) by omega,← OrbitWidth.full_trace v x,
      ← OrbitWidth.full_trace v (sample q v 0 y)]
    exact (r _).1.trans (e.symm.trans (s _).1.symm)
  · rw [show i = (↑(0:ℕ):ℤ) - ((-i).toNat:ℤ) by omega,← OrbitWidth.full_trace v x,
      ← OrbitWidth.full_trace v (sample q v 0 y)]
    exact (r _).2.trans (e.symm.trans (s _).2.symm)

theorem explicit (J : ℝ) (h : ℕ) (v : Bool) (x : Config) :
    pattern J h v x ↔
      (h = 0 ∧ ∃ y, x = sample (show 0 < 1 by decide) v 0 y) ∨
      (0 < h ∧ ∃ k : ℕ, ∃ p : 0 < k, LinePhase.tie true J h k ∧ ∃ y, x = sample p v 1 y) := by
  constructor
  · rintro ⟨f,⟨e,r⟩|⟨s,k,p,y,u,r⟩⟩
    · exact Or.inl ⟨e,constant_line f r⟩
    · exact Or.inr ⟨s,k,p,u,y,finite_line f r⟩
  · rintro (⟨e,y,rfl⟩|⟨hp,k,p,t,y,rfl⟩)
    · exact ⟨patterned _ _ _ _,Or.inl ⟨e,Board.constant _ _ _⟩⟩
    · exact ⟨patterned _ _ _ _,Or.inr ⟨hp,k,p,y,t,Board.orbit _ _ _⟩⟩

theorem translates (p : 0 < k) (v : Bool) (y z : Phase k) :
    ∃ a : Site, shift a (sample p v 1 y) = sample p v 1 z := by
  let b := (UniformRun.last p,false)
  have reach (w : Phase k) : ∃ i : ℤ, (rotate p ^ i) b = w := by
    have h : ((rotate p ^ (↑(w.1.val+1:ℕ):ℤ)) (UniformRun.last p,!w.2)) = w := by
      rw [zpow_natCast,Equiv.Perm.coe_pow]
      change (⇑(UniformRun.shift p))^[w.1.val+1] _ = _
      rw [UniformRun.from_last p _ _ w.1.isLt,Bool.not_not]
    by_cases e : w.2 = true
    · exact ⟨_,by simpa only [e,Bool.not_true] using h⟩
    · refine ⟨(↑(w.1.val+1:ℕ):ℤ) + k,?_⟩
      rw [zpow_add,zpow_natCast _ k,Equiv.Perm.mul_apply,full_turn]
      simpa [b,e] using h
  obtain ⟨i,r⟩ := reach y
  obtain ⟨j,s⟩ := reach z
  refine ⟨along v (j-i),?_⟩
  rw [Board.translate,offset_axis,one_mul,← r,← Equiv.Perm.mul_apply,← zpow_add,
    sub_add_cancel,s]

theorem equal_mass {μ : Measure Config} (inv : Invariant μ) (p : 0 < k) (v : Bool)
    (y z : Phase k) : μ {sample p v 1 y} = μ {sample p v 1 z} := by
  obtain ⟨a,h⟩ := translates p v y z
  rw [← h,uniform inv]

end Dipolar.BoardOrbit
