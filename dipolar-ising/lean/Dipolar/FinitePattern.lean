module

public import Dipolar.CargoRadius

/-!
# Unique anchored representatives of finite changes
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.Stationary
open Dipolar.GibbsStability Dipolar.LabelSlope Dipolar.SpinWindow
open Dipolar.CellInsertion Dipolar.OuterTile Dipolar.CellLabels Dipolar.ThermalInput
open Dipolar.ThermalDisplacement Dipolar.FiniteChange
open Dipolar.BoundaryBudget (mass)
open Thermal Dipolar.SpinCutoff
open scoped Classical
namespace Dipolar.FinitePattern

variable {x y : Config} {F H D : Finset Site} {a b i : Site}

/-- The anchor is the lexicographically first changed site. -/
def normalized (F : Finset Site) :=
  (0:Site) ∈ F ∧ ∀ i ∈ F, 0 < i.1 ∨ i.1 = 0 ∧ 0 ≤ i.2

def put (F : Finset Site) (a : Site) := F.image (· + a)

def modify (x : Config) (a : Site) (F : Finset Site) (i : Site) :=
  if i-a ∈ F then !(x i) else x i

theorem changed : modify x a F i ≠ x i ↔ i-a ∈ F := by
  by_cases h : i-a ∈ F <;> simp [modify,h]

theorem first (s : normalized F) (x : Config) (a : Site) : modify x a F a ≠ x a :=
  changed.mpr (by rw [sub_self]; exact s.1)

theorem live (s : normalized F) (x : Config) (a : Site) : modify x a F ≠ x :=
  fun e => first s _ _ (congrFun e a)

theorem here : i ∈ put F a ↔ i-a ∈ F := by
  rw [put,mem_image]
  exact ⟨fun ⟨j,v,u⟩ => by rw [← u,add_sub_cancel_right]; exact v,
    fun e => ⟨_,e,sub_add_cancel ..⟩⟩

theorem exterior (x : Config) (a : Site) (F : Finset Site) :
    Agrees (put F a) x (modify x a F) :=
  fun _ p => not_ne_iff.mp (mt changed.mp (mt here.mpr p))

theorem injective (s : normalized F) (t : normalized H) (e : modify x a F = modify x b H) :
    a = b ∧ F = H := by
  have l := first s x a
  have r := first t x b
  rw [e] at l
  rw [← e] at r
  have p := t.2 _ (changed.mp l)
  have q := s.2 _ (changed.mp r)
  simp only [Prod.fst_sub,Prod.snd_sub] at p q
  have h : a = b := Prod.ext (by omega) (by omega)
  subst b
  refine ⟨rfl,?_⟩
  ext i
  rw [← add_sub_cancel_right i a,← changed (x := x),← changed (x := x),e]

theorem represent (k : Agrees D x y) (n : y ≠ x) :
    ∃ a F, normalized F ∧ y = modify x a F := by
  let S := D.filter (fun i => y i ≠ x i)
  have v (i : Site) : i ∈ S ↔ y i ≠ x i :=
    ⟨fun b => (mem_filter.mp b).2,fun b => mem_filter.mpr
      ⟨Classical.byContradiction (fun d => b (k i d)),b⟩⟩
  obtain ⟨u,r⟩ := Function.ne_iff.mp n
  obtain ⟨z,m,t⟩ := exists_min_image S Prod.fst ⟨u,(v u).mpr r⟩
  obtain ⟨a,b,l⟩ := exists_min_image (S.filter fun i => i.1 = z.1) Prod.snd
    ⟨z,mem_filter.mpr ⟨m,rfl⟩⟩
  let F := S.image (· - a)
  have f (i : Site) : i-a ∈ F ↔ i ∈ S := by simp [F]
  refine ⟨a,F,⟨by simpa only [sub_self] using (f _).mpr (mem_filter.mp b).1,?_⟩,?_⟩
  · intro j w
    obtain ⟨i,e,rfl⟩ := mem_image.mp w
    have p := (mem_filter.mp b).2
    have q := t i e
    simp only [Prod.fst_sub,Prod.snd_sub]
    by_cases h : i.1 = z.1
    · exact Or.inr ⟨by omega,sub_nonneg.mpr (l _ (mem_filter.mpr ⟨e,h⟩))⟩
    exact Or.inl (by omega)
  funext i
  by_cases p : y i = x i
  · simp [modify,f,v,p]
  rw [modify,ite_eq_left ((f i).mpr ((v i).mpr p))]
  cases a : y i <;> cases b : x i <;> simp_all only [ne_eq,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,not_false_eq_true,not_true_eq_false]

theorem shrink (R : Exponent) (J : ℝ) (v : Agrees F x y) (i : F ⊆ D) :
    R.difference J D x y = R.difference J F x y := by
  unfold Exponent.difference
  congr 1
  apply tsum_congr
  intro a
  refine congrArg (fun t => R.coupling J a*t) (sum_subset i ?_).symm
  intro k _ b
  rw [term,agrees v _ b,sub_self,zero_mul]

theorem independent (R : Exponent) (J : ℝ) (v : Agrees F x y) (w : Agrees D x y) :
    R.difference J F x y = R.difference J D x y :=
  (shrink R J v (subset_union_left (s₂ := D))).symm.trans (shrink R J w subset_union_right)

def toll (R : Exponent) (J : ℝ) (x : Config) (a : Site) (F : Finset Site) :=
  R.difference J (put F a) x (modify x a F)

theorem balance (R : Exponent) (J : ℝ) (v : Agrees D x y) (h : y = modify x a F) :
    R.difference J D x y = toll R J x a F := by
  subst y
  exact independent R J v (exterior x a F)

theorem translate (R : Exponent) (J : ℝ) (x : Config) (a : Site) (F : Finset Site) :
    toll R J x a F = R.difference J F (Stationary.shift a x)
      (modify (Stationary.shift a x) 0 F) := by
  have t : Stationary.shift a (modify x a F) = modify (Stationary.shift a x) 0 F := by
    funext i
    simp only [shift_apply,modify,add_sub_cancel_right,sub_zero]
  rw [toll,Exponent.difference,Exponent.difference,← t]
  congr 1
  apply tsum_congr
  intro i
  congr 1
  rw [loss,put,sum_image (add_left_injective a).injOn]
  refine sum_congr rfl fun j _ => ?_
  simp only [term,spin_shift,add_assoc]

theorem periodic (R : Exponent) (J : ℝ) {n : ℕ} (p : TiledSquare.tile n x = x)
    (a : Site) (F : Finset Site) :
    toll R J x (TiledSquare.wrap n a) F = toll R J x a F := by
  have u := TiledSquare.periodic n x a
  rw [p] at u
  rw [translate,translate R J x a,u]

end Dipolar.FinitePattern
