module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Uniform grids for bounded coordinate patches
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical NNReal Pointwise
namespace Continuum.PatchGrid

variable {m : ℕ} {R s : ℝ} {X : Set (Fin m → ℝ)}

theorem bin {x y : ℝ} (h : 0 < s) (u : |x| ≤ R) (v : |y| ≤ R)
    (b : ⌊(x+R)*s⌋₊ = ⌊(y+R)*s⌋₊) : dist x y ≤ 1/s := by
  have a : 0 ≤ (x+R)*s := mul_nonneg (by linarith [(abs_le.mp u).1]) h.le
  have c : 0 ≤ (y+R)*s := mul_nonneg (by linarith [(abs_le.mp v).1]) h.le
  have d := Nat.floor_le a
  have e := Nat.lt_floor_add_one ((x+R)*s)
  rw [b] at d e
  rw [Real.dist_eq,le_div_iff₀ h,← abs_of_pos h,← abs_mul,abs_le]
  constructor <;> linarith [Nat.floor_le c,Nat.lt_floor_add_one ((y+R)*s)]

theorem encode (h : 0 < s) (l : ∀ x ∈ X, ‖x‖ ≤ R) :
    ∃ code : X → (Fin m → Fin (⌊2*R*s⌋₊+1)),
      ∀ x y : X, code x = code y → dist x.val y.val ≤ 1/s := by
  have a (x : X) (i : Fin m) : |x.val i| ≤ R :=
    (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm x.val i).trans (l _ x.2))
  have e (x : X) (i : Fin m) : ⌊(x.val i+R)*s⌋₊ < ⌊2*R*s⌋₊ + 1 := by
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (a x i)).2]) h.le)
  let f (x : X) (i : Fin m) : Fin (⌊2*R*s⌋₊+1) := ⟨_,e x i⟩
  refine ⟨f,fun x y k => (dist_pi_le_iff (by positivity)).mpr fun i => ?_⟩
  exact bin h (a x i) (a y i) (congrArg Fin.val (congrFun k i))

theorem net {E : Type*} [PseudoMetricSpace E] [Inhabited E] {I : Type*} [Fintype I]
    {Y : Type*} (code : Y → I) (g : Y → E)
    (h : ∀ x y, code x = code y → dist (g x) (g y) ≤ 1) :
    ∃ v : Finset E, v.card ≤ Fintype.card I ∧ ∀ x, ∃ p ∈ v, dist (g x) p ≤ 1 := by
  let u (i : I) := if r : ∃ x, code x = i then g r.choose else default
  refine ⟨Finset.univ.image u,Finset.card_image_le.trans (Finset.card_univ.le),?_⟩
  intro x
  refine ⟨u (code x),Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
  have t : ∃ y, code y = code x := ⟨x,rfl⟩
  unfold u
  rw [dite_eq_left t]
  exact h x _ t.choose_spec.symm

end Continuum.PatchGrid
