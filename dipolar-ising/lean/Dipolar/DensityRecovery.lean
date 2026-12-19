module

public import Dipolar.FirstContrast

/-!
# Recovering the level densities from the same transition curve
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
namespace Dipolar.DensityRecovery

variable {O : OrbitPair} {q r : O.Label} {c : O.Setup} {a b A B Y E d : ℝ}
  {m n : ℕ} {J : ℝ → ℝ} {f : O.Label → Laws} {S : Finset ℝ}
variable {q' r' : O.Label} {m' n' : ℕ} {T : Finset ℝ}

def Determines (Z D : ℝ → ℝ) (S : Finset ℝ) :=
  ∀ E ∈ S, Close (wave E Z) (wave E (summed (S.filter (· ≤ E)) D))

/-- The difference of two truncated sums, evaluated at the first
coefficient on which they disagree, isolates exactly that coefficient. -/
theorem unique {Z D H : ℝ → ℝ} (p : Determines Z D S) (q : Determines Z H S) :
    ∀ E ∈ S, D E = H E := by
  by_contra! e
  obtain ⟨x,k,v⟩ := e
  let U := S.filter (fun i => D i ≠ H i)
  obtain ⟨i,h,l⟩ := exists_min_image U id ⟨x,mem_filter.mpr ⟨k,v⟩⟩
  obtain ⟨a,n⟩ := mem_filter.mp h
  have t := (p i a).sub (q i a)
  let V := S.filter (· ≤ i)
  have j (β : ℝ) : wave i (summed V D) β - wave i (summed V H) β = D i-H i := by
    rw [wave,wave,← mul_sub,summed,summed,← sum_sub_distrib,sum_eq_single i]
    · rw [← sub_mul,mode,mul_left_comm,← exp_add,add_neg_cancel,exp_zero,mul_one]
    · intro y g z
      obtain ⟨y₁,y₂⟩ := mem_filter.mp g
      have e : D y = H y :=
        Classical.byContradiction fun d => (lt_of_le_of_ne y₂ z).not_ge (l y (mem_filter.mpr ⟨y₁,d⟩))
      rw [e,sub_self]
    exact fun d => (d (mem_filter.mpr ⟨a,le_rfl⟩)).elim
  have k₀ : Close (fun _ => 0) (fun _ => D i-H i) :=
    t.congr (Eventually.of_forall (fun _ => (sub_self _).symm)) (Eventually.of_forall j)
  exact n (sub_eq_zero.mp (tendsto_nhds_unique k₀.tends tendsto_const_nhds))

theorem determine (k : TwoOrbits.Curve O a b J f) (p : Nonempty O.Setup)
    (i : O.kind q = false) (j : O.kind r = true)
    (l : CostFloor q A) (h : CostFloor r A)
    (s₀ : tile m q.val = q.val) (s₁ : tile n r.val = r.val)
    (x : 0 < A) (u : B < 2*A) (s : covers q r B S)
    (w : S ⊆ T) (v : ∀ E ∈ T, A ≤ E ∧ E ≤ B) :
    Determines (z O J) (contrast q r m n) T := by
  intro E e
  obtain ⟨v₁,v₂⟩ := v E e
  have b' : covers q r E (S.filter (· ≤ E)) := by
    intro y
    rw [mem_filter,s]
    exact ⟨fun g => ⟨g.2,g.1.2⟩,fun g => ⟨⟨g.1.trans v₂,g.2⟩,g.1⟩⟩
  have t := (expansion k p i j l h s₀ s₁ x v₁ (v₂.trans_lt u) b').1
  refine t.congr (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun β => ?_)
  rw [wave,wave,summed,summed]
  refine congrArg (_ * ·) (sum_subset (filter_subset_filter _ w) ?_)
  intro y d o
  have m : ¬(occurs q y ∨ occurs r y) :=
    fun a => o ((b' y).mpr ⟨(mem_filter.mp d).2,a⟩)
  rw [FirstContrast.missing m,zero_mul]

theorem levels (s : covers q r B S) (l : CostFloor q A) (h : CostFloor r A) :
    ∀ E ∈ S, A ≤ E ∧ E ≤ B := by
  intro E v
  obtain ⟨i,t⟩ := (s E).mp v
  exact ⟨FirstContrast.lower l h t,i⟩

theorem same (k : TwoOrbits.Curve O a b J f) (p : Nonempty O.Setup)
    (i : O.kind q = false) (j : O.kind r = true)
    (i' : O.kind q' = false) (j' : O.kind r' = true)
    (l : CostFloor q A) (h : CostFloor r A) (l' : CostFloor q' A) (h' : CostFloor r' A)
    (s₀ : tile m q.val = q.val) (s₁ : tile n r.val = r.val)
    (t₀ : tile m' q'.val = q'.val) (t₁ : tile n' r'.val = r'.val)
    (x : 0 < A) (u : B < 2*A) :
    contrast q r m n B = contrast q' r' m' n' B := by
  rcases lt_or_ge B A with y|y
  · rw [FirstContrast.missing (mt (FirstContrast.lower l h) y.not_ge),
      FirstContrast.missing (mt (FirstContrast.lower l' h') y.not_ge)]
  obtain ⟨S,s⟩ := catalogue p l h x y u
  obtain ⟨T,t⟩ := catalogue p l' h' x y u
  have v : ∀ E ∈ insert B (S ∪ T), A ≤ E ∧ E ≤ B := by
    intro E e
    rcases mem_insert.mp e with rfl|m
    · exact ⟨y,le_rfl⟩
    exact (mem_union.mp m).elim (levels s l h _) (levels t l' h' _)
  exact unique (determine k p i j l h s₀ s₁ x u s
    (subset_union_left.trans (subset_insert ..)) v)
    (determine k p i' j' l' h' t₀ t₁ x u t
      (subset_union_right.trans (subset_insert ..)) v) B (mem_insert_self ..)

/-- The multiplicity per lattice site depends only on the orbit.
The proof holds the opposite phase fixed and compares the coefficients
of one and the same physical curve. -/
theorem within_orbit (v : O.Regular) (p : O.Peierls)
    (l : ∀ q : O.Label, CostFloor q A) (x : 0 < A) (u : E < 2*A)
    (i : O.kind q = O.kind r) (s : tile m q.val = q.val) (t : tile n r.val = r.val) :
    density q m E = density r n E := by
  obtain ⟨c⟩ := OrbitPair.setup v p
  obtain ⟨a,b,J,f,k⟩ := TwoOrbits.theorem_one v p
  cases w : O.kind r
  · let y := O.rep v.sep true
    have g : O.kind y = true := v.right true
    have h := same k ⟨c⟩ (i.trans w) g w g (l _) (l _) (l _) (l _)
      s (c.period _ y.property) t (c.period _ y.property) x u
    unfold contrast at h
    linarith only [h]
  let y := O.rep v.sep false
  have g : O.kind y = false := v.right false
  have h := same k ⟨c⟩ g (i.trans w) g w (l _) (l _) (l _) (l _)
    (c.period _ y.property) s (c.period _ y.property) t x u
  unfold contrast at h
  linarith only [h]

end Dipolar.DensityRecovery
