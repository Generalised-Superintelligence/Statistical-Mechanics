module

public import Dipolar.LineOptimum

/-!
# The uniform width-h orbit

The phase consists of a position within the run and a sign. The shift
advances the position and reverses the sign exactly at wraparound.
Counting measure on the 2h phases is invariant after normalization.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Set
open scoped ENNReal
open Dipolar.SpinEnergy Dipolar.WallShift Dipolar.LineSeries Dipolar.LineOptimum
open Dipolar.PhysicalLine Dipolar.Moments Dipolar.LineRigidity
namespace Dipolar.UniformRun

abbrev Phase (h : ℕ) := Fin h × Bool

variable {h : ℕ} (p : 0 < h)

def first : Fin h := ⟨0,p⟩
def last : Fin h := ⟨h-1,Nat.sub_lt p (by norm_num)⟩

def next (y : Phase h) : Phase h :=
  if ok : y.1.val + 1 < h then (⟨y.1.val + 1,ok⟩,y.2) else (first p,!y.2)

def prev (y : Phase h) : Phase h :=
  if y.1.val = 0 then (last p,!y.2) else (⟨y.1.val - 1,by omega⟩,y.2)

theorem backwards : LeftInverse (prev p) (next p) := by
  rintro ⟨k,b⟩
  by_cases a : k.val + 1 < h
  · simp [next,prev,a]
  · have e : k = last p := Fin.ext (show k.val = h-1 by omega)
    simp [next,a,prev,first,e.symm]

theorem forwards : RightInverse (prev p) (next p) := by
  rintro ⟨k,b⟩
  by_cases a : k.val = 0
  · have e : k = first p := Fin.ext a
    have f : ¬(last p).val+1 < h := by unfold last; simp; omega
    simp [prev,a,next,f,e.symm]
  · simp [prev,a,next,Nat.sub_add_cancel (show 1 ≤ k.val by omega)]

def shift : Phase h ≃ᵐ Phase h where
  toFun := next p
  invFun := prev p
  left_inv := backwards p
  right_inv := forwards p
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

def law (h : ℕ) : Measure (Phase h) :=
  (Fintype.card (Phase h) : ℝ≥0∞)⁻¹ • Measure.count

include p in
theorem probability : IsProbabilityMeasure (law h) := by
  constructor
  have nz : Fintype.card (Phase h) ≠ 0 := by simp [Phase,p.ne']
  rw [law,smul_apply,Measure.count_univ,ENat.card_eq_coe_fintype_card]
  simp only [smul_eq_mul,ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast nz) (ENNReal.natCast_ne_top _)

theorem invariant : MeasurePreserving (shift p) (law h) (law h) := by
  apply MeasurePreserving.smul_measure
  refine ⟨(shift p).measurable,Measure.ext_of_singleton fun y => ?_⟩
  have e : (shift p) ⁻¹' {y} = {(shift p).symm y} := by
    ext x
    simp only [mem_preimage,mem_singleton_iff]
    exact (shift p).eq_symm_apply.symm
  rw [Measure.map_apply (shift p).measurable (measurableSet_singleton _),e,
    Measure.count_singleton,Measure.count_singleton]

theorem wall_iff (y : Phase h) : y ∈ wall (shift p) Prod.snd ↔ y.1 = last p := by
  change y.2 ≠ (next p y).2 ↔ _
  by_cases a : y.1.val + 1 < h
  · have ne : y.1 ≠ last p := fun e => by
      have : y.1.val = h-1 := congrArg Fin.val e
      omega
    simp [next,a,ne]
  · have e : y.1 = last p := Fin.ext (show y.1.val = h-1 by omega)
    rw [next,dite_eq_right a]
    simp [e]

theorem from_first (b : Bool) (k : ℕ) (hk : k < h) :
    (⇑(shift p))^[k] (first p,b) = (⟨k,hk⟩,b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',ih (by omega)]
    change next p (⟨k,_⟩,b) = _
    exact dite_eq_left hk

theorem from_last (b : Bool) (k : ℕ) (hk : k < h) :
    (⇑(shift p))^[k+1] (last p,b) = (⟨k,hk⟩,!b) := by
  have wrap : shift p (last p,b) = (first p,!b) := by
    change next p _ = _
    have ne : ¬(last p).val+1 < h := by change ¬h-1+1 < h; omega
    exact dite_eq_right ne
  rw [iterate_succ_apply,wrap,from_first p _ k hk]

theorem walls (b : Bool) :
    (last p,b) ∈ returnPiece (shift p) (wall (shift p) Prod.snd) (h-1) := by
  refine ⟨(wall_iff p _).mpr rfl,?_,?_⟩
  · rw [from_last p b _ (by omega),wall_iff]
    rfl
  · intro k hk
    rw [from_last p b k (by omega),wall_iff]
    exact fun e => hk.ne (congrArg Fin.val e)

theorem length_wall {y : Phase h} (hy : y ∈ wall (shift p) Prod.snd) :
    returnTime (shift p) (wall (shift p) Prod.snd) y = h := by
  rcases y with ⟨k,b⟩
  have e : k = last p := (wall_iff p _).mp hy
  subst k
  rw [returnTime_on_piece (walls p b)]
  omega

theorem cover : covered (shift p) Prod.snd = univ := by
  ext y
  rcases y with ⟨k,b⟩
  refine iff_of_true ?_ (mem_univ _)
  refine mem_iUnion.mpr ⟨k.val+1,?_⟩
  have h₀ : LeftInverse (⇑(shift p).symm) (⇑(shift p)) := (shift p).symm_apply_apply
  have e := h₀.iterate (k.val+1) (last p,!b)
  rw [from_last p _ _ k.isLt,Bool.not_not] at e
  exact (wall_iff p _).mpr (congrArg Prod.fst e)

theorem rigid : Rigid (shift p) Prod.snd (law h) := by
  let W := wall (shift p) Prod.snd
  have hw : MeasurableSet W := wall_meas (shift p) measurable_snd
  filter_upwards [ae_restrict_mem hw] with y hy
  have mem (n : ℕ) : (nextWall (shift p) W)^[n] y ∈ W := by
    induction n with
    | zero => exact hy
    | succ n ih =>
      rw [iterate_succ_apply']
      generalize (nextWall (shift p) W)^[n] y = t at ih ⊢
      rcases t with ⟨k,b⟩
      have e : k = last p := (wall_iff p _).mp ih
      subst k
      rw [nextWall_on_piece (walls p b)]
      exact (walls p b).2.1
  exact fun n => (length_wall p (mem n)).trans (length_wall p hy).symm

theorem density : (law h).real (wall (shift p) Prod.snd) = 1 / h := by
  let _ := probability p
  have m := wall_meas (shift p) measurable_snd
  have k := (kac (invariant p) m).2
  have e : (∫ y in wall (shift p) Prod.snd,
      (returnTime (shift p) (wall (shift p) Prod.snd) y:ℝ) ∂law h) =
      ∫ _y in wall (shift p) Prod.snd, (h:ℝ) ∂law h := by
    apply setIntegral_congr_fun m
    exact fun y hy => congrArg Nat.cast (length_wall p hy)
  change _ = (law h).real (covered (shift p) Prod.snd) at k
  rw [e,setIntegral_const,smul_eq_mul,cover,probReal_univ] at k
  exact (eq_div_iff (by positivity : (h:ℝ) ≠ 0)).mpr k

theorem energy_width (alt : Bool) (J : ℝ) :
    energy alt J (shift p) Prod.snd (law h) = 2 * widthEnergy (D alt) J h := by
  let _ := probability p
  let W := wall (shift p) Prod.snd
  have m : MeasurableSet W := wall_meas (shift p) measurable_snd
  have e : (∫ y in W, D alt (returnTime (shift p) W y) ∂law h) =
      ∫ _y in W, D alt h ∂law h := by
    apply setIntegral_congr_fun m
    exact fun y hy => congrArg (D alt) (length_wall p hy)
  have eq := (sharp alt (invariant p) measurable_snd).2.mpr (rigid p)
  rw [energy_eq alt J _ measurable_snd,← eq]
  unfold W at e
  rw [e,setIntegral_const,smul_eq_mul,density p,widthEnergy]
  ring

end Dipolar.UniformRun
