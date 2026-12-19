module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite differences in the side lengths of a box
-/

@[expose] public section
noncomputable section
open Filter Topology Set Function
open scoped Classical Pointwise
namespace Continuum.WidthOperator

variable {ι : Type*} {F G : (ι → ℝ) → ℝ} {x : ι → ℝ} {M r : ℝ}


def Valid (x : ι → ℝ) := ∀ i, x i ∈ Icc (0:ℝ) 4

def slope (i : ι) (r : ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) :=
  (F (update x i (2*r))-F (update x i r))/r

def delta : List ι → ℝ → ((ι → ℝ) → ℝ) → (ι → ℝ) → ℝ
  | [],_,F => F
  | i::l,r,F => delta l r (slope i r F)

theorem zero : Valid (0 : ι → ℝ) := fun _ => ⟨le_rfl,by norm_num⟩

theorem change (v : Valid x) (i : ι) {t : ℝ} (h : t ∈ Icc (0:ℝ) 4) :
    Valid (update x i t) := by
  intro j
  by_cases e : j = i
  · simpa [e] using h
  simpa [e] using v j

theorem sub (l : List ι) (r : ℝ) (F G : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    delta l r (F-G) x = delta l r F x - delta l r G x := by
  induction l generalizing F G with
  | nil => rfl
  | cons i l ih =>
    have a : slope i r (F-G) = slope i r F - slope i r G := by
      ext
      simp only [slope,Pi.sub_apply]
      ring
    rw [delta,delta,delta,a,ih]

theorem factor (l : List ι) (r a : ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    delta l r (fun w => a * F w) x = a * delta l r F x := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih =>
    have q : slope i r (fun w => a * F w) = fun w => a * slope i r F w := by
      ext
      simp only [slope]
      ring
    rw [delta,delta,q,ih]

theorem dilate (l : List ι) (r : ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) (p : r ≠ 0) :
    delta l 1 (fun w => F (r • w)) x = r^l.length * delta l r F (r • x) := by
  induction l generalizing F with
  | nil => simp [delta]
  | cons i l ih =>
    have u (w : ι → ℝ) (c : ℝ) : r • update w i c = update (r • w) i (r*c) := by
      ext j
      by_cases e : j = i <;> simp [e]
    have q : slope i 1 (fun w => F (r • w)) = fun w => r * slope i r F (r • w) := by
      ext w
      simp only [slope,u,mul_one,mul_comm r 2,div_one]
      field_simp
    rw [delta,delta,q,factor,ih (slope i r F),List.length_cons,pow_succ]
    ring

theorem limit {T : Type*} {f : Filter T} {B : T → (ι → ℝ) → ℝ}
    (l : List ι) (v : Valid x) (h : ∀ w, Valid w → Tendsto (fun t => B t w) f (𝓝 (F w))) :
    Tendsto (fun t => delta l 1 (B t) x) f (𝓝 (delta l 1 F x)) := by
  induction l generalizing B F with
  | nil => exact h x v
  | cons i l ih =>
    refine ih (B := fun t => slope i 1 (B t)) (F := slope i 1 F) ?_
    intro w k
    exact ((h _ (change k i (t := 2*1) (by constructor <;> norm_num))).sub
      (h _ (change k i (t := 1) (by constructor <;> norm_num)))).div_const 1

theorem monomial (l : List ι) (h : l.Nodup) (x : ι → ℝ) :
    delta l 1 (fun w => ∏ j ∈ l.toFinset, w j) x = 1 := by
  induction l with
  | nil => simp [delta]
  | cons i l ih =>
    obtain ⟨k,u⟩ := List.nodup_cons.mp h
    have j : i ∉ l.toFinset := by simpa
    have e (w : ι → ℝ) (a : ℝ) :
        ∏ z ∈ (i::l).toFinset, update w i a z = a * ∏ z ∈ l.toFinset, w z := by
      rw [List.toFinset_cons,Finset.prod_insert j,update_self]
      congr 1
      exact Finset.prod_congr rfl fun z m => update_of_ne (by rintro rfl;exact j m) _ _
    have a : slope i 1 (fun w => ∏ j ∈ (i::l).toFinset, w j) = fun w => ∏ z ∈ l.toFinset, w z := by
      ext w
      rw [slope,e,e]
      ring
    rw [delta,a,ih u]

variable [Fintype ι]

def applyAll (F : (ι → ℝ) → ℝ) := delta Finset.univ.toList 1 F 0

theorem volume (C : ℝ) : applyAll (fun w : ι → ℝ => (∏ i, w i)*C) = C := by
  have j := monomial (Finset.univ : Finset ι).toList (Finset.nodup_toList _) 0
  rw [Finset.toList_toFinset] at j
  simp_rw [mul_comm _ C]
  rw [applyAll,factor,j,mul_one]

theorem all_limit {T : Type*} {f : Filter T} {B : T → (ι → ℝ) → ℝ}
    (h : ∀ w, Valid w → Tendsto (fun t => B t w) f (𝓝 (F w))) :
    Tendsto (fun t => applyAll (B t)) f (𝓝 (applyAll F)) :=
  limit _ zero h

end Continuum.WidthOperator
