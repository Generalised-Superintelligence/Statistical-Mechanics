module

public import Dipolar.BlockTest
public import Dipolar.TiledSquare

/-!
# Gluing local choices in a finite family

A fixed window separates the configurations of the family. Add one
layer in each positive coordinate direction. Whenever neighboring
windows admit a match, the matches agree globally after translation.
The resulting union bound loses only the area of the test square.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open Dipolar.Stationary Dipolar.BlockTest Dipolar.SpectralLaw
open Dipolar.PlaneKernel (Site)
open Dipolar.Corners (east north)

namespace Dipolar.WindowGlue

def matchOn (S : Finset Site) (x y : Config) := ∀ i ∈ S, x i = y i

def separates (P : Config → Prop) (D : Finset Site) :=
  ∀ x, P x → ∀ y, P y → matchOn D x y → x = y

def window (D : Finset Site) : Finset Site :=
  insert 0 (D ∪ D.image (· + east) ∪ D.image (· + north))

variable {P : Config → Prop} {D S : Finset Site} {x y : Config} {n : ℕ}
  {G : Gap} {μ : Measure Config} [IsProbabilityMeasure μ]

theorem distinguish (p : {x | P x}.Finite) : ∃ D, separates P D := by
  classical
  have a : ∀ x y : Config, ∃ i : Site, x i = y i → x = y := by
    intro x y
    by_cases h : x = y
    · exact ⟨0,fun _ => h⟩
    obtain ⟨i,k⟩ := Function.ne_iff.mp h
    exact ⟨i,fun e => (k e).elim⟩
  choose f u using a
  let s := (p.prod p).image (fun z => f z.1 z.2)
  refine ⟨s.toFinset,fun x hx y hy h => u x y (h _ (s.mem_toFinset.mpr ?_))⟩
  exact ⟨(x,y),⟨hx,hy⟩,rfl⟩

theorem good (h : x ∉ bad P S) : ∃ y, P y ∧ matchOn S x y := by
  unfold bad at h
  simp only [mem_ofPred_eq] at h
  push Not at h
  exact h

theorem next_window (g : ∀ z, P z → ∀ i, P (shift i z)) (s : separates P D)
    (q : P y) (h : matchOn (window D) x y) {v : Site} (e : v = east ∨ v = north)
    (w : shift v x ∉ bad P (window D)) : matchOn (window D) (shift v x) (shift v y) := by
  obtain ⟨z,p,t⟩ := good w
  have u : z = shift v y := by
    refine s z p _ (g _ q v) ?_
    intro i a
    have b : i ∈ window D := by simp [window,a]
    rw [← t i b,shift_apply,shift_apply]
    apply h
    apply Finset.mem_insert_of_mem
    rcases e with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ a))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ a)
  rwa [u] at t

theorem propagate {Q : Site → Prop} (h : Q 0)
    (step : ∀ i v : Site, Q i → (v = east ∨ v = north) → i+v ∈ box n → Q (i+v)) :
    ∀ i ∈ box n, Q i := by
  have b (a b : ℕ) (u : a ≤ n) (v : b ≤ n) : Q (a,b) := by
    have l (r s : ℕ) (k : r ≤ n) (j : s ≤ n) : ((r:ℤ),(s:ℤ)) ∈ box n := by
      simp [box,interval,k,j]
    induction b with
    | zero =>
      induction a with
      | zero => exact h
      | succ a ih =>
        have e : ((a:ℤ),((0:ℕ):ℤ)) + east = (((a+1:ℕ):ℤ),((0:ℕ):ℤ)) := by simp [east]
        rw [← e]
        exact step _ _ (ih (by omega)) (.inl rfl) (e.symm ▸ l _ _ u v)
    | succ b ih =>
      have e : ((a:ℤ),(b:ℤ)) + north = ((a:ℤ),((b+1:ℕ):ℤ)) := by simp [north]
      rw [← e]
      exact step _ _ (ih (by omega)) (.inr rfl) (e.symm ▸ l _ _ u v)
  rintro ⟨a,c⟩ d
  simp only [box,interval,Finset.mem_product,Finset.mem_Icc] at d
  simpa only [Int.toNat_of_nonneg d.1.1,Int.toNat_of_nonneg d.2.1] using
    b a.toNat c.toNat (by omega) (by omega)

theorem cover (g : ∀ z, P z → ∀ i, P (shift i z)) (s : separates P D) (n : ℕ) :
    bad P (box n) ⊆ ⋃ i ∈ box n, shift i ⁻¹' bad P (window D) := by
  intro x t
  by_contra k
  have a (i : Site) (b : i ∈ box n) : shift i x ∉ bad P (window D) :=
    fun e => k (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨b,e⟩⟩)
  have o : (0:Site) ∈ box n := by simp [box,interval]
  obtain ⟨y,q,w⟩ := good (by simpa only [shift_zero] using a 0 o : x ∉ bad P (window D))
  have m : ∀ i ∈ box n, matchOn (window D) (shift i x) (shift i y) := by
    refine propagate (Q:=fun i => matchOn (window D) (shift i x) (shift i y))
      (by simpa only [shift_zero] using w) ?_
    intro i v r e d
    rw [add_comm,← shift_add,← shift_add]
    exact next_window g s (g _ q i) r e (by rw [shift_add,add_comm]; exact a _ d)
  obtain ⟨i,b,u⟩ := t y q
  exact u (by simpa only [shift_apply,zero_add] using m i b 0 (by simp [window]))

theorem probability (g : ∀ z, P z → ∀ i, P (shift i z)) (s : separates P D)
    (inv : Invariant μ) (n : ℕ) :
    μ.real (bad P (box n)) ≤ TiledSquare.area n * μ.real (bad P (window D)) := by
  refine (measureReal_mono (μ:=μ) (cover g s n) (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have e (i : Site) : μ.real (shift i ⁻¹' bad P (window D)) = μ.real (bad P (window D)) :=
    (inv i).measureReal_preimage (closed _ _).measurableSet.nullMeasurableSet
  simp only [e,Finset.sum_const,nsmul_eq_mul,TiledSquare.area,le_refl]

theorem quadratic (g : ∀ z, P z → ∀ i, P (shift i z)) (p : {x | P x}.Finite)
    (q : Penalty P G) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
      c * μ.real (bad P (box n)) ≤ TiledSquare.area n * G μ := by
  obtain ⟨D,s⟩ := distinguish p
  obtain ⟨c,h,u⟩ := q (window D)
  refine ⟨c,h,fun n μ pr inv => ?_⟩
  refine (mul_le_mul_of_nonneg_left (probability g s inv n) h.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (u μ pr inv) (TiledSquare.area_pos n).le

end Dipolar.WindowGlue
