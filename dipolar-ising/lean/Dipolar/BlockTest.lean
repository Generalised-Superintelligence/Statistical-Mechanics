module

public import Dipolar.Corners

/-!
# From pointwise rigidity to a uniform bound on defects

The witness is a continuous nonnegative function whose stationary
expectation is bounded by the excess energy. Its translates must detect
every configuration outside the proposed family. A compactness argument
turns this qualitative implication into a linear estimate for each
fixed test window, with no ergodicity assumption.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Dipolar.Stationary
open Dipolar.PlaneKernel (Site)

namespace Dipolar.BlockTest

abbrev Gap := Measure Config → ℝ

def Witness (P : Config → Prop) (G : Gap) :=
  ∃ f : Config → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧
    (∀ x, (∀ i, f (shift i x) = 0) → P x) ∧
    ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ → (∫ x, f x ∂μ) ≤ G μ

def bad (P : Config → Prop) (S : Finset Site) : Set Config :=
  {x | ∀ y, P y → ∃ a ∈ S, x a ≠ y a}

def Penalty (P : Config → Prop) (G : Gap) :=
  ∀ S : Finset Site, ∃ c : ℝ, 0 < c ∧ ∀ μ : Measure Config, IsProbabilityMeasure μ →
    Invariant μ → c * μ.real (bad P S) ≤ G μ

variable {P Q : Config → Prop} {G H : Gap} {A : Set Config} {f g : Config → ℝ} {C : ℝ}

theorem closed (P : Config → Prop) (S : Finset Site) : IsClosed (bad P S) := by
  have e : bad P S = ⋂ y, ⋂ (_ : P y), ⋃ i ∈ S, {x : Config | x i ≠ y i} := by
    ext x; simp [bad]
  rw [e]
  refine isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_biUnion_finset fun i _ => ?_
  exact (isClosed_discrete {b : Bool | b ≠ y i}).preimage (continuous_apply i : Continuous fun x : Config => x i)

theorem rescale (c : 0 < C) (t : Continuous f) (p : ∀ x, 0 ≤ f x)
    (z : ∀ x, (∀ i, f (shift i x) = 0) → P x)
    (m : ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
      (∫ x, f x ∂μ) ≤ C * G μ) : Witness P G := by
  refine ⟨fun x => f x / C,t.div_const _,fun x => div_nonneg (p x) c.le,?_,?_⟩
  · exact fun x v => z x fun i => (div_eq_zero_iff.mp (v i)).resolve_right c.ne'
  · intro μ pμ inv
    rw [integral_div,div_le_iff₀ c,mul_comm]
    exact m μ pμ inv

theorem combine {a b : ℝ} (u : 0 < a) (v : 0 < b) (l : Witness P G) (r : Witness Q H) :
    Witness (fun x => P x ∧ Q x) (fun μ => a * G μ + b * H μ) := by
  obtain ⟨f,t,p,z,m⟩ := l
  obtain ⟨g,s,q,y,n⟩ := r
  refine ⟨fun x => a * f x + b * g x,by fun_prop,
    fun x => add_nonneg (mul_nonneg u.le (p x)) (mul_nonneg v.le (q x)),?_,?_⟩
  · intro x e
    have k i := (add_eq_zero_iff_of_nonneg (mul_nonneg u.le (p _))
      (mul_nonneg v.le (q _))).mp (e i)
    exact ⟨z x fun i => (mul_eq_zero.mp (k i).1).resolve_left u.ne',
      y x fun i => (mul_eq_zero.mp (k i).2).resolve_left v.ne'⟩
  · intro μ pμ inv
    rw [Corners.add,integral_const_mul,integral_const_mul] <;> try fun_prop
    exact add_le_add (mul_le_mul_of_nonneg_left (m μ pμ inv) u.le)
      (mul_le_mul_of_nonneg_left (n μ pμ inv) v.le)

theorem finite_cover (k : IsCompact A) (t : Continuous f) (p : ∀ x, 0 ≤ f x)
    (z : ∀ x ∈ A, (∀ i, f (shift i x) = 0) → False) :
    ∃ s : Finset Site, s.Nonempty ∧ ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ A, r ≤ ∑ i ∈ s, f (shift i x) := by
  let U (i : Site) := {x : Config | 0 < f (shift i x)}
  have o (i : Site) : IsOpen (U i) :=
    isOpen_lt continuous_const (t.comp (Corners.continuous_shift i))
  have u : A ⊆ ⋃ i, U i := by
    intro x e
    by_contra h
    exact z x e fun i => le_antisymm (le_of_not_gt fun g => h (mem_iUnion.mpr ⟨i,g⟩)) (p _)
  obtain ⟨s,b⟩ := k.elim_finite_subcover U o u
  let F (x : Config) := ∑ i ∈ insert (0 : Site) s, f (shift i x)
  have r : Continuous F := by unfold F; fun_prop
  refine ⟨insert 0 s,Finset.insert_nonempty _ _,?_⟩
  rcases A.eq_empty_or_nonempty with e|e
  · exact ⟨1,one_pos,fun _ h => (e ▸ h : _ ∈ (∅ : Set Config)).elim⟩
  obtain ⟨x,h,l⟩ := k.exists_isMinOn e r.continuousOn
  refine ⟨F x,?_,fun _ a => l a⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (b h)
  obtain ⟨j,q⟩ := mem_iUnion.mp hi
  exact Finset.sum_pos' (fun _ _ => p _) ⟨i,Finset.mem_insert_of_mem j,q⟩

theorem bound (k : IsClosed A) (t : Continuous f) (p : ∀ x, 0 ≤ f x)
    (z : ∀ x ∈ A, (∀ i, f (shift i x) = 0) → False) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
      c * μ.real A ≤ ∫ x, f x ∂μ := by
  obtain ⟨s,he,r,u,d⟩ := finite_cover k.isCompact t p z
  have g : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr he
  refine ⟨r/s.card,by positivity,?_⟩
  intro μ pr inv
  have a : A.indicator (fun _ => r) ≤ fun x => ∑ i ∈ s, f (shift i x) := by
    intro x
    by_cases h : x ∈ A
    · rw [indicator_of_mem h]
      exact d x h
    · rw [indicator_of_notMem h]
      exact Finset.sum_nonneg fun _ _ => p _
  have b (i : Site) : Continuous (fun x => f (shift i x)) := t.comp (Corners.continuous_shift i)
  have v := integral_mono ((integrable_const r).indicator k.measurableSet)
    (Corners.integrable (μ:=μ) (continuous_finsetSum s fun i _ => b i)) a
  rw [integral_indicator_const r k.measurableSet,smul_eq_mul,
    integral_finsetSum s (fun i _ => Corners.integrable (b i))] at v
  have e (i : Site) : (∫ x, f (shift i x) ∂μ) = ∫ x, f x ∂μ := (inv i).integral_comp' f
  simp_rw [e,Finset.sum_const,nsmul_eq_mul] at v
  rw [div_mul_eq_mul_div,div_le_iff₀ g]
  linarith only [v]

theorem penalty (w : Witness P G) : Penalty P G := by
  obtain ⟨f,t,p,z,m⟩ := w
  intro S
  obtain ⟨c,u,v⟩ := bound (closed P S) t p (by
    intro x h e
    obtain ⟨i,_,a⟩ := h x (z x e)
    exact a rfl)
  exact ⟨c,u,fun μ pr inv => (v μ pr inv).trans (m μ pr inv)⟩

end Dipolar.BlockTest
