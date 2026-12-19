module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Polynomial growth and rapid decay along a comparison scale
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace Continuum.Rates

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable {x y : ℕ → E} {u : ℕ → F} {w : ℕ → G} {s t : ℝ}

/-- The comparison scale tends to infinity but may grow arbitrarily slowly. -/
structure Scale where
  size : ℕ → ℝ
  two : ∀ i, 2 ≤ size i
  diverges : Tendsto size atTop atTop

instance : CoeFun Scale (fun _ => ℕ → ℝ) := ⟨Scale.size⟩

variable {b : Scale}

theorem Scale.one (b : Scale) (i : ℕ) : 1 ≤ b i := one_le_two.trans (b.two i)

theorem Scale.pos (b : Scale) (i : ℕ) : 0 < b i := zero_lt_one.trans_le (b.one i)

def Order (b : Scale) (x : ℕ → E) (s : ℝ) : Prop :=
  ∀ᶠ i in atTop, ‖x i‖ ≤ b i ^ s

def Poly (b : Scale) (x : ℕ → E) : Prop := ∃ s, Order b x s

def Rapid (b : Scale) (x : ℕ → E) : Prop := ∀ s, Order b x s

theorem Order.mono (h : Order b x s) (e : s ≤ t) : Order b x t := by
  filter_upwards [h] with i l
  exact l.trans (Real.rpow_le_rpow_of_exponent_le (b.one i) e)

theorem Order.le (h : Order b x s) (e : ∀ᶠ i in atTop, ‖u i‖ ≤ ‖x i‖) :
    Order b u s := by
  filter_upwards [h,e] with i a d
  exact d.trans a

theorem Order.product (h : Order b x s) (g : Order b u t)
    (d : ∀ᶠ i in atTop, ‖w i‖ ≤ ‖x i‖ * ‖u i‖) : Order b w (s+t) := by
  filter_upwards [h,g,d] with i a c v
  rw [Real.rpow_add (b.pos i)]
  exact v.trans (mul_le_mul a c (norm_nonneg _) (Real.rpow_nonneg (b.pos i).le _))

theorem Order.sum (h : Order b x s) (g : Order b u s)
    (d : ∀ᶠ i in atTop, ‖w i‖ ≤ ‖x i‖ + ‖u i‖) : Order b w (s+1) := by
  filter_upwards [h,g,d] with i a c v
  rw [Real.rpow_add (b.pos i),Real.rpow_one]
  refine (v.trans (add_le_add a c)).trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (b.two _) (Real.rpow_nonneg (b.pos i).le _)

theorem Order.constant (b : Scale) (a : E) : Order b (fun _ => a) 1 := by
  filter_upwards [b.diverges.eventually (eventually_ge_atTop ‖a‖)] with i h
  rwa [Real.rpow_one]

theorem Order.scale (b : Scale) (s : ℝ) : Order b (fun i => b i ^ s) s := by
  exact Eventually.of_forall fun i => (Real.norm_of_nonneg (Real.rpow_nonneg (b.pos i).le _)).le

theorem Poly.constant (b : Scale) (a : E) : Poly b (fun _ => a) := ⟨_,Order.constant b a⟩

theorem Poly.self (b : Scale) : Poly b b.size := by
  simpa using (show Poly b (fun i => b i ^ (1:ℝ)) from ⟨_,Order.scale _ _⟩)

theorem Poly.le (h : Poly b x) (e : ∀ᶠ i in atTop, ‖u i‖ ≤ ‖x i‖) :
    Poly b u := h.imp fun _ a => a.le e

theorem Poly.product (h : Poly b x) (g : Poly b u)
    (d : ∀ᶠ i in atTop, ‖w i‖ ≤ ‖x i‖ * ‖u i‖) : Poly b w := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,c⟩ := g
  exact ⟨_,a.product c d⟩

theorem Poly.sum (h : Poly b x) (g : Poly b u)
    (d : ∀ᶠ i in atTop, ‖w i‖ ≤ ‖x i‖ + ‖u i‖) : Poly b w := by
  obtain ⟨s,a⟩ := h
  obtain ⟨t,c⟩ := g
  exact ⟨_,(a.mono (le_max_left s t)).sum (c.mono (le_max_right s t)) d⟩

theorem Rapid.poly (h : Rapid b x) : Poly b x := ⟨0,h 0⟩

theorem Rapid.le (h : Rapid b x) (e : ∀ᶠ i in atTop, ‖u i‖ ≤ ‖x i‖) :
    Rapid b u := fun s => (h s).le e

theorem Rapid.product (h : Rapid b x) (g : Poly b u)
    (d : ∀ᶠ i in atTop, ‖w i‖ ≤ ‖x i‖ * ‖u i‖) : Rapid b w := by
  obtain ⟨t,c⟩ := g
  intro s
  exact ((h (s-t)).product c d).mono (sub_add_cancel _ _).le

theorem Rapid.sum (h : Rapid b x) (g : Rapid b u)
    (d : ∀ᶠ i in atTop, ‖w i‖ ≤ ‖x i‖ + ‖u i‖) : Rapid b w := by
  intro s
  exact ((h (s-1)).sum (g (s-1)) d).mono (sub_add_cancel _ _).le

variable {p q : ℕ → ℝ}

theorem Poly.norm (h : Poly b x) : Poly b (fun i => ‖x i‖) :=
  h.le (Eventually.of_forall fun _ => (norm_norm _).le)

theorem Poly.of_le (h : Poly b p) (e : ∀ᶠ i in atTop, ‖u i‖ ≤ p i) :
    Poly b u :=
  h.le (e.mono fun _ a => a.trans (le_abs_self _))

theorem Poly.congr (h : Poly b x) (e : x =ᶠ[atTop] y) : Poly b y :=
  h.le (e.mono fun _ d => (congrArg (fun z : E => ‖z‖) d.symm).le)

theorem Poly.add (h : Poly b x) (k : Poly b y) : Poly b (fun i => x i + y i) :=
  h.sum k (Eventually.of_forall fun _ => norm_add_le _ _)

theorem Poly.sub (h : Poly b x) (k : Poly b y) : Poly b (fun i => x i - y i) :=
  h.sum k (Eventually.of_forall fun _ => norm_sub_le _ _)

theorem Poly.mul (h : Poly b p) (k : Poly b q) : Poly b (fun i => p i * q i) :=
  h.product k (Eventually.of_forall fun _ => (norm_mul _ _).le)

theorem Poly.smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    {c : ℕ → 𝕜} (h : Poly b c) (k : Poly b x) : Poly b (fun i => c i • x i) :=
  h.product k (Eventually.of_forall fun _ => (norm_smul _ _).le)

theorem Poly.smul_right {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    {c : ℕ → 𝕜} (h : Poly b x) (k : Poly b c) : Poly b (fun i => c i • x i) :=
  h.product k (Eventually.of_forall fun _ => (norm_smul _ _).trans (mul_comm _ _) |>.le)

theorem Poly.rpow (h : Poly b p) (a : ∀ᶠ i in atTop, 0 ≤ p i) (d : 0 < s) :
    Poly b (fun i => p i ^ s) := by
  obtain ⟨t,c⟩ := h
  refine ⟨t*s,?_⟩
  filter_upwards [c,a] with i u v
  rw [Real.rpow_mul (b.pos i).le]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg v _)]
  exact Real.rpow_le_rpow v ((le_abs_self _).trans u) d.le

theorem Poly.sqrt (h : Poly b p) (a : ∀ᶠ i in atTop, 0 ≤ p i) :
    Poly b (fun i => Real.sqrt (p i)) := by
  simp only [Real.sqrt_eq_rpow]
  exact h.rpow a (by norm_num)

theorem Rapid.norm (h : Rapid b x) : Rapid b (fun i => ‖x i‖) :=
  h.le (Eventually.of_forall fun _ => (norm_norm _).le)

theorem Rapid.of_le (h : Rapid b p) (e : ∀ᶠ i in atTop, ‖u i‖ ≤ p i) :
    Rapid b u :=
  h.le (e.mono fun _ a => a.trans (le_abs_self _))

theorem Rapid.congr (h : Rapid b x) (e : x =ᶠ[atTop] y) : Rapid b y :=
  h.le (e.mono fun _ d => (congrArg (fun z : E => ‖z‖) d.symm).le)

theorem Rapid.add (h : Rapid b x) (k : Rapid b y) : Rapid b (fun i => x i + y i) :=
  h.sum k (Eventually.of_forall fun _ => norm_add_le _ _)

theorem Rapid.sub (h : Rapid b x) (k : Rapid b y) : Rapid b (fun i => x i - y i) :=
  h.sum k (Eventually.of_forall fun _ => norm_sub_le _ _)

theorem Rapid.mul (h : Rapid b p) (k : Poly b q) : Rapid b (fun i => p i * q i) :=
  h.product k (Eventually.of_forall fun _ => (norm_mul _ _).le)

theorem Rapid.smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    {c : ℕ → 𝕜} (h : Rapid b c) (k : Poly b x) : Rapid b (fun i => c i • x i) :=
  h.product k (Eventually.of_forall fun _ => (norm_smul _ _).le)

theorem Rapid.smul_right {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    {c : ℕ → 𝕜} (h : Rapid b x) (k : Poly b c) : Rapid b (fun i => c i • x i) :=
  h.product k (Eventually.of_forall fun _ => (norm_smul _ _).trans (mul_comm _ _) |>.le)

theorem Rapid.rpow (h : Rapid b p) (a : ∀ᶠ i in atTop, 0 ≤ p i) (d : 0 < s) :
    Rapid b (fun i => p i ^ s) := by
  intro t
  filter_upwards [h (t/s),a] with i u v
  rw [show t = (t/s)*s by field_simp,Real.rpow_mul (b.pos i).le]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg v _)]
  exact Real.rpow_le_rpow v ((le_abs_self _).trans u) d.le

theorem Rapid.sqrt (h : Rapid b p) (a : ∀ᶠ i in atTop, 0 ≤ p i) :
    Rapid b (fun i => Real.sqrt (p i)) := by
  simp only [Real.sqrt_eq_rpow]
  exact h.rpow a (by norm_num)

theorem Rapid.zero (b : Scale) : Rapid b (fun _ => (0:E)) := by
  intro s
  exact Eventually.of_forall fun i => (norm_zero (E := E)).le.trans (Real.rpow_nonneg (b.pos i).le _)

theorem Rapid.left (h : Rapid b p) (k : Poly b q) : Rapid b (fun i => q i * p i) :=
  (h.mul k).congr (Eventually.of_forall fun _ => mul_comm _ _)

theorem Rapid.tends (h : Rapid b x) : Tendsto x atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (h (-1)) ?_
  simp only [Real.rpow_neg_one]
  exact b.diverges.inv_tendsto_atTop

theorem Poly.pow (h : Poly b p) (j : ℕ) : Poly b (fun i => p i ^ j) := by
  induction j with
  | zero => simp only [pow_zero]; exact Poly.constant _ _
  | succ j ih => simp only [pow_succ]; exact ih.mul h

end Continuum.Rates
