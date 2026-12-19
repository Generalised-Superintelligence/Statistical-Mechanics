module

public import Thermal.Periodic
public import Mathlib.Analysis.Convex.Deriv

/-!
# Exchange derivatives at a crossing

Convexity is proved for the physical pressure. Its one-sided derivatives
are therefore genuine derivatives within the two half-lines. Two
different periodic reference patterns yield a quantitative lower bound
on their difference at one common exchange.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
open Thermal.Cuts Thermal.Specification Thermal.Grid Thermal.Pure Thermal.WeakLimit
open Thermal.ExchangeBox Thermal.SquareSignal Thermal.Periodic
namespace Thermal.Kink

variable {β : ℝ}

theorem free_convex {Ω : Type*} [Fintype Ω] [Nonempty Ω] (temp : 0 < β)
    (f : ℝ → Ω → ℝ)
    (aff : ∀ x y a b : ℝ, a + b = 1 → ∀ z, f (a*x + b*y) z = a * f x z + b * f y z)
    (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a + b = 1) :
    Gibbs.free β (f (a*x+b*y)) ≤ a * Gibbs.free β (f x) + b * Gibbs.free β (f y) := by
  let g := f (a*x+b*y)
  have p := Gibbs.support β g (f x) temp
  have q := Gibbs.support β g (f y) temp
  have av : Gibbs.avg β g g = a * Gibbs.avg β g (f x) + b * Gibbs.avg β g (f y) := by
    rw [← Gibbs.scale,← Gibbs.scale,← Gibbs.add]
    exact congrArg (Gibbs.avg β g) (funext (aff x y a b sum))
  rw [Gibbs.sub] at p q
  change Gibbs.free β g ≤ _
  linarith only [mul_le_mul_of_nonneg_left p ha,mul_le_mul_of_nonneg_left q hb,av,
    congrArg (fun t => t * Gibbs.free β g) sum,congrArg (fun t => t * Gibbs.avg β g g) sum]

variable {s : ℝ}

theorem box_convex (s : ℝ) (temp : 0 < β) (L : ℕ)
    (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b=1) :
    boxPressure (physical 2 s (a*x+b*y)) β 0 L ≤
      a * boxPressure (physical 2 s x) β 0 L + b * boxPressure (physical 2 s y) β 0 L := by
  let f := fun t => Replica.score (matrix (physical 2 s t) L) 0
  have aff (u v c d : ℝ) (one : c+d=1) (z : Config (Box 2 L)) :
      f (c*u+d*v) z = c*f u z + d*f v z := by
    have p (i j : Box 2 L) :
        matrix (physical 2 s (c*u+d*v)) L i j * pair z i j =
          c * (matrix (physical 2 s u) L i j * pair z i j) +
          d * (matrix (physical 2 s v) L i j * pair z i j) := by
      unfold Grid.matrix physical
      rw [show d = 1 - c by linarith only [one]]
      split <;> ring
    simp only [f,Replica.score,p,Finset.sum_add_distrib,← Finset.mul_sum,zero_mul]
    ring
  unfold boxPressure Replica.pressure
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (free_convex temp f aff x y a b ha hb sum) (by positivity)

variable (hs : ((2:ℕ):ℝ) < s)
include hs in
theorem pressure_convex (temp : 0 < β) : ConvexOn ℝ univ (pressure s β) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb sum
  simp only [smul_eq_mul,pressure]
  have h := le_of_tendsto_of_tendsto' (converges 2 (a*x+b*y) hs temp 0)
    (((converges 2 x hs temp 0).const_mul a).add ((converges 2 y hs temp 0).const_mul b))
    (fun L => box_convex s temp L x y a b ha hb sum)
  linarith only [mul_le_mul_of_nonneg_left h temp.le]

theorem one_sided {f : ℝ → ℝ} (conv : ConvexOn ℝ univ f) (x l r : ℝ)
    (lo : ∀ y, y < x → f x + l * (y-x) ≤ f y)
    (hi : ∀ y, x < y → f x + r * (y-x) ≤ f y) :
    derivWithin f (Iio x) x ≤ l ∧ r ≤ derivWithin f (Ioi x) x := by
  have inside : x ∈ interior (univ : Set ℝ) := by simp
  rw [conv.leftDeriv_eq_sSup_slope_of_mem_interior inside,
    conv.rightDeriv_eq_sInf_slope_of_mem_interior inside]
  constructor
  · refine csSup_le ⟨_,x-1,⟨mem_univ _,by linarith⟩,rfl⟩ ?_
    rintro _ ⟨y,⟨_,hy⟩,rfl⟩
    rw [slope_def_field,div_le_iff_of_neg (sub_neg.mpr hy)]
    linarith only [lo y hy]
  · refine le_csInf ⟨_,x+1,⟨mem_univ _,by linarith⟩,rfl⟩ ?_
    rintro _ ⟨y,⟨_,hy⟩,rfl⟩
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hy)]
    linarith only [hi y hy]

theorem jump {J ε δ : ℝ} (temp : 0 < β) {μ ν : Law Plane}
    (g₀ : IsGibbs (inversePower hs J) β μ) (g₁ : IsGibbs (inversePower hs J) β ν)
    {q r : State} (pq : ∀ i, errorAt q i μ ≤ ε) (pr : ∀ i, errorAt r i ν ≤ δ)
    {H K : ℕ} (hp : 0 < H) (kp : 0 < K) (hq : Repeats H q) (hr : Repeats K r) :
    β * ((average (signal r) K - average (signal q) H) - 8 * (ε + δ)) ≤
      derivWithin (pressure s β) (Ioi J) J - derivWithin (pressure s β) (Iio J) J := by
  have h := one_sided (pressure_convex hs temp) J
    (β * (average (signal q) H + 8*ε)) (β * (average (signal r) K - 8*δ))
    (fun y hy => by
      have low := supports hs temp g₀ pq hp hq y
      rw [abs_of_neg (sub_neg.mpr hy)] at low
      linarith only [low])
    (fun y hy => by
      have low := supports hs temp g₁ pr kp hr y
      rw [abs_of_pos (sub_pos.mpr hy)] at low
      linarith only [low])
  linarith only [h.1,h.2]

end Thermal.Kink
