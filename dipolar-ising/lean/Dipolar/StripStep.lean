module

public import Dipolar.AreaCosts
public import Thermal.StripPair

/-!
# Finite inputs for an entire pressure strip

The two classes of labels have pure log weights 0 and z per site.
Different representatives may be related by lattice symmetries.
All comparison tests concern finite sets, with the surface error
at the preceding crossing as the only inductive hypothesis.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.EdgeBoundary
open Dipolar.StaticField Dipolar.HoleSwap Dipolar.AreaStep Dipolar.RestrictedPressure
open Thermal Thermal.FillingCode Thermal.SecantRoot
namespace Dipolar.StripStep

structure Data (W Λ Ω : Type*) [Zero W] where
  P : ℕ → ℝ → Family W Λ Ω
  phase : Λ → Bool
  rep : Bool → Λ
  right : Function.RightInverse rep phase
  m : W → ℝ
  v : Site → ℝ
  r : Site → ℝ
  K : ℝ
  L : ℝ
  τ : ℝ
  B : ℝ
  C : ℝ
  c : ℝ
  G : ℝ
  j : ℕ
  k : ℕ

variable {W Λ Ω : Type*} [Zero W] (A : Data W Λ Ω)

def U (n : ℕ) (x : ℝ) (q : Λ) : LogSum W := fun D f => Cavity.logSum (A.P n x q D f)
def η := budget A.K A.τ

def old (n : ℕ) (x : ℝ) (a : Bool → ℝ) :=
  Previous (A.P n x) A.m A.v A.r (a ∘ A.phase) A.c

def balanced (n : ℕ) (x : ℝ) :=
  ∃ a, old A n x a ∧ a false - a true = x

structure Rates : Prop where
  pos : 0 ≤ A.G
  small : 8*η A ≤ 1
  slope : 4*η A*A.G ≤ 1
  nn : 0 ≤ η A
  bound : 0 ≤ A.c
  cost : A.τ + A.c*A.C + 2*A.G ≤ A.B
  fit : surface A.j A.k A.v A.r A.K A.L A.τ ≤ A.c
  period : 0 < A.k

def layer (n : ℕ) (x : ℝ) (a : Bool → ℝ) (z : ℝ) (q : Λ) (Q : Finset Site) :=
  ∃ w : Step W Λ Ω A.m A.v A.r (A.P n z) q (a ∘ A.phase) (U A (n+1) z q)
        (A.G*radius n) A.G A.B A.C A.K A.L A.τ A.j Q,
    (z = x → AreaCosts.trim w (n+1) (U A n x q Q 0)) ∧
    ∀ t ∈ strip x (radius n),
      AreaCosts.tilted w (A.G * |z-t|) (U A (n+1) t q Q 0)

structure Tests (n : ℕ) (x : ℝ) (a : Bool → ℝ) : Prop where
  near : ∀ z ∈ strip x (radius n), Near (A.P n x) (A.P n z) A.m A.v A.r (A.G*radius n)
  live : ∀ z ∈ strip x (radius n), ∀ q D f, allowed A.m A.v A.r D f →
    (A.P (n+1) z q D f).states.Nonempty
  per : ∀ z ∈ strip x (radius n), ∀ q,
    EntropySurface.periodic (fun D => U A (n+1) z q D 0) A.k
  same : ∀ z ∈ strip x (radius n), ∀ q (D : Finset Site), ∃ E : Finset Site,
    E.card = D.card ∧ perimeter E = perimeter D ∧
    U A (n+1) z q D 0 = U A (n+1) z (A.rep (A.phase q)) E 0
  step : ∀ z ∈ strip x (radius n), ∀ q Q, layer A n x a z q Q

variable {A} {n : ℕ} {x z : ℝ} {a : Bool → ℝ}
variable (b : Rates A) (h : old A n x a) (s : Tests A n x a)
variable (e : z ∈ strip x (radius n))

include s e in
theorem zero (D : Finset Site) : allowed A.m A.v A.r D 0 := by
  obtain ⟨w,_⟩ := s.step z e (A.rep true) D
  exact StaticField.zero w.system.main (MarkInteraction.shorter w.system) A.m D

include b h s e in
theorem fit (q : Λ) :
    ∃ y, close (U A (n+1) z q) A.m A.v A.r y A.c := by
  obtain ⟨y,l⟩ := AreaStep.pressure (q := q) (U := U A (n+1) z q)
    (j := A.j) (show Previous _ _ _ _ _ _ from h) (s.near z e) b.cost b.pos
    (fun Q => ⟨(s.step z e q Q).choose⟩) b.period (s.per z e q)
  exact ⟨y,fun D f t => (l D f t).trans
    (mul_le_mul_of_nonneg_right b.fit (Nat.cast_nonneg _))⟩

include b h s e in
theorem extend : ∃ p, old A (n+1) z p := by
  choose y f using fit b h s e
  let p := y ∘ A.rep
  have u (q : Λ) : BulkLimit.tracks (fun D => U A (n+1) z q D 0) (y q) :=
    ⟨A.c,fun D => f q D 0 (zero s e D)⟩
  have v (q : Λ) : y q = p (A.phase q) := by
    apply BulkLimit.unique (u q)
    refine ⟨A.c,fun D => ?_⟩
    obtain ⟨E,l,g,t⟩ := s.same z e q D
    dsimp only
    rw [t,← l,← g]
    exact f _ E 0 (zero s e E)
  refine ⟨p,?_,b.bound,s.live z e,?_⟩
  · intro q
    rw [Function.comp_apply,← v q]
    apply BulkLimit.nonneg (u q)
    intro D
    obtain ⟨w,_⟩ := s.step z e q D
    rw [AreaCosts.zero w]
    let _ := w.finite
    exact ContourPressure.nonneg w.G D
  · intro q
    rw [Function.comp_apply,← v q]
    exact f q

theorem tracks {p : Bool → ℝ} (l : old A n x p)
    (u : ∀ D, allowed A.m A.v A.r D 0) (i : Bool) :
    BulkLimit.tracks (fun D => U A n x (A.rep i) D 0) (p i) := by
  refine ⟨A.c,fun D => ?_⟩
  have k := Previous.fit l (A.rep i) D 0 (u D)
  rw [Function.comp_apply,A.right i] at k
  exact k

include b h s in
theorem increment {p : Bool → ℝ} (l : old A (n+1) x p) (i : Bool) :
    0 ≤ p i - a i ∧ p i - a i ≤ 2 * (η A / ((n+1:ℕ):ℝ)^2) := by
  have g := center (positive n).le x
  have u := tracks h (zero s g) i
  have v := tracks l (zero s g) i
  have r (D : Finset Site) :
      0 ≤ U A (n+1) x (A.rep i) D 0 - U A n x (A.rep i) D 0 ∧
      U A (n+1) x (A.rep i) D 0 - U A n x (A.rep i) D 0 ≤
        D.card * (2 * LayerCost.toll A.K A.τ (n+1)) := by
    obtain ⟨w,t,_⟩ := s.step x g (A.rep i) D
    exact AreaCosts.layer w h (s.near x g) b.cost b.pos (Nat.succ_pos n) (t rfl)
  refine ⟨sub_nonneg.mpr (sub_nonpos.mp (BulkLimit.compare u v ?_)),
    BulkLimit.compare v u (fun D => (r D).2)⟩
  intro D
  rw [mul_zero]
  exact sub_nonpos.mpr (sub_nonneg.mp (r D).1)

include b h s e in
theorem slope {t : ℝ} (j : t ∈ strip x (radius n))
    {p q : Bool → ℝ} (l : old A (n+1) z p) (u : old A (n+1) t q) (i : Bool) :
    p i - q i ≤ η A * (A.G * |z-t|) := by
  refine BulkLimit.compare (tracks l (zero s e) i) (tracks u (zero s j) i) (fun D => ?_)
  obtain ⟨w,_,v⟩ := s.step z e (A.rep i) D
  exact AreaCosts.tilt w h (s.near z e) b.cost b.pos (mul_nonneg b.pos (abs_nonneg _)) (v t j)

include b h s in
theorem advance (start : a false - a true = x) :
    ∃ y, balanced A (n+1) y ∧ |y-x| ≤ step (η A) n := by
  choose! p l using fun z e => extend b h s (z := z) e
  obtain ⟨y,d,v,_⟩ := StripPair.next (p := p) b.small b.slope start
    (increment b h s (l x (center (positive n).le x)))
    (fun z f t g => slope b h s f g (l z f) (l t g))
  exact ⟨y,⟨p y,l y (mem.mpr (d.trans (fits (by linarith only [b.small]) n))),v⟩,d⟩

end Dipolar.StripStep
