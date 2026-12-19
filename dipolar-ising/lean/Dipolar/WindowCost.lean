module

public import Dipolar.SpinTable

/-!
# Enlarging a detection window without losing the energy estimate

A weak tail sees defects of a fixed small window. The finite part of the
Hamiltonian can require a much larger window. Only after the tail is fixed
do we pay the area factor relating the two defect counts.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.CellLabels Dipolar.SpinWindow
open Dipolar.GridPath Dipolar.PeriodizeChange Dipolar.CellScore Dipolar.SpinTable
open Dipolar.OuterTile Dipolar.BoundaryBudget
open scoped Classical

namespace Dipolar.WindowCost

variable {k n : ℕ} {L : Config → Prop} {i : Site} {x : Config}

theorem reads_iff (u : OrbitMixtures.Closed L) (r : reads L n) :
    regular (model r) (lift n x) i ↔ i ∉ sites L (square n) x := by
  change _ ↔ ¬ ∀ q, L q → ∃ a ∈ square n, shift i x a ≠ q a
  push Not
  constructor
  · rintro ⟨q,h⟩
    exact ⟨_,u _ q.2 i,fun a b => congrFun h ⟨a,b⟩⟩
  · rintro ⟨q,h,e⟩
    refine ⟨⟨_,u _ h (-i)⟩,?_⟩
    funext a
    simpa only [model,lift,shift_apply,add_neg_cancel_right] using e _ a.2

def core (L : Config → Prop) (k : ℕ) (x : Config) (D : Finset Site) :=
  D.filter fun i => i ∈ sites L (square k) x

theorem large_bad (u : OrbitMixtures.Closed L) (r : reads L k)
    (h : i ∈ sites L (square n) x) :
    ∃ a ∈ square n, a+i ∈ sites L (square k) x := by
  by_contra! b
  obtain ⟨q,g⟩ := (reads_iff u r).mpr (show i ∉ sites L (square k) x by
    simpa only [zero_add] using b 0 (center n))
  have d (a : Site) (v : a ∈ square n) : lift k x (a+i) = (model r).pure q (a+i) := by
    refine Link.spread (connected n _ (center n) _ v)
      (Q := fun j => lift k x (j+i) = (model r).pure q (j+i))
      (by simpa only [zero_add]) ?_
    intro j l _ y w z
    obtain ⟨p,t⟩ := (reads_iff u r).mpr (b l y)
    have c : GridPotential.close (j+i) (l+i) := by
      simpa only [GridPotential.close,add_sub_add_right_eq_sub] using w
    have a := legal_lift r x _ _ c
    rw [z,t] at a
    rw [t,(model r).agree q p _ _ c a]
  obtain ⟨a,v,w⟩ := h (shift i q.val) (u _ q.property i)
  apply w
  simpa only [model,lift,shift_apply,zero_add] using congrFun (d a v) ⟨0,center k⟩

theorem exact_core (u : OrbitMixtures.Closed L) (r : reads L n)
    {q : {x // L x}} {D : Finset Site} (z : base (model r) (lift n x) q D)
    (h : k ≤ n) : (↑(core L k x D) : Set Site) = sites L (square k) x := by
  ext i
  refine ⟨fun b => (mem_filter.mp b).2,fun b => mem_filter.mpr ⟨?_,b⟩⟩
  by_contra e
  obtain ⟨a,t,g⟩ := b _ (u _ q.2 i)
  exact g (congrFun (z i e) ⟨a,increase h t⟩)

theorem size (u : OrbitMixtures.Closed L) (r : reads L k) (s : reads L n)
    {q : {x // L x}} {D S : Finset Site} (z : base (model s) (lift n x) q D)
    (b : support (model s) (lift n x) S) (h : k ≤ n) :
    S.card ≤ (core L k x D).card * (square n).card := by
  let F := core L k x D ×ˢ square n
  have l : S ⊆ F.image (fun a => a.1-a.2) := by
    intro i v
    have t : i ∈ sites L (square n) x := by
      by_contra w
      exact (b i |>.mp v) ((reads_iff u s).mpr w)
    obtain ⟨a,j,y⟩ := large_bad u r t
    rw [← exact_core u s z h] at y
    exact mem_image.mpr ⟨(a+i,a),mem_product.mpr ⟨y,j⟩,add_sub_cancel_left ..⟩
  exact (card_le_card l).trans (card_image_le.trans (card_product ..).le)

variable {W : Type} [Zero W] {s : reads L n} {J β c B : ℝ} {v w : Site → ℝ} {m : W → ℝ}
variable {P : Weights (model s) W}

def localized (P : Weights (model s) W) (k : ℕ) :=
  ∀ x i, i ∉ sites L (square k) x → P.mark i (lift n x i) = 0

theorem field (a : CellChannels.Bounds P m v w) (l : localized P k)
    {D : Finset Site} {f : CellScore.Field W} (d : StaticField.allowed m v w D f) (x : Config) :
    ∑ i ∈ D, f i (P.mark i (lift n x i)) ≤ mass (v+w) * (core L k x D).card := by
  rw [← sum_subset (show core L k x D ⊆ D from filter_subset ..)
    (fun i g h => by rw [l x i (fun p => h (mem_filter.mpr ⟨g,p⟩)),(d i g).1])]
  have b := CellChannels.short a
  refine (sum_le_sum (s := core L k x D) (g := fun _ => mass (v+w)) (fun i e =>
    (le_abs_self _).trans ((StaticField.strength a.main b d i (mem_filter.mp e).1 _
      (a.norm i _)).trans (cap (together a.main b) ..)))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]

variable {R : Exponent}

def price (R : Exponent) (L : Config → Prop) (k : ℕ) (J c : ℝ) :=
  ∀ q, L q → ∀ D x, FiniteChange.Agrees D q x →
    c*((sites L (square k) x).ncard : ℝ) ≤ R.difference J D q x

theorem charge (u : OrbitMixtures.Closed L) (r : reads L k) (h : k ≤ n)
    (e : exactEnergy R P β J) (p : price R L k J c) (a : CellChannels.Bounds P m v w)
    (l : localized P k) (t : 0 ≤ β) (b : 0 ≤ B)
    (small : B*(square n).card + mass (v+w) ≤ β*c)
    {q : {x // L x}} {D S : Finset Site} (z : base (model s) (lift n x) q D)
    (d : support (model s) (lift n x) S) {f : CellScore.Field W} (g : StaticField.allowed m v w D f) :
    score P q (lift n x) D f ≤ -B*S.card := by
  have j := p q.val q.2 D x (SpinTable.exterior z)
  rw [← exact_core u s z h,Set.ncard_coe_finset] at j
  have i : (S.card:ℝ) ≤ (core L k x D).card * ((square n).card:ℝ) := by
    exact_mod_cast size u r s z d h
  rw [field_eq,e _ _ _ z]
  linarith only [field a l g x,mul_le_mul_of_nonneg_left j t,mul_le_mul_of_nonneg_left i b,
    mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) (core L k x D).card)]

theorem bare (u : OrbitMixtures.Closed L) (r : reads L k) (h : k ≤ n)
    (e : exactEnergy R P β J) (p : price R L k J c) (a : CellChannels.Bounds P m v w)
    (l : localized P k) (t : 0 ≤ β) (b : 0 ≤ B)
    (small : B*(square n).card + mass (v+w) ≤ β*c)
    {q : {x // L x}} {Q : Finset Site} {d : ℕ} (g : Tile (model s) q Q d)
    (y : BareShape.bare g) {f : CellScore.Field W} (j : StaticField.allowed m v w (OuterTile.box g) f) :
    score P q g.x (OuterTile.box g) f ≤ -B*g.S.card := by
  have z := g.valid.2.1
  have v : support (model s) g.x g.S := by rw [← show bad g = g.S from y]; exact mark g
  have o := recover g.valid.1
  rw [← o] at z v ⊢
  exact charge u r h e p a l t b small z v j

end Dipolar.WindowCost
