module

public import Dipolar.CoreFunctional
public import Dipolar.LabelSlope
public import Dipolar.MarkPair
public import Dipolar.WindowCost
public import Dipolar.PowerPatch
public import Dipolar.SpinMotion

/-!
# Two finite orbits with unequal exchange readings
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.TiledSquare
open Dipolar.PeriodizeChange Dipolar.SpinWindow Dipolar.LocalizedEnergy
open Dipolar.WindowCost
open Dipolar.MarkEnvelope (main short)
open Dipolar.BoundaryBudget (mass)
open Dipolar.SquareMotion (act)
open scoped Classical

/-- The two exchange readings are b and b + gap. The reference in each
class is used only when the gap is positive. -/
structure Dipolar.OrbitPair where
  R : Dipolar.Exponent
  J : ℝ
  b : ℝ
  gap : ℝ
  family : Config → Prop
  kind : {x // family x} → Bool
  rep : 0 < gap → Bool → {x // family x}
namespace Dipolar.OrbitPair

abbrev Label (A : OrbitPair) := {x // A.family x}

def current (A : OrbitPair) (β z : ℝ) := A.J + z / (β * A.gap)

structure Regular (A : OrbitPair) : Prop where
  sep : 0 < A.gap
  finite : {x | A.family x}.Finite
  closed : OrbitMixtures.Closed A.family
  symmetric : SpinMotion.symmetric A.family
  right : Function.RightInverse (A.rep sep) A.kind
  generates : ∀ q : A.Label, ∃ g, act g (A.rep sep (A.kind q)).val = q.val
  same : ∀ (q : A.Label) i, A.kind ⟨_,closed _ q.property i⟩ = A.kind q
  repeats : ∀ q, A.family q → Repeats q
  anti : ∀ q, A.family q → ∃ a : Site, ∀ i, spin (i+a) q = -spin i q
  signal : ∀ (q : A.Label) {n : ℕ}, tile n q.val = q.val →
    LabelSlope.slope (law n q.val) = A.b + A.gap * CellShift.flag (A.kind q)

/-- A finite-change lower bound, measured using one fixed local window. -/
def Peierls (A : OrbitPair) :=
  ∃ k : ℕ, reads A.family k ∧ ∃ κ : ℝ, 0 < κ ∧ price A.R A.family k A.J κ

structure Setup (A : OrbitPair) where
  data : A.Regular
  n : ℕ
  period : ∀ x, A.family x → tile n x = x
  k : ℕ
  small : reads A.family k
  stencil_in : stencil n ⊆ square k
  κ : ℝ
  cost : 0 < κ
  defect : price A.R A.family k A.J κ
  B : Finset Site
  tail : mass (main A.R n B + short A.R n B) < κ/2
  d : ℕ
  le : k ≤ d
  large : reads A.family d
  cell : CoreFunctional.window n B ⊆ square d

variable {A : OrbitPair}

theorem common (v : A.Regular) : ∃ n, ∀ x, A.family x → tile n x = x := by
  have h : ∀ x ∈ v.finite.toFinset, Repeats x :=
    fun x hx => v.repeats x (v.finite.mem_toFinset.mp hx)
  obtain ⟨p,u,r⟩ := NeutralStencil.batch _ h
  exact ⟨p-1,fun x hx => r _ (by rw [Nat.sub_add_cancel u]) x (v.finite.mem_toFinset.mpr hx)⟩

theorem enlarged (v : A.Regular) {k : ℕ} {κ : ℝ} (r : reads A.family k)
    (p : 0 < κ) (e : price A.R A.family k A.J κ) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ price A.R A.family n A.J c := by
  have u : (0:ℝ) < (square n).card := by exact_mod_cast card_pos.mpr ⟨_,center n⟩
  refine ⟨κ / (square n).card,div_pos p u,fun x hx D y a => le_trans ?_ (e x hx D y a)⟩
  have f := PeriodizeChange.finite v.closed hx a (square k)
  let T := f.toFinset ×ˢ square n
  have w : sites A.family (square n) y ⊆
      (↑(T.image (fun b => b.1-b.2)) : Set Site) := by
    intro i t
    obtain ⟨b,j,g⟩ := large_bad v.closed r t
    exact mem_image.mpr ⟨(b+i,b),mem_product.mpr ⟨f.mem_toFinset.mpr g,j⟩,add_sub_cancel_left ..⟩
  have h := Set.ncard_le_ncard w (finite_toSet _)
  rw [Set.ncard_coe_finset] at h
  have m := h.trans (card_image_le.trans (card_product ..).le)
  rw [← f.coe_toFinset,Set.ncard_coe_finset]
  rw [div_mul_eq_mul_div,div_le_iff₀ u,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast m) p.le

theorem setup (v : A.Regular) (r : A.Peierls) : Nonempty A.Setup := by
  obtain ⟨n,s⟩ := common v
  obtain ⟨a,f⟩ := SpinWindow.eventually v.finite v.closed
  obtain ⟨i,u⟩ := large (stencil n)
  let k := max i a
  obtain ⟨_,o,_,p,t⟩ := r
  obtain ⟨κ,b,g⟩ := enlarged v o p t k
  obtain ⟨B,w⟩ := MarkEnvelope.cutoff A.R n (half_pos b)
  obtain ⟨l,y⟩ := large (CoreFunctional.window n B)
  let d := max l k
  have j : a ≤ k := le_max_right ..
  have q : k ≤ d := le_max_right ..
  exact ⟨⟨v,n,s,k,f k j,u.trans (increase (le_max_left ..)),κ,b,g,B,w B (Subset.refl _),
    d,q,f d (j.trans q),y.trans (increase (le_max_left ..))⟩⟩

variable (c : A.Setup)

theorem lower (x : A.Label) (y : Config) (m : ℕ) :
    A.R.bulk (pair (law c.n x.val)) A.J ≤ A.R.bulk (pair (law m y)) A.J := by
  refine PowerPatch.minimum A.R A.J (invariant _ _) (invariant _ _) ?_
  have h := (PeriodicEnergy.invariant_support c.n x.val c.data.closed).mpr
    (show A.family (tile c.n x.val) by rw [c.period _ x.property]; exact x.property)
  filter_upwards [h] with z w
  exact fun F u v => (mul_nonneg c.cost.le (Nat.cast_nonneg _)).trans (c.defect z w F u v)

def origin := A.R.bulk (pair (law c.n (A.rep c.data.sep false).val)) A.J

theorem tied (q : A.Label) : A.R.bulk (pair (law c.n q.val)) A.J = origin c :=
  le_antisymm (lower c q _ _) (lower c (A.rep c.data.sep false) _ _)

theorem neutral (x : Config) (v : A.family x) :
    DefectChannels.clean (SpectralLaw.box c.n) (c.n+1) x := by
  have hx := c.period x v
  obtain ⟨a,w⟩ := c.data.anti x v
  have u := NeutralStencil.translates hx a
  simp only [show ∀ i : Site, spin (a+i) x = -spin i x from fun i =>
    (congrArg (fun z => spin z x) (add_comm a i)).trans (w i),sum_neg_distrib] at u
  intro i
  refine ⟨?_,fun _ e => NeutralStencil.plain hx e i⟩
  rw [FilteredPairs.mean,NeutralStencil.translates hx,
    show (∑ b ∈ SpectralLaw.box c.n, spin b x) = 0 by linarith,zero_div]

end Dipolar.OrbitPair
