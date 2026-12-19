module

public import Dipolar.TwoOrbits

/-!
# Period cells and spatial orbits in the hypotheses of Theorem 1
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.TiledSquare
open Dipolar.SquareMotion Dipolar.SpinTable Dipolar.TwoOrbits
open scoped Classical
namespace Dipolar.OrbitInput

variable {m n : ℕ} {x : Config} {O : OrbitPair}

/-- Average of the two forward bond readings in one square period cell. -/
def bonds (n : ℕ) (x : Config) :=
  (∑ i ∈ SpectralLaw.box n, spin i x * (spin (i+(1,0)) x + spin (i+(0,1)) x)) / area n

theorem forward (p : tile n x = x) :
    bonds n x = LabelSlope.slope (law n x) := by
  rw [bonds, LabelSlope.slope, pair_eq, pair_eq, p, ← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by rw [mul_add, add_comm i (1,0), add_comm i (0,1)]

theorem independent (p : tile n x = x) (r : tile m x = x) :
    LabelSlope.slope (law m x) = bonds n x := by
  have e (a : Thermal.SquareSignal.Plane) :
      Thermal.LocalSignal.read (n+1) (Thermal.Patterns.move (state x) a) = bonds n x := by
    rw [forward p, ← OrbitSignal.mean p]
    have t := Thermal.CellAverage.shift (Nat.succ_pos n)
      (Thermal.Periodic.repeats_signal (OrbitSignal.repeats p)) a
    simpa only [Thermal.LocalSignal.read, funext (Thermal.CellAverage.signal_move (state x) a)] using t
  rw [← LabelSlope.mean (invariant m x) (n+1) (Nat.succ_pos n), integrate]
  simp only [r, LabelSlope.moved, e, sum_const, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (area_pos m).ne'

theorem multiples (p : tile n x = x) : PeriodizeChange.Repeats x := by
  refine ⟨n+1, Nat.succ_pos n, fun m d => ?_⟩
  have u : (n:ℤ)+1 ∣ (m:ℤ)+1 := by exact_mod_cast d
  have w (i : Site) : wrap n (wrap m i) = wrap n i :=
    Prod.ext (Int.emod_emod_of_dvd _ u) (Int.emod_emod_of_dvd _ u)
  have e (i : Site) : x (wrap n i) = x i := congrFun p i
  funext i
  change x (wrap m i) = x i
  rw [← e (wrap m i), w, e]

/-- Only spatial closure is requested. Spin reversal follows from
an antiperiod. Each signal can be read on any single period cell. -/
structure Conditions (O : OrbitPair) : Prop where
  sep : 0 < O.gap
  finite : {x | O.family x}.Finite
  right : Function.RightInverse (O.rep sep) O.kind
  spatial : ∀ (q : O.Label) g, g.flip = false →
    ∃ r : O.Label, r.val = act g q.val ∧ O.kind r = O.kind q
  generates : ∀ q : O.Label, ∃ g, g.flip = false ∧ act g (O.rep sep (O.kind q)).val = q.val
  anti : ∀ q, O.family q → ∃ a : Site, ∀ i, spin (i+a) q = -spin i q
  period : ∀ q : O.Label, ∃ n, tile n q.val = q.val ∧
    bonds n q.val = O.b + O.gap * CellShift.flag (O.kind q)

theorem translation (a : Site) (q : Config) :
    act ⟨false,-a,false,false,false⟩ q = shift a q := by
  let g : Motion := ⟨false,-a,false,false,false⟩
  funext i
  obtain ⟨j,rfl⟩ := (mapSite g).surjective i
  change act g q (mapSite g j) = q (mapSite g j + a)
  rw [undo, show mapSite g j = j + -a from rfl, neg_add_cancel_right]
  rfl

variable (v : Conditions O)
include v

theorem moved (q : O.Label) (a : Site) :
    ∃ r : O.Label, r.val = shift a q.val ∧ O.kind r = O.kind q := by
  simpa only [translation] using v.spatial q ⟨false,-a,false,false,false⟩ rfl

theorem closed : OrbitMixtures.Closed O.family := by
  intro q u a
  obtain ⟨r,e,_⟩ := moved v ⟨q,u⟩ a
  exact e ▸ r.property

theorem symmetric : SpinMotion.symmetric O.family := by
  rintro ⟨b,i,k,u⟩ q h
  obtain ⟨r,e,_⟩ := v.spatial ⟨q,h⟩ ⟨b,i,false,u⟩ rfl
  cases k
  · exact e ▸ r.property
  obtain ⟨a,t⟩ := v.anti _ r.property
  have eq : act ⟨b,i,true,u⟩ q = shift a r.val := by
    funext j
    have y : (!r.val j) = r.val (j+a) := by
      have z := t j
      unfold spin at z
      cases f : r.val j <;> cases g : r.val (j+a) <;> first | rfl | norm_num [f,g] at z
    change _ = r.val (j+a)
    rw [← y,e]
    rfl
  rw [eq]
  exact closed v _ r.property a

theorem regular : O.Regular where
  sep := v.sep
  finite := v.finite
  closed := closed v
  symmetric := symmetric v
  right := v.right
  generates q := by obtain ⟨g,_,e⟩ := v.generates q; exact ⟨g,e⟩
  same q i := by
    obtain ⟨r,e,s⟩ := moved v q i
    exact (congrArg O.kind (Subtype.ext e.symm)).trans s
  repeats q h := by obtain ⟨n,p,_⟩ := v.period ⟨q,h⟩; exact multiples p
  anti := v.anti
  signal q _ p := by obtain ⟨n,r,e⟩ := v.period q; exact (independent r p).trans e

theorem theorem_one (p : O.Peierls) : ∃ a B J f, Curve O a B J f :=
  TwoOrbits.theorem_one (regular v) p

end Dipolar.OrbitInput
