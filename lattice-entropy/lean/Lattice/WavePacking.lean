module

public import Lattice.WaveDisjoint

/-!
# Integrated packing bound at an arbitrary spatial cutoff
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp ENNReal
open Lattice.Symbol Lattice.CropBox
open Lattice.WarmCut (Operator)
open Lattice.LatticeFourier (Torus Space op toTorus point)
open Lattice.HilbertToll (Bound)
open Continuum.FiniteKernel (Bounded pair energy)
open Lattice.WaveKernel (Represents)
open Lattice.SiteDiagonal (Acts)
open scoped Lattice.Angular
open Lattice.WavePacket (Plan)
open Lattice.WavePhase (phase slope)
open Lattice.WaveInteraction (err)
open Lattice.TiltAlgebra (bracket)
open Lattice.TiltTransfer (Orbit)
open scoped Lattice.WaveGenerator
open Lattice.WaveGenerator (kernel delta)
open Lattice.WaveAverage (int)
open Lattice.WaveMoments (mass size first second Mixed)
open Lattice.LevelCooling (tail tail_range)
open Lattice.FlowLogistic (p)
open Lattice.WaveThermal (Modulus step Profile)
open Lattice.WaveCone (Transverse near)
open scoped ContDiff
open Lattice.WaveDisjoint (residual envelope penalty)
namespace Lattice.WavePacking

universe v
variable {d : Type v} [Fintype d] {A B J : Operator (Grid d)}
    {w v : Grid d → ℝ} {F G : UnitAddTorus d → ℂ}
    {g s : UnitAddTorus d → ℝ} {T τ : ℝ}
variable {x y : UnitAddTorus d} {ρ K a U : ℝ} {N : ℕ}

def ShiftBound (F : UnitAddTorus d → ℂ) (R U : ℝ) : Prop :=
  ∀ r, ‖r‖ ≤ R → (∫ t, ‖F (t-r)-F t‖^2) ≤ U

def budget (F : UnitAddTorus d → ℂ) (ρ : ℝ) (N : ℕ) (U : ℝ) :=
  2*mass F / N + (2*U+second F/ρ^2)

theorem budget_pos (F : UnitAddTorus d → ℂ) (ρ : ℝ) (N : ℕ) (hu : 0 ≤ U) :
    0 ≤ budget F ρ N U := by
  have m : 0 ≤ mass F := integral_nonneg fun _ => sq_nonneg _
  have s : 0 ≤ second F := integral_nonneg fun _ => sq_nonneg _
  unfold budget;positivity

omit [Fintype d] in
theorem continuous_row (hT : 0 < T) (ht : 0 < τ) (cg : Continuous g)
    (cf : Continuous F) (x : UnitAddTorus d) : Continuous (residual g F T τ x) := by
  have cp := FlowLogistic.p_continuous
  have c := WavePhase.continuous hT ht
  unfold WaveDisjoint.residual err WaveInteraction.cost FlowLogistic.interaction
  fun_prop

theorem charge (cf : Continuous F) {R : ℝ} (b : ShiftBound F R U) (ρ : ℝ)
    (r : UnitAddTorus d) (hr : ‖r‖ ≤ R) :
    (∫ t, penalty ρ F t r) ≤ 2*U+second F/ρ^2 := by
  unfold penalty second
  rw [integral_add (int (by fun_prop)) (int (by fun_prop)), integral_const_mul,integral_div,
    integral_sub_right_eq_self (fun z => (‖F z‖*‖z‖)^2) r]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (b r hr) (by norm_num)) _

theorem packed (hT : 0 < T) (ht : 0 < τ) (cg : Continuous g) (h : Transverse g ρ)
    (cf : Continuous F) (hn : 0 < N) (hs : WaveCone.span ρ τ N ≤ ρ)
    (b : ShiftBound F (WaveCone.span ρ τ N) U) (hx : |g x| ≤ ρ) :
    energy volume (residual g F T τ) x ≤ envelope g T τ x * budget F ρ N U := by
  obtain ⟨v,hv,uniq⟩ := WaveCone.pack h ht N hs x hx
  have c := continuous_row hT ht cg cf x
  let S := Finset.range N
  have il (j : ℕ) : Integrable (fun y => ‖residual g F T τ x (y+v j)‖^2) :=
    int (by fun_prop)
  have ir (j : ℕ) : Integrable (fun t => penalty ρ F t (v j)) :=
    int (by unfold penalty;fun_prop)
  have ell : (∫ y, ∑ j ∈ S, ‖residual g F T τ x (y+v j)‖^2) =
      N * energy volume (residual g F T τ) x := by
    rw [integral_finsetSum S (fun j _ => il j)]
    simp_rw [integral_add_right_eq_self (fun z => ‖residual g F T τ x z‖^2)]
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range];rfl
  have ps : 0 ≤ envelope g T τ x := by unfold envelope;positivity
  let R (t : UnitAddTorus d) := 2*‖F t‖^2 + ∑ j ∈ S, penalty ρ F t (v j)
  have rr : (∫ y, envelope g T τ x * R (x-y)) ≤
      envelope g T τ x * (2*mass F + N*(2*U+second F/ρ^2)) := by
    rw [integral_const_mul,integral_sub_left_eq_self R volume x]
    apply mul_le_mul_of_nonneg_left _ ps
    unfold R
    rw [integral_add (int (by fun_prop)) (integrable_finsetSum S (fun j _ => ir j)),
      integral_const_mul,integral_finsetSum S (fun j _ => ir j)]
    apply add_le_add_right
    refine (Finset.sum_le_sum (s:=S) (fun j hj =>
      charge cf b ρ (v j) (hv j (Finset.mem_range.mp hj)))).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
  have r : Continuous R := by unfold R penalty;fun_prop
  have q := integral_mono (integrable_finsetSum S (fun j _ => il j))
    (int (by fun_prop : Continuous (fun y => envelope g T τ x * R (x-y))))
    (fun y => WaveDisjoint.combine hT ht h.pos (uniq y) F)
  rw [ell] at q
  have pos : (0:ℝ) < N := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ pos
  refine (q.trans rr).trans_eq ?_
  unfold budget
  field_simp

#print axioms packed

theorem remote (hT : 0 < T) (ht : 0 < τ) (hρ : 0 < ρ)
    (cf : Continuous F) (hx : ρ ≤ |g x|) :
    energy volume (residual g F T τ) x ≤ 9*((T+τ)/ρ)^2 * mass F := by
  have e : tail (T+τ) (g x) ≤ (T+τ)/ρ := by
    rw [div_eq_inv_mul]
    apply LevelCooling.tail_le (by positivity)
    rwa [← div_eq_inv_mul,one_le_div hρ]
  unfold energy mass
  rw [← integral_sub_left_eq_self (fun z => ‖F z‖^2) volume x,← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (int (by fun_prop))
  filter_upwards with y
  refine (WaveDisjoint.cutoff hT ht g F x y).trans ?_
  unfold envelope
  have : 0 ≤ tail (T+τ) (g x) := (tail_range (by positivity) _).1
  gcongr

def total (F : UnitAddTorus d → ℂ) (K ρ T τ : ℝ) (N : ℕ) (U : ℝ) :=
  9 * (K*(T+τ)) * budget F ρ N U + 9*((T+τ)/ρ)^2 * mass F

theorem integrated (hT : 0 < T) (ht : 0 < τ) (k : Profile g K) (h : Transverse g ρ)
    (cf : Continuous F) (hn : 0 < N) (hs : WaveCone.span ρ τ N ≤ ρ)
    (hu : 0 ≤ U) (b : ShiftBound F (WaveCone.span ρ τ N) U) :
    (∫ x, energy volume (residual g F T τ) x) ≤ total F K ρ T τ N U := by
  have cg := k.cont
  have hb := budget_pos F ρ N hu
  have hm : 0 ≤ mass F := integral_nonneg (fun _ => sq_nonneg _)
  let a := fun x => 9 * tail (T+τ) (g x) * budget F ρ N U
  let m := 9*((T+τ)/ρ)^2 * mass F
  have ca : Continuous a := by unfold a tail;fun_prop
  have p : ∀ x, energy volume (residual g F T τ) x ≤ a x + m := by
    intro x
    have t := tail_range (show 0 < T+τ by positivity) (g x)
    rcases le_total |g x| ρ with hx|hx
    · refine le_add_of_le_of_nonneg ((packed hT ht cg h cf hn hs b hx).trans ?_)
        (by unfold m;positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_of_le_one t.1 t.2 (by norm_num : (2:ℕ) ≠ 0)) (by norm_num : (0:ℝ) ≤ 9)) hb
    · exact le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (by norm_num) t.1) hb)
        (remote hT ht h.pos cf hx)
  refine (integral_mono_of_nonneg
    (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)
    ((int ca).add (integrable_const m)) (ae_of_all _ p)).trans ?_
  change (∫ x, a x + m) ≤ _
  rw [integral_add (int ca) (integrable_const m)]
  simp only [a,integral_mul_const,integral_const_mul,integral_const,probReal_univ,
    one_smul,total]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (k.regular (T+τ) (by positivity)) (by norm_num : (0:ℝ) ≤ 9)) hb) m

theorem defect (hs : Occupation s) (eq : ∀ x, s x = p (g x/T))
    (f : Plan w F) (u : Acts A w) (j : Represents J (kernel T τ g F))
    (hT : 0 < T) (ht : 0 < τ) (k : Profile g K) (h : Transverse g ρ)
    (hn : 0 < N) (sz : WaveCone.span ρ τ N ≤ ρ)
    (hu : 0 ≤ U) (b : ShiftBound F (WaveCone.span ρ τ N) U)
    (ha : 0 ≤ a) (c : total F K ρ T τ N U ≤ a^2) :
    Bound (FlowConjugate.defect A J (op hs)) a :=
  WaveKernel.bound (WaveGenerator.defect hs eq f u j) ha
    ((integrated hT ht k h (WavePacket.smooth f) hn sz hu b).trans c)

#print axioms defect

end Lattice.WavePacking
