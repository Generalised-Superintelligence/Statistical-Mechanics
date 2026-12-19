module

public import Continuum.ShiftedBand
public import Continuum.ProductCost

/-!
# An arbitrary modulation costs at most a linear number of unit shifts
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.FourierTrace Continuum.FourierRows Continuum.FermiSpectrum
open Continuum.GramSeries (quad)
open Continuum.PhaseModulation
open Continuum.PositiveTrace (Spectrum)
open Continuum.RenyiTrace
open Continuum.CutTrace (Represents)
open Continuum.RankBound (Cost)
open Continuum.PhaseDefect (comm)
open Continuum.MixedReduction (Functional)
open Continuum.OrthogonalJoin (embed)
open scoped Pointwise
open Continuum.Band (Window Dom kernel move diff data)
open Continuum.Mixer (UnitaryMap)
open Continuum.ShiftedBand (mode Shell)
open Metric
namespace Continuum.UnitShell

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (D Γ U : Window E) (a : E)

theorem plus (b : E) : mode D (a+b) = mode D a ∘L mode D b := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [action (a+b) f,action a (shift b f),action b f] with p h j l
  change shift (a+b) f p = shift a (shift b f) p
  rw [h,j,l,phase,inner_add_left,neg_add,Complex.ofReal_add,add_mul,Complex.exp_add,mul_assoc]
  rfl

theorem times (n : ℕ) : mode D (n • a) = mode D a ^ n := by
  induction n with
  | zero =>
    rw [zero_smul,pow_zero]
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [action (0:E) f] with p h
    change shift 0 f p = f p
    rw [h,phase,inner_zero_left,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
  | succ n ih =>
    rw [succ_nsmul,plus,ih,pow_succ]
    rfl

theorem concatenate {K : Dom D →L[ℂ] Dom D} {q M : ℝ}
    (p : ∀ v : E, ‖v‖ ≤ 1 → Cost (comm (mode D v) K) q M) :
    Cost (comm (mode D a) K) q ((1+‖a‖)*M) := by
  let n := ⌊‖a‖⌋₊ + 1
  have j : (n:ℝ) = ↑⌊‖a‖⌋₊ + (1:ℝ) := by simp [n]
  have l : ‖a‖ < n := by rw [j]; exact Nat.lt_floor_add_one _
  have z : 0 < (n:ℝ) := lt_of_le_of_lt (norm_nonneg a) l
  let b := (n:ℝ)⁻¹ • a
  have t : ‖b‖ ≤ 1 := by
    unfold b
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ z,mul_one]
    exact l.le
  have e : n • b = a := by
    unfold b
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ z.ne']
  have v := ProductCost.times (PhaseModulation.bound _ _) (p b t) n
  rw [← times,e] at v
  refine RankBound.mono v (mul_le_mul_of_nonneg_right ?_ (RankBound.nonneg (p b t)))
  rw [j,add_comm 1]
  exact add_le_add_left (Nat.floor_le (norm_nonneg _)) _

omit [FiniteDimensional ℝ E] in
theorem crosses {a x : E} (h : ‖a‖ ≤ 1) (p : x ∈ Shell Γ a) :
    ∃ y ∈ frontier Γ.region, dist x y ≤ 1 := by
  let B := closedBall x 1
  have b : x ∈ B := mem_closedBall_self zero_le_one
  have c : x-a ∈ B := by
    unfold B
    rw [mem_closedBall,dist_eq_norm,show x-a-x = -a by abel,norm_neg]
    exact h
  have m : B ⊆ closure Γ.region ∪ closure Γ.regionᶜ := by
    intro y _
    exact (em (y ∈ Γ.region)).elim (fun v => Or.inl (subset_closure v))
      (fun v => Or.inr (subset_closure v))
  have t : (B ∩ closure Γ.region).Nonempty ∧ (B ∩ closure Γ.regionᶜ).Nonempty := by
    rcases p with ⟨k,l⟩|⟨k,l⟩
    · exact ⟨⟨x,b,subset_closure k⟩,⟨x-a,c,subset_closure l⟩⟩
    exact ⟨⟨x-a,c,subset_closure k⟩,⟨x,b,subset_closure l⟩⟩
  obtain ⟨y,f,g⟩ := isPreconnected_closed_iff.mp (convex_closedBall x 1).isPreconnected
    _ _ isClosed_closure isClosed_closure m t.1 t.2
  rw [← frontier_eq_closure_inter_closure] at g
  exact ⟨y,g,by rw [dist_comm]; exact f⟩

def tile (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] : Window E :=
  ⟨closedBall 0 2,measurableSet_closedBall,isBounded_closedBall⟩

def weight (q : ℝ) := 2 * Band.trace (tile E) D (fun x => x^q)

variable {ι : Type*} [Fintype ι] {v : ι → E} {q : ℝ}

theorem weight_nonneg : 0 ≤ weight D q := by
  refine mul_nonneg (by norm_num) (tsum_nonneg fun i => ?_)
  exact Real.rpow_nonneg ((data (tile E) D).interval i).1 q

theorem bound (p : 0 < q) (t : q < 1) (h : ∀ y ∈ frontier Γ.region, ∃ i, dist y (v i) ≤ 1) :
    Cost (comm (mode D a) (kernel D Γ)) q ((1+‖a‖)*(Fintype.card ι*weight D q)) := by
  refine concatenate D a fun w j => ?_
  have eq : (Fintype.card ι:ℝ)*weight D q =
      2*(Fintype.card ι * Band.trace (tile E) D (fun x => x^q)) := by
    unfold weight
    ring
  rw [eq]
  apply ShiftedBand.bound D Γ (tile E) w p t (v := v)
  intro x hx
  obtain ⟨y,f,g⟩ := crosses Γ j hx
  obtain ⟨i,u⟩ := h y f
  refine ⟨i,?_⟩
  change x-v i ∈ closedBall 0 2
  rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
  exact (dist_triangle x y (v i)).trans (by linarith)

end Continuum.UnitShell
