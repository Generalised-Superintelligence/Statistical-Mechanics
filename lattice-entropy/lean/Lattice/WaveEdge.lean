module

public import Lattice.WaveBare

/-!
# Boundary rows and remote contributions in a single cutoff estimate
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
open Continuum.SquareFTC (unit)
open Lattice.TiltProbes (Edge)
open Lattice.FlowSpatial (cut)
namespace Lattice.WaveEdge

universe v
variable {d : Type v} [Fintype d] {A B J : Operator (Grid d)}
    {w v : Grid d → ℝ} {F G : UnitAddTorus d → ℂ}
    {g s : UnitAddTorus d → ℝ} {T τ : ℝ}
variable {a b L : ℝ} {S E : Finset (Grid d)} {M : Operator (Grid d)} {m : Grid d → ℝ}

def rowCost (L : ℝ) (F : UnitAddTorus d → ℂ) := size F * (L * first F)

omit [Fintype d] in
private theorem adjoint_mul (A B : Operator (Grid d)) : adjoint (A*B) = adjoint B * adjoint A :=
  adjoint_comp _ _

theorem skew (hs : Occupation s) (u : Acts A w) :
    adjoint (bracket A (op hs)) = -bracket A (op hs) := by
  rw [bracket,map_sub,adjoint_mul,adjoint_mul, SiteDiagonal.star u,
    LatticeFourier.selfAdjoint hs,neg_sub]

theorem selected (hs : Occupation s) (h : Modulus s T L) (f : Plan w F) (u : Acts A w)
    (hm : Acts M m) (cm : ∀ i, m i ∈ unit) (support : ∀ i, i ∉ S → m i=0)
    (ha : 0 ≤ a) (cap : S.card * rowCost L F ≤ a^2) :
    Edge M (bracket A (op hs)) a := by
  let C := bracket A (op hs)
  have t : Bound (C*M) a := by
    apply WaveKernel.of_sites ha
    intro W
    have eq : ∑ i ∈ W, ‖(C*M) (point i)‖^2 = ∑ i ∈ W ∩ S, ‖(C*M) (point i)‖^2 := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro i hi e
      have x : M (point i) = (m i:ℂ) • point i := SiteDiagonal.on_point hm i
      have g : i ∉ S := fun j => e (Finset.mem_inter.mpr ⟨hi,j⟩)
      change ‖C (M (point i))‖^2 = _
      rw [x,support i g];simp
    rw [eq]
    refine le_trans ?_ cap
    calc
      _ ≤ ∑ i ∈ W ∩ S, rowCost L F := by
        apply Finset.sum_le_sum
        intro i _
        have x : M (point i) = (m i:ℂ) • point i := SiteDiagonal.on_point hm i
        change ‖C (M (point i))‖^2 ≤ _
        rw [x,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cm i).1]
        exact (pow_le_pow_left₀ (mul_nonneg (cm i).1 (norm_nonneg _))
          (mul_le_of_le_one_left (norm_nonneg _) (cm i).2) _).trans
            (WaveBare.local_bound hs h f u i)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
          (show W ∩ S ⊆ S from Finset.inter_subset_right)))
          ((sq_nonneg _).trans (WaveBare.local_bound hs h f u 0))
  refine ⟨?_,t⟩
  have q := HilbertToll.neg (HilbertToll.dual t)
  rw [adjoint_mul,SiteDiagonal.star hm,show adjoint C= -C from skew hs u,mul_neg,neg_neg] at q
  exact q

omit [Fintype d] in
theorem remote {P N : Operator (Grid d)} (on : A*B=A) (off : B*N=0) :
    bracket A P * N = A * bracket B P * N := by
  have x : A*N=0 := by rw [← on,mul_assoc,off,mul_zero]
  rw [bracket,bracket,sub_mul,mul_assoc P A N,x,mul_zero,sub_zero,mul_sub,sub_mul,
    ← mul_assoc A B P,on,mul_assoc A (P*B),mul_assoc P B,off,mul_zero,mul_zero,sub_zero]

theorem combine (hs : Occupation s) (h : Modulus s T L)
    (f : Plan w F) (u : Acts A w) (cw : ∀ i, w i ∈ unit) (sw : ∀ i, i ∉ S → w i=0)
    (q : Plan v G) (j : Acts B v) (on : ∀ i, w i ≠ 0 → v i=1)
    (hm : Acts M m) (cm : ∀ i, m i ∈ unit)
    (off : ∀ i, i ∉ E → m i ≠ 0 → v i=0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (near : E.card * rowCost L F ≤ a^2)
    (far : S.card * rowCost L G ≤ b^2) :
    Edge M (bracket A (op hs)) (a+b) := by
  let N := M-cut E*M
  let n (i : Grid d) := m i-TiltInputs.tag E i*m i
  have cn : Acts N n := SiteDiagonal.sub hm (SiteDiagonal.mul (TiltInputs.tagged E) hm)
  have ns : ∀ i, n i ∈ unit := by
    intro i
    by_cases e : i ∈ E
    · simp [n,TiltInputs.tag,e,unit]
    · simpa [n,TiltInputs.tag,e] using cm i
  have z : B*N=0 := by
    apply SiteDiagonal.zero (SiteDiagonal.mul j cn)
    intro i
    by_cases e : i ∈ E
    · simp [n,TiltInputs.tag,e]
    by_cases g : m i=0
    · simp [n,g]
    rw [off i e g,zero_mul]
  have y : A*B=A := by
    apply SiteDiagonal.eq (SiteDiagonal.mul u j) u
    intro i
    by_cases g : w i=0
    · rw [g,zero_mul]
    rw [on i g,mul_one]
  have r := (selected hs h f u (TiltInputs.tagged E)
    (fun i => by unfold TiltInputs.tag;split <;> simp [unit])
    (fun i e => by simp [TiltInputs.tag,e]) ha near).2
  have t := (selected hs h q j u cw sw hb far).1
  have r' := HilbertToll.right r (TiltInputs.contraction cm hm)
  have t' := HilbertToll.right t (TiltInputs.contraction ns cn)
  rw [one_mul,mul_assoc] at r'
  rw [one_mul,← remote y z] at t'
  have m' := HilbertToll.add r' t'
  rw [← mul_add,show cut E*M+N=M from add_sub_cancel _ _] at m'
  refine ⟨?_,m'⟩
  have d' := HilbertToll.neg (HilbertToll.dual m')
  rw [adjoint_mul,SiteDiagonal.star hm,skew hs u,mul_neg,neg_neg] at d'
  exact d'

#print axioms combine

end Lattice.WaveEdge
