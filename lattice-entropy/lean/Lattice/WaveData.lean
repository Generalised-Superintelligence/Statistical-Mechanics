module

public import Lattice.WaveFrequency
public import Lattice.WaveEdge

/-!
# Finite profiles and scalar sufficient conditions for the separated response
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
open Lattice.WavePacket (On)
open Lattice.WaveCone (Transverse)
open Lattice.TiltInputs (Separator Smoothed Estimate Transfer)
open Lattice.WaveEdge (rowCost)
namespace Lattice.WaveData

universe v

variable {d : Type v} [Fintype d] {s g : UnitAddTorus d → ℝ} {K ρ T τ r a b z R : ℝ}
    {X Y : Finset (Grid d)} {w : Grid d → ℝ} {N : ℕ}

structure Cut (X Y : Finset (Grid d)) where
  χ : Grid d → ℝ
  S : Finset (Grid d)
  F : UnitAddTorus d → ℂ
  sep : Separator X Y χ
  packet : On S χ F

/-- The edge mask is allowed to be one at infinity. Only its complement
needs a finite Fourier series. The larger cutoff θ handles this region. -/
structure Approx (q : Cut X Y) (w : Grid d → ℝ) (z : ℝ) where
  f : Grid d → ℝ
  u : Grid d → ℝ
  v : Grid d → ℝ
  m : Grid d → ℝ
  θ : Grid d → ℝ
  H : Finset (Grid d)
  E : Finset (Grid d)
  F : UnitAddTorus d → ℂ
  U : UnitAddTorus d → ℂ
  V : UnitAddTorus d → ℂ
  M : UnitAddTorus d → ℂ
  G : UnitAddTorus d → ℂ
  data : Smoothed X Y w f u v m z
  tilt : On H f F
  left : Plan u U
  right : Plan v V
  edge : Plan (fun i => 1-m i) M
  far : Plan θ G
  range : ∀ i, θ i ∈ unit
  on : ∀ i, q.χ i ≠ 0 → θ i=1
  off : ∀ i, i ∉ E → m i ≠ 0 → θ i=0

def scale (K : ℝ) := 72*K^3

def motion (d : Type v) [Fintype d] (R ρ τ : ℝ) (N : ℕ) (F : UnitAddTorus d → ℂ) :=
  (8*Fintype.card d * R * WaveCone.span ρ τ N)^2 * mass F

def toll (T τ K : ℝ) (F G : UnitAddTorus d → ℂ) :=
  (WavePhase.slope T τ*K*first G)^2 * second F

structure Bounds {q : Cut X Y} (f : Approx q w z) (K ρ T τ R : ℝ) (N : ℕ) (a : ℝ) : Prop where
  pos : 0 < τ
  count : 0 < N
  small : WaveCone.span ρ τ N ≤ ρ
  radius : 0 ≤ R
  cover : ∀ i ∈ f.H, ‖i‖ ≤ R
  near : f.E.card * rowCost (scale K) q.F ≤ (a/2)^2
  far : q.S.card * rowCost (scale K) f.G ≤ (a/2)^2
  residue : WavePacking.total f.F K ρ T τ N (motion d R ρ τ N f.F) ≤ a^2
  commute : ∀ G ∈ ({f.F,q.F,f.M,f.U,f.V} : Set (UnitAddTorus d → ℂ)), toll T τ K f.F G ≤ a^2

omit [Fintype d] in
theorem exists_unit {v : Grid d → ℝ} (h : ∀ i, v i ∈ unit) :
    ∃ A : Operator (Grid d), Acts A v :=
  SiteDiagonal.exists_op zero_le_one fun i => by rw [abs_of_nonneg (h i).1];exact (h i).2

omit [Fintype d] in
theorem complement {J M : Operator (Grid d)} (h : Bound (J*(1-M)-(1-M)*J) a) :
    Bound (J*M-M*J) a := by
  have s := HilbertToll.neg h
  rwa [show -(J*(1-M)-(1-M)*J)=J*M-M*J by rw [mul_sub,sub_mul,mul_one,one_mul];abel] at s

theorem transfer (hs : Occupation s) (eq : ∀ x, s x = p (g x/T))
    (hT : 0 < T) (k : Profile g K) (h : Transverse g ρ)
    (hz : -1 < z) (ha : 0 ≤ a)
    {q : Cut X Y} {f : Approx q w z} (b : Bounds f K ρ T τ R N a)
    {S : Operator (Grid d)} (u : Acts S q.χ) :
    Transfer hs X Y w S z a := by
  obtain ⟨A,hA⟩ := TiltProfile.exists_tilt f.data.level hz
  obtain ⟨U,hU⟩ := exists_unit f.data.x
  obtain ⟨V,hV⟩ := exists_unit f.data.y
  obtain ⟨M,hM⟩ := exists_unit f.data.mask
  obtain ⟨B,hB⟩ := exists_unit f.range
  have t : Plan f.f f.F := ⟨_,f.tilt⟩
  have c : Plan q.χ q.F := ⟨_,q.packet⟩
  obtain ⟨J,j,o⟩ := WaveGenerator.realize hT b.pos k.cont t
  have e := WaveEdge.combine hs (WaveThermal.modulus k hT eq)
    c u q.sep.range q.packet.support f.far hB f.on hM f.data.mask f.off
      (div_nonneg ha (by norm_num : (0:ℝ) ≤ 2)) (div_nonneg ha (by norm_num : (0:ℝ) ≤ 2)) b.near b.far
  rw [add_halves] at e
  refine ⟨f.f,f.u,f.v,f.m,A,U,V,M,J,f.data,hA,hU,hV,hM,e,o,?_,?_⟩
  · have hm : 0 ≤ mass f.F := integral_nonneg fun _ => sq_nonneg _
    exact WavePacking.defect hs eq t hA j hT b.pos k h b.count b.small
      (mul_nonneg (sq_nonneg _) hm) (WaveFrequency.translation f.tilt b.radius b.cover) ha b.residue
  have l := zero_le_one.trans k.large
  have close {P : Operator (Grid d)} {v : Grid d → ℝ} {G : UnitAddTorus d → ℂ}
      (plan : Plan v G) (act : Acts P v)
      (mem : G ∈ ({f.F,q.F,f.M,f.U,f.V} : Set (UnitAddTorus d → ℂ))) :
      Bound (J*P-P*J) a :=
    WaveMoments.commute hT b.pos k.cont l k.mixed t plan act j ha (b.commute G mem)
  exact ⟨close t hA (by simp),close c u (by simp),
    complement (close f.edge (SiteDiagonal.sub SiteDiagonal.unit hM) (by simp)),
    close f.left hU (by simp),close f.right hV (by simp)⟩

theorem estimate (hs : Occupation s) (eq : ∀ x, s x = p (g x/T))
    (hT : 0 < T) (k : Profile g K) (h : Transverse g ρ)
    (hz : -1 < z) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) (q : Cut X Y)
    (weak : scale K * (mass q.F/r+r*second q.F) ≤ b^2)
    (alt : scale K/T * second q.F ≤ a^2 ∨
      ∃ (f : Approx q w z) (τ R : ℝ) (N : ℕ), Bounds f K ρ T τ R N a) :
    Estimate hs X Y w z a b := by
  obtain ⟨S,u⟩ := exists_unit q.sep.range
  have c : Plan q.χ q.F := ⟨_,q.packet⟩
  have m := WaveThermal.modulus k hT eq
  refine ⟨q.χ,S,q.sep,u,WaveBare.weak hs m c u hr hb weak,?_⟩
  rcases alt with t|⟨f,τ,R,N,v⟩
  · exact Or.inl (WaveBare.strong hs m c u ha t)
  · exact Or.inr (transfer hs eq hT k h hz ha v u)

#print axioms estimate

end Lattice.WaveData
