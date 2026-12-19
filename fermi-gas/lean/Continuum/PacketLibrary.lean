module

public import Continuum.PacketSwitch

/-!
# Uniform separation with control on plane waves
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.TraceForm (Has)
open Continuum.TraceDefect (Diagonal Cross defect)
open Continuum.RowOperator (Family)
open Continuum.HilbertRows (Rows)
open Continuum.FourierRows (wave phase)
open Continuum.FourierTrace (transform)
open Continuum.Band (Window Dom kernel)
open Continuum.CompressionPair (pull push)
open Continuum.SpatialMask (mask)
open Continuum.PhaseModulation (shift)
open Continuum.CutTrace (Profile)
open Continuum.SignedDuality (spec weightOf)
open Continuum.DressedProjection (Solves Separates)
open Continuum.MixedWindow (Cuts mixed)
open Continuum.WindowHessian (current overlap)
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (mark)
open Continuum.PlaneRows (fourier plane projection radius expectation)
open Continuum.ShiftedBand (mode Shell)
open Metric
open Continuum.PlaneShell (Covers skin)
open Continuum.PacketBound (Small budget)
open Continuum.PlaneExpectation (test)
open Continuum.PacketProducts (Bound)
open Continuum.PacketSwitch (Can)
open Continuum.FiniteSelectors (conjunction selector assemble)
namespace Continuum.PacketLibrary

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (D : Window E)

theorem separate {x y : E}
    (k : x ∈ closure D.region) (h : x ≠ y) :
    ∃ f : E → ℝ, Can D f ∧ x ∈ interior {z | f z = 1} ∧ y ∈ interior {z | f z = 0} := by
  obtain ⟨a,l,v⟩ := SeparatingDirections.direction D h
  let t := ⟪a,x⟫_ℝ
  let u : E → ℝ := fun z => dist ⟪a,z⟫_ℝ t
  have c : Continuous u := by unfold u; fun_prop
  have m : 0 < u y := dist_pos.mpr (Ne.symm v)
  let ρ := min (u y) (1/4) / 2
  have z : 0 < ρ := by unfold ρ; positivity
  let b : ContDiffBump t := ⟨ρ/2,ρ,by positivity,by linarith⟩
  have e : b.rOut+|t| ≤ 1/2 := by
    change ρ + |⟪a,x⟫_ℝ| ≤ 1/2
    unfold ρ
    linarith [min_le_right (u y) (1/4:ℝ),l x k]
  refine ⟨_,PacketSwitch.bump b a e (fun x h => l x (subset_closure h)),?_,?_⟩
  · have o : IsOpen {w | u w < b.rIn} := isOpen_lt c continuous_const
    refine interior_maximal (fun w hw => b.one_of_mem_closedBall
      (Metric.mem_closedBall.mpr (le_of_lt hw))) o ?_
    change dist t t < b.rIn
    rw [dist_self]
    exact b.rIn_pos
  have o : IsOpen {w | b.rOut < u w} := isOpen_lt continuous_const c
  refine interior_maximal (fun w hw => b.zero_of_le_dist (le_of_lt hw)) o ?_
  change ρ < u y
  unfold ρ
  linarith [min_le_left (u y) (1/4:ℝ)]

theorem cover {δ : ℝ} (d : 0 < δ) :
    ∃ s : Finset (E → ℝ), (∀ f ∈ s, Can D f) ∧
      ∀ x ∈ D.region, ∀ y ∈ D.region, δ ≤ dist x y → ∃ f ∈ s, f x = 1 ∧ f y = 0 := by
  let K := (closure D.region ×ˢ closure D.region) ∩ {z : E × E | δ ≤ dist z.1 z.2}
  have a := D.bounded.isCompact_closure
  have b : IsCompact K := (a.prod a).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  let U (f : E → ℝ) := interior {z | f z = 1} ×ˢ interior {z | f z = 0}
  have l : K ⊆ ⋃ f ∈ {f | Can D f}, U f := by
    rintro ⟨x,y⟩ ⟨⟨h,_⟩,v⟩
    obtain ⟨f,g,t,u⟩ := separate D h (dist_pos.mp (d.trans_le v))
    exact mem_iUnion₂.mpr ⟨f,g,t,u⟩
  obtain ⟨s,k,e,j⟩ := b.elim_finite_subcover_image
    (fun _ _ => isOpen_interior.prod isOpen_interior) l
  refine ⟨e.toFinset,fun f h => k (e.mem_toFinset.mp h),?_⟩
  intro x u y v w
  obtain ⟨f,g,h,t⟩ := mem_iUnion₂.mp (j (show (x,y) ∈ K from
    ⟨⟨subset_closure u,subset_closure v⟩,w⟩))
  exact ⟨f,e.mem_toFinset.mpr g,interior_subset h,interior_subset t⟩

theorem library (D : Window E) {δ : ℝ} (d : 0 < δ) :
    ∃ s : Finset (E → ℝ), (∀ f ∈ s, Can D f) ∧
      ∀ X ⊆ D.region, ∀ Y ⊆ D.region, (∀ x ∈ X, ∀ y ∈ Y, δ ≤ dist x y) →
      ∃ f ∈ s, (∀ x ∈ X, f x = 1) ∧ (∀ y ∈ Y, f y = 0) := by
  obtain ⟨s,g,h⟩ := cover D d
  refine ⟨s.powerset.powerset.image selector,?_,?_⟩
  · intro f k
    obtain ⟨t,l,rfl⟩ := Finset.mem_image.mp k
    refine PacketSwitch.complement (PacketSwitch.finite t (a := fun s x => 1-conjunction s x) ?_)
    intro v u
    have j : v ⊆ s := Finset.mem_powerset.mp ((Finset.mem_powerset.mp l) u)
    exact PacketSwitch.complement (PacketSwitch.finite v (a := id) (fun i w => g i (j w)))
  intro X v Y u k
  obtain ⟨t,a,b,c⟩ := assemble s X Y fun x i y j => h _ (v i) _ (u j) (k x i y j)
  exact ⟨selector t,Finset.mem_image_of_mem _ a,b,c⟩


theorem common {δ : ℝ} (d : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X ⊆ D.region, ∀ Y ⊆ D.region,
      (∀ x ∈ X, ∀ y ∈ Y, δ ≤ dist x y) →
      ∃ (f : E → ℂ) (S : Dom D →L[ℂ] Dom D) (A : ℝ), Acts S f ∧
        (∀ x ∈ X, f x = 1) ∧ (∀ y ∈ Y, f y = 0) ∧ Bound S A ∧ A ≤ C := by
  obtain ⟨s,m,k⟩ := library D d
  have e (j : s) := m j j.2
  unfold Can at e
  choose T c h g using e
  have v (i : s) : 0 ≤ c i := PacketProducts.nonneg (g i)
  refine ⟨∑ i, c i,Finset.sum_nonneg (fun i _ => v i),?_⟩
  intro X x Y y j
  obtain ⟨f,l,a,b⟩ := k _ x _ y j
  let i : s := ⟨f,l⟩
  refine ⟨_,T i,_,h i,?_,?_,g i,Finset.single_le_sum (fun i _ => v i) (Finset.mem_univ _)⟩
  · exact fun x u => by change (f x:ℂ) = 1; rw [a x u,Complex.ofReal_one]
  exact fun y u => by change (f y:ℂ) = 0; rw [b y u,Complex.ofReal_zero]

end Continuum.PacketLibrary
