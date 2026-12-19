module

public import Dipolar.CheckerMinimum

/-!
# Stationary laws on a finite family of patterns

Group the patterns by translation orbit. Stationarity gives equal
mass to all translates of a fixed pattern. The weights in the mixture
are exactly the probabilities of the disjoint orbits.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Dipolar.Stationary
open Dipolar.PlaneKernel (Site)
open scoped ENNReal

namespace Dipolar.OrbitMixtures

def orbit (x : Config) := Set.range (fun a : Site => shift a x)
def Closed (P : Config → Prop) := ∀ x, P x → ∀ a, P (shift a x)
def classes (P : Config → Prop) := orbit '' {x | P x}

def fraction (O A : Set Config) : ℝ≥0∞ :=
  ((O ∩ A).ncard : ℝ≥0∞) / O.ncard

def Mixture (P : Config → Prop) (μ : Measure Config) : Prop :=
  ∃ (I : Finset (Set Config)) (w : Set Config → ℝ≥0∞),
    (∀ O ∈ I, O ∈ classes P ∧ O.Finite) ∧
    (∑ O ∈ I, w O) = 1 ∧
    ∀ A, MeasurableSet A → μ A = ∑ O ∈ I, w O * fraction O A

variable {μ : Measure Config} {P : Config → Prop} {x y : Config} {O A : Set Config}

theorem self (x : Config) : x ∈ orbit x := ⟨0,shift_zero x⟩

theorem move (a : Site) (x : Config) : orbit (shift a x) = orbit x := by
  ext y
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_,(shift_add _ _ _).symm⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b-a,by dsimp only;rw [shift_add,sub_add_cancel]⟩

theorem contains (c : Closed P) (u : O ∈ classes P) : O ⊆ {x | P x} := by
  obtain ⟨x,hx,rfl⟩ := u
  rintro _ ⟨a,rfl⟩
  exact c _ hx a

theorem disjoint (P : Config → Prop) : (classes P).PairwiseDisjoint id := by
  rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ e
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,rfl⟩ ⟨b,r⟩
  dsimp only at r
  exact e (by rw [← move a x,← r,move])

theorem count (a : A.Finite) (b : ∀ y ∈ A, μ {y} = μ {x}) :
    μ A = A.ncard * μ {x} := by
  classical
  have e : A = ⋃ y ∈ a.toFinset, ({y} : Set Config) := by ext; simp
  have d : (a.toFinset : Set Config).PairwiseDisjoint (fun y => ({y} : Set Config)) := by
    intro y _ z _ n
    exact Set.disjoint_singleton.mpr n
  calc
    μ A = μ (⋃ y ∈ a.toFinset, ({y} : Set Config)) := congrArg μ e
    _ = ∑ y ∈ a.toFinset, μ {y} := measure_biUnion_finset d (fun _ _ => measurableSet_singleton _)
    _ = ∑ _y ∈ a.toFinset, μ {x} :=
      Finset.sum_congr rfl (fun _ h => b _ (a.mem_toFinset.mp h))
    _ = _ := by rw [Finset.sum_const,Set.ncard_eq_toFinset_card A a,nsmul_eq_mul]

theorem uniform (i : Invariant μ) (u : O ∈ classes P) (k : O.Finite) (A : Set Config) :
    μ (O ∩ A) = μ O * fraction O A := by
  obtain ⟨x,_,rfl⟩ := u
  have b : ∀ y ∈ orbit x, μ {y} = μ {x} := by
    rintro _ ⟨a,rfl⟩
    exact CheckerMinimum.uniform i a x
  have v : ((orbit x).ncard:ℝ≥0∞) ≠ 0 := by
    exact_mod_cast ((ncard_pos k).mpr ⟨x,self x⟩).ne'
  rw [count (k.inter_of_left A) (fun _ t => b _ t.1),count k b,fraction,
    mul_right_comm _ (μ {x}),ENNReal.mul_div_cancel v (ENNReal.natCast_ne_top _)]

theorem decompose [IsProbabilityMeasure μ] (a : {x | P x}.Finite) (c : Closed P)
    (i : Invariant μ) (z : ∀ᵐ x ∂μ, P x) : Mixture P μ := by
  classical
  let I := (a.image orbit).toFinset
  have e : (I : Set (Set Config)) = classes P := (a.image orbit).coe_toFinset
  have t (O) (u : O ∈ I) : O ∈ classes P ∧ O.Finite := by
    have b : O ∈ classes P := e ▸ (show O ∈ (I : Set (Set Config)) from u)
    exact ⟨b,a.subset (contains c b)⟩
  have all (A : Set Config) (m : MeasurableSet A) : μ A = ∑ O ∈ I, μ (O ∩ A) := by
    have d : (I : Set (Set Config)).PairwiseDisjoint (fun O => O ∩ A) := by
      rw [e]
      intro O u Q v n
      exact (disjoint P u v n).mono inter_subset_left inter_subset_left
    rw [← measure_biUnion_finset d (fun O u => (t O u).2.measurableSet.inter m)]
    apply measure_congr
    filter_upwards [z] with x hx
    have f : orbit x ∈ I := by
      change orbit x ∈ (I : Set (Set Config))
      rw [e]
      exact ⟨x,hx,rfl⟩
    simp only [mem_iUnion,mem_inter_iff]
    exact ⟨fun v => ⟨orbit x,f,self x,v⟩,fun ⟨_,_,_,w⟩ => w⟩
  refine ⟨I,fun O => μ O,t,?_,fun A m => (all A m).trans ?_⟩
  · simpa using (all univ MeasurableSet.univ).symm
  · exact Finset.sum_congr rfl (fun O u => uniform i (t O u).1 (t O u).2 A)

theorem shifted (u : O ∈ classes P) (a : Site) (A : Set Config) :
    fraction O ((shift a) ⁻¹' A) = fraction O A := by
  obtain ⟨x,_,rfl⟩ := u
  have t (y : Config) (f : y ∈ orbit x) (b : Site) : shift b y ∈ orbit x := by
    obtain ⟨d,rfl⟩ := f
    exact ⟨_,(shift_add _ _ _).symm⟩
  have e : (orbit x ∩ (shift a) ⁻¹' A).ncard = (orbit x ∩ A).ncard := by
    apply ncard_congr (fun y _ => shift a y)
    · exact fun y v => ⟨t y v.1 _,v.2⟩
    · exact fun _ _ _ _ eqn => (shift a).injective eqn
    · intro y v
      have l : shift a (shift (-a) y) = y := by rw [shift_add,add_neg_cancel,shift_zero]
      exact ⟨shift (-a) y,⟨t y v.1 _,show shift a (shift (-a) y) ∈ A by rw [l];exact v.2⟩,l⟩
  rw [fraction,fraction,e]

theorem invariant (m : Mixture P μ) : Invariant μ := by
  obtain ⟨I,w,t,_,e⟩ := m
  intro a
  refine ⟨(shift a).measurable,Measure.ext (fun A h => ?_)⟩
  rw [Measure.map_apply (shift a).measurable h,e _ ((shift a).measurable h),e _ h]
  exact Finset.sum_congr rfl (fun O u => by rw [shifted (t O u).1])

theorem support (f : {x | P x}.Finite) (c : Closed P) (m : Mixture P μ) : ∀ᵐ x ∂μ, P x := by
  obtain ⟨I,w,t,_,e⟩ := m
  rw [ae_iff]
  change μ {x | P x}ᶜ = 0
  rw [e _ f.measurableSet.compl]
  apply Finset.sum_eq_zero
  intro O u
  have a : O ∩ {x | P x}ᶜ = ∅ :=
    Set.eq_empty_of_forall_notMem (fun _ j => j.2 (contains c (t _ u).1 j.1))
  simp [fraction,a]

theorem equivalence [IsProbabilityMeasure μ] (f : {x | P x}.Finite) (c : Closed P) :
    Mixture P μ ↔ Invariant μ ∧ ∀ᵐ x ∂μ, P x :=
  ⟨fun m => ⟨invariant m,support f c m⟩,fun ⟨i,z⟩ => decompose f c i z⟩

end Dipolar.OrbitMixtures
