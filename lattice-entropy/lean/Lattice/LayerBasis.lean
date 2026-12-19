module

public import Lattice.LayerGenerators
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Choosing integer generators in general position
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Module
open scoped Classical RealInnerProductSpace
open Lattice.Atoms (vec)
open Lattice.LayerSlice (Directions)
open Lattice.LayerGenerators (planes)
namespace Lattice.LayerBasis

variable {d : Type*} [Fintype d] {τ : Measure (Directions d)}
  {H : Set (d → ℤ)} {W : Submodule ℤ (d → ℤ)}

/-- An integer tangent lattice is the kernel of a nonzero homomorphism. -/
theorem equation (p : H ∈ planes τ) :
    ∃ (φ : (d → ℤ) →+ ℝ) (b : d → ℤ), φ b ≠ 0 ∧ ∀ x, x ∈ H ↔ φ x = 0 := by
  obtain ⟨b,n,_,rfl⟩ := p
  let φ : (d → ℤ) →+ ℝ :=
    { toFun := fun x => ⟪vec b,vec x⟫
      map_zero' := by simp [vec]
      map_add' := by
        intro x y
        have e : vec (x+y) = vec x + vec y := by simp [vec,WithLp.toLp_add]
        rw [e,inner_add_right] }
  refine ⟨φ,b,?_,fun _ => Iff.rfl⟩
  change ⟪vec b,vec b⟫ ≠ 0
  rw [Ne,inner_self_eq_zero]
  intro e
  apply n
  ext i
  have h := congrArg (fun v : EuclideanSpace ℝ d => v i) e
  simpa [vec,Crystal.latticeCast] using h

/-- Appending a step transverse to H gives an injection of W × ℤ
into the ambient lattice. -/
theorem rank_bound (p : H ∈ planes τ) (w : (W : Set (d → ℤ)) ⊆ H) :
    finrank ℤ W ≤ Fintype.card d - 1 := by
  obtain ⟨φ,b,n,e⟩ := equation p
  let a : (W × ℤ) →+ (d → ℤ) :=
    { toFun := fun x => x.1.val + x.2 • b
      map_zero' := by simp
      map_add' := by intro x y; simp [add_smul]; abel }
  have inj : Function.Injective a := by
    rintro ⟨x,k⟩ ⟨y,l⟩ t
    change x.val + k • b = y.val + l • b at t
    have u := congrArg φ t
    rw [map_add,map_add,(e _).mp (w x.property),(e _).mp (w y.property),
      zero_add,zero_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul] at u
    have kl : k = l := by exact_mod_cast mul_right_cancel₀ n u
    subst l
    exact Prod.ext (Subtype.ext (add_right_cancel t)) rfl
  have v := LinearMap.finrank_le_finrank_of_injective (f := a.toIntLinearMap) inj
  rw [finrank_prod,finrank_self,finrank_pi] at v
  omega

theorem generators (W : Submodule ℤ (d → ℤ)) :
    ∃ F : Finset (d → ℤ), F.card ≤ finrank ℤ W ∧
      Submodule.span ℤ (F : Set (d → ℤ)) = W := by
  let b := finBasis ℤ W
  refine ⟨Finset.univ.image (W.subtype ∘ b),?_,?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · rw [Finset.coe_image,Finset.coe_univ,image_univ,range_comp,← Submodule.map_span,
      b.span_eq,Submodule.map_subtype_top]

/-- A shear cannot enter a given hyperplane for more than one value
of its integer parameter unless the original point was already there. -/
theorem avoid (p : H ∈ planes τ) (x v : d → ℤ) (u : x ∉ H ∨ v ∉ H) :
    ∀ᶠ n : ℕ in atTop, x + (n:ℤ) • v ∉ H := by
  obtain ⟨φ,_,_,e⟩ := equation p
  by_cases b : φ v = 0
  · have c := mt (e x).mpr (u.resolve_right (not_not.mpr ((e _).mpr b)))
    exact Eventually.of_forall fun n => by
      rw [e,map_add,map_zsmul,b,smul_zero,add_zero]
      exact c
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ne_atTop (-φ x / φ v))]
    with n hn
  rw [e,map_add,map_zsmul,zsmul_eq_mul,Int.cast_natCast]
  intro t
  exact hn ((eq_div_iff b).mpr (by linarith))

#print axioms rank_bound

/-- Leave each generator outside H unchanged. Move the others by an
integer multiple of one of the unchanged generators. -/
def shear (H : Set (d → ℤ)) (v : d → ℤ) (n : ℕ) (x : d → ℤ) :=
  if x ∈ H then x + (n:ℤ) • v else x

theorem same_span {v : d → ℤ} {F : Finset (d → ℤ)}
    (mem : v ∈ F) (out : v ∉ H) (n : ℕ) :
    Submodule.span ℤ (↑(F.image (shear H v n)) : Set (d → ℤ)) =
    Submodule.span ℤ (F : Set (d → ℤ)) := by
  let G := F.image (shear H v n)
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    have t : x ∈ Submodule.span ℤ (F : Set (d → ℤ)) := Submodule.subset_span hx
    rw [shear]
    split
    · exact Submodule.add_mem _ t (Submodule.smul_mem _ _ (Submodule.subset_span mem))
    exact t
  · intro i hi
    have moved (x) (h : x ∈ F) : shear H v n x ∈ Submodule.span ℤ (G : Set (d → ℤ)) :=
      Submodule.subset_span (Finset.mem_image_of_mem _ h)
    have b := moved v mem
    rw [shear,ite_eq_right out] at b
    have t := moved i hi
    rw [shear] at t
    split at t
    · exact (add_sub_cancel_right i ((n:ℤ) • v)) ▸
        (Submodule.sub_mem _ t (Submodule.smul_mem _ (n:ℤ) b))
    exact t

/-- No generator lies in a competing plane unless the whole submodule
lies there. The successive shears preserve the integer span. -/
theorem position {B : Set (Set (d → ℤ))} (a : B.Finite) (u : B ⊆ planes τ)
    (W : Submodule ℤ (d → ℤ)) :
    ∃ F : Finset (d → ℤ), F.card ≤ finrank ℤ W ∧
      Submodule.span ℤ (F : Set (d → ℤ)) = W ∧
      ∀ K ∈ B, ∀ x ∈ F, x ∈ K → (W : Set (d → ℤ)) ⊆ K := by
  induction B, a using Set.Finite.induction_on with
  | empty =>
    obtain ⟨F,n,e⟩ := generators W
    exact ⟨F,n,e,by simp⟩
  | @insert H B _ fin ih =>
    have sub : B ⊆ planes τ := (subset_insert H B).trans u
    obtain ⟨F,c,e,w⟩ := ih sub
    have h := u (mem_insert H B)
    by_cases all : (W : Set (d → ℤ)) ⊆ H
    · refine ⟨F,c,e,?_⟩
      intro K k x y z
      rcases k with rfl|k
      · exact all
      exact w K k x y z
    obtain ⟨φ,_,_,eq⟩ := equation h
    obtain ⟨v,m,out⟩ : ∃ v ∈ F, v ∉ H := by
      by_contra! only
      have le : W ≤ LinearMap.ker φ.toIntLinearMap := by
        rw [← e]
        exact Submodule.span_le.mpr fun i t => (eq i).mp (only i t)
      exact all fun x t => (eq _).mpr (le t)
    have ev : ∀ᶠ n : ℕ in atTop, ∀ K ∈ insert H B, ∀ x ∈ F,
        shear H v n x ∈ K → (W : Set (d → ℤ)) ⊆ K := by
      apply (fin.insert H).eventually_all.mpr
      intro K k
      apply (Finset.eventually_all F).mpr
      intro x y
      by_cases ok : (W : Set (d → ℤ)) ⊆ K
      · exact Eventually.of_forall fun _ _ => ok
      have r : x ∉ K ∨ v ∉ K := by
        rcases k with rfl|k
        · exact Or.inr out
        exact Or.inl fun l => ok (w K k x y l)
      filter_upwards [avoid (u k) x v r] with n hn
      rw [shear]
      split
      · exact fun z => (hn z).elim
      next miss =>
        rcases k with rfl|k
        · exact fun z => (miss z).elim
        exact w K k x y
    obtain ⟨n,t⟩ := ev.exists
    refine ⟨F.image (shear H v n),Finset.card_image_le.trans c,(same_span m out n).trans e,?_⟩
    intro K k j y
    obtain ⟨x,b,rfl⟩ := Finset.mem_image.mp y
    exact t K k x b

#print axioms position

/-- Choose at most d−1 tests for each tangent lattice. The chosen
translations can be integer combinations of the original ones.
Simultaneous generation in both directions ensures that the new tests
never impose a spurious constraint at a different tangent plane. -/
theorem compress (a : (planes τ).Finite) (S : Set (d → ℤ)) :
    ∃ F : Finset (d → ℤ), F.card ≤ (planes τ).ncard * (Fintype.card d - 1) ∧
      LayerGenerators.Generates τ S F ∧ LayerGenerators.Generates τ F S := by
  let W (H : Set (d → ℤ)) := Submodule.span ℤ (S ∩ H)
  have stays (H : Set (d → ℤ)) (p : H ∈ planes τ) : (W H : Set (d → ℤ)) ⊆ H := by
    obtain ⟨φ,_,_,e⟩ := equation p
    have u : W H ≤ LinearMap.ker φ.toIntLinearMap :=
      Submodule.span_le.mpr fun x t => (e x).mp t.2
    exact fun i t => (e i).mpr (u t)
  choose F c gen good using fun H => position a (Subset.refl _) (W H)
  let G := a.toFinset.biUnion F
  have inside (H) (p : H ∈ planes τ) : (F H : Set (d → ℤ)) ⊆ G ∩ H := by
    intro x t
    refine ⟨Finset.mem_biUnion.mpr ⟨H,a.mem_toFinset.mpr p,t⟩,stays H p ?_⟩
    rw [← gen H]
    exact Submodule.subset_span t
  refine ⟨G,?_,?_,?_⟩
  · rw [Set.ncard_eq_toFinset_card _ a]
    refine Finset.card_biUnion_le.trans ?_
    simp only [← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro H t
    exact (c H).trans (rank_bound (a.mem_toFinset.mp t) (stays H (a.mem_toFinset.mp t)))
  · intro H p x t
    have m : x ∈ W H := Submodule.subset_span t
    rw [← gen H] at m
    exact Submodule.span_mono (inside H p) m
  · intro K u x t
    obtain ⟨H,_,z⟩ := Finset.mem_biUnion.mp t.1
    have v := good H K u x z t.2
    have le : W H ≤ W K := by
      apply Submodule.span_le.mpr
      intro i w
      exact Submodule.subset_span ⟨w.1,v (Submodule.subset_span w)⟩
    apply le
    rw [← gen H]
    exact Submodule.subset_span z

#print axioms compress

end Lattice.LayerBasis
