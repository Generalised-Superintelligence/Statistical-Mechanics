module

public import Lattice.LatticeFourier
public import Lattice.SiteMaskFinite
public import Lattice.SiteMaskLimit

/-!
# Uniform approximation in translated Fourier windows

A family is tight when all its elements are contractions and their
images of basis vectors admit uniform finite Fourier windows relative
to the input index. The tails are orthogonal coordinate projections,
transported from lattice ℓ² to the torus.
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap UnitAddTorus
open scoped Classical InnerProductSpace lp
namespace Lattice.ColdTight

open Lattice.LatticeFourier (Torus basis)
open Lattice.SiteMask

abbrev Index (d : Type*) := d → ℤ
abbrev Op (d : Type*) [Fintype d] := Torus d →L[ℂ] Torus d

variable {d : Type*} [Fintype d]

def window (S : Finset (Index d)) (j : Index d) : Set (Index d) := {i | i-j ∈ S}

def translated (S : Finset (Index d)) (j : Index d) : Finset (Index d) := S.image (j + ·)

theorem window_eq (S : Finset (Index d)) (j : Index d) : window S j = (translated S j : Set (Index d)) := by
  ext i
  simp only [window,translated,Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_image]
  constructor
  · intro hi
    exact ⟨i-j,hi,by abel⟩
  · rintro ⟨h,hS,rfl⟩
    simpa only [add_sub_cancel_left] using hS

omit [Fintype d] in
theorem window_mem (S : Finset (Index d)) (j h : Index d) : j+h ∈ window S j ↔ h ∈ S := by
  simp [window]

def maskOp (R : Set (Index d)) : Op d :=
  (basis d).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L mask R ∘L
    (basis d).repr.toContinuousLinearEquiv.toContinuousLinearMap

theorem maskOp_apply (R : Set (Index d)) (v : Torus d) :
    maskOp R v = (basis d).repr.symm (mask R ((basis d).repr v)) := rfl

theorem maskOp_contract (R : Set (Index d)) (v : Torus d) : ‖maskOp R v‖ ≤ ‖v‖ := by
  rw [maskOp_apply,(basis d).repr.symm.norm_map]
  exact (contract R _).trans_eq ((basis d).repr.norm_map v)

theorem maskOp_norm (R : Set (Index d)) : ‖(maskOp R : Op d)‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact maskOp_contract R v

theorem maskOp_comp (R S : Set (Index d)) (v : Torus d) :
    maskOp R (maskOp S v) = maskOp (R ∩ S) v := by
  simp only [maskOp_apply,LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (basis d).repr.symm (DFunLike.congr_fun (mask_comp R S) _)

theorem maskOp_compl_add (R : Set (Index d)) (v : Torus d) :
    maskOp R v + maskOp Rᶜ v = v := by
  simp only [maskOp_apply,← map_add]
  have h : mask R ((basis d).repr v) + mask Rᶜ ((basis d).repr v) = (basis d).repr v := by
    rw [mask_compl,sub_apply,one_apply_eq_self,add_sub_cancel]
  rw [h,LinearIsometryEquiv.symm_apply_apply]

theorem maskOp_basis (R : Set (Index d)) (j : Index d) :
    maskOp R (basis d j) = if j ∈ R then basis d j else 0 := by
  rw [maskOp_apply,HilbertBasis.repr_self]
  have hc : mask R (lp.single 2 j (1:ℂ)) = if j∈R then lp.single 2 j (1:ℂ) else 0 := by
    ext i
    rw [mask_apply]
    by_cases hi : i=j
    · subst i
      by_cases hj : j∈R <;> simp [hj,lp.single_apply]
    · by_cases hj : j∈R <;> simp [hj,lp.single_apply,hi]
  rw [hc]
  by_cases h : j∈R <;> simp [h]

def localClip (S : Finset (Index d)) (j : Index d) : Op d := maskOp (window S j)
def localTail (S : Finset (Index d)) (j : Index d) : Op d := maskOp (window S j)ᶜ

theorem local_decomp (S : Finset (Index d)) (j : Index d) (v : Torus d) :
    localClip S j v + localTail S j v = v := maskOp_compl_add _ _

theorem local_tail_contract (S : Finset (Index d)) (j : Index d) (v : Torus d) :
    ‖localTail S j v‖ ≤ ‖v‖ := maskOp_contract _ _

theorem local_tail_mono {S T : Finset (Index d)} {j k : Index d} (h : window S j ⊆ window T k)
    (v : Torus d) : ‖localTail T k v‖ ≤ ‖localTail S j v‖ := by
  have he : localTail T k (localTail S j v) = localTail T k v := by
    unfold localTail
    rw [maskOp_comp,inter_eq_left.mpr (compl_subset_compl.mpr h)]
  rw [← he]
  exact local_tail_contract _ _ _

theorem local_tail_subset {S T : Finset (Index d)} (h : S ⊆ T) (j : Index d) (v : Torus d) :
    ‖localTail T j v‖ ≤ ‖localTail S j v‖ :=
  local_tail_mono (fun _ hi => h hi) v

theorem repr_single_smul (i : Index d) (c : ℂ) :
    (basis d).repr.symm (lp.single 2 i c) = c • basis d i := by
  have h : lp.single (E := fun _ : Index d => ℂ) 2 i c = c • lp.single 2 i (1:ℂ) := by
    ext j
    simp only [lp.coeFn_smul,Pi.smul_apply,lp.single_apply,Pi.single_apply]
    by_cases h : j=i <;> simp [h]
  rw [h,map_smul,HilbertBasis.repr_symm_single]

theorem local_clip_sum (S : Finset (Index d)) (j : Index d) (v : Torus d) :
    localClip S j v = ∑ h ∈ S, ((basis d).repr v (j+h)) • basis d (j+h) := by
  calc
    _ = ∑ i ∈ translated S j, (basis d).repr.symm
        (lp.single (E := fun _ : Index d => ℂ) 2 i ((basis d).repr v i)) := by
      rw [localClip,maskOp_apply,window_eq,mask_finset_sum,map_sum]
      rw [show (fun a b : Index d => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq (Index d))
        from Subsingleton.elim _ _]
    _ = ∑ i ∈ translated S j, ((basis d).repr v i) • basis d i :=
      Finset.sum_congr rfl (fun i _ => repr_single_smul (d := d) i ((basis d).repr v i))
    _ = _ := by
      unfold translated
      rw [Finset.sum_image]
      exact fun a _ b _ h => add_left_cancel h

theorem local_tail_basis_zero (S : Finset (Index d)) (j h : Index d) (hh : h∈S) :
    localTail S j (basis d (j+h)) = 0 := by
  rw [localTail,maskOp_basis,ite_eq_right]
  exact fun hmem => hmem ((window_mem S j h).mpr hh)

structure Tight (F : Set (Op d)) : Prop where
  contraction : ∀ A ∈ F, ‖A‖ ≤ 1
  tail : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (Index d),
    ∀ A ∈ F, ∀ j : Index d, ‖localTail S j (A (basis d j))‖ ≤ ε

theorem tight_mono {F G : Set (Op d)} (hF : Tight F) (h : G ⊆ F) : Tight G :=
  ⟨fun A hA => hF.contraction A (h hA),fun ε hε => by
    obtain ⟨S,hS⟩ := hF.tail ε hε
    exact ⟨S,fun A hA j => hS A (h hA) j⟩⟩

theorem tight_union {F G : Set (Op d)} (hF : Tight F) (hG : Tight G) : Tight (F∪G) := by
  refine ⟨fun A hA => hA.elim (hF.contraction A) (hG.contraction A),?_⟩
  intro ε hε
  obtain ⟨S,hS⟩ := hF.tail ε hε
  obtain ⟨T,hT⟩ := hG.tail ε hε
  refine ⟨S∪T,fun A hA j => ?_⟩
  rcases hA with hA|hA
  · exact (local_tail_subset Finset.subset_union_left j _).trans (hS A hA j)
  · exact (local_tail_subset Finset.subset_union_right j _).trans (hT A hA j)

theorem tight_diag {F : Set (Op d)} (hF : ∀ A∈F, ‖A‖≤1)
    (hD : ∀ A∈F, ∀ j : Index d, ∃ c : ℂ, A (basis d j) = c • basis d j) : Tight F := by
  refine ⟨hF,fun ε hε => ⟨{0},fun A hA j => ?_⟩⟩
  obtain ⟨c,hc⟩ := hD A hA j
  have h := local_tail_basis_zero ({0}:Finset (Index d)) j 0 (by simp)
  rw [add_zero] at h
  rw [hc,map_smul,h,smul_zero,norm_zero]
  exact hε.le

theorem tight_mask : Tight (Set.range (maskOp (d := d))) := by
  apply tight_diag
  · rintro _ ⟨R,rfl⟩
    exact maskOp_norm R
  · rintro _ ⟨R,rfl⟩ j
    rw [maskOp_basis]
    by_cases h : j∈R
    · exact ⟨1,by simp [h]⟩
    · exact ⟨0,by simp [h]⟩

end Lattice.ColdTight
