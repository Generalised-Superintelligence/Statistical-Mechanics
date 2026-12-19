module

public import Continuum.CutTrace
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Spectral trace of a finite frame
-/

@[expose] public section
noncomputable section
open Set Matrix ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate Classical
namespace Lattice.ColdFrame

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def frame (w : ι → H) : H →L[ℂ] H :=
  ∑ i, rankOne ℂ (w i) (w i)

def synth (w : ι → H) : EuclideanSpace ℂ ι →L[ℂ] H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ∑ i, x.ofLp i • w i
      map_add' := fun x y => by
        simp only [WithLp.ofLp_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := fun z x => by
        simp only [RingHom.id_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,
          mul_smul,Finset.smul_sum] }

omit [CompleteSpace H] [DecidableEq ι] in
theorem synth_apply (w : ι → H) (x : EuclideanSpace ℂ ι) :
    synth w x = ∑ i, x.ofLp i • w i := rfl

omit [CompleteSpace H] in
theorem synth_basis (w : ι → H) (i : ι) :
    synth w (EuclideanSpace.basisFun ι ℂ i) = w i := by
  simp [synth_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.single,
    PiLp.single_apply,Finset.sum_ite_eq']

theorem synth_adjoint (w : ι → H) (x : H) (i : ι) :
    (adjoint (synth w) x).ofLp i = ⟪w i,x⟫_ℂ := by
  rw [← EuclideanSpace.basisFun_inner,adjoint_inner_right,synth_basis]

theorem frame_factor (w : ι → H) : frame w = synth w ∘L adjoint (synth w) := by
  ext x : 1
  simp only [frame,sum_apply,rankOne_apply,ContinuousLinearMap.comp_apply,
    synth_apply,synth_adjoint]

theorem gram_factor (w : ι → H) {M : Matrix ι ι ℂ}
    (h : ∀ i j, M i j = ⟪w i,w j⟫_ℂ) (x : EuclideanSpace ℂ ι) :
    adjoint (synth w) (synth w x) = M.toEuclideanLin x := by
  apply WithLp.ofLp_injective
  funext i
  rw [synth_adjoint,synth_apply,Matrix.toLpLin_apply,WithLp.ofLp_toLp]
  change _ = ∑ j, M i j * x.ofLp j
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [inner_smul_right,h,mul_comm]

variable {M : Matrix ι ι ℂ}

private theorem spectral_action (hM : M.IsHermitian) (i : ι) :
    M.toEuclideanLin (hM.eigenvectorBasis i) =
      (hM.eigenvalues i : ℂ) • hM.eigenvectorBasis i := by
  rw [Matrix.toLpLin_apply]
  change WithLp.toLp 2 (M *ᵥ ⇑(hM.eigenvectorBasis i)) = _
  rw [hM.mulVec_eigenvectorBasis,WithLp.toLp_smul,WithLp.toLp_ofLp,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

def eigImage (w : ι → H) (hM : M.IsHermitian) (i : ι) : H :=
  synth w (hM.eigenvectorBasis i)

theorem eig_inner (w : ι → H) (hM : M.IsHermitian)
    (h : ∀ i j, M i j = ⟪w i,w j⟫_ℂ) (i j : ι) :
    ⟪eigImage w hM i,eigImage w hM j⟫_ℂ =
      if i = j then (hM.eigenvalues i : ℂ) else 0 := by
  rw [eigImage,eigImage,← adjoint_inner_right,gram_factor w h,spectral_action hM,
    inner_smul_right,(orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal) i j]
  split <;> rename_i he
  · rw [he,mul_one]
  · rw [mul_zero]

theorem eig_zero (w : ι → H) (hM : M.IsHermitian)
    (h : ∀ i j, M i j = ⟪w i,w j⟫_ℂ) {i} (z : hM.eigenvalues i = 0) :
    eigImage w hM i = 0 := by
  have t := eig_inner w hM h i i
  rw [ite_eq_left rfl,z,Complex.ofReal_zero] at t
  exact inner_self_eq_zero.mp t

def normalized (w : ι → H) (hM : M.IsHermitian)
    (i : {i : ι // 0 < hM.eigenvalues i}) : H :=
  ((Real.sqrt (hM.eigenvalues i) : ℂ)⁻¹) • eigImage w hM i

private theorem root_ne (hM : M.IsHermitian)
    (i : {i : ι // 0 < hM.eigenvalues i}) :
    (Real.sqrt (hM.eigenvalues i) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 i.property).ne'

theorem normalized_orthonormal (w : ι → H) (hM : M.IsHermitian)
    (h : ∀ i j, M i j = ⟪w i,w j⟫_ℂ) :
    Orthonormal ℂ (normalized w hM) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl]
    simp only [normalized]
    rw [inner_smul_left,inner_smul_right,
      eig_inner w hM h,ite_eq_left rfl,map_inv₀,Complex.conj_ofReal]
    have eq : (hM.eigenvalues i : ℂ) = (Real.sqrt (hM.eigenvalues i) : ℂ)^2 := by
      exact_mod_cast (Real.sq_sqrt i.property.le).symm
    rw [eq]
    field_simp [root_ne hM i]
  · have ne : (i : ι) ≠ j := fun eq => e (Subtype.ext eq)
    rw [ite_eq_right e]
    simp only [normalized]
    rw [inner_smul_left,inner_smul_right,
      eig_inner w hM h,ite_eq_right ne,mul_zero,mul_zero]

omit [CompleteSpace H] in
theorem unnormalize (w : ι → H) (hM : M.IsHermitian)
    (i : {i : ι // 0 < hM.eigenvalues i}) :
    (Real.sqrt (hM.eigenvalues i) : ℂ) • normalized w hM i = eigImage w hM i := by
  rw [normalized,smul_smul,mul_inv_cancel₀ (root_ne hM i),one_smul]

theorem frame_eig (w : ι → H) (hM : M.IsHermitian) (x : H) :
    frame w x = ∑ i, ⟪eigImage w hM i,x⟫_ℂ • eigImage w hM i := by
  rw [frame_factor,ContinuousLinearMap.comp_apply,← hM.eigenvectorBasis.sum_repr (adjoint (synth w) x)]
  simp only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply,adjoint_inner_right,eigImage]

private theorem sum_pos (hM : M.IsHermitian) {E : Type*} [AddCommMonoid E]
    (f : ι → E) (z : ∀ i, ¬ 0 < hM.eigenvalues i → f i = 0) :
    (∑ i : {i : ι // 0 < hM.eigenvalues i}, f i) = ∑ i, f i := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => 0 < hM.eigenvalues i))
    (by simp) f,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 0 < hM.eigenvalues i
  · rw [ite_eq_left h]
  · rw [ite_eq_right h,z i h]

/-- The nonzero spectrum of the finite frame agrees with that of its Gram
matrix, with multiplicities. No assumption on the ambient dimension. -/
theorem represents_frame (w : ι → H) (hM : M.IsHermitian)
    (h : ∀ i j, M i j = ⟪w i,w j⟫_ℂ)
    (d : ∀ i, hM.eigenvalues i ∈ Icc (0:ℝ) 1) :
    Continuum.CutTrace.Represents (frame w) (fun f => ∑ i, f (hM.eigenvalues i)) := by
  classical
  have eq : frame w = Continuum.GramSeries.op w := by
    rw [Continuum.GramSeries.op,tsum_fintype,frame]
  have mass : Summable (Continuum.GramSeries.mass w) := Summable.of_finite
  have light : Continuum.SpectrumCount.Light
      (fun i : {i : ι // 0 < hM.eigenvalues i} => hM.eigenvalues i) :=
    fun r hr => Summable.of_finite
  have action (x : H) : HasSum
      (fun i : {i : ι // 0 < hM.eigenvalues i} =>
        (hM.eigenvalues i : ℂ) • (⟪normalized w hM i,x⟫_ℂ • normalized w hM i))
      (frame w x) := by
    rw [frame_eig w hM x,← sum_pos hM (fun i => ⟪eigImage w hM i,x⟫_ℂ • eigImage w hM i)
      (fun i hj => by rw [eig_zero w hM h (le_antisymm (le_of_not_gt hj) (d i).1),
        inner_zero_left,zero_smul])]
    apply (hasSum_fintype _).congr_fun
    intro i
    symm
    rw [← unnormalize w hM i,inner_smul_left,Complex.conj_ofReal,smul_smul,smul_smul]
    congr 1
    have eq : (hM.eigenvalues i : ℂ) = (Real.sqrt (hM.eigenvalues i) : ℂ)^2 := by
      exact_mod_cast (Real.sq_sqrt i.property.le).symm
    rw [eq]
    ring
  obtain ⟨s,p,t⟩ := Continuum.AmbientTrace.complete
    (eq ▸ (Continuum.GramSeries.compact mass)) (eq ▸ (Continuum.GramSeries.symmetric mass))
    (normalized_orthonormal w hM h) (fun i => d i) light action
  refine ⟨s,p,fun f pf => (t f pf.zero).trans ?_⟩
  rw [tsum_fintype]
  exact sum_pos hM (fun i => f (hM.eigenvalues i)) fun i hj => by rw [le_antisymm (le_of_not_gt hj) (d i).1,pf.zero]

end Lattice.ColdFrame
#print axioms Lattice.ColdFrame.represents_frame
