module

public import Continuum.WaveTail
public import Continuum.FourierContraction

/-!
# Spectrum of the spatial compression

For bounded measurable sets, the correlation operator has an
orthonormal eigenbasis. Every positive power of its eigenvalues
is summable. The set of indices includes zero eigenvalues.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set FourierTransform Filter Topology
open scoped ComplexConjugate InnerProductSpace FourierTransform Pointwise
open Continuum.FiniteKernel Continuum.KernelProduct Continuum.CountKernel
open Continuum.FourierRows ContinuousLinearMap
open Continuum.FourierTrace
namespace Continuum.FermiSpectrum

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Set E}

structure Decomposition (d : volume D < ⊤) (g : volume Γ < ⊤) where
  I : Type u
  basis : HilbertBasis I ℂ (Space D)
  level : I → ℝ
  interval : ∀ i, level i ∈ Icc (0:ℝ) 1
  eigen : ∀ i, FourierTrace.correlation d g (basis i) = (level i : ℂ) • basis i
  powers : ∀ q : ℝ, 0 < q → Summable (fun i => level i ^ q)

variable (d : volume D < ⊤) (g : volume Γ < ⊤)

theorem symmetric : (FourierTrace.correlation d g).IsSymmetric := by
  intro f u
  exact (congrArg (fun B : Space D →L[ℂ] Space D => ⟪B f,u⟫_ℂ) (self_adjoint d g).symm).trans
    (adjoint_inner_left _ _ _)

theorem eigenvalue {x : Space D} {z : ℂ} (n : ‖x‖ = 1)
    (h : FourierTrace.correlation d g x = z • x) :
    z = Complex.ofReal (‖transform d g x‖^2) := by
  have w := congrArg (fun y => ⟪x,y⟫_ℂ) h
  rw [FourierTrace.correlation,comp_apply,adjoint_inner_right,inner_self_eq_norm_sq_to_K,
    inner_smul_right,inner_self_eq_norm_sq_to_K,n,RCLike.ofReal_one,one_pow,mul_one] at w
  rw [Complex.ofReal_pow]
  exact w.symm

theorem exists_decomposition (a : MeasurableSet D) (bd : Bornology.IsBounded D)
    (m : MeasurableSet Γ) (bg : Bornology.IsBounded Γ) :
    Nonempty (Decomposition (D := D) (Γ := Γ) bd.measure_lt_top bg.measure_lt_top) := by
  obtain ⟨I,b,e,w⟩ := Diagonalization.basis (WaveTail.compact_gram a bd m bg) (symmetric _ _)
  let A := transform bd.measure_lt_top bg.measure_lt_top
  let r (i : I) := ‖A (b i)‖^2
  have t (i : I) : r i ∈ Icc (0:ℝ) 1 := by
    have l := FourierContraction.contraction a bd.measure_lt_top bg.measure_lt_top (b i)
    rw [b.orthonormal.norm_eq_one] at l
    exact ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) l⟩
  have j (i : I) : adjoint A (A (b i)) = (r i:ℂ) • b i := by
    have z := eigenvalue _ _ (b.orthonormal.norm_eq_one i) (w i)
    exact (w i).trans (congrArg (fun u : ℂ => u • b i) z)
  exact ⟨⟨I,b,r,t,j,fun _ p => PowerTail.powers (WaveTail.rapid a bd m bg) b.orthonormal j t p⟩⟩

variable {d g} (s : Decomposition d g)

theorem trace :
    HasSum s.level (volume.real D * (unitMass E * volume.real Γ)) := by
  have w := (first d g s.basis).mapL Complex.reCLM
  refine w.congr_fun fun i => ?_
  rw [FourierTrace.diagonal,s.eigen,inner_smul_right,inner_self_eq_norm_sq_to_K,
    s.basis.orthonormal.norm_eq_one,RCLike.ofReal_one,one_pow,mul_one]
  rfl

theorem count (a : MeasurableSet D) (m : MeasurableSet Γ) :
    HasSum (fun i => s.level i * (1-s.level i)) (variance D Γ) := by
  have w := (variance_sum d g s.basis a m).mapL Complex.reCLM
  refine w.congr_fun fun i => ?_
  let T := FourierTrace.correlation d g
  have v : (T^2) (s.basis i) = T (T (s.basis i)) := by rw [sq]; rfl
  rw [FourierTrace.diagonal,fluctuation,sub_apply,v,s.eigen,map_smul,s.eigen,inner_sub_right,
    inner_smul_right,inner_smul_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    s.basis.orthonormal.norm_eq_one,RCLike.ofReal_one,one_pow,mul_one]
  change _ = ((s.level i:ℂ) - (s.level i:ℂ)*s.level i).re
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

end Continuum.FermiSpectrum
