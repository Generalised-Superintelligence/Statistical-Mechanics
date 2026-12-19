module

public import Lattice.WaveData

/-!
# The Fourier multiplier of a box average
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
open Lattice.WavePacket (On poly)
open scoped Pointwise
namespace Lattice.BoxSeries

variable {d : Type*} [Fintype d] {H : ℕ}

def index (i : d → Fin H) : Grid d := fun j => (i j : ℕ)

def block (d : Type*) [Fintype d] (H : ℕ) := Finset.univ.image (index (d:=d) (H:=H))

omit [Fintype d] in
theorem injective : Function.Injective (index (d:=d) (H:=H)) := by
  intro x y h
  funext j
  exact Fin.ext (Int.ofNat_inj.mp (congrFun h j))

theorem card (d : Type*) [Fintype d] (H : ℕ) : (block d H).card = H^Fintype.card d := by
  rw [block,Finset.card_image_of_injective _ injective, Finset.card_univ]
  simp

theorem radius {i : Grid d} (h : i ∈ block d H) : ‖i‖ ≤ H := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  intro j
  rw [index, Int.norm_natCast]
  exact Nat.cast_le.mpr (v j).isLt.le

def dir (H : ℕ) (t : UnitAddCircle) : ℂ :=
  (H:ℂ)⁻¹ * ∑ j : Fin H, fourier (-((j:ℕ):ℤ)) t

def multiplier (H : ℕ) (t : UnitAddTorus d) : ℂ :=
  ((H:ℂ)^Fintype.card d)⁻¹ * ∑ i ∈ block d H, mFourier (-i) t

theorem factors (H : ℕ) (t : UnitAddTorus d) :
    multiplier H t = ∏ j, dir H (t j) := by
  rw [multiplier,block,Finset.sum_image injective.injOn]
  simp only [dir,Finset.prod_mul_distrib,Finset.prod_const, Finset.card_univ,inv_pow]
  rw [Fintype.prod_sum (fun i (j : Fin H) => fourier (-((j:ℕ):ℤ)) (t i))]
  rfl

theorem norm_one (t : UnitAddCircle) (j : ℤ) : ‖fourier j t‖ = 1 := by
  rw [fourier_apply,Circle.norm_coe]

theorem dir_unit (hp : 0 < H) (t : UnitAddCircle) : ‖dir H t‖ ≤ 1 := by
  have hh : 0 < (H:ℝ) := by positivity
  rw [dir,norm_mul,norm_inv,Complex.norm_natCast, inv_mul_le_iff₀ hh]
  refine (norm_sum_le _ _).trans ?_
  simp

theorem telescope (t : UnitAddCircle) (H : ℕ) :
    (∑ i : Fin H, fourier (-((i:ℕ):ℤ)) t) * (1-fourier (-1) t) =
      1 - fourier (-(H:ℤ)) t := by
  let f := fun n : ℕ => fourier (-(n:ℤ)) t
  rw [Fin.sum_univ_eq_sum_range f H, Finset.sum_mul]
  have u (i : ℕ) : f i * (1-fourier (-1) t) = f i - f (i+1) := by
    unfold f
    rw [mul_sub,mul_one,← fourier_add,Nat.cast_add,Nat.cast_one,neg_add]
  simp_rw [u,Finset.sum_range_sub']
  simp only [f,Nat.cast_zero,neg_zero,fourier_zero]

theorem dir_decay (_hp : 0 < H) (t : UnitAddCircle) :
    ‖dir H t‖ * ‖fourier 1 t - 1‖ ≤ 2/(H:ℝ) := by
  have e : ‖fourier 1 t - 1‖ = ‖1 - fourier (-1) t‖ := by
    rw [norm_sub_rev, fourier_neg, ← RCLike.norm_conj (1 - fourier 1 t)]
    simp
  rw [e,← norm_mul,dir,mul_assoc,telescope,norm_mul,norm_inv,
    Complex.norm_natCast,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sub_le _ _).trans (by rw [norm_one];norm_num)

theorem unit (hp : 0 < H) (t : UnitAddTorus d) : ‖multiplier H t‖ ≤ 1 := by
  rw [factors,norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => dir_unit hp _)

theorem coordinate (hp : 0 < H) (t : UnitAddTorus d) (j : d) :
    ‖multiplier H t‖ * ‖t j‖ ≤ 1/(H:ℝ) := by
  have h : ‖multiplier H t‖ ≤ ‖dir H (t j)‖ := by
    rw [factors,norm_prod,← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => dir_unit hp _))
  have k := WaveFrequency.lower t j
  rw [mFourier_single] at k
  have v := mul_le_mul_of_nonneg_left k (norm_nonneg (dir H (t j)))
  refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_
  have p := v.trans (dir_decay hp (t j))
  rw [show (2:ℝ)/H=2*(1/(H:ℝ)) by ring] at p
  linarith [show (0:ℝ) ≤ 1 / H by positivity]

theorem decay (hp : 0 < H) (t : UnitAddTorus d) :
    ‖multiplier H t‖ * ‖t‖ ≤ 1/(H:ℝ) := by
  rcases (norm_nonneg (multiplier H t)).eq_or_lt with e|e
  · rw [← e,zero_mul]; positivity
  rw [mul_comm,← le_div_iff₀ e,pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [le_div_iff₀ e,mul_comm]
  exact coordinate hp t j

#print axioms decay

theorem series (H : ℕ) : multiplier (d:=d) H =
    poly (block d H) (fun _ => ((H:ℂ)^Fintype.card d)⁻¹) := by
  funext t
  rw [multiplier,poly,Finset.mul_sum]

theorem continuous (H : ℕ) : Continuous (multiplier (d:=d) H) := by
  rw [series]
  exact WavePacket.continuous_poly _ _

theorem square (d : Type*) [Fintype d] (hp : 0 < H) :
    (∫ t : UnitAddTorus d, ‖multiplier H t‖^2) = 1 / (H:ℝ)^Fintype.card d := by
  rw [series,WavePacket.parseval,Finset.sum_const,card,nsmul_eq_mul,norm_inv,
    norm_pow,Complex.norm_natCast,Nat.cast_pow]
  have h : 0 < (H:ℝ)^Fintype.card d := by positivity
  field_simp

#print axioms square

end Lattice.BoxSeries
