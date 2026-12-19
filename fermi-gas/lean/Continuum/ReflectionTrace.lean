module

public import Continuum.OppositeSea

/-!
# Trace invariance under reflection of one window
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (test price)
open Continuum.RankBound (Cost)
open Continuum.CutTrace (Represents)
open Continuum.MixedReduction (Functional)
open Continuum.VarianceResolvent (variance)
open Continuum.EntropyBudget (Controlled)
open Continuum.Band (Window Dom kernel)
open Continuum.OrthogonalJoin (embed)
open scoped NNReal Pointwise ENNReal
open Continuum.Band (data)
open Continuum.UnitShell (tile)
open Continuum.ScaledMixed (scale)
open Continuum.CountKernel (unitMass)
open Continuum.TraceExcess (value excess weight)
open Continuum.VolumeTransport (Valid pull)
open Continuum.FourierRows (wave)
open scoped ComplexConjugate
open Continuum.FourierTrace (transform)
open Continuum.Band (finite)
open Continuum.CutTrace (Profile)
namespace Continuum.ReflectionTrace

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

variable (D Γ Y : Window E)

def overlap (f : ℝ → ℝ) (i : (data D Γ).I) (j : (data D Y).I) :=
  f ((data D Γ).level i) * ‖⟪star ((data D Γ).basis i),(data D Y).basis j⟫_ℂ‖^2

theorem rows (f : ℝ → ℝ) (i : (data D Γ).I) :
    HasSum (overlap D Γ Y f i) (f ((data D Γ).level i)) := by
  have h := HilbertRows.parseval (data D Y).basis (star ((data D Γ).basis i))
  rw [FourierPairing.length,(data D Γ).basis.orthonormal.norm_eq_one,one_pow] at h
  have k := h.mul_left (f ((data D Γ).level i))
  rw [mul_one] at k
  exact k

theorem commute (f : ℝ → ℝ) (i : (data D Γ).I) (j : (data D (scale Γ (-1))).I) :
    overlap D Γ (scale Γ (-1)) f i j = overlap D (scale Γ (-1)) Γ f j i := by
  rw [overlap,overlap,FourierPairing.transposed (data D (scale Γ (-1)) |>.basis j)]
  by_cases p : (data D Γ).level i = (data D (scale Γ (-1))).level j
  · rw [p]
  have e : kernel D (scale Γ (-1)) (star ((data D Γ).basis i)) =
      (((data D Γ).level i:ℝ):ℂ) • star ((data D Γ).basis i) := by
    rw [OppositeSea.intertwine,Band.kernel,(data D Γ).eigen,FourierPairing.conjugate]
  rw [SpectralAction.orthogonal (FermiSpectrum.symmetric _ _) e
    ((data D (scale Γ (-1))).eigen j) p]
  simp

theorem reflected {f : ℝ → ℝ} (h : Profile.{u} f) :
    Band.trace D Γ f = Band.trace D (scale Γ (-1)) f := by
  let Z := scale Γ (-1)
  let s := data D Γ
  let t := data D Z
  let w : s.I × t.I → ℝ := Function.uncurry (overlap D Γ Z (fun x => |f x|))
  have p : 0 ≤ w := fun ⟨i,j⟩ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have g := (h.sum s.level s.interval s.powers).abs
  have q : Summable w := (summable_prod_of_nonneg p).mpr
    ⟨fun i => (rows D Γ Z (fun x => |f x|) i).summable,
      g.congr (fun i => (rows D Γ Z (fun x => |f x|) i).tsum_eq.symm)⟩
  have r : Summable (Function.uncurry (overlap D Γ Z f)) := by
    apply q.of_norm_bounded
    intro ⟨i,j⟩
    simp only [w,Function.uncurry_apply_pair,overlap,Real.norm_eq_abs,abs_mul,abs_pow,abs_norm]
    exact le_rfl
  calc
    _ = ∑' i, ∑' j, overlap D Γ Z f i j := tsum_congr (fun i => (rows D Γ Z f i).tsum_eq.symm)
    _ = ∑' j, ∑' i, overlap D Γ Z f i j := (Summable.tsum_comm (f := overlap D Γ Z f) r).symm
    _ = ∑' j, ∑' i, overlap D Z Γ f j i := tsum_congr fun j => tsum_congr fun i => commute D Γ f i j
    _ = _ := tsum_congr fun j => (rows D Z Γ f j).tsum_eq

theorem even (h : 0 < α) : value α (scale D (-1)) Γ = value α D Γ := by
  rw [ScalarChange.dilation (by norm_num : (-1:ℝ) ≠ 0) h,TraceExcess.value,TraceExcess.value,
    excess,excess,← reflected D Γ (CutTrace.entropy h),← reflected D Γ CutTrace.fluctuation]

end Continuum.ReflectionTrace
