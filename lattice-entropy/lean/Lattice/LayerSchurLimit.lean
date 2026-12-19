module

public import Lattice.LayerSchurFejer
public import Lattice.SectorInverseTilt
public import Lattice.LayerSlopeStrong

/-!
# Passage through uniformly invertible half-space compressions

Strong convergence, uniform exponential bounds and uniform rotated
coercivity suffice to pass the finite convolution identity to its limit.
-/

@[expose] public section
noncomputable section
open scoped lp ENNReal ComplexConjugate InnerProductSpace Classical
open Set Filter Topology MeasureTheory ContinuousLinearMap UnitAddTorus
open NormedSpace (exp)
namespace Lattice.LayerSchur

open SectorInverse LayerSlope

theorem strong_apply_bounded {G α : Type*} {l : Filter α}
    {A : α → LayerFactor.Operator G} {B : LayerFactor.Operator G}
    {u : α → LayerFactor.Space G} {v : LayerFactor.Space G} {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ n, ‖A n‖ ≤ M) (hu : Tendsto u l (𝓝 v))
    (ha : ∀ x, Tendsto (fun n => A n x) l (𝓝 (B x))) :
    Tendsto (fun n => A n (u n)) l (𝓝 (B v)) := by
  rw [Metric.tendsto_nhds] at hu ⊢
  intro ε hp
  have h₁ := hu (ε/(2*(M+1))) (by positivity)
  have h₂ := Metric.tendsto_nhds.mp (ha v) (ε/2) (by positivity)
  filter_upwards [h₁,h₂] with n hn hnb
  have hL : dist (A n (u n)) (A n v) ≤ M * dist (u n) v := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact (A n).le_of_opNorm_le (bound n) _
  have hsmall : M * dist (u n) v ≤ ε/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*(M+1))).mp hn.le
    nlinarith [dist_nonneg (x := u n) (y := v)]
  exact (dist_triangle _ (A n v) _).trans_lt (by linarith)

theorem exp_bound {G : Type*} (A : LayerFactor.Operator G) (h : ‖A‖ ≤ 1) (z : ℂ) :
    ‖exp (z • A)‖ ≤ Real.exp ‖z‖ := by
  apply opNorm_le_bound _ (Real.exp_pos _).le
  intro x
  let f (n : ℕ) := ((n.factorial:ℂ)⁻¹*z^n) • ((A^n) x)
  let b (n : ℕ) := (‖z‖^n/(n.factorial:ℝ))*‖x‖
  have hs := NormedSpace.expSeries_div_hasSum_exp ‖z‖
  have hb : HasSum b (exp ‖z‖ * ‖x‖) := hs.mul_right ‖x‖
  have hbnd (n : ℕ) : ‖f n‖ ≤ b n := by
    dsimp only [f,b]
    rw [norm_smul,norm_mul,norm_inv,norm_pow,Complex.norm_natCast,div_eq_mul_inv,mul_comm (‖z‖^n)]
    exact mul_le_mul_of_nonneg_left (pow_apply_bound A h n x) (by positivity)
  have hf : Summable (fun n => ‖f n‖) := hb.summable.of_nonneg_of_le (fun n => norm_nonneg _) hbnd
  rw [exponential_apply_series]
  change ‖∑' n, f n‖ ≤ _
  exact (norm_tsum_le_tsum_norm hf).trans
    ((hf.tsum_le_tsum hbnd hb.summable).trans_eq (hb.tsum_eq.trans (by rw [Real.exp_eq_exp_ℝ])))

variable {d : Type*} [Fintype d]
open Symbol FejerSymbol LatticeFourier

theorem limit_elimination {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (φ : (d → ℤ) →+ ℝ) (z w : ℂ) (c : ℝ) (hc : c ≤ w.re)
    (sector : ∀ n : ℕ, Sector (exp (z • op (approx_occupation ha n))) w c) :
    SiteMask.mask (LayerFactor.layer φ) *
        Schur (SiteMask.mask (LayerFactor.strict φ)) (exp (z • op ha)) *
        SiteMask.mask (LayerFactor.layer φ) =
      SiteMask.mask (LayerFactor.layer φ) *
        exp (z • (SiteMask.mask (LayerFactor.layer φ) * op ha * SiteMask.mask (LayerFactor.layer φ))) *
        SiteMask.mask (LayerFactor.layer φ) := by
  let P := SiteMask.mask (LayerFactor.strict φ)
  let Q := SiteMask.mask (LayerFactor.layer φ)
  let T (n : ℕ) := op (approx_occupation ha n)
  let T₀ := op ha
  let A (n : ℕ) := exp (z • T n)
  let A₀ := exp (z • T₀)
  have tbound (n : ℕ) : ‖T n‖ ≤ 1 := op_norm _
  have abound (n : ℕ) : ‖A n‖ ≤ Real.exp ‖z‖ := exp_bound (T n) (tbound n) z
  have limitA (x : Space d) : Tendsto (fun n : ℕ => A n x) atTop (𝓝 (A₀ x)) :=
    strong_exp_limit (strong_fejer ha) tbound z x
  have sector₀ : Sector A₀ w c := sector_limit sector limitA
  have pself : adjoint P = P := ContinuousLinearMap.isSelfAdjoint_iff'.mp (SiteMask.selfAdjoint _)
  have psquare : P*P=P := SiteMask.square _
  have sectorD (n : ℕ) : Sector (diagonal P (A n)) w c :=
    sector_padded (sector n) pself psquare hc
  have sectorD₀ : Sector (diagonal P A₀) w c := sector_padded sector₀ pself psquare hc
  have limitD (x : Space d) :
      Tendsto (fun n : ℕ => diagonal P (A n) x) atTop (𝓝 (diagonal P A₀ x)) := by
    exact (tendsto_const_nhds (x := x - P x)).add ((P.continuous.tendsto _).comp (limitA (P x)))
  have limitI (x : Space d) : Tendsto (fun n : ℕ => Ring.inverse (diagonal P (A n)) x)
      atTop (𝓝 (Ring.inverse (diagonal P A₀) x)) := tendsto_inverse sectorD sectorD₀ limitD x
  have limitSchur (x : Space d) :
      Tendsto (fun n : ℕ => Schur P (A n) x) atTop (𝓝 (Schur P A₀ x)) := by
    have h₁ := (P.continuous.tendsto _).comp (limitA x)
    have h₂ := strong_apply_bounded (inv_nonneg.mpr sector₀.positive.le)
      (fun n => norm_inverse_le (sectorD n)) h₁ limitI
    have h₃ := (P.continuous.tendsto _).comp h₂
    have h₄ := strong_apply_bounded (Real.exp_pos _).le abound h₃ limitA
    exact (limitA x).sub h₄
  have qbound (n : ℕ) : ‖Q * T n * Q‖ ≤ 1 := by
    have q : ‖Q‖ ≤ 1 := SiteMask.norm_mask_le _
    have qt : ‖Q * T n‖ ≤ 1 := (norm_mul_le _ _).trans
      (by simpa only [one_mul] using mul_le_mul q (tbound n) (norm_nonneg _) zero_le_one)
    exact (norm_mul_le _ _).trans (by simpa only [one_mul] using mul_le_mul qt q (norm_nonneg _) zero_le_one)
  have limitQTQ (x : Space d) : Tendsto (fun n : ℕ => (Q * T n * Q) x)
      atTop (𝓝 ((Q * T₀ * Q) x)) :=
    (Q.continuous.tendsto _).comp (strong_fejer ha (Q x))
  have limitR (x : Space d) : Tendsto (fun n => exp (z • (Q * T n * Q)) x)
      atTop (𝓝 (exp (z • (Q * T₀ * Q)) x)) := strong_exp_limit limitQTQ qbound z x
  have identity (n : ℕ) : Q * Schur P (A n) * Q = Q * exp (z • (Q * T n * Q)) * Q := by
    have h := finite_elimination φ (support d n) (coeff (approx a n))
      (fun h hh => vanishes_outside ha n hh) (Symbol.hermitian _) z
    rw [LayerFactor.convolution_eq_op (approx_occupation ha n) _ (fun h hh => vanishes_outside ha n hh)] at h
    exact h (isUnit (sectorD n))
  apply ContinuousLinearMap.ext
  intro x
  change Q (Schur P A₀ (Q x)) = Q (exp (z • (Q * T₀ * Q)) (Q x))
  apply tendsto_nhds_unique ((Q.continuous.tendsto _).comp (limitSchur (Q x)))
  apply ((Q.continuous.tendsto _).comp (limitR (Q x))).congr
  intro n
  exact (DFunLike.congr_fun (identity n) x).symm

end Lattice.LayerSchur
