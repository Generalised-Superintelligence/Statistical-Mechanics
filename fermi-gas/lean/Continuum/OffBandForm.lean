module

public import Continuum.OffBandFormIntegrability

/-!
# The logarithmic kernel of the exterior Cauchy form
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate
open Continuum.Band (Dom)
open Continuum.RoundWindow (reference)
open Continuum.HalfPhase (μ square Test)
open Continuum.OffBandLog (band ell divided kernel)
namespace Continuum.OffBandForm

local notation "Γ" => (reference ℝ)

def coefficient : ℂ := Complex.I / (↑(2 * Real.pi):ℂ)
def scale : ℂ := Complex.ofReal (1/(4*Real.pi^2))

def exteriorFormula (f : Dom Γ) (x : ℝ) : ℂ :=
  coefficient * ∫ p, f p / ((x-p:ℝ):ℂ) ∂μ

theorem square_coefficient : conj coefficient * coefficient = scale := by
  unfold coefficient scale
  rw [map_div₀,Complex.conj_I,Complex.conj_ofReal]
  calc
    _ = -(Complex.I*Complex.I) / (↑(2*Real.pi):ℂ)^2 := by ring
    _ = _ := by
      rw [Complex.I_mul_I,neg_neg,← Complex.ofReal_pow,
        show (2*Real.pi)^2 = 4*Real.pi^2 by ring,Complex.ofReal_div,Complex.ofReal_one]

theorem product_row (f g : Dom Γ) (x : ℝ) :
    conj (exteriorFormula f x) * exteriorFormula g x =
      scale * ∫ pq, joint f g (pq,x) ∂square := by
  simp only [exteriorFormula,map_mul,← integral_conj]
  calc
    _ = (conj coefficient * coefficient) *
        ((∫ p, conj (f p / ((x-p:ℝ):ℂ)) ∂μ) *
          (∫ q, g q / ((x-q:ℝ):ℂ) ∂μ)) := by ring
    _ = scale *
      (∫ pq : ℝ × ℝ, conj (f pq.1 / ((x-pq.1:ℝ):ℂ)) *
        (g pq.2 / ((x-pq.2:ℝ):ℂ)) ∂square) := by
      rw [square_coefficient]
      congr 1
      symm
      exact integral_prod_mul (fun p : ℝ => conj (f p / ((x-p:ℝ):ℂ)))
        (fun q : ℝ => g q / ((x-q:ℝ):ℂ))
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun pq => by
        change conj (f pq.1 / ((x-pq.1:ℝ):ℂ)) *
          (g pq.2 / ((x-pq.2:ℝ):ℂ)) =
            Complex.ofReal (1 / ((x-pq.1)*(x-pq.2))) * (conj (f pq.1) * g pq.2)
        rw [map_div₀,Complex.conj_ofReal,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul]
        simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
        ring

theorem exterior_form (f g : Dom Γ) (hf : Test f) (hg : Test g) :
    (∫ x in (reference ℝ).regionᶜ, conj (exteriorFormula f x) * exteriorFormula g x) =
      ∫ pq : ℝ × ℝ, Complex.ofReal (divided pq.1 pq.2 / (4*Real.pi^2)) *
        (conj (f pq.1) * g pq.2) ∂square := by
  change (∫ x, conj (exteriorFormula f x) * exteriorFormula g x ∂ν) = _
  simp_rw [product_row]
  rw [integral_const_mul, ← integral_integral_swap (f := fun pq x => joint f g (pq,x))
    (joint_integrable hf hg), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [pairs_ae] with pq h
  have k : (∫ x, kernel pq.1 pq.2 x ∂ν) = divided pq.1 pq.2 := by
    change (∫ x in (reference ℝ).regionᶜ, kernel pq.1 pq.2 x) = _
    rw [HalfPhase.region]
    exact OffBandLog.integral_kernel h.1 h.2.1 h.2.2
  change scale * (∫ x, (kernel pq.1 pq.2 x : ℂ) * (conj (f pq.1) * g pq.2) ∂ν) = _
  rw [integral_mul_const,integral_complex_ofReal,k,scale,← mul_assoc,← Complex.ofReal_mul]
  congr 2
  ring

end Continuum.OffBandForm
