module

public import Lattice.PulseBand

/-!
# The change of energy coordinates for bounded signed functions
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open scoped Classical ContDiff
open Lattice.PulseKernel (edge jump value remainder)
open Lattice.Pulse (decay)
open Lattice.PulseBounds (Model)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.PulseLine (phi mass mass_nonneg)
open Lattice.PulseIntegral (total density majorant dominate)
open scoped RealInnerProductSpace Lattice.Symbol Lattice.Angular ENNReal
open UnitAddTorus
open Lattice.LevelChart (Coordinates lift)
open Lattice.ThresholdVariance (shift)
open Continuum.ThresholdBand (slope Chart)
open Continuum.Directions (Sphere)
open Lattice.PulseBand (sample scaled tails bounded)
namespace Lattice.PulseSigned

variable {A B : ℝ} {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {d : Type*} [Fintype d] {σ : Measure X} {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)} {g : Ω → ℝ}
    {q : EuclideanSpace ℝ d → Ω → ℝ} {K r : ℝ}

def part (A t : ℝ) := max t 0/A

theorem split (p : 1 ≤ A) (t : ℝ) : A*(part A t-part A (-t)) = t := by
  have a : 0 < A := by linarith
  rw [part,part,← sub_div,mul_div_cancel₀ _ a.ne']
  rcases le_total t 0 with j|j
  · rw [max_eq_right j,max_eq_left (neg_nonneg.mpr j)]
    ring
  · rw [max_eq_left j,max_eq_right (neg_nonpos.mpr j),sub_zero]

theorem range (p : 1 ≤ A) {t : ℝ} (u : |t| ≤ A) : part A t ∈ Icc (0:ℝ) 1 := by
  have a : 0 < A := by linarith
  exact ⟨div_nonneg (le_max_right ..) a.le,
    (div_le_one a).mpr (max_le ((le_abs_self _).trans u) a.le)⟩

theorem part_integrable (p : 1 ≤ A) {w f : ℝ → ℝ} (m : Measurable w) (n : Measurable f)
    (i : Integrable (fun s => w s * f s)) :
    Integrable (fun s => w s * part A (f s)) := by
  refine i.mono ((m.mul ((n.max measurable_const).div_const A)).aestronglyMeasurable)
    (ae_of_all _ ?_)
  intro s
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,part,abs_of_nonneg
    (div_nonneg (le_max_right ..) (zero_le_one.trans p))]
  exact mul_le_mul_of_nonneg_left ((div_le_self (le_max_right ..) p).trans
    (max_le (le_abs_self _) (abs_nonneg _))) (abs_nonneg _)

theorem expand (a : Chart μ σ S g q K r) {f : Ω → ℝ} (m : Measurable f) (p : 1 ≤ A)
    (b : ∀ z, |f z| ≤ A)
    (i : ∀ x, Integrable (fun s => a.jac x s*f (a.point x s))) :
    Integrable (fun x => ∫ s, a.jac x s*f (a.point x s)) σ ∧
    (∫ z, f z ∂μ)/2 = (∫ z, f z ∂a.outside) +
      ∫ x, ∫ s, a.jac x s*f (a.point x s) ∂volume ∂σ := by
  let _ := a.compact
  let P (z : Ω) := part A (f z)
  let N (z : Ω) := part A (-f z)
  have pm : Measurable P := (m.max measurable_const).div_const _
  have nm : Measurable N := (m.neg.max measurable_const).div_const _
  have pb (z) : P z ∈ Icc (0:ℝ) 1 := range p (b z)
  have nb (z) : N z ∈ Icc (0:ℝ) 1 := range p (by rw [abs_neg]; exact b z)
  have step (ν : Measure Ω) [IsFiniteMeasure ν] :
      (∫ z, f z ∂ν) = A*((∫ z, P z ∂ν)-(∫ z, N z ∂ν)) := by
    have u : Integrable P ν := (integrable_const (1:ℝ)).mono' pm.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (pb z).1]; exact (pb z).2)
    have v : Integrable N ν := (integrable_const (1:ℝ)).mono' nm.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (nb z).1]; exact (nb z).2)
    rw [← integral_sub u v,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => (split p (f z)).symm)
  have line (x) : (∫ s, a.jac x s*f (a.point x s)) =
      A*((∫ s, a.jac x s*P (a.point x s))-(∫ s, a.jac x s*N (a.point x s))) := by
    have u := part_integrable p (a.measurable x) (m.comp (a.coordinate x)) (i x)
    have v := part_integrable p (a.measurable x) (m.neg.comp (a.coordinate x))
      (by simpa only [Function.comp_def,Pi.neg_def,mul_neg] using (i x).neg)
    change Integrable (fun s => a.jac x s * P (a.point x s)) at u
    change Integrable (fun s => a.jac x s * N (a.point x s)) at v
    rw [← integral_sub u v,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only [P,N]
    linear_combination -a.jac x s * split p (f (a.point x s))
  obtain ⟨ip,hp⟩ := a.volume P pm pb
  obtain ⟨ine,hn⟩ := a.volume N nm nb
  simp_rw [line]
  refine ⟨(ip.sub ine).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub ip ine,step μ,step a.outside]
  linear_combination A*hp - A*hn

end Lattice.PulseSigned
