module

public import Continuum.RenyiStrip

/-!
# Resolvent representation of the actual scalar Rényi entropy
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Complex (I)
open Continuum.SimplePole
open Continuum.FermiLog (soft fill)
open Continuum.LogisticContour (Test)
open Continuum.LogisticTransform
namespace Continuum.RenyiTransform

variable {t α : ℝ}

theorem soft_real (x : ℝ) : soft (x:ℂ) = ((Real.log (1+Real.exp x):ℝ):ℂ) := by
  rw [Complex.ofReal_log (by positivity),Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_exp]
  rfl

theorem log_real (k : t ∈ Ioo (0:ℝ) 1) :
    soft (logit t) = -((Real.log (1-t):ℝ):ℂ) := by
  rw [soft_real,inverse k,show 1+t/(1-t) = (1-t)⁻¹ by
    have l := (sub_pos.mpr k.2).ne'
    field_simp
    ring, Real.log_inv,Complex.ofReal_neg]

theorem fill_real (k : t ∈ Ioo (0:ℝ) 1) : fill (logit t) = (t:ℂ) := by
  have l := (sub_pos.mpr k.2).ne'
  have h : (t/(1-t))/(1+t/(1-t))=t := by field_simp; ring
  rw [fill,← Complex.ofReal_exp,inverse k]
  exact_mod_cast h

theorem scaled (k : t ∈ Ioo (0:ℝ) 1) (α : ℝ) :
    soft ((α:ℂ)*logit t) = (Real.log (t^α+(1-t)^α):ℂ) -
      (α:ℂ)*Real.log (1-t) := by
  have l := sub_pos.mpr k.2
  have p := Real.rpow_pos_of_pos k.1 α
  have q := Real.rpow_pos_of_pos l α
  have j : Real.exp (α*logit t) = t^α/(1-t)^α := by
    rw [mul_comm,Real.exp_mul,inverse k,Real.div_rpow k.1.le l.le]
  rw [← Complex.ofReal_mul,soft_real,j,show 1+t^α/(1-t)^α =
    (t^α+(1-t)^α)/(1-t)^α by rw [add_div,div_self q.ne',add_comm],
    Real.log_div (add_pos p q).ne' q.ne',Real.log_rpow l,Complex.ofReal_sub,Complex.ofReal_mul]

theorem value (k : t ∈ Ioo (0:ℝ) 1) (α : ℝ) :
    RenyiStrip.H α (logit t) = (Renyi.entropy α t : ℂ) := by
  unfold RenyiStrip.H Renyi.entropy
  split
  · rw [log_real k,fill_real k,logit,Real.log_div k.1.ne' (sub_pos.mpr k.2).ne']
    push_cast
    ring
  rw [scaled k,log_real k]
  push_cast
  ring

theorem formula (h : 0 < α) :
    ∃ δ b C, Test (RenyiStrip.H α) δ b C ∧
      ∀ t ∈ Ioo (0:ℝ) 1,
      (∫ x, path (RenyiStrip.H α) δ (δ-Real.pi) t x) -
        (∫ x, path (RenyiStrip.H α) (-δ) (Real.pi-δ) t x) =
      2*Real.pi*I*(Renyi.entropy α t:ℂ) := by
  obtain ⟨δ,b,C,e⟩ := RenyiStrip.test h
  refine ⟨δ,b,C,e,?_⟩
  intro t k
  rw [LogisticTransform.formula e k, value k]

end Continuum.RenyiTransform
