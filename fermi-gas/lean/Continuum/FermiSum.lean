module

public import Continuum.BoseSum
public import Continuum.LogisticThreshold

/-!
# Fermi integrals by subtraction of two Bose sums
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open Real (exp log)
open Continuum.BoseSum (heat potential energy mass)
namespace Continuum.FermiSum

def soft (a x : ℝ) := log (1 + heat a x)
def filled (a x : ℝ) := a*x*heat a x/(1+heat a x)
def mean (a : ℝ) := Real.pi^2/(12*a)

variable {a x : ℝ}

theorem double (a x : ℝ) : heat (2*a) x = heat a x^2 := by
  rw [heat,heat,← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem logarithm (p : 0 < a) (k : 0 < x) :
    soft a x = potential a x - potential (2*a) x := by
  obtain ⟨u,v⟩ := BoseSum.positive p k
  rw [soft,potential,potential,double]
  have m : 1-heat a x ^ 2 = (1-heat a x)*(1+heat a x) := by ring
  rw [m,Real.log_mul (sub_pos.mpr v).ne' (by positivity)]
  ring

theorem weighted (p : 0 < a) (k : 0 < x) :
    filled a x = energy a x - energy (2*a) x := by
  obtain ⟨u,v⟩ := BoseSum.positive p k
  have r := (sub_pos.mpr v).ne'
  have m : 1-heat a x ^ 2 = (1-heat a x)*(1+heat a x) := by ring
  rw [filled,energy,energy,double,m]
  generalize hy : heat a x = y at r u ⊢
  field_simp
  ring

theorem integrate (p : 0 < a) {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (e : ∀ x, 0 < x → f x = g a x - g (2*a) x)
    (l : IntegrableOn (g a) (Ioi 0) ∧ (∫ x in Ioi 0, g a x) = mass a)
    (r : IntegrableOn (g (2*a)) (Ioi (0:ℝ)) ∧
      (∫ x in Ioi 0, g (2*a) x) = mass (2*a)) :
    IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi 0, f x) = mean a := by
  have w : f =ᵐ[volume.restrict (Ioi 0)] fun x => g a x - g (2*a) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
    exact e t h
  refine ⟨(l.1.sub' r.1).congr w.symm,?_⟩
  rw [integral_congr_ae w,integral_sub l.1 r.1,l.2,r.2,mean,mass,mass]
  field_simp
  ring

theorem first (p : 0 < a) :
    IntegrableOn (soft a) (Ioi 0) ∧ (∫ x in Ioi 0, soft a x) = mean a := by
  exact integrate p (g := potential) (fun _ => logarithm p) (BoseSum.first p)
    (BoseSum.first (by positivity))

theorem second (p : 0 < a) :
    IntegrableOn (filled a) (Ioi 0) ∧ (∫ x in Ioi 0, filled a x) = mean a := by
  exact integrate p (g := energy) (fun _ => weighted p) (BoseSum.second p)
    (BoseSum.second (by positivity))

end Continuum.FermiSum
