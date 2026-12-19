module

public import Thermal.SpinLimit

/-!
# Changing the units of the magnetic field and the power-law interaction
-/

@[expose] public section
noncomputable section
open Filter Topology Finset
open Thermal.Grid
open Thermal.Replica
namespace Thermal.FieldStrength

variable {d L : ℕ} {g J s B β : ℝ}

def interaction (d : ℕ) (s J g : ℝ) (z : Site d) :=
  g * rad z ^ (-s) - if rad z = 1 then J else 0

theorem scale (p : 0 < g) (z : Site d) :
    interaction d s J g z = g * physical d s (J/g) z := by
  unfold interaction physical
  split
  · field_simp
  · ring

theorem outer (p : 0 < g) (η : Spins (Site d)) (i : Box d L) :
    cross (interaction d s J g) η i = g * cross (physical d s (J/g)) η i := by
  simp only [cross,scale p,mul_assoc,tsum_mul_left]

theorem score_scale (p : 0 < g) (η : Spins (Site d)) (σ : Spins (Box d L)) :
    exteriorScore (interaction d s J g) L η B σ =
      g * exteriorScore (physical d s (J/g)) L η (B/g) σ := by
  have pair (x y : Box d L) :
      matrix (interaction d s J g) L x y * Cuts.pair σ x y =
        g * (matrix (physical d s (J/g)) L x y * Cuts.pair σ x y) := by
    rw [matrix,matrix,scale p,mul_assoc]
  have ext (x : Box d L) :
      Cuts.sign σ x * cross (interaction d s J g) η x =
        g * (Cuts.sign σ x * cross (physical d s (J/g)) η x) := by
    rw [outer p,mul_left_comm]
  simp only [exteriorScore,score,pair,ext,← mul_sum]
  field_simp

theorem partition (p : 0 < g) (η : Spins (Site d)) :
    Gibbs.Z β (exteriorScore (interaction d s J g) L η B) =
      Gibbs.Z (β*g) (exteriorScore (physical d s (J/g)) L η (B/g)) := by
  simp only [Gibbs.Z,score_scale p,mul_assoc]

theorem pressure (p : 0 < g) (η : Spins (Site d)) :
    exteriorPressure (interaction d s J g) β B η L =
      g * exteriorPressure (physical d s (J/g)) (β*g) (B/g) η L := by
  rw [exteriorPressure,exteriorPressure,Gibbs.free,Gibbs.free,partition p]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem mean (p : 0 < g) (η : Spins (Site d)) :
    exteriorMean (interaction d s J g) β B η L =
      exteriorMean (physical d s (J/g)) (β*g) (B/g) η L := by
  simp only [exteriorMean,Gibbs.avg,Gibbs.weight,partition p,score_scale p,mul_assoc]

theorem ground (p : 0 < g) (η : Spins (Site d)) :
    exteriorGround (interaction d s J g) B η L =
      g * exteriorGround (physical d s (J/g)) (B/g) η L := by
  rw [exteriorGround,exteriorGround,← mul_div_assoc]
  congr 1
  let H := exteriorScore (interaction d s J g) L η B
  let H' := exteriorScore (physical d s (J/g)) L η (B/g)
  obtain ⟨x,hx,a⟩ := exists_mem_eq_sup' univ_nonempty H
  obtain ⟨y,hy,b⟩ := exists_mem_eq_sup' univ_nonempty H'
  change best H = g * best H'
  apply le_antisymm
  · rw [show best H = H x from a,show H x = g * H' x from score_scale p η x]
    exact mul_le_mul_of_nonneg_left (le_sup' H' hx) p.le
  · rw [show best H' = H' y from b,← show H y = g * H' y from score_scale p η y]
    exact le_sup' H hy

#print axioms pressure
#print axioms ground

end Thermal.FieldStrength
