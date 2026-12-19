module

public import Dipolar.GibbsEnergy
public import Dipolar.FiniteFilter
public import Thermal.WeakLimit

/-!
# A square-lattice power law and its finite energy differences
-/

@[expose] public section
noncomputable section
open Dipolar.Stationary Dipolar.GibbsEnergy
open Dipolar.PlaneKernel (Site radiusSq)
open Thermal.SquareSignal (Plane rad_sq)
open Thermal.Grid (rad rad_nn physical physical_sum)

structure Dipolar.Exponent where
  s : ℝ
  gt : 5/2 < s
namespace Dipolar.Exponent

def cube : Exponent := ⟨3,by norm_num⟩

variable (P : Exponent)

theorem dim : ((2:ℕ) : ℝ) < P.s := by norm_num; linarith [P.gt]

theorem pos : 0 < P.s := by linarith [P.gt]

def interaction (a : Site) := radiusSq a ^ (-(P.s/2))

def coupling (J : ℝ) (a : Site) := P.interaction a - OpenHamiltonian.exchange J a

def difference (J : ℝ) (F : Finset Site) (x y : Config) :=
  (∑' a, P.coupling J a * FiniteChange.loss F x y a) / 2

def effective (S : Finset Site) := FiniteFilter.series S P.interaction 5
def rest (S : Finset Site) := FiniteFilter.iterate S P.interaction 5

theorem decomposition (S : Finset Site) (a : Site) :
    P.interaction a = FiniteFilter.average S (P.effective S) a + P.rest S a :=
  FiniteFilter.split S P.interaction 5 a

def potential := Thermal.WeakLimit.inversePower P.dim

def bulk (f : Site → ℝ) (J : ℝ) :=
  (∑' a, P.interaction a * f a) / 2 - J * (f (1,0) + f (0,1))

theorem origin : P.interaction 0 = 0 := by
  simp [interaction,radiusSq,Real.zero_rpow (show -(P.s/2) ≠ 0 by linarith [P.pos])]

theorem nonnegative (a : Site) : 0 ≤ P.interaction a := by
  unfold interaction radiusSq
  positivity

theorem radial (i : Plane) : P.interaction (point i) = rad i ^ (-P.s) := by
  have a : radiusSq (point i) = rad i ^ 2 := (rad_sq i).symm
  rw [interaction,a,← Real.rpow_natCast_mul (rad_nn _)]
  congr 1
  push_cast
  ring

theorem kernel (J : ℝ) (i : Plane) :
    physical 2 P.s J i = P.coupling J (point i) := by
  have a : radiusSq (point i) = rad i ^ 2 := (rad_sq i).symm
  have b : point i ∈ OpenHamiltonian.bonds ↔ rad i = 1 := by
    rw [OpenHamiltonian.nearest,a]
    constructor
    · intro h; nlinarith [rad_nn i]
    · intro h; rw [h]; norm_num
  simp only [physical,coupling,P.radial,OpenHamiltonian.exchange,b]

theorem reflection (J : ℝ) (a : Site) : P.coupling J (-a) = P.coupling J a := by
  simp only [coupling,interaction,OpenHamiltonian.exchange,OpenHamiltonian.nearest,
    radiusSq,Prod.fst_neg,Prod.snd_neg,Int.cast_neg,neg_sq]

theorem coupling_sum (J : ℝ) : Summable (P.coupling J) := by
  have h := physical_sum 2 J (q := P.s-1) (by linarith [P.dim])
  apply point.toEquiv.summable_iff.mp
  rw [sub_add_cancel] at h
  exact h.of_abs.congr (P.kernel J)

theorem summable : Summable P.interaction := by
  exact (P.coupling_sum 0).congr fun a => by simp [coupling,OpenHamiltonian.exchange]

theorem converges (J : ℝ) (F : Finset Site) (x y : Config) :
    Summable (fun a => P.coupling J a * FiniteChange.loss F x y a) := by
  apply ((P.coupling_sum J).norm.mul_right (F.card * (4:ℝ))).of_norm_bounded
  intro a
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (FiniteChange.bound _ _ _ _) (norm_nonneg _)

end Dipolar.Exponent
