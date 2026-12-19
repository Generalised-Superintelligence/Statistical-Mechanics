module

public import Dipolar.CellPeel
public import Dipolar.StripStep

/-!
# Changing exchange without changing the spin catalogue

An affine displacement adds a bounded local observable. The
admissible arrays, the marks and their pair interactions are fixed.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridOutside Dipolar.CellLabels
open Dipolar.OuterTile Dipolar.CellScore Dipolar.CellGas Dipolar.CellTable
open Thermal Thermal.Cavity Thermal.SecantRoot
open scoped Classical
namespace Dipolar.CellShift

variable {A Λ W Ω : Type} [Zero W] {M : CellLabels.System A Λ}

def flag (i : Bool) : ℝ := if i then 1 else 0

structure Shift (P : ℝ → Weights M W) (type : Λ → Bool) (G : ℝ) where
  nn : 1 ≤ G
  reading : Site → A → ℝ
  exact : ∀ z i x, (P z).localTerm i x = (P 0).localTerm i x + z * reading i x
  base : ∀ q i, reading i (M.pure q i) = flag (type q)
  ref : ∀ z q, (P z).pure q = z * flag (type q)
  norm : ∀ q i x, |reading i x - flag (type q)| ≤ G
  marks : ∀ z, (P z).mark = (P 0).mark
  pairs : ∀ z, (P z).pair = (P 0).pair

variable {P : ℝ → Weights M W} {type : Λ → Bool} {G z t : ℝ}
variable (u : Shift P type G)
variable {q : Λ} {Q : Finset Site} {n : ℕ}

def slope (q : Λ) (x : Site → A) (D : Finset Site) :=
  ∑ i ∈ D, (u.reading i (x i) - flag (type q))

include u

theorem affine (q : Λ) (x : Site → A) (D : Finset Site) (f : CellScore.Field W) (z : ℝ) :
    score (P z) q x D f = score (P 0) q x D f + z * slope u q x D := by
  have l (i : Site) : single (P z) q x f i = single (P 0) q x f i +
      z*(u.reading i (x i) - flag (type q)) := by
    unfold single
    rw [u.exact z,u.ref z,u.ref 0,u.marks z]
    ring
  have p : between (P z) x D x D = between (P 0) x D x D := by
    simp only [between,CellScore.row,u.marks z,u.pairs z]
  rw [score,score,p]
  simp_rw [l,sum_add_distrib,slope,mul_sum]
  ring

theorem bounded (q : Λ) (x : Site → A) (D : Finset Site) :
    |slope u q x D| ≤ D.card*G := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => u.norm ..)

theorem difference (q : Λ) (x : Site → A) (D : Finset Site) (f : CellScore.Field W)
    (z t : ℝ) :
    |score (P z) q x D f - score (P t) q x D f| ≤ D.card*(G*|z-t|) := by
  rw [affine u _ _ _ _ z,affine u _ _ _ _ t,add_sub_add_left_eq_sub,← sub_mul,abs_mul]
  rw [← mul_assoc,mul_comm _ |z-t|]
  exact mul_le_mul_of_nonneg_left (bounded u ..) (abs_nonneg _)

theorem near [Fintype A] (d : Code M Ω) (m : W → ℝ) (v r : Site → ℝ)
    (h : z ∈ strip t (radius n)) :
    HoleSwap.Near (family d (P t) n) (family d (P z) n) m v r (G * radius n) := by
  have a := zero_le_one.trans u.nn
  refine ⟨mul_nonneg a (SecantRoot.positive n).le,fun q D f _ => ?_,fun q D f _ y _ => ?_⟩
  · ext y
    rw [entry,entry]
  · rw [mul_comm _ (D.card:ℝ)]
    exact (difference u q (d.write y) D f z t).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (SecantRoot.mem.mp h) a) (Nat.cast_nonneg _))

theorem interaction (g k : Tile M q Q n) (z t : ℝ) : link (P z) g k = link (P t) g k := by
  unfold link between CellScore.row
  rw [u.marks z,u.marks t,u.pairs z,u.pairs t]

theorem cost_bound {C : ℝ}
    (b : ∀ q i a, |(P 0).localTerm i a - (P 0).pure q| ≤ C)
    (x : |z| ≤ 2) (q : Λ) (i : Site) (a : A) :
    |(P z).localTerm i a - (P z).pure q| ≤ C + 2*G := by
  have g := b q i a
  rw [u.ref 0,zero_mul,sub_zero] at g
  rw [u.exact z,u.ref z,add_sub_assoc,← mul_sub]
  refine (abs_add_le ..).trans (add_le_add g ?_)
  rw [abs_mul]
  exact mul_le_mul x (u.norm _ _ _) (abs_nonneg _) (by norm_num)

theorem tilt [Fintype A] (d : Code M Ω) (q : Λ) {D Q : Finset Site} (b : D ⊆ Q)
    (n : ℕ) (z t : ℝ) :
    ∃ h : Tile M q Q n → ℝ,
    (∀ g, box g ⊆ D → |h g| ≤ (box g).card*(G*|z-t|)) ∧
    Real.log (HullGas.Z (model (P z) q Q n) D h) ≤
      logSum (family d (P t) n q D 0) := by
  let h (g : Tile M q Q n) := cost (P t) g - cost (P z) g
  refine ⟨h,fun g _ => ?_,le_of_eq ?_⟩
  · unfold h cost
    rw [abs_sub_comm]
    exact difference u _ _ _ _ _ _
  rw [CellPartition.exact (P t) d b (f := 0) (by simp)]
  have a : HullGas.plans (model (P z) q Q n) D = HullGas.plans (model (P t) q Q n) D := by
    ext L
    rw [HullGas.mem,HullGas.mem,CellGas.legal,CellGas.legal]
  have b' : StaticField.score (model (P t) q Q n) (CellGas.mark (P t)) 0 = 0 := by
    ext; simp [StaticField.score]
  rw [b',HullGas.Z,HullGas.Z,a]
  congr 1
  refine sum_congr rfl (fun L _ => congrArg Real.exp (sum_congr rfl (fun g _ => ?_)))
  change cost (P z) g + h g + HullGas.total (link (P z) g) L / 2 =
    cost (P t) g + (0:ℝ) + HullGas.total (link (P t) g) L / 2
  have c : link (P z) g = link (P t) g := funext fun k => interaction u _ _ _ _
  rw [c]
  unfold h
  ring

end Dipolar.CellShift
