module

public import Lattice.ColdMeanFourier
public import Lattice.ColdMeanWeight
public import Lattice.Atoms
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The paired displacement identity for closed walks

Split the labelled increments into an initial and a terminal block.
Their displacements are opposite for a closed walk. Absolute
summability from the first displacement moment permits grouping
by the initial displacement and then multiplying the two convolution
kernels.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
open Lattice.ColdWalk (mass kernel power)
open Lattice.Symbol (coeff Occupation)
namespace Lattice.WarmWalkPair

variable {G : Type*} [AddCommGroup G]

def appendEquiv (k m : ℕ) :
    ((Fin k → G) × (Fin m → G)) ≃ (Fin (k+m) → G) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i => z (Fin.castAdd m i),fun i => z (Fin.natAdd k i))
  left_inv p := by
    apply Prod.ext <;> funext i
    · exact Fin.append_left p.1 p.2 i
    · exact Fin.append_right p.1 p.2 i
  right_inv z := Fin.append_castAdd_natAdd

omit [AddCommGroup G] in
theorem append_mass (k m : ℕ) (c : G → ℂ) (p : (Fin k → G) × (Fin m → G)) :
    mass c (appendEquiv k m p) = mass c p.1*mass c p.2 := by
  unfold mass
  rw [Fin.prod_univ_add]
  simp only [appendEquiv,Equiv.coe_fn_mk,Fin.append_left,Fin.append_right]

theorem append_sum (k m : ℕ) (p : (Fin k → G) × (Fin m → G)) :
    (∑ i, appendEquiv k m p i) = (∑ i, p.1 i)+(∑ i, p.2 i) := by
  rw [Fin.sum_univ_add]
  simp only [appendEquiv,Equiv.coe_fn_mk,Fin.append_left,Fin.append_right]

def prefixDisplacement {n : ℕ} (k : ℕ) (z : Fin n → G) : G :=
  ∑ i : Fin n, if i.val < k then z i else 0

theorem append_prefix (k m : ℕ) (p : (Fin k → G) × (Fin m → G)) :
    prefixDisplacement k (appendEquiv k m p) = ∑ i, p.1 i := by
  unfold prefixDisplacement
  rw [Fin.sum_univ_add]
  have h (i : Fin k) : (Fin.castAdd m i).val < k := i.isLt
  have j (i : Fin m) : ¬(Fin.natAdd k i).val < k := by simp [Fin.val_natAdd]
  simp only [h,j,ite_true,ite_false,appendEquiv,Equiv.coe_fn_mk,Fin.append_left,
    Finset.sum_const_zero,add_zero]

variable (c : G → ℂ) (V : G → ℝ) (k m : ℕ)

abbrev Pairs := (Fin k → G) × (Fin m → G)

def paired (p : Pairs (G := G) k m) : ℂ :=
  if (∑ i, p.1 i)+(∑ i, p.2 i) = 0 then
    mass c p.1 * mass c p.2 * (V (∑ i, p.1 i):ℂ) else 0

def fiber (p : Pairs (G := G) k m) (h : G) : ℂ :=
  if (∑ i, p.1 i) = h ∧ (∑ i, p.2 i) = -h then
    mass c p.1 * mass c p.2 * (V h:ℂ) else 0

theorem fiber_at (p : Pairs (G := G) k m) (h : G) :
    fiber c V k m p h =
      if h = (∑ i, p.1 i) then paired c V k m p else 0 := by
  unfold fiber paired
  by_cases e : h = (∑ i, p.1 i)
  · subst h
    have j : (∑ i, p.1 i)+(∑ i, p.2 i) = 0 ↔ (∑ i, p.2 i) = -(∑ i, p.1 i) := by
      rw [add_comm,add_eq_zero_iff_eq_neg]
    simp only [j,true_and,ite_eq_left]
  · have neq : (∑ i, p.1 i) ≠ h := Ne.symm e
    simp [e,neq]

theorem fiber_sum (p : Pairs (G := G) k m) :
    ∑' h : G, fiber c V k m p h = paired c V k m p := by
  simp_rw [fiber_at]
  rw [tsum_eq_single (∑ i, p.1 i)]
  · simp
  · intro h ne
    simp [ne]

theorem fiber_norm_sum (p : Pairs (G := G) k m) :
    ∑' h : G, ‖fiber c V k m p h‖ = ‖paired c V k m p‖ := by
  simp_rw [fiber_at]
  rw [tsum_eq_single (∑ i, p.1 i)]
  · simp
  · intro h ne
    simp [ne]

theorem fiber_norm_summable (p : Pairs (G := G) k m) :
    Summable (fun h : G => ‖fiber c V k m p h‖) := by
  apply summable_of_ne_finset_zero (s := {∑ i, p.1 i})
  intro h hh
  have ne : h ≠ (∑ i, p.1 i) := by simpa only [Finset.mem_singleton] using hh
  simp [fiber_at,ne]

theorem paired_norm_summable {w : G → ℝ} (hw : ∀ h, 0 ≤ w h)
    (hc : Summable (fun h => (1+w h)*‖c h‖)) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ z : Fin k → G, |V (∑ i,z i)| ≤ C*∑ i, w (z i)) :
    Summable (fun p : Pairs (G := G) k m => ‖paired c V k m p‖) := by
  have h1 := (ColdMean.mass_moment (ι := Fin k) hw hc).mul_left C
  have h2 := ColdWalk.summable_mass_norm (ι := Fin m) (ColdMean.summable_coeff_norm hw hc)
  have h := h1.mul_of_nonneg h2
    (fun z => mul_nonneg hC (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun i _ => hw (z i)))))
    (fun z => norm_nonneg _)
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
  unfold paired
  split
  · rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (bound p.1) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
    ring
  · rw [norm_zero]
    exact mul_nonneg
      (mul_nonneg hC (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun i _ => hw _))))
      (norm_nonneg _)

theorem fiber_product_norm_summable (hp : Summable (fun p : Pairs (G := G) k m => ‖paired c V k m p‖)) :
    Summable (fun q : Pairs (G := G) k m × G => ‖fiber c V k m q.1 q.2‖) := by
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  exact ⟨fiber_norm_summable c V k m,by simpa only [fiber_norm_sum] using hp⟩

theorem fiber_factor (h : G) (p : Pairs (G := G) k m) :
    fiber c V k m p h =
      (if (∑ i,p.1 i) = h then mass c p.1 else 0) *
      (if (∑ i,p.2 i) = -h then mass c p.2 else 0) * (V h:ℂ) := by
  unfold fiber
  by_cases a : (∑ i,p.1 i) = h <;> by_cases b : (∑ i,p.2 i) = -h <;> simp [a,b]

theorem fiber_product_sum
    (hp : Summable (fun p : Pairs (G := G) k m => ‖paired c V k m p‖)) (h : G) :
    ∑' p : Pairs (G := G) k m, fiber c V k m p h =
      power c k h * power c m (-h) * (V h:ℂ) := by
  have H := (fiber_product_norm_summable c V k m hp).prod_symm.prod_factor h
  have hs : Summable (fun p : Pairs (G := G) k m => fiber c V k m p h) := H.of_norm
  rw [hs.tsum_prod]
  simp_rw [fiber_factor]
  unfold power kernel
  simp_rw [tsum_mul_right,tsum_mul_left]
  rw [tsum_mul_right]


theorem paired_factorization
    (hp : Summable (fun p : Pairs (G := G) k m => ‖paired c V k m p‖)) :
    (∑' p : Pairs (G := G) k m, paired c V k m p) =
      ∑' h : G, power c k h * power c m (-h) * (V h:ℂ) := by
  have H := (fiber_product_norm_summable c V k m hp).of_norm
  calc
    _ = ∑' p : Pairs (G := G) k m, ∑' h : G, fiber c V k m p h := by simp_rw [fiber_sum]
    _ = ∑' h : G, ∑' p : Pairs (G := G) k m, fiber c V k m p h :=
      (Summable.tsum_comm H).symm
    _ = _ := tsum_congr (fiber_product_sum c V k m hp)

theorem paired_factorization_norm_summable
    (hp : Summable (fun p : Pairs (G := G) k m => ‖paired c V k m p‖)) :
    Summable (fun h : G => ‖power c k h * power c m (-h) * (V h:ℂ)‖) := by
  have H := (fiber_product_norm_summable c V k m hp).prod_symm
  exact H.prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun h => by
    rw [← fiber_product_sum c V k m hp h]
    exact norm_tsum_le_tsum_norm (H.prod_factor h)

variable {d : Type*} [Fintype d]

def vectorMap : (d → ℤ) →+ EuclideanSpace ℝ d :=
  ((WithLp.linearEquiv 2 ℝ (d → ℝ)).symm.toLinearMap.toAddMonoidHom).comp Crystal.latticeCast

omit [Fintype d] in
theorem vectorMap_apply (h : d → ℤ) : vectorMap h = Atoms.vec h := rfl

theorem displacement_bound {ι : Type*} [Fintype ι] (z : ι → d → ℤ) :
    ‖Atoms.vec (∑ i,z i)‖ ≤ ∑ i, ‖Atoms.vec (z i)‖ := by
  rw [← vectorMap_apply,map_sum]
  simpa only [vectorMap_apply] using norm_sum_le Finset.univ (fun i => vectorMap (z i))

variable {a : UnitAddTorus d → ℝ}

theorem factorization_add (ha : Occupation a)
    (hc : Summable (fun h => (1+‖Atoms.vec h‖)*‖coeff a h‖))
    (k m : ℕ) (V : (d → ℤ) → ℝ) {C : ℝ}
    (bound : ∀ h, |V h| ≤ C*‖Atoms.vec h‖) :
    ((∑' z : Fin (k+m) → d → ℤ, if (∑ i,z i) = 0 then
      mass (coeff a) z * (V (prefixDisplacement k z):ℂ) else 0) =
      ∑' h : d → ℤ, coeff (fun t => a t^k) h * coeff (fun t => a t^m) (-h) * (V h:ℂ)) ∧
      Summable (fun h : d → ℤ =>
        ‖coeff (fun t => a t^k) h * coeff (fun t => a t^m) (-h) * (V h:ℂ)‖) := by
  have K : ∀ z : Fin k → d → ℤ, |V (∑ i,z i)| ≤ max C 0 * ∑ i, ‖Atoms.vec (z i)‖ := by
    intro z
    exact (bound _).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (displacement_bound z) (le_max_right C 0)))
  have hp := paired_norm_summable (coeff a) V k m (fun h => norm_nonneg (Atoms.vec h))
    hc (le_max_right C 0) K
  have hs := ColdMean.summable_coeff_norm (fun h => norm_nonneg (Atoms.vec h)) hc
  constructor
  · calc
      _ = ∑' p : Pairs (G := d → ℤ) k m, paired (coeff a) V k m p := by
        rw [← (appendEquiv (G := d → ℤ) k m).tsum_eq]
        apply tsum_congr
        intro p
        rw [append_mass,append_sum,append_prefix]
        unfold paired
        by_cases q : (∑ i,p.1 i)+(∑ i,p.2 i) = 0 <;> simp [q]
      _ = _ := by
        rw [paired_factorization _ _ _ _ hp,ColdMean.power_coeff ha hs k,ColdMean.power_coeff ha hs m]
  · rw [← ColdMean.power_coeff ha hs k,← ColdMean.power_coeff ha hs m]
    exact paired_factorization_norm_summable (coeff a) V k m hp

theorem factorization (ha : Occupation a)
    (hc : Summable (fun h => (1+‖Atoms.vec h‖)*‖coeff a h‖))
    (k n : ℕ) (_hk : 1 ≤ k) (hkn : k < n) (V : (d → ℤ) → ℝ) {C : ℝ}
    (bound : ∀ h, |V h| ≤ C*‖Atoms.vec h‖) :
    ((∑' z : Fin n → d → ℤ, if (∑ i,z i) = 0 then
      mass (coeff a) z *
        (V (∑ i : Fin n, if i.val < k then z i else 0):ℂ) else 0) =
      ∑' h : d → ℤ, coeff (fun t => a t^k) h * coeff (fun t => a t^(n-k)) (-h) * (V h:ℂ)) ∧
      Summable (fun h : d → ℤ =>
        ‖coeff (fun t => a t^k) h * coeff (fun t => a t^(n-k)) (-h) * (V h:ℂ)‖) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hkn.le
  simpa only [prefixDisplacement,Nat.add_sub_cancel_left] using factorization_add ha hc k m V bound

#print axioms factorization

end Lattice.WarmWalkPair
