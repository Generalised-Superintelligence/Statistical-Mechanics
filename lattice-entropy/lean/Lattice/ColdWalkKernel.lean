module

public import Lattice.Crystal
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Continuum.BlockRotation

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace Lattice.ColdWalk

variable {G : Type*} [AddCommGroup G]

/-- Product of the hopping coefficients for a finite labelled family of increments. -/
def mass {ι : Type*} [Fintype ι] (c : G → ℂ) (z : ι → G) : ℂ := ∏ i, c (z i)

omit [AddCommGroup G] in
private theorem summable_mass_norm_fin {c : G → ℂ} (hc : Summable (fun v ↦ ‖c v‖)) (n : ℕ) :
    Summable (fun z : Fin n → G ↦ ‖mass c z‖) := by
  induction n with
  | zero =>
    let _ : Subsingleton (Fin 0 → G) := ⟨fun f g ↦ funext (fun i ↦ i.elim0)⟩
    exact Summable.of_finite
  | succ n ih =>
    let e : G × (Fin n → G) ≃ (Fin (n+1) → G) := Fin.consEquiv fun _ ↦ G
    have h : Summable (fun p : G × (Fin n → G) ↦ ‖c p.1‖ * ‖mass c p.2‖) :=
      by simpa only [norm_mul] using (summable_mul_of_summable_norm hc ih).norm
    apply e.summable_iff.mp
    convert h using 1
    funext p
    change ‖mass c (Fin.cons p.1 p.2)‖ = _
    simp [mass, Fin.prod_univ_succ]

omit [AddCommGroup G] in
theorem summable_mass_norm {ι : Type*} [Fintype ι] {c : G → ℂ}
    (hc : Summable (fun v ↦ ‖c v‖)) : Summable (fun z : ι → G ↦ ‖mass c z‖) := by
  let e := Fintype.equivFin ι
  let f : (Fin (Fintype.card ι) → G) ≃ (ι → G) := (Equiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ G) e).symm
  apply f.summable_iff.mp
  convert summable_mass_norm_fin hc (Fintype.card ι) using 1
  funext z
  change ‖mass c (f z)‖ = ‖mass c z‖
  congr 1
  unfold mass
  simpa only [f, Equiv.piCongrLeft_symm_apply] using e.prod_comp (fun j ↦ c (z j))

/-- The exact convolution kernel, obtained by summing all labelled
increments having the prescribed total displacement. -/
def kernel (ι : Type*) [Fintype ι] (c : G → ℂ) (h : G) : ℂ :=
  ∑' z : ι → G, if (∑ i, z i) = h then mass c z else 0

def power (c : G → ℂ) (n : ℕ) (h : G) : ℂ := kernel (Fin n) c h

theorem kernel_eq_power (ι : Type*) [Fintype ι] (c : G → ℂ) (h : G) :
    kernel ι c h = power c (Fintype.card ι) h := by
  let e := Fintype.equivFin ι
  let f : (Fin (Fintype.card ι) → G) ≃ (ι → G) := (Equiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ G) e).symm
  unfold kernel power
  rw [← f.tsum_eq]
  apply tsum_congr
  intro z
  have hs : (∑ i : ι, f z i) = ∑ j, z j := by simpa only [f, Equiv.piCongrLeft_symm_apply] using e.sum_comp z
  have hp : mass c (f z) = mass c z := by
    simpa only [f, Equiv.piCongrLeft_symm_apply, mass] using e.prod_comp (fun j ↦ c (z j))
  rw [hs, hp]

theorem summable_kernel_summand_norm {ι : Type*} [Fintype ι] {c : G → ℂ}
    (hc : Summable (fun v ↦ ‖c v‖)) (h : G) :
    Summable (fun z : ι → G ↦ ‖if (∑ i, z i) = h then mass c z else 0‖) := by
  apply (summable_mass_norm hc).of_norm_bounded
  intro z
  split <;> simp [norm_nonneg]

theorem power_zero (c : G → ℂ) (h : G) : power c 0 h = if h = 0 then 1 else 0 := by
  let a : Fin 0 → G := fun _ ↦ 0
  have he (b : Fin 0 → G) : b = a := funext fun i ↦ i.elim0
  unfold power kernel
  rw [tsum_eq_single a]
  · simp [mass, eq_comm]
  · intro b hb
    exact (hb (he b)).elim

/-- Convolution recurrence proving that the labelled-sum definition is
the ordinary nth convolution power. -/
theorem power_succ {c : G → ℂ} (hc : Summable (fun v ↦ ‖c v‖)) (n : ℕ) (h : G) :
    power c (n + 1) h = ∑' g, c g * power c n (h - g) := by
  let e : G × (Fin n → G) ≃ (Fin (n + 1) → G) := Fin.consEquiv fun _ ↦ G
  unfold power kernel
  rw [← e.tsum_eq]
  have hs : Summable (fun p : G × (Fin n → G) ↦ if (∑ i, e p i) = h then mass c (e p) else 0) :=
    e.summable_iff.mpr (summable_kernel_summand_norm (ι := Fin (n + 1)) hc h).of_norm
  rw [hs.tsum_prod]
  apply tsum_congr
  intro g
  rw [← tsum_mul_left]
  apply tsum_congr
  intro z
  change (if (∑ i, Fin.cons g z i) = h then mass c (Fin.cons g z) else 0) =
    c g * (if (∑ i, z i) = h - g then mass c z else 0)
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mass, Fin.prod_univ_succ]
  have he : g + (∑ i, z i) = h ↔ (∑ i, z i) = h - g := by rw [eq_sub_iff_add_eq, add_comm g]
  rw [he]
  split <;> simp

end Lattice.ColdWalk
