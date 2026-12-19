module

public import Lattice.ConvexSample

@[expose] public section

noncomputable section
open scoped Classical Pointwise
open Set Lattice.Crystal Lattice.ConvexSample

namespace Lattice.ColdGrid

variable {d : Type*} {N : ℕ}

def res (r : d → Fin N) : d → ℤ := fun i ↦ (r i).val

def offset (r : d → Fin N) (θ : d → ℝ) : d → ℝ :=
  (N : ℝ)⁻¹ • (latticeCast (res r) + θ)

theorem offset_apply (r : d → Fin N) (θ : d → ℝ) (i : d) :
    offset r θ i = (N : ℝ)⁻¹ * ((r i).val + θ i) := by
  simp [offset, latticeCast, res]

theorem offset_mem (hN : 0 < N) (r : d → Fin N) {θ : d → ℝ} (hθ : θ ∈ unitCell) :
    offset r θ ∈ unitCell := by
  rw [unitCell, Set.mem_pi] at hθ ⊢
  intro i _
  obtain ⟨h0, h1⟩ := hθ i (Set.mem_univ i)
  rw [Set.mem_Ico, offset_apply]
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  refine ⟨mul_nonneg (inv_nonneg.mpr hp.le) (add_nonneg (Nat.cast_nonneg _) h0), ?_⟩
  rw [inv_mul_eq_div, div_lt_iff₀ hp, one_mul]
  have hj : ((r i).val : ℝ) + 1 ≤ N := by exact_mod_cast (Nat.succ_le_of_lt (r i).isLt)
  linarith

def quotient (N : ℕ) (m : d → ℤ) : d → ℤ := fun i ↦ m i / (N : ℤ)

def digits (hN : 0 < N) (m : d → ℤ) : d → Fin N := fun i ↦
  ⟨(m i % (N : ℤ)).toNat, by
    have hp : 0 < (N : ℤ) := by exact_mod_cast hN
    have hn := Int.emod_nonneg (m i) hp.ne'
    have hl := Int.emod_lt_of_pos (m i) hp
    exact_mod_cast (show ((m i % (N : ℤ)).toNat : ℤ) < (N : ℤ) from (Int.toNat_of_nonneg hn).symm ▸ hl)⟩

def join (r : d → Fin N) (m : d → ℤ) : d → ℤ := (N : ℤ) • m + res r

theorem join_apply (r : d → Fin N) (m : d → ℤ) (i : d) :
    join r m i = (N : ℤ) * m i + (r i).val := by
  simp [join, res, zsmul_eq_mul]

theorem join_digits_quotient (hN : 0 < N) (m : d → ℤ) : join (digits hN m) (quotient N m) = m := by
  funext i
  rw [join_apply]
  have hp : 0 < (N : ℤ) := by exact_mod_cast hN
  change (N : ℤ) * (m i / N) + ((m i % (N : ℤ)).toNat : ℤ) = m i
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne'), add_comm, Int.emod_add_mul_ediv]

theorem digits_join (hN : 0 < N) (r : d → Fin N) (m : d → ℤ) : digits hN (join r m) = r := by
  funext i
  apply Fin.ext
  change ((join r m i) % (N : ℤ)).toNat = (r i).val
  rw [join_apply, add_comm, Int.add_mul_emod_self_left]
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (r i).isLt), Int.toNat_natCast]

theorem quotient_join (hN : 0 < N) (r : d → Fin N) (m : d → ℤ) : quotient N (join r m) = m := by
  funext i
  change join r m i / (N : ℤ) = m i
  rw [join_apply, add_comm, Int.add_mul_ediv_left _ _ (by exact_mod_cast hN.ne')]
  rw [Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (r i).isLt), zero_add]

theorem cast_join_offset (hN : 0 < N) (r : d → Fin N) (m : d → ℤ) (θ : d → ℝ) :
    latticeCast (join r m) + θ = (N : ℝ) • (latticeCast m + offset r θ) := by
  funext i
  have hp : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Pi.add_apply, Pi.smul_apply, latticeCast, AddMonoidHom.coe_mk, ZeroHom.coe_mk, join_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast, smul_eq_mul, offset_apply]
  field_simp
  ring

variable [Fintype d]

theorem cardinal (N : ℕ) : Fintype.card (d → Fin N) = N ^ Fintype.card d := by
  simp

theorem unitCell_norm {θ : d → ℝ} (hθ : θ ∈ unitCell) : ‖θ‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  obtain ⟨h0,h1⟩ := Set.mem_pi.mp hθ i (Set.mem_univ i)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1.le

theorem offset_distance (hN : 0 < N) (r : d → Fin N) {θ φ : d → ℝ}
    (hθ : θ ∈ unitCell) (hφ : φ ∈ unitCell) : ‖offset r θ - offset r φ‖ ≤ 2 / (N : ℝ) := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [offset, offset, ← smul_sub, add_sub_add_left_eq_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)]
  have h := (norm_sub_le θ φ).trans (add_le_add (unitCell_norm hθ) (unitCell_norm hφ))
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by linarith) hp.le

variable {D : Set (d → ℝ)}

theorem refined_mem_iff (hN : 0 < N) (bnd : Bornology.IsBounded D) (L : ℝ) {θ : d → ℝ}
    (hθ : θ ∈ unitCell) (r : d → Fin N) (m : d → ℤ) :
    join r m ∈ sites bnd ((N : ℝ) * L) θ ↔ m ∈ sites bnd L (offset r θ) := by
  rw [sampled bnd _ θ hθ, sampled bnd _ _ (offset_mem hN r hθ), cast_join_offset hN, mul_smul]
  exact Set.smul_mem_smul_set_iff₀ (by exact_mod_cast hN.ne') _ _

/-- Exact decomposition of a refined sample into the disjoint residue
classes, each sampled at its corresponding rescaled shift. -/
def siteEquiv (hN : 0 < N) (bnd : Bornology.IsBounded D) (L : ℝ) (θ : d → ℝ)
    (hθ : θ ∈ unitCell) : ↥(sites bnd ((N : ℝ) * L) θ) ≃
      (Σ r : d → Fin N, ↥(sites bnd L (offset r θ))) where
  toFun x := ⟨digits hN x.1, ⟨quotient N x.1,
    (refined_mem_iff hN bnd L hθ _ _).mp (by rw [join_digits_quotient]; exact x.2)⟩⟩
  invFun p := ⟨join p.1 p.2.1, (refined_mem_iff hN bnd L hθ _ _).mpr p.2.2⟩
  left_inv x := Subtype.ext (join_digits_quotient hN x.1)
  right_inv p := by
    apply Sigma.ext
    · exact digits_join hN p.1 p.2.1
    · obtain ⟨r, m⟩ := p
      have h : digits hN (join r m.1) = r := digits_join hN r m.1
      apply (Subtype.heq_iff_coe_eq (fun x ↦ by
        change x ∈ sites bnd L (offset (digits hN (join r m.1)) θ) ↔ x ∈ sites bnd L (offset r θ)
        rw [h])).mpr
      exact quotient_join hN r m.1

@[simp] theorem siteEquiv_symm_val (hN : 0 < N) (bnd : Bornology.IsBounded D) (L : ℝ)
    (θ : d → ℝ) (hθ : θ ∈ unitCell) (p : Σ r : d → Fin N, ↥(sites bnd L (offset r θ))) :
    ((siteEquiv hN bnd L θ hθ).symm p).1 = join p.1 p.2.1 := rfl

theorem siteEquiv_symm_location (hN : 0 < N) (bnd : Bornology.IsBounded D) (L : ℝ)
    (θ : d → ℝ) (hθ : θ ∈ unitCell) (p : Σ r : d → Fin N, ↥(sites bnd L (offset r θ))) :
    latticeCast ((siteEquiv hN bnd L θ hθ).symm p).1 + θ =
      (N : ℝ) • (latticeCast p.2.1 + offset p.1 θ) := by
  rw [siteEquiv_symm_val, cast_join_offset hN]

end Lattice.ColdGrid
