module

public import Lattice.Crystal
public import Mathlib.Topology.Baire.CompleteMetrizable

/-! Integer-periodic local events become dense after taking arbitrarily
large spatial dilations. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
open Lattice.Crystal
namespace Lattice.BadResidual

variable {d : Type*} [Fintype d]

def Periodic (P : (d → ℝ) → Prop) : Prop :=
  ∀ (t : d → ℝ) (m : d → ℤ), P t → P (t + latticeCast m)

def Available (P : ℕ → (d → ℝ) → Prop) : Prop :=
  ∀ K : ℕ, ∃ n : ℕ, K < n ∧ ∃ t : d → ℝ, ∀ᶠ s in 𝓝 t, P n s

/-- For each threshold, a dilated event must hold on a neighborhood. -/
def hit (P : ℕ → (d → ℝ) → Prop) (K : ℕ) : Set (d → ℝ) :=
  ⋃ n : {n : ℕ // K < n}, (fun c : d → ℝ => (n.val:ℝ) • c) ⁻¹' interior {t | P n.val t}

omit [Fintype d] in
theorem hit_open (P : ℕ → (d → ℝ) → Prop) (K : ℕ) : IsOpen (hit P K) := by
  unfold hit
  apply isOpen_iUnion
  intro n
  have c : Continuous (fun x : d → ℝ => (n.val:ℝ) • x) := continuous_const_smul _
  exact isOpen_interior.preimage c

omit [Fintype d] in
theorem periodic_interior {P : (d → ℝ) → Prop} (per : Periodic P)
    {t : d → ℝ} (ht : ∀ᶠ s in 𝓝 t, P s) (m : d → ℤ) :
    ∀ᶠ s in 𝓝 (t + latticeCast m), P s := by
  have f : Tendsto (fun s : d → ℝ => s-latticeCast m) (𝓝 (t+latticeCast m)) (𝓝 t) := by
    have c : Continuous (fun s : d → ℝ => s-latticeCast m) := continuous_id.sub continuous_const
    simpa only [add_sub_cancel_right] using c.continuousAt (x := t+latticeCast m).tendsto
  filter_upwards [f.eventually ht] with s hs
  simpa only [sub_add_cancel] using per (s-latticeCast m) m hs

/-- Rounding each coordinate changes the translated and rescaled point
by at most the reciprocal dilation in the supremum norm. -/
theorem grid_round (x t : d → ℝ) (n : ℝ) (hn : 0 < n) :
    ∃ m : d → ℤ, dist (n⁻¹ • (t + latticeCast m)) x ≤ n⁻¹ := by
  let m : d → ℤ := fun i => ⌊n*x i-t i⌋
  refine ⟨m,?_⟩
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hn.le)).mpr
  intro i
  change |n⁻¹*(t i+(m i:ℝ))-x i| ≤ n⁻¹
  have h₁ : (m i:ℝ) ≤ n*x i-t i := Int.floor_le _
  have h₂ : n*x i-t i < (m i:ℝ)+1 := Int.lt_floor_add_one _
  have e : n⁻¹*(t i+(m i:ℝ))-x i = n⁻¹*((m i:ℝ)-(n*x i-t i)) := by
    field_simp
    ring
  rw [e,abs_mul,abs_of_nonneg (inv_nonneg.mpr hn.le)]
  refine mul_le_of_le_one_right (inv_nonneg.mpr hn.le) ?_
  rw [abs_le]
  constructor <;> linarith

theorem hit_dense (P : ℕ → (d → ℝ) → Prop) (per : ∀ n, Periodic (P n))
    (avail : Available P) (K : ℕ) : Dense (hit P K) := by
  rw [Metric.dense_iff]
  intro x ε he
  obtain ⟨k,hk⟩ := exists_nat_gt ε⁻¹
  obtain ⟨n,hn,t,ht⟩ := avail (max K k)
  have hK : K < n := (le_max_left K k).trans_lt hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from Nat.zero_lt_of_lt hn)
  have hk' : (k:ℝ) < (n:ℝ) := by exact_mod_cast (le_max_right K k).trans_lt hn
  have hnε : (n:ℝ)⁻¹ < ε := by
    have hl := mul_lt_mul_of_pos_left (hk.trans hk') he
    rw [mul_inv_cancel₀ he.ne'] at hl
    rwa [← one_div,div_lt_iff₀ hn0]
  obtain ⟨m,hm⟩ := grid_round x t (n:ℝ) hn0
  let c := (n:ℝ)⁻¹ • (t+latticeCast m)
  refine ⟨c,Metric.mem_ball.mpr (hm.trans_lt hnε),?_⟩
  apply mem_iUnion.mpr
  refine ⟨⟨n,hK⟩,?_⟩
  change (n:ℝ) • c ∈ interior {s | P n s}
  have e : (n:ℝ) • c = t+latticeCast m := by
    rw [show c = (n:ℝ)⁻¹ • (t+latticeCast m) from rfl,smul_smul,mul_inv_cancel₀ hn0.ne',one_smul]
  rw [e,mem_interior_iff_mem_nhds]
  exact periodic_interior (per n) ht m

omit [Fintype d] in
theorem hit_exists {P : ℕ → (d → ℝ) → Prop} {K : ℕ} {c : d → ℝ}
    (hc : c ∈ hit P K) : ∃ n : ℕ, K < n ∧ P n ((n:ℝ) • c) := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hc
  exact ⟨n.val,n.property,interior_subset hn⟩

#print axioms hit_dense

end Lattice.BadResidual
