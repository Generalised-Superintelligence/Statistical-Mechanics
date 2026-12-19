module

public import Lattice.LevelBoundsJacobian

/-! Uniform bounds on the closed strip strictly inside the exchange band. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical ContDiff
open Lattice.Crystal Lattice.LevelBand
namespace Lattice.LevelBounds

variable {d : Type*} [Fintype d] {f : E d → ℝ} {ε : ℝ}
  {H : (E d × ℝ) → (E d × ℝ)}

def strip (f : E d → ℝ) (ε : ℝ) : Set (E d × ℝ) :=
    (Icc 0 1 ∩ {x | |f x| ≤ ε}) ×ˢ Icc (-ε) ε

omit [Fintype d] in
theorem strip_compact (hf : Continuous f) : IsCompact (strip f ε) :=
  (isCompact_Icc.inter_right (isClosed_le hf.abs continuous_const)).prod isCompact_Icc

omit [Fintype d] in
theorem strip_subset (hε : 0 < ε) : strip f ε ⊆ band f (2*ε) := by
  intro p hp
  change (p.1 ∈ Icc 0 1 ∧ |f p.1| ≤ ε) ∧ p.2 ∈ Icc (-ε) ε at hp
  exact ⟨hp.1.2.trans_lt (by linarith), (abs_le.mpr hp.2).trans_lt (by linarith)⟩

omit [Fintype d] in
theorem vertical_subset (x : carrier f ε) :
    ({x.val} ×ˢ Icc (-ε) ε) ⊆ strip f ε := by
  have hcell := x.property.1
  have hbox : x.val ∈ Icc (0:E d) 1 := by
    change x.val ∈ Set.pi Set.univ (fun _ => Ico 0 1) at hcell
    refine ⟨fun i => (hcell i (mem_univ _)).1,fun i => (hcell i (mem_univ _)).2.le⟩
  rintro ⟨y,s⟩ ⟨rfl,hs⟩
  exact ⟨⟨hbox,x.property.2.le⟩,hs⟩

theorem uniform_jacobian (h : Swap f ε H) (hf : Continuous f) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ p ∈ strip f ε, 1 ≤ C * jacobian H p ∧ jacobian H p ≤ C := by
  have hc := strip_compact (ε:=ε) hf
  have hb := strip_subset (f:=f) h.positive
  obtain ⟨C₁,hC₁⟩ := hc.exists_bound_of_continuousOn (f:=jacobian H)
    (fun p hp => (jacobian_continuousAt h (hb hp)).continuousWithinAt)
  obtain ⟨C₂,hC₂⟩ := hc.exists_bound_of_continuousOn (f:=fun p => (jacobian H p)⁻¹)
    (fun p hp => ((jacobian_continuousAt h (hb hp)).inv₀
      (jacobian_pos h hf (hb hp)).ne').continuousWithinAt)
  let C := max 2 (max C₁ C₂)
  refine ⟨C,le_max_left _ _,?_⟩
  intro p hp
  have pos := jacobian_pos h hf (hb hp)
  have h₁ := hC₁ p hp
  have h₂ := hC₂ p hp
  rw [Real.norm_eq_abs,abs_of_nonneg pos.le] at h₁
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr pos.le)] at h₂
  have j : (jacobian H p)⁻¹ ≤ C := h₂.trans ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨by rwa [inv_eq_one_div,div_le_iff₀ pos] at j,
    h₁.trans ((le_max_left _ _).trans (le_max_right _ _))⟩

theorem jacobian_upper (h : Swap f ε H) (hf : Continuous f) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ x : carrier f ε, jacobian H (x.val,0) ≤ C := by
  obtain ⟨C,hC,Hc⟩ := uniform_jacobian h hf
  refine ⟨C,hC,fun x => (Hc (x.val,0) (vertical_subset x ?_)).2⟩
  exact ⟨mem_singleton _,by rw [mem_Icc]; constructor <;> linarith [h.positive]⟩

#print axioms uniform_jacobian
#print axioms jacobian_upper

end Lattice.LevelBounds
