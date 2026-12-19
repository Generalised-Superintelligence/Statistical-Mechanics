module

public import Lattice.CropBox
public import Lattice.Atoms

/-! Integer boxes whose side lengths have bounded rounding errors. -/

@[expose] public section
noncomputable section
open Set Filter Topology Finset
open scoped Classical Pointwise BigOperators
open Lattice.Crystal Lattice.CropBox
namespace Lattice.CropLimit

variable {d : Type*} [Fintype d]

def axisBox (lo hi : d → ℤ) : Finset (Grid d) :=
  Fintype.piFinset fun i => Finset.Ico (lo i) (hi i)

theorem mem_axisBox {lo hi : d → ℤ} {a : Grid d} :
    a ∈ axisBox lo hi ↔ ∀ i, lo i ≤ a i ∧ a i < hi i := by
  simp [axisBox,Fintype.mem_piFinset,Finset.mem_Ico]

theorem card_axisBox (lo hi : d → ℤ) :
    (axisBox lo hi).card = ∏ i, (hi i-lo i).toNat := by
  simp [axisBox,Fintype.card_piFinset,Int.card_Ico]

theorem rect_eq (r : ℕ) (w : d → ℝ) :
    rect r w = axisBox 0 (fun i => ⌊(r:ℝ)*w i⌋) := rfl

theorem mem_rect (r : ℕ) (w : d → ℝ) (a : Grid d) :
    a ∈ rect r w ↔ ∀ i, 0 ≤ a i ∧ a i < ⌊(r:ℝ)*w i⌋ := by
  rw [rect_eq,mem_axisBox]
  rfl

theorem rect_card (r : ℕ) (w : d → ℝ) :
    (rect r w).card = ∏ i, ⌊(r:ℝ)*w i⌋₊ := by
  simp [rect_eq,card_axisBox,Int.floor_toNat]

theorem toNat_real (n : ℤ) : (n.toNat:ℝ) = max 0 (n:ℝ) := by
  rcases le_total 0 n with h|h
  · have hn := Int.toNat_of_nonneg h
    rw [max_eq_right (by exact_mod_cast h)]
    exact_mod_cast hn
  · rw [Int.toNat_of_nonpos h,Nat.cast_zero,max_eq_left (by exact_mod_cast h)]

theorem floor_offset_limit (w : ℝ) (hw : 0 ≤ w) (s : ℤ) :
    Tendsto (fun r : ℕ => (((⌊(r:ℝ)*w⌋+s : ℤ).toNat:ℝ)/(r:ℝ))) atTop (𝓝 w) := by
  have hf : Tendsto (fun r : ℕ => ((⌊w*(r:ℝ)⌋₊:ℝ)/(r:ℝ))) atTop (𝓝 w) :=
    (tendsto_nat_floor_mul_div_atTop hw).comp tendsto_natCast_atTop_atTop
  have hf' : Tendsto (fun r : ℕ => ((⌊(r:ℝ)*w⌋:ℤ):ℝ)/(r:ℝ)) atTop (𝓝 w) := by
    apply hf.congr
    intro r
    rw [mul_comm (r:ℝ) w,← Int.floor_toNat]
    have hh : 0 ≤ ⌊w*(r:ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
    have he := Int.toNat_of_nonneg hh
    congr 1
    exact_mod_cast he
  have ht : Tendsto (fun r : ℕ => ((⌊(r:ℝ)*w⌋+s:ℤ):ℝ)/(r:ℝ)) atTop (𝓝 w) := by
    simpa only [Int.cast_add,add_div,add_zero] using
      hf'.add (tendsto_const_div_atTop_nhds_zero_nat (s:ℝ))
  have hm : Tendsto (fun r : ℕ => max 0 (((⌊(r:ℝ)*w⌋+s:ℤ):ℝ)/(r:ℝ))) atTop (𝓝 w) := by
    simpa only [max_eq_right hw] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)).max ht
  apply hm.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
  rw [toNat_real]
  rcases le_total 0 (((⌊(r:ℝ)*w⌋+s:ℤ):ℝ)) with hp|hp
  · rw [max_eq_right hp,max_eq_right (div_nonneg hp (by positivity))]
  · rw [max_eq_left hp,max_eq_left (div_nonpos_of_nonpos_of_nonneg hp (by positivity)),zero_div]

theorem anchor_card_limit (w : d → ℝ) (hw : ∀ i, 0 ≤ w i)
    (lo hi : ℕ → d → ℤ) (s : d → ℤ)
    (hside : ∀ r i, hi r i-lo r i = ⌊(r:ℝ)*w i⌋ + s i) :
    Tendsto (fun r : ℕ => ((axisBox (lo r) (hi r)).card:ℝ)/(r:ℝ)^Fintype.card d) atTop
      (𝓝 (∏ i, w i)) := by
  have hP : Tendsto (fun r : ℕ => ∏ i, (((⌊(r:ℝ)*w i⌋+s i:ℤ).toNat:ℝ)/(r:ℝ))) atTop
      (𝓝 (∏ i, w i)) := tendsto_finsetProd _ (fun i _ => floor_offset_limit (w i) (hw i) (s i))
  apply hP.congr
  intro r
  rw [card_axisBox,Nat.cast_prod,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ]
  simp only [hside]

theorem rect_card_limit (w : d → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Tendsto (fun r : ℕ => ((rect r w).card:ℝ)/(r:ℝ)^Fintype.card d) atTop
      (𝓝 (∏ i, w i)) := by
  simp only [rect_eq]
  exact anchor_card_limit w hw (fun _ => 0) (fun r i => ⌊(r:ℝ)*w i⌋) 0
    (fun _ _ => by simp)

theorem rect_card_bound (r : ℕ) (w : d → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ((rect r w).card:ℝ) ≤ (r:ℝ)^Fintype.card d * ∏ i, w i := by
  rw [rect_card,Nat.cast_prod]
  have h : (∏ i,(⌊(r:ℝ)*w i⌋₊:ℝ)) ≤ ∏ i, (r:ℝ)*w i :=
    Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun i _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hw i)))
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ] using h

theorem rect_diameter (r : ℕ) (w : d → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ i, w i ≤ W) {a b : Grid d} (ha : a ∈ rect r w) (hb : b ∈ rect r w) :
    ‖Lattice.Atoms.vec (a-b)‖ ≤ (Fintype.card d:ℝ)*((r:ℝ)*W) := by
  have coord {x : Grid d} (hx : x ∈ rect r w) (i : d) :
      0 ≤ (x i:ℝ) ∧ (x i:ℝ) ≤ (r:ℝ)*W := by
    have hi := (mem_rect r w x).mp hx i
    refine ⟨by exact_mod_cast hi.1,?_⟩
    have hfloor : (x i:ℝ) ≤ (⌊(r:ℝ)*w i⌋:ℤ) := by exact_mod_cast hi.2.le
    exact (hfloor.trans (Int.floor_le _)).trans (mul_le_mul_of_nonneg_left (hw i) (by positivity))
  have hdiff (i : d) : |((a-b) i:ℝ)| ≤ (r:ℝ)*W := by
    have h1 := coord ha i
    have h2 := coord hb i
    rw [Pi.sub_apply,Int.cast_sub,abs_le]
    constructor <;> linarith
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ i, ((a-b) i:ℝ)^2) ≤ _
  have hc : (Fintype.card d:ℝ) ≤ (Fintype.card d:ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast Nat.le_mul_self (Fintype.card d)
  calc
    _ ≤ ∑ _ : d, ((r:ℝ)*W)^2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs ((a-b) i:ℝ)]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hdiff i)
    _ = (Fintype.card d:ℝ)*((r:ℝ)*W)^2 := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq (by ring)

theorem retained_eq (r : ℕ) (w : d → ℝ) (h : Grid d) :
    (rect r w).filter (fun a => a+h ∈ rect r w) =
      axisBox (fun i => max 0 (-h i))
        (fun i => min ⌊(r:ℝ)*w i⌋ (⌊(r:ℝ)*w i⌋-h i)) := by
  ext a
  simp only [mem_filter,mem_rect,mem_axisBox,Pi.add_apply,max_le_iff,lt_min_iff]
  constructor
  · intro H i
    have h1 := H.1 i
    have h2 := H.2 i
    omega
  · intro H
    exact ⟨fun i => by have h1 := H i; omega,fun i => by have h1 := H i; omega⟩

theorem rect_retained_limit (w : d → ℝ) (hw : ∀ i, 0 ≤ w i) (h : Grid d) :
    Tendsto (fun r : ℕ => (((rect r w).filter (fun a => a+h ∈ rect r w)).card:ℝ)/(r:ℝ)^Fintype.card d)
      atTop (𝓝 (∏ i, w i)) := by
  simp only [retained_eq]
  apply anchor_card_limit w hw _ _ (fun i => -|h i|)
  intro r i
  rcases le_total 0 (h i) with hp|hp
  · rw [abs_of_nonneg hp,max_eq_left (by omega),min_eq_right (by omega)]
    omega
  · rw [abs_of_nonpos hp,max_eq_right (by omega),min_eq_left (by omega)]
    omega

theorem rect_crossing_limit (w : d → ℝ) (hw : ∀ i, 0 ≤ w i) (h : Grid d) :
    Tendsto (fun r : ℕ => (crossings (rect r w) h:ℝ)/(r:ℝ)^Fintype.card d) atTop (𝓝 0) := by
  have ht := (rect_card_limit w hw).sub (rect_retained_limit w hw h)
  rw [sub_self] at ht
  apply ht.congr
  intro r
  have H := Finset.card_filter_add_card_filter_not (s:=rect r w) (fun a => a+h ∈ rect r w)
  have he : (crossings (rect r w) h:ℝ) = ((rect r w).card:ℝ)-
      (((rect r w).filter (fun a => a+h ∈ rect r w)).card:ℝ) := by
    unfold crossings
    have H' : (((rect r w).filter (fun a => a+h ∈ rect r w)).card:ℝ) +
      (((rect r w).filter (fun a => a+h ∉ rect r w)).card:ℝ) = (rect r w).card := by exact_mod_cast H
    linarith
  rw [he,sub_div]

#print axioms rect_crossing_limit

end Lattice.CropLimit
