module

public import Lattice.FejerSymbol
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Growing frequency boxes

Fejér averaging with the box of frequencies from zero to n in each
coordinate has finite Fourier support. For any fixed displacement its
normalized difference count approaches one.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology UnitAddTorus
open scoped Classical ComplexConjugate Lattice.Symbol
open Lattice.Symbol

namespace Lattice.FejerSymbol

variable {d : Type*} [Fintype d]

def box (d : Type*) [Fintype d] (n : ℕ) : Finset (d → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (0:ℤ) (n:ℤ))

lemma box_mem {n : ℕ} {v : d → ℤ} :
    v ∈ box d n ↔ ∀ i, 0 ≤ v i ∧ v i ≤ (n:ℤ) := by
  simp [box, Fintype.mem_piFinset]

lemma box_nonempty (n : ℕ) : (box d n).Nonempty := by
  refine ⟨0, box_mem.mpr (fun _ => ?_)⟩
  simp

private def overlapBox (n : ℕ) (h : d → ℤ) : Finset (d → ℤ) :=
  Fintype.piFinset (fun i => Finset.Icc (max 0 (-h i)) (min (n:ℤ) ((n:ℤ)-h i)))

private lemma overlap_mem {n : ℕ} {h v : d → ℤ} :
    v ∈ overlapBox n h ↔ v ∈ box d n ∧ v+h ∈ box d n := by
  unfold overlapBox
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, max_le_iff, le_min_iff,
    box_mem, Pi.add_apply]
  constructor
  · intro p
    exact ⟨fun i => by have j := p i; omega, fun i => by have j := p i; omega⟩
  · rintro ⟨p,q⟩ i
    have hp := p i
    have hq := q i
    omega

private lemma multiplicity_eq (n : ℕ) (h : d → ℤ) :
    multiplicity (box d n) h = (overlapBox n h).card := by
  unfold multiplicity
  rw [Finset.product_eq_sprod]
  apply Finset.card_bij (fun ij _ => ij.2)
  · intro ij hij
    rw [Finset.mem_filter, Finset.mem_product] at hij
    have he : ij.2+h = ij.1 := by rw [← hij.2]; abel
    exact overlap_mem.mpr ⟨hij.1.2, he ▸ hij.1.1⟩
  · intro a ha b hb he
    rw [Finset.mem_filter, Finset.mem_product] at ha hb
    have aeq : a.1 = a.2+h := by rw [← ha.2]; abel
    have beq : b.1 = b.2+h := by rw [← hb.2]; abel
    exact Prod.ext (by rw [aeq, beq, he]) he
  · intro v hv
    obtain ⟨hv1,hv2⟩ := overlap_mem.mp hv
    refine ⟨(v+h,v), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv2,hv1⟩, by
      funext i
      change v i+h i-v i = h i
      omega⟩

private lemma box_card (n : ℕ) : (box d n).card = (n+1)^(Fintype.card d) := by
  unfold box
  simp only [Fintype.card_piFinset, Int.card_Icc, sub_zero, ← Int.natCast_succ,
    Int.toNat_natCast, Finset.prod_const, Finset.card_univ]

def weight (n : ℕ) (h : d → ℤ) : ℝ :=
  (multiplicity (box d n) h : ℝ) / ((box d n).card : ℝ)

theorem weight_bounds (n : ℕ) (h : d → ℤ) : weight n h ∈ Icc 0 1 := by
  have pos : 0 < ((box d n).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (box_nonempty n)
  unfold weight
  refine ⟨by positivity, (div_le_one pos).2 ?_⟩
  rw [multiplicity_eq]
  exact_mod_cast Finset.card_le_card (fun _ hm => (overlap_mem.mp hm).1)

private def coordinateWeight (n : ℕ) (j : ℤ) : ℝ :=
  ((Finset.Icc (max 0 (-j)) (min (n:ℤ) ((n:ℤ)-j))).card : ℝ) / ((n:ℝ)+1)

private lemma coordinate_limit (j : ℤ) :
    Tendsto (fun n : ℕ => coordinateWeight n j) atTop (𝓝 1) := by
  let c : ℤ := max 0 j + max 0 (-j)
  have hc₀ : 0 ≤ c := by unfold c; positivity
  have hh : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ => 1-(c:ℝ)*(1/((n:ℝ)+1))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hh.const_mul (c:ℝ))
  refine hlim.congr' ?_
  have hnlim : Tendsto (fun n : ℕ => (n:ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnlim.eventually_ge_atTop c] with n hn
  have he : min (n:ℤ) ((n:ℤ)-j) = (n:ℤ) - max 0 j := by omega
  have hcard : (((Finset.Icc (max 0 (-j)) (min (n:ℤ) ((n:ℤ)-j))).card : ℕ):ℤ) =
      (n:ℤ)+1-c := by
    rw [Int.card_Icc_of_le _ _ (by rw [he]; unfold c at hn; omega), he]
    unfold c
    omega
  have hr : ((Finset.Icc (max 0 (-j)) (min (n:ℤ) ((n:ℤ)-j))).card : ℝ) =
      (n:ℝ)+1-(c:ℝ) := by exact_mod_cast hcard
  unfold coordinateWeight
  rw [hr]
  field_simp

private lemma weight_product (n : ℕ) (h : d → ℤ) :
    weight n h = ∏ i : d, coordinateWeight n (h i) := by
  unfold weight
  rw [multiplicity_eq, box_card]
  unfold overlapBox coordinateWeight
  rw [Fintype.card_piFinset, Nat.cast_prod, Finset.prod_div_distrib]
  simp [Nat.cast_pow, Finset.prod_const]

theorem weight_limit (h : d → ℤ) : Tendsto (fun n : ℕ => weight n h) atTop (𝓝 1) := by
  have hp (s : Finset d) :
      Tendsto (fun n : ℕ => ∏ i ∈ s, coordinateWeight n (h i)) atTop (𝓝 1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simpa [Finset.prod_insert hi] using (coordinate_limit (h i)).mul ih
  exact (hp Finset.univ).congr fun n => (weight_product n h).symm

/-- The Fejér occupation at level n. -/
def approx (a : UnitAddTorus d → ℝ) (n : ℕ) : UnitAddTorus d → ℝ :=
  average (box d n) a

theorem approx_occupation {a : UnitAddTorus d → ℝ} (ha : Occupation a) (n : ℕ) :
    Occupation (approx a n) := occupation ha (box_nonempty n)

/-- All possible differences of frequencies in the averaging box. -/
def support (d : Type*) [Fintype d] (n : ℕ) : Finset (d → ℤ) :=
  ((box d n).product (box d n)).image (fun ij => ij.1-ij.2)

theorem approx_coefficient {a : UnitAddTorus d → ℝ} (ha : Occupation a) (n : ℕ)
    (h : d → ℤ) : coeff (approx a n) h = (weight n h : ℂ) * coeff a h := by
  rw [approx, coefficient ha]
  simp [weight]

theorem vanishes_outside {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (n : ℕ) {h : d → ℤ} (hh : h ∉ support d n) :
    coeff (approx a n) h = 0 := by
  have hz : multiplicity (box d n) h = 0 := by
    unfold multiplicity
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro ij hij
    obtain ⟨hb,he⟩ := Finset.mem_filter.mp hij
    exact hh (Finset.mem_image.mpr ⟨ij,hb,he⟩)
  rw [approx, coefficient ha, hz]
  simp

theorem finite_support {a : UnitAddTorus d → ℝ} (ha : Occupation a) (n : ℕ) :
    Set.Finite {h : d → ℤ | coeff (approx a n) h ≠ 0} := by
  refine (support d n).finite_toSet.subset fun h hh => ?_
  by_contra hn
  exact hh (vanishes_outside ha n hn)

theorem coefficient_limit {a : UnitAddTorus d → ℝ} (ha : Occupation a) (h : d → ℤ) :
    Tendsto (fun n : ℕ => coeff (approx a n) h) atTop (𝓝 (coeff a h)) := by
  have hlim : Tendsto (fun n : ℕ => (weight n h : ℂ)) atTop (𝓝 (1:ℂ)) := by
    convert Complex.continuous_ofReal.continuousAt.tendsto.comp (weight_limit h) using 1; rfl
  have hm := hlim.mul_const (coeff a h)
  simpa only [one_mul, approx_coefficient ha] using hm

#print axioms approx_occupation
#print axioms finite_support
#print axioms coefficient_limit

end Lattice.FejerSymbol
