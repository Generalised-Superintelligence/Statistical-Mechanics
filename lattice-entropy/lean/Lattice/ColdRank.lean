module

public import Continuum.RankSum
public import Lattice.ColdCover

/-!
# Surface estimates for absolutely summable rank-one expansions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical Pointwise InnerProductSpace ComplexConjugate
open Continuum.RankBound (Cost)
open Continuum.RankExpansion (Resolves)
open Lattice.Crystal Lattice.Rescale
namespace Lattice.ColdRank

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type u} {q : ℝ}

omit [CompleteSpace H] in
theorem rank_norm (c : ℂ) {x y : H} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) :
    ‖c • rankOne ℂ x y‖ ≤ ‖c‖ := by
  rw [norm_smul,norm_rankOne]
  exact mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) a).trans b)

theorem rank_cost (c : ι → ℂ) (x y : ι → H)
    (a : ∀ i, ‖x i‖ ≤ 1) (b : ∀ i, ‖y i‖ ≤ 1)
    (p : 0 < q) (h : q ≤ 1) (s : Summable fun i => ‖c i‖ ^ q) :
    Cost (∑' i, c i • rankOne ℂ (x i) (y i)) q (∑' i, ‖c i‖ ^ q) := by
  let d := fun i => (↑‖c i‖:ℂ)⁻¹ * c i
  have e (i : ι) : (↑‖c i‖:ℂ) * d i = c i := by
    by_cases g : c i = 0
    · simp [d,g]
    exact mul_inv_cancel_left₀ (by exact_mod_cast (norm_ne_zero_iff.mpr g)) (c i)
  have r (i : ι) : ‖d i‖ ≤ 1 := by
    unfold d
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_le_one
  have t := Continuum.RankSum.ordinary p h (fun i => norm_nonneg (c i)) s
  have u : Summable (fun i => c i • rankOne ℂ (x i) (y i)) :=
    t.of_norm_bounded fun i => rank_norm _ (a i) (b i)
  refine ⟨ι,fun i => ‖c i‖,fun i => d i • x i,y,⟨fun i => norm_nonneg _,
    ?_,b,t,?_⟩,s,le_rfl⟩
  · intro i
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (r i)).trans (a i)
  refine u.hasSum.congr_fun fun i => ?_
  apply ContinuousLinearMap.ext
  intro z
  simp only [smul_apply,rankOne_apply,smul_smul]
  congr 1
  linear_combination ⟪y i,z⟫_ℂ * e i

variable {d : Type u} [Fintype d]

abbrev Index (V : (d → ℤ) → Finset (d → ℤ)) :=
  Σ r : (d → ℤ) × (d → ℤ), ↥(V r.1)

/-- A first moment in one translation suffices. The second translation
has no effect on the size of the exceptional set. -/
def Envelope (w : (d → ℤ) → ℝ) (q : ℝ) : Prop :=
  (∀ h, 0 ≤ w h) ∧ Summable (fun h => (2+‖latticeCast h‖) * (w h)^q)

def price (w : (d → ℤ) → ℝ) (q : ℝ) : ℝ :=
  ∑' r : (d → ℤ) × (d → ℤ), (2+‖latticeCast r.1‖) * (w r.1)^q * (w r.2)^q

theorem price_nn {w : (d → ℤ) → ℝ} (a : Envelope w q) : 0 ≤ price w q :=
  tsum_nonneg fun r => mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (a.1 _) _))
    (Real.rpow_nonneg (a.1 _) _)

theorem moment {w : (d → ℤ) → ℝ} (a : Envelope w q) :
    Summable fun h => w h ^ q := by
  refine a.2.of_nonneg_of_le (fun h => Real.rpow_nonneg (a.1 _) _) ?_
  intro h
  exact le_mul_of_one_le_left (Real.rpow_nonneg (a.1 _) _) (by linarith [norm_nonneg (latticeCast h)])

theorem summable_price {w : (d → ℤ) → ℝ} (a : Envelope w q) :
    Summable fun r : (d → ℤ) × (d → ℤ) =>
      (2+‖latticeCast r.1‖) * (w r.1)^q * (w r.2)^q :=
  a.2.mul_of_nonneg (moment a)
    (fun _ => mul_nonneg (by positivity) (Real.rpow_nonneg (a.1 _) _))
    (fun _ => Real.rpow_nonneg (a.1 _) _)

variable {V : (d → ℤ) → Finset (d → ℤ)} {w : (d → ℤ) → ℝ} {C : ℝ}

theorem summable_blocks (a : Envelope w q)
    (v : ∀ h, ((V h).card:ℝ) ≤ C * (2+‖latticeCast h‖)) :
    Summable (fun t : Index V => w t.1.1 ^ q * w t.1.2 ^ q) ∧
    (∑' t : Index V, w t.1.1 ^ q * w t.1.2 ^ q) ≤ C * price w q := by
  have p (h k : d → ℤ) : 0 ≤ w h ^ q * w k ^ q :=
    mul_nonneg (Real.rpow_nonneg (a.1 _) _) (Real.rpow_nonneg (a.1 _) _)
  have z := (summable_price a).mul_left C
  have j (r : (d → ℤ) × (d → ℤ)) :
      (∑' _i : ↥(V r.1), w r.1 ^ q * w r.2 ^ q) ≤
        C * ((2+‖latticeCast r.1‖) * w r.1 ^ q * w r.2 ^ q) := by
    rw [tsum_fintype,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (v _) (p _ _)).trans_eq (by ring)
  have r := z.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => p _ _) j
  have k : Summable fun t : Index V => w t.1.1 ^ q * w t.1.2 ^ q :=
    (summable_sigma_of_nonneg (fun t => p _ _)).mpr ⟨fun _ => (hasSum_fintype _).summable,r⟩
  refine ⟨k,?_⟩
  rw [k.tsum_sigma,price,← tsum_mul_left]
  exact r.tsum_le_tsum j z

abbrev Entry (V : (d → ℤ) → Finset (d → ℤ)) := Index V → ℂ

def matrix (e : (d → ℤ) → H) (c : Entry V) : H →L[ℂ] H :=
  ∑' t : Index V, c t • rankOne ℂ (e (t.2.val + t.1.1)) (e (t.2.val + t.1.2))

def Bounded (w : (d → ℤ) → ℝ) (c : Entry V) :=
  ∀ t : Index V, ‖c t‖ ≤ w t.1.1 * w t.1.2

theorem estimate (a : Envelope w q)
    (v : ∀ h, ((V h).card:ℝ) ≤ C * (2+‖latticeCast h‖)) (p : 0 < q) (b : q ≤ 1)
    (e : (d → ℤ) → H) (h : ∀ j, ‖e j‖ ≤ 1) (c : Entry V) (k : Bounded w c) :
    Cost (matrix e c) q (C * price w q) := by
  obtain ⟨s,m⟩ := summable_blocks a v
  have j (t : Index V) : ‖c t‖ ^ q ≤ w t.1.1 ^ q * w t.1.2 ^ q := by
    rw [← Real.mul_rpow (a.1 _) (a.1 _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (k t) p.le
  have z := s.of_nonneg_of_le (fun _ => by positivity) j
  exact Continuum.RankBound.mono
    (rank_cost c (fun t => e (t.2.val+t.1.1)) (fun t => e (t.2.val+t.1.2))
      (fun _ => h _) (fun _ => h _) p b z)
    ((z.tsum_le_tsum j s).trans m)

#print axioms estimate

end Lattice.ColdRank
