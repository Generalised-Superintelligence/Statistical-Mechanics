module

public import Lattice.PropagationFaces
public import Lattice.PropagationScale
public import Lattice.PropagationThermal
public import Lattice.FlowFamily

/-!
# Subpower rank bounds uniform down to zero temperature
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
open Lattice.CropBox (Grid rect)
open Lattice.CropSecond (low)
open Lattice.CropLimit (axisBox mem_axisBox card_axisBox)
open Lattice.Propagation (Near)
open Lattice.PropagationRange (Covers)
open Lattice.Rescale (areaInv)
open Continuum.WidthOperator (Valid)
open MeasureTheory
open scoped ContDiff
open Lattice.PropagationFaces
open Lattice.PropagationResidue (residue)
open Lattice.PropagationThermal (CoolingControl)
open Lattice.RationalDegree (radius)
open Lattice.FlowCrops (Rank)
namespace Lattice.FlowRank

variable {d : Type*} [Fintype d] {e : UnitAddTorus d → ℝ} {μ q σ δ R : ℝ} {r n : ℕ}

theorem low_card {w : d → ℝ} (hw : Valid w) (i : d) {a : ℝ}
    (ha : 1 ≤ a) (ua : a ≤ 2) (hr : 1 ≤ r) :
    |areaInv d r| * ((low w i a r).card:ℝ) ≤ (4:ℝ)^Fintype.card d * r := by
  have h : Valid (Function.update w i (a+2)) := by
    intro j
    by_cases g : j=i
    · subst j
      rw [Function.update_self]
      exact ⟨by linarith,by linarith⟩
    rw [Function.update_of_ne g];exact hw j
  have k := Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_card (CropSecond.low_subset w i a r))
  have u := k.trans (CropLocalRate.rect_card_max r h)
  rw [areaInv,abs_of_pos (by positivity : 0 < (r:ℝ)/r^Fintype.card d)]
  exact (mul_le_mul_of_nonneg_left u (by positivity)).trans_eq (by field_simp)

theorem residual {S : Finset (Grid d)}
    (h : |areaInv d r| * (S.card:ℝ) ≤ (4:ℝ)^Fintype.card d * r)
    (u : (r:ℝ)*δ^q ≤ R) (hp : 0 ≤ δ) :
    |areaInv d r| * residue q δ S ≤ 2^q * (2*(4:ℝ)^Fintype.card d*R) := by
  have g : |areaInv d r| * (S.card:ℝ) * δ^q ≤ 4^Fintype.card d*R := by
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ δ^q)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left u (by positivity)
  unfold residue
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

def allowance (d : Type*) [Fintype d] (q R : ℝ) :=
  coefficient d*30*4^q + 2^q*(2*(4:ℝ)^Fintype.card d*R)

theorem total {w : d → ℝ} (hw : Valid w) (i : d) {a : ℝ}
    (ha : 1 ≤ a) (ua : a ≤ 2) (hr : 1 ≤ r) (hσ : 0 < σ)
    (small : n * radius n ≤ 30*r) (loss : (n:ℝ)*radius n ≤ 30*(r:ℝ)^σ)
    (u : (r:ℝ)*δ^q ≤ R) (hp : 0 ≤ δ) (hR : 0 ≤ R) :
    |areaInv d r| * (((layer r (n*radius n) (upper w i a r)).card:ℝ)*4^q+
      residue q δ (low w i a r)) ≤ allowance d q R * (r:ℝ)^σ := by
  rw [mul_add,allowance,add_mul,← mul_assoc]
  have l := normalized (upper w i a r) hr small
  rw [Nat.cast_mul] at l
  have c : 0 ≤ coefficient d := by unfold coefficient;positivity
  have h := l.trans (mul_le_mul_of_nonneg_left loss c)
  exact add_le_add ((mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (4:ℝ)^q)).trans_eq
    (by ring)) ((residual (low_card hw i ha ua hr) u hp).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by exact_mod_cast hr) hσ.le)))

/-- The multiplicative constant is uniform in the crop, scale, and
temperature. Every positive Schatten order and every positive loss work. -/
theorem uniform (me : Measurable e) (he : ContDiff ℝ ∞ (e ∘ Angular.wrap))
    (hc : CoolingControl e μ) (hq : 0 < q) (hσ : 0 < σ) :
    ∃ W ≥ 1, ∀ T : ℝ, 0 ≤ T → Rank (Cooling.valid me μ T) q σ W := by
  obtain ⟨k,s⟩ := PropagationScale.choose hσ hq
  obtain ⟨L,hL,ap⟩ := PropagationThermal.approximable he hc (2*k)
  let R := (2:ℝ)^((k:ℝ)*q)*(L+1)^q
  refine ⟨max 1 (allowance d q R),le_max_left ..,?_⟩
  intro T ht r hr w hw i a ha ua
  obtain ⟨n,hn,small,loss,scale⟩ := s r hr
  obtain ⟨v,hv,hb,dist⟩ := ap n hn T ht
  let δ := (L+1)/(n:ℝ)^k
  have hp : 0 < δ := by unfold δ;positivity
  have cost := PropagationResidue.cost (q:=q) (Cooling.valid me μ T) hv.measurable hb
    (covers_low hw i a r (n*radius n)) hp (dist.trans (PropagationScale.squash hL hn k))
  have u : (r:ℝ)*δ^q ≤ R := PropagationScale.power_error hn (by positivity) scale
  refine ⟨_,cost,(total hw i ha ua hr hσ small loss u hp.le (by unfold R;positivity)).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

#print axioms uniform

/-- Only the separated-strip response remains to obtain the two uniform
variance-subtracted estimates in FlowFamily. -/
theorem bounds (me : Measurable e) (he : ContDiff ℝ ∞ (e ∘ Angular.wrap))
    (hc : CoolingControl e μ) {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    {t₀ k m A : ℝ} (hk : 0 < k) (hm : 0 ≤ m) (hA : 0 ≤ A)
    (flat : ∀ T ∈ Ioc (0:ℝ) t₀, FlowCrops.Response (Cooling.valid me μ T) bd k m A) :
    FlowFamily.Bounds me μ t₀ bd := by
  refine ⟨?_,k,m,A,hk,hm,hA,flat⟩
  intro p hp η hη
  obtain ⟨W,hW,u⟩ := uniform me he hc hp.1 hη
  exact ⟨W,hW,fun T ht => u T ht.1.le⟩

#print axioms bounds

end Lattice.FlowRank
