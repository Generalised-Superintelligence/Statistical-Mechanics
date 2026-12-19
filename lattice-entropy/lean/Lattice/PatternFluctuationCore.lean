module

public import Lattice.PatternBill
public import Lattice.PatternMeasure

/-!
# Controlling the fluctuation by smoothing and the motion of the pooled statistic
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Real
open scoped Classical BigOperators Pointwise
open Lattice.Crystal Lattice.Sampling Lattice.Rescale Lattice.ConvexSample Lattice.Atoms
open Lattice.Pattern Lattice.PatternMeasure
namespace Lattice.PatternFluctuation

variable {d : Type*} [Fintype d]

theorem norm_difference {B : Finset (d → ℤ)} {R : ℝ} (radius : ∀ a ∈ B, ‖vec a‖ ≤ R)
    {a b : d → ℤ} (ha : a ∈ B) (hb : b ∈ B) : ‖vec (b-a)‖ ≤ 2*R := by
  have he : vec (b-a)=vec b-vec a := by
    ext i
    change ((b i-a i:ℤ):ℝ) = (b i:ℝ)-(a i:ℝ)
    push_cast
    rfl
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith [radius a ha,radius b hb])

omit [Fintype d] in
theorem double_sum_bound (B : Finset (d → ℤ)) (f : (d → ℤ) → (d → ℤ) → ℝ)
    {K : ℝ} (hK : 0≤K) (bound : ∀ a ∈ B, ∀ b ∈ B, f a b ≤ K) :
    (∑ a ∈ B, ∑ b ∈ B, f a b) ≤ ((B.card:ℝ)+1)^2*K := by
  calc
    _ ≤ ∑ a ∈ B, ∑ b ∈ B, K := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => bound a ha b hb
    _ = (B.card:ℝ)^2*K := by simp [pow_two,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith : (B.card:ℝ) ≤ (B.card:ℝ)+1) 2) hK

theorem pool_ratio {L : ℝ} (hL : 1≤L) (a : d → ℤ) :
    (crossings (PatternBill.poolBox d L) a:ℝ)/((PatternBill.poolBox d L).card:ℝ) ≤
      (Fintype.card d:ℝ)*‖vec a‖/L^(1/4:ℝ) := by
  let n := ⌊L^(1/4:ℝ)⌋₊
  have hW : 0 < ((PatternBill.poolBox d L).card:ℝ) := by
    exact_mod_cast (PatternBill.pool_nonempty (d:=d) L).card_pos
  have hp : 0 < L^(1/4:ℝ) := rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hn : L^(1/4:ℝ) ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one _).le
  apply (div_le_iff₀ hW).mpr
  calc
    _ ≤ ((PatternBill.poolBox d L).card:ℝ)*(Fintype.card d:ℝ)*‖vec a‖/((n:ℝ)+1) :=
      PatternCube.crossings_bound n a
    _ ≤ ((PatternBill.poolBox d L).card:ℝ)*(Fintype.card d:ℝ)*‖vec a‖/L^(1/4:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hp hn
    _ = _ := by ring

variable {q : Finset (d → ℤ) → ℝ} {B : Finset (d → ℤ)} {M J R L : ℝ}

theorem surrogate_pair (hq : q ∅=0) (hM : 0≤M) (cap : ∀ T, T⊆B → |q T|≤M)
    (hL : 1≤L) (hR : 1≤R) (hJ : 0≤J) (radius : ∀ a ∈ B, ‖vec a‖ ≤ R)
    (A A' : Finset (d → ℤ)) (hdist : areaInv d L*distance A A' ≤ J) :
    |areaInv d L*(surrogate q B id (PatternBill.poolBox d L) A/((PatternBill.poolBox d L).card:ℝ) -
      surrogate q B id (PatternBill.poolBox d L) A'/((PatternBill.poolBox d L).card:ℝ))| ≤
      (4*J*(Fintype.card d:ℝ))*M*((B.card:ℝ)+1)^2*R^2/L^(1/4:ℝ) := by
  let W := PatternBill.poolBox d L
  let r := areaInv d L
  let w : ℝ := W.card
  have wp : 0<w := by
    change 0 < (W.card:ℝ)
    exact_mod_cast (PatternBill.pool_nonempty (d:=d) L).card_pos
  have rp : 0≤r := by unfold r areaInv; positivity
  have dp : 0≤distance A A' := tsum_nonneg fun _ => abs_nonneg _
  have hp : 0<L^(1/4:ℝ) := rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hm := PatternCompare.move hq hM cap W A A' id
  have ee : r*(surrogate q B id W A/w-surrogate q B id W A'/w) =
      (r/w)*(surrogate q B id W A-surrogate q B id W A') := by ring
  change |r*(surrogate q B id W A/w-surrogate q B id W A'/w)| ≤ _
  rw [ee,abs_mul,abs_of_nonneg (div_nonneg rp wp.le)]
  refine (mul_le_mul_of_nonneg_left hm (div_nonneg rp wp.le)).trans ?_
  have hS : (r/w)*(2*M*(∑ a ∈ B, 2*(crossings W (id a):ℝ)*distance A A')) =
      4*M*∑ a ∈ B, ((crossings W a:ℝ)/w)*(r*distance A A') := by
    simp_rw [Finset.mul_sum,id_eq]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hS]
  have hJ' : r*distance A A' ≤ J := hdist
  have hb : ∀ a ∈ B, (crossings W a:ℝ)/w ≤ (Fintype.card d:ℝ)*R/L^(1/4:ℝ) := by
    intro a ha
    exact (pool_ratio hL a).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (radius a ha) (Nat.cast_nonneg _)) hp.le)
  have hsum : (∑ a ∈ B, ((crossings W a:ℝ)/w)*(r*distance A A')) ≤
      (B.card:ℝ)*((Fintype.card d:ℝ)*R/L^(1/4:ℝ)*J) := by
    calc
      _ ≤ ∑ a ∈ B, (Fintype.card d:ℝ)*R/L^(1/4:ℝ)*J := Finset.sum_le_sum fun a ha =>
        mul_le_mul (hb a ha) hJ' (mul_nonneg rp dp) (by positivity)
      _ = _ := by simp
  have hcard : (B.card:ℝ) ≤ ((B.card:ℝ)+1)^2 := by nlinarith [sq_nonneg (B.card:ℝ)]
  have hRs : R ≤ R^2 := by nlinarith
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  calc
    _ = (4*J*(Fintype.card d:ℝ))*M*((B.card:ℝ)*R)/L^(1/4:ℝ) := by ring
    _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul hcard hRs (zero_le_one.trans hR) (sq_nonneg _)) (by positivity)) hp.le).trans_eq (by ring)

variable {D : Set (d → ℝ)}

theorem deviation_reduction (op : IsOpen D) (bd : Bornology.IsBounded D) (hL : 0<L)
    (q : Finset (d → ℤ) → ℝ) (B W : Finset (d → ℤ)) (θ : d → ℝ) {C : ℝ}
    (moveBound : ∀ φ ∈ unitCell,
      |areaInv d L*(surrogate q B id W (sites bd L θ)/(W.card:ℝ) -
        surrogate q B id W (sites bd L φ)/(W.card:ℝ))| ≤ C) :
    |areaInv d L*(score q B id (sites bd L θ)-ShiftTrace.mean (score q B id) (sites bd L))| ≤
      smoothingError q B W id L (sites bd L θ) +
      (∫ φ in unitCell, smoothingError q B W id L (sites bd L φ)) + C := by
  let A := sites bd L
  let F := score q B id
  let G := fun S => surrogate q B id W S/(W.card:ℝ)
  let r := areaInv d L
  let X := smoothingError q B W id L
  have hF := ShiftTrace.sites_integrable op bd hL F
  have hG := ShiftTrace.sites_integrable op bd hL G
  have hg := ShiftTrace.against_mean G A hG θ r C moveBound
  have he : r*(ShiftTrace.mean F A-ShiftTrace.mean G A) = ∫ φ in unitCell, r*(F (A φ)-G (A φ)) := by
    rw [integral_const_mul,integral_sub hF hG]
    rfl
  have hm : |r*(ShiftTrace.mean F A-ShiftTrace.mean G A)| ≤ ∫ φ in unitCell, X (A φ) := by
    rw [he]
    exact abs_integral_le_integral_abs
  have e : r*(F (A θ)-ShiftTrace.mean F A) = r*(F (A θ)-G (A θ))+
      r*(G (A θ)-ShiftTrace.mean G A)-r*(ShiftTrace.mean F A-ShiftTrace.mean G A) := by ring
  change |r*(F (A θ)-ShiftTrace.mean F A)| ≤ X (A θ)+(∫ φ in unitCell, X (A φ))+C
  rw [e]
  refine (abs_sub ..).trans ?_
  have hfg : |r*(F (A θ)-G (A θ))+r*(G (A θ)-ShiftTrace.mean G A)| ≤ X (A θ)+C :=
    (abs_add_le ..).trans (add_le_add le_rfl hg)
  exact (add_le_add hfg hm).trans_eq (by ring)

end Lattice.PatternFluctuation
