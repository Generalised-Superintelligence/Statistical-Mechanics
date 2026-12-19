module

public import Lattice.CrossPolyVarianceTurns
public import Lattice.CrossVariance

/-! Uniform two-sided directional lattice discrepancy for flat regular-open windows. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open scoped Classical Pointwise RealInnerProductSpace
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample Lattice.Sampling
open Lattice.TubeCounting (point cellDiameter)
open Lattice.SamplingPoly
open Continuum.Directions Continuum.SpectralBody
namespace Lattice.CrossPoly

variable {d : Type*} [Fintype d]

theorem uniform_long_defect (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D)) (regular : interior (closure (region D)) = region D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (h : d → ℤ) (m : ℕ) (L : ℝ), 1 ≤ L →
      (m:ℝ)*‖vec h‖ ≤ 3*L → ∀ θ ∈ unitCell,
      0 ≤ (m:ℝ)*(areaInv d L*crossings (sites bnd L θ) h) -
        areaInv d L*crossings (sites bnd L θ) (m • h) ∧
      (m:ℝ)*(areaInv d L*crossings (sites bnd L θ) h) -
        areaInv d L*crossings (sites bnd L θ) (m • h) ≤
        (m:ℝ)*(K*((m:ℝ)*‖vec h‖+1+cellDiameter d)^2/L) := by
  obtain ⟨K,hK,H⟩ := uniform_turns D op bnd flat regular
  refine ⟨K,hK,?_⟩
  intro h m L p hm θ hθ
  let A := sites bnd L θ
  have eqNat := long_crossings A h m
  have eq : (m:ℝ)*crossings A h = crossings A (m • h) +
      ∑ k ∈ Finset.range m, ((turns A (k • h) h).card : ℝ) := by exact_mod_cast eqNat
  have pos : 0 ≤ areaInv d L := by unfold areaInv; positivity
  have id : (m:ℝ) * (areaInv d L * crossings A h) -
      areaInv d L * crossings A (m • h) =
      ∑ k ∈ Finset.range m, areaInv d L * ((turns A (k • h) h).card : ℝ) := by
    rw [← Finset.mul_sum]
    linear_combination (areaInv d L) * eq
  rw [id]
  refine ⟨Finset.sum_nonneg (fun k _ => mul_nonneg pos (Nat.cast_nonneg _)),?_⟩
  calc
    _ ≤ ∑ k ∈ Finset.range m, K*((m:ℝ)*‖vec h‖+1+cellDiameter d)^2/L := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : (k:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast (Finset.mem_range.mp hk)
      have e := mul_le_mul_of_nonneg_right hk' (norm_nonneg (vec h))
      refine (H h k L p (e.trans hm) θ hθ).trans ?_
      gcongr
      positivity [TubeCounting.cellDiameter_pos (d:=d)]
    _ = _ := by simp

theorem short_discrepancy_of_bound (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (τ : Measure (Sphere (E d))) [IsFiniteMeasure τ] {M H K L : ℝ}
    (model : Models (angular (region D)) τ M) (Hpos : 0 ≤ H) (Kpos : 0 ≤ K)
    (p : 1 ≤ L) (θ : d → ℝ) (h : d → ℤ)
    (sampleBound : ∀ h : d → ℤ,
      |crossingDefect (L • D) (sites bnd L θ) (areaInv d L) h| ≤ H)
    (longBound : ∀ (m:ℕ), (m:ℝ)*‖vec h‖ ≤ 3*L →
      0 ≤ (m:ℝ)*(areaInv d L*crossings (sites bnd L θ) h) -
        areaInv d L*crossings (sites bnd L θ) (m • h) ∧
      (m:ℝ)*(areaInv d L*crossings (sites bnd L θ) h) -
        areaInv d L*crossings (sites bnd L θ) (m • h) ≤
        (m:ℝ)*(K*((m:ℝ)*‖vec h‖+1+cellDiameter d)^2/L))
    (short : ‖vec h‖ ≤ L^(1/5:ℝ)) :
    |crossingDefect (L • D) (sites bnd L θ) (areaInv d L) h| ≤
      (H+3*M+K*(3+cellDiameter d)^2)/L^(1/5:ℝ) := by
  let t := L^(1/5:ℝ)
  have t1 : 1 ≤ t := Real.one_le_rpow p (by positivity)
  have tp := zero_lt_one.trans_le t1
  have lp := zero_lt_one.trans_le p
  have hpow : t^5 = L := by
    unfold t
    rw [← Real.rpow_natCast,← Real.rpow_mul lp.le]
    norm_num
  let m := ⌈t⌉₊
  have mt : t ≤ (m:ℝ) := Nat.le_ceil _
  have mp : 0 < (m:ℝ) := tp.trans_le mt
  have m2 : (m:ℝ) ≤ 2*t := by linarith [(Nat.ceil_lt_add_one tp.le).le]
  have m3 : (m:ℝ)+1 ≤ 3*t := by linarith
  have hprod : (m:ℝ)*‖vec h‖ ≤ 2*t^2 := by
    calc
      _ ≤ (2*t)*t := mul_le_mul m2 short (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have t2 : t^2 ≤ L := by rw [← hpow]; exact pow_le_pow_right₀ t1 (by norm_num)
  have hmL : (m:ℝ)*‖vec h‖ ≤ 3*L := by linarith [hprod,t2]
  let X := K*((m:ℝ)*‖vec h‖+1+cellDiameter d)^2/L
  have Xpos : 0 ≤ X := by dsimp [X]; positivity
  let A := sites bnd L θ
  let N := fun h : d → ℤ => areaInv d L * (crossings A h : ℝ)
  let G := fun h : d → ℤ => areaInv d L * volumeLoss (L • D) h
  let W := width τ (vec h)
  have shortG : |G h - W| ≤ (M/L)*‖vec h‖^2 :=
    Lattice.TubeAbsolute.normalized_loss_bound D op bnd τ model lp h
  have longG := Lattice.TubeAbsolute.normalized_loss_bound D op bnd τ model lp (m • h)
  rw [Lattice.TubeCounting.direction_scale m h,Continuum.Directions.scale τ (vec h) mp.le,
    norm_smul_of_nonneg mp.le] at longG
  have longG' : |G (m • h) - (m:ℝ)*W| ≤ (M/L)*((m:ℝ)*‖vec h‖)^2 := longG
  have sb : |N (m • h) - G (m • h)| ≤ H := by
    simpa only [crossingDefect,mul_sub] using sampleBound (m • h)
  have lb : 0 ≤ (m:ℝ)*N h - N (m • h) ∧
      (m:ℝ)*N h - N (m • h) ≤ (m:ℝ)*X := longBound m hmL
  have est : |N h-G h| ≤ H/(m:ℝ)+(M/L)*((m:ℝ)+1)*‖vec h‖^2+X := by
    have e : (m:ℝ)*(N h-G h) = ((m:ℝ)*N h-N (m • h)) +
      (N (m • h)-G (m • h)) + (G (m • h)-(m:ℝ)*W) - (m:ℝ)*(G h-W) := by ring
    have r₁ : |(m:ℝ)*N h-N (m • h)| ≤ (m:ℝ)*X := by rw [abs_of_nonneg lb.1]; exact lb.2
    have r₂ : |(m:ℝ)*(G h-W)| ≤ (m:ℝ)*((M/L)*‖vec h‖^2) := by
      rw [abs_mul,abs_of_nonneg mp.le]; exact mul_le_mul_of_nonneg_left shortG mp.le
    have b := abs_sub_le (((m:ℝ)*N h-N (m • h))+(N (m • h)-G (m • h))+(G (m • h)-(m:ℝ)*W)) 0 ((m:ℝ)*(G h-W))
    rw [sub_zero,zero_sub,abs_neg] at b
    have b' : |((m:ℝ)*N h-N (m • h))+(N (m • h)-G (m • h))+(G (m • h)-(m:ℝ)*W) -
        (m:ℝ)*(G h-W)| ≤
        (m:ℝ)*X+H+(M/L)*((m:ℝ)*‖vec h‖)^2+(m:ℝ)*((M/L)*‖vec h‖^2) := by
      simpa only [sub_zero,zero_sub,abs_neg] using
        (b.trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add r₁ sb)) longG')) r₂))
    rw [← e,abs_mul,abs_of_nonneg mp.le] at b'
    apply (mul_le_mul_iff_right₀ mp).mp
    refine b'.trans_eq ?_
    field_simp
    ring
  have one : H/(m:ℝ) ≤ H/t := div_le_div_of_nonneg_left Hpos tp mt
  have two : (M/L)*((m:ℝ)+1)*‖vec h‖^2 ≤ 3*M/t := by
    have q : (M/L)*((m:ℝ)+1)*‖vec h‖^2 ≤ (M/L)*(3*t)*t^2 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left m3 (by positivity [model.nonneg]))
        (pow_le_pow_left₀ (norm_nonneg _) short _) (sq_nonneg _) (by positivity [model.nonneg])
    calc
      _ ≤ (M/L)*(3*t)*t^2 := q
      _ = (3*M/t)*(t^4/L) := by field_simp
      _ ≤ 3*M/t := by
        apply mul_le_of_le_one_right (by positivity [model.nonneg])
        rw [div_le_one lp,← hpow]
        exact pow_le_pow_right₀ t1 (by norm_num)
  have cpos := TubeCounting.cellDiameter_pos (d:=d)
  have r : (m:ℝ)*‖vec h‖+1+cellDiameter d ≤ (3+cellDiameter d)*t^2 := by
    have h2 : 1 ≤ t^2 := one_le_pow₀ t1
    nlinarith [mul_le_mul_of_nonneg_left h2 cpos.le]
  have three : X ≤ K*(3+cellDiameter d)^2/t := by
    dsimp [X]
    calc
      _ ≤ K*((3+cellDiameter d)*t^2)^2/L := by gcongr
      _ = _ := by rw [← hpow]; field_simp
  rw [crossingDefect,mul_sub]
  exact est.trans ((add_le_add (add_le_add one two) three).trans_eq (by ring))

end Lattice.CrossPoly
#print axioms Lattice.CrossPoly.uniform_long_defect
#print axioms Lattice.CrossPoly.short_discrepancy_of_bound
