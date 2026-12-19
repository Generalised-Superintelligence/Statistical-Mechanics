module

public import Lattice.WarmChebSeries
public import Lattice.WarmTrace
public import Lattice.WarmDifferenceCost

@[expose] public section

noncomputable section
open Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ComplexConjugate
open Polynomial Polynomial.Chebyshev
open Continuum.TraceWeight (Represents)
open Continuum.RankBound (Cost)
open Lattice.WarmTrace (Op Weight)

namespace Lattice.WarmAssemble

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The nth term of the difference of Chebyshev series, before
multiplication by the scalar coefficient. -/
def difference (A B : Op H) (n : ℕ) : Op H :=
  aeval A (T ℝ (n:ℤ)) - aeval B (T ℝ (n:ℤ))

/-- The quadratic cost controls every degree simultaneously. -/
theorem difference_cost {A B : Op H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {ρ M : ℝ} (hρ : ρ ≤ 1) (ha : ‖A‖ ≤ ρ) (hb : ‖B‖ ≤ ρ)
    (h : Cost (A-B) 1 M) (n : ℕ) :
    Cost (difference A B n) 1 (((n:ℝ)+1)^2*M) := by
  have hM : 0 ≤ M := Continuum.RankBound.nonneg h
  have hc := Lattice.WarmDifference.difference_cost_general h
    (fun k => Lattice.WarmCheb.U_bound hA (ha.trans hρ) k)
    (fun k => Lattice.WarmCheb.T_bound hB (hb.trans hρ) k) n
  refine Continuum.RankBound.mono hc ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2) hM

set_option maxHeartbeats 1000000 in
/-- For a scalar Chebyshev expansion with quadratically weighted
summable coefficients, the difference of the corresponding operator
functions has a trace weight. Its evaluation at the identity is the
absolutely convergent sum of the individual polynomial traces. -/
theorem trace_series {A B : Op H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {ρ M : ℝ} (hρ : ρ ≤ 1) (ha : ‖A‖ ≤ ρ) (hb : ‖B‖ ≤ ρ)
    (h : Cost (A-B) 1 M) (c : ℕ → ℝ) (f : ℝ → ℝ)
    (hc : Summable fun n => |c n| * ((n:ℝ)+1)^2)
    (hs : ∀ x, |x| ≤ ρ →
      HasSum (fun n : ℕ => c n * (T ℝ (n:ℤ)).eval x) (f ((1+x)/2))) :
    ∃ F : Weight H, Represents
      (cfc f ((2:ℝ)⁻¹ • (1+A)) - cfc f ((2:ℝ)⁻¹ • (1+B))) F ∧
      ∃ g : ℕ → ℂ, HasSum g (F 1) ∧
        ∀ n, ‖g n‖ ≤ |c n| * ((n:ℝ)+1)^2*M ∧
          ∃ W : Weight H, Represents (difference A B n) W ∧
            g n = (c n:ℂ)*W 1 := by
  let D := difference A B
  let K := fun n : ℕ => ((n:ℝ)+1)^2*M
  have hK (n : ℕ) : Cost (D n) 1 (K n) := difference_cost hA hB hρ ha hb h n
  obtain ⟨W,rep,hW⟩ := WarmTrace.weights_of_cost hK
  let E := fun n => c n • D n
  let V : ℕ → Weight H := fun n => c n • W n
  let C := fun n : ℕ => |c n| * ((n:ℝ)+1)^2*M
  have hC : Summable C := hc.mul_right M
  have cost (n : ℕ) : Cost (E n) 1 (C n) := by
    have hscale := Continuum.RankBound.scale (hK n) (c n:ℂ)
    simpa only [E,K,C,Complex.coe_smul,Complex.norm_real,Real.norm_eq_abs,
      Real.rpow_one,mul_assoc] using hscale
  have hE (n : ℕ) : Represents (E n) (V n) := Continuum.TraceWeight.smul (rep n) (c n)
  have hA' := Lattice.WarmCheb.weighted_series hA hρ ha c f hc hs
  have hB' := Lattice.WarmCheb.weighted_series hB hρ hb c f hc hs
  have sumE : HasSum E
      (cfc f ((2:ℝ)⁻¹ • (1+A)) - cfc f ((2:ℝ)⁻¹ • (1+B))) := by
    refine (hA'.sub hB').congr_fun (fun n => ?_)
    simp only [E,D,difference,smul_sub]
  obtain ⟨hrep,_,hev⟩ := WarmTrace.series cost hC sumE hE
  let F := ∑' n,V n
  let g := fun n => (c n:ℂ)*W n 1
  have hg (n : ℕ) : g n = V n 1 := by simp [g,V,Complex.real_smul]
  refine ⟨F,hrep,g,?_,?_⟩
  · exact (hev (1 : Op H)).congr_fun hg
  · intro n
    refine ⟨?_,W n,rep n,rfl⟩
    change ‖(c n:ℂ)*W n 1‖ ≤ C n
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hw := (W n).le_opNorm (1 : Op H)
    have one : ‖(1 : Op H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have test : ‖W n 1‖ ≤ K n := hw.trans
      ((mul_le_of_le_one_right (norm_nonneg _) one).trans (hW n))
    exact (mul_le_mul_of_nonneg_left test (abs_nonneg _)).trans_eq
      (by dsimp [K,C]; ring)

#print axioms difference_cost
#print axioms trace_series

end Lattice.WarmAssemble
