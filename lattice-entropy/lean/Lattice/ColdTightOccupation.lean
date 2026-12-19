module

public import Lattice.ColdTightEnvelope
public import Lattice.FejerSymbolL2

/-!
# Occupation multipliers and their uniform basis limit

All Fourier basis vectors have pointwise modulus one. Thus their
multiplier differences have exactly the L² norm of the occupation
difference, independently of the Fourier index.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace ContinuousLinearMap UnitAddTorus
open scoped Classical InnerProductSpace lp ComplexConjugate
namespace Lattice.ColdTight

open Lattice.LatticeFourier (Torus basis multiplier multiplier_norm multiplier_acts)
open Lattice.Symbol (Occupation coeff)

variable {d : Type*} [Fintype d]

theorem multiplier_entry {a : UnitAddTorus d → ℝ} (ha : Occupation a) (i j : Index d) :
    ⟪basis d i,multiplier ha (basis d j)⟫_ℂ = coeff a (j-i) := by
  have h := Lattice.LatticeFourier.entry ha i j
  rw [Lattice.LatticeFourier.inner_transfer,Lattice.LatticeFourier.point_transform,
    Lattice.LatticeFourier.point_transform,← Lattice.LatticeFourier.basis_apply,
    ← Lattice.LatticeFourier.basis_apply] at h
  exact h

theorem tight_single_occupation {a : UnitAddTorus d → ℝ} (ha : Occupation a) : Tight ({multiplier ha} : Set (Op d)) := by
  let w (h : Index d) := ‖coeff a (-h)‖
  have hw : ∀ h, 0≤w h := fun _ => norm_nonneg _
  have hs₀ : Summable (fun h : Index d => ‖coeff a h‖^2) := by
    simpa only [Lattice.FejerSymbol.vector_coeff ha] using (hasSum_sq_mFourierCoeff (Lattice.FejerSymbol.vector ha)).summable
  have hs : Summable (fun h => w h^2) := (Equiv.neg (Index d)).summable_iff.mpr hs₀
  refine tight_square_envelope _ (fun A hA => ?_) w hw hs ?_
  · have h : A=multiplier ha := hA
    rw [h]; exact multiplier_norm ha
  · intro A hA i j
    have hA' : A=multiplier ha := hA
    rw [hA',multiplier_entry]
    change ‖coeff a (j-i)‖ ≤ ‖coeff a (-(i-j))‖
    rw [neg_sub]

theorem basis_difference_norm {a b : UnitAddTorus d → ℝ} (ha : Occupation a) (hb : Occupation b)
    (j : Index d) : ‖(multiplier ha-multiplier hb) (basis d j)‖ =
      ‖Lattice.FejerSymbol.vector ha - Lattice.FejerSymbol.vector hb‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Continuum.HilbertRows.square,← Continuum.HilbertRows.square]
  apply integral_congr_ae
  rw [Lattice.LatticeFourier.basis_apply,sub_apply]
  filter_upwards [Lp.coeFn_sub (multiplier ha (mFourierLp 2 (-j))) (multiplier hb (mFourierLp 2 (-j))),
    multiplier_acts ha (mFourierLp 2 (-j)), multiplier_acts hb (mFourierLp 2 (-j)),
    coeFn_mFourierLp 2 (-j),
    Lp.coeFn_sub (Lattice.FejerSymbol.vector ha) (Lattice.FejerSymbol.vector hb),
    ha.lp.coeFn_toLp,hb.lp.coeFn_toLp] with t hsub hm₁ hm₂ hFour hsub' ha' hb'
  have hn : ‖mFourier (-j) t‖ = 1 := by
    simp only [mFourier,fourier_apply,ContinuousMap.coe_mk,norm_prod,Circle.norm_coe,Finset.prod_const_one]
  rw [hsub,Pi.sub_apply,hm₁,hm₂,hFour,← sub_mul,norm_mul,hn,mul_one,hsub',Pi.sub_apply]
  change ‖(a t:ℂ)-(b t:ℂ)‖^2 = ‖(Lattice.FejerSymbol.vector ha) t - (Lattice.FejerSymbol.vector hb) t‖^2
  rw [show (Lattice.FejerSymbol.vector ha) t = (a t:ℂ) from ha',
    show (Lattice.FejerSymbol.vector hb) t = (b t:ℂ) from hb']

def UniformBasisLimit (A : ℕ → Op d) (B : Op d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j : Index d, ‖(A n - B) (basis d j)‖ ≤ ε

theorem basis_limit {a : ℕ → UnitAddTorus d → ℝ} {b : UnitAddTorus d → ℝ}
    (ha : ∀ n, Occupation (a n)) (hb : Occupation b)
    (h : Tendsto (fun n => Lattice.FejerSymbol.vector (ha n)) atTop (𝓝 (Lattice.FejerSymbol.vector hb))) :
    UniformBasisLimit (fun n => multiplier (ha n)) (multiplier hb) := by
  intro ε hε
  rw [tendsto_iff_norm_sub_tendsto_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn j
  rw [basis_difference_norm]
  exact hn.le

theorem tight_range_limit {A : ℕ → Op d} {B : Op d} (hA : ∀ n, Tight ({A n}:Set (Op d)))
    (hB : Tight ({B}:Set (Op d))) (h : UniformBasisLimit A B) : Tight (Set.range A ∪ {B}) := by
  refine ⟨?_,?_⟩
  · intro T hT
    rcases hT with hT|hT
    · obtain ⟨n,rfl⟩ := hT
      exact (hA n).contraction _ (by simp)
    · exact hB.contraction _ hT
  intro ε hε
  obtain ⟨S,hS⟩ := hB.tail (ε/2) (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h (ε/2) (half_pos hε))
  have hFinite := tight_finset_union (Finset.range N) (fun n => ({A n}:Set (Op d))) (fun n _ => hA n)
  obtain ⟨T,hT⟩ := hFinite.tail ε hε
  refine ⟨S∪T,fun X hX j => ?_⟩
  rcases hX with hX|hX
  · obtain ⟨n,rfl⟩ := hX
    by_cases hn : N≤n
    · have he : localTail S j (A n (basis d j)) =
          localTail S j (B (basis d j)) + localTail S j ((A n-B) (basis d j)) := by
        rw [sub_apply,← map_add,add_sub_cancel]
      refine (local_tail_subset Finset.subset_union_left j _).trans ?_
      rw [he]
      exact (norm_add_le _ _).trans ((add_le_add (hS B (by simp) j)
        ((local_tail_contract S j _).trans (hN n hn j))).trans_eq (by ring))
    · refine (local_tail_subset Finset.subset_union_right j _).trans (hT (A n) ?_ j)
      exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (lt_of_not_ge hn),by simp⟩⟩
  · exact (local_tail_subset Finset.subset_union_left j _).trans ((hS X hX j).trans (by linarith))

theorem tight_occupations {a : ℕ → UnitAddTorus d → ℝ} {b : UnitAddTorus d → ℝ}
    (ha : ∀ n, Occupation (a n)) (hb : Occupation b)
    (h : Tendsto (fun n => Lattice.FejerSymbol.vector (ha n)) atTop (𝓝 (Lattice.FejerSymbol.vector hb))) :
    Tight (Set.range (fun n => multiplier (ha n)) ∪ {multiplier hb}) :=
  tight_range_limit (fun n => tight_single_occupation (ha n)) (tight_single_occupation hb) (basis_limit ha hb h)

end Lattice.ColdTight
