module

public import Lattice.RootOrder

/-!
# Averaging the moving edge of a weighted subset
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
namespace Lattice.RootSlices

def band (a b c : ℝ) : ℝ → ℝ := (Ico a b).indicator (fun _ => c)

theorem summable (a b c : ℝ) : Integrable (band a b c) volume :=
  (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)

theorem area {a b : ℝ} (c : ℝ) (le : a ≤ b) :
    ∫ t, band a b c t = (b-a)*c := by
  rw [band,integral_indicator measurableSet_Ico,setIntegral_const,
    Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr le),smul_eq_mul]

theorem estimate {ι : Type*} (V : Finset ι) (w y : ι → ℝ)
    (hw : ∀ m ∈ V, w m ∈ Icc (0:ℝ) 1)
    {ε K δ : ℝ} (he : 0 ≤ ε) (hk : 0 ≤ K) (hd : 0 ≤ δ)
    (cut : ∀ t ∈ Ico (0:ℝ) 1,
      |∑ m ∈ V.filter (fun m => t < w m), y m| ≤
        ∑ m ∈ V, (ε + band (w m-δ) (w m) K t)) :
    |∑ m ∈ V, w m * y m| ≤ V.card * (ε+δ*K) := by
  let f := fun m => band 0 (w m) (y m)
  let g := fun m t => band 0 1 ε t + band (w m-δ) (w m) K t
  have a (m) (_ : m ∈ V) : Integrable (f m) volume := summable _ _ _
  have b (m) (_ : m ∈ V) : Integrable (g m) volume :=
    (summable _ _ _).add (summable _ _ _)
  have le : (fun t => ‖∑ m ∈ V, f m t‖) ≤ fun t => ∑ m ∈ V, g m t := by
    intro t
    dsimp only
    rw [Real.norm_eq_abs]
    by_cases ht : t ∈ Ico (0:ℝ) 1
    · have eq (m) : f m t = if t < w m then y m else 0 := by
        simp [f,band,indicator,ht.1]
      simp only [eq,← Finset.sum_filter,g,show band 0 1 ε t = ε from indicator_of_mem ht _]
      exact cut t ht
    · have void (m) (hm : m ∈ V) : f m t = 0 :=
        indicator_of_notMem (fun h : t ∈ Ico (0:ℝ) (w m) => ht ⟨h.1,h.2.trans_le (hw m hm).2⟩) _
      rw [Finset.sum_eq_zero void,abs_zero]
      exact Finset.sum_nonneg fun m _ => add_nonneg
        (indicator_nonneg (fun _ _ => he) _) (indicator_nonneg (fun _ _ => hk) _)
  have s := (norm_integral_le_integral_norm _).trans
    (integral_mono (integrable_finsetSum V a).norm (integrable_finsetSum V b) le)
  rw [Real.norm_eq_abs,integral_finsetSum V a,integral_finsetSum V b] at s
  have left (m) (hm : m ∈ V) : ∫ t, f m t = w m * y m := by
    rw [show f m = band 0 (w m) (y m) from rfl,area _ (hw m hm).1,sub_zero]
  have right (m) (_ : m ∈ V) : ∫ t, g m t = ε+δ*K := by
    dsimp only [g]
    rw [integral_add (summable _ _ _) (summable _ _ _),area ε zero_le_one,
      area K (sub_le_self _ hd)]
    ring
  rw [Finset.sum_congr rfl left,Finset.sum_congr rfl right,Finset.sum_const,nsmul_eq_mul] at s
  exact s

#print axioms estimate

end Lattice.RootSlices
