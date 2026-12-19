module

public import Thermal.CellAverage
public import Thermal.TiltedDensity

/-!
# Reading the exchange response from a finite test

An n-cell and its incident bonds suffice to measure a period average.
A good window then has the exact orbit signal. The estimate below
requires no independence of the bonds on the cell.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Thermal.Grid Thermal.Specification Thermal.SquareSignal
open Thermal.Pure Thermal.Periodic Thermal.Patterns Thermal.WindowTest
open Thermal.TiltedBudget Thermal.TiltedDensity Thermal.PeriodicDefects

namespace Thermal.LocalSignal

def cell (n : ℕ) := ExchangeBox.cube 2 n ∪
  (ExchangeBox.cube 2 n).biUnion fun i => steps.image (fun z => i-z)

def read (n : ℕ) (x : State) := ExchangeBox.average (signal x) n

variable {n : ℕ} {x q : State} {S T : Finset Plane} {P Q : State → Prop}

theorem local_read (h : ∀ i ∈ cell n, x i = q i) : read n x = read n q := by
  unfold read ExchangeBox.average
  congr 1
  apply sum_congr rfl
  intro i _
  have a : loc i ∈ ExchangeBox.cube 2 n := mem_image_of_mem _ (mem_univ _)
  have b := h _ (mem_union_left _ a)
  unfold signal
  congr 1
  apply sum_congr rfl
  intro z hz
  have c := h _ (mem_union_right _ (mem_biUnion.mpr ⟨_,a,mem_image_of_mem _ hz⟩))
  simp only [Cuts.pair,Cuts.sign,b,c]

theorem cont (n : ℕ) : Continuous (read n) :=
  (continuous_finsetSum _ fun _ _ => continuous_signal _).div_const _

theorem two (p : 0 < n) (x : State) : |read n x| ≤ 2 := by
  have a : 0 < (Fintype.card (Box 2 n) : ℝ) := by rw [Grid.count]; positivity
  rw [read,ExchangeBox.average,abs_div,abs_of_pos a,div_le_iff₀ a]
  apply (abs_sum_le_sum_abs ..).trans
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm] using
    sum_le_sum (s := (univ : Finset (Box 2 n))) (fun i _ => ExchangeError.two x (loc i))

theorem mean (p : 0 < n) {μ : Law Plane} (inv : Invariant μ) :
    (∫ x, read n x ∂(μ : Measure State)) = response μ := by
  have a : 0 < (Fintype.card (Box 2 n) : ℝ) := by rw [Grid.count]; positivity
  unfold read ExchangeBox.average
  rw [integral_div,integral_finsetSum _ (f := fun i x => signal x (loc i))
    (fun i _ => (continuous_signal _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  simp only [TiltedDensity.signal_mean inv,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ a.ne'

theorem good (a : (0:Plane) ∉ defects P T x) :
    ∃ q, P q ∧ ∀ i ∈ T, x i = q i := by
  simp only [defects,Set.mem_ofPred_eq,add_zero] at a
  push Not at a
  exact a

def Favors (n : ℕ) (P Q : State → Prop) (q : State) (δ d : ℝ) :=
  ∀ y, P y → (Q y ∧ read n y = read n q) ∨
    |δ| * d ≤ δ * (read n q - read n y)

theorem point {δ d : ℝ} (p : 0 < n) (pos : 0 ≤ d)
    (f : Favors n P Q q δ d) (s : S ⊆ T) (a : cell n ⊆ T) (x : State) :
    |δ| * d * failed Q S 0 x ≤ (4+d)*|δ| * failed P T 0 x +
      δ * (read n q - read n x) := by
  by_cases h : (0:Plane) ∈ defects P T x
  · have r : |δ * (read n q - read n x)| ≤ |δ| * 4 := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (abs_sub ..).trans (by linarith only [two p q,two p x])
    have b : failed Q S 0 x ≤ 1 := by unfold failed; split <;> norm_num
    have z := mul_le_mul_of_nonneg_left b (mul_nonneg (abs_nonneg δ) pos)
    rw [show failed P T 0 x = 1 by simp [failed,h]]
    linarith only [z,(abs_le.mp r).1]
  · obtain ⟨y,b,e⟩ := good h
    rw [show failed P T 0 x = 0 by simp [failed,h],mul_zero,zero_add,
      local_read (q := y) (fun i hi => e i (a hi))]
    rcases f y b with ⟨w,t⟩|u
    · have r : (0:Plane) ∉ defects Q S x := by
        intro k
        obtain ⟨i,l,m⟩ := k y w
        exact m (by rw [add_zero,e i (s l)])
      simp [failed,r,t]
    · have z : failed Q S 0 x ≤ 1 := by unfold failed; split <;> norm_num
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) pos) z).trans u

theorem expected {δ d : ℝ} {μ : Law Plane} (inv : Invariant μ) (p : 0 < n)
    (pos : 0 ≤ d) (f : Favors n P Q q δ d) (s : S ⊆ T) (a : cell n ⊆ T) :
    |δ| * d * chance μ Q S 0 ≤ (4+d)*|δ| * chance μ P T 0 +
      δ * (read n q - response μ) := by
  have u := ((WindowTest.continuous Q S 0).integrable_of_hasCompactSupport
    (μ := (μ : Measure State)) (HasCompactSupport.of_compactSpace _)).const_mul (|δ| * d)
  have v := ((WindowTest.continuous P T 0).integrable_of_hasCompactSupport
    (μ := (μ : Measure State)) (HasCompactSupport.of_compactSpace _)).const_mul ((4+d)*|δ|)
  have z : Integrable (fun x => δ * (read n q - read n x)) (μ : Measure State) :=
    ((integrable_const _).sub ((cont n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).const_mul δ
  have b := integral_mono u (v.add z) (point p pos f s a)
  simp only [Pi.add_apply] at b
  rw [integral_add v z,integral_const_mul,integral_const_mul,integral_const_mul,
    PeriodicDefects.expectation,PeriodicDefects.expectation,
    integral_sub (integrable_const _) ((cont n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),integral_const,probReal_univ,one_smul,mean p inv] at b
  exact b

theorem selection {δ d β κ J K : ℝ} {μ : Law Plane} (temp : 0 < β)
    (p : 0 < n) (hq : P q) (periodic : ∀ r, P r → Repeats n r)
    (cost : DefectBound.Pays J P (enlarge n T) κ) (s : S ⊆ T) (a : cell n ⊆ T)
    (shift : δ = K-J) (pos : 0 ≤ d) (f : Favors n P Q q δ d)
    (small : (4+d)*|δ| ≤ κ) (law : IsGibbs (dipolar K) β μ)
    (inv : Invariant μ) :
    |δ| * d * chance μ Q S 0 ≤ CodedPressure.rate β (κ-(4+d)*|δ|) := by
  subst δ
  exact (expected inv p pos f s a).trans
    (TiltedDensity.estimate temp p hq periodic cost (by positivity) small law inv)

end Thermal.LocalSignal
