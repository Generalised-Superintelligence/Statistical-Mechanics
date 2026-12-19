module

public import Lattice.BadDiskSecond
public import Lattice.BadBumps
public import Lattice.BadGood
public import Lattice.BadWindow
public import Lattice.BadTranslateSample
public import Lattice.BadResidual
public import Lattice.ColdCriterion

/-!
# Alternating triples force a deficit of two-step exits
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical Pointwise
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.Directions (width)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.Atoms (region vec)
open Lattice.ConvexSample (sites)
open Lattice.Rescale (areaInv)
open Lattice.Crystal Lattice.Symbol
open Lattice.ShiftTrace (mean)
open Lattice.ColdComparison (model)
open Lattice.Sampling (volumeLoss)
open Lattice.BadDisk (horizontal horizontalSecond)
open Lattice.BadResidual (Available Periodic)
open Lattice.BadTranslate
open Lattice.ColdVariance (halfArea)
namespace Lattice.BadAlternation

/-- An exit over two steps either occurs at the second step, or at the
first step without a return at the second. Count the forced returns. -/
theorem two_step {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A S : Finset G) (h : G)
    (hs : ∀ x ∈ S, x ∈ A ∧ x + h ∉ A ∧ x + (h + h) ∈ A) :
    crossings A (h+h) + S.card ≤ 2 * crossings A h := by
  let C := A.filter (fun x => x + h ∉ A)
  have sc : S ⊆ C := fun x hx => Finset.mem_filter.mpr ⟨(hs x hx).1,(hs x hx).2.1⟩
  have sub : A.filter (fun x => x + (h+h) ∉ A) ⊆
      (C \ S) ∪ (C.image (fun x => x - h)) := by
    intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_union.mpr
    by_cases v : x + h ∈ A
    · right
      exact Finset.mem_image.mpr ⟨x+h, Finset.mem_filter.mpr
        ⟨v,by rwa [add_assoc]⟩, add_sub_cancel_right x h⟩
    left
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ha,v⟩,
      fun w => hb (hs x w).2.2⟩
  have a := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have b : (C.image (fun x => x - h)).card ≤ C.card := Finset.card_image_le
  rw [Finset.card_sdiff_of_subset sc] at a
  have z := Finset.card_le_card sc
  change (A.filter (fun x => x + (h+h) ∉ A)).card + S.card ≤ 2 * C.card
  omega

abbrev Z := Fin 2 → ℤ
abbrev X := Fin 2 → ℝ
def row (i : ℤ) : Z := ![i,0]

theorem double_step : horizontalSecond = horizontal + horizontal := by
  funext k
  fin_cases k <;> norm_num [horizontalSecond,horizontal]

theorem obstruction (A : Finset Z) (S : Finset ℤ) (n : ℕ) (hn : n ≤ 10*S.card)
    (hs : ∀ i ∈ S, row i ∈ A ∧ row i + horizontal ∉ A ∧
      row i + horizontalSecond ∈ A) :
    n + 10*crossings A horizontalSecond ≤ 20*crossings A horizontal := by
  have hi : Function.Injective row := fun x y h => by simpa [row] using congrFun h 0
  have d := two_step A (S.image row) horizontal (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    rw [← double_step]
    exact hs i hi)
  rw [Finset.card_image_of_injective _ hi,← double_step] at d
  omega

def osc (D : Set X) (n : ℕ) (s : X) : Prop :=
  0 < n ∧ ∃ A : Finset Z, (∀ i, i∈A ↔ latticeCast i+s ∈ (n:ℝ) • D) ∧
    n + 10*crossings A horizontalSecond ≤ 20*crossings A horizontal

theorem periodic_osc (D : Set X) (n : ℕ) : Periodic (osc D n) := by
  rintro s k ⟨hn,A,hA,ha⟩
  obtain ⟨B,hB,hb⟩ := shifted_sample D n s k A hA
  exact ⟨hn,B,hB,by rwa [hb,hb]⟩

def strip (D : Set X) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (-1:ℝ) 1, (![x,y] ∈ D ↔ y < f x)

private theorem sign_near {D : Set X} {f : ℝ → ℝ} (hf : Continuous f) (sd : strip D f)
    {n : ℕ} (hn : 0 < n) (θ : ℝ) (i : ℤ) (j : ℕ)
    (hx : ((i:ℝ)+j+θ)/n ∈ Ioo 0 1)
    (h : if j=1 then f (((i:ℝ)+j+θ)/n) < 0 else 0 < f (((i:ℝ)+j+θ)/n)) :
    ∀ᶠ s in 𝓝 (![θ,0] : X), (latticeCast (row (i+j))+s ∈ (n:ℝ) • D ↔ j ≠ 1) := by
  let t : X := ![θ,0]
  let x : X → ℝ := fun s => ((i:ℝ)+j+s 0)/n
  let y : X → ℝ := fun s => s 1/n
  have xc : Continuous x := by unfold x; fun_prop
  have yc : Continuous y := by unfold y; fun_prop
  have yn : y t = 0 := by simp [y,t]
  have xv := xc.continuousAt.eventually (isOpen_Ioo.eventually_mem (show x t ∈ Ioo 0 1 from hx))
  have yv := yc.continuousAt.eventually (isOpen_Ioo.eventually_mem
    (show y t ∈ Ioo (-1:ℝ) 1 by rw [yn]; exact ⟨by norm_num,by norm_num⟩))
  have ev : ∀ᶠ s in 𝓝 t, y s < f (x s) ↔ j ≠ 1 := by
    by_cases h1 : j = 1
    · rw [ite_eq_left h1] at h
      filter_upwards [(hf.comp xc).continuousAt.eventually_lt yc.continuousAt
        (show f (x t) < y t by rw [yn]; exact h)] with s hs
      exact iff_of_false (not_lt_of_ge hs.le) (not_not.mpr h1)
    rw [ite_eq_right h1] at h
    filter_upwards [yc.continuousAt.eventually_lt (hf.comp xc).continuousAt
      (show y t < f (x t) by rw [yn]; exact h)] with s hs
    exact iff_of_true hs h1
  filter_upwards [xv,yv,ev] with s sx sy se
  have cast : (n:ℝ)⁻¹ • (latticeCast (row (i+j))+s) = ![x s,y s] := by
    funext a
    fin_cases a <;> simp [latticeCast,row,x,y,div_eq_mul_inv,mul_comm]
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by positivity : (n:ℝ) ≠ 0),
    cast,sd _ sx _ sy,se]

theorem available_osc {D : Set X} (bd : Bornology.IsBounded D)
    {f : ℝ → ℝ} (hf : Continuous f) (sd : strip D f)
    (ex : ∀ K : ℕ, ∃ M : ℕ, K < M ∧ ∃ θ : ℝ, ∃ S : Finset ℤ,
        M ≤ 10*S.card ∧ ∀ i ∈ S, ∀ j : ℕ, j ≤ 2 →
          let x := ((i:ℝ)+j+θ)/M
          x ∈ Ioo 0 1 ∧ (if j=1 then f x < 0 else 0 < f x)) :
    Available (osc D) := by
  intro K
  obtain ⟨n,hn,θ,S,hS,hs⟩ := ex K
  have pos : 0 < n := by omega
  refine ⟨n,hn,![θ,0],?_⟩
  have ev (j : ℕ) (hj : j ≤ 2) :
      ∀ᶠ s in 𝓝 (![θ,0] : X), ∀ i ∈ S,
        latticeCast (row (i+j))+s ∈ (n:ℝ) • D ↔ j ≠ 1 := by
    apply (eventually_all_finset _).mpr
    intro i hi
    exact sign_near hf sd pos θ i j (hs i hi j hj).1 (hs i hi j hj).2
  filter_upwards [ev 0 (by decide), ev 1 (by decide), ev 2 (by decide)] with s h0 h1 h2
  obtain ⟨A,hA⟩ := BadCell.exists_sample D bd (by positivity : 0 < (n:ℝ)) s
  refine ⟨pos,A,hA,obstruction A S n hS ?_⟩
  intro i hi
  have r1 : row i + horizontal = row (i+(1:ℕ)) := by
    funext k; fin_cases k <;> simp [row,horizontal]
  have r2 : row i + horizontalSecond = row (i+(2:ℕ)) := by
    funext k; fin_cases k <;> simp [row,horizontalSecond]
  rw [r1,r2,hA,hA,hA,h1 i hi,h2 i hi]
  exact ⟨by simpa using (h0 i hi).mpr (by decide),by decide,by decide⟩

#print axioms two_step
#print axioms available_osc

end Lattice.BadAlternation
