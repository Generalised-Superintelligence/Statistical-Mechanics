module

public import Dipolar.FinitePattern

/-!
# A finite spectrum below twice the minimum change cost
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.Stationary
open Dipolar.GibbsStability Dipolar.LabelSlope Dipolar.SpinWindow
open Dipolar.CellInsertion Dipolar.OuterTile Dipolar.CellLabels Dipolar.ThermalInput
open Dipolar.ThermalDisplacement Dipolar.FiniteChange
open Dipolar.BoundaryBudget (mass)
open Thermal Dipolar.SpinCutoff
open scoped Classical
open Dipolar.CargoRealization
open Dipolar.CargoRadius (radius)
open Dipolar.FinitePattern
open Dipolar.BlockDefect (pad ext_pad)
open Dipolar.TiledSquare (wrap tile)
namespace Dipolar.CompactSpectrum

variable {O : OrbitPair} {c : O.Setup} {q : O.Label} {D Q : Finset Site}
  {A Y θ : ℝ} {x : Config}
variable {a : Site} {F : Finset Site} {m : ℕ}

def cost (q : O.Label) (a : Site) (F : Finset Site) := toll O.R O.J q.val a F

theorem location (c : O.Setup) (q : O.Label) (a : Site) (v : F ⊆ square m) :
    CellLabels.base (cells c) (lift c.d (FinitePattern.modify q.val a F)) q (pad (c.d+m) a) := by
  intro i e
  funext j
  change FinitePattern.modify q.val a F (j.val+i) = q.val (j.val+i)
  apply not_ne_iff.mp
  intro h
  have z := (SpinWindow.inside _).mp (v (changed.mp h))
  have l := (SpinWindow.inside _).mp j.2
  apply e
  simp only [ext_pad,SpinWindow.inside,Prod.fst_sub,Prod.snd_sub]
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at z
  omega

theorem exists_tile (r : Tight c A Y) (u : CostFloor q A)
    (n : normalized F) (v : F ⊆ square m) (i : cost q a F ≤ Y) (w : pad (c.d+m) a ⊆ D) :
    ∃ g : Cargo (cells c) q D, view g.x = FinitePattern.modify q.val a F := by
  have k := location c q a v
  apply CargoRealization.realize r u (BlockDefect.closed _ _) w k _ (FinitePattern.live n _ _)
  rw [balance _ _ (SpinTable.exterior k) rfl]
  exact i

theorem bounded (r : Tight c A Y) (u : CostFloor q A)
    (n : normalized F) (i : cost q a F ≤ Y) : F ⊆ square (radius c Y) := by
  obtain ⟨m,v⟩ := SpinWindow.large F
  obtain ⟨g,l⟩ := exists_tile r u n v i (Subset.refl _)
  have w : energy c g ≤ Y := (balance _ _ (ground g) l).le.trans i
  intro j b
  have p : view g.x a ≠ q.val a := by rw [l]; exact FinitePattern.first n _ _
  have t : view g.x (j+a) ≠ q.val (j+a) := by
    rw [l,changed,add_sub_cancel_right]
    exact b
  simpa only [add_sub_cancel_right] using CargoRadius.localized g w p t

def patterns (m : ℕ) := (square m).powerset.filter normalized

theorem mem_patterns : F ∈ patterns m ↔ F ⊆ square m ∧ normalized F := by
  simp only [patterns,mem_filter,mem_powerset]

def spectrum (q : O.Label) (m n : ℕ) (B : ℝ) :=
  (((SpectralLaw.box n) ×ˢ patterns m).image (fun p => cost q p.1 p.2)).filter (· ≤ B)

/-- Every finite-change energy up to the cutoff occurs in a finite catalogue
of anchored shapes and translations within one period cell. -/
theorem catalogue (r : Tight c A Y) (u : CostFloor q A) {B : ℝ} (b : B ≤ Y)
    (E : ℝ) : E ∈ spectrum q (radius c Y) c.n B ↔
      E ≤ B ∧ ∃ D x, Agrees D q.val x ∧ x ≠ q.val ∧ O.R.difference O.J D q.val x = E := by
  constructor
  · intro e
    obtain ⟨l,t⟩ := mem_filter.mp e
    obtain ⟨⟨a,F⟩,k,rfl⟩ := mem_image.mp l
    have n := (mem_patterns.mp (mem_product.mp k).2).2
    exact ⟨t,_,_,exterior q.val a F,FinitePattern.live n _ _,rfl⟩
  rintro ⟨e,D,x,k,h,rfl⟩
  obtain ⟨a,F,n,y⟩ := represent k h
  have l := balance O.R O.J k y
  have z := bounded r u n (a := a) (l.ge.trans (e.trans b))
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(wrap c.n a,F),mem_product.mpr
    ⟨TiledSquare.mem ..,mem_patterns.mpr ⟨z,n⟩⟩,
      (FinitePattern.periodic O.R O.J (c.period _ q.property) a F).trans l.symm⟩,e⟩

def Gap (q : O.Label) (B Z : ℝ) := ∀ D x, Agrees D q.val x → x ≠ q.val →
    B < O.R.difference O.J D q.val x → Z ≤ O.R.difference O.J D q.val x

theorem next_cost {B : ℝ} (b : B < Y) (S : Finset ℝ) :
    ∃ Z : ℝ, B < Z ∧ Z ≤ Y ∧ ∀ e ∈ S, B < e → Z ≤ e := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Y,b,le_rfl,by simp⟩
  | @insert e S _ ih =>
    obtain ⟨Z,h,l,k⟩ := ih
    by_cases w : B < e
    · refine ⟨min Z e,lt_min h w,(min_le_left ..).trans l,fun f t j => ?_⟩
      rcases mem_insert.mp t with rfl | u
      · exact min_le_right ..
      exact (min_le_left ..).trans (k _ u j)
    refine ⟨Z,h,l,fun f t j => ?_⟩
    rcases mem_insert.mp t with rfl | u
    · exact (w j).elim
    exact k _ u j

theorem gap (r : Tight c A Y) (u : CostFloor q A) {B : ℝ} (b : B < Y) :
    ∃ Z : ℝ, B < Z ∧ Z ≤ Y ∧ Gap q B Z := by
  obtain ⟨Z,h,l,k⟩ := next_cost b (spectrum q (radius c Y) c.n Y)
  refine ⟨Z,h,l,fun D x i j y => ?_⟩
  rcases le_total (O.R.difference O.J D q.val x) Y with v|v
  · exact k _ ((catalogue r u le_rfl _).mpr ⟨v,D,x,i,j,rfl⟩) y
  exact l.trans v

theorem choose (v : Nonempty O.Setup) {B : ℝ} (n : 0 < A) (d : A ≤ B) (z : B < 2*A) :
    ∃ c : O.Setup, ∃ Y : ℝ, B < Y ∧ Tight c A Y := by
  obtain ⟨θ,o,r⟩ := exists_between (div_pos (sub_pos.mpr z) (by positivity : 0 < 2*A))
  have i := (lt_div_iff₀ (by positivity : 0 < 2*A)).mp r
  have t : θ ≤ 1 := (mul_le_mul_iff_left₀ n).mp (by linarith only [i,d,n])
  obtain ⟨c,j⟩ := OrbitExpansion.tighten v o
  obtain ⟨Y,h,k⟩ := exists_between (show B < 2*((1-θ)*A) by linarith only [i])
  exact ⟨c,Y,h,n,θ,o.le,t,j,k⟩

end Dipolar.CompactSpectrum
