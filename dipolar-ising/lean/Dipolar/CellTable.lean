module

public import Dipolar.CellGas
public import Dipolar.HoleSwap

/-!
# The finite spin table associated with a cell model

Only legal cell arrays have to be recoverable from their encoding.
The table on D is independent of the comparison catalogue chosen
to enumerate it.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.CellLabels Dipolar.SingleBody
open Dipolar.Enclosed Dipolar.OuterTile Dipolar.CellScore Dipolar.CellGas
open Thermal Thermal.Cavity
open scoped Classical
namespace Dipolar.CellTable

variable {A Λ W Ω : Type} [Zero W] {M : CellLabels.System A Λ}
variable {q : Λ} {Q U : Finset Site} {n : ℕ}

structure Code (M : CellLabels.System A Λ) (Ω : Type) where
  read : (Site → A) → Ω
  write : Ω → Site → A
  recover : ∀ x, CellLabels.legal M x → write (read x) = x

variable (d : Code M Ω) (P : Weights M W)

theorem inject : PeelRecord.inject M d.read := by
  intro x y h t k
  exact (d.recover _ h).symm.trans ((congrArg d.write k).trans (d.recover _ t))

def state (L : Finset (Tile M q Q n)) := d.read (TileMap.join L)

variable [Fintype A]

def family (n : ℕ) : HoleSwap.Family W Λ Ω :=
  fun q D f => ⟨(HullGas.plans (model P q D n) D).image (state d),
    fun x => score P q (d.write x) D f⟩

theorem entry (x : Ω) (f : CellScore.Field W) :
    x ∈ (family d P n q U f).states ↔ ∃ y, allowed M q U n y ∧ d.read y = x := by
  rw [family,mem_image]
  constructor
  · rintro ⟨L,t,rfl⟩
    exact ⟨_,TileMap.output ((CellGas.legal P _).mp ((HullGas.mem _).mp t)),rfl⟩
  · rintro ⟨y,t,rfl⟩
    obtain ⟨L,h,e⟩ := TileMap.onto (Subset.refl U) t
    exact ⟨L,(HullGas.mem _).mpr ((CellGas.legal P _).mpr h),congrArg d.read e⟩

omit [Fintype A] in
theorem empty (M : CellLabels.System A Λ) (q : Λ) (U : Finset Site) (n : ℕ) :
    allowed M q U n (M.pure q) := by
  refine ⟨M.legal q,fun _ _ => rfl,∅,fun i => ?_,?_⟩
  · have h : regular M (M.pure q) i := ⟨q,rfl⟩
    simp [h]
  · simp [fits,GridParts.parts]

theorem live (n : ℕ) (q : Λ) (U : Finset Site) (f : CellScore.Field W) :
    (family d P n q U f).states.Nonempty :=
  ⟨d.read (M.pure q),(entry d P _ _).mpr ⟨_,empty ..,rfl⟩⟩

theorem zero {f : CellScore.Field W} (p : ∀ i ∈ U, f i 0 = 0) (q : Λ) :
    logSum (family d P 0 q U f) = 0 := by
  have y : (family d P 0 q U f).states = {d.read (M.pure q)} := by
    ext x
    rw [entry,mem_singleton]
    refine ⟨?_,by rintro rfl; exact ⟨_,empty ..,rfl⟩⟩
    rintro ⟨z,⟨h,e,D,a,k⟩,rfl⟩
    have g : GridParts.tops D = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S b
      have r := (GridParts.top.mp b).1
      have s := (GridParts.component.mp r).1.mono (GridOutside.contains S)
      exact (card_pos.mpr s).not_ge (k S r).2
    have c : z = M.pure q := funext fun i => exterior h a e (by simp [g,GridExterior.clearOf])
    rw [c]
  rw [logSum,y,mass,sum_singleton,Real.log_exp]
  change score P q (d.write (d.read (M.pure q))) U f = 0
  rw [d.recover _ (M.legal q),pure_zero P q U f p]

theorem onto (p : U ⊆ Q) (f : CellScore.Field W) :
    (HullGas.plans (model P q Q n) U).image (state d) = (family d P n q U f).states := by
  ext x
  rw [mem_image,entry]
  constructor
  · rintro ⟨L,t,rfl⟩
    exact ⟨_,TileMap.output ((CellGas.legal P _).mp ((HullGas.mem _).mp t)),rfl⟩
  · rintro ⟨y,t,rfl⟩
    obtain ⟨L,h,e⟩ := TileMap.onto p t
    exact ⟨L,(HullGas.mem _).mpr ((CellGas.legal P _).mpr h),congrArg d.read e⟩

theorem one :
    Set.InjOn (state (q := q) (Q := Q) (n := n) d) ↑(HullGas.plans (model P q Q n) U) := by
  intro L t V v e
  have a := ((CellGas.legal P _).mp ((HullGas.mem _).mp t)).2
  have b := ((CellGas.legal P _).mp ((HullGas.mem _).mp v)).2
  exact TileMap.injection a b (inject d _ _ (TileMap.law a) (TileMap.law b) e)

end Dipolar.CellTable
