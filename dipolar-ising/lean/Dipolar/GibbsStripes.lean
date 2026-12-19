module

public import Dipolar.GibbsEnergy
public import Dipolar.PatternTable
public import Thermal.Patterns

/-!
# Identifying the two families of periodic patterns

Integer division of the long coordinate records the sign of the block,
including on the negative part of the axis. We also transport the exact
set of failed window tests, with no loss in the Peierls constant.
-/

@[expose] public section
noncomputable section
open Finset Thermal.Patterns Thermal.SquareSignal Thermal.StripeSignal
open Dipolar.PlaneKernel Dipolar.Stationary Dipolar.GibbsEnergy Dipolar.PatternTable
open Dipolar.AxialSum (along)

namespace Dipolar.GibbsStripes

variable {h : ℕ} {q : State} {t : Bool}

theorem remainder (p : 0 < h) (i : ℤ) :
    i % (↑(2*h:ℕ):ℤ) < h ↔ (i/(h:ℤ)) % 2 = 0 := by
  let d := (h:ℤ)
  have hp : 0 < d := by unfold d; omega
  have a := Int.emod_nonneg i hp.ne'
  have b := Int.emod_lt_of_pos i hp
  have r : (i/d)%2 = 0 ∨ (i/d)%2 = 1 := by omega
  have eq : i % (2*d) = i % d + d * ((i/d)%2) := by
    apply ((Int.ediv_emod_unique (q := i/d/2) (by positivity : 0 < 2*d)).mpr _).2
    refine ⟨?_,?_,?_⟩
    · calc
        _ = i%d + d * ((i/d)%2 + 2*(i/d/2)) := by ring
        _ = _ := by rw [Int.emod_add_mul_ediv,Int.emod_add_mul_ediv]
    · exact add_nonneg a (mul_nonneg hp.le (by omega))
    · rcases r with e|e <;> rw [e] <;> linarith
  rw [Nat.cast_mul,Nat.cast_ofNat]
  change i % (2*d) < d ↔ (i/d) % 2 = 0
  rw [eq]
  rcases r with e|e <;> rw [e] <;> omega

theorem axial (p : 0 < h) (t v : Bool) (i j : ℤ) :
    spin (along v i + along (!v) j) (config (oriented h t v)) =
    (if t then SpectralGap.sign j else 1) * run h i := by
  let a := point.symm (along v i + along (!v) j)
  have coord : point a = along v i + along (!v) j := point.apply_symm_apply _
  have l : turn v a 0 = i := by
    cases v
    · change (point a).1 = _
      simp [coord,along]
    · change (point a).2 = _
      simp [coord,along]
  have r : turn v a 1 = j := by
    cases v
    · change (point a).2 = _
      simp [coord,along]
    · change (point a).1 = _
      simp [coord,along]
  have s := GibbsEnergy.sign a (oriented h t v)
  rw [coord] at s
  rw [s]
  simp only [Thermal.Cuts.sign,oriented,stripe,phase,l,r,decide_eq_true_eq,
    run,remainder p,SpectralGap.sign,Periodization.mode,neg_one_zpow_eq_ite,Int.even_iff]
  cases t <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals split_ifs <;> norm_num <;> omega

theorem canonical (p : 0 < h) (t v : Bool) :
    config (oriented h t v) = seed t p v := by
  funext a
  obtain ⟨i,j,rfl⟩ : ∃ i j, a = along v i + along (!v) j := by
    cases v
    · exact ⟨a.1,a.2,by simp [along]⟩
    · exact ⟨a.2,a.1,by simp [along]⟩
  have e := (axial p t v i j).trans (explicit t p v i j).symm
  generalize along v i + along (!v) j = a at *
  unfold spin at e
  cases u : config (oriented h t v) a <;> cases w : seed t p v a <;> first | rfl | norm_num [u,w] at e

theorem unique : Function.Injective config := by
  intro x y e
  funext i
  simpa [config] using congrFun e (point i)

theorem translate (q : State) (a : Plane) :
    config (move q a) = shift (point a) (config q) := by
  funext b
  simp [config,move,shift_apply]

theorem shape (p : 0 < h) (t : Bool) (q : State) :
    shapes t h (config q) ↔ orbit h t q := by
  rw [PatternTable.translates]
  constructor
  · rintro ⟨_,v,a,e⟩
    exact ⟨v,point.symm a,unique (by rw [translate,canonical p,point.apply_symm_apply,e])⟩
  · rintro ⟨v,a,rfl⟩
    exact ⟨p,v,point a,by rw [translate,canonical p]⟩

end Dipolar.GibbsStripes
