module

public import Dipolar.PeriodicEnergy

/-!
# Periodic images of an inverse-cube pair

The displacement parametrization is a bijection, including the
base cell. Absolute summability justifies splitting the infinite
sum into one series for each ordered pair in the cell.
-/

@[expose] public section
noncomputable section
open Dipolar.PlaneKernel Dipolar.SpectralLaw Dipolar.Stationary
open Dipolar.TiledSquare Dipolar.PeriodicEnergy

namespace Dipolar.ImageSum

def period (n : ℕ) (a : Site) : Site := (((n:ℤ)+1)*a.1,((n:ℤ)+1)*a.2)
def cell (n : ℕ) (a : Site) : Site := (a.1 / ((n:ℤ)+1),a.2 / ((n:ℤ)+1))
def offset (n : ℕ) (i j m : Site) := j + period n m - i

theorem congruent (n : ℕ) (j m : Site) : wrap n (j+period n m) = wrap n j := by
  simp only [period,wrap,Prod.fst_add,Prod.snd_add,Int.add_mul_emod_self_left]

theorem recover {n : ℕ} {j : Site} (e : j ∈ box n) (m : Site) :
    cell n (j+period n m) = m := by
  have p : (n:ℤ)+1 ≠ 0 := by omega
  simp only [box,interval,Finset.mem_product,Finset.mem_Icc] at e
  have a := Int.ediv_eq_zero_of_lt e.1.1 (show j.1 < (n:ℤ)+1 by omega)
  have b := Int.ediv_eq_zero_of_lt e.2.1 (show j.2 < (n:ℤ)+1 by omega)
  simp only [cell,period,Prod.fst_add,Prod.snd_add,Int.add_mul_ediv_left _ _ p,
    a,b,zero_add,Prod.mk.eta]

theorem reconstruct (n : ℕ) (j : Site) : wrap n j + period n (cell n j) = j := by
  ext <;> simp only [wrap,period,cell,Prod.fst_add,Prod.snd_add,Int.emod_add_mul_ediv]

def bijection (n : ℕ) (i : Site) : ↥(box n) × Site ≃ Site where
  toFun p := offset n i p.1 p.2
  invFun a := (⟨wrap n (a+i),mem n _⟩,cell n (a+i))
  left_inv := by
    rintro ⟨⟨j,e⟩,m⟩
    simp only [offset,sub_add_cancel,congruent,fixed e,recover e]
  right_inv := by
    intro a
    simp only [offset,reconstruct,add_sub_cancel_right]

theorem split {w : Site → ℝ} (s : Summable w) (n : ℕ) (i : Site) :
    (∑' a, w a) = ∑ j ∈ box n, ∑' m, w (offset n i j m) := by
  have t : Summable (fun p => w (bijection n i p)) := (bijection n i).summable_iff.mpr s
  rw [← (bijection n i).tsum_eq w,t.tsum_prod,tsum_fintype]
  exact (Finset.sum_attach (box n) (fun j => ∑' m, w (offset n i j m)))

theorem series (n : ℕ) (x : Config) (i : Site) :
    (∑' a, interaction a * relative n x i a) =
      ∑ j ∈ box n, ∑' m, interaction (offset n i j m) * (spin i x * spin j x - 1) := by
  rw [split (summable_cost PlaneKernel.summable n x i) n i]
  apply Finset.sum_congr rfl
  intro j e
  apply tsum_congr
  intro m
  rw [relative,offset,sub_add_cancel]
  simp only [spin,tile,Function.comp_apply,congruent,fixed e]

end Dipolar.ImageSum
