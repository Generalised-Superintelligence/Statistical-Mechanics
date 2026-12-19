module

public import Lattice.ActiveTube
public import Lattice.ShiftTraceBounds

/-!
# A common surface bound for every displaced lattice mask
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal Lattice.ConvexSample Lattice.Atoms Lattice.Rescale
open Lattice.ActiveTube
namespace Lattice.ColdCover

variable {d : Type*} [Fintype d]

def step (h : d → ℤ) (j : ℕ) : d → ℤ :=
  fun i => max (-(j:ℤ)) (min (j:ℤ) (h i))

def hops (h : d → ℤ) := ⌈‖latticeCast h‖⌉₊

omit [Fintype d] in
theorem start (h : d → ℤ) : step h 0 = 0 := by
  funext i
  simp only [step,Nat.cast_zero,neg_zero,Pi.zero_apply]
  omega

theorem finish (h : d → ℤ) : step h (hops h) = h := by
  funext i
  have b := (norm_le_pi_norm (latticeCast h) i).trans (Nat.le_ceil ‖latticeCast h‖)
  change ‖(h i:ℝ)‖ ≤ (hops h:ℝ) at b
  rw [Real.norm_eq_abs,abs_le] at b
  have a : -(hops h:ℤ) ≤ h i := by exact_mod_cast b.1
  have c : h i ≤ (hops h:ℤ) := by exact_mod_cast b.2
  simp only [step,min_eq_right c,max_eq_right a]

theorem distance (h : d → ℤ) (j : ℕ) :
    ‖latticeCast (step h (j+1) - step h j)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [Real.norm_eq_abs,abs_le]
  change (-1:ℝ) ≤ ((step h (j+1) i - step h j i : ℤ) : ℝ) ∧
    ((step h (j+1) i - step h j i : ℤ) : ℝ) ≤ 1
  norm_cast
  unfold step
  omega

def cover (V : Finset (d → ℤ)) (h : d → ℤ) :=
  (range (hops h + 1)).biUnion fun j => V.image (fun y => y - step h j)

theorem outside {V : Finset (d → ℤ)} {x h : d → ℤ} (u : x ∉ cover V h) :
    ∀ j ≤ hops h, x + step h j ∉ V := by
  intro j b t
  apply u
  exact mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le b),
    mem_image.mpr ⟨x+step h j,t,add_sub_cancel_right x _⟩⟩

theorem card_cover (V : Finset (d → ℤ)) (h : d → ℤ) :
    ((cover V h).card:ℝ) ≤ (2+‖latticeCast h‖) * V.card := by
  have c : (cover V h).card ≤ (hops h+1)*V.card := by
    unfold cover
    refine (card_biUnion_le ..).trans ?_
    simpa only [sum_const,card_range,smul_eq_mul] using
      sum_le_sum (s:=range (hops h + 1))
        (fun j _ => (card_image_le (s:=V) (f:=fun y => y-step h j)))
  have b : (hops h : ℝ)+1 ≤ 2+‖latticeCast h‖ := by
    unfold hops
    linarith [(Nat.ceil_lt_add_one (norm_nonneg (latticeCast h))).le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _))
  exact_mod_cast c

theorem constant {S : Set (d → ℝ)} {V : Finset (d → ℤ)}
    (v : ∀ m, unstable S m → m ∈ V)
    {x h : d → ℤ} (a : x ∉ cover V h)
    {θ φ : d → ℝ} (t : ‖θ‖ ≤ 3) (p : ‖φ‖ ≤ 3) :
    latticeCast x + θ ∈ S ↔ latticeCast (x+h) + φ ∈ S := by
  have g (j : ℕ) (w : j ≤ hops h) : ¬unstable S (x+step h j) :=
    fun u => outside a j w (v _ u)
  have l (j : ℕ) (w : j ≤ hops h) : latticeCast x + θ ∈ S ↔
      latticeCast (x+step h j) ∈ S := by
    induction j with
    | zero =>
      have e := stable_membership (g 0 w) θ 0 t (by simp)
      simpa only [start,add_zero] using e
    | succ j ih =>
      have b := Nat.le_of_succ_le w
      have e := stable_membership (g j b) 0 (latticeCast (step h (j+1)-step h j))
        (by simp) ((distance h j).trans (by norm_num))
      rw [add_zero,← map_add,add_assoc,add_sub_cancel] at e
      exact (ih b).trans e
  have e := stable_membership (g _ le_rfl) 0 φ (by simp) p
  rw [add_zero] at e
  simpa only [finish] using (l _ le_rfl).trans e

/-- The exceptional sites can be chosen simultaneously for all shifts.
The linear growth in the translation is paid only once. -/
theorem uniform {D : Set (d → ℝ)} (bnd : Bornology.IsBounded D)
    (sm : Continuum.GraphWindow.Smooth (region D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ V : (d → ℤ) → Finset (d → ℤ), ∀ h,
        areaInv d L * ((V h).card:ℝ) ≤ C * (2+‖latticeCast h‖) ∧
        ∀ θ ∈ unitCell, ∀ φ ∈ unitCell, ∀ x ∉ V h,
          (x ∈ sites bnd L θ ↔ x+h ∈ sites bnd L φ) := by
  obtain ⟨C,c,g⟩ := common_exact D bnd sm
  refine ⟨C,c,?_⟩
  intro L p
  obtain ⟨W,_,a,_,_,_,w⟩ := g L p
  refine ⟨cover W,?_⟩
  intro h
  constructor
  · have s := mul_le_mul_of_nonneg_left (card_cover W h) (ShiftTrace.area_nonnegative (d:=d) p)
    exact s.trans ((show areaInv d L * ((2+‖latticeCast h‖)*W.card) =
        areaInv d L * W.card * (2+‖latticeCast h‖) by ring).le.trans
      (mul_le_mul_of_nonneg_right a (by positivity)))
  intro θ t φ k x z
  rw [sampled bnd L θ t, sampled bnd L φ k]
  exact constant (fun m => (w m).mpr) z
    ((unit_bound _ t).trans (by norm_num)) ((unit_bound _ k).trans (by norm_num))

#print axioms uniform

end Lattice.ColdCover
