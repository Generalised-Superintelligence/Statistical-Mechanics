module

public import Dipolar.NeelDiagram

/-!
# The limiting stripe at the accumulation exchange

The periodization estimate extends directly to the constant
longitudinal phase. On its first changed row, the alternating
sign forces a jump of at least two in the mixed difference.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.Corners Dipolar.Moments
open Dipolar.SparseCorners Dipolar.CornerArray Dipolar.MarkedLines
open Dipolar.SpectralGap (sign)
open Dipolar.PlaneEnergy (neel sign_add sign_square)
open scoped Classical
open Dipolar.PeriodizeChange
namespace Dipolar.LimitStripe

abbrev unit : 0 < (1:ℕ) := by decide
def base := Board.sample unit false 0 (UniformRun.first unit,true)
def backgrounds (x : Config) := ∃ y, x = Board.sample unit false 0 y

variable {D R : Finset Site} {y : Config}

theorem read (i j : ℤ) : spin (i,j) base = sign j := by
  have h := (CheckerGeometry.horizontal base).mp (Board.patterned unit false 0 _) i j
  have k : spin (i,0) base = 1 := by
    simp [base,Board.sample,Board.offset,Board.coord,spin]
  rw [h,k,mul_one]

theorem flat : CheckerGeometry.flat base := CheckerGeometry.flat_of_profile (Board.patterned unit false 0 _)

theorem periodic : Repeats base := by
  have e : base = StripeGeometry.sample unit true (UniformRun.first unit,true) := by
    funext i
    simp [base,Board.sample,Board.offset,Board.coord,StripeGeometry.sample]
  rw [e]
  exact ⟨2*1,by decide,fun _ d => StripePeriod.valid unit d _ _⟩

theorem shifts : ClosedUnderShifts backgrounds := by
  rintro _ ⟨z,rfl⟩ a
  exact ⟨_,Board.translate unit false 0 a z⟩

theorem optimal (x : Config) (a : backgrounds x) : CheckerLaw.optimal threshold 0 x :=
  ⟨false,(BoardOrbit.explicit _ _ _ _).mpr (Or.inl ⟨rfl,a⟩)⟩

theorem price (t : Agrees D base y) (A : Finset Site) :
    (∑ i ∈ A, charge (delta base y) i.1 i.2) ≤ difference threshold D base y := by
  have a : LineGain.choice threshold 0 := Or.inl ⟨rfl,le_rfl⟩
  have e : Exact threshold (CheckerBound.reference threshold 0) backgrounds :=
    fun _ _ inv q => CheckerLaw.sufficient inv a (q.mono optimal) 0
  have p := LocalPenalty.transfer shifts e (show backgrounds base from ⟨_,rfl⟩) periodic t
    GradientPrice.continuous_price GradientPrice.nonnegative
    (fun _ _ inv => GradientPrice.stationary inv a le_rfl) A
  have h (i : Site) : GradientPrice.price (shift i y) = charge (delta base y) i.1 i.2 :=
    price_eq flat y i.1 i.2
  simpa only [h] using p

theorem changes (f : reversal base y R) (i j : ℤ) :
    delta base y i j = if (i,j) ∈ R then 2 * sign i else 0 := by
  by_cases t : (i,j) ∈ R
  · have e := RectangleFlip.value (i,j) ((f _).mpr t)
    rw [ite_eq_left t]
    simp only [neel,read,mul_assoc,sign_square,mul_one] at e
    exact e
  rw [ite_eq_right t]
  exact not_ne_iff.mp (mt (changed base y i j).mp (mt (f _).mp t))

theorem extreme (p : R.Nonempty) :
    ∃ i j : ℤ, (i,j+1) ∈ R ∧ (i-1,j+1) ∉ R ∧ ∀ k, (k,j) ∉ R := by
  obtain ⟨a,v,b⟩ := exists_min_image R Prod.snd p
  obtain ⟨m,z,q⟩ := exists_min_image (R.filter fun u => u.2 = a.2) Prod.fst
    (show (R.filter fun u => u.2 = a.2).Nonempty from ⟨a,mem_filter.mpr ⟨v,rfl⟩⟩)
  obtain ⟨u,r⟩ := mem_filter.mp z
  refine ⟨m.1,m.2-1,by simpa using u,?_,?_⟩
  · rw [sub_add_cancel]
    intro s
    have := q (m.1-1,m.2) (mem_filter.mpr ⟨s,r⟩)
    simp only at this
    omega
  intro k s
  have := b _ s
  simp only at this
  omega

theorem jump (f : reversal base y R) (p : R.Nonempty) {l r : ℤ} (v : padded (delta base y) l r) :
    ∃ i ∈ Ico l r, ∃ j ∈ Ico l r, entry (delta base y) i j ≠ 0 ∧
      2 ≤ |RowVariation.slope (fun k => entry (delta base y) k j) i| := by
  obtain ⟨i,j,t,u,z⟩ := extreme p
  obtain ⟨a,b,c,d⟩ := v i (j+1) ((changed base y _ _).mpr ((f _).mpr t))
  have e : |sign i| = 1 := by rw [← Real.norm_eq_abs,SpectralGap.sign_norm]
  refine ⟨i-1,mem_Ico.mpr (by omega),j,mem_Ico.mpr (by omega),?_,?_⟩
  · simp only [entry,SparseCorners.mixed,sub_add_cancel,changes f,ite_eq_left t,ite_eq_right u,ite_eq_right (z _)]
    intro g
    have r : sign i = 0 := by linarith only [g]
    norm_num [r] at e
  simp only [RowVariation.slope,entry,SparseCorners.mixed,sub_add_cancel,changes f,ite_eq_left t,ite_eq_right u,
    ite_eq_right (z _),sign_add,SpectralGap.sign_one]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp e with h|h <;> rw [h] <;> split <;> norm_num

end Dipolar.LimitStripe
