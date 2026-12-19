module

public import Dipolar.StripePeierls

/-!
# Width-one stripes, including the whole interval from 4/5 to 1

At the accumulation point we use only the plaquette estimate. It is
weaker than full rigidity there, but at the other endpoint it rules
out width two. Interpolating the stationary inequalities before taking
the limit gives a single Peierls constant throughout a closed interval.
-/

@[expose] public section
noncomputable section
open MeasureTheory Dipolar.Stationary Dipolar.FirstBand Dipolar.BlockTest
open Dipolar.PeriodizeChange Dipolar.StripePeierls Dipolar.StripeGeometry
open Dipolar.AxialSum Dipolar.AdjacentPeriod
open Dipolar.StripeLaw (optimal)
open Dipolar.StripeEnergy (reference)
open Dipolar.PlaneEnergy (energy)
open Dipolar.Moments (threshold)
open Dipolar.Corners (total east north)

namespace Dipolar.FirstPeierls

variable {J : ℝ} {x : Config} {v : Bool}

theorem plaquette : Witness CheckerGeometry.flat (excess threshold 1) := by
  refine rescale (C:=3000) (by norm_num) Corners.continuous_penalty
    (fun _ => div_nonneg (sq_nonneg _) (by norm_num)) ?_ ?_
  · intro x f i
    have e := f i
    simp [Corners.penalty] at e
    exact e
  intro μ pr inv
  have b : LineGain.choice threshold 0 := Or.inl ⟨rfl,le_rfl⟩
  have a := StrongField.lower inv b 0
  have c := StrongField.uniform (le_refl threshold) (by norm_num : |(0:ℝ)| ≤ 3/5) 0
  have p := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (abs_nonneg _)).trans (Corners.field inv)
  rw [Plateau.matching] at a
  rw [Corners.mean inv,excess,FirstBand.one]
  linarith only [a,mul_le_mul_of_nonneg_right c.le p]

theorem alternating (p : profile v x) (e : CheckerGeometry.flat x) (i : ℤ) :
    word v x (i+1) = -word v x i := by
  have z := e (along v i)
  simp only [total,spin_shift,zero_add,read p,coord_add,coord_along] at z
  cases v <;> norm_num [east,north,Board.coord,add_comm] at z ⊢ <;> linarith only [z]

theorem exclude (q : 0 < (2:ℕ)) (v : Bool) (y : Board.Phase 2)
    (e : CheckerGeometry.flat (sample q v y)) : False := by
  have p := patterned q v y
  have a := alternating p e 0
  have b := alternating p e 1
  have c := anti q v y 0
  rw [zero_add] at c
  have d : word v (sample q v y) 2 = -word v (sample q v y) 0 := by
    simpa [word,along,show ((0,0):PlaneKernel.Site) = 0 by rfl] using c
  norm_num at a b
  have r : word v (sample q v y) 0 = 0 := by linarith only [a,b,d]
  have u := spin_norm (along v 0) (sample q v y)
  rw [word] at r
  simp [r] at u

theorem width_one (J : ℝ) (a : CheckerGeometry.flat x) (b : optimal (s 1) 1 x) :
    optimal J 1 x := by
  obtain ⟨k,p,t,v,y,rfl⟩ := b
  rcases widths t with h|h
  · exact ⟨k,p,Or.inl h,v,y,rfl⟩
  · subst k
    exact (exclude p v y a).elim

theorem interior (l : threshold < J) (r : J < s 1) :
    Witness (optimal J 1) (excess J 1) :=
  interpolate l r plaquette (StripeDefects.witness (by decide : 1 ≤ 1)) (fun _ => width_one J)

theorem first_band (l : threshold < J) (r : J < s 1) : Peierls J (optimal J 1) :=
  apply_test (lower_band r.le) (interior l r)

theorem endpoint_bounds : threshold < 4/5 ∧ 1 < s 1 := by
  rw [FirstBand.first]
  constructor
  · linarith only [StaggerBound.sharp_excess,FirstKernel.first]
  · linarith only [FirstSquare.curvature,FirstSquare.combination]

def stripes (x : Config) := x ∈ StripeCounting.patterns (by decide : 0 < 1)

theorem patterns (r : J < s 1) : optimal J 1 = stripes := by
  funext x
  apply propext
  rw [stripes,StripeCounting.mem]
  constructor
  · rintro ⟨k,p,t,v,y,e⟩
    have f : k = 1 := by
      rcases t with h|⟨h,_⟩|⟨_,h⟩
      · exact h
      · omega
      · exact (r.ne h).elim
    subst k
    exact ⟨v,y,e⟩
  · rintro ⟨v,y,e⟩
    exact ⟨1,by decide,Or.inl rfl,v,y,e⟩

theorem uniform (S : Finset PlaneKernel.Site) :
    ∃ c : ℝ, 0 < c ∧ ∀ J : ℝ, 4/5 ≤ J → J ≤ 1 →
      ∀ x, stripes x → ∀ F : Finset PlaneKernel.Site, ∀ y, FiniteChange.Agrees F x y →
        (sites stripes S y).Finite ∧ c * ((sites stripes S y).ncard:ℝ) ≤
          FiniteChange.difference J F x y := by
  obtain ⟨l,r⟩ := endpoint_bounds
  have p (a : ℝ) (i : threshold < a) (j : a < s 1) : Penalty stripes (excess a 1) := by
    rw [← patterns j]
    exact penalty (interior i j)
  have u : (4:ℝ)/5 < 1 := by norm_num
  obtain ⟨c,h,m⟩ := p _ l (u.trans r) S
  obtain ⟨d,k,n⟩ := p _ (l.trans u) r S
  refine ⟨min c d,lt_min h k,?_⟩
  intro J i j x a F y t
  have e := patterns (j.trans_lt r)
  have s : ClosedUnderShifts stripes := by rw [← e]; exact StripeCell.preserved
  have q : Exact J (reference J 1) stripes := by
    rw [← e]
    exact fun _ _ inv g => StripeMinimum.sufficient inv (lower_band (j.trans r.le)) g 0
  have z : Repeats x := periodic (J:=J) (h:=1) (e.symm ▸ a)
  have b (μ : Measure Config) (pr : IsProbabilityMeasure μ) (inv : Invariant μ) :
      min c d * μ.real (bad stripes S) ≤ energy μ J 0 - reference J 1 := by
    have v : 0 ≤ μ.real (bad stripes S) := ENNReal.toReal_nonneg
    have m₁ := (mul_le_mul_of_nonneg_right (min_le_left c d) v).trans (m μ pr inv)
    have m₂ := (mul_le_mul_of_nonneg_right (min_le_right c d) v).trans (n μ pr inv)
    exact le_sub_iff_add_le'.mpr (BandCost.interpolate μ _ _ _ _ u i j
      (le_sub_iff_add_le'.mp m₁) (le_sub_iff_add_le'.mp m₂))
  have f := PeriodizeChange.finite s a t S
  refine ⟨f,?_⟩
  have w := lower s q a z t (lt_min h k) b (A:=f.toFinset) fun _ v => f.mem_toFinset.mp v
  rw [← Set.ncard_coe_finset,Set.Finite.coe_toFinset] at w
  exact w

end Dipolar.FirstPeierls
