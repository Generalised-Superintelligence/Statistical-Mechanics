module

public import Dipolar.CellChange
public import Dipolar.PeriodicEnergy

/-!
# A Peierls estimate from stationary block inequalities

Repeat the perturbation at increasing compatible periods. Every fixed
bond eventually sees precisely the intended change. Absolute summability
gives convergence of the energy per copy. No surface-to-volume estimate
is used: an error of order the boundary could swamp the cost of one
fixed defect.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.SpectralLaw Dipolar.TiledSquare Dipolar.FiniteChange Dipolar.CellChange
open Dipolar.BlockTest
open Dipolar.PlaneEnergy (energy)

namespace Dipolar.PeriodizeChange

def sites (P : Config → Prop) (S : Finset Site) (y : Config) :=
  {i : Site | shift i y ∈ bad P S}

def Repeats (x : Config) :=
  ∃ p : ℕ, 0 < p ∧ ∀ n, p ∣ n+1 → tile n x = x

def ClosedUnderShifts (P : Config → Prop) :=
  ∀ x, P x → ∀ i, P (shift i x)

def Peierls (J : ℝ) (P : Config → Prop) :=
  ∀ S : Finset Site, ∃ c : ℝ, 0 < c ∧ ∀ x, P x → ∀ F : Finset Site, ∀ y,
    Agrees F x y → (sites P S y).Finite ∧
    c * ((sites P S y).ncard:ℝ) ≤ difference J F x y

def size (p m : ℕ) := 2*(m+1)*p-1
def offset (m : ℕ) : Site := (m,m)

variable {P : Config → Prop} {S F A : Finset Site} {x y : Config} {p : ℕ} {J E c : ℝ}

theorem aligned (r : 0 < p) (m : ℕ) : p ∣ size p m + 1 := by
  unfold size
  rw [Nat.sub_add_cancel (show 1 ≤ 2*(m+1)*p from (by positivity : 0 < 2*(m+1)*p))]
  exact dvd_mul_left _ _

theorem contains (r : 0 < p) (i : Site) :
    ∀ᶠ m in atTop, i + offset m ∈ box (size p m) := by
  filter_upwards [eventually_ge_atTop i.1.natAbs,eventually_ge_atTop i.2.natAbs] with m h k
  have d : 2*(m+1) ≤ 2*(m+1)*p := Nat.le_mul_of_pos_right _ r
  simp only [box,interval,mem_product,mem_Icc,offset,Prod.fst_add,Prod.snd_add,size]
  omega

theorem fits (r : 0 < p) (F : Finset Site) :
    ∀ᶠ m in atTop, Fits (size p m) (offset m) F := by
  unfold Fits
  exact F.eventually_all.mpr fun i _ => contains r i

theorem copies (r : 0 < p) (x : Config) (i : Site) :
    ∀ᶠ m in atTop, insertAt (size p m) (offset m) x i = x i :=
  (contains r i).mono fun _ e => same x e

theorem limit (r : 0 < p) (J : ℝ) (F : Finset Site) (x y : Config) :
    Tendsto (fun m => difference J F (insertAt (size p m) (offset m) x)
      (insertAt (size p m) (offset m) y)) atTop (𝓝 (difference J F x y)) :=
  FiniteChange.limit J F (copies r x) (copies r y)

theorem finite (g : ClosedUnderShifts P) (k : P x) (t : Agrees F x y)
    (S : Finset Site) : (sites P S y).Finite := by
  refine ((F ×ˢ S).image (fun z => z.1 - z.2)).finite_toSet.subset ?_
  intro i hi
  obtain ⟨a,v,b⟩ := hi _ (g x k i)
  have e : a+i ∈ F := by
    by_contra h
    exact b (t (a+i) h)
  exact mem_image.mpr ⟨(a+i,a),mem_product.mpr ⟨e,v⟩,add_sub_cancel_left a i⟩

theorem detect (r : 0 < p) (a : ∀ i ∈ A, i ∈ sites P S y) :
    ∀ᶠ m in atTop, ∀ i ∈ A, shift i (insertAt (size p m) (offset m) y) ∈ bad P S := by
  refine A.eventually_all.mpr fun i hi => ?_
  have b : ∀ᶠ m in atTop, ∀ j ∈ S, insertAt (size p m) (offset m) y (j+i) = y (j+i) :=
    S.eventually_all.mpr fun j _ => copies r y (j+i)
  filter_upwards [b] with m e
  intro z hz
  obtain ⟨j,hj,l⟩ := a i hi z hz
  exact ⟨j,hj,by rw [shift_apply,e j hj]; exact l⟩

def Exact (J E : ℝ) (P : Config → Prop) :=
  ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
    (∀ᵐ x ∂μ, P x) → energy μ J 0 = E

theorem background (g : ClosedUnderShifts P) (u : Exact J E P) (k : P x)
    {n : ℕ} (b : Site) (e : tile n x = x) : energy (average n b x) J 0 = E := by
  apply u _ inferInstance (invariant n _)
  rw [PeriodicEnergy.invariant_support n (shift (-b) x) g]
  have a : tile n (shift (-b) x) = shift (-b) x := by
    apply (shift b).injective
    rw [shift_add,add_neg_cancel,shift_zero]
    exact fixed_background b e
  rw [a]
  exact g x k _

theorem lower (g : ClosedUnderShifts P) (u : Exact J E P) (k : P x)
    (r : Repeats x) (t : Agrees F x y) (h : 0 < c)
    (m : ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
      c * μ.real (bad P S) ≤ energy μ J 0 - E)
    (a : ∀ i ∈ A, i ∈ sites P S y) : c * A.card ≤ difference J F x y := by
  obtain ⟨p,w,d⟩ := r
  apply ge_of_tendsto (limit w J F x y)
  filter_upwards [fits w F,fits w A,detect w a] with j f b l
  rw [formula J f t,background g u k _ (d _ (aligned w j))]
  have q := CellChange.count (bad P S) (closed P S).measurableSet y b l
  have z := m _ inferInstance (invariant (size p j) (shift (-(offset j)) y))
  apply (mul_le_mul_of_nonneg_left q h.le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left z (area_pos _).le

theorem transfer (g : ClosedUnderShifts P) (u : Exact J E P)
    (r : ∀ x, P x → Repeats x)
    (m : Penalty P (fun μ => energy μ J 0 - E)) : Peierls J P := by
  intro S
  obtain ⟨c,h,d⟩ := m S
  refine ⟨c,h,?_⟩
  intro x k F y t
  have f := finite g k t S
  refine ⟨f,?_⟩
  have l := lower g u k (r x k) t h d (A:=f.toFinset) fun _ v => f.mem_toFinset.mp v
  rw [← Set.ncard_coe_finset,Set.Finite.coe_toFinset] at l
  exact l

end Dipolar.PeriodizeChange
