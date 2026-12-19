module

public import Dipolar.StripeGeometry

/-!
# Which axial configurations pay the minimum line cost?

The constant direction has width zero and costs nothing. In the
remaining direction equality requires a full two-sided orbit, with
one of the optimal widths. The statement permits mixtures of axes
and, at a crossing, mixtures of the two tied widths.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open Dipolar.Stationary Dipolar.AxialSum Dipolar.StripeGeometry
open Dipolar.LinePhase Dipolar.LineRigidity
open Dipolar.PlaneKernel (Site)
open Dipolar.CheckerBound (regular)
open Dipolar.LineGain (length)
namespace Dipolar.StripeLaw

def value (J : ℝ) (k : ℕ) := 2 * widthEnergy (Moments.D false) J k
def localValue (J : ℝ) (v : Bool) (x : Config) := value J (length v x)
def optimal (J : ℝ) (h : ℕ) (x : Config) :=
  ∃ k : ℕ, ∃ p : 0 < k, tie false J h k ∧ ∃ v y, x = sample p v y

variable {J : ℝ} {h k : ℕ} {x : Config} {v : Bool}

theorem minimum (w : band false J h) (k : ℕ) : value J h ≤ value J k ∧
    (value J k = value J h ↔ 0 < k ∧ tie false J h k) := by
  by_cases z : k = 0
  · have neg : value J h < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (width_beats_constant _ _ w.1
        ((grows false) (Nat.lt_succ_self h)) w.2.2)
    have e : value J 0 = 0 := by simp [value,widthEnergy]
    simp [z,e,neg.le,neg.ne']
  have p := Nat.pos_of_ne_zero z
  have r := compare w p
  refine ⟨mul_le_mul_of_nonneg_left r.1 (by norm_num),?_⟩
  simp only [value,p,true_and,mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)]
  exact eq_comm.trans r.2

theorem complementary (u : profile v x) (J : ℝ) :
    regular (!v) x ∧ localValue J (!v) x = 0 := by
  refine ⟨Or.inl (constant u),?_⟩
  rw [localValue,length,OrbitWidth.constant (constant u)]
  simp [value,widthEnergy]

theorem local_bound (w : band false J h) (z : flat x) :
    value J h ≤ localValue J false x + localValue J true x := by
  rcases split z with u|u
  · rw [show localValue J true x = 0 from (complementary u J).2,add_zero]
    exact (minimum w _).1
  · rw [show localValue J false x = 0 from (complementary u J).2,zero_add]
    exact (minimum w _).1

theorem read (w : band false J h) (u : profile v x) (r : regular v x)
    (e : localValue J v x = value J h) : optimal J h x := by
  have m := (minimum w _).2.mp e
  rcases r with a|⟨k,p,y,_,o⟩
  · exact (m.1.ne' (OrbitWidth.constant a)).elim
  · have l : length v x = k := OrbitWidth.periodic o
    change 0 < length v x ∧ tie false J h (length v x) at m
    rw [l] at m
    exact ⟨k,p,m.2,v,y,explicit p u o⟩

theorem local_iff (w : band false J h) :
    optimal J h x ↔ flat x ∧ regular false x ∧ regular true x ∧
      localValue J false x + localValue J true x = value J h := by
  constructor
  · rintro ⟨k,p,t,v,y,rfl⟩
    have u := patterned p v y
    have r := orbit p v y
    have a : regular v (sample p v y) := Or.inr ⟨k,p,y,trivial,r⟩
    have b : localValue J v (sample p v y) = value J h := by
      rw [localValue,length,OrbitWidth.periodic r]
      exact (minimum w k).2.mpr ⟨p,t⟩
    obtain ⟨s,e⟩ := complementary u J
    refine ⟨flat_of_profile u,?_⟩
    cases v
    · exact ⟨a,s,by simp only [Bool.not_false] at e;rw [b,e,add_zero]⟩
    · exact ⟨s,a,by simp only [Bool.not_true] at e;rw [b,e,zero_add]⟩
  · rintro ⟨z,r,s,e⟩
    rcases split z with u|u
    · apply read w u r
      have d : localValue J true x = 0 := (complementary u J).2
      linarith only [d,e]
    · apply read w u s
      have d : localValue J false x = 0 := (complementary u J).2
      linarith only [d,e]

open Dipolar.IntegerFilter

def periods (h : ℕ) : List Site :=
  [along false h,along true h,along false (↑(h-1:ℕ)),along true (↑(h-1:ℕ)),
    along false (↑(h+1:ℕ)),along true (↑(h+1:ℕ))]

theorem period_mem (t : tie false J h k) (v : Bool) : along v k ∈ periods h := by
  have e : k = h ∨ k = h-1 ∨ k = h+1 := by unfold tie at t;omega
  rcases e with e|e|e <;> cases v <;> simp [periods,e]

theorem anti_output {a : Site} (u : ∀ b, spin (b+a) x = -spin b x) (l : List Site) (z : Site) :
    output l (shift (z+a) x) = -output l (shift z x) := by
  induction l generalizing z with
  | nil => simp only [output,spin_shift,zero_add,u]
  | cons b l ih =>
    simp only [output,shift_add,← add_assoc b z a,ih]
    ring

theorem annihilate {a : Site} (u : ∀ b, spin (b+a) x = -spin b x) (l : List Site)
    (h : a ∈ l) (z : Site) : output l (shift z x) = 0 := by
  induction l generalizing z with
  | nil => simp at h
  | cons b l ih =>
    simp only [output,shift_add]
    rcases List.mem_cons.mp h with rfl|e
    · rw [add_comm _ z,anti_output u,add_neg_cancel]
    · rw [ih e,ih e,add_zero]

theorem neutral {μ : Measure Config} [IsProbabilityMeasure μ] (inv : Invariant μ)
    (s : ∀ᵐ x ∂μ, optimal J h x) : magnetization μ = 0 := by
  have z : ∀ᵐ x ∂μ, output (periods h) x = 0 := by
    filter_upwards [s] with x hx
    obtain ⟨k,p,t,v,y,rfl⟩ := hx
    simpa only [shift_zero] using annihilate (anti p v y) _ (period_mem t v) 0
  have e := expectation inv (periods h)
  rw [integral_eq_zero_of_ae z] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by positivity)

end Dipolar.StripeLaw
