module

public import Dipolar.SupportCurve
public import Dipolar.StationaryMix

/-!
# The exact window law on and above the accumulation exchange

For side n+1, maximize the probability of a bad square subject to an
energy budget. Below saturation each consecutive pair of checkerboard
widths gives one face of the answer. This includes all stationary
measures as competitors and exhibits measures that attain every value.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open Dipolar.Stationary Dipolar.SpectralLaw Dipolar.CheckerMinimum
open Dipolar.GroundStates (c)
open Dipolar.PatternTable (listed)
open Dipolar.PlaneEnergy (energy)
open Dipolar.CriticalField (minimum)
open Dipolar.EdgeInterpolation (base)
open Dipolar.Moments (threshold)
open Dipolar.DiagonalPrice (misses)
open Dipolar.LineGain (value)
open Dipolar.SupportCurve
open Dipolar.StationaryMix (mix)

namespace Dipolar.ExactWindows

def achieved (n : ℕ) (J ε : ℝ) :=
  {q : ℝ | ∃ μ : Measure Config, IsProbabilityMeasure μ ∧ Invariant μ ∧
    energy μ J 0 - minimum J 0 ≤ ε ∧
    μ.real (BlockTest.bad (listed J) (box n)) = q}

def face (n h : ℕ) (J ε : ℝ) := (n:ℝ)*(ε-intercept h) / slopeAt J h

def blend (h : ℕ) (J ε : ℝ) := (ε-value J (h+1))/(value J h - value J (h+1))

variable {h n : ℕ} {J ε q : ℝ}

theorem upper (p : 0 < n) (a : rangeOf n J) (u : n ≤ h) (b : q ∈ achieved n J ε) :
    q ≤ face n h J ε := by
  obtain ⟨μ,pr,i,v,rfl⟩ := b
  obtain ⟨g,f⟩ := stable p a
  rw [g,face,le_div_iff₀ (positive (p.trans_le u) a.1)]
  rw [f] at v
  have r := (support i p a u).trans v
  rw [div_mul_eq_mul_div] at r
  have d := (div_le_iff₀ (by positivity : (0:ℝ)<n)).mp (le_sub_iff_add_le'.mpr r)
  unfold misses at d
  linarith only [d]

theorem weights (b : 0 < h) (l : threshold ≤ J)
    (u : value J (h+1) ≤ ε) (v : ε ≤ value J h) :
    0 ≤ blend h J ε ∧ blend h J ε ≤ 1 ∧
      blend h J ε * value J h + (1-blend h J ε) * value J (h+1) = ε := by
  have d := sub_pos.mpr (SupportCurve.pair b l)
  unfold blend
  refine ⟨div_nonneg (sub_nonneg.mpr u) d.le,(div_le_one d).mpr (by linarith only [v]),?_⟩
  field_simp
  ring

theorem interpolation (p : 0 < n) (a : rangeOf n J) (w : n ≤ h)
    (u : value J (h+1) ≤ ε) (v : ε ≤ value J h) :
    face n h J ε ∈ achieved n J ε := by
  have b := p.trans_le w
  obtain ⟨r,s,e⟩ := weights b a.1 u v
  let t := blend h J ε
  let μ := orbitLaw b false 1
  let ν := orbitLaw (Nat.succ_pos h) false 1
  let _ : IsProbabilityMeasure μ := probability b false 1
  let _ : IsProbabilityMeasure ν := probability _ false 1
  have i : Invariant μ := stationary b false 1
  have j : Invariant ν := stationary _ false 1
  obtain ⟨g,f⟩ := stable p a
  refine ⟨mix t μ ν,StationaryMix.probability r s μ ν,StationaryMix.invariant t i j,?_,?_⟩
  · rw [f,StationaryMix.energy_value r s i j,energy_width b,energy_width (Nat.succ_pos h)]
    linarith only [e]
  · rw [g,StationaryMix.frequency r s μ ν,face,eq_div_iff (positive b a.1).ne']
    have f₁ : μ.real (misses n) = (n:ℝ)/h := frequency p w
    have f₂ : ν.real (misses n) = (n:ℝ)/↑(h+1:ℕ) := frequency p (by omega)
    change (t * μ.real (misses n) + (1-t) * ν.real (misses n)) * _ = _
    rw [f₁,f₂]
    rw [right b J,left J h] at e
    unfold t
    simp only [div_eq_mul_inv] at e ⊢
    linear_combination n * e

theorem segment (p : 0 < n) (a : rangeOf n J) (w : n ≤ h)
    (u : value J (h+1) ≤ ε) (v : ε ≤ value J h) :
    IsGreatest (achieved n J ε) (face n h J ε) :=
  ⟨interpolation p a w u v,fun _ => upper p a w⟩

theorem saturation (p : 0 < n) (a : rangeOf n J) (v : value J n ≤ ε) :
    IsGreatest (achieved n J ε) 1 := by
  obtain ⟨g,f⟩ := stable p a
  constructor
  · refine ⟨_,probability p false 1,stationary p false 1,?_,?_⟩
    · rw [f,energy_width]; linarith only [v]
    · rw [g]
      exact (frequency p (le_refl n)).trans (div_self (by positivity))
  · rintro _ ⟨μ,pr,_,_,rfl⟩
    exact measureReal_le_one

theorem zero (n : ℕ) (J : ℝ) : IsGreatest (achieved n J 0) 0 := by
  have z (μ : Measure Config) (pr : IsProbabilityMeasure μ) (i : Invariant μ)
      (u : energy μ J 0 - minimum J 0 ≤ 0) :
      μ.real (BlockTest.bad (listed J) (box n)) = 0 := by
    have d := (GroundStates.rows J).2.2.2.2 μ pr i
    have m := d.2.mp (le_antisymm (sub_nonpos.mp u) d.1)
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
    refine measure_mono_null ?_ (ae_iff.mp m)
    intro x h e
    obtain ⟨_,_,f⟩ := h x e
    exact f rfl
  constructor
  · by_cases r : J < threshold
    · obtain ⟨k,w⟩ := LinePhase.select (J:=J) (alt:=true) (Or.inr r)
      have p := probability w.1 false 1
      have i := stationary w.1 false 1
      have g : energy (orbitLaw w.1 false 1) J 0 - minimum J 0 ≤ 0 := by
        apply sub_nonpos.mpr
        apply le_of_eq
        apply ((GroundStates.rows J).2.2.2.2 _ p i).2.mpr
        filter_upwards [CheckerMinimum.support w.1 false 1] with x k
        obtain ⟨y,rfl⟩ := k
        rw [listed,decide_eq_true r]
        exact ⟨_,w,w.1,false,y,rfl⟩
      exact ⟨_,p,i,g,z _ p i g⟩
    · obtain ⟨h,w⟩ := ZeroField.stripes (le_of_not_gt r)
      obtain ⟨x,g⟩ := StripeMinimum.exists_pattern w.1
      obtain ⟨μ,p,i,u,_⟩ := StripeMinimum.atom w.1 g 0
      have g : energy μ J 0 - minimum J 0 ≤ 0 := by
        rw [u,CriticalField.stripe_inf w]; exact sub_nonpos.mpr le_rfl
      exact ⟨_,p,i,g,z _ p i g⟩
  · rintro _ ⟨μ,pr,i,u,rfl⟩
    exact (z μ pr i u).le

theorem locate (l : threshold ≤ J) (s : 0 < ε) (v : ε < value J n) :
    ∃ h, n ≤ h ∧ value J (h+1) ≤ ε ∧ ε ≤ value J h := by
  classical
  have e : ∃ k, n ≤ k ∧ value J k ≤ ε :=
    ((eventually_ge_atTop n).and ((vanishing l).eventually (ge_mem_nhds s))).exists
  have b := Nat.find_spec e
  have h : n < Nat.find e := lt_of_le_of_ne b.1 (fun r => v.not_ge (r.symm ▸ b.2))
  refine ⟨Nat.find e-1,by omega,by rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find e)]; exact b.2,?_⟩
  exact le_of_not_ge fun i => Nat.find_min e (by omega : Nat.find e-1 < Nat.find e) ⟨by omega,i⟩

theorem all (p : 0 < n) (a : rangeOf n J) (s : 0 ≤ ε) :
    (ε = 0 ∧ IsGreatest (achieved n J ε) 0) ∨
    (value J n ≤ ε ∧ IsGreatest (achieved n J ε) 1) ∨
    ∃ h, n ≤ h ∧ value J (h+1) ≤ ε ∧ ε ≤ value J h ∧
      IsGreatest (achieved n J ε) (face n h J ε) := by
  rcases s.eq_or_lt with u|u
  · subst ε
    exact .inl ⟨rfl,zero n J⟩
  rcases le_or_gt (value J n) ε with b|b
  · exact .inr (.inl ⟨b,saturation p a b⟩)
  obtain ⟨h,w,f,g⟩ := locate a.1 u b
  exact .inr (.inr ⟨h,w,f,g,segment p a w f g⟩)

end Dipolar.ExactWindows
