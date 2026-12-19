module

public import Dipolar.UniformRun

/-!
# Phase diagram of the two inverse-cube line problems

The crossing interval selects all minimizing widths, with a possible
tie only at a shared endpoint. The staggered kernel has a finite
accumulation point. Even at that point a positive wall density costs
strictly positive energy.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Set Topology
open scoped ENNReal
open Dipolar.SpinEnergy Dipolar.WallShift Dipolar.LineSeries Dipolar.LineOptimum
open Dipolar.PhysicalLine Dipolar.Moments Dipolar.LineRigidity Dipolar.WidthKernel
namespace Dipolar.LinePhase

def below (alt : Bool) (J : ℝ) := alt = false ∨ J < threshold

def band (alt : Bool) (J : ℝ) (h : ℕ) :=
  0 < h ∧ (h = 1 ∨ crossing (D alt) (h - 1) ≤ J) ∧ J ≤ crossing (D alt) h

def tie (alt : Bool) (J : ℝ) (h k : ℕ) :=
  k = h ∨ (k + 1 = h ∧ J = crossing (D alt) k) ∨
    (h + 1 = k ∧ J = crossing (D alt) h)

variable {alt : Bool} {J : ℝ} {h k : ℕ}

theorem start (alt : Bool) : crossing (D alt) 0 = 0 := by
  simp [crossing,D,widths,profile]

theorem grows (alt : Bool) : StrictMono (D alt) :=
  strictMono_nat_of_lt_succ fun n => ((data alt).shape n).1

theorem below_width (alt : Bool) (p : 0 < h) : crossing (D alt) h < D alt h := by
  have hz := mul_pos (show (0:ℝ) < h by positivity) (sub_pos.mpr ((grows alt) (Nat.lt_succ_self h)))
  unfold crossing
  linarith only [hz]

theorem width_lt (h : ℕ) : D true h < threshold := by
  have lim := (data true).threshold
  rw [staggered_mass] at lim
  have b : ENNReal.ofReal (D true (h+1)) ≤ ENNReal.ofReal threshold :=
    ge_of_tendsto lim ((eventually_ge_atTop (h+1)).mono fun n hn =>
      ENNReal.ofReal_le_ofReal ((grows true).monotone hn))
  exact ((grows true) (Nat.lt_succ_self h)).trans_le
    ((ENNReal.ofReal_le_ofReal_iff threshold_pos.le).mp b)

theorem reaches (regime : below alt J) : ∃ n : ℕ, J ≤ crossing (D alt) n := by
  by_cases hj : 0 ≤ J
  · have fin : FinitePhase alt J := by
      cases alt
      · exact ordinary_finite hj
      · exact (staggered_iff hj).mpr (regime.resolve_left (by decide))
    obtain ⟨h,p,neg,_⟩ := fin
    refine crossing_exists (data alt).sublinear ⟨h,p,?_⟩
    by_contra! ge
    exact neg.not_ge (div_nonneg (sub_nonneg.mpr ge) (by positivity))
  · exact ⟨0,(lt_of_not_ge hj).le.trans_eq (start alt).symm⟩

theorem ordinary_limit : Tendsto (crossing (D false)) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  obtain ⟨n,hn⟩ := reaches (J := a) (alt := false) (Or.inl rfl)
  exact (eventually_ge_atTop n).mono fun k hk => hn.trans ((crossing_order false).monotone hk)

theorem staggered_limit : Tendsto (crossing (D true)) atTop (𝓝 threshold) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨b,ab,bt⟩ := exists_between ha
    obtain ⟨n,hn⟩ := reaches (J := b) (alt := true) (Or.inr bt)
    exact (eventually_ge_atTop n).mono fun k hk =>
      ab.trans_le (hn.trans ((crossing_order true).monotone hk))
  · intro a ha
    exact (eventually_gt_atTop 0).mono fun k hk =>
      (below_width true hk).trans ((width_lt k).trans ha)

theorem select (regime : below alt J) : ∃ h : ℕ, band alt J h := by
  classical
  obtain ⟨n,hn⟩ := reaches regime
  have ex : ∃ n : ℕ, J ≤ crossing (D alt) (n+1) :=
    ⟨n,hn.trans ((crossing_order alt) (Nat.lt_succ_self n)).le⟩
  refine ⟨Nat.find ex + 1,Nat.succ_pos _,?_,Nat.find_spec ex⟩
  by_cases z : Nat.find ex = 0
  · exact Or.inl (by omega)
  · right
    have ne := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
    rw [Nat.sub_add_cancel (by omega)] at ne
    exact (lt_of_not_ge ne).le

theorem compare (choice : band alt J h) (pk : 0 < k) :
    widthEnergy (D alt) J h ≤ widthEnergy (D alt) J k ∧
    (widthEnergy (D alt) J h = widthEnergy (D alt) J k ↔ tie alt J h k) := by
  have shape := fun n => ((data alt).shape n).2
  by_cases low : crossing (D alt) (h-1) ≤ J
  · exact width_band_minimizers _ _ choice.1 pk shape low choice.2.2
  have one := choice.2.1.resolve_right low
  subst h
  have neg : J < 0 := (lt_of_not_ge low).trans_eq (start alt)
  by_cases eq : k = 1
  · exact ⟨by rw [eq],iff_of_true (by rw [eq]) (Or.inl eq)⟩
  have pos : 0 < crossing (D alt) 1 :=
    (start alt).symm.trans_lt ((crossing_order alt) (by decide))
  have c := (width_band_minimizers (D alt) 0 (show 0 < 1 by decide)
    pk shape (start alt).le pos.le).1
  have strict : widthEnergy (D alt) J 1 < widthEnergy (D alt) J k := by
    have big : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    have lt : J < J / k := (lt_div_iff₀ (by positivity : 0 < (k:ℝ))).mpr
      (by nlinarith only [neg,big])
    simp only [widthEnergy,Nat.cast_one,div_one,sub_div,zero_div] at c ⊢
    linarith
  refine ⟨strict.le,iff_of_false strict.ne ?_⟩
  rintro (e|⟨e,_⟩|⟨_,e⟩)
  · exact eq e
  · omega
  · exact neg.not_ge (e.symm ▸ pos.le)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω ≃ᵐ Ω} {s : Ω → Bool}

/-- The sharp bound is attained on a finite orbit. In particular the
infimum is independent of the probability space used to represent a line. -/
theorem minimum (choice : band alt J h) (pres : MeasurePreserving T μ μ) (ms : Measurable s) :
    energy alt J (UniformRun.shift choice.1) Prod.snd (UniformRun.law h) =
      2 * widthEnergy (D alt) J h ∧
    2 * widthEnergy (D alt) J h < 0 ∧
    2 * widthEnergy (D alt) J h ≤ energy alt J T s μ ∧
    (energy alt J T s μ = 2 * widthEnergy (D alt) J h ↔
      Rigid T s μ ∧ (∀ᵐ x ∂μ.restrict (wall T s), tie alt J h (returnTime T (wall T s) x)) ∧
        μ.real (covered T s) = 1) := by
  have neg := width_beats_constant _ _ choice.1 ((grows alt) (Nat.lt_succ_self h)) choice.2.2
  have opt := optimum alt J pres ms neg.le (fun _ p => (compare choice p).1)
  refine ⟨UniformRun.energy_width _ _ _,mul_neg_of_pos_of_neg (by norm_num) neg,opt.1,?_⟩
  rw [opt.2,or_iff_right neg.ne]
  have rt := returnTime_pos_ae pres (wall_meas T ms)
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  exact ⟨fun u => (rt.and u).mono fun _ e => (compare choice e.1).2.mp e.2.symm,
    fun v => (rt.and v).mono fun _ e => ((compare choice e.1).2.mpr e.2).symm⟩

theorem constant (alt : Bool) (J : ℝ) (T : Ω ≃ᵐ Ω) (μ : Measure Ω) (b : Bool) :
    energy alt J T (fun _ => b) μ = 0 := by
  cases b <;> simp [energy,correlation,centered,spin]

theorem saturation (high : threshold ≤ J) (pres : MeasurePreserving T μ μ) (ms : Measurable s) :
    0 ≤ energy true J T s μ ∧
    (energy true J T s μ = 0 ↔ μ (wall T s) = 0) := by
  have pos (k : ℕ) (p : 0 < k) : 0 < widthEnergy (D true) J k :=
    div_pos (sub_pos.mpr ((width_lt k).trans_le high)) (by positivity)
  have opt := optimum true J pres ms (le_refl 0) (fun _ p => (pos _ p).le)
  rw [mul_zero] at opt
  refine ⟨opt.1,opt.2.trans ?_⟩
  constructor
  · rintro ⟨_,runs,_⟩
    by_contra nz
    have nz' : NeZero (μ.restrict (wall T s)) :=
      ⟨fun e => nz (Measure.restrict_eq_zero.mp e)⟩
    obtain ⟨x,p,e⟩ := ((returnTime_pos_ae pres (wall_meas T ms)).and runs).exists
    exact (pos _ p).ne' e
  · intro z
    simp [Rigid,optimalRuns,Measure.restrict_eq_zero.mpr z]

end Dipolar.LinePhase
