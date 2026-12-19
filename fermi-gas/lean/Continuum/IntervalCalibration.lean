module

public import Continuum.IntervalDensity
public import Continuum.ChordProfile
public import Continuum.ReferenceValue

/-!
# Recovering the interval constant from the centered real resolvent
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Classical
open Continuum.SpectrumCount (domain)
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (test price)
open Continuum.TiltBound (tilt)
namespace Continuum.IntervalCalibration

def AllTails (ρ : ℝ → ℂ) : Prop :=
  ∀ q ∈ Ioo (0:ℝ) 1, ∃ M : ℝ, 0 ≤ M ∧ Tails domain ρ q M

def Calibrated (ρ : ℝ → ℂ) : Prop :=
  ∀ v : ℝ, (1+tilt v) • coefficient domain ρ (test (tilt v)) -
      v • ((1+tilt 1) • coefficient domain ρ (test (tilt 1))) =
      ↑(ChordProfile.correction v)

def ResponseEstimate : Prop :=
  ∃ k C : ℝ, 0 < k ∧ 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ v : ℝ,
    ‖HalfResponse.J r v - v • HalfResponse.J r 1 - ↑(ChordProfile.correction v)‖ ≤
      C * r^(-k) * TiltBound.size v^8

def amplitude (ρ : ℝ → ℂ) (r : ℝ) : ℂ :=
  HalfResponse.J r 1 - (1+tilt 1) • coefficient domain ρ (test (tilt 1))

def residual (ρ : ℝ → ℂ) (r t : ℝ) : ℂ :=
  IntervalDensity.density r t - ρ t - amplitude ρ r * LogShift.density t

variable {ρ : ℝ → ℂ}

theorem physical_tails (r : ℝ) : AllTails (IntervalDensity.density r) := by
  intro q p
  let d := IntervalDensity.spectrum r
  obtain ⟨m,n⟩ := IntervalDensity.moment p r
  refine ⟨2*(∑' i, min (d.level i) (1-d.level i)^q),
    mul_nonneg (by norm_num) (tsum_nonneg fun i => Real.rpow_nonneg
      (le_min (d.interval i).1 (sub_nonneg.mpr (d.interval i).2)) _),?_⟩
  exact IntervalDensity.centered_tails (FermiSpectrum.trace d).summable d.interval p.1 p.2.le m

theorem entropy_finite (h : AllTails ρ) {α : ℝ} (p : 0 < α) :
    Integrable (fun t => Complex.ofReal (deriv (Renyi.entropy α) t) * ρ t) domain := by
  obtain ⟨δ,b,C,k⟩ := RenyiStrip.test p
  obtain ⟨q,l,u⟩ := exists_between (lt_min k.rate (zero_lt_one' ℝ))
  obtain ⟨M,_,e⟩ := h (q/2) ⟨half_pos l,by linarith [u.trans_le (min_le_right ..)]⟩
  exact (ShiftIntegral.formula (EndpointShift.weighted e ⟨l,u.trans_le (min_le_right ..)⟩)
    k (u.trans_le (min_le_left ..))).1

private theorem existence (h : AllTails ρ) :
    ∃ M : ℝ, Tails domain ρ (1/2) M := by
  obtain ⟨M,_,g⟩ := h (1/2) ⟨by norm_num,by norm_num⟩
  exact ⟨M,g⟩

theorem variance_finite (h : AllTails ρ) :
    Integrable (fun t => Complex.ofReal (deriv VarianceResolvent.variance t) * ρ t) domain := by
  obtain ⟨M,g⟩ := existence h
  exact VarianceResolvent.finite g

theorem test_finite (h : AllTails ρ) {z : ℝ} (p : -1 < z) :
    Integrable (fun t => Complex.ofReal (deriv (test z) t) * ρ t) domain := by
  obtain ⟨M,g⟩ := existence h
  exact LogResolvent.test_finite g p

theorem amplitude_growth (ρ : ℝ → ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ r : ℝ in atTop,
      ‖amplitude ρ r‖ ≤ M*Real.log (2+r) := by
  obtain ⟨M,m,h⟩ := IntervalDensity.response_growth
  let A := ‖(1+tilt 1) • coefficient domain ρ (test (tilt 1))‖
  refine ⟨M+A,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (Real.exp 1)] with r e u
  have l : 1 ≤ Real.log (2+r) := by
    have z := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ 2+r)
    simpa only [Real.log_exp] using z
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add e (le_mul_of_one_le_right (norm_nonneg _) l)

private theorem local_mass {q U V : ℝ} {r : ℝ}
    (g : Tails domain (IntervalDensity.density r) q U) (h : Tails domain ρ q V)
    (p : 0 < q) (S : Set ℝ) {w : ℝ}
    (a : (∫ t in S, ‖IntervalDensity.density r t‖ ∂domain) ≤ U*w^(1-q))
    (b : (∫ t in S, ‖ρ t‖ ∂domain) ≤ V*w^(1-q))
    (c : (∫ t in S, ‖LogShift.density t‖ ∂domain) ≤ (2+q⁻¹)*w^(1-q)) :
    (∫ t in S, ‖residual ρ r t‖ ∂domain) ≤
      (U+V+‖amplitude ρ r‖*(2+q⁻¹))*w^(1-q) := by
  have j := (LogShift.tails p).integrable
  have i : Integrable (residual ρ r) domain :=
    (g.integrable.sub h.integrable).sub (j.const_mul _)
  refine (integral_mono i.norm.integrableOn
    ((g.integrable.norm.integrableOn (s:=S)).add h.integrable.norm.integrableOn |>.add
      (j.norm.integrableOn.const_mul ‖amplitude ρ r‖)) ?_).trans ?_
  · intro t
    change ‖residual ρ r t‖ ≤ ‖IntervalDensity.density r t‖+‖ρ t‖+
      ‖amplitude ρ r‖*‖LogShift.density t‖
    unfold residual
    exact (norm_sub_le _ _).trans (by
      rw [norm_mul]
      exact add_le_add (norm_sub_le (IntervalDensity.density r t) (ρ t)) le_rfl)
  have I : IntegrableOn (fun t => ‖IntervalDensity.density r t‖ + ‖ρ t‖) S domain :=
    g.integrable.norm.integrableOn.add h.integrable.norm.integrableOn
  simp only [Pi.add_apply]
  rw [integral_add I (j.norm.integrableOn.const_mul _),
    integral_add g.integrable.norm.integrableOn h.integrable.norm.integrableOn,
    integral_const_mul,add_mul,add_mul,mul_assoc]
  exact add_le_add (add_le_add a b) (mul_le_mul_of_nonneg_left c (norm_nonneg _))

theorem tails (h : AllTails ρ) {q : ℝ} (p : q ∈ Ioo (0:ℝ) 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ r : ℝ in atTop,
      Tails domain (residual ρ r) q (M*Real.log (2+r)) := by
  obtain ⟨A,a,g⟩ := IntervalDensity.tails q p
  obtain ⟨B,b,j⟩ := h q p
  obtain ⟨D,d,k⟩ := amplitude_growth ρ
  have pq := p.1
  refine ⟨A+B+D*(2+q⁻¹),by positivity,?_⟩
  filter_upwards [g,k,eventually_ge_atTop (Real.exp 1)] with r u v s
  have l : 1 ≤ Real.log (2+r) := by
    have z := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ 2+r)
    simpa only [Real.log_exp] using z
  have e := LogShift.tails p.1
  have F : A*Real.log (2+r)+B+‖amplitude ρ r‖*(2+q⁻¹) ≤
      (A+B+D*(2+q⁻¹))*Real.log (2+r) := by
    have x := le_mul_of_one_le_right b l
    have y := mul_le_mul_of_nonneg_right v (show 0 ≤ 2+q⁻¹ by positivity)
    linarith
  refine ⟨u.supported,(u.measurable.sub j.measurable).sub (measurable_const.mul e.measurable),
    (u.integrable.sub j.integrable).sub (e.integrable.const_mul _),?_,?_⟩
  · intro w z
    exact (local_mass u j p.1 _ (u.left w z) (j.left w z) (e.left w z)).trans
      (mul_le_mul_of_nonneg_right F (Real.rpow_nonneg z.1.le _))
  intro w z
  exact (local_mass u j p.1 _ (u.right w z) (j.right w z) (e.right w z)).trans
    (mul_le_mul_of_nonneg_right F (Real.rpow_nonneg z.1.le _))

theorem coefficient_residual {r : ℝ} {f : ℝ → ℝ}
    (i : Integrable (fun t => Complex.ofReal (deriv f t) * IntervalDensity.density r t) domain)
    (j : Integrable (fun t => Complex.ofReal (deriv f t) * ρ t) domain)
    (k : Integrable (fun t => Complex.ofReal (deriv f t) * LogShift.density t) domain) :
    coefficient domain (residual ρ r) f =
      coefficient domain (IntervalDensity.density r) f - coefficient domain ρ f -
        amplitude ρ r * coefficient domain LogShift.density f := by
  have z (t : ℝ) : Complex.ofReal (deriv f t) * residual ρ r t =
      Complex.ofReal (deriv f t)*IntervalDensity.density r t -
      Complex.ofReal (deriv f t)*ρ t -
      amplitude ρ r*(Complex.ofReal (deriv f t)*LogShift.density t) := by
    unfold residual
    ring
  simp only [coefficient,z]
  rw [integral_sub (i.sub' j) (k.const_mul _),integral_sub i j,integral_const_mul]

theorem centered_resolvent (h : AllTails ρ) (c : Calibrated ρ) (r v : ℝ) :
    (1+tilt v) • coefficient domain (residual ρ r) (test (tilt v)) =
      HalfResponse.J r v - v • HalfResponse.J r 1 - ↑(ChordProfile.correction v) := by
  have z := TiltBound.domain v
  rw [coefficient_residual (test_finite (physical_tails r) z) (test_finite h z)
    (LogResolvent.test_finite (LogShift.tails zero_lt_one) z),
    IntervalDensity.resolvent,ReferenceValue.resolvent z,TiltBound.recover]
  have j := c v
  unfold amplitude
  simp only [Complex.real_smul,Complex.ofReal_div] at *
  have n : (↑(1+tilt v : ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (show 1+tilt v ≠ 0 by linarith)
  field_simp [n]
  linear_combination -j

theorem estimate (h : AllTails ρ) (c : Calibrated ρ)
    {k C r : ℝ} (a : 0 ≤ C) (R : 0 ≤ r)
    (e : ∀ v : ℝ, ‖HalfResponse.J r v - v • HalfResponse.J r 1 -
      ↑(ChordProfile.correction v)‖ ≤ C*r^(-k)*TiltBound.size v^8) :
    LogAllowance.estimate domain (residual ρ r) test k 9 C r := by
  intro z p
  let v := Real.log (1+z)
  have u : 0 < 1+z := by linarith
  have q : tilt v = z := by
    rw [tilt,Real.exp_log u]
    ring
  have w := e v
  rw [← centered_resolvent h c r v,Complex.real_smul,norm_mul,Complex.norm_real,q,
    Real.norm_of_nonneg u.le,TiltBound.size,q] at w
  refine ((le_div_iff₀' u).mpr w).trans ?_
  rw [show (9:ℝ) = (9:ℕ) by norm_num,Real.rpow_natCast,div_eq_mul_inv]
  calc
    _ ≤ C*r^(-k)*price z^8*price z :=
      mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (by positivity : 0 ≤ 1+|z|))
        (by positivity : 0 ≤ C*r^(-k)*price z^8)
    _ = _ := by rw [mul_assoc,← pow_succ]

theorem coefficient_limits (h : AllTails ρ) (c : Calibrated ρ)
    (a : ResponseEstimate) {α : ℝ} (p : 0 < α) :
    Tendsto (fun r => coefficient domain (residual ρ r) (Renyi.entropy α)) atTop (𝓝 0) ∧
    Tendsto (fun r => coefficient domain (residual ρ r) VarianceResolvent.variance) atTop (𝓝 0) := by
  obtain ⟨k,C,u,v,g⟩ := a
  obtain ⟨q,l,b⟩ := LogAllowance.reduction p
  obtain ⟨M,m,w⟩ := tails h l
  obtain ⟨η,K,i,j,s⟩ := b k 9 C M u (by norm_num) v m
  obtain ⟨V,n,d⟩ := VarianceResolvent.reduction (k:=k) (m:=9) (A:=C) (M:=M)
    u (by norm_num) v m
  have E : ∀ᶠ r : ℝ in atTop,
      ‖coefficient domain (residual ρ r) (Renyi.entropy α)‖ ≤ K*r^(-η) ∧
      ‖coefficient domain (residual ρ r) VarianceResolvent.variance‖ ≤ V*r^(-(k/8)) := by
    filter_upwards [w,eventually_ge_atTop (1:ℝ)] with r e t
    have H : LogAllowance.estimate domain (residual ρ r) test k 9 C r ∨
        LogAllowance.estimate domain (residual ρ r) LogResolvent.ell k 9 C r :=
      Or.inl (estimate h c v (zero_le_one.trans t) (g r t))
    exact ⟨(s t e H).2,d t e H⟩
  constructor
  · refine squeeze_zero_norm' (E.mono fun _ e => e.1) ?_
    simpa using (tendsto_rpow_neg_atTop i).const_mul K
  refine squeeze_zero_norm' (E.mono fun _ e => e.2) ?_
  simpa using (tendsto_rpow_neg_atTop (show 0 < k/8 by positivity)).const_mul V

theorem identity (h : AllTails ρ) (c : Calibrated ρ) (a : ResponseEstimate)
    {α : ℝ} (p : 0 < α) :
    (↑(IntervalExcess.constant α) : ℂ) =
      coefficient domain ρ (Renyi.entropy α) -
        (RenyiMean.value α) • coefficient domain ρ VarianceResolvent.variance := by
  obtain ⟨u,v⟩ := coefficient_limits h c a p
  let W := RenyiMean.value α
  let B := coefficient domain ρ (Renyi.entropy α) -
    W • coefficient domain ρ VarianceResolvent.variance
  have e (r : ℝ) :
      coefficient domain (residual ρ r) (Renyi.entropy α) -
        W • coefficient domain (residual ρ r) VarianceResolvent.variance =
        (↑(IntervalExcess.line α (2*r)) : ℂ) - B := by
    rw [coefficient_residual (entropy_finite (physical_tails r) p) (entropy_finite h p)
      (LogShift.entropy p),coefficient_residual (variance_finite (physical_tails r))
      (variance_finite h) (VarianceResolvent.finite (LogShift.tails zero_lt_one)),
      LogisticCoordinate.entropy p,ReferenceValue.variance]
    unfold B
    simp only [Complex.real_smul,mul_one]
    have j := IntervalDensity.excess p r
    change coefficient domain (IntervalDensity.density r) (Renyi.entropy α) -
      (W:ℂ)*coefficient domain (IntervalDensity.density r) VarianceResolvent.variance =
      (↑(IntervalExcess.line α (2*r)) : ℂ) at j
    rw [show Real.pi^2/6*(1+α⁻¹) = W from rfl,← j]
    ring
  have H := u.sub (v.const_smul W)
  have z : Tendsto (fun r : ℝ => (↑(IntervalExcess.line α (2*r)) : ℂ)) atTop
      (𝓝 (↑(IntervalExcess.constant α) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((IntervalExcess.limit p).comp
        (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
  have j : Tendsto (fun r : ℝ => (↑(IntervalExcess.line α (2*r)) : ℂ) - B) atTop (𝓝 0) := by
    simpa only [e,smul_zero,sub_zero] using H
  exact sub_eq_zero.mp (tendsto_nhds_unique (z.sub_const B) j)

end Continuum.IntervalCalibration
