module

public import Dipolar.WindowProfile

/-!
# Derivatives and absolute bounds for products of rescaled jumps

The three components store the function and its first two derivatives.
The same sum and product rules propagate absolute bounds. All estimates
are local, so the reciprocal-square profile is used only at s > 0.
-/

@[expose] public section
noncomputable section
open Dipolar.TaylorControl Dipolar.Frequency

namespace Dipolar.JumpCurve

structure Curve where
  fn : ℝ → ℝ
  d : ℝ → ℝ
  dd : ℝ → ℝ

def Smooth (p : Curve) (t : ℝ) := Jet p.fn p.d p.dd t
def Curve.add (p q : Curve) : Curve := ⟨fun t => p.fn t + q.fn t,
  fun t => p.d t + q.d t,fun t => p.dd t + q.dd t⟩
def Curve.sub (p q : Curve) : Curve := ⟨fun t => p.fn t - q.fn t,
  fun t => p.d t - q.d t,fun t => p.dd t - q.dd t⟩
def Curve.mul (p q : Curve) : Curve := ⟨fun t => p.fn t * q.fn t,
  fun t => p.d t * q.fn t + p.fn t * q.d t,
  fun t => p.dd t*q.fn t + 2*p.d t*q.d t + p.fn t*q.dd t⟩
def Curve.smul (p : Curve) (z : ℝ) : Curve :=
  ⟨fun t => z*p.fn t,fun t => z*p.d t,fun t => z*p.dd t⟩

def const (z : ℝ) : Curve := ⟨fun _ => z,fun _ => 0,fun _ => 0⟩

def swing (x b : ℝ) (l : ℝ → ℝ) : Curve :=
  ⟨fun t => drop x (l t),fun t => b*vel x (l t),fun t => b^2 * acc x (l t)⟩
def tangent (x b : ℝ) (l : ℝ → ℝ) : Curve :=
  ⟨fun t => vel x (l t),fun t => b*acc x (l t),
    fun t => -(b^2*x^2*vel x (l t))⟩

structure Bound (p : Curve) (t a b c : ℝ) : Prop where
  smooth : Smooth p t
  value : |p.fn t| ≤ a
  first : |p.d t| ≤ b
  second : |p.dd t| ≤ c

variable {p q : Curve} {t a b c i j k x r : ℝ} {l : ℝ → ℝ}

theorem Smooth.add (u : Smooth p t) (v : Smooth q t) : Smooth (p.add q) t :=
  Jet.add u v
theorem Smooth.sub (u : Smooth p t) (v : Smooth q t) : Smooth (p.sub q) t :=
  Jet.sub u v
theorem Smooth.mul (u : Smooth p t) (v : Smooth q t) : Smooth (p.mul q) t :=
  Jet.mul u v
theorem Smooth.smul (u : Smooth p t) (z : ℝ) : Smooth (p.smul z) t :=
  Jet.scale u z

theorem plus {u v : ℝ} (α : |u| ≤ a) (β : |v| ≤ b) : |u+v| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add α β)

theorem minus {u v : ℝ} (α : |u| ≤ a) (β : |v| ≤ b) : |u-v| ≤ a+b :=
  (abs_sub _ _).trans (add_le_add α β)

theorem times {u v : ℝ} (α : |u| ≤ a) (β : |v| ≤ b) : |u*v| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul α β (abs_nonneg _) ((abs_nonneg _).trans α)

theorem Bound.add (u : Bound p t a b c) (v : Bound q t i j k) :
    Bound (p.add q) t (a+i) (b+j) (c+k) :=
  ⟨u.smooth.add v.smooth,plus u.value v.value,plus u.first v.first,plus u.second v.second⟩

theorem Bound.sub (u : Bound p t a b c) (v : Bound q t i j k) :
    Bound (p.sub q) t (a+i) (b+j) (c+k) :=
  ⟨u.smooth.sub v.smooth,minus u.value v.value,minus u.first v.first,minus u.second v.second⟩

theorem Bound.mul (u : Bound p t a b c) (v : Bound q t i j k) :
    Bound (p.mul q) t (a*i) (b*i+a*j) (c*i+2*b*j+a*k) :=
  ⟨u.smooth.mul v.smooth,times u.value v.value,plus (times u.first v.value) (times u.value v.first),
    plus (plus (times u.second v.value)
      (times (times (show |(2:ℝ)| ≤ 2 by norm_num) u.first) v.first)) (times u.value v.second)⟩

theorem Bound.smul (u : Bound p t a b c) (z : ℝ) {w : ℝ} (h : |z| ≤ w) :
    Bound (p.smul z) t (w*a) (w*b) (w*c) :=
  ⟨u.smooth.smul z,times h u.value,times h u.first,times h u.second⟩

theorem constant (t z : ℝ) (i : 0 ≤ z) : Bound (const z) t z 0 0 :=
  ⟨⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩,(abs_of_nonneg i).le,abs_zero.le,abs_zero.le⟩

theorem oscillation (x : ℝ) (q : HasDerivAt l b t) (v : |b| ≤ r) (f : 0 ≤ l t) :
    Bound (swing x b l) t ((l t)^2/2*x^2) (r*(l t*x^2)) (r^2*x^2) := by
  have h : |b^2| ≤ r^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) v _
  exact ⟨(derivative x (l t)).affine q,drop_le _ _,times v (velocity x f),
    times h (acceleration _ _)⟩

theorem motion (x : ℝ) (q : HasDerivAt l b t) (v : |b| ≤ r) (f : 0 ≤ l t) :
    Bound (tangent x b l) t (l t*x^2) (r*x^2) (r^2*x^2*(l t*x^2)) := by
  have e (t : ℝ) : HasDerivAt (acc x) (-(x^2*vel x t)) t := by
    have k : HasDerivAt (fun z => x*z) x t := by simpa using (hasDerivAt_id' t).const_mul x
    convert k.cos.const_mul (x^2) using 1
    · rfl
    · unfold vel;ring
  have p : Jet (vel x) (acc x) (fun z => -(x^2*vel x z)) (l t) :=
    ⟨(derivative x _).2,e _⟩
  have h : |b^2| ≤ r^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) v _
  refine ⟨?_,velocity x f,times v (acceleration _ _),?_⟩
  · have z := p.affine q
    unfold Smooth tangent
    dsimp only
    simp only [mul_neg,← mul_assoc] at z
    exact z
  · simp only [tangent,abs_neg]
    exact times (times h (abs_of_nonneg (sq_nonneg _)).le) (velocity x f)

end Dipolar.JumpCurve
