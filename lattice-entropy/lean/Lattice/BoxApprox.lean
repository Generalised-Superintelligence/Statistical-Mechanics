module

public import Lattice.BoxQuiet

/-!
# A finite approximation for both interior and exterior profiles
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp ENNReal
open Lattice.Symbol Lattice.CropBox
open Lattice.WarmCut (Operator)
open Lattice.LatticeFourier (Torus Space op toTorus point)
open Lattice.HilbertToll (Bound)
open Continuum.FiniteKernel (Bounded pair energy)
open Lattice.WaveKernel (Represents)
open Lattice.SiteDiagonal (Acts)
open scoped Lattice.Angular
open Lattice.WavePacket (Plan)
open Lattice.WavePhase (phase slope)
open Lattice.WaveInteraction (err)
open Lattice.TiltAlgebra (bracket)
open Lattice.TiltTransfer (Orbit)
open scoped Lattice.WaveGenerator
open Lattice.WaveGenerator (kernel delta)
open Lattice.WaveAverage (int)
open Lattice.WaveMoments (mass size first second Mixed)
open Lattice.LevelCooling (tail tail_range)
open Lattice.FlowLogistic (p)
open Lattice.WaveThermal (Modulus step Profile)
open Lattice.WaveCone (Transverse near)
open scoped ContDiff
open Lattice.WaveDisjoint (residual envelope penalty)
open Lattice.WavePacket (On poly)
open scoped Pointwise
open Lattice.BoxSeries (block multiplier)
open Lattice.BoxSmooth (smooth wave cover)
open Lattice.PropagationSmooth (cube)
open Continuum.WavePrice (logWeight)
open Continuum.RealResolvent (price)
open Continuum.SquareFTC (unit)
open Lattice.TiltInputs (tag Separator Smoothed)
open Lattice.TiltProfile (Level logProfile)
open Lattice.WaveData (Cut Approx)
open Lattice.BoxProfiles (field)
open Lattice.BoxScreen (Gap screen width)
open Lattice.BoxQuiet (Stable Same)
namespace Lattice.BoxApprox

universe v
variable {d : Type v} [Fintype d] {S X Y Z : Finset (Grid d)}
    {w : Grid d → ℝ} {F : UnitAddTorus d → ℂ} {H r n R : ℕ} {z A C : ℝ}
variable {u t : ℝ} {E : Finset (Grid d)}

def make (hr : 1 ≤ r) (gap : Gap X Y r) (hp : 0 < H) (h : H ≤ r) (p : r ≤ R)
    (e : Stable X Y Z H R E) (hz : -1 < z) (hu : u ∈ unit) (ht : t ∈ unit) :
    Approx (screen hr gap) (logProfile X Y Z u t z) z where
  f := field H (26*R) (logProfile X Y Z u t z)
  u := field H (26*R) (tag X)
  v := field H (26*R) (tag Y)
  m := BoxQuiet.mask X Y Z H R
  θ := BoxQuiet.θ d R
  H := cover (cube d (26*R)) H
  E := E
  F := BoxProfiles.fourier H (26*R) (logProfile X Y Z u t z)
  U := BoxProfiles.fourier H (26*R) (tag X)
  V := BoxProfiles.fourier H (26*R) (tag Y)
  M := BoxProfiles.fourier H (20*R) (BoxQuiet.good X Y Z H)
  G := BoxProfiles.fourier R (12*R) (fun _ => 1)
  data := BoxQuiet.smoothed hp (h.trans p) hz hu ht _ _ _
  tilt := BoxProfiles.packet ..
  left := BoxProfiles.plan ..
  right := BoxProfiles.plan ..
  edge := by
    simp only [BoxQuiet.mask,sub_sub_cancel]
    exact BoxProfiles.plan ..
  far := BoxProfiles.plan ..
  range := BoxProfiles.in_unit (hr.trans p) (fun _ => by simp [unit]) _
  on := by
    intro i hi
    have y : i ∈ (screen hr gap).S := by
      by_contra a
      exact hi ((screen hr gap).packet.support i a)
    apply BoxQuiet.inner (hr.trans p)
    exact (BoxScreen.radius hr gap i y).trans (by gcongr)
  off := by
    intro i a b
    apply BoxQuiet.far_support
    by_contra! q
    exact b (BoxQuiet.off hp (h.trans p) e q a)

theorem radius (hr : 1 ≤ r) (gap : Gap X Y r) (hp : 0 < H) (h : H ≤ r) (p : r ≤ R)
    (e : Stable X Y Z H R E) (hz : -1 < z) (hu : u ∈ unit) (ht : t ∈ unit)
    (i : Grid d) (hi : i ∈ (make hr gap hp h p e hz hu ht).H) :
    ‖i‖ ≤ 29*(R:ℝ) := by
  have a := BoxProfiles.radius (n:=26*R) (H:=H) hi
  have c : (H:ℝ) ≤ R := by exact_mod_cast h.trans p
  push_cast at a
  linarith

def constant (d : Type v) [Fintype d] := 1024*(2048:ℝ)^Fintype.card d

theorem large (d : Type v) [Fintype d] : 1 ≤ constant d :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))

structure Rates (F : UnitAddTorus d → ℂ) (r H a : ℝ) : Prop where
  l2 : mass F ≤ constant d * r^Fintype.card d * a^2
  diff : second F ≤ constant d * r^Fintype.card d * a^2/H^2
  l1 : size F ≤ constant d * r^Fintype.card d * a/H^Fintype.card d
  first_le : first F ≤ constant d * r^Fintype.card d * a/H^Fintype.card d/H

theorem rates (hr : 1 ≤ r) (hp : 0 < H) (hn : n ≤ 26*r)
    (j : ℝ) (hj : 0 < j) (scale : j ≤ 32*(H:ℝ))
    (b : ∀ i, |w i| ≤ A) : Rates (BoxProfiles.fourier H n w) r j A := by
  have p : (1:ℝ) ≤ r := by exact_mod_cast hr
  have q : (n:ℝ) ≤ 26*r := by exact_mod_cast hn
  let m := Fintype.card d
  let V := (2*(n:ℝ)+1)^m
  let B := constant d * (r:ℝ)^m
  have a := (abs_nonneg _).trans (b 0)
  have e := BoxProfiles.moment hp b n
  have c : V * 32^m * 1024 ≤ B := by
    unfold V B constant
    rw [← mul_pow,mul_comm _ 1024,mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith : (2*(n:ℝ)+1)*32 ≤ 2048*r) _) (by norm_num)
  have v : 0 ≤ V := by unfold V;positivity
  have l : 1 ≤ (32:ℝ)^m := one_le_pow₀ (by norm_num)
  have t : V*1024 ≤ B := (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right v l) (by norm_num : (0:ℝ) ≤ 1024)).trans c
  have s : V≤B := by linarith
  have g : V*32^m*32 ≤ B := by linarith [show 0 ≤ V*32^m by positivity]
  have u : V*32^m ≤ B := by linarith [show 0 ≤ V*32^m by positivity]
  have hh : (0:ℝ) < H := by positivity
  refine ⟨e.mass_bound.trans (mul_le_mul_of_nonneg_right s (sq_nonneg _)),
    e.second_bound.trans ?_, e.size_bound.trans ?_, e.first_bound.trans ?_⟩
  · change V*A^2/(H:ℝ)^2 ≤ B*A^2/j^2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ V*A^2*(32*(H:ℝ))^2 := by gcongr
      _ = V*1024*A^2*(H:ℝ)^2 := by ring
      _ ≤ _ := by gcongr
  · change V*A/(H:ℝ)^m ≤ B*A/j^m
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ V*A*(32*(H:ℝ))^m := by gcongr
      _ = V*32^m*A*(H:ℝ)^m := by rw [mul_pow];ring
      _ ≤ _ := by gcongr
  · change V*A/(H:ℝ)^m/H ≤ B*A/j^m/j
    have eq (x y z : ℝ) : x/y/z=x/(y*z) := by ring
    rw [eq,eq,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ V*A*((32*(H:ℝ))^m*(32*H)) := by gcongr
      _ = V*32^m*32*A*((H:ℝ)^m*H) := by rw [mul_pow];ring
      _ ≤ _ := by gcongr

#print axioms make

end Lattice.BoxApprox
