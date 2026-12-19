module

public import Lattice.BoxSeries

/-!
# Three averages preserve constants and give a finite Fourier profile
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
namespace Lattice.BoxSmooth

variable {d : Type*} [Fintype d] {S : Finset (Grid d)}
    {w : Grid d → ℝ} {F : UnitAddTorus d → ℂ} {H : ℕ} {A B : ℝ}

def average (H : ℕ) (w : Grid d → ℝ) (i : Grid d) :=
  ((H:ℝ)^Fintype.card d)⁻¹ * ∑ j ∈ block d H, w (i-j)

def smooth (H : ℕ) (w : Grid d → ℝ) := average H (average H (average H w))

def wave (H : ℕ) (F : UnitAddTorus d → ℂ) (t : UnitAddTorus d) :=
  (multiplier H t)^3 * F t

def cover (S : Finset (Grid d)) (H : ℕ) := S + block d H + block d H + block d H

theorem constant (hp : 0 < H) (i : Grid d) (a : ℝ) :
    average H (fun _ => a) i = a := by
  rw [average,Finset.sum_const,BoxSeries.card,nsmul_eq_mul,Nat.cast_pow,
    inv_mul_cancel_left₀ (by positivity)]

theorem mono {v : Grid d → ℝ} (H : ℕ) {i : Grid d}
    (h : ∀ j ∈ block d H, w (i-j) ≤ v (i-j)) : average H w i ≤ average H v i :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

theorem range (hp : 0 < H) (h : ∀ i, w i ∈ Icc A B) (i : Grid d) :
    average H w i ∈ Icc A B := by
  constructor
  · exact (constant hp i A).symm.le.trans
      (mono (w:=fun _ => A) (v:=w) H (fun j _ => (h _).1))
  · exact (mono (w:=w) (v:=fun _ => B) H (i:=i) (fun j _ => (h _).2)).trans
      (constant hp i B).le

theorem range_smooth (hp : 0 < H) (h : ∀ i, w i ∈ Icc A B) (i : Grid d) :
    smooth H w i ∈ Icc A B := range hp (range hp (range hp h)) i

theorem fixed (hp : 0 < H) (i : Grid d) (a : ℝ)
    (h : ∀ k, ‖i-k‖ ≤ 3*(H:ℝ) → w k = a) : smooth H w i = a := by
  have step (v : Grid d → ℝ) (m : Grid d) (u : ∀ j ∈ block d H, v (m-j)=a) :
      average H v m = a := by
    refine Eq.trans ?_ (constant hp m a)
    rw [average,average]
    exact congrArg _ (Finset.sum_congr rfl u)
  refine step _ _ (fun j hj => step _ _ (fun k hk => step _ _ (fun l hl => h _ ?_)))
  rw [show i-(i-j-k-l)=j+k+l by abel]
  refine (norm_add_le (j+k) l).trans ?_
  linarith [norm_add_le j k,BoxSeries.radius hj,BoxSeries.radius hk,BoxSeries.radius hl]

theorem support (f : On S w F) (H : ℕ) (i : Grid d) (e : i ∉ S+block d H) :
    average H w i = 0 := by
  rw [average,Finset.sum_eq_zero,mul_zero]
  exact fun j hj => f.support _ (fun k => e (by
    simpa only [sub_add_cancel] using Finset.add_mem_add k hj))

theorem translate (f : On S w F) {j : Grid d} (hj : j ∈ block d H) (t : UnitAddTorus d) :
    (∑ i ∈ S+block d H, (w (i-j):ℂ) * mFourier (-i) t) = mFourier (-j) t * F t := by
  have h : S.image (fun k => k+j) ⊆ S+block d H := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.add_mem_add hk hj
  rw [← Finset.sum_subset h]
  · rw [Finset.sum_image (by exact (add_left_injective j).injOn),f.wave,poly,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [add_sub_cancel_right,neg_add,mFourier_add]
    ring
  · intro i _ e
    have z : i-j ∉ S := fun u => e (Finset.mem_image.mpr ⟨i-j,u,sub_add_cancel _ _⟩)
    rw [f.support _ z,Complex.ofReal_zero,zero_mul]

theorem average_on (f : On S w F) (H : ℕ) :
    On (S+block d H) (average H w) (fun t => multiplier H t * F t) := by
  refine ⟨support f H,?_⟩
  funext t
  simp only [poly,average,Complex.ofReal_mul, Complex.ofReal_inv,Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_sum,mul_assoc,Finset.sum_mul,
    ← Finset.mul_sum]
  rw [Finset.sum_comm,multiplier,mul_assoc,Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun j hj => (translate f hj t).symm)

theorem smooth_on (f : On S w F) (H : ℕ) :
    On (cover S H) (smooth H w) (wave H F) := by
  have b := average_on (average_on (average_on f H) H) H
  rw [show wave H F = (fun t => multiplier H t * (multiplier H t * (multiplier H t * F t))) by
    funext t; unfold wave;ring]
  exact b

#print axioms fixed
#print axioms smooth_on

end Lattice.BoxSmooth
