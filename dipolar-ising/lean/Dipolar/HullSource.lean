module

public import Dipolar.HullSurface
public import Dipolar.CollarMean
public import Thermal.DomainField

/-!
# Surface pressure from the antiperiodic cancellation

The zero-source mean is estimated by a finite comparison. The only
norms of the incoming field used are a uniform bound and a bound on
its square sum. The latter follows from a half moment of the tail.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.RegionShift
open Dipolar.CollarMean Dipolar.HullSurface Dipolar.TiledSquare
open Thermal Thermal.Hulls Thermal.HullGas Thermal.HullBounds Thermal.HullTests
open Thermal.HullScore Thermal.HullCut
namespace Dipolar.HullSource

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
variable {G : Model Site Γ} {D Q : Finset Site}
variable {valid : Finset Site → (Γ → ℝ) → Prop}
variable {η B M W : ℝ} {n : ℕ} {X Y : Site → Γ → ℝ}

structure Neutral (G : Model Site Γ) (valid : Finset Site → (Γ → ℝ) → Prop)
    (Q : Finset Site) (X Y : Site → Γ → ℝ) (n : ℕ) : Prop where
  field : localTest G X
  spin : localTest G Y
  average : ∀ U ⊆ Q, ∀ x ∈ U, avg G U 0 (X x) =
    (∑ i ∈ SpectralLaw.box n, avg G U 0 (Y (x+i))) / area n
  symmetry : ∀ U ⊆ Q, ∃ a, ∀ i ∈ SpectralLaw.box n,
    valid (translate U (motion n a i)) 0 ∧
    ∀ x, avg G (translate U (motion n a i)) 0 (Y (x+partner n a i)) = -avg G U 0 (Y (x+i))

structure Admissible (G : Model Site Γ) (valid : Finset Site → (Γ → ℝ) → Prop)
    (U : Finset Site) (X : Site → Γ → ℝ) (s : Site → ℝ) (M W : ℝ) : Prop where
  bounded : ∀ i ∈ U, |s i| ≤ M
  square : ∑ i ∈ U, (s i)^2 ≤ W * perimeter U
  path : ∀ t ∈ Set.Ioo (0:ℝ) 1, valid U (shift 0 (HullTilt.input U s X) t)

def rate (n : ℕ) (η M W : ℝ) := (4*n*M + 3*W)*η

theorem positive (n : ℕ) (e : 0 ≤ η) (m : 0 ≤ M) (w : 0 ≤ W) : 0 ≤ rate n η M W := by
  unfold rate
  positivity

theorem means (u : Dilute G valid η B) (v : valid Q 0) (a : Neutral G valid Q X Y n)
    (d : D ⊆ Q) :
    ∑ x ∈ D, |avg G D 0 (X x)| ≤ 4*n*η*perimeter D := by
  obtain ⟨p,e⟩ := a.symmetry D d
  refine le_trans ?_ (cell u (u.restrict v d) a.spin D n p (fun i b => (e i b).1)
    (fun i b => (e i b).2))
  exact le_of_eq (sum_congr rfl fun i b => by rw [a.average _ d _ b])

theorem estimate (u : Dilute G valid η B) (v : valid Q 0) (a : Neutral G valid Q X Y n)
    (m : 0 ≤ M) (w : 0 ≤ W) (d : D ⊆ Q)
    {s : Site → ℝ} (b : Admissible G valid D X s M W)
    {k : Γ → ℝ} (match_on : DomainField.agrees G D k (HullTilt.input D s X)) :
    log (Z G D 0) - log (Z G D k) ≤ rate n η M W * perimeter D ∧
    avg G D k k ≤ 2*rate n η M W * perimeter D := by
  have e := (HullTilt.small G D 0 s X b.bounded).trans
    (mul_le_mul_of_nonneg_left (means u v a d) m)
  have f : HullTilt.cost D s η ≤ 3*η*(W*perimeter D) :=
    mul_le_mul_of_nonneg_left b.square (mul_nonneg (by norm_num) u.rare)
  have g := (HullTilt.partition u a.field b.path).1
  have h := HullTilt.gain u a.field b.path
  have z : shift 0 (HullTilt.input D s X) 1 = HullTilt.input D s X := by
    ext; simp [shift]
  rw [z] at g h
  rw [DomainField.partition match_on,DomainField.gain match_on]
  have p := mul_nonneg (mul_nonneg u.rare w) (Nat.cast_nonneg (α := ℝ) (perimeter D))
  have r := mul_nonneg (positive n u.rare m w) (Nat.cast_nonneg (α := ℝ) (perimeter D))
  unfold rate at *
  exact ⟨by linarith only [(abs_le.mp e).1,g,p],by linarith only [(abs_le.mp e).2,f,h,r]⟩

def Exterior (G : Model Site Γ) (valid : Finset Site → (Γ → ℝ) → Prop)
    (Q : Finset Site) (X : Site → Γ → ℝ) (M W : ℝ) :=
  ∀ D ⊆ Q, ∀ A, G.legal Q A → ∃ s, Admissible G valid (hole G D A) X s M W ∧
    DomainField.agrees G (hole G D A) (influence G (outer G D A)) (HullTilt.input (hole G D A) s X)

theorem source (u : Dilute G valid η B) (v : valid Q 0) (a : Neutral G valid Q X Y n)
    (m : 0 ≤ M) (w : 0 ≤ W) (h : Exterior G valid Q X M W) :
    Source G Q (rate n η M W) := by
  intro D d A l
  obtain ⟨s,b,e⟩ := h D d A l
  exact estimate u v a m w ((HullCut.subset ..).trans d) b e

end Dipolar.HullSource
