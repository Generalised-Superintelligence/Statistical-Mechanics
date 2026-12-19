module

public import Lattice.WaveLift

/-!
# Uniform transverse separation near a regular energy level
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus
open scoped Classical ContDiff Lattice.Angular
open Lattice.Angular (wrap)
open Lattice.WaveMoments (Mixed)
open Lattice.WaveThermal (Profile)
open Lattice.LevelChart (lift)
open Lattice.WaveLift (short project wrap_add wrap_sub)
open Lattice.LevelBand (Periodic)
namespace Lattice.WaveCone

variable {d : Type*} [Fintype d] {g : UnitAddTorus d → ℝ} {ρ τ : ℝ}

structure Transverse (g : UnitAddTorus d → ℝ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  radius : ρ ≤ 1/2
  local_line : ∀ x, |g x| ≤ ρ → ∃ u : d → ℝ, ‖u‖ = 1 ∧
    ∀ (y : UnitAddTorus d) (t : ℝ), ‖x-y‖ ≤ ρ → |t| ≤ ρ →
      ρ*|t| ≤ |g (y+wrap (t • u))-g y|

theorem floor_bound {f : (d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    (reg : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ |f x|+‖fderiv ℝ f x‖ := by
  let e := fun x => |f x|+‖fderiv ℝ f x‖
  have ce : Continuous e :=
    hf.continuous.abs.add (hf.continuous_fderiv (by simp)).norm
  have z : (0 : d → ℝ) ∈ LevelTaylor.cube := fun i _ => by simp
  obtain ⟨x,_,m⟩ := LevelTaylor.cube_compact.exists_isMinOn ⟨0,z⟩ ce.continuousOn
  refine ⟨e x,?_,fun y => ?_⟩
  · unfold e
    by_cases h : f x=0
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (norm_pos_iff.mpr (reg x h))
    exact add_pos_of_pos_of_nonneg (abs_pos.mpr h) (norm_nonneg _)
  · obtain ⟨w,u,n,rfl⟩ := LevelTaylor.representative y
    rw [hp,LevelTaylor.periodic_fderiv hp]
    exact m u

theorem exists_line (hf : ContDiff ℝ ∞ (lift g))
    (reg : ∀ x, lift g x = 0 → fderiv ℝ (lift g) x ≠ 0) :
    ∃ ρ, Transverse g ρ := by
  obtain ⟨c,cp,b⟩ := floor_bound hf (LevelChart.periodic g) reg
  obtain ⟨C,hc,_,taylor,_⟩ := LevelTaylor.estimates hf (LevelChart.periodic g)
  have pC : 0 < C := by linarith
  let ρ := min (1/2) (c/(8*C))
  have pρ : 0 < ρ := by unfold ρ;positivity
  have w : 8*C*ρ ≤ c := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 8*C)).mp (min_le_right _ _)
  have s : ρ ≤ c/8 := by nlinarith
  refine ⟨ρ,pρ,min_le_left _ _,fun x hx => ?_⟩
  let f := lift g
  let a := short x
  let D := fderiv ℝ f a
  have hd : c/2 < ‖D‖ := by
    have m : c ≤ |g x|+‖D‖ := by
      have q := b a
      rw [show lift g a = g x by simp [a,lift,project]] at q
      exact q
    linarith
  obtain ⟨u,hu,du⟩ : ∃ u, ‖u‖=1 ∧ c/2 < ‖D u‖ := by
    by_contra! h
    exact hd.not_ge (ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) h)
  refine ⟨u,hu,fun y t e v => ?_⟩
  let z := a-short (x-y)
  have zy : wrap z = y := by unfold z a;rw [wrap_sub,project,project,sub_sub_cancel]
  have ez : ‖z-a‖ ≤ ρ := by
    rw [show z-a = -short (x-y) by unfold z;abel,norm_neg]
    exact (WaveLift.size _).trans e
  have hu' : ‖t • u‖ = |t| := by rw [norm_smul,Real.norm_eq_abs,hu,mul_one]
  have q : |g (y+wrap (t • u))-(g y+D (t • u))| ≤ C*|t| * (‖z-a‖+|t|) := by
    have j := taylor z a (t • u)
    rw [hu',show lift g (z+t • u) = g (y+wrap (t • u)) by
          simp only [lift,Function.comp_apply,wrap_add,zy],
      show lift g z = g y by simp only [lift,Function.comp_apply,zy]] at j
    exact j
  have l : C*|t| * (‖z-a‖+|t|) ≤ c/4*|t| := by
    calc
      _ ≤ C*|t| * (ρ+ρ) := by gcongr
      _ = (8*C*ρ)/4*|t| := by ring
      _ ≤ _ := by gcongr
  have h : c/2*|t| ≤ |D (t • u)| := by
    rw [map_smul,smul_eq_mul,abs_mul,mul_comm]
    rw [Real.norm_eq_abs] at du
    exact mul_le_mul_of_nonneg_left du.le (abs_nonneg _)
  have j := abs_sub_abs_le_abs_sub (D (t • u)) (g (y+wrap (t • u))-g y)
  rw [abs_sub_comm (D (t • u)), sub_sub] at j
  linarith [mul_le_mul_of_nonneg_right s (abs_nonneg t),
    mul_nonneg cp.le (abs_nonneg t)]

#print axioms exists_line

def near (g : UnitAddTorus d → ℝ) (x y : UnitAddTorus d) (ρ τ : ℝ) :=
  ‖x-y‖ ≤ ρ ∧ |g x-g y| ≤ τ

def span (ρ τ : ℝ) (N : ℕ) := (N:ℝ)*(3*τ/ρ)

/-- The translations depend on the base point x, but not on the integration
variable y or the profile in the spatial cutoff. -/
theorem pack (h : Transverse g ρ) (hτ : 0 < τ) (N : ℕ) (hs : span ρ τ N ≤ ρ)
    (x : UnitAddTorus d) (hx : |g x| ≤ ρ) :
    ∃ v : ℕ → UnitAddTorus d, (∀ j < N, ‖v j‖ ≤ span ρ τ N) ∧
      ∀ (y : UnitAddTorus d) (i j : ℕ), i < N → j < N →
        near g x (y+v i) ρ τ → near g x (y+v j) ρ τ → i = j := by
  obtain ⟨u,hu,b⟩ := h.local_line x hx
  let s := 3*τ/ρ
  have hp := h.pos
  have ps : 0 < s := by unfold s;positivity
  let t := fun j : ℕ => (j:ℝ)*s
  have pn (j : ℕ) : 0 ≤ t j := mul_nonneg (Nat.cast_nonneg _) ps.le
  have du (j : ℕ) (e : j < N) : t j ≤ span ρ τ N :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e.le) ps.le
  let v := fun j => wrap (t j • u)
  refine ⟨v,fun j e => ?_,fun y i j a c ai aj => ?_⟩
  · have t' : ‖t j • u‖ ≤ span ρ τ N := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pn j),hu,mul_one]
      exact du j e
    exact (WaveLift.small ((t'.trans hs).trans h.radius)).trans t'
  · have q : |t i - t j| ≤ ρ :=
      abs_le.mpr ⟨by linarith [pn i,du j c],by linarith [pn j,du i a]⟩
    have r := b (y+v j) (t i - t j) aj.1 q
    have e : y+v j+wrap ((t i - t j) • u) = y+v i := by
      rw [sub_smul,wrap_sub];unfold v;abel
    rw [e] at r
    have l : |g (y+v i)-g (y+v j)| ≤ 2*τ := by
      have m := abs_le.mp ai.2
      have n := abs_le.mp aj.2
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    by_contra ne
    have z : 1 ≤ |(i:ℝ)-j| := by
      rcases lt_or_gt_of_ne ne with w|w
      · have z : (i:ℝ)+1 ≤ j := by exact_mod_cast w
        exact le_trans (by linarith) (neg_le_abs _)
      · have z : (j:ℝ)+1 ≤ i := by exact_mod_cast w
        exact le_trans (by linarith) (le_abs_self _)
    have lower : s ≤ |t i-t j| := by
      unfold t
      rw [← sub_mul,abs_mul,abs_of_pos ps]
      exact le_mul_of_one_le_left ps.le z
    have k := (mul_le_mul_of_nonneg_left lower hp.le).trans (r.trans l)
    rw [show ρ*s=3*τ by unfold s;field_simp] at k
    linarith

#print axioms pack

end Lattice.WaveCone
