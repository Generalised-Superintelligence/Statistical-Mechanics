module

public import Dipolar.SpectralDensity
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# A spectral measure for every stationary square-lattice correlation

The exact overlap of a box and a fixed translate removes the finite
window factor. Compactness gives a single probability measure working
simultaneously for all lattice displacements.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open Dipolar.PlaneKernel Dipolar.Torus Dipolar.SpectralDensity
namespace Dipolar.SpectralLaw

def interval (n : ℕ) := Finset.Icc (0:ℤ) (n:ℤ)
def box (n : ℕ) := interval n ×ˢ interval n

theorem point (n : ℕ) : (box n).Nonempty :=
  ⟨(0,0),by simp [box,interval]⟩

theorem counts (n : ℕ) (j : ℤ) :
    ((interval n).filter fun i => j+i ∈ interval n).card = n+1-j.natAbs := by
  have e : ((interval n).filter fun i => j+i ∈ interval n) =
      Finset.Icc (max 0 (-j)) (min n ((n:ℤ)-j)) := by
    ext i
    simp only [interval,Finset.mem_filter,Finset.mem_Icc]
    omega
  rw [e,Int.card_Icc]
  omega

theorem pairs_eq (n : ℕ) (a : Site) :
    pairs (box n) a = (n+1-a.1.natAbs) * (n+1-a.2.natAbs) := by
  have e : ((box n).filter fun i => a+i ∈ box n) =
      ((interval n).filter fun i => a.1+i ∈ interval n) ×ˢ
        ((interval n).filter fun i => a.2+i ∈ interval n) := by
    ext i
    simp only [box,Finset.mem_filter,Finset.mem_product,Prod.fst_add,Prod.snd_add]
    tauto
  rw [pairs,e,Finset.card_product,counts,counts]

theorem size (n : ℕ) : (box n).card = (n+1)*(n+1) := by
  rw [box,Finset.card_product,interval,Int.card_Icc]
  simp

theorem fraction (k : ℕ) :
    Tendsto (fun n : ℕ => ((n+1-k:ℕ):ℝ) / (n+1:ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have s := (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds
    (x := (k:ℝ))).div_atTop h)
  rw [sub_zero] at s
  refine s.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [Nat.cast_sub (by omega : k ≤ n+1),Nat.cast_add,Nat.cast_one,sub_div,
    div_self (by positivity)]

theorem limit (C : Site → ℝ) (a : Site) :
    Tendsto (fun n => ((pairs (box n) a:ℝ) / (box n).card) * C a)
      atTop (𝓝 (C a)) := by
  have s := ((fraction a.1.natAbs).mul (fraction a.2.natAbs)).mul_const (C a)
  simpa only [one_mul,pairs_eq,size,Nat.cast_mul,Nat.cast_add,Nat.cast_one,div_mul_div_comm]
    using s

def Represents (C : Site → ℝ) (ν : ProbabilityMeasure Space) : Prop :=
  ∀ a, (∫ t, mode a t ∂(ν : Measure Space)) = C a

theorem exists_law {C : Site → ℝ} (c : Correlation C) :
    ∃ ν, Represents C ν := by
  let P := fun n : ℕ => law c (point n)
  obtain ⟨ν,_,φ,up,hφ⟩ := isCompact_univ.tendsto_subseq (x := P) (fun _ => mem_univ _)
  refine ⟨ν,fun a => ?_⟩
  let f := BoundedContinuousFunction.mkOfCompact
    (⟨mode a,Torus.continuous a⟩ : C(Space,ℝ))
  have u := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ f
  refine tendsto_nhds_unique u ?_
  change Tendsto (fun n => ∫ t, mode a t ∂(law c (point (φ n)) : Measure Space)) _ _
  simp_rw [law_moment]
  exact (limit C a).comp up.tendsto_atTop

end Dipolar.SpectralLaw
