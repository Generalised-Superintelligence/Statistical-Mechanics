module

public import Lattice.TiltGram
public import Lattice.SiteDiagonal

/-!
# Logarithmic weights on disjoint site sets
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp ENNReal
open Lattice.Symbol Lattice.CropBox
open Lattice.WarmCut (Operator cutPoint cutPoint_inner cutPoint_norm mask_rank_sum mask_adjoint)
open Lattice.SiteMask (Space mask mask_apply)
open Lattice.FlowSpatial (cut)
open Lattice.FlowHessian (frame current dressed)
open Lattice.LatticeFourier (Torus op toTorus)
open Continuum.CompressionPair (push pull)
open Lattice.TiltFrame (Data shift root image)
open Continuum.PencilBound (Effect)
open Continuum.ResolventPath (res)
open Continuum.RealResolvent (price)
open Continuum.WavePrice (logWeight)
open Continuum.SquareFTC (unit)
open NormedSpace (exp)
open Lattice.SiteDiagonal (Acts)
open Continuum.SeparableResponse (attenuation)
open Lattice.TiltGram (weights)
namespace Lattice.TiltProfile

universe v
variable {G : Type v} {A B : Operator G} {a b : G → ℝ} {K z : ℝ}
variable {d : Type v} [Fintype d] {s : UnitAddTorus d → ℝ}
    {X Y Z : Finset (Grid d)} {f : Operator (Grid d)} {u t : ℝ}

def Level (z : ℝ) (a : G → ℝ) := ∀ i, ∃ v ∈ unit, a i=logWeight z v

def profile (X Y Z : Finset G) (u t : ℝ) (i : G) : ℝ :=
  if i ∈ X then u else if i ∈ Y then t else if i ∈ Z then 1 else 0

def logProfile (X Y Z : Finset G) (u t z : ℝ) (i : G) :=
  logWeight z (profile X Y Z u t i)

theorem profile_unit (X Y Z : Finset G) (hu : u ∈ unit) (ht : t ∈ unit) (i : G) :
    profile X Y Z u t i ∈ unit := by
  unfold profile
  split
  · exact hu
  split
  · exact ht
  split <;> simp [Continuum.SquareFTC.unit]

theorem level (X Y Z : Finset G) (hu : u ∈ unit) (ht : t ∈ unit) (z : ℝ) :
    Level z (logProfile X Y Z u t z) :=
  fun i => ⟨_,profile_unit X Y Z hu ht i,rfl⟩

theorem level_bound (h : Level z a) (hz : -1 < z) (i : G) :
    |a i| ≤ Real.log (price z) := by
  obtain ⟨v,hv,e⟩ := h i
  rw [e]
  exact Continuum.WavePrice.log_bound hz hv

theorem exists_tilt (h : Level z a) (hz : -1 < z) : ∃ A, Acts A a :=
  SiteDiagonal.exists_op (Real.log_nonneg (by linarith [TiltResolve.pair hz])) (level_bound h hz)

theorem root_acts (w : Acts A a) :
    Acts (root A) (fun i => Real.exp (1/2*a i)) :=
  SiteDiagonal.exponential (SiteDiagonal.scale w (1/2))

theorem shift_acts (w : Acts A a) :
    Acts (shift A) (fun i => Real.exp (a i)-1) :=
  SiteDiagonal.sub (SiteDiagonal.exponential w) SiteDiagonal.unit

theorem shift_eq (ha : Acts A a) (hb : Acts B b) (hz : -1 < z) (u : ∀ i, b i ∈ unit)
    (e : ∀ i, a i = logWeight z (b i)) : shift A=z • B := by
  apply SiteDiagonal.eq (shift_acts ha) (SiteDiagonal.scale hb z)
  intro i
  rw [e,Continuum.WavePrice.logWeight,Real.exp_log (Continuum.SeparableResponse.positive hz (u i))]
  ring

omit [Fintype d] in
theorem weights_acts (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (u t : ℝ) : Acts (weights X Y Z u t) (profile X Y Z u t) := by
  have h := SiteDiagonal.add (SiteDiagonal.scale (SiteDiagonal.single X) u)
    (SiteDiagonal.add (SiteDiagonal.scale (SiteDiagonal.single Y) t) (SiteDiagonal.single Z))
  intro v i
  change (u • cut X+(t • cut Y+cut Z)) v i = _
  rw [h]
  by_cases x : i ∈ X
  · simp [profile,x,Finset.disjoint_left.mp xy x,Finset.disjoint_left.mp xz x]
  by_cases y : i ∈ Y
  · simp [profile,x,y,Finset.disjoint_left.mp yz y]
  simp [profile,x,y]

omit [Fintype d] in
theorem log_shift (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (hu : u ∈ unit) (ht : t ∈ unit) (hz : -1 < z) (w : Acts f (logProfile X Y Z u t z)) :
    shift f = z • weights X Y Z u t :=
  shift_eq w (weights_acts xy xz yz u t) hz (profile_unit X Y Z hu ht) (fun _ => rfl)

theorem data (hs : Occupation s) {a : Grid d → ℝ} (h : Level z a)
    (hz : -1 < z) (w : Acts f a) :
    Data (op hs) f (TiltResolve.solve (TiltGram.map hs) (shift f)) (price z) := by
  have lk := level_bound h hz
  choose b hb e using h
  obtain ⟨B,hB⟩ := SiteDiagonal.exists_op (a:=b) zero_le_one (fun i =>
    by rw [abs_of_nonneg (hb i).1];exact (hb i).2)
  have norm := SiteDiagonal.norm hB zero_le_one (fun i =>
    by rw [abs_of_nonneg (hb i).1];exact (hb i).2)
  have n := SiteDiagonal.norm w (Real.log_nonneg (by linarith [TiltResolve.pair hz]))
    lk
  rw [← TiltGram.base]
  exact TiltResolve.data (TiltGram.bounded hs) hz (SiteDiagonal.effect hB hb) norm
    (shift_eq w hB hz hb e) n

#print axioms data
#print axioms log_shift

end Lattice.TiltProfile
