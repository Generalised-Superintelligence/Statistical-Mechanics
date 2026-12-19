module

public import Lattice.SlabFaces
public import Lattice.SlabThin

/-!
# Local counts of lattice sites within reach of a sampled boundary
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical Pointwise InnerProductSpace ContDiff
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample
open Lattice.CropBox (Grid rect)
open Lattice.CropSecond
open Continuum.WidthOperator (Valid)
open Lattice.BoxCharge (area)
open Lattice.BoxQuiet (Same)
open Lattice.BoxScreen (Gap)
open Lattice.PropagationFaces
open Lattice.BoxBoth (Boundary)
open Lattice.Pattern (pattern)
open Lattice.SamplingPoly (FlatBoundary E)
open Continuum.GraphTube (pull tube Thin)
open Continuum.TubeCuts (affine)
open Lattice.CropTube (reach shift_bound physicalTube point_dist)
open Lattice.PropagationSmooth (cube)
open Lattice.SlabFaces (norm_cast from_area union_cost)
open Lattice.SlabThin (Uniform window)
namespace Lattice.SlabLocal

variable {d : Type*} [Fintype d] {r H : ℕ} {w : d → ℝ} {b : ℝ} {i : d}
  {X Y Z : Finset (Grid d)}
variable {D : Set (d → ℝ)} {L K : ℝ} {θ : d → ℝ}

theorem center {r : ℝ} (hr : 1 ≤ r) {x : Grid d} (u : ‖x‖ ≤ 13*r)
    {ψ : d → ℝ} (hp : ψ ∈ unitCell) :
    ‖TubeCounting.point r x ψ‖ ≤ 4*reach d := by
  have pos := zero_lt_one.trans_le hr
  have v : ‖latticeCast x + ψ‖ ≤ 5*(4*r) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_cast]
    linarith [ActiveTube.unit_bound ψ hp]
  have h := shift_bound (show 0 < 4*r by positivity) _ (0 : d → ℝ) v (by simp;positivity)
  rw [sub_zero] at h
  rw [TubeCounting.point,WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos]
  linarith

theorem cover {r h : ℝ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    {x : Grid d} (u : ‖x‖ ≤ 13*r) {ψ : d → ℝ} (hp : ψ ∈ unitCell)
    {s t : d → ℝ} (hs : ‖s‖ ≤ 5*h) (ht : ‖t‖ ≤ 5*h)
    (a : latticeCast x+s ∈ r • D) (b : latticeCast x+t ∉ r • D) :
    latticeCast x+ψ ∈ physicalTube D (4*reach d) (2*reach d*h/r) r := by
  have rp := zero_lt_one.trans_le hr
  have hp' := zero_lt_one.trans_le hh
  have inside := (TubeCounting.point_mem rp x s).mpr a
  have outside := fun m => b ((TubeCounting.point_mem rp x t).mp m)
  obtain ⟨_,z,hz,q⟩ := Continuum.TubeVariation.crossing inside outside le_rfl
    (point_dist rp hp' x t s ht hs)
  have hψ : ‖ψ‖ ≤ 5*h := (ActiveTube.unit_bound ψ hp).trans (by linarith)
  rw [physicalTube,mem_smul_set_iff_inv_smul_mem₀ rp.ne']
  change TubeCounting.point r x ψ ∈ tube (region D) (4*reach d) (2*reach d*h/r)
  refine ⟨center hr u hp,z,hz,?_⟩
  have a' := dist_triangle (TubeCounting.point r x ψ) (TubeCounting.point r x s) z
  have b' := point_dist rp hp' x ψ s hψ hs
  rw [mul_assoc,mul_div_assoc]
  linarith

def switches (A : Finset (Grid d)) (l : Grid d) (r H : ℕ) :=
  (cube d (13*r)).filter fun x =>
    ∃ y : Grid d, ‖x-y‖ ≤ 9*(H:ℝ) ∧ ¬(l+x ∈ A ↔ l+y ∈ A)

theorem count {A : Finset (Grid d)} {l : Grid d} (hr : 1 ≤ r) (hh : 0 < H)
    (model : ∀ x, l+x ∈ A ↔ latticeCast x ∈ (r:ℝ) • D)
    (thin : Thin (region D) (4*reach d) K) :
    ((switches A l r H).card:ℝ) ≤ (4*reach d*K)*H*area d r := by
  have a : (1:ℝ) ≤ r := by exact_mod_cast hr
  have p := zero_lt_one.trans_le a
  have t : (1:ℝ) ≤ 2*H := by exact_mod_cast (show 1 ≤ 2*H by omega)
  let T := physicalTube D (4*reach d) (2*reach d*(2*H)/r) r
  have hc : ((switches A l r H).card:ℝ) ≤ (volume T).toReal := by
    apply TubeCounting.card_le_volume T (CropTube.tube_measurable D _ _ p)
      (CropTube.tube_finite D _ _ p)
    intro x hx ψ hψ
    obtain ⟨hx',y,hy,diff⟩ := Finset.mem_filter.mp hx
    have u := BoxProfiles.inside.mp hx'
    push_cast at u
    have v : ‖latticeCast (y-x)‖ ≤ 5*(2*(H:ℝ)) := by
      rw [norm_cast,norm_sub_rev]
      linarith
    have z : ‖(0 : d → ℝ)‖ ≤ 5*(2*(H:ℝ)) := by rw [norm_zero];positivity
    rw [model,model] at diff
    by_cases e : latticeCast x ∈ (r:ℝ) • D
    · exact cover a t u hψ z v (by simpa using e) (by
        rw [← map_add,add_sub_cancel]
        exact fun h => diff (iff_of_true e h))
    · exact cover a t u hψ v z (by
        rw [← map_add,add_sub_cancel]
        by_contra h
        exact diff (iff_of_false e h)) (by simpa using e)
  apply from_area hr
  have b : 0 < areaInv d r := by unfold areaInv;positivity
  rw [abs_of_pos b]
  exact (mul_le_mul_of_nonneg_left hc b.le).trans
    ((CropTube.normalized_volume D thin a (zero_lt_one.trans_le t)).trans_eq (by ring))

#print axioms count

def Budget (bd : Bornology.IsBounded D) (C : ℝ) :=
  ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ r : ℕ, 1 ≤ r → ∀ H : ℕ, 0 < H →
    ∀ l : Grid d, ((switches (sites bd L θ) l r H).card:ℝ) ≤ C*H*area d r

theorem budget (bd : Bornology.IsBounded D) (s : Uniform (region D)) :
    ∃ C ≥ 0, Budget bd C := by
  obtain ⟨C,hC⟩ := s (4*reach d)
  have n := (hC 0 zero_lt_one).1
  refine ⟨4*reach d*C,by positivity [CropTube.reach_pos d],?_⟩
  intro L hL θ hθ r hr H hH l
  have p := zero_lt_one.trans_le hL
  have q : (0:ℝ) < r := by positivity
  apply count hr hH (SlabThin.sampling bd p q hθ l)
  rw [SlabThin.region_window]
  exact hC _ (div_pos q p)

theorem same_pattern {A : Finset (Grid d)} {l x y : Grid d}
    (sub : ∀ i ∈ X, ‖i‖ ≤ 4*(r:ℝ))
    (u : x ∉ switches A l r H) (v : ‖x-y‖ ≤ 9*(H:ℝ)) (e : x ∈ X ↔ y ∈ X) :
    x ∈ pattern X id A l ↔ y ∈ pattern X id A l := by
  simp only [pattern,Finset.mem_filter,id_eq,← e]
  by_cases a : x ∈ X
  · have hx : x ∈ cube d (13*r) := by
      apply BoxProfiles.inside.mpr
      push_cast
      linarith [sub _ a,Nat.cast_nonneg (α:=ℝ) r]
    have m : l+x ∈ A ↔ l+y ∈ A := by
      by_contra t
      exact u (Finset.mem_filter.mpr ⟨hx,y,v,t⟩)
    rw [m]
  · simp [a]

theorem both {C : ℝ} {bd : Bornology.IsBounded D} (n : 0 ≤ C) (c : Budget bd C)
    (p : 1 ≤ L) (q : θ ∈ unitCell) (hr : 1 ≤ r) (hw : Valid w) (i : d)
    (hb : 1 ≤ b) (ub : b ≤ 2) :
    Boundary (low w i b r) (high w i b r) (middle w i b r) r (27*coefficient d+C) ∧
    ∀ l : Grid d, Boundary (pattern (low w i b r) id (sites bd L θ) l)
      (pattern (high w i b r) id (sites bd L θ) l)
      (pattern (middle w i b r) id (sites bd L θ) l) r (27*coefficient d+C) := by
  have full := SlabFaces.boundary hr hw i hb ub
  constructor
  · intro H hH h
    obtain ⟨S,t,v⟩ := full H hH h
    refine ⟨S,t.trans ?_,v⟩
    apply mul_le_mul_of_nonneg_right _ (by unfold area; positivity)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right n) (by positivity)
  · intro l H hH h
    obtain ⟨S,t,v⟩ := full H hH h
    refine ⟨S ∪ switches (sites bd L θ) l r H,
      (union_cost t (c L p θ q r hr H hH l)).trans_eq (by ring),?_⟩
    intro x hx y hy
    simp only [Finset.mem_union,not_or] at hx
    obtain ⟨e,f,g⟩ := v x hx.1 y hy
    have k := SlabFaces.frame (r:=r) hw i ub
    exact ⟨same_pattern (fun j u => k j (low_subset w i b r u)) hx.2 hy e,
      same_pattern (fun j u => k j (high_subset w i b r u)) hx.2 hy f,
      same_pattern (fun j u => k j (middle_subset w i b r u)) hx.2 hy g⟩

#print axioms budget
#print axioms both

end Lattice.SlabLocal
