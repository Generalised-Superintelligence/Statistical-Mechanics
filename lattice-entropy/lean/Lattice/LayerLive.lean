module

public import Lattice.LayerMove

/-!
# A partially occupied layer consists entirely of active roots
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.LocalRule (view)
open Lattice.RootBits Lattice.RootMix Lattice.RootMark Lattice.RootLayer
open Lattice.RootNormal (height)
attribute [local instance] Lattice.RootLimit.state_borel
open Lattice.Crystal Lattice.ConvexSample
open Lattice.RootNormal Lattice.RootPlane Lattice.RootSide
open Lattice.RootIdentity (Split)
open Lattice.LayerMove (move)
namespace Lattice.LayerLive

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}
variable {p : X → d → ℝ}

variable {L : ℕ → ℝ} {m : ℕ → d → ℤ} {g : Covector d} {c : ℝ}
    {u : ℕ → d → ℝ} {A : Set (d → ℤ)}

omit [Fintype d] in
theorem both {φ : (d → ℤ) →+ ℝ} (s : Split φ A) :
    (∃ i, φ i = 0 ∧ i ∈ A) ∧ (∃ j, φ j = 0 ∧ j ∉ A) := by
  obtain ⟨i,e,n⟩ := s
  by_cases t : 0 ∈ A
  · exact ⟨⟨0,map_zero _,t⟩,i,e,fun y => n (iff_of_true y t)⟩
  exact ⟨⟨i,e,Classical.byContradiction fun y => n (iff_of_false y t)⟩,0,map_zero _,t⟩

/-- The prescribed shift has norm at most one. If the height
of an offset is small compared with that of a unit step, moving one
step in each direction crosses the limiting plane. -/
theorem unstable (cut : Flat D L m g c)
    (r : Realized D L m u A) (s : Split (height g) A)
    {k h : d → ℤ} (nk : ‖latticeCast k‖ ≤ 1)
    (near : 3 * |height g h| < height g k) :
    ∀ᶠ n in atTop, ActiveTube.unstable (L n • D) (m n+h) := by
  obtain ⟨⟨i,ei,yi⟩,j,ej,nj⟩ := both s
  have hk : 0 < height g k := lt_of_le_of_lt (by positivity) near
  have lh := le_abs_self (height g h)
  have rh := neg_le_abs (height g h)
  let ε := height g k / 3
  have ep : 0 < ε := by unfold ε; positivity
  filter_upwards [cut h ε ep,signs cut r i ep,signs cut r j ep] with n t a b
  have left : ‖u n - latticeCast k‖ ≤ 3 := (norm_sub_le ..).trans (by linarith [r.1 n])
  have right : ‖u n + latticeCast k‖ ≤ 3 := (norm_add_le ..).trans (by linarith [r.1 n])
  refine ⟨_,_,left,right,(t _ left).1 ?_,(t _ right).2 ?_⟩
  · rw [map_sub,← eval g k]
    unfold ε at *
    linarith [a.1 yi]
  · rw [map_add,← eval g k]
    unfold ε at *
    linarith [b.2 nj]

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
theorem from_atoms {z : State X d} (cut : Flat D (fun n => (a n).L) m g c)
    (t : Tendsto (fun n => atom (a n) (m n) (u n)) atTop (𝓝 z))
    (s : Split (height g) (bits z.2.1)) {k h : d → ℤ} (nk : ‖latticeCast k‖ ≤ 1)
    (near : 3 * |height g h| < height g k) :
    z ∈ LayerMove.live h := by
  have r : Realized D (fun n => (a n).L) m (fun n => (a n).θ) (bits z.2.1) := by
    refine ⟨fun n => PlaneLimit.cell_norm (a n).cell,?_⟩
    intro i
    filter_upwards [t.eventually (read (P := fun z : State X d => z.2.1)
      (by fun_prop) z i)] with n hn
    rw [bit,← hn]
    simp only [atom,encode,decide_eq_true_eq,view,mem_ofPred_eq]
    exact sampled _ _ _ (a n).cell _
  obtain ⟨n,act,e⟩ := ((unstable cut r s nk near).and (t.eventually
    (read (P := fun z : State X d => z.2.2.2) (by fun_prop) z h))).exists
  change z.2.2.2 h = true
  rw [← e]
  simp only [atom,encode,decide_eq_true_eq,view,mem_ofPred_eq]
  exact ((a n).exactV _).mpr act

theorem all_near (l : Limit a p ν C) (f : RootNormal.Field D) :
    ∀ᵐ z ∂(ν : Measure (State X d)), Split (height (f.normal (p z.1))) (bits z.2.1) →
      ∀ k h : d → ℤ, ‖latticeCast k‖ ≤ 1 →
        3 * |height (f.normal (p z.1)) h| < height (f.normal (p z.1)) k → z ∈ LayerMove.live h := by
  filter_upwards [RootCluster.roots l.op l.weak] with z hz
  obtain ⟨k,m,u,hk,hm,_,t⟩ := hz
  have pos := subsequence l.toPositioned hk
  have b := center pos hm ((continuous_fst.tendsto z).comp t)
  have active := RootMark.live (a := a ∘ k) hm
  have reg := f.regular _ (boundary pos.grows active b)
  obtain ⟨r,c,hr,cut⟩ := plane reg pos.grows active b
  intro s i h ni near
  exact from_atoms (a := (a ∘ k) ∘ r) (u := u ∘ r) cut
    (t.comp hr.tendsto_atTop) s ni near

theorem all_tied (l : Limit a p ν C) (f : RootNormal.Field D) :
    ∀ᵐ z ∂(ν : Measure (State X d)), Split (height (f.normal (p z.1))) (bits z.2.1) →
      ∀ h, height (f.normal (p z.1)) h = 0 → z ∈ LayerMove.live h := by
  filter_upwards [all_near l f, RootCluster.roots l.op l.weak] with z a0 hz
  obtain ⟨k,m,u,hk,hm,_,t⟩ := hz
  have pos := subsequence l.toPositioned hk
  have b := center pos hm ((continuous_fst.tendsto z).comp t)
  have reg := f.regular _ (boundary pos.grows (RootMark.live (a := a ∘ k) hm) b)
  obtain ⟨i,ni,hp⟩ := positive_unit _ reg.1
  intro s h tie
  exact a0 s i h ni (by simpa only [tie,abs_zero,mul_zero] using hp)

#print axioms all_near
#print axioms all_tied

end Lattice.LayerLive
