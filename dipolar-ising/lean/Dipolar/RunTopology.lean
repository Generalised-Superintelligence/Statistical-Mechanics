module

public import Dipolar.SwitchKernel
public import Dipolar.CheckerBound

/-!
# Continuity of the price assigned to a run

An infinite run has length label zero. The label is discontinuous there,
but its energy is continuous because the energy at finite length tends
to the value assigned to zero. This permits a compactness argument on
all spin configurations, including nonrecurrent ones.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Set Topology
open Dipolar.WallShift Dipolar.WallAverage Dipolar.SpinEnergy
open Dipolar.Stationary Dipolar.AxialSum

namespace Dipolar.RunTopology

variable {Ω : Type*} [TopologicalSpace Ω] {T : Ω → Ω} {W : Set Ω}

theorem piece (t : Continuous T) (w : IsClopen W) (n : ℕ) :
    IsClopen (returnPiece T W n) := by
  have e : returnPiece T W n = (W ∩ (T^[n+1]) ⁻¹' W) ∩
      ⋂ j ∈ Finset.range n, ((T^[j+1]) ⁻¹' W)ᶜ := by
    ext x
    simp [returnPiece,and_assoc]
    exact fun h _ _ => h
  rw [e]
  exact (w.inter (w.preimage (t.iterate _))).inter
    (isClopen_biInter_finset fun j _ => (w.preimage (t.iterate _)).compl)

theorem event (t : Continuous T) (w : IsClopen W) (H : ℕ) :
    IsClopen (WallSwitch.event T W H) :=
  isClopen_biUnion_finset fun i _ => (piece t w i).inter
    ((piece t w i).preimage (t.iterate _)).compl

theorem levels {S : Ω → Ω} (t : Continuous T) (s : Continuous S)
    (u : LeftInverse S T) (v : LeftInverse T S) (w : IsClopen W) (n : ℕ) :
    IsClopen (runSites T W n) := by
  apply isClopen_iUnion_of_finite
  intro j
  have e : T^[j.val] '' returnPiece T W n = (S^[j.val]) ⁻¹' returnPiece T W n := by
    ext x
    constructor
    · rintro ⟨y,g,rfl⟩
      rw [mem_preimage,u.iterate _ y]
      exact g
    · exact fun g => ⟨_,g,v.iterate _ _⟩
  rw [e]
  exact (piece t w n).preimage (s.iterate _)

omit [TopologicalSpace Ω] in
theorem read (t : Injective T) (x : Ω) (n : ℕ) :
    siteLength T W x = n+1 ↔ x ∈ runSites T W n := by
  classical
  refine ⟨?_,siteLength_on_runSites t⟩
  intro h
  unfold siteLength at h
  split at h
  · rename_i e
    exact (show Nat.find e = n by omega) ▸ Nat.find_spec e
  · omega

theorem extend (t : Injective T) (l : ∀ n, IsClopen (runSites T W n))
    {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 (f 0))) :
    Continuous (fun x => f (siteLength T W x)) := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr ?_
  intro ε e
  by_cases b : siteLength T W x = 0
  · obtain ⟨N,p⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h ε e)
    have z : ∀ᶠ y in 𝓝 x, ∀ n ∈ Finset.range N, y ∉ runSites T W n := by
      refine (Finset.range N).eventually_all.mpr fun n _ =>
        (l n).compl.isOpen.eventually_mem ?_
      exact fun u => (Nat.succ_ne_zero n) ((read t x n).mpr u |>.symm.trans b)
    filter_upwards [z] with y g
    rw [b]
    cases r : siteLength T W y with
    | zero => simpa only [dist_self] using e
    | succ n =>
      have d : N ≤ n+1 := by
        by_contra k
        exact g n (Finset.mem_range.mpr (by omega)) ((read t y n).mp r)
      exact p _ d
  · obtain ⟨n,r⟩ := Nat.exists_eq_succ_of_ne_zero b
    filter_upwards [(l n).isOpen.eventually_mem ((read t _ _).mp r)] with y p
    rw [r,(read t y n).mpr p,dist_self]
    exact e

theorem walls (v : Bool) : IsClopen (SpinEnergy.wall (shift (along v 1)) bit) := by
  have b : Continuous bit := continuous_apply 0
  exact (isClopen_discrete {p : Bool × Bool | p.1 ≠ p.2}).preimage
    (b.prodMk (b.comp (Corners.continuous_shift _)))

@[fun_prop] theorem continuous_value (J : ℝ) (v : Bool) : Continuous (LineGain.localValue J v) := by
  let R := shift (along v 1)
  have g : Continuous R.symm := by
    rw [show R.symm = shift (-(along v 1)) from (shift_neg _).symm]
    exact Corners.continuous_shift _
  have l := levels (Corners.continuous_shift (along v 1)) g R.symm_apply_apply
    R.apply_symm_apply (walls v)
  have t : Tendsto (LineGain.value J) atTop (𝓝 (LineGain.value J 0)) := by
    rw [LineGain.origin]
    unfold LineGain.value
    simpa only [mul_zero] using (SiteEnergy.vanishes true J).const_mul 2
  exact (extend R.injective l t).comp g

@[fun_prop] theorem continuous_price (J : ℝ) (h : ℕ) : Continuous (CheckerBound.price J h) := by
  unfold CheckerBound.price
  fun_prop

end Dipolar.RunTopology
