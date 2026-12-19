module

public import Lattice.SamplingPolyRay

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology Metric InnerProductSpace
open scoped Classical InnerProductSpace Pointwise

namespace Lattice.SamplingPoly

variable {d : Type*} [Fintype d]

def twoSlabs (ν η : E d) (s q R t : ℝ) : Set (E d) :=
  closedBall 0 R ∩ {x | |⟪ν,x⟫_ℝ-s| ≤ t ∧ |⟪η,x⟫_ℝ-q| ≤ t}

theorem twoSlabs_measurable (ν η : E d) (s q R t : ℝ) :
    MeasurableSet (twoSlabs ν η s q R t) := by
  apply measurableSet_closedBall.inter
  exact (measurableSet_le (by fun_prop : Measurable fun x : E d => |⟪ν,x⟫_ℝ-s|)
    measurable_const).inter
      (measurableSet_le (by fun_prop : Measurable fun x : E d => |⟪η,x⟫_ℝ-q|)
        measurable_const)

theorem twoSlabs_finite (ν η : E d) (s q R t : ℝ) :
    volume (twoSlabs ν η s q R t) ≠ ⊤ :=
  measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne

private theorem orthogonal_pair {ν η : E d} (hν : ‖ν‖ = 1) (hη : ‖η‖ = 1)
    (h : ⟪ν,η⟫_ℝ = 0) : Orthonormal ℝ ((↑) : ({ν,η} : Set (E d)) → E d) := by
  rw [orthonormal_iff_ite]
  intro i j
  have mem (k : ({ν,η} : Set (E d))) : (k : E d) = ν ∨ (k : E d) = η :=
    Set.mem_insert_iff.mp k.property |>.imp_right Set.mem_singleton_iff.mp
  by_cases eq : i = j
  · subst j
    rw [ite_eq_left rfl,real_inner_self_eq_norm_sq]
    rcases mem i with eq|eq
    all_goals rw [eq]; simp [hν,hη]
  · rw [ite_eq_right eq]
    rcases mem i with eqi|eqi
    all_goals rcases mem j with eqj|eqj
    · exact False.elim (eq (Subtype.ext (eqi.trans eqj.symm)))
    · simpa only [eqi,eqj] using h
    · simpa only [eqi,eqj] using ((real_inner_comm ν η).trans h)
    · exact False.elim (eq (Subtype.ext (eqi.trans eqj.symm)))

set_option maxHeartbeats 1000000 in
private theorem orthogonal_slabs {ν η : E d} (hν : ‖ν‖ = 1) (hη : ‖η‖ = 1)
    (h : ⟪ν,η⟫_ℝ = 0) (s q R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t > 0, (volume (twoSlabs ν η s q R t)).toReal ≤ K*t^2 := by
  have hne : ν ≠ η := by
    intro eq
    rw [← eq,real_inner_self_eq_norm_sq,hν] at h
    norm_num at h
  obtain ⟨F,b,hF,hb⟩ := (orthogonal_pair hν hη h).exists_orthonormalBasis_extension
  let i : F := ⟨ν,hF (by simp)⟩
  let j : F := ⟨η,hF (by simp)⟩
  have hij : i ≠ j := fun e => hne (congrArg Subtype.val e)
  have hi : b i = ν := by rw [show b i = (i : E d) from congrFun hb i]
  have hj : b j = η := by rw [show b j = (j : E d) from congrFun hb j]
  let M := |R|+1
  have hM : 0 < M := by dsimp [M]; positivity
  let K : ℝ := 16 * ∏ _k ∈ (Finset.univ.erase i).erase j, 2*M
  refine ⟨K, by dsimp [K]; positivity,?_⟩
  intro t ht
  let a (k : F) := if k = i then s-2*t else if k = j then q-2*t else -M
  let c (k : F) := if k = i then s+2*t else if k = j then q+2*t else M
  let box := Set.pi Set.univ (fun k : F => Ico (a k) (c k))
  have hbox : MeasurableSet box := MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)
  let f := ((WithLp.ofLp : EuclideanSpace ℝ F → (F → ℝ)) ∘ b.measurableEquiv)
  have hpres : MeasurePreserving f volume volume :=
    (PiLp.volume_preserving_ofLp F).comp b.measurePreserving_measurableEquiv
  have hf (x : E d) (k : F) : f x k = ⟪b k,x⟫_ℝ :=
    b.repr_apply_apply x k
  have hvol : volume (f ⁻¹' box) = volume box := hpres.measure_preimage hbox.nullMeasurableSet
  have hboxvol : volume box = ∏ k : F, ENNReal.ofReal (c k-a k) := by
    dsimp [box]
    rw [Real.volume_pi_Ico]
    rfl
  have hfinite : volume (f ⁻¹' box) ≠ ⊤ := by
    rw [hvol,hboxvol]
    exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
  have hsubset : twoSlabs ν η s q R t ⊆ f ⁻¹' box := by
    intro x hx k _
    have hnorm : ‖x‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hx.1
    change f x k ∈ Ico (a k) (c k)
    rw [hf]
    by_cases hki : k = i
    · subst k
      simp [a,c,hi,mem_Ico]
      obtain ⟨h1,h2⟩ := abs_le.mp hx.2.1
      constructor <;> linarith
    · by_cases hkj : k = j
      · subst k
        simp [a,c,hij.symm,hj,mem_Ico]
        obtain ⟨h1,h2⟩ := abs_le.mp hx.2.2
        constructor <;> linarith
      · simp [a,c,hki,hkj,mem_Ico]
        have hinner := abs_real_inner_le_norm (b k) x
        rw [b.orthonormal.norm_eq_one k,one_mul] at hinner
        obtain ⟨h1,h2⟩ := abs_le.mp (hinner.trans hnorm)
        dsimp [M]
        constructor <;> linarith [le_abs_self R]
  apply (measureReal_mono hsubset hfinite).trans
  rw [MeasureTheory.measureReal_def,hvol,hboxvol,ENNReal.toReal_prod]
  have hab (k : F) : 0 ≤ c k-a k := by
    by_cases hk : k = i
    · simp [a,c,hk]; linarith
    · by_cases hk' : k = j
      · simp [a,c,hk',hij.symm]; linarith
      · simp [a,c,hk,hk']; linarith
  simp_rw [ENNReal.toReal_ofReal (hab _)]
  have prod1 := Finset.mul_prod_erase Finset.univ (fun k : F => c k-a k) (Finset.mem_univ i)
  have prod2 := Finset.mul_prod_erase (Finset.univ.erase i) (fun k : F => c k-a k)
    (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩)
  rw [← prod1, ← prod2]
  have hci : c i-a i = 4*t := by simp [c,a]; ring
  have hcj : c j-a j = 4*t := by simp [c,a,hij.symm]; ring
  rw [hci,hcj]
  have hprod : (∏ k ∈ (Finset.univ.erase i).erase j, (c k-a k)) =
      ∏ _k ∈ (Finset.univ.erase i).erase j, 2*M := by
    apply Finset.prod_congr rfl
    intro k hk
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkj := (Finset.mem_erase.mp hk).1
    simp [a,c,hki,hkj]
    ring
  rw [hprod]
  dsimp [K]
  ring_nf
  rfl

/-- The geometric hyperplane underlying an affine cut. -/
def hyperplane (f : E d × ℝ) : Set (E d) := {x | ⟪f.1,x⟫_ℝ = f.2}

set_option maxHeartbeats 1000000 in
/-- Intersecting equal-radius slabs about two distinct affine planes have
quadratically small volume in a fixed ball. Parallel planes are disjoint
for sufficiently small radii. -/
theorem distinct_slabs {ν η : E d} {s q : ℝ}
    (hν : ‖ν‖ = 1) (hη : ‖η‖ = 1)
    (distinct : hyperplane (ν,s) ≠ hyperplane (η,q)) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t > 0, (volume (twoSlabs ν η s q R t)).toReal ≤ K*t^2 := by
  let a := ⟪ν,η⟫_ℝ
  let v := η-a • ν
  have hv : ⟪ν,v⟫_ℝ = 0 := by
    dsimp [v,a]
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hν]
    ring
  have heq : η = v+a • ν := by dsimp [v]; abel
  by_cases hz : v = 0
  · have hpar : η = a • ν := by simpa [hz] using heq
    have ha : a ≠ 0 := by
      intro h
      rw [hpar,h,zero_smul,norm_zero] at hη
      norm_num at hη
    have hsq : q ≠ a*s := by
      intro h
      apply distinct
      ext x
      change (⟪ν,x⟫_ℝ = s) ↔ (⟪η,x⟫_ℝ = q)
      rw [hpar,real_inner_smul_left,h]
      exact ⟨congrArg (a * ·),mul_left_cancel₀ ha⟩
    let ε := |q-a*s| / (1+|a|)
    have hε : 0 < ε := by dsimp [ε]; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hsq)) (by positivity)
    have hzero (t : ℝ) (ht : t < ε) : twoSlabs ν η s q R t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h1 := hx.2.1
      have h2 := hx.2.2
      rw [hpar,real_inner_smul_left] at h2
      have h3 := abs_add_le (q-a*⟪ν,x⟫_ℝ) (a*(⟪ν,x⟫_ℝ-s))
      rw [show q-a*⟪ν,x⟫_ℝ+a*(⟪ν,x⟫_ℝ-s) = q-a*s by ring,abs_mul,
        abs_sub_comm q (a*⟪ν,x⟫_ℝ)] at h3
      have hup : |q-a*s| ≤ (1+|a|)*t := by
        linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg a)]
      have hlo := (lt_div_iff₀ (by positivity : 0 < 1+|a|)).mp ht
      nlinarith
    let K := volume.real (closedBall (0 : E d) R) / ε^2
    refine ⟨K,by dsimp [K]; positivity,?_⟩
    intro t ht
    by_cases hlt : t < ε
    · rw [hzero t hlt]
      simp
      exact mul_nonneg (by dsimp [K]; positivity) (sq_nonneg _)
    · have hsub := measureReal_mono (μ := volume)
        (show twoSlabs ν η s q R t ⊆ closedBall 0 R from inter_subset_left)
        measure_closedBall_lt_top.ne
      refine hsub.trans ?_
      dsimp [K]
      rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hε)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le (le_of_not_gt hlt) 2)
        measureReal_nonneg
  · let w := ‖v‖⁻¹ • v
    have hp := norm_pos_iff.mpr hz
    have hw : ‖w‖ = 1 := by
      rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
    have horth : ⟪ν,w⟫_ℝ = 0 := by
      dsimp [w]
      rw [real_inner_smul_right,hv,mul_zero]
    let M := max 1 ((1+|a|)/‖v‖)
    have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
    obtain ⟨K,hK,H⟩ := orthogonal_slabs hν hw horth s ((q-a*s)/‖v‖) R
    refine ⟨K*M^2,mul_nonneg hK (sq_nonneg _),?_⟩
    intro t ht
    have hsubset : twoSlabs ν η s q R t ⊆ twoSlabs ν w s ((q-a*s)/‖v‖) R (M*t) := by
      intro x hx
      refine ⟨hx.1,hx.2.1.trans ?_,?_⟩
      · exact (le_mul_of_one_le_left ht.le (le_max_left _ _))
      · have h1 := hx.2.1
        have h2 := hx.2.2
        have hdiff : ⟪v,x⟫_ℝ - (q-a*s) =
            (⟪η,x⟫_ℝ-q) + -(a*(⟪ν,x⟫_ℝ-s)) := by
          dsimp [v]
          rw [inner_sub_left,real_inner_smul_left]
          ring
        have hup := abs_add_le (⟪η,x⟫_ℝ-q) (-(a*(⟪ν,x⟫_ℝ-s)))
        rw [← hdiff,abs_neg,abs_mul] at hup
        have htotal : |⟪v,x⟫_ℝ-(q-a*s)| ≤ (1+|a|)*t := by
          linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg a)]
        change |⟪w,x⟫_ℝ-(q-a*s)/‖v‖| ≤ M*t
        rw [show ⟪w,x⟫_ℝ-(q-a*s)/‖v‖ = (⟪v,x⟫_ℝ-(q-a*s))/‖v‖ from by
          dsimp [w]; rw [real_inner_smul_left]; field_simp,
          abs_div,abs_of_pos hp]
        refine ((div_le_div_of_nonneg_right htotal hp.le).trans ?_)
        rw [show (1+|a|)*t/‖v‖ = ((1+|a|)/‖v‖)*t by ring]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le
    exact (measureReal_mono hsubset (twoSlabs_finite ν w s ((q-a*s)/‖v‖) R _)).trans
      ((H (M*t) (mul_pos hM ht)).trans_eq (by ring))

#print axioms distinct_slabs

end Lattice.SamplingPoly
