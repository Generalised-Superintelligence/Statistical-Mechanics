module

public import Lattice.EntropyComparison
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# A common subsequence for all local insertion costs
-/

@[expose] public section
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Classical Pointwise
open Lattice.LocalRule Lattice.SiteChange
open Lattice.Crystal Lattice.ConvexSample Lattice.SamplingFloor Lattice.Rescale
open Lattice.Atoms (region)
open Continuum.GraphWindow (Smooth)
open Lattice.ShiftTrace
namespace Lattice.RuleCompact

/-- A uniformly Lipschitz family of observables depending on a separable
parameter has a common pointwise convergent subsequence. The original
indices need not themselves form a metric space. -/
theorem extract {I Y : Type*} [MetricSpace Y] [SecondCountableTopology Y]
    (p : I → Y) (s : ℕ → I → ℝ) (B : I → ℝ)
    (b : ∀ n i, |s n i| ≤ B i) {C : ℝ} (c : 0 ≤ C)
    (h : ∀ n i j, |s n i - s n j| ≤ C * dist (p i) (p j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ r, Tendsto (fun n => s (φ n) i) atTop (𝓝 r) := by
  cases isEmpty_or_nonempty I with
  | inl z => exact ⟨id,strictMono_id,fun i => isEmptyElim i⟩
  | inr z =>
    let _ : Nonempty (Set.range p) := z.map (Set.rangeFactorization p)
    obtain ⟨a,ha⟩ := exists_dense_seq (Set.range p)
    choose u hu using fun n => (a n).property
    let V := fun n => Icc (-(B (u n))) (B (u n))
    have compact : IsCompact (Set.pi Set.univ V) := isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨r,_,φ,hφ,t⟩ := compact.isSeqCompact (x:=fun n j => s n (u j))
      (fun n j _ => abs_le.mp (b n _))
    refine ⟨φ,hφ,fun i => ?_⟩
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε e
    have pos : 0 < 3*(1+C) := by linarith
    obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp ha (Set.rangeFactorization p i)
      (ε/(3*(1+C))) (div_pos e pos)
    have d : dist (p i) (p (u j)) < ε/(3*(1+C)) := by
      rw [hu]
      exact hj
    have g (n : ℕ) : |s n i - s n (u j)| < ε/3 := by
      refine (h n i (u j)).trans_lt ?_
      linarith [(lt_div_iff₀ pos).mp d,dist_nonneg (x:=p i) (y:=p (u j))]
    have rj : CauchySeq (fun n => s (φ n) (u j)) :=
      (tendsto_pi_nhds.mp t j).cauchySeq
    obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp rj (ε/3) (by positivity)
    refine ⟨k, fun a ha b hb => ?_⟩
    have v := hk a ha b hb
    rw [Real.dist_eq,abs_lt] at v ⊢
    constructor <;> linarith [abs_lt.mp (g (φ a)),abs_lt.mp (g (φ b))]

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

abbrev Test (G : Type*) [AddCommGroup G] [DecidableEq G] := Σ q : Finset G → ℝ, Rule q

def kernel (q : Test G) : C((G → Bool),ℝ) where
  toFun b := q.2.γ {x | b x = true}
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro b
    rw [ContinuousAt,Metric.tendsto_nhds]
    intro ε p
    obtain ⟨N,u⟩ := q.2.stable (ε/2) (by positivity)
    have near : ∀ᶠ a in 𝓝 b, ∀ x ∈ N, a x = b x := by
      apply (eventually_all_finset _).mpr
      intro x _
      have t := (continuous_apply x (A := fun _ : G => Bool)).tendsto b
      rwa [nhds_discrete Bool,tendsto_pure] at t
    filter_upwards [near] with a ha
    rw [Real.dist_eq]
    exact (u _ _ (fun x hx => by simp only [mem_ofPred_eq,ha x hx])).trans_lt (by linarith)

theorem change_bound (p q : Test G) (A : Finset G) (x : G) (hx : x ∉ A) :
    |cost (fun B => p.1 B - q.1 B) A x| ≤ dist (kernel p) (kernel q) := by
  have eq : cost (fun B => p.1 B - q.1 B) A x = cost p.1 A x - cost q.1 A x := by
    simp only [cost]; ring
  rw [eq,p.2.finite _ _ hx,q.2.finite _ _ hx,← Real.dist_eq]
  let b : G → Bool := fun y => decide (y ∈ view x A)
  have e : view x A = {y | b y = true} := by ext; simp [b]
  rw [e]
  exact ContinuousMap.dist_apply_le_dist (f:=kernel p) (g:=kernel q) b

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}

theorem estimate (op : IsOpen D) (bd : Bornology.IsBounded D)
    {L : ℝ} (p : 1 ≤ L) {θ : d → ℝ} (ht : θ ∈ unitCell)
    {V : Finset (d → ℤ)} (v : ∀ x, x ∈ V ↔ ActiveTube.unstable (L • D) x)
    {C K : ℝ} (cap : areaInv d L * (V.card:ℝ) ≤ C) (k : 0 ≤ K)
    {q : Finset (d → ℤ) → ℝ}
    (h : ∀ A x, x ∉ A → |cost q A x| ≤ K) :
    |error q bd L θ| ≤ C * K := by
  apply against_mean q _ (sites_integrable op bd (zero_lt_one.trans_le p) q)
  intro t ht'
  have a := SiteChange.bound (w:=fun _ => K) (q:=q)
    (fun _ _ A _ b => h A _ b) (fun _ => k) Finset.subset_union_left
    Finset.subset_union_right (changes_on (bnd:=bd) v ht ht')
  rw [Finset.sum_const,nsmul_eq_mul] at a
  have r : 0 ≤ areaInv d L := by unfold areaInv; positivity [zero_lt_one.trans_le p]
  rw [abs_mul,abs_of_nonneg r]
  exact (mul_le_mul_of_nonneg_left a r).trans (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right cap k)

/-- The same subsequence works for every statistic admitting a bounded
insertion cost continuous in the local pattern. The choice of statistic
takes place after the subsequence has been fixed. -/
theorem common (op : IsOpen D) (bd : Bornology.IsBounded D) (sm : Smooth (region D))
    {L : ℕ → ℝ} (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ (q : Finset (d → ℤ) → ℝ), Rule q →
        ∃ r, Tendsto (fun n => error q bd (L (φ n)) (θ (φ n))) atTop (𝓝 r) := by
  obtain ⟨C,c,u⟩ := ActiveTube.common_exact D bd sm
  let s := fun (n : ℕ) (p : Test (d → ℤ)) => error p.1 bd (L n) (θ n)
  have b (n : ℕ) (p : Test (d → ℤ)) : |s n p| ≤ C * p.2.K := by
    obtain ⟨V,_,cap,_,_,_,v⟩ := u _ (size n)
    apply estimate op bd (size n) (ht n) v cap p.2.k0
    exact fun _ _ h => p.2.bounded h
  have h (n : ℕ) (p q : Test (d → ℤ)) :
      |s n p - s n q| ≤ C * dist (kernel p) (kernel q) := by
    obtain ⟨V,_,cap,_,_,_,v⟩ := u _ (size n)
    unfold s
    rw [← EntropyComparison.error_sub op bd (zero_lt_one.trans_le (size n))]
    exact estimate op bd (size n) (ht n) v cap dist_nonneg (change_bound p q)
  obtain ⟨φ,hφ,t⟩ := extract kernel s (fun p => C * p.2.K) b c h
  exact ⟨φ,hφ,fun q r => t ⟨q,r⟩⟩

#print axioms common

end Lattice.RuleCompact
