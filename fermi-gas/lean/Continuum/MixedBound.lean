module

public import Continuum.MixedSupport

/-!
# A mixed difference estimate uniform in a translating spatial mask
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace Metric
open scoped Classical Pointwise ENNReal NNReal
open Continuum.Band (Window move)
open Continuum.GraphWindow (Smooth)
open Continuum.GraphTube (Thin tube)
open Continuum.WindowVariation (Variation)
open Continuum.MixedWindow (Cuts mixed combined)
open Continuum.UniformMixed (Gap)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Rectangles (cell box)
open Continuum.WindowSlice (slice crop cut)
open Continuum.BoxAverage (sample reduced localTerm)
open Continuum.WidthOperator (Valid applyAll)
open Continuum.WidthChange (second Curvature)
open Function (update)
open Continuum.BoxEstimator (estimate probe)
open Continuum.AxisSlab (outer slab first last middle)
open Continuum.MixedSlice (remainder density)
namespace Continuum.MixedBound

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

variable {Z W : Window E} {z : E} {N M T K : ℝ} {n : ℕ}

variable {R S L η : ℝ}

def Control (α : ℝ) (W Γ : Window E) (M : ℝ) (n : ℕ) (η K : ℝ) :=
  ∀ {X Y Z : Window E} {r : ℝ}, Cuts W X Y Z → Variation X M → Variation Y M →
    Variation Z M → Gap X Y 1 → 1 ≤ r →
    |remainder α (scale Γ r) X Y Z| ≤ K*r^n*r^(-η)

theorem control (p : 0 < α) (w : Variation W N) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) (M : ℝ) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧ Control α W Γ M n η K := by
  have _ : Nontrivial E := Module.finrank_pos_iff.mp (by rw [d];omega)
  obtain ⟨η,K,y,k,g⟩ := GraphAtlas.mixed_entropy h d w M zero_lt_one p
  refine ⟨η,K,y,k,?_⟩
  intro X Y Z r a b c e f i
  have j := g a b c e f i
  have v := zero_lt_one.trans_le i
  have q : (r^n)⁻¹ * remainder α (scale Γ r) X Y Z =
      (r^n)⁻¹ * mixed X Y Z (scale Γ r) (Renyi.entropy α) -
        (r^n)⁻¹ * mixed X Y Z (scale Γ r) VarianceResolvent.variance *
          (Real.pi^2/6*(1+α⁻¹)) := by
    simp only [remainder,MixedSlice.diff,TraceExcess.value,TraceExcess.excess,TraceExcess.weight,
      mixed,Pi.add_apply,Pi.sub_apply]
    ring
  rw [← q,abs_mul,abs_of_pos (by positivity : 0 < (r^n)⁻¹),inv_mul_le_iff₀ (by positivity)] at j
  exact j.trans_eq (by ring)

theorem variation (b : W.region ⊆ closedBall (0:E) R)
    (v : Thin X.region R M) (x : X.region ⊆ W.region)
    (u : Thin (GraphTube.pull D.region z t) R N) :
    Variation X (2*(M+N)) ∧ Variation (slice D X z t) (2*(M+N)) := by
  have k := x.trans b
  exact ⟨fun y => (TubeVariation.variation v k y).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right u.1) (by norm_num)) (norm_nonneg _)),
    TubeVariation.variation (TubeCuts.inter v u) (inter_subset_left.trans k)⟩

theorem point (c : Control α W Γ (2*(M+N)) n η K) (k : 0 ≤ K)
    (b : W.region ⊆ closedBall (0:E) R) (u : Thin (GraphTube.pull D.region z t) R N)
    (h : Cuts W X Y Z) (x : Thin X.region R M) (y : Thin Y.region R M) (e : Thin Z.region R M)
    (g : Gap X Y 1) (l : 1 ≤ L*t) :
    |density α D (scale Γ L) X Y Z t z| ≤ 2*(K*(L*t)^n*(L*t)^(-η)) := by
  obtain ⟨a,a'⟩ := variation b x (fun _ i => h.inside (Or.inl (Or.inl i))) u
  obtain ⟨f,f'⟩ := variation b y (fun _ i => h.inside (Or.inl (Or.inr i))) u
  obtain ⟨j,j'⟩ := variation b e (fun _ i => h.inside (Or.inr i)) u
  have r : scale (scale Γ L) t = scale Γ (L*t) := by
    apply Rectangles.ext
    intro v
    change v ∈ t • L • Γ.region ↔ v ∈ (L*t) • Γ.region
    rw [smul_smul,mul_comm]
  rw [MixedSlice.identity,r,two_mul]
  refine (abs_sub _ _).trans (add_le_add
    (c (MixedSlice.restrict h) a' f' j' (MixedSlice.gap g) l) ?_)
  by_cases m : z ∈ D.region
  · rw [indicator_of_mem m]
    exact c h a f j g l
  rw [indicator_of_notMem m,abs_zero]
  have p := zero_lt_one.trans_le l
  positivity

theorem uniform (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) (B : ℝ → ℝ) (b : ∀ R, Thin W.region R (B R)) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧ ∀ {X Y Z : Window E} {t L : ℝ}, Cuts W X Y Z →
      Gap X Y 1 → (∀ R, Thin X.region R (B R)) → (∀ R, Thin Y.region R (B R)) →
      (∀ R, Thin Z.region R (B R)) → 0 < t → 1 ≤ L*t →
      |MixedSlice.diff (fun Q => reduced α D (scale Γ L) Q t) X Y Z| ≤
        K * t * (L*t)^n * (L*t)^(-η) := by
  obtain ⟨S,u,f⟩ := GrowingMask.radius W
  obtain ⟨R,r,m⟩ := GrowingMask.radius D
  obtain ⟨A,v⟩ := TubeVariation.smooth s
  obtain ⟨N,w⟩ := GraphTube.uniform D.bounded s S
  obtain ⟨H,c⟩ := GraphTube.thin D.bounded s (R+(2*R)*S)
  have i : W.region ⊆ closedBall (0:E) S := by
    intro x j
    rw [mem_closedBall,dist_zero_right]
    exact f x j
  obtain ⟨η,K,a,k,g⟩ := control p (TubeVariation.variation (b S) i) h d (2*(B S+N))
  have j := c.1
  refine ⟨η,2*K*H*S,a,by positivity,?_⟩
  intro X Y Z t L l q x y z e o
  let P := tube D.region (R+(2*R)*S) (t*S)
  let F := density α D (scale Γ L) X Y Z t
  have sub : Function.support F ⊆ P := MixedSupport.support p e r u l q f m
  have eq : (∫ y in P, F y) = ∫ y, F y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ j => by
      by_contra i
      exact j (sub i))
  have bound (y' : E) (_ : y' ∈ P) : ‖F y'‖ ≤ 2*(K*(L*t)^n*(L*t)^(-η)) := by
    rw [Real.norm_eq_abs]
    exact point g k i (w y' e) l (x S) (y S) (z S) q o
  rw [← (MixedSlice.integrate p e v (scale Γ L) X Y Z).2,← eq,← Real.norm_eq_abs]
  have a' := zero_lt_one.trans_le o
  refine (norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr
    (GraphTube.finite D.region _ _)) bound).trans ?_
  exact (mul_le_mul_of_nonneg_left (c.2 (t*S) (by positivity)) (by positivity :
    0 ≤ 2*(K*(L*t)^n*(L*t)^(-η)))).trans_eq (by ring)

end Continuum.MixedBound
