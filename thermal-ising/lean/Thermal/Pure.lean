module

public import Thermal.Concentration
public import Mathlib.Analysis.Convex.KreinMilman

/-!
# Extremal Gibbs laws

Embed a law into the product of the expectations of its continuous tests.
Minimizing a continuous test cuts out a compact face. An extreme point of
this face is pure in the entire Gibbs simplex. In particular, a single
site separating two Gibbs laws also separates two pure Gibbs laws.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open Thermal.Specification Thermal.Grid
namespace Thermal.Pure

variable {I : Type} [Countable I] [DecidableEq I] (P : Pair I) (β : ℝ)

abbrev Law (I : Type) := ProbabilityMeasure (Config I)
abbrev Test (I : Type) := C(Config I, ℝ)

def means (μ : Law I) (f : Test I) : ℝ := ∫ x, f x ∂(μ : Measure (Config I))

omit [DecidableEq I] in
theorem means_injective : Function.Injective (means (I := I)) := by
  intro μ ν eq
  have h : μ.toFiniteMeasure = ν.toFiniteMeasure := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    exact congrFun eq ⟨f,f.continuous⟩
  exact ProbabilityMeasure.toMeasure_injective (congrArg FiniteMeasure.toMeasure h)

omit [DecidableEq I] in
theorem continuous_means : Continuous (means (I := I)) :=
  continuous_pi fun f => continuous_mean f.continuous

theorem closed_gibbs : IsClosed {μ : Law I | IsGibbs P β μ} := by
  unfold IsGibbs
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun A => isClosed_iInter fun f => isClosed_iInter fun hf =>
    isClosed_eq (continuous_mean hf) (continuous_mean (continuous_resample P β A hf))

/-- Purity among all Gibbs laws, with equality of mixtures tested
against every continuous observable. No periodicity restriction. -/
def IsPure (μ : Law I) : Prop :=
  IsGibbs P β μ ∧ ∀ ν ρ : Law I, IsGibbs P β ν → IsGibbs P β ρ →
    ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
    (∀ f, a * means ν f + b * means ρ f = means μ f) → ν = μ ∧ ρ = μ

private theorem min_components {a b x y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (sum : a + b = 1) (hx : z ≤ x) (hy : z ≤ y) (mix : a*x + b*y = z) :
    x = z ∧ y = z := by
  have eq : a * (x - z) + b * (y - z) = 0 := by
    linarith only [mix,congrArg (fun r : ℝ => r*z) sum]
  have nn := mul_nonneg ha.le (sub_nonneg.mpr hx)
  have mm := mul_nonneg hb.le (sub_nonneg.mpr hy)
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp (show a*(x-z)=0 by linarith)).resolve_left ha.ne'),
    sub_eq_zero.mp ((mul_eq_zero.mp (show b*(y-z)=0 by linarith)).resolve_left hb.ne')⟩

theorem pure_minimizer (f : Test I) :
    ∃ μ : Law I, IsPure P β μ ∧ ∀ ν : Law I, IsGibbs P β ν → means μ f ≤ means ν f := by
  let S := {μ : Law I | IsGibbs P β μ}
  have cf : Continuous (fun μ : Law I => means μ f) := continuous_mean f.continuous
  obtain ⟨γ,hγ,m⟩ := (closed_gibbs P β).isCompact.exists_isMinOn
    (show S.Nonempty from exists_gibbs P β) cf.continuousOn
  let F := S ∩ {μ | means μ f = means γ f}
  have cp : IsCompact F := ((closed_gibbs P β).inter (isClosed_eq cf continuous_const)).isCompact
  have ne : F.Nonempty := ⟨γ,hγ,rfl⟩
  obtain ⟨z,⟨μ,hμ,rfl⟩,ext⟩ := (cp.image continuous_means).extremePoints_nonempty (ne.image means)
  have value : means μ f = means γ f := hμ.2
  refine ⟨μ,⟨hμ.1,?_⟩,fun ν hν => value.trans_le (m hν)⟩
  intro ν ρ hν hρ a b ha hb sum mix
  have eq := min_components ha hb sum (show means γ f ≤ means ν f from m hν)
    (show means γ f ≤ means ρ f from m hρ) ((mix f).trans value)
  have x : means ν ∈ means '' F := ⟨ν,⟨hν,eq.1⟩,rfl⟩
  have y : means ρ ∈ means '' F := ⟨ρ,⟨hρ,eq.2⟩,rfl⟩
  have e : a • means ν + b • means ρ = means μ := funext mix
  exact ⟨means_injective (ext x y ⟨a,b,ha,hb,sum,e⟩),
    means_injective (ext y x ⟨b,a,hb,ha,(add_comm b a).trans sum,(add_comm _ _).trans e⟩)⟩

theorem dipolar_pure (J β : ℝ) : ∃ μ : Law (Site 2), IsPure (dipolar J) β μ := by
  obtain ⟨μ,p,_⟩ := pure_minimizer (dipolar J) β 0
  exact ⟨μ,p⟩

/-- The selected site distinguishes two extremal laws. This argument
preserves the bound at that site, not a simultaneous bound at every site. -/
theorem separated_pure {q r : Config I} {ε δ : ℝ}
    (hq : Pinned P β q ε) (hr : Pinned P β r δ) (small : ε + δ < 1)
    {i : I} (diff : q i ≠ r i) :
    ∃ μ ν : Law I, IsPure P β μ ∧ IsPure P β ν ∧ μ ≠ ν ∧
      errorAt q i μ ≤ ε ∧ errorAt r i ν ≤ δ := by
  obtain ⟨m,gm,am⟩ := pinned_gibbs P β hq
  obtain ⟨n,gn,an⟩ := pinned_gibbs P β hr
  obtain ⟨μ,hμ,a⟩ := pure_minimizer P β ⟨mismatch q i,continuous_mismatch q i⟩
  obtain ⟨ν,hν,b⟩ := pure_minimizer P β ⟨mismatch r i,continuous_mismatch r i⟩
  have u : errorAt q i μ ≤ ε := (a m gm).trans (am i)
  have v : errorAt r i ν ≤ δ := (b n gn).trans (an i)
  refine ⟨μ,ν,hμ,hν,?_,u,v⟩
  rintro rfl
  exact (not_lt_of_ge (error_complement diff μ ▸ add_le_add u v : (1 : ℝ) ≤ ε + δ)) small

end Thermal.Pure
