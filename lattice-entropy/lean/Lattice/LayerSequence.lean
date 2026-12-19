module

public import Lattice.LayerTransferPoissonDensity
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Sequence version of the layer test transfer

A free ultrafilter selects a limiting linear functional on the subspace
of tests for which its limits exist. The uniform derivative bound gives
bounded values on every absolutely continuous zero-boundary test, and
hence puts all such tests in that subspace. Extending the linear map to
all functions preserves the bound and every ordinary limit.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Lattice.LayerTransfer
namespace Lattice.LayerSequence

def convergenceSpace (F : ℕ → Functional) (U : Ultrafilter ℕ) : Submodule ℝ Test where
  carrier := {f | ∃ a : ℝ, Tendsto (fun n => F n f) (U : Filter ℕ) (𝓝 a)}
  zero_mem' := ⟨0,by simpa only [map_zero] using tendsto_const_nhds⟩
  add_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by simpa only [map_add] using ha.add hb⟩
  smul_mem' := by
    rintro c f ⟨a,h⟩
    exact ⟨c*a,by simpa only [map_smul,smul_eq_mul] using h.const_mul c⟩

def limitValue (F : ℕ → Functional) (U : Ultrafilter ℕ)
    (f : convergenceSpace F U) : ℝ := Classical.choose f.property

theorem limitValue_tendsto (F : ℕ → Functional) (U : Ultrafilter ℕ)
    (f : convergenceSpace F U) :
    Tendsto (fun n => F n f) (U : Filter ℕ) (𝓝 (limitValue F U f)) :=
  Classical.choose_spec f.property

def limitLinear (F : ℕ → Functional) (U : Ultrafilter ℕ) :
    convergenceSpace F U →ₗ[ℝ] ℝ where
  toFun := limitValue F U
  map_add' f g := by
    have h := (limitValue_tendsto F U f).add (limitValue_tendsto F U g)
    exact tendsto_nhds_unique (limitValue_tendsto F U (f+g))
      (by simpa only [Submodule.coe_add,map_add] using h)
  map_smul' c f := by
    have h := (limitValue_tendsto F U f).const_mul c
    exact tendsto_nhds_unique (limitValue_tendsto F U (c • f))
      (by simpa only [Submodule.coe_smul,map_smul,smul_eq_mul,RingHom.id_apply] using h)

theorem bounded_limit (U : Ultrafilter ℕ) {s : ℕ → ℝ} {B : ℝ}
    (h : ∀ n, |s n| ≤ B) :
    ∃ a : ℝ, Tendsto s (U : Filter ℕ) (𝓝 a) := by
  have p : (U.map s : Filter ℝ) ≤ 𝓟 (Icc (-B) B) := by
    rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
    exact Filter.Eventually.of_forall fun n => abs_le.mp (h n)
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map s) p
  rw [Ultrafilter.coe_map] at ha
  exact ⟨a,ha⟩

/-- A derivative-bounded limiting linear functional, agreeing with all
ordinary limits of the given sequence. -/
theorem exists_limit (F : ℕ → Functional) (C : ℝ)
    (db : ∀ n, DerivativeBound (F n) C) :
    ∃ L : Functional, DerivativeBound L C ∧
      ∀ (f : Test) (a : ℝ), Tendsto (fun n => F n f) atTop (𝓝 a) → L f = a := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have leU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨L,eqL⟩ := (limitLinear F U).exists_extend
  have agrees (f : Test) (a : ℝ)
      (h : Tendsto (fun n => F n f) (U : Filter ℕ) (𝓝 a)) : L f = a := by
    let x : convergenceSpace F U := ⟨f,⟨a,h⟩⟩
    have k := congrArg (fun g : convergenceSpace F U →ₗ[ℝ] ℝ => g x) eqL
    change L f = limitValue F U x at k
    exact k.trans (tendsto_nhds_unique (limitValue_tendsto F U x) h)
  refine ⟨L,fun f g z hg => ?_,fun f a h => agrees f a (h.mono_left leU)⟩
  let B := C*(∫ t in Ioc (0:ℝ) 1, |g t|)
  have p (n : ℕ) : |F n f| ≤ B := db n _ _ z hg
  obtain ⟨a,h⟩ := bounded_limit U p
  rw [agrees f a h]
  exact le_of_tendsto' h.abs p

def AtomLimits (F : ℕ → Functional) : Prop :=
  ∀ y u : ℝ, 0 < y →
    ∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun n => F n (PoissonTest.atom y u)) atTop (𝓝 r)

/-- Ordinary nonnegative limits on the Cauchy tests give positivity of
the selected functional on all nonnegative AC zero-boundary tests. -/
theorem exists_positive_limit (F : ℕ → Functional) (C : ℝ) (c : 0 ≤ C)
    (db : ∀ n, DerivativeBound (F n) C) (atoms : AtomLimits F) :
    ∃ L : Functional, DerivativeBound L C ∧ Positive L ∧
      ∀ (f : Test) (a : ℝ), Tendsto (fun n => F n f) atTop (𝓝 a) → L f = a := by
  obtain ⟨L,hL,h⟩ := exists_limit F C db
  have p : AtomPositive L := by
    intro y u yp
    obtain ⟨r,rp,t⟩ := atoms y u yp
    rw [h _ r t]
    exact rp
  exact ⟨L,hL,positive_of_atoms L c hL p,h⟩

/-- The limiting cost of a zero-boundary AC test dominating variance is
at least the limiting variance cost. -/
theorem lower (F : ℕ → Functional) (C : ℝ) (c : 0 ≤ C)
    (db : ∀ n, DerivativeBound (F n) C) (atoms : AtomLimits F)
    {f : Test} (h : AC f) (z : ZeroBoundary f)
    (dom : ∀ x ∈ Icc (0:ℝ) 1, variance x ≤ f x)
    {a b : ℝ} (ta : Tendsto (fun n => F n f) atTop (𝓝 a))
    (tb : Tendsto (fun n => F n variance) atTop (𝓝 b)) : b ≤ a := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨L,_,pos,A⟩ := exists_positive_limit F C c db atoms
  have zz : ZeroBoundary (f-variance) := by
    simp [ZeroBoundary,z.1,z.2,variance]
  have nn : Nonnegative (f-variance) := fun x hx => sub_nonneg.mpr (dom x hx)
  have t := pos (f-variance) ⟨_,hg.sub variance_primitive⟩ zz nn
  change 0 ≤ L (f-variance) at t
  rw [map_sub,A _ a ta,A _ b tb] at t
  exact sub_nonneg.mp t

/-- The multiplier of the limiting variance cost is uniform over the
entire sequence and the derivative bound. -/
theorem additive {f : Test} (h : AC f) (z : ZeroBoundary f)
    {ε : ℝ} (e : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (C : ℝ) (F : ℕ → Functional) (a b : ℝ),
      0 ≤ C → (∀ n, DerivativeBound (F n) C) → AtomLimits F →
      Tendsto (fun n => F n f) atTop (𝓝 a) →
      Tendsto (fun n => F n variance) atTop (𝓝 b) →
      |a| ≤ M*b+ε*C := by
  obtain ⟨M,m,H⟩ := additive_estimate h z e
  refine ⟨M,m,fun C F a b c db atoms ta tb => ?_⟩
  obtain ⟨L,hL,pos,A⟩ := exists_positive_limit F C c db atoms
  have t := H L C c hL pos
  rwa [A _ a ta,A _ b tb] at t

#print axioms exists_limit
#print axioms exists_positive_limit
#print axioms lower
#print axioms additive

end Lattice.LayerSequence
