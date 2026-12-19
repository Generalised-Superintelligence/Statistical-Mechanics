module

public import Continuum.RankOneLimit

/-!
# Simultaneous rank-one limits for a map and its adjoint
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace
open scoped Classical InnerProductSpace
open Continuum.Directions (Sphere)
open Continuum.LinearChange (dual)
namespace Continuum.RankOnePath

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {φ : Sphere E → ℝ} {u v : Sphere E} {ε : ℝ}

def perturb (u v : Sphere E) (t : ℝ) : E →ₗ[ℝ] E where
  toFun x := t • x + ⟪(u:E),x⟫_ℝ • (v:E)
  map_add' x y := by rw [inner_add_right,smul_add,add_smul]; abel
  map_smul' a x := by
    rw [RingHom.id_apply,real_inner_smul_right,smul_add,smul_smul,smul_smul,smul_smul,mul_comm a t]

theorem injective {t : ℝ} (i : t ≠ 0) (m : t+⟪(u:E),(v:E)⟫_ℝ ≠ 0) :
    Function.Injective (perturb u v t) := by
  rw [injective_iff_map_eq_zero]
  intro x h
  change t • x + ⟪(u:E),x⟫_ℝ • (v:E) = 0 at h
  have g := congrArg (fun y => ⟪(u:E),y⟫_ℝ) h
  simp only [inner_add_right,real_inner_smul_right,inner_zero_right] at g
  rw [mul_comm ⟪(u:E),x⟫_ℝ,← add_mul] at g
  have a := (mul_eq_zero.mp g).resolve_left m
  rw [a,zero_smul,add_zero] at h
  exact (smul_eq_zero.mp h).resolve_left i

variable [FiniteDimensional ℝ E]

def path (u v : Sphere E) (t : ℝ) : E ≃ₗ[ℝ] E :=
  if h : Function.Bijective (perturb u v t) then (LinearEquiv.ofBijective _ h).symm
  else LinearEquiv.refl ℝ E

theorem formula (u v : Sphere E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x : E,
      (path u v t).symm x = t • x + ⟪(u:E),x⟫_ℝ • (v:E) := by
  have w : ∀ᶠ t : ℝ in 𝓝[>] 0, t+⟪(u:E),(v:E)⟫_ℝ ≠ 0 := by
    by_cases a : ⟪(u:E),(v:E)⟫_ℝ = 0
    · filter_upwards [self_mem_nhdsWithin] with t j
      rw [a,add_zero]
      exact (show 0 < t from j).ne'
    have e : Tendsto (fun t : ℝ => t+⟪(u:E),(v:E)⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪(u:E),(v:E)⟫_ℝ) := by
      simpa using (tendsto_id.mono_right nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).add_const ⟪(u:E),(v:E)⟫_ℝ
    exact e.eventually (eventually_ne_nhds a)
  filter_upwards [w,self_mem_nhdsWithin] with t g i
  have j := injective (show 0 < t from i).ne' g
  have k : Function.Bijective (perturb u v t) := ⟨j,LinearMap.injective_iff_surjective.mp j⟩
  intro x
  rw [path,dite_eq_left k]
  rfl

theorem transpose (L : E ≃ₗ[ℝ] E) (x y : E) :
    ⟪(dual L).symm x,y⟫_ℝ = ⟪x,L.symm y⟫_ℝ := by
  obtain ⟨z,rfl⟩ := (dual L).surjective x
  rw [LinearEquiv.symm_apply_apply]
  change _ = ⟪LinearMap.adjoint L.toLinearMap z,L.symm y⟫_ℝ
  rw [LinearMap.adjoint_inner_left]
  simp

theorem dual_formula (u v : Sphere E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x : E,
      (dual (path u v t)).symm x = t • x + ⟪(v:E),x⟫_ℝ • (u:E) := by
  filter_upwards [formula u v] with t g
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [transpose,g,inner_add_right,inner_add_left,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_comm (v:E) x,mul_comm ⟪(u:E),y⟫_ℝ]

omit [FiniteDimensional ℝ E] in
theorem limit (u v : Sphere E) (L : ℝ → E ≃ₗ[ℝ] E)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x : E, (L t).symm x = t • x + ⟪(u:E),x⟫_ℝ • (v:E))
    (x : E) : Tendsto (fun t => (L t).symm x) (𝓝[>] (0:ℝ)) (𝓝 (⟪(u:E),x⟫_ℝ • (v:E))) := by
  have j : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have w := (j.smul_const x).add_const (⟪(u:E),x⟫_ℝ • (v:E))
  rw [zero_smul,zero_add] at w
  exact w.congr' (h.mono fun t i => (i x).symm)

end Continuum.RankOnePath
