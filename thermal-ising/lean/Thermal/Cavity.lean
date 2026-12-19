module

public import Thermal.WholeHull

/-!
# Peeling filled holes one at a time

After fixing the other holes we inject the possible contents of
the next hole into a finite system with a prescribed energy. The
system can depend on everything that has been fixed. Its partition
sum is the only bound used in the induction.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace Thermal.Cavity

structure Table (Ω : Type*) where
  states : Finset Ω
  score : Ω → ℝ

variable {Ω Γ J : Type*}

def mass (S : Finset Γ) (z : Γ → ℝ) := ∑ g ∈ S, exp (z g)

def logSum (L : Table Ω) := log (mass L.states L.score)

def embeds (A : Finset Γ) (z : Γ → ℝ) (L : Table Ω) (q : ℝ) :=
  ∃ f : Γ → Ω, Set.InjOn f A ∧ (∀ g ∈ A, f g ∈ L.states) ∧
    ∀ g ∈ A, z g ≤ q + L.score (f g)

variable {A : Finset Γ} {z : Γ → ℝ} {L : Table Ω} {q : ℝ}

theorem positive (z : Γ → ℝ) (b : A.Nonempty) : 0 < mass A z :=
  sum_pos (fun _ _ => exp_pos _) b

theorem recover (p : L.states.Nonempty) : exp (logSum L) = mass L.states L.score :=
  exp_log (positive _ p)

theorem upper (h : embeds A z L q) : mass A z ≤ exp (q + logSum L) := by
  classical
  obtain ⟨f,i,a,s⟩ := h
  rw [exp_add]
  by_cases p : L.states.Nonempty
  · rw [recover p]
    have k : A.image f ⊆ L.states := by
      intro b e
      obtain ⟨g,c,rfl⟩ := mem_image.mp e
      exact a g c
    unfold mass
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg k (f := fun x => exp (L.score x))
        (fun _ _ _ => (exp_pos _).le)) (exp_pos _).le)
    rw [sum_image i,mul_sum]
    exact sum_le_sum fun g m => by rw [← exp_add]; exact exp_le_exp.mpr (s g m)
  have e : A = ∅ := eq_empty_iff_forall_notMem.mpr
    fun g b => p ⟨f g,a g b⟩
  rw [e,mass,sum_empty]
  positivity

theorem compare (t : L.states.Nonempty) (k : Table Γ)
    (h : embeds L.states L.score k q) : logSum L ≤ q + logSum k :=
  exp_le_exp.mp (by rw [recover t]; exact upper h)

variable [DecidableEq Γ]

def peel (R : J → Table Ω → Prop) (z : Γ → ℝ) (g : Γ) :
    List J → Finset Γ → Prop
  | [], S => S ⊆ {g}
  | j :: l, S => ∃ (π : Γ → Γ),
      (∀ x ∈ S.image π, ∃ U, R j U ∧
        embeds (S.filter fun a => π a = x) z U (z x)) ∧
      peel R z g l (S.image π)

theorem integrate {R : J → Table Ω → Prop} {g : Γ} {l : List J}
    {p : J → ℝ} (u : ∀ j ∈ l, ∀ U, R j U → logSum U ≤ p j)
    (v : peel R z g l A) : mass A z ≤ exp (z g + (l.map p).sum) := by
  induction l generalizing A with
  | nil =>
    simpa [mass] using (sum_le_sum_of_subset_of_nonneg
      (show A ⊆ {g} by simpa [peel] using v) (f := fun x => exp (z x))
      (fun _ _ _ => (exp_pos _).le))
  | cons j l ih =>
    rw [peel] at v
    obtain ⟨π,w,a⟩ := v
    have m : ∀ x ∈ A, π x ∈ A.image π := fun _ b => mem_image_of_mem π b
    have e := ih (fun k b => u k (List.mem_cons_of_mem _ b)) a
    simp only [List.map_cons,List.sum_cons]
    rw [show z g + (p j + (l.map p).sum) = (z g + (l.map p).sum) + p j by ring,exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e (exp_pos _).le)
    rw [mass,← sum_fiberwise_of_maps_to m,mass,sum_mul]
    apply sum_le_sum
    intro x b
    obtain ⟨U,t,d⟩ := w x b
    rw [← exp_add]
    exact (upper d).trans (exp_le_exp.mpr
      (add_le_add (le_refl _) (u j List.mem_cons_self U t)))

end Thermal.Cavity
