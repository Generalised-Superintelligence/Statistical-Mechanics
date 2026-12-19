module

public import Dipolar.MeshError

/-!
# The pointwise estimates used by the two mesh comparisons

Only real derivatives are needed. In particular the open end of the
positive mesh never requires differentiation at zero.
-/

@[expose] public section
noncomputable section
open Set

namespace Dipolar.TaylorControl

def Jet (f g h : ℝ → ℝ) (x : ℝ) :=
  HasDerivAt f (g x) x ∧ HasDerivAt g (h x) x

variable {f g h u v w : ℝ → ℝ} {x y a L : ℝ} {S : Set ℝ}

theorem Jet.add (p : Jet f g h x) (q : Jet u v w x) :
    Jet (fun t => f t + u t) (fun t => g t + v t) (fun t => h t + w t) x :=
  ⟨p.1.add q.1,p.2.add q.2⟩

theorem Jet.sub (p : Jet f g h x) (q : Jet u v w x) :
    Jet (fun t => f t - u t) (fun t => g t - v t) (fun t => h t - w t) x :=
  ⟨p.1.sub q.1,p.2.sub q.2⟩

theorem Jet.mul (p : Jet f g h x) (q : Jet u v w x) :
    Jet (fun t => f t * u t) (fun t => g t * u t + f t * v t)
      (fun t => h t * u t + 2*g t * v t + f t * w t) x := by
  refine ⟨p.1.mul q.1,?_⟩
  convert (p.2.mul q.1).add (p.1.mul q.2) using 1
  ring

theorem Jet.scale (p : Jet f g h x) (a : ℝ) :
    Jet (fun t => a*f t) (fun t => a*g t) (fun t => a*h t) x :=
  ⟨p.1.const_mul _,p.2.const_mul _⟩

theorem Jet.affine (p : Jet f g h (u x)) (q : HasDerivAt u a x) :
    Jet (fun t => f (u t)) (fun t => a*g (u t)) (fun t => a^2*h (u t)) x := by
  constructor
  · dsimp only;rw [mul_comm];exact p.1.comp x q
  · dsimp only
    rw [show a^2*h (u x) = a*(h (u x)*a) by ring]
    exact (p.2.comp x q).const_mul a

theorem lipschitz (c : Convex ℝ S) (p : ∀ t ∈ S, HasDerivAt f (g t) t)
    (q : ∀ t ∈ S, |g t| ≤ L) (i : x ∈ S) (j : y ∈ S) :
    |f y - f x| ≤ L * |y-x| := by
  simp only [← Real.norm_eq_abs]
  exact c.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t e => (p t e).hasDerivWithinAt) (by simpa only [Real.norm_eq_abs] using q) i j

theorem tangent (c : Convex ℝ S) (p : ∀ t ∈ S, Jet f g h t)
    (q : ∀ t ∈ S, 0 ≤ h t) (i : x ∈ S) (j : y ∈ S) :
    f x + g x*(y-x) ≤ f y := by
  have m : MonotoneOn g S := monotoneOn_of_hasDerivWithinAt_nonneg c
    (fun t e => (p t e).2.continuousAt.continuousWithinAt)
    (fun t e => (p t (interior_subset e)).2.hasDerivWithinAt)
    (fun t e => q t (interior_subset e))
  have inc (r s : ℝ) (l : r ∈ S) (k : s ∈ S) (a : r < s) :
      g r * (s-r) ≤ f s - f r ∧ f s - f r ≤ g s * (s-r) := by
    have b := c.ordConnected.out l k
    obtain ⟨z,u,v⟩ := exists_hasDerivAt_eq_slope f g a
      (fun t e => (p t (b e)).1.continuousAt.continuousWithinAt)
      (fun t e => (p t (b (Ioo_subset_Icc_self e))).1)
    have o := b (Ioo_subset_Icc_self u)
    have d := sub_pos.mpr a
    rw [← le_div_iff₀ d,← div_le_iff₀ d,← v]
    exact ⟨m l o u.1.le,m o k u.2.le⟩
  rcases lt_trichotomy x y with l|rfl|l
  · linarith only [(inc x y i j l).1]
  · simp
  · linarith only [(inc y x j i l).2]

theorem quadratic (c : Convex ℝ S) (p : ∀ t ∈ S, Jet f g h t)
    (q : ∀ t ∈ S, |h t| ≤ L) (i : x ∈ S) (j : y ∈ S) :
    |f y - f x - g x*(y-x)| ≤ L/2*(y-x)^2 := by
  have r (t : ℝ) : Jet (fun z => L/2*z^2) (fun z => L*z) (fun _ => L) t := by
    constructor
    · convert ((hasDerivAt_id' t).fun_pow 2).const_mul (L/2) using 1
      norm_num;ring
    · simpa using (hasDerivAt_id' t).const_mul L
  have e := tangent c (fun t l => (r t).add (p t l))
    (fun t l => show 0 ≤ L + h t by linarith only [(abs_le.mp (q t l)).1]) i j
  have v := tangent c (fun t l => (r t).sub (p t l))
    (fun t l => sub_nonneg.mpr (abs_le.mp (q t l)).2) i j
  exact abs_le.mpr ⟨by linarith only [e],by linarith only [v]⟩

theorem control (p : ∀ t ∈ Ioc (0:ℝ) 1, Jet f g h t)
    (q : ∀ t ∈ Ioc (0:ℝ) 1, |h t| ≤ L)
    (r : ∀ t ∈ Ioc (0:ℝ) (1/64), |f t| ≤ a*t)
    (l : 0 ≤ L) (b : 0 ≤ a) : MeshError.Estimate f L a :=
  ⟨fun x i => ⟨g x,fun _ j => quadratic (convex_Ioc _ _) p q i j⟩,r,l,b⟩

end Dipolar.TaylorControl
