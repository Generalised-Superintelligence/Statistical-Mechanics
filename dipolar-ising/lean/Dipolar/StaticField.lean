module

public import Dipolar.TwoMoments

/-!
# Admissible sources independent of the background pattern

At each site an exterior supplies a function on the possible marks,
vanishing on the empty mark. Its linear part couples to the cell
average and the uniform remainder uses a shorter kernel. The same
table can be used in a hole when the phase label is changed.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.BoundaryBudget
open Thermal Thermal.Hulls Thermal.HullGas Thermal.HullTests

namespace Dipolar.StaticField

variable {W Γ : Type*} [Zero W]
variable (m : W → ℝ) (v r : Site → ℝ) (D : Finset Site)

def allowed (f : Site → W → ℝ) :=
  ∀ i ∈ D, f i 0 = 0 ∧ ∃ a : ℝ, |a| ≤ incoming v D i ∧
    ∀ w, |f i w - a * m w| ≤ incoming r D i

def score (G : Model Site Γ) (T : Γ → Site → W) (f : Site → W → ℝ) (g : Γ) :=
  ∑ i ∈ G.body g, f i (T g i)

def valid (G : Model Site Γ) (T : Γ → Site → W) (U : Finset Site) (h : Γ → ℝ) :=
  ∃ f, allowed m v r U f ∧ DomainField.agrees G U h (score G T f)

def test (T : Γ → Site → W) (i : Site) (g : Γ) := m (T g i)

variable {m v r D} {E : Finset Site} {f : Site → W → ℝ}
variable {G : Model Site Γ} {T : Γ → Site → W} {h k : Γ → ℝ}
variable (a : BoundaryBudget.Finite v) (b : BoundaryBudget.Finite r)

include a b in
theorem zero (m : W → ℝ) (D : Finset Site) : allowed m v r D 0 := by
  intro i _
  refine ⟨rfl,0,by rw [abs_zero]; exact pos a ..,fun w => ?_⟩
  simpa using pos b D i

include a b in
theorem absent (m : W → ℝ) (G : Model Site Γ) (T : Γ → Site → W) (D : Finset Site) :
    valid m v r G T D 0 :=
  ⟨0,zero a b m D,fun g _ => by simp [score]⟩

include a b in
theorem shrink (u : allowed m v r D f) (s : E ⊆ D) : allowed m v r E f := by
  intro i w
  obtain ⟨t,z,p,q⟩ := u i (s w)
  exact ⟨t,z,p.trans (mono a s i),fun x => (q x).trans (mono b s i)⟩

include a b in
theorem restrict (u : valid m v r G T D h) (s : E ⊆ D) : valid m v r G T E h := by
  obtain ⟨g,p,q⟩ := u
  exact ⟨g,shrink a b p s,fun _ c => q _ (c.trans s)⟩

theorem scale (u : allowed m v r D f) {t : ℝ} (e : |t| ≤ 1) :
    allowed m v r D (fun i w => t * f i w) := by
  intro i w
  obtain ⟨z,c,d,l⟩ := u i w
  refine ⟨by simp [z],t*c,?_,fun x => ?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) e).trans d
  rw [mul_assoc,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) e).trans (l x)

theorem ray (u : valid m v r G T D h) (w : DomainField.agrees G D h k)
    (t : ℝ) (e : t ∈ Set.Ioo (0:ℝ) 1) : valid m v r G T D (shift 0 k t) := by
  obtain ⟨f,p,q⟩ := u
  refine ⟨_,scale p (t := t) (by rw [abs_of_pos e.1]; exact e.2.le),fun g d => ?_⟩
  rw [shift,Pi.zero_apply,zero_add,← w g d,q g d,score,score,mul_sum]

include a b in
theorem strength (u : allowed m v r D f) (i : Site) (e : i ∈ D) (w : W)
    (z : |m w| ≤ 1) : |f i w| ≤ incoming (v+r) D i := by
  obtain ⟨_,c,d,l⟩ := u i e
  rw [BoundaryBudget.add a b,add_comm]
  apply (SoftChannel.triangle _ (c * m w)).trans
  rw [abs_mul]
  exact add_le_add (l w) ((mul_le_of_le_one_right (abs_nonneg _) z).trans d)

include a b in
theorem cover (p : valid m v r G T D h) (x : localTest G (test m T)) :
    HullResponse.dominated G D h (incoming (v+r) D) := by
  obtain ⟨f,u,g⟩ := p
  intro k c
  rw [g _ c]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i e =>
    strength a b u i (c e) _ (by simpa [test,e] using x i k))

theorem decompose (p : valid m v r G T D h) (x : localTest G (test m T)) :
    ∃ z : Site → ℝ, (∀ i ∈ D, |z i| ≤ incoming v D i) ∧
      HullResponse.dominated G D (h - combine D z (test m T)) (incoming r D) := by
  classical
  obtain ⟨f,u,g⟩ := p
  choose! z e w using fun i a => (u i a).2
  refine ⟨z,e,fun k c => ?_⟩
  rw [Pi.sub_apply,g _ c,score,SoftChannel.inside x c,combine,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i b => w _ (c b) _)

end Dipolar.StaticField
