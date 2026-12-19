module

public import Dipolar.StaticField

/-!
# Interaction fields of individual objects

The external mark at a site has a scalar coefficient and a bounded
remainder. Freezing a body increases the available budget by at least
the cost of its row. The same fact applies without a fence, as needed
when a hole is separated from its parent.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.BoundaryBudget Dipolar.StaticField
open Thermal Thermal.Hulls Thermal.HullGas Thermal.HullTests Thermal.PairBudget Thermal.HullBounds
namespace Dipolar.MarkInteraction

variable {W Γ : Type*} [Zero W]

structure System (G : Model Site Γ) (T : Γ → Site → W)
    (m : W → ℝ) (v r : Site → ℝ) where
  main : BoundaryBudget.Finite v
  nn : ∀ i, 0 ≤ r i
  short : Summable (fun i => LatticeDecay.scale i * r i)
  unit : localTest G (test m T)
  coeff : Γ → Site → ℝ
  arm : Γ → Site → W → ℝ
  zero : ∀ g i, arm g i 0 = 0
  bound : ∀ g i, |coeff g i| ≤ rows G (matrix v) g i
  rest : ∀ g i w, |arm g i w - coeff g i * m w| ≤ rows G (matrix r) g i
  pair : ∀ g k, Disjoint (G.body g) (G.body k) →
    G.link g k = StaticField.score G T (arm g) k

variable {G : Model Site Γ} {T : Γ → Site → W} {m : W → ℝ}
variable {v r : Site → ℝ} {D E : Finset Site} {h : Γ → ℝ}
variable (u : System G T m v r)

theorem shorter (u : System G T m v r) : BoundaryBudget.Finite r :=
  fromFirst u.nn u.short

theorem channels (u : System G T m v r) :
    TwoMoments.Channels G (test m T) u.coeff v r := by
  refine ⟨u.main,u.nn,u.short,⟨u.unit,fun i j => u.main.nn _,fun i j => u.nn _,u.bound,?_⟩⟩
  intro g k d
  rw [SoftChannel.excess,u.pair _ _ d,StaticField.score,combine,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => u.rest g i _)

theorem pay {x y a b : ℝ} (p : |x| ≤ a) (q : |y| ≤ b) {t : ℝ} (z : |t| ≤ 1) :
    |x + t*y| ≤ a + b := by
  apply (abs_add_le ..).trans
  rw [abs_mul]
  exact add_le_add p ((mul_le_of_le_one_left (abs_nonneg _) z).trans q)

theorem activate {f : Site → W → ℝ} (a : allowed m v r D f) (b : E ⊆ D)
    {g : Γ} (p : G.body g ⊆ D \ E) {t : ℝ} (z : |t| ≤ 1) :
    allowed m v r E (fun i w => f i w + t*u.arm g i w) := by
  intro i d
  obtain ⟨s,c,q,l⟩ := a i (b d)
  refine ⟨by simp [s,u.zero],c+t*u.coeff g i,?_,fun w => ?_⟩
  · exact (pay q (u.bound g i) z).trans (budget u.main b p i)
  change |f i w + t * u.arm g i w - (c+t*u.coeff g i)*m w| ≤ _
  rw [show f i w + t * u.arm g i w - (c+t*u.coeff g i)*m w =
      (f i w - c*m w) + t * (u.arm g i w - u.coeff g i * m w) by ring]
  exact (pay (l w) (u.rest g i w) z).trans (budget (shorter u) b p i)

include u in
theorem append (a : valid m v r G T D h) (b : E ⊆ D)
    {g : Γ} (p : G.body g ⊆ D \ E) {t : ℝ} (z : |t| ≤ 1) :
    valid m v r G T E (shift h (G.link g) t) := by
  obtain ⟨f,e,l⟩ := a
  refine ⟨_,activate u e b p z,fun k w => ?_⟩
  have d : Disjoint (G.body g) (G.body k) :=
    disjoint_left.mpr fun i x y => (mem_sdiff.mp (p x)).2 (w y)
  rw [shift,l _ (w.trans b),u.pair _ _ d]
  simp only [StaticField.score,sum_add_distrib,mul_sum]

include u in
theorem freeze (a : valid m v r G T D h) (g : Γ) (e : G.body g ⊆ D)
    (t : ℝ) (z : t ∈ Set.Ioo (0:ℝ) 1) :
    valid m v r G T (D \ G.fence g) (shift h (G.link g) t) := by
  refine append u a sdiff_subset ?_ (by rw [abs_of_pos z.1]; exact z.2.le)
  exact fun i b => mem_sdiff.mpr ⟨e b,fun c => (mem_sdiff.mp c).2 (G.inside g b)⟩

include u in
theorem insert_all {A : Finset Γ} {t : Γ → ℝ} (w : RemoteRows.Outside G D A t) :
    valid m v r G T D (RemoteRows.field G A t) := by
  classical
  induction A using Finset.induction_on generalizing D with
  | empty =>
    rw [show RemoteRows.field G ∅ t = 0 by ext; simp [RemoteRows.field]]
    exact absent u.main (shorter u) m G T D
  | @insert g A b ih =>
    have s := w.far g (mem_insert_self ..)
    have d : RemoteRows.Outside G (D ∪ G.body g) A t := by
      refine ⟨fun j e k f n => w.separate (mem_insert_of_mem e) (mem_insert_of_mem f) n,
        fun j e => ?_,fun _ e => w.scale _ (mem_insert_of_mem e)⟩
      exact disjoint_union_right.mpr ⟨w.far j (mem_insert_of_mem e),
        w.separate (mem_insert_of_mem e) (mem_insert_self ..) (by rintro rfl; contradiction)⟩
    have ap := append u (ih d) (subset_union_left (s₁ := D) (s₂ := G.body g))
      (g := g) (fun i a => mem_sdiff.mpr ⟨mem_union_right _ a,disjoint_left.mp s a⟩)
      (w.scale g (mem_insert_self ..))
    rwa [show RemoteRows.field G (insert g A) t =
      shift (RemoteRows.field G A t) (G.link g) (t g) by
      ext; simp [RemoteRows.field,sum_insert b,shift,add_comm]]

include u in
theorem transfer (p : RemoteRows.valid G D h) : valid m v r G T D h := by
  obtain ⟨A,t,w,e⟩ := p
  obtain ⟨f,a,b⟩ := insert_all u w
  exact ⟨f,a,fun _ c => (e _ c).trans (b _ c)⟩

variable [Fintype Γ] [DecidableEq Γ] {η : ℝ}

def frequency (G : Model Site Γ) (T : Γ → Site → W) (m : W → ℝ) (v r : Site → ℝ)
    (η : ℝ) :=
  ∀ {D h}, valid m v r G T D h → ∀ i ∈ D,
    ∑ g ∈ Occupancy.choices G D i, chance G D h g * size G g ≤ η

include u in
theorem dilute (e : 0 ≤ η) (b : (2+3*mass (v+r))*η ≤ 1) (f : frequency G T m v r η) :
    Dilute G (valid m v r G T) η (mass (v+r)) := by
  have g := TwoMoments.dilute (channels u) e b
    (fun {_ _} p => f (transfer u p))
  refine ⟨e,g.cost,b,fun {_ _ _} => StaticField.restrict u.main (shorter u),
    fun {_ _} => freeze u,?_,f⟩
  intro D h _ g' a
  exact g.envelope (RemoteRows.zero G D) g' a

end Dipolar.MarkInteraction
