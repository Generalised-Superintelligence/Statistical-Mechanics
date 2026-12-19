module

public import Dipolar.EdgeOrbit

/-!
# Order statistics for symmetry classes of finite spin changes
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.FirstBand (s)
open Dipolar.OrdinaryTie (phase)
open Dipolar.MixedStripe (columns)
open Dipolar.RunEnergy (U expense)
open Dipolar.RunLength (first E)
open Dipolar.RunnerUp (second gap)
open Dipolar.LengthScale (center)
open Dipolar.RunAnchors (change allowed)
open Dipolar.StripeFrame (chart pull)
open Dipolar.RunFrame (move)
open scoped Classical
open Dipolar.SquareMotion (toggle reflect)
open Dipolar.RectangleFlip (boxAt)
open Dipolar.PatternTable (run)
open Dipolar.EdgeOrbit (standard Match)
namespace Dipolar.ExcitationPair

/-- Two distinct symmetry classes attain the first two costs. A tie
between different classes contributes twice, so its spacing is zero. -/
structure TwoLevels (J : ℝ) (x : Config) (M d : ℝ) : Prop where
  nonneg : 0 ≤ d
  witnesses : ∃ D y F z, Agrees D x y ∧ y ≠ x ∧ Agrees F x z ∧ z ≠ x ∧
    ¬ Match x y x z ∧ difference J D x y = M ∧ difference J F x z = M+d ∧
    ∀ A u, Agrees A x u → u ≠ x → M ≤ difference J A x u ∧
      (¬ Match x y x u → M+d ≤ difference J A x u)

variable {w n : ℕ} {x y : Config} {J M M' d d' : ℝ} {D : Finset Site}

private lemma comparison (p : TwoLevels J x M d) (q : TwoLevels J x M' d') :
    M ≤ M' ∧ M+d ≤ M'+d' := by
  obtain ⟨D,y,F,z,a,b,c,e,_,_,_,l⟩ := p.witnesses
  obtain ⟨U,i,V,j,a',b',c',e',k,r,s,_⟩ := q.witnesses
  have hi := l U i a' b'
  have hj := l V j c' e'
  refine ⟨hi.1.trans_eq r,?_⟩
  by_cases u : Match x y x j
  · have t : ¬ Match x y x i := fun f => k (EdgeOrbit.trans (EdgeOrbit.symm f) u)
    linarith only [hi.2 t,r,q.nonneg]
  exact (hj.2 u).trans_eq s

theorem unique (p : TwoLevels J x M d) (q : TwoLevels J x M' d') :
    M = M' ∧ d = d' := by
  have t := comparison p q
  have l := comparison q p
  constructor <;> linarith only [t,l]

theorem realize (p : 2 ≤ w) (u : PatternTable.shapes false w x)
    (hn : 0 < n) (J : ℝ) :
    ∃ D y, Agrees D x y ∧ y ≠ x ∧ Match x y (phase w) (standard w n) ∧
      difference J D x y = U w J n := by
  obtain ⟨v,a,hx⟩ := StripeFrame.frame u
  change x = pull (chart v a) (phase w) at hx
  subst x
  let f := chart v a
  let F := boxAt 0 1 n
  let D := StripeFrame.region f.symm F
  let y := pull f (standard w n)
  have g : Agrees F (phase w) (standard w n) :=
    fun _ u => not_ne_iff.mp (mt RunAnchors.different.mp u)
  have l : allowed w 0 := Or.inl (Int.zero_emod _)
  refine ⟨D,y,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := f.symm.surjective i
    change pull f _ _ = pull f _ _
    simp only [pull,f.apply_symm_apply]
    exact g _ (mt (StripeFrame.mem f.symm).mpr hi)
  · intro e
    have h : standard w n = phase w := by
      have H : pull f (standard w n) = pull f (phase w) := e
      funext i
      simpa only [pull,f.apply_symm_apply] using congrFun H (f.symm i)
    exact RunAnchors.different.mpr (RunAnchors.anchor hn (0:Site)) (congrFun h 0)
  · have h := EdgeOrbit.frame v a (phase w) y
    rw [show pull (chart v a).symm y = standard w n from StripeFrame.cancel f.symm _] at h
    exact h
  · rw [StripeFrame.covariance]
    have t : StripeFrame.region f D = F := by
      ext k
      obtain ⟨i,rfl⟩ := f.surjective k
      rw [StripeFrame.mem]
      change i ∈ StripeFrame.region f.symm F ↔ f i ∈ F
      simpa only [f.symm_apply_apply] using StripeFrame.mem f.symm (i := f i) (D := F)
    rw [show StripeFrame.region (chart v a) D = F from t]
    exact RunCatalog.price p hn l g rfl J

theorem classify (p : 201 ≤ w) (b : LinePhase.band false J w)
    (u : PatternTable.shapes false w x) (g : Agrees D x y) (z : y ≠ x)
    (t : difference J D x y ≤ E w J + 1/20) :
    ∃ n, 0 < n ∧ Match x y (phase w) (standard w n) ∧ difference J D x y = U w J n := by
  obtain ⟨v,a,hx⟩ := StripeFrame.frame u
  change x = pull (chart v a) (phase w) at hx
  subst x
  rw [StripeFrame.cost] at t ⊢
  have h := StripeFrame.push _ g
  obtain ⟨i,n,j,r,e⟩ := WideMargin.through p b h (StripeFrame.different _ z) t
  refine ⟨n,r,EdgeOrbit.trans (EdgeOrbit.frame v a _ _) ?_,RunCatalog.price (by omega) r j h e J⟩
  rw [e]
  exact EdgeOrbit.symm (EdgeOrbit.anchored (by omega) j n)

/-- The same two costs throughout the closed band, up to the common shift
in the exchange. The statement quantifies over the full finite-change
problem in every translate and both stripe orientations. -/
theorem levels (h : 500 ≤ center w) (b : LinePhase.band false J w)
    (u : PatternTable.shapes false w x) : TwoLevels J x (E w J) (gap w) := by
  have p : 201 ≤ w := by
    have t : center w ≤ (w:ℝ) :=
      mul_le_of_le_one_left (by positivity) LengthScale.slope.2.le
    exact_mod_cast (show (201:ℝ) ≤ w by linarith)
  have g := RunnerUp.nonneg (show 0 < w by omega)
  have r := LengthSpacing.small_gap h
  obtain ⟨D,y,d,z,e,c⟩ := realize (by omega) u (RunLength.positive w) J
  obtain ⟨F,v,f,t,k,l⟩ := realize (by omega) u (RunnerUp.valid w).1 J
  rw [RunnerUp.value] at l
  refine ⟨g,D,y,F,v,d,z,f,t,?_,c,l,?_⟩
  · intro a
    have H := EdgeOrbit.trans (EdgeOrbit.trans (EdgeOrbit.symm e) a) k
    exact (RunnerUp.valid w).2 (EdgeOrbit.distinct H).symm
  intro A q a i
  rcases le_or_gt (difference J A x q) (E w J + 1/20) with j|j
  · obtain ⟨n,hn,qm,price⟩ := classify p b u a i j
    rw [price]
    refine ⟨(RunLength.minimum (by omega : 0 < w) hn J).1,fun neq => ?_⟩
    apply RunnerUp.lower (by omega) hn _ J
    intro eq
    subst n
    exact neq (EdgeOrbit.trans e (EdgeOrbit.symm qm))
  exact ⟨by linarith only [j],fun _ => by linarith only [r,j]⟩

end Dipolar.ExcitationPair
