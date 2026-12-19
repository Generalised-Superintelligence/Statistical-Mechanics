module

public import Dipolar.OrbitPair
public import Dipolar.StripeReflection
public import Dipolar.CollarMean

/-!
# Motions of the striped labels

All labels of a given width are images of the chosen representative.
The sign-reversing translations can also be taken modulo the common
period, a fact needed for cancellation of the mean field.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.SpinTable Dipolar.GibbsEnergy
open Dipolar.GibbsStability Dipolar.SquareMotion Dipolar.LabelSlope Dipolar.PatternTable
open Thermal.Patterns Thermal.SquareSignal Thermal.StripeSignal
open scoped Classical

namespace Dipolar.LabelMotion

variable {h k : ℕ} {t : Bool} {x : Config} {y : State}

def reverseSpin (b : Bool) (y : State) := fun i => toggle b (y i)
def rotate (v : Bool) (y : State) := fun i => y (turn v i)

theorem axes_point (v : Bool) (i : Plane) : axes v (point i) = point (turn v i) := by
  cases v <;> rfl

theorem state_act (g : Motion) (x : Config) :
    state (act g x) =
      reverseSpin g.flip (move (StripeReflection.image g.mask (rotate g.turn (state x))) (-(point.symm g.a))) := by
  funext i
  have z : (mapSite g).symm (point i) = point (turn g.turn (StripeReflection.plane g.mask (i + -(point.symm g.a)))) := by
    rw [← axes_point,← StripeReflection.reflect_point,map_add,map_neg,point.apply_symm_apply]
    apply (mapSite g).injective
    rw [Equiv.apply_symm_apply,SquareMotion.apply,linear,AddEquiv.trans_apply,twice,StripeReflection.inverse]
    abel
  simp only [state,act,z,reverseSpin,move,StripeReflection.image,rotate]
  cases g.flip <;> rfl

theorem mirror (p : 0 < k) (e : orbit k t y) (b : Bool) : orbit k t (reverseSpin b y) := by
  cases b
  · exact e
  obtain ⟨u,g⟩ := opposite p e
  have w : reverseSpin true y = move y (k • u) := by
    funext i
    have d := g i
    unfold Thermal.Cuts.sign at d
    change (!y i) = y (i+k • u)
    cases a : y i <;> cases v : y (i+k • u) <;>
      first | rfl | (rw [a,v] at d; norm_num at d)
  rw [w]
  exact translates e _

theorem permute (e : orbit k t y) (v : Bool) : orbit k t (rotate v y) := by
  obtain ⟨w,a,rfl⟩ := e
  have twice (i : Plane) : turn v (turn v i) = i := by
    cases v <;> funext j <;> fin_cases j <;> rfl
  have prod (i : Plane) : turn w (turn v i) = turn (xor w v) i := by
    cases w <;> cases v <;> funext j <;> fin_cases j <;> rfl
  refine ⟨xor w v,turn v a,?_⟩
  funext i
  simp only [rotate,move,oriented,← prod,map_add,twice]

theorem orbit_image (g : Motion) (p : 0 < k) (e : orbit k t (state x)) :
    orbit k t (state (act g x)) := by
  rw [state_act]
  exact mirror p (translates (StripeReflection.permute p (permute e _) _) _) _

theorem symmetric (p : 0 < h) (t : Bool) : SpinMotion.symmetric (listed (exchange t h)) := by
  intro g x a
  rw [← unpack (act g x),patterns p]
  exact (members p ⟨x,a⟩).imp (orbit_image g p) (orbit_image g (Nat.succ_pos h))

theorem generate (e : orbit k t (state x)) : ∃ g, act g (config (stripe k t)) = x := by
  obtain ⟨v,i,z⟩ := e
  let g : Motion := ⟨v,-point i,false,(false,false)⟩
  refine ⟨g,?_⟩
  have w : state (act g (config (stripe k t))) = state x := by
    rw [state_act,pack,z]
    simp only [g,map_neg,point.symm_apply_apply,neg_neg]
    have f (j : Plane) : StripeReflection.plane (false,false) j = j := by
      funext k; fin_cases k <;> rfl
    funext j
    simp [reverseSpin,toggle,StripeReflection.image,move,rotate,f,oriented]
  simpa only [unpack] using congrArg config w

theorem from_rep (p : 0 < h) (q : Labels h t) :
    ∃ g, act g (rep p t (kind q)).val = q.val := by
  rcases members p q with e|e
  · simpa [rep,kind,Thermal.TwoSignals.distinct p e] using generate e
  · simpa [rep,kind,e] using generate e

variable {A : OrbitPair} (c : A.Setup) (q : A.Label)

def slide (a : Site) (b : Bool) : Motion := ⟨false,a,b,(false,false)⟩

theorem map_slide (a : Site) (b : Bool) (i : Site) : mapSite (slide a b) i = i+a := rfl

theorem carry (D : Finset Site) (a : Site) (b : Bool) :
    GridMotion.carry (mapSite (slide a b)) D = RegionShift.translate D a := by
  rw [GridMotion.carry,map_eq_image]
  rfl

theorem fixed (a : Site) (b : Bool) (w : ∀ i, spin (i+a) x = if b then -spin i x else spin i x) :
    act (slide a b) x = x := by
  funext i
  obtain ⟨j,rfl⟩ := (mapSite (slide a b)).surjective i
  have u := SquareMotion.sign (slide a b) x j
  rw [map_slide] at u
  have v : spin (j+a) (act (slide a b) x) = spin (j+a) x := u.trans (w j).symm
  rw [map_slide]
  unfold spin at v
  cases k : act (slide a b) x (j+a) <;> cases l : x (j+a) <;> first | rfl | norm_num [k,l] at v

theorem period (a : Site) (w : PeriodPath.Move (c.n+1) a) :
    act (slide a false) q.val = q.val := by
  apply fixed
  intro i
  exact sub_eq_zero.mp ((OrbitPair.neutral c _ q.2 i).2 a w)

theorem opposite_move : ∃ a : Site, ∀ i : Site,
    act (slide (CollarMean.motion c.n a i) true) q.val = q.val := by
  have d := c.period _ q.2
  obtain ⟨a,r⟩ := c.data.anti _ q.property
  refine ⟨a,fun i => fixed _ _ (fun j => ?_)⟩
  change spin _ _ = -spin j _
  rw [CollarMean.motion,CollarMean.partner,
    show j+(TiledSquare.wrap c.n (a+i)-i) = j-i+TiledSquare.wrap c.n (a+i) by abel,
    ← NeutralStencil.periodic d,TiledSquare.wrap_add,NeutralStencil.periodic d,
    show j-i+(a+i) = j+a by abel,r]

end Dipolar.LabelMotion
