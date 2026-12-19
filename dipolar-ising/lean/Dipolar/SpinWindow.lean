module

public import Dipolar.CellLabels
public import Dipolar.GibbsStability

/-!
# Binary spin windows

A finite translation-closed family is distinguished by one fixed finite
set of coordinates. Enlarge it to a square that still sees those coordinates
across every neighbor overlap. Legal arrays then have unique spin readings.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.GridPotential Dipolar.GridPath
open Dipolar.CellLabels
open scoped Classical

namespace Dipolar.SpinWindow

def square (n : ℕ) := Icc (-(n:ℤ)) n ×ˢ Icc (-(n:ℤ)) n
abbrev Cell (n : ℕ) := ↥(square n) → Bool

variable {n k : ℕ} {P : Config → Prop}

theorem inside (a : Site) :
    a ∈ square n ↔ (-(n:ℤ) ≤ a.1 ∧ a.1 ≤ n) ∧ (-(n:ℤ) ≤ a.2 ∧ a.2 ≤ n) := by
  simp only [square,mem_product,mem_Icc]

theorem center (n : ℕ) : (0:Site) ∈ square n := by simp [inside]

theorem large (T : Finset Site) : ∃ n, T ⊆ square n := by
  let r : Site → ℕ := fun a => a.1.natAbs + a.2.natAbs
  refine ⟨T.sup r,fun a t => (inside _).mpr ?_⟩
  have := le_sup (f := r) t
  change a.1.natAbs + a.2.natAbs ≤ T.sup r at this
  omega

theorem increase (h : k ≤ n) : square k ⊆ square n := by
  intro a t
  rw [inside] at t ⊢
  omega

theorem connected (n : ℕ) : GridPath.connected (square n) := by
  rintro ⟨a,b⟩ x ⟨c,d⟩ y
  simp only [inside] at x y
  refine (Link.horizontal b a c ?_).join (Link.vertical c b d ?_)
  · intro i h g
    simp only [inside]
    omega
  · intro i h g
    simp only [inside]
    omega

def reads (P : Config → Prop) (n : ℕ) :=
  ∀ x, P x → ∀ y, P y → ∀ i j, close i j →
    (∀ a ∈ square n, ∀ b ∈ square n, a+i = b+j → x (a+i) = y (b+j)) → x = y

theorem separates (f : {x | P x}.Finite) :
    ∃ T : Finset Site, ∀ x, P x → ∀ y, P y → (∀ i ∈ T, x i = y i) → x = y := by
  have : ∀ x y : Config, ∃ i : Site, x i = y i → x = y := by
    intro x y
    by_cases e : x = y
    · exact ⟨0,fun _ => e⟩
    obtain ⟨i,h⟩ := Function.ne_iff.mp e
    exact ⟨i,fun z => (h z).elim⟩
  choose i hi using this
  let s := f.toFinset
  refine ⟨(s ×ˢ s).image (fun z => i z.1 z.2),fun x a y b h => hi x y (h _ ?_)⟩
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨f.mem_toFinset.mpr a,f.mem_toFinset.mpr b⟩,rfl⟩

theorem eventually (f : {x | P x}.Finite) (v : OrbitMixtures.Closed P) :
    ∃ k, ∀ n ≥ k, reads P n := by
  obtain ⟨T,s⟩ := separates f
  obtain ⟨k,u⟩ := large T
  refine ⟨k+1,fun n h x p y q i j e d => (Stationary.shift i).injective ?_⟩
  refine s _ (v _ p _) _ (v _ q _) (fun a t => ?_)
  have r := (inside a).mp (u t)
  have l := (coord i j).mp e
  have b : a+i-j ∈ square n := by
    simp only [inside,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
    omega
  simpa only [shift_apply,sub_add_cancel] using
    d a (increase (by omega : k ≤ n) (u t)) _ b (sub_add_cancel ..).symm

def lift (n : ℕ) (x : Config) (i : Site) : Cell n := fun a => x (a.1+i)
def atZero (a : Cell n) := a ⟨0,center n⟩
def view (x : Site → Cell n) : Config := fun i => atZero (x i)

theorem read_lift (n : ℕ) (x : Config) : view (lift n x) = x := by
  funext i
  simp [view,lift,atZero]

def overlap (i j : Site) (a b : Cell n) :=
  ∀ s : ↥(square n), ∀ t : ↥(square n), s.1+i = t.1+j → a s = b t

theorem overlaps (n : ℕ) (x : Config) (i j : Site) : overlap i j (lift n x i) (lift n x j) :=
  fun _ _ h => congrArg x h

variable (r : reads P n)

def model : System (Cell n) {x // P x} where
  pure q := lift n q.val
  matchAt := overlap
  inj i := by
    intro x y e
    exact Subtype.ext (r _ x.2 _ y.2 i i (GridPotential.self i) (fun a s b _ h => by
      have l := congrFun e ⟨a,s⟩
      change x.1 (a+i) = y.1 (a+i) at l
      rwa [← h]))
  legal q i j _ := overlaps n q.val i j
  agree x y i j h d := Subtype.ext (r _ x.2 _ y.2 i j h
    (fun a s b t e => d ⟨a,s⟩ ⟨b,t⟩ e))

theorem legal_lift (x : Config) : legal (model r) (lift n x) := fun i j _ => overlaps n x i j

variable {r}

theorem recover {x : Site → Cell n} (u : legal (model r) x) : lift n (view x) = x := by
  funext i a
  let z : Site := a.1+i
  let F : Site → Bool := fun b => if h : b ∈ square n then x (z-b) ⟨b,h⟩ else false
  have l := connected n _ (center n) _ a.2
  have e : F 0 = F a.1 := by
    refine Link.const l (fun b c s t g => ?_)
    simp only [F,s,t,↓reduceDIte]
    have h : close (z-b) (z-c) := by
      rw [coord] at g ⊢
      simp only [Prod.fst_sub,Prod.snd_sub]
      omega
    exact u _ _ h ⟨b,s⟩ ⟨c,t⟩ (by simp)
  simpa only [lift,view,atZero,F,center,a.2,↓reduceDIte,sub_zero,z,add_sub_cancel_left] using e

end Dipolar.SpinWindow
