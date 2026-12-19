module

public import Dipolar.GridExterior

/-!
# Cell labels and the isolated contour

Store a window at each site. Compatibility is a nearest-neighbor
condition on windows. At a regular site the window fixes an absolute
periodic label. A defect component determines the regular label of
each adjacent region. Replacing each region by that label isolates
the component without changing any of its windows.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPotential Dipolar.GridPath
open Dipolar.GridOutside Dipolar.HullNesting Dipolar.GridParts Dipolar.FaceLabel
open scoped Classical

namespace Dipolar.CellLabels

structure System (A Λ : Type*) where
  pure : Λ → Site → A
  matchAt : Site → Site → A → A → Prop
  inj : ∀ i, Function.Injective (fun q => pure q i)
  legal : ∀ q i j, close i j → matchAt i j (pure q i) (pure q j)
  agree : ∀ q r i j, close i j → matchAt i j (pure q i) (pure r j) → q = r

variable {A Λ : Type*} (M : System A Λ)

def legal (x : Site → A) := ∀ i j, close i j → M.matchAt i j (x i) (x j)
def regular (x : Site → A) (i : Site) := ∃ q, x i = M.pure q i
def support (x : Site → A) (D : Finset Site) := ∀ i, i ∈ D ↔ ¬regular M x i
def base (x : Site → A) (q : Λ) (D : Finset Site) := ∀ i, i ∉ D → x i = M.pure q i

def label (x : Site → A) (q : Λ) (i : Site) :=
  if h : regular M x i then h.choose else q

variable {M} {q : Λ} {x y : Site → A} {D S U : Finset Site} {i j : Site}

theorem realize (p : support M x D) (h : i ∉ D) : x i = M.pure (label M x q i) i := by
  have r : regular M x i := Classical.byContradiction fun e => h ((p i).mpr e)
  simp only [label,r,↓reduceDIte]
  exact r.choose_spec

theorem identify (q : Λ) {r : Λ} (e : x i = M.pure r i) : label M x q i = r := by
  have k : regular M x i := ⟨r,e⟩
  apply M.inj i
  simp only [label,k,↓reduceDIte]
  exact k.choose_spec.symm.trans e

theorem align (h : legal M x) (p : support M x D) (q : Λ)
    (a : i ∉ D) (b : j ∉ D) (c : close i j) : label M x q i = label M x q j := by
  have e := h i j c
  rw [realize (q := q) p a,realize (q := q) p b] at e
  exact M.agree _ _ _ _ c e

theorem bank_ok (s : S ∈ parts D) (u : bank S i) : i ∉ D := by
  obtain ⟨v,j,k,t⟩ := u
  exact fun d => v ((component.mp s).2.2.2 _ k i d t)

theorem direction (h : legal M x) (p : support M x D) (s : S ∈ parts D) (q : Λ) :
    coherent S (label M x q) :=
  fun _ _ a b => align h p q (bank_ok s a) (bank_ok s b)

theorem exterior (h : legal M x) (p : support M x D) (e : base M x q U)
    (v : GridExterior.clearOf (tops D) i) : x i = M.pure q i := by
  let B := U ∪ (tops D).biUnion fill
  obtain ⟨k,g⟩ := GridOutside.exists_out B
  have a : k ∉ U := fun t => free g (mem_union_left _ t)
  have b : GridExterior.clearOf (tops D) k := fun T t r =>
    free g (mem_union_right _ (mem_biUnion.mpr ⟨T,t,r⟩))
  have y := GridExterior.complement (l := label M x q) (fun _ _ => align h p q) v b
  exact (realize (q := q) p (GridExterior.exposed v)).trans
    (by rw [y,identify q (e k a)])

def traces (S : Finset Site) (l r : Site → Λ) :=
  (∀ i, bank S i → r i = l i) ∧ ∀ i j, around S i j → r i = r j

theorem extend {l : Site → Λ} (s : S.Nonempty) (c : connected S) (e : coherent S l) :
    ∃ r, traces S l r := by
  choose! b h k using fun i (u : i ∉ S) => entrance s u
  refine ⟨fun i => l (b i),fun i v => ?_,fun i j p => ?_⟩
  · exact FaceLabel.unique e c (k i v.1) v (h i v.1).back
  · exact FaceLabel.unique e c (k _ p.left) (k _ p.right)
      (((h _ p.left).back.join p).join (h _ p.right))

def isolate (M : System A Λ) (x : Site → A) (S : Finset Site) (r : Site → Λ) (i : Site) :=
  if i ∈ S then x i else M.pure (r i) i

variable {r : Site → Λ}
theorem fixed (p : support M x D) (s : S ∈ parts D) (t : traces S (label M x q) r)
    (a : i ∈ S) (v : close i j) : isolate M x S r j = x j := by
  by_cases b : j ∈ S
  · simp [isolate,b]
  have u : bank S j := ⟨b,i,a,v⟩
  simpa only [isolate,b,↓reduceIte,t.1 j u] using (realize (q := q) p (bank_ok s u)).symm

theorem isolate_legal (h : legal M x) (p : support M x D) (s : S ∈ parts D)
    (t : traces S (label M x q) r) : legal M (isolate M x S r) := by
  intro i j v
  by_cases a : i ∈ S
  · rw [fixed p s t a (self i),fixed p s t a v]
    exact h _ _ v
  by_cases b : j ∈ S
  · rw [fixed p s t b (swap v),fixed p s t b (self j)]
    exact h _ _ v
  have e := t.2 i j ((Link.here a).next v b)
  simpa only [isolate,a,b,↓reduceIte,e] using M.legal (r j) _ _ v

theorem isolate_support (p : support M x D) (s : S ∈ parts D) (r : Site → Λ) :
    support M (isolate M x S r) S := by
  intro i
  by_cases a : i ∈ S
  · have k := (p i).mp ((component.mp s).2.2.1 a)
    simpa [regular,isolate,a] using k
  · have k : regular M (isolate M x S r) i := ⟨r i,by simp [isolate,a]⟩
    simp [a,k]

end Dipolar.CellLabels
