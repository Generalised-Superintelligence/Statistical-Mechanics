module

public import Lattice.RowSigns
public import Lattice.BadTwo
public import Lattice.TangentPath

/-!
# A positive density of horizontal reversals along one sequence of unshifted samples
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.Atoms (region)
open Lattice.Crystal (crossings latticeCast)
open Lattice.ConvexSample (sites)
open Lattice.BadAlternation (Z X strip)
open Lattice.BadResidual (Periodic Available hit hit_open hit_dense hit_exists)
open Lattice.BadTranslate
open Lattice.RowSigns (point Pattern)
open Lattice.TangentPath (turn)
open Continuum.GraphWindow (Smooth)
namespace Lattice.RowTurns

def site (i : ℕ) : Z := ![(i:ℤ),0]

theorem site_add (i k : ℕ) : site (i+k) = site i + site k := by
  funext x
  fin_cases x <;> simp [site]

theorem site_double (k : ℕ) : site (2*k) = site k + site k := by
  rw [two_mul,site_add]

/-- A reversal in either direction contributes to the deficit of
two-step exits relative to twice the number of one-step exits. -/
def Frequent (A : Finset Z) (M k : ℕ) : Prop :=
  M + 5 * crossings A (site (2*k)) ≤ 10 * crossings A (site k)

theorem density {A : Finset Z} {M k : ℕ} {B S : Finset ℕ} {g : ℕ → Bool}
    (read : ∀ i ∈ B, site i ∈ A ↔ g i = true) (cnt : M ≤ 5*S.card)
    (alt : ∀ i ∈ S, i ∈ B ∧ i+k ∈ B ∧ i+2*k ∈ B ∧ g i = g (i+2*k) ∧ g i ≠ g (i+k)) :
    Frequent A M k := by
  let V := S.image site
  have inj : Function.Injective site := by
    intro i j e
    simpa [site] using congrFun e 0
  have e : V.card = S.card := Finset.card_image_of_injective _ inj
  have z := TangentPath.bound A V (site k) (site k)
  have all (x : Z) (hx : x ∈ V) :
      turn (x ∈ A) (x + site k ∈ A) (x + (site k + site k) ∈ A) = 1 := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a,b,c,u,v⟩ := alt i hi
    rw [← site_double,← site_add,← site_add,turn,read i a,read _ b,read _ c,← u]
    cases r : g i <;> cases t : g (i+k) <;> simp [r,t] at v ⊢
  rw [Finset.sum_congr rfl all,Finset.sum_const,nsmul_eq_mul,mul_one,e,← site_double] at z
  have c : (M:ℝ) ≤ 5 * (S.card:ℝ) := by exact_mod_cast cnt
  unfold Frequent
  have w : (M:ℝ) + 5 * (crossings A (site (2*k)):ℝ) ≤ 10 * (crossings A (site k):ℝ) :=
    by linarith
  exact_mod_cast w

def event (D : Set X) (j M : ℕ) (s : X) : Prop :=
  0 < M ∧ ∃ A : Finset Z, (∀ i, i∈A ↔ latticeCast i+s ∈ (M:ℝ) • D) ∧
    ∀ k : ℕ, 0 < k → k ≤ j+1 → Frequent A M k

theorem periodic (D : Set X) (j M : ℕ) : Periodic (event D j M) := by
  rintro s k ⟨p,A,h,u⟩
  obtain ⟨B,g,b⟩ := shifted_sample D M s k A h
  refine ⟨p,B,g,?_⟩
  intro a v l
  unfold Frequent
  rw [b,b]
  exact u a v l

theorem stable {D : Set X} {f : ℝ → ℝ} (hf : Continuous f) (sd : strip D f)
    {M : ℕ} (p : 0 < M) (θ : ℝ) (i : ℕ) (b : Bool)
    (t : point M θ i ∈ Ioo 0 1)
    (h : if b then 0 < f (point M θ i) else f (point M θ i) < 0) :
    ∀ᶠ s in 𝓝 (![θ,0] : X), latticeCast (site i)+s ∈ (M:ℝ) • D ↔ b = true := by
  let t₀ : X := ![θ,0]
  let x : X → ℝ := fun s => ((i:ℝ)+s 0)/M
  let y : X → ℝ := fun s => s 1/M
  have xc : Continuous x := by unfold x; fun_prop
  have yc : Continuous y := by unfold y; fun_prop
  have yt : y t₀ = 0 := by simp [y,t₀]
  have xv := xc.continuousAt.eventually (isOpen_Ioo.eventually_mem (show x t₀ ∈ Ioo 0 1 from t))
  have yv := yc.continuousAt.eventually (isOpen_Ioo.eventually_mem
    (show y t₀ ∈ Ioo (-1:ℝ) 1 by rw [yt]; exact ⟨by norm_num,by norm_num⟩))
  have mv : ∀ᶠ s in 𝓝 t₀, y s < f (x s) ↔ b = true := by
    cases b with
    | false =>
      filter_upwards [(hf.comp xc).continuousAt.eventually_lt yc.continuousAt
        (show f (x t₀) < y t₀ by rw [yt]; exact h)] with s hs
      exact iff_of_false (not_lt_of_ge hs.le) (by decide)
    | true =>
      filter_upwards [yc.continuousAt.eventually_lt (hf.comp xc).continuousAt
        (show y t₀ < f (x t₀) by rw [yt]; exact h)] with s hs
      exact iff_of_true hs rfl
  filter_upwards [xv,yv,mv] with s a c d
  have eq : (M:ℝ)⁻¹ • (latticeCast (site i)+s) = ![x s,y s] := by
    funext k
    fin_cases k <;> simp [latticeCast,site,x,y,div_eq_inv_mul]
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by positivity : (M:ℝ) ≠ 0),eq,sd _ a _ c]
  exact d

theorem available {D : Set X} (bd : Bornology.IsBounded D) {f : ℝ → ℝ}
    (hf : Continuous f) (sd : strip D f)
    (p : ∀ n, Pattern {x | 0 < f x} {x | f x < 0} n) (j : ℕ) :
    Available (event D j) := by
  intro K
  obtain ⟨M,h,θ,g,B,r,u⟩ := p (K+j+1)
  have pos : 0 < M := by omega
  refine ⟨M,by omega,![θ,0],?_⟩
  have a : ∀ᶠ s in 𝓝 (![θ,0] : X), ∀ i ∈ B,
      latticeCast (site i)+s ∈ (M:ℝ) • D ↔ g i = true := by
    apply (eventually_all_finset _).mpr
    exact fun i hi => stable hf sd pos θ i (g i) (r i hi).1 (r i hi).2
  filter_upwards [a] with s t
  obtain ⟨A,m⟩ := BadCell.exists_sample D bd (by positivity : 0 < (M:ℝ)) s
  refine ⟨pos,A,m,?_⟩
  intro k pk l
  obtain ⟨S,c,d⟩ := u k pk (by omega)
  exact density (fun i hi => (m _).trans (t i hi)) c d

/-- At a dense set of translation parameters, both the accurate and
the oscillating samples occur at unbounded precision and scale. -/
theorem phases {D : Set X} (op : IsOpen D) (bd : Bornology.IsBounded D)
    (sm : Smooth (region D)) (r : ∀ j, Available (event D j)) :
    ∃ c : X, (∀ j, ∃ n : ℕ, j < n ∧ BadTwo.close D j n ((n:ℝ) • c)) ∧
      (∀ j, ∃ m : ℕ, j < m ∧ event D j m ((m:ℝ) • c)) := by
  let U : Bool × ℕ → Set X :=
    fun i => if i.1 then hit (BadTwo.close D i.2) i.2 else hit (event D i.2) i.2
  have opens : ∀ i, IsOpen (U i) := by
    intro i
    dsimp [U]
    split <;> exact hit_open _ _
  have dense : ∀ i, Dense (U i) := by
    intro i
    dsimp [U]
    split
    · exact hit_dense _ (BadTwo.periodic D i.2) (BadTwo.available op bd sm i.2) _
    exact hit_dense _ (periodic D i.2) (r i.2) _
  obtain ⟨c,h⟩ := (dense_iInter_of_isOpen opens dense).nonempty
  refine ⟨c,fun j => hit_exists ?_,fun j => hit_exists ?_⟩
  · simpa only [U,ite_true] using mem_iInter.mp h (true,j)
  simpa only [U,Bool.false_eq_true,ite_false] using mem_iInter.mp h (false,j)

structure Scales {D : Set X} (bd : Bornology.IsBounded D) (N M : ℕ → ℕ)
    : Prop extends BadTwo.Scales bd N M where
  turns : ∀ j k : ℕ, 0 < k → k ≤ j+1 → Frequent (sites bd (M j) 0) (M j) k

theorem scales :
    ∃ D : Set X, ∃ bd : Bornology.IsBounded D, IsOpen D ∧ IsConnected D ∧
      Smooth (region D) ∧ BadWindow.SmoothInfinite (region D) ∧
      ∃ N M : ℕ → ℕ, Scales bd N M := by
  obtain ⟨f,hf,hb,hs⟩ := RowSigns.smooth
  obtain ⟨D,op,bd,conn,sm,si,st⟩ := BadWindow.exists_window f hf hb
  obtain ⟨c,hn,hm⟩ := phases op bd sm (available bd hf.continuous st hs)
  choose N ln n using hn
  choose M lm m using hm
  have turns (j k : ℕ) (p : 0 < k) (l : k ≤ j+1) :
      Frequent (sites (bounded_shift bd c) (M j) 0) (M j) k := by
    obtain ⟨A,hA,t⟩ := (m j).2
    rw [← sites_phase bd _ _ A hA]
    exact t k p l
  refine ⟨shift D c,bounded_shift bd c,open_shift op c,connected_shift conn c,
    smooth_shift sm c,smoothInf_shift si c,N,M,⟨⟨tendsto_atTop_mono (fun j => (ln j).le)
      tendsto_id,tendsto_atTop_mono (fun j => (lm j).le) tendsto_id,
      fun j => (n j).1,fun j => (m j).1,?_,?_⟩,turns⟩⟩
  · intro j h hh
    obtain ⟨A,hA,t⟩ := (n j).2
    rw [← sites_phase bd _ _ A hA,volumeLoss_scaled_shift]
    exact t h hh
  intro j
  have q := turns j 1 (by decide) (by omega)
  rw [Frequent,show site 1 = BadDisk.horizontal by rfl,
    show site (2*1) = BadDisk.horizontalSecond by rfl] at q
  omega

#print axioms scales

end Lattice.RowTurns
