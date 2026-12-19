module

public import Lattice.BadGridAverage

/-!
# A finite binary string with many reversals at every prescribed spacing
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace Lattice.RowWords

abbrev Word (w : ℕ) := Fin w → Bool

def count (w : ℕ) := Fintype.card (Word w)

def label {w : ℕ} (u : Word w) : ℕ := (Fintype.equivFin _ u).val

theorem count_pos (w : ℕ) : 0 < count w := Fintype.card_pos

theorem label_lt {w : ℕ} (u : Word w) : label u < count w := (Fintype.equivFin _ u).isLt

/-- List every word once, in any order. -/
def bit (w i : ℕ) : Bool :=
  if a : i/w < count w then
    if b : i%w < w then (Fintype.equivFin (Word w)).symm ⟨i/w,a⟩ ⟨i%w,b⟩
    else false
  else false

variable {w : ℕ}

theorem read (u : Word w) {a : ℕ} (ha : a < w) :
    bit w (w * label u + a) = u ⟨a,ha⟩ := by
  have pw : 0 < w := by omega
  simp only [bit,Nat.mul_add_div pw,Nat.div_eq_of_lt ha,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt ha,dite_eq_left (label_lt u),dite_eq_left ha]
  exact congrFun ((Fintype.equivFin _).symm_apply_apply u) ⟨a,ha⟩

theorem index_lt (u : Word w) {a : ℕ} (ha : a < w) :
    w*label u + a < w*count w := by
  have l := Nat.mul_le_mul_left w (Nat.succ_le_of_lt (label_lt u))
  rw [Nat.mul_succ] at l
  omega

theorem recover {u v : Word w} {a b : ℕ} (ha : a < w) (hb : b < w)
    (h : w*label u + a = w*label v + b) : a = b ∧ u = v := by
  have pw : 0 < w := by omega
  have q := congrArg (· / w) h
  have r := congrArg (· % w) h
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at r
  simp only [Nat.mul_add_div pw,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,Nat.add_zero] at q
  exact ⟨r,(Fintype.equivFin (Word w)).injective (Fin.ext q)⟩

def turns (g : ℕ → Bool) (M k : ℕ) :=
  (Finset.range M).filter fun i =>
    i+2*k < M ∧ g i = g (i+2*k) ∧ g i ≠ g (i+k)

def force (u : Word w) (a b c : Fin w) : Word w :=
  fun x => if x = b then !(u a) else if x = c then u a else u x

theorem reconstruct {u v : Word w} {a b c : Fin w} (e : force u a b c = force v a b c)
    (y : u b = v b) (z : u c = v c) : u = v := by
  funext x
  by_cases s : x = b
  · exact s.symm ▸ y
  by_cases t : x = c
  · exact t.symm ▸ z
  simpa only [force,ite_eq_right s,ite_eq_right t] using congrFun e x

/-- For every interior start there are four possible choices for
the last two bits. Reset them to alternate and remember the old pair. -/
theorem many {k B : ℕ} (pos : 0 < k) (room : B+2*k ≤ w) :
    B*count w ≤ 4 * (turns (bit w) (w*count w) k).card := by
  let a (i : Fin B) : Fin w := ⟨i,by omega⟩
  let b (i : Fin B) : Fin w := ⟨i+k,by omega⟩
  let c (i : Fin B) : Fin w := ⟨i+2*k,by omega⟩
  let f (i : Fin B) (u : Word w) := force u (a i) (b i) (c i)
  have good (i : Fin B) (u : Word w) :
      w*label (f i u) + i.val ∈ turns (bit w) (w*count w) k := by
    have ab : a i ≠ b i := by intro e; have := congrArg Fin.val e; simp [a,b] at this; omega
    have ac : a i ≠ c i := by intro e; have := congrArg Fin.val e; simp [a,c] at this; omega
    have cb : c i ≠ b i := by intro e; have := congrArg Fin.val e; simp [c,b] at this; omega
    apply Finset.mem_filter.mpr
    rw [add_assoc,add_assoc]
    refine ⟨Finset.mem_range.mpr (index_lt _ (a i).isLt),index_lt _ (c i).isLt,?_⟩
    rw [read _ (a i).isLt,read _ (c i).isLt,read _ (b i).isLt]
    change f i u (a i) = f i u (c i) ∧ f i u (a i) ≠ f i u (b i)
    simp [f,force,ab,ac,cb]
  let enc : Fin B × Word w → (↥(turns (bit w) (w*count w) k)) × Bool × Bool :=
    fun ⟨i,u⟩ => (⟨_,good i u⟩,u (b i),u (c i))
  have inj : Function.Injective enc := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    have h := congrArg (fun x => x.1.val) e
    obtain ⟨s,t⟩ := recover (u:=f i u) (v:=f j v) (a i).isLt (a j).isLt h
    have ij : i = j := Fin.ext s
    subst j
    have y := congrArg (fun x => x.2.1) e
    have z := congrArg (fun x => x.2.2) e
    exact Prod.ext rfl (reconstruct t y z)
  have card := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_bool] at card
  rw [Nat.mul_comm 4]
  exact card

open Lattice.BadGrid (badSites average_bad_bound)

def lost (S : Finset ℕ) (k : ℕ) :=
  S ∪ S.image (· - k) ∪ S.image (· - 2*k)

theorem loss (S : Finset ℕ) (k : ℕ) : (lost S k).card ≤ 3 * S.card := by
  have a := Finset.card_union_le S (S.image (· - k))
  have b := Finset.card_union_le (S ∪ S.image (· - k)) (S.image (· - 2*k))
  have c : (S.image (· - k)).card ≤ S.card := Finset.card_image_le
  have d : (S.image (· - 2*k)).card ≤ S.card := Finset.card_image_le
  unfold lost
  omega

theorem shift {F : Set ℝ} (m : MeasurableSet F)
    (h : volume F ≤ ENNReal.ofReal (1/100:ℝ)) {M : ℕ} (p : 0 < M) :
    ∃ θ ∈ Ioo (0:ℝ) 1, 96 * (badSites F M θ).card ≤ M := by
  by_contra! bad
  have hp : 0 < (M:ℝ) := by exact_mod_cast p
  have lo : ENNReal.ofReal ((M:ℝ)/96) ≤ ∫⁻ θ in Ioo (0:ℝ) 1,
      ((badSites F M θ).card : ℝ≥0∞) := by
    have b := setLIntegral_mono' (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo
      (f:=fun _ => ENNReal.ofReal ((M:ℝ)/96))
      (g:=fun θ => ((badSites F M θ).card : ℝ≥0∞)) (fun θ t => ?_)
    · simpa only [setLIntegral_const,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one] using b
    have v : (M:ℝ) < 96 * ((badSites F M θ).card:ℝ) := by exact_mod_cast bad θ t
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hi := lo.trans ((average_bad_bound F m p).trans (mul_le_mul_right h (M:ℝ≥0∞)))
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg M)] at hi
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (show (M:ℝ) * (1/100) < (M:ℝ)/96 by linarith))) hi

def clear (g : ℕ → Bool) (M : ℕ) (S : Finset ℕ) (k : ℕ) :=
  turns g M k \ lost S k

theorem clear_spec {M k i : ℕ} {g : ℕ → Bool} {S : Finset ℕ}
    (h : i ∈ clear g M S k) :
    (i < M ∧ i ∉ S) ∧ (i+k < M ∧ i+k ∉ S) ∧ (i+2*k < M ∧ i+2*k ∉ S) ∧
      g i = g (i+2*k) ∧ g i ≠ g (i+k) := by
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
  obtain ⟨_,p,x,y⟩ := Finset.mem_filter.mp a
  refine ⟨⟨by omega,?_⟩,⟨by omega,?_⟩,⟨p,?_⟩,x,y⟩
  · exact fun hi => b (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
  · exact fun hi => b (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i+k,hi,Nat.add_sub_cancel _ _⟩)))
  exact fun hi => b (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨i+2*k,hi,Nat.add_sub_cancel _ _⟩))

/-- One assignment works at every spacing up to n, even after removing
all triples incident to previously used sites. -/
theorem robust {F : Set ℝ} (m : MeasurableSet F)
    (h : volume F ≤ ENNReal.ofReal (1/100:ℝ)) {n : ℕ} (p : 0 < n) :
    ∃ M : ℕ, n < M ∧ ∃ θ ∈ Ioo (0:ℝ) 1, ∃ g : ℕ → Bool,
      ∀ k : ℕ, 0 < k → k ≤ n → M ≤ 5 * (clear g M (badSites F M θ) k).card := by
  let w := 32*n
  let M := w*count w
  have a : w ≤ M := Nat.le_mul_of_pos_right _ (count_pos w)
  have z : n < M := by unfold w at a; omega
  obtain ⟨θ,t,b⟩ := shift m h (Nat.zero_lt_of_lt z)
  refine ⟨M,z,θ,t,bit w,?_⟩
  intro k pk l
  have q := many (w:=w) (B:=30*n) pk (by unfold w; omega)
  rw [Nat.mul_assoc] at q
  let S := badSites F M θ
  have u := loss S k
  have v := Finset.card_le_card_sdiff_add_card (s:=turns (bit w) M k) (t:=lost S k)
  have e : M = 32*(n*count w) := Nat.mul_assoc _ _ _
  change 30*(n*count w) ≤ 4 * (turns (bit w) M k).card at q
  change 96*S.card ≤ M at b
  change M ≤ 5 * (turns (bit w) M k \ lost S k).card
  omega

#print axioms robust

end Lattice.RowWords
