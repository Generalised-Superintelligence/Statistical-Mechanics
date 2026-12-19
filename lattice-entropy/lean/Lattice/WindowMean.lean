module

public import Lattice.WindowCharge
public import Lattice.ShiftTrace

/-!
# Averaging a local comparison over lattice shifts
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical
open Lattice.SiteChange Lattice.LocalRule Lattice.EditWindows Lattice.OrderCost
open Lattice.FejerSymbol (box)
open Lattice.OrderBulk
open Lattice.TiedLayer
open MeasureTheory Lattice.Crystal Lattice.ShiftTrace
namespace Lattice.WindowMean

variable {d : Type*} [Fintype d]

/-- A bound on the shifts outside a small exceptional set suffices.
On the exceptional set we use the variation bound for the trace. -/
theorem exceptional {f : (d → ℝ) → ℝ} (a : IntegrableOn f unitCell)
    {J : Set (d → ℝ)} (m : MeasurableSet J) (v : volume J ≠ ⊤)
    {b K δ : ℝ} (p : 0 ≤ b) (k : 0 ≤ K) (s : (volume J).toReal ≤ δ)
    (cap : ∀ θ ∈ unitCell, f θ ≤ K)
    (good : ∀ θ ∈ unitCell, θ ∉ J → f θ ≤ b) :
    ∫ θ in unitCell, f θ ≤ b + δ*K := by
  have fin : volume (unitCell : Set (d → ℝ)) ≠ ⊤ := by rw [unitCell_volume];simp
  have e : IntegrableOn (fun _ : d → ℝ => b) unitCell := integrableOn_const fin
  have i : IntegrableOn (J.indicator fun _ => K) unitCell :=
    (integrableOn_const (C:=K) fin).indicator m
  have t := setIntegral_mono_on a (e.add i) cell_measurable (by
    intro θ hθ
    by_cases r : θ ∈ J
    · rw [Pi.add_apply,Set.indicator_of_mem r]
      exact (cap θ hθ).trans (le_add_of_nonneg_left p)
    · rw [Pi.add_apply,Set.indicator_of_notMem r,add_zero]
      exact good θ hθ r)
  apply t.trans
  simp only [Pi.add_apply]
  rw [integral_add e i,cell_const,setIntegral_indicator m,setIntegral_const,smul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((measureReal_mono Set.inter_subset_right v).trans s) k)

/-- A lower bound per occupied site in the boundary layer. -/
def Floor [LinearOrder d] (γ : Set (d → ℤ) → ℝ) (κ : ℝ) :=
  ∀ (φ : (d → ℤ) →+ ℝ) (c : ℝ) (E : Finset (d → ℤ)),
    (∀ x ∈ E, φ x = c) → -(E.card * κ) ≤ charge γ φ E

/-- All but a small set of reference shifts cut the window by a full
prefix. The selected shift may have a partial top layer. -/
def Planar (A : (d → ℝ) → Finset (d → ℤ)) (B V : Finset (d → ℤ)) (z : d → ℤ)
    (θ : d → ℝ) (δ : ℝ) :=
  (∃ u ∈ unitCell, crop B z (A θ) ≠ crop B z (A u)) →
    ∃ (φ : (d → ℤ) →+ ℝ) (c : ℝ),
      Cut B z φ c (crop B z (A θ)) ∧ level φ c (crop B z (A θ)) ⊆ V ∧
      ∃ J : Set (d → ℝ), MeasurableSet J ∧ volume J ≠ ⊤ ∧ (volume J).toReal ≤ δ ∧
      ∀ u ∈ unitCell, u ∉ J → ∃ t,
        Cut B z φ t (crop B z (A u)) ∧ level φ t (crop B z (A u)) = ∅

theorem restricted {A C V B : Finset (d → ℤ)} (z : d → ℤ)
    (h : changes A C V) : changes (crop B z A) (crop B z C) (crop B z V) := by
  intro x hx
  by_cases t : x-z ∈ B
  · have w : x ∉ V := fun e => hx (mem_filter.mpr ⟨e,t⟩)
    simp only [crop,mem_filter,h x w,t]
  · simp [crop,t]

theorem cell_finite : volume (unitCell : Set (d → ℝ)) ≠ ⊤ := by
  rw [unitCell_volume]
  simp

variable [LinearOrder d] {q : Finset (d → ℤ) → ℝ}
variable {A : (d → ℝ) → Finset (d → ℤ)} {B V : Finset (d → ℤ)} {z : d → ℤ}
variable {θ : d → ℝ} {w : (d → ℤ) → ℝ} {κ δ : ℝ}

theorem one (r : Rule q) (zero : ∀ φ, r.γ (lower φ) = 0)
    (l : Floor r.γ κ) (a : 0 ≤ κ) (b : 0 ≤ δ)
    (env : Controls r.γ B w) (p : ∀ i, 0 ≤ w i)
    (agree : ∀ u ∈ unitCell, changes (A θ) (A u) V)
    (m : IntegrableOn (fun u => q (crop B z (A u))) unitCell)
    (plane : Planar A B V z θ δ) :
    (∫ u in unitCell, q (crop B z (A u)) - q (crop B z (A θ))) ≤
      2 * (∑ x ∈ crop B z V, w (x-z)) + (crop B z V).card * (κ + δ*r.K) := by
  let N := (crop B z V).card
  let H := 2 * ∑ x ∈ crop B z V, w (x-z)
  have h : 0 ≤ H := mul_nonneg (by norm_num) (sum_nonneg fun _ _ => p _)
  have t : 0 ≤ r.K := r.k0
  have i : IntegrableOn (fun u => q (crop B z (A u)) - q (crop B z (A θ))) unitCell :=
    m.sub (integrableOn_const (C:=q (crop B z (A θ))) cell_finite)
  change _ ≤ H + N * (κ + δ*r.K)
  by_cases e : ∃ u ∈ unitCell, crop B z (A θ) ≠ crop B z (A u)
  · obtain ⟨φ,c,s,sub,J,mJ,vJ,small,good⟩ := plane e
    rw [show H + N * (κ + δ*r.K) = H + N * κ + δ*(N*r.K) by ring]
    refine exceptional i mJ vJ (by positivity) (by positivity) small ?_ ?_
    · intro u hu
      exact (le_abs_self _).trans (by
        rw [abs_sub_comm]
        exact r.lipschitz (restricted z (agree u hu)))
    intro u hu j
    obtain ⟨t₁,k,full⟩ := good u hu j
    have sub' : level φ c (crop B z (A θ)) ⊆ crop B z V :=
      fun x hx => mem_filter.mpr ⟨sub hx,s.inside x (mem_filter.mp hx).1⟩
    have u₁ := (abs_le.mp (WindowCharge.difference r (zero φ) env p s k full sub'
      (restricted z (agree u hu)))).1
    have u₂ := l φ c _ (fun x hx => (mem_filter.mp hx).2 :
      ∀ x ∈ level φ c (crop B z (A θ)), φ x = c)
    have n : ((level φ c (crop B z (A θ))).card : ℝ) ≤ N := by
      exact_mod_cast card_le_card sub'
    change -(H) ≤ _ at u₁
    linarith [mul_le_mul_of_nonneg_right n a]
  · push Not at e
    apply le_trans (b:=0) _ (by positivity)
    rw [← cell_const (d:=d) 0]
    apply setIntegral_mono_on i (integrableOn_const cell_finite) cell_measurable
    intro u hu
    simp [e u hu]

/-- The comparison is made before averaging. This preserves a
one-sided estimate even when the selected pattern is exceptional. -/
theorem summed (r : Rule q) (zero : ∀ φ, r.γ (lower φ) = 0)
    (l : Floor r.γ κ) (a : 0 ≤ κ) (b : 0 ≤ δ)
    (env : Controls r.γ B w) (p : ∀ i, 0 ≤ w i)
    (agree : ∀ u ∈ unitCell, changes (A θ) (A u) V)
    (m : ∀ f : Finset (d → ℤ) → ℝ, IntegrableOn (fun u => f (A u)) unitCell)
    (plane : ∀ z, Planar A B V z θ δ)
    {Z : Finset (d → ℤ)} (cov : covers B Z V) :
    mean (total q B Z) A - total q B Z (A θ) ≤
      2 * (V.card * ∑ i ∈ B, w i) + V.card * (B.card * (κ + δ*r.K)) := by
  let g := fun z (u : d → ℝ) => q (crop B z (A u)) - q (crop B z (A θ))
  have gi (z : d → ℤ) (_ : z ∈ Z) :
      Integrable (g z) (volume.restrict unitCell) := by
    exact (m (fun S => q (crop B z S))).sub
      (integrableOn_const (C:=q (crop B z (A θ))) cell_finite)
  have i := sum_le_sum (s := Z) (fun z _ => one r zero l a b env p agree
    (m (fun S => q (crop B z S))) (plane z))
  have k := weighted cov (fun _ => κ + δ*r.K)
  simp only [sum_const,nsmul_eq_mul] at k
  rw [sum_add_distrib,← mul_sum,weighted cov,k] at i
  change (∑ z ∈ Z, ∫ u in unitCell, g z u) ≤ _ at i
  rw [← integral_finsetSum Z gi] at i
  simp only [g,sum_sub_distrib] at i
  change (∫ u in unitCell, total q B Z (A u) - total q B Z (A θ)) ≤ _ at i
  rw [integral_sub (m (total q B Z)) (integrableOn_const cell_finite),cell_const] at i
  exact i

omit [LinearOrder d] in
theorem remainder (r : Rule q) (env : Controls r.γ B w) (p : ∀ i, 0 ≤ w i)
    (agree : ∀ u ∈ unitCell, changes (A θ) (A u) V)
    (m : ∀ f : Finset (d → ℤ) → ℝ, IntegrableOn (fun u => f (A u)) unitCell)
    {F Z : Finset (d → ℤ)} (cov : covers B Z F)
    (f : ∀ u ∈ unitCell, A u ⊆ F) (t : θ ∈ unitCell) :
    B.card * (mean q A - q (A θ)) - (mean (total q B Z) A - total q B Z (A θ)) ≤
      V.card * ∑ i ∈ B, w i := by
  let g := fun S => B.card * q S - total q B Z S
  let R := V.card * ∑ i ∈ B, w i
  have bnd : ∀ u ∈ unitCell, g (A u) ≤ g (A θ) + R := by
    intro u hu
    have h := EditWindows.difference r cov env p (f θ t) (f _ hu) (agree u hu)
    unfold g R
    linarith [(abs_le.mp h).1]
  have e := setIntegral_mono_on (m g) (integrableOn_const cell_finite) cell_measurable bnd
  rw [cell_const] at e
  change (∫ u in unitCell, B.card * q (A u) - total q B Z (A u)) ≤ _ at e
  rw [integral_sub ((m q).const_mul _) (m (total q B Z)),integral_const_mul] at e
  unfold g R at e
  unfold mean
  linarith

theorem comparison (r : Rule q) (zero : ∀ φ, r.γ (lower φ) = 0)
    (l : Floor r.γ κ) (a : 0 ≤ κ) (b : 0 ≤ δ)
    (env : Controls r.γ B w) (p : ∀ i, 0 ≤ w i)
    (agree : ∀ u ∈ unitCell, changes (A θ) (A u) V)
    (m : ∀ f : Finset (d → ℤ) → ℝ, IntegrableOn (fun u => f (A u)) unitCell)
    (plane : ∀ z, Planar A B V z θ δ)
    {F : Finset (d → ℤ)} (f : ∀ u ∈ unitCell, A u ⊆ F) (t : θ ∈ unitCell)
    (size : 0 < B.card) {ε : ℝ} (small : ∑ i ∈ B, w i ≤ B.card * ε) :
    mean q A - q (A θ) ≤ V.card * (κ + 3*ε + δ*r.K) := by
  let Z := centers B (F ∪ V)
  have h : covers B Z V := fun x hx => covered B _ _ (mem_union_right F hx)
  have u : covers B Z F := fun x hx => covered B _ _ (mem_union_left V hx)
  have e := summed r zero l a b env p agree m plane h
  have g := remainder r env p agree m u f t
  apply le_of_mul_le_mul_left _ (show 0 < (B.card:ℝ) by exact_mod_cast size)
  linarith [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) V.card)]

#print axioms comparison

end Lattice.WindowMean
