module

public import Dipolar.BareCharge
public import Dipolar.TunedGibbs

/-!
# Cell hypotheses for the pressure induction

The catalogue, the hole maps and the two thermodynamic comparisons
are constructed here. The model-dependent inputs concern individual
windows, isolated support energies, exact finite-volume symmetries
and the scalar rates.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridOutside Dipolar.EdgeBoundary
open Dipolar.CellLabels Dipolar.SingleBody Dipolar.OuterTile Dipolar.CellScore
open Dipolar.CellTable Dipolar.CellShift Dipolar.StripStep
open Thermal Thermal.Cavity Thermal.SecantRoot Thermal.FillingCode
open scoped Classical
namespace Dipolar.CellTest

variable {A Λ W Ω : Type} [Zero W] {M : CellLabels.System A Λ}

structure Input (M : CellLabels.System A Λ) (W Ω : Type) [Zero W] where
  d : Code M Ω
  P : ℝ → Weights M W
  G : ℝ
  phase : Λ → Bool
  rep : Bool → Λ
  right : Function.RightInverse rep phase
  linear : Shift P phase G
  binary : ∃ read, ShapeRecord.faithful M read
  m : W → ℝ
  v : Site → ℝ
  r : Site → ℝ
  fields : ∀ z, CellChannels.Bounds (P z) m v r
  τ : ℝ
  C : ℝ
  B : ℝ
  c : ℝ
  j : ℕ
  k : ℕ

variable [Fintype A]
variable (E : Input M W Ω)

def data : Data W Λ Ω where
  P n z := family E.d (E.P z) n
  phase := E.phase
  rep := E.rep
  right := E.right
  m := E.m
  v := E.v
  r := E.r
  K := ShapeRecord.rate A
  L := E.C + 2*E.G + BoundaryBudget.mass (E.v+E.r)/2
  τ := E.τ
  B := E.B
  C := 40
  c := E.c
  G := E.G
  j := E.j
  k := E.k

def neutral (z : ℝ) (n : ℕ) (q : Λ) (Q : Finset Site) :=
  ∃ R : Finset Site, Q ⊆ R ∧
    ∃ Y : Site → Tile M q R n → ℝ,
    HullSource.Neutral (CellGas.model (E.P z) q R n)
      (StaticField.valid E.m E.v E.r (CellGas.model (E.P z) q R n) (CellGas.mark (E.P z))) Q
      (StaticField.test E.m (CellGas.mark (E.P z))) Y E.j

structure Estimates : Prop where
  rates : Rates (data E)
  tau : 0 ≤ E.τ
  cost : 0 ≤ (data E).L
  small : ratio (data E).K E.τ < 1
  room : (2 + 3*BoundaryBudget.mass (E.v+E.r)) * η (data E) ≤ 1
  scale : ∀ q i x, |(E.P 0).localTerm i x - (E.P 0).pure q| ≤ E.C
  bare : ∀ q Q n, ∀ g : Tile M q Q n, BareShape.bare g → ∀ f,
    StaticField.allowed E.m E.v E.r (box g) f →
    score (E.P 0) q g.x (box g) f ≤ -(E.B + 10*E.G)*g.S.card
  field : ∀ z n q Q, neutral E z n q Q
  period : ∀ z n q, EntropySurface.periodic (fun D => U (data E) n z q D 0) E.k
  same : ∀ z n q (D : Finset Site), ∃ F : Finset Site,
    F.card = D.card ∧ perimeter F = perimeter D ∧
    U (data E) n z q D 0 = U (data E) n z (E.rep (E.phase q)) F 0

theorem base : TunedStrip.initial (data E) := by
  intro q D f h
  exact ⟨live E.d (E.P 0) _ _ _ _,CellTable.zero E.d (E.P 0) (fun i a => (h _ a).1) q⟩

variable {E} (b : Estimates E)
include b

theorem layer {a : Bool → ℝ} {n : ℕ} {x z : ℝ} (h : a false - a true = x)
    (p : |x| ≤ 1) (u : z ∈ strip x (radius n)) (q : Λ) (Q : Finset Site) :
    StripStep.layer (data E) n x a z q Q := by
  have y : radius n ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity)
  have g : |z| ≤ 2 := by
    have j := abs_sub_le z x 0
    rw [sub_zero,sub_zero] at j
    linarith only [j,SecantRoot.mem.mp u,y,p]
  obtain ⟨R,i,Y,s⟩ := b.field z (n+1) q Q
  have charge := BareCharge.charge E.linear h p u (b.bare q R (n+1))
  have d : 0 ≤ E.G := zero_le_one.trans E.linear.nn
  have k : E.G*radius n*((n+1:ℕ):ℝ) ≤ E.G := by
    rw [mul_assoc,radius,div_mul_cancel₀ _ (by positivity),mul_one]
  let t := E.fields z
  obtain ⟨read,j⟩ := E.binary
  let w : AreaStep.Step W Λ Ω E.m E.v E.r (family E.d (E.P z) n) q (a ∘ E.phase)
      (U (data E) (n+1) z q) (E.G * radius n) E.G E.B 40
      (ShapeRecord.rate A) (data E).L E.τ E.j Q :=
    { Γ := Tile M q R (n+1)
      Ξ := ShapeRecord.Shape A
      G := CellGas.model (E.P z) q R (n+1)
      T := CellGas.mark (E.P z)
      Y := Y
      s := ShapeRecord.record
      n := ShapeRecord.index
      F := fun e => fill e.1
      system := CellGas.system _ _ _ t
      localHull := CellGas.nearby _ _ _ _
      layout := ShapeRecord.layout j _ _ _ _
      length := b.tau
      scale := b.cost
      cost := CellGas.bound t (cost_bound E.linear b.scale g q)
      neutral := s
      small := b.small
      room := b.room
      surgery := CellPeel.surgery E.d t (mul_nonneg d (SecantRoot.positive n).le) k charge
      exact := fun D v _ f => CellPartition.exact _ E.d (v.trans i) (fun _ e => (f _ e).1) _ _ }
  refine ⟨w,?_,fun t _ => CellShift.tilt E.linear E.d q i (n+1) z t⟩
  intro e
  rw [← e]
  exact TileComparison.trim (E.P z) E.d n i q

theorem tests : TunedStrip.admissible (data E) := by
  intro n x a _ h p
  exact ⟨fun _ t => CellShift.near E.linear E.d E.m E.v E.r t,
    fun z _ q D f _ => live E.d (E.P z) _ q D f,fun z _ => b.period z (n+1),
    fun z _ => b.same z (n+1),fun z u => layer b h p u⟩

omit b in
theorem stable (E : Input M W Ω) : FinalPressure.stable (data E) := by
  intro w _ q D f _ n e
  have h : (family E.d (E.P w) n q D f).states =
      (family E.d (E.P w) D.card q D f).states := by
    ext y
    rw [entry,entry]
    refine exists_congr (fun x => and_congr_left fun _ => ⟨?_,fun v => TileComparison.bigger v e⟩)
    rintro ⟨a,h,L,p,b⟩
    exact ⟨a,h,L,p,fun S m => ⟨(b S m).1,card_le_card (b S m).1⟩⟩
  change logSum (family E.d (E.P w) n q D f) = logSum (family E.d (E.P w) D.card q D f)
  rw [logSum,h]
  rfl

theorem pressure : ∃ w u : ℝ, |w| ≤ 8*η (data E) ∧
    ∀ q D f, StaticField.allowed E.m E.v E.r D f →
      |FinalPressure.restored (data E) w q D f - D.card*u| ≤ E.c*perimeter D :=
  FinalPressure.pressure b.rates (tests b) (stable E) (base E)

end Dipolar.CellTest
