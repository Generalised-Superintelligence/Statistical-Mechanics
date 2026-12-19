module

public import Thermal.HullScore

/-!
# Conditioning on the objects visible outside a region

A shared object retains its full decoration. Therefore the exterior
fixes exactly the obstructions to the remaining placements, together
with their contribution to the source on the remaining sites.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullCut Thermal.HullScore
namespace Thermal.CutWeights

variable {I Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq I]
variable (G : Model I Γ) (Q D : Finset I)

def fiber (O : Finset Γ) := (plans G Q).filter fun A => outer G D A = O

def weight (O : Finset Γ) :=
  exp (score G 0 O) * Z G (free G D O) (influence G O) / Z G Q 0

variable {G Q D} {O : Finset Γ}

theorem allowed (e : (fiber G Q D O).Nonempty) :
    G.legal Q O ∧ ∀ g ∈ O, ¬G.body g ⊆ D := by
  obtain ⟨A,b⟩ := e
  obtain ⟨m,rfl⟩ := mem_filter.mp b
  exact ⟨exterior ((mem G).mp m),fun _ v => outside v⟩

theorem reindex (s : D ⊆ Q) (e : (fiber G Q D O).Nonempty) (f : Finset Γ → ℝ) :
    ∑ A ∈ fiber G Q D O, f A =
      ∑ B ∈ plans G (free G D O), f (O ∪ B) := by
  obtain ⟨v,n⟩ := allowed e
  symm
  refine sum_bij (fun B _ => O ∪ B) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro B b
    have r := (mem G).mp b
    exact mem_filter.mpr ⟨(mem G).mpr (HullCut.insert s v r),(unpack n r).1⟩
  · intro A a B b k
    have r := congrArg (inner G D) k
    rwa [(unpack n ((mem G).mp a)).2,(unpack n ((mem G).mp b)).2] at r
  · intro A a
    obtain ⟨b,rfl⟩ := mem_filter.mp a
    exact ⟨inner G D A,(mem G).mpr (inside ((mem G).mp b)),parts G D A⟩

theorem point {B : Finset Γ} (u : ∀ g ∈ O, ¬G.body g ⊆ D)
    (q : G.legal (free G D O) B) (Q : Finset I) :
    prob G Q 0 (O ∪ B) = weight G Q D O * prob G (free G D O) (influence G O) B := by
  have a : Disjoint O B := disjoint_left.mpr fun k v t =>
    u k v ((q.1 k t).trans (HullCut.subset ..))
  have z := (positive G (free G D O) (influence G O)).ne'
  rw [prob,HullScore.sum G a,exp_add,weight,prob]
  field_simp

theorem conditional (s : D ⊆ Q) (e : (fiber G Q D O).Nonempty) (f : Finset Γ → ℝ) :
    ∑ A ∈ fiber G Q D O, prob G Q 0 A * f (inner G D A) =
      weight G Q D O * HullGas.expect G (free G D O) (influence G O) f := by
  rw [reindex s e,HullGas.expect,mul_sum]
  apply sum_congr rfl
  intro B b
  have v := (allowed e).2
  have q := (mem G).mp b
  rw [point v q,(unpack v q).2,mul_assoc]

theorem probability (s : D ⊆ Q) (e : (fiber G Q D O).Nonempty) :
    ∑ A ∈ fiber G Q D O, prob G Q 0 A = weight G Q D O := by
  simpa only [HullGas.expect,mul_one,unit] using conditional s e (fun _ => 1)

theorem log_prob (D : Finset I) {A : Finset Γ} (l : G.legal Q A) :
    -log (prob G Q 0 A) + log (weight G Q D (outer G D A)) =
      log (Z G (free G D (outer G D A)) (influence G (outer G D A))) -
        score G (influence G (outer G D A)) (inner G D A) := by
  have e := point (D := D) (O := outer G D A) (fun _ v => outside v) (inside l) Q
  rw [parts] at e
  have b : 0 < weight G Q D (outer G D A) :=
    div_pos (mul_pos (exp_pos _) (positive ..)) (positive ..)
  rw [e,log_mul b.ne' (live ..).ne']
  conv_lhs => arg 1; arg 1; arg 2; rw [prob,log_div (exp_pos _).ne' (positive ..).ne',log_exp]
  ring

end Thermal.CutWeights
