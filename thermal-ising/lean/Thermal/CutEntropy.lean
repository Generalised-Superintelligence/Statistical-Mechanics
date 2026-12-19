module

public import Thermal.SharedCode

/-!
# Exact conditional entropy at a cut

Entropy is computed on the random site labels. Reading every label
recovers the list of decorated hulls. Reading the complement recovers
the list of all objects that fail to lie entirely inside.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullCut
open Thermal.HullScore Thermal.CutWeights Thermal.SharedCode
namespace Thermal.CutEntropy

variable {I Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq I]
variable {G : Model I Γ} {Q D : Finset I}

omit [Fintype Γ] [DecidableEq Γ] in
theorem nothing {A : Finset Γ} : outer G ∅ A = A := by
  ext g
  simp only [outer,mem_filter]
  exact ⟨And.left,fun h => ⟨h,fun e => (G.live g).ne_empty (subset_empty.mp e)⟩⟩

theorem full (A : ↥(plans G Q)) :
    Observation.mass (reads G Q) (law G Q) Q A = prob G Q 0 A := by
  have e : Observation.cell (reads G Q) Q A = {A} := by
    ext B
    have r := detects (D := ∅) ((mem G).mp B.property) ((mem G).mp A.property)
    rw [sdiff_empty,nothing,nothing] at r
    rw [Observation.mem,mem_singleton]
    exact r.trans Subtype.val_inj
  rw [Observation.mass,e,sum_singleton]
  rfl

theorem observed (s : D ⊆ Q) (A : ↥(plans G Q)) :
    Observation.mass (reads G Q) (law G Q) (Q \ D) A = weight G Q D (outer G D A) := by
  classical
  have b : (fiber G Q D (outer G D A)).Nonempty :=
    ⟨_,mem_filter.mpr ⟨A.property,rfl⟩⟩
  rw [← probability s b,Observation.mass]
  have e : Observation.cell (reads G Q) (Q \ D) A =
      univ.filter (fun B : ↥(plans G Q) => outer G D B = outer G D A) := by
    ext B
    rw [Observation.mem,mem_filter, and_iff_right (mem_univ _)]
    exact detects ((mem G).mp B.property) ((mem G).mp A.property)
  rw [e,sum_filter,fiber,sum_filter]
  exact sum_attach (plans G Q) (fun B => if outer G D B = outer G D A then prob G Q 0 B else 0)

def K (G : Model I Γ) (D : Finset I) (O : Finset Γ) :=
  log (Z G (HullCut.free G D O) (influence G O))

def cross (G : Model I Γ) (D : Finset I) (A : Finset Γ) :=
  total (influence G (outer G D A)) (inner G D A)

def description (G : Model I Γ) (D : Finset I) (A : Finset Γ) :=
  K G D (outer G D A) - score G 0 (inner G D A) - cross G D A

theorem point (s : D ⊆ Q) (A : ↥(plans G Q)) :
    -log (Observation.mass (reads G Q) (law G Q) Q A) -
    (-log (Observation.mass (reads G Q) (law G Q) (Q \ D) A)) = description G D A := by
  rw [full,observed s,sub_neg_eq_add,log_prob D ((mem G).mp A.property)]
  have h := affine G 0 (influence G (outer G D A)) 1 (inner G D A)
  have e (f : Γ → ℝ) : shift 0 f 1 = f := by ext; simp [shift]
  rw [e,one_mul] at h
  rw [description,K,cross,h,sub_add_eq_sub_sub]

theorem exact (s : D ⊆ Q) :
    entropy G Q Q - entropy G Q (Q \ D) = HullGas.expect G Q 0 (description G D) := by
  rw [entropy,entropy,Observation.info,Observation.info,← sum_sub_distrib]
  simp only [← mul_sub,point s]
  exact sum_attach (plans G Q) (fun A => prob G Q 0 A * description G D A)

end Thermal.CutEntropy
