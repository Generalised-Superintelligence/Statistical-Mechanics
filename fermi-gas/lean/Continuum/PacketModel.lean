module

public import Continuum.PhaseFamily

/-!
# An algebra for comparing operators on wave packets
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace FourierTransform
open scoped ComplexConjugate InnerProductSpace FourierTransform SchwartzMap Classical Pointwise
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (mark)
open Continuum.FourierRows (phase wave)
open Metric
open Continuum.WholeSpace (Full translate reflect angular frequency modulate)
open Continuum.BoundedMultiplier (op Bound)
open Continuum.SpatialCut (cut)
open Continuum.FrequencyCut (band moved)
open Continuum.BandSupport (InBand)
open scoped ENNReal
open Continuum.BallMean (smooth mass)
open Continuum.Rates (Scale Poly Rapid)
open Continuum.SmoothFamily (Movable)
open Continuum.MultiplierFamily (Spatial)
open Continuum.RegularPacket (Regular)
open Continuum.HardySplit (lower)
open Continuum.HardyLog (Data part first)
open Continuum.LipFamily (LipschitzOn)
open Continuum.FlatPhase (spin rotation)
open Continuum.FlatResponse (response)
namespace Continuum.PacketModel

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {b : Scale} {f g : ℕ → Full E} {a : ℕ → E}
variable {U V : ℕ → Set E} {p q : ℕ → ℝ} {c : ℕ → ℂ}

variable {A B : ℕ → Full E →L[ℂ] Full E}

variable {ν : ℕ → E} {s : ℕ → ℝ}

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {J : ℕ → Full E →L[ℂ] H} {L R : ℕ → H →L[ℂ] H}

def Preserves (b : Scale) (A : ℕ → Full E →L[ℂ] Full E) : Prop :=
  ∀ {f}, Regular b f → Regular b (fun i => A i (f i))

structure Models (b : Scale) (J : ℕ → Full E →L[ℂ] H)
    (L : ℕ → H →L[ℂ] H) (A : ℕ → Full E →L[ℂ] Full E) : Prop where
  size : Poly b L
  stable : Preserves b A
  error : ∀ {f}, Regular b f →
    Rapid b (fun i => L i (J i (f i)) - J i (A i (f i)))

theorem Preserves.identity (b : Scale) : Preserves (E := E) b (fun _ => 1) := fun h => h

theorem Preserves.spatial (h : Spatial b A) : Preserves b A :=
  fun g => g.spatial h

theorem Preserves.band (b : Scale) (h : ∀ i, MeasurableSet (U i)) :
    Preserves b (fun i => band (U i)) := fun g => g.projection h

theorem Preserves.mul (h : Preserves b A) (k : Preserves b B) :
    Preserves b (fun i => A i * B i) := fun g => h (k g)

theorem Preserves.add (h : Preserves b A) (k : Preserves b B) :
    Preserves b (fun i => A i + B i) := fun g => (h g).add (k g)

theorem Preserves.sub (h : Preserves b A) (k : Preserves b B) :
    Preserves b (fun i => A i - B i) := fun g => (h g).sub (k g)

theorem Preserves.smul (h : Preserves b A) (p : Poly b c) :
    Preserves b (fun i => c i • A i) := fun g => (h g).smul p

omit [CompleteSpace H]

theorem exact_model (h : Poly b L) (k : Preserves b A)
    (t : ∀ i f, L i (J i f) = J i (A i f)) : Models b J L A := by
  refine ⟨h,k,fun {f} _ => ?_⟩
  simp only [t,sub_self]
  exact Rates.Rapid.zero _

theorem Models.identity (b : Scale) (J : ℕ → Full E →L[ℂ] H) :
    Models b J (fun _ => 1) (fun _ => 1) :=
  exact_model (Rates.Poly.constant _ _) (Preserves.identity _) (fun _ _ => rfl)

theorem Models.add (h : Models b J L A) (k : Models b J R B) :
    Models b J (fun i => L i + R i) (fun i => A i + B i) := by
  refine ⟨h.size.add k.size,Preserves.add h.stable k.stable,fun {f} g => ?_⟩
  refine ((h.error g).add (k.error g)).congr (Eventually.of_forall fun _ => ?_)
  simp only [add_apply,map_add]
  abel

theorem Models.sub (h : Models b J L A) (k : Models b J R B) :
    Models b J (fun i => L i - R i) (fun i => A i - B i) := by
  refine ⟨h.size.sub k.size,Preserves.sub h.stable k.stable,fun {f} g => ?_⟩
  refine ((h.error g).sub (k.error g)).congr (Eventually.of_forall fun _ => ?_)
  simp only [sub_apply,map_sub]
  abel

theorem Models.smul (h : Models b J L A) (p : Poly b c) :
    Models b J (fun i => c i • L i) (fun i => c i • A i) := by
  refine ⟨p.smul h.size,Preserves.smul h.stable p,fun {f} g => ?_⟩
  refine ((h.error g).smul_right p).congr (Eventually.of_forall fun _ => ?_)
  simp only [_root_.smul_apply,map_smul,smul_sub]

theorem Models.mul (h : Models b J L A) (k : Models b J R B) :
    Models b J (fun i => L i * R i) (fun i => A i * B i) := by
  refine ⟨h.size.product k.size (Eventually.of_forall fun _ => norm_mul_le _ _),
    Preserves.mul h.stable k.stable,fun {f} g => ?_⟩
  have a : Rapid b (fun i => L i (R i (J i (f i)) - J i (B i (f i)))) :=
    (k.error g).product h.size (Eventually.of_forall fun i =>
      ((L i).le_opNorm _).trans (mul_comm _ _).le)
  refine (a.add (h.error (k.stable g))).congr (Eventually.of_forall fun _ => ?_)
  simp only [map_sub,mul_apply_eq_comp]
  abel

theorem Models.zero (h : Models b J L A) (k : ∀ i, A i = 0) (g : Regular b f) :
    Rapid b (fun i => L i (J i (f i))) := by
  simpa only [k,zero_apply,map_zero,sub_zero] using h.error g

end Continuum.PacketModel
