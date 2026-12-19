module

public import Dipolar.OrdinaryShift

/-!
# Translation and exchange of the two coordinates

Moving the background also moves the set on which the spins
may differ. The infinite sum, the boundary discrepancy and
the count of unordered flip sets are preserved.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.OpenHamiltonian (coupling)
open Dipolar.PeriodPath (east north)
open Dipolar.EdgeBoundary
open Dipolar.BlockCount (density places)
open scoped Classical
namespace Dipolar.StripeFrame

def axis (v : Bool) : Site ≃ Site := if v then Equiv.prodComm _ _ else Equiv.refl _
def chart (v : Bool) (a : Site) : Site ≃ Site := (Equiv.addRight a).trans (axis v)
def pull (f : Site ≃ Site) (x : Config) : Config := fun i => x (f i)
def region (f : Site ≃ Site) (D : Finset Site) := D.map f.toEmbedding

variable {x y : Config} {D : Finset Site} {v : Bool} {a i : Site} {J : ℝ}

theorem mem (f : Site ≃ Site) : f i ∈ region f D ↔ i ∈ D := by simp [region]

theorem push (f : Site ≃ Site) (g : Agrees D (pull f x) y) :
    Agrees (region f D) x (pull f.symm y) := by
  intro j d
  obtain ⟨i,rfl⟩ := f.surjective j
  simpa only [pull,f.symm_apply_apply] using g i (mt (mem f).mpr d)

theorem cancel (f : Site ≃ Site) (x : Config) : pull f (pull f.symm x) = x := by
  ext; simp [pull]

theorem different (f : Site ≃ Site) (e : y ≠ pull f x) : pull f.symm y ≠ x := by
  intro w
  exact e ((cancel f y).symm.trans (congrArg (pull f) w))

theorem linear (v : Bool) (a i j : Site) : chart v a (i+j) = axis v i + chart v a j := by
  cases v <;> ext <;> simp [chart,axis,add_assoc]

theorem negative (v : Bool) (i : Site) : axis v (-i) = -axis v i := by cases v <;> rfl

theorem kernel (J : ℝ) (v : Bool) (i : Site) : coupling J (axis v i) = coupling J i := by
  cases v
  · rfl
  have z : radiusSq (axis true i) = radiusSq i := by simp [radiusSq,axis,add_comm]
  have u : axis true i ∈ OpenHamiltonian.bonds ↔ i ∈ OpenHamiltonian.bonds := by
    rw [OpenHamiltonian.nearest,OpenHamiltonian.nearest,z]
  simp only [coupling,interaction,OpenHamiltonian.exchange,z,u]

theorem covariance (v : Bool) (a : Site) (D : Finset Site) (x y : Config) (J : ℝ) :
    difference J D (pull (chart v a) x) (pull (chart v a) y) =
      difference J (region (chart v a) D) x y := by
  rw [difference,difference,← (axis v).tsum_eq (fun k => coupling J k * loss _ x y k)]
  congr 1
  apply tsum_congr
  intro k
  rw [kernel,loss,loss,region,sum_map]
  congr 1
  exact sum_congr rfl fun i _ => by
    simp only [term,spin,pull,linear,negative,Equiv.toEmbedding_apply]
    rfl

theorem cost (v : Bool) (a : Site) (D : Finset Site) (x y : Config) (J : ℝ) :
    difference J D (pull (chart v a) x) y =
      difference J (region (chart v a) D) x (pull (chart v a).symm y) := by
  rw [← covariance,cancel]

theorem edges (v : Bool) (a : Site) (D : Finset Site) (k : Site) :
    (exits (region (chart v a) D) (axis v k)).card = (exits D k).card := by
  have t : exits (region (chart v a) D) (axis v k) = region (chart v a) (exits D k) := by
    ext j
    obtain ⟨i,rfl⟩ := (chart v a).surjective j
    rw [mem,exits,exits,mem_filter,mem_filter,mem,add_comm (chart v a i),← linear,mem,add_comm k]
  rw [t,region,card_map]

theorem boundary (v : Bool) (a : Site) (D : Finset Site) :
    perimeter (region (chart v a) D) = perimeter D := by
  cases v
  · have e (k : Site) : (exits (region (chart false a) D) k).card = (exits D k).card :=
      edges false a D k
    simp only [perimeter,e]
  have e := edges true a D
  rw [perimeter,perimeter,← e (east 1),← e (-east 1),← e (north 1),← e (-north 1)]
  simp only [show axis true (east 1) = north 1 from rfl,
    show axis true (north 1) = east 1 from rfl,negative]
  omega

theorem frequency {P : Site → Prop} {ρ : ℝ} (h : BlockCount.density P ρ)
    (v : Bool) (a : Site) : BlockCount.density (P ∘ chart v a) ρ := by
  obtain ⟨C,t⟩ := h
  refine ⟨C,fun D => ?_⟩
  have e : places P (region (chart v a) D) = region (chart v a) (places (P ∘ chart v a) D) := by
    ext j
    obtain ⟨i,rfl⟩ := (chart v a).surjective j
    rw [mem,places,places,mem_filter,mem_filter,mem,Function.comp_apply]
  have q := t (region (chart v a) D)
  rw [e,boundary] at q
  simpa only [region,card_map] using q

theorem seed {w : ℕ} (p : 0 < w) (t v : Bool) :
    PatternTable.seed t p v = pull (axis v) (GibbsEnergy.config (Thermal.StripeSignal.stripe w t)) := by
  funext i
  obtain ⟨k,j,rfl⟩ : ∃ k j, i = AxialSum.along v k + AxialSum.along (!v) j := by
    cases v
    · exact ⟨i.1,i.2,by simp [AxialSum.along]⟩
    · exact ⟨i.2,i.1,by simp [AxialSum.along]⟩
  have g : axis v (AxialSum.along v k + AxialSum.along (!v) j) =
      AxialSum.along false k + AxialSum.along (!false) j := by
    cases v <;> simp [AxialSum.along,axis]
  have e := (PatternTable.explicit t p v k j).trans (GibbsStripes.axial p t false k j).symm
  unfold pull
  rw [g]
  generalize AxialSum.along v k + AxialSum.along (!v) j = a at *
  generalize AxialSum.along false k + AxialSum.along (!false) j = b at *
  change spin a _ = spin b (GibbsEnergy.config (Thermal.StripeSignal.stripe w t)) at e
  unfold spin at e
  cases ha : PatternTable.seed t p v a <;>
    cases hb : GibbsEnergy.config (Thermal.StripeSignal.stripe w t) b <;>
    first | rfl | norm_num [ha,hb] at e

theorem frame {w : ℕ} {t : Bool} (r : PatternTable.shapes t w x) :
    ∃ v a, x = pull (chart v a) (GibbsEnergy.config (Thermal.StripeSignal.stripe w t)) := by
  obtain ⟨p,v,a,h⟩ := (PatternTable.translates ..).mp r
  rw [seed] at h
  exact ⟨v,a,h⟩

end Dipolar.StripeFrame
