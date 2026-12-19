module

public import Dipolar.OrbitMixtures
public import Dipolar.StripePeriod
public import Dipolar.TriangleDistance

/-!
# Reading the phase diagram

Each row is expressed using the interval of a width itself. At shared
endpoints this formulation automatically inserts both neighboring
widths. The shift of origin and the orientation are arbitrary.
-/

@[expose] public section
noncomputable section
open Set Dipolar.Stationary Dipolar.LinePhase Dipolar.Moments
open Dipolar.Board (Phase)
open Dipolar.AxialSum (along)
open Dipolar.PlaneKernel (Site)
open Dipolar.UniformRun (first)

namespace Dipolar.PatternTable

variable {h k : ℕ} {J : ℝ} {x : Config} {alt : Bool}

def sample (alt : Bool) (p : 0 < k) (v : Bool) (y : Phase k) : Config :=
  if alt then Board.sample p v 1 y else StripeGeometry.sample p v y

def shapes (alt : Bool) (k : ℕ) (x : Config) :=
  ∃ p : 0 < k, ∃ v y, x = sample alt p v y

def family (alt : Bool) (J : ℝ) (x : Config) :=
  ∃ k, band alt J k ∧ shapes alt k x

def listed (J : ℝ) := family (decide (J < threshold)) J

theorem interval (w : band alt J h) (p : 0 < k) : tie alt J h k ↔ band alt J k := by
  constructor
  · rintro (rfl|⟨rfl,e⟩|⟨rfl,e⟩)
    · exact w
    · exact ⟨p,Or.inr (le_trans ((crossing_order alt).monotone (Nat.sub_le k 1)) e.ge),e.le⟩
    · exact ⟨p,Or.inr e.ge,le_trans e.le ((crossing_order alt).monotone (Nat.le_succ _))⟩
  · intro b
    exact (LinePhase.compare w p).2.mp
      (le_antisymm (LinePhase.compare w p).1 (LinePhase.compare b w.1).1)

theorem max_width (w : band alt J h) (b : band alt J k) : k ≤ h+1 := by
  rcases (interval w b.1).mpr b with e|⟨e,_⟩|⟨e,_⟩ <;> omega

theorem finite (w : band alt J h) : {x | family alt J x}.Finite := by
  have a : (⋃ k ∈ Icc 1 (h+1), ⋃ p : 0 < k, ⋃ v : Bool, Set.range (sample alt p v)).Finite :=
    (Set.finite_Icc _ _).biUnion fun _ _ => Set.finite_iUnion fun _ =>
      Set.finite_iUnion fun _ => Set.finite_range _
  apply a.subset
  rintro _ ⟨k,b,p,v,y,rfl⟩
  simp only [Set.mem_iUnion]
  exact ⟨k,⟨p,max_width w b⟩,p,v,y,rfl⟩

theorem closed (alt : Bool) (J : ℝ) : OrbitMixtures.Closed (family alt J) := by
  rintro _ ⟨k,b,p,v,y,rfl⟩ a
  refine ⟨k,b,p,v,?_⟩
  cases alt
  · exact ⟨_,StripeGeometry.translate p v a y⟩
  · exact ⟨_,Board.translate p v 1 a y⟩

theorem ordinary (w : band false J h) : StripeLaw.optimal J h = family false J := by
  funext x
  apply propext
  constructor
  · rintro ⟨k,p,t,v,y,rfl⟩
    exact ⟨k,(interval w p).mp t,p,v,y,rfl⟩
  · rintro ⟨k,b,p,v,y,rfl⟩
    exact ⟨k,p,(interval w p).mpr b,v,y,rfl⟩

theorem staggered (w : band true J h) : CheckerLaw.optimal J h = family true J := by
  funext x
  apply propext
  constructor
  · rintro ⟨v,t⟩
    rcases (BoardOrbit.explicit J h v x).mp t with ⟨e,_⟩|⟨_,k,p,u,y,rfl⟩
    · exact (w.1.ne' e).elim
    exact ⟨k,(interval w p).mp u,p,v,y,rfl⟩
  · rintro ⟨k,b,p,v,y,rfl⟩
    exact ⟨v,(BoardOrbit.explicit _ _ _ _).mpr
      (Or.inr ⟨w.1,k,p,(interval w p).mpr b,y,rfl⟩)⟩

def seed (alt : Bool) (p : 0 < k) (v : Bool) := sample alt p v (first p,true)

theorem translates (alt : Bool) (k : ℕ) (x : Config) :
    shapes alt k x ↔ ∃ p : 0 < k, ∃ v, ∃ a : Site, x = shift a (seed alt p v) := by
  constructor
  · rintro ⟨p,v,y,rfl⟩
    refine ⟨p,v,?_⟩
    cases alt
    · obtain ⟨a,e⟩ := StripePeriod.reach p v y
      exact ⟨a,e.symm⟩
    · obtain ⟨a,e⟩ := BoardOrbit.translates p v (first p,true) y
      exact ⟨a,e.symm⟩
  · rintro ⟨p,v,a,rfl⟩
    refine ⟨p,v,?_⟩
    cases alt
    · exact ⟨_,StripeGeometry.translate p v a _⟩
    · exact ⟨_,Board.translate p v 1 a _⟩

def run (k : ℕ) (i : ℤ) : ℝ := if i % ↑(2*k:ℕ) < (k:ℤ) then 1 else -1

theorem explicit (alt : Bool) (p : 0 < k) (v : Bool) (i j : ℤ) :
    spin (along v i + along (!v) j) (seed alt p v) =
      (if alt then SpectralGap.sign j else 1) * run k i := by
  have g : spin (along v i) (StripePeriod.stripe p v) = run k i := by
    simp [spin,StripePeriod.explicit,StripeGeometry.coord_along,run]
  cases alt
  · have e : Board.coord v (along v i + along (!v) j) = i := by
      cases v <;> simp [Board.coord,along]
    change spin _ (StripePeriod.stripe p v) = 1 * run k i
    rw [one_mul,spin,StripePeriod.explicit,e]
    simp [run]
  · have a := Board.patterned p v 1 (first p,true) i j
    change spin _ (Board.sample p v 1 _) = SpectralGap.sign j * run k i
    rw [a,← g,spin,spin,Board.longitudinal,one_mul,StripePeriod.stripe,
      StripeGeometry.sample,StripeGeometry.coord_along]

end Dipolar.PatternTable
