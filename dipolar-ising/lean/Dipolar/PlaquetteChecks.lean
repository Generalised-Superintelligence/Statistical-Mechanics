import Std

/-!
Discrete facts for the first stripe crossing, the energy cost of odd squares,
recovery from a boundary and parity bits, and the anisotropic extension.
No assertion about integrals, Gibbs measures or Fourier estimates is made here.
-/

namespace PlaquetteChecks

def s (a : Bool) : Int := if a then 1 else -1

def x2 (a b c d : Bool) : Int := s a * s b + s c * s d
def y2 (a b c d : Bool) : Int := s a * s c + s b * s d
def p (a b c d : Bool) : Int := s a + s b + s c + s d
def z (a b c d : Bool) : Int := s a - s b - s c + s d
def r (a b c d : Bool) : Int := s a * s d - s b * s c
def odd (a b c d : Bool) : Bool := a ^^ b ^^ c ^^ d

theorem plaquette_expansion (a b c d : Bool) :
    (p a b c d)^2 = 4 + 2 * (x2 a b c d + y2 a b c d + s a*s d + s b*s c) ∧
    (z a b c d)^2 = 4 + 2 * (-x2 a b c d - y2 a b c d + s a*s d + s b*s c) ∧
    (p a b c d) * (z a b c d) = 2 * r a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem odd_square_cost (a b c d : Bool) :
    (odd a b c d = true ↔ s a * s b * s c * s d = -1) ∧
    (odd a b c d = true ↔ (p a b c d)^2 = 4) ∧
    (odd a b c d = true ↔ (z a b c d)^2 = 4) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem square_cases (a b c d : Bool) :
    (-2 ≤ x2 a b c d ∧ x2 a b c d ≤ 2 ∧ -2 ≤ y2 a b c d ∧ y2 a b c d ≤ 2) ∧
    ((p a b c d)^2 = 0 ∧ r a b c d = 0 ∨
     (p a b c d)^2 = 4 ∧ x2 a b c d = 0 ∧ y2 a b c d = 0 ∧
       (r a b c d = 2 ∨ r a b c d = -2) ∨
     (p a b c d)^2 = 16 ∧ y2 a b c d = 2 ∧ r a b c d = 0) ∧
    ((z a b c d)^2 = 0 ∧ r a b c d = 0 ∨
     (z a b c d)^2 = 4 ∧ x2 a b c d = 0 ∧ y2 a b c d = 0 ∧
       (r a b c d = 2 ∨ r a b c d = -2) ∨
     (z a b c d)^2 = 16 ∧ x2 a b c d = -2 ∧ r a b c d = 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem recover_corner (a b c d : Bool) : (a ^^ b ^^ c ^^ odd a b c d) = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def block (f : Nat → Nat → Bool) (i j : Nat) : Bool :=
  odd (f i j) (f (i+1) j) (f i (j+1)) (f (i+1) (j+1))

/-- The row and column on the boundary and the internal odd bits determine
    all spins in an arbitrary finite rectangle. -/
theorem decode (w h : Nat) (f g : Nat → Nat → Bool)
    (row : ∀ i, i < w → f i 0 = g i 0)
    (col : ∀ j, j < h → f 0 j = g 0 j)
    (par : ∀ i j, i+1 < w → j+1 < h → block f i j = block g i j) :
    ∀ i j, i < w → j < h → f i j = g i j := by
  intro i
  induction i with
  | zero => exact fun j _ hj => col j hj
  | succ i prev =>
    intro j
    induction j with
    | zero => exact fun hi _ => row (i+1) hi
    | succ j curr =>
      intro hi hj
      calc
        f (i+1) (j+1) = (f i j ^^ f (i+1) j ^^ f i (j+1) ^^ block f i j) :=
            (recover_corner _ _ _ _).symm
        _ = (g i j ^^ g (i+1) j ^^ g i (j+1) ^^ block g i j) := by
            rw [par i j hi hj, prev j (by omega) (by omega), curr hi (by omega),
              prev (j+1) (by omega) hj]
        _ = g (i+1) (j+1) := recover_corner _ _ _ _

/-- n is twice the nearest-neighbour spin overlap. -/
theorem clipping_cost (n : Int) (a : -2 ≤ n) (b : n ≤ 2) :
    2 * (n - max 0 (min n 1)) ≤ n * (n - 1) ∧
    2 * (max 0 (min n 1) - n) ≤ n * (n - 1) ∧
    -2 * n ≤ n * (n - 1) ∧ 2 * n - 2 ≤ n * (n - 1) ∧
    0 ≤ n * (n - 1) := by
  have casesN : n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases casesN with hn | hn | hn | hn | hn <;> subst n <;> decide

theorem clipped_sign (a b c d : Bool) (A B C D : Int)
    (hA : 1 ≤ A ∧ A ≤ 3) (hB : 1 ≤ B ∧ B ≤ 3)
    (hC : 1 ≤ C ∧ C ≤ 3) (hD : 1 ≤ D ∧ D ≤ 3) :
    0 ≤ (s a + s b + s c + s d) * (A*s a + B*s b + C*s c + D*s d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [s] <;> omega

section Ring
variable {R : Type} [Lean.Grind.CommRing R]

/-- The two exchange decompositions, scaled by four. X,Y are edge averages,
    A,B are products on the diagonals. -/
theorem exchange_split (t g u v X Y A B : R) :
    4*(-(t+g)*X-(t-g)*Y+u*A+v*B) =
        -4*(t+g+u+v)*(X+Y) + (u+v)*(4+4*(X+Y)+2*(A+B)) +
        2*(u-v)*(A-B) + 8*g*(1+Y) - 4*(u+v+2*g) ∧
    4*(-(t+g)*X-(t-g)*Y+u*A+v*B) =
        -4*(t-g-u-v)*(X+Y) + (u+v)*(4-4*(X+Y)+2*(A+B)) +
        2*(u-v)*(A-B) + 8*g*(1-X) - 4*(u+v+2*g) := by
  constructor <;> grind

end Ring
end PlaquetteChecks

#print axioms PlaquetteChecks.plaquette_expansion
#print axioms PlaquetteChecks.odd_square_cost
#print axioms PlaquetteChecks.square_cases
#print axioms PlaquetteChecks.recover_corner
#print axioms PlaquetteChecks.decode
#print axioms PlaquetteChecks.clipping_cost
#print axioms PlaquetteChecks.clipped_sign
#print axioms PlaquetteChecks.exchange_split
