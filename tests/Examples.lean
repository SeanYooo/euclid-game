module

import EuclidGame
import EuclidGame.Original
meta import EuclidGame.Value

/-!
# Tests

The functions below play the games by brute force, straight from the rules and without the theorems.
Every `#guard` runs when this file is built, and the build fails if one of them is false. The ranges
are small because nothing is stored between calls; `brute_force.py` covers larger ones.
-/

namespace EuclidGame.Tests

/-- All results of subtracting a positive multiple of `x` from `y` that are at least `low`. -/
def reduce (low x y : ℕ) : List ℕ :=
  (List.range y).filter fun z => low ≤ z && (y - z) % x == 0

/-- The positions reached in one move, if no number may go below `low`. -/
def options (low : ℕ) (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  if p.1 = 0 ∨ p.2 = 0 then [] else
    (reduce low p.1 p.2).map (p.1, ·) ++ (reduce low p.2 p.1).map (·, p.2)

/-- The least natural number that is not in the list. -/
def mex (L : List ℕ) : ℕ := ((List.range (L.length + 1)).find? (· ∉ L)).getD 0

/-- The Sprague-Grundy value, computed from the rules. `fuel` bounds the length of the game. -/
def bruteGrundy : ℕ → ℕ × ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, p => mex ((options 1 p).map (bruteGrundy fuel))

/-- Whether the player to move wins, computed from the rules. -/
def bruteWins {α : Type} (options : α → List α) : ℕ → α → Bool
  | 0, _ => false
  | fuel + 1, p => (options p).any fun q => !bruteWins options fuel q

/-- The moves when several games are played side by side. -/
def sumOptions : List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | [] => []
  | p :: L => (options 1 p).map (· :: L) ++ (sumOptions L).map (p :: ·)

/-- All positions with both numbers between `1` and `n`. -/
def positions (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun x => (List.range n).map fun y => (x + 1, y + 1)

/-- `φ * a < b` for natural numbers `a` and `b`, without real numbers: it says that
`√5 * a < 2 * b - a`. -/
def ratioExceeds (a b : ℕ) : Bool := a < 2 * b && 5 * a ^ 2 < (2 * b - a) ^ 2

-- The rules: from `(5, 16)` one can reach `(5, 11)`, `(5, 6)` and `(5, 1)`, and `(5, 5)` is final.
#guard options 1 (5, 16) = [(5, 1), (5, 6), (5, 11)]
#guard options 1 (16, 5) = [(1, 5), (6, 5), (11, 5)]
#guard options 1 (5, 5) = []
#guard options 1 (3, 6) = [(3, 3)]
#guard options 0 (3, 6) = [(3, 0), (3, 3)]
#guard options 0 (5, 0) = []

-- The value formula.
#guard (positions 12).all fun p => bruteGrundy 12 p = value p.1 p.2

-- The winning criterion.
#guard (positions 12).all fun p =>
  bruteWins (options 1) 12 p = ratioExceeds (min p.1 p.2) (max p.1 p.2)

-- Two and three games side by side.
#guard (positions 4).all fun p => (positions 4).all fun q =>
  bruteWins sumOptions 8 [p, q] = (value p.1 p.2 ^^^ value q.1 q.2 != 0)
#guard (positions 3).all fun p => (positions 3).all fun q => (positions 3).all fun r =>
  bruteWins sumOptions 9 [p, q, r] =
    (value p.1 p.2 ^^^ value q.1 q.2 ^^^ value r.1 r.2 != 0)

-- The original rules, by which a number may reach zero.
#guard (positions 12).all fun p => bruteWins (options 0) 14 p =
  (p.1 = p.2 || ratioExceeds (min p.1 p.2) (max p.1 p.2))

/-! The theorems themselves at particular positions. -/

/-- Nivasch's example. -/
example : grundy (5, 16) = 2 := by rw [grundy_eq_div]; rfl

/-- Equal numbers: no move is possible. -/
example (x : ℕ+) : grundy (x, x) = 0 := (grundy_eq_value _).trans (value_self x)

example (x : ℕ+) : ¬ Wins Move (x, x) := by
  rw [wins_iff]
  have : (0 : ℝ) < x := by exact_mod_cast x.pos
  simpa using le_mul_of_one_le_left this.le Real.one_lt_goldenRatio.le

/-- The smallest number, `1`: the value of `(1, y)` is `y - 1`. -/
example : grundy (1, 1) = 0 := by rw [grundy_eq_div]; rfl
example : grundy (1, 2) = 1 := by rw [grundy_eq_div]; rfl
example : grundy (1, 100) = 99 := by rw [grundy_eq_div]; rfl

/-- Consecutive Fibonacci numbers have ratios close to the golden ratio, on either side. -/
example : grundy (5, 8) = 0 := by rw [grundy_eq_div]; rfl
example : grundy (8, 13) = 1 := by rw [grundy_eq_div]; rfl

/-- No games at all: the player to move loses. -/
example : ¬ Wins (SumMove Move) [] := by simp [wins_sum_iff]

/-- Two equal games cancel. -/
example (p : ℕ+ × ℕ+) : ¬ Wins (SumMove Move) [p, p] := by simp [wins_sum_iff]

/-- The two rule sets differ when the numbers are equal. -/
example (x : ℕ) (hx : 0 < x) : Wins OriginalMove (x, x) := (wins_original_iff hx hx).2 (.inl rfl)

end EuclidGame.Tests
