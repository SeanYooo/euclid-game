module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Order.Lattice.Nat

/-!
# The game Euclid: reference statements

Two players start with two positive integers and take turns. A move subtracts a positive multiple of
one number from the other, and the result must still be positive. A player who cannot move loses.

* `grundy_eq_floor`, `grundy_eq_div`: the Sprague-Grundy value of a position. This is Theorem 1 of
  G. Nivasch, *The Sprague-Grundy function of the game Euclid*, Discrete Math. 306 (2006).
* `wins_iff`: the player to move wins if and only if the larger number is more than the golden ratio
  times the smaller one.
* `wins_sum_iff`: several games played side by side.

The `sorry`s are intentional placeholders. The proofs are in `EuclidGame.lean`.
-/

@[expose] public section

namespace EuclidGame

/-- `Wins move p` says that the player about to move from `p` can force a win, when two players
alternately follow the relation `move` and a player who cannot move loses: there is a move to some
`q` such that, whatever the opponent answers, the first player can again force a win. -/
inductive Wins {α : Type*} (move : α → α → Prop) : α → Prop
  | intro {p q : α} (hq : move p q) (h : ∀ r, move q r → Wins move r) : Wins move p

/-- The moves of the game Euclid. A position is a pair of positive integers, and a move subtracts
from one of them a positive multiple of the other, so that the result is still positive. This is
only possible if the number being reduced is the larger one. -/
def Move (p q : ℕ+ × ℕ+) : Prop :=
  ∃ k : ℕ+, (q.1 = p.1 ∧ q.2 + k * p.1 = p.2) ∨ (q.2 = p.2 ∧ q.1 + k * p.2 = p.1)

/-- Every move makes the sum of the two numbers smaller, so the game ends. -/
theorem Move.add_lt_add {p q : ℕ+ × ℕ+} (h : Move p q) :
    (q.1 + q.2 : ℕ) < p.1 + p.2 := by
  obtain ⟨k, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := h
  · rw [h₁, ← h₂, PNat.add_coe]
    exact Nat.add_lt_add_left (Nat.lt_add_of_pos_right (k * p.1).pos) _
  · rw [h₁, ← h₂, PNat.add_coe]
    exact Nat.add_lt_add_right (Nat.lt_add_of_pos_right (k * p.2).pos) _

/-- The Sprague-Grundy value of a position: the least natural number that is not the value of any
position that can be reached in one move. -/
noncomputable def grundy (p : ℕ+ × ℕ+) : ℕ :=
  sInf {n | ∀ q, ∀ _ : Move p q, grundy q ≠ n}
termination_by (p.1 + p.2 : ℕ)
decreasing_by exact Move.add_lt_add ‹_›

/-- The moves when several games are played side by side: choose one of them and move in it. -/
inductive SumMove {α : Type*} (move : α → α → Prop) : List α → List α → Prop
  | head {p q : α} (L : List α) (h : move p q) : SumMove move (p :: L) (q :: L)
  | tail (p : α) {L M : List α} (h : SumMove move L M) : SumMove move (p :: L) (p :: M)

/-- **Nivasch's theorem.** The Sprague-Grundy value of `(x, y)` is `|y / x - x / y|`, rounded
down. -/
theorem grundy_eq_floor (x y : ℕ+) : grundy (x, y) = ⌊|(y / x - x / y : ℝ)|⌋₊ := by
  sorry

/-- **The value formula in natural numbers.** The division rounds down. -/
theorem grundy_eq_div (x y : ℕ+) :
    grundy (x, y) = (max x y ^ 2 - min x y ^ 2 : ℕ) / (x * y) := by
  sorry

/-- **The winning criterion.** The player to move wins if and only if the larger number is more than
the golden ratio times the smaller one. -/
theorem wins_iff (x y : ℕ+) :
    Wins Move (x, y) ↔ Real.goldenRatio * min x y < max x y := by
  sorry

/-- **Several games at once.** The player to move wins if and only if the XOR of the Sprague-Grundy
values is not zero. -/
theorem wins_sum_iff (L : List (ℕ+ × ℕ+)) :
    Wins (SumMove Move) L ↔ (L.map grundy).foldr (· ^^^ ·) 0 ≠ 0 := by
  sorry

end EuclidGame
