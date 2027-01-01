module

public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.PNat.Basic

/-!
# The game Euclid: definitions

These are the definitions of `Challenge.lean`, word for word.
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

end EuclidGame
