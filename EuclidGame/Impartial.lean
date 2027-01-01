module

public import EuclidGame.Defs
import Mathlib.Data.Nat.Bitwise

/-!
# Two facts about impartial games
-/

@[expose] public section

namespace EuclidGame

variable {α : Type*} {move : α → α → Prop}

/-- Let `W` be a property of positions such that from a position with `W` some move leads to one
without `W`, and from a position without `W` every move leads to one with `W`. If the game always
ends, as `size` shows, then the positions with `W` are those that the player to move wins. -/
theorem wins_iff_of_forall {W : α → Prop} (size : α → ℕ)
    (hsize : ∀ p q, move p q → size q < size p)
    (h₁ : ∀ p, W p → ∃ q, move p q ∧ ¬ W q) (h₂ : ∀ p, ¬ W p → ∀ q, move p q → W q) (p : α) :
    Wins move p ↔ W p := by
  constructor
  · intro h
    induction h with
    | @intro p q hq _ ih =>
      by_contra hp
      obtain ⟨r, hr, hr'⟩ := h₁ q (h₂ p hp q hq)
      exact hr' (ih r hr)
  · intro hp
    induction hn : size p using Nat.strong_induction_on generalizing p with
    | _ n ih =>
      subst hn
      obtain ⟨q, hq, hq'⟩ := h₁ p hp
      exact .intro hq fun r hr =>
        ih _ ((hsize q r hr).trans (hsize p q hq)) r (h₂ q hq' r hr) rfl

/-- The bitwise XOR of the values `g p` for the positions `p` in a list. -/
def xorSum (g : α → ℕ) (L : List α) : ℕ := (L.map g).foldr (· ^^^ ·) 0

/-- **Who wins a sum of games.** Suppose that the game always ends, as `size` shows, that no move preserves
the value `g`, and that from `p` every value below `g p` can be reached. Then the player to move wins
the games in the list `L`, played side by side, if and only if the XOR of their values is not zero.
All games in the list have the same rules. -/
theorem wins_sumMove_iff {g : α → ℕ} (size : α → ℕ) (hsize : ∀ p q, move p q → size q < size p)
    (hne : ∀ p q, move p q → g q ≠ g p) (hex : ∀ p, ∀ n < g p, ∃ q, move p q ∧ g q = n)
    (L : List α) : Wins (SumMove move) L ↔ xorSum g L ≠ 0 := by
  have hne' : ∀ L M, SumMove move L M → xorSum g M ≠ xorSum g L := by
    intro L M h
    induction h with
    | head L h =>
      exact fun e => hne _ _ h (by
        simpa [xorSum, Nat.xor_assoc] using congrArg (· ^^^ xorSum g L) e)
    | tail p h ih =>
      exact fun e => ih (by simpa [xorSum, ← Nat.xor_assoc] using congrArg (g p ^^^ ·) e)
  have hex' : ∀ L, ∀ n < xorSum g L, ∃ M, SumMove move L M ∧ xorSum g M = n := by
    intro L
    induction L with
    | nil => simp [xorSum]
    | cons p L ih =>
      intro n hn
      change n < g p ^^^ xorSum g L at hn
      rcases Nat.lt_xor_cases hn with h | h
      · obtain ⟨q, hq, hq'⟩ := hex p _ h
        refine ⟨q :: L, .head L hq, ?_⟩
        change g q ^^^ xorSum g L = n
        rw [hq', Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      · obtain ⟨M, hM, hM'⟩ := ih _ h
        refine ⟨p :: M, .tail p hM, ?_⟩
        change g p ^^^ xorSum g M = n
        rw [hM', Nat.xor_comm n, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  refine wins_iff_of_forall (W := fun L => xorSum g L ≠ 0) (fun L => (L.map size).sum) ?_ ?_ ?_ L
  · intro L M h
    induction h with
    | head L h => simpa using hsize _ _ h
    | tail p h ih => simpa using ih
  · intro L hL
    obtain ⟨M, hM, hM'⟩ := hex' L 0 (Nat.pos_of_ne_zero hL)
    exact ⟨M, hM, fun h => h hM'⟩
  · intro L hL M hM
    rw [not_not] at hL
    exact hL ▸ hne' L M hM

end EuclidGame
