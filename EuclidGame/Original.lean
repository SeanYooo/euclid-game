module

public import EuclidGame

/-!
# The original rules: a number may reach zero

In the game as A. J. Cole and A. J. T. Davie introduced it (Math. Gazette 53 (1969), 354-357), a
number may be reduced to zero, and the player who does so wins. They showed that from two different
numbers the player to move wins if and only if the larger one is more than the golden ratio times
the smaller one. `wins_original_iff` includes equal numbers, from which the player to move wins at
once.

The Sprague-Grundy values are not always those of the other rules, and are not treated here. They are
given in G. Cairns, N. B. Ho and T. Lengyel, *The Sprague-Grundy function of the real game Euclid*,
Discrete Math. 311 (2011), 457-462.
-/

@[expose] public section

namespace EuclidGame

/-- The moves of the original game: subtract from one of two positive numbers a positive multiple of
the other. The result may be zero, and then no further move is possible, so the player who reaches
zero wins. -/
def OriginalMove (p q : ℕ × ℕ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧
    ∃ k, 0 < k ∧ ((q.1 = p.1 ∧ q.2 + k * p.1 = p.2) ∨ (q.2 = p.2 ∧ q.1 + k * p.2 = p.1))

/-- The positions that the player to move wins by the original rules. -/
def OriginalWinning (p : ℕ × ℕ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧ (p.1 = p.2 ∨ value p.1 p.2 ≠ 0)

theorem OriginalMove.swap {p q : ℕ × ℕ} (h : OriginalMove p q) : OriginalMove p.swap q.swap :=
  have ⟨h₁, h₂, k, hk, h⟩ := h
  ⟨h₂, h₁, k, hk, h.symm⟩

theorem OriginalWinning.swap {p : ℕ × ℕ} (h : OriginalWinning p) : OriginalWinning p.swap :=
  ⟨h.2.1, h.1, h.2.2.imp Eq.symm fun h => by rwa [Prod.fst_swap, Prod.snd_swap, value_comm]⟩

/-- If a position with `value` zero and two different numbers is changed by reducing the second one,
then the result is a winning position. -/
theorem originalWinning_of_reduce {x z k : ℕ} (hx : 0 < x) (hk : 0 < k) (hne : x ≠ z + k * x)
    (h : value x (z + k * x) = 0) : OriginalWinning (x, z) := by
  rcases z.eq_zero_or_pos with rfl | hz
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rcases j.eq_zero_or_pos with rfl | hj
    · simp at hne
    · rw [show 0 + (j + 1) * x = x + j * x by ring] at h
      exact absurd (h.trans (value_self x).symm) (value_ne_value_add hx hx hj)
  · exact ⟨hx, hz, .inr fun h' => value_ne_value_add hx hz hk (h.trans h'.symm)⟩

/-- From a winning position with `x ≤ y` some reduction of `y` leads to a position that is not
winning. -/
theorem exists_originalMove {x y : ℕ} (h : OriginalWinning (x, y)) (hxy : x ≤ y) :
    ∃ q, OriginalMove (x, y) q ∧ ¬ OriginalWinning q := by
  obtain ⟨hx, hy, h⟩ := h
  have hzero (k : ℕ) (hk : 0 < k) (e : k * x = y) :
      ∃ q, OriginalMove (x, y) q ∧ ¬ OriginalWinning q :=
    ⟨(x, 0), ⟨hx, hy, k, hk, .inl ⟨rfl, by simpa using e⟩⟩, fun h => h.2.1.ne rfl⟩
  rcases h with h | h
  · exact hzero 1 one_pos (by simpa using h)
  · obtain ⟨z, k, hk, hz⟩ := exists_reduce (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hxy (Nat.pos_of_ne_zero h)
    replace hk : z + k * x = y := congrArg PNat.val hk
    by_cases e : x = z
    · exact hzero (k + 1) k.val.succ_pos (by rw [← hk, ← e]; ring)
    · exact ⟨(x, z), ⟨hx, hy, k, k.pos, .inl ⟨rfl, hk⟩⟩, fun h => h.2.2.elim e fun h => h hz⟩

/-- **The winning criterion for the original rules.** The player to move wins if and only if
the two numbers are equal or the larger one is more than the golden ratio times the smaller one. -/
theorem wins_original_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    Wins OriginalMove (x, y) ↔ x = y ∨ Real.goldenRatio * min x y < max x y := by
  rw [← value_ne_zero_iff hx hy]
  refine (wins_iff_of_forall (W := OriginalWinning) (fun p => p.1 + p.2) ?_ ?_ ?_ (x, y)).trans ?_
  · rintro p q ⟨h₁, h₂, k, hk, ⟨h, h'⟩ | ⟨h, h'⟩⟩
    · have := Nat.mul_pos hk h₁
      omega
    · have := Nat.mul_pos hk h₂
      omega
  · rintro ⟨x, y⟩ hp
    rcases le_total x y with h | h
    · exact exists_originalMove hp h
    · obtain ⟨q, hq, hq'⟩ := exists_originalMove hp.swap h
      exact ⟨q.swap, hq.swap, fun h => hq' h.swap⟩
  · rintro ⟨x, y⟩ hp ⟨x', y'⟩ ⟨hx, hy, k, hk, ⟨h, h'⟩ | ⟨h, h'⟩⟩
    all_goals dsimp only at hx hy h h'; subst h h'
    · refine originalWinning_of_reduce hx hk (fun h => hp ⟨hx, hy, .inl h⟩) ?_
      by_contra h
      exact hp ⟨hx, hy, .inr h⟩
    · refine (originalWinning_of_reduce hy hk (fun h => hp ⟨hx, hy, .inl h.symm⟩) ?_).swap
      by_contra h
      exact hp ⟨hx, hy, .inr (by rwa [value_comm])⟩
  · simp [OriginalWinning, hx, hy]

end EuclidGame
