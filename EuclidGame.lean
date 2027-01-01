module

public import EuclidGame.Impartial
public import EuclidGame.Value
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The game Euclid

Two players start with two positive integers and take turns. A move subtracts a positive multiple of
one number from the other, and the result must still be positive. A player who cannot move loses,
which happens when the two numbers are equal.

* `grundy_eq_floor`: the Sprague-Grundy value of `(x, y)` is `|y / x - x / y|`, rounded down.
  This is Theorem 1 of G. Nivasch, *The Sprague-Grundy function of the game Euclid*, Discrete Math.
  306 (2006), 2798-2800. `grundy_eq_div` states it in natural numbers.
* `wins_iff`: the player to move wins if and only if the larger number is more than the golden ratio
  times the smaller one.
* `wins_iff_grundy_ne_zero`: the player to move wins if and only if the Sprague-Grundy value is not
  zero.
* `wins_sum_iff`: if several games are played side by side, the player to move wins if and only if
  the XOR of the Sprague-Grundy values is not zero.

`EuclidGame.Original` treats the original rules, by which a number may reach zero.
-/

public section

namespace EuclidGame

/-- A move never preserves the value. -/
theorem value_ne_of_move {p q : ℕ+ × ℕ+} (h : Move p q) : value q.1 q.2 ≠ value p.1 p.2 := by
  obtain ⟨k, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := h
  · rw [h₁, ← h₂, PNat.add_coe, PNat.mul_coe]
    exact (value_ne_value_add p.1.pos q.2.pos k.pos).symm
  · rw [h₁, ← h₂, PNat.add_coe, PNat.mul_coe, value_comm, value_comm _ p.2]
    exact (value_ne_value_add p.2.pos q.1.pos k.pos).symm

/-- If `x ≤ y`, then every value below that of `(x, y)` is reached by reducing `y`. -/
theorem exists_reduce {x y : ℕ+} (h : x ≤ y) {n : ℕ} (hn : n < value x y) :
    ∃ z k : ℕ+, z + k * x = y ∧ value x z = n := by
  obtain ⟨z, hz, hmod, rfl⟩ := exists_modEq_value_eq x.pos y n
  have hzy : z < y := by
    by_contra! hyz
    exact hn.not_ge (value_mono x.pos h hyz)
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hzy.le).1 hmod
  have hk₀ : 0 < k := by
    rcases k.eq_zero_or_pos with rfl | hk₀
    · omega
    · exact hk₀
  lift z to ℕ+ using hz
  lift k to ℕ+ using hk₀
  refine ⟨z, k, PNat.eq ?_, rfl⟩
  rw [PNat.add_coe, PNat.mul_coe, mul_comm, ← hk]
  omega

/-- Every value below that of `p` is reached by a move. -/
theorem exists_move_of_lt {p : ℕ+ × ℕ+} {n : ℕ} (hn : n < value p.1 p.2) :
    ∃ q, Move p q ∧ value q.1 q.2 = n := by
  rcases le_total p.1 p.2 with h | h
  · obtain ⟨z, k, hk, hz⟩ := exists_reduce h hn
    exact ⟨(p.1, z), ⟨k, .inl ⟨rfl, hk⟩⟩, hz⟩
  · rw [value_comm] at hn
    obtain ⟨z, k, hk, hz⟩ := exists_reduce h hn
    exact ⟨(z, p.2), ⟨k, .inr ⟨rfl, hk⟩⟩, by rw [value_comm]; exact hz⟩

/-- The recursively defined Sprague-Grundy value is given by the closed form. -/
theorem grundy_eq_value (p : ℕ+ × ℕ+) : grundy p = value p.1 p.2 := by
  induction hn : (p.1 + p.2 : ℕ) using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    subst hn
    have hq (q) (h : Move p q) : grundy q = value q.1 q.2 := ih _ h.add_lt_add q rfl
    rw [grundy]
    refine IsLeast.csInf_eq ⟨fun q h => hq q h ▸ value_ne_of_move h, fun n hn => ?_⟩
    by_contra! hlt
    obtain ⟨q, h, h'⟩ := exists_move_of_lt hlt
    exact hn q h (hq q h ▸ h')

/-- **The value formula in natural numbers.** The division rounds down. -/
theorem grundy_eq_div (x y : ℕ+) :
    grundy (x, y) = (max x y ^ 2 - min x y ^ 2 : ℕ) / (x * y) :=
  grundy_eq_value (x, y)

/-- The quotient of natural numbers is the rounded-down real number. -/
theorem value_eq_floor {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    value x y = ⌊|(y / x - x / y : ℝ)|⌋₊ := by
  wlog h : x ≤ y generalizing x y
  · rw [value_comm, this hy hx (le_of_not_ge h), abs_sub_comm]
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have h' : (x : ℝ) ≤ y := by exact_mod_cast h
  have e : (y / x - x / y : ℝ) = ((y ^ 2 - x ^ 2 : ℕ) : ℝ) / ((x * y : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left h 2)]
    push_cast
    field_simp
  rw [e, abs_of_nonneg (by positivity), Nat.floor_div_eq_div, value, max_eq_right h, min_eq_left h]

/-- **Nivasch's theorem.** The Sprague-Grundy value of `(x, y)` is `|y / x - x / y|`, rounded
down. -/
theorem grundy_eq_floor (x y : ℕ+) : grundy (x, y) = ⌊|(y / x - x / y : ℝ)|⌋₊ :=
  (grundy_eq_value (x, y)).trans (value_eq_floor x.pos y.pos)

/-- The value is positive exactly when the ratio of the two numbers exceeds the golden ratio. -/
theorem value_ne_zero_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    value x y ≠ 0 ↔ Real.goldenRatio * min x y < max x y := by
  wlog h : x ≤ y generalizing x y
  · rw [value_comm, this hy hx (le_of_not_ge h), min_comm, max_comm]
  rw [max_eq_right h, min_eq_left h, ne_eq, value_eq_iff_of_le hx h]
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hsq := Nat.pow_le_pow_left h 2
  have key : ¬ (x ^ 2 + 0 * (x * y) ≤ y ^ 2 ∧ y ^ 2 < x ^ 2 + (0 + 1) * (x * y)) ↔
      (x ^ 2 + x * y : ℝ) ≤ y ^ 2 := by
    rw [← not_lt]
    norm_cast
    omega
  have factor : (y ^ 2 - (x ^ 2 + x * y) : ℝ) =
      (y - Real.goldenRatio * x) * (y + (Real.goldenRatio - 1) * x) := by
    linear_combination (x : ℝ) ^ 2 * Real.goldenRatio_sq
  have hpos : (0 : ℝ) < y + (Real.goldenRatio - 1) * x :=
    add_pos hy' (mul_pos (sub_pos.2 Real.one_lt_goldenRatio) hx')
  have hne : Real.goldenRatio * x ≠ y := fun e =>
    Real.goldenRatio_irrational ⟨y / x, by push_cast; rw [← e]; field_simp⟩
  rw [key, ← sub_nonneg, factor, mul_nonneg_iff_of_pos_right hpos, sub_nonneg, hne.le_iff_lt]

/-- **The winning criterion.** The player to move wins if and only if the larger number is more than
the golden ratio times the smaller one. -/
theorem wins_iff (x y : ℕ+) :
    Wins Move (x, y) ↔ Real.goldenRatio * min x y < max x y := by
  refine Iff.trans (wins_iff_of_forall (W := fun p => value p.1 p.2 ≠ 0)
    (fun p => (p.1 + p.2 : ℕ)) (fun _ _ => Move.add_lt_add) ?_ ?_ (x, y)) ?_
  · intro p hp
    obtain ⟨q, hq, hq'⟩ := exists_move_of_lt (Nat.pos_of_ne_zero hp)
    exact ⟨q, hq, fun h => h hq'⟩
  · intro p hp q hq
    rw [not_not] at hp
    exact hp ▸ value_ne_of_move hq
  · rw [value_ne_zero_iff x.pos y.pos]
    rcases le_total x y with h | h <;> simp [h]

/-- The player to move wins if and only if the Sprague-Grundy value is not zero. -/
theorem wins_iff_grundy_ne_zero (x y : ℕ+) : Wins Move (x, y) ↔ grundy (x, y) ≠ 0 := by
  rw [wins_iff, grundy_eq_value, value_ne_zero_iff x.pos y.pos]
  rcases le_total x y with h | h <;> simp [h]

/-- No move preserves the Sprague-Grundy value. -/
theorem grundy_ne_of_move {p q : ℕ+ × ℕ+} (h : Move p q) : grundy q ≠ grundy p := by
  simpa only [grundy_eq_value] using value_ne_of_move h

/-- Every number below the Sprague-Grundy value of `p` is the value of a position reached from `p`.
With `grundy_ne_of_move`, this says that `grundy p` is the least number that is not such a value. -/
theorem exists_move_grundy_eq {p : ℕ+ × ℕ+} {n : ℕ} (hn : n < grundy p) :
    ∃ q, Move p q ∧ grundy q = n := by
  simp only [grundy_eq_value] at hn ⊢
  exact exists_move_of_lt hn

/-- **Several games at once.** The player to move wins if and only if the XOR of the Sprague-Grundy
values is not zero. -/
theorem wins_sum_iff (L : List (ℕ+ × ℕ+)) :
    Wins (SumMove Move) L ↔ (L.map grundy).foldr (· ^^^ ·) 0 ≠ 0 :=
  wins_sumMove_iff (g := grundy) (fun p => (p.1 + p.2 : ℕ)) (fun _ _ => Move.add_lt_add)
    (fun _ _ => grundy_ne_of_move) (fun _ _ => exists_move_grundy_eq) L

end EuclidGame
