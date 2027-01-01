module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The arithmetic of the value formula

Fix `x`. The main facts, `value_ne_value_add` and `exists_modEq_value_eq`, say that each natural
number is the value of exactly one `z` in every residue class modulo `x`. This is the key step of
Nivasch's proof, here without real numbers.
-/

@[expose] public section

namespace EuclidGame

/-- The closed form of the Sprague-Grundy value, as a quotient of natural numbers. -/
def value (x y : ℕ) : ℕ := (max x y ^ 2 - min x y ^ 2) / (x * y)

theorem value_comm (x y : ℕ) : value x y = value y x := by
  simp only [value, max_comm, min_comm, mul_comm]

/-- What it means for the quotient to be `n` when `x ≤ y`. -/
theorem value_eq_iff_of_le {x y n : ℕ} (hx : 0 < x) (h : x ≤ y) :
    value x y = n ↔ x ^ 2 + n * (x * y) ≤ y ^ 2 ∧ y ^ 2 < x ^ 2 + (n + 1) * (x * y) := by
  have hxy : 0 < x * y := Nat.mul_pos hx (hx.trans_le h)
  have := Nat.pow_le_pow_left h 2
  rw [value, max_eq_right h, min_eq_left h, Nat.div_eq_iff hxy]
  have : (n + 1) * (x * y) = n * (x * y) + x * y := by ring
  omega

/-- If `z < x`, then `x / z - z / x` is not an integer `n`. Otherwise `n ^ 2 + 4` would be the square
of some `t`, and `z < x` gives `t < n + 2`. This leaves only `t = n + 1`, which is impossible because
`2 * n = 3` has no solution. -/
theorem mul_add_ne_sq {x z n : ℕ} (hz : 0 < z) (h : z < x) : z * (z + n * x) ≠ x ^ 2 := by
  intro e
  have hx : 0 < x := hz.trans h
  have e' : (2 * z + n * x) ^ 2 = (n ^ 2 + 4) * x ^ 2 := by linear_combination 4 * e
  obtain ⟨t, ht⟩ : x ∣ 2 * z + n * x := (Nat.pow_dvd_pow_iff two_ne_zero).1 ⟨n ^ 2 + 4, by linarith⟩
  have ht' : t ^ 2 = n ^ 2 + 4 := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hx 2)
    rw [← e', ht]; ring
  have h₁ : n < t := by nlinarith
  have h₂ : t < n + 2 := by
    have : x * t < x * (n + 2) := by rw [← ht]; linarith
    exact lt_of_mul_lt_mul_left this (Nat.zero_le x)
  obtain rfl : t = n + 1 := by omega
  ring_nf at ht'
  omega

/-- What it means for the quotient to be `n` when `z ≤ x`. -/
theorem value_eq_iff_of_ge {x z n : ℕ} (hz : 0 < z) (h : z ≤ x) :
    value x z = n ↔ z * (z + n * x) ≤ x ^ 2 ∧ x ^ 2 < z * (z + (n + 1) * x) := by
  rw [value_comm, value_eq_iff_of_le hz h]
  ring_nf

/-- For fixed `x`, two different numbers in the same residue class modulo `x` have different
values. -/
theorem value_ne_value_add {x z k : ℕ} (hx : 0 < x) (hz : 0 < z) (hk : 0 < k) :
    value x (z + k * x) ≠ value x z := by
  intro e
  obtain ⟨m, hm⟩ : ∃ m, value x z = m := ⟨_, rfl⟩
  rw [hm, value_eq_iff_of_le hx (by nlinarith)] at e
  obtain ⟨e₁, e₂⟩ := e
  rcases le_or_gt x z with h | h
  · -- Both are at least `x`, and the larger one exceeds the smaller by at least `x`.
    obtain ⟨h₁, -⟩ := (value_eq_iff_of_le hx h).1 hm
    have h₃ : m * x < z := by
      by_contra! h₃
      nlinarith [Nat.mul_le_mul_right z h₃]
    nlinarith [Nat.mul_le_mul_right x hk]
  · obtain ⟨h₁, h₂⟩ := (value_eq_iff_of_ge hz h.le).1 hm
    rcases lt_trichotomy k m with h₃ | rfl | h₃
    · nlinarith [Nat.mul_le_mul_right x h₃]
    · exact mul_add_ne_sq hz h (le_antisymm h₁ (by nlinarith))
    · nlinarith [Nat.mul_le_mul_right x h₃]

/-- For fixed `x`, every natural number is a value in each residue class modulo `x`. -/
theorem exists_modEq_value_eq {x : ℕ} (hx : 0 < x) (y m : ℕ) :
    ∃ z, 0 < z ∧ z ≡ y [MOD x] ∧ value x z = m := by
  have hr : y % x < x := Nat.mod_lt y hx
  have hmod (j : ℕ) : y % x + j * x ≡ y [MOD x] := by
    simp [Nat.ModEq]
  generalize y % x = r at hr hmod
  rcases le_or_gt (x ^ 2) (r * (r + m * x)) with h | h
  · -- The representative is `r + m * x`.
    have hr₀ : 0 < r := by
      by_contra! h₀
      obtain rfl : r = 0 := by omega
      nlinarith
    have hm : 0 < m := by
      by_contra! h₀
      obtain rfl : m = 0 := by omega
      nlinarith
    have hle : x ≤ r + m * x := by nlinarith
    refine ⟨r + m * x, by omega, hmod m, (value_eq_iff_of_le hx hle).2 ⟨?_, ?_⟩⟩ <;> nlinarith
  rcases lt_or_ge (x ^ 2) (r * (r + (m + 1) * x)) with h' | h'
  · -- The representative is `r`.
    have hr₀ : 0 < r := by
      by_contra! h₀
      obtain rfl : r = 0 := by omega
      simp at h'
    exact ⟨r, hr₀, by simpa using hmod 0, (value_eq_iff_of_ge hr₀ hr.le).2 ⟨h.le, h'⟩⟩
  · -- The representative is `r + (m + 1) * x`.
    have h'' : r * (r + (m + 1) * x) < x ^ 2 := by
      rcases r.eq_zero_or_pos with rfl | hr₀
      · simpa using pow_pos hx 2
      · exact lt_of_le_of_ne h' (mul_add_ne_sq hr₀ hr)
    have hle : x ≤ r + (m + 1) * x := by nlinarith
    refine ⟨r + (m + 1) * x, by omega, hmod (m + 1), (value_eq_iff_of_le hx hle).2 ⟨?_, ?_⟩⟩ <;>
      nlinarith

/-- For fixed `x`, the value does not decrease as the other number grows beyond `x`. -/
theorem value_mono {x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) :
    value x y ≤ value x z := by
  by_contra! h
  obtain ⟨h₁, -⟩ := (value_eq_iff_of_le hx hxy).1 rfl
  obtain ⟨-, h₂⟩ := (value_eq_iff_of_le hx (hxy.trans hyz)).1 rfl
  have h₃ : (value x z + 1) * (x * y) ≤ value x y * (x * y) := Nat.mul_le_mul_right _ h
  generalize value x z + 1 = n at h₂ h₃
  have h₄ : n * x ≤ y := by
    by_contra! h₄
    nlinarith
  nlinarith [Nat.mul_le_mul_right (z - y) h₄, Nat.sub_add_cancel hyz]

theorem value_self (x : ℕ) : value x x = 0 := by
  simp [value]

end EuclidGame
