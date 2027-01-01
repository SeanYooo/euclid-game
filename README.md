# The game Euclid

Write down two positive whole numbers. Two players take turns. A move subtracts a positive multiple
of the smaller number from the larger one, and the result must still be positive. When the numbers
are equal no move is left, and the player who cannot move loses.

From `(5, 16)` you can move to `(5, 11)`, `(5, 6)` or `(5, 1)`. Taking the largest possible multiple
each time is Euclid's algorithm for the greatest common divisor. Should you move first? Yes, exactly
when the larger number is more than `φ` times the smaller one, where `φ = (1 + √5) / 2 ≈ 1.618` is
the golden ratio. Here 16 / 5 = 3.2, so moving first wins: go to `(5, 6)`. Your opponent must answer
`(5, 1)`, and you finish with `(1, 1)`.

There is a finer answer. The *Sprague-Grundy value* of a position is the least of 0, 1, 2, … that is
not the value of any position one move away. It tells you how to play when several games lie side by
side and each turn is a move in one of them. Gabriel Nivasch found a formula for it:

```
value of (x, y)  =  |y/x - x/y|, rounded down.
```

For example, the three positions one move away from `(5, 16)` have values 1, 0 and 4, so `(5, 16)`
has value 2. The formula contains the golden ratio rule, because the first player wins exactly when
the value is not 0 (`wins_iff_grundy_ne_zero`). The values also decide who wins when several such
games are played side by side.

Lean is a proof assistant: it checks every step of a proof by computer, so what is left to trust is
Lean itself and that the statements say what is meant. This repository proves these results in Lean
4 with the library Mathlib:

```lean
theorem grundy_eq_floor (x y : ℕ+) : grundy (x, y) = ⌊|(y / x - x / y : ℝ)|⌋₊

theorem grundy_eq_div (x y : ℕ+) :
    grundy (x, y) = (max x y ^ 2 - min x y ^ 2 : ℕ) / (x * y)

theorem wins_iff (x y : ℕ+) :
    Wins Move (x, y) ↔ Real.goldenRatio * min x y < max x y

theorem wins_sum_iff (L : List (ℕ+ × ℕ+)) :
    Wins (SumMove Move) L ↔ (L.map grundy).foldr (· ^^^ ·) 0 ≠ 0
```

`ℕ+` is the type of positive whole numbers. `grundy` is defined by the recursive rule above, not by
the formula. `Wins Move p` says that the player about to move from `p` can force a win. It is
defined by playing the game, without mentioning values or `φ`. The second theorem is the same
formula in whole numbers, where `/` rounds down. In the last one, `L` is a list of positions played
side by side, and `^^^` is the bitwise XOR: the first player wins exactly when the XOR of the values
is not zero.

## Two sets of rules

In the game as first published, a number may also be reduced to zero, and whoever does so wins. For
a single game the winner is the same unless the two numbers are equal, when the player to move now
wins at once. `EuclidGame/Original.lean` proves the criterion for these rules, with its own moves and
its own strategy, and the same arithmetic:

```lean
theorem wins_original_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    Wins OriginalMove (x, y) ↔ x = y ∨ Real.goldenRatio * min x y < max x y
```

The values for the original rules often agree with the formula above, but not always. For example,
`(1, 2)` has value 2 instead of 1. So with several games side by side the winner can differ: `(1, 2)`
next to `(3, 5)` is lost for the player to move by the rules used here, and won by the original ones.
These remarks about values and several games under the original rules are not proved in Lean. They
can be checked by hand, and Cairns, Ho and Lengyel (see Credit) give the values.

## Proof

Write `v(x, y)` for the number in the formula. It is enough to show that no move keeps `v` the same,
and that from `(x, y)` a move can reach every number below `v(x, y)`. Then `v` follows the rule that
defines the Sprague-Grundy value. Let `x ≤ y`, so that the moves replace `y` by a smaller `z` with
the same remainder modulo `x`.

1. **The key fact.** Fix `x`. Every number `m ≥ 0` is `v(x, z)` for exactly one positive `z` with a
   given remainder modulo `x`.
   * *At least one.* Let `r` be the remainder. Take `z = r + mx` if `x² ≤ r(r + mx)`. Take `z = r` if
     `r(r + mx) < x² < r(r + (m + 1)x)`. Otherwise, which includes `r = 0`, take
     `z = r + (m + 1)x`.
   * *At most one.* Suppose that `z` and `z + kx` with `k ≥ 1` both give `m`. If `z ≥ x`, then
     `z/x - x/z` grows by more than 1 from one to the other. If `z < x`, the inequalities force
     `k = m` and `z(z + mx) = x²`. Then `(2z + mx)² = (m² + 4)x²`, so `m² + 4` is a square, which is
     impossible for `m ≥ 1`.
2. **No move keeps the value**, by "at most one".
3. **Every smaller value is reached.** Let `m < v(x, y)`, and take the `z` of step 1 with the
   remainder of `y`. Beyond `x`, a larger `z` never has a smaller value, so `z < y` and `z` is one
   move away.
4. **The golden ratio.** For `x ≤ y`, `v(x, y)` is at least 1 exactly when `y² - xy - x² ≥ 0`. The
   left side is `(y - φx)(y + (φ - 1)x)`, and the second factor is positive. So the condition is
   `y ≥ φx`, and equality is impossible because `φ` is irrational.
5. **Who wins.** From a position with value 0 every move leads to a nonzero value, and from any other
   position some move leads to value 0. So the player who faces a nonzero value can always hand back
   0, until the opponent cannot move.
6. **Several games.** Steps 2 and 3 carry over to the XOR of the values, as in Nim. The Lean theorem
   `wins_sumMove_iff` says this for any game in which some natural number gets smaller with every
   move, so that it always ends, and which has values with the properties of steps 2 and 3, when all
   games in the list have the same rules. It states who wins, not that the XOR is itself the
   Sprague-Grundy value of the sum.

For the original rules, the winning positions are those with equal numbers or nonzero `v`. Step 5
then works with two additions. From equal numbers, or if the move to value 0 would leave equal
numbers, move to zero. From different numbers with `v = 0`, zero is out of reach, because the larger
number is not a multiple of the smaller one.

Step 1 is the heart of Nivasch's proof. There it is shown by adding the lengths of two real
intervals, and here it is done with whole numbers.

## Credit

No new mathematical result is claimed.

* **The game and the golden ratio:** A. J. Cole and A. J. T. Davie,
  [A game based on the Euclidean algorithm and a winning strategy for it](https://doi.org/10.2307/3612461),
  Math. Gazette 53 (1969), 354–357. They use the rules that allow zero, and two different numbers.
* **The rules used here:** G. Cairns, N. B. Ho and T. Lengyel,
  [The Sprague-Grundy function of the real game Euclid](https://doi.org/10.1016/j.disc.2010.12.011),
  Discrete Math. 311 (2011), 457–462, attribute them to J. W. Grossman, Problem 1537, Math. Mag. 70
  (1997), 382, and the golden-ratio criterion for them to P. D. Straffin, Math. Mag. 71 (1998),
  394–395. *Grossman and Straffin were not consulted.* The preprint of Cairns, Ho and Lengyel was
  read. It gives the values for the original rules.
* **A statement of the criterion for all pairs, equal ones included:** T. Lengyel,
  [A Nim-type game and continued fractions](https://www.fq.math.ca/Scanned/41-4/lengyel.pdf),
  Fibonacci Quart. 41 (2003), 310–320, Theorem A, citing Cole, Davie and Straffin for
  the strategy. It was read in part.
* **The value formula:** G. Nivasch,
  [The Sprague-Grundy function of the game Euclid](https://doi.org/10.1016/j.disc.2006.04.020),
  Discrete Math. 306 (2006), 2798–2800, Theorem 1. Nivasch credits the rules used here to Cole and
  Davie, whose paper has the other ones.
* **Values and sums of games** go back to R. Sprague (1935) and P. M. Grundy (1939). *Neither was
  consulted.*

Searches of Mathlib, other Lean libraries, the Palomar registry and GitHub on 1 January 2027 found
no formalization of this game. Code search is incomplete, so one may exist. The library
[combinatorial-games](https://github.com/vihdzp/combinatorial-games) has the general theory of
Sprague-Grundy values in Lean. It was not used, because the little that is needed takes a page.

The Lean proof, the tests and this text were written by Claude Opus 5.6 in Claude Code, which also
proposed the problem. The maintainer chose it from a shortlist and set the results to be proved.
Separate instances of the model checked the sources, the statements, the proof and this text. There
has been no independent human review.

## Files

| File | Contents |
| --- | --- |
| `Challenge.lean` | The definitions and the four main statements. Their proofs are `sorry` (left open) on purpose. |
| `EuclidGame.lean` | The four theorems, proved: steps 2 to 6. |
| `EuclidGame/Defs.lean` | The same definitions as in `Challenge.lean`. |
| `EuclidGame/Value.lean` | Step 1, and the fact about larger `z` in step 3. |
| `EuclidGame/Impartial.lean` | The general facts behind steps 5 and 6. |
| `EuclidGame/Original.lean` | The original rules. |
| `Check.lean` | Fails the build if a main theorem uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`. |
| `tests/Examples.lean` | Particular positions, and a brute-force player in Lean compared with the theorems. |
| `tests/brute_force.py` | The same comparison in Python: single games with numbers up to 200, pairs of games up to 9 and triples up to 5. |
| `comparator.json` | Configuration for `lake comparator`. |
| `formalization.yaml` | Project metadata. |

## Build

With [Lean](https://lean-lang.org/install/) installed:

```bash
lake exe cache get
lake build --wfail
python3 tests/brute_force.py
```

The first command downloads Mathlib, already built. `lake comparator --paranoid` checks the four
theorems against `Challenge.lean`. It needs Linux, because it uses `bwrap`, and a fresh copy in
which `lake build` has not been run. Licensed under Apache-2.0.