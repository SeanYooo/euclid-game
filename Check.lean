module

import EuclidGame
import EuclidGame.Original

/-!
# Axiom check

The build fails if a theorem listed here depends on anything other than Lean's three standard axioms.
In particular it fails if a proof they rely on contains `sorry` or uses `native_decide`.
-/

/-- info: 'EuclidGame.grundy_eq_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EuclidGame.grundy_eq_floor

/-- info: 'EuclidGame.grundy_eq_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EuclidGame.grundy_eq_div

/-- info: 'EuclidGame.wins_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EuclidGame.wins_iff

/-- info: 'EuclidGame.wins_iff_grundy_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EuclidGame.wins_iff_grundy_ne_zero

/-- info: 'EuclidGame.wins_sum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EuclidGame.wins_sum_iff

/-- info: 'EuclidGame.wins_sumMove_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EuclidGame.wins_sumMove_iff

/-- info: 'EuclidGame.wins_original_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EuclidGame.wins_original_iff
