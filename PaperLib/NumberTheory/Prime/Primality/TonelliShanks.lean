/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Tactic

/-!
# Euler's criterion in the `(p - 1) / 2` exponent

For an odd prime `p` and a nonzero residue `q : ZMod p`, this module proves both directions of
Euler's criterion with the exponent `(p - 1) / 2`: `q` is a square if and only if
`q ^ ((p - 1) / 2) = 1`. In particular, a quadratic nonresidue satisfies
`q ^ ((p - 1) / 2) = -1`.

This is the arithmetic input for the Tonelli–Shanks square root algorithm: a quadratic
nonresidue has even multiplicative order modulo `p`, which is what makes the algorithm's
`2`-Sylow bookkeeping work. The algorithm itself (its loop invariants, termination, and
complexity) is not implemented in this module.

## Main results

* `PaperLib.isSquare_iff_pow_div_two_eq_one`: Euler's criterion for nonzero residues.
* `PaperLib.pow_div_two_eq_one_of_isSquare`: the residue direction.
* `PaperLib.pow_div_two_eq_neg_one_of_not_isSquare`: the nonresidue direction.
-/

public section

namespace PaperLib

variable {p : ℕ} [Fact p.Prime]

/-- An odd prime is odd. -/
private theorem mod_two_eq_one_of_two_lt (hp : 2 < p) : p % 2 = 1 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
  · omega
  · exact h

/-- For an odd prime `p`, the exponents `p / 2` and `(p - 1) / 2` coincide. -/
private theorem div_two_eq_div_two_sub_one (hp : 2 < p) : p / 2 = (p - 1) / 2 := by
  have := mod_two_eq_one_of_two_lt hp
  omega

/-- **Euler's criterion** with the exponent `(p - 1) / 2`: for an odd prime `p` and a nonzero
residue `q : ZMod p`, `q` is a square if and only if `q ^ ((p - 1) / 2) = 1`. -/
theorem isSquare_iff_pow_div_two_eq_one (hp : 2 < p) {q : ZMod p} (hq : q ≠ 0) :
    IsSquare q ↔ q ^ ((p - 1) / 2) = 1 := by
  rw [← div_two_eq_div_two_sub_one hp]
  exact ZMod.euler_criterion p hq

/-- **Euler's criterion**, residue direction: a nonzero square has `(p - 1) / 2`-th power
`1`. -/
theorem pow_div_two_eq_one_of_isSquare (hp : 2 < p) {q : ZMod p} (hq : q ≠ 0)
    (hs : IsSquare q) : q ^ ((p - 1) / 2) = 1 :=
  (isSquare_iff_pow_div_two_eq_one hp hq).mp hs

/-- **Euler's criterion**, nonresidue direction: the `(p - 1) / 2`-th power of a nonzero
quadratic nonresidue modulo an odd prime `p` is `-1`. -/
theorem pow_div_two_eq_neg_one_of_not_isSquare (hp : 2 < p) {q : ZMod p} (hq : q ≠ 0)
    (hns : ¬ IsSquare q) : q ^ ((p - 1) / 2) = -1 := by
  have hne : q ^ ((p - 1) / 2) ≠ 1 := fun h =>
    hns ((isSquare_iff_pow_div_two_eq_one hp hq).mpr h)
  have hdvd : 2 ∣ p - 1 := by
    have := mod_two_eq_one_of_two_lt hp
    omega
  have hsq : (q ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hdvd, ZMod.pow_card_sub_one_eq_one hq]
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact absurd h hne
  · exact h

end PaperLib
