/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import Mathlib.Tactic

/-!
# Soundness of the Solovay–Strassen primality test

The Solovay–Strassen primality test tries to certify that an odd integer `n > 2` is composite.
It picks a base `a` and compares `a ^ ((n - 1) / 2)` with the Jacobi symbol `J(a | n)` modulo
`n`: if the two are incongruent, then `n` is certainly composite, so a prime can never be
rejected.

This module proves that soundness statement. For a prime `p` and any integer `a`, the two
quantities compared by the test agree exactly in `ZMod p` (`solovayStrassen_congruence`, and
`solovayStrassen_congruence_sub_one` for the exponent `(p - 1) / 2` actually used by the test).
Consequently, for `p > 2`, the Euler condition `a ^ (p / 2) = 1` holds if and only if
`J(a | p) = 1` (`solovayStrassen_passes`, `solovayStrassen_passes_sub_one`). The two remaining
values of the Jacobi symbol are also described: `J(a | p) = 0` exactly when `p ∣ a`
(`jacobiSym_eq_zero_iff_of_prime`), and `J(a | p) = -1` forces `a ^ (p / 2) = -1` in `ZMod p`
(`pow_div_two_eq_neg_one_of_jacobiSym_eq_neg_one`).

The proofs only combine Euler's criterion (`ZMod.euler_criterion`) with the congruence
`legendreSym p a ≡ a ^ (p / 2) (mod p)` (`legendreSym.eq_pow`) and the identification of the
Jacobi symbol at a prime with the Legendre symbol (`jacobiSym.legendreSym.to_jacobiSym`).

What is *not* proved here: the converse direction (a composite `n` is rejected for at least
half of the bases), and any running-time or error-probability analysis of the algorithm.

## Main results

- `PaperLib.solovayStrassen_passes`: a prime `p > 2` satisfies the Euler congruence
  `a ^ (p / 2) ≡ 1 (mod p)` if and only if `J(a | p) = 1`.
- `PaperLib.solovayStrassen_congruence`: for a prime `p`, `a ^ (p / 2) = (J(a | p) : ZMod p)`.

Every theorem in this module is proved under standard Lean axioms.
-/

public section

namespace PaperLib

/-- For a prime denominator the Jacobi symbol is the Legendre symbol, so it vanishes exactly
when the denominator divides the numerator. This is the `J(a | p) = 0` value of the
Solovay–Strassen test. -/
theorem jacobiSym_eq_zero_iff_of_prime {p : ℕ} [Fact p.Prime] (a : ℤ) :
    jacobiSym a p = 0 ↔ (a : ZMod p) = 0 := by
  rw [← jacobiSym.legendreSym.to_jacobiSym p a, legendreSym.eq_zero_iff]

/-- For a prime `p`, the value `-1` of the Jacobi symbol forces the Euler congruence
`a ^ (p / 2) ≡ -1 (mod p)`. This is the `J(a | p) = -1` value of the Solovay–Strassen test. -/
theorem pow_div_two_eq_neg_one_of_jacobiSym_eq_neg_one {p : ℕ} [Fact p.Prime] (a : ℤ)
    (h : jacobiSym a p = -1) : (a : ZMod p) ^ (p / 2) = -1 := by
  have hpow := legendreSym.eq_pow p a
  rw [jacobiSym.legendreSym.to_jacobiSym p a, h] at hpow
  simpa using hpow.symm

/-- For a prime `p`, the two quantities compared by the Solovay–Strassen test coincide in
`ZMod p`: the Euler power `a ^ (p / 2)` equals the Jacobi symbol `J(a | p)`. -/
theorem solovayStrassen_congruence {p : ℕ} [Fact p.Prime] (a : ℤ) :
    (a : ZMod p) ^ (p / 2) = (jacobiSym a p : ZMod p) := by
  rw [← legendreSym.eq_pow p a, jacobiSym.legendreSym.to_jacobiSym p a]

/-- The exponent `p / 2` is the exponent `(p - 1) / 2` used by the Solovay–Strassen test,
because a prime `p > 2` is odd. -/
theorem div_two_eq_sub_one_div_two {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    p / 2 = (p - 1) / 2 := by
  have hodd : p % 2 = 1 := by
    rcases (Fact.out (p := p.Prime)).eq_two_or_odd with h | h
    · omega
    · exact h
  omega

/-- The Solovay–Strassen congruence with the exponent `(p - 1) / 2` used by the test:
for a prime `p > 2`, `a ^ ((p - 1) / 2) = (J(a | p) : ZMod p)`. -/
theorem solovayStrassen_congruence_sub_one {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) :
    (a : ZMod p) ^ ((p - 1) / 2) = (jacobiSym a p : ZMod p) := by
  rw [← div_two_eq_sub_one_div_two hp, solovayStrassen_congruence]

/-- **Soundness of the Solovay–Strassen primality test.** For a prime `p > 2` and any integer
`a`, the Euler congruence `a ^ (p / 2) ≡ 1 (mod p)` holds if and only if the Jacobi symbol
`J(a | p)` equals `1`. A prime is therefore never rejected by the test. -/
theorem solovayStrassen_passes {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) :
    ((a : ZMod p) ^ (p / 2) = 1) ↔ jacobiSym a p = 1 := by
  rw [← jacobiSym.legendreSym.to_jacobiSym p a]
  by_cases h0 : (a : ZMod p) = 0
  · rw [legendreSym.eq_zero_iff p a |>.mpr h0, h0, zero_pow (by omega : p / 2 ≠ 0)]
    simp
  · rw [legendreSym.eq_one_iff p h0]
    exact (ZMod.euler_criterion p h0).symm

/-- The form of `PaperLib.solovayStrassen_passes` with the exponent `(p - 1) / 2` used by the
test: for a prime `p > 2` and any integer `a`, `a ^ ((p - 1) / 2) ≡ 1 (mod p)` holds if and
only if `J(a | p) = 1`. -/
theorem solovayStrassen_passes_sub_one {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) :
    ((a : ZMod p) ^ ((p - 1) / 2) = 1) ↔ jacobiSym a p = 1 := by
  rw [← div_two_eq_sub_one_div_two hp]
  exact solovayStrassen_passes hp a

end PaperLib
