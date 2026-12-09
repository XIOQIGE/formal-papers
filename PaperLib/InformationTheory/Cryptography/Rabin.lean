/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Field.Basic

import Mathlib.Tactic

/-!
# Decryption in the Rabin cryptosystem

In Rabin's scheme the public key is a product `n = p * q` of two primes and encryption is squaring
modulo `n`; there is no separate encryption exponent. Decryption asks for a square root of the
ciphertext modulo `n`, which is obtained by taking square roots modulo `p` and modulo `q` and
recombining with the Chinese remainder theorem. When both primes are `3` modulo `4` those square
roots have a closed form: if `c = m ^ 2` modulo `p` then `c ^ ((p + 1) / 4)` is a square root of
`c`, because `((p + 1) / 4) * 2 = (p - 1) / 2 + 1` and `m ^ (p - 1) = 1`.

This module proves that closed form. It is the correctness statement for the per-prime step of
decryption and uses only Fermat's little theorem in `ZMod p`.

Two caveats are worth recording, and neither is formalised here:

* Decryption is ambiguous: a ciphertext has four square roots modulo `p * q`, so the scheme needs
  redundancy in the plaintext to single one out. This is a correctness caveat, not a defect.
* Rabin proved that breaking the scheme completely is as hard as factoring `n`. That is a
  computational statement and is not claimed here.

## Main declaration

- `PaperLib.rabin_sqrt`: the square root of a square modulo a prime `3 mod 4`.
-/

public section

namespace PaperLib

/-- **Square roots modulo a prime `3 mod 4`.** If `p` is prime with `p % 4 = 3` and `c = m ^ 2` in
`ZMod p`, then `c ^ ((p + 1) / 4)` squares back to `c`. -/
theorem rabin_sqrt {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (c m : ZMod p) (hc : c = m ^ 2) :
    (c ^ ((p + 1) / 4)) ^ 2 = c := by
  have hp3 : 3 ≤ p := by
    have h := Nat.mod_add_div p 4
    omega
  have hmul : (p + 1) / 4 * 2 = (p - 1) / 2 + 1 := by
    have h := Nat.mod_add_div p 4
    omega
  have hhalf : 2 * ((p - 1) / 2) = p - 1 := by
    have h := Nat.mod_add_div p 4
    omega
  rcases eq_or_ne m 0 with h0 | h0
  · subst h0
    have hexp : (p + 1) / 4 ≠ 0 := by omega
    have h0sq : (0 : ZMod p) ^ 2 = 0 := by simp
    rw [hc, h0sq, zero_pow hexp]
    simp
  · rw [← pow_mul, hmul, pow_succ, hc]
    have hp0 : p ≠ 0 := by omega
    have hfermat : m ^ (p - 1) = 1 := by
      have h1 : m ^ (p - 1) * m = m := by
        rw [← pow_succ, Nat.sub_one_add_one hp0]
        exact ZMod.pow_card m
      have h2 : m ^ (p - 1) * m = 1 * m := by rw [one_mul]; exact h1
      exact mul_right_cancel₀ h0 h2
    have h : (m ^ 2) ^ ((p - 1) / 2) = 1 := by
      rw [← pow_mul, hhalf, hfermat]
    rw [h, one_mul]

end PaperLib
