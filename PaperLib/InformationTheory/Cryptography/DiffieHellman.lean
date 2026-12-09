/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Basic

import Mathlib.Tactic

/-!
# Correctness of the Diffie–Hellman key agreement

Diffie–Hellman key agreement works in any commutative group `G` with a public element `g`. Each
party draws a private exponent, `a` and `b` say, publishes `g ^ a` and `g ^ b`, and multiplies the
other party's public value by its own exponent.

This module records the algebraic identity that makes the protocol work:
`(g ^ b) ^ a = (g ^ a) ^ b`. Both parties therefore obtain the same element of `G`, and the
derived key is `g ^ (a * b)`.

The identity is an unconditional statement about the group law. It says nothing about security:
the protocol is believed to be secure only under the *computational* assumption that the discrete
logarithm problem in `G` is hard, and that assumption is not formalized here and is not needed for
the correctness statement below.

## Main declarations

- `PaperLib.dhPublic`: the value published by a party.
- `PaperLib.dhShared`: the shared secret derived by a party.
- `PaperLib.dh_shared_comm`: both parties derive the same secret.
- `PaperLib.dhShared_eq_pow_mul`: the secret is `g ^ (a * b)`.
-/

public section

namespace PaperLib

variable {G : Type*} [CommGroup G]

/-- The public value published by a party holding the private exponent `a`. -/
def dhPublic (g : G) (a : ℕ) : G :=
  g ^ a

/-- The secret derived from one's own private exponent `a` and the other party's public value `h`.
-/
def dhShared (a : ℕ) (h : G) : G :=
  h ^ a

/-- **Correctness**: if one party holds `a` and the other holds `b`, both derive the same secret. -/
theorem dh_shared_comm (g : G) (a b : ℕ) :
    dhShared a (dhPublic g b) = dhShared b (dhPublic g a) := by
  simp only [dhShared, dhPublic, ← pow_mul]
  rw [Nat.mul_comm b a]

/-- The secret derived by both parties is the single element `g ^ (a * b)`. -/
theorem dhShared_eq_pow_mul (g : G) (a b : ℕ) :
    dhShared a (dhPublic g b) = g ^ (a * b) := by
  simp only [dhShared, dhPublic, ← pow_mul]
  rw [Nat.mul_comm b a]

end PaperLib
