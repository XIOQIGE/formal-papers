/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Basic

import Mathlib.Tactic

/-!
# The ElGamal signature verification identity

ElGamal signatures live in a commutative group `G` with public generator `g`. The signer holds
a secret key `x : ℤ`, publishes `y = g ^ x`, and for a message `m` picks a nonce `k : ℤ`, sets
`R = g ^ k`, and publishes a scalar `s : ℤ` such that `m = x * rr + k * s`, where `rr : ℤ` is
the integer value of the first signature component `R`. A verifier accepts the signature when
`g ^ m = y ^ rr * R ^ s`.

This module proves that verification identity, its substituted form
`g ^ m = (g ^ x) ^ rr * (g ^ k) ^ s`, and a variant where the signing relation is only assumed
modulo the order of `g`.

## Main declarations

- `PaperLib.elgamal_signature_verify`: from `y = g ^ x`, `R = g ^ k` and
  `m = x * rr + k * s` over `ℤ`, deduce `g ^ m = y ^ rr * R ^ s`.
- `PaperLib.elgamal_signature_verify'`: the core identity with both substitutions already
  performed: `m = x * rr + k * s` implies `g ^ m = (g ^ x) ^ rr * (g ^ k) ^ s`.
- `PaperLib.elgamal_signature_verify_of_zpow_eq_one`: the same conclusion from
  `m = x * rr + k * s + t * n` and `g ^ n = 1`, i.e. when the signing relation is taken
  modulo the order `n` of `g`.

## What is and is not proved

Proved is the algebraic identity behind ElGamal verification: the assignment `z ↦ g ^ z` turns
the integer signing relation into the group equation checked by the verifier. The hypotheses are
jointly satisfiable and non-degenerate; for instance `g = y = R = -1` in the group `ℤˣ` with
`x = 3`, `k = 5`, `rr = 7`, `s = 11` and `m = 76` satisfies all of them.

No security property is proved: unforgeability, the hardness of discrete logarithms, and the
sampling of the nonce `k` are all outside the scope of this module. The arithmetic of the
concrete scheme over `(ℤ / pℤ)ˣ` is likewise not modelled. In particular the signing relation
there holds modulo `p - 1` rather than over `ℤ`, which is why the last theorem assumes
`g ^ n = 1` for the order `n` in force instead of deriving it from a modulus `p - 1`.

## Implementation notes

The proofs are short rewrite chains. `zpow_add` splits `g ^ (a + b)` into `g ^ a * g ^ b`, and
`zpow_mul`, used in the reverse direction, flattens `(g ^ a) ^ b` into `g ^ (a * b)`.
Commutativity of `G` is required only to state the scheme in its usual setting: the identity
itself merely equates products of powers of the single element `g`. All three theorems are
`sorry`-free and depend only on the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace PaperLib

/-- **The ElGamal signature verification identity.** If `y = g ^ x` is the public key and
`R = g ^ k` is the first signature component produced with nonce `k`, then any message `m` and
scalar `s` satisfying the signing relation `m = x * rr + k * s` satisfy the verification
equation `g ^ m = y ^ rr * R ^ s`, where `rr` is the integer value of the first component. -/
theorem elgamal_signature_verify {G : Type*} [CommGroup G] (g y R : G) (x k s rr m : ℤ)
    (hy : y = g ^ x) (hR : R = g ^ k) (hms : m = x * rr + k * s) :
    g ^ m = y ^ rr * R ^ s := by
  rw [hy, hR, hms, zpow_add, ← zpow_mul, ← zpow_mul]

/-- **The ElGamal verification identity with both substitutions performed.** If
`m = x * rr + k * s` over `ℤ`, then exponentiating the generator `g` to `m` gives the same
result as exponentiating the public key `g ^ x` to `rr` and the first signature component
`g ^ k` to `s`, then multiplying. This is the identity checked by a verifier. -/
theorem elgamal_signature_verify' {G : Type*} [CommGroup G] (g : G) (x k s rr m : ℤ)
    (hms : m = x * rr + k * s) :
    g ^ m = (g ^ x) ^ rr * (g ^ k) ^ s :=
  elgamal_signature_verify g (g ^ x) (g ^ k) x k s rr m rfl rfl hms

/-- **ElGamal verification with the signing relation taken modulo the order of `g`.** If
`g ^ n = 1` and `m = x * rr + k * s + t * n`, then the verification equation
`g ^ m = y ^ rr * R ^ s` still holds, because the extra term `t * n` is invisible to
exponentiation by `g`. This is the form relevant to the concrete scheme, where the signing
relation holds modulo `p - 1` and `g` has order dividing `p - 1`. -/
theorem elgamal_signature_verify_of_zpow_eq_one {G : Type*} [CommGroup G] (g y R : G)
    (x k s rr m n t : ℤ) (hy : y = g ^ x) (hR : R = g ^ k) (hn : g ^ n = 1)
    (hms : m = x * rr + k * s + t * n) :
    g ^ m = y ^ rr * R ^ s := by
  have htn : g ^ (t * n) = 1 := by rw [zpow_mul', hn, one_zpow]
  rw [hy, hR, hms, zpow_add, zpow_add, ← zpow_mul, ← zpow_mul, htn, mul_one]

end PaperLib
