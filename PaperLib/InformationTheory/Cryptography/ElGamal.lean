/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Prod.Basic

import Mathlib.Tactic

/-!
# ElGamal encryption

ElGamal encryption works in any commutative group `G` with a published generator `g`. The secret key
is an exponent `d`, the public key is `h = g ^ d`. To encrypt a message `m` one samples `k` and
outputs the pair `(g ^ k, m * h ^ k)`; decryption recovers `m` as `c₂ * (c₁ ^ d)⁻¹`.

This module records the two structural properties of the scheme that are provable in a completely
abstract group, without any computational assumption:

* `PaperLib.elgamal_decrypt_encrypt`: decryption inverts encryption (correctness).
* `PaperLib.elgamal_homomorphic`: ciphertexts are multiplicatively homomorphic — the componentwise
  product of two ciphertexts produced with the same randomness is a ciphertext of the product.

Because no assumption on the hardness of discrete logarithms is used, these are statements about the
algebra of the scheme and not about its security.

## Main declarations

- `PaperLib.elgamalEncrypt`, `PaperLib.elgamalDecrypt`: the scheme.
- `PaperLib.elgamal_decrypt_encrypt`, `PaperLib.elgamal_homomorphic`: correctness and homomorphy.
-/

public section

namespace PaperLib

variable {G : Type*} [CommGroup G]

/-- ElGamal encryption of `m` with public key `h = g ^ d`, generator `g` and randomness `k`. -/
def elgamalEncrypt (g h : G) (k : ℕ) (m : G) : G × G :=
  (g ^ k, m * h ^ k)

/-- ElGamal decryption with secret exponent `d`. -/
def elgamalDecrypt (d : ℕ) (c : G × G) : G :=
  c.2 * (c.1 ^ d)⁻¹

/-- **Correctness**: decrypting an encryption of `m` returns `m`. -/
theorem elgamal_decrypt_encrypt (g : G) (d k : ℕ) (m : G) :
    elgamalDecrypt d (elgamalEncrypt g (g ^ d) k m) = m := by
  have h : (g ^ d) ^ k = (g ^ k) ^ d := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp only [elgamalDecrypt, elgamalEncrypt, h, mul_inv_cancel_right]

/-- **Homomorphy**: the componentwise product of two ciphertexts produced with the same randomness
`k` is a ciphertext of the product of the messages, with randomness `k + k`. -/
theorem elgamal_homomorphic (g h : G) (k : ℕ) (m₁ m₂ : G) :
    elgamalEncrypt g h k m₁ * elgamalEncrypt g h k m₂
      = elgamalEncrypt g h (k + k) (m₁ * m₂) := by
  ext
  · simp only [elgamalEncrypt, Prod.fst_mul]
    rw [pow_add]
  · simp only [elgamalEncrypt, Prod.snd_mul]
    rw [pow_add]
    ac_rfl

end PaperLib
