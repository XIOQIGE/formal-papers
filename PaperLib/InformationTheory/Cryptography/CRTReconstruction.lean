/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.ValMinAbs

import Mathlib.Tactic

/-!
# Garner reconstruction (CRT recombination)

Garner's formula recombines two residues known modulo coprime moduli `m` and `n` into a
single residue modulo `m * n`. Given integers `a` and `b`, the integer

`x = a + m * ((b - a) * m⁻¹ % n)`

satisfies `x ≡ a [ZMOD m]` and `x ≡ b [ZMOD n]`, where `m⁻¹` denotes the inverse of `m`
in `ZMod n`, which exists because `m` and `n` are coprime. This is the recombination step
of RSA-CRT decryption, where the residues modulo the primes `p` and `q` are computed
separately and then lifted to a residue modulo `p * q`.

## Main declarations

- `PaperLib.garnerCorrection`: the correction term `(b - a) * m⁻¹ % n`.
- `PaperLib.garner_reconstruction`: the reconstruction satisfies both congruences.
- `PaperLib.garner_reconstruction_unique`: any two integers satisfying both congruences
  agree modulo `m * n`.
- `PaperLib.modEq_garner_reconstruction`: every solution is congruent to the Garner
  reconstruction modulo `m * n`.

## What is not covered

This file proves the arithmetic correctness of the reconstruction only. It does not model
RSA, key generation or decryption algorithms, and it establishes no security property.
-/

public section

namespace PaperLib

/-- The Garner correction term `(b - a) * m⁻¹ % n`, where `m⁻¹` is the inverse of `m` in
`ZMod n`, represented by the balanced integer `((m : ZMod n)⁻¹).valMinAbs`. -/
def garnerCorrection (m n : ℕ) (a b : ℤ) : ℤ :=
  (b - a) * ((m : ZMod n)⁻¹).valMinAbs % n

/-- The Garner correction term reduces to `(b - a) * m⁻¹` in `ZMod n`. -/
lemma garnerCorrection_coe (m n : ℕ) (a b : ℤ) :
    ((garnerCorrection m n a b : ℤ) : ZMod n) =
      ((b : ZMod n) - (a : ZMod n)) * (m : ZMod n)⁻¹ := by
  rw [garnerCorrection, ZMod.intCast_mod, Int.cast_mul, Int.cast_sub, ZMod.coe_valMinAbs]

/-- **Garner's formula.** If `m` and `n` are coprime, then the integer
`a + m * garnerCorrection m n a b` is congruent to `a` modulo `m` and to `b` modulo `n`. -/
theorem garner_reconstruction {m n : ℕ} (hcop : m.Coprime n) (a b : ℤ) :
    a + m * garnerCorrection m n a b ≡ a [ZMOD m] ∧
      a + m * garnerCorrection m n a b ≡ b [ZMOD n] := by
  have hinv : (m : ZMod n) * (m : ZMod n)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime m n).mpr hcop)
  constructor
  · exact Int.modEq_add_fac_self
  · refine (ZMod.intCast_eq_intCast_iff _ _ n).mp ?_
    calc ((a + (m : ℤ) * garnerCorrection m n a b : ℤ) : ZMod n)
        = (a : ZMod n) + (m : ZMod n) * ((garnerCorrection m n a b : ℤ) : ZMod n) := by
          rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      _ = (a : ZMod n) +
            (m : ZMod n) * (((b : ZMod n) - (a : ZMod n)) * (m : ZMod n)⁻¹) := by
          rw [garnerCorrection_coe]
      _ = (a : ZMod n) + ((b : ZMod n) - (a : ZMod n)) *
            ((m : ZMod n) * (m : ZMod n)⁻¹) := by ring
      _ = (a : ZMod n) + ((b : ZMod n) - (a : ZMod n)) * 1 := by rw [hinv]
      _ = (b : ZMod n) := by ring

/-- **Uniqueness of the CRT recombination.** Two integers congruent to `a` modulo `m` and
to `b` modulo `n` are congruent modulo `m * n` whenever `m` and `n` are coprime. -/
theorem garner_reconstruction_unique {m n : ℕ} (hcop : m.Coprime n) {a b x y : ℤ}
    (hx₁ : x ≡ a [ZMOD m]) (hx₂ : x ≡ b [ZMOD n])
    (hy₁ : y ≡ a [ZMOD m]) (hy₂ : y ≡ b [ZMOD n]) :
    x ≡ y [ZMOD (m * n)] := by
  have h₁ : x ≡ y [ZMOD (m : ℤ)] := hx₁.trans hy₁.symm
  have h₂ : x ≡ y [ZMOD (n : ℤ)] := hx₂.trans hy₂.symm
  have hcop' : ((m : ℤ)).natAbs.Coprime ((n : ℤ)).natAbs := by simpa using hcop
  have h := (Int.modEq_and_modEq_iff_modEq_mul (m := (m : ℤ)) (n := (n : ℤ)) hcop').mp
    ⟨h₁, h₂⟩
  rwa [← Nat.cast_mul] at h

/-- Every integer satisfying both congruences is congruent modulo `m * n` to the Garner
reconstruction. -/
theorem modEq_garner_reconstruction {m n : ℕ} (hcop : m.Coprime n) {a b x : ℤ}
    (hx₁ : x ≡ a [ZMOD m]) (hx₂ : x ≡ b [ZMOD n]) :
    x ≡ a + m * garnerCorrection m n a b [ZMOD (m * n)] := by
  have h := garner_reconstruction hcop a b
  exact garner_reconstruction_unique hcop hx₁ hx₂ h.1 h.2

/-- Existence form of Garner's formula: for coprime `m` and `n` and arbitrary integers
`a` and `b`, some integer is congruent to `a` modulo `m` and to `b` modulo `n`. -/
theorem garner_reconstruction_exists {m n : ℕ} (hcop : m.Coprime n) (a b : ℤ) :
    ∃ x : ℤ, x ≡ a [ZMOD m] ∧ x ≡ b [ZMOD n] := by
  obtain ⟨h₁, h₂⟩ := garner_reconstruction hcop a b
  exact ⟨_, h₁, h₂⟩

/-- Non-vacuity check: `3` and `5` are coprime, the Garner correction for `(1, 2)` is `2`,
and the reconstructed value `1 + 3 * 2 = 7` is indeed `1` modulo `3` and `2` modulo `5`. -/
example : (7 : ℤ) ≡ 1 [ZMOD 3] ∧ (7 : ℤ) ≡ 2 [ZMOD 5] := by
  have h : (((3 : ℕ) : ZMod 5))⁻¹ = 2 := by
    rw [show (((3 : ℕ) : ZMod 5)) = (3 : ZMod 5) by norm_num]
    exact ZMod.inv_eq_of_mul_eq_one 5 3 2 (by decide)
  have hc : garnerCorrection 3 5 1 2 = 2 := by
    rw [garnerCorrection, h]
    decide
  simpa [hc] using garner_reconstruction (m := 3) (n := 5) (by decide) (1 : ℤ) (2 : ℤ)

end PaperLib
