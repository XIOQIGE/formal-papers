/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.PowModTotient

import Mathlib.Tactic

/-!
# Correctness of RSA decryption

For distinct primes `p` and `q`, an exponent pair `e, d` with `e * d ≡ 1` modulo
`(p - 1) * (q - 1)`, and an arbitrary natural number `m`, exponentiating `m` by `e * d`
returns `m` modulo `p * q`. This is the mathematical content of RSA: encryption is
`m ↦ m ^ e` and decryption is `x ↦ x ^ d`, so decryption inverts encryption.

No hypothesis `m < p * q` is needed: the congruence holds for every `m`. The bound only enters
when one wants to recover `m` itself rather than its residue class.

## Main declarations

- `PaperLib.pow_mul_modEq_of_mul_modEq_one`: `e * d ≡ 1 [MOD (p - 1) * (q - 1)]` implies
  `m ^ (e * d) ≡ m [MOD p * q]` for distinct primes `p` and `q`.

## Implementation notes

The proof splits on whether `p` (respectively `q`) divides `m`. In the coprime case Euler's
theorem in the form `Nat.pow_add_mul_totient_mod_eq` applies, since `(p - 1) * (q - 1)` is a
multiple of both `φ p = p - 1` and `φ q = q - 1`. The two congruences are then combined by the
Chinese remainder theorem via `Nat.Coprime.mul_dvd_of_dvd_of_dvd`.
-/

public section

namespace PaperLib

open Nat

/-- **Correctness of RSA decryption.** If `p` and `q` are distinct primes and `e * d ≡ 1` modulo
`(p - 1) * (q - 1)`, then raising any `m` to the power `e * d` gives back `m` modulo `p * q`. -/
theorem pow_mul_modEq_of_mul_modEq_one {p q e d m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (he : 0 < e) (hd : 0 < d)
    (hde : e * d ≡ 1 [MOD (p - 1) * (q - 1)]) :
    m ^ (e * d) ≡ m [MOD p * q] := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  have hφp : Nat.totient p = p - 1 := Nat.totient_prime hp
  have hφq : Nat.totient q = q - 1 := Nat.totient_prime hq
  have hed : 1 ≤ e * d := by
    have : 0 < e * d := Nat.mul_pos he hd
    omega
  obtain ⟨c, hc⟩ : ∃ c, e * d = 1 + c * ((p - 1) * (q - 1)) := by
    have hdvd : (p - 1) * (q - 1) ∣ e * d - 1 := (Nat.modEq_iff_dvd' hed).mp hde.symm
    obtain ⟨c, hc⟩ := hdvd
    have h1 : e * d = (e * d - 1) + 1 := (Nat.sub_add_cancel hed).symm
    exact ⟨c, by rw [h1, hc]; ring⟩
  have hpDiv : p ∣ m ^ (e * d) - m := by
    have : m ^ (e * d) ≡ m [MOD p] := by
      by_cases hpm : p ∣ m
      · have hm0 : m ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpm
        have hpow0 : m ^ (e * d) ≡ 0 [MOD p] := by
          rw [Nat.modEq_zero_iff_dvd]
          exact dvd_pow hpm (by omega)
        exact hpow0.trans hm0.symm
      · have hcopm : m.Coprime p := ((hp.coprime_iff_not_dvd).mpr hpm).symm
        have key := Nat.pow_add_mul_totient_mod_eq (x := m) (k := 1) (l := c * (q - 1))
          hp.one_lt hcopm
        rw [hφp] at key
        have heq : e * d = 1 + (c * (q - 1)) * (p - 1) := by rw [hc]; ring
        rw [heq]
        simpa [Nat.ModEq] using key
    exact this.symm.dvd'
  have hqDiv : q ∣ m ^ (e * d) - m := by
    have : m ^ (e * d) ≡ m [MOD q] := by
      by_cases hqm : q ∣ m
      · have hm0 : m ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr hqm
        have hpow0 : m ^ (e * d) ≡ 0 [MOD q] := by
          rw [Nat.modEq_zero_iff_dvd]
          exact dvd_pow hqm (by omega)
        exact hpow0.trans hm0.symm
      · have hcopm : m.Coprime q := ((hq.coprime_iff_not_dvd).mpr hqm).symm
        have key := Nat.pow_add_mul_totient_mod_eq (x := m) (k := 1) (l := c * (p - 1))
          hq.one_lt hcopm
        rw [hφq] at key
        have heq : e * d = 1 + (c * (p - 1)) * (q - 1) := by rw [hc]; ring
        rw [heq]
        simpa [Nat.ModEq] using key
    exact this.symm.dvd'
  have hle : m ≤ m ^ (e * d) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · calc m = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ (e * d) := Nat.pow_le_pow_right h (by omega)
  have hdvd : p * q ∣ m ^ (e * d) - m := hcop.mul_dvd_of_dvd_of_dvd hpDiv hqDiv
  exact ((Nat.modEq_iff_dvd' hle).mpr hdvd).symm

/-- **RSA signatures.** If `e * d ≡ 1` modulo `φ (p * q)` then raising a signature `s ^ d` to the
public exponent `e` recovers `s` modulo `p * q`. Verification is the same exponentiation as
encryption, so this is the main theorem with the roles of `e` and `d` exchanged. -/
theorem rsa_signature_verify {p q e d s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (he : 0 < e) (hd : 0 < d)
    (hde : e * d ≡ 1 [MOD (p - 1) * (q - 1)]) :
    (s ^ d) ^ e ≡ s [MOD p * q] := by
  rw [← pow_mul, Nat.mul_comm d e]
  exact pow_mul_modEq_of_mul_modEq_one hp hq hne he hd hde

end PaperLib
