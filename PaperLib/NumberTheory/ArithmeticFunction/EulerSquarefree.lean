/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.PowModTotient

import Mathlib.Tactic

/-!
# Euler's theorem without coprimality, for squarefree moduli

Euler's theorem in its usual form requires the base `m` to be coprime to the modulus `n`. For
squarefree `n` the congruence survives without that hypothesis: `m ^ (φ n + 1) ≡ m [MOD n]` for
every natural number `m`. The squarefree assumption cannot be dropped: for `n = 4` and `m = 2`
one has `φ 4 + 1 = 3` and `2 ^ 3 = 8 ≡ 0 (mod 4)`, which is not `2`.

This is the form used in RSA: the message is not a unit modulo `n`, so the coprime version of
Euler's theorem does not apply to it.

## Main declarations

- `PaperLib.pow_totient_add_one_modEq`: for squarefree `n`, `m ^ (φ n + 1) ≡ m [MOD n]`.

## Implementation notes

The proof splits on whether a prime factor `p` of `n` divides `m`. In the coprime case Euler's
theorem applies, since `(p - 1) * φ n` is a multiple of `p - 1`; the two cases are combined over
the prime factors of `n` using the fact that they are pairwise coprime and multiply to `n`.
-/

public section

namespace PaperLib

open Nat

/-- Euler's product formula on a squarefree integer: `φ n` is the product of `p - 1` over the
prime factors of `n`. -/
private lemma totient_eq_prod_primeFactors_of_squarefree' {n : ℕ} (hn : Squarefree n) :
    φ n = ∏ p ∈ n.primeFactors, (p - 1) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact Nat.squarefree_iff_prime_squarefree.mp hn 2 Nat.prime_two (dvd_zero 4)
  have h := Nat.totient_mul_prod_primeFactors n
  rw [Nat.prod_primeFactors_of_squarefree hn, mul_comm n] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn0) h

/-- A product of pairwise coprime divisors of `N` divides `N`. -/
private lemma prod_dvd_of_pairwise_coprime' {s : Finset ℕ} {N : ℕ}
    (hco : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a.Coprime b) (hd : ∀ a ∈ s, a ∣ N) :
    s.prod id ∣ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hco' : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x.Coprime y := fun x hx y hy =>
      hco x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    have hd' : ∀ x ∈ s, x ∣ N := fun x hx => hd x (Finset.mem_insert_of_mem hx)
    have hprod : s.prod id ∣ N := ih hco' hd'
    have hcop : a.Coprime (s.prod id) :=
      Nat.Coprime.prod_right fun b hb =>
        hco a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
          (by rintro rfl; exact ha hb)
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s)) hprod

/-- **Euler's theorem without coprimality**, for a squarefree modulus: `m ^ (φ n + 1) ≡ m`
modulo `n`, for every `m`. -/
theorem pow_totient_add_one_modEq {n m : ℕ} (hn : Squarefree n) :
    m ^ (φ n + 1) ≡ m [MOD n] := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact Nat.squarefree_iff_prime_squarefree.mp hn 2 Nat.prime_two (dvd_zero 4)
  have hφ : φ n = ∏ p ∈ n.primeFactors, (p - 1) :=
    totient_eq_prod_primeFactors_of_squarefree' hn
  have key : ∀ p ∈ n.primeFactors, p ∣ m ^ (φ n + 1) - m := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdiv : p - 1 ∣ φ n := by
      rw [hφ]
      exact Finset.dvd_prod_of_mem (f := fun q => q - 1) hp
    obtain ⟨t, ht⟩ := hdiv
    have hcong : m ^ (φ n + 1) ≡ m [MOD p] := by
      by_cases hpm : p ∣ m
      · have hm0 : m ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpm
        have hpow0 : m ^ (φ n + 1) ≡ 0 [MOD p] := by
          rw [Nat.modEq_zero_iff_dvd]
          exact dvd_pow hpm (by omega)
        exact hpow0.trans hm0.symm
      · have hcop : m.Coprime p := ((hpp.coprime_iff_not_dvd).mpr hpm).symm
        have hφp : Nat.totient p = p - 1 := Nat.totient_prime hpp
        have key2 := Nat.pow_add_mul_totient_mod_eq (x := m) (k := 1) (l := t) hpp.one_lt hcop
        rw [hφp] at key2
        have heq : φ n + 1 = 1 + t * (p - 1) := by rw [ht]; ring
        rw [heq]
        simpa [Nat.ModEq] using key2
    exact hcong.symm.dvd'
  have hprod : (∏ p ∈ n.primeFactors, p) ∣ m ^ (φ n + 1) - m := by
    refine prod_dvd_of_pairwise_coprime' ?_ key
    intro a ha b hb hab
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb)).mpr hab
  rw [Nat.prod_primeFactors_of_squarefree hn] at hprod
  have hle : m ≤ m ^ (φ n + 1) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · calc m = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ (φ n + 1) := Nat.pow_le_pow_right h (by omega)
  exact ((Nat.modEq_iff_dvd' hle).mpr hprod).symm

end PaperLib
