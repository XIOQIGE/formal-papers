/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Tactic

/-!
# Square roots modulo a prime

For a prime `p`, the quadratic equation `x ^ 2 = c` over the prime field `ZMod p` has at most two
solutions, and two elements of `ZMod p` have the same square exactly when they are equal or
negatives of one another. These are the two elementary facts behind the Rabin/Blum signature and
encryption schemes: modulo a product `p * q` of two distinct Blum primes every quadratic residue
has exactly four square roots, and the "at most two roots modulo a prime" half proved here is
what makes the Chinese-remainder decomposition produce exactly four.

## Main results

* `PaperLib.sq_eq_sq_iff_eq_or_eq_neg`: for `a b : ZMod p` with `p` prime,
  `a ^ 2 = b ^ 2 ↔ a = b ∨ a = -b`.
* `PaperLib.sq_eq_sq_card_le_two`: for `c : ZMod p` with `p` prime, the set of square roots of `c`
  has at most two elements.
* `PaperLib.IsBlumPrime`: a prime `p` with `p % 4 = 3`.
* `PaperLib.not_isSquare_neg_one_of_mod_four_eq_three`,
  `PaperLib.IsBlumPrime.not_isSquare_neg_one`: `-1` is not a square modulo a prime `p` with
  `p % 4 = 3`, so `-1` is a non-residue modulo a Blum prime.

## Scope

This module proves only the "at most two roots modulo a prime" half of the four-square-root
theorem for a product of two Blum primes. It does **not** construct the four roots modulo
`p * q`, does not treat the Chinese-remainder decomposition of `ZMod (p * q)` into `ZMod p ×
ZMod q`, and says nothing about the computational hardness assumptions (integer factoring,
quadratic residuosity) on which the security of the Rabin/Blum schemes rests.

Every theorem in this module is proved under standard Lean axioms.
-/

public section

namespace PaperLib

/-- In the prime field `ZMod p`, two elements have the same square exactly when they are equal or
negatives of each other. The proof rewrites `a ^ 2 = b ^ 2` as the vanishing of the product
`(a - b) * (a + b)` and appeals to the absence of zero divisors in a field. -/
theorem sq_eq_sq_iff_eq_or_eq_neg {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    a ^ 2 = b ^ 2 ↔ a = b ∨ a = -b := by
  constructor
  · intro h
    have hprod : (a - b) * (a + b) = 0 := by
      rw [mul_comm (a - b) (a + b), ← sq_sub_sq a b, h, sub_self]
    rcases mul_eq_zero.mp hprod with h₁ | h₁
    · exact Or.inl (sub_eq_zero.mp h₁)
    · exact Or.inr (eq_neg_iff_add_eq_zero.mpr h₁)
  · rintro (rfl | rfl)
    · rfl
    · exact neg_sq b

/-- A quadratic equation `x ^ 2 = c` over the prime field `ZMod p` has at most two solutions. -/
theorem sq_eq_sq_card_le_two {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (Finset.univ.filter (fun x : ZMod p => x ^ 2 = c)).card ≤ 2 := by
  classical
  by_cases hc : ∃ a : ZMod p, a ^ 2 = c
  · obtain ⟨a, ha⟩ := hc
    have hsub : Finset.univ.filter (fun x : ZMod p => x ^ 2 = c) ⊆ {a, -a} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hsq : x ^ 2 = a ^ 2 := by rw [hx, ha]
      rcases (sq_eq_sq_iff_eq_or_eq_neg x a).mp hsq with h | h <;> simp [h]
    refine (Finset.card_le_card hsub).trans ?_
    exact (Finset.card_insert_le a {-a}).trans (by simp)
  · rw [not_exists] at hc
    have hempty : Finset.univ.filter (fun x : ZMod p => x ^ 2 = c) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      exact hc x hx
    rw [hempty]
    simp

/-- A *Blum prime* is a prime `p` that is congruent to `3` modulo `4`; these are exactly the
primes for which `-1` is a quadratic non-residue and which are used as the factors of a
Rabin/Blum modulus. -/
def IsBlumPrime (p : ℕ) : Prop := p.Prime ∧ p % 4 = 3

/-- The prime `7` is a Blum prime, so the predicate `PaperLib.IsBlumPrime` is not vacuous. -/
theorem isBlumPrime_seven : IsBlumPrime 7 := ⟨by norm_num, by norm_num⟩

/-- Fermat's little theorem rules out `-1` being a square modulo a prime `p ≡ 3 (mod 4)`: if
`x ^ 2 = -1`, then `x ^ (p - 1) = (x ^ 2) ^ ((p - 1) / 2) = (-1) ^ ((p - 1) / 2) = -1`, since
`(p - 1) / 2` is odd, whereas Fermat gives `x ^ (p - 1) = 1`; hence `2 = 0` in `ZMod p`, forcing
`p = 2`, which contradicts `p % 4 = 3`. This is the Blum-prime formulation of Mathlib's
`ZMod.exists_sq_eq_neg_one_iff`; the proof below is self-contained and only uses Fermat's little
theorem, so the module needs no Legendre-symbol machinery. -/
theorem not_isSquare_neg_one_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    ¬ IsSquare (-1 : ZMod p) := by
  rintro ⟨x, hx⟩
  have hx2 : x ^ 2 = -1 := by
    rw [pow_two]
    exact hx.symm
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num : 2 ≠ 0)] at hx2
    have h : (-1 : ZMod p) = 0 := hx2.symm
    rw [neg_eq_zero] at h
    exact one_ne_zero h
  have hfermat : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hpodd : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hm : (p - 1) / 2 = 2 * (p / 4) + 1 := by omega
  have hneg : (-1 : ZMod p) ^ ((p - 1) / 2) = -1 := by
    rw [hm, pow_succ, pow_mul]
    simp
  have hxpow : x ^ (p - 1) = -1 := by
    conv_lhs => rw [hpodd]
    rw [pow_mul, hx2, hneg]
  rw [hxpow] at hfermat
  have h2 : (2 : ZMod p) = 0 := by linear_combination -hfermat
  have hdvd : p ∣ 2 := by
    have h2' : ((2 : ℕ) : ZMod p) = 0 := by push_cast; exact h2
    exact (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h2'
  have hp2 : p = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
    · omega
    · exact h
  rw [hp2] at hp
  omega

/-- `-1` is a quadratic non-residue modulo every Blum prime. -/
theorem IsBlumPrime.not_isSquare_neg_one {p : ℕ} (hp : IsBlumPrime p) :
    ¬ IsSquare (-1 : ZMod p) :=
  @not_isSquare_neg_one_of_mod_four_eq_three p ⟨hp.1⟩ hp.2

end PaperLib
