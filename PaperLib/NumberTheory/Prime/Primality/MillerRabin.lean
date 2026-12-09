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
# Correctness of the Miller–Rabin test

Miller–Rabin tests a natural number `p` for primality by writing `p - 1 = 2 ^ s * d` with `d` odd
and checking, for a base `a`, whether the sequence

`a ^ d, a ^ (2 * d), a ^ (4 * d), …, a ^ (2 ^ s * d)`

reaches `1` before it reaches a square root of `1` other than `-1`. A base that fails the test is a
*witness* for compositeness; the test is run over several bases, and `p` is reported prime when no
base is a witness.

This module proves the soundness direction, which is unconditional: **a prime number admits no
witness**. The only arithmetic inputs are Fermat's little theorem in `ZMod p`
(`ZMod.pow_card`) and the fact that a square root of `1` in a field is `1` or `-1`
(`sq_eq_one_iff`). The converse direction — that a composite number has a witness with probability
at least `3/4` over a random base — is the efficiency statement of the test and is not treated here.

## Main declarations

- `PaperLib.IsMillerRabinWitness`: a base that exposes `p` as composite.
- `PaperLib.millerRabin_pow_sq_eq`: the squaring step of the sequence.
- `PaperLib.millerRabin_passes`: primes are not exposed by any base.
-/

public section

namespace PaperLib

/-- A base `a` is a Miller–Rabin witness that `p` (with `p - 1 = 2 ^ s * d`) is composite when `a`
neither satisfies `a ^ d = 1` nor has a term of the squaring sequence equal to `-1`. -/
def IsMillerRabinWitness (p s d : ℕ) (a : ZMod p) : Prop :=
  a ^ d ≠ 1 ∧ ∀ i < s, a ^ (2 ^ i * d) ≠ -1

/-- Squaring `a ^ (2 ^ i * d)` advances the sequence by one step. -/
theorem millerRabin_pow_sq_eq (p : ℕ) (a : ZMod p) (i d : ℕ) :
    (a ^ (2 ^ i * d)) ^ 2 = a ^ (2 ^ (i + 1) * d) := by
  rw [← pow_mul]
  congr 1
  rw [pow_succ]
  ring

/-- **Soundness of Miller–Rabin**: if `p` is prime and `p - 1 = 2 ^ s * d`, then no base `a ≠ 0`
is a witness, so the test always reports `p` as a probable prime. (The case `s = 0`, which only
occurs for `p = 2`, holds trivially.) -/
theorem millerRabin_passes {p s d : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hpd : p - 1 = 2 ^ s * d) (a : ZMod p) (ha : a ≠ 0) :
    a ^ d = 1 ∨ ∃ i, i < s ∧ a ^ (2 ^ i * d) = -1 := by
  by_cases h : a ^ d = 1
  · exact Or.inl h
  · right
    have hp0 : p ≠ 0 := by omega
    have hfermat : a ^ (p - 1) = 1 := by
      have hpow : a ^ (p - 1) * a = a := by
        rw [← pow_succ, Nat.sub_one_add_one hp0]
        exact ZMod.pow_card a
      have h' : a ^ (p - 1) * a = 1 * a := by rw [one_mul]; exact hpow
      exact mul_right_cancel₀ ha h'
    have htop : a ^ (2 ^ s * d) = 1 := by
      rw [← hpd]
      exact hfermat
    let hex : ∃ i, a ^ (2 ^ i * d) = 1 := ⟨s, htop⟩
    have hi_prop : a ^ (2 ^ Nat.find hex * d) = 1 := Nat.find_spec hex
    have hi_min : ∀ j < Nat.find hex, a ^ (2 ^ j * d) ≠ 1 :=
      fun j hj => Nat.find_min hex hj
    have hi_pos : 0 < Nat.find hex := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · rw [h0] at hi_prop
        simp only [pow_zero, one_mul] at hi_prop
        exact absurd hi_prop h
      · exact h0
    have hle : Nat.find hex ≤ s := by
      by_contra hlt
      exact hi_min s (by omega) htop
    refine ⟨Nat.find hex - 1, by omega, ?_⟩
    have hprev : a ^ (2 ^ (Nat.find hex - 1) * d) ≠ 1 := hi_min _ (by omega)
    have hsquare : (a ^ (2 ^ (Nat.find hex - 1) * d)) ^ 2 = 1 := by
      rw [millerRabin_pow_sq_eq]
      have hstep : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [hstep, hi_prop]
    rcases sq_eq_one_iff.mp hsquare with h1 | h1
    · exact absurd h1 hprev
    · exact h1

/-- Restatement in terms of `PaperLib.IsMillerRabinWitness`: a prime has no witness. -/
theorem not_isMillerRabinWitness {p s d : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hpd : p - 1 = 2 ^ s * d) {a : ZMod p} (ha : a ≠ 0) :
    ¬ IsMillerRabinWitness p s d a := by
  rintro ⟨hne, hall⟩
  rcases millerRabin_passes hp2 hpd a ha with h1 | ⟨i, hi, hin⟩
  · exact hne h1
  · exact hall i hi hin

end PaperLib
