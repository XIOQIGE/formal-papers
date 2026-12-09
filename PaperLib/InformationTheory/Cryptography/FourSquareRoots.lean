/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Prod

import Mathlib.Tactic

/-!
# Square roots modulo a product of coprime moduli

For coprime `m` and `n` the Chinese remainder theorem gives a ring isomorphism
`ZMod.chineseRemainder h : ZMod (m * n) ≃+* ZMod m × ZMod n`. This file shows that the same
isomorphism describes the square roots as well: `x ^ 2 = y ^ 2` holds in `ZMod (m * n)` exactly
when the reductions of `x` and `y` to each factor satisfy the corresponding equation. Hence a
square root of `a ^ 2` modulo `m * n` is obtained by choosing a square root of the component of
`a` for each factor and recombining the two choices with the Chinese remainder theorem. When both
factors are odd primes and `a` is nonzero modulo both, this yields exactly four square roots.

## Main declarations

- `PaperLib.chineseRemainder_fst`, `PaperLib.chineseRemainder_snd`: the two components of
  `ZMod.chineseRemainder` are the reductions `ZMod.cast` to the factors.
- `PaperLib.sq_eq_sq_iff_components`: for coprime `m` and `n`, `x ^ 2 = y ^ 2` in `ZMod (m * n)`
  is equivalent to the componentwise square equalities.
- `PaperLib.sq_eq_sq_iff_crt`: if the two factors are prime, the components of `x` and `y`
  agree up to sign.
- `PaperLib.sqrtEquiv`: the square roots of `a ^ 2` modulo `m * n` correspond to pairs of square
  roots of the two components of `a`.
- `PaperLib.card_sqrt_eq_sq`: a nonzero element of `ZMod p`, for a prime `p ≠ 2`, has exactly two
  square roots of its square.
- `PaperLib.card_sqrt_eq_four`: for odd primes `p ≠ q` and `a` nonzero modulo both, the equation
  `x ^ 2 = a ^ 2` has exactly four solutions modulo `p * q`.

## Implementation notes

`ZMod.cast` is the reduction map between residue rings, and `chineseRemainder_fst` /
`chineseRemainder_snd` identify it with the projections of the CRT isomorphism. The forward
direction of `sq_eq_sq_iff_components` applies the ring homomorphisms `ZMod.castHom` to the
hypothesis; the reverse direction uses the injectivity of `ZMod.chineseRemainder`. The count of
four roots combines `sqrtEquiv` with the two-root count in the fields `ZMod p` and `ZMod q`.

## Scope

The results are purely algebraic. Nothing here uses the Blum-prime hypothesis that `-1` is a
quadratic non-residue, and nothing is said about the hardness of extracting square roots or of
factoring `p * q`, so no cryptographic security statement is proved. The oddness hypotheses are
needed only to make the four roots distinct; square equality itself is characterised for
arbitrary coprime moduli and arbitrary primes.
-/

public section

namespace PaperLib

/-! ### Components of the Chinese remainder isomorphism -/

/-- The first component of `ZMod.chineseRemainder h x` is `x` reduced modulo `m`. -/
lemma chineseRemainder_fst {m n : ℕ} (h : m.Coprime n) (x : ZMod (m * n)) :
    (ZMod.chineseRemainder h x).1 = (ZMod.cast x : ZMod m) := by
  simp [ZMod.chineseRemainder]

/-- The second component of `ZMod.chineseRemainder h x` is `x` reduced modulo `n`. -/
lemma chineseRemainder_snd {m n : ℕ} (h : m.Coprime n) (x : ZMod (m * n)) :
    (ZMod.chineseRemainder h x).2 = (ZMod.cast x : ZMod n) := by
  simp [ZMod.chineseRemainder]

/-! ### Square equality modulo a product of coprime moduli -/

/-- For coprime `m` and `n`, two residues modulo `m * n` have equal squares if and only if their
reductions modulo `m` and modulo `n` have equal squares. -/
theorem sq_eq_sq_iff_components {m n : ℕ} (hcop : m.Coprime n) (x y : ZMod (m * n)) :
    x ^ 2 = y ^ 2 ↔
      (ZMod.cast x : ZMod m) ^ 2 = (ZMod.cast y : ZMod m) ^ 2 ∧
        (ZMod.cast x : ZMod n) ^ 2 = (ZMod.cast y : ZMod n) ^ 2 := by
  constructor
  · intro h
    exact ⟨by simpa only [map_pow, ZMod.castHom_apply] using
        congrArg (ZMod.castHom (Nat.dvd_mul_right m n) (ZMod m)) h,
      by simpa only [map_pow, ZMod.castHom_apply] using
        congrArg (ZMod.castHom (Nat.dvd_mul_left n m) (ZMod n)) h⟩
  · rintro ⟨h1, h2⟩
    apply (ZMod.chineseRemainder hcop).injective
    rw [map_pow, map_pow]
    ext
    · simpa only [chineseRemainder_fst, pow_two, Prod.fst_mul] using h1
    · simpa only [chineseRemainder_snd, pow_two, Prod.snd_mul] using h2

/-- If both factors are prime, the components of two residues modulo `p * q` with equal squares
agree up to sign. Primality of both factors is essential: for `m = 8`, `n = 3`, `x = 1` and
`y = 5` we have `x ^ 2 = y ^ 2` modulo `24`, but `x` and `y` are neither equal nor opposite
modulo `8`. -/
theorem sq_eq_sq_iff_crt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hcop : p.Coprime q)
    (x y : ZMod (p * q)) :
    x ^ 2 = y ^ 2 ↔
      ((ZMod.chineseRemainder hcop x).1 = (ZMod.chineseRemainder hcop y).1 ∨
          (ZMod.chineseRemainder hcop x).1 = -(ZMod.chineseRemainder hcop y).1) ∧
        ((ZMod.chineseRemainder hcop x).2 = (ZMod.chineseRemainder hcop y).2 ∨
          (ZMod.chineseRemainder hcop x).2 = -(ZMod.chineseRemainder hcop y).2) := by
  have hp' : Fact p.Prime := ⟨hp⟩
  have hq' : Fact q.Prime := ⟨hq⟩
  rw [sq_eq_sq_iff_components hcop]
  simp only [chineseRemainder_fst, chineseRemainder_snd]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨sq_eq_sq_iff_eq_or_eq_neg.mp h1, sq_eq_sq_iff_eq_or_eq_neg.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨sq_eq_sq_iff_eq_or_eq_neg.mpr h1, sq_eq_sq_iff_eq_or_eq_neg.mpr h2⟩

/-! ### Square roots as Chinese remainder combinations -/

/-- The square roots of `a ^ 2` modulo `m * n` are, under the Chinese remainder theorem, exactly
the pairs consisting of a square root of the component of `a` modulo `m` and a square root of the
component of `a` modulo `n`. -/
def sqrtEquiv {m n : ℕ} (hcop : m.Coprime n) (a : ZMod (m * n)) :
    {x : ZMod (m * n) // x ^ 2 = a ^ 2} ≃
      {u : ZMod m // u ^ 2 = (ZMod.cast a : ZMod m) ^ 2} ×
        {v : ZMod n // v ^ 2 = (ZMod.cast a : ZMod n) ^ 2} :=
  ((ZMod.chineseRemainder hcop).toEquiv.subtypeEquiv
      (p := fun x => x ^ 2 = a ^ 2)
      (q := fun z => z.1 ^ 2 = (ZMod.cast a : ZMod m) ^ 2 ∧
        z.2 ^ 2 = (ZMod.cast a : ZMod n) ^ 2) fun x => by
      change x ^ 2 = a ^ 2 ↔
        (ZMod.chineseRemainder hcop x).1 ^ 2 = (ZMod.cast a : ZMod m) ^ 2 ∧
          (ZMod.chineseRemainder hcop x).2 ^ 2 = (ZMod.cast a : ZMod n) ^ 2
      rw [chineseRemainder_fst, chineseRemainder_snd]
      exact sq_eq_sq_iff_components hcop x a).trans
    (Equiv.subtypeProdEquivProd
      (p := fun u : ZMod m => u ^ 2 = (ZMod.cast a : ZMod m) ^ 2)
      (q := fun v : ZMod n => v ^ 2 = (ZMod.cast a : ZMod n) ^ 2))

/-! ### Counting the roots -/

/-- A nonzero element of `ZMod p`, for a prime `p ≠ 2`, has exactly two square roots of its
square. -/
lemma card_sqrt_eq_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) (ha : a ≠ 0) :
    Fintype.card {u : ZMod p // u ^ 2 = a ^ 2} = 2 := by
  have hp : p.Prime := Fact.out
  have htwo : (2 : ZMod p) ≠ 0 := by
    have htwo' : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro hzero
      rw [CharP.cast_eq_zero_iff (ZMod p) p] at hzero
      have hp2le : p ≤ 2 := Nat.le_of_dvd (by norm_num) hzero
      have := hp.two_le
      omega
    simpa using htwo'
  have hne : a ≠ -a := by
    intro h
    apply ha
    have hzero : (2 : ZMod p) * a = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp h
    rcases mul_eq_zero.mp hzero with h2 | ha'
    · exact absurd h2 htwo
    · exact ha'
  rw [Fintype.card_subtype]
  rw [show Finset.univ.filter (fun u : ZMod p => u ^ 2 = a ^ 2) = {a, -a} by
    ext u
    simp [sq_eq_sq_iff_eq_or_eq_neg]]
  exact Finset.card_pair hne

/-- For odd primes `p ≠ q` and a residue `a` that is nonzero modulo both, the equation
`x ^ 2 = a ^ 2` has exactly four solutions modulo `p * q`. -/
theorem card_sqrt_eq_four {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (a : ZMod (p * q))
    (hap : (ZMod.cast a : ZMod p) ≠ 0) (haq : (ZMod.cast a : ZMod q) ≠ 0) :
    Fintype.card {x : ZMod (p * q) // x ^ 2 = a ^ 2} = 4 := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  rw [Fintype.card_congr (sqrtEquiv hcop a), Fintype.card_prod,
    card_sqrt_eq_sq hp2 (ZMod.cast a : ZMod p) hap,
    card_sqrt_eq_sq hq2 (ZMod.cast a : ZMod q) haq]

/-! ### A concrete instance -/

/-- The four square roots of `1` modulo `15 = 3 * 5` are `1`, `4`, `11` and `14`, so the bound of
`card_sqrt_eq_four` is attained. This instance checks that the hypotheses of that theorem are
jointly satisfiable with `p = 3`, `q = 5` and `a = 1`. -/
example : Fintype.card {x : ZMod (3 * 5) // x ^ 2 = (1 : ZMod (3 * 5)) ^ 2} = 4 := by
  have h3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h13 : (ZMod.cast (1 : ZMod (3 * 5)) : ZMod 3) ≠ 0 := by norm_num
  have h15 : (ZMod.cast (1 : ZMod (3 * 5)) : ZMod 5) ≠ 0 := by norm_num
  exact card_sqrt_eq_four (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) 1 h13 h15

end PaperLib
