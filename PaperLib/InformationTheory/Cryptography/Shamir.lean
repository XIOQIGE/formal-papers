/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Erase
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Shamir Secret Sharing: Lagrange Reconstruction Correctness

Shamir's $(k, n)$ threshold secret-sharing scheme represents a secret as the constant term
$f(0)$ of a polynomial $f$ of degree less than $k$ over a field $K$, and gives participant $i$
the share $f(i)$. Any $k$ distinct participants can recover the secret by evaluating the
Lagrange interpolation polynomial of their shares at the origin.

This module proves the reconstruction identity: if `f.natDegree < k`, the share set `s` has
`k` elements, and `shamirShare f i = f.eval i` denotes the share of participant `i`, then

`f.eval 0 = ∑ i ∈ s, f.eval i * ∏ j ∈ s.erase i, (0 - j) / (i - j)`.

In fact the interpolation formula is proved at an arbitrary point `x`
(`lagrange_interpolation_eval`), the case `x = 0` being the reconstruction step of the scheme.
Distinctness of the participants is automatic since `s` is a `Finset`; the hypothesis
`f.natDegree < k` is the degree bound that makes the interpolant unique.

## Main definitions

- `PaperLib.shamirShare`: the share `f.eval i` handed to participant `i`.
- `PaperLib.shamirLagrangeCoeff`: the Lagrange coefficient
  $\prod_{j \in s \setminus \{i\}} (0 - j)/(i - j)$ of participant `i` for the share set `s`.

## Main results

- `PaperLib.eval_lagrange_basis`: evaluation of a Lagrange basis polynomial at any point.
- `PaperLib.lagrange_interpolation_eval`: the Lagrange interpolation formula at any point,
  for a polynomial whose `natDegree` is smaller than the number of shares.
- `PaperLib.shamir_reconstruct`: reconstruction of the secret `f.eval 0` from `k` shares.
- `PaperLib.shamir_reconstruct_coeff`: the same reconstruction identity in terms of the
  definitions `shamirShare` and `shamirLagrangeCoeff`.

## What is not proved

The information-theoretic security of the scheme is not formalized: this file proves only
reconstruction correctness from `k` shares, not that fewer than `k` shares are independent of
the secret. The finite-field arithmetic underlying real deployments is not modelled beyond the
abstract `Field` typeclass.
-/

public section

namespace PaperLib

/-- The share of participant `i` in Shamir's scheme for the secret polynomial `f`. -/
def shamirShare {K : Type*} [Field K] (f : Polynomial K) (i : K) : K :=
  f.eval i

/-- The Lagrange coefficient at the origin of participant `i` for the share set `s`:
$\prod_{j \in s \setminus \{i\}} (0 - j)/(i - j)$. -/
def shamirLagrangeCoeff {K : Type*} [Field K] [DecidableEq K] (s : Finset K) (i : K) : K :=
  ∏ j ∈ s.erase i, (0 - j) / (i - j)

/-- Evaluation of the Lagrange basis polynomial at an arbitrary point: for pairwise distinct
nodes indexed by a `Finset`, the basis polynomial of `i` takes the value
`∏ j ∈ s.erase i, (x - j) / (i - j)` at `x`. -/
theorem eval_lagrange_basis {K : Type*} [Field K] [DecidableEq K]
    (s : Finset K) (i x : K) :
    (Lagrange.basis s id i).eval x = ∏ j ∈ s.erase i, (x - j) / (i - j) := by
  rw [Lagrange.basis, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [div_eq_mul_inv, mul_comm]
  rfl

/-- The Lagrange interpolation formula at an arbitrary point `x`: a polynomial `f` with
`f.natDegree < #s` is recovered at `x` from its values on the finset `s`. -/
theorem lagrange_interpolation_eval {K : Type*} [Field K] [DecidableEq K]
    (f : Polynomial K) (k : ℕ) (hf : f.natDegree < k) (s : Finset K) (hs : s.card = k)
    (x : K) :
    f.eval x = ∑ i ∈ s, f.eval i * ∏ j ∈ s.erase i, (x - j) / (i - j) := by
  by_cases hf0 : f = 0
  · subst hf0
    simp
  · have hcard : f.natDegree < s.card := by
      rw [hs]
      exact hf
    have hdeg : f.degree < (s.card : WithBot ℕ) :=
      (Polynomial.natDegree_lt_iff_degree_lt hf0).mp hcard
    have hf_eq : f = Lagrange.interpolate s id fun i => f.eval i :=
      Lagrange.eq_interpolate (v := id) Function.injective_id.injOn hdeg
    calc
      f.eval x = (Lagrange.interpolate s id fun i => f.eval i).eval x :=
        congrArg (Polynomial.eval x) hf_eq
      _ = ∑ i ∈ s, f.eval i * ∏ j ∈ s.erase i, (x - j) / (i - j) := by
        rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, eval_lagrange_basis]

/-- **Shamir reconstruction.** The secret `f.eval 0` is recovered from any `k` distinct shares
`f.eval i` (`i ∈ s`) of a polynomial `f` of degree less than `k`, using the Lagrange
interpolation coefficients at the origin. -/
theorem shamir_reconstruct {K : Type*} [Field K] [DecidableEq K]
    (f : Polynomial K) (k : ℕ) (hf : f.natDegree < k) (s : Finset K) (hs : s.card = k) :
    f.eval 0 = ∑ i ∈ s, f.eval i * ∏ j ∈ s.erase i, (0 - j) / (i - j) :=
  lagrange_interpolation_eval f k hf s hs 0

/-- Shamir reconstruction in terms of the definitions `shamirShare` and `shamirLagrangeCoeff`. -/
theorem shamir_reconstruct_coeff {K : Type*} [Field K] [DecidableEq K]
    (f : Polynomial K) (k : ℕ) (hf : f.natDegree < k) (s : Finset K) (hs : s.card = k) :
    shamirShare f 0 = ∑ i ∈ s, shamirShare f i * shamirLagrangeCoeff s i := by
  simpa only [shamirShare, shamirLagrangeCoeff] using shamir_reconstruct f k hf s hs

end PaperLib
