/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index

import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic

/-!
# Quadratic residues and nonresidues modulo an odd prime

For an odd prime `p`, exactly half of the nonzero residues modulo `p` are quadratic residues.
Equivalently, the squaring map `x ↦ x ^ 2` on the unit group `(ZMod p)ˣ` has kernel `{1, -1}`
and its image has cardinality `(p - 1) / 2`.

This module establishes:
1. `PaperLib.units_sq_eq_one_iff`: in `(ZMod p)ˣ`, `x ^ 2 = 1` holds exactly for `x = 1` and
   `x = -1`.
2. `PaperLib.sq_kernel_eq`: the set of solutions of `x ^ 2 = 1` in `(ZMod p)ˣ` is `{1, -1}`.
3. `PaperLib.card_range_sq`: the range of the squaring homomorphism `sqHom p` has cardinality
   `(p - 1) / 2`.
4. `PaperLib.card_sq_image`: the number of squares in `(ZMod p)ˣ` is `(p - 1) / 2`.

Nothing about which residues are squares (Euler's criterion, quadratic reciprocity) is proved
here: only the count of squares and the structure of the kernel of squaring are obtained.

## Main results

* `PaperLib.units_sq_eq_one_iff`
* `PaperLib.sq_kernel_eq`
* `PaperLib.card_range_sq`
* `PaperLib.card_sq_image`
-/

public section

namespace PaperLib

variable {p : ℕ} [Fact p.Prime]

/-- The squaring map `x ↦ x ^ 2` on the unit group `(ZMod p)ˣ`, as a monoid homomorphism. -/
@[expose] def sqHom (p : ℕ) : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom 2

@[simp]
theorem sqHom_apply (x : (ZMod p)ˣ) : sqHom p x = x ^ 2 := rfl

/-- In the unit group modulo a prime, `x ^ 2 = 1` holds exactly for `x = 1` and `x = -1`. -/
theorem units_sq_eq_one_iff (x : (ZMod p)ˣ) : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro hx
    have hx' : (x : ZMod p) ^ 2 = 1 := by
      simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hx
    rcases sq_eq_one_iff.mp hx' with h | h
    · exact Or.inl (Units.ext (by simpa using h))
    · exact Or.inr (Units.ext (by simpa using h))
  · rintro (rfl | rfl)
    · simp
    · refine Units.ext ?_
      simp

/-- The solutions of `x ^ 2 = 1` in `(ZMod p)ˣ` form the two-element set `{1, -1}`. -/
theorem sq_kernel_eq (hp : 2 < p) :
    {x : (ZMod p)ˣ | x ^ 2 = 1} = {1, -1} := by
  have h2p : Fact (2 < p) := ⟨hp⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact units_sq_eq_one_iff x

/-- The range of the squaring map on `(ZMod p)ˣ` has cardinality `(p - 1) / 2`. -/
theorem card_range_sq (hp : 2 < p) :
    Fintype.card (sqHom p).range = (p - 1) / 2 := by
  have h2p : Fact (2 < p) := ⟨hp⟩
  have hpne : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient p, Nat.totient_prime (Fact.out : p.Prime)]
  have hne : (1 : (ZMod p)ˣ) ≠ -1 := by
    intro h
    have h' : (1 : ZMod p) = -1 := by
      simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) h
    exact ZMod.neg_one_ne_one h'.symm
  have hker : Fintype.card (sqHom p).ker = 2 := by
    rw [Fintype.card_subtype]
    have hfilter : (Finset.univ.filter (fun x : (ZMod p)ˣ => x ∈ (sqHom p).ker))
        = {1, -1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, MonoidHom.mem_ker, sqHom_apply]
      exact units_sq_eq_one_iff x
    rw [hfilter]
    exact Finset.card_pair hne
  have hlagrange : Fintype.card (sqHom p).ker * Fintype.card (sqHom p).range
      = Fintype.card (ZMod p)ˣ := by
    simpa only [Nat.card_eq_fintype_card] using Subgroup.card_ker_mul_card_range (sqHom p)
  have h2 : 2 * Fintype.card (sqHom p).range = p - 1 := by
    rw [← hker, hlagrange, hcard]
  rw [← h2]
  exact (Nat.mul_div_cancel_left _ (by norm_num : (0 : ℕ) < 2)).symm

/-- Exactly half of the elements of `(ZMod p)ˣ` are squares, for an odd prime `p`. -/
theorem card_sq_image (hp : 2 < p) :
    (Finset.univ.filter (fun x : (ZMod p)ˣ => ∃ y, y ^ 2 = x)).card = (p - 1) / 2 := by
  have hfilter : (Finset.univ.filter (fun x : (ZMod p)ˣ => ∃ y, y ^ 2 = x))
      = Finset.univ.filter (fun x : (ZMod p)ˣ => x ∈ (sqHom p).range) := by
    apply Finset.filter_congr
    intro x _
    simp only [MonoidHom.mem_range, sqHom_apply]
  calc (Finset.univ.filter (fun x : (ZMod p)ˣ => ∃ y, y ^ 2 = x)).card
      = (Finset.univ.filter (fun x : (ZMod p)ˣ => x ∈ (sqHom p).range)).card := by
        rw [hfilter]
    _ = Fintype.card (sqHom p).range := (Fintype.card_subtype _).symm
    _ = (p - 1) / 2 := card_range_sq hp

end PaperLib
