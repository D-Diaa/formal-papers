/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.BoundedEngel.Defs

/-!
# Torsion Identities and Nilpotency of $2$-Engel Lie Algebras

This module establishes the classical $3$-torsion and $4$-torsion identities for $2$-Engel Lie
rings and deduces nilpotency of class at most $2$ when $3$ is invertible and of class at most $3$
when $2$ is invertible, all under standard Lean axioms:

1. **Alternating and cyclic trilinear identities** (`PaperLib.LieRing.lie_lie_swap_left`,
   `PaperLib.LieRing.lie_lie_eq_zero_of_isBoundedEngel_two`,
   `PaperLib.LieRing.lie_lie_swap_right`, `PaperLib.LieRing.lie_lie_cycle`,
   `PaperLib.LieRing.three_nsmul_lie_lie_eq_zero`): linearizing `⁅⁅y, x⁆, x⁆ = 0` shows that
   `(x, y, z) ↦ ⁅⁅x, y⁆, z⁆` is alternating and cyclically invariant, so the Jacobi identity yields
   `3 • ⁅⁅x, y⁆, z⁆ = 0`.
2. **Four-fold bracket torsion** (`PaperLib.LieRing.lie_lie_eq_two_nsmul_lie_lie_lie`,
   `PaperLib.LieRing.four_nsmul_lie_lie_lie_eq_zero`): applying the derivation `ad ⁅x, y⁆` to
   `⁅z, w⁆` and using skew-symmetry and cyclic invariance gives
   `2 • ⁅⁅⁅x, y⁆, z⁆, w⁆ = -2 • ⁅⁅⁅x, y⁆, z⁆, w⁆`, hence `4 • ⁅⁅⁅x, y⁆, z⁆, w⁆ = 0`.
3. **Nilpotency over rings with invertible $3$ or $2$**
   (`PaperLib.LieAlgebra.lowerCentralSeries_two_eq_bot_of_isBoundedEngel_two`,
   `PaperLib.LieAlgebra.lowerCentralSeries_three_eq_bot_of_isBoundedEngel_two`,
   `PaperLib.LieAlgebra.isNilpotent_of_isBoundedEngel_two_of_isUnit_three`,
   `PaperLib.LieAlgebra.isNilpotent_of_isBoundedEngel_two_of_isUnit_two`): scaling out the
   torsion on generating brackets of the zero-based lower central series shows
   `lowerCentralSeries R L L 2 = ⊥` when `IsUnit (3 : R)` and `lowerCentralSeries R L L 3 = ⊥`
   when `IsUnit (2 : R)`.

## Main results

* `PaperLib.LieRing.lie_lie_swap_left`, `PaperLib.LieRing.lie_lie_eq_zero_of_isBoundedEngel_two`,
  `PaperLib.LieRing.lie_lie_swap_right`, `PaperLib.LieRing.lie_lie_cycle`.
* `PaperLib.LieRing.three_nsmul_lie_lie_eq_zero`,
  `PaperLib.LieRing.lie_lie_eq_two_nsmul_lie_lie_lie`,
  `PaperLib.LieRing.four_nsmul_lie_lie_lie_eq_zero`.
* `PaperLib.LieAlgebra.lowerCentralSeries_two_eq_bot_of_isBoundedEngel_two`,
  `PaperLib.LieAlgebra.lowerCentralSeries_three_eq_bot_of_isBoundedEngel_two`.
* `PaperLib.LieAlgebra.isNilpotent_of_isBoundedEngel_two_of_isUnit_three`,
  `PaperLib.LieAlgebra.isNilpotent_of_isBoundedEngel_two_of_isUnit_two`.

## References

* P. J. Higgins, *"Lie rings satisfying the Engel condition"*, *Proc. Cambridge Philos. Soc.*
  **50** (1954), 8–15.
* M. Vaughan-Lee, *The Restricted Burnside Problem*, Oxford University Press, 1993,
  DOI `10.1093/oso/9780198537861.001.0001`.
* Y. A. Bahturin, *Identical Relations in Lie Algebras*, De Gruyter, Berlin, 2021,
  DOI `10.1515/9783110566659`.
* N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 1–3*, Springer-Verlag, Berlin, 1998,
  Ch. I, §4.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*,
  Graduate Texts in Mathematics **9**, Springer-Verlag, New York–Berlin, 1972, Ch. I, §3.

## Tags

Lie ring, Lie algebra, 2-Engel identity, torsion, nilpotency
-/

public section

namespace PaperLib

namespace LieRing

open _root_.LieRing

section TwoEngelIdentities

variable {L : Type*} [_root_.LieRing L]

/-- Swapping the first two entries of a left-normed triple Lie bracket negates the bracket. -/
theorem lie_lie_swap_left (x y z : L) : ⁅⁅x, y⁆, z⁆ = -⁅⁅y, x⁆, z⁆ := by
  rw [← lie_skew x y, neg_lie]

variable [IsBoundedEngel 2 L]

/-- In a $2$-Engel Lie ring, every $2$-fold right Engel bracket `⁅⁅y, x⁆, x⁆` vanishes. -/
theorem lie_lie_eq_zero_of_isBoundedEngel_two (y x : L) : ⁅⁅y, x⁆, x⁆ = 0 :=
  engelBracket_eq_zero (n := 2) y x

/-- Linearizing `⁅⁅y, x⁆, x⁆ = 0` in `x` shows that a $2$-Engel Lie ring is skew-symmetric in the
last two entries of `⁅⁅y, x⁆, z⁆`. -/
theorem lie_lie_swap_right (y x z : L) : ⁅⁅y, x⁆, z⁆ = -⁅⁅y, z⁆, x⁆ := by
  have h0 : ⁅⁅y, x + z⁆, x + z⁆ = 0 := lie_lie_eq_zero_of_isBoundedEngel_two y (x + z)
  simp only [lie_add, add_lie, lie_lie_eq_zero_of_isBoundedEngel_two, zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_right h0

/-- In a $2$-Engel Lie ring, the left-normed triple bracket `⁅⁅x, y⁆, z⁆` is invariant under
cyclic permutations of `(x, y, z)`. -/
theorem lie_lie_cycle (x y z : L) : ⁅⁅y, z⁆, x⁆ = ⁅⁅x, y⁆, z⁆ := by
  rw [lie_lie_swap_left y z x, lie_lie_swap_right z y x, neg_neg,
    lie_lie_swap_left z x y, lie_lie_swap_right x z y, neg_neg]

/-- In a $2$-Engel Lie ring, every left-normed triple Lie bracket is $3$-torsion:
`3 • ⁅⁅x, y⁆, z⁆ = 0`. -/
theorem three_nsmul_lie_lie_eq_zero (x y z : L) : 3 • ⁅⁅x, y⁆, z⁆ = 0 := by
  have hjac := leibniz_lie x y z
  rw [← lie_skew x ⁅y, z⁆, ← lie_skew y ⁅x, z⁆, lie_lie_cycle x y z,
    ← lie_skew x z, neg_lie, neg_neg, (lie_lie_cycle z x y).symm] at hjac
  have hsum : ⁅⁅x, y⁆, z⁆ + (⁅⁅x, y⁆, z⁆ + ⁅⁅x, y⁆, z⁆) = 0 :=
    add_eq_zero_iff_neg_eq.mpr hjac
  rwa [← three_nsmul] at hsum

/-- In a $2$-Engel Lie ring, `⁅⁅x, y⁆, ⁅z, w⁆⁆ = 2 • ⁅⁅⁅x, y⁆, z⁆, w⁆`. -/
theorem lie_lie_eq_two_nsmul_lie_lie_lie (x y z w : L) :
    ⁅⁅x, y⁆, ⁅z, w⁆⁆ = 2 • ⁅⁅⁅x, y⁆, z⁆, w⁆ := by
  rw [leibniz_lie ⁅x, y⁆ z w, ← lie_skew z ⁅⁅x, y⁆, w⁆, lie_lie_swap_right ⁅x, y⁆ w z,
    neg_neg, ← two_nsmul]

/-- In a $2$-Engel Lie ring, every $4$-fold left-normed Lie bracket is $4$-torsion:
`4 • ⁅⁅⁅x, y⁆, z⁆, w⁆ = 0`. -/
theorem four_nsmul_lie_lie_lie_eq_zero (x y z w : L) : 4 • ⁅⁅⁅x, y⁆, z⁆, w⁆ = 0 := by
  have h1 := lie_lie_eq_two_nsmul_lie_lie_lie x y z w
  have h2 := lie_lie_eq_two_nsmul_lie_lie_lie z w x y
  have hcyc : ⁅⁅⁅z, w⁆, x⁆, y⁆ = ⁅⁅⁅x, y⁆, z⁆, w⁆ := by
    rw [lie_lie_cycle x z w, lie_lie_swap_right ⁅x, z⁆ w y, lie_lie_swap_right x z y,
      neg_lie, neg_neg]
  rw [← lie_skew ⁅x, y⁆ ⁅z, w⁆, h2, hcyc] at h1
  have hsum : 2 • ⁅⁅⁅x, y⁆, z⁆, w⁆ + 2 • ⁅⁅⁅x, y⁆, z⁆, w⁆ = 0 :=
    add_eq_zero_iff_neg_eq.mpr h1
  rwa [← add_nsmul] at hsum

end TwoEngelIdentities

end LieRing

namespace LieAlgebra

open _root_.LieAlgebra

section Nilpotency

variable {R L : Type*} [CommRing R] [_root_.LieRing L] [_root_.LieAlgebra R L]

private theorem eq_zero_of_nsmul_eq_zero_of_isUnit {k : ℕ} (hk : IsUnit (k : R)) {z : L}
    (hz : k • z = 0) : z = 0 := by
  have hr : (k : R) • z = 0 := by rwa [Nat.cast_smul_eq_nsmul]
  exact hk.smul_eq_zero.mp hr

private theorem lowerCentralSeries_succ_eq_bot_of {k : ℕ}
    (h : ∀ x : L, ∀ u ∈ LieModule.lowerCentralSeries R L L k, ⁅x, u⁆ = 0) :
    LieModule.lowerCentralSeries R L L (k + 1) = ⊥ := by
  rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule, ← le_bot_iff,
    LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
    Submodule.span_le]
  rintro _ ⟨x, -, u, hu, rfl⟩
  exact h x u hu

private theorem lowerCentralSeries_succ_le_ker {k : ℕ} {f : L →ₗ[R] L}
    (h : ∀ y : L, ∀ v ∈ LieModule.lowerCentralSeries R L L k, f ⁅y, v⁆ = 0) {u : L}
    (hu : u ∈ LieModule.lowerCentralSeries R L L (k + 1)) : f u = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
  change u ∈ LinearMap.ker f
  refine Submodule.span_le.mpr ?_ hu
  rintro _ ⟨y, -, v, hv, rfl⟩
  exact h y v hv

variable [_root_.LieRing.IsBoundedEngel 2 L]

private theorem lie_lie_eq_zero_of_isUnit_three (h3 : IsUnit (3 : R)) (x y z : L) :
    ⁅x, ⁅y, z⁆⁆ = 0 := by
  have hzero : ⁅⁅y, z⁆, x⁆ = 0 :=
    eq_zero_of_nsmul_eq_zero_of_isUnit h3 (LieRing.three_nsmul_lie_lie_eq_zero y z x)
  rw [← lie_skew x ⁅y, z⁆, hzero, neg_zero]

private theorem lie_lie_lie_eq_zero_of_isUnit_two (h2 : IsUnit (2 : R)) (x y z w : L) :
    ⁅x, ⁅y, ⁅z, w⁆⁆⁆ = 0 := by
  have h4 : IsUnit (4 : R) := by
    have hsq : IsUnit ((2 : R) ^ 2) := h2.pow 2
    rwa [show (2 : R) ^ 2 = (4 : R) by norm_num] at hsq
  have hzero : ⁅⁅⁅z, w⁆, y⁆, x⁆ = 0 :=
    eq_zero_of_nsmul_eq_zero_of_isUnit h4 (LieRing.four_nsmul_lie_lie_lie_eq_zero z w y x)
  rw [← lie_skew x ⁅y, ⁅z, w⁆⁆, ← lie_skew y ⁅z, w⁆, neg_lie, hzero, neg_zero, neg_zero]

/-- If `L` is a $2$-Engel Lie algebra over a commutative ring `R` in which `3` is a unit, then
the $2$-nd term of the zero-based lower central series vanishes (`lowerCentralSeries R L L 2 = ⊥`).
-/
theorem lowerCentralSeries_two_eq_bot_of_isBoundedEngel_two (h3 : IsUnit (3 : R)) :
    LieModule.lowerCentralSeries R L L 2 = ⊥ :=
  lowerCentralSeries_succ_eq_bot_of fun x _ hu ↦
    lowerCentralSeries_succ_le_ker (f := ad R L x)
      (fun y z _ ↦ lie_lie_eq_zero_of_isUnit_three h3 x y z) hu

/-- A $2$-Engel Lie algebra over a commutative ring in which `3` is a unit is nilpotent (of class
at most $2$). -/
theorem isNilpotent_of_isBoundedEngel_two_of_isUnit_three (h3 : IsUnit (3 : R)) :
    _root_.LieRing.IsNilpotent L :=
  LieModule.IsNilpotent.mk L (lowerCentralSeries_two_eq_bot_of_isBoundedEngel_two h3)

/-- If `L` is a $2$-Engel Lie algebra over a commutative ring `R` in which `2` is a unit, then
the $3$-rd term of the zero-based lower central series vanishes (`lowerCentralSeries R L L 3 = ⊥`).
-/
theorem lowerCentralSeries_three_eq_bot_of_isBoundedEngel_two (h2 : IsUnit (2 : R)) :
    LieModule.lowerCentralSeries R L L 3 = ⊥ :=
  lowerCentralSeries_succ_eq_bot_of fun x _ hu ↦
    lowerCentralSeries_succ_le_ker (f := ad R L x) (fun y _ hv ↦
      lowerCentralSeries_succ_le_ker (f := (ad R L x).comp (ad R L y))
        (fun z w _ ↦ lie_lie_lie_eq_zero_of_isUnit_two h2 x y z w) hv) hu

/-- A $2$-Engel Lie algebra over a commutative ring in which `2` is a unit is nilpotent (of class
at most $3$). -/
theorem isNilpotent_of_isBoundedEngel_two_of_isUnit_two (h2 : IsUnit (2 : R)) :
    _root_.LieRing.IsNilpotent L :=
  LieModule.IsNilpotent.mk L (lowerCentralSeries_three_eq_bot_of_isBoundedEngel_two h2)

end Nilpotency

end LieAlgebra

end PaperLib
