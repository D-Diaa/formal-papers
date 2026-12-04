/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Polynomial.FoxMilnor
public import PaperLib.KnotTheory.FloerHomology.PretzelLSpace.LSpacePoly
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Surgery Invariants, Handle Decompositions, Gluck-Twist Parity, and Intersection Forms

This module provides reusable four-dimensional surgery infrastructure built directly on Mathlib,
Tau Ceti, and PaperLib carriers:

1. **Knot-surgery Laurent polynomial invariants**: extending `PaperLib.LaurentPolynomial.expSpan`
   (`PaperLib.KnotTheory.FloerHomology.PretzelLSpace.LSpacePoly`) and
   `LaurentPolynomial.LaurentUnitEquiv` (`PaperLib.Algebra.Polynomial.FoxMilnor`), we prove
   negation and scalar-multiple invariance of `expSpan`, unit-equivalence invariance
   (`PaperLib.LaurentPolynomial.expSpan_eq_of_laurentUnitEquiv`), cancellation in
   Fintushel--Stern knot surgery products
   (`PaperLib.LaurentPolynomial.laurentUnitEquiv_knotSurgery_iff`), and the resulting
   non-equivalence criterion
   (`PaperLib.LaurentPolynomial.not_laurentUnitEquiv_knotSurgery_of_expSpan_ne`).
2. **Smooth 4-manifold handle decompositions**:
   `PaperLib.LowDimTopology.Cork.HandleDecomposition` records the nonnegative counts
   `(c0, c1, c2, c3, c4)` of `0`- through `4`-handles together with its Euler characteristic
   `eulerChar`, upside-down dualization `upsideDown`, boundary connected sum `boundarySum`, closed
   connected sum `connectedSum`, and guarded `1`/`2`- and `2`/`3`-handle pair cancellations
   preserving `eulerChar`, accompanied by concrete handlebody witnesses (`D⁴`, `S⁴`, `S² × S²`,
   `ℂℙ²`).
3. **Gluck-twist parity**: for any `ℤ`-indexed family of smooth `4`-manifolds satisfying a
   `2`-periodic diffeomorphism relation `S (m - 2) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ S m`, every even index is
   diffeomorphic to `S 0`, every odd index is diffeomorphic to `S 1`, and in general `S m` is
   diffeomorphic to `S (m % 2)` (`PaperLib.LowDimTopology.Cork.diffeomorph_mod_two`).
4. **Intersection-form self-intersection obstructions**: for a `ℤ`-valued bilinear form
   `B : LinearMap.BilinForm ℤ A`, we prove that a vanishing form admits no class of square `-1`
   (`PaperLib.LinearMap.BilinForm.not_exists_self_eq_neg_one_of_eq_zero`) and that any even form
   (`∀ x : A, Even (B x x)`) admits no class of odd square
   (`PaperLib.LinearMap.BilinForm.not_exists_self_eq_of_forall_even_self`, in particular no
   `(-1)`-class via
   `PaperLib.LinearMap.BilinForm.not_exists_self_eq_neg_one_of_forall_even_self`), together with
   pullback preservation and sharp positive/negative witnesses comparing the zero form,
   `LinearMap.mul ℤ ℤ`, and `-LinearMap.mul ℤ ℤ`.

## Main declarations

* `PaperLib.LaurentPolynomial.expSpan_neg`, `PaperLib.LaurentPolynomial.expSpan_C_mul`,
  `PaperLib.LaurentPolynomial.expSpan_eq_of_laurentUnitEquiv`,
  `PaperLib.LaurentPolynomial.laurentUnitEquiv_knotSurgery_iff`,
  `PaperLib.LaurentPolynomial.not_laurentUnitEquiv_knotSurgery_of_expSpan_ne`.
* `PaperLib.LowDimTopology.Cork.HandleDecomposition`,
  `PaperLib.LowDimTopology.Cork.HandleDecomposition.eulerChar`,
  `PaperLib.LowDimTopology.Cork.HandleDecomposition.upsideDown`,
  `PaperLib.LowDimTopology.Cork.HandleDecomposition.boundarySum`,
  `PaperLib.LowDimTopology.Cork.HandleDecomposition.connectedSum`,
  `PaperLib.LowDimTopology.Cork.HandleDecomposition.cancelOneTwoPairs`,
  `PaperLib.LowDimTopology.Cork.HandleDecomposition.cancelTwoThreePairs`,
  `PaperLib.LowDimTopology.Cork.HandleDecomposition.eulerChar_upsideDown`,
  `PaperLib.LowDimTopology.Cork.HandleDecomposition.eulerChar_boundarySum`,
  `PaperLib.LowDimTopology.Cork.HandleDecomposition.eulerChar_connectedSum`,
  `PaperLib.LowDimTopology.Cork.HandleDecomposition.eulerChar_cancelOneTwoPairs`,
  `PaperLib.LowDimTopology.Cork.HandleDecomposition.eulerChar_cancelTwoThreePairs`.
* `PaperLib.LowDimTopology.Cork.diffeomorph_zero_of_even`,
  `PaperLib.LowDimTopology.Cork.diffeomorph_one_of_odd`,
  `PaperLib.LowDimTopology.Cork.diffeomorph_mod_two`.
* `PaperLib.LinearMap.BilinForm.not_exists_self_eq_neg_one_of_eq_zero`,
  `PaperLib.LinearMap.BilinForm.not_exists_self_eq_of_forall_even_self`,
  `PaperLib.LinearMap.BilinForm.not_exists_self_eq_neg_one_of_forall_even_self`,
  `PaperLib.LinearMap.BilinForm.forall_even_self_zero`,
  `PaperLib.LinearMap.BilinForm.forall_even_self_compl₁₂`,
  `PaperLib.LinearMap.BilinForm.not_forall_even_self_mul_int`,
  `PaperLib.LinearMap.BilinForm.exists_self_eq_neg_one_neg_mul_int`.
-/

public section

open scoped Manifold ContDiff

/-! ### Knot-Surgery Laurent Polynomial Invariants -/

namespace PaperLib.LaurentPolynomial

open _root_.LaurentPolynomial

section ExpSpanRing

variable {R : Type*} [CommRing R]

/-- Negation preserves the maximum exponent of a Laurent polynomial over a commutative ring. -/
@[simp]
theorem maxExp_neg (P : R[T;T⁻¹]) : maxExp (-P) = maxExp P := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · have hneg : -P ≠ 0 := neg_ne_zero.mpr hP
    obtain ⟨hc, hgt⟩ := (maxExp_eq_iff hP (maxExp P)).mp rfl
    exact (maxExp_eq_iff hneg (maxExp P)).mpr
      ⟨by simpa using neg_ne_zero.mpr hc, fun m hm ↦ by simp [hgt m hm]⟩

/-- Negation preserves the minimum exponent of a Laurent polynomial over a commutative ring. -/
@[simp]
theorem minExp_neg (P : R[T;T⁻¹]) : minExp (-P) = minExp P := by
  rw [minExp_def, minExp_def, map_neg, maxExp_neg]

/-- Negation preserves the exponent span of a Laurent polynomial over a commutative ring. -/
@[simp]
theorem expSpan_neg (P : R[T;T⁻¹]) : expSpan (-P) = expSpan P := by
  rw [expSpan_def, expSpan_def, maxExp_neg, minExp_neg]

/-- Left multiplication by a nonzero constant `C r` preserves `maxExp` over a domain without
zero divisors. -/
theorem maxExp_C_mul [NoZeroDivisors R] {r : R} (hr : r ≠ 0) (P : R[T;T⁻¹]) :
    maxExp (C r * P) = maxExp P := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · have hC : C r ≠ 0 := fun h ↦ hr (by simpa using congrArg (fun p : R[T;T⁻¹] ↦ p.coeff 0) h)
    have hCP : C r * P ≠ 0 := mul_ne_zero hC hP
    obtain ⟨hc, hgt⟩ := (maxExp_eq_iff hP (maxExp P)).mp rfl
    refine (maxExp_eq_iff hCP (maxExp P)).mpr ⟨?_, fun m hm ↦ ?_⟩
    · rw [coeff_C_mul]
      exact mul_ne_zero hr hc
    · rw [coeff_C_mul, hgt m hm, mul_zero]

/-- Left multiplication by a nonzero constant `C r` preserves `minExp` over a commutative ring
without zero divisors. -/
theorem minExp_C_mul [NoZeroDivisors R] {r : R} (hr : r ≠ 0) (P : R[T;T⁻¹]) :
    minExp (C r * P) = minExp P := by
  rw [minExp_def, minExp_def, map_mul, invert_C, maxExp_C_mul hr]

/-- Left multiplication by a nonzero constant `C r` preserves `expSpan` over a commutative ring
without zero divisors. -/
theorem expSpan_C_mul [NoZeroDivisors R] {r : R} (hr : r ≠ 0) (P : R[T;T⁻¹]) :
    expSpan (C r * P) = expSpan P := by
  rw [expSpan_def, expSpan_def, maxExp_C_mul hr, minExp_C_mul hr]

end ExpSpanRing

/-- Laurent unit-equivalent integer Laurent polynomials have identical exponent span. -/
theorem expSpan_eq_of_laurentUnitEquiv {p q : ℤ[T;T⁻¹]} (h : LaurentUnitEquiv p q) :
    expSpan p = expSpan q := by
  rcases laurentUnitEquiv_iff.mp h with ⟨ε, k, hε, rfl⟩
  have hε0 : ε ≠ 0 := by
    rcases hε with rfl | rfl <;> decide
  rw [mul_assoc, expSpan_C_mul hε0, expSpan_T_mul]

/-- Cancellation for Fintushel--Stern knot-surgery Laurent products: for any nonzero Seiberg--Witten
series `swX : ℤ[T;T⁻¹]`, the knot-surgery products `swX * Δ₁` and `swX * Δ₂` are Laurent
unit-equivalent if and only if the Alexander polynomials `Δ₁` and `Δ₂` are Laurent
unit-equivalent. -/
theorem laurentUnitEquiv_knotSurgery_iff {swX Δ₁ Δ₂ : ℤ[T;T⁻¹]} (hsw : swX ≠ 0) :
    LaurentUnitEquiv (swX * Δ₁) (swX * Δ₂) ↔ LaurentUnitEquiv Δ₁ Δ₂ := by
  constructor
  · intro h
    rcases laurentUnitEquiv_iff.mp h with ⟨ε, k, hε, heq⟩
    refine laurentUnitEquiv_iff.mpr ⟨ε, k, hε, ?_⟩
    have hmul : swX * Δ₁ = swX * (C ε * T k * Δ₂) := by
      calc
        swX * Δ₁ = C ε * T k * (swX * Δ₂) := heq
        _ = swX * (C ε * T k * Δ₂) := by ring
    exact mul_left_cancel₀ hsw hmul
  · intro h
    exact (LaurentUnitEquiv.refl swX).mul h

/-- Two knots whose Alexander polynomials have distinct exponent spans cannot produce Laurent
unit-equivalent Fintushel--Stern knot-surgery invariants on any `4`-manifold with nonzero
Seiberg--Witten series `swX`. -/
theorem not_laurentUnitEquiv_knotSurgery_of_expSpan_ne {swX Δ₁ Δ₂ : ℤ[T;T⁻¹]}
    (hsw : swX ≠ 0) (hspan : expSpan Δ₁ ≠ expSpan Δ₂) :
    ¬ LaurentUnitEquiv (swX * Δ₁) (swX * Δ₂) := fun h ↦
  hspan (expSpan_eq_of_laurentUnitEquiv ((laurentUnitEquiv_knotSurgery_iff hsw).mp h))

/-- Concrete knot-surgery witness: `Δ_unknot = 1` (span `0`) and `Δ_trefoil = T 1 - 1 + T (-1)`
(span `2`) yield non-equivalent knot-surgery invariants for every nonzero `swX`. -/
theorem not_laurentUnitEquiv_knotSurgery_one_trefoil {swX : ℤ[T;T⁻¹]} (hsw : swX ≠ 0) :
    ¬ LaurentUnitEquiv (swX * 1) (swX * (T 1 - 1 + T (-1))) := by
  apply not_laurentUnitEquiv_knotSurgery_of_expSpan_ne hsw
  have hcoeff : ∀ m : ℤ,
      (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]).coeff m =
        (if 1 = m then (1 : ℤ) else 0) - (if m = 0 then 1 else 0) +
          (if -1 = m then 1 else 0) := fun m ↦ by
    simp [coeff_one]
  have htref_ne : (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 1) h0
    simp [coeff_one] at h1
  have hmax : maxExp (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) = 1 := by
    refine (maxExp_eq_iff htref_ne 1).mpr ⟨by simp [coeff_one], fun m hm ↦ ?_⟩
    rw [hcoeff]
    have h1 : (1 : ℤ) ≠ m := by omega
    have h0 : m ≠ 0 := by omega
    have hn1 : (-1 : ℤ) ≠ m := by omega
    simp [h1, h0, hn1]
  have hmin : minExp (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) = -1 := by
    refine (minExp_eq_iff htref_ne (-1)).mpr ⟨by simp [coeff_one], fun m hm ↦ ?_⟩
    rw [hcoeff]
    have h1 : (1 : ℤ) ≠ m := by omega
    have h0 : m ≠ 0 := by omega
    have hn1 : (-1 : ℤ) ≠ m := by omega
    simp [h1, h0, hn1]
  have hspan : expSpan (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) = 2 := by
    rw [expSpan_def, hmax, hmin]
    rfl
  rw [expSpan_one, hspan]
  decide

end PaperLib.LaurentPolynomial

/-! ### Four-Dimensional Handle Decompositions -/

namespace PaperLib.LowDimTopology.Cork

/-- Handle counts `(c0, c1, c2, c3, c4)` of a finite smooth `4`-dimensional handle decomposition. -/
@[ext]
structure HandleDecomposition where
  /-- Number of `0`-handles. -/
  c0 : ℕ
  /-- Number of `1`-handles. -/
  c1 : ℕ
  /-- Number of `2`-handles. -/
  c2 : ℕ
  /-- Number of `3`-handles. -/
  c3 : ℕ
  /-- Number of `4`-handles. -/
  c4 : ℕ
  deriving DecidableEq, Repr

namespace HandleDecomposition

/-- The Euler characteristic `χ = c0 - c1 + c2 - c3 + c4` of a `4`-dimensional handle
decomposition. -/
@[expose] def eulerChar (h : HandleDecomposition) : ℤ :=
  (h.c0 : ℤ) - h.c1 + h.c2 - h.c3 + h.c4

/-- Definitional formula for `PaperLib.LowDimTopology.Cork.HandleDecomposition.eulerChar`. -/
theorem eulerChar_def (h : HandleDecomposition) :
    h.eulerChar = (h.c0 : ℤ) - h.c1 + h.c2 - h.c3 + h.c4 :=
  rfl

/-- Total number of handles in a `4`-dimensional handle decomposition. -/
@[expose] def totalHandles (h : HandleDecomposition) : ℕ :=
  h.c0 + h.c1 + h.c2 + h.c3 + h.c4

/-- Upside-down (dual) handle decomposition reversing handle indices `k ↦ 4 - k`. -/
@[expose] def upsideDown (h : HandleDecomposition) : HandleDecomposition where
  c0 := h.c4
  c1 := h.c3
  c2 := h.c2
  c3 := h.c1
  c4 := h.c0

@[simp] theorem upsideDown_c0 (h : HandleDecomposition) : h.upsideDown.c0 = h.c4 := rfl
@[simp] theorem upsideDown_c1 (h : HandleDecomposition) : h.upsideDown.c1 = h.c3 := rfl
@[simp] theorem upsideDown_c2 (h : HandleDecomposition) : h.upsideDown.c2 = h.c2 := rfl
@[simp] theorem upsideDown_c3 (h : HandleDecomposition) : h.upsideDown.c3 = h.c1 := rfl
@[simp] theorem upsideDown_c4 (h : HandleDecomposition) : h.upsideDown.c4 = h.c0 := rfl

/-- Turning a handle decomposition upside down twice restores the original handle counts. -/
@[simp]
theorem upsideDown_upsideDown (h : HandleDecomposition) : h.upsideDown.upsideDown = h :=
  rfl

/-- Dualizing a `4`-dimensional handle decomposition preserves its Euler characteristic. -/
@[simp]
theorem eulerChar_upsideDown (h : HandleDecomposition) :
    h.upsideDown.eulerChar = h.eulerChar := by
  simp only [eulerChar_def, upsideDown_c0, upsideDown_c1, upsideDown_c2, upsideDown_c3,
    upsideDown_c4]
  ring

/-- Boundary connected sum `h₁ ♮ h₂` of two `4`-dimensional handlebodies, merging their `0`-handles
(attaching a single `1`-handle between the two `0`-handles and cancelling a `0`/`1`-pair). -/
@[expose] def boundarySum (h₁ h₂ : HandleDecomposition) : HandleDecomposition where
  c0 := h₁.c0 + h₂.c0 - 1
  c1 := h₁.c1 + h₂.c1
  c2 := h₁.c2 + h₂.c2
  c3 := h₁.c3 + h₂.c3
  c4 := h₁.c4 + h₂.c4

@[simp]
theorem boundarySum_c0 (h₁ h₂ : HandleDecomposition) :
    (h₁.boundarySum h₂).c0 = h₁.c0 + h₂.c0 - 1 := rfl
@[simp]
theorem boundarySum_c1 (h₁ h₂ : HandleDecomposition) :
    (h₁.boundarySum h₂).c1 = h₁.c1 + h₂.c1 := rfl
@[simp]
theorem boundarySum_c2 (h₁ h₂ : HandleDecomposition) :
    (h₁.boundarySum h₂).c2 = h₁.c2 + h₂.c2 := rfl
@[simp]
theorem boundarySum_c3 (h₁ h₂ : HandleDecomposition) :
    (h₁.boundarySum h₂).c3 = h₁.c3 + h₂.c3 := rfl
@[simp]
theorem boundarySum_c4 (h₁ h₂ : HandleDecomposition) :
    (h₁.boundarySum h₂).c4 = h₁.c4 + h₂.c4 := rfl

/-- When at least one summand has a `0`-handle, boundary connected sum satisfies
`χ(h₁ ♮ h₂) = χ(h₁) + χ(h₂) - 1`. -/
theorem eulerChar_boundarySum (h₁ h₂ : HandleDecomposition) (hc0 : 1 ≤ h₁.c0 + h₂.c0) :
    (h₁.boundarySum h₂).eulerChar = h₁.eulerChar + h₂.eulerChar - 1 := by
  simp only [eulerChar_def, boundarySum_c0, boundarySum_c1, boundarySum_c2, boundarySum_c3,
    boundarySum_c4]
  omega

/-- Closed connected sum `h₁ # h₂` of two closed `4`-manifold handle decompositions, removing one
`4`-handle from the first and one `0`-handle from the second. -/
@[expose] def connectedSum (h₁ h₂ : HandleDecomposition) : HandleDecomposition where
  c0 := h₁.c0 + h₂.c0 - 1
  c1 := h₁.c1 + h₂.c1
  c2 := h₁.c2 + h₂.c2
  c3 := h₁.c3 + h₂.c3
  c4 := h₁.c4 + h₂.c4 - 1

@[simp]
theorem connectedSum_c0 (h₁ h₂ : HandleDecomposition) :
    (h₁.connectedSum h₂).c0 = h₁.c0 + h₂.c0 - 1 := rfl
@[simp]
theorem connectedSum_c1 (h₁ h₂ : HandleDecomposition) :
    (h₁.connectedSum h₂).c1 = h₁.c1 + h₂.c1 := rfl
@[simp]
theorem connectedSum_c2 (h₁ h₂ : HandleDecomposition) :
    (h₁.connectedSum h₂).c2 = h₁.c2 + h₂.c2 := rfl
@[simp]
theorem connectedSum_c3 (h₁ h₂ : HandleDecomposition) :
    (h₁.connectedSum h₂).c3 = h₁.c3 + h₂.c3 := rfl
@[simp]
theorem connectedSum_c4 (h₁ h₂ : HandleDecomposition) :
    (h₁.connectedSum h₂).c4 = h₁.c4 + h₂.c4 - 1 := rfl

/-- When both `c0` and `c4` have at least one handle across the summands, closed connected sum
satisfies `χ(h₁ # h₂) = χ(h₁) + χ(h₂) - 2`. -/
theorem eulerChar_connectedSum (h₁ h₂ : HandleDecomposition)
    (hc0 : 1 ≤ h₁.c0 + h₂.c0) (hc4 : 1 ≤ h₁.c4 + h₂.c4) :
    (h₁.connectedSum h₂).eulerChar = h₁.eulerChar + h₂.eulerChar - 2 := by
  simp only [eulerChar_def, connectedSum_c0, connectedSum_c1, connectedSum_c2, connectedSum_c3,
    connectedSum_c4]
  omega

/-- Cancel `k` cancelling `1`/`2`-handle pairs (guarded by `k ≤ h.c1` and `k ≤ h.c2` in
`eulerChar_cancelOneTwoPairs`). -/
@[expose] def cancelOneTwoPairs (h : HandleDecomposition) (k : ℕ) : HandleDecomposition where
  c0 := h.c0
  c1 := h.c1 - k
  c2 := h.c2 - k
  c3 := h.c3
  c4 := h.c4

@[simp]
theorem cancelOneTwoPairs_c0 (h : HandleDecomposition) (k : ℕ) :
    (h.cancelOneTwoPairs k).c0 = h.c0 := rfl
@[simp]
theorem cancelOneTwoPairs_c1 (h : HandleDecomposition) (k : ℕ) :
    (h.cancelOneTwoPairs k).c1 = h.c1 - k := rfl
@[simp]
theorem cancelOneTwoPairs_c2 (h : HandleDecomposition) (k : ℕ) :
    (h.cancelOneTwoPairs k).c2 = h.c2 - k := rfl
@[simp]
theorem cancelOneTwoPairs_c3 (h : HandleDecomposition) (k : ℕ) :
    (h.cancelOneTwoPairs k).c3 = h.c3 := rfl
@[simp]
theorem cancelOneTwoPairs_c4 (h : HandleDecomposition) (k : ℕ) :
    (h.cancelOneTwoPairs k).c4 = h.c4 := rfl

/-- Cancelling `k` valid `1`/`2`-handle pairs preserves the Euler characteristic. -/
theorem eulerChar_cancelOneTwoPairs (h : HandleDecomposition) (k : ℕ)
    (hk1 : k ≤ h.c1) (hk2 : k ≤ h.c2) :
    (h.cancelOneTwoPairs k).eulerChar = h.eulerChar := by
  simp only [eulerChar_def, cancelOneTwoPairs_c0, cancelOneTwoPairs_c1, cancelOneTwoPairs_c2,
    cancelOneTwoPairs_c3, cancelOneTwoPairs_c4]
  omega

/-- Cancel `k` cancelling `2`/`3`-handle pairs (guarded by `k ≤ h.c2` and `k ≤ h.c3` in
`eulerChar_cancelTwoThreePairs`). -/
@[expose] def cancelTwoThreePairs (h : HandleDecomposition) (k : ℕ) : HandleDecomposition where
  c0 := h.c0
  c1 := h.c1
  c2 := h.c2 - k
  c3 := h.c3 - k
  c4 := h.c4

@[simp]
theorem cancelTwoThreePairs_c0 (h : HandleDecomposition) (k : ℕ) :
    (h.cancelTwoThreePairs k).c0 = h.c0 := rfl
@[simp]
theorem cancelTwoThreePairs_c1 (h : HandleDecomposition) (k : ℕ) :
    (h.cancelTwoThreePairs k).c1 = h.c1 := rfl
@[simp]
theorem cancelTwoThreePairs_c2 (h : HandleDecomposition) (k : ℕ) :
    (h.cancelTwoThreePairs k).c2 = h.c2 - k := rfl
@[simp]
theorem cancelTwoThreePairs_c3 (h : HandleDecomposition) (k : ℕ) :
    (h.cancelTwoThreePairs k).c3 = h.c3 - k := rfl
@[simp]
theorem cancelTwoThreePairs_c4 (h : HandleDecomposition) (k : ℕ) :
    (h.cancelTwoThreePairs k).c4 = h.c4 := rfl

/-- Cancelling `k` valid `2`/`3`-handle pairs preserves the Euler characteristic. -/
theorem eulerChar_cancelTwoThreePairs (h : HandleDecomposition) (k : ℕ)
    (hk2 : k ≤ h.c2) (hk3 : k ≤ h.c3) :
    (h.cancelTwoThreePairs k).eulerChar = h.eulerChar := by
  simp only [eulerChar_def, cancelTwoThreePairs_c0, cancelTwoThreePairs_c1,
    cancelTwoThreePairs_c2, cancelTwoThreePairs_c3, cancelTwoThreePairs_c4]
  omega

/-- Standard handle decomposition of the closed `4`-ball `D⁴` (one `0`-handle). -/
@[expose] def closedBallFour : HandleDecomposition := ⟨1, 0, 0, 0, 0⟩

/-- Standard handle decomposition of the `4`-sphere `S⁴` (one `0`-handle and one `4`-handle). -/
@[expose] def sphereFour : HandleDecomposition := ⟨1, 0, 0, 0, 1⟩

/-- Standard handle decomposition of `S² × S²` (one `0`-handle, two `2`-handles, one `4`-handle). -/
@[expose] def sphereTwoProd : HandleDecomposition := ⟨1, 0, 2, 0, 1⟩

/-- Standard handle decomposition of `ℂℙ²` (one `0`-handle, one `2`-handle, one `4`-handle). -/
@[expose] def complexProjectivePlane : HandleDecomposition := ⟨1, 0, 1, 0, 1⟩

/-- Witness calculation: `χ(D⁴) = 1`. -/
@[simp]
theorem eulerChar_closedBallFour : closedBallFour.eulerChar = 1 := rfl

/-- Witness calculation: `χ(S⁴) = 2`. -/
@[simp]
theorem eulerChar_sphereFour : sphereFour.eulerChar = 2 := rfl

/-- Witness calculation: `χ(S² × S²) = 4`. -/
@[simp]
theorem eulerChar_sphereTwoProd : sphereTwoProd.eulerChar = 4 := rfl

/-- Witness calculation: `χ(ℂℙ²) = 3`. -/
@[simp]
theorem eulerChar_complexProjectivePlane : complexProjectivePlane.eulerChar = 3 := rfl

/-- Witness calculation: the Akbulut--Mazur cork handlebody `(1, 1, 1, 0, 0)` has Euler
characteristic `1`, agreeing with `D⁴` after cancelling its `1`/`2`-handle pair. -/
theorem eulerChar_mazur_cork_handlebody :
    (HandleDecomposition.mk 1 1 1 0 0).eulerChar = 1 := rfl

/-- Witness calculation: `χ(ℂℙ² # (S² × S²)) = 5`. -/
theorem eulerChar_cp2_connectedSum_s2xs2 :
    (complexProjectivePlane.connectedSum sphereTwoProd).eulerChar = 5 := by
  rw [eulerChar_connectedSum complexProjectivePlane sphereTwoProd (by decide) (by decide),
    eulerChar_complexProjectivePlane, eulerChar_sphereTwoProd]
  decide

end HandleDecomposition

/-! ### Gluck-Twist Parity -/

section GluckTwistParity

universe u

variable (S : ℤ → Type u)
  [∀ m : ℤ, TopologicalSpace (S m)]
  [∀ m : ℤ, ChartedSpace (EuclideanSpace ℝ (Fin 4)) (S m)]

/-- Stepping forward by `2` in a `2`-periodic diffeomorphic family preserves diffeomorphism type. -/
private theorem diffeomorph_add_two_mul_nat
    (hstep : ∀ m : ℤ, Nonempty (S (m - 2) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ S m)) (b : ℤ) (k : ℕ) :
    Nonempty (S b ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ S (b + 2 * (k : ℤ))) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, mul_zero, add_zero]
    exact ⟨Diffeomorph.refl (𝓡 4) (S b) ∞⟩
  | succ k ih =>
    obtain ⟨e₁⟩ := ih
    obtain ⟨e₂⟩ := hstep (b + 2 * ((k + 1 : ℕ) : ℤ))
    have hidx : b + 2 * ((k + 1 : ℕ) : ℤ) - 2 = b + 2 * (k : ℤ) := by push_cast; ring
    rw [hidx] at e₂
    exact ⟨e₁.trans e₂⟩

/-- Stepping backward by `2` in a `2`-periodic diffeomorphic family preserves diffeomorphism
type. -/
private theorem diffeomorph_sub_two_mul_nat
    (hstep : ∀ m : ℤ, Nonempty (S (m - 2) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ S m)) (b : ℤ) (k : ℕ) :
    Nonempty (S b ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ S (b - 2 * (k : ℤ))) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨Diffeomorph.refl (𝓡 4) (S b) ∞⟩
  | succ k ih =>
    obtain ⟨e₁⟩ := ih
    obtain ⟨e₂⟩ := hstep (b - 2 * (k : ℤ))
    have hidx : b - 2 * (k : ℤ) - 2 = b - 2 * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx] at e₂
    exact ⟨e₁.trans e₂.symm⟩

/-- Stepping by any even integer `2 * q` preserves diffeomorphism type. -/
private theorem diffeomorph_add_two_mul
    (hstep : ∀ m : ℤ, Nonempty (S (m - 2) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ S m)) (b q : ℤ) :
    Nonempty (S (b + 2 * q) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ S b) := by
  cases q with
  | ofNat k =>
    obtain ⟨e⟩ := diffeomorph_add_two_mul_nat S hstep b k
    exact ⟨e.symm⟩
  | negSucc k =>
    have hidx : b + 2 * Int.negSucc k = b - 2 * ((k + 1 : ℕ) : ℤ) := by
      rw [Int.negSucc_eq]
      push_cast
      ring
    rw [hidx]
    obtain ⟨e⟩ := diffeomorph_sub_two_mul_nat S hstep b (k + 1)
    exact ⟨e.symm⟩

/-- **Gluck-twist parity (even case)**: in a `2`-periodic smooth `4`-manifold family
`S (m - 2) ≃ₘ^∞ S m`, every even index `m` yields a manifold diffeomorphic to `S 0`. -/
theorem diffeomorph_zero_of_even
    (hstep : ∀ m : ℤ, Nonempty (S (m - 2) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ S m)) {m : ℤ} (hm : Even m) :
    Nonempty (S m ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ S 0) := by
  obtain ⟨q, rfl⟩ := hm
  have hq : q + q = 0 + 2 * q := by ring
  rw [hq]
  exact diffeomorph_add_two_mul S hstep 0 q

/-- **Gluck-twist parity (odd case)**: in a `2`-periodic smooth `4`-manifold family
`S (m - 2) ≃ₘ^∞ S m`, every odd index `m` yields a manifold diffeomorphic to `S 1`. -/
theorem diffeomorph_one_of_odd
    (hstep : ∀ m : ℤ, Nonempty (S (m - 2) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ S m)) {m : ℤ} (hm : Odd m) :
    Nonempty (S m ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ S 1) := by
  obtain ⟨q, rfl⟩ := hm
  have hq : 2 * q + 1 = 1 + 2 * q := by ring
  rw [hq]
  exact diffeomorph_add_two_mul S hstep 1 q

/-- **Gluck-twist parity**: in any `2`-periodic smooth `4`-manifold family `S (m - 2) ≃ₘ^∞ S m`,
every member `S m` is diffeomorphic to `S (m % 2)`. -/
theorem diffeomorph_mod_two
    (hstep : ∀ m : ℤ, Nonempty (S (m - 2) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ S m)) (m : ℤ) :
    Nonempty (S m ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ S (m % 2)) := by
  have hmod : m % 2 = 0 ∨ m % 2 = 1 := Int.emod_two_eq_zero_or_one m
  rcases hmod with h0 | h1
  · rw [h0]
    exact diffeomorph_zero_of_even S hstep (Int.even_iff.mpr h0)
  · rw [h1]
    exact diffeomorph_one_of_odd S hstep (Int.odd_iff.mpr h1)

/-- Witness for `diffeomorph_mod_two` on the constant family `m ↦ EuclideanSpace ℝ (Fin 4)`. -/
theorem diffeomorph_mod_two_euclidean_four (m : ℤ) :
    Nonempty ((fun _ : ℤ ↦ EuclideanSpace ℝ (Fin 4)) m ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯
      (fun _ : ℤ ↦ EuclideanSpace ℝ (Fin 4)) (m % 2)) :=
  diffeomorph_mod_two (fun _ : ℤ ↦ EuclideanSpace ℝ (Fin 4))
    (fun _ ↦ ⟨Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞⟩) m

end GluckTwistParity

end PaperLib.LowDimTopology.Cork

/-! ### Intersection-Form Self-Intersection Obstructions -/

namespace PaperLib.LinearMap.BilinForm

section IntegralIntersectionForm

variable {A : Type*} [AddCommGroup A]

/-- A vanishing integral bilinear form admits no class of self-intersection `-1` (obstructing
smoothly embedded `(-1)`-spheres / blow-ups in a `4`-manifold with zero intersection form). -/
theorem not_exists_self_eq_neg_one_of_eq_zero
    {B : _root_.LinearMap.BilinForm ℤ A} (hB : B = 0) :
    ¬ ∃ x : A, B x x = -1 := by
  rintro ⟨x, hx⟩
  rw [hB] at hx
  simp at hx

/-- An integral bilinear form whose self-intersections are all even admits no class whose
self-intersection equals an odd integer `k` (in particular, no `(± 1)`-spheres). -/
theorem not_exists_self_eq_of_forall_even_self
    {B : _root_.LinearMap.BilinForm ℤ A}
    (hB : ∀ x : A, Even (B x x)) {k : ℤ} (hk : Odd k) : ¬ ∃ x : A, B x x = k := by
  rintro ⟨x, hx⟩
  have hev : Even k := hx ▸ hB x
  exact (Int.not_even_iff_odd.mpr hk) hev

/-- Corollary: an integral bilinear form whose self-intersections are all even admits no class of
self-intersection `-1`. -/
theorem not_exists_self_eq_neg_one_of_forall_even_self
    {B : _root_.LinearMap.BilinForm ℤ A}
    (hB : ∀ x : A, Even (B x x)) : ¬ ∃ x : A, B x x = -1 :=
  not_exists_self_eq_of_forall_even_self hB ⟨-1, by omega⟩

/-- Positive witness: the zero bilinear form on any abelian group has all self-intersections
even. -/
theorem forall_even_self_zero (x : A) : Even ((0 : _root_.LinearMap.BilinForm ℤ A) x x) := by
  simp

/-- Pullback of an even integral bilinear form along a linear map preserves evenness of
self-intersections. -/
theorem forall_even_self_compl₁₂ {A' : Type*} [AddCommGroup A']
    {B : _root_.LinearMap.BilinForm ℤ A}
    (hB : ∀ x : A, Even (B x x)) (f : A' →ₗ[ℤ] A) (x : A') :
    Even ((B.compl₁₂ f f) x x) := by
  simpa using hB (f x)

/-- Sharpness witness: the standard rank-one unimodular form `LinearMap.mul ℤ ℤ` (modeling
`Q_{ℂℙ²}`) fails to have all self-intersections even, since `(1 : ℤ) * 1 = 1` is odd. -/
theorem not_forall_even_self_mul_int :
    ¬ ∀ x : ℤ, Even ((_root_.LinearMap.mul ℤ ℤ) x x) := fun h ↦
  (Int.not_even_iff_odd.mpr odd_one) (by simpa using h (1 : ℤ))

/-- Sharpness witness: the negative rank-one unimodular form `-LinearMap.mul ℤ ℤ` (modeling
`Q_{\overline{ℂℙ²}}`) realizes self-intersection `-1` on `1 : ℤ`. -/
theorem exists_self_eq_neg_one_neg_mul_int :
    ∃ x : ℤ, (-_root_.LinearMap.mul ℤ ℤ) x x = -1 :=
  ⟨1, by simp⟩

end IntegralIntersectionForm

end PaperLib.LinearMap.BilinForm
