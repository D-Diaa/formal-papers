/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Module.FittingDecomposition
public import PaperLib.Algebra.Superalgebra.SemiAlternative.Basic
public import TauCeti.LinearAlgebra.Graded.LinearMap
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.TrivSqZeroExt.Basic

import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Parity-Zero Endomorphisms and Left Multiplication on Superalgebras

This module studies parity-zero (even) endomorphisms `IsEvenEnd` on `ZMod 2`-graded modules,
their grade restrictions `evenGradeRestrict` and `oddGradeRestrict`, graded Fitting cores,
ascent/descent decomposition via `superProdEquiv`, left/right multiplication operators on
associative, supercommutative, and semi-alternative superalgebras, and concrete dual-number and
idempotent-split superalgebra models.

## Main definitions

- `PaperLib.Algebra.Superalgebra.IsEvenEnd`: parity-zero endomorphism predicate preserving each
  homogeneous component `ℳ i` (with `isEvenEnd_def`, `isEvenEnd_iff`,
  `isEvenEnd_iff_isHomogeneous_zero`, `IsEvenEnd.mapsTo`, `IsEvenEnd.pow`).
- `PaperLib.Algebra.Superalgebra.evenGradeRestrict`,
  `PaperLib.Algebra.Superalgebra.oddGradeRestrict`: restrictions of an even endomorphism to `ℳ 0`
  and `ℳ 1` (with `evenGradeRestrict_def`, `evenGradeRestrict_apply`, `oddGradeRestrict_def`,
  `oddGradeRestrict_apply`).
- `PaperLib.Algebra.Superalgebra.superProdEquiv`: canonical direct-sum equivalence
  `M ≃ₗ[R] ℳ 0 × ℳ 1` (with `superProdEquiv_def`, `superProdEquiv_symm_apply`).
- `PaperLib.Algebra.Superalgebra.dualSuperMul`,
  `PaperLib.Algebra.Superalgebra.idemSplitSuperMul`: dual-number and idempotent-projection
  superalgebra multiplications on `R × R` (with `_def` and `_apply` lemmas).

## Main results

- **Graded ascent, descent, and Fitting cores**: `isEvenEnd_leftMul_of_mem_zero`,
  `isEvenEnd_rightMul_of_mem_zero`, `superProdEquiv_conjRingEquiv_isEvenEnd`, `ascent_isEvenEnd`,
  `descent_isEvenEnd`, `hasAscentAt_isEvenEnd_iff`, `hasDescentAt_isEvenEnd_iff`,
  `hasFiniteAscent_isEvenEnd_iff`, `hasFiniteDescent_isEvenEnd_iff`,
  `isGradedSubmodule_ker_pow_of_isEvenEnd`, `isGradedSubmodule_range_pow_of_isEvenEnd`,
  `isGradedSubmodule_fittingKernelCore`, `isGradedSubmodule_fittingRangeCore`,
  `evenSuperMul_leftEnd_finiteAscent_iff`, and `evenSuperMul_leftEnd_finiteDescent_iff`.
- **Associative, supercommutative, and semi-alternative multiplication laws**:
  `isAssociativeSuper_purelyEven_end_simp`, `isAssociativeSuper_purelyEven_leftMul_mul`,
  `isAssociativeSuper_purelyEven_end_iff`, `isAssociativeSuper_purelyEven_algMul`,
  `isAssociativeSuper_leftMul_mul`, `isAssociativeSuper_rightMul_mul`,
  `isAssociativeSuper_commute_leftMul_rightMul`,
  `isSuperCommutativeMul_leftMul_eq_rightMul_of_mem_zero`,
  `isAssociativeSuper_isSuperCommutativeMul_commute_leftMul_of_mem_zero`,
  `isAssociativeSuper_isSuperCommutativeMul_hasAscentAt_mul_of_mem_zero`,
  `isAssociativeSuper_isSuperCommutativeMul_hasDescentAt_mul_of_mem_zero`,
  `isSemiAlternativeSuper_isSuperCommutativeMul_hasAscentAt_mul_of_mem_zero`,
  `isAssociativeSuper_isSuperCommutativeMul_odd_leftMul_sq_eq_zero`,
  `isSemiAlternativeSuper_isSuperCommutativeMul_odd_leftMul_sq_eq_zero`, and
  `isNilpotent_leftMul_alg_iff`.
- **Concrete superalgebra models**: `isAssociativeSuper_dualSuperMul`,
  `isSuperCommutativeMul_dualSuperMul`, `isAssociativeSuper_idemSplitSuperMul`,
  `isSuperCommutativeMul_idemSplitSuperMul`, `dualNumber_leftMul_eps_sq_eq_zero`, and
  `dualNumber_leftMul_eps_ascent_descent`.

## References

- V. S. Varadarajan, *Supersymmetry for Mathematicians: An Introduction*, Courant Lecture Notes
  in Mathematics 11, American Mathematical Society, Providence, RI, 2004, Chapter 3.
- S. Lang, *Algebra*, revised 3rd ed., Graduate Texts in Mathematics 211, Springer, New York,
  2002, Chapter X.

## Tags

superalgebra, graded endomorphism, Fitting decomposition, ascent, descent, supercommutative
-/

public section

namespace PaperLib.Algebra.Superalgebra

open PaperLib.Algebra.Module

private lemma nat_units_smul_cancel {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} [Invertible (n : R)] {x : M} (h : (n : R) • x = 0) : x = 0 := by
  calc
    x = (1 : R) • x := (one_smul R x).symm
    _ = (⅟(n : R) * (n : R)) • x := by rw [invOf_mul_self]
    _ = ⅟(n : R) • ((n : R) • x) := mul_smul _ _ _
    _ = 0 := by rw [h, smul_zero]

section ParityZeroEndomorphisms

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An endomorphism `T : Module.End R M` is *even* (parity zero) on `(M, ℳ)` if it preserves
each homogeneous component `ℳ i` (`i : ZMod 2`). -/
@[expose] def IsEvenEnd (ℳ : ZMod 2 → Submodule R M) (T : Module.End R M) : Prop :=
  ∀ (i : ZMod 2) (x : M), x ∈ ℳ i → T x ∈ ℳ i

/-- Definitional expansion of `IsEvenEnd`. -/
theorem isEvenEnd_def (ℳ : ZMod 2 → Submodule R M) (T : Module.End R M) :
    IsEvenEnd ℳ T = ∀ (i : ZMod 2) (x : M), x ∈ ℳ i → T x ∈ ℳ i :=
  rfl

/-- Logical equivalence for `IsEvenEnd`. -/
@[grind =]
theorem isEvenEnd_iff {ℳ : ZMod 2 → Submodule R M} {T : Module.End R M} :
    IsEvenEnd ℳ T ↔ ∀ (i : ZMod 2) (x : M), x ∈ ℳ i → T x ∈ ℳ i :=
  Iff.rfl

/-- Equivalence between `IsEvenEnd ℳ T` and `TauCeti.LinearMap.IsHomogeneous T ℳ ℳ 0`. -/
theorem isEvenEnd_iff_isHomogeneous_zero {ℳ : ZMod 2 → Submodule R M} {T : Module.End R M} :
    IsEvenEnd ℳ T ↔ TauCeti.LinearMap.IsHomogeneous T ℳ ℳ 0 := by
  rw [isEvenEnd_iff, TauCeti.LinearMap.isHomogeneous_def]
  simp only [add_zero]

/-- `Set.MapsTo` extraction for a parity-zero endomorphism on grade `i`. -/
theorem IsEvenEnd.mapsTo {ℳ : ZMod 2 → Submodule R M} {T : Module.End R M}
    (hT : IsEvenEnd ℳ T) (i : ZMod 2) : Set.MapsTo T (ℳ i) (ℳ i) :=
  fun x hx ↦ hT i x hx

/-- Every power `T ^ n` of a parity-zero endomorphism is parity zero. -/
theorem IsEvenEnd.pow {ℳ : ZMod 2 → Submodule R M} {T : Module.End R M}
    (hT : IsEvenEnd ℳ T) (n : ℕ) : IsEvenEnd ℳ (T ^ n) := by
  intro i x hx
  induction n with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp]
    exact hT i ((T ^ k) x) ih

/-- Left multiplication by an even element `x ∈ ℳ 0` under an even bilinear multiplication is a
parity-zero endomorphism. -/
theorem isEvenEnd_leftMul_of_mem_zero {ℳ : ZMod 2 → Submodule R M} {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : Superalgebra.IsHomogeneousBilinearMap ℳ 0 mul) {x : M} (hx : x ∈ ℳ 0) :
    IsEvenEnd ℳ (LinearMap.leftMul mul x) := by
  intro i y hy
  rw [LinearMap.leftMul_apply]
  simpa only [zero_add, add_zero] using hmul hx hy

/-- Right multiplication by an even element `x ∈ ℳ 0` under an even bilinear multiplication is a
parity-zero endomorphism. -/
theorem isEvenEnd_rightMul_of_mem_zero {ℳ : ZMod 2 → Submodule R M} {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : Superalgebra.IsHomogeneousBilinearMap ℳ 0 mul) {x : M} (hx : x ∈ ℳ 0) :
    IsEvenEnd ℳ (LinearMap.rightMul mul x) := by
  intro i y hy
  rw [LinearMap.rightMul_apply]
  simpa only [add_zero] using hmul hy hx

/-- Restriction of a parity-zero endomorphism to the even submodule `ℳ 0`. -/
@[expose] def evenGradeRestrict {ℳ : ZMod 2 → Submodule R M} {T : Module.End R M}
    (hT : IsEvenEnd ℳ T) : Module.End R (ℳ 0) :=
  T.restrict (hT.mapsTo 0)

/-- Definitional expansion of `evenGradeRestrict`. -/
theorem evenGradeRestrict_def {ℳ : ZMod 2 → Submodule R M} {T : Module.End R M}
    (hT : IsEvenEnd ℳ T) :
    evenGradeRestrict hT = T.restrict (hT.mapsTo 0) :=
  rfl

/-- Evaluation formula for `evenGradeRestrict`. -/
@[simp, grind =]
theorem evenGradeRestrict_apply {ℳ : ZMod 2 → Submodule R M} {T : Module.End R M}
    (hT : IsEvenEnd ℳ T) (x : ℳ 0) :
    (evenGradeRestrict hT x : M) = T (x : M) :=
  rfl

/-- Restriction of a parity-zero endomorphism to the odd submodule `ℳ 1`. -/
@[expose] def oddGradeRestrict {ℳ : ZMod 2 → Submodule R M} {T : Module.End R M}
    (hT : IsEvenEnd ℳ T) : Module.End R (ℳ 1) :=
  T.restrict (hT.mapsTo 1)

/-- Definitional expansion of `oddGradeRestrict`. -/
theorem oddGradeRestrict_def {ℳ : ZMod 2 → Submodule R M} {T : Module.End R M}
    (hT : IsEvenEnd ℳ T) :
    oddGradeRestrict hT = T.restrict (hT.mapsTo 1) :=
  rfl

/-- Evaluation formula for `oddGradeRestrict`. -/
@[simp, grind =]
theorem oddGradeRestrict_apply {ℳ : ZMod 2 → Submodule R M} {T : Module.End R M}
    (hT : IsEvenEnd ℳ T) (x : ℳ 1) :
    (oddGradeRestrict hT x : M) = T (x : M) :=
  rfl

section SuperDecomposition

variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- Canonical linear equivalence $M \simeq_R \mathcal{M}_0 \times \mathcal{M}_1$ induced by
`Superalgebra.isCompl ℳ`. -/
@[expose] noncomputable def superProdEquiv : M ≃ₗ[R] ℳ 0 × ℳ 1 :=
  ((ℳ 0).prodEquivOfIsCompl (ℳ 1) (Superalgebra.isCompl ℳ)).symm

/-- Definitional expansion of `superProdEquiv`. -/
theorem superProdEquiv_def :
    superProdEquiv ℳ = ((ℳ 0).prodEquivOfIsCompl (ℳ 1) (Superalgebra.isCompl ℳ)).symm :=
  rfl

/-- Inverse evaluation of `superProdEquiv`. -/
@[simp, grind =]
theorem superProdEquiv_symm_apply (xy : ℳ 0 × ℳ 1) :
    (superProdEquiv ℳ).symm xy = (xy.1 : M) + (xy.2 : M) :=
  rfl

variable {ℳ}

/-- Conjugating a parity-zero endomorphism `T` by `superProdEquiv ℳ` yields the direct product of
its even and odd restrictions. -/
theorem superProdEquiv_conjRingEquiv_isEvenEnd {T : Module.End R M} (hT : IsEvenEnd ℳ T) :
    (superProdEquiv ℳ).conjRingEquiv T =
      (evenGradeRestrict hT).prodMap (oddGradeRestrict hT) := by
  apply LinearMap.ext
  rintro ⟨x₀, x₁⟩
  change (superProdEquiv ℳ) (T ((superProdEquiv ℳ).symm (x₀, x₁))) =
    (evenGradeRestrict hT x₀, oddGradeRestrict hT x₁)
  have hmem : T ((superProdEquiv ℳ).symm (x₀, x₁)) =
      ((evenGradeRestrict hT x₀ : ℳ 0) : M) + ((oddGradeRestrict hT x₁ : ℳ 1) : M) := by
    simp [superProdEquiv_symm_apply, map_add]
  rw [hmem]
  exact (superProdEquiv ℳ).toEquiv.eq_symm_apply.mp rfl

/-- Exact ascent decomposition for parity-zero endomorphisms:
`T.ascent = max (evenGradeRestrict hT).ascent (oddGradeRestrict hT).ascent`. -/
theorem ascent_isEvenEnd {T : Module.End R M} (hT : IsEvenEnd ℳ T) :
    T.ascent = max (evenGradeRestrict hT).ascent (oddGradeRestrict hT).ascent := by
  rw [← Module.End.ascent_conjRingEquiv (superProdEquiv ℳ) T,
    superProdEquiv_conjRingEquiv_isEvenEnd hT, Module.End.ascent_prodMap]

/-- Exact descent decomposition for parity-zero endomorphisms:
`T.descent = max (evenGradeRestrict hT).descent (oddGradeRestrict hT).descent`. -/
theorem descent_isEvenEnd {T : Module.End R M} (hT : IsEvenEnd ℳ T) :
    T.descent = max (evenGradeRestrict hT).descent (oddGradeRestrict hT).descent := by
  rw [← Module.End.descent_conjRingEquiv (superProdEquiv ℳ) T,
    superProdEquiv_conjRingEquiv_isEvenEnd hT, Module.End.descent_prodMap]

/-- Stagewise ascent characterization for parity-zero endomorphisms. -/
theorem hasAscentAt_isEvenEnd_iff {T : Module.End R M} (hT : IsEvenEnd ℳ T) (p : ℕ) :
    T.HasAscentAt p ↔
      (evenGradeRestrict hT).HasAscentAt p ∧ (oddGradeRestrict hT).HasAscentAt p := by
  rw [← Module.End.ascent_le_natCast_iff, ascent_isEvenEnd hT, max_le_iff,
    Module.End.ascent_le_natCast_iff, Module.End.ascent_le_natCast_iff]

/-- Stagewise descent characterization for parity-zero endomorphisms. -/
theorem hasDescentAt_isEvenEnd_iff {T : Module.End R M} (hT : IsEvenEnd ℳ T) (q : ℕ) :
    T.HasDescentAt q ↔
      (evenGradeRestrict hT).HasDescentAt q ∧ (oddGradeRestrict hT).HasDescentAt q := by
  rw [← Module.End.descent_le_natCast_iff, descent_isEvenEnd hT, max_le_iff,
    Module.End.descent_le_natCast_iff, Module.End.descent_le_natCast_iff]

/-- Finite ascent characterization for parity-zero endomorphisms. -/
theorem hasFiniteAscent_isEvenEnd_iff {T : Module.End R M} (hT : IsEvenEnd ℳ T) :
    T.HasFiniteAscent ↔
      (evenGradeRestrict hT).HasFiniteAscent ∧ (oddGradeRestrict hT).HasFiniteAscent := by
  rw [← Module.End.ascent_lt_top_iff, ascent_isEvenEnd hT, max_lt_iff,
    Module.End.ascent_lt_top_iff, Module.End.ascent_lt_top_iff]

/-- Finite descent characterization for parity-zero endomorphisms. -/
theorem hasFiniteDescent_isEvenEnd_iff {T : Module.End R M} (hT : IsEvenEnd ℳ T) :
    T.HasFiniteDescent ↔
      (evenGradeRestrict hT).HasFiniteDescent ∧ (oddGradeRestrict hT).HasFiniteDescent := by
  rw [← Module.End.descent_lt_top_iff, descent_isEvenEnd hT, max_lt_iff,
    Module.End.descent_lt_top_iff, Module.End.descent_lt_top_iff]

/-- Every kernel power $\ker(T^n)$ of a parity-zero endomorphism is a graded submodule of
`(M, ℳ)`. -/
theorem isGradedSubmodule_ker_pow_of_isEvenEnd {T : Module.End R M} (hT : IsEvenEnd ℳ T) (n : ℕ) :
    Superalgebra.IsGradedSubmodule ℳ (LinearMap.ker (T ^ n)) := by
  intro i x hx
  have hx0 : (T ^ n) x = 0 := LinearMap.mem_ker.mp hx
  have hdec : Superalgebra.proj ℳ 0 x + Superalgebra.proj ℳ 1 x = x :=
    Superalgebra.proj_zero_add_proj_one ℳ x
  have h0mem : (T ^ n) (Superalgebra.proj ℳ 0 x) ∈ ℳ 0 :=
    (hT.pow n) 0 _ (Superalgebra.proj_mem ℳ 0 x)
  have h1mem : (T ^ n) (Superalgebra.proj ℳ 1 x) ∈ ℳ 1 :=
    (hT.pow n) 1 _ (Superalgebra.proj_mem ℳ 1 x)
  have hsum : (T ^ n) (Superalgebra.proj ℳ 0 x) + (T ^ n) (Superalgebra.proj ℳ 1 x) = 0 := by
    rw [← map_add, hdec, hx0]
  have h0eq : (T ^ n) (Superalgebra.proj ℳ 0 x) = 0 :=
    Superalgebra.eq_zero_of_mem_of_mem_add_one ℳ h0mem (by
      have hneg : (T ^ n) (Superalgebra.proj ℳ 0 x) = -((T ^ n) (Superalgebra.proj ℳ 1 x)) :=
        eq_neg_of_add_eq_zero_left hsum
      rw [hneg, show (0 : ZMod 2) + 1 = 1 by decide]
      exact neg_mem h1mem)
  have h1eq : (T ^ n) (Superalgebra.proj ℳ 1 x) = 0 := by
    rw [h0eq, zero_add] at hsum
    exact hsum
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · exact LinearMap.mem_ker.mpr h0eq
  · exact LinearMap.mem_ker.mpr h1eq

/-- Every range power $\mathrm{im}(T^n)$ of a parity-zero endomorphism is a graded submodule of
`(M, ℳ)`. -/
theorem isGradedSubmodule_range_pow_of_isEvenEnd {T : Module.End R M} (hT : IsEvenEnd ℳ T)
    (n : ℕ) :
    Superalgebra.IsGradedSubmodule ℳ (LinearMap.range (T ^ n)) := by
  rintro i _ ⟨x, rfl⟩
  have hdec : Superalgebra.proj ℳ 0 x + Superalgebra.proj ℳ 1 x = x :=
    Superalgebra.proj_zero_add_proj_one ℳ x
  have h0mem : (T ^ n) (Superalgebra.proj ℳ 0 x) ∈ ℳ 0 :=
    (hT.pow n) 0 _ (Superalgebra.proj_mem ℳ 0 x)
  have h1mem : (T ^ n) (Superalgebra.proj ℳ 1 x) ∈ ℳ 1 :=
    (hT.pow n) 1 _ (Superalgebra.proj_mem ℳ 1 x)
  have hsum : (T ^ n) x =
      (T ^ n) (Superalgebra.proj ℳ 0 x) + (T ^ n) (Superalgebra.proj ℳ 1 x) := by
    conv_lhs => rw [← hdec, map_add]
  rw [hsum, map_add]
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · rw [Superalgebra.proj_of_mem_same ℳ h0mem,
      Superalgebra.proj_of_mem_ne ℳ h1mem (by decide), add_zero]
    exact ⟨Superalgebra.proj ℳ 0 x, rfl⟩
  · rw [Superalgebra.proj_of_mem_ne ℳ h0mem (by decide),
      Superalgebra.proj_of_mem_same ℳ h1mem, zero_add]
    exact ⟨Superalgebra.proj ℳ 1 x, rfl⟩

/-- The Fitting kernel core of any parity-zero endomorphism is a graded submodule. -/
theorem isGradedSubmodule_fittingKernelCore {T : Module.End R M} (hT : IsEvenEnd ℳ T) :
    Superalgebra.IsGradedSubmodule ℳ (fittingKernelCore T) := by
  intro i x hx
  obtain ⟨k, hk⟩ := (mem_fittingKernelCore_iff T x).mp hx
  have hmem : Superalgebra.proj ℳ i x ∈ LinearMap.ker (T ^ k) :=
    isGradedSubmodule_ker_pow_of_isEvenEnd hT k i x (LinearMap.mem_ker.mpr hk)
  exact ker_pow_le_fittingKernelCore T k hmem

/-- The Fitting range core of any parity-zero endomorphism is a graded submodule. -/
theorem isGradedSubmodule_fittingRangeCore {T : Module.End R M} (hT : IsEvenEnd ℳ T) :
    Superalgebra.IsGradedSubmodule ℳ (fittingRangeCore T) := by
  intro i x hx
  refine (mem_fittingRangeCore_iff T (Superalgebra.proj ℳ i x)).mpr fun k ↦ ?_
  exact isGradedSubmodule_range_pow_of_isEvenEnd hT k i x
    ((mem_fittingRangeCore_iff T x).mp hx k)

/-- Left multiplication by an even element `x ∈ ℳ 0` has finite ascent iff its even and odd grade
restrictions both have finite ascent. -/
theorem evenSuperMul_leftEnd_finiteAscent_iff {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : Superalgebra.IsHomogeneousBilinearMap ℳ 0 mul) {x : M} (hx : x ∈ ℳ 0) :
    (LinearMap.leftMul mul x).HasFiniteAscent ↔
      (evenGradeRestrict (isEvenEnd_leftMul_of_mem_zero hmul hx)).HasFiniteAscent ∧
        (oddGradeRestrict (isEvenEnd_leftMul_of_mem_zero hmul hx)).HasFiniteAscent :=
  hasFiniteAscent_isEvenEnd_iff (isEvenEnd_leftMul_of_mem_zero hmul hx)

/-- Left multiplication by an even element `x ∈ ℳ 0` has finite descent iff its even and odd grade
restrictions both have finite descent. -/
theorem evenSuperMul_leftEnd_finiteDescent_iff {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : Superalgebra.IsHomogeneousBilinearMap ℳ 0 mul) {x : M} (hx : x ∈ ℳ 0) :
    (LinearMap.leftMul mul x).HasFiniteDescent ↔
      (evenGradeRestrict (isEvenEnd_leftMul_of_mem_zero hmul hx)).HasFiniteDescent ∧
        (oddGradeRestrict (isEvenEnd_leftMul_of_mem_zero hmul hx)).HasFiniteDescent :=
  hasFiniteDescent_isEvenEnd_iff (isEvenEnd_leftMul_of_mem_zero hmul hx)

end SuperDecomposition

end ParityZeroEndomorphisms

section AssociativeAndSuperCommutative

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Under associativity of `mul`, `LinearMap.leftMul mul` is multiplicative in `Module.End R M`. -/
@[simp, grind =]
theorem isAssociativeSuper_purelyEven_end_simp {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : ∀ x y z : M, mul (mul x y) z = mul x (mul y z)) (x y : M) :
    LinearMap.leftMul mul (mul x y) = LinearMap.leftMul mul x * LinearMap.leftMul mul y := by
  ext z
  exact hmul x y z

/-- Direct `IsAssociativeSuper` form of `isAssociativeSuper_purelyEven_end_simp`. -/
theorem isAssociativeSuper_purelyEven_leftMul_mul {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : Superalgebra.IsAssociativeSuper (Superalgebra.purelyEvenGrading R M) mul) (x y : M) :
    LinearMap.leftMul mul (mul x y) = LinearMap.leftMul mul x * LinearMap.leftMul mul y :=
  isAssociativeSuper_purelyEven_end_simp hmul.2 x y

/-- Characterization of `IsAssociativeSuper` on `purelyEvenGrading R M` by multiplicativity of
`LinearMap.leftMul mul`. -/
theorem isAssociativeSuper_purelyEven_end_iff (mul : M →ₗ[R] M →ₗ[R] M) :
    Superalgebra.IsAssociativeSuper (Superalgebra.purelyEvenGrading R M) mul ↔
      ∀ x y : M, LinearMap.leftMul mul (mul x y) =
        LinearMap.leftMul mul x * LinearMap.leftMul mul y := by
  rw [Superalgebra.isAssociativeSuper_purelyEvenGrading_iff, LinearMap.isAssociative_iff]
  refine ⟨fun h x y ↦ isAssociativeSuper_purelyEven_end_simp h x y, fun h x y z ↦ ?_⟩
  exact LinearMap.congr_fun (h x y) z

/-- Over any commutative ring `R`, `LinearMap.mul R A` on `purelyEvenGrading R A` is an
associative superalgebra multiplication matching `LinearMap.mulLeft R`. -/
theorem isAssociativeSuper_purelyEven_algMul {A : Type*} [Ring A] [Algebra R A] :
    Superalgebra.IsAssociativeSuper (Superalgebra.purelyEvenGrading R A) (LinearMap.mul R A) ∧
      ∀ a : A, LinearMap.leftMul (LinearMap.mul R A) a = LinearMap.mulLeft R a := by
  refine ⟨(Superalgebra.isAssociativeSuper_purelyEvenGrading_iff _).mpr fun a b c ↦ ?_,
    fun a ↦ by ext b; rfl⟩
  simp only [LinearMap.mul_apply', mul_assoc]

/-- Left-multiplication homomorphism property for any associative superalgebra `(M, ℳ, mul)`. -/
theorem isAssociativeSuper_leftMul_mul {ℳ : ZMod 2 → Submodule R M} {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : Superalgebra.IsAssociativeSuper ℳ mul) (x y : M) :
    LinearMap.leftMul mul (mul x y) = LinearMap.leftMul mul x * LinearMap.leftMul mul y := by
  ext z
  exact hmul.2 x y z

/-- Right-multiplication anti-homomorphism property for any associative superalgebra `(M, ℳ,
mul)`. -/
theorem isAssociativeSuper_rightMul_mul {ℳ : ZMod 2 → Submodule R M} {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : Superalgebra.IsAssociativeSuper ℳ mul) (x y : M) :
    LinearMap.rightMul mul (mul x y) = LinearMap.rightMul mul y * LinearMap.rightMul mul x := by
  ext z
  exact (hmul.2 z x y).symm

/-- Left and right multiplications commute in any associative superalgebra. -/
theorem isAssociativeSuper_commute_leftMul_rightMul {ℳ : ZMod 2 → Submodule R M}
    {mul : M →ₗ[R] M →ₗ[R] M} (hmul : Superalgebra.IsAssociativeSuper ℳ mul) (x y : M) :
    Commute (LinearMap.leftMul mul x) (LinearMap.rightMul mul y) := by
  ext z
  exact (hmul.2 x z y).symm

/-- On an even element `x ∈ ℳ 0` of a supercommutative superalgebra, left and right
multiplications coincide. -/
theorem isSuperCommutativeMul_leftMul_eq_rightMul_of_mem_zero {ℳ : ZMod 2 → Submodule R M}
    [DirectSum.Decomposition ℳ] {mul : M →ₗ[R] M →ₗ[R] M}
    (hcomm : Superalgebra.IsSuperCommutativeMul ℳ mul) {x : M} (hx : x ∈ ℳ 0) :
    LinearMap.leftMul mul x = LinearMap.rightMul mul x := by
  ext y
  rw [LinearMap.leftMul_apply, LinearMap.rightMul_apply]
  have hdec : Superalgebra.proj ℳ 0 y + Superalgebra.proj ℳ 1 y = y :=
    Superalgebra.proj_zero_add_proj_one ℳ y
  rw [← hdec, map_add, map_add, LinearMap.add_apply]
  have h0 := hcomm.2 hx (Superalgebra.proj_mem ℳ 0 y)
  have h1 := hcomm.2 hx (Superalgebra.proj_mem ℳ 1 y)
  rw [Superalgebra.koszulSign_zero_left, one_smul] at h0 h1
  rw [h0, h1]

/-- Left multiplication by any element commutes with left multiplication by any even element in an
associative supercommutative superalgebra. -/
theorem isAssociativeSuper_isSuperCommutativeMul_commute_leftMul_of_mem_zero
    {ℳ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℳ] {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : Superalgebra.IsAssociativeSuper ℳ mul)
    (hcomm : Superalgebra.IsSuperCommutativeMul ℳ mul)
    (x : M) {y : M} (hy : y ∈ ℳ 0) :
    Commute (LinearMap.leftMul mul x) (LinearMap.leftMul mul y) := by
  rw [isSuperCommutativeMul_leftMul_eq_rightMul_of_mem_zero hcomm hy]
  exact isAssociativeSuper_commute_leftMul_rightMul hmul x y

/-- Ascent closure of left multiplications in an associative supercommutative superalgebra when the
second factor is even: if `L_x` has ascent at `p` and `L_y` has ascent at `q`, then `L_{x·y}` has
ascent at `max p q`. -/
theorem isAssociativeSuper_isSuperCommutativeMul_hasAscentAt_mul_of_mem_zero
    {ℳ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℳ] {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : Superalgebra.IsAssociativeSuper ℳ mul)
    (hcomm : Superalgebra.IsSuperCommutativeMul ℳ mul)
    (x : M) {y : M} (hy : y ∈ ℳ 0) {p q : ℕ}
    (hxp : (LinearMap.leftMul mul x).HasAscentAt p)
    (hyq : (LinearMap.leftMul mul y).HasAscentAt q) :
    (LinearMap.leftMul mul (mul x y)).HasAscentAt (max p q) := by
  rw [isAssociativeSuper_leftMul_mul hmul x y]
  exact Module.End.hasAscentAt_mul_of_commute
    (isAssociativeSuper_isSuperCommutativeMul_commute_leftMul_of_mem_zero hmul hcomm x hy)
    hxp hyq

/-- Descent closure of left multiplications in an associative supercommutative superalgebra when
the second factor is even. -/
theorem isAssociativeSuper_isSuperCommutativeMul_hasDescentAt_mul_of_mem_zero
    {ℳ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℳ] {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : Superalgebra.IsAssociativeSuper ℳ mul)
    (hcomm : Superalgebra.IsSuperCommutativeMul ℳ mul)
    (x : M) {y : M} (hy : y ∈ ℳ 0) {p q : ℕ}
    (hxp : (LinearMap.leftMul mul x).HasDescentAt p)
    (hyq : (LinearMap.leftMul mul y).HasDescentAt q) :
    (LinearMap.leftMul mul (mul x y)).HasDescentAt (max p q) := by
  rw [isAssociativeSuper_leftMul_mul hmul x y]
  exact Module.End.hasDescentAt_mul_of_commute
    (isAssociativeSuper_isSuperCommutativeMul_commute_leftMul_of_mem_zero hmul hcomm x hy)
    hxp hyq

/-- Over any commutative ring with `3` invertible, ascent closure of left multiplications extends
to every supercommutative **semi-alternative** superalgebra via
`Superalgebra.isAssociativeSuper_of_isSemiAlternativeSuper_of_isSuperCommutativeMul`. -/
theorem isSemiAlternativeSuper_isSuperCommutativeMul_hasAscentAt_mul_of_mem_zero
    {ℳ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℳ]
    {mul : M →ₗ[R] M →ₗ[R] M} (hsa : Superalgebra.IsSemiAlternativeSuper ℳ mul)
    (hcomm : Superalgebra.IsSuperCommutativeMul ℳ mul) [Invertible (3 : R)]
    (x : M) {y : M} (hy : y ∈ ℳ 0)
    {p q : ℕ} (hxp : (LinearMap.leftMul mul x).HasAscentAt p)
    (hyq : (LinearMap.leftMul mul y).HasAscentAt q) :
    (LinearMap.leftMul mul (mul x y)).HasAscentAt (max p q) :=
  isAssociativeSuper_isSuperCommutativeMul_hasAscentAt_mul_of_mem_zero
    (Superalgebra.isAssociativeSuper_of_isSemiAlternativeSuper_of_isSuperCommutativeMul hsa hcomm)
    hcomm x hy hxp hyq

/-- When `2` is invertible in `R`, left multiplication by any odd element `x ∈ ℳ 1` of an
associative supercommutative superalgebra satisfies `(leftMul mul x) ^ 2 = 0`, hence is
nilpotent with ascent and descent at `2` and trivial Fitting range core. -/
theorem isAssociativeSuper_isSuperCommutativeMul_odd_leftMul_sq_eq_zero
    {ℳ : ZMod 2 → Submodule R M} {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : Superalgebra.IsAssociativeSuper ℳ mul)
    (hcomm : Superalgebra.IsSuperCommutativeMul ℳ mul) [Invertible (2 : R)]
    {x : M} (hx : x ∈ ℳ 1) :
    (LinearMap.leftMul mul x) ^ 2 = 0 ∧ IsNilpotent (LinearMap.leftMul mul x) ∧
      (LinearMap.leftMul mul x).HasAscentAt 2 ∧ (LinearMap.leftMul mul x).HasDescentAt 2 ∧
      fittingKernelCore (LinearMap.leftMul mul x) = ⊤ ∧
      fittingRangeCore (LinearMap.leftMul mul x) = ⊥ := by
  have hxx_neg : mul x x = -mul x x := by
    have h := hcomm.2 hx hx
    rwa [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul] at h
  have h2xx : (2 : R) • mul x x = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hxx_neg
  have hxx : mul x x = 0 := nat_units_smul_cancel h2xx
  have hsq : (LinearMap.leftMul mul x) ^ 2 = 0 := by
    rw [sq, ← isAssociativeSuper_leftMul_mul hmul x x, hxx, LinearMap.leftMul_zero]
  have hcube : (LinearMap.leftMul mul x) ^ 3 = 0 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ', hsq, mul_zero]
  have hasc : (LinearMap.leftMul mul x).HasAscentAt 2 := by
    rw [Module.End.hasAscentAt_iff, hsq, hcube]
  have hdsc : (LinearMap.leftMul mul x).HasDescentAt 2 := by
    rw [Module.End.hasDescentAt_iff, hsq, hcube]
  have hK : fittingKernelCore (LinearMap.leftMul mul x) = ⊤ := by
    rw [fittingKernelCore_eq_ker_pow_of_hasAscentAt hasc, hsq, LinearMap.ker_zero]
  have hR : fittingRangeCore (LinearMap.leftMul mul x) = ⊥ := by
    rw [fittingRangeCore_eq_range_pow_of_hasDescentAt hdsc, hsq, LinearMap.range_zero]
  exact ⟨hsq, ⟨2, hsq⟩, hasc, hdsc, hK, hR⟩

/-- Extension of odd left-multiplication nilpotency to supercommutative semi-alternative
superalgebras when `2` and `3` are invertible. -/
theorem isSemiAlternativeSuper_isSuperCommutativeMul_odd_leftMul_sq_eq_zero
    {ℳ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℳ] {mul : M →ₗ[R] M →ₗ[R] M}
    (hsa : Superalgebra.IsSemiAlternativeSuper ℳ mul)
    (hcomm : Superalgebra.IsSuperCommutativeMul ℳ mul)
    [Invertible (2 : R)] [Invertible (3 : R)] {x : M} (hx : x ∈ ℳ 1) :
    (LinearMap.leftMul mul x) ^ 2 = 0 ∧ (LinearMap.leftMul mul x).HasAscentAt 2 ∧
      (LinearMap.leftMul mul x).HasDescentAt 2 :=
  let h := isAssociativeSuper_isSuperCommutativeMul_odd_leftMul_sq_eq_zero
    (Superalgebra.isAssociativeSuper_of_isSemiAlternativeSuper_of_isSuperCommutativeMul hsa hcomm)
    hcomm hx
  ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- For any associative algebra `A` over a commutative ring `R`, `LinearMap.leftMul
(LinearMap.mul R A) a` is nilpotent if and only if `a` is nilpotent in `A`. -/
theorem isNilpotent_leftMul_alg_iff {A : Type*} [Ring A] [Algebra R A] (a : A) :
    IsNilpotent (LinearMap.leftMul (LinearMap.mul R A) a) ↔ IsNilpotent a := by
  have hmul : LinearMap.leftMul (LinearMap.mul R A) a = LinearMap.mulLeft R a :=
    (isAssociativeSuper_purelyEven_algMul (R := R) (A := A)).2 a
  rw [hmul, LinearMap.isNilpotent_mulLeft_iff]

end AssociativeAndSuperCommutative

section SuperalgebraModels

variable (R : Type*) [CommRing R]

/-- The dual-numbers superalgebra multiplication `(a₀, a₁) · (b₀, b₁) = (a₀ b₀, a₀ b₁ + a₁ b₀)` on
`R × R` graded by `Superalgebra.prodGrading R R R`. -/
@[expose] def dualSuperMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R
    (fun a b ↦ (a.1 * b.1, a.1 * b.2 + a.2 * b.1))
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)

/-- Definitional expansion of `dualSuperMul`. -/
theorem dualSuperMul_def :
    dualSuperMul R =
      LinearMap.mk₂ R
        (fun a b ↦ (a.1 * b.1, a.1 * b.2 + a.2 * b.1))
        (fun _ _ _ ↦ by ext <;> simp <;> ring)
        (fun _ _ _ ↦ by ext <;> simp <;> ring)
        (fun _ _ _ ↦ by ext <;> simp <;> ring)
        (fun _ _ _ ↦ by ext <;> simp <;> ring) :=
  rfl

/-- Coordinate evaluation of `dualSuperMul`. -/
@[simp, grind =]
theorem dualSuperMul_apply (a b : R × R) :
    dualSuperMul R a b = (a.1 * b.1, a.1 * b.2 + a.2 * b.1) :=
  rfl

/-- `dualSuperMul R` is an associative superalgebra multiplication on
`(R × R, prodGrading R R R)`. -/
theorem isAssociativeSuper_dualSuperMul :
    Superalgebra.IsAssociativeSuper (Superalgebra.prodGrading R R R) (dualSuperMul R) := by
  refine ⟨fun i j x y hx hy ↦ ?_, fun x y z ↦ by ext <;> simp <;> ring⟩
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
  · rw [Superalgebra.mem_prodGrading_zero_iff] at hx hy
    rw [show (0 : ZMod 2) + 0 + 0 = 0 by decide, Superalgebra.mem_prodGrading_zero_iff]
    simp [hx, hy]
  · rw [Superalgebra.mem_prodGrading_zero_iff] at hx
    rw [Superalgebra.mem_prodGrading_one_iff] at hy
    rw [show (0 : ZMod 2) + 1 + 0 = 1 by decide, Superalgebra.mem_prodGrading_one_iff]
    simp [hx, hy]
  · rw [Superalgebra.mem_prodGrading_one_iff] at hx
    rw [Superalgebra.mem_prodGrading_zero_iff] at hy
    rw [show (1 : ZMod 2) + 0 + 0 = 1 by decide, Superalgebra.mem_prodGrading_one_iff]
    simp [hx, hy]
  · rw [Superalgebra.mem_prodGrading_one_iff] at hx hy
    rw [show (1 : ZMod 2) + 1 + 0 = 0 by decide, Superalgebra.mem_prodGrading_zero_iff]
    simp [hx, hy]

/-- `dualSuperMul R` is a supercommutative multiplication on `(R × R, prodGrading R R R)`. -/
theorem isSuperCommutativeMul_dualSuperMul :
    Superalgebra.IsSuperCommutativeMul (Superalgebra.prodGrading R R R) (dualSuperMul R) := by
  refine ⟨(isAssociativeSuper_dualSuperMul R).1, fun i j x y hx hy ↦ ?_⟩
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
  · rw [Superalgebra.mem_prodGrading_zero_iff] at hx hy
    rw [Superalgebra.koszulSign_zero_left, one_smul]; ext <;> simp [hx, hy, mul_comm]
  · rw [Superalgebra.mem_prodGrading_zero_iff] at hx
    rw [Superalgebra.mem_prodGrading_one_iff] at hy
    rw [Superalgebra.koszulSign_zero_left, one_smul]; ext <;> simp [hx, hy, mul_comm]
  · rw [Superalgebra.mem_prodGrading_one_iff] at hx
    rw [Superalgebra.mem_prodGrading_zero_iff] at hy
    rw [Superalgebra.koszulSign_zero_right, one_smul]; ext <;> simp [hx, hy, mul_comm]
  · rw [Superalgebra.mem_prodGrading_one_iff] at hx hy
    rw [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul]; ext <;> simp [hx, hy]

/-- The idempotent-projection superalgebra multiplication `(a₀, a₁) · (b₀, b₁) = (a₀ b₀, 0)` on
`R × R` graded by `Superalgebra.prodGrading R R R`. -/
@[expose] def idemSplitSuperMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R
    (fun a b ↦ (a.1 * b.1, 0))
    (fun _ _ _ ↦ by ext <;> simp [add_mul])
    (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext <;> simp [mul_add])
    (fun _ _ _ ↦ by ext <;> simp [mul_left_comm])

/-- Definitional expansion of `idemSplitSuperMul`. -/
theorem idemSplitSuperMul_def :
    idemSplitSuperMul R =
      LinearMap.mk₂ R
        (fun a b ↦ (a.1 * b.1, 0))
        (fun _ _ _ ↦ by ext <;> simp [add_mul])
        (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
        (fun _ _ _ ↦ by ext <;> simp [mul_add])
        (fun _ _ _ ↦ by ext <;> simp [mul_left_comm]) :=
  rfl

/-- Coordinate evaluation of `idemSplitSuperMul`. -/
@[simp, grind =]
theorem idemSplitSuperMul_apply (a b : R × R) :
    idemSplitSuperMul R a b = (a.1 * b.1, 0) :=
  rfl

private lemma isHomogeneous_idemSplitSuperMul :
    Superalgebra.IsHomogeneousBilinearMap (Superalgebra.prodGrading R R R) 0
      (idemSplitSuperMul R) := by
  intro i j x y hx hy
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
  · rw [show (0 : ZMod 2) + 0 + 0 = 0 by decide, Superalgebra.mem_prodGrading_zero_iff]; simp
  · rw [Superalgebra.mem_prodGrading_one_iff] at hy
    rw [show (0 : ZMod 2) + 1 + 0 = 1 by decide, Superalgebra.mem_prodGrading_one_iff]; simp [hy]
  · rw [Superalgebra.mem_prodGrading_one_iff] at hx
    rw [show (1 : ZMod 2) + 0 + 0 = 1 by decide, Superalgebra.mem_prodGrading_one_iff]; simp [hx]
  · rw [show (1 : ZMod 2) + 1 + 0 = 0 by decide, Superalgebra.mem_prodGrading_zero_iff]; simp

/-- `idemSplitSuperMul R` is associative on `(R × R, prodGrading R R R)`. -/
theorem isAssociativeSuper_idemSplitSuperMul :
    Superalgebra.IsAssociativeSuper (Superalgebra.prodGrading R R R) (idemSplitSuperMul R) :=
  ⟨isHomogeneous_idemSplitSuperMul R, fun _ _ _ ↦ by ext <;> simp [mul_assoc]⟩

/-- `idemSplitSuperMul R` is supercommutative on `(R × R, prodGrading R R R)`. -/
theorem isSuperCommutativeMul_idemSplitSuperMul :
    Superalgebra.IsSuperCommutativeMul (Superalgebra.prodGrading R R R) (idemSplitSuperMul R) := by
  refine ⟨isHomogeneous_idemSplitSuperMul R, fun i j x y hx hy ↦ ?_⟩
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
  · rw [Superalgebra.koszulSign_zero_left, one_smul]; ext <;> simp [mul_comm]
  · rw [Superalgebra.mem_prodGrading_one_iff] at hy
    rw [Superalgebra.koszulSign_zero_left, one_smul]; ext <;> simp [hy]
  · rw [Superalgebra.mem_prodGrading_one_iff] at hx
    rw [Superalgebra.koszulSign_zero_right, one_smul]; ext <;> simp [hx]
  · rw [Superalgebra.mem_prodGrading_one_iff] at hx hy
    rw [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul]; ext <;> simp [hx, hy]

local instance (priority := high) dualNumber_smulCommClass :
    SMulCommClass R (DualNumber R) (DualNumber R) :=
  ⟨fun r x y ↦ TrivSqZeroExt.ext
    (by
      simp only [TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_mul, smul_eq_mul]
      ring)
    (by
      simp only [TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_smul,
        smul_eq_mul, op_smul_eq_mul]
      ring)⟩

local instance (priority := high) dualNumber_isScalarTower :
    IsScalarTower R (DualNumber R) (DualNumber R) :=
  ⟨fun r x y ↦ TrivSqZeroExt.ext
    (by
      simp only [TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_mul, smul_eq_mul]
      ring)
    (by
      simp only [TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_smul,
        smul_eq_mul, op_smul_eq_mul]
      ring)⟩

/-- On `DualNumber R`, left multiplication by `DualNumber.eps` squares to zero. -/
theorem dualNumber_leftMul_eps_sq_eq_zero :
    (LinearMap.leftMul (LinearMap.mul R (DualNumber R)) (DualNumber.eps : DualNumber R)) ^ 2 =
      0 := by
  have hass := (isAssociativeSuper_purelyEven_algMul (R := R) (A := DualNumber R)).1
  rw [sq, ← isAssociativeSuper_purelyEven_leftMul_mul hass, LinearMap.mul_apply',
    DualNumber.eps_mul_eps, LinearMap.leftMul_zero]

/-- Over any nontrivial commutative ring `R`, left multiplication by `DualNumber.eps` on
`DualNumber R` has exact ascent `2` and exact descent `2`. -/
theorem dualNumber_leftMul_eps_ascent_descent [Nontrivial R] :
    (LinearMap.leftMul (LinearMap.mul R (DualNumber R)) (DualNumber.eps : DualNumber R)).ascent =
        2 ∧
      (LinearMap.leftMul (LinearMap.mul R (DualNumber R))
          (DualNumber.eps : DualNumber R)).descent = 2 := by
  let L : Module.End R (DualNumber R) :=
    LinearMap.leftMul (LinearMap.mul R (DualNumber R)) (DualNumber.eps : DualNumber R)
  have he_ne : (DualNumber.eps : DualNumber R) ≠ 0 := fun h ↦ by
    have hsnd : (DualNumber.eps : DualNumber R).snd = (0 : DualNumber R).snd :=
      congrArg (·.snd) h
    rw [DualNumber.snd_eps] at hsnd; exact one_ne_zero hsnd
  have hL1_ne : L 1 ≠ 0 := by
    have hL1 : L 1 = (DualNumber.eps : DualNumber R) := by
      change (DualNumber.eps : DualNumber R) * 1 = DualNumber.eps; rw [mul_one]
    rwa [hL1]
  have hsq : L ^ 2 = 0 := dualNumber_leftMul_eps_sq_eq_zero R
  exact ⟨ascent_eq_two_of_sq_eq_zero hsq hL1_ne, descent_eq_two_of_sq_eq_zero hsq hL1_ne⟩

end SuperalgebraModels

end PaperLib.Algebra.Superalgebra

end
