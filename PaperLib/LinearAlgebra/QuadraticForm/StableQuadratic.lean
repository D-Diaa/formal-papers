/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1
public import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.HyperbolicPair

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Basic

/-!
# Stable General Linear Group and Regular Quadratic Form Class Bridge

This module establishes a unified algebraic bridge linking invariant basis number (IBN) rank
invariance, the commutative monoid of regular quadratic form isometry classes
`TauCeti.RegularFormClass`, block-orthogonal stabilization into `GL(Fin n, R)`, and the
determinant factorization on the stable general linear group `TauCeti.StableGeneralLinearGroup`
and algebraic `K₁` (`TauCeti.AlgebraicK1`).

All results are proved from standard Lean axioms without external axioms or megatheorems.

## Main definitions

* `PaperLib.LinearAlgebra.QuadraticForm.regularFormClassRankHom`: the additive monoid
  homomorphism `TauCeti.RegularFormClass K →+ ℕ` given by `TauCeti.RegularFormClass.rank`.
* `PaperLib.LinearAlgebra.QuadraticForm.realEuclideanPlane`: the positive-definite Euclidean
  plane `⟨1, 1⟩` over `ℝ`.
* `PaperLib.LinearAlgebra.QuadraticForm.finAddEquivProd`: the canonical linear equivalence
  `(Fin (m + k) → R) ≃ₗ[R] (Fin m → R) × (Fin k → R)` induced by `finSumFinEquiv`.
* `PaperLib.LinearAlgebra.QuadraticForm.blockOrthogonalForm`: the block-orthogonal direct sum
  of quadratic forms on `Fin m → R` and `Fin k → R` transported to `Fin (m + k) → R`.
* `PaperLib.LinearAlgebra.QuadraticForm.blockOrthogonalIsometryEquiv`: the canonical isometry
  between `Q₁.prod Q₂` and `blockOrthogonalForm Q₁ Q₂`.
* `PaperLib.LinearAlgebra.QuadraticForm.blockOrthogonalHom`: the block-diagonal group
  homomorphism `O(Q₁) × O(Q₂) →* O(blockOrthogonalForm Q₁ Q₂)`.
* `PaperLib.LinearAlgebra.QuadraticForm.stableDetHom`: the stabilized determinant
  `TauCeti.StableGeneralLinearGroup R →* Rˣ` defined via `TauCeti.StableGeneralLinearGroup.lift`.
* `PaperLib.LinearAlgebra.QuadraticForm.abDetHom`: the induced determinant
  `TauCeti.AlgebraicK1 R →* Rˣ` defined via `Group.Abelianization.lift`.

## Main results

* `PaperLib.LinearAlgebra.QuadraticForm.fin_eq_of_isometryEquiv` and
  `PaperLib.LinearAlgebra.QuadraticForm.fin_eq_of_weightedSumSquares_equivalent`:
  rank invariance of isometric quadratic maps over commutative rings with invariant basis number.
* `PaperLib.LinearAlgebra.QuadraticForm.orthogonalPair_finrank_eq_two` and
  `PaperLib.LinearAlgebra.QuadraticForm.formClass_eq_orthogonalPair_add_orthogonalComplement`:
  rank-two orthogonal pair splitting and orthogonal-complement decomposition in
  `TauCeti.RegularFormClass`.
* `PaperLib.LinearAlgebra.QuadraticForm.regularFormClass_orthogonalSum_commMonoid`:
  compatibility of `TauCeti.formClass`, the zero form on `Fin 0 → K`, orthogonal sums, and rank
  with the `AddCommMonoid` laws on `TauCeti.RegularFormClass K`.
* `PaperLib.LinearAlgebra.QuadraticForm.stabilizeGL_blockOrthogonal_compat`:
  intertwining of block-orthogonal embeddings with `TauCeti.stabilizeGL` and stability in
  `TauCeti.StableGeneralLinearGroup`, together with specializations to
  `TauCeti.presentedForm (p.append q)`, hyperbolic stabilization `Q₁ ⊕⊥ hyperbolicPlane R`, and
  `TauCeti.QuadraticMap.hyperbolicPairTorus`.
* `PaperLib.LinearAlgebra.QuadraticForm.stableGL_abDetHom_factorization`:
  exact factorization of `stableDetHom` through `Group.Abelianization.of`, uniqueness, kernel
  containment of the stable elementary subgroup, agreement with `TauCeti.AlgebraicK1.det` and
  `QuadraticMap.orthogonalDet`, and non-degenerate positive/negative examples on
  `TauCeti.hyperbolicPlane ℝ`.
-/

public section

namespace PaperLib.LinearAlgebra.QuadraticForm

universe u v w z

/-! ### Invariant Basis Number Rank Invariance and Orthogonal-Pair Decomposition -/

/-- Over a commutative ring with invariant basis number, isometric quadratic maps on finite free
modules `Fin m → R` and `Fin n → R` have equal rank. -/
theorem fin_eq_of_isometryEquiv {R : Type u} {N : Type v} [CommRing R]
    [InvariantBasisNumber R] [AddCommMonoid N] [Module R N] {m n : ℕ}
    {Q₁ : QuadraticMap R (Fin m → R) N} {Q₂ : QuadraticMap R (Fin n → R) N}
    (e : Q₁.IsometryEquiv Q₂) : m = n :=
  eq_of_fin_equiv R e.toLinearEquiv

/-- Matrix formulation of IBN rank invariance for an isometry equivalence: the forward and inverse
transition matrices satisfy `A * B = 1` and `B * A = 1`, forcing `m = n`. -/
theorem fin_eq_of_isometryEquiv_matrix {R : Type u} {N : Type v} [CommRing R]
    [InvariantBasisNumber R] [AddCommMonoid N] [Module R N] {m n : ℕ}
    {Q₁ : QuadraticMap R (Fin m → R) N} {Q₂ : QuadraticMap R (Fin n → R) N}
    (e : Q₁.IsometryEquiv Q₂) :
    ∃ (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin n) R),
      A * B = 1 ∧ B * A = 1 ∧ m = n := by
  let A : Matrix (Fin n) (Fin m) R := LinearMap.toMatrix' e.toLinearEquiv.toLinearMap
  let B : Matrix (Fin m) (Fin n) R := LinearMap.toMatrix' e.toLinearEquiv.symm.toLinearMap
  have hAB : A * B = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : e.toLinearEquiv.toLinearMap.comp e.toLinearEquiv.symm.toLinearMap =
        LinearMap.id := by
      ext x
      simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hBA : B * A = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : e.toLinearEquiv.symm.toLinearMap.comp e.toLinearEquiv.toLinearMap =
        LinearMap.id := by
      ext x
      simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hmn : m = n :=
    ((invariantBasisNumber_iff_matrix (R := R)).mp ‹InvariantBasisNumber R› m n B A hBA hAB)
  exact ⟨A, B, hAB, hBA, hmn⟩

/-- Over a commutative ring with invariant basis number, isometric quadratic maps on finite free
modules indexed by finite types have equal index cardinalities. -/
theorem card_eq_of_isometryEquiv {R : Type u} {N : Type v} {α β : Type*} [CommRing R]
    [InvariantBasisNumber R] [AddCommMonoid N] [Module R N] [Fintype α] [Fintype β]
    {Q₁ : QuadraticMap R (α → R) N} {Q₂ : QuadraticMap R (β → R) N}
    (e : Q₁.IsometryEquiv Q₂) : Fintype.card α = Fintype.card β :=
  card_eq_of_linearEquiv R e.toLinearEquiv

/-- Over a commutative ring with invariant basis number, equivalent quadratic maps on `Fin m → R`
and `Fin n → R` have equal rank. -/
theorem fin_eq_of_equivalent {R : Type u} {N : Type v} [CommRing R]
    [InvariantBasisNumber R] [AddCommMonoid N] [Module R N] {m n : ℕ}
    {Q₁ : QuadraticMap R (Fin m → R) N} {Q₂ : QuadraticMap R (Fin n → R) N}
    (h : Q₁.Equivalent Q₂) : m = n :=
  h.elim fin_eq_of_isometryEquiv

/-- Equivalent weighted sums of squares over a commutative ring with invariant basis number must
have the same number of variables. -/
theorem fin_eq_of_weightedSumSquares_equivalent {R : Type u} [CommRing R]
    [InvariantBasisNumber R] {m n : ℕ} {w₁ : Fin m → R} {w₂ : Fin n → R}
    (h : (QuadraticMap.weightedSumSquares R w₁).Equivalent
      (QuadraticMap.weightedSumSquares R w₂)) : m = n :=
  fin_eq_of_equivalent h

/-- Specialization of IBN rank invariance to `TauCeti.RegularFormPresentation` over a field:
equivalent diagonal presentations have equal rank. -/
theorem presentation_rank_eq_of_equivalent {K : Type u} [Field K]
    {p q : TauCeti.RegularFormPresentation K}
    (h : (TauCeti.presentedForm p).Equivalent (TauCeti.presentedForm q)) : p.1 = q.1 :=
  fin_eq_of_equivalent h

/-- Two orthogonal anisotropic vectors span a two-dimensional subspace. -/
theorem orthogonalPair_finrank_eq_two {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] [Invertible (2 : K)] (Q : QuadraticForm K V)
    {x y : V} (a b : Kˣ) (hx : Q x = a) (hy : Q y = b)
    (hxy : QuadraticMap.polar Q x y = 0) :
    Module.finrank K (LinearMap.range (Fintype.linearCombination K ![x, y])) = 2 := by
  let e := QuadraticForm.orthogonalPairIsometryEquiv Q a b hx hy hxy
  have hfin := e.toLinearEquiv.finrank_eq
  simpa [Module.finrank_fin_fun] using hfin.symm

/-- The restriction of `Q` to the plane spanned by two orthogonal anisotropic vectors is
nondegenerate. -/
theorem orthogonalPair_restrict_nondegenerate {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] [Invertible (2 : K)] (Q : QuadraticForm K V)
    {x y : V} (a b : Kˣ) (hx : Q x = a) (hy : Q y = b)
    (hxy : QuadraticMap.polar Q x y = 0) :
    (Q.restrict (LinearMap.range (Fintype.linearCombination K ![x, y]))).Nondegenerate := by
  let e := QuadraticForm.orthogonalPairIsometryEquiv Q a b hx hy hxy
  have hnd : (TauCeti.presentedForm ⟨2, ![a, b]⟩).Nondegenerate :=
    TauCeti.nondegenerate_presentedForm ⟨2, ![a, b]⟩
  apply QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hpre : e.symm v = 0 := by
    have hker : (TauCeti.presentedForm ⟨2, ![a, b]⟩).polarBilin (e.symm v) = 0 := by
      apply LinearMap.ext
      intro w
      have hvw : (Q.restrict _).polarBilin v (e w) = 0 := by
        rw [hv, LinearMap.zero_apply]
      rw [QuadraticMap.polarBilin_apply_apply] at hvw
      have hpol : QuadraticMap.polar (Q.restrict _) (e (e.symm v)) (e w) =
          QuadraticMap.polar (TauCeti.presentedForm ⟨2, ![a, b]⟩) (e.symm v) w := by
        simp only [QuadraticMap.polar, ← map_add, e.map_app]
      rw [← e.apply_symm_apply v, hpol] at hvw
      simpa [QuadraticMap.polarBilin_apply_apply] using hvw
    by_contra hne
    exact hnd.polarBilin_ne_zero hne hker
  simpa using congrArg e hpre

/-- The plane spanned by two orthogonal anisotropic vectors is complemented by its polar
orthogonal complement. -/
theorem orthogonalPair_isCompl_orthogonal {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] [Invertible (2 : K)]
    (Q : QuadraticForm K V) {x y : V} (a b : Kˣ)
    (hx : Q x = a) (hy : Q y = b) (hxy : QuadraticMap.polar Q x y = 0) :
    IsCompl (LinearMap.range (Fintype.linearCombination K ![x, y]))
      (LinearMap.BilinForm.orthogonal Q.polarBilin
        (LinearMap.range (Fintype.linearCombination K ![x, y]))) :=
  QuadraticMap.Nondegenerate.isCompl_orthogonal
    (orthogonalPair_restrict_nondegenerate Q a b hx hy hxy)

/-- Splitting a regular quadratic form class along an orthogonal anisotropic pair and its
orthogonal complement. -/
theorem formClass_eq_orthogonalPair_add_orthogonalComplement {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Invertible (2 : K)]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {x y : V} (a b : Kˣ)
    (hx : Q x = a) (hy : Q y = b) (hxy : QuadraticMap.polar Q x y = 0) :
    TauCeti.formClass Q hQ =
      Quotient.mk (TauCeti.regularFormSetoid K) ⟨2, ![a, b]⟩ +
        TauCeti.formClass
          (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin
            (LinearMap.range (Fintype.linearCombination K ![x, y]))))
          (hQ.nondegenerate_restrict_orthogonal
            (orthogonalPair_restrict_nondegenerate Q a b hx hy hxy)) := by
  let W := LinearMap.range (Fintype.linearCombination K ![x, y])
  let Wperp := LinearMap.BilinForm.orthogonal Q.polarBilin W
  have hW_nd : (Q.restrict W).Nondegenerate :=
    orthogonalPair_restrict_nondegenerate Q a b hx hy hxy
  have hcompl : IsCompl W Wperp := QuadraticMap.Nondegenerate.isCompl_orthogonal hW_nd
  have hWperp_nd : (Q.restrict Wperp).Nondegenerate :=
    hQ.nondegenerate_restrict_orthogonal hW_nd
  have heq : Q.Equivalent ((Q.restrict W).prod (Q.restrict Wperp)) :=
    ⟨(QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q W hcompl).symm⟩
  have hfc_eq : TauCeti.formClass Q hQ =
      TauCeti.formClass ((Q.restrict W).prod (Q.restrict Wperp)) (hW_nd.prod hWperp_nd) :=
    (TauCeti.formClass_eq_iff Q hQ _ _).mpr heq
  rw [hfc_eq, TauCeti.formClass_prod (Q.restrict W) hW_nd (Q.restrict Wperp) hWperp_nd]
  have hpair_eq : TauCeti.formClass (Q.restrict W) hW_nd =
      Quotient.mk (TauCeti.regularFormSetoid K) ⟨2, ![a, b]⟩ :=
    TauCeti.formClass_mk (Q.restrict W) hW_nd ⟨2, ![a, b]⟩
      ⟨(QuadraticForm.orthogonalPairIsometryEquiv Q a b hx hy hxy).symm⟩
  rw [hpair_eq]

/-- Rank corollary of the orthogonal-pair splitting: `finrank K V = 2 + finrank K W⊥`. -/
theorem finrank_eq_two_add_finrank_orthogonalComplement {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Invertible (2 : K)]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {x y : V} (a b : Kˣ)
    (hx : Q x = a) (hy : Q y = b) (hxy : QuadraticMap.polar Q x y = 0) :
    Module.finrank K V =
      2 + Module.finrank K
        (LinearMap.BilinForm.orthogonal Q.polarBilin
          (LinearMap.range (Fintype.linearCombination K ![x, y]))) := by
  have h := congrArg TauCeti.RegularFormClass.rank
    (formClass_eq_orthogonalPair_add_orthogonalComplement Q hQ a b hx hy hxy)
  simpa [TauCeti.rank_formClass, TauCeti.RegularFormClass.rank_add,
    TauCeti.RegularFormClass.rank_mk] using h

/-! ### Commutative Monoid Structure of `RegularFormClass` and Real Rank-2 Witness -/

/-- The rank additive monoid homomorphism from regular quadratic form classes to `ℕ`. -/
def regularFormClassRankHom (K : Type u) [Field K] : TauCeti.RegularFormClass K →+ ℕ where
  toFun := TauCeti.RegularFormClass.rank
  map_zero' := TauCeti.RegularFormClass.rank_zero
  map_add' := TauCeti.RegularFormClass.rank_add

/-- Definitional formula for `regularFormClassRankHom`. -/
theorem regularFormClassRankHom_def (K : Type u) [Field K] :
    (regularFormClassRankHom K : TauCeti.RegularFormClass K → ℕ) =
      TauCeti.RegularFormClass.rank := by
  rfl

/-- Evaluation of `regularFormClassRankHom` on a regular form class. -/
@[simp]
theorem regularFormClassRankHom_apply {K : Type u} [Field K]
    (x : TauCeti.RegularFormClass K) :
    regularFormClassRankHom K x = TauCeti.RegularFormClass.rank x := by
  rfl

/-- The zero quadratic form on `Fin 0 → K` is vacuously nondegenerate. -/
theorem nondegenerate_zero_finZero (K : Type u) [Field K] :
    (0 : QuadraticForm K (Fin 0 → K)).Nondegenerate :=
  QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot <| by
    rw [Submodule.eq_bot_iff]
    intro x _
    exact Subsingleton.elim x 0

/-- The regular form class of the zero form on `Fin 0 → K` is `0`. -/
@[simp]
theorem formClass_zero_finZero (K : Type u) [Field K] [Invertible (2 : K)] :
    TauCeti.formClass (0 : QuadraticForm K (Fin 0 → K)) (nondegenerate_zero_finZero K) = 0 := by
  rw [TauCeti.formClass_eq_zero_iff]
  simp

/-- Full compatibility of `TauCeti.formClass`, the zero form on `Fin 0 → K`, orthogonal sums
`Q₁.prod Q₂`, and `regularFormClassRankHom` with the `AddCommMonoid` laws on
`TauCeti.RegularFormClass K`. -/
theorem regularFormClass_orthogonalSum_commMonoid
    {K : Type u} {V₁ : Type v} {V₂ : Type w} {V₃ : Type z}
    [Field K] [Invertible (2 : K)]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup V₃] [Module K V₃] [FiniteDimensional K V₃]
    (Q₁ : QuadraticForm K V₁) (hQ₁ : Q₁.Nondegenerate)
    (Q₂ : QuadraticForm K V₂) (hQ₂ : Q₂.Nondegenerate)
    (Q₃ : QuadraticForm K V₃) (hQ₃ : Q₃.Nondegenerate) :
    TauCeti.formClass (0 : QuadraticForm K (Fin 0 → K)) (nondegenerate_zero_finZero K) = 0 ∧
    TauCeti.formClass (Q₁.prod Q₂) (hQ₁.prod hQ₂) =
      TauCeti.formClass Q₁ hQ₁ + TauCeti.formClass Q₂ hQ₂ ∧
    TauCeti.formClass (Q₁.prod Q₂) (hQ₁.prod hQ₂) =
      TauCeti.formClass (Q₂.prod Q₁) (hQ₂.prod hQ₁) ∧
    TauCeti.formClass ((Q₁.prod Q₂).prod Q₃) ((hQ₁.prod hQ₂).prod hQ₃) =
      TauCeti.formClass (Q₁.prod (Q₂.prod Q₃)) (hQ₁.prod (hQ₂.prod hQ₃)) ∧
    TauCeti.formClass ((0 : QuadraticForm K (Fin 0 → K)).prod Q₁)
        ((nondegenerate_zero_finZero K).prod hQ₁) = TauCeti.formClass Q₁ hQ₁ ∧
    TauCeti.formClass (Q₁.prod (0 : QuadraticForm K (Fin 0 → K)))
        (hQ₁.prod (nondegenerate_zero_finZero K)) = TauCeti.formClass Q₁ hQ₁ ∧
    regularFormClassRankHom K (TauCeti.formClass (Q₁.prod Q₂) (hQ₁.prod hQ₂)) =
      Module.finrank K V₁ + Module.finrank K V₂ := by
  refine ⟨formClass_zero_finZero K, TauCeti.formClass_prod Q₁ hQ₁ Q₂ hQ₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [TauCeti.formClass_prod Q₁ hQ₁ Q₂ hQ₂, TauCeti.formClass_prod Q₂ hQ₂ Q₁ hQ₁, add_comm]
  · rw [TauCeti.formClass_prod (Q₁.prod Q₂) (hQ₁.prod hQ₂) Q₃ hQ₃,
      TauCeti.formClass_prod Q₁ hQ₁ Q₂ hQ₂,
      TauCeti.formClass_prod Q₁ hQ₁ (Q₂.prod Q₃) (hQ₂.prod hQ₃),
      TauCeti.formClass_prod Q₂ hQ₂ Q₃ hQ₃, add_assoc]
  · rw [TauCeti.formClass_prod (0 : QuadraticForm K (Fin 0 → K)) (nondegenerate_zero_finZero K)
      Q₁ hQ₁, formClass_zero_finZero, zero_add]
  · rw [TauCeti.formClass_prod Q₁ hQ₁ (0 : QuadraticForm K (Fin 0 → K))
      (nondegenerate_zero_finZero K), formClass_zero_finZero, add_zero]
  · rw [TauCeti.formClass_prod Q₁ hQ₁ Q₂ hQ₂, map_add, regularFormClassRankHom_apply,
      regularFormClassRankHom_apply, TauCeti.rank_formClass, TauCeti.rank_formClass]

/-- The positive-definite Euclidean plane `⟨1, 1⟩` over `ℝ`. -/
noncomputable def realEuclideanPlane : QuadraticForm ℝ (Fin 2 → ℝ) :=
  TauCeti.presentedForm ⟨2, ![1, 1]⟩

/-- Definitional presentation of `realEuclideanPlane`. -/
theorem realEuclideanPlane_def :
    realEuclideanPlane = TauCeti.presentedForm ⟨2, ![1, 1]⟩ := by
  rfl

/-- Explicit coordinate formula for `realEuclideanPlane`. -/
@[simp]
theorem realEuclideanPlane_apply (x : Fin 2 → ℝ) :
    realEuclideanPlane x = x 0 ^ 2 + x 1 ^ 2 := by
  rw [realEuclideanPlane_def, TauCeti.presentedForm_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, one_mul]
  ring

/-- The Euclidean plane over `ℝ` is nondegenerate. -/
theorem realEuclideanPlane_nondegenerate : realEuclideanPlane.Nondegenerate := by
  rw [realEuclideanPlane_def]
  exact TauCeti.nondegenerate_presentedForm ⟨2, ![1, 1]⟩

/-- The Euclidean plane over `ℝ` is anisotropic. -/
theorem realEuclideanPlane_anisotropic : realEuclideanPlane.Anisotropic := by
  intro x hx
  rw [realEuclideanPlane_apply] at hx
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  ext i
  fin_cases i
  · exact hx0
  · exact hx1

/-- The real hyperbolic plane is isotropic, witnessed by `![1, 1]`. -/
theorem realHyperbolicPlane_not_anisotropic :
    ¬ (TauCeti.hyperbolicPlane ℝ).Anisotropic := by
  intro haniso
  have hzero : TauCeti.hyperbolicPlane ℝ ![1, 1] = 0 := by
    rw [TauCeti.hyperbolicPlane_apply]
    norm_num
  have hvec : (![1, 1] : Fin 2 → ℝ) = 0 := haniso ![1, 1] hzero
  have h0 := congrFun hvec 0
  norm_num at h0

/-- Concrete rank-2 non-degeneracy witness over `ℝ`: the Euclidean plane and the hyperbolic plane
both have rank `2` under `regularFormClassRankHom ℝ`, yet define distinct regular form classes. -/
theorem real_rankTwo_euclidean_ne_hyperbolic :
    regularFormClassRankHom ℝ
        (TauCeti.formClass realEuclideanPlane realEuclideanPlane_nondegenerate) = 2 ∧
    regularFormClassRankHom ℝ (TauCeti.hyperbolicClass ℝ) = 2 ∧
    TauCeti.formClass realEuclideanPlane realEuclideanPlane_nondegenerate ≠
      TauCeti.hyperbolicClass ℝ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [regularFormClassRankHom_apply, TauCeti.rank_formClass, Module.finrank_fin_fun]
  · rw [regularFormClassRankHom_apply, TauCeti.rank_hyperbolicClass]
  · intro heq
    rw [← TauCeti.formClass_hyperbolicPlane, TauCeti.formClass_eq_iff] at heq
    rcases heq with ⟨e⟩
    apply realHyperbolicPlane_not_anisotropic
    intro y hy
    have hx : realEuclideanPlane (e.symm y) = 0 := by
      simpa [e.map_app] using hy
    have h0 : e.symm y = 0 := realEuclideanPlane_anisotropic (e.symm y) hx
    simpa using congrArg e h0

/-! ### Block-Orthogonal Stabilization and `StableGeneralLinearGroup` Compatibility -/

/-- Canonical linear equivalence splitting `Fin (m + k) → R` into `(Fin m → R) × (Fin k → R)`
along `Fin.castAdd` and `Fin.natAdd`. -/
def finAddEquivProd (R : Type u) [CommSemiring R] (m k : ℕ) :
    (Fin (m + k) → R) ≃ₗ[R] (Fin m → R) × (Fin k → R) where
  toFun x := (fun i => x (Fin.castAdd k i), fun j => x (Fin.natAdd m j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm
  left_inv x := by
    funext r
    simp only [Function.comp_apply]
    cases hs : finSumFinEquiv.symm r with
    | inl i =>
      have hr : finSumFinEquiv (Sum.inl i) = r := by
        rw [← hs, Equiv.apply_symm_apply]
      simpa [finSumFinEquiv_apply_left] using congrArg x hr
    | inr j =>
      have hr : finSumFinEquiv (Sum.inr j) = r := by
        rw [← hs, Equiv.apply_symm_apply]
      simpa [finSumFinEquiv_apply_right] using congrArg x hr
  right_inv p := by
    ext i
    · simp only [Function.comp_apply, ← finSumFinEquiv_apply_left, Equiv.symm_apply_apply,
        Sum.elim_inl]
    · simp only [Function.comp_apply, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply,
        Sum.elim_inr]

/-- Forward action of `finAddEquivProd`. -/
@[simp]
theorem finAddEquivProd_apply {R : Type u} [CommSemiring R] {m k : ℕ}
    (x : Fin (m + k) → R) :
    finAddEquivProd R m k x =
      (fun i => x (Fin.castAdd k i), fun j => x (Fin.natAdd m j)) := by
  rfl

/-- Inverse action of `finAddEquivProd` on the left summand. -/
@[simp]
theorem finAddEquivProd_symm_castAdd {R : Type u} [CommSemiring R] {m k : ℕ}
    (p : (Fin m → R) × (Fin k → R)) (i : Fin m) :
    (finAddEquivProd R m k).symm p (Fin.castAdd k i) = p.1 i := by
  change Sum.elim p.1 p.2 (finSumFinEquiv.symm (Fin.castAdd k i)) = p.1 i
  rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply, Sum.elim_inl]

/-- Inverse action of `finAddEquivProd` on the right summand. -/
@[simp]
theorem finAddEquivProd_symm_natAdd {R : Type u} [CommSemiring R] {m k : ℕ}
    (p : (Fin m → R) × (Fin k → R)) (j : Fin k) :
    (finAddEquivProd R m k).symm p (Fin.natAdd m j) = p.2 j := by
  change Sum.elim p.1 p.2 (finSumFinEquiv.symm (Fin.natAdd m j)) = p.2 j
  rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply, Sum.elim_inr]

/-- Block-orthogonal sum of two quadratic forms on coordinate spaces `Fin m → R` and `Fin k → R`,
realized on `Fin (m + k) → R`. -/
def blockOrthogonalForm {R : Type u} [CommRing R] {m k : ℕ}
    (Q₁ : QuadraticForm R (Fin m → R)) (Q₂ : QuadraticForm R (Fin k → R)) :
    QuadraticForm R (Fin (m + k) → R) :=
  (Q₁.prod Q₂).comp (finAddEquivProd R m k).toLinearMap

/-- Definitional formula for `blockOrthogonalForm`. -/
theorem blockOrthogonalForm_def {R : Type u} [CommRing R] {m k : ℕ}
    (Q₁ : QuadraticForm R (Fin m → R)) (Q₂ : QuadraticForm R (Fin k → R)) :
    blockOrthogonalForm Q₁ Q₂ = (Q₁.prod Q₂).comp (finAddEquivProd R m k).toLinearMap := by
  rfl

/-- Coordinate evaluation of `blockOrthogonalForm`. -/
@[simp]
theorem blockOrthogonalForm_apply {R : Type u} [CommRing R] {m k : ℕ}
    (Q₁ : QuadraticForm R (Fin m → R)) (Q₂ : QuadraticForm R (Fin k → R))
    (x : Fin (m + k) → R) :
    blockOrthogonalForm Q₁ Q₂ x =
      Q₁ (fun i => x (Fin.castAdd k i)) + Q₂ (fun j => x (Fin.natAdd m j)) := by
  rw [blockOrthogonalForm_def]
  simp [QuadraticMap.comp_apply, QuadraticMap.prod_apply]

/-- Canonical isometry equivalence between `Q₁.prod Q₂` and `blockOrthogonalForm Q₁ Q₂`. -/
def blockOrthogonalIsometryEquiv {R : Type u} [CommRing R] {m k : ℕ}
    (Q₁ : QuadraticForm R (Fin m → R)) (Q₂ : QuadraticForm R (Fin k → R)) :
    (Q₁.prod Q₂).IsometryEquiv (blockOrthogonalForm Q₁ Q₂) where
  toLinearEquiv := (finAddEquivProd R m k).symm
  map_app' p := by
    rw [blockOrthogonalForm_def, QuadraticMap.comp_apply]
    simp

/-- Underlying linear equivalence of `blockOrthogonalIsometryEquiv`. -/
@[simp]
theorem blockOrthogonalIsometryEquiv_toLinearEquiv {R : Type u} [CommRing R] {m k : ℕ}
    (Q₁ : QuadraticForm R (Fin m → R)) (Q₂ : QuadraticForm R (Fin k → R)) :
    (blockOrthogonalIsometryEquiv Q₁ Q₂).toLinearEquiv = (finAddEquivProd R m k).symm := by
  rfl

/-- Block-diagonal orthogonal group homomorphism
`O(Q₁) × O(Q₂) →* O(blockOrthogonalForm Q₁ Q₂)`. -/
def blockOrthogonalHom {R : Type u} [CommRing R] {m k : ℕ}
    (Q₁ : QuadraticForm R (Fin m → R)) (Q₂ : QuadraticForm R (Fin k → R)) :
    TauCeti.QuadraticMap.orthogonalGroup Q₁ × TauCeti.QuadraticMap.orthogonalGroup Q₂ →*
      TauCeti.QuadraticMap.orthogonalGroup (blockOrthogonalForm Q₁ Q₂) :=
  (blockOrthogonalIsometryEquiv Q₁ Q₂).orthogonalGroupCongr.toMonoidHom.comp
    (QuadraticMap.orthogonalGroupProd Q₁ Q₂)

/-- Definitional formula for `blockOrthogonalHom`. -/
theorem blockOrthogonalHom_def {R : Type u} [CommRing R] {m k : ℕ}
    (Q₁ : QuadraticForm R (Fin m → R)) (Q₂ : QuadraticForm R (Fin k → R)) :
    blockOrthogonalHom Q₁ Q₂ =
      (blockOrthogonalIsometryEquiv Q₁ Q₂).orthogonalGroupCongr.toMonoidHom.comp
        (QuadraticMap.orthogonalGroupProd Q₁ Q₂) := by
  rfl

/-- Action of `blockOrthogonalHom` on a vector `x : Fin (m + k) → R`. -/
theorem blockOrthogonalHom_apply {R : Type u} [CommRing R] {m k : ℕ}
    (Q₁ : QuadraticForm R (Fin m → R)) (Q₂ : QuadraticForm R (Fin k → R))
    (g : TauCeti.QuadraticMap.orthogonalGroup Q₁ × TauCeti.QuadraticMap.orthogonalGroup Q₂)
    (x : Fin (m + k) → R) :
    ((blockOrthogonalHom Q₁ Q₂ g :
      (Fin (m + k) → R) ≃ₗ[R] (Fin (m + k) → R)) x) =
      (finAddEquivProd R m k).symm
        ((g.1 : (Fin m → R) ≃ₗ[R] (Fin m → R)) (fun i => x (Fin.castAdd k i)),
         (g.2 : (Fin k → R) ≃ₗ[R] (Fin k → R)) (fun j => x (Fin.natAdd m j))) := by
  rw [blockOrthogonalHom_def]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [QuadraticMap.IsometryEquiv.coe_orthogonalGroupCongr_apply,
    QuadraticMap.orthogonalGroupProd_apply]
  rfl

/-- Coordinate evaluation of `blockOrthogonalHom` on the left block `Fin.castAdd k i`. -/
@[simp]
theorem blockOrthogonalHom_apply_castAdd {R : Type u} [CommRing R] {m k : ℕ}
    (Q₁ : QuadraticForm R (Fin m → R)) (Q₂ : QuadraticForm R (Fin k → R))
    (g : TauCeti.QuadraticMap.orthogonalGroup Q₁ × TauCeti.QuadraticMap.orthogonalGroup Q₂)
    (x : Fin (m + k) → R) (i : Fin m) :
    ((blockOrthogonalHom Q₁ Q₂ g :
      (Fin (m + k) → R) ≃ₗ[R] (Fin (m + k) → R)) x) (Fin.castAdd k i) =
      (g.1 : (Fin m → R) ≃ₗ[R] (Fin m → R)) (fun a => x (Fin.castAdd k a)) i := by
  rw [blockOrthogonalHom_apply, finAddEquivProd_symm_castAdd]

/-- Coordinate evaluation of `blockOrthogonalHom` on the right block `Fin.natAdd m j`. -/
@[simp]
theorem blockOrthogonalHom_apply_natAdd {R : Type u} [CommRing R] {m k : ℕ}
    (Q₁ : QuadraticForm R (Fin m → R)) (Q₂ : QuadraticForm R (Fin k → R))
    (g : TauCeti.QuadraticMap.orthogonalGroup Q₁ × TauCeti.QuadraticMap.orthogonalGroup Q₂)
    (x : Fin (m + k) → R) (j : Fin k) :
    ((blockOrthogonalHom Q₁ Q₂ g :
      (Fin (m + k) → R) ≃ₗ[R] (Fin (m + k) → R)) x) (Fin.natAdd m j) =
      (g.2 : (Fin k → R) ≃ₗ[R] (Fin k → R)) (fun b => x (Fin.natAdd m b)) j := by
  rw [blockOrthogonalHom_apply, finAddEquivProd_symm_natAdd]

/-- `blockOrthogonalHom` is injective. -/
theorem blockOrthogonalHom_injective {R : Type u} [CommRing R] {m k : ℕ}
    (Q₁ : QuadraticForm R (Fin m → R)) (Q₂ : QuadraticForm R (Fin k → R)) :
    Function.Injective (blockOrthogonalHom Q₁ Q₂) := by
  rw [blockOrthogonalHom_def]
  exact (blockOrthogonalIsometryEquiv Q₁ Q₂).orthogonalGroupCongr.injective.comp
    (QuadraticMap.orthogonalGroupProd_injective (Q₁ := Q₁) (Q₂ := Q₂))

private theorem pi_single_castAdd_left {R : Type u} [CommRing R] {m k : ℕ} (i' : Fin m) :
    (fun a : Fin m => (Pi.single (Fin.castAdd k i') (1 : R) : Fin (m + k) → R)
      (Fin.castAdd k a)) = Pi.single i' 1 := by
  funext a
  by_cases h : a = i'
  · subst h
    simp
  · have hne : Fin.castAdd k a ≠ Fin.castAdd k i' := fun hc => h (Fin.castAdd_injective m k hc)
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]

private theorem pi_single_castAdd_right {R : Type u} [CommRing R] {m k : ℕ} (i' : Fin m) :
    (fun b : Fin k => (Pi.single (Fin.castAdd k i') (1 : R) : Fin (m + k) → R)
      (Fin.natAdd m b)) = 0 := by
  funext b
  have hne : Fin.natAdd m b ≠ Fin.castAdd k i' := by
    intro hc
    have hv := congrArg Fin.val hc
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    omega
  simp [Pi.single_eq_of_ne hne]

private theorem pi_single_natAdd_left {R : Type u} [CommRing R] {m k : ℕ} (j' : Fin k) :
    (fun a : Fin m => (Pi.single (Fin.natAdd m j') (1 : R) : Fin (m + k) → R)
      (Fin.castAdd k a)) = 0 := by
  funext a
  have hne : Fin.castAdd k a ≠ Fin.natAdd m j' := by
    intro hc
    have hv := congrArg Fin.val hc
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  simp [Pi.single_eq_of_ne hne]

private theorem pi_single_natAdd_right {R : Type u} [CommRing R] {m k : ℕ} (j' : Fin k) :
    (fun b : Fin k => (Pi.single (Fin.natAdd m j') (1 : R) : Fin (m + k) → R)
      (Fin.natAdd m b)) = Pi.single j' 1 := by
  funext b
  by_cases h : b = j'
  · subst h
    simp
  · have hne : Fin.natAdd m b ≠ Fin.natAdd m j' := fun hc => h (Fin.natAdd_injective k m hc)
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]

private theorem of_cast_reindexGL {R : Type u} [CommRing R] {m n : ℕ} (h : m = n)
    (u : GL (Fin m) R) :
    TauCeti.StableGeneralLinearGroup.of R n ((Equiv.cast (congrArg Fin h)).reindexGL R u) =
      TauCeti.StableGeneralLinearGroup.of R m u := by
  subst h
  change TauCeti.StableGeneralLinearGroup.of R m ((Equiv.refl (Fin m)).reindexGL R u) = _
  rw [Equiv.reindexGL_refl, MulEquiv.refl_apply]

/-- The matrix embedding `QuadraticMap.orthogonalToGeneralLinear` intertwines `blockOrthogonalHom`
with `finSumFinEquiv.reindexGL R ∘ TauCeti.fromBlocksGL`. -/
theorem orthogonalToGeneralLinear_blockOrthogonalHom {R : Type u} [CommRing R] {m k : ℕ}
    (Q₁ : QuadraticForm R (Fin m → R)) (Q₂ : QuadraticForm R (Fin k → R))
    (g : TauCeti.QuadraticMap.orthogonalGroup Q₁ × TauCeti.QuadraticMap.orthogonalGroup Q₂) :
    QuadraticMap.orthogonalToGeneralLinear (blockOrthogonalForm Q₁ Q₂)
        (blockOrthogonalHom Q₁ Q₂ g) =
      finSumFinEquiv.reindexGL R
        (TauCeti.fromBlocksGL
          (QuadraticMap.orthogonalToGeneralLinear Q₁ g.1,
           QuadraticMap.orthogonalToGeneralLinear Q₂ g.2)) := by
  apply Units.ext
  ext r c
  rw [QuadraticMap.orthogonalToGeneralLinear_apply]
  change ((blockOrthogonalHom Q₁ Q₂ g : (Fin (m + k) → R) ≃ₗ[R] (Fin (m + k) → R))
      (Pi.single c 1)) r =
    ((finSumFinEquiv.reindexGL R
      (TauCeti.fromBlocksGL
        (QuadraticMap.orthogonalToGeneralLinear Q₁ g.1,
         QuadraticMap.orthogonalToGeneralLinear Q₂ g.2)) :
      Matrix (Fin (m + k)) (Fin (m + k)) R) r c)
  rw [Equiv.coe_reindexGL, Matrix.submatrix_apply, TauCeti.coe_fromBlocksGL]
  cases hr : finSumFinEquiv.symm r with
  | inl i =>
    have hr' : r = Fin.castAdd k i := by
      have h := congrArg finSumFinEquiv hr
      simpa [finSumFinEquiv_apply_left] using h
    cases hc : finSumFinEquiv.symm c with
    | inl i' =>
      have hc' : c = Fin.castAdd k i' := by
        have h := congrArg finSumFinEquiv hc
        simpa [finSumFinEquiv_apply_left] using h
      rw [hr', hc', blockOrthogonalHom_apply_castAdd, pi_single_castAdd_left,
        Matrix.fromBlocks_apply₁₁]
      exact (QuadraticMap.orthogonalToGeneralLinear_apply Q₁ g.1 i i').symm
    | inr j' =>
      have hc' : c = Fin.natAdd m j' := by
        have h := congrArg finSumFinEquiv hc
        simpa [finSumFinEquiv_apply_right] using h
      rw [hr', hc', blockOrthogonalHom_apply_castAdd, pi_single_natAdd_left,
        Matrix.fromBlocks_apply₁₂, map_zero, Pi.zero_apply, Matrix.zero_apply]
  | inr j =>
    have hr' : r = Fin.natAdd m j := by
      have h := congrArg finSumFinEquiv hr
      simpa [finSumFinEquiv_apply_right] using h
    cases hc : finSumFinEquiv.symm c with
    | inl i' =>
      have hc' : c = Fin.castAdd k i' := by
        have h := congrArg finSumFinEquiv hc
        simpa [finSumFinEquiv_apply_left] using h
      rw [hr', hc', blockOrthogonalHom_apply_natAdd, pi_single_castAdd_right,
        Matrix.fromBlocks_apply₂₁, map_zero, Pi.zero_apply, Matrix.zero_apply]
    | inr j' =>
      have hc' : c = Fin.natAdd m j' := by
        have h := congrArg finSumFinEquiv hc
        simpa [finSumFinEquiv_apply_right] using h
      rw [hr', hc', blockOrthogonalHom_apply_natAdd, pi_single_natAdd_right,
        Matrix.fromBlocks_apply₂₂]
      exact (QuadraticMap.orthogonalToGeneralLinear_apply Q₂ g.2 j j').symm

/-- Stabilizing an orthogonal transformation by `1` on a second orthogonal summand commutes with
`TauCeti.stabilizeGL` and defines the same element of `TauCeti.StableGeneralLinearGroup R`. -/
theorem stabilizeGL_blockOrthogonal_compat {R : Type u} [CommRing R] {m k : ℕ}
    (Q₁ : QuadraticForm R (Fin m → R)) (Q₂ : QuadraticForm R (Fin k → R))
    (g : TauCeti.QuadraticMap.orthogonalGroup Q₁) :
    QuadraticMap.orthogonalToGeneralLinear (blockOrthogonalForm Q₁ Q₂)
        (blockOrthogonalHom Q₁ Q₂ (g, 1)) =
      TauCeti.stabilizeGL R (Nat.le_add_right m k)
        (QuadraticMap.orthogonalToGeneralLinear Q₁ g) ∧
    TauCeti.StableGeneralLinearGroup.of R (m + k)
        (QuadraticMap.orthogonalToGeneralLinear (blockOrthogonalForm Q₁ Q₂)
          (blockOrthogonalHom Q₁ Q₂ (g, 1))) =
      TauCeti.StableGeneralLinearGroup.of R m
        (QuadraticMap.orthogonalToGeneralLinear Q₁ g) := by
  have hstab : QuadraticMap.orthogonalToGeneralLinear (blockOrthogonalForm Q₁ Q₂)
      (blockOrthogonalHom Q₁ Q₂ (g, 1)) =
      TauCeti.stabilizeGL R (Nat.le_add_right m k)
        (QuadraticMap.orthogonalToGeneralLinear Q₁ g) := by
    rw [orthogonalToGeneralLinear_blockOrthogonalHom, map_one,
      TauCeti.stabilizeGL_eq_reindexGL_fromBlocksGL]
  refine ⟨hstab, ?_⟩
  rw [hstab, TauCeti.StableGeneralLinearGroup.of_stabilizeGL]

/-- For regular form presentations `p` and `q`, the block-orthogonal sum of `presentedForm p` and
`presentedForm q` coincides with `presentedForm ⟨p.1 + q.1, Fin.append p.2 q.2⟩`. -/
theorem blockOrthogonalForm_presentedForm_eq {K : Type u} [Field K]
    (p q : TauCeti.RegularFormPresentation K) :
    blockOrthogonalForm (TauCeti.presentedForm p) (TauCeti.presentedForm q) =
      TauCeti.presentedForm ⟨p.1 + q.1, Fin.append p.2 q.2⟩ := by
  ext x
  rw [blockOrthogonalForm_apply, TauCeti.presentedForm_apply, TauCeti.presentedForm_apply,
    TauCeti.presentedForm_apply, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.append_right]

/-- Canonical isometry equivalence between `presentedForm (p.append q)` and
`blockOrthogonalForm (presentedForm p) (presentedForm q)`. -/
def presentedFormAppendIsometryBlock {K : Type u} [Field K]
    (p q : TauCeti.RegularFormPresentation K) :
    (TauCeti.presentedForm (p.append q)).IsometryEquiv
      (blockOrthogonalForm (TauCeti.presentedForm p) (TauCeti.presentedForm q)) :=
  (TauCeti.presentedFormAppendIsometryEquiv p q).trans
    (blockOrthogonalIsometryEquiv (TauCeti.presentedForm p) (TauCeti.presentedForm q))

/-- Stabilization compatibility specialized to appended diagonal presentations `p.append q`. -/
theorem stabilizeGL_presentedForm_append_compat {K : Type u} [Field K]
    (p q : TauCeti.RegularFormPresentation K)
    (g : TauCeti.QuadraticMap.orthogonalGroup (TauCeti.presentedForm p)) :
    let e := (presentedFormAppendIsometryBlock p q).symm
    let hlen : p.1 + q.1 = (p.append q).1 := (TauCeti.RegularFormPresentation.fst_append p q).symm
    QuadraticMap.orthogonalToGeneralLinear (TauCeti.presentedForm (p.append q))
        (e.orthogonalGroupCongr
          (blockOrthogonalHom (TauCeti.presentedForm p) (TauCeti.presentedForm q) (g, 1))) =
      (Equiv.cast (congrArg Fin hlen)).reindexGL K
        (TauCeti.stabilizeGL K (Nat.le_add_right p.1 q.1)
          (QuadraticMap.orthogonalToGeneralLinear (TauCeti.presentedForm p) g)) ∧
    TauCeti.StableGeneralLinearGroup.of K (p.append q).1
        (QuadraticMap.orthogonalToGeneralLinear (TauCeti.presentedForm (p.append q))
          (e.orthogonalGroupCongr
            (blockOrthogonalHom (TauCeti.presentedForm p) (TauCeti.presentedForm q) (g, 1)))) =
      TauCeti.StableGeneralLinearGroup.of K p.1
        (QuadraticMap.orthogonalToGeneralLinear (TauCeti.presentedForm p) g) := by
  intro e hlen
  have hcast : ∀ (r c : Fin (p.append q).1),
      ((e.orthogonalGroupCongr
        (blockOrthogonalHom (TauCeti.presentedForm p) (TauCeti.presentedForm q) (g, 1)) :
        (Fin (p.append q).1 → K) ≃ₗ[K] (Fin (p.append q).1 → K)) (Pi.single c 1)) r =
      ((blockOrthogonalHom (TauCeti.presentedForm p) (TauCeti.presentedForm q) (g, 1) :
        (Fin (p.1 + q.1) → K) ≃ₗ[K] (Fin (p.1 + q.1) → K))
        (Pi.single (Fin.cast hlen.symm c) 1)) (Fin.cast hlen.symm r) := by
    intro r c
    rw [QuadraticMap.IsometryEquiv.coe_orthogonalGroupCongr_apply]
    have he_apply : ∀ (z : Fin (p.1 + q.1) → K) (t : Fin (p.append q).1),
        (e z) t = z (Fin.cast hlen.symm t) := by
      intro z t
      change ((TauCeti.presentedFormAppendIsometryEquiv p q).invFun
        (finAddEquivProd K p.1 q.1 z)) t = z (Fin.cast hlen.symm t)
      rw [TauCeti.presentedFormAppendIsometryEquiv_symm_apply]
      simp only [Function.comp_apply, finAddEquivProd_apply]
      set u : Fin (p.1 + q.1) := Fin.cast (TauCeti.RegularFormPresentation.fst_append p q) t
      refine Fin.addCases (m := p.1) (n := q.1) (fun i => ?_) (fun j => ?_) u
      · simp [Fin.append_left]
      · simp [Fin.append_right]
    have hes_apply : e.symm (Pi.single c 1) = Pi.single (Fin.cast hlen.symm c) 1 := by
      funext u
      change ((finAddEquivProd K p.1 q.1).symm
        (TauCeti.presentedFormAppendIsometryEquiv p q (Pi.single c 1))) u = _
      rw [TauCeti.presentedFormAppendIsometryEquiv_apply]
      refine Fin.addCases (m := p.1) (n := q.1) (fun i => ?_) (fun j => ?_) u
      · rw [finAddEquivProd_symm_castAdd]
        by_cases h : Fin.cast hlen (Fin.castAdd q.1 i) = c
        · subst h
          simp
        · have hne : Fin.castAdd q.1 i ≠ Fin.cast hlen.symm c := by
            intro hc
            apply h
            simpa using congrArg (Fin.cast hlen) hc
          simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
      · rw [finAddEquivProd_symm_natAdd]
        by_cases h : Fin.cast hlen (Fin.natAdd p.1 j) = c
        · subst h
          simp
        · have hne : Fin.natAdd p.1 j ≠ Fin.cast hlen.symm c := by
            intro hc
            apply h
            simpa using congrArg (Fin.cast hlen) hc
          simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
    rw [he_apply, hes_apply]
  have hmat : QuadraticMap.orthogonalToGeneralLinear (TauCeti.presentedForm (p.append q))
      (e.orthogonalGroupCongr
        (blockOrthogonalHom (TauCeti.presentedForm p) (TauCeti.presentedForm q) (g, 1))) =
      (Equiv.cast (congrArg Fin hlen)).reindexGL K
        (TauCeti.stabilizeGL K (Nat.le_add_right p.1 q.1)
          (QuadraticMap.orthogonalToGeneralLinear (TauCeti.presentedForm p) g)) := by
    apply Units.ext
    ext r c
    rw [QuadraticMap.orthogonalToGeneralLinear_apply, hcast]
    have hcomp := (stabilizeGL_blockOrthogonal_compat
      (TauCeti.presentedForm p) (TauCeti.presentedForm q) g).1
    have hEntry := congrArg
      (fun M : GL (Fin (p.1 + q.1)) K =>
        (M : Matrix (Fin (p.1 + q.1)) (Fin (p.1 + q.1)) K)
          (Fin.cast hlen.symm r) (Fin.cast hlen.symm c)) hcomp
    rw [QuadraticMap.orthogonalToGeneralLinear_apply] at hEntry
    rw [hEntry]
    change _ = ((Equiv.cast (congrArg Fin hlen)).reindexGL K
      (TauCeti.stabilizeGL K (Nat.le_add_right p.1 q.1)
        (QuadraticMap.orthogonalToGeneralLinear (TauCeti.presentedForm p) g)) :
      Matrix (Fin (p.append q).1) (Fin (p.append q).1) K) r c
    rw [Equiv.coe_reindexGL, Matrix.submatrix_apply]
    have hcast_eq : ∀ {a b : ℕ} (h : a = b) (x : Fin b),
        Fin.cast h.symm x = (Equiv.cast (congrArg Fin h)).symm x := by
      intro a b h x
      subst h
      rfl
    rw [hcast_eq hlen r, hcast_eq hlen c]
  refine ⟨hmat, ?_⟩
  rw [hmat, of_cast_reindexGL hlen, TauCeti.StableGeneralLinearGroup.of_stabilizeGL]

/-- Hyperbolic stabilization compatibility: stabilizing `Q₁` by `TauCeti.hyperbolicPlane R`
intertwines with `TauCeti.stabilizeGL R (Nat.le_add_right m 2)` and preserves the class in
`TauCeti.StableGeneralLinearGroup R`. -/
theorem stabilizeGL_hyperbolicPlane_compat {R : Type u} [CommRing R] [Invertible (2 : R)]
    {m : ℕ} (Q₁ : QuadraticForm R (Fin m → R))
    (g : TauCeti.QuadraticMap.orthogonalGroup Q₁) :
    QuadraticMap.orthogonalToGeneralLinear (blockOrthogonalForm Q₁ (TauCeti.hyperbolicPlane R))
        (blockOrthogonalHom Q₁ (TauCeti.hyperbolicPlane R) (g, 1)) =
      TauCeti.stabilizeGL R (Nat.le_add_right m 2)
        (QuadraticMap.orthogonalToGeneralLinear Q₁ g) ∧
    TauCeti.StableGeneralLinearGroup.of R (m + 2)
        (QuadraticMap.orthogonalToGeneralLinear
          (blockOrthogonalForm Q₁ (TauCeti.hyperbolicPlane R))
          (blockOrthogonalHom Q₁ (TauCeti.hyperbolicPlane R) (g, 1))) =
      TauCeti.StableGeneralLinearGroup.of R m
        (QuadraticMap.orthogonalToGeneralLinear Q₁ g) :=
  stabilizeGL_blockOrthogonal_compat Q₁ (TauCeti.hyperbolicPlane R) g

/-- Standard first isotropic basis vector `(1/2, 1/2)` of `TauCeti.hyperbolicPlane R`. -/
def hyperbolicStdU (R : Type u) [CommRing R] [Invertible (2 : R)] : Fin 2 → R :=
  ![⅟(2 : R), ⅟(2 : R)]

/-- Standard second isotropic basis vector `(1/2, -1/2)` of `TauCeti.hyperbolicPlane R`. -/
def hyperbolicStdV (R : Type u) [CommRing R] [Invertible (2 : R)] : Fin 2 → R :=
  ![⅟(2 : R), -⅟(2 : R)]

/-- The first standard hyperbolic vector is isotropic. -/
theorem hyperbolicPlane_hyperbolicStdU (R : Type u) [CommRing R] [Invertible (2 : R)] :
    TauCeti.hyperbolicPlane R (hyperbolicStdU R) = 0 := by
  rw [TauCeti.hyperbolicPlane_apply, hyperbolicStdU]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self]

/-- The second standard hyperbolic vector is isotropic. -/
theorem hyperbolicPlane_hyperbolicStdV (R : Type u) [CommRing R] [Invertible (2 : R)] :
    TauCeti.hyperbolicPlane R (hyperbolicStdV R) = 0 := by
  rw [TauCeti.hyperbolicPlane_apply, hyperbolicStdV]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq, sub_self]

/-- The standard hyperbolic vectors pair to `1` under the polar form of `hyperbolicPlane R`. -/
theorem polar_hyperbolicPlane_stdUV (R : Type u) [CommRing R] [Invertible (2 : R)] :
    QuadraticMap.polar (TauCeti.hyperbolicPlane R) (hyperbolicStdU R) (hyperbolicStdV R) = 1 := by
  rw [TauCeti.polar_hyperbolicPlane, hyperbolicStdU, hyperbolicStdV]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, sub_neg_eq_add]
  have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self (2 : R)
  calc
    2 * (⅟(2 : R) * ⅟(2 : R) + ⅟(2 : R) * ⅟(2 : R))
        = (2 * ⅟(2 : R)) * (2 * ⅟(2 : R)) := by ring
    _ = 1 := by rw [h2, one_mul]

/-- The split torus `TauCeti.QuadraticMap.hyperbolicPairTorus` on the hyperbolic summand embeds
block-diagonally into `GL(Fin (m + 2), R)` and has determinant `1` on the hyperbolic block. -/
theorem hyperbolicPairTorus_blockOrthogonal_compat {R : Type u} [CommRing R]
    [Invertible (2 : R)] {m : ℕ} (Q₁ : QuadraticForm R (Fin m → R))
    (g : TauCeti.QuadraticMap.orthogonalGroup Q₁) (t : Rˣ) :
    let hT := TauCeti.QuadraticMap.hyperbolicPairTorus (TauCeti.hyperbolicPlane R)
      (hyperbolicPlane_hyperbolicStdU R) (hyperbolicPlane_hyperbolicStdV R)
      (polar_hyperbolicPlane_stdUV R)
    QuadraticMap.orthogonalToGeneralLinear (blockOrthogonalForm Q₁ (TauCeti.hyperbolicPlane R))
        (blockOrthogonalHom Q₁ (TauCeti.hyperbolicPlane R) (g, hT t)) =
      finSumFinEquiv.reindexGL R
        (TauCeti.fromBlocksGL
          (QuadraticMap.orthogonalToGeneralLinear Q₁ g,
           QuadraticMap.orthogonalToGeneralLinear (TauCeti.hyperbolicPlane R) (hT t))) ∧
    QuadraticMap.orthogonalDet (blockOrthogonalForm Q₁ (TauCeti.hyperbolicPlane R))
        (blockOrthogonalHom Q₁ (TauCeti.hyperbolicPlane R) (g, hT t)) =
      QuadraticMap.orthogonalDet Q₁ g := by
  intro hT
  refine ⟨orthogonalToGeneralLinear_blockOrthogonalHom Q₁ (TauCeti.hyperbolicPlane R)
    (g, hT t), ?_⟩
  rw [blockOrthogonalHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    QuadraticMap.IsometryEquiv.orthogonalDet_orthogonalGroupCongr,
    QuadraticMap.orthogonalDet_apply, QuadraticMap.det_orthogonalGroupProd,
    ← QuadraticMap.orthogonalDet_apply, ← QuadraticMap.orthogonalDet_apply]
  have hdetT : QuadraticMap.orthogonalDet (TauCeti.hyperbolicPlane R) (hT t) = 1 := by
    rw [QuadraticMap.orthogonalDet_apply]
    exact (TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.mp
      (TauCeti.QuadraticMap.hyperbolicPairTorus_mem_specialOrthogonalGroup
        (Q := TauCeti.hyperbolicPlane R)
        (hyperbolicPlane_hyperbolicStdU R) (hyperbolicPlane_hyperbolicStdV R)
        (polar_hyperbolicPlane_stdUV R) t)).2
  rw [hdetT, mul_one]

/-! ### Stabilized Determinant, Abelianization Factorization, and Real Witnesses -/

/-- The determinant homomorphism on `TauCeti.StableGeneralLinearGroup R`, constructed via the
direct-limit universal property `TauCeti.StableGeneralLinearGroup.lift`. -/
noncomputable def stableDetHom (R : Type u) [CommRing R] :
    TauCeti.StableGeneralLinearGroup R →* Rˣ :=
  TauCeti.StableGeneralLinearGroup.lift
    (fun _ => Matrix.GeneralLinearGroup.det)
    (fun _ _ h u => TauCeti.det_stabilizeGL h u)

/-- Definitional formula for `stableDetHom`. -/
theorem stableDetHom_def (R : Type u) [CommRing R] :
    stableDetHom R =
      TauCeti.StableGeneralLinearGroup.lift
        (fun _ => Matrix.GeneralLinearGroup.det)
        (fun _ _ h u => TauCeti.det_stabilizeGL h u) := by
  rfl

/-- Evaluation of `stableDetHom` on a finite-rank matrix image `of R n u`. -/
@[simp]
theorem stableDetHom_of {R : Type u} [CommRing R] (n : ℕ) (u : GL (Fin n) R) :
    stableDetHom R (TauCeti.StableGeneralLinearGroup.of R n u) =
      Matrix.GeneralLinearGroup.det u :=
  TauCeti.StableGeneralLinearGroup.lift_of _ _ n u

/-- The determinant homomorphism on `TauCeti.AlgebraicK1 R`, defined by factoring `stableDetHom R`
through the abelianization universal property `Group.Abelianization.lift`. -/
noncomputable def abDetHom (R : Type u) [CommRing R] :
    TauCeti.AlgebraicK1 R →* Rˣ :=
  Group.Abelianization.lift (stableDetHom R)

/-- Definitional formula for `abDetHom`. -/
theorem abDetHom_def (R : Type u) [CommRing R] :
    abDetHom R = Group.Abelianization.lift (stableDetHom R) := by
  rfl

/-- Evaluation of `abDetHom` on `Group.Abelianization.of x`. -/
@[simp]
theorem abDetHom_of {R : Type u} [CommRing R] (x : TauCeti.StableGeneralLinearGroup R) :
    abDetHom R (Group.Abelianization.of x) = stableDetHom R x :=
  Group.Abelianization.lift_apply_of (stableDetHom R) x

/-- Agreement of `stableDetHom` on embedded orthogonal transformations with
`QuadraticMap.orthogonalDet`. -/
theorem stableDetHom_orthogonalToGeneralLinear {R : Type u} [CommRing R] {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    stableDetHom R
        (TauCeti.StableGeneralLinearGroup.of R n (QuadraticMap.orthogonalToGeneralLinear Q g)) =
      QuadraticMap.orthogonalDet Q g := by
  rw [stableDetHom_of]
  apply Units.ext
  change ((QuadraticMap.orthogonalToGeneralLinear Q g : Matrix (Fin n) (Fin n) R).det) =
    (QuadraticMap.orthogonalDet Q g : R)
  rw [QuadraticMap.coe_orthogonalToGeneralLinear, LinearMap.det_toMatrix',
    QuadraticMap.orthogonalDet_apply, LinearEquiv.coe_det]

/-- Exact factorization theorem for the stabilized determinant on `StableGeneralLinearGroup R` and
`AlgebraicK1 R`:
1. `abDetHom R ∘ Group.Abelianization.of = stableDetHom R`.
2. `stableDetHom R` is the unique homomorphism agreeing with `GeneralLinearGroup.det` on every
   `StableGeneralLinearGroup.of R n`.
3. `abDetHom R` is the unique homomorphism factoring `stableDetHom R` through
   `Group.Abelianization.of`.
4. The stable elementary subgroup lies in the kernel of `stableDetHom R`.
5. On every matrix generator `u : GL (Fin n) R`, `abDetHom R` agrees with
   `TauCeti.AlgebraicK1.det R`.
6. On embedded orthogonal groups, both `abDetHom R` and `TauCeti.AlgebraicK1.det R` agree with
   `QuadraticMap.orthogonalDet`. -/
theorem stableGL_abDetHom_factorization (R : Type u) [CommRing R] :
    (abDetHom R).comp Group.Abelianization.of = stableDetHom R ∧
    (∀ f : TauCeti.StableGeneralLinearGroup R →* Rˣ,
      (∀ n (u : GL (Fin n) R),
        f (TauCeti.StableGeneralLinearGroup.of R n u) = Matrix.GeneralLinearGroup.det u) →
      f = stableDetHom R) ∧
    (∀ h : TauCeti.AlgebraicK1 R →* Rˣ,
      h.comp Group.Abelianization.of = stableDetHom R → h = abDetHom R) ∧
    TauCeti.StableGeneralLinearGroup.elementarySubgroup R ≤ (stableDetHom R).ker ∧
    (∀ n (u : GL (Fin n) R),
      abDetHom R (Group.Abelianization.of (TauCeti.StableGeneralLinearGroup.of R n u)) =
        TauCeti.AlgebraicK1.det R (TauCeti.AlgebraicK1.mk R n u)) ∧
    (∀ {n : ℕ} (Q : QuadraticForm R (Fin n → R)) (g : TauCeti.QuadraticMap.orthogonalGroup Q),
      abDetHom R
          (Group.Abelianization.of
            (TauCeti.StableGeneralLinearGroup.of R n
              (QuadraticMap.orthogonalToGeneralLinear Q g))) =
        QuadraticMap.orthogonalDet Q g ∧
      TauCeti.AlgebraicK1.det R
          (TauCeti.AlgebraicK1.mk R n (QuadraticMap.orthogonalToGeneralLinear Q g)) =
        QuadraticMap.orthogonalDet Q g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact MonoidHom.ext fun x => abDetHom_of x
  · intro f hf
    apply TauCeti.StableGeneralLinearGroup.hom_ext
    intro n
    exact MonoidHom.ext fun u => (hf n u).trans (stableDetHom_of n u).symm
  · intro h hh
    exact MonoidHom.ext fun _ =>
      Group.Abelianization.lift_unique (stableDetHom R) h
        (fun x => DFunLike.congr_fun hh x)
  · intro x hx
    rw [MonoidHom.mem_ker]
    rw [TauCeti.StableGeneralLinearGroup.mem_elementarySubgroup_iff] at hx
    rcases hx with ⟨n, u, hu, rfl⟩
    rw [stableDetHom_of]
    exact TauCeti.elementarySubgroup_le_ker_det hu
  · intro n u
    rw [abDetHom_of, stableDetHom_of, TauCeti.AlgebraicK1.det_mk]
  · intro n Q g
    refine ⟨?_, ?_⟩
    · rw [abDetHom_of]
      exact stableDetHom_orthogonalToGeneralLinear Q g
    · rw [TauCeti.AlgebraicK1.det_mk, ← stableDetHom_of (R := R) n]
      exact stableDetHom_orthogonalToGeneralLinear Q g

-- Non-degenerate positive example on `TauCeti.hyperbolicPlane ℝ`: the negation isometry `-I` is
-- nontrivial, has orthogonal determinant `1`, has stable determinant `1`, and embeds into the
-- stable elementary subgroup `StableGeneralLinearGroup.elementarySubgroup ℝ`.
example :
    let H := TauCeti.hyperbolicPlane ℝ
    let g := QuadraticMap.negOrthogonal H
    g ≠ 1 ∧
    QuadraticMap.orthogonalDet H g = 1 ∧
    stableDetHom ℝ
        (TauCeti.StableGeneralLinearGroup.of ℝ 2 (QuadraticMap.orthogonalToGeneralLinear H g)) =
      1 ∧
    TauCeti.StableGeneralLinearGroup.of ℝ 2 (QuadraticMap.orthogonalToGeneralLinear H g) ∈
      TauCeti.StableGeneralLinearGroup.elementarySubgroup ℝ := by
  intro H g
  have hne : g ≠ 1 := QuadraticMap.negOrthogonal_ne_one (Q := H)
  have hdet : QuadraticMap.orthogonalDet H g = 1 := by
    apply Units.ext
    rw [QuadraticMap.orthogonalDet_apply, QuadraticMap.coe_negOrthogonal,
      LinearEquiv.coe_det, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
    have hmat : ∀ i j : Fin 2,
        LinearMap.toMatrix' (LinearEquiv.neg ℝ : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)).toLinearMap i j =
          if i = j then (-1 : ℝ) else 0 := by
      intro i j
      rw [LinearMap.toMatrix'_apply]
      change (-(Pi.single j (1 : ℝ) : Fin 2 → ℝ)) i = if i = j then -1 else 0
      by_cases h : i = j
      · subst h
        simp
      · simp [h]
    simp [hmat]
  have hstable : stableDetHom ℝ
      (TauCeti.StableGeneralLinearGroup.of ℝ 2 (QuadraticMap.orthogonalToGeneralLinear H g)) =
      1 := by
    rw [stableDetHom_orthogonalToGeneralLinear, hdet]
  have helem : TauCeti.StableGeneralLinearGroup.of ℝ 2
      (QuadraticMap.orthogonalToGeneralLinear H g) ∈
      TauCeti.StableGeneralLinearGroup.elementarySubgroup ℝ := by
    apply TauCeti.StableGeneralLinearGroup.of_mem_elementarySubgroup
    rw [TauCeti.elementarySubgroup_eq_ker_det_of_field, MonoidHom.mem_ker]
    rw [← stableDetHom_of (R := ℝ) 2]
    exact hstable
  exact ⟨hne, hdet, hstable, helem⟩

/-- Invertibility witness for `TauCeti.hyperbolicPlane ℝ ![1, 0] = 1`. -/
@[instance_reducible]
def realHyperbolicPlaneE0Invertible :
    Invertible (TauCeti.hyperbolicPlane ℝ ![1, 0]) where
  invOf := 1
  invOf_mul_self := by
    rw [TauCeti.hyperbolicPlane_apply]
    norm_num
  mul_invOf_self := by
    rw [TauCeti.hyperbolicPlane_apply]
    norm_num

/-- Reflection in the unit vector `![1, 0]` on `TauCeti.hyperbolicPlane ℝ`. -/
noncomputable def realHyperbolicReflection :
    TauCeti.QuadraticMap.orthogonalGroup (TauCeti.hyperbolicPlane ℝ) :=
  @TauCeti.QuadraticMap.reflectionOrthogonal ℝ (Fin 2 → ℝ) _ _ _
    (TauCeti.hyperbolicPlane ℝ) ![1, 0] realHyperbolicPlaneE0Invertible

/-- Definitional formula for `realHyperbolicReflection`. -/
theorem realHyperbolicReflection_def :
    realHyperbolicReflection =
      @TauCeti.QuadraticMap.reflectionOrthogonal ℝ (Fin 2 → ℝ) _ _ _
        (TauCeti.hyperbolicPlane ℝ) ![1, 0] realHyperbolicPlaneE0Invertible := by
  rfl

-- Non-degenerate negative example on `TauCeti.hyperbolicPlane ℝ`: reflection in `![1, 0]` has
-- orthogonal determinant `-1 ≠ 1`, so its image in `StableGeneralLinearGroup ℝ` lies outside
-- `StableGeneralLinearGroup.elementarySubgroup ℝ` and defines a nontrivial class in
-- `AlgebraicK1 ℝ`.
example :
    let H := TauCeti.hyperbolicPlane ℝ
    let r := realHyperbolicReflection
    QuadraticMap.orthogonalDet H r = -1 ∧
    stableDetHom ℝ
        (TauCeti.StableGeneralLinearGroup.of ℝ 2 (QuadraticMap.orthogonalToGeneralLinear H r)) =
      -1 ∧
    TauCeti.StableGeneralLinearGroup.of ℝ 2 (QuadraticMap.orthogonalToGeneralLinear H r) ∉
      TauCeti.StableGeneralLinearGroup.elementarySubgroup ℝ ∧
    TauCeti.AlgebraicK1.mk ℝ 2 (QuadraticMap.orthogonalToGeneralLinear H r) ≠ 1 ∧
    Group.Abelianization.of
        (TauCeti.StableGeneralLinearGroup.of ℝ 2 (QuadraticMap.orthogonalToGeneralLinear H r)) ≠
      1 := by
  intro H r
  have hdet : QuadraticMap.orthogonalDet H r = -1 := by
    rw [show r = @TauCeti.QuadraticMap.reflectionOrthogonal ℝ (Fin 2 → ℝ) _ _ _
      H ![1, 0] realHyperbolicPlaneE0Invertible from realHyperbolicReflection_def]
    exact @QuadraticMap.orthogonalDet_reflectionOrthogonal ℝ (Fin 2 → ℝ) _ _ _
      H ![1, 0] realHyperbolicPlaneE0Invertible _ _
  have hstable : stableDetHom ℝ
      (TauCeti.StableGeneralLinearGroup.of ℝ 2 (QuadraticMap.orthogonalToGeneralLinear H r)) =
      -1 := by
    rw [stableDetHom_orthogonalToGeneralLinear, hdet]
  have hneg_ne_one : (-1 : ℝˣ) ≠ 1 := by
    intro h
    have hv := congrArg Units.val h
    norm_num at hv
  have hnotElem : TauCeti.StableGeneralLinearGroup.of ℝ 2
      (QuadraticMap.orthogonalToGeneralLinear H r) ∉
      TauCeti.StableGeneralLinearGroup.elementarySubgroup ℝ := by
    intro hmem
    have hker := (stableGL_abDetHom_factorization ℝ).2.2.2.1 hmem
    rw [MonoidHom.mem_ker, hstable] at hker
    exact hneg_ne_one hker
  have hneK1 : TauCeti.AlgebraicK1.mk ℝ 2 (QuadraticMap.orthogonalToGeneralLinear H r) ≠ 1 := by
    intro h1
    have hd := congrArg (TauCeti.AlgebraicK1.det ℝ) h1
    rw [TauCeti.AlgebraicK1.det_mk, map_one, ← stableDetHom_of (R := ℝ) 2, hstable] at hd
    exact hneg_ne_one hd
  have hneAb : Group.Abelianization.of
      (TauCeti.StableGeneralLinearGroup.of ℝ 2 (QuadraticMap.orthogonalToGeneralLinear H r)) ≠
      1 := by
    intro h1
    have hd := congrArg (abDetHom ℝ) h1
    rw [abDetHom_of, map_one, hstable] at hd
    exact hneg_ne_one hd
  exact ⟨hdet, hstable, hnotElem, hneK1, hneAb⟩

end PaperLib.LinearAlgebra.QuadraticForm
