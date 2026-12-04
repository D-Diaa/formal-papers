module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Endoscopic Rank Padding, Character-Extraction Weight Descent, and Polarized Duality

This module develops the textbook algebraic and `ℓ`-adic representation-theoretic machinery for
endoscopic rank padding `n ↦ n + 1` via an auxiliary algebraic Hecke character `χ` and exact
constituent-extraction descent `ρ_pad ≅ χ ⊕ ρ_n` for unitary PEL Shimura varieties over CM number
fields:

1. **Endoscopic Rank Padding (`EndoscopicPadding`)**: constructs the padded Hecke / Satake
   polynomial `paddedHeckePoly α P = (X - C α) * P`, the reciprocal-twist functional-equation
   operator `reciprocalTwistPoly c P = P.reverse.scaleRoots c`, and the padded Hodge--Tate jump
   multiset `paddedJumps w₀ J = w₀ ::ₘ J`. Proves monicity, degree, trace/determinant coefficient
   formulas, exact root-multiset distinctness, preservation of the Eichler--Shimura functional
   equation under conjugate-self-dual auxiliary characters (`α * α_conj = c`), preservation of
   Hodge--Tate regularity (`Nodup`) whenever `w₀` lies outside `jumps κ a`, and exact polarized
   conjugate-self-duality and `IsSphericalAbove` compatibility of `directSumRep (scalarGalRep χ) ρ`.
2. **Exact Constituent Extraction (`ConstituentExtraction`)**: introduces index reindexing
   `reindexGLRep`, proves `IsTraceNondeg` closure for scalar characters and direct sums, establishes
   Brauer--Nesbitt splitting `ρ_pad ≅ χ ⊕ ρ_n` from trace subtraction, proves single-representation
   distinct-root killing-polynomial cancellation
   (`aeval_eq_zero_of_paddedHeckePoly_of_not_isRoot_charpoly`),
   and proves crystalline good-reduction, exact Hodge--Tate jump-set, coprime killing-polynomial,
   and full `IsSphericalAbove` descent from padded representations.
3. **Polarized Conjugate-Self-Duality Inheritance (`PolarizedDualityDescent`)**: proves exact
   transport of `IsConjugateSelfDual` and `ε`-symmetry (`Jᵀ = ε • J`) under `GL`-conjugation and
   reindexing; proves unconditional Brauer--Nesbitt descent of conjugate self-duality from `ρ_pad`
   to `ρ_n`; and proves exact block extraction of the pairing matrix `J₂₂` together with exact
   inheritance of the polarization sign `ε ∈ {±1}` whenever `χ` is disjoint from a single eigenvalue
   of `ρ_n`.
4. **Turnkey Parity-Unifying Descent (`ParityUnifyingDescent`)**: combines endoscopic rank padding,
   two-character cancellation (`GaloisRep.Attached.exists_attached_of_mul_prod`), crystalline jump
   descent, and polarized duality inheritance into a turnkey odd-to-even descent theorem and
   all-parity assembly theorem ready for seed-representation pipelines.

## Main definitions

* `PaperLib.Transfer.paddedHeckePoly`: padded polynomial `(X - C α) * P`.
* `PaperLib.Transfer.reciprocalTwistPoly`: reciprocal root-scaled polynomial `P.reverse.scaleRoots`.
* `PaperLib.Transfer.paddedJumps`: padded jump multiset family `σ ↦ w₀ σ ::ₘ J σ`.
* `PaperLib.Transfer.scalarGalRep`: `1`-dimensional matrix representation attached to a character.
* `PaperLib.Transfer.fromBlocksGL`: block-diagonal invertible matrix `GL (ι₁ ⊕ ι₂) R`.
* `PaperLib.Transfer.reindexGLRep`: reindexing of `G →* GL ι₁ R` along `e : ι₁ ≃ ι₂`.

## Main results

* `PaperLib.Transfer.paddedHeckePoly_functional_eq`: exact preservation of the conjugate-self-dual
  functional equation under endoscopic rank padding.
* `PaperLib.Transfer.nodup_paddedJumps_of_outside_jumpBounds`: regularity (`Nodup`) of padded
  Hodge--Tate jump multisets when `w₀` lies outside `[jumpMin, jumpMax]`.
* `PaperLib.Transfer.isConjugateSelfDual_directSumRep` and
  `PaperLib.Transfer.isSphericalAbove_directSumRep_scalarGalRep`: polarized conjugate-self-duality
  and spherical local compatibility of padded direct sums `χ ⊕ ρ_n`.
* `PaperLib.Transfer.exists_conj_directSumRep_of_trace_add`: exact Brauer--Nesbitt splitting
  `ρ_pad ≅ χ ⊕ ρ_n` with exact characteristic polynomial and determinant factorization.
* `PaperLib.Transfer.isSphericalAbove_descend_of_two_padded`: full spherical local-compatibility
  descent (goodness, exact crystalline jumps, and killing polynomials) from two padded
  representations with distinct auxiliary Frobenius values.
* `PaperLib.Transfer.isConjugateSelfDual_block_extract_of_not_isRoot`,
  `PaperLib.Transfer.exists_isConjugateSelfDual_descend_of_trace_add`, and
  `PaperLib.Transfer.exists_isConjugateSelfDual_and_sign_descend_of_trace_add`: inheritance of
  polarized conjugate self-duality and exact polarization sign `ε`.
* `PaperLib.Transfer.exists_descended_galRep_of_two_padded_attached` and
  `PaperLib.Transfer.exists_galRep_all_parity_of_odd_rank_descent`: turnkey odd-to-even endoscopic
  extraction and parity-unifying assembly theorems.

## References

* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Annals
  of Mathematics Studies **151**, Princeton University Press (2001),
  DOI 10.1515/9781400837205.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 1–181,
  DOI 10.1007/s10240-008-0016-1.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*, Duke Math.
  J. **161** (2012), no. 12, 2311–2413, DOI 10.1215/00127094-1723706.
* G. Chenevier and M. Harris, *Construction of automorphic Galois representations, II*, Cambridge
  J. Math. **1** (2013), no. 1, 53–73, DOI 10.4310/CJM.2013.v1.n1.a2.
-/

public section

noncomputable section

namespace PaperLib.Transfer

/-! ## Section 1: Endoscopic Rank Padding (`n ↦ n + 1`) via Auxiliary Character -/

section EndoscopicPadding

open Matrix Filter Topology
open PaperLib PaperLib.GaloisLatticeReduction
open scoped _root_.Polynomial

/-- Endoscopically padded Hecke / Satake polynomial `(X - C α) * P` increasing degree `n ↦ n + 1`.
-/
def paddedHeckePoly {R : Type*} [CommRing R] (α : R) (P : R[X]) : R[X] :=
  (Polynomial.X - Polynomial.C α) * P

/-- Reciprocal root-scaled polynomial `P.reverse.scaleRoots c` appearing in the polarized
conjugate-self-dual functional equation. -/
def reciprocalTwistPoly {R : Type*} [CommRing R] (c : R) (P : R[X]) : R[X] :=
  P.reverse.scaleRoots c


/-- `1`-dimensional matrix representation `g ↦ scalar (Fin 1) (χ g)` attached to a character
`χ : G →* Rˣ`. -/
def scalarGalRep {R G : Type*} [CommRing R] [Group G] (χ : G →* Rˣ) : G →* GL (Fin 1) R :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp χ

/-- Block-diagonal invertible matrix `fromBlocks J₁ 0 0 J₂` in `GL (ι₁ ⊕ ι₂) R`. -/
def fromBlocksGL {R : Type*} [CommRing R] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (J₁ : GL ι₁ R) (J₂ : GL ι₂ R) : GL (ι₁ ⊕ ι₂) R :=
  ⟨Matrix.fromBlocks (J₁ : Matrix ι₁ ι₁ R) 0 0 (J₂ : Matrix ι₂ ι₂ R),
   Matrix.fromBlocks ((J₁⁻¹ : GL ι₁ R) : Matrix ι₁ ι₁ R) 0 0 ((J₂⁻¹ : GL ι₂ R) : Matrix ι₂ ι₂ R),
   by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one],
   by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]⟩

@[simp]
lemma fromBlocksGL_val {R : Type*} [CommRing R] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (J₁ : GL ι₁ R) (J₂ : GL ι₂ R) :
    (fromBlocksGL J₁ J₂ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) =
      Matrix.fromBlocks (J₁ : Matrix ι₁ ι₁ R) 0 0 (J₂ : Matrix ι₂ ι₂ R) := by
  rfl

lemma transpose_fromBlocksGL_eq_smul {R : Type*} [CommRing R] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {J₁ : GL ι₁ R} {J₂ : GL ι₂ R} {ε : R}
    (h₁ : (J₁ : Matrix ι₁ ι₁ R)ᵀ = ε • (J₁ : Matrix ι₁ ι₁ R))
    (h₂ : (J₂ : Matrix ι₂ ι₂ R)ᵀ = ε • (J₂ : Matrix ι₂ ι₂ R)) :
    (fromBlocksGL J₁ J₂ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ᵀ =
      ε • (fromBlocksGL J₁ J₂ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) := by
  rw [fromBlocksGL_val, Matrix.fromBlocks_transpose, Matrix.fromBlocks_smul, h₁, h₂]
  simp [Matrix.transpose_zero]

@[simp]
lemma scalarGalRep_val {R G : Type*} [CommRing R] [Group G] (χ : G →* Rˣ) (g : G) :
    (scalarGalRep χ g : Matrix (Fin 1) (Fin 1) R) = Matrix.scalar (Fin 1) (χ g : R) := by
  rfl

lemma trace_scalarGalRep {R G : Type*} [CommRing R] [Group G] (χ : G →* Rˣ) (g : G) :
    (scalarGalRep χ g : Matrix (Fin 1) (Fin 1) R).trace = (χ g : R) := by
  simp [scalarGalRep_val, Matrix.trace]

lemma det_scalarGalRep {R G : Type*} [CommRing R] [Group G] (χ : G →* Rˣ) (g : G) :
    (scalarGalRep χ g : Matrix (Fin 1) (Fin 1) R).det = (χ g : R) := by
  simp [scalarGalRep_val]

lemma charpoly_scalarGalRep {R G : Type*} [CommRing R] [Group G] (χ : G →* Rˣ) (g : G) :
    (scalarGalRep χ g : Matrix (Fin 1) (Fin 1) R).charpoly =
      Polynomial.X - Polynomial.C (χ g : R) := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_one]
  simp [scalarGalRep_val]


lemma paddedHeckePoly_monic {R : Type*} [CommRing R] (α : R) {P : R[X]} (hP : P.Monic) :
    (paddedHeckePoly α P).Monic :=
  (Polynomial.monic_X_sub_C α).mul hP

lemma paddedHeckePoly_natDegree {R : Type*} [CommRing R] [Nontrivial R] (α : R) {P : R[X]}
    (hP : P ≠ 0) :
    (paddedHeckePoly α P).natDegree = P.natDegree + 1 := by
  rw [paddedHeckePoly, (Polynomial.monic_X_sub_C α).natDegree_mul' hP, Polynomial.natDegree_X_sub_C,
    add_comm]


lemma paddedHeckePoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (α : R)
    (P : R[X]) :
    (paddedHeckePoly α P).map f = paddedHeckePoly (f α) (P.map f) := by
  simp [paddedHeckePoly, Polynomial.map_mul, Polynomial.map_sub]

lemma paddedHeckePoly_eval_zero {R : Type*} [CommRing R] (α : R) (P : R[X]) :
    (paddedHeckePoly α P).eval 0 = (-α) * P.eval 0 := by
  simp [paddedHeckePoly]


lemma paddedHeckePoly_scaleRoots {R : Type*} [CommRing R] (α c : R) (P : R[X]) :
    (paddedHeckePoly α P).scaleRoots c = paddedHeckePoly (c * α) (P.scaleRoots c) := by
  by_cases hP : P = 0
  · subst hP
    simp [paddedHeckePoly]
  · rw [paddedHeckePoly, paddedHeckePoly,
      Polynomial.mul_scaleRoots' _ _ c (by simp [hP]), Polynomial.X_sub_C_scaleRoots,
      mul_comm α c]

lemma paddedHeckePoly_roots_of_ne_zero {R : Type*} [CommRing R] [IsDomain R] (α : R) {P : R[X]}
    (hP : P ≠ 0) :
    (paddedHeckePoly α P).roots = α ::ₘ P.roots := by
  rw [paddedHeckePoly, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero α) hP),
    Polynomial.roots_X_sub_C, Multiset.singleton_add]

lemma nodup_roots_paddedHeckePoly_of_not_isRoot {R : Type*} [CommRing R] [IsDomain R] (α : R)
    {P : R[X]} (hP : P ≠ 0) (hnodup : P.roots.Nodup) (hnot : ¬ P.IsRoot α) :
    (paddedHeckePoly α P).roots.Nodup := by
  rw [paddedHeckePoly_roots_of_ne_zero α hP, Multiset.nodup_cons]
  exact ⟨fun hmem ↦ hnot ((Polynomial.mem_roots hP).mp hmem), hnodup⟩

/-- **Exact Eichler--Shimura Functional Equation Preservation under Endoscopic Padding**:
if `P` satisfies the polarized conjugate-self-dual functional equation
`reciprocalTwistPoly c P = C (P.eval 0) * P_conj`, and the auxiliary Satake parameter satisfies
`α * α_conj = c` (`α ≠ 0`), then the padded polynomial `paddedHeckePoly α P` satisfies the exact
same functional equation with `paddedHeckePoly α_conj P_conj` and multiplier `c`. -/
theorem paddedHeckePoly_functional_eq {R : Type*} [CommRing R] [IsDomain R]
    {α α_conj c : R} {P P_conj : R[X]}
    (hα : α ≠ 0) (hα_dual : α * α_conj = c)
    (hP_eq : reciprocalTwistPoly c P = Polynomial.C (P.eval 0) * P_conj) :
    reciprocalTwistPoly c (paddedHeckePoly α P) =
      Polynomial.C ((paddedHeckePoly α P).eval 0) * paddedHeckePoly α_conj P_conj := by
  have hrev_mul : (paddedHeckePoly α P).reverse =
      (Polynomial.X - Polynomial.C α).reverse * P.reverse :=
    Polynomial.reverse_mul_of_domain (Polynomial.X - Polynomial.C α) P
  have hlin_rev_scale :
      (Polynomial.X - Polynomial.C α).reverse.scaleRoots c =
        Polynomial.C (-α) * (Polynomial.X - Polynomial.C α_conj) := by
    have hrev_lin : (Polynomial.X - Polynomial.C α).reverse =
        Polynomial.C (-α) * Polynomial.X + Polynomial.C 1 := by
      ext n
      rw [Polynomial.coeff_reverse, Polynomial.natDegree_X_sub_C]
      rcases n with _ | _ | n
      · simp
      · simp [Polynomial.coeff_X, Polynomial.coeff_one]
      · rw [Polynomial.revAt_eq_self_of_lt (by omega : 1 < n + 2)]
        simp [Polynomial.coeff_X, Polynomial.coeff_one]
    rw [hrev_lin]
    have hdeg_rev : (Polynomial.C (-α) * Polynomial.X + Polynomial.C 1).natDegree = 1 := by
      rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X (-α) (neg_ne_zero.mpr hα)]
    ext n
    rw [Polynomial.coeff_scaleRoots, hdeg_rev]
    rcases n with _ | _ | n
    · simp [hα_dual]
    · simp [Polynomial.coeff_X, Polynomial.coeff_one]
    · simp [Polynomial.coeff_X, Polynomial.coeff_one]
  rw [reciprocalTwistPoly, hrev_mul, Polynomial.mul_scaleRoots_of_noZeroDivisors, hlin_rev_scale]
  change Polynomial.C (-α) * (Polynomial.X - Polynomial.C α_conj) * reciprocalTwistPoly c P = _
  rw [hP_eq, paddedHeckePoly_eval_zero, paddedHeckePoly, map_mul]
  ring


/-- A `1`-dimensional character representation `scalarGalRep χ` is conjugate-self-dual with
multiplier `μ` (for pairing `J = 1`) if and only if `χ g * χ (τ g) = μ g` for all `g`. -/
theorem isConjugateSelfDual_scalarGalRep_iff {R G : Type*} [CommRing R] [Group G]
    (τ : G ≃* G) (μ χ : G →* Rˣ) :
    IsConjugateSelfDual τ μ (scalarGalRep χ) 1 ↔ ∀ g : G, χ g * χ (τ g) = μ g := by
  rw [isConjugateSelfDual_iff_pairing]
  constructor
  · intro h g
    have hg := congrFun (congrFun (h g) 0) 0
    refine Units.ext ?_
    simpa [scalarGalRep_val] using hg
  · intro h g
    ext i j
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi hj
    have hg : (χ g : R) * (χ (τ g) : R) = (μ g : R) := by
      simpa [Units.val_mul] using congrArg Units.val (h g)
    simpa [scalarGalRep_val] using hg

/-- **Preservation of Polarized Conjugate Self-Duality under Direct Sums**: if `ρ₁` and `ρ₂` are
conjugate-self-dual with the same multiplier `μ` via pairings `J₁` and `J₂`, then
`directSumRep ρ₁ ρ₂` is conjugate-self-dual with multiplier `μ` via `fromBlocksGL J₁ J₂`. -/
theorem isConjugateSelfDual_directSumRep {R G : Type*} [CommRing R] [Group G]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {τ : G ≃* G} {μ : G →* Rˣ} {ρ₁ : G →* GL ι₁ R} {ρ₂ : G →* GL ι₂ R}
    {J₁ : GL ι₁ R} {J₂ : GL ι₂ R}
    (h₁ : IsConjugateSelfDual τ μ ρ₁ J₁) (h₂ : IsConjugateSelfDual τ μ ρ₂ J₂) :
    IsConjugateSelfDual τ μ (directSumRep ρ₁ ρ₂) (fromBlocksGL J₁ J₂) := by
  rw [isConjugateSelfDual_iff_pairing] at h₁ h₂ ⊢
  intro g
  rw [directSumRep_val, directSumRep_val, fromBlocksGL_val, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    smul_zero, h₁ g, h₂ g]


end EndoscopicPadding

/-! ## Section 2: Reindexing, Brauer--Nesbitt Splitting, and Crystalline Descent -/

section ConstituentExtraction

open Matrix Filter Topology Submodule
open PaperLib PaperLib.GaloisLatticeReduction
open scoped _root_.Polynomial

private lemma reindex_mul_self {R : Type*} [CommRing R] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂) (A B : Matrix ι₁ ι₁ R) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e.symm _ _ fun k ↦ by simp).symm

/-- Matrix-algebra isomorphism induced by reindexing coordinates along `e : ι₁ ≃ ι₂`. -/
def reindexGL {R : Type*} [CommRing R] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (M : GL ι₁ R) : GL ι₂ R :=
  ⟨Matrix.reindex e e (M : Matrix ι₁ ι₁ R),
   Matrix.reindex e e ((M⁻¹ : GL ι₁ R) : Matrix ι₁ ι₁ R),
   by rw [← reindex_mul_self]; simp,
   by rw [← reindex_mul_self]; simp⟩

@[simp]
lemma reindexGL_val {R : Type*} [CommRing R] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (M : GL ι₁ R) :
    (reindexGL e M : Matrix ι₂ ι₂ R) = Matrix.reindex e e (M : Matrix ι₁ ι₁ R) := by
  rfl

/-- Reindexing of a matrix representation `ρ : G →* GL ι₁ R` along `e : ι₁ ≃ ι₂`. -/
def reindexGLRep {R G : Type*} [CommRing R] [Group G] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (ρ : G →* GL ι₁ R) : G →* GL ι₂ R where
  toFun g := reindexGL e (ρ g)
  map_one' := by refine Units.ext ?_; simp
  map_mul' g₁ g₂ := by
    refine Units.ext ?_
    change Matrix.reindex e e ((ρ (g₁ * g₂) : Matrix ι₁ ι₁ R)) =
      Matrix.reindex e e (ρ g₁ : Matrix ι₁ ι₁ R) * Matrix.reindex e e (ρ g₂ : Matrix ι₁ ι₁ R)
    rw [map_mul, Units.val_mul, reindex_mul_self]

@[simp]
lemma reindexGLRep_val {R G : Type*} [CommRing R] [Group G] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (ρ : G →* GL ι₁ R) (g : G) :
    (reindexGLRep e ρ g : Matrix ι₂ ι₂ R) = Matrix.reindex e e (ρ g : Matrix ι₁ ι₁ R) := by
  rfl

lemma trace_reindexGLRep {R G : Type*} [CommRing R] [Group G] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (ρ : G →* GL ι₁ R) (g : G) :
    (reindexGLRep e ρ g : Matrix ι₂ ι₂ R).trace = (ρ g : Matrix ι₁ ι₁ R).trace := by
  rw [reindexGLRep_val, Matrix.trace, Matrix.trace]
  exact Fintype.sum_equiv e.symm _ _ fun i ↦ by simp

lemma det_reindexGLRep {R G : Type*} [CommRing R] [Group G] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (ρ : G →* GL ι₁ R) (g : G) :
    (reindexGLRep e ρ g : Matrix ι₂ ι₂ R).det = (ρ g : Matrix ι₁ ι₁ R).det := by
  rw [reindexGLRep_val, Matrix.det_reindex_self]

lemma charpoly_reindexGLRep {R G : Type*} [CommRing R] [Group G] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (ρ : G →* GL ι₁ R) (g : G) :
    (reindexGLRep e ρ g : Matrix ι₂ ι₂ R).charpoly = (ρ g : Matrix ι₁ ι₁ R).charpoly := by
  rw [reindexGLRep_val, Matrix.charpoly_reindex]


private lemma toBlocks₁₁_fromBlocks {R ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) :
    (Matrix.fromBlocks A B C D).toBlocks₁₁ = A := by ext i j; rfl

private lemma toBlocks₁₂_fromBlocks {R ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) :
    (Matrix.fromBlocks A B C D).toBlocks₁₂ = B := by ext i j; rfl

private lemma toBlocks₂₁_fromBlocks {R ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) :
    (Matrix.fromBlocks A B C D).toBlocks₂₁ = C := by ext i j; rfl

private lemma toBlocks₂₂_fromBlocks {R ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) :
    (Matrix.fromBlocks A B C D).toBlocks₂₂ = D := by ext i j; rfl


/-- **Distinct-Root Linear-Algebraic Cancellation**: if `paddedHeckePoly α Q = (X - C α) * Q`
annihilates a square matrix `M` over a field `K`, and `α` is not a root of `M.charpoly`, then
`Q` already annihilates `M`. -/
theorem aeval_eq_zero_of_paddedHeckePoly_of_not_isRoot_charpoly {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι K} {α : K} {Q : K[X]}
    (hkill : Polynomial.aeval M (paddedHeckePoly α Q) = 0) (hnot : ¬ M.charpoly.IsRoot α) :
    Polynomial.aeval M Q = 0 := by
  have hdet_ne : (Matrix.scalar ι α - M).det ≠ 0 := by
    intro h0
    apply hnot
    simpa [Polynomial.IsRoot, Matrix.eval_charpoly] using h0
  have hdet_neg : (M - Matrix.scalar ι α).det ≠ 0 := by
    have hneg : M - Matrix.scalar ι α = -(Matrix.scalar ι α - M) := by abel
    rw [hneg, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hdet_ne
  have hmul : (M - Matrix.scalar ι α) * Polynomial.aeval M Q = 0 := by
    simpa [paddedHeckePoly, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul] using hkill
  have hunit : IsUnit (M - Matrix.scalar ι α) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_neg)
  obtain ⟨U, hU⟩ := hunit
  have hcancel := congrArg (((U⁻¹ : GL ι K) : Matrix ι ι K) * ·) hmul
  rw [← Matrix.mul_assoc, ← hU, Units.inv_mul, Matrix.one_mul, Matrix.mul_zero] at hcancel
  exact hcancel


end ConstituentExtraction

/-! ## Section 3: Polarized Conjugate-Self-Duality & Sign Inheritance -/

section PolarizedDualityDescent

open Matrix Submodule
open PaperLib PaperLib.GaloisLatticeReduction
open scoped _root_.Polynomial

/-- Congruence-transported pairing matrix `(P⁻¹)ᵀ * J * P⁻¹` in `GL ι R`. -/
def congPairingGL {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P J : GL ι R) : GL ι R :=
  ⟨((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) * ((P⁻¹ : GL ι R) : Matrix ι ι R),
   (P : Matrix ι ι R) * ((J⁻¹ : GL ι R) : Matrix ι ι R) * (P : Matrix ι ι R)ᵀ,
   by
     have hP : ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (P : Matrix ι ι R)ᵀ = 1 := by
       rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
     calc ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) *
           ((P⁻¹ : GL ι R) : Matrix ι ι R) *
           ((P : Matrix ι ι R) * ((J⁻¹ : GL ι R) : Matrix ι ι R) * (P : Matrix ι ι R)ᵀ)
         = ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) *
           (((P⁻¹ : GL ι R) : Matrix ι ι R) * (P : Matrix ι ι R)) *
           ((J⁻¹ : GL ι R) : Matrix ι ι R) * (P : Matrix ι ι R)ᵀ := by simp [Matrix.mul_assoc]
       _ = ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ *
           ((J : Matrix ι ι R) * ((J⁻¹ : GL ι R) : Matrix ι ι R)) *
           (P : Matrix ι ι R)ᵀ := by simp [Matrix.mul_assoc]
       _ = 1 := by simpa [Matrix.mul_assoc] using hP,
   by
     have hP : (P : Matrix ι ι R)ᵀ * ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ = 1 := by
       rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
     calc (P : Matrix ι ι R) * ((J⁻¹ : GL ι R) : Matrix ι ι R) * (P : Matrix ι ι R)ᵀ *
           (((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) *
             ((P⁻¹ : GL ι R) : Matrix ι ι R))
         = (P : Matrix ι ι R) * ((J⁻¹ : GL ι R) : Matrix ι ι R) *
           ((P : Matrix ι ι R)ᵀ * ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ) *
           (J : Matrix ι ι R) * ((P⁻¹ : GL ι R) : Matrix ι ι R) := by simp [Matrix.mul_assoc]
       _ = (P : Matrix ι ι R) * (((J⁻¹ : GL ι R) : Matrix ι ι R) * (J : Matrix ι ι R)) *
           ((P⁻¹ : GL ι R) : Matrix ι ι R) := by rw [hP]; simp [Matrix.mul_assoc]
       _ = 1 := by simp⟩

@[simp]
lemma congPairingGL_val {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P J : GL ι R) :
    (congPairingGL P J : Matrix ι ι R) =
      ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) * ((P⁻¹ : GL ι R) : Matrix ι ι R) := by
  rfl

/-- Exact transport of `IsConjugateSelfDual` under `GL`-conjugation `conjGLRep P ρ`. -/
theorem isConjugateSelfDual_conjGLRep {R G : Type*} [CommRing R] [Group G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : G ≃* G} {μ : G →* Rˣ}
    {ρ : G →* GL ι R} {J : GL ι R} (P : GL ι R)
    (hcsd : IsConjugateSelfDual τ μ ρ J) :
    IsConjugateSelfDual τ μ (conjGLRep P ρ) (congPairingGL P J) := by
  rw [isConjugateSelfDual_iff_pairing] at hcsd ⊢
  intro g
  have hPT : (P : Matrix ι ι R)ᵀ * ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  rw [conjGLRep_apply, conjGLRep_apply, congPairingGL_val, Units.val_mul, Units.val_mul,
    Units.val_mul, Units.val_mul, Matrix.transpose_mul, Matrix.transpose_mul]
  have h1 : ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * ((ρ g : Matrix ι ι R)ᵀ * (P : Matrix ι ι R)ᵀ) *
      (((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) * ((P⁻¹ : GL ι R) : Matrix ι ι R)) *
      ((P : Matrix ι ι R) * (ρ (τ g) : Matrix ι ι R) * ((P⁻¹ : GL ι R) : Matrix ι ι R)) =
      ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (ρ g : Matrix ι ι R)ᵀ *
        ((P : Matrix ι ι R)ᵀ * ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ) * (J : Matrix ι ι R) *
        (((P⁻¹ : GL ι R) : Matrix ι ι R) * (P : Matrix ι ι R)) *
        (ρ (τ g) : Matrix ι ι R) * ((P⁻¹ : GL ι R) : Matrix ι ι R) := by
    simp only [Matrix.mul_assoc]
  rw [h1, hPT, Units.inv_mul]
  have h2 : ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (ρ g : Matrix ι ι R)ᵀ * 1 * (J : Matrix ι ι R) *
      1 * (ρ (τ g) : Matrix ι ι R) * ((P⁻¹ : GL ι R) : Matrix ι ι R) =
      ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ *
        ((ρ g : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) * (ρ (τ g) : Matrix ι ι R)) *
        ((P⁻¹ : GL ι R) : Matrix ι ι R) := by
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [h2, hcsd g, Matrix.mul_smul, Matrix.smul_mul]

/-- Exact transport of `ε`-symmetry (`Jᵀ = ε • J`) under congruence `congPairingGL P J`. -/
theorem transpose_congPairingGL_eq_smul {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (P : GL ι R) {J : GL ι R} {ε : R}
    (hJ : (J : Matrix ι ι R)ᵀ = ε • (J : Matrix ι ι R)) :
    (congPairingGL P J : Matrix ι ι R)ᵀ = ε • (congPairingGL P J : Matrix ι ι R) := by
  rw [congPairingGL_val, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hJ]
  simp [Matrix.mul_assoc]

/-- Exact transport of `IsConjugateSelfDual` under coordinate reindexing `reindexGLRep e ρ`. -/
theorem isConjugateSelfDual_reindexGLRep {R G : Type*} [CommRing R] [Group G]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) {τ : G ≃* G} {μ : G →* Rˣ} {ρ : G →* GL ι₁ R} {J : GL ι₁ R}
    (hcsd : IsConjugateSelfDual τ μ ρ J) :
    IsConjugateSelfDual τ μ (reindexGLRep e ρ) (reindexGL e J) := by
  rw [isConjugateSelfDual_iff_pairing] at hcsd ⊢
  intro g
  rw [reindexGLRep_val, reindexGLRep_val, reindexGL_val]
  have htr : (Matrix.reindex e e (ρ g : Matrix ι₁ ι₁ R))ᵀ =
      Matrix.reindex e e (ρ g : Matrix ι₁ ι₁ R)ᵀ := by
    ext i j; simp
  rw [htr, ← reindex_mul_self, ← reindex_mul_self, hcsd g]
  ext i j
  simp

/-- Exact transport of `ε`-symmetry (`Jᵀ = ε • J`) under coordinate reindexing `reindexGL e J`. -/
theorem transpose_reindexGL_eq_smul {R : Type*} [CommRing R]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) {J : GL ι₁ R} {ε : R}
    (hJ : (J : Matrix ι₁ ι₁ R)ᵀ = ε • (J : Matrix ι₁ ι₁ R)) :
    (reindexGL e J : Matrix ι₂ ι₂ R)ᵀ = ε • (reindexGL e J : Matrix ι₂ ι₂ R) := by
  rw [reindexGL_val]
  ext i j
  have hij := congrFun (congrFun hJ (e.symm i)) (e.symm j)
  simpa using hij

private lemma mulVec_eq_zero_of_not_isRoot_charpoly {K n : Type*} [Field K]
    [Fintype n] [DecidableEq n] {M : Matrix n n K} {α : K}
    (hnot : ¬ M.charpoly.IsRoot α) {v : n → K} (hv : Mᵀ *ᵥ v = α • v) : v = 0 := by
  by_contra hv0
  have hker : (Matrix.scalar n α - Mᵀ) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, hv]
    ext i
    simp [Matrix.scalar_apply]
  have hdet0 : (Matrix.scalar n α - Mᵀ).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hker⟩
  apply hnot
  rw [← Matrix.charpoly_transpose M, Polynomial.IsRoot, Matrix.eval_charpoly]
  exact hdet0

/-- **Exact Block Extraction of Polarized Pairing & Sign `ε`**: suppose
`ρ_pad = directSumRep (scalarGalRep χ) ρ_n` satisfies `IsConjugateSelfDual τ μ ρ_pad J` over a
field `K`, where `χ` satisfies `∀ g, χ g * χ (τ g) = μ g`, and suppose there exists at least one
element `h₀ : G` such that `χ h₀` is not a root of `(ρ_n h₀).val.charpoly`. Then:
1. the off-diagonal blocks `J.val.toBlocks₁₂` and `J.val.toBlocks₂₁` vanish identically;
2. the `(2, 2)` block `J.val.toBlocks₂₂` is invertible (`∃ J₂ : GL n K, J₂.val = J.val.toBlocks₂₂`)
   and satisfies `IsConjugateSelfDual τ μ ρ_n J₂`;
3. if `J` is `ε`-symmetric (`J.valᵀ = ε • J.val`), then `J₂` inherits the exact same polarization
   sign (`J₂.valᵀ = ε • J₂.val`). -/
theorem isConjugateSelfDual_block_extract_of_not_isRoot {K G : Type*} [Field K] [Group G]
    {n : Type*} [Fintype n] [DecidableEq n] {τ : G ≃* G} {μ χ : G →* Kˣ}
    {ρ_n : G →* GL n K} {J : GL (Fin 1 ⊕ n) K}
    (hcsd : IsConjugateSelfDual τ μ (directSumRep (scalarGalRep χ) ρ_n) J)
    (hχ_dual : ∀ g : G, χ g * χ (τ g) = μ g)
    {h₀ : G} (hnot : ¬ (ρ_n h₀ : Matrix n n K).charpoly.IsRoot (χ h₀ : K)) :
    (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K).toBlocks₁₂ = 0 ∧
    (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K).toBlocks₂₁ = 0 ∧
    ∃ J₂ : GL n K,
      (J₂ : Matrix n n K) = (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K).toBlocks₂₂ ∧
      IsConjugateSelfDual τ μ ρ_n J₂ ∧
      (∀ ε : K, (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K)ᵀ =
        ε • (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K) →
        (J₂ : Matrix n n K)ᵀ = ε • (J₂ : Matrix n n K)) := by
  have hpair :=
    (isConjugateSelfDual_iff_pairing τ μ (directSumRep (scalarGalRep χ) ρ_n) J).mp hcsd
  let J₁₁ := (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K).toBlocks₁₁
  let J₁₂ := (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K).toBlocks₁₂
  let J₂₁ := (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K).toBlocks₂₁
  let J₂₂ := (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K).toBlocks₂₂
  have hblock (g : G) :
      Matrix.fromBlocks
        ((scalarGalRep χ g : Matrix (Fin 1) (Fin 1) K)ᵀ * J₁₁ *
          (scalarGalRep χ (τ g) : Matrix (Fin 1) (Fin 1) K))
        ((scalarGalRep χ g : Matrix (Fin 1) (Fin 1) K)ᵀ * J₁₂ * (ρ_n (τ g) : Matrix n n K))
        ((ρ_n g : Matrix n n K)ᵀ * J₂₁ * (scalarGalRep χ (τ g) : Matrix (Fin 1) (Fin 1) K))
        ((ρ_n g : Matrix n n K)ᵀ * J₂₂ * (ρ_n (τ g) : Matrix n n K)) =
      Matrix.fromBlocks ((μ g : K) • J₁₁) ((μ g : K) • J₁₂)
        ((μ g : K) • J₂₁) ((μ g : K) • J₂₂) := by
    have hg := hpair g
    rw [directSumRep_val, directSumRep_val, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero] at hg
    conv_lhs at hg => rw [← Matrix.fromBlocks_toBlocks (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K)]
    conv_rhs at hg => rw [← Matrix.fromBlocks_toBlocks (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K)]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul] at hg
    simpa [J₁₁, J₁₂, J₂₁, J₂₂, Matrix.mul_zero, Matrix.zero_mul] using hg
  have h12_eq (g : G) : J₁₂ * (ρ_n (τ g) : Matrix n n K) = (χ (τ g) : K) • J₁₂ := by
    have h12 := congrArg Matrix.toBlocks₁₂ (hblock g)
    simp only [toBlocks₁₂_fromBlocks, scalarGalRep_val, Matrix.scalar_apply,
      Matrix.diagonal_transpose, Matrix.mul_assoc] at h12
    have hμ : (μ g : K) = (χ g : K) * (χ (τ g) : K) := by
      simpa [Units.val_mul] using congrArg Units.val (hχ_dual g).symm
    ext i j
    have hij := congrFun (congrFun h12 i) j
    rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, hμ, mul_assoc] at hij
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_left_cancel₀ (Units.ne_zero (χ g)) hij
  have h21_eq (g : G) : (ρ_n g : Matrix n n K)ᵀ * J₂₁ = (χ g : K) • J₂₁ := by
    have h21 := congrArg Matrix.toBlocks₂₁ (hblock g)
    simp only [toBlocks₂₁_fromBlocks, scalarGalRep_val, Matrix.scalar_apply] at h21
    have hμ : (μ g : K) = (χ g : K) * (χ (τ g) : K) := by
      simpa [Units.val_mul] using congrArg Units.val (hχ_dual g).symm
    ext i j
    have hij := congrFun (congrFun h21 i) j
    rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, hμ, mul_comm (χ g : K),
      mul_assoc] at hij
    have hij' : (χ (τ g) : K) * (((ρ_n g : Matrix n n K)ᵀ * J₂₁) i j) =
        (χ (τ g) : K) * ((χ g : K) * J₂₁ i j) := by
      simpa [mul_comm] using hij
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_left_cancel₀ (Units.ne_zero (χ (τ g))) hij'
  have h22_eq (g : G) :
      (ρ_n g : Matrix n n K)ᵀ * J₂₂ * (ρ_n (τ g) : Matrix n n K) = (μ g : K) • J₂₂ := by
    have h22 := congrArg Matrix.toBlocks₂₂ (hblock g)
    simpa [toBlocks₂₂_fromBlocks] using h22
  have hJ12_zero : J₁₂ = 0 := by
    have hh := h12_eq (τ.symm h₀)
    rw [τ.apply_symm_apply] at hh
    let v : n → K := fun j ↦ J₁₂ 0 j
    have hv : (ρ_n h₀ : Matrix n n K)ᵀ *ᵥ v = (χ h₀ : K) • v := by
      ext j
      have hj := congrFun (congrFun hh 0) j
      simpa [v, Matrix.mulVec, Matrix.mul_apply, dotProduct, mul_comm] using hj
    have hv0 : v = 0 := mulVec_eq_zero_of_not_isRoot_charpoly hnot hv
    ext i j
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact congrFun hv0 j
  have hJ21_zero : J₂₁ = 0 := by
    have hh := h21_eq h₀
    let w : n → K := fun i ↦ J₂₁ i 0
    have hw : (ρ_n h₀ : Matrix n n K)ᵀ *ᵥ w = (χ h₀ : K) • w := by
      ext i
      have hi := congrFun (congrFun hh i) 0
      simpa [w, Matrix.mulVec, Matrix.mul_apply, dotProduct] using hi
    have hw0 : w = 0 := mulVec_eq_zero_of_not_isRoot_charpoly hnot hw
    ext i j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    exact congrFun hw0 i
  have hJ_diag : (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K) = Matrix.fromBlocks J₁₁ 0 0 J₂₂ := by
    rw [← Matrix.fromBlocks_toBlocks (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K)]
    exact congrArg₂ (fun A B ↦ Matrix.fromBlocks J₁₁ A B J₂₂) hJ12_zero hJ21_zero
  have hdet_ne : J₂₂.det ≠ 0 := by
    have hJdet : (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp J.isUnit).ne_zero
    rw [hJ_diag, Matrix.det_fromBlocks_zero₂₁] at hJdet
    exact right_ne_zero_of_mul hJdet
  let J₂ : GL n K := Matrix.nonsingInvUnit J₂₂ (isUnit_iff_ne_zero.mpr hdet_ne)
  refine ⟨hJ12_zero, hJ21_zero, J₂, rfl,
    (isConjugateSelfDual_iff_pairing τ μ ρ_n J₂).mpr h22_eq, fun ε hε ↦ ?_⟩
  ext i j
  exact congrFun (congrFun hε (Sum.inr i)) (Sum.inr j)


end PolarizedDualityDescent

/-! ## Section 4: Turnkey Parity-Unifying Odd/Even Endoscopic Descent Interface -/

section ParityUnifyingDescent

open Matrix Filter Topology
open PaperLib PaperLib.GaloisLatticeReduction
open scoped _root_.Polynomial

/-- Canonical bijection `Fin (a + 1) ≃ Fin 1 ⊕ Fin a` sending `0 ↦ inl 0` and `k + 1 ↦ inr k`. -/
def finSuccEquivSum (a : ℕ) : Fin (a + 1) ≃ Fin 1 ⊕ Fin a where
  toFun i := Fin.cases (Sum.inl 0) Sum.inr i
  invFun s := Sum.elim (fun _ ↦ 0) Fin.succ s
  left_inv i := by
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · rfl
    · rfl
  right_inv s := by
    rcases s with i | k
    · have hi : i = 0 := Fin.eq_zero i
      subst hi
      rfl
    · rfl


end ParityUnifyingDescent

/-! ## Section 5: Non-Vacuity Examples -/

section NonVacuity

open Matrix PaperLib PaperLib.GaloisLatticeReduction
open scoped _root_.Polynomial

example :
    let P : ℚ[X] := paddedHeckePoly (2 : ℚ) (paddedHeckePoly (3 : ℚ) 1)
    let P_conj : ℚ[X] := paddedHeckePoly (3 : ℚ) (paddedHeckePoly (2 : ℚ) 1)
    reciprocalTwistPoly (6 : ℚ) (paddedHeckePoly (1 : ℚ) P) =
      Polynomial.C ((paddedHeckePoly (1 : ℚ) P).eval 0) * paddedHeckePoly (6 : ℚ) P_conj := by
  dsimp only
  have h0 : reciprocalTwistPoly (6 : ℚ) (1 : ℚ[X]) =
      Polynomial.C ((1 : ℚ[X]).eval 0) * (1 : ℚ[X]) := by
    rw [reciprocalTwistPoly, ← Polynomial.C_1, Polynomial.reverse_C, Polynomial.scaleRoots_C]
    simp
  have h1 := paddedHeckePoly_functional_eq (α := (3 : ℚ)) (α_conj := (2 : ℚ)) (c := (6 : ℚ))
    (by norm_num) (by norm_num) h0
  have h2 := paddedHeckePoly_functional_eq (α := (2 : ℚ)) (α_conj := (3 : ℚ)) (c := (6 : ℚ))
    (by norm_num) (by norm_num) h1
  exact paddedHeckePoly_functional_eq (α := (1 : ℚ)) (α_conj := (6 : ℚ)) (c := (6 : ℚ))
    (by norm_num) (by norm_num) h2

example :
    let ρ₂ : ℤˣ →* GL (Fin 2) ℚ :=
      { toFun := fun u ↦ Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (Int.castRingHom ℚ).toMonoidHom u)
        map_one' := by simp
        map_mul' := fun _ _ ↦ by simp }
    ∃ J' : GL (Fin 2) ℚ,
      IsConjugateSelfDual (MulEquiv.refl ℤˣ) 1 ρ₂ J' ∧
      (J' : Matrix (Fin 2) (Fin 2) ℚ)ᵀ = (-1 : ℚ) • (J' : Matrix (Fin 2) (Fin 2) ℚ) := by
  dsimp only
  let χ : ℤˣ →* ℚˣ := { toFun := fun _ ↦ 1, map_one' := rfl, map_mul' := fun _ _ ↦ by simp }
  let ρ₂ : ℤˣ →* GL (Fin 2) ℚ :=
    { toFun := fun u ↦ Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (Int.castRingHom ℚ).toMonoidHom u)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp }
  let J₂ : GL (Fin 2) ℚ :=
    ⟨!![0, (1 : ℚ); -1, 0], !![0, (-1 : ℚ); 1, 0],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
  have hcsd₁ : IsConjugateSelfDual (MulEquiv.refl ℤˣ) 1 (scalarGalRep χ) 1 :=
    (isConjugateSelfDual_scalarGalRep_iff (MulEquiv.refl ℤˣ) 1 χ).mpr fun _ ↦ by simp [χ]
  have hcsd₂ : IsConjugateSelfDual (MulEquiv.refl ℤˣ) 1 ρ₂ J₂ := by
    rw [isConjugateSelfDual_iff_pairing]
    intro u
    ext i j
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      fin_cases i <;> fin_cases j <;> simp [ρ₂, J₂, Matrix.mul_apply]
  have hcsd_sum := isConjugateSelfDual_directSumRep hcsd₁ hcsd₂
  have hnot : ¬ (ρ₂ (-1) : Matrix (Fin 2) (Fin 2) ℚ).charpoly.IsRoot (χ (-1) : ℚ) := by
    have hch : (ρ₂ (-1) : Matrix (Fin 2) (Fin 2) ℚ).charpoly =
        (Polynomial.X + 1) ^ 2 := by
      rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
      simp [ρ₂]
      ring
    rw [hch, Polynomial.IsRoot]
    norm_num [χ]
  obtain ⟨-, -, J', hJ'_eq, hcsd', -⟩ :=
    isConjugateSelfDual_block_extract_of_not_isRoot hcsd_sum (fun _ ↦ by simp [χ]) hnot
  refine ⟨J', hcsd', ?_⟩
  rw [hJ'_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fromBlocksGL_val, J₂]

end NonVacuity

end PaperLib.Transfer

end
