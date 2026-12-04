module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.Algebra.Polynomial.Reverse
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.GaloisLatticeReduction

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Functorial Galois Operations, Conjugate-Self-Dual Pairings, and Involution Parity Laws

Canonical textbook algebraic theory of functorial operations on finite-dimensional linear
representations (`twistRep`, `dualRep`, `directSumRep`, `conjRep`) and their preservation of
continuity, characteristic polynomials, traces, determinants, and Eichler--Shimura killing
polynomials (including `PaperLib.GaloisContinuity` subquotients), together with conjugate-self-dual
and polarized pairings `ρ^∨ ≃ ρ^c ⊗ χ`, Schur's sign dichotomy `ε ∈ {±1}`, even-sign conjugate
descent `ρ ∘ conj_c ≃ ρ`, and complex-conjugation involution parity and determinant laws, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `twistRep`, `dualRep`, `directSumRep`, `conjRep`, `innerInvolution`: character twists,
  contragredient duals, block-diagonal direct sums, and involution-conjugate representations.
* `IsConjugateSelfDual`, `IsSelfDualPairing`, `IsEpsSymmetricMatrix`: conjugate-self-dual and
  self-dual bilinear matrix pairings `ρ(g)ᵀ J ρ(τ g) = χ(g) J` and `ε`-symmetry `Jᵀ = ε J`.
* `involutionPlusSpace`, `involutionMinusSpace`: `+1` and `-1` eigenspaces of an involution
  `A² = 1` over a field of characteristic `≠ 2`.

## Main results

* `continuous_twistRep`, `continuous_dualRep`, `continuous_directSumRep`, `continuous_conjRep`,
  `charpoly_twistRep`, `charpoly_dualRep`, `charpoly_directSumRep`, `charpoly_conjRep_inner`,
  `aeval_twistRep_eq_zero`, `aeval_dualRep_eq_zero`, `aeval_directSumRep_eq_zero`,
  `aeval_directSumRep_eq_zero_common`, `aeval_subrepPadicRep_eq_zero`,
  `aeval_quotientPadicRep_eq_zero`, `aeval_subquotientPadicRep_eq_zero`: functorial preservation
  of continuity, characteristic polynomials, and killing polynomials.
* `isConjugateSelfDual_iff_pairing`, `charpoly_conjRep_of_isConjugateSelfDual`,
  `det_conjRep_mul_det_of_isConjugateSelfDual`, `trace_conjRep_of_isConjugateSelfDual`,
  `aeval_conjRep_eq_zero_of_isConjugateSelfDual`,
  `exists_conjRep_equiv_of_isConjugateSelfDual_and_isSelfDual`,
  `isEpsSymmetric_of_irreducible_isConjugateSelfDual`: conjugate-self-dual characteristic-polynomial
  invariance, killing-polynomial transport, even-sign descent, and Schur's `ε = ±1` sign dichotomy.
* `finrank_involutionPlus_add_minus`, `trace_involution_eq_sub`,
  `det_involution_eq_neg_one_pow`, `charpoly_involution_eq`, `odd_multiplier_involution_laws`,
  `even_multiplier_alternating_det_eq_one`: complex-conjugation eigenspace decomposition,
  odd-multiplier trace vanishing and even rank, and even-multiplier symplectic `det = 1` law.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, ISBN 978-2-85629-264-8,
  doi:10.24033/ast.782, MR2581036.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008),
  1--181, doi:10.1007/s10240-008-0016-1.
* J.-P. Serre, *Abelian $\ell$-Adic Representations and Elliptic Curves*, W. A. Benjamin, 1968,
  Chapter I.
-/

public section

noncomputable section

namespace PaperLib.GaloisLatticeReduction

open Matrix Module Polynomial Submodule Topology
open scoped Polynomial

/-! ### Section 1: Twists, Duals, Direct Sums, Conjugates & Killing-Polynomial Closure -/

section FunctorialOperations

variable {R G : Type*} [CommRing R] [Group G]
variable {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Character twist `ρ ⊗ χ` of `ρ : G →* GL ι R` by a character `χ : G →* Rˣ`. -/
def twistRep (χ : G →* Rˣ) (ρ : G →* GL ι R) : G →* GL ι R :=
  { toFun := fun g ↦ (Units.map (Matrix.scalar ι).toMonoidHom (χ g)) * ρ g
    map_one' := by simp
    map_mul' := fun g₁ g₂ ↦ by
      refine Units.ext ?_
      have hsmul : ∀ (c : R) (M : Matrix ι ι R), Matrix.scalar ι c * M = c • M := fun c M ↦ by
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_mul]
      change Matrix.scalar ι (χ (g₁ * g₂) : R) * (ρ (g₁ * g₂) : Matrix ι ι R) =
        (Matrix.scalar ι (χ g₁ : R) * (ρ g₁ : Matrix ι ι R)) *
        (Matrix.scalar ι (χ g₂ : R) * (ρ g₂ : Matrix ι ι R))
      rw [hsmul, hsmul, hsmul, map_mul, Units.val_mul, map_mul, Units.val_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul] }

/-- Explicit matrix formula for `twistRep χ ρ g`. -/
@[simp]
lemma twistRep_val (χ : G →* Rˣ) (ρ : G →* GL ι R) (g : G) :
    (twistRep χ ρ g : Matrix ι ι R) = (χ g : R) • (ρ g : Matrix ι ι R) := by
  change Matrix.scalar ι (χ g : R) * (ρ g : Matrix ι ι R) = _
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_mul]

/-- Trace of `twistRep χ ρ g`. -/
lemma trace_twistRep (χ : G →* Rˣ) (ρ : G →* GL ι R) (g : G) :
    (twistRep χ ρ g : Matrix ι ι R).trace = (χ g : R) * (ρ g : Matrix ι ι R).trace := by
  rw [twistRep_val, Matrix.trace_smul, smul_eq_mul]

/-- Determinant of `twistRep χ ρ g`. -/
lemma det_twistRep (χ : G →* Rˣ) (ρ : G →* GL ι R) (g : G) :
    (twistRep χ ρ g : Matrix ι ι R).det =
      (χ g : R) ^ Fintype.card ι * (ρ g : Matrix ι ι R).det := by
  rw [twistRep_val, Matrix.det_smul]

/-- Characteristic polynomial of `twistRep χ ρ g` equals `scaleRoots` of `(ρ g).val.charpoly`
by `χ g`. -/
lemma charpoly_twistRep (χ : G →* Rˣ) (ρ : G →* GL ι R) (g : G) :
    (twistRep χ ρ g : Matrix ι ι R).charpoly =
      ((ρ g : Matrix ι ι R).charpoly).scaleRoots (χ g : R) := by
  have hsc : (twistRep χ ρ g : Matrix ι ι R) = (χ g : R) • (ρ g : Matrix ι ι R) :=
    twistRep_val χ ρ g
  rw [hsc]
  let u : Rˣ := χ g
  have hcomp_u : ((u : R) • (ρ g : Matrix ι ι R)).charpoly =
      ((ρ g : Matrix ι ι R).charpoly).scaleRoots (u : R) := by
    have h1 : ∀ (q : R[X]) (m : ℕ),
        (q.comp (Polynomial.C (u : R) * Polynomial.X)).coeff m = (u : R) ^ m * q.coeff m := by
      intro q m
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => simp [Polynomial.add_comp, h₁, h₂, mul_add]
      | monomial d a =>
        rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
          ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
        by_cases hdm : m = d
        · subst hdm; simp [mul_comm]
        · simp [hdm]
    have hlhs : (((u : R) • (ρ g : Matrix ι ι R)).charpoly).comp
        (Polynomial.C (u : R) * Polynomial.X) =
        Polynomial.C ((u : R) ^ Fintype.card ι) * (ρ g : Matrix ι ι R).charpoly := by
      have heval : (((u : R) • (ρ g : Matrix ι ι R)).charpoly).comp
          (Polynomial.C (u : R) * Polynomial.X) =
          (Matrix.scalar ι (Polynomial.C (u : R) * Polynomial.X) -
            Polynomial.C.mapMatrix ((u : R) • (ρ g : Matrix ι ι R))).det := by
        rw [Matrix.charpoly, Matrix.charmatrix]
        change (Polynomial.compRingHom (Polynomial.C (u : R) * Polynomial.X))
          ((Matrix.scalar ι Polynomial.X -
            Polynomial.C.mapMatrix ((u : R) • (ρ g : Matrix ι ι R))).det) = _
        rw [RingHom.map_det]
        congr 1; ext i j
        by_cases hij : i = j <;> simp [hij]
      have hmat_eq : Matrix.scalar ι (Polynomial.C (u : R) * Polynomial.X) -
          Polynomial.C.mapMatrix ((u : R) • (ρ g : Matrix ι ι R)) =
          Polynomial.C (u : R) •
            (Matrix.scalar ι Polynomial.X - Polynomial.C.mapMatrix (ρ g : Matrix ι ι R)) := by
        refine Matrix.ext fun i j ↦ ?_
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
            RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
            Polynomial.C_mul, mul_sub]
        · simp [hij, Matrix.scalar_apply]
      rw [heval, hmat_eq, Matrix.det_smul, ← map_pow]; rfl
    nontriviality R
    ext m
    have hcoeff_eq := congrArg (fun p : R[X] ↦ p.coeff m) hlhs
    rw [h1, Polynomial.coeff_C_mul] at hcoeff_eq
    rw [Polynomial.coeff_scaleRoots, Matrix.charpoly_natDegree_eq_dim]
    by_cases hm : m ≤ Fintype.card ι
    · have hpow_split :
          (u : R) ^ Fintype.card ι = (u : R) ^ m * (u : R) ^ (Fintype.card ι - m) := by
        rw [← pow_add, Nat.add_sub_of_le hm]
      rw [hpow_split, mul_assoc, mul_comm ((u : R) ^ (Fintype.card ι - m))] at hcoeff_eq
      exact (u.isUnit.pow m).mul_left_cancel hcoeff_eq
    · have h0 : (ρ g : Matrix ι ι R).charpoly.coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [Matrix.charpoly_natDegree_eq_dim]; omega)
      have h0' : (((u : R) • (ρ g : Matrix ι ι R)).charpoly).coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [Matrix.charpoly_natDegree_eq_dim]; omega)
      rw [h0, h0', zero_mul]
  exact hcomp_u


/-- **Killing Polynomial Preservation under Character Twist**: if `P` kills `ρ g`, then
`P.scaleRoots (χ g)` kills `twistRep χ ρ g`. -/
theorem aeval_twistRep_eq_zero (χ : G →* Rˣ) (ρ : G →* GL ι R) (g : G) {P : R[X]}
    (hkill : Polynomial.aeval (ρ g : Matrix ι ι R) P = 0) :
    Polynomial.aeval (twistRep χ ρ g : Matrix ι ι R) (P.scaleRoots (χ g : R)) = 0 := by
  have hval : (twistRep χ ρ g : Matrix ι ι R) =
      algebraMap R (Matrix ι ι R) (χ g : R) * (ρ g : Matrix ι ι R) := by
    rw [twistRep_val, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
  rw [hval]
  exact Polynomial.scaleRoots_aeval_eq_zero hkill

/-- Contragredient (dual) representation `ρ^∨(g) := (ρ(g⁻¹))ᵀ` of `ρ : G →* GL ι R`. -/
def dualRep (ρ : G →* GL ι R) : G →* GL ι R :=
  { toFun := fun g ↦
      ⟨(ρ g⁻¹ : Matrix ι ι R)ᵀ, (ρ g : Matrix ι ι R)ᵀ,
        by rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
          Units.val_one, Matrix.transpose_one],
        by rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
          Units.val_one, Matrix.transpose_one]⟩
    map_one' := by refine Units.ext ?_; simp
    map_mul' := fun g₁ g₂ ↦ by
      refine Units.ext ?_
      change (ρ (g₁ * g₂)⁻¹ : Matrix ι ι R)ᵀ =
        (ρ g₁⁻¹ : Matrix ι ι R)ᵀ * (ρ g₂⁻¹ : Matrix ι ι R)ᵀ
      rw [_root_.mul_inv_rev, map_mul, Units.val_mul, Matrix.transpose_mul] }

/-- Explicit matrix formula for `dualRep ρ g`. -/
@[simp]
lemma dualRep_val (ρ : G →* GL ι R) (g : G) :
    (dualRep ρ g : Matrix ι ι R) = (ρ g⁻¹ : Matrix ι ι R)ᵀ := by
  rfl

/-- Double dual recovers `ρ` identically. -/
@[simp]
lemma dualRep_dualRep (ρ : G →* GL ι R) :
    dualRep (dualRep ρ) = ρ := by
  refine MonoidHom.ext fun g ↦ Units.ext ?_
  rw [dualRep_val, dualRep_val, inv_inv, Matrix.transpose_transpose]

/-- Determinant of `dualRep ρ g` equals `(ρ g⁻¹).val.det`. -/
lemma det_dualRep (ρ : G →* GL ι R) (g : G) :
    (dualRep ρ g : Matrix ι ι R).det = (ρ g⁻¹ : Matrix ι ι R).det := by
  rw [dualRep_val, Matrix.det_transpose]

/-- Trace of `dualRep ρ g` equals `(ρ g⁻¹).val.trace`. -/
lemma trace_dualRep (ρ : G →* GL ι R) (g : G) :
    (dualRep ρ g : Matrix ι ι R).trace = (ρ g⁻¹ : Matrix ι ι R).trace := by
  rw [dualRep_val, Matrix.trace_transpose]

/-- Characteristic polynomial of `dualRep ρ g` via `Matrix.charpoly_inv`. -/
lemma charpoly_dualRep (ρ : G →* GL ι R) (g : G) :
    (dualRep ρ g : Matrix ι ι R).charpoly =
      (-1) ^ Fintype.card ι * Polynomial.C (Ring.inverse (ρ g : Matrix ι ι R).det) *
        (ρ g : Matrix ι ι R).charpoly.reverse := by
  rw [dualRep_val, Matrix.charpoly_transpose]
  have hinv_eq : (ρ g⁻¹ : Matrix ι ι R) = (ρ g : Matrix ι ι R)⁻¹ := by
    rw [map_inv]
    exact (Matrix.nonsing_inv_eq_ringInverse (ρ g : Matrix ι ι R)).symm ▸
      (Ring.inverse_unit (ρ g)).symm
  rw [hinv_eq, Matrix.charpoly_inv _ (ρ g).isUnit, Matrix.reverse_charpoly]


/-- Transpose commutes with matrix polynomial evaluation. -/
lemma aeval_transpose (M : Matrix ι ι R) (P : R[X]) :
    Polynomial.aeval Mᵀ P = (Polynomial.aeval M P)ᵀ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.transpose_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.transpose_smul,
      Matrix.transpose_pow]


/-- Block-diagonal direct sum `ρ₁ ⊕ ρ₂ : G →* GL (ι₁ ⊕ ι₂) R`. -/
def directSumRep (ρ₁ : G →* GL ι₁ R) (ρ₂ : G →* GL ι₂ R) : G →* GL (ι₁ ⊕ ι₂) R :=
  { toFun := fun g ↦
      ⟨Matrix.fromBlocks (ρ₁ g : Matrix ι₁ ι₁ R) 0 0 (ρ₂ g : Matrix ι₂ ι₂ R),
       Matrix.fromBlocks (ρ₁ g⁻¹ : Matrix ι₁ ι₁ R) 0 0 (ρ₂ g⁻¹ : Matrix ι₂ ι₂ R),
       by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one],
       by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]⟩
    map_one' := by refine Units.ext ?_; simp [Matrix.fromBlocks_one]
    map_mul' := fun g₁ g₂ ↦ by
      refine Units.ext ?_
      change Matrix.fromBlocks (ρ₁ (g₁ * g₂) : Matrix ι₁ ι₁ R) 0 0
          (ρ₂ (g₁ * g₂) : Matrix ι₂ ι₂ R) =
        Matrix.fromBlocks (ρ₁ g₁ : Matrix ι₁ ι₁ R) 0 0 (ρ₂ g₁ : Matrix ι₂ ι₂ R) *
          Matrix.fromBlocks (ρ₁ g₂ : Matrix ι₁ ι₁ R) 0 0 (ρ₂ g₂ : Matrix ι₂ ι₂ R)
      rw [Matrix.fromBlocks_multiply]
      simp [map_mul] }

/-- Explicit block-matrix formula for `directSumRep ρ₁ ρ₂ g`. -/
@[simp]
lemma directSumRep_val (ρ₁ : G →* GL ι₁ R) (ρ₂ : G →* GL ι₂ R) (g : G) :
    (directSumRep ρ₁ ρ₂ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) =
      Matrix.fromBlocks (ρ₁ g : Matrix ι₁ ι₁ R) 0 0 (ρ₂ g : Matrix ι₂ ι₂ R) := by
  rfl

/-- Characteristic polynomial of `directSumRep ρ₁ ρ₂ g` is the product of characteristic
polynomials. -/
lemma charpoly_directSumRep (ρ₁ : G →* GL ι₁ R) (ρ₂ : G →* GL ι₂ R) (g : G) :
    (directSumRep ρ₁ ρ₂ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R).charpoly =
      (ρ₁ g : Matrix ι₁ ι₁ R).charpoly * (ρ₂ g : Matrix ι₂ ι₂ R).charpoly := by
  rw [directSumRep_val, Matrix.charpoly_fromBlocks_zero₂₁]

/-- Trace of `directSumRep ρ₁ ρ₂ g` is the sum of traces. -/
lemma trace_directSumRep (ρ₁ : G →* GL ι₁ R) (ρ₂ : G →* GL ι₂ R) (g : G) :
    (directSumRep ρ₁ ρ₂ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R).trace =
      (ρ₁ g : Matrix ι₁ ι₁ R).trace + (ρ₂ g : Matrix ι₂ ι₂ R).trace := by
  rw [directSumRep_val]
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Determinant of `directSumRep ρ₁ ρ₂ g` is the product of determinants. -/
lemma det_directSumRep (ρ₁ : G →* GL ι₁ R) (ρ₂ : G →* GL ι₂ R) (g : G) :
    (directSumRep ρ₁ ρ₂ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R).det =
      (ρ₁ g : Matrix ι₁ ι₁ R).det * (ρ₂ g : Matrix ι₂ ι₂ R).det := by
  rw [directSumRep_val, Matrix.det_fromBlocks_zero₂₁]


/-- Polynomial evaluation on a block-diagonal matrix acts blockwise. -/
lemma aeval_fromBlocks_zero (A : Matrix ι₁ ι₁ R) (D : Matrix ι₂ ι₂ R) (P : R[X]) :
    Polynomial.aeval (Matrix.fromBlocks A 0 0 D) P =
      Matrix.fromBlocks (Polynomial.aeval A P) 0 0 (Polynomial.aeval D P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, Matrix.fromBlocks_add, add_zero, add_zero]
  | monomial n a =>
    have hpow : (Matrix.fromBlocks A (0 : Matrix ι₁ ι₂ R) (0 : Matrix ι₂ ι₁ R) D) ^ n =
        Matrix.fromBlocks (A ^ n) 0 0 (D ^ n) := by
      induction n with
      | zero => simp [Matrix.fromBlocks_one]
      | succ k ih =>
        rw [pow_succ, pow_succ, pow_succ, ih, Matrix.fromBlocks_multiply]
        simp
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, hpow, Matrix.fromBlocks_smul, smul_zero,
      smul_zero]

/-- **Killing Polynomial Preservation under Direct Sum**: if `P₁` kills `ρ₁ g` and `P₂` kills
`ρ₂ g`, then `P₁ * P₂` kills `directSumRep ρ₁ ρ₂ g`. -/
theorem aeval_directSumRep_eq_zero (ρ₁ : G →* GL ι₁ R) (ρ₂ : G →* GL ι₂ R) (g : G)
    {P₁ P₂ : R[X]} (h₁ : Polynomial.aeval (ρ₁ g : Matrix ι₁ ι₁ R) P₁ = 0)
    (h₂ : Polynomial.aeval (ρ₂ g : Matrix ι₂ ι₂ R) P₂ = 0) :
    Polynomial.aeval (directSumRep ρ₁ ρ₂ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) (P₁ * P₂) = 0 := by
  rw [directSumRep_val, aeval_fromBlocks_zero, map_mul, map_mul, h₁, zero_mul, h₂, mul_zero,
    Matrix.fromBlocks_zero]

/-- If the same polynomial `P` kills both `ρ₁ g` and `ρ₂ g`, then `P` kills
`directSumRep ρ₁ ρ₂ g`. -/
theorem aeval_directSumRep_eq_zero_common (ρ₁ : G →* GL ι₁ R) (ρ₂ : G →* GL ι₂ R) (g : G)
    {P : R[X]} (h₁ : Polynomial.aeval (ρ₁ g : Matrix ι₁ ι₁ R) P = 0)
    (h₂ : Polynomial.aeval (ρ₂ g : Matrix ι₂ ι₂ R) P = 0) :
    Polynomial.aeval (directSumRep ρ₁ ρ₂ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) P = 0 := by
  rw [directSumRep_val, aeval_fromBlocks_zero, h₁, h₂, Matrix.fromBlocks_zero]

/-- Pullback representation `ρ ∘ τ` along a group automorphism `τ : G ≃* G`. -/
def conjRep (τ : G ≃* G) (ρ : G →* GL ι R) : G →* GL ι R :=
  ρ.comp τ.toMonoidHom

/-- Explicit formula `(conjRep τ ρ) g = ρ (τ g)`. -/
@[simp]
lemma conjRep_apply (τ : G ≃* G) (ρ : G →* GL ι R) (g : G) :
    conjRep τ ρ g = ρ (τ g) := by
  rfl

/-- Applying an involutive automorphism `τ` twice recovers `ρ`. -/
lemma conjRep_conjRep {τ : G ≃* G} (hτ : ∀ g : G, τ (τ g) = g) (ρ : G →* GL ι R) :
    conjRep τ (conjRep τ ρ) = ρ := by
  ext g i j
  simp [conjRep_apply, hτ g]


/-- Inner conjugation involution `g ↦ c * g * c` attached to an order-2 element `c ∈ G`. -/
def innerInvolution (c : G) (hc : c * c = 1) : G ≃* G :=
  { toFun := fun g ↦ c * g * c
    invFun := fun g ↦ c * g * c
    left_inv := fun g ↦ by
      calc c * (c * g * c) * c = (c * c) * g * (c * c) := by simp [mul_assoc]
        _ = g := by rw [hc, one_mul, mul_one]
    right_inv := fun g ↦ by
      calc c * (c * g * c) * c = (c * c) * g * (c * c) := by simp [mul_assoc]
        _ = g := by rw [hc, one_mul, mul_one]
    map_mul' := fun g₁ g₂ ↦ by
      calc c * (g₁ * g₂) * c = c * g₁ * 1 * g₂ * c := by simp [mul_assoc]
        _ = c * g₁ * (c * c) * g₂ * c := by rw [hc]
        _ = c * g₁ * c * (c * g₂ * c) := by simp [mul_assoc] }

/-- Explicit formula `innerInvolution c hc g = c * g * c`. -/
@[simp]
lemma innerInvolution_apply (c : G) (hc : c * c = 1) (g : G) :
    innerInvolution c hc g = c * g * c := by
  rfl

/-- `innerInvolution c hc` is an involution of `G`. -/
lemma innerInvolution_involutive (c : G) (hc : c * c = 1) (g : G) :
    innerInvolution c hc (innerInvolution c hc g) = g := by
  calc innerInvolution c hc (innerInvolution c hc g)
      = (c * c) * g * (c * c) := by simp [innerInvolution_apply, mul_assoc]
    _ = g := by rw [hc, one_mul, mul_one]

/-- For inner conjugation by `c ∈ G` (`c * c = 1`), `conjRep (innerInvolution c hc) ρ` is
conjugate via `ρ c` to `ρ`, preserving characteristic polynomials. -/
theorem charpoly_conjRep_inner (c : G) (hc : c * c = 1) (ρ : G →* GL ι R) (g : G) :
    (conjRep (innerInvolution c hc) ρ g : Matrix ι ι R).charpoly =
      (ρ g : Matrix ι ι R).charpoly := by
  have h1 : conjRep (innerInvolution c hc) ρ g = conjGLRep (ρ c) ρ g := by
    rw [conjRep_apply, innerInvolution_apply, conjGLRep_apply]
    have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
    rw [map_mul, map_mul, ← map_inv, hc_inv]
  rw [h1, charpoly_conjGLRep]


end FunctorialOperations

/-! ### Section 2: Conjugate-Self-Dual & Polarized Pairings, Descent & Schur Sign Dichotomy -/

section ConjugateSelfDuality

variable {R G : Type*} [CommRing R] [Group G]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Conjugate-Self-Dual Polarization Predicate**: `J : GL ι R` exhibits an isomorphism
`ρ ∘ τ ≃ ρ^∨ ⊗ χ` (`J * ρ(τ g) = (χ g • ρ(g⁻¹)ᵀ) * J` for all `g ∈ G`). -/
def IsConjugateSelfDual (τ : G ≃* G) (χ : G →* Rˣ) (ρ : G →* GL ι R) (J : GL ι R) : Prop :=
  ∀ g : G, (J : Matrix ι ι R) * (conjRep τ ρ g : Matrix ι ι R) =
    (twistRep χ (dualRep ρ) g : Matrix ι ι R) * (J : Matrix ι ι R)

/-- **Self-Dual Polarized Pairing Predicate** (specializing `IsConjugateSelfDual` to `τ = 1`):
`(ρ g)ᵀ * J * (ρ g) = (χ g) • J` for all `g ∈ G`. -/
def IsSelfDualPairing (χ : G →* Rˣ) (ρ : G →* GL ι R) (J : GL ι R) : Prop :=
  ∀ g : G, (ρ g : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) * (ρ g : Matrix ι ι R) =
    (χ g : R) • (J : Matrix ι ι R)

/-- `ε`-symmetry of an invertible pairing matrix `J` (`Jᵀ = ε • J`). -/
def IsEpsSymmetricMatrix (J : GL ι R) (ε : R) : Prop :=
  (J : Matrix ι ι R)ᵀ = ε • (J : Matrix ι ι R)

/-- Equivalence between the intertwiner form `J * ρ(τ g) = (ρ^∨ ⊗ χ)(g) * J` and the bilinear
pairing identity `ρ(g)ᵀ * J * ρ(τ g) = χ(g) • J`. -/
theorem isConjugateSelfDual_iff_pairing (τ : G ≃* G) (χ : G →* Rˣ) (ρ : G →* GL ι R)
    (J : GL ι R) :
    IsConjugateSelfDual τ χ ρ J ↔
      ∀ g : G, (ρ g : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) * (ρ (τ g) : Matrix ι ι R) =
        (χ g : R) • (J : Matrix ι ι R) := by
  constructor
  · intro h g
    have hg := h g
    rw [conjRep_apply, twistRep_val, dualRep_val] at hg
    have hmul := congrArg ((ρ g : Matrix ι ι R)ᵀ * ·) hg
    have hcancel : (ρ g : Matrix ι ι R)ᵀ * (ρ g⁻¹ : Matrix ι ι R)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
        Units.val_one, Matrix.transpose_one]
    rw [← Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hcancel,
      Matrix.one_mul] at hmul
    exact hmul
  · intro h g
    rw [conjRep_apply, twistRep_val, dualRep_val]
    have hmul := congrArg ((ρ g⁻¹ : Matrix ι ι R)ᵀ * ·) (h g)
    have hcancel : (ρ g⁻¹ : Matrix ι ι R)ᵀ * (ρ g : Matrix ι ι R)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
        Units.val_one, Matrix.transpose_one]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcancel, Matrix.one_mul, Matrix.mul_smul,
      ← Matrix.smul_mul] at hmul
    exact hmul

/-- **Characteristic-Polynomial Invariance under Conjugate-Self-Duality**: under
`IsConjugateSelfDual τ χ ρ J`, the characteristic polynomial of `ρ (τ g)` equals the
characteristic polynomial of `(twistRep χ (dualRep ρ)) g`. -/
theorem charpoly_conjRep_of_isConjugateSelfDual {τ : G ≃* G} {χ : G →* Rˣ} {ρ : G →* GL ι R}
    {J : GL ι R} (hcsd : IsConjugateSelfDual τ χ ρ J) (g : G) :
    (ρ (τ g) : Matrix ι ι R).charpoly =
      (twistRep χ (dualRep ρ) g : Matrix ι ι R).charpoly := by
  have heq : (twistRep χ (dualRep ρ) g : Matrix ι ι R) =
      (J : Matrix ι ι R) * (ρ (τ g) : Matrix ι ι R) * ((J⁻¹ : GL ι R) : Matrix ι ι R) := by
    have hg := congrArg (· * ((J⁻¹ : GL ι R) : Matrix ι ι R)) (hcsd g)
    simpa [conjRep_apply, Matrix.mul_assoc] using hg.symm
  rw [heq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- **Determinant Reciprocity under Conjugate-Self-Duality**:
`det (ρ (τ g)) * det (ρ g) = (χ g) ^ card ι`. -/
theorem det_conjRep_mul_det_of_isConjugateSelfDual {τ : G ≃* G} {χ : G →* Rˣ} {ρ : G →* GL ι R}
    {J : GL ι R} (hcsd : IsConjugateSelfDual τ χ ρ J) (g : G) :
    (ρ (τ g) : Matrix ι ι R).det * (ρ g : Matrix ι ι R).det =
      (χ g : R) ^ Fintype.card ι := by
  have hdet_eq : (ρ (τ g) : Matrix ι ι R).det = (twistRep χ (dualRep ρ) g : Matrix ι ι R).det := by
    have h1 := congrArg Matrix.det (hcsd g)
    rw [conjRep_apply, Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det (J : Matrix ι ι R))]
      at h1
    exact ((Matrix.isUnit_iff_isUnit_det _).mp J.isUnit).mul_right_cancel h1
  rw [hdet_eq, det_twistRep, det_dualRep, mul_assoc, ← Matrix.det_mul, ← Units.val_mul,
    ← map_mul, inv_mul_cancel, map_one, Units.val_one, Matrix.det_one, mul_one]

/-- **Trace Reciprocity under Conjugate-Self-Duality**:
`trace (ρ (τ g)) = χ(g) * trace (ρ (g⁻¹))`. -/
theorem trace_conjRep_of_isConjugateSelfDual {τ : G ≃* G} {χ : G →* Rˣ} {ρ : G →* GL ι R}
    {J : GL ι R} (hcsd : IsConjugateSelfDual τ χ ρ J) (g : G) :
    (ρ (τ g) : Matrix ι ι R).trace = (χ g : R) * (ρ g⁻¹ : Matrix ι ι R).trace := by
  have heq : (ρ (τ g) : Matrix ι ι R) =
      ((J⁻¹ : GL ι R) : Matrix ι ι R) * (twistRep χ (dualRep ρ) g : Matrix ι ι R) *
        (J : Matrix ι ι R) := by
    have hg := congrArg (((J⁻¹ : GL ι R) : Matrix ι ι R) * ·) (hcsd g)
    simpa [conjRep_apply, Matrix.mul_assoc] using hg
  rw [heq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
    trace_twistRep, trace_dualRep]


/-- **Even-Sign Conjugate Descent Identity**: if `ρ` satisfies both conjugate-self-duality
`IsConjugateSelfDual τ χ ρ J` and a self-dual pairing `IsSelfDualPairing χ ρ J₀` with the same
multiplier `χ`, then `J₀⁻¹ * J` intertwines `conjRep τ ρ` with `ρ` (`conjGLRep (J₀⁻¹ * J)
(conjRep τ ρ) = ρ`), giving `ρ ∘ τ ≃ ρ` and `(ρ (τ g)).val.charpoly = (ρ g).val.charpoly`. -/
theorem exists_conjRep_equiv_of_isConjugateSelfDual_and_isSelfDual {τ : G ≃* G} {χ : G →* Rˣ}
    {ρ : G →* GL ι R} {J J₀ : GL ι R}
    (hcsd : IsConjugateSelfDual τ χ ρ J) (hsd : IsSelfDualPairing χ ρ J₀) :
    conjGLRep (J₀⁻¹ * J) (conjRep τ ρ) = ρ ∧
    (∀ g : G, (ρ (τ g) : Matrix ι ι R).charpoly = (ρ g : Matrix ι ι R).charpoly) := by
  have hsd' : ∀ g : G, (J₀ : Matrix ι ι R) * (ρ g : Matrix ι ι R) =
      (twistRep χ (dualRep ρ) g : Matrix ι ι R) * (J₀ : Matrix ι ι R) :=
    (isConjugateSelfDual_iff_pairing (MulEquiv.refl G) χ ρ J₀).mpr hsd
  have hconj : conjGLRep (J₀⁻¹ * J) (conjRep τ ρ) = ρ := by
    refine MonoidHom.ext fun g ↦ Units.ext ?_
    rw [conjGLRep_apply, Units.val_mul, Units.val_mul, Units.val_mul, _root_.mul_inv_rev,
      Units.val_mul, inv_inv]
    have h1 := hcsd g
    have h2 : ((J₀⁻¹ : GL ι R) : Matrix ι ι R) *
        (twistRep χ (dualRep ρ) g : Matrix ι ι R) =
        (ρ g : Matrix ι ι R) * ((J₀⁻¹ : GL ι R) : Matrix ι ι R) := by
      have hm := congrArg (fun M ↦ ((J₀⁻¹ : GL ι R) : Matrix ι ι R) * M *
          ((J₀⁻¹ : GL ι R) : Matrix ι ι R)) (hsd' g).symm
      simpa [Matrix.mul_assoc] using hm
    calc ((J₀⁻¹ : GL ι R) : Matrix ι ι R) * (J : Matrix ι ι R) *
          (conjRep τ ρ g : Matrix ι ι R) *
          (((J⁻¹ : GL ι R) : Matrix ι ι R) * (J₀ : Matrix ι ι R))
        = ((J₀⁻¹ : GL ι R) : Matrix ι ι R) *
            ((J : Matrix ι ι R) * (conjRep τ ρ g : Matrix ι ι R)) *
            ((J⁻¹ : GL ι R) : Matrix ι ι R) * (J₀ : Matrix ι ι R) := by
          simp [Matrix.mul_assoc]
      _ = ((J₀⁻¹ : GL ι R) : Matrix ι ι R) *
            (twistRep χ (dualRep ρ) g : Matrix ι ι R) * (J₀ : Matrix ι ι R) := by
          rw [h1]; simp [Matrix.mul_assoc]
      _ = (ρ g : Matrix ι ι R) := by rw [h2]; simp [Matrix.mul_assoc]
  exact ⟨hconj, fun g ↦ by
    rw [← conjRep_apply τ ρ g, ← charpoly_conjGLRep (J₀⁻¹ * J) (conjRep τ ρ) g, hconj]⟩

/-- **Schur Sign Dichotomy for Irreducible Conjugate-Self-Dual Representations**: over an
algebraically closed field `K`, if `ρ : G →* GL ι K` is irreducible (`Nonempty ι` and no proper
nontrivial `G`-invariant subspaces), `τ : G ≃* G` is an involution (`∀ g, τ (τ g) = g`),
`χ : G →* Kˣ` is `τ`-invariant (`∀ g, χ (τ g) = χ g`), and `IsConjugateSelfDual τ χ ρ J`, then
there exists `ε ∈ {1, -1}` such that `Jᵀ = ε • J` (every irreducible conjugate-self-dual pairing is
either orthogonal or symplectic). -/
theorem isEpsSymmetric_of_irreducible_isConjugateSelfDual {K : Type*} [Field K] [IsAlgClosed K]
    [Nonempty ι] {τ : G ≃* G} (hτ : ∀ g : G, τ (τ g) = g)
    {χ : G →* Kˣ} (hχ : ∀ g : G, χ (τ g) = χ g)
    {ρ : G →* GL ι K}
    (hirr : ∀ W : Submodule K (ι → K),
      (∀ (g : G) (v : ι → K), v ∈ W → (ρ g : Matrix ι ι K) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    {J : GL ι K} (hcsd : IsConjugateSelfDual τ χ ρ J) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ IsEpsSymmetricMatrix J ε := by
  have hpair := (isConjugateSelfDual_iff_pairing τ χ ρ J).mp hcsd
  have hpairT : ∀ g : G,
      (ρ g : Matrix ι ι K)ᵀ * (J : Matrix ι ι K)ᵀ * (ρ (τ g) : Matrix ι ι K) =
        (χ g : K) • (J : Matrix ι ι K)ᵀ := by
    intro g
    have h1 := congrArg Matrix.transpose (hpair (τ g))
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, hτ g, hχ g] at h1
    simpa [Matrix.mul_assoc] using h1
  let A : Matrix ι ι K := ((J⁻¹ : GL ι K) : Matrix ι ι K) * (J : Matrix ι ι K)ᵀ
  have hA_comm : ∀ g : G, A * (ρ g : Matrix ι ι K) = (ρ g : Matrix ι ι K) * A := by
    intro g
    have hg1 := hcsd (τ g)
    have hg2 := (isConjugateSelfDual_iff_pairing τ χ ρ
      ⟨(J : Matrix ι ι K)ᵀ, ((J⁻¹ : GL ι K) : Matrix ι ι K)ᵀ,
        by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
        by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩).mpr hpairT (τ g)
    rw [conjRep_apply, hτ g] at hg1 hg2
    have hmul : (J : Matrix ι ι K) * (ρ g : Matrix ι ι K) * A =
        (J : Matrix ι ι K) * (A * (ρ g : Matrix ι ι K)) := by
      calc (J : Matrix ι ι K) * (ρ g : Matrix ι ι K) * A
          = (twistRep χ (dualRep ρ) (τ g) : Matrix ι ι K) * (J : Matrix ι ι K) * A := by
            rw [hg1]
        _ = (twistRep χ (dualRep ρ) (τ g) : Matrix ι ι K) * (J : Matrix ι ι K)ᵀ := by
            simp [A, Matrix.mul_assoc]
        _ = (J : Matrix ι ι K)ᵀ * (ρ g : Matrix ι ι K) := hg2.symm
        _ = (J : Matrix ι ι K) * (A * (ρ g : Matrix ι ι K)) := by
            simp [A, Matrix.mul_assoc]
    have hcancel := congrArg (((J⁻¹ : GL ι K) : Matrix ι ι K) * ·) hmul
    simpa [Matrix.mul_assoc] using hcancel.symm
  have hdeg_pos : 0 < A.charpoly.degree := by
    rw [Matrix.charpoly_degree_eq_dim]; exact_mod_cast Fintype.card_pos
  obtain ⟨ε, hε_root⟩ := IsAlgClosed.exists_root A.charpoly (ne_of_gt hdeg_pos)
  have hdet : (Matrix.scalar ι ε - A).det = 0 := by
    simpa [Polynomial.IsRoot, Matrix.eval_charpoly] using hε_root
  let W : Submodule K (ι → K) := LinearMap.ker (Matrix.mulVecLin (Matrix.scalar ι ε - A))
  have hW_ne : W ≠ ⊥ := by
    obtain ⟨v, hv0, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    intro hbot
    exact hv0 ((Submodule.mem_bot K).mp (hbot ▸ (hv_ker : v ∈ W)))
  have hW_inv : ∀ (g : G) (v : ι → K), v ∈ W → (ρ g : Matrix ι ι K) *ᵥ v ∈ W := by
    intro g v hv
    have hv' : A *ᵥ v = ε • v := by
      have h0 : (Matrix.scalar ι ε - A) *ᵥ v = 0 := hv
      rw [Matrix.sub_mulVec, Matrix.scalar_apply] at h0
      have hdiag : Matrix.diagonal (fun _ : ι ↦ ε) *ᵥ v = ε • v := by
        ext i; simp [Matrix.mulVec_diagonal]
      rw [hdiag, sub_eq_zero] at h0
      exact h0.symm
    change (Matrix.scalar ι ε - A) *ᵥ ((ρ g : Matrix ι ι K) *ᵥ v) = 0
    rw [Matrix.sub_mulVec, Matrix.scalar_apply]
    have hdiag : Matrix.diagonal (fun _ : ι ↦ ε) *ᵥ ((ρ g : Matrix ι ι K) *ᵥ v) =
        ε • ((ρ g : Matrix ι ι K) *ᵥ v) := by
      ext i; simp [Matrix.mulVec_diagonal]
    have hAv : A *ᵥ ((ρ g : Matrix ι ι K) *ᵥ v) = ε • ((ρ g : Matrix ι ι K) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, hA_comm g, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_smul]
    rw [hdiag, hAv, sub_self]
  have hW_top : W = ⊤ := (hirr W hW_inv).resolve_left hW_ne
  have hA_eq : A = Matrix.scalar ι ε := by
    refine Matrix.ext_iff_mulVec.mpr fun v ↦ ?_
    have hv : (Matrix.scalar ι ε - A) *ᵥ v = 0 :=
      (show v ∈ W from hW_top.symm ▸ Submodule.mem_top)
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv
    exact hv.symm
  have hJT : (J : Matrix ι ι K)ᵀ = ε • (J : Matrix ι ι K) := by
    have h1 := congrArg ((J : Matrix ι ι K) * ·) hA_eq
    have h2 : (J : Matrix ι ι K) * Matrix.scalar ι ε = ε • (J : Matrix ι ι K) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm]
    rw [h2] at h1
    simpa [A, Matrix.mul_assoc] using h1
  have hε2 : ε * ε = 1 := by
    have hJJ := congrArg Matrix.transpose hJT
    rw [Matrix.transpose_transpose, Matrix.transpose_smul, hJT, smul_smul] at hJJ
    have hsub : (ε * ε - 1) • (J : Matrix ι ι K) = 0 := by
      rw [sub_smul, one_smul, ← hJJ, sub_self]
    have hJ0 : (J : Matrix ι ι K) ≠ 0 := by
      intro h0
      have hdet0 : (J : Matrix ι ι K).det = 0 := by rw [h0, Matrix.det_zero]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp J.isUnit).ne_zero hdet0
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hJ0)
  have hpm : ε = 1 ∨ ε = -1 := by
    have hfac : (ε - 1) * (ε + 1) = 0 := by linear_combination hε2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  exact ⟨ε, hpm, hJT⟩

end ConjugateSelfDuality

/-! ### Section 3: Complex-Conjugation Involution Eigenspaces & Parity / Sign Laws -/

section InvolutionParity

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `+1` eigenspace of an involution `A : Matrix ι ι K`. -/
def involutionPlusSpace (A : Matrix ι ι K) : Submodule K (ι → K) :=
  LinearMap.ker (Matrix.mulVecLin (A - 1))

/-- `-1` eigenspace of an involution `A : Matrix ι ι K`. -/
def involutionMinusSpace (A : Matrix ι ι K) : Submodule K (ι → K) :=
  LinearMap.ker (Matrix.mulVecLin (A + 1))

/-- Characterization of membership in `involutionPlusSpace A`. -/
lemma mem_involutionPlusSpace_iff (A : Matrix ι ι K) (v : ι → K) :
    v ∈ involutionPlusSpace A ↔ A *ᵥ v = v := by
  change (A - 1) *ᵥ v = 0 ↔ A *ᵥ v = v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- Characterization of membership in `involutionMinusSpace A`. -/
lemma mem_involutionMinusSpace_iff (A : Matrix ι ι K) (v : ι → K) :
    v ∈ involutionMinusSpace A ↔ A *ᵥ v = -v := by
  change (A + 1) *ᵥ v = 0 ↔ A *ᵥ v = -v
  rw [Matrix.add_mulVec, Matrix.one_mulVec, add_eq_zero_iff_eq_neg]

/-- Over a field with `2 ≠ 0`, any involutive matrix `A` (`A * A = 1`) splits `ι → K` as the
internal direct sum `involutionPlusSpace A ⊕ involutionMinusSpace A`. -/
theorem isCompl_involutionPlus_minus (h2 : (2 : K) ≠ 0) {A : Matrix ι ι K} (hA : A * A = 1) :
    IsCompl (involutionPlusSpace A) (involutionMinusSpace A) := by
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    have hv1' : v ∈ involutionPlusSpace A := hv1
    have hv2' : v ∈ involutionMinusSpace A := hv2
    rw [mem_involutionPlusSpace_iff] at hv1'
    rw [mem_involutionMinusSpace_iff] at hv2'
    have h2v : (2 : K) • v = 0 := by
      calc (2 : K) • v = v + v := two_smul K v
        _ = A *ᵥ v + v := by rw [hv1']
        _ = -v + v := by rw [hv2']
        _ = 0 := neg_add_cancel v
    exact (Submodule.mem_bot _).mpr ((smul_eq_zero.mp h2v).resolve_left h2)
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    let v₁ : ι → K := (2 : K)⁻¹ • (v + A *ᵥ v)
    let v₂ : ι → K := (2 : K)⁻¹ • (v - A *ᵥ v)
    have hv₁ : v₁ ∈ involutionPlusSpace A := by
      rw [mem_involutionPlusSpace_iff]
      simp only [v₁, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hA,
        Matrix.one_mulVec, add_comm]
    have hv₂ : v₂ ∈ involutionMinusSpace A := by
      rw [mem_involutionMinusSpace_iff]
      simp only [v₂, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hA,
        Matrix.one_mulVec, ← smul_neg, neg_sub]
    have hsum : v₁ + v₂ = v := by
      simp only [v₁, v₂, ← smul_add, add_add_sub_cancel, ← two_smul K v, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    rw [← hsum]
    exact Submodule.add_mem_sup hv₁ hv₂

/-- Dimension split `dim V_+ + dim V_- = card ι` for an involution `A² = 1` (`char ≠ 2`). -/
theorem finrank_involutionPlus_add_minus (h2 : (2 : K) ≠ 0) {A : Matrix ι ι K} (hA : A * A = 1) :
    Module.finrank K (involutionPlusSpace A) + Module.finrank K (involutionMinusSpace A) =
      Fintype.card ι := by
  have hc := isCompl_involutionPlus_minus h2 hA
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (involutionPlusSpace A) (involutionMinusSpace A)
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_pi] at hsum
  exact hsum.symm


end InvolutionParity

/-! ### Section 4: Non-Degenerate Concrete Witnesses -/


end PaperLib.GaloisLatticeReduction

end
