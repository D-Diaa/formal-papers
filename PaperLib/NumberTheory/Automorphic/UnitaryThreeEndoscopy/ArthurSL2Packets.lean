/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import PaperLib.NumberTheory.Automorphic.UnitaryThreeEndoscopy.EndoscopicLGroup

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arthur $\mathrm{SL}_2$ Homomorphisms, Satake Transfers, and Signed Multiplicity

Under standard Lean axioms, this module develops the Arthur $\mathrm{SL}_2$-parameter algebra,
exact centralizer dichotomy, split and inert Satake parameter transfers, and signed global
multiplicity trace stabilization for endoscopy on quasi-split unitary groups in three variables,
following Rogawski (1990, §§4.8, 13.3, 14.6, 15.1).

## Main definitions

- `sl2Diag`, `sl2UpperUnip`, `sl2LowerUnip`, `sl2Weyl`, `sl2NegOne`: standard generators of
  $\mathrm{SL}_2(R)$ over any commutative ring $R$.
- `arthurTrivialSL2Hom`, `arthurEndoSL2Hom`, `sym2SL2Hom`, `sym2GL3Hom`, `sym2InvariantForm`,
  `sym2PinnedGL3Hom`: the three Arthur $\mathrm{SL}_2$-homomorphisms into $\mathrm{GL}_3(R)$
  (trivial, endoscopic $(2,1)$, and principal $\mathrm{Sym}^2$), the $\mathrm{Sym}^2$-invariant
  symmetric form, and the $\theta_3$-pinned complex realization.
- `arthurHalfNormUnit`, `arthurFullNormUnit`, `arthurSL2WeightMat`: local positive norm units
  $q^{1/2}, q \in \mathbb{C}^\times$ and Arthur weight matrix $\mathrm{diag}(q^{1/2}, q^{-1/2})$.
- `signedEndoscopicMultiplicity`: signed global Rogawski packet multiplicity
  $m(\pi(\varepsilon)) = \mathbf{1}_{\varepsilon_\psi \prod_v \varepsilon_v = 1} \in \{0, 1\}$.

## Main results

- `arthurEndoSL2Hom_injective`, `arthurEndoSL2Hom_comm_endoscopicElem3`,
  `dualInvolution3_arthurEndoSL2Hom_diag`,
  `endoscopicTwistMat_conj_dualInvolution3_arthurEndoSL2Hom`: injectivity, $s_H$-commutation, and
  twisted $\theta_3$-invariance of the endoscopic $\mathrm{SL}_2$-embedding.
- `sym2GL3Hom_eq_one_iff_of_isDomain`, `sym2GL3Hom_transpose_mul_invariantForm`,
  `sym2PinnedGL3Hom_transpose_mul_rogawskiPhi3`, `dualInvolution3_sym2PinnedGL3Hom`: exact kernel
  $\{\pm I_2\}$ over integral domains, invariant-form orthogonality over any commutative ring, and
  $\theta_3$-invariance of the pinned $\mathrm{Sym}^2$ embedding over $\mathbb{C}$.
- `comm_sym2GL3Hom_iff_mem_range_scalarGL3`, `comm_arthurEndoSL2Hom_iff_exists_diagGL3`,
  `endoscopicElem3_not_mem_range_scalarGL3`, `endoscopicElem3_not_comm_sym2GL3Hom_upperUnip`:
  exact centralizer theorems and the component-group $\mathbb{Z}/2\mathbb{Z}$ dichotomy for $s_H$.
- `arthurTrivial_satakeMatrix`, `arthurEndo_satakeMatrix`, `arthurPrincipal_satakeMatrix`,
  `arthurPrincipalPinned_satakeMatrix`: derivation of trivial, Saito--Kurokawa, and abelian split
  Satake diagonal parameters from Arthur $\mathrm{SL}_2$ weights.
- `isSplittingCharacter_eval_sq`, `rogawskiEndoscopicLEmbed_sq_of_eq_neg_one`,
  `rogawskiEndoscopicLEmbed_sq_diagGL2_left`, `rogawskiEndoscopicLEmbed_sq_one_left`:
  unramified inert Satake transfer under Rogawski's $L$-embedding $\xi_\mu$.
- `cast_signedEndoscopicMultiplicity_eq`, `signedEndoscopicMultiplicity_toggle`,
  `signedEndoscopicMultiplicity_add_neg`, `signedEndoscopicMultiplicity_empty_eq_one_iff`,
  `sum_powerset_signedEndoscopicMultiplicity_of_nonempty`, `signedDiscreteEndoscopicTrace`:
  signed global Rogawski multiplicity identities, spherical survival dichotomy, and trace
  stabilization.

## References

* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Annals of
  Mathematics Studies, vol. 123, Princeton University Press, 1990, ISBN 978-1-4008-8244-1,
  DOI `10.1515/9781400882441`, §§4.8, 13.3, 14.6, 15.1.
-/

public section

noncomputable section

open scoped BigOperators
open Matrix

namespace PaperLib.NumberTheory.Automorphic.UnitaryThreeEndoscopy

/-! ### 1. Standard $\mathrm{SL}_2$ Generators and Three Arthur $\mathrm{SL}_2$ Homomorphisms -/

/-- Diagonal matrix $\mathrm{diag}(u, u^{-1}) \in \mathrm{SL}_2(R)$. -/
def sl2Diag {R : Type*} [CommRing R] (u : Rˣ) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![(u : R), 0; 0, (↑u⁻¹ : R)], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      mul_zero, sub_zero, Units.mul_inv]⟩

/-- Underlying matrix of `sl2Diag`. -/
theorem sl2Diag_val {R : Type*} [CommRing R] (u : Rˣ) :
    (sl2Diag u : Matrix (Fin 2) (Fin 2) R) = !![(u : R), 0; 0, (↑u⁻¹ : R)] := by
  rfl

/-- Image of `sl2Diag u` in $\mathrm{GL}_2(R)$ is `diagGL2 u u⁻¹`. -/
theorem sl2Diag_toGL {R : Type*} [CommRing R] (u : Rˣ) :
    Matrix.SpecialLinearGroup.toGL (sl2Diag u) = diagGL2 u u⁻¹ := by
  apply Units.ext
  change (sl2Diag u : Matrix (Fin 2) (Fin 2) R) = (diagGL2 u u⁻¹ : Matrix (Fin 2) (Fin 2) R)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Diag_val, diagGL2_val]

/-- Upper unipotent matrix $\begin{pmatrix} 1 & t \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}_2(R)$. -/
def sl2UpperUnip {R : Type*} [CommRing R] (t : R) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, t; 0, 1], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      mul_one, mul_zero, sub_zero]⟩

/-- Underlying matrix of `sl2UpperUnip`. -/
theorem sl2UpperUnip_val {R : Type*} [CommRing R] (t : R) :
    (sl2UpperUnip t : Matrix (Fin 2) (Fin 2) R) = !![1, t; 0, 1] := by
  rfl

/-- Lower unipotent matrix $\begin{pmatrix} 1 & 0 \\ t & 1 \end{pmatrix} \in \mathrm{SL}_2(R)$. -/
def sl2LowerUnip {R : Type*} [CommRing R] (t : R) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, 0; t, 1], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      mul_one, zero_mul, sub_zero]⟩

/-- Underlying matrix of `sl2LowerUnip`. -/
theorem sl2LowerUnip_val {R : Type*} [CommRing R] (t : R) :
    (sl2LowerUnip t : Matrix (Fin 2) (Fin 2) R) = !![1, 0; t, 1] := by
  rfl

/-- Weyl element $\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \in \mathrm{SL}_2(R)$. -/
def sl2Weyl (R : Type*) [CommRing R] : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![0, 1; -1, 0], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      mul_zero, one_mul, zero_sub, neg_neg]⟩

/-- Underlying matrix of `sl2Weyl`. -/
theorem sl2Weyl_val (R : Type*) [CommRing R] :
    (sl2Weyl R : Matrix (Fin 2) (Fin 2) R) = !![0, 1; -1, 0] := by
  rfl

/-- Central involution $-I_2 \in \mathrm{SL}_2(R)$. -/
def sl2NegOne (R : Type*) [CommRing R] : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![-1, 0; 0, -1], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      mul_zero, sub_zero, neg_mul_neg, one_mul]⟩

/-- Underlying matrix of `sl2NegOne`. -/
theorem sl2NegOne_val (R : Type*) [CommRing R] :
    (sl2NegOne R : Matrix (Fin 2) (Fin 2) R) = !![-1, 0; 0, -1] := by
  rfl

/-- Trivial Arthur $\mathrm{SL}_2$-homomorphism $\mathrm{SL}_2(R) \to \mathrm{GL}_3(R)$
corresponding to tempered $A$-parameters. -/
def arthurTrivialSL2Hom (R : Type*) [CommRing R] :
    Matrix.SpecialLinearGroup (Fin 2) R →* GL (Fin 3) R :=
  1

/-- Evaluation of `arthurTrivialSL2Hom`. -/
theorem arthurTrivialSL2Hom_apply (R : Type*) [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    arthurTrivialSL2Hom R A = 1 := by
  rfl

/-- `dualInvolution3` fixes the image of `arthurTrivialSL2Hom`. -/
@[simp]
theorem dualInvolution3_arthurTrivialSL2Hom (R : Type*) [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    dualInvolution3 R (arthurTrivialSL2Hom R A) = arthurTrivialSL2Hom R A := by
  rw [arthurTrivialSL2Hom_apply, map_one]

/-- Endoscopic $(2, 1)$ Arthur $\mathrm{SL}_2$-homomorphism $\mathrm{SL}_2(R) \to \mathrm{GL}_3(R)$
given by $A \mapsto \iota(A, 1)$. -/
def arthurEndoSL2Hom (R : Type*) [CommRing R] :
    Matrix.SpecialLinearGroup (Fin 2) R →* GL (Fin 3) R :=
  (endoscopicEmbedHat R).comp
    ((MonoidHom.inl (GL (Fin 2) R) Rˣ).comp Matrix.SpecialLinearGroup.toGL)

/-- Evaluation of `arthurEndoSL2Hom`. -/
theorem arthurEndoSL2Hom_apply (R : Type*) [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    arthurEndoSL2Hom R A = endoscopicEmbedHat R (Matrix.SpecialLinearGroup.toGL A, 1) := by
  rfl

/-- Underlying $3 \times 3$ matrix of `arthurEndoSL2Hom`. -/
theorem arthurEndoSL2Hom_val (R : Type*) [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    (arthurEndoSL2Hom R A : Matrix (Fin 3) (Fin 3) R) =
      !![(A : Matrix (Fin 2) (Fin 2) R) 0 0, 0, (A : Matrix (Fin 2) (Fin 2) R) 0 1;
         0, 1, 0;
         (A : Matrix (Fin 2) (Fin 2) R) 1 0, 0, (A : Matrix (Fin 2) (Fin 2) R) 1 1] := by
  rw [arthurEndoSL2Hom_apply, endoscopicEmbedHat_val]
  rfl

/-- Diagonal evaluation of `arthurEndoSL2Hom`:
$\mathrm{diag}(u, u^{-1}) \mapsto \mathrm{diag}(u, 1, u^{-1})$. -/
theorem arthurEndoSL2Hom_diag {R : Type*} [CommRing R] (u : Rˣ) :
    arthurEndoSL2Hom R (sl2Diag u) = diagGL3 u 1 u⁻¹ := by
  rw [arthurEndoSL2Hom_apply, sl2Diag_toGL, endoscopicEmbedHat_diagGL2]

/-- `arthurEndoSL2Hom` is injective over every commutative ring $R$. -/
theorem arthurEndoSL2Hom_injective (R : Type*) [CommRing R] :
    Function.Injective (arthurEndoSL2Hom R) := by
  intro A B hAB
  have hp := endoscopicEmbedHat_injective R hAB
  have hgl : Matrix.SpecialLinearGroup.toGL A = Matrix.SpecialLinearGroup.toGL B :=
    congr_arg Prod.fst hp
  have hmat : (A : Matrix (Fin 2) (Fin 2) R) = (B : Matrix (Fin 2) (Fin 2) R) :=
    congr_arg Units.val hgl
  exact Subtype.ext hmat

/-- Every element in the image of `arthurEndoSL2Hom` commutes with $s_H$. -/
theorem arthurEndoSL2Hom_comm_endoscopicElem3 (R : Type*) [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    arthurEndoSL2Hom R A * endoscopicElem3 R = endoscopicElem3 R * arthurEndoSL2Hom R A :=
  endoscopicEmbedHat_comm_endoscopicElem3 R (Matrix.SpecialLinearGroup.toGL A, 1)

/-- $\theta_3$ fixes `arthurEndoSL2Hom R (sl2Diag u)`. -/
@[simp]
theorem dualInvolution3_arthurEndoSL2Hom_diag {R : Type*} [CommRing R] (u : Rˣ) :
    dualInvolution3 R (arthurEndoSL2Hom R (sl2Diag u)) = arthurEndoSL2Hom R (sl2Diag u) := by
  rw [arthurEndoSL2Hom_diag, dualInvolution3_diag, inv_inv, inv_one]

/-- Twisted $\theta_3$-invariance of `arthurEndoSL2Hom`:
$n_0\,\theta_3(\iota(A, 1))\,n_0^{-1} = \iota(A, 1)$ for all $A \in \mathrm{SL}_2(R)$. -/
theorem endoscopicTwistMat_conj_dualInvolution3_arthurEndoSL2Hom (R : Type*) [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    endoscopicTwistMat R * dualInvolution3 R (arthurEndoSL2Hom R A) *
      (endoscopicTwistMat R)⁻¹ = arthurEndoSL2Hom R A := by
  rw [arthurEndoSL2Hom_apply, endoscopicTwistMat_conj_dualInvolution3, dualInvolutionH_apply,
    inv_one, dualInvolution2_eq_scalar_mul]
  have hdet : Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL A) = 1 := by
    apply Units.ext
    change (A : Matrix (Fin 2) (Fin 2) R).det = 1
    exact A.2
  rw [hdet, inv_one, map_one, one_mul]

private def sym2Mat {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 3) (Fin 3) R :=
  !![M 0 0 ^ 2, M 0 0 * M 0 1, M 0 1 ^ 2;
     2 * M 0 0 * M 1 0, M 0 0 * M 1 1 + M 0 1 * M 1 0, 2 * M 0 1 * M 1 1;
     M 1 0 ^ 2, M 1 0 * M 1 1, M 1 1 ^ 2]

private theorem sym2Mat_one {R : Type*} [CommRing R] :
    sym2Mat (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym2Mat]

private theorem sym2Mat_mul {R : Type*} [CommRing R]
    (M N : Matrix (Fin 2) (Fin 2) R) :
    sym2Mat (M * N) = sym2Mat M * sym2Mat N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [sym2Mat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue]; ring)

private theorem sym2Mat_det {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    (sym2Mat M).det = M.det ^ 3 := by
  rw [sym2Mat, Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Principal symmetric-square homomorphism $\mathrm{Sym}^2 : \mathrm{SL}_2(R) \to \mathrm{SL}_3(R)$
in the integral basis $(x^2, 2xy, y^2)$. -/
def sym2SL2Hom (R : Type*) [CommRing R] :
    Matrix.SpecialLinearGroup (Fin 2) R →* Matrix.SpecialLinearGroup (Fin 3) R where
  toFun A :=
    ⟨sym2Mat (A : Matrix (Fin 2) (Fin 2) R), by
      rw [sym2Mat_det, A.2, one_pow]⟩
  map_one' := by
    ext i j
    exact congr_fun (congr_fun (sym2Mat_one (R := R)) i) j
  map_mul' A B := by
    ext i j
    exact congr_fun (congr_fun (sym2Mat_mul (A : Matrix (Fin 2) (Fin 2) R)
      (B : Matrix (Fin 2) (Fin 2) R)) i) j

/-- Underlying $3 \times 3$ matrix of `sym2SL2Hom`. -/
theorem sym2SL2Hom_val (R : Type*) [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    (sym2SL2Hom R A : Matrix (Fin 3) (Fin 3) R) =
      !![(A : Matrix (Fin 2) (Fin 2) R) 0 0 ^ 2,
         (A : Matrix (Fin 2) (Fin 2) R) 0 0 * (A : Matrix (Fin 2) (Fin 2) R) 0 1,
         (A : Matrix (Fin 2) (Fin 2) R) 0 1 ^ 2;
         2 * (A : Matrix (Fin 2) (Fin 2) R) 0 0 * (A : Matrix (Fin 2) (Fin 2) R) 1 0,
         (A : Matrix (Fin 2) (Fin 2) R) 0 0 * (A : Matrix (Fin 2) (Fin 2) R) 1 1 +
           (A : Matrix (Fin 2) (Fin 2) R) 0 1 * (A : Matrix (Fin 2) (Fin 2) R) 1 0,
         2 * (A : Matrix (Fin 2) (Fin 2) R) 0 1 * (A : Matrix (Fin 2) (Fin 2) R) 1 1;
         (A : Matrix (Fin 2) (Fin 2) R) 1 0 ^ 2,
         (A : Matrix (Fin 2) (Fin 2) R) 1 0 * (A : Matrix (Fin 2) (Fin 2) R) 1 1,
         (A : Matrix (Fin 2) (Fin 2) R) 1 1 ^ 2] := by
  rfl

/-- Principal Arthur $\mathrm{SL}_2$-homomorphism $\mathrm{Sym}^2 : \mathrm{SL}_2(R) \to
\mathrm{GL}_3(R)$. -/
def sym2GL3Hom (R : Type*) [CommRing R] :
    Matrix.SpecialLinearGroup (Fin 2) R →* GL (Fin 3) R :=
  Matrix.SpecialLinearGroup.toGL.comp (sym2SL2Hom R)

/-- Underlying $3 \times 3$ matrix of `sym2GL3Hom`. -/
theorem sym2GL3Hom_val (R : Type*) [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    (sym2GL3Hom R A : Matrix (Fin 3) (Fin 3) R) =
      (sym2SL2Hom R A : Matrix (Fin 3) (Fin 3) R) := by
  rfl

/-- Diagonal evaluation of `sym2GL3Hom`:
$\mathrm{diag}(u, u^{-1}) \mapsto \mathrm{diag}(u^2, 1, u^{-2})$. -/
theorem sym2GL3Hom_diag {R : Type*} [CommRing R] (u : Rˣ) :
    sym2GL3Hom R (sl2Diag u) = diagGL3 (u ^ 2) 1 ((u ^ 2)⁻¹) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym2GL3Hom_val, sym2SL2Hom_val, sl2Diag_val, diagGL3_val,
      Units.val_pow_eq_pow_val]

/-- `sym2GL3Hom` kills the central involution $-I_2 \in \mathrm{SL}_2(R)$. -/
@[simp]
theorem sym2GL3Hom_sl2NegOne (R : Type*) [CommRing R] :
    sym2GL3Hom R (sl2NegOne R) = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym2GL3Hom_val, sym2SL2Hom_val, sl2NegOne_val]

/-- `sym2GL3Hom` maps the Weyl element `sl2Weyl R` to Rogawski's pinning matrix $\Phi_3$. -/
@[simp]
theorem sym2GL3Hom_sl2Weyl (R : Type*) [CommRing R] :
    sym2GL3Hom R (sl2Weyl R) = rogawskiPhi3 R := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym2GL3Hom_val, sym2SL2Hom_val, sl2Weyl_val, rogawskiPhi3_val]

/-- Exact kernel characterization over an integral domain:
$\mathrm{Sym}^2(A) = I_3 \iff A \in \{I_2, -I_2\}$. -/
theorem sym2GL3Hom_eq_one_iff_of_isDomain {R : Type*} [CommRing R] [IsDomain R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    sym2GL3Hom R A = 1 ↔ A = 1 ∨ A = sl2NegOne R := by
  constructor
  · intro hA
    have hmat : (sym2GL3Hom R A : Matrix (Fin 3) (Fin 3) R) = 1 := by
      rw [hA]
      rfl
    set a : R := (A : Matrix (Fin 2) (Fin 2) R) 0 0
    set b : R := (A : Matrix (Fin 2) (Fin 2) R) 0 1
    set c : R := (A : Matrix (Fin 2) (Fin 2) R) 1 0
    set d : R := (A : Matrix (Fin 2) (Fin 2) R) 1 1
    have ha2 : a ^ 2 = 1 := by
      simpa [sym2GL3Hom_val, sym2SL2Hom_val, a] using congr_fun (congr_fun hmat 0) 0
    have hab : a * b = 0 := by
      simpa [sym2GL3Hom_val, sym2SL2Hom_val, a, b] using congr_fun (congr_fun hmat 0) 1
    have hcd : c * d = 0 := by
      simpa [sym2GL3Hom_val, sym2SL2Hom_val, c, d] using congr_fun (congr_fun hmat 2) 1
    have hd2 : d ^ 2 = 1 := by
      simpa [sym2GL3Hom_val, sym2SL2Hom_val, d] using congr_fun (congr_fun hmat 2) 2
    have hmid : a * d + b * c = 1 := by
      simpa [sym2GL3Hom_val, sym2SL2Hom_val, a, b, c, d] using congr_fun (congr_fun hmat 1) 1
    have hb : b = 0 := by
      calc
        b = 1 * b := (one_mul b).symm
        _ = a ^ 2 * b := by rw [ha2]
        _ = a * (a * b) := by ring
        _ = 0 := by rw [hab, mul_zero]
    have hc : c = 0 := by
      calc
        c = c * 1 := (mul_one c).symm
        _ = c * d ^ 2 := by rw [hd2]
        _ = (c * d) * d := by ring
        _ = 0 := by rw [hcd, zero_mul]
    have had : a * d = 1 := by
      simpa [hb, hc] using hmid
    have hd : d = a := by
      calc
        d = 1 * d := (one_mul d).symm
        _ = a ^ 2 * d := by rw [ha2]
        _ = a * (a * d) := by ring
        _ = a := by rw [had, mul_one]
    rcases sq_eq_one_iff.mp ha2 with ha1 | ha_neg
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, b, c, d, hb, hc, hd, ha1]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sl2NegOne_val, a, b, c, d, hb, hc, hd, ha_neg]
  · rintro (rfl | rfl)
    · exact map_one _
    · exact sym2GL3Hom_sl2NegOne R

/-- Whenever $-1 \ne 1$ in $R$, `sym2GL3Hom R` is not injective because $-I_2 \ne I_2$ lies in its
kernel. -/
theorem sym2GL3Hom_not_injective {R : Type*} [CommRing R] (hneg : (-1 : R) ≠ 1) :
    ¬ Function.Injective (sym2GL3Hom R) := by
  intro hinj
  have heq : sl2NegOne R = 1 := hinj (by rw [sym2GL3Hom_sl2NegOne, map_one])
  have h00 : (sl2NegOne R : Matrix (Fin 2) (Fin 2) R) 0 0 =
      ((1 : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 := by
    rw [heq]
  simp only [sl2NegOne_val, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at h00
  exact hneg h00

/-- Symmetric bilinear form $F = \begin{pmatrix} 0 & 0 & 2 \\ 0 & -1 & 0 \\ 2 & 0 & 0 \end{pmatrix}$
preserved by `sym2GL3Hom R` over every commutative ring $R$. -/
def sym2InvariantForm (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, 2; 0, -1, 0; 2, 0, 0]

/-- Explicit matrix value of `sym2InvariantForm`. -/
theorem sym2InvariantForm_val (R : Type*) [CommRing R] :
    sym2InvariantForm R = !![0, 0, 2; 0, -1, 0; 2, 0, 0] := by
  rfl

private theorem sym2InvariantForm_mul_sym2Mat {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    sym2InvariantForm R * sym2Mat M =
      !![2 * M 1 0 ^ 2, 2 * (M 1 0 * M 1 1), 2 * M 1 1 ^ 2;
         -(2 * M 0 0 * M 1 0), -(M 0 0 * M 1 1 + M 0 1 * M 1 0), -(2 * M 0 1 * M 1 1);
         2 * M 0 0 ^ 2, 2 * (M 0 0 * M 0 1), 2 * M 0 1 ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym2InvariantForm_val, sym2Mat, Matrix.mul_apply, Fin.sum_univ_three]

/-- Orthogonal invariance of `sym2InvariantForm` under `sym2GL3Hom R` over every commutative ring
$R$: ${}^t\mathrm{Sym}^2(A) \cdot F \cdot \mathrm{Sym}^2(A) = F$. -/
theorem sym2GL3Hom_transpose_mul_invariantForm (R : Type*) [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    (sym2GL3Hom R A : Matrix (Fin 3) (Fin 3) R)ᵀ * sym2InvariantForm R *
      (sym2GL3Hom R A : Matrix (Fin 3) (Fin 3) R) = sym2InvariantForm R := by
  set M : Matrix (Fin 2) (Fin 2) R := A.1
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact A.2
  change (sym2Mat M)ᵀ * sym2InvariantForm R * sym2Mat M = sym2InvariantForm R
  rw [Matrix.mul_assoc, sym2InvariantForm_mul_sym2Mat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [sym2Mat, sym2InvariantForm_val, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue]
  · ring
  · ring
  · calc
      _ = 2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) ^ 2 := by ring
      _ = 2 := by rw [hdet]; ring
  · ring
  · calc
      _ = -(M 0 0 * M 1 1 - M 0 1 * M 1 0) ^ 2 := by ring
      _ = -1 := by rw [hdet]; ring
  · ring
  · calc
      _ = 2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) ^ 2 := by ring
      _ = 2 := by rw [hdet]; ring
  · ring
  · ring

private def sqrt2Unit : ℂˣ :=
  Units.mk0 (Real.sqrt 2 : ℂ) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')

private theorem sqrt2Unit_val : (sqrt2Unit : ℂ) = (Real.sqrt 2 : ℂ) := rfl

private theorem sqrt2Unit_inv_val : (↑sqrt2Unit⁻¹ : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ := rfl

private theorem sqrt2_sq_complex : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem sqrt2_inv_mul_two_complex : (Real.sqrt 2 : ℂ)⁻¹ * 2 = (Real.sqrt 2 : ℂ) := by
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [← sqrt2_sq_complex, sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private def sym2PinnedScale : GL (Fin 3) ℂ :=
  diagGL3 1 sqrt2Unit 1

/-- $\theta_3$-pinned symmetric-square homomorphism $\mathrm{SL}_2(\mathbb{C}) \to
\mathrm{GL}_3(\mathbb{C})$, obtained by conjugating `sym2GL3Hom ℂ` by
$\mathrm{diag}(1, \sqrt{2}, 1)^{-1}$. -/
def sym2PinnedGL3Hom : Matrix.SpecialLinearGroup (Fin 2) ℂ →* GL (Fin 3) ℂ :=
  (MulAut.conj sym2PinnedScale⁻¹).toMonoidHom.comp (sym2GL3Hom ℂ)

/-- Explicit matrix entries of `sym2PinnedGL3Hom`. -/
theorem sym2PinnedGL3Hom_val (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (sym2PinnedGL3Hom A : Matrix (Fin 3) (Fin 3) ℂ) =
      !![(A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ 2,
         (Real.sqrt 2 : ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
           (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1,
         (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ^ 2;
         (Real.sqrt 2 : ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
           (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0,
         (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 +
           (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0,
         (Real.sqrt 2 : ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
           (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1;
         (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ^ 2,
         (Real.sqrt 2 : ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
           (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1,
         (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ^ 2] := by
  change ((sym2PinnedScale⁻¹ * sym2GL3Hom ℂ A * sym2PinnedScale : GL (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ) = _
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, sym2PinnedScale,
    diagGL3_inv, diagGL3_val, diagGL3_val, sym2GL3Hom_val, sym2SL2Hom_val]
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · suffices (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
        (Real.sqrt 2 : ℂ) =
        (Real.sqrt 2 : ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
          (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, sqrt2Unit_val]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · suffices (Real.sqrt 2 : ℂ)⁻¹ *
        (2 * (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0) =
        (Real.sqrt 2 : ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
          (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, sqrt2Unit_inv_val]
    rw [← mul_assoc, ← mul_assoc, sqrt2_inv_mul_two_complex]
  · suffices (Real.sqrt 2 : ℂ)⁻¹ *
        ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 +
          (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0) *
        (Real.sqrt 2 : ℂ) =
        (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 +
          (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, sqrt2Unit_val, sqrt2Unit_inv_val]
    rw [mul_comm ((Real.sqrt 2 : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ hne, mul_one]
  · suffices (Real.sqrt 2 : ℂ)⁻¹ *
        (2 * (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1) =
        (Real.sqrt 2 : ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
          (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, sqrt2Unit_inv_val]
    rw [← mul_assoc, ← mul_assoc, sqrt2_inv_mul_two_complex]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · suffices (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
        (Real.sqrt 2 : ℂ) =
        (Real.sqrt 2 : ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
          (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, sqrt2Unit_val]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Diagonal evaluation of `sym2PinnedGL3Hom`. -/
theorem sym2PinnedGL3Hom_diag (u : ℂˣ) :
    sym2PinnedGL3Hom (sl2Diag u) = diagGL3 (u ^ 2) 1 ((u ^ 2)⁻¹) := by
  change sym2PinnedScale⁻¹ * sym2GL3Hom ℂ (sl2Diag u) * sym2PinnedScale = _
  rw [sym2GL3Hom_diag, sym2PinnedScale, diagGL3_inv, diagGL3_mul, diagGL3_mul]
  simp only [inv_one, one_mul, mul_one, inv_mul_cancel]

private theorem sym2PinnedScale_transpose :
    (sym2PinnedScale : Matrix (Fin 3) (Fin 3) ℂ)ᵀ =
      (sym2PinnedScale : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [sym2PinnedScale, diagGL3_val, Matrix.diagonal_transpose]

private theorem sym2PinnedScale_inv_transpose :
    (↑sym2PinnedScale⁻¹ : Matrix (Fin 3) (Fin 3) ℂ)ᵀ =
      (↑sym2PinnedScale⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [sym2PinnedScale, diagGL3_inv, diagGL3_val, Matrix.diagonal_transpose]

private theorem sym2PinnedScale_inv_phi3_inv :
    (↑sym2PinnedScale⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) *
      (rogawskiPhi3 ℂ : Matrix (Fin 3) (Fin 3) ℂ) *
      (↑sym2PinnedScale⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) =
      (2 : ℂ)⁻¹ • sym2InvariantForm ℂ := by
  have hinv_sq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, sqrt2_sq_complex]
  rw [sym2PinnedScale, diagGL3_inv, diagGL3_val, rogawskiPhi3_val, sym2InvariantForm_val]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · suffices -((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) = -((2 : ℂ)⁻¹) by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, sqrt2Unit_inv_val]
    rw [hinv_sq]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]

private theorem sym2PinnedScale_invariantForm_scale :
    (sym2PinnedScale : Matrix (Fin 3) (Fin 3) ℂ) * ((2 : ℂ)⁻¹ • sym2InvariantForm ℂ) *
      (sym2PinnedScale : Matrix (Fin 3) (Fin 3) ℂ) =
      (rogawskiPhi3 ℂ : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [sym2PinnedScale, diagGL3_val, rogawskiPhi3_val, sym2InvariantForm_val]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · suffices (Real.sqrt 2 : ℂ) * -((2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ) = -1 by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, sqrt2Unit_val]
    calc
      (Real.sqrt 2 : ℂ) * -((2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)
          = -((2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ) ^ 2) := by ring
      _ = -1 := by rw [sqrt2_sq_complex, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- $\Phi_3$-orthogonality of `sym2PinnedGL3Hom`:
${}^t P(A) \cdot \Phi_3 \cdot P(A) = \Phi_3$ for all $A \in \mathrm{SL}_2(\mathbb{C})$. -/
theorem sym2PinnedGL3Hom_transpose_mul_rogawskiPhi3
    (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (sym2PinnedGL3Hom A : Matrix (Fin 3) (Fin 3) ℂ)ᵀ *
      (rogawskiPhi3 ℂ : Matrix (Fin 3) (Fin 3) ℂ) *
      (sym2PinnedGL3Hom A : Matrix (Fin 3) (Fin 3) ℂ) =
      (rogawskiPhi3 ℂ : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hP : (sym2PinnedGL3Hom A : Matrix (Fin 3) (Fin 3) ℂ) =
      (↑sym2PinnedScale⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) *
        (sym2GL3Hom ℂ A : Matrix (Fin 3) (Fin 3) ℂ) *
        (sym2PinnedScale : Matrix (Fin 3) (Fin 3) ℂ) := rfl
  rw [hP, Matrix.transpose_mul, Matrix.transpose_mul, sym2PinnedScale_transpose,
    sym2PinnedScale_inv_transpose]
  calc
    (sym2PinnedScale : Matrix (Fin 3) (Fin 3) ℂ) *
        ((sym2GL3Hom ℂ A : Matrix (Fin 3) (Fin 3) ℂ)ᵀ *
          (↑sym2PinnedScale⁻¹ : Matrix (Fin 3) (Fin 3) ℂ)) *
        (rogawskiPhi3 ℂ : Matrix (Fin 3) (Fin 3) ℂ) *
        ((↑sym2PinnedScale⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) *
          (sym2GL3Hom ℂ A : Matrix (Fin 3) (Fin 3) ℂ) *
          (sym2PinnedScale : Matrix (Fin 3) (Fin 3) ℂ))
        = (sym2PinnedScale : Matrix (Fin 3) (Fin 3) ℂ) *
            ((sym2GL3Hom ℂ A : Matrix (Fin 3) (Fin 3) ℂ)ᵀ *
              ((↑sym2PinnedScale⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) *
                (rogawskiPhi3 ℂ : Matrix (Fin 3) (Fin 3) ℂ) *
                (↑sym2PinnedScale⁻¹ : Matrix (Fin 3) (Fin 3) ℂ)) *
              (sym2GL3Hom ℂ A : Matrix (Fin 3) (Fin 3) ℂ)) *
            (sym2PinnedScale : Matrix (Fin 3) (Fin 3) ℂ) := by
          simp only [Matrix.mul_assoc]
    _ = (sym2PinnedScale : Matrix (Fin 3) (Fin 3) ℂ) *
          ((2 : ℂ)⁻¹ • ((sym2GL3Hom ℂ A : Matrix (Fin 3) (Fin 3) ℂ)ᵀ *
            sym2InvariantForm ℂ * (sym2GL3Hom ℂ A : Matrix (Fin 3) (Fin 3) ℂ))) *
          (sym2PinnedScale : Matrix (Fin 3) (Fin 3) ℂ) := by
          rw [sym2PinnedScale_inv_phi3_inv, Matrix.mul_smul, Matrix.smul_mul]
    _ = (rogawskiPhi3 ℂ : Matrix (Fin 3) (Fin 3) ℂ) := by
          rw [sym2GL3Hom_transpose_mul_invariantForm, sym2PinnedScale_invariantForm_scale]

/-- $\theta_3$-invariance of `sym2PinnedGL3Hom`:
$\theta_3(P(A)) = P(A)$ for all $A \in \mathrm{SL}_2(\mathbb{C})$. -/
@[simp]
theorem dualInvolution3_sym2PinnedGL3Hom (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    dualInvolution3 ℂ (sym2PinnedGL3Hom A) = sym2PinnedGL3Hom A := by
  have horth := sym2PinnedGL3Hom_transpose_mul_rogawskiPhi3 A
  apply Units.ext
  rw [dualInvolution3_apply, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.GeneralLinearGroup.coe_mul, rogawskiPhi3_inv, glInvTranspose_val]
  have h1 : (↑(sym2PinnedGL3Hom A)⁻¹ : Matrix (Fin 3) (Fin 3) ℂ)ᵀ *
      (sym2PinnedGL3Hom A : Matrix (Fin 3) (Fin 3) ℂ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have hphi2 : (rogawskiPhi3 ℂ : Matrix (Fin 3) (Fin 3) ℂ) *
      (rogawskiPhi3 ℂ : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
    rw [← Units.val_mul, rogawskiPhi3_sq, Units.val_one]
  calc
    (rogawskiPhi3 ℂ : Matrix (Fin 3) (Fin 3) ℂ) *
        (↑(sym2PinnedGL3Hom A)⁻¹ : Matrix (Fin 3) (Fin 3) ℂ)ᵀ *
        (rogawskiPhi3 ℂ : Matrix (Fin 3) (Fin 3) ℂ)
        = (rogawskiPhi3 ℂ : Matrix (Fin 3) (Fin 3) ℂ) *
            (↑(sym2PinnedGL3Hom A)⁻¹ : Matrix (Fin 3) (Fin 3) ℂ)ᵀ *
            ((sym2PinnedGL3Hom A : Matrix (Fin 3) (Fin 3) ℂ)ᵀ *
              (rogawskiPhi3 ℂ : Matrix (Fin 3) (Fin 3) ℂ) *
              (sym2PinnedGL3Hom A : Matrix (Fin 3) (Fin 3) ℂ)) := by rw [horth]
    _ = (rogawskiPhi3 ℂ : Matrix (Fin 3) (Fin 3) ℂ) *
          ((↑(sym2PinnedGL3Hom A)⁻¹ : Matrix (Fin 3) (Fin 3) ℂ)ᵀ *
            (sym2PinnedGL3Hom A : Matrix (Fin 3) (Fin 3) ℂ)ᵀ) *
          (rogawskiPhi3 ℂ : Matrix (Fin 3) (Fin 3) ℂ) *
          (sym2PinnedGL3Hom A : Matrix (Fin 3) (Fin 3) ℂ) := by
        simp only [Matrix.mul_assoc]
    _ = ((rogawskiPhi3 ℂ : Matrix (Fin 3) (Fin 3) ℂ) *
          (rogawskiPhi3 ℂ : Matrix (Fin 3) (Fin 3) ℂ)) *
          (sym2PinnedGL3Hom A : Matrix (Fin 3) (Fin 3) ℂ) := by
        rw [h1, mul_one]
    _ = (sym2PinnedGL3Hom A : Matrix (Fin 3) (Fin 3) ℂ) := by
        rw [hphi2, one_mul]

/-! ### 2. Exact Centralizer Theorems and Component-Group $s_H$ Dichotomy -/

/-- Exact centralizer of $\mathrm{Sym}^2(\mathrm{SL}_2(R))$ in $\mathrm{GL}_3(R)$: when
$2 \in R^\times$, an element $g \in \mathrm{GL}_3(R)$ commutes with the entire image of
`sym2GL3Hom R` if and only if $g$ is scalar. -/
theorem comm_sym2GL3Hom_iff_mem_range_scalarGL3 {R : Type*} [CommRing R]
    (h2 : IsUnit (2 : R)) (g : GL (Fin 3) R) :
    (∀ A : Matrix.SpecialLinearGroup (Fin 2) R,
      g * sym2GL3Hom R A = sym2GL3Hom R A * g) ↔ g ∈ Set.range (scalarGL3 (R := R)) := by
  constructor
  · intro hcomm
    have hW : (g : Matrix (Fin 3) (Fin 3) R) * (rogawskiPhi3 R : Matrix (Fin 3) (Fin 3) R) =
        (rogawskiPhi3 R : Matrix (Fin 3) (Fin 3) R) * (g : Matrix (Fin 3) (Fin 3) R) := by
      have h := congr_arg Units.val (hcomm (sl2Weyl R))
      simpa only [Units.val_mul, sym2GL3Hom_sl2Weyl] using h
    have hU : (g : Matrix (Fin 3) (Fin 3) R) *
          (sym2GL3Hom R (sl2UpperUnip 1) : Matrix (Fin 3) (Fin 3) R) =
        (sym2GL3Hom R (sl2UpperUnip 1) : Matrix (Fin 3) (Fin 3) R) *
          (g : Matrix (Fin 3) (Fin 3) R) := by
      simpa only [Units.val_mul] using congr_arg Units.val (hcomm (sl2UpperUnip 1))
    set G : Matrix (Fin 3) (Fin 3) R := g.1
    have hW00 : G 0 2 = G 2 0 := by
      simpa [G, rogawskiPhi3_val, Matrix.mul_apply, Fin.sum_univ_three] using
        congr_fun (congr_fun hW 0) 0
    have hW01 : -G 0 1 = G 2 1 := by
      simpa [G, rogawskiPhi3_val, Matrix.mul_apply, Fin.sum_univ_three] using
        congr_fun (congr_fun hW 0) 1
    have hW02 : G 0 0 = G 2 2 := by
      simpa [G, rogawskiPhi3_val, Matrix.mul_apply, Fin.sum_univ_three] using
        congr_fun (congr_fun hW 0) 2
    have hW10 : G 1 2 = -G 1 0 := by
      simpa [G, rogawskiPhi3_val, Matrix.mul_apply, Fin.sum_univ_three] using
        congr_fun (congr_fun hW 1) 0
    have hU21 : G 2 0 + G 2 1 = G 2 1 := by
      simpa [G, sym2GL3Hom_val, sym2SL2Hom_val, sl2UpperUnip_val, Matrix.mul_apply,
        Fin.sum_univ_three] using congr_fun (congr_fun hU 2) 1
    have hg20 : G 2 0 = 0 := by simpa using hU21
    have hg02 : G 0 2 = 0 := hW00.trans hg20
    have hU00 : G 0 0 = G 0 0 + G 1 0 + G 2 0 := by
      simpa [G, sym2GL3Hom_val, sym2SL2Hom_val, sl2UpperUnip_val, Matrix.mul_apply,
        Fin.sum_univ_three] using congr_fun (congr_fun hU 0) 0
    have hg10 : G 1 0 = 0 := by
      rw [hg20, add_zero] at hU00
      simpa using hU00.symm
    have hg12 : G 1 2 = 0 := by rw [hW10, hg10, neg_zero]
    have hU22 : G 2 0 + G 2 1 * 2 + G 2 2 = G 2 2 := by
      simpa [G, sym2GL3Hom_val, sym2SL2Hom_val, sl2UpperUnip_val, Matrix.mul_apply,
        Fin.sum_univ_three] using congr_fun (congr_fun hU 2) 2
    have h2g21 : G 2 1 * (2 : R) = 0 := by
      rw [hg20, zero_add] at hU22
      simpa using hU22
    have hg21 : G 2 1 = 0 := h2.mul_left_eq_zero.mp h2g21
    have hg01 : G 0 1 = 0 := by
      have : -G 0 1 = 0 := hW01.trans hg21
      exact neg_eq_zero.mp this
    have hU01 : G 0 0 + G 0 1 = G 0 1 + G 1 1 + G 2 1 := by
      simpa [G, sym2GL3Hom_val, sym2SL2Hom_val, sl2UpperUnip_val, Matrix.mul_apply,
        Fin.sum_univ_three] using congr_fun (congr_fun hU 0) 1
    have hg11 : G 1 1 = G 0 0 := by
      rw [hg01, hg21, add_zero, zero_add, add_zero] at hU01
      exact hU01.symm
    have hmul1 : G 0 0 * (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) 0 0 = 1 := by
      have h0 := congr_fun (congr_fun (Units.mul_inv g) 0) 0
      simpa [G, Matrix.mul_apply, Fin.sum_univ_three, hg01, hg02] using h0
    have hmul2 : (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) 0 0 * G 0 0 = 1 := by
      rw [mul_comm]
      exact hmul1
    refine ⟨⟨G 0 0, (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) 0 0, hmul1, hmul2⟩, ?_⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scalarGL3_val, G, hg01, hg02, hg10, hg12, hg20, hg21, hg11, hW02]
  · rintro ⟨u, rfl⟩ A
    exact scalarGL3_mul_comm u (sym2GL3Hom R A)

/-- Exact centralizer of `arthurEndoSL2Hom R` in $\mathrm{GL}_3(R)$ over any commutative ring $R$:
an element commutes with all $\iota(A, 1)$ ($A \in \mathrm{SL}_2(R)$) if and only if it has the
form $\mathrm{diag}(a, b, a)$ for $a, b \in R^\times$. -/
theorem comm_arthurEndoSL2Hom_iff_exists_diagGL3 {R : Type*} [CommRing R] (g : GL (Fin 3) R) :
    (∀ A : Matrix.SpecialLinearGroup (Fin 2) R,
      g * arthurEndoSL2Hom R A = arthurEndoSL2Hom R A * g) ↔
      ∃ a b : Rˣ, g = diagGL3 a b a := by
  constructor
  · intro hcomm
    have hU : (g : Matrix (Fin 3) (Fin 3) R) *
          (arthurEndoSL2Hom R (sl2UpperUnip 1) : Matrix (Fin 3) (Fin 3) R) =
        (arthurEndoSL2Hom R (sl2UpperUnip 1) : Matrix (Fin 3) (Fin 3) R) *
          (g : Matrix (Fin 3) (Fin 3) R) := by
      simpa only [Units.val_mul] using congr_arg Units.val (hcomm (sl2UpperUnip 1))
    have hL : (g : Matrix (Fin 3) (Fin 3) R) *
          (arthurEndoSL2Hom R (sl2LowerUnip 1) : Matrix (Fin 3) (Fin 3) R) =
        (arthurEndoSL2Hom R (sl2LowerUnip 1) : Matrix (Fin 3) (Fin 3) R) *
          (g : Matrix (Fin 3) (Fin 3) R) := by
      simpa only [Units.val_mul] using congr_arg Units.val (hcomm (sl2LowerUnip 1))
    set G : Matrix (Fin 3) (Fin 3) R := g.1
    have hU00 : G 0 0 = G 0 0 + G 2 0 := by
      simpa [G, arthurEndoSL2Hom_val, sl2UpperUnip_val, Matrix.mul_apply, Fin.sum_univ_three] using
        congr_fun (congr_fun hU 0) 0
    have hg20 : G 2 0 = 0 := by simpa using hU00.symm
    have hU01 : G 0 1 = G 0 1 + G 2 1 := by
      simpa [G, arthurEndoSL2Hom_val, sl2UpperUnip_val, Matrix.mul_apply, Fin.sum_univ_three] using
        congr_fun (congr_fun hU 0) 1
    have hg21 : G 2 1 = 0 := by simpa using hU01.symm
    have hU12 : G 1 0 + G 1 2 = G 1 2 := by
      simpa [G, arthurEndoSL2Hom_val, sl2UpperUnip_val, Matrix.mul_apply, Fin.sum_univ_three] using
        congr_fun (congr_fun hU 1) 2
    have hg10 : G 1 0 = 0 := by simpa using hU12
    have hU02 : G 0 0 + G 0 2 = G 0 2 + G 2 2 := by
      simpa [G, arthurEndoSL2Hom_val, sl2UpperUnip_val, Matrix.mul_apply, Fin.sum_univ_three] using
        congr_fun (congr_fun hU 0) 2
    have hg00_22 : G 0 0 = G 2 2 := by
      rw [add_comm (G 0 2)] at hU02
      exact add_right_cancel hU02
    have hL00 : G 0 0 + G 0 2 = G 0 0 := by
      simpa [G, arthurEndoSL2Hom_val, sl2LowerUnip_val, Matrix.mul_apply, Fin.sum_univ_three] using
        congr_fun (congr_fun hL 0) 0
    have hg02 : G 0 2 = 0 := by simpa using hL00
    have hL10 : G 1 0 + G 1 2 = G 1 0 := by
      simpa [G, arthurEndoSL2Hom_val, sl2LowerUnip_val, Matrix.mul_apply, Fin.sum_univ_three] using
        congr_fun (congr_fun hL 1) 0
    have hg12 : G 1 2 = 0 := by simpa using hL10
    have hL21 : G 2 1 = G 0 1 + G 2 1 := by
      simpa [G, arthurEndoSL2Hom_val, sl2LowerUnip_val, Matrix.mul_apply, Fin.sum_univ_three] using
        congr_fun (congr_fun hL 2) 1
    have hg01 : G 0 1 = 0 := by simpa using hL21.symm
    have ha1 : G 0 0 * (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) 0 0 = 1 := by
      have h0 := congr_fun (congr_fun (Units.mul_inv g) 0) 0
      simpa [G, Matrix.mul_apply, Fin.sum_univ_three, hg01, hg02] using h0
    have ha2 : (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) 0 0 * G 0 0 = 1 := by
      rw [mul_comm]; exact ha1
    have hb1 : G 1 1 * (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) 1 1 = 1 := by
      have h1 := congr_fun (congr_fun (Units.mul_inv g) 1) 1
      simpa [G, Matrix.mul_apply, Fin.sum_univ_three, hg10, hg12] using h1
    have hb2 : (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) 1 1 * G 1 1 = 1 := by
      rw [mul_comm]; exact hb1
    refine ⟨⟨G 0 0, (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) 0 0, ha1, ha2⟩,
      ⟨G 1 1, (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) 1 1, hb1, hb2⟩, ?_⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagGL3_val, G, hg01, hg02, hg10, hg12, hg20, hg21, hg00_22]
  · rintro ⟨a, b, rfl⟩ A
    have hd : diagGL3 a b a = endoscopicEmbedHat R (scalarGL2 a, b) := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagGL3_val, endoscopicEmbedHat_val, scalarGL2_val]
    rw [hd, arthurEndoSL2Hom_apply, ← map_mul, ← map_mul]
    congr 1
    exact Prod.ext (scalarGL2_mul_comm a _) (by simp)

/-- Order-$2$ relation $s_H^2 = 1$ in power notation. -/
@[simp]
theorem endoscopicElem3_pow_two (R : Type*) [CommRing R] :
    endoscopicElem3 R ^ 2 = 1 := by
  rw [sq, endoscopicElem3_sq]

/-- Whenever $-1 \ne 1$ in $R^\times$, $s_H$ is non-scalar in $\mathrm{GL}_3(R)$. -/
theorem endoscopicElem3_not_mem_range_scalarGL3 {R : Type*} [CommRing R]
    (hneg : (-1 : Rˣ) ≠ 1) :
    endoscopicElem3 R ∉ Set.range (scalarGL3 (R := R)) := by
  rintro ⟨u, hu⟩
  have h00 : (scalarGL3 u : Matrix (Fin 3) (Fin 3) R) 0 0 =
      (endoscopicElem3 R : Matrix (Fin 3) (Fin 3) R) 0 0 := by rw [hu]
  have h11 : (scalarGL3 u : Matrix (Fin 3) (Fin 3) R) 1 1 =
      (endoscopicElem3 R : Matrix (Fin 3) (Fin 3) R) 1 1 := by rw [hu]
  simp only [scalarGL3_val, endoscopicElem3_val, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h00 h11
  apply hneg
  apply Units.ext
  exact h11.symm.trans h00

/-- Whenever $-1 \ne 1$ in $R$, $s_H$ fails to commute with $\mathrm{Sym}^2(U_1)$. -/
theorem endoscopicElem3_not_comm_sym2GL3Hom_upperUnip {R : Type*} [CommRing R]
    (hneg : (-1 : R) ≠ 1) :
    endoscopicElem3 R * sym2GL3Hom R (sl2UpperUnip 1) ≠
      sym2GL3Hom R (sl2UpperUnip 1) * endoscopicElem3 R := by
  intro hcomm
  have hmat : ((endoscopicElem3 R * sym2GL3Hom R (sl2UpperUnip 1) : GL (Fin 3) R) :
        Matrix (Fin 3) (Fin 3) R) =
      ((sym2GL3Hom R (sl2UpperUnip 1) * endoscopicElem3 R : GL (Fin 3) R) :
        Matrix (Fin 3) (Fin 3) R) := congr_arg Units.val hcomm
  have h01 := congr_fun (congr_fun hmat 0) 1
  simp [endoscopicElem3_val, sym2GL3Hom_val, sym2SL2Hom_val,
    sl2UpperUnip_val, Matrix.mul_apply, Fin.sum_univ_three] at h01
  exact hneg h01.symm

/-! ### 3. Arthur $\mathrm{SL}_2$ Satake Evaluation -/

/-- Ring-general trivial Arthur Satake evaluation:
$\mathrm{diag}(\chi, \chi, \chi) \cdot \psi_{\mathrm{triv}}(\mathrm{diag}(u, u^{-1})) =
\mathrm{diag}(\chi, \chi, \chi)$. -/
theorem arthurTrivial_satake_eval {R : Type*} [CommRing R] (u χ : Rˣ) :
    diagGL3 χ χ χ * arthurTrivialSL2Hom R (sl2Diag u) = diagGL3 χ χ χ := by
  rw [arthurTrivialSL2Hom_apply, mul_one]

/-- Ring-general endoscopic Arthur Satake evaluation:
$\iota(\chi I_2, \chi') \cdot \psi_{\mathrm{endo}}(\mathrm{diag}(u, u^{-1})) =
\mathrm{diag}(u \chi, \chi', u^{-1} \chi)$. -/
theorem arthurEndo_satake_eval {R : Type*} [CommRing R] (u χ χ' : Rˣ) :
    endoscopicEmbedHat R (scalarGL2 χ, χ') * arthurEndoSL2Hom R (sl2Diag u) =
      diagGL3 (u * χ) χ' (u⁻¹ * χ) := by
  have hleft : endoscopicEmbedHat R (scalarGL2 χ, χ') = diagGL3 χ χ' χ := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [endoscopicEmbedHat_val, scalarGL2_val, diagGL3_val]
  rw [hleft, arthurEndoSL2Hom_diag, diagGL3_mul, mul_one, mul_comm χ u, mul_comm χ u⁻¹]

/-- Ring-general principal Arthur Satake evaluation:
$\mathrm{diag}(\chi, \chi, \chi) \cdot \mathrm{Sym}^2(\mathrm{diag}(u, u^{-1})) =
\mathrm{diag}(u^2 \chi, \chi, u^{-2} \chi)$. -/
theorem arthurPrincipal_satake_eval {R : Type*} [CommRing R] (u χ : Rˣ) :
    diagGL3 χ χ χ * sym2GL3Hom R (sl2Diag u) = diagGL3 (u ^ 2 * χ) χ ((u ^ 2)⁻¹ * χ) := by
  rw [sym2GL3Hom_diag, diagGL3_mul, mul_one, mul_comm χ (u ^ 2), mul_comm χ (u ^ 2)⁻¹]

/-- Complex pinned principal Arthur Satake evaluation. -/
theorem arthurPrincipalPinned_satake_eval (u χ : ℂˣ) :
    diagGL3 χ χ χ * sym2PinnedGL3Hom (sl2Diag u) = diagGL3 (u ^ 2 * χ) χ ((u ^ 2)⁻¹ * χ) := by
  rw [sym2PinnedGL3Hom_diag, diagGL3_mul, mul_one, mul_comm χ (u ^ 2), mul_comm χ (u ^ 2)⁻¹]

private def arthurPosNorm (q : ℕ) : ℝ :=
  if q = 0 then 1 else (q : ℝ)

private theorem arthurPosNorm_pos (q : ℕ) : 0 < arthurPosNorm q := by
  dsimp only [arthurPosNorm]
  split_ifs with hq
  · norm_num
  · exact_mod_cast Nat.pos_of_ne_zero hq

private theorem arthurPosNorm_of_one_le {q : ℕ} (hq : 1 ≤ q) : arthurPosNorm q = (q : ℝ) := by
  have hne : q ≠ 0 := by omega
  dsimp only [arthurPosNorm]
  exact ite_eq_right_iff.mpr (fun h => absurd h hne)

/-- Local positive square-root norm unit $q^{1/2} \in \mathbb{C}^\times$ (with $1$ at $q = 0$). -/
def arthurHalfNormUnit (q : ℕ) : ℂˣ :=
  Units.mk0 (Real.sqrt (arthurPosNorm q) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (arthurPosNorm_pos q)).ne')

/-- Local positive norm unit $q \in \mathbb{C}^\times$ (with $1$ at $q = 0$). -/
def arthurFullNormUnit (q : ℕ) : ℂˣ :=
  Units.mk0 (arthurPosNorm q : ℂ)
    (Complex.ofReal_ne_zero.mpr (arthurPosNorm_pos q).ne')

/-- Evaluation of `arthurHalfNormUnit` for $q \ge 1$. -/
theorem arthurHalfNormUnit_val_of_one_le {q : ℕ} (hq : 1 ≤ q) :
    (arthurHalfNormUnit q : ℂ) = (Real.sqrt (q : ℝ) : ℂ) := by
  change (Real.sqrt (arthurPosNorm q) : ℂ) = (Real.sqrt (q : ℝ) : ℂ)
  rw [arthurPosNorm_of_one_le hq]

/-- Evaluation of `arthurFullNormUnit` for $q \ge 1$. -/
theorem arthurFullNormUnit_val_of_one_le {q : ℕ} (hq : 1 ≤ q) :
    (arthurFullNormUnit q : ℂ) = (q : ℂ) := by
  change (arthurPosNorm q : ℂ) = (q : ℂ)
  rw [arthurPosNorm_of_one_le hq, Complex.ofReal_natCast]

/-- Exact squaring law $(q^{1/2})^2 = q$ in $\mathbb{C}^\times$ for every $q \in \mathbb{N}$. -/
@[simp]
theorem arthurHalfNormUnit_sq (q : ℕ) :
    arthurHalfNormUnit q ^ 2 = arthurFullNormUnit q := by
  apply Units.ext
  change (Real.sqrt (arthurPosNorm q) : ℂ) ^ 2 = (arthurPosNorm q : ℂ)
  rw [← Complex.ofReal_pow, Real.sq_sqrt (arthurPosNorm_pos q).le]

/-- Arthur $\mathrm{SL}_2(\mathbb{C})$ weight matrix
$\mathrm{diag}(q^{1/2}, q^{-1/2}) \in \mathrm{SL}_2(\mathbb{C})$. -/
def arthurSL2WeightMat (q : ℕ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  sl2Diag (arthurHalfNormUnit q)

/-- Underlying matrix of `arthurSL2WeightMat`. -/
theorem arthurSL2WeightMat_val (q : ℕ) :
    (arthurSL2WeightMat q : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(arthurHalfNormUnit q : ℂ), 0; 0, (↑(arthurHalfNormUnit q)⁻¹ : ℂ)] := by
  rfl

/-- Trivial Arthur Satake matrix evaluation:
$\mathrm{diag}(\chi, \chi, \chi) \cdot \psi_{\mathrm{triv}}(\mathrm{diag}(q^{1/2}, q^{-1/2})) =
\mathrm{diag}(\chi, \chi, \chi)$. -/
theorem arthurTrivial_satakeMatrix (q : ℕ) (χ : ℂˣ) :
    diagGL3 χ χ χ * arthurTrivialSL2Hom ℂ (arthurSL2WeightMat q) = diagGL3 χ χ χ :=
  arthurTrivial_satake_eval (arthurHalfNormUnit q) χ

/-- Endoscopic Saito--Kurokawa Satake matrix evaluation:
$\iota(\chi I_2, \chi') \cdot \psi_{\mathrm{endo}}(\mathrm{diag}(q^{1/2}, q^{-1/2})) =
\mathrm{diag}(q^{1/2} \chi, \chi', q^{-1/2} \chi)$. -/
theorem arthurEndo_satakeMatrix (q : ℕ) (χ χ' : ℂˣ) :
    endoscopicEmbedHat ℂ (scalarGL2 χ, χ') * arthurEndoSL2Hom ℂ (arthurSL2WeightMat q) =
      diagGL3 (arthurHalfNormUnit q * χ) χ' ((arthurHalfNormUnit q)⁻¹ * χ) :=
  arthurEndo_satake_eval (arthurHalfNormUnit q) χ χ'

/-- Principal abelian Satake matrix evaluation:
$\mathrm{diag}(\chi, \chi, \chi) \cdot \mathrm{Sym}^2(\mathrm{diag}(q^{1/2}, q^{-1/2})) =
\mathrm{diag}(q \chi, \chi, q^{-1} \chi)$. -/
theorem arthurPrincipal_satakeMatrix (q : ℕ) (χ : ℂˣ) :
    diagGL3 χ χ χ * sym2GL3Hom ℂ (arthurSL2WeightMat q) =
      diagGL3 (arthurFullNormUnit q * χ) χ ((arthurFullNormUnit q)⁻¹ * χ) := by
  change diagGL3 χ χ χ * sym2GL3Hom ℂ (sl2Diag (arthurHalfNormUnit q)) = _
  rw [arthurPrincipal_satake_eval, arthurHalfNormUnit_sq]

/-- Pinned principal abelian Satake matrix evaluation. -/
theorem arthurPrincipalPinned_satakeMatrix (q : ℕ) (χ : ℂˣ) :
    diagGL3 χ χ χ * sym2PinnedGL3Hom (arthurSL2WeightMat q) =
      diagGL3 (arthurFullNormUnit q * χ) χ ((arthurFullNormUnit q)⁻¹ * χ) := by
  change diagGL3 χ χ χ * sym2PinnedGL3Hom (sl2Diag (arthurHalfNormUnit q)) = _
  rw [arthurPrincipalPinned_satake_eval, arthurHalfNormUnit_sq]

/-! ### 4. Unramified Inert Satake Transfer under $\xi_\mu$ -/

/-- Every splitting character evaluates to $-1$ on the square of any element in the non-trivial
coset $\omega^{-1}(-1)$. -/
theorem isSplittingCharacter_eval_sq {R : Type*} [CommRing R] {W : Type*} [Group W]
    {ω : W →* ℤˣ} {σ : W} {hσ : ω σ = -1} {μ : ω.ker →* Rˣ}
    (hμ : IsSplittingCharacter ω σ hσ μ) {w : W} (hw : ω w = -1) :
    μ ⟨w ^ 2, sq_mem_ker_of_eq_neg_one hw⟩ = -1 := by
  rcases (isSplittingCharacter_iff ω σ hσ μ).mp hμ with ⟨hsq, hconj⟩
  set e : ω.ker := ⟨w * σ⁻¹, mul_inv_mem_ker_of_eq_neg_one hσ hw⟩
  have hker : (⟨w ^ 2, sq_mem_ker_of_eq_neg_one hw⟩ : ω.ker) =
      e * ⟨σ * (e : W) * σ⁻¹, conj_mem_ker σ e⟩ * ⟨σ ^ 2, sq_mem_ker_of_eq_neg_one hσ⟩ := by
    ext
    change w ^ 2 = w * σ⁻¹ * (σ * (w * σ⁻¹) * σ⁻¹) * σ ^ 2
    rw [sq, sq]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  rw [hker, map_mul, map_mul, hconj e, hsq, mul_inv_cancel, one_mul]

/-- Square of an inert-coset element under Rogawski's endoscopic $L$-embedding $\xi_\mu$:
for any $h \in \mathrm{GL}_2(R)$, $z \in R^\times$, and $w \in W$ with $\omega(w) = -1$,
$\xi_\mu(\langle (h, z), w \rangle)^2 =
\langle \iota(-h \cdot \theta_2(h), 1), w^2 \rangle$. -/
theorem rogawskiEndoscopicLEmbed_sq_of_eq_neg_one {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ)
    (hμ : IsSplittingCharacter ω σ hσ μ)
    (h : GL (Fin 2) R) (z : Rˣ) {w : W} (hw : ω w = -1) :
    rogawskiEndoscopicLEmbed ω σ hσ μ hμ ⟨(h, z), w⟩ ^ 2 =
      ⟨endoscopicEmbedHat R (scalarGL2 (-1) * (h * dualInvolution2 R h), 1), w ^ 2⟩ := by
  rw [← map_pow, sq]
  have hprod : (⟨(h, z), w⟩ : LGroupU21 R ω) * ⟨(h, z), w⟩ =
      ⟨(h * dualInvolution2 R h, 1), w ^ 2⟩ := by
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, lGroupActionH_of_eq_neg_one hw, dualInvolutionH_apply,
        Prod.mk_mul_mk, mul_inv_cancel]
    · exact (sq w).symm
  rw [hprod, rogawskiEndoscopicLEmbed_apply,
    endoscopicLMap_of_eq_one ω σ hσ μ _ _ (sq_mem_ker_of_eq_neg_one hw),
    isSplittingCharacter_eval_sq hμ hw]

/-- Inert Satake transfer on diagonal elements of $\widehat{H}$:
the $\mathrm{GL}_3(R)$ component of
$\xi_\mu(\langle (\mathrm{diag}(a, b), z), w \rangle)^2$ equals
$\mathrm{diag}(-(a b^{-1}), 1, -(b a^{-1}))$. -/
theorem rogawskiEndoscopicLEmbed_sq_diagGL2_left {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ)
    (hμ : IsSplittingCharacter ω σ hσ μ)
    (a b z : Rˣ) {w : W} (hw : ω w = -1) :
    (rogawskiEndoscopicLEmbed ω σ hσ μ hμ ⟨(diagGL2 a b, z), w⟩ ^ 2).left =
      diagGL3 (-(a * b⁻¹)) 1 (-(b * a⁻¹)) := by
  rw [rogawskiEndoscopicLEmbed_sq_of_eq_neg_one ω σ hσ μ hμ (diagGL2 a b) z hw]
  change endoscopicEmbedHat R
      (scalarGL2 (-1) * (diagGL2 a b * dualInvolution2 R (diagGL2 a b)), 1) =
    diagGL3 (-(a * b⁻¹)) 1 (-(b * a⁻¹))
  rw [dualInvolution2_diag]
  have hdiag : scalarGL2 (-1 : Rˣ) * (diagGL2 a b * diagGL2 b⁻¹ a⁻¹) =
      diagGL2 (-(a * b⁻¹)) (-(b * a⁻¹)) := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scalarGL2_val, diagGL2_val, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hdiag, endoscopicEmbedHat_diagGL2]

/-- Trivial $H$-packet specialization at $a = 1, b = 1$: the $\mathrm{GL}_3(R)$ component of
$\xi_\mu(\langle (I_2, z), w \rangle)^2$ equals
$\mathrm{diag}(-1, 1, -1) = (-I_3) \cdot s_H$. -/
theorem rogawskiEndoscopicLEmbed_sq_one_left {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ)
    (hμ : IsSplittingCharacter ω σ hσ μ)
    (z : Rˣ) {w : W} (hw : ω w = -1) :
    (rogawskiEndoscopicLEmbed ω σ hσ μ hμ ⟨(1, z), w⟩ ^ 2).left = diagGL3 (-1) 1 (-1) ∧
      diagGL3 (-1) 1 (-1) = scalarGL3 (-1) * endoscopicElem3 R := by
  have h1 : (1 : GL (Fin 2) R) = diagGL2 1 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagGL2_val]
  refine ⟨?_, ?_⟩
  · rw [h1, rogawskiEndoscopicLEmbed_sq_diagGL2_left ω σ hσ μ hμ 1 1 z hw]
    simp
  · apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagGL3_val, scalarGL3_val, endoscopicElem3_val, Matrix.mul_apply, Fin.sum_univ_three]

/-! ### 5. Signed Global Rogawski Multiplicity Formula and Trace Stabilization -/

/-- Signed global Rogawski packet multiplicity $m_{\varepsilon_\psi}(A) \in \{0, 1\}$, equal to $1$
when $\varepsilon_\psi (-1)^{|A|} = 1$ and $0$ otherwise. -/
def signedEndoscopicMultiplicity {PlaceF : Type*} (epsPsi : ℤ) (negLocus : Finset PlaceF) : ℕ :=
  if epsPsi * (-1 : ℤ) ^ negLocus.card = 1 then 1 else 0

/-- Integrality bound: `signedEndoscopicMultiplicity` takes values in $\{0, 1\}$. -/
theorem signedEndoscopicMultiplicity_eq_zero_or_one {PlaceF : Type*}
    (epsPsi : ℤ) (A : Finset PlaceF) :
    (signedEndoscopicMultiplicity epsPsi A = 0 ∨ signedEndoscopicMultiplicity epsPsi A = 1) ∧
      signedEndoscopicMultiplicity epsPsi A ≤ 1 := by
  dsimp only [signedEndoscopicMultiplicity]
  split_ifs
  · exact ⟨Or.inr rfl, le_rfl⟩
  · exact ⟨Or.inl rfl, Nat.zero_le 1⟩

/-- Criterion for `signedEndoscopicMultiplicity epsPsi A = 1`. -/
theorem signedEndoscopicMultiplicity_eq_one_iff {PlaceF : Type*}
    (epsPsi : ℤ) (A : Finset PlaceF) :
    signedEndoscopicMultiplicity epsPsi A = 1 ↔ epsPsi * (-1 : ℤ) ^ A.card = 1 := by
  dsimp only [signedEndoscopicMultiplicity]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h0 => False.elim (by omega), fun hh => False.elim (h hh)⟩

/-- For $\varepsilon_\psi = 1$, `signedEndoscopicMultiplicity 1 A = 1` if and only if $|A|$ is
even. -/
theorem signedEndoscopicMultiplicity_one_eq_one_iff {PlaceF : Type*} (A : Finset PlaceF) :
    signedEndoscopicMultiplicity 1 A = 1 ↔ Even A.card := by
  rw [signedEndoscopicMultiplicity_eq_one_iff, one_mul]
  rcases Nat.even_or_odd A.card with hev | hodd
  · rw [hev.neg_one_pow]
    exact ⟨fun _ => hev, fun _ => rfl⟩
  · rw [hodd.neg_one_pow]
    exact ⟨fun h => False.elim (by omega),
      fun hev => False.elim ((Nat.not_even_iff_odd.mpr hodd) hev)⟩

/-- Complex character projection identity: for $\varepsilon_\psi \in \{\pm 1\}$,
$m_{\varepsilon_\psi}(A) = \frac{1 + \varepsilon_\psi (-1)^{|A|}}{2}$ in $\mathbb{C}$. -/
theorem cast_signedEndoscopicMultiplicity_eq {PlaceF : Type*}
    {epsPsi : ℤ} (heps : epsPsi = 1 ∨ epsPsi = -1) (A : Finset PlaceF) :
    (signedEndoscopicMultiplicity epsPsi A : ℂ) =
      (1 + (epsPsi : ℂ) * (-1 : ℂ) ^ A.card) / 2 := by
  rcases heps with rfl | rfl <;> rcases Nat.even_or_odd A.card with hev | hodd
  · have hm : signedEndoscopicMultiplicity (1 : ℤ) A = 1 :=
      (signedEndoscopicMultiplicity_eq_one_iff 1 A).mpr (by rw [one_mul, hev.neg_one_pow])
    rw [hm, hev.neg_one_pow]
    norm_num
  · have hm : signedEndoscopicMultiplicity (1 : ℤ) A = 0 := by
      dsimp only [signedEndoscopicMultiplicity]
      rw [one_mul, hodd.neg_one_pow]
      decide
    rw [hm, hodd.neg_one_pow]
    norm_num
  · have hm : signedEndoscopicMultiplicity (-1 : ℤ) A = 0 := by
      dsimp only [signedEndoscopicMultiplicity]
      rw [hev.neg_one_pow]
      decide
    rw [hm, hev.neg_one_pow]
    norm_num
  · have hm : signedEndoscopicMultiplicity (-1 : ℤ) A = 1 :=
      (signedEndoscopicMultiplicity_eq_one_iff (-1) A).mpr (by rw [hodd.neg_one_pow]; norm_num)
    rw [hm, hodd.neg_one_pow]
    norm_num

/-- Toggling membership of a single place $v_0$ swaps multiplicity between $0$ and $1$. -/
theorem signedEndoscopicMultiplicity_toggle {PlaceF : Type*} [DecidableEq PlaceF]
    {epsPsi : ℤ} (heps : epsPsi = 1 ∨ epsPsi = -1) (v₀ : PlaceF) (A : Finset PlaceF) :
    signedEndoscopicMultiplicity epsPsi A +
      signedEndoscopicMultiplicity epsPsi (if v₀ ∈ A then A.erase v₀ else insert v₀ A) = 1 := by
  have hcast : ((signedEndoscopicMultiplicity epsPsi A +
      signedEndoscopicMultiplicity epsPsi
        (if v₀ ∈ A then A.erase v₀ else insert v₀ A) : ℕ) : ℂ) = 1 := by
    rw [Nat.cast_add, cast_signedEndoscopicMultiplicity_eq heps,
      cast_signedEndoscopicMultiplicity_eq heps]
    have hpow : (-1 : ℂ) ^ (if v₀ ∈ A then A.erase v₀ else insert v₀ A).card =
        -((-1 : ℂ) ^ A.card) := by
      split_ifs with hv
      · have hcard : A.card = (A.erase v₀).card + 1 := (Finset.card_erase_add_one hv).symm
        rw [hcard, pow_succ]
        ring
      · rw [Finset.card_insert_of_notMem hv, pow_succ]
        ring
    rw [hpow]
    ring
  exact_mod_cast hcast

/-- Negating the global Arthur sign $\varepsilon_\psi \mapsto -\varepsilon_\psi$ swaps multiplicity
between $0$ and $1$. -/
theorem signedEndoscopicMultiplicity_add_neg {PlaceF : Type*}
    {epsPsi : ℤ} (heps : epsPsi = 1 ∨ epsPsi = -1) (A : Finset PlaceF) :
    signedEndoscopicMultiplicity epsPsi A + signedEndoscopicMultiplicity (-epsPsi) A = 1 := by
  have hneg : -epsPsi = 1 ∨ -epsPsi = -1 := by
    rcases heps with rfl | rfl <;> simp
  have hcast : ((signedEndoscopicMultiplicity epsPsi A +
      signedEndoscopicMultiplicity (-epsPsi) A : ℕ) : ℂ) = 1 := by
    rw [Nat.cast_add, cast_signedEndoscopicMultiplicity_eq heps,
      cast_signedEndoscopicMultiplicity_eq hneg]
    push_cast
    ring
  exact_mod_cast hcast

/-- Spherical survival dichotomy: the everywhere-spherical constituent $A = \emptyset$ occurs with
multiplicity $1$ if and only if $\varepsilon_\psi = 1$. -/
theorem signedEndoscopicMultiplicity_empty_eq_one_iff {PlaceF : Type*} (epsPsi : ℤ) :
    signedEndoscopicMultiplicity epsPsi (∅ : Finset PlaceF) = 1 ↔ epsPsi = 1 := by
  rw [signedEndoscopicMultiplicity_eq_one_iff, Finset.card_empty, pow_zero, mul_one]

/-- Over any nonempty finite locus $S$, exactly $2^{|S| - 1}$ local sign profiles survive for
either global sign $\varepsilon_\psi \in \{\pm 1\}$. -/
theorem sum_powerset_signedEndoscopicMultiplicity_of_nonempty {PlaceF : Type*}
    {epsPsi : ℤ} (heps : epsPsi = 1 ∨ epsPsi = -1) {S : Finset PlaceF} (hS : S.Nonempty) :
    ∑ A ∈ S.powerset, signedEndoscopicMultiplicity epsPsi A = 2 ^ (S.card - 1) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hS
  let toggle : Finset PlaceF → Finset PlaceF := fun A => if v₀ ∈ A then A.erase v₀ else insert v₀ A
  have hinv : ∀ A : Finset PlaceF, toggle (toggle A) = A := by
    intro A
    dsimp only [toggle]
    split_ifs with h1 h2 h3
    · exact absurd h2 (Finset.notMem_erase v₀ A)
    · exact Finset.insert_erase h1
    · exact Finset.erase_insert h1
    · exact absurd (Finset.mem_insert_self v₀ A) h3
  have hmap : ∀ A ∈ S.powerset, toggle A ∈ S.powerset := by
    intro A hA
    rw [Finset.mem_powerset] at hA ⊢
    dsimp only [toggle]
    split_ifs with hv
    · exact Finset.Subset.trans (Finset.erase_subset v₀ A) hA
    · exact Finset.insert_subset_iff.mpr ⟨hv₀, hA⟩
  have hbij :
      ∑ A ∈ S.powerset, signedEndoscopicMultiplicity epsPsi (toggle A) =
        ∑ A ∈ S.powerset, signedEndoscopicMultiplicity epsPsi A := by
    refine Finset.sum_bij (fun A _ => toggle A) hmap ?_ ?_ ?_
    · intro A₁ _ A₂ _ heq
      rw [← hinv A₁, heq, hinv A₂]
    · intro B hB
      exact ⟨toggle B, hmap B hB, hinv B⟩
    · intro _ _
      rfl
  have hdouble : 2 * (∑ A ∈ S.powerset, signedEndoscopicMultiplicity epsPsi A) = 2 ^ S.card := by
    calc
      2 * (∑ A ∈ S.powerset, signedEndoscopicMultiplicity epsPsi A)
          = (∑ A ∈ S.powerset, signedEndoscopicMultiplicity epsPsi A) +
              ∑ A ∈ S.powerset, signedEndoscopicMultiplicity epsPsi (toggle A) := by
            rw [hbij, two_mul]
      _ = ∑ A ∈ S.powerset,
            (signedEndoscopicMultiplicity epsPsi A +
              signedEndoscopicMultiplicity epsPsi (toggle A)) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ _A ∈ S.powerset, 1 :=
            Finset.sum_congr rfl fun A _ => signedEndoscopicMultiplicity_toggle heps v₀ A
      _ = 2 ^ S.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powerset]
  have hne0 : S.card ≠ 0 := (Finset.card_pos.mpr ⟨v₀, hv₀⟩).ne'
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne0
  have hsub : S.card - 1 = m := by omega
  rw [hm, pow_succ'] at hdouble
  rw [hsub]
  omega

private theorem powerset_euler_sum {PlaceF : Type*} [DecidableEq PlaceF]
    (S : Finset PlaceF) (tPos tNeg : PlaceF → ℂ) :
    (∑ A ∈ S.powerset, ∏ v ∈ S, if v ∈ A then tNeg v else tPos v) =
      ∏ v ∈ S, (tPos v + tNeg v) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T hat ih =>
    have hdisj : Disjoint T.powerset (T.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro A hA himg
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp himg
      exact hat (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))
    have hinj : Set.InjOn (insert a) (T.powerset : Set (Finset PlaceF)) := by
      intro B₁ hB₁ B₂ hB₂ heq
      have ha₁ : a ∉ B₁ := fun hm => hat (Finset.mem_powerset.mp hB₁ hm)
      have ha₂ : a ∉ B₂ := fun hm => hat (Finset.mem_powerset.mp hB₂ hm)
      rw [← Finset.erase_insert ha₁, heq, Finset.erase_insert ha₂]
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.prod_insert hat, ← ih]
    have hleft :
        (∑ A ∈ T.powerset, ∏ v ∈ insert a T, if v ∈ A then tNeg v else tPos v) =
          tPos a * ∑ A ∈ T.powerset, ∏ v ∈ T, if v ∈ A then tNeg v else tPos v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have haA : a ∉ A := fun hm => hat (Finset.mem_powerset.mp hA hm)
      rw [Finset.prod_insert hat, ite_eq_right_iff.mpr (fun h => absurd h haA)]
    have hright :
        (∑ A ∈ T.powerset.image (insert a),
            ∏ v ∈ insert a T, if v ∈ A then tNeg v else tPos v) =
          tNeg a * ∑ B ∈ T.powerset, ∏ v ∈ T, if v ∈ B then tNeg v else tPos v := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.prod_insert hat,
        ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_insert_self a B) h)]
      congr 1
      refine Finset.prod_congr rfl fun v hvT => ?_
      have hva : v ≠ a := fun heq => hat (heq ▸ hvT)
      simp only [Finset.mem_insert, hva, false_or]
    rw [hleft, hright]
    ring

private theorem powerset_euler_signed_sum {PlaceF : Type*} [DecidableEq PlaceF]
    (S : Finset PlaceF) (tPos tNeg : PlaceF → ℂ) :
    (∑ A ∈ S.powerset, (-1 : ℂ) ^ A.card * ∏ v ∈ S, if v ∈ A then tNeg v else tPos v) =
      ∏ v ∈ S, (tPos v - tNeg v) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T hat ih =>
    have hdisj : Disjoint T.powerset (T.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro A hA himg
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp himg
      exact hat (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))
    have hinj : Set.InjOn (insert a) (T.powerset : Set (Finset PlaceF)) := by
      intro B₁ hB₁ B₂ hB₂ heq
      have ha₁ : a ∉ B₁ := fun hm => hat (Finset.mem_powerset.mp hB₁ hm)
      have ha₂ : a ∉ B₂ := fun hm => hat (Finset.mem_powerset.mp hB₂ hm)
      rw [← Finset.erase_insert ha₁, heq, Finset.erase_insert ha₂]
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.prod_insert hat, ← ih]
    have hleft :
        (∑ A ∈ T.powerset,
            (-1 : ℂ) ^ A.card * ∏ v ∈ insert a T, if v ∈ A then tNeg v else tPos v) =
          tPos a *
            ∑ A ∈ T.powerset, (-1 : ℂ) ^ A.card * ∏ v ∈ T, if v ∈ A then tNeg v else tPos v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have haA : a ∉ A := fun hm => hat (Finset.mem_powerset.mp hA hm)
      rw [Finset.prod_insert hat, ite_eq_right_iff.mpr (fun h => absurd h haA)]
      ring
    have hright :
        (∑ A ∈ T.powerset.image (insert a),
            (-1 : ℂ) ^ A.card * ∏ v ∈ insert a T, if v ∈ A then tNeg v else tPos v) =
          -tNeg a *
            ∑ B ∈ T.powerset, (-1 : ℂ) ^ B.card * ∏ v ∈ T, if v ∈ B then tNeg v else tPos v := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB => ?_
      have haB : a ∉ B := fun hm => hat (Finset.mem_powerset.mp hB hm)
      rw [Finset.card_insert_of_notMem haB, pow_succ, Finset.prod_insert hat,
        ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_insert_self a B) h)]
      have hprod : (∏ v ∈ T, if v ∈ insert a B then tNeg v else tPos v) =
          ∏ v ∈ T, if v ∈ B then tNeg v else tPos v := by
        refine Finset.prod_congr rfl fun v hvT => ?_
        have hva : v ≠ a := fun heq => hat (heq ▸ hvT)
        simp only [Finset.mem_insert, hva, false_or]
      rw [hprod]
      ring
    rw [hleft, hright]
    ring

/-- **Signed Rogawski Trace Stabilization**: for every global Arthur sign
$\varepsilon_\psi \in \{\pm 1\}$, finite active locus $S$, unramified factor $t^S$, and local
constituent traces $t_v^+, t_v^-$,
$\sum_{A \subseteq S} m_{\varepsilon_\psi}(A)\,\mathrm{tr}\,\pi_A(f) =
\frac{1}{2}(\mathrm{ST}_\Pi(f) + \varepsilon_\psi\,T^{\mathrm{end}}_\Pi(f^H))$. -/
theorem signedDiscreteEndoscopicTrace {PlaceF : Type*} [DecidableEq PlaceF]
    {epsPsi : ℤ} (heps : epsPsi = 1 ∨ epsPsi = -1)
    (S : Finset PlaceF) (tUnram : ℂ) (tPos tNeg : PlaceF → ℂ) :
    (∑ A ∈ S.powerset,
        (signedEndoscopicMultiplicity epsPsi A : ℂ) *
          (tUnram * ∏ v ∈ S, if v ∈ A then tNeg v else tPos v)) =
      (tUnram * (∏ v ∈ S, (tPos v + tNeg v)) +
        (epsPsi : ℂ) * (tUnram * ∏ v ∈ S, (tPos v - tNeg v))) / 2 := by
  rw [← powerset_euler_sum S tPos tNeg, ← powerset_euler_signed_sum S tPos tNeg]
  calc
    (∑ A ∈ S.powerset,
        (signedEndoscopicMultiplicity epsPsi A : ℂ) *
          (tUnram * ∏ v ∈ S, if v ∈ A then tNeg v else tPos v))
        = ∑ A ∈ S.powerset,
            ((1 + (epsPsi : ℂ) * (-1 : ℂ) ^ A.card) / 2) *
              (tUnram * ∏ v ∈ S, if v ∈ A then tNeg v else tPos v) := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [cast_signedEndoscopicMultiplicity_eq heps]
    _ = ((∑ A ∈ S.powerset, tUnram * ∏ v ∈ S, if v ∈ A then tNeg v else tPos v) +
          (∑ A ∈ S.powerset,
            (epsPsi : ℂ) * (tUnram *
              ((-1 : ℂ) ^ A.card * ∏ v ∈ S, if v ∈ A then tNeg v else tPos v)))) / 2 := by
          rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun A _ => ?_
          ring
    _ = ((tUnram * (∑ A ∈ S.powerset, ∏ v ∈ S, if v ∈ A then tNeg v else tPos v)) +
          (epsPsi : ℂ) * (tUnram *
            (∑ A ∈ S.powerset,
              (-1 : ℂ) ^ A.card * ∏ v ∈ S, if v ∈ A then tNeg v else tPos v))) / 2 := by
          simp only [← Finset.mul_sum]

/-! ### Non-Vacuity Realizations -/

example : Function.Injective (arthurEndoSL2Hom ℚ) :=
  arthurEndoSL2Hom_injective ℚ

example (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    dualInvolution3 ℂ (sym2PinnedGL3Hom A) = sym2PinnedGL3Hom A :=
  dualInvolution3_sym2PinnedGL3Hom A

example : endoscopicElem3 ℚ ∉ Set.range (scalarGL3 (R := ℚ)) ∧
    endoscopicElem3 ℚ * sym2GL3Hom ℚ (sl2UpperUnip 1) ≠
      sym2GL3Hom ℚ (sl2UpperUnip 1) * endoscopicElem3 ℚ :=
  ⟨endoscopicElem3_not_mem_range_scalarGL3 (by decide),
   endoscopicElem3_not_comm_sym2GL3Hom_upperUnip (by norm_num)⟩

example : diagGL3 (1 : ℂˣ) 1 1 * sym2GL3Hom ℂ (arthurSL2WeightMat 2) =
    diagGL3 (arthurFullNormUnit 2 * 1) 1 ((arthurFullNormUnit 2)⁻¹ * 1) :=
  arthurPrincipal_satakeMatrix 2 1

example : (rogawskiEndoscopicLEmbed cyclicWeil4Sign cyclicWeil4Sigma cyclicWeil4Sign_sigma
      (cyclicWeil4SplittingChar ℚ) (isSplittingCharacter_cyclicWeil4SplittingChar ℚ)
      ⟨(1, 1), cyclicWeil4Sigma⟩ ^ 2).left = diagGL3 (-1) 1 (-1) :=
  (rogawskiEndoscopicLEmbed_sq_one_left cyclicWeil4Sign cyclicWeil4Sigma cyclicWeil4Sign_sigma
    (cyclicWeil4SplittingChar ℚ) (isSplittingCharacter_cyclicWeil4SplittingChar ℚ)
    1 cyclicWeil4Sign_sigma).1

example : (∑ A ∈ ({0, 1} : Finset ℕ).powerset, signedEndoscopicMultiplicity (-1) A) = 2 := by
  have hne : ({0, 1} : Finset ℕ).Nonempty := ⟨0, by simp⟩
  rw [sum_powerset_signedEndoscopicMultiplicity_of_nonempty (Or.inr rfl) hne]
  decide

end PaperLib.NumberTheory.Automorphic.UnitaryThreeEndoscopy
