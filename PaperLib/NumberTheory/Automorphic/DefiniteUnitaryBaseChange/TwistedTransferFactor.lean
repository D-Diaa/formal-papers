/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.EndoscopicEllipticTransfer
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.LocalHermitianDiscriminant
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedOrbitalTransfer
public import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

/-!
# Twisted Norm Map, Kottwitz–Shelstad Transfer Factors, and Global Product Formulas

Canonical algebraic, local, and global theory of base-change norm maps and Kottwitz–Shelstad
transfer factors for unitary groups over CM fields (Kottwitz 1986; Arthur–Clozel 1989, Ch. 1, §1;
Kottwitz–Shelstad 1999, §§4–5; Labesse 2011, §§2–4; Rogawski 1990, §4.6).

## Main definitions

* `rightTwistedAut`, `cmTwistedAut`, `cmUnitarySubgroup`, `cmTwistedConj`, `cmNormMap`,
  `adjointMatrixGL`, `glWeylDisc`, `torusWeylDisc`, `crossWeylDisc`, `localWeylFactorFinite`,
  `localWeylFactorInfinite`, `localDeltaIVFinite`, `localDeltaIVInfinite`, `localDeltaIIFinite`,
  `localDeltaIIInfinite`, `localTransferFactorFinite`, `localTransferFactorInfinite`,
  `signedBaseChangeFactor`, `twistedNormTransferWeight`

## Main results

* `cmTwistedAut_eq_self_iff_mem_cmUnitarySubgroup`, `cmNormMap_cmTwistedConj`,
  `cmNormMap_cmTwistedConj_invariants`, `det_cmNormMap`, `cmNormReal_det_cmNormMap`,
  `cmNormMap_blockDiagGLHom`, `glWeylDisc_conj`, `glWeylDisc_diagonalGL`, `torusWeylDisc_append`,
  `localTransferFactorFinite_eq_one_of_unramified`, `localTransferFactorFinite_append_left`,
  `heckeCharacter_product_formula`, `global_deltaIV_product_formula`,
  `global_deltaII_product_formula`, `global_transferFactor_product_formula`,
  `signedBaseChangeFactor_endoscopicParitySign`, `kappaOrbitalIntegral_smul_sign`,
  `twistedNormTransferWeight_cmTwistedConj`, `twistedNormTransferWeight_diagonal_unramified`,
  `gaussianRat_rankOne_cmNormMap_realization`, `rankTwo_regular_diagonal_transfer_realization`,
  `regularity_sharpness_identity_matrix`, `unramified_sharpness_uniformizer_form`,
  `unramified_sharpness_close_eigenvalues_global`, `unramified_sharpness_close_eigenvalues_local`,
  `ordinary_conj_not_invariant_cmNormMap_sharpness`

## References

* J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Ann. of Math. Stud. 120, Princeton Univ. Press (1989), Ch. 1, §1.
* R. E. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. **275** (1986),
  365–399.
* R. E. Kottwitz and D. Shelstad, *Foundations of Twisted Endoscopy*, Astérisque **255** (1999).
* J.-P. Labesse, *Changement de base CM et séries discrètes*, Astérisque **336** (2011), §§2–4.
* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Ann. of Math.
  Stud. 123, Princeton Univ. Press (1990), §4.6.
-/

public noncomputable section

open PaperLib.AutomorphicForm Complex IsDedekindDomain Matrix NumberField Polynomial
open TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ComplexConjugate MatrixGroups NumberField

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Right-Form Twisted Involution, Base-Change Norm Map, and $\theta_J$-Conjugacy -/

/-- Right-form twisted automorphism $\theta_J(g) = J^{-1}(\sigma(g^{-1}))^{\mathsf{T}}J$. -/
def rightTwistedAut {n : ℕ} {R : Type*} [CommRing R] (σ : R ≃+* R) (J : GL (Fin n) R) :
    GL (Fin n) R ≃* GL (Fin n) R := twistedAut σ J⁻¹

/-- Matrix formula for `rightTwistedAut σ J g`. -/
theorem coe_rightTwistedAut {n : ℕ} {R : Type*} [CommRing R] (σ : R ≃+* R) (J g : GL (Fin n) R) :
    (rightTwistedAut σ J g : Matrix (Fin n) (Fin n) R) =
      (J⁻¹ : GL (Fin n) R).val * (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ * J.val := by
  rw [rightTwistedAut, coe_twistedAut, inv_inv]

/-- When $\sigma = \mathrm{id}$, `rightTwistedAut` coincides with `unitaryCongruenceAut`. -/
theorem rightTwistedAut_refl_eq_unitaryCongruenceAut {n : ℕ} {R : Type*} [CommRing R]
    (J : GL (Fin n) R) : rightTwistedAut (RingEquiv.refl R) J = unitaryCongruenceAut J := by
  ext1 g; apply Units.ext
  rw [coe_rightTwistedAut, unitaryCongruenceAut_apply, Units.val_mul, Units.val_mul,
    val_invTransposeEquiv]; congr 2

private lemma inv_herm_of_herm {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} {J : GL (Fin n) R} (hJ : (J.val.map σ)ᵀ = J.val) :
    (((J⁻¹ : GL (Fin n) R).val).map σ)ᵀ = (J⁻¹ : GL (Fin n) R).val := by
  have hmul : (((J⁻¹ : GL (Fin n) R).val).map σ)ᵀ * J.val = 1 := by
    rw [← hJ, ← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one]
  simpa [Matrix.mul_assoc] using congrArg (· * (J⁻¹ : GL (Fin n) R).val) hmul

/-- `rightTwistedAut σ J` is involutive for involutive $\sigma$ and $\sigma$-Hermitian $J$. -/
theorem rightTwistedAut_involutive {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} (hσ : Function.Involutive σ) {J : GL (Fin n) R}
    (hJ : (J.val.map σ)ᵀ = J.val) : Function.Involutive (rightTwistedAut σ J) :=
  twistedAut_involutive hσ (inv_herm_of_herm hJ)

/-- Fixed-point law: `rightTwistedAut σ J g = g ↔ (g.val.map σ)ᵀ * J.val * g.val = J.val`. -/
theorem rightTwistedAut_eq_self_iff {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} {J g : GL (Fin n) R} :
    rightTwistedAut σ J g = g ↔ (g.val.map σ)ᵀ * J.val * g.val = J.val := by
  have hlr : (g.val.map σ)ᵀ * (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ = 1 ∧
      (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ * (g.val.map σ)ᵀ = 1 := by
    constructor <;> rw [← Matrix.transpose_mul, ← Matrix.map_mul] <;>
      simp [Matrix.map_one _ (map_zero σ) (map_one σ)]
  refine ⟨fun h ↦ ?_, fun h ↦ Units.ext ?_⟩
  · have hv : (J⁻¹ : GL (Fin n) R).val * (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ * J.val = g.val := by
      simpa only [coe_rightTwistedAut] using congrArg Units.val h
    calc (g.val.map σ)ᵀ * J.val * g.val
        = (g.val.map σ)ᵀ * (J.val * (J⁻¹ : GL (Fin n) R).val) *
            (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ * J.val := by rw [← hv]; simp [Matrix.mul_assoc]
      _ = J.val := by rw [Units.mul_inv, Matrix.mul_one, hlr.1, Matrix.one_mul]
  · rw [coe_rightTwistedAut]
    have hs := congrArg ((J⁻¹ : GL (Fin n) R).val * (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ * ·) h.symm
    calc (J⁻¹ : GL (Fin n) R).val * (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ * J.val
        = (J⁻¹ : GL (Fin n) R).val * ((((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ * (g.val.map σ)ᵀ) *
            J.val * g.val := by rw [hs]; simp [Matrix.mul_assoc]
      _ = g.val := by rw [hlr.2, Matrix.mul_one, Units.inv_mul, Matrix.one_mul]

/-- Characteristic polynomial, trace, and determinant invariance of `normMatrix σ J`. -/
theorem normMatrix_twistedConj_invariants {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} (hσ : Function.Involutive σ) {J : GL (Fin n) R}
    (hJ : (J.val.map σ)ᵀ = J.val) (h g : GL (Fin n) R) :
    (normMatrix σ J (twistedConj σ J h g)).charpoly = (normMatrix σ J g).charpoly ∧
    (normMatrix σ J (twistedConj σ J h g)).trace = (normMatrix σ J g).trace ∧
    (normMatrix σ J (twistedConj σ J h g)).det = (normMatrix σ J g).det :=
  ⟨charpoly_normMatrix_twistedConj hσ hJ h g,
    by rw [normMatrix_eq, normMatrix_eq, kottwitzNorm_twistedConj hσ hJ h g, Units.val_mul,
        Units.val_mul, Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul],
    by rw [normMatrix_eq, normMatrix_eq, kottwitzNorm_twistedConj hσ hJ h g, Units.val_mul,
        Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
        Units.mul_inv, Matrix.det_one, one_mul]⟩

section CMFieldNormMap
variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

private lemma cmConj_involutive : Function.Involutive (IsCMField.complexConj E).toRingEquiv :=
  fun x ↦ IsCMField.complexConj_apply_apply E x

private lemma cmHerm_to_map {n : ℕ} {J : GL (Fin n) E} (hJ : IsCMHermitian J.val) :
    (J.val.map (IsCMField.complexConj E).toRingEquiv)ᵀ = J.val :=
  Matrix.ext fun i j ↦ isCMHermitian_iff_apply.mp hJ j i

/-- Canonical CM twisted involution $\theta_J(g) = J^{-1} (\bar{g}^{-1})^{\mathsf{T}} J$. -/
def cmTwistedAut {n : ℕ} (J : GL (Fin n) E) : GL (Fin n) E ≃* GL (Fin n) E :=
  rightTwistedAut (IsCMField.complexConj E).toRingEquiv J

/-- Underlying matrix formula for `cmTwistedAut J g`. -/
theorem coe_cmTwistedAut {n : ℕ} (J g : GL (Fin n) E) :
    (cmTwistedAut J g : Matrix (Fin n) (Fin n) E) = (J⁻¹ : GL (Fin n) E).val *
      (((g⁻¹ : GL (Fin n) E).val).map (IsCMField.complexConj E))ᵀ * J.val :=
  coe_rightTwistedAut (IsCMField.complexConj E).toRingEquiv J g

/-- For invertible CM-Hermitian $J$, `cmTwistedAut J` is involutive. -/
theorem cmTwistedAut_involutive {n : ℕ} {J : GL (Fin n) E} (hJ : IsCMHermitian J.val) :
    Function.Involutive (cmTwistedAut J) :=
  rightTwistedAut_involutive (cmConj_involutive (E := E)) (cmHerm_to_map hJ)

/-- Column unitary subgroup $\mathrm{U}_{\mathrm{col}}(J) = \{g \mid g^{\mathsf{H}} J g = J\}$. -/
def cmUnitarySubgroup {n : ℕ} (J : GL (Fin n) E) : Subgroup (GL (Fin n) E) where
  carrier := {g | g.valᴴ * J.val * g.val = J.val}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a.val * b.val)ᴴ * J.val * (a.val * b.val) = J.val
    calc (a.val * b.val)ᴴ * J.val * (a.val * b.val)
        = b.valᴴ * (a.valᴴ * J.val * a.val) * b.val := by
            rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
      _ = J.val := by rw [ha, hb]
  inv_mem' {g} hg := by
    change (g⁻¹ : GL (Fin n) E).valᴴ * J.val * (g⁻¹ : GL (Fin n) E).val = J.val
    have hmulH : (g⁻¹ : GL (Fin n) E).valᴴ * g.valᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
    have hs := congrArg (fun M ↦ (g⁻¹ : GL (Fin n) E).valᴴ * M * (g⁻¹ : GL (Fin n) E).val)
      (show g.valᴴ * J.val * g.val = J.val from hg).symm
    calc (g⁻¹ : GL (Fin n) E).valᴴ * J.val * (g⁻¹ : GL (Fin n) E).val
        = ((g⁻¹ : GL (Fin n) E).valᴴ * g.valᴴ) * J.val *
            (g.val * (g⁻¹ : GL (Fin n) E).val) := by rw [hs]; simp [Matrix.mul_assoc]
      _ = J.val := by rw [hmulH, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

/-- **Unitary Fixed-Point Characterization**: `cmTwistedAut J g = g ↔ g ∈ cmUnitarySubgroup J`. -/
theorem cmTwistedAut_eq_self_iff_mem_cmUnitarySubgroup {n : ℕ} {J g : GL (Fin n) E} :
    cmTwistedAut J g = g ↔ g ∈ cmUnitarySubgroup J := by
  rw [cmTwistedAut, rightTwistedAut_eq_self_iff,
    show (g.val.map (IsCMField.complexConj E).toRingEquiv)ᵀ = g.valᴴ from Matrix.ext fun _ _ ↦ rfl]
  rfl

/-- CM twisted conjugacy $g \cdot_{\theta_J} \delta = g \delta \theta_J(g)^{-1}$. -/
def cmTwistedConj {n : ℕ} (J g δ : GL (Fin n) E) : GL (Fin n) E :=
  twistedConj (IsCMField.complexConj E).toRingEquiv J⁻¹ g δ

/-- CM base-change norm map $N_J(\delta) = \delta \cdot \theta_J(\delta)$. -/
def cmNormMap {n : ℕ} (J δ : GL (Fin n) E) : GL (Fin n) E :=
  kottwitzNorm (IsCMField.complexConj E).toRingEquiv J⁻¹ δ

/-- Normalization $N_J(1) = 1$. -/
@[simp] theorem cmNormMap_one {n : ℕ} (J : GL (Fin n) E) : cmNormMap J 1 = 1 := by
  rw [cmNormMap, kottwitzNorm_eq, map_one, one_mul]

/-- On unitary elements $g \in \mathrm{U}_{\mathrm{col}}(J)$, $N_J(g) = g^2$. -/
theorem cmNormMap_of_mem_cmUnitarySubgroup {n : ℕ} {J g : GL (Fin n) E}
    (hg : g ∈ cmUnitarySubgroup J) : cmNormMap J g = g ^ 2 := by
  rw [cmNormMap, kottwitzNorm_eq, show twistedAut (IsCMField.complexConj E).toRingEquiv J⁻¹ g =
    cmTwistedAut J g from rfl, cmTwistedAut_eq_self_iff_mem_cmUnitarySubgroup.mpr hg, sq]

/-- **$\theta_J$-Conjugacy Covariance**: $N_J(g \delta \theta_J(g)^{-1}) = g N_J(\delta) g^{-1}$. -/
theorem cmNormMap_cmTwistedConj {n : ℕ} {J : GL (Fin n) E} (hJ : IsCMHermitian J.val)
    (g δ : GL (Fin n) E) : cmNormMap J (cmTwistedConj J g δ) = g * cmNormMap J δ * g⁻¹ :=
  kottwitzNorm_twistedConj (cmConj_involutive (E := E)) (inv_herm_of_herm (cmHerm_to_map hJ)) g δ

/-- **$\theta_J$-Conjugacy Invariance of Characteristic Polynomial, Trace, and Determinant**. -/
theorem cmNormMap_cmTwistedConj_invariants {n : ℕ} {J : GL (Fin n) E} (hJ : IsCMHermitian J.val)
    (g δ : GL (Fin n) E) :
    (cmNormMap J (cmTwistedConj J g δ)).val.charpoly = (cmNormMap J δ).val.charpoly ∧
    (cmNormMap J (cmTwistedConj J g δ)).val.trace = (cmNormMap J δ).val.trace ∧
    (cmNormMap J (cmTwistedConj J g δ)).val.det = (cmNormMap J δ).val.det := by
  rw [cmNormMap, cmNormMap, cmTwistedConj, ← normMatrix_eq, ← normMatrix_eq]
  exact normMatrix_twistedConj_invariants (cmConj_involutive (E := E))
    (inv_herm_of_herm (cmHerm_to_map hJ)) g δ

/-- Hilbert-90 determinant law: $\det(N_J(\delta)) = \det(\delta)\,\overline{\det\delta}^{-1}$. -/
theorem det_cmNormMap {n : ℕ} (J δ : GL (Fin n) E) :
    (cmNormMap J δ).val.det = δ.val.det * (IsCMField.complexConj E δ.val.det)⁻¹ := by
  have hdet_inv : ((δ⁻¹ : GL (Fin n) E).val).det = (δ.val.det)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one])
  have hmap_det : (((δ⁻¹ : GL (Fin n) E).val).map (IsCMField.complexConj E)).det =
      (IsCMField.complexConj E δ.val.det)⁻¹ := by
    change (((δ⁻¹ : GL (Fin n) E).val).map (IsCMField.complexConj E).toRingHom).det = _
    rw [show (((δ⁻¹ : GL (Fin n) E).val).map (IsCMField.complexConj E).toRingHom).det =
      (IsCMField.complexConj E).toRingHom ((δ⁻¹ : GL (Fin n) E).val).det by
      simpa only [RingHom.mapMatrix_apply] using
        (RingHom.map_det (IsCMField.complexConj E).toRingHom ((δ⁻¹ : GL (Fin n) E).val)).symm]
    change IsCMField.complexConj E ((δ⁻¹ : GL (Fin n) E).val).det = _; rw [hdet_inv, map_inv₀]
  rw [cmNormMap, kottwitzNorm_eq, Units.val_mul, Matrix.det_mul,
    show (twistedAut (IsCMField.complexConj E).toRingEquiv J⁻¹ δ).val = (cmTwistedAut J δ).val
      from rfl, coe_cmTwistedAut, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hmap_det,
    mul_right_comm (J⁻¹ : GL (Fin n) E).val.det, ← Matrix.det_mul, Units.inv_mul, Matrix.det_one,
    one_mul]

/-- **Determinant Relative CM Norm-One Identity**: $N_{E/E^+}(\det(N_J(\delta))) = 1$. -/
theorem cmNormReal_det_cmNormMap {n : ℕ} (J δ : GL (Fin n) E) :
    cmNormReal (cmNormMap J δ).val.det = 1 ∧
      cmNormUnitHom E (Matrix.GeneralLinearGroup.det (cmNormMap J δ)) = 1 := by
  have h1 : (cmNormMap J δ).val.det * IsCMField.complexConj E (cmNormMap J δ).val.det = 1 := by
    rw [cmNormMap, ← normMatrix_eq]
    exact det_normMatrix_mul_sigma (cmConj_involutive (E := E)) J⁻¹ δ
  exact ⟨Subtype.ext (by rw [coe_cmNormReal]; exact h1),
    Units.ext (Subtype.ext (by rw [coe_cmNormUnitHom]; exact h1))⟩

private lemma inv_diagonalGL_aux {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    (diagonalGL α)⁻¹ = diagonalGL (fun i ↦ (α i)⁻¹) :=
  inv_eq_of_mul_eq_one_right <| Units.ext <| Matrix.ext fun i j ↦ by
    rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j <;> simp [hij]

/-- Diagonal evaluation of `cmNormMap` as $\mathrm{diag}(\alpha_i \bar\alpha_i^{-1})$. -/
theorem cmNormMap_diagonalGL {n : ℕ} (d α : Fin n → Eˣ) :
    cmNormMap (diagonalGL d) (diagonalGL α) =
      diagonalGL
        (fun i ↦ α i * Units.map (IsCMField.complexConj E).toRingHom.toMonoidHom (α i)⁻¹) := by
  have htw : cmTwistedAut (diagonalGL d) (diagonalGL α) =
      diagonalGL (fun i ↦ Units.map (IsCMField.complexConj E).toRingHom.toMonoidHom (α i)⁻¹) :=
    Units.ext <| Matrix.ext fun i j ↦ by
      rw [coe_cmTwistedAut, inv_diagonalGL_aux, inv_diagonalGL_aux, coe_diagonalGL, coe_diagonalGL,
        coe_diagonalGL, coe_diagonalGL]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.mul_apply, Matrix.diagonal_apply,
          Matrix.transpose_apply, Matrix.map_apply, ite_mul, zero_mul, mul_ite, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq',
          Units.val_inv_eq_inv_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
          MonoidHom.coe_ofClass, map_inv₀]
        rw [mul_right_comm, inv_mul_cancel₀ (d i).ne_zero, one_mul]; rfl
      · simp [Matrix.mul_apply, Matrix.diagonal_apply, hij]
  rw [cmNormMap, kottwitzNorm_eq,
    show twistedAut (IsCMField.complexConj E).toRingEquiv (diagonalGL d)⁻¹ (diagonalGL α) =
      cmTwistedAut (diagonalGL d) (diagonalGL α) from rfl, htw]
  exact Units.ext (by rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, coe_diagonalGL,
    Matrix.diagonal_mul_diagonal]; rfl)

/-- Block-diagonal compatibility of `cmNormMap` with `blockDiagGLHom`. -/
theorem cmNormMap_blockDiagGLHom {n₁ n₂ : ℕ} (J₁ δ₁ : GL (Fin n₁) E) (J₂ δ₂ : GL (Fin n₂) E) :
    cmNormMap (blockDiagGLHom n₁ n₂ E (J₁, J₂)) (blockDiagGLHom n₁ n₂ E (δ₁, δ₂)) =
      blockDiagGLHom n₁ n₂ E (cmNormMap J₁ δ₁, cmNormMap J₂ δ₂) := by
  let σ := (IsCMField.complexConj E).toRingEquiv
  have hinv : ∀ (A₁ : GL (Fin n₁) E) (A₂ : GL (Fin n₂) E),
      ((blockDiagGLHom n₁ n₂ E (A₁, A₂))⁻¹ : GL (Fin (n₁ + n₂)) E).val =
        blockHermitianSum (A₁⁻¹ : GL (Fin n₁) E).val (A₂⁻¹ : GL (Fin n₂) E).val := fun A₁ A₂ ↦ by
    rw [← map_inv (blockDiagGLHom n₁ n₂ E), coe_blockDiagGLHom]; rfl
  have htw : twistedAut σ (blockDiagGLHom n₁ n₂ E (J₁, J₂))⁻¹ (blockDiagGLHom n₁ n₂ E (δ₁, δ₂)) =
      blockDiagGLHom n₁ n₂ E (twistedAut σ J₁⁻¹ δ₁, twistedAut σ J₂⁻¹ δ₂) := Units.ext <| by
    rw [coe_twistedAut, inv_inv, coe_blockDiagGLHom, coe_blockDiagGLHom, hinv, hinv,
      blockHermitianSum_map _ _ σ (map_zero σ),
      show (blockHermitianSum ((δ₁⁻¹ : GL (Fin n₁) E).val.map σ)
          ((δ₂⁻¹ : GL (Fin n₂) E).val.map σ))ᵀ =
          blockHermitianSum ((δ₁⁻¹ : GL (Fin n₁) E).val.map σ)ᵀ
            ((δ₂⁻¹ : GL (Fin n₂) E).val.map σ)ᵀ by
        ext i j; obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective i <;>
          obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j <;>
          simp [blockHermitianSum_castAdd_castAdd, blockHermitianSum_natAdd_natAdd,
            blockHermitianSum_castAdd_natAdd, blockHermitianSum_natAdd_castAdd],
      blockHermitianSum_mul, blockHermitianSum_mul]
    exact congrArg₂ blockHermitianSum
      (by rw [coe_twistedAut, inv_inv]) (by rw [coe_twistedAut, inv_inv])
  rw [cmNormMap, cmNormMap, cmNormMap, kottwitzNorm_eq, kottwitzNorm_eq, kottwitzNorm_eq, htw,
    ← map_mul]; rfl

end CMFieldNormMap

/-- Local hyperspecial stability of norm and twisted conjugation away from $S_J$. -/
theorem unitaryCongruence_norm_and_twistedConj_mem_localHyperspecialSubgroup {E : Type*} [Field E]
    [NumberField E] {n : ℕ} (J : GL (Fin n) E) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∉ hermitianBadPlaces J) {k δ : GL (Fin n) (w.adicCompletion E)}
    (hk : k ∈ localHyperspecialSubgroup E n w) (hδ : δ ∈ localHyperspecialSubgroup E n w) :
    δ * unitaryCongruenceAut (localMatrixGL J w) δ ∈ localHyperspecialSubgroup E n w ∧
      k * δ * (unitaryCongruenceAut (localMatrixGL J w) k)⁻¹ ∈
        localHyperspecialSubgroup E n w :=
  ⟨Subgroup.mul_mem _ hδ ((unitaryCongruenceAut_localMatrixGL_mem_iff J hw δ).mpr hδ),
    Subgroup.mul_mem _ (Subgroup.mul_mem _ hk hδ)
      (Subgroup.inv_mem _ ((unitaryCongruenceAut_localMatrixGL_mem_iff J hw k).mpr hk))⟩

/-! ### 2. Harish-Chandra Weyl Discriminants, Kottwitz–Shelstad Transfer Factors, and Product
Formulas -/

private lemma adj_mul_entry {n : ℕ} {R : Type*} [CommRing R]
    (A₁ A₂ B₁ B₂ : Matrix (Fin n) (Fin n) R) (p r : Fin n × Fin n) :
    ((Matrix.of fun x y : Fin n × Fin n ↦ A₁ x.1 y.1 * A₂ y.2 x.2) *
      (Matrix.of fun x y : Fin n × Fin n ↦ B₁ x.1 y.1 * B₂ y.2 x.2)) p r =
      (A₁ * B₁) p.1 r.1 * (B₂ * A₂) r.2 p.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.of_apply]; ring

private lemma adj_one_entry {n : ℕ} {R : Type*} [CommRing R] (p r : Fin n × Fin n) :
    (1 : Matrix (Fin n) (Fin n) R) p.1 r.1 * (1 : Matrix (Fin n) (Fin n) R) r.2 p.2 =
      (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) R) p r := by
  rcases p with ⟨p1, p2⟩; rcases r with ⟨r1, r2⟩
  by_cases h1 : p1 = r1 <;> by_cases h2 : p2 = r2 <;> simp [Matrix.one_apply, h1, h2, eq_comm]

/-- Adjoint representation $\mathrm{Ad} : \mathrm{GL}_n(R) \to_* \mathrm{GL}_{n \times n}(R)$. -/
def adjointMatrixGL {n : ℕ} {R : Type*} [CommRing R] :
    GL (Fin n) R →* GL (Fin n × Fin n) R where
  toFun g :=
    { val := Matrix.of fun p q ↦ g.val p.1 q.1 * (g⁻¹ : GL (Fin n) R).val q.2 p.2
      inv := Matrix.of fun p q ↦ (g⁻¹ : GL (Fin n) R).val p.1 q.1 * g.val q.2 p.2
      val_inv := Matrix.ext fun p r ↦ by
        rw [adj_mul_entry, Units.mul_inv]; exact adj_one_entry p r
      inv_val := Matrix.ext fun p r ↦ by
        rw [adj_mul_entry, Units.inv_mul]; exact adj_one_entry p r }
  map_one' := Units.ext <| Matrix.ext fun p r ↦ adj_one_entry p r
  map_mul' g h := Units.ext <| by
    change (Matrix.of fun p q : Fin n × Fin n ↦
        (g * h : GL (Fin n) R).val p.1 q.1 * ((g * h)⁻¹ : GL (Fin n) R).val q.2 p.2) =
      (Matrix.of fun p q : Fin n × Fin n ↦ g.val p.1 q.1 * (g⁻¹ : GL (Fin n) R).val q.2 p.2) *
      (Matrix.of fun p q : Fin n × Fin n ↦ h.val p.1 q.1 * (h⁻¹ : GL (Fin n) R).val q.2 p.2)
    ext p r; rw [adj_mul_entry]; simp [_root_.mul_inv_rev]

/-- **Harish-Chandra Weyl Discriminant** $[X^n]\,\mathrm{charpoly}(\mathrm{Ad}(g))(X + 1)$. -/
def glWeylDisc {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) : R :=
  ((adjointMatrixGL g).val.charpoly.comp (Polynomial.X + 1)).coeff n

/-- $\mathrm{GL}_n$-conjugacy invariance: $D_{\mathrm{GL}_n}(h g h^{-1}) = D_{\mathrm{GL}_n}(g)$. -/
theorem glWeylDisc_conj {n : ℕ} {R : Type*} [CommRing R] (h g : GL (Fin n) R) :
    glWeylDisc (h * g * h⁻¹) = glWeylDisc g := by
  unfold glWeylDisc
  rw [show (adjointMatrixGL (h * g * h⁻¹)).val.charpoly = (adjointMatrixGL g).val.charpoly by
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]]

/-- **$\theta_J$-Conjugacy Invariance of `glWeylDisc (cmNormMap J δ)`**. -/
theorem glWeylDisc_cmNormMap_cmTwistedConj {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n : ℕ} {J : GL (Fin n) E} (hJ : IsCMHermitian J.val) (g δ : GL (Fin n) E) :
    glWeylDisc (cmNormMap J (cmTwistedConj J g δ)) = glWeylDisc (cmNormMap J δ) := by
  rw [cmNormMap_cmTwistedConj hJ g δ, glWeylDisc_conj]

/-- Algebraic maximal-torus Weyl discriminant $D_T(\alpha)$. -/
def torusWeylDisc {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → Rˣ) : R :=
  ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
    (1 - (α p.1 : R) * (((α p.2)⁻¹ : Rˣ) : R)) * (1 - (α p.2 : R) * (((α p.1)⁻¹ : Rˣ) : R))

/-- Algebraic endoscopic cross-Weyl discriminant $D_{\mathrm{cross}}(\alpha_1, \alpha_2)$. -/
def crossWeylDisc {n₁ n₂ : ℕ} {R : Type*} [CommRing R] (α₁ : Fin n₁ → Rˣ) (α₂ : Fin n₂ → Rˣ) : R :=
  ∏ i : Fin n₁, ∏ j : Fin n₂,
    (1 - (α₁ i : R) * (((α₂ j)⁻¹ : Rˣ) : R)) * (1 - (α₂ j : R) * (((α₁ i)⁻¹ : Rˣ) : R))

/-- At rank $1$, `torusWeylDisc` equals $1$. -/
@[simp] theorem torusWeylDisc_one {R : Type*} [CommRing R] (α : Fin 1 → Rˣ) :
    torusWeylDisc α = 1 := by
  have h : (Finset.univ : Finset (Fin 1 × Fin 1)).filter (fun p ↦ p.1 < p.2) = ∅ := by
    ext ⟨i, j⟩; fin_cases i; fin_cases j; simp
  simp [torusWeylDisc, h]

/-- Explicit rank-$2$ formula for `torusWeylDisc`. -/
theorem torusWeylDisc_two {R : Type*} [CommRing R] (α : Fin 2 → Rˣ) :
    torusWeylDisc α =
      (1 - (α 0 : R) * (((α 1)⁻¹ : Rˣ) : R)) * (1 - (α 1 : R) * (((α 0)⁻¹ : Rˣ) : R)) := by
  have h : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 < p.2) = {(0, 1)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  rw [torusWeylDisc, h, Finset.prod_singleton]

private lemma torusWeylDisc_eq_prod_ne {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    torusWeylDisc α =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2),
        (1 - (α p.1 : R) * (((α p.2)⁻¹ : Rˣ) : R)) := by
  let Slt := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)
  let Sgt := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2 < p.1)
  have hswap : (∏ p ∈ Sgt, (1 - (α p.1 : R) * (((α p.2)⁻¹ : Rˣ) : R))) =
      ∏ p ∈ Slt, (1 - (α p.2 : R) * (((α p.1)⁻¹ : Rˣ) : R)) :=
    Finset.prod_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hq).2⟩, rfl⟩) (fun _ _ ↦ rfl)
  rw [torusWeylDisc, Finset.prod_mul_distrib, ← hswap, ← Finset.prod_union
    (Finset.disjoint_left.mpr fun p h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2),
    show Slt ∪ Sgt = (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2) by
      ext p; simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩]

/-- **Exact Diagonal Evaluation**: `glWeylDisc (diagonalGL α) = torusWeylDisc α`. -/
theorem glWeylDisc_diagonalGL {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    glWeylDisc (diagonalGL α) = torusWeylDisc α := by
  have hadj : (adjointMatrixGL (diagonalGL α)).val =
      Matrix.diagonal (fun p : Fin n × Fin n ↦ (α p.1 : R) * (((α p.2)⁻¹ : Rˣ) : R)) := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [adjointMatrixGL, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
      inv_diagonalGL_aux, coe_diagonalGL]
    by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;> simp [h1, h2, eq_comm]
  let Seq := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 = p.2)
  let Sne := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2)
  have hcard_eq : Seq.card = n := by
    rw [show Seq = Finset.univ.image (fun i : Fin n ↦ (i, i)) by
        ext ⟨i, j⟩; simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h ↦ ⟨i, h ▸ rfl⟩, fun ⟨_, hk⟩ ↦
          (congrArg Prod.fst hk).symm.trans (congrArg Prod.snd hk)⟩,
      Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), Finset.card_univ,
      Fintype.card_fin]
  have hcomp : (adjointMatrixGL (diagonalGL α)).val.charpoly.comp (Polynomial.X + 1) =
      Polynomial.X ^ n *
        ∏ p ∈ Sne, (Polynomial.X + Polynomial.C (1 - (α p.1 : R) * (((α p.2)⁻¹ : Rˣ) : R))) := by
    have hdisj : Disjoint Seq Sne := Finset.disjoint_left.mpr fun p h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hadj, Matrix.charpoly_diagonal, Polynomial.prod_comp,
      show (Finset.univ : Finset (Fin n × Fin n)) = Seq ∪ Sne by ext p; simp [Seq, Sne, em],
      Finset.prod_union hdisj]
    congr 1
    · trans ∏ _p ∈ Seq, (Polynomial.X : R[X])
      · exact Finset.prod_congr rfl fun p hp ↦ by
          rw [(Finset.mem_filter.mp hp).2, Units.mul_inv, map_one, Polynomial.sub_comp,
            Polynomial.X_comp, Polynomial.one_comp]; ring
      · rw [Finset.prod_const, hcard_eq]
    · exact Finset.prod_congr rfl fun _ _ ↦ by
        rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub, map_one]; ring
  rw [glWeylDisc, hcomp, Polynomial.coeff_X_pow_mul']
  simp only [le_rfl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_prod, torusWeylDisc_eq_prod_ne]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- For every $n \ge 2$ and $c \in R^\times$, `glWeylDisc` vanishes on $c I_n$ and $I_n$. -/
theorem glWeylDisc_scalar_eq_zero {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] (c : Rˣ) :
    glWeylDisc (diagonalGL (fun _ : Fin n ↦ c)) = 0 ∧ glWeylDisc (1 : GL (Fin n) R) = 0 := by
  have hsc : ∀ u : Rˣ, glWeylDisc (diagonalGL (fun _ : Fin n ↦ u)) = 0 := fun u ↦ by
    rw [glWeylDisc_diagonalGL, torusWeylDisc]
    refine Finset.prod_eq_zero (i := ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < 1 by omega⟩) (by simp)
  have h1 : (1 : GL (Fin n) R) = diagonalGL (fun _ : Fin n ↦ (1 : Rˣ)) :=
    Units.ext <| Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [coe_diagonalGL, hij]
  exact ⟨hsc c, h1 ▸ hsc 1⟩

/-- Weyl-group $S_n$-invariance of `torusWeylDisc`. -/
theorem torusWeylDisc_comp_perm {n : ℕ} {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) (σ : Equiv.Perm (Fin n)) :
    torusWeylDisc (α ∘ σ) = torusWeylDisc α := by
  rw [torusWeylDisc_eq_prod_ne, torusWeylDisc_eq_prod_ne]
  refine Finset.prod_bij (fun p _ ↦ (σ p.1, σ p.2))
    (fun p hp ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, σ.injective.ne (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (σ.injective (congrArg Prod.fst h))
      (σ.injective (congrArg Prod.snd h)))
    (fun q hq ↦ ⟨(σ.symm q.1, σ.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      σ.symm.injective.ne (Finset.mem_filter.mp hq).2⟩, by simp⟩) (fun _ _ ↦ rfl)

/-- Block-decomposition multiplicativity of `torusWeylDisc` via `crossWeylDisc`. -/
theorem torusWeylDisc_append {n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (α₁ : Fin n₁ → Rˣ) (α₂ : Fin n₂ → Rˣ) :
    torusWeylDisc (Fin.append α₁ α₂) =
      torusWeylDisc α₁ * torusWeylDisc α₂ * crossWeylDisc α₁ α₂ := by
  have hite : ∀ {m : ℕ} (β : Fin m → Rˣ), torusWeylDisc β =
      ∏ i : Fin m, ∏ j : Fin m, if i = j then (1 : R)
      else 1 - (β i : R) * (((β j)⁻¹ : Rˣ) : R) := fun β ↦ by
    rw [torusWeylDisc_eq_prod_ne, Finset.prod_filter, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
      by_cases h : i = j <;> simp [h]
  have hne1 : ∀ (i : Fin n₁) (j : Fin n₂), Fin.castAdd n₂ i ≠ Fin.natAdd n₁ j := fun i j h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  rw [hite, hite, hite, crossWeylDisc, Fin.prod_univ_add]
  simp only [Fin.prod_univ_add, Finset.prod_mul_distrib,
    (Fin.castAdd_injective n₁ n₂).eq_iff, (Fin.natAdd_injective n₂ n₁).eq_iff,
    Fin.append_left, Fin.append_right, hne1, (fun i j ↦ (hne1 i j).symm), ↓reduceIte]
  rw [Finset.prod_comm (f := fun (i : Fin n₂) (j : Fin n₁) ↦
    1 - (α₂ i : R) * (((α₁ j)⁻¹ : Rˣ) : R))]; ring

/-- Three-block tower multiplicativity of `crossWeylDisc`. -/
theorem crossWeylDisc_append_left {n₁ n₂ n₃ : ℕ} {R : Type*} [CommRing R]
    (α₁ : Fin n₁ → Rˣ) (α₂ : Fin n₂ → Rˣ) (α₃ : Fin n₃ → Rˣ) :
    crossWeylDisc (Fin.append α₁ α₂) α₃ = crossWeylDisc α₁ α₃ * crossWeylDisc α₂ α₃ := by
  rw [crossWeylDisc, crossWeylDisc, crossWeylDisc, Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ ?_ <;>
    simp [Fin.append_left, Fin.append_right]

private lemma one_sub_mul_inv_ne_zero_iff {R : Type*} [CommRing R] [IsDomain R] {u v : Rˣ} :
    (1 - (u : R) * (((v⁻¹ : Rˣ) : R))) * (1 - (v : R) * (((u⁻¹ : Rˣ) : R))) ≠ 0 ↔ u ≠ v := by
  have h : ∀ a b : Rˣ, 1 - (a : R) * (((b⁻¹ : Rˣ) : R)) ≠ 0 ↔ a ≠ b := fun a b ↦ by
    rw [ne_eq, sub_eq_zero, eq_comm]
    refine ⟨fun h1 hab ↦ h1 (by rw [hab, Units.mul_inv]), fun h1 hmul ↦ h1 (Units.ext ?_)⟩
    simpa [mul_assoc] using congrArg (· * (b : R)) hmul
  rw [mul_ne_zero_iff, h u v, h v u, ne_comm, and_self]

/-- **Regularity Criterion**: $D_T(\alpha) \neq 0 \iff \mathrm{Injective}\,\alpha$. -/
theorem torusWeylDisc_ne_zero_iff {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (α : Fin n → Rˣ) : torusWeylDisc α ≠ 0 ↔ Function.Injective α := by
  rw [torusWeylDisc, Finset.prod_ne_zero_iff]
  refine ⟨fun h i j hij ↦ by_contra fun hne ↦ ?_, fun hinj p hp ↦
    one_sub_mul_inv_ne_zero_iff.mpr (hinj.ne (Finset.mem_filter.mp hp).2.ne)⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (one_sub_mul_inv_ne_zero_iff.mp
      (h (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))) hij
  · exact (one_sub_mul_inv_ne_zero_iff.mp
      (h (j, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))) hij.symm

/-- Disjointness criterion: `crossWeylDisc α₁ α₂ ≠ 0` iff `α₁` and `α₂` are disjoint. -/
theorem crossWeylDisc_ne_zero_iff {n₁ n₂ : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (α₁ : Fin n₁ → Rˣ) (α₂ : Fin n₂ → Rˣ) :
    crossWeylDisc α₁ α₂ ≠ 0 ↔ ∀ (i : Fin n₁) (j : Fin n₂), α₁ i ≠ α₂ j := by
  simp only [crossWeylDisc, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left,
    one_sub_mul_inv_ne_zero_iff]

/-- Bridge to `EndoscopicEllipticTransfer.unitaryTorusWeylDisc` on $\mathrm{U}(1)^n$. -/
theorem torusWeylDisc_eq_unitaryTorusWeylDisc_of_norm_eq_one {n : ℕ} {z : Fin n → ℂˣ}
    (hz : ∀ k : Fin n, ‖(z k : ℂ)‖ = 1) : torusWeylDisc z = unitaryTorusWeylDisc z :=
  (unitaryTorusWeylDisc_of_norm_eq_one hz).symm

/-- Bridge to `endoscopicCrossResultant` and `endoscopicDiscriminantRatio` on $\mathrm{U}(1)$. -/
theorem crossWeylDisc_eq_endoscopicCrossResultant_of_norm_eq_one {n₁ n₂ : ℕ}
    {z₁ : Fin n₁ → ℂˣ} {z₂ : Fin n₂ → ℂˣ}
    (hz₁ : ∀ i : Fin n₁, ‖(z₁ i : ℂ)‖ = 1) (hz₂ : ∀ j : Fin n₂, ‖(z₂ j : ℂ)‖ = 1) :
    crossWeylDisc z₁ z₂ = endoscopicCrossResultant z₁ z₂ ∧
      ‖crossWeylDisc z₁ z₂‖ = endoscopicDiscriminantRatio z₁ z₂ ^ 2 := by
  have heq : crossWeylDisc z₁ z₂ = endoscopicCrossResultant z₁ z₂ :=
    (endoscopicCrossResultant_of_norm_eq_one hz₁ hz₂).symm
  exact ⟨heq, by rw [heq, endoscopicCrossResultant_eq_discriminantRatio_sq, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]⟩

/-! #### Local Kottwitz–Shelstad Transfer Factors and Global Product Formulas -/

section LocalAndGlobalTransferFactors

variable {E : Type*} [Field E] [NumberField E]

private lemma valuation_inv_eq_one (w : HeightOneSpectrum (𝓞 E)) {v : Eˣ}
    (hv : w.valuation E (v : E) = 1) : w.valuation E (((v⁻¹ : Eˣ) : E)) = 1 := by
  have h1 : w.valuation E (v : E) * w.valuation E (((v⁻¹ : Eˣ) : E)) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rwa [hv, one_mul] at h1

private lemma valuation_one_sub_mul_inv_eq_one (w : HeightOneSpectrum (𝓞 E)) {u v : Eˣ}
    (hv : w.valuation E (v : E) = 1) (hdiff : w.valuation E ((u : E) - (v : E)) = 1) :
    w.valuation E (1 - (u : E) * (((v⁻¹ : Eˣ) : E))) = 1 := by
  have heq : (1 : E) - (u : E) * (((v⁻¹ : Eˣ) : E)) =
      -((u : E) - (v : E)) * (((v⁻¹ : Eˣ) : E)) := by rw [← Units.mul_inv v]; ring
  rw [heq, map_mul, Valuation.map_neg, hdiff, valuation_inv_eq_one w hv, mul_one]

/-- Unramified valuation unit law for `torusWeylDisc`. -/
theorem valuation_torusWeylDisc_eq_one_of_unit_diffs (w : HeightOneSpectrum (𝓞 E))
    {n : ℕ} {α : Fin n → Eˣ} (hα : ∀ i : Fin n, w.valuation E (α i : E) = 1)
    (hdiff : ∀ i j : Fin n, i ≠ j → w.valuation E ((α i : E) - (α j : E)) = 1) :
    w.valuation E (torusWeylDisc α) = 1 := by
  rw [torusWeylDisc, map_prod]; refine Finset.prod_eq_one fun p hp ↦ ?_
  have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
  rw [map_mul, valuation_one_sub_mul_inv_eq_one w (hα p.2) (hdiff p.1 p.2 hne),
    valuation_one_sub_mul_inv_eq_one w (hα p.1) (hdiff p.2 p.1 hne.symm), mul_one]

/-- Unramified valuation unit law for `crossWeylDisc`. -/
theorem valuation_crossWeylDisc_eq_one_of_unit_diffs (w : HeightOneSpectrum (𝓞 E))
    {n₁ n₂ : ℕ} {α₁ : Fin n₁ → Eˣ} {α₂ : Fin n₂ → Eˣ}
    (hα₁ : ∀ i : Fin n₁, w.valuation E (α₁ i : E) = 1)
    (hα₂ : ∀ j : Fin n₂, w.valuation E (α₂ j : E) = 1)
    (hdiff : ∀ (i : Fin n₁) (j : Fin n₂), w.valuation E ((α₁ i : E) - (α₂ j : E)) = 1) :
    w.valuation E (crossWeylDisc α₁ α₂) = 1 := by
  rw [crossWeylDisc, map_prod]
  refine Finset.prod_eq_one fun i _ ↦ (map_prod _ _ _).trans <| Finset.prod_eq_one fun j _ ↦ ?_
  rw [map_mul, valuation_one_sub_mul_inv_eq_one w (hα₂ j) (hdiff i j),
    valuation_one_sub_mul_inv_eq_one w (hα₁ i)
      (by rw [← neg_sub, Valuation.map_neg]; exact hdiff i j), mul_one]

/-- Local non-archimedean Weyl-discriminant weight $|D_T(\alpha)|_w^{1/2}$. -/
def localWeylFactorFinite (w : HeightOneSpectrum (𝓞 E)) {n : ℕ} (α : Fin n → Eˣ) : ℝ :=
  Real.sqrt (FinitePlace.mk w (torusWeylDisc α))

/-- Local archimedean Weyl-discriminant weight $|D_T(\alpha)|_w^{w.\mathrm{mult}/2}$. -/
def localWeylFactorInfinite (w : InfinitePlace E) {n : ℕ} (α : Fin n → Eˣ) : ℝ :=
  Real.sqrt (w (torusWeylDisc α) ^ w.mult)

/-- **Local Non-Archimedean Factor $\Delta_{\mathrm{IV}, w}$**. -/
def localDeltaIVFinite (w : HeightOneSpectrum (𝓞 E)) {n₁ n₂ : ℕ} (α₁ : Fin n₁ → Eˣ)
    (α₂ : Fin n₂ → Eˣ) : ℝ := Real.sqrt (FinitePlace.mk w (crossWeylDisc α₁ α₂))

/-- **Local Archimedean Factor $\Delta_{\mathrm{IV}, w}$**. -/
def localDeltaIVInfinite (w : InfinitePlace E) {n₁ n₂ : ℕ} (α₁ : Fin n₁ → Eˣ)
    (α₂ : Fin n₂ → Eˣ) : ℝ := Real.sqrt (w (crossWeylDisc α₁ α₂) ^ w.mult)

/-- **Endoscopic Block-Decomposition Multiplicativity of `localWeylFactorFinite`**. -/
theorem localWeylFactorFinite_append (w : HeightOneSpectrum (𝓞 E)) {n₁ n₂ : ℕ}
    (α₁ : Fin n₁ → Eˣ) (α₂ : Fin n₂ → Eˣ) :
    localWeylFactorFinite w (Fin.append α₁ α₂) =
      localWeylFactorFinite w α₁ * localWeylFactorFinite w α₂ * localDeltaIVFinite w α₁ α₂ := by
  rw [localWeylFactorFinite, localWeylFactorFinite, localWeylFactorFinite, localDeltaIVFinite,
    torusWeylDisc_append, map_mul, map_mul,
    Real.sqrt_mul (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)),
    Real.sqrt_mul (apply_nonneg _ _)]

omit [NumberField E] in
/-- **Endoscopic Block-Decomposition Multiplicativity of `localWeylFactorInfinite`**. -/
theorem localWeylFactorInfinite_append (w : InfinitePlace E) {n₁ n₂ : ℕ}
    (α₁ : Fin n₁ → Eˣ) (α₂ : Fin n₂ → Eˣ) :
    localWeylFactorInfinite w (Fin.append α₁ α₂) =
      localWeylFactorInfinite w α₁ * localWeylFactorInfinite w α₂ *
        localDeltaIVInfinite w α₁ α₂ := by
  rw [localWeylFactorInfinite, localWeylFactorInfinite, localWeylFactorInfinite,
    localDeltaIVInfinite, torusWeylDisc_append, map_mul, map_mul, mul_pow, mul_pow,
    Real.sqrt_mul (mul_nonneg (pow_nonneg (apply_nonneg _ _) _) (pow_nonneg (apply_nonneg _ _) _)),
    Real.sqrt_mul (pow_nonneg (apply_nonneg _ _) _)]

/-- Unramified normalization of $\Delta_{\mathrm{IV}, w}$. -/
theorem localDeltaIVFinite_eq_one_of_unit_diffs (w : HeightOneSpectrum (𝓞 E)) {n₁ n₂ : ℕ}
    {α₁ : Fin n₁ → Eˣ} {α₂ : Fin n₂ → Eˣ}
    (hα₁ : ∀ i : Fin n₁, w.valuation E (α₁ i : E) = 1)
    (hα₂ : ∀ j : Fin n₂, w.valuation E (α₂ j : E) = 1)
    (hdiff : ∀ (i : Fin n₁) (j : Fin n₂), w.valuation E ((α₁ i : E) - (α₂ j : E)) = 1) :
    localDeltaIVFinite w α₁ α₂ = 1 := by
  rw [localDeltaIVFinite, (FinitePlace.mk_apply_eq_one_iff w _).mpr
    (valuation_crossWeylDisc_eq_one_of_unit_diffs w hα₁ hα₂ hdiff), Real.sqrt_one]

private def crossRootUnit {n₁ n₂ : ℕ} (α₁ : Fin n₁ → Eˣ) (α₂ : Fin n₂ → Eˣ)
    (hdisj : ∀ (i : Fin n₁) (j : Fin n₂), α₁ i ≠ α₂ j) (i : Fin n₁) (j : Fin n₂) : Eˣ :=
  Units.mk0 ((α₁ i : E) * (((α₂ j)⁻¹ : Eˣ) : E) - 1) fun h0 ↦
    hdisj i j (Units.ext <| by
      simpa [mul_assoc] using congrArg (· * (α₂ j : E)) (sub_eq_zero.mp h0))

/-- Local non-archimedean Kottwitz–Shelstad factor $\Delta_{\mathrm{II}, w}$. -/
def localDeltaIIFinite (χ : HeckeCharacter E) (w : HeightOneSpectrum (𝓞 E)) {n₁ n₂ : ℕ}
    (α₁ : Fin n₁ → Eˣ) (α₂ : Fin n₂ → Eˣ)
    (hdisj : ∀ (i : Fin n₁) (j : Fin n₂), α₁ i ≠ α₂ j) : ℂ :=
  ∏ i : Fin n₁, ∏ j : Fin n₂, (χ.finiteComponent w
    (w.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 E) E (crossRootUnit α₁ α₂ hdisj i j))) : ℂ)

/-- Local archimedean factor $\Delta_{\mathrm{II}, w}$. -/
def localDeltaIIInfinite (χ : HeckeCharacter E) (w : InfinitePlace E) {n₁ n₂ : ℕ}
    (α₁ : Fin n₁ → Eˣ) (α₂ : Fin n₂ → Eˣ)
    (hdisj : ∀ (i : Fin n₁) (j : Fin n₂), α₁ i ≠ α₂ j) : ℂ :=
  ∏ i : Fin n₁, ∏ j : Fin n₂, (χ.infiniteComponent w
    (w.ideleInfiniteCoord (IdeleGroup.unitEmbedding (𝓞 E) E (crossRootUnit α₁ α₂ hdisj i j))) : ℂ)

private lemma ideleFiniteCoord_unitEmbedding_mem_unitFiltration_zero
    (w : HeightOneSpectrum (𝓞 E)) {u : Eˣ} (hu : w.valuation E (u : E) = 1) :
    w.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 E) E u) ∈
      TauCeti.unitFiltration (w.adicCompletion E) 0 := by
  rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
  have hv : Valued.v (w.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 E) E u) :
      w.adicCompletion E) = 1 := by
    rw [HeightOneSpectrum.ideleFiniteCoord_unitEmbedding, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    exact (w.valuedAdicCompletion_eq_valuation' (u : E)).trans hu
  exact ⟨hv, by simpa using (Valuation.map_sub Valued.v _ _).trans (max_le hv.le (map_one _).le)⟩

/-- Unramified normalization of $\Delta_{\mathrm{II}, w}$. -/
theorem localDeltaIIFinite_eq_one_of_unramified (χ : HeckeCharacter E)
    (w : HeightOneSpectrum (𝓞 E)) (hcond : χ.conductorExponent w = 0) {n₁ n₂ : ℕ}
    {α₁ : Fin n₁ → Eˣ} {α₂ : Fin n₂ → Eˣ}
    (hdisj : ∀ (i : Fin n₁) (j : Fin n₂), α₁ i ≠ α₂ j)
    (hα₂ : ∀ j : Fin n₂, w.valuation E (α₂ j : E) = 1)
    (hdiff : ∀ (i : Fin n₁) (j : Fin n₂), w.valuation E ((α₁ i : E) - (α₂ j : E)) = 1) :
    localDeltaIIFinite χ w α₁ α₂ hdisj = 1 := by
  refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ ?_
  have hval : w.valuation E (crossRootUnit α₁ α₂ hdisj i j : E) = 1 := by
    change w.valuation E ((α₁ i : E) * (((α₂ j)⁻¹ : Eˣ) : E) - 1) = 1
    rw [← neg_sub, Valuation.map_neg]; exact valuation_one_sub_mul_inv_eq_one w (hα₂ j) (hdiff i j)
  have hmem := ideleFiniteCoord_unitEmbedding_mem_unitFiltration_zero w hval
  rw [← hcond] at hmem; rw [χ.finiteComponent_eq_one_of_mem_unitFiltration hmem, Units.val_one]

/-- Full local non-archimedean transfer factor $\Delta_w$. -/
def localTransferFactorFinite (ΔI : HeightOneSpectrum (𝓞 E) → ℂ) (χ : HeckeCharacter E)
    (w : HeightOneSpectrum (𝓞 E)) {n₁ n₂ : ℕ} (α₁ : Fin n₁ → Eˣ) (α₂ : Fin n₂ → Eˣ)
    (hdisj : ∀ (i : Fin n₁) (j : Fin n₂), α₁ i ≠ α₂ j) : ℂ :=
  ΔI w * localDeltaIIFinite χ w α₁ α₂ hdisj * (localDeltaIVFinite w α₁ α₂ : ℂ)

/-- Full local archimedean transfer factor $\Delta_w$. -/
def localTransferFactorInfinite (ΔI_inf : InfinitePlace E → ℂ) (χ : HeckeCharacter E)
    (w : InfinitePlace E) {n₁ n₂ : ℕ} (α₁ : Fin n₁ → Eˣ) (α₂ : Fin n₂ → Eˣ)
    (hdisj : ∀ (i : Fin n₁) (j : Fin n₂), α₁ i ≠ α₂ j) : ℂ :=
  ΔI_inf w * localDeltaIIInfinite χ w α₁ α₂ hdisj * (localDeltaIVInfinite w α₁ α₂ : ℂ)

/-- Unramified normalization: $J_w \in K_w$ and $\Delta_w = 1$ away from $S_J$ for unit diffs. -/
theorem localTransferFactorFinite_eq_one_of_unramified {n₁ n₂ : ℕ}
    (J : GL (Fin (n₁ + n₂)) E) (ΔI : HeightOneSpectrum (𝓞 E) → ℂ) (χ : HeckeCharacter E)
    {w : HeightOneSpectrum (𝓞 E)} (hwJ : w ∉ hermitianBadPlaces J)
    (hΔI : ΔI w = 1) (hcond : χ.conductorExponent w = 0)
    {α₁ : Fin n₁ → Eˣ} {α₂ : Fin n₂ → Eˣ}
    (hdisj : ∀ (i : Fin n₁) (j : Fin n₂), α₁ i ≠ α₂ j)
    (hα₁ : ∀ i : Fin n₁, w.valuation E (α₁ i : E) = 1)
    (hα₂ : ∀ j : Fin n₂, w.valuation E (α₂ j : E) = 1)
    (hdiff : ∀ (i : Fin n₁) (j : Fin n₂), w.valuation E ((α₁ i : E) - (α₂ j : E)) = 1) :
    localMatrixGL J w ∈ localHyperspecialSubgroup E (n₁ + n₂) w ∧
      localTransferFactorFinite ΔI χ w α₁ α₂ hdisj = 1 :=
  ⟨localMatrixGL_mem_localHyperspecialSubgroup_of_notMem J hwJ, by
    rw [localTransferFactorFinite, hΔI,
      localDeltaIIFinite_eq_one_of_unramified χ w hcond hdisj hα₂ hdiff,
      localDeltaIVFinite_eq_one_of_unit_diffs w hα₁ hα₂ hdiff, Complex.ofReal_one,
      mul_one, mul_one]⟩

/-- Three-block endoscopic tower multiplicativity of $\Delta_{\mathrm{IV},w}$,
$\Delta_{\mathrm{II},w}$, and $\Delta_w$. -/
theorem localTransferFactorFinite_append_left
    (ΔI₁₂ ΔI₁ ΔI₂ : HeightOneSpectrum (𝓞 E) → ℂ) (χ : HeckeCharacter E)
    (w : HeightOneSpectrum (𝓞 E)) (hΔI : ΔI₁₂ w = ΔI₁ w * ΔI₂ w)
    {n₁ n₂ n₃ : ℕ} (α₁ : Fin n₁ → Eˣ) (α₂ : Fin n₂ → Eˣ) (α₃ : Fin n₃ → Eˣ)
    (hdisj : ∀ (i : Fin (n₁ + n₂)) (j : Fin n₃), Fin.append α₁ α₂ i ≠ α₃ j) :
    localDeltaIVFinite w (Fin.append α₁ α₂) α₃ =
      localDeltaIVFinite w α₁ α₃ * localDeltaIVFinite w α₂ α₃ ∧
    localDeltaIIFinite χ w (Fin.append α₁ α₂) α₃ hdisj =
      localDeltaIIFinite χ w α₁ α₃ (fun i j ↦ by simpa using hdisj (Fin.castAdd n₂ i) j) *
      localDeltaIIFinite χ w α₂ α₃ (fun i j ↦ by simpa using hdisj (Fin.natAdd n₁ i) j) ∧
    localTransferFactorFinite ΔI₁₂ χ w (Fin.append α₁ α₂) α₃ hdisj =
      localTransferFactorFinite ΔI₁ χ w α₁ α₃
        (fun i j ↦ by simpa using hdisj (Fin.castAdd n₂ i) j) *
      localTransferFactorFinite ΔI₂ χ w α₂ α₃
        (fun i j ↦ by simpa using hdisj (Fin.natAdd n₁ i) j) := by
  have hIV : localDeltaIVFinite w (Fin.append α₁ α₂) α₃ =
      localDeltaIVFinite w α₁ α₃ * localDeltaIVFinite w α₂ α₃ := by
    rw [localDeltaIVFinite, localDeltaIVFinite, localDeltaIVFinite, crossWeylDisc_append_left,
      map_mul, Real.sqrt_mul (apply_nonneg _ _)]
  have hII : localDeltaIIFinite χ w (Fin.append α₁ α₂) α₃ hdisj =
      localDeltaIIFinite χ w α₁ α₃ (fun i j ↦ by simpa using hdisj (Fin.castAdd n₂ i) j) *
      localDeltaIIFinite χ w α₂ α₃ (fun i j ↦ by simpa using hdisj (Fin.natAdd n₁ i) j) := by
    rw [localDeltaIIFinite, localDeltaIIFinite, localDeltaIIFinite, Fin.prod_univ_add]
    congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ ?_ <;>
      (congr 3; apply Units.ext; simp [crossRootUnit, Fin.append_left, Fin.append_right])
  exact ⟨hIV, hII, by
    rw [localTransferFactorFinite, localTransferFactorFinite, localTransferFactorFinite, hΔI,
      hII, hIV, Complex.ofReal_mul]; ring⟩

private lemma finite_valuation_ne_one_unit (u : Eˣ) :
    {v : HeightOneSpectrum (𝓞 E) | v.valuation E (u : E) ≠ 1}.Finite := by
  refine (finite_notMem_localHyperspecialSubgroup (diagonalGL (fun _ : Fin 1 ↦ u))).subset
    fun v hv ↦ ?_
  change localMatrixGL (diagonalGL (fun _ : Fin 1 ↦ u)) v ∉ localHyperspecialSubgroup E 1 v
  rw [← notMem_hermitianBadPlaces_iff, not_not, mem_hermitianBadPlaces_diagonal_iff]; exact ⟨0, hv⟩

/-- **Global Hecke-Character Reciprocity (Finite-Set Truncation and Product Formula)**. -/
theorem heckeCharacter_product_formula_of_finset (χ : HeckeCharacter E) (u : Eˣ)
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (hS_cond : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S → χ.conductorExponent v = 0)
    (hS_unit : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S → v.valuation E (u : E) = 1) :
    let x := IdeleGroup.unitEmbedding (𝓞 E) E u
    (∀ v : HeightOneSpectrum (𝓞 E), v ∉ S → χ.finiteComponent v (v.ideleFiniteCoord x) = 1) ∧
    (∏ w : InfinitePlace E, (χ.infiniteComponent w (w.ideleInfiniteCoord x) : ℂ)) *
      (∏ v ∈ S, (χ.finiteComponent v (v.ideleFiniteCoord x) : ℂ)) = 1 ∧
    (∏ w : InfinitePlace E, (χ.infiniteComponent w (w.ideleInfiniteCoord x) : ℂ)) *
      (∏ᶠ v : HeightOneSpectrum (𝓞 E),
        (χ.finiteComponent v (v.ideleFiniteCoord x) : ℂ)) = 1 := by
  classical
  intro x
  have hout : ∀ v ∉ S, χ.finiteComponent v (v.ideleFiniteCoord x) = 1 := fun v hv ↦ by
    have hmem := ideleFiniteCoord_unitEmbedding_mem_unitFiltration_zero v (hS_unit v hv)
    rw [← hS_cond v hv] at hmem; exact χ.finiteComponent_eq_one_of_mem_unitFiltration hmem
  let z := ∏ v ∈ S, IdeleGroup.ofAdicCompletion (𝓞 E) E v (v.ideleFiniteCoord x)
  let xfin := IdeleGroup.ofFiniteIdele (𝓞 E) E (IdeleGroup.toFiniteIdele (𝓞 E) E x)
  let y := xfin * z⁻¹
  have hy_coord : ∀ v : HeightOneSpectrum (𝓞 E),
      v.ideleFiniteCoord y = if v ∈ S then 1 else v.ideleFiniteCoord x := fun v ↦ by
    have hfin : v.ideleFiniteCoord xfin = v.ideleFiniteCoord x := by
      simpa only [map_mul, map_prod, HeightOneSpectrum.ideleFiniteCoord_ofCompletion,
        Finset.prod_const_one, one_mul] using
        congrArg v.ideleFiniteCoord (IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele x)
    rw [show y = xfin * z⁻¹ from rfl, map_mul, map_inv, hfin,
      HeightOneSpectrum.ideleFiniteCoord_prod_ofAdicCompletion]; split_ifs <;> simp
  have hy_one : χ (QuotientGroup.mk y) = 1 := by
    have hy_fin : IdeleGroup.ofFiniteIdele (𝓞 E) E (IdeleGroup.toFiniteIdele (𝓞 E) E y) = y :=
      IdeleGroup.ext (fun _ ↦ by simp [y, xfin, z]) (fun _ ↦ Units.ext <| by
        simp only [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele,
          IdeleGroup.coe_toFiniteIdele])
    have h := χ.finitePart_eq_one_of_forall_mem_unitFiltration y fun v ↦ by
      rw [hy_coord v]; split_ifs with hv
      · exact (TauCeti.unitFiltration (v.adicCompletion E) _).one_mem
      · rw [hS_cond v hv]
        exact ideleFiniteCoord_unitEmbedding_mem_unitFiltration_zero v (hS_unit v hv)
    rwa [hy_fin] at h
  have hfin_eq : χ (QuotientGroup.mk xfin) =
      ∏ v ∈ S, χ.finiteComponent v (v.ideleFiniteCoord x) := by
    have hmul : χ (QuotientGroup.mk xfin) * (χ (QuotientGroup.mk z))⁻¹ = 1 := by
      simpa only [y, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv] using hy_one
    rw [mul_inv_eq_one.mp hmul]; simp only [z, QuotientGroup.mk_prod, map_prod]
    exact Finset.prod_congr rfl fun v _ ↦ (χ.finiteComponent_apply v _).symm
  have hprod_S : (∏ w : InfinitePlace E, (χ.infiniteComponent w (w.ideleInfiniteCoord x) : ℂ)) *
      (∏ v ∈ S, (χ.finiteComponent v (v.ideleFiniteCoord x) : ℂ)) = 1 := by
    have hd := congrArg (fun a : IdeleGroup (𝓞 E) E ↦ χ (QuotientGroup.mk a))
      (IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele x)
    rw [QuotientGroup.mk_mul, map_mul, QuotientGroup.mk_prod, map_prod, hfin_eq,
      show χ (QuotientGroup.mk x) = 1 by
        rw [(QuotientGroup.eq_one_iff x).mpr (show x ∈ IdeleGroup.principalSubgroup (𝓞 E) E from
          ⟨u, rfl⟩), map_one],
      show (∏ w : InfinitePlace E, χ (QuotientGroup.mk
          (IdeleGroup.ofCompletion (𝓞 E) E w (w.ideleInfiniteCoord x)))) =
          ∏ w : InfinitePlace E, χ.infiniteComponent w (w.ideleInfiniteCoord x) from
        Finset.prod_congr rfl fun w _ ↦ by
          rw [χ.infiniteComponent_apply, IdeleClassGroup.ofCompletion_apply]] at hd
    simpa only [Units.val_mul, Units.coe_prod, Units.val_one] using congrArg Units.val hd
  have hfinprod := finprod_eq_prod_of_mulSupport_subset
    (fun v : HeightOneSpectrum (𝓞 E) ↦ (χ.finiteComponent v (v.ideleFiniteCoord x) : ℂ)) (s := S)
    fun v hv ↦ by_contra fun hvS ↦ hv (by dsimp only; rw [hout v hvS, Units.val_one])
  exact ⟨hout, hprod_S, by rw [hfinprod]; exact hprod_S⟩

/-- **Unconditional Global Hecke-Character Product Formula**. -/
theorem heckeCharacter_product_formula (χ : HeckeCharacter E) (u : Eˣ) :
    let x := IdeleGroup.unitEmbedding (𝓞 E) E u
    (∏ w : InfinitePlace E, (χ.infiniteComponent w (w.ideleInfiniteCoord x) : ℂ)) *
      (∏ᶠ v : HeightOneSpectrum (𝓞 E),
        (χ.finiteComponent v (v.ideleFiniteCoord x) : ℂ)) = 1 := by
  let S := ((Filter.eventually_cofinite.mp χ.eventually_conductorExponent_eq_zero).union
    (finite_valuation_ne_one_unit u)).toFinset
  exact (heckeCharacter_product_formula_of_finset χ u S
    (fun _ hv ↦ by_contra fun hne ↦ hv ((Set.Finite.mem_toFinset _).mpr (Or.inl hne)))
    (fun _ hv ↦ by_contra fun hne ↦ hv ((Set.Finite.mem_toFinset _).mpr (Or.inr hne)))).2.2

/-- **Global Product Formula for $\Delta_{\mathrm{IV}}$**. -/
theorem global_deltaIV_product_formula {n₁ n₂ : ℕ} (α₁ : Fin n₁ → Eˣ) (α₂ : Fin n₂ → Eˣ)
    (hdisj : ∀ (i : Fin n₁) (j : Fin n₂), α₁ i ≠ α₂ j) :
    (∏ w : InfinitePlace E, localDeltaIVInfinite w α₁ α₂) *
      (∏ᶠ v : HeightOneSpectrum (𝓞 E), localDeltaIVFinite v α₁ α₂) = 1 := by
  let c := crossWeylDisc α₁ α₂
  have hc_ne : c ≠ 0 := (crossWeylDisc_ne_zero_iff α₁ α₂).mpr hdisj
  let S := (finite_valuation_ne_one_unit (Units.mk0 c hc_ne)).toFinset
  have hsub2 : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 E) ↦ FinitePlace.mk v c) ⊆
      (S : Set (HeightOneSpectrum (𝓞 E))) := fun v hv ↦ by_contra fun hvS ↦
    hv ((FinitePlace.mk_apply_eq_one_iff v _).mpr <|
      by_contra fun hne ↦ hvS ((Set.Finite.mem_toFinset _).mpr hne))
  have hsub1 : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 E) ↦
      localDeltaIVFinite v α₁ α₂) ⊆ (S : Set (HeightOneSpectrum (𝓞 E))) := fun _ hv ↦
    hsub2 fun h1 ↦ hv (by dsimp only at h1 ⊢; rw [localDeltaIVFinite, h1, Real.sqrt_one])
  rw [show (∏ w : InfinitePlace E, localDeltaIVInfinite w α₁ α₂) =
        Real.sqrt (∏ w : InfinitePlace E, w c ^ w.mult) from by
        rw [Real.sqrt_prod Finset.univ (fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _)]; rfl,
      show (∏ᶠ v : HeightOneSpectrum (𝓞 E), localDeltaIVFinite v α₁ α₂) =
        Real.sqrt (∏ᶠ v : HeightOneSpectrum (𝓞 E), FinitePlace.mk v c) from by
        rw [finprod_eq_prod_of_mulSupport_subset _ hsub1,
          finprod_eq_prod_of_mulSupport_subset _ hsub2,
          Real.sqrt_prod S (fun _ _ ↦ apply_nonneg _ _)]; rfl,
      ← Real.sqrt_mul (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _),
      FinitePlace.finprod_comp_mk (fun w : FinitePlace E ↦ w c),
      NumberField.prod_abs_eq_one hc_ne, Real.sqrt_one]

/-- **Global Product Formula for $\Delta_{\mathrm{II}}$**. -/
theorem global_deltaII_product_formula (χ : HeckeCharacter E) {n₁ n₂ : ℕ}
    (α₁ : Fin n₁ → Eˣ) (α₂ : Fin n₂ → Eˣ)
    (hdisj : ∀ (i : Fin n₁) (j : Fin n₂), α₁ i ≠ α₂ j) :
    (∏ w : InfinitePlace E, localDeltaIIInfinite χ w α₁ α₂ hdisj) *
      (∏ᶠ v : HeightOneSpectrum (𝓞 E), localDeltaIIFinite χ v α₁ α₂ hdisj) = 1 := by
  let u i j := IdeleGroup.unitEmbedding (𝓞 E) E (crossRootUnit α₁ α₂ hdisj i j)
  have hfin_pair : ∀ (i : Fin n₁) (j : Fin n₂),
      (Function.mulSupport fun v : HeightOneSpectrum (𝓞 E) ↦
        (χ.finiteComponent v (v.ideleFiniteCoord (u i j)) : ℂ)).Finite := fun i j ↦
    ((Filter.eventually_cofinite.mp χ.eventually_conductorExponent_eq_zero).union
      (finite_valuation_ne_one_unit (crossRootUnit α₁ α₂ hdisj i j))).subset fun v hv ↦
      by_contra fun hnot ↦ by
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at hnot
        have hmem := ideleFiniteCoord_unitEmbedding_mem_unitFiltration_zero v hnot.2
        rw [← hnot.1] at hmem
        exact hv (by dsimp only; rw [χ.finiteComponent_eq_one_of_mem_unitFiltration hmem,
          Units.val_one])
  have hfin_swap : (∏ᶠ v : HeightOneSpectrum (𝓞 E), localDeltaIIFinite χ v α₁ α₂ hdisj) =
      ∏ i : Fin n₁, ∏ j : Fin n₂, ∏ᶠ v : HeightOneSpectrum (𝓞 E),
        (χ.finiteComponent v (v.ideleFiniteCoord (u i j)) : ℂ) := by
    simp only [localDeltaIIFinite]; rw [finprod_prod_comm]
    · exact Finset.prod_congr rfl fun i _ ↦
        finprod_prod_comm Finset.univ _ (fun j _ ↦ hfin_pair i j)
    · exact fun i _ ↦ (Set.finite_iUnion fun j : Fin n₂ ↦ hfin_pair i j).subset fun v hv ↦
        by_contra fun h ↦ hv (Finset.prod_eq_one fun j _ ↦ by
          simp only [Set.mem_iUnion, not_exists, Function.mem_mulSupport, not_not] at h; exact h j)
  have hinf_swap : (∏ w : InfinitePlace E, localDeltaIIInfinite χ w α₁ α₂ hdisj) =
      ∏ i : Fin n₁, ∏ j : Fin n₂, ∏ w : InfinitePlace E,
        (χ.infiniteComponent w (w.ideleInfiniteCoord (u i j)) : ℂ) := by
    simp only [localDeltaIIInfinite]; rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_comm
  rw [hinf_swap, hfin_swap, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦
      heckeCharacter_product_formula χ (crossRootUnit α₁ α₂ hdisj i j)

/-- Local-to-global Kottwitz–Shelstad transfer-factor product formula equal to $1$. -/
theorem global_transferFactor_product_formula
    (ΔI_inf : InfinitePlace E → ℂ) (ΔI : HeightOneSpectrum (𝓞 E) → ℂ) (χ : HeckeCharacter E)
    {n₁ n₂ : ℕ} (α₁ : Fin n₁ → Eˣ) (α₂ : Fin n₂ → Eˣ)
    (hdisj : ∀ (i : Fin n₁) (j : Fin n₂), α₁ i ≠ α₂ j)
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (hS_ΔI : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S → ΔI v = 1)
    (hS_cond : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S → χ.conductorExponent v = 0)
    (hS_α₁ : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S → ∀ i : Fin n₁, v.valuation E (α₁ i : E) = 1)
    (hS_α₂ : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S → ∀ j : Fin n₂, v.valuation E (α₂ j : E) = 1)
    (hS_diff : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S →
      ∀ (i : Fin n₁) (j : Fin n₂), v.valuation E ((α₁ i : E) - (α₂ j : E)) = 1)
    (hrec_I : (∏ w : InfinitePlace E, ΔI_inf w) * (∏ v ∈ S, ΔI v) = 1) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 E), localTransferFactorFinite ΔI χ v α₁ α₂ hdisj) =
      (∏ v ∈ S, localTransferFactorFinite ΔI χ v α₁ α₂ hdisj) ∧
    (∏ w : InfinitePlace E, localTransferFactorInfinite ΔI_inf χ w α₁ α₂ hdisj) *
      (∏ v ∈ S, localTransferFactorFinite ΔI χ v α₁ α₂ hdisj) = 1 ∧
    (∏ w : InfinitePlace E, localTransferFactorInfinite ΔI_inf χ w α₁ α₂ hdisj) *
      (∏ᶠ v : HeightOneSpectrum (𝓞 E), localTransferFactorFinite ΔI χ v α₁ α₂ hdisj) = 1 := by
  have hII_out : ∀ v ∉ S, localDeltaIIFinite χ v α₁ α₂ hdisj = 1 := fun v hv ↦
    localDeltaIIFinite_eq_one_of_unramified χ v (hS_cond v hv) hdisj (hS_α₂ v hv) (hS_diff v hv)
  have hIV_out : ∀ v ∉ S, localDeltaIVFinite v α₁ α₂ = 1 := fun v hv ↦
    localDeltaIVFinite_eq_one_of_unit_diffs v (hS_α₁ v hv) (hS_α₂ v hv) (hS_diff v hv)
  have htrunc : (∏ᶠ v : HeightOneSpectrum (𝓞 E), localTransferFactorFinite ΔI χ v α₁ α₂ hdisj) =
      ∏ v ∈ S, localTransferFactorFinite ΔI χ v α₁ α₂ hdisj :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ by_contra fun hvS ↦ hv (by
      dsimp only; rw [localTransferFactorFinite, hS_ΔI v hvS, hII_out v hvS, hIV_out v hvS,
        Complex.ofReal_one, mul_one, mul_one])
  have hglob : (∏ w : InfinitePlace E, localTransferFactorInfinite ΔI_inf χ w α₁ α₂ hdisj) *
      (∏ v ∈ S, localTransferFactorFinite ΔI χ v α₁ α₂ hdisj) = 1 := by
    have hII : (∏ w : InfinitePlace E, localDeltaIIInfinite χ w α₁ α₂ hdisj) *
        (∏ v ∈ S, localDeltaIIFinite χ v α₁ α₂ hdisj) = 1 := by
      rw [← finprod_eq_prod_of_mulSupport_subset _ (s := S) fun v hv ↦
        by_contra fun hvS ↦ hv (hII_out v hvS)]
      exact global_deltaII_product_formula χ α₁ α₂ hdisj
    have hIV : (∏ w : InfinitePlace E, (localDeltaIVInfinite w α₁ α₂ : ℂ)) *
        (∏ v ∈ S, (localDeltaIVFinite v α₁ α₂ : ℂ)) = 1 := by
      rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, ← Complex.ofReal_mul,
        ← finprod_eq_prod_of_mulSupport_subset _ (s := S) fun v hv ↦
          by_contra fun hvS ↦ hv (hIV_out v hvS),
        global_deltaIV_product_formula α₁ α₂ hdisj, Complex.ofReal_one]
    simp only [localTransferFactorInfinite, localTransferFactorFinite, Finset.prod_mul_distrib]
    calc _ = ((∏ w : InfinitePlace E, ΔI_inf w) * (∏ v ∈ S, ΔI v)) *
          ((∏ w : InfinitePlace E, localDeltaIIInfinite χ w α₁ α₂ hdisj) *
            (∏ v ∈ S, localDeltaIIFinite χ v α₁ α₂ hdisj)) *
          ((∏ w : InfinitePlace E, (localDeltaIVInfinite w α₁ α₂ : ℂ)) *
            (∏ v ∈ S, (localDeltaIVFinite v α₁ α₂ : ℂ))) := by ring
      _ = 1 := by rw [hrec_I, hII, hIV, mul_one, mul_one]
  exact ⟨htrunc, hglob, by rw [htrunc]; exact hglob⟩

end LocalAndGlobalTransferFactors

/-! ### 3. Standard vs. Twisted Sign Shift and Orbital Transfer Weight Invariance -/

/-- Standard ($\eta = 1$) vs. twisted ($\eta = -1$) base-change twist by $\chi \circ \det$. -/
def signedBaseChangeFactor {n : ℕ} {R : Type*} [CommRing R] (η : ℤˣ) (χ : Rˣ →* ℂˣ)
    (Δ : GL (Fin n) R → ℂ) (δ : GL (Fin n) R) : ℂ :=
  (if η = 1 then (1 : ℂ) else (χ (Matrix.GeneralLinearGroup.det δ) : ℂ)) * Δ δ

/-- Standard ($\eta = +1$) and twisted ($\eta = -1$) evaluations of `signedBaseChangeFactor`. -/
theorem signedBaseChangeFactor_one_and_neg_one {n : ℕ} {R : Type*} [CommRing R] (χ : Rˣ →* ℂˣ)
    (Δ : GL (Fin n) R → ℂ) (δ : GL (Fin n) R) :
    signedBaseChangeFactor 1 χ Δ δ = Δ δ ∧
      signedBaseChangeFactor (-1) χ Δ δ = (χ (Matrix.GeneralLinearGroup.det δ) : ℂ) * Δ δ := by
  have hne : (-1 : ℤˣ) ≠ 1 := fun h ↦ by have hv := congrArg Units.val h; norm_num at hv
  exact ⟨by simp [signedBaseChangeFactor], by simp [signedBaseChangeFactor, hne]⟩

/-- Quadratic twisting involution: when $\chi^2 = 1$, twisting twice recovers $\eta = +1$. -/
theorem signedBaseChangeFactor_neg_one_twice {n : ℕ} {R : Type*} [CommRing R] {χ : Rˣ →* ℂˣ}
    (hχ : ∀ u : Rˣ, χ u ^ 2 = 1) (Δ : GL (Fin n) R → ℂ) (δ : GL (Fin n) R) :
    signedBaseChangeFactor (-1) χ (signedBaseChangeFactor (-1) χ Δ) δ =
      signedBaseChangeFactor 1 χ Δ δ := by
  rw [(signedBaseChangeFactor_one_and_neg_one χ _ δ).2,
    (signedBaseChangeFactor_one_and_neg_one χ Δ δ).2,
    (signedBaseChangeFactor_one_and_neg_one χ Δ δ).1, ← mul_assoc, ← sq,
    ← Units.val_pow_eq_pow_val, hχ, Units.val_one, one_mul]

/-- Endoscopic parity dichotomy connecting `signedBaseChangeFactor` to `endoscopicParitySign`. -/
theorem signedBaseChangeFactor_endoscopicParitySign {n m : ℕ} {R : Type*} [CommRing R]
    (χ : Rˣ →* ℂˣ) (Δ : GL (Fin m) R → ℂ) (δ : GL (Fin m) R) :
    signedBaseChangeFactor (endoscopicParitySign n m) χ Δ δ =
      if Even ((n : ℤ) - (m : ℤ)) then Δ δ
      else (χ (Matrix.GeneralLinearGroup.det δ) : ℂ) * Δ δ := by
  rw [signedBaseChangeFactor]; by_cases h : Even ((n : ℤ) - (m : ℤ))
  · simp [h, (endoscopicParitySign_eq_one_iff n m).mpr h]
  · simp [h, mt (endoscopicParitySign_eq_one_iff n m).mp h]

/-- **Central Sign Shift under $-I_n$** for conjugate-symplectic $\chi(-1) = -1$. -/
theorem signedBaseChangeFactor_neg_one_central_neg {n : ℕ} {R : Type*} [CommRing R]
    {χ : Rˣ →* ℂˣ} (hχ_neg : χ (-1) = -1) {Δ : GL (Fin n) R → ℂ}
    (hΔ_neg : ∀ δ : GL (Fin n) R, Δ (diagonalGL (fun _ ↦ -1) * δ) = Δ δ) (δ : GL (Fin n) R) :
    signedBaseChangeFactor (-1) χ Δ (diagonalGL (fun _ ↦ -1) * δ) =
      (((endoscopicParitySign n 0 : ℤˣ) : ℤ) : ℂ) * signedBaseChangeFactor (-1) χ Δ δ := by
  have hdet_neg : Matrix.GeneralLinearGroup.det (diagonalGL (fun _ : Fin n ↦ (-1 : Rˣ))) =
      (-1 : Rˣ) ^ n := Units.ext <| by
    change (diagonalGL (fun _ : Fin n ↦ (-1 : Rˣ))).val.det = (((-1 : Rˣ) ^ n : Rˣ) : R)
    rw [coe_diagonalGL, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Units.val_pow_eq_pow_val]
  rw [(signedBaseChangeFactor_one_and_neg_one χ Δ _).2,
    (signedBaseChangeFactor_one_and_neg_one χ Δ δ).2, hΔ_neg, map_mul, hdet_neg, map_mul, map_pow,
    hχ_neg, Units.val_mul, Units.val_pow_eq_pow_val, coe_complex_endoscopicParitySign]
  simp only [Nat.cast_zero, sub_zero, zpow_natCast, Units.val_neg, Units.val_one]; ring

/-- **Sign Scaling of $\kappa$-Orbital and Stable Orbital Integrals**. -/
theorem kappaOrbitalIntegral_smul_sign {A : Type*} [CommGroup A] [Fintype A]
    (η : ℤˣ) (O : A → ℂ) (κ : A →* ℂˣ) :
    kappaOrbitalIntegral (fun a ↦ (((η : ℤˣ) : ℤ) : ℂ) * O a) κ =
      (((η : ℤˣ) : ℤ) : ℂ) * kappaOrbitalIntegral O κ ∧
    stableOrbitalIntegral (fun a ↦ (((η : ℤˣ) : ℤ) : ℂ) * O a) =
      (((η : ℤˣ) : ℤ) : ℂ) * stableOrbitalIntegral O := by
  classical
  have hsum : ∀ (F : A → ℂ) (φ : A →* ℂˣ),
      kappaOrbitalIntegral F φ = ∑ a : A, (φ a : ℂ) * F a := fun F φ ↦ by
    symm
    calc ∑ a : A, (φ a : ℂ) * F a
        = (Fintype.card A : ℂ)⁻¹ * ∑ ψ ∈ kottwitzDualFinset A,
            (∑ a : A, (((ψ a)⁻¹ : ℂˣ) : ℂ) * (φ a : ℂ)) * kappaOrbitalIntegral F ψ := by
          conv_lhs => arg 2; ext a; rw [← kappaOrbitalIntegral_inversion F a]
          simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (Fintype.card A : ℂ)⁻¹ * ((Fintype.card A : ℂ) * kappaOrbitalIntegral F φ) := by
          congr 1; rw [Finset.sum_eq_single φ]
          · rw [sum_char_inv_mul_eq_ite, ite_eq_left rfl]
          · intro ψ _ hne; rw [sum_char_inv_mul_eq_ite, ite_eq_right hne, zero_mul]
          · exact fun hmem ↦ absurd (mem_kottwitzDualFinset φ) hmem
      _ = kappaOrbitalIntegral F φ :=
          inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _
  have hκ : ∀ φ : A →* ℂˣ, kappaOrbitalIntegral (fun a ↦ (((η : ℤˣ) : ℤ) : ℂ) * O a) φ =
      (((η : ℤˣ) : ℤ) : ℂ) * kappaOrbitalIntegral O φ := fun φ ↦ by
    rw [hsum, hsum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨hκ κ, by rw [← kappaOrbitalIntegral_one, ← kappaOrbitalIntegral_one]; exact hκ 1⟩

section OrbitalTransferWeightInvariance
variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- **Canonical Local Twisted-Norm Orbital Transfer Weight** on $\mathrm{GL}_n(E)$. -/
def twistedNormTransferWeight {n : ℕ} (J : GL (Fin n) E) (w : HeightOneSpectrum (𝓞 E))
    (η : ℤˣ) (χ : Eˣ →* ℂˣ) (δ : GL (Fin n) E) : ℂ :=
  signedBaseChangeFactor η χ (fun γ ↦ (Real.sqrt (FinitePlace.mk w (glWeylDisc γ)) : ℂ))
    (cmNormMap J δ)

omit [IsCMField E] in
/-- **$\mathrm{GL}_n$-Conjugacy Invariance of the Ambient Orbital Transfer Weight**. -/
theorem signedBaseChangeFactor_glWeylDisc_conj {n : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (η : ℤˣ) (χ : Eˣ →* ℂˣ) (h γ : GL (Fin n) E) :
    signedBaseChangeFactor η χ (fun g ↦ (Real.sqrt (FinitePlace.mk w (glWeylDisc g)) : ℂ))
        (h * γ * h⁻¹) =
      signedBaseChangeFactor η χ (fun g ↦ (Real.sqrt (FinitePlace.mk w (glWeylDisc g)) : ℂ)) γ := by
  rw [signedBaseChangeFactor, signedBaseChangeFactor, glWeylDisc_conj,
    show Matrix.GeneralLinearGroup.det (h * γ * h⁻¹) = Matrix.GeneralLinearGroup.det γ by
      rw [map_mul, map_mul, map_inv, mul_comm (Matrix.GeneralLinearGroup.det h), mul_assoc,
        mul_inv_cancel, mul_one]]

/-- **$\theta_J$-Conjugacy Invariance of `twistedNormTransferWeight`**. -/
theorem twistedNormTransferWeight_cmTwistedConj {n : ℕ} {J : GL (Fin n) E}
    (hJ : IsCMHermitian J.val) (w : HeightOneSpectrum (𝓞 E)) (η : ℤˣ) (χ : Eˣ →* ℂˣ)
    (g δ : GL (Fin n) E) :
    twistedNormTransferWeight J w η χ (cmTwistedConj J g δ) =
      twistedNormTransferWeight J w η χ δ := by
  rw [twistedNormTransferWeight, twistedNormTransferWeight, cmNormMap_cmTwistedConj hJ g δ,
    signedBaseChangeFactor_glWeylDisc_conj]

/-- **Unramified Fundamental-Lemma Normalization of `twistedNormTransferWeight`**. -/
theorem twistedNormTransferWeight_diagonal_unramified {n : ℕ} (d α : Fin n → Eˣ)
    {w : HeightOneSpectrum (𝓞 E)} (hwJ : w ∉ hermitianBadPlaces (diagonalGL d)) (χ : Eˣ →* ℂˣ)
    (hβ : ∀ i : Fin n, w.valuation E ((α i : E) * (IsCMField.complexConj E (α i : E))⁻¹) = 1)
    (hdiff : ∀ i j : Fin n, i ≠ j → w.valuation E
      (((α i : E) * (IsCMField.complexConj E (α i : E))⁻¹) -
        ((α j : E) * (IsCMField.complexConj E (α j : E))⁻¹)) = 1) :
    localMatrixGL (diagonalGL d) w ∈ localHyperspecialSubgroup E n w ∧
      twistedNormTransferWeight (diagonalGL d) w 1 χ (diagonalGL α) = 1 := by
  refine ⟨localMatrixGL_mem_localHyperspecialSubgroup_of_notMem _ hwJ, ?_⟩
  have hcoe : ∀ k : Fin n,
      ((α k * Units.map (IsCMField.complexConj E).toRingHom.toMonoidHom (α k)⁻¹ : Eˣ) : E) =
        (α k : E) * (IsCMField.complexConj E (α k : E))⁻¹ := fun k ↦ by
    simp [Units.val_mul, Units.coe_map]
  rw [twistedNormTransferWeight, (signedBaseChangeFactor_one_and_neg_one χ _ _).1,
    cmNormMap_diagonalGL, glWeylDisc_diagonalGL, (FinitePlace.mk_apply_eq_one_iff w _).mpr
      (valuation_torusWeylDisc_eq_one_of_unit_diffs w (fun i ↦ by rw [hcoe i]; exact hβ i)
        (fun i j hij ↦ by rw [hcoe i, hcoe j]; exact hdiff i j hij)),
    Real.sqrt_one, Complex.ofReal_one]

end OrbitalTransferWeightInvariance

/-! ### 4. Concrete Realizations and Hypothesis-Sharpness Counterexamples -/

/-- Explicit rank-$1$ CM norm over $\mathbb{Q}(i)$: $N_{I_1}(1 + 2i) = (-3 + 4i)/5$. -/
theorem gaussianRat_rankOne_cmNormMap_realization :
    let _ : IsCMField (CyclotomicField 4 ℚ) :=
      have _ : NeZero (4 : ℚ) := ⟨by norm_num⟩
      let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
        CyclotomicField.isCyclotomicExtension 4 ℚ
      IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ) (S := {4})
        ⟨4, Set.mem_singleton 4, by omega⟩
    ∃ (i : CyclotomicField 4 ℚ) (z : (CyclotomicField 4 ℚ)ˣ),
      i ^ 2 = -1 ∧ IsCMField.complexConj (CyclotomicField 4 ℚ) i = -i ∧
      (z : CyclotomicField 4 ℚ) = 1 + 2 * i ∧
      (cmNormMap (1 : GL (Fin 1) (CyclotomicField 4 ℚ)) (diagonalGL ![z])).val 0 0 =
        (-3 + 4 * i) / 5 ∧
      cmNormReal
        ((cmNormMap (1 : GL (Fin 1) (CyclotomicField 4 ℚ)) (diagonalGL ![z])).val 0 0) = 1 ∧
      glWeylDisc (cmNormMap (1 : GL (Fin 1) (CyclotomicField 4 ℚ)) (diagonalGL ![z])) = 1 := by
  have _ : NeZero (4 : ℚ) := ⟨by norm_num⟩
  let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  let _ : IsCMField (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ) (S := {4})
      ⟨4, Set.mem_singleton 4, by omega⟩
  dsimp only
  let K := CyclotomicField 4 ℚ
  let i : K := IsCyclotomicExtension.zeta 4 ℚ K
  have hprim : IsPrimitiveRoot i 4 := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have hi_sq : i ^ 2 = -1 := eq_neg_of_add_eq_zero_left <| (mul_eq_zero.mp
    (show (i ^ 2 - 1) * (i ^ 2 + 1) = 0 by
      rw [show (i ^ 2 - 1) * (i ^ 2 + 1) = i ^ 4 - 1 by ring, hprim.pow_eq_one, sub_self])
    ).resolve_left (sub_ne_zero.mpr fun h ↦ by have := hprim.dvd_of_pow_eq_one 2 h; omega)
  have hconj_i : IsCMField.complexConj K i = -i := by
    obtain ⟨τ⟩ := (inferInstance : Nonempty (K →+* ℂ))
    apply τ.injective; rw [IsCMField.complexEmbedding_complexConj, map_neg]
    have hmul : τ i * star (τ i) = 1 := by
      change τ i * (starRingEnd ℂ) (τ i) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one
        (by rw [← map_pow, hprim.pow_eq_one, map_one]) (by norm_num), one_pow, Complex.ofReal_one]
    have hinv : τ i * (-τ i) = 1 := by
      rw [mul_neg, ← sq, ← map_pow, hi_sq, map_neg, map_one, neg_neg]
    exact mul_left_cancel₀ (fun h0 ↦ by rw [h0, zero_mul] at hinv; exact zero_ne_one hinv)
      (hmul.trans hinv.symm)
  have hprod5 : (1 - 2 * i) * (1 + 2 * i) = 5 := by linear_combination -4 * hi_sq
  have hne5 : (5 : K) ≠ 0 := by norm_num
  have hconj_ne : (1 - 2 * i : K) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hprod5; exact hne5 hprod5.symm
  let z : Kˣ := Units.mk0 (1 + 2 * i) fun h0 ↦ by
    rw [h0, mul_zero] at hprod5; exact hne5 hprod5.symm
  have hdet00 : (cmNormMap (1 : GL (Fin 1) K) (diagonalGL ![z])).val 0 0 =
      (cmNormMap (1 : GL (Fin 1) K) (diagonalGL ![z])).val.det := (Matrix.det_fin_one _).symm
  have hval : (cmNormMap (1 : GL (Fin 1) K) (diagonalGL ![z])).val 0 0 = (-3 + 4 * i) / 5 := by
    rw [hdet00, det_cmNormMap, show (diagonalGL ![z]).val.det = 1 + 2 * i by
        rw [coe_diagonalGL, Matrix.det_diagonal, Fin.prod_univ_one]; rfl,
      show IsCMField.complexConj K (1 + 2 * i) = 1 - 2 * i by
        rw [map_add, map_one, map_mul, map_ofNat, hconj_i]; ring, eq_div_iff hne5]
    apply mul_left_cancel₀ hconj_ne
    rw [show (1 - 2 * i) * ((1 + 2 * i) * (1 - 2 * i)⁻¹ * 5) =
        ((1 - 2 * i) * (1 - 2 * i)⁻¹) * ((1 + 2 * i) * 5) by ring,
      mul_inv_cancel₀ hconj_ne, one_mul, ← hprod5]
    linear_combination (4 - 8 * i) * hi_sq
  exact ⟨i, z, hi_sq, hconj_i, rfl, hval,
    by rw [hdet00]; exact (cmNormReal_det_cmNormMap _ _).1,
    by rw [show (1 : GL (Fin 1) K) = diagonalGL ![1] from Units.ext <|
        Matrix.ext fun a b ↦ by fin_cases a; fin_cases b; simp [coe_diagonalGL],
      cmNormMap_diagonalGL, glWeylDisc_diagonalGL, torusWeylDisc_one]⟩

/-- Rank-$2$ regular diagonal transfer, cross-Weyl ratio, and global $\Delta_{\mathrm{IV}}$ law. -/
theorem rankTwo_regular_diagonal_transfer_realization (E : Type*) [Field E] [NumberField E] :
    let α₁ : Fin 1 → Eˣ := ![1]
    let α₂ : Fin 1 → Eˣ := ![-1]
    torusWeylDisc α₁ = 1 ∧ torusWeylDisc α₂ = 1 ∧ crossWeylDisc α₁ α₂ = 4 ∧
    glWeylDisc (diagonalGL (Fin.append α₁ α₂)) = 4 ∧
    endoscopicDiscriminantRatio (![1] : Fin 1 → ℂˣ) (![-1] : Fin 1 → ℂˣ) = 2 ∧
    (∀ w : HeightOneSpectrum (𝓞 E), (2 : 𝓞 E) ∉ w.asIdeal → localDeltaIVFinite w α₁ α₂ = 1) ∧
    (∏ w : InfinitePlace E, localDeltaIVInfinite w α₁ α₂) *
      (∏ᶠ v : HeightOneSpectrum (𝓞 E), localDeltaIVFinite v α₁ α₂) = 1 := by
  intro α₁ α₂
  have hcr : crossWeylDisc α₁ α₂ = 4 := by
    rw [crossWeylDisc, Fin.prod_univ_one, Fin.prod_univ_one]; simp [α₁, α₂]; norm_num
  have hdisj : ∀ (i : Fin 1) (j : Fin 1), α₁ i ≠ α₂ j := fun i j h ↦ by
    fin_cases i; fin_cases j
    have h1 : (1 : E) = -1 := by simpa [α₁, α₂] using congrArg Units.val h
    have h2 : (2 : E) = 0 := by linear_combination h1
    norm_num at h2
  have hratio : endoscopicDiscriminantRatio (![1] : Fin 1 → ℂˣ) (![-1] : Fin 1 → ℂˣ) = 2 := by
    let r := endoscopicDiscriminantRatio (![1] : Fin 1 → ℂˣ) (![-1] : Fin 1 → ℂˣ)
    have hsqC : ((r ^ 2 : ℝ) : ℂ) = 4 := by
      dsimp only [r]; rw [← endoscopicCrossResultant_eq_discriminantRatio_sq,
        endoscopicCrossResultant_of_norm_eq_one (fun i ↦ by fin_cases i; simp)
          (fun j ↦ by fin_cases j; simp), Fin.prod_univ_one, Fin.prod_univ_one]; simp; norm_num
    exact (sq_eq_sq₀ (endoscopicDiscriminantRatio_nonneg _ _) (by norm_num)).mp
      (by exact_mod_cast (show ((r ^ 2 : ℝ) : ℂ) = ((2 ^ 2 : ℝ) : ℂ) by rw [hsqC]; norm_num))
  refine ⟨torusWeylDisc_one α₁, torusWeylDisc_one α₂, hcr,
    by rw [glWeylDisc_diagonalGL, torusWeylDisc_append, torusWeylDisc_one, torusWeylDisc_one, hcr,
      one_mul, one_mul], hratio, fun w hw2 ↦ localDeltaIVFinite_eq_one_of_unit_diffs w
      (fun i ↦ by fin_cases i; simp [α₁]) (fun j ↦ by fin_cases j; simp [α₂, Valuation.map_neg])
      (fun i j ↦ by
        fin_cases i; fin_cases j; change w.valuation E ((1 : E) - (-1 : E)) = 1
        rw [show (1 : E) - (-1 : E) = algebraMap (𝓞 E) E (2 : 𝓞 E) by rw [map_ofNat]; norm_num,
          HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl]; exact hw2),
    global_deltaIV_product_formula α₁ α₂ hdisj⟩

/-- Sharpness 1: regularity fails on $I_2$, where $D_{\mathrm{GL}_2}(I_2) = 0$. -/
theorem regularity_sharpness_identity_matrix (E : Type*) [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) :
    glWeylDisc (1 : GL (Fin 2) E) = 0 ∧ torusWeylDisc (fun _ : Fin 2 ↦ (1 : Eˣ)) = 0 ∧
      localWeylFactorFinite w (fun _ : Fin 2 ↦ (1 : Eˣ)) = 0 := by
  have htor : torusWeylDisc (fun _ : Fin 2 ↦ (1 : Eˣ)) = 0 := by rw [torusWeylDisc_two]; simp
  exact ⟨(glWeylDisc_scalar_eq_zero (R := E) (by omega) 1).2, htor,
    by rw [localWeylFactorFinite, htor, map_zero, Real.sqrt_zero]⟩

/-- Sharpness 2a: $J_w = \mathrm{diag}(\varpi_w, 1) \notin K_w$ breaks $K_w$-stability. -/
theorem unramified_sharpness_uniformizer_form {E : Type*} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) (ϖ : (w.adicCompletion E)ˣ)
    (hϖ : TauCeti.IsUniformizer (w.adicCompletion E) ϖ) :
    let J_w : GL (Fin 2) (w.adicCompletion E) := diagonalGL ![ϖ, 1]
    J_w ∉ localHyperspecialSubgroup E 2 w ∧
    ∃ k ∈ localHyperspecialSubgroup E 2 w,
      unitaryCongruenceAut J_w k ∉ localHyperspecialSubgroup E 2 w ∧
      k * unitaryCongruenceAut J_w k ∉ localHyperspecialSubgroup E 2 w := by
  intro J_w
  obtain ⟨_, _, _, _, hnotK, ⟨k, hk, hθnotK⟩⟩ :=
    local_uniformizer_diag_notMem_localHyperspecialSubgroup w ϖ hϖ
  refine ⟨hnotK, k, hk, hθnotK, fun hnormK ↦ hθnotK ?_⟩
  rw [show unitaryCongruenceAut J_w k = k⁻¹ * (k * unitaryCongruenceAut J_w k) by group]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hk) hnormK

private lemma crossWeylDisc_one_unit {R : Type*} [CommRing R] (u : Rˣ) :
    crossWeylDisc (![1] : Fin 1 → Rˣ) ![u] = -((1 : R) - (u : R)) ^ 2 * (((u⁻¹ : Rˣ) : R)) := by
  rw [crossWeylDisc, Fin.prod_univ_one, Fin.prod_univ_one]
  change (1 - 1 * (((u⁻¹ : Rˣ) : R))) * (1 - (u : R) * 1) = _
  calc (1 - 1 * (((u⁻¹ : Rˣ) : R))) * (1 - (u : R) * 1)
      = ((u : R) * (((u⁻¹ : Rˣ) : R)) - (((u⁻¹ : Rˣ) : R))) * (1 - (u : R)) := by
          rw [Units.mul_inv]; ring
    _ = -((1 : R) - (u : R)) ^ 2 * (((u⁻¹ : Rˣ) : R)) := by ring

/-- Sharpness 2b: close global $w$-adic units give $\Delta_{\mathrm{IV}, w} < 1$. -/
theorem unramified_sharpness_close_eigenvalues_global {E : Type*} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) :
    ∃ (α₀ α₁ : Eˣ), α₀ ≠ α₁ ∧ w.valuation E (α₀ : E) = 1 ∧ w.valuation E (α₁ : E) = 1 ∧
      w.valuation E ((α₀ : E) - (α₁ : E)) < 1 ∧
      localDeltaIVFinite w ![α₀] ![α₁] < 1 ∧ localDeltaIVFinite w ![α₀] ![α₁] ≠ 1 := by
  obtain ⟨π, hπ_mem, hπ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  have hπ_lt : w.valuation E (algebraMap (𝓞 E) E π) < 1 :=
    (HeightOneSpectrum.valuation_of_algebraMap w π).trans_lt
      ((HeightOneSpectrum.intValuation_lt_one_iff_mem w π).mpr hπ_mem)
  have hval_sum : w.valuation E (1 + algebraMap (𝓞 E) E π) = 1 := by
    rw [(w.valuation E).map_add_eq_of_lt_left (by simpa using hπ_lt), map_one]
  let α₁ : Eˣ := Units.mk0 (1 + algebraMap (𝓞 E) E π) fun h0 ↦ by
    rw [h0, map_zero] at hval_sum; exact zero_ne_one hval_sum
  have hdiff_lt : w.valuation E ((1 : E) - (α₁ : E)) < 1 := by
    change w.valuation E (1 - (1 + algebraMap (𝓞 E) E π)) < 1
    rw [show (1 : E) - (1 + algebraMap (𝓞 E) E π) = -(algebraMap (𝓞 E) E π) by ring,
      Valuation.map_neg]; exact hπ_lt
  have hcr_lt : w.valuation E (crossWeylDisc ![1] ![α₁]) < 1 := by
    rw [crossWeylDisc_one_unit, map_mul, Valuation.map_neg, map_pow,
      valuation_inv_eq_one w hval_sum, mul_one, sq]
    exact (mul_le_mul_of_nonneg_right hdiff_lt.le zero_le).trans_lt (by simpa using hdiff_lt)
  have hsqrt_lt : localDeltaIVFinite w ![1] ![α₁] < 1 :=
    (Real.sqrt_lt_sqrt (apply_nonneg _ _) (lt_of_le_of_ne
      ((FinitePlace.mk_apply_le_one_iff w _).mpr hcr_lt.le)
      (fun h ↦ hcr_lt.ne ((FinitePlace.mk_apply_eq_one_iff w _).mp h)))).trans_eq Real.sqrt_one
  exact ⟨1, α₁, fun h ↦ hπ_ne (IsFractionRing.injective (𝓞 E) E (by
    have hv : (1 : E) = 1 + algebraMap (𝓞 E) E π := congrArg Units.val h
    simpa using (by linear_combination -hv : algebraMap (𝓞 E) E π = 0))),
    map_one _, hval_sum, hdiff_lt, hsqrt_lt, hsqrt_lt.ne⟩

/-- Sharpness 2c: local uniformizer units give $v_w(D_{\mathrm{cross}}(1, 1+\varpi_w)) = e^{-2}$. -/
theorem unramified_sharpness_close_eigenvalues_local {E : Type*} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) (ϖ : (w.adicCompletion E)ˣ)
    (hϖ : TauCeti.IsUniformizer (w.adicCompletion E) ϖ) :
    ∃ (α₀ α₁ : (w.adicCompletion E)ˣ), α₀ ≠ α₁ ∧
      Valued.v (α₀ : w.adicCompletion E) = 1 ∧ Valued.v (α₁ : w.adicCompletion E) = 1 ∧
      Valued.v (crossWeylDisc ![α₀] ![α₁]) = WithZero.exp (-2) ∧
      Valued.v (crossWeylDisc ![α₀] ![α₁]) ≠ 1 := by
  let K := w.adicCompletion E
  have hval_ϖ : Valued.v (ϖ : K) = WithZero.exp (-1) :=
    w.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ
  have hval_sum : Valued.v (1 + (ϖ : K)) = 1 := by
    have hlt : Valued.v (ϖ : K) < 1 := by
      rw [hval_ϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    rw [(Valued.v : Valuation K _).map_add_eq_of_lt_left (by simpa using hlt), map_one]
  let α₁ : Kˣ := Units.mk0 (1 + (ϖ : K)) fun h0 ↦ by
    rw [h0, map_zero] at hval_sum; exact zero_ne_one hval_sum
  have hα₁_inv : Valued.v (((α₁⁻¹ : Kˣ) : K)) = 1 := by
    have h1 : Valued.v (α₁ : K) * Valued.v (((α₁⁻¹ : Kˣ) : K)) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rwa [show Valued.v (α₁ : K) = 1 from hval_sum, one_mul] at h1
  have hcr_val : Valued.v (crossWeylDisc ![1] ![α₁]) = WithZero.exp (-2) := by
    rw [crossWeylDisc_one_unit, map_mul, Valuation.map_neg, map_pow, hα₁_inv, mul_one,
      show (1 : K) - (α₁ : K) = -(ϖ : K) by change 1 - (1 + (ϖ : K)) = _; ring,
      Valuation.map_neg, hval_ϖ, sq, ← WithZero.exp_add]; norm_num
  exact ⟨1, α₁, fun h ↦ ϖ.ne_zero (by
    have hv : (1 : K) = 1 + ϖ := congrArg Units.val h; linear_combination -hv),
    map_one _, hval_sum, hcr_val, fun h ↦ by
      rw [hcr_val, ← WithZero.exp_zero] at h; have := WithZero.exp_inj.mp h; omega⟩

/-- Sharpness 3: ordinary conjugation changes $\mathrm{tr}(N_{I_2}(\delta))$ from $2$ to $6$. -/
theorem ordinary_conj_not_invariant_cmNormMap_sharpness (E : Type*)
    [Field E] [NumberField E] [IsCMField E] :
    ∃ (g δ : GL (Fin 2) E),
      (cmNormMap (1 : GL (Fin 2) E) δ).val.trace = 2 ∧
      (cmNormMap (1 : GL (Fin 2) E) (cmTwistedConj 1 g δ)).val.trace = 2 ∧
      (cmNormMap (1 : GL (Fin 2) E) (g * δ * g⁻¹)).val.trace = 6 ∧
      (cmNormMap (1 : GL (Fin 2) E) (g * δ * g⁻¹)).val.trace ≠
        (cmNormMap (1 : GL (Fin 2) E) δ).val.trace ∧
      (cmNormMap (1 : GL (Fin 2) E) (g * δ * g⁻¹)).val.charpoly ≠
        (cmNormMap (1 : GL (Fin 2) E) δ).val.charpoly := by
  let g : GL (Fin 2) E := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
  let δ : GL (Fin 2) E := ⟨!![1, 0; 0, -1], !![1, 0; 0, -1],
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
  have hNδ : cmNormMap (1 : GL (Fin 2) E) δ = 1 := by
    rw [cmNormMap_of_mem_cmUnitarySubgroup (by
      change δ.valᴴ * (1 : Matrix (Fin 2) (Fin 2) E) * δ.val = 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [δ, Matrix.mul_apply, Fin.sum_univ_two]), sq]
    exact Units.ext δ.val_inv
  have htrδ : (cmNormMap (1 : GL (Fin 2) E) δ).val.trace = 2 := by rw [hNδ]; simp [Matrix.trace]
  have hconj_val : (g * δ * g⁻¹).val = !![1, -2; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g, δ, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hN_conj : (cmNormMap (1 : GL (Fin 2) E) (g * δ * g⁻¹)).val = !![5, 2; 2, 1] := by
    have hinv : ((g * δ * g⁻¹)⁻¹ : GL (Fin 2) E) = g * δ * g⁻¹ :=
      inv_eq_of_mul_eq_one_left <| Units.ext <| by
        rw [Units.val_mul, hconj_val]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hθ : (cmTwistedAut (1 : GL (Fin 2) E) (g * δ * g⁻¹)).val = !![1, 0; -2, -1] := by
      rw [coe_cmTwistedAut, hinv, hconj_val]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
    rw [cmNormMap, kottwitzNorm_eq, Units.val_mul, hconj_val,
      show (twistedAut (IsCMField.complexConj E).toRingEquiv (1 : GL (Fin 2) E)⁻¹
        (g * δ * g⁻¹)).val = (cmTwistedAut 1 (g * δ * g⁻¹)).val from rfl, hθ]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have htr_conj : (cmNormMap (1 : GL (Fin 2) E) (g * δ * g⁻¹)).val.trace = 6 := by
    rw [hN_conj, Matrix.trace, Fin.sum_univ_two]; simp; norm_num
  refine ⟨g, δ, htrδ,
    by rw [(cmNormMap_cmTwistedConj_invariants (isCMHermitian_one 2) g δ).2.1, htrδ], htr_conj,
    by rw [htr_conj, htrδ]; norm_num, fun hcp ↦ ?_⟩
  have h1 := congrArg (fun p : E[X] ↦ p.eval 1) hcp
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, hN_conj, hNδ, Matrix.det_fin_two,
    Matrix.det_fin_two] at h1; simp at h1

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
