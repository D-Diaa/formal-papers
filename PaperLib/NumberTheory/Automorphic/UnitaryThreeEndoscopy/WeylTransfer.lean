/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.NumberTheory.Automorphic.PicardPelShimura.BellaicheConstTerm
public import PaperLib.NumberTheory.Automorphic.UnitaryThreeEndoscopy.DualInvolutions
public import PaperLib.NumberTheory.ModularForms.UnitaryGroup

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Endoscopic Norm, Twisted Conjugacy, and Weyl Transfer Algebra for $\mathrm{U}(3)$

Under standard Lean axioms, this module develops the algebraic norm, Galois--Hermitian twisted
conjugacy, characteristic-polynomial conjugate-reciprocity, exact Weyl discriminant factorization,
and Rogawski transfer factor for the quasi-split unitary group $\mathrm{U}(3)$ and its elliptic
endoscopic group $H = \mathrm{U}(2) \times \mathrm{U}(1)$, following Rogawski (1990, §§2.5, 4.5,
4.8, 4.9, 12.1).

## Main definitions

- `antiDiag2`, `quasiSplitU3`, `quasiSplitU2`, `unitaryToUnits`, `u21EmbedU3`: anti-diagonal
  Hermitian form on $\mathrm{U}(2)$, quasi-split unitary groups $\mathrm{U}(3)$ and
  $\mathrm{U}(2)$, and the endoscopic embedding $\mathrm{U}(2) \times \mathrm{U}(1) \hookrightarrow
  \mathrm{U}(3)$.
- `glConjTransposeInv`, `krInvolution`, `IsTwistedConj`, `krNorm`: the conjugate-transpose
  inverse automorphism, Kottwitz--Rogawski Galois--Hermitian involution $\tau_J$, twisted
  conjugacy, and algebraic norm map $N_J(x) = x \cdot \tau_J(x)$.
- `crossResultant`, `discr2`, `discr3`, `weylDiscU3`, `weylDiscU21`: cross-eigenvalue resultant,
  polynomial discriminants, and Harish-Chandra Weyl discriminants.
- `centralUnitaryU2`, `IsRegularU21`, `rogawskiTransferFactor`, `quasiSplitU2Elliptic`: central
  unitary scalars, relative regularity, unnormalized algebraic resultant transfer factor
  $\Delta_\mu(h, z) = \mu(R(h, z))$, and archimedean elliptic torus elements in
  $\mathrm{U}(2)(\mathbb{R})$.

## Main results

- `u21EmbedU3_injective`, `u21EmbedU3_det`, `charpoly_endoscopicEmbedMat`, `charpoly_u21EmbedU3`:
  injectivity, determinant, and characteristic polynomial factorization for the endoscopic
  embedding.
- `conjTranspose_eq_inv_conj_of_mem_U`, `charpoly_conjTranspose_of_mem_U`,
  `det_mul_star_det_eq_one_of_mem_U`, `trace_eq_det_mul_star_trace_of_mem_U_fin_two`,
  `charpoly_coeff_one_of_mem_U_fin_three`: unitary conjugate-reciprocal characteristic polynomial
  identities in ranks $2$ and $3$.
- `krInvolution_involutive_of_conjTranspose_smul`, `krInvolution_eq_self_iff_mem_U`,
  `isTwistedConj_equivalence`, `krNorm_of_twistedConj`, `krInvolution_krNorm`,
  `krNorm_eq_sq_of_mem_U`, `stable_cocycle_of_conj`: Galois--Hermitian involution, fixed points,
  twisted conjugacy, norm laws, and stable-conjugacy cocycle identities.
- `crossResultant_eq_eval_charpoly`, `star_crossResultant`, `norm_crossResultant_eq`,
  `weylDiscU3_u21EmbedU3`: resultant conjugate-reciprocity and exact Weyl discriminant
  factorization.
- `rogawskiTransferFactor_ne_zero_iff`, `rogawskiTransferFactor_conj`,
  `rogawskiTransferFactor_central_mul`, `crossResultant_diag_exp`,
  `norm_crossResultant_diag_exp`, `crossResultant_quasiSplitU2Elliptic`,
  `norm_crossResultant_quasiSplitU2Elliptic`: transfer factor invariance, scaling, and
  archimedean trigonometric formulas.

## References

* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Annals of
  Mathematics Studies, vol. 123, Princeton University Press, 1990, ISBN 978-1-4008-8244-1,
  DOI `10.1515/9781400882441`, §§2.5, 4.5, 4.8, 4.9, 12.1.
-/

public section

noncomputable section

open Matrix Polynomial

namespace PaperLib.NumberTheory.Automorphic.UnitaryThreeEndoscopy

/-! ### 1. Quasi-Split $\mathrm{U}(3)$ and Endoscopic $H = \mathrm{U}(2) \times \mathrm{U}(1)$ -/

/-- Anti-diagonal signature-$(1, 1)$ Hermitian form `!![0, 1; 1, 0]` for quasi-split
$\mathrm{U}(2)$. -/
def antiDiag2 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; 1, 0]

/-- Entrywise evaluation of `antiDiag2 R`. -/
theorem antiDiag2_apply (R : Type*) [CommRing R] (i j : Fin 2) :
    antiDiag2 R i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `antiDiag2 R` is Hermitian ($J^{\mathrm{H}} = J$). -/
@[simp]
theorem antiDiag2_conjTranspose (R : Type*) [CommRing R] [StarRing R] :
    (antiDiag2 R)ᴴ = antiDiag2 R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antiDiag2, conjTranspose_apply]

/-- `antiDiag2 R` is symmetric ($J^{\mathsf{T}} = J$). -/
@[simp]
theorem antiDiag2_transpose (R : Type*) [CommRing R] :
    (antiDiag2 R)ᵀ = antiDiag2 R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antiDiag2, transpose_apply]

/-- `antiDiag2 R` is involutive ($J^2 = I_2$). -/
@[simp]
theorem antiDiag2_mul_self (R : Type*) [CommRing R] :
    antiDiag2 R * antiDiag2 R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antiDiag2, Matrix.mul_apply, Fin.sum_univ_two]

/-- $\det(\mathrm{antiDiag2}\, R) = -1$. -/
@[simp]
theorem det_antiDiag2 (R : Type*) [CommRing R] :
    (antiDiag2 R).det = -1 := by
  rw [antiDiag2, Matrix.det_fin_two]
  simp

/-- Quasi-split unitary group $\mathrm{U}(3)$ attached to the anti-diagonal form
`PaperLib.PicardPelShimura.picardAntiDiag E`. -/
abbrev quasiSplitU3 (E : Type*) [CommRing E] [StarRing E] :=
  UnitarySimilitude.U (PaperLib.PicardPelShimura.picardAntiDiag E)

/-- Quasi-split unitary group $\mathrm{U}(2)$ attached to `antiDiag2 E`. -/
abbrev quasiSplitU2 (E : Type*) [CommRing E] [StarRing E] :=
  UnitarySimilitude.U (antiDiag2 E)

/-- Canonical inclusion of the norm-$1$ unitary elements `unitary E` into the unit group `Eˣ`. -/
def unitaryToUnits {E : Type*} [CommRing E] [StarRing E] : unitary E →* Eˣ where
  toFun z := ⟨(z : E), star (z : E), Unitary.coe_mul_star_self z, Unitary.coe_star_mul_self z⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

/-- Underlying ring value of `unitaryToUnits z`. -/
@[simp]
theorem coe_unitaryToUnits {E : Type*} [CommRing E] [StarRing E] (z : unitary E) :
    ((unitaryToUnits z : Eˣ) : E) = (z : E) := by
  rfl

/-- Underlying ring value of `(unitaryToUnits z)⁻¹`. -/
@[simp]
theorem coe_unitaryToUnits_inv {E : Type*} [CommRing E] [StarRing E] (z : unitary E) :
    (((unitaryToUnits z)⁻¹ : Eˣ) : E) = star (z : E) := by
  rfl

/-- `unitaryToUnits` is injective. -/
theorem unitaryToUnits_injective {E : Type*} [CommRing E] [StarRing E] :
    Function.Injective (unitaryToUnits (E := E)) := by
  intro z₁ z₂ hz
  apply Subtype.ext
  exact congrArg Units.val hz

private lemma endoscopicEmbedHat_mem_quasiSplitU3 {E : Type*} [CommRing E] [StarRing E]
    (h : quasiSplitU2 E) (z : unitary E) :
    endoscopicEmbedHat E (h.1, unitaryToUnits z) ∈ quasiSplitU3 E := by
  rw [UnitarySimilitude.mem_U_iff]
  have hh : (h.1 : Matrix (Fin 2) (Fin 2) E) * antiDiag2 E *
      (h.1 : Matrix (Fin 2) (Fin 2) E)ᴴ = antiDiag2 E := UnitarySimilitude.mem_U_iff.mp h.2
  have hz : (z : E) * star (z : E) = 1 := Unitary.coe_mul_star_self z
  have h00 := congr_fun (congr_fun hh 0) 0
  have h01 := congr_fun (congr_fun hh 0) 1
  have h10 := congr_fun (congr_fun hh 1) 0
  have h11 := congr_fun (congr_fun hh 1) 1
  simp only [antiDiag2, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, of_apply,
    cons_val_zero, cons_val_one, Fin.isValue, mul_zero, mul_one,
    add_zero, zero_add] at h00 h01 h10 h11
  rw [endoscopicEmbedHat_val, coe_unitaryToUnits]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [PaperLib.PicardPelShimura.picardAntiDiag_apply, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three, conjTranspose_apply] using h00
  · simp [PaperLib.PicardPelShimura.picardAntiDiag_apply, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three, conjTranspose_apply]
  · simpa [PaperLib.PicardPelShimura.picardAntiDiag_apply, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three, conjTranspose_apply] using h01
  · simp [PaperLib.PicardPelShimura.picardAntiDiag_apply, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three, conjTranspose_apply]
  · simp [PaperLib.PicardPelShimura.picardAntiDiag_apply, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three, conjTranspose_apply, hz]
  · simp [PaperLib.PicardPelShimura.picardAntiDiag_apply, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three, conjTranspose_apply]
  · simpa [PaperLib.PicardPelShimura.picardAntiDiag_apply, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three, conjTranspose_apply] using h10
  · simp [PaperLib.PicardPelShimura.picardAntiDiag_apply, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three, conjTranspose_apply]
  · simpa [PaperLib.PicardPelShimura.picardAntiDiag_apply, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three, conjTranspose_apply] using h11

/-- Endoscopic embedding $\mathrm{U}(2) \times \mathrm{U}(1) \hookrightarrow \mathrm{U}(3)$
sending $(h, z) \mapsto \iota(h, z)$. -/
def u21EmbedU3 (E : Type*) [CommRing E] [StarRing E] :
    quasiSplitU2 E × unitary E →* quasiSplitU3 E where
  toFun x := ⟨endoscopicEmbedHat E (x.1.1, unitaryToUnits x.2),
    endoscopicEmbedHat_mem_quasiSplitU3 x.1 x.2⟩
  map_one' := Subtype.ext (by
    change endoscopicEmbedHat E (1, unitaryToUnits 1) = 1
    rw [map_one]
    exact map_one (endoscopicEmbedHat E))
  map_mul' x y := Subtype.ext (by
    change endoscopicEmbedHat E (x.1.1 * y.1.1, unitaryToUnits (x.2 * y.2)) =
      endoscopicEmbedHat E (x.1.1, unitaryToUnits x.2) *
        endoscopicEmbedHat E (y.1.1, unitaryToUnits y.2)
    rw [(unitaryToUnits (E := E)).map_mul, ← (endoscopicEmbedHat E).map_mul]
    rfl)

/-- Underlying $\mathrm{GL}_3(E)$ element of `u21EmbedU3 E (h, z)`. -/
theorem u21EmbedU3_val (E : Type*) [CommRing E] [StarRing E]
    (h : quasiSplitU2 E) (z : unitary E) :
    (u21EmbedU3 E (h, z)).1 = endoscopicEmbedHat E (h.1, unitaryToUnits z) := by
  rfl

/-- `u21EmbedU3 E` is injective. -/
theorem u21EmbedU3_injective (E : Type*) [CommRing E] [StarRing E] :
    Function.Injective (u21EmbedU3 E) := by
  rintro ⟨h₁, z₁⟩ ⟨h₂, z₂⟩ heq
  have hgl : endoscopicEmbedHat E (h₁.1, unitaryToUnits z₁) =
      endoscopicEmbedHat E (h₂.1, unitaryToUnits z₂) := congrArg Subtype.val heq
  have hprod := endoscopicEmbedHat_injective E hgl
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hprod))
    (unitaryToUnits_injective (congrArg Prod.snd hprod))

/-- Determinant of `u21EmbedU3 E (h, z)` equals $(\det h) z$. -/
theorem u21EmbedU3_det (E : Type*) [CommRing E] [StarRing E]
    (h : quasiSplitU2 E) (z : unitary E) :
    Matrix.GeneralLinearGroup.det (u21EmbedU3 E (h, z)).1 =
      Matrix.GeneralLinearGroup.det h.1 * unitaryToUnits z := by
  rw [u21EmbedU3_val, endoscopicEmbedHat_det]

private lemma charpoly_embed_identity {S : Type*} [CommRing S] (x a b c d z : S) :
    (x - a) * (x - z) * (x - d) -
      (x - a) * 0 * 0 - 0 * 0 * (x - d) + 0 * 0 * -c + -b * 0 * 0 - -b * (x - z) * -c =
    ((x - a) * (x - d) - -b * -c) * (x - z) := by
  ring

/-- Characteristic polynomial factorization for an embedded $2 \times 2$ block and scalar:
`charpoly !![h 0 0, 0, h 0 1; 0, z, 0; h 1 0, 0, h 1 1] = h.charpoly * (X - C z)`. -/
theorem charpoly_endoscopicEmbedMat {R : Type*} [CommRing R]
    (h : Matrix (Fin 2) (Fin 2) R) (z : R) :
    (!![h 0 0, 0, h 0 1; 0, z, 0; h 1 0, 0, h 1 1] : Matrix (Fin 3) (Fin 3) R).charpoly =
      h.charpoly * (X - C z) := by
  rw [Matrix.charpoly, Matrix.charpoly, Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, of_apply,
    cons_val_zero, cons_val_one, cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, map_zero, sub_zero, zero_sub]
  exact charpoly_embed_identity X (C (h 0 0)) (C (h 0 1)) (C (h 1 0)) (C (h 1 1)) (C z)

/-- Characteristic polynomial of `u21EmbedU3 E (h, z)` factors as `h.charpoly * (X - C z)`. -/
theorem charpoly_u21EmbedU3 (E : Type*) [CommRing E] [StarRing E]
    (h : quasiSplitU2 E) (z : unitary E) :
    (u21EmbedU3 E (h, z)).1.val.charpoly = h.1.val.charpoly * (X - C (z : E)) := by
  change (endoscopicEmbedHat E (h.1, unitaryToUnits z) : Matrix (Fin 3) (Fin 3) E).charpoly =
    h.1.val.charpoly * (X - C (z : E))
  rw [endoscopicEmbedHat_val, coe_unitaryToUnits]
  exact charpoly_endoscopicEmbedMat h.1.val (z : E)

/-! ### 2. Unitary Conjugate-Reciprocal Characteristic Polynomial Identities -/

/-- For any $g \in \mathrm{U}(J)$ with $J \in \mathrm{GL}_n(E)$,
$g^{\mathrm{H}} = J^{-1} g^{-1} J$. -/
theorem conjTranspose_eq_inv_conj_of_mem_U {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] {J : GL n E}
    (g : UnitarySimilitude.U (J : Matrix n n E)) :
    g.1.valᴴ = (↑J⁻¹ : Matrix n n E) * (↑g.1⁻¹ : Matrix n n E) * J.val := by
  have hg : g.1.val * J.val * g.1.valᴴ = J.val := UnitarySimilitude.mem_U_iff.mp g.2
  calc
    g.1.valᴴ = (↑J⁻¹ : Matrix n n E) * (J.val * g.1.valᴴ) := by
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    _ = (↑J⁻¹ : Matrix n n E) * ((↑g.1⁻¹ : Matrix n n E) * (g.1.val * J.val * g.1.valᴴ)) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (↑g.1⁻¹ : Matrix n n E) g.1.val,
        Units.inv_mul, Matrix.one_mul]
    _ = (↑J⁻¹ : Matrix n n E) * (↑g.1⁻¹ : Matrix n n E) * J.val := by
      rw [hg, Matrix.mul_assoc]

/-- For $g \in \mathrm{U}(J)$ with $J \in \mathrm{GL}_n(E)$, the characteristic polynomial of
$g^{\mathrm{H}}$ equals that of $g^{-1}$. -/
theorem charpoly_conjTranspose_of_mem_U {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] {J : GL n E}
    (g : UnitarySimilitude.U (J : Matrix n n E)) :
    g.1.valᴴ.charpoly = (↑g.1⁻¹ : Matrix n n E).charpoly := by
  rw [conjTranspose_eq_inv_conj_of_mem_U g, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Units.mul_inv, Matrix.one_mul]

/-- For $g \in \mathrm{U}(J)$ with $J \in \mathrm{GL}_n(E)$,
$\det(g) \cdot \mathrm{star}(\det(g)) = 1$. -/
theorem det_mul_star_det_eq_one_of_mem_U {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] {J : GL n E}
    (g : UnitarySimilitude.U (J : Matrix n n E)) :
    g.1.val.det * star g.1.val.det = 1 := by
  have hg : g.1.val * J.val * g.1.valᴴ = J.val := UnitarySimilitude.mem_U_iff.mp g.2
  have hdet := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at hdet
  have hJ : IsUnit J.val.det := (Matrix.GeneralLinearGroup.det J).isUnit
  have hmul : (g.1.val.det * star g.1.val.det) * J.val.det = 1 * J.val.det := by
    calc
      (g.1.val.det * star g.1.val.det) * J.val.det
          = g.1.val.det * J.val.det * star g.1.val.det := by ring
      _ = J.val.det := hdet
      _ = 1 * J.val.det := (one_mul _).symm
  exact hJ.mul_right_cancel hmul

/-- For $g \in \mathrm{U}(J)$ with $J \in \mathrm{GL}_n(E)$,
$\mathrm{star}(\det g) = (\det g)^{-1}$. -/
theorem star_det_eq_inv_det_of_mem_U {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] {J : GL n E}
    (g : UnitarySimilitude.U (J : Matrix n n E)) :
    star g.1.val.det = (↑(Matrix.GeneralLinearGroup.det g.1)⁻¹ : E) := by
  have h1 : g.1.val.det * star g.1.val.det = 1 := det_mul_star_det_eq_one_of_mem_U g
  have h2 : (↑(Matrix.GeneralLinearGroup.det g.1)⁻¹ : E) * g.1.val.det = 1 :=
    Units.inv_mul (Matrix.GeneralLinearGroup.det g.1)
  calc
    star g.1.val.det = 1 * star g.1.val.det := (one_mul _).symm
    _ = ((↑(Matrix.GeneralLinearGroup.det g.1)⁻¹ : E) * g.1.val.det) * star g.1.val.det := by
      rw [h2]
    _ = (↑(Matrix.GeneralLinearGroup.det g.1)⁻¹ : E) * (g.1.val.det * star g.1.val.det) := by
      rw [mul_assoc]
    _ = (↑(Matrix.GeneralLinearGroup.det g.1)⁻¹ : E) := by rw [h1, mul_one]

private lemma det2_poly_identity {S : Type*} [CommRing S] (x a b c d : S) :
    (x - a) * (x - d) - -b * -c = x ^ 2 - (a + d) * x + (a * d - b * c) := by
  ring

/-- Explicit characteristic polynomial of any $2 \times 2$ matrix:
$\chi_A(X) = X^2 - (\mathrm{tr}\, A) X + \det A$. -/
theorem charpoly_fin_two_eq {E : Type*} [CommRing E] (A : Matrix (Fin 2) (Fin 2) E) :
    A.charpoly = X ^ 2 - C (Matrix.trace A) * X + C A.det := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte,
    zero_sub, map_add, map_sub, map_mul]
  exact det2_poly_identity X (C (A 0 0)) (C (A 0 1)) (C (A 1 0)) (C (A 1 1))

/-- Characteristic polynomial of any $h \in \mathrm{U}(J_2)$ in rank $2$. -/
theorem charpoly_of_mem_U_fin_two {E : Type*} [CommRing E] [StarRing E]
    {J₂ : GL (Fin 2) E} (h : UnitarySimilitude.U (J₂ : Matrix (Fin 2) (Fin 2) E)) :
    h.1.val.charpoly = X ^ 2 - C (Matrix.trace h.1.val) * X + C h.1.val.det :=
  charpoly_fin_two_eq h.1.val

private lemma trace_inv_eq_det_inv_mul_trace_fin_two {E : Type*} [CommRing E]
    (h : GL (Fin 2) E) :
    Matrix.trace (↑h⁻¹ : Matrix (Fin 2) (Fin 2) E) =
      (↑(Matrix.GeneralLinearGroup.det h)⁻¹ : E) * Matrix.trace h.val := by
  have hadj : h.val * Matrix.adjugate h.val = h.val.det • (1 : Matrix (Fin 2) (Fin 2) E) :=
    Matrix.mul_adjugate h.val
  have hinv_eq : Matrix.adjugate h.val = h.val.det • (↑h⁻¹ : Matrix (Fin 2) (Fin 2) E) := by
    calc
      Matrix.adjugate h.val = ((↑h⁻¹ : Matrix (Fin 2) (Fin 2) E) * h.val) *
          Matrix.adjugate h.val := by rw [Units.inv_mul, Matrix.one_mul]
      _ = (↑h⁻¹ : Matrix (Fin 2) (Fin 2) E) * (h.val * Matrix.adjugate h.val) := by
        rw [Matrix.mul_assoc]
      _ = h.val.det • (↑h⁻¹ : Matrix (Fin 2) (Fin 2) E) := by
        rw [hadj, Matrix.mul_smul, Matrix.mul_one]
  have htr_adj : Matrix.trace (Matrix.adjugate h.val) = Matrix.trace h.val := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.adjugate_fin_two]
    simp [add_comm]
  have htr_eq : Matrix.trace h.val =
      h.val.det * Matrix.trace (↑h⁻¹ : Matrix (Fin 2) (Fin 2) E) := by
    rw [← htr_adj, hinv_eq, Matrix.trace_smul, smul_eq_mul]
  have hd : (↑(Matrix.GeneralLinearGroup.det h)⁻¹ : E) * h.val.det = 1 :=
    Units.inv_mul (Matrix.GeneralLinearGroup.det h)
  calc
    Matrix.trace (↑h⁻¹ : Matrix (Fin 2) (Fin 2) E)
        = ((↑(Matrix.GeneralLinearGroup.det h)⁻¹ : E) * h.val.det) *
            Matrix.trace (↑h⁻¹ : Matrix (Fin 2) (Fin 2) E) := by rw [hd, one_mul]
    _ = (↑(Matrix.GeneralLinearGroup.det h)⁻¹ : E) *
          (h.val.det * Matrix.trace (↑h⁻¹ : Matrix (Fin 2) (Fin 2) E)) := by rw [mul_assoc]
    _ = (↑(Matrix.GeneralLinearGroup.det h)⁻¹ : E) * Matrix.trace h.val := by rw [← htr_eq]

/-- Conjugate-reciprocity of the trace for $h \in \mathrm{U}(J_2)$:
$\mathrm{tr}(h) = \det(h) \cdot \mathrm{star}(\mathrm{tr}(h))$. -/
theorem trace_eq_det_mul_star_trace_of_mem_U_fin_two {E : Type*} [CommRing E] [StarRing E]
    {J₂ : GL (Fin 2) E} (h : UnitarySimilitude.U (J₂ : Matrix (Fin 2) (Fin 2) E)) :
    Matrix.trace h.1.val = h.1.val.det * star (Matrix.trace h.1.val) := by
  have hcp := charpoly_conjTranspose_of_mem_U h
  rw [charpoly_fin_two_eq, charpoly_fin_two_eq] at hcp
  have hc1 := congrArg (fun p : E[X] => p.coeff 1) hcp
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_one, Polynomial.coeff_X_pow, Polynomial.coeff_C, mul_one,
    Nat.reduceEqDiff, ↓reduceIte, zero_sub, add_zero, neg_inj] at hc1
  have htrH : Matrix.trace h.1.valᴴ = star (Matrix.trace h.1.val) := by
    rw [Matrix.trace_conjTranspose]
  rw [htrH, trace_inv_eq_det_inv_mul_trace_fin_two h.1] at hc1
  have hd : h.1.val.det * (↑(Matrix.GeneralLinearGroup.det h.1)⁻¹ : E) = 1 :=
    Units.mul_inv (Matrix.GeneralLinearGroup.det h.1)
  calc
    Matrix.trace h.1.val = (h.1.val.det * (↑(Matrix.GeneralLinearGroup.det h.1)⁻¹ : E)) *
        Matrix.trace h.1.val := by rw [hd, one_mul]
    _ = h.1.val.det * ((↑(Matrix.GeneralLinearGroup.det h.1)⁻¹ : E) * Matrix.trace h.1.val) := by
      rw [mul_assoc]
    _ = h.1.val.det * star (Matrix.trace h.1.val) := by rw [← hc1]

private lemma det3_poly_identity {S : Type*} [CommRing S]
    (x a00 a01 a02 a10 a11 a12 a20 a21 a22 : S) :
    (x - a00) * (x - a11) * (x - a22) -
      (x - a00) * -a12 * -a21 -
      -a01 * -a10 * (x - a22) +
      -a01 * -a12 * -a20 +
      -a02 * -a10 * -a21 -
      -a02 * (x - a11) * -a20 =
    x ^ 3 - (a00 + a11 + a22) * x ^ 2 +
      ((a00 * a11 - a01 * a10) + (a00 * a22 - a02 * a20) + (a11 * a22 - a12 * a21)) * x -
      (a00 * a11 * a22 - a00 * a12 * a21 - a01 * a10 * a22 +
        a01 * a12 * a20 + a02 * a10 * a21 - a02 * a11 * a20) := by
  ring

private lemma charpoly_fin_three_expand {E : Type*} [CommRing E] (A : Matrix (Fin 3) (Fin 3) E) :
    A.charpoly =
      X ^ 3 - C (Matrix.trace A) * X ^ 2 +
        C ((A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
          (A 1 1 * A 2 2 - A 1 2 * A 2 1)) * X -
        C A.det := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.trace_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte,
    zero_sub, map_add, map_sub, map_mul]
  exact det3_poly_identity X (C (A 0 0)) (C (A 0 1)) (C (A 0 2)) (C (A 1 0)) (C (A 1 1))
    (C (A 1 2)) (C (A 2 0)) (C (A 2 1)) (C (A 2 2))

/-- Explicit characteristic polynomial of any $3 \times 3$ matrix:
$\chi_A(X) = X^3 - (\mathrm{tr}\, A) X^2 + (\chi_A)_1 X - \det A$. -/
theorem charpoly_fin_three_eq {E : Type*} [CommRing E] (A : Matrix (Fin 3) (Fin 3) E) :
    A.charpoly = X ^ 3 - C (Matrix.trace A) * X ^ 2 +
      C (A.charpoly.coeff 1) * X - C A.det := by
  have h1 : A.charpoly.coeff 1 =
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
        (A 1 1 * A 2 2 - A 1 2 * A 2 1) := by
    rw [charpoly_fin_three_expand]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_C]
  rw [h1]
  exact charpoly_fin_three_expand A

/-- Characteristic polynomial of any $g \in \mathrm{U}(J_3)$ in rank $3$. -/
theorem charpoly_of_mem_U_fin_three {E : Type*} [CommRing E] [StarRing E]
    {J₃ : GL (Fin 3) E} (g : UnitarySimilitude.U (J₃ : Matrix (Fin 3) (Fin 3) E)) :
    g.1.val.charpoly = X ^ 3 - C (Matrix.trace g.1.val) * X ^ 2 +
      C (g.1.val.charpoly.coeff 1) * X - C g.1.val.det :=
  charpoly_fin_three_eq g.1.val

private lemma charpoly_coeff_one_eq_trace_adjugate_fin_three {E : Type*} [CommRing E]
    (A : Matrix (Fin 3) (Fin 3) E) :
    A.charpoly.coeff 1 = Matrix.trace (Matrix.adjugate A) := by
  have h1 : A.charpoly.coeff 1 =
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
        (A 1 1 * A 2 2 - A 1 2 * A 2 1) := by
    rw [charpoly_fin_three_expand]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_C]
  rw [h1, Matrix.trace_fin_three, Matrix.adjugate_fin_three]
  simp only [of_apply, cons_val_zero, cons_val_one, cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.isValue]
  ring

/-- Conjugate-reciprocity of the linear coefficient for $g \in \mathrm{U}(J_3)$:
$(\chi_g)_1 = \det(g) \cdot \mathrm{star}(\mathrm{tr}(g))$. -/
theorem charpoly_coeff_one_of_mem_U_fin_three {E : Type*} [CommRing E] [StarRing E]
    {J₃ : GL (Fin 3) E} (g : UnitarySimilitude.U (J₃ : Matrix (Fin 3) (Fin 3) E)) :
    g.1.val.charpoly.coeff 1 = g.1.val.det * star (Matrix.trace g.1.val) := by
  have hcp := charpoly_conjTranspose_of_mem_U g
  rw [charpoly_fin_three_eq g.1.valᴴ,
    charpoly_fin_three_eq (↑g.1⁻¹ : Matrix (Fin 3) (Fin 3) E)] at hcp
  have hc2 := congrArg (fun p : E[X] => p.coeff 2) hcp
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, mul_one, mul_zero,
    Nat.reduceEqDiff, ↓reduceIte, zero_sub, add_zero, sub_zero, neg_inj] at hc2
  have htr_inv : Matrix.trace (↑g.1⁻¹ : Matrix (Fin 3) (Fin 3) E) = star (Matrix.trace g.1.val) :=
    by rw [← hc2, Matrix.trace_conjTranspose]
  have hadj : Matrix.adjugate g.1.val = g.1.val.det • (↑g.1⁻¹ : Matrix (Fin 3) (Fin 3) E) := by
    calc
      Matrix.adjugate g.1.val = ((↑g.1⁻¹ : Matrix (Fin 3) (Fin 3) E) * g.1.val) *
          Matrix.adjugate g.1.val := by rw [Units.inv_mul, Matrix.one_mul]
      _ = (↑g.1⁻¹ : Matrix (Fin 3) (Fin 3) E) * (g.1.val * Matrix.adjugate g.1.val) := by
        rw [Matrix.mul_assoc]
      _ = g.1.val.det • (↑g.1⁻¹ : Matrix (Fin 3) (Fin 3) E) := by
        rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  rw [charpoly_coeff_one_eq_trace_adjugate_fin_three, hadj, Matrix.trace_smul, smul_eq_mul,
    htr_inv]

/-! ### 3. Kottwitz--Rogawski Galois--Hermitian Involution $\tau_J$, Twisted Conjugacy, and Norm -/

/-- Conjugate-transpose inverse automorphism $x \mapsto (x^{\mathrm{H}})^{-1}$ on
$\mathrm{GL}_n(E)$. -/
def glConjTransposeInv (E : Type*) [CommRing E] [StarRing E]
    (n : Type*) [Fintype n] [DecidableEq n] : GL n E ≃* GL n E where
  toFun x :=
    ⟨(↑x⁻¹ : Matrix n n E)ᴴ, (x : Matrix n n E)ᴴ,
      by rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one],
      by rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]⟩
  invFun x :=
    ⟨(↑x⁻¹ : Matrix n n E)ᴴ, (x : Matrix n n E)ᴴ,
      by rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one],
      by rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]⟩
  left_inv x := by
    apply Units.ext
    change ((x : Matrix n n E)ᴴ)ᴴ = (x : Matrix n n E)
    exact Matrix.conjTranspose_conjTranspose _
  right_inv x := by
    apply Units.ext
    change ((x : Matrix n n E)ᴴ)ᴴ = (x : Matrix n n E)
    exact Matrix.conjTranspose_conjTranspose _
  map_mul' x y := by
    apply Units.ext
    change (↑(x * y)⁻¹ : Matrix n n E)ᴴ = (↑x⁻¹ : Matrix n n E)ᴴ * (↑y⁻¹ : Matrix n n E)ᴴ
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.conjTranspose_mul]

/-- Matrix value of `glConjTransposeInv E n x`. -/
theorem glConjTransposeInv_val (E : Type*) [CommRing E] [StarRing E]
    (n : Type*) [Fintype n] [DecidableEq n] (x : GL n E) :
    (glConjTransposeInv E n x : Matrix n n E) = (↑x⁻¹ : Matrix n n E)ᴴ := by
  rfl

/-- `glConjTransposeInv E n` is involutive. -/
theorem glConjTransposeInv_involutive (E : Type*) [CommRing E] [StarRing E]
    (n : Type*) [Fintype n] [DecidableEq n] :
    Function.Involutive (glConjTransposeInv E n) := fun x =>
  (glConjTransposeInv E n).left_inv x

/-- Kottwitz--Rogawski Galois--Hermitian automorphism
$\tau_J(x) = J (x^{\mathrm{H}})^{-1} J^{-1}$ on $\mathrm{GL}_n(E)$. -/
def krInvolution {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] (J : GL n E) : GL n E ≃* GL n E :=
  (glConjTransposeInv E n).trans (MulAut.conj J)

/-- Evaluation formula for `krInvolution J`. -/
theorem krInvolution_apply {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] (J : GL n E) (x : GL n E) :
    krInvolution J x = J * glConjTransposeInv E n x * J⁻¹ := by
  rfl

/-- Underlying matrix of `krInvolution J x`. -/
theorem krInvolution_val {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] (J : GL n E) (x : GL n E) :
    (krInvolution J x : Matrix n n E) =
      J.val * (↑x⁻¹ : Matrix n n E)ᴴ * (↑J⁻¹ : Matrix n n E) := by
  rfl

/-- Whenever $J^{\mathrm{H}} = c \cdot J$ for some unit $c \in E^\times$ (covering Hermitian
$J^{\mathrm{H}} = J$ and skew-Hermitian $J^{\mathrm{H}} = -J$ forms), $\tau_J$ is an
involution. -/
theorem krInvolution_involutive_of_conjTranspose_smul {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] {J : GL n E}
    (hJ : ∃ c : Eˣ, J.valᴴ = (c : E) • J.val) :
    Function.Involutive (krInvolution J) := by
  rcases hJ with ⟨c, hc⟩
  have hJinv : (↑J⁻¹ : Matrix n n E)ᴴ = (↑c⁻¹ : E) • (↑J⁻¹ : Matrix n n E) := by
    have hmul : (↑J⁻¹ : Matrix n n E)ᴴ * J.valᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
    rw [hc, Matrix.mul_smul] at hmul
    calc
      (↑J⁻¹ : Matrix n n E)ᴴ
          = ((↑c⁻¹ : E) * (c : E)) • ((↑J⁻¹ : Matrix n n E)ᴴ * (J.val * (↑J⁻¹ : Matrix n n E))) :=
        by rw [Units.inv_mul, Units.mul_inv, Matrix.mul_one, one_smul]
      _ = (↑c⁻¹ : E) • (((c : E) • ((↑J⁻¹ : Matrix n n E)ᴴ * J.val)) * (↑J⁻¹ : Matrix n n E)) := by
        rw [← Matrix.mul_assoc, Matrix.smul_mul, smul_smul]
      _ = (↑c⁻¹ : E) • (↑J⁻¹ : Matrix n n E) := by rw [hmul, Matrix.one_mul]
  intro x
  apply Units.ext
  have hinv : (krInvolution J x)⁻¹ = J * (glConjTransposeInv E n x)⁻¹ * J⁻¹ := by
    rw [krInvolution_apply]
    simp [mul_assoc]
  have hgx : (↑(glConjTransposeInv E n x)⁻¹ : Matrix n n E)ᴴ = x.val := by
    change (x.valᴴ)ᴴ = x.val
    exact Matrix.conjTranspose_conjTranspose _
  rw [krInvolution_val, hinv, Units.val_mul, Units.val_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hJinv, hc, hgx]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  have hc1 : (c : E) * (↑c⁻¹ : E) = 1 := Units.mul_inv c
  have hJJ : J.val * (↑J⁻¹ : Matrix n n E) = 1 := Units.mul_inv J
  rw [hc1, one_smul, ← Matrix.mul_assoc J.val (↑J⁻¹ : Matrix n n E), hJJ, Matrix.one_mul,
    Matrix.mul_one]

/-- Fixed points of $\tau_J$ in $\mathrm{GL}_n(E)$ are precisely the unitary group
$\mathrm{U}(J)$. -/
theorem krInvolution_eq_self_iff_mem_U {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] (J : GL n E) (x : GL n E) :
    krInvolution J x = x ↔ x ∈ UnitarySimilitude.U (J : Matrix n n E) := by
  rw [UnitarySimilitude.mem_U_iff]
  constructor
  · intro hx
    have hval : J.val * (↑x⁻¹ : Matrix n n E)ᴴ * (↑J⁻¹ : Matrix n n E) = x.val :=
      congrArg Units.val hx
    have h1 : x.val * J.val = J.val * (↑x⁻¹ : Matrix n n E)ᴴ := by
      calc
        x.val * J.val = (J.val * (↑x⁻¹ : Matrix n n E)ᴴ * (↑J⁻¹ : Matrix n n E)) * J.val := by
          rw [hval]
        _ = J.val * (↑x⁻¹ : Matrix n n E)ᴴ := by
          rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    calc
      x.val * J.val * x.valᴴ = J.val * ((↑x⁻¹ : Matrix n n E)ᴴ * x.valᴴ) := by
        rw [h1, Matrix.mul_assoc]
      _ = J.val := by
        rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one, Matrix.mul_one]
  · intro hx
    apply Units.ext
    rw [krInvolution_val]
    have h1 : x.val * J.val = J.val * (↑x⁻¹ : Matrix n n E)ᴴ := by
      calc
        x.val * J.val = (x.val * J.val) * (x.valᴴ * (↑x⁻¹ : Matrix n n E)ᴴ) := by
          rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one, Matrix.mul_one]
        _ = (x.val * J.val * x.valᴴ) * (↑x⁻¹ : Matrix n n E)ᴴ := by simp only [Matrix.mul_assoc]
        _ = J.val * (↑x⁻¹ : Matrix n n E)ᴴ := by rw [hx]
    calc
      J.val * (↑x⁻¹ : Matrix n n E)ᴴ * (↑J⁻¹ : Matrix n n E)
          = (x.val * J.val) * (↑J⁻¹ : Matrix n n E) := by rw [← h1]
      _ = x.val := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- $\tau_J$-twisted conjugacy relation on $\mathrm{GL}_n(E)$:
$y = h \cdot x \cdot \tau_J(h)^{-1}$ for some $h \in \mathrm{GL}_n(E)$. -/
def IsTwistedConj {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] (J : GL n E) (x y : GL n E) : Prop :=
  ∃ h : GL n E, y = h * x * (krInvolution J h)⁻¹

/-- Unfolding lemma for `IsTwistedConj`. -/
theorem isTwistedConj_iff {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] (J : GL n E) (x y : GL n E) :
    IsTwistedConj J x y ↔ ∃ h : GL n E, y = h * x * (krInvolution J h)⁻¹ :=
  Iff.rfl

/-- `IsTwistedConj J` is reflexive. -/
theorem isTwistedConj_refl {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] (J : GL n E) (x : GL n E) :
    IsTwistedConj J x x :=
  ⟨1, by simp⟩

/-- `IsTwistedConj J` is symmetric. -/
theorem isTwistedConj_symm {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] {J : GL n E} {x y : GL n E}
    (hxy : IsTwistedConj J x y) : IsTwistedConj J y x := by
  rcases hxy with ⟨h, rfl⟩
  refine ⟨h⁻¹, ?_⟩
  rw [map_inv, inv_inv]
  simp [mul_assoc]

/-- `IsTwistedConj J` is transitive. -/
theorem isTwistedConj_trans {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] {J : GL n E} {x y z : GL n E}
    (hxy : IsTwistedConj J x y) (hyz : IsTwistedConj J y z) : IsTwistedConj J x z := by
  rcases hxy with ⟨h₁, rfl⟩
  rcases hyz with ⟨h₂, rfl⟩
  refine ⟨h₂ * h₁, ?_⟩
  rw [map_mul, _root_.mul_inv_rev]
  simp [mul_assoc]

/-- `IsTwistedConj J` is an equivalence relation on $\mathrm{GL}_n(E)$. -/
theorem isTwistedConj_equivalence {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] (J : GL n E) :
    Equivalence (IsTwistedConj J) :=
  ⟨isTwistedConj_refl J, fun h => isTwistedConj_symm h, fun h₁ h₂ => isTwistedConj_trans h₁ h₂⟩

/-- Kottwitz--Rogawski norm map $N_J(x) = x \cdot \tau_J(x)$ on $\mathrm{GL}_n(E)$. -/
def krNorm {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] (J : GL n E) (x : GL n E) : GL n E :=
  x * krInvolution J x

/-- Evaluation formula for `krNorm`. -/
theorem krNorm_apply {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] (J : GL n E) (x : GL n E) :
    krNorm J x = x * krInvolution J x := by
  rfl

/-- Twisted conjugacy maps to ordinary conjugacy under `krNorm` when $\tau_J$ is involutive. -/
theorem krNorm_of_twistedConj {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] {J : GL n E}
    (hτ : Function.Involutive (krInvolution J)) {x y h : GL n E}
    (hy : y = h * x * (krInvolution J h)⁻¹) :
    krNorm J y = h * krNorm J x * h⁻¹ := by
  rw [krNorm_apply, krNorm_apply, hy, map_mul, map_mul, map_inv, hτ h]
  simp [mul_assoc]

/-- Action of $\tau_J$ on `krNorm J x`: $\tau_J(N_J(x)) = x^{-1} N_J(x) x$ when $\tau_J$ is
involutive. -/
theorem krInvolution_krNorm {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] {J : GL n E}
    (hτ : Function.Involutive (krInvolution J)) (x : GL n E) :
    krInvolution J (krNorm J x) = x⁻¹ * krNorm J x * x := by
  rw [krNorm_apply, map_mul, hτ x]
  simp

/-- On the unitary group $\mathrm{U}(J)$, the norm map is squaring: $N_J(x) = x^2$. -/
theorem krNorm_eq_sq_of_mem_U {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] {J : GL n E} {x : GL n E}
    (hx : x ∈ UnitarySimilitude.U (J : Matrix n n E)) :
    krNorm J x = x ^ 2 := by
  rw [krNorm_apply, (krInvolution_eq_self_iff_mem_U J x).mpr hx, sq]

/-- Stable-conjugacy $1$-cocycle law: if $x \in \mathrm{U}(J)$ and $h x h^{-1} \in \mathrm{U}(J)$
with $\tau_J$ involutive, then $a := h^{-1} \tau_J(h)$ commutes with $x$ and satisfies the
$1$-cocycle condition $a \cdot \tau_J(a) = 1$. -/
theorem stable_cocycle_of_conj {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [CommRing E] [StarRing E] {J : GL n E}
    (hτ : Function.Involutive (krInvolution J)) {x h : GL n E}
    (hx : x ∈ UnitarySimilitude.U (J : Matrix n n E))
    (hconj : h * x * h⁻¹ ∈ UnitarySimilitude.U (J : Matrix n n E)) :
    (h⁻¹ * krInvolution J h) * x = x * (h⁻¹ * krInvolution J h) ∧
      (h⁻¹ * krInvolution J h) * krInvolution J (h⁻¹ * krInvolution J h) = 1 := by
  have htx : krInvolution J x = x := (krInvolution_eq_self_iff_mem_U J x).mpr hx
  have htconj : krInvolution J (h * x * h⁻¹) = h * x * h⁻¹ :=
    (krInvolution_eq_self_iff_mem_U J (h * x * h⁻¹)).mpr hconj
  rw [map_mul, map_mul, map_inv, htx] at htconj
  constructor
  · calc
      (h⁻¹ * krInvolution J h) * x
          = h⁻¹ * (krInvolution J h * x * (krInvolution J h)⁻¹) * krInvolution J h := by
        simp [mul_assoc]
      _ = h⁻¹ * (h * x * h⁻¹) * krInvolution J h := by rw [htconj]
      _ = x * (h⁻¹ * krInvolution J h) := by simp [mul_assoc]
  · rw [map_mul, map_inv, hτ h]
    simp [mul_assoc]

/-! ### 4. Cross-Eigenvalue Resultant, Weyl Discriminant Factorization, and Transfer Factor -/

/-- Cross-eigenvalue resultant $R(h, z) = \det(h - z I_2)$ for $h \in M_2(E)$ and $z \in E$. -/
def crossResultant {E : Type*} [CommRing E] (h : Matrix (Fin 2) (Fin 2) E) (z : E) : E :=
  (h - z • (1 : Matrix (Fin 2) (Fin 2) E)).det

/-- Unfolding lemma for `crossResultant`. -/
theorem crossResultant_apply {E : Type*} [CommRing E] (h : Matrix (Fin 2) (Fin 2) E) (z : E) :
    crossResultant h z = (h - z • (1 : Matrix (Fin 2) (Fin 2) E)).det := by
  rfl

/-- `crossResultant h z` equals the evaluation of the characteristic polynomial of $h$ at $z$. -/
theorem crossResultant_eq_eval_charpoly {E : Type*} [CommRing E]
    (h : Matrix (Fin 2) (Fin 2) E) (z : E) :
    crossResultant h z = h.charpoly.eval z := by
  rw [crossResultant_apply, charpoly_fin_two_eq, Matrix.det_fin_two, Matrix.det_fin_two,
    Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  ring

/-- `crossResultant` is invariant under $\mathrm{GL}_2(E)$-conjugation of $h$. -/
theorem crossResultant_conj {E : Type*} [CommRing E]
    (p : GL (Fin 2) E) (h : Matrix (Fin 2) (Fin 2) E) (z : E) :
    crossResultant (p.val * h * (↑p⁻¹ : Matrix (Fin 2) (Fin 2) E)) z = crossResultant h z := by
  rw [crossResultant_apply, crossResultant_apply]
  have heq : p.val * h * (↑p⁻¹ : Matrix (Fin 2) (Fin 2) E) -
      z • (1 : Matrix (Fin 2) (Fin 2) E) =
      p.val * (h - z • (1 : Matrix (Fin 2) (Fin 2) E)) * (↑p⁻¹ : Matrix (Fin 2) (Fin 2) E) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Units.mul_inv]
  rw [heq, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Units.mul_inv,
    Matrix.det_one, one_mul]

/-- Scaling law for `crossResultant`: $R(c h, c z) = c^2 R(h, z)$. -/
theorem crossResultant_smul {E : Type*} [CommRing E]
    (c : E) (h : Matrix (Fin 2) (Fin 2) E) (z : E) :
    crossResultant (c • h) (c * z) = c ^ 2 * crossResultant h z := by
  rw [crossResultant_apply, crossResultant_apply]
  have heq : c • h - (c * z) • (1 : Matrix (Fin 2) (Fin 2) E) =
      c • (h - z • (1 : Matrix (Fin 2) (Fin 2) E)) := by
    rw [smul_sub, smul_smul]
  rw [heq, Matrix.det_smul, Fintype.card_fin]

private def antiDiag2GL (E : Type*) [CommRing E] : GL (Fin 2) E :=
  ⟨antiDiag2 E, antiDiag2 E, antiDiag2_mul_self E, antiDiag2_mul_self E⟩

/-- Conjugate-reciprocity of `crossResultant` for $(h, z) \in \mathrm{U}(2) \times \mathrm{U}(1)$:
$\mathrm{star}(R(h, z)) = (\det h)^{-1} (\mathrm{star}\, z)^2 R(h, z)$. -/
theorem star_crossResultant {E : Type*} [CommRing E] [StarRing E]
    (h : quasiSplitU2 E) (z : unitary E) :
    star (crossResultant h.1.val (z : E)) =
      (↑(Matrix.GeneralLinearGroup.det h.1)⁻¹ : E) * (star (z : E)) ^ 2 *
        crossResultant h.1.val (z : E) := by
  have hU : h.1 ∈ UnitarySimilitude.U ((antiDiag2GL E : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) :=
    h.2
  have htr : Matrix.trace h.1.val = h.1.val.det * star (Matrix.trace h.1.val) :=
    trace_eq_det_mul_star_trace_of_mem_U_fin_two ⟨h.1, hU⟩
  have hdet_star : star h.1.val.det = (↑(Matrix.GeneralLinearGroup.det h.1)⁻¹ : E) :=
    star_det_eq_inv_det_of_mem_U ⟨h.1, hU⟩
  have hd_inv : (↑(Matrix.GeneralLinearGroup.det h.1)⁻¹ : E) * h.1.val.det = 1 :=
    Units.inv_mul (Matrix.GeneralLinearGroup.det h.1)
  have htr_star : star (Matrix.trace h.1.val) =
      (↑(Matrix.GeneralLinearGroup.det h.1)⁻¹ : E) * Matrix.trace h.1.val := by
    calc
      star (Matrix.trace h.1.val)
          = ((↑(Matrix.GeneralLinearGroup.det h.1)⁻¹ : E) * h.1.val.det) *
              star (Matrix.trace h.1.val) := by rw [hd_inv, one_mul]
      _ = (↑(Matrix.GeneralLinearGroup.det h.1)⁻¹ : E) *
            (h.1.val.det * star (Matrix.trace h.1.val)) := by rw [mul_assoc]
      _ = (↑(Matrix.GeneralLinearGroup.det h.1)⁻¹ : E) * Matrix.trace h.1.val := by rw [← htr]
  have hz : star (z : E) * (z : E) = 1 := Unitary.coe_star_mul_self z
  have hR : crossResultant h.1.val (z : E) =
      (z : E) ^ 2 - Matrix.trace h.1.val * (z : E) + h.1.val.det := by
    rw [crossResultant_eq_eval_charpoly, charpoly_fin_two_eq]
    simp
  rw [hR, star_add, star_sub, star_pow, star_mul, htr_star, hdet_star]
  calc
    star (z : E) ^ 2 - star (z : E) * ((↑(Matrix.GeneralLinearGroup.det h.1)⁻¹ : E) *
        Matrix.trace h.1.val) + (↑(Matrix.GeneralLinearGroup.det h.1)⁻¹ : E)
        = (↑(Matrix.GeneralLinearGroup.det h.1)⁻¹ : E) * (star (z : E) * (z : E)) ^ 2 -
            (↑(Matrix.GeneralLinearGroup.det h.1)⁻¹ : E) * (star (z : E) * (z : E)) *
              star (z : E) * Matrix.trace h.1.val +
            ((↑(Matrix.GeneralLinearGroup.det h.1)⁻¹ : E) * h.1.val.det) * star (z : E) ^ 2 := by
      rw [hz, hd_inv]
      ring
    _ = (↑(Matrix.GeneralLinearGroup.det h.1)⁻¹ : E) * star (z : E) ^ 2 *
          ((z : E) ^ 2 - Matrix.trace h.1.val * (z : E) + h.1.val.det) := by ring

/-- Algebraic norm formula for `crossResultant`:
$R(h, z) \cdot \mathrm{star}(R(h, z)) = (\det h)^{-1} (\mathrm{star}\, z)^2 R(h, z)^2$. -/
theorem norm_crossResultant_eq {E : Type*} [CommRing E] [StarRing E]
    (h : quasiSplitU2 E) (z : unitary E) :
    crossResultant h.1.val (z : E) * star (crossResultant h.1.val (z : E)) =
      (↑(Matrix.GeneralLinearGroup.det h.1)⁻¹ : E) * (star (z : E)) ^ 2 *
        crossResultant h.1.val (z : E) ^ 2 := by
  rw [star_crossResultant]
  ring

/-- Polynomial discriminant $(\mathrm{tr}\, h)^2 - 4 \det h$ of a $2 \times 2$ matrix. -/
def discr2 {E : Type*} [CommRing E] (h : Matrix (Fin 2) (Fin 2) E) : E :=
  (Matrix.trace h) ^ 2 - 4 * h.det

/-- Unfolding lemma for `discr2`. -/
theorem discr2_apply {E : Type*} [CommRing E] (h : Matrix (Fin 2) (Fin 2) E) :
    discr2 h = (Matrix.trace h) ^ 2 - 4 * h.det := by
  rfl

/-- Polynomial discriminant of the cubic characteristic polynomial of a $3 \times 3$ matrix:
$a^2 b^2 - 4 b^3 - 4 a^3 c + 18 a b c - 27 c^2$ where $a = \mathrm{tr}\, g$,
$b = (\chi_g)_1$, $c = \det g$. -/
def discr3 {E : Type*} [CommRing E] (g : Matrix (Fin 3) (Fin 3) E) : E :=
  let a := Matrix.trace g
  let b := g.charpoly.coeff 1
  let c := g.det
  a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2

/-- Unfolding lemma for `discr3`. -/
theorem discr3_apply {E : Type*} [CommRing E] (g : Matrix (Fin 3) (Fin 3) E) :
    discr3 g = (Matrix.trace g) ^ 2 * (g.charpoly.coeff 1) ^ 2 - 4 * (g.charpoly.coeff 1) ^ 3 -
      4 * (Matrix.trace g) ^ 3 * g.det +
      18 * Matrix.trace g * g.charpoly.coeff 1 * g.det - 27 * g.det ^ 2 := by
  rfl

private lemma poly_embed_expand {S : Type*} [CommRing S] (x t d z : S) :
    (x ^ 2 - t * x + d) * (x - z) =
      x ^ 3 - (t + z) * x ^ 2 + (d + t * z) * x - d * z := by
  ring

private lemma discr3_factor_identity {S : Type*} [CommRing S] (t d z : S) :
    (t + z) ^ 2 * (d + t * z) ^ 2 - 4 * (d + t * z) ^ 3 -
      4 * (t + z) ^ 3 * (d * z) + 18 * (t + z) * (d + t * z) * (d * z) -
      27 * (d * z) ^ 2 =
    (t ^ 2 - 4 * d) * (z ^ 2 - t * z + d) ^ 2 := by
  ring

/-- Exact polynomial discriminant factorization for an embedded $2 \times 2$ block and scalar:
$\mathrm{discr}_3(\iota(h, z)) = \mathrm{discr}_2(h) \cdot R(h, z)^2$. -/
theorem discr3_endoscopicEmbedMat {E : Type*} [CommRing E]
    (h : Matrix (Fin 2) (Fin 2) E) (z : E) :
    discr3 (!![h 0 0, 0, h 0 1; 0, z, 0; h 1 0, 0, h 1 1] : Matrix (Fin 3) (Fin 3) E) =
      discr2 h * crossResultant h z ^ 2 := by
  let M : Matrix (Fin 3) (Fin 3) E := !![h 0 0, 0, h 0 1; 0, z, 0; h 1 0, 0, h 1 1]
  have htr : Matrix.trace M = Matrix.trace h + z := by
    simp [M, Matrix.trace_fin_three, Matrix.trace_fin_two]
    ring
  have hdet : M.det = h.det * z := by
    rw [Matrix.det_fin_three, Matrix.det_fin_two]
    simp only [M, of_apply, cons_val_zero, cons_val_one, cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue]
    ring
  have hc1 : M.charpoly.coeff 1 = h.det + Matrix.trace h * z := by
    have hcp : M.charpoly = h.charpoly * (X - C z) := charpoly_endoscopicEmbedMat h z
    rw [hcp, charpoly_fin_two_eq]
    have hexp : (X ^ 2 - C (Matrix.trace h) * X + C h.det) * (X - C z) =
        X ^ 3 - C (Matrix.trace h + z) * X ^ 2 + C (h.det + Matrix.trace h * z) * X -
          C (h.det * z) := by
      simp only [map_add, map_mul]
      exact poly_embed_expand X (C (Matrix.trace h)) (C h.det) (C z)
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow,
      Polynomial.coeff_C]
    simp
  have hR : crossResultant h z = z ^ 2 - Matrix.trace h * z + h.det := by
    rw [crossResultant_eq_eval_charpoly, charpoly_fin_two_eq]
    simp
  change discr3 M = discr2 h * crossResultant h z ^ 2
  rw [discr3_apply, discr2_apply, htr, hdet, hc1, hR]
  exact discr3_factor_identity (Matrix.trace h) h.det z

/-- Harish-Chandra Weyl discriminant $D_{\mathrm{U}(3)}(g) = -(\det g)^{-2} \mathrm{discr}_3(g)$
on $\mathrm{GL}_3(E)$. -/
def weylDiscU3 {E : Type*} [CommRing E] (g : GL (Fin 3) E) : E :=
  -((↑(Matrix.GeneralLinearGroup.det g)⁻¹ : E) ^ 2 * discr3 g.val)

/-- Unfolding lemma for `weylDiscU3`. -/
theorem weylDiscU3_apply {E : Type*} [CommRing E] (g : GL (Fin 3) E) :
    weylDiscU3 g = -((↑(Matrix.GeneralLinearGroup.det g)⁻¹ : E) ^ 2 * discr3 g.val) := by
  rfl

/-- Harish-Chandra Weyl discriminant
$D_{\mathrm{U}(2) \times \mathrm{U}(1)}(h, z) = -(\det h)^{-1} \mathrm{discr}_2(h)$
on $\mathrm{GL}_2(E) \times E^\times$. -/
def weylDiscU21 {E : Type*} [CommRing E] (h : GL (Fin 2) E) (_z : Eˣ) : E :=
  -((↑(Matrix.GeneralLinearGroup.det h)⁻¹ : E) * discr2 h.val)

/-- Unfolding lemma for `weylDiscU21`. -/
theorem weylDiscU21_apply {E : Type*} [CommRing E] (h : GL (Fin 2) E) (z : Eˣ) :
    weylDiscU21 h z = -((↑(Matrix.GeneralLinearGroup.det h)⁻¹ : E) * discr2 h.val) := by
  rfl

/-- Exact Weyl discriminant factorization for $(h, z) \in \mathrm{U}(2) \times \mathrm{U}(1)$:
$D_{\mathrm{U}(3)}(\iota(h, z)) = D_{\mathrm{U}(2) \times \mathrm{U}(1)}(h, z) \cdot
R(h, z)\,\mathrm{star}(R(h, z))$. -/
theorem weylDiscU3_u21EmbedU3 {E : Type*} [CommRing E] [StarRing E]
    (h : quasiSplitU2 E) (z : unitary E) :
    weylDiscU3 (u21EmbedU3 E (h, z)).1 =
      weylDiscU21 h.1 (unitaryToUnits z) *
        (crossResultant h.1.val (z : E) * star (crossResultant h.1.val (z : E))) := by
  rw [weylDiscU3_apply, weylDiscU21_apply, u21EmbedU3_det, norm_crossResultant_eq]
  have hmat : ((u21EmbedU3 E (h, z)).1 : Matrix (Fin 3) (Fin 3) E) =
      !![h.1.val 0 0, 0, h.1.val 0 1; 0, (z : E), 0; h.1.val 1 0, 0, h.1.val 1 1] := by
    rw [u21EmbedU3_val, endoscopicEmbedHat_val, coe_unitaryToUnits]
  rw [hmat, discr3_endoscopicEmbedMat]
  have hinv : (↑(Matrix.GeneralLinearGroup.det h.1 * unitaryToUnits z)⁻¹ : E) =
      (↑(Matrix.GeneralLinearGroup.det h.1)⁻¹ : E) * star (z : E) := by
    rw [_root_.mul_inv_rev, Units.val_mul, coe_unitaryToUnits_inv, mul_comm]
  rw [hinv]
  ring

/-- Central unitary scalar embedding $\mathrm{U}(1) \hookrightarrow \mathrm{U}(2)$ sending
$c \mapsto c I_2$. -/
def centralUnitaryU2 {E : Type*} [CommRing E] [StarRing E] : unitary E →* quasiSplitU2 E where
  toFun c := ⟨scalarGL2 (unitaryToUnits c), by
    rw [UnitarySimilitude.mem_U_iff, scalarGL2_val, coe_unitaryToUnits]
    have hc : (c : E) * star (c : E) = 1 := Unitary.coe_mul_star_self c
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, mul_comm, hc, one_smul]⟩
  map_one' := Subtype.ext (by simp [map_one])
  map_mul' a b := Subtype.ext (by simp [map_mul])

/-- Underlying $\mathrm{GL}_2(E)$ element of `centralUnitaryU2 c`. -/
theorem centralUnitaryU2_val {E : Type*} [CommRing E] [StarRing E] (c : unitary E) :
    (centralUnitaryU2 c).1 = scalarGL2 (unitaryToUnits c) := by
  rfl

/-- Relative $(G, H)$-regularity predicate for $(h, z) \in \mathrm{U}(2) \times \mathrm{U}(1)$:
the cross-eigenvalue resultant $R(h, z) = \det(h - z I_2)$ is a unit in $E$. -/
def IsRegularU21 {E : Type*} [CommRing E] [StarRing E]
    (h : quasiSplitU2 E) (z : unitary E) : Prop :=
  IsUnit (crossResultant h.1.val (z : E))

/-- Unfolding lemma for `IsRegularU21`. -/
theorem isRegularU21_iff {E : Type*} [CommRing E] [StarRing E]
    (h : quasiSplitU2 E) (z : unitary E) :
    IsRegularU21 h z ↔ IsUnit (crossResultant h.1.val (z : E)) :=
  Iff.rfl

/-- Over a field $E$, relative regularity is equivalent to nonvanishing of $R(h, z)$. -/
theorem isRegularU21_iff_ne_zero {E : Type*} [Field E] [StarRing E]
    (h : quasiSplitU2 E) (z : unitary E) :
    IsRegularU21 h z ↔ crossResultant h.1.val (z : E) ≠ 0 :=
  isUnit_iff_ne_zero

/-- Algebraic Rogawski transfer factor $\Delta_\mu(h, z)$ attached to a character
$\mu : E^\times \to C^\times$: evaluates to $\mu(R(h, z))$ on regular elements and $0$
otherwise. -/
def rogawskiTransferFactor {E C : Type*} [CommRing E] [StarRing E] [CommRing C]
    (μ : Eˣ →* Cˣ) (h : quasiSplitU2 E) (z : unitary E) : C :=
  @dite C (IsRegularU21 h z) (Classical.propDecidable _)
    (fun hreg => (μ ((isRegularU21_iff h z).mp hreg).unit : C))
    (fun _ => 0)

/-- Evaluation of `rogawskiTransferFactor` on a regular pair $(h, z)$. -/
theorem rogawskiTransferFactor_of_isRegular {E C : Type*} [CommRing E] [StarRing E] [CommRing C]
    (μ : Eˣ →* Cˣ) {h : quasiSplitU2 E} {z : unitary E} (hreg : IsRegularU21 h z) :
    rogawskiTransferFactor μ h z = (μ ((isRegularU21_iff h z).mp hreg).unit : C) := by
  simp only [rogawskiTransferFactor, hreg, ↓reduceDIte]

/-- Evaluation of `rogawskiTransferFactor` on a singular pair $(h, z)$. -/
theorem rogawskiTransferFactor_of_not_isRegular {E C : Type*} [CommRing E] [StarRing E]
    [CommRing C] (μ : Eˣ →* Cˣ) {h : quasiSplitU2 E} {z : unitary E}
    (hreg : ¬ IsRegularU21 h z) :
    rogawskiTransferFactor μ h z = 0 := by
  simp only [rogawskiTransferFactor, hreg, ↓reduceDIte]

/-- Over a nontrivial coefficient ring $C$, `rogawskiTransferFactor μ h z ≠ 0` if and only if
$(h, z)$ is regular. -/
theorem rogawskiTransferFactor_ne_zero_iff {E C : Type*} [CommRing E] [StarRing E]
    [CommRing C] [Nontrivial C] (μ : Eˣ →* Cˣ) (h : quasiSplitU2 E) (z : unitary E) :
    rogawskiTransferFactor μ h z ≠ 0 ↔ IsRegularU21 h z := by
  constructor
  · intro hne
    by_contra hreg
    exact hne (rogawskiTransferFactor_of_not_isRegular μ hreg)
  · intro hreg
    rw [rogawskiTransferFactor_of_isRegular μ hreg]
    exact Units.ne_zero _

/-- `rogawskiTransferFactor` is invariant under `quasiSplitU2 E`-conjugation of $h$. -/
theorem rogawskiTransferFactor_conj {E C : Type*} [CommRing E] [StarRing E] [CommRing C]
    (μ : Eˣ →* Cˣ) (p h : quasiSplitU2 E) (z : unitary E) :
    rogawskiTransferFactor μ (p * h * p⁻¹) z = rogawskiTransferFactor μ h z := by
  have hcr : crossResultant (p * h * p⁻¹).1.val (z : E) = crossResultant h.1.val (z : E) := by
    change crossResultant (p.1.val * h.1.val * (↑p.1⁻¹ : Matrix (Fin 2) (Fin 2) E)) (z : E) = _
    exact crossResultant_conj p.1 h.1.val (z : E)
  by_cases hreg : IsRegularU21 h z
  · have hreg' : IsRegularU21 (p * h * p⁻¹) z := by
      rw [isRegularU21_iff, hcr]
      exact hreg
    rw [rogawskiTransferFactor_of_isRegular μ hreg', rogawskiTransferFactor_of_isRegular μ hreg]
    congr 2
    apply Units.ext
    rw [IsUnit.unit_spec, IsUnit.unit_spec, hcr]
  · have hreg' : ¬ IsRegularU21 (p * h * p⁻¹) z := by
      rw [isRegularU21_iff, hcr]
      exact hreg
    rw [rogawskiTransferFactor_of_not_isRegular μ hreg',
      rogawskiTransferFactor_of_not_isRegular μ hreg]

/-- Central unitary scaling law for `rogawskiTransferFactor`:
$\Delta_\mu(c h, c z) = \mu(c)^2 \Delta_\mu(h, z)$ for every $c \in \mathrm{U}(1)$. -/
theorem rogawskiTransferFactor_central_mul {E C : Type*} [CommRing E] [StarRing E] [CommRing C]
    (μ : Eˣ →* Cˣ) (c : unitary E) (h : quasiSplitU2 E) (z : unitary E) :
    rogawskiTransferFactor μ (centralUnitaryU2 c * h) (c * z) =
      ((μ (unitaryToUnits c) : C) ^ 2) * rogawskiTransferFactor μ h z := by
  have hcr : crossResultant (centralUnitaryU2 c * h).1.val ((c * z : unitary E) : E) =
      (c : E) ^ 2 * crossResultant h.1.val (z : E) := by
    have hm : (centralUnitaryU2 c * h).1.val = (c : E) • h.1.val := by
      change ((scalarGL2 (unitaryToUnits c) * h.1 : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) = _
      rw [scalarGL2_mul_val, coe_unitaryToUnits]
    rw [hm]
    exact crossResultant_smul (c : E) h.1.val (z : E)
  have hc2_unit : IsUnit ((c : E) ^ 2) := ((unitaryToUnits c) ^ 2).isUnit
  by_cases hreg : IsRegularU21 h z
  · have hreg' : IsRegularU21 (centralUnitaryU2 c * h) (c * z) := by
      rw [isRegularU21_iff, hcr]
      exact hc2_unit.mul hreg
    rw [rogawskiTransferFactor_of_isRegular μ hreg', rogawskiTransferFactor_of_isRegular μ hreg]
    have hu : ((isRegularU21_iff (centralUnitaryU2 c * h) (c * z)).mp hreg').unit =
        (unitaryToUnits c) ^ 2 * ((isRegularU21_iff h z).mp hreg).unit := by
      apply Units.ext
      rw [IsUnit.unit_spec, hcr, Units.val_mul, Units.val_pow_eq_pow_val, coe_unitaryToUnits,
        IsUnit.unit_spec]
    rw [hu, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
  · have hreg' : ¬ IsRegularU21 (centralUnitaryU2 c * h) (c * z) := by
      intro h'
      apply hreg
      rw [isRegularU21_iff, hcr] at h'
      exact isUnit_of_mul_isUnit_right h'
    rw [rogawskiTransferFactor_of_not_isRegular μ hreg',
      rogawskiTransferFactor_of_not_isRegular μ hreg, mul_zero]

/-! ### 5. Archimedean Elliptic Torus Elements and Trigonometric Resultant Formulas -/

private lemma elliptic_mat_mul_inv (α θ : ℝ) :
    (Complex.exp (Complex.I * α) •
      !![(Complex.cos θ : ℂ), Complex.I * Complex.sin θ;
         Complex.I * Complex.sin θ, Complex.cos θ]) *
    (Complex.exp (-(Complex.I * α)) •
      !![(Complex.cos θ : ℂ), -(Complex.I * Complex.sin θ);
         -(Complex.I * Complex.sin θ), Complex.cos θ]) = 1 := by
  have hexp : Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * α)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcs : Complex.cos θ ^ 2 + Complex.sin θ ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hexp, one_smul]
  ext i j
  fin_cases i <;> fin_cases j
  · suffices Complex.cos θ * Complex.cos θ +
        Complex.I * Complex.sin θ * -(Complex.I * Complex.sin θ) = 1 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination hcs - (Complex.sin θ ^ 2) * hI
  · suffices Complex.cos θ * -(Complex.I * Complex.sin θ) +
        Complex.I * Complex.sin θ * Complex.cos θ = 0 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · suffices Complex.I * Complex.sin θ * Complex.cos θ +
        Complex.cos θ * -(Complex.I * Complex.sin θ) = 0 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · suffices Complex.I * Complex.sin θ * -(Complex.I * Complex.sin θ) +
        Complex.cos θ * Complex.cos θ = 1 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination hcs - (Complex.sin θ ^ 2) * hI

private lemma elliptic_inv_mul_mat (α θ : ℝ) :
    (Complex.exp (-(Complex.I * α)) •
      !![(Complex.cos θ : ℂ), -(Complex.I * Complex.sin θ);
         -(Complex.I * Complex.sin θ), Complex.cos θ]) *
    (Complex.exp (Complex.I * α) •
      !![(Complex.cos θ : ℂ), Complex.I * Complex.sin θ;
         Complex.I * Complex.sin θ, Complex.cos θ]) = 1 := by
  have hexp : Complex.exp (-(Complex.I * α)) * Complex.exp (Complex.I * α) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hcs : Complex.cos θ ^ 2 + Complex.sin θ ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hexp, one_smul]
  ext i j
  fin_cases i <;> fin_cases j
  · suffices Complex.cos θ * Complex.cos θ +
        -(Complex.I * Complex.sin θ) * (Complex.I * Complex.sin θ) = 1 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination hcs - (Complex.sin θ ^ 2) * hI
  · suffices Complex.cos θ * (Complex.I * Complex.sin θ) +
        -(Complex.I * Complex.sin θ) * Complex.cos θ = 0 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · suffices -(Complex.I * Complex.sin θ) * Complex.cos θ +
        Complex.cos θ * (Complex.I * Complex.sin θ) = 0 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · suffices -(Complex.I * Complex.sin θ) * (Complex.I * Complex.sin θ) +
        Complex.cos θ * Complex.cos θ = 1 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination hcs - (Complex.sin θ ^ 2) * hI

private lemma elliptic_mem_quasiSplitU2 (α θ : ℝ) :
    (⟨Complex.exp (Complex.I * α) •
        !![(Complex.cos θ : ℂ), Complex.I * Complex.sin θ;
           Complex.I * Complex.sin θ, Complex.cos θ],
      Complex.exp (-(Complex.I * α)) •
        !![(Complex.cos θ : ℂ), -(Complex.I * Complex.sin θ);
           -(Complex.I * Complex.sin θ), Complex.cos θ],
      elliptic_mat_mul_inv α θ, elliptic_inv_mul_mat α θ⟩ : GL (Fin 2) ℂ) ∈ quasiSplitU2 ℂ := by
  rw [UnitarySimilitude.mem_U_iff]
  have hstar_exp : star (Complex.exp (Complex.I * α)) = Complex.exp (-(Complex.I * α)) := by
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp
  have hexp : Complex.exp (Complex.I * α) * star (Complex.exp (Complex.I * α)) = 1 := by
    rw [hstar_exp, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hstar_cos : starRingEnd ℂ (Complex.cos (θ : ℂ)) = Complex.cos (θ : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have hstar_sin : starRingEnd ℂ (Complex.sin (θ : ℂ)) = Complex.sin (θ : ℂ) := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  have hcs : Complex.cos θ ^ 2 + Complex.sin θ ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
  change (Complex.exp (Complex.I * α) •
      !![(Complex.cos θ : ℂ), Complex.I * Complex.sin θ;
         Complex.I * Complex.sin θ, Complex.cos θ]) * antiDiag2 ℂ *
    (Complex.exp (Complex.I * α) •
      !![(Complex.cos θ : ℂ), Complex.I * Complex.sin θ;
         Complex.I * Complex.sin θ, Complex.cos θ])ᴴ = antiDiag2 ℂ
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_comm, hexp, one_smul]
  ext i j
  fin_cases i <;> fin_cases j
  · suffices Complex.I * Complex.sin θ * Complex.cos θ +
        -(Complex.cos θ * (Complex.I * Complex.sin θ)) = 0 by
      simpa [antiDiag2, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
        hstar_cos, hstar_sin]
    ring
  · suffices -(Complex.I * Complex.sin θ * (Complex.I * Complex.sin θ)) +
        Complex.cos θ * Complex.cos θ = 1 by
      simpa [antiDiag2, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
        hstar_cos, hstar_sin]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination hcs - (Complex.sin θ ^ 2) * hI
  · suffices Complex.cos θ * Complex.cos θ +
        -(Complex.I * Complex.sin θ * (Complex.I * Complex.sin θ)) = 1 by
      simpa [antiDiag2, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
        hstar_cos, hstar_sin]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination hcs - (Complex.sin θ ^ 2) * hI
  · suffices -(Complex.cos θ * (Complex.I * Complex.sin θ)) +
        Complex.I * Complex.sin θ * Complex.cos θ = 0 by
      simpa [antiDiag2, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
        hstar_cos, hstar_sin]
    ring

/-- Archimedean elliptic torus element
$e^{i\alpha} \begin{pmatrix} \cos\theta & i\sin\theta \\ i\sin\theta & \cos\theta \end{pmatrix}$
in the signature-$(1, 1)$ quasi-split unitary group `quasiSplitU2 ℂ`, with eigenvalues
$e^{i(\alpha+\theta)}$ and $e^{i(\alpha-\theta)}$. -/
def quasiSplitU2Elliptic (α θ : ℝ) : quasiSplitU2 ℂ :=
  ⟨⟨Complex.exp (Complex.I * α) •
      !![(Complex.cos θ : ℂ), Complex.I * Complex.sin θ;
         Complex.I * Complex.sin θ, Complex.cos θ],
    Complex.exp (-(Complex.I * α)) •
      !![(Complex.cos θ : ℂ), -(Complex.I * Complex.sin θ);
         -(Complex.I * Complex.sin θ), Complex.cos θ],
    elliptic_mat_mul_inv α θ, elliptic_inv_mul_mat α θ⟩,
    elliptic_mem_quasiSplitU2 α θ⟩

/-- Underlying matrix of `quasiSplitU2Elliptic α θ`. -/
theorem quasiSplitU2Elliptic_val (α θ : ℝ) :
    (quasiSplitU2Elliptic α θ).1.val =
      Complex.exp (Complex.I * α) •
        !![(Complex.cos θ : ℂ), Complex.I * Complex.sin θ;
           Complex.I * Complex.sin θ, Complex.cos θ] := by
  rfl

private lemma exp_sub_exp_eq_two_I_mul_sin (x y : ℝ) :
    Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      2 * Complex.I * Complex.exp (Complex.I * ((x + y) / 2)) *
        Complex.sin ((x - y) / 2) := by
  have hsin : Complex.sin (((x - y) / 2 : ℝ) : ℂ) =
      (Complex.exp (Complex.I * (((x - y) / 2 : ℝ) : ℂ)) -
        Complex.exp (-(Complex.I * (((x - y) / 2 : ℝ) : ℂ)))) / (2 * Complex.I) := by
    rw [Complex.sin]
    have hI : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have he1 : -((((x - y) / 2 : ℝ) : ℂ)) * Complex.I =
        -(Complex.I * (((x - y) / 2 : ℝ) : ℂ)) := by ring
    have he2 : (((x - y) / 2 : ℝ) : ℂ) * Complex.I =
        Complex.I * (((x - y) / 2 : ℝ) : ℂ) := by ring
    rw [he1, he2]
    field_simp [h2I]
    linear_combination (Complex.exp (-(Complex.I * (((x - y) / 2 : ℝ) : ℂ))) -
      Complex.exp (Complex.I * (((x - y) / 2 : ℝ) : ℂ))) * hI
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  rw [show (((x - y) / 2 : ℂ)) = ((((x - y) / 2 : ℝ) : ℂ)) by push_cast; ring, hsin]
  have h1 : Complex.exp (Complex.I * ((x + y) / 2)) *
      Complex.exp (Complex.I * (((x - y) / 2 : ℝ) : ℂ)) = Complex.exp (Complex.I * x) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp (Complex.I * ((x + y) / 2)) *
      Complex.exp (-(Complex.I * (((x - y) / 2 : ℝ) : ℂ))) = Complex.exp (Complex.I * y) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)
        = Complex.exp (Complex.I * ((x + y) / 2)) *
            (Complex.exp (Complex.I * (((x - y) / 2 : ℝ) : ℂ)) -
              Complex.exp (-(Complex.I * (((x - y) / 2 : ℝ) : ℂ)))) := by
      rw [mul_sub, h1, h2]
    _ = 2 * Complex.I * Complex.exp (Complex.I * ((x + y) / 2)) *
          ((Complex.exp (Complex.I * (((x - y) / 2 : ℝ) : ℂ)) -
            Complex.exp (-(Complex.I * (((x - y) / 2 : ℝ) : ℂ)))) / (2 * Complex.I)) := by
      field_simp [h2I]

/-- Trigonometric formula for `crossResultant` on a diagonal unitary matrix
$\mathrm{diag}(e^{i\theta_1}, e^{i\theta_2})$ against $z = e^{i\beta}$. -/
theorem crossResultant_diag_exp (θ₁ θ₂ β : ℝ) :
    crossResultant
        (!![Complex.exp (Complex.I * θ₁), 0; 0, Complex.exp (Complex.I * θ₂)] :
          Matrix (Fin 2) (Fin 2) ℂ)
        (Complex.exp (Complex.I * β)) =
      -4 * Complex.exp (Complex.I * (((θ₁ + θ₂) / 2 + β : ℝ) : ℂ)) *
        Complex.sin (((θ₁ - β) / 2 : ℝ) : ℂ) * Complex.sin (((θ₂ - β) / 2 : ℝ) : ℂ) := by
  have hdet : crossResultant
        (!![Complex.exp (Complex.I * θ₁), 0; 0, Complex.exp (Complex.I * θ₂)] :
          Matrix (Fin 2) (Fin 2) ℂ)
        (Complex.exp (Complex.I * β)) =
      (Complex.exp (Complex.I * θ₁) - Complex.exp (Complex.I * β)) *
        (Complex.exp (Complex.I * θ₂) - Complex.exp (Complex.I * β)) := by
    rw [crossResultant_apply, Matrix.det_fin_two]
    simp
  rw [hdet, exp_sub_exp_eq_two_I_mul_sin θ₁ β, exp_sub_exp_eq_two_I_mul_sin θ₂ β]
  have hexp : Complex.exp (Complex.I * ((θ₁ + β) / 2)) *
      Complex.exp (Complex.I * ((θ₂ + β) / 2)) =
      Complex.exp (Complex.I * (((θ₁ + θ₂) / 2 + β : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hI : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
  have hs1 : Complex.sin (((θ₁ - β) / 2 : ℂ)) = Complex.sin (((θ₁ - β) / 2 : ℝ) : ℂ) := by
    congr 1; push_cast; ring
  have hs2 : Complex.sin (((θ₂ - β) / 2 : ℂ)) = Complex.sin (((θ₂ - β) / 2 : ℝ) : ℂ) := by
    congr 1; push_cast; ring
  rw [hs1, hs2]
  calc
    2 * Complex.I * Complex.exp (Complex.I * ((θ₁ + β) / 2)) *
        Complex.sin (((θ₁ - β) / 2 : ℝ) : ℂ) *
      (2 * Complex.I * Complex.exp (Complex.I * ((θ₂ + β) / 2)) *
        Complex.sin (((θ₂ - β) / 2 : ℝ) : ℂ))
        = (4 * (Complex.I * Complex.I)) *
            (Complex.exp (Complex.I * ((θ₁ + β) / 2)) *
              Complex.exp (Complex.I * ((θ₂ + β) / 2))) *
            Complex.sin (((θ₁ - β) / 2 : ℝ) : ℂ) *
            Complex.sin (((θ₂ - β) / 2 : ℝ) : ℂ) := by ring
    _ = -4 * Complex.exp (Complex.I * (((θ₁ + θ₂) / 2 + β : ℝ) : ℂ)) *
          Complex.sin (((θ₁ - β) / 2 : ℝ) : ℂ) * Complex.sin (((θ₂ - β) / 2 : ℝ) : ℂ) := by
      rw [hI, hexp]
      ring

/-- Complex norm of `crossResultant` on $\mathrm{diag}(e^{i\theta_1}, e^{i\theta_2})$ against
$z = e^{i\beta}$. -/
theorem norm_crossResultant_diag_exp (θ₁ θ₂ β : ℝ) :
    ‖crossResultant
        (!![Complex.exp (Complex.I * θ₁), 0; 0, Complex.exp (Complex.I * θ₂)] :
          Matrix (Fin 2) (Fin 2) ℂ)
        (Complex.exp (Complex.I * β))‖ =
      4 * |Real.sin ((θ₁ - β) / 2) * Real.sin ((θ₂ - β) / 2)| := by
  rw [crossResultant_diag_exp, norm_mul, norm_mul, norm_mul, norm_neg,
    show ‖(4 : ℂ)‖ = 4 by norm_num,
    show Complex.I * (((θ₁ + θ₂) / 2 + β : ℝ) : ℂ) = (((θ₁ + θ₂) / 2 + β : ℝ) : ℂ) * Complex.I by
      ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, mul_assoc]

/-- Trigonometric formula for `crossResultant` on the archimedean elliptic torus element
`quasiSplitU2Elliptic α θ` against $z = e^{i\beta}$. -/
theorem crossResultant_quasiSplitU2Elliptic (α θ β : ℝ) :
    crossResultant (quasiSplitU2Elliptic α θ).1.val (Complex.exp (Complex.I * β)) =
      -4 * Complex.exp (Complex.I * ((α + β : ℝ) : ℂ)) *
        Complex.sin (((α + θ - β) / 2 : ℝ) : ℂ) * Complex.sin (((α - θ - β) / 2 : ℝ) : ℂ) := by
  have heq : crossResultant (quasiSplitU2Elliptic α θ).1.val (Complex.exp (Complex.I * β)) =
      crossResultant
        (!![Complex.exp (Complex.I * (α + θ)), 0; 0, Complex.exp (Complex.I * (α - θ))] :
          Matrix (Fin 2) (Fin 2) ℂ)
        (Complex.exp (Complex.I * β)) := by
    rw [crossResultant_eq_eval_charpoly, crossResultant_eq_eval_charpoly, charpoly_fin_two_eq,
      charpoly_fin_two_eq]
    have htr : Matrix.trace (quasiSplitU2Elliptic α θ).1.val =
        Matrix.trace (!![Complex.exp (Complex.I * (α + θ)), 0;
          0, Complex.exp (Complex.I * (α - θ))] : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [quasiSplitU2Elliptic_val, Matrix.trace_fin_two, Matrix.trace_fin_two]
      simp only [Matrix.smul_apply, of_apply, cons_val_zero, cons_val_one,
        Fin.isValue, smul_eq_mul]
      have hcos : (2 : ℂ) * Complex.cos θ =
          Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ)) := by
        rw [Complex.cos,
          show (θ : ℂ) * Complex.I = Complex.I * θ by ring,
          show -(θ : ℂ) * Complex.I = -(Complex.I * θ) by ring]
        ring
      calc
        Complex.exp (Complex.I * α) * Complex.cos θ +
            Complex.exp (Complex.I * α) * Complex.cos θ
            = Complex.exp (Complex.I * α) * (2 * Complex.cos θ) := by ring
        _ = Complex.exp (Complex.I * α) *
              (Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ))) := by rw [hcos]
        _ = Complex.exp (Complex.I * α) * Complex.exp (Complex.I * θ) +
              Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * θ)) := by ring
        _ = Complex.exp (Complex.I * (α + θ)) + Complex.exp (Complex.I * (α - θ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1 <;> congr 1 <;> ring
    have hdet : (quasiSplitU2Elliptic α θ).1.val.det =
        (!![Complex.exp (Complex.I * (α + θ)), 0;
          0, Complex.exp (Complex.I * (α - θ))] : Matrix (Fin 2) (Fin 2) ℂ).det := by
      rw [quasiSplitU2Elliptic_val, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two,
        Matrix.det_fin_two]
      simp only [of_apply, cons_val_zero, cons_val_one, Fin.isValue, mul_zero, sub_zero]
      have hcs : Complex.cos θ ^ 2 + Complex.sin θ ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
      have hI : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
      have hinner : Complex.cos θ * Complex.cos θ -
          Complex.I * Complex.sin θ * (Complex.I * Complex.sin θ) = 1 := by
        calc
          Complex.cos θ * Complex.cos θ -
              Complex.I * Complex.sin θ * (Complex.I * Complex.sin θ)
              = Complex.cos θ ^ 2 + Complex.sin θ ^ 2 := by
            linear_combination -(Complex.sin θ ^ 2) * hI
          _ = 1 := hcs
      rw [hinner, mul_one, sq, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    rw [htr, hdet]
  rw [heq]
  simpa [show ((α + θ) + (α - θ)) / 2 + β = α + β by ring] using
    crossResultant_diag_exp (α + θ) (α - θ) β

/-- Complex norm of `crossResultant` on `quasiSplitU2Elliptic α θ` against $z = e^{i\beta}$. -/
theorem norm_crossResultant_quasiSplitU2Elliptic (α θ β : ℝ) :
    ‖crossResultant (quasiSplitU2Elliptic α θ).1.val (Complex.exp (Complex.I * β))‖ =
      4 * |Real.sin ((α + θ - β) / 2) * Real.sin ((α - θ - β) / 2)| := by
  rw [crossResultant_quasiSplitU2Elliptic, norm_mul, norm_mul, norm_mul, norm_neg,
    show ‖(4 : ℂ)‖ = 4 by norm_num,
    show Complex.I * ((α + β : ℝ) : ℂ) = ((α + β : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, mul_assoc]

/-! ### 6. Non-Vacuity Realizations over $\mathbb{C}$ and $\mathbb{Q}$ -/

example :
    IsRegularU21 (quasiSplitU2Elliptic 0 (Real.pi / 2)) 1 ∧
      crossResultant (quasiSplitU2Elliptic 0 (Real.pi / 2)).1.val (1 : ℂ) = 2 := by
  have hcr : crossResultant (quasiSplitU2Elliptic 0 (Real.pi / 2)).1.val (1 : ℂ) = 2 := by
    have h1 : (1 : ℂ) = Complex.exp (Complex.I * (0 : ℝ)) := by simp
    rw [h1, crossResultant_quasiSplitU2Elliptic 0 (Real.pi / 2) 0]
    simp only [add_zero, sub_zero, zero_add, zero_sub, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, ← Complex.ofReal_sin]
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring,
      show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.sin_neg, Real.sin_pi_div_four]
    push_cast
    have hsq : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    linear_combination hsq
  refine ⟨?_, hcr⟩
  rw [isRegularU21_iff_ne_zero]
  change crossResultant (quasiSplitU2Elliptic 0 (Real.pi / 2)).1.val (1 : ℂ) ≠ 0
  rw [hcr]
  norm_num

example :
    ∃ (h : quasiSplitU2 ℚ) (z : unitary ℚ),
      IsRegularU21 h z ∧ crossResultant h.1.val (z : ℚ) = 9 / 2 := by
  let hGL : GL (Fin 2) ℚ :=
    ⟨!![2, 0; 0, 1 / 2], !![1 / 2, 0; 0, 2],
      by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hhU : hGL ∈ quasiSplitU2 ℚ := by
    rw [UnitarySimilitude.mem_U_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hGL, antiDiag2, Matrix.mul_apply, Fin.sum_univ_two]
  let zU : unitary ℚ := ⟨-1, by simp [Unitary.mem_iff]⟩
  refine ⟨⟨hGL, hhU⟩, zU, ?_, ?_⟩
  · rw [isRegularU21_iff_ne_zero]
    rw [crossResultant_apply, Matrix.det_fin_two]
    simp [hGL, zU]
    norm_num
  · rw [crossResultant_apply, Matrix.det_fin_two]
    simp [hGL, zU]
    norm_num

end PaperLib.NumberTheory.Automorphic.UnitaryThreeEndoscopy
