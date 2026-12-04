/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.SimilitudeCore
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.CharacterPeelingCarriers
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PolarizedPairingCarriers
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Similitude Shimura Representations, Biquadratic Patching, and Polarized Galois Space Carriers

Under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), building on
`SimilitudeCore`, `CharacterPeelingCarriers`, and `PolarizedPairingCarriers`, this carrier module
formalizes split unitary similitude groups (`SplitUnitarySimilitude`), matrix-to-linear
representations (`matrixToLinRep`), split similitude representations (`splitSimilitudeMatrixRep`),
Kottwitz similitude untwisting (`kottwitz_similitude_untwist_matrix`), biquadratic Chebotarev
patching and sign pinning (`cht_biquadratic_similitude_patching_charpolyRev`,
`two_extension_sign_pinning_on_dense`), and `PolarizedGaloisSpace`.
-/

public noncomputable section

open Matrix (GeneralLinearGroup)

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

open ConjugateDual SimilitudeTwist CharacterPeeling PolarizedPairing

namespace Similitude

private lemma coe_scalar_eq_smul_one {n : ℕ} {R : Type*} [CommRing R] (u : Rˣ) :
    ((Matrix.GeneralLinearGroup.scalar (Fin n) u :
        Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      (u : R) • (1 : Matrix (Fin n) (Fin n) R) := by
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Split unitary similitude group at a split CM place: triples `(g₁, g₂, ν)` satisfying
$g_1^\top g_2 = \nu I_n$. -/
@[ext]
structure SplitUnitarySimilitude (n : ℕ) (F : Type*) [CommRing F] where
  /-- First $\mathrm{GL}_n(F)$ factor $g_1$. -/
  fstMat : Matrix.GeneralLinearGroup (Fin n) F
  /-- Second $\mathrm{GL}_n(F)$ factor $g_2$. -/
  sndMat : Matrix.GeneralLinearGroup (Fin n) F
  /-- Similitude multiplier $\nu \in F^\times$. -/
  similitude : Fˣ
  /-- Split CHT similitude relation $g_1^\top g_2 = \nu I_n$. -/
  transpose_fst_mul_snd :
    (fstMat : Matrix (Fin n) (Fin n) F).transpose *
      (sndMat : Matrix (Fin n) (Fin n) F) =
      (similitude : F) • (1 : Matrix (Fin n) (Fin n) F)

/-- Symmetric transpose relation $g_2^\top g_1 = \nu I_n$ deduced by transposing
`transpose_fst_mul_snd`. -/
theorem SplitUnitarySimilitude.transpose_snd_mul_fst {n : ℕ} {F : Type*} [CommRing F]
    (g : SplitUnitarySimilitude n F) :
    (g.sndMat : Matrix (Fin n) (Fin n) F).transpose *
      (g.fstMat : Matrix (Fin n) (Fin n) F) =
      (g.similitude : F) • (1 : Matrix (Fin n) (Fin n) F) := by
  have ht := congrArg Matrix.transpose g.transpose_fst_mul_snd
  simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using ht

/-- Explicit formula $g_2 = \nu \cdot (g_1^\top)^{-1}$ for the second $\mathrm{GL}_n(F)$ factor of
any element in `SplitUnitarySimilitude n F`. -/
theorem SplitUnitarySimilitude.sndMat_eq {n : ℕ} {F : Type*} [CommRing F]
    (g : SplitUnitarySimilitude n F) :
    g.sndMat =
      Matrix.GeneralLinearGroup.scalar (Fin n) g.similitude *
        Matrix.GeneralLinearGroup.inverseTranspose g.fstMat := by
  apply Units.ext
  let g1InvT : Matrix (Fin n) (Fin n) F :=
    (((g.fstMat⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) :
      Matrix (Fin n) (Fin n) F)).transpose
  have hcancel : g1InvT * (g.fstMat : Matrix (Fin n) (Fin n) F).transpose = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  calc
    (g.sndMat : Matrix (Fin n) (Fin n) F)
      = (g1InvT * (g.fstMat : Matrix (Fin n) (Fin n) F).transpose) *
          (g.sndMat : Matrix (Fin n) (Fin n) F) := by rw [hcancel, Matrix.one_mul]
    _ = g1InvT * ((g.similitude : F) • (1 : Matrix (Fin n) (Fin n) F)) := by
          rw [Matrix.mul_assoc, g.transpose_fst_mul_snd]
    _ = ((Matrix.GeneralLinearGroup.scalar (Fin n) g.similitude *
          Matrix.GeneralLinearGroup.inverseTranspose g.fstMat :
          Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) := by
          rw [Matrix.GeneralLinearGroup.coe_mul, coe_scalar_eq_smul_one,
            Matrix.GeneralLinearGroup.coe_inverseTranspose, Matrix.mul_smul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.one_mul]

instance instOneSplitUnitarySimilitude (n : ℕ) (F : Type*) [CommRing F] :
    One (SplitUnitarySimilitude n F) where
  one := { fstMat := 1, sndMat := 1, similitude := 1, transpose_fst_mul_snd := by simp }

instance instMulSplitUnitarySimilitude (n : ℕ) (F : Type*) [CommRing F] :
    Mul (SplitUnitarySimilitude n F) where
  mul g h :=
    { fstMat := g.fstMat * h.fstMat
      sndMat := g.sndMat * h.sndMat
      similitude := g.similitude * h.similitude
      transpose_fst_mul_snd := by
        calc
          ((g.fstMat * h.fstMat : Matrix.GeneralLinearGroup (Fin n) F) :
              Matrix (Fin n) (Fin n) F).transpose *
              ((g.sndMat * h.sndMat : Matrix.GeneralLinearGroup (Fin n) F) :
                Matrix (Fin n) (Fin n) F)
            = (h.fstMat : Matrix (Fin n) (Fin n) F).transpose *
                ((g.fstMat : Matrix (Fin n) (Fin n) F).transpose *
                  (g.sndMat : Matrix (Fin n) (Fin n) F)) *
                (h.sndMat : Matrix (Fin n) (Fin n) F) := by
                  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.transpose_mul,
                    Matrix.mul_assoc]
          _ = (g.similitude : F) •
                ((h.fstMat : Matrix (Fin n) (Fin n) F).transpose *
                  (h.sndMat : Matrix (Fin n) (Fin n) F)) := by
                  rw [g.transpose_fst_mul_snd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
          _ = ((g.similitude * h.similitude : Fˣ) : F) • (1 : Matrix (Fin n) (Fin n) F) := by
                  rw [h.transpose_fst_mul_snd, smul_smul, Units.val_mul] }

instance instInvSplitUnitarySimilitude (n : ℕ) (F : Type*) [CommRing F] :
    Inv (SplitUnitarySimilitude n F) where
  inv g :=
    { fstMat := g.fstMat⁻¹
      sndMat := g.sndMat⁻¹
      similitude := g.similitude⁻¹
      transpose_fst_mul_snd := by
        let g1InvT : Matrix (Fin n) (Fin n) F :=
          (((g.fstMat⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) :
            Matrix (Fin n) (Fin n) F)).transpose
        let g2Inv : Matrix (Fin n) (Fin n) F :=
          ((g.sndMat⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F)
        have hcancel : g1InvT * (g.fstMat : Matrix (Fin n) (Fin n) F).transpose = 1 := by
          rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
        have h1 : (g.similitude : F) • (g1InvT * g2Inv) = 1 := by
          calc
            (g.similitude : F) • (g1InvT * g2Inv)
              = g1InvT * ((g.similitude : F) • (1 : Matrix (Fin n) (Fin n) F)) * g2Inv := by
                  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
            _ = (g1InvT * (g.fstMat : Matrix (Fin n) (Fin n) F).transpose) *
                  ((g.sndMat : Matrix (Fin n) (Fin n) F) * g2Inv) := by
                  rw [← g.transpose_fst_mul_snd]
                  simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hcancel, Units.mul_inv, Matrix.mul_one]
        calc
          g1InvT * g2Inv
            = (((g.similitude⁻¹ * g.similitude : Fˣ) : F)) • (g1InvT * g2Inv) := by
                rw [inv_mul_cancel, Units.val_one, one_smul]
          _ = ((g.similitude⁻¹ : Fˣ) : F) • ((g.similitude : F) • (g1InvT * g2Inv)) := by
                rw [Units.val_mul, smul_smul]
          _ = ((g.similitude⁻¹ : Fˣ) : F) • (1 : Matrix (Fin n) (Fin n) F) := by rw [h1] }

instance instDivSplitUnitarySimilitude (n : ℕ) (F : Type*) [CommRing F] :
    Div (SplitUnitarySimilitude n F) where
  div g h := g * h⁻¹

instance instGroupSplitUnitarySimilitude (n : ℕ) (F : Type*) [CommRing F] :
    Group (SplitUnitarySimilitude n F) where
  mul_assoc _ _ _ :=
    SplitUnitarySimilitude.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul _ := SplitUnitarySimilitude.ext (one_mul _) (one_mul _) (one_mul _)
  mul_one _ := SplitUnitarySimilitude.ext (mul_one _) (mul_one _) (mul_one _)
  inv_mul_cancel _ :=
    SplitUnitarySimilitude.ext (inv_mul_cancel _) (inv_mul_cancel _) (inv_mul_cancel _)
  div_eq_mul_inv _ _ := rfl
@[simp] theorem SplitUnitarySimilitude.fstMat_one (n : ℕ) (F : Type*) [CommRing F] :
    (1 : SplitUnitarySimilitude n F).fstMat = 1 := rfl
@[simp] theorem SplitUnitarySimilitude.sndMat_one (n : ℕ) (F : Type*) [CommRing F] :
    (1 : SplitUnitarySimilitude n F).sndMat = 1 := rfl
@[simp] theorem SplitUnitarySimilitude.similitude_one (n : ℕ) (F : Type*) [CommRing F] :
    (1 : SplitUnitarySimilitude n F).similitude = 1 := rfl
@[simp] theorem SplitUnitarySimilitude.fstMat_mul {n : ℕ} {F : Type*} [CommRing F]
    (g h : SplitUnitarySimilitude n F) : (g * h).fstMat = g.fstMat * h.fstMat := rfl
@[simp] theorem SplitUnitarySimilitude.sndMat_mul {n : ℕ} {F : Type*} [CommRing F]
    (g h : SplitUnitarySimilitude n F) : (g * h).sndMat = g.sndMat * h.sndMat := rfl
@[simp] theorem SplitUnitarySimilitude.similitude_mul {n : ℕ} {F : Type*} [CommRing F]
    (g h : SplitUnitarySimilitude n F) :
    (g * h).similitude = g.similitude * h.similitude := rfl
@[simp] theorem SplitUnitarySimilitude.fstMat_inv {n : ℕ} {F : Type*} [CommRing F]
    (g : SplitUnitarySimilitude n F) : (g⁻¹).fstMat = g.fstMat⁻¹ := rfl
@[simp] theorem SplitUnitarySimilitude.sndMat_inv {n : ℕ} {F : Type*} [CommRing F]
    (g : SplitUnitarySimilitude n F) : (g⁻¹).sndMat = g.sndMat⁻¹ := rfl
@[simp] theorem SplitUnitarySimilitude.similitude_inv {n : ℕ} {F : Type*} [CommRing F]
    (g : SplitUnitarySimilitude n F) : (g⁻¹).similitude = g.similitude⁻¹ := rfl

/-- Similitude multiplier homomorphism on `SplitUnitarySimilitude n F`. -/
@[expose] def splitSimilitudeHom (n : ℕ) (F : Type*) [CommRing F] :
    SplitUnitarySimilitude n F →* Fˣ where
  toFun g := g.similitude
  map_one' := rfl
  map_mul' _ _ := rfl
@[simp] theorem splitSimilitudeHom_apply {n : ℕ} {F : Type*} [CommRing F]
    (g : SplitUnitarySimilitude n F) : splitSimilitudeHom n F g = g.similitude := rfl

/-- Split determinant norm relation $(\det g_1)(\det g_2) = \nu^n$ in $F^\times$. -/
theorem SplitUnitarySimilitude.det_fstMat_mul_det_sndMat {n : ℕ} {F : Type*} [CommRing F]
    (g : SplitUnitarySimilitude n F) :
    Matrix.GeneralLinearGroup.det g.fstMat * Matrix.GeneralLinearGroup.det g.sndMat =
      g.similitude ^ n := by
  apply Units.ext
  have hdet := congrArg Matrix.det g.transpose_fst_mul_snd
  simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin] using hdet

/-- **Canonical CHT Split-Place Group Isomorphism** (Clozel--Harris--Taylor 2008, \S 2.1):
`SplitUnitarySimilitude n F` is isomorphic to $\mathrm{GL}_n(F) \times F^\times$, sending
$(g_1, g_2, \nu) \mapsto (g_1, \nu)$ with inverse
$(g_1, \nu) \mapsto (g_1, \nu \cdot (g_1^\top)^{-1}, \nu)$. -/
@[expose] def splitUnitarySimilitudeMulEquiv (n : ℕ) (F : Type*) [CommRing F] :
    SplitUnitarySimilitude n F ≃* Matrix.GeneralLinearGroup (Fin n) F × Fˣ where
  toFun g := (g.fstMat, g.similitude)
  invFun p :=
    { fstMat := p.1
      sndMat :=
        Matrix.GeneralLinearGroup.scalar (Fin n) p.2 *
          Matrix.GeneralLinearGroup.inverseTranspose p.1
      similitude := p.2
      transpose_fst_mul_snd := by
        calc
          (p.1 : Matrix (Fin n) (Fin n) F).transpose *
              ((Matrix.GeneralLinearGroup.scalar (Fin n) p.2 *
                Matrix.GeneralLinearGroup.inverseTranspose p.1 :
                Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F)
            = (p.2 : F) •
                ((p.1 : Matrix (Fin n) (Fin n) F).transpose *
                  (((p.1⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) :
                    Matrix (Fin n) (Fin n) F)).transpose) := by
                  rw [Matrix.GeneralLinearGroup.coe_mul, coe_scalar_eq_smul_one,
                    Matrix.GeneralLinearGroup.coe_inverseTranspose, Matrix.smul_mul,
                    Matrix.one_mul, Matrix.mul_smul]
          _ = (p.2 : F) • (1 : Matrix (Fin n) (Fin n) F) := by
                  rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  left_inv g := SplitUnitarySimilitude.ext rfl g.sndMat_eq.symm rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `splitUnitarySimilitudeMulEquiv`. -/
@[simp] theorem splitUnitarySimilitudeMulEquiv_apply {n : ℕ} {F : Type*} [CommRing F]
    (g : SplitUnitarySimilitude n F) :
    splitUnitarySimilitudeMulEquiv n F g = (g.fstMat, g.similitude) := rfl

/-- First matrix component of `(splitUnitarySimilitudeMulEquiv n F).symm`. -/
@[simp] theorem splitUnitarySimilitudeMulEquiv_symm_fstMat {n : ℕ} {F : Type*} [CommRing F]
    (g₁ : Matrix.GeneralLinearGroup (Fin n) F) (ν : Fˣ) :
    ((splitUnitarySimilitudeMulEquiv n F).symm (g₁, ν)).fstMat = g₁ := rfl

/-- Second matrix component of `(splitUnitarySimilitudeMulEquiv n F).symm`. -/
@[simp] theorem splitUnitarySimilitudeMulEquiv_symm_sndMat {n : ℕ} {F : Type*} [CommRing F]
    (g₁ : Matrix.GeneralLinearGroup (Fin n) F) (ν : Fˣ) :
    ((splitUnitarySimilitudeMulEquiv n F).symm (g₁, ν)).sndMat =
      Matrix.GeneralLinearGroup.scalar (Fin n) ν *
        Matrix.GeneralLinearGroup.inverseTranspose g₁ := rfl

/-- Similitude component of `(splitUnitarySimilitudeMulEquiv n F).symm`. -/
@[simp] theorem splitUnitarySimilitudeMulEquiv_symm_similitude {n : ℕ} {F : Type*} [CommRing F]
    (g₁ : Matrix.GeneralLinearGroup (Fin n) F) (ν : Fˣ) :
    ((splitUnitarySimilitudeMulEquiv n F).symm (g₁, ν)).similitude = ν := rfl

/-- At any split place, `splitSimilitudeHom n F` is unconditionally surjective onto $F^\times$. -/
theorem splitSimilitudeHom_surjective (n : ℕ) (F : Type*) [CommRing F] :
    Function.Surjective (splitSimilitudeHom n F) :=
  fun ν ↦ ⟨(splitUnitarySimilitudeMulEquiv n F).symm (1, ν), rfl⟩


private lemma ext_fin2_matrix {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

/-- First explicit rank-$2$ element of `SplitUnitarySimilitude 2 ℚ`: unipotent shear
$g_1 = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$ with $g_2 = \begin{pmatrix} 3 & 0 \\ -6 & 3
\end{pmatrix}$ and multiplier $\nu = 3$. -/
@[expose] def splitShear2Rat : SplitUnitarySimilitude 2 ℚ where
  fstMat := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(1 : ℚ), 2], ![0, 1]]) (by
    rw [Matrix.det_fin_two]
    norm_num)
  sndMat := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(3 : ℚ), 0], ![-6, 3]]) (by
    rw [Matrix.det_fin_two]
    norm_num)
  similitude := Units.mk0 3 (by norm_num)
  transpose_fst_mul_snd := by
    refine ext_fin2_matrix ?_ ?_ ?_ ?_
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Second explicit rank-$2$ element of `SplitUnitarySimilitude 2 ℚ`: unimodular matrix
$g_1 = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ paired with
$g_2 = \begin{pmatrix} -5 & 5 \\ 5 & -10 \end{pmatrix}$ and negative multiplier $\nu = -5$. -/
@[expose] def splitHyperbolic2Rat : SplitUnitarySimilitude 2 ℚ where
  fstMat := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(2 : ℚ), 1], ![1, 1]]) (by
    rw [Matrix.det_fin_two]
    norm_num)
  sndMat := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(-5 : ℚ), 5], ![5, -10]]) (by
    rw [Matrix.det_fin_two]
    norm_num)
  similitude := Units.mk0 (-5) (by norm_num)
  transpose_fst_mul_snd := by
    refine ext_fin2_matrix ?_ ?_ ?_ ?_
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num

section MatrixLinRepBridge

variable {G H L : Type*} [Group G] [Group H] [CommRing L] {n : ℕ}

/-- Canonical `L`-linear representation on `Fin n → L` attached to `ρ : G →* GL_n(L)`. -/
@[expose] def matrixToLinRep (ρ : G →* GeneralLinearGroup (Fin n) L) :
    Representation L G (Fin n → L) where
  toFun g := Matrix.toLin' (ρ g : Matrix (Fin n) (Fin n) L)
  map_one' := by
    ext v
    simp
  map_mul' g h := by
    ext v
    simp [Matrix.toLin'_mul]

/-- Definitional unfolding of `matrixToLinRep`. -/
theorem matrixToLinRep_def (ρ : G →* GeneralLinearGroup (Fin n) L) (g : G) :
    matrixToLinRep ρ g = Matrix.toLin' (ρ g : Matrix (Fin n) (Fin n) L) := rfl

/-- Evaluating `matrixToLinRep ρ g` on `v : Fin n → L` computes `Matrix.mulVec (ρ g) v`. -/
@[simp]
theorem matrixToLinRep_apply (ρ : G →* GeneralLinearGroup (Fin n) L) (g : G) (v : Fin n → L) :
    matrixToLinRep ρ g v = Matrix.mulVec (ρ g : Matrix (Fin n) (Fin n) L) v := rfl

/-- Precomposition with `f : H →* G` intertwines `matrixToLinRep` with `conjRep`. -/
@[simp]
theorem matrixToLinRep_comp (f : H →* G) (ρ : G →* GeneralLinearGroup (Fin n) L) :
    matrixToLinRep (ρ.comp f) = conjRep f (matrixToLinRep ρ) := by
  ext h v
  rfl

/-- Matrix character twisting commutes with `matrixToLinRep` and `charTwist`. -/
@[simp]
theorem matrixToLinRep_twistMatrixRep (χ : G →* Lˣ) (ρ : G →* GeneralLinearGroup (Fin n) L) :
    matrixToLinRep (twistMatrixRep χ ρ) = charTwist χ (matrixToLinRep ρ) := by
  ext g v i
  simp [matrixToLinRep_def, coe_twistMatrixRep]

/-- `LinearMap.trace` of `matrixToLinRep ρ g` equals `matrixTraceFun ρ g`. -/
@[simp]
theorem trace_matrixToLinRep (ρ : G →* GeneralLinearGroup (Fin n) L) (g : G) :
    LinearMap.trace L (Fin n → L) (matrixToLinRep ρ g) = matrixTraceFun ρ g := by
  rw [matrixToLinRep_def, matrixTraceFun_apply,
    LinearMap.trace_eq_matrix_trace L (Pi.basisFun L (Fin n))]
  congr 1
  ext i j
  simp

/-- `LinearMap.det` of `matrixToLinRep ρ g` equals `(ρ g).det`. -/
@[simp]
theorem det_matrixToLinRep (ρ : G →* GeneralLinearGroup (Fin n) L) (g : G) :
    LinearMap.det (matrixToLinRep ρ g) = (ρ g : Matrix (Fin n) (Fin n) L).det := by
  rw [matrixToLinRep_def, LinearMap.det_toLin']

end MatrixLinRepBridge

section SplitSimilitudeRepresentations

variable {n m : ℕ} {F L : Type*} [CommRing F] [CommRing L]

/-- Induced matrix representation of `SplitUnitarySimilitude n F` pairing `ρ : GL_n(F) →* GL_m(L)`
with a similitude character `ψ : Fˣ →* Lˣ` via `splitUnitarySimilitudeMulEquiv`. -/
@[expose] def splitSimilitudeMatrixRep (ψ : Fˣ →* Lˣ)
    (ρ : GeneralLinearGroup (Fin n) F →* GeneralLinearGroup (Fin m) L) :
    SplitUnitarySimilitude n F →* GeneralLinearGroup (Fin m) L :=
  twistMatrixRep (ψ.comp (splitSimilitudeHom n F))
    (ρ.comp ((MonoidHom.fst (GeneralLinearGroup (Fin n) F) Fˣ).comp
      (splitUnitarySimilitudeMulEquiv n F).toMonoidHom))

/-- Definitional unfolding of `splitSimilitudeMatrixRep`. -/
theorem splitSimilitudeMatrixRep_def (ψ : Fˣ →* Lˣ)
    (ρ : GeneralLinearGroup (Fin n) F →* GeneralLinearGroup (Fin m) L) :
    splitSimilitudeMatrixRep ψ ρ =
      twistMatrixRep (ψ.comp (splitSimilitudeHom n F))
        (ρ.comp ((MonoidHom.fst (GeneralLinearGroup (Fin n) F) Fˣ).comp
          (splitUnitarySimilitudeMulEquiv n F).toMonoidHom)) := rfl

/-- Underlying matrix of `splitSimilitudeMatrixRep ψ ρ g` scales `ρ g.fstMat` by `ψ g.similitude`.
-/
@[simp]
theorem coe_splitSimilitudeMatrixRep (ψ : Fˣ →* Lˣ)
    (ρ : GeneralLinearGroup (Fin n) F →* GeneralLinearGroup (Fin m) L)
    (g : SplitUnitarySimilitude n F) :
    ((splitSimilitudeMatrixRep ψ ρ g : GeneralLinearGroup (Fin m) L) : Matrix (Fin m) (Fin m) L) =
      (ψ g.similitude : L) • (ρ g.fstMat : Matrix (Fin m) (Fin m) L) := rfl

/-- With trivial similitude character `1`, `splitSimilitudeMatrixRep 1 ρ` sends `g ↦ ρ g.fstMat`. -/
@[simp]
theorem splitSimilitudeMatrixRep_one_char
    (ρ : GeneralLinearGroup (Fin n) F →* GeneralLinearGroup (Fin m) L)
    (g : SplitUnitarySimilitude n F) :
    splitSimilitudeMatrixRep (1 : Fˣ →* Lˣ) ρ g = ρ g.fstMat := by
  apply Units.ext
  simp

/-- Multiplicativity of `splitSimilitudeMatrixRep` in the similitude character `ψ`. -/
theorem splitSimilitudeMatrixRep_mul_char (ψ₁ ψ₂ : Fˣ →* Lˣ)
    (ρ : GeneralLinearGroup (Fin n) F →* GeneralLinearGroup (Fin m) L) :
    splitSimilitudeMatrixRep (ψ₁ * ψ₂) ρ =
      twistMatrixRep (ψ₁.comp (splitSimilitudeHom n F)) (splitSimilitudeMatrixRep ψ₂ ρ) := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  simp [smul_smul]

/-- Exact Frobenius trace formula for `splitSimilitudeMatrixRep ψ ρ`. -/
@[simp]
theorem matrixTraceFun_splitSimilitudeMatrixRep (ψ : Fˣ →* Lˣ)
    (ρ : GeneralLinearGroup (Fin n) F →* GeneralLinearGroup (Fin m) L)
    (g : SplitUnitarySimilitude n F) :
    matrixTraceFun (splitSimilitudeMatrixRep ψ ρ) g =
      (ψ g.similitude : L) * matrixTraceFun ρ g.fstMat := by
  rw [splitSimilitudeMatrixRep_def, matrixTraceFun_twistMatrixRep]
  rfl

/-- Exact reversed characteristic-polynomial formula for `splitSimilitudeMatrixRep ψ ρ`. -/
@[simp]
theorem revCharPolyEval_splitSimilitudeMatrixRep (ψ : Fˣ →* Lˣ)
    (ρ : GeneralLinearGroup (Fin n) F →* GeneralLinearGroup (Fin m) L) (T : L)
    (g : SplitUnitarySimilitude n F) :
    revCharPolyEval (splitSimilitudeMatrixRep ψ ρ) T g =
      revCharPolyEval ρ ((ψ g.similitude : L) * T) g.fstMat := by
  rw [splitSimilitudeMatrixRep_def, revCharPolyEval_twistMatrixRep]
  rfl

/-- Determinant scaling formula for `splitSimilitudeMatrixRep ψ ρ`. -/
theorem det_splitSimilitudeMatrixRep (ψ : Fˣ →* Lˣ)
    (ρ : GeneralLinearGroup (Fin n) F →* GeneralLinearGroup (Fin m) L)
    (g : SplitUnitarySimilitude n F) :
    ((splitSimilitudeMatrixRep ψ ρ g : GeneralLinearGroup (Fin m) L) :
        Matrix (Fin m) (Fin m) L).det =
      (ψ g.similitude : L) ^ m * (ρ g.fstMat : Matrix (Fin m) (Fin m) L).det := by
  rw [coe_splitSimilitudeMatrixRep, Matrix.det_smul, Fintype.card_fin]

/-- Trace of `splitSimilitudeMatrixRep ψ ρ` on `(splitUnitarySimilitudeMulEquiv n F).symm (g₁, ν)`.
-/
theorem matrixTraceFun_splitSimilitudeMatrixRep_symm (ψ : Fˣ →* Lˣ)
    (ρ : GeneralLinearGroup (Fin n) F →* GeneralLinearGroup (Fin m) L)
    (g₁ : GeneralLinearGroup (Fin n) F) (ν : Fˣ) :
    matrixTraceFun (splitSimilitudeMatrixRep ψ ρ)
        ((splitUnitarySimilitudeMulEquiv n F).symm (g₁, ν)) =
      (ψ ν : L) * matrixTraceFun ρ g₁ := by
  rw [matrixTraceFun_splitSimilitudeMatrixRep,
    splitUnitarySimilitudeMulEquiv_symm_similitude,
    splitUnitarySimilitudeMulEquiv_symm_fstMat]

/-- Reversed characteristic polynomial of `splitSimilitudeMatrixRep ψ ρ` on
`(splitUnitarySimilitudeMulEquiv n F).symm (g₁, ν)`. -/
theorem revCharPolyEval_splitSimilitudeMatrixRep_symm (ψ : Fˣ →* Lˣ)
    (ρ : GeneralLinearGroup (Fin n) F →* GeneralLinearGroup (Fin m) L) (T : L)
    (g₁ : GeneralLinearGroup (Fin n) F) (ν : Fˣ) :
    revCharPolyEval (splitSimilitudeMatrixRep ψ ρ) T
        ((splitUnitarySimilitudeMulEquiv n F).symm (g₁, ν)) =
      revCharPolyEval ρ ((ψ ν : L) * T) g₁ := by
  rw [revCharPolyEval_splitSimilitudeMatrixRep,
    splitUnitarySimilitudeMulEquiv_symm_similitude,
    splitUnitarySimilitudeMulEquiv_symm_fstMat]

/-- On `ker (splitSimilitudeHom n F)`, `splitSimilitudeMatrixRep ψ ρ g` reduces to `ρ g.fstMat`. -/
theorem splitSimilitudeMatrixRep_apply_of_mem_ker (ψ : Fˣ →* Lˣ)
    (ρ : GeneralLinearGroup (Fin n) F →* GeneralLinearGroup (Fin m) L)
    {g : SplitUnitarySimilitude n F} (hg : g ∈ (splitSimilitudeHom n F).ker) :
    splitSimilitudeMatrixRep ψ ρ g = ρ g.fstMat := by
  have hsim : g.similitude = 1 := hg
  apply Units.ext
  simp [hsim]

/-- Restriction of `splitSimilitudeMatrixRep ψ ρ` to `(splitSimilitudeHom n F).ker` is independent
of `ψ`. -/
theorem comp_ker_splitSimilitudeMatrixRep_eq (ψ₁ ψ₂ : Fˣ →* Lˣ)
    (ρ : GeneralLinearGroup (Fin n) F →* GeneralLinearGroup (Fin m) L) :
    (splitSimilitudeMatrixRep ψ₁ ρ).comp (splitSimilitudeHom n F).ker.subtype =
      (splitSimilitudeMatrixRep ψ₂ ρ).comp (splitSimilitudeHom n F).ker.subtype := by
  apply MonoidHom.ext
  intro ⟨g, hg⟩
  change splitSimilitudeMatrixRep ψ₁ ρ g = splitSimilitudeMatrixRep ψ₂ ρ g
  rw [splitSimilitudeMatrixRep_apply_of_mem_ker ψ₁ ρ hg,
    splitSimilitudeMatrixRep_apply_of_mem_ker ψ₂ ρ hg]


/-- Split determinant-similitude norm law for `splitSimilitudeMatrixRep ψ id`. -/
theorem det_splitSimilitudeMatrixRep_id_mul_det_sndMat (ψ : Fˣ →* Fˣ)
    (g : SplitUnitarySimilitude n F) :
    ((splitSimilitudeMatrixRep ψ (MonoidHom.id (GeneralLinearGroup (Fin n) F)) g :
        GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F).det *
        (g.sndMat : Matrix (Fin n) (Fin n) F).det =
      ((ψ g.similitude : F) * (g.similitude : F)) ^ n := by
  rw [det_splitSimilitudeMatrixRep, MonoidHom.id_apply, mul_assoc]
  have hdet := SplitUnitarySimilitude.det_fstMat_mul_det_sndMat g
  have hnorm :
      (g.fstMat : Matrix (Fin n) (Fin n) F).det * (g.sndMat : Matrix (Fin n) (Fin n) F).det =
        (g.similitude : F) ^ n := by
    simpa [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg Units.val hdet
  rw [hnorm, mul_pow]

end SplitSimilitudeRepresentations

/-- **Kottwitz Similitude Untwisting Theorem (Matrix & Conjugate-Self-Dual Synthesis)**:
untwisting `σ = twistMatrixRep ψ ρ` recovers `ρ`, its `(τ, μ)`-conjugate-self-duality, and explicit
peeled formulas for `matrixTraceFun ρ` and `revCharPolyEval ρ`. -/
theorem kottwitz_similitude_untwist_matrix {G L : Type*} [Group G] [CommRing L] {n : ℕ}
    (τ : G →* G) (μ ψ : G →* Lˣ) {σ ρ : G →* GeneralLinearGroup (Fin n) L}
    (hσ : σ = twistMatrixRep ψ ρ) :
    twistMatrixRep ψ⁻¹ σ = ρ ∧
      (IsConjugateSelfDualWith τ (μ * (ψ * ψ.comp τ)) (matrixToLinRep σ) ↔
        IsConjugateSelfDualWith τ μ (matrixToLinRep ρ)) ∧
      (∀ g : G, matrixTraceFun ρ g = (ψ g⁻¹ : L) * matrixTraceFun σ g) ∧
      (∀ (T : L) (g : G), revCharPolyEval ρ T g = revCharPolyEval σ ((ψ g⁻¹ : L) * T) g) := by
  subst hσ
  refine ⟨twistMatrixRep_inv_self ψ ρ, ?_, ?_, ?_⟩
  · rw [matrixToLinRep_twistMatrixRep]
    exact isConjugateSelfDualWith_charTwist ψ
  · intro g
    exact (inv_mul_matrixTraceFun_twistMatrixRep ψ ρ g).symm
  · intro T g
    exact (revCharPolyEval_twistMatrixRep_inv_mul ψ ρ T g).symm


section BiquadraticSimilitudePatching

variable {G L : Type*} [Group G] {n : ℕ}

/-- Continuity of the matrix map of `twistMatrixRep ψ (ρ.comp H.subtype)` on a subgroup `H ≤ G`. -/
theorem continuous_twistMatrixRep_subtype [TopologicalSpace G] [CommRing L] [TopologicalSpace L]
    [ContinuousMul L] (H : Subgroup G) {ψ : H →* Lˣ} {ρ : G →* GeneralLinearGroup (Fin n) L}
    (hψ : Continuous ψ) (hρ : Continuous fun g ↦ (ρ g : Matrix (Fin n) (Fin n) L)) :
    Continuous fun x : H ↦ (twistMatrixRep ψ (ρ.comp H.subtype) x : Matrix (Fin n) (Fin n) L) :=
  (Units.continuous_val.comp hψ).smul (hρ.comp continuous_subtype_val)

/-- **Subgroup Similitude Character-Peeling Lemma (Frobenius Traces)**: peeled trace agreement on a
dense subset `D ⊆ H` implies trace equality across `H`. -/
theorem subgroup_trace_eq_of_peeled_twist_on_dense [TopologicalSpace G] [CommRing L]
    [TopologicalSpace L] [ContinuousAdd L] [ContinuousMul L] [T2Space L]
    (H : Subgroup G) {ρ₁ ρ₂ : G →* GeneralLinearGroup (Fin n) L}
    (hρ₁ : Continuous fun g ↦ (ρ₁ g : Matrix (Fin n) (Fin n) L))
    (hρ₂ : Continuous fun g ↦ (ρ₂ g : Matrix (Fin n) (Fin n) L))
    {ψ₁ ψ₂ : H →* Lˣ} (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂)
    {σ₁ σ₂ : H →* GeneralLinearGroup (Fin n) L}
    (hσ₁ : σ₁ = twistMatrixRep ψ₁ (ρ₁.comp H.subtype))
    (hσ₂ : σ₂ = twistMatrixRep ψ₂ (ρ₂.comp H.subtype))
    {D : Set H} (hD : Dense D)
    (heq : ∀ x ∈ D, (ψ₁ x⁻¹ : L) * matrixTraceFun σ₁ x = (ψ₂ x⁻¹ : L) * matrixTraceFun σ₂ x) :
    matrixTraceFun (ρ₁.comp H.subtype) = matrixTraceFun (ρ₂.comp H.subtype) := by
  have hc₁ : Continuous fun x : H ↦ (σ₁ x : Matrix (Fin n) (Fin n) L) := by
    rw [hσ₁]
    exact continuous_twistMatrixRep_subtype H hψ₁ hρ₁
  have hc₂ : Continuous fun x : H ↦ (σ₂ x : Matrix (Fin n) (Fin n) L) := by
    rw [hσ₂]
    exact continuous_twistMatrixRep_subtype H hψ₂ hρ₂
  exact peel_character_trace_on_dense hσ₁ hσ₂ hc₁ hc₂ hψ₁ hψ₂ hD heq

/-- **Subgroup Similitude Character-Peeling Lemma (Reversed Characteristic Polynomials)**: peeled
Euler-factor agreement on a dense subset `D ⊆ H` implies equality across `H`. -/
theorem subgroup_revCharPolyEval_eq_of_peeled_twist_on_dense [TopologicalSpace G] [CommRing L]
    [TopologicalSpace L] [IsTopologicalRing L] [T2Space L]
    (H : Subgroup G) {ρ₁ ρ₂ : G →* GeneralLinearGroup (Fin n) L}
    (hρ₁ : Continuous fun g ↦ (ρ₁ g : Matrix (Fin n) (Fin n) L))
    (hρ₂ : Continuous fun g ↦ (ρ₂ g : Matrix (Fin n) (Fin n) L))
    {ψ₁ ψ₂ : H →* Lˣ} (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂)
    {σ₁ σ₂ : H →* GeneralLinearGroup (Fin n) L}
    (hσ₁ : σ₁ = twistMatrixRep ψ₁ (ρ₁.comp H.subtype))
    (hσ₂ : σ₂ = twistMatrixRep ψ₂ (ρ₂.comp H.subtype))
    {D : Set H} (hD : Dense D)
    (heq : ∀ (T : L), ∀ x ∈ D,
      revCharPolyEval σ₁ ((ψ₁ x⁻¹ : L) * T) x = revCharPolyEval σ₂ ((ψ₂ x⁻¹ : L) * T) x) :
    ∀ T : L, revCharPolyEval (ρ₁.comp H.subtype) T = revCharPolyEval (ρ₂.comp H.subtype) T := by
  have hc₁ : Continuous fun x : H ↦ (σ₁ x : Matrix (Fin n) (Fin n) L) := by
    rw [hσ₁]
    exact continuous_twistMatrixRep_subtype H hψ₁ hρ₁
  have hc₂ : Continuous fun x : H ↦ (σ₂ x : Matrix (Fin n) (Fin n) L) := by
    rw [hσ₂]
    exact continuous_twistMatrixRep_subtype H hψ₂ hρ₂
  intro T
  funext x
  exact peel_character_revCharPolyEval_on_dense hσ₁ hσ₂ hc₁ hc₂ hψ₁ hψ₂ hD heq T x

/-- **Headline CHT §4.3 Biquadratic Similitude Patching & Character-Peeling Theorem (Traces)**:
matching peeled Frobenius traces of `σ_{a,i} = twistMatrixRep ψ_i (ρ_a.comp H_i.subtype)` on dense
subsets `D₁ ⊆ ε₁.ker`, `D₂ ⊆ ε₂.ker`, and `D₁₂ ⊆ (ε₁ * ε₂).ker` force global equality
`matrixTraceFun ρ₁ = matrixTraceFun ρ₂` on all of `G`. -/
theorem cht_biquadratic_similitude_peeling_trace [TopologicalSpace G] [CommRing L]
    [TopologicalSpace L] [ContinuousAdd L] [ContinuousMul L] [T2Space L]
    (ε₁ ε₂ : G →* ℤˣ) {ρ₁ ρ₂ : G →* GeneralLinearGroup (Fin n) L}
    (hρ₁ : Continuous fun g ↦ (ρ₁ g : Matrix (Fin n) (Fin n) L))
    (hρ₂ : Continuous fun g ↦ (ρ₂ g : Matrix (Fin n) (Fin n) L))
    {D₁ : Set ε₁.ker} {D₂ : Set ε₂.ker} {D₁₂ : Set (ε₁ * ε₂).ker}
    (hD₁ : Dense D₁) (hD₂ : Dense D₂) (hD₁₂ : Dense D₁₂)
    {ψ₁ : ε₁.ker →* Lˣ} {ψ₂ : ε₂.ker →* Lˣ} {ψ₁₂ : (ε₁ * ε₂).ker →* Lˣ}
    (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂) (hψ₁₂ : Continuous ψ₁₂)
    {σ₁₁ σ₂₁ : ε₁.ker →* GeneralLinearGroup (Fin n) L}
    {σ₁₂ σ₂₂ : ε₂.ker →* GeneralLinearGroup (Fin n) L}
    {σ₁₁₂ σ₂₁₂ : (ε₁ * ε₂).ker →* GeneralLinearGroup (Fin n) L}
    (hσ₁₁ : σ₁₁ = twistMatrixRep ψ₁ (ρ₁.comp ε₁.ker.subtype))
    (hσ₂₁ : σ₂₁ = twistMatrixRep ψ₁ (ρ₂.comp ε₁.ker.subtype))
    (hσ₁₂ : σ₁₂ = twistMatrixRep ψ₂ (ρ₁.comp ε₂.ker.subtype))
    (hσ₂₂ : σ₂₂ = twistMatrixRep ψ₂ (ρ₂.comp ε₂.ker.subtype))
    (hσ₁₁₂ : σ₁₁₂ = twistMatrixRep ψ₁₂ (ρ₁.comp (ε₁ * ε₂).ker.subtype))
    (hσ₂₁₂ : σ₂₁₂ = twistMatrixRep ψ₁₂ (ρ₂.comp (ε₁ * ε₂).ker.subtype))
    (heq₁ : ∀ x ∈ D₁, (ψ₁ x⁻¹ : L) * matrixTraceFun σ₁₁ x = (ψ₁ x⁻¹ : L) * matrixTraceFun σ₂₁ x)
    (heq₂ : ∀ x ∈ D₂, (ψ₂ x⁻¹ : L) * matrixTraceFun σ₁₂ x = (ψ₂ x⁻¹ : L) * matrixTraceFun σ₂₂ x)
    (heq₁₂ : ∀ x ∈ D₁₂,
      (ψ₁₂ x⁻¹ : L) * matrixTraceFun σ₁₁₂ x = (ψ₁₂ x⁻¹ : L) * matrixTraceFun σ₂₁₂ x) :
    matrixTraceFun ρ₁ = matrixTraceFun ρ₂ :=
  matrixTraceFun_eq_of_biquadratic_ker_eq ε₁ ε₂
    (subgroup_trace_eq_of_peeled_twist_on_dense ε₁.ker hρ₁ hρ₂ hψ₁ hψ₁ hσ₁₁ hσ₂₁ hD₁ heq₁)
    (subgroup_trace_eq_of_peeled_twist_on_dense ε₂.ker hρ₁ hρ₂ hψ₂ hψ₂ hσ₁₂ hσ₂₂ hD₂ heq₂)
    (subgroup_trace_eq_of_peeled_twist_on_dense (ε₁ * ε₂).ker hρ₁ hρ₂ hψ₁₂ hψ₁₂ hσ₁₁₂ hσ₂₁₂ hD₁₂
      heq₁₂)

/-- **Headline CHT §4.3 Biquadratic Similitude Patching & Character-Peeling Theorem (Euler
Factors)**: matching peeled reversed characteristic-polynomial evaluations on `D₁, D₂, D₁₂` force
`revCharPolyEval ρ₁ T g = revCharPolyEval ρ₂ T g` for all `T : L` and `g : G`. -/
theorem cht_biquadratic_similitude_peeling_revCharPolyEval [TopologicalSpace G] [CommRing L]
    [TopologicalSpace L] [IsTopologicalRing L] [T2Space L]
    (ε₁ ε₂ : G →* ℤˣ) {ρ₁ ρ₂ : G →* GeneralLinearGroup (Fin n) L}
    (hρ₁ : Continuous fun g ↦ (ρ₁ g : Matrix (Fin n) (Fin n) L))
    (hρ₂ : Continuous fun g ↦ (ρ₂ g : Matrix (Fin n) (Fin n) L))
    {D₁ : Set ε₁.ker} {D₂ : Set ε₂.ker} {D₁₂ : Set (ε₁ * ε₂).ker}
    (hD₁ : Dense D₁) (hD₂ : Dense D₂) (hD₁₂ : Dense D₁₂)
    {ψ₁ : ε₁.ker →* Lˣ} {ψ₂ : ε₂.ker →* Lˣ} {ψ₁₂ : (ε₁ * ε₂).ker →* Lˣ}
    (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂) (hψ₁₂ : Continuous ψ₁₂)
    {σ₁₁ σ₂₁ : ε₁.ker →* GeneralLinearGroup (Fin n) L}
    {σ₁₂ σ₂₂ : ε₂.ker →* GeneralLinearGroup (Fin n) L}
    {σ₁₁₂ σ₂₁₂ : (ε₁ * ε₂).ker →* GeneralLinearGroup (Fin n) L}
    (hσ₁₁ : σ₁₁ = twistMatrixRep ψ₁ (ρ₁.comp ε₁.ker.subtype))
    (hσ₂₁ : σ₂₁ = twistMatrixRep ψ₁ (ρ₂.comp ε₁.ker.subtype))
    (hσ₁₂ : σ₁₂ = twistMatrixRep ψ₂ (ρ₁.comp ε₂.ker.subtype))
    (hσ₂₂ : σ₂₂ = twistMatrixRep ψ₂ (ρ₂.comp ε₂.ker.subtype))
    (hσ₁₁₂ : σ₁₁₂ = twistMatrixRep ψ₁₂ (ρ₁.comp (ε₁ * ε₂).ker.subtype))
    (hσ₂₁₂ : σ₂₁₂ = twistMatrixRep ψ₁₂ (ρ₂.comp (ε₁ * ε₂).ker.subtype))
    (heq₁ : ∀ (T : L), ∀ x ∈ D₁,
      revCharPolyEval σ₁₁ ((ψ₁ x⁻¹ : L) * T) x = revCharPolyEval σ₂₁ ((ψ₁ x⁻¹ : L) * T) x)
    (heq₂ : ∀ (T : L), ∀ x ∈ D₂,
      revCharPolyEval σ₁₂ ((ψ₂ x⁻¹ : L) * T) x = revCharPolyEval σ₂₂ ((ψ₂ x⁻¹ : L) * T) x)
    (heq₁₂ : ∀ (T : L), ∀ x ∈ D₁₂,
      revCharPolyEval σ₁₁₂ ((ψ₁₂ x⁻¹ : L) * T) x = revCharPolyEval σ₂₁₂ ((ψ₁₂ x⁻¹ : L) * T) x) :
    ∀ (T : L) (g : G), revCharPolyEval ρ₁ T g = revCharPolyEval ρ₂ T g :=
  revCharPolyEval_eq_of_biquadratic_ker_eq ε₁ ε₂
    (subgroup_revCharPolyEval_eq_of_peeled_twist_on_dense ε₁.ker hρ₁ hρ₂ hψ₁ hψ₁ hσ₁₁ hσ₂₁ hD₁ heq₁)
    (subgroup_revCharPolyEval_eq_of_peeled_twist_on_dense ε₂.ker hρ₁ hρ₂ hψ₂ hψ₂ hσ₁₂ hσ₂₂ hD₂ heq₂)
    (subgroup_revCharPolyEval_eq_of_peeled_twist_on_dense (ε₁ * ε₂).ker hρ₁ hρ₂ hψ₁₂ hψ₁₂ hσ₁₁₂
      hσ₂₁₂ hD₁₂ heq₁₂)

/-- **Full CHT §4.3 Biquadratic Similitude Patching & Newton Characteristic-Polynomial Upgrade**:
over an additive-torsion-free Hausdorff topological ring `L`, similitude-twisted Frobenius trace
agreement on `D₁ ⊆ ε₁.ker`, `D₂ ⊆ ε₂.ker`, and `D₁₂ ⊆ (ε₁ * ε₂).ker` implies global equality of
`matrixTraceFun`, `revCharPolyEval`, and `Matrix.charpolyRev` on all of `G`. -/
theorem cht_biquadratic_similitude_patching_charpolyRev [TopologicalSpace G] [CommRing L]
    [TopologicalSpace L] [ContinuousAdd L] [ContinuousMul L] [T2Space L] [IsAddTorsionFree L]
    (ε₁ ε₂ : G →* ℤˣ) {ρ₁ ρ₂ : G →* GeneralLinearGroup (Fin n) L}
    (hρ₁ : Continuous fun g ↦ (ρ₁ g : Matrix (Fin n) (Fin n) L))
    (hρ₂ : Continuous fun g ↦ (ρ₂ g : Matrix (Fin n) (Fin n) L))
    {D₁ : Set ε₁.ker} {D₂ : Set ε₂.ker} {D₁₂ : Set (ε₁ * ε₂).ker}
    (hD₁ : Dense D₁) (hD₂ : Dense D₂) (hD₁₂ : Dense D₁₂)
    {ψ₁ : ε₁.ker →* Lˣ} {ψ₂ : ε₂.ker →* Lˣ} {ψ₁₂ : (ε₁ * ε₂).ker →* Lˣ}
    (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂) (hψ₁₂ : Continuous ψ₁₂)
    (heq₁ : Set.EqOn (matrixTraceFun (twistMatrixRep ψ₁ (ρ₁.comp ε₁.ker.subtype)))
      (matrixTraceFun (twistMatrixRep ψ₁ (ρ₂.comp ε₁.ker.subtype))) D₁)
    (heq₂ : Set.EqOn (matrixTraceFun (twistMatrixRep ψ₂ (ρ₁.comp ε₂.ker.subtype)))
      (matrixTraceFun (twistMatrixRep ψ₂ (ρ₂.comp ε₂.ker.subtype))) D₂)
    (heq₁₂ : Set.EqOn (matrixTraceFun (twistMatrixRep ψ₁₂ (ρ₁.comp (ε₁ * ε₂).ker.subtype)))
      (matrixTraceFun (twistMatrixRep ψ₁₂ (ρ₂.comp (ε₁ * ε₂).ker.subtype))) D₁₂) :
    matrixTraceFun ρ₁ = matrixTraceFun ρ₂ ∧
      (∀ (T : L) (g : G), revCharPolyEval ρ₁ T g = revCharPolyEval ρ₂ T g) ∧
      (∀ g : G, (ρ₁ g : Matrix (Fin n) (Fin n) L).charpolyRev =
        (ρ₂ g : Matrix (Fin n) (Fin n) L).charpolyRev) := by
  have htr : matrixTraceFun ρ₁ = matrixTraceFun ρ₂ :=
    cht_biquadratic_similitude_peeling_trace ε₁ ε₂ hρ₁ hρ₂ hD₁ hD₂ hD₁₂ hψ₁ hψ₂ hψ₁₂
      rfl rfl rfl rfl rfl rfl
      (fun x hx ↦ congrArg ((ψ₁ x⁻¹ : L) * ·) (heq₁ hx))
      (fun x hx ↦ congrArg ((ψ₂ x⁻¹ : L) * ·) (heq₂ hx))
      (fun x hx ↦ congrArg ((ψ₁₂ x⁻¹ : L) * ·) (heq₁₂ hx))
  have huniv : Set.EqOn (matrixTraceFun ρ₁) (matrixTraceFun ρ₂) Set.univ :=
    fun g _ ↦ congrFun htr g
  refine ⟨htr, ?_, ?_⟩
  · exact revCharPolyEval_eq_of_matrixTraceFun_eqOn_dense hρ₁ hρ₂ dense_univ huniv
  · exact charpolyRev_eq_of_matrixTraceFun_eqOn_dense hρ₁ hρ₂ dense_univ huniv

/-- **Two-Extension Peeled Sign-Pinning Theorem (Exact Subgroup Form)**: resolves the Clifford
sign ambiguity `ρ₂ = ρ₁ ∨ ρ₂ = twistMatrixRep (intUnitsCharToRing L ε₁) ρ₁` via `ψ₂`-twisted trace
agreement on `ε₂.ker` and a witness `g₀ ∈ ε₂.ker \ ε₁.ker` with `matrixTraceFun ρ₁ g₀ ≠ 0`. -/
theorem two_extension_peeled_sign_pinning [Field L]
    {ε₁ ε₂ : G →* ℤˣ} {ρ₁ ρ₂ : G →* GeneralLinearGroup (Fin n) L} (hchar : (2 : L) ≠ 0)
    (hamb : ρ₂ = ρ₁ ∨ ρ₂ = twistMatrixRep (intUnitsCharToRing L ε₁) ρ₁)
    (ψ₂ : ε₂.ker →* Lˣ)
    (htwist₂ : matrixTraceFun (twistMatrixRep ψ₂ (ρ₂.comp ε₂.ker.subtype)) =
      matrixTraceFun (twistMatrixRep ψ₂ (ρ₁.comp ε₂.ker.subtype)))
    (hwit : ∃ g₀ ∈ (ε₂.ker : Set G) \ (ε₁.ker : Set G), matrixTraceFun ρ₁ g₀ ≠ 0) :
    ρ₂ = ρ₁ ∧ matrixTraceFun ρ₂ = matrixTraceFun ρ₁ := by
  have hker₂ : matrixTraceFun (ρ₂.comp ε₂.ker.subtype) =
      matrixTraceFun (ρ₁.comp ε₂.ker.subtype) := by
    funext x
    have hx := congrArg ((ψ₂ x⁻¹ : L) * ·) (congrFun htwist₂ x)
    rwa [inv_mul_matrixTraceFun_twistMatrixRep, inv_mul_matrixTraceFun_twistMatrixRep] at hx
  rw [intUnitsCharToRing_def] at hamb
  exact eq_or_twist_pinning hchar hamb hker₂ hwit

/-- **Two-Extension Sign-Pinning Theorem on Dense Frobenius Subsets**: resolves
`ρ₂ = ρ₁ ∨ ρ₂ = twistMatrixRep (intUnitsCharToRing L ε₁) ρ₁` from `ψ₂`-twisted trace agreement on
a dense subset `D₂ ⊆ ε₂.ker` and a non-vanishing trace witness in `ε₂.ker \ ε₁.ker`. -/
theorem two_extension_sign_pinning_on_dense [TopologicalSpace G] [Field L] [TopologicalSpace L]
    [ContinuousAdd L] [ContinuousMul L] [T2Space L]
    {ε₁ ε₂ : G →* ℤˣ} {ρ₁ ρ₂ : G →* GeneralLinearGroup (Fin n) L} (hchar : (2 : L) ≠ 0)
    (hρ₁ : Continuous fun g ↦ (ρ₁ g : Matrix (Fin n) (Fin n) L))
    (hρ₂ : Continuous fun g ↦ (ρ₂ g : Matrix (Fin n) (Fin n) L))
    (hamb : ρ₂ = ρ₁ ∨ ρ₂ = twistMatrixRep (intUnitsCharToRing L ε₁) ρ₁)
    {D₂ : Set ε₂.ker} (hD₂ : Dense D₂) {ψ₂ : ε₂.ker →* Lˣ} (hψ₂ : Continuous ψ₂)
    (heq₂ : Set.EqOn (matrixTraceFun (twistMatrixRep ψ₂ (ρ₂.comp ε₂.ker.subtype)))
      (matrixTraceFun (twistMatrixRep ψ₂ (ρ₁.comp ε₂.ker.subtype))) D₂)
    (hwit : ∃ g₀ ∈ (ε₂.ker : Set G) \ (ε₁.ker : Set G), matrixTraceFun ρ₁ g₀ ≠ 0) :
    ρ₂ = ρ₁ ∧ matrixTraceFun ρ₂ = matrixTraceFun ρ₁ := by
  have hker₂ := subgroup_trace_eq_of_peeled_twist_on_dense ε₂.ker hρ₂ hρ₁ hψ₂ hψ₂ rfl rfl hD₂
    (fun x hx ↦ congrArg ((ψ₂ x⁻¹ : L) * ·) (heq₂ hx))
  rw [intUnitsCharToRing_def] at hamb
  exact eq_or_twist_pinning hchar hamb hker₂ hwit

/-- **Trace-Level Two-Extension Sign-Pinning on Dense Frobenius Subsets**. -/
theorem trace_two_extension_sign_pinning_on_dense [TopologicalSpace G] [Field L]
    [TopologicalSpace L] [ContinuousAdd L] [T2Space L]
    {ε₁ ε₂ : G →* ℤˣ} {ρ₁ ρ₂ : G →* GeneralLinearGroup (Fin n) L} (hchar : (2 : L) ≠ 0)
    (hρ₁ : Continuous fun g ↦ (ρ₁ g : Matrix (Fin n) (Fin n) L))
    (hρ₂ : Continuous fun g ↦ (ρ₂ g : Matrix (Fin n) (Fin n) L))
    (hamb : matrixTraceFun ρ₂ = matrixTraceFun ρ₁ ∨
      matrixTraceFun ρ₂ = matrixTraceFun (twistMatrixRep (intUnitsCharToRing L ε₁) ρ₁))
    {D₂ : Set ε₂.ker} (hD₂ : Dense D₂)
    (heq₂ : Set.EqOn (matrixTraceFun (ρ₂.comp ε₂.ker.subtype))
      (matrixTraceFun (ρ₁.comp ε₂.ker.subtype)) D₂)
    (hwit : ∃ g₀ ∈ (ε₂.ker : Set G) \ (ε₁.ker : Set G), matrixTraceFun ρ₁ g₀ ≠ 0) :
    matrixTraceFun ρ₂ = matrixTraceFun ρ₁ := by
  have hc₂ : Continuous fun x : ε₂.ker ↦ ((ρ₂.comp ε₂.ker.subtype) x : Matrix (Fin n) (Fin n) L) :=
    hρ₂.comp continuous_subtype_val
  have hc₁ : Continuous fun x : ε₂.ker ↦ ((ρ₁.comp ε₂.ker.subtype) x : Matrix (Fin n) (Fin n) L) :=
    hρ₁.comp continuous_subtype_val
  have hker₂ := matrixTraceFun_eq_of_eqOn_dense hc₂ hc₁ hD₂ heq₂
  exact trace_eq_or_twist_pinning hchar hamb hker₂ hwit

end BiquadraticSimilitudePatching

section PolarizedConjugateDualBridge

variable {L G V : Type*} [Field L] [Group G] [AddCommGroup V] [Module L V]

/-- Structural bridge identifying `conjAction` with `conjRep`. -/
theorem conjAction_eq_conjRep (τ : G →* G) (ρ : Representation L G V) :
    conjAction τ ρ = conjRep τ ρ := by
  rw [conjAction_def, conjRep_def]

/-- Structural bridge identifying `charScaledDual` with `charTwist μ ρ.dual`. -/
theorem charScaledDual_eq_charTwist_dual (μ : G →* Lˣ) (ρ : Representation L G V) :
    charScaledDual μ ρ = charTwist μ ρ.dual := by
  ext g f v
  rw [charScaledDual_apply, charTwist_apply]

/-- Twisting `P : PolarizedBilinForm τ μ ρ` by `χ : G →* Lˣ` equips `charTwist χ ρ` with a
`(τ, μ * (χ * χ.comp τ))`-polarized bilinear form sharing `P.form`. -/
@[expose] def charTwistPolarizedBilinForm {τ : G →* G} {μ : G →* Lˣ} {ρ : Representation L G V}
    (χ : G →* Lˣ) (P : PolarizedBilinForm τ μ ρ) :
    PolarizedBilinForm τ (μ * (χ * χ.comp τ)) (charTwist χ ρ) where
  form := P.form
  separatingLeft := P.separatingLeft
  conj_equivariant g v w := by
    simp only [charTwist_apply_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      P.conj_equivariant, MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul]
    ring

/-- Underlying bilinear form of `charTwistPolarizedBilinForm χ P`. -/
@[simp]
theorem charTwistPolarizedBilinForm_form {τ : G →* G} {μ : G →* Lˣ} {ρ : Representation L G V}
    (χ : G →* Lˣ) (P : PolarizedBilinForm τ μ ρ) :
    (charTwistPolarizedBilinForm χ P).form = P.form := rfl

/-- `charTwistPolarizedBilinForm` preserves `IsSignedPolarized cSq κ`. -/
theorem isSignedPolarized_charTwistPolarizedBilinForm {τ : G →* G} {μ : G →* Lˣ}
    {ρ : Representation L G V} {cSq : V →ₗ[L] V} {κ : Lˣ}
    (χ : G →* Lˣ) {P : PolarizedBilinForm τ μ ρ} (hP : IsSignedPolarized cSq κ P) :
    IsSignedPolarized cSq κ (charTwistPolarizedBilinForm χ P) := by
  rw [isSignedPolarized_def] at hP ⊢
  exact hP

/-- Kottwitz untwisting of a polarized bilinear form from `σ` (`μ * (χ * χ.comp τ)`) to
`charTwist χ⁻¹ σ` (`μ`) with the same underlying bilinear pairing `P.form`. -/
@[expose] def untwistPolarizedBilinForm {τ : G →* G} {μ : G →* Lˣ} {σ : Representation L G V}
    (χ : G →* Lˣ) (P : PolarizedBilinForm τ (μ * (χ * χ.comp τ)) σ) :
    PolarizedBilinForm τ μ (charTwist χ⁻¹ σ) where
  form := P.form
  separatingLeft := P.separatingLeft
  conj_equivariant g v w := by
    have heq := P.conj_equivariant g v w
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul] at heq
    simp only [charTwist_apply_apply, MonoidHom.inv_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, heq]
    have h1 : (((χ g)⁻¹ : Lˣ) : L) * (χ g : L) = 1 := Units.inv_mul (χ g)
    have h2 : (((χ (τ g))⁻¹ : Lˣ) : L) * (χ (τ g) : L) = 1 := Units.inv_mul (χ (τ g))
    calc
      (((χ (τ g))⁻¹ : Lˣ) : L) * ((((χ g)⁻¹ : Lˣ) : L) *
          ((μ g : L) * ((χ g : L) * (χ (τ g) : L)) * P.form v w))
          = ((((χ g)⁻¹ : Lˣ) : L) * (χ g : L)) *
              ((((χ (τ g))⁻¹ : Lˣ) : L) * (χ (τ g) : L)) * ((μ g : L) * P.form v w) := by ring
      _ = (μ g : L) * P.form v w := by rw [h1, h2, one_mul, one_mul]

/-- Underlying bilinear form of `untwistPolarizedBilinForm χ P`. -/
@[simp]
theorem untwistPolarizedBilinForm_form {τ : G →* G} {μ : G →* Lˣ} {σ : Representation L G V}
    (χ : G →* Lˣ) (P : PolarizedBilinForm τ (μ * (χ * χ.comp τ)) σ) :
    (untwistPolarizedBilinForm χ P).form = P.form := rfl

section FiniteDimensionalBridge

variable [FiniteDimensional L V] {τ : G →* G} {μ : G →* Lˣ} {ρ : Representation L G V}

/-- Canonical `G`-representation isomorphism `(conjRep τ ρ).Equiv (charTwist μ ρ.dual)` induced by
`P : PolarizedBilinForm τ μ ρ`. -/
@[expose] noncomputable def toConjSelfDualEquiv (P : PolarizedBilinForm τ μ ρ) :
    (conjRep τ ρ).Equiv (charTwist μ ρ.dual) := by
  rw [← conjAction_eq_conjRep, ← charScaledDual_eq_charTwist_dual]
  exact P.toPolarizedEquiv

/-- Pointwise evaluation of `toConjSelfDualEquiv P`. -/
@[simp]
theorem toConjSelfDualEquiv_apply (P : PolarizedBilinForm τ μ ρ) (w v : V) :
    toConjSelfDualEquiv P w v = P.form v w := by
  change (conjAction_eq_conjRep τ ρ ▸ charScaledDual_eq_charTwist_dual μ ρ ▸
    P.toPolarizedEquiv) w v = P.form v w
  cases conjAction_eq_conjRep τ ρ
  cases charScaledDual_eq_charTwist_dual μ ρ
  rfl

/-- Inverse construction building `PolarizedBilinForm τ μ ρ` from
`e : (conjRep τ ρ).Equiv (charTwist μ ρ.dual)`. -/
@[expose] noncomputable def ofConjSelfDualEquiv (e : (conjRep τ ρ).Equiv (charTwist μ ρ.dual)) :
    PolarizedBilinForm τ μ ρ :=
  ofPolarizedEquiv
    (by
      rw [conjAction_eq_conjRep, charScaledDual_eq_charTwist_dual]
      exact e)

/-- Pointwise evaluation of `(ofConjSelfDualEquiv e).form`. -/
@[simp]
theorem ofConjSelfDualEquiv_form_apply (e : (conjRep τ ρ).Equiv (charTwist μ ρ.dual)) (v w : V) :
    (ofConjSelfDualEquiv e).form v w = e w v := by
  change (ofPolarizedEquiv _).form v w = e w v
  rw [ofPolarizedEquiv_form_apply]
  cases conjAction_eq_conjRep τ ρ
  cases charScaledDual_eq_charTwist_dual μ ρ
  rfl

/-- **Unified Polarized Pairing Bijection**: canonical equivalence between
`PolarizedBilinForm τ μ ρ` and `(conjRep τ ρ).Equiv (charTwist μ ρ.dual)`. -/
@[expose] noncomputable def polarizedBilinFormConjSelfDualEquiv :
    PolarizedBilinForm τ μ ρ ≃ ((conjRep τ ρ).Equiv (charTwist μ ρ.dual)) where
  toFun := toConjSelfDualEquiv
  invFun := ofConjSelfDualEquiv
  left_inv P := by
    rcases P with ⟨f, h1, h2⟩
    have hform : (ofConjSelfDualEquiv (toConjSelfDualEquiv ⟨f, h1, h2⟩)).form = f := by
      ext v w
      exact (ofConjSelfDualEquiv_form_apply (toConjSelfDualEquiv ⟨f, h1, h2⟩) v w).trans
        (toConjSelfDualEquiv_apply ⟨f, h1, h2⟩ w v)
    cases h : ofConjSelfDualEquiv (toConjSelfDualEquiv ⟨f, h1, h2⟩) with
    | mk f' h1' h2' =>
      rw [h] at hform
      subst hform
      rfl
  right_inv e := by
    ext w v
    rw [toConjSelfDualEquiv_apply, ofConjSelfDualEquiv_form_apply]

/-- Forward evaluation of `polarizedBilinFormConjSelfDualEquiv`. -/
@[simp]
theorem polarizedBilinFormConjSelfDualEquiv_apply (P : PolarizedBilinForm τ μ ρ) :
    polarizedBilinFormConjSelfDualEquiv P = toConjSelfDualEquiv P := rfl

/-- Inverse evaluation of `polarizedBilinFormConjSelfDualEquiv`. -/
@[simp]
theorem polarizedBilinFormConjSelfDualEquiv_symm_apply
    (e : (conjRep τ ρ).Equiv (charTwist μ ρ.dual)) :
    polarizedBilinFormConjSelfDualEquiv.symm e = ofConjSelfDualEquiv e := rfl

/-- Every finite-dimensional `PolarizedBilinForm τ μ ρ` induces `IsConjugateSelfDualWith τ μ ρ`. -/
theorem isConjugateSelfDualWith_of_polarizedBilinForm (P : PolarizedBilinForm τ μ ρ) :
    IsConjugateSelfDualWith τ μ ρ :=
  ⟨toConjSelfDualEquiv P⟩

/-- **Exact Equivalence Between Conjugate-Self-Duality and Polarized Bilinear Pairings** on
finite-dimensional vector spaces. -/
theorem isConjugateSelfDualWith_iff_nonempty_polarizedBilinForm
    (τ : G →* G) (μ : G →* Lˣ) (ρ : Representation L G V) :
    IsConjugateSelfDualWith τ μ ρ ↔ Nonempty (PolarizedBilinForm τ μ ρ) := by
  rw [isConjugateSelfDualWith_iff]
  exact polarizedBilinFormConjSelfDualEquiv.symm.nonempty_congr

end FiniteDimensionalBridge

end PolarizedConjugateDualBridge

section CyclotomicPolarizationAndTaylorOddness

/-- **CHT Regular Cohomological Weight & Purity Parity Classification**: `stdCohomologicalWeight n`
is regular and `0`-polarized with reflection sum `1 - (n : ℤ)` for every `n : ℕ`, while a general
purity shift `m : ℤ` admits a regular polarized weight iff `Odd n → Even m`. -/
theorem cht_cohomologicalWeight_and_parity_iff (n : ℕ) (m : ℤ) :
    IsRegularWeight (stdCohomologicalWeight n) ∧
      IsPolarizedWeight 0 (stdCohomologicalWeight n) ∧
      (∀ i : Fin n,
        stdCohomologicalWeight n i + stdCohomologicalWeight n (revFin n i) = 1 - (n : ℤ)) ∧
      ((∃ w : Fin n → ℤ, IsRegularWeight w ∧ IsPolarizedWeight m w) ↔ (Odd n → Even m)) := by
  refine ⟨isRegularWeight_stdCohomologicalWeight n,
    isPolarizedWeight_zero_stdCohomologicalWeight n, ?_, exists_regular_polarizedWeight_iff n m⟩
  intro i
  have hi := isPolarizedWeight_zero_stdCohomologicalWeight n i
  omega

/-- When `Even n` and `(ε c : L) = -1`, the cyclotomic multiplier `ε ^ (1 - (n : ℤ))` evaluates to
`-1` at `c`. -/
theorem cyclotomic_zpow_complexConj_eq_neg_one {L G : Type*} [Field L] [Group G]
    {ε : G →* Lˣ} {c : G} {n : ℕ} (hn : Even n) (hεc : (ε c : L) = -1) :
    (((ε ^ (1 - (n : ℤ))) c : Lˣ) : L) = -1 := by
  obtain ⟨r, rfl⟩ := hn
  have hzpow : (ε ^ (1 - ((r + r : ℕ) : ℤ))) c = (ε c) ^ (1 - ((r + r : ℕ) : ℤ)) := by simp
  rw [hzpow, Units.val_zpow_eq_zpow_val, hεc]
  have hexp : 1 - ((r + r : ℕ) : ℤ) = 2 * (-(r : ℤ)) + 1 := by omega
  rw [hexp, zpow_add₀ (by norm_num : (-1 : L) ≠ 0), zpow_mul,
    show (-1 : L) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one, one_mul]

/-- When `Odd n`, `Even m`, and `(ε c : L) = -1`, `ε ^ (1 - (n : ℤ) + m)` evaluates to `+1` at `c`.
-/
theorem cyclotomic_zpow_complexConj_eq_one_of_odd {L G : Type*} [Field L] [Group G]
    {ε : G →* Lˣ} {c : G} {n : ℕ} {m : ℤ} (hn : Odd n) (hm : Even m) (hεc : (ε c : L) = -1) :
    (((ε ^ (1 - (n : ℤ) + m)) c : Lˣ) : L) = 1 := by
  obtain ⟨r, rfl⟩ := hn
  obtain ⟨k, rfl⟩ := hm
  have hzpow :
      (ε ^ (1 - ((2 * r + 1 : ℕ) : ℤ) + (k + k))) c =
        (ε c) ^ (1 - ((2 * r + 1 : ℕ) : ℤ) + (k + k)) := by simp
  rw [hzpow, Units.val_zpow_eq_zpow_val, hεc]
  have hexp : 1 - ((2 * r + 1 : ℕ) : ℤ) + (k + k) = 2 * (k - (r : ℤ)) := by omega
  rw [hexp, zpow_mul, show (-1 : L) ^ (2 : ℤ) = 1 by norm_num, one_zpow]

/-- **CHT Cyclotomic Polarization & Taylor (2012) Complex Conjugation Theorem**:
when `Even n`, `(2 : L) ≠ 0`, `c * c = 1`, and `(ε c : L) = -1`, `((ε ^ (1 - n)) c : L) = -1`, and
any `PolarizedBilinForm (MulAut.conj c).toMonoidHom (ε ^ (1 - n)) ρ` forces
`finrank(V⁺) = finrank(V⁻)`, `trace (ρ c) = 0`, and `Even (finrank L V)`. -/
theorem taylor_cyclotomic_complexConj_oddness {L G V : Type*} [Field L] [Group G]
    [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {ε : G →* Lˣ} {ρ : Representation L G V} {c : G} {n : ℕ}
    (h2 : (2 : L) ≠ 0) (hn : Even n) (hc : c * c = 1) (hεc : (ε c : L) = -1)
    (P : PolarizedBilinForm (MulAut.conj c).toMonoidHom (ε ^ (1 - (n : ℤ))) ρ) :
    (((ε ^ (1 - (n : ℤ))) c : Lˣ) : L) = -1 ∧
      Module.finrank L (plusEigenspace (ρ c)) = Module.finrank L (minusEigenspace (ρ c)) ∧
      LinearMap.trace L V (ρ c) = 0 ∧
      Even (Module.finrank L V) := by
  have hμc := cyclotomic_zpow_complexConj_eq_neg_one hn hεc
  exact ⟨hμc,
    P.finrank_plusEigenspace_complexConj_eq h2 hc hμc,
    P.trace_complexConj_eq_zero h2 hc hμc,
    P.even_finrank_of_complexConj h2 hc hμc⟩

/-- **Unconditional Even-Dimension Law & Odd-Dimension Obstruction**: when `(2 : L) ≠ 0`,
`c * c = 1`, and `(μ c : L) = -1`, any finite-dimensional `PolarizedBilinForm` at `c` forces
`Even (finrank L V)`, so no odd-dimensional space admits such a pairing. -/
theorem even_finrank_and_odd_obstruction_of_complexConj {L G V : Type*} [Field L] [Group G]
    [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {μ : G →* Lˣ} {c : G} (h2 : (2 : L) ≠ 0) (hc : c * c = 1) (hμc : (μ c : L) = -1) :
    (∀ (ρ : Representation L G V),
        Nonempty (PolarizedBilinForm (MulAut.conj c).toMonoidHom μ ρ) →
          Even (Module.finrank L V)) ∧
      (Odd (Module.finrank L V) →
        ∀ (ρ : Representation L G V),
          IsEmpty (PolarizedBilinForm (MulAut.conj c).toMonoidHom μ ρ)) := by
  refine ⟨fun ρ ⟨P⟩ ↦ P.even_finrank_of_complexConj h2 hc hμc, fun hodd ρ ↦ ⟨fun P ↦ ?_⟩⟩
  exact Nat.not_even_iff_odd.mpr hodd (P.even_finrank_of_complexConj h2 hc hμc)

/-- **Matrix-Representation Taylor Complex Conjugation Theorem**: if `matrixToLinRep ρ` admits an
odd-multiplier `c`-polarized pairing (`(2 : L) ≠ 0`), then `Even n` and `matrixTraceFun ρ c = 0`. -/
theorem matrix_taylor_complexConj_even_and_trace_eq_zero {L G : Type*} [Field L] [Group G]
    {n : ℕ} {μ : G →* Lˣ} {ρ : G →* GeneralLinearGroup (Fin n) L} {c : G}
    (h2 : (2 : L) ≠ 0) (hc : c * c = 1) (hμc : (μ c : L) = -1)
    (P : PolarizedBilinForm (MulAut.conj c).toMonoidHom μ (matrixToLinRep ρ)) :
    Even n ∧ matrixTraceFun ρ c = 0 := by
  have heven : Even (Module.finrank L (Fin n → L)) := P.even_finrank_of_complexConj h2 hc hμc
  rw [Module.finrank_fin_fun L] at heven
  have htr : LinearMap.trace L (Fin n → L) (matrixToLinRep ρ c) = 0 :=
    P.trace_complexConj_eq_zero h2 hc hμc
  rw [trace_matrixToLinRep] at htr
  exact ⟨heven, htr⟩

/-- Bundled regular algebraic cyclotomic-polarized Galois representation of rank `n` on a
finite-dimensional `L`-vector space `V`. -/
structure PolarizedGaloisSpace {L G V : Type*} [Field L] [Group G] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] (n : ℕ) (c : G) (ε : G →* Lˣ) (ρ : Representation L G V) where
  /-- Integer purity shift `m` in `ε ^ (1 - n + m)`. -/
  purityShift : ℤ
  /-- Hodge–Tate weight vector `w : Fin n → ℤ`. -/
  weights : Fin n → ℤ
  /-- Involutive complex conjugation `c * c = 1`. -/
  involution_c : c * c = 1
  /-- Ambient dimension equals rank `n`. -/
  finrank_eq : Module.finrank L V = n
  /-- Strict monotonicity of `weights`. -/
  regular_weights : IsRegularWeight weights
  /-- Reflection symmetry `IsPolarizedWeight purityShift weights`. -/
  polarized_weights : IsPolarizedWeight purityShift weights
  /-- Nondegenerate `(MulAut.conj c, ε ^ (1 - n + purityShift))`-polarized bilinear pairing. -/
  pairing : PolarizedBilinForm (MulAut.conj c).toMonoidHom (ε ^ (1 - (n : ℤ) + purityShift)) ρ

/-- Every `PolarizedGaloisSpace` induces `IsConjugateSelfDualWith` and `Odd n → Even purityShift`.
-/
theorem PolarizedGaloisSpace.isConjugateSelfDualWith_and_parity {L G V : Type*} [Field L] [Group G]
    [AddCommGroup V] [Module L V] [FiniteDimensional L V] {n : ℕ} {c : G} {ε : G →* Lˣ}
    {ρ : Representation L G V} (S : PolarizedGaloisSpace n c ε ρ) :
    IsConjugateSelfDualWith (MulAut.conj c).toMonoidHom (ε ^ (1 - (n : ℤ) + S.purityShift)) ρ ∧
      (Odd n → Even S.purityShift) :=
  ⟨isConjugateSelfDualWith_of_polarizedBilinForm S.pairing,
    fun hn ↦ even_of_odd_of_isPolarizedWeight hn S.polarized_weights⟩

/-- **Taylor's Theorem on `PolarizedGaloisSpace`**: for `purityShift = 0`, `Even n`, `(2 : L) ≠ 0`,
and `(ε c : L) = -1`, `ρ c` has `2 * finrank(V⁺) = n`, `finrank(V⁺) = finrank(V⁻)`, and `trace = 0`.
-/
theorem PolarizedGaloisSpace.taylor_oddness_of_pure_even_rank {L G V : Type*} [Field L] [Group G]
    [AddCommGroup V] [Module L V] [FiniteDimensional L V] {n : ℕ} {c : G} {ε : G →* Lˣ}
    {ρ : Representation L G V} (S : PolarizedGaloisSpace n c ε ρ)
    (hpure : S.purityShift = 0) (h2 : (2 : L) ≠ 0) (hn : Even n) (hεc : (ε c : L) = -1) :
    Module.finrank L (plusEigenspace (ρ c)) = Module.finrank L (minusEigenspace (ρ c)) ∧
      2 * Module.finrank L (plusEigenspace (ρ c)) = n ∧
      LinearMap.trace L V (ρ c) = 0 := by
  have hP0 : PolarizedBilinForm (MulAut.conj c).toMonoidHom (ε ^ (1 - (n : ℤ))) ρ := by
    have hshift : 1 - (n : ℤ) + S.purityShift = 1 - (n : ℤ) := by rw [hpure, add_zero]
    exact hshift ▸ S.pairing
  have ht := taylor_cyclotomic_complexConj_oddness h2 hn S.involution_c hεc hP0
  have hhalf : 2 * Module.finrank L (plusEigenspace (ρ c)) = n := by
    have hfin := finrank_eq_two_mul_finrank_plusEigenspace h2 hP0.separatingLeft
      (rep_involution_of_mul_self_eq_one ρ S.involution_c)
      (hP0.complexConj_antisymm_similitude ht.1)
    have hdim := S.finrank_eq
    omega
  exact ⟨ht.2.1, hhalf, ht.2.2.1⟩

end CyclotomicPolarizationAndTaylorOddness

/-- Explicit trace evaluations over `ℚ` and `ℝ` for `splitSimilitudeMatrixRep`. -/
theorem splitSimilitude_rat_real_traces :
    matrixTraceFun
        (splitSimilitudeMatrixRep (MonoidHom.id ℚˣ) (MonoidHom.id (GeneralLinearGroup (Fin 2) ℚ)))
        splitShear2Rat = 6 ∧
      matrixTraceFun
        (splitSimilitudeMatrixRep (MonoidHom.id ℚˣ) (MonoidHom.id (GeneralLinearGroup (Fin 2) ℚ)))
        splitHyperbolic2Rat = -15 ∧
      matrixTraceFun
        (splitSimilitudeMatrixRep (MonoidHom.id ℝˣ ^ (2 : ℤ))
          (MonoidHom.id (GeneralLinearGroup (Fin 2) ℝ)))
        ((splitUnitarySimilitudeMulEquiv 2 ℝ).symm (1, -1)) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [matrixTraceFun_splitSimilitudeMatrixRep, MonoidHom.id_apply, matrixTraceFun_apply,
      MonoidHom.id_apply, Matrix.trace_fin_two]
    have hs : (splitShear2Rat.similitude : ℚ) = 3 := rfl
    have h0 : (splitShear2Rat.fstMat : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 1 := rfl
    have h1 : (splitShear2Rat.fstMat : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 1 := rfl
    rw [hs, h0, h1]
    norm_num
  · rw [matrixTraceFun_splitSimilitudeMatrixRep, MonoidHom.id_apply, matrixTraceFun_apply,
      MonoidHom.id_apply, Matrix.trace_fin_two]
    have hs : (splitHyperbolic2Rat.similitude : ℚ) = -5 := rfl
    have h0 : (splitHyperbolic2Rat.fstMat : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 2 := rfl
    have h1 : (splitHyperbolic2Rat.fstMat : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 1 := rfl
    rw [hs, h0, h1]
    norm_num
  · rw [matrixTraceFun_splitSimilitudeMatrixRep_symm]
    simp [matrixTraceFun_one]

/-- `2`-torsion identity `dihedralMultChar ^ (1 - 2 + 0) = dihedralMultChar`. -/
theorem dihedralMultChar_zpow_neg_one :
    dihedralMultChar ^ (1 - ((2 : ℕ) : ℤ) + (0 : ℤ)) = dihedralMultChar := by
  apply MonoidHom.ext
  intro g
  have hmul : dihedralMultChar g * dihedralMultChar g = 1 := by
    rcases g with i | i
    · change quadCharZUnits (parityIntUnits4 i) * quadCharZUnits (parityIntUnits4 i) = 1
      rw [← map_mul, Int.units_mul_self, map_one]
    · change -quadCharZUnits (parityIntUnits4 i) * -quadCharZUnits (parityIntUnits4 i) = 1
      rw [neg_mul_neg, ← map_mul, Int.units_mul_self, map_one]
  have hexp : 1 - ((2 : ℕ) : ℤ) + (0 : ℤ) = -1 := by norm_num
  have hz : (dihedralMultChar ^ (-1 : ℤ)) g = (dihedralMultChar g)⁻¹ := by simp
  rw [hexp, hz]
  exact inv_eq_of_mul_eq_one_left hmul

/-- Concrete rank-`2` dihedral symplectic `PolarizedGaloisSpace` over `ℚ`. -/
@[expose] def dihedralSymplecticSpace :
    PolarizedGaloisSpace 2 dihedralComplexConj dihedralMultChar dihedralRep where
  purityShift := 0
  weights := stdCohomologicalWeight 2
  involution_c := dihedralComplexConj_mul_self
  finrank_eq := by rw [Module.finrank_prod, Module.finrank_self]
  regular_weights := isRegularWeight_stdCohomologicalWeight 2
  polarized_weights := isPolarizedWeight_zero_stdCohomologicalWeight 2
  pairing := dihedralMultChar_zpow_neg_one.symm ▸ dihedralSymplecticPolarized

end Similitude

namespace UnitarySimilitude
export Similitude (
  SplitUnitarySimilitude
  splitSimilitudeHom
  splitSimilitudeHom_apply
  splitUnitarySimilitudeMulEquiv
  splitUnitarySimilitudeMulEquiv_apply
  splitUnitarySimilitudeMulEquiv_symm_fstMat
  splitUnitarySimilitudeMulEquiv_symm_sndMat
  splitUnitarySimilitudeMulEquiv_symm_similitude
  splitSimilitudeHom_surjective
  splitShear2Rat
  splitHyperbolic2Rat
)
end UnitarySimilitude

namespace SimilitudeShimura
export Similitude (
  matrixToLinRep
  matrixToLinRep_def
  matrixToLinRep_apply
  matrixToLinRep_comp
  matrixToLinRep_twistMatrixRep
  trace_matrixToLinRep
  det_matrixToLinRep
  splitSimilitudeMatrixRep
  splitSimilitudeMatrixRep_def
  coe_splitSimilitudeMatrixRep
  splitSimilitudeMatrixRep_one_char
  splitSimilitudeMatrixRep_mul_char
  matrixTraceFun_splitSimilitudeMatrixRep
  revCharPolyEval_splitSimilitudeMatrixRep
  det_splitSimilitudeMatrixRep
  matrixTraceFun_splitSimilitudeMatrixRep_symm
  revCharPolyEval_splitSimilitudeMatrixRep_symm
  splitSimilitudeMatrixRep_apply_of_mem_ker
  comp_ker_splitSimilitudeMatrixRep_eq
  det_splitSimilitudeMatrixRep_id_mul_det_sndMat
  kottwitz_similitude_untwist_matrix
  continuous_twistMatrixRep_subtype
  subgroup_trace_eq_of_peeled_twist_on_dense
  subgroup_revCharPolyEval_eq_of_peeled_twist_on_dense
  cht_biquadratic_similitude_peeling_trace
  cht_biquadratic_similitude_peeling_revCharPolyEval
  cht_biquadratic_similitude_patching_charpolyRev
  two_extension_peeled_sign_pinning
  two_extension_sign_pinning_on_dense
  trace_two_extension_sign_pinning_on_dense
  conjAction_eq_conjRep
  charScaledDual_eq_charTwist_dual
  charTwistPolarizedBilinForm
  charTwistPolarizedBilinForm_form
  isSignedPolarized_charTwistPolarizedBilinForm
  untwistPolarizedBilinForm
  untwistPolarizedBilinForm_form
  toConjSelfDualEquiv
  toConjSelfDualEquiv_apply
  ofConjSelfDualEquiv
  ofConjSelfDualEquiv_form_apply
  polarizedBilinFormConjSelfDualEquiv
  polarizedBilinFormConjSelfDualEquiv_apply
  polarizedBilinFormConjSelfDualEquiv_symm_apply
  isConjugateSelfDualWith_of_polarizedBilinForm
  isConjugateSelfDualWith_iff_nonempty_polarizedBilinForm
  cht_cohomologicalWeight_and_parity_iff
  cyclotomic_zpow_complexConj_eq_neg_one
  cyclotomic_zpow_complexConj_eq_one_of_odd
  taylor_cyclotomic_complexConj_oddness
  even_finrank_and_odd_obstruction_of_complexConj
  matrix_taylor_complexConj_even_and_trace_eq_zero
  PolarizedGaloisSpace
  splitSimilitude_rat_real_traces
  dihedralMultChar_zpow_neg_one
  dihedralSymplecticSpace
)
end SimilitudeShimura

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

namespace PaperLib.GaloisRepresentation
export PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.Similitude (
  matrixToLinRep matrixToLinRep_def matrixToLinRep_apply matrixToLinRep_comp
  matrixToLinRep_twistMatrixRep trace_matrixToLinRep det_matrixToLinRep
)
end PaperLib.GaloisRepresentation
