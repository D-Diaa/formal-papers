module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Kudla–Millson Theta Generating Series and Special-Cycle Modularity
This module formalizes S. S. Kudla and J. J. Millson's cohomological theta generating series and
special-cycle modularity theorem (Kudla–Millson 1986, 1990 Theorem 2) on locally symmetric unitary
quotients of signature (p, q): Hermitian upper half-space decomposition and split unitary Siegel
automorphy cocycles, unitary quotient Hodge–Euler parity and Stokes cochain duality, Kudla–Millson
theta kernel gauge invariance, modularity of the special-cycle generating integral, block-diagonal
cup-product pullback, ground unitary quotient realizations, and sharpness counterexamples.
-/

@[expose] public section
noncomputable section
open Matrix Complex
open scoped ComplexOrder

namespace NumberTheory.Automorphic.SpecialCycleGenerating

/-! ### 1. Hermitian Upper Half-Space, Positive-Definite Guards, and Block Embeddings -/

/-- Hermitian real part `(1 / 2) • (Z + Zᴴ)` of a complex `r × r` matrix `Z`. -/
def hermRe {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (1 / 2 : ℂ) • (Z + Zᴴ)
/-- Hermitian imaginary part `(-I / 2) • (Z - Zᴴ)` of a complex `r × r` matrix `Z`. -/
def hermIm {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (-Complex.I / 2 : ℂ) • (Z - Zᴴ)
/-- Entrywise unfolding of `hermRe`. -/
@[scoped simp] theorem hermRe_apply {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) :
    hermRe Z i j = (1 / 2 : ℂ) * (Z i j + star (Z j i)) := by simp [hermRe]
/-- Entrywise unfolding of `hermIm`. -/
@[scoped simp] theorem hermIm_apply {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) :
    hermIm Z i j = (-Complex.I / 2 : ℂ) * (Z i j - star (Z j i)) := by simp [hermIm]
/-- Both `hermRe Z` and `hermIm Z` are Hermitian matrices. -/
theorem isHermitian_hermParts {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) :
    (hermRe Z).IsHermitian ∧ (hermIm Z).IsHermitian := by
  refine ⟨?_, ?_⟩
  · rw [IsHermitian, hermRe, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
      show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp, add_comm]
  · rw [IsHermitian, hermIm, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
      show star (-Complex.I / 2 : ℂ) = (Complex.I / 2 : ℂ) by simp]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
/-- Cartesian decomposition `Z = hermRe Z + I • hermIm Z`. -/
@[scoped simp] theorem hermRe_add_I_smul_hermIm {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) :
    hermRe Z + Complex.I • hermIm Z = Z := by
  ext i j : 2
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hermRe_apply, hermIm_apply]
  linear_combination -(1 / 2 : ℂ) * (Z i j - star (Z j i)) * Complex.I_mul_I
/-- Skew-Hermitian difference `Z - Zᴴ = (2 * I) • hermIm Z`. -/
theorem sub_conjTranspose_eq_two_I_smul_hermIm {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) :
    Z - Zᴴ = (2 * Complex.I) • hermIm Z := by
  ext i j : 2
  simp only [Matrix.sub_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, hermIm_apply]
  linear_combination (Z i j - star (Z j i)) * Complex.I_mul_I
/-- Reconstructing `hermRe (X + I • Y) = X` and `hermIm (X + I • Y) = Y` for Hermitian `X, Y`. -/
theorem hermParts_of_hermitian {r : ℕ} {X Y : Matrix (Fin r) (Fin r) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    hermRe (X + Complex.I • Y) = X ∧ hermIm (X + Complex.I • Y) = Y := by
  have hsI : star (Complex.I : ℂ) = -Complex.I := by simp
  refine ⟨?_, ?_⟩
  · rw [hermRe, conjTranspose_add, conjTranspose_smul, hX.eq, hY.eq, hsI]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.smul_apply, Matrix.add_apply, neg_smul, Matrix.neg_apply, smul_eq_mul]
    ring
  · rw [hermIm, conjTranspose_add, conjTranspose_smul, hX.eq, hY.eq, hsI]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, neg_smul, Matrix.neg_apply,
      smul_eq_mul]
    have hI : (-Complex.I) * Complex.I = 1 := by simp
    linear_combination Y i j * hI
/-- Positive-definite complex matrices satisfy `0 < Y.det` (`0 < Y.det.re` and `Y.det.im = 0`). -/
theorem posDef_det_pos {r : ℕ} {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) :
    0 < Y.det ∧ 0 < Y.det.re ∧ Y.det.im = 0 := by
  have hpos : 0 < Y.det := by
    rw [hY.isHermitian.det_eq_prod_eigenvalues]
    simpa using Complex.zero_lt_real.mpr (Finset.prod_pos fun i _ ↦ hY.eigenvalues_pos i)
  exact ⟨hpos, (Complex.pos_iff.mp hpos).1, (Complex.pos_iff.mp hpos).2.symm⟩
/-- Genus-`r` Hermitian upper half-space predicate (`1 ≤ r`, `(hermIm Z).PosDef`, `0 < Y.det`). -/
def IsUpperHalfPoint {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  1 ≤ r ∧ (hermIm Z).PosDef ∧ 0 < (hermIm Z).det
/-- Equivalence of `IsUpperHalfPoint Z` with `1 ≤ r ∧ (hermIm Z).PosDef`. -/
theorem isUpperHalfPoint_iff_posDef {r : ℕ} {Z : Matrix (Fin r) (Fin r) ℂ} :
    IsUpperHalfPoint Z ↔ 1 ≤ r ∧ (hermIm Z).PosDef :=
  ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hr, hY⟩ ↦ ⟨hr, hY, (posDef_det_pos hY).1⟩⟩
/-- Hermitian translation laws `hermRe (Z + S) = hermRe Z + S` and `hermIm (Z + S) = hermIm Z`. -/
theorem hermParts_add_hermitian {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ)
    {S : Matrix (Fin r) (Fin r) ℂ} (hS : S.IsHermitian) :
    hermRe (Z + S) = hermRe Z + S ∧ hermIm (Z + S) = hermIm Z := by
  have hd : Z + S = (hermRe Z + S) + Complex.I • hermIm Z := by
    rw [← add_right_comm, hermRe_add_I_smul_hermIm]
  exact hd ▸ hermParts_of_hermitian ((isHermitian_hermParts Z).1.add hS) (isHermitian_hermParts Z).2
/-- Block-diagonal embedding `diag(Z₁, Z₂) ∈ M_{r₁ + r₂}(ℂ)` via `finSumFinEquiv`. -/
def blockDiagEmbed {r₁ r₂ : ℕ} (Z₁ : Matrix (Fin r₁) (Fin r₁) ℂ)
    (Z₂ : Matrix (Fin r₂) (Fin r₂) ℂ) : Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℂ :=
  (Matrix.fromBlocks Z₁ 0 0 Z₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
/-- Upper-left `r₁ × r₁` principal block of an `(r₁ + r₂) × (r₁ + r₂)` matrix. -/
def upperLeftBlock {r₁ r₂ : ℕ} (B : Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℂ) :
    Matrix (Fin r₁) (Fin r₁) ℂ := B.submatrix (Fin.castAdd r₂) (Fin.castAdd r₂)
/-- Lower-right `r₂ × r₂` principal block of an `(r₁ + r₂) × (r₁ + r₂)` matrix. -/
def lowerRightBlock {r₁ r₂ : ℕ} (B : Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℂ) :
    Matrix (Fin r₂) (Fin r₂) ℂ := B.submatrix (Fin.natAdd r₁) (Fin.natAdd r₁)
/-- Determinant multiplicativity `det(diag(Z₁, Z₂)) = det(Z₁) * det(Z₂)`. -/
@[scoped simp]
theorem det_blockDiagEmbed {r₁ r₂ : ℕ} (Z₁ : Matrix (Fin r₁) (Fin r₁) ℂ)
    (Z₂ : Matrix (Fin r₂) (Fin r₂) ℂ) : (blockDiagEmbed Z₁ Z₂).det = Z₁.det * Z₂.det := by
  rw [blockDiagEmbed, det_submatrix_equiv_self finSumFinEquiv.symm, det_fromBlocks_zero₂₁]
/-- Block-diagonal embedding maps `𝓗_{r₁} × 𝓗_{r₂}` into `𝓗_{r₁ + r₂}`. -/
theorem isUpperHalfPoint_blockDiagEmbed {r₁ r₂ : ℕ}
    {Z₁ : Matrix (Fin r₁) (Fin r₁) ℂ} {Z₂ : Matrix (Fin r₂) (Fin r₂) ℂ}
    (hZ₁ : IsUpperHalfPoint Z₁) (hZ₂ : IsUpperHalfPoint Z₂) :
    IsUpperHalfPoint (blockDiagEmbed Z₁ Z₂) := by
  have him : hermIm (blockDiagEmbed Z₁ Z₂) = blockDiagEmbed (hermIm Z₁) (hermIm Z₂) :=
    Matrix.ext fun i j ↦ by
      simp only [hermIm_apply, blockDiagEmbed, submatrix_apply]
      cases finSumFinEquiv.symm i with
      | inl _ => cases finSumFinEquiv.symm j with | inl _ => simp [hermIm_apply] | inr _ => simp
      | inr _ => cases finSumFinEquiv.symm j with | inl _ => simp | inr _ => simp [hermIm_apply]
  rw [isUpperHalfPoint_iff_posDef, him]
  have hr₁ : 1 ≤ r₁ := hZ₁.1
  have hpsd : (Matrix.fromBlocks (hermIm Z₁) 0 0 (hermIm Z₂)).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.ext fun i j ↦ ?_, fun x ↦ ?_⟩
    · cases i with
      | inl i₁ => cases j with
        | inl j₁ => exact congrFun (congrFun hZ₁.2.1.isHermitian.eq i₁) j₁ | inr _ => simp
      | inr i₂ => cases j with
        | inl _ => simp | inr j₂ => exact congrFun (congrFun hZ₂.2.1.isHermitian.eq i₂) j₂
    · have hdot : star x ⬝ᵥ (Matrix.fromBlocks (hermIm Z₁) 0 0 (hermIm Z₂) *ᵥ x) =
          star (x ∘ Sum.inl) ⬝ᵥ (hermIm Z₁ *ᵥ (x ∘ Sum.inl)) +
            star (x ∘ Sum.inr) ⬝ᵥ (hermIm Z₂ *ᵥ (x ∘ Sum.inr)) := by
        conv_lhs => rw [← Sum.elim_comp_inl_inr x]
        simp [dotProduct, Fintype.sum_sum_type, fromBlocks_mulVec]
      rw [hdot]
      exact add_nonneg (hZ₁.2.1.posSemidef.dotProduct_mulVec_nonneg _)
        (hZ₂.2.1.posSemidef.dotProduct_mulVec_nonneg _)
  have hfb : (Matrix.fromBlocks (hermIm Z₁) 0 0 (hermIm Z₂)).PosDef :=
    hpsd.posDef_iff_det_ne_zero.mpr
      (det_fromBlocks_zero₂₁ (hermIm Z₁) 0 (hermIm Z₂) ▸
        mul_ne_zero (ne_of_gt hZ₁.2.2) (ne_of_gt hZ₂.2.2))
  exact ⟨by omega, hfb.submatrix finSumFinEquiv.symm.injective⟩
/-- Trace pullback identity `tr(B * diag(Z₁, Z₂)) = tr(B₁₁ * Z₁) + tr(B₂₂ * Z₂)`. -/
theorem trace_mul_blockDiagEmbed {r₁ r₂ : ℕ} (B : Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℂ)
    (Z₁ : Matrix (Fin r₁) (Fin r₁) ℂ) (Z₂ : Matrix (Fin r₂) (Fin r₂) ℂ) :
    (B * blockDiagEmbed Z₁ Z₂).trace =
      (upperLeftBlock B * Z₁).trace + (lowerRightBlock B * Z₂).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have hz : ∑ j₂ : Fin r₂, B (finSumFinEquiv (Sum.inl i₁)) (finSumFinEquiv (Sum.inr j₂)) *
        blockDiagEmbed Z₁ Z₂ (finSumFinEquiv (Sum.inr j₂)) (finSumFinEquiv (Sum.inl i₁)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [blockDiagEmbed]
    rw [hz, add_zero]
    exact Finset.sum_congr rfl fun j₁ _ ↦ by
      simp [blockDiagEmbed, upperLeftBlock, finSumFinEquiv_apply_left]
  · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have hz : ∑ j₁ : Fin r₁, B (finSumFinEquiv (Sum.inr i₂)) (finSumFinEquiv (Sum.inl j₁)) *
        blockDiagEmbed Z₁ Z₂ (finSumFinEquiv (Sum.inl j₁)) (finSumFinEquiv (Sum.inr i₂)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [blockDiagEmbed]
    rw [hz, zero_add]
    exact Finset.sum_congr rfl fun j₂ _ ↦ by
      simp [blockDiagEmbed, lowerRightBlock, finSumFinEquiv_apply_right]

/-! ### 2. Unitary Siegel Modular Group, Fractional-Linear Action, and Automorphy Cocycle -/

/-- Block representation `(A, B, C, D)` of a `2r × 2r` complex matrix acting on `𝓗_r`. -/
@[scoped ext]
structure SiegelBlockMatrix (r : ℕ) where
  /-- Upper-left `r × r` block `A`. -/
  blockA : Matrix (Fin r) (Fin r) ℂ
  /-- Upper-right `r × r` block `B`. -/
  blockB : Matrix (Fin r) (Fin r) ℂ
  /-- Lower-left `r × r` block `C`. -/
  blockC : Matrix (Fin r) (Fin r) ℂ
  /-- Lower-right `r × r` block `D`. -/
  blockD : Matrix (Fin r) (Fin r) ℂ
/-- Block-matrix identity `I_{2r}` in `SiegelBlockMatrix r`. -/
def siegelIdentity (r : ℕ) : SiegelBlockMatrix r := ⟨1, 0, 0, 1⟩
/-- Block-matrix product of two `2r × 2r` matrices in `SiegelBlockMatrix r`. -/
def siegelMul {r : ℕ} (g₁ g₂ : SiegelBlockMatrix r) : SiegelBlockMatrix r :=
  ⟨g₁.blockA * g₂.blockA + g₁.blockB * g₂.blockC, g₁.blockA * g₂.blockB + g₁.blockB * g₂.blockD,
   g₁.blockC * g₂.blockA + g₁.blockD * g₂.blockC, g₁.blockC * g₂.blockB + g₁.blockD * g₂.blockD⟩
/-- Scoped `One` instance on `SiegelBlockMatrix r`. -/
scoped instance instOneSiegelBlockMatrix {r : ℕ} : One (SiegelBlockMatrix r) := ⟨siegelIdentity r⟩
/-- Scoped `Mul` instance on `SiegelBlockMatrix r`. -/
scoped instance instMulSiegelBlockMatrix {r : ℕ} : Mul (SiegelBlockMatrix r) := ⟨siegelMul⟩
/-- Scoped `Monoid` instance on `SiegelBlockMatrix r`. -/
scoped instance instMonoidSiegelBlockMatrix {r : ℕ} : Monoid (SiegelBlockMatrix r) where
  mul_assoc a b c := by
    change siegelMul (siegelMul a b) c = siegelMul a (siegelMul b c)
    apply SiegelBlockMatrix.ext
    all_goals
      simp only [siegelMul, add_mul, mul_add, Matrix.mul_assoc]
      abel
  one_mul a := by
    change siegelMul (siegelIdentity r) a = a
    apply SiegelBlockMatrix.ext
    all_goals simp [siegelMul, siegelIdentity]
  mul_one a := by
    change siegelMul a (siegelIdentity r) = a
    apply SiegelBlockMatrix.ext
    all_goals simp [siegelMul, siegelIdentity]
/-- Explicit block-multiplication unit laws for `siegelMul` and `siegelIdentity`. -/
@[scoped simp]
theorem siegelMul_siegelIdentity {r : ℕ} (g : SiegelBlockMatrix r) :
    siegelMul g (siegelIdentity r) = g ∧ siegelMul (siegelIdentity r) g = g :=
  ⟨instMonoidSiegelBlockMatrix.mul_one g, instMonoidSiegelBlockMatrix.one_mul g⟩
/-- Unipotent Hermitian translation `n(S) = [[1, S], [0, 1]]`. -/
def siegelTranslation {r : ℕ} (S : Matrix (Fin r) (Fin r) ℂ) : SiegelBlockMatrix r := ⟨1, S, 0, 1⟩
/-- Unitary Weyl inversion `J_r = [[0, 1], [-1, 0]]`. -/
def siegelInversion (r : ℕ) : SiegelBlockMatrix r := ⟨0, 1, -1, 0⟩
/-- Defining predicate for the split unitary group `U(r, r)` preserving `J_r`. -/
def IsUnitarySiegel {r : ℕ} (g : SiegelBlockMatrix r) : Prop :=
  (g.blockAᴴ * g.blockC).IsHermitian ∧ (g.blockBᴴ * g.blockD).IsHermitian ∧
    g.blockAᴴ * g.blockD - g.blockCᴴ * g.blockB = 1
/-- Closure of `IsUnitarySiegel` under block multiplication. -/
theorem isUnitarySiegel_mul {r : ℕ} {g₁ g₂ : SiegelBlockMatrix r}
    (hg₁ : IsUnitarySiegel g₁) (hg₂ : IsUnitarySiegel g₂) : IsUnitarySiegel (g₁ * g₂) := by
  let toSumBlock : SiegelBlockMatrix r → Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
    fun g ↦ Matrix.fromBlocks g.blockA g.blockB g.blockC g.blockD
  have toSumBlock_mul : toSumBlock (g₁ * g₂) = toSumBlock g₁ * toSumBlock g₂ := by
    change toSumBlock (siegelMul g₁ g₂) = _
    simp only [toSumBlock, fromBlocks_multiply]
    rfl
  let Jsum : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ := Matrix.fromBlocks 0 1 (-1) 0
  have hchar : ∀ g : SiegelBlockMatrix r,
      IsUnitarySiegel g ↔ (toSumBlock g)ᴴ * Jsum * toSumBlock g = Jsum := fun g ↦ by
    simp only [toSumBlock, Jsum, fromBlocks_conjTranspose, fromBlocks_multiply,
      mul_zero, mul_one, mul_neg, neg_mul, add_zero, zero_add, Matrix.fromBlocks_inj]
    refine ⟨fun ⟨hAC, hBD, hAD⟩ ↦ ?_, fun ⟨h11, h12, _, h22⟩ ↦ ?_⟩
    · have hCA : g.blockCᴴ * g.blockA = g.blockAᴴ * g.blockC := by
        simpa [conjTranspose_mul] using hAC.eq
      have hDB : g.blockDᴴ * g.blockB = g.blockBᴴ * g.blockD := by
        simpa [conjTranspose_mul] using hBD.eq
      have hDA : g.blockDᴴ * g.blockA - g.blockBᴴ * g.blockC = 1 := by
        simpa [conjTranspose_sub, conjTranspose_mul] using congrArg conjTranspose hAD
      refine ⟨by rw [hCA, neg_add_cancel], by rw [add_comm, ← sub_eq_add_neg, hAD], ?_,
        by rw [hDB, neg_add_cancel]⟩
      rw [← sub_eq_neg_add]
      simpa [neg_sub] using congrArg Neg.neg hDA
    · exact ⟨by simpa [IsHermitian, conjTranspose_mul] using neg_add_eq_zero.mp h11,
        by simpa [IsHermitian, conjTranspose_mul] using neg_add_eq_zero.mp h22,
        by rw [sub_eq_add_neg, add_comm, h12]⟩
  rw [hchar] at hg₁ hg₂ ⊢
  rw [toSumBlock_mul, conjTranspose_mul]
  calc
    (toSumBlock g₂)ᴴ * (toSumBlock g₁)ᴴ * Jsum * (toSumBlock g₁ * toSumBlock g₂)
      = (toSumBlock g₂)ᴴ * ((toSumBlock g₁)ᴴ * Jsum * toSumBlock g₁) * toSumBlock g₂ := by
          simp only [Matrix.mul_assoc]
    _ = Jsum := by rw [hg₁, hg₂]
/-- Translations `siegelTranslation S` (`Sᴴ = S`) and `siegelInversion r` lie in `U(r, r)`. -/
theorem isUnitarySiegel_generators {r : ℕ} {S : Matrix (Fin r) (Fin r) ℂ} (hS : S.IsHermitian) :
    IsUnitarySiegel (siegelTranslation S) ∧ IsUnitarySiegel (siegelInversion r) :=
  ⟨⟨by simp [siegelTranslation, isHermitian_zero],
    by simpa [siegelTranslation] using hS.conjTranspose, by simp [siegelTranslation]⟩,
   ⟨by simp [siegelInversion, isHermitian_zero],
    by simp [siegelInversion, isHermitian_zero], by simp [siegelInversion]⟩⟩
/-- Automorphy denominator matrix `C * Z + D`. -/
def siegelDenom {r : ℕ} (g : SiegelBlockMatrix r) (Z : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ := g.blockC * Z + g.blockD
/-- Guarded inverse `(C * Z + D)⁻¹` constructed from `IsUnit (siegelDenom g Z).det`. -/
def siegelDenomInv {r : ℕ} (g : SiegelBlockMatrix r) (Z : Matrix (Fin r) (Fin r) ℂ)
    (hdet : IsUnit (siegelDenom g Z).det) : Matrix (Fin r) (Fin r) ℂ :=
  ((Matrix.nonsingInvUnit (siegelDenom g Z) hdet)⁻¹ : (Matrix (Fin r) (Fin r) ℂ)ˣ).val
/-- Scalar parallel-weight-`w` automorphy factor `det(C * Z + D) ^ w`. -/
def automorphyFactor {r : ℕ} (w : ℕ) (g : SiegelBlockMatrix r) (Z : Matrix (Fin r) (Fin r) ℂ) :
    ℂ := (siegelDenom g Z).det ^ w
/-- Fractional-linear action `(A * Z + B) * (C * Z + D)⁻¹` guarded by `IsUnit (C * Z + D).det`. -/
def siegelAct {r : ℕ} (g : SiegelBlockMatrix r) (Z : Matrix (Fin r) (Fin r) ℂ)
    (hdet : IsUnit (siegelDenom g Z).det) : Matrix (Fin r) (Fin r) ℂ :=
  (g.blockA * Z + g.blockB) * siegelDenomInv g Z hdet
private theorem siegelDenom_mul_inv_cancel {r : ℕ} (g : SiegelBlockMatrix r)
    (Z : Matrix (Fin r) (Fin r) ℂ) (hdet : IsUnit (siegelDenom g Z).det) :
    siegelDenom g Z * siegelDenomInv g Z hdet = 1 ∧
      siegelDenomInv g Z hdet * siegelDenom g Z = 1 :=
  ⟨(Matrix.nonsingInvUnit (siegelDenom g Z) hdet).mul_inv,
   (Matrix.nonsingInvUnit (siegelDenom g Z) hdet).inv_mul⟩
/-- Skew-Hermitian denominator identity `(C Z + D)ᴴ (A Z + B) - (A Z + B)ᴴ (C Z + D) = Z - Zᴴ`. -/
theorem siegelDenom_skew_identity {r : ℕ} {g : SiegelBlockMatrix r} (hg : IsUnitarySiegel g)
    (Z : Matrix (Fin r) (Fin r) ℂ) :
    (siegelDenom g Z)ᴴ * (g.blockA * Z + g.blockB) -
      (g.blockA * Z + g.blockB)ᴴ * siegelDenom g Z = Z - Zᴴ := by
  rcases hg with ⟨hAC, hBD, hAD⟩
  have hDA : g.blockDᴴ * g.blockA - g.blockBᴴ * g.blockC = 1 := by
    simpa [conjTranspose_sub, conjTranspose_mul] using congrArg conjTranspose hAD
  have hCA : g.blockCᴴ * g.blockA = g.blockAᴴ * g.blockC := by
    simpa [conjTranspose_mul] using hAC.eq
  have hDB : g.blockDᴴ * g.blockB = g.blockBᴴ * g.blockD := by
    simpa [conjTranspose_mul] using hBD.eq
  unfold siegelDenom
  simp only [conjTranspose_add, conjTranspose_mul, add_mul, mul_add, Matrix.mul_assoc]
  have h1 : Zᴴ * (g.blockCᴴ * (g.blockA * Z)) = Zᴴ * (g.blockAᴴ * (g.blockC * Z)) := by
    rw [← Matrix.mul_assoc g.blockCᴴ, hCA, Matrix.mul_assoc g.blockAᴴ]
  have h2 : Zᴴ * (g.blockCᴴ * g.blockB) - Zᴴ * (g.blockAᴴ * g.blockD) = -Zᴴ := by
    rw [show Zᴴ * (g.blockCᴴ * g.blockB) - Zᴴ * (g.blockAᴴ * g.blockD) =
      -(Zᴴ * (g.blockAᴴ * g.blockD - g.blockCᴴ * g.blockB)) by simp [mul_sub], hAD, Matrix.mul_one]
  have h3 : g.blockDᴴ * (g.blockA * Z) - g.blockBᴴ * (g.blockC * Z) = Z := by
    rw [show g.blockDᴴ * (g.blockA * Z) - g.blockBᴴ * (g.blockC * Z) =
      (g.blockDᴴ * g.blockA - g.blockBᴴ * g.blockC) * Z by simp [sub_mul, mul_assoc],
      hDA, Matrix.one_mul]
  rw [h1, hDB, show (Zᴴ * (g.blockAᴴ * (g.blockC * Z)) + g.blockDᴴ * (g.blockA * Z) +
      (Zᴴ * (g.blockCᴴ * g.blockB) + g.blockBᴴ * g.blockD)) -
      (Zᴴ * (g.blockAᴴ * (g.blockC * Z)) + g.blockBᴴ * (g.blockC * Z) +
      (Zᴴ * (g.blockAᴴ * g.blockD) + g.blockBᴴ * g.blockD)) =
      (Zᴴ * (g.blockCᴴ * g.blockB) - Zᴴ * (g.blockAᴴ * g.blockD)) +
      (g.blockDᴴ * (g.blockA * Z) - g.blockBᴴ * (g.blockC * Z)) by abel, h2, h3]
  abel
/-- Automatic non-vanishing `IsUnit (siegelDenom g Z).det` for every `g ∈ U(r, r)` and `Z ∈ 𝓗_r`. -/
theorem isUnit_siegelDenom_det_of_upperHalf {r : ℕ} {g : SiegelBlockMatrix r}
    {Z : Matrix (Fin r) (Fin r) ℂ} (hg : IsUnitarySiegel g) (hZ : IsUpperHalfPoint Z) :
    IsUnit (siegelDenom g Z).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  by_contra hne
  set w := u - v
  have hker : siegelDenom g Z *ᵥ w = 0 := by rw [mulVec_sub, huv, sub_self]
  have hskew := congrArg (fun M ↦ star w ⬝ᵥ (M *ᵥ w)) (siegelDenom_skew_identity hg Z)
  have hlhs : star w ⬝ᵥ (((siegelDenom g Z)ᴴ * (g.blockA * Z + g.blockB) -
      (g.blockA * Z + g.blockB)ᴴ * siegelDenom g Z) *ᵥ w) = 0 := by
    rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, hker, mulVec_zero,
      dotProduct_zero, sub_zero, dotProduct_mulVec, ← Matrix.star_mulVec, hker, star_zero,
      zero_dotProduct]
  rw [hlhs, sub_conjTranspose_eq_two_I_smul_hermIm, smul_mulVec, dotProduct_smul,
    smul_eq_mul] at hskew
  have hquad : star w ⬝ᵥ (hermIm Z *ᵥ w) = 0 :=
    (mul_eq_zero.mp hskew.symm).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hpos : 0 < (star w ⬝ᵥ (hermIm Z *ᵥ w)).re := hZ.2.1.re_dotProduct_pos (sub_ne_zero.mpr hne)
  rw [hquad, zero_re] at hpos
  exact lt_irrefl 0 hpos
/-- Imaginary-part transformation `hermIm (g · Z) = ((C Z + D)⁻¹)ᴴ * hermIm Z * (C Z + D)⁻¹`. -/
theorem hermIm_siegelAct {r : ℕ} {g : SiegelBlockMatrix r} {Z : Matrix (Fin r) (Fin r) ℂ}
    (hg : IsUnitarySiegel g) (hdet : IsUnit (siegelDenom g Z).det) :
    hermIm (siegelAct g Z hdet) =
      (siegelDenomInv g Z hdet)ᴴ * hermIm Z * siegelDenomInv g Z hdet := by
  have hR := (siegelDenom_mul_inv_cancel g Z hdet).1
  have hLconj : (siegelDenomInv g Z hdet)ᴴ * (siegelDenom g Z)ᴴ = 1 := by
    simpa [conjTranspose_mul] using congrArg conjTranspose hR
  have hdiff : siegelAct g Z hdet - (siegelAct g Z hdet)ᴴ =
      (siegelDenomInv g Z hdet)ᴴ * (Z - Zᴴ) * siegelDenomInv g Z hdet := by
    calc
      siegelAct g Z hdet - (siegelAct g Z hdet)ᴴ
        = (siegelDenomInv g Z hdet)ᴴ * (siegelDenom g Z)ᴴ *
            ((g.blockA * Z + g.blockB) * siegelDenomInv g Z hdet) -
            (siegelDenomInv g Z hdet)ᴴ * (g.blockA * Z + g.blockB)ᴴ *
              (siegelDenom g Z * siegelDenomInv g Z hdet) := by
          simp [siegelAct, conjTranspose_mul, hLconj, hR]
      _ = (siegelDenomInv g Z hdet)ᴴ * ((siegelDenom g Z)ᴴ * (g.blockA * Z + g.blockB) -
            (g.blockA * Z + g.blockB)ᴴ * siegelDenom g Z) * siegelDenomInv g Z hdet := by
          simp [sub_mul, mul_sub, Matrix.mul_assoc]
      _ = (siegelDenomInv g Z hdet)ᴴ * (Z - Zᴴ) * siegelDenomInv g Z hdet := by
          rw [siegelDenom_skew_identity hg Z]
  rw [hermIm, hdiff]
  simp only [hermIm, Matrix.mul_smul, Matrix.smul_mul]
/-- `U(r, r)` preserves the Hermitian upper half-space `𝓗_r`. -/
theorem isUpperHalfPoint_siegelAct {r : ℕ} {g : SiegelBlockMatrix r}
    {Z : Matrix (Fin r) (Fin r) ℂ} (hg : IsUnitarySiegel g) (hZ : IsUpperHalfPoint Z)
    (hdet : IsUnit (siegelDenom g Z).det) : IsUpperHalfPoint (siegelAct g Z hdet) := by
  rw [isUpperHalfPoint_iff_posDef, hermIm_siegelAct hg hdet]
  set MinvU := (Matrix.nonsingInvUnit (siegelDenom g Z) hdet)⁻¹
  exact ⟨hZ.1, (MinvU.isUnit.posDef_star_left_conjugate_iff).mpr hZ.2.1⟩
/-- Matrix automorphy denominator cocycle `siegelDenom (g₁ * g₂) Z = ...`. -/
theorem siegelDenom_mul {r : ℕ} (g₁ g₂ : SiegelBlockMatrix r) (Z : Matrix (Fin r) (Fin r) ℂ)
    (hdet₂ : IsUnit (siegelDenom g₂ Z).det) :
    siegelDenom (g₁ * g₂) Z = siegelDenom g₁ (siegelAct g₂ Z hdet₂) * siegelDenom g₂ Z := by
  have hstep : siegelDenom (g₁ * g₂) Z =
      g₁.blockC * (g₂.blockA * Z + g₂.blockB) + g₁.blockD * siegelDenom g₂ Z := by
    change (g₁.blockC * g₂.blockA + g₁.blockD * g₂.blockC) * Z +
      (g₁.blockC * g₂.blockB + g₁.blockD * g₂.blockD) = _
    simp only [siegelDenom, add_mul, mul_add, Matrix.mul_assoc]
    abel
  rw [hstep, ← Matrix.mul_one (g₁.blockC * (g₂.blockA * Z + g₂.blockB)),
    ← (siegelDenom_mul_inv_cancel g₂ Z hdet₂).2]
  simp only [siegelDenom, siegelAct, add_mul, Matrix.mul_assoc]
/-- Scalar parallel-weight-`w` automorphy cocycle identity. -/
theorem automorphyFactor_mul {r : ℕ} (w : ℕ) (g₁ g₂ : SiegelBlockMatrix r)
    (Z : Matrix (Fin r) (Fin r) ℂ) (hdet₂ : IsUnit (siegelDenom g₂ Z).det) :
    automorphyFactor w (g₁ * g₂) Z =
      automorphyFactor w g₁ (siegelAct g₂ Z hdet₂) * automorphyFactor w g₂ Z := by
  rw [automorphyFactor, automorphyFactor, automorphyFactor, siegelDenom_mul g₁ g₂ Z hdet₂,
    det_mul, mul_pow]
/-- Action of `siegelTranslation S` simplifies to `Z + S`. -/
@[scoped simp]
theorem siegelAct_translation {r : ℕ} (S Z : Matrix (Fin r) (Fin r) ℂ)
    (hdet : IsUnit (siegelDenom (siegelTranslation S) Z).det) :
    siegelAct (siegelTranslation S) Z hdet = Z + S := by
  have hmul := (siegelDenom_mul_inv_cancel (siegelTranslation S) Z hdet).1
  have hM : siegelDenom (siegelTranslation S) Z = 1 := by simp [siegelDenom, siegelTranslation]
  rw [hM, Matrix.one_mul] at hmul
  change ((1 : Matrix (Fin r) (Fin r) ℂ) * Z + S) *
    siegelDenomInv (siegelTranslation S) Z hdet = Z + S
  rw [hmul, Matrix.one_mul, Matrix.mul_one]

/-! ### 3. Unitary Quotient Cohomology, Canonical Hodge Bidegrees, and Parity Laws -/

/-- Canonical `(r * q, r * q)` signed Hodge bidegree of a genus-`r` Kudla cycle. -/
def hodgeBidegreeCycle (r q : ℕ) : ℤ × ℤ := ((r * q : ℤ), (r * q : ℤ))
/-- Signed complementary `(p * q - r * q, p * q - r * q)` Hodge bidegree of test forms. -/
def hodgeBidegreeTest (p q r : ℕ) : ℤ × ℤ := ((p * q : ℤ) - (r * q : ℤ), (p * q : ℤ) - (r * q : ℤ))
/-- Nonnegativity and exact complementary Hodge bidegree sum under `r * q ≤ p * q`. -/
theorem hodgeBidegree_complementary_sum {p q r : ℕ} (hrq : r * q ≤ p * q) :
    0 ≤ (hodgeBidegreeTest p q r).1 ∧
      (hodgeBidegreeTest p q r).1 + (hodgeBidegreeCycle r q).1 = (p * q : ℤ) ∧
      (hodgeBidegreeTest p q r).2 + (hodgeBidegreeCycle r q).2 = (p * q : ℤ) := by
  dsimp [hodgeBidegreeTest, hodgeBidegreeCycle]
  exact ⟨by omega, by ring, by ring⟩
/-- Additivity of Kudla-cycle Hodge bidegrees under cup-product intersection `(r₁ + r₂) * q`. -/
@[scoped simp]
theorem hodgeBidegreeCycle_add (r₁ r₂ q : ℕ) :
    hodgeBidegreeCycle (r₁ + r₂) q =
      ((hodgeBidegreeCycle r₁ q).1 + (hodgeBidegreeCycle r₂ q).1,
       (hodgeBidegreeCycle r₁ q).2 + (hodgeBidegreeCycle r₂ q).2) := by
  simp [hodgeBidegreeCycle, add_mul]
/-- Standard signature-`(p, q)` Hermitian form `diag(+1, ..., +1, -1, ..., -1)` on `ℂ^{p + q}`. -/
def signatureMatrix (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℂ :=
  Matrix.diagonal fun i ↦ if i.val < p then 1 else -1
/-- Sesquilinear `r × r` moment matrix `(1 / 2) • (Xᴴ * H * X)` of an `r`-tuple `X`. -/
def momentMatrix {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (X : Matrix (Fin m) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ := (1 / 2 : ℂ) • (Xᴴ * H * X)
/-- Both `signatureMatrix p q` and its induced `momentMatrix` are Hermitian. -/
theorem isHermitian_signature_moment {p q r : ℕ} (X : Matrix (Fin (p + q)) (Fin r) ℂ) :
    (signatureMatrix p q).IsHermitian ∧ (momentMatrix (signatureMatrix p q) X).IsHermitian := by
  have hsig : (signatureMatrix p q).IsHermitian := Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      by_cases hp : i.val < p
      · simp [signatureMatrix, hp]
      · simp [signatureMatrix, hp]
    · simp [signatureMatrix, hij, Ne.symm hij]
  refine ⟨hsig, ?_⟩
  rw [IsHermitian, momentMatrix, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hsig.eq, show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp,
    ← Matrix.mul_assoc]
/-- Any `r`-tuple `X` orthogonal to the basepoint negative `q`-plane has `PosSemidef` moment. -/
theorem posSemidef_momentMatrix_of_posOrthogonal {p q r : ℕ}
    {X : Matrix (Fin (p + q)) (Fin r) ℂ}
    (horth : ∀ (i : Fin (p + q)) (j : Fin r), p ≤ i.val → X i j = 0) :
    (momentMatrix (signatureMatrix p q) X).PosSemidef := by
  have hprod : signatureMatrix p q * X = X := Matrix.ext fun i j ↦ by
    rw [signatureMatrix, diagonal_mul]
    by_cases hp : i.val < p
    · simp [hp]
    · simp [hp, horth i j (Nat.le_of_not_lt hp)]
  have hmom : momentMatrix (signatureMatrix p q) X = (1 / 2 : ℝ) • (Xᴴ * X) := by
    rw [momentMatrix, Matrix.mul_assoc, hprod]
    exact Matrix.ext fun i j ↦ by simp [Complex.real_smul]
  exact hmom ▸ (posSemidef_conjTranspose_mul_self X).smul (by positivity : (0 : ℝ) ≤ 1 / 2)
/-- Negative-diagonal obstruction to `PosSemidef`: if `(M j₀ j₀).re < 0`, then `¬ M.PosSemidef`. -/
theorem not_posSemidef_of_diag_re_neg {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ}
    (j₀ : Fin r) (hneg : (M j₀ j₀).re < 0) : ¬ M.PosSemidef := fun hpsd ↦ by
  have hnonneg : 0 ≤ (M j₀ j₀).re := (Complex.nonneg_iff.mp hpsd.diag_nonneg).1
  linarith
/-- Cohomological and Hodge invariants of a unitary quotient `X_Γ = Γ \ D_{p, q}`. -/
structure UnitaryHodgeQuotient (p q formDim : ℕ) where
  /-- Positive integer Hirzebruch proportionality multiplicity `ν_Γ ≥ 1`. -/
  hirzebruchMult : ℕ
  /-- Bigraded Hodge diamond `h^{a, b}(X_Γ)` for `0 ≤ a, b ≤ p * q`. -/
  hodgeMatrix : Matrix (Fin (p * q + 1)) (Fin (p * q + 1)) ℕ
  /-- Exterior derivative matrix `d_{X_Γ}` on cochains. -/
  diffMat : Matrix (Fin formDim) (Fin formDim) ℂ
  /-- Exterior derivative matrix `d_c` on compactly supported test cochains. -/
  compactDiffMat : Matrix (Fin formDim) (Fin formDim) ℂ
  /-- Wedge-integration bilinear pairing matrix `∫_{X_Γ} η ∧ ω`. -/
  pairingMat : Matrix (Fin formDim) (Fin formDim) ℂ
  /-- Cochain representative of the invariant tautological Kähler power `c₁(𝓛∨)^{r q}`. -/
  kahlerRep : Fin formDim → ℂ
/-- Total degree-`k` Betti number `b_k(X_Γ) = ∑_{a + b = k} h^{a, b}(X_Γ)`. -/
def bettiNumber {p q formDim : ℕ} (Q : UnitaryHodgeQuotient p q formDim) (k : ℕ) : ℕ :=
  ∑ a : Fin (p * q + 1), ∑ b : Fin (p * q + 1), if a.val + b.val = k then Q.hodgeMatrix a b else 0
/-- Topological Euler characteristic `χ(X_Γ) = ∑_{k = 0}^{2 p q} (-1)^k b_k(X_Γ)`. -/
def eulerCharacteristic {p q formDim : ℕ} (Q : UnitaryHodgeQuotient p q formDim) : ℤ :=
  ∑ k ∈ Finset.range (2 * (p * q) + 1), (-1 : ℤ) ^ k * (bettiNumber Q k : ℤ)
/-- Hodge symmetry, Poincaré duality, and Hirzebruch proportionality consistency predicate. -/
def IsHodgeEulerConsistent {p q formDim : ℕ} (Q : UnitaryHodgeQuotient p q formDim) : Prop :=
  1 ≤ Q.hirzebruchMult ∧ Q.hodgeMatrixᵀ = Q.hodgeMatrix ∧
    (∀ a b : Fin (p * q + 1), Q.hodgeMatrix a.rev b.rev = Q.hodgeMatrix a b) ∧
    eulerCharacteristic Q =
      (-1 : ℤ) ^ (p * q) * (Q.hirzebruchMult : ℤ) * (Nat.choose (p + q) q : ℤ)
/-- Every odd Betti number `b_k(X_Γ)` (`Odd k`) of a Hodge-consistent unitary quotient is even. -/
theorem even_bettiNumber_of_odd {p q formDim : ℕ} {Q : UnitaryHodgeQuotient p q formDim}
    (hQ : IsHodgeEulerConsistent Q) {k : ℕ} (hk : Odd k) : Even (bettiNumber Q k) := by
  have hsymm : ∀ a b : Fin (p * q + 1), Q.hodgeMatrix b a = Q.hodgeMatrix a b := fun a b ↦
    congrFun (congrFun hQ.2.1 a) b
  let lowerSum : ℕ := ∑ a : Fin (p * q + 1), ∑ b : Fin (p * q + 1),
    if a.val + b.val = k ∧ a < b then Q.hodgeMatrix a b else 0
  let upperSum : ℕ := ∑ a : Fin (p * q + 1), ∑ b : Fin (p * q + 1),
    if a.val + b.val = k ∧ b < a then Q.hodgeMatrix a b else 0
  have hsplit : bettiNumber Q k = lowerSum + upperSum := by
    simp only [bettiNumber, lowerSum, upperSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a.val + b.val = k
    · rcases lt_trichotomy a b with hlt | heq | hgt
      · simp [hab, hlt, not_lt.mpr (le_of_lt hlt)]
      · rcases hk with ⟨m, hm⟩
        exact absurd (heq ▸ hab) (by omega)
      · simp [hab, hgt, not_lt.mpr (le_of_lt hgt)]
    · simp [hab]
  have heq_sums : upperSum = lowerSum := by
    simp only [upperSum, lowerSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hc : a.val + b.val = k ∧ a < b
    · simp [hc, show b.val + a.val = k ∧ a < b from ⟨by omega, hc.2⟩, hsymm b a]
    · simp [hc, show ¬ (b.val + a.val = k ∧ a < b) from fun h ↦ hc ⟨by omega, h.2⟩]
  rw [hsplit, heq_sums]
  exact ⟨lowerSum, rfl⟩
/-- Compact-dual Euler factor `choose (p + q) q` divides `eulerCharacteristic Q ≠ 0`. -/
theorem compactDualEuler_dvd_eulerCharacteristic {p q formDim : ℕ}
    {Q : UnitaryHodgeQuotient p q formDim} (hQ : IsHodgeEulerConsistent Q) :
    ((Nat.choose (p + q) q : ℤ) ∣ eulerCharacteristic Q) ∧ eulerCharacteristic Q ≠ 0 := by
  have hmult_pos : 0 < Q.hirzebruchMult := hQ.1
  have hfac : eulerCharacteristic Q =
      (Nat.choose (p + q) q : ℤ) * ((-1 : ℤ) ^ (p * q) * (Q.hirzebruchMult : ℤ)) := by
    rw [hQ.2.2.2]
    ring
  refine ⟨⟨(-1 : ℤ) ^ (p * q) * (Q.hirzebruchMult : ℤ), hfac⟩, ?_⟩
  rw [hQ.2.2.2]
  exact mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmult_pos)))
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_left q p))))
/-- Differential cochain complex and graded Stokes compatibility predicate on `Q`. -/
def IsStokesCochainQuotient {p q formDim : ℕ} (Q : UnitaryHodgeQuotient p q formDim) : Prop :=
  Q.diffMat * Q.diffMat = 0 ∧ Q.compactDiffMat * Q.compactDiffMat = 0 ∧
    Q.compactDiffMatᵀ * Q.pairingMat + Q.pairingMat * Q.diffMat = 0 ∧ Q.diffMat *ᵥ Q.kahlerRep = 0
/-- Wedge-integration pairing `∫_{X_Γ} η ∧ ω = η ⬝ᵥ (P *ᵥ ω)`. -/
def wedgeIntegral {p q formDim : ℕ} (Q : UnitaryHodgeQuotient p q formDim)
    (η ω : Fin formDim → ℂ) : ℂ := η ⬝ᵥ (Q.pairingMat *ᵥ ω)
/-- Graded Stokes identity `∫ (d_c α) ∧ ψ + ∫ α ∧ (d ψ) = 0`. -/
theorem stokes_wedgeIntegral_add_eq_zero {p q formDim : ℕ}
    {Q : UnitaryHodgeQuotient p q formDim} (hQ : IsStokesCochainQuotient Q)
    (α ψ : Fin formDim → ℂ) :
    wedgeIntegral Q (Q.compactDiffMat *ᵥ α) ψ + wedgeIntegral Q α (Q.diffMat *ᵥ ψ) = 0 := by
  unfold wedgeIntegral
  rw [← vecMul_transpose, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec, mulVec_mulVec,
    ← dotProduct_add, ← add_mulVec, hQ.2.2.1, zero_mulVec, dotProduct_zero]
/-- Pairing a closed compactly supported form (`d_c η = 0`) against an exact cochain vanishes. -/
theorem wedgeIntegral_exact_right_eq_zero {p q formDim : ℕ}
    {Q : UnitaryHodgeQuotient p q formDim} (hQ : IsStokesCochainQuotient Q)
    {η : Fin formDim → ℂ} (hη : Q.compactDiffMat *ᵥ η = 0) (ψ : Fin formDim → ℂ) :
    wedgeIntegral Q η (Q.diffMat *ᵥ ψ) = 0 := by
  simpa [wedgeIntegral, hη] using stokes_wedgeIntegral_add_eq_zero hQ η ψ
/-- Pairing an exact compactly supported coboundary (`d_c α`) against a closed form vanishes. -/
theorem wedgeIntegral_exact_left_eq_zero {p q formDim : ℕ}
    {Q : UnitaryHodgeQuotient p q formDim} (hQ : IsStokesCochainQuotient Q)
    (α : Fin formDim → ℂ) {ω : Fin formDim → ℂ} (hω : Q.diffMat *ᵥ ω = 0) :
    wedgeIntegral Q (Q.compactDiffMat *ᵥ α) ω = 0 := by
  simpa [wedgeIntegral, hω] using stokes_wedgeIntegral_add_eq_zero hQ α ω
/-- Quotient compactly supported cohomology module `ker(d_c) / im(d_c)`. -/
def compactCohomologyModule {p q formDim : ℕ} (Q : UnitaryHodgeQuotient p q formDim) : Type :=
  LinearMap.ker Q.compactDiffMat.mulVecLin ⧸
    (LinearMap.range Q.compactDiffMat.mulVecLin).comap
      (LinearMap.ker Q.compactDiffMat.mulVecLin).subtype
/-- Scoped `AddCommGroup` instance on `compactCohomologyModule Q`. -/
scoped instance instAddCommGroupCompactCohomology {p q formDim : ℕ}
    (Q : UnitaryHodgeQuotient p q formDim) : AddCommGroup (compactCohomologyModule Q) :=
  Submodule.Quotient.addCommGroup _
/-- Scoped `Module ℂ` instance on `compactCohomologyModule Q`. -/
scoped instance instModuleCompactCohomology {p q formDim : ℕ}
    (Q : UnitaryHodgeQuotient p q formDim) : Module ℂ (compactCohomologyModule Q) :=
  Submodule.Quotient.module _

/-! ### 4. Lattice Theta Kernel, Gauge Invariance, Holomorphy, and Fourier Expansion -/

/-- Holomorphic Siegel Fourier monomial `q^β(Z) = exp(2 π i tr(β * Z))`. -/
def fourierMonomial {r : ℕ} (β Z : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β * Z).trace)
/-- Constant-mode evaluation `q^0(Z) = 1`. -/
@[scoped simp]
theorem fourierMonomial_zero_left {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) :
    fourierMonomial 0 Z = 1 := by simp [fourierMonomial]
/-- Cartesian separation `q^β(Z) = exp(2 π i tr(β X)) * exp(-2 π tr(β Y))`. -/
theorem fourierMonomial_eq_re_mul_im {r : ℕ} (β Z : Matrix (Fin r) (Fin r) ℂ) :
    fourierMonomial β Z =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β * hermRe Z).trace) *
        Complex.exp (-2 * (Real.pi : ℂ) * (β * hermIm Z).trace) := by
  rw [fourierMonomial, ← Complex.exp_add]
  congr 1
  conv_lhs => rw [← hermRe_add_I_smul_hermIm Z]
  rw [mul_add, trace_add, Matrix.mul_smul, trace_smul, smul_eq_mul]
  linear_combination 2 * (Real.pi : ℂ) * (β * hermIm Z).trace * Complex.I_mul_I
/-- Block-diagonal factorization `q^B(diag(Z₁, Z₂)) = q^{B₁₁}(Z₁) * q^{B₂₂}(Z₂)`. -/
theorem fourierMonomial_blockDiagEmbed {r₁ r₂ : ℕ} (B : Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℂ)
    (Z₁ : Matrix (Fin r₁) (Fin r₁) ℂ) (Z₂ : Matrix (Fin r₂) (Fin r₂) ℂ) :
    fourierMonomial B (blockDiagEmbed Z₁ Z₂) =
      fourierMonomial (upperLeftBlock B) Z₁ * fourierMonomial (lowerRightBlock B) Z₂ := by
  rw [fourierMonomial, trace_mul_blockDiagEmbed, mul_add, Complex.exp_add]
  rfl
/-- Directional Wirtinger Cauchy–Riemann operator `(1 / 2) * (∂_u + i ∂_v)` along `H`. -/
def cauchyRiemannOp {r : ℕ} (F : Matrix (Fin r) (Fin r) ℂ → ℂ)
    (Z H : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  (1 / 2 : ℂ) * (deriv (fun u : ℝ ↦ F (Z + (u : ℂ) • H)) 0 +
    Complex.I * deriv (fun v : ℝ ↦ F (Z + ((v : ℂ) * Complex.I) • H)) 0)
/-- Complex-line differentiability implies `cauchyRiemannOp F Z H = 0`. -/
theorem cauchyRiemannOp_eq_zero_of_differentiableAt {r : ℕ}
    {F : Matrix (Fin r) (Fin r) ℂ → ℂ} {Z H : Matrix (Fin r) (Fin r) ℂ}
    (hdiff : DifferentiableAt ℂ (fun t : ℂ ↦ F (Z + t • H)) 0) :
    cauchyRiemannOp F Z H = 0 := by
  let g : ℂ → ℂ := fun t ↦ F (Z + t • H)
  have hu : HasDerivAt (fun u : ℝ ↦ g (u : ℂ)) (deriv g 0) 0 :=
    (show HasDerivAt g (deriv g 0) ↑(0 : ℝ) from Complex.ofReal_zero ▸ hdiff.hasDerivAt).comp_ofReal
  have hidI : HasDerivAt (fun w : ℂ ↦ w * Complex.I) Complex.I 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).mul_const Complex.I
  have hgat : HasDerivAt g (deriv g 0) ((0 : ℂ) * Complex.I) := by
    rw [zero_mul]
    exact hdiff.hasDerivAt
  have hv : HasDerivAt (fun v : ℝ ↦ g ((v : ℂ) * Complex.I)) (deriv g 0 * Complex.I) 0 := by
    have hgI : HasDerivAt (fun w : ℂ ↦ g (w * Complex.I)) (deriv g 0 * Complex.I) ↑(0 : ℝ) := by
      rw [Complex.ofReal_zero]
      exact HasDerivAt.comp (0 : ℂ) hgat hidI
    exact hgI.comp_ofReal
  change (1 / 2 : ℂ) * (deriv (fun u : ℝ ↦ g (u : ℂ)) 0 +
    Complex.I * deriv (fun v : ℝ ↦ g ((v : ℂ) * Complex.I)) 0) = 0
  rw [hu.deriv, hv.deriv]
  linear_combination (1 / 2 : ℂ) * deriv g 0 * Complex.I_mul_I
/-- Complex-line differentiability of `Z ↦ fourierMonomial β Z`. -/
theorem differentiable_line_fourierMonomial {r : ℕ} (β Z H : Matrix (Fin r) (Fin r) ℂ) :
    Differentiable ℂ (fun t : ℂ ↦ fourierMonomial β (Z + t • H)) := by
  have hlin : (fun t : ℂ ↦ fourierMonomial β (Z + t • H)) =
      fun t : ℂ ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((β * Z).trace + t * (β * H).trace)) :=
    funext fun t ↦ by simp [fourierMonomial, mul_add, trace_add, trace_smul]
  rw [hlin]
  fun_prop
/-- Kudla–Millson Schwartz theta kernel on `X_Γ = Γ \ D_{p, q}` at genus `r`. -/
structure KudlaThetaKernel (p q r formDim numModes : ℕ) where
  /-- Lattice `r`-tuple vectors in `ℂ^{p + q}` indexing the theta modes. -/
  latticeVecs : Fin numModes → Matrix (Fin (p + q)) (Fin r) ℂ
  /-- Closed `(r q, r q)`-cochain representatives of special cycles per mode. -/
  cycleCochain : Fin numModes → Fin formDim → ℂ
  /-- Degree-`(2 r q - 1)` transgression primitives `τ_k` per mode. -/
  transgressionCochain : Fin numModes → Fin formDim → ℂ
  /-- Complex slope governing the `Y`-dependence of the transgression primitive per mode. -/
  transgressionScale : Fin numModes → ℂ
/-- Hermitian `r × r` moment matrix `β_k = (1 / 2) • X_kᴴ H_{p, q} X_k` of mode `k`. -/
def kernelMoment {p q r formDim numModes : ℕ}
    (K : KudlaThetaKernel p q r formDim numModes) (k : Fin numModes) :
    Matrix (Fin r) (Fin r) ℂ := momentMatrix (signatureMatrix p q) (K.latticeVecs k)
/-- Every mode moment matrix `kernelMoment K k` is Hermitian. -/
theorem isHermitian_kernelMoment {p q r formDim numModes : ℕ}
    (K : KudlaThetaKernel p q r formDim numModes) (k : Fin numModes) :
    (kernelMoment K k).IsHermitian := (isHermitian_signature_moment (K.latticeVecs k)).2
/-- Smooth `Y`-dependent Kudla–Millson transgression cochain `ψ_k(Y)` at mode `k`. -/
def kmTransgressionVal {p q r formDim numModes : ℕ} (K : KudlaThetaKernel p q r formDim numModes)
    (Y : Matrix (Fin r) (Fin r) ℂ) (k : Fin numModes) : Fin formDim → ℂ :=
  ((K.transgressionScale k * Y.trace + 1) * Complex.exp (-Y.trace)) • K.transgressionCochain k
/-- `k`-th `Y`-dependent theta mode cochain `θ_k(Y) = exp(-2 π tr(β_k Y)) • c_k + d(ψ_k(Y))`. -/
def thetaModeCochain {p q r formDim numModes : ℕ} (Q : UnitaryHodgeQuotient p q formDim)
    (K : KudlaThetaKernel p q r formDim numModes) (Y : Matrix (Fin r) (Fin r) ℂ)
    (k : Fin numModes) : Fin formDim → ℂ :=
  Complex.exp (-2 * (Real.pi : ℂ) * (kernelMoment K k * Y).trace) • K.cycleCochain k +
    Q.diffMat *ᵥ kmTransgressionVal K Y k
/-- Boundary evaluation of `kmTransgressionVal` and `thetaModeCochain` at `Y = 0`. -/
@[scoped simp]
theorem thetaModeCochain_zero {p q r formDim numModes : ℕ} (Q : UnitaryHodgeQuotient p q formDim)
    (K : KudlaThetaKernel p q r formDim numModes) (k : Fin numModes) :
    kmTransgressionVal K 0 k = K.transgressionCochain k ∧
      thetaModeCochain Q K 0 k = K.cycleCochain k + Q.diffMat *ᵥ K.transgressionCochain k :=
  ⟨by simp [kmTransgressionVal], by simp [thetaModeCochain, kmTransgressionVal]⟩
/-- Kudla–Millson theta differential form `θ(Z, φ_{KM, r})` on `X_Γ`. -/
def thetaKernelForm {p q r formDim numModes : ℕ} (Q : UnitaryHodgeQuotient p q formDim)
    (K : KudlaThetaKernel p q r formDim numModes) (Z : Matrix (Fin r) (Fin r) ℂ) :
    Fin formDim → ℂ :=
  ∑ k : Fin numModes,
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (kernelMoment K k * hermRe Z).trace) •
      thetaModeCochain Q K (hermIm Z) k
/-- Aggregated special-cycle `(r q, r q)`-cochain `Z(β) = ∑_{β_k = β} cycleCochain k`. -/
def specialCycleCochain {p q r formDim numModes : ℕ}
    (K : KudlaThetaKernel p q r formDim numModes) (β : Matrix (Fin r) (Fin r) ℂ) :
    Fin formDim → ℂ :=
  ∑ k : Fin numModes, if kernelMoment K k = β then K.cycleCochain k else 0
/-- Cup-product / Poincaré duality pairing `⟨η, Z(β)⟩` of a test form `η` with `Z(β)`. -/
def cupPairingCycle {p q r formDim numModes : ℕ} (Q : UnitaryHodgeQuotient p q formDim)
    (K : KudlaThetaKernel p q r formDim numModes) (η : Fin formDim → ℂ)
    (β : Matrix (Fin r) (Fin r) ℂ) : ℂ := wedgeIntegral Q η (specialCycleCochain K β)
/-- Finite support of Hermitian moment matrices realized by `K`. -/
def momentSupport {p q r formDim numModes : ℕ}
    (K : KudlaThetaKernel p q r formDim numModes) : Finset (Matrix (Fin r) (Fin r) ℂ) :=
  Finset.univ.image (kernelMoment K)
/-- Paired Kudla–Millson generating integral `I_{KM}(Z, η) = ∫_{X_Γ} η ∧ θ(Z, φ_{KM, r})`. -/
def kmGeneratingIntegral {p q r formDim numModes : ℕ} (Q : UnitaryHodgeQuotient p q formDim)
    (K : KudlaThetaKernel p q r formDim numModes) (Z : Matrix (Fin r) (Fin r) ℂ)
    (η : Fin formDim → ℂ) : ℂ := wedgeIntegral Q η (thetaKernelForm Q K Z)
/-- Geometric Kudla–Millson Schwartz kernel predicate. -/
def IsKudlaMillsonKernel {p q r formDim numModes : ℕ}
    (Q : UnitaryHodgeQuotient p q formDim) (K : KudlaThetaKernel p q r formDim numModes) : Prop :=
  r * q ≤ p * q ∧ (∀ k : Fin numModes, Q.diffMat *ᵥ K.cycleCochain k = 0) ∧
    (∀ k : Fin numModes, ¬ (kernelMoment K k).PosSemidef →
      ∃ ξ : Fin formDim → ℂ, K.cycleCochain k = Q.diffMat *ᵥ ξ) ∧
    (∃ ξ₀ : Fin formDim → ℂ, specialCycleCochain K 0 - Q.kahlerRep = Q.diffMat *ᵥ ξ₀)
/-- Closedness `d_{X_Γ} θ(Z, φ_{KM, r}) = 0` of the Kudla–Millson theta form. -/
theorem diffMat_thetaKernelForm_eq_zero {p q r formDim numModes : ℕ}
    {Q : UnitaryHodgeQuotient p q formDim} {K : KudlaThetaKernel p q r formDim numModes}
    (hQ : IsStokesCochainQuotient Q) (hK : IsKudlaMillsonKernel Q K)
    (Z : Matrix (Fin r) (Fin r) ℂ) : Q.diffMat *ᵥ thetaKernelForm Q K Z = 0 := by
  rw [thetaKernelForm, mulVec_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [mulVec_smul, thetaModeCochain, mulVec_add, mulVec_smul, hK.2.1 k, smul_zero, zero_add,
      mulVec_mulVec, hQ.1, zero_mulVec, smul_zero]
/-- Compactly supported coboundary gauge invariance `I_{KM}(Z, η + d_c α) = I_{KM}(Z, η)`. -/
theorem kmGeneratingIntegral_coboundary_invariant {p q r formDim numModes : ℕ}
    {Q : UnitaryHodgeQuotient p q formDim} {K : KudlaThetaKernel p q r formDim numModes}
    (hQ : IsStokesCochainQuotient Q) (hK : IsKudlaMillsonKernel Q K)
    (Z : Matrix (Fin r) (Fin r) ℂ) (η α : Fin formDim → ℂ) :
    kmGeneratingIntegral Q K Z (η + Q.compactDiffMat *ᵥ α) = kmGeneratingIntegral Q K Z η := by
  rw [kmGeneratingIntegral, wedgeIntegral, add_dotProduct,
    show (Q.compactDiffMat *ᵥ α) ⬝ᵥ (Q.pairingMat *ᵥ thetaKernelForm Q K Z) = 0 from
      wedgeIntegral_exact_left_eq_zero hQ α (diffMat_thetaKernelForm_eq_zero hQ hK Z), add_zero]
  rfl
/-- Homotopy transgression gauge invariance for closed compactly supported forms `η`. -/
theorem kmGeneratingIntegral_transgression_inv {p q r formDim numModes : ℕ}
    {Q : UnitaryHodgeQuotient p q formDim} (hQ : IsStokesCochainQuotient Q)
    (K : KudlaThetaKernel p q r formDim numModes) (τ' : Fin numModes → Fin formDim → ℂ)
    (s' : Fin numModes → ℂ) (Z : Matrix (Fin r) (Fin r) ℂ) {η : Fin formDim → ℂ}
    (hη : Q.compactDiffMat *ᵥ η = 0) :
    kmGeneratingIntegral Q ⟨K.latticeVecs, K.cycleCochain, τ', s'⟩ Z η =
      kmGeneratingIntegral Q K Z η := by
  unfold kmGeneratingIntegral thetaKernelForm wedgeIntegral
  rw [mulVec_sum, mulVec_sum, dotProduct_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hkm : kernelMoment ⟨K.latticeVecs, K.cycleCochain, τ', s'⟩ k = kernelMoment K k := rfl
  simp only [mulVec_smul, dotProduct_smul, smul_eq_mul, thetaModeCochain, hkm,
    mulVec_add, dotProduct_add]
  rw [show η ⬝ᵥ (Q.pairingMat *ᵥ (Q.diffMat *ᵥ
      kmTransgressionVal ⟨K.latticeVecs, K.cycleCochain, τ', s'⟩ (hermIm Z) k)) = 0 from
      wedgeIntegral_exact_right_eq_zero hQ hη _,
    show η ⬝ᵥ (Q.pairingMat *ᵥ (Q.diffMat *ᵥ kmTransgressionVal K (hermIm Z) k)) = 0 from
      wedgeIntegral_exact_right_eq_zero hQ hη _, add_zero]
/-- Induced `ℂ`-linear functional `[η] ↦ I_{KM}(Z, [η])` on `compactCohomologyModule Q`. -/
def kmCohomologyFunctional {p q r formDim numModes : ℕ}
    {Q : UnitaryHodgeQuotient p q formDim} {K : KudlaThetaKernel p q r formDim numModes}
    (hQ : IsStokesCochainQuotient Q) (hK : IsKudlaMillsonKernel Q K)
    (Z : Matrix (Fin r) (Fin r) ℂ) : compactCohomologyModule Q →ₗ[ℂ] ℂ :=
  Submodule.liftQ _
    { toFun := fun η ↦ kmGeneratingIntegral Q K Z η.1
      map_add' := fun _ _ ↦ by simp [kmGeneratingIntegral, wedgeIntegral, add_dotProduct]
      map_smul' := fun _ _ ↦ by simp [kmGeneratingIntegral, wedgeIntegral] }
    (fun η ⟨α, hα⟩ ↦ by
      change kmGeneratingIntegral Q K Z η.1 = 0
      rw [show η.1 = Q.compactDiffMat *ᵥ α by simpa [Matrix.mulVecLin_apply] using hα.symm]
      exact wedgeIntegral_exact_left_eq_zero hQ α (diffMat_thetaKernelForm_eq_zero hQ hK Z))
/-- Evaluation of `kmCohomologyFunctional` on a closed representative `η ∈ ker(d_c)`. -/
@[scoped simp]
theorem kmCohomologyFunctional_mk {p q r formDim numModes : ℕ}
    {Q : UnitaryHodgeQuotient p q formDim} {K : KudlaThetaKernel p q r formDim numModes}
    (hQ : IsStokesCochainQuotient Q) (hK : IsKudlaMillsonKernel Q K)
    (Z : Matrix (Fin r) (Fin r) ℂ) (η : LinearMap.ker Q.compactDiffMat.mulVecLin) :
    kmCohomologyFunctional hQ hK Z (Submodule.Quotient.mk η : compactCohomologyModule Q) =
      kmGeneratingIntegral Q K Z η.1 := rfl
/-- Vanishing of `cupPairingCycle Q K η β` whenever `¬ β.PosSemidef` and `d_c η = 0`. -/
theorem cupPairingCycle_eq_zero_of_not_posSemidef {p q r formDim numModes : ℕ}
    {Q : UnitaryHodgeQuotient p q formDim} {K : KudlaThetaKernel p q r formDim numModes}
    (hQ : IsStokesCochainQuotient Q) (hK : IsKudlaMillsonKernel Q K)
    {η : Fin formDim → ℂ} (hη : Q.compactDiffMat *ᵥ η = 0)
    {β : Matrix (Fin r) (Fin r) ℂ} (hβ : ¬ β.PosSemidef) :
    cupPairingCycle Q K η β = 0 := by
  unfold cupPairingCycle specialCycleCochain wedgeIntegral
  rw [mulVec_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hmk : kernelMoment K k = β
  · simp only [hmk, ↓reduceIte]
    rcases hK.2.2.1 k (hmk.symm ▸ hβ) with ⟨ξ, hξ⟩
    exact hξ ▸ wedgeIntegral_exact_right_eq_zero hQ hη ξ
  · simp [hmk]
/-- Constant-term normalization `⟨[η], [Z(0)]⟩ = ⟨[η], [c₁(𝓛∨)^{r q}]⟩` for closed `η`. -/
theorem cupPairingCycle_zero_eq_kahler {p q r formDim numModes : ℕ}
    {Q : UnitaryHodgeQuotient p q formDim} {K : KudlaThetaKernel p q r formDim numModes}
    (hQ : IsStokesCochainQuotient Q) (hK : IsKudlaMillsonKernel Q K)
    {η : Fin formDim → ℂ} (hη : Q.compactDiffMat *ᵥ η = 0) :
    cupPairingCycle Q K η 0 = wedgeIntegral Q η Q.kahlerRep := by
  rcases hK.2.2.2 with ⟨ξ₀, hξ₀⟩
  rw [cupPairingCycle, eq_add_of_sub_eq' hξ₀, wedgeIntegral, mulVec_add, dotProduct_add,
    show η ⬝ᵥ (Q.pairingMat *ᵥ (Q.diffMat *ᵥ ξ₀)) = 0 from
      wedgeIntegral_exact_right_eq_zero hQ hη ξ₀, add_zero]
  rfl
private theorem kmGeneratingIntegral_eq_mode_sum {p q r formDim numModes : ℕ}
    {Q : UnitaryHodgeQuotient p q formDim} (hQ : IsStokesCochainQuotient Q)
    (K : KudlaThetaKernel p q r formDim numModes)
    (Z : Matrix (Fin r) (Fin r) ℂ) {η : Fin formDim → ℂ} (hη : Q.compactDiffMat *ᵥ η = 0) :
    kmGeneratingIntegral Q K Z η =
      ∑ k : Fin numModes,
        wedgeIntegral Q η (K.cycleCochain k) * fourierMonomial (kernelMoment K k) Z := by
  unfold kmGeneratingIntegral thetaKernelForm wedgeIntegral
  rw [mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [thetaModeCochain, mulVec_add, dotProduct_add, mulVec_smul, dotProduct_smul,
    smul_eq_mul]
  rw [show η ⬝ᵥ (Q.pairingMat *ᵥ (Q.diffMat *ᵥ kmTransgressionVal K (hermIm Z) k)) = 0 from
    wedgeIntegral_exact_right_eq_zero hQ hη _, add_zero, fourierMonomial_eq_re_mul_im]
  ring
private theorem sum_momentSupport_specialCycle {p q r formDim n : ℕ}
    (K : KudlaThetaKernel p q r formDim n)
    (L : (Fin formDim → ℂ) →ₗ[ℂ] ℂ) (g : Matrix (Fin r) (Fin r) ℂ → ℂ) :
    (∑ β ∈ momentSupport K, L (specialCycleCochain K β) * g β) =
      ∑ k : Fin n, L (K.cycleCochain k) * g (kernelMoment K k) := by
  have step : ∀ β : Matrix (Fin r) (Fin r) ℂ, L (specialCycleCochain K β) * g β =
      ∑ k : Fin n, if β = kernelMoment K k then L (K.cycleCochain k) * g β else 0 := fun β ↦ by
    rw [specialCycleCochain, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : kernelMoment K k = β
    · simp [hk]
    · simp [hk, Ne.symm hk]
  simp_rw [step]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_ite_eq' (momentSupport K) (kernelMoment K k)
    (fun β ↦ L (K.cycleCochain k) * g β)]
  simp [momentSupport]
/-- Distinct-moment Fourier expansion `I_{KM}(Z, η) = ∑_{β ∈ momentSupport K} ⟨η, Z(β)⟩ q^β(Z)`. -/
theorem kmGeneratingIntegral_eq_fourier_sum {p q r formDim numModes : ℕ}
    {Q : UnitaryHodgeQuotient p q formDim} (hQ : IsStokesCochainQuotient Q)
    (K : KudlaThetaKernel p q r formDim numModes)
    (Z : Matrix (Fin r) (Fin r) ℂ) {η : Fin formDim → ℂ} (hη : Q.compactDiffMat *ᵥ η = 0) :
    kmGeneratingIntegral Q K Z η =
      ∑ β ∈ momentSupport K, cupPairingCycle Q K η β * fourierMonomial β Z := by
  let wLin : (Fin formDim → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun ω ↦ wedgeIntegral Q η ω
      map_add' := fun _ _ ↦ by simp [wedgeIntegral, mulVec_add, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [wedgeIntegral, mulVec_smul, dotProduct_smul] }
  rw [kmGeneratingIntegral_eq_mode_sum hQ K Z hη]
  exact (sum_momentSupport_specialCycle K wLin (fun β ↦ fourierMonomial β Z)).symm
/-- Complex-line differentiability and `∂̄_Z I_{KM}(Z, η) = 0` for closed forms `η`. -/
theorem holomorphic_kmGeneratingIntegral_of_closed {p q r formDim numModes : ℕ}
    {Q : UnitaryHodgeQuotient p q formDim} (hQ : IsStokesCochainQuotient Q)
    (K : KudlaThetaKernel p q r formDim numModes) {η : Fin formDim → ℂ}
    (hη : Q.compactDiffMat *ᵥ η = 0) (Z H : Matrix (Fin r) (Fin r) ℂ) :
    Differentiable ℂ (fun t : ℂ ↦ kmGeneratingIntegral Q K (Z + t • H) η) ∧
      cauchyRiemannOp (fun W ↦ kmGeneratingIntegral Q K W η) Z H = 0 := by
  have hdiff : Differentiable ℂ (fun t : ℂ ↦ kmGeneratingIntegral Q K (Z + t • H) η) := by
    have heq : (fun t : ℂ ↦ kmGeneratingIntegral Q K (Z + t • H) η) =
        fun t : ℂ ↦ ∑ k : Fin numModes, wedgeIntegral Q η (K.cycleCochain k) *
          fourierMonomial (kernelMoment K k) (Z + t • H) :=
      funext fun t ↦ kmGeneratingIntegral_eq_mode_sum hQ K (Z + t • H) hη
    rw [heq]
    exact Differentiable.fun_sum fun k _ ↦
      (differentiable_line_fourierMonomial (kernelMoment K k) Z H).const_mul _
  exact ⟨hdiff, cauchyRiemannOp_eq_zero_of_differentiableAt (hdiff 0)⟩

/-! ### 5. Kudla–Millson Theorem 2 and Block-Diagonal Cup-Product Pullback -/

/-- Cochain Weil-equivariance modulo exact forms of parallel weight `p + q` under `g ∈ U(r, r)`. -/
def IsThetaCochainEquivariant {p q r formDim numModes : ℕ}
    (Q : UnitaryHodgeQuotient p q formDim) (K : KudlaThetaKernel p q r formDim numModes)
    (g : SiegelBlockMatrix r) (Z : Matrix (Fin r) (Fin r) ℂ)
    (hdet : IsUnit (siegelDenom g Z).det) : Prop :=
  ∃ ξ : Fin formDim → ℂ,
    thetaKernelForm Q K (siegelAct g Z hdet) -
      automorphyFactor (p + q) g Z • thetaKernelForm Q K Z = Q.diffMat *ᵥ ξ
/-- Unconditional cochain Weil-equivariance of `siegelTranslation S` for integral-trace `S`. -/
theorem isThetaCochainEquivariant_translation {p q r formDim numModes : ℕ}
    (Q : UnitaryHodgeQuotient p q formDim) (K : KudlaThetaKernel p q r formDim numModes)
    {S : Matrix (Fin r) (Fin r) ℂ} (hS : S.IsHermitian)
    (htr : ∀ k : Fin numModes, ∃ n : ℤ, (kernelMoment K k * S).trace = (n : ℂ))
    (Z : Matrix (Fin r) (Fin r) ℂ)
    (hdet : IsUnit (siegelDenom (siegelTranslation S) Z).det) :
    IsThetaCochainEquivariant Q K (siegelTranslation S) Z hdet := by
  refine ⟨0, ?_⟩
  have hfac : automorphyFactor (p + q) (siegelTranslation S) Z = 1 := by
    simp [automorphyFactor, siegelDenom, siegelTranslation]
  rw [siegelAct_translation, hfac, one_smul, mulVec_zero, sub_eq_zero, thetaKernelForm,
    thetaKernelForm, (hermParts_add_hermitian Z hS).2, (hermParts_add_hermitian Z hS).1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases htr k with ⟨n, hn⟩
  rw [mul_add, trace_add, hn, mul_add, Complex.exp_add,
    show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
/-- **Kudla–Millson Theorem 2** (Kudla & Millson 1990, Theorem 2): Parallel-weight `p + q`
modularity, special-cycle Fourier series, positive-semidefinite cone support, and Cauchy–Riemann
holomorphy of `I_{KM}(Z, η)` for closed compactly supported test forms `η`. -/
theorem kudla_millson_theorem_two {p q r formDim numModes : ℕ}
    {Q : UnitaryHodgeQuotient p q formDim} {K : KudlaThetaKernel p q r formDim numModes}
    (hQ : IsStokesCochainQuotient Q) (hK : IsKudlaMillsonKernel Q K)
    {g : SiegelBlockMatrix r} {Z : Matrix (Fin r) (Fin r) ℂ}
    (hg : IsUnitarySiegel g) (hZ : IsUpperHalfPoint Z)
    (heq : IsThetaCochainEquivariant Q K g Z (isUnit_siegelDenom_det_of_upperHalf hg hZ))
    {η : Fin formDim → ℂ} (hη : Q.compactDiffMat *ᵥ η = 0) :
    kmGeneratingIntegral Q K (siegelAct g Z (isUnit_siegelDenom_det_of_upperHalf hg hZ)) η =
        (g.blockC * Z + g.blockD).det ^ (p + q) * kmGeneratingIntegral Q K Z η ∧
      kmGeneratingIntegral Q K Z η =
        ∑ β ∈ momentSupport K, cupPairingCycle Q K η β * fourierMonomial β Z ∧
      (∀ β : Matrix (Fin r) (Fin r) ℂ, ¬ β.PosSemidef → cupPairingCycle Q K η β = 0) ∧
      (∀ H : Matrix (Fin r) (Fin r) ℂ,
        cauchyRiemannOp (fun W ↦ kmGeneratingIntegral Q K W η) Z H = 0) := by
  refine ⟨?_, kmGeneratingIntegral_eq_fourier_sum hQ K Z hη,
    fun β hβ ↦ cupPairingCycle_eq_zero_of_not_posSemidef hQ hK hη hβ,
    fun H ↦ (holomorphic_kmGeneratingIntegral_of_closed hQ K hη Z H).2⟩
  rcases heq with ⟨ξ, hξ⟩
  rw [kmGeneratingIntegral, eq_add_of_sub_eq' hξ, wedgeIntegral, mulVec_add, dotProduct_add,
    mulVec_smul, dotProduct_smul, smul_eq_mul,
    show η ⬝ᵥ (Q.pairingMat *ᵥ (Q.diffMat *ᵥ ξ)) = 0 from
      wedgeIntegral_exact_right_eq_zero hQ hη ξ, add_zero]
  rfl
/-- Horizontal concatenation `[X₁ | X₂]` of an `r₁`-tuple and an `r₂`-tuple in `ℂ^m`. -/
def concatLatticeVecs {m r₁ r₂ : ℕ}
    (X₁ : Matrix (Fin m) (Fin r₁) ℂ) (X₂ : Matrix (Fin m) (Fin r₂) ℂ) :
    Matrix (Fin m) (Fin (r₁ + r₂)) ℂ :=
  Matrix.of fun i j ↦ match finSumFinEquiv.symm j with
    | Sum.inl j₁ => X₁ i j₁ | Sum.inr j₂ => X₂ i j₂
/-- Principal diagonal blocks of `momentMatrix H (concatLatticeVecs X₁ X₂)`. -/
theorem momentMatrix_concatLatticeVecs_blocks {m r₁ r₂ : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (X₁ : Matrix (Fin m) (Fin r₁) ℂ) (X₂ : Matrix (Fin m) (Fin r₂) ℂ) :
    upperLeftBlock (momentMatrix H (concatLatticeVecs X₁ X₂)) = momentMatrix H X₁ ∧
      lowerRightBlock (momentMatrix H (concatLatticeVecs X₁ X₂)) = momentMatrix H X₂ := by
  have hL : ∀ i (j₁ : Fin r₁), concatLatticeVecs X₁ X₂ i (Fin.castAdd r₂ j₁) = X₁ i j₁ :=
    fun i j₁ ↦ by simp [concatLatticeVecs]
  have hR : ∀ i (j₂ : Fin r₂), concatLatticeVecs X₁ X₂ i (Fin.natAdd r₁ j₂) = X₂ i j₂ :=
    fun i j₂ ↦ by simp [concatLatticeVecs]
  exact ⟨Matrix.ext fun a b ↦ by simp [upperLeftBlock, momentMatrix, Matrix.mul_apply, hL],
    Matrix.ext fun a b ↦ by simp [lowerRightBlock, momentMatrix, Matrix.mul_apply, hR]⟩
/-- Leibniz derivation law for an even-degree cochain cup-product bilinear map `cupOp`. -/
def IsLeibnizCupProduct {p q formDim : ℕ} (Q : UnitaryHodgeQuotient p q formDim)
    (cupOp : (Fin formDim → ℂ) →ₗ[ℂ] (Fin formDim → ℂ) →ₗ[ℂ] (Fin formDim → ℂ)) : Prop :=
  ∀ u v : Fin formDim → ℂ,
    Q.diffMat *ᵥ cupOp u v = cupOp (Q.diffMat *ᵥ u) v + cupOp u (Q.diffMat *ᵥ v)
/-- Genus-`(r₁ + r₂)` cup-product Kudla–Millson kernel assembled from `(K₁, K₂)`. -/
def cupProductKernel {p q r₁ r₂ formDim n₁ n₂ : ℕ}
    (cupOp : (Fin formDim → ℂ) →ₗ[ℂ] (Fin formDim → ℂ) →ₗ[ℂ] (Fin formDim → ℂ))
    (K₁ : KudlaThetaKernel p q r₁ formDim n₁) (K₂ : KudlaThetaKernel p q r₂ formDim n₂) :
    KudlaThetaKernel p q (r₁ + r₂) formDim (n₁ * n₂) where
  latticeVecs k := concatLatticeVecs (K₁.latticeVecs (finProdFinEquiv.symm k).1)
    (K₂.latticeVecs (finProdFinEquiv.symm k).2)
  cycleCochain k := cupOp (K₁.cycleCochain (finProdFinEquiv.symm k).1)
    (K₂.cycleCochain (finProdFinEquiv.symm k).2)
  transgressionCochain k := K₁.transgressionCochain (finProdFinEquiv.symm k).1 +
    K₂.transgressionCochain (finProdFinEquiv.symm k).2
  transgressionScale k := K₁.transgressionScale (finProdFinEquiv.symm k).1 +
    K₂.transgressionScale (finProdFinEquiv.symm k).2
/-- Closedness of all cycle cochains in `cupProductKernel` under `IsLeibnizCupProduct`. -/
theorem diffMat_cupProductKernel_cycle_eq_zero {p q r₁ r₂ formDim n₁ n₂ : ℕ}
    {Q : UnitaryHodgeQuotient p q formDim}
    {cupOp : (Fin formDim → ℂ) →ₗ[ℂ] (Fin formDim → ℂ) →ₗ[ℂ] (Fin formDim → ℂ)}
    (hcup : IsLeibnizCupProduct Q cupOp)
    {K₁ : KudlaThetaKernel p q r₁ formDim n₁} {K₂ : KudlaThetaKernel p q r₂ formDim n₂}
    (hc₁ : ∀ i : Fin n₁, Q.diffMat *ᵥ K₁.cycleCochain i = 0)
    (hc₂ : ∀ j : Fin n₂, Q.diffMat *ᵥ K₂.cycleCochain j = 0)
    (k : Fin (n₁ * n₂)) : Q.diffMat *ᵥ (cupProductKernel cupOp K₁ K₂).cycleCochain k = 0 := by
  simp only [cupProductKernel]
  rw [hcup, hc₁, hc₂, map_zero, LinearMap.zero_apply, map_zero, add_zero]
/-- **Cup-Product Intersection Pullback**: Under `(Z₁, Z₂) ∈ 𝓗_{r₁} × 𝓗_{r₂} ↪ diag(Z₁, Z₂)`
with `(r₁ + r₂) * q ≤ p * q`, the `(β₁, β₂)` block sum of `cupProductKernel` recovers
`Z(β₁) ⌣ Z(β₂)`, and `I_{KM}(diag(Z₁, Z₂), η)` expands into cup-product intersection pairings. -/
theorem kudla_millson_cup_product_pullback {p q r₁ r₂ formDim n₁ n₂ : ℕ}
    {Q : UnitaryHodgeQuotient p q formDim} (hQ : IsStokesCochainQuotient Q)
    (cupOp : (Fin formDim → ℂ) →ₗ[ℂ] (Fin formDim → ℂ) →ₗ[ℂ] (Fin formDim → ℂ))
    (K₁ : KudlaThetaKernel p q r₁ formDim n₁) (K₂ : KudlaThetaKernel p q r₂ formDim n₂)
    (hrq : (r₁ + r₂) * q ≤ p * q)
    (Z₁ : Matrix (Fin r₁) (Fin r₁) ℂ) (Z₂ : Matrix (Fin r₂) (Fin r₂) ℂ)
    {η : Fin formDim → ℂ} (hη : Q.compactDiffMat *ᵥ η = 0) :
    0 ≤ (hodgeBidegreeTest p q (r₁ + r₂)).1 ∧
      (hodgeBidegreeTest p q (r₁ + r₂)).1 + (hodgeBidegreeCycle r₁ q).1 +
        (hodgeBidegreeCycle r₂ q).1 = (p * q : ℤ) ∧
      (∀ (β₁ : Matrix (Fin r₁) (Fin r₁) ℂ) (β₂ : Matrix (Fin r₂) (Fin r₂) ℂ),
        cupOp (specialCycleCochain K₁ β₁) (specialCycleCochain K₂ β₂) =
          ∑ k : Fin (n₁ * n₂),
            if upperLeftBlock (kernelMoment (cupProductKernel cupOp K₁ K₂) k) = β₁ ∧
              lowerRightBlock (kernelMoment (cupProductKernel cupOp K₁ K₂) k) = β₂
            then (cupProductKernel cupOp K₁ K₂).cycleCochain k else 0) ∧
      kmGeneratingIntegral Q (cupProductKernel cupOp K₁ K₂) (blockDiagEmbed Z₁ Z₂) η =
        ∑ β₁ ∈ momentSupport K₁, ∑ β₂ ∈ momentSupport K₂,
          wedgeIntegral Q η (cupOp (specialCycleCochain K₁ β₁) (specialCycleCochain K₂ β₂)) *
            fourierMonomial β₁ Z₁ * fourierMonomial β₂ Z₂ := by
  have hbideg0 : 0 ≤ (hodgeBidegreeTest p q (r₁ + r₂)).1 := (hodgeBidegree_complementary_sum hrq).1
  have hbideg : (hodgeBidegreeTest p q (r₁ + r₂)).1 + (hodgeBidegreeCycle r₁ q).1 +
      (hodgeBidegreeCycle r₂ q).1 = (p * q : ℤ) := by
    simp only [hodgeBidegreeTest, hodgeBidegreeCycle, Nat.cast_add]
    ring
  have hblocks : ∀ p_ij : Fin n₁ × Fin n₂,
      upperLeftBlock (kernelMoment (cupProductKernel cupOp K₁ K₂) (finProdFinEquiv p_ij)) =
        kernelMoment K₁ p_ij.1 ∧
      lowerRightBlock (kernelMoment (cupProductKernel cupOp K₁ K₂) (finProdFinEquiv p_ij)) =
        kernelMoment K₂ p_ij.2 := fun p_ij ↦ by
    simp only [kernelMoment, cupProductKernel, finProdFinEquiv.symm_apply_apply]
    exact momentMatrix_concatLatticeVecs_blocks (signatureMatrix p q) _ _
  refine ⟨hbideg0, hbideg, fun β₁ β₂ ↦ ?_, ?_⟩
  · rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, specialCycleCochain,
      specialCycleCochain, map_sum cupOp, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hblocks (i, j)).1, (hblocks (i, j)).2]
    simp only [cupProductKernel, finProdFinEquiv.symm_apply_apply]
    by_cases h1 : kernelMoment K₁ i = β₁
    · by_cases h2 : kernelMoment K₂ j = β₂
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  · rw [kmGeneratingIntegral_eq_mode_sum hQ (cupProductKernel cupOp K₁ K₂) _ hη,
      ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    let wLin : (Fin formDim → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun ω ↦ wedgeIntegral Q η ω
        map_add' := fun _ _ ↦ by simp [wedgeIntegral, mulVec_add, dotProduct_add]
        map_smul' := fun _ _ ↦ by simp [wedgeIntegral, mulVec_smul, dotProduct_smul] }
    have step1 : ∀ β₁ : Matrix (Fin r₁) (Fin r₁) ℂ,
        (∑ β₂ ∈ momentSupport K₂,
          wedgeIntegral Q η (cupOp (specialCycleCochain K₁ β₁) (specialCycleCochain K₂ β₂)) *
            fourierMonomial β₁ Z₁ * fourierMonomial β₂ Z₂) =
        ∑ j : Fin n₂,
          wLin.comp (cupOp.flip (K₂.cycleCochain j)) (specialCycleCochain K₁ β₁) *
            (fourierMonomial β₁ Z₁ * fourierMonomial (kernelMoment K₂ j) Z₂) := fun β₁ ↦ by
      refine Eq.trans (Finset.sum_congr rfl fun β₂ _ ↦ ?_)
        (sum_momentSupport_specialCycle K₂ (wLin.comp (cupOp (specialCycleCochain K₁ β₁)))
          (fun β₂ ↦ fourierMonomial β₁ Z₁ * fourierMonomial β₂ Z₂))
      change wedgeIntegral Q η _ * _ * _ = wedgeIntegral Q η _ * (_ * _)
      ring
    have hrhs : (∑ β₁ ∈ momentSupport K₁, ∑ β₂ ∈ momentSupport K₂,
        wedgeIntegral Q η (cupOp (specialCycleCochain K₁ β₁) (specialCycleCochain K₂ β₂)) *
          fourierMonomial β₁ Z₁ * fourierMonomial β₂ Z₂) =
        ∑ i : Fin n₁, ∑ j : Fin n₂,
          wedgeIntegral Q η (cupOp (K₁.cycleCochain i) (K₂.cycleCochain j)) *
            fourierMonomial (kernelMoment K₁ i) Z₁ * fourierMonomial (kernelMoment K₂ j) Z₂ := by
      simp_rw [step1]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Eq.trans
        (sum_momentSupport_specialCycle K₁
          (wLin.comp (cupOp.flip (K₂.cycleCochain j)))
          (fun β₁ ↦ fourierMonomial β₁ Z₁ * fourierMonomial (kernelMoment K₂ j) Z₂))
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      change wedgeIntegral Q η (cupOp (K₁.cycleCochain i) (K₂.cycleCochain j)) * (_ * _) =
        wedgeIntegral Q η (cupOp (K₁.cycleCochain i) (K₂.cycleCochain j)) * _ * _
      ring
    rw [hrhs]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [fourierMonomial_blockDiagEmbed, (hblocks (i, j)).1, (hblocks (i, j)).2]
      simp only [cupProductKernel, finProdFinEquiv.symm_apply_apply]
      ring

/-! ### 6. Higher-Rank Ground Realizations and Sharpness Counterexamples -/

/-- First ground unitary Siegel matrix (`r = 2`, distinct diagonal congruence blocks). -/
def siegelElemGenus2A : SiegelBlockMatrix 2 :=
  ⟨Matrix.of ![![3, 0], ![0, 5]], Matrix.of ![![1, 0], ![0, 2]],
   Matrix.of ![![2, 0], ![0, 7]], Matrix.of ![![1, 0], ![0, 3]]⟩
/-- Second ground unitary Siegel matrix (`r = 2`, off-diagonal complex Hermitian coupling). -/
def siegelElemGenus2B : SiegelBlockMatrix 2 :=
  ⟨Matrix.of ![![5, Complex.I], ![-2 * Complex.I, 2]],
   Matrix.of ![![2, Complex.I], ![-Complex.I, 1]],
   Matrix.of ![![2, 0], ![0, 1]], Matrix.of ![![1, 0], ![0, 1]]⟩
/-- Third ground unitary Siegel matrix (`r = 3`, rank-`3` unitary symplectic blocks). -/
def siegelElemGenus3 : SiegelBlockMatrix 3 :=
  ⟨Matrix.of ![![3, 0, 0], ![0, 5, 0], ![0, 0, 4]], Matrix.of ![![1, 0, 0], ![0, 2, 0], ![0, 0, 1]],
   Matrix.of ![![2, 0, 0], ![0, 7, 0], ![0, 0, 3]], Matrix.of ![![1, 0, 0], ![0, 3, 0], ![0, 0, 1]]⟩
/-- Ground unitary Hodge quotient for signature `(p, q) = (2, 1)` (`dim_ℂ = 2`, `χ = 12`). -/
def picardHodgeQuotient : UnitaryHodgeQuotient 2 1 4 :=
  ⟨4, Matrix.of ![![1, 0, 3], ![0, 4, 0], ![3, 0, 1]],
   Matrix.vecMulVec ![1, 1, 2, 2] ![2, -2, 2, -2], -Matrix.vecMulVec ![2, -2, 1, -1] ![1, 1, 4, 4],
   Matrix.diagonal ![1, 1, 2, 2], ![2, 2, 1, 1]⟩
/-- Ground unitary Hodge quotient for signature `(p, q) = (2, 2)` (`dim_ℂ = 4`, `χ = 18`). -/
def rankTwoHodgeQuotient : UnitaryHodgeQuotient 2 2 6 :=
  ⟨3, Matrix.of ![![1, 0, 0, 0, 1], ![0, 3, 0, 1, 0], ![0, 0, 6, 0, 0],
     ![0, 1, 0, 3, 0], ![1, 0, 0, 0, 1]],
   Matrix.vecMulVec ![1, 1, 1, 1, 2, 2] ![2, -2, 2, -2, 2, -2],
   -Matrix.vecMulVec ![2, -2, 1, -1, 1, -1] ![1, 1, 2, 2, 4, 4],
   Matrix.diagonal ![1, 1, 2, 2, 2, 2], ![3, 3, 2, 2, 1, 1]⟩
/-- Ground unitary Hodge quotient for signature `(p, q) = (3, 1)` (`χ = -8`, `b_3 = 16`). -/
def ballThreeHodgeQuotient : UnitaryHodgeQuotient 3 1 5 :=
  ⟨2, Matrix.of ![![1, 0, 0, 2], ![0, 3, 6, 0], ![0, 6, 3, 0], ![2, 0, 0, 1]],
   Matrix.vecMulVec ![1, 1, 1, 1, -2] ![2, -2, 2, 2, 2],
   -Matrix.vecMulVec ![2, -2, 1, 1, 2] ![1, 1, 2, 2, -2],
   Matrix.diagonal ![1, 1, 2, 2, 1], ![1, 4, 1, 1, 1]⟩
/-- Ground Kudla–Millson theta kernel for `(p, q, r) = (2, 1, 2)` (`r * q = 2 ≤ 2 = p * q`). -/
def picardThetaKernel : KudlaThetaKernel 2 1 2 4 4 :=
  ⟨![Matrix.of ![![1, 2], ![0, 0], ![1, 2]], Matrix.of ![![2, 0], ![0, 2], ![0, 0]],
     Matrix.of ![![0, 2], ![2, 2], ![0, 0]], Matrix.of ![![0, 1], ![0, 0], ![2, 1]]],
   ![![2, 2, 1, 1], ![3, 3, 1, 1], ![1, 2, 3, 2], ![2, 2, 4, 4]],
   ![![1, 0, 0, 0], ![2, 0, 1, 0], ![0, 1, 2, 0], ![3, 1, 0, 0]], ![1, 2, 3, 4]⟩
/-- Ground Kudla–Millson theta kernel for `(p, q, r) = (2, 2, 2)` (`r * q = 4 ≤ 4 = p * q`). -/
def rankTwoThetaKernel : KudlaThetaKernel 2 2 2 6 3 :=
  ⟨![Matrix.of ![![1, 0], ![0, 1], ![1, 0], ![0, 1]],
     Matrix.of ![![3, 0], ![0, 3], ![1, 0], ![0, 1]],
     Matrix.of ![![2, 0], ![0, 1], ![1, 0], ![0, 3]]],
   ![![3, 3, 2, 2, 1, 1], ![4, 4, 1, 1, 2, 2], ![2, 2, 2, 2, 4, 4]],
   ![![1, 0, 0, 0, 1, 0], ![0, 2, 1, 0, 0, 0], ![1, 0, 2, 0, 1, 0]], ![2, 3, 5]⟩
/-- Ground Kudla–Millson theta kernel for `(p, q, r) = (3, 1, 2)` (`r * q = 2 ≤ 3 = p * q`). -/
def ballThreeThetaKernel : KudlaThetaKernel 3 1 2 5 4 :=
  ⟨![Matrix.of ![![1, 2], ![2, 4], ![2, 4], ![3, 6]],
     Matrix.of ![![3, 2], ![3, 2], ![1, -2], ![3, 2]],
     Matrix.of ![![3, 2], ![3, -2], ![1, 2], ![3, 2]],
     Matrix.of ![![1, 2], ![1, 0], ![1, 0], ![3, 1]]],
   ![![1, 4, 1, 1, 1], ![2, 5, 1, 1, 1], ![3, 6, 1, 1, 1], ![2, 2, 2, 2, -4]],
   ![![1, 0, 0, 0, 1], ![2, 0, 1, 0, 0], ![0, 1, 0, 2, 1], ![1, 2, 0, 0, 3]], ![1, 3, 2, 5]⟩
/-- Ground closed test cochain on `picardHodgeQuotient` (`d_c η = 0`). -/
def picardClosedTestForm : Fin 4 → ℂ := ![4, 0, -1, 0]
/-- Ground non-closed test cochain on `picardHodgeQuotient` (`d_c η ≠ 0`). -/
def picardOpenTestForm : Fin 4 → ℂ := ![1, 0, 0, 0]
/-- Ground nonzero even-degree cochain cup-product bilinear map on `picardHodgeQuotient`. -/
def picardCupProduct : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun u :=
    { toFun := fun v ↦ ((u 2 - u 3) * (v 2 - v 3)) • ![1, 1, 0, 0]
      map_add' := fun v₁ v₂ ↦ funext fun i ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun c v ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ funext fun i ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  map_smul' c u := LinearMap.ext fun v ↦ funext fun i ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring
private theorem moment_apply {p q r : ℕ} (X : Matrix (Fin (p + q)) (Fin r) ℂ) (a b : Fin r) :
    momentMatrix (signatureMatrix p q) X a b =
      (1 / 2 : ℂ) * ∑ i : Fin (p + q), (if i.val < p then 1 else -1) * star (X i a) * X i b := by
  simp [momentMatrix, signatureMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Finset.mul_sum]
private theorem mat_symm_pd {n : ℕ} (F : Fin (n + 1) → Fin (n + 1) → ℕ)
    (hs : ∀ a b : Fin (n + 1), F b a = F a b)
    (hp : ∀ a b : Fin (n + 1), F a.rev b.rev = F a b) :
    (Matrix.of F)ᵀ = Matrix.of F ∧
      ∀ a b : Fin (n + 1), (Matrix.of F) a.rev b.rev = (Matrix.of F) a b :=
  ⟨Matrix.ext hs, hp⟩
private theorem stokes_of_vecMulVec {p q n : ℕ} {Q : UnitaryHodgeQuotient p q n}
    (u v w z pvec : Fin n → ℂ)
    (hD : Q.diffMat = Matrix.vecMulVec u v) (hDc : Q.compactDiffMat = -Matrix.vecMulVec w z)
    (hP : Q.pairingMat = Matrix.diagonal pvec) (hvu : v ⬝ᵥ u = 0) (hzw : z ⬝ᵥ w = 0)
    (hzu : ∀ i, pvec i * u i = z i) (hwv : ∀ i, w i * pvec i = v i)
    (hk : v ⬝ᵥ Q.kahlerRep = 0) : IsStokesCochainQuotient Q := by
  have htr : (Matrix.vecMulVec w z)ᵀ = Matrix.vecMulVec z w :=
    Matrix.ext fun i j ↦ by simp [Matrix.vecMulVec_apply, mul_comm]
  have hz : Matrix.diagonal pvec *ᵥ u = z := funext fun i ↦ by rw [Matrix.mulVec_diagonal, hzu i]
  have hw : v = w ᵥ* Matrix.diagonal pvec := funext fun i ↦ by rw [Matrix.vecMul_diagonal, hwv i]
  refine ⟨by rw [hD, Matrix.vecMulVec_mul_vecMulVec, hvu, zero_smul, Matrix.vecMulVec_zero],
    by rw [hDc, neg_mul_neg, Matrix.vecMulVec_mul_vecMulVec, hzw, zero_smul, Matrix.vecMulVec_zero],
    by rw [hDc, transpose_neg, htr, hP, hD, neg_mul, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec,
         hz, ← hw, neg_add_cancel],
    by simp [hD, Matrix.vecMulVec_mulVec, hk]⟩
private theorem all_cycles_closed {d m : ℕ} (u v : Fin d → ℂ) (cyc : Fin m → Fin d → ℂ)
    (h : ∀ k : Fin m, v ⬝ᵥ cyc k = 0) (k : Fin m) : Matrix.vecMulVec u v *ᵥ cyc k = 0 := by
  simp [Matrix.vecMulVec_mulVec, h k]
private theorem exact_first_col {n : ℕ} (u v c : Fin (n + 1) → ℂ) (h : ∀ i, c i = v 0 * u i) :
    ∃ ξ : Fin (n + 1) → ℂ, c = Matrix.vecMulVec u v *ᵥ ξ :=
  ⟨Pi.single 0 1, funext fun i ↦ by
    rw [Matrix.vecMulVec_mulVec]
    simp [h i, mul_comm]⟩
private theorem sum_zero_of_head {r d n : ℕ} (km : Fin (n + 1) → Matrix (Fin r) (Fin r) ℂ)
    (cyc : Fin (n + 1) → Fin d → ℂ) (h0 : km 0 = 0) (hne : ∀ k : Fin n, km k.succ ≠ 0) :
    (∑ k : Fin (n + 1), if km k = 0 then cyc k else 0) = cyc 0 := by
  rw [Fin.sum_univ_succ]
  have hrest : (∑ i : Fin n, if km i.succ = 0 then cyc i.succ else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hne i]
  simp [h0, hrest]
private theorem kahler_zero_coboundary {p q r d n : ℕ} (Q : UnitaryHodgeQuotient p q d)
    (K : KudlaThetaKernel p q r d (n + 1)) (h0 : kernelMoment K 0 = 0)
    (hne : ∀ k : Fin n, kernelMoment K k.succ ≠ 0) (heq : K.cycleCochain 0 = Q.kahlerRep) :
    ∃ ξ₀ : Fin d → ℂ, specialCycleCochain K 0 - Q.kahlerRep = Q.diffMat *ᵥ ξ₀ :=
  ⟨0, by
    rw [specialCycleCochain, sum_zero_of_head (kernelMoment K) K.cycleCochain h0 hne, heq,
      sub_self, mulVec_zero]⟩
private theorem km_succ_ne_zero {p q r d n : ℕ} [NeZero r] (K : KudlaThetaKernel p q r d (n + 1))
    (h : ∀ k : Fin n, kernelMoment K k.succ 0 0 ≠ 0) (k : Fin n) : kernelMoment K k.succ ≠ 0 :=
  fun hc ↦ h k (by simp [hc])
private theorem posSemidef_of_gram {M B : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ a b : Fin 2, M a b = (Bᴴ * B) a b) : M.PosSemidef :=
  Matrix.ext h ▸ posSemidef_conjTranspose_mul_self B
private theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨_ + 3, h⟩ => absurd h (by omega)
private theorem fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨_ + 4, h⟩ => absurd h (by omega)
private theorem posOrth_fin3_2 {X : Matrix (Fin 3) (Fin 2) ℂ} (h0 : X 2 0 = 0) (h1 : X 2 1 = 0) :
    (momentMatrix (signatureMatrix 2 1) X).PosSemidef :=
  posSemidef_momentMatrix_of_posOrthogonal
    (fin3_forall (fun _ h ↦ absurd h (by decide)) (fun _ h ↦ absurd h (by decide))
      (fun | ⟨0, _⟩, _ => h0 | ⟨1, _⟩, _ => h1 | ⟨_ + 2, hj⟩, _ => absurd hj (by omega)))
/-- Closed `0`-binder verification of all three ground unitary Siegel matrices across `r = 2, 3`. -/
theorem ground_siegelBlockMatrices_unitary :
    IsUnitarySiegel siegelElemGenus2A ∧ IsUnitarySiegel siegelElemGenus2B ∧
      IsUnitarySiegel siegelElemGenus3 ∧ siegelElemGenus2A ≠ siegelElemGenus2B := by
  refine ⟨⟨Matrix.ext ?_, Matrix.ext ?_, Matrix.ext ?_⟩, ⟨Matrix.ext ?_, Matrix.ext ?_,
    Matrix.ext ?_⟩, ⟨Matrix.ext ?_, Matrix.ext ?_, Matrix.ext ?_⟩, fun heq ↦ ?_⟩
  · simp [Fin.forall_fin_succ, siegelElemGenus2A, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
  · simp [Fin.forall_fin_succ, siegelElemGenus2A, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
  · norm_num [Fin.forall_fin_succ, siegelElemGenus2A, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
  · simp [Fin.forall_fin_succ, siegelElemGenus2B, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat,
      mul_comm]
  · simp [Fin.forall_fin_succ, siegelElemGenus2B, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
  · norm_num [Fin.forall_fin_succ, siegelElemGenus2B, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
  · simp [Fin.forall_fin_succ, siegelElemGenus3, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]
  · simp [Fin.forall_fin_succ, siegelElemGenus3, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]
  · norm_num [Fin.forall_fin_succ, siegelElemGenus3, Matrix.mul_apply, Fin.sum_univ_three,
      map_ofNat]
  · exact absurd (congrFun (congrFun (congrArg SiegelBlockMatrix.blockA heq) 0) 0)
      (by simp [siegelElemGenus2A, siegelElemGenus2B])
/-- Direct ground witness of `IsHodgeEulerConsistent` on `picardHodgeQuotient` (`χ = 12`). -/
theorem isHodgeEulerConsistent_picard : IsHodgeEulerConsistent picardHodgeQuotient := by
  have hp_hd := mat_symm_pd ![![1, 0, 3], ![0, 4, 0], ![3, 0, 1]] (by decide) (by decide)
  exact ⟨by decide, hp_hd.1, hp_hd.2, by decide⟩
/-- Closed `0`-binder verification of Hodge-Euler and Stokes cochain laws on `(2, 1)` & `(2, 2)`. -/
theorem ground_unitaryHodgeQuotients_consistent :
    IsStokesCochainQuotient picardHodgeQuotient ∧
      IsHodgeEulerConsistent rankTwoHodgeQuotient ∧
      IsStokesCochainQuotient rankTwoHodgeQuotient := by
  have hr_hd := mat_symm_pd ![![1, 0, 0, 0, 1], ![0, 3, 0, 1, 0], ![0, 0, 6, 0, 0],
    ![0, 1, 0, 3, 0], ![1, 0, 0, 0, 1]] (by decide) (by decide)
  refine ⟨?_, ⟨by decide, hr_hd.1, hr_hd.2, by decide⟩, ?_⟩
  · exact stokes_of_vecMulVec ![1, 1, 2, 2] ![2, -2, 2, -2] ![2, -2, 1, -1] ![1, 1, 4, 4]
      ![1, 1, 2, 2] rfl rfl rfl (by simp [dotProduct, Fin.sum_univ_four])
      (by simp [dotProduct, Fin.sum_univ_four]) (by norm_num [Fin.forall_fin_succ])
      (by norm_num [Fin.forall_fin_succ]) (by simp [picardHodgeQuotient, dotProduct,
        Fin.sum_univ_four])
  · exact stokes_of_vecMulVec ![1, 1, 1, 1, 2, 2] ![2, -2, 2, -2, 2, -2]
      ![2, -2, 1, -1, 1, -1] ![1, 1, 2, 2, 4, 4] ![1, 1, 2, 2, 2, 2] rfl rfl rfl
      (by simp [dotProduct, Fin.sum_univ_six]) (by simp [dotProduct, Fin.sum_univ_six])
      (by norm_num [Fin.forall_fin_succ]) (by norm_num [Fin.forall_fin_succ])
      (by simp [rankTwoHodgeQuotient, dotProduct, Fin.sum_univ_six])
/-- Closed `0`-binder verification of Hodge-Euler, Stokes, and `b_3 = 16` on `(3, 1)`. -/
theorem ground_ballThreeHodgeQuotient_consistent :
    IsHodgeEulerConsistent ballThreeHodgeQuotient ∧
      IsStokesCochainQuotient ballThreeHodgeQuotient ∧
      bettiNumber ballThreeHodgeQuotient 3 = 16 := by
  have hb_hd := mat_symm_pd ![![1, 0, 0, 2], ![0, 3, 6, 0], ![0, 6, 3, 0], ![2, 0, 0, 1]]
    (by decide) (by decide)
  refine ⟨⟨by decide, hb_hd.1, hb_hd.2, by decide⟩, ?_, by decide⟩
  exact stokes_of_vecMulVec ![1, 1, 1, 1, -2] ![2, -2, 2, 2, 2] ![2, -2, 1, 1, 2]
    ![1, 1, 2, 2, -2] ![1, 1, 2, 2, 1] rfl rfl rfl
    (by norm_num [dotProduct, Fin.sum_univ_five]) (by norm_num [dotProduct, Fin.sum_univ_five])
    (by norm_num [Fin.forall_fin_succ]) (by norm_num [Fin.forall_fin_succ])
    (by norm_num [ballThreeHodgeQuotient, dotProduct, Fin.sum_univ_five])
/-- Direct ground witness of `IsKudlaMillsonKernel` on `picardThetaKernel`. -/
theorem isKudlaMillsonKernel_picard :
    IsKudlaMillsonKernel picardHodgeQuotient picardThetaKernel := by
  have hp0 : kernelMoment picardThetaKernel 0 = 0 := Matrix.ext
    (by norm_num [Fin.forall_fin_succ, kernelMoment, moment_apply, picardThetaKernel,
      Fin.sum_univ_succ, Fin.sum_univ_zero, map_ofNat])
  have hp_ne : ∀ k : Fin 3, kernelMoment picardThetaKernel k.succ ≠ 0 :=
    km_succ_ne_zero picardThetaKernel (by norm_num [Fin.forall_fin_succ, kernelMoment,
      moment_apply, picardThetaKernel, Fin.sum_univ_succ, Fin.sum_univ_zero, map_ofNat])
  exact ⟨by decide,
    all_cycles_closed _ _ _ (by norm_num [Fin.forall_fin_succ, picardThetaKernel, dotProduct,
      Fin.sum_univ_four]),
    fin4_forall (fun h ↦ False.elim (h (hp0 ▸ PosSemidef.zero)))
      (fun h ↦ False.elim (h (posOrth_fin3_2 rfl rfl)))
      (fun h ↦ False.elim (h (posOrth_fin3_2 rfl rfl)))
      (fun _ ↦ exact_first_col _ _ _ (by norm_num [Fin.forall_fin_succ, picardThetaKernel])),
    kahler_zero_coboundary _ _ hp0 hp_ne rfl⟩
/-- Closed `0`-binder verification of Kähler pairing `= 6` and higher-rank theta kernels. -/
theorem ground_kudlaThetaKernels_verified :
    cupPairingCycle picardHodgeQuotient picardThetaKernel picardClosedTestForm 0 = 6 ∧
      IsKudlaMillsonKernel rankTwoHodgeQuotient rankTwoThetaKernel ∧
      IsKudlaMillsonKernel ballThreeHodgeQuotient ballThreeThetaKernel ∧
      kernelMoment ballThreeThetaKernel 1 ≠ kernelMoment ballThreeThetaKernel 2 := by
  have hp0 : kernelMoment picardThetaKernel 0 = 0 := Matrix.ext
    (by norm_num [Fin.forall_fin_succ, kernelMoment, moment_apply, picardThetaKernel,
      Fin.sum_univ_succ, Fin.sum_univ_zero, map_ofNat])
  have hp_ne : ∀ k : Fin 3, kernelMoment picardThetaKernel k.succ ≠ 0 :=
    km_succ_ne_zero picardThetaKernel (by norm_num [Fin.forall_fin_succ, kernelMoment,
      moment_apply, picardThetaKernel, Fin.sum_univ_succ, Fin.sum_univ_zero, map_ofNat])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cupPairingCycle, specialCycleCochain,
      sum_zero_of_head (kernelMoment picardThetaKernel) picardThetaKernel.cycleCochain hp0 hp_ne]
    norm_num [wedgeIntegral, picardClosedTestForm, picardHodgeQuotient, picardThetaKernel,
      Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four]
  · have hr0 : kernelMoment rankTwoThetaKernel 0 = 0 := Matrix.ext
      (by norm_num [Fin.forall_fin_succ, kernelMoment, moment_apply, rankTwoThetaKernel,
        Fin.sum_univ_succ, Fin.sum_univ_zero])
    have hr_ne : ∀ k : Fin 2, kernelMoment rankTwoThetaKernel k.succ ≠ 0 :=
      km_succ_ne_zero rankTwoThetaKernel (by norm_num [Fin.forall_fin_succ, kernelMoment,
        moment_apply, rankTwoThetaKernel, Fin.sum_univ_succ, Fin.sum_univ_zero, map_ofNat])
    have hr_psd1 : (kernelMoment rankTwoThetaKernel 1).PosSemidef :=
      posSemidef_of_gram (B := Matrix.of ![![2, 0], ![0, 2]]) (by norm_num [Fin.forall_fin_succ,
        kernelMoment, moment_apply, rankTwoThetaKernel, Matrix.mul_apply, Fin.sum_univ_succ,
        Fin.sum_univ_zero, map_ofNat])
    exact ⟨by decide,
      all_cycles_closed _ _ _ (by norm_num [Fin.forall_fin_succ, rankTwoThetaKernel, dotProduct,
        Fin.sum_univ_six]),
      fin3_forall (fun h ↦ False.elim (h (hr0 ▸ PosSemidef.zero)))
        (fun h ↦ False.elim (h hr_psd1))
        (fun _ ↦ exact_first_col _ _ _ (by norm_num [Fin.forall_fin_succ, rankTwoThetaKernel])),
      kahler_zero_coboundary _ _ hr0 hr_ne rfl⟩
  · have hb0 : kernelMoment ballThreeThetaKernel 0 = 0 := Matrix.ext
      (by norm_num [Fin.forall_fin_succ, kernelMoment, moment_apply, ballThreeThetaKernel,
        Fin.sum_univ_succ, Fin.sum_univ_zero, map_ofNat])
    have hb_ne : ∀ k : Fin 3, kernelMoment ballThreeThetaKernel k.succ ≠ 0 :=
      km_succ_ne_zero ballThreeThetaKernel (by norm_num [Fin.forall_fin_succ, kernelMoment,
        moment_apply, ballThreeThetaKernel, Fin.sum_univ_succ, Fin.sum_univ_zero, map_ofNat])
    have hb_psd1 : (kernelMoment ballThreeThetaKernel 1).PosSemidef :=
      posSemidef_of_gram (B := Matrix.of ![![1, 2], ![2, 0]]) (by norm_num [Fin.forall_fin_succ,
        kernelMoment, moment_apply, ballThreeThetaKernel, Matrix.mul_apply, Fin.sum_univ_succ,
        Fin.sum_univ_zero, map_ofNat])
    have hb_psd2 : (kernelMoment ballThreeThetaKernel 2).PosSemidef :=
      posSemidef_of_gram (B := Matrix.of ![![1, -2], ![2, 0]]) (by norm_num [Fin.forall_fin_succ,
        kernelMoment, moment_apply, ballThreeThetaKernel, Matrix.mul_apply, Fin.sum_univ_succ,
        Fin.sum_univ_zero, map_ofNat])
    exact ⟨by decide,
      all_cycles_closed _ _ _ (by norm_num [Fin.forall_fin_succ, ballThreeThetaKernel, dotProduct,
        Fin.sum_univ_five]),
      fin4_forall (fun h ↦ False.elim (h (hb0 ▸ PosSemidef.zero)))
        (fun h ↦ False.elim (h hb_psd1)) (fun h ↦ False.elim (h hb_psd2))
        (fun _ ↦ exact_first_col _ _ _ (by norm_num [Fin.forall_fin_succ, ballThreeThetaKernel])),
      kahler_zero_coboundary _ _ hb0 hb_ne rfl⟩
  · intro heq
    have h01 := congrFun (congrFun heq 0) 1
    norm_num [kernelMoment, moment_apply, ballThreeThetaKernel, Fin.sum_univ_succ,
      Fin.sum_univ_zero, map_ofNat] at h01
/-- Direct ground witness of `IsLeibnizCupProduct` on `(picardHodgeQuotient, picardCupProduct)`. -/
theorem isLeibnizCupProduct_picard : IsLeibnizCupProduct picardHodgeQuotient picardCupProduct := by
  intro u v
  refine funext fun i ↦ ?_
  have hd : ∀ w : Fin 4 → ℂ,
      (picardHodgeQuotient.diffMat *ᵥ w) 2 - (picardHodgeQuotient.diffMat *ᵥ w) 3 = 0 := fun w ↦ by
    have hrow : picardHodgeQuotient.diffMat 2 = picardHodgeQuotient.diffMat 3 :=
      funext (fin4_forall (by norm_num [picardHodgeQuotient]) (by norm_num [picardHodgeQuotient])
        (by norm_num [picardHodgeQuotient]) (by norm_num [picardHodgeQuotient]))
    simp [Matrix.mulVec, hrow]
  have h0 : picardHodgeQuotient.diffMat *ᵥ (![1, 1, 0, 0] : Fin 4 → ℂ) = 0 := funext (fin4_forall
    (by norm_num [picardHodgeQuotient, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
    (by norm_num [picardHodgeQuotient, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
    (by norm_num [picardHodgeQuotient, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
    (by norm_num [picardHodgeQuotient, Matrix.mulVec, dotProduct, Fin.sum_univ_four]))
  change (picardHodgeQuotient.diffMat *ᵥ (((u 2 - u 3) * (v 2 - v 3)) • ![1, 1, 0, 0])) i =
    ((((picardHodgeQuotient.diffMat *ᵥ u) 2 - (picardHodgeQuotient.diffMat *ᵥ u) 3) * (v 2 - v 3)) •
      (![1, 1, 0, 0] : Fin 4 → ℂ) + ((u 2 - u 3) * ((picardHodgeQuotient.diffMat *ᵥ v) 2 -
        (picardHodgeQuotient.diffMat *ᵥ v) 3)) • (![1, 1, 0, 0] : Fin 4 → ℂ)) i
  rw [mulVec_smul, h0, smul_zero, hd u, hd v]
  simp
/-- Non-degeneracy of `picardCupProduct` on closed cochains of `picardHodgeQuotient`. -/
theorem picardCupProduct_nontrivial :
    picardHodgeQuotient.diffMat *ᵥ (![1, 0, 0, 1] : Fin 4 → ℂ) = 0 ∧
      picardCupProduct ![1, 0, 0, 1] ![1, 0, 0, 1] ≠ 0 :=
  ⟨funext (fin4_forall
    (by norm_num [picardHodgeQuotient, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
    (by norm_num [picardHodgeQuotient, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
    (by norm_num [picardHodgeQuotient, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
    (by norm_num [picardHodgeQuotient, Matrix.mulVec, dotProduct, Fin.sum_univ_four])),
    fun hc ↦ by
      have h0 := congrFun hc 0
      norm_num [picardCupProduct] at h0⟩
/-- **Sharpness Counterexample 1**: Non-closed test form `picardOpenTestForm` (`d_c η ≠ 0`) fails
homotopy transgression gauge invariance at `Z = I • 1 ∈ 𝓗_2`. -/
theorem nonClosed_testForm_fails_gauge :
    picardHodgeQuotient.compactDiffMat *ᵥ picardOpenTestForm ≠ 0 ∧
      kmGeneratingIntegral picardHodgeQuotient ⟨picardThetaKernel.latticeVecs,
        picardThetaKernel.cycleCochain, 0, picardThetaKernel.transgressionScale⟩
        (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) picardOpenTestForm ≠
      kmGeneratingIntegral picardHodgeQuotient picardThetaKernel
        (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) picardOpenTestForm := by
  refine ⟨fun hc ↦ ?_, fun heq ↦ ?_⟩
  · have h0 := congrFun hc 0
    simp [picardHodgeQuotient, picardOpenTestForm, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] at h0
  · have hpair : ∀ ω : Fin 4 → ℂ, wedgeIntegral picardHodgeQuotient picardOpenTestForm ω = ω 0 :=
      fun ω ↦ by simp [wedgeIntegral, picardHodgeQuotient, picardOpenTestForm,
        Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four]
    have h0 : Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 + Complex.I • 1 := by simp
    have him : hermIm (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 :=
      h0 ▸ (hermParts_of_hermitian isHermitian_zero isHermitian_one).2
    have hre : hermRe (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 :=
      h0 ▸ (hermParts_of_hermitian isHermitian_zero isHermitian_one).1
    rw [kmGeneratingIntegral, kmGeneratingIntegral, hpair, hpair] at heq
    have hdiff : (∑ k : Fin 4, (picardHodgeQuotient.diffMat *ᵥ
        kmTransgressionVal picardThetaKernel 1 k) 0) = 0 := by
      have hsub := sub_eq_zero.mpr heq.symm
      rw [thetaKernelForm, thetaKernelForm, him, hre] at hsub
      simp only [mul_zero, trace_zero, Complex.exp_zero, one_smul, Finset.sum_apply,
        ← Finset.sum_sub_distrib] at hsub
      convert hsub using 2 with k
      have hkm : kernelMoment ⟨picardThetaKernel.latticeVecs, picardThetaKernel.cycleCochain,
          0, picardThetaKernel.transgressionScale⟩ k = kernelMoment picardThetaKernel k := rfl
      simp [thetaModeCochain, hkm, kmTransgressionVal]
    have hval : (∑ k : Fin 4, (picardHodgeQuotient.diffMat *ᵥ
        kmTransgressionVal picardThetaKernel 1 k) 0) = (86 : ℂ) * Complex.exp (-2 : ℂ) := by
      rw [Fin.sum_univ_four]
      norm_num [kmTransgressionVal, trace_one, picardHodgeQuotient, picardThetaKernel,
        Matrix.vecMulVec_mulVec, dotProduct, Fin.sum_univ_four]
      ring
    exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero (-2)) (hval ▸ hdiff)
/-- **Sharpness Counterexample 2**: Indefinite Hermitian moment matrices (`β_2` on
`rankTwoThetaKernel` and `β_3` on `picardThetaKernel`) fail `PosSemidef`, carry nonzero theta mode
cochains on `X_Γ`, yet have identically zero holomorphic Fourier coefficients on closed forms. -/
theorem indefinite_moment_zero_fourier_support :
    ¬ (kernelMoment rankTwoThetaKernel 2).PosSemidef ∧
      thetaModeCochain picardHodgeQuotient picardThetaKernel 1 3 ≠ 0 ∧
      (∀ η : Fin 4 → ℂ, picardHodgeQuotient.compactDiffMat *ᵥ η = 0 →
        cupPairingCycle picardHodgeQuotient picardThetaKernel η
          (kernelMoment picardThetaKernel 3) = 0) := by
  refine ⟨not_posSemidef_of_diag_re_neg 1 (by norm_num [kernelMoment, moment_apply,
      rankTwoThetaKernel, Fin.sum_univ_succ, Fin.sum_univ_zero, map_ofNat]),
    fun hc ↦ ?_, fun η hη ↦ ?_⟩
  · have h0 := congrFun hc 0
    have hmom : (kernelMoment picardThetaKernel 3).trace = -2 := by
      norm_num [Matrix.trace, kernelMoment, moment_apply, picardThetaKernel, Fin.sum_univ_succ,
        Fin.sum_univ_zero, map_ofNat]
    rw [thetaModeCochain, Matrix.mul_one, hmom,
      show (-2 : ℂ) * (Real.pi : ℂ) * (-2 : ℂ) = 4 * (Real.pi : ℂ) by ring] at h0
    simp only [kmTransgressionVal, trace_one, Fintype.card_fin] at h0
    have hre := congrArg Complex.re h0
    norm_num [picardHodgeQuotient, picardThetaKernel, Matrix.vecMulVec_mulVec, dotProduct,
      Fin.sum_univ_four] at hre
    have he1 : (Complex.exp (4 * (Real.pi : ℂ))).re = Real.exp (4 * Real.pi) := by
      simpa using Complex.exp_ofReal_re (4 * Real.pi)
    have he2 : (Complex.exp (-2 : ℂ)).re = Real.exp (-2) := by
      simpa using Complex.exp_ofReal_re (-2)
    linarith [Real.exp_pos (4 * Real.pi), Real.exp_pos (-2)]
  · exact cupPairingCycle_eq_zero_of_not_posSemidef
      ground_unitaryHodgeQuotients_consistent.1 isKudlaMillsonKernel_picard hη
      (not_posSemidef_of_diag_re_neg 0 (by norm_num [kernelMoment, moment_apply, picardThetaKernel,
        Fin.sum_univ_succ, Fin.sum_univ_zero, map_ofNat]))
/-- **Sharpness Counterexample 3**: At `Z₀ = (2 * I) • 1 ∈ 𝓗_r` (`1 ≤ r`) under the unitary Weyl
inversion `siegelInversion r ∈ U(r, r)`, every mismatched parallel weight `w ≠ p + q` strictly
disagrees with the canonical parallel-weight `p + q` automorphy factor. -/
theorem mismatched_weight_fails_siegel_automorphy {p q r w : ℕ} (hr : 1 ≤ r) (hw : w ≠ p + q) :
    IsUpperHalfPoint (((2 : ℂ) * Complex.I) • (1 : Matrix (Fin r) (Fin r) ℂ)) ∧
      IsUnitarySiegel (siegelInversion r) ∧
      automorphyFactor w (siegelInversion r)
          (((2 : ℂ) * Complex.I) • (1 : Matrix (Fin r) (Fin r) ℂ)) ≠
        automorphyFactor (p + q) (siegelInversion r)
          (((2 : ℂ) * Complex.I) • (1 : Matrix (Fin r) (Fin r) ℂ)) := by
  set Z₀ : Matrix (Fin r) (Fin r) ℂ := ((2 : ℂ) * Complex.I) • 1
  have hpos : ((2 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℂ)).PosDef :=
    PosDef.one.smul (by positivity : (0 : ℝ) < 2)
  have h0 : Z₀ = 0 + Complex.I • ((2 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℂ)) :=
    Matrix.ext fun i j ↦ by
      simp [Z₀, Complex.real_smul]
      ring
  have hZ₀ : IsUpperHalfPoint Z₀ :=
    isUpperHalfPoint_iff_posDef.mpr
      ⟨hr, (h0 ▸ (hermParts_of_hermitian isHermitian_zero hpos.isHermitian).2).symm ▸ hpos⟩
  refine ⟨hZ₀, (isUnitarySiegel_generators isHermitian_zero).2, fun heq ↦ ?_⟩
  have hnorm_eq : ((2 : ℝ) ^ r) ^ w = ((2 : ℝ) ^ r) ^ (p + q) := by
    simpa [automorphyFactor, siegelDenom, siegelInversion, Z₀, det_neg, det_smul, Fintype.card_fin,
      norm_pow, norm_mul] using congrArg norm heq
  rw [← pow_mul, ← pow_mul] at hnorm_eq
  exact hw (Nat.eq_of_mul_eq_mul_left (by omega)
    (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hnorm_eq))

end NumberTheory.Automorphic.SpecialCycleGenerating
