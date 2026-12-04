/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SchurLoewner
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.InformationTheory.KullbackLeibler.BlockGaussian
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Proper Complex Gaussian Differential Entropy and Conditional Mutual Information

Differential entropy, linear minimum mean-square error (MMSE) residual independence, and
closed-form block mutual information and conditional mutual information for proper (circular)
complex Gaussian random vectors on `ι → ℂ`:

1. **Proper complex Gaussian differential entropy**:
   `PaperLib.InformationTheory.complexLebesgueDiffEntropy` defined as `relDiffEntropy volume μ`
   with respect to Lebesgue measure on `ι → ℂ`, exact identification with
   `multivariateDiffEntropy (μ.map (TauCeti.complexToRealEuclidean ι))`, closed form
   `d log(π e) + log det C = log det(π e C)` when `C.PosDef`, `⊥` divergence when `¬ C.PosDef`,
   Dirac boundary `⊥`, and finiteness away from `⊤` for finite second moments.
2. **MMSE residual covariance and independence**: for a partitioned proper complex Gaussian vector
   `Z ~ CN(m, S)` on `ι₁ ⊕ ι₂` with `S.PosDef`, the residual
   `(Z ∘ Sum.inl) - (S.toBlocks₁₂ * S.toBlocks₂₂⁻¹) *ᵥ (Z ∘ Sum.inr)` is independent of
   `Z ∘ Sum.inr` and follows
   `CN(m ∘ Sum.inl - S.toBlocks₁₂ S.toBlocks₂₂⁻¹ (m ∘ Sum.inr),
      Matrix.schurComplement S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂)`.
3. **Block mutual information and conditional mutual information**: exact log-determinant
   identifications for `mutualInfoRV` and `condMutualInfoRV` of partitioned proper complex
   Gaussian vectors in terms of `Matrix.schurComplement`, together with conditional-independence
   characterization `condMutualInfoRV = 0 ↔ CondIndepFun` iff the conditional cross-covariance
   block vanishes.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.InformationTheory.complexLebesgueDiffEntropy`: Lebesgue differential entropy on
  `ι → ℂ`.

## Main results

Inside `namespace PaperLib.InformationTheory`:

- `complexLebesgueDiffEntropy_def`, `complexLebesgueDiffEntropy_zero`,
  `complexLebesgueDiffEntropy_dirac`, `complexLebesgueDiffEntropy_eq_multivariateDiffEntropy_map`,
  `complexLebesgueDiffEntropy_properComplexGaussianMeasure`,
  `complexLebesgueDiffEntropy_properComplexGaussianMeasure_eq_log`,
  `complexLebesgueDiffEntropy_properComplexGaussianMeasure_of_not_posDef`,
  `complexLebesgueDiffEntropy_ne_top_of_memLp_two`.
- `indepFun_sub_mulVec_of_hasLaw_properComplexGaussianMeasure`,
  `hasLaw_sub_mulVec_of_hasLaw_properComplexGaussianMeasure`.
- `mutualInfoRV_blocks_properComplexGaussian`, `condMutualInfoRV_blocks_properComplexGaussian`,
  `condMutualInfoRV_blocks_properComplexGaussian_eq_zero_iff_schur_offdiag_zero`,
  `condMutualInfoRV_blocks_properComplexGaussian_eq_zero_iff_condIndepFun`.

## References

- F. D. Neeser and J. L. Massey, *Proper complex random processes with applications to information
  theory*, IEEE Trans. Inform. Theory **39** (1993), no. 4, 1293–1302,
  `doi:10.1109/18.243446`.
- N. R. Goodman, *Statistical analysis based on a certain multivariate complex Gaussian distribution
  (an introduction)*, Ann. Math. Statist. **34** (1963), no. 1, 152–177,
  `doi:10.1214/aoms/1177704250`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `ISBN 978-0-521-54823-6`, `doi:10.1017/cbo9781139020411`.

## Tags

complex Gaussian, differential entropy, MMSE, Schur complement, mutual information,
conditional mutual information
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix ComplexOrder

namespace PaperLib.InformationTheory

/-! ### 1. Differential entropy of proper complex Gaussian measures -/

section ComplexDiffEntropy

variable {ι : Type*} [Fintype ι]

/-- Lebesgue differential entropy `h(μ) = relDiffEntropy volume μ ∈ [-∞, +∞]` on `ι → ℂ`. -/
@[expose] noncomputable def complexLebesgueDiffEntropy (μ : Measure (ι → ℂ)) : EReal :=
  relDiffEntropy volume μ

/-- Definitional unfolding of `PaperLib.InformationTheory.complexLebesgueDiffEntropy`. -/
theorem complexLebesgueDiffEntropy_def (μ : Measure (ι → ℂ)) :
    complexLebesgueDiffEntropy μ = relDiffEntropy volume μ := rfl

/-- Complex Lebesgue differential entropy of the zero measure vanishes. -/
@[simp, grind =]
theorem complexLebesgueDiffEntropy_zero :
    complexLebesgueDiffEntropy (0 : Measure (ι → ℂ)) = 0 := by
  simp [complexLebesgueDiffEntropy_def]

private lemma relDiffEntropy_map_measurePreserving {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {mX : Measure X} {mY : Measure Y} [SigmaFinite mX]
    (μ : Measure X) [SigmaFinite μ] (e : X ≃ᵐ Y) (hm : MeasurePreserving e mX mY) :
    relDiffEntropy mY (μ.map e) = relDiffEntropy mX μ := by
  have hf := e.measurableEmbedding
  have := hf.sigmaFinite_map (μ := mX)
  have := hf.sigmaFinite_map (μ := μ)
  rw [relDiffEntropy_def, relDiffEntropy_def, ← hm.map_eq]
  congr 1
  by_cases hac : μ ≪ mX
  · rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous (hf.absolutelyContinuous_map hac),
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
      TauCeti.potentialEnergy_map (by fun_prop) hf.measurable.aemeasurable]
    exact TauCeti.potentialEnergy_congr_ae ((hf.rnDeriv_map μ mX).mono fun x hx ↦ by simp [hx])
  · have hac' : ¬ μ.map e ≪ mX.map e := fun h ↦ hac fun s hs ↦ by
      have hμs := h (by rw [hf.map_apply, hf.injective.preimage_image]; exact hs)
      rwa [hf.map_apply, hf.injective.preimage_image] at hμs
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac',
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac]

/-- Complex Lebesgue differential entropy equals the real multivariate differential entropy of the
pushforward under `TauCeti.complexToRealEuclidean ι`. -/
theorem complexLebesgueDiffEntropy_eq_multivariateDiffEntropy_map (μ : Measure (ι → ℂ))
    [SigmaFinite μ] :
    complexLebesgueDiffEntropy μ =
      multivariateDiffEntropy (μ.map (TauCeti.complexToRealEuclidean ι)) := by
  let e : (ι → ℂ) ≃ᵐ EuclideanSpace ℝ (ι ⊕ ι) :=
    (TauCeti.complexToRealEuclidean ι).toHomeomorph.toMeasurableEquiv
  have hm : MeasurePreserving e volume volume := TauCeti.volume_preserving_complexToRealEuclidean
  rw [complexLebesgueDiffEntropy_def, multivariateDiffEntropy_def]
  exact (relDiffEntropy_map_measurePreserving μ e hm).symm

/-- Every Dirac point mass on `ι → ℂ` (`Nonempty ι`) has complex differential entropy `⊥`. -/
@[simp, grind =]
theorem complexLebesgueDiffEntropy_dirac [Nonempty ι] (x : ι → ℂ) :
    complexLebesgueDiffEntropy (Measure.dirac x) = ⊥ := by
  rw [complexLebesgueDiffEntropy_eq_multivariateDiffEntropy_map,
    Measure.map_dirac' (by fun_prop), multivariateDiffEntropy_dirac]

/-- Every square-integrable probability measure `P` on `ι → ℂ` satisfies
`complexLebesgueDiffEntropy P ≠ ⊤`. -/
theorem complexLebesgueDiffEntropy_ne_top_of_memLp_two {P : Measure (ι → ℂ)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) :
    complexLebesgueDiffEntropy P ≠ ⊤ := by
  let e := TauCeti.complexToRealEuclidean ι
  have hmem : MemLp id 2 (P.map e) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id e.continuous.measurable.aemeasurable]
    exact e.toContinuousLinearMap.comp_memLp' hP
  have : IsProbabilityMeasure (P.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr ‹_›
  rw [complexLebesgueDiffEntropy_eq_multivariateDiffEntropy_map]
  exact multivariateDiffEntropy_ne_top_of_memLp_two hmem

section GaussianClosedForm

variable [DecidableEq ι]

private lemma det_re_pos_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) : 0 < A.det.re :=
  (Complex.pos_iff.mp hA.det_pos).1

/-- **Closed-form proper complex Gaussian differential entropy**: for positive-definite
`C : Matrix ι ι ℂ`, `complexLebesgueDiffEntropy (properComplexGaussianMeasure m C) = d log (π e) +
log (det C).re`. -/
theorem complexLebesgueDiffEntropy_properComplexGaussianMeasure (m : ι → ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosDef) :
    complexLebesgueDiffEntropy (properComplexGaussianMeasure m C) =
      (((Fintype.card ι : ℝ) * Real.log (Real.pi * Real.exp 1) + Real.log C.det.re : ℝ) :
        EReal) := by
  let S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := complexGaussianRealCovariance C
  have hS : S.PosDef := (posDef_complexGaussianRealCovariance_iff C).mpr hC
  have hCreal_pos : 0 < C.realify.det := (Matrix.posDef_realify_iff.mpr hC).det_pos
  have hSdet : S.det = (2⁻¹ : ℝ) ^ (2 * Fintype.card ι) * C.realify.det := by
    dsimp [S]
    rw [complexGaussianRealCovariance_def, Matrix.det_smul, Fintype.card_sum, two_mul]
  have hlogS : Real.log S.det =
      -(2 * Fintype.card ι : ℝ) * Real.log 2 + 2 * Real.log C.det.re := by
    have hCreal_det : C.realify.det = C.det.re ^ 2 := by
      rw [Matrix.det_realify]
      change Complex.normSq C.det = C.det.re ^ 2
      have h := Complex.normSq_ofReal C.det.re
      have hre : ((C.det.re : ℝ) : ℂ) = C.det := by simpa using hC.isHermitian.ofReal_re_det
      rwa [hre, ← sq] at h
    rw [hSdet, Real.log_mul (pow_ne_zero _ (by positivity)) hCreal_pos.ne',
      hCreal_det, Real.log_pow, Real.log_pow, Real.log_inv]
    push_cast
    ring
  rw [complexLebesgueDiffEntropy_eq_multivariateDiffEntropy_map,
    map_complexToRealEuclidean_properComplexGaussianMeasure,
    multivariateDiffEntropy_multivariateGaussian _ hS, hlogS]
  congr 1
  simp only [Fintype.card_sum, Nat.cast_add]
  rw [show (2 : ℝ) * Real.pi * Real.exp 1 = 2 * (Real.pi * Real.exp 1) from by ring,
    Real.log_mul (by norm_num) (mul_pos Real.pi_pos (Real.exp_pos 1)).ne']
  ring

/-- **Combined determinant form of proper complex Gaussian differential entropy**: for
positive-definite `C : Matrix ι ι ℂ`,
`complexLebesgueDiffEntropy (properComplexGaussianMeasure m C) = log ((π e)^d * (det C).re)`. -/
theorem complexLebesgueDiffEntropy_properComplexGaussianMeasure_eq_log (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : C.PosDef) :
    complexLebesgueDiffEntropy (properComplexGaussianMeasure m C) =
      ((Real.log ((Real.pi * Real.exp 1) ^ Fintype.card ι * C.det.re) : ℝ) : EReal) := by
  rw [complexLebesgueDiffEntropy_properComplexGaussianMeasure m hC]
  congr 1
  rw [Real.log_mul (pow_ne_zero _ (by positivity)) (det_re_pos_of_posDef hC).ne',
    Real.log_pow]

/-- **Degenerate proper complex Gaussian differential entropy**: whenever `C` is not positive
definite, `complexLebesgueDiffEntropy (properComplexGaussianMeasure m C) = ⊥`. -/
theorem complexLebesgueDiffEntropy_properComplexGaussianMeasure_of_not_posDef (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : ¬ C.PosDef) :
    complexLebesgueDiffEntropy (properComplexGaussianMeasure m C) = ⊥ := by
  have hS : ¬ (complexGaussianRealCovariance C).PosDef := by
    simpa [posDef_complexGaussianRealCovariance_iff] using hC
  rw [complexLebesgueDiffEntropy_eq_multivariateDiffEntropy_map,
    map_complexToRealEuclidean_properComplexGaussianMeasure,
    multivariateDiffEntropy_multivariateGaussian_of_not_posDef _ hS]

end GaussianClosedForm

end ComplexDiffEntropy

/-! ### 2. MMSE residual independence and Schur complement law -/

section MMSE

private lemma fromBlocks_of_isHermitian {ι₁ ι₂ R : Type*} [CommRing R] [StarRing R]
    {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R} (hHerm : S.IsHermitian) :
    S = Matrix.fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₁₂ᴴ S.toBlocks₂₂ := by
  ext (i | i) (j | j)
  · rfl
  · rfl
  · simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁] using (hHerm.apply (Sum.inr i) (Sum.inl j)).symm
  · rfl

private lemma fromCols_mul_fromCols_conjTranspose {ι₁ ι₂ κ τ R : Type*} [Fintype ι₁]
    [Fintype ι₂] [CommRing R] [StarRing R]
    (A : Matrix κ ι₁ R) (B : Matrix κ ι₂ R) (C : Matrix τ ι₁ R) (D : Matrix τ ι₂ R) :
    Matrix.fromCols A B * (Matrix.fromCols C D)ᴴ = A * Cᴴ + B * Dᴴ := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

private lemma mmse_cross_eq_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ} (hS : S.PosDef) :
    let L : Matrix ι₁ (ι₁ ⊕ ι₂) ℂ :=
      Matrix.fromCols 1 (-(S.toBlocks₁₂ * S.toBlocks₂₂⁻¹))
    let R₂ : Matrix ι₂ (ι₁ ⊕ ι₂) ℂ := Matrix.fromCols 0 1
    L * S * R₂ᴴ = 0 ∧
      L * S * Lᴴ = Matrix.schurComplement S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂ := by
  have hS₂₂ : S.toBlocks₂₂.PosDef := by
    simpa [Matrix.toBlocks₂₂_eq_submatrix] using hS.submatrix Sum.inr_injective
  have hinv : S.toBlocks₂₂⁻¹ * S.toBlocks₂₂ = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₂₂.isUnit)
  have hS_blk : S = Matrix.fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₁₂ᴴ S.toBlocks₂₂ :=
    fromBlocks_of_isHermitian hS.isHermitian
  let L : Matrix ι₁ (ι₁ ⊕ ι₂) ℂ := Matrix.fromCols 1 (-(S.toBlocks₁₂ * S.toBlocks₂₂⁻¹))
  have hLS : L * S =
      Matrix.fromCols (Matrix.schurComplement S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂) 0 := by
    conv_lhs => rw [hS_blk]
    rw [Matrix.fromCols_mul_fromBlocks]
    congr 1
    · simp [Matrix.schurComplement_def, sub_eq_add_neg, Matrix.mul_assoc]
    · simp [Matrix.mul_assoc, hinv]
  refine ⟨?_, ?_⟩
  · rw [hLS, fromCols_mul_fromCols_conjTranspose]
    simp
  · rw [hLS, fromCols_mul_fromCols_conjTranspose]
    simp

/-- **MMSE residual independence for partitioned proper complex Gaussians**: if `Z ~ CN(m, S)` on
`ι₁ ⊕ ι₂` with `S.PosDef`, then `(Z ∘ Sum.inl) - (S.toBlocks₁₂ * S.toBlocks₂₂⁻¹) *ᵥ (Z ∘ Sum.inr)`
is independent of `Z ∘ Sum.inr`. -/
theorem indepFun_sub_mulVec_of_hasLaw_properComplexGaussianMeasure
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {P : Measure Ω}
    {Z : Ω → (ι₁ ⊕ ι₂) → ℂ} {m : (ι₁ ⊕ ι₂) → ℂ} {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ}
    (hS : S.PosDef) (hZ : HasLaw Z (properComplexGaussianMeasure m S) P) :
    IndepFun
      (fun ω ↦ (Z ω ∘ Sum.inl) - (S.toBlocks₁₂ * S.toBlocks₂₂⁻¹) *ᵥ (Z ω ∘ Sum.inr))
      (fun ω ↦ Z ω ∘ Sum.inr) P := by
  let L : Matrix ι₁ (ι₁ ⊕ ι₂) ℂ := Matrix.fromCols 1 (-(S.toBlocks₁₂ * S.toBlocks₂₂⁻¹))
  let R₂ : Matrix ι₂ (ι₁ ⊕ ι₂) ℂ := Matrix.fromCols 0 1
  have horth : L.realify * complexGaussianRealCovariance S * R₂.realifyᵀ = 0 := by
    rw [complexGaussianRealCovariance_def, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.realify_conjTranspose, ← Matrix.realify_mul, ← Matrix.realify_mul,
      (mmse_cross_eq_zero hS).1, Matrix.realify_zero, smul_zero]
  have hX := hZ.complexToRealEuclidean_properComplexGaussianMeasure
  have hS_real : (complexGaussianRealCovariance S).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff S).mpr hS.posSemidef
  have hind := (TauCeti.Probability.indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS_real hX
    L.realify R₂.realify).mpr horth
  have hcomp := hind.comp (TauCeti.complexToRealEuclidean ι₁).symm.continuous.measurable
    (TauCeti.complexToRealEuclidean ι₂).symm.continuous.measurable
  refine hcomp.congr (ae_of_all P fun ω ↦ ?_) (ae_of_all P fun ω ↦ ?_)
  · dsimp only [Function.comp_apply]
    rw [← TauCeti.complexToRealEuclidean_mulVec, ContinuousLinearEquiv.symm_apply_apply,
      Matrix.fromCols_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, sub_eq_add_neg]
  · dsimp only [Function.comp_apply]
    rw [← TauCeti.complexToRealEuclidean_mulVec, ContinuousLinearEquiv.symm_apply_apply,
      Matrix.fromCols_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]

/-- **MMSE residual law for partitioned proper complex Gaussians**: if `Z ~ CN(m, S)` on
`ι₁ ⊕ ι₂` with `S.PosDef`, then `(Z ∘ Sum.inl) - (S.toBlocks₁₂ * S.toBlocks₂₂⁻¹) *ᵥ (Z ∘ Sum.inr)`
has law `CN(m ∘ Sum.inl - S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ *ᵥ (m ∘ Sum.inr),
Matrix.schurComplement S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂)`. -/
theorem hasLaw_sub_mulVec_of_hasLaw_properComplexGaussianMeasure
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {P : Measure Ω}
    {Z : Ω → (ι₁ ⊕ ι₂) → ℂ} {m : (ι₁ ⊕ ι₂) → ℂ} {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ}
    (hS : S.PosDef) (hZ : HasLaw Z (properComplexGaussianMeasure m S) P) :
    HasLaw
      (fun ω ↦ (Z ω ∘ Sum.inl) - (S.toBlocks₁₂ * S.toBlocks₂₂⁻¹) *ᵥ (Z ω ∘ Sum.inr))
      (properComplexGaussianMeasure
        ((m ∘ Sum.inl) - (S.toBlocks₁₂ * S.toBlocks₂₂⁻¹) *ᵥ (m ∘ Sum.inr))
        (Matrix.schurComplement S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂)) P := by
  let L : Matrix ι₁ (ι₁ ⊕ ι₂) ℂ := Matrix.fromCols 1 (-(S.toBlocks₁₂ * S.toBlocks₂₂⁻¹))
  have haff := hZ.affine_properComplexGaussianMeasure hS.posSemidef L 0
  have hLz : (fun ω ↦ L *ᵥ Z ω + 0) =
      fun ω ↦ (Z ω ∘ Sum.inl) - (S.toBlocks₁₂ * S.toBlocks₂₂⁻¹) *ᵥ (Z ω ∘ Sum.inr) := by
    funext ω
    rw [add_zero, Matrix.fromCols_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, sub_eq_add_neg]
  have hLm : L *ᵥ m + 0 =
      (m ∘ Sum.inl) - (S.toBlocks₁₂ * S.toBlocks₂₂⁻¹) *ᵥ (m ∘ Sum.inr) := by
    rw [add_zero, Matrix.fromCols_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, sub_eq_add_neg]
  rwa [hLz, hLm, (mmse_cross_eq_zero hS).2] at haff

end MMSE

/-! ### 3. Block mutual information and conditional mutual information -/

section BlockCMI

private lemma klDiv_map_measurableEquiv_cg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma mutualInfo_map_measurableEquiv_prod_cg {α α' β β' : Type*}
    [MeasurableSpace α] [MeasurableSpace α'] [MeasurableSpace β] [MeasurableSpace β']
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (e₁ : α ≃ᵐ α') (e₂ : β ≃ᵐ β') :
    mutualInfo (ρ.map (Prod.map e₁ e₂)) = mutualInfo ρ := by
  have hfst : (ρ.map (Prod.map e₁ e₂)).fst = ρ.fst.map e₁ := by
    rw [Measure.fst, Measure.map_map measurable_fst (e₁.measurable.prodMap e₂.measurable),
      show Prod.fst ∘ Prod.map e₁ e₂ = e₁ ∘ Prod.fst from rfl,
      ← Measure.map_map e₁.measurable measurable_fst, ← Measure.fst]
  have hsnd : (ρ.map (Prod.map e₁ e₂)).snd = ρ.snd.map e₂ := by
    rw [Measure.snd, Measure.map_map measurable_snd (e₁.measurable.prodMap e₂.measurable),
      show Prod.snd ∘ Prod.map e₁ e₂ = e₂ ∘ Prod.snd from rfl,
      ← Measure.map_map e₂.measurable measurable_snd, ← Measure.snd]
  rw [mutualInfo_def, mutualInfo_def, hfst, hsnd,
    Measure.map_prod_map _ _ e₁.measurable e₂.measurable]
  exact klDiv_map_measurableEquiv_cg ρ (ρ.fst.prod ρ.snd) (e₁.prodCongr e₂)

private lemma complex_ofReal_re_det {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : ((A.det.re : ℝ) : ℂ) = A.det := by
  simpa using hA.ofReal_re_det

private lemma det_re_mul_of_det_eq {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} {C : Matrix p p ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian)
    (hdet : A.det = B.det * C.det) :
    A.det.re = B.det.re * C.det.re := by
  have hcast : ((A.det.re : ℝ) : ℂ) = (((B.det.re * C.det.re : ℝ) : ℂ)) := by
    rw [complex_ofReal_re_det hA, hdet, Complex.ofReal_mul,
      complex_ofReal_re_det hB, complex_ofReal_re_det hC]
  exact Complex.ofReal_injective hcast

private lemma rCLike_normSq_det_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : RCLike.normSq A.det = A.det.re ^ 2 := by
  change Complex.normSq A.det = A.det.re ^ 2
  have h := Complex.normSq_ofReal A.det.re
  rwa [complex_ofReal_re_det hA, ← sq] at h

private lemma posDef_schurComplement_toBlocks {ι₁ ι₂ : Type*} [Finite ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ} (hS : S.PosDef) :
    (Matrix.schurComplement S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂).PosDef := by
  have hS' := hS
  rw [fromBlocks_of_isHermitian hS.isHermitian] at hS'
  exact Matrix.posDef_schurComplement_of_fromBlocks hS'

private def blockPartitionFlag {ι₁ ι₂ : Type*} :
    ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) → Bool :=
  let q : (ι₁ ⊕ ι₂) → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)
  Sum.elim q q

private def blockPartitionLeftEquiv (ι₁ ι₂ : Type*) :
    {k : (ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂) // blockPartitionFlag k = true} ≃ (ι₁ ⊕ ι₁) where
  toFun
    | ⟨Sum.inl (Sum.inl i), _⟩ => Sum.inl i
    | ⟨Sum.inr (Sum.inl i), _⟩ => Sum.inr i
    | ⟨Sum.inl (Sum.inr _), hk⟩ => False.elim (by simp [blockPartitionFlag] at hk)
    | ⟨Sum.inr (Sum.inr _), hk⟩ => False.elim (by simp [blockPartitionFlag] at hk)
  invFun := Sum.elim (fun i ↦ ⟨Sum.inl (Sum.inl i), rfl⟩)
    (fun i ↦ ⟨Sum.inr (Sum.inl i), rfl⟩)
  left_inv := fun ⟨k, hk⟩ ↦ by
    rcases k with (a | a) <;> rcases a with (i | j)
    · rfl
    · simp [blockPartitionFlag] at hk
    · rfl
    · simp [blockPartitionFlag] at hk
  right_inv := fun i ↦ by rcases i with (i | i) <;> rfl

private def blockPartitionRightEquiv (ι₁ ι₂ : Type*) :
    {k : (ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂) // ¬ blockPartitionFlag k = true} ≃ (ι₂ ⊕ ι₂) where
  toFun
    | ⟨Sum.inl (Sum.inr i), _⟩ => Sum.inl i
    | ⟨Sum.inr (Sum.inr i), _⟩ => Sum.inr i
    | ⟨Sum.inl (Sum.inl _), hk⟩ => False.elim (by simp [blockPartitionFlag] at hk)
    | ⟨Sum.inr (Sum.inl _), hk⟩ => False.elim (by simp [blockPartitionFlag] at hk)
  invFun := Sum.elim (fun i ↦ ⟨Sum.inl (Sum.inr i), by simp [blockPartitionFlag]⟩)
    (fun i ↦ ⟨Sum.inr (Sum.inr i), by simp [blockPartitionFlag]⟩)
  left_inv := fun ⟨k, hk⟩ ↦ by
    rcases k with (a | a) <;> rcases a with (i | j)
    · simp [blockPartitionFlag] at hk
    · rfl
    · simp [blockPartitionFlag] at hk
    · rfl
  right_inv := fun i ↦ by rcases i with (i | i) <;> rfl

private lemma sub_log_re_det_nonneg {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ} (hS : S.PosDef) :
    0 ≤ Real.log S.toBlocks₁₁.det.re + Real.log S.toBlocks₂₂.det.re - Real.log S.det.re := by
  have hS₁₁ : S.toBlocks₁₁.PosDef := by
    simpa [Matrix.toBlocks₁₁_eq_submatrix] using hS.submatrix Sum.inl_injective
  have hS₂₂ : S.toBlocks₂₂.PosDef := by
    simpa [Matrix.toBlocks₂₂_eq_submatrix] using hS.submatrix Sum.inr_injective
  have hfischer : S.det.re ≤ S.toBlocks₁₁.det.re * S.toBlocks₂₂.det.re := by
    simpa using hS.posSemidef.re_det_le_re_det_toBlocks₁₁_mul_re_det_toBlocks₂₂
  have hlog : Real.log S.det.re ≤ Real.log (S.toBlocks₁₁.det.re * S.toBlocks₂₂.det.re) :=
    Real.log_le_log (det_re_pos_of_posDef hS) hfischer
  rw [Real.log_mul (det_re_pos_of_posDef hS₁₁).ne' (det_re_pos_of_posDef hS₂₂).ne'] at hlog
  linarith

private lemma blockDiagOfPartition_complexGaussianRealCovariance {ι₁ ι₂ : Type*}
    (S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ) :
    Matrix.blockDiagOfPartition (fun k ↦ decide (@blockPartitionFlag ι₁ ι₂ k = true))
        (complexGaussianRealCovariance S) =
      complexGaussianRealCovariance
        (Matrix.blockDiagOfPartition (Sum.elim (fun _ ↦ true) (fun _ ↦ false)) S) := by
  ext (i | i) (j | j) <;> rcases i with (i | i) <;> rcases j with (j | j) <;>
    simp [blockPartitionFlag, Matrix.blockDiagOfPartition_apply]

/-- **Block mutual information of a partitioned proper complex Gaussian**: if `Z ~ CN(m, S)` on
`ι₁ ⊕ ι₂` with `S.PosDef`, then
`I(Z ∘ inl; Z ∘ inr) = ENNReal.ofReal (log det S₁₁ + log det S₂₂ - log det S)`. -/
theorem mutualInfoRV_blocks_properComplexGaussian
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {P : Measure Ω}
    {Z : Ω → (ι₁ ⊕ ι₂) → ℂ} {m : (ι₁ ⊕ ι₂) → ℂ} {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ}
    (hS : S.PosDef) (hZ : HasLaw Z (properComplexGaussianMeasure m S) P) :
    mutualInfoRV (fun ω ↦ Z ω ∘ Sum.inl) (fun ω ↦ Z ω ∘ Sum.inr) P =
      ENNReal.ofReal (Real.log S.toBlocks₁₁.det.re + Real.log S.toBlocks₂₂.det.re -
        Real.log S.det.re) := by
  -- Step 1: Identify block projections with complementary realified Euclidean blocks.
  let q : (ι₁ ⊕ ι₂) → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)
  let p : ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) → Prop := fun k ↦ blockPartitionFlag k = true
  let e := TauCeti.complexToRealEuclidean (ι₁ ⊕ ι₂)
  let σ₁ : {k : (ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂) // p k} ≃ (ι₁ ⊕ ι₁) := blockPartitionLeftEquiv ι₁ ι₂
  let σ₂ : {k : (ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂) // ¬ p k} ≃ (ι₂ ⊕ ι₂) := blockPartitionRightEquiv ι₁ ι₂
  let L₁ : EuclideanSpace ℝ {k // p k} ≃ᵐ (ι₁ → ℂ) :=
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ₁).toHomeomorph.trans
      (TauCeti.complexToRealEuclidean ι₁).symm.toHomeomorph).toMeasurableEquiv
  let L₂ : EuclideanSpace ℝ {k // ¬ p k} ≃ᵐ (ι₂ → ℂ) :=
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ₂).toHomeomorph.trans
      (TauCeti.complexToRealEuclidean ι₂).symm.toHomeomorph).toMeasurableEquiv
  let B : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ := Matrix.blockDiagOfPartition q S
  have hB_eq : B = Matrix.fromBlocks S.toBlocks₁₁ 0 0 S.toBlocks₂₂ := by
    ext (i | i) (j | j) <;> simp [B, q, Matrix.blockDiagOfPartition_apply] <;> rfl
  have hB_pd : B.PosDef := hS.blockDiagOfPartition q
  have hS₁₁_pd : S.toBlocks₁₁.PosDef := by
    simpa [Matrix.toBlocks₁₁_eq_submatrix] using hS.submatrix Sum.inl_injective
  have hS₂₂_pd : S.toBlocks₂₂.PosDef := by
    simpa [Matrix.toBlocks₂₂_eq_submatrix] using hS.submatrix Sum.inr_injective
  have hS_real_pd : (complexGaussianRealCovariance S).PosDef :=
    (posDef_complexGaussianRealCovariance_iff S).mpr hS
  let proj : ((ι₁ ⊕ ι₂) → ℂ) → (ι₁ → ℂ) × (ι₂ → ℂ) := fun z ↦ (z ∘ Sum.inl, z ∘ Sum.inr)
  have hproj : Measurable proj :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inl i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inr i))
  have hP_map : P.map (fun ω ↦ (Z ω ∘ Sum.inl, Z ω ∘ Sum.inr)) =
      (properComplexGaussianMeasure m S).map proj := by
    change P.map (proj ∘ Z) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable hZ.aemeasurable, hZ.map_eq]
  let gSplit : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) →
      EuclideanSpace ℝ {k // p k} × EuclideanSpace ℝ {k // ¬ p k} :=
    fun x ↦ ((EuclideanSpace.sumComplEquivProd ℝ p x).1,
      (EuclideanSpace.sumComplEquivProd ℝ p x).2)
  have hgSplit : Measurable gSplit :=
    (measurable_fst.comp (EuclideanSpace.sumComplEquivProd ℝ p).continuous.measurable).prodMk
      (measurable_snd.comp (EuclideanSpace.sumComplEquivProd ℝ p).continuous.measurable)
  have he_m : Measurable (TauCeti.complexToRealEuclidean (ι₁ ⊕ ι₂)) :=
    (TauCeti.complexToRealEuclidean (ι₁ ⊕ ι₂)).continuous.measurable
  have hgauss_map : (properComplexGaussianMeasure m S).map proj =
      ((multivariateGaussian (e m) (complexGaussianRealCovariance S)).map gSplit).map
        (Prod.map L₁ L₂) := by
    rw [← map_complexToRealEuclidean_properComplexGaussianMeasure m S,
      Measure.map_map hgSplit he_m,
      Measure.map_map (L₁.measurable.prodMap L₂.measurable) (hgSplit.comp he_m)]
    congr 1
    funext z
    ext i
    · change z (Sum.inl i) =
        (TauCeti.complexToRealEuclidean ι₁).symm
          ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ₁) (gSplit (e z)).1) i
      rw [TauCeti.complexToRealEuclidean_symm_apply]
      have hl1 : ∀ y,
          ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ₁) (gSplit (e z)).1).ofLp y =
            (gSplit (e z)).1 (σ₁.symm y) := fun y ↦ by
        rw [LinearIsometryEquiv.piLpCongrLeft_apply]
        rfl
      rw [hl1 (Sum.inl i), hl1 (Sum.inr i)]
      have hre : (gSplit (e z)).1 (σ₁.symm (Sum.inl i)) = (z (Sum.inl i)).re := by
        dsimp [gSplit]
        rw [EuclideanSpace.sumComplEquivProd_apply_fst]
        simp [e, σ₁, blockPartitionLeftEquiv, TauCeti.complexToRealEuclidean_apply]
      have him : (gSplit (e z)).1 (σ₁.symm (Sum.inr i)) = (z (Sum.inl i)).im := by
        dsimp [gSplit]
        rw [EuclideanSpace.sumComplEquivProd_apply_fst]
        simp [e, σ₁, blockPartitionLeftEquiv, TauCeti.complexToRealEuclidean_apply]
      rw [hre, him, Complex.re_add_im]
    · change z (Sum.inr i) =
        (TauCeti.complexToRealEuclidean ι₂).symm
          ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ₂) (gSplit (e z)).2) i
      rw [TauCeti.complexToRealEuclidean_symm_apply]
      have hl2 : ∀ y,
          ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ₂) (gSplit (e z)).2).ofLp y =
            (gSplit (e z)).2 (σ₂.symm y) := fun y ↦ by
        rw [LinearIsometryEquiv.piLpCongrLeft_apply]
        rfl
      rw [hl2 (Sum.inl i), hl2 (Sum.inr i)]
      have hre : (gSplit (e z)).2 (σ₂.symm (Sum.inl i)) = (z (Sum.inr i)).re := by
        dsimp [gSplit]
        rw [EuclideanSpace.sumComplEquivProd_apply_snd]
        simp [e, σ₂, blockPartitionRightEquiv, TauCeti.complexToRealEuclidean_apply]
      have him : (gSplit (e z)).2 (σ₂.symm (Sum.inr i)) = (z (Sum.inr i)).im := by
        dsimp [gSplit]
        rw [EuclideanSpace.sumComplEquivProd_apply_snd]
        simp [e, σ₂, blockPartitionRightEquiv, TauCeti.complexToRealEuclidean_apply]
      rw [hre, him, Complex.re_add_im]
  -- Step 2: Reduce mutual information to realified Gaussian KL divergence and evaluate det ratio.
  have hflag_eq : (fun k ↦ decide (p k)) =
      fun k ↦ decide (@blockPartitionFlag ι₁ ι₂ k = true) := rfl
  have hmi : mutualInfoRV (fun ω ↦ Z ω ∘ Sum.inl) (fun ω ↦ Z ω ∘ Sum.inr) P =
      klDiv (multivariateGaussian (e m) (complexGaussianRealCovariance S))
        (multivariateGaussian (e m) (complexGaussianRealCovariance B)) := by
    rw [mutualInfoRV_def, hP_map, hgauss_map, mutualInfo_map_measurableEquiv_prod_cg,
      ← mutualInfoRV_def,
      mutualInfoRV_sumCompl_multivariateGaussian (e m) hS_real_pd.posSemidef p,
      hflag_eq, blockDiagOfPartition_complexGaussianRealCovariance S]
  rw [hmi, ← blockDiagOfPartition_complexGaussianRealCovariance S, ← hflag_eq,
    klDiv_multivariateGaussian_blockDiagOfPartition (e m) hS_real_pd (fun k ↦ decide (p k)),
    hflag_eq, blockDiagOfPartition_complexGaussianRealCovariance S]
  congr 1
  have hBre : B.det.re = S.toBlocks₁₁.det.re * S.toBlocks₂₂.det.re := by
    have hBdet : B.det = S.toBlocks₁₁.det * S.toBlocks₂₂.det := by
      rw [hB_eq, Matrix.det_fromBlocks_zero₂₁]
    exact det_re_mul_of_det_eq hB_pd.isHermitian hS₁₁_pd.isHermitian hS₂₂_pd.isHermitian hBdet
  have hratio : (complexGaussianRealCovariance B).det / (complexGaussianRealCovariance S).det =
      (B.det.re / S.det.re) ^ 2 := by
    rw [complexGaussianRealCovariance_def, complexGaussianRealCovariance_def,
      Matrix.det_smul, Matrix.det_smul,
      mul_div_mul_left _ _ (pow_ne_zero _ (by positivity)),
      Matrix.det_realify, Matrix.det_realify,
      rCLike_normSq_det_of_isHermitian hB_pd.isHermitian,
      rCLike_normSq_det_of_isHermitian hS.isHermitian, div_pow]
  rw [hratio, Real.log_pow, hBre,
    Real.log_div (mul_pos (det_re_pos_of_posDef hS₁₁_pd)
      (det_re_pos_of_posDef hS₂₂_pd)).ne' (det_re_pos_of_posDef hS).ne',
    Real.log_mul (det_re_pos_of_posDef hS₁₁_pd).ne'
      (det_re_pos_of_posDef hS₂₂_pd).ne']
  push_cast
  ring

private lemma det_fromBlocks_re_sub_schur {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ} (hS : S.PosDef) :
    Real.log S.det.re - Real.log S.toBlocks₂₂.det.re =
      Real.log (Matrix.schurComplement S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂).det.re := by
  have hS₂₂ : S.toBlocks₂₂.PosDef := by
    simpa [Matrix.toBlocks₂₂_eq_submatrix] using hS.submatrix Sum.inr_injective
  have hS_blk : S = Matrix.fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₁₂ᴴ S.toBlocks₂₂ :=
    fromBlocks_of_isHermitian hS.isHermitian
  have hschur_pd : (Matrix.schurComplement S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂).PosDef :=
    posDef_schurComplement_toBlocks hS
  have hdet : S.det = S.toBlocks₂₂.det *
      (Matrix.schurComplement S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂).det := by
    let _ : Invertible S.toBlocks₂₂ := hS₂₂.isUnit.invertible
    conv_lhs => rw [hS_blk]
    rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, ← Matrix.schurComplement_def]
  have hre : S.det.re = S.toBlocks₂₂.det.re *
      (Matrix.schurComplement S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂).det.re :=
    det_re_mul_of_det_eq hS.isHermitian hS₂₂.isHermitian hschur_pd.isHermitian hdet
  rw [hre, Real.log_mul (det_re_pos_of_posDef hS₂₂).ne'
    (det_re_pos_of_posDef hschur_pd).ne']
  ring

private lemma mutualInfoRV_blocks_ac_properComplexGaussian
    {Ω ι₁ ι₂ ι₃ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃] {P : Measure Ω}
    {Z : Ω → ((ι₁ ⊕ ι₂) ⊕ ι₃) → ℂ} {m : ((ι₁ ⊕ ι₂) ⊕ ι₃) → ℂ}
    {S : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℂ}
    (hS : S.PosDef) (hZ : HasLaw Z (properComplexGaussianMeasure m S) P) :
    let f₁ : ι₁ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.inl ∘ Sum.inl
    let f₃ : ι₃ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.inr
    let f₁₃ : ι₁ ⊕ ι₃ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.elim f₁ f₃
    mutualInfoRV (fun ω ↦ Z ω ∘ Sum.inl ∘ Sum.inl) (fun ω ↦ Z ω ∘ Sum.inr) P =
      ENNReal.ofReal (Real.log (S.submatrix f₁ f₁).det.re + Real.log (S.submatrix f₃ f₃).det.re -
        Real.log (S.submatrix f₁₃ f₁₃).det.re) := by
  let f₁ : ι₁ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.inl ∘ Sum.inl
  let f₃ : ι₃ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.inr
  let f₁₃ : ι₁ ⊕ ι₃ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.elim f₁ f₃
  have hf₁₃_inj : Function.Injective f₁₃ := by
    rintro (a | a) (b | b) h <;> simp [f₁₃, f₁, f₃] at h ⊢ <;> simp [h]
  have hS₁₃ : (S.submatrix f₁₃ f₁₃).PosDef := hS.submatrix hf₁₃_inj
  have hAC_law : HasLaw (fun ω ↦ Z ω ∘ f₁₃)
      (properComplexGaussianMeasure (m ∘ f₁₃) (S.submatrix f₁₃ f₁₃)) P :=
    hZ.comp_properComplexGaussianMeasure hS.posSemidef f₁₃
  have h1 := mutualInfoRV_blocks_properComplexGaussian hS₁₃ hAC_law
  have hf1 : (fun ω ↦ (Z ω ∘ f₁₃) ∘ Sum.inl) = fun ω ↦ Z ω ∘ Sum.inl ∘ Sum.inl := rfl
  have hf3 : (fun ω ↦ (Z ω ∘ f₁₃) ∘ Sum.inr) = fun ω ↦ Z ω ∘ Sum.inr := rfl
  have hb₁₁ : (S.submatrix f₁₃ f₁₃).toBlocks₁₁ = S.submatrix f₁ f₁ := by ext i j; rfl
  have hb₂₂ : (S.submatrix f₁₃ f₁₃).toBlocks₂₂ = S.submatrix f₃ f₃ := by ext i j; rfl
  rwa [hf1, hf3, hb₁₁, hb₂₂] at h1

private lemma mutualInfoRV_blocks_a_cb_properComplexGaussian
    {Ω ι₁ ι₂ ι₃ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ((ι₁ ⊕ ι₂) ⊕ ι₃) → ℂ} {m : ((ι₁ ⊕ ι₂) ⊕ ι₃) → ℂ}
    {S : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℂ}
    (hS : S.PosDef) (hZ : HasLaw Z (properComplexGaussianMeasure m S) P) :
    let f₁ : ι₁ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.inl ∘ Sum.inl
    let f₂ : ι₂ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.inl ∘ Sum.inr
    let f₃ : ι₃ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.inr
    let f₂₃ : ι₂ ⊕ ι₃ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.elim f₂ f₃
    mutualInfoRV (fun ω ↦ Z ω ∘ Sum.inl ∘ Sum.inl)
        (fun ω ↦ (Z ω ∘ Sum.inr, Z ω ∘ Sum.inl ∘ Sum.inr)) P =
      ENNReal.ofReal (Real.log (S.submatrix f₁ f₁).det.re + Real.log (S.submatrix f₂₃ f₂₃).det.re -
        Real.log S.det.re) := by
  let f₁ : ι₁ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.inl ∘ Sum.inl
  let f₂ : ι₂ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.inl ∘ Sum.inr
  let f₃ : ι₃ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.inr
  let f₂₃ : ι₂ ⊕ ι₃ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.elim f₂ f₃
  let f₃₂ : ι₃ ⊕ ι₂ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.elim f₃ f₂
  let f₁₃₂ : ι₁ ⊕ (ι₃ ⊕ ι₂) → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.elim f₁ f₃₂
  let σ_all : (ι₁ ⊕ (ι₃ ⊕ ι₂)) ≃ ((ι₁ ⊕ ι₂) ⊕ ι₃) :=
    { toFun := f₁₃₂
      invFun := Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) (Sum.inr ∘ Sum.inl)
      left_inv := fun i ↦ by rcases i with (i | (i | i)) <;> rfl
      right_inv := fun i ↦ by rcases i with ((i | i) | i) <;> rfl }
  have hS₁₃₂ : (S.submatrix f₁₃₂ f₁₃₂).PosDef := hS.submatrix σ_all.injective
  have hACB_law : HasLaw (fun ω ↦ Z ω ∘ f₁₃₂)
      (properComplexGaussianMeasure (m ∘ f₁₃₂) (S.submatrix f₁₃₂ f₁₃₂)) P :=
    hZ.comp_properComplexGaussianMeasure hS.posSemidef f₁₃₂
  let eCB : (ι₃ ⊕ ι₂ → ℂ) ≃ᵐ ((ι₃ → ℂ) × (ι₂ → ℂ)) :=
    { toFun := fun g ↦ (g ∘ Sum.inl, g ∘ Sum.inr)
      invFun := fun p ↦ Sum.elim p.1 p.2
      left_inv := fun g ↦ by ext (i | i) <;> rfl
      right_inv := fun ⟨g₁, g₂⟩ ↦ by ext <;> rfl
      measurable_toFun := (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inl i)).prodMk
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inr i))
      measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
        rcases i with (i | i)
        · exact (measurable_pi_apply i).comp measurable_fst
        · exact (measurable_pi_apply i).comp measurable_snd }
  have hmap_eq : (P.map fun ω ↦ (Z ω ∘ Sum.inl ∘ Sum.inl,
        (Z ω ∘ Sum.inr, Z ω ∘ Sum.inl ∘ Sum.inr))) =
      (P.map fun ω ↦ ((Z ω ∘ f₁₃₂) ∘ Sum.inl, (Z ω ∘ f₁₃₂) ∘ Sum.inr)).map
        (Prod.map (MeasurableEquiv.refl (ι₁ → ℂ)) eCB) := by
    have hm1 : AEMeasurable
        (fun ω ↦ ((Z ω ∘ f₁₃₂) ∘ Sum.inl, (Z ω ∘ f₁₃₂) ∘ Sum.inr)) P :=
      ((continuous_pi fun i ↦ continuous_apply (f₁ i)).measurable.comp_aemeasurable
        hZ.aemeasurable).prodMk
        ((continuous_pi fun i ↦ continuous_apply (f₃₂ i)).measurable.comp_aemeasurable
          hZ.aemeasurable)
    rw [AEMeasurable.map_map_of_aemeasurable
      ((MeasurableEquiv.refl (ι₁ → ℂ)).measurable.prodMap eCB.measurable).aemeasurable hm1]
    rfl
  have h1 : mutualInfoRV (fun ω ↦ Z ω ∘ Sum.inl ∘ Sum.inl)
        (fun ω ↦ (Z ω ∘ Sum.inr, Z ω ∘ Sum.inl ∘ Sum.inr)) P =
      mutualInfoRV (fun ω ↦ (Z ω ∘ f₁₃₂) ∘ Sum.inl)
        (fun ω ↦ (Z ω ∘ f₁₃₂) ∘ Sum.inr) P := by
    rw [mutualInfoRV_def, mutualInfoRV_def, hmap_eq, mutualInfo_map_measurableEquiv_prod_cg]
  rw [h1, mutualInfoRV_blocks_properComplexGaussian hS₁₃₂ hACB_law]
  have hb₁₁ : (S.submatrix f₁₃₂ f₁₃₂).toBlocks₁₁ = S.submatrix f₁ f₁ := by ext i j; rfl
  have hcb : ((S.submatrix f₁₃₂ f₁₃₂).toBlocks₂₂).det = (S.submatrix f₂₃ f₂₃).det := by
    have hsub : (S.submatrix f₁₃₂ f₁₃₂).toBlocks₂₂ =
        (S.submatrix f₂₃ f₂₃).submatrix (Equiv.sumComm ι₃ ι₂) (Equiv.sumComm ι₃ ι₂) := by
      ext (i | i) (j | j) <;> rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hall : (S.submatrix f₁₃₂ f₁₃₂).det = S.det := by
    change (S.submatrix σ_all σ_all).det = S.det
    exact Matrix.det_submatrix_equiv_self σ_all S
  rw [hb₁₁, hcb, hall]

private lemma condMutualInfoRV_blocks_properComplexGaussian_aux
    {Ω ι₁ ι₂ ι₃ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ((ι₁ ⊕ ι₂) ⊕ ι₃) → ℂ} {m : ((ι₁ ⊕ ι₂) ⊕ ι₃) → ℂ}
    {S : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℂ}
    (hS : S.PosDef) (hZ : HasLaw Z (properComplexGaussianMeasure m S) P) :
    let T := Matrix.schurComplement S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂
    condMutualInfoRV (fun ω ↦ Z ω ∘ Sum.inl ∘ Sum.inl)
        (fun ω ↦ Z ω ∘ Sum.inl ∘ Sum.inr) (fun ω ↦ Z ω ∘ Sum.inr) P =
      ENNReal.ofReal (Real.log T.toBlocks₁₁.det.re + Real.log T.toBlocks₂₂.det.re -
        Real.log T.det.re) ∧
      ENNReal.ofReal (Real.log T.toBlocks₁₁.det.re + Real.log T.toBlocks₂₂.det.re -
        Real.log T.det.re) =
      ENNReal.ofReal
        (Real.log (Matrix.schurComplement (S.submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl))
            (S.submatrix (Sum.inl ∘ Sum.inl) Sum.inr)
            (S.submatrix Sum.inr Sum.inr)).det.re -
          Real.log (Matrix.schurComplement (S.submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl))
            (S.submatrix (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr))
            (S.submatrix (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)
              (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr))).det.re) := by
  dsimp only
  -- Step 1: Set up block projections and apply the mutual-information chain rule.
  let Z_A := fun ω ↦ Z ω ∘ Sum.inl ∘ Sum.inl
  let Z_B := fun ω ↦ Z ω ∘ Sum.inl ∘ Sum.inr
  let Z_C := fun ω ↦ Z ω ∘ Sum.inr
  have hZ_A : AEMeasurable Z_A P :=
    (continuous_pi fun i ↦ continuous_apply (Sum.inl (Sum.inl i))).measurable.comp_aemeasurable
      hZ.aemeasurable
  have hZ_B : AEMeasurable Z_B P :=
    (continuous_pi fun i ↦ continuous_apply (Sum.inl (Sum.inr i))).measurable.comp_aemeasurable
      hZ.aemeasurable
  have hZ_C : AEMeasurable Z_C P :=
    (continuous_pi fun i ↦ continuous_apply (Sum.inr i)).measurable.comp_aemeasurable
      hZ.aemeasurable
  have hchain := mutualInfoRV_prod_right_eq_add_condMutualInfoRV hZ_A hZ_B hZ_C
  let f₁ : ι₁ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.inl ∘ Sum.inl
  let f₂ : ι₂ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.inl ∘ Sum.inr
  let f₃ : ι₃ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.inr
  let f₁₃ : ι₁ ⊕ ι₃ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.elim f₁ f₃
  let f₂₃ : ι₂ ⊕ ι₃ → (ι₁ ⊕ ι₂) ⊕ ι₃ := Sum.elim f₂ f₃
  have hf₁₃_inj : Function.Injective f₁₃ := by
    rintro (a | a) (b | b) h <;> simp [f₁₃, f₁, f₃] at h ⊢ <;> simp [h]
  have hf₂₃_inj : Function.Injective f₂₃ := by
    rintro (a | a) (b | b) h <;> simp [f₂₃, f₂, f₃] at h ⊢ <;> simp [h]
  have hS₁₃ : (S.submatrix f₁₃ f₁₃).PosDef := hS.submatrix hf₁₃_inj
  have hS₂₃ : (S.submatrix f₂₃ f₂₃).PosDef := hS.submatrix hf₂₃_inj
  have hmi_AC := mutualInfoRV_blocks_ac_properComplexGaussian hS hZ
  have hmi_ACB := mutualInfoRV_blocks_a_cb_properComplexGaussian hS hZ
  -- Step 2: Identify the Schur complement `T` and its diagonal block log-determinants.
  let T := Matrix.schurComplement S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂
  have hT_pd : T.PosDef := posDef_schurComplement_toBlocks hS
  have hT₁₁_eq : T.toBlocks₁₁ = Matrix.schurComplement (S.submatrix f₁ f₁)
      (S.submatrix f₁ f₃) (S.submatrix f₃ f₃) := by
    ext i j
    simp only [T, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.schurComplement_apply,
      Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.toBlocks₁₁,
      Matrix.toBlocks₁₂, Matrix.toBlocks₂₂]
    rfl
  have hT₂₂_eq : T.toBlocks₂₂ = Matrix.schurComplement (S.submatrix f₂ f₂)
      (S.submatrix f₂ f₃) (S.submatrix f₃ f₃) := by
    ext i j
    simp only [T, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.schurComplement_apply,
      Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.toBlocks₁₁,
      Matrix.toBlocks₁₂, Matrix.toBlocks₂₂]
    rfl
  have hlog₁ : Real.log (S.submatrix f₁₃ f₁₃).det.re - Real.log (S.submatrix f₃ f₃).det.re =
      Real.log T.toBlocks₁₁.det.re := by
    have hb₁₁ : (S.submatrix f₁₃ f₁₃).toBlocks₁₁ = S.submatrix f₁ f₁ := by ext i j; rfl
    have hb₁₂ : (S.submatrix f₁₃ f₁₃).toBlocks₁₂ = S.submatrix f₁ f₃ := by ext i j; rfl
    have hb₂₂ : (S.submatrix f₁₃ f₁₃).toBlocks₂₂ = S.submatrix f₃ f₃ := by ext i j; rfl
    have h := det_fromBlocks_re_sub_schur hS₁₃
    rwa [hb₁₁, hb₁₂, hb₂₂, ← hT₁₁_eq] at h
  have hlog₂ : Real.log (S.submatrix f₂₃ f₂₃).det.re - Real.log (S.submatrix f₃ f₃).det.re =
      Real.log T.toBlocks₂₂.det.re := by
    have hb₁₁ : (S.submatrix f₂₃ f₂₃).toBlocks₁₁ = S.submatrix f₂ f₂ := by ext i j; rfl
    have hb₁₂ : (S.submatrix f₂₃ f₂₃).toBlocks₁₂ = S.submatrix f₂ f₃ := by ext i j; rfl
    have hb₂₂ : (S.submatrix f₂₃ f₂₃).toBlocks₂₂ = S.submatrix f₃ f₃ := by ext i j; rfl
    have h := det_fromBlocks_re_sub_schur hS₂₃
    rwa [hb₁₁, hb₁₂, hb₂₂, ← hT₂₂_eq] at h
  have hlog_T : Real.log S.det.re - Real.log (S.submatrix f₃ f₃).det.re =
      Real.log T.det.re := by
    have hb₂₂ : S.toBlocks₂₂ = S.submatrix f₃ f₃ := by ext i j; rfl
    simpa [T, hb₂₂] using det_fromBlocks_re_sub_schur hS
  let σ_assoc : (ι₁ ⊕ (ι₂ ⊕ ι₃)) ≃ ((ι₁ ⊕ ι₂) ⊕ ι₃) := (Equiv.sumAssoc ι₁ ι₂ ι₃).symm
  have hS_assoc_pd : (S.submatrix σ_assoc σ_assoc).PosDef := hS.submatrix σ_assoc.injective
  have hlog_ABC : Real.log S.det.re - Real.log (S.submatrix f₂₃ f₂₃).det.re =
      Real.log (Matrix.schurComplement (S.submatrix f₁ f₁) (S.submatrix f₁ f₂₃)
        (S.submatrix f₂₃ f₂₃)).det.re := by
    have hb₁₁ : (S.submatrix σ_assoc σ_assoc).toBlocks₁₁ = S.submatrix f₁ f₁ := by ext i j; rfl
    have hb₁₂ : (S.submatrix σ_assoc σ_assoc).toBlocks₁₂ = S.submatrix f₁ f₂₃ := by
      ext i (j | j) <;> rfl
    have hb₂₂ : (S.submatrix σ_assoc σ_assoc).toBlocks₂₂ = S.submatrix f₂₃ f₂₃ := by
      ext (i | i) (j | j) <;> rfl
    have hdet_eq : (S.submatrix σ_assoc σ_assoc).det = S.det :=
      Matrix.det_submatrix_equiv_self σ_assoc S
    have h := det_fromBlocks_re_sub_schur hS_assoc_pd
    rwa [hdet_eq, hb₁₁, hb₁₂, hb₂₂] at h
  -- Step 3: Subtract `I(Z_A; Z_C)` from `I(Z_A; (Z_C, Z_B))` in `ℝ≥0∞`.
  have hdiff_eq :
      (Real.log (S.submatrix f₁ f₁).det.re + Real.log (S.submatrix f₂₃ f₂₃).det.re -
          Real.log S.det.re) -
        (Real.log (S.submatrix f₁ f₁).det.re + Real.log (S.submatrix f₃ f₃).det.re -
          Real.log (S.submatrix f₁₃ f₁₃).det.re) =
      Real.log T.toBlocks₁₁.det.re + Real.log T.toBlocks₂₂.det.re - Real.log T.det.re := by
    linarith [hlog₁, hlog₂, hlog_T]
  have hdiff_eq₂ :
      Real.log T.toBlocks₁₁.det.re + Real.log T.toBlocks₂₂.det.re - Real.log T.det.re =
      Real.log (Matrix.schurComplement (S.submatrix f₁ f₁) (S.submatrix f₁ f₃)
          (S.submatrix f₃ f₃)).det.re -
        Real.log (Matrix.schurComplement (S.submatrix f₁ f₁) (S.submatrix f₁ f₂₃)
          (S.submatrix f₂₃ f₂₃)).det.re := by
    rw [← hT₁₁_eq]
    linarith [hlog₁, hlog₂, hlog_T, hlog_ABC]
  have hAC_nonneg : 0 ≤ Real.log (S.submatrix f₁ f₁).det.re +
      Real.log (S.submatrix f₃ f₃).det.re - Real.log (S.submatrix f₁₃ f₁₃).det.re := by
    have hb₁₁ : (S.submatrix f₁₃ f₁₃).toBlocks₁₁ = S.submatrix f₁ f₁ := by ext i j; rfl
    have hb₂₂ : (S.submatrix f₁₃ f₁₃).toBlocks₂₂ = S.submatrix f₃ f₃ := by ext i j; rfl
    simpa [hb₁₁, hb₂₂] using sub_log_re_det_nonneg hS₁₃
  have hT_nonneg : 0 ≤ Real.log T.toBlocks₁₁.det.re + Real.log T.toBlocks₂₂.det.re -
      Real.log T.det.re := sub_log_re_det_nonneg hT_pd
  rw [hmi_ACB, hmi_AC] at hchain
  have hadd : ENNReal.ofReal (Real.log (S.submatrix f₁ f₁).det.re +
        Real.log (S.submatrix f₃ f₃).det.re - Real.log (S.submatrix f₁₃ f₁₃).det.re) +
      ENNReal.ofReal (Real.log T.toBlocks₁₁.det.re + Real.log T.toBlocks₂₂.det.re -
        Real.log T.det.re) =
      ENNReal.ofReal (Real.log (S.submatrix f₁ f₁).det.re + Real.log (S.submatrix f₂₃ f₂₃).det.re -
        Real.log S.det.re) := by
    rw [← ENNReal.ofReal_add hAC_nonneg hT_nonneg, ← hdiff_eq]
    congr 1
    ring
  rw [← hadd] at hchain
  have hcmi := (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hchain.symm
  exact ⟨hcmi, by rw [hdiff_eq₂]⟩

/-- **Block conditional mutual information of a partitioned proper complex Gaussian**: for
`Z ~ CN(m, S)` on `(ι₁ ⊕ ι₂) ⊕ ι₃` with `S.PosDef`, writing `A = Z ∘ inl ∘ inl`,
`B = Z ∘ inl ∘ inr`, and `C = Z ∘ inr`,
`I(A; B | C) = ENNReal.ofReal (log det Σ_{A|C} - log det Σ_{A|BC})`. -/
theorem condMutualInfoRV_blocks_properComplexGaussian
    {Ω ι₁ ι₂ ι₃ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ((ι₁ ⊕ ι₂) ⊕ ι₃) → ℂ} {m : ((ι₁ ⊕ ι₂) ⊕ ι₃) → ℂ}
    {S : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℂ}
    (hS : S.PosDef) (hZ : HasLaw Z (properComplexGaussianMeasure m S) P) :
    condMutualInfoRV (fun ω ↦ Z ω ∘ Sum.inl ∘ Sum.inl)
        (fun ω ↦ Z ω ∘ Sum.inl ∘ Sum.inr) (fun ω ↦ Z ω ∘ Sum.inr) P =
      ENNReal.ofReal
        (Real.log (Matrix.schurComplement (S.submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl))
            (S.submatrix (Sum.inl ∘ Sum.inl) Sum.inr)
            (S.submatrix Sum.inr Sum.inr)).det.re -
          Real.log (Matrix.schurComplement (S.submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl))
            (S.submatrix (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr))
            (S.submatrix (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)
              (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr))).det.re) :=
  (condMutualInfoRV_blocks_properComplexGaussian_aux hS hZ).1.trans
    (condMutualInfoRV_blocks_properComplexGaussian_aux hS hZ).2

/-- **Zero conditional mutual information iff vanishing conditional cross-covariance**: for
`Z ~ CN(m, S)` on `(ι₁ ⊕ ι₂) ⊕ ι₃` with `S.PosDef`, `I(A; B | C) = 0` if and only if the
off-diagonal block `(Matrix.schurComplement S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂).toBlocks₁₂`
vanishes. -/
theorem condMutualInfoRV_blocks_properComplexGaussian_eq_zero_iff_schur_offdiag_zero
    {Ω ι₁ ι₂ ι₃ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ((ι₁ ⊕ ι₂) ⊕ ι₃) → ℂ} {m : ((ι₁ ⊕ ι₂) ⊕ ι₃) → ℂ}
    {S : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℂ}
    (hS : S.PosDef) (hZ : HasLaw Z (properComplexGaussianMeasure m S) P) :
    condMutualInfoRV (fun ω ↦ Z ω ∘ Sum.inl ∘ Sum.inl)
        (fun ω ↦ Z ω ∘ Sum.inl ∘ Sum.inr) (fun ω ↦ Z ω ∘ Sum.inr) P = 0 ↔
      (Matrix.schurComplement S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂).toBlocks₁₂ = 0 := by
  let T := Matrix.schurComplement S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂
  have hT_pd : T.PosDef := posDef_schurComplement_toBlocks hS
  have hT₁₁_pd : T.toBlocks₁₁.PosDef := by
    simpa [Matrix.toBlocks₁₁_eq_submatrix] using hT_pd.submatrix Sum.inl_injective
  have hT₂₂_pd : T.toBlocks₂₂.PosDef := by
    simpa [Matrix.toBlocks₂₂_eq_submatrix] using hT_pd.submatrix Sum.inr_injective
  have hT_blk : T = Matrix.fromBlocks T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₁₂ᴴ T.toBlocks₂₂ :=
    fromBlocks_of_isHermitian hT_pd.isHermitian
  have hnonneg : 0 ≤ Real.log T.toBlocks₁₁.det.re + Real.log T.toBlocks₂₂.det.re -
      Real.log T.det.re := sub_log_re_det_nonneg hT_pd
  rw [(condMutualInfoRV_blocks_properComplexGaussian_aux hS hZ).1, ENNReal.ofReal_eq_zero]
  have hzero : (Real.log T.toBlocks₁₁.det.re + Real.log T.toBlocks₂₂.det.re -
      Real.log T.det.re ≤ 0) ↔ T.det = T.toBlocks₁₁.det * T.toBlocks₂₂.det := by
    constructor
    · intro hle
      have heq : Real.log T.det.re =
          Real.log (T.toBlocks₁₁.det.re * T.toBlocks₂₂.det.re) := by
        rw [Real.log_mul (det_re_pos_of_posDef hT₁₁_pd).ne'
          (det_re_pos_of_posDef hT₂₂_pd).ne']
        linarith
      have hre : T.det.re = T.toBlocks₁₁.det.re * T.toBlocks₂₂.det.re :=
        Real.log_injOn_pos (det_re_pos_of_posDef hT_pd)
          (mul_pos (det_re_pos_of_posDef hT₁₁_pd) (det_re_pos_of_posDef hT₂₂_pd)) heq
      rw [← complex_ofReal_re_det hT_pd.isHermitian, ← complex_ofReal_re_det hT₁₁_pd.isHermitian,
        ← complex_ofReal_re_det hT₂₂_pd.isHermitian, ← Complex.ofReal_mul, hre]
    · intro hdet
      have hre : T.det.re = T.toBlocks₁₁.det.re * T.toBlocks₂₂.det.re :=
        det_re_mul_of_det_eq hT_pd.isHermitian hT₁₁_pd.isHermitian hT₂₂_pd.isHermitian hdet
      rw [hre, Real.log_mul (det_re_pos_of_posDef hT₁₁_pd).ne'
        (det_re_pos_of_posDef hT₂₂_pd).ne']
      linarith
  rw [hzero]
  conv_lhs => rw [hT_blk]
  exact Matrix.PosDef.det_fromBlocks_eq_iff (by rwa [← hT_blk])

/-- **Conditional independence characterization for partitioned proper complex Gaussians**:
on a standard Borel space `Ω`, for measurable `Z ~ CN(m, S)` on `(ι₁ ⊕ ι₂) ⊕ ι₃` with
`S.PosDef`, `Z_A` and `Z_B` are conditionally independent given `Z_C` if and only if
`(Matrix.schurComplement S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂).toBlocks₁₂ = 0`. -/
theorem condMutualInfoRV_blocks_properComplexGaussian_eq_zero_iff_condIndepFun
    {Ω ι₁ ι₂ ι₃ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ((ι₁ ⊕ ι₂) ⊕ ι₃) → ℂ} {m : ((ι₁ ⊕ ι₂) ⊕ ι₃) → ℂ}
    {S : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℂ}
    (hS : S.PosDef) (hZm : Measurable Z)
    (hZ : HasLaw Z (properComplexGaussianMeasure m S) P) :
    ((fun ω ↦ Z ω ∘ Sum.inl ∘ Sum.inl) ⟂ᵢ[(fun ω ↦ Z ω ∘ Sum.inr),
        (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (Sum.inr i)).comp hZm); P]
      (fun ω ↦ Z ω ∘ Sum.inl ∘ Sum.inr)) ↔
      (Matrix.schurComplement S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂).toBlocks₁₂ = 0 := by
  have hA : Measurable (fun ω ↦ Z ω ∘ Sum.inl ∘ Sum.inl) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (Sum.inl (Sum.inl i))).comp hZm
  have hB : Measurable (fun ω ↦ Z ω ∘ Sum.inl ∘ Sum.inr) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (Sum.inl (Sum.inr i))).comp hZm
  have hC : Measurable (fun ω ↦ Z ω ∘ Sum.inr) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (Sum.inr i)).comp hZm
  rw [← condMutualInfoRV_eq_zero_iff_condIndepFun hA hB hC]
  exact condMutualInfoRV_blocks_properComplexGaussian_eq_zero_iff_schur_offdiag_zero hS hZ

end BlockCMI

end PaperLib.InformationTheory
