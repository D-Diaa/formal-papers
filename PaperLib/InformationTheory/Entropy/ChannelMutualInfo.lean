/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Channel Mutual Information: Bivariate Gaussian, Binary Symmetric, and Sparse Binary Channels

Closed-form mutual information, joint probability mass functions, and differential-entropy
decompositions for canonical continuous and discrete memoryless communication channels, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Bivariate correlated Gaussian channel**: unit-variance $2 \times 2$ correlation matrix
   `PaperLib.InformationTheory.correlatedUnitGaussianCov r`, determinant `1 - r ^ 2`, positive
   definiteness for `|r| < 1`, closed-form differential entropy
   `PaperLib.InformationTheory.multivariateDiffEntropy_bivariateUnitGaussian`, mutual information
   `PaperLib.InformationTheory.bivariateGaussianMutualInfo r = -(1 / 2) * log (1 - r ^ 2)` in
   logarithmic, square-root ratio, marginal-minus-joint differential-entropy, and
   `Empty`-conditioned `gaussianCondMutualInfo` forms, plus nonnegativity, zero-correlation
   vanishing, and strict positivity.
2. **Binary symmetric channel (BSC) with overlap `m ∈ [-1, 1]`**: explicit joint law
   `PaperLib.InformationTheory.bscJointPMF m hm` on `Bool × Bool`, mutual information
   `PaperLib.InformationTheory.bscMutualInfo m = log 2 - h_bin((1 + m) / 2)` in natural-logarithm
   and base-`2` bit expansions, exact identification with `InformationTheory.mutualInfo`, range
   bounds `[0, log 2]`, and boundary evaluations at `m = 0, ±1`.
3. **Asymmetric sparse binary channel**: conditional crossover error probabilities
   `PaperLib.InformationTheory.sparseChannelError₁ p m = 1 - m / p` and
   `PaperLib.InformationTheory.sparseChannelError₀ p q m = (q - m) / (1 - p)`, genuine joint
   distribution `PaperLib.InformationTheory.sparseChannelJointPMF` on `Bool × Bool` with marginals
   `(1 - p, p)` and `(1 - q, q)` and overlap `m`, exact mutual information
   `h_bin(q) - p * h_bin(1 - m / p) - (1 - p) * h_bin((q - m) / (1 - p))`, and reduction to
   `PaperLib.InformationTheory.bscJointPMF` at `p = q = 1 / 2`.

## Main definitions

- `PaperLib.InformationTheory.correlatedUnitGaussianCov`: $2 \times 2$ unit-variance correlation
  matrix `![![1, r], ![r, 1]]`.
- `PaperLib.InformationTheory.bivariateGaussianMutualInfo`: bivariate Gaussian mutual information
  `-(1 / 2) * Real.log (1 - r ^ 2)` in nats.
- `PaperLib.InformationTheory.bivariateGaussianCondEquiv`,
  `PaperLib.InformationTheory.bivariateGaussianCondCov`: coordinate reindexing onto
  `Empty ⊕ (Fin 1 ⊕ Fin 1)` for empty-conditioned Gaussian conditional mutual information.
- `PaperLib.InformationTheory.bscJointPMF`, `PaperLib.InformationTheory.bscMutualInfo`: joint law
  on `Bool × Bool` and mutual information for the binary symmetric channel with overlap
  `m ∈ [-1, 1]`.
- `PaperLib.InformationTheory.sparseChannelError₁`,
  `PaperLib.InformationTheory.sparseChannelError₀`,
  `PaperLib.InformationTheory.sparseChannelJointPMF`: conditional crossover error probabilities and
  joint law on `Bool × Bool` for the asymmetric sparse binary channel.

## Main results

- `PaperLib.InformationTheory.det_correlatedUnitGaussianCov`,
  `PaperLib.InformationTheory.posDef_correlatedUnitGaussianCov`,
  `PaperLib.InformationTheory.multivariateDiffEntropy_bivariateUnitGaussian`,
  `PaperLib.InformationTheory.bivariateGaussianMutualInfo_eq_log_sqrt`,
  `PaperLib.InformationTheory.bivariateGaussianMutualInfo_eq_diffEntropy_sub`,
  `PaperLib.InformationTheory.bivariateGaussianMutualInfo_eq_gaussianCondMutualInfo`,
  `PaperLib.InformationTheory.bivariateGaussianMutualInfo_nonneg`,
  `PaperLib.InformationTheory.bivariateGaussianMutualInfo_zero`,
  `PaperLib.InformationTheory.bivariateGaussianMutualInfo_pos`,
  `PaperLib.InformationTheory.bivariateGaussianMutualInfo_eq_zero_iff`: positive definiteness,
  differential entropy, equivalent mutual-information representations, and positivity properties of
  the bivariate correlated Gaussian channel.
- `PaperLib.InformationTheory.map_fst_bscJointPMF`,
  `PaperLib.InformationTheory.map_snd_bscJointPMF`,
  `PaperLib.InformationTheory.bscMutualInfo_eq_expanded`,
  `PaperLib.InformationTheory.bscMutualInfo_base_two`,
  `PaperLib.InformationTheory.toReal_mutualInfo_bscJointPMF`,
  `PaperLib.InformationTheory.bscMutualInfo_nonneg`,
  `PaperLib.InformationTheory.bscMutualInfo_le_log_two`,
  `PaperLib.InformationTheory.bscMutualInfo_zero`,
  `PaperLib.InformationTheory.bscMutualInfo_one`,
  `PaperLib.InformationTheory.bscMutualInfo_neg_one`,
  `PaperLib.InformationTheory.bscMutualInfo_pos_iff`: uniform marginals, logarithmic expansions,
  measure-theoretic mutual-information bridge, and sharp bounds for the BSC.
- `PaperLib.InformationTheory.sparseChannelError₁_nonneg`,
  `PaperLib.InformationTheory.sparseChannelError₁_le_one`,
  `PaperLib.InformationTheory.sparseChannelError₀_nonneg`,
  `PaperLib.InformationTheory.sparseChannelError₀_le_one`,
  `PaperLib.InformationTheory.toReal_mutualInfo_sparseChannelJointPMF`,
  `PaperLib.InformationTheory.sparseChannelMutualInfo_nonneg`,
  `PaperLib.InformationTheory.sparseChannelMutualInfo_mul`,
  `PaperLib.InformationTheory.bscJointPMF_eq_sparseChannelJointPMF`: crossover bounds, exact
  mutual information, independence vanishing, and BSC specialization for the sparse binary channel.

## References

- C. E. Shannon, *A Mathematical Theory of Communication*, Bell Syst. Tech. J. **27** (1948),
  379–423, 623–656, `doi:10.1002/j.1538-7305.1948.tb01338.x`.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, `doi:10.1002/047174882x`, ISBN 978-0-471-24195-9.

## Tags

mutual information, bivariate Gaussian, binary symmetric channel, sparse binary channel,
differential entropy, Shannon entropy
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set _root_.InformationTheory
open scoped BigOperators ENNReal NNReal Matrix

namespace PaperLib.InformationTheory

/-! ### 1. Bivariate correlated Gaussian channel -/

section BivariateGaussianChannel

private lemma one_sub_sq_pos_of_abs_lt_one {r : ℝ} (hr : |r| < 1) : 0 < 1 - r ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hr
  nlinarith

/-- Standard bivariate Gaussian covariance matrix `![![1, r], ![r, 1]]` with unit marginal
variances and correlation coefficient `r`. -/
@[expose] def correlatedUnitGaussianCov (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, r], ![r, 1]]

/-- Definitional unfolding of `correlatedUnitGaussianCov`. -/
theorem correlatedUnitGaussianCov_def (r : ℝ) :
    correlatedUnitGaussianCov r = Matrix.of ![![1, r], ![r, 1]] := rfl

/-- Entrywise evaluation of `correlatedUnitGaussianCov`. -/
@[simp, grind =]
theorem correlatedUnitGaussianCov_apply (r : ℝ) (i j : Fin 2) :
    correlatedUnitGaussianCov r i j = ![![(1 : ℝ), r], ![r, 1]] i j := rfl

/-- Determinant of the correlated unit-variance bivariate Gaussian covariance matrix:
`(correlatedUnitGaussianCov r).det = 1 - r ^ 2`. -/
@[simp, grind =]
theorem det_correlatedUnitGaussianCov (r : ℝ) :
    (correlatedUnitGaussianCov r).det = 1 - r ^ 2 := by
  rw [correlatedUnitGaussianCov_def, Matrix.det_fin_two]
  simp [sq]

/-- Whenever `|r| < 1`, the correlated unit-variance bivariate Gaussian covariance matrix
`correlatedUnitGaussianCov r` is positive definite. -/
theorem posDef_correlatedUnitGaussianCov {r : ℝ} (hr : |r| < 1) :
    (correlatedUnitGaussianCov r).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [correlatedUnitGaussianCov_def]
  · have hr2 : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_abs_lt_one hr
    have hcalc : star v ⬝ᵥ (correlatedUnitGaussianCov r) *ᵥ v =
        (v 0 + r * v 1) ^ 2 + (1 - r ^ 2) * v 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Fin.sum_univ_two,
        correlatedUnitGaussianCov_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [hcalc]
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> simp [h0, hv1])
      rw [hv1]
      nlinarith [sq_pos_of_ne_zero hv0]
    · nlinarith [sq_nonneg (v 0 + r * v 1), sq_pos_of_ne_zero hv1]

/-- Closed-form Lebesgue differential entropy of a bivariate Gaussian distribution with mean `m`
and correlation `r` (`|r| < 1`):
`h(N(m, Σ_r)) = log(2πe) + (1 / 2) * log(1 - r ^ 2)`. -/
theorem multivariateDiffEntropy_bivariateUnitGaussian (m : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : |r| < 1) :
    multivariateDiffEntropy (multivariateGaussian m (correlatedUnitGaussianCov r)) =
      ((Real.log (2 * Real.pi * Real.exp 1) + (1 / 2 : ℝ) * Real.log (1 - r ^ 2) : ℝ) :
        EReal) := by
  rw [multivariateDiffEntropy_multivariateGaussian m (posDef_correlatedUnitGaussianCov hr),
    det_correlatedUnitGaussianCov]
  simp only [Fintype.card_fin]
  congr 1
  ring

/-- Mutual information (in nats) between the two coordinates of a bivariate correlated Gaussian
vector with correlation `r`: `-(1 / 2) * log (1 - r ^ 2)`. -/
@[expose] noncomputable def bivariateGaussianMutualInfo (r : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (1 - r ^ 2)

/-- Definitional unfolding of `bivariateGaussianMutualInfo`. -/
theorem bivariateGaussianMutualInfo_def (r : ℝ) :
    bivariateGaussianMutualInfo r = -(1 / 2 : ℝ) * Real.log (1 - r ^ 2) := rfl

/-- Square-root ratio representation of `bivariateGaussianMutualInfo` for `|r| < 1`:
`bivariateGaussianMutualInfo r = Real.log (Real.sqrt (1 / (1 - r ^ 2)))`. -/
theorem bivariateGaussianMutualInfo_eq_log_sqrt {r : ℝ} (hr : |r| < 1) :
    bivariateGaussianMutualInfo r = Real.log (Real.sqrt (1 / (1 - r ^ 2))) := by
  have hpos : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_abs_lt_one hr
  rw [bivariateGaussianMutualInfo_def, Real.log_sqrt (by positivity),
    Real.log_div one_ne_zero hpos.ne', Real.log_one, zero_sub]
  ring

/-- Differential-entropy difference identity for `bivariateGaussianMutualInfo` when `|r| < 1`:
`I(X; Y) = h(N(0, 1)) + h(N(0, 1)) - h(N(0, Σ_r))`. -/
theorem bivariateGaussianMutualInfo_eq_diffEntropy_sub {r : ℝ} (hr : |r| < 1) :
    ((bivariateGaussianMutualInfo r : ℝ) : EReal) =
      diffEntropy (gaussianReal 0 1) + diffEntropy (gaussianReal 0 1) -
        multivariateDiffEntropy (multivariateGaussian 0 (correlatedUnitGaussianCov r)) := by
  rw [diffEntropy_gaussianReal 0 one_ne_zero,
    multivariateDiffEntropy_bivariateUnitGaussian 0 hr, bivariateGaussianMutualInfo_def]
  simp only [NNReal.coe_one, mul_one, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  ring

/-- Coordinate equivalence identifying `Empty ⊕ (Fin 1 ⊕ Fin 1)` with `Fin 2`. -/
@[expose] def bivariateGaussianCondEquiv : Empty ⊕ (Fin 1 ⊕ Fin 1) ≃ Fin 2 where
  toFun
    | Sum.inl x => Empty.elim x
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr _) => 1
  invFun
    | ⟨0, _⟩ => Sum.inr (Sum.inl 0)
    | ⟨1, _⟩ => Sum.inr (Sum.inr 0)
  left_inv
    | Sum.inl x => Empty.elim x
    | Sum.inr (Sum.inl ⟨0, _⟩) => rfl
    | Sum.inr (Sum.inr ⟨0, _⟩) => rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

/-- Reindexing of `correlatedUnitGaussianCov r` onto `Empty ⊕ (Fin 1 ⊕ Fin 1)` with empty
conditioning coordinate block `ιY = Empty`. -/
@[expose] def bivariateGaussianCondCov (r : ℝ) :
    Matrix (Empty ⊕ (Fin 1 ⊕ Fin 1)) (Empty ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
  (correlatedUnitGaussianCov r).submatrix bivariateGaussianCondEquiv bivariateGaussianCondEquiv

/-- Definitional unfolding of `bivariateGaussianCondCov`. -/
theorem bivariateGaussianCondCov_def (r : ℝ) :
    bivariateGaussianCondCov r =
      (correlatedUnitGaussianCov r).submatrix bivariateGaussianCondEquiv
        bivariateGaussianCondEquiv := rfl

/-- Entrywise evaluation of `bivariateGaussianCondCov`. -/
@[simp, grind =]
theorem bivariateGaussianCondCov_apply (r : ℝ) (i j : Empty ⊕ (Fin 1 ⊕ Fin 1)) :
    bivariateGaussianCondCov r i j =
      correlatedUnitGaussianCov r (bivariateGaussianCondEquiv i)
        (bivariateGaussianCondEquiv j) := rfl

/-- Whenever `|r| < 1`, `bivariateGaussianCondCov r` is positive definite. -/
theorem posDef_bivariateGaussianCondCov {r : ℝ} (hr : |r| < 1) :
    (bivariateGaussianCondCov r).PosDef :=
  (posDef_correlatedUnitGaussianCov hr).submatrix bivariateGaussianCondEquiv.injective

/-- **Bridge to Gaussian conditional mutual information**: conditioning on `Empty` recovers
`bivariateGaussianMutualInfo r` as `gaussianCondMutualInfo` on `Empty ⊕ (Fin 1 ⊕ Fin 1)`. -/
theorem bivariateGaussianMutualInfo_eq_gaussianCondMutualInfo (r : ℝ) :
    bivariateGaussianMutualInfo r =
      gaussianCondMutualInfo (bivariateGaussianCondCov r) := by
  let e1 : Empty ⊕ Fin 1 ≃ Fin 1 := Equiv.emptySum Empty (Fin 1)
  have hY : (covBlockY (bivariateGaussianCondCov r)).det = 1 := by
    simp
  have hYX : (covBlockYX (bivariateGaussianCondCov r)).det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self e1.symm, Matrix.det_fin_one]
    simp [covBlockYX_apply, bivariateGaussianCondCov_def, bivariateGaussianCondEquiv, e1]
  have hYZ : (covBlockYZ (bivariateGaussianCondCov r)).det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self e1.symm, Matrix.det_fin_one]
    simp [covBlockYZ_apply, bivariateGaussianCondCov_def, bivariateGaussianCondEquiv, e1]
  have hR : (bivariateGaussianCondCov r).det = 1 - r ^ 2 := by
    rw [bivariateGaussianCondCov_def, Matrix.det_submatrix_equiv_self bivariateGaussianCondEquiv,
      det_correlatedUnitGaussianCov]
  rw [gaussianCondMutualInfo_def, hYX, hY, hYZ, hR, Real.log_one, bivariateGaussianMutualInfo_def]
  ring

/-- Nonnegativity of `bivariateGaussianMutualInfo` for `|r| < 1`. -/
theorem bivariateGaussianMutualInfo_nonneg {r : ℝ} (hr : |r| < 1) :
    0 ≤ bivariateGaussianMutualInfo r := by
  rw [bivariateGaussianMutualInfo_eq_gaussianCondMutualInfo]
  exact gaussianCondMutualInfo_nonneg (posDef_bivariateGaussianCondCov hr)

/-- Vanishing of `bivariateGaussianMutualInfo` at zero correlation `r = 0`. -/
@[simp, grind =]
theorem bivariateGaussianMutualInfo_zero : bivariateGaussianMutualInfo 0 = 0 := by
  simp [bivariateGaussianMutualInfo_def]

/-- Strict positivity of `bivariateGaussianMutualInfo` for `0 < |r| < 1`. -/
theorem bivariateGaussianMutualInfo_pos {r : ℝ} (hr₀ : 0 < |r|) (hr₁ : |r| < 1) :
    0 < bivariateGaussianMutualInfo r := by
  have hpos : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_abs_lt_one hr₁
  have hlt1 : 1 - r ^ 2 < 1 := sub_lt_self 1 (sq_pos_iff.mpr (abs_pos.mp hr₀))
  have hlog : Real.log (1 - r ^ 2) < 0 := Real.log_neg hpos hlt1
  rw [bivariateGaussianMutualInfo_def]
  linarith

/-- For `|r| < 1`, `bivariateGaussianMutualInfo r = 0` if and only if `r = 0`. -/
theorem bivariateGaussianMutualInfo_eq_zero_iff {r : ℝ} (hr : |r| < 1) :
    bivariateGaussianMutualInfo r = 0 ↔ r = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  by_contra hne
  exact (bivariateGaussianMutualInfo_pos (abs_pos.mpr hne) hr).ne' h0

end BivariateGaussianChannel

/-! ### 2. Binary symmetric channel (BSC) with overlap `m ∈ [-1, 1]` -/

section BinarySymmetricChannel

/-- Joint probability mass function on `Bool × Bool` of a binary symmetric channel with uniform
marginals and overlap `m ∈ [-1, 1]`, assigning `(1 + m) / 4` when `b.1 = b.2` and `(1 - m) / 4`
when `b.1 ≠ b.2`. -/
@[expose] noncomputable def bscJointPMF (m : ℝ) (hm : |m| ≤ 1) : PMF (Bool × Bool) :=
  PMF.ofFintype
    (fun b : Bool × Bool ↦
      ENNReal.ofReal (if b.1 = b.2 then (1 + m) / 4 else (1 - m) / 4))
    (by
      obtain ⟨hm_ge, hm_le⟩ := abs_le.mp hm
      have hnn : ∀ b : Bool × Bool,
          0 ≤ if b.1 = b.2 then (1 + m) / 4 else (1 - m) / 4 := fun b ↦ by
        split_ifs <;> linarith
      rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ hnn b, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
      rw [show (1 + m) / 4 + (1 - m) / 4 + ((1 - m) / 4 + (1 + m) / 4) = 1 by ring,
        ENNReal.ofReal_one])

/-- Definitional unfolding of `bscJointPMF`. -/
theorem bscJointPMF_def (m : ℝ) (hm : |m| ≤ 1) :
    (bscJointPMF m hm : Bool × Bool → ℝ≥0∞) =
      fun b ↦ ENNReal.ofReal (if b.1 = b.2 then (1 + m) / 4 else (1 - m) / 4) := rfl

/-- Pointwise evaluation of `bscJointPMF`. -/
@[simp, grind =]
theorem bscJointPMF_apply (m : ℝ) (hm : |m| ≤ 1) (b : Bool × Bool) :
    bscJointPMF m hm b = ENNReal.ofReal (if b.1 = b.2 then (1 + m) / 4 else (1 - m) / 4) := rfl

/-- Real-valued pointwise mass of `bscJointPMF`. -/
@[grind =]
theorem toReal_bscJointPMF_apply (m : ℝ) (hm : |m| ≤ 1) (b : Bool × Bool) :
    (bscJointPMF m hm b).toReal = if b.1 = b.2 then (1 + m) / 4 else (1 - m) / 4 := by
  obtain ⟨hm_ge, hm_le⟩ := abs_le.mp hm
  rw [bscJointPMF_apply, ENNReal.toReal_ofReal (by split_ifs <;> linarith)]

private lemma ofReal_add_sub_quarter_eq_half {m : ℝ} (hm : |m| ≤ 1) :
    ENNReal.ofReal ((1 + m) / 4) + ENNReal.ofReal ((1 - m) / 4) = (2 : ℝ≥0∞)⁻¹ := by
  obtain ⟨hm_ge, hm_le⟩ := abs_le.mp hm
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    show (1 + m) / 4 + (1 - m) / 4 = 2⁻¹ by ring,
    ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

/-- The first marginal of `bscJointPMF m hm` is `PMF.uniformFintype Bool`. -/
@[simp]
theorem map_fst_bscJointPMF (m : ℝ) (hm : |m| ≤ 1) :
    (bscJointPMF m hm).map Prod.fst = PMF.uniformFintype Bool := by
  ext x
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, PMF.uniformFintype_apply,
    Fintype.card_bool]
  cases x
  · simp only [Fintype.sum_bool, bscJointPMF_apply, Bool.false_eq_true, ↓reduceIte,
      add_zero, zero_add]
    rw [add_comm]
    exact ofReal_add_sub_quarter_eq_half hm
  · simp only [Fintype.sum_bool, bscJointPMF_apply, ↓reduceIte, Bool.true_eq_false, add_zero]
    exact ofReal_add_sub_quarter_eq_half hm

/-- The second marginal of `bscJointPMF m hm` is `PMF.uniformFintype Bool`. -/
@[simp]
theorem map_snd_bscJointPMF (m : ℝ) (hm : |m| ≤ 1) :
    (bscJointPMF m hm).map Prod.snd = PMF.uniformFintype Bool := by
  ext y
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, PMF.uniformFintype_apply,
    Fintype.card_bool]
  cases y
  · simp only [Fintype.sum_bool, bscJointPMF_apply, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [add_comm]
    exact ofReal_add_sub_quarter_eq_half hm
  · simp only [Fintype.sum_bool, bscJointPMF_apply, ↓reduceIte, Bool.true_eq_false, add_zero]
    exact ofReal_add_sub_quarter_eq_half hm

/-- The first marginal measure of `(bscJointPMF m hm).toMeasure` is `uniformBoolMeasure`. -/
@[simp]
theorem toMeasure_fst_bscJointPMF (m : ℝ) (hm : |m| ≤ 1) :
    (bscJointPMF m hm).toMeasure.fst = uniformBoolMeasure := by
  refine Measure.ext_iff_singleton.mpr fun x ↦ ?_
  rw [Measure.fst_apply (measurableSet_singleton x),
    ← PMF.toMeasure_map_apply Prod.fst _ _ measurable_fst (measurableSet_singleton x),
    map_fst_bscJointPMF, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    PMF.uniformFintype_apply, Fintype.card_bool, uniformBoolMeasure_singleton]
  norm_num

/-- The second marginal measure of `(bscJointPMF m hm).toMeasure` is `uniformBoolMeasure`. -/
@[simp]
theorem toMeasure_snd_bscJointPMF (m : ℝ) (hm : |m| ≤ 1) :
    (bscJointPMF m hm).toMeasure.snd = uniformBoolMeasure := by
  refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
  rw [Measure.snd_apply (measurableSet_singleton y),
    ← PMF.toMeasure_map_apply Prod.snd _ _ measurable_snd (measurableSet_singleton y),
    map_snd_bscJointPMF, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    PMF.uniformFintype_apply, Fintype.card_bool, uniformBoolMeasure_singleton]
  norm_num

/-- Mutual information (in nats) of a binary symmetric channel with uniform marginals and
overlap `m`: `Real.log 2 - Real.binEntropy ((1 + m) / 2)`. -/
@[expose] noncomputable def bscMutualInfo (m : ℝ) : ℝ :=
  Real.log 2 - Real.binEntropy ((1 + m) / 2)

/-- Definitional unfolding of `bscMutualInfo`. -/
theorem bscMutualInfo_def (m : ℝ) :
    bscMutualInfo m = Real.log 2 - Real.binEntropy ((1 + m) / 2) := rfl

/-- Expanded natural-logarithm expression for `bscMutualInfo`:
`bscMutualInfo m = log 2 + ((1 + m) / 2) * log ((1 + m) / 2) + ((1 - m) / 2) * log ((1 - m) / 2)`.
-/
theorem bscMutualInfo_eq_expanded (m : ℝ) :
    bscMutualInfo m =
      Real.log 2 + ((1 + m) / 2) * Real.log ((1 + m) / 2) +
        ((1 - m) / 2) * Real.log ((1 - m) / 2) := by
  rw [bscMutualInfo_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show 1 - (1 + m) / 2 = (1 - m) / 2 by ring, Real.negMulLog, Real.negMulLog]
  ring

/-- Base-`2` (bit) logarithmic expansion of `bscMutualInfo`: `bscMutualInfo m / log 2` expressed
via `Real.logb 2`. -/
theorem bscMutualInfo_base_two (m : ℝ) :
    bscMutualInfo m / Real.log 2 =
      1 + ((1 + m) / 2) * Real.logb 2 ((1 + m) / 2) +
        ((1 - m) / 2) * Real.logb 2 ((1 - m) / 2) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [bscMutualInfo_eq_expanded]
  simp only [Real.logb]
  field_simp

private lemma negMulLog_add_negMulLog_sub {a x : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    Real.negMulLog x + Real.negMulLog (a - x) =
      Real.negMulLog a + a * Real.binEntropy (x / a) := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  rcases hxa.eq_or_lt with rfl | hxa_lt
  · simp [div_self ha.ne']
  have hax_pos : 0 < a - x := sub_pos.mpr hxa_lt
  have h1 : 1 - x / a = (a - x) / a := by
    field_simp [ha.ne']
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1, Real.negMulLog, Real.negMulLog,
    Real.negMulLog, Real.negMulLog, Real.negMulLog, Real.log_div hx_pos.ne' ha.ne',
    Real.log_div hax_pos.ne' ha.ne']
  field_simp [ha.ne']
  ring

private lemma toReal_pmf_toMeasure_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (x : α) :
    p.toMeasure.real {x} = (p x).toReal := by
  rw [Measure.real, p.toMeasure_apply_singleton x (measurableSet_singleton x)]

private lemma toReal_pmf_toMeasure_fst_singleton {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (p : PMF (α × β)) (x : α) :
    p.toMeasure.fst.real {x} = (p.map Prod.fst x).toReal := by
  rw [Measure.real, Measure.fst_apply (measurableSet_singleton x),
    ← PMF.toMeasure_map_apply Prod.fst p {x} measurable_fst (measurableSet_singleton x),
    (p.map Prod.fst).toMeasure_apply_singleton x (measurableSet_singleton x)]

private lemma toReal_pmf_toMeasure_snd_singleton {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF (α × β)) (y : β) :
    p.toMeasure.snd.real {y} = (p.map Prod.snd y).toReal := by
  rw [Measure.real, Measure.snd_apply (measurableSet_singleton y),
    ← PMF.toMeasure_map_apply Prod.snd p {y} measurable_snd (measurableSet_singleton y),
    (p.map Prod.snd).toMeasure_apply_singleton y (measurableSet_singleton y)]

/-- **Exact mutual-information bridge for the BSC**: for `|m| ≤ 1`,
`(mutualInfo (bscJointPMF m hm).toMeasure).toReal = bscMutualInfo m`. -/
@[simp, grind =]
theorem toReal_mutualInfo_bscJointPMF {m : ℝ} (hm : |m| ≤ 1) :
    (mutualInfo (bscJointPMF m hm).toMeasure).toReal = bscMutualInfo m := by
  obtain ⟨hm_ge, hm_le⟩ := abs_le.mp hm
  let ρ : Measure (Bool × Bool) := (bscJointPMF m hm).toMeasure
  have hneg2 : 2 * Real.negMulLog (1 / 2) = Real.log 2 := by
    have hb := Real.binEntropy_two_inv
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, ← one_div] at hb
    linarith
  have hfst : shannonEntropyReal ρ.fst = Real.log 2 := by
    rw [shannonEntropyReal_def, Fintype.sum_bool]
    simp only [ρ, toReal_pmf_toMeasure_fst_singleton, map_fst_bscJointPMF,
      PMF.uniformFintype_apply, Fintype.card_bool, ENNReal.toReal_inv]
    norm_num
    linarith
  have hsnd : shannonEntropyReal ρ.snd = Real.log 2 := by
    rw [shannonEntropyReal_def, Fintype.sum_bool]
    simp only [ρ, toReal_pmf_toMeasure_snd_singleton, map_snd_bscJointPMF,
      PMF.uniformFintype_apply, Fintype.card_bool, ENNReal.toReal_inv]
    norm_num
    linarith
  have hjoint : shannonEntropyReal ρ = Real.log 2 + Real.binEntropy ((1 + m) / 2) := by
    rw [shannonEntropyReal_def, Fintype.sum_prod_type]
    simp only [ρ, Fintype.sum_bool, toReal_pmf_toMeasure_singleton, toReal_bscJointPMF_apply,
      ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
    have h1 := negMulLog_add_negMulLog_sub (a := (1 / 2 : ℝ))
      (x := (1 + m) / 4) (by norm_num) (by linarith) (by linarith)
    rw [show (1 / 2 : ℝ) - (1 + m) / 4 = (1 - m) / 4 by ring,
      show ((1 + m) / 4) / (1 / 2 : ℝ) = (1 + m) / 2 by ring] at h1
    linarith
  rw [toReal_mutualInfo_eq ρ, hfst, hsnd, hjoint, bscMutualInfo_def]
  ring

/-- Nonnegativity of `bscMutualInfo` across all real overlap parameters `m`. -/
theorem bscMutualInfo_nonneg (m : ℝ) : 0 ≤ bscMutualInfo m := by
  rw [bscMutualInfo_def, sub_nonneg]
  exact Real.binEntropy_le_log_two

/-- Capacity upper bound `bscMutualInfo m ≤ Real.log 2` for valid overlap parameters `|m| ≤ 1`. -/
theorem bscMutualInfo_le_log_two {m : ℝ} (hm : |m| ≤ 1) :
    bscMutualInfo m ≤ Real.log 2 := by
  obtain ⟨hm_ge, hm_le⟩ := abs_le.mp hm
  rw [bscMutualInfo_def, sub_le_self_iff]
  exact Real.binEntropy_nonneg (by linarith) (by linarith)

/-- Vanishing of `bscMutualInfo` at zero overlap `m = 0`. -/
@[simp, grind =]
theorem bscMutualInfo_zero : bscMutualInfo 0 = 0 := by
  simp [bscMutualInfo_def, one_div]

/-- Attainment of `Real.log 2` by `bscMutualInfo` at full positive overlap `m = 1`. -/
@[simp, grind =]
theorem bscMutualInfo_one : bscMutualInfo 1 = Real.log 2 := by
  simp [bscMutualInfo_def]

/-- Attainment of `Real.log 2` by `bscMutualInfo` at full negative overlap `m = -1`. -/
@[simp, grind =]
theorem bscMutualInfo_neg_one : bscMutualInfo (-1) = Real.log 2 := by
  simp [bscMutualInfo_def]

/-- Strict positivity characterization `0 < bscMutualInfo m ↔ m ≠ 0`. -/
theorem bscMutualInfo_pos_iff (m : ℝ) : 0 < bscMutualInfo m ↔ m ≠ 0 := by
  rw [bscMutualInfo_def, sub_pos, Real.binEntropy_lt_log_two]
  exact not_congr ⟨fun h ↦ by linarith, fun h ↦ by rw [h]; norm_num⟩

end BinarySymmetricChannel

/-! ### 3. Asymmetric sparse binary channel -/

section SparseBinaryChannel

/-- Conditional crossover error probability `P(Y = false | X = true) = 1 - m / p` for an
asymmetric binary channel with input `true`-probability `p` and joint `(true, true)` overlap `m`.
-/
@[expose] def sparseChannelError₁ (p m : ℝ) : ℝ := 1 - m / p

/-- Definitional unfolding of `sparseChannelError₁`. -/
theorem sparseChannelError₁_def (p m : ℝ) :
    sparseChannelError₁ p m = 1 - m / p := rfl

/-- Conditional crossover error probability `P(Y = true | X = false) = (q - m) / (1 - p)` for an
asymmetric binary channel with input `true`-probability `p`, output `true`-probability `q`, and
joint `(true, true)` overlap `m`. -/
@[expose] def sparseChannelError₀ (p q m : ℝ) : ℝ := (q - m) / (1 - p)

/-- Definitional unfolding of `sparseChannelError₀`. -/
theorem sparseChannelError₀_def (p q m : ℝ) :
    sparseChannelError₀ p q m = (q - m) / (1 - p) := rfl

/-- Nonnegativity of `sparseChannelError₁ p m` when `0 < p` and `m ≤ p`. -/
theorem sparseChannelError₁_nonneg {p m : ℝ} (hp₀ : 0 < p) (hmp : m ≤ p) :
    0 ≤ sparseChannelError₁ p m := by
  rw [sparseChannelError₁_def, sub_nonneg]
  exact (div_le_one hp₀).mpr hmp

/-- Upper bound `sparseChannelError₁ p m ≤ 1` when `0 < p` and `0 ≤ m`. -/
theorem sparseChannelError₁_le_one {p m : ℝ} (hp₀ : 0 < p) (hm₀ : 0 ≤ m) :
    sparseChannelError₁ p m ≤ 1 := by
  rw [sparseChannelError₁_def, sub_le_self_iff]
  exact div_nonneg hm₀ hp₀.le

/-- Nonnegativity of `sparseChannelError₀ p q m` when `p < 1` and `0 ≤ q - m`. -/
theorem sparseChannelError₀_nonneg {p q m : ℝ} (hp₁ : p < 1) (hqm₀ : 0 ≤ q - m) :
    0 ≤ sparseChannelError₀ p q m := by
  rw [sparseChannelError₀_def]
  exact div_nonneg hqm₀ (sub_pos.mpr hp₁).le

/-- Upper bound `sparseChannelError₀ p q m ≤ 1` when `p < 1` and `q - m ≤ 1 - p`. -/
theorem sparseChannelError₀_le_one {p q m : ℝ} (hp₁ : p < 1) (hqm₁ : q - m ≤ 1 - p) :
    sparseChannelError₀ p q m ≤ 1 := by
  rw [sparseChannelError₀_def]
  exact (div_le_one (sub_pos.mpr hp₁)).mpr hqm₁

private lemma sparseChannelWeight_eq {p q m : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (b : Bool × Bool) :
    (if b.1 then (if b.2 then p * (1 - sparseChannelError₁ p m) else p * sparseChannelError₁ p m)
      else (if b.2 then (1 - p) * sparseChannelError₀ p q m
        else (1 - p) * (1 - sparseChannelError₀ p q m))) =
      (if b.1 then (if b.2 then m else p - m) else (if b.2 then q - m else 1 - p - q + m)) := by
  have hp_ne : p ≠ 0 := hp₀.ne'
  have h1p_ne : 1 - p ≠ 0 := sub_ne_zero.mpr hp₁.ne'
  rcases b with ⟨a, c⟩
  cases a <;> cases c <;>
    simp only [sparseChannelError₁_def, sparseChannelError₀_def, ↓reduceIte,
      Bool.false_eq_true] <;>
    field_simp <;> ring

private lemma sparseChannelWeight_nonneg {p q m : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hqm₀ : 0 ≤ q - m) (hmp : m ≤ p) (hqm₁ : q - m ≤ 1 - p) (hm₀ : 0 ≤ m) (b : Bool × Bool) :
    0 ≤ if b.1 then (if b.2 then p * (1 - sparseChannelError₁ p m) else p * sparseChannelError₁ p m)
      else (if b.2 then (1 - p) * sparseChannelError₀ p q m
        else (1 - p) * (1 - sparseChannelError₀ p q m)) := by
  rw [sparseChannelWeight_eq hp₀ hp₁]
  rcases b with ⟨a, c⟩
  cases a <;> cases c <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

/-- Joint probability mass function on `Bool × Bool` of an asymmetric sparse binary channel with
input marginal `P(X = true) = p`, output marginal `P(Y = true) = q`, and overlap
`P(X = true, Y = true) = m`, valid for `0 < p < 1`, `0 ≤ q - m`, `m ≤ p`, `q - m ≤ 1 - p`, and
`0 ≤ m`. -/
@[expose] noncomputable def sparseChannelJointPMF (p q m : ℝ)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hqm₀ : 0 ≤ q - m) (hmp : m ≤ p)
    (hqm₁ : q - m ≤ 1 - p) (hm₀ : 0 ≤ m) : PMF (Bool × Bool) :=
  PMF.ofFintype
    (fun b : Bool × Bool ↦
      ENNReal.ofReal (if b.1 then
        (if b.2 then p * (1 - sparseChannelError₁ p m) else p * sparseChannelError₁ p m)
      else
        (if b.2 then (1 - p) * sparseChannelError₀ p q m
          else (1 - p) * (1 - sparseChannelError₀ p q m))))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦
        sparseChannelWeight_nonneg hp₀ hp₁ hqm₀ hmp hqm₁ hm₀ b]
      simp_rw [sparseChannelWeight_eq hp₀ hp₁]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [show m + (p - m) + (q - m + (1 - p - q + m)) = 1 by ring, ENNReal.ofReal_one])

/-- Definitional unfolding of `sparseChannelJointPMF`. -/
theorem sparseChannelJointPMF_def (p q m : ℝ)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hqm₀ : 0 ≤ q - m) (hmp : m ≤ p)
    (hqm₁ : q - m ≤ 1 - p) (hm₀ : 0 ≤ m) :
    (sparseChannelJointPMF p q m hp₀ hp₁ hqm₀ hmp hqm₁ hm₀ : Bool × Bool → ℝ≥0∞) =
      fun b ↦ ENNReal.ofReal (if b.1 then (if b.2 then m else p - m)
        else (if b.2 then q - m else 1 - p - q + m)) := by
  funext b
  dsimp only [sparseChannelJointPMF, PMF.ofFintype_apply]
  rw [sparseChannelWeight_eq hp₀ hp₁]

/-- Pointwise evaluation of `sparseChannelJointPMF`. -/
@[simp, grind =]
theorem sparseChannelJointPMF_apply (p q m : ℝ)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hqm₀ : 0 ≤ q - m) (hmp : m ≤ p)
    (hqm₁ : q - m ≤ 1 - p) (hm₀ : 0 ≤ m) (b : Bool × Bool) :
    sparseChannelJointPMF p q m hp₀ hp₁ hqm₀ hmp hqm₁ hm₀ b =
      ENNReal.ofReal (if b.1 then (if b.2 then m else p - m)
        else (if b.2 then q - m else 1 - p - q + m)) :=
  congrFun (sparseChannelJointPMF_def p q m hp₀ hp₁ hqm₀ hmp hqm₁ hm₀) b

/-- Real-valued pointwise mass of `sparseChannelJointPMF`. -/
@[grind =]
theorem toReal_sparseChannelJointPMF_apply (p q m : ℝ)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hqm₀ : 0 ≤ q - m) (hmp : m ≤ p)
    (hqm₁ : q - m ≤ 1 - p) (hm₀ : 0 ≤ m) (b : Bool × Bool) :
    (sparseChannelJointPMF p q m hp₀ hp₁ hqm₀ hmp hqm₁ hm₀ b).toReal =
      if b.1 then (if b.2 then m else p - m)
        else (if b.2 then q - m else 1 - p - q + m) := by
  rw [sparseChannelJointPMF_apply, ENNReal.toReal_ofReal]
  rcases b with ⟨a, c⟩
  cases a <;> cases c <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

/-- The first marginal of `sparseChannelJointPMF` is Bernoulli with parameter `p` on `true`. -/
theorem map_fst_sparseChannelJointPMF_apply (p q m : ℝ)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hqm₀ : 0 ≤ q - m) (hmp : m ≤ p)
    (hqm₁ : q - m ≤ 1 - p) (hm₀ : 0 ≤ m) (b : Bool) :
    (sparseChannelJointPMF p q m hp₀ hp₁ hqm₀ hmp hqm₁ hm₀).map Prod.fst b =
      ENNReal.ofReal (if b then p else 1 - p) := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  cases b
  · simp only [Fintype.sum_bool, sparseChannelJointPMF_apply, Bool.false_eq_true, ↓reduceIte,
      add_zero, zero_add]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    ring_nf
  · simp only [Fintype.sum_bool, sparseChannelJointPMF_apply, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true, add_zero]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    ring_nf

/-- The second marginal of `sparseChannelJointPMF` is Bernoulli with parameter `q` on `true`. -/
theorem map_snd_sparseChannelJointPMF_apply (p q m : ℝ)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hqm₀ : 0 ≤ q - m) (hmp : m ≤ p)
    (hqm₁ : q - m ≤ 1 - p) (hm₀ : 0 ≤ m) (b : Bool) :
    (sparseChannelJointPMF p q m hp₀ hp₁ hqm₀ hmp hqm₁ hm₀).map Prod.snd b =
      ENNReal.ofReal (if b then q else 1 - q) := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  cases b
  · simp only [Fintype.sum_bool, sparseChannelJointPMF_apply, Bool.false_eq_true, ↓reduceIte,
      zero_add]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    ring_nf
  · simp only [Fintype.sum_bool, sparseChannelJointPMF_apply, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true, add_zero]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    ring_nf

/-- Real-valued first marginal of `sparseChannelJointPMF`: `p` on `true` and `1 - p` on `false`. -/
theorem toReal_map_fst_sparseChannelJointPMF (p q m : ℝ)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hqm₀ : 0 ≤ q - m) (hmp : m ≤ p)
    (hqm₁ : q - m ≤ 1 - p) (hm₀ : 0 ≤ m) (b : Bool) :
    ((sparseChannelJointPMF p q m hp₀ hp₁ hqm₀ hmp hqm₁ hm₀).map Prod.fst b).toReal =
      if b then p else 1 - p := by
  rw [map_fst_sparseChannelJointPMF_apply, ENNReal.toReal_ofReal]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

/-- Real-valued second marginal of `sparseChannelJointPMF`: `q` on `true` and `1 - q` on `false`.
-/
theorem toReal_map_snd_sparseChannelJointPMF (p q m : ℝ)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hqm₀ : 0 ≤ q - m) (hmp : m ≤ p)
    (hqm₁ : q - m ≤ 1 - p) (hm₀ : 0 ≤ m) (b : Bool) :
    ((sparseChannelJointPMF p q m hp₀ hp₁ hqm₀ hmp hqm₁ hm₀).map Prod.snd b).toReal =
      if b then q else 1 - q := by
  rw [map_snd_sparseChannelJointPMF_apply, ENNReal.toReal_ofReal]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

/-- The real-valued first marginal probability `P(X = true)` of `sparseChannelJointPMF` equals
`p`. -/
@[simp]
theorem toMeasure_fst_real_sparseChannelJointPMF (p q m : ℝ)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hqm₀ : 0 ≤ q - m) (hmp : m ≤ p)
    (hqm₁ : q - m ≤ 1 - p) (hm₀ : 0 ≤ m) :
    (sparseChannelJointPMF p q m hp₀ hp₁ hqm₀ hmp hqm₁ hm₀).toMeasure.fst.real {true} = p := by
  rw [toReal_pmf_toMeasure_fst_singleton, toReal_map_fst_sparseChannelJointPMF]
  simp

/-- The real-valued second marginal probability `P(Y = true)` of `sparseChannelJointPMF` equals
`q`. -/
@[simp]
theorem toMeasure_snd_real_sparseChannelJointPMF (p q m : ℝ)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hqm₀ : 0 ≤ q - m) (hmp : m ≤ p)
    (hqm₁ : q - m ≤ 1 - p) (hm₀ : 0 ≤ m) :
    (sparseChannelJointPMF p q m hp₀ hp₁ hqm₀ hmp hqm₁ hm₀).toMeasure.snd.real {true} = q := by
  rw [toReal_pmf_toMeasure_snd_singleton, toReal_map_snd_sparseChannelJointPMF]
  simp

/-- The real-valued joint overlap probability `P(X = true, Y = true)` of `sparseChannelJointPMF`
equals `m`. -/
@[simp]
theorem toMeasure_real_sparseChannelJointPMF_overlap (p q m : ℝ)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hqm₀ : 0 ≤ q - m) (hmp : m ≤ p)
    (hqm₁ : q - m ≤ 1 - p) (hm₀ : 0 ≤ m) :
    (sparseChannelJointPMF p q m hp₀ hp₁ hqm₀ hmp hqm₁ hm₀).toMeasure.real {(true, true)} = m := by
  rw [toReal_pmf_toMeasure_singleton, toReal_sparseChannelJointPMF_apply]
  simp

/-- **Exact mutual-information formula for the asymmetric sparse binary channel**:
`I(X; Y) = h_bin(q) - p * h_bin(1 - m / p) - (1 - p) * h_bin((q - m) / (1 - p))`. -/
theorem toReal_mutualInfo_sparseChannelJointPMF (p q m : ℝ)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hqm₀ : 0 ≤ q - m) (hmp : m ≤ p)
    (hqm₁ : q - m ≤ 1 - p) (hm₀ : 0 ≤ m) :
    (mutualInfo (sparseChannelJointPMF p q m hp₀ hp₁ hqm₀ hmp hqm₁ hm₀).toMeasure).toReal =
      Real.binEntropy q - p * Real.binEntropy (sparseChannelError₁ p m) -
        (1 - p) * Real.binEntropy (sparseChannelError₀ p q m) := by
  let ρ : Measure (Bool × Bool) :=
    (sparseChannelJointPMF p q m hp₀ hp₁ hqm₀ hmp hqm₁ hm₀).toMeasure
  have hfst : shannonEntropyReal ρ.fst = Real.binEntropy p := by
    rw [shannonEntropyReal_def, Fintype.sum_bool]
    simp only [ρ, toReal_pmf_toMeasure_fst_singleton, toReal_map_fst_sparseChannelJointPMF,
      Bool.false_eq_true, ↓reduceIte]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]
  have hsnd : shannonEntropyReal ρ.snd = Real.binEntropy q := by
    rw [shannonEntropyReal_def, Fintype.sum_bool]
    simp only [ρ, toReal_pmf_toMeasure_snd_singleton, toReal_map_snd_sparseChannelJointPMF,
      Bool.false_eq_true, ↓reduceIte]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]
  have h1 : Real.negMulLog (p - m) + Real.negMulLog m =
      Real.negMulLog p + p * Real.binEntropy (sparseChannelError₁ p m) := by
    have hdiv : (p - m) / p = sparseChannelError₁ p m := by
      rw [sparseChannelError₁_def]
      field_simp [hp₀.ne']
    have hsub : p - (p - m) = m := by ring
    simpa [hdiv, hsub] using negMulLog_add_negMulLog_sub hp₀ (sub_nonneg.mpr hmp)
      (sub_le_self p hm₀)
  have h0 : Real.negMulLog (q - m) + Real.negMulLog (1 - p - q + m) =
      Real.negMulLog (1 - p) + (1 - p) * Real.binEntropy (sparseChannelError₀ p q m) := by
    have h1p : 0 < 1 - p := sub_pos.mpr hp₁
    have hsub : (1 - p) - (q - m) = 1 - p - q + m := by ring
    simpa [sparseChannelError₀_def, hsub] using negMulLog_add_negMulLog_sub h1p hqm₀ hqm₁
  have hjoint : shannonEntropyReal ρ =
      Real.binEntropy p + p * Real.binEntropy (sparseChannelError₁ p m) +
        (1 - p) * Real.binEntropy (sparseChannelError₀ p q m) := by
    rw [shannonEntropyReal_def, Fintype.sum_prod_type]
    simp only [ρ, Fintype.sum_bool, toReal_pmf_toMeasure_singleton,
      toReal_sparseChannelJointPMF_apply, ↓reduceIte, Bool.false_eq_true]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    linarith
  rw [toReal_mutualInfo_eq ρ, hfst, hsnd, hjoint]
  ring

/-- Nonnegativity of the asymmetric sparse binary channel mutual-information expression for valid
channel parameters. -/
theorem sparseChannelMutualInfo_nonneg {p q m : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hqm₀ : 0 ≤ q - m) (hmp : m ≤ p)
    (hqm₁ : q - m ≤ 1 - p) (hm₀ : 0 ≤ m) :
    0 ≤ Real.binEntropy q - p * Real.binEntropy (sparseChannelError₁ p m) -
      (1 - p) * Real.binEntropy (sparseChannelError₀ p q m) := by
  rw [← toReal_mutualInfo_sparseChannelJointPMF p q m hp₀ hp₁ hqm₀ hmp hqm₁ hm₀]
  exact ENNReal.toReal_nonneg

/-- When `m = p * q` (independent marginals), the sparse binary channel mutual-information formula
vanishes identically. -/
theorem sparseChannelMutualInfo_mul (p q : ℝ) :
    Real.binEntropy q - p * Real.binEntropy (sparseChannelError₁ p (p * q)) -
      (1 - p) * Real.binEntropy (sparseChannelError₀ p q (p * q)) = 0 := by
  by_cases hp0 : p = 0
  · simp [hp0, sparseChannelError₀_def]
  by_cases hp1 : p = 1
  · simp [hp1, sparseChannelError₁_def]
  have h1 : sparseChannelError₁ p (p * q) = 1 - q := by
    rw [sparseChannelError₁_def]
    field_simp [hp0]
  have h0 : sparseChannelError₀ p q (p * q) = q := by
    rw [sparseChannelError₀_def]
    have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
    field_simp [h1p]
  rw [h1, h0, Real.binEntropy_one_sub]
  ring

/-- Specialization of `sparseChannelJointPMF` to symmetric uniform marginals `p = q = 1 / 2` and
overlap `(1 + m) / 4` recovers `bscJointPMF m hm`. -/
theorem bscJointPMF_eq_sparseChannelJointPMF {m : ℝ} (hm : |m| ≤ 1) :
    bscJointPMF m hm =
      sparseChannelJointPMF (1 / 2) (1 / 2) ((1 + m) / 4)
        (by norm_num) (by norm_num)
        (by linarith [(abs_le.mp hm).1, (abs_le.mp hm).2])
        (by linarith [(abs_le.mp hm).1, (abs_le.mp hm).2])
        (by linarith [(abs_le.mp hm).1, (abs_le.mp hm).2])
        (by linarith [(abs_le.mp hm).1, (abs_le.mp hm).2]) := by
  ext ⟨a, c⟩
  cases a <;> cases c <;> simp <;> ring_nf

end SparseBinaryChannel

end PaperLib.InformationTheory
end
