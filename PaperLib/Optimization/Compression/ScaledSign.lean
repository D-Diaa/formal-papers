/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.MatrixNormDuality
public import PaperLib.Optimization.Compression.Contractive
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.MeasureTheory.Function.Sign

/-!
# Scaled Sign Compression Operators

Reusable theory of the binary scaled-sign compressor on real finite-dimensional Euclidean spaces
`EuclideanSpace ℝ ι` and matrix spaces `Matrix m n ℝ`, with arbitrary tie-breaking at zero
coordinates:

- **Binary and scaled-sign operators (`Optimization.binarySignBit`, `Optimization.binarySignVec`,
  `Optimization.scaledSignCompress`)**: maps each coordinate to $\pm 1$ (`binarySignBit (tie i)` at
  zero, `Real.sign` otherwise) and scales by the average $\ell_1$ magnitude
  `(\sum_i |u_i|) / |ι|`.
- **Exact squared-error identity & deterministic/stochastic contractivity**:
  $\|\mathcal{C}(u) - u\|^2 = \|u\|^2 - \|u\|_1^2 / d \le (1 - 1 / d)\|u\|^2$ for every
  tie-breaking vector (`Optimization.norm_scaledSignCompress_sub_sq`,
  `Optimization.isDetContractiveCompressor_scaledSignCompress`), uniformly lifting to the fair-coin
  probability measure (`Optimization.scaledSignMeasure`,
  `Optimization.isContractiveCompressor_scaledSignCompress`).
- **Matrix Frobenius lift (`Matrix.entryBinarySign`, `Matrix.scaledSignCompress`)**: Frobenius norm
  identity, nonexpansiveness $\|\mathcal{C}(A)\|_F \le \|A\|_F$, deterministic and stochastic
  $(1 / (mn))$-contractivity under `Matrix.Norms.Frobenius`.
- **Sharpness & negative witnesses**: $1$-sparse sharpness attaining equality at $1 / d$, failure of
  contractivity for unscaled `binarySignVec`
  (`Optimization.not_isDetContractiveCompressor_binarySignVec`), and failure of spectral-norm
  contractivity for `Matrix.scaledSignCompress` on $n \times n$ matrices ($n \ge 2$) via
  $Y_\delta = (1 - \delta) I_n + \delta J_n$
  (`Matrix.not_isDetContractiveCompressor_spectralNorm_scaledSignCompress`).

## Main declarations

- **Vector operators & contractivity**: `Optimization.binarySignBit`,
  `Optimization.binarySignBit_def`, `Optimization.binarySignBit_sq`,
  `Optimization.abs_binarySignBit`, `Optimization.binarySignVec`, `Optimization.binarySignVec_def`,
  `Optimization.binarySignVec_apply`, `Optimization.binarySignVec_smul_pos`,
  `Optimization.scaledSignCompress`, `Optimization.scaledSignCompress_def`,
  `Optimization.scaledSignCompress_apply`, `Optimization.scaledSignCompress_zero`,
  `Optimization.scaledSignCompress_smul`, `Optimization.norm_scaledSignCompress_sub_sq`,
  `Optimization.norm_scaledSignCompress_le`,
  `Optimization.isDetContractiveCompressor_scaledSignCompress`, `Optimization.scaledSignPMF`,
  `Optimization.scaledSignPMF_def`, `Optimization.scaledSignMeasure`,
  `Optimization.scaledSignMeasure_def`, `Optimization.instIsProbabilityMeasureScaledSignMeasure`,
  `Optimization.isContractiveCompressor_scaledSignCompress`,
  `Optimization.stronglyMeasurable_uncurry_scaledSignCompress`.
- **Matrix operators & Frobenius contractivity**: `Matrix.entryBinarySign`,
  `Matrix.entryBinarySign_def`, `Matrix.entryBinarySign_apply`,
  `Matrix.entryBinarySign_smul_pos`, `Matrix.scaledSignCompress`,
  `Matrix.scaledSignCompress_def`, `Matrix.scaledSignCompress_apply`,
  `Matrix.scaledSignCompress_zero`, `Matrix.frobenius_norm_scaledSignCompress_sub_sq`,
  `Matrix.frobenius_norm_scaledSignCompress_le`,
  `Matrix.isDetContractiveCompressor_matrix_scaledSignCompress`, `Matrix.scaledSignMatrixPMF`,
  `Matrix.scaledSignMatrixMeasure`, `Matrix.instIsProbabilityMeasureScaledSignMatrixMeasure`,
  `Matrix.isContractiveCompressor_matrix_scaledSignCompress`.
- **Sharpness & non-contractivity witnesses**:
  `Optimization.exists_scaledSignCompress_sharpness`,
  `Optimization.not_isDetContractiveCompressor_scaledSignCompress_of_gt`,
  `Optimization.not_isDetContractiveCompressor_binarySignVec`,
  `Matrix.not_isDetContractiveCompressor_spectralNorm_scaledSignCompress`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

namespace Optimization

/-! ### Binary sign tie-breaking and vector scaled sign -/

section BinarySign

/-- Binary sign choice `±1` for tie-breaking at zero (`true ↦ 1`, `false ↦ -1`). -/
def binarySignBit (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional unfolding of `Optimization.binarySignBit`. -/
theorem binarySignBit_def (b : Bool) : binarySignBit b = if b then 1 else -1 := rfl

@[simp, grind =]
theorem binarySignBit_true : binarySignBit true = 1 := rfl

@[simp, grind =]
theorem binarySignBit_false : binarySignBit false = -1 := rfl

/-- The square of `Optimization.binarySignBit b` is identically `1`. -/
@[simp, grind =]
theorem binarySignBit_sq (b : Bool) : binarySignBit b ^ 2 = 1 := by
  cases b <;> norm_num

/-- The absolute value of `Optimization.binarySignBit b` is identically `1`. -/
@[simp, grind =]
theorem abs_binarySignBit (b : Bool) : |binarySignBit b| = 1 := by
  cases b <;> norm_num

private lemma binarySignCoord_sq (b : Bool) (x : ℝ) :
    (if x = 0 then binarySignBit b else Real.sign x) ^ 2 = 1 := by
  split_ifs with hx
  · exact binarySignBit_sq b
  · rcases lt_trichotomy x 0 with hn | rfl | hp
    · rw [Real.sign_of_neg hn]; norm_num
    · exact absurd rfl hx
    · rw [Real.sign_of_pos hp]; norm_num

private lemma abs_binarySignCoord (b : Bool) (x : ℝ) :
    |if x = 0 then binarySignBit b else Real.sign x| = 1 := by
  split_ifs with hx
  · exact abs_binarySignBit b
  · rcases lt_trichotomy x 0 with hn | rfl | hp
    · rw [Real.sign_of_neg hn]; norm_num
    · exact absurd rfl hx
    · rw [Real.sign_of_pos hp]; norm_num

private lemma mul_binarySignCoord_self (b : Bool) (x : ℝ) :
    x * (if x = 0 then binarySignBit b else Real.sign x) = |x| := by
  split_ifs with hx
  · simp [hx]
  · rcases lt_trichotomy x 0 with hn | rfl | hp
    · rw [Real.sign_of_neg hn, abs_of_neg hn, mul_neg_one]
    · exact absurd rfl hx
    · rw [Real.sign_of_pos hp, abs_of_pos hp, mul_one]

/-- Coordinatewise binary `±1` sign of a vector `u : EuclideanSpace ℝ ι`, resolving exact zeros
via `tie : ι → Bool`. -/
def binarySignVec {ι : Type*} (tie : ι → Bool) (u : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ if u i = 0 then binarySignBit (tie i) else Real.sign (u i)

/-- Definitional unfolding of `Optimization.binarySignVec`. -/
theorem binarySignVec_def {ι : Type*} (tie : ι → Bool) (u : EuclideanSpace ℝ ι) :
    binarySignVec tie u =
      WithLp.toLp 2 fun i ↦ if u i = 0 then binarySignBit (tie i) else Real.sign (u i) :=
  rfl

/-- Coordinate evaluation of `Optimization.binarySignVec`. -/
@[simp, grind =]
theorem binarySignVec_apply {ι : Type*} (tie : ι → Bool) (u : EuclideanSpace ℝ ι) (i : ι) :
    binarySignVec tie u i = if u i = 0 then binarySignBit (tie i) else Real.sign (u i) :=
  rfl

/-- Squared Euclidean norm of `Optimization.binarySignVec tie u` equals `Fintype.card ι`. -/
theorem norm_binarySignVec_sq {ι : Type*} [Fintype ι] (tie : ι → Bool)
    (u : EuclideanSpace ℝ ι) :
    ‖binarySignVec tie u‖ ^ 2 = (Fintype.card ι : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i : ι, (binarySignVec tie u i) ^ 2 = ∑ _i : ι, (1 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ binarySignCoord_sq (tie i) (u i)
    _ = (Fintype.card ι : ℝ) := by simp

/-- Positive scalar invariance of `Optimization.binarySignVec`. -/
theorem binarySignVec_smul_pos {ι : Type*} (tie : ι → Bool) {c : ℝ} (hc : 0 < c)
    (u : EuclideanSpace ℝ ι) :
    binarySignVec tie (c • u) = binarySignVec tie u := by
  ext i
  simp only [binarySignVec_apply, PiLp.smul_apply, smul_eq_mul, mul_eq_zero, hc.ne', false_or]
  by_cases hi : u i = 0
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    rcases lt_trichotomy (u i) 0 with hn | h0 | hp
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hn), Real.sign_of_neg hn]
    · exact absurd h0 hi
    · rw [Real.sign_of_pos (mul_pos hc hp), Real.sign_of_pos hp]

end BinarySign

section VectorScaledSign

/-- Scaled binary sign compressor on `EuclideanSpace ℝ ι`: multiplies `binarySignVec tie u` by the
mean absolute entry `(∑ i, |u i|) / Fintype.card ι`. -/
def scaledSignCompress {ι : Type*} [Fintype ι] (tie : ι → Bool)
    (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((∑ i : ι, |u i|) / (Fintype.card ι : ℝ)) • binarySignVec tie u

/-- Definitional unfolding of `Optimization.scaledSignCompress`. -/
theorem scaledSignCompress_def {ι : Type*} [Fintype ι] (tie : ι → Bool)
    (u : EuclideanSpace ℝ ι) :
    scaledSignCompress tie u =
      ((∑ i : ι, |u i|) / (Fintype.card ι : ℝ)) • binarySignVec tie u :=
  rfl

/-- Coordinate evaluation of `Optimization.scaledSignCompress`. -/
@[simp, grind =]
theorem scaledSignCompress_apply {ι : Type*} [Fintype ι] (tie : ι → Bool)
    (u : EuclideanSpace ℝ ι) (i : ι) :
    scaledSignCompress tie u i =
      ((∑ j : ι, |u j|) / (Fintype.card ι : ℝ)) * binarySignVec tie u i :=
  rfl

/-- Evaluating `Optimization.scaledSignCompress` at `0` gives `0`. -/
@[simp, grind =]
theorem scaledSignCompress_zero {ι : Type*} [Fintype ι] (tie : ι → Bool) :
    scaledSignCompress tie (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [scaledSignCompress_def]

/-- Positive homogeneity of `Optimization.scaledSignCompress`. -/
theorem scaledSignCompress_smul_nonneg {ι : Type*} [Fintype ι] (tie : ι → Bool)
    {c : ℝ} (hc : 0 ≤ c) (u : EuclideanSpace ℝ ι) :
    scaledSignCompress tie (c • u) = c • scaledSignCompress tie u := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · rw [scaledSignCompress_def, scaledSignCompress_def, binarySignVec_smul_pos tie hc_pos,
      smul_smul]
    congr 1
    have hsum : ∑ i : ι, |(c • u) i| = c * ∑ i : ι, |u i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    rw [hsum, mul_div_assoc]

/-- Absolute scalar homogeneity of `Optimization.scaledSignCompress` (up to flipping zeros). -/
theorem scaledSignCompress_smul {ι : Type*} [Fintype ι] (tie : ι → Bool)
    (c : ℝ) (u : EuclideanSpace ℝ ι) (hc : 0 < c) :
    scaledSignCompress tie (c • u) = c • scaledSignCompress tie u :=
  scaledSignCompress_smul_nonneg tie hc.le u

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hf_a : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf_s
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    linarith [ih hf_s, mul_nonneg (mul_nonneg zero_le_two hf_a) hsum_nn]

/-- **Exact scaled-sign identity** on `EuclideanSpace ℝ ι`: for every tie choice `tie` and every
vector `u`, `‖scaledSignCompress tie u - u‖ ^ 2 = ‖u‖ ^ 2 - (∑ i, |u i|) ^ 2 / |ι|`. -/
theorem norm_scaledSignCompress_sub_sq {ι : Type*} [Fintype ι] (tie : ι → Bool)
    (u : EuclideanSpace ℝ ι) :
    ‖scaledSignCompress tie u - u‖ ^ 2 =
      ‖u‖ ^ 2 - (∑ i : ι, |u i|) ^ 2 / (Fintype.card ι : ℝ) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have hu : u = 0 := Subsingleton.elim _ _
    subst hu
    simp
  · have hd_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    set c : ℝ := (∑ i : ι, |u i|) / (Fintype.card ι : ℝ)
    have hinner : ⟪binarySignVec tie u, u⟫_ℝ = ∑ i : ι, |u i| := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, binarySignVec_apply, mul_binarySignCoord_self]
    rw [scaledSignCompress_def, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_binarySignVec_sq, real_inner_smul_left, hinner]
    dsimp only [c]
    field_simp [hd_ne]
    ring

/-- **Nonexpansiveness** of `Optimization.scaledSignCompress`:
`‖scaledSignCompress tie u‖ ≤ ‖u‖` for all `tie` and `u`. -/
theorem norm_scaledSignCompress_le {ι : Type*} [Fintype ι] (tie : ι → Bool)
    (u : EuclideanSpace ℝ ι) :
    ‖scaledSignCompress tie u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [scaledSignCompress_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_binarySignVec_sq, EuclideanSpace.real_norm_sq_eq]
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |u i|)
    have h1 : (∑ _i : ι, (1 : ℝ) ^ 2) = (Fintype.card ι : ℝ) := by simp
    have hsq : ∑ i : ι, |u i| ^ 2 = ∑ i : ι, u i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ sq_abs (u i)
    simp only [one_mul, h1, hsq] at hcs
    calc
      ((∑ i : ι, |u i|) / (Fintype.card ι : ℝ)) ^ 2 * (Fintype.card ι : ℝ)
        = (∑ i : ι, |u i|) ^ 2 / (Fintype.card ι : ℝ) := by field_simp [hd_pos.ne']
      _ ≤ ((Fintype.card ι : ℝ) * ∑ i : ι, u i ^ 2) / (Fintype.card ι : ℝ) :=
        div_le_div_of_nonneg_right hcs hd_pos.le
      _ = ∑ i : ι, u i ^ 2 := by field_simp [hd_pos.ne']

/-- **Deterministic contractivity of scaled sign**: for every nonempty finite `ι` and every
tie-breaking choice `tie`, `scaledSignCompress tie` is a deterministic `(1 / |ι|)`-contractive
compressor. -/
theorem isDetContractiveCompressor_scaledSignCompress {ι : Type*} [Fintype ι] [Nonempty ι]
    (tie : ι → Bool) :
    IsDetContractiveCompressor (scaledSignCompress tie) (1 / (Fintype.card ι : ℝ)) := by
  intro u
  rw [norm_scaledSignCompress_sub_sq]
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm_sq : ‖u‖ ^ 2 ≤ (∑ i : ι, |u i|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [sq_abs] using
      sum_sq_le_sq_sum_of_nonneg Finset.univ fun i _ ↦ abs_nonneg (u i)
  have hdiv : ‖u‖ ^ 2 / (Fintype.card ι : ℝ) ≤ (∑ i : ι, |u i|) ^ 2 / (Fintype.card ι : ℝ) :=
    div_le_div_of_nonneg_right hnorm_sq hd_pos.le
  linarith [show (1 - 1 / (Fintype.card ι : ℝ)) * ‖u‖ ^ 2 =
    ‖u‖ ^ 2 - ‖u‖ ^ 2 / (Fintype.card ι : ℝ) by ring]

/-- Uniform probability mass function over binary tie-breaking assignments `ι → Bool`. -/
def scaledSignPMF (ι : Type*) [Fintype ι] : PMF (ι → Bool) := by
  classical
  exact PMF.ofFintype (fun _ : ι → Bool ↦ ((2 ^ Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by positivity)) (ENNReal.natCast_ne_top _))

/-- Definitional unfolding of `Optimization.scaledSignPMF`. -/
theorem scaledSignPMF_def (ι : Type*) [Fintype ι] (tie : ι → Bool) :
    scaledSignPMF ι tie = ((2 ^ Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹ :=
  rfl

/-- Uniform probability measure over binary tie-breaking assignments `ι → Bool`. -/
def scaledSignMeasure (ι : Type*) [Fintype ι] : Measure (ι → Bool) :=
  (scaledSignPMF ι).toMeasure

/-- Definitional unfolding of `Optimization.scaledSignMeasure`. -/
theorem scaledSignMeasure_def (ι : Type*) [Fintype ι] :
    scaledSignMeasure ι = (scaledSignPMF ι).toMeasure :=
  rfl

/-- `Optimization.scaledSignMeasure` is a probability measure. -/
instance instIsProbabilityMeasureScaledSignMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (scaledSignMeasure ι) := by
  rw [scaledSignMeasure_def]
  exact PMF.toMeasure.isProbabilityMeasure _

/-- Joint strong measurability of `Function.uncurry scaledSignCompress` on
`(ι → Bool) × EuclideanSpace ℝ ι`. -/
theorem stronglyMeasurable_uncurry_scaledSignCompress (ι : Type*) [Fintype ι] :
    StronglyMeasurable (Function.uncurry (scaledSignCompress (ι := ι))) := by
  refine stronglyMeasurable_uncurry_of_countable fun tie ↦ ?_
  have hmeas_coord : ∀ i : ι, Measurable fun u : EuclideanSpace ℝ ι ↦
      if u i = 0 then binarySignBit (tie i) else Real.sign (u i) := by
    intro i
    have hu : Measurable fun u : EuclideanSpace ℝ ι ↦ u i :=
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable
    refine Measurable.ite (measurableSet_eq_fun hu measurable_const) measurable_const ?_
    exact TauCeti.measurable_real_sign.comp hu
  have hmeas_vec : Measurable fun u : EuclideanSpace ℝ ι ↦ binarySignVec tie u := by
    refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp ?_
    exact measurable_pi_iff.mpr hmeas_coord
  have hmeas_scale : Measurable fun u : EuclideanSpace ℝ ι ↦
      (∑ i : ι, |u i|) / (Fintype.card ι : ℝ) := by
    refine Measurable.div_const (Finset.measurable_sum _ fun i _ ↦ ?_) _
    exact (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)).measurable
  exact (hmeas_scale.smul hmeas_vec).stronglyMeasurable

/-- **Stochastic contractivity of scaled sign**: `scaledSignCompress` is a stochastic
`(1 / |ι|)`-contractive compressor under `Optimization.scaledSignMeasure ι`. -/
theorem isContractiveCompressor_scaledSignCompress {ι : Type*} [Fintype ι] [Nonempty ι] :
    IsContractiveCompressor (scaledSignCompress (ι := ι)) (scaledSignMeasure ι)
      (1 / (Fintype.card ι : ℝ)) := by
  refine isContractiveCompressor_of_det (fun u ↦ ?_) isDetContractiveCompressor_scaledSignCompress
  exact (stronglyMeasurable_uncurry_scaledSignCompress ι).comp_measurable
    (measurable_id.prodMk measurable_const)

end VectorScaledSign

end Optimization

/-! ### Matrix Frobenius lift of scaled sign -/

namespace Matrix

section MatrixScaledSign

variable {m n : Type*}

/-- Entrywise binary `±1` sign matrix, resolving zero entries via `tie : m → n → Bool`. -/
def entryBinarySign (tie : m → n → Bool) (A : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ if A i j = 0 then Optimization.binarySignBit (tie i j) else Real.sign (A i j)

/-- Definitional unfolding of `Matrix.entryBinarySign`. -/
theorem entryBinarySign_def (tie : m → n → Bool) (A : Matrix m n ℝ) :
    A.entryBinarySign tie =
      Matrix.of fun i j ↦
        if A i j = 0 then Optimization.binarySignBit (tie i j) else Real.sign (A i j) :=
  rfl

/-- Entrywise evaluation of `Matrix.entryBinarySign`. -/
@[simp, grind =]
theorem entryBinarySign_apply (tie : m → n → Bool) (A : Matrix m n ℝ) (i : m) (j : n) :
    A.entryBinarySign tie i j =
      if A i j = 0 then Optimization.binarySignBit (tie i j) else Real.sign (A i j) :=
  rfl

/-- Positive scalar invariance of `Matrix.entryBinarySign`. -/
theorem entryBinarySign_smul_pos (tie : m → n → Bool) {c : ℝ} (hc : 0 < c) (A : Matrix m n ℝ) :
    (c • A).entryBinarySign tie = A.entryBinarySign tie := by
  ext i j
  simp only [entryBinarySign_apply, Matrix.smul_apply, smul_eq_mul, mul_eq_zero, hc.ne',
    false_or]
  by_cases hij : A i j = 0
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    rcases lt_trichotomy (A i j) 0 with hn | h0 | hp
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hn), Real.sign_of_neg hn]
    · exact absurd h0 hij
    · rw [Real.sign_of_pos (mul_pos hc hp), Real.sign_of_pos hp]

/-- Matrix scaled binary sign compressor `(‖A‖₁ / (|m| |n|)) • A.entryBinarySign tie`. -/
def scaledSignCompress [Fintype m] [Fintype n] (tie : m → n → Bool)
    (A : Matrix m n ℝ) : Matrix m n ℝ :=
  (A.entryL1Norm / ((Fintype.card m : ℝ) * (Fintype.card n : ℝ))) • A.entryBinarySign tie

/-- Definitional unfolding of `Matrix.scaledSignCompress`. -/
theorem scaledSignCompress_def [Fintype m] [Fintype n] (tie : m → n → Bool)
    (A : Matrix m n ℝ) :
    A.scaledSignCompress tie =
      (A.entryL1Norm / ((Fintype.card m : ℝ) * (Fintype.card n : ℝ))) • A.entryBinarySign tie :=
  rfl

/-- Entrywise evaluation of `Matrix.scaledSignCompress`. -/
@[simp, grind =]
theorem scaledSignCompress_apply [Fintype m] [Fintype n] (tie : m → n → Bool)
    (A : Matrix m n ℝ) (i : m) (j : n) :
    A.scaledSignCompress tie i j =
      (A.entryL1Norm / ((Fintype.card m : ℝ) * (Fintype.card n : ℝ))) *
        A.entryBinarySign tie i j :=
  rfl

/-- Evaluating `Matrix.scaledSignCompress` at `0` yields `0`. -/
@[simp, grind =]
theorem scaledSignCompress_zero [Fintype m] [Fintype n] (tie : m → n → Bool) :
    (0 : Matrix m n ℝ).scaledSignCompress tie = 0 := by
  simp [scaledSignCompress_def]

end MatrixScaledSign

section MatrixFrobeniusContractivity

open scoped Matrix.Norms.Frobenius

variable {m n : Type*}

private def prodEquivMat (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m × n) where
  toFun A := WithLp.toLp 2 (fun p : m × n ↦ A p.1 p.2)
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' A := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    change ‖WithLp.toLp 2 (fun p : m × n ↦ A p.1 p.2)‖ ^ 2 = ‖A‖ ^ 2
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, ← real_inner_self_eq_norm_sq A,
      frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

private lemma prodEquivMat_scaledSign [Fintype m] [Fintype n] (tie : m → n → Bool)
    (A : Matrix m n ℝ) :
    prodEquivMat m n (A.scaledSignCompress tie) =
      Optimization.scaledSignCompress (fun p : m × n ↦ tie p.1 p.2) (prodEquivMat m n A) := by
  ext ⟨i, j⟩
  change A.scaledSignCompress tie i j =
    Optimization.scaledSignCompress (fun p : m × n ↦ tie p.1 p.2) (prodEquivMat m n A) (i, j)
  rw [scaledSignCompress_apply, Optimization.scaledSignCompress_apply, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul]
  have hl1 : ∑ x : m, ∑ y : n, |((prodEquivMat m n) A).ofLp (x, y)| = A.entryL1Norm := by
    rw [entryL1Norm_def]
    rfl
  rw [hl1]
  rfl

/-- **Exact matrix scaled-sign Frobenius identity**: for all `tie` and `A : Matrix m n ℝ`,
`‖A.scaledSignCompress tie - A‖ ^ 2 = ‖A‖ ^ 2 - A.entryL1Norm ^ 2 / (|m| * |n|)`. -/
theorem frobenius_norm_scaledSignCompress_sub_sq [Fintype m] [Fintype n]
    (tie : m → n → Bool) (A : Matrix m n ℝ) :
    ‖A.scaledSignCompress tie - A‖ ^ 2 =
      ‖A‖ ^ 2 - A.entryL1Norm ^ 2 / ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) := by
  have h1 : ‖A.scaledSignCompress tie - A‖ =
      ‖Optimization.scaledSignCompress (fun p : m × n ↦ tie p.1 p.2) (prodEquivMat m n A) -
        prodEquivMat m n A‖ := by
    rw [← prodEquivMat_scaledSign, ← map_sub, (prodEquivMat m n).norm_map]
  have h2 : ‖A‖ = ‖prodEquivMat m n A‖ := ((prodEquivMat m n).norm_map A).symm
  have hl1 : ∑ p : m × n, |(prodEquivMat m n A) p| = A.entryL1Norm := by
    rw [Fintype.sum_prod_type, entryL1Norm_def]
    rfl
  rw [h1, h2, Optimization.norm_scaledSignCompress_sub_sq, hl1, Fintype.card_prod, Nat.cast_mul]

/-- **Frobenius nonexpansiveness** of `Matrix.scaledSignCompress`:
`‖A.scaledSignCompress tie‖ ≤ ‖A‖`. -/
theorem frobenius_norm_scaledSignCompress_le [Fintype m] [Fintype n]
    (tie : m → n → Bool) (A : Matrix m n ℝ) :
    ‖A.scaledSignCompress tie‖ ≤ ‖A‖ := by
  have h1 : ‖A.scaledSignCompress tie‖ =
      ‖Optimization.scaledSignCompress (fun p : m × n ↦ tie p.1 p.2) (prodEquivMat m n A)‖ := by
    rw [← prodEquivMat_scaledSign, (prodEquivMat m n).norm_map]
  have h2 : ‖A‖ = ‖prodEquivMat m n A‖ := ((prodEquivMat m n).norm_map A).symm
  rw [h1, h2]
  exact Optimization.norm_scaledSignCompress_le _ _

/-- **Deterministic Frobenius contractivity** of `Matrix.scaledSignCompress` with parameter
`1 / (|m| * |n|)`. -/
theorem isDetContractiveCompressor_matrix_scaledSignCompress [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] (tie : m → n → Bool) :
    Optimization.IsDetContractiveCompressor (Matrix.scaledSignCompress (m := m) (n := n) tie)
      (1 / ((Fintype.card m : ℝ) * (Fintype.card n : ℝ))) := by
  intro A
  have hdet := Optimization.isDetContractiveCompressor_scaledSignCompress
    (ι := m × n) (fun p ↦ tie p.1 p.2) (prodEquivMat m n A)
  rw [← prodEquivMat_scaledSign, ← map_sub, (prodEquivMat m n).norm_map,
    (prodEquivMat m n).norm_map, Fintype.card_prod, Nat.cast_mul] at hdet
  exact hdet

/-- Uniform probability mass function over matrix tie-breaking assignments `m → n → Bool`. -/
def scaledSignMatrixPMF (m n : Type*) [Fintype m] [Fintype n] : PMF (m → n → Bool) := by
  classical
  exact PMF.ofFintype
    (fun _ : m → n → Bool ↦ ((2 ^ (Fintype.card m * Fintype.card n) : ℕ) : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_bool, ← pow_mul, mul_comm (Fintype.card n), nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by positivity))
        (ENNReal.natCast_ne_top _))

/-- Definitional unfolding of `Matrix.scaledSignMatrixPMF`. -/
theorem scaledSignMatrixPMF_def (m n : Type*) [Fintype m] [Fintype n] (tie : m → n → Bool) :
    scaledSignMatrixPMF m n tie = ((2 ^ (Fintype.card m * Fintype.card n) : ℕ) : ℝ≥0∞)⁻¹ :=
  rfl

/-- Uniform probability measure over matrix tie-breaking assignments `m → n → Bool`. -/
def scaledSignMatrixMeasure (m n : Type*) [Fintype m] [Fintype n] : Measure (m → n → Bool) :=
  (scaledSignMatrixPMF m n).toMeasure

/-- Definitional unfolding of `Matrix.scaledSignMatrixMeasure`. -/
theorem scaledSignMatrixMeasure_def (m n : Type*) [Fintype m] [Fintype n] :
    scaledSignMatrixMeasure m n = (scaledSignMatrixPMF m n).toMeasure :=
  rfl

/-- `Matrix.scaledSignMatrixMeasure` is a probability measure. -/
instance instIsProbabilityMeasureScaledSignMatrixMeasure (m n : Type*) [Fintype m] [Fintype n] :
    IsProbabilityMeasure (scaledSignMatrixMeasure m n) := by
  rw [scaledSignMatrixMeasure_def]
  exact PMF.toMeasure.isProbabilityMeasure _

/-- **Stochastic Frobenius contractivity** of `Matrix.scaledSignCompress`. -/
theorem isContractiveCompressor_matrix_scaledSignCompress [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] :
    Optimization.IsContractiveCompressor (Matrix.scaledSignCompress (m := m) (n := n))
      (scaledSignMatrixMeasure m n) (1 / ((Fintype.card m : ℝ) * (Fintype.card n : ℝ))) := by
  refine Optimization.isContractiveCompressor_of_det (fun A ↦ ?_)
    isDetContractiveCompressor_matrix_scaledSignCompress
  have hmeas : StronglyMeasurable fun tie : m → n → Bool ↦
      Optimization.scaledSignCompress (fun p : m × n ↦ tie p.1 p.2) (prodEquivMat m n A) :=
    (Measurable.of_discrete).stronglyMeasurable
  have heq : (fun tie : m → n → Bool ↦ A.scaledSignCompress tie) =
      fun tie ↦ (prodEquivMat m n).symm
        (Optimization.scaledSignCompress (fun p : m × n ↦ tie p.1 p.2) (prodEquivMat m n A)) := by
    ext tie i j
    rw [← prodEquivMat_scaledSign]
    rfl
  rw [heq]
  exact (prodEquivMat m n).symm.continuous.comp_stronglyMeasurable hmeas

end MatrixFrobeniusContractivity

end Matrix

/-! ### Sharpness and non-contractivity witnesses -/

section Witnesses

namespace Optimization

/-- **Sharpness witness**: for any nonempty finite index type `ι` and any `tie`, every `1`-sparse
unit coordinate vector attains exact equality in the `(1 / |ι|)`-contraction bound. -/
theorem exists_scaledSignCompress_sharpness {ι : Type*} [Fintype ι] [Nonempty ι]
    (tie : ι → Bool) :
    ∃ u : EuclideanSpace ℝ ι, u ≠ 0 ∧
      ‖scaledSignCompress tie u - u‖ ^ 2 = (1 - 1 / (Fintype.card ι : ℝ)) * ‖u‖ ^ 2 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ if i = i₀ then (1 : ℝ) else 0
  refine ⟨u, ?_, ?_⟩
  · intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i₀) h0
    simp [u] at h
  · have hnorm : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single i₀]
      · simp [u]
      · intro i _ hi; simp [u, hi]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    have hl1 : ∑ i : ι, |u i| = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [u]
      · intro i _ hi; simp [u, hi]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    rw [norm_scaledSignCompress_sub_sq, hnorm, hl1]
    ring

/-- **Parameter sharpness**: `Optimization.scaledSignCompress tie` fails to be a deterministic
`α`-contractive compressor whenever `α > 1 / |ι|`. -/
theorem not_isDetContractiveCompressor_scaledSignCompress_of_gt {ι : Type*} [Fintype ι]
    [Nonempty ι] (tie : ι → Bool) {α : ℝ} (hα : 1 / (Fintype.card ι : ℝ) < α) :
    ¬ IsDetContractiveCompressor (scaledSignCompress tie) α := by
  intro hC
  obtain ⟨u, hu0, heq⟩ := exists_scaledSignCompress_sharpness tie
  have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  have hle := hC.apply u
  rw [heq] at hle
  nlinarith

/-- **Unscaled sign non-contractivity**: for any nonempty finite index type `ι`, any `tie`, and
any `α : ℝ`, unscaled `binarySignVec tie` is not a deterministic `α`-contractive compressor. -/
theorem not_isDetContractiveCompressor_binarySignVec {ι : Type*} [Fintype ι] [Nonempty ι]
    (tie : ι → Bool) (α : ℝ) :
    ¬ IsDetContractiveCompressor (binarySignVec tie) α := by
  classical
  intro hC
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let c : ℝ := min (1 / 2) (1 / (4 * (1 + |α|)))
  have hc_pos : 0 < c := by
    refine lt_min (by norm_num) (div_pos one_pos ?_)
    have hnn : 0 ≤ |α| := abs_nonneg α
    linarith
  have hc_le_half : c ≤ 1 / 2 := min_le_left _ _
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ if i = i₀ then c else 0
  have hnorm_u : ‖u‖ ^ 2 = c ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single i₀]
    · simp [u]
    · intro i _ hi; simp [u, hi]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hcoord : (binarySignVec tie u i₀ - u i₀) ^ 2 ≥ (1 - c) ^ 2 := by
    have hui : u i₀ = c := by simp [u]
    simp only [binarySignVec_apply, hui, hc_pos.ne', ↓reduceIte, Real.sign_of_pos hc_pos]
    norm_num
  have hsub_ge : ‖binarySignVec tie u - u‖ ^ 2 ≥ (1 - c) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsingle := Finset.single_le_sum (f := fun i : ι ↦ (binarySignVec tie u i - u i) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    exact hcoord.trans hsingle
  have hbound : (1 - α) * ‖u‖ ^ 2 ≤ (1 + |α|) * c ^ 2 := by
    rw [hnorm_u]
    exact mul_le_mul_of_nonneg_right (by linarith [neg_le_abs α]) (sq_nonneg c)
  have hc_bound : (1 + |α|) * c ≤ 1 / 4 := by
    have hpos1 : 0 < 1 + |α| := by linarith [abs_nonneg α]
    calc
      (1 + |α|) * c ≤ (1 + |α|) * (1 / (4 * (1 + |α|))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hpos1.le
      _ = 1 / 4 := by field_simp [hpos1.ne']
  have hsmall : (1 + |α|) * c ^ 2 ≤ c / 4 := by
    calc
      (1 + |α|) * c ^ 2 = ((1 + |α|) * c) * c := by ring
      _ ≤ (1 / 4) * c := mul_le_mul_of_nonneg_right hc_bound hc_pos.le
      _ = c / 4 := by ring
  have hbig : (1 - c) ^ 2 ≥ 1 / 4 := by nlinarith
  have hC_u := hC.apply u
  linarith [hC_u, hsub_ge, hbound, hsmall, hbig]

end Optimization

namespace Matrix

/-- **Spectral-norm non-contractivity of scaled sign**: on `n × n` real matrices (`n ≥ 2`) equipped
with the spectral norm (`Matrix.Norms.L2Operator`), `Matrix.scaledSignCompress tie` fails to be a
deterministic `α`-contractive compressor for every `α > 0`, as witnessed by
$Y_\delta = (1 - \delta) I_n + \delta J_n$ as $\delta \downarrow 0$. -/
theorem not_isDetContractiveCompressor_spectralNorm_scaledSignCompress
    {n : ℕ} (hn : 2 ≤ n) (tie : Fin n → Fin n → Bool) {α : ℝ} (hα : 0 < α) :
    open scoped Matrix.Norms.L2Operator in
    ¬ Optimization.IsDetContractiveCompressor
        (Matrix.scaledSignCompress (m := Fin n) (n := Fin n) tie) α := by
  open scoped Matrix.Norms.L2Operator in
  intro hC
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
  let v : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ if i = i₀ then 1 else if i = i₁ then -1 else 0
  have hv_sum : ∑ i : Fin n, v i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, v i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, ne_eq] at hi
        simp [v, hi.2.1, hi.1]
    have hv0 : v i₀ = 1 := by simp [v]
    have hv1 : v i₁ = -1 := by simp [v, hi01.symm]
    linarith
  have hv_sq : ‖v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, v i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, ne_eq] at hi
        simp [v, hi.2.1, hi.1]
    have hv0 : v i₀ = 1 := by simp [v]
    have hv1 : v i₁ = -1 := by simp [v, hi01.symm]
    rw [hv0, hv1, hrest]
    norm_num
  have hv_norm : ‖v‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg v), hv_sq]
  have hJ_norm : ‖J‖ ≤ (n : ℝ) := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hn_pos.le fun u ↦ ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg hn_pos.le (norm_nonneg u))
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun j ↦ u j)
    have h1 : (∑ _j : Fin n, (1 : ℝ) ^ 2) = (n : ℝ) := by simp
    simp only [one_mul, h1] at hcs
    have hJu : ∀ i : Fin n, (Matrix.toEuclideanLin J u) i = ∑ j : Fin n, u j := fun i ↦ by
      simp [J, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hsum_sq : ∑ i : Fin n, ((Matrix.toEuclideanLin J u) i) ^ 2 =
        (n : ℝ) * (∑ j : Fin n, u j) ^ 2 := by
      calc
        ∑ i : Fin n, ((Matrix.toEuclideanLin J u) i) ^ 2
          = ∑ _i : Fin n, (∑ j : Fin n, u j) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hJu i]
        _ = (n : ℝ) * (∑ j : Fin n, u j) ^ 2 := by simp
    change ∑ i : Fin n, ((Matrix.toEuclideanLin J u) i) ^ 2 ≤
      (n : ℝ) ^ 2 * ∑ x : Fin n, (u x) ^ 2
    rw [hsum_sq]
    nlinarith [sq_nonneg (∑ j : Fin n, u j)]
  have hev : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < δ ∧ δ < 1 ∧ (1 - α) * (1 + ((n : ℝ) - 1) * δ) ^ 2 < (1 - δ) ^ 2 := by
    have hpos : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < δ := eventually_nhdsWithin_of_forall
      fun _ h ↦ h
    have hlt1 : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), δ < 1 :=
      (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt).eventually
        (gt_mem_nhds one_pos)
    have hlim1 : Filter.Tendsto (fun δ : ℝ ↦ (1 - δ) ^ 2) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 1) := by
      have hc : Continuous fun δ : ℝ ↦ (1 - δ) ^ 2 := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Filter.Tendsto (fun δ : ℝ ↦ (1 - α) * (1 + ((n : ℝ) - 1) * δ) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - α)) := by
      have hc : Continuous fun δ : ℝ ↦ (1 - α) * (1 + ((n : ℝ) - 1) * δ) ^ 2 := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hpos.and (hlt1.and (hlim2.eventually_lt hlim1 (by linarith)))
  obtain ⟨δ, hδ0, hδ1, hineq⟩ := hev.exists
  let Y : Matrix (Fin n) (Fin n) ℝ := (1 - δ) • (1 : Matrix (Fin n) (Fin n) ℝ) + δ • J
  have hY_pos : ∀ i j : Fin n, 0 < Y i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp only [Y, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        Matrix.of_apply, mul_one, J]
      linarith
    · simp only [Y, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
        Matrix.of_apply, mul_zero, zero_add, mul_one, J]
      exact hδ0
  have hbin : Y.entryBinarySign tie = J := by
    ext i j
    simp only [Matrix.entryBinarySign_apply, (hY_pos i j).ne', ↓reduceIte,
      Real.sign_of_pos (hY_pos i j)]
    rfl
  have hl1 : Y.entryL1Norm = (n : ℝ) * (1 + ((n : ℝ) - 1) * δ) := by
    rw [Matrix.entryL1Norm_def]
    have hrow : ∀ i : Fin n, ∑ j : Fin n, |Y i j| = 1 + ((n : ℝ) - 1) * δ := fun i ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : |Y i i| = 1 := by
        have hYeq : Y i i = 1 := by
          simp [Y, J]
        rw [hYeq, abs_one]
      have hoff : ∑ j ∈ Finset.univ.erase i, |Y i j| = ((n : ℝ) - 1) * δ := by
        have hterm : ∀ j ∈ Finset.univ.erase i, |Y i j| = δ := fun j hj ↦ by
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hYeq : Y i j = δ := by
            simp [Y, J, Matrix.one_apply_ne hij]
          rw [hYeq, abs_of_pos hδ0]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem
          (Finset.mem_univ i), Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n),
          Nat.cast_one]
      linarith
    simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hCY : Y.scaledSignCompress tie - Y = (1 - δ) • ((1 / (n : ℝ)) • J - 1) := by
    rw [Matrix.scaledSignCompress_def, hbin, hl1, Fintype.card_fin]
    have hscale : ((n : ℝ) * (1 + ((n : ℝ) - 1) * δ)) / ((n : ℝ) * (n : ℝ)) =
        (1 + ((n : ℝ) - 1) * δ) / (n : ℝ) := by field_simp [hn_pos.ne']
    rw [hscale]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, J, Y]
    field_simp [hn_pos.ne']
    ring
  have hmul_v : Matrix.toEuclideanLin (Y.scaledSignCompress tie - Y) v = -(1 - δ) • v := by
    ext i
    rw [hCY, Matrix.toLpLin_apply]
    have hJv : J *ᵥ v = 0 := by
      ext k
      simp [J, Matrix.mulVec, dotProduct, hv_sum]
    have h1v : (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = v := Matrix.one_mulVec v
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, hJv, smul_zero, zero_sub, h1v,
      PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_neg, Pi.neg_apply, neg_smul, smul_neg]
    rfl
  have hlow : 1 - δ ≤ ‖Y.scaledSignCompress tie - Y‖ := by
    have hstep : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
        (Y.scaledSignCompress tie - Y)) v‖ ≤
        ‖Y.scaledSignCompress tie - Y‖ * ‖v‖ := by
      rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.le_opNorm _ v
    change ‖Matrix.toEuclideanLin (Y.scaledSignCompress tie - Y) v‖ ≤
        ‖Y.scaledSignCompress tie - Y‖ * ‖v‖ at hstep
    rw [hmul_v, norm_smul, norm_neg, Real.norm_of_nonneg (sub_nonneg.mpr hδ1.le)] at hstep
    have hv_pos : 0 < ‖v‖ := by
      rw [hv_norm]
      positivity
    exact le_of_mul_le_mul_right hstep hv_pos
  have hY_le : ‖Y‖ ≤ 1 + ((n : ℝ) - 1) * δ := by
    have htri : ‖Y‖ ≤ ‖(1 - δ) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ + ‖δ • J‖ := norm_add_le _ _
    have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      have hid : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
          (1 : Matrix (Fin n) (Fin n) ℝ)) u = u := by
        ext i; simp
      rw [hid, one_mul]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hδ1.le),
      Real.norm_of_nonneg hδ0.le] at htri
    nlinarith
  have hdet := hC.apply Y
  have hlhs : (1 - δ) ^ 2 ≤ ‖Y.scaledSignCompress tie - Y‖ ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hδ1.le) hlow 2
  by_cases h1α : 0 ≤ 1 - α
  · have hrhs : (1 - α) * ‖Y‖ ^ 2 ≤ (1 - α) * (1 + ((n : ℝ) - 1) * δ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hY_le 2) h1α
    linarith
  · push Not at h1α
    have hneg : (1 - α) * ‖Y‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1α.le (sq_nonneg _)
    have hpos_lhs : 0 < (1 - δ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hδ1)
    linarith

end Matrix

end Witnesses
end
