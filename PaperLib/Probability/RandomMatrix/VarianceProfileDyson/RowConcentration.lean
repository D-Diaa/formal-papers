module

public import PaperLib.Probability.RandomMatrix.VarianceProfileDyson.DysonKacKrein
public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import PaperLib.Probability.SpikedSampleCovariance.ResolventAlgebra
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.McDiarmid.Basic

/-!
# Leave-One-Out Woodbury Identities and Row-Level McDiarmid Concentration

Woodbury resolvent diagonal identities, row-level sub-Gaussian McDiarmid exponential tails, and
Efron--Stein `L²` variance bounds for variance-profile sample Gram resolvents
`Q_p(z) = Matrix.gramRightRes X z`, companion resolvents `Q̃_n(z) = Matrix.gramLeftRes X z`, and
HLN diagonal resolvents `R_p(z) = hlnDiagResolvent γ X z`:

* Leave-one-column-out and leave-one-row-out Woodbury diagonal identities
  `Matrix.gramRightRes_apply_self_eq` and `Matrix.gramLeftRes_apply_self_eq`.
* Integrability of Gram resolvent entries and weighted traces across `TauCeti.extNonnegReals`.
* Row-level McDiarmid sub-Gaussian exponential tail bounds
  `ProbabilityTheory.measureReal_norm_trace_gramRightRes_sub_mean_ge_le` and
  `ProbabilityTheory.measureReal_norm_trace_hlnDiagResolvent_sub_mean_ge_le`.
* Efron--Stein `L²` variance bounds
  `ProbabilityTheory.integral_norm_trace_colVarDiag_gramLeftRes_sub_mean_sq_le` and
  `ProbabilityTheory.integral_norm_trace_rowVarDiag_gramRightRes_sub_mean_sq_le`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix NNReal

/-! ### Leave-one-column-out and leave-one-row-out Woodbury diagonal identities -/

namespace Matrix

section WoodburyDiagonal

private lemma sampleGramLeft_eq_zeroColMat_add {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℂ)
    (j : Fin p) :
    sampleGramLeft X =
      sampleGramLeft (Matrix.of fun i k ↦ if k = j then 0 else X i k) +
        ((n : ℝ)⁻¹ : ℂ) • vecMulVec (fun i ↦ X i j) (star (fun i ↦ X i j)) := by
  ext a b
  simp only [sampleGramLeft_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, vecMulVec_apply, Pi.star_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase (a := j)
    (f := fun k ↦ (if k = j then (0 : ℂ) else X a k) * star (if k = j then (0 : ℂ) else X b k))
    _ (Finset.mem_univ j)]
  have hrest : (∑ k ∈ Finset.univ.erase j, (if k = j then (0 : ℂ) else X a k) *
        star (if k = j then (0 : ℂ) else X b k)) =
      ∑ k ∈ Finset.univ.erase j, X a k * star (X b k) :=
    Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  simp only [↓reduceIte, zero_mul, zero_add, hrest, mul_add]; rw [add_comm]

private lemma sampleGramRight_eq_zeroRowMat_add {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℂ)
    (i : Fin n) :
    sampleGramRight X =
      sampleGramRight (Matrix.of fun l k ↦ if l = i then 0 else X l k) +
        ((n : ℝ)⁻¹ : ℂ) •
          vecMulVec (fun k ↦ star (X i k)) (star (fun k ↦ star (X i k))) := by
  ext a b
  simp only [sampleGramRight_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, vecMulVec_apply, Pi.star_apply,
    star_star]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase (a := i)
    (f := fun l ↦ star (if l = i then (0 : ℂ) else X l a) * (if l = i then (0 : ℂ) else X l b))
    _ (Finset.mem_univ i)]
  have hrest : (∑ l ∈ Finset.univ.erase i, star (if l = i then (0 : ℂ) else X l a) *
        (if l = i then (0 : ℂ) else X l b)) =
      ∑ l ∈ Finset.univ.erase i, star (X l a) * X l b :=
    Finset.sum_congr rfl fun l hl ↦ by simp [Finset.ne_of_mem_erase hl]
  simp only [↓reduceIte, star_zero, zero_mul, zero_add, hrest, mul_add]; rw [add_comm]

private lemma woodbury_diag_helper {n m : ℕ} {S S0 : Matrix (Fin m) (Fin m) ℂ}
    (hS0 : S0.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (x : Fin m → ℂ)
    (hsplit : S = S0 + ((n : ℝ)⁻¹ : ℂ) • vecMulVec x (star x)) {res : ℂ}
    (hid : ((n : ℝ)⁻¹ : ℂ) * (star x ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ x)) = 1 + z * res) :
    res = -(z * (1 + ((n : ℝ)⁻¹ : ℂ) * (star x ⬝ᵥ ((S0 - z • 1)⁻¹ *ᵥ x))))⁻¹ := by
  have hz0 : z ≠ 0 := fun h0 ↦ hz (by simp [h0])
  set q := star x ⬝ᵥ ((S0 - z • 1)⁻¹ *ᵥ x)
  set ninv : ℂ := ((n : ℝ)⁻¹ : ℂ)
  set den := 1 + ninv * q
  have hd : den ≠ 0 := by
    simpa [den, q, ninv] using hS0.one_add_mul_dotProduct_inv_sub_smul_one_ne_zero (n : ℝ)⁻¹ x hz
  have hwood : (S - z • 1)⁻¹ *ᵥ x = den⁻¹ • ((S0 - z • 1)⁻¹ *ᵥ x) := by
    have h := hS0.inv_add_smul_vecMulVec_sub_smul_one_mulVec (n : ℝ)⁻¹ x hz
    rw [show S0 + (((n : ℝ)⁻¹ : ℝ) : ℂ) • vecMulVec x (star x) = S by
      simpa [ninv] using hsplit.symm] at h
    simpa [den, q, ninv] using h
  rw [hwood, dotProduct_smul, smul_eq_mul] at hid
  have hcancel : ninv * (den⁻¹ * q) * den = den - 1 := by
    calc ninv * (den⁻¹ * q) * den = ninv * q * (den⁻¹ * den) := by ring
      _ = den - 1 := by rw [inv_mul_cancel₀ hd, mul_one]; dsimp [den]; ring
  have hprod : (z * den) * res = -1 := by
    have hmul := congrArg (· * den) hid; rw [hcancel] at hmul; linear_combination -hmul
  exact mul_left_cancel₀ (mul_ne_zero hz0 hd)
    (by rw [hprod, mul_neg, mul_inv_cancel₀ (mul_ne_zero hz0 hd)])

/-- Deterministic leave-one-column-out Woodbury identity for the `(j, j)` diagonal entry of
`gramRightRes X z` whenever `z.im ≠ 0`. -/
theorem gramRightRes_apply_self_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z.im ≠ 0) (j : Fin p) :
    gramRightRes X z j j =
      -(z * (1 + ((n : ℝ)⁻¹ : ℂ) *
        (star (fun i ↦ X i j) ⬝ᵥ
          (gramLeftRes (Matrix.of fun i k ↦ if k = j then 0 else X i k) z *ᵥ
            fun i ↦ X i j))))⁻¹ := by
  have hzcut := TauCeti.mem_extNonnegReals_of_im_ne_zero hz
  have hid := congrFun (congrFun (sampleGramRight_mul_gramRightRes X hzcut) j) j
  rw [sampleGramRight_def, Matrix.smul_mul, Matrix.mul_assoc,
    mul_gramRightRes_eq_gramLeftRes_mul X hzcut] at hid
  have hlhs : (((n : ℝ)⁻¹ : ℂ) • (Xᴴ * (gramLeftRes X z * X))) j j =
      ((n : ℝ)⁻¹ : ℂ) * (star (fun i ↦ X i j) ⬝ᵥ (gramLeftRes X z *ᵥ fun i ↦ X i j)) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
      dotProduct, mulVec, Pi.star_apply]
  rw [hlhs, show ((1 : Matrix (Fin p) (Fin p) ℂ) + z • gramRightRes X z) j j =
    1 + z * gramRightRes X z j j by simp, gramLeftRes_def] at hid
  rw [gramLeftRes_def]
  exact woodbury_diag_helper (isHermitian_sampleGramLeft _) hz (fun i ↦ X i j)
    (sampleGramLeft_eq_zeroColMat_add X j) hid

/-- Deterministic leave-one-row-out Woodbury identity for the `(i, i)` diagonal entry of
`gramLeftRes X z` whenever `z.im ≠ 0`. -/
theorem gramLeftRes_apply_self_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z.im ≠ 0) (i : Fin n) :
    gramLeftRes X z i i =
      -(z * (1 + ((n : ℝ)⁻¹ : ℂ) *
        (star (fun k ↦ star (X i k)) ⬝ᵥ
          (gramRightRes (Matrix.of fun l k ↦ if l = i then 0 else X l k) z *ᵥ
            fun k ↦ star (X i k)))))⁻¹ := by
  have hzcut := TauCeti.mem_extNonnegReals_of_im_ne_zero hz
  have hid := congrFun (congrFun (sampleGramLeft_mul_gramLeftRes X hzcut) i) i
  rw [sampleGramLeft_def, Matrix.smul_mul, Matrix.mul_assoc,
    conjTranspose_mul_gramLeftRes_eq X hzcut] at hid
  have hlhs : (((n : ℝ)⁻¹ : ℂ) • (X * (gramRightRes X z * Xᴴ))) i i =
      ((n : ℝ)⁻¹ : ℂ) *
        (star (fun k ↦ star (X i k)) ⬝ᵥ (gramRightRes X z *ᵥ fun k ↦ star (X i k))) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
      dotProduct, mulVec, Pi.star_apply, star_star]
  rw [hlhs, show ((1 : Matrix (Fin n) (Fin n) ℂ) + z • gramLeftRes X z) i i =
    1 + z * gramLeftRes X z i i by simp, gramRightRes_def] at hid
  rw [gramRightRes_def]
  exact woodbury_diag_helper (isHermitian_sampleGramRight _) hz (fun k ↦ star (X i k))
    (sampleGramRight_eq_zeroRowMat_add X i) hid

end WoodburyDiagonal

end Matrix

/-! ### Row-level McDiarmid sub-Gaussian concentration and Efron--Stein variance bounds -/

namespace ProbabilityTheory

section RowMcDiarmid

open scoped Matrix.Norms.L2Operator

private def vpRows {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (Y : Fin n → Fin p → ℝ) :
    Matrix (Fin n) (Fin p) ℂ :=
  Matrix.varianceProfileMul γ ((Matrix.of Y).map Complex.ofReal)

private lemma vpRows_eq {n p : ℕ} (γ Z : Matrix (Fin n) (Fin p) ℝ) :
    vpRows γ (fun i j ↦ Z i j) = Matrix.varianceProfileMul γ (Z.map Complex.ofReal) := by
  ext i j; simp [vpRows]

private lemma aemeasurable_vpEntry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {Z : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hZ : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P) (i : Fin n) (j : Fin p) :
    AEMeasurable (fun ω ↦ Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal) i j) P := by
  simp only [Matrix.varianceProfileMul_apply, Matrix.map_apply]
  exact aemeasurable_const.fun_mul (Complex.continuous_ofReal.measurable.comp_aemeasurable (hZ i j))

/-- Each entry of `gramRightRes` of a variance-modulated `a.e.`-measurable matrix is integrable on
any finite measure space across `TauCeti.extNonnegReals`. -/
theorem integrable_gramRightRes_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} (hZ : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (a b : Fin p) :
    Integrable
      (fun ω ↦ Matrix.gramRightRes (Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)) z a b)
      P :=
  Integrable.of_bound (aemeasurable_gramRightRes_apply (aemeasurable_vpEntry γ hZ) z a b
    |>.aestronglyMeasurable) (Complex.nonnegDist z)⁻¹
    (ae_of_all _ fun _ ↦ Matrix.norm_gramRightRes_apply_le _ hz a b)

/-- Each entry of `gramLeftRes` of a variance-modulated `a.e.`-measurable matrix is integrable on
any finite measure space across `TauCeti.extNonnegReals`. -/
theorem integrable_gramLeftRes_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} (hZ : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (a b : Fin n) :
    Integrable
      (fun ω ↦ Matrix.gramLeftRes (Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)) z a b)
      P :=
  Integrable.of_bound (aemeasurable_gramLeftRes_apply (aemeasurable_vpEntry γ hZ) z a b
    |>.aestronglyMeasurable) (Complex.nonnegDist z)⁻¹
    (ae_of_all _ fun _ ↦ Matrix.norm_gramLeftRes_apply_le _ hz a b)

/-- Each entry `hlnDiagResolventEntry` of a variance-modulated `a.e.`-measurable matrix is
integrable on any finite measure space for `0 < z.im`. -/
theorem integrable_hlnDiagResolventEntry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} (hZ : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    {z : ℂ} (hz : 0 < z.im) (j : Fin p) :
    Integrable
      (fun ω ↦ hlnDiagResolventEntry γ
        (Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)) z j) P :=
  Integrable.of_bound (aemeasurable_hlnDiagResolventEntry γ (aemeasurable_vpEntry γ hZ) z j
    |>.aestronglyMeasurable) z.im⁻¹
    (ae_of_all _ fun _ ↦ norm_hlnDiagResolventEntry_le γ _ hz j)

/-- Weighted trace `(gramRightRes (X ω) z * U).trace` is integrable on any finite measure space
across `TauCeti.extNonnegReals`. -/
theorem integrable_trace_gramRightRes_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} (hZ : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    (U : Matrix (Fin p) (Fin p) ℂ) {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    Integrable
      (fun ω ↦ (Matrix.gramRightRes
        (Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)) z * U).trace) P := by
  simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
    (integrable_gramRightRes_apply γ hZ hz j k).mul_const (U k j)

/-- Weighted trace `(hlnDiagResolvent γ (X ω) z * U).trace` is integrable on any finite measure
space for `0 < z.im`. -/
theorem integrable_trace_hlnDiagResolvent_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} (hZ : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    (U : Matrix (Fin p) (Fin p) ℂ) {z : ℂ} (hz : 0 < z.im) :
    Integrable
      (fun ω ↦ (hlnDiagResolvent γ
        (Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)) z * U).trace) P := by
  simp_rw [hlnDiagResolvent_def, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    (integrable_hlnDiagResolventEntry γ hZ hz j).mul_const (U j j)

private lemma rank_sampleGramRight_vpRows_sub_le_two {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (i₀ : Fin n) (Y Y' : Fin n → Fin p → ℝ) (hYY' : ∀ l, l ≠ i₀ → Y l = Y' l) :
    (Matrix.sampleGramRight (vpRows γ Y) - Matrix.sampleGramRight (vpRows γ Y')).rank ≤ 2 := by
  set X := vpRows γ Y; set X' := vpRows γ Y'
  let M₁ := ((n : ℝ)⁻¹ : ℂ) • Matrix.vecMulVec (fun a ↦ star (X i₀ a)) (fun b ↦ X i₀ b)
  let M₂ := ((n : ℝ)⁻¹ : ℂ) • Matrix.vecMulVec (fun a ↦ star (X' i₀ a)) (fun b ↦ X' i₀ b)
  have hdiff : Matrix.sampleGramRight X - Matrix.sampleGramRight X' = M₁ + (-M₂) := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.sampleGramRight_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply, M₁, M₂, Matrix.add_apply, Matrix.neg_apply,
      Matrix.vecMulVec_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase (a := i₀)
      (f := fun l ↦ star (X' l a) * X' l b) _ (Finset.mem_univ i₀)]
    have hrest : (∑ l ∈ Finset.univ.erase i₀, star (X l a) * X l b) =
        ∑ l ∈ Finset.univ.erase i₀, star (X' l a) * X' l b :=
      Finset.sum_congr rfl fun l hl ↦ by simp [X, X', vpRows, hYY' l (Finset.ne_of_mem_erase hl)]
    rw [hrest]; ring
  rw [hdiff]
  exact (Matrix.rank_add_le M₁ (-M₂)).trans <| by
    rw [Matrix.rank_neg]
    exact Nat.add_le_add (Matrix.rank_smul_vecMulVec_le_one _ _ _)
      (Matrix.rank_smul_vecMulVec_le_one _ _ _)

private lemma rank_sampleGramLeft_vpRows_sub_le_two {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (i₀ : Fin n) (Y Y' : Fin n → Fin p → ℝ) (hYY' : ∀ l, l ≠ i₀ → Y l = Y' l) :
    (Matrix.sampleGramLeft (vpRows γ Y) - Matrix.sampleGramLeft (vpRows γ Y')).rank ≤ 2 :=
  Matrix.rank_le_two_of_eq_zero_of_ne _ i₀ fun a b ha hb ↦ by
    simp only [Matrix.sub_apply, Matrix.sampleGramLeft_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply, vpRows, Matrix.varianceProfileMul_apply,
      Matrix.map_apply, Matrix.of_apply, hYY' a ha, hYY' b hb, sub_self]

private lemma l2_opNorm_diagonal_sq_le {m : ℕ} (w : Fin m → ℝ) {γMax : ℝ}
    (hw : ∀ k, |w k| ≤ γMax) :
    ‖Matrix.diagonal (fun k ↦ (((w k) ^ 2 : ℝ) : ℂ))‖ ≤ γMax ^ 2 := by
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg γMax)).mpr fun k ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hw k) 2

private lemma norm_trace_mul_inv_sub_le_of_rank {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) {K : ℝ}
    (hM : ‖M‖ ≤ K) {S₁ S₂ : Matrix (Fin m) (Fin m) ℂ} (hS₁ : S₁.IsHermitian)
    (hS₂ : S₂.IsHermitian) {r : ℕ} (hr : (S₁ - S₂).rank ≤ r) {z : ℂ} (hz : 0 < z.im) :
    ‖(M * (S₁ - z • 1)⁻¹).trace - (M * (S₂ - z • 1)⁻¹).trace‖ ≤ (r : ℝ) * K / z.im := by
  have htr := Matrix.norm_trace_mul_inv_sub_smul_one_sub_le M hS₁ hS₂ hz.ne'
  rw [Matrix.l2_opNorm_toEuclideanCLM, abs_of_pos hz] at htr
  exact htr.trans ((mul_le_mul (Nat.cast_le.mpr hr) (div_le_div_of_nonneg_right hM hz.le)
    (by positivity) (Nat.cast_nonneg r)).trans_eq (by ring))

private lemma norm_neg_inv_sub_neg_inv_le {W₁ W₂ : ℂ} {y : ℝ} (hy : 0 < y)
    (h₁ : y ≤ W₁.im) (h₂ : y ≤ W₂.im) :
    ‖(-W₁⁻¹) - (-W₂⁻¹)‖ ≤ ‖W₁ - W₂‖ / y ^ 2 := by
  have hn₁ := h₁.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hn₂ := h₂.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hne₁ : W₁ ≠ 0 := norm_pos_iff.mp (hy.trans_le hn₁)
  have hne₂ : W₂ ≠ 0 := norm_pos_iff.mp (hy.trans_le hn₂)
  rw [show (-W₁⁻¹) - (-W₂⁻¹) = (W₁ - W₂) / (W₁ * W₂) by field_simp [hne₁, hne₂]; ring,
    norm_div, norm_mul]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hy)
    (by rw [sq]; exact mul_le_mul hn₁ hn₂ hy.le (hy.le.trans hn₁))

private lemma measurable_res_of_gram {m : ℕ} {α : Type*} [MeasurableSpace α]
    {S : α → Matrix (Fin m) (Fin m) ℂ} (hS : Measurable S) (z : ℂ) :
    Measurable (fun x ↦ (S x - z • 1)⁻¹) :=
  (by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    have heq : (fun A : Matrix (Fin m) (Fin m) ℂ ↦ A⁻¹ i j) = fun A ↦ A.det⁻¹ * A.adjugate i j :=
      funext fun A ↦ by simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [heq]; exact (continuous_id.matrix_det.measurable.inv).mul
      (Matrix.measurable_apply.comp continuous_id.matrix_adjugate.measurable) :
    Measurable fun A : Matrix (Fin m) (Fin m) ℂ ↦ A⁻¹).comp <|
    Measurable.of_eval_matrix _ fun _ _ ↦ by
      simp only [Matrix.sub_apply]; exact (Matrix.measurable_apply.comp hS).sub measurable_const

private lemma measurable_vpRows_entry {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n)
    (j : Fin p) : Measurable (fun Y : Fin n → Fin p → ℝ ↦ vpRows γ Y i j) := by
  rw [show (fun Y : Fin n → Fin p → ℝ ↦ vpRows γ Y i j) = fun Y ↦ (γ i j : ℂ) * (Y i j : ℂ)
    from funext fun Y ↦ by simp [vpRows]]
  exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp
    ((measurable_pi_apply j).comp (measurable_pi_apply i)))

private lemma measurable_sampleGramRight_vpRows {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦ Matrix.sampleGramRight (vpRows γ Y)) := by
  refine Measurable.of_eval_matrix _ fun a b ↦ ?_
  simp only [Matrix.sampleGramRight_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
    (continuous_star.measurable.comp (measurable_vpRows_entry γ l a)).mul
      (measurable_vpRows_entry γ l b))

private lemma measurable_sampleGramLeft_vpRows {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦ Matrix.sampleGramLeft (vpRows γ Y)) := by
  refine Measurable.of_eval_matrix _ fun a b ↦ ?_
  simp only [Matrix.sampleGramLeft_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    (measurable_vpRows_entry γ a k).mul
      (continuous_star.measurable.comp (measurable_vpRows_entry γ b k)))

private lemma iIndepFun_rows_of_iIndepFun_entries {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ} {Z : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hZ_meas : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    (hZ_indep : iIndepFun (fun ij : Fin n × Fin p ↦ fun ω ↦ Z ω ij.1 ij.2) P) :
    iIndepFun (fun (i : Fin n) ω (j : Fin p) ↦ Z ω i j) P := by
  let S : Fin n → Finset (Fin n × Fin p) := fun i ↦
    Finset.univ.map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hdisj : Pairwise (Disjoint on S) := fun i₁ i₂ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂; simp only [S, Finset.mem_map, Finset.mem_univ, true_and] at hx₁ hx₂
    rcases hx₁ with ⟨_, rfl⟩; rcases hx₂ with ⟨_, h⟩; exact hne (Prod.mk.inj h).1.symm
  let g : (i : Fin n) → ((k : S i) → ℝ) → (Fin p → ℝ) :=
    fun i u j ↦ u ⟨(i, j), Finset.mem_map.2 ⟨j, Finset.mem_univ j, rfl⟩⟩
  simpa [g, Function.comp_def] using
    (hZ_indep.finsets_comp (fun ij ↦ hZ_meas ij.1 ij.2) S hdisj).comp g fun _ ↦
      measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

private lemma norm_sub_sq_eq_re_add_im {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : Ω → ℂ} (hm : Integrable m P) (ω : Ω) :
    ‖m ω - ∫ ω', m ω' ∂P‖ ^ 2 =
      ((m ω).re - ∫ ω', (m ω').re ∂P) ^ 2 + ((m ω).im - ∫ ω', (m ω').im ∂P) ^ 2 := by
  rw [show (∫ ω', (m ω').re ∂P) = (∫ ω', m ω' ∂P).re by
      simpa using Complex.reCLM.integral_comp_comm hm,
    show (∫ ω', (m ω').im ∂P) = (∫ ω', m ω' ∂P).im by
      simpa using Complex.imCLM.integral_comp_comm hm,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sq, sq]

private lemma measureReal_norm_sub_mean_ge_le_of_row_bd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} (hn : 0 < n)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hZ_meas : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    (hZ_indep : iIndepFun (fun ij : Fin n × Fin p ↦ fun ω ↦ Z ω ij.1 ij.2) P)
    {g : (Fin n → Fin p → ℝ) → ℂ} (hg_meas : Measurable g)
    (hg_int : Integrable (fun ω ↦ g (fun i j ↦ Z ω i j)) P) {c : ℝ} (hc : 0 < c)
    (hbd : ∀ (i₀ : Fin n) (Y Y' : Fin n → Fin p → ℝ),
      (∀ l, l ≠ i₀ → Y l = Y' l) → ‖g Y - g Y'‖ ≤ c) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ‖g (fun i j ↦ Z ω i j) - ∫ ω', g (fun i j ↦ Z ω' i j) ∂P‖} ≤
      4 * Real.exp (-ε ^ 2 / ((n : ℝ) * c ^ 2)) := by
  let m : Ω → ℂ := fun ω ↦ g (fun i j ↦ Z ω i j)
  let δ : ℝ := ε / Real.sqrt 2
  have hδ : 0 ≤ δ := div_nonneg hε (Real.sqrt_nonneg 2)
  have hrows_indep := iIndepFun_rows_of_iIndepFun_entries hZ_meas hZ_indep
  have hrows_meas (i : Fin n) : AEMeasurable (fun ω (j : Fin p) ↦ Z ω i j) P :=
    aemeasurable_pi_iff.2 fun j ↦ hZ_meas i j
  have hsub_L (L : ℂ → ℝ) (hL_meas : Measurable L) (hL_lip : ∀ u v : ℂ, |L u - L v| ≤ ‖u - v‖) :
      P.real {ω | δ ≤ |L (m ω) - ∫ ω', L (m ω') ∂P|} ≤
        2 * Real.exp (-ε ^ 2 / ((n : ℝ) * c ^ 2)) := by
    have htail := hrows_indep.measureReal_abs_sub_integral_ge_le_of_bounded_differences
      hrows_meas (hL_meas.comp hg_meas) (fun _ ↦ c)
      (fun i₀ Y Y' h ↦ (hL_lip _ _).trans (hbd i₀ Y Y' h)) hδ
    have hexp : -δ ^ 2 / (2 * ∑ _i : Fin n, (c / 2) ^ 2) = -ε ^ 2 / ((n : ℝ) * c ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
      rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [Nat.cast_ne_zero.mpr hn.ne', hc.ne']
    rwa [hexp] at htail
  have hincl : {ω | ε ≤ ‖m ω - ∫ ω', m ω' ∂P‖} ⊆
      {ω | δ ≤ |(m ω).re - ∫ ω', (m ω').re ∂P|} ∪
        {ω | δ ≤ |(m ω).im - ∫ ω', (m ω').im ∂P|} := by
    intro ω hω; rw [Set.mem_ofPred_eq] at hω
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]; by_contra! hlt
    have hsq (x : ℝ) (hx : |x| < δ) : x ^ 2 < δ ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq.2 (by rwa [abs_abs, abs_of_nonneg hδ])
    have hδ_sq : δ ^ 2 + δ ^ 2 = ε ^ 2 := by
      dsimp only [δ]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    linarith [hsq _ hlt.1, hsq _ hlt.2, norm_sub_sq_eq_re_add_im hg_int ω,
      sq_le_sq' (by linarith) hω]
  exact ((measureReal_mono hincl).trans (measureReal_union_le _ _)).trans (by
    linarith [hsub_L Complex.re Complex.continuous_re.measurable
        fun u v ↦ Complex.sub_re u v ▸ Complex.abs_re_le_norm _,
      hsub_L Complex.im Complex.continuous_im.measurable
        fun u v ↦ Complex.sub_im u v ▸ Complex.abs_im_le_norm _])

private lemma integral_norm_sub_mean_sq_le_of_row_bd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} {Z : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hZ_meas : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    (hZ_indep : iIndepFun (fun ij : Fin n × Fin p ↦ fun ω ↦ Z ω ij.1 ij.2) P)
    {g : (Fin n → Fin p → ℝ) → ℂ} (hg_meas : Measurable g)
    (hg_lp : MemLp (fun ω ↦ g (fun i j ↦ Z ω i j)) 2 P) {c : ℝ}
    (hbd : ∀ (i₀ : Fin n) (Y Y' : Fin n → Fin p → ℝ),
      (∀ l, l ≠ i₀ → Y l = Y' l) → ‖g Y - g Y'‖ ≤ c) :
    ∫ ω, ‖g (fun i j ↦ Z ω i j) - ∫ ω', g (fun i j ↦ Z ω' i j) ∂P‖ ^ 2 ∂P ≤
      (n : ℝ) * c ^ 2 / 2 := by
  let m : Ω → ℂ := fun ω ↦ g (fun i j ↦ Z ω i j)
  have hrows_indep := iIndepFun_rows_of_iIndepFun_entries hZ_meas hZ_indep
  have hrows_meas (i : Fin n) : AEMeasurable (fun ω (j : Fin p) ↦ Z ω i j) P :=
    aemeasurable_pi_iff.2 fun j ↦ hZ_meas i j
  have hre_lp : MemLp (fun ω ↦ (m ω).re) 2 P := Complex.reCLM.comp_memLp' hg_lp
  have him_lp : MemLp (fun ω ↦ (m ω).im) 2 P := Complex.imCLM.comp_memLp' hg_lp
  have hre_var := hrows_indep.variance_le_of_bounded_differences hrows_meas
    (Complex.continuous_re.measurable.comp hg_meas) (fun _ ↦ c)
    (fun i₀ Y Y' h ↦ (Complex.sub_re _ _ ▸ Complex.abs_re_le_norm _).trans (hbd i₀ Y Y' h))
  have him_var := hrows_indep.variance_le_of_bounded_differences hrows_meas
    (Complex.continuous_im.measurable.comp hg_meas) (fun _ ↦ c)
    (fun i₀ Y Y' h ↦ (Complex.sub_im _ _ ▸ Complex.abs_im_le_norm _).trans (hbd i₀ Y Y' h))
  rw [show (fun ω ↦ (Complex.re ∘ g) fun i j ↦ Z ω i j) = fun ω ↦ (m ω).re from rfl,
    variance_eq_integral hre_lp.aemeasurable] at hre_var
  rw [show (fun ω ↦ (Complex.im ∘ g) fun i j ↦ Z ω i j) = fun ω ↦ (m ω).im from rfl,
    variance_eq_integral him_lp.aemeasurable] at him_var
  have hsub_sq {f : Ω → ℝ} (hf : MemLp f 2 P) :
      Integrable (fun ω ↦ (f ω - ∫ ω', f ω' ∂P) ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (hf.sub (memLp_const _)).aestronglyMeasurable).1
        (hf.sub (memLp_const _))
  have hm_int : Integrable m P := hg_lp.integrable one_le_two
  change ∫ ω, ‖m ω - ∫ ω', m ω' ∂P‖ ^ 2 ∂P ≤ _
  simp_rw [norm_sub_sq_eq_re_add_im hm_int]
  rw [integral_add (hsub_sq hre_lp) (hsub_sq him_lp)]
  refine (add_le_add hre_var him_var).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Sub-Gaussian McDiarmid tail bound for `p⁻¹ Tr[Q_p(z) U]`**: under independent entries of `Z`,
`0 < p`, `0 < n`, `0 < z.im`, `‖U‖ ≤ K`, and `0 ≤ ε`, the normalized weighted trace of
`gramRightRes` concentrates exponentially around its expectation. -/
theorem measureReal_norm_trace_gramRightRes_sub_mean_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} (hp : 0 < p) (hn : 0 < n)
    (γ : Matrix (Fin n) (Fin p) ℝ) {Z : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hZ_meas : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    (hZ_indep : iIndepFun (fun ij : Fin n × Fin p ↦ fun ω ↦ Z ω ij.1 ij.2) P)
    {U : Matrix (Fin p) (Fin p) ℂ} {K : ℝ} (hU : ‖U‖ ≤ K)
    {z : ℂ} (hz : 0 < z.im) {ε : ℝ} (hε : 0 ≤ ε) :
    let X : Ω → Matrix (Fin n) (Fin p) ℂ :=
      fun ω ↦ Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)
    P.real {ω | ε ≤ ‖(p : ℂ)⁻¹ * (Matrix.gramRightRes (X ω) z * U).trace -
        ∫ ω', (p : ℂ)⁻¹ * (Matrix.gramRightRes (X ω') z * U).trace ∂P‖} ≤
      4 * Real.exp (-(ε ^ 2 * (p : ℝ) ^ 2 * z.im ^ 2) / (4 * (n : ℝ) * (K + 1) ^ 2)) := by
  intro X
  have hzcut := TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne'
  have hK0 : 0 ≤ K := (norm_nonneg U).trans hU
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let g : (Fin n → Fin p → ℝ) → ℂ :=
    fun Y ↦ (p : ℂ)⁻¹ * (Matrix.gramRightRes (vpRows γ Y) z * U).trace
  have hg_meas : Measurable g := by
    have hm_tr : Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ (M * U).trace) := by
      rw [show (fun M : Matrix (Fin p) (Fin p) ℂ ↦ (M * U).trace) =
          fun M ↦ ∑ j : Fin p, ∑ k : Fin p, M j k * U k j from
        funext fun M ↦ by simp [Matrix.trace, Matrix.mul_apply]]
      exact Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦
        Matrix.measurable_apply.mul measurable_const
    exact measurable_const.mul (hm_tr.comp (by
      simpa only [Matrix.gramRightRes_def] using
        measurable_res_of_gram (measurable_sampleGramRight_vpRows γ) z))
  have hg_int : Integrable (fun ω ↦ g (fun i j ↦ Z ω i j)) P := by
    rw [show (fun ω ↦ g (fun i j ↦ Z ω i j)) =
        fun ω ↦ (p : ℂ)⁻¹ * (Matrix.gramRightRes (X ω) z * U).trace from
      funext fun ω ↦ by simp [g, X, vpRows_eq]]
    exact (integrable_trace_gramRightRes_mul γ hZ_meas U hzcut).const_mul _
  let c : ℝ := 2 * (K + 1) / ((p : ℝ) * z.im)
  have hbd (i₀ : Fin n) (Y Y' : Fin n → Fin p → ℝ) (hYY' : ∀ l, l ≠ i₀ → Y l = Y' l) :
      ‖g Y - g Y'‖ ≤ c := by
    dsimp only [g]
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast,
      Matrix.trace_mul_comm (Matrix.gramRightRes _ z) U,
      Matrix.trace_mul_comm (Matrix.gramRightRes _ z) U]
    have htr := norm_trace_mul_inv_sub_le_of_rank U (hU.trans (le_add_of_nonneg_right zero_le_one))
      (Matrix.isHermitian_sampleGramRight _) (Matrix.isHermitian_sampleGramRight _)
      (rank_sampleGramRight_vpRows_sub_le_two γ i₀ Y Y' hYY') hz
    rw [← Matrix.gramRightRes_def, ← Matrix.gramRightRes_def] at htr
    exact (mul_le_mul_of_nonneg_left htr (by positivity)).trans_eq
      (by dsimp [c]; field_simp [hp_pos.ne', hz.ne'])
  have hmain := measureReal_norm_sub_mean_ge_le_of_row_bd hn hZ_meas hZ_indep hg_meas hg_int
    (by dsimp [c]; positivity) hbd hε
  have hexp : -ε ^ 2 / ((n : ℝ) * c ^ 2) =
      -(ε ^ 2 * (p : ℝ) ^ 2 * z.im ^ 2) / (4 * (n : ℝ) * (K + 1) ^ 2) := by
    dsimp [c]; have hK1 : K + 1 ≠ 0 := by linarith
    field_simp [Nat.cast_ne_zero.mpr hn.ne', hp_pos.ne', hz.ne', hK1]; ring
  rw [hexp] at hmain; simpa only [g, X, vpRows_eq] using hmain

/-- **Sub-Gaussian McDiarmid tail bound for `p⁻¹ Tr[R_p(z) U]`**: under independent entries of `Z`,
`0 < p`, `0 < n`, `0 < z.im`, `∀ i j, |γ i j| ≤ γMax`, `‖U‖ ≤ K`, and `0 ≤ ε`, the normalized
weighted trace of `hlnDiagResolvent` concentrates exponentially around its expectation. -/
theorem measureReal_norm_trace_hlnDiagResolvent_sub_mean_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} (hp : 0 < p) (hn : 0 < n)
    {γ : Matrix (Fin n) (Fin p) ℝ} {γMax : ℝ} (hγ : ∀ i j, |γ i j| ≤ γMax)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hZ_meas : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    (hZ_indep : iIndepFun (fun ij : Fin n × Fin p ↦ fun ω ↦ Z ω ij.1 ij.2) P)
    {U : Matrix (Fin p) (Fin p) ℂ} {K : ℝ} (hU : ‖U‖ ≤ K)
    {z : ℂ} (hz : 0 < z.im) {ε : ℝ} (hε : 0 ≤ ε) :
    let X : Ω → Matrix (Fin n) (Fin p) ℂ :=
      fun ω ↦ Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)
    P.real {ω | ε ≤ ‖(p : ℂ)⁻¹ * (hlnDiagResolvent γ (X ω) z * U).trace -
        ∫ ω', (p : ℂ)⁻¹ * (hlnDiagResolvent γ (X ω') z * U).trace ∂P‖} ≤
      4 * Real.exp
        (-(ε ^ 2 * (n : ℝ) * z.im ^ 6) /
          (4 * (K + 1) ^ 2 * ‖z‖ ^ 2 * (γMax ^ 2 + 1) ^ 2)) := by
  intro X
  have hK0 : 0 ≤ K := (norm_nonneg U).trans hU
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hznorm_pos : 0 < ‖z‖ := hz.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm z))
  let g : (Fin n → Fin p → ℝ) → ℂ :=
    fun Y ↦ (p : ℂ)⁻¹ * (hlnDiagResolvent γ (vpRows γ Y) z * U).trace
  have hg_meas : Measurable g := by
    have heq : g = fun Y ↦ (p : ℂ)⁻¹ * ∑ j : Fin p,
        (-(z * (1 + ((n : ℝ)⁻¹ : ℂ) * ∑ i : Fin n,
          (((γ i j) ^ 2 : ℝ) : ℂ) * Matrix.gramLeftRes (vpRows γ Y) z i i))⁻¹) * U j j := by
      ext Y
      simp only [g, hlnDiagResolvent_def, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [hlnDiagResolventEntry_def, Matrix.trace_colVarDiag_mul]
    rw [heq]
    have hL : Measurable (fun Y ↦ Matrix.gramLeftRes (vpRows γ Y) z) := by
      simpa only [Matrix.gramLeftRes_def] using
        measurable_res_of_gram (measurable_sampleGramLeft_vpRows γ) z
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      (((measurable_const.mul (measurable_const.add (measurable_const.mul
        (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
          (Matrix.measurable_apply.comp hL))))).inv).neg).mul measurable_const)
  have hg_int : Integrable (fun ω ↦ g (fun i j ↦ Z ω i j)) P := by
    rw [show (fun ω ↦ g (fun i j ↦ Z ω i j)) =
        fun ω ↦ (p : ℂ)⁻¹ * (hlnDiagResolvent γ (X ω) z * U).trace from
      funext fun ω ↦ by simp [g, X, vpRows_eq]]
    exact (integrable_trace_hlnDiagResolvent_mul γ hZ_meas U hz).const_mul _
  let c : ℝ := 2 * (K + 1) * ‖z‖ * (γMax ^ 2 + 1) / ((n : ℝ) * z.im ^ 3)
  have hbd (i₀ : Fin n) (Y Y' : Fin n → Fin p → ℝ) (hYY' : ∀ l, l ≠ i₀ → Y l = Y' l) :
      ‖g Y - g Y'‖ ≤ c := by
    have hentry (j : Fin p) :
        ‖hlnDiagResolventEntry γ (vpRows γ Y) z j -
          hlnDiagResolventEntry γ (vpRows γ Y') z j‖ ≤
          2 * ‖z‖ * (γMax ^ 2 + 1) / ((n : ℝ) * z.im ^ 3) := by
      rw [hlnDiagResolventEntry_eq_neg_inv_hlnDenom, hlnDiagResolventEntry_eq_neg_inv_hlnDenom]
      have hinv := norm_neg_inv_sub_neg_inv_le hz
        (z_im_le_im_hlnDenom γ (vpRows γ Y) hz j) (z_im_le_im_hlnDenom γ (vpRows γ Y') hz j)
      have hsub : hlnDenom γ (vpRows γ Y) z j - hlnDenom γ (vpRows γ Y') z j =
          z * (((n : ℝ)⁻¹ : ℂ) *
            ((Matrix.colVarDiag n p γ j * Matrix.gramLeftRes (vpRows γ Y) z).trace -
              (Matrix.colVarDiag n p γ j * Matrix.gramLeftRes (vpRows γ Y') z).trace)) := by
        rw [hlnDenom_def, hlnDenom_def]; ring
      have htr := norm_trace_mul_inv_sub_le_of_rank (Matrix.colVarDiag n p γ j)
        ((Matrix.colVarDiag_def n p γ j ▸ l2_opNorm_diagonal_sq_le (fun i ↦ γ i j)
          fun i ↦ hγ i j).trans (le_add_of_nonneg_right zero_le_one))
        (Matrix.isHermitian_sampleGramLeft _) (Matrix.isHermitian_sampleGramLeft _)
        (rank_sampleGramLeft_vpRows_sub_le_two γ i₀ Y Y' hYY') hz
      rw [← Matrix.gramLeftRes_def, ← Matrix.gramLeftRes_def, Nat.cast_ofNat] at htr
      have hden_diff : ‖hlnDenom γ (vpRows γ Y) z j - hlnDenom γ (vpRows γ Y') z j‖ ≤
          2 * ‖z‖ * (γMax ^ 2 + 1) / ((n : ℝ) * z.im) := by
        rw [hsub, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr (by positivity))
          (norm_nonneg z)).trans_eq (by field_simp [hn_pos.ne', hz.ne'])
      exact (hinv.trans (div_le_div_of_nonneg_right hden_diff (sq_nonneg _))).trans_eq
        (by field_simp [hn_pos.ne', hz.ne'])
    have hsum_eq : g Y - g Y' = (p : ℂ)⁻¹ * ∑ j : Fin p,
        (hlnDiagResolventEntry γ (vpRows γ Y) z j -
          hlnDiagResolventEntry γ (vpRows γ Y') z j) * U j j := by
      simp only [g, hlnDiagResolvent_def, Matrix.trace, Matrix.diagonal_mul, Matrix.diag_apply,
        ← mul_sub, ← Finset.sum_sub_distrib, sub_mul]
    rw [hsum_eq, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ j : Fin p, (hlnDiagResolventEntry γ (vpRows γ Y) z j -
          hlnDiagResolventEntry γ (vpRows γ Y') z j) * U j j‖ ≤
        (p : ℝ) * ((2 * ‖z‖ * (γMax ^ 2 + 1) / ((n : ℝ) * z.im ^ 3)) * (K + 1)) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [norm_mul]
      exact mul_le_mul (hentry j) ((Matrix.norm_apply_le_l2_opNorm U j j).trans
        (hU.trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (by dsimp [c]; field_simp [hp_pos.ne', hn_pos.ne', hz.ne'])
  have hmain := measureReal_norm_sub_mean_ge_le_of_row_bd hn hZ_meas hZ_indep hg_meas hg_int
    (by dsimp [c]; positivity) hbd hε
  have hexp : -ε ^ 2 / ((n : ℝ) * c ^ 2) =
      -(ε ^ 2 * (n : ℝ) * z.im ^ 6) / (4 * (K + 1) ^ 2 * ‖z‖ ^ 2 * (γMax ^ 2 + 1) ^ 2) := by
    dsimp [c]; have hK1 : K + 1 ≠ 0 := by linarith
    have hγ1 : γMax ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hn_pos.ne', hz.ne', hznorm_pos.ne', hK1, hγ1]; ring
  rw [hexp] at hmain; simpa only [g, X, vpRows_eq] using hmain

private lemma integral_norm_trace_varDiag_sub_mean_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p m : ℕ} (hn : 0 < n)
    (γ : Matrix (Fin n) (Fin p) ℝ) (γMax : ℝ) {Z : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hZ_meas : ∀ i k, AEMeasurable (fun ω ↦ Z ω i k) P)
    (hZ_indep : iIndepFun (fun ik : Fin n × Fin p ↦ fun ω ↦ Z ω ik.1 ik.2) P)
    {z : ℂ} (hz : 0 < z.im) (D : Matrix (Fin m) (Fin m) ℂ) (hD_op : ‖D‖ ≤ γMax ^ 2)
    (R : Matrix (Fin n) (Fin p) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (hR_meas : Measurable (fun Y : Fin n → Fin p → ℝ ↦ R (vpRows γ Y)))
    (hR_bd : ∀ X, ‖R X‖ ≤ (Complex.nonnegDist z)⁻¹)
    (hR_diff : ∀ (i₀ : Fin n) (Y Y' : Fin n → Fin p → ℝ), (∀ l, l ≠ i₀ → Y l = Y' l) →
      ‖(D * R (vpRows γ Y)).trace - (D * R (vpRows γ Y')).trace‖ ≤ 2 * γMax ^ 2 / z.im) :
    ∫ ω, ‖(n : ℂ)⁻¹ * (D * R (Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal))).trace -
        ∫ ω', (n : ℂ)⁻¹ *
          (D * R (Matrix.varianceProfileMul γ ((Z ω').map Complex.ofReal))).trace ∂P‖ ^ 2 ∂P ≤
      2 * γMax ^ 4 / ((n : ℝ) * z.im ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let g : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦ (n : ℂ)⁻¹ * (D * R (vpRows γ Y)).trace
  have hm_tr : Measurable (fun M : Matrix (Fin m) (Fin m) ℂ ↦ (D * M).trace) := by
    rw [show (fun M : Matrix (Fin m) (Fin m) ℂ ↦ (D * M).trace) =
        fun M ↦ ∑ i : Fin m, ∑ k : Fin m, D i k * M k i from
      funext fun M ↦ by simp [Matrix.trace, Matrix.mul_apply]]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul Matrix.measurable_apply
  have hg_meas : Measurable g := measurable_const.mul (hm_tr.comp hR_meas)
  have hg_lp : MemLp (fun ω ↦ g (fun i k ↦ Z ω i k)) 2 P := by
    have hZ_all : AEMeasurable (fun ω (i : Fin n) (k : Fin p) ↦ Z ω i k) P :=
      aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun k ↦ hZ_meas i k
    refine MemLp.of_bound (hg_meas.comp_aemeasurable hZ_all).aestronglyMeasurable
      ((n : ℝ)⁻¹ * ((m : ℝ) * (γMax ^ 2 * (Complex.nonnegDist z)⁻¹)))
      (ae_of_all _ fun ω ↦ ?_)
    dsimp only [g]; rw [vpRows_eq, norm_mul, norm_inv, Complex.norm_natCast]
    have htr := (Matrix.norm_trace_le_card_mul_l2_opNorm
      (D * R (Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)))).trans
      (mul_le_mul_of_nonneg_left ((norm_mul_le D _).trans
        (mul_le_mul hD_op (hR_bd _) (norm_nonneg _) (sq_nonneg γMax))) (Nat.cast_nonneg _))
    simp only [Fintype.card_fin] at htr; exact mul_le_mul_of_nonneg_left htr (by positivity)
  let c : ℝ := 2 * γMax ^ 2 / ((n : ℝ) * z.im)
  have hbd (i₀ : Fin n) (Y Y' : Fin n → Fin p → ℝ) (hYY' : ∀ l, l ≠ i₀ → Y l = Y' l) :
      ‖g Y - g Y'‖ ≤ c := by
    dsimp only [g]; rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (hR_diff i₀ Y Y' hYY') (by positivity)).trans_eq
      (by dsimp [c]; field_simp [hn_pos.ne', hz.ne'])
  have hmain := integral_norm_sub_mean_sq_le_of_row_bd hZ_meas hZ_indep hg_meas hg_lp hbd
  have hrhs : (n : ℝ) * c ^ 2 / 2 = 2 * γMax ^ 4 / ((n : ℝ) * z.im ^ 2) := by
    dsimp [c]; field_simp [hn_pos.ne', hz.ne']
  rw [hrhs] at hmain; simpa only [g, vpRows_eq] using hmain

/-- **Efron--Stein `L²` variance bound for `n⁻¹ Tr[D̃_j Q̃_n(z)]`**: under independent entries of
`Z`, `0 < n`, `0 < z.im`, and `∀ i k, |γ i k| ≤ γMax`, the mean-square deviation of
`(n : ℂ)⁻¹ * (colVarDiag n p γ j * gramLeftRes (X ω) z).trace` is at most
`2 * γMax ^ 4 / ((n : ℝ) * z.im ^ 2)`. -/
theorem integral_norm_trace_colVarDiag_gramLeftRes_sub_mean_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} (hn : 0 < n)
    {γ : Matrix (Fin n) (Fin p) ℝ} {γMax : ℝ} (hγ : ∀ i k, |γ i k| ≤ γMax)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hZ_meas : ∀ i k, AEMeasurable (fun ω ↦ Z ω i k) P)
    (hZ_indep : iIndepFun (fun ik : Fin n × Fin p ↦ fun ω ↦ Z ω ik.1 ik.2) P)
    {z : ℂ} (hz : 0 < z.im) (j : Fin p) :
    let X : Ω → Matrix (Fin n) (Fin p) ℂ :=
      fun ω ↦ Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)
    ∫ ω, ‖(n : ℂ)⁻¹ * (Matrix.colVarDiag n p γ j * Matrix.gramLeftRes (X ω) z).trace -
        ∫ ω', (n : ℂ)⁻¹ * (Matrix.colVarDiag n p γ j * Matrix.gramLeftRes (X ω') z).trace ∂P‖ ^ 2
        ∂P ≤ 2 * γMax ^ 4 / ((n : ℝ) * z.im ^ 2) :=
  integral_norm_trace_varDiag_sub_mean_sq_le hn γ γMax hZ_meas hZ_indep hz
    (Matrix.colVarDiag n p γ j)
    (Matrix.colVarDiag_def n p γ j ▸ l2_opNorm_diagonal_sq_le (fun i ↦ γ i j) fun i ↦ hγ i j)
    (fun X ↦ Matrix.gramLeftRes X z)
    (by simpa only [Matrix.gramLeftRes_def] using
      measurable_res_of_gram (measurable_sampleGramLeft_vpRows γ) z)
    (fun X ↦ Matrix.l2_opNorm_gramLeftRes_le X (TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne'))
    fun i₀ Y Y' hYY' ↦ by
      have htr := norm_trace_mul_inv_sub_le_of_rank (Matrix.colVarDiag n p γ j)
        (Matrix.colVarDiag_def n p γ j ▸ l2_opNorm_diagonal_sq_le (fun i ↦ γ i j) fun i ↦ hγ i j)
        (Matrix.isHermitian_sampleGramLeft _) (Matrix.isHermitian_sampleGramLeft _)
        (rank_sampleGramLeft_vpRows_sub_le_two γ i₀ Y Y' hYY') hz
      simpa only [← Matrix.gramLeftRes_def, Nat.cast_ofNat] using htr

/-- **Efron--Stein `L²` variance bound for `n⁻¹ Tr[D_i Q_p(z)]`**: under independent entries of
`Z`, `0 < n`, `0 < z.im`, and `∀ l k, |γ l k| ≤ γMax`, the mean-square deviation of
`(n : ℂ)⁻¹ * (rowVarDiag n p γ i * gramRightRes (X ω) z).trace` is at most
`2 * γMax ^ 4 / ((n : ℝ) * z.im ^ 2)`. -/
theorem integral_norm_trace_rowVarDiag_gramRightRes_sub_mean_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} (hn : 0 < n)
    {γ : Matrix (Fin n) (Fin p) ℝ} {γMax : ℝ} (hγ : ∀ l k, |γ l k| ≤ γMax)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hZ_meas : ∀ l k, AEMeasurable (fun ω ↦ Z ω l k) P)
    (hZ_indep : iIndepFun (fun lk : Fin n × Fin p ↦ fun ω ↦ Z ω lk.1 lk.2) P)
    {z : ℂ} (hz : 0 < z.im) (i : Fin n) :
    let X : Ω → Matrix (Fin n) (Fin p) ℂ :=
      fun ω ↦ Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)
    ∫ ω, ‖(n : ℂ)⁻¹ * (Matrix.rowVarDiag n p γ i * Matrix.gramRightRes (X ω) z).trace -
        ∫ ω', (n : ℂ)⁻¹ * (Matrix.rowVarDiag n p γ i * Matrix.gramRightRes (X ω') z).trace ∂P‖ ^ 2
        ∂P ≤ 2 * γMax ^ 4 / ((n : ℝ) * z.im ^ 2) :=
  integral_norm_trace_varDiag_sub_mean_sq_le hn γ γMax hZ_meas hZ_indep hz
    (Matrix.rowVarDiag n p γ i)
    (Matrix.rowVarDiag_def n p γ i ▸ l2_opNorm_diagonal_sq_le (fun k ↦ γ i k) fun k ↦ hγ i k)
    (fun X ↦ Matrix.gramRightRes X z)
    (by simpa only [Matrix.gramRightRes_def] using
      measurable_res_of_gram (measurable_sampleGramRight_vpRows γ) z)
    (fun X ↦ Matrix.l2_opNorm_gramRightRes_le X (TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne'))
    fun i₀ Y Y' hYY' ↦ by
      have htr := norm_trace_mul_inv_sub_le_of_rank (Matrix.rowVarDiag n p γ i)
        (Matrix.rowVarDiag_def n p γ i ▸ l2_opNorm_diagonal_sq_le (fun k ↦ γ i k) fun k ↦ hγ i k)
        (Matrix.isHermitian_sampleGramRight _) (Matrix.isHermitian_sampleGramRight _)
        (rank_sampleGramRight_vpRows_sub_le_two γ i₀ Y Y' hYY') hz
      simpa only [← Matrix.gramRightRes_def, Nat.cast_ofNat] using htr

end RowMcDiarmid

end ProbabilityTheory
