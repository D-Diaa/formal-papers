module

public import PaperLib.Analysis.InnerProductSpace.EqualNormFrame
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import TauCeti.Analysis.InnerProductSpace.Frame

/-!
# Minimum-$\ell^2$-Norm Frame Coefficients

Minimum-$\ell^2$-norm coefficient maps `FiniteFrame.mofCoeffs` for finite frames in Hilbert spaces
over `𝕜` (`[RCLike 𝕜]`), reconstruction via `TauCeti.synthesisMap`, Pythagorean $\ell^2$-norm
optimality and uniqueness among all synthesizing coefficient sequences, tight and Parseval
specializations, and concrete sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `FiniteFrame.mofCoeffs`, `FiniteFrame.mofCoeffs_def`, `FiniteFrame.mofCoeffs_apply`,
  `FiniteFrame.mofCoeffs_eq_analysisMap_canonicalDual`
* `FiniteFrame.synthesisMap_mofCoeffs`,
  `FiniteFrame.norm_sq_synthesisMap_eq_norm_sq_mofCoeffs_add`,
  `FiniteFrame.norm_mofCoeffs_le`, `FiniteFrame.eq_mofCoeffs_of_norm_eq`
* `FiniteFrame.IsTight.mofCoeffs_eq`, `FiniteFrame.IsParseval.mofCoeffs_eq`
* `FiniteFrame.mofCoeffs_mercedesBenz_witness`, `FiniteFrame.redundantNonTightFrameFinTwo`,
  `FiniteFrame.mofCoeffs_nonTight_witness`
-/

public section
noncomputable section

open scoped InnerProductSpace InnerProduct

namespace FiniteFrame

section MinimumNorm

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] [Fintype ι]

variable (𝕜) in
/-- The canonical minimum-$\ell^2$-norm frame coefficient vector of `x : E` with respect to
`Φ : ι → E`, given by `i ↦ ⟪canonicalDual 𝕜 Φ i, x⟫_𝕜`. -/
@[expose] def mofCoeffs (Φ : ι → E) (x : E) : EuclideanSpace 𝕜 ι :=
  WithLp.toLp 2 fun i ↦ ⟪canonicalDual 𝕜 Φ i, x⟫_𝕜

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.mofCoeffs`. -/
theorem mofCoeffs_def (Φ : ι → E) (x : E) :
    mofCoeffs 𝕜 Φ x = WithLp.toLp 2 fun i ↦ ⟪canonicalDual 𝕜 Φ i, x⟫_𝕜 := rfl

@[simp, grind =]
theorem mofCoeffs_apply (Φ : ι → E) (x : E) (i : ι) :
    mofCoeffs 𝕜 Φ x i = ⟪canonicalDual 𝕜 Φ i, x⟫_𝕜 := rfl

/-- `mofCoeffs 𝕜 Φ x` coincides with the analysis map of the canonical dual frame. -/
theorem mofCoeffs_eq_analysisMap_canonicalDual (Φ : ι → E) (x : E) :
    mofCoeffs 𝕜 Φ x = TauCeti.analysisMap 𝕜 (canonicalDual 𝕜 Φ) x := by
  ext i
  rw [mofCoeffs_apply, TauCeti.analysisMap_apply]

/-- For any finite frame `Φ`, `mofCoeffs 𝕜 Φ x` synthesizes `x`. -/
theorem synthesisMap_mofCoeffs {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) (x : E) :
    TauCeti.synthesisMap 𝕜 Φ (mofCoeffs 𝕜 Φ x) = x := by
  rw [TauCeti.synthesisMap_apply]
  simp_rw [mofCoeffs_apply]
  exact hΦ.sum_canonicalDual_inner_smul x

private lemma inner_mofCoeffs_eq_zero_of_synthesisMap_eq_zero (Φ : ι → E) (x : E)
    {d : EuclideanSpace 𝕜 ι} (hd : TauCeti.synthesisMap 𝕜 Φ d = 0) :
    ⟪mofCoeffs 𝕜 Φ x, d⟫_𝕜 = 0 := by
  have hconj : ⟪d, mofCoeffs 𝕜 Φ x⟫_𝕜 = 0 := by
    rw [mofCoeffs_eq_analysisMap_canonicalDual, ← TauCeti.inner_synthesisMap_left]
    have hsyn : TauCeti.synthesisMap 𝕜 (canonicalDual 𝕜 Φ) d = 0 := by
      rw [TauCeti.synthesisMap_apply]
      have hmap : ∑ i, d i • canonicalDual 𝕜 Φ i =
          ((frameOp 𝕜 Φ).invSqrt ∘L (frameOp 𝕜 Φ).invSqrt)
            (TauCeti.synthesisMap 𝕜 Φ d) := by
        rw [TauCeti.synthesisMap_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, canonicalDual_apply]
      rw [hmap, hd, map_zero]
    rw [hsyn, inner_zero_left]
  rw [← inner_conj_symm, hconj, map_zero]

/-- Pythagorean identity for frame synthesis: every coefficient sequence `c` synthesizing `x`
satisfies `‖c‖ ^ 2 = ‖mofCoeffs 𝕜 Φ x‖ ^ 2 + ‖c - mofCoeffs 𝕜 Φ x‖ ^ 2`. -/
theorem norm_sq_synthesisMap_eq_norm_sq_mofCoeffs_add {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ)
    {x : E} {c : EuclideanSpace 𝕜 ι} (hc : TauCeti.synthesisMap 𝕜 Φ c = x) :
    ‖c‖ ^ 2 = ‖mofCoeffs 𝕜 Φ x‖ ^ 2 + ‖c - mofCoeffs 𝕜 Φ x‖ ^ 2 := by
  set m := mofCoeffs 𝕜 Φ x
  set d := c - m
  have hd_syn : TauCeti.synthesisMap 𝕜 Φ d = 0 := by
    change TauCeti.synthesisMap 𝕜 Φ (c - m) = 0
    rw [map_sub, hc, synthesisMap_mofCoeffs hΦ x, sub_self]
  have horth : ⟪m, d⟫_𝕜 = 0 :=
    inner_mofCoeffs_eq_zero_of_synthesisMap_eq_zero Φ x hd_syn
  have hadd : c = m + d := (add_sub_cancel m c).symm
  rw [hadd, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero m d horth]

/-- Minimum-$\ell^2$-norm optimality: `‖mofCoeffs 𝕜 Φ x‖ ≤ ‖c‖` for every `c` with
`TauCeti.synthesisMap 𝕜 Φ c = x`. -/
theorem norm_mofCoeffs_le {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) {x : E} {c : EuclideanSpace 𝕜 ι}
    (hc : TauCeti.synthesisMap 𝕜 Φ c = x) :
    ‖mofCoeffs 𝕜 Φ x‖ ≤ ‖c‖ := by
  have hpyth := norm_sq_synthesisMap_eq_norm_sq_mofCoeffs_add hΦ hc
  have hsq : ‖mofCoeffs 𝕜 Φ x‖ ^ 2 ≤ ‖c‖ ^ 2 := by
    linarith [sq_nonneg ‖c - mofCoeffs 𝕜 Φ x‖]
  nlinarith [norm_nonneg (mofCoeffs 𝕜 Φ x), norm_nonneg c]

/-- Uniqueness of the minimum-$\ell^2$-norm representation: if `TauCeti.synthesisMap 𝕜 Φ c = x`
and `‖mofCoeffs 𝕜 Φ x‖ = ‖c‖`, then `c = mofCoeffs 𝕜 Φ x`. -/
theorem eq_mofCoeffs_of_norm_eq {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) {x : E} {c : EuclideanSpace 𝕜 ι}
    (hc : TauCeti.synthesisMap 𝕜 Φ c = x) (hnorm : ‖mofCoeffs 𝕜 Φ x‖ = ‖c‖) :
    c = mofCoeffs 𝕜 Φ x := by
  have hpyth := norm_sq_synthesisMap_eq_norm_sq_mofCoeffs_add hΦ hc
  have hzero : ‖c - mofCoeffs 𝕜 Φ x‖ ^ 2 = 0 := by
    rw [hnorm] at hpyth
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- Specialization to an `A`-tight frame: `mofCoeffs 𝕜 Φ x = (A⁻¹ : 𝕜) • analysisMap 𝕜 Φ x`. -/
theorem IsTight.mofCoeffs_eq {A : ℝ} {Φ : ι → E} (hΦ : IsTight 𝕜 A Φ) (x : E) :
    mofCoeffs 𝕜 Φ x = ((A⁻¹ : ℝ) : 𝕜) • TauCeti.analysisMap 𝕜 Φ x := by
  obtain ⟨hA, hS⟩ := isTight_iff_frameOp_eq_smul_one.mp hΦ
  have hsp : IsStrictlyPositive (frameOp 𝕜 Φ) :=
    isFrame_iff_isStrictlyPositive_frameOp.mp hΦ.isFrame
  have hdual : ∀ i, canonicalDual 𝕜 Φ i = ((A⁻¹ : ℝ) : 𝕜) • Φ i := fun i ↦ by
    have hinv_self := ContinuousLinearMap.invSqrt_comp_invSqrt_comp_self hsp
    have happly : frameOp 𝕜 Φ (((A⁻¹ : ℝ) : 𝕜) • Φ i) = Φ i := by
      rw [hS, ← one_smul 𝕜 (1 : E →L[𝕜] E), ← smul_assoc, smul_apply, one_apply_eq_self,
        Algebra.smul_def, mul_one, RCLike.algebraMap_eq_ofReal, smul_smul,
        ← RCLike.ofReal_mul, mul_inv_cancel₀ hA.ne', RCLike.ofReal_one, one_smul]
    calc canonicalDual 𝕜 Φ i
        = ((frameOp 𝕜 Φ).invSqrt ∘L (frameOp 𝕜 Φ).invSqrt) (Φ i) := canonicalDual_apply Φ i
      _ = ((frameOp 𝕜 Φ).invSqrt ∘L (frameOp 𝕜 Φ).invSqrt ∘L frameOp 𝕜 Φ)
            (((A⁻¹ : ℝ) : 𝕜) • Φ i) := by
          simp only [ContinuousLinearMap.comp_apply, happly]
      _ = ((A⁻¹ : ℝ) : 𝕜) • Φ i := by rw [hinv_self]; rfl
  ext i
  rw [mofCoeffs_apply, hdual, inner_smul_left, RCLike.conj_ofReal,
    PiLp.smul_apply, smul_eq_mul, TauCeti.analysisMap_apply]

/-- Specialization to a Parseval frame: `mofCoeffs 𝕜 Φ x = TauCeti.analysisMap 𝕜 Φ x`. -/
theorem IsParseval.mofCoeffs_eq {Φ : ι → E} (hΦ : IsParseval 𝕜 Φ) (x : E) :
    mofCoeffs 𝕜 Φ x = TauCeti.analysisMap 𝕜 Φ x := by
  simpa using hΦ.isTight.mofCoeffs_eq x

end MinimumNorm

section Witnesses

private lemma norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_finThree (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma mercedesBenz_zero :
    mercedesBenzParsevalFrameFinTwo 0 = Real.sqrt (2 / 3) • WithLp.toLp 2 ![1, 0] := rfl

private lemma mercedesBenz_one :
    mercedesBenzParsevalFrameFinTwo 1 =
      Real.sqrt (2 / 3) • WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2] := rfl

private lemma mercedesBenz_two :
    mercedesBenzParsevalFrameFinTwo 2 =
      Real.sqrt (2 / 3) • WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2] := rfl

private lemma anisotropic_zero :
    anisotropicFrameFinTwo 0 = WithLp.toLp 2 ![1, 0] := rfl

private lemma anisotropic_one :
    anisotropicFrameFinTwo 1 = WithLp.toLp 2 ![0, 2] := rfl

/-- Concrete calculation and minimum-norm sharpness witness for the Mercedes--Benz Parseval
`3`-frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem mofCoeffs_mercedesBenz_witness :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.sqrt (3 / 2), 0, 0]
    mofCoeffs ℝ mercedesBenzParsevalFrameFinTwo x =
      WithLp.toLp 2 ![Real.sqrt (2 / 3), -(Real.sqrt (2 / 3) / 2), -(Real.sqrt (2 / 3) / 2)] ∧
    ‖mofCoeffs ℝ mercedesBenzParsevalFrameFinTwo x‖ = 1 ∧
    TauCeti.synthesisMap ℝ mercedesBenzParsevalFrameFinTwo c = x ∧
    ‖mofCoeffs ℝ mercedesBenzParsevalFrameFinTwo x‖ < ‖c‖ := by
  intro x c
  have hp : IsParseval ℝ mercedesBenzParsevalFrameFinTwo :=
    isEqualNormParseval_mercedesBenzParsevalFrameFinTwo.isParseval
  have hmof : mofCoeffs ℝ mercedesBenzParsevalFrameFinTwo x =
      WithLp.toLp 2 ![Real.sqrt (2 / 3), -(Real.sqrt (2 / 3) / 2), -(Real.sqrt (2 / 3) / 2)] := by
    rw [hp.mofCoeffs_eq]
    ext i
    rw [TauCeti.analysisMap_apply]
    fin_cases i
    · rw [show ((fun i ↦ i) ⟨0, by decide⟩ : Fin 3) = 0 from rfl, mercedesBenz_zero]
      simp [x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    · rw [show ((fun i ↦ i) ⟨1, by decide⟩ : Fin 3) = 1 from rfl, mercedesBenz_one]
      simp [x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      ring
    · rw [show ((fun i ↦ i) ⟨2, by decide⟩ : Fin 3) = 2 from rfl, mercedesBenz_two]
      simp [x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      ring
  have hnorm_mof : ‖mofCoeffs ℝ mercedesBenzParsevalFrameFinTwo x‖ = 1 := by
    have hsq : ‖mofCoeffs ℝ mercedesBenzParsevalFrameFinTwo x‖ ^ 2 = 1 := by
      rw [hmof, norm_sq_finThree]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail]
      have hs : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
      have hsum : (Real.sqrt (2 / 3)) ^ 2 + (-(Real.sqrt (2 / 3) / 2)) ^ 2 +
          (-(Real.sqrt (2 / 3) / 2)) ^ 2 = (3 / 2) * Real.sqrt (2 / 3) ^ 2 := by ring
      change (Real.sqrt (2 / 3)) ^ 2 + (-(Real.sqrt (2 / 3) / 2)) ^ 2 +
          (-(Real.sqrt (2 / 3) / 2)) ^ 2 = 1
      rw [hsum, hs]
      norm_num
    nlinarith [norm_nonneg (mofCoeffs ℝ mercedesBenzParsevalFrameFinTwo x)]
  have hsyn_c : TauCeti.synthesisMap ℝ mercedesBenzParsevalFrameFinTwo c = x := by
    rw [TauCeti.synthesisMap_apply, Fin.sum_univ_three, mercedesBenz_zero, mercedesBenz_one,
      mercedesBenz_two]
    ext j
    fin_cases j <;> simp [c, x]
  have hnorm_c : ‖c‖ = Real.sqrt (3 / 2) := by
    have hsq : ‖c‖ ^ 2 = 3 / 2 := by
      rw [norm_sq_finThree]
      simp only [c, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_div',
        Nat.ofNat_nonneg]
      rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    rw [← Real.sqrt_sq (norm_nonneg c), hsq]
  have hlt : ‖mofCoeffs ℝ mercedesBenzParsevalFrameFinTwo x‖ < ‖c‖ := by
    rw [hnorm_mof, hnorm_c, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hmof, hnorm_mof, hsyn_c, hlt⟩

/-- Redundant non-tight frame `(e₀, e₁, 2 e₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def redundantNonTightFrameFinTwo : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![0, 2]

private lemma sum_inner_sq_redundantNonTight (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, ‖⟪redundantNonTightFrameFinTwo i, x⟫_ℝ‖ ^ 2 = x 0 ^ 2 + 5 * x 1 ^ 2 := by
  rw [Fin.sum_univ_three]
  simp only [redundantNonTightFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    sq_abs]
  ring

private lemma isFrame_redundantNonTightFrameFinTwo : IsFrame ℝ redundantNonTightFrameFinTwo :=
  ⟨1, 5, by norm_num, by norm_num, fun x ↦ by
    rw [sum_inner_sq_redundantNonTight, norm_sq_finTwo]
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩

private lemma not_isTight_redundantNonTightFrameFinTwo (A : ℝ) :
    ¬ IsTight ℝ A redundantNonTightFrameFinTwo := by
  intro h
  have h0 := h.sum_norm_inner_sq (WithLp.toLp 2 ![1, 0])
  have h1 := h.sum_norm_inner_sq (WithLp.toLp 2 ![0, 1])
  rw [sum_inner_sq_redundantNonTight, norm_sq_finTwo] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  linarith

private lemma frameOp_redundantNonTightFrameFinTwo :
    frameOp ℝ redundantNonTightFrameFinTwo = ContinuousLinearMap.diagFinTwo 1 5 := by
  ext x j
  rw [frameOp_apply, Fin.sum_univ_three, ContinuousLinearMap.diagFinTwo_apply]
  fin_cases j
  · simp [redundantNonTightFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  · simp [redundantNonTightFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    ring

private lemma invSqrt_diagOneFive :
    (ContinuousLinearMap.diagFinTwo 1 5).invSqrt =
      ContinuousLinearMap.diagFinTwo 1 (Real.sqrt 5)⁻¹ := by
  have hsp : IsStrictlyPositive (ContinuousLinearMap.diagFinTwo 1 5) :=
    frameOp_redundantNonTightFrameFinTwo ▸
      isFrame_iff_isStrictlyPositive_frameOp.mp isFrame_redundantNonTightFrameFinTwo
  refine ((ContinuousLinearMap.eq_invSqrt_iff hsp).mpr ⟨?_, ?_⟩).symm
  · rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp [ContinuousLinearMap.diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]
      ring
    · simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real,
        ContinuousLinearMap.diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 : 0 ≤ x 0 * x 0 := mul_self_nonneg (x 0)
      have h1 : 0 ≤ (Real.sqrt 5)⁻¹ * x 1 * x 1 := by
        rw [mul_assoc]
        exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 5)) (mul_self_nonneg (x 1))
      linarith
  · ext x j
    fin_cases j
    · simp [ContinuousLinearMap.diagFinTwo_apply]
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.diagFinTwo_apply,
        Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, one_apply_eq_self]
      have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hmul : (Real.sqrt 5)⁻¹ * (5 * ((Real.sqrt 5)⁻¹ * x 1)) =
          5 * ((Real.sqrt 5) ^ 2)⁻¹ * x 1 := by ring
      rw [hmul, hsq]
      norm_num

/-- Concrete witness for non-tight frames (`frameOp ≠ 1`, `IsFrame`): computes `mofCoeffs` on
`anisotropicFrameFinTwo` and exhibits strict minimum-$\ell^2$-norm optimality on
`redundantNonTightFrameFinTwo`. -/
theorem mofCoeffs_nonTight_witness :
    IsFrame ℝ anisotropicFrameFinTwo ∧
    (∀ A : ℝ, ¬ IsTight ℝ A anisotropicFrameFinTwo) ∧
    frameOp ℝ anisotropicFrameFinTwo ≠ 1 ∧
    mofCoeffs ℝ anisotropicFrameFinTwo (WithLp.toLp 2 ![1, 2]) = WithLp.toLp 2 ![1, 1] ∧
    IsFrame ℝ redundantNonTightFrameFinTwo ∧
    (∀ A : ℝ, ¬ IsTight ℝ A redundantNonTightFrameFinTwo) ∧
    frameOp ℝ redundantNonTightFrameFinTwo ≠ 1 ∧
    (let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
     let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
     TauCeti.synthesisMap ℝ redundantNonTightFrameFinTwo c = x ∧
     mofCoeffs ℝ redundantNonTightFrameFinTwo x = WithLp.toLp 2 ![0, 1 / 5, 2 / 5] ∧
     ‖mofCoeffs ℝ redundantNonTightFrameFinTwo x‖ < ‖c‖) := by
  have haniso_S : frameOp ℝ anisotropicFrameFinTwo ≠ 1 := by
    intro h
    exact not_isTight_anisotropicFrameFinTwo 1
      (isTight_iff_frameOp_eq_smul_one.mpr ⟨zero_lt_one, by simpa using h⟩)
  have haniso_mof :
      mofCoeffs ℝ anisotropicFrameFinTwo (WithLp.toLp 2 ![1, 2]) = WithLp.toLp 2 ![1, 1] := by
    have hS : frameOp ℝ anisotropicFrameFinTwo = ContinuousLinearMap.diagFinTwo 1 4 := by
      ext x j
      rw [frameOp_apply, Fin.sum_univ_two, ContinuousLinearMap.diagFinTwo_apply,
        anisotropic_zero, anisotropic_one]
      fin_cases j
      · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        ring
    have hinv : (frameOp ℝ anisotropicFrameFinTwo).invSqrt =
        ContinuousLinearMap.diagFinTwo 1 (2 : ℝ)⁻¹ :=
      hS ▸ ContinuousLinearMap.witness_diagOneFour_finTwo.2.2.2.2.1
    ext i
    rw [mofCoeffs_apply, canonicalDual_apply, ContinuousLinearMap.comp_apply, hinv]
    fin_cases i
    · rw [show ((fun i ↦ i) ⟨0, by decide⟩ : Fin 2) = 0 from rfl, anisotropic_zero]
      simp [ContinuousLinearMap.diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]
    · rw [show ((fun i ↦ i) ⟨1, by decide⟩ : Fin 2) = 1 from rfl, anisotropic_one]
      simp [ContinuousLinearMap.diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]
  have hred_S : frameOp ℝ redundantNonTightFrameFinTwo ≠ 1 := by
    intro h
    exact not_isTight_redundantNonTightFrameFinTwo 1
      (isTight_iff_frameOp_eq_smul_one.mpr ⟨zero_lt_one, by simpa using h⟩)
  refine ⟨isFrame_anisotropicFrameFinTwo, not_isTight_anisotropicFrameFinTwo, haniso_S, haniso_mof,
    isFrame_redundantNonTightFrameFinTwo, not_isTight_redundantNonTightFrameFinTwo, hred_S, ?_⟩
  intro x c
  have hmof : mofCoeffs ℝ redundantNonTightFrameFinTwo x = WithLp.toLp 2 ![0, 1 / 5, 2 / 5] := by
    have hinv : (frameOp ℝ redundantNonTightFrameFinTwo).invSqrt =
        ContinuousLinearMap.diagFinTwo 1 (Real.sqrt 5)⁻¹ :=
      frameOp_redundantNonTightFrameFinTwo ▸ invSqrt_diagOneFive
    ext i
    rw [mofCoeffs_apply, canonicalDual_apply, ContinuousLinearMap.comp_apply, hinv]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    fin_cases i
    · simp [redundantNonTightFrameFinTwo, ContinuousLinearMap.diagFinTwo_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, x]
    · simp only [redundantNonTightFrameFinTwo, ContinuousLinearMap.diagFinTwo_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two, x,
        one_mul, zero_add, Nat.succ_eq_add_one, Nat.reduceAdd, one_div, Fin.mk_one, Fin.isValue]
      rw [← mul_inv, ← sq, hsq]
    · simp only [redundantNonTightFrameFinTwo, ContinuousLinearMap.diagFinTwo_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two, x,
        one_mul, zero_add, Nat.succ_eq_add_one, Nat.reduceAdd, one_div, Fin.reduceFinMk,
        Matrix.cons_val]
      have h25 : (Real.sqrt 5)⁻¹ * ((Real.sqrt 5)⁻¹ * 2) = 2 * ((Real.sqrt 5) ^ 2)⁻¹ := by ring
      rw [h25, hsq]
      norm_num
  have hsyn : TauCeti.synthesisMap ℝ redundantNonTightFrameFinTwo c = x := by
    rw [TauCeti.synthesisMap_apply, Fin.sum_univ_three]
    ext j
    fin_cases j <;> simp [c, x, redundantNonTightFrameFinTwo]
  have hlt : ‖mofCoeffs ℝ redundantNonTightFrameFinTwo x‖ < ‖c‖ := by
    have hmof_sq : ‖mofCoeffs ℝ redundantNonTightFrameFinTwo x‖ ^ 2 = 1 / 5 := by
      rw [hmof, norm_sq_finThree]
      norm_num
    have hc_sq : ‖c‖ ^ 2 = 1 := by
      rw [norm_sq_finThree]
      simp [c]
    nlinarith [norm_nonneg (mofCoeffs ℝ redundantNonTightFrameFinTwo x), norm_nonneg c]
  exact ⟨hsyn, hmof, hlt⟩

end Witnesses

end FiniteFrame
