module

public import PaperLib.Probability.LevyProcess.LevySupport.PureJump

import Mathlib.Analysis.PSeries

/-!
# Symmetric Small-Jump Quadratic Path Growth and Temperedness

This module establishes Lévy's maximal inequality for symmetric real-valued càdlàg Lévy processes
and applies it to prove almost-sure quadratic path growth and distributional temperedness for the
symmetrized small-jump process `PaperLib.ProbabilityTheory.symmSmallJumpProcess`:

1. **Symmetry and second-moment bound**:
   When a real Lévy measure `ν` satisfies `ν.map Neg.neg = ν`, `negLevyMeasure ν = posLevyMeasure ν`
   (`PaperLib.ProbabilityTheory.negLevyMeasure_eq_posLevyMeasure_of_symm`), the one-dimensional
   marginals `symmSmallJumpProcess ν t` have symmetric distributions
   (`PaperLib.ProbabilityTheory.map_neg_symmSmallJumpProcess_eq`), and their second moment is
   bounded by `4 * t * ∫_{x ∈ (0, 1)} x² dν`
   (`PaperLib.ProbabilityTheory.lintegral_enorm_sq_symmSmallJumpProcess_le`).
2. **Lévy's maximal inequality**:
   For any real càdlàg Lévy process `X` with symmetric one-dimensional marginals and any `T ≥ 0`,
   `P {ω | ∃ t ∈ [0, T], 2 * u < |X t ω|} ≤ 2 * P {ω | u < |X T ω|}`
   (`PaperLib.ProbabilityTheory.IsLevyProcess.measure_exists_Icc_two_mul_lt_le_of_symm`, and on
   `[0, 1]`
   `PaperLib.ProbabilityTheory.IsLevyProcess.measure_iSup_Icc_one_two_mul_lt_le_of_symm`).
3. **Quadratic path growth and temperedness**:
   Combining Lévy's maximal inequality on `[0, n + 1]` at level `(n + 1)²` with Chebyshev's
   inequality and the first Borel–Cantelli lemma shows that `symmSmallJumpProcess ν` grows at most
   quadratically (`O((1 + t)²)`) almost surely
   (`PaperLib.ProbabilityTheory.ae_exists_poly_bound_symmSmallJumpProcess`), so its half-line
   distribution is almost surely tempered
   (`PaperLib.ProbabilityTheory.ae_isTemperedDistribution_symmSmallJumpProcess`).

## Main results

* `PaperLib.ProbabilityTheory.negLevyMeasure_eq_posLevyMeasure_of_symm`,
  `PaperLib.ProbabilityTheory.map_neg_symmSmallJumpProcess_eq`,
  `PaperLib.ProbabilityTheory.lintegral_enorm_sq_symmSmallJumpProcess_le`.
* `PaperLib.ProbabilityTheory.IsLevyProcess.measure_exists_Icc_two_mul_lt_le_of_symm`,
  `PaperLib.ProbabilityTheory.IsLevyProcess.measure_iSup_Icc_one_two_mul_lt_le_of_symm`,
  `PaperLib.ProbabilityTheory.ae_exists_poly_bound_symmSmallJumpProcess`,
  `PaperLib.ProbabilityTheory.ae_isTemperedDistribution_symmSmallJumpProcess`.

## References

* R. C. Dalang and T. Humeau, *Lévy processes and Lévy white noise as tempered distributions*,
  Ann. Probab. **45** (2017), 4389–4418, DOI: `10.1214/16-AOP1168`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI: `10.1007/978-3-030-61871-1`.
* D. Applebaum, *Lévy Processes and Stochastic Calculus*, 2nd ed., Cambridge University Press,
  2009, DOI: `10.1017/CBO9780511809781`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real

namespace PaperLib.ProbabilityTheory

/-! ### Symmetry and second-moment bound for `symmSmallJumpProcess` -/

section SymmetryAndMoments

/-- When a real measure `ν` is invariant under negation, its reflected negative restriction
`negLevyMeasure ν` coincides with `posLevyMeasure ν`. -/
theorem negLevyMeasure_eq_posLevyMeasure_of_symm {ν : Measure ℝ} (hsymm : ν.map Neg.neg = ν) :
    negLevyMeasure ν = posLevyMeasure ν := by
  ext s hs
  rw [negLevyMeasure_apply ν hs, posLevyMeasure_apply ν hs]
  conv_lhs => rw [← hsymm]
  rw [Measure.map_apply measurable_neg ((measurable_neg hs).inter measurableSet_Iio)]
  congr 1
  ext x
  simp only [mem_preimage, mem_inter_iff, mem_Iio, mem_Ioi, neg_neg, neg_lt_zero]

private theorem charFun_map_neg_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hY : Measurable Y) (u : ℝ) :
    charFun (P.map (fun ω ↦ -Y ω)) u = charFun (P.map Y) (-u) := by
  have hYneg : Measurable (fun ω ↦ -Y ω) := hY.neg
  rw [charFun_apply_real, integral_map hYneg.aemeasurable (by fun_prop),
    charFun_apply_real, integral_map hY.aemeasurable (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by
    simp only [Complex.ofReal_neg]; ring_nf)

private theorem charFun_map_add_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P) (u : ℝ) :
    charFun (P.map (fun ω ↦ X ω + Y ω)) u = charFun (P.map X) u * charFun (P.map Y) u := by
  have hm := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind
  have heq := integral_map (μ := P) (hX.prodMk hY).aemeasurable (by fun_prop :
    AEStronglyMeasurable (fun q : ℝ × ℝ ↦ Complex.exp ((u : ℂ) * (q.1 : ℂ) * Complex.I) *
      Complex.exp ((u : ℂ) * (q.2 : ℂ) * Complex.I)) _)
  rw [hm, integral_prod_mul (f := fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I))
      (g := fun y : ℝ ↦ Complex.exp ((u : ℂ) * (y : ℂ) * Complex.I)),
    ← charFun_apply_real, ← charFun_apply_real] at heq
  have hXY : Measurable (fun ω ↦ X ω + Y ω) := hX.add hY
  rw [charFun_apply_real, integral_map hXY.aemeasurable (by fun_prop), heq]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by
    simp only [Complex.ofReal_add, ← Complex.exp_add]; congr 1; ring)

/-- For a symmetric Lévy measure `ν`, the marginal law of `symmSmallJumpProcess ν t` is symmetric
for every `t : ℝ`. -/
theorem map_neg_symmSmallJumpProcess_eq {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    (hsymm : ν.map Neg.neg = ν) (t : ℝ) :
    Measure.map (fun ω ↦ -symmSmallJumpProcess ν t ω) (canonicalPureJumpLaw ν) =
      Measure.map (symmSmallJumpProcess ν t) (canonicalPureJumpLaw ν) := by
  let _ := isProbabilityMeasure_canonicalPureJumpLaw hν
  by_cases ht : 0 ≤ t
  · have hpos := isSpectrallyPositiveLevyMeasure_posLevyMeasure hν
    have hneg := isSpectrallyPositiveLevyMeasure_negLevyMeasure hν
    have heq_meas := negLevyMeasure_eq_posLevyMeasure_of_symm hsymm
    let X₁ (ω : Measure (ℝ × ℝ)) : ℝ :=
      oneSidedSmallJump (posLevyMeasure ν) t (posJumpPRM ω)
    let X₂ (ω : Measure (ℝ × ℝ)) : ℝ :=
      oneSidedSmallJump (negLevyMeasure ν) t (negJumpPRM ω)
    have hm₁ : Measurable X₁ :=
      (measurable_oneSidedSmallJump (posLevyMeasure ν) t).comp measurable_posJumpPRM
    have hm₂ : Measurable X₂ :=
      (measurable_oneSidedSmallJump (negLevyMeasure ν) t).comp measurable_negJumpPRM
    have hm₂_neg : Measurable (fun ω ↦ -X₂ ω) := hm₂.neg
    have hind : IndepFun X₁ (fun ω ↦ -X₂ ω) (canonicalPureJumpLaw ν) :=
      ((indepFun_posJumpPRM_negJumpPRM hν).comp (measurable_oneSidedSmallJump _ t)
        (measurable_oneSidedSmallJump _ t)).comp measurable_id measurable_neg
    have hcf₁ (v : ℝ) : charFun ((canonicalPureJumpLaw ν).map X₁) v =
        charFun ((canonicalPureJumpLaw (posLevyMeasure ν)).map
          (oneSidedSmallJump (posLevyMeasure ν) t)) v := by
      dsimp only [X₁]
      rw [← Function.comp_def (oneSidedSmallJump (posLevyMeasure ν) t) posJumpPRM,
        ← Measure.map_map (measurable_oneSidedSmallJump _ t) measurable_posJumpPRM,
        (measurePreserving_posJumpPRM hν).map_eq]
    have hcf₂ (v : ℝ) : charFun ((canonicalPureJumpLaw ν).map X₂) v =
        charFun ((canonicalPureJumpLaw (negLevyMeasure ν)).map
          (oneSidedSmallJump (negLevyMeasure ν) t)) v := by
      dsimp only [X₂]
      rw [← Function.comp_def (oneSidedSmallJump (negLevyMeasure ν) t) negJumpPRM,
        ← Measure.map_map (measurable_oneSidedSmallJump _ t) measurable_negJumpPRM,
        (measurePreserving_negJumpPRM hν).map_eq]
    have hcf_symm (u : ℝ) :
        charFun ((canonicalPureJumpLaw ν).map (symmSmallJumpProcess ν t)) u =
          charFun ((canonicalPureJumpLaw ν).map (symmSmallJumpProcess ν t)) (-u) := by
      have hdecomp : symmSmallJumpProcess ν t = fun ω ↦ X₁ ω + -X₂ ω :=
        funext fun ω ↦ by simp [symmSmallJumpProcess_def, X₁, X₂, sub_eq_add_neg]
      rw [hdecomp, charFun_map_add_indep hm₁ hm₂_neg hind u,
        charFun_map_add_indep hm₁ hm₂_neg hind (-u),
        charFun_map_neg_eq hm₂ u, charFun_map_neg_eq hm₂ (-u), neg_neg, hcf₁ u, hcf₁ (-u),
        hcf₂ (-u), hcf₂ u, charFun_map_oneSidedSmallJump hpos ht u,
        charFun_map_oneSidedSmallJump hpos ht (-u), charFun_map_oneSidedSmallJump hneg ht (-u),
        charFun_map_oneSidedSmallJump hneg ht u, heq_meas, mul_comm]
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    rw [charFun_map_neg_eq ((isLevyProcess_symmSmallJumpProcess hν).measurable_eval ht) u,
      hcf_symm u]
  · have hzero : symmSmallJumpProcess ν t = fun _ ↦ 0 := funext fun ω ↦ by
      classical
      simp [symmSmallJumpProcess_def, oneSidedSmallJump_def, ht]
    rw [hzero]
    simp

/-- For a symmetric Lévy measure `ν`, the second moment of `symmSmallJumpProcess ν t` (`t ≥ 0`)
is bounded by `4 * t * ∫_{x ∈ (0, 1)} x² dν`. -/
theorem lintegral_enorm_sq_symmSmallJumpProcess_le {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    (hsymm : ν.map Neg.neg = ν) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ω, ‖symmSmallJumpProcess ν t ω‖ₑ ^ 2 ∂(canonicalPureJumpLaw ν) ≤
      ENNReal.ofReal (4 * t * ∫ x in Ioo (0 : ℝ) 1, x ^ 2 ∂ν) := by
  let P := canonicalPureJumpLaw ν
  have hpos := isSpectrallyPositiveLevyMeasure_posLevyMeasure hν
  have hneg := isSpectrallyPositiveLevyMeasure_negLevyMeasure hν
  have heq_meas := negLevyMeasure_eq_posLevyMeasure_of_symm hsymm
  let g₁ (ξ : Measure (ℝ × ℝ)) : ℝ≥0∞ :=
    ‖oneSidedSmallJump (posLevyMeasure ν) t ξ‖ₑ ^ 2
  let g₂ (ξ : Measure (ℝ × ℝ)) : ℝ≥0∞ :=
    ‖oneSidedSmallJump (negLevyMeasure ν) t ξ‖ₑ ^ 2
  have hm₁ : Measurable g₁ := ((measurable_oneSidedSmallJump _ t).eNorm).pow_const 2
  have hm₂ : Measurable g₂ := ((measurable_oneSidedSmallJump _ t).eNorm).pow_const 2
  have hpt (a b : ℝ) : ‖a - b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq_abs, sq_abs,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a + b)])
  have hmono : ∫⁻ ω, ‖symmSmallJumpProcess ν t ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω, (2 * g₁ (posJumpPRM ω) + 2 * g₂ (negJumpPRM ω)) ∂P :=
    lintegral_mono fun ω ↦ by rw [symmSmallJumpProcess_def]; exact hpt _ _
  have hL2_pos : ∫⁻ ξ, g₁ ξ ∂canonicalPureJumpLaw (posLevyMeasure ν) ≤
      ENNReal.ofReal (t * ∫ x in Ioo (0 : ℝ) 1, x ^ 2 ∂ν) := by
    have h1 := lintegral_enorm_sq_oneSidedSmallJump_sub_prmCompBand_le hpos ht one_pos
    have hzero : prmCompBand (posLevyMeasure ν) (Ico (1 : ℝ) 1) t = fun _ ↦ 0 := by
      ext ξ; simp [prmCompBand_def]
    rw [hzero] at h1
    simpa [g₁, posLevyMeasure_def, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left Ioo_subset_Ioi_self] using h1
  have hL2_neg : ∫⁻ ξ, g₂ ξ ∂canonicalPureJumpLaw (negLevyMeasure ν) ≤
      ENNReal.ofReal (t * ∫ x in Ioo (0 : ℝ) 1, x ^ 2 ∂ν) := by
    have h1 := lintegral_enorm_sq_oneSidedSmallJump_sub_prmCompBand_le hneg ht one_pos
    have hzero : prmCompBand (negLevyMeasure ν) (Ico (1 : ℝ) 1) t = fun _ ↦ 0 := by
      ext ξ; simp [prmCompBand_def]
    rw [hzero] at h1
    have h2 : ∫⁻ ξ, g₂ ξ ∂canonicalPureJumpLaw (negLevyMeasure ν) ≤
        ENNReal.ofReal (t * ∫ x in Ioo (0 : ℝ) 1, x ^ 2 ∂(negLevyMeasure ν)) := by
      simpa [g₂] using h1
    have hint_eq : ∫ x in Ioo (0 : ℝ) 1, x ^ 2 ∂(negLevyMeasure ν) =
        ∫ x in Ioo (0 : ℝ) 1, x ^ 2 ∂ν := by
      rw [heq_meas, posLevyMeasure_def, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
    rwa [hint_eq] at h2
  have hint_nonneg : 0 ≤ t * ∫ x in Ioo (0 : ℝ) 1, x ^ 2 ∂ν :=
    mul_nonneg ht (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
  have hadd_eq : ∫⁻ ω, (2 * g₁ (posJumpPRM ω) + 2 * g₂ (negJumpPRM ω)) ∂P =
      2 * ∫⁻ ξ, g₁ ξ ∂canonicalPureJumpLaw (posLevyMeasure ν) +
        2 * ∫⁻ ξ, g₂ ξ ∂canonicalPureJumpLaw (negLevyMeasure ν) := by
    have hsplit : ∫⁻ ω, (2 * g₁ (posJumpPRM ω) + 2 * g₂ (negJumpPRM ω)) ∂P =
        (∫⁻ ω, 2 * g₁ (posJumpPRM ω) ∂P) + ∫⁻ ω, 2 * g₂ (negJumpPRM ω) ∂P :=
      lintegral_add_left ((hm₁.const_mul 2).comp measurable_posJumpPRM) _
    rw [hsplit,
      show ∫⁻ ω, 2 * g₁ (posJumpPRM ω) ∂P = 2 * ∫⁻ ω, g₁ (posJumpPRM ω) ∂P from
        lintegral_const_mul _ (hm₁.comp measurable_posJumpPRM),
      show ∫⁻ ω, 2 * g₂ (negJumpPRM ω) ∂P = 2 * ∫⁻ ω, g₂ (negJumpPRM ω) ∂P from
        lintegral_const_mul _ (hm₂.comp measurable_negJumpPRM),
      (measurePreserving_posJumpPRM hν).lintegral_comp' hm₁.aemeasurable,
      (measurePreserving_negJumpPRM hν).lintegral_comp' hm₂.aemeasurable]
  calc ∫⁻ ω, ‖symmSmallJumpProcess ν t ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (2 * g₁ (posJumpPRM ω) + 2 * g₂ (negJumpPRM ω)) ∂P := hmono
    _ = 2 * ∫⁻ ξ, g₁ ξ ∂canonicalPureJumpLaw (posLevyMeasure ν) +
          2 * ∫⁻ ξ, g₂ ξ ∂canonicalPureJumpLaw (negLevyMeasure ν) := hadd_eq
    _ ≤ 2 * ENNReal.ofReal (t * ∫ x in Ioo (0 : ℝ) 1, x ^ 2 ∂ν) +
          2 * ENNReal.ofReal (t * ∫ x in Ioo (0 : ℝ) 1, x ^ 2 ∂ν) := by gcongr
    _ = ENNReal.ofReal (4 * t * ∫ x in Ioo (0 : ℝ) 1, x ^ 2 ∂ν) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end SymmetryAndMoments

/-! ### Lévy's maximal inequality and quadratic path growth -/

section LevyMaximalInequality

private lemma measure_half_le_of_map_neg_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    (hsymm : Measure.map (fun ω ↦ -Z ω) P = Measure.map Z P) :
    (1 / 2 : ℝ≥0∞) ≤ P {ω | 0 ≤ Z ω} ∧ (1 / 2 : ℝ≥0∞) ≤ P {ω | Z ω ≤ 0} := by
  have hnonneg_eq : P {ω | Z ω ≤ 0} = P {ω | 0 ≤ Z ω} := by
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ (Ici 0)) hsymm
    rw [Measure.map_apply (f := fun ω ↦ -Z ω) hZ.neg measurableSet_Ici,
      Measure.map_apply hZ measurableSet_Ici] at h1
    have hpre : (fun ω ↦ -Z ω) ⁻¹' Ici 0 = {ω | Z ω ≤ 0} := by
      ext ω; simp only [mem_preimage, mem_Ici, mem_ofPred_eq, Left.nonneg_neg_iff]
    rw [hpre] at h1
    exact h1
  have huniv : ({ω | 0 ≤ Z ω} ∪ {ω | Z ω ≤ 0}) = univ := by
    ext ω; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total 0 (Z ω)
  have hsum : (1 : ℝ≥0∞) ≤ 2 * P {ω | 0 ≤ Z ω} := by
    calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
      _ ≤ P {ω | 0 ≤ Z ω} + P {ω | Z ω ≤ 0} := by rw [← huniv]; exact measure_union_le _ _
      _ = 2 * P {ω | 0 ≤ Z ω} := by rw [hnonneg_eq, two_mul]
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ P {ω | 0 ≤ Z ω} := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    simpa [mul_comm] using hsum
  exact ⟨hhalf, hnonneg_eq ▸ hhalf⟩

private lemma levy_grid_maximal_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X)
    (hsymm : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measure.map (fun ω ↦ -X t ω) P = Measure.map (X t) P)
    {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (ht : Monotone t) (ht0 : t 0 = 0) (u : ℝ) :
    P {ω | ∃ k ∈ Finset.Icc 1 m,
        2 * u < |X (t (⟨min k m, Nat.lt_succ_of_le (min_le_right k m)⟩)) ω|} ≤
      2 * P {ω | u < |X (t (Fin.last m)) ω|} := by
  let _ := hX.isProbabilityMeasure
  by_cases hu : u < 0
  · have huniv : {ω | u < |X (t (Fin.last m)) ω|} = univ := by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact hu.trans_le (abs_nonneg _)
    rw [huniv, measure_univ, mul_one]
    exact prob_le_one.trans (by norm_num)
  push Not at hu
  let idx (k : ℕ) : Fin (m + 1) := ⟨min k m, Nat.lt_succ_of_le (min_le_right k m)⟩
  let S (k : ℕ) (ω : Ω) : ℝ := X (t (idx k)) ω
  have hSm (k : ℕ) : Measurable (S k) := hX.measurable_eval (t (idx k)).2
  have hS0 (ω : Ω) : S 0 ω = 0 := by simp [S, idx, ht0, hX.zero_apply ω]
  have hSlast : S m = X (t (Fin.last m)) := funext fun ω ↦ by simp [S, idx, Fin.last]
  let A (k : ℕ) : Set Ω := {ω | (∀ j ∈ Finset.Ico 1 k, |S j ω| ≤ 2 * u) ∧ 2 * u < |S k ω|}
  let Ap (k : ℕ) : Set Ω := A k ∩ {ω | 2 * u < S k ω}
  let Am (k : ℕ) : Set Ω := A k ∩ {ω | S k ω < -(2 * u)}
  have hAm_meas (k : ℕ) : MeasurableSet (A k) := by
    rw [show A k = (⋂ j ∈ Finset.Ico 1 k, {ω | |S j ω| ≤ 2 * u}) ∩ {ω | 2 * u < |S k ω|} by
      ext; simp [A]]
    exact (MeasurableSet.biInter (Finset.Ico 1 k).countable_toSet fun j _ ↦
      measurableSet_le (continuous_abs.measurable.comp (hSm j)) measurable_const).inter
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hSm k)))
  have hAp_meas (k : ℕ) : MeasurableSet (Ap k) :=
    (hAm_meas k).inter (measurableSet_lt measurable_const (hSm k))
  have hAm_meas' (k : ℕ) : MeasurableSet (Am k) :=
    (hAm_meas k).inter (measurableSet_lt (hSm k) measurable_const)
  have hA_part (k : ℕ) : A k = Ap k ∪ Am k := by
    ext ω
    simp only [Ap, Am, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hAk
      rcases lt_abs.mp hAk.2 with h1 | h2
      · exact Or.inl ⟨hAk, h1⟩
      · exact Or.inr ⟨hAk, by linarith⟩
    · rintro (⟨hAk, _⟩ | ⟨hAk, _⟩) <;> exact hAk
  have hA_disj_pm (k : ℕ) : Disjoint (Ap k) (Am k) :=
    disjoint_left.mpr fun ω h1 h2 ↦ by
      have hp : 2 * u < S k ω := h1.2
      have hm : S k ω < -(2 * u) := h2.2
      linarith
  have hE_eq : {ω | ∃ k ∈ Finset.Icc 1 m, 2 * u < |X (t (idx k)) ω|} =
      ⋃ k ∈ Finset.Icc 1 m, A k := by
    ext ω
    simp only [mem_ofPred_eq, Finset.mem_Icc, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨k, ⟨hk1, hkm⟩, hgt⟩
      classical
      have hex : ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧ 2 * u < |S n ω| := ⟨k, hk1, hkm, hgt⟩
      let n₀ := Nat.find hex
      have hn₀ := Nat.find_spec hex
      refine ⟨n₀, ⟨hn₀.1, hn₀.2.1⟩, fun j hj ↦ ?_, hn₀.2.2⟩
      rw [Finset.mem_Ico] at hj
      by_contra hnot; push Not at hnot
      exact Nat.find_min hex hj.2 ⟨hj.1, hj.2.le.trans hn₀.2.1, hnot⟩
    · rintro ⟨k, ⟨hk1, hkm⟩, _, hgt⟩
      exact ⟨k, ⟨hk1, hkm⟩, hgt⟩
  have hA_disj : PairwiseDisjoint (Finset.Icc 1 m : Set ℕ) A := by
    intro k₁ hk₁ k₂ hk₂ hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂ with H
    · exact (H hk₂ hk₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    refine disjoint_left.mpr fun ω h1 h2 ↦ ?_
    have hk₁_gt : 2 * u < |S k₁ ω| := h1.2
    have hk₁_ne : k₁ ≠ 0 := fun h0 ↦ by rw [h0, hS0, abs_zero] at hk₁_gt; linarith
    have hle := h2.1 k₁ (Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hk₁_ne, hlt⟩)
    linarith
  have hstep {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
      (1 / 2 : ℝ≥0∞) * P (A k) ≤ P (A k ∩ {ω | u < |S m ω|}) := by
    let Δ (i : Fin m) (ω : Ω) : ℝ := X (t i.succ) ω - X (t i.castSucc) ω
    have hΔm (i : Fin m) : Measurable (Δ i) :=
      (hX.measurable_eval (t i.succ).2).sub (hX.measurable_eval (t i.castSucc).2)
    have hΔ_ind : iIndepFun Δ P := hX.hasIndepIncrements m t ht
    let Lset : Finset (Fin m) := Finset.univ.filter fun i ↦ i.1 < k
    let Rset : Finset (Fin m) := Finset.univ.filter fun i ↦ k ≤ i.1
    have hLR : Disjoint Lset Rset := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h2 h1
    have hind_LR : IndepFun (fun ω (i : Lset) ↦ Δ i ω) (fun ω (i : Rset) ↦ Δ i ω) P :=
      hΔ_ind.indepFun_finset Lset Rset hLR hΔm
    have hSj_eq {j : ℕ} (hj : j ≤ k) (ω : Ω) :
        S j ω = ∑ i : Lset, if i.1.1 < j then Δ i.1 ω else 0 := by
      have htel : S j ω = ∑ i ∈ Finset.range j, (X (t (idx (i + 1))) ω - X (t (idx i)) ω) := by
        induction j with
        | zero => simp [hS0]
        | succ n ih =>
          rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hj)]
          ring
      rw [htel, ← Finset.sum_filter]
      have hbij : ∑ i : Lset with i.1.1 < j, Δ i.1 ω =
          ∑ i ∈ Finset.range j, (X (t (idx (i + 1))) ω - X (t (idx i)) ω) := by
        refine Finset.sum_nbij (fun i : Lset ↦ i.1.1)
          (fun i hi ↦ Finset.mem_range.mpr (by simpa using hi))
          (fun a _ b _ hab ↦ Subtype.ext (Fin.ext hab))
          (fun i hi ↦ ?_) (fun i hi ↦ ?_)
        · have hij : i < j := Finset.mem_range.mp hi
          have him : i < m := hij.trans_le (hj.trans hkm)
          refine ⟨⟨⟨i, him⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.trans_le hj⟩⟩, ?_, rfl⟩
          simp [hij]
        · have hij : i.1.1 < j := by simpa using hi
          have him : i.1.1 < m := i.1.2
          have h1 : idx (i.1.1 + 1) = i.1.succ :=
            Fin.ext (Nat.min_eq_left (Nat.succ_le_of_lt him))
          have h2 : idx i.1.1 = i.1.castSucc := Fin.ext (Nat.min_eq_left him.le)
          simp [Δ, h1, h2]
      exact hbij.symm
    have hSm_sub_eq (ω : Ω) : S m ω - S k ω = ∑ i : Rset, Δ i.1 ω := by
      have htel : S m ω - S k ω =
          ∑ i ∈ Finset.Ico k m, (X (t (idx (i + 1))) ω - X (t (idx i)) ω) := by
        have h1 : ∀ n, k ≤ n → S n ω - S k ω =
            ∑ i ∈ Finset.Ico k n, (X (t (idx (i + 1))) ω - X (t (idx i)) ω) := by
          intro n hkn
          induction n, hkn using Nat.le_induction with
          | base => simp
          | succ n hkn ih =>
            rw [Finset.sum_Ico_succ_top hkn, ← ih]
            ring
        exact h1 m hkm
      rw [htel]
      refine (Finset.sum_nbij (fun i : Rset ↦ i.1.1)
        (fun i _ ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp i.2).2, i.1.2⟩)
        (fun a _ b _ hab ↦ Subtype.ext (Fin.ext hab))
        (fun i hi ↦ ?_) (fun i _ ↦ ?_)).symm
      · obtain ⟨hki, him⟩ := Finset.mem_Ico.mp hi
        exact ⟨⟨⟨i, him⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩⟩, Finset.mem_univ _, rfl⟩
      · have him : i.1.1 < m := i.1.2
        have h1 : idx (i.1.1 + 1) = i.1.succ :=
          Fin.ext (Nat.min_eq_left (Nat.succ_le_of_lt him))
        have h2 : idx i.1.1 = i.1.castSucc := Fin.ext (Nat.min_eq_left him.le)
        simp [Δ, h1, h2]
    let Φ_L (v : Lset → ℝ) (j : Fin (k + 1)) : ℝ :=
      ∑ i : Lset, if i.1.1 < j.1 then v i else 0
    have hΦ_L : Measurable Φ_L := measurable_pi_iff.mpr fun j ↦
      Finset.measurable_sum Finset.univ fun i _ ↦
        if h : i.1.1 < j.1 then by simp only [h, ↓reduceIte]; exact measurable_pi_apply i
        else by simp only [h, ↓reduceIte]; exact measurable_const
    let Φ_R (v : Rset → ℝ) : ℝ := ∑ i : Rset, v i
    have hΦ_R : Measurable Φ_R := Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
    have hind_vec : IndepFun (fun ω (j : Fin (k + 1)) ↦ S j.1 ω) (fun ω ↦ S m ω - S k ω) P :=
      (hind_LR.comp hΦ_L hΦ_R).congr
        (ae_of_all _ fun ω ↦ funext fun j ↦ (hSj_eq (Nat.lt_succ_iff.mp j.2) ω).symm)
        (ae_of_all _ fun ω ↦ (hSm_sub_eq ω).symm)
    let B0 : Set (Fin (k + 1) → ℝ) :=
      {v | (∀ j : Fin (k + 1), 1 ≤ j.1 → j.1 < k → |v j| ≤ 2 * u) ∧
        2 * u < |v ⟨k, Nat.lt_succ_self k⟩|}
    have hB0_m : MeasurableSet B0 := by
      have hB0_eq : B0 =
          (⋂ j : Fin (k + 1), if 1 ≤ j.1 ∧ j.1 < k then {v | |v j| ≤ 2 * u} else univ) ∩
            {v | 2 * u < |v ⟨k, Nat.lt_succ_self k⟩|} := by
        ext v
        simp only [B0, mem_inter_iff, mem_iInter, mem_ofPred_eq]
        refine and_congr_left' ⟨fun h j ↦ ?_, fun h j hj1 hjk ↦ ?_⟩
        · split_ifs with hj
          · exact h j hj.1 hj.2
          · exact mem_univ _
        · have hj := h j
          split_ifs at hj with hneg
          · exact hj
          · exact absurd ⟨hj1, hjk⟩ hneg
      rw [hB0_eq]
      refine (MeasurableSet.iInter fun j ↦ ?_).inter
        (measurableSet_lt measurable_const
          (continuous_abs.measurable.comp
            (measurable_pi_apply (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)))))
      split_ifs
      · exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply j))
          measurable_const
      · exact MeasurableSet.univ
    let Bp : Set (Fin (k + 1) → ℝ) := B0 ∩ {v | 2 * u < v ⟨k, Nat.lt_succ_self k⟩}
    let Bm : Set (Fin (k + 1) → ℝ) := B0 ∩ {v | v ⟨k, Nat.lt_succ_self k⟩ < -(2 * u)}
    have hBp_m : MeasurableSet Bp := hB0_m.inter
      (measurableSet_lt measurable_const
        (measurable_pi_apply (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))))
    have hBm_m : MeasurableSet Bm := hB0_m.inter
      (measurableSet_lt
        (measurable_pi_apply (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))) measurable_const)
    have hBp_eq : Ap k = (fun ω (j : Fin (k + 1)) ↦ S j.1 ω) ⁻¹' Bp := by
      ext ω
      simp only [Ap, A, Bp, B0, mem_inter_iff, mem_ofPred_eq, mem_preimage, Finset.mem_Ico]
      refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨fun j hj1 hjk ↦ h1 j.1 ⟨hj1, hjk⟩, h2⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨fun j ⟨hj1, hjk⟩ ↦
          h1 ⟨j, Nat.lt_succ_of_lt hjk⟩ hj1 hjk, h2⟩, h3⟩⟩
    have hBm_eq : Am k = (fun ω (j : Fin (k + 1)) ↦ S j.1 ω) ⁻¹' Bm := by
      ext ω
      simp only [Am, A, Bm, B0, mem_inter_iff, mem_ofPred_eq, mem_preimage, Finset.mem_Ico]
      refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨fun j hj1 hjk ↦ h1 j.1 ⟨hj1, hjk⟩, h2⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨fun j ⟨hj1, hjk⟩ ↦
          h1 ⟨j, Nat.lt_succ_of_lt hjk⟩ hj1 hjk, h2⟩, h3⟩⟩
    have hsymm_inc : Measure.map (fun ω ↦ -(S m ω - S k ω)) P =
        Measure.map (fun ω ↦ S m ω - S k ω) P := by
      have htk_le : (t (idx k) : ℝ) ≤ (t (idx m) : ℝ) :=
        NNReal.coe_le_coe.mpr (ht (show idx k ≤ idx m by simp [idx, hkm]))
      have htk0 : 0 ≤ (t (idx k) : ℝ) := (t (idx k)).2
      have h1 : Measure.map (fun ω ↦ S m ω - S k ω) P =
          Measure.map (X ((t (idx m) : ℝ) - (t (idx k) : ℝ))) P :=
        hX.map_sub_eq htk0 htk_le
      have h2 : Measure.map (fun ω ↦ -(S m ω - S k ω)) P =
          Measure.map (fun ω ↦ (-X ((t (idx m) : ℝ)) ω) - (-X ((t (idx k) : ℝ)) ω)) P := by
        congr 1; ext ω; ring
      rw [h2, (isLevyProcess_neg hX).map_sub_eq htk0 htk_le,
        hsymm (sub_nonneg.mpr htk_le), ← h1]
    have hhalf := measure_half_le_of_map_neg_eq ((hSm m).sub (hSm k)) hsymm_inc
    have hind_p : IndepSet (Ap k) {ω | 0 ≤ S m ω - S k ω} P := by
      rw [hBp_eq]
      exact hind_vec.indepSet_of_measurableSet ⟨Bp, hBp_m, rfl⟩ ⟨Ici 0, measurableSet_Ici, rfl⟩
    have hind_m : IndepSet (Am k) {ω | S m ω - S k ω ≤ 0} P := by
      rw [hBm_eq]
      exact hind_vec.indepSet_of_measurableSet ⟨Bm, hBm_m, rfl⟩ ⟨Iic 0, measurableSet_Iic, rfl⟩
    have hsub_p : Ap k ∩ {ω | 0 ≤ S m ω - S k ω} ⊆ Ap k ∩ {ω | u < |S m ω|} := by
      rintro ω ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have hgt : 2 * u < S k ω := h1.2
      have h2' : 0 ≤ S m ω - S k ω := h2
      have hSm_gt : u < S m ω := by linarith
      exact hSm_gt.trans_le (le_abs_self _)
    have hsub_m : Am k ∩ {ω | S m ω - S k ω ≤ 0} ⊆ Am k ∩ {ω | u < |S m ω|} := by
      rintro ω ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have hlt : S k ω < -(2 * u) := h1.2
      have h2' : S m ω - S k ω ≤ 0 := h2
      have hSm_lt : S m ω < -u := by linarith
      exact (show u < -S m ω by linarith).trans_le (neg_le_abs _)
    have hp_le : (1 / 2 : ℝ≥0∞) * P (Ap k) ≤ P (Ap k ∩ {ω | u < |S m ω|}) := by
      calc (1 / 2 : ℝ≥0∞) * P (Ap k)
          = P (Ap k) * (1 / 2 : ℝ≥0∞) := mul_comm _ _
        _ ≤ P (Ap k) * P {ω | 0 ≤ S m ω - S k ω} := mul_le_mul_right hhalf.1 _
        _ = P (Ap k ∩ {ω | 0 ≤ S m ω - S k ω}) := hind_p.measure_inter_eq_mul.symm
        _ ≤ P (Ap k ∩ {ω | u < |S m ω|}) := measure_mono hsub_p
    have hm_le : (1 / 2 : ℝ≥0∞) * P (Am k) ≤ P (Am k ∩ {ω | u < |S m ω|}) := by
      calc (1 / 2 : ℝ≥0∞) * P (Am k)
          = P (Am k) * (1 / 2 : ℝ≥0∞) := mul_comm _ _
        _ ≤ P (Am k) * P {ω | S m ω - S k ω ≤ 0} := mul_le_mul_right hhalf.2 _
        _ = P (Am k ∩ {ω | S m ω - S k ω ≤ 0}) := hind_m.measure_inter_eq_mul.symm
        _ ≤ P (Am k ∩ {ω | u < |S m ω|}) := measure_mono hsub_m
    have hdisj_inter : Disjoint (Ap k ∩ {ω | u < |S m ω|}) (Am k ∩ {ω | u < |S m ω|}) :=
      (hA_disj_pm k).mono inter_subset_left inter_subset_left
    calc (1 / 2 : ℝ≥0∞) * P (A k)
        = (1 / 2 : ℝ≥0∞) * (P (Ap k) + P (Am k)) := by
            rw [hA_part k, measure_union (hA_disj_pm k) (hAm_meas' k)]
      _ = (1 / 2 : ℝ≥0∞) * P (Ap k) + (1 / 2 : ℝ≥0∞) * P (Am k) := mul_add _ _ _
      _ ≤ P (Ap k ∩ {ω | u < |S m ω|}) + P (Am k ∩ {ω | u < |S m ω|}) := add_le_add hp_le hm_le
      _ = P (A k ∩ {ω | u < |S m ω|}) := by
            rw [← measure_union hdisj_inter ((hAm_meas' k).inter
              (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hSm m)))),
              ← union_inter_distrib_right, ← hA_part k]
  have hsum_le : (1 / 2 : ℝ≥0∞) * P {ω | ∃ k ∈ Finset.Icc 1 m, 2 * u < |X (t (idx k)) ω|} ≤
      P {ω | u < |X (t (Fin.last m)) ω|} := by
    rw [hE_eq, measure_biUnion_finset hA_disj (fun k _ ↦ hAm_meas k), Finset.mul_sum]
    have hdisj_rhs : PairwiseDisjoint (Finset.Icc 1 m : Set ℕ)
        (fun k ↦ A k ∩ {ω | u < |S m ω|}) :=
      fun i hi j hj hij ↦ (hA_disj hi hj hij).mono inter_subset_left inter_subset_left
    calc ∑ k ∈ Finset.Icc 1 m, (1 / 2 : ℝ≥0∞) * P (A k)
        ≤ ∑ k ∈ Finset.Icc 1 m, P (A k ∩ {ω | u < |S m ω|}) :=
            Finset.sum_le_sum fun k hk ↦ hstep (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
      _ = P (⋃ k ∈ Finset.Icc 1 m, (A k ∩ {ω | u < |S m ω|})) :=
            (measure_biUnion_finset hdisj_rhs fun k _ ↦ (hAm_meas k).inter
              (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hSm m)))).symm
      _ ≤ P {ω | u < |X (t (Fin.last m)) ω|} := by
            rw [← hSlast]
            exact measure_mono fun ω hω ↦ by
              rcases mem_iUnion₂.mp hω with ⟨_, _, h⟩; exact h.2
  calc P {ω | ∃ k ∈ Finset.Icc 1 m, 2 * u < |X (t (idx k)) ω|}
      = 2 * ((1 / 2 : ℝ≥0∞) * P {ω | ∃ k ∈ Finset.Icc 1 m, 2 * u < |X (t (idx k)) ω|}) := by
          rw [← mul_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 2 * P {ω | u < |X (t (Fin.last m)) ω|} := mul_le_mul_right hsum_le 2

/-- **Lévy's maximal inequality on `[0, T]`**: for any symmetric real càdlàg Lévy process `X` and
any `T ≥ 0` and `u : ℝ`, the probability that `sup_{t ∈ [0, T]} |X t| > 2 * u` is at most
`2 * P(|X T| > u)`. -/
theorem IsLevyProcess.measure_exists_Icc_two_mul_lt_le_of_symm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X)
    (hsymm : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measure.map (fun ω ↦ -X t ω) P = Measure.map (X t) P)
    {T : ℝ} (hT : 0 ≤ T) (u : ℝ) :
    P {ω | ∃ t ∈ Icc (0 : ℝ) T, 2 * u < |X t ω|} ≤ 2 * P {ω | u < |X T ω|} := by
  let _ := hX.isProbabilityMeasure
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · by_cases hu : u < 0
    · have huniv : {ω | u < |X 0 ω|} = univ := by
        ext ω; simp [hX.zero_apply ω, hu]
      rw [huniv, measure_univ, mul_one]
      exact prob_le_one.trans (by norm_num)
    · push Not at hu
      have hemp : {ω | ∃ t ∈ Icc (0 : ℝ) 0, 2 * u < |X t ω|} = ∅ := by
        ext ω; simp only [Icc_self, mem_singleton_iff, exists_eq_left, mem_ofPred_eq,
          hX.zero_apply ω, abs_zero, mem_empty_iff_false, iff_false, not_lt]
        linarith
      rw [hemp, measure_empty]
      exact zero_le
  · let grid (n : ℕ) (k : Fin (2 ^ n + 1)) : ℝ≥0 :=
      ⟨(k.1 : ℝ) / (2 : ℝ) ^ n * T, by positivity⟩
    let idx (n k : ℕ) : Fin (2 ^ n + 1) := ⟨min k (2 ^ n), Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hgrid_mono (n : ℕ) : Monotone (grid n) := fun i j hij ↦ by
      change (i.1 : ℝ) / (2 : ℝ) ^ n * T ≤ (j.1 : ℝ) / (2 : ℝ) ^ n * T
      gcongr
      exact Nat.cast_le.mpr hij
    have hgrid0 (n : ℕ) : grid n 0 = 0 := Subtype.ext (by simp [grid])
    have hgrid_last (n : ℕ) : (grid n (Fin.last (2 ^ n)) : ℝ) = T := by
      change ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n * T = T
      push_cast
      have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp
    let G (n : ℕ) : Set Ω := {ω | ∃ k ∈ Finset.Icc 1 (2 ^ n), 2 * u < |X (grid n (idx n k)) ω|}
    have hG_mono : Monotone G := by
      intro m n hmn ω hω
      rcases hω with ⟨k, hk, hgt⟩
      obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
      let d := 2 ^ (n - m)
      have hd_pos : 1 ≤ d := Nat.one_le_two_pow
      have hpow_eq : 2 ^ n = 2 ^ m * d := by
        rw [← pow_add, Nat.add_sub_of_le hmn]
      have hkd_le : k * d ≤ 2 ^ n := by rw [hpow_eq]; exact Nat.mul_le_mul_right d hkm
      refine ⟨k * d, Finset.mem_Icc.mpr ⟨Nat.mul_pos hk1 hd_pos, hkd_le⟩, ?_⟩
      have hidx1 : idx n (k * d) = ⟨k * d, Nat.lt_succ_of_le hkd_le⟩ :=
        Fin.ext (Nat.min_eq_left hkd_le)
      have hidx2 : idx m k = ⟨k, Nat.lt_succ_of_le hkm⟩ :=
        Fin.ext (Nat.min_eq_left hkm)
      have htime : (grid n (idx n (k * d)) : ℝ) = (grid m (idx m k) : ℝ) := by
        rw [hidx1, hidx2]
        change ((k * d : ℕ) : ℝ) / (2 : ℝ) ^ n * T = (k : ℝ) / (2 : ℝ) ^ m * T
        rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ m * (d : ℝ) by exact_mod_cast hpow_eq]
        push_cast
        have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
        have hd' : (d : ℝ) ≠ 0 := by positivity
        field_simp
      rwa [htime]
    have hunion : {ω | ∃ t ∈ Icc (0 : ℝ) T, 2 * u < |X t ω|} = ⋃ n : ℕ, G n := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, G, Finset.mem_Icc]
      constructor
      · rintro ⟨t, ⟨ht0, htT⟩, hgt⟩
        rcases eq_or_lt_of_le htT with ht_eq | htlt
        · refine ⟨0, 1, ⟨le_rfl, by simp⟩, ?_⟩
          have h1 : (grid 0 (idx 0 1) : ℝ) = t := by
            rw [ht_eq]
            change ((1 : ℕ) : ℝ) / (2 : ℝ) ^ 0 * T = T
            norm_num
          exact h1.symm ▸ hgt
        · let tt : ℝ≥0 := ⟨t, ht0⟩
          have hrc : ContinuousWithinAt (fun s : ℝ≥0 ↦ |X (s : ℝ) ω|) (Ioi tt) tt :=
            continuous_abs.continuousAt.comp_continuousWithinAt
              ((hX.isCadlag ω).isRightContinuous tt)
          obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hrc
            (|X t ω| - 2 * u) (sub_pos.mpr hgt)
          obtain ⟨n, hn⟩ := exists_nat_gt (T / min δ (T - t))
          have hpow_gt : T / min δ (T - t) < (2 : ℝ) ^ n :=
            hn.trans (by exact_mod_cast Nat.lt_two_pow_self)
          have hn_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hstep_lt : T / (2 : ℝ) ^ n < min δ (T - t) := by
            rw [div_lt_iff₀ hn_pos]
            have hmin_pos : 0 < min δ (T - t) := lt_min hδ (sub_pos.mpr htlt)
            rw [div_lt_iff₀ hmin_pos] at hpow_gt
            linarith
          let k : ℕ := ⌊t * (2 : ℝ) ^ n / T⌋₊ + 1
          have hk_gt : t < (k : ℝ) / (2 : ℝ) ^ n * T := by
            have h1 : t * (2 : ℝ) ^ n / T < (k : ℝ) := by
              dsimp [k]; push_cast; exact Nat.lt_floor_add_one _
            rw [div_lt_iff₀ hTpos] at h1
            rw [div_mul_eq_mul_div, lt_div_iff₀ hn_pos]
            linarith
          have hk_le_step : (k : ℝ) / (2 : ℝ) ^ n * T ≤ t + T / (2 : ℝ) ^ n := by
            have h1 : ((⌊t * (2 : ℝ) ^ n / T⌋₊ : ℝ)) ≤ t * (2 : ℝ) ^ n / T :=
              Nat.floor_le (by positivity)
            dsimp [k]; push_cast
            have h2 : ((⌊t * (2 : ℝ) ^ n / T⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n * T =
                ((⌊t * (2 : ℝ) ^ n / T⌋₊ : ℝ) * T) / (2 : ℝ) ^ n + T / (2 : ℝ) ^ n := by ring
            rw [h2]
            have h3 : (⌊t * (2 : ℝ) ^ n / T⌋₊ : ℝ) * T ≤ t * (2 : ℝ) ^ n := by
              rwa [le_div_iff₀ hTpos] at h1
            have h4 : (⌊t * (2 : ℝ) ^ n / T⌋₊ : ℝ) * T / (2 : ℝ) ^ n ≤ t := by
              rw [div_le_iff₀ hn_pos]; linarith
            linarith
          have hk_lt_T : (k : ℝ) / (2 : ℝ) ^ n * T < T := by
            linarith [lt_of_lt_of_le hstep_lt (min_le_right δ (T - t))]
          have hk_le_pow : k ≤ 2 ^ n := by
            have h1 : (k : ℝ) ≤ (2 : ℝ) ^ n := by
              have h2 : (k : ℝ) / (2 : ℝ) ^ n * T ≤ 1 * T := by linarith
              have h3 : (k : ℝ) / (2 : ℝ) ^ n ≤ 1 := le_of_mul_le_mul_right h2 hTpos
              rwa [div_le_one hn_pos] at h3
            exact_mod_cast h1
          let st : ℝ≥0 := grid n (idx n k)
          have hst_val : (st : ℝ) = (k : ℝ) / (2 : ℝ) ^ n * T := by
            have hidx : idx n k = ⟨k, Nat.lt_succ_of_le hk_le_pow⟩ :=
              Fin.ext (Nat.min_eq_left hk_le_pow)
            change (grid n (idx n k) : ℝ) = (k : ℝ) / (2 : ℝ) ^ n * T
            rw [hidx]
            rfl
          have hdist_lt : dist st tt < δ := by
            rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (by change t < (st : ℝ); linarith))]
            change (st : ℝ) - t < δ
            linarith [lt_of_lt_of_le hstep_lt (min_le_left δ (T - t))]
          have hval := hδ_lt (by change t < (st : ℝ); linarith) hdist_lt
          rw [Real.dist_eq] at hval
          have habs_diff : |X (st : ℝ) ω| - |X t ω| > -(|X t ω| - 2 * u) := by
            have h1 : |(|X (st : ℝ) ω| - |X t ω|)| < |X t ω| - 2 * u := hval
            have := neg_lt_of_abs_lt h1
            linarith
          refine ⟨n, k, ⟨Nat.le_add_left 1 _, hk_le_pow⟩, ?_⟩
          change 2 * u < |X (st : ℝ) ω|
          linarith
      · rintro ⟨n, k, ⟨_, hkm⟩, hgt⟩
        refine ⟨(grid n (idx n k) : ℝ), ⟨(grid n (idx n k)).2, ?_⟩, hgt⟩
        calc (grid n (idx n k) : ℝ) ≤ (grid n (Fin.last (2 ^ n)) : ℝ) :=
              NNReal.coe_le_coe.mpr (hgrid_mono n (Fin.le_last _))
          _ = T := hgrid_last n
    have htend := tendsto_measure_iUnion_atTop (μ := P) hG_mono
    rw [hunion]
    refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    have hgrid := levy_grid_maximal_ineq hX hsymm (grid n) (hgrid_mono n) (hgrid0 n) u
    rwa [hgrid_last n] at hgrid

/-- **Lévy's maximal inequality on `[0, 1]`**: for any symmetric real càdlàg Lévy process `X` and
any `u : ℝ`, `P {ω | 2 * u < ⨆ t : Icc (0 : ℝ) 1, ‖X t ω‖} ≤ 2 * P {ω | u < ‖X 1 ω‖}`. -/
theorem IsLevyProcess.measure_iSup_Icc_one_two_mul_lt_le_of_symm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X)
    (hsymm : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measure.map (fun ω ↦ -X t ω) P = Measure.map (X t) P)
    (u : ℝ) :
    P {ω | 2 * u < ⨆ t : Icc (0 : ℝ) 1, ‖X t ω‖} ≤ 2 * P {ω | u < ‖X 1 ω‖} := by
  have hsub : {ω | 2 * u < ⨆ t : Icc (0 : ℝ) 1, ‖X t ω‖} ⊆
      {ω | ∃ t ∈ Icc (0 : ℝ) 1, 2 * u < |X t ω|} := by
    intro ω (hω : 2 * u < ⨆ t : Icc (0 : ℝ) 1, ‖X t ω‖)
    by_contra hnot
    have hle : ⨆ t : Icc (0 : ℝ) 1, ‖X t ω‖ ≤ 2 * u :=
      ciSup_le fun t ↦ le_of_not_gt fun hgt ↦
        hnot ⟨t.1, t.2, by simpa [Real.norm_eq_abs] using hgt⟩
    linarith
  simpa [Real.norm_eq_abs] using (measure_mono hsub).trans
    (IsLevyProcess.measure_exists_Icc_two_mul_lt_le_of_symm hX hsymm zero_le_one u)

/-- Almost surely under `canonicalPureJumpLaw ν` (for symmetric `ν`), the sample paths of
`symmSmallJumpProcess ν` satisfy a quadratic growth bound
`|symmSmallJumpProcess ν t ω| ≤ C * (1 + t)²` for all `t ≥ 0`. -/
theorem ae_exists_poly_bound_symmSmallJumpProcess {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    (hsymm : ν.map Neg.neg = ν) :
    ∀ᵐ ω ∂canonicalPureJumpLaw ν,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → |symmSmallJumpProcess ν t ω| ≤ C * (1 + t) ^ 2 := by
  let _ := isProbabilityMeasure_canonicalPureJumpLaw hν
  let P := canonicalPureJumpLaw ν
  let X := symmSmallJumpProcess ν
  have hX := isLevyProcess_symmSmallJumpProcess hν
  let I : ℝ := ∫ x in Ioo (0 : ℝ) 1, x ^ 2 ∂ν
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  let E (n : ℕ) : Set (Measure (ℝ × ℝ)) :=
    {ω | ∃ t ∈ Icc (0 : ℝ) ((n : ℝ) + 1), 2 * ((n : ℝ) + 1) ^ 2 < |X t ω|}
  have hterm (n : ℕ) : P (E n) ≤ ENNReal.ofReal (8 * I * (((n : ℝ) + 1) ^ 3)⁻¹) := by
    let T : ℝ := (n : ℝ) + 1
    let u : ℝ := T ^ 2
    have hT : 0 < T := by positivity
    have hu : 0 < u := by positivity
    have hmax := IsLevyProcess.measure_exists_Icc_two_mul_lt_le_of_symm hX
      (fun t _ ↦ map_neg_symmSmallJumpProcess_eq hν hsymm t) hT.le u
    have hcheb : ENNReal.ofReal (u ^ 2) * P {ω | u < |X T ω|} ≤
        ∫⁻ ω, ‖X T ω‖ₑ ^ 2 ∂P := by
      have hsub : {ω | u < |X T ω|} ⊆ {ω | ENNReal.ofReal (u ^ 2) ≤ ‖X T ω‖ₑ ^ 2} := by
        intro ω (hω : u < |X T ω|)
        change ENNReal.ofReal (u ^ 2) ≤ ‖X T ω‖ₑ ^ 2
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by gcongr)
      exact (mul_le_mul_right (measure_mono hsub) _).trans
        (mul_meas_ge_le_lintegral₀ ((hX.measurable_eval hT.le).eNorm.pow_const 2).aemeasurable _)
    have hL2 := lintegral_enorm_sq_symmSmallJumpProcess_le hν hsymm hT.le
    have hprob_u : P {ω | u < |X T ω|} ≤ ENNReal.ofReal (4 * I * (T ^ 3)⁻¹) := by
      have hmul : ENNReal.ofReal (u ^ 2) * P {ω | u < |X T ω|} ≤ ENNReal.ofReal (4 * T * I) :=
        hcheb.trans hL2
      rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
      have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu
      have hmul' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hu2_pos.le,
        ENNReal.toReal_ofReal (by positivity)] at hmul'
      have hdiv : (P {ω | u < |X T ω|}).toReal * u ^ 2 ≤ (4 * I * (T ^ 3)⁻¹) * u ^ 2 := by
        dsimp only [u]
        have hT_ne : T ≠ 0 := hT.ne'
        calc (P {ω | u < |X T ω|}).toReal * (T ^ 2) ^ 2
            = (T ^ 2) ^ 2 * (P {ω | u < |X T ω|}).toReal := by ring
          _ ≤ 4 * T * I := hmul'
          _ = (4 * I * (T ^ 3)⁻¹) * (T ^ 2) ^ 2 := by field_simp
      exact le_of_mul_le_mul_right hdiv hu2_pos
    calc P (E n)
        ≤ 2 * P {ω | u < |X T ω|} := hmax
      _ ≤ 2 * ENNReal.ofReal (4 * I * (T ^ 3)⁻¹) := by gcongr
      _ = ENNReal.ofReal (8 * I * (((n : ℝ) + 1) ^ 3)⁻¹) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul zero_le_two]
          congr 1; dsimp [T]; ring
  have hsum_ne : ∑' n, P (E n) ≠ ∞ := by
    have hsumm_shift : Summable (fun n : ℕ ↦ 8 * I * (((n : ℝ) + 1) ^ 3)⁻¹) := by
      have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 3)⁻¹) :=
        (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num : 1 < 3)
      have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
        (summable_nat_add_iff 1).mpr hbase
      simpa using hshift.mul_left (8 * I)
    refine ne_of_lt ((tsum_le_tsum hterm).trans_lt ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_shift]
    exact ENNReal.ofReal_lt_top
  filter_upwards [show ∀ᵐ ω ∂P, ω ∉ limsup E atTop by
    rw [ae_iff]
    simpa only [Classical.not_not, Set.ofPred_mem_eq] using
      measure_limsup_atTop_eq_zero hsum_ne] with ω hω
  rw [mem_limsup_iff_frequently_mem, Filter.not_frequently, Filter.eventually_atTop] at hω
  obtain ⟨K, hK⟩ := hω
  obtain ⟨M, hM⟩ := (isBounded_image_Iic_of_isCadlag (hX.isCadlag ω)
    ⟨(K : ℝ), Nat.cast_nonneg K⟩).exists_norm_le
  let C : ℝ := max (max M 2) 0
  refine ⟨C, le_max_right _ _, fun t ht ↦ ?_⟩
  rcases le_or_gt t (K : ℝ) with htK | htK
  · have hM_le : |X t ω| ≤ M := by
      simpa [Real.norm_eq_abs] using hM (X t ω) ⟨⟨t, ht⟩, htK, rfl⟩
    have h1t : (1 : ℝ) ≤ (1 + t) ^ 2 := by nlinarith
    calc |X t ω| ≤ M := hM_le
      _ ≤ max M 2 := le_max_left _ _
      _ ≤ C := le_max_left _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (1 + t) ^ 2 := mul_le_mul_of_nonneg_left h1t (le_max_right _ _)
  · let n : ℕ := ⌊t⌋₊
    have hKn : K ≤ n := Nat.le_floor htK.le
    have hnt : (n : ℝ) ≤ t := Nat.floor_le ht
    have htn1 : t ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one t).le
    have hnot : ¬ (2 * ((n : ℝ) + 1) ^ 2 < |X t ω|) := fun hgt ↦
      hK n hKn ⟨t, ⟨ht, htn1⟩, hgt⟩
    push Not at hnot
    have h2C : (2 : ℝ) ≤ C := (le_max_right M 2).trans (le_max_left _ _)
    have hn1_le : (n : ℝ) + 1 ≤ 1 + t := by linarith
    calc |X t ω| ≤ 2 * ((n : ℝ) + 1) ^ 2 := hnot
      _ ≤ C * ((n : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_right h2C (sq_nonneg _)
      _ ≤ C * (1 + t) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
          exact pow_le_pow_left₀ (by positivity) hn1_le 2

/-- **Almost-sure temperedness of the symmetric small-jump process**: when `ν` is a symmetric real
Lévy measure, the half-line distribution of `symmSmallJumpProcess ν` is tempered almost surely
under `canonicalPureJumpLaw ν`. -/
theorem ae_isTemperedDistribution_symmSmallJumpProcess {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    (hsymm : ν.map Neg.neg = ν) :
    ∀ᵐ ω ∂canonicalPureJumpLaw ν,
      IsTemperedDistribution (cadlagHalfLineDistribution (fun t ↦ symmSmallJumpProcess ν t ω)) := by
  filter_upwards [ae_exists_poly_bound_symmSmallJumpProcess hν hsymm] with ω ⟨C, _, hbound⟩
  exact isTemperedDistribution_cadlagHalfLineDistribution_of_poly_bound
    ((isLevyProcess_symmSmallJumpProcess hν).isCadlag ω) (p := 2) hbound

end LevyMaximalInequality

end PaperLib.ProbabilityTheory
