module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.Equidistribution
public import PaperLib.Analysis.LectureErgodicTransformations.Mixing

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Strong Mixing, Ergodicity, and Exact First Moments of Generalised Gauss Measures

This module builds on the quantitative Generalised Gauss–Kuzmin equidistribution bounds of
`PaperLib.Algebra.GeneralisedGaussKuzmin.Equidistribution` to establish the ergodic-theoretic
mixing hierarchy and exact first moments of the generalised Gauss dynamical systems
`(ℝ, genGaussMeasure N, genGaussMap N)` (`1 ≤ N`) and the classical Gauss map
`(ℝ, gaussMeasure, gaussMap)`:

- Bochner integration and integrability bridges identifying `∫ x, f x ∂genGaussMeasure α` with the
  weighted Lebesgue integral `∫ x in [0, 1], genGaussDensity α x • f x` for every `0 < α`.
- Quantitative exponential decay of correlations between a Lipschitz observable `u` on `[0, 1]` and
  a bounded Borel measurable observable `v` (or any Borel set `A`), at the explicit geometric rate
  `genKuzminRate N ^ n` (`(23 / 24) ^ n` at `N = 1`).
- Strong mixing (`MeasureTheory.IsStronglyMixing`), weak mixing (`MeasureTheory.IsWeaklyMixing`),
  and ergodicity (`Ergodic`) of `genGaussMap N` on `genGaussMeasure N` for every integer `1 ≤ N`,
  together with `ℝ`-valued and `ℝ≥0∞`-valued asymptotic independence of Borel sets and classical
  `N = 1` specializations for `gaussMap` and `gaussMeasure`.
- Exact first moment `∫ x, x ∂genGaussMeasure α = 1 / Real.log (1 + 1 / α) - α` for every real
  `0 < α`, specializing at `N = 1` to `∫ x, x ∂gaussMeasure = 1 / Real.log 2 - 1 ∈ (0, 1 / 2)` and
  the strictly negative centered affine mean `∫ x, (2 * x - 1) ∂gaussMeasure = 2 / Real.log 2 - 3`.
- Non-vacuity and sharpness witnesses showing that the identity map `id` (despite preserving
  `gaussMeasure`) and the degenerate scale `genGaussMap 0` both fail ergodicity and strong mixing
  on `gaussMeasure`.

## Main declarations

- `GenContFract.integral_genGaussMeasure`, `GenContFract.integral_genGaussMeasure_real`,
  `GenContFract.setIntegral_genGaussMeasure_real`, `GenContFract.integral_gaussMeasure`,
  `GenContFract.integral_gaussMeasure_real`,
  `GenContFract.integrable_genGaussMeasure_of_continuousOn`: Bochner integration and integrability
  bridges for `genGaussMeasure α` (`0 < α`) and `gaussMeasure`.
- `GenContFract.abs_integral_comp_iterate_genGaussMap_mul_sub_le`,
  `GenContFract.abs_setIntegral_preimage_iterate_genGaussMap_measure_sub_le`,
  `GenContFract.abs_integral_comp_iterate_gaussMap_mul_sub_le`: quantitative exponential decay of
  correlations at rate `genKuzminRate N ^ n` (`(23 / 24) ^ n` at `N = 1`).
- `GenContFract.isStronglyMixing_genGaussMap`, `GenContFract.isWeaklyMixing_genGaussMap`,
  `GenContFract.ergodic_genGaussMap`,
  `GenContFract.tendsto_genGaussMeasure_real_inter_preimage_iterate`,
  `GenContFract.tendsto_genGaussMeasure_inter_preimage_iterate`,
  `GenContFract.isStronglyMixing_gaussMap`, `GenContFract.isWeaklyMixing_gaussMap`,
  `GenContFract.ergodic_gaussMap`,
  `GenContFract.tendsto_gaussMeasure_real_inter_preimage_iterate`,
  `GenContFract.tendsto_gaussMeasure_inter_preimage_iterate`: strong mixing, weak mixing,
  ergodicity, and Borel-set asymptotic independence for `genGaussMap N` (`1 ≤ N`) and `gaussMap`.
- `GenContFract.integral_id_genGaussMeasure_of_pos`, `GenContFract.integral_id_genGaussMeasure`,
  `GenContFract.integral_id_gaussMeasure`, `GenContFract.integral_id_gaussMeasure_pos`,
  `GenContFract.integral_id_gaussMeasure_lt_half`, `GenContFract.integral_id_gaussMeasure_ne_half`,
  `GenContFract.integral_two_mul_sub_one_gaussMeasure`,
  `GenContFract.integral_two_mul_sub_one_gaussMeasure_neg`,
  `GenContFract.integral_two_mul_sub_one_gaussMeasure_ne_zero`: exact first moments and strict
  inequalities for `genGaussMeasure α` (`0 < α`) and `gaussMeasure`.
- `GenContFract.not_ergodic_id_gaussMeasure`,
  `GenContFract.not_ergodic_zero_genGaussMap_gaussMeasure`,
  `GenContFract.exists_ergodic_gaussMeasure_and_not`,
  `GenContFract.exists_isStronglyMixing_gaussMeasure_and_not`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GenContFract

section IntegrationBridge

/-- Bochner integration against `genGaussMeasure α` (`0 < α`) reduces to weighted Lebesgue
integration against `genGaussDensity α` over `[0, 1]`. -/
theorem integral_genGaussMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : 0 < α) (f : ℝ → E) :
    ∫ x, f x ∂genGaussMeasure α = ∫ x in Icc (0 : ℝ) 1, genGaussDensity α x • f x := by
  rw [genGaussMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_genGaussDensity α).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (genGaussDensity_nonneg hα hx.1)]

/-- Real-valued Bochner integration against `genGaussMeasure α` (`0 < α`) as a weighted Lebesgue
integral over `[0, 1]`. -/
theorem integral_genGaussMeasure_real {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) :
    ∫ x, f x ∂genGaussMeasure α = ∫ x in Icc (0 : ℝ) 1, f x * genGaussDensity α x := by
  rw [integral_genGaussMeasure hα]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Real-valued set integration against `genGaussMeasure α` (`0 < α`) over a Borel set `S`. -/
theorem setIntegral_genGaussMeasure_real {α : ℝ} (hα : 0 < α) {S : Set ℝ} (hS : MeasurableSet S)
    (f : ℝ → ℝ) :
    ∫ x in S, f x ∂genGaussMeasure α = ∫ x in S ∩ Icc (0 : ℝ) 1, f x * genGaussDensity α x := by
  rw [← integral_indicator hS, integral_genGaussMeasure_real hα]
  have hind : (fun x ↦ S.indicator f x * genGaussDensity α x) =
      S.indicator (fun x ↦ f x * genGaussDensity α x) := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [hind, setIntegral_indicator hS, inter_comm]

/-- Bochner integration against the classical Gauss measure `gaussMeasure` as a weighted Lebesgue
integral against `gaussDensity` over `[0, 1]`. -/
theorem integral_gaussMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂gaussMeasure = ∫ x in Icc (0 : ℝ) 1, gaussDensity x • f x := by
  rw [gaussMeasure_def, integral_genGaussMeasure zero_lt_one f]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by rw [gaussDensity_def]

/-- Real-valued Bochner integration against `gaussMeasure` over `[0, 1]`. -/
theorem integral_gaussMeasure_real (f : ℝ → ℝ) :
    ∫ x, f x ∂gaussMeasure = ∫ x in Icc (0 : ℝ) 1, f x * gaussDensity x := by
  rw [gaussMeasure_def, integral_genGaussMeasure_real zero_lt_one f]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by rw [gaussDensity_def]

/-- Every function continuous on `[0, 1]` is integrable with respect to `genGaussMeasure α`
(`0 < α`). -/
theorem integrable_genGaussMeasure_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {α : ℝ} (hα : 0 < α) {f : ℝ → E} (hf : ContinuousOn f (Icc 0 1)) :
    Integrable f (genGaussMeasure α) := by
  have : IsProbabilityMeasure (genGaussMeasure α) := isProbabilityMeasure_genGaussMeasure hα
  have hmeas : AEStronglyMeasurable f (genGaussMeasure α) := by
    rw [genGaussMeasure_def]
    exact (hf.aestronglyMeasurable measurableSet_Icc).mono_ac (withDensity_absolutelyContinuous _ _)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine Integrable.of_bound hmeas M ?_
  have hae : ∀ᵐ x ∂genGaussMeasure α, x ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    exact genGaussMeasure_compl_Icc α
  filter_upwards [hae] with x hx
  exact hM x hx

end IntegrationBridge

section CorrelationDecay

private lemma lipschitzOnWith_add_mul_mul_genGaussDensity {N : ℕ} (hN : 1 ≤ N) {K : ℝ≥0}
    {u : ℝ → ℝ} (hu : LipschitzOnWith K u (Icc 0 1)) :
    LipschitzOnWith (Real.toNNReal (genGaussNormConst (N : ℝ)) * K)
      (fun y ↦ ((N : ℝ) + y) * (u y * genGaussDensity (N : ℝ) y)) (Icc 0 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hEq : ∀ t ∈ Icc (0 : ℝ) 1,
      ((N : ℝ) + t) * (u t * genGaussDensity (N : ℝ) t) =
        genGaussNormConst (N : ℝ) * u t := fun t ht ↦ by
    have hNt : (N : ℝ) + t ≠ 0 := by linarith [ht.1]
    rw [genGaussDensity_def]
    field_simp
  rw [hEq x hx, hEq y hy, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_pos (genGaussNormConst_pos hNpos), NNReal.coe_mul,
    Real.coe_toNNReal _ (genGaussNormConst_pos hNpos).le]
  have hlip : |u x - u y| ≤ (K : ℝ) * |x - y| := by
    simpa only [Real.dist_eq] using hu.dist_le_mul x hx y hy
  calc
    genGaussNormConst (N : ℝ) * |u x - u y|
        ≤ genGaussNormConst (N : ℝ) * ((K : ℝ) * |x - y|) :=
          mul_le_mul_of_nonneg_left hlip (genGaussNormConst_pos hNpos).le
    _ = genGaussNormConst (N : ℝ) * (K : ℝ) * dist x y := by rw [Real.dist_eq, mul_assoc]

/-- **Quantitative Exponential Decay of Correlations**: for `1 ≤ N`, `n : ℕ`, any `K`-Lipschitz
observable `u` on `[0, 1]`, and any Borel measurable observable `v` bounded on `[0, 1]`,
`|(∫ y, v ((genGaussMap N)^[n] y) * u y ∂genGaussMeasure N) - (∫ v ∂genGaussMeasure N) *
(∫ u ∂genGaussMeasure N)| ≤ genKuzminRate N ^ n * K * ∫ |v| ∂genGaussMeasure N`. -/
theorem abs_integral_comp_iterate_genGaussMap_mul_sub_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {K : ℝ≥0} {u v : ℝ → ℝ} {Mv : ℝ}
    (hu : LipschitzOnWith K u (Icc 0 1))
    (hv_meas : Measurable v) (hv_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |v x| ≤ Mv) :
    |(∫ y, v ((genGaussMap (N : ℝ))^[n] y) * u y ∂genGaussMeasure (N : ℝ)) -
        (∫ x, v x ∂genGaussMeasure (N : ℝ)) * ∫ y, u y ∂genGaussMeasure (N : ℝ)| ≤
      genKuzminRate N ^ n * (K : ℝ) * ∫ x, |v x| ∂genGaussMeasure (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let f : ℝ → ℝ := fun y ↦ u y * genGaussDensity (N : ℝ) y
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    hu.continuousOn.mul (continuousOn_genGaussDensity_unit hNpos)
  have hf_lip := lipschitzOnWith_add_mul_mul_genGaussDensity hN hu
  have hLHS :
      (∫ y, v ((genGaussMap (N : ℝ))^[n] y) * u y ∂genGaussMeasure (N : ℝ)) =
        ∫ x in Icc (0 : ℝ) 1, v x * ((genGaussTransferOp N)^[n] f) x := by
    rw [integral_genGaussMeasure_real hNpos]
    have hassoc : (fun y ↦ v ((genGaussMap (N : ℝ))^[n] y) * u y * genGaussDensity (N : ℝ) y) =
        fun y ↦ v ((genGaussMap (N : ℝ))^[n] y) * f y := by
      ext y
      dsimp only [f]
      ring
    rw [hassoc]
    exact setIntegral_comp_iterate_genGaussMap_mul_of_continuousOn hN n hf_cont hv_meas hv_bdd
  have hProd :
      (∫ x, v x ∂genGaussMeasure (N : ℝ)) * (∫ y, u y ∂genGaussMeasure (N : ℝ)) =
        ∫ x in Icc (0 : ℝ) 1,
          v x * ((∫ y in Icc (0 : ℝ) 1, f y) * genGaussDensity (N : ℝ) x) := by
    rw [integral_genGaussMeasure_real hNpos, integral_genGaussMeasure_real hNpos,
      ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by ring
  have hLn_cont : ContinuousOn ((genGaussTransferOp N)^[n] f) (Icc 0 1) :=
    continuousOn_iterate_genGaussTransferOp hN n hf_cont
  have h1_int : IntegrableOn (fun x ↦ v x * ((genGaussTransferOp N)^[n] f) x) (Icc 0 1) volume := by
    obtain ⟨ML, hML⟩ := isCompact_Icc.exists_bound_of_continuousOn hLn_cont
    refine Integrable.of_bound
      (hv_meas.aestronglyMeasurable.mul (hLn_cont.aestronglyMeasurable measurableSet_Icc))
      (Mv * ML) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hMLx : |((genGaussTransferOp N)^[n] f) x| ≤ ML := by
      simpa only [Real.norm_eq_abs] using hML x hx
    exact mul_le_mul (hv_bdd x hx) hMLx (abs_nonneg _) ((abs_nonneg _).trans (hv_bdd x hx))
  have h2_int :
      IntegrableOn (fun x ↦ v x * ((∫ y in Icc (0 : ℝ) 1, f y) * genGaussDensity (N : ℝ) x))
        (Icc 0 1) volume := by
    have hρc : ContinuousOn (fun x ↦ (∫ y in Icc (0 : ℝ) 1, f y) * genGaussDensity (N : ℝ) x)
        (Icc 0 1) := continuousOn_const.mul (continuousOn_genGaussDensity_unit hNpos)
    obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hρc
    refine Integrable.of_bound
      (hv_meas.aestronglyMeasurable.mul (hρc.aestronglyMeasurable measurableSet_Icc))
      (Mv * M2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hM2x : |(∫ y in Icc (0 : ℝ) 1, f y) * genGaussDensity (N : ℝ) x| ≤ M2 := by
      simpa only [Real.norm_eq_abs] using hM2 x hx
    exact mul_le_mul (hv_bdd x hx) hM2x (abs_nonneg _) ((abs_nonneg _).trans (hv_bdd x hx))
  have hvabs_int : IntegrableOn (fun x ↦ |v x| * genGaussDensity (N : ℝ) x) (Icc 0 1) volume := by
    obtain ⟨Mρ, hMρ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_genGaussDensity_unit hNpos)
    refine Integrable.of_bound
      ((continuous_abs.measurable.comp hv_meas).aestronglyMeasurable.mul
        ((continuousOn_genGaussDensity_unit hNpos).aestronglyMeasurable measurableSet_Icc))
      (Mv * Mρ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    have hMρx : |genGaussDensity (N : ℝ) x| ≤ Mρ := by
      simpa only [Real.norm_eq_abs] using hMρ x hx
    exact mul_le_mul (hv_bdd x hx) hMρx (abs_nonneg _) ((abs_nonneg _).trans (hv_bdd x hx))
  rw [hLHS, hProd, ← integral_sub h1_int h2_int, integral_genGaussMeasure_real hNpos]
  calc
    |∫ x in Icc (0 : ℝ) 1,
        (v x * ((genGaussTransferOp N)^[n] f) x -
          v x * ((∫ y in Icc (0 : ℝ) 1, f y) * genGaussDensity (N : ℝ) x))|
        ≤ ∫ x in Icc (0 : ℝ) 1,
            |v x * ((genGaussTransferOp N)^[n] f) x -
              v x * ((∫ y in Icc (0 : ℝ) 1, f y) * genGaussDensity (N : ℝ) x)| :=
          abs_integral_le_integral_abs
    _ ≤ ∫ x in Icc (0 : ℝ) 1,
            (genKuzminRate N ^ n * (K : ℝ)) * (|v x| * genGaussDensity (N : ℝ) x) := by
          refine setIntegral_mono_on (h1_int.sub' h2_int).abs
            (hvabs_int.const_mul (genKuzminRate N ^ n * (K : ℝ))) measurableSet_Icc fun x hx ↦ ?_
          rw [← mul_sub, abs_mul]
          have hpt := abs_iterate_genGaussTransferOp_sub_density_le hN n hf_lip hx
          have hrhs :
              genKuzminRate N ^ n *
                  ((Real.toNNReal (genGaussNormConst (N : ℝ)) * K : ℝ≥0) : ℝ) /
                  ((N : ℝ) + x) =
                genKuzminRate N ^ n * (K : ℝ) * genGaussDensity (N : ℝ) x := by
            rw [NNReal.coe_mul, Real.coe_toNNReal _ (genGaussNormConst_pos hNpos).le,
              genGaussDensity_def]
            ring
          rw [hrhs] at hpt
          calc
            |v x| * |((genGaussTransferOp N)^[n] f) x -
                (∫ y in Icc (0 : ℝ) 1, f y) * genGaussDensity (N : ℝ) x|
                ≤ |v x| * (genKuzminRate N ^ n * (K : ℝ) * genGaussDensity (N : ℝ) x) :=
                  mul_le_mul_of_nonneg_left hpt (abs_nonneg _)
            _ = (genKuzminRate N ^ n * (K : ℝ)) * (|v x| * genGaussDensity (N : ℝ) x) := by ring
    _ = genKuzminRate N ^ n * (K : ℝ) *
          ∫ x in Icc (0 : ℝ) 1, |v x| * genGaussDensity (N : ℝ) x :=
          integral_const_mul _ _

/-- **Quantitative Borel-Set vs. Lipschitz-Observable Decorrelation**: for `1 ≤ N`, `n : ℕ`, any
Borel set `A`, and any `K`-Lipschitz function `u` on `[0, 1]`,
`|(∫ y in (genGaussMap N)^[n] ⁻¹' A, u y ∂genGaussMeasure N) - (genGaussMeasure N).real A *
∫ y, u y ∂genGaussMeasure N| ≤ genKuzminRate N ^ n * K * (genGaussMeasure N).real A`. -/
theorem abs_setIntegral_preimage_iterate_genGaussMap_measure_sub_le {N : ℕ} (hN : 1 ≤ N)
    (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) {K : ℝ≥0} {u : ℝ → ℝ}
    (hu : LipschitzOnWith K u (Icc 0 1)) :
    |(∫ y in (genGaussMap (N : ℝ))^[n] ⁻¹' A, u y ∂genGaussMeasure (N : ℝ)) -
        (genGaussMeasure (N : ℝ)).real A * ∫ y, u y ∂genGaussMeasure (N : ℝ)| ≤
      genKuzminRate N ^ n * (K : ℝ) * (genGaussMeasure (N : ℝ)).real A := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have : IsProbabilityMeasure (genGaussMeasure (N : ℝ)) :=
    isProbabilityMeasure_genGaussMeasure hNpos
  have hv_meas : Measurable (A.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hA
  have hv_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |A.indicator (1 : ℝ → ℝ) x| ≤ 1 := fun x _ ↦ by
    by_cases hx : x ∈ A <;> simp [hx]
  have hcor := abs_integral_comp_iterate_genGaussMap_mul_sub_le hN n hu hv_meas hv_bdd
  have hpre : (fun y ↦ A.indicator (1 : ℝ → ℝ) ((genGaussMap (N : ℝ))^[n] y) * u y) =
      ((genGaussMap (N : ℝ))^[n] ⁻¹' A).indicator u := by
    ext y
    by_cases hy : (genGaussMap (N : ℝ))^[n] y ∈ A <;> simp [hy]
  have hint_ind : (∫ x, A.indicator (1 : ℝ → ℝ) x ∂genGaussMeasure (N : ℝ)) =
      (genGaussMeasure (N : ℝ)).real A := by
    rw [integral_indicator_one hA]
  have hint_abs : (∫ x, |A.indicator (1 : ℝ → ℝ) x| ∂genGaussMeasure (N : ℝ)) =
      (genGaussMeasure (N : ℝ)).real A := by
    have habs : (fun x ↦ |A.indicator (1 : ℝ → ℝ) x|) = A.indicator (1 : ℝ → ℝ) := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx]
    rw [habs, hint_ind]
  rw [hpre, integral_indicator (hA.preimage ((measurable_genGaussMap (N : ℝ)).iterate n)),
    hint_ind, hint_abs] at hcor
  exact hcor

/-- Classical `N = 1` specialization of `abs_integral_comp_iterate_genGaussMap_mul_sub_le` with
explicit exponential decay rate `(23 / 24) ^ n`. -/
theorem abs_integral_comp_iterate_gaussMap_mul_sub_le (n : ℕ) {K : ℝ≥0} {u v : ℝ → ℝ} {Mv : ℝ}
    (hu : LipschitzOnWith K u (Icc 0 1))
    (hv_meas : Measurable v) (hv_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |v x| ≤ Mv) :
    |(∫ y, v ((gaussMap : ℝ → ℝ)^[n] y) * u y ∂gaussMeasure) -
        (∫ x, v x ∂gaussMeasure) * ∫ y, u y ∂gaussMeasure| ≤
      (23 / 24 : ℝ) ^ n * (K : ℝ) * ∫ x, |v x| ∂gaussMeasure := by
  have hm : (gaussMap : ℝ → ℝ) = genGaussMap ((1 : ℕ) : ℝ) := by
    ext x; rw [gaussMap_def, Nat.cast_one]
  have hμ : gaussMeasure = genGaussMeasure ((1 : ℕ) : ℝ) := by
    rw [gaussMeasure_def, Nat.cast_one]
  rw [hm, hμ, ← genKuzminRate_one]
  exact abs_integral_comp_iterate_genGaussMap_mul_sub_le le_rfl n hu hv_meas hv_bdd

end CorrelationDecay

section MixingAndErgodicity

/-- Piecewise-linear Lipschitz inner approximant of `Ioc a b` supported inside `(a, b)` with
transition ramp width `δ > 0`. -/
private noncomputable def intervalInnerApprox (a b δ x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - a) / δ) ((b - x) / δ)))

private lemma intervalInnerApprox_nonneg (a b δ x : ℝ) :
    0 ≤ intervalInnerApprox a b δ x :=
  le_max_left _ _

private lemma intervalInnerApprox_le_one (a b δ x : ℝ) :
    intervalInnerApprox a b δ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma intervalInnerApprox_le_indicator {a b δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    intervalInnerApprox a b δ x ≤ (Ioc a b).indicator (1 : ℝ → ℝ) x := by
  by_cases hx : x ∈ Ioc a b
  · rw [indicator_of_mem hx, Pi.one_apply]
    exact intervalInnerApprox_le_one a b δ x
  · rw [indicator_of_notMem hx]
    refine max_le le_rfl (min_le_of_right_le ?_)
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hxa | hbx
    · exact min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxa) hδ.le)
    · exact min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbx.le) hδ.le)

private lemma intervalInnerApprox_eq_one {a b δ x : ℝ} (hδ : 0 < δ)
    (h1 : a + δ ≤ x) (h2 : x ≤ b - δ) : intervalInnerApprox a b δ x = 1 := by
  have hleft : 1 ≤ (x - a) / δ := (one_le_div hδ).mpr (by linarith)
  have hright : 1 ≤ (b - x) / δ := (one_le_div hδ).mpr (by linarith)
  have hmin : min 1 (min ((x - a) / δ) ((b - x) / δ)) = 1 :=
    min_eq_left (le_min hleft hright)
  rw [intervalInnerApprox, hmin, max_eq_right zero_le_one]

private lemma lipschitzWith_intervalInnerApprox (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal δ⁻¹) (intervalInnerApprox a b δ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq, intervalInnerApprox, Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le)]
  have h1 : |(x - a) / δ - (y - a) / δ| = δ⁻¹ * |x - y| := by
    rw [← sub_div, show x - a - (y - a) = x - y by ring, abs_div, abs_of_pos hδ, div_eq_inv_mul]
  have h2 : |(b - x) / δ - (b - y) / δ| = δ⁻¹ * |x - y| := by
    rw [← sub_div, show b - x - (b - y) = -(x - y) by ring, abs_div, abs_neg, abs_of_pos hδ,
      div_eq_inv_mul]
  calc
    |max 0 (min 1 (min ((x - a) / δ) ((b - x) / δ))) -
        max 0 (min 1 (min ((y - a) / δ) ((b - y) / δ)))|
        ≤ max |(0 : ℝ) - 0|
            |min 1 (min ((x - a) / δ) ((b - x) / δ)) -
              min 1 (min ((y - a) / δ) ((b - y) / δ))| := abs_max_sub_max_le_max _ _ _ _
    _ = |min 1 (min ((x - a) / δ) ((b - x) / δ)) -
          min 1 (min ((y - a) / δ) ((b - y) / δ))| := by
          rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    _ ≤ max |(1 : ℝ) - 1|
            |min ((x - a) / δ) ((b - x) / δ) - min ((y - a) / δ) ((b - y) / δ)| :=
          abs_min_sub_min_le_max _ _ _ _
    _ = |min ((x - a) / δ) ((b - x) / δ) - min ((y - a) / δ) ((b - y) / δ)| := by
          rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    _ ≤ max |(x - a) / δ - (y - a) / δ| |(b - x) / δ - (b - y) / δ| :=
          abs_min_sub_min_le_max _ _ _ _
    _ = δ⁻¹ * |x - y| := by rw [h1, h2, max_self]

private lemma genGaussMeasure_real_Ioc_le {α c d : ℝ} (hα : 0 < α) (hcd : c ≤ d) :
    (genGaussMeasure α).real (Ioc c d) ≤ (genGaussNormConst α / α) * (d - c) := by
  rw [genGaussMeasure_real_apply hα measurableSet_Ioc]
  have hC : 0 ≤ genGaussNormConst α / α := div_nonneg (genGaussNormConst_pos hα).le hα.le
  calc
    ∫ t in Ioc c d ∩ Icc (0 : ℝ) 1, genGaussDensity α t
        ≤ ∫ _ in Ioc c d ∩ Icc (0 : ℝ) 1, genGaussNormConst α / α := by
          refine setIntegral_mono_on
            ((integrableOn_genGaussDensity_unit hα).mono_set inter_subset_right)
            (integrableOn_const ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne)
            (measurableSet_Ioc.inter measurableSet_Icc) fun t ht ↦ ?_
          rw [genGaussDensity_def]
          exact div_le_div_of_nonneg_left (genGaussNormConst_pos hα).le hα (by linarith [ht.2.1])
    _ = volume.real (Ioc c d ∩ Icc (0 : ℝ) 1) * (genGaussNormConst α / α) := by
          rw [setIntegral_const, smul_eq_mul]
    _ ≤ volume.real (Ioc c d) * (genGaussNormConst α / α) := by
          refine mul_le_mul_of_nonneg_right ?_ hC
          exact measureReal_mono inter_subset_left measure_Ioc_lt_top.ne
    _ = (genGaussNormConst α / α) * (d - c) := by
          rw [Real.volume_real_Ioc_of_le hcd, mul_comm]

private lemma integral_indicator_sub_intervalInnerApprox_le {α a b δ : ℝ} (hα : 0 < α)
    (hδ : 0 < δ) :
    ∫ x, ((Ioc a b).indicator (1 : ℝ → ℝ) x - intervalInnerApprox a b δ x) ∂genGaussMeasure α ≤
      2 * (genGaussNormConst α / α) * δ := by
  have : IsProbabilityMeasure (genGaussMeasure α) := isProbabilityMeasure_genGaussMeasure hα
  let E : Set ℝ := Ioc a (a + δ) ∪ Ioc (b - δ) b
  have hE : MeasurableSet E := measurableSet_Ioc.union measurableSet_Ioc
  have hpt : ∀ x : ℝ,
      (Ioc a b).indicator (1 : ℝ → ℝ) x - intervalInnerApprox a b δ x ≤
        E.indicator (1 : ℝ → ℝ) x := by
    intro x
    by_cases hxE : x ∈ E
    · rw [indicator_of_mem hxE, Pi.one_apply]
      have h1 : (Ioc a b).indicator (1 : ℝ → ℝ) x ≤ 1 := by
        by_cases hx : x ∈ Ioc a b <;> simp [hx]
      linarith [intervalInnerApprox_nonneg a b δ x]
    · rw [indicator_of_notMem hxE]
      by_cases hx : x ∈ Ioc a b
      · have hnot1 : x ∉ Ioc a (a + δ) := fun h ↦ hxE (Or.inl h)
        have hnot2 : x ∉ Ioc (b - δ) b := fun h ↦ hxE (Or.inr h)
        have haδ : a + δ ≤ x := by
          rw [mem_Ioc, not_and_or, not_lt, not_le] at hnot1
          rcases hnot1 with h | h
          · linarith [hx.1]
          · exact h.le
        have hbδ : x ≤ b - δ := by
          rw [mem_Ioc, not_and_or, not_lt, not_le] at hnot2
          rcases hnot2 with h | h
          · exact h
          · linarith [hx.2]
        rw [indicator_of_mem hx, Pi.one_apply, intervalInnerApprox_eq_one hδ haδ hbδ, sub_self]
      · have h0 : intervalInnerApprox a b δ x = 0 :=
          le_antisymm
            ((intervalInnerApprox_le_indicator hδ x).trans (by rw [indicator_of_notMem hx]))
            (intervalInnerApprox_nonneg a b δ x)
        rw [indicator_of_notMem hx, h0, sub_self]
  have hint_ind : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) (genGaussMeasure α) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have hint_u : Integrable (intervalInnerApprox a b δ) (genGaussMeasure α) :=
    integrable_genGaussMeasure_of_continuousOn hα
      (lipschitzWith_intervalInnerApprox a b hδ).continuous.continuousOn
  have hint_E : Integrable (E.indicator (1 : ℝ → ℝ)) (genGaussMeasure α) :=
    (integrable_const (1 : ℝ)).indicator hE
  calc
    ∫ x, ((Ioc a b).indicator (1 : ℝ → ℝ) x - intervalInnerApprox a b δ x) ∂genGaussMeasure α
        ≤ ∫ x, E.indicator (1 : ℝ → ℝ) x ∂genGaussMeasure α :=
          integral_mono (hint_ind.sub hint_u) hint_E hpt
    _ = (genGaussMeasure α).real E := integral_indicator_one hE
    _ ≤ (genGaussMeasure α).real (Ioc a (a + δ)) + (genGaussMeasure α).real (Ioc (b - δ) b) :=
          measureReal_union_le _ _
    _ ≤ (genGaussNormConst α / α) * (a + δ - a) + (genGaussNormConst α / α) * (b - (b - δ)) :=
          add_le_add (genGaussMeasure_real_Ioc_le hα (by linarith))
            (genGaussMeasure_real_Ioc_le hα (by linarith))
    _ = 2 * (genGaussNormConst α / α) * δ := by ring

private lemma tendsto_genGaussMeasure_real_preimage_iterate_inter_Ioc {N : ℕ} (hN : 1 ≤ N)
    {A : Set ℝ} (hA : MeasurableSet A) (a b : ℝ) :
    Tendsto
      (fun n : ℕ ↦ (genGaussMeasure (N : ℝ)).real ((genGaussMap (N : ℝ))^[n] ⁻¹' A ∩ Ioc a b))
      atTop (𝓝 ((genGaussMeasure (N : ℝ)).real A * (genGaussMeasure (N : ℝ)).real (Ioc a b))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have : IsProbabilityMeasure (genGaussMeasure (N : ℝ)) :=
    isProbabilityMeasure_genGaussMeasure hNpos
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := genGaussNormConst (N : ℝ) / (N : ℝ)
  have hC : 0 ≤ C := div_nonneg (genGaussNormConst_pos hNpos).le hNpos.le
  let δ : ℝ := ε / (8 * C + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let u : ℝ → ℝ := intervalInnerApprox a b δ
  have hu_lip : LipschitzOnWith (Real.toNNReal δ⁻¹) u (Icc 0 1) :=
    (lipschitzWith_intervalInnerApprox a b hδ).lipschitzOnWith
  have herr_small : 4 * C * δ < ε / 2 := by
    have hden : (0 : ℝ) < 8 * C + 1 := by positivity
    calc
      4 * C * δ = (4 * C / (8 * C + 1)) * ε := by dsimp only [δ]; ring
      _ < (1 / 2) * ε := by
            refine mul_lt_mul_of_pos_right ?_ hε
            rw [div_lt_div_iff₀ hden two_pos]
            linarith
      _ = ε / 2 := by ring
  have hpow : Tendsto (fun n : ℕ ↦ genKuzminRate N ^ n * δ⁻¹) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (genKuzminRate_nonneg N)
        (genKuzminRate_lt_one hN)).mul_const δ⁻¹
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hμA_le : (genGaussMeasure (N : ℝ)).real A ≤ 1 :=
    (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  have hint_ind : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) (genGaussMeasure (N : ℝ)) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have hint_u : Integrable u (genGaussMeasure (N : ℝ)) :=
    integrable_genGaussMeasure_of_continuousOn hNpos
      (lipschitzWith_intervalInnerApprox a b hδ).continuous.continuousOn
  have hpre_meas : MeasurableSet ((genGaussMap (N : ℝ))^[n] ⁻¹' A) :=
    hA.preimage ((measurable_genGaussMap (N : ℝ)).iterate n)
  have hint_inter :
      (genGaussMeasure (N : ℝ)).real ((genGaussMap (N : ℝ))^[n] ⁻¹' A ∩ Ioc a b) =
        ∫ y in (genGaussMap (N : ℝ))^[n] ⁻¹' A,
          (Ioc a b).indicator (1 : ℝ → ℝ) y ∂genGaussMeasure (N : ℝ) := by
    rw [setIntegral_indicator measurableSet_Ioc]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, inter_comm]
  have hμB : (genGaussMeasure (N : ℝ)).real (Ioc a b) =
      ∫ y, (Ioc a b).indicator (1 : ℝ → ℝ) y ∂genGaussMeasure (N : ℝ) :=
    (integral_indicator_one measurableSet_Ioc).symm
  have hsplit :
      (genGaussMeasure (N : ℝ)).real ((genGaussMap (N : ℝ))^[n] ⁻¹' A ∩ Ioc a b) -
          (genGaussMeasure (N : ℝ)).real A * (genGaussMeasure (N : ℝ)).real (Ioc a b) =
        (∫ y in (genGaussMap (N : ℝ))^[n] ⁻¹' A,
            ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂genGaussMeasure (N : ℝ)) +
          ((∫ y in (genGaussMap (N : ℝ))^[n] ⁻¹' A, u y ∂genGaussMeasure (N : ℝ)) -
            (genGaussMeasure (N : ℝ)).real A * ∫ y, u y ∂genGaussMeasure (N : ℝ)) -
          (genGaussMeasure (N : ℝ)).real A *
            ∫ y, ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂genGaussMeasure (N : ℝ) := by
    rw [hint_inter, hμB,
      integral_sub hint_ind.integrableOn hint_u.integrableOn,
      integral_sub hint_ind hint_u]
    ring
  have hdiff_nn : ∀ y, 0 ≤ (Ioc a b).indicator (1 : ℝ → ℝ) y - u y := fun y ↦
    sub_nonneg.mpr (intervalInnerApprox_le_indicator hδ y)
  have hdiff_int_le :
      ∫ y, ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂genGaussMeasure (N : ℝ) ≤ 2 * C * δ :=
    integral_indicator_sub_intervalInnerApprox_le hNpos hδ
  have hterm1 :
      |∫ y in (genGaussMap (N : ℝ))^[n] ⁻¹' A,
          ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂genGaussMeasure (N : ℝ)| ≤ 2 * C * δ := by
    have hnn : 0 ≤ ∫ y in (genGaussMap (N : ℝ))^[n] ⁻¹' A,
        ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂genGaussMeasure (N : ℝ) :=
      setIntegral_nonneg hpre_meas fun y _ ↦ hdiff_nn y
    rw [abs_of_nonneg hnn]
    exact (setIntegral_le_integral (hint_ind.sub hint_u) (ae_of_all _ hdiff_nn)).trans hdiff_int_le
  have hterm2 :
      |(∫ y in (genGaussMap (N : ℝ))^[n] ⁻¹' A, u y ∂genGaussMeasure (N : ℝ)) -
          (genGaussMeasure (N : ℝ)).real A * ∫ y, u y ∂genGaussMeasure (N : ℝ)| < ε / 2 := by
    have hcor := abs_setIntegral_preimage_iterate_genGaussMap_measure_sub_le hN n hA hu_lip
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le)] at hcor
    have hle : genKuzminRate N ^ n * δ⁻¹ * (genGaussMeasure (N : ℝ)).real A ≤
        genKuzminRate N ^ n * δ⁻¹ := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hμA_le (mul_nonneg (pow_nonneg (genKuzminRate_nonneg N) n)
          (inv_nonneg.mpr hδ.le))
    have hlt : genKuzminRate N ^ n * δ⁻¹ < ε / 2 := by
      have hdist := hN₀ n hn
      rw [Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self _).trans_lt hdist
    exact (hcor.trans hle).trans_lt hlt
  have hterm3 :
      |(genGaussMeasure (N : ℝ)).real A *
          ∫ y, ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂genGaussMeasure (N : ℝ)| ≤
        2 * C * δ := by
    have hnn : 0 ≤ ∫ y, ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂genGaussMeasure (N : ℝ) :=
      integral_nonneg hdiff_nn
    rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_nonneg hnn]
    calc
      (genGaussMeasure (N : ℝ)).real A *
          ∫ y, ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂genGaussMeasure (N : ℝ)
          ≤ 1 * (2 * C * δ) :=
            mul_le_mul hμA_le hdiff_int_le hnn zero_le_one
      _ = 2 * C * δ := one_mul _
  rw [hsplit]
  have htri1 := abs_sub
    ((∫ y in (genGaussMap (N : ℝ))^[n] ⁻¹' A,
        ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂genGaussMeasure (N : ℝ)) +
      ((∫ y in (genGaussMap (N : ℝ))^[n] ⁻¹' A, u y ∂genGaussMeasure (N : ℝ)) -
        (genGaussMeasure (N : ℝ)).real A * ∫ y, u y ∂genGaussMeasure (N : ℝ)))
    ((genGaussMeasure (N : ℝ)).real A *
      ∫ y, ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂genGaussMeasure (N : ℝ))
  have htri2 := abs_add_le
    (∫ y in (genGaussMap (N : ℝ))^[n] ⁻¹' A,
      ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂genGaussMeasure (N : ℝ))
    ((∫ y in (genGaussMap (N : ℝ))^[n] ⁻¹' A, u y ∂genGaussMeasure (N : ℝ)) -
      (genGaussMeasure (N : ℝ)).real A * ∫ y, u y ∂genGaussMeasure (N : ℝ))
  linarith

/-- **Strong Mixing of the Generalised Gauss Map**: for every integer `1 ≤ N`, the generalised
Gauss transformation `genGaussMap N` is strongly mixing with respect to its invariant probability
measure `genGaussMeasure N`. -/
theorem isStronglyMixing_genGaussMap {N : ℕ} (hN : 1 ≤ N) :
    IsStronglyMixing (genGaussMap (N : ℝ)) (genGaussMeasure (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have : IsProbabilityMeasure (genGaussMeasure (N : ℝ)) :=
    isProbabilityMeasure_genGaussMeasure hNpos
  let C : Set (Set ℝ) := {s : Set ℝ | ∃ u v : ℝ, u ≤ v ∧ s = Ioc u v}
  have hcov : ∃ D : Set (Set ℝ), D.Countable ∧ D ⊆ C ∧
      genGaussMeasure (N : ℝ) (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Ioc (-1 : ℝ) 1}, countable_singleton _,
      singleton_subset_iff.mpr ⟨-1, 1, by norm_num, rfl⟩, ?_⟩
    rw [sUnion_singleton]
    refine measure_mono_null (compl_subset_compl.mpr ?_) (genGaussMeasure_compl_Icc (N : ℝ))
    intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom C := by
    refine BorelSpace.measurable_eq.trans ((borel_eq_generateFrom_Ioc_le ℝ).trans ?_)
    congr 1
    ext s
    simp only [C, mem_ofPred_eq, eq_comm]
  refine IsStronglyMixing.of_generateFrom_isSetSemiring (C := C)
    (measurePreserving_genGaussMap hN) IsSetSemiring.Ioc hcov hgen ?_
  rintro A B ⟨a₁, b₁, _, rfl⟩ ⟨a₂, b₂, _, rfl⟩
  simpa only [probReal_univ, mul_one] using
    tendsto_genGaussMeasure_real_preimage_iterate_inter_Ioc hN measurableSet_Ioc a₂ b₂

/-- **Weak Mixing of the Generalised Gauss Map**: for every integer `1 ≤ N`, `genGaussMap N` is
weakly mixing with respect to `genGaussMeasure N`. -/
theorem isWeaklyMixing_genGaussMap {N : ℕ} (hN : 1 ≤ N) :
    IsWeaklyMixing (genGaussMap (N : ℝ)) (genGaussMeasure (N : ℝ)) :=
  (isStronglyMixing_genGaussMap hN).isWeaklyMixing

/-- **Ergodicity of the Generalised Gauss Map**: for every integer `1 ≤ N`, `genGaussMap N` is
ergodic with respect to `genGaussMeasure N`. -/
theorem ergodic_genGaussMap {N : ℕ} (hN : 1 ≤ N) :
    Ergodic (genGaussMap (N : ℝ)) (genGaussMeasure (N : ℝ)) :=
  (isStronglyMixing_genGaussMap hN).ergodic

/-- Real-valued asymptotic independence of Borel sets under iterates of `genGaussMap N` (`1 ≤ N`):
`(genGaussMeasure N).real (A ∩ (genGaussMap N)^[n] ⁻¹' B) →
(genGaussMeasure N).real A * (genGaussMeasure N).real B`. -/
theorem tendsto_genGaussMeasure_real_inter_preimage_iterate {N : ℕ} (hN : 1 ≤ N)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto
      (fun n : ℕ ↦ (genGaussMeasure (N : ℝ)).real (A ∩ (genGaussMap (N : ℝ))^[n] ⁻¹' B))
      atTop (𝓝 ((genGaussMeasure (N : ℝ)).real A * (genGaussMeasure (N : ℝ)).real B)) := by
  have : IsProbabilityMeasure (genGaussMeasure (N : ℝ)) :=
    isProbabilityMeasure_genGaussMeasure (Nat.cast_pos.mpr hN)
  have h := ((isStronglyMixing_prob_iff).mp (isStronglyMixing_genGaussMap hN)).2 hB hA
  simpa only [inter_comm, mul_comm] using h

/-- Extended-nonnegative (`ℝ≥0∞`) asymptotic independence of Borel sets under iterates of
`genGaussMap N` (`1 ≤ N`): `genGaussMeasure N (A ∩ (genGaussMap N)^[n] ⁻¹' B) →
genGaussMeasure N A * genGaussMeasure N B`. -/
theorem tendsto_genGaussMeasure_inter_preimage_iterate {N : ℕ} (hN : 1 ≤ N)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto
      (fun n : ℕ ↦ genGaussMeasure (N : ℝ) (A ∩ (genGaussMap (N : ℝ))^[n] ⁻¹' B))
      atTop (𝓝 (genGaussMeasure (N : ℝ) A * genGaussMeasure (N : ℝ) B)) := by
  have : IsProbabilityMeasure (genGaussMeasure (N : ℝ)) :=
    isProbabilityMeasure_genGaussMeasure (Nat.cast_pos.mpr hN)
  have h := (ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_genGaussMeasure_real_inter_preimage_iterate hN hA hB)
  have hfn :
      (fun n : ℕ ↦
        ENNReal.ofReal
          ((genGaussMeasure (N : ℝ)).real (A ∩ (genGaussMap (N : ℝ))^[n] ⁻¹' B))) =
        fun n : ℕ ↦ genGaussMeasure (N : ℝ) (A ∩ (genGaussMap (N : ℝ))^[n] ⁻¹' B) := by
    ext n
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hlim :
      ENNReal.ofReal ((genGaussMeasure (N : ℝ)).real A * (genGaussMeasure (N : ℝ)).real B) =
        genGaussMeasure (N : ℝ) A * genGaussMeasure (N : ℝ) B := by
    rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simpa only [Function.comp_def, hfn, hlim] using h

/-- **Strong Mixing of the Classical Gauss Map**: `gaussMap` is strongly mixing with respect to
`gaussMeasure`. -/
theorem isStronglyMixing_gaussMap : IsStronglyMixing (gaussMap : ℝ → ℝ) gaussMeasure := by
  have hm : (gaussMap : ℝ → ℝ) = genGaussMap ((1 : ℕ) : ℝ) := by
    ext x; rw [gaussMap_def, Nat.cast_one]
  have hμ : gaussMeasure = genGaussMeasure ((1 : ℕ) : ℝ) := by
    rw [gaussMeasure_def, Nat.cast_one]
  rw [hm, hμ]
  exact isStronglyMixing_genGaussMap le_rfl

/-- **Weak Mixing of the Classical Gauss Map**: `gaussMap` is weakly mixing with respect to
`gaussMeasure`. -/
theorem isWeaklyMixing_gaussMap : IsWeaklyMixing (gaussMap : ℝ → ℝ) gaussMeasure :=
  isStronglyMixing_gaussMap.isWeaklyMixing

/-- **Ergodicity of the Classical Gauss Map**: `gaussMap` is ergodic with respect to
`gaussMeasure`. -/
theorem ergodic_gaussMap : Ergodic (gaussMap : ℝ → ℝ) gaussMeasure :=
  isStronglyMixing_gaussMap.ergodic

/-- Real-valued asymptotic independence of Borel sets under iterates of `gaussMap`. -/
theorem tendsto_gaussMeasure_real_inter_preimage_iterate {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ ↦ gaussMeasure.real (A ∩ (gaussMap : ℝ → ℝ)^[n] ⁻¹' B))
      atTop (𝓝 (gaussMeasure.real A * gaussMeasure.real B)) := by
  have h := ((isStronglyMixing_prob_iff).mp isStronglyMixing_gaussMap).2 hB hA
  simpa only [inter_comm, mul_comm] using h

/-- Extended-nonnegative (`ℝ≥0∞`) asymptotic independence of Borel sets under iterates of
`gaussMap`. -/
theorem tendsto_gaussMeasure_inter_preimage_iterate {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ ↦ gaussMeasure (A ∩ (gaussMap : ℝ → ℝ)^[n] ⁻¹' B))
      atTop (𝓝 (gaussMeasure A * gaussMeasure B)) := by
  have hm : (gaussMap : ℝ → ℝ) = genGaussMap ((1 : ℕ) : ℝ) := by
    ext x; rw [gaussMap_def, Nat.cast_one]
  have hμ : gaussMeasure = genGaussMeasure ((1 : ℕ) : ℝ) := by
    rw [gaussMeasure_def, Nat.cast_one]
  rw [hm, hμ]
  exact tendsto_genGaussMeasure_inter_preimage_iterate le_rfl hA hB

end MixingAndErgodicity

section FirstMoments

/-- **Exact First Moment of the Generalised Gauss Measure**: for every positive real scale `0 < α`,
`∫ x, x ∂genGaussMeasure α = 1 / Real.log (1 + 1 / α) - α`. -/
theorem integral_id_genGaussMeasure_of_pos {α : ℝ} (hα : 0 < α) :
    ∫ x, x ∂genGaussMeasure α = 1 / Real.log (1 + 1 / α) - α := by
  rw [integral_genGaussMeasure_real hα]
  have hcongr : EqOn (fun x : ℝ ↦ x * genGaussDensity α x)
      (fun x : ℝ ↦ genGaussNormConst α * (1 - α * (α + x)⁻¹)) (Icc 0 1) := fun x hx ↦ by
    dsimp only
    have hαx : α + x ≠ 0 := by linarith [hx.1]
    rw [genGaussDensity_def]
    field_simp
    ring
  have hint_one : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) volume :=
    integrableOn_const measure_Icc_lt_top.ne
  have hint_inv : IntegrableOn (fun x : ℝ ↦ α * (α + x)⁻¹) (Icc 0 1) volume := by
    have hcont : ContinuousOn (fun x : ℝ ↦ α * (α + x)⁻¹) (Icc 0 1) :=
      continuousOn_const.mul ((continuousOn_const.add continuousOn_id).inv₀ fun x hx ↦ by
        dsimp only [Pi.add_apply, id_eq]
        linarith [hx.1])
    exact hcont.integrableOn_Icc
  have hlog : ∫ x in Icc (0 : ℝ) 1, (α + x)⁻¹ = Real.log (1 + 1 / α) := by
    rw [setIntegral_inv_add_Icc_eq_log_div hα le_rfl zero_le_one, add_zero]
    have hα0 : α ≠ 0 := hα.ne'
    congr 1
    field_simp
  rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_const_mul,
    integral_sub hint_one hint_inv, integral_const_mul, hlog,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le zero_le_one, sub_zero]
  rw [mul_sub, mul_one, ← mul_assoc, mul_comm (genGaussNormConst α) α, mul_assoc,
    genGaussNormConst_mul_log hα, mul_one, genGaussNormConst_def,
    ← one_div (Real.log (1 + 1 / α))]

/-- **Exact First Moment at Integer Scale**: for every integer `1 ≤ N`,
`∫ x, x ∂genGaussMeasure N = 1 / Real.log (1 + 1 / N) - N`. -/
theorem integral_id_genGaussMeasure {N : ℕ} (hN : 1 ≤ N) :
    ∫ x, x ∂genGaussMeasure (N : ℝ) = 1 / Real.log (1 + 1 / (N : ℝ)) - (N : ℝ) :=
  integral_id_genGaussMeasure_of_pos (Nat.cast_pos.mpr hN)

/-- **Exact First Moment of the Classical Gauss Measure**:
`∫ x, x ∂gaussMeasure = 1 / Real.log 2 - 1`. -/
theorem integral_id_gaussMeasure :
    ∫ x, x ∂gaussMeasure = 1 / Real.log 2 - 1 := by
  rw [gaussMeasure_def, integral_id_genGaussMeasure_of_pos zero_lt_one]
  norm_num

/-- The mean of the classical Gauss measure is strictly positive: `0 < ∫ x, x ∂gaussMeasure`. -/
theorem integral_id_gaussMeasure_pos : 0 < ∫ x, x ∂gaussMeasure := by
  rw [integral_id_gaussMeasure]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hgt : (1 : ℝ) < 1 / Real.log 2 := (lt_div_iff₀ hlog_pos).mpr (by linarith)
  linarith

/-- Strict upper bound `∫ x, x ∂gaussMeasure < 1 / 2` (reflecting the skewness of the Gauss
density `1 / ((log 2)(1 + x))` toward `0`). -/
theorem integral_id_gaussMeasure_lt_half : ∫ x, x ∂gaussMeasure < 1 / 2 := by
  rw [integral_id_gaussMeasure]
  have hlog_gt : (2 / 3 : ℝ) < Real.log 2 := (by norm_num : (2 / 3 : ℝ) < 0.6931471803).trans
    Real.log_two_gt_d9
  have hdiv_lt : 1 / Real.log 2 < 3 / 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  linarith

/-- Non-centering of the classical Gauss mean: `∫ x, x ∂gaussMeasure ≠ 1 / 2`. -/
theorem integral_id_gaussMeasure_ne_half : ∫ x, x ∂gaussMeasure ≠ 1 / 2 :=
  integral_id_gaussMeasure_lt_half.ne

/-- Exact affine-rescaled first moment on `[-1, 1]`:
`∫ x, (2 * x - 1) ∂gaussMeasure = 2 / Real.log 2 - 3`. -/
theorem integral_two_mul_sub_one_gaussMeasure :
    ∫ x, (2 * x - 1) ∂gaussMeasure = 2 / Real.log 2 - 3 := by
  have hint_id : Integrable (fun x : ℝ ↦ x) gaussMeasure := by
    rw [gaussMeasure_def]
    exact integrable_genGaussMeasure_of_continuousOn zero_lt_one continuousOn_id
  rw [integral_sub (hint_id.const_mul 2) (integrable_const 1),
    integral_const_mul, integral_id_gaussMeasure, integral_const, probReal_univ,
    smul_eq_mul, mul_one]
  ring

/-- The affine-rescaled Gauss mean `∫ x, (2 * x - 1) ∂gaussMeasure` is strictly negative. -/
theorem integral_two_mul_sub_one_gaussMeasure_neg :
    ∫ x, (2 * x - 1) ∂gaussMeasure < 0 := by
  rw [integral_two_mul_sub_one_gaussMeasure]
  have h := integral_id_gaussMeasure_lt_half
  rw [integral_id_gaussMeasure] at h
  have h2 : 2 / Real.log 2 = 2 * (1 / Real.log 2) := by ring
  linarith

/-- The affine-rescaled Gauss mean `∫ x, (2 * x - 1) ∂gaussMeasure` is nonzero. -/
theorem integral_two_mul_sub_one_gaussMeasure_ne_zero :
    ∫ x, (2 * x - 1) ∂gaussMeasure ≠ 0 :=
  integral_two_mul_sub_one_gaussMeasure_neg.ne

end FirstMoments

section Witnesses

/-- Negative sharpness witness: although `id : ℝ → ℝ` preserves `gaussMeasure`, it is not ergodic
with respect to `gaussMeasure` (the invariant set `[0, 1 / 2]` has measure
`log (3 / 2) / log 2 ∈ (0, 1)`). -/
theorem not_ergodic_id_gaussMeasure : ¬ Ergodic (id : ℝ → ℝ) gaussMeasure := by
  intro h
  have h01 := h.prob_eq_zero_or_one (s := Icc (0 : ℝ) (1 / 2))
    measurableSet_Icc.nullMeasurableSet .rfl
  have hreal : gaussMeasure.real (Icc (0 : ℝ) (1 / 2)) =
      Real.log (3 / 2) / Real.log 2 := by
    rw [gaussMeasure_real_Icc_zero (by constructor <;> norm_num), gaussCDF_def, genGaussCDF_def]
    norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos : 0 < gaussMeasure.real (Icc (0 : ℝ) (1 / 2)) := by
    rw [hreal]
    exact div_pos (Real.log_pos (by norm_num)) hlog2
  have hlt1 : gaussMeasure.real (Icc (0 : ℝ) (1 / 2)) < 1 := by
    rw [hreal, div_lt_one hlog2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  rcases h01 with h0 | h1
  · rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl _ hpos
  · rw [measureReal_def, h1, ENNReal.toReal_one] at hlt1
    exact lt_irrefl _ hlt1

/-- Parameter sharpness witness for `1 ≤ N`: at the degenerate scale `N = 0`, `genGaussMap 0` is
identically zero and fails to be ergodic on `gaussMeasure`. -/
theorem not_ergodic_zero_genGaussMap_gaussMeasure :
    ¬ Ergodic (genGaussMap (0 : ℝ)) gaussMeasure := by
  intro h
  have hpre := h.toMeasurePreserving.measure_preimage
    (s := ({0} : Set ℝ)) (measurableSet_singleton 0).nullMeasurableSet
  have hpre_eq : genGaussMap (0 : ℝ) ⁻¹' {0} = univ := by
    ext x
    simp
  rw [hpre_eq, measure_univ, gaussMeasure_singleton] at hpre
  exact one_ne_zero hpre

/-- Non-vacuity and non-tautology witness for `Ergodic · gaussMeasure`: `gaussMap` is ergodic on
`gaussMeasure`, whereas `id` is not. -/
theorem exists_ergodic_gaussMeasure_and_not :
    (∃ T : ℝ → ℝ, Ergodic T gaussMeasure) ∧ ∃ T : ℝ → ℝ, ¬ Ergodic T gaussMeasure :=
  ⟨⟨gaussMap, ergodic_gaussMap⟩, ⟨id, not_ergodic_id_gaussMeasure⟩⟩

/-- Non-vacuity and non-tautology witness for `IsStronglyMixing · gaussMeasure`: `gaussMap` is
strongly mixing on `gaussMeasure`, whereas `id` is not. -/
theorem exists_isStronglyMixing_gaussMeasure_and_not :
    (∃ T : ℝ → ℝ, IsStronglyMixing T gaussMeasure) ∧
      ∃ T : ℝ → ℝ, ¬ IsStronglyMixing T gaussMeasure :=
  ⟨⟨gaussMap, isStronglyMixing_gaussMap⟩,
    ⟨id, fun h ↦ not_ergodic_id_gaussMeasure h.ergodic⟩⟩

end Witnesses

end GenContFract
