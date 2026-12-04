/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Stochastic.DivergenceDRO.SmoothSensitivity

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PaperLib.Probability.Moments.MeanStdRisk
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# $L^2$ Modified $\chi^2$ Worst-Case Sensitivity and Exact Bounded Attainment

Non-asymptotic bounds, exact bounded attainment, and small-budget $\sqrt{\delta}$ sensitivity
expansions for modified $\chi^2$-divergence ambiguity balls
`PaperLib.Optimization.fDivAmbiguityBall modChiSqGen P δ`:

1. **$L^2$ modified $\chi^2$ sensitivity and exact bounded attainment**:
   global $L^2(P)$ bound `√(2 * δ) * √(variance X P)`, $L^2(P)$ stability, exact bounded
   attainment for `2 * δ * M ^ 2 ≤ variance X P`, and general $L^2(P)$ truncation limit.
2. **Non-vacuity and zero-curvature sharpness witnesses on `Bool`**:
   closed-form evaluation on the symmetric Bernoulli measure on `Bool`, strict positivity, and
   quartic ($\kappa = 0$) divergence.

## Main declarations

- `PaperLib.Optimization.integrable_of_mem_fDivAmbiguityBall_modChiSqGen`,
  `PaperLib.Optimization.bddAbove_image_fDivAmbiguityBall_modChiSqGen`,
  `PaperLib.Optimization.fDivAmbiguityCost_modChiSqGen_le`,
  `PaperLib.Optimization.abs_fDivAmbiguityCost_modChiSqGen_sub_le`,
  `PaperLib.Optimization.fDivAmbiguityCost_modChiSqGen_eq_of_bdd`,
  `PaperLib.Optimization.tendsto_fDivAmbiguityCost_modChiSqGen_div_nhdsGT_zero`.
- `PaperLib.Optimization.modChiSqDiv_bernoulli_uniformBoolMeasure`,
  `PaperLib.Optimization.fDivAmbiguityCost_modChiSqGen_uniformBoolMeasure_indicator`,
  `PaperLib.Optimization.exists_pos_fDivAmbiguityCost_modChiSqGen_bool`,
  `PaperLib.Optimization.not_tendsto_fDivAmbiguityCost_div_sqrt_pow_four_bool`.

## References

- A. Shapiro, D. Dentcheva, and A. Ruszczyński, *Lectures on Stochastic Programming*,
  SIAM, 2009. DOI: `10.1137/1.9780898718751`.
- A. Ben-Tal, D. den Hertog, A. M. B. De Waegenaere, B. Melenberg, and G. Rennen,
  "Robust Solutions of Optimization Problems Affected by Uncertain Probabilities",
  *Management Science* (2012). DOI: `10.1287/mnsc.1120.1641`.
- J. C. Duchi and H. Namkoong, "Learning models with uniform performance via distributionally
  robust optimization", *The Annals of Statistics* 49(3) (2021), 1378–1406.
  DOI: `10.1214/20-aos2004`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.Optimization

open PaperLib.Optimization.Stochastic.DivergenceDRO

/-! ### 1. L2 modified chi-squared sensitivity and exact bounded attainment -/

section ModChiSqL2

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every probability measure in `fDivAmbiguityBall modChiSqGen P δ` integrates any `X ∈ L²(P)`.
-/
theorem integrable_of_mem_fDivAmbiguityBall_modChiSqGen {P Q : Measure Ω}
    [IsProbabilityMeasure P] {δ : ℝ} (hQ : Q ∈ fDivAmbiguityBall modChiSqGen P δ)
    {X : Ω → ℝ} (hX : MemLp X 2 P) :
    Integrable X Q := by
  obtain ⟨hQp, -, hχ⟩ := mem_fDivAmbiguityBall_modChiSqGen_iff.mp hQ
  exact integrable_of_memLp_two_of_chiSqDiv_ne_top hX
    (ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne hχ)

/-- For any `X ∈ L²(P)`, expectations over `fDivAmbiguityBall modChiSqGen P δ` are bounded above.
-/
theorem bddAbove_image_fDivAmbiguityBall_modChiSqGen (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) (δ : ℝ) :
    BddAbove ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' fDivAmbiguityBall modChiSqGen P δ) := by
  refine ⟨∫ ω, X ω ∂P + √(variance X P) * √(max (2 * δ) 0), ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  obtain ⟨hQp, -, hχ⟩ := mem_fDivAmbiguityBall_modChiSqGen_iff.mp hQ
  have hχ_ne : chiSqDiv Q P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne hχ
  have hbound := (le_abs_self _).trans
    (abs_integral_sub_integral_le_sqrt_variance_mul_sqrt_chiSqDiv hX hχ_ne)
  have htoReal : (chiSqDiv Q P).toReal ≤ max (2 * δ) 0 := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hχ
    rwa [ENNReal.toReal_ofReal'] at hle
  have hmul : √(variance X P) * √(chiSqDiv Q P).toReal ≤ √(variance X P) * √(max (2 * δ) 0) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htoReal) (Real.sqrt_nonneg _)
  linarith

/-- **$L^2(P)$ upper bound (`thm:ddro-chisq-l2` (1))**: for any `X ∈ L²(P)` and `δ ≥ 0`,
`fDivAmbiguityCost modChiSqGen P X δ ≤ √(2 * δ) * √(variance X P)`. -/
theorem fDivAmbiguityCost_modChiSqGen_le {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) {δ : ℝ} (hδ : 0 ≤ δ) :
    fDivAmbiguityCost modChiSqGen P X δ ≤ √(2 * δ) * √(variance X P) := by
  rw [fDivAmbiguityCost_def, ambiguityCost_def, worstCaseExpectation_def, ← fDivAmbiguityBall_def]
  refine sub_le_iff_le_add'.mpr
    (csSup_le ((fDivAmbiguityBall_nonempty modChiSqGen_one hδ).image _) ?_)
  rintro _ ⟨Q, hQ, rfl⟩
  obtain ⟨hQp, -, hχ⟩ := mem_fDivAmbiguityBall_modChiSqGen_iff.mp hQ
  have hχ_ne : chiSqDiv Q P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne hχ
  have hbound := (le_abs_self _).trans
    (abs_integral_sub_integral_le_sqrt_variance_mul_sqrt_chiSqDiv hX hχ_ne)
  have htoReal : (chiSqDiv Q P).toReal ≤ 2 * δ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hχ).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg zero_le_two hδ))
  have hmul : √(variance X P) * √(chiSqDiv Q P).toReal ≤ √(2 * δ) * √(variance X P) := by
    rw [mul_comm √(2 * δ)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htoReal) (Real.sqrt_nonneg _)
  linarith

/-- **$L^2(P)$ perturbation Lipschitz bound (`thm:ddro-chisq-l2` (1))**: for `X, Y ∈ L²(P)` and
`δ ≥ 0`,
`|fDivAmbiguityCost modChiSqGen P X δ - fDivAmbiguityCost modChiSqGen P Y δ| ≤
  √(2 * δ) * √(variance (X - Y) P)`. -/
theorem abs_fDivAmbiguityCost_modChiSqGen_sub_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) {δ : ℝ} (hδ : 0 ≤ δ) :
    |fDivAmbiguityCost modChiSqGen P X δ - fDivAmbiguityCost modChiSqGen P Y δ| ≤
      √(2 * δ) * √(variance (X - Y) P) := by
  have hXY : MemLp (X - Y) 2 P := hX.sub hY
  have hYX : MemLp (Y - X) 2 P := hY.sub hX
  have h1 : fDivAmbiguityCost modChiSqGen P X δ - fDivAmbiguityCost modChiSqGen P Y δ ≤
      √(2 * δ) * √(variance (X - Y) P) := by
    have hadd := ambiguityCost_add_le (fDiv_self modChiSqGen_one P) hδ (X := Y) (Y := X - Y)
      (fun _ hQ ↦ integrable_of_mem_fDivAmbiguityBall_modChiSqGen
        (by rwa [fDivAmbiguityBall_def]) hY)
      (fun _ hQ ↦ integrable_of_mem_fDivAmbiguityBall_modChiSqGen
        (by rwa [fDivAmbiguityBall_def]) hXY)
      (by rw [← fDivAmbiguityBall_def]; exact bddAbove_image_fDivAmbiguityBall_modChiSqGen P hY δ)
      (by rw [← fDivAmbiguityBall_def]; exact bddAbove_image_fDivAmbiguityBall_modChiSqGen P hXY δ)
    rw [add_sub_cancel] at hadd
    have hle := fDivAmbiguityCost_modChiSqGen_le hXY hδ
    rw [← fDivAmbiguityCost_def, ← fDivAmbiguityCost_def, ← fDivAmbiguityCost_def] at hadd
    linarith
  have h2 : fDivAmbiguityCost modChiSqGen P Y δ - fDivAmbiguityCost modChiSqGen P X δ ≤
      √(2 * δ) * √(variance (X - Y) P) := by
    have hadd := ambiguityCost_add_le (fDiv_self modChiSqGen_one P) hδ (X := X) (Y := Y - X)
      (fun _ hQ ↦ integrable_of_mem_fDivAmbiguityBall_modChiSqGen
        (by rwa [fDivAmbiguityBall_def]) hX)
      (fun _ hQ ↦ integrable_of_mem_fDivAmbiguityBall_modChiSqGen
        (by rwa [fDivAmbiguityBall_def]) hYX)
      (by rw [← fDivAmbiguityBall_def]; exact bddAbove_image_fDivAmbiguityBall_modChiSqGen P hX δ)
      (by rw [← fDivAmbiguityBall_def]; exact bddAbove_image_fDivAmbiguityBall_modChiSqGen P hYX δ)
    rw [add_sub_cancel] at hadd
    have hle := fDivAmbiguityCost_modChiSqGen_le hYX hδ
    rw [show Y - X = -(X - Y) by ext ω; simp] at hadd hle
    rw [variance_neg] at hle
    rw [← fDivAmbiguityCost_def, ← fDivAmbiguityCost_def, ← fDivAmbiguityCost_def] at hadd
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **Exact bounded attainment (`thm:ddro-chisq-l2` (2))**: if `|X - ∫ X dP| ≤ M` `P`-a.e. and
`2 * δ * M ^ 2 ≤ variance X P` with `δ ≥ 0`, then
`fDivAmbiguityCost modChiSqGen P X δ = √(2 * δ) * √(variance X P)`. -/
theorem fDivAmbiguityCost_modChiSqGen_eq_of_bdd {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hXm : AEMeasurable X P) {M : ℝ} (hM : ∀ᵐ ω ∂P, |X ω - ∫ y, X y ∂P| ≤ M)
    {δ : ℝ} (hδ : 0 ≤ δ) (hM_cond : 2 * δ * M ^ 2 ≤ variance X P) :
    fDivAmbiguityCost modChiSqGen P X δ = √(2 * δ) * √(variance X P) := by
  let μ : ℝ := ∫ y, X y ∂P
  have hbd_X : ∀ᵐ ω ∂P, |X ω| ≤ |μ| + M := hM.mono fun ω hω ↦ by
    have htri := abs_sub_le (X ω) μ 0
    rw [sub_zero, sub_zero] at htri
    linarith [show |X ω - μ| ≤ M from hω]
  have hX_int : Integrable X P :=
    Integrable.of_bound hXm.aestronglyMeasurable (|μ| + M)
      (hbd_X.mono fun _ hω ↦ by rwa [Real.norm_eq_abs])
  have hXm_sub : MemLp (fun ω ↦ X ω - μ) 2 P :=
    memLp_of_bounded (hM.mono fun _ hω ↦ abs_le.mp hω)
      (hXm.aestronglyMeasurable.sub aestronglyMeasurable_const) 2
  have hX_Lp2 : MemLp X 2 P := (hXm_sub.add (memLp_const μ)).ae_eq (ae_of_all _ fun ω ↦ by simp)
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · simp [fDivAmbiguityCost_modChiSqGen_zero]
  rcases (variance_nonneg X P).eq_or_lt with hvar0 | hvar_pos
  · have hnonneg := fDivAmbiguityCost_nonneg_of_ae_bdd modChiSqGen_one hXm hbd_X hδ_pos.le
    have hupper := fDivAmbiguityCost_modChiSqGen_le hX_Lp2 hδ_pos.le
    rw [← hvar0, Real.sqrt_zero, mul_zero] at hupper
    rw [← hvar0, Real.sqrt_zero, mul_zero]
    exact le_antisymm hupper hnonneg
  refine le_antisymm (fDivAmbiguityCost_modChiSqGen_le hX_Lp2 hδ_pos.le) ?_
  let σ2 : ℝ := variance X P
  let t : ℝ := √(2 * δ / σ2)
  let Xm : Ω → ℝ := hXm.mk X
  let Z : Ω → ℝ := fun ω ↦ max 0 (min 2 (1 + t * (Xm ω - μ)))
  have hZ_meas : Measurable Z :=
    measurable_const.max (measurable_const.min
      (measurable_const.add (measurable_const.mul (hXm.measurable_mk.sub_const μ))))
  have hZ_bd : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ 2 := fun ω ↦
    ⟨le_max_left _ _, max_le zero_le_two (min_le_left _ _)⟩
  have hZ_ae : Z =ᵐ[P] fun ω ↦ 1 + t * (X ω - μ) := by
    filter_upwards [hXm.ae_eq_mk, hM] with ω hω_eq hωM
    have hsq_le : (t * (Xm ω - μ)) ^ 2 ≤ 1 := by
      dsimp [Xm]
      rw [← hω_eq, mul_pow, Real.sq_sqrt (div_nonneg (by positivity) hvar_pos.le)]
      have hM_sq : (X ω - μ) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (X ω - μ)]
        exact sq_le_sq' (by linarith [abs_nonneg (X ω - μ)]) hωM
      calc 2 * δ / σ2 * (X ω - μ) ^ 2 ≤ 2 * δ / σ2 * M ^ 2 :=
            mul_le_mul_of_nonneg_left hM_sq (div_nonneg (by positivity) hvar_pos.le)
        _ = (2 * δ * M ^ 2) / σ2 := by ring
        _ ≤ σ2 / σ2 := div_le_div_of_nonneg_right hM_cond hvar_pos.le
        _ = 1 := div_self hvar_pos.ne'
    have habs : |t * (Xm ω - μ)| ≤ 1 := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq Real.sqrt_one
    have h1 : 0 ≤ 1 + t * (Xm ω - μ) := by linarith [(abs_le.mp habs).1]
    have h2 : 1 + t * (Xm ω - μ) ≤ 2 := by linarith [(abs_le.mp habs).2]
    dsimp [Z]; rw [min_eq_right h2, max_eq_right h1, hω_eq]
  have hZ_int : Integrable Z P := Integrable.of_bound hZ_meas.aestronglyMeasurable 2
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hZ_bd ω).1]; exact (hZ_bd ω).2)
  have hZ_int_eq : ∫ ω, Z ω ∂P = 1 := by
    have hsub_int : Integrable (fun ω ↦ X ω - μ) P := hX_int.sub (integrable_const μ)
    rw [integral_congr_ae hZ_ae, integral_add (integrable_const 1) (hsub_int.const_mul t),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_sub hX_int (integrable_const μ), integral_const, probReal_univ, one_smul]
    simp [μ, sub_self]
  let Q : Measure Ω := P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))
  have hQp : IsProbabilityMeasure Q := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZ_int (ae_of_all _ fun ω ↦ (hZ_bd ω).1),
      hZ_int_eq, ENNReal.ofReal_one]⟩
  have hQP : Q ≪ P := withDensity_absolutelyContinuous P _
  have hQ_rn : ∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal = Z ω :=
    (Measure.rnDeriv_withDensity P hZ_meas.ennreal_ofReal).mono fun ω hω ↦ by
      rw [hω, ENNReal.toReal_ofReal (hZ_bd ω).1]
  have hχ_le : chiSqDiv Q P ≤ ENNReal.ofReal (2 * δ) := by
    rw [chiSqDiv_of_ac hQP]
    have hae_sq : (fun ω ↦ ENNReal.ofReal (((Q.rnDeriv P ω).toReal - 1) ^ 2)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (t ^ 2 * (X ω - μ) ^ 2) := by
      filter_upwards [hQ_rn, hZ_ae] with ω hω1 hω2
      rw [hω1, hω2]; congr 1; ring
    rw [lintegral_congr_ae hae_sq, ← ofReal_integral_eq_lintegral_ofReal
      (hXm_sub.integrable_sq.const_mul (t ^ 2)) (ae_of_all _ fun _ ↦ by positivity),
      integral_const_mul, ← variance_eq_integral hXm]
    dsimp [t, σ2]
    rw [Real.sq_sqrt (div_nonneg (by positivity) hvar_pos.le), div_mul_cancel₀ _ hvar_pos.ne']
  have hQ_mem : Q ∈ fDivAmbiguityBall modChiSqGen P δ :=
    mem_fDivAmbiguityBall_modChiSqGen_iff.mpr ⟨hQp, hδ, hχ_le⟩
  have hQ_int : ∫ ω, X ω ∂Q - μ = √(2 * δ) * √(variance X P) := by
    have hae_ZX : (fun ω ↦ (Q.rnDeriv P ω).toReal * X ω) =ᵐ[P]
        fun ω ↦ X ω + t * ((X ω - μ) * X ω) := by
      filter_upwards [hQ_rn, hZ_ae] with ω hω1 hω2
      rw [hω1, hω2]; ring
    have hprod_int : Integrable (fun ω ↦ (X ω - μ) * X ω) P := hXm_sub.integrable_mul hX_Lp2
    have hsplit : (fun ω ↦ (X ω - μ) * X ω) = fun ω ↦ (X ω - μ) ^ 2 + μ * (X ω - μ) := by
      ext ω; ring
    have hprod_eq : ∫ ω, (X ω - μ) * X ω ∂P = σ2 := by
      have hsub_int : Integrable (fun ω ↦ X ω - μ) P := hX_int.sub (integrable_const μ)
      rw [hsplit, integral_add hXm_sub.integrable_sq (hsub_int.const_mul μ),
        integral_const_mul, integral_sub hX_int (integrable_const μ),
        integral_const, probReal_univ, one_smul]
      simp [μ, sub_self, σ2, variance_eq_integral hXm]
    rw [← integral_toReal_rnDeriv_mul hQP, integral_congr_ae hae_ZX,
      integral_add hX_int (hprod_int.const_mul t), integral_const_mul, hprod_eq]
    change μ + t * σ2 - μ = √(2 * δ) * √σ2
    rw [add_sub_cancel_left]
    dsimp [t]
    calc √(2 * δ / σ2) * σ2 = (√(2 * δ) / √σ2) * (√σ2 * √σ2) := by
          rw [Real.sqrt_div (by positivity), Real.mul_self_sqrt hvar_pos.le]
      _ = √(2 * δ) * √σ2 := by
          field_simp [(Real.sqrt_pos.mpr hvar_pos).ne']
  rw [← hQ_int, fDivAmbiguityCost_def, ambiguityCost_def, worstCaseExpectation_def,
    ← fDivAmbiguityBall_def]
  exact sub_le_sub_right
    (le_csSup (bddAbove_image_fDivAmbiguityBall_modChiSqGen P hX_Lp2 δ) ⟨Q, hQ_mem, rfl⟩) μ

/-- **General $L^2(P)$ small-budget limit (`thm:ddro-chisq-l2` (3))**: without any boundedness
assumption on `X`, every `X ∈ L²(P)` satisfies
`fDivAmbiguityCost modChiSqGen P X δ / √δ → √2 * √(variance X P)` as `δ → 0⁺`. -/
theorem tendsto_fDivAmbiguityCost_modChiSqGen_div_nhdsGT_zero {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    Tendsto (fun δ : ℝ ↦ fDivAmbiguityCost modChiSqGen P X δ / √δ) (𝓝[>] 0)
      (𝓝 (√2 * √(variance X P))) := by
  let trunc : ℕ → Ω → ℝ := fun K ω ↦ max (-(K : ℝ)) (min (K : ℝ) (X ω))
  have htrunc_bdd : ∀ K ω, |trunc K ω| ≤ (K : ℝ) := fun K ω ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have htrunc_meas : ∀ K, AEMeasurable (trunc K) P := fun K ↦
    aemeasurable_const.max (aemeasurable_const.min hX.aestronglyMeasurable.aemeasurable)
  have htrunc_mem : ∀ K, MemLp (trunc K) 2 P := fun K ↦
    memLp_of_bounded (ae_of_all _ fun ω ↦ abs_le.mp (htrunc_bdd K ω))
      (htrunc_meas K).aestronglyMeasurable 2
  have hdiff_sq_bdd : ∀ K ω, (X ω - trunc K ω) ^ 2 ≤ X ω ^ 2 := fun K ω ↦ by
    have habs : |X ω - trunc K ω| ≤ |X ω| := by
      rw [abs_le]
      rcases le_total (X ω) (-K) with h1 | h1
      · have htr : trunc K ω = -(K : ℝ) := by
          dsimp [trunc]; rw [min_eq_right (by linarith), max_eq_left h1]
        rw [htr, abs_of_nonpos (by linarith)]; constructor <;> linarith
      · rcases le_total (X ω) K with h2 | h2
        · have htr : trunc K ω = X ω := by
            dsimp [trunc]; rw [min_eq_right h2, max_eq_right h1]
          rw [htr, sub_self]; constructor <;> linarith [abs_nonneg (X ω)]
        · have htr : trunc K ω = (K : ℝ) := by
            dsimp [trunc]; rw [min_eq_left h2, max_eq_right (by linarith)]
          rw [htr, abs_of_nonneg (by linarith)]; constructor <;> linarith
    rw [← sq_abs (X ω - trunc K ω), ← sq_abs (X ω)]
    exact sq_le_sq' (by linarith [abs_nonneg (X ω - trunc K ω)]) habs
  have hdiff_lim : ∀ ω, Tendsto (fun K : ℕ ↦ (X ω - trunc K ω) ^ 2) atTop (𝓝 0) := by
    intro ω
    obtain ⟨N, hN⟩ := exists_nat_ge |X ω|
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun K hK ↦ ?_⟩)
    have hK_bd : |X ω| ≤ (K : ℝ) := hN.trans (Nat.cast_le.mpr hK)
    have htr : trunc K ω = X ω := by
      dsimp [trunc]
      rw [min_eq_right (abs_le.mp hK_bd).2, max_eq_right (abs_le.mp hK_bd).1]
    simp [htr]
  have hint_lim : Tendsto (fun K : ℕ ↦ ∫ ω, (X ω - trunc K ω) ^ 2 ∂P) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun ω ↦ X ω ^ 2)
      (fun K ↦ (hX.sub (htrunc_mem K)).integrable_sq.aestronglyMeasurable)
      hX.integrable_sq (fun K ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdiff_sq_bdd K ω)
      (ae_of_all _ hdiff_lim)
  have hvar_lim : Tendsto (fun K : ℕ ↦ √2 * √(variance (X - trunc K) P)) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun K : ℕ ↦ variance (X - trunc K) P) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hint_lim
        (fun K ↦ variance_nonneg _ _)
        (fun K ↦ variance_le_expectation_sq (hX.sub (htrunc_mem K)).aestronglyMeasurable)
    simpa using (tendsto_const_nhds.mul (ContinuousAt.sqrt continuousAt_id |>.tendsto.comp hsq_lim))
  rw [Metric.tendsto_nhds]
  intro γ hγ
  obtain ⟨K, hK_lt⟩ := ((Metric.tendsto_nhds.mp hvar_lim) (γ / 3) (by positivity)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK_lt
  let δK : ℝ := variance (trunc K) P / (2 * (2 * (K : ℝ)) ^ 2 + 1)
  have htrunc_const : ∀ δ : ℝ, 0 < δ → (variance (trunc K) P = 0 ∨ δ ≤ δK) →
      fDivAmbiguityCost modChiSqGen P (trunc K) δ / √δ = √2 * √(variance (trunc K) P) := by
    intro δ hδ_pos hcase
    rcases hcase with hvar0 | hδ_le
    · have hnonneg := fDivAmbiguityCost_nonneg_of_ae_bdd modChiSqGen_one (htrunc_meas K)
        (ae_of_all _ fun ω ↦ htrunc_bdd K ω) hδ_pos.le
      have hup := fDivAmbiguityCost_modChiSqGen_le (htrunc_mem K) hδ_pos.le
      rw [hvar0, Real.sqrt_zero, mul_zero] at hup ⊢
      have h0 : fDivAmbiguityCost modChiSqGen P (trunc K) δ = 0 := le_antisymm hup hnonneg
      simp [h0]
    · have hmean_le : |∫ y, trunc K y ∂P| ≤ (K : ℝ) := by
        have hle := integral_mono_ae
          (Integrable.of_bound (htrunc_meas K).aestronglyMeasurable (K : ℝ)
            (ae_of_all _ fun ω ↦ htrunc_bdd K ω)).norm
          (integrable_const (K : ℝ)) (ae_of_all _ fun ω ↦ htrunc_bdd K ω)
        rw [integral_const, probReal_univ, one_smul] at hle
        simpa [Real.norm_eq_abs] using (norm_integral_le_integral_norm (trunc K)).trans hle
      have hsub_bd : ∀ᵐ ω ∂P, |trunc K ω - ∫ y, trunc K y ∂P| ≤ 2 * (K : ℝ) :=
        ae_of_all _ fun ω ↦ by
          have h := abs_sub_le (trunc K ω) 0 (∫ y, trunc K y ∂P)
          rw [sub_zero, zero_sub, abs_neg] at h
          linarith [htrunc_bdd K ω]
      have hcond : 2 * δ * (2 * (K : ℝ)) ^ 2 ≤ variance (trunc K) P := by
        have hpos_den : 0 < 2 * (2 * (K : ℝ)) ^ 2 + 1 := by positivity
        have hmul := (le_div_iff₀ hpos_den).mp hδ_le
        calc 2 * δ * (2 * (K : ℝ)) ^ 2 ≤ δ * (2 * (2 * (K : ℝ)) ^ 2 + 1) := by
              nlinarith [sq_nonneg (2 * (K : ℝ)), hδ_pos.le]
          _ ≤ variance (trunc K) P := hmul
      rw [fDivAmbiguityCost_modChiSqGen_eq_of_bdd (htrunc_meas K) hsub_bd hδ_pos.le hcond,
        Real.sqrt_mul zero_le_two]
      calc √2 * √δ * √(variance (trunc K) P) / √δ
          = (√2 * √(variance (trunc K) P)) * √δ / √δ := by ring
        _ = √2 * √(variance (trunc K) P) :=
            mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hδ_pos).ne'
  have hnb : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      dist (fDivAmbiguityCost modChiSqGen P X δ / √δ) (√2 * √(variance X P)) < γ := by
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        0 < δ ∧ (variance (trunc K) P = 0 ∨ δ ≤ δK) := by
      rcases (variance_nonneg (trunc K) P).eq_or_lt with hvar0 | hvar_pos
      · exact Filter.mem_of_superset self_mem_nhdsWithin fun δ hδ ↦ ⟨hδ, Or.inl hvar0.symm⟩
      · have hδK_pos : 0 < δK := div_pos hvar_pos (by positivity)
        exact Filter.mem_of_superset (Ioo_mem_nhdsGT hδK_pos) fun δ hδ ↦ ⟨hδ.1, Or.inr hδ.2.le⟩
    filter_upwards [hev] with δ hδ
    obtain ⟨hδ_pos, hcase⟩ := hδ
    have hsqrtδ_pos : 0 < √δ := Real.sqrt_pos.mpr hδ_pos
    have h1 : |fDivAmbiguityCost modChiSqGen P X δ / √δ -
        fDivAmbiguityCost modChiSqGen P (trunc K) δ / √δ| ≤
        √2 * √(variance (X - trunc K) P) := by
      rw [← sub_div, abs_div, abs_of_pos hsqrtδ_pos, div_le_iff₀ hsqrtδ_pos]
      calc |fDivAmbiguityCost modChiSqGen P X δ - fDivAmbiguityCost modChiSqGen P (trunc K) δ|
          ≤ √(2 * δ) * √(variance (X - trunc K) P) :=
            abs_fDivAmbiguityCost_modChiSqGen_sub_le hX (htrunc_mem K) hδ_pos.le
        _ = √2 * √(variance (X - trunc K) P) * √δ := by
            rw [Real.sqrt_mul zero_le_two]; ring
    have h2 : |√2 * √(variance (trunc K) P) - √2 * √(variance X P)| ≤
        √2 * √(variance (X - trunc K) P) := by
      have ha : √(variance X P) ≤ √(variance (trunc K) P) + √(variance (X - trunc K) P) := by
        simpa [add_sub_cancel] using
          _root_.ProbabilityTheory.sqrt_variance_add_le (htrunc_mem K) (hX.sub (htrunc_mem K))
      have hb : √(variance (trunc K) P) ≤ √(variance X P) + √(variance (X - trunc K) P) := by
        have h := _root_.ProbabilityTheory.sqrt_variance_add_le hX ((htrunc_mem K).sub hX)
        rw [show X + (trunc K - X) = trunc K by ext ω; simp,
          show trunc K - X = -(X - trunc K) by ext ω; simp, variance_neg] at h
        exact h
      rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (Real.sqrt_nonneg _)
    rw [htrunc_const δ hδ_pos hcase] at h1
    rw [Real.dist_eq]
    have htri := abs_sub_le (fDivAmbiguityCost modChiSqGen P X δ / √δ)
      (√2 * √(variance (trunc K) P)) (√2 * √(variance X P))
    linarith
  exact hnb

end ModChiSqL2

/-! ### 2. Non-vacuity and zero-curvature sharpness witnesses on Bool -/

section Witnesses

private def uniformBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma uniformBoolMeasure_def :
    uniformBoolMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by
  rw [uniformBoolMeasure]

private lemma isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure where
  measure_univ := by
    rw [uniformBoolMeasure_def, add_apply, smul_apply, smul_apply]
    simp [ENNReal.inv_two_add_inv_two]

private lemma integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂uniformBoolMeasure = (1 / 2) * f true + (1 / 2) * f false := by
  have := isProbabilityMeasure_uniformBoolMeasure
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [uniformBoolMeasure_def, Measure.real, smul_eq_mul]

private lemma bernoulli_half_eq_uniformBoolMeasure :
    bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ = uniformBoolMeasure := by
  classical
  have hhalf : unitInterval.toNNReal ⟨1 / 2, by norm_num, by norm_num⟩ = (2⁻¹ : ℝ≥0) :=
    Subtype.ext (by simp)
  have hsymm :
      unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num, by norm_num⟩) = (2⁻¹ : ℝ≥0) :=
    Subtype.ext (by simp [unitInterval.symm]; norm_num)
  ext s hs
  rw [bernoulliMeasure_apply _ hs, uniformBoolMeasure_def]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · simp [ht, hf, ENNReal.inv_two_add_inv_two]
  · rw [hhalf, ENNReal.coe_inv (by norm_num)]; simp [ht, hf]
  · rw [hsymm, ENNReal.coe_inv (by norm_num)]; simp [ht, hf]
  · simp [ht, hf]

private lemma sqrt_variance_uniformBoolMeasure_indicator :
    √(variance (fun b : Bool ↦ if b then (1 : ℝ) else 0) uniformBoolMeasure) = 1 / 2 := by
  have := isProbabilityMeasure_uniformBoolMeasure
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hmean : ∫ b, X b ∂uniformBoolMeasure = 1 / 2 := by
    rw [integral_uniformBoolMeasure]
    simp [X]
  have hvar : variance X uniformBoolMeasure = (1 / 2 : ℝ) ^ 2 := by
    rw [variance_eq_integral (measurable_of_countable X).aemeasurable, hmean,
      integral_uniformBoolMeasure]
    simp [X]
    norm_num
  rw [hvar, Real.sqrt_sq (by norm_num)]

/-- Closed-form modified $\chi^2$-divergence between a Bernoulli distribution and the symmetric
Bernoulli measure
`((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)`. -/
theorem modChiSqDiv_bernoulli_uniformBoolMeasure (p : unitInterval) :
    modChiSqDiv (bernoulliMeasure true false p)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) =
      ENNReal.ofReal (2 * ((p : ℝ) - 1 / 2) ^ 2) := by
  rw [← uniformBoolMeasure_def, ← bernoulli_half_eq_uniformBoolMeasure,
    modChiSqDiv_eq_half_chiSqDiv,
    chiSqDiv_bernoulliMeasure_of_pos_of_lt_one p (by norm_num) (by norm_num)]
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [hhalf, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  change (1 / 2 : ℝ) * (((p : ℝ) - 1 / 2) ^ 2 / (1 / 2 * (1 - 1 / 2))) = _
  ring

/-- Exact closed-form evaluation of `fDivAmbiguityCost modChiSqGen` on the symmetric Bernoulli
measure `((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)` for
`b ↦ if b then 1 else 0` whenever `0 ≤ δ ≤ 1 / 2`: `fDivAmbiguityCost = √(δ / 2)`. -/
theorem fDivAmbiguityCost_modChiSqGen_uniformBoolMeasure_indicator {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 2) :
    fDivAmbiguityCost modChiSqGen
        ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)
        (fun b : Bool ↦ if b then (1 : ℝ) else 0) δ =
      √(δ / 2) := by
  have := isProbabilityMeasure_uniformBoolMeasure
  rw [← uniformBoolMeasure_def]
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hXm : AEMeasurable X uniformBoolMeasure := (measurable_of_countable X).aemeasurable
  have hvar : √(variance X uniformBoolMeasure) = 1 / 2 := sqrt_variance_uniformBoolMeasure_indicator
  have hvar_eq : variance X uniformBoolMeasure = 1 / 4 := by
    rw [← Real.sq_sqrt (variance_nonneg X uniformBoolMeasure), hvar]; norm_num
  have hmean : ∫ b, X b ∂uniformBoolMeasure = 1 / 2 := by
    rw [integral_uniformBoolMeasure]; simp [X]
  have hM : ∀ᵐ b ∂uniformBoolMeasure, |X b - ∫ y, X y ∂uniformBoolMeasure| ≤ 1 / 2 :=
    ae_of_all _ fun b ↦ by cases b <;> simp [X, hmean]; norm_num
  have hcond : 2 * δ * (1 / 2 : ℝ) ^ 2 ≤ variance X uniformBoolMeasure := by
    rw [hvar_eq]; linarith
  rw [fDivAmbiguityCost_modChiSqGen_eq_of_bdd hXm hM hδ0 hcond, hvar,
    ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_mul (mul_nonneg zero_le_two hδ0)]
  congr 1; ring

/-- Non-vacuity witness on `Bool`: at budget `δ = 1 / 8`, `fDivAmbiguityCost modChiSqGen` on
`((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)` equals
`1 / 4 > 0`. -/
theorem exists_pos_fDivAmbiguityCost_modChiSqGen_bool :
    fDivAmbiguityCost modChiSqGen
        ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)
        (fun b : Bool ↦ if b then (1 : ℝ) else 0) (1 / 8) = 1 / 4 ∧
      0 < fDivAmbiguityCost modChiSqGen
        ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)
        (fun b : Bool ↦ if b then (1 : ℝ) else 0) (1 / 8) := by
  have heq : fDivAmbiguityCost modChiSqGen
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)
      (fun b : Bool ↦ if b then (1 : ℝ) else 0) (1 / 8) = 1 / 4 := by
    rw [fDivAmbiguityCost_modChiSqGen_uniformBoolMeasure_indicator (by norm_num) (by norm_num)]
    rw [show (1 / 8 : ℝ) / 2 = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨heq, by linarith⟩

/-- Sharpness witness for `κ = 0`: for the quartic convex generator `φ t = (t - 1) ^ 4`
(which satisfies `φ 1 = 0` and `φ (1 + h) = 0 * h ^ 2 + o(h ^ 2)` with `κ = 0`), the normalized
ambiguity cost `fDivAmbiguityCost φ P X δ / √δ` on the symmetric Bernoulli measure
`P = ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)` diverges as
`δ → 0⁺` and does not converge to any real limit. -/
theorem not_tendsto_fDivAmbiguityCost_div_sqrt_pow_four_bool :
    ¬ ∃ L : ℝ, Tendsto
      (fun δ : ℝ ↦ fDivAmbiguityCost (fun t : ℝ ↦ (t - 1) ^ 4)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)
        (fun b : Bool ↦ if b then (1 : ℝ) else 0) δ / √δ)
      (𝓝[>] 0) (𝓝 L) := by
  have := isProbabilityMeasure_uniformBoolMeasure
  rw [← uniformBoolMeasure_def]
  rintro ⟨L, hL⟩
  let φ : ℝ → ℝ := fun t ↦ (t - 1) ^ 4
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hφ_cvx : ConvexOn ℝ (Set.Ioi 0) φ := by
    refine ⟨convex_Ioi 0, fun x _ y _ u v hu hv huv ↦ ?_⟩
    have h := (Even.convexOn_pow ⟨2, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 4)).2
      (mem_univ (x - 1)) (mem_univ (y - 1)) hu hv huv
    simp only [smul_eq_mul] at h ⊢
    rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h
  have hφ1 : φ 1 = 0 := by simp [φ]
  have hφ_nn : ∀ t : ℝ, 0 ≤ φ t := fun t ↦ by
    change 0 ≤ (t - 1) ^ (2 * 2); rw [pow_mul]; positivity
  have hφ_cont : Continuous φ := by fun_prop
  let δseq : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) + 2)) ^ 4
  have hδseq_pos : ∀ n, 0 < δseq n := fun n ↦ by positivity
  have hδseq_lim : Tendsto δseq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).pow 4 |>.trans_eq
        (by norm_num))
      (Eventually.of_forall hδseq_pos)
  have hseq_lim := hL.comp hδseq_lim
  have hseq_ge : ∀ n : ℕ, ((n : ℝ) + 2) / 2 ≤ fDivAmbiguityCost φ uniformBoolMeasure X (δseq n) /
      √(δseq n) := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    let p_n : ℝ := 1 / 2 + 1 / (2 * ((n : ℝ) + 2))
    let Z : Bool → ℝ := fun b ↦ if b then 2 * p_n else 2 * (1 - p_n)
    have hZ_pos : ∀ b : Bool, 0 < Z b := by
      intro b
      have hle_quarter : 1 / (2 * ((n : ℝ) + 2)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      cases b
      · dsimp [Z, p_n]; linarith
      · dsimp [Z, p_n]; positivity
    have hZ_int_eq : ∫ b, Z b ∂uniformBoolMeasure = 1 := by
      rw [integral_uniformBoolMeasure]
      dsimp [Z]; simp
    let Q : Measure Bool := uniformBoolMeasure.withDensity (fun b ↦ ENNReal.ofReal (Z b))
    have hQp : IsProbabilityMeasure Q := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
          (ae_of_all _ fun b ↦ (hZ_pos b).le),
        hZ_int_eq, ENNReal.ofReal_one]⟩
    have hQP : Q ≪ uniformBoolMeasure := withDensity_absolutelyContinuous _ _
    have hQ_rn : ∀ᵐ b ∂uniformBoolMeasure, (Q.rnDeriv uniformBoolMeasure b).toReal = Z b :=
      (Measure.rnDeriv_withDensity uniformBoolMeasure
        (measurable_of_countable _)).mono fun b hb ↦ by
        rw [hb, ENNReal.toReal_ofReal (hZ_pos b).le]
    have hfDiv_eq : fDiv φ Q uniformBoolMeasure = ENNReal.ofReal (δseq n) := by
      rw [fDiv_eq_lintegral_of_nonneg hφ_cvx hφ1 (fun t _ ↦ hφ_nn t)
          ((hφ_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) hQP]
      have hae_pt :
          (fun b ↦ ENNReal.ofReal (φ (Q.rnDeriv uniformBoolMeasure b).toReal))
            =ᵐ[uniformBoolMeasure] fun b ↦ ENNReal.ofReal (φ (Z b)) := hQ_rn.mono fun b hb ↦ by
        change ENNReal.ofReal (φ (Q.rnDeriv uniformBoolMeasure b).toReal) =
          ENNReal.ofReal (φ (Z b))
        rw [hb]
      rw [lintegral_congr_ae hae_pt,
        ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
          (ae_of_all _ fun b ↦ hφ_nn _)]
      congr 1
      rw [integral_uniformBoolMeasure]
      dsimp [Z, φ, p_n, δseq]
      field_simp [hn_pos.ne']
      ring
    have hQ_mem : Q ∈ fDivAmbiguityBall φ uniformBoolMeasure (δseq n) :=
      mem_fDivAmbiguityBall_iff.mpr ⟨hQp, (hδseq_pos n).le, hfDiv_eq.le⟩
    have hbdd := bddAbove_image_fDivAmbiguityBall_of_ae_bdd φ uniformBoolMeasure
      (measurable_of_countable X).aemeasurable (M := 1)
      (ae_of_all _ fun b ↦ by cases b <;> simp [X]) (δseq n)
    have hXQ : ∫ b, X b ∂Q = p_n := by
      rw [← integral_toReal_rnDeriv_mul hQP]
      have hcongr :
          (fun b ↦ (Q.rnDeriv uniformBoolMeasure b).toReal * X b) =ᵐ[uniformBoolMeasure]
            fun b ↦ Z b * X b := hQ_rn.mono fun b hb ↦ by dsimp only; rw [hb]
      rw [integral_congr_ae hcongr, integral_uniformBoolMeasure]
      dsimp [Z, X]; ring
    have hXP : ∫ b, X b ∂uniformBoolMeasure = 1 / 2 := by
      rw [integral_uniformBoolMeasure]; simp [X]
    have hcost_ge :
        1 / (2 * ((n : ℝ) + 2)) ≤ fDivAmbiguityCost φ uniformBoolMeasure X (δseq n) := by
      rw [fDivAmbiguityCost_def, ambiguityCost_def, worstCaseExpectation_def]
      have hle := le_csSup hbdd ⟨Q, hQ_mem, rfl⟩
      rw [fDivAmbiguityBall_def] at hle
      dsimp only at hle
      rw [hXQ] at hle
      rw [hXP]
      dsimp [p_n] at hle
      linarith
    have hsqrt_eq : √(δseq n) = (1 / ((n : ℝ) + 2)) ^ 2 := by
      dsimp [δseq]
      rw [show (1 / ((n : ℝ) + 2)) ^ 4 = ((1 / ((n : ℝ) + 2)) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [hsqrt_eq]
    calc ((n : ℝ) + 2) / 2 = (1 / (2 * ((n : ℝ) + 2))) / (1 / ((n : ℝ) + 2)) ^ 2 := by
          field_simp [hn_pos.ne']
      _ ≤ fDivAmbiguityCost φ uniformBoolMeasure X (δseq n) / (1 / ((n : ℝ) + 2)) ^ 2 :=
          div_le_div_of_nonneg_right hcost_ge (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * L)
  have hle := le_of_tendsto_of_tendsto (tendsto_const_nhds (x := ((N : ℝ) + 2) / 2)) hseq_lim
    (eventually_atTop.mpr ⟨N, fun n hn ↦ by
      have h1 := hseq_ge n
      have h2 : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      change ((N : ℝ) + 2) / 2 ≤ fDivAmbiguityCost φ uniformBoolMeasure X (δseq n) / √(δseq n)
      linarith⟩)
  linarith

end Witnesses

end PaperLib.Optimization
