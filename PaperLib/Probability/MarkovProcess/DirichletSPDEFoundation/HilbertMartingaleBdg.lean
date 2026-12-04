module

public import PaperLib.Probability.VariationalSPDE.Solution

import PaperLib.Probability.StochasticCalculus.LevyCharacterization.StoppedEstimate
import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSolution
import PaperLib.Probability.VariationalSPDE.CylindricalIto
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Martingale.LpLimit
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Hilbert-Space Martingale BDG $L^p$ Inequality (`p > 0`) for Cylindrical Wiener Integrals

Establishes the Burkholder–Davis–Gundy $L^p$ maximal inequality for all `p > 0` for continuous
Hilbert-space martingales with continuous nondecreasing quadratic variation (without filtration
completeness or right-continuity) and applies it to cylindrical Hilbert–Schmidt Wiener integrals.

## Main definitions

- `PaperLib.ProbabilityTheory.hilbertBdgConst`: explicit Burkholder–Davis–Gundy constant `C_p`
  for exponent `p > 0`.

## Main results

- `PaperLib.ProbabilityTheory.IsCylindricalInnerIntegral.mart_min`: every cylindrical scalar
  inner stochastic integral `M` stopped at `T` is a genuine `ℱ`-martingale.
- `PaperLib.ProbabilityTheory.integral_stoppedValue_inner_sub_eq_zero`,
  `PaperLib.ProbabilityTheory.good_lambda_hilbert_quadVar`,
  `PaperLib.ProbabilityTheory.lintegral_enorm_sSup_rpow_le_of_hilbert_martingale_quadVar`:
  Hilbert-space stopping orthogonality, Burkholder–Gundy good-`λ` tail inequality, and BDG $L^p$
  (`p > 0`) maximal bound.
- `PaperLib.ProbabilityTheory.IsCylindricalHSWienerIntegral.lintegral_enorm_sSup_rpow_le_bdg`,
  `PaperLib.ProbabilityTheory.IsCylindricalHSWienerIntegral.lintegral_enorm_rpow_le_bdg`,
  `PaperLib.ProbabilityTheory.IsCylindricalHSWienerIntegral.memLp_and_integral_norm_rpow_le_bdg`:
  all-exponent (`p > 0`) BDG $L^p$ maximal and fixed-time inequalities for cylindrical
  Hilbert–Schmidt Wiener integrals.

## References

- D. L. Burkholder, B. J. Davis, and R. F. Gundy, "Integral inequalities for convex functions of
  operators on martingales", *Proc. Sixth Berkeley Symp. Math. Statist. Probab.*, Vol. II, 1972.
- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, Chapter 4, DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology InnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 0. Explicit BDG Constant -/

/-- Explicit Burkholder–Davis–Gundy upper constant for exponent `p > 0`. -/
@[expose] def hilbertBdgConst (p : ℝ) : ℝ := (2 : ℝ) ^ (1 + p + p * (p + 1) / 2)

/-- Definitional formula for `hilbertBdgConst`. -/
theorem hilbertBdgConst_def (p : ℝ) :
    hilbertBdgConst p = (2 : ℝ) ^ (1 + p + p * (p + 1) / 2) := rfl

/-- `hilbertBdgConst p` is strictly positive for every `p : ℝ`. -/
@[simp] theorem hilbertBdgConst_pos (p : ℝ) : 0 < hilbertBdgConst p :=
  Real.rpow_pos_of_pos two_pos _

/-- `hilbertBdgConst p` is nonnegative for every `p : ℝ`. -/
theorem hilbertBdgConst_nonneg (p : ℝ) : 0 ≤ hilbertBdgConst p := (hilbertBdgConst_pos p).le

/-! ### 1. Martingale Property of Cylindrical Scalar Inner Stochastic Integrals -/

section InnerMartingale

/-- Any cylindrical scalar inner stochastic integral `M` stopped at `T` is an `ℱ`-martingale. -/
theorem IsCylindricalInnerIntegral.mart_min
    {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → H} {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsCylindricalInnerIntegral ℱ P β e T X Φ M) :
    Martingale (fun t ω ↦ M (min t T) ω) ℱ P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨Mn, hMn, hlim⟩ := hM.exists_approx
  have hMn_mart : ∀ n : ℕ, Martingale (fun t ω ↦ Mn n (min t T) ω) ℱ P :=
    fun n ↦ (hMn n).mart_min hβ
  have hM_adapt : StronglyAdapted ℱ (fun t ω ↦ M (min t T) ω) :=
    fun t ↦ (hM.hasContinuousSupMoment.stronglyAdapted (min_le_right t T)).mono
      (ℱ.mono (min_le_left t T))
  refine martingale_of_tendsto_eLpNorm_one hMn_mart hM_adapt fun t ↦ ?_
  have htT : min t T ≤ T := min_le_right t T
  have hdiff_int (n : ℕ) : Integrable (fun ω ↦ Mn n (min t T) ω - M (min t T) ω) P :=
    ((((hMn n).hasContinuousSupMoment.memLp_eval htT).mono_exponent one_le_two).integrable
      le_rfl).sub ((hM.hasContinuousSupMoment.memLp_eval htT).integrable le_rfl)
  have hsup_int (n : ℕ) :
      Integrable (fun ω ↦ sSup ((fun s : ℝ≥0 ↦ |Mn n s ω - M s ω|) '' Iic T)) P :=
    integrable_sSup_abs_sub
      (fun s hs ↦ (hMn n).hasContinuousSupMoment.stronglyAdapted hs)
      (fun ω ↦ (hMn n).hasContinuousSupMoment.continuousOn_path ω)
      (((hMn n).hasContinuousSupMoment.memLp_sSup_norm.mono_exponent
        one_le_two).integrable le_rfl)
      (fun s hs ↦ hM.hasContinuousSupMoment.stronglyAdapted hs)
      (fun ω ↦ hM.hasContinuousSupMoment.continuousOn_path ω)
      (hM.hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl)
  have hle_sup (n : ℕ) (ω : Ω) :
      |Mn n (min t T) ω - M (min t T) ω| ≤
        sSup ((fun s : ℝ≥0 ↦ |Mn n s ω - M s ω|) '' Iic T) := by
    have hcont : ContinuousOn (fun s : ℝ≥0 ↦ |Mn n s ω - M s ω|) (Iic T) :=
      (((hMn n).hasContinuousSupMoment.continuousOn_path ω).sub
        (hM.hasContinuousSupMoment.continuousOn_path ω)).abs
    have hIic : IsCompact (Iic T) := by rw [← Set.Icc_bot]; exact isCompact_Icc
    exact le_csSup (hIic.image_of_continuousOn hcont).bddAbove ⟨min t T, htT, rfl⟩
  have hL1_le (n : ℕ) :
      eLpNorm (fun ω ↦ Mn n (min t T) ω - M (min t T) ω) 1 P ≤
        ENNReal.ofReal (∫ ω, sSup ((fun s : ℝ≥0 ↦ |Mn n s ω - M s ω|) '' Iic T) ∂P) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hdiff_int n).aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (hsup_int n)
        (Eventually.of_forall fun ω ↦ (abs_nonneg _).trans (hle_sup n ω))]
    refine lintegral_mono fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hle_sup n ω)
  have hlim_enn :
      Tendsto (fun n ↦
        ENNReal.ofReal (∫ ω, sSup ((fun s : ℝ≥0 ↦ |Mn n s ω - M s ω|) '' Iic T) ∂P))
        atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_enn
    (fun _ ↦ bot_le) hL1_le

end InnerMartingale

/-! ### 2. Hilbert-Space Stopping Orthogonality, Good-`λ`, and Layer-Cake BDG (`p > 0`) -/

section HilbertMartingaleBdgCore

private lemma stoppedProcess_of_continuous_hilbert
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → E} (hX : Martingale X ℱ P) (hc : ∀ ω, Continuous (fun t ↦ X t ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Martingale (stoppedProcess X τ) ℱ P := by
  have hY_sa : StronglyAdapted ℱ (stoppedProcess X τ) :=
    (((hX.stronglyAdapted.isStronglyPredictable_of_continuous hc).isStronglyProgressive
      ).stoppedProcess hτ).stronglyAdapted
  let τd (d : ℕ) (ω : Ω) : WithTop ℝ≥0 := dyadicCeilTime d (τ ω)
  have hMd (d : ℕ) : Martingale (stoppedProcess X (τd d)) ℱ P :=
    hX.stoppedProcess_of_countable_range (hτ.dyadicCeilTime d) (countable_range_dyadicCeilTime τ d)
  refine martingale_of_tendsto_eLpNorm_one hMd hY_sa fun t ↦ ?_
  let κ (d : ℕ) (ω : Ω) : WithTop ℝ≥0 := min (t : WithTop ℝ≥0) (τd d ω)
  have hκ (d : ℕ) : IsStoppingTime ℱ (κ d) := (isStoppingTime_const ℱ t).min (hτ.dyadicCeilTime d)
  have hκ_ae (d : ℕ) : P[X t | (hκ d).measurableSpace] =ᵐ[P] stoppedProcess X (τd d) t := by
    rw [stoppedProcess_eq_stoppedValue]
    exact (hX.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hκ d)
      (fun _ ↦ min_le_left _ _)
      (((countable_singleton (t : WithTop ℝ≥0)).mono range_const_subset).range_min
        (countable_range_dyadicCeilTime τ d))).symm
  have hUI : UniformIntegrable (fun d ↦ stoppedProcess X (τd d) t) 1 P :=
    ((memLp_one_iff_integrable.mpr (hX.integrable t)).uniformIntegrable_condExp le_rfl
      ENNReal.one_ne_top fun d ↦ (hκ d).measurableSpace_le).ae_eq hκ_ae
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun d ↦ stoppedProcess X (τd d) t ω) atTop
      (𝓝 (stoppedProcess X τ t ω)) :=
    .of_forall fun ω ↦ tendsto_stoppedProcess_dyadicCeilTime X τ t ω
      (hc ω).continuousAt.continuousWithinAt
  exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun d ↦ ((hMd d).stronglyAdapted t).mono (ℱ.le t) |>.aestronglyMeasurable)
    (hUI.memLp_of_ae_tendsto hlim_ae) hUI.1 hlim_ae

private lemma stoppedProcess_eq_stoppedValue_of_le {Ω E : Type*} (X : ℝ≥0 → Ω → E)
    {κ : Ω → WithTop ℝ≥0} {T : ℝ≥0} (hκ : ∀ ω, κ ω ≤ (T : WithTop ℝ≥0)) (ω : Ω) :
    stoppedProcess X κ T ω = stoppedValue X κ ω := by
  dsimp only [stoppedProcess, stoppedValue]
  rw [min_eq_right (hκ ω)]

private lemma coe_untopA_eq_self {x : WithTop ℝ≥0} (hx : x ≠ ⊤) :
    ((x.untopA : ℝ≥0) : WithTop ℝ≥0) = x := by
  cases x with
  | top => exact absurd rfl hx
  | coe c => rfl

/-- Orthogonality of a uniformly bounded continuous Hilbert-space martingale at two ordered
bounded stopping times `κ₁ ≤ κ₂ ≤ T`: `∫ ⟪I_{κ₁}, I_{κ₂} - I_{κ₁}⟫_ℝ ∂P = 0`. -/
theorem integral_stoppedValue_inner_sub_eq_zero
    {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {I : ℝ≥0 → Ω → H} (hI : Martingale I ℱ P) (hc : ∀ ω, Continuous (fun t ↦ I t ω))
    {κ₁ κ₂ : Ω → WithTop ℝ≥0} (hκ₁ : IsStoppingTime ℱ κ₁) (hκ₂ : IsStoppingTime ℱ κ₂)
    {T : ℝ≥0} (h12 : ∀ ω, κ₁ ω ≤ κ₂ ω) (h2T : ∀ ω, κ₂ ω ≤ (T : WithTop ℝ≥0))
    {B : ℝ} (hB : 0 ≤ B) (hIb : ∀ t ω, ‖stoppedProcess I κ₂ t ω‖ ≤ B) :
    ∫ ω, ⟪stoppedValue I κ₁ ω, stoppedValue I κ₂ ω - stoppedValue I κ₁ ω⟫_ℝ ∂P = 0 := by
  let X : ℝ≥0 → Ω → H := stoppedProcess I κ₂
  have hX : Martingale X ℱ P := stoppedProcess_of_continuous_hilbert hI hc hκ₂
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦ by
    change Continuous fun t : ℝ≥0 ↦ I (min (t : WithTop ℝ≥0) (κ₂ ω)).untopA ω
    have hcont_u : Continuous fun t : ℝ≥0 ↦ (min (t : WithTop ℝ≥0) (κ₂ ω)).untopA := by
      cases h : κ₂ ω with
      | top =>
        have heq : (fun t : ℝ≥0 ↦ (min (t : WithTop ℝ≥0) (⊤ : WithTop ℝ≥0)).untopA) = id := by
          ext t; simp only [le_top, min_eq_left]; rfl
        rw [heq]; exact continuous_id
      | coe c =>
        have heq : (fun t : ℝ≥0 ↦ (min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA) =
            fun t : ℝ≥0 ↦ min t c := by
          ext t; simp only [← WithTop.coe_min]; rfl
        rw [heq]; exact continuous_id.min continuous_const
    exact (hc ω).comp hcont_u
  have hXT : ∀ ω, X T ω = stoppedValue I κ₂ ω := fun ω ↦
    stoppedProcess_eq_stoppedValue_of_le I h2T ω
  have hXκ₁ : ∀ ω, stoppedValue X κ₁ ω = stoppedValue I κ₁ ω := fun ω ↦ by
    have hfin : κ₁ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top ((h12 ω).trans (h2T ω))
    change I (min ((κ₁ ω).untopA : WithTop ℝ≥0) (κ₂ ω)).untopA ω = I (κ₁ ω).untopA ω
    rw [coe_untopA_eq_self hfin, min_eq_left (h12 ω)]
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (dyadicCeilTime n (κ₁ ω)) (T : WithTop ℝ≥0)
  have hτ_st (n : ℕ) : IsStoppingTime ℱ (τ n) :=
    (hκ₁.dyadicCeilTime n).min (isStoppingTime_const ℱ T)
  have hτ_le (n : ℕ) (ω : Ω) : τ n ω ≤ (T : WithTop ℝ≥0) := min_le_right _ _
  have hτ_cnt (n : ℕ) : (Set.range (τ n)).Countable :=
    (countable_range_dyadicCeilTime κ₁ n).range_min
      ((Set.countable_singleton (T : WithTop ℝ≥0)).mono Set.range_const_subset)
  let F : ℕ → Ω → ℝ := fun n ω ↦ ⟪stoppedValue X (τ n) ω, X T ω - stoppedValue X (τ n) ω⟫_ℝ
  have hF_zero (n : ℕ) : ∫ ω, F n ω ∂P = 0 := by
    have hsm : StronglyMeasurable[(hτ_st n).measurableSpace] (stoppedValue X (τ n)) :=
      hX.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range (hτ_st n) (hτ_cnt n)
    have hce : stoppedValue X (τ n) =ᵐ[P] P[X T | (hτ_st n).measurableSpace] :=
      hX.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hτ_st n) (hτ_le n) (hτ_cnt n)
    have hb_τ : ∀ ω, ‖stoppedValue X (τ n) ω‖ ≤ B := fun ω ↦ hIb _ ω
    have hinn_int : Integrable (fun ω ↦ ⟪stoppedValue X (τ n) ω, X T ω⟫_ℝ) P :=
      Integrable.of_bound
        ((hsm.mono (hτ_st n).measurableSpace_le).aestronglyMeasurable.inner
          ((hX.stronglyAdapted T).mono (ℱ.le T)).aestronglyMeasurable) (B * B)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hb_τ ω) (hIb T ω) (norm_nonneg _) hB))
    have hsq_int :
        Integrable (fun ω ↦ ⟪stoppedValue X (τ n) ω, stoppedValue X (τ n) ω⟫_ℝ) P :=
      Integrable.of_bound
        ((hsm.mono (hτ_st n).measurableSpace_le).aestronglyMeasurable.inner
          (hsm.mono (hτ_st n).measurableSpace_le).aestronglyMeasurable) (B * B)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hb_τ ω) (hb_τ ω) (norm_nonneg _) hB))
    have hpull := condExp_stronglyMeasurable_bilin_of_bound (B := innerSL ℝ)
      (hτ_st n).measurableSpace_le hsm (hX.integrable T) B (.of_forall hb_τ)
    have heq_int : ∫ ω, ⟪stoppedValue X (τ n) ω, X T ω⟫_ℝ ∂P =
        ∫ ω, ⟪stoppedValue X (τ n) ω, stoppedValue X (τ n) ω⟫_ℝ ∂P := by
      calc ∫ ω, ⟪stoppedValue X (τ n) ω, X T ω⟫_ℝ ∂P
          = ∫ ω, innerSL ℝ (stoppedValue X (τ n) ω) (X T ω) ∂P := by
            simp_rw [innerSL_apply_apply]
        _ = ∫ ω, P[fun ω' ↦ innerSL ℝ (stoppedValue X (τ n) ω') (X T ω') |
              (hτ_st n).measurableSpace] ω ∂P :=
            (integral_condExp (hτ_st n).measurableSpace_le).symm
        _ = ∫ ω, innerSL ℝ (stoppedValue X (τ n) ω)
              (P[X T | (hτ_st n).measurableSpace] ω) ∂P :=
            integral_congr_ae hpull
        _ = ∫ ω, ⟪stoppedValue X (τ n) ω, stoppedValue X (τ n) ω⟫_ℝ ∂P :=
            integral_congr_ae (hce.mono fun ω hω ↦ by simp only [hω, innerSL_apply_apply])
    have hsub : (fun ω ↦ F n ω) = fun ω ↦
        ⟪stoppedValue X (τ n) ω, X T ω⟫_ℝ -
          ⟪stoppedValue X (τ n) ω, stoppedValue X (τ n) ω⟫_ℝ := by
      ext ω; simp only [F, inner_sub_right]
    rw [hsub, integral_sub hinn_int hsq_int, heq_int, sub_self]
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) P := by
    have hsm := (hX.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range
      (hτ_st n) (hτ_cnt n)).mono (hτ_st n).measurableSpace_le
    exact (hsm.inner (((hX.stronglyAdapted T).mono (ℱ.le T)).sub hsm)).aestronglyMeasurable
  have hF_bdd (n : ℕ) : ∀ᵐ ω ∂P, ‖F n ω‖ ≤ B * (2 * B) := .of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]
    have h1 : ‖stoppedValue X (τ n) ω‖ ≤ B := hIb (τ n ω).untopA ω
    have h2 : ‖X T ω‖ ≤ B := hIb T ω
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul h1 ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) hB
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop
      (𝓝 ⟪stoppedValue I κ₁ ω, stoppedValue I κ₂ ω - stoppedValue I κ₁ ω⟫_ℝ) := by
    refine .of_forall fun ω ↦ ?_
    have hfin : κ₁ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top ((h12 ω).trans (h2T ω))
    have hτ_tend : Tendsto (fun n ↦ τ n ω) atTop (𝓝 (κ₁ ω)) := by
      have hmin := (tendsto_dyadicCeilTime (κ₁ ω)).min (tendsto_const_nhds (x := (T : WithTop ℝ≥0)))
      rwa [min_eq_left ((h12 ω).trans (h2T ω))] at hmin
    have hτ_ge : ∀ᶠ n in atTop, κ₁ ω ≤ τ n ω :=
      .of_forall fun n ↦ le_min (le_dyadicCeilTime n (κ₁ ω)) ((h12 ω).trans (h2T ω))
    have hX_lim : Tendsto (fun n ↦ stoppedValue X (τ n) ω) atTop (𝓝 (stoppedValue I κ₁ ω)) := by
      rw [← hXκ₁ ω]
      exact tendsto_stoppedValue_of_tendsto_of_le X hfin hτ_tend hτ_ge
        (hX_cont ω).continuousAt.continuousWithinAt
    rw [← hXT ω]
    exact hX_lim.inner (tendsto_const_nhds.sub hX_lim)
  have htend := tendsto_integral_of_dominated_convergence (fun _ ↦ B * (2 * B)) hF_meas
    (integrable_const _) hF_bdd hF_lim
  simp_rw [hF_zero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

private lemma norm_stoppedProcess_min_hittingAfter_le {Ω H : Type*} [NormedAddCommGroup H]
    {I : ℝ≥0 → Ω → H} (hc : ∀ ω, Continuous (fun t ↦ I t ω)) (h0 : ∀ ω, I 0 ω = 0)
    {K : ℝ} (hK : 0 < K) (ρ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    ‖stoppedProcess I
      (fun ω' ↦ min (hittingAfter (fun u ω'' ↦ ‖I u ω''‖) (Set.Ici K) 0 ω') (ρ ω')) t ω‖ ≤
      K := by
  let W : ℝ≥0 → Ω → ℝ := fun u ω' ↦ ‖I u ω'‖
  have hW_cont : ∀ ω', Continuous (fun u ↦ W u ω') := fun ω' ↦ (hc ω').norm
  have hW0 : ∀ ω', W 0 ω' = 0 := fun ω' ↦ by simp [W, h0 ω']
  let τ : Ω → WithTop ℝ≥0 := hittingAfter (fun u ω'' ↦ |W u ω''|) (Set.Ici K) 0
  have hτ_eq : τ = hittingAfter (fun u ω'' ↦ ‖I u ω''‖) (Set.Ici K) 0 := by
    dsimp only [τ, W]; simp_rw [abs_norm]
  let r : ℝ≥0 := (min (t : WithTop ℝ≥0) (ρ ω)).untopA
  have hr_coe : (r : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (ρ ω) := by
    cases hρ : ρ ω with
    | top => simp only [r, hρ, le_top, min_eq_left]; rfl
    | coe c => simp only [r, hρ, ← WithTop.coe_min]; rfl
  have hmin : min (t : WithTop ℝ≥0) (min (τ ω) (ρ ω)) = min (r : WithTop ℝ≥0) (τ ω) := by
    rw [hr_coe, min_comm (τ ω) (ρ ω), min_assoc]
  rw [← hτ_eq, ← abs_norm]
  change |W (min (t : WithTop ℝ≥0) (min (τ ω) (ρ ω))).untopA ω| ≤ K
  rw [hmin]
  exact abs_stoppedProcess_hittingAfter_Ici_le hW_cont hW0 hK r ω

private lemma abs_stoppedProcess_min_hittingAfter_real_le {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (h0 : ∀ ω, W 0 ω = 0)
    {K : ℝ} (hK : 0 < K) (ρ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    |stoppedProcess W
      (fun ω' ↦ min (hittingAfter (fun u ω'' ↦ |W u ω''|) (Set.Ici K) 0 ω') (ρ ω')) t ω| ≤
      K := by
  let τ : Ω → WithTop ℝ≥0 := hittingAfter (fun u ω'' ↦ |W u ω''|) (Set.Ici K) 0
  let r : ℝ≥0 := (min (t : WithTop ℝ≥0) (ρ ω)).untopA
  have hr_coe : (r : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (ρ ω) := by
    cases hρ : ρ ω with
    | top => simp only [r, hρ, le_top, min_eq_left]; rfl
    | coe c => simp only [r, hρ, ← WithTop.coe_min]; rfl
  have hmin : min (t : WithTop ℝ≥0) (min (τ ω) (ρ ω)) = min (r : WithTop ℝ≥0) (τ ω) := by
    rw [hr_coe, min_comm (τ ω) (ρ ω), min_assoc]
  change |W (min (t : WithTop ℝ≥0) (min (τ ω) (ρ ω))).untopA ω| ≤ K
  rw [hmin]
  exact abs_stoppedProcess_hittingAfter_Ici_le hc h0 hK r ω

private lemma le_sSup_norm_Icc_iff_hittingAfter_le {Ω H : Type*} [NormedAddCommGroup H]
    {I : ℝ≥0 → Ω → H} (hc : ∀ ω, Continuous (fun t ↦ I t ω)) (T : ℝ≥0) (c : ℝ) (ω : Ω) :
    c ≤ sSup ((fun t ↦ ‖I t ω‖) '' Set.Icc 0 T) ↔
      hittingAfter (fun u ω' ↦ ‖I u ω'‖) (Set.Ici c) 0 ω ≤ (T : WithTop ℝ≥0) := by
  rw [isClosed_Ici.hittingAfter_le_iff (hc ω).norm]
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr bot_le)
    (hc ω).norm.continuousOn
  have hsup : sSup ((fun t ↦ ‖I t ω‖) '' Set.Icc 0 T) = ‖I t₀ ω‖ := by
    refine le_antisymm ?_ (le_csSup (isCompact_Icc.image (hc ω).norm).bddAbove ⟨t₀, ht₀, rfl⟩)
    refine csSup_le ((Set.nonempty_Icc.mpr bot_le).image _) ?_
    rintro _ ⟨u, hu, rfl⟩; exact hmax hu
  rw [hsup]
  exact ⟨fun h ↦ ⟨t₀, ht₀, h⟩, fun ⟨u, hu, hcu⟩ ↦ hcu.trans (hmax hu)⟩

/-- **Burkholder–Gundy good-`λ` inequality** for an everywhere-continuous Hilbert-space
`ℱ`-martingale `I` starting at `0` with continuous nondecreasing quadratic variation `A`. -/
theorem good_lambda_hilbert_quadVar
    {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {I : ℝ≥0 → Ω → H} {A : ℝ≥0 → Ω → ℝ}
    (hI : Martingale I ℱ P) (hI_cont : ∀ ω, Continuous (fun t ↦ I t ω))
    (hI0 : ∀ ω, I 0 ω = 0) (hA_sa : StronglyAdapted ℱ A)
    (hA_cont : ∀ ω, Continuous (fun t ↦ A t ω)) (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hA0 : ∀ ω, A 0 ω = 0) (hQV : Martingale (fun t ω ↦ ‖I t ω‖ ^ 2 - A t ω) ℱ P)
    (T : ℝ≥0) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    P {ω | 2 * lam ≤ sSup ((fun t ↦ ‖I t ω‖) '' Set.Icc 0 T)} ≤
      ENNReal.ofReal (δ ^ 2) * P {ω | lam ≤ sSup ((fun t ↦ ‖I t ω‖) '' Set.Icc 0 T)} +
        P {ω | δ * lam ≤ Real.sqrt (A T ω)} := by
  let Istar : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ ‖I t ω‖) '' Set.Icc 0 T)
  let τ₁ : Ω → WithTop ℝ≥0 := hittingAfter (fun u ω ↦ ‖I u ω‖) (Set.Ici lam) 0
  let τ₂ : Ω → WithTop ℝ≥0 := hittingAfter (fun u ω ↦ ‖I u ω‖) (Set.Ici (2 * lam)) 0
  let σ : Ω → WithTop ℝ≥0 := hittingAfter A (Set.Ici ((δ * lam) ^ 2)) 0
  let κ₁ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ₁ ω) (min (σ ω) (T : WithTop ℝ≥0))
  let κ₂ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ₂ ω) (min (σ ω) (T : WithTop ℝ≥0))
  have hI_norm : Adapted ℱ (fun u ω ↦ ‖I u ω‖) := fun t ↦
    (hI.stronglyAdapted t).norm.measurable
  have hτ₁ : IsStoppingTime ℱ τ₁ :=
    hI_norm.isStoppingTime_hittingAfter_of_isClosed (fun ω ↦ (hI_cont ω).norm) isClosed_Ici 0
  have hτ₂ : IsStoppingTime ℱ τ₂ :=
    hI_norm.isStoppingTime_hittingAfter_of_isClosed (fun ω ↦ (hI_cont ω).norm) isClosed_Ici 0
  have hσ : IsStoppingTime ℱ σ :=
    hA_sa.adapted.isStoppingTime_hittingAfter_of_isClosed hA_cont isClosed_Ici 0
  have hκ₁ : IsStoppingTime ℱ κ₁ := hτ₁.min (hσ.min (isStoppingTime_const ℱ T))
  have hκ₂ : IsStoppingTime ℱ κ₂ := hτ₂.min (hσ.min (isStoppingTime_const ℱ T))
  have hτ12 : ∀ ω, τ₁ ω ≤ τ₂ ω := fun ω ↦ by
    by_cases htop : τ₂ ω = ⊤
    · simp [htop]
    · obtain ⟨u, hu, hu0, hum⟩ := isClosed_Ici.exists_hittingAfter_eq (hI_cont ω).norm htop
      dsimp only [τ₁, τ₂]; rw [hu]
      exact hittingAfter_le_of_mem hu0 (show lam ≤ ‖I u ω‖ by linarith [Set.mem_Ici.mp hum])
  have hκ12 : ∀ ω, κ₁ ω ≤ κ₂ ω := fun ω ↦ min_le_min_right _ (hτ12 ω)
  have hκ2T : ∀ ω, κ₂ ω ≤ (T : WithTop ℝ≥0) := fun ω ↦ (min_le_right _ _).trans (min_le_right _ _)
  have hκ1T : ∀ ω, κ₁ ω ≤ (T : WithTop ℝ≥0) := fun ω ↦ (hκ12 ω).trans (hκ2T ω)
  have hI1_bdd : ∀ t ω, ‖stoppedProcess I κ₁ t ω‖ ≤ lam := fun t ω ↦
    norm_stoppedProcess_min_hittingAfter_le hI_cont hI0 hlam _ t ω
  have hI2_bdd : ∀ t ω, ‖stoppedProcess I κ₂ t ω‖ ≤ 2 * lam := fun t ω ↦
    norm_stoppedProcess_min_hittingAfter_le hI_cont hI0 (by positivity) _ t ω
  have hA_nonneg : ∀ t ω, 0 ≤ A t ω := fun t ω ↦ by rw [← hA0 ω]; exact hA_mono ω bot_le
  have hA_bdd : ∀ (ρ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω),
      |stoppedProcess A (fun ω' ↦ min (σ ω') (ρ ω')) t ω| ≤ (δ * lam) ^ 2 := by
    intro ρ t ω
    have hσ_eq : σ = hittingAfter (fun u ω' ↦ |A u ω'|) (Set.Ici ((δ * lam) ^ 2)) 0 := by
      dsimp only [σ]; congr 1; funext u ω'; exact (abs_of_nonneg (hA_nonneg u ω')).symm
    rw [hσ_eq]
    exact abs_stoppedProcess_min_hittingAfter_real_le hA_cont hA0 (by positivity) ρ t ω
  have hQV_int : ∀ (κ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ κ → (∀ ω, κ ω ≤ (T : WithTop ℝ≥0)) →
      ∀ (BI BA : ℝ), (∀ ω, ‖stoppedValue I κ ω‖ ≤ BI) → (∀ ω, |stoppedValue A κ ω| ≤ BA) →
        ∫ ω, ‖stoppedValue I κ ω‖ ^ 2 ∂P = ∫ ω, stoppedValue A κ ω ∂P := by
    intro κ hκ hκT BI BA hBI hBA
    have hst := stoppedProcess_of_continuous_hilbert hQV
      (fun ω ↦ (((hI_cont ω).norm).pow 2).sub (hA_cont ω)) hκ
    have h0_int : ∫ ω, stoppedProcess (fun t ω ↦ ‖I t ω‖ ^ 2 - A t ω) κ T ω ∂P = 0 := by
      calc ∫ ω, stoppedProcess (fun t ω ↦ ‖I t ω‖ ^ 2 - A t ω) κ T ω ∂P
          = ∫ ω, P[stoppedProcess (fun t ω ↦ ‖I t ω‖ ^ 2 - A t ω) κ T | ℱ 0] ω ∂P :=
            (integral_condExp (ℱ.le 0)).symm
        _ = ∫ ω, stoppedProcess (fun t ω ↦ ‖I t ω‖ ^ 2 - A t ω) κ 0 ω ∂P :=
            integral_congr_ae (hst.condExp_ae_eq bot_le)
        _ = 0 := by
            have hz : ∀ ω, stoppedProcess (fun t ω ↦ ‖I t ω‖ ^ 2 - A t ω) κ 0 ω = 0 := fun ω ↦ by
              dsimp only [stoppedProcess]
              have hm0 : min ((0 : ℝ≥0) : WithTop ℝ≥0) (κ ω) = (0 : ℝ≥0) := min_eq_left bot_le
              rw [hm0]; simp [hI0, hA0]
            simp [hz]
    have hpt : ∀ ω, stoppedProcess (fun t ω ↦ ‖I t ω‖ ^ 2 - A t ω) κ T ω =
        ‖stoppedValue I κ ω‖ ^ 2 - stoppedValue A κ ω := fun ω ↦
      stoppedProcess_eq_stoppedValue_of_le (fun t ω ↦ ‖I t ω‖ ^ 2 - A t ω) hκT ω
    simp_rw [hpt] at h0_int
    have hIκ_sm : StronglyMeasurable (stoppedValue I κ) := by
      have := ((stoppedProcess_of_continuous_hilbert hI hI_cont hκ).stronglyAdapted T).mono (ℱ.le T)
      have heq : stoppedProcess I κ T = stoppedValue I κ :=
        funext fun ω ↦ stoppedProcess_eq_stoppedValue_of_le I hκT ω
      rwa [heq] at this
    have hAκ_sm : StronglyMeasurable (stoppedValue A κ) := by
      have hAsa := ((((hA_sa.isStronglyPredictable_of_continuous hA_cont).isStronglyProgressive
        ).stoppedProcess hκ).stronglyAdapted T).mono (ℱ.le T)
      have heq : stoppedProcess A κ T = stoppedValue A κ :=
        funext fun ω ↦ stoppedProcess_eq_stoppedValue_of_le A hκT ω
      rwa [heq] at hAsa
    have hIκ_sq_int : Integrable (fun ω ↦ ‖stoppedValue I κ ω‖ ^ 2) P :=
      Integrable.of_bound (hIκ_sm.norm.pow 2).aestronglyMeasurable (BI ^ 2) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hBI ω) 2)
    have hAκ_int : Integrable (stoppedValue A κ) P :=
      Integrable.of_bound hAκ_sm.aestronglyMeasurable BA (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hBA ω)
    rw [integral_sub hIκ_sq_int hAκ_int] at h0_int
    exact sub_eq_zero.mp h0_int
  have hI1_val_bdd : ∀ ω, ‖stoppedValue I κ₁ ω‖ ≤ lam := fun ω ↦ by
    rw [← stoppedProcess_eq_stoppedValue_of_le I hκ1T ω]; exact hI1_bdd T ω
  have hI2_val_bdd : ∀ ω, ‖stoppedValue I κ₂ ω‖ ≤ 2 * lam := fun ω ↦ by
    rw [← stoppedProcess_eq_stoppedValue_of_le I hκ2T ω]; exact hI2_bdd T ω
  have hA1_val_bdd : ∀ ω, |stoppedValue A κ₁ ω| ≤ (δ * lam) ^ 2 := fun ω ↦ by
    have h := hA_bdd (fun ω' ↦ min (τ₁ ω') (T : WithTop ℝ≥0)) T ω
    have hmin : min (T : WithTop ℝ≥0) (min (σ ω) (min (τ₁ ω) (T : WithTop ℝ≥0))) = κ₁ ω := by
      dsimp only [κ₁]
      refine le_antisymm
        (le_min ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          (le_min ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _)))
        (le_min ((min_le_right _ _).trans (min_le_right _ _))
          (le_min ((min_le_right _ _).trans (min_le_left _ _))
            (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)))))
    change |A (min (T : WithTop ℝ≥0) (min (σ ω) (min (τ₁ ω) (T : WithTop ℝ≥0)))).untopA ω| ≤ _ at h
    rwa [hmin] at h
  have hA2_val_bdd : ∀ ω, |stoppedValue A κ₂ ω| ≤ (δ * lam) ^ 2 := fun ω ↦ by
    have h := hA_bdd (fun ω' ↦ min (τ₂ ω') (T : WithTop ℝ≥0)) T ω
    have hmin : min (T : WithTop ℝ≥0) (min (σ ω) (min (τ₂ ω) (T : WithTop ℝ≥0))) = κ₂ ω := by
      dsimp only [κ₂]
      refine le_antisymm
        (le_min ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          (le_min ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _)))
        (le_min ((min_le_right _ _).trans (min_le_right _ _))
          (le_min ((min_le_right _ _).trans (min_le_left _ _))
            (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)))))
    change |A (min (T : WithTop ℝ≥0) (min (σ ω) (min (τ₂ ω) (T : WithTop ℝ≥0)))).untopA ω| ≤ _ at h
    rwa [hmin] at h
  have hI1_sm : StronglyMeasurable (stoppedValue I κ₁) := by
    have := ((stoppedProcess_of_continuous_hilbert hI hI_cont hκ₁).stronglyAdapted T).mono (ℱ.le T)
    have heq : stoppedProcess I κ₁ T = stoppedValue I κ₁ :=
      funext fun ω ↦ stoppedProcess_eq_stoppedValue_of_le I hκ1T ω
    rwa [heq] at this
  have hI2_sm : StronglyMeasurable (stoppedValue I κ₂) := by
    have := ((stoppedProcess_of_continuous_hilbert hI hI_cont hκ₂).stronglyAdapted T).mono (ℱ.le T)
    have heq : stoppedProcess I κ₂ T = stoppedValue I κ₂ :=
      funext fun ω ↦ stoppedProcess_eq_stoppedValue_of_le I hκ2T ω
    rwa [heq] at this
  have hA1_sm : StronglyMeasurable (stoppedValue A κ₁) := by
    have hAsa := ((((hA_sa.isStronglyPredictable_of_continuous hA_cont).isStronglyProgressive
      ).stoppedProcess hκ₁).stronglyAdapted T).mono (ℱ.le T)
    have heq : stoppedProcess A κ₁ T = stoppedValue A κ₁ :=
      funext fun ω ↦ stoppedProcess_eq_stoppedValue_of_le A hκ1T ω
    rwa [heq] at hAsa
  have hA2_sm : StronglyMeasurable (stoppedValue A κ₂) := by
    have hAsa := ((((hA_sa.isStronglyPredictable_of_continuous hA_cont).isStronglyProgressive
      ).stoppedProcess hκ₂).stronglyAdapted T).mono (ℱ.le T)
    have heq : stoppedProcess A κ₂ T = stoppedValue A κ₂ :=
      funext fun ω ↦ stoppedProcess_eq_stoppedValue_of_le A hκ2T ω
    rwa [heq] at hAsa
  have hI1_sq_int : Integrable (fun ω ↦ ‖stoppedValue I κ₁ ω‖ ^ 2) P :=
    Integrable.of_bound (hI1_sm.norm.pow 2).aestronglyMeasurable (lam ^ 2) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hI1_val_bdd ω) 2)
  have hI2_sq_int : Integrable (fun ω ↦ ‖stoppedValue I κ₂ ω‖ ^ 2) P :=
    Integrable.of_bound (hI2_sm.norm.pow 2).aestronglyMeasurable ((2 * lam) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hI2_val_bdd ω) 2)
  have hcross_int : Integrable
      (fun ω ↦ ⟪stoppedValue I κ₁ ω, stoppedValue I κ₂ ω - stoppedValue I κ₁ ω⟫_ℝ) P :=
    Integrable.of_bound (hI1_sm.inner (hI2_sm.sub hI1_sm)).aestronglyMeasurable (lam * (3 * lam))
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hI1_val_bdd ω)
          ((norm_sub_le _ _).trans (by linarith [hI2_val_bdd ω, hI1_val_bdd ω]))
          (norm_nonneg _) hlam.le))
  have hA1_int : Integrable (stoppedValue A κ₁) P :=
    Integrable.of_bound hA1_sm.aestronglyMeasurable ((δ * lam) ^ 2)
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hA1_val_bdd ω)
  have hA2_int : Integrable (stoppedValue A κ₂) P :=
    Integrable.of_bound hA2_sm.aestronglyMeasurable ((δ * lam) ^ 2)
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hA2_val_bdd ω)
  have hdiff_sq_eq : ∫ ω, ‖stoppedValue I κ₂ ω - stoppedValue I κ₁ ω‖ ^ 2 ∂P =
      ∫ ω, (stoppedValue A κ₂ ω - stoppedValue A κ₁ ω) ∂P := by
    have halg : (fun ω ↦ ‖stoppedValue I κ₂ ω - stoppedValue I κ₁ ω‖ ^ 2) = fun ω ↦
        (‖stoppedValue I κ₂ ω‖ ^ 2 - ‖stoppedValue I κ₁ ω‖ ^ 2) -
          2 * ⟪stoppedValue I κ₁ ω, stoppedValue I κ₂ ω - stoppedValue I κ₁ ω⟫_ℝ := by
      ext ω
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_comm (stoppedValue I κ₁ ω) (stoppedValue I κ₂ ω)]
      ring
    have hI21_int : Integrable
        (fun ω ↦ ‖stoppedValue I κ₂ ω‖ ^ 2 - ‖stoppedValue I κ₁ ω‖ ^ 2) P :=
      hI2_sq_int.sub hI1_sq_int
    rw [halg, integral_sub hI21_int (hcross_int.const_mul 2),
      integral_const_mul, integral_stoppedValue_inner_sub_eq_zero hI hI_cont hκ₁ hκ₂ hκ12 hκ2T
        (by positivity) hI2_bdd,
      mul_zero, sub_zero, integral_sub hI2_sq_int hI1_sq_int,
      hQV_int κ₂ hκ₂ hκ2T (2 * lam) ((δ * lam) ^ 2) hI2_val_bdd hA2_val_bdd,
      hQV_int κ₁ hκ₁ hκ1T lam ((δ * lam) ^ 2) hI1_val_bdd hA1_val_bdd,
      integral_sub hA2_int hA1_int]
  let E : Set Ω := {ω | 2 * lam ≤ Istar ω ∧ A T ω < (δ * lam) ^ 2}
  let F : Set Ω := {ω | lam ≤ Istar ω}
  have hIstar_m : Measurable Istar := by
    have heq : Istar = fun ω ↦ sSup ((fun t ↦ ‖I t ω‖) '' Set.Iic T) := by
      funext ω; dsimp only [Istar]; rw [← Set.Icc_bot]; rfl
    rw [heq]
    exact measurable_sSup_norm_image_Iic (fun t _ ↦ (hI.stronglyAdapted t).mono (ℱ.le t))
      fun ω ↦ (hI_cont ω).continuousOn
  have hAT_m : Measurable (A T) := ((hA_sa T).mono (ℱ.le T)).measurable
  have hE_m : MeasurableSet E :=
    (hIstar_m measurableSet_Ici).inter (hAT_m measurableSet_Iio)
  have hF_m : MeasurableSet F := hIstar_m measurableSet_Ici
  have hlow : ∀ ω, E.indicator (fun _ ↦ lam ^ 2) ω ≤
      ‖stoppedValue I κ₂ ω - stoppedValue I κ₁ ω‖ ^ 2 := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      have hτ2_le : τ₂ ω ≤ (T : WithTop ℝ≥0) :=
        (le_sSup_norm_Icc_iff_hittingAfter_le hI_cont T (2 * lam) ω).mp hω.1
      have hT_lt_σ : (T : WithTop ℝ≥0) < σ ω := by
        by_contra hle; push Not at hle
        obtain ⟨u, hu, huA⟩ := (isClosed_Ici.hittingAfter_le_iff (hA_cont ω)).mp hle
        have : (δ * lam) ^ 2 ≤ A T ω := (Set.mem_Ici.mp huA).trans (hA_mono ω hu.2)
        linarith [hω.2]
      have hκ2_eq : κ₂ ω = τ₂ ω := by
        simp only [κ₂, min_eq_right hT_lt_σ.le, min_eq_left hτ2_le]
      have hτ2_ne : τ₂ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hτ2_le
      obtain ⟨u₂, hu₂, _, hu₂m⟩ := isClosed_Ici.exists_hittingAfter_eq (hI_cont ω).norm hτ2_ne
      have hI2_ge : 2 * lam ≤ ‖stoppedValue I κ₂ ω‖ := by
        rw [stoppedValue, hκ2_eq]; dsimp only [τ₂]; rw [hu₂]; exact Set.mem_Ici.mp hu₂m
      have hdiff_ge : lam ≤ ‖stoppedValue I κ₂ ω - stoppedValue I κ₁ ω‖ := by
        have htri := norm_sub_norm_le (stoppedValue I κ₂ ω) (stoppedValue I κ₁ ω)
        linarith [hI1_val_bdd ω]
      exact pow_le_pow_left₀ hlam.le hdiff_ge 2
    · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
  have hup : ∀ ω, stoppedValue A κ₂ ω - stoppedValue A κ₁ ω ≤
      F.indicator (fun _ ↦ (δ * lam) ^ 2) ω := by
    intro ω
    by_cases hω : ω ∈ F
    · rw [Set.indicator_of_mem hω]
      have hA1_nn : 0 ≤ stoppedValue A κ₁ ω := hA_nonneg _ ω
      have hA2_le : stoppedValue A κ₂ ω ≤ (δ * lam) ^ 2 :=
        (le_abs_self _).trans (hA2_val_bdd ω)
      linarith
    · rw [Set.indicator_of_notMem hω]
      have hT_lt_τ1 : (T : WithTop ℝ≥0) < τ₁ ω := by
        by_contra hle; push Not at hle
        exact hω ((le_sSup_norm_Icc_iff_hittingAfter_le hI_cont T lam ω).mpr hle)
      have hT_lt_τ2 : (T : WithTop ℝ≥0) < τ₂ ω := lt_of_lt_of_le hT_lt_τ1 (hτ12 ω)
      have hκ1_eq : κ₁ ω = min (σ ω) (T : WithTop ℝ≥0) :=
        min_eq_right ((min_le_right _ _).trans hT_lt_τ1.le)
      have hκ2_eq : κ₂ ω = min (σ ω) (T : WithTop ℝ≥0) :=
        min_eq_right ((min_le_right _ _).trans hT_lt_τ2.le)
      rw [stoppedValue, stoppedValue, hκ1_eq, hκ2_eq, sub_self]
  have hdiff_sq_int :
      Integrable (fun ω ↦ ‖stoppedValue I κ₂ ω - stoppedValue I κ₁ ω‖ ^ 2) P :=
    Integrable.of_bound ((hI2_sm.sub hI1_sm).norm.pow 2).aestronglyMeasurable ((3 * lam) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith [hI2_val_bdd ω, hI1_val_bdd ω])) 2)
  have hI1 : lam ^ 2 * P.real E ≤ ∫ ω, ‖stoppedValue I κ₂ ω - stoppedValue I κ₁ ω‖ ^ 2 ∂P := by
    calc lam ^ 2 * P.real E
        = ∫ ω, E.indicator (fun _ ↦ lam ^ 2) ω ∂P := by
          rw [integral_indicator_const _ hE_m, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, ‖stoppedValue I κ₂ ω - stoppedValue I κ₁ ω‖ ^ 2 ∂P :=
          integral_mono ((integrable_const _).indicator hE_m) hdiff_sq_int hlow
  have hI2 : ∫ ω, (stoppedValue A κ₂ ω - stoppedValue A κ₁ ω) ∂P ≤ (δ * lam) ^ 2 * P.real F := by
    calc ∫ ω, (stoppedValue A κ₂ ω - stoppedValue A κ₁ ω) ∂P
        ≤ ∫ ω, F.indicator (fun _ ↦ (δ * lam) ^ 2) ω ∂P :=
          integral_mono (hA2_int.sub hA1_int) ((integrable_const _).indicator hF_m) hup
      _ = (δ * lam) ^ 2 * P.real F := by
          rw [integral_indicator_const _ hF_m, smul_eq_mul, mul_comm]
  have hPE_real : P.real E ≤ δ ^ 2 * P.real F := by
    have hchain : lam ^ 2 * P.real E ≤ (δ * lam) ^ 2 * P.real F := by
      linarith [hI1, hI2, hdiff_sq_eq]
    have hlam2 : 0 < lam ^ 2 := by positivity
    nlinarith [mul_pow δ lam 2]
  have hPE_enn : P E ≤ ENNReal.ofReal (δ ^ 2) * P F := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P E), ← ENNReal.ofReal_toReal (measure_ne_top P F),
      ← ENNReal.ofReal_mul (sq_nonneg δ)]
    exact ENNReal.ofReal_le_ofReal hPE_real
  have hsub : {ω | 2 * lam ≤ Istar ω} ⊆ E ∪ {ω | δ * lam ≤ Real.sqrt (A T ω)} := by
    intro ω hω
    by_cases hA : A T ω < (δ * lam) ^ 2
    · exact Or.inl ⟨hω, hA⟩
    · push Not at hA
      refine Or.inr ?_
      have := Real.sqrt_le_sqrt hA
      rwa [Real.sqrt_sq (by positivity)] at this
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by gcongr))

private lemma lintegral_ofReal_rpow_eq_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hf_m : Measurable f)
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂P =
      ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ f ω} * ENNReal.ofReal (p * t ^ (p - 1)) := by
  have hg_int : ∀ t > 0, IntervalIntegrable (fun u : ℝ ↦ p * u ^ (p - 1)) volume 0 t :=
    fun t _ ↦ (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul p
  have hg_nn : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ p * u ^ (p - 1) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
      mul_nonneg hp.le (Real.rpow_nonneg hu.le _)
  have hlc := lintegral_comp_eq_lintegral_meas_le_mul P (.of_forall hf_nn) hf_m.aemeasurable
    hg_int hg_nn
  rw [← hlc]
  refine lintegral_congr fun ω ↦ ?_
  congr 1
  rw [intervalIntegral.integral_const_mul,
    _root_.integral_rpow (Or.inl (by linarith : -1 < p - 1)), sub_add_cancel,
    Real.zero_rpow hp.ne', sub_zero, mul_div_cancel₀ _ hp.ne']

private lemma lintegral_Ioc_scale_tail (g : ℝ → ℝ≥0∞) (hg : Antitone g) {c p R : ℝ}
    (hc : 0 < c) :
    ∫⁻ lam in Set.Ioc 0 (R / c), g (c * lam) * ENNReal.ofReal (p * lam ^ (p - 1)) =
      ENNReal.ofReal (c ^ (-p)) *
        ∫⁻ u in Set.Ioc 0 R, g u * ENNReal.ofReal (p * u ^ (p - 1)) := by
  let F : ℝ → ℝ≥0∞ := fun u ↦
    (Set.Ioc 0 R).indicator (fun v ↦ g v * ENNReal.ofReal (p * v ^ (p - 1))) u
  have hF_m : Measurable F :=
    (hg.measurable.mul (((measurable_id.pow_const (p - 1)).const_mul p).ennreal_ofReal)).indicator
      measurableSet_Ioc
  have hmap : ∫⁻ u, F u ∂(Measure.map (c * ·) volume) = ∫⁻ lam, F (c * lam) :=
    lintegral_map hF_m (measurable_const_mul c)
  rw [Real.map_volume_mul_left hc.ne', lintegral_smul_measure, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hc)] at hmap
  let G : ℝ → ℝ≥0∞ := (Set.Ioc 0 (R / c)).indicator
    (fun x ↦ g (c * x) * ENNReal.ofReal (p * x ^ (p - 1)))
  have hG_m : Measurable G :=
    ((hg.measurable.comp (measurable_const_mul c)).mul
      (((measurable_id.pow_const (p - 1)).const_mul p).ennreal_ofReal)).indicator measurableSet_Ioc
  have hpre : ∀ lam : ℝ, F (c * lam) = ENNReal.ofReal (c ^ (p - 1)) * G lam := by
    intro lam
    by_cases hlam : lam ∈ Set.Ioc 0 (R / c)
    · have hclam : c * lam ∈ Set.Ioc 0 R :=
        ⟨mul_pos hc hlam.1, (le_div_iff₀' hc).mp hlam.2⟩
      simp only [F, G, Set.indicator_of_mem hlam, Set.indicator_of_mem hclam]
      rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),
        Real.mul_rpow hc.le hlam.1.le]
      congr 2; ring
    · have hclam : c * lam ∉ Set.Ioc 0 R := by
        intro h; apply hlam
        exact ⟨pos_of_mul_pos_right h.1 hc.le, (le_div_iff₀' hc).mpr h.2⟩
      simp only [F, G, Set.indicator_of_notMem hlam, Set.indicator_of_notMem hclam, mul_zero]
  simp_rw [hpre] at hmap
  rw [lintegral_const_mul _ hG_m] at hmap
  have hG_int : ∫⁻ lam, G lam =
      ∫⁻ lam in Set.Ioc 0 (R / c), g (c * lam) * ENNReal.ofReal (p * lam ^ (p - 1)) :=
    lintegral_indicator measurableSet_Ioc _
  have hF_int : ∫⁻ u, F u =
      ∫⁻ u in Set.Ioc 0 R, g u * ENNReal.ofReal (p * u ^ (p - 1)) :=
    lintegral_indicator measurableSet_Ioc _
  rw [hG_int, hF_int] at hmap
  have hfac : ENNReal.ofReal (c ^ (p - 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc _)).ne'
  calc ∫⁻ lam in Set.Ioc 0 (R / c), g (c * lam) * ENNReal.ofReal (p * lam ^ (p - 1))
      = (ENNReal.ofReal (c ^ (p - 1)))⁻¹ *
          (ENNReal.ofReal (c ^ (p - 1)) *
            ∫⁻ lam in Set.Ioc 0 (R / c), g (c * lam) * ENNReal.ofReal (p * lam ^ (p - 1))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hfac ENNReal.ofReal_ne_top, one_mul]
    _ = (ENNReal.ofReal (c ^ (p - 1)))⁻¹ * (ENNReal.ofReal c⁻¹ *
          ∫⁻ u in Set.Ioc 0 R, g u * ENNReal.ofReal (p * u ^ (p - 1))) := by rw [← hmap]
    _ = ENNReal.ofReal (c ^ (-p)) *
          ∫⁻ u in Set.Ioc 0 R, g u * ENNReal.ofReal (p * u ^ (p - 1)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hc _),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hc.le _))]
        congr 2
        rw [← Real.rpow_neg hc.le, ← Real.rpow_neg_one c, ← Real.rpow_add hc]
        congr 1; ring

private lemma lintegral_Ioi_eq_iSup_Ioc {R : ℕ → ℝ} (hRm : Monotone R)
    (hRt : Tendsto R atTop atTop) {h : ℝ → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ x in Set.Ioi (0 : ℝ), h x = ⨆ n : ℕ, ∫⁻ x in Set.Ioc 0 (R n), h x := by
  rw [← lintegral_indicator measurableSet_Ioi]
  have hpt : (Set.Ioi (0 : ℝ)).indicator h =
      fun x ↦ ⨆ n : ℕ, (Set.Ioc 0 (R n)).indicator h x := by
    ext x
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
      refine le_antisymm ?_ (iSup_le fun n ↦ Set.indicator_le_self _ _ x)
      obtain ⟨N, hN⟩ := (hRt.eventually_ge_atTop x).exists
      have hmem : x ∈ Set.Ioc 0 (R N) := ⟨hx, hN⟩
      exact le_iSup_of_le N (by rw [Set.indicator_of_mem hmem])
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from hx)]
      exact (iSup_eq_bot.mpr fun n ↦
        Set.indicator_of_notMem (fun (h' : x ∈ Set.Ioc 0 (R n)) ↦ hx h'.1) _).symm
  rw [hpt, lintegral_iSup (fun n ↦ hm.indicator measurableSet_Ioc)
    (fun i j hij x ↦ Set.indicator_le_indicator_of_subset
      (Set.Ioc_subset_Ioc_right (hRm hij)) (fun _ ↦ bot_le) x)]
  exact iSup_congr fun n ↦ lintegral_indicator measurableSet_Ioc h

private lemma lintegral_Ioi_scale_tail (g : ℝ → ℝ≥0∞) (hg : Antitone g) {c p : ℝ}
    (hc : 0 < c) :
    ∫⁻ lam in Set.Ioi (0 : ℝ), g (c * lam) * ENNReal.ofReal (p * lam ^ (p - 1)) =
      ENNReal.ofReal (c ^ (-p)) *
        ∫⁻ u in Set.Ioi (0 : ℝ), g u * ENNReal.ofReal (p * u ^ (p - 1)) := by
  have hm1 : Measurable fun lam ↦ g (c * lam) * ENNReal.ofReal (p * lam ^ (p - 1)) :=
    (hg.measurable.comp (measurable_const_mul c)).mul
      (((measurable_id.pow_const (p - 1)).const_mul p).ennreal_ofReal)
  have hm2 : Measurable fun u ↦ g u * ENNReal.ofReal (p * u ^ (p - 1)) :=
    hg.measurable.mul (((measurable_id.pow_const (p - 1)).const_mul p).ennreal_ofReal)
  have hmono_nat : Monotone (fun n : ℕ ↦ (n : ℝ) + 1) := fun i j hij ↦ by
    dsimp only; exact_mod_cast Nat.add_le_add_right hij 1
  rw [lintegral_Ioi_eq_iSup_Ioc (fun i j hij ↦ div_le_div_of_nonneg_right (hmono_nat hij) hc.le)
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const hc) hm1,
    lintegral_Ioi_eq_iSup_Ioc hmono_nat
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) hm2,
    ENNReal.mul_iSup]
  exact iSup_congr fun n ↦ lintegral_Ioc_scale_tail g hg hc

/-- **Hilbert-space martingale Burkholder–Davis–Gundy upper $L^p$ inequality (`p > 0`)** for the
running maximum of an everywhere-continuous Hilbert-space `ℱ`-martingale `I` starting at `0` with
continuous nondecreasing quadratic variation `A`. -/
theorem lintegral_enorm_sSup_rpow_le_of_hilbert_martingale_quadVar
    {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {I : ℝ≥0 → Ω → H} {A : ℝ≥0 → Ω → ℝ}
    (hI : Martingale I ℱ P) (hI_cont : ∀ ω, Continuous (fun t ↦ I t ω))
    (hI0 : ∀ ω, I 0 ω = 0) (hA_sa : StronglyAdapted ℱ A)
    (hA_cont : ∀ ω, Continuous (fun t ↦ A t ω)) (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hA0 : ∀ ω, A 0 ω = 0) (hQV : Martingale (fun t ω ↦ ‖I t ω‖ ^ 2 - A t ω) ℱ P)
    (T : ℝ≥0) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ‖sSup ((fun t ↦ ‖I t ω‖) '' Set.Icc 0 T)‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (hilbertBdgConst p) * ∫⁻ ω, ENNReal.ofReal (A T ω) ^ (p / 2) ∂P := by
  let Istar : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ ‖I t ω‖) '' Set.Icc 0 T)
  let SqA : Ω → ℝ := fun ω ↦ Real.sqrt (A T ω)
  have hIstar_nn : ∀ ω, 0 ≤ Istar ω := fun ω ↦ by
    have h0 : ‖I 0 ω‖ ≤ Istar ω :=
      le_csSup (isCompact_Icc.image (hI_cont ω).norm).bddAbove ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩
    simpa [hI0 ω] using h0
  have hIstar_m : Measurable Istar := by
    have heq : Istar = fun ω ↦ sSup ((fun t ↦ ‖I t ω‖) '' Set.Iic T) := by
      funext ω; dsimp only [Istar]; rw [← Set.Icc_bot]; rfl
    rw [heq]
    exact measurable_sSup_norm_image_Iic (fun t _ ↦ (hI.stronglyAdapted t).mono (ℱ.le t))
      fun ω ↦ (hI_cont ω).continuousOn
  have hSqA_nn : ∀ ω, 0 ≤ SqA ω := fun ω ↦ Real.sqrt_nonneg _
  have hSqA_m : Measurable SqA :=
    Real.continuous_sqrt.measurable.comp ((hA_sa T).mono (ℱ.le T)).measurable
  have hA_nn : ∀ ω, 0 ≤ A T ω := fun ω ↦ by rw [← hA0 ω]; exact hA_mono ω bot_le
  let gI : ℝ → ℝ≥0∞ := fun t ↦ P {ω | t ≤ Istar ω}
  let gA : ℝ → ℝ≥0∞ := fun t ↦ P {ω | t ≤ SqA ω}
  have hgI_anti : Antitone gI := fun _ _ hst ↦ measure_mono fun _ h ↦ hst.trans h
  have hgA_anti : Antitone gA := fun _ _ hst ↦ measure_mono fun _ h ↦ hst.trans h
  let δ : ℝ := (2 : ℝ) ^ (-(p + 1) / 2)
  have hδ : 0 < δ := Real.rpow_pos_of_pos two_pos _
  have hδ2 : δ ^ 2 = (2 : ℝ) ^ (-(p + 1)) := by
    rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul two_pos.le]
    congr 1; push_cast; ring
  have h2neg : (2 : ℝ) ^ (-p) = δ ^ 2 + δ ^ 2 := by
    rw [hδ2, ← two_mul, ← Real.rpow_one_add' two_pos.le (by linarith)]
    congr 1; ring
  let Iint : ℝ → ℝ≥0∞ := fun R ↦
    ∫⁻ u in Set.Ioc 0 R, gI u * ENNReal.ofReal (p * u ^ (p - 1))
  let Jint : ℝ≥0∞ := ∫⁻ u in Set.Ioi (0 : ℝ), gA u * ENNReal.ofReal (p * u ^ (p - 1))
  have hI_fin : ∀ R ≥ 0, Iint R < ⊤ := fun R _ ↦ by
    have hle : Iint R ≤ ∫⁻ u in Set.Ioc 0 R, ENNReal.ofReal (p * u ^ (p - 1)) := by
      refine setLIntegral_mono' measurableSet_Ioc fun u _ ↦ ?_
      calc gI u * ENNReal.ofReal (p * u ^ (p - 1))
          ≤ 1 * ENNReal.ofReal (p * u ^ (p - 1)) := by
            have hp1 : gI u ≤ 1 := prob_le_one
            gcongr
        _ = ENNReal.ofReal (p * u ^ (p - 1)) := one_mul _
    have hint : IntegrableOn (fun u : ℝ ↦ p * u ^ (p - 1)) (Set.Ioc 0 R) volume :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul p).1
    have hfin_int : ∫⁻ u in Set.Ioc 0 R, ENNReal.ofReal (p * u ^ (p - 1)) =
        ENNReal.ofReal (∫ u in Set.Ioc 0 R, p * u ^ (p - 1)) :=
      (ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
          mul_nonneg hp.le (Real.rpow_nonneg hu.1.le _))).symm
    exact (hle.trans_eq hfin_int).trans_lt ENNReal.ofReal_lt_top
  have hI_le : ∀ R ≥ 0, Iint R ≤ ENNReal.ofReal (hilbertBdgConst p) * Jint := fun R hR ↦ by
    have hstep1 : ENNReal.ofReal ((2 : ℝ) ^ (-p)) * Iint R ≤
        ENNReal.ofReal (δ ^ 2) * Iint R + ENNReal.ofReal (δ ^ (-p)) * Jint := by
      rw [← lintegral_Ioc_scale_tail gI hgI_anti two_pos,
        ← lintegral_Ioi_scale_tail gA hgA_anti hδ]
      have hgl : ∫⁻ lam in Set.Ioc 0 (R / 2), gI (2 * lam) * ENNReal.ofReal (p * lam ^ (p - 1)) ≤
          ∫⁻ lam in Set.Ioc 0 (R / 2),
            (ENNReal.ofReal (δ ^ 2) * gI lam * ENNReal.ofReal (p * lam ^ (p - 1)) +
              gA (δ * lam) * ENNReal.ofReal (p * lam ^ (p - 1))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun lam hlam ↦ ?_
        rw [← add_mul]
        have hgood := good_lambda_hilbert_quadVar hI hI_cont hI0 hA_sa hA_cont hA_mono hA0 hQV T
          hlam.1 hδ
        gcongr
      have hm_1 : Measurable fun lam : ℝ ↦
          ENNReal.ofReal (δ ^ 2) * gI lam * ENNReal.ofReal (p * lam ^ (p - 1)) :=
        (measurable_const.mul hgI_anti.measurable).mul
          (((measurable_id.pow_const (p - 1)).const_mul p).ennreal_ofReal)
      refine hgl.trans ?_
      rw [lintegral_add_left hm_1]
      refine add_le_add ?_ (lintegral_mono_set Set.Ioc_subset_Ioi_self)
      let fI : ℝ → ℝ≥0∞ := fun lam ↦ gI lam * ENNReal.ofReal (p * lam ^ (p - 1))
      have hfI_m : Measurable fI := hgI_anti.measurable.mul
        (((measurable_id.pow_const (p - 1)).const_mul p).ennreal_ofReal)
      have hmul : ∀ lam : ℝ, ENNReal.ofReal (δ ^ 2) * gI lam * ENNReal.ofReal (p * lam ^ (p - 1)) =
          ENNReal.ofReal (δ ^ 2) * fI lam := fun _ ↦ mul_assoc _ _ _
      simp_rw [hmul]
      rw [lintegral_const_mul _ hfI_m]
      have hsub : Set.Ioc 0 (R / 2) ⊆ Set.Ioc 0 R := Set.Ioc_subset_Ioc_right (by linarith)
      have hmono := lintegral_mono_set (μ := volume) (f := fI) hsub
      gcongr
    have hsplit : ENNReal.ofReal ((2 : ℝ) ^ (-p)) * Iint R =
        ENNReal.ofReal (δ ^ 2) * Iint R + ENNReal.ofReal (δ ^ 2) * Iint R := by
      rw [h2neg, ENNReal.ofReal_add (sq_nonneg δ) (sq_nonneg δ), add_mul]
    rw [hsplit] at hstep1
    have hhalf : ENNReal.ofReal (δ ^ 2) * Iint R ≤ ENNReal.ofReal (δ ^ (-p)) * Jint :=
      (ENNReal.add_le_add_iff_left
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hI_fin R hR).ne)).mp hstep1
    have hδ2_pos : 0 < δ ^ 2 := by positivity
    have hδ2_ne0 : ENNReal.ofReal (δ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hδ2_pos).ne'
    have hmul_inv : (ENNReal.ofReal (δ ^ 2))⁻¹ * (ENNReal.ofReal (δ ^ 2) * Iint R) ≤
        (ENNReal.ofReal (δ ^ 2))⁻¹ * (ENNReal.ofReal (δ ^ (-p)) * Jint) := by gcongr
    rw [← mul_assoc, ENNReal.inv_mul_cancel hδ2_ne0 ENNReal.ofReal_ne_top, one_mul,
      ← mul_assoc, ← ENNReal.ofReal_inv_of_pos hδ2_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ2_pos.le)] at hmul_inv
    have hconst : (δ ^ 2)⁻¹ * δ ^ (-p) = hilbertBdgConst p := by
      rw [hilbertBdgConst_def, hδ2, ← Real.rpow_neg two_pos.le, neg_neg,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      congr 1; ring
    rwa [hconst] at hmul_inv
  have hLHS : ∫⁻ ω, ‖Istar ω‖ₑ ^ p ∂P =
      ∫⁻ u in Set.Ioi (0 : ℝ), gI u * ENNReal.ofReal (p * u ^ (p - 1)) := by
    rw [← lintegral_ofReal_rpow_eq_tail P hIstar_nn hIstar_m hp]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal (hIstar_nn ω), ENNReal.ofReal_rpow_of_nonneg (hIstar_nn ω) hp.le]
  have hRHS : ∫⁻ ω, ENNReal.ofReal (A T ω) ^ (p / 2) ∂P = Jint := by
    dsimp only [Jint]
    rw [← lintegral_ofReal_rpow_eq_tail P hSqA_nn hSqA_m hp]
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (hA_nn ω) (half_pos hp).le]
    congr 1
    dsimp only [SqA]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hA_nn ω)]
    congr 1; ring
  rw [hLHS, hRHS]
  have hmI : Measurable fun u ↦ gI u * ENNReal.ofReal (p * u ^ (p - 1)) :=
    hgI_anti.measurable.mul (((measurable_id.pow_const (p - 1)).const_mul p).ennreal_ofReal)
  have hmono_nat : Monotone (fun n : ℕ ↦ (n : ℝ) + 1) := fun i j hij ↦ by
    dsimp only; exact_mod_cast Nat.add_le_add_right hij 1
  rw [lintegral_Ioi_eq_iSup_Ioc hmono_nat
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) hmI]
  exact iSup_le fun n ↦ hI_le ((n : ℝ) + 1) (by positivity)

end HilbertMartingaleBdgCore

/-! ### 3. Cylindrical Wiener Integral BDG Inequalities (`p > 0`) and Witness -/

section CylindricalWienerBdgAllExp

private lemma continuousOn_setIntegral_Icc_nnreal {f : ℝ → ℝ} {T : ℝ≥0}
    (hf : IntegrableOn f (Icc (0 : ℝ) T)) :
    ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in Icc (0 : ℝ) t, f s) (Iic T) := by
  have hint : ContinuousOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, f s) (Icc (0 : ℝ) T) := by
    rw [← uIcc_of_le (NNReal.coe_nonneg T)]
    exact intervalIntegral.continuousOn_primitive_interval
      (hf.mono_set (by rw [uIcc_of_le (NNReal.coe_nonneg T)]))
  have hc : ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), f s) (Iic T) :=
    hint.comp NNReal.continuous_coe.continuousOn fun t ht ↦ ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  refine hc.congr fun t _ ↦ ?_
  dsimp only
  rw [intervalIntegral.integral_of_le t.coe_nonneg, integral_Icc_eq_integral_Ioc]

private lemma exists_clean_hilbert_martingale_quadVar
    {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    ∃ (G₀ : Set Ω) (I' : ℝ≥0 → Ω → H) (A : ℝ≥0 → Ω → ℝ),
      MeasurableSet[ℱ 0] G₀ ∧ P G₀ᶜ = 0 ∧
      (∀ ω ∈ G₀, ∀ t : ℝ≥0, I' t ω = I (min t T) ω) ∧
      (∀ ω ∈ G₀, ∀ t ≤ T, A t ω = ∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∧
      Martingale I' ℱ P ∧ (∀ ω, Continuous (fun t ↦ I' t ω)) ∧ (∀ ω, I' 0 ω = 0) ∧
      StronglyAdapted ℱ A ∧ (∀ ω, Continuous (fun t ↦ A t ω)) ∧
      (∀ ω, Monotone (fun t ↦ A t ω)) ∧ (∀ ω, A 0 ω = 0) ∧
      Martingale (fun t ω ↦ ‖I' t ω‖ ^ 2 - A t ω) ℱ P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨M, hM⟩ := hβ.exists_isCylindricalInnerIntegral e T hI.hasContinuousSupMoment
    hI.isStronglyProgressiveOn (fun _ ht ↦ hI.isHilbertSchmidt ht)
    hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
  have hito := ito_norm_sq_hilbert hβ hI.hasContinuousSupMoment (b := (0 : ℝ≥0 → Ω → H))
    (Eventually.of_forall fun _ ↦ integrableOn_zero) hI hM
    (Eventually.of_forall fun ω t _ ↦ by simp [hI.eval_zero ω])
  let S : Set Ω :=
    {ω | ¬ (∀ t ≤ T, ‖I t ω‖ ^ 2 = 2 * M t ω +
        ∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)} ∪
      {ω | ¬ IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T)}
  have hS_null : P S = 0 := by
    refine measure_mono_null (fun ω hω ↦ hω) (measure_union_null ?_ ?_)
    · rw [← ae_iff]
      filter_upwards [hito] with ω hω t ht
      have h1 := hω t ht
      simp only [Pi.zero_apply, inner_zero_left, integral_zero, mul_zero, hI.eval_zero ω,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h1
      exact h1
    · exact ae_iff.mp hI.ae_integrableOn_hilbertSchmidtNorm_sq
  obtain ⟨N, hSN, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hS_null
  have hN_F0 : MeasurableSet[ℱ 0] N := hβ.measurableSet_zero_of_null hN_meas hN_zero
  let G₀ : Set Ω := Nᶜ
  have hG₀_F0 : MeasurableSet[ℱ 0] G₀ := hN_F0.compl
  have hG₀_null : P G₀ᶜ = 0 := by simpa [G₀] using hN_zero
  have hG₀_ito : ∀ ω ∈ G₀, ∀ t ≤ T,
      ‖I t ω‖ ^ 2 = 2 * M t ω +
        ∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := fun ω hω ↦ by
    by_contra h
    exact hω (hSN (Or.inl h))
  have hG₀_int : ∀ ω ∈ G₀,
      IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) :=
    fun ω hω ↦ by
      by_contra h
      exact hω (hSN (Or.inr h))
  let I' : ℝ≥0 → Ω → H := fun t ↦ G₀.indicator (fun ω ↦ I (min t T) ω)
  let M' : ℝ≥0 → Ω → ℝ := fun t ↦ G₀.indicator (fun ω ↦ M (min t T) ω)
  let A : ℝ≥0 → Ω → ℝ := fun t ↦ G₀.indicator
    (fun ω ↦ ∫ s in Icc (0 : ℝ) (min t T), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
  have hI'_mart : Martingale I' ℱ P :=
    (hI.mart_min hβ).indicator (fun t ↦ ℱ.mono bot_le _ hG₀_F0)
  have hM'_mart : Martingale M' ℱ P :=
    (IsCylindricalInnerIntegral.mart_min hβ hM).indicator (fun t ↦ ℱ.mono bot_le _ hG₀_F0)
  have hI'_cont (ω : Ω) : Continuous (fun t ↦ I' t ω) := by
    by_cases hω : ω ∈ G₀
    · simp only [I', Set.indicator_of_mem hω]
      exact (hI.hasContinuousSupMoment.continuousOn_path ω).comp_continuous
        (continuous_id.min continuous_const) fun _ ↦ min_le_right _ _
    · simp only [I', Set.indicator_of_notMem hω]
      exact continuous_const
  have hI'0 (ω : Ω) : I' 0 ω = 0 := by
    by_cases hω : ω ∈ G₀ <;> simp [I', hω, hI.eval_zero ω]
  have hA_sa : StronglyAdapted ℱ A := fun t ↦ by
    have hsq := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hI.isStronglyProgressiveOn
      (fun _ hs ↦ hI.isHilbertSchmidt hs)
    have hsm := (hsq.stronglyMeasurable_setIntegral_Icc (min_le_right t T)).mono
      (ℱ.mono (min_le_left t T))
    exact hsm.indicator (ℱ.mono bot_le _ hG₀_F0)
  have hA_cont (ω : Ω) : Continuous (fun t ↦ A t ω) := by
    by_cases hω : ω ∈ G₀
    · simp only [A, Set.indicator_of_mem hω]
      exact (continuousOn_setIntegral_Icc_nnreal (hG₀_int ω hω)).comp_continuous
        (continuous_id.min continuous_const) fun _ ↦ min_le_right _ _
    · simp only [A, Set.indicator_of_notMem hω]
      exact continuous_const
  have hA_mono (ω : Ω) : Monotone (fun t ↦ A t ω) := fun s t hst ↦ by
    by_cases hω : ω ∈ G₀
    · simp only [A, Set.indicator_of_mem hω]
      refine setIntegral_mono_set ((hG₀_int ω hω).mono_set
          (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (min_le_right t T))))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall
          (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (min_le_min_right T hst))))
    · simp [A, hω]
  have hA0 (ω : Ω) : A 0 ω = 0 := by
    by_cases hω : ω ∈ G₀ <;> simp [A, hω]
  have hQV_eq : (fun t ω ↦ ‖I' t ω‖ ^ 2 - A t ω) = fun t ω ↦ (2 : ℝ) • M' t ω := by
    funext t ω
    by_cases hω : ω ∈ G₀
    · simp only [I', A, M', Set.indicator_of_mem hω, smul_eq_mul, ← NNReal.coe_min]
      linarith [hG₀_ito ω hω (min t T) (min_le_right t T)]
    · simp [I', A, M', hω]
  have hQV_mart : Martingale (fun t ω ↦ ‖I' t ω‖ ^ 2 - A t ω) ℱ P := by
    rw [hQV_eq]
    exact hM'_mart.smul 2
  refine ⟨G₀, I', A, hG₀_F0, hG₀_null, ?_, ?_, hI'_mart, hI'_cont, hI'0, hA_sa, hA_cont,
    hA_mono, hA0, hQV_mart⟩
  · intro ω hω t; simp [I', hω]
  · intro ω hω t ht
    simp only [A, Set.indicator_of_mem hω, min_eq_left (NNReal.coe_le_coe.mpr ht)]

/-- **All-exponent (`p > 0`) BDG `lintegral` maximal inequality** for a cylindrical
Hilbert–Schmidt Wiener integral `I` on `[0, u]` (`u ≤ T`). -/
theorem IsCylindricalHSWienerIntegral.lintegral_enorm_sSup_rpow_le_bdg
    {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T u : ℝ≥0}
    (hu : u ≤ T) {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ‖sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Set.Iic u)‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (hilbertBdgConst p) *
        ∫⁻ ω, ENNReal.ofReal (∫ s in Icc (0 : ℝ) u, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^
          (p / 2) ∂P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨G₀, I', A, _, hG₀_null, hI'_eq, hA_eq, hI'_mart, hI'_cont, hI'0, hA_sa, hA_cont,
    hA_mono, hA0, hQV⟩ := exists_clean_hilbert_martingale_quadVar hβ hI
  have hae : ∀ᵐ ω ∂P, ω ∈ G₀ := ae_iff.mpr hG₀_null
  have hbdg := lintegral_enorm_sSup_rpow_le_of_hilbert_martingale_quadVar hI'_mart hI'_cont hI'0
    hA_sa hA_cont hA_mono hA0 hQV u hp
  have hLHS : ∫⁻ ω, ‖sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Set.Iic u)‖ₑ ^ p ∂P =
      ∫⁻ ω, ‖sSup ((fun t ↦ ‖I' t ω‖) '' Set.Icc 0 u)‖ₑ ^ p ∂P := by
    refine lintegral_congr_ae (hae.mono fun ω hω ↦ ?_)
    have heq : (fun t : ℝ≥0 ↦ ‖I t ω‖) '' Set.Iic u =
        (fun t : ℝ≥0 ↦ ‖I' t ω‖) '' Set.Icc 0 u := by
      ext y; simp only [Set.mem_image, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ⟨bot_le, ht⟩, by rw [hI'_eq ω hω t, min_eq_left (ht.trans hu)]⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht.2, by rw [hI'_eq ω hω t, min_eq_left (ht.2.trans hu)]⟩
    dsimp only; rw [heq]
  have hRHS : ∫⁻ ω, ENNReal.ofReal (A u ω) ^ (p / 2) ∂P =
      ∫⁻ ω, ENNReal.ofReal (∫ s in Icc (0 : ℝ) u, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^
        (p / 2) ∂P := by
    refine lintegral_congr_ae (hae.mono fun ω hω ↦ ?_)
    dsimp only; rw [hA_eq ω hω u hu]
  rw [hLHS, ← hRHS]
  exact hbdg

/-- **All-exponent (`p > 0`) BDG `lintegral` fixed-time inequality** for a cylindrical
Hilbert–Schmidt Wiener integral `I` at `u ≤ T`. -/
theorem IsCylindricalHSWienerIntegral.lintegral_enorm_rpow_le_bdg
    {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T u : ℝ≥0}
    (hu : u ≤ T) {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ‖I u ω‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (hilbertBdgConst p) *
        ∫⁻ ω, ENNReal.ofReal (∫ s in Icc (0 : ℝ) u, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^
          (p / 2) ∂P := by
  refine (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow ?_ hp.le).trans
    (IsCylindricalHSWienerIntegral.lintegral_enorm_sSup_rpow_le_bdg hβ hu hI hp)
  have hle : ‖I u ω‖ ≤ sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Set.Iic u) :=
    norm_le_sSup_image_Iic le_rfl ((hI.hasContinuousSupMoment.continuousOn_path ω).mono
      (Iic_subset_Iic.mpr hu))
  have hsn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Set.Iic u) := (norm_nonneg _).trans hle
  rw [← ofReal_norm, Real.eNorm_eq_ofReal hsn]
  exact ENNReal.ofReal_le_ofReal hle

/-- **All-exponent (`p > 0`) BDG `L^p` integrability and moment bounds** (both running supremum on
`[0, u]` and fixed-time `u`) for a cylindrical Hilbert–Schmidt Wiener integral `I`, whenever the
`p / 2`-power of its quadratic variation `∫_0^u ‖Φ_s‖_HS^2 ds` is `P`-integrable. -/
theorem IsCylindricalHSWienerIntegral.memLp_and_integral_norm_rpow_le_bdg
    {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T u : ℝ≥0}
    (hu : u ≤ T) {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) {p : ℝ} (hp : 0 < p)
    (hA_int : Integrable
      (fun ω ↦ (∫ s in Icc (0 : ℝ) u, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^ (p / 2)) P) :
    Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Set.Iic u)) ^ p) P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Set.Iic u)) ^ p ∂P ≤
        hilbertBdgConst p *
          ∫ ω, (∫ s in Icc (0 : ℝ) u, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^ (p / 2) ∂P ∧
      Integrable (fun ω ↦ ‖I u ω‖ ^ p) P ∧
      ∫ ω, ‖I u ω‖ ^ p ∂P ≤
        hilbertBdgConst p *
          ∫ ω, (∫ s in Icc (0 : ℝ) u, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^ (p / 2) ∂P := by
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Set.Iic u)
  let A : Ω → ℝ := fun ω ↦ ∫ s in Icc (0 : ℝ) u, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2
  have hS_nn (ω : Ω) : 0 ≤ S ω := by
    have h0 : ‖I 0 ω‖ ≤ S ω :=
      norm_le_sSup_image_Iic (bot_le : (0 : ℝ≥0) ≤ u)
        ((hI.hasContinuousSupMoment.continuousOn_path ω).mono (Iic_subset_Iic.mpr hu))
    simpa [hI.eval_zero ω] using h0
  have hA_nn (ω : Ω) : 0 ≤ A ω := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have hA_lint :
      ∫⁻ ω, ENNReal.ofReal (A ω) ^ (p / 2) ∂P = ENNReal.ofReal (∫ ω, A ω ^ (p / 2) ∂P) := by
    calc ∫⁻ ω, ENNReal.ofReal (A ω) ^ (p / 2) ∂P
        = ∫⁻ ω, ENNReal.ofReal (A ω ^ (p / 2)) ∂P :=
          lintegral_congr fun ω ↦ ENNReal.ofReal_rpow_of_nonneg (hA_nn ω) (half_pos hp).le
      _ = ENNReal.ofReal (∫ ω, A ω ^ (p / 2) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hA_int
            (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hA_nn ω) _)).symm
  have hbdg_sup := IsCylindricalHSWienerIntegral.lintegral_enorm_sSup_rpow_le_bdg hβ hu hI hp
  have hbdg_pt := IsCylindricalHSWienerIntegral.lintegral_enorm_rpow_le_bdg hβ hu hI hp
  change ∫⁻ ω, ‖S ω‖ₑ ^ p ∂P ≤
    ENNReal.ofReal (hilbertBdgConst p) * ∫⁻ ω, ENNReal.ofReal (A ω) ^ (p / 2) ∂P at hbdg_sup
  change ∫⁻ ω, ‖I u ω‖ₑ ^ p ∂P ≤
    ENNReal.ofReal (hilbertBdgConst p) * ∫⁻ ω, ENNReal.ofReal (A ω) ^ (p / 2) ∂P at hbdg_pt
  rw [hA_lint, ← ENNReal.ofReal_mul (hilbertBdgConst_nonneg p)] at hbdg_sup hbdg_pt
  have hS_meas : Measurable S :=
    measurable_sSup_norm_image_Iic
      (fun t ht ↦ ((hI.hasContinuousSupMoment.stronglyAdapted (ht.trans hu)).mono (ℱ.le t)))
      fun ω ↦ (hI.hasContinuousSupMoment.continuousOn_path ω).mono (Iic_subset_Iic.mpr hu)
  have hS_pow_int : Integrable (fun ω ↦ S ω ^ p) P := by
    refine ⟨((Real.continuous_rpow_const hp.le).measurable.comp hS_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun ω ↦ ‖S ω ^ p‖ₑ) = fun ω ↦ ‖S ω‖ₑ ^ p := by
      funext ω
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (hS_nn ω) _),
        Real.eNorm_of_nonneg (hS_nn ω), ENNReal.ofReal_rpow_of_nonneg (hS_nn ω) hp.le]
    rw [heq]
    exact hbdg_sup.trans_lt ENNReal.ofReal_lt_top
  have hIu_sm : StronglyMeasurable (I u) :=
    (hI.hasContinuousSupMoment.stronglyAdapted hu).mono (ℱ.le u)
  have hIu_pow_int : Integrable (fun ω ↦ ‖I u ω‖ ^ p) P := by
    refine ⟨((Real.continuous_rpow_const hp.le).comp_stronglyMeasurable
      hIu_sm.norm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun ω ↦ ‖‖I u ω‖ ^ p‖ₑ) = fun ω ↦ ‖I u ω‖ₑ ^ p := by
      funext ω
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    rw [heq]
    exact hbdg_pt.trans_lt ENNReal.ofReal_lt_top
  have hRHS_nn : 0 ≤ hilbertBdgConst p * ∫ ω, A ω ^ (p / 2) ∂P :=
    mul_nonneg (hilbertBdgConst_nonneg p) (integral_nonneg fun ω ↦ Real.rpow_nonneg (hA_nn ω) _)
  refine ⟨hS_pow_int, ?_, hIu_pow_int, ?_⟩
  · rw [← ENNReal.ofReal_le_ofReal_iff hRHS_nn,
      ofReal_integral_eq_lintegral_ofReal hS_pow_int
        (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hS_nn ω) _)]
    refine (lintegral_mono fun ω ↦ ?_).trans hbdg_sup
    rw [Real.eNorm_of_nonneg (hS_nn ω), ENNReal.ofReal_rpow_of_nonneg (hS_nn ω) hp.le]
  · rw [← ENNReal.ofReal_le_ofReal_iff hRHS_nn,
      ofReal_integral_eq_lintegral_ofReal hIu_pow_int
        (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine (lintegral_mono fun ω ↦ ?_).trans hbdg_pt
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- Non-degenerate witness (`Nontrivial Ω`, `Nontrivial H`, `p = 1`) for the all-exponent
Hilbert-space BDG inequality: a rank-one Hilbert–Schmidt integral on `ℓ²(ℕ, ℝ)` with
`E[‖I 1‖^2] = 1 ≠ 0` and finite `L^1` running-supremum moment bounded by `hilbertBdgConst 1`. -/
private theorem witness_hilbertMartingaleBdg :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let e : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ) (β : ℕ → ℝ≥0 → Ω → ℝ)
      (I : ℝ≥0 → Ω → H),
      IsNormalCylindricalBrownian ℱ β P ∧
      IsCylindricalHSWienerIntegral ℱ P β e 1
        (fun _ _ ↦ (innerSL ℝ (e 0)).smulRight (e 0)) I ∧
      ∫ ω, ‖I 1 ω‖ ^ 2 ∂P = 1 ∧
      Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Set.Iic 1) ^ (1 : ℝ)) P ∧
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Set.Iic 1) ^ (1 : ℝ) ∂P ≤ hilbertBdgConst 1 * 1 := by
  intro H e
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis e
  obtain ⟨Ω, mΩ, hnt, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian ℕ
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Φ₀ : H →L[ℝ] H := (innerSL ℝ (e 0)).smulRight (e 0)
  have hΦ₀_hs : Φ₀.IsHilbertSchmidt := by
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ e,
      ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk
    simp [Φ₀, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      e.orthonormal.2 (Ne.symm hk)]
  have hΦ₀_norm_sq : Φ₀.hilbertSchmidtNorm ^ 2 = 1 := by
    rw [← hΦ₀_hs.tsum_norm_sq_apply e, tsum_eq_single 0]
    · simp only [Φ₀, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, e.orthonormal.1 0, one_pow, one_smul]
    · intro k hk
      simp only [Φ₀, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        e.orthonormal.2 (Ne.symm hk), zero_smul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
  have hΦ_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun _ : ℝ ↦ Φ₀.hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) 1) :=
    Eventually.of_forall fun _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hΦ_int :
      Integrable (fun _ : Ω ↦ ∫ _ in Icc (0 : ℝ) 1, Φ₀.hilbertSchmidtNorm ^ 2) P :=
    integrable_const _
  obtain ⟨I, hI, _, _, _⟩ := hβ.exists_isCylindricalHSWienerIntegral e 1
    (isStronglyProgressiveOn_const ℱ 1 Φ₀) (fun _ _ _ ↦ hΦ₀_hs) hΦ_ae hΦ_int
  have hvar : ∫ ω, ‖I 1 ω‖ ^ 2 ∂P = 1 := by
    rw [hI.integral_norm_sq_eq le_rfl]
    simp [hΦ₀_norm_sq]
  have hA_eq : (fun _ : Ω ↦ (∫ _ in Icc (0 : ℝ) 1, Φ₀.hilbertSchmidtNorm ^ 2) ^ (1 / 2 : ℝ)) =
      fun _ ↦ 1 := by
    funext _; simp [hΦ₀_norm_sq]
  have hA_int :
      Integrable (fun _ : Ω ↦ (∫ _ in Icc (0 : ℝ) 1, Φ₀.hilbertSchmidtNorm ^ 2) ^ (1 / 2 : ℝ)) P :=
    by rw [hA_eq]; exact integrable_const _
  obtain ⟨hsup_int, hsup_bd, _, _⟩ :=
    IsCylindricalHSWienerIntegral.memLp_and_integral_norm_rpow_le_bdg hβ le_rfl hI (p := 1)
      zero_lt_one hA_int
  simp only [NNReal.coe_one] at hsup_bd
  rw [hA_eq] at hsup_bd
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hsup_bd
  exact ⟨Ω, mΩ, hnt, ℱ, P, β, I, hβ, hI, hvar, hsup_int, hsup_bd⟩

end CylindricalWienerBdgAllExp

end PaperLib.ProbabilityTheory
