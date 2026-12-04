/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheWalshCalculus.PredictableApproximation
public import PaperLib.Probability.SingularSPDE.SheWalshCalculus.SlabBdg

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# General Predictable Walsh BDG and Minkowski `L^{2p}` Space-Time Inequalities

Extends the disjoint time-slab conditional-Gaussian BDG and Minkowski `L^{2p}` inequalities of
`PaperLib.Probability.SingularSPDE.SheWalshCalculus.SlabBdg` to **arbitrary** predictable
whole-line Walsh integrands `IsLinePredictableWalshIntegrand μ ℱ T H`:

1. **Universal `ℝ≥0∞` Walsh BDG + Minkowski `L^{2p}` inequalities**
   (`IsLineWalshIntegralFor.lintegral_enorm_pow_two_mul_le` and
   `IsLineWalshIntegralFor.lintegral_enorm_pow_two_mul_le_minkowski`):
   Passed to the limit from `exists_slabGrid_seq_tendsto` via `hJ.isometry`,
   `tendstoInMeasure_of_tendsto_eLpNorm`, and `eLpNorm_le_of_tendstoInMeasure`, requiring zero
   extra integrability hypotheses.
2. **Universal Bochner `L^{2p}` Walsh BDG + Minkowski inequalities & existential bound**:
   `IsLineWalshIntegralFor.memLp_two_mul_of_quadVar`,
   `IsLineWalshIntegralFor.memLp_two_mul_of_minkowski`,
   `IsLineWalshIntegralFor.integral_pow_two_mul_le_minkowski`,
   `IsLineWalshIntegralFor.lpNorm_two_mul_le_minkowski`,
   `IsLineWalshIntegralFor.lpNorm_two_mul_le_minkowski_iterated`, and
   `IsLineWalshIntegralFor.exists_bdg_minkowski_bound`.
3. **standard Lean axioms `p = 1` witness**:
   `IsLineWalshIntegralFor.integral_pow_two_mul_le_minkowski_one`
   recovers the exact `IsLineWalshIntegralFor.isometry` bound.

## Main declarations

* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.lintegral_enorm_pow_two_mul_le`
* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.lintegral_enorm_pow_two_mul_le_minkowski`
* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.memLp_two_mul_of_quadVar`
* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.memLp_two_mul_of_minkowski`
* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.integral_pow_two_mul_le_minkowski`
* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.lpNorm_two_mul_le_minkowski`
* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.lpNorm_two_mul_le_minkowski_iterated`
* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.exists_bdg_minkowski_bound`
* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.integral_pow_two_mul_le_minkowski_one`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators

namespace ProbabilityTheory.SheCore

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma lintegral_enorm_sq_eq_ofReal_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable (fun x ↦ f x ^ 2) μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private lemma eLpNorm_two_eq_ofReal_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = (ENNReal.ofReal (∫ x, f x ^ 2 ∂μ)) ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp_rw [ENNReal.rpow_two]
  rw [lintegral_enorm_sq_eq_ofReal_integral_sq
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf)]

private lemma integrable_abs_pow_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℕ} (hp : 1 ≤ p) (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) μ) :
    Integrable (fun x ↦ |f x| ^ (2 * p)) μ := by
  have hp_pos : (0 : ℝ≥0∞) < ((2 * p : ℕ) : ℝ≥0∞) := by positivity
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs] using
    (integrable_norm_rpow_iff hf.aestronglyMeasurable hp_pos.ne'
      (ENNReal.natCast_ne_top _)).mpr hf

private lemma lintegral_enorm_pow_eq_ofReal_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {p : ℕ} (hp : 1 ≤ p) (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) μ) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 * p) ∂μ = ENNReal.ofReal (∫ x, |f x| ^ (2 * p) ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_abs_pow_of_memLp hp hf)
    (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) _)]
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]

private lemma isPredictable_sub {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (h1 : IsLinePredictableWalshIntegrand μ ℱ T H₁)
    (h2 : IsLinePredictableWalshIntegrand μ ℱ T H₂) :
    IsLinePredictableWalshIntegrand μ ℱ T (H₁ - H₂) := by
  have hsub_lp : MemLp (Function.uncurry (H₁ - H₂)) 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
    h1.1.sub h2.1
  refine ⟨hsub_lp, ?_⟩
  have hto : hsub_lp.toLp (Function.uncurry (H₁ - H₂)) =
      h1.1.toLp (Function.uncurry H₁) - h2.1.toLp (Function.uncurry H₂) := by
    rw [← MemLp.toLp_sub h1.1 h2.1, Lp.ext_iff]
    exact hsub_lp.coeFn_toLp.trans (h1.1.sub h2.1).coeFn_toLp.symm
  rw [hto]; exact (lineWalshPredictableSubspace μ ℱ T).sub_mem h1.2 h2.2

private lemma walsh_sub_ae_eq {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (h1 : IsLinePredictableWalshIntegrand μ ℱ T H₁)
    (h2 : IsLinePredictableWalshIntegrand μ ℱ T H₂) :
    J (H₁ - H₂) =ᵐ[μ] J H₁ - J H₂ := by
  have hneg : IsLinePredictableWalshIntegrand μ ℱ T ((-1 : ℝ) • H₂) := by
    have hsm_lp : MemLp (Function.uncurry ((-1 : ℝ) • H₂)) 2
        (posHalfLineSpaceTimeMeasure.prod μ) := h2.1.const_smul (-1 : ℝ)
    refine ⟨hsm_lp, ?_⟩
    have hto : hsm_lp.toLp (Function.uncurry ((-1 : ℝ) • H₂)) =
        (-1 : ℝ) • h2.1.toLp (Function.uncurry H₂) := by
      rw [← MemLp.toLp_const_smul (-1 : ℝ) h2.1, Lp.ext_iff]
      exact hsm_lp.coeFn_toLp.trans (h2.1.const_smul (-1 : ℝ)).coeFn_toLp.symm
    rw [hto]; exact (lineWalshPredictableSubspace μ ℱ T).smul_mem (-1 : ℝ) h2.2
  rw [show H₁ - H₂ = H₁ + (-1 : ℝ) • H₂ by ext z ω; simp [sub_eq_add_neg]]
  filter_upwards [hJ.map_add H₁ ((-1 : ℝ) • H₂) h1 hneg, hJ.map_smul (-1 : ℝ) H₂ h2]
    with ω h1 h2
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul] at h1 h2 ⊢
  rw [h1, h2]; ring

/-- **Universal `ℝ≥0∞` Walsh BDG `L^{2p}` inequality**: for every predictable whole-line Walsh
integrand `H` and integer `p ≥ 1`, without any extra integrability hypotheses,
`∫⁻ ω, ‖J H ω‖ₑ ^ (2 * p) ∂μ ≤
  ENNReal.ofReal (walshBdgConst p) * ∫⁻ ω, (∫⁻ z, ‖H z ω‖ₑ ^ 2) ^ p`. -/
theorem IsLineWalshIntegralFor.lintegral_enorm_pow_two_mul_le {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) {p : ℕ} (hp : 1 ≤ p) :
    ∫⁻ ω, ‖J H ω‖ₑ ^ (2 * p) ∂μ ≤
      ENNReal.ofReal (walshBdgConst p) *
        ∫⁻ ω, (∫⁻ z, ‖H z ω‖ₑ ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p ∂μ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  by_cases hT : 0 < T
  · obtain ⟨g, hg_tend, hg_qv⟩ := exists_slabGrid_seq_tendsto hT hH
    have hJ_tend : Tendsto (fun n ↦ eLpNorm (J (g n).integrand - J H) 2 μ) atTop (𝓝 0) :=
      hg_tend.congr fun n ↦ by
        have hisom := hJ.isometry ((g n).integrand - H) (isPredictable_sub (g n).isPredictable hH)
        rw [eLpNorm_congr_ae (walsh_sub_ae_eq hJ (g n).isPredictable hH).symm,
          eLpNorm_two_eq_ofReal_integral_sq hisom.1,
          eLpNorm_two_eq_ofReal_integral_sq ((g n).isPredictable.1.sub hH.1), hisom.2.2]
        rfl
    have hmeas_tend : TendstoInMeasure μ (fun n ↦ J (g n).integrand) atTop (J H) :=
      tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hJ_tend
    let C : ℝ≥0∞ := (ENNReal.ofReal (walshBdgConst p) *
      ∫⁻ ω, (∫⁻ z, ‖H z ω‖ₑ ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p ∂μ) ^ (1 / (2 * p : ℝ))
    have hp2_pos : (0 : ℝ) < (2 * p : ℝ) := by positivity
    have htoReal2p : (((2 * p : ℕ) : ℝ≥0∞)).toReal = (2 * p : ℝ) := by
      rw [ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_ofNat]
    have hbound : ∀ n, eLpNorm (J (g n).integrand) ((2 * p : ℕ) : ℝ≥0∞) μ ≤ C := fun n ↦ by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) (ENNReal.natCast_ne_top _)
        (hJ.isometry (g n).integrand (g n).isPredictable).1.aestronglyMeasurable, htoReal2p]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      have hcast : ∀ ω, ‖J (g n).integrand ω‖ₑ ^ (2 * (p : ℝ)) = ‖J (g n).integrand ω‖ₑ ^ (2 * p) :=
        fun ω ↦ by rw [← ENNReal.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
      simp_rw [hcast]
      exact ((g n).lintegral_enorm_pow_two_mul_le hJ hp).trans
        (mul_le_mul_of_nonneg_left
          (lintegral_mono_ae ((hg_qv n).mono fun _ hω ↦ pow_le_pow_left' hω p)) bot_le)
    have hlim := eLpNorm_le_of_tendstoInMeasure (.of_forall hbound) hmeas_tend
      fun n ↦ (hJ.isometry (g n).integrand (g n).isPredictable).1.aestronglyMeasurable
    have hpow := ENNReal.rpow_le_rpow hlim hp2_pos.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) (ENNReal.natCast_ne_top _)
      (hJ.isometry H hH).1.aestronglyMeasurable, htoReal2p] at hpow
    dsimp only [C] at hpow
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp2_pos.ne',
      ENNReal.rpow_one, ENNReal.rpow_one] at hpow
    have hcast : ∀ ω, ‖J H ω‖ₑ ^ (2 * (p : ℝ)) = ‖J H ω‖ₑ ^ (2 * p) :=
      fun ω ↦ by rw [← ENNReal.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    simpa only [hcast] using hpow
  · have hH0 : Function.uncurry H =ᵐ[posHalfLineSpaceTimeMeasure.prod μ] 0 :=
      ae_zero_of_nonpos_horizon (not_lt.mp hT) hH
    have hisom := hJ.isometry H hH
    have hJ0_int : ∫ ω, (J H ω) ^ 2 ∂μ = 0 := by
      rw [hisom.2.2, integral_congr_ae (hH0.mono fun p hp ↦ by
          change Function.uncurry H p ^ 2 = 0; rw [hp, Pi.zero_apply, zero_pow two_ne_zero]),
        integral_zero]
    have hJ0 : J H =ᵐ[μ] 0 :=
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        ((memLp_two_iff_integrable_sq hisom.1.aestronglyMeasurable).mp hisom.1)).mp hJ0_int).mono
        fun _ hω ↦ sq_eq_zero_iff.mp hω
    rw [(lintegral_congr_ae (hJ0.mono fun _ hω ↦ by simp [hω, show 2 * p ≠ 0 by omega])).trans
      lintegral_zero]
    exact bot_le

/-- **Universal `ℝ≥0∞` Walsh BDG + Minkowski `L^{2p}` space-time inequality**: for every predictable
whole-line Walsh integrand `H` and integer `p ≥ 1`, requiring zero extra integrability hypotheses.
-/
theorem IsLineWalshIntegralFor.lintegral_enorm_pow_two_mul_le_minkowski {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) {p : ℕ} (hp : 1 ≤ p) :
    ∫⁻ ω, ‖J H ω‖ₑ ^ (2 * p) ∂μ ≤
      ENNReal.ofReal (walshBdgConst p) *
        (∫⁻ z, (∫⁻ ω, ‖H z ω‖ₑ ^ (2 * p) ∂μ) ^ (1 / (p : ℝ))
          ∂posHalfLineSpaceTimeMeasure) ^ p := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  exact (IsLineWalshIntegralFor.lintegral_enorm_pow_two_mul_le hJ hH hp).trans
    (mul_le_mul_of_nonneg_left
      (lintegral_spaceTime_sq_pow_le hH.1.aestronglyMeasurable.aemeasurable hp) bot_le)

private lemma integrable_quadVar_pow_of_minkowski {μ : Measure Ω} [IsFiniteMeasure μ]
    {H : ℝ × ℝ → Ω → ℝ} (hH : MemLp (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ))
    {p : ℕ} (hp : 1 ≤ p) (hH_lp : ∀ z, MemLp (H z) ((2 * p : ℕ) : ℝ≥0∞) μ)
    (h_rhs : Integrable (fun z ↦ (∫ ω, |H z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)))
      posHalfLineSpaceTimeMeasure) :
    Integrable (fun ω ↦ (∫ z, H z ω ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p) μ := by
  have hsq_int : Integrable (fun zω : (ℝ × ℝ) × Ω ↦ Function.uncurry H zω ^ 2)
      (posHalfLineSpaceTimeMeasure.prod μ) :=
    (memLp_two_iff_integrable_sq hH.aestronglyMeasurable).mp hH
  refine ⟨hsq_int.integral_prod_right.aestronglyMeasurable.pow p, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : ∫⁻ ω, ‖(∫ z, H z ω ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p‖ₑ ∂μ =
      ∫⁻ ω, (∫⁻ z, ‖H z ω‖ₑ ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p ∂μ := by
    refine lintegral_congr_ae (hsq_int.prod_left_ae.mono fun ω hω ↦ ?_)
    dsimp only [Function.uncurry] at hω ⊢
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (pow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
      ENNReal.ofReal_pow (integral_nonneg fun _ ↦ sq_nonneg _),
      lintegral_enorm_sq_eq_ofReal_integral_sq hω]
  rw [heq]
  refine (lintegral_spaceTime_sq_pow_le hH.aestronglyMeasurable.aemeasurable hp).trans_lt ?_
  have hrhs_eq : (∫⁻ z, (∫⁻ ω, ‖H z ω‖ₑ ^ (2 * p) ∂μ) ^ (1 / (p : ℝ))
        ∂posHalfLineSpaceTimeMeasure) ^ p =
      ENNReal.ofReal
        ((∫ z, (∫ ω, |H z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)) ∂posHalfLineSpaceTimeMeasure) ^ p) := by
    rw [ENNReal.ofReal_pow (integral_nonneg fun _ ↦
        Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) _),
      ofReal_integral_eq_lintegral_ofReal h_rhs (.of_forall fun _ ↦
        Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) _)]
    congr 1; refine lintegral_congr fun z ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _)
      (by positivity), lintegral_enorm_pow_eq_ofReal_integral hp (hH_lp z)]
  rw [hrhs_eq]; exact ENNReal.ofReal_lt_top

/-- **Bochner `L^{2p}` Walsh BDG inequality from quadratic-variation integrability**: for any
predictable whole-line Walsh integrand `H` whose quadratic variation lies in `L^p(μ)`, `J H`
belongs to `L^{2p}(μ)` and satisfies the universal BDG bound with constant `walshBdgConst p`. -/
theorem IsLineWalshIntegralFor.memLp_two_mul_of_quadVar {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) {p : ℕ} (hp : 1 ≤ p)
    (h_quad : Integrable (fun ω ↦ (∫ z, H z ω ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p) μ) :
    MemLp (J H) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
      ∫ ω, (J H ω) ^ (2 * p) ∂μ ≤
        walshBdgConst p * ∫ ω, (∫ z, H z ω ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p ∂μ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hsq_int : Integrable (fun zω : (ℝ × ℝ) × Ω ↦ Function.uncurry H zω ^ 2)
      (posHalfLineSpaceTimeMeasure.prod μ) :=
    (memLp_two_iff_integrable_sq hH.1.aestronglyMeasurable).mp hH.1
  have hrhs_eq : ∫⁻ ω, (∫⁻ z, ‖H z ω‖ₑ ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p ∂μ =
      ENNReal.ofReal (∫ ω, (∫ z, H z ω ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal h_quad
      (.of_forall fun _ ↦ pow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)]
    refine lintegral_congr_ae (hsq_int.prod_left_ae.mono fun ω hω ↦ ?_)
    dsimp only [Function.uncurry] at hω ⊢
    rw [ENNReal.ofReal_pow (integral_nonneg fun _ ↦ sq_nonneg _),
      lintegral_enorm_sq_eq_ofReal_integral_sq hω]
  have hlin := IsLineWalshIntegralFor.lintegral_enorm_pow_two_mul_le hJ hH hp
  rw [hrhs_eq, ← ENNReal.ofReal_mul (walshBdgConst_pos p).le] at hlin
  have hJ_meas := (hJ.isometry H hH).1.aestronglyMeasurable
  have hJ_mem : MemLp (J H) ((2 * p : ℕ) : ℝ≥0∞) μ := by
    rw [memLp_iff,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) (ENNReal.natCast_ne_top _) hJ_meas,
      ENNReal.toReal_natCast]
    simp_rw [ENNReal.rpow_natCast]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hlin.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hJ_mem, ?_⟩
  have hlhs_eq : ∫⁻ ω, ‖J H ω‖ₑ ^ (2 * p) ∂μ = ENNReal.ofReal (∫ ω, (J H ω) ^ (2 * p) ∂μ) := by
    rw [lintegral_enorm_pow_eq_ofReal_integral hp hJ_mem]
    congr 1; exact integral_congr_ae (.of_forall fun ω ↦ (even_two_mul p).pow_abs _)
  rw [hlhs_eq] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (walshBdgConst_pos p).le
    (integral_nonneg fun _ ↦ pow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))).mp hlin

/-- **`L^{2p}(μ)` membership of `J H` from space-time Minkowski integrability**. -/
theorem IsLineWalshIntegralFor.memLp_two_mul_of_minkowski {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) {p : ℕ} (hp : 1 ≤ p)
    (hH_lp : ∀ z, MemLp (H z) ((2 * p : ℕ) : ℝ≥0∞) μ)
    (h_rhs : Integrable (fun z ↦ (∫ ω, |H z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)))
      posHalfLineSpaceTimeMeasure) :
    MemLp (J H) ((2 * p : ℕ) : ℝ≥0∞) μ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  exact (IsLineWalshIntegralFor.memLp_two_mul_of_quadVar hJ hH hp
    (integrable_quadVar_pow_of_minkowski hH.1 hp hH_lp h_rhs)).1

/-- **Universal Bochner `L^{2p}` Walsh BDG + Minkowski space-time inequalities**: gives the
quadratic-variation BDG bound, the Minkowski space-time bound, and their chained bound. -/
theorem IsLineWalshIntegralFor.integral_pow_two_mul_le_minkowski {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) {p : ℕ} (hp : 1 ≤ p)
    (hH_lp : ∀ z, MemLp (H z) ((2 * p : ℕ) : ℝ≥0∞) μ)
    (h_rhs : Integrable (fun z ↦ (∫ ω, |H z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)))
      posHalfLineSpaceTimeMeasure) :
    (∫ ω, (J H ω) ^ (2 * p) ∂μ ≤
        walshBdgConst p * ∫ ω, (∫ z, H z ω ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p ∂μ) ∧
      (∫ ω, (∫ z, H z ω ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p ∂μ ≤
        (∫ z, (∫ ω, |H z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)) ∂posHalfLineSpaceTimeMeasure) ^ p) ∧
      (∫ ω, (J H ω) ^ (2 * p) ∂μ ≤
        walshBdgConst p *
          (∫ z, (∫ ω, |H z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ))
            ∂posHalfLineSpaceTimeMeasure) ^ p) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have h_quad := integrable_quadVar_pow_of_minkowski hH.1 hp hH_lp h_rhs
  have hbdg := (IsLineWalshIntegralFor.memLp_two_mul_of_quadVar hJ hH hp h_quad).2
  have hsq_int := (memLp_two_iff_integrable_sq hH.1.aestronglyMeasurable).mp hH.1
  have hmink := integral_spaceTime_sq_pow_le hH.1.aestronglyMeasurable.aemeasurable hp
    hsq_int.prod_left_ae h_quad
    (.of_forall fun z ↦ integrable_abs_pow_of_memLp hp (hH_lp z)) h_rhs
  exact ⟨hbdg, hmink, hbdg.trans (mul_le_mul_of_nonneg_left hmink (walshBdgConst_pos p).le)⟩

/-- **`(1 / p)`-root `L^{2p}` Walsh BDG + Minkowski inequality**: raises the chained Bochner bound
to the `1 / p` power so the space-time integral appears linearly on the right-hand side. -/
theorem IsLineWalshIntegralFor.lpNorm_two_mul_le_minkowski {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) {p : ℕ} (hp : 1 ≤ p)
    (hH_lp : ∀ z, MemLp (H z) ((2 * p : ℕ) : ℝ≥0∞) μ)
    (h_rhs : Integrable (fun z ↦ (∫ ω, |H z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)))
      posHalfLineSpaceTimeMeasure) :
    (∫ ω, |J H ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)) ≤
      walshBdgConst p ^ (1 / (p : ℝ)) *
        ∫ z, (∫ ω, |H z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)) ∂posHalfLineSpaceTimeMeasure := by
  have hchain := (IsLineWalshIntegralFor.integral_pow_two_mul_le_minkowski hJ hH hp hH_lp h_rhs).2.2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hrhs_nn : 0 ≤ ∫ z, (∫ ω, |H z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ))
      ∂posHalfLineSpaceTimeMeasure :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) _
  rw [integral_congr_ae (.of_forall fun ω ↦ (even_two_mul p).pow_abs _)]
  calc (∫ ω, (J H ω) ^ (2 * p) ∂μ) ^ (1 / (p : ℝ))
      ≤ (walshBdgConst p *
          (∫ z, (∫ ω, |H z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ))
            ∂posHalfLineSpaceTimeMeasure) ^ p) ^ (1 / (p : ℝ)) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ (even_two_mul p).pow_nonneg _) hchain
          (by positivity)
    _ = walshBdgConst p ^ (1 / (p : ℝ)) *
          ((∫ z, (∫ ω, |H z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ))
            ∂posHalfLineSpaceTimeMeasure) ^ p) ^ (1 / (p : ℝ)) :=
        Real.mul_rpow (walshBdgConst_pos p).le (pow_nonneg hrhs_nn _)
    _ = walshBdgConst p ^ (1 / (p : ℝ)) *
          ∫ z, (∫ ω, |H z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)) ∂posHalfLineSpaceTimeMeasure := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hrhs_nn, mul_one_div_cancel hp_pos.ne',
          Real.rpow_one]

/-- **Iterated-integral `(1 / p)`-root `L^{2p}` Walsh BDG + Minkowski inequality** over
`(s, y) ∈ (0, ∞) × ℝ`, obtained from `lpNorm_two_mul_le_minkowski` by Fubini's theorem. -/
theorem IsLineWalshIntegralFor.lpNorm_two_mul_le_minkowski_iterated {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) {p : ℕ} (hp : 1 ≤ p)
    (hH_lp : ∀ z, MemLp (H z) ((2 * p : ℕ) : ℝ≥0∞) μ)
    (h_rhs : Integrable (fun z ↦ (∫ ω, |H z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)))
      posHalfLineSpaceTimeMeasure) :
    (∫ ω, |J H ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)) ≤
      walshBdgConst p ^ (1 / (p : ℝ)) *
        ∫ s in Ioi (0 : ℝ), ∫ y : ℝ, (∫ ω, |H (s, y) ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)) := by
  have h := IsLineWalshIntegralFor.lpNorm_two_mul_le_minkowski hJ hH hp hH_lp h_rhs
  rwa [posHalfLineSpaceTimeMeasure_def, integral_prod _ h_rhs] at h

/-- **Existential universal Walsh BDG + Minkowski `L^{2p}` bound**: for every integer `p ≥ 1`,
there exists a universal positive constant `C > 0` (independent of `H` and `T`) yielding `L^{2p}`
membership and both BDG and Minkowski inequalities for every predictable Walsh integrand `H`. -/
theorem IsLineWalshIntegralFor.exists_bdg_minkowski_bound {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) :
    ∀ p : ℕ, 1 ≤ p → ∃ C > (0 : ℝ), ∀ H : ℝ × ℝ → Ω → ℝ,
      IsLinePredictableWalshIntegrand μ ℱ T H →
      (∀ z, MemLp (H z) ((2 * p : ℕ) : ℝ≥0∞) μ) →
      Integrable (fun z ↦ (∫ ω, |H z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)))
        posHalfLineSpaceTimeMeasure →
      MemLp (J H) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
        ∫ ω, (J H ω) ^ (2 * p) ∂μ ≤
          C * ∫ ω, (∫ z, H z ω ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p ∂μ ∧
        ∫ ω, (∫ z, H z ω ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p ∂μ ≤
          (∫ z, (∫ ω, |H z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ))
            ∂posHalfLineSpaceTimeMeasure) ^ p :=
  fun p hp ↦ ⟨walshBdgConst p, walshBdgConst_pos p, fun _ hH hH_lp h_rhs ↦
    ⟨IsLineWalshIntegralFor.memLp_two_mul_of_minkowski hJ hH hp hH_lp h_rhs,
      (IsLineWalshIntegralFor.integral_pow_two_mul_le_minkowski hJ hH hp hH_lp h_rhs).1,
      (IsLineWalshIntegralFor.integral_pow_two_mul_le_minkowski hJ hH hp hH_lp h_rhs).2.1⟩⟩

/-- **standard Lean axioms `p = 1` witness**: at `p = 1`, the universal Walsh BDG bound
recovers the exact
Itô–Walsh `L²` isometry `IsLineWalshIntegralFor.isometry`. -/
theorem IsLineWalshIntegralFor.integral_pow_two_mul_le_minkowski_one {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    ∫ ω, (J H ω) ^ 2 ∂μ =
        ∫ ω, ∫ z, H z ω ^ 2 ∂posHalfLineSpaceTimeMeasure ∂μ ∧
      ∫ ω, (J H ω) ^ 2 ∂μ ≤
        walshBdgConst 1 * ∫ ω, (∫ z, H z ω ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ 1 ∂μ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hsq_int := (memLp_two_iff_integrable_sq hH.1.aestronglyMeasurable).mp hH.1
  have heq : ∫ ω, (J H ω) ^ 2 ∂μ =
      ∫ ω, ∫ z, H z ω ^ 2 ∂posHalfLineSpaceTimeMeasure ∂μ := by
    rw [(hJ.isometry H hH).2.2]
    exact integral_prod_symm (fun zω : (ℝ × ℝ) × Ω ↦ Function.uncurry H zω ^ 2) hsq_int
  have h_quad : Integrable (fun ω ↦ (∫ z, H z ω ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ 1) μ :=
    hsq_int.integral_prod_right.congr (.of_forall fun ω ↦ by simp only [pow_one]; rfl)
  exact ⟨heq, (IsLineWalshIntegralFor.memLp_two_mul_of_quadVar hJ hH le_rfl h_quad).2⟩

end ProbabilityTheory.SheCore
