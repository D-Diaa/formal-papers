module

public import PaperLib.Probability.RandomMatrixUniversality.BootstrapScaleBounds
public import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleAvg
public import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleMoments

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Probabilistic Local Semicircle Law Bootstrap and Sharp Polish

Under standard Lean axioms, multi-scale probabilistic bootstrap and sharp single-point polish for
interpolated
complex Hermitian Wigner--GUE matrices `M(θ) = cos θ • A + sin θ • G`, combining the high-moment
averaged and entrywise residual inequalities (`LocalSemicircleAvg`, `LocalSemicircleMoments`) with
the deterministic macro-stage closure (`BootstrapScaleBounds`).

## Main results
* `ProbabilityTheory.prob_not_mem_bootstrapGoodSet_stage_le`: `k`-stage macro-scale induction
  yielding `P.real {ω | M ω ∉ bootstrapGoodSet N E η} ≤ N^(-D)` whenever
  `max 10 (4 * E) ≤ (N^(1/40000))^k * η`.
* `ProbabilityTheory.prob_not_mem_bootstrapGoodSet_le`: full bootstrap-domain probability bound
  (`k = 28000` macro stages) across `1 ≤ E ≤ 310 * N^(1/200)`,
  `N^(-2/3 - 1/1600) ≤ η ≤ max 10 (4 * E)`, `N^(3/1600) ≤ N * η * ‖β(E + i η)‖`.
* `ProbabilityTheory.prob_local_semicircle_polish_le`: single-point sharp polish bounding
  `‖m_N(z) - m_sc(z)‖`, off-diagonal `‖G_{ab}(z)‖`, and diagonal `‖G_{aa}(z) - m_sc(z)‖` at any
  accuracy `N^ε` (`ε > 0`) with failure probability `≤ N^(-D)`.
* `ProbabilityTheory.prob_local_semicircle_sharp_avg_le`: sharp averaged local semicircle law
  with explicit `(1500 * γ^(1/4) + 2500 * ((‖z‖ + 7) * η / β)) / (N * η)` rate.
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory PaperLib.Probability Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

/-! ### Part 1: Measurability, Integrability, and Single-Point Markov Tail Bounds -/
section SinglePointMarkov

private lemma isHermitian_interp_lsb {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ) (ω : Ω) :
    (Real.cos θ • A ω + Real.sin θ • G ω).IsHermitian :=
  ((hdata.hA_herm ω).smul (by simp [IsSelfAdjoint])).add
    ((hdata.hG_herm ω).smul (by simp [IsSelfAdjoint]))

private lemma measurable_interp_lsb {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ) :
    Measurable (fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω) :=
  ((measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      hdata.hA_meas i j).const_smul (Real.cos θ)).add
    ((measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      hdata.hG_meas i j).const_smul (Real.sin θ))

private lemma integrable_norm_avgResidual_pow_interp {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ) (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (p : ℕ) :
    Integrable (fun ω ↦ ‖avgResidual (Real.cos θ • A ω + Real.sin θ • G ω) z‖ ^ (2 * p)) P := by
  let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
  have hM_herm := isHermitian_interp_lsb hdata
  have hM_meas := measurable_interp_lsb hdata
  have hcont : Continuous (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
      ‖avgResidual (hermPart Y) z‖ ^ (2 * p)) :=
    (continuous_norm.comp (by
      simpa only [iteratedDeriv_zero, zero_smul, add_zero] using
        continuous_iteratedDeriv_avgResidual_zero (N := N)
          (Matrix.isHermitian_symmElementary ⟨0, hN⟩ ⟨0, hN⟩) hz.ne' 0)).pow (2 * p)
  have heq : (fun ω ↦ ‖avgResidual (M ω) z‖ ^ (2 * p)) =
      (fun Y ↦ ‖avgResidual (hermPart Y) z‖ ^ (2 * p)) ∘ M :=
    funext fun ω ↦ by dsimp only [Function.comp_apply, M]; rw [hermPart_eq_self (hM_herm ω)]
  set M_gl : ℝ := max 1 z.im⁻¹
  set Cz_gl : ℝ := ‖z‖ + M_gl
  have hgl (ω : Ω) : ‖avgResidual (M ω) z‖ ≤ M_gl ^ 2 + ‖z‖ * M_gl + 1 := by
    rw [avgResidual_def]
    have hm : ‖normTrace (M ω) z‖ ≤ M_gl :=
      (norm_normTrace_le_inv_im (hM_herm ω) hz).trans (le_max_right _ _)
    have h1 : ‖normTrace (M ω) z * normTrace (M ω) z‖ ≤ M_gl ^ 2 := by
      rw [norm_mul, sq]; exact mul_le_mul hm hm (norm_nonneg _) (by positivity)
    have h2 : ‖z * normTrace (M ω) z‖ ≤ ‖z‖ * M_gl := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hm (norm_nonneg z)
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    exact add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) le_rfl
  refine (integrable_const ((M_gl ^ 2 + ‖z‖ * M_gl + 1) ^ (2 * p))).mono'
    (by rw [heq]; exact (hcont.measurable.comp hM_meas).aestronglyMeasurable)
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hgl ω) _)

private lemma integrable_norm_entryResidual_pow_interp {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ) {z : ℂ} (hz : 0 < z.im) (p : ℕ) (a b : Fin N) :
    Integrable (fun ω ↦
      ‖entryResidual (Real.cos θ • A ω + Real.sin θ • G ω) z a b‖ ^ (2 * p)) P := by
  let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
  have hM_herm := isHermitian_interp_lsb hdata
  have hM_meas := measurable_interp_lsb hdata
  have hcont : Continuous (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
      ‖entryResidual (hermPart Y) z a b‖ ^ (2 * p)) :=
    (continuous_norm.comp (by
      simpa only [iteratedDeriv_zero, zero_smul, add_zero] using
        continuous_iteratedDeriv_entryResidual_zero (N := N)
          (Matrix.isHermitian_symmElementary a a) hz.ne' 0 a b)).pow (2 * p)
  have heq : (fun ω ↦ ‖entryResidual (M ω) z a b‖ ^ (2 * p)) =
      (fun Y ↦ ‖entryResidual (hermPart Y) z a b‖ ^ (2 * p)) ∘ M :=
    funext fun ω ↦ by dsimp only [Function.comp_apply, M]; rw [hermPart_eq_self (hM_herm ω)]
  set M_gl : ℝ := max 1 z.im⁻¹
  set Cz_gl : ℝ := ‖z‖ + M_gl
  have hgl (ω : Ω) : ‖entryResidual (M ω) z a b‖ ≤ Cz_gl * M_gl + 1 := by
    rw [entryResidual_def]
    have hm : ‖normTrace (M ω) z‖ ≤ M_gl :=
      (norm_normTrace_le_inv_im (hM_herm ω) hz).trans (le_max_right _ _)
    have hG : ‖(M ω - z • 1)⁻¹ a b‖ ≤ M_gl :=
      (norm_resolvent_apply_le_inv_im (hM_herm ω) hz a b).trans (le_max_right _ _)
    have h1 : ‖(1 : Matrix (Fin N) (Fin N) ℂ) a b‖ ≤ 1 := by
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    have h2 : ‖(z + normTrace (M ω) z) * (M ω - z • 1)⁻¹ a b‖ ≤ Cz_gl * M_gl := by
      rw [norm_mul]
      exact mul_le_mul ((norm_add_le _ _).trans (by linarith)) hG (norm_nonneg _)
        (by positivity)
    exact (norm_add_le _ _).trans (add_le_add h2 h1)
  refine (integrable_const ((Cz_gl * M_gl + 1) ^ (2 * p))).mono'
    (by rw [heq]; exact (hcont.measurable.comp hM_meas).aestronglyMeasurable)
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hgl ω) _)

private lemma badFactor_div_rpow_le {N : ℕ} (hN : 1 ≤ N) {E η t_scale Ψ : ℝ}
    (hE1 : 1 ≤ E) (hE_ub : E ≤ 310 * (N : ℝ) ^ (1 / 200 : ℝ))
    (hη_lb : (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) ≤ η) (hη_ub : η ≤ max 10 (4 * E))
    (ht : 1 ≤ t_scale) (hΨ : (N : ℝ)⁻¹ ≤ Ψ) (p : ℕ) :
    let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
    (t_scale * Ψ)⁻¹ ^ (2 * p) *
        ((‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4)) ≤
      1551 ^ (2 * p) * (N : ℝ) ^ (10 * p + 4) := by
  intro z
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hη_pos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hη_lb
  have hz_im : z.im = η := by simp [z]
  have hMgl_le : max 1 z.im⁻¹ ≤ (N : ℝ) := by
    rw [hz_im]
    refine max_le hN1 ?_
    have hη_ge : (N : ℝ)⁻¹ ≤ η := by
      rw [← Real.rpow_neg_one]
      exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans hη_lb
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hNpos) hη_ge
  have hCz_le : ‖z‖ + max 1 z.im⁻¹ ≤ 1551 * (N : ℝ) := by
    obtain ⟨_, hz_ub, _⟩ := domain_norm_and_denom_le hN hE1 hE_ub hη_pos hη_ub
    have hrN : (N : ℝ) ^ (1 / 200 : ℝ) ≤ (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _)
    linarith
  have hinv_le : (t_scale * Ψ)⁻¹ ≤ (N : ℝ) := by
    have h1 : (N : ℝ)⁻¹ ≤ t_scale * Ψ := by
      calc (N : ℝ)⁻¹ = 1 * (N : ℝ)⁻¹ := (one_mul _).symm
        _ ≤ t_scale * Ψ := mul_le_mul ht hΨ (by positivity) (by linarith)
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hNpos) h1
  have hΨ_pos : 0 < Ψ := lt_of_lt_of_le (inv_pos.mpr hNpos) hΨ
  have hinv_nn : 0 ≤ (t_scale * Ψ)⁻¹ := inv_nonneg.mpr (mul_nonneg (by linarith) hΨ_pos.le)
  have hMgl_nn : 0 ≤ max 1 z.im⁻¹ := le_trans zero_le_one (le_max_left _ _)
  have hCz_nn : 0 ≤ ‖z‖ + max 1 z.im⁻¹ := add_nonneg (norm_nonneg z) hMgl_nn
  calc (t_scale * Ψ)⁻¹ ^ (2 * p) *
          ((‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4))
      ≤ (N : ℝ) ^ (2 * p) * ((1551 * (N : ℝ)) ^ (2 * p) * (N : ℝ) ^ (6 * p + 4)) := by
        refine mul_le_mul (pow_le_pow_left₀ hinv_nn hinv_le _)
          (mul_le_mul (pow_le_pow_left₀ hCz_nn hCz_le _)
            (pow_le_pow_left₀ hMgl_nn hMgl_le _) (pow_nonneg hMgl_nn _) (by positivity))
          (mul_nonneg (pow_nonneg hCz_nn _) (pow_nonneg hMgl_nn _)) (by positivity)
    _ = 1551 ^ (2 * p) * (N : ℝ) ^ (2 * p + 2 * p + (6 * p + 4)) := by
        rw [mul_pow, pow_add, pow_add]; ring
    _ = 1551 ^ (2 * p) * (N : ℝ) ^ (10 * p + 4) := by congr 2; omega

private lemma prob_avgResidual_gt_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ)
    (hN : 1 ≤ N) {E η α M0 B0 I0 Cz : ℝ}
    (hE1 : 1 ≤ E) (hE_ub : E ≤ 310 * (N : ℝ) ^ (1 / 200 : ℝ))
    (hη_lb : (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) ≤ η) (hη_ub : η ≤ max 10 (4 * E))
    (hα : 0 < α) (hM0 : 1 ≤ M0) (hB0 : 0 ≤ B0) (hI0 : 0 ≤ I0)
    (hCz_ge : ‖(E : ℂ) + Complex.I * (η : ℂ)‖ + M0 ≤ Cz) (hM0_sq : M0 ≤ Real.sqrt N)
    (ha_le : (B0 + M0 / ((N : ℝ) * η)) / ((N : ℝ) * η) ≤ 1)
    (hR_small : 16 * R * M0 ≤ 1)
    {E_good : Set Ω} (hE_meas : MeasurableSet E_good)
    (hE_G : ∀ ω ∈ E_good, ∀ u v,
      ‖((Real.cos θ • A ω + Real.sin θ • G ω) - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ u v‖ ≤ M0)
    (hE_I : ∀ ω ∈ E_good, ∀ u,
      (((Real.cos θ • A ω + Real.sin θ • G ω) -
        ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ u u).im ≤ I0)
    (hE_B0 : ∀ ω ∈ E_good,
      ‖2 * normTrace (Real.cos θ • A ω + Real.sin θ • G ω) ((E : ℂ) + Complex.I * (η : ℂ)) +
        ((E : ℂ) + Complex.I * (η : ℂ))‖ ≤ B0)
    (p : ℕ) (hp : 1 ≤ p) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
    let Ψ : ℝ := avgMomScale N η M0 B0 I0 Cz
    P.real {ω | (N : ℝ) ^ α * Ψ < ‖avgResidual (M ω) z‖} ≤
      avgMomConst p c₂ μ * (N : ℝ) ^ (-(2 * p : ℝ) * α) +
      avgMomConst p c₂ μ * 1551 ^ (2 * p) * (N : ℝ) ^ (10 * p + 4) * P.real E_goodᶜ := by
  intro M z Ψ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hη_pos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hη_lb
  have hz_im : z.im = η := by simp [z]
  have hz : 0 < z.im := by rw [hz_im]; exact hη_pos
  have hNη : 1 ≤ (N : ℝ) * z.im := by
    rw [hz_im]
    calc (1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
      _ = (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) := by rw [Real.rpow_one]
      _ ≤ (N : ℝ) * η := mul_le_mul_of_nonneg_left hη_lb hNpos.le
  have hCz1 : 1 ≤ Cz := by linarith [norm_nonneg z]
  have hΨ_lb : (N : ℝ)⁻¹ ≤ Ψ := inv_le_avgMomScale hN hη_pos hM0 hCz1
  have hΨ_pos : 0 < Ψ := lt_of_lt_of_le (inv_pos.mpr hNpos) hΨ_lb
  have hsc1 : 1 ≤ (N : ℝ) ^ α := Real.one_le_rpow hN1 hα.le
  have ht_pos : 0 < (N : ℝ) ^ α * Ψ := mul_pos (Real.rpow_pos_of_pos hNpos α) hΨ_pos
  have hC_nn : 0 ≤ avgMomConst p c₂ μ := avgMomConst_nonneg p hdata.hc₂_nonneg hdata.hμ_nonneg
  have hint := integrable_norm_avgResidual_pow_interp hdata hN hz p
  have hmom := integral_norm_avgResidual_pow_le hdata hN hz hNη hM0 hB0 hI0 hCz_ge hM0_sq
    (by simpa [hz_im] using ha_le) hR_small hE_meas hE_G hE_I hE_B0 p hp
  have hsub_lt : {ω | (N : ℝ) ^ α * Ψ < ‖avgResidual (M ω) z‖} ⊆
      {ω | (N : ℝ) ^ α * Ψ ≤ ‖avgResidual (M ω) z‖} :=
    fun ω hω ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hω))
  have hmarkov : P.real {ω | (N : ℝ) ^ α * Ψ < ‖avgResidual (M ω) z‖} ≤
      ((N : ℝ) ^ α * Ψ)⁻¹ ^ (2 * p) * ∫ ω, ‖avgResidual (M ω) z‖ ^ (2 * p) ∂P :=
    (measureReal_mono hsub_lt).trans
      (measureReal_norm_ge_le_of_integral_pow ht_pos hint)
  have h1 : ((N : ℝ) ^ α * Ψ)⁻¹ ^ (2 * p) * (avgMomConst p c₂ μ * Ψ ^ (2 * p)) =
      avgMomConst p c₂ μ * (N : ℝ) ^ (-(2 * p : ℝ) * α) := by
    rw [mul_inv, mul_pow, inv_pow, inv_pow]
    have hrpow : (((N : ℝ) ^ α) ^ (2 * p))⁻¹ = (N : ℝ) ^ (-(2 * p : ℝ) * α) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ α) (2 * p), ← Real.rpow_mul hNpos.le,
        ← Real.rpow_neg hNpos.le]
      congr 1; push_cast; ring
    rw [show (((N : ℝ) ^ α) ^ (2 * p))⁻¹ * (Ψ ^ (2 * p))⁻¹ * (avgMomConst p c₂ μ * Ψ ^ (2 * p)) =
      avgMomConst p c₂ μ * (((N : ℝ) ^ α) ^ (2 * p))⁻¹ * ((Ψ ^ (2 * p))⁻¹ * Ψ ^ (2 * p)) by ring,
      inv_mul_cancel₀ (pow_pos hΨ_pos _).ne', mul_one, hrpow]
  have hbad := badFactor_div_rpow_le hN hE1 hE_ub hη_lb hη_ub hsc1 hΨ_lb p
  have h2 : ((N : ℝ) ^ α * Ψ)⁻¹ ^ (2 * p) *
      (avgMomConst p c₂ μ * (‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4) *
        P.real E_goodᶜ) ≤
      avgMomConst p c₂ μ * 1551 ^ (2 * p) * (N : ℝ) ^ (10 * p + 4) * P.real E_goodᶜ := by
    have hrearr : ((N : ℝ) ^ α * Ψ)⁻¹ ^ (2 * p) *
        (avgMomConst p c₂ μ * (‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4) *
          P.real E_goodᶜ) =
        avgMomConst p c₂ μ * P.real E_goodᶜ * (((N : ℝ) ^ α * Ψ)⁻¹ ^ (2 * p) *
          ((‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4))) := by ring
    rw [hrearr]
    calc avgMomConst p c₂ μ * P.real E_goodᶜ * _
        ≤ avgMomConst p c₂ μ * P.real E_goodᶜ * (1551 ^ (2 * p) * (N : ℝ) ^ (10 * p + 4)) :=
          mul_le_mul_of_nonneg_left hbad (mul_nonneg hC_nn measureReal_nonneg)
      _ = _ := by ring
  calc P.real {ω | (N : ℝ) ^ α * Ψ < ‖avgResidual (M ω) z‖}
      ≤ ((N : ℝ) ^ α * Ψ)⁻¹ ^ (2 * p) *
          (avgMomConst p c₂ μ * Ψ ^ (2 * p) + avgMomConst p c₂ μ *
            (‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4) * P.real E_goodᶜ) :=
        hmarkov.trans (mul_le_mul_of_nonneg_left (by simpa [hz_im] using hmom) (by positivity))
    _ = ((N : ℝ) ^ α * Ψ)⁻¹ ^ (2 * p) * (avgMomConst p c₂ μ * Ψ ^ (2 * p)) +
        ((N : ℝ) ^ α * Ψ)⁻¹ ^ (2 * p) *
          (avgMomConst p c₂ μ * (‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4) *
            P.real E_goodᶜ) := mul_add _ _ _
    _ ≤ _ := by rw [h1]; exact add_le_add le_rfl h2

private lemma prob_entryResidual_gt_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ)
    (hN : 1 ≤ N) {E η α M0 I0 Cz : ℝ}
    (hE1 : 1 ≤ E) (hE_ub : E ≤ 310 * (N : ℝ) ^ (1 / 200 : ℝ))
    (hη_lb : (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) ≤ η) (hη_ub : η ≤ max 10 (4 * E))
    (hα : 0 < α) (hM0 : 1 ≤ M0) (hI0 : 0 ≤ I0)
    (hCz_ge : ‖(E : ℂ) + Complex.I * (η : ℂ)‖ + M0 ≤ Cz) (hM0_sq : M0 ≤ Real.sqrt N)
    (hR_small : 16 * R * M0 ≤ 1)
    {E_good : Set Ω} (hE_meas : MeasurableSet E_good)
    (hE_G : ∀ ω ∈ E_good, ∀ u v,
      ‖((Real.cos θ • A ω + Real.sin θ • G ω) - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ u v‖ ≤ M0)
    (hE_I : ∀ ω ∈ E_good, ∀ u,
      (((Real.cos θ • A ω + Real.sin θ • G ω) -
        ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ u u).im ≤ I0)
    (p : ℕ) (hp : 1 ≤ p) (a b : Fin N) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
    let Ψ : ℝ := entryMomScale N η M0 I0 Cz
    P.real {ω | (N : ℝ) ^ α * Ψ < ‖entryResidual (M ω) z a b‖} ≤
      entryMomConst p c₂ μ * (N : ℝ) ^ (-(2 * p : ℝ) * α) +
      entryMomConst p c₂ μ * 1551 ^ (2 * p) * (N : ℝ) ^ (10 * p + 4) * P.real E_goodᶜ := by
  intro M z Ψ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hη_pos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hη_lb
  have hz_im : z.im = η := by simp [z]
  have hz : 0 < z.im := by rw [hz_im]; exact hη_pos
  have hNη : 1 ≤ (N : ℝ) * z.im := by
    rw [hz_im]
    calc (1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
      _ = (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) := by rw [Real.rpow_one]
      _ ≤ (N : ℝ) * η := mul_le_mul_of_nonneg_left hη_lb hNpos.le
  have hCz1 : 1 ≤ Cz := by linarith [norm_nonneg z]
  have hΨ_lb : (N : ℝ)⁻¹ ≤ Ψ := by
    have hsN_le : Real.sqrt N ≤ (N : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨hNpos.le, by nlinarith⟩
    exact (inv_anti₀ (Real.sqrt_pos.mpr hNpos) hsN_le).trans
      (inv_sqrt_le_entryMomScale hN hM0 hCz1)
  have hΨ_pos : 0 < Ψ := lt_of_lt_of_le (inv_pos.mpr hNpos) hΨ_lb
  have hsc1 : 1 ≤ (N : ℝ) ^ α := Real.one_le_rpow hN1 hα.le
  have ht_pos : 0 < (N : ℝ) ^ α * Ψ := mul_pos (Real.rpow_pos_of_pos hNpos α) hΨ_pos
  have hC_nn : 0 ≤ entryMomConst p c₂ μ :=
    entryMomConst_nonneg p hdata.hc₂_nonneg hdata.hμ_nonneg
  have hint := integrable_norm_entryResidual_pow_interp hdata hz p a b
  have hmom := integral_norm_entryResidual_pow_le hdata hN hz hNη hM0 hI0 hCz_ge hM0_sq
    hR_small hE_meas hE_G hE_I p hp a b
  have hsub_lt : {ω | (N : ℝ) ^ α * Ψ < ‖entryResidual (M ω) z a b‖} ⊆
      {ω | (N : ℝ) ^ α * Ψ ≤ ‖entryResidual (M ω) z a b‖} :=
    fun ω hω ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hω))
  have hmarkov : P.real {ω | (N : ℝ) ^ α * Ψ < ‖entryResidual (M ω) z a b‖} ≤
      ((N : ℝ) ^ α * Ψ)⁻¹ ^ (2 * p) * ∫ ω, ‖entryResidual (M ω) z a b‖ ^ (2 * p) ∂P :=
    (measureReal_mono hsub_lt).trans (measureReal_norm_ge_le_of_integral_pow ht_pos hint)
  have h1 : ((N : ℝ) ^ α * Ψ)⁻¹ ^ (2 * p) * (entryMomConst p c₂ μ * Ψ ^ (2 * p)) =
      entryMomConst p c₂ μ * (N : ℝ) ^ (-(2 * p : ℝ) * α) := by
    rw [mul_inv, mul_pow, inv_pow, inv_pow]
    have hrpow : (((N : ℝ) ^ α) ^ (2 * p))⁻¹ = (N : ℝ) ^ (-(2 * p : ℝ) * α) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ α) (2 * p), ← Real.rpow_mul hNpos.le,
        ← Real.rpow_neg hNpos.le]
      congr 1; push_cast; ring
    rw [show (((N : ℝ) ^ α) ^ (2 * p))⁻¹ * (Ψ ^ (2 * p))⁻¹ *
        (entryMomConst p c₂ μ * Ψ ^ (2 * p)) =
      entryMomConst p c₂ μ * (((N : ℝ) ^ α) ^ (2 * p))⁻¹ * ((Ψ ^ (2 * p))⁻¹ * Ψ ^ (2 * p)) by
        ring,
      inv_mul_cancel₀ (pow_pos hΨ_pos _).ne', mul_one, hrpow]
  have hbad := badFactor_div_rpow_le hN hE1 hE_ub hη_lb hη_ub hsc1 hΨ_lb p
  have h2 : ((N : ℝ) ^ α * Ψ)⁻¹ ^ (2 * p) *
      (entryMomConst p c₂ μ * (‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4) *
        P.real E_goodᶜ) ≤
      entryMomConst p c₂ μ * 1551 ^ (2 * p) * (N : ℝ) ^ (10 * p + 4) * P.real E_goodᶜ := by
    have hrearr : ((N : ℝ) ^ α * Ψ)⁻¹ ^ (2 * p) *
        (entryMomConst p c₂ μ * (‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4) *
          P.real E_goodᶜ) =
        entryMomConst p c₂ μ * P.real E_goodᶜ * (((N : ℝ) ^ α * Ψ)⁻¹ ^ (2 * p) *
          ((‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4))) := by ring
    rw [hrearr]
    calc entryMomConst p c₂ μ * P.real E_goodᶜ * _
        ≤ entryMomConst p c₂ μ * P.real E_goodᶜ * (1551 ^ (2 * p) * (N : ℝ) ^ (10 * p + 4)) :=
          mul_le_mul_of_nonneg_left hbad (mul_nonneg hC_nn measureReal_nonneg)
      _ = _ := by ring
  calc P.real {ω | (N : ℝ) ^ α * Ψ < ‖entryResidual (M ω) z a b‖}
      ≤ ((N : ℝ) ^ α * Ψ)⁻¹ ^ (2 * p) *
          (entryMomConst p c₂ μ * Ψ ^ (2 * p) + entryMomConst p c₂ μ *
            (‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4) * P.real E_goodᶜ) :=
        hmarkov.trans (mul_le_mul_of_nonneg_left (by simpa [hz_im] using hmom) (by positivity))
    _ = ((N : ℝ) ^ α * Ψ)⁻¹ ^ (2 * p) * (entryMomConst p c₂ μ * Ψ ^ (2 * p)) +
        ((N : ℝ) ^ α * Ψ)⁻¹ ^ (2 * p) *
          (entryMomConst p c₂ μ * (‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4) *
            P.real E_goodᶜ) := mul_add _ _ _
    _ ≤ _ := by rw [h1]; exact add_le_add le_rfl h2

end SinglePointMarkov

/-! ### Part 2: Macro-Stage Probabilistic Bootstrap (`k = 28000` Stages) -/
section MacroStageBootstrap

private lemma prob_not_mem_bootstrapGoodSet_one_stage {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r) (p : ℕ) (hp : 1 ≤ p) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ R : ℝ},
        IsInterpolatedWigner P A G θ c₂ R μ →
        R ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) →
        ∀ {E η_lo η_hi : ℝ},
          1 ≤ E → E ≤ 310 * (N : ℝ) ^ (1 / 200 : ℝ) →
          (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) ≤ η_lo →
          η_lo ≤ η_hi → η_hi ≤ max 10 (4 * E) →
          η_hi ≤ (N : ℝ) ^ (1 / 40000 : ℝ) * η_lo →
          (N : ℝ) ^ (3 / 1600 : ℝ) ≤
            (N : ℝ) * η_lo *
              ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η_lo : ℂ))‖ →
          let M : Ω → Matrix (Fin N) (Fin N) ℂ :=
            fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
          P.real {ω | M ω ∉ bootstrapGoodSet N E η_lo} ≤
            (101 * avgMomConst p c₂ μ + entryMomConst p c₂ μ) *
              (N : ℝ) ^ (2 - (2 * p : ℝ) / 10000) +
            ((101 * avgMomConst p c₂ μ + entryMomConst p c₂ μ) * 1551 ^ (2 * p) + 1) *
              (N : ℝ) ^ (10 * p + 6) * P.real {ω | M ω ∉ bootstrapGoodSet N E η_hi} := by
  obtain ⟨N_det, hNdet1, hdet⟩ := bootstrap_stage_det
  obtain ⟨N_M0, _, hN_M0⟩ := exists_nat_mul_rpow_le 6 (1 / 40000) (1 / 2) (by norm_num)
  obtain ⟨N_R, _, hN_R⟩ := exists_nat_mul_rpow_le 96 (1 / 40000) (1 / 4) (by norm_num)
  obtain ⟨N_a, _, hN_a⟩ :=
    exists_nat_mul_rpow_le 6214 (1 / 20000 + 1 / 200) (1 / 3 - 1 / 1600) (by norm_num)
  let N₀ : ℕ := max N_det (max N_M0 (max N_R N_a))
  refine ⟨N₀, by omega, fun N hN Ω _ P _ A G θ R hdata hR E η_lo η_hi hE1 hE_ub hη_lb hlo_hi
      hhi_ub hhi_rat hNηβ_lo ↦ ?_⟩
  dsimp only
  let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
  have h1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  set r : ℝ := (N : ℝ) ^ (1 / 40000 : ℝ)
  have hr1 : 1 ≤ r := Real.one_le_rpow hN1 (by norm_num)
  have hη_lo_pos : 0 < η_lo := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hη_lb
  have hη_hi_pos : 0 < η_hi := hη_lo_pos.trans_le hlo_hi
  have hM_herm := isHermitian_interp_lsb hdata
  have hM_meas := measurable_interp_lsb hdata
  let E_good : Set Ω := M ⁻¹' bootstrapGoodSet N E η_hi
  have hE_meas : MeasurableSet E_good :=
    measurableSet_preimage_bootstrapGoodSet hM_meas hη_hi_pos
  have hEc_eq : E_goodᶜ = {ω | M ω ∉ bootstrapGoodSet N E η_hi} := rfl
  have hM0_sq : 6 * r ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]; exact hN_M0 N (by omega)
  have hR_small : 16 * R * (6 * r) ≤ 1 := by
    have h96 := hN_R N (by omega)
    calc 16 * R * (6 * r) ≤ 16 * (N : ℝ) ^ (-(1 : ℝ) / 4) * (6 * r) := by gcongr
      _ = (96 * r) * ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
          rw [neg_div, Real.rpow_neg hNpos.le]; ring
      _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right h96 (by positivity)
      _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hNpos _).ne'
  let ηg : ℕ → ℝ := fun j ↦ max η_lo (geomEtaMesh η_hi (100 / 101) j)
  let zg : ℕ → ℂ := fun j ↦ (E : ℂ) + Complex.I * (ηg j : ℂ)
  let βg : ℕ → ℝ := fun j ↦ ‖semicircleStabilityDenom 0 1 (zg j)‖
  let z_lo : ℂ := (E : ℂ) + Complex.I * (η_lo : ℂ)
  let β_lo : ℝ := ‖semicircleStabilityDenom 0 1 z_lo‖
  let S_avg : ℕ → Set Ω := fun j ↦
    {ω | (N : ℝ) ^ (1 / 10000 : ℝ) *
      avgMomScale N (ηg j) (6 * r) (4 * r ^ 2 * βg j)
        (r ^ 3 * diagImEnv N E (ηg j)) (10 * r * max 1 (βg j)) < ‖avgResidual (M ω) (zg j)‖}
  let S_ent : Fin N × Fin N → Set Ω := fun ab ↦
    {ω | (N : ℝ) ^ (1 / 10000 : ℝ) *
      entryMomScale N η_lo (6 * r) (r ^ 3 * diagImEnv N E η_lo) (10 * r * max 1 β_lo) <
        ‖entryResidual (M ω) z_lo ab.1 ab.2‖}
  have hsub : {ω | M ω ∉ bootstrapGoodSet N E η_lo} ⊆
      E_goodᶜ ∪ ((⋃ j ∈ Finset.range (100 * N + 1), S_avg j) ∪
        (⋃ ab ∈ (Finset.univ : Finset (Fin N × Fin N)), S_ent ab)) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_range,
      Finset.mem_univ, not_or, not_exists, not_not, S_avg, S_ent, Set.mem_ofPred_eq,
      not_lt, forall_const] at hnot
    obtain ⟨hgood, havg_ok, hent_ok⟩ := hnot
    exact hω (hdet N (by omega) (hM_herm ω) hE1 hE_ub hη_lb hlo_hi hhi_ub hhi_rat hNηβ_lo hgood
      (fun j hj ↦ havg_ok j (Nat.lt_succ_of_le hj)) (fun a b ↦ hent_ok (a, b)))
  have havg_pt (j : ℕ) : P.real (S_avg j) ≤
      avgMomConst p c₂ μ * (N : ℝ) ^ (-(2 * p : ℝ) / 10000) +
      avgMomConst p c₂ μ * 1551 ^ (2 * p) * (N : ℝ) ^ (10 * p + 4) * P.real E_goodᶜ := by
    have hlo_j : η_lo ≤ ηg j := le_max_left _ _
    have hhi_j : ηg j ≤ η_hi := max_le hlo_hi (by
      rw [geomEtaMesh_def]
      exact mul_le_of_le_one_right hη_hi_pos.le (pow_le_one₀ (by norm_num) (by norm_num)))
    have hη_j_pos : 0 < ηg j := hη_lo_pos.trans_le hlo_j
    have hhi_rat_j : η_hi ≤ r * ηg j :=
      hhi_rat.trans (mul_le_mul_of_nonneg_left hlo_j (by linarith))
    have hNη_j : (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ) ≤ (N : ℝ) * ηg j := by
      calc (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ)
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) := by
            rw [← Real.rpow_add hNpos]; congr 1; ring
        _ = (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) := by rw [Real.rpow_one]
        _ ≤ (N : ℝ) * ηg j := mul_le_mul_of_nonneg_left (hη_lb.trans hlo_j) hNpos.le
    have hNη1 : 1 ≤ (N : ℝ) * ηg j :=
      (Real.one_le_rpow hN1 (by norm_num)).trans hNη_j
    have ha_le : (4 * r ^ 2 * βg j + 6 * r / ((N : ℝ) * ηg j)) / ((N : ℝ) * ηg j) ≤ 1 := by
      rw [div_le_one (mul_pos hNpos hη_j_pos)]
      obtain ⟨_, _, hB_ub⟩ :=
        domain_norm_and_denom_le h1 hE1 hE_ub hη_j_pos (hhi_j.trans hhi_ub)
      have hβ_ub : βg j ≤ 1552 * (N : ℝ) ^ (1 / 200 : ℝ) := (le_max_right 1 _).trans hB_ub
      have hr2_eq : r ^ 2 = (N : ℝ) ^ (1 / 20000 : ℝ) := by
        dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
      have hr_le : r ≤ (N : ℝ) ^ (1 / 20000 + 1 / 200 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have h6_le : 6 * r / ((N : ℝ) * ηg j) ≤ 6 * (N : ℝ) ^ (1 / 20000 + 1 / 200 : ℝ) :=
        (div_le_self (by positivity) hNη1).trans (mul_le_mul_of_nonneg_left hr_le (by norm_num))
      have h4_le : 4 * r ^ 2 * βg j ≤ 6208 * (N : ℝ) ^ (1 / 20000 + 1 / 200 : ℝ) := by
        calc 4 * r ^ 2 * βg j
            ≤ 4 * (N : ℝ) ^ (1 / 20000 : ℝ) * (1552 * (N : ℝ) ^ (1 / 200 : ℝ)) := by
              rw [hr2_eq]; gcongr
          _ = 6208 * (N : ℝ) ^ (1 / 20000 + 1 / 200 : ℝ) := by rw [Real.rpow_add hNpos]; ring
      exact (add_le_add h4_le h6_le).trans (by
        have h6214 := hN_a N (by omega); linarith)
    have hCz_ge : ‖zg j‖ + 6 * r ≤ 10 * r * max 1 (βg j) := by
      have hz4 := norm_le_four_mul_max_one_stabilityDenom (z := zg j) (by simp [zg, hη_j_pos])
      have hB1 : 1 ≤ max 1 (βg j) := le_max_left _ _
      nlinarith
    have hdrop (ω : Ω) (hω : ω ∈ E_good) :=
      bootstrapGoodSet_eta_drop h1 (hM_herm ω) hη_j_pos hhi_j hr1 hhi_rat_j hω
    have hexp : -(2 * (p : ℝ)) * (1 / 10000 : ℝ) = -(2 * (p : ℝ)) / 10000 := by ring
    have hgt := prob_avgResidual_gt_le hdata h1 hE1 hE_ub (hη_lb.trans hlo_j) (hhi_j.trans hhi_ub)
      (by norm_num : (0 : ℝ) < 1 / 10000) (by linarith : 1 ≤ 6 * r) (by positivity)
      (mul_nonneg (pow_nonneg (by linarith : 0 ≤ r) 3) (diagImEnv_nonneg hη_j_pos))
      hCz_ge hM0_sq ha_le hR_small hE_meas
      (fun ω hω ↦ (hdrop ω hω).1) (fun ω hω ↦ (hdrop ω hω).2.1)
      (fun ω hω ↦ (hdrop ω hω).2.2.1) p hp
    rwa [hexp] at hgt
  have hent_pt (ab : Fin N × Fin N) : P.real (S_ent ab) ≤
      entryMomConst p c₂ μ * (N : ℝ) ^ (-(2 * p : ℝ) / 10000) +
      entryMomConst p c₂ μ * 1551 ^ (2 * p) * (N : ℝ) ^ (10 * p + 4) * P.real E_goodᶜ := by
    have hCz_ge : ‖z_lo‖ + 6 * r ≤ 10 * r * max 1 β_lo := by
      have hz4 := norm_le_four_mul_max_one_stabilityDenom (z := z_lo) (by simp [z_lo, hη_lo_pos])
      have hB1 : 1 ≤ max 1 β_lo := le_max_left _ _
      nlinarith
    have hdrop (ω : Ω) (hω : ω ∈ E_good) :=
      bootstrapGoodSet_eta_drop h1 (hM_herm ω) hη_lo_pos hlo_hi hr1 hhi_rat hω
    have hexp : -(2 * (p : ℝ)) * (1 / 10000 : ℝ) = -(2 * (p : ℝ)) / 10000 := by ring
    have hgt := prob_entryResidual_gt_le hdata h1 hE1 hE_ub hη_lb (hlo_hi.trans hhi_ub)
      (by norm_num : (0 : ℝ) < 1 / 10000) (by linarith : 1 ≤ 6 * r)
      (mul_nonneg (pow_nonneg (by linarith : 0 ≤ r) 3) (diagImEnv_nonneg hη_lo_pos))
      hCz_ge hM0_sq hR_small hE_meas
      (fun ω hω ↦ (hdrop ω hω).1) (fun ω hω ↦ (hdrop ω hω).2.1) p hp ab.1 ab.2
    rwa [hexp] at hgt
  have hunion : P.real {ω | M ω ∉ bootstrapGoodSet N E η_lo} ≤
      P.real E_goodᶜ + (∑ j ∈ Finset.range (100 * N + 1), P.real (S_avg j)) +
        ∑ ab ∈ (Finset.univ : Finset (Fin N × Fin N)), P.real (S_ent ab) := by
    have h1 := measureReal_mono (μ := P) hsub
    have h2 := measureReal_union_le (μ := P) E_goodᶜ
      ((⋃ j ∈ Finset.range (100 * N + 1), S_avg j) ∪
        (⋃ ab ∈ (Finset.univ : Finset (Fin N × Fin N)), S_ent ab))
    have h3 := measureReal_union_le (μ := P) (⋃ j ∈ Finset.range (100 * N + 1), S_avg j)
      (⋃ ab ∈ (Finset.univ : Finset (Fin N × Fin N)), S_ent ab)
    have h4 := measureReal_biUnion_finset_le (P := P) (Finset.range (100 * N + 1)) S_avg
    have h5 := measureReal_biUnion_finset_le (P := P) (Finset.univ : Finset (Fin N × Fin N)) S_ent
    linarith
  have hsum_avg : ∑ j ∈ Finset.range (100 * N + 1), P.real (S_avg j) ≤
      101 * (N : ℝ) ^ 2 * (avgMomConst p c₂ μ * (N : ℝ) ^ (-(2 * p : ℝ) / 10000) +
        avgMomConst p c₂ μ * 1551 ^ (2 * p) * (N : ℝ) ^ (10 * p + 4) * P.real E_goodᶜ) := by
    refine (Finset.sum_le_sum fun j _ ↦ havg_pt j).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcard : ((100 * N + 1 : ℕ) : ℝ) ≤ 101 * (N : ℝ) ^ 2 := by
      push_cast; nlinarith
    have hC_nn := avgMomConst_nonneg p hc₂ hμ
    exact mul_le_mul_of_nonneg_right hcard (add_nonneg (by positivity)
      (mul_nonneg (by positivity) measureReal_nonneg))
  have hsum_ent : ∑ ab ∈ (Finset.univ : Finset (Fin N × Fin N)), P.real (S_ent ab) ≤
      (N : ℝ) ^ 2 * (entryMomConst p c₂ μ * (N : ℝ) ^ (-(2 * p : ℝ) / 10000) +
        entryMomConst p c₂ μ * 1551 ^ (2 * p) * (N : ℝ) ^ (10 * p + 4) * P.real E_goodᶜ) := by
    refine (Finset.sum_le_sum fun ab _ ↦ hent_pt ab).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rw [sq]
  have hpow1 : (N : ℝ) ^ 2 * (N : ℝ) ^ (-(2 * p : ℝ) / 10000) =
      (N : ℝ) ^ (2 - (2 * p : ℝ) / 10000) := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos]; congr 1; push_cast; ring
  have hpow2 : (N : ℝ) ^ 2 * (N : ℝ) ^ (10 * p + 4) = (N : ℝ) ^ (10 * p + 6) := by
    rw [← pow_add]; congr 1; omega
  have h1_le_pow : P.real E_goodᶜ ≤ (N : ℝ) ^ (10 * p + 6) * P.real E_goodᶜ :=
    le_mul_of_one_le_left measureReal_nonneg (one_le_pow₀ hN1)
  rw [← hEc_eq]
  have halg : 101 * (N : ℝ) ^ 2 * (avgMomConst p c₂ μ * (N : ℝ) ^ (-(2 * p : ℝ) / 10000) +
        avgMomConst p c₂ μ * 1551 ^ (2 * p) * (N : ℝ) ^ (10 * p + 4) * P.real E_goodᶜ) +
      (N : ℝ) ^ 2 * (entryMomConst p c₂ μ * (N : ℝ) ^ (-(2 * p : ℝ) / 10000) +
        entryMomConst p c₂ μ * 1551 ^ (2 * p) * (N : ℝ) ^ (10 * p + 4) * P.real E_goodᶜ) +
      (N : ℝ) ^ (10 * p + 6) * P.real E_goodᶜ =
      (101 * avgMomConst p c₂ μ + entryMomConst p c₂ μ) *
        ((N : ℝ) ^ 2 * (N : ℝ) ^ (-(2 * p : ℝ) / 10000)) +
      ((101 * avgMomConst p c₂ μ + entryMomConst p c₂ μ) * 1551 ^ (2 * p) + 1) *
        ((N : ℝ) ^ 2 * (N : ℝ) ^ (10 * p + 4)) * P.real E_goodᶜ := by
    rw [hpow2]; ring
  rw [hpow1, hpow2] at halg
  linarith

/-- **Stage-`k` macro bootstrap**: for any `k : ℕ` and target decay exponent `D : ℝ`, there exists
`N₀ ≥ 1` (depending only on `c₂, μ, k, D`) such that for all `N ≥ N₀`, every interpolated Wigner
matrix with `R ≤ N^(-1/4)`, and every `(E, η)` in the bootstrap domain within `k` macro stages
of `max 10 (4 * E)`, `P.real {ω | M ω ∉ bootstrapGoodSet N E η} ≤ N^(-D)`. -/
theorem prob_not_mem_bootstrapGoodSet_stage_le {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r) (k : ℕ) (D : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ R : ℝ},
        IsInterpolatedWigner P A G θ c₂ R μ →
        R ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) →
        ∀ {E η : ℝ},
          1 ≤ E → E ≤ 310 * (N : ℝ) ^ (1 / 200 : ℝ) →
          (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) ≤ η → η ≤ max 10 (4 * E) →
          max 10 (4 * E) ≤ ((N : ℝ) ^ (1 / 40000 : ℝ)) ^ k * η →
          (N : ℝ) ^ (3 / 1600 : ℝ) ≤
            (N : ℝ) * η *
              ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η : ℂ))‖ →
          let M : Ω → Matrix (Fin N) (Fin N) ℂ :=
            fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
          P.real {ω | M ω ∉ bootstrapGoodSet N E η} ≤ (N : ℝ) ^ (-D) := by
  induction k generalizing D with
  | zero =>
    refine ⟨1, le_rfl, fun N hN Ω _ P _ A G θ R hdata _ E η hE1 _ hη_lb hη_ub htop _ ↦ ?_⟩
    dsimp only
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [pow_zero, one_mul] at htop
    have hη_eq : η = max 10 (4 * E) := le_antisymm hη_ub htop
    have hempty : {ω | Real.cos θ • A ω + Real.sin θ • G ω ∉ bootstrapGoodSet N E η} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      rw [hη_eq]
      exact mem_bootstrapGoodSet_of_max_ten_four (isHermitian_interp_lsb hdata ω) hE1
    rw [hempty, measureReal_empty]
    exact Real.rpow_nonneg hNpos.le _
  | succ k ih =>
    set D' : ℝ := max 0 D
    set p : ℕ := 5000 * (Nat.ceil D' + 4)
    have hp1 : 1 ≤ p := by dsimp only [p]; omega
    set D_prev : ℝ := D' + (10 * p + 8 : ℕ)
    obtain ⟨N_prev, hNprev1, hprev⟩ := ih D_prev
    obtain ⟨N_st, hNst1, hst⟩ := prob_not_mem_bootstrapGoodSet_one_stage hc₂ hμ p hp1
    set C₁ : ℝ := 2 * (101 * avgMomConst p c₂ μ + entryMomConst p c₂ μ)
    set C₂ : ℝ := 2 * ((101 * avgMomConst p c₂ μ + entryMomConst p c₂ μ) * 1551 ^ (2 * p) + 1)
    obtain ⟨N₁, _, hN₁⟩ :=
      exists_nat_mul_rpow_le C₁ (2 - (2 * p : ℝ) / 10000) (-D') (by
        have hceil : D' ≤ (Nat.ceil D' : ℝ) := Nat.le_ceil D'
        have hp_cast : (p : ℝ) = 5000 * ((Nat.ceil D' : ℝ) + 4) := by
          dsimp only [p]; push_cast; ring
        linarith)
    obtain ⟨N₂, _, hN₂⟩ := exists_nat_mul_rpow_le C₂ (-D' - 2) (-D') (by linarith)
    let N₀ : ℕ := max (max N_prev N_st) (max N₁ N₂)
    refine ⟨N₀, by omega, fun N hN Ω _ P _ A G θ R hdata hR E η hE1 hE_ub hη_lb hη_ub htop
        hNηβ ↦ ?_⟩
    dsimp only
    have h1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h1
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
    set r : ℝ := (N : ℝ) ^ (1 / 40000 : ℝ)
    have hr1 : 1 ≤ r := Real.one_le_rpow hN1 (by norm_num)
    have hη_pos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hη_lb
    set η_hi : ℝ := min (max 10 (4 * E)) (r * η)
    have hlo_hi : η ≤ η_hi := le_min hη_ub (le_mul_of_one_le_left hη_pos.le hr1)
    have hhi_ub : η_hi ≤ max 10 (4 * E) := min_le_left _ _
    have hhi_rat : η_hi ≤ r * η := min_le_right _ _
    have htop_hi : max 10 (4 * E) ≤ r ^ k * η_hi := by
      rcases min_cases (max 10 (4 * E)) (r * η) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [show η_hi = max 10 (4 * E) from hmin]
        exact le_mul_of_one_le_left (le_trans (by norm_num) (le_max_left 10 (4 * E)))
          (one_le_pow₀ hr1)
      · rw [show η_hi = r * η from hmin]
        calc max 10 (4 * E) ≤ r ^ (k + 1) * η := htop
          _ = r ^ k * (r * η) := by rw [pow_succ]; ring
    have hNηβ_hi : (N : ℝ) ^ (3 / 1600 : ℝ) ≤
        (N : ℝ) * η_hi * ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η_hi : ℂ))‖ :=
      hNηβ.trans (mul_le_mul (mul_le_mul_of_nonneg_left hlo_hi hNpos.le)
        (norm_stabDen_mono_im hη_pos hlo_hi) (norm_nonneg _) (by positivity))
    have hq_hi := hprev N (by omega) hdata hR hE1 hE_ub (hη_lb.trans hlo_hi) hhi_ub htop_hi hNηβ_hi
    have hstage := hst N (by omega) hdata hR hE1 hE_ub hη_lb hlo_hi hhi_ub hhi_rat hNηβ
    have hp1_bd : (101 * avgMomConst p c₂ μ + entryMomConst p c₂ μ) *
        (N : ℝ) ^ (2 - (2 * p : ℝ) / 10000) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-D') := by
      have h := hN₁ N (by omega); dsimp only [C₁] at h; linarith
    have hpow_comb : (N : ℝ) ^ (10 * p + 6) * (N : ℝ) ^ (-D_prev) = (N : ℝ) ^ (-D' - 2) := by
      rw [← Real.rpow_natCast (N : ℝ) (10 * p + 6), ← Real.rpow_add hNpos]
      congr 1; dsimp only [D_prev]; push_cast; ring
    have hp2_bd : ((101 * avgMomConst p c₂ μ + entryMomConst p c₂ μ) * 1551 ^ (2 * p) + 1) *
        (N : ℝ) ^ (10 * p + 6) *
          P.real {ω | Real.cos θ • A ω + Real.sin θ • G ω ∉ bootstrapGoodSet N E η_hi} ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (-D') := by
      have hCa_nn := avgMomConst_nonneg p hc₂ hμ
      have hCe_nn := entryMomConst_nonneg p hc₂ hμ
      have h := hN₂ N (by omega)
      calc _ ≤ ((101 * avgMomConst p c₂ μ + entryMomConst p c₂ μ) * 1551 ^ (2 * p) + 1) *
            ((N : ℝ) ^ (10 * p + 6) * (N : ℝ) ^ (-D_prev)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_hi (by positivity))
              (by positivity)
        _ = (1 / 2 : ℝ) * (C₂ * (N : ℝ) ^ (-D' - 2)) := by
            rw [hpow_comb]; dsimp only [C₂]; generalize (1551 : ℝ) ^ (2 * p) = K; ring
        _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-D') := mul_le_mul_of_nonneg_left h (by norm_num)
    have hD_le : (N : ℝ) ^ (-D') ≤ (N : ℝ) ^ (-D) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg (le_max_right 0 D))
    exact hstage.trans ((add_le_add hp1_bd hp2_bd).trans (by linarith))

/-- **Full-domain macro bootstrap**: for every `c₂ ≥ 0`, uniform moment sequence `μ ≥ 0`, and
polynomial decay exponent `D : ℝ`, there exists `N₀ ≥ 1` such that for all `N ≥ N₀`, every
interpolated complex Hermitian Wigner--GUE matrix with `R ≤ N^(-1/4)`, and every `(E, η)` in the
bootstrap domain, `P.real {ω | M ω ∉ bootstrapGoodSet N E η} ≤ N^(-D)`. -/
theorem prob_not_mem_bootstrapGoodSet_le {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r) (D : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ R : ℝ},
        IsInterpolatedWigner P A G θ c₂ R μ →
        R ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) →
        ∀ {E η : ℝ},
          1 ≤ E → E ≤ 310 * (N : ℝ) ^ (1 / 200 : ℝ) →
          (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) ≤ η → η ≤ max 10 (4 * E) →
          (N : ℝ) ^ (3 / 1600 : ℝ) ≤
            (N : ℝ) * η *
              ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η : ℂ))‖ →
          let M : Ω → Matrix (Fin N) (Fin N) ℂ :=
            fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
          P.real {ω | M ω ∉ bootstrapGoodSet N E η} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N_st, hNst1, hst⟩ := prob_not_mem_bootstrapGoodSet_stage_le hc₂ hμ 28000 D
  obtain ⟨N_cov, _, hNcov⟩ :=
    exists_nat_mul_rpow_le 1240 (1 / 200 + 2 / 3 + 1 / 1600) (7 / 10) (by norm_num)
  refine ⟨max N_st N_cov, by omega,
    fun N hN Ω _ P _ A G θ R hdata hR E η hE1 hE_ub hη_lb hη_ub hNηβ ↦ ?_⟩
  have h1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  have htop : max 10 (4 * E) ≤ ((N : ℝ) ^ (1 / 40000 : ℝ)) ^ 28000 * η := by
    have hpow : ((N : ℝ) ^ (1 / 40000 : ℝ)) ^ 28000 = (N : ℝ) ^ (7 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
    have hmax_le : max 10 (4 * E) ≤ 1240 * (N : ℝ) ^ (1 / 200 : ℝ) :=
      max_le (by nlinarith [Real.one_le_rpow hN1 (by norm_num : (0 : ℝ) ≤ 1 / 200)])
        (by linarith)
    have hcov := hNcov N (by omega)
    rw [hpow]
    calc max 10 (4 * E) ≤ 1240 * (N : ℝ) ^ (1 / 200 : ℝ) := hmax_le
      _ = 1240 * (N : ℝ) ^ (1 / 200 + 2 / 3 + 1 / 1600 : ℝ) *
            (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
      _ ≤ (N : ℝ) ^ (7 / 10 : ℝ) * η :=
          mul_le_mul hcov hη_lb (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _)
  exact hst N (by omega) hdata hR hE1 hE_ub hη_lb hη_ub htop hNηβ

end MacroStageBootstrap

/-! ### Part 3: Single-Point Sharp Polish (Averaged and Entrywise Local Semicircle Law) -/
section SharpPolish

/-- **Single-point sharp polish**: on the bootstrap domain, for any accuracy exponent `ε > 0`
and decay exponent `D : ℝ`, with probability at least `1 - N^(-D)` we simultaneously have
`M ω ∈ bootstrapGoodSet N E η`, the sharpened averaged bound via `avgMomScale` at `(7, 2β, I_env)`,
and the sharpened off-diagonal and diagonal entrywise resolvent bounds via `entryMomScale`. -/
theorem prob_local_semicircle_polish_le {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r) {ε : ℝ} (hε : 0 < ε) (D : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ R : ℝ},
        IsInterpolatedWigner P A G θ c₂ R μ →
        R ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) →
        ∀ {E η : ℝ},
          1 ≤ E → E ≤ 310 * (N : ℝ) ^ (1 / 200 : ℝ) →
          (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) ≤ η → η ≤ max 10 (4 * E) →
          (N : ℝ) ^ (3 / 1600 : ℝ) ≤
            (N : ℝ) * η *
              ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η : ℂ))‖ →
          let M : Ω → Matrix (Fin N) (Fin N) ℂ :=
            fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
          let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
          let β : ℝ := ‖semicircleStabilityDenom 0 1 z‖
          let I_env : ℝ := diagImEnv N E η
          P.real {ω | ¬ (M ω ∈ bootstrapGoodSet N E η ∧
            ‖normTrace (M ω) z - resolventTransform (semicircleReal 0 1) z‖ ≤
              2 * (N : ℝ) ^ ε * (avgMomScale N η 7 (2 * β) I_env (‖z‖ + 7) / β) ∧
            (∀ a b : Fin N, a ≠ b →
              ‖(M ω - z • 1)⁻¹ a b‖ ≤
                2 * (N : ℝ) ^ ε * entryMomScale N η 7 I_env (‖z‖ + 7)) ∧
            (∀ a : Fin N,
              ‖(M ω - z • 1)⁻¹ a a - resolventTransform (semicircleReal 0 1) z‖ ≤
                2 * (N : ℝ) ^ ε * entryMomScale N η 7 I_env (‖z‖ + 7) +
                2 * ‖normTrace (M ω) z - resolventTransform (semicircleReal 0 1) z‖))} ≤
            (N : ℝ) ^ (-D) := by
  set D' : ℝ := max 0 D
  set p : ℕ := Nat.ceil ((D' + 4) / (2 * ε)) + 1
  have hp1 : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le _)
  set D_good : ℝ := D' + (10 * p + 8 : ℕ)
  obtain ⟨N_boot, hNboot1, hboot⟩ := prob_not_mem_bootstrapGoodSet_le hc₂ hμ D_good
  obtain ⟨N_R, _, hN_R⟩ := exists_nat_mul_rpow_le 112 0 (1 / 4) (by norm_num)
  obtain ⟨N_a, _, hN_a⟩ := exists_nat_mul_rpow_le 3111 (1 / 200) (1 / 3 - 1 / 1600) (by norm_num)
  set C₁ : ℝ := 2 * (avgMomConst p c₂ μ + entryMomConst p c₂ μ)
  set C₂ : ℝ := 2 * ((avgMomConst p c₂ μ + entryMomConst p c₂ μ) * 1551 ^ (2 * p) + 1)
  obtain ⟨N₁, _, hN₁⟩ := exists_nat_mul_rpow_le C₁ (2 - (2 * p : ℝ) * ε) (-D') (by
    have hceil : (D' + 4) / (2 * ε) ≤ (Nat.ceil ((D' + 4) / (2 * ε)) : ℝ) := Nat.le_ceil _
    have hmul : D' + 4 ≤ 2 * (Nat.ceil ((D' + 4) / (2 * ε)) : ℝ) * ε := by
      have h := mul_le_mul_of_nonneg_right hceil (show (0 : ℝ) ≤ 2 * ε by linarith)
      rw [div_mul_cancel₀ _ (by linarith)] at h; linarith
    have hp_cast : (p : ℝ) = (Nat.ceil ((D' + 4) / (2 * ε)) : ℝ) + 1 := by
      dsimp only [p]; push_cast; ring
    nlinarith)
  obtain ⟨N₂, _, hN₂⟩ := exists_nat_mul_rpow_le C₂ (-D' - 2) (-D') (by linarith)
  let N₀ : ℕ := max (max (max 49 N_boot) (max N_R N_a)) (max N₁ N₂)
  refine ⟨N₀, by omega, fun N hN Ω _ P _ A G θ R hdata hR E η hE1 hE_ub hη_lb hη_ub hNηβ ↦ ?_⟩
  dsimp only
  let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  set β : ℝ := ‖semicircleStabilityDenom 0 1 z‖
  set I_env : ℝ := diagImEnv N E η
  have h1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  have hη_pos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hη_lb
  have hz : 0 < z.im := by simp [z, hη_pos]
  have hβ_pos : 0 < β := norm_semicircleStabilityDenom_pos hz
  have hM_herm := isHermitian_interp_lsb hdata
  have hM_meas := measurable_interp_lsb hdata
  let E_good : Set Ω := M ⁻¹' bootstrapGoodSet N E η
  have hE_meas : MeasurableSet E_good :=
    measurableSet_preimage_bootstrapGoodSet hM_meas hη_pos
  have hM0_sq : (7 : ℝ) ≤ Real.sqrt N := by
    have h49 : (49 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 49 ≤ N)
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hR_small : 16 * R * 7 ≤ 1 := by
    have h112 := hN_R N (by omega); rw [Real.rpow_zero, mul_one] at h112
    calc 16 * R * 7 ≤ 112 * (N : ℝ) ^ (-(1 : ℝ) / 4) := by nlinarith
      _ = 112 * ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by rw [neg_div, Real.rpow_neg hNpos.le]
      _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right h112 (by positivity)
      _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hNpos _).ne'
  have ha_le : (2 * β + 7 / ((N : ℝ) * η)) / ((N : ℝ) * η) ≤ 1 := by
    have hNη_lb : (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ) ≤ (N : ℝ) * η := by
      calc (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ)
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) := by
            rw [← Real.rpow_add hNpos]; congr 1; ring
        _ = (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) := by rw [Real.rpow_one]
        _ ≤ (N : ℝ) * η := mul_le_mul_of_nonneg_left hη_lb hNpos.le
    have hNη1 : 1 ≤ (N : ℝ) * η := (Real.one_le_rpow hN1 (by norm_num)).trans hNη_lb
    obtain ⟨_, _, hB_ub⟩ := domain_norm_and_denom_le h1 hE1 hE_ub hη_pos hη_ub
    have hβ_ub : β ≤ 1552 * (N : ℝ) ^ (1 / 200 : ℝ) := (le_max_right 1 β).trans hB_ub
    have h7_le : 7 / ((N : ℝ) * η) ≤ 7 * (N : ℝ) ^ (1 / 200 : ℝ) :=
      (div_le_self (by norm_num) hNη1).trans
        (by nlinarith [Real.one_le_rpow hN1 (by norm_num : (0 : ℝ) ≤ 1 / 200)])
    rw [div_le_one (mul_pos hNpos hη_pos)]
    have h3111 := hN_a N (by omega); linarith
  have hE_G (ω : Ω) (hω : ω ∈ E_good) (u v : Fin N) : ‖(M ω - z • 1)⁻¹ u v‖ ≤ 7 := by
    have h := hω; rw [Set.mem_preimage, bootstrapGoodSet_def] at h
    have hG := h.2.1 u v; rw [hermPart_eq_self (hM_herm ω)] at hG; linarith
  have hE_I (ω : Ω) (hω : ω ∈ E_good) (u : Fin N) : ((M ω - z • 1)⁻¹ u u).im ≤ I_env := by
    have h := hω; rw [Set.mem_preimage, bootstrapGoodSet_def] at h
    have hI := h.2.2 u; rwa [hermPart_eq_self (hM_herm ω)] at hI
  have hE_B0 (ω : Ω) (hω : ω ∈ E_good) : ‖2 * normTrace (M ω) z + z‖ ≤ 2 * β := by
    have h := hω; rw [Set.mem_preimage, bootstrapGoodSet_def] at h
    have hm := h.1; rw [hermPart_eq_self (hM_herm ω)] at hm
    have hm16 : ‖normTrace (M ω) z - resolventTransform (semicircleReal 0 1) z‖ ≤ β / 16 :=
      hm.trans (min_le_right _ _)
    have hid : 2 * normTrace (M ω) z + z = semicircleStabilityDenom 0 1 z +
        2 * (normTrace (M ω) z - resolventTransform (semicircleReal 0 1) z) := by
      rw [semicircleStabilityDenom_def]; simp; ring
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat]; linarith
  let S_avg : Set Ω := {ω | (N : ℝ) ^ ε * avgMomScale N η 7 (2 * β) I_env (‖z‖ + 7) <
    ‖avgResidual (M ω) z‖}
  let S_ent : Fin N × Fin N → Set Ω := fun ab ↦
    {ω | (N : ℝ) ^ ε * entryMomScale N η 7 I_env (‖z‖ + 7) < ‖entryResidual (M ω) z ab.1 ab.2‖}
  have hsub : {ω | ¬ (M ω ∈ bootstrapGoodSet N E η ∧
      ‖normTrace (M ω) z - resolventTransform (semicircleReal 0 1) z‖ ≤
        2 * (N : ℝ) ^ ε * (avgMomScale N η 7 (2 * β) I_env (‖z‖ + 7) / β) ∧
      (∀ a b : Fin N, a ≠ b →
        ‖(M ω - z • 1)⁻¹ a b‖ ≤ 2 * (N : ℝ) ^ ε * entryMomScale N η 7 I_env (‖z‖ + 7)) ∧
      (∀ a : Fin N,
        ‖(M ω - z • 1)⁻¹ a a - resolventTransform (semicircleReal 0 1) z‖ ≤
          2 * (N : ℝ) ^ ε * entryMomScale N η 7 I_env (‖z‖ + 7) +
          2 * ‖normTrace (M ω) z - resolventTransform (semicircleReal 0 1) z‖))} ⊆
      E_goodᶜ ∪ (S_avg ∪ ⋃ ab ∈ (Finset.univ : Finset (Fin N × Fin N)), S_ent ab) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_univ, not_or,
      not_exists, not_not, S_avg, S_ent, Set.mem_ofPred_eq, not_lt, forall_const] at hnot
    obtain ⟨hgood, havg_ok, hent_ok⟩ := hnot
    have hm_good := hgood; rw [Set.mem_preimage, bootstrapGoodSet_def] at hm_good
    have hm_min := hm_good.1; rw [hermPart_eq_self (hM_herm ω)] at hm_min
    have hm_half : ‖normTrace (M ω) z - resolventTransform (semicircleReal 0 1) z‖ ≤ 1 / 2 :=
      (hm_min.trans (min_le_left _ _)).trans (by norm_num)
    have hm_β2 : ‖normTrace (M ω) z - resolventTransform (semicircleReal 0 1) z‖ ≤ β / 2 :=
      (hm_min.trans (min_le_right _ _)).trans (by linarith)
    have hm_bd : ‖normTrace (M ω) z - resolventTransform (semicircleReal 0 1) z‖ ≤
        2 * (N : ℝ) ^ ε * (avgMomScale N η 7 (2 * β) I_env (‖z‖ + 7) / β) := by
      have htwo := norm_sub_resolventTransform_semicircleReal_le_two_mul_div (a := 0) (v := 1) hz
        (by simpa using hm_β2)
      rw [← avgResidual_eq_semicircleResidual] at htwo
      calc ‖normTrace (M ω) z - resolventTransform (semicircleReal 0 1) z‖
          ≤ 2 * ‖avgResidual (M ω) z‖ / β := htwo
        _ ≤ 2 * ((N : ℝ) ^ ε * avgMomScale N η 7 (2 * β) I_env (‖z‖ + 7)) / β := by gcongr
        _ = _ := by ring
    refine hω ⟨hgood, hm_bd, fun a b hab ↦ ?_, fun a ↦ ?_⟩
    · exact (norm_resolvent_offDiag_le_two_mul_entryResidual hz hm_half hab).trans
        (by linarith [hent_ok (a, b)])
    · exact (norm_resolvent_diag_sub_semicircle_le hz hm_half a).trans
        (by linarith [hent_ok (a, a)])
  have havg_bd := prob_avgResidual_gt_le hdata h1 hE1 hE_ub hη_lb hη_ub hε (by norm_num)
    (by positivity) (diagImEnv_nonneg hη_pos) le_rfl hM0_sq ha_le hR_small hE_meas hE_G hE_I
    hE_B0 p hp1
  have hent_bd (ab : Fin N × Fin N) :=
    prob_entryResidual_gt_le hdata h1 hE1 hE_ub hη_lb hη_ub hε (by norm_num)
      (diagImEnv_nonneg hη_pos) le_rfl hM0_sq hR_small hE_meas hE_G hE_I p hp1 ab.1 ab.2
  have hq_good : P.real E_goodᶜ ≤ (N : ℝ) ^ (-D_good) :=
    hboot N (by omega) hdata hR hE1 hE_ub hη_lb hη_ub hNηβ
  have hunion : P.real {ω | ¬ (M ω ∈ bootstrapGoodSet N E η ∧
      ‖normTrace (M ω) z - resolventTransform (semicircleReal 0 1) z‖ ≤
        2 * (N : ℝ) ^ ε * (avgMomScale N η 7 (2 * β) I_env (‖z‖ + 7) / β) ∧
      (∀ a b : Fin N, a ≠ b →
        ‖(M ω - z • 1)⁻¹ a b‖ ≤ 2 * (N : ℝ) ^ ε * entryMomScale N η 7 I_env (‖z‖ + 7)) ∧
      (∀ a : Fin N,
        ‖(M ω - z • 1)⁻¹ a a - resolventTransform (semicircleReal 0 1) z‖ ≤
          2 * (N : ℝ) ^ ε * entryMomScale N η 7 I_env (‖z‖ + 7) +
          2 * ‖normTrace (M ω) z - resolventTransform (semicircleReal 0 1) z‖))} ≤
      P.real E_goodᶜ + P.real S_avg +
        ∑ ab ∈ (Finset.univ : Finset (Fin N × Fin N)), P.real (S_ent ab) := by
    have h1 := measureReal_mono (μ := P) hsub
    have h2 := measureReal_union_le (μ := P) E_goodᶜ
      (S_avg ∪ ⋃ ab ∈ (Finset.univ : Finset (Fin N × Fin N)), S_ent ab)
    have h3 := measureReal_union_le (μ := P) S_avg
      (⋃ ab ∈ (Finset.univ : Finset (Fin N × Fin N)), S_ent ab)
    have h4 := measureReal_biUnion_finset_le (P := P) (Finset.univ : Finset (Fin N × Fin N)) S_ent
    linarith
  have hsum_ent : ∑ ab ∈ (Finset.univ : Finset (Fin N × Fin N)), P.real (S_ent ab) ≤
      (N : ℝ) ^ 2 * (entryMomConst p c₂ μ * (N : ℝ) ^ (-(2 * p : ℝ) * ε) +
        entryMomConst p c₂ μ * 1551 ^ (2 * p) * (N : ℝ) ^ (10 * p + 4) * P.real E_goodᶜ) := by
    refine (Finset.sum_le_sum fun ab _ ↦ hent_bd ab).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rw [sq]
  have hN2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
  have hCa_nn := avgMomConst_nonneg p hc₂ hμ
  have hCe_nn := entryMomConst_nonneg p hc₂ hμ
  have havg_le_N2 : P.real S_avg ≤ (N : ℝ) ^ 2 *
      (avgMomConst p c₂ μ * (N : ℝ) ^ (-(2 * p : ℝ) * ε) +
        avgMomConst p c₂ μ * 1551 ^ (2 * p) * (N : ℝ) ^ (10 * p + 4) * P.real E_goodᶜ) :=
    havg_bd.trans (le_mul_of_one_le_left
      (add_nonneg (by positivity) (mul_nonneg (by positivity) measureReal_nonneg)) hN2_ge1)
  have hpow1 : (N : ℝ) ^ 2 * (N : ℝ) ^ (-(2 * p : ℝ) * ε) = (N : ℝ) ^ (2 - (2 * p : ℝ) * ε) := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos]; congr 1; push_cast; ring
  have hpow2 : (N : ℝ) ^ 2 * (N : ℝ) ^ (10 * p + 4) = (N : ℝ) ^ (10 * p + 6) := by
    rw [← pow_add]; congr 1; omega
  have hpow_comb : (N : ℝ) ^ (10 * p + 6) * (N : ℝ) ^ (-D_good) = (N : ℝ) ^ (-D' - 2) := by
    rw [← Real.rpow_natCast (N : ℝ) (10 * p + 6), ← Real.rpow_add hNpos]
    congr 1; dsimp only [D_good]; push_cast; ring
  have h1_le_pow : P.real E_goodᶜ ≤ (N : ℝ) ^ (10 * p + 6) * P.real E_goodᶜ :=
    le_mul_of_one_le_left measureReal_nonneg (one_le_pow₀ hN1)
  have hp1_bd : (avgMomConst p c₂ μ + entryMomConst p c₂ μ) *
      (N : ℝ) ^ (2 - (2 * p : ℝ) * ε) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-D') := by
    have h := hN₁ N (by omega); dsimp only [C₁] at h; linarith
  have hp2_bd : ((avgMomConst p c₂ μ + entryMomConst p c₂ μ) * 1551 ^ (2 * p) + 1) *
      (N : ℝ) ^ (10 * p + 6) * P.real E_goodᶜ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-D') := by
    have h := hN₂ N (by omega); dsimp only [C₂] at h
    calc _ ≤ ((avgMomConst p c₂ μ + entryMomConst p c₂ μ) * 1551 ^ (2 * p) + 1) *
          ((N : ℝ) ^ (10 * p + 6) * (N : ℝ) ^ (-D_good)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_good (by positivity))
            (by positivity)
      _ = ((avgMomConst p c₂ μ + entryMomConst p c₂ μ) * 1551 ^ (2 * p) + 1) *
          (N : ℝ) ^ (-D' - 2) := by rw [hpow_comb]
      _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-D') := by linarith
  have hD_le : (N : ℝ) ^ (-D') ≤ (N : ℝ) ^ (-D) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg (le_max_right 0 D))
  have halg : (N : ℝ) ^ 2 * (avgMomConst p c₂ μ * (N : ℝ) ^ (-(2 * p : ℝ) * ε) +
        avgMomConst p c₂ μ * 1551 ^ (2 * p) * (N : ℝ) ^ (10 * p + 4) * P.real E_goodᶜ) +
      (N : ℝ) ^ 2 * (entryMomConst p c₂ μ * (N : ℝ) ^ (-(2 * p : ℝ) * ε) +
        entryMomConst p c₂ μ * 1551 ^ (2 * p) * (N : ℝ) ^ (10 * p + 4) * P.real E_goodᶜ) +
      (N : ℝ) ^ (10 * p + 6) * P.real E_goodᶜ =
      (avgMomConst p c₂ μ + entryMomConst p c₂ μ) *
        ((N : ℝ) ^ 2 * (N : ℝ) ^ (-(2 * p : ℝ) * ε)) +
      ((avgMomConst p c₂ μ + entryMomConst p c₂ μ) * 1551 ^ (2 * p) + 1) *
        ((N : ℝ) ^ 2 * (N : ℝ) ^ (10 * p + 4)) * P.real E_goodᶜ := by
    rw [hpow2]; ring
  rw [hpow1, hpow2] at halg
  linarith

/-- **Sharp averaged local semicircle law**: if `0 < γ ≤ 1` satisfies `diagImEnv N E η ≤ 2 * γ * β`
and `η ≤ γ * β` at a point `(E, η)` in the bootstrap domain, then with probability at least
`1 - N^(-D)`,
`‖normTrace (M ω) z - m_sc(z)‖ ≤ 2 * N^ε * (1500 * γ^(1/4) + 2500 * ((‖z‖ + 7) * η / β)) / (N η)`.
-/
theorem prob_local_semicircle_sharp_avg_le {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r) {ε : ℝ} (hε : 0 < ε) (D : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ R : ℝ},
        IsInterpolatedWigner P A G θ c₂ R μ →
        R ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) →
        ∀ {E η γ : ℝ},
          1 ≤ E → E ≤ 310 * (N : ℝ) ^ (1 / 200 : ℝ) →
          (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) ≤ η → η ≤ max 10 (4 * E) →
          (N : ℝ) ^ (3 / 1600 : ℝ) ≤
            (N : ℝ) * η *
              ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η : ℂ))‖ →
          0 < γ → γ ≤ 1 →
          diagImEnv N E η ≤
            2 * γ * ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η : ℂ))‖ →
          η ≤ γ * ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η : ℂ))‖ →
          let M : Ω → Matrix (Fin N) (Fin N) ℂ :=
            fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
          let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
          let β : ℝ := ‖semicircleStabilityDenom 0 1 z‖
          P.real {ω | ¬ (M ω ∈ bootstrapGoodSet N E η ∧
            ‖normTrace (M ω) z - resolventTransform (semicircleReal 0 1) z‖ ≤
              2 * (N : ℝ) ^ ε *
                ((1500 * Real.sqrt (Real.sqrt γ) + 2500 * ((‖z‖ + 7) * η / β)) /
                  ((N : ℝ) * η)))} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N_pol, hNpol1, hpol⟩ := prob_local_semicircle_polish_le hc₂ hμ hε D
  obtain ⟨N_7, _, hN_7⟩ := exists_nat_mul_rpow_le 7 0 (3 / 1600) (by norm_num)
  refine ⟨max N_pol N_7, by omega,
    fun N hN Ω _ P _ A G θ R hdata hR E η γ hE1 hE_ub hη_lb hη_ub hNηβ hγ0 hγ1 hIγ hηγ ↦ ?_⟩
  dsimp only
  have h1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h1
  have hη_pos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hη_lb
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  set β : ℝ := ‖semicircleStabilityDenom 0 1 z‖
  have hβ_pos : 0 < β := norm_semicircleStabilityDenom_pos (by simp [z, hη_pos])
  have h7 : 7 / ((N : ℝ) * η) ≤ β := by
    rw [div_le_iff₀ (mul_pos hNpos hη_pos)]
    have h := hN_7 N (by omega); rw [Real.rpow_zero, mul_one] at h; linarith
  have hsharp := avgMomScale_sharp_div_le (Cz := ‖z‖ + 7) h1 hη_pos hβ_pos hγ0 hγ1 hIγ hηγ h7
    (by positivity)
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (hpol N (by omega) hdata hR hE1 hE_ub hη_lb hη_ub hNηβ)
  intro hgood_all
  refine hω ⟨hgood_all.1, hgood_all.2.1.trans ?_⟩
  exact mul_le_mul_of_nonneg_left hsharp (by positivity)

end SharpPolish

end ProbabilityTheory

end
