module

public import PaperLib.Analysis.PseudoParabolic.Duhamel1D
public import PaperLib.Analysis.PseudoParabolic.EnergyIdentities1D

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Unconditional Local Well-Posedness in `W^{3,2}(ℝ)` for 1D Pseudo-Parabolic Equations

This module establishes the unconditional local existence, `W^{3,2}(ℝ)` persistence, uniqueness,
and strong-solution regularity for the one-dimensional pseudo-parabolic Cauchy problem
`(1 - α ∂_x²) ∂_t φ - β ∂_x² φ + δ ∂_x³ φ + γ ∂_x⁴ φ = -∂_x(f(φ + U) - f(U)) + F`
(`α > 0`, `β ≥ 0`, `γ ≥ 0`, `δ ∈ ℝ`, `f ∈ C²(ℝ)`), with lifespan `t₀ = t₀(M) > 0` independent of
the initial time `τ ≥ 0`:

1. **Completeness of the `W^{3,2}`-bounded ball in `C⁰([τ, τ + t₀]; W^{2,2}(ℝ))`**:
   - `TauCeti.isClosed_wkp3_ball_in_wkp2`: Fatou/Plancherel closedness of the `W^{3,2}` ball of
     radius `R` inside `W^{2,2}(ℝ)`.
   - `TauCeti.isClosed_wkp3_ball_continuous`: closedness (hence completeness) of `Z_R` inside
     `C(Set.Icc τ T, W^{2,2}(ℝ))`.
2. **General unconditional mild fixed-point & uniqueness framework (`γ ≥ 0`, `δ ∈ ℝ`)**:
   - `TauCeti.pseudoParabolicMildRHS`: the mild Duhamel map parameterized by a `W^{3,2}(ℝ)`-valued
     forcing Duhamel term `W_F`.
   - `TauCeti.existsUnique_pseudoParabolicMild`: unconditional Banach contraction on `Z_{2M}`
     producing a unique mild solution `φ ∈ C⁰([τ, τ + t₀]; W^{3,2}(ℝ))` with `sup ‖φ‖ ≤ 2 M` and
     uniqueness among all continuous `W^{3,2}(ℝ)` mild solutions on `[τ, τ + t₀]`.
3. **Strong-solution differentiation and unconditional local well-posedness for `γ = δ = 0`**:
   - `TauCeti.pseudoParabolicZeroDispStrongSol_of_mild`: differentiating the `W^{3,2}` mild
     Duhamel formula in time for `γ = δ = 0` yields `φ_t ∈ C⁰([τ, τ + t₀]; W^{3,2}(ℝ))`, the
     Bochner FTC identity, and `(1 - α ∂_x²) φ_t - β ∂_x² φ = -∂_x N(φ, U) + F`.
   - `TauCeti.existsUnique_pseudoParabolic_local_zero_disp`: complete unconditional local
     well-posedness in `C⁰([τ, τ + t₀]; W^{3,2}(ℝ))` with `τ`-independent lifespan `t₀(M) > 0`
     for `γ = δ = 0`, ready to feed directly into `EnergyIdentities1D` and global continuation.

## Main declarations

* `TauCeti.isClosed_wkp3_ball_in_wkp2`, `TauCeti.isClosed_wkp3_ball_continuous`
* `TauCeti.pseudoParabolicMildRHS`, `TauCeti.pseudoParabolicMildUnique`
* `TauCeti.existsUnique_pseudoParabolicMild`
* `TauCeti.pseudoParabolicZeroDispStrongSol_of_mild`
* `TauCeti.existsUnique_pseudoParabolic_local_zero_disp`
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

/-! ### 0. Shared Fourier, Fatou, and Interval-Integral Helpers -/

private lemma wkpFourier1D_lowerOrder (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    wkpFourier1D k (Wkp.lowerOrder k u) = wkpFourier1D (k + 1) u := by
  rw [wkpFourier1D_def, wkpFourier1D_def, wkpValue1D_lowerOrder]

private lemma norm_sq_wkp_eq_sum_integral_fourier (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ‖u‖ ^ 2 = ∑ j : Fin (k + 1),
      ∫ ξ : ℝ, (2 * Real.pi * ξ) ^ (2 * j.1) * ‖wkpFourier1D k u ξ‖ ^ 2 := by
  rw [norm_sq_wkp_eq_sum_iterDeriv1D k u]
  exact Finset.sum_congr rfl fun j _ ↦
    norm_sq_wkpIterDeriv1D_eq_integral j.1 k (Nat.lt_succ_iff.mp j.2) u

private lemma integrable_weight_norm_wkpFourier1D_sq {j k : ℕ} (hjk : j ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    Integrable (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j) * ‖wkpFourier1D k u ξ‖ ^ 2) volume := by
  have hL2 := Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ
    (Complex.ofRealCLM.compLp (wkpIterDeriv1D j k hjk u)))
  refine ((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2).congr ?_
  filter_upwards [fourier_wkpIterDeriv1D_ae j k hjk u] with ξ hξ
  have h2pi : ‖(2 * Real.pi * Complex.I * (ξ : ℂ))‖ = |2 * Real.pi * ξ| := by
    rw [show (2 * Real.pi * Complex.I * (ξ : ℂ)) = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
        by push_cast; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hξ, norm_mul, norm_pow, mul_pow, h2pi, ← pow_mul, mul_comm j 2, pow_mul, sq_abs, ← pow_mul]

private lemma wkp_eq_of_wkpFourier1D_ae_eq {k : ℕ} {u v : Wkp (volume : Measure ℝ) ⊤ 2 k}
    (h : (wkpFourier1D k u : ℝ → ℂ) =ᵐ[volume] wkpFourier1D k v) : u = v := by
  have hF : wkpFourier1D k u = wkpFourier1D k v := Lp.ext h
  rw [wkpFourier1D_def, wkpFourier1D_def] at hF
  have hcomp := (Lp.fourierTransformₗᵢ ℝ ℂ).injective hF
  refine wkpValue1D_injective k (Lp.ext ?_)
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (wkpValue1D k u),
    Complex.ofRealCLM.coeFn_compLp (wkpValue1D k v),
    EventuallyEq.of_eq (congrArg (fun z : Lp ℂ 2 volume ↦ (z : ℝ → ℂ)) hcomp)] with x h1 h2 h3
  exact Complex.ofReal_injective (by simpa [h1, h2] using h3)

private lemma exists_nonneg_bound_on_Icc {g : ℝ → ℝ} (hg : Continuous g) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Set.Icc (-R) R, |g s| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-R) R) hg.continuousOn
  exact ⟨max K 0, le_max_right _ _, fun s hs ↦
    ((Real.norm_eq_abs (g s)) ▸ hK s hs).trans (le_max_left _ _)⟩

private lemma norm_toLp_le_of_dom {u g : ℝ → ℝ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hdom : ∀ x, |u x| ≤ g x) : ‖hu.toLp u‖ ≤ ‖hg.toLp g‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  rw [eLpNorm_congr_ae hu.coeFn_toLp, eLpNorm_congr_ae hg.coeFn_toLp]
  exact eLpNorm_mono hu.aestronglyMeasurable fun x ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hdom x).trans (le_abs_self _)

private lemma norm_sq_wkp3_fourier_weight (u : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    ‖u‖ ^ 2 = ∫ ξ : ℝ, (1 + (2 * Real.pi * ξ) ^ 2 + (2 * Real.pi * ξ) ^ 4 +
      (2 * Real.pi * ξ) ^ 6) * ‖wkpFourier1D 3 u ξ‖ ^ 2 := by
  rw [norm_sq_wkp_eq_sum_integral_fourier 3 u, Fin.sum_univ_four]
  have h0 := integrable_weight_norm_wkpFourier1D_sq (j := 0) (k := 3) (by omega) u
  have h1 := integrable_weight_norm_wkpFourier1D_sq (j := 1) (k := 3) (by omega) u
  have h2 := integrable_weight_norm_wkpFourier1D_sq (j := 2) (k := 3) (by omega) u
  have h3 := integrable_weight_norm_wkpFourier1D_sq (j := 3) (k := 3) le_rfl u
  have h01 : Integrable (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * 0) * ‖wkpFourier1D 3 u ξ‖ ^ 2 +
      (2 * Real.pi * ξ) ^ (2 * 1) * ‖wkpFourier1D 3 u ξ‖ ^ 2) volume := h0.add h1
  have h012 : Integrable (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * 0) * ‖wkpFourier1D 3 u ξ‖ ^ 2 +
      (2 * Real.pi * ξ) ^ (2 * 1) * ‖wkpFourier1D 3 u ξ‖ ^ 2 +
      (2 * Real.pi * ξ) ^ (2 * 2) * ‖wkpFourier1D 3 u ξ‖ ^ 2) volume := h01.add h2
  change ((∫ ξ : ℝ, (2 * Real.pi * ξ) ^ (2 * 0) * ‖wkpFourier1D 3 u ξ‖ ^ 2) +
      ∫ ξ : ℝ, (2 * Real.pi * ξ) ^ (2 * 1) * ‖wkpFourier1D 3 u ξ‖ ^ 2) +
      (∫ ξ : ℝ, (2 * Real.pi * ξ) ^ (2 * 2) * ‖wkpFourier1D 3 u ξ‖ ^ 2) +
      ∫ ξ : ℝ, (2 * Real.pi * ξ) ^ (2 * 3) * ‖wkpFourier1D 3 u ξ‖ ^ 2 = _
  rw [← integral_add h0 h1, ← integral_add h01 h2, ← integral_add h012 h3]
  exact integral_congr_ae (.of_forall fun ξ ↦ by
    simp only [mul_zero, pow_zero, one_mul, mul_one,
      show (2 * 2 : ℕ) = 4 by rfl, show (2 * 3 : ℕ) = 6 by rfl]; ring)

/-! ### 1. Completeness of the `W^{3,2}`-Bounded Ball in `C⁰([τ, T]; W^{2,2}(ℝ))` -/

/-- **Fatou/Plancherel closedness of the `W^{3,2}(ℝ)` ball inside `W^{2,2}(ℝ)`**:
for every `R : ℝ`, the set `{u ∈ W^{2,2}(ℝ) | ∃ u₃ ∈ W^{3,2}(ℝ), lowerOrder 2 u₃ = u ∧ ‖u₃‖ ≤ R}`
is closed in `W^{2,2}(ℝ)`. -/
theorem isClosed_wkp3_ball_in_wkp2 (R : ℝ) :
    IsClosed {u : Wkp (volume : Measure ℝ) ⊤ 2 2 |
      ∃ u₃ : Wkp (volume : Measure ℝ) ⊤ 2 3, Wkp.lowerOrder 2 u₃ = u ∧ ‖u₃‖ ≤ R} := by
  rw [← isSeqClosed_iff_isClosed]
  intro un u hun hlim
  choose v hv_eq hv_le using hun
  have hR_nn : 0 ≤ R := (norm_nonneg (v 0)).trans (hv_le 0)
  have hF_lim : Tendsto (fun n ↦ wkpFourier1D 2 (un n)) atTop (𝓝 (wkpFourier1D 2 u)) :=
    (wkpFourier1D 2).continuous.tendsto u |>.comp hlim
  have hF_meas := tendstoInMeasure_of_tendsto_Lp hF_lim
  obtain ⟨ns, _, hns_ae⟩ := hF_meas.exists_seq_tendsto_ae
  let w : ℝ → ℝ := fun ξ ↦
    1 + (2 * Real.pi * ξ) ^ 2 + (2 * Real.pi * ξ) ^ 4 + (2 * Real.pi * ξ) ^ 6
  have hw_nn (ξ : ℝ) : 0 ≤ w ξ := by
    dsimp only [w]
    have h4 : 0 ≤ (2 * Real.pi * ξ) ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity
    have h6 : 0 ≤ (2 * Real.pi * ξ) ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul]; positivity
    positivity
  let F : ℕ → ℝ → ℝ≥0∞ := fun k ξ ↦
    ENNReal.ofReal (w ξ * ‖wkpFourier1D 2 (un (ns k)) ξ‖ ^ 2)
  let G : ℝ → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (w ξ * ‖wkpFourier1D 2 u ξ‖ ^ 2)
  have hF_int (k : ℕ) : ∫⁻ ξ : ℝ, F k ξ ∂volume ≤ ENNReal.ofReal (R ^ 2) := by
    have hint : Integrable (fun ξ ↦ w ξ * ‖wkpFourier1D 3 (v (ns k)) ξ‖ ^ 2) volume := by
      have h0 := integrable_weight_norm_wkpFourier1D_sq (j := 0) (k := 3) (by omega) (v (ns k))
      have h1 := integrable_weight_norm_wkpFourier1D_sq (j := 1) (k := 3) (by omega) (v (ns k))
      have h2 := integrable_weight_norm_wkpFourier1D_sq (j := 2) (k := 3) (by omega) (v (ns k))
      have h3 := integrable_weight_norm_wkpFourier1D_sq (j := 3) (k := 3) le_rfl (v (ns k))
      exact (((h0.add h1).add h2).add h3).congr (.of_forall fun ξ ↦ by
        simp only [Pi.add_apply, mul_zero, pow_zero, one_mul, mul_one,
          show (2 * 2 : ℕ) = 4 by rfl, show (2 * 3 : ℕ) = 6 by rfl, w]; ring)
    have hlin : ∫⁻ ξ : ℝ, F k ξ ∂volume =
        ENNReal.ofReal (∫ ξ : ℝ, w ξ * ‖wkpFourier1D 3 (v (ns k)) ξ‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun ξ ↦ mul_nonneg (hw_nn ξ) (sq_nonneg _))]
      exact lintegral_congr fun ξ ↦ by dsimp only [F]; rw [← hv_eq (ns k), wkpFourier1D_lowerOrder]
    rw [hlin, ← norm_sq_wkp3_fourier_weight (v (ns k))]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hv_le (ns k)) 2)
  have hG_le_liminf : ∀ᵐ ξ ∂volume, G ξ ≤ liminf (fun k ↦ F k ξ) atTop := by
    filter_upwards [hns_ae] with ξ hξ
    have ht : Tendsto (fun k ↦ F k ξ) atTop (𝓝 (G ξ)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.mul ((hξ.norm).pow 2))
    rw [ht.liminf_eq]
  have hF_meas' (k : ℕ) : AEMeasurable (F k) volume :=
    ((Continuous.aestronglyMeasurable (by dsimp only [w]; fun_prop)).mul
      ((Lp.aestronglyMeasurable (wkpFourier1D 2 (un (ns k)))).norm.pow 2)
      ).aemeasurable.ennreal_ofReal
  have hG_lint_le : ∫⁻ ξ : ℝ, G ξ ∂volume ≤ ENNReal.ofReal (R ^ 2) := by
    calc ∫⁻ ξ : ℝ, G ξ ∂volume
        ≤ ∫⁻ ξ : ℝ, liminf (fun k ↦ F k ξ) atTop ∂volume := lintegral_mono_ae hG_le_liminf
      _ ≤ liminf (fun k ↦ ∫⁻ ξ : ℝ, F k ξ ∂volume) atTop := lintegral_liminf_le' hF_meas'
      _ ≤ ENNReal.ofReal (R ^ 2) :=
          liminf_le_of_frequently_le' (.of_forall hF_int)
  have hG_int : Integrable (fun ξ : ℝ ↦ w ξ * ‖wkpFourier1D 2 u ξ‖ ^ 2) volume := by
    have hm : AEStronglyMeasurable (fun ξ : ℝ ↦ w ξ * ‖wkpFourier1D 2 u ξ‖ ^ 2) volume :=
      (Continuous.aestronglyMeasurable (by dsimp only [w]; fun_prop)).mul
        ((Lp.aestronglyMeasurable (wkpFourier1D 2 u)).norm.pow 2)
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hlt : ∫⁻ ξ : ℝ, G ξ ∂volume < ⊤ := hG_lint_le.trans_lt ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt (lintegral_mono fun ξ ↦ ?_) hlt
    dsimp only [G]
    rw [Real.eNorm_eq_ofReal (mul_nonneg (hw_nn ξ) (sq_nonneg _))]
  have hj_int (j : ℕ) (hj : j ≤ 3) :
      Integrable (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j) *
        ‖Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (wkpValue1D 2 u)) ξ‖ ^ 2) volume := by
    rw [← wkpFourier1D_def]
    refine hG_int.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      ((Lp.aestronglyMeasurable (wkpFourier1D 2 u)).norm.pow 2)) (.of_forall fun ξ ↦ ?_)
    have hpow_nn : 0 ≤ (2 * Real.pi * ξ) ^ (2 * j) := by rw [pow_mul]; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hpow_nn (sq_nonneg _))]
    have hle : (2 * Real.pi * ξ) ^ (2 * j) ≤ w ξ := by
      have h2 : 0 ≤ (2 * Real.pi * ξ) ^ 2 := sq_nonneg _
      have h4 : 0 ≤ (2 * Real.pi * ξ) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity
      have h6 : 0 ≤ (2 * Real.pi * ξ) ^ 6 := by
        rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul]; positivity
      dsimp only [w]
      interval_cases j <;> simp only [mul_zero, pow_zero, mul_one,
        show (2 * 2 : ℕ) = 4 by rfl, show (2 * 3 : ℕ) = 6 by rfl] <;> linarith
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  obtain ⟨u₃, hu₃_val, _⟩ := existsUnique_wkp_of_forall_integrable_fourier 3 (wkpValue1D 2 u) hj_int
  have hu₃_low : Wkp.lowerOrder 2 u₃ = u :=
    wkpValue1D_injective 2 (by rw [wkpValue1D_lowerOrder, hu₃_val])
  have hu₃_norm : ‖u₃‖ ≤ R := by
    have hsq : ‖u₃‖ ^ 2 ≤ R ^ 2 := by
      have hG_eq : ENNReal.ofReal (‖u₃‖ ^ 2) = ∫⁻ ξ : ℝ, G ξ ∂volume := by
        rw [norm_sq_wkp3_fourier_weight u₃,
          ofReal_integral_eq_lintegral_ofReal (hG_int.congr (.of_forall fun ξ ↦ by
            rw [← hu₃_low, wkpFourier1D_lowerOrder]))
          (.of_forall fun ξ ↦ mul_nonneg (hw_nn ξ) (sq_nonneg _))]
        exact lintegral_congr fun ξ ↦ by dsimp only [G]; rw [← hu₃_low, wkpFourier1D_lowerOrder]
      rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg R), hG_eq]
      exact hG_lint_le
    nlinarith [norm_nonneg u₃]
  exact ⟨u₃, hu₃_low, hu₃_norm⟩

/-- The `W^{3,2}(ℝ)`-bounded ball `Z_R` inside `C([τ, T], W^{2,2}(ℝ))` used in the Banach
contraction argument: continuous `W^{2,2}` curves whose values lift to `W^{3,2}` with uniform
norm bound `R`. -/
def wkp3BallInC0Wkp2 (τ T R : ℝ) :
    Set C(Set.Icc τ T, Wkp (volume : Measure ℝ) ⊤ 2 2) :=
  {φ | ∀ t : Set.Icc τ T, ∃ u₃ : Wkp (volume : Measure ℝ) ⊤ 2 3,
    Wkp.lowerOrder 2 u₃ = φ t ∧ ‖u₃‖ ≤ R}

theorem mem_wkp3BallInC0Wkp2_iff {τ T R : ℝ}
    {φ : C(Set.Icc τ T, Wkp (volume : Measure ℝ) ⊤ 2 2)} :
    φ ∈ wkp3BallInC0Wkp2 τ T R ↔
      ∀ t : Set.Icc τ T, ∃ u₃ : Wkp (volume : Measure ℝ) ⊤ 2 3,
        Wkp.lowerOrder 2 u₃ = φ t ∧ ‖u₃‖ ≤ R :=
  Iff.rfl

theorem zero_mem_wkp3BallInC0Wkp2 {τ T R : ℝ} (hR : 0 ≤ R) :
    (0 : C(Set.Icc τ T, Wkp (volume : Measure ℝ) ⊤ 2 2)) ∈ wkp3BallInC0Wkp2 τ T R :=
  fun _ ↦ ⟨0, by rw [← Wkp.lowerOrderL_apply, map_zero]; rfl, by rw [norm_zero]; exact hR⟩

/-- Closedness of `wkp3BallInC0Wkp2 τ T R` inside `C([τ, T], W^{2,2}(ℝ))`. -/
theorem isClosed_wkp3_ball_continuous (τ T R : ℝ) :
    IsClosed (wkp3BallInC0Wkp2 τ T R) := by
  have heq : wkp3BallInC0Wkp2 τ T R =
      ⋂ t : Set.Icc τ T, (fun φ : C(Set.Icc τ T, Wkp (volume : Measure ℝ) ⊤ 2 2) ↦ φ t) ⁻¹'
        {u : Wkp (volume : Measure ℝ) ⊤ 2 2 |
          ∃ u₃ : Wkp (volume : Measure ℝ) ⊤ 2 3, Wkp.lowerOrder 2 u₃ = u ∧ ‖u₃‖ ≤ R} := by
    ext φ; simp [wkp3BallInC0Wkp2]
  rw [heq]
  refine isClosed_iInter fun t ↦ (isClosed_wkp3_ball_in_wkp2 R).preimage ?_
  exact (LipschitzWith.of_dist_le_mul (K := 1) fun φ₁ φ₂ ↦ by
    simpa using ContinuousMap.dist_apply_le_dist (f := φ₁) (g := φ₂) t).continuous

/-- Completeness of `wkp3BallInC0Wkp2 τ T R` inside `C([τ, T], W^{2,2}(ℝ))`. -/
theorem isComplete_wkp3_ball_continuous (τ T R : ℝ) :
    IsComplete (wkp3BallInC0Wkp2 τ T R) := by
  have : CompleteSpace C(Set.Icc τ T, Wkp (volume : Measure ℝ) ⊤ 2 2) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc τ T)
      (Wkp (volume : Measure ℝ) ⊤ 2 2)).completeSpace
  exact (isClosed_wkp3_ball_continuous τ T R).isComplete

/-! ### 2. Abstract Unconditional Mild Fixed-Point & Uniqueness Framework (`γ ≥ 0`, `δ ∈ ℝ`) -/

section AbstractMild

variable {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 0 ≤ β) {γ : ℝ} (hγ : 0 ≤ γ) (δ : ℝ)
variable {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
variable {U : ℝ → ℝ → ℝ} {M_U M_U' M_U'' : ℝ} {gU : ℝ → ℝ}

/-- Mild Duhamel right-hand side on `W^{3,2}(ℝ)` for a curve `φ : ℝ → W^{2,2}(ℝ)` and a
pre-computed `W^{3,2}(ℝ)` forcing Duhamel term `W_F : ℝ → W^{3,2}(ℝ)`:
`T(φ)(t) = S(t - τ) φ_τ - ∫_τ^t S(t - s) R_α ∂_x N(φ(s), U(s)) ds + W_F(t)`. -/
@[expose] def pseudoParabolicMildRHS (hU : ∀ t, ContDiff ℝ 2 (U t))
    (hMU : ∀ t x, |U t x| ≤ M_U) (hMU' : ∀ t x, |deriv (U t) x| ≤ M_U')
    (hMU'' : ∀ t x, |deriv (deriv (U t)) x| ≤ M_U'')
    (hgU : MemLp gU 2 volume) (hU'_dom : ∀ t x, |deriv (U t) x| ≤ gU x)
    (τ : ℝ) (φ_τ : Wkp (volume : Measure ℝ) ⊤ 2 3)
    (W_F : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3)
    (φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2) (t : ℝ) :
    Wkp (volume : Measure ℝ) ⊤ 2 3 :=
  pseudoParabolicSemigroup1D α hα β hβ γ hγ δ 3 (t - τ) φ_τ -
    (∫ s in τ..t, pseudoParabolicSemigroup1D α hα β hβ γ hγ δ 3 (t - s)
      (helmholtzDerivResolvent1D α hα 2
        (nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
          (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (φ s)))) +
    W_F t

theorem pseudoParabolicMildRHS_def (hU : ∀ t, ContDiff ℝ 2 (U t))
    (hMU : ∀ t x, |U t x| ≤ M_U) (hMU' : ∀ t x, |deriv (U t) x| ≤ M_U')
    (hMU'' : ∀ t x, |deriv (deriv (U t)) x| ≤ M_U'')
    (hgU : MemLp gU 2 volume) (hU'_dom : ∀ t x, |deriv (U t) x| ≤ gU x)
    (τ : ℝ) (φ_τ : Wkp (volume : Measure ℝ) ⊤ 2 3)
    (W_F : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3)
    (φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2) (t : ℝ) :
    pseudoParabolicMildRHS hα hβ hγ δ hf hU hMU hMU' hMU'' hgU hU'_dom τ φ_τ W_F φ t =
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ 3 (t - τ) φ_τ -
        (∫ s in τ..t, pseudoParabolicSemigroup1D α hα β hβ γ hγ δ 3 (t - s)
          (helmholtzDerivResolvent1D α hα 2
            (nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
              (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (φ s)))) +
        W_F t :=
  rfl

@[simp]
theorem pseudoParabolicMildRHS_self (hU : ∀ t, ContDiff ℝ 2 (U t))
    (hMU : ∀ t x, |U t x| ≤ M_U) (hMU' : ∀ t x, |deriv (U t) x| ≤ M_U')
    (hMU'' : ∀ t x, |deriv (deriv (U t)) x| ≤ M_U'')
    (hgU : MemLp gU 2 volume) (hU'_dom : ∀ t x, |deriv (U t) x| ≤ gU x)
    (τ : ℝ) (φ_τ : Wkp (volume : Measure ℝ) ⊤ 2 3)
    (W_F : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3)
    (φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2) :
    pseudoParabolicMildRHS hα hβ hγ δ hf hU hMU hMU' hMU'' hgU hU'_dom τ φ_τ W_F φ τ =
      φ_τ + W_F τ := by
  rw [pseudoParabolicMildRHS_def]; simp

private lemma continuousOn_lowerOrder {k : ℕ} {S : Set ℝ}
    {φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)} (hφ : ContinuousOn φ S) :
    ContinuousOn (fun s ↦ Wkp.lowerOrder k (φ s)) S :=
  ((Wkp.lowerOrderL k).continuous.comp_continuousOn hφ).congr fun s _ ↦
    (Wkp.lowerOrderL_apply k (φ s)).symm

private lemma continuousOn_nemytskiiH2_comp {τ T : ℝ}
    (hU : ∀ t, ContDiff ℝ 2 (U t))
    (hMU : ∀ t x, |U t x| ≤ M_U) (hMU' : ∀ t x, |deriv (U t) x| ≤ M_U')
    (hMU'' : ∀ t x, |deriv (deriv (U t)) x| ≤ M_U'')
    (hgU : MemLp gU 2 volume) (hU'_dom : ∀ t x, |deriv (U t) x| ≤ gU x)
    (hU_cont : ∀ x, Continuous fun t ↦ U t x)
    (hU'_cont : ∀ x, Continuous fun t ↦ deriv (U t) x)
    (hU''_cont : ∀ x, Continuous fun t ↦ deriv (deriv (U t)) x)
    {φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hφ : ContinuousOn φ (Set.Icc τ T)) :
    ContinuousOn (fun s ↦
      nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
        (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (φ s)) (Set.Icc τ T) := by
  have hc := continuous_nemytskiiH2_uncurry (X := ℝ) hf hU hMU hMU' hMU'' hgU hU'_dom
    hU_cont hU'_cont hU''_cont
  exact hc.comp_continuousOn (continuousOn_id.prodMk hφ)

private lemma continuousOn_pseudoParabolicMildRHS {τ T : ℝ}
    (hU : ∀ t, ContDiff ℝ 2 (U t))
    (hMU : ∀ t x, |U t x| ≤ M_U) (hMU' : ∀ t x, |deriv (U t) x| ≤ M_U')
    (hMU'' : ∀ t x, |deriv (deriv (U t)) x| ≤ M_U'')
    (hgU : MemLp gU 2 volume) (hU'_dom : ∀ t x, |deriv (U t) x| ≤ gU x)
    (hU_cont : ∀ x, Continuous fun t ↦ U t x)
    (hU'_cont : ∀ x, Continuous fun t ↦ deriv (U t) x)
    (hU''_cont : ∀ x, Continuous fun t ↦ deriv (deriv (U t)) x)
    (φ_τ : Wkp (volume : Measure ℝ) ⊤ 2 3)
    {W_F : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3} (hWF : ContinuousOn W_F (Set.Icc τ T))
    {φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hφ : ContinuousOn φ (Set.Icc τ T)) :
    ContinuousOn (pseudoParabolicMildRHS hα hβ hγ δ hf hU hMU hMU' hMU'' hgU hU'_dom τ φ_τ W_F φ)
      (Set.Icc τ T) := by
  have h1 : ContinuousOn (fun t ↦ pseudoParabolicSemigroup1D α hα β hβ γ hγ δ 3 (t - τ) φ_τ)
      (Set.Icc τ T) :=
    ((continuous_pseudoParabolicSemigroup1D_apply α hα β hβ γ hγ δ 3 φ_τ).comp
      (continuous_id.sub continuous_const)).continuousOn
  have hN : ContinuousOn (fun s ↦
      helmholtzDerivResolvent1D α hα 2
        (nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
          (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (φ s))) (Set.Icc τ T) :=
    (helmholtzDerivResolvent1D α hα 2).continuous.comp_continuousOn
      (continuousOn_nemytskiiH2_comp hf hU hMU hMU' hMU'' hgU hU'_dom
        hU_cont hU'_cont hU''_cont hφ)
  have h2 := continuousOn_integral_pseudoParabolicSemigroup1D α hα β hβ γ hγ δ 3 hN
  exact (h1.sub h2).add hWF

private lemma lowerOrder_pseudoParabolicMildRHS_sub {τ T t : ℝ} (ht : t ∈ Set.Icc τ T)
    (hU : ∀ s, ContDiff ℝ 2 (U s))
    (hMU : ∀ s x, |U s x| ≤ M_U) (hMU' : ∀ s x, |deriv (U s) x| ≤ M_U')
    (hMU'' : ∀ s x, |deriv (deriv (U s)) x| ≤ M_U'')
    (hgU : MemLp gU 2 volume) (hU'_dom : ∀ s x, |deriv (U s) x| ≤ gU x)
    (hU_cont : ∀ x, Continuous fun s ↦ U s x)
    (hU'_cont : ∀ x, Continuous fun s ↦ deriv (U s) x)
    (hU''_cont : ∀ x, Continuous fun s ↦ deriv (deriv (U s)) x)
    (φ_τ : Wkp (volume : Measure ℝ) ⊤ 2 3)
    (W_F : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3)
    {φ₁ φ₂ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hφ₁ : ContinuousOn φ₁ (Set.Icc τ T)) (hφ₂ : ContinuousOn φ₂ (Set.Icc τ T)) :
    Wkp.lowerOrder 2
        (pseudoParabolicMildRHS hα hβ hγ δ hf hU hMU hMU' hMU'' hgU hU'_dom τ φ_τ W_F φ₁ t) -
      Wkp.lowerOrder 2
        (pseudoParabolicMildRHS hα hβ hγ δ hf hU hMU hMU' hMU'' hgU hU'_dom τ φ_τ W_F φ₂ t) =
      -(∫ s in τ..t, pseudoParabolicSemigroup1D α hα β hβ γ hγ δ 2 (t - s)
        (helmholtzDerivResolvent1D α hα 1
          (nemytskiiH1 hf ((hU s).of_le (by norm_num)) (hMU s) (hMU' s) (Wkp.lowerOrder 1 (φ₁ s)) -
            nemytskiiH1 hf ((hU s).of_le (by norm_num)) (hMU s) (hMU' s)
              (Wkp.lowerOrder 1 (φ₂ s))))) := by
  let I (φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2) : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3 :=
    fun s ↦ pseudoParabolicSemigroup1D α hα β hβ γ hγ δ 3 (t - s)
      (helmholtzDerivResolvent1D α hα 2
        (nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
          (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (φ s)))
  have hI_int (φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2) (hφ : ContinuousOn φ (Set.Icc τ T)) :
      IntervalIntegrable (I φ) volume τ t := by
    have hu : ContinuousOn (fun s ↦ helmholtzDerivResolvent1D α hα 2
        (nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
          (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (φ s))) (Set.Icc τ T) :=
      (helmholtzDerivResolvent1D α hα 2).continuous.comp_continuousOn
        (continuousOn_nemytskiiH2_comp hf hU hMU hMU' hMU'' hgU hU'_dom
          hU_cont hU'_cont hU''_cont hφ)
    have hcomp := (continuousOn_pseudoParabolicSemigroup1D_comp α hα β hβ γ hγ δ 3 hu).comp
      (f := fun s : ℝ ↦ (t, s)) (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs ↦ ⟨Set.mem_univ t, hs⟩)
    exact (hcomp.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hdiff :
      pseudoParabolicMildRHS hα hβ hγ δ hf hU hMU hMU' hMU'' hgU hU'_dom τ φ_τ W_F φ₁ t -
        pseudoParabolicMildRHS hα hβ hγ δ hf hU hMU hMU' hMU'' hgU hU'_dom τ φ_τ W_F φ₂ t =
      -(∫ s in τ..t, (I φ₁ s - I φ₂ s)) := by
    rw [pseudoParabolicMildRHS_def, pseudoParabolicMildRHS_def,
      intervalIntegral.integral_sub (hI_int φ₁ hφ₁) (hI_int φ₂ hφ₂)]
    abel
  rw [← Wkp.lowerOrderL_apply, ← Wkp.lowerOrderL_apply, ← map_sub, hdiff, map_neg,
    ← (Wkp.lowerOrderL 2).intervalIntegral_comp_comm ((hI_int φ₁ hφ₁).sub (hI_int φ₂ hφ₂))]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [Wkp.lowerOrderL_apply, ← Wkp.lowerOrderL_apply, map_sub, Wkp.lowerOrderL_apply,
    Wkp.lowerOrderL_apply]
  dsimp only [I]
  rw [lowerOrder_pseudoParabolicSemigroup1D, lowerOrder_pseudoParabolicSemigroup1D,
    lowerOrder_helmholtzDerivResolvent1D, lowerOrder_helmholtzDerivResolvent1D,
    lowerOrder_nemytskiiH2, lowerOrder_nemytskiiH2, ← map_sub, ← map_sub]

private lemma intervalIntegrable_nemytskiiH1_sub {τ T t : ℝ} (ht : t ∈ Set.Icc τ T)
    (hU : ∀ s, ContDiff ℝ 2 (U s))
    (hMU : ∀ s x, |U s x| ≤ M_U) (hMU' : ∀ s x, |deriv (U s) x| ≤ M_U')
    (hMU'' : ∀ s x, |deriv (deriv (U s)) x| ≤ M_U'')
    (hgU : MemLp gU 2 volume) (hU'_dom : ∀ s x, |deriv (U s) x| ≤ gU x)
    (hU_cont : ∀ x, Continuous fun s ↦ U s x)
    (hU'_cont : ∀ x, Continuous fun s ↦ deriv (U s) x)
    (hU''_cont : ∀ x, Continuous fun s ↦ deriv (deriv (U s)) x)
    {φ₁ φ₂ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hφ₁ : ContinuousOn φ₁ (Set.Icc τ T)) (hφ₂ : ContinuousOn φ₂ (Set.Icc τ T)) :
    IntervalIntegrable (fun s ↦
      ‖nemytskiiH1 hf ((hU s).of_le (by norm_num)) (hMU s) (hMU' s) (Wkp.lowerOrder 1 (φ₁ s)) -
        nemytskiiH1 hf ((hU s).of_le (by norm_num)) (hMU s) (hMU' s) (Wkp.lowerOrder 1 (φ₂ s))‖)
      volume τ t := by
  have hN1 := continuousOn_nemytskiiH2_comp hf hU hMU hMU' hMU'' hgU hU'_dom
    hU_cont hU'_cont hU''_cont hφ₁
  have hN2 := continuousOn_nemytskiiH2_comp hf hU hMU hMU' hMU'' hgU hU'_dom
    hU_cont hU'_cont hU''_cont hφ₂
  have hc := (((Wkp.lowerOrderL 1).continuous.comp_continuousOn hN1).sub
    ((Wkp.lowerOrderL 1).continuous.comp_continuousOn hN2)).norm
  have hcongr : ContinuousOn (fun s ↦
      ‖nemytskiiH1 hf ((hU s).of_le (by norm_num)) (hMU s) (hMU' s) (Wkp.lowerOrder 1 (φ₁ s)) -
        nemytskiiH1 hf ((hU s).of_le (by norm_num)) (hMU s) (hMU' s) (Wkp.lowerOrder 1 (φ₂ s))‖)
      (Set.Icc τ T) :=
    hc.congr fun s _ ↦ by
      simp only [Pi.sub_apply, Function.comp_apply]
      rw [Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply,
        lowerOrder_nemytskiiH2, lowerOrder_nemytskiiH2]
  exact (hcongr.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1

/-- **Uniqueness of continuous `W^{3,2}` (in fact `W^{2,2}`) mild solutions**:
any two curves `φ₁, φ₂ ∈ C⁰([τ, T]; W^{3,2}(ℝ))` solving the same mild Duhamel equation on
`[τ, T]` coincide on all of `[τ, T]`. -/
theorem pseudoParabolicMildUnique {τ T : ℝ}
    (hU : ∀ t, ContDiff ℝ 2 (U t))
    (hMU : ∀ t x, |U t x| ≤ M_U) (hMU' : ∀ t x, |deriv (U t) x| ≤ M_U')
    (hMU'' : ∀ t x, |deriv (deriv (U t)) x| ≤ M_U'')
    (hgU : MemLp gU 2 volume) (hU'_dom : ∀ t x, |deriv (U t) x| ≤ gU x)
    (hU_cont : ∀ x, Continuous fun t ↦ U t x)
    (hU'_cont : ∀ x, Continuous fun t ↦ deriv (U t) x)
    (hU''_cont : ∀ x, Continuous fun t ↦ deriv (deriv (U t)) x)
    (φ_τ : Wkp (volume : Measure ℝ) ⊤ 2 3)
    (W_F : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3)
    {φ₁ φ₂ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3}
    (hφ₁_cont : ContinuousOn φ₁ (Set.Icc τ T)) (hφ₂_cont : ContinuousOn φ₂ (Set.Icc τ T))
    (hφ₁_eq : ∀ t ∈ Set.Icc τ T,
      φ₁ t = pseudoParabolicMildRHS hα hβ hγ δ hf hU hMU hMU' hMU'' hgU hU'_dom τ φ_τ W_F
        (fun s ↦ Wkp.lowerOrder 2 (φ₁ s)) t)
    (hφ₂_eq : ∀ t ∈ Set.Icc τ T,
      φ₂ t = pseudoParabolicMildRHS hα hβ hγ δ hf hU hMU hMU' hMU'' hgU hU'_dom τ φ_τ W_F
        (fun s ↦ Wkp.lowerOrder 2 (φ₂ s)) t) :
    ∀ t ∈ Set.Icc τ T, φ₁ t = φ₂ t := by
  intro t₀ ht₀
  have hτT : τ ≤ T := ht₀.1.trans ht₀.2
  have h1_c2 : ContinuousOn (fun s ↦ Wkp.lowerOrder 2 (φ₁ s)) (Set.Icc τ T) :=
    continuousOn_lowerOrder hφ₁_cont
  have h2_c2 : ContinuousOn (fun s ↦ Wkp.lowerOrder 2 (φ₂ s)) (Set.Icc τ T) :=
    continuousOn_lowerOrder hφ₂_cont
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn h1_c2
  obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn h2_c2
  set R : ℝ := max (max B1 B2) 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hMU_nn : 0 ≤ M_U := (abs_nonneg _).trans (hMU 0 0)
  have hMU'_nn : 0 ≤ M_U' := (abs_nonneg _).trans (hMU' 0 0)
  have hf'1 : ContDiff ℝ 1 (deriv f) := (hf.of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'
    (n := 1)
  obtain ⟨K1, hK1_nn, hK1⟩ := exists_nonneg_bound_on_Icc hf'1.continuous (R + M_U)
  obtain ⟨K2, hK2_nn, hK2⟩ := exists_nonneg_bound_on_Icc (hf'1.continuous_deriv le_rfl) (R + M_U)
  set C1 : ℝ := max 1 α⁻¹ * Real.sqrt (((1 : ℕ) + 3 : ℝ) * 2 ^ (1 : ℕ))
  set L1 : ℝ := 2 * K1 + K2 * (R + M_U')
  set K : ℝ := C1 * L1
  have hC1_nn : 0 ≤ C1 := by positivity
  have hK_nn : 0 ≤ K := by positivity
  let E : ℝ → ℝ := fun t ↦ ‖Wkp.lowerOrder 2 (φ₁ t) - Wkp.lowerOrder 2 (φ₂ t)‖
  have hE_cont : ContinuousOn E (Set.Icc τ T) := (h1_c2.sub h2_c2).norm
  have hE_le_int : ∀ t ∈ Set.Icc τ T, E t ≤ ∫ s in τ..t, K * E s := by
    intro t ht
    have hlow_eq := lowerOrder_pseudoParabolicMildRHS_sub hα hβ hγ δ hf ht hU hMU hMU' hMU'' hgU
      hU'_dom hU_cont hU'_cont hU''_cont φ_τ W_F h1_c2 h2_c2
    rw [← hφ₁_eq t ht, ← hφ₂_eq t ht] at hlow_eq
    have hsub_int := intervalIntegrable_nemytskiiH1_sub hf ht hU hMU hMU' hMU'' hgU hU'_dom
      hU_cont hU'_cont hU''_cont h1_c2 h2_c2
    have hbd_E : E t ≤ C1 * ∫ s in τ..t, L1 * E s := by
      dsimp only [E]; rw [hlow_eq, norm_neg]
      refine (norm_integral_helmholtzDerivResolvent1D_le α hα β hβ γ hγ δ 1 ht.1 hsub_int).trans ?_
      refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht.1 hsub_int
        ((hE_cont.mono (Set.Icc_subset_Icc_right ht.2)).const_mul L1 |>.intervalIntegrable_of_Icc
          ht.1) fun s hs ↦ ?_) hC1_nn
      have hsIcc : s ∈ Set.Icc τ T := ⟨hs.1, hs.2.trans ht.2⟩
      have h1s : ‖Wkp.lowerOrder 1 (Wkp.lowerOrder 2 (φ₁ s))‖ ≤ R :=
        (Wkp.norm_lowerOrder_le 1 _).trans ((hB1 s hsIcc).trans
          ((le_max_left B1 B2).trans (le_max_left _ _)))
      have h2s : ‖Wkp.lowerOrder 1 (Wkp.lowerOrder 2 (φ₂ s))‖ ≤ R :=
        (Wkp.norm_lowerOrder_le 1 _).trans ((hB2 s hsIcc).trans
          ((le_max_right B1 B2).trans (le_max_left _ _)))
      refine (norm_nemytskiiH1_sub_le hf ((hU s).of_le (by norm_num)) (hMU s) (hMU' s)
        hK1 hK2 h1s h2s).trans ?_
      rw [show Wkp.lowerOrder 1 (Wkp.lowerOrder 2 (φ₁ s)) -
          Wkp.lowerOrder 1 (Wkp.lowerOrder 2 (φ₂ s)) =
          Wkp.lowerOrder 1 (Wkp.lowerOrder 2 (φ₁ s) - Wkp.lowerOrder 2 (φ₂ s)) by
        simp only [← Wkp.lowerOrderL_apply, map_sub]]
      exact mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le 1 _) (by positivity)
    calc E t ≤ C1 * ∫ s in τ..t, L1 * E s := hbd_E
      _ = ∫ s in τ..t, C1 * (L1 * E s) := (intervalIntegral.integral_const_mul C1 _).symm
      _ = ∫ s in τ..t, K * E s := intervalIntegral.integral_congr fun s _ ↦ by dsimp only [K]; ring
  have hE_zero : ∀ t ∈ Set.Icc τ T, E t = 0 := by
    intro t ht
    have hE_nonpos : E t ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      set δ₀ : ℝ := ε / ((K * (T - τ) + 1) * Real.exp (K * (T - τ)))
      have hδ₀ : 0 < δ₀ := by positivity
      have hEτ : E τ = 0 := by
        dsimp only [E]
        rw [hφ₁_eq τ ⟨le_rfl, hτT⟩, hφ₂_eq τ ⟨le_rfl, hτT⟩,
          pseudoParabolicMildRHS_self, pseudoParabolicMildRHS_self, sub_self, norm_zero]
      have hgr := energy_gronwall_le hτT (E := fun s ↦ E s / δ₀) (D := fun _ ↦ 0) (g := fun _ ↦ K)
        (C₁ := 0) (hE_cont.div_const δ₀) (fun _ _ ↦ le_rfl) (fun _ _ ↦ hK_nn)
        (intervalIntegrable_const) (fun r hr ↦ by
          simp only [intervalIntegral.integral_zero, add_zero]
          have hEr : E r / δ₀ ≤ ∫ s in τ..r, K * (E s / δ₀) := by
            rw [div_le_iff₀ hδ₀]
            have hsc : (∫ s in τ..r, K * (E s / δ₀)) * δ₀ = ∫ s in τ..r, K * E s := by
              rw [← intervalIntegral.integral_mul_const]
              exact intervalIntegral.integral_congr fun s _ ↦ by field_simp [hδ₀.ne']
            rw [hsc]; exact hE_le_int r hr
          have hmono : ∫ s in τ..r, K * (E s / δ₀) ≤ ∫ s in τ..r, K * (1 + E s / δ₀) :=
            intervalIntegral.integral_mono_on hr.1
              (((hE_cont.div_const δ₀).mono (Set.Icc_subset_Icc_right hr.2)).const_mul K
                |>.intervalIntegrable_of_Icc hr.1)
              (((continuousOn_const.add ((hE_cont.div_const δ₀).mono
                (Set.Icc_subset_Icc_right hr.2))).const_mul K).intervalIntegrable_of_Icc hr.1)
              fun s _ ↦ by nlinarith
          rw [hEτ, zero_div, zero_add]; exact hEr.trans hmono) ht
      simp only [intervalIntegral.integral_zero, add_zero, intervalIntegral.integral_const,
        smul_eq_mul] at hgr
      rw [hEτ, zero_div, zero_add, div_le_iff₀ hδ₀] at hgr
      have ht_le : (t - τ) * K ≤ K * (T - τ) := by nlinarith [ht.2]
      calc E t ≤ (t - τ) * K * Real.exp ((t - τ) * K) * δ₀ := hgr
        _ ≤ (K * (T - τ) + 1) * Real.exp (K * (T - τ)) * δ₀ := by
            have h1 : (t - τ) * K ≤ K * (T - τ) + 1 := by linarith
            have h2 : Real.exp ((t - τ) * K) ≤ Real.exp (K * (T - τ)) := Real.exp_le_exp.mpr ht_le
            have h3 : (t - τ) * K * Real.exp ((t - τ) * K) ≤
                (K * (T - τ) + 1) * Real.exp (K * (T - τ)) :=
              mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
            exact mul_le_mul_of_nonneg_right h3 hδ₀.le
        _ = ε := by dsimp only [δ₀]; field_simp [(by positivity :
            (K * (T - τ) + 1) * Real.exp (K * (T - τ)) ≠ 0)]
    exact le_antisymm hE_nonpos (norm_nonneg _)
  have hlow_eq_all : ∀ s ∈ Set.Icc τ T, Wkp.lowerOrder 2 (φ₁ s) = Wkp.lowerOrder 2 (φ₂ s) :=
    fun s hs ↦ sub_eq_zero.mp (norm_eq_zero.mp (hE_zero s hs))
  exact wkpValue1D_injective 3 (by
    rw [← wkpValue1D_lowerOrder 2 (φ₁ t₀), ← wkpValue1D_lowerOrder 2 (φ₂ t₀), hlow_eq_all t₀ ht₀])

/-- **Abstract unconditional local well-posedness in `C⁰([τ, τ + t₀]; W^{3,2}(ℝ))`** for general
`α > 0`, `β ≥ 0`, `γ ≥ 0`, `δ ∈ ℝ`, `f ∈ C²(ℝ)`, parameterized by a forcing Duhamel family
`W_F(τ, t) ∈ W^{3,2}(ℝ)` satisfying a uniform `τ`-independent growth bound
`‖W_F(τ, t)‖_{W^{3,2}} ≤ C_F * √(t - τ)` on `[τ, τ + 1]`.

Produces a lifespan `t₀ ∈ (0, 1]` independent of `τ ≥ 0` such that for every `τ ≥ 0` and every
`φ_τ ∈ W^{3,2}(ℝ)` with `‖φ_τ‖ ≤ M`, the mild equation has a unique solution
`φ ∈ C⁰([τ, τ + t₀]; W^{3,2}(ℝ))`, with `sup_{t ∈ [τ, τ + t₀]} ‖φ t‖ ≤ 2 M`. -/
theorem existsUnique_pseudoParabolicMild
    (hU : ∀ t, ContDiff ℝ 2 (U t))
    (hMU : ∀ t x, |U t x| ≤ M_U) (hMU' : ∀ t x, |deriv (U t) x| ≤ M_U')
    (hMU'' : ∀ t x, |deriv (deriv (U t)) x| ≤ M_U'')
    (hgU : MemLp gU 2 volume) (hU'_dom : ∀ t x, |deriv (U t) x| ≤ gU x)
    (hU_cont : ∀ x, Continuous fun t ↦ U t x)
    (hU'_cont : ∀ x, Continuous fun t ↦ deriv (U t) x)
    (hU''_cont : ∀ x, Continuous fun t ↦ deriv (deriv (U t)) x)
    (W_F : ℝ → ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3) {C_F : ℝ} (hCF : 0 ≤ C_F)
    (hWF_cont : ∀ τ ≥ 0, ContinuousOn (W_F τ) (Set.Icc τ (τ + 1)))
    (hWF_bd : ∀ τ ≥ 0, ∀ t ∈ Set.Icc τ (τ + 1), ‖W_F τ t‖ ≤ C_F * Real.sqrt (t - τ))
    {M : ℝ} (hM : 0 < M) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
      ∀ (τ : ℝ), 0 ≤ τ →
      ∀ (φ_τ : Wkp (volume : Measure ℝ) ⊤ 2 3), ‖φ_τ‖ ≤ M →
      ∃ φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3,
        ContinuousOn φ (Set.Icc τ (τ + t₀)) ∧
        (∀ t ∈ Set.Icc τ (τ + t₀), ‖φ t‖ ≤ 2 * M) ∧
        (∀ t ∈ Set.Icc τ (τ + t₀),
          φ t = pseudoParabolicMildRHS hα hβ hγ δ hf hU hMU hMU' hMU'' hgU hU'_dom τ φ_τ (W_F τ)
            (fun s ↦ Wkp.lowerOrder 2 (φ s)) t) ∧
        (∀ ψ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3,
          ContinuousOn ψ (Set.Icc τ (τ + t₀)) →
          (∀ t ∈ Set.Icc τ (τ + t₀),
            ψ t = pseudoParabolicMildRHS hα hβ hγ δ hf hU hMU hMU' hMU'' hgU hU'_dom τ φ_τ
              (W_F τ) (fun s ↦ Wkp.lowerOrder 2 (ψ s)) t) →
          ∀ t ∈ Set.Icc τ (τ + t₀), ψ t = φ t) := by
  have hMU_nn : 0 ≤ M_U := (abs_nonneg _).trans (hMU 0 0)
  have hMU'_nn : 0 ≤ M_U' := (abs_nonneg _).trans (hMU' 0 0)
  have hMU''_nn : 0 ≤ M_U'' := (abs_nonneg _).trans (hMU'' 0 0)
  have hf'1 : ContDiff ℝ 1 (deriv f) := (hf.of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'
    (n := 1)
  obtain ⟨K1, hK1_nn, hK1⟩ := exists_nonneg_bound_on_Icc hf'1.continuous (2 * M + M_U)
  obtain ⟨K2, hK2_nn, hK2⟩ :=
    exists_nonneg_bound_on_Icc (hf'1.continuous_deriv le_rfl) (2 * M + M_U)
  set C_R2 : ℝ := max 1 α⁻¹ * Real.sqrt (((2 : ℕ) + 3 : ℝ) * 2 ^ (2 : ℕ))
  set C_R1 : ℝ := max 1 α⁻¹ * Real.sqrt (((1 : ℕ) + 3 : ℝ) * 2 ^ (1 : ℕ))
  set C_N2 : ℝ :=
    (3 * K1 + K2 * (2 * (2 * M) + 3 * M_U' + M_U'')) * (2 * M) +
      2 * K2 * M_U' * ‖hgU.toLp gU‖
  set L1 : ℝ := 2 * K1 + K2 * (2 * M + M_U')
  set A_self : ℝ := C_R2 * C_N2 + C_F + 1
  set A_lip : ℝ := C_R1 * L1 + 1
  have hCR2_nn : 0 ≤ C_R2 := by positivity
  have hCR1_nn : 0 ≤ C_R1 := by positivity
  have hCN2_nn : 0 ≤ C_N2 := by positivity
  have hL1_nn : 0 ≤ L1 := by positivity
  have hAself_pos : 0 < A_self := by positivity
  have hAlip_pos : 0 < A_lip := by positivity
  set t₀ : ℝ := min 1 (min ((M / A_self) ^ 2) (1 / (2 * A_lip)))
  have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have ht₀_le1 : t₀ ≤ 1 := min_le_left _ _
  have ht₀_self : Real.sqrt t₀ ≤ M / A_self := by
    have h1 : t₀ ≤ (M / A_self) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
    calc Real.sqrt t₀ ≤ Real.sqrt ((M / A_self) ^ 2) := Real.sqrt_le_sqrt h1
      _ = M / A_self := Real.sqrt_sq (by positivity)
  have ht₀_le_sqrt : t₀ ≤ Real.sqrt t₀ := by
    calc t₀ = Real.sqrt t₀ * Real.sqrt t₀ := (Real.mul_self_sqrt ht₀_pos.le).symm
      _ ≤ Real.sqrt t₀ * 1 := mul_le_mul_of_nonneg_left
          (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht₀_le1) (Real.sqrt_nonneg _)
      _ = Real.sqrt t₀ := mul_one _
  have ht₀_lip : t₀ * (C_R1 * L1) ≤ 1 / 2 := by
    have h1 : t₀ ≤ 1 / (2 * A_lip) := (min_le_right _ _).trans (min_le_right _ _)
    calc t₀ * (C_R1 * L1) ≤ t₀ * A_lip :=
          mul_le_mul_of_nonneg_left (by dsimp only [A_lip]; linarith) ht₀_pos.le
      _ ≤ (1 / (2 * A_lip)) * A_lip := mul_le_mul_of_nonneg_right h1 hAlip_pos.le
      _ = 1 / 2 := by field_simp [hAlip_pos.ne']
  refine ⟨t₀, ht₀_pos, ht₀_le1, fun τ hτ φ_τ hφ_τ ↦ ?_⟩
  let I : Set ℝ := Set.Icc τ (τ + t₀)
  have hI_sub : I ⊆ Set.Icc τ (τ + 1) := Set.Icc_subset_Icc_right (by linarith)
  have hWF_cI : ContinuousOn (W_F τ) I := (hWF_cont τ hτ).mono hI_sub
  let clamp : ℝ → I := fun t ↦
    ⟨max τ (min t (τ + t₀)),
      ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
  have hclamp_eq (t : ℝ) (ht : t ∈ I) : (clamp t : ℝ) = t := by
    dsimp only [clamp]; rw [min_eq_left ht.2, max_eq_right ht.1]
  let ext2 (φ : C(I, Wkp (volume : Measure ℝ) ⊤ 2 2)) : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2 :=
    fun t ↦ φ (clamp t)
  have hext2_cont (φ : C(I, Wkp (volume : Measure ℝ) ⊤ 2 2)) : ContinuousOn (ext2 φ) I :=
    (φ.continuous.comp hclamp_cont).continuousOn
  have hext2_apply (φ : C(I, Wkp (volume : Measure ℝ) ⊤ 2 2)) (t : I) :
      ext2 φ t = φ t := by
    dsimp only [ext2]; congr 1; exact Subtype.ext (hclamp_eq t.1 t.2)
  let T₃ (φ : C(I, Wkp (volume : Measure ℝ) ⊤ 2 2)) (t : ℝ) :
      Wkp (volume : Measure ℝ) ⊤ 2 3 :=
    pseudoParabolicMildRHS hα hβ hγ δ hf hU hMU hMU' hMU'' hgU hU'_dom τ φ_τ (W_F τ) (ext2 φ) t
  have hT₃_cont (φ : C(I, Wkp (volume : Measure ℝ) ⊤ 2 2)) : ContinuousOn (T₃ φ) I :=
    continuousOn_pseudoParabolicMildRHS hα hβ hγ δ hf hU hMU hMU' hMU'' hgU hU'_dom
      hU_cont hU'_cont hU''_cont φ_τ hWF_cI (hext2_cont φ)
  let T : C(I, Wkp (volume : Measure ℝ) ⊤ 2 2) → C(I, Wkp (volume : Measure ℝ) ⊤ 2 2) :=
    fun φ ↦ ⟨fun t ↦ Wkp.lowerOrder 2 (T₃ φ t.1),
      (continuousOn_lowerOrder (hT₃_cont φ)).comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have hT₃_bound (φ : C(I, Wkp (volume : Measure ℝ) ⊤ 2 2))
      (hφ : φ ∈ wkp3BallInC0Wkp2 τ (τ + t₀) (2 * M)) (t : I) :
      ‖T₃ φ t.1‖ ≤ 2 * M := by
    have hφ_bd (s : ℝ) (hs : s ∈ I) : ‖ext2 φ s‖ ≤ 2 * M := by
      obtain ⟨u₃, hu₃_eq, hu₃_le⟩ := hφ ⟨s, hs⟩
      rw [hext2_apply φ ⟨s, hs⟩, ← hu₃_eq]
      exact (Wkp.norm_lowerOrder_le 2 u₃).trans hu₃_le
    have h1 : ‖pseudoParabolicSemigroup1D α hα β hβ γ hγ δ 3 (t.1 - τ) φ_τ‖ ≤ M :=
      (norm_pseudoParabolicSemigroup1D_le α hα β hβ γ hγ δ 3 (t.1 - τ) φ_τ).trans hφ_τ
    have hN_cont := continuousOn_nemytskiiH2_comp hf hU hMU hMU' hMU'' hgU hU'_dom
      hU_cont hU'_cont hU''_cont (hext2_cont φ)
    have hN_int : IntervalIntegrable (fun s ↦ ‖nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
        (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (ext2 φ s)‖) volume τ t.1 :=
      (hN_cont.norm.mono (Set.Icc_subset_Icc_right t.2.2)).intervalIntegrable_of_Icc t.2.1
    have h2 : ‖∫ s in τ..t.1, pseudoParabolicSemigroup1D α hα β hβ γ hγ δ 3 (t.1 - s)
        (helmholtzDerivResolvent1D α hα 2 (nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
          (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (ext2 φ s)))‖ ≤ C_R2 * C_N2 * t₀ := by
      refine (norm_integral_helmholtzDerivResolvent1D_le α hα β hβ γ hγ δ 2 t.2.1 hN_int).trans ?_
      have hmono : ∫ s in τ..t.1, ‖nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
            (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (ext2 φ s)‖ ≤
          ∫ _s in τ..t.1, C_N2 := by
        refine intervalIntegral.integral_mono_on t.2.1 hN_int intervalIntegrable_const fun s hs ↦ ?_
        have hsI : s ∈ I := ⟨hs.1, hs.2.trans t.2.2⟩
        have hns := norm_nemytskiiH2_le hf (hU s) (hMU s) (hMU' s) (hMU'' s)
          (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) hK1 hK2 (hφ_bd s hsI)
        have hdom_u := norm_toLp_le_of_dom (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) hgU
          (hU'_dom s)
        refine hns.trans (add_le_add
          (mul_le_mul_of_nonneg_left (hφ_bd s hsI) (by positivity))
          (mul_le_mul_of_nonneg_left hdom_u (by positivity)))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      calc C_R2 * ∫ s in τ..t.1, ‖nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
              (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (ext2 φ s)‖
          ≤ C_R2 * ((t.1 - τ) * C_N2) := mul_le_mul_of_nonneg_left hmono hCR2_nn
        _ ≤ C_R2 * (t₀ * C_N2) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith [t.2.2]) hCN2_nn) hCR2_nn
        _ = C_R2 * C_N2 * t₀ := by ring
    have h3 : ‖W_F τ t.1‖ ≤ C_F * Real.sqrt t₀ :=
      (hWF_bd τ hτ t.1 (hI_sub t.2)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [t.2.2])) hCF)
    have htri : ‖T₃ φ t.1‖ ≤
        ‖pseudoParabolicSemigroup1D α hα β hβ γ hγ δ 3 (t.1 - τ) φ_τ‖ +
          ‖∫ s in τ..t.1, pseudoParabolicSemigroup1D α hα β hβ γ hγ δ 3 (t.1 - s)
            (helmholtzDerivResolvent1D α hα 2 (nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
              (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (ext2 φ s)))‖ +
          ‖W_F τ t.1‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hsum : C_R2 * C_N2 * t₀ + C_F * Real.sqrt t₀ ≤ M := by
      have hA : (C_R2 * C_N2 + C_F) * Real.sqrt t₀ ≤ A_self * Real.sqrt t₀ :=
        mul_le_mul_of_nonneg_right (by dsimp only [A_self]; linarith) (Real.sqrt_nonneg _)
      have hB : A_self * Real.sqrt t₀ ≤ M := by
        calc A_self * Real.sqrt t₀ ≤ A_self * (M / A_self) :=
              mul_le_mul_of_nonneg_left ht₀_self hAself_pos.le
          _ = M := mul_div_cancel₀ M hAself_pos.ne'
      have hC : C_R2 * C_N2 * t₀ ≤ C_R2 * C_N2 * Real.sqrt t₀ :=
        mul_le_mul_of_nonneg_left ht₀_le_sqrt (by positivity)
      linarith
    linarith
  have hMapsTo : Set.MapsTo T (wkp3BallInC0Wkp2 τ (τ + t₀) (2 * M))
      (wkp3BallInC0Wkp2 τ (τ + t₀) (2 * M)) :=
    fun φ hφ t ↦ ⟨T₃ φ t.1, rfl, hT₃_bound φ hφ t⟩
  have hContr : ContractingWith (1 / 2 : ℝ≥0)
      (hMapsTo.restrict T (wkp3BallInC0Wkp2 τ (τ + t₀) (2 * M))
        (wkp3BallInC0Wkp2 τ (τ + t₀) (2 * M))) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun φ₁ φ₂ ↦ ?_⟩
    change dist (T φ₁.1) (T φ₂.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist φ₁.1 φ₂.1
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    rw [dist_eq_norm]
    have hlow_sub := lowerOrder_pseudoParabolicMildRHS_sub hα hβ hγ δ hf t.2 hU hMU hMU' hMU'' hgU
      hU'_dom hU_cont hU'_cont hU''_cont φ_τ (W_F τ) (hext2_cont φ₁.1) (hext2_cont φ₂.1)
    change ‖Wkp.lowerOrder 2 (T₃ φ₁.1 t.1) - Wkp.lowerOrder 2 (T₃ φ₂.1 t.1)‖ ≤ _
    rw [hlow_sub, norm_neg]
    have hsub_int := intervalIntegrable_nemytskiiH1_sub hf t.2 hU hMU hMU' hMU'' hgU hU'_dom
      hU_cont hU'_cont hU''_cont (hext2_cont φ₁.1) (hext2_cont φ₂.1)
    refine (norm_integral_helmholtzDerivResolvent1D_le α hα β hβ γ hγ δ 1 t.2.1 hsub_int).trans ?_
    have hmono : ∫ s in τ..t.1, ‖nemytskiiH1 hf ((hU s).of_le (by norm_num)) (hMU s) (hMU' s)
            (Wkp.lowerOrder 1 (ext2 φ₁.1 s)) -
          nemytskiiH1 hf ((hU s).of_le (by norm_num)) (hMU s) (hMU' s)
            (Wkp.lowerOrder 1 (ext2 φ₂.1 s))‖ ≤
        ∫ _s in τ..t.1, L1 * dist φ₁.1 φ₂.1 := by
      refine intervalIntegral.integral_mono_on t.2.1 hsub_int intervalIntegrable_const fun s hs ↦ ?_
      have hsI : s ∈ I := ⟨hs.1, hs.2.trans t.2.2⟩
      obtain ⟨u₁, hu₁_eq, hu₁_le⟩ := φ₁.2 ⟨s, hsI⟩
      obtain ⟨u₂, hu₂_eq, hu₂_le⟩ := φ₂.2 ⟨s, hsI⟩
      have h1s : ‖Wkp.lowerOrder 1 (ext2 φ₁.1 s)‖ ≤ 2 * M := by
        rw [hext2_apply φ₁.1 ⟨s, hsI⟩, ← hu₁_eq]
        exact (Wkp.norm_lowerOrder_le 1 _).trans ((Wkp.norm_lowerOrder_le 2 _).trans hu₁_le)
      have h2s : ‖Wkp.lowerOrder 1 (ext2 φ₂.1 s)‖ ≤ 2 * M := by
        rw [hext2_apply φ₂.1 ⟨s, hsI⟩, ← hu₂_eq]
        exact (Wkp.norm_lowerOrder_le 1 _).trans ((Wkp.norm_lowerOrder_le 2 _).trans hu₂_le)
      refine (norm_nemytskiiH1_sub_le hf ((hU s).of_le (by norm_num)) (hMU s) (hMU' s)
        hK1 hK2 h1s h2s).trans ?_
      rw [show Wkp.lowerOrder 1 (ext2 φ₁.1 s) - Wkp.lowerOrder 1 (ext2 φ₂.1 s) =
          Wkp.lowerOrder 1 (ext2 φ₁.1 s - ext2 φ₂.1 s) by
        simp only [← Wkp.lowerOrderL_apply, map_sub],
        hext2_apply φ₁.1 ⟨s, hsI⟩, hext2_apply φ₂.1 ⟨s, hsI⟩]
      have hdist_s : ‖φ₁.1 ⟨s, hsI⟩ - φ₂.1 ⟨s, hsI⟩‖ ≤ dist φ₁.1 φ₂.1 := by
        simpa only [dist_eq_norm] using ContinuousMap.dist_apply_le_dist
          (f := φ₁.1) (g := φ₂.1) ⟨s, hsI⟩
      exact mul_le_mul_of_nonneg_left ((Wkp.norm_lowerOrder_le 1 _).trans hdist_s) hL1_nn
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    calc C_R1 * ∫ s in τ..t.1, ‖nemytskiiH1 hf ((hU s).of_le (by norm_num)) (hMU s) (hMU' s)
            (Wkp.lowerOrder 1 (ext2 φ₁.1 s)) -
          nemytskiiH1 hf ((hU s).of_le (by norm_num)) (hMU s) (hMU' s)
            (Wkp.lowerOrder 1 (ext2 φ₂.1 s))‖
        ≤ C_R1 * ((t.1 - τ) * (L1 * dist φ₁.1 φ₂.1)) := mul_le_mul_of_nonneg_left hmono hCR1_nn
      _ ≤ (t₀ * (C_R1 * L1)) * dist φ₁.1 φ₂.1 := by
          have ht1 : t.1 - τ ≤ t₀ := by linarith [t.2.2]
          have : C_R1 * ((t.1 - τ) * (L1 * dist φ₁.1 φ₂.1)) =
              (t.1 - τ) * (C_R1 * L1) * dist φ₁.1 φ₂.1 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ht1 (by positivity)) dist_nonneg
      _ ≤ (1 / 2 : ℝ) * dist φ₁.1 φ₂.1 := mul_le_mul_of_nonneg_right ht₀_lip dist_nonneg
      _ = ((1 / 2 : ℝ≥0) : ℝ) * dist φ₁.1 φ₂.1 := by norm_num
  obtain ⟨φ_bar, hφ_bar_mem, hφ_bar_fix, _, _⟩ :=
    hContr.exists_fixedPoint' (isComplete_wkp3_ball_continuous τ (τ + t₀) (2 * M)) hMapsTo
      (zero_mem_wkp3BallInC0Wkp2 (by linarith)) (edist_ne_top _ _)
  let φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3 := T₃ φ_bar
  have hφ_low : ∀ s ∈ I, Wkp.lowerOrder 2 (φ s) = ext2 φ_bar s := fun s hs ↦ by
    have hfix_s : T φ_bar ⟨s, hs⟩ = φ_bar ⟨s, hs⟩ :=
      ContinuousMap.congr_fun hφ_bar_fix ⟨s, hs⟩
    rw [hext2_apply φ_bar ⟨s, hs⟩]
    exact hfix_s
  refine ⟨φ, hT₃_cont φ_bar, fun t ht ↦ hT₃_bound φ_bar hφ_bar_mem ⟨t, ht⟩, fun t ht ↦ ?_,
    fun ψ hψ_cont hψ_eq t ht ↦ ?_⟩
  · have hcongr_int :
        (∫ s in τ..t, pseudoParabolicSemigroup1D α hα β hβ γ hγ δ 3 (t - s)
            (helmholtzDerivResolvent1D α hα 2 (nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
              (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (ext2 φ_bar s)))) =
          ∫ s in τ..t, pseudoParabolicSemigroup1D α hα β hβ γ hγ δ 3 (t - s)
            (helmholtzDerivResolvent1D α hα 2 (nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
              (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (Wkp.lowerOrder 2 (φ s)))) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs
      rw [hφ_low s ⟨hs.1, hs.2.trans ht.2⟩]
    dsimp only [φ, T₃]
    rw [pseudoParabolicMildRHS_def, pseudoParabolicMildRHS_def, hcongr_int]
  · refine pseudoParabolicMildUnique hα hβ hγ δ hf hU hMU hMU' hMU'' hgU hU'_dom
      hU_cont hU'_cont hU''_cont φ_τ (W_F τ) hψ_cont (hT₃_cont φ_bar) hψ_eq (fun r hr ↦ ?_) t ht
    have hcongr_int :
        (∫ s in τ..r, pseudoParabolicSemigroup1D α hα β hβ γ hγ δ 3 (r - s)
            (helmholtzDerivResolvent1D α hα 2 (nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
              (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (ext2 φ_bar s)))) =
          ∫ s in τ..r, pseudoParabolicSemigroup1D α hα β hβ γ hγ δ 3 (r - s)
            (helmholtzDerivResolvent1D α hα 2 (nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
              (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (Wkp.lowerOrder 2 (φ s)))) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hr.1] at hs
      rw [hφ_low s ⟨hs.1, hs.2.trans hr.2⟩]
    dsimp only [φ, T₃]
    rw [pseudoParabolicMildRHS_def, pseudoParabolicMildRHS_def, hcongr_int]

end AbstractMild

/-! ### 3. Time Differentiation and Unconditional `γ = δ = 0` Local Well-Posedness -/

section ZeroDispStrong

variable {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 0 ≤ β)

private lemma pseudoParabolicSemigroup1D_zero_disp_sub_eq_integral (k : ℕ) {a b : ℝ} (hab : a ≤ b)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    pseudoParabolicSemigroup1D α hα β hβ 0 le_rfl 0 k (b - a) u - u =
      ∫ r in a..b, pseudoParabolicGenerator0 α hα β k
        (pseudoParabolicSemigroup1D α hα β hβ 0 le_rfl 0 k (r - a) u) := by
  let g : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k :=
    fun r ↦ pseudoParabolicSemigroup1D α hα β hβ 0 le_rfl 0 k (r - a) u
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    ((continuous_pseudoParabolicSemigroup1D_apply α hα β hβ 0 le_rfl 0 k u).comp
      (continuous_id.sub continuous_const)).continuousOn
  have hg_deriv : ∀ r ∈ Set.Ioo a b, HasDerivAt g (pseudoParabolicGenerator0 α hα β k (g r)) r := by
    intro r hr
    have h1 := hasDerivAt_pseudoParabolicSemigroup1D_zero_disp α hα β hβ k u (sub_pos.mpr hr.1)
    simpa [g] using h1.comp_sub_const r a
  have hg'_int : IntervalIntegrable (fun r ↦ pseudoParabolicGenerator0 α hα β k (g r)) volume a b :=
    ((pseudoParabolicGenerator0 α hα β k).continuous.comp_continuousOn hg_cont
      ).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hg_cont hg_deriv hg'_int
  simpa [g] using hftc.symm

/-- **Time-integration (FTC) of the `γ = δ = 0` Duhamel integral**:
for `v ∈ C⁰([τ, T]; W^{k,2}(ℝ))` and `W(t) = ∫_τ^t S(t - s) v(s) ds`, for every `t ∈ [τ, T]`,
`W(t) = ∫_τ^t (A₀ W(r) + v(r)) dr` in `W^{k,2}(ℝ)`. -/
theorem integral_pseudoParabolicSemigroup1D_zero_disp_eq_integral_deriv (k : ℕ) {τ T : ℝ}
    {v : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k} (hv : ContinuousOn v (Set.Icc τ T))
    {t : ℝ} (ht : t ∈ Set.Icc τ T) :
    (∫ s in τ..t, pseudoParabolicSemigroup1D α hα β hβ 0 le_rfl 0 k (t - s) (v s)) =
      ∫ r in τ..t, (pseudoParabolicGenerator0 α hα β k
        (∫ s in τ..r, pseudoParabolicSemigroup1D α hα β hβ 0 le_rfl 0 k (r - s) (v s)) + v r) := by
  let S := pseudoParabolicSemigroup1D α hα β hβ 0 le_rfl 0 k
  let A₀ := pseudoParabolicGenerator0 α hα β k
  let W : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k := fun r ↦ ∫ s in τ..r, S (r - s) (v s)
  have hW_cont : ContinuousOn W (Set.Icc τ T) :=
    continuousOn_integral_pseudoParabolicSemigroup1D α hα β hβ 0 le_rfl 0 k hv
  have hAW_int : IntervalIntegrable (fun r ↦ A₀ (W r)) volume τ t :=
    ((A₀.continuous.comp_continuousOn hW_cont).mono
      (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hv_int : IntervalIntegrable v volume τ t :=
    (hv.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  rw [intervalIntegral.integral_add hAW_int hv_int]
  let μ : Measure ℝ := volume.restrict (Set.Ioc τ t)
  let Φ : ℝ × ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k := fun p ↦
    if p.2 ≤ p.1 then A₀ (S (p.1 - p.2) (v p.2)) else 0
  have hprod_eq : μ.prod μ = (volume.prod volume).restrict (Set.Ioc τ t ×ˢ Set.Ioc τ t) :=
    Measure.prod_restrict (μ := volume) (ν := volume) (Set.Ioc τ t) (Set.Ioc τ t)
  have hΦ_meas : AEStronglyMeasurable Φ (μ.prod μ) := by
    have hcont_on : ContinuousOn (fun p : ℝ × ℝ ↦ A₀ (S (p.1 - p.2) (v p.2)))
        (Set.Icc τ T ×ˢ Set.Icc τ T) :=
      (A₀.continuous.comp_continuousOn
        (continuousOn_pseudoParabolicSemigroup1D_comp α hα β hβ 0 le_rfl 0 k hv)).mono
        (Set.prod_mono_left (Set.subset_univ _))
    have hsm_base : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ A₀ (S (p.1 - p.2) (v p.2)))
        (μ.prod μ) := by
      have hsub : Set.Ioc τ t ×ˢ Set.Ioc τ t ⊆ Set.Icc τ T ×ˢ Set.Icc τ T :=
        Set.prod_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2))
          (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2))
      rw [hprod_eq]
      exact (hcont_on.mono hsub).aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le continuous_snd.measurable continuous_fst.measurable
    have heq_ind : Φ = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
        (fun p ↦ A₀ (S (p.1 - p.2) (v p.2))) := by
      ext p; simp [Φ, Set.indicator]
    rw [heq_ind]; exact hsm_base.indicator hset
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hΦ_int : Integrable Φ (μ.prod μ) := by
    have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    refine (integrable_const (‖A₀‖ * max B 0)).mono' hΦ_meas ?_
    rw [hprod_eq]
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ ?_
    dsimp only [Φ]; split_ifs
    · refine (A₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_pseudoParabolicSemigroup1D_le α hα β hβ 0 le_rfl 0 k _ _).trans
          ((hB p.2 ⟨hp.2.1.le, hp.2.2.trans ht.2⟩).trans (le_max_left _ _))) (norm_nonneg _))
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (le_max_right _ _)
  have hL : ∫ r in τ..t, A₀ (W r) = ∫ r, (∫ s, Φ (r, s) ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hS_int : IntervalIntegrable (fun s ↦ S (r - s) (v s)) volume τ r :=
      (((continuousOn_pseudoParabolicSemigroup1D_comp α hα β hβ 0 le_rfl 0 k hv).comp
        (f := fun s ↦ (r, s)) (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs ↦ ⟨Set.mem_univ r, hs⟩)).mono
        (Set.Icc_subset_Icc_right (hr.2.trans ht.2))).intervalIntegrable_of_Icc hr.1.le
    rw [← A₀.intervalIntegral_comp_comm hS_int, intervalIntegral.integral_of_le hr.1.le]
    have hset_eq : ∫ s in Set.Ioc τ r, A₀ (S (r - s) (v s)) =
        ∫ s in Set.Ioc τ t, (Set.Ioc τ r).indicator (fun s ↦ A₀ (S (r - s) (v s))) s := by
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr
        (Set.Ioc_subset_Ioc_right hr.2)]
    rw [hset_eq]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    dsimp only [Φ, Set.indicator]
    by_cases hsr : s ≤ r
    · simp [hsr, hs.1]
    · simp [hsr]
  have hR : ∫ s, (∫ r, Φ (r, s) ∂μ) ∂μ = ∫ s in τ..t, (S (t - s) (v s) - v s) := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hset_eq : ∫ r in Set.Ioc τ t, Φ (r, s) =
        ∫ r in Set.Ioc s t, A₀ (S (r - s) (v s)) := by
      have h1 : ∫ r in Set.Ioc s t, A₀ (S (r - s) (v s)) =
          ∫ r in Set.Ioc τ t, (Set.Ioc s t).indicator (fun r ↦ A₀ (S (r - s) (v s))) r := by
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr
          (Set.Ioc_subset_Ioc_left hs.1.le)]
      rw [h1]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [volume.ae_ne s] with r hrs hr
      dsimp only [Φ, Set.indicator]
      by_cases hsr : s ≤ r
      · have hlt : s < r := lt_of_le_of_ne hsr hrs.symm
        simp [hsr, hlt, hr.2]
      · have hnot : ¬(s < r ∧ r ≤ t) := fun h ↦ hsr h.1.le
        simp [hsr, hnot]
    rw [hset_eq, ← intervalIntegral.integral_of_le hs.2]
    exact (pseudoParabolicSemigroup1D_zero_disp_sub_eq_integral hα hβ k hs.2 (v s)).symm
  have hSt_int : IntervalIntegrable (fun s ↦ S (t - s) (v s)) volume τ t :=
    (((continuousOn_pseudoParabolicSemigroup1D_comp α hα β hβ 0 le_rfl 0 k hv).comp
      (f := fun s ↦ (t, s)) (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs ↦ ⟨Set.mem_univ t, hs⟩)).mono
      (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hswap := (hL.trans (integral_integral_swap hΦ_int)).trans hR
  rw [hswap, intervalIntegral.integral_sub hSt_int hv_int, sub_add_cancel]

/-- **Strong-solution regularity and PDE verification for `γ = δ = 0`**:
if `φ ∈ C⁰([τ, T]; W^{3,2}(ℝ))` solves the `γ = δ = 0` mild Duhamel equation with
`F ∈ C⁰([τ, T]; W^{1,2}(ℝ))`, then defining
`φ_t(t) = A₀ φ(t) - R_α ∂_x N(φ(t), U(t)) + R_α F(t) ∈ W^{3,2}(ℝ)`:
1. `φ_t ∈ C⁰([τ, T]; W^{3,2}(ℝ))`;
2. `φ(t) - φ(τ) = ∫_τ^t φ_t(s) ds` in `W^{3,2}(ℝ)` (hence also in `W^{2,2}(ℝ)` for
   `EnergyIdentities1D`);
3. `(1 - α ∂_x²) φ_t(t) - β ∂_x² φ(t) = -∂_x N(φ(t), U(t)) + F(t)` in `W^{1,2}(ℝ)` (and a.e. in
   `x ∈ ℝ`) for every `t ∈ [τ, T]`. -/
theorem pseudoParabolicZeroDispStrongSol_of_mild {τ T : ℝ}
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {U : ℝ → ℝ → ℝ} {M_U M_U' M_U'' : ℝ} {gU : ℝ → ℝ}
    (hU : ∀ t, ContDiff ℝ 2 (U t))
    (hMU : ∀ t x, |U t x| ≤ M_U) (hMU' : ∀ t x, |deriv (U t) x| ≤ M_U')
    (hMU'' : ∀ t x, |deriv (deriv (U t)) x| ≤ M_U'')
    (hgU : MemLp gU 2 volume) (hU'_dom : ∀ t x, |deriv (U t) x| ≤ gU x)
    (hU_cont : ∀ x, Continuous fun t ↦ U t x)
    (hU'_cont : ∀ x, Continuous fun t ↦ deriv (U t) x)
    (hU''_cont : ∀ x, Continuous fun t ↦ deriv (deriv (U t)) x)
    (φ_τ : Wkp (volume : Measure ℝ) ⊤ 2 3)
    {F : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 1} (hF : ContinuousOn F (Set.Icc τ T))
    {φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3} (hφ : ContinuousOn φ (Set.Icc τ T))
    (hmild : ∀ t ∈ Set.Icc τ T,
      φ t = pseudoParabolicMildRHS hα hβ le_rfl 0 hf hU hMU hMU' hMU'' hgU hU'_dom τ φ_τ
        (fun r ↦ pseudoParabolicDuhamel1D α hα β hβ 0 le_rfl 0 1 τ r F)
        (fun s ↦ Wkp.lowerOrder 2 (φ s)) t) :
    let φ_t : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3 := fun t ↦
      pseudoParabolicGenerator0 α hα β 3 (φ t) -
        helmholtzDerivResolvent1D α hα 2
          (nemytskiiH2 hf (hU t) (hMU t) (hMU' t) (hMU'' t)
            (memLp_deriv_of_dom (hU t) hgU (hU'_dom t)) (Wkp.lowerOrder 2 (φ t))) +
        helmholtzResolvent1D α hα 1 (F t)
    ContinuousOn φ_t (Set.Icc τ T) ∧
      (∀ t ∈ Set.Icc τ T, φ t - φ τ = ∫ s in τ..t, φ_t s) ∧
      (∀ t ∈ Set.Icc τ T,
        wkpLowerOrder1D 2 3 (by omega) (φ t) - wkpLowerOrder1D 2 3 (by omega) (φ τ) =
          ∫ s in τ..t, wkpLowerOrder1D 2 3 (by omega) (φ_t s)) ∧
      (∀ t ∈ Set.Icc τ T,
        helmholtzOp1D α 1 (φ_t t) -
            β • wkpDeriv1D 1 (wkpDeriv1D 2 (φ t)) =
          -(wkpDeriv1D 1 (nemytskiiH2 hf (hU t) (hMU t) (hMU' t) (hMU'' t)
              (memLp_deriv_of_dom (hU t) hgU (hU'_dom t)) (Wkp.lowerOrder 2 (φ t)))) +
            F t) ∧
      (∀ t ∈ Set.Icc τ T,
        (fun x : ℝ ↦
          wkpValue1D 2 (wkpLowerOrder1D 2 3 (by omega) (φ_t t)) x -
            α * wkpIterDeriv1D 2 2 le_rfl (wkpLowerOrder1D 2 3 (by omega) (φ_t t)) x -
            β * wkpIterDeriv1D 2 3 (by omega) (φ t) x) =ᵐ[volume]
          wkpValue1D 1
            (-(wkpDeriv1D 1 (nemytskiiH2 hf (hU t) (hMU t) (hMU' t) (hMU'' t)
                (memLp_deriv_of_dom (hU t) hgU (hU'_dom t)) (Wkp.lowerOrder 2 (φ t)))) +
              F t)) := by
  intro φ_t
  have hφ2 : ContinuousOn (fun s ↦ Wkp.lowerOrder 2 (φ s)) (Set.Icc τ T) :=
    continuousOn_lowerOrder hφ
  let vN : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3 := fun s ↦
    helmholtzDerivResolvent1D α hα 2
      (nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
        (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (Wkp.lowerOrder 2 (φ s)))
  let vF : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3 := fun s ↦ helmholtzResolvent1D α hα 1 (F s)
  have hvN_cont : ContinuousOn vN (Set.Icc τ T) :=
    (helmholtzDerivResolvent1D α hα 2).continuous.comp_continuousOn
      (continuousOn_nemytskiiH2_comp hf hU hMU hMU' hMU'' hgU hU'_dom
        hU_cont hU'_cont hU''_cont hφ2)
  have hvF_cont : ContinuousOn vF (Set.Icc τ T) :=
    (helmholtzResolvent1D α hα 1).continuous.comp_continuousOn hF
  have hφt_cont : ContinuousOn φ_t (Set.Icc τ T) :=
    (((pseudoParabolicGenerator0 α hα β 3).continuous.comp_continuousOn hφ).sub hvN_cont).add
      hvF_cont
  have hftc3 : ∀ t ∈ Set.Icc τ T, φ t - φ τ = ∫ s in τ..t, φ_t s := by
    intro t ht
    have hτT : τ ≤ T := ht.1.trans ht.2
    have hφτ : φ τ = φ_τ := by
      have h := hmild τ ⟨le_rfl, hτT⟩
      simp only [pseudoParabolicMildRHS_self, pseudoParabolicDuhamel1D_self, add_zero] at h
      exact h
    let A₀ := pseudoParabolicGenerator0 α hα β 3
    let S := pseudoParabolicSemigroup1D α hα β hβ 0 le_rfl 0 3
    have h1 := pseudoParabolicSemigroup1D_zero_disp_sub_eq_integral hα hβ 3 ht.1 φ_τ
    have h2 := integral_pseudoParabolicSemigroup1D_zero_disp_eq_integral_deriv hα hβ 3 hvN_cont ht
    have h3 := integral_pseudoParabolicSemigroup1D_zero_disp_eq_integral_deriv hα hβ 3 hvF_cont ht
    have hI1 : IntervalIntegrable (fun r ↦ A₀ (S (r - τ) φ_τ)) volume τ t :=
      (((A₀.continuous.comp ((continuous_pseudoParabolicSemigroup1D_apply α hα β hβ 0 le_rfl 0 3
        φ_τ).comp (continuous_id.sub continuous_const))).continuousOn).mono
        (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hI2 : IntervalIntegrable (fun r ↦ A₀ (∫ s in τ..r, S (r - s) (vN s)) + vN r) volume τ t :=
      (((A₀.continuous.comp_continuousOn
          (continuousOn_integral_pseudoParabolicSemigroup1D α hα β hβ 0 le_rfl 0 3 hvN_cont)).add
        hvN_cont).mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hI3 : IntervalIntegrable (fun r ↦ A₀ (∫ s in τ..r, S (r - s) (vF s)) + vF r) volume τ t :=
      (((A₀.continuous.comp_continuousOn
          (continuousOn_integral_pseudoParabolicSemigroup1D α hα β hβ 0 le_rfl 0 3 hvF_cont)).add
        hvF_cont).mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hcomb : φ t - φ τ = (S (t - τ) φ_τ - φ_τ) - (∫ s in τ..t, S (t - s) (vN s)) +
        (∫ s in τ..t, S (t - s) (vF s)) := by
      rw [hmild t ht, hφτ, pseudoParabolicMildRHS_def, pseudoParabolicDuhamel1D_def]
      dsimp only [S, vN, vF]; abel
    rw [hcomb, h1, h2, h3, ← intervalIntegral.integral_sub hI1 hI2,
      ← intervalIntegral.integral_add (hI1.sub hI2) hI3]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hr
    have hr_mild := hmild r ⟨hr.1, hr.2.trans ht.2⟩
    have hA_hr : A₀ (φ r) = A₀ (S (r - τ) φ_τ) -
        A₀ (∫ s in τ..r, S (r - s) (vN s)) + A₀ (∫ s in τ..r, S (r - s) (vF s)) := by
      rw [hr_mild, pseudoParabolicMildRHS_def, pseudoParabolicDuhamel1D_def, map_add, map_sub]
    change A₀ (S (r - τ) φ_τ) - (A₀ (∫ s in τ..r, S (r - s) (vN s)) + vN r) +
        (A₀ (∫ s in τ..r, S (r - s) (vF s)) + vF r) =
      A₀ (φ r) - vN r + vF r
    rw [hA_hr]; abel
  have hftc2 : ∀ t ∈ Set.Icc τ T,
      wkpLowerOrder1D 2 3 (by omega) (φ t) - wkpLowerOrder1D 2 3 (by omega) (φ τ) =
        ∫ s in τ..t, wkpLowerOrder1D 2 3 (by omega) (φ_t s) := by
    intro t ht
    rw [← map_sub, hftc3 t ht,
      (wkpLowerOrder1D 2 3 (by omega)).intervalIntegral_comp_comm
        ((hφt_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)]
  have hpde_wkp : ∀ t ∈ Set.Icc τ T,
      helmholtzOp1D α 1 (φ_t t) - β • wkpDeriv1D 1 (wkpDeriv1D 2 (φ t)) =
        -(wkpDeriv1D 1 (nemytskiiH2 hf (hU t) (hMU t) (hMU' t) (hMU'' t)
            (memLp_deriv_of_dom (hU t) hgU (hU'_dom t)) (Wkp.lowerOrder 2 (φ t)))) + F t := by
    intro t _
    dsimp only [φ_t]
    rw [map_add, map_sub, helmholtzOp1D_helmholtzResolvent1D,
      helmholtzDerivResolvent1D_succ_eq α hα 1, helmholtzOp1D_helmholtzResolvent1D]
    have hA₀_eq : helmholtzOp1D α 1 (pseudoParabolicGenerator0 α hα β 3 (φ t)) =
        β • wkpDeriv1D 1 (wkpDeriv1D 2 (φ t)) := by
      have h1 : Wkp.lowerOrder 1 (Wkp.lowerOrder 2 (pseudoParabolicGenerator0 α hα β 3 (φ t))) =
          pseudoParabolicGenerator0 α hα β 1 (Wkp.lowerOrder 1 (Wkp.lowerOrder 2 (φ t))) := by
        rw [pseudoParabolicGenerator0_apply, pseudoParabolicGenerator0_apply,
          ← Wkp.lowerOrderL_apply 2, ← Wkp.lowerOrderL_apply 1, map_smul, map_smul, map_sub,
          map_sub, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply,
          Wkp.lowerOrderL_apply, lowerOrder_helmholtzResolvent1DMap,
          lowerOrder_helmholtzResolvent1DMap]
      have h2 := pseudoParabolicGenerator0_eq_helmholtzResolvent1DMap_deriv2 α hα β 1 (φ t)
      have h3 : pseudoParabolicGenerator0 α hα β 3 (φ t) =
          helmholtzResolvent1D α hα 1 (β • wkpDeriv1D 1 (wkpDeriv1D 2 (φ t))) := by
        apply wkpValue1D_injective 3
        rw [← wkpValue1D_lowerOrder 2, ← wkpValue1D_lowerOrder 1, h1, h2,
          helmholtzResolvent1DMap_apply, wkpValue1D_lowerOrder, wkpValue1D_lowerOrder]
      rw [h3, helmholtzOp1D_helmholtzResolvent1D]
    rw [hA₀_eq]; abel
  have hpde_ae : ∀ t ∈ Set.Icc τ T,
      (fun x : ℝ ↦
        wkpValue1D 2 (wkpLowerOrder1D 2 3 (by omega) (φ_t t)) x -
          α * wkpIterDeriv1D 2 2 le_rfl (wkpLowerOrder1D 2 3 (by omega) (φ_t t)) x -
          β * wkpIterDeriv1D 2 3 (by omega) (φ t) x) =ᵐ[volume]
        wkpValue1D 1
          (-(wkpDeriv1D 1 (nemytskiiH2 hf (hU t) (hMU t) (hMU' t) (hMU'' t)
              (memLp_deriv_of_dom (hU t) hgU (hU'_dom t)) (Wkp.lowerOrder 2 (φ t)))) + F t) := by
    intro t ht
    have hval := congrArg (wkpValue1D 1) (hpde_wkp t ht)
    rw [map_sub, map_smul, helmholtzOp1D_apply, map_sub, map_smul, wkpValue1D_lowerOrder,
      wkpValue1D_lowerOrder] at hval
    have hd2_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 3) :
        wkpValue1D 1 (wkpDeriv1D 1 (wkpDeriv1D 2 u)) = wkpIterDeriv1D 2 3 (by omega) u := by
      rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero]
    rw [hd2_eq (φ_t t), hd2_eq (φ t)] at hval
    have hlow_val : wkpValue1D 2 (wkpLowerOrder1D 2 3 (by omega) (φ_t t)) = wkpValue1D 3 (φ_t t) :=
      wkpValue1D_wkpLowerOrder1D (by omega) (φ_t t)
    have hlow_d2 : wkpIterDeriv1D 2 2 le_rfl (wkpLowerOrder1D 2 3 (by omega) (φ_t t)) =
        wkpIterDeriv1D 2 3 (by omega) (φ_t t) :=
      wkpIterDeriv1D_wkpLowerOrder1D le_rfl (by omega) (φ_t t)
    filter_upwards [Lp.coeFn_sub (wkpValue1D 3 (φ_t t) - α • wkpIterDeriv1D 2 3 (by omega) (φ_t t))
        (β • wkpIterDeriv1D 2 3 (by omega) (φ t)),
      Lp.coeFn_sub (wkpValue1D 3 (φ_t t)) (α • wkpIterDeriv1D 2 3 (by omega) (φ_t t)),
      Lp.coeFn_smul α (wkpIterDeriv1D 2 3 (by omega) (φ_t t)),
      Lp.coeFn_smul β (wkpIterDeriv1D 2 3 (by omega) (φ t)),
      EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 volume ↦ (z : ℝ → ℝ)) hval)]
      with x hs1 hs2 hm1 hm2 heq
    rw [hlow_val, hlow_d2, ← heq, hs1, Pi.sub_apply, hs2, Pi.sub_apply, hm1, Pi.smul_apply, hm2,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact ⟨hφt_cont, hftc3, hftc2, hpde_wkp, hpde_ae⟩

/-- **Unconditional local well-posedness in `C⁰([τ, τ + t₀]; W^{3,2}(ℝ))` for `γ = δ = 0`**
(for
`γ = δ = 0`):

For `α > 0`, `β ≥ 0`, `f ∈ C²(ℝ)`, uniformly bounded `C²` background `U(t, ·)` with dominated
`∂_x U ∈ L²(ℝ)`, source `F ∈ C⁰([0, ∞); W^{1,2}(ℝ))` with `sup_{t ≥ 0} ‖F t‖_{W^{1,2}} ≤ B_F`,
and any `M > 0`, there exists `t₀ = t₀(M) ∈ (0, 1]` **independent of `τ ≥ 0`** such that for
every `τ ≥ 0` and every `φ_τ ∈ W^{3,2}(ℝ)` with `‖φ_τ‖ ≤ M`, the Cauchy problem
`(1 - α ∂_x²) ∂_t φ - β ∂_x² φ = -∂_x(f(φ + U) - f(U)) + F`, `φ(τ) = φ_τ`
admits a unique mild/strong solution `φ ∈ C⁰([τ, τ + t₀]; W^{3,2}(ℝ))` with
`φ_t ∈ C⁰([τ, τ + t₀]; W^{3,2}(ℝ))`, `sup_{t ∈ [τ, τ + t₀]} ‖φ t‖ ≤ 2 M`, Bochner FTC identity,
and the exact `W^{1,2}` and a.e. PDE identities.
-/
theorem existsUnique_pseudoParabolic_local_zero_disp
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {U : ℝ → ℝ → ℝ} {M_U M_U' M_U'' : ℝ} {gU : ℝ → ℝ}
    (hU : ∀ t, ContDiff ℝ 2 (U t))
    (hMU : ∀ t x, |U t x| ≤ M_U) (hMU' : ∀ t x, |deriv (U t) x| ≤ M_U')
    (hMU'' : ∀ t x, |deriv (deriv (U t)) x| ≤ M_U'')
    (hgU : MemLp gU 2 volume) (hU'_dom : ∀ t x, |deriv (U t) x| ≤ gU x)
    (hU_cont : ∀ x, Continuous fun t ↦ U t x)
    (hU'_cont : ∀ x, Continuous fun t ↦ deriv (U t) x)
    (hU''_cont : ∀ x, Continuous fun t ↦ deriv (deriv (U t)) x)
    {F : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 1} {B_F : ℝ}
    (hF_cont : ContinuousOn F (Set.Ici 0))
    (hF_bd : ∀ t ≥ 0, ‖F t‖ ≤ B_F)
    {M : ℝ} (hM : 0 < M) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
      ∀ (τ : ℝ), 0 ≤ τ →
      ∀ (φ_τ : Wkp (volume : Measure ℝ) ⊤ 2 3), ‖φ_τ‖ ≤ M →
      ∃ φ φ_t : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3,
        ContinuousOn φ (Set.Icc τ (τ + t₀)) ∧
        ContinuousOn φ_t (Set.Icc τ (τ + t₀)) ∧
        φ τ = φ_τ ∧
        (∀ t ∈ Set.Icc τ (τ + t₀), ‖φ t‖ ≤ 2 * M) ∧
        (∀ t ∈ Set.Icc τ (τ + t₀), φ t - φ τ = ∫ s in τ..t, φ_t s) ∧
        (∀ t ∈ Set.Icc τ (τ + t₀),
          wkpLowerOrder1D 2 3 (by omega) (φ t) - wkpLowerOrder1D 2 3 (by omega) (φ τ) =
            ∫ s in τ..t, wkpLowerOrder1D 2 3 (by omega) (φ_t s)) ∧
        (∀ t ∈ Set.Icc τ (τ + t₀),
          helmholtzOp1D α 1 (φ_t t) - β • wkpDeriv1D 1 (wkpDeriv1D 2 (φ t)) =
            -(wkpDeriv1D 1 (nemytskiiH2 hf (hU t) (hMU t) (hMU' t) (hMU'' t)
                (memLp_deriv_of_dom (hU t) hgU (hU'_dom t)) (Wkp.lowerOrder 2 (φ t)))) +
              F t) ∧
        (∀ t ∈ Set.Icc τ (τ + t₀),
          φ t = pseudoParabolicMildRHS hα hβ le_rfl 0 hf hU hMU hMU' hMU'' hgU hU'_dom τ φ_τ
            (fun r ↦ pseudoParabolicDuhamel1D α hα β hβ 0 le_rfl 0 1 τ r F)
            (fun s ↦ Wkp.lowerOrder 2 (φ s)) t) ∧
        (∀ ψ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3,
          ContinuousOn ψ (Set.Icc τ (τ + t₀)) →
          (∀ t ∈ Set.Icc τ (τ + t₀),
            ψ t = pseudoParabolicMildRHS hα hβ le_rfl 0 hf hU hMU hMU' hMU'' hgU hU'_dom τ φ_τ
              (fun r ↦ pseudoParabolicDuhamel1D α hα β hβ 0 le_rfl 0 1 τ r F)
              (fun s ↦ Wkp.lowerOrder 2 (ψ s)) t) →
          ∀ t ∈ Set.Icc τ (τ + t₀), ψ t = φ t) := by
  have hBF_nn : 0 ≤ B_F := (norm_nonneg (F 0)).trans (hF_bd 0 le_rfl)
  set C_F : ℝ := (max 1 α⁻¹ * Real.sqrt 8) * B_F
  let W_F : ℝ → ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3 :=
    fun τ t ↦ pseudoParabolicDuhamel1D α hα β hβ 0 le_rfl 0 1 τ t F
  have hWF_cont : ∀ τ ≥ 0, ContinuousOn (W_F τ) (Set.Icc τ (τ + 1)) := fun τ hτ ↦
    continuousOn_pseudoParabolicDuhamel1D α hα β hβ 0 le_rfl 0 1
      (hF_cont.mono fun s hs ↦ hτ.trans hs.1)
  have hWF_bd : ∀ τ ≥ 0, ∀ t ∈ Set.Icc τ (τ + 1), ‖W_F τ t‖ ≤ C_F * Real.sqrt (t - τ) := by
    intro τ hτ t ht
    have h1 := norm_pseudoParabolicDuhamel1D_wkp3_zero_disp_le α hα β hβ ht.1
      (fun s hs ↦ hF_bd s (hτ.trans hs.1.le))
    have hle_sqrt : t - τ ≤ Real.sqrt (t - τ) := by
      have hnn : 0 ≤ t - τ := sub_nonneg.mpr ht.1
      have hle1 : t - τ ≤ 1 := by linarith [ht.2]
      calc t - τ = Real.sqrt (t - τ) * Real.sqrt (t - τ) := (Real.mul_self_sqrt hnn).symm
        _ ≤ Real.sqrt (t - τ) * 1 := mul_le_mul_of_nonneg_left
            (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hle1) (Real.sqrt_nonneg _)
        _ = Real.sqrt (t - τ) := mul_one _
    exact h1.trans (mul_le_mul_of_nonneg_left hle_sqrt (by positivity))
  obtain ⟨t₀, ht₀_pos, ht₀_le1, hmain⟩ :=
    existsUnique_pseudoParabolicMild hα hβ le_rfl 0 hf hU hMU hMU' hMU'' hgU hU'_dom
      hU_cont hU'_cont hU''_cont W_F (by positivity : 0 ≤ C_F) hWF_cont hWF_bd hM
  refine ⟨t₀, ht₀_pos, ht₀_le1, fun τ hτ φ_τ hφ_τ ↦ ?_⟩
  obtain ⟨φ, hφ_cont, hφ_bd, hφ_mild, hφ_uniq⟩ := hmain τ hτ φ_τ hφ_τ
  have hF_cI : ContinuousOn F (Set.Icc τ (τ + t₀)) :=
    hF_cont.mono fun s hs ↦ hτ.trans hs.1
  have hstrong := pseudoParabolicZeroDispStrongSol_of_mild hα hβ hf hU hMU hMU' hMU'' hgU hU'_dom
    hU_cont hU'_cont hU''_cont φ_τ hF_cI hφ_cont hφ_mild
  have hφ_init : φ τ = φ_τ := by
    have h := hφ_mild τ ⟨le_rfl, by linarith⟩
    simp only [pseudoParabolicMildRHS_self, W_F, pseudoParabolicDuhamel1D_self, add_zero] at h
    exact h
  exact ⟨φ, _, hφ_cont, hstrong.1, hφ_init, hφ_bd, hstrong.2.1, hstrong.2.2.1, hstrong.2.2.2.1,
    hφ_mild, hφ_uniq⟩

end ZeroDispStrong

end TauCeti
