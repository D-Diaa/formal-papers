module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.StochasticAiry.LocalTime
public import PaperLib.Probability.StochasticAiry.Operator
public import PaperLib.Probability.StochasticAiry.WhiteNoise

import PaperLib.Probability.RandomMatrix.AiryVarianceLimit
import PaperLib.Probability.StochasticAiry.BilinearForm
import PaperLib.Probability.StochasticAiry.FormCompactness
import PaperLib.Probability.StochasticAiry.FormDomain
import PaperLib.Probability.StochasticAiry.ReflectedBridge
import PaperLib.Probability.StochasticAiry.ReflectedCoupling

/-!
# Feynman–Kac Trace Formula and Dirichlet Trace Variance Limit for the Stochastic Airy Operator

Provides the Feynman–Kac semigroup trace identity (`feynmanKac_saoSemigroupTrace`, after
Gorin–Shkolnikov 2018, Gaudreau Lamarre–Shkolnikov 2019, and Gaudreau Lamarre 2021) and deduces
from it the `β = 2` Dirichlet trace variance limit
(`tendsto_variance_saoSemigroupTrace_dirichlet`, after Gaudreau Lamarre–Ghosal–Liao 2020) for
`saoSemigroupTrace β w W`, together with standard-Lean-axioms base-case positivity and sharpness
results. Note that under the Robin boundary condition `f'(0) = w₀ f(0)` (`w = (w₀ : ℝ)`), the
quadratic form boundary term is `+w₀ φ(0)²` and the Feynman–Kac killing factor is
`exp(-w₀ 𝔏_t^0(X_t^{x,x}))`, matching Tanaka's normalization `(1 / (2ε)) ∫ 1_{[0, ε)}`.

## Main declarations

* `ProbabilityTheory.saoEigenval_const_zero_pos`: strict positivity of all eigenvalues of the
  deterministic Airy operator (`W = 0`) for Dirichlet (`w = ⊤`) and nonnegative Robin (`0 ≤ w₀`)
  boundary conditions (standard Lean axioms).
* `ProbabilityTheory.saoSemigroupTrace_zero_of_nonpos`: vanishing of `saoSemigroupTrace` for
  nonpositive time `t ≤ 0` (standard Lean axioms).
* `ProbabilityTheory.not_tendsto_variance_saoSemigroupTrace_const_zero`: sharpness of the
  noise hypothesis in the `β = 2` Dirichlet trace variance limit (`W = 0` gives variance `0`)
  (standard Lean axioms).
* `ProbabilityTheory.feynmanKac_saoSemigroupTrace`: `megatheorem` giving the reflected
  Brownian-bridge Feynman–Kac identity for `saoSemigroupTrace β w W (t / 2)`.
* `ProbabilityTheory.feynmanKac_saoSemigroupTrace_of_isBrownianReal`: `@[megatheorem_corollary]`
  removing the marginal measurability hypothesis on `W` via continuous measurable modification.
* `ProbabilityTheory.tendsto_variance_saoSemigroupTrace_dirichlet`: `@[megatheorem_corollary]`
  deducing `Var[Tr(exp(-t H_{2, ∞}))] → (4 * π)⁻¹` as `t → 0+` from `feynmanKac_saoSemigroupTrace`.
* `ProbabilityTheory.tendsto_variance_saoSemigroupTrace_dirichlet_of_isBrownianReal`:
  `@[megatheorem_corollary]` removing the marginal measurability hypothesis on `W`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### 1. Base-Case Eigenvalue Positivity and Sharpness (Standard Lean Axioms) -/

section BaseCaseAndSharpness

/-- For Dirichlet (`w = ⊤`) or nonnegative Robin (`0 ≤ w₀`) boundary conditions, every eigenvalue
of the deterministic zero-noise Airy operator `H_{β, w}(0)` is strictly positive. -/
theorem saoEigenval_const_zero_pos {Ω : Type*} (β : ℝ) {w : WithTop ℝ}
    (hw : ∀ w₀ : ℝ, w = (w₀ : WithTop ℝ) → 0 ≤ w₀) (ω : Ω) (k : ℕ) :
    0 < saoEigenval β w (0 : ℝ≥0 → Ω → ℝ) ω k := by
  refine lt_of_lt_of_le ?_ (monotone_saoEigenval β w (0 : ℝ≥0 → Ω → ℝ) ω (Nat.zero_le k))
  let e₀ : SAOFormDomain w := saoEigenvec β w (0 : ℝ≥0 → Ω → ℝ) ω 0
  have he₀_norm : ‖saoToL2 w e₀‖ = 1 := by
    dsimp only [e₀]; rw [saoToL2_saoEigenvec]
    exact (saoEigenbasis β w (0 : ℝ≥0 → Ω → ℝ) ω).orthonormal.1 0
  have heig_eq : saoEigenval β w (0 : ℝ≥0 → Ω → ℝ) ω 0 =
      saoBilinearForm β w (0 : ℝ≥0 → Ω → ℝ) ω e₀ e₀ := by
    have h1 := saoBilinearForm_saoEigenvec β w (0 : ℝ≥0 → Ω → ℝ) ω 0 e₀
    change saoBilinearForm β w (0 : ℝ≥0 → Ω → ℝ) ω e₀ e₀ =
      saoEigenval β w (0 : ℝ≥0 → Ω → ℝ) ω 0 * ⟪saoToL2 w e₀, saoToL2 w e₀⟫_ℝ at h1
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one] at h1
    exact h1.symm
  rw [heig_eq, saoBilinearForm_zero_process]
  have hbd_nn :
      (0 : ℝ) ≤ w.recTopCoe (0 : ℝ) (fun w₀ ↦ w₀ * saoTraceZero w e₀ * saoTraceZero w e₀) := by
    rcases eq_or_ne w ⊤ with rfl | hne
    · simp
    · obtain ⟨w₀, rfl⟩ := WithTop.ne_top_iff_exists.mp hne
      simp only [WithTop.recTopCoe_coe]
      rw [mul_assoc, ← sq]
      exact mul_nonneg (hw w₀ rfl) (sq_nonneg _)
  have hderiv_nn : 0 ≤ ⟪saoDerivL2 w e₀, saoDerivL2 w e₀⟫_ℝ := real_inner_self_nonneg
  have hsqrt_pos : 0 < ⟪saoSqrtWeightL2 w e₀, saoSqrtWeightL2 w e₀⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    refine sq_pos_iff.mpr (norm_ne_zero_iff.mpr fun h0 ↦ ?_)
    have hae : (fun x : ℝ ↦ Real.sqrt x * (saoToL2 w e₀ : ℝ → ℝ) x) =ᵐ[saoHalfLineMeasure]
        fun _ ↦ 0 := by
      filter_upwards [saoSqrtWeightL2_ae_eq_sqrt_mul_saoToL2 w e₀,
        (Lp.coeFn_zero (E := ℝ) 2 saoHalfLineMeasure)] with x hx hz
      have hzero : (saoSqrtWeightL2 w e₀ : ℝ → ℝ) x = (0 : SAOHalfLineL2) x := by rw [h0]
      rw [← hx, hzero, hz, Pi.zero_apply]
    have hae_L2 : (saoToL2 w e₀ : ℝ → ℝ) =ᵐ[saoHalfLineMeasure] fun _ ↦ 0 := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with x hx (hx0 : 0 < x)
      exact (mul_eq_zero.mp hx).resolve_left (Real.sqrt_pos.mpr hx0).ne'
    have hL2_zero : saoToL2 w e₀ = 0 := Lp.ext
      (hae_L2.trans (Lp.coeFn_zero (E := ℝ) 2 saoHalfLineMeasure).symm)
    rw [hL2_zero, norm_zero] at he₀_norm
    exact zero_ne_one he₀_norm
  linarith

/-- For every `β`, `w`, `W`, `ω`, and nonpositive `t ≤ 0`, the semigroup trace diverges and
therefore equals `0` under Lean's `tsum` convention. -/
theorem saoSemigroupTrace_zero_of_nonpos {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) {t : ℝ} (ht : t ≤ 0) :
    saoSemigroupTrace β w W t ω = 0 := by
  rw [saoSemigroupTrace_def]
  exact tsum_eq_zero_of_not_summable (not_summable_exp_neg_mul_saoEigenval_of_nonpos β w W ω ht)

/-- Sharpness of the `IsBrownianReal` hypothesis in the Dirichlet `β = 2` trace variance limit:
when the white noise is replaced by `W = 0`, the semigroup trace has variance `0` and cannot
converge to `(4 * π)⁻¹` as `t → 0+`. -/
theorem not_tendsto_variance_saoSemigroupTrace_const_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (β : ℝ) (w : WithTop ℝ) :
    ¬ Tendsto (fun t : ℝ ↦ variance (saoSemigroupTrace β w (0 : ℝ≥0 → Ω → ℝ) t) P)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (4 * Real.pi))) := by
  intro htend
  have hconst : (fun t : ℝ ↦ variance (saoSemigroupTrace β w (0 : ℝ≥0 → Ω → ℝ) t) P) =
      fun _ ↦ (0 : ℝ) := funext fun t ↦ (saoSemigroupTrace_const_zero_process β w t).2
  rw [hconst] at htend
  have hzero : (0 : ℝ) = 1 / (4 * Real.pi) := tendsto_nhds_unique tendsto_const_nhds htend
  have hpos : (0 : ℝ) < 1 / (4 * Real.pi) := by positivity
  linarith

end BaseCaseAndSharpness

/-! ### 2. Feynman–Kac Trace Formula and `β = 2` Dirichlet Variance Limit -/

section Megatheorems

/-- **Feynman–Kac Formula for the Stochastic Airy Semigroup Trace**
(Gorin and Shkolnikov 2018, *Ann. Probab.* 46(4), 2287–2344, Theorem 1.2 / Lemma 2.5 for
`w = ⊤`; Gaudreau Lamarre and Shkolnikov 2019, *Ann. Inst. Henri Poincaré Probab. Stat.* 55(3),
1402–1438, Theorem 1.1 for `w ∈ ℝ`; Gaudreau Lamarre 2021, *Electron. J. Probab.* 26, Paper No.
107, Theorem 2.24): for `β > 0`, boundary condition `w : WithTop ℝ`, `t > 0`, and independent
standard real Brownian motions `W` (white noise) and `B` (auxiliary reflected Brownian bridge) with
measurable coordinate evaluations, `P_W`-almost surely
`Tr(exp(-(t / 2) H_{β, w}))` equals the `(0, ∞)` integral against `reflectedHeatKernel t x x` of
the `reflectedBridgeMeasure P_B` expectation of
`exp(-(1 / 2) ⟨L_t(X_t^{x,x}), V⟩ - (1 / 2) ξ_β(L_t(X_t^{x,x}))) * boundaryKillWeight w 𝔏_t^0`. -/
megatheorem feynmanKac_saoSemigroupTrace.{u, v}
    {Ω_W : Type u} {Ω_B : Type v} [MeasurableSpace Ω_W] [MeasurableSpace Ω_B]
    {P_W : Measure Ω_W} {P_B : Measure Ω_B} {β : ℝ} (hβ : 0 < β) (w : WithTop ℝ)
    {W : ℝ≥0 → Ω_W → ℝ} (hW : IsBrownianReal W P_W) (hW_meas : ∀ s : ℝ≥0, Measurable (W s))
    {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s))
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω ∂P_W,
      saoSemigroupTrace β w W (t / 2) ω =
        ∫ x in Set.Ioi (0 : ℝ), reflectedHeatKernel t x x *
          ∫ ω_X : Ω_B × ℝ,
            Real.exp (-(1 / 2 : ℝ) *
              halfLineInner (reflectedLocalTime t x B ω_X) airyPotential -
              (1 / 2 : ℝ) * saoWhiteNoise β W (reflectedLocalTime t x B ω_X) ω) *
            boundaryKillWeight w (originBoundaryLocalTime t x B ω_X)
            ∂(reflectedBridgeMeasure P_B)

/-- Corollary of `feynmanKac_saoSemigroupTrace` without requiring marginal Borel measurability
`∀ s, Measurable (W s)`, obtained by passing to a continuous measurable modification of `W`. -/
@[megatheorem_corollary]
theorem feynmanKac_saoSemigroupTrace_of_isBrownianReal.{u, v}
    {Ω_W : Type u} {Ω_B : Type v} [MeasurableSpace Ω_W] [MeasurableSpace Ω_B]
    {P_W : Measure Ω_W} {P_B : Measure Ω_B} {β : ℝ} (hβ : 0 < β) (w : WithTop ℝ)
    {W : ℝ≥0 → Ω_W → ℝ} (hW : IsBrownianReal W P_W)
    {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s))
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω ∂P_W,
      saoSemigroupTrace β w W (t / 2) ω =
        ∫ x in Set.Ioi (0 : ℝ), reflectedHeatKernel t x x *
          ∫ ω_X : Ω_B × ℝ,
            Real.exp (-(1 / 2 : ℝ) *
              halfLineInner (reflectedLocalTime t x B ω_X) airyPotential -
              (1 / 2 : ℝ) * saoWhiteNoise β W (reflectedLocalTime t x B ω_X) ω) *
            boundaryKillWeight w (originBoundaryLocalTime t x B ω_X)
            ∂(reflectedBridgeMeasure P_B) := by
  obtain ⟨W', hW', hW'_meas, hW'_cont, hae⟩ := hW.exists_measurable_modification
  filter_upwards [feynmanKac_saoSemigroupTrace hβ w hW' hW'_meas hB hB_meas ht,
    hae, hW.cont, hW.toIsPreBrownianReal.eval_zero_ae_eq_zero,
    hW'.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hfk hωeq hWc hW0 hW'0
  rw [saoSemigroupTrace_congr_cont β w hWc hW0 (hW'_cont ω) hW'0 (fun s ↦ (hωeq s).symm) (t / 2),
    hfk]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω_X ↦ ?_)
  dsimp only
  rw [saoWhiteNoise_congr_rat β (reflectedLocalTime t x B ω_X) (fun q _ ↦ hωeq _)]

/-- **Dirichlet `β = 2` Trace Variance Limit** (Gaudreau Lamarre, Ghosal, and Liao 2020,
*Ann. Henri Poincaré* 21(7), 2259–2299, Proposition 2.27): for a standard real Brownian motion `W`
under `P` with Borel-measurable marginals, the variance of the Dirichlet `β = 2` semigroup trace
satisfies `Var_P[Tr(exp(-t H_{2, ∞}))] → (4 * π)⁻¹` as `t → 0+`. Proved here from
`feynmanKac_saoSemigroupTrace` via `PaperLib.Probability.tendsto_variance_of_feynmanKac_dirichlet`
using the canonical Wiener-space reflected-bridge witness. -/
@[megatheorem_corollary]
theorem tendsto_variance_saoSemigroupTrace_dirichlet.{u}
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (hW_meas : ∀ s : ℝ≥0, Measurable (W s)) :
    Tendsto (fun t : ℝ ↦ variance (saoSemigroupTrace 2 ⊤ W t) P)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (4 * Real.pi))) := by
  let B := reflectedContMod gluedWienerProcess
  have hB : IsBrownianReal B stdWienerInfinitePi :=
    exists_gluedWiener_reflectedBridge_witness.2.1
  have hB_meas : ∀ s : ℝ≥0, Measurable (B s) :=
    exists_gluedWiener_reflectedBridge_witness.2.2.1
  have hB_cont : ∀ ω, Continuous (B · ω) := continuous_reflectedContMod gluedWienerProcess
  have hlim := PaperLib.Probability.tendsto_variance_of_feynmanKac_dirichlet (β := 2) two_pos
    hW hW_meas hB hB_meas hB_cont (Z := saoSemigroupTrace 2 ⊤ W) fun {t} ht ↦ by
      have hfk := feynmanKac_saoSemigroupTrace (β := 2) two_pos ⊤ hW hW_meas hB hB_meas
        (mul_pos two_pos ht)
      simpa only [mul_div_cancel_left₀ t two_ne_zero] using hfk
  simpa only [show (2 * Real.pi * 2 : ℝ) = 4 * Real.pi by ring] using hlim

/-- Corollary of `tendsto_variance_saoSemigroupTrace_dirichlet` removing marginal measurability
`∀ s, Measurable (W s)` on `W`. -/
@[megatheorem_corollary]
theorem tendsto_variance_saoSemigroupTrace_dirichlet_of_isBrownianReal.{u}
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    Tendsto (fun t : ℝ ↦ variance (saoSemigroupTrace 2 ⊤ W t) P)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (4 * Real.pi))) := by
  obtain ⟨W', hW', hW'_meas, hW'_cont, hae⟩ := hW.exists_measurable_modification
  have hvar (t : ℝ) : variance (saoSemigroupTrace 2 ⊤ W t) P =
      variance (saoSemigroupTrace 2 ⊤ W' t) P := by
    refine variance_congr ?_
    filter_upwards [hae, hW.cont, hW.toIsPreBrownianReal.eval_zero_ae_eq_zero,
      hW'.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hωeq hWc hW0 hW'0
    exact saoSemigroupTrace_congr_cont 2 ⊤ hWc hW0 (hW'_cont ω) hW'0 (fun s ↦ (hωeq s).symm) t
  simpa only [hvar] using tendsto_variance_saoSemigroupTrace_dirichlet hW' hW'_meas

end Megatheorems

end ProbabilityTheory
