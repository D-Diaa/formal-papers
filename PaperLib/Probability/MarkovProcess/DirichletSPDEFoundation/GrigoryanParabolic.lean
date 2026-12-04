module

public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.GrigoryanCaccioppoli
public import PaperLib.Probability.Diffusion.RiemannianBrownian
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

import PaperLib.Probability.FunctionalLimit.Donsker

/-!
# Grigor'yan Parabolic Decay, Martingale Exhaustion, and Smooth Cutoff Realization

This module develops the parabolic energy-decay, martingale exhaustion, and smooth Riemannian
cutoff components bridging Caccioppoli estimates and stochastic completeness under standard Lean
axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.euclideanRealBump`,
  `PaperLib.ProbabilityTheory.euclideanRealCutoff`: canonical smooth compactly supported cutoff
  exhaustion on Euclidean $\mathbb{R}$.

## Main results

* `PaperLib.ProbabilityTheory.caccioppoli_halfLaplaceBeltrami_annulus_le`,
  `PaperLib.ProbabilityTheory.caccioppoli_halfLaplaceBeltrami_step_contraction`: annular
  Caccioppoli energy decay and one-step $(1 + \lambda \Delta R^2 / K^2)^{-1}$ contraction.
* `PaperLib.ProbabilityTheory.grigoryan_inv_one_add_family_decay`,
  `PaperLib.ProbabilityTheory.grigoryan_iterative_energy_decay`: Grigor'yan iterative
  volume-energy telescoping decay under divergent $\int r / \max(\log V(r), 1)\,\mathrm{d}r$.
* `PaperLib.ProbabilityTheory.ae_explosionTime_eq_top_of_exhaustion_bound`,
  `PaperLib.ProbabilityTheory.ae_explosionTime_eq_top_of_lower_halfLaplaceBeltrami_bound`:
  Dynkin exhaustion identities and non-explosion criteria.
* `PaperLib.ProbabilityTheory.ae_explosionTime_eq_top_real`,
  `PaperLib.ProbabilityTheory.isStochasticallyComplete_real`: unconditional stochastic
  completeness of Euclidean $\mathbb{R}$.

## References

* A. Grigor'yan, "Analytic and geometric background of recurrence and non-explosion of the
  Brownian motion on Riemannian manifolds", *Bull. Amer. Math. Soc. (N.S.)* 36 (1999), 135–249,
  DOI `10.1090/S0273-0979-99-00776-4`.
-/

public section

open Bundle Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Manifold NNReal OnePoint Topology

namespace PaperLib.ProbabilityTheory

section AnnularCaccioppoliDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Smooth annular Caccioppoli energy decay: for a nonnegative $C^2$ Helmholtz subsolution
$\lambda u \le \frac{1}{2}\Delta_M u$ ($\lambda > 0$) and a compactly supported $C^1$ cutoff
$\eta$ equal to $1$ on $S$ with $\nabla \eta = 0$ outside $A$ and $\|\nabla \eta\| \le K / \Delta R$
on $A$, we have
$\int_S u^2\,\mathrm{d}\mu_g \le \frac{K^2}{\lambda\,\Delta R^2} \int_A u^2\,\mathrm{d}\mu_g$. -/
theorem caccioppoli_halfLaplaceBeltrami_annulus_le
    {η u : M → ℝ} {lam K ΔR : ℝ} {S A : Set M}
    (hη : ContMDiff I 𝓘(ℝ) 1 η) (hηc : HasCompactSupport η)
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hunonneg : ∀ x, 0 ≤ u x)
    (hlam : 0 < lam) (hsub : ∀ x, lam * u x ≤ halfLaplaceBeltrami I u x)
    (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hηS : ∀ x ∈ S, η x = 1)
    (hηA : ∀ x, x ∉ A → TauCeti.Manifold.mgradient I η x = 0)
    (hΔR : 0 < ΔR) (hgrad : ∀ x ∈ A, ‖TauCeti.Manifold.mgradient I η x‖ ≤ K / ΔR)
    (hA_int : IntegrableOn (fun x ↦ (u x) ^ 2) A (TauCeti.riemannianVolume I M)) :
    ∫ x in S, (u x) ^ 2 ∂TauCeti.riemannianVolume I M ≤
      (K ^ 2 / (lam * ΔR ^ 2)) * ∫ x in A, (u x) ^ 2 ∂TauCeti.riemannianVolume I M := by
  have hu1 : ContMDiff I 𝓘(ℝ) 1 u := hu.of_le (by norm_num)
  have hcacc := caccioppoli_halfLaplaceBeltrami_le_of_nonneg hη hηc hu hunonneg hsub
  have hgrad_nonneg :
      0 ≤ (1 / 2 : ℝ) *
        ∫ x, (η x) ^ 2 * ‖TauCeti.Manifold.mgradient I u x‖ ^ 2
          ∂TauCeti.riemannianVolume I M :=
    mul_nonneg (by positivity) (integral_nonneg fun x ↦ by dsimp only; positivity)
  have hcacc_drop :
      lam * ∫ x, (η x) ^ 2 * (u x) ^ 2 ∂TauCeti.riemannianVolume I M ≤
        ∫ x, (u x) ^ 2 * ‖TauCeti.Manifold.mgradient I η x‖ ^ 2
          ∂TauCeti.riemannianVolume I M := by linarith
  have hint_sq : Integrable (fun x ↦ (η x) ^ 2 * (u x) ^ 2) (TauCeti.riemannianVolume I M) :=
    ((hη.continuous.pow 2).mul (hu.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hηc fun x hx ↦ by
        simp only [Pi.mul_apply, Pi.pow_apply, image_eq_zero_of_notMem_tsupport hx]; simp)
  have hS_eq :
      ∫ x in S, (u x) ^ 2 ∂TauCeti.riemannianVolume I M =
        ∫ x in S, (η x) ^ 2 * (u x) ^ 2 ∂TauCeti.riemannianVolume I M :=
    setIntegral_congr_fun hS fun x hx ↦ by rw [hηS x hx, one_pow, one_mul]
  have hS_le :
      ∫ x in S, (η x) ^ 2 * (u x) ^ 2 ∂TauCeti.riemannianVolume I M ≤
        ∫ x, (η x) ^ 2 * (u x) ^ 2 ∂TauCeti.riemannianVolume I M :=
    setIntegral_le_integral hint_sq (Eventually.of_forall fun x ↦ by dsimp only; positivity)
  have hint_eta :
      Integrable (fun x ↦ (u x) ^ 2 * ‖TauCeti.Manifold.mgradient I η x‖ ^ 2)
        (TauCeti.riemannianVolume I M) :=
    ((hu1.continuous.pow 2).mul
      (TauCeti.Manifold.continuous_norm_sq_mgradient hη)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hηc.mgradient I) fun x hx ↦ by
        simp only [Pi.mul_apply, Pi.pow_apply]
        have h0 : TauCeti.Manifold.mgradient I η x = (0 : TangentSpace I x) :=
          image_eq_zero_of_notMem_tsupport hx
        rw [h0, norm_zero]; ring)
  have hA_eq :
      ∫ x, (u x) ^ 2 * ‖TauCeti.Manifold.mgradient I η x‖ ^ 2 ∂TauCeti.riemannianVolume I M =
        ∫ x in A, (u x) ^ 2 * ‖TauCeti.Manifold.mgradient I η x‖ ^ 2
          ∂TauCeti.riemannianVolume I M := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    rw [hηA x hx, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hA_le :
      ∫ x in A, (u x) ^ 2 * ‖TauCeti.Manifold.mgradient I η x‖ ^ 2
          ∂TauCeti.riemannianVolume I M ≤
        ∫ x in A, (K ^ 2 / ΔR ^ 2) * (u x) ^ 2 ∂TauCeti.riemannianVolume I M := by
    refine setIntegral_mono_on hint_eta.integrableOn (hA_int.const_mul _) hA fun x hx ↦ ?_
    have hgn : ‖TauCeti.Manifold.mgradient I η x‖ ^ 2 ≤ K ^ 2 / ΔR ^ 2 := by
      simpa [div_pow] using pow_le_pow_left₀ (norm_nonneg _) (hgrad x hx) 2
    calc
      (u x) ^ 2 * ‖TauCeti.Manifold.mgradient I η x‖ ^ 2
        ≤ (u x) ^ 2 * (K ^ 2 / ΔR ^ 2) := mul_le_mul_of_nonneg_left hgn (sq_nonneg _)
      _ = (K ^ 2 / ΔR ^ 2) * (u x) ^ 2 := by ring
  have hA_pull :
      ∫ x in A, (K ^ 2 / ΔR ^ 2) * (u x) ^ 2 ∂TauCeti.riemannianVolume I M =
        (K ^ 2 / ΔR ^ 2) * ∫ x in A, (u x) ^ 2 ∂TauCeti.riemannianVolume I M :=
    integral_const_mul _ _
  have hbound :
      lam * ∫ x in S, (u x) ^ 2 ∂TauCeti.riemannianVolume I M ≤
        (K ^ 2 / ΔR ^ 2) * ∫ x in A, (u x) ^ 2 ∂TauCeti.riemannianVolume I M := by
    have h1 : lam * ∫ x in S, (u x) ^ 2 ∂TauCeti.riemannianVolume I M ≤
        lam * ∫ x, (η x) ^ 2 * (u x) ^ 2 ∂TauCeti.riemannianVolume I M :=
      mul_le_mul_of_nonneg_left (hS_eq.trans_le hS_le) hlam.le
    linarith [h1, hcacc_drop, hA_eq, hA_le, hA_pull]
  have hdiv := div_le_div_of_nonneg_right hbound hlam.le
  rw [mul_div_cancel_left₀ _ hlam.ne'] at hdiv
  calc
    ∫ x in S, (u x) ^ 2 ∂TauCeti.riemannianVolume I M
      ≤ (K ^ 2 / ΔR ^ 2 * ∫ x in A, (u x) ^ 2 ∂TauCeti.riemannianVolume I M) / lam := hdiv
    _ = (K ^ 2 / (lam * ΔR ^ 2)) * ∫ x in A, (u x) ^ 2 ∂TauCeti.riemannianVolume I M := by
          field_simp [hlam.ne', hΔR.ne']

/-- Finite-volume annular Caccioppoli bound for bounded nonnegative Helmholtz subsolutions
$0 \le u \le 1$:
$\int_S u^2\,\mathrm{d}\mu_g \le \frac{K^2}{\lambda\,\Delta R^2}\,\mu_g(A)$. -/
theorem caccioppoli_halfLaplaceBeltrami_annulus_volume_le
    {η u : M → ℝ} {lam K ΔR : ℝ} {S A : Set M}
    (hη : ContMDiff I 𝓘(ℝ) 1 η) (hηc : HasCompactSupport η)
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hunonneg : ∀ x, 0 ≤ u x) (hule : ∀ x ∈ A, u x ≤ 1)
    (hlam : 0 < lam) (hsub : ∀ x, lam * u x ≤ halfLaplaceBeltrami I u x)
    (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hVA : TauCeti.riemannianVolume I M A ≠ ⊤)
    (hηS : ∀ x ∈ S, η x = 1)
    (hηA : ∀ x, x ∉ A → TauCeti.Manifold.mgradient I η x = 0)
    (hΔR : 0 < ΔR) (hgrad : ∀ x ∈ A, ‖TauCeti.Manifold.mgradient I η x‖ ≤ K / ΔR) :
    ∫ x in S, (u x) ^ 2 ∂TauCeti.riemannianVolume I M ≤
      (K ^ 2 / (lam * ΔR ^ 2)) * (TauCeti.riemannianVolume I M A).toReal := by
  have : Fact (TauCeti.riemannianVolume I M A < ⊤) := ⟨lt_top_iff_ne_top.mpr hVA⟩
  have huA_int : IntegrableOn (fun x ↦ (u x) ^ 2) A (TauCeti.riemannianVolume I M) := by
    refine Integrable.of_mem_Icc (0 : ℝ) 1 (hu.continuous.pow 2).measurable.aemeasurable ?_
    filter_upwards [ae_restrict_mem hA] with x hx
    exact ⟨sq_nonneg _, by nlinarith [hunonneg x, hule x hx]⟩
  have hmain := caccioppoli_halfLaplaceBeltrami_annulus_le hη hηc hu hunonneg hlam hsub hS hA
    hηS hηA hΔR hgrad huA_int
  have hA_vol :
      ∫ x in A, (u x) ^ 2 ∂TauCeti.riemannianVolume I M ≤
        (TauCeti.riemannianVolume I M A).toReal := by
    calc
      ∫ x in A, (u x) ^ 2 ∂TauCeti.riemannianVolume I M
        ≤ ∫ _ in A, (1 : ℝ) ∂TauCeti.riemannianVolume I M :=
            setIntegral_mono_on huA_int integrableOn_const hA fun x hx ↦ by
              nlinarith [hunonneg x, hule x hx]
      _ = (TauCeti.riemannianVolume I M A).toReal := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  exact hmain.trans (mul_le_mul_of_nonneg_left hA_vol (by positivity))

/-- Geodesic-ball annulus Caccioppoli bound for $0 \le u \le 1$ on a metric Riemannian manifold:
$\int_S u^2\,\mathrm{d}\mu_g \le \frac{K^2}{\lambda (R_2 - R_1)^2} (V(x_0, R_2) - V(x_0, R_1))$. -/
theorem caccioppoli_halfLaplaceBeltrami_ball_annulus_le
    {M' : Type*} [MetricSpace M'] [ChartedSpace H M']
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M']
    [SigmaCompactSpace M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M' ↦ TangentSpace I x)]
    [MeasurableSpace M'] [BorelSpace M']
    [IsContinuousRiemannianBundle E (fun x : M' ↦ TangentSpace I x)]
    {η u : M' → ℝ} {x₀ : M'} {R₁ R₂ lam K : ℝ} {S : Set M'}
    (hη : ContMDiff I 𝓘(ℝ) 1 η) (hηc : HasCompactSupport η)
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hunonneg : ∀ x, 0 ≤ u x)
    (hule : ∀ x ∈ Metric.ball x₀ R₂ \ Metric.ball x₀ R₁, u x ≤ 1)
    (hlam : 0 < lam) (hsub : ∀ x, lam * u x ≤ halfLaplaceBeltrami I u x)
    (hS : MeasurableSet S) (hR : R₁ < R₂)
    (hfin : TauCeti.riemannianVolume I M' (Metric.ball x₀ R₂) ≠ ⊤)
    (hηS : ∀ x ∈ S, η x = 1)
    (hηA : ∀ x, x ∉ Metric.ball x₀ R₂ \ Metric.ball x₀ R₁ → TauCeti.Manifold.mgradient I η x = 0)
    (hgrad : ∀ x ∈ Metric.ball x₀ R₂ \ Metric.ball x₀ R₁,
      ‖TauCeti.Manifold.mgradient I η x‖ ≤ K / (R₂ - R₁)) :
    ∫ x in S, (u x) ^ 2 ∂TauCeti.riemannianVolume I M' ≤
      (K ^ 2 / (lam * (R₂ - R₁) ^ 2)) *
        (geodesicBallVolume I x₀ R₂ - geodesicBallVolume I x₀ R₁) := by
  let A : Set M' := Metric.ball x₀ R₂ \ Metric.ball x₀ R₁
  have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hVA_ne : TauCeti.riemannianVolume I M' A ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hfin)).ne
  have hvol := caccioppoli_halfLaplaceBeltrami_annulus_volume_le hη hηc hu hunonneg hule hlam hsub
    hS hA_meas hVA_ne hηS hηA (sub_pos.mpr hR) hgrad
  have hsub_ball : Metric.ball x₀ R₁ ⊆ Metric.ball x₀ R₂ := Metric.ball_subset_ball hR.le
  have hdiff_vol :
      (TauCeti.riemannianVolume I M' A).toReal =
        geodesicBallVolume I x₀ R₂ - geodesicBallVolume I x₀ R₁ := by
    rw [show A = Metric.ball x₀ R₂ \ Metric.ball x₀ R₁ from rfl,
      measure_sdiff hsub_ball measurableSet_ball.nullMeasurableSet
        ((measure_mono hsub_ball).trans_lt (lt_top_iff_ne_top.mpr hfin)).ne,
      ENNReal.toReal_sub_of_le (measure_mono hsub_ball) hfin,
      geodesicBallVolume_eq_toReal_riemannianVolume,
      geodesicBallVolume_eq_toReal_riemannianVolume]
  rw [hdiff_vol] at hvol
  exact hvol

/-- One-step Caccioppoli energy contraction across nested measurable sets `S ⊆ B`:
if `B` has finite energy `∫ x in B, (u x) ^ 2`, then
`∫ x in S, (u x) ^ 2 ≤ (1 + lam * ΔR ^ 2 / K ^ 2)⁻¹ * ∫ x in B, (u x) ^ 2`. -/
theorem caccioppoli_halfLaplaceBeltrami_step_contraction
    {η u : M → ℝ} {lam K ΔR : ℝ} {S B : Set M}
    (hη : ContMDiff I 𝓘(ℝ) 1 η) (hηc : HasCompactSupport η)
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hunonneg : ∀ x, 0 ≤ u x)
    (hlam : 0 < lam) (hsub : ∀ x, lam * u x ≤ halfLaplaceBeltrami I u x)
    (hS : MeasurableSet S) (hB : MeasurableSet B) (hSB : S ⊆ B)
    (hηS : ∀ x ∈ S, η x = 1)
    (hηA : ∀ x, x ∉ B \ S → TauCeti.Manifold.mgradient I η x = 0)
    (hK : 0 < K) (hΔR : 0 < ΔR)
    (hgrad : ∀ x ∈ B \ S, ‖TauCeti.Manifold.mgradient I η x‖ ≤ K / ΔR)
    (hB_int : IntegrableOn (fun x ↦ (u x) ^ 2) B (TauCeti.riemannianVolume I M)) :
    ∫ x in S, (u x) ^ 2 ∂TauCeti.riemannianVolume I M ≤
      (1 + lam * ΔR ^ 2 / K ^ 2)⁻¹ * ∫ x in B, (u x) ^ 2 ∂TauCeti.riemannianVolume I M := by
  have hA_int : IntegrableOn (fun x ↦ (u x) ^ 2) (B \ S) (TauCeti.riemannianVolume I M) :=
    hB_int.mono_set sdiff_subset
  have hann := caccioppoli_halfLaplaceBeltrami_annulus_le hη hηc hu hunonneg hlam hsub hS
    (hB.diff hS) hηS hηA hΔR hgrad hA_int
  rw [setIntegral_sdiff hS hB_int hSB] at hann
  set ES := ∫ x in S, (u x) ^ 2 ∂TauCeti.riemannianVolume I M
  set EB := ∫ x in B, (u x) ^ 2 ∂TauCeti.riemannianVolume I M
  set c : ℝ := lam * ΔR ^ 2 / K ^ 2
  have hc_pos : 0 < c := by positivity
  have hmul : c * ES ≤ EB - ES := by
    have h1 := mul_le_mul_of_nonneg_left hann hc_pos.le
    have hrew : c * (K ^ 2 / (lam * ΔR ^ 2) * (EB - ES)) = EB - ES := by
      dsimp only [c]; field_simp [hlam.ne', hK.ne', hΔR.ne']
    linarith
  have h1c : 0 < 1 + c := by linarith
  have hES_le : (1 + c) * ES ≤ EB := by linarith
  calc
    ES = (1 + c)⁻¹ * ((1 + c) * ES) := by field_simp [h1c.ne']
    _ ≤ (1 + c)⁻¹ * EB := mul_le_mul_of_nonneg_left hES_le (by positivity)

end AnnularCaccioppoliDecay

section GrigoryanIterativeDecay

/-- Elementary exponential comparison `(1 + x)⁻¹ ≤ exp (-min 1 x / 2)` for all `x ≥ 0`. -/
theorem inv_one_add_le_exp_neg_min_half {x : ℝ} (hx : 0 ≤ x) :
    (1 + x)⁻¹ ≤ Real.exp (-(min 1 x / 2)) := by
  by_cases hx1 : x ≤ 1
  · rw [min_eq_right hx1]
    have h1x : 0 < 1 + x := by linarith
    have hprod : 1 ≤ (1 + x) * (1 - x / 2) := by nlinarith
    have hinv : (1 + x)⁻¹ ≤ 1 - x / 2 := by
      calc
        (1 + x)⁻¹ ≤ (1 + x)⁻¹ * ((1 + x) * (1 - x / 2)) :=
            le_mul_of_one_le_right (by positivity) hprod
        _ = 1 - x / 2 := by field_simp [h1x.ne']
    exact hinv.trans (by linarith [Real.add_one_le_exp (-(x / 2))])
  · rw [min_eq_left (lt_of_not_ge hx1).le]
    have hinv : (1 + x)⁻¹ ≤ (1 / 2 : ℝ) := by
      calc
        (1 + x)⁻¹ ≤ (1 + 1 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    exact hinv.trans (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))])

/-- Clamped partial sums `∑ n < N, min 1 (c * a n)` diverge whenever `a n ≥ 0`, `0 < c`, and
`∑ n < N, a n → +∞`. -/
theorem tendsto_sum_min_one_mul_atTop {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {c : ℝ} (hc : 0 < c)
    (htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n) atTop atTop) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, min 1 (c * a n)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  by_cases htail : ∃ N₀ : ℕ, ∀ n ≥ N₀, c * a n ≤ 1
  · obtain ⟨N₀, hN₀⟩ := htail
    obtain ⟨N₁, hN₁⟩ := (tendsto_atTop_atTop.mp htend) (B / c + ∑ n ∈ Finset.range N₀, a n)
    refine ⟨max N₀ N₁, fun N hN ↦ ?_⟩
    have hN0 : N₀ ≤ N := (le_max_left N₀ N₁).trans hN
    have hsplit_a :
        ∑ n ∈ Finset.range N, a n =
          (∑ n ∈ Finset.range N₀, a n) + ∑ n ∈ Finset.Ico N₀ N, a n := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive a (Nat.zero_le N₀) hN0]
    have hsplit_m :
        ∑ n ∈ Finset.range N, min 1 (c * a n) =
          (∑ n ∈ Finset.range N₀, min 1 (c * a n)) +
            ∑ n ∈ Finset.Ico N₀ N, min 1 (c * a n) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive (fun n ↦ min 1 (c * a n)) (Nat.zero_le N₀) hN0]
    have hhead : 0 ≤ ∑ n ∈ Finset.range N₀, min 1 (c * a n) :=
      Finset.sum_nonneg fun n _ ↦ le_min zero_le_one (mul_nonneg hc.le (ha n))
    have htail_eq :
        ∑ n ∈ Finset.Ico N₀ N, min 1 (c * a n) = c * ∑ n ∈ Finset.Ico N₀ N, a n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n hn ↦ min_eq_right (hN₀ n (Finset.mem_Ico.mp hn).1)
    have hIco : B / c ≤ ∑ n ∈ Finset.Ico N₀ N, a n := by
      linarith [hN₁ N ((le_max_right N₀ N₁).trans hN)]
    have hmul : B ≤ c * ∑ n ∈ Finset.Ico N₀ N, a n := by
      calc
        B = c * (B / c) := by field_simp [hc.ne']
        _ ≤ c * ∑ n ∈ Finset.Ico N₀ N, a n := mul_le_mul_of_nonneg_left hIco hc.le
    linarith
  · push Not at htail
    obtain ⟨K, hKB⟩ := exists_nat_ge B
    suffices hnat : ∀ k : ℕ, ∃ N : ℕ, (k : ℝ) ≤ ∑ n ∈ Finset.range N, min 1 (c * a n) by
      obtain ⟨N₀, hN₀⟩ := hnat K
      refine ⟨N₀, fun N hN ↦ hKB.trans (hN₀.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hN) fun n _ _ ↦ le_min zero_le_one (mul_nonneg hc.le (ha n))))⟩
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
        obtain ⟨N, hN⟩ := ih
        obtain ⟨m, hmN, hm1⟩ := htail N
        refine ⟨m + 1, ?_⟩
        have hsplit1 :
            ∑ n ∈ Finset.range N, min 1 (c * a n) ≤
              ∑ n ∈ Finset.range m, min 1 (c * a n) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmN)
            fun n _ _ ↦ le_min zero_le_one (mul_nonneg hc.le (ha n))
        rw [Finset.sum_range_succ, min_eq_left hm1.le]
        push_cast
        linarith

/-- Finite-horizon multiplicative decay under `(1 + δ n)⁻¹` step contractions when the clamped
sums `∑ n < N, min 1 (δ n)` diverge to `+∞`. -/
theorem grigoryan_inv_one_add_family_decay
    {J : ℕ → ℕ → ℝ} {δ : ℕ → ℝ} {M : ℝ}
    (hJ0 : ∀ N, 0 ≤ J N 0) (hJM : ∀ N, J N N ≤ M)
    (hδ : ∀ n, 0 ≤ δ n)
    (hstep : ∀ N n, n < N → J N n ≤ (1 + δ n)⁻¹ * J N (n + 1))
    (htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, min 1 (δ n)) atTop atTop) :
    Tendsto (fun N : ℕ ↦ J N 0) atTop (𝓝 0) := by
  have hbound :
      ∀ N : ℕ, J N 0 ≤
        max M 0 * Real.exp (-(1 / 2 : ℝ) * ∑ n ∈ Finset.range N, min 1 (δ n)) := by
    intro N
    have hprod_le : ∀ k : ℕ, k ≤ N → J N 0 ≤ (∏ n ∈ Finset.range k, (1 + δ n)⁻¹) * J N k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
          have hprod_nonneg : 0 ≤ ∏ n ∈ Finset.range k, (1 + δ n)⁻¹ :=
            Finset.prod_nonneg fun n _ ↦ by positivity [hδ n]
          calc
            J N 0 ≤ (∏ n ∈ Finset.range k, (1 + δ n)⁻¹) * J N k := ih (Nat.le_of_succ_le hk)
            _ ≤ (∏ n ∈ Finset.range k, (1 + δ n)⁻¹) * ((1 + δ k)⁻¹ * J N (k + 1)) :=
                  mul_le_mul_of_nonneg_left (hstep N k hk) hprod_nonneg
            _ = (∏ n ∈ Finset.range (k + 1), (1 + δ n)⁻¹) * J N (k + 1) := by
                  rw [Finset.prod_range_succ]; ring
    have hN := hprod_le N le_rfl
    have hexp_prod :
        ∏ n ∈ Finset.range N, (1 + δ n)⁻¹ ≤
          Real.exp (-(1 / 2 : ℝ) * ∑ n ∈ Finset.range N, min 1 (δ n)) := by
      have hprod_le_exp :
          ∀ k : ℕ, ∏ n ∈ Finset.range k, (1 + δ n)⁻¹ ≤
            ∏ n ∈ Finset.range k, Real.exp (-(min 1 (δ n) / 2)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [Finset.prod_range_succ, Finset.prod_range_succ]
            exact mul_le_mul ih (inv_one_add_le_exp_neg_min_half (hδ k))
              (by positivity [hδ k]) (Finset.prod_nonneg fun n _ ↦ (Real.exp_pos _).le)
      calc
        ∏ n ∈ Finset.range N, (1 + δ n)⁻¹
          ≤ ∏ n ∈ Finset.range N, Real.exp (-(min 1 (δ n) / 2)) := hprod_le_exp N
        _ = Real.exp (∑ n ∈ Finset.range N, -(min 1 (δ n) / 2)) := (Real.exp_sum _ _).symm
        _ = Real.exp (-(1 / 2 : ℝ) * ∑ n ∈ Finset.range N, min 1 (δ n)) := by
              congr 1; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hJN_nonneg : 0 ≤ J N N := by
      by_contra hneg
      push Not at hneg
      have hprod_pos : 0 < ∏ n ∈ Finset.range N, (1 + δ n)⁻¹ :=
        Finset.prod_pos fun n _ ↦ by positivity [hδ n]
      linarith [hJ0 N, hN.trans_lt (mul_neg_of_pos_of_neg hprod_pos hneg)]
    calc
      J N 0 ≤ (∏ n ∈ Finset.range N, (1 + δ n)⁻¹) * J N N := hN
      _ ≤ Real.exp (-(1 / 2 : ℝ) * ∑ n ∈ Finset.range N, min 1 (δ n)) * max M 0 :=
            mul_le_mul hexp_prod ((hJM N).trans (le_max_left M 0)) hJN_nonneg
              (Real.exp_pos _).le
      _ = max M 0 * Real.exp (-(1 / 2 : ℝ) * ∑ n ∈ Finset.range N, min 1 (δ n)) := mul_comm _ _
  have hneg :
      Tendsto (fun N : ℕ ↦ -(1 / 2 : ℝ) * ∑ n ∈ Finset.range N, min 1 (δ n)) atTop atBot := by
    have hcomp :=
      tendsto_neg_atTop_atBot.comp (htend.const_mul_atTop (by positivity : (0 : ℝ) < 1 / 2))
    refine hcomp.congr fun N ↦ by dsimp only [Function.comp_def]; ring
  have htend_rhs :
      Tendsto (fun N : ℕ ↦
        max M 0 * Real.exp (-(1 / 2 : ℝ) * ∑ n ∈ Finset.range N, min 1 (δ n))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (max M 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs hJ0 hbound

/-- Single-sequence `(1 + δ n)⁻¹` decay: if `0 ≤ J n ≤ M` and `J n ≤ (1 + δ n)⁻¹ * J (n + 1)`
with `∑ n < N, min 1 (δ n) → +∞`, then `J 0 = 0`. -/
theorem grigoryan_inv_one_add_decay
    {J δ : ℕ → ℝ} {M : ℝ}
    (hJ_nonneg : ∀ n, 0 ≤ J n) (hJ_le : ∀ n, J n ≤ M) (hδ : ∀ n, 0 ≤ δ n)
    (hstep : ∀ n, J n ≤ (1 + δ n)⁻¹ * J (n + 1))
    (htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, min 1 (δ n)) atTop atTop) :
    J 0 = 0 :=
  tendsto_const_nhds_iff.mp (grigoryan_inv_one_add_family_decay (J := fun _ n ↦ J n)
    (fun _ ↦ hJ_nonneg 0) hJ_le hδ (fun _ n _ ↦ hstep n) htend)

/-- Exponential Grigor'yan time-step contraction: if `J N n ≤ exp (-c * grigoryanTimeStep V a n)
* J N (n + 1)` for `n < N`, `0 ≤ J N 0`, `J N N ≤ M`, and `∑ grigoryanTimeStep V a n → +∞`, then
`J N 0 → 0`. -/
theorem grigoryan_exp_decay_of_step_le
    {V : ℝ → ℝ} {a c M : ℝ} (ha : 0 < a) (hmono : MonotoneOn V (Ici a))
    (hpos : ∀ r ≥ a, 0 < V r)
    (htend : Tendsto (fun R : ℝ ↦ ∫ r in a..R, r / max (Real.log (V r)) 1) atTop atTop)
    (hc : 0 < c) {J : ℕ → ℕ → ℝ}
    (hJ0 : ∀ N, 0 ≤ J N 0) (hJM : ∀ N, J N N ≤ M)
    (hstep : ∀ N n, n < N → J N n ≤ Real.exp (-c * grigoryanTimeStep V a n) * J N (n + 1)) :
    Tendsto (fun N : ℕ ↦ J N 0) atTop (𝓝 0) := by
  have hsum_tend := (tendsto_sum_grigoryanTimeStep_atTop ha hmono hpos htend).2.1
  have hbound :
      ∀ N : ℕ, J N 0 ≤
        max M 0 * Real.exp (-c * ∑ n ∈ Finset.range N, grigoryanTimeStep V a n) := by
    intro N
    have hprod_le :
        ∀ k : ℕ, k ≤ N →
          J N 0 ≤ Real.exp (-c * ∑ n ∈ Finset.range k, grigoryanTimeStep V a n) * J N k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
          calc
            J N 0
              ≤ Real.exp (-c * ∑ n ∈ Finset.range k, grigoryanTimeStep V a n) * J N k :=
                  ih (Nat.le_of_succ_le hk)
            _ ≤ Real.exp (-c * ∑ n ∈ Finset.range k, grigoryanTimeStep V a n) *
                  (Real.exp (-c * grigoryanTimeStep V a k) * J N (k + 1)) :=
                  mul_le_mul_of_nonneg_left (hstep N k hk) (Real.exp_pos _).le
            _ = Real.exp (-c * ∑ n ∈ Finset.range (k + 1), grigoryanTimeStep V a n) *
                  J N (k + 1) := by
                  rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ, mul_add]
    have hN := hprod_le N le_rfl
    have hJN_nonneg : 0 ≤ J N N := by
      by_contra hneg
      push Not at hneg
      linarith [hJ0 N, hN.trans_lt (mul_neg_of_pos_of_neg (Real.exp_pos _) hneg)]
    calc
      J N 0 ≤ Real.exp (-c * ∑ n ∈ Finset.range N, grigoryanTimeStep V a n) * J N N := hN
      _ ≤ Real.exp (-c * ∑ n ∈ Finset.range N, grigoryanTimeStep V a n) * max M 0 :=
            mul_le_mul_of_nonneg_left ((hJM N).trans (le_max_left M 0)) (Real.exp_pos _).le
      _ = max M 0 * Real.exp (-c * ∑ n ∈ Finset.range N, grigoryanTimeStep V a n) := mul_comm _ _
  have hneg :
      Tendsto (fun N : ℕ ↦ -c * ∑ n ∈ Finset.range N, grigoryanTimeStep V a n) atTop atBot := by
    have hcomp := tendsto_neg_atTop_atBot.comp (hsum_tend.const_mul_atTop hc)
    refine hcomp.congr fun N ↦ by dsimp only [Function.comp_def]; ring
  have htend_rhs :
      Tendsto (fun N : ℕ ↦
        max M 0 * Real.exp (-c * ∑ n ∈ Finset.range N, grigoryanTimeStep V a n)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (max M 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs hJ0 hbound

private lemma nat_add_one_le_four_pow (n : ℕ) : (n : ℝ) + 1 ≤ (4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      push_cast; rw [pow_succ]
      linarith [show (1 : ℝ) ≤ (4 : ℝ) ^ n from one_le_pow₀ (by norm_num)]

/-- Grigor'yan iterative parabolic volume-energy decay lemma: if a positive nondecreasing profile
$V$ on $[a, \infty)$ satisfies $\int_a^\infty \frac{r}{\max(\log V(r), 1)}\,\mathrm{d}r = \infty$,
and for each $N \ge 1$ the rescaled Grigor'yan time steps
$\tau^{(N)}_n = \frac{T}{\sum_{j < N} \Delta t_{j+1}(V, a)}\,\Delta t_{n+1}(V, a)$ govern a
nonnegative sequence $J^{(N)}_n$ ($n \le N$) satisfying
$J^{(N)}_n \le J^{(N)}_{n+1} + C \frac{\tau^{(N)}_n}{(a \cdot 2^n)^2} V(a \cdot 2^{n+1})
\exp\!\left(-\frac{(a \cdot 2^n)^2}{c\,\tau^{(N)}_n}\right)$
with $J^{(N)}_N \to 0$, then $J^{(N)}_0 \to 0$ as $N \to \infty$. -/
theorem grigoryan_iterative_energy_decay
    {V : ℝ → ℝ} {a T C c : ℝ} (ha : 0 < a) (hmono : MonotoneOn V (Ici a))
    (hpos : ∀ r ≥ a, 0 < V r)
    (htend : Tendsto (fun R : ℝ ↦ ∫ r in a..R, r / max (Real.log (V r)) 1) atTop atTop)
    (hT : 0 < T) (hC : 0 ≤ C) (hc : 0 < c)
    {J : ℕ → ℕ → ℝ} (hJ0 : ∀ N, 0 ≤ J N 0)
    (hJinit : Tendsto (fun N : ℕ ↦ J N N) atTop (𝓝 0))
    (hstep : ∀ N : ℕ, 1 ≤ N → ∀ n < N,
      let S := ∑ j ∈ Finset.range N, grigoryanTimeStep V a (j + 1)
      let τ := (T / S) * grigoryanTimeStep V a (n + 1)
      J N n ≤ J N (n + 1) +
        C * (τ / (a * 2 ^ n) ^ 2) * V (a * 2 ^ (n + 1)) *
          Real.exp (-((a * 2 ^ n) ^ 2) / (c * τ))) :
    Tendsto (fun N : ℕ ↦ J N 0) atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun N ↦ ∑ j ∈ Finset.range N, grigoryanTimeStep V a (j + 1)
  let α : ℕ → ℝ := fun N ↦ T / S N
  let d : ℝ := a ^ 2 / (2 * c * T)
  have hd_pos : 0 < d := by positivity
  let r : ℝ := Real.exp (-d)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let G : ℝ := r / (1 - r)
  have hG_nonneg : 0 ≤ G := div_nonneg hr_pos.le (sub_pos.mpr hr_lt).le
  have hS_pos : ∀ N ≥ 1, 0 < S N := fun N hN ↦
    Finset.sum_pos' (fun j _ ↦ (grigoryanTimeStep_pos ha (j + 1)).le)
      ⟨0, Finset.mem_range.mpr hN, grigoryanTimeStep_pos ha 1⟩
  have hS_tend : Tendsto S atTop atTop := by
    have htot := (tendsto_sum_grigoryanTimeStep_atTop ha hmono hpos htend).2.1
    have hshift := htot.comp (tendsto_add_atTop_nat 1)
    rw [show S = fun N ↦ (∑ j ∈ Finset.range (N + 1), grigoryanTimeStep V a j) -
        grigoryanTimeStep V a 0 from funext fun N ↦ by
      dsimp only [S]; rw [Finset.sum_range_succ']; ring]
    exact tendsto_atTop_add_const_right atTop (-grigoryanTimeStep V a 0) hshift
  have hα_tend : Tendsto α atTop (𝓝 0) := by
    simpa [α, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hS_tend).const_mul T
  have hα_small : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ α N ≤ 1 / (16 * c) :=
    (eventually_ge_atTop 1).and
      (hα_tend.eventually_le_const (by positivity : (0 : ℝ) < 1 / (16 * c)))
  have hstep_bound :
      ∀ N : ℕ, 1 ≤ N → α N ≤ 1 / (16 * c) →
        J N 0 ≤ J N N + (4 * C * G) * α N * Real.exp (-(1 / (16 * c * α N))) := by
    intro N hN1 hα_le
    have hSN_pos : 0 < S N := hS_pos N hN1
    have hα_pos : 0 < α N := div_pos hT hSN_pos
    have hterm_bound :
        ∀ n ∈ Finset.range N,
          let τ := α N * grigoryanTimeStep V a (n + 1)
          C * (τ / (a * 2 ^ n) ^ 2) * V (a * 2 ^ (n + 1)) *
            Real.exp (-((a * 2 ^ n) ^ 2) / (c * τ)) ≤
            (4 * C * α N * Real.exp (-(1 / (16 * c * α N)))) * r ^ (n + 1) := by
      intro n hn
      have hdt_pos : 0 < grigoryanTimeStep V a (n + 1) := grigoryanTimeStep_pos ha (n + 1)
      have hτ_le_T : α N * grigoryanTimeStep V a (n + 1) ≤ T := by
        calc
          α N * grigoryanTimeStep V a (n + 1) ≤ α N * S N :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun j _ ↦ (grigoryanTimeStep_pos ha (j + 1)).le) hn)
                hα_pos.le
          _ = T := by dsimp only [α]; field_simp [hSN_pos.ne']
      let L : ℝ := max (Real.log (V (a * 2 ^ (n + 1)))) 1
      have hL_ge : 1 ≤ L := le_max_right _ 1
      have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge
      have hV_pos : 0 < V (a * 2 ^ (n + 1)) :=
        hpos _ (le_mul_of_one_le_right ha.le (one_le_pow₀ (by norm_num)))
      have hdt_eq : grigoryanTimeStep V a (n + 1) = 4 * (a * 2 ^ n) ^ 2 / L := by
        rw [grigoryanTimeStep_apply, show (a * 2 ^ (n + 1)) ^ 2 = 4 * (a * 2 ^ n) ^ 2 by
          rw [pow_succ]; ring]
      have hratio_le : α N * grigoryanTimeStep V a (n + 1) / (a * 2 ^ n) ^ 2 ≤ 4 * α N := by
        rw [hdt_eq, show α N * (4 * (a * 2 ^ n) ^ 2 / L) / (a * 2 ^ n) ^ 2 = 4 * α N / L by
          field_simp [ha.ne']]
        exact div_le_self (by positivity) hL_ge
      have h2 : L / (8 * c * α N) =
          (a * 2 ^ n) ^ 2 / (2 * c * (α N * grigoryanTimeStep V a (n + 1))) := by
        rw [hdt_eq]; field_simp [ha.ne', hα_pos.ne', hL_pos.ne', hc.ne']; ring
      have h3 : d * (4 : ℝ) ^ n = (a * 2 ^ n) ^ 2 / (2 * c * T) := by
        dsimp only [d]
        rw [mul_pow, ← pow_mul, show (2 : ℝ) ^ (n * 2) = (4 : ℝ) ^ n by
          rw [mul_comm, pow_mul]; norm_num]
        ring
      have hinv2 : (a * 2 ^ n) ^ 2 / (2 * c * T) ≤
          (a * 2 ^ n) ^ 2 / (2 * c * (α N * grigoryanTimeStep V a (n + 1))) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hτ_le_T (by positivity))
      have h1 :
          (a * 2 ^ n) ^ 2 / (c * (α N * grigoryanTimeStep V a (n + 1))) =
            (a * 2 ^ n) ^ 2 / (2 * c * (α N * grigoryanTimeStep V a (n + 1))) +
              (a * 2 ^ n) ^ 2 / (2 * c * (α N * grigoryanTimeStep V a (n + 1))) := by ring
      have hneg_arg :
          -((a * 2 ^ n) ^ 2) / (c * (α N * grigoryanTimeStep V a (n + 1))) =
            -((a * 2 ^ n) ^ 2 / (c * (α N * grigoryanTimeStep V a (n + 1)))) := by ring
      have hexp_arg :
          -((a * 2 ^ n) ^ 2) / (c * (α N * grigoryanTimeStep V a (n + 1))) ≤
            -(L / (8 * c * α N)) - d * (4 : ℝ) ^ n := by linarith
      have h16 : 2 ≤ 1 / (8 * c * α N) := by
        have hmul : α N * (16 * c) ≤ 1 := by
          calc
            α N * (16 * c) ≤ (1 / (16 * c)) * (16 * c) :=
                mul_le_mul_of_nonneg_right hα_le (by positivity)
            _ = 1 := by field_simp [hc.ne']
        rw [le_div_iff₀ (by positivity : 0 < 8 * c * α N)]
        linarith
      have h_arg_tot :
          Real.log (V (a * 2 ^ (n + 1))) +
              (-((a * 2 ^ n) ^ 2) / (c * (α N * grigoryanTimeStep V a (n + 1)))) ≤
            -(1 / (16 * c * α N)) + (n + 1 : ℕ) * (-d) := by
        have hlog_le : Real.log (V (a * 2 ^ (n + 1))) ≤ L := le_max_left _ 1
        have hL_two : L ≤ L / (16 * c * α N) := by
          calc
            L = L * 1 := (mul_one L).symm
            _ ≤ L * (1 / (16 * c * α N)) := mul_le_mul_of_nonneg_left (by
                have : 1 / (16 * c * α N) = (1 / 2) * (1 / (8 * c * α N)) := by ring
                linarith) hL_pos.le
            _ = L / (16 * c * α N) := by ring
        have hL_16 : 1 / (16 * c * α N) ≤ L / (16 * c * α N) :=
          div_le_div_of_nonneg_right hL_ge (by positivity)
        have hL_split : L / (8 * c * α N) = L / (16 * c * α N) + L / (16 * c * α N) := by ring
        have hdn : d * ((n : ℝ) + 1) ≤ d * (4 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (nat_add_one_le_four_pow n) hd_pos.le
        push_cast
        linarith
      have hexp_split :
          V (a * 2 ^ (n + 1)) *
              Real.exp (-((a * 2 ^ n) ^ 2) / (c * (α N * grigoryanTimeStep V a (n + 1)))) ≤
            Real.exp (-(1 / (16 * c * α N))) * r ^ (n + 1) := by
        rw [← Real.exp_log hV_pos, ← Real.exp_add]
        calc
          Real.exp (Real.log (V (a * 2 ^ (n + 1))) +
              (-((a * 2 ^ n) ^ 2) / (c * (α N * grigoryanTimeStep V a (n + 1)))))
            ≤ Real.exp (-(1 / (16 * c * α N)) + (n + 1 : ℕ) * (-d)) :=
                Real.exp_le_exp.mpr h_arg_tot
          _ = Real.exp (-(1 / (16 * c * α N))) * r ^ (n + 1) := by
                rw [Real.exp_add, Real.exp_nat_mul]
      calc
        C * ((α N * grigoryanTimeStep V a (n + 1)) / (a * 2 ^ n) ^ 2) * V (a * 2 ^ (n + 1)) *
            Real.exp (-((a * 2 ^ n) ^ 2) / (c * (α N * grigoryanTimeStep V a (n + 1))))
          = C * ((α N * grigoryanTimeStep V a (n + 1)) / (a * 2 ^ n) ^ 2) *
              (V (a * 2 ^ (n + 1)) *
                Real.exp (-((a * 2 ^ n) ^ 2) / (c * (α N * grigoryanTimeStep V a (n + 1))))) := by
              ring
        _ ≤ (C * (4 * α N)) * (Real.exp (-(1 / (16 * c * α N))) * r ^ (n + 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hratio_le hC) hexp_split
                (by positivity) (by positivity)
        _ = (4 * C * α N * Real.exp (-(1 / (16 * c * α N)))) * r ^ (n + 1) := by ring
    have htele :
        ∀ k : ℕ, k ≤ N →
          J N 0 ≤ J N k +
            ∑ n ∈ Finset.range k,
              (let τ := α N * grigoryanTimeStep V a (n + 1)
              C * (τ / (a * 2 ^ n) ^ 2) * V (a * 2 ^ (n + 1)) *
                Real.exp (-((a * 2 ^ n) ^ 2) / (c * τ))) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
          have h2 := hstep N hN1 k hk
          dsimp only at h2
          rw [Finset.sum_range_succ]
          linarith [ih (Nat.le_of_succ_le hk)]
    have hsum_r : ∑ n ∈ Finset.range N, r ^ (n + 1) ≤ G := by
      rw [show (∑ n ∈ Finset.range N, r ^ (n + 1)) = r * ∑ n ∈ Finset.range N, r ^ n by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring]
      have hgeom : ∑ n ∈ Finset.range N, r ^ n ≤ (1 - r)⁻¹ := by
        rw [geom_sum_eq hr_lt.ne, show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
          have : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt.ne
          have : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt.ne'
          field_simp; ring, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_pos.mpr hr_lt).le)
          (sub_le_self 1 (pow_nonneg hr_pos.le N))
      calc
        r * ∑ n ∈ Finset.range N, r ^ n ≤ r * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hgeom hr_pos.le
        _ = G := by dsimp only [G]; rw [div_eq_mul_inv]
    have hsum_terms :
        ∑ n ∈ Finset.range N,
            (let τ := α N * grigoryanTimeStep V a (n + 1)
            C * (τ / (a * 2 ^ n) ^ 2) * V (a * 2 ^ (n + 1)) *
              Real.exp (-((a * 2 ^ n) ^ 2) / (c * τ))) ≤
          (4 * C * G) * α N * Real.exp (-(1 / (16 * c * α N))) := by
      calc
        ∑ n ∈ Finset.range N,
            (let τ := α N * grigoryanTimeStep V a (n + 1)
            C * (τ / (a * 2 ^ n) ^ 2) * V (a * 2 ^ (n + 1)) *
              Real.exp (-((a * 2 ^ n) ^ 2) / (c * τ)))
          ≤ ∑ n ∈ Finset.range N,
              (4 * C * α N * Real.exp (-(1 / (16 * c * α N)))) * r ^ (n + 1) :=
                Finset.sum_le_sum hterm_bound
        _ = (4 * C * α N * Real.exp (-(1 / (16 * c * α N)))) *
              ∑ n ∈ Finset.range N, r ^ (n + 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ (4 * C * α N * Real.exp (-(1 / (16 * c * α N)))) * G :=
              mul_le_mul_of_nonneg_left hsum_r (by positivity)
        _ = (4 * C * G) * α N * Real.exp (-(1 / (16 * c * α N))) := by ring
    linarith [htele N le_rfl]
  have hbound_ev :
      (fun N : ℕ ↦ J N 0) ≤ᶠ[atTop]
        fun N : ℕ ↦ J N N + (4 * C * G) * α N * Real.exp (-(1 / (16 * c * α N))) :=
    hα_small.mono fun N ⟨hN1, hα_le⟩ ↦ hstep_bound N hN1 hα_le
  have hexp_ev :
      (fun N : ℕ ↦ (4 * C * G) * α N * Real.exp (-(1 / (16 * c * α N)))) ≤ᶠ[atTop]
        fun N : ℕ ↦ (64 * C * G * c) * α N ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hα_pos : 0 < α N := div_pos hT (hS_pos N hN1)
    have hinv : Real.exp (-(1 / (16 * c * α N))) ≤ 16 * c * α N := by
      have h1 : 1 / (16 * c * α N) ≤ Real.exp (1 / (16 * c * α N)) := by
        linarith [Real.add_one_le_exp (1 / (16 * c * α N))]
      rw [Real.exp_neg]
      calc
        (Real.exp (1 / (16 * c * α N)))⁻¹ ≤ (1 / (16 * c * α N))⁻¹ :=
            inv_anti₀ (by positivity) h1
        _ = 16 * c * α N := by field_simp [hc.ne', hα_pos.ne']
    calc
      (4 * C * G) * α N * Real.exp (-(1 / (16 * c * α N)))
        ≤ (4 * C * G) * α N * (16 * c * α N) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (64 * C * G * c) * α N ^ 2 := by ring
  have herr_tend :
      Tendsto (fun N : ℕ ↦ (4 * C * G) * α N * Real.exp (-(1 / (16 * c * α N)))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hα_tend.pow 2).const_mul (64 * C * G * c))
      (hα_small.mono fun N ⟨hN1, _⟩ ↦ by
        have hα_pos : 0 < α N := div_pos hT (hS_pos N hN1); positivity)
      hexp_ev
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hJinit.add herr_tend) (Eventually.of_forall hJ0) hbound_ev

/-- Vanishing of any fixed nonnegative energy bounded by a Grigor'yan iterative sequence. -/
theorem eq_zero_of_le_grigoryan_iterative_energy_decay
    {V : ℝ → ℝ} {a T C c E₀ : ℝ} (ha : 0 < a) (hmono : MonotoneOn V (Ici a))
    (hpos : ∀ r ≥ a, 0 < V r)
    (htend : Tendsto (fun R : ℝ ↦ ∫ r in a..R, r / max (Real.log (V r)) 1) atTop atTop)
    (hT : 0 < T) (hC : 0 ≤ C) (hc : 0 < c)
    {J : ℕ → ℕ → ℝ} (hE₀_nonneg : 0 ≤ E₀) (hE₀_le : ∀ N : ℕ, 1 ≤ N → E₀ ≤ J N 0)
    (hJinit : Tendsto (fun N : ℕ ↦ J N N) atTop (𝓝 0))
    (hstep : ∀ N : ℕ, 1 ≤ N → ∀ n < N,
      let S := ∑ j ∈ Finset.range N, grigoryanTimeStep V a (j + 1)
      let τ := (T / S) * grigoryanTimeStep V a (n + 1)
      J N n ≤ J N (n + 1) +
        C * (τ / (a * 2 ^ n) ^ 2) * V (a * 2 ^ (n + 1)) *
          Real.exp (-((a * 2 ^ n) ^ 2) / (c * τ))) :
    E₀ = 0 := by
  let J' : ℕ → ℕ → ℝ := fun N n ↦ if 1 ≤ N then J N n else 0
  have hJ'0 : ∀ N : ℕ, 0 ≤ J' N 0 := fun N ↦ by
    by_cases hN : 1 ≤ N
    · simp only [J', ite_eq_left_iff.mpr (fun h ↦ False.elim (h hN))]
      exact hE₀_nonneg.trans (hE₀_le N hN)
    · simp [J', hN]
  have hJ'init : Tendsto (fun N : ℕ ↦ J' N N) atTop (𝓝 0) :=
    hJinit.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by simp [J', hN])
  have hJ'step :
      ∀ N : ℕ, 1 ≤ N → ∀ n < N,
        let S := ∑ j ∈ Finset.range N, grigoryanTimeStep V a (j + 1)
        let τ := (T / S) * grigoryanTimeStep V a (n + 1)
        J' N n ≤ J' N (n + 1) +
          C * (τ / (a * 2 ^ n) ^ 2) * V (a * 2 ^ (n + 1)) *
            Real.exp (-((a * 2 ^ n) ^ 2) / (c * τ)) := fun N hN n hn ↦ by
    simpa [J', hN] using hstep N hN n hn
  have htend0 := grigoryan_iterative_energy_decay ha hmono hpos htend hT hC hc hJ'0 hJ'init hJ'step
  have hle_ev : (fun _ : ℕ ↦ E₀) ≤ᶠ[atTop] fun N : ℕ ↦ J' N 0 :=
    (eventually_ge_atTop 1).mono fun N hN ↦ by
      simp only [J', ite_eq_left_iff.mpr (fun h ↦ False.elim (h hN))]
      exact hE₀_le N hN
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend0 hle_ev) hE₀_nonneg

/-- Grigor'yan `(1 + c * grigoryanTimeStep V a n)⁻¹` decay under divergence of
`∑ grigoryanTimeStep V a n`. -/
theorem grigoryan_inv_one_add_timeStep_decay
    {V : ℝ → ℝ} {a c M : ℝ} (ha : 0 < a) (hmono : MonotoneOn V (Ici a))
    (hpos : ∀ r ≥ a, 0 < V r)
    (htend : Tendsto (fun R : ℝ ↦ ∫ r in a..R, r / max (Real.log (V r)) 1) atTop atTop)
    (hc : 0 < c) {J : ℕ → ℕ → ℝ} (hJ0 : ∀ N, 0 ≤ J N 0) (hJM : ∀ N, J N N ≤ M)
    (hstep : ∀ N n, n < N →
      J N n ≤ (1 + c * grigoryanTimeStep V a n)⁻¹ * J N (n + 1)) :
    Tendsto (fun N : ℕ ↦ J N 0) atTop (𝓝 0) :=
  grigoryan_inv_one_add_family_decay hJ0 hJM
    (fun n ↦ (mul_pos hc (grigoryanTimeStep_pos ha n)).le) hstep
    (tendsto_sum_min_one_mul_atTop
      (fun n ↦ (grigoryanTimeStep_pos ha n).le) hc
      (tendsto_sum_grigoryanTimeStep_atTop ha hmono hpos htend).2.1)

/-- Vanishing of `L²` energy on `B 0` for nonnegative `C²` Helmholtz subsolutions
$\lambda u \le \frac{1}{2}\Delta_M u$ ($\lambda > 0$) admitting a nested sequence of measurable
sets `B n` with $C^1$ compactly supported cutoffs whose gradient-step sum diverges. -/
theorem grigoryan_ball_energy_eq_zero_of_integrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {u : M → ℝ} {lam K : ℝ} {B : ℕ → Set M} {η : ℕ → M → ℝ} {ΔR : ℕ → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hunonneg : ∀ x, 0 ≤ u x)
    (hlam : 0 < lam) (hsub : ∀ x, lam * u x ≤ halfLaplaceBeltrami I u x)
    (hu_int : Integrable (fun x ↦ (u x) ^ 2) (TauCeti.riemannianVolume I M))
    (hB_meas : ∀ n, MeasurableSet (B n)) (hB_mono : ∀ n, B n ⊆ B (n + 1))
    (hη_sm : ∀ n, ContMDiff I 𝓘(ℝ) 1 (η n)) (hη_supp : ∀ n, HasCompactSupport (η n))
    (hη_one : ∀ n, ∀ x ∈ B n, η n x = 1)
    (hη_grad0 : ∀ n, ∀ x, x ∉ B (n + 1) \ B n → TauCeti.Manifold.mgradient I (η n) x = 0)
    (hK : 0 < K) (hΔR : ∀ n, 0 < ΔR n)
    (hgrad : ∀ n, ∀ x ∈ B (n + 1) \ B n,
      ‖TauCeti.Manifold.mgradient I (η n) x‖ ≤ K / ΔR n)
    (htend : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, min 1 (lam * (ΔR n) ^ 2 / K ^ 2)) atTop atTop) :
    ∫ x in B 0, (u x) ^ 2 ∂TauCeti.riemannianVolume I M = 0 := by
  let J : ℕ → ℝ := fun n ↦ ∫ x in B n, (u x) ^ 2 ∂TauCeti.riemannianVolume I M
  let δ : ℕ → ℝ := fun n ↦ lam * (ΔR n) ^ 2 / K ^ 2
  have hJ_nonneg : ∀ n, 0 ≤ J n := fun n ↦
    integral_nonneg fun x ↦ by dsimp only; exact sq_nonneg _
  have hJ_le : ∀ n, J n ≤ ∫ x, (u x) ^ 2 ∂TauCeti.riemannianVolume I M := fun n ↦
    setIntegral_le_integral hu_int (Eventually.of_forall fun x ↦ by dsimp only; exact sq_nonneg _)
  have hstep : ∀ n, J n ≤ (1 + δ n)⁻¹ * J (n + 1) := fun n ↦
    caccioppoli_halfLaplaceBeltrami_step_contraction (hη_sm n) (hη_supp n) hu hunonneg hlam hsub
      (hB_meas n) (hB_meas (n + 1)) (hB_mono n) (hη_one n) (hη_grad0 n) hK (hΔR n)
      (hgrad n) hu_int.integrableOn
  exact grigoryan_inv_one_add_decay hJ_nonneg hJ_le (fun n ↦ by dsimp only [δ]; positivity)
    hstep htend

end GrigoryanIterativeDecay

section MartingaleExhaustionNonExplosion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

private lemma integrable_onePointZeroExt_eval
    {I : ModelWithCorners ℝ E H} {M Ω : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {mΩ : MeasurableSpace Ω} {x : M} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → OnePoint M} {P : Measure Ω}
    (hX : IsExplodingRiemannianBrownianMotion I x ℱ X P)
    {χ : M → ℝ} (hχ : χ ∈ smoothCompactSupportDomain I M) (t : ℝ≥0) :
    Integrable (fun ω ↦ onePointZeroExt χ (X t ω)) P := by
  have hP := (isExplodingRiemannianBrownianMotion_iff.mp hX).1
  have hadp := (isExplodingRiemannianBrownianMotion_iff.mp hX).2.2.2.2.1
  have hχ_mem := mem_smoothCompactSupportDomain_iff.mp hχ
  obtain ⟨C, _, hC⟩ := exists_abs_onePointZeroExt_le hχ_mem.1.continuous hχ_mem.2
  exact Integrable.of_bound ((hadp hχ t).mono (ℱ.le t)).aestronglyMeasurable C
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC (X t ω))

/-- Dynkin expectation formula for zero-at-infinity smooth compactly supported test functions
under an exploding Riemannian Brownian motion:
$\int_\Omega \widetilde{\chi}(X_T(\omega))\,\mathrm{d}P(\omega) = \chi(x) +
\int_\Omega \int_0^T (\widetilde{\tfrac{1}{2}\Delta_M \chi})(X_t(\omega))
\,\mathrm{d}t\,\mathrm{d}P(\omega)$. -/
theorem integral_onePointZeroExt_eq_add_halfLaplaceBeltrami
    {I : ModelWithCorners ℝ E H} {M Ω : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {mΩ : MeasurableSpace Ω} {x : M} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → OnePoint M} {P : Measure Ω}
    (hX : IsExplodingRiemannianBrownianMotion I x ℱ X P)
    {χ : M → ℝ} (hχ : χ ∈ smoothCompactSupportDomain I M) (T : ℝ≥0) :
    ∫ ω, onePointZeroExt χ (X T ω) ∂P =
      χ x + ∫ ω, (∫ t in (0 : ℝ)..(T : ℝ),
        onePointHalfLaplaceBeltrami I (onePointZeroExt χ) (X t.toNNReal ω)) ∂P := by
  have hP := (isExplodingRiemannianBrownianMotion_iff.mp hX).1
  have h0 := (isExplodingRiemannianBrownianMotion_iff.mp hX).2.1
  have hsol := (isExplodingRiemannianBrownianMotion_iff.mp hX).2.2.2.2.2
  have hdyn := hsol.integral_comp_sub_eq ⟨χ, hχ, rfl⟩
    (integrable_onePointZeroExt_eval hX hχ T) (integrable_onePointZeroExt_eval hX hχ 0)
  have h0_eq : ∫ ω, onePointZeroExt χ (X 0 ω) ∂P = χ x := by
    have hae : (fun ω ↦ onePointZeroExt χ (X 0 ω)) =ᵐ[P] fun _ ↦ χ x :=
      h0.mono fun ω hω ↦ by dsimp only; rw [hω, onePointZeroExt_coe]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  linarith

private lemma integral_one_sub_onePointZeroExt_eq
    {I : ModelWithCorners ℝ E H} {M Ω : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {mΩ : MeasurableSpace Ω} {x : M} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → OnePoint M} {P : Measure Ω}
    (hX : IsExplodingRiemannianBrownianMotion I x ℱ X P)
    {χ : M → ℝ} (hχ : χ ∈ smoothCompactSupportDomain I M) (T : ℝ≥0) :
    ∫ ω, (1 - onePointZeroExt χ (X T ω)) ∂P =
      (1 - χ x) - ∫ ω, (∫ t in (0 : ℝ)..(T : ℝ),
        onePointHalfLaplaceBeltrami I (onePointZeroExt χ) (X t.toNNReal ω)) ∂P := by
  have hP := (isExplodingRiemannianBrownianMotion_iff.mp hX).1
  have hdyn := integral_onePointZeroExt_eq_add_halfLaplaceBeltrami hX hχ T
  rw [integral_sub (integrable_const 1) (integrable_onePointZeroExt_eval hX hχ T),
    integral_const, probReal_univ, one_smul]
  linarith

/-- Quantitative cemetery mass bound from a single smooth compactly supported cutoff `0 ≤ χ ≤ 1`:
$P\{X_T = \infty\} \le 2 \left((1 - \chi(x)) -
\int_\Omega \int_0^T (\widetilde{\tfrac{1}{2}\Delta_M \chi})(X_t)
\,\mathrm{d}t\,\mathrm{d}P\right)$. -/
theorem prob_infty_le_of_cutoff
    {I : ModelWithCorners ℝ E H} {M Ω : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {mΩ : MeasurableSpace Ω} {x : M} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → OnePoint M} {P : Measure Ω}
    (hX : IsExplodingRiemannianBrownianMotion I x ℱ X P)
    {χ : M → ℝ} (hχ : χ ∈ smoothCompactSupportDomain I M)
    (hχ_bd : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) (T : ℝ≥0) :
    (P {ω | X T ω = OnePoint.infty}).toReal ≤
      2 * ((1 - χ x) - ∫ ω, (∫ t in (0 : ℝ)..(T : ℝ),
        onePointHalfLaplaceBeltrami I (onePointZeroExt χ) (X t.toNNReal ω)) ∂P) := by
  have hP := (isExplodingRiemannianBrownianMotion_iff.mp hX).1
  have hadp := (isExplodingRiemannianBrownianMotion_iff.mp hX).2.2.2.2.1
  have hint_T := integrable_onePointZeroExt_eval hX hχ T
  have hg_nonneg : ∀ ω, 0 ≤ 1 - onePointZeroExt χ (X T ω) := fun ω ↦ by
    induction hω : X T ω using OnePoint.rec with
    | infty => rw [onePointZeroExt_infty]; norm_num
    | coe y => rw [onePointZeroExt_coe]; linarith [(hχ_bd y).2]
  have hg_meas : Measurable (fun ω ↦ 1 - onePointZeroExt χ (X T ω)) :=
    measurable_const.sub ((hadp hχ T).mono (ℱ.le T)).measurable
  let A : Set Ω := {ω | (1 / 2 : ℝ) ≤ 1 - onePointZeroExt χ (X T ω)}
  have hSA : {ω | X T ω = OnePoint.infty} ⊆ A := fun ω hω ↦ by
    change (1 / 2 : ℝ) ≤ 1 - onePointZeroExt χ (X T ω)
    rw [hω, onePointZeroExt_infty]; norm_num
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const hg_meas
  have hA_ne_top : P A ≠ ⊤ := ((measure_mono (subset_univ A)).trans_lt (measure_lt_top P univ)).ne
  have hmarkov : (1 / 2 : ℝ) * (P A).toReal ≤ ∫ ω, (1 - onePointZeroExt χ (X T ω)) ∂P := by
    have h1 : (1 / 2 : ℝ) * (P A).toReal = ∫ _ in A, (1 / 2 : ℝ) ∂P := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    have h2 : ∫ _ in A, (1 / 2 : ℝ) ∂P ≤ ∫ ω in A, (1 - onePointZeroExt χ (X T ω)) ∂P :=
      setIntegral_mono_on (integrable_const (1 / 2 : ℝ)).integrableOn
        ((integrable_const 1).sub hint_T).integrableOn hA_meas fun ω hω ↦ hω
    have h3 : ∫ ω in A, (1 - onePointZeroExt χ (X T ω)) ∂P ≤
        ∫ ω, (1 - onePointZeroExt χ (X T ω)) ∂P :=
      setIntegral_le_integral ((integrable_const 1).sub hint_T) (Eventually.of_forall hg_nonneg)
    linarith
  have hPA := ENNReal.toReal_mono hA_ne_top (measure_mono hSA)
  linarith [integral_one_sub_onePointZeroExt_eq hX hχ T]

/-- Non-explosion from martingale exhaustion bounds on absolute time integrals of
$\frac{1}{2}\Delta_M \chi_n$: if $0 \le \chi_n \le 1$ in $C^\infty_{\mathrm{c}}(M)$ satisfies
$\chi_n(x) \to 1$ and
$\int_\Omega \bigl|\int_0^T (\widetilde{\tfrac{1}{2}\Delta_M
\chi_n})(X_t)\,\mathrm{d}t\bigr|\,\mathrm{d}P \to 0$
for every $T$, then $\zeta^X = \infty$ almost surely. -/
theorem ae_explosionTime_eq_top_of_exhaustion_martingale_bound
    {I : ModelWithCorners ℝ E H} {M Ω : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {mΩ : MeasurableSpace Ω} {x : M} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → OnePoint M} {P : Measure Ω}
    (hX : IsExplodingRiemannianBrownianMotion I x ℱ X P)
    (hexh : ∃ χ : ℕ → M → ℝ,
      (∀ n : ℕ, χ n ∈ smoothCompactSupportDomain I M) ∧
      (∀ (n : ℕ) (y : M), 0 ≤ χ n y ∧ χ n y ≤ 1) ∧
      Tendsto (fun n : ℕ ↦ χ n x) atTop (𝓝 1) ∧
      ∀ T : ℝ≥0, Tendsto (fun n : ℕ ↦ ∫ ω, |∫ t in (0 : ℝ)..(T : ℝ),
        onePointHalfLaplaceBeltrami I (onePointZeroExt (χ n)) (X t.toNNReal ω)| ∂P)
        atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, explosionTime X ω = ⊤ := by
  obtain ⟨χ, hχ_dom, hχ_bd, hχ_x, hχ_gen⟩ := hexh
  refine ae_explosionTime_eq_top_of_tendsto_prob_cemetery hX ⟨χ, hχ_dom, hχ_bd, fun T ↦ ?_⟩
  have hnonneg : ∀ n : ℕ, 0 ≤ ∫ ω, (1 - onePointZeroExt (χ n) (X T ω)) ∂P := fun n ↦ by
    have hpt : ∀ ω, 0 ≤ 1 - onePointZeroExt (χ n) (X T ω) := fun ω ↦ by
      induction hω : X T ω using OnePoint.rec with
      | infty => rw [onePointZeroExt_infty]; norm_num
      | coe y => rw [onePointZeroExt_coe]; linarith [(hχ_bd n y).2]
    exact integral_nonneg hpt
  have hupper :
      ∀ n : ℕ, ∫ ω, (1 - onePointZeroExt (χ n) (X T ω)) ∂P ≤
        (1 - χ n x) + ∫ ω, |∫ t in (0 : ℝ)..(T : ℝ),
          onePointHalfLaplaceBeltrami I (onePointZeroExt (χ n)) (X t.toNNReal ω)| ∂P := by
    intro n
    have h1 :
        |∫ ω, (∫ t in (0 : ℝ)..(T : ℝ),
            onePointHalfLaplaceBeltrami I (onePointZeroExt (χ n)) (X t.toNNReal ω)) ∂P| ≤
          ∫ ω, |∫ t in (0 : ℝ)..(T : ℝ),
            onePointHalfLaplaceBeltrami I (onePointZeroExt (χ n)) (X t.toNNReal ω)| ∂P := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := P)
        (f := fun ω ↦ ∫ t in (0 : ℝ)..(T : ℝ),
          onePointHalfLaplaceBeltrami I (onePointZeroExt (χ n)) (X t.toNNReal ω))
    have hneg_le := (neg_le_abs _).trans h1
    linarith [integral_one_sub_onePointZeroExt_eq hX (hχ_dom n) T]
  have htend_rhs :
      Tendsto (fun n : ℕ ↦ (1 - χ n x) + ∫ ω, |∫ t in (0 : ℝ)..(T : ℝ),
        onePointHalfLaplaceBeltrami I (onePointZeroExt (χ n)) (X t.toNNReal ω)| ∂P)
        atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hχ_x).add (hχ_gen T)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs hnonneg hupper

/-- Non-explosion from exhaustion with integrable generator absolute time integrals:
if $0 \le \chi_n \le 1$ in $C^\infty_{\mathrm{c}}(M)$ satisfies $\chi_n(x) \to 1$ and
$\int_\Omega \int_0^T |(\widetilde{\tfrac{1}{2}\Delta_M \chi_n})(X_t)|\,\mathrm{d}t\,\mathrm{d}P \to
0$
for every $T$, then $\zeta^X = \infty$ almost surely. -/
theorem ae_explosionTime_eq_top_of_exhaustion_bound
    {I : ModelWithCorners ℝ E H} {M Ω : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {mΩ : MeasurableSpace Ω} {x : M} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → OnePoint M} {P : Measure Ω}
    (hX : IsExplodingRiemannianBrownianMotion I x ℱ X P)
    (hexh : ∃ χ : ℕ → M → ℝ,
      (∀ n : ℕ, χ n ∈ smoothCompactSupportDomain I M) ∧
      (∀ (n : ℕ) (y : M), 0 ≤ χ n y ∧ χ n y ≤ 1) ∧
      Tendsto (fun n : ℕ ↦ χ n x) atTop (𝓝 1) ∧
      (∀ (T : ℝ≥0) (n : ℕ), Integrable (fun ω ↦ (∫ t in (0 : ℝ)..(T : ℝ),
        |onePointHalfLaplaceBeltrami I (onePointZeroExt (χ n)) (X t.toNNReal ω)|)) P) ∧
      ∀ T : ℝ≥0, Tendsto (fun n : ℕ ↦ ∫ ω, (∫ t in (0 : ℝ)..(T : ℝ),
        |onePointHalfLaplaceBeltrami I (onePointZeroExt (χ n)) (X t.toNNReal ω)|) ∂P)
        atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, explosionTime X ω = ⊤ := by
  obtain ⟨χ, hχ_dom, hχ_bd, hχ_x, hG_int, hG_tend⟩ := hexh
  have hP := (isExplodingRiemannianBrownianMotion_iff.mp hX).1
  have hsol := (isExplodingRiemannianBrownianMotion_iff.mp hX).2.2.2.2.2
  refine ae_explosionTime_eq_top_of_exhaustion_martingale_bound hX
    ⟨χ, hχ_dom, hχ_bd, hχ_x, fun T ↦ ?_⟩
  have hnonneg :
      ∀ n : ℕ, 0 ≤ ∫ ω, |∫ t in (0 : ℝ)..(T : ℝ),
        onePointHalfLaplaceBeltrami I (onePointZeroExt (χ n)) (X t.toNNReal ω)| ∂P :=
    fun n ↦ integral_nonneg fun _ ↦ by dsimp only; exact abs_nonneg _
  have hle :
      ∀ n : ℕ,
        ∫ ω, |∫ t in (0 : ℝ)..(T : ℝ),
            onePointHalfLaplaceBeltrami I (onePointZeroExt (χ n)) (X t.toNNReal ω)| ∂P ≤
          ∫ ω, (∫ t in (0 : ℝ)..(T : ℝ),
            |onePointHalfLaplaceBeltrami I (onePointZeroExt (χ n)) (X t.toNNReal ω)|) ∂P := by
    intro n
    have hint_g := hsol.integrable_intervalIntegral ⟨χ n, hχ_dom n, rfl⟩
      (integrable_onePointZeroExt_eval hX (hχ_dom n) T)
      (integrable_onePointZeroExt_eval hX (hχ_dom n) 0)
    refine integral_mono hint_g.abs (hG_int T n) fun ω ↦ ?_
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := (T : ℝ))
        (f := fun t ↦ onePointHalfLaplaceBeltrami I (onePointZeroExt (χ n)) (X t.toNNReal ω))
        T.coe_nonneg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hG_tend T) hnonneg hle

/-- Non-explosion from pointwise lower bounds $-\varepsilon_n \le \frac{1}{2}\Delta_M \chi_n$
with $\varepsilon_n \to 0$ (requiring no extra integrability hypothesis). -/
theorem ae_explosionTime_eq_top_of_lower_halfLaplaceBeltrami_bound
    {I : ModelWithCorners ℝ E H} {M Ω : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {mΩ : MeasurableSpace Ω} {x : M} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → OnePoint M} {P : Measure Ω}
    (hX : IsExplodingRiemannianBrownianMotion I x ℱ X P)
    {χ : ℕ → M → ℝ} {ε : ℕ → ℝ}
    (hχ_dom : ∀ n : ℕ, χ n ∈ smoothCompactSupportDomain I M)
    (hχ_bd : ∀ (n : ℕ) (y : M), 0 ≤ χ n y ∧ χ n y ≤ 1)
    (hχ_x : Tendsto (fun n : ℕ ↦ χ n x) atTop (𝓝 1))
    (hε_nonneg : ∀ n : ℕ, 0 ≤ ε n) (hε_tend : Tendsto ε atTop (𝓝 0))
    (hlow : ∀ (n : ℕ) (y : M), -ε n ≤ halfLaplaceBeltrami I (χ n) y) :
    ∀ᵐ ω ∂P, explosionTime X ω = ⊤ := by
  have hP := (isExplodingRiemannianBrownianMotion_iff.mp hX).1
  have hsol := (isExplodingRiemannianBrownianMotion_iff.mp hX).2.2.2.2.2
  refine ae_explosionTime_eq_top_of_tendsto_prob_cemetery hX ⟨χ, hχ_dom, hχ_bd, fun T ↦ ?_⟩
  have hnonneg : ∀ n : ℕ, 0 ≤ ∫ ω, (1 - onePointZeroExt (χ n) (X T ω)) ∂P := fun n ↦ by
    have hpt : ∀ ω, 0 ≤ 1 - onePointZeroExt (χ n) (X T ω) := fun ω ↦ by
      induction hω : X T ω using OnePoint.rec with
      | infty => rw [onePointZeroExt_infty]; norm_num
      | coe y => rw [onePointZeroExt_coe]; linarith [(hχ_bd n y).2]
    exact integral_nonneg hpt
  have hupper :
      ∀ n : ℕ, ∫ ω, (1 - onePointZeroExt (χ n) (X T ω)) ∂P ≤ (1 - χ n x) + (T : ℝ) * ε n := by
    intro n
    have hint_g := hsol.integrable_intervalIntegral ⟨χ n, hχ_dom n, rfl⟩
      (integrable_onePointZeroExt_eval hX (hχ_dom n) T)
      (integrable_onePointZeroExt_eval hX (hχ_dom n) 0)
    have hae_low :
        ∀ᵐ ω ∂P, -((T : ℝ) * ε n) ≤ ∫ t in (0 : ℝ)..(T : ℝ),
          onePointHalfLaplaceBeltrami I (onePointZeroExt (χ n)) (X t.toNNReal ω) := by
      filter_upwards [hsol.intervalIntegrable ⟨χ n, hχ_dom n, rfl⟩ T] with ω hω
      have hconst : ∫ _ in (0 : ℝ)..(T : ℝ), (-ε n) = -((T : ℝ) * ε n) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on T.coe_nonneg intervalIntegrable_const hω
        fun t _ ↦ ?_
      rw [onePointHalfLaplaceBeltrami_onePointZeroExt]
      induction hz : X t.toNNReal ω using OnePoint.rec with
      | infty => rw [onePointZeroExt_infty]; linarith [hε_nonneg n]
      | coe y => rw [onePointZeroExt_coe]; exact hlow n y
    have hint_low :
        -((T : ℝ) * ε n) ≤ ∫ ω, (∫ t in (0 : ℝ)..(T : ℝ),
          onePointHalfLaplaceBeltrami I (onePointZeroExt (χ n)) (X t.toNNReal ω)) ∂P := by
      simpa [integral_const, probReal_univ] using
        integral_mono_ae (integrable_const (-((T : ℝ) * ε n))) hint_g hae_low
    linarith [integral_one_sub_onePointZeroExt_eq hX (hχ_dom n) T]
  have htend_rhs : Tendsto (fun n : ℕ ↦ (1 - χ n x) + (T : ℝ) * ε n) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hχ_x).add (hε_tend.const_mul (T : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs hnonneg hupper

/-- Non-explosion from uniform generator exhaustion bounds
$\sup_{y \in M} |\tfrac{1}{2}\Delta_M \chi_n(y)| \le \varepsilon_n \to 0$. -/
theorem ae_explosionTime_eq_top_of_uniform_halfLaplaceBeltrami_bound
    {I : ModelWithCorners ℝ E H} {M Ω : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {mΩ : MeasurableSpace Ω} {x : M} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → OnePoint M} {P : Measure Ω}
    (hX : IsExplodingRiemannianBrownianMotion I x ℱ X P)
    {χ : ℕ → M → ℝ} {ε : ℕ → ℝ}
    (hχ_dom : ∀ n : ℕ, χ n ∈ smoothCompactSupportDomain I M)
    (hχ_bd : ∀ (n : ℕ) (y : M), 0 ≤ χ n y ∧ χ n y ≤ 1)
    (hχ_x : Tendsto (fun n : ℕ ↦ χ n x) atTop (𝓝 1))
    (hε_nonneg : ∀ n : ℕ, 0 ≤ ε n) (hε_tend : Tendsto ε atTop (𝓝 0))
    (hunif : ∀ (n : ℕ) (y : M), |halfLaplaceBeltrami I (χ n) y| ≤ ε n) :
    ∀ᵐ ω ∂P, explosionTime X ω = ⊤ :=
  ae_explosionTime_eq_top_of_lower_halfLaplaceBeltrami_bound hX hχ_dom hχ_bd hχ_x hε_nonneg
    hε_tend fun n y ↦ neg_le_of_abs_le (hunif n y)

end MartingaleExhaustionNonExplosion

section SmoothCutoffAndRealWitness

/-- Smoothness of composing a `ContDiffBump` function with a `ContMDiff` map into a normed
space. -/
theorem contMDiff_smooth_bump_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [HasContDiffBump F]
    {c : F} (ψ : ContDiffBump c) {f : M → F} {n : ℕ∞}
    (hf : ContMDiff I 𝓘(ℝ, F) (n : WithTop ℕ∞) f) :
    ContMDiff I 𝓘(ℝ) (n : WithTop ℕ∞) (fun x ↦ ψ (f x)) :=
  (ψ.contDiff (n := n)).contMDiff.comp hf

/-- Membership in $C^\infty_{\mathrm{c}}(M)$ for the composition of a smooth bump with a smooth
coercive map $f : M \to F$ (whose preimage of the outer open ball lies in a compact set). -/
theorem mem_smoothCompactSupportDomain_bump_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [R1Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [HasContDiffBump F]
    {c : F} (ψ : ContDiffBump c) {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {K : Set M} (hK : IsCompact K) (hsub : ∀ x, x ∉ K → ψ.rOut ≤ dist (f x) c) :
    (fun x ↦ ψ (f x)) ∈ smoothCompactSupportDomain I M :=
  mem_smoothCompactSupportDomain_iff.mpr
    ⟨contMDiff_smooth_bump_comp ψ hf,
      HasCompactSupport.intro hK fun x hx ↦ ψ.zero_of_le_dist (hsub x hx)⟩

/-- Chain-rule formula for $\frac{1}{2}\Delta_M(\psi \circ f)$ when $\psi \in C^\infty(\mathbb{R})$
and $f \in C^2(M, \mathbb{R})$. -/
theorem halfLaplaceBeltrami_smooth_bump_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {c : ℝ} (ψ : ContDiffBump c) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    halfLaplaceBeltrami I (fun y ↦ ψ (f y)) x =
      (1 / 2 : ℝ) * (deriv ψ (f x) * TauCeti.Manifold.laplaceBeltrami I f x +
        deriv (deriv ψ) (f x) * ‖TauCeti.Manifold.mgradient I f x‖ ^ 2) := by
  rw [halfLaplaceBeltrami_apply]
  have hlb := TauCeti.Manifold.laplaceBeltrami_comp I isOpen_univ
    (ψ.contDiff (n := 2)).contDiffOn hf (fun _ ↦ mem_univ _) x
  simpa [Function.comp_def] using congrArg ((1 / 2 : ℝ) * ·) hlb

/-- Canonical smooth bump function on $\mathbb{R}$ centered at $0$ with inner radius $1$ and outer
radius $2$. -/
def euclideanRealBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

@[simp]
theorem euclideanRealBump_rIn : euclideanRealBump.rIn = 1 := by rfl

@[simp]
theorem euclideanRealBump_rOut : euclideanRealBump.rOut = 2 := by rfl

/-- Explicit smooth compactly supported cutoff exhaustion on Euclidean $\mathbb{R}$, satisfying
$\chi_n(x) = 1$ on $[-(n+1), n+1]$, $\mathrm{supp}(\chi_n) \subseteq [-2(n+1), 2(n+1)]$, and
$\|\chi_n''\|_\infty = O((n+1)^{-2})$. -/
noncomputable def euclideanRealCutoff (n : ℕ) (x : ℝ) : ℝ :=
  euclideanRealBump (((n : ℝ) + 1)⁻¹ * x)

theorem euclideanRealCutoff_nonneg (n : ℕ) (x : ℝ) : 0 ≤ euclideanRealCutoff n x := by
  dsimp only [euclideanRealCutoff]; exact euclideanRealBump.nonneg

theorem euclideanRealCutoff_le_one (n : ℕ) (x : ℝ) : euclideanRealCutoff n x ≤ 1 := by
  dsimp only [euclideanRealCutoff]; exact euclideanRealBump.le_one

theorem euclideanRealCutoff_eq_one_of_abs_le (n : ℕ) {x : ℝ} (hx : |x| ≤ (n : ℝ) + 1) :
    euclideanRealCutoff n x = 1 := by
  dsimp only [euclideanRealCutoff]
  refine euclideanRealBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < ((n : ℝ) + 1)⁻¹), euclideanRealBump_rIn]
  calc
    ((n : ℝ) + 1)⁻¹ * |x| ≤ ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

theorem euclideanRealCutoff_eq_one_of_mem_Icc (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-(n : ℝ)) (n : ℝ)) :
    euclideanRealCutoff n x = 1 :=
  euclideanRealCutoff_eq_one_of_abs_le n (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)

theorem euclideanRealCutoff_mem_smoothCompactSupportDomain (n : ℕ) :
    euclideanRealCutoff n ∈ smoothCompactSupportDomain 𝓘(ℝ, ℝ) ℝ := by
  rw [mem_smoothCompactSupportDomain_iff]
  have hlin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ ↦ ((n : ℝ) + 1)⁻¹ * x) :=
    contDiff_const.mul contDiff_id
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (euclideanRealCutoff n) := by
    unfold euclideanRealCutoff
    exact contMDiff_smooth_bump_comp euclideanRealBump hlin.contMDiff
  have hne : ((n : ℝ) + 1)⁻¹ ≠ 0 := by positivity
  have hsupp : HasCompactSupport (euclideanRealCutoff n) := by
    unfold euclideanRealCutoff
    simpa [smul_eq_mul] using euclideanRealBump.hasCompactSupport.comp_smul hne
  exact ⟨hsm, hsupp⟩

private lemma deriv_euclideanRealCutoff (n : ℕ) (x : ℝ) :
    deriv (euclideanRealCutoff n) x =
      ((n : ℝ) + 1)⁻¹ * deriv euclideanRealBump (((n : ℝ) + 1)⁻¹ * x) := by
  have hψd : DifferentiableAt ℝ (⇑euclideanRealBump) (((n : ℝ) + 1)⁻¹ * x) :=
    (euclideanRealBump.contDiff (n := 1)).differentiable one_ne_zero _
  have hlin : HasDerivAt (fun y : ℝ ↦ ((n : ℝ) + 1)⁻¹ * y) ((n : ℝ) + 1)⁻¹ x := by
    simpa using (hasDerivAt_id x).const_mul ((n : ℝ) + 1)⁻¹
  have hcomp :
      HasDerivAt (euclideanRealCutoff n)
        (deriv (⇑euclideanRealBump) (((n : ℝ) + 1)⁻¹ * x) * ((n : ℝ) + 1)⁻¹) x := by
    unfold euclideanRealCutoff
    simpa [Function.comp_def] using hψd.hasDerivAt.comp x hlin
  rw [hcomp.deriv, mul_comm]

private lemma deriv_deriv_euclideanRealCutoff (n : ℕ) (x : ℝ) :
    deriv (deriv (euclideanRealCutoff n)) x =
      ((n : ℝ) + 1)⁻¹ ^ 2 * deriv (deriv euclideanRealBump) (((n : ℝ) + 1)⁻¹ * x) := by
  have hfn :
      deriv (euclideanRealCutoff n) =
        fun y ↦ ((n : ℝ) + 1)⁻¹ * deriv euclideanRealBump (((n : ℝ) + 1)⁻¹ * y) :=
    funext (deriv_euclideanRealCutoff n)
  have hdψ1 : ContDiff ℝ 1 (deriv (⇑euclideanRealBump)) := by
    simpa using (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) (⇑euclideanRealBump) from
      euclideanRealBump.contDiff (n := 2))).2.2
  have hdψd : DifferentiableAt ℝ (deriv (⇑euclideanRealBump)) (((n : ℝ) + 1)⁻¹ * x) :=
    hdψ1.differentiable one_ne_zero _
  have hlin : HasDerivAt (fun y : ℝ ↦ ((n : ℝ) + 1)⁻¹ * y) ((n : ℝ) + 1)⁻¹ x := by
    simpa using (hasDerivAt_id x).const_mul ((n : ℝ) + 1)⁻¹
  have hcomp :
      HasDerivAt (fun y ↦ deriv (⇑euclideanRealBump) (((n : ℝ) + 1)⁻¹ * y))
        (deriv (deriv (⇑euclideanRealBump)) (((n : ℝ) + 1)⁻¹ * x) * ((n : ℝ) + 1)⁻¹) x := by
    simpa [Function.comp_def] using hdψd.hasDerivAt.comp x hlin
  have hmul :
      HasDerivAt (deriv (euclideanRealCutoff n))
        (((n : ℝ) + 1)⁻¹ *
          (deriv (deriv (⇑euclideanRealBump)) (((n : ℝ) + 1)⁻¹ * x) * ((n : ℝ) + 1)⁻¹)) x := by
    rw [hfn]; exact hcomp.const_mul ((n : ℝ) + 1)⁻¹
  rw [hmul.deriv]; ring

/-- Uniform second-derivative and generator decay bound for
`PaperLib.ProbabilityTheory.euclideanRealCutoff`: there exists $C \ge 0$ such that
$\|(\chi_n)''\|_\infty \le C / (n + 1)^2$ and
$\|\frac{1}{2}\Delta_{\mathbb{R}}\chi_n\|_\infty \le \frac{C}{2 (n + 1)^2} \to 0$. -/
theorem exists_abs_halfLaplaceBeltrami_euclideanRealCutoff_le :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (n : ℕ) (x : ℝ), |deriv (deriv (euclideanRealCutoff n)) x| ≤ C / ((n : ℝ) + 1) ^ 2) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ x : ℝ, |deriv (deriv (euclideanRealCutoff n)) x| ≤ C / (n : ℝ) ^ 2) ∧
      (∀ (n : ℕ) (x : ℝ),
        |halfLaplaceBeltrami 𝓘(ℝ, ℝ) (euclideanRealCutoff n) x| ≤ (C / 2) / ((n : ℝ) + 1) ^ 2) ∧
      Tendsto (fun n : ℕ ↦ (C / 2) / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
  have hdψ1 : ContDiff ℝ 1 (deriv (⇑euclideanRealBump)) := by
    simpa using (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) (⇑euclideanRealBump) from
      euclideanRealBump.contDiff (n := 2))).2.2
  have hddψ_cont : Continuous (deriv (deriv (⇑euclideanRealBump))) :=
    hdψ1.continuous_deriv le_rfl
  have hddψ_supp : HasCompactSupport (deriv (deriv (⇑euclideanRealBump))) :=
    euclideanRealBump.hasCompactSupport.deriv.deriv
  obtain ⟨C₀, hC₀⟩ := hddψ_supp.exists_bound_of_continuous hddψ_cont
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hddψ_bd : ∀ y : ℝ, |deriv (deriv (⇑euclideanRealBump)) y| ≤ C := fun y ↦
    (show |deriv (deriv (⇑euclideanRealBump)) y| ≤ C₀ by
      simpa [Real.norm_eq_abs] using hC₀ y).trans (le_max_left C₀ 0)
  have hsecond :
      ∀ (n : ℕ) (x : ℝ), |deriv (deriv (euclideanRealCutoff n)) x| ≤ C / ((n : ℝ) + 1) ^ 2 := by
    intro n x
    rw [deriv_deriv_euclideanRealCutoff, abs_mul, abs_of_nonneg (by positivity)]
    calc
      ((n : ℝ) + 1)⁻¹ ^ 2 * |deriv (deriv (⇑euclideanRealBump)) (((n : ℝ) + 1)⁻¹ * x)|
        ≤ ((n : ℝ) + 1)⁻¹ ^ 2 * C := mul_le_mul_of_nonneg_left (hddψ_bd _) (by positivity)
      _ = C / ((n : ℝ) + 1) ^ 2 := by rw [inv_pow, div_eq_mul_inv, mul_comm]
  refine ⟨C, hC_nonneg, hsecond, ?_, ?_, ?_⟩
  · intro n hn x
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    exact (hsecond n x).trans (div_le_div_of_nonneg_left hC_nonneg (by positivity) (by nlinarith))
  · intro n x
    have hcd2 : ContDiff ℝ 2 (euclideanRealCutoff n) :=
      contMDiff_iff_contDiff.mp ((mem_smoothCompactSupportDomain_iff.mp
        (euclideanRealCutoff_mem_smoothCompactSupportDomain n)).1.of_le (by norm_num))
    have hlb :
        halfLaplaceBeltrami 𝓘(ℝ, ℝ) (euclideanRealCutoff n) x =
          (1 / 2 : ℝ) * deriv (deriv (euclideanRealCutoff n)) x := by
      rw [halfLaplaceBeltrami_apply, TauCeti.Manifold.laplaceBeltrami_eq_laplacian hcd2 x,
        InnerProductSpace.laplacian_eq_iteratedDeriv_real,
        show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
        iteratedDeriv_zero]
    rw [hlb, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    calc
      (1 / 2 : ℝ) * |deriv (deriv (euclideanRealCutoff n)) x|
        ≤ (1 / 2 : ℝ) * (C / ((n : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left (hsecond n x) (by positivity)
      _ = (C / 2) / ((n : ℝ) + 1) ^ 2 := by ring
  · have ht2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ht2).const_mul (C / 2)

/-- Unconditional non-explosion on $\mathbb{R}$ via smooth cutoff exhaustion: every exploding
Riemannian Brownian motion on $\mathbb{R}$ started at any $x \in \mathbb{R}$ has almost surely
infinite explosion time. -/
theorem ae_explosionTime_eq_top_real
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {x : ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → OnePoint ℝ} {P : Measure Ω}
    (hX : IsExplodingRiemannianBrownianMotion 𝓘(ℝ, ℝ) x ℱ X P) :
    ∀ᵐ ω ∂P, explosionTime X ω = ⊤ := by
  obtain ⟨C, hC_nonneg, _, _, hhlb, htend⟩ := exists_abs_halfLaplaceBeltrami_euclideanRealCutoff_le
  let χ : ℕ → ℝ → ℝ := fun n y ↦ euclideanRealCutoff n (y - x)
  have hχ_dom : ∀ n : ℕ, χ n ∈ smoothCompactSupportDomain 𝓘(ℝ, ℝ) ℝ := fun n ↦ by
    have h0 := mem_smoothCompactSupportDomain_iff.mp
      (euclideanRealCutoff_mem_smoothCompactSupportDomain n)
    have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ n) :=
      (contMDiff_iff_contDiff.mp h0.1).comp (contDiff_id.sub contDiff_const)
    have hsupp : HasCompactSupport (χ n) := by
      simpa [χ, Function.comp_def] using h0.2.comp_homeomorph (Homeomorph.subRight x)
    exact mem_smoothCompactSupportDomain_iff.mpr ⟨hcd.contMDiff, hsupp⟩
  have hχ_bd : ∀ (n : ℕ) (y : ℝ), 0 ≤ χ n y ∧ χ n y ≤ 1 := fun n y ↦
    ⟨euclideanRealCutoff_nonneg n (y - x), euclideanRealCutoff_le_one n (y - x)⟩
  have hχ_x : Tendsto (fun n : ℕ ↦ χ n x) atTop (𝓝 1) := by
    have h1 : ∀ n : ℕ, χ n x = 1 := fun n ↦ by
      dsimp only [χ]; rw [sub_self]
      exact euclideanRealCutoff_eq_one_of_abs_le n (by rw [abs_zero]; positivity)
    simp_rw [h1]; exact tendsto_const_nhds
  have hunif : ∀ (n : ℕ) (y : ℝ),
      |halfLaplaceBeltrami 𝓘(ℝ, ℝ) (χ n) y| ≤ (C / 2) / ((n : ℝ) + 1) ^ 2 := by
    intro n y
    have hcd2 : ContDiff ℝ 2 (χ n) :=
      contMDiff_iff_contDiff.mp ((mem_smoothCompactSupportDomain_iff.mp (hχ_dom n)).1.of_le
        (by norm_num))
    have hcd2_base : ContDiff ℝ 2 (euclideanRealCutoff n) :=
      contMDiff_iff_contDiff.mp ((mem_smoothCompactSupportDomain_iff.mp
        (euclideanRealCutoff_mem_smoothCompactSupportDomain n)).1.of_le (by norm_num))
    have hd1 : deriv (χ n) = fun z ↦ deriv (euclideanRealCutoff n) (z - x) := by
      ext z
      have hdiff := hcd2_base.differentiable (by norm_num) (z - x)
      simpa [χ, Function.comp_def] using
        (hdiff.hasDerivAt.comp z ((hasDerivAt_id z).sub_const x)).deriv
    have hd2 : deriv (deriv (χ n)) y = deriv (deriv (euclideanRealCutoff n)) (y - x) := by
      rw [hd1]
      have hdiff1 : ContDiff ℝ 1 (deriv (euclideanRealCutoff n)) := by
        simpa using (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) _ from hcd2_base)).2.2
      have hdiff := hdiff1.differentiable one_ne_zero (y - x)
      simpa [Function.comp_def] using
        (hdiff.hasDerivAt.comp y ((hasDerivAt_id y).sub_const x)).deriv
    have hlb1 : halfLaplaceBeltrami 𝓘(ℝ, ℝ) (χ n) y = (1 / 2 : ℝ) * deriv (deriv (χ n)) y := by
      rw [halfLaplaceBeltrami_apply, TauCeti.Manifold.laplaceBeltrami_eq_laplacian hcd2 y,
        InnerProductSpace.laplacian_eq_iteratedDeriv_real,
        show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
        iteratedDeriv_zero]
    have hlb2 : halfLaplaceBeltrami 𝓘(ℝ, ℝ) (euclideanRealCutoff n) (y - x) =
        (1 / 2 : ℝ) * deriv (deriv (euclideanRealCutoff n)) (y - x) := by
      rw [halfLaplaceBeltrami_apply, TauCeti.Manifold.laplaceBeltrami_eq_laplacian hcd2_base (y -
        x),
        InnerProductSpace.laplacian_eq_iteratedDeriv_real,
        show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
        iteratedDeriv_zero]
    rw [hlb1, hd2, ← hlb2]
    exact hhlb n (y - x)
  exact ae_explosionTime_eq_top_of_uniform_halfLaplaceBeltrami_bound hX hχ_dom hχ_bd hχ_x
    (fun n ↦ div_nonneg (by linarith) (by positivity)) htend hunif

/-- Stochastic completeness of flat $\mathbb{R}$ proved unconditionally under standard Lean axioms
via Wiener-space realization and smooth cutoff exhaustion. -/
theorem isStochasticallyComplete_real : IsStochasticallyComplete 𝓘(ℝ, ℝ) ℝ := by
  rw [isStochasticallyComplete_iff]
  intro x
  let ℱ := Filtration.natural gluedWienerProcess
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
  have hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ gluedWienerProcess
      stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
      (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
  refine ⟨⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, ℱ,
    fun t ω ↦ x + gluedWienerProcess t ω,
    isRiemannianBrownianMotion_add_preBrownian x hW continuous_gluedWienerProcess⟩,
    fun P ℱ' X hX ↦ ae_explosionTime_eq_top_real hX⟩

/-- Concrete non-degenerate witness on $\mathbb{R}$ under standard Lean axioms: exhibits the
canonical Wiener exploding Riemannian Brownian motion started at $0$ (with nontrivial sample space
and unit variance at $t = 1$), the explicit smooth cutoff exhaustion
`PaperLib.ProbabilityTheory.euclideanRealCutoff` in $C^\infty_{\mathrm{c}}(\mathbb{R})$ satisfying
$\|\chi_n''\|_\infty \le C / (n + 1)^2 \to 0$, almost sure non-explosion deduced via the
exhaustion bridge, and stochastic completeness of $\mathbb{R}$. -/
private theorem witness_grigoryanParabolic_real :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (X : ℝ≥0 → Ω → OnePoint ℝ) (C : ℝ),
      Nontrivial Ω ∧
      IsProbabilityMeasure P ∧
      IsExplodingRiemannianBrownianMotion 𝓘(ℝ, ℝ) (0 : ℝ) ℱ X P ∧
      (∫ ω, ((X 1 ω).elim 0 id) ^ 2 ∂P = 1) ∧
      0 ≤ C ∧
      (∀ n : ℕ, euclideanRealCutoff n ∈ smoothCompactSupportDomain 𝓘(ℝ, ℝ) ℝ) ∧
      (∀ (n : ℕ) (y : ℝ), 0 ≤ euclideanRealCutoff n y ∧ euclideanRealCutoff n y ≤ 1) ∧
      (∀ (n : ℕ) (y : ℝ), y ∈ Icc (-(n : ℝ)) (n : ℝ) → euclideanRealCutoff n y = 1) ∧
      (∀ (n : ℕ) (y : ℝ), |deriv (deriv (euclideanRealCutoff n)) y| ≤ C / ((n : ℝ) + 1) ^ 2) ∧
      Tendsto (fun n : ℕ ↦ (C / 2) / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂P, explosionTime X ω = ⊤) ∧
      IsStochasticallyComplete 𝓘(ℝ, ℝ) ℝ := by
  obtain ⟨C, hC_nonneg, hdd, _, _, htend⟩ := exists_abs_halfLaplaceBeltrami_euclideanRealCutoff_le
  let ℱ := Filtration.natural gluedWienerProcess
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
  have hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ gluedWienerProcess
      stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
      (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
  let X : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → OnePoint ℝ :=
    fun t ω ↦ (gluedWienerProcess t ω : OnePoint ℝ)
  have hB : IsRiemannianBrownianMotion 𝓘(ℝ, ℝ) (0 : ℝ) ℱ
      gluedWienerProcess stdWienerInfinitePi :=
    isRiemannianBrownianMotion_real_of_preBrownian hW continuous_gluedWienerProcess
  have hX : IsExplodingRiemannianBrownianMotion 𝓘(ℝ, ℝ) (0 : ℝ) ℱ X stdWienerInfinitePi := by
    simpa [X] using hB.toIsExplodingRiemannianBrownianMotion
  have hvar : ∫ ω, ((X 1 ω).elim 0 id) ^ 2 ∂stdWienerInfinitePi = 1 := by
    have heq : (fun ω : ℕ → C(unitInterval, ℝ) ↦ ((X 1 ω).elim 0 id) ^ 2) =
        fun ω ↦ gluedWienerProcess 1 ω ^ 2 := by ext ω; rfl
    rw [heq]
    simpa using isPreBrownianReal_gluedWienerProcess.integral_sq_eval 1
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, ℱ, X, C,
    inferInstance, isProbabilityMeasure_stdWienerInfinitePi,
    hX, hvar, hC_nonneg, euclideanRealCutoff_mem_smoothCompactSupportDomain,
    fun n y ↦ ⟨euclideanRealCutoff_nonneg n y, euclideanRealCutoff_le_one n y⟩,
    fun n y hy ↦ euclideanRealCutoff_eq_one_of_mem_Icc n hy, hdd, htend,
    ae_explosionTime_eq_top_real hX, isStochasticallyComplete_real⟩

end SmoothCutoffAndRealWitness

end PaperLib.ProbabilityTheory
