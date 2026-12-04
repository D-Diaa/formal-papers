/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.GreenIncrements
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.HeatVolterra
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.KolmogorovPatch
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Fubini

/-!
# Whole-Line SHE Kernel Bridge, $L^2$-Continuity, and Stochastic Fubini Helpers

Provides the analytical and stochastic-integral bridge between the mild Duhamel formulation and
the Bertini–Giacomin martingale problem for the whole-line 1D multiplicative stochastic heat
equation in `ProbabilityTheory.SheCore`:

1. **Martingale, test-function, and stochastic Fubini helpers**: almost-sure congruence and
   interval restriction for `IsAeMartingaleOn`, uniform support/amplitude bounds and
   sub-exponential growth implications for compactly supported test functions and quadratic
   exponential envelopes, interval integrability and uniform amplitude preservation of
   `lineHeatPropagator`, and a stochastic Fubini bridge for jointly measurable versions
   `g x =ᵐ[μ] J (H x)`.
2. **Whole-line SHE kernel integrand `sheKernelIntegrand` and $L^2$-continuity API**:
   joint measurability, $L^2$-membership, uniform second-moment bounds, and $L^2$-continuity on
   `[0, T] × ℝ` (sub-exponential regime) and `[ε, T] × ℝ` (narrow-wedge regime) via the weighted
   Green increment estimates from `GreenIncrements`, together with slice and space-time box
   `AEStronglyMeasurable` criteria for `p ↦ toLp (J (H p))`.

## Main declarations

* Martingale, test-function, & stochastic Fubini helpers:
  `isAeMartingaleOn_congr_ae`, `isAeMartingaleOn_mono`, `compactSupport_bound_and_radius`,
  `hasSubexpGrowth_of_sq_exp`, `hasSubexpGrowth_of_compactSupport`,
  `intervalIntegrable_lineHeatPropagator_sub`, `abs_lineHeatPropagator_le`,
  `stochastic_fubini_of_ae_eq_of_aestronglyMeasurable`.
* Whole-line SHE kernel integrand & $L^2$-continuity API:
  `sheKernelIntegrand`, `sheKernelIntegrand_def`, `sheKernelIntegrand_of_mem`,
  `sheKernelIntegrand_of_not_mem`, `sheKernelIntegrand_zero_coupling`,
  `sheKernelIntegrand_zero_fun`, `measurable_sheKernelIntegrand`,
  `continuousOn_toLp_sheKernelIntegrand_subexp`,
  `continuousOn_toLp_sheKernelIntegrand_narrowWedge`,
  `aestronglyMeasurable_toLp_of_continuousOn`,
  `sheKernelIntegrand_lineNarrowWedgeCaloricPath_pos`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace ENNReal

namespace ProbabilityTheory.SheCore

/-! ### Martingale, Test-Function, and Stochastic Fubini Helpers -/

section MartingaleAndTestFunctionHelpers

/-- Almost-sure congruence of `IsAeMartingaleOn μ ℱ a b`: if $X$ is an almost-sure
$(\mathcal{F}_t, \mu)$-martingale on $[a, b]$ and $X_t = Y_t$ $\mu$-a.e. for every $t \in [a, b]$,
then $Y$ is an almost-sure $(\mathcal{F}_t, \mu)$-martingale on $[a, b]$. -/
theorem isAeMartingaleOn_congr_ae {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {a b : ℝ} {X Y : ℝ → Ω → ℝ}
    (hX : IsAeMartingaleOn μ ℱ a b X) (hXY : ∀ t ∈ Icc a b, X t =ᵐ[μ] Y t) :
    IsAeMartingaleOn μ ℱ a b Y := by
  refine ⟨fun t ht ↦ (hX.1 t ht).congr (hXY t ht), fun t ht ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · obtain ⟨Z, hZm, hXZ⟩ := hX.2.1 t ht
    exact ⟨Z, hZm, (hXY t ht).symm.trans hXZ⟩
  · exact (condExp_congr_ae (hXY t ht).symm).trans ((hX.2.2 s hs t ht hst).trans (hXY s hs))

/-- Interval restriction for `IsAeMartingaleOn`: an almost-sure $(\mathcal{F}_t, \mu)$-martingale
on $[a, b]$ restricts to an almost-sure martingale on any subinterval
$[a', b'] \subseteq [a, b]$. -/
theorem isAeMartingaleOn_mono {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {a b a' b' : ℝ} {X : ℝ → Ω → ℝ}
    (hX : IsAeMartingaleOn μ ℱ a b X) (hab : Icc a' b' ⊆ Icc a b) :
    IsAeMartingaleOn μ ℱ a' b' X :=
  ⟨fun t ht ↦ hX.1 t (hab ht), fun t ht ↦ hX.2.1 t (hab ht),
    fun s hs t ht hst ↦ hX.2.2 s (hab hs) t (hab ht) hst⟩

/-- Uniform support radius and amplitude bound for a continuous compactly supported function
$\varphi \in C_c(\mathbb{R})$. -/
theorem compactSupport_bound_and_radius {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) :
    ∃ R B : ℝ, 0 ≤ R ∧ 0 ≤ B ∧ (∀ y : ℝ, R < |y| → φ y = 0) ∧ (∀ y : ℝ, |φ y| ≤ B) := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨B₀, hB₀⟩ := hsupp.isCompact.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨max R₀ 0, max B₀ 0, le_max_right _ _, le_max_right _ _, fun y hy ↦ ?_, fun y ↦ ?_⟩
  · refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hle : |y| ≤ R₀ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR₀ hmem
    linarith [le_max_left R₀ 0]
  · by_cases hy : y ∈ tsupport φ
    · have hby : |φ y| ≤ B₀ := by simpa [Real.norm_eq_abs] using hB₀ y hy
      exact hby.trans (le_max_left B₀ 0)
    · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]; exact le_max_right B₀ 0

/-- Sub-exponential spatial growth follows from a quadratic exponential envelope
$z_0(x)^2 \le C \exp(a |x|)$ on $\mathbb{R}$. -/
theorem hasSubexpGrowth_of_sq_exp {z₀ : ℝ → ℝ} {C a : ℝ}
    (h : ∀ x : ℝ, z₀ x ^ 2 ≤ C * Real.exp (a * |x|)) : HasSubexpGrowth z₀ := by
  have hC : 0 ≤ C := by
    have h0 := h 0
    simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact (sq_nonneg _).trans h0
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, max (a / 2) 0, le_max_right _ _, fun x ↦ ?_⟩
  rw [← Real.sqrt_sq_eq_abs (z₀ x)]
  calc Real.sqrt (z₀ x ^ 2)
    _ ≤ Real.sqrt (C * Real.exp (a * |x|)) := Real.sqrt_le_sqrt (h x)
    _ = Real.sqrt C * Real.sqrt (Real.exp (a * |x|)) := Real.sqrt_mul hC _
    _ = Real.sqrt C * Real.exp (a * |x| / 2) := by rw [← Real.exp_half]
    _ ≤ Real.sqrt C * Real.exp (max (a / 2) 0 * |x|) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg C)
        rw [show a * |x| / 2 = (a / 2) * |x| by ring]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg x)

/-- Every continuous compactly supported function $\psi \in C_c(\mathbb{R})$ has sub-exponential
growth. -/
theorem hasSubexpGrowth_of_compactSupport {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) : HasSubexpGrowth ψ := by
  obtain ⟨_, B, _, hB, _, hBψ⟩ := compactSupport_bound_and_radius hψ hsupp
  exact ⟨B, hB, 0, le_rfl, fun y ↦ by simpa using hBψ y⟩

/-- Interval integrability of $s \mapsto (P_{s - r}^\alpha \psi)(y)$ on $[a, b]$ whenever
$r \le a \le b$ and $\psi \in C_c(\mathbb{R})$. -/
theorem intervalIntegrable_lineHeatPropagator_sub {α r a b : ℝ} (hra : r ≤ a) (hab : a ≤ b)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) (y : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ lineHeatPropagator α (s - r) ψ y) volume a b := by
  by_cases hα : 0 < α
  · let ψC : C(ℝ, ℝ) := ⟨ψ, hψ⟩
    have hcont : ContinuousOn (fun s : ℝ ↦ caloricFlow α ψC (s - r) y) (uIcc a b) := by
      have hmap : ContinuousOn (fun s : ℝ ↦ (s - r, y)) (uIcc a b) :=
        ((continuous_id.sub continuous_const).prodMk continuous_const).continuousOn
      refine (continuousOn_caloricFlow hα (hasSubexpGrowth_of_compactSupport hψ hsupp)).comp hmap
        fun s hs ↦ ?_
      rw [uIcc_of_le hab] at hs
      exact ⟨sub_nonneg.mpr (hra.trans hs.1), mem_univ y⟩
    have hint_cal : IntervalIntegrable (fun s : ℝ ↦ caloricFlow α ψC (s - r) y) volume a b :=
      hcont.intervalIntegrable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hint_cal ⊢
    refine hint_cal.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    exact caloricFlow_of_pos (sub_pos.mpr (hra.trans_lt hs.1)) α ψC y
  · have hzero : (fun s : ℝ ↦ lineHeatPropagator α (s - r) ψ y) = fun _ ↦ 0 := by
      ext s; rw [lineHeatPropagator_def]; simp [lineHeatKernel_of_alpha_nonpos (not_lt.mp hα)]
    rw [hzero]; exact intervalIntegrable_const

/-- Uniform $L^\infty$ contractivity of `lineHeatPropagator` on continuous compactly supported
functions: there exists $B \ge 0$ bounding both $|\psi(x)|$ and
$|(P_u^\alpha \psi)(y)|$ uniformly in $\alpha, u, y \in \mathbb{R}$. -/
theorem abs_lineHeatPropagator_le {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) :
    ∃ B ≥ (0 : ℝ), (∀ x : ℝ, |ψ x| ≤ B) ∧
      ∀ (α u y : ℝ), |lineHeatPropagator α u ψ y| ≤ B := by
  obtain ⟨_, B, _, hB, _, hBψ⟩ := compactSupport_bound_and_radius hψ hsupp
  refine ⟨B, hB, hBψ, fun α u y ↦ ?_⟩
  by_cases h : 0 < α ∧ 0 < u
  · rw [lineHeatPropagator_def]
    have hint_dom : Integrable (fun z : ℝ ↦ lineHeatKernel α u (y - z) * B) :=
      ((integrable_lineHeatKernel h.1 h.2).comp_sub_left y).mul_const B
    have hle_dom : ∀ z : ℝ, ‖lineHeatKernel α u (y - z) * ψ z‖ ≤
        lineHeatKernel α u (y - z) * B := fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left (hBψ z) (lineHeatKernel_nonneg _ _ _)
    have hint : Integrable (fun z : ℝ ↦ lineHeatKernel α u (y - z) * ψ z) := by
      refine hint_dom.mono' ?_ (.of_forall hle_dom)
      have hK_meas : Measurable (fun z : ℝ ↦ lineHeatKernel α u (y - z)) := by
        simp_rw [lineHeatKernel_of_pos h.1 h.2]; fun_prop
      exact (hK_meas.mul hψ.measurable).aestronglyMeasurable
    calc |∫ z : ℝ, lineHeatKernel α u (y - z) * ψ z|
      _ ≤ ∫ z : ℝ, ‖lineHeatKernel α u (y - z) * ψ z‖ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun z ↦ lineHeatKernel α u (y - z) * ψ z)
      _ ≤ ∫ z : ℝ, lineHeatKernel α u (y - z) * B := integral_mono hint.norm hint_dom hle_dom
      _ = (∫ z : ℝ, lineHeatKernel α u (y - z)) * B := MeasureTheory.integral_mul_const B _
      _ = B := by
          rw [integral_sub_left_eq_self (lineHeatKernel α u) volume y,
            integral_lineHeatKernel h.1 h.2, one_mul]
  · rw [lineHeatPropagator_def]
    have h0 : ∀ z : ℝ, lineHeatKernel α u (y - z) * ψ z = 0 := fun z ↦ by
      rw [lineHeatKernel_def, ite_eq_right h, zero_mul]
    simp [h0, hB]

private lemma norm_toLp_eq_sqrt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖ = Real.sqrt (∫ a, f a ^ 2 ∂ν) := by
  have hsq : ‖hf.toLp f‖ ^ 2 = ∫ a, f a ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with a ha
    rw [ha, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_sq_sub_toLp_eq_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ a, (f a - g a) ^ 2 ∂ν := by
  have hsub : hf.toLp f - hg.toLp g = (hf.sub hg).toLp (f - g) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp,
      (hf.sub hg).coeFn_toLp] with a h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
  rw [hsub, norm_toLp_eq_sqrt (hf.sub hg), Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  rfl

private lemma integral_norm_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, ‖f ω‖ ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
  have habs : MemLp (fun ω ↦ ‖f ω‖) 2 μ := hf.norm
  let ind : Lp ℝ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1 : ℝ)
  have hinner : ∫ ω, ‖f ω‖ ∂μ = ⟪ind, habs.toLp (fun ω ↦ ‖f ω‖)⟫ := by
    rw [L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ univ),
      Measure.restrict_univ]
    exact (integral_congr_ae habs.coeFn_toLp).symm
  have hind : ‖ind‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]; simp [Measure.real_def]
  have hnorm : ‖habs.toLp (fun ω ↦ ‖f ω‖)‖ = Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
    rw [norm_toLp_eq_sqrt habs]
    congr 1; exact integral_congr_ae (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
  calc ∫ ω, ‖f ω‖ ∂μ
    _ = ⟪ind, habs.toLp (fun ω ↦ ‖f ω‖)⟫ := hinner
    _ ≤ ‖ind‖ * ‖habs.toLp (fun ω ↦ ‖f ω‖)‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ = Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by rw [hind, one_mul, hnorm]

/-- **Stochastic Fubini bridge for jointly measurable versions**: given a $\sigma$-finite parameter
space `(α, ν)`, a jointly measurable predictable family `H : α → ℝ × ℝ → Ω → ℝ` with integrable
$L^2$ norm, an `Lp ℝ 2 μ`-valued a.e. strongly measurable map `x ↦ toLp (J (H x))`, and a jointly
measurable family `g : α → Ω → ℝ` satisfying `g x =ᵐ[μ] J (H x)` for $\nu$-a.e. $x$, the Bochner
integral `fun z om ↦ ∫ x, H x z om ∂ν` is predictable and
`(fun om ↦ ∫ x, g x om ∂ν) =ᵐ[μ] J (fun z om ↦ ∫ x, H x z om ∂ν)`. -/
theorem stochastic_fubini_of_ae_eq_of_aestronglyMeasurable
    {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]
    {ν : Measure α} [SigmaFinite ν]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H : α → ℝ × ℝ → Ω → ℝ}
    (hH : ∀ x : α, IsLinePredictableWalshIntegrand μ ℱ T (H x))
    (hH_meas : AEStronglyMeasurable (fun q : α × ((ℝ × ℝ) × Ω) ↦ H q.1 q.2.1 q.2.2)
      (ν.prod (posHalfLineSpaceTimeMeasure.prod μ)))
    (hH_int : Integrable (fun x : α ↦
      Real.sqrt (∫ q, H x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ))) ν)
    (hJH_asm : AEStronglyMeasurable
      (fun x : α ↦ (hJ.isometry (H x) (hH x)).1.toLp (J (H x))) ν)
    {g : α → Ω → ℝ}
    (hg_meas : AEStronglyMeasurable (fun q : α × Ω ↦ g q.1 q.2) (ν.prod μ))
    (hg_eq : ∀ᵐ x ∂ν, g x =ᵐ[μ] J (H x)) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z om ↦ ∫ x, H x z om ∂ν) ∧
      (fun om ↦ ∫ x, g x om ∂ν) =ᵐ[μ] J (fun z om ↦ ∫ x, H x z om ∂ν) := by
  have _ : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨hpred, hlp⟩ := IsLineWalshIntegralFor.stochastic_fubini_lp hJ hH hH_meas hH_int
  let u : α → Lp ℝ 2 μ := fun x ↦ (hJ.isometry (H x) (hH x)).1.toLp (J (H x))
  have hu_norm : ∀ x : α, ‖u x‖ =
      Real.sqrt (∫ q, H x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ)) := fun x ↦ by
    dsimp only [u]
    rw [norm_toLp_eq_sqrt (hJ.isometry (H x) (hH x)).1, (hJ.isometry (H x) (hH x)).2.2]
  have hu_int : Integrable u ν := by
    refine ⟨hJH_asm, ?_⟩
    change ∫⁻ x, ‖u x‖ₑ ∂ν < ∞
    have heq : (fun x : α ↦ ‖u x‖ₑ) = fun x ↦
        ‖Real.sqrt (∫ q, H x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ))‖ₑ :=
      funext fun x ↦ by rw [← eNorm_norm, hu_norm x, Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)]
    rw [heq]; exact hH_int.hasFiniteIntegral
  have hg_prod_int : Integrable (fun q : α × Ω ↦ g q.1 q.2) (ν.prod μ) := by
    refine (integrable_prod_iff hg_meas).mpr ⟨?_, ?_⟩
    · filter_upwards [hg_eq] with x hx
      exact ((hJ.isometry (H x) (hH x)).1.ae_eq hx.symm).integrable one_le_two
    · refine hH_int.mono' hg_meas.norm.integral_prod_right' ?_
      filter_upwards [hg_eq] with x hx
      have hgx : MemLp (g x) 2 μ := (hJ.isometry (H x) (hH x)).1.ae_eq hx.symm
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ ω, ‖g x ω‖ ∂μ
        _ ≤ Real.sqrt (∫ ω, (g x ω) ^ 2 ∂μ) := integral_norm_le_sqrt_integral_sq hgx
        _ = Real.sqrt (∫ ω, (J (H x) ω) ^ 2 ∂μ) := by
            congr 1; exact integral_congr_ae (hx.mono fun ω hω ↦ by dsimp only; rw [hω])
        _ = Real.sqrt (∫ q, H x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ)) := by
            rw [(hJ.isometry (H x) (hH x)).2.2]
  let U : Lp ℝ 2 μ := ∫ x, u x ∂ν
  have hae_U : (U : Ω → ℝ) =ᵐ[μ] (fun om ↦ ∫ x, g x om ∂ν) := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq (U : Ω → ℝ) (fun om ↦ ∫ x, g x om ∂ν)
      ((Lp.memLp U).integrable one_le_two) hg_prod_int.integral_prod_right fun S hS _ ↦ ?_
    let L : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ (indicatorConstLp 2 hS (measure_ne_top μ S) (1 : ℝ))
    have hL_apply : ∀ w : Lp ℝ 2 μ, L w = ∫ om in S, (w : Ω → ℝ) om ∂μ := fun w ↦ by
      change ⟪indicatorConstLp 2 hS (measure_ne_top μ S) (1 : ℝ), w⟫ = _
      exact L2.inner_indicatorConstLp_one hS (measure_ne_top μ S) w
    have hL_comm : L U = ∫ x, L (u x) ∂ν := (ContinuousLinearMap.integral_comp_comm L hu_int).symm
    have hswap := integral_integral_swap
      (hg_prod_int.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := S))))
    rw [← hL_apply U, hL_comm]
    refine (integral_congr_ae ?_).trans hswap
    filter_upwards [hg_eq] with x hx
    rw [hL_apply (u x)]
    exact integral_congr_ae (((hJ.isometry (H x) (hH x)).1.coeFn_toLp.trans hx.symm).restrict)
  exact ⟨hpred, hae_U.symm.trans hlp⟩

end MartingaleAndTestFunctionHelpers

/-! ### `sheKernelIntegrand` and Its $L^2$-Continuity and Measurability API -/

section SheKernelIntegrand

/-- Whole-line SHE mild kernel integrand weighted by a spatial test function $\psi$:
for $p = (t, x)$ and $sz = (r, y)$, evaluates to
$\lambda \psi(x) G_\alpha(t - r, x - y) Z(r, y)$ when $t \in (0, T]$ and $0 < r \le t$, and $0$
otherwise. -/
noncomputable def sheKernelIntegrand {Ω : Type*} {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (ψ : ℝ → ℝ) (p : ℝ × ℝ) (sz : ℝ × ℝ) (om : Ω) : ℝ :=
  if h : p.1 ∈ Ioc (0 : ℝ) T ∧ 0 < sz.1 ∧ sz.1 ≤ p.1 then
    lam * ψ p.2 * lineHeatKernel α (p.1 - sz.1) (p.2 - sz.2) *
      Z om ⟨sz.1, ⟨h.2.1, h.2.2.trans h.1.2⟩⟩ sz.2
  else 0

/-- Definitional formula for `sheKernelIntegrand`. -/
lemma sheKernelIntegrand_def {Ω : Type*} {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (ψ : ℝ → ℝ) (p sz : ℝ × ℝ) (om : Ω) :
    sheKernelIntegrand α lam Z ψ p sz om =
      if h : p.1 ∈ Ioc (0 : ℝ) T ∧ 0 < sz.1 ∧ sz.1 ≤ p.1 then
        lam * ψ p.2 * lineHeatKernel α (p.1 - sz.1) (p.2 - sz.2) *
          Z om ⟨sz.1, ⟨h.2.1, h.2.2.trans h.1.2⟩⟩ sz.2
      else 0 := rfl

/-- Evaluation of `sheKernelIntegrand` inside the active causal triangle
$t \in (0, T]$ and $0 < r \le t$. -/
@[simp, grind =] lemma sheKernelIntegrand_of_mem {Ω : Type*} {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (ψ : ℝ → ℝ) {p sz : ℝ × ℝ}
    (h : p.1 ∈ Ioc (0 : ℝ) T ∧ 0 < sz.1 ∧ sz.1 ≤ p.1) (om : Ω) :
    sheKernelIntegrand α lam Z ψ p sz om =
      lam * ψ p.2 * lineHeatKernel α (p.1 - sz.1) (p.2 - sz.2) *
        Z om ⟨sz.1, ⟨h.2.1, h.2.2.trans h.1.2⟩⟩ sz.2 :=
  dite_eq_left h

/-- Vanishing of `sheKernelIntegrand` outside the active causal triangle. -/
lemma sheKernelIntegrand_of_not_mem {Ω : Type*} {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (ψ : ℝ → ℝ) {p sz : ℝ × ℝ}
    (h : ¬ (p.1 ∈ Ioc (0 : ℝ) T ∧ 0 < sz.1 ∧ sz.1 ≤ p.1)) (om : Ω) :
    sheKernelIntegrand α lam Z ψ p sz om = 0 :=
  dite_eq_right h

/-- `sheKernelIntegrand` vanishes when the coupling parameter $\lambda = 0$. -/
@[simp, grind =] lemma sheKernelIntegrand_zero_coupling {Ω : Type*} {T : ℝ} (α : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (ψ : ℝ → ℝ) (p sz : ℝ × ℝ) (om : Ω) :
    sheKernelIntegrand α 0 Z ψ p sz om = 0 := by simp [sheKernelIntegrand_def]

/-- `sheKernelIntegrand` vanishes when the test weight $\psi = 0$. -/
@[simp, grind =] lemma sheKernelIntegrand_zero_fun {Ω : Type*} {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (p sz : ℝ × ℝ) (om : Ω) :
    sheKernelIntegrand α lam Z 0 p sz om = 0 := by simp [sheKernelIntegrand_def]

private noncomputable def sheDetKernel (T α lam : ℝ) (ψ : ℝ → ℝ) (p sz : ℝ × ℝ) : ℝ :=
  if p.1 ∈ Ioc (0 : ℝ) T ∧ 0 < sz.1 ∧ sz.1 ≤ p.1 then
    lam * ψ p.2 * lineHeatKernel α (p.1 - sz.1) (p.2 - sz.2)
  else 0

private lemma sheKernelIntegrand_eq_det_mul {Ω : Type*} {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (ψ : ℝ → ℝ) (p sz : ℝ × ℝ) (om : Ω) :
    sheKernelIntegrand α lam Z ψ p sz om =
      sheDetKernel T α lam ψ p sz *
        (if h : sz.1 ∈ Ioc (0 : ℝ) T then Z om ⟨sz.1, h⟩ sz.2 else 0) := by
  by_cases h : p.1 ∈ Ioc (0 : ℝ) T ∧ 0 < sz.1 ∧ sz.1 ≤ p.1
  · have hs : sz.1 ∈ Ioc (0 : ℝ) T := ⟨h.2.1, h.2.2.trans h.1.2⟩
    rw [sheKernelIntegrand_of_mem _ _ _ _ h]; dsimp only [sheDetKernel]
    rw [ite_eq_left h, dite_eq_left hs]
  · rw [sheKernelIntegrand_of_not_mem _ _ _ _ h]; dsimp only [sheDetKernel]
    rw [ite_eq_right h, zero_mul]

private lemma sheKernelIntegrand_eq_mul_one {Ω : Type*} {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (ψ : ℝ → ℝ) (p sz : ℝ × ℝ) (om : Ω) :
    sheKernelIntegrand α lam Z ψ p sz om =
      ψ p.2 * sheKernelIntegrand α lam Z (fun _ ↦ 1) p sz om := by
  by_cases h : p.1 ∈ Ioc (0 : ℝ) T ∧ 0 < sz.1 ∧ sz.1 ≤ p.1
  · simp only [sheKernelIntegrand_of_mem _ _ _ _ h]; ring
  · simp [sheKernelIntegrand_of_not_mem _ _ _ _ h]

private lemma measurable_lineHeatKernel_bridge (α : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ lineHeatKernel α p.1 p.2) := by
  simp_rw [lineHeatKernel_def]
  by_cases hα : 0 < α
  · have hs : MeasurableSet {p : ℝ × ℝ | 0 < α ∧ 0 < p.1} := by
      simp only [hα, true_and]; exact measurableSet_lt measurable_const measurable_fst
    exact Measurable.ite hs (by fun_prop) measurable_const
  · simp [hα]

private lemma measurable_sheDetKernel_joint (T α lam : ℝ) {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ sheDetKernel T α lam ψ q.1 q.2) := by
  have hset : MeasurableSet
      {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1.1 ∈ Ioc (0 : ℝ) T ∧ 0 < q.2.1 ∧ q.2.1 ≤ q.1.1} :=
    (measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)).inter
      ((measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
        (measurableSet_le (measurable_fst.comp measurable_snd)
          (measurable_fst.comp measurable_fst)))
  have hK : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      lineHeatKernel α (q.1.1 - q.2.1) (q.1.2 - q.2.2)) :=
    (measurable_lineHeatKernel_bridge α).comp
      (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))
  exact Measurable.ite hset
    ((measurable_const.mul (hψ.comp (measurable_snd.comp measurable_fst))).mul hK)
    measurable_const

private lemma measurable_sheDetKernel_slice (T α lam : ℝ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (p : ℝ × ℝ) : Measurable (sheDetKernel T α lam ψ p) :=
  (measurable_sheDetKernel_joint T α lam hψ).comp (measurable_const.prodMk measurable_id)

/-- Joint measurability of `(p, (sz, om)) ↦ sheKernelIntegrand α lam Z ψ p sz om` for any
measurable `Z : Ω → C(Ioc 0 T, C(ℝ, ℝ))` and measurable `ψ : ℝ → ℝ`. -/
theorem measurable_sheKernelIntegrand {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (α lam : ℝ)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    Measurable (fun q : (ℝ × ℝ) × ((ℝ × ℝ) × Ω) ↦
      sheKernelIntegrand α lam Z ψ q.1 q.2.1 q.2.2) := by
  have heq : (fun q : (ℝ × ℝ) × ((ℝ × ℝ) × Ω) ↦
        sheKernelIntegrand α lam Z ψ q.1 q.2.1 q.2.2) =
      fun q ↦ sheDetKernel T α lam ψ q.1 q.2.1 *
        (if h : q.2.1.1 ∈ Ioc (0 : ℝ) T then Z q.2.2 ⟨q.2.1.1, h⟩ q.2.1.2 else 0) :=
    funext fun q ↦ sheKernelIntegrand_eq_det_mul α lam Z ψ q.1 q.2.1 q.2.2
  rw [heq]
  exact ((measurable_sheDetKernel_joint T α lam hψ).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    ((measurable_uncurry_eval_Ioc hZ).comp measurable_snd)

private lemma lintegral_enorm_sq_mul_eval_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SigmaFinite μ] {T C : ℝ} (hC : 0 ≤ C)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z)
    {w : ℝ → ℝ → ℝ} (hw : Measurable (Function.uncurry w))
    (hZ_bound : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧ ∫ om, (Z om s y) ^ 2 ∂μ ≤ C * w s.1 y)
    {K : ℝ × ℝ → ℝ} (hK : Measurable K) :
    ∫⁻ q, ‖K q.1 * (if h : q.1.1 ∈ Ioc (0 : ℝ) T then Z q.2 ⟨q.1.1, h⟩ q.1.2 else 0)‖ₑ ^ (2 : ℝ)
        ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤
      ENNReal.ofReal C *
        ∫⁻ r in Ioc (0 : ℝ) T, ∫⁻ y : ℝ, ENNReal.ofReal (K (r, y) ^ 2 * w r y) := by
  let F : (ℝ × ℝ) × Ω → ℝ := fun q ↦
    K q.1 * (if h : q.1.1 ∈ Ioc (0 : ℝ) T then Z q.2 ⟨q.1.1, h⟩ q.1.2 else 0)
  have hF_meas : Measurable F := (hK.comp measurable_fst).mul (measurable_uncurry_eval_Ioc hZ)
  change ∫⁻ q, ‖F q‖ₑ ^ (2 : ℝ) ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤ _
  rw [lintegral_prod _ (hF_meas.eNorm.pow_const (2 : ℝ)).aemeasurable]
  have hinner : ∀ sz : ℝ × ℝ, ∫⁻ om, ‖F (sz, om)‖ₑ ^ (2 : ℝ) ∂μ ≤
      if sz.1 ∈ Ioc (0 : ℝ) T then
        ENNReal.ofReal C * ENNReal.ofReal (K sz ^ 2 * w sz.1 sz.2)
      else 0 := fun sz ↦ by
    by_cases hs : sz.1 ∈ Ioc (0 : ℝ) T
    · rw [ite_eq_left hs]
      have hZ_lp := (hZ_bound ⟨sz.1, hs⟩ sz.2).1
      have hZ_le := (hZ_bound ⟨sz.1, hs⟩ sz.2).2
      have hrew : ∀ om : Ω, ‖F (sz, om)‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (K sz ^ 2) * ENNReal.ofReal ((Z om ⟨sz.1, hs⟩ sz.2) ^ 2) := fun om ↦ by
        simp only [F, hs, ↓reduceDIte, ENNReal.rpow_two, eNorm_mul, mul_pow,
          Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      simp_rw [hrew]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hZ_lp.integrable_sq (.of_forall fun _ ↦ sq_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (by
        have := mul_le_mul_of_nonneg_left hZ_le (sq_nonneg (K sz)); linarith)
    · rw [ite_eq_right hs]
      simp only [F, dite_eq_right hs, mul_zero, eNorm_zero, ENNReal.rpow_two, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, lintegral_zero, le_rfl]
  refine (lintegral_mono hinner).trans ?_
  have hprod_meas : Measurable (fun sz : ℝ × ℝ ↦
      if sz.1 ∈ Ioc (0 : ℝ) T then
        ENNReal.ofReal C * ENNReal.ofReal (K sz ^ 2 * w sz.1 sz.2)
      else 0) :=
    Measurable.ite (measurableSet_Ioc.preimage measurable_fst)
      (measurable_const.mul (ENNReal.measurable_ofReal.comp ((hK.pow_const 2).mul hw)))
      measurable_const
  rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod _ hprod_meas.aemeasurable]
  have hstep : ∀ r : ℝ, (∫⁻ y : ℝ,
      if r ∈ Ioc (0 : ℝ) T then
        ENNReal.ofReal C * ENNReal.ofReal (K (r, y) ^ 2 * w r y)
      else 0) =
      (Ioc (0 : ℝ) T).indicator (fun r' ↦
        ENNReal.ofReal C * ∫⁻ y : ℝ, ENNReal.ofReal (K (r', y) ^ 2 * w r' y)) r := fun r ↦ by
    by_cases hr : r ∈ Ioc (0 : ℝ) T
    · simp [hr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · simp [hr]
  simp_rw [hstep]
  rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma memLp_and_integral_sq_of_lintegral_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {F : α → ℝ} {B : ℝ} (hF : Measurable F) (hB : 0 ≤ B)
    (hle : ∫⁻ a, ‖F a‖ₑ ^ (2 : ℝ) ∂ν ≤ ENNReal.ofReal B) :
    MemLp F 2 ν ∧ ∫ a, F a ^ 2 ∂ν ≤ B := by
  have hMem : MemLp F 2 ν := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
      hF.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat] using hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hMem, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB,
    ofReal_integral_eq_lintegral_ofReal hMem.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
  have heq : (fun a ↦ ENNReal.ofReal (F a ^ 2)) = fun a ↦ ‖F a‖ₑ ^ (2 : ℝ) := funext fun a ↦ by
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [heq]; exact hle

private lemma lintegral_Ioc_scaled_ofReal {a b lam : ℝ} {K : ℝ × ℝ → ℝ} {g w : ℝ → ℝ → ℝ}
    (hw_nn : ∀ r y : ℝ, 0 ≤ w r y)
    (hK_eq : ∀ r ∈ Ioc a b, ∀ y : ℝ, K (r, y) = lam * g r y)
    (hy : ∀ r ∈ Ioo a b, Integrable (fun y : ℝ ↦ g r y ^ 2 * w r y))
    (hint : IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ, g r y ^ 2 * w r y) (Ioc a b)) :
    ∫⁻ r in Ioc a b, ∫⁻ y : ℝ, ENNReal.ofReal (K (r, y) ^ 2 * w r y) =
      ENNReal.ofReal (lam ^ 2) *
        ENNReal.ofReal (∫ r in Ioc a b, ∫ y : ℝ, g r y ^ 2 * w r y) := by
  have hIoo : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc a b)), r ∈ Ioo a b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton b))] with r hr hne
    exact ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
  have hcongr : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc a b)),
      (∫⁻ y : ℝ, ENNReal.ofReal (K (r, y) ^ 2 * w r y)) =
        ENNReal.ofReal (lam ^ 2) * ENNReal.ofReal (∫ y : ℝ, g r y ^ 2 * w r y) := by
    filter_upwards [hIoo] with r hr
    have hK_r : ∀ y : ℝ, ENNReal.ofReal (K (r, y) ^ 2 * w r y) =
        ENNReal.ofReal (lam ^ 2) * ENNReal.ofReal (g r y ^ 2 * w r y) := fun y ↦ by
      rw [hK_eq r (Ioo_subset_Ioc_self hr) y, mul_pow, mul_assoc, ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [hK_r]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ofReal_integral_eq_lintegral_ofReal (hy r hr)
        (.of_forall fun y ↦ mul_nonneg (sq_nonneg _) (hw_nn r y))]
  rw [lintegral_congr_ae hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (hIoo.mono fun r _ ↦ integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hw_nn r y))]

private lemma lintegral_Ioc_eq_zero_of_kernel_zero {a b : ℝ} {K : ℝ × ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hK : Measurable K) (hw : Measurable (Function.uncurry w))
    (hK0 : ∀ r ∈ Ioc a b, ∀ y : ℝ, K (r, y) = 0) :
    ∫⁻ r in Ioc a b, ∫⁻ y : ℝ, ENNReal.ofReal (K (r, y) ^ 2 * w r y) = 0 := by
  refine (lintegral_eq_zero_iff' ?_).mpr ?_
  · exact ((ENNReal.measurable_ofReal.comp
      ((hK.pow_const 2).mul hw)).lintegral_prod_right').aemeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp [hK0 r hr]

private lemma memLp_and_integral_sq_sheKernelIntegrand_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {T α lam C : ℝ} (hC : 0 ≤ C) {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z)
    {w : ℝ → ℝ → ℝ} (hw : Measurable (Function.uncurry w)) (hw_nn : ∀ r y : ℝ, 0 ≤ w r y)
    (hZ_bound : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧ ∫ om, (Z om s y) ^ 2 ∂μ ≤ C * w s.1 y)
    (p : ℝ × ℝ) (hp : p.1 ∈ Ioc (0 : ℝ) T)
    (hy : ∀ r ∈ Ioo (0 : ℝ) p.1,
      Integrable (fun y : ℝ ↦ lineHeatKernel α (p.1 - r) (p.2 - y) ^ 2 * w r y))
    (hi : IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
      lineHeatKernel α (p.1 - r) (p.2 - y) ^ 2 * w r y) (Ioc 0 p.1)) :
    MemLp (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p)) 2
      (posHalfLineSpaceTimeMeasure.prod μ) ∧
    ∫ q, (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p) q) ^ 2
      ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤
      lam ^ 2 * C * ∫ r in Ioc (0 : ℝ) p.1, ∫ y : ℝ,
        lineHeatKernel α (p.1 - r) (p.2 - y) ^ 2 * w r y := by
  let K := sheDetKernel T α lam (fun _ ↦ 1) p
  have hK : Measurable K := measurable_sheDetKernel_slice T α lam measurable_const p
  let F : (ℝ × ℝ) × Ω → ℝ := fun q ↦
    K q.1 * (if h : q.1.1 ∈ Ioc (0 : ℝ) T then Z q.2 ⟨q.1.1, h⟩ q.1.2 else 0)
  have hFeq : Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p) = F := by
    ext ⟨sz, om⟩; exact sheKernelIntegrand_eq_det_mul α lam Z (fun _ ↦ 1) p sz om
  have hB_nn : 0 ≤ lam ^ 2 * C * ∫ r in Ioc (0 : ℝ) p.1, ∫ y : ℝ,
      lineHeatKernel α (p.1 - r) (p.2 - y) ^ 2 * w r y :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hC) (setIntegral_nonneg measurableSet_Ioc fun r _ ↦
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hw_nn r y))
  have hle : ∫⁻ q, ‖F q‖ₑ ^ (2 : ℝ) ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤
      ENNReal.ofReal (lam ^ 2 * C * ∫ r in Ioc (0 : ℝ) p.1, ∫ y : ℝ,
        lineHeatKernel α (p.1 - r) (p.2 - y) ^ 2 * w r y) := by
    refine (lintegral_enorm_sq_mul_eval_le hC hZ hw hZ_bound hK).trans ?_
    rw [← Ioc_union_Ioc_eq_Ioc hp.1.le hp.2,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      lintegral_Ioc_scaled_ofReal hw_nn
        (fun r hr y ↦ by dsimp only [K, sheDetKernel]; rw [ite_eq_left ⟨hp, hr.1, hr.2⟩, mul_one])
        hy hi,
      lintegral_Ioc_eq_zero_of_kernel_zero hK hw fun r hr y ↦ by
        dsimp only [K, sheDetKernel]; exact ite_eq_right fun h ↦ not_le.mpr hr.1 h.2.2,
      add_zero, ← mul_assoc, ← ENNReal.ofReal_mul hC,
      ← ENNReal.ofReal_mul (mul_nonneg hC (sq_nonneg _)), mul_comm C (lam ^ 2)]
  rw [hFeq]
  exact memLp_and_integral_sq_of_lintegral_le
    ((hK.comp measurable_fst).mul (measurable_uncurry_eval_Ioc hZ)) hB_nn hle

private lemma norm_sq_sub_time_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {T α lam C : ℝ} (hC : 0 ≤ C) {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z)
    {w : ℝ → ℝ → ℝ} (hw : Measurable (Function.uncurry w)) (hw_nn : ∀ r y : ℝ, 0 ≤ w r y)
    (hZ_bound : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧ ∫ om, (Z om s y) ^ 2 ∂μ ≤ C * w s.1 y)
    (hMem1 : ∀ p : ℝ × ℝ, MemLp (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p)) 2
      (posHalfLineSpaceTimeMeasure.prod μ))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (x : ℝ)
    (hy1 : ∀ r ∈ Ioo (0 : ℝ) s,
      Integrable (fun y : ℝ ↦
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) ^ 2 * w r y))
    (hi1 : IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
      (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) ^ 2 * w r y) (Ioc 0 s))
    (hy2 : ∀ r ∈ Ioo s t,
      Integrable (fun y : ℝ ↦ lineHeatKernel α (t - r) (x - y) ^ 2 * w r y))
    (hi2 : IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
      lineHeatKernel α (t - r) (x - y) ^ 2 * w r y) (Ioc s t)) :
    ‖(hMem1 (t, x)).toLp (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) (t, x))) -
      (hMem1 (s, x)).toLp (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) (s, x)))‖ ^ 2 ≤
      lam ^ 2 * C *
        ((∫ r in Ioc (0 : ℝ) s, ∫ y : ℝ,
            (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) ^ 2 * w r y) +
          (∫ r in Ioc s t, ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2 * w r y)) := by
  let K : ℝ × ℝ → ℝ := fun sz ↦
    sheDetKernel T α lam (fun _ ↦ 1) (t, x) sz - sheDetKernel T α lam (fun _ ↦ 1) (s, x) sz
  have hK : Measurable K :=
    (measurable_sheDetKernel_slice T α lam measurable_const (t, x)).sub
      (measurable_sheDetKernel_slice T α lam measurable_const (s, x))
  let F : (ℝ × ℝ) × Ω → ℝ := fun q ↦
    K q.1 * (if h : q.1.1 ∈ Ioc (0 : ℝ) T then Z q.2 ⟨q.1.1, h⟩ q.1.2 else 0)
  have hFeq : ∀ q, Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) (t, x)) q -
      Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) (s, x)) q = F q := fun ⟨sz, om⟩ ↦ by
    dsimp only [Function.uncurry_apply_pair, F, K]
    rw [sheKernelIntegrand_eq_det_mul, sheKernelIntegrand_eq_det_mul, sub_mul]
  have hI1_nn : 0 ≤ ∫ r in Ioc (0 : ℝ) s, ∫ y : ℝ,
      (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) ^ 2 * w r y :=
    setIntegral_nonneg measurableSet_Ioc fun r _ ↦
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hw_nn r y)
  have hI2_nn : 0 ≤ ∫ r in Ioc s t, ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2 * w r y :=
    setIntegral_nonneg measurableSet_Ioc fun r _ ↦
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hw_nn r y)
  have hbound : ∫⁻ q, ‖F q‖ₑ ^ (2 : ℝ) ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤
      ENNReal.ofReal (lam ^ 2 * C *
        ((∫ r in Ioc (0 : ℝ) s, ∫ y : ℝ,
            (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) ^ 2 * w r y) +
          (∫ r in Ioc s t, ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2 * w r y))) := by
    refine (lintegral_enorm_sq_mul_eval_le hC hZ hw hZ_bound hK).trans ?_
    have hu1 : Ioc (0 : ℝ) t = Ioc (0 : ℝ) s ∪ Ioc s t := (Ioc_union_Ioc_eq_Ioc hs hst).symm
    have hu2 : Ioc (0 : ℝ) T = Ioc (0 : ℝ) t ∪ Ioc t T :=
      (Ioc_union_Ioc_eq_Ioc (hs.trans hst) htT).symm
    rw [hu2, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      hu1, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      lintegral_Ioc_scaled_ofReal hw_nn (fun r hr y ↦ by
        dsimp only [K, sheDetKernel]
        rw [ite_eq_left ⟨⟨hr.1.trans_le (hr.2.trans hst), htT⟩, hr.1, hr.2.trans hst⟩,
          ite_eq_left ⟨⟨hr.1.trans_le hr.2, hst.trans htT⟩, hr.1, hr.2⟩, mul_one]
        ring)
        hy1 hi1,
      lintegral_Ioc_scaled_ofReal hw_nn (fun r hr y ↦ by
        have hr_pos : 0 < r := hs.trans_lt hr.1
        dsimp only [K, sheDetKernel]
        rw [ite_eq_left ⟨⟨hr_pos.trans_le hr.2, htT⟩, hr_pos, hr.2⟩,
          ite_eq_right fun h ↦ not_le.mpr hr.1 h.2.2, mul_one, sub_zero])
        hy2 hi2,
      lintegral_Ioc_eq_zero_of_kernel_zero hK hw fun r hr y ↦ by
        dsimp only [K, sheDetKernel]
        rw [ite_eq_right fun h ↦ not_le.mpr hr.1 h.2.2,
          ite_eq_right fun h ↦ not_le.mpr (hst.trans_lt hr.1) h.2.2, sub_zero],
      add_zero, ← mul_add, ← mul_assoc, ← ENNReal.ofReal_add hI1_nn hI2_nn,
      ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (mul_nonneg hC (sq_nonneg _)),
      mul_comm C (lam ^ 2)]
  rw [norm_sq_sub_toLp_eq_integral (hMem1 (t, x)) (hMem1 (s, x))]
  simp_rw [hFeq]
  exact (memLp_and_integral_sq_of_lintegral_le
    ((hK.comp measurable_fst).mul (measurable_uncurry_eval_Ioc hZ))
    (mul_nonneg (mul_nonneg (sq_nonneg _) hC) (add_nonneg hI1_nn hI2_nn)) hbound).2

private lemma norm_sq_sub_space_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {T α lam C : ℝ} (hC : 0 ≤ C) {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z)
    {w : ℝ → ℝ → ℝ} (hw : Measurable (Function.uncurry w)) (hw_nn : ∀ r y : ℝ, 0 ≤ w r y)
    (hZ_bound : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧ ∫ om, (Z om s y) ^ 2 ∂μ ≤ C * w s.1 y)
    (hMem1 : ∀ p : ℝ × ℝ, MemLp (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p)) 2
      (posHalfLineSpaceTimeMeasure.prod μ))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (x x' : ℝ)
    (hy : ∀ r ∈ Ioo (0 : ℝ) t,
      Integrable (fun y : ℝ ↦
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (t - r) (x' - y)) ^ 2 * w r y))
    (hi : IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
      (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (t - r) (x' - y)) ^ 2 * w r y)
      (Ioc 0 t)) :
    ‖(hMem1 (t, x)).toLp (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) (t, x))) -
      (hMem1 (t, x')).toLp
        (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) (t, x')))‖ ^ 2 ≤
      lam ^ 2 * C * ∫ r in Ioc (0 : ℝ) t, ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (t - r) (x' - y)) ^ 2 * w r y := by
  let K : ℝ × ℝ → ℝ := fun sz ↦
    sheDetKernel T α lam (fun _ ↦ 1) (t, x) sz - sheDetKernel T α lam (fun _ ↦ 1) (t, x') sz
  have hK : Measurable K :=
    (measurable_sheDetKernel_slice T α lam measurable_const (t, x)).sub
      (measurable_sheDetKernel_slice T α lam measurable_const (t, x'))
  let F : (ℝ × ℝ) × Ω → ℝ := fun q ↦
    K q.1 * (if h : q.1.1 ∈ Ioc (0 : ℝ) T then Z q.2 ⟨q.1.1, h⟩ q.1.2 else 0)
  have hFeq : ∀ q, Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) (t, x)) q -
      Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) (t, x')) q = F q :=
    fun ⟨sz, om⟩ ↦ by
      dsimp only [Function.uncurry_apply_pair, F, K]
      rw [sheKernelIntegrand_eq_det_mul, sheKernelIntegrand_eq_det_mul, sub_mul]
  have hI_nn : 0 ≤ ∫ r in Ioc (0 : ℝ) t, ∫ y : ℝ,
      (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (t - r) (x' - y)) ^ 2 * w r y :=
    setIntegral_nonneg measurableSet_Ioc fun r _ ↦
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hw_nn r y)
  have hbound : ∫⁻ q, ‖F q‖ₑ ^ (2 : ℝ) ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤
      ENNReal.ofReal (lam ^ 2 * C * ∫ r in Ioc (0 : ℝ) t, ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (t - r) (x' - y)) ^ 2 * w r y) := by
    refine (lintegral_enorm_sq_mul_eval_le hC hZ hw hZ_bound hK).trans ?_
    rw [← Ioc_union_Ioc_eq_Ioc ht0 htT,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      lintegral_Ioc_scaled_ofReal hw_nn (fun r hr y ↦ by
        dsimp only [K, sheDetKernel]
        rw [ite_eq_left ⟨⟨hr.1.trans_le hr.2, htT⟩, hr.1, hr.2⟩,
          ite_eq_left ⟨⟨hr.1.trans_le hr.2, htT⟩, hr.1, hr.2⟩, mul_one, mul_sub])
        hy hi,
      lintegral_Ioc_eq_zero_of_kernel_zero hK hw fun r hr y ↦ by
        dsimp only [K, sheDetKernel]
        rw [ite_eq_right fun h ↦ not_le.mpr hr.1 h.2.2,
          ite_eq_right fun h ↦ not_le.mpr hr.1 h.2.2, sub_zero],
      add_zero, ← mul_assoc, ← ENNReal.ofReal_mul hC,
      ← ENNReal.ofReal_mul (mul_nonneg hC (sq_nonneg _)), mul_comm C (lam ^ 2)]
  rw [norm_sq_sub_toLp_eq_integral (hMem1 (t, x)) (hMem1 (t, x'))]
  simp_rw [hFeq]
  exact (memLp_and_integral_sq_of_lintegral_le
    ((hK.comp measurable_fst).mul (measurable_uncurry_eval_Ioc hZ))
    (mul_nonneg (mul_nonneg (sq_nonneg _) hC) hI_nn) hbound).2

private lemma continuousOn_of_time_space_sq_bounds {E : Type*} [SeminormedAddCommGroup E]
    {tMin T : ℝ} {u : ℝ × ℝ → E}
    (hbounds : ∀ R ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ),
      (∀ s ∈ Icc tMin T, ∀ t ∈ Icc tMin T, s ≤ t → ∀ x ∈ Icc (-R) R,
        ‖u (t, x) - u (s, x)‖ ^ 2 ≤ C₁ * Real.sqrt (t - s)) ∧
      (∀ t ∈ Icc tMin T, ∀ x ∈ Icc (-R) R, ∀ x' ∈ Icc (-R) R,
        ‖u (t, x) - u (t, x')‖ ^ 2 ≤ C₂ * |x - x'|)) :
    ContinuousOn u (Icc tMin T ×ˢ (univ : Set ℝ)) := by
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  let R : ℝ := |x₀| + 1
  obtain ⟨C₁, _, C₂, _, hTime, hSpace⟩ := hbounds R (by positivity)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let g : ℝ × ℝ → ℝ := fun p ↦
    Real.sqrt (C₁ * Real.sqrt |p.1 - t₀|) + Real.sqrt (C₂ * |p.2 - x₀|)
  have hg_tend : Tendsto g (𝓝[Icc tMin T ×ˢ (univ : Set ℝ)] (t₀, x₀)) (𝓝 0) := by
    have hg_cont : Continuous g := by dsimp only [g]; fun_prop
    have hg0 : g (t₀, x₀) = 0 := by simp [g]
    exact hg0 ▸ hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hg_tend
  have hnbhd : {p : ℝ × ℝ | |p.2 - x₀| < 1} ∈ 𝓝 (t₀, x₀) :=
    (isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const))
      continuous_const).mem_nhds (by simp)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnbhd] with ⟨t, x⟩ ⟨ht, _⟩ hclose
  have hx_mem : x ∈ Icc (-R) R := abs_le.mp <| by
    have h1 : |x| = |(x - x₀) + x₀| := by ring_nf
    rw [h1]; exact (abs_add_le _ _).trans (by dsimp only [R]; linarith [hclose])
  have hx₀_mem : x₀ ∈ Icc (-R) R := abs_le.mp (by dsimp only [R]; linarith)
  have htime_le : ‖u (t, x) - u (t₀, x)‖ ≤ Real.sqrt (C₁ * Real.sqrt |t - t₀|) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rcases le_total t₀ t with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hTime t₀ ht₀ t ht hle x hx_mem
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hTime t ht t₀ ht₀ hle x hx_mem
  have hspace_le : ‖u (t₀, x) - u (t₀, x₀)‖ ≤ Real.sqrt (C₂ * |x - x₀|) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (hSpace t₀ ht₀ x hx_mem x₀ hx₀_mem)
  have htri : ‖u (t, x) - u (t₀, x₀)‖ ≤
      ‖u (t, x) - u (t₀, x)‖ + ‖u (t₀, x) - u (t₀, x₀)‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (u (t, x) - u (t₀, x)) (u (t₀, x) - u (t₀, x₀))
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact htri.trans (add_le_add htime_le hspace_le)

private lemma continuousOn_toLp_smul_psi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T α lam : ℝ} {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {S : Set (ℝ × ℝ)}
    (hMem1 : ∀ p : ℝ × ℝ, MemLp (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p)) 2
      (posHalfLineSpaceTimeMeasure.prod μ))
    (hMem : ∀ p : ℝ × ℝ, MemLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p)) 2
      (posHalfLineSpaceTimeMeasure.prod μ))
    (hCont1 : ContinuousOn (fun p : ℝ × ℝ ↦
      (hMem1 p).toLp (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p))) S) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      (hMem p).toLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p))) S := by
  have heq : (fun p : ℝ × ℝ ↦
      (hMem p).toLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p))) =
      fun p : ℝ × ℝ ↦ ψ p.2 •
        (hMem1 p).toLp (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p)) := by
    funext p; refine Lp.ext ?_
    filter_upwards [(hMem p).coeFn_toLp,
      Lp.coeFn_smul (ψ p.2)
        ((hMem1 p).toLp (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p))),
      (hMem1 p).coeFn_toLp] with q h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
    exact sheKernelIntegrand_eq_mul_one α lam Z ψ p q.1 q.2
  rw [heq]; exact (hψ.comp continuous_snd).continuousOn.smul hCont1

private lemma integrable_sub_sq_mul_weight {α u₁ u₂ x₁ x₂ : ℝ} {w : ℝ → ℝ}
    (hw_m : Measurable w) (hw_nn : ∀ y : ℝ, 0 ≤ w y)
    (h1 : Integrable (fun y : ℝ ↦ lineHeatKernel α u₁ (x₁ - y) ^ 2 * w y))
    (h2 : Integrable (fun y : ℝ ↦ lineHeatKernel α u₂ (x₂ - y) ^ 2 * w y)) :
    Integrable (fun y : ℝ ↦
      (lineHeatKernel α u₁ (x₁ - y) - lineHeatKernel α u₂ (x₂ - y)) ^ 2 * w y) := by
  have hmeas : Measurable (fun y : ℝ ↦
      (lineHeatKernel α u₁ (x₁ - y) - lineHeatKernel α u₂ (x₂ - y)) ^ 2 * w y) :=
    (((((measurable_lineHeatKernel_bridge α).comp (measurable_const.prodMk
        (measurable_const.sub measurable_id))).sub
      ((measurable_lineHeatKernel_bridge α).comp (measurable_const.prodMk
        (measurable_const.sub measurable_id)))).pow_const 2).mul hw_m)
  refine ((h1.const_mul 2).add (h2.const_mul 2)).mono' hmeas.aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn y)), Pi.add_apply]
  have hsq : (lineHeatKernel α u₁ (x₁ - y) - lineHeatKernel α u₂ (x₂ - y)) ^ 2 ≤
      2 * lineHeatKernel α u₁ (x₁ - y) ^ 2 + 2 * lineHeatKernel α u₂ (x₂ - y) ^ 2 := by
    nlinarith [sq_nonneg (lineHeatKernel α u₁ (x₁ - y) + lineHeatKernel α u₂ (x₂ - y))]
  have hmul := mul_le_mul_of_nonneg_right hsq (hw_nn y); linarith

/-- **$L^2$-membership, uniform bound, and $L^2$-continuity of `sheKernelIntegrand` in the
sub-exponential regime**: for $\alpha > 0$, measurable $Z : \Omega \to C((0, T], C(\mathbb{R}))$
with second-moment envelope $\mathbb{E}[Z(s, y)^2] \le C \exp(a |y|)$, and
$\psi \in C_c(\mathbb{R})$, `sheKernelIntegrand α lam Z ψ p` belongs to
$L^2((0, \infty) \times \mathbb{R} \times \Omega)$ for every $p \in \mathbb{R}^2$, is uniformly
$L^2$-bounded on $[0, T] \times \mathbb{R}$, and defines a continuous $L^2$-valued map on
$[0, T] \times \mathbb{R}$. -/
theorem continuousOn_toLp_sheKernelIntegrand_subexp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {T α : ℝ} (hα : 0 < α) (lam : ℝ)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hZ_bound : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧ ∫ om, (Z om s y) ^ 2 ∂μ ≤ C * Real.exp (a * |y|))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    ∃ (hMem : ∀ p : ℝ × ℝ,
        MemLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p)) 2
          (posHalfLineSpaceTimeMeasure.prod μ)),
      (∃ M ≥ (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) T ×ˢ (univ : Set ℝ),
        ∫ q, (Function.uncurry (sheKernelIntegrand α lam Z ψ p) q) ^ 2
          ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤ M) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦
        (hMem p).toLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p)))
        (Icc (0 : ℝ) T ×ˢ (univ : Set ℝ)) := by
  by_cases hT : 0 ≤ T
  · let w : ℝ → ℝ → ℝ := fun _ y ↦ Real.exp (a * |y|)
    have hw_meas : Measurable (Function.uncurry w) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_abs.measurable.comp measurable_snd))
    have hw_nn : ∀ r y : ℝ, 0 ≤ w r y := fun _ _ ↦ (Real.exp_pos _).le
    have hMem1_bound : ∀ p : ℝ × ℝ,
        MemLp (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p)) 2
          (posHalfLineSpaceTimeMeasure.prod μ) ∧
        (p.1 ∈ Ioc (0 : ℝ) T →
          ∫ q, (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p) q) ^ 2
            ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤
          lam ^ 2 * C * ∫ r in Ioc (0 : ℝ) p.1, ∫ y : ℝ,
            lineHeatKernel α (p.1 - r) (p.2 - y) ^ 2 * Real.exp (a * |y|)) := fun p ↦ by
      by_cases hp : p.1 ∈ Ioc (0 : ℝ) T
      · obtain ⟨hM, hI⟩ := memLp_and_integral_sq_sheKernelIntegrand_one hC hZ hw_meas hw_nn
          hZ_bound p hp
          (fun r hr ↦ integrable_lineHeatKernel_sq_mul_exp_abs hα (sub_pos.mpr hr.2) a p.2)
          (integrable_Ioc_lineHeatKernel_sub_time_sq_exp hα le_rfl hp.1.le ha p.2).2
        exact ⟨hM, fun _ ↦ hI⟩
      · have h0 : Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p) = 0 := by
          ext ⟨sz, om⟩; exact sheKernelIntegrand_of_not_mem _ _ _ _ (fun h ↦ hp h.1) om
        rw [h0]; exact ⟨MemLp.zero, fun h ↦ absurd h hp⟩
    have hMem1 : ∀ p : ℝ × ℝ,
        MemLp (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p)) 2
          (posHalfLineSpaceTimeMeasure.prod μ) := fun p ↦ (hMem1_bound p).1
    have hMem : ∀ p : ℝ × ℝ,
        MemLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p)) 2
          (posHalfLineSpaceTimeMeasure.prod μ) := fun p ↦ by
      have heq : Function.uncurry (sheKernelIntegrand α lam Z ψ p) =
          fun q ↦ ψ p.2 * Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p) q := by
        ext ⟨sz, om⟩; exact sheKernelIntegrand_eq_mul_one α lam Z ψ p sz om
      rw [heq]; exact (hMem1 p).const_mul (ψ p.2)
    obtain ⟨R, B, hR, hB, hsuppR, hBψ⟩ := compactSupport_bound_and_radius hψ hsupp
    obtain ⟨C_G0, hC_G0, hG0⟩ := exists_weighted_green_time_increment_bound hα hT ha hR
    refine ⟨hMem, ⟨B ^ 2 * (lam ^ 2 * C * (C_G0 * Real.sqrt T)), by positivity, fun p hp ↦ ?_⟩, ?_⟩
    · by_cases hpos : 0 < p.1
      · by_cases hx : |p.2| ≤ R
        · have heq : (fun q ↦ (Function.uncurry (sheKernelIntegrand α lam Z ψ p) q) ^ 2) =
              fun q ↦ ψ p.2 ^ 2 *
                (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p) q) ^ 2 := by
            ext ⟨sz, om⟩; dsimp only [Function.uncurry_apply_pair]
            rw [sheKernelIntegrand_eq_mul_one, mul_pow]
          rw [heq, MeasureTheory.integral_const_mul]
          have h1 := (hMem1_bound p).2 ⟨hpos, hp.1.2⟩
          have h2 := hG0 0 (left_mem_Icc.mpr hT) p.1 hp.1 hp.1.1 p.2 (abs_le.mp hx)
          simp only [Ioc_self, Measure.restrict_empty, integral_zero_measure, zero_add,
            sub_zero] at h2
          have hψsq : ψ p.2 ^ 2 ≤ B ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hBψ p.2) 2
          have hK_le : ∫ q, (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p) q) ^ 2
              ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤ lam ^ 2 * C * (C_G0 * Real.sqrt T) :=
            h1.trans (mul_le_mul_of_nonneg_left
              (h2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp.1.2) hC_G0.le))
              (mul_nonneg (sq_nonneg _) hC))
          exact mul_le_mul hψsq hK_le (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg B)
        · have hf0 : ∀ q, Function.uncurry (sheKernelIntegrand α lam Z ψ p) q = 0 :=
            fun ⟨sz, om⟩ ↦ by
              change sheKernelIntegrand α lam Z ψ p sz om = 0
              rw [sheKernelIntegrand_eq_mul_one, hsuppR p.2 (lt_of_not_ge hx), zero_mul]
          simp only [hf0, zero_pow two_ne_zero, integral_zero]; positivity
      · have hf0 : ∀ q, Function.uncurry (sheKernelIntegrand α lam Z ψ p) q = 0 :=
          fun ⟨sz, om⟩ ↦ sheKernelIntegrand_of_not_mem _ _ _ _ (fun h ↦ hpos h.1.1) om
        simp only [hf0, zero_pow two_ne_zero, integral_zero]; positivity
    · refine continuousOn_toLp_smul_psi hψ hMem1 hMem ?_
      refine continuousOn_of_time_space_sq_bounds fun R' hR' ↦ ?_
      obtain ⟨C_t, hC_t, hTime⟩ := exists_weighted_green_time_increment_bound hα hT ha hR'
      obtain ⟨C_x, hC_x, hSpace⟩ := exists_weighted_green_space_increment_bound hα hT ha hR'
      refine ⟨lam ^ 2 * C * C_t, by positivity, lam ^ 2 * C * C_x, by positivity,
        fun s hs t ht hst x hx ↦ ?_, fun t ht x hx x' hx' ↦ ?_⟩
      · have ⟨hi1, hi2⟩ := integrable_Ioc_lineHeatKernel_sub_time_sq_exp hα hs.1 hst ha x
        have hstep := norm_sq_sub_time_le hC hZ hw_meas hw_nn hZ_bound hMem1 hs.1 hst ht.2 x
          (fun r hr ↦ integrable_sub_sq_mul_weight (w := fun y ↦ Real.exp (a * |y|))
            (Real.continuous_exp.measurable.comp (measurable_const.mul continuous_abs.measurable))
            (fun _ ↦ (Real.exp_pos _).le)
            (integrable_lineHeatKernel_sq_mul_exp_abs hα (sub_pos.mpr (hr.2.trans_le hst)) a x)
            (integrable_lineHeatKernel_sq_mul_exp_abs hα (sub_pos.mpr hr.2) a x))
          hi1
          (fun r hr ↦ integrable_lineHeatKernel_sq_mul_exp_abs hα (sub_pos.mpr hr.2) a x)
          hi2
        exact (hstep.trans (mul_le_mul_of_nonneg_left (hTime s hs t ht hst x hx)
          (mul_nonneg (sq_nonneg _) hC))).trans_eq (by ring)
      · have hstep := norm_sq_sub_space_le hC hZ hw_meas hw_nn hZ_bound hMem1 ht.1 ht.2 x x'
          (fun r hr ↦ integrable_sub_sq_mul_weight (w := fun y ↦ Real.exp (a * |y|))
            (Real.continuous_exp.measurable.comp (measurable_const.mul continuous_abs.measurable))
            (fun _ ↦ (Real.exp_pos _).le)
            (integrable_lineHeatKernel_sq_mul_exp_abs hα (sub_pos.mpr hr.2) a x)
            (integrable_lineHeatKernel_sq_mul_exp_abs hα (sub_pos.mpr hr.2) a x'))
          (integrable_Ioc_lineHeatKernel_sub_space_sq_exp hα ht.1 ha x x')
        exact (hstep.trans (mul_le_mul_of_nonneg_left (hSpace t ht x hx x' hx')
          (mul_nonneg (sq_nonneg _) hC))).trans_eq (by ring)
  · have hMem : ∀ p : ℝ × ℝ,
        MemLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p)) 2
          (posHalfLineSpaceTimeMeasure.prod μ) := fun p ↦ by
      have h0 : Function.uncurry (sheKernelIntegrand α lam Z ψ p) = 0 := by
        ext ⟨sz, om⟩
        exact sheKernelIntegrand_of_not_mem _ _ _ _ (fun h ↦ hT (h.1.1.le.trans h.1.2)) om
      rw [h0]; exact MemLp.zero
    have hempty : Icc (0 : ℝ) T ×ˢ (univ : Set ℝ) = ∅ := by
      ext ⟨t, x⟩; simp only [mem_prod, mem_Icc, mem_univ, and_true, mem_empty_iff_false, iff_false]
      exact fun h ↦ hT (h.1.trans h.2)
    refine ⟨hMem, ⟨0, le_rfl, fun p hp ↦ by rw [hempty] at hp; exact False.elim hp⟩,
      by rw [hempty]; exact continuousOn_empty _⟩

private lemma integral_Ioc_lineHeatKernel_sq_conv_eq {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x : ℝ) :
    IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
      lineHeatKernel α (t - r) (x - y) ^ 2 * lineHeatKernel α r y ^ 2) (Ioc 0 t) ∧
    ∫ r in Ioc (0 : ℝ) t, ∫ y : ℝ,
      lineHeatKernel α (t - r) (x - y) ^ 2 * lineHeatKernel α r y ^ 2 =
      (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.pi * Real.sqrt t * lineHeatKernel α t x ^ 2 := by
  let c : ℝ := (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.sqrt t * lineHeatKernel α t x ^ 2
  have hae : (fun r : ℝ ↦ ∫ y : ℝ,
        lineHeatKernel α (t - r) (x - y) ^ 2 * lineHeatKernel α r y ^ 2) =ᵐ[
        (volume : Measure ℝ).restrict (Ioc 0 t)]
      fun r : ℝ ↦ c * ((t - r) ^ (-(1 / 2 : ℝ)) * r ^ ((0 : ℝ) - 1 / 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))] with r hr hne
    have hrt : r < t := lt_of_le_of_ne hr.2 hne
    have htr : 0 < t - r := sub_pos.mpr hrt
    rw [integral_lineHeatKernel_sq_conv hα hr.1 hrt x]
    have hsqrt : Real.sqrt (t / ((t - r) * r)) =
        Real.sqrt t * ((t - r) ^ (-(1 / 2 : ℝ)) * r ^ ((0 : ℝ) - 1 / 2)) := by
      rw [Real.sqrt_div ht.le, Real.sqrt_mul htr.le, div_eq_mul_inv, mul_inv,
        Real.sqrt_eq_rpow (t - r), Real.sqrt_eq_rpow r,
        ← Real.rpow_neg htr.le, ← Real.rpow_neg hr.1.le, zero_sub]
    dsimp only [c]; rw [hsqrt]; ring
  have hbeta_int :=
    (integrableOn_beta_volterra ht (by norm_num : -(1 / 2 : ℝ) < (0 : ℝ))).const_mul c
  refine ⟨hbeta_int.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, MeasureTheory.integral_const_mul]
  have hval := beta_volterra_integral ht (by norm_num : -(1 / 2 : ℝ) < (0 : ℝ))
  simp only [zero_add, Real.Gamma_one_half_eq, Real.Gamma_one, div_one,
    Real.mul_self_sqrt Real.pi_pos.le, ← Real.sqrt_eq_rpow] at hval
  calc c * ∫ r in Ioc (0 : ℝ) t, (t - r) ^ (-(1 / 2 : ℝ)) * r ^ ((0 : ℝ) - 1 / 2)
    _ = (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * lineHeatKernel α t x ^ 2 *
          (Real.sqrt t * ∫ r in Ioc (0 : ℝ) t,
            (t - r) ^ (-(1 / 2 : ℝ)) * r ^ ((0 : ℝ) - 1 / 2)) := by
        dsimp only [c]; ring
    _ = (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * lineHeatKernel α t x ^ 2 *
          (Real.sqrt t * Real.pi) := by rw [hval]
    _ = (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.pi * Real.sqrt t * lineHeatKernel α t x ^ 2 := by
        ring

/-- **$L^2$-membership, uniform bound, and $L^2$-continuity of `sheKernelIntegrand` in the
narrow-wedge regime**: for $\alpha > 0$, $0 < \varepsilon \le T$, measurable
$Z : \Omega \to C((0, T], C(\mathbb{R}))$ with Gaussian envelope
$\mathbb{E}[Z(s, y)^2] \le M G_\alpha(s, y)^2$, and $\psi \in C_c(\mathbb{R})$,
`sheKernelIntegrand α lam Z ψ p` belongs to $L^2((0, \infty) \times \mathbb{R} \times \Omega)$
for every $p \in \mathbb{R}^2$, is uniformly $L^2$-bounded on $[\varepsilon, T] \times \mathbb{R}$,
and defines a continuous $L^2$-valued map on $[\varepsilon, T] \times \mathbb{R}$. -/
theorem continuousOn_toLp_sheKernelIntegrand_narrowWedge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {T α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (hεT : ε ≤ T) (lam : ℝ)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z)
    {M : ℝ} (hM : 0 ≤ M)
    (hZ_bound : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧ ∫ om, (Z om s y) ^ 2 ∂μ ≤ M * lineHeatKernel α s.1 y ^ 2)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    ∃ (hMem : ∀ p : ℝ × ℝ,
        MemLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p)) 2
          (posHalfLineSpaceTimeMeasure.prod μ)),
      (∃ B ≥ (0 : ℝ), ∀ p ∈ Icc ε T ×ˢ (univ : Set ℝ),
        ∫ q, (Function.uncurry (sheKernelIntegrand α lam Z ψ p) q) ^ 2
          ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤ B) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦
        (hMem p).toLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p)))
        (Icc ε T ×ˢ (univ : Set ℝ)) := by
  let w : ℝ → ℝ → ℝ := fun r y ↦ lineHeatKernel α r y ^ 2
  have hw_meas : Measurable (Function.uncurry w) := (measurable_lineHeatKernel_bridge α).pow_const 2
  have hw_nn : ∀ r y : ℝ, 0 ≤ w r y := fun _ _ ↦ sq_nonneg _
  have hMem1_bound : ∀ p : ℝ × ℝ,
      MemLp (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p)) 2
        (posHalfLineSpaceTimeMeasure.prod μ) ∧
      (p.1 ∈ Ioc (0 : ℝ) T →
        ∫ q, (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p) q) ^ 2
          ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤
        lam ^ 2 * M * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.pi * Real.sqrt p.1 *
          lineHeatKernel α p.1 p.2 ^ 2)) := fun p ↦ by
    by_cases hp : p.1 ∈ Ioc (0 : ℝ) T
    · obtain ⟨hi, heq_int⟩ := integral_Ioc_lineHeatKernel_sq_conv_eq hα hp.1 p.2
      obtain ⟨hMemF, hIntF⟩ := memLp_and_integral_sq_sheKernelIntegrand_one hM hZ hw_meas hw_nn
        hZ_bound p hp (fun r hr ↦ integrable_lineHeatKernel_sq_mul_sq hα hr.1 hr.2 p.2) hi
      rw [heq_int] at hIntF
      exact ⟨hMemF, fun _ ↦ hIntF⟩
    · have h0 : Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p) = 0 := by
        ext ⟨sz, om⟩; exact sheKernelIntegrand_of_not_mem _ _ _ _ (fun h ↦ hp h.1) om
      rw [h0]; exact ⟨MemLp.zero, fun h ↦ absurd h hp⟩
  have hMem1 : ∀ p : ℝ × ℝ,
      MemLp (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p)) 2
        (posHalfLineSpaceTimeMeasure.prod μ) := fun p ↦ (hMem1_bound p).1
  have hMem : ∀ p : ℝ × ℝ,
      MemLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p)) 2
        (posHalfLineSpaceTimeMeasure.prod μ) := fun p ↦ by
    have heq : Function.uncurry (sheKernelIntegrand α lam Z ψ p) =
        fun q ↦ ψ p.2 * Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p) q := by
      ext ⟨sz, om⟩; exact sheKernelIntegrand_eq_mul_one α lam Z ψ p sz om
    rw [heq]; exact (hMem1 p).const_mul (ψ p.2)
  obtain ⟨_, Bψ, _, hBψ_nn, _, hBψ⟩ := compactSupport_bound_and_radius hψ hsupp
  let B_unif : ℝ := Bψ ^ 2 * (lam ^ 2 * M * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.pi *
    Real.sqrt T * (2 * Real.pi * α * ε)⁻¹))
  refine ⟨hMem, ⟨B_unif, by positivity, fun p hp ↦ ?_⟩, ?_⟩
  · have hp_pos : 0 < p.1 := hε.trans_le hp.1.1
    have heq : (fun q ↦ (Function.uncurry (sheKernelIntegrand α lam Z ψ p) q) ^ 2) =
        fun q ↦ ψ p.2 ^ 2 *
          (Function.uncurry (sheKernelIntegrand α lam Z (fun _ ↦ 1) p) q) ^ 2 := by
      ext ⟨sz, om⟩; dsimp only [Function.uncurry_apply_pair]
      rw [sheKernelIntegrand_eq_mul_one, mul_pow]
    rw [heq, MeasureTheory.integral_const_mul]
    have h1 := (hMem1_bound p).2 ⟨hp_pos, hp.1.2⟩
    have hK_sq : lineHeatKernel α p.1 p.2 ^ 2 ≤ (2 * Real.pi * α * ε)⁻¹ := by
      rw [lineHeatKernel_of_pos hα hp_pos, mul_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), show -(1 / 2 : ℝ) * ↑(2 : ℕ) = -1 by norm_num,
        Real.rpow_neg_one]
      have hexp1 : Real.exp (-(p.2 ^ 2) / (2 * α * p.1)) ^ 2 ≤ 1 := by
        have hle1 : Real.exp (-(p.2 ^ 2) / (2 * α * p.1)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by positivity))
        nlinarith [Real.exp_pos (-(p.2 ^ 2) / (2 * α * p.1))]
      calc (2 * Real.pi * α * p.1)⁻¹ * Real.exp (-(p.2 ^ 2) / (2 * α * p.1)) ^ 2
        _ ≤ (2 * Real.pi * α * p.1)⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ = (2 * Real.pi * α * p.1)⁻¹ := mul_one _
        _ ≤ (2 * Real.pi * α * ε)⁻¹ :=
            inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hp.1.1 (by positivity))
    have hψsq : ψ p.2 ^ 2 ≤ Bψ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hBψ p.2) 2
    have hinner : (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.pi * Real.sqrt p.1 *
          lineHeatKernel α p.1 p.2 ^ 2 ≤
        (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.pi * Real.sqrt T * (2 * Real.pi * α * ε)⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp.1.2) (by positivity))
        hK_sq (sq_nonneg _) (by positivity)
    exact mul_le_mul hψsq
      (h1.trans (mul_le_mul_of_nonneg_left hinner (mul_nonneg (sq_nonneg _) hM)))
      (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg Bψ)
  · refine continuousOn_toLp_smul_psi hψ hMem1 hMem ?_
    refine continuousOn_of_time_space_sq_bounds fun R' hR' ↦ ?_
    obtain ⟨C_t, hC_t, hTime⟩ := exists_narrowWedge_green_time_increment_bound (R := R') hα hε hεT
    obtain ⟨C_x, hC_x, hSpace⟩ := exists_narrowWedge_green_space_increment_bound hα hε hR'
    refine ⟨lam ^ 2 * M * C_t, by positivity, lam ^ 2 * M * C_x, by positivity,
      fun s hs t ht hst x hx ↦ ?_, fun t ht x hx x' hx' ↦ ?_⟩
    · obtain ⟨hi1, hi2, htb⟩ := hTime s hs t ht hst x hx
      have hstep := norm_sq_sub_time_le hM hZ hw_meas hw_nn hZ_bound hMem1 (hε.le.trans hs.1) hst
        ht.2 x
        (fun r hr ↦ integrable_sub_sq_mul_weight (w := fun y ↦ lineHeatKernel α r y ^ 2)
          (((measurable_lineHeatKernel_bridge α).comp
            (measurable_const.prodMk measurable_id)).pow_const 2)
          (fun _ ↦ sq_nonneg _)
          (integrable_lineHeatKernel_sq_mul_sq hα hr.1 (hr.2.trans_le hst) x)
          (integrable_lineHeatKernel_sq_mul_sq hα hr.1 hr.2 x))
        hi1
        (fun r hr ↦
          integrable_lineHeatKernel_sq_mul_sq hα ((hε.le.trans hs.1).trans_lt hr.1) hr.2 x)
        hi2
      exact (hstep.trans (mul_le_mul_of_nonneg_left htb (mul_nonneg (sq_nonneg _) hM))).trans_eq
        (by ring)
    · obtain ⟨hi, hsb⟩ := hSpace t ht x hx x' hx'
      have hstep := norm_sq_sub_space_le hM hZ hw_meas hw_nn hZ_bound hMem1 (hε.le.trans ht.1) ht.2
        x x'
        (fun r hr ↦ integrable_sub_sq_mul_weight (w := fun y ↦ lineHeatKernel α r y ^ 2)
          (((measurable_lineHeatKernel_bridge α).comp
            (measurable_const.prodMk measurable_id)).pow_const 2)
          (fun _ ↦ sq_nonneg _)
          (integrable_lineHeatKernel_sq_mul_sq hα hr.1 hr.2 x)
          (integrable_lineHeatKernel_sq_mul_sq hα hr.1 hr.2 x'))
        hi
      exact (hstep.trans (mul_le_mul_of_nonneg_left hsb (mul_nonneg (sq_nonneg _) hM))).trans_eq
        (by ring)

/-- Slice and space-time box `AEStronglyMeasurable` for `p ↦ toLp (J (H p))` in `Lp ℝ 2 μ`
deduced from `ContinuousOn` of `p ↦ toLp (H p)` on `S ×ˢ univ`. -/
theorem aestronglyMeasurable_toLp_of_continuousOn
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H : ℝ × ℝ → ℝ × ℝ → Ω → ℝ}
    (hH : ∀ p : ℝ × ℝ, IsLinePredictableWalshIntegrand μ ℱ T (H p))
    {S : Set ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ (hH p).1.toLp (Function.uncurry (H p)))
      (S ×ˢ (univ : Set ℝ))) :
    (∀ t ∈ S,
      AEStronglyMeasurable (fun x : ℝ ↦
        (hJ.isometry (H (t, x)) (hH (t, x))).1.toLp (J (H (t, x)))) (volume : Measure ℝ)) ∧
    (∀ a b : ℝ, Ioo a b ⊆ S →
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        (hJ.isometry (H p) (hH p)).1.toLp (J (H p)))
        (((volume : Measure ℝ).restrict (Ioo a b)).prod (volume : Measure ℝ))) := by
  let u : ℝ × ℝ → Lp ℝ 2 μ := fun p ↦ (hJ.isometry (H p) (hH p)).1.toLp (J (H p))
  have hu_eq : u = fun p : ℝ × ℝ ↦
      (IsLineWalshIntegralFor.toLinearIsometry hJ)
        ⟨(hH p).1.toLp (Function.uncurry (H p)), (hH p).2⟩ := by
    funext p
    exact Lp.ext ((hJ.isometry (H p) (hH p)).1.coeFn_toLp.trans
      (IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ (hH p)).symm)
  have hsub_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      (⟨(hH p).1.toLp (Function.uncurry (H p)), (hH p).2⟩ : lineWalshPredictableSubspace μ ℱ T))
      (S ×ˢ (univ : Set ℝ)) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hcont
  have hu_cont : ContinuousOn u (S ×ˢ (univ : Set ℝ)) := by
    rw [hu_eq]
    exact (IsLineWalshIntegralFor.toLinearIsometry hJ).continuous.comp_continuousOn hsub_cont
  refine ⟨fun t ht ↦ ?_, fun a b hab ↦ ?_⟩
  · have hslice : Continuous (fun x : ℝ ↦ u (t, x)) :=
      hu_cont.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩
    exact hslice.aestronglyMeasurable
  · have hbox_cont : ContinuousOn u (Ioo a b ×ˢ (univ : Set ℝ)) :=
      hu_cont.mono (prod_mono hab Subset.rfl)
    have hmeas_eq : (((volume : Measure ℝ).restrict (Ioo a b)).prod (volume : Measure ℝ)) =
        ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioo a b ×ˢ (univ : Set ℝ)) := by
      nth_rw 2 [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
      rw [Measure.prod_restrict]
    rw [hmeas_eq]
    exact hbox_cont.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)

/-- Under standard Lean axioms, non-vacuity witness: `sheKernelIntegrand` is strictly positive on
`lineNarrowWedgeCaloricPath` when $\alpha > 0$, $\lambda > 0$, $\psi(x) > 0$, and
$0 < r < t \le T$. -/
theorem sheKernelIntegrand_lineNarrowWedgeCaloricPath_pos {Ω : Type*} {T α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) {ψ : ℝ → ℝ} {p sz : ℝ × ℝ}
    (hψ : 0 < ψ p.2) (hp : p.1 ∈ Ioc (0 : ℝ) T) (hr : 0 < sz.1) (hrt : sz.1 < p.1) (om : Ω) :
    0 < sheKernelIntegrand α lam (fun _ ↦ lineNarrowWedgeCaloricPath α T) ψ p sz om := by
  rw [sheKernelIntegrand_of_mem _ _ _ _ ⟨hp, hr, hrt.le⟩, lineNarrowWedgeCaloricPath_apply hα]
  exact mul_pos (mul_pos (mul_pos hlam hψ) (lineHeatKernel_pos hα (sub_pos.mpr hrt) _))
    (lineHeatKernel_pos hα hr _)

end SheKernelIntegrand

end ProbabilityTheory.SheCore
