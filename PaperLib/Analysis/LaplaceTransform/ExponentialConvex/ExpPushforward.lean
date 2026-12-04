module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.PositiveDistribution
import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.WeightedCutoff

/-!
# Multiplicative $(0, \infty)$ Pushforward and Positive Distributions on $(0, \infty)$

This module establishes the multiplicative $\mathbb{R}$-linear equivalence between smooth compactly
supported test functions on $(0, \infty)$ and on $\mathbb{R}$ via pullback along $\exp$ and
pushforward along $\log$, defines the pushforward Borel measure $\nu = \exp_* \mu$ concentrated on
$(0, \infty)$, transfers interior two-sided exponential-polynomial integrability to power and
log-power moments $t \mapsto (1 + |\log t|)^\kappa t^{-\gamma}$ on $(0, \infty)$, and deduces the
Schwartz–Riesz measure representation theorem directly on $(0, \infty)$.

## Main declarations

- `pullbackExpTestFunction`, `pushforwardLogTestFunction`, `pullbackExpTestFunctionLinearEquiv`:
  mutually inverse $\mathbb{R}$-linear maps between $\mathcal{D}((0, \infty), \mathbb{R})$ and
  $\mathcal{D}(\mathbb{R}, \mathbb{R})$.
- `expPushforwardMeasure`, `integrableOn_Ioi_log_rpow_mul_rpow_neg_iff`,
  `integral_Ioi_log_rpow_mul_rpow_neg_expPushforwardMeasure`,
  `integrableOn_Ioi_log_rpow_mul_rpow_neg_of_two_sided_seminorm_bound`,
  `integrableOn_Ioi_rpow_neg_of_two_sided_seminorm_bound`: pushforward Borel measure $\exp_* \mu$
  on $(0, \infty)$ and interior power/log-power moment integrability.
- `existsUnique_measure_Ioi_of_positiveLinear_testFunction`: Schwartz–Riesz representation and
  uniqueness of Borel measures concentrated on $(0, \infty)$ for positive linear functionals on
  $\mathcal{D}((0, \infty), \mathbb{R})$.
-/

@[expose] public section

section MultiplicativePushforwardIoi

open Set MeasureTheory
open scoped Distributions

/-- Pullback of a test function $v \in \mathcal{D}((0, \infty), \mathbb{R})$ along
$\exp : \mathbb{R} \to (0, \infty)$ to $x \mapsto v(e^x) \in \mathcal{D}(\mathbb{R}, \mathbb{R})$.
-/
noncomputable def pullbackExpTestFunction (v : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) :=
  ⟨fun x ↦ v (Real.exp x), v.contDiff.comp Real.contDiff_exp,
    by
      by_cases hempty : (tsupport v).Nonempty
      · obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := v.hasCompactSupport.isCompact.exists_isLeast hempty
        obtain ⟨b₀, hb₀_mem, hb₀_max⟩ := v.hasCompactSupport.isCompact.exists_isGreatest hempty
        have ha₀_pos : 0 < a₀ := v.tsupport_subset ha₀_mem
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := Real.log a₀) (b := Real.log b₀)) fun x hx ↦ ?_
        have hexp_mem : Real.exp x ∈ tsupport v := subset_tsupport v hx
        have h1 : Real.log a₀ ≤ Real.log (Real.exp x) :=
          Real.log_le_log ha₀_pos (ha₀_min hexp_mem)
        have h2 : Real.log (Real.exp x) ≤ Real.log b₀ :=
          Real.log_le_log (Real.exp_pos x) (hb₀_max hexp_mem)
        rw [Real.log_exp] at h1 h2
        exact ⟨h1, h2⟩
      · rw [not_nonempty_iff_eq_empty] at hempty
        refine HasCompactSupport.of_support_subset_isCompact isCompact_empty fun x hx ↦ ?_
        exfalso
        exact hx (image_eq_zero_of_notMem_tsupport (by simp [hempty]))
    , subset_univ _⟩

/-- Pointwise evaluation of `pullbackExpTestFunction`. -/
@[simp, grind =]
theorem pullbackExpTestFunction_apply (v : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) (x : ℝ) :
    pullbackExpTestFunction v x = v (Real.exp x) :=
  rfl

/-- Unfolding lemma for the underlying function of `pullbackExpTestFunction`. -/
lemma pullbackExpTestFunction_def (v : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    (pullbackExpTestFunction v : ℝ → ℝ) = fun x ↦ v (Real.exp x) :=
  rfl

/-- Pushforward of a test function $u \in \mathcal{D}(\mathbb{R}, \mathbb{R})$ along
$\log : (0, \infty) \to \mathbb{R}$ (extended by $0$ on $(-\infty, 0]$) to an element of
$\mathcal{D}((0, \infty), \mathbb{R})$. -/
noncomputable def pushforwardLogTestFunction (u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) :
    𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ) :=
  let f : ℝ → ℝ := fun t ↦ if 0 < t then u (Real.log t) else 0
  have hsupp : ∃ R₀ > 0, tsupport f ⊆ Icc (Real.exp (-R₀)) (Real.exp R₀) := by
    obtain ⟨R₀, hR₀_pos, hR₀_supp⟩ :=
      exists_pos_tsupport_subset_Icc ⟨⟨u, u.continuous⟩, u.hasCompactSupport⟩
    refine ⟨R₀, hR₀_pos, closure_minimal ?_ isClosed_Icc⟩
    intro t ht
    by_cases ht_pos : 0 < t
    · simp only [f, ht_pos, ↓reduceIte, Function.mem_support] at ht
      have hlog : Real.log t ∈ Icc (-R₀) R₀ := hR₀_supp (subset_tsupport u ht)
      rw [← Real.exp_log ht_pos]
      exact ⟨Real.exp_le_exp.mpr hlog.1, Real.exp_le_exp.mpr hlog.2⟩
    · simp [f, ht_pos] at ht
  ⟨f, by
      obtain ⟨R₀, _, hR₀_sub⟩ := hsupp
      refine contDiff_iff_contDiffAt.mpr fun t₀ ↦ ?_
      by_cases ht₀ : 0 < t₀
      · have hev : f =ᶠ[nhds t₀] fun t ↦ u (Real.log t) := by
          filter_upwards [isOpen_Ioi.mem_nhds ht₀] with t (ht : 0 < t)
          simp [f, ht]
        exact (u.contDiff.contDiffAt.comp t₀
          (Real.contDiffAt_log.mpr ht₀.ne')).congr_of_eventuallyEq hev
      · have ht₀_lt : t₀ < Real.exp (-R₀) := lt_of_le_of_lt (not_lt.mp ht₀) (Real.exp_pos _)
        have hev : f =ᶠ[nhds t₀] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds ht₀_lt] with t (ht : t < Real.exp (-R₀))
          exact image_eq_zero_of_notMem_tsupport fun hm ↦ not_le_of_gt ht (hR₀_sub hm).1
        exact contDiffAt_const.congr_of_eventuallyEq hev,
    by
      obtain ⟨R₀, _, hR₀_sub⟩ := hsupp
      exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((subset_tsupport f).trans hR₀_sub),
    by
      obtain ⟨R₀, _, hR₀_sub⟩ := hsupp
      exact hR₀_sub.trans fun t ht ↦ lt_of_lt_of_le (Real.exp_pos (-R₀)) ht.1⟩

/-- Pointwise evaluation of `pushforwardLogTestFunction`. -/
@[simp, grind =]
theorem pushforwardLogTestFunction_apply (u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) (t : ℝ) :
    pushforwardLogTestFunction u t = if 0 < t then u (Real.log t) else 0 :=
  rfl

/-- Unfolding lemma for the underlying function of `pushforwardLogTestFunction`. -/
lemma pushforwardLogTestFunction_def (u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) :
    (pushforwardLogTestFunction u : ℝ → ℝ) = fun t ↦ if 0 < t then u (Real.log t) else 0 :=
  rfl

/-- `pushforwardLogTestFunction` is additive on $\mathcal{D}(\mathbb{R}, \mathbb{R})$. -/
lemma pushforwardLogTestFunction_add (u₁ u₂ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) :
    pushforwardLogTestFunction (u₁ + u₂) =
      pushforwardLogTestFunction u₁ + pushforwardLogTestFunction u₂ := by
  ext t; by_cases ht : 0 < t <;> simp [ht]

/-- `pushforwardLogTestFunction` commutes with real scalar multiplication. -/
lemma pushforwardLogTestFunction_smul (c : ℝ) (u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) :
    pushforwardLogTestFunction (c • u) = c • pushforwardLogTestFunction u := by
  ext t; by_cases ht : 0 < t <;> simp [ht]

/-- `pullbackExpTestFunction` is a left inverse to `pushforwardLogTestFunction`. -/
@[simp, grind =]
theorem pullbackExpTestFunction_pushforwardLogTestFunction
    (u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) :
    pullbackExpTestFunction (pushforwardLogTestFunction u) = u := by
  ext x
  simp [Real.exp_pos x, Real.log_exp]

/-- `pushforwardLogTestFunction` is a left inverse to `pullbackExpTestFunction`. -/
@[simp, grind =]
theorem pushforwardLogTestFunction_pullbackExpTestFunction
    (v : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    pushforwardLogTestFunction (pullbackExpTestFunction v) = v := by
  ext t
  by_cases ht : 0 < t
  · simp [ht, Real.exp_log ht]
  · simp only [pushforwardLogTestFunction_apply, ht, ↓reduceIte]
    exact (image_eq_zero_of_notMem_tsupport fun hm ↦ ht (v.tsupport_subset hm)).symm

/-- Canonical $\mathbb{R}$-linear equivalence between $\mathcal{D}((0, \infty), \mathbb{R})$ and
$\mathcal{D}(\mathbb{R}, \mathbb{R})$ given by pullback along $\exp$ and pushforward along
$\log$. -/
noncomputable def pullbackExpTestFunctionLinearEquiv :
    𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ) ≃ₗ[ℝ] 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) where
  toFun := pullbackExpTestFunction
  invFun := pushforwardLogTestFunction
  left_inv := pushforwardLogTestFunction_pullbackExpTestFunction
  right_inv := pullbackExpTestFunction_pushforwardLogTestFunction
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Forward application of `pullbackExpTestFunctionLinearEquiv` equals
`pullbackExpTestFunction`. -/
@[simp, grind =]
lemma pullbackExpTestFunctionLinearEquiv_apply (v : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    pullbackExpTestFunctionLinearEquiv v = pullbackExpTestFunction v :=
  rfl

/-- Inverse application of `pullbackExpTestFunctionLinearEquiv` equals
`pushforwardLogTestFunction`. -/
@[simp, grind =]
lemma pullbackExpTestFunctionLinearEquiv_symm_apply
    (u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) :
    pullbackExpTestFunctionLinearEquiv.symm u = pushforwardLogTestFunction u :=
  rfl

/-- Pushforward Borel measure $\nu = \exp_* \mu$ on $\mathbb{R}$ associated with a Borel measure
$\mu$ on $\mathbb{R}$, concentrated on $(0, \infty)$. -/
noncomputable def expPushforwardMeasure (μ : Measure ℝ) : Measure ℝ :=
  μ.map Real.exp

/-- Unfolding lemma for `expPushforwardMeasure`. -/
lemma expPushforwardMeasure_def (μ : Measure ℝ) : expPushforwardMeasure μ = μ.map Real.exp :=
  rfl

/-- The exponential pushforward of the zero measure is the zero measure. -/
@[simp, grind =]
lemma expPushforwardMeasure_zero : expPushforwardMeasure 0 = 0 :=
  Measure.map_zero _

/-- The exponential pushforward of `Measure.dirac x` is `Measure.dirac (Real.exp x)`. -/
@[simp, grind =]
lemma expPushforwardMeasure_dirac (x : ℝ) :
    expPushforwardMeasure (Measure.dirac x) = Measure.dirac (Real.exp x) := by
  rw [expPushforwardMeasure_def, Measure.map_dirac' Real.continuous_exp.measurable]

/-- The pushforward measure `expPushforwardMeasure` of $\mu$ assigns measure $0$ to
$(-\infty, 0]$. -/
@[simp, grind =]
theorem expPushforwardMeasure_Iic_zero (μ : Measure ℝ) :
    expPushforwardMeasure μ (Iic 0) = 0 := by
  rw [expPushforwardMeasure_def, Measure.map_apply Real.continuous_exp.measurable measurableSet_Iic]
  have hpre : Real.exp ⁻¹' Iic (0 : ℝ) = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ not_le_of_gt (Real.exp_pos x) hx
  simp [hpre]

/-- Restricting `expPushforwardMeasure` of $\mu$ to $(0, \infty)$ leaves it unchanged. -/
@[simp, grind =]
theorem expPushforwardMeasure_restrict_Ioi (μ : Measure ℝ) :
    (expPushforwardMeasure μ).restrict (Ioi 0) = expPushforwardMeasure μ := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff, show {t : ℝ | ¬ t ∈ Ioi (0 : ℝ)} = Iic 0 from compl_Ioi]
  exact expPushforwardMeasure_Iic_zero μ

/-- Every compact subset $K \subseteq (0, \infty)$ has finite `expPushforwardMeasure` of $\mu$
whenever $\mu$ is locally finite on $\mathbb{R}$. -/
theorem expPushforwardMeasure_compact_lt_top {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {K : Set ℝ} (hK : IsCompact K) (hK_pos : K ⊆ Ioi 0) :
    expPushforwardMeasure μ K < ⊤ := by
  rw [expPushforwardMeasure_def, Measure.map_apply Real.continuous_exp.measurable hK.measurableSet]
  by_cases hne : K.Nonempty
  · obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := hK.exists_isLeast hne
    obtain ⟨b₀, _, hb₀_max⟩ := hK.exists_isGreatest hne
    have ha₀_pos : 0 < a₀ := hK_pos ha₀_mem
    have hsub : Real.exp ⁻¹' K ⊆ Icc (Real.log a₀) (Real.log b₀) := fun x hx ↦ by
      have h1 := Real.log_le_log ha₀_pos (ha₀_min hx)
      have h2 := Real.log_le_log (Real.exp_pos x) (hb₀_max hx)
      rw [Real.log_exp] at h1 h2
      exact ⟨h1, h2⟩
    exact (measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top
  · rw [not_nonempty_iff_eq_empty.mp hne, preimage_empty, measure_empty]
    exact ENNReal.zero_lt_top

/-- Change-of-variables identity on $(0, \infty)$ for test functions
$v \in \mathcal{D}((0, \infty), \mathbb{R})$ against `expPushforwardMeasure` of $\mu$. -/
theorem integral_testFunction_expPushforwardMeasure (μ : Measure ℝ)
    (v : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    ∫ t in Ioi (0 : ℝ), v t ∂(expPushforwardMeasure μ) =
      ∫ x : ℝ, pullbackExpTestFunction v x ∂μ := by
  rw [expPushforwardMeasure_restrict_Ioi, expPushforwardMeasure_def,
    integral_map Real.continuous_exp.aemeasurable v.continuous.aestronglyMeasurable]
  simp only [pullbackExpTestFunction_apply]

private lemma aestronglyMeasurable_log_rpow_mul_rpow_neg_expPushforwardMeasure
    (μ : Measure ℝ) (κ γ : ℝ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (1 + |Real.log t|) ^ κ * t ^ (-γ))
      (expPushforwardMeasure μ) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 + |Real.log t|) ^ κ * t ^ (-γ)) (Ioi 0) :=
    (((continuousOn_const.add ((Real.continuousOn_log.mono fun _ ht ↦
      mem_compl_singleton_iff.mpr (mem_Ioi.mp ht).ne').abs)).rpow_const fun _ _ ↦
        Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)).ne').mul
      (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne'))
  rw [← expPushforwardMeasure_restrict_Ioi μ]
  exact hcont.aestronglyMeasurable measurableSet_Ioi

private lemma log_rpow_mul_rpow_neg_exp (κ γ x : ℝ) :
    (1 + |Real.log (Real.exp x)|) ^ κ * (Real.exp x) ^ (-γ) =
      (1 + |x|) ^ κ * Real.exp (-γ * x) := by
  rw [Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]
  ring_nf

/-- Exact equivalence between $(0, \infty)$ log-power/power moment integrability against
`expPushforwardMeasure` of $\mu$ and two-sided exponential-polynomial integrability against
$\mu$. -/
theorem integrableOn_Ioi_log_rpow_mul_rpow_neg_iff (μ : Measure ℝ) (κ γ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (1 + |Real.log t|) ^ κ * t ^ (-γ)) (Ioi 0)
      (expPushforwardMeasure μ) ↔
      Integrable (fun x : ℝ ↦ (1 + |x|) ^ κ * Real.exp (-γ * x)) μ := by
  rw [IntegrableOn, expPushforwardMeasure_restrict_Ioi, expPushforwardMeasure_def,
    integrable_map_measure (aestronglyMeasurable_log_rpow_mul_rpow_neg_expPushforwardMeasure μ κ γ)
      Real.continuous_exp.aemeasurable]
  exact integrable_congr (ae_of_all _ (log_rpow_mul_rpow_neg_exp κ γ))

/-- Moment-integral identity $\int_{(0, \infty)} (1 + |\log t|)^\kappa t^{-\gamma}\,d(\exp_*\mu)(t)
= \int_{\mathbb{R}} (1 + |x|)^\kappa e^{-\gamma x}\,d\mu(x)$. -/
theorem integral_Ioi_log_rpow_mul_rpow_neg_expPushforwardMeasure (μ : Measure ℝ) (κ γ : ℝ) :
    ∫ t in Ioi (0 : ℝ), (1 + |Real.log t|) ^ κ * t ^ (-γ) ∂(expPushforwardMeasure μ) =
      ∫ x : ℝ, (1 + |x|) ^ κ * Real.exp (-γ * x) ∂μ := by
  rw [expPushforwardMeasure_restrict_Ioi, expPushforwardMeasure_def,
    integral_map Real.continuous_exp.aemeasurable
      (aestronglyMeasurable_log_rpow_mul_rpow_neg_expPushforwardMeasure μ κ γ)]
  exact integral_congr_ae (ae_of_all _ (log_rpow_mul_rpow_neg_exp κ γ))

/-- **Multiplicative $(0, \infty)$ pushforward log-power moment theorem**: if $\mu$ is a locally
finite Borel measure on $\mathbb{R}$, $\alpha, \beta, C \in \mathbb{R}$, $m, k \in \mathbb{N}$,
and every
nonnegative $u \in \mathcal{D}(\mathbb{R}, \mathbb{R})$ satisfying
$(1 + |x|)^k |\partial^j u(x)| \le M (e^{-\alpha x} + e^{-\beta x})$ for all $j \le m$ and
$x \in \mathbb{R}$ ($M \ge 0$) obeys $\int_{\mathbb{R}} u\,d\mu \le C M$, then for every
$\gamma \in (\alpha, \beta)$ and every $\kappa \in \mathbb{R}$,
$t \mapsto (1 + |\log t|)^\kappa t^{-\gamma}$ is integrable on $(0, \infty)$ with respect to
`expPushforwardMeasure` of $\mu$. -/
theorem integrableOn_Ioi_log_rpow_mul_rpow_neg_of_two_sided_seminorm_bound
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {α β C : ℝ} {m k : ℕ}
    (hsem : ∀ (u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) (M : ℝ),
      (∀ x, 0 ≤ u x) → 0 ≤ M →
      (∀ j ≤ m, ∀ x : ℝ,
        (1 + |x|) ^ k * |iteratedDeriv j u x| ≤ M * (Real.exp (-α * x) + Real.exp (-β * x))) →
      ∫ x : ℝ, u x ∂μ ≤ C * M)
    {γ : ℝ} (hαγ : α < γ) (hγβ : γ < β) (κ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (1 + |Real.log t|) ^ κ * t ^ (-γ)) (Ioi 0)
      (expPushforwardMeasure μ) :=
  (integrableOn_Ioi_log_rpow_mul_rpow_neg_iff μ κ γ).mpr
    (integrable_rpow_one_add_abs_mul_exp_of_two_sided_seminorm_bound hsem hαγ hγβ κ)

/-- If $\mu$ is a locally finite Borel measure on $\mathbb{R}$, $\alpha, \beta, C \in \mathbb{R}$,
$m, k \in \mathbb{N}$, and every nonnegative $u \in \mathcal{D}(\mathbb{R}, \mathbb{R})$ satisfying
$(1 + |x|)^k |\partial^j u(x)| \le M (e^{-\alpha x} + e^{-\beta x})$ for all $j \le m$ and
$x \in \mathbb{R}$ ($M \ge 0$) obeys $\int_{\mathbb{R}} u\,d\mu \le C M$, then
$t \mapsto t^{-\gamma}$ is integrable on $(0, \infty)$ with respect to `expPushforwardMeasure` of
$\mu$ for every $\gamma \in (\alpha, \beta)$. -/
theorem integrableOn_Ioi_rpow_neg_of_two_sided_seminorm_bound
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {α β C : ℝ} {m k : ℕ}
    (hsem : ∀ (u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) (M : ℝ),
      (∀ x, 0 ≤ u x) → 0 ≤ M →
      (∀ j ≤ m, ∀ x : ℝ,
        (1 + |x|) ^ k * |iteratedDeriv j u x| ≤ M * (Real.exp (-α * x) + Real.exp (-β * x))) →
      ∫ x : ℝ, u x ∂μ ≤ C * M)
    {γ : ℝ} (hαγ : α < γ) (hγβ : γ < β) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-γ)) (Ioi 0) (expPushforwardMeasure μ) := by
  simpa using integrableOn_Ioi_log_rpow_mul_rpow_neg_of_two_sided_seminorm_bound
    hsem hαγ hγβ 0

/-- **Schwartz–Riesz positive distribution theorem on $(0, \infty)$**: every positive
$\mathbb{R}$-linear functional $\Lambda : \mathcal{D}((0, \infty), \mathbb{R}) \to \mathbb{R}$ is
represented by a unique Borel measure $\nu$ on $\mathbb{R}$ concentrated on $(0, \infty)$
($\nu((-\infty, 0]) = 0$), finite on compact subsets of $(0, \infty)$, and satisfying
$\Lambda(v) = \int_{(0, \infty)} v(t)\,d\nu(t)$ for all $v \in \mathcal{D}((0, \infty),
\mathbb{R})$. -/
theorem existsUnique_measure_Ioi_of_positiveLinear_testFunction
    (Λ : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ v : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ), (∀ t, 0 ≤ v t) → 0 ≤ Λ v) :
    ∃! ν : Measure ℝ, ν (Iic 0) = 0 ∧
      (∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 → ν K < ⊤) ∧
      ∀ v : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ), Λ v = ∫ t in Ioi (0 : ℝ), v t ∂ν := by
  let Λ_real : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) →ₗ[ℝ] ℝ :=
    Λ.comp pullbackExpTestFunctionLinearEquiv.symm.toLinearMap
  have hpos_real : ∀ u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ), (∀ x, 0 ≤ u x) → 0 ≤ Λ_real u :=
    fun u hu ↦ hpos _ fun t ↦ by
      by_cases ht : 0 < t <;> simp [ht, hu (Real.log t)]
  obtain ⟨μ, ⟨hμ_loc, hμ_eq⟩, hμ_uniq⟩ :=
    existsUnique_measure_of_positiveLinear_testFunction Λ_real hpos_real
  have : IsLocallyFiniteMeasure μ := hμ_loc
  refine ⟨expPushforwardMeasure μ, ⟨expPushforwardMeasure_Iic_zero μ,
    fun K hK hK_pos ↦ expPushforwardMeasure_compact_lt_top hK hK_pos, fun v ↦ ?_⟩, ?_⟩
  · rw [integral_testFunction_expPushforwardMeasure, ← hμ_eq (pullbackExpTestFunction v)]
    simp [Λ_real]
  · intro ν ⟨hν_zero, hν_comp, hν_eq⟩
    have hν_restrict : ν.restrict (Ioi 0) = ν := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      rwa [ae_iff, show {t : ℝ | ¬ t ∈ Ioi (0 : ℝ)} = Iic 0 from compl_Ioi]
    let μ' : Measure ℝ := ν.map Real.log
    have hμ'_loc : IsLocallyFiniteMeasure μ' := by
      refine ⟨fun x ↦ ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩⟩
      rw [Measure.map_apply Real.measurable_log measurableSet_Icc]
      have hsub : Real.log ⁻¹' Icc (x - 1) (x + 1) ⊆
          Iic 0 ∪ Icc (Real.exp (x - 1)) (Real.exp (x + 1)) := fun t ht ↦ by
        rcases le_or_gt t 0 with ht0 | ht0
        · exact Or.inl ht0
        · refine Or.inr ?_
          rw [← Real.exp_log ht0]
          exact ⟨Real.exp_le_exp.mpr ht.1, Real.exp_le_exp.mpr ht.2⟩
      refine (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt ?_)
      rw [hν_zero, zero_add]
      exact hν_comp _ isCompact_Icc fun t ht ↦ lt_of_lt_of_le (Real.exp_pos _) ht.1
    have hμ'_eq : ∀ u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ),
        Λ_real u = ∫ x : ℝ, u x ∂μ' := by
      intro u
      rw [integral_map Real.measurable_log.aemeasurable u.continuous.aestronglyMeasurable]
      simp only [Λ_real, LinearMap.comp_apply, LinearEquiv.coe_coe,
        pullbackExpTestFunctionLinearEquiv_symm_apply]
      rw [hν_eq (pushforwardLogTestFunction u), hν_restrict]
      refine integral_congr_ae ?_
      have hae : ∀ᵐ t ∂ν, 0 < t := by
        rwa [ae_iff, show {t : ℝ | ¬ 0 < t} = Iic 0 by ext t; simp]
      filter_upwards [hae] with t ht
      simp [ht]
    have hμ'_eq_μ : μ' = μ := hμ_uniq μ' ⟨hμ'_loc, hμ'_eq⟩
    rw [← hμ'_eq_μ]
    ext s hs
    rw [expPushforwardMeasure_def, Measure.map_apply Real.continuous_exp.measurable hs,
      Measure.map_apply Real.measurable_log (hs.preimage Real.continuous_exp.measurable)]
    have hdiff1 : ν (s \ (Real.log ⁻¹' (Real.exp ⁻¹' s))) = 0 := by
      refine measure_mono_null (fun t ⟨hts, hnot⟩ ↦ ?_) hν_zero
      by_contra ht_pos
      have ht0 : 0 < t := lt_of_not_ge ht_pos
      exact hnot (by simpa [Real.exp_log ht0] using hts)
    have hdiff2 : ν ((Real.log ⁻¹' (Real.exp ⁻¹' s)) \ s) = 0 := by
      refine measure_mono_null (fun t ⟨hmem, hnot⟩ ↦ ?_) hν_zero
      by_contra ht_pos
      have ht0 : 0 < t := lt_of_not_ge ht_pos
      exact hnot (by simpa [Real.exp_log ht0] using hmem)
    exact measure_congr (ae_iff.mpr (by
      have hsymm : {t | ¬(t ∈ s ↔ t ∈ Real.log ⁻¹' (Real.exp ⁻¹' s))} ⊆
          (s \ (Real.log ⁻¹' (Real.exp ⁻¹' s))) ∪ ((Real.log ⁻¹' (Real.exp ⁻¹' s)) \ s) := by
        intro t ht
        by_cases h1 : t ∈ s
        · exact Or.inl ⟨h1, fun h2 ↦ ht (by simp [h1, h2])⟩
        · exact Or.inr ⟨by by_contra h2; exact ht (by simp [h1, h2]), h1⟩
      exact measure_mono_null hsymm (measure_union_null hdiff1 hdiff2)))

end MultiplicativePushforwardIoi
