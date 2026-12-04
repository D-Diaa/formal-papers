/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Renyi.Divergence

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity

/-!
# Measure Warmness, Generalized $\chi^q$-Divergence, and Divergence Comparison Hierarchy

This module develops measure warmness (`InformationTheory.IsWarm`), the generalized
$\chi^q$-divergence (`InformationTheory.chiQDiv`), and the canonical divergence comparison
hierarchy linking total variation distance, Kullback–Leibler divergence, Rényi divergence,
Pearson $\chi^2$-divergence, and max-divergence on general measurable spaces.

All theorems in this module are proved under standard Lean axioms.

## Main definitions

* `InformationTheory.IsWarm`: $M$-warmness $\mu(A) \le M \nu(A)$ for all measurable sets $A$.
* `InformationTheory.chiQDiv`: generalized $\chi^q$-divergence $H_q(\mu \Vert \nu) - 1$.

## Main results

* `InformationTheory.isWarm_iff_le_smul`, `InformationTheory.isWarm_self`,
  `InformationTheory.IsWarm.mono`, `InformationTheory.IsWarm.trans`,
  `InformationTheory.IsWarm.absolutelyContinuous`, `InformationTheory.isWarm_top_iff`,
  `InformationTheory.IsWarm.ae_rnDeriv_le`: structural properties of warmness and Radon–Nikodym
  domination.
* `InformationTheory.IsWarm.map`, `InformationTheory.IsWarm.comp_right`,
  `InformationTheory.IsWarm.prod`: stability of warmness under measurable pushforwards,
  Markov-kernel composition, and product measures.
* `InformationTheory.maxDiv_le_iff_isWarm`, `InformationTheory.maxDiv_le_ofReal_iff_isWarm`,
  `InformationTheory.isWarm_ofReal_iff_maxDiv_le_log`, `InformationTheory.isWarm_exp_maxDiv`:
  equivalence between measure warmness and max-divergence $D_\infty(\mu \Vert \nu)$.
* `InformationTheory.isWarm_restrict_smul`, `InformationTheory.maxDiv_restrict_smul_le`:
  warmness and max-divergence bounds for normalized measure restrictions.
* `InformationTheory.chiQDiv_self`, `InformationTheory.chiQDiv_two`,
  `InformationTheory.chiQDiv_add_one`, `InformationTheory.chiQDiv_eq_zero_iff`,
  `InformationTheory.renyiDiv_ofReal_eq_chiQDiv`, `InformationTheory.chiQDiv_map_le`,
  `InformationTheory.chiQDiv_comp_right_le`,
  `InformationTheory.hellingerIntegral_le_rpow_of_isWarm`,
  `InformationTheory.chiQDiv_le_rpow_sub_one_of_isWarm`: properties, Rényi bridge, data
  processing, and warmness upper bounds for $\chi^q$-divergence.
* `InformationTheory.two_mul_etvDist_div_two_sq_le_klDiv`,
  `InformationTheory.klDiv_le_renyiDiv_of_one_le`, `InformationTheory.klDiv_le_renyiDiv_two`,
  `InformationTheory.renyiDiv_two_le_chiSqDiv`, `InformationTheory.renyiDiv_le_maxDiv`:
  the divergence ordering
  $2(\mathrm{TV}/2)^2 \le D_{\mathrm{KL}} \le D_2 \le \chi^2$ and $D_\alpha \le D_\infty$.
* `InformationTheory.exists_bool_isWarm_and_not_eq`,
  `InformationTheory.exists_bool_chiQDiv_pos_lt_top`: non-vacuity witnesses on `Bool`.

## References

* T. van Erven and P. Harremoës, *Rényi Divergence and Kullback-Leibler Divergence*,
  IEEE Trans. Inform. Theory **60** (2014), no. 7, 3797–3820,
  `doi:10.1109/tit.2014.2320500`, `arXiv:1206.2459`.
* F. Liese and I. Vajda, *On Divergences and Informations in Statistics and Information Theory*,
  IEEE Trans. Inform. Theory **52** (2006), no. 10, 4394–4412,
  `doi:10.1109/tit.2006.881731`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Measure warmness -/

section Warmness

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A measure $\mu$ is **$M$-warm** with respect to a reference measure $\nu$ if
$\mu(A) \le M \cdot \nu(A)$ for every measurable set $A$. -/
def IsWarm (M : ℝ≥0∞) (μ ν : Measure X) : Prop :=
  ∀ A : Set X, MeasurableSet A → μ A ≤ M * ν A

/-- Definitional unfolding of `IsWarm`. -/
theorem isWarm_def (M : ℝ≥0∞) (μ ν : Measure X) :
    IsWarm M μ ν = ∀ A : Set X, MeasurableSet A → μ A ≤ M * ν A := by
  rfl

/-- Characterization of `IsWarm` by setwise domination over all measurable sets. -/
@[simp, grind =]
theorem isWarm_iff {M : ℝ≥0∞} {μ ν : Measure X} :
    IsWarm M μ ν ↔ ∀ A : Set X, MeasurableSet A → μ A ≤ M * ν A := by
  rfl

/-- Measure warmness `IsWarm M μ ν` is equivalent to the measure-order inequality
$\mu \le M \cdot \nu$. -/
theorem isWarm_iff_le_smul {M : ℝ≥0∞} {μ ν : Measure X} :
    IsWarm M μ ν ↔ μ ≤ M • ν := by
  rw [Measure.le_iff]
  simp only [isWarm_iff, _root_.smul_apply, smul_eq_mul]

/-- Every measure is $M$-warm with respect to itself whenever $1 \le M$. -/
theorem isWarm_self {M : ℝ≥0∞} (hM : 1 ≤ M) (μ : Measure X) : IsWarm M μ μ := by
  intro A _
  calc
    μ A = 1 * μ A := (one_mul _).symm
    _ ≤ M * μ A := mul_le_mul_left hM (μ A)

/-- Monotonicity of warmness in the warmness parameter $M$. -/
theorem IsWarm.mono {M₁ M₂ : ℝ≥0∞} {μ ν : Measure X}
    (h : IsWarm M₁ μ ν) (hM : M₁ ≤ M₂) : IsWarm M₂ μ ν := by
  intro A hA
  exact (h A hA).trans (mul_le_mul_left hM (ν A))

/-- Transitivity of warmness: if $\mu$ is $M_1$-warm with respect to $\nu$ and $\nu$ is
$M_2$-warm with respect to $\rho$, then $\mu$ is $(M_1 M_2)$-warm with respect to $\rho$. -/
theorem IsWarm.trans {M₁ M₂ : ℝ≥0∞} {μ ν ρ : Measure X}
    (h₁ : IsWarm M₁ μ ν) (h₂ : IsWarm M₂ ν ρ) : IsWarm (M₁ * M₂) μ ρ := by
  intro A hA
  calc
    μ A ≤ M₁ * ν A := h₁ A hA
    _ ≤ M₁ * (M₂ * ρ A) := mul_le_mul_right (h₂ A hA) M₁
    _ = M₁ * M₂ * ρ A := (mul_assoc M₁ M₂ (ρ A)).symm

/-- Warmness implies absolute continuity $\mu \ll \nu$. -/
theorem IsWarm.absolutelyContinuous {M : ℝ≥0∞} {μ ν : Measure X}
    (h : IsWarm M μ ν) : μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hνA ↦ ?_
  have hle := h A hA
  rw [hνA, mul_zero, nonpos_iff_eq_zero] at hle
  exact hle

/-- Under the extended-nonnegative convention $\infty \cdot 0 = 0$, $\infty$-warmness is
equivalent to absolute continuity $\mu \ll \nu$. -/
theorem isWarm_top_iff {μ ν : Measure X} : IsWarm ∞ μ ν ↔ μ ≪ ν := by
  refine ⟨IsWarm.absolutelyContinuous, fun hμν A _ ↦ ?_⟩
  rcases eq_or_ne (ν A) 0 with h0 | hne
  · simp [hμν h0]
  · rw [ENNReal.top_mul hne]
    exact le_top

/-- If $\mu$ is $M$-warm with respect to a $\sigma$-finite measure $\nu$, then the
Radon–Nikodym derivative $\frac{d\mu}{d\nu}$ is bounded $\nu$-almost everywhere by $M$. -/
theorem IsWarm.ae_rnDeriv_le {M : ℝ≥0∞} {μ ν : Measure X} [SigmaFinite ν]
    (h : IsWarm M μ ν) : μ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ M := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv μ ν)
    fun s hs _ ↦ ?_
  calc
    ∫⁻ x in s, μ.rnDeriv ν x ∂ν ≤ μ s := Measure.setLIntegral_rnDeriv_le s
    _ ≤ M * ν s := h s hs
    _ = ∫⁻ _ in s, M ∂ν := by simp

/-- Warmness is preserved under pushforward by any measurable map. -/
theorem IsWarm.map {M : ℝ≥0∞} {μ ν : Measure X}
    (h : IsWarm M μ ν) {g : X → Y} (hg : Measurable g) :
    IsWarm M (μ.map g) (ν.map g) := by
  intro A hA
  rw [Measure.map_apply hg hA, Measure.map_apply hg hA]
  exact h (g ⁻¹' A) (hg hA)

/-- Warmness is preserved under composition with any kernel $\kappa$. -/
theorem IsWarm.comp_right {M : ℝ≥0∞} {μ ν : Measure X}
    (h : IsWarm M μ ν) (κ : Kernel X Y) :
    IsWarm M (κ ∘ₘ μ) (κ ∘ₘ ν) := by
  have hle : μ ≤ M • ν := isWarm_iff_le_smul.mp h
  intro A hA
  rw [Measure.bind_apply hA κ.aemeasurable, Measure.bind_apply hA κ.aemeasurable,
    ← smul_eq_mul, ← lintegral_smul_measure]
  exact lintegral_mono' hle le_rfl

/-- Product stability of warmness: if $\mu_1$ is $M_1$-warm with respect to $\nu_1$ and
$\mu_2$ is $M_2$-warm with respect to $\nu_2$, then $\mu_1 \otimes \mu_2$ is
$(M_1 M_2)$-warm with respect to $\nu_1 \otimes \nu_2$. -/
theorem IsWarm.prod {M₁ M₂ : ℝ≥0∞} {μ₁ ν₁ : Measure X} {μ₂ ν₂ : Measure Y}
    [SFinite μ₂] [SFinite ν₂]
    (h₁ : IsWarm M₁ μ₁ ν₁) (h₂ : IsWarm M₂ μ₂ ν₂) :
    IsWarm (M₁ * M₂) (μ₁.prod μ₂) (ν₁.prod ν₂) := by
  have hle₁ : μ₁ ≤ M₁ • ν₁ := isWarm_iff_le_smul.mp h₁
  intro A hA
  rw [Measure.prod_apply hA, Measure.prod_apply hA]
  have hslice : ∀ x : X, μ₂ (Prod.mk x ⁻¹' A) ≤ M₂ * ν₂ (Prod.mk x ⁻¹' A) := fun x ↦
    h₂ _ (measurable_prodMk_left hA)
  calc
    ∫⁻ x, μ₂ (Prod.mk x ⁻¹' A) ∂μ₁
        ≤ ∫⁻ x, M₂ * ν₂ (Prod.mk x ⁻¹' A) ∂μ₁ := lintegral_mono hslice
    _ = M₂ * ∫⁻ x, ν₂ (Prod.mk x ⁻¹' A) ∂μ₁ :=
        lintegral_const_mul _ (measurable_measure_prodMk_left hA)
    _ ≤ M₂ * ∫⁻ x, ν₂ (Prod.mk x ⁻¹' A) ∂(M₁ • ν₁) :=
        mul_le_mul_right (lintegral_mono' hle₁ le_rfl) M₂
    _ = M₂ * (M₁ * ∫⁻ x, ν₂ (Prod.mk x ⁻¹' A) ∂ν₁) := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ = M₁ * M₂ * ∫⁻ x, ν₂ (Prod.mk x ⁻¹' A) ∂ν₁ := by rw [← mul_assoc, mul_comm M₂ M₁]

/-- Equivalence between finite max-divergence bounds and measure warmness for $\sigma$-finite
measures. -/
theorem maxDiv_le_iff_isWarm {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    {c : ℝ≥0∞} (hc : c ≠ ∞) :
    maxDiv μ ν ≤ c ↔ IsWarm (EReal.exp (c : EReal)) μ ν := by
  rw [maxDiv_le_iff hc, isWarm_iff_le_smul]

/-- Equivalence between real-threshold max-divergence bounds and real-parameter warmness for
$\sigma$-finite measures. -/
theorem maxDiv_le_ofReal_iff_isWarm {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    {c : ℝ} (hc : 0 ≤ c) :
    maxDiv μ ν ≤ ENNReal.ofReal c ↔ IsWarm (ENNReal.ofReal (Real.exp c)) μ ν := by
  rw [maxDiv_le_ofReal_iff hc, isWarm_iff_le_smul]

/-- For $M \ge 1$ and $\sigma$-finite measures $\mu, \nu$, $\mathrm{ofReal}(M)$-warmness is
equivalent to $D_\infty(\mu \Vert \nu) \le \mathrm{ofReal}(\log M)$. -/
theorem isWarm_ofReal_iff_maxDiv_le_log {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    {M : ℝ} (hM : 1 ≤ M) :
    IsWarm (ENNReal.ofReal M) μ ν ↔ maxDiv μ ν ≤ ENNReal.ofReal (Real.log M) := by
  have hlog : 0 ≤ Real.log M := Real.log_nonneg hM
  have hpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  rw [maxDiv_le_ofReal_iff_isWarm hlog, Real.exp_log hpos]

/-- Whenever $D_\infty(\mu \Vert \nu) < \infty$, $\mu$ is $\exp(D_\infty(\mu \Vert \nu))$-warm
with respect to $\nu$. -/
theorem isWarm_exp_maxDiv {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    (hfin : maxDiv μ ν ≠ ∞) :
    IsWarm (EReal.exp (maxDiv μ ν : EReal)) μ ν :=
  (maxDiv_le_iff_isWarm hfin).mp le_rfl

/-- The normalized restriction $(\nu(S))^{-1} \cdot (\nu|_S)$ is $(\nu(S))^{-1}$-warm with
respect to $\nu$. -/
theorem isWarm_restrict_smul (ν : Measure X) (S : Set X) :
    IsWarm (ν S)⁻¹ ((ν S)⁻¹ • ν.restrict S) ν := by
  intro A _
  rw [_root_.smul_apply, smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_le_self A) (ν S)⁻¹

/-- For a probability measure $\nu$ and a set $S$ with $\nu(S) > 0$, the normalized restriction
$(\nu(S))^{-1} \cdot (\nu|_S)$ has max-divergence at most $-\log \nu(S)$ with respect to
$\nu$. -/
theorem maxDiv_restrict_smul_le {ν : Measure X} [IsProbabilityMeasure ν]
    {S : Set X} (hS : 0 < ν S) :
    maxDiv ((ν S)⁻¹ • ν.restrict S) ν ≤ ENNReal.ofReal (-Real.log (ν.real S)) := by
  have hS_ne_zero : ν S ≠ 0 := ne_of_gt hS
  have hS_ne_top : ν S ≠ ∞ := measure_ne_top ν S
  have hprob : IsProbabilityMeasure ((ν S)⁻¹ • ν.restrict S) := by
    refine ⟨?_⟩
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hS_ne_zero hS_ne_top]
  have hreal_pos : 0 < ν.real S := ENNReal.toReal_pos hS_ne_zero hS_ne_top
  have hreal_le : ν.real S ≤ 1 := by
    simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (s := S))
  have hinv_ge : 1 ≤ (ν.real S)⁻¹ := one_le_inv₀ hreal_pos |>.mpr hreal_le
  have hwarm_ofReal : IsWarm (ENNReal.ofReal (ν.real S)⁻¹) ((ν S)⁻¹ • ν.restrict S) ν := by
    have hinv_eq : ENNReal.ofReal (ν.real S)⁻¹ = (ν S)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hreal_pos, Measure.real, ENNReal.ofReal_toReal hS_ne_top]
    rw [hinv_eq]
    exact isWarm_restrict_smul ν S
  have hle := (isWarm_ofReal_iff_maxDiv_le_log hinv_ge).mp hwarm_ofReal
  simpa [Real.log_inv] using hle

end Warmness

/-! ### Generalized $\chi^q$-divergence -/

section ChiQDiv

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The **generalized $\chi^q$-divergence** $\chi^q(\mu \Vert \nu) \coloneqq
H_q(\mu \Vert \nu) - 1$, where $H_q(\mu \Vert \nu)$ is the Hellinger integral of order $q$. -/
noncomputable def chiQDiv (q : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  hellingerIntegral q μ ν - 1

/-- Definitional unfolding of `chiQDiv`. -/
theorem chiQDiv_def (q : ℝ) (μ ν : Measure X) :
    chiQDiv q μ ν = hellingerIntegral q μ ν - 1 := by
  rfl

/-- Self $\chi^q$-divergence vanishes for every probability measure and $q \ge 0$. -/
@[simp, grind =]
theorem chiQDiv_self (μ : Measure X) [IsProbabilityMeasure μ] {q : ℝ} (hq : 0 ≤ q) :
    chiQDiv q μ μ = 0 := by
  rw [chiQDiv_def, hellingerIntegral_self μ hq, measure_univ, tsub_self]

/-- At $q = 2$, the generalized $\chi^q$-divergence coincides with the Pearson
$\chi^2$-divergence for probability measures. -/
theorem chiQDiv_two {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    chiQDiv 2 μ ν = chiSqDiv μ ν := by
  rw [chiQDiv_def, hellingerIntegral_two_eq_chiSqDiv_add_one,
    ENNReal.add_sub_cancel_right ENNReal.one_ne_top]

/-- For $q > 1$ and probability measures $\mu, \nu$, $\chi^q(\mu \Vert \nu) + 1 =
H_q(\mu \Vert \nu)$. -/
theorem chiQDiv_add_one {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q : ℝ} (hq : 1 < q) :
    chiQDiv q μ ν + 1 = hellingerIntegral q μ ν := by
  rw [chiQDiv_def, tsub_add_cancel_of_le (one_le_hellingerIntegral hq)]

/-- Positive definiteness of $\chi^q$-divergence for $q > 1$ on probability measures:
$\chi^q(\mu \Vert \nu) = 0$ if and only if $\mu = \nu$. -/
theorem chiQDiv_eq_zero_iff {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q : ℝ} (hq : 1 < q) :
    chiQDiv q μ ν = 0 ↔ μ = ν := by
  rw [chiQDiv_def, tsub_eq_zero_iff_le]
  refine ⟨fun hle ↦ ?_, fun h ↦ ?_⟩
  · exact (hellingerIntegral_eq_one_iff (by linarith) (ne_of_gt hq)).mp
      (le_antisymm hle (one_le_hellingerIntegral hq))
  · subst h
    rw [hellingerIntegral_self μ (by linarith), measure_univ]

/-- Exact expression for Rényi divergence of order $q > 1$ in terms of $\chi^q$-divergence. -/
theorem renyiDiv_ofReal_eq_chiQDiv {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {q : ℝ} (hq : 1 < q) :
    renyiDiv (ENNReal.ofReal q) μ ν =
      (((q - 1)⁻¹ : ℝ) * ENNReal.log (chiQDiv q μ ν + 1)).toENNReal := by
  rw [renyiDiv_ofReal (by linarith) (ne_of_gt hq), chiQDiv_add_one hq]

/-- Data processing inequality for $\chi^q$-divergence ($q > 1$) under measurable pushforwards. -/
theorem chiQDiv_map_le {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q : ℝ} (hq : 1 < q) {g : X → Y} (hg : Measurable g) :
    chiQDiv q (μ.map g) (ν.map g) ≤ chiQDiv q μ ν := by
  rw [chiQDiv_def, chiQDiv_def]
  exact tsub_le_tsub_right (hellingerIntegral_map_le hq hg) 1

/-- Data processing inequality for $\chi^q$-divergence ($q > 1$) under Markov kernels. -/
theorem chiQDiv_comp_right_le {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q : ℝ} (hq : 1 < q) (κ : Kernel X Y) [IsMarkovKernel κ] :
    chiQDiv q (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ chiQDiv q μ ν := by
  have hq0 : ENNReal.ofReal q ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hq1 : ENNReal.ofReal q ≠ 1 := by
    intro h
    have : q = 1 := by
      have := congrArg ENNReal.toReal h
      simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using this
    linarith
  have hqtop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hdpi := renyiDiv_comp_right_le (μ := μ) (ν := ν) (ENNReal.ofReal q) κ
  have hq_sub_nonneg : (0 : EReal) ≤ ((q - 1 : ℝ) : EReal) := by
    exact_mod_cast (show (0 : ℝ) ≤ q - 1 by linarith)
  have hmul :
      (((ENNReal.ofReal q).toReal - 1 : ℝ) : EReal) *
          (renyiDiv (ENNReal.ofReal q) (κ ∘ₘ μ) (κ ∘ₘ ν) : EReal) ≤
        (((ENNReal.ofReal q).toReal - 1 : ℝ) : EReal) *
          (renyiDiv (ENNReal.ofReal q) μ ν : EReal) := by
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ q)]
    exact mul_le_mul_of_nonneg_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hdpi)
      hq_sub_nonneg
  have hexp := EReal.exp_monotone hmul
  rw [exp_mul_renyiDiv hq0 hq1 hqtop, exp_mul_renyiDiv hq0 hq1 hqtop,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] at hexp
  rw [chiQDiv_def, chiQDiv_def]
  exact tsub_le_tsub_right hexp 1

/-- Warmness upper bound on the Hellinger integral of order $q > 1$: if $\mu$ is $M$-warm
with respect to $\nu$ and $\mu$ is a probability measure, then
$H_q(\mu \Vert \nu) \le M^{q - 1}$. -/
theorem hellingerIntegral_le_rpow_of_isWarm {M : ℝ≥0∞} {μ ν : Measure X}
    [IsProbabilityMeasure μ] [SigmaFinite ν]
    (h : IsWarm M μ ν) {q : ℝ} (hq : 1 < q) :
    hellingerIntegral q μ ν ≤ M ^ (q - 1) := by
  have hμν : μ ≪ ν := h.absolutelyContinuous
  have hae : μ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ M := h.ae_rnDeriv_le
  have hq_sub : 0 ≤ q - 1 := by linarith
  rw [hellingerIntegral_of_one_lt_of_ac hq hμν]
  have hpoint :
      (fun x ↦ μ.rnDeriv ν x ^ q) ≤ᵐ[ν] fun x ↦ M ^ (q - 1) * μ.rnDeriv ν x := by
    filter_upwards [hae] with x hx
    have hsplit : μ.rnDeriv ν x ^ q = μ.rnDeriv ν x ^ (q - 1) * μ.rnDeriv ν x := by
      conv_lhs => rw [show q = (q - 1) + 1 by ring]
      rw [ENNReal.rpow_add_of_nonneg (q - 1) 1 hq_sub zero_le_one, ENNReal.rpow_one]
    rw [hsplit]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow hx hq_sub) (μ.rnDeriv ν x)
  calc
    ∫⁻ x, μ.rnDeriv ν x ^ q ∂ν
        ≤ ∫⁻ x, M ^ (q - 1) * μ.rnDeriv ν x ∂ν := lintegral_mono_ae hpoint
    _ = M ^ (q - 1) * ∫⁻ x, μ.rnDeriv ν x ∂ν :=
        lintegral_const_mul _ (Measure.measurable_rnDeriv μ ν)
    _ = M ^ (q - 1) * μ Set.univ := by rw [Measure.lintegral_rnDeriv hμν]
    _ = M ^ (q - 1) := by simp

/-- Warmness upper bound on $\chi^q$-divergence ($q > 1$): if $\mu$ is $M$-warm with respect
to $\nu$ and $\mu$ is a probability measure, then $\chi^q(\mu \Vert \nu) \le M^{q - 1} - 1$. -/
theorem chiQDiv_le_rpow_sub_one_of_isWarm {M : ℝ≥0∞} {μ ν : Measure X}
    [IsProbabilityMeasure μ] [SigmaFinite ν]
    (h : IsWarm M μ ν) {q : ℝ} (hq : 1 < q) :
    chiQDiv q μ ν ≤ M ^ (q - 1) - 1 := by
  rw [chiQDiv_def]
  exact tsub_le_tsub_right (hellingerIntegral_le_rpow_of_isWarm h hq) 1

end ChiQDiv

/-! ### Divergence comparison hierarchy -/

section Hierarchy

variable {X : Type*} [MeasurableSpace X]

/-- **Pinsker's inequality in total-variation normalization**: for probability measures
$\mu, \nu$, $2 (\mathrm{etvDist}(\mu, \nu) / 2)^2 \le D_{\mathrm{KL}}(\mu \Vert \nu)$. -/
theorem two_mul_etvDist_div_two_sq_le_klDiv {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    2 * (etvDist μ ν / 2) ^ 2 ≤ klDiv μ ν := by
  have h := etvDist_sq_le_two_mul_renyiDiv (μ := μ) (ν := ν) (α := 1) le_rfl
  rw [renyiDiv_one] at h
  have hlhs : 2 * (etvDist μ ν / 2) ^ 2 = etvDist μ ν ^ 2 / 2 := by
    rw [div_eq_mul_inv, mul_pow, ← mul_assoc, mul_comm (2 : ℝ≥0∞) (etvDist μ ν ^ 2),
      mul_assoc, sq (2⁻¹ : ℝ≥0∞), ← mul_assoc (2 : ℝ≥0∞),
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, div_eq_mul_inv]
  rw [hlhs, ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    mul_comm (klDiv μ ν) 2]
  exact h

/-- Kullback–Leibler divergence is bounded above by every Rényi divergence of order
$\alpha \ge 1$. -/
theorem klDiv_le_renyiDiv_of_one_le {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℝ≥0∞} (hα : 1 ≤ α) :
    klDiv μ ν ≤ renyiDiv α μ ν := by
  rw [← renyiDiv_one]
  exact renyiDiv_le_renyiDiv hα

/-- Kullback–Leibler divergence is bounded above by Rényi divergence of order $2$. -/
theorem klDiv_le_renyiDiv_two {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv μ ν ≤ renyiDiv 2 μ ν :=
  klDiv_le_renyiDiv_of_one_le (by norm_num)

/-- Rényi divergence of order $2$ is bounded above by Pearson $\chi^2$-divergence:
$D_2(\mu \Vert \nu) = \log(1 + \chi^2(\mu \Vert \nu)) \le \chi^2(\mu \Vert \nu)$. -/
theorem renyiDiv_two_le_chiSqDiv {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    renyiDiv 2 μ ν ≤ chiSqDiv μ ν := by
  rcases eq_or_ne (chiSqDiv μ ν) ∞ with htop | hfin
  · rw [htop]
    exact le_top
  · rw [renyiDiv_two]
    set x : ℝ := (chiSqDiv μ ν).toReal
    have hx : 0 ≤ x := ENNReal.toReal_nonneg
    have hsum : chiSqDiv μ ν + 1 = ENNReal.ofReal (x + 1) := by
      rw [ENNReal.ofReal_add hx zero_le_one, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal hfin]
    rw [hsum, ENNReal.log_ofReal_of_pos (by linarith)]
    have hlog : Real.log (x + 1) ≤ x := by
      have := Real.log_le_sub_one_of_pos (show 0 < x + 1 by linarith)
      linarith
    have hle : ((Real.log (x + 1) : ℝ) : EReal) ≤ (chiSqDiv μ ν : EReal) := by
      calc
        ((Real.log (x + 1) : ℝ) : EReal) ≤ (x : EReal) := EReal.coe_le_coe_iff.mpr hlog
        _ = ((ENNReal.ofReal x : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hx]
        _ = (chiSqDiv μ ν : EReal) := by rw [ENNReal.ofReal_toReal hfin]
    simpa using EReal.toENNReal_le_toENNReal hle

/-- Every extended-order Rényi divergence is bounded above by the max-divergence
$D_\infty(\mu \Vert \nu)$. -/
theorem renyiDiv_le_maxDiv {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (α : ℝ≥0∞) :
    renyiDiv α μ ν ≤ maxDiv μ ν := by
  rw [← renyiDiv_top]
  exact renyiDiv_le_renyiDiv le_top

end Hierarchy

/-! ### Concrete non-vacuity witnesses on `Bool` -/

section Witnesses

private lemma bool_uniform_isProb :
    IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true) := by
  refine ⟨?_⟩
  simp [ENNReal.inv_two_add_inv_two]

private lemma bool_dirac_true_isWarm_two :
    IsWarm 2 (Measure.dirac true)
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true) := by
  intro A _
  by_cases hA : true ∈ A
  · simp only [Measure.dirac_apply' true (MeasurableSet.of_discrete (s := A)),
      Set.indicator_of_mem hA, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Pi.one_apply]
    calc
      (1 : ℝ≥0∞) = 2 * 2⁻¹ := (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm
      _ = 2 * (0 + 2⁻¹ * 1) := by simp
      _ ≤ 2 * (2⁻¹ * Measure.dirac false A + 2⁻¹ * 1) := by gcongr; exact zero_le
  · simp [Measure.dirac_apply' true (MeasurableSet.of_discrete (s := A)), hA]

private lemma bool_dirac_true_ne_uniform :
    Measure.dirac true ≠
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true) := by
  intro h
  have hfalse := congrArg (fun m : Measure Bool ↦ m {false}) h
  simp at hfalse
  exact ENNReal.inv_ne_zero.mpr (by norm_num) hfalse.symm

/-- Non-vacuity witness on `Bool`: there exist distinct probability measures $\mu \neq \nu$
such that $\mu$ is $2$-warm with respect to $\nu$ and $0 < D_\infty(\mu \Vert \nu) < \infty$. -/
theorem exists_bool_isWarm_and_not_eq :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ ≠ ν ∧ IsWarm 2 μ ν ∧ 0 < maxDiv μ ν ∧ maxDiv μ ν < ∞ := by
  refine ⟨Measure.dirac true,
    (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true,
    inferInstance, bool_uniform_isProb, bool_dirac_true_ne_uniform,
    bool_dirac_true_isWarm_two, ?_, ?_⟩
  · have hprob := bool_uniform_isProb
    exact pos_iff_ne_zero.mpr (mt maxDiv_eq_zero_iff.mp bool_dirac_true_ne_uniform)
  · have hprob := bool_uniform_isProb
    have hwarm :
        IsWarm (ENNReal.ofReal 2) (Measure.dirac true)
          ((2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true) := by
      simpa using bool_dirac_true_isWarm_two
    have hle := (isWarm_ofReal_iff_maxDiv_le_log (by norm_num : (1 : ℝ) ≤ 2)).mp hwarm
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

/-- Non-vacuity witness on `Bool`: there exist probability measures $\mu, \nu$ with
$0 < \chi^q(\mu \Vert \nu) < \infty$ simultaneously for every $q > 1$. -/
theorem exists_bool_chiQDiv_pos_lt_top :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ∀ q : ℝ, 1 < q → 0 < chiQDiv q μ ν ∧ chiQDiv q μ ν < ∞ := by
  refine ⟨Measure.dirac true,
    (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true,
    inferInstance, bool_uniform_isProb, fun q hq ↦ ?_⟩
  have hprob := bool_uniform_isProb
  refine ⟨pos_iff_ne_zero.mpr
    (mt (chiQDiv_eq_zero_iff hq).mp bool_dirac_true_ne_uniform), ?_⟩
  have hle := chiQDiv_le_rpow_sub_one_of_isWarm bool_dirac_true_isWarm_two hq
  have hpow : (2 : ℝ≥0∞) ^ (q - 1) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by linarith) (by norm_num)
  exact lt_of_le_of_lt (hle.trans tsub_le_self) hpow

end Witnesses

end InformationTheory
