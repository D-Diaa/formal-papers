module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Maximal Exponential-Tail Integrability and Maker's Ergodic Theorem

This module proves the maximal-tail exponential integrability criterion, Chung–Maker's dominated
Cesàro ergodic theorem (in both almost-everywhere and $L^1$ forms), its ergodic specialization, and
nontrivial probability-space separation witnesses:

- `MeasureTheory.lintegral_lt_top_of_exp_tail_le`: finiteness of the Lebesgue integral of a
  measurable `ℝ≥0∞`-valued function on a finite measure space whose level-set tail probabilities
  decay exponentially.
- `MeasureTheory.lintegral_iSup_of_exp_tail_le`,
  `MeasureTheory.ae_iSup_ofReal_lt_top_of_exp_tail_le`, and
  `MeasureTheory.integrable_iSup_of_exp_tail_le`: Lebesgue integrability, almost-everywhere
  finiteness, and Bochner integrability of the pointwise supremum
  $\sup_n \max(f_n, 0)$ under a uniform exponential maximal-tail bound.
- `MeasureTheory.MeasurePreserving.ae_tendsto_makerAverage_condExp` and
  `MeasureTheory.MeasurePreserving.tendsto_integral_abs_makerAverage_condExp`: Maker's dominated
  moving-index ergodic theorem showing that for a sequence $f_n \to f_\infty$ almost everywhere
  dominated by an integrable function $M$, the averages
  $\frac{1}{n} \sum_{k=0}^{n-1} f_{n-1-k}(T^k \omega)$ converge $\mu$-almost everywhere and in
  $L^1(\mu)$ to $\mu[f_\infty \mid \mathcal{I}_T]$.
- `MeasureTheory.ae_tendsto_makerAverage_integral_of_ergodic` and
  `MeasureTheory.tendsto_integral_abs_makerAverage_integral_of_ergodic`: ergodic specializations
  identifying the limit with $\int f_\infty\,d\mu$.
- `MeasureTheory.exists_nontrivial_makerAverage_zero_and_pos`: nontrivial ergodic separation
  witnesses on `Bool` exhibiting zero and strictly positive Maker limits together with integrable
  suprema.

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `MeasureTheory.lintegral_lt_top_of_exp_tail_le`
- `MeasureTheory.lintegral_iSup_of_exp_tail_le`,
  `MeasureTheory.ae_iSup_ofReal_lt_top_of_exp_tail_le`,
  `MeasureTheory.integrable_iSup_of_exp_tail_le`
- `MeasureTheory.MeasurePreserving.ae_tendsto_makerAverage_condExp`,
  `MeasureTheory.MeasurePreserving.tendsto_integral_abs_makerAverage_condExp`
- `MeasureTheory.ae_tendsto_makerAverage_integral_of_ergodic`,
  `MeasureTheory.tendsto_integral_abs_makerAverage_integral_of_ergodic`
- `MeasureTheory.exists_nontrivial_makerAverage_zero_and_pos`

## Source correspondence

- `\label{sec:maker-ergodic}`, `\label{subsec:maker-exp-tail}`,
  `\label{subsec:maker-ergodic-theorem}`, `\label{subsec:maker-witnesses}`: section structure.
- `\label{lem:maker-exp-tail-lt-top}`: `MeasureTheory.lintegral_lt_top_of_exp_tail_le`.
- `\label{lem:maker-lintegral-isup}`: `MeasureTheory.lintegral_iSup_of_exp_tail_le`.
- `\label{lem:maker-ae-isup-lt-top}`: `MeasureTheory.ae_iSup_ofReal_lt_top_of_exp_tail_le`.
- `\label{lem:maker-integrable-isup}`: `MeasureTheory.integrable_iSup_of_exp_tail_le`.
- `\label{thm:maker-ergodic-ae}`:
  `MeasureTheory.MeasurePreserving.ae_tendsto_makerAverage_condExp`.
- `\label{thm:maker-ergodic-l1}`:
  `MeasureTheory.MeasurePreserving.tendsto_integral_abs_makerAverage_condExp`.
- `\label{cor:maker-ergodic-integral-ae}`:
  `MeasureTheory.ae_tendsto_makerAverage_integral_of_ergodic`.
- `\label{cor:maker-ergodic-integral-l1}`:
  `MeasureTheory.tendsto_integral_abs_makerAverage_integral_of_ergodic`.
- `\label{prop:maker-witnesses}`:
  `MeasureTheory.exists_nontrivial_makerAverage_zero_and_pos`.

## Formalization notes

None.
-/

public section

open Filter Finset Function Set
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

section ExpTailIntegrability

/-- **Exponential maximal-tail finiteness**: on a finite measure space $(Ω, \mathcal{B}, μ)$, if
a measurable function $M : Ω → ℝ_{\ge 0}^∞$ satisfies
$μ\{ω \mid k < M(ω)\} \le C e^{-a k}$ for all $k \in \mathbb{N}$ with $C \ge 0$ and $a > 0$,
then $\int M\,dμ < \infty$. -/
theorem lintegral_lt_top_of_exp_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {M : Ω → ℝ≥0∞} (hM : Measurable M) {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (htail : ∀ k : ℕ, μ {ω : Ω | (k : ℝ≥0∞) < M ω} ≤
      ENNReal.ofReal (C * Real.exp (-a * (k : ℝ)))) :
    ∫⁻ ω, M ω ∂μ < ⊤ := by
  have hpt (ω : Ω) : M ω ≤ 1 + ∑' k : ℕ,
      ({x : Ω | (k : ℝ≥0∞) < M x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    by_cases htop : M ω = ⊤
    · rw [htop]
      have h1 : ∀ k : ℕ,
          ({x : Ω | (k : ℝ≥0∞) < M x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 1 :=
        fun k ↦ Set.indicator_of_mem (by
          simp only [Set.mem_ofPred_eq, htop]; exact ENNReal.natCast_lt_top k) _
      simp_rw [h1]
      have htsum : (∑' _ : ℕ, (1 : ℝ≥0∞)) = ⊤ :=
        ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
      rw [htsum, add_top]
    · let N : ℕ := ⌊(M ω).toReal⌋₊
      have hsum : (N : ℝ≥0∞) ≤ ∑' k : ℕ,
          ({x : Ω | (k : ℝ≥0∞) < M x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
        calc (N : ℝ≥0∞) = ∑ k ∈ Finset.range N, (1 : ℝ≥0∞) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          _ = ∑ k ∈ Finset.range N,
                ({x : Ω | (k : ℝ≥0∞) < M x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
              refine Finset.sum_congr rfl fun k hk ↦
                (Set.indicator_of_mem (f := fun _ ↦ (1 : ℝ≥0∞)) ?_).symm
              have hkr : (k : ℝ) < (M ω).toReal :=
                (Nat.cast_lt.mpr (Finset.mem_range.mp hk)).trans_le
                  (Nat.floor_le ENNReal.toReal_nonneg)
              rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_toReal htop]
              exact (ENNReal.ofReal_lt_ofReal_iff
                (lt_of_le_of_lt (Nat.cast_nonneg k) hkr)).mpr hkr
          _ ≤ ∑' k : ℕ, ({x : Ω | (k : ℝ≥0∞) < M x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω :=
              sum_le_tsum (Finset.range N)
      have hle : M ω ≤ 1 + (N : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_one, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg N)]
        exact ENNReal.ofReal_le_ofReal (by linarith [Nat.lt_floor_add_one (M ω).toReal])
      exact hle.trans (add_le_add le_rfl hsum)
  have hgeom : (∑' k : ℕ, ENNReal.ofReal (C * Real.exp (-a * (k : ℝ)))) < ⊤ := by
    have hr : Summable (fun k : ℕ ↦ C * (Real.exp (-a)) ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).mul_left C
    have heq : (fun k : ℕ ↦ ENNReal.ofReal (C * Real.exp (-a * (k : ℝ)))) =
        fun k : ℕ ↦ ENNReal.ofReal (C * (Real.exp (-a)) ^ k) := by
      ext k; congr 2; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hr]
    exact ENNReal.ofReal_lt_top
  have hMk (k : ℕ) : MeasurableSet {x : Ω | (k : ℝ≥0∞) < M x} := hM measurableSet_Ioi
  calc ∫⁻ ω, M ω ∂μ
      ≤ ∫⁻ ω, (1 + ∑' k : ℕ,
          ({x : Ω | (k : ℝ≥0∞) < M x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂μ :=
        lintegral_mono hpt
    _ = ∫⁻ _ω, (1 : ℝ≥0∞) ∂μ + ∑' k : ℕ,
          ∫⁻ ω, ({x : Ω | (k : ℝ≥0∞) < M x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ := by
        rw [lintegral_add_left measurable_const,
          lintegral_tsum fun k ↦ (measurable_const.indicator (hMk k)).aemeasurable]
    _ = μ Set.univ + ∑' k : ℕ, μ {x : Ω | (k : ℝ≥0∞) < M x} := by
        rw [lintegral_one]; congr 1; refine tsum_congr fun k ↦ ?_
        exact lintegral_indicator_one (hMk k)
    _ ≤ μ Set.univ + ∑' k : ℕ, ENNReal.ofReal (C * Real.exp (-a * (k : ℝ))) :=
        add_le_add le_rfl (tsum_le_tsum htail)
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨measure_lt_top μ Set.univ, hgeom⟩

private lemma set_natCast_lt_iSup_ofReal {Ω : Type*} (f : ℕ → Ω → ℝ) (k : ℕ) :
    {ω : Ω | (k : ℝ≥0∞) < ⨆ n : ℕ, ENNReal.ofReal (f n ω)} =
      {ω : Ω | ∃ n : ℕ, (k : ℝ) < f n ω} := by
  ext ω
  simp only [Set.mem_ofPred_eq, lt_iSup_iff, ← ENNReal.ofReal_natCast]
  refine exists_congr fun n ↦ ?_
  constructor
  · intro h; by_contra hle
    exact (ENNReal.ofReal_le_ofReal (not_lt.mp hle)).not_gt h
  · intro h
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (Nat.cast_nonneg k) h)).mpr h

/-- **Lebesgue integrability of a maximal sequence under exponential tail decay**: if
$(f_n)_{n \in \mathbb{N}}$ is a sequence of measurable real-valued functions on a finite measure
space satisfying $μ\{ω \mid \exists n,\, f_n(ω) > k\} \le C e^{-a k}$ for all $k \in \mathbb{N}$
with $C \ge 0$ and $a > 0$, then $\int \sup_n \max(f_n, 0)\,dμ < \infty$. -/
theorem lintegral_iSup_of_exp_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} (hf : ∀ n : ℕ, Measurable (f n)) {C a : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a)
    (htail : ∀ k : ℕ, μ {ω : Ω | ∃ n : ℕ, (k : ℝ) < f n ω} ≤
      ENNReal.ofReal (C * Real.exp (-a * (k : ℝ)))) :
    ∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal (f n ω)) ∂μ < ⊤ := by
  refine lintegral_lt_top_of_exp_tail_le
    (Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp (hf n)) hC ha fun k ↦ ?_
  rw [set_natCast_lt_iSup_ofReal]
  exact htail k

/-- **Almost-everywhere finiteness of a maximal sequence under exponential tail decay**. -/
theorem ae_iSup_ofReal_lt_top_of_exp_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} (hf : ∀ n : ℕ, Measurable (f n)) {C a : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a)
    (htail : ∀ k : ℕ, μ {ω : Ω | ∃ n : ℕ, (k : ℝ) < f n ω} ≤
      ENNReal.ofReal (C * Real.exp (-a * (k : ℝ)))) :
    ∀ᵐ ω ∂μ, (⨆ n : ℕ, ENNReal.ofReal (f n ω)) < ⊤ :=
  ae_lt_top (Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp (hf n))
    (lintegral_iSup_of_exp_tail_le hf hC ha htail).ne

/-- **Bochner integrability of the maximal envelope under exponential tail decay**: on a finite
measure space, if $μ\{ω \mid \exists n,\, f_n(ω) > k\} \le C e^{-a k}$ for all $k \in \mathbb{N}$
with $C \ge 0$ and $a > 0$, then $\omega \mapsto \bigl(\sup_n f_n^+(ω)\bigr)_{\mathbb{R}}$ is
`Integrable` with respect to $μ$. -/
theorem integrable_iSup_of_exp_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} (hf : ∀ n : ℕ, Measurable (f n)) {C a : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a)
    (htail : ∀ k : ℕ, μ {ω : Ω | ∃ n : ℕ, (k : ℝ) < f n ω} ≤
      ENNReal.ofReal (C * Real.exp (-a * (k : ℝ)))) :
    Integrable (fun ω ↦ (⨆ n : ℕ, ENNReal.ofReal (f n ω)).toReal) μ :=
  integrable_toReal_of_lintegral_ne_top
    (Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp (hf n)).aemeasurable
    (lintegral_iSup_of_exp_tail_le hf hC ha htail).ne

end ExpTailIntegrability

section MakerErgodic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

private noncomputable def makerTailSupEnn (f : ℕ → Ω → ℝ) (fInf : Ω → ℝ) (N : ℕ) (ω : Ω) :
    ℝ≥0∞ :=
  ⨆ m : ℕ, ENNReal.ofReal |f (N + m) ω - fInf ω|

private noncomputable def makerTailSup (f : ℕ → Ω → ℝ) (fInf : Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (makerTailSupEnn f fInf N ω).toReal

omit [MeasurableSpace Ω] in
private lemma makerTailSup_nonneg {f : ℕ → Ω → ℝ} {fInf : Ω → ℝ} (N : ℕ) (ω : Ω) :
    0 ≤ makerTailSup f fInf N ω := ENNReal.toReal_nonneg

private lemma measurable_makerTailSupEnn {f : ℕ → Ω → ℝ} {fInf : Ω → ℝ}
    (hf : ∀ n : ℕ, Measurable (f n)) (hfInf : Measurable fInf) (N : ℕ) :
    Measurable (makerTailSupEnn f fInf N) :=
  Measurable.iSup fun m ↦ ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp ((hf (N + m)).sub hfInf))

private lemma measurable_makerTailSup {f : ℕ → Ω → ℝ} {fInf : Ω → ℝ}
    (hf : ∀ n : ℕ, Measurable (f n)) (hfInf : Measurable fInf) (N : ℕ) :
    Measurable (makerTailSup f fInf N) :=
  ENNReal.measurable_toReal.comp (measurable_makerTailSupEnn hf hfInf N)

private lemma ae_abs_le_and_integrable_limit {f : ℕ → Ω → ℝ} {fInf M : Ω → ℝ}
    (hfInf_meas : Measurable fInf) (hM_int : Integrable M μ)
    (hdom : ∀ n : ℕ, ∀ᵐ ω ∂μ, |f n ω| ≤ M ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f n ω) atTop (𝓝 (fInf ω))) :
    (∀ᵐ ω ∂μ, (∀ n : ℕ, |f n ω| ≤ M ω) ∧ |fInf ω| ≤ M ω) ∧ Integrable fInf μ := by
  have hall_dom : ∀ᵐ ω ∂μ, ∀ n : ℕ, |f n ω| ≤ M ω := ae_all_iff.mpr hdom
  have hae : ∀ᵐ ω ∂μ, (∀ n : ℕ, |f n ω| ≤ M ω) ∧ |fInf ω| ≤ M ω := by
    filter_upwards [hall_dom, hlim] with ω hω_dom hω_lim
    refine ⟨hω_dom, le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hω_lim)
      (Eventually.of_forall hω_dom)⟩
  have hfInf_int : Integrable fInf μ := by
    refine hM_int.mono' hfInf_meas.aestronglyMeasurable ?_
    filter_upwards [hae] with ω hω
    simpa only [Real.norm_eq_abs] using hω.2
  exact ⟨hae, hfInf_int⟩

omit [MeasurableSpace Ω] in
private lemma makerTailSupEnn_le_two_mul {f : ℕ → Ω → ℝ} {fInf M : Ω → ℝ}
    {ω : Ω} (h1 : ∀ n : ℕ, |f n ω| ≤ M ω) (h2 : |fInf ω| ≤ M ω) (N : ℕ) :
    makerTailSupEnn f fInf N ω ≤ ENNReal.ofReal (2 * M ω) :=
  iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (by
    have hm := h1 (N + m)
    rw [abs_le] at hm h2 ⊢
    constructor <;> linarith)

private lemma makerTailSup_norm_le {f : ℕ → Ω → ℝ} {fInf M : Ω → ℝ}
    (hdom_all : ∀ᵐ ω ∂μ, (∀ n : ℕ, |f n ω| ≤ M ω) ∧ |fInf ω| ≤ M ω) (N : ℕ) :
    ∀ᵐ ω ∂μ, ‖makerTailSup f fInf N ω‖ ≤ 2 * M ω := by
  filter_upwards [hdom_all] with ω ⟨h1, h2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (makerTailSup_nonneg N ω)]
  have hM_nn : 0 ≤ 2 * M ω := by linarith [abs_nonneg (fInf ω)]
  exact ENNReal.toReal_le_of_le_ofReal hM_nn (makerTailSupEnn_le_two_mul h1 h2 N)

private lemma ae_makerTailSupEnn_lt_top {f : ℕ → Ω → ℝ} {fInf M : Ω → ℝ}
    (hdom_all : ∀ᵐ ω ∂μ, (∀ n : ℕ, |f n ω| ≤ M ω) ∧ |fInf ω| ≤ M ω) (N : ℕ) :
    ∀ᵐ ω ∂μ, makerTailSupEnn f fInf N ω < ⊤ := by
  filter_upwards [hdom_all] with ω ⟨h1, h2⟩
  exact (makerTailSupEnn_le_two_mul h1 h2 N).trans_lt ENNReal.ofReal_lt_top

private lemma ae_tendsto_makerTailSup_zero {f : ℕ → Ω → ℝ} {fInf : Ω → ℝ}
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f n ω) atTop (𝓝 (fInf ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ makerTailSup f fInf N ω) atTop (𝓝 0) := by
  filter_upwards [hlim] with ω hω
  rw [Metric.tendsto_atTop] at hω ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hω (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (makerTailSup_nonneg n ω)]
  have hle : makerTailSupEnn f fInf n ω ≤ ENNReal.ofReal (ε / 2) :=
    iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (by
      simpa [Real.dist_eq] using (hN (n + m) (by omega)).le)
  have htr : makerTailSup f fInf n ω ≤ ε / 2 :=
    ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hle
  linarith

private lemma tendsto_integral_makerTailSup_zero {f : ℕ → Ω → ℝ} {fInf M : Ω → ℝ}
    (hf_meas : ∀ n : ℕ, Measurable (f n)) (hfInf_meas : Measurable fInf)
    (hM_int : Integrable M μ)
    (hdom_all : ∀ᵐ ω ∂μ, (∀ n : ℕ, |f n ω| ≤ M ω) ∧ |fInf ω| ≤ M ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f n ω) atTop (𝓝 (fInf ω))) :
    Tendsto (fun N : ℕ ↦ ∫ ω, makerTailSup f fInf N ω ∂μ) atTop (𝓝 0) := by
  have hdom := tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * M ω)
    (fun N ↦ (measurable_makerTailSup hf_meas hfInf_meas N).aestronglyMeasurable)
    (hM_int.const_mul 2) (makerTailSup_norm_le hdom_all) (ae_tendsto_makerTailSup_zero hlim)
  simpa only [integral_zero] using hdom

private lemma ae_exists_condExp_makerTailSup_lt [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    {fInf M : Ω → ℝ} (hf_meas : ∀ n : ℕ, Measurable (f n)) (hfInf_meas : Measurable fInf)
    (hM_int : Integrable M μ)
    (hdom_all : ∀ᵐ ω ∂μ, (∀ n : ℕ, |f n ω| ≤ M ω) ∧ |fInf ω| ≤ M ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f n ω) atTop (𝓝 (fInf ω))) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∃ N : ℕ,
      μ[makerTailSup f fInf N | MeasurableSpace.invariants T] ω < ε := by
  have hg_int_zero := tendsto_integral_makerTailSup_zero hf_meas hfInf_meas hM_int hdom_all hlim
  suffices hinf0 : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ N : ℕ,
      μ[makerTailSup f fInf N | MeasurableSpace.invariants T] ω < 1 / ((k : ℝ) + 1) by
    filter_upwards [hinf0] with ω hω ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hω k
    exact ⟨N, hN.trans hk⟩
  rw [ae_all_iff]; intro k
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε : 0 < ε := by positivity
  let E : Set Ω :=
    {ω : Ω | ∀ N : ℕ, ε ≤ μ[makerTailSup f fInf N | MeasurableSpace.invariants T] ω}
  have hE_zero : μ E = 0 := by
    have hreal : μ.real E = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) measureReal_nonneg
      rw [zero_add]
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_int_zero (ε * δ) (mul_pos hε hδ)
      have hN_lt : ∫ ω, makerTailSup f fInf N ω ∂μ < ε * δ := by
        have := hN N le_rfl
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)] at this
        exact this
      have hmarkov : ε * μ.real E ≤
          ∫ ω, μ[makerTailSup f fInf N | MeasurableSpace.invariants T] ω ∂μ := by
        have hsub : E ⊆
            {ω : Ω | ε ≤ μ[makerTailSup f fInf N | MeasurableSpace.invariants T] ω} :=
          fun ω hω ↦ hω N
        have hm1 : ENNReal.ofReal ε *
            μ {ω : Ω | ε ≤ μ[makerTailSup f fInf N | MeasurableSpace.invariants T] ω} ≤
            ∫⁻ ω,
              ENNReal.ofReal (μ[makerTailSup f fInf N | MeasurableSpace.invariants T] ω) ∂μ := by
          have hce_am : AEMeasurable
              (fun ω ↦ μ[makerTailSup f fInf N | MeasurableSpace.invariants T] ω) μ :=
            (integrable_condExp (m := MeasurableSpace.invariants T)
              (μ := μ) (f := makerTailSup f fInf N)).aestronglyMeasurable.aemeasurable
          have h := mul_meas_ge_le_lintegral₀ hce_am.ennreal_ofReal (ENNReal.ofReal ε)
          refine (mul_le_mul_right (measure_mono fun ω hω ↦ ?_) _).trans h
          exact ENNReal.ofReal_le_ofReal hω
        have hce_nn : 0 ≤ᵐ[μ] μ[makerTailSup f fInf N | MeasurableSpace.invariants T] :=
          condExp_nonneg (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp hce_nn] at hm1
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
          ((mul_le_mul_right (measure_mono hsub) _).trans hm1)
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le, ← measureReal_def,
          ENNReal.toReal_ofReal (integral_nonneg_of_ae hce_nn)] at htr
        exact htr
      rw [integral_condExp (MeasurableSpace.invariants_le T)] at hmarkov
      exact le_of_mul_le_mul_left (hmarkov.trans hN_lt.le) hε
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal
    exact hreal.resolve_right (measure_ne_top μ E)
  have haeE : ∀ᵐ ω ∂μ, ω ∉ E := by rw [ae_iff]; simpa using hE_zero
  filter_upwards [haeE] with ω hω
  simpa [E, ε] using hω

omit [MeasurableSpace Ω] in
private lemma abs_makerAverage_sub_birkhoffAverage_le {f : ℕ → Ω → ℝ} {fInf : Ω → ℝ}
    {ω : Ω} (hfinω : ∀ N k : ℕ, makerTailSupEnn f fInf N (T^[k] ω) < ⊤)
    {n N : ℕ} (hnN : N + 1 ≤ n) :
    |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω) -
        birkhoffAverage ℝ T fInf n ω| ≤
      (n : ℝ)⁻¹ * (∑ k ∈ Finset.range (n - N), makerTailSup f fInf N (T^[k] ω) +
        ∑ k ∈ Finset.Ico (n - N) n, makerTailSup f fInf 0 (T^[k] ω)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, one_div, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
  have hle_sum : |∑ k ∈ Finset.range n, (f (n - 1 - k) (T^[k] ω) - fInf (T^[k] ω))| ≤
      ∑ k ∈ Finset.range n, |f (n - 1 - k) (T^[k] ω) - fInf (T^[k] ω)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hsplit : ∑ k ∈ Finset.range n, |f (n - 1 - k) (T^[k] ω) - fInf (T^[k] ω)| =
      (∑ k ∈ Finset.range (n - N), |f (n - 1 - k) (T^[k] ω) - fInf (T^[k] ω)|) +
        ∑ k ∈ Finset.Ico (n - N) n, |f (n - 1 - k) (T^[k] ω) - fInf (T^[k] ω)| :=
    (Finset.sum_range_add_sum_Ico _ (Nat.sub_le n N)).symm
  have hhead : ∑ k ∈ Finset.range (n - N), |f (n - 1 - k) (T^[k] ω) - fInf (T^[k] ω)| ≤
      ∑ k ∈ Finset.range (n - N), makerTailSup f fInf N (T^[k] ω) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt : k < n - N := Finset.mem_range.mp hk
    have hidx : n - 1 - k = N + (n - 1 - k - N) := by omega
    rw [hidx, ← ENNReal.toReal_ofReal (abs_nonneg _)]
    exact ENNReal.toReal_mono (hfinω N k).ne
      (le_iSup (fun m ↦ ENNReal.ofReal |f (N + m) (T^[k] ω) - fInf (T^[k] ω)|) (n - 1 - k - N))
  have htail : ∑ k ∈ Finset.Ico (n - N) n, |f (n - 1 - k) (T^[k] ω) - fInf (T^[k] ω)| ≤
      ∑ k ∈ Finset.Ico (n - N) n, makerTailSup f fInf 0 (T^[k] ω) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← ENNReal.toReal_ofReal (abs_nonneg _)]
    have h0idx : n - 1 - k = 0 + (n - 1 - k) := by omega
    rw [h0idx]
    exact ENNReal.toReal_mono (hfinω 0 k).ne
      (le_iSup (fun m ↦ ENNReal.ofReal |f (0 + m) (T^[k] ω) - fInf (T^[k] ω)|) (n - 1 - k))
  exact hle_sum.trans (hsplit ▸ add_le_add hhead htail)

/-- **Maker's Dominated Ergodic Theorem (almost-everywhere conditional expectation form)**: for a
measure-preserving transformation $T$ of a probability space $(Ω, \mathcal{B}, μ)$, if
$f_n \to f_\infty$ $μ$-almost everywhere and $|f_n| \le M$ $μ$-almost everywhere for an integrable
dominating function $M \in L^1(μ)$, then
$\frac{1}{n} \sum_{k=0}^{n-1} f_{n-1-k}(T^k ω) \to μ[f_\infty \mid \mathcal{I}_T](ω)$ for
$μ$-almost every $ω$. -/
theorem MeasurePreserving.ae_tendsto_makerAverage_condExp [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : ℕ → Ω → ℝ} {fInf M : Ω → ℝ}
    (hf_meas : ∀ n : ℕ, Measurable (f n)) (hfInf_meas : Measurable fInf)
    (hM_int : Integrable M μ) (hdom : ∀ n : ℕ, ∀ᵐ ω ∂μ, |f n ω| ≤ M ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f n ω) atTop (𝓝 (fInf ω))) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω))
      atTop (𝓝 (μ[fInf | MeasurableSpace.invariants T] ω)) := by
  obtain ⟨hdom_all, hfInf_int⟩ := ae_abs_le_and_integrable_limit hfInf_meas hM_int hdom hlim
  have hg_int (N : ℕ) : Integrable (makerTailSup f fInf N) μ :=
    (hM_int.const_mul 2).mono' (measurable_makerTailSup hf_meas hfInf_meas N).aestronglyMeasurable
      (makerTailSup_norm_le hdom_all N)
  have hce_g_zero := ae_exists_condExp_makerTailSup_lt (T := T) hf_meas hfInf_meas hM_int
    hdom_all hlim
  have hbirk_fInf := hT.ae_tendsto_birkhoffAverage_condExp hfInf_int
  have hbirk_g : ∀ᵐ ω ∂μ, ∀ N : ℕ,
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (makerTailSup f fInf N) n ω) atTop
        (𝓝 (μ[makerTailSup f fInf N | MeasurableSpace.invariants T] ω)) :=
    ae_all_iff.mpr fun N ↦ hT.ae_tendsto_birkhoffAverage_condExp (hg_int N)
  have horb_fin : ∀ᵐ ω ∂μ, ∀ N k : ℕ, makerTailSupEnn f fInf N (T^[k] ω) < ⊤ :=
    ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun k ↦
      (hT.iterate k).quasiMeasurePreserving.ae (ae_makerTailSupEnn_lt_top hdom_all N)
  filter_upwards [hbirk_fInf, hbirk_g, hce_g_zero, horb_fin]
    with ω hbirkω hbirk_gω hce_zeroω hfinω
  suffices hdiff : Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω) -
        birkhoffAverage ℝ T fInf n ω) atTop (𝓝 0) by
    have hadd := hdiff.add hbirkω
    simpa only [zero_add, sub_add_cancel] using hadd
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN_lt⟩ := hce_zeroω (ε / 3) (by positivity)
  have hlim_gN := hbirk_gω N
  have hlim_g0 := hbirk_gω 0
  have htail_zero : Tendsto (fun n : ℕ ↦
      birkhoffAverage ℝ T (makerTailSup f fInf 0) n ω -
        (((n - N : ℕ) : ℝ) / (n : ℝ)) *
          birkhoffAverage ℝ T (makerTailSup f fInf 0) (n - N) ω) atTop (𝓝 0) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((n - N : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 - (N : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h0
      refine h0.congr' ((eventually_ge_atTop (N + 1)).mono fun n hn ↦ ?_)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only; rw [Nat.cast_sub (by omega), sub_div, div_self hn_ne]
    have hshift : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (makerTailSup f fInf 0) (n - N) ω)
        atTop (𝓝 (μ[makerTailSup f fInf 0 | MeasurableSpace.invariants T] ω)) :=
      hlim_g0.comp (tendsto_sub_atTop_nat N)
    simpa only [one_mul, sub_self] using hlim_g0.sub (hratio.mul hshift)
  have hev1 : ∀ᶠ n : ℕ in atTop,
      birkhoffAverage ℝ T (makerTailSup f fInf N) n ω < 2 * ε / 3 := by
    filter_upwards [hlim_gN.eventually
      (Iio_mem_nhds (show μ[makerTailSup f fInf N | MeasurableSpace.invariants T] ω < 2 * ε / 3
        by linarith))] with n hn using hn
  have hev2 : ∀ᶠ n : ℕ in atTop,
      birkhoffAverage ℝ T (makerTailSup f fInf 0) n ω -
        (((n - N : ℕ) : ℝ) / (n : ℝ)) *
          birkhoffAverage ℝ T (makerTailSup f fInf 0) (n - N) ω < ε / 3 := by
    filter_upwards [htail_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3))]
      with n hn using hn
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hev1.and (hev2.and (eventually_ge_atTop (N + 1))))
  refine ⟨M₀, fun n hn ↦ ?_⟩
  obtain ⟨h1n, h2n, hnN⟩ := hM₀ n hn
  have hle_birk :
      |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω) -
          birkhoffAverage ℝ T fInf n ω| ≤
        birkhoffAverage ℝ T (makerTailSup f fInf N) n ω +
          (birkhoffAverage ℝ T (makerTailSup f fInf 0) n ω -
            (((n - N : ℕ) : ℝ) / (n : ℝ)) *
              birkhoffAverage ℝ T (makerTailSup f fInf 0) (n - N) ω) := by
    refine (abs_makerAverage_sub_birkhoffAverage_le hfinω hnN).trans ?_
    have hhead : ∑ k ∈ Finset.range (n - N), makerTailSup f fInf N (T^[k] ω) ≤
        birkhoffSum T (makerTailSup f fInf N) n ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le n N))
        fun _ _ _ ↦ ENNReal.toReal_nonneg
    have hico : ∑ k ∈ Finset.Ico (n - N) n, makerTailSup f fInf 0 (T^[k] ω) =
        birkhoffSum T (makerTailSup f fInf 0) n ω -
          birkhoffSum T (makerTailSup f fInf 0) (n - N) ω := by
      rw [birkhoffSum, birkhoffSum, ← Finset.sum_range_add_sum_Ico _ (Nat.sub_le n N),
        add_sub_cancel_left]
    have htail_avg : (n : ℝ)⁻¹ *
          (birkhoffSum T (makerTailSup f fInf 0) n ω -
            birkhoffSum T (makerTailSup f fInf 0) (n - N) ω) =
        birkhoffAverage ℝ T (makerTailSup f fInf 0) n ω -
          (((n - N : ℕ) : ℝ) / (n : ℝ)) *
            birkhoffAverage ℝ T (makerTailSup f fInf 0) (n - N) ω := by
      have hnN_ne : ((n - N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [birkhoffAverage, smul_eq_mul, mul_sub]
      congr 1; field_simp
    calc (n : ℝ)⁻¹ * (∑ k ∈ Finset.range (n - N), makerTailSup f fInf N (T^[k] ω) +
            ∑ k ∈ Finset.Ico (n - N) n, makerTailSup f fInf 0 (T^[k] ω))
        ≤ (n : ℝ)⁻¹ * (birkhoffSum T (makerTailSup f fInf N) n ω +
            (birkhoffSum T (makerTailSup f fInf 0) n ω -
              birkhoffSum T (makerTailSup f fInf 0) (n - N) ω)) := by
          gcongr; exact hico.le
      _ = birkhoffAverage ℝ T (makerTailSup f fInf N) n ω +
            (birkhoffAverage ℝ T (makerTailSup f fInf 0) n ω -
              (((n - N : ℕ) : ℝ) / (n : ℝ)) *
                birkhoffAverage ℝ T (makerTailSup f fInf 0) (n - N) ω) := by
          rw [mul_add, ← htail_avg]; rfl
  rw [Real.dist_eq, sub_zero]
  linarith

private lemma integral_abs_birkhoffAverage_le_integral_abs
    (hT : MeasurePreserving T μ μ) {φ : Ω → ℝ} (hφ : Integrable φ μ) (n : ℕ) :
    ∫ ω, |birkhoffAverage ℝ T φ n ω| ∂μ ≤ ∫ ω, |φ ω| ∂μ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [birkhoffAverage_zero_apply, abs_zero, integral_zero]
    exact integral_nonneg fun _ ↦ abs_nonneg _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hcomp_int (k : ℕ) : Integrable (fun ω ↦ φ (T^[k] ω)) μ :=
    (hT.iterate k).integrable_comp_of_integrable hφ
  have hbirk_int : Integrable (birkhoffAverage ℝ T φ n) μ := by
    have heq : birkhoffAverage ℝ T φ n =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ (T^[k] ω) := by
      ext ω; simp [birkhoffAverage, birkhoffSum, smul_eq_mul]
    rw [heq]
    exact (integrable_finsetSum (Finset.range n) fun k _ ↦ hcomp_int k).const_mul _
  have hpt (ω : Ω) : |birkhoffAverage ℝ T φ n ω| ≤
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |φ (T^[k] ω)| := by
    rw [birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
  have hrhs_int : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |φ (T^[k] ω)|) μ :=
    (integrable_finsetSum (Finset.range n) fun k _ ↦ (hcomp_int k).abs).const_mul _
  refine (integral_mono hbirk_int.abs hrhs_int hpt).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum (Finset.range n) fun k _ ↦ (hcomp_int k).abs]
  have hsum_eq : ∑ k ∈ Finset.range n, ∫ ω, |φ (T^[k] ω)| ∂μ =
      (n : ℝ) * ∫ ω, |φ ω| ∂μ := by
    have hterm (k : ℕ) : ∫ ω, |φ (T^[k] ω)| ∂μ = ∫ ω, |φ ω| ∂μ := by
      have hmpk := hT.iterate k
      have hm : AEStronglyMeasurable (fun ω ↦ |φ ω|) (μ.map (T^[k])) :=
        hmpk.map_eq.symm ▸ hφ.abs.aestronglyMeasurable
      rw [← integral_map hmpk.aemeasurable hm, hmpk.map_eq]
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

private lemma tendsto_integral_abs_birkhoffAverage_condExp [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {φ : Ω → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable φ μ) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, |birkhoffAverage ℝ T φ n ω - μ[φ | MeasurableSpace.invariants T] ω| ∂μ)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let φK : ℕ → Ω → ℝ := fun K ω ↦ max (-(K : ℝ)) (min (K : ℝ) (φ ω))
  have hφK_meas (K : ℕ) : Measurable (φK K) :=
    measurable_const.max (measurable_const.min hφ_meas)
  have hφK_abs_le (K : ℕ) (ω : Ω) : |φK K ω| ≤ (K : ℝ) := by
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
    linarith [Nat.cast_nonneg (α := ℝ) K]
  have hφK_le_abs (K : ℕ) (ω : Ω) : |φK K ω| ≤ |φ ω| := by
    rcases le_total (φ ω) 0 with hle | hge
    · have hmin : min (K : ℝ) (φ ω) = φ ω :=
        min_eq_right (hle.trans (Nat.cast_nonneg K))
      dsimp only [φK]; rw [hmin]
      rcases le_total (-(K : ℝ)) (φ ω) with hK | hK
      · rw [max_eq_right hK]
      · rw [max_eq_left hK, abs_neg, abs_of_nonneg (Nat.cast_nonneg K),
          abs_of_nonpos hle]
        linarith
    · have hmin : 0 ≤ min (K : ℝ) (φ ω) := le_min (Nat.cast_nonneg K) hge
      have hmax : max (-(K : ℝ)) (min (K : ℝ) (φ ω)) = min (K : ℝ) (φ ω) :=
        max_eq_right (le_trans (by linarith [Nat.cast_nonneg (α := ℝ) K]) hmin)
      dsimp only [φK]; rw [hmax, abs_of_nonneg hmin, abs_of_nonneg hge]
      exact min_le_right _ _
  have hφK_int (K : ℕ) : Integrable (φK K) μ :=
    hφ_int.abs.mono' (hφK_meas K).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hφK_le_abs K ω)
  have hdiff_tendsto (ω : Ω) : Tendsto (fun K : ℕ ↦ |φ ω - φK K ω|) atTop (𝓝 0) := by
    obtain ⟨K, hK⟩ := exists_nat_gt |φ ω|
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop K).mono fun k hk ↦ ?_)
    have hk_gt : |φ ω| < (k : ℝ) := hK.trans_le (Nat.cast_le.mpr hk)
    have hmem := abs_lt.mp hk_gt
    dsimp only [φK]
    rw [min_eq_right hmem.2.le, max_eq_right hmem.1.le, sub_self, abs_zero]
  have htrunc_zero : Tendsto (fun K : ℕ ↦ ∫ ω, |φ ω - φK K ω| ∂μ) atTop (𝓝 0) := by
    have hm (K : ℕ) : AEStronglyMeasurable (fun ω ↦ |φ ω - φK K ω|) μ :=
      (continuous_abs.measurable.comp (hφ_meas.sub (hφK_meas K))).aestronglyMeasurable
    have hdom := tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * |φ ω|)
      hm (hφ_int.abs.const_mul 2)
      (fun K ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith [hφK_le_abs K ω]))
      (Eventually.of_forall hdiff_tendsto)
    simpa only [integral_zero] using hdom
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htrunc_zero (ε / 3) (by positivity)
  have hK_lt : ∫ ω, |φ ω - φK K ω| ∂μ < ε / 3 := by
    have hk := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hk
  have hφK_birk_bound (n : ℕ) (ω : Ω) : |birkhoffAverage ℝ T (φK K) n ω| ≤ (K : ℝ) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [birkhoffAverage_zero_apply, Nat.cast_nonneg]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    rw [birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, φK K (T^[k] ω)|
        ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |φK K (T^[k] ω)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, (K : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hφK_abs_le K _)
            (inv_nonneg.mpr hn_pos.le)
      _ = (K : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hφK_birk_int_zero : Tendsto (fun n : ℕ ↦
      ∫ ω, |birkhoffAverage ℝ T (φK K) n ω - μ[φK K | MeasurableSpace.invariants T] ω| ∂μ)
      atTop (𝓝 0) := by
    have hbirk_meas (n : ℕ) :
        AEStronglyMeasurable (fun ω ↦ |birkhoffAverage ℝ T (φK K) n ω -
          μ[φK K | MeasurableSpace.invariants T] ω|) μ := by
      have hm1 : Measurable (birkhoffAverage ℝ T (φK K) n) := by
        have heq : birkhoffAverage ℝ T (φK K) n =
            fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φK K (T^[k] ω) := by
          ext ω; simp [birkhoffAverage, birkhoffSum, smul_eq_mul]
        rw [heq]
        exact measurable_const.mul
          (Finset.measurable_sum _ fun k _ ↦ (hφK_meas K).comp (hT.measurable.iterate k))
      exact continuous_abs.comp_aestronglyMeasurable
        (hm1.aestronglyMeasurable.sub
          (integrable_condExp (m := MeasurableSpace.invariants T)
            (μ := μ) (f := φK K)).aestronglyMeasurable)
    have hdom_fn_int :
        Integrable (fun ω ↦ (K : ℝ) + |μ[φK K | MeasurableSpace.invariants T] ω|) μ :=
      (integrable_const (K : ℝ)).add integrable_condExp.abs
    have hlim_zero : ∀ᵐ ω ∂μ, Tendsto (fun n ↦
        |birkhoffAverage ℝ T (φK K) n ω - μ[φK K | MeasurableSpace.invariants T] ω|)
        atTop (𝓝 (0 : ℝ)) := by
      filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp (hφK_int K)] with ω hω
      simpa only [sub_self, abs_zero] using
        (hω.sub (tendsto_const_nhds (x := μ[φK K | MeasurableSpace.invariants T] ω))).abs
    have hdom := tendsto_integral_of_dominated_convergence
      (fun ω ↦ (K : ℝ) + |μ[φK K | MeasurableSpace.invariants T] ω|)
      hbirk_meas hdom_fn_int
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (add_le_add (hφK_birk_bound n ω) le_rfl))
      hlim_zero
    simpa only [integral_zero] using hdom
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hφK_birk_int_zero (ε / 3) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have h1 : ∫ ω, |birkhoffAverage ℝ T (φK K) n ω - μ[φK K | MeasurableSpace.invariants T] ω| ∂μ <
      ε / 3 := by
    have := hN₀ n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at this
  have hcomp_int (g : Ω → ℝ) (hg : Integrable g μ) (m : ℕ) :
      Integrable (birkhoffAverage ℝ T g m) μ := by
    have heq : birkhoffAverage ℝ T g m =
        fun ω ↦ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, g (T^[k] ω) := by
      ext ω; simp [birkhoffAverage, birkhoffSum, smul_eq_mul]
    rw [heq]
    exact (integrable_finsetSum (Finset.range m)
      fun k _ ↦ (hT.iterate k).integrable_comp_of_integrable hg).const_mul _
  have hrem_int : Integrable (fun ω ↦ |birkhoffAverage ℝ T (φ - φK K) n ω|) μ :=
    (hcomp_int (φ - φK K) (hφ_int.sub (hφK_int K)) n).abs
  have hmid_int : Integrable (fun ω ↦
      |birkhoffAverage ℝ T (φK K) n ω - μ[φK K | MeasurableSpace.invariants T] ω|) μ :=
    ((hcomp_int (φK K) (hφK_int K) n).sub integrable_condExp).abs
  have hce_diff_int : Integrable (fun ω ↦ |μ[φ - φK K | MeasurableSpace.invariants T] ω|) μ :=
    integrable_condExp.abs
  have htot_int : Integrable (fun ω ↦
      |birkhoffAverage ℝ T φ n ω - μ[φ | MeasurableSpace.invariants T] ω|) μ :=
    ((hcomp_int φ hφ_int n).sub integrable_condExp).abs
  have hae_tri : ∀ᵐ ω ∂μ,
      |birkhoffAverage ℝ T φ n ω - μ[φ | MeasurableSpace.invariants T] ω| ≤
        |birkhoffAverage ℝ T (φ - φK K) n ω| +
          |birkhoffAverage ℝ T (φK K) n ω - μ[φK K | MeasurableSpace.invariants T] ω| +
          |μ[φ - φK K | MeasurableSpace.invariants T] ω| := by
    filter_upwards [condExp_sub hφ_int (hφK_int K) (MeasurableSpace.invariants T)] with ω hce
    have hce' : μ[φ | MeasurableSpace.invariants T] ω -
        μ[φK K | MeasurableSpace.invariants T] ω =
        μ[φ - φK K | MeasurableSpace.invariants T] ω := hce.symm
    have hsplit : birkhoffAverage ℝ T φ n ω - μ[φ | MeasurableSpace.invariants T] ω =
        birkhoffAverage ℝ T (φ - φK K) n ω +
          (birkhoffAverage ℝ T (φK K) n ω - μ[φK K | MeasurableSpace.invariants T] ω) -
          μ[φ - φK K | MeasurableSpace.invariants T] ω := by
      have hb : birkhoffAverage ℝ T φ n ω =
          birkhoffAverage ℝ T (φ - φK K) n ω + birkhoffAverage ℝ T (φK K) n ω := by
        rw [← birkhoffAverage_add_apply, sub_add_cancel]
      rw [hb, ← hce']; ring
    rw [hsplit]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hle_sum : ∫ ω, |birkhoffAverage ℝ T φ n ω - μ[φ | MeasurableSpace.invariants T] ω| ∂μ ≤
      (∫ ω, |birkhoffAverage ℝ T (φ - φK K) n ω| ∂μ) +
        (∫ ω, |birkhoffAverage ℝ T (φK K) n ω - μ[φK K | MeasurableSpace.invariants T] ω| ∂μ) +
        ∫ ω, |μ[φ - φK K | MeasurableSpace.invariants T] ω| ∂μ := by
    calc ∫ ω, |birkhoffAverage ℝ T φ n ω - μ[φ | MeasurableSpace.invariants T] ω| ∂μ
        ≤ ∫ ω, (|birkhoffAverage ℝ T (φ - φK K) n ω| +
            |birkhoffAverage ℝ T (φK K) n ω - μ[φK K | MeasurableSpace.invariants T] ω|) +
            |μ[φ - φK K | MeasurableSpace.invariants T] ω| ∂μ :=
          integral_mono_ae htot_int ((hrem_int.add hmid_int).add hce_diff_int) hae_tri
      _ = ∫ ω, (|birkhoffAverage ℝ T (φ - φK K) n ω| +
            |birkhoffAverage ℝ T (φK K) n ω - μ[φK K | MeasurableSpace.invariants T] ω|) ∂μ +
            ∫ ω, |μ[φ - φK K | MeasurableSpace.invariants T] ω| ∂μ :=
          integral_add (hrem_int.add hmid_int) hce_diff_int
      _ = (∫ ω, |birkhoffAverage ℝ T (φ - φK K) n ω| ∂μ) +
            (∫ ω, |birkhoffAverage ℝ T (φK K) n ω -
              μ[φK K | MeasurableSpace.invariants T] ω| ∂μ) +
            ∫ ω, |μ[φ - φK K | MeasurableSpace.invariants T] ω| ∂μ := by
          rw [integral_add hrem_int hmid_int]
  have h2 : ∫ ω, |birkhoffAverage ℝ T (φ - φK K) n ω| ∂μ < ε / 3 :=
    (integral_abs_birkhoffAverage_le_integral_abs hT (hφ_int.sub (hφK_int K)) n).trans_lt hK_lt
  have h3 : ∫ ω, |μ[φ - φK K | MeasurableSpace.invariants T] ω| ∂μ < ε / 3 :=
    (integral_abs_condExp_le (φ - φK K)).trans_lt hK_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  linarith

/-- **Maker's Dominated Ergodic Theorem ($L^1$ convergence form)**: under the hypotheses of
`MeasurePreserving.ae_tendsto_makerAverage_condExp`, the averages
$\frac{1}{n} \sum_{k=0}^{n-1} f_{n-1-k}(T^k ω)$ converge in $L^1(μ)$ to
$μ[f_\infty \mid \mathcal{I}_T]$. -/
theorem MeasurePreserving.tendsto_integral_abs_makerAverage_condExp [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : ℕ → Ω → ℝ} {fInf M : Ω → ℝ}
    (hf_meas : ∀ n : ℕ, Measurable (f n)) (hfInf_meas : Measurable fInf)
    (hM_int : Integrable M μ) (hdom : ∀ n : ℕ, ∀ᵐ ω ∂μ, |f n ω| ≤ M ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f n ω) atTop (𝓝 (fInf ω))) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω) -
        μ[fInf | MeasurableSpace.invariants T] ω| ∂μ) atTop (𝓝 0) := by
  obtain ⟨hdom_all, hfInf_int⟩ := ae_abs_le_and_integrable_limit hfInf_meas hM_int hdom hlim
  have hf_int (n : ℕ) : Integrable (f n) μ :=
    hM_int.mono' (hf_meas n).aestronglyMeasurable (hdom n)
  have hg_int (N : ℕ) : Integrable (makerTailSup f fInf N) μ :=
    (hM_int.const_mul 2).mono' (measurable_makerTailSup hf_meas hfInf_meas N).aestronglyMeasurable
      (makerTailSup_norm_le hdom_all N)
  have hg_int_zero := tendsto_integral_makerTailSup_zero hf_meas hfInf_meas hM_int hdom_all hlim
  have hbirk_l1 := tendsto_integral_abs_birkhoffAverage_condExp hT hfInf_meas hfInf_int
  have horb_fin : ∀ᵐ ω ∂μ, ∀ N k : ℕ, makerTailSupEnn f fInf N (T^[k] ω) < ⊤ :=
    ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun k ↦
      (hT.iterate k).quasiMeasurePreserving.ae (ae_makerTailSupEnn_lt_top hdom_all N)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_int_zero (ε / 4) (by positivity)
  have hN_lt : ∫ ω, makerTailSup f fInf N ω ∂μ < ε / 4 := by
    have hNk := hN N le_rfl
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ makerTailSup_nonneg N _)] at hNk
  have htail_ratio : Tendsto
      (fun n : ℕ ↦ ((N : ℝ) / (n : ℝ)) * ∫ ω, makerTailSup f fInf 0 ω ∂μ) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_const_nhds (x := (N : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const _
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htail_ratio (ε / 4) (by positivity)
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hbirk_l1 (ε / 2) (by positivity)
  refine ⟨max (N + 1) (max M₁ M₂), fun n hn ↦ ?_⟩
  have hnN : N + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : M₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : M₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hmaker_int : Integrable
      (fun ω ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω)) μ :=
    (integrable_finsetSum (Finset.range n) fun k _ ↦
      (hT.iterate k).integrable_comp_of_integrable (hf_int (n - 1 - k))).const_mul _
  have hbirk_int : Integrable (birkhoffAverage ℝ T fInf n) μ := by
    have heq : birkhoffAverage ℝ T fInf n =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, fInf (T^[k] ω) := by
      ext ω; simp [birkhoffAverage, birkhoffSum, smul_eq_mul]
    rw [heq]
    exact (integrable_finsetSum (Finset.range n) fun k _ ↦
      (hT.iterate k).integrable_comp_of_integrable hfInf_int).const_mul _
  have hleft_int : Integrable (fun ω ↦
      |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω) -
        birkhoffAverage ℝ T fInf n ω|) μ :=
    (hmaker_int.sub hbirk_int).abs
  have hright_int : Integrable (fun ω ↦
      |birkhoffAverage ℝ T fInf n ω - μ[fInf | MeasurableSpace.invariants T] ω|) μ :=
    (hbirk_int.sub integrable_condExp).abs
  have htot_int : Integrable (fun ω ↦
      |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω) -
        μ[fInf | MeasurableSpace.invariants T] ω|) μ :=
    (hmaker_int.sub integrable_condExp).abs
  have htri : ∫ ω, |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω) -
        μ[fInf | MeasurableSpace.invariants T] ω| ∂μ ≤
      (∫ ω, |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω) -
          birkhoffAverage ℝ T fInf n ω| ∂μ) +
        ∫ ω, |birkhoffAverage ℝ T fInf n ω - μ[fInf | MeasurableSpace.invariants T] ω| ∂μ := by
    refine (integral_mono htot_int (hleft_int.add hright_int) fun ω ↦ ?_).trans_eq
      (integral_add hleft_int hright_int)
    simpa [sub_eq_add_neg] using abs_sub_le
      ((1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω))
      (birkhoffAverage ℝ T fInf n ω) (μ[fInf | MeasurableSpace.invariants T] ω)
  have hhead_bound : ∫ ω, |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω) -
      birkhoffAverage ℝ T fInf n ω| ∂μ ≤
      ∫ ω, makerTailSup f fInf N ω ∂μ +
        ((N : ℝ) / (n : ℝ)) * ∫ ω, makerTailSup f fInf 0 ω ∂μ := by
    have hsum1_int : Integrable
        (fun ω ↦ ∑ k ∈ Finset.range (n - N), makerTailSup f fInf N (T^[k] ω)) μ :=
      integrable_finsetSum (Finset.range (n - N)) fun k _ ↦
        (hT.iterate k).integrable_comp_of_integrable (hg_int N)
    have hsum2_int : Integrable
        (fun ω ↦ ∑ k ∈ Finset.Ico (n - N) n, makerTailSup f fInf 0 (T^[k] ω)) μ :=
      integrable_finsetSum (Finset.Ico (n - N) n) fun k _ ↦
        (hT.iterate k).integrable_comp_of_integrable (hg_int 0)
    have hrhs_int : Integrable (fun ω ↦ (n : ℝ)⁻¹ *
        (∑ k ∈ Finset.range (n - N), makerTailSup f fInf N (T^[k] ω) +
          ∑ k ∈ Finset.Ico (n - N) n, makerTailSup f fInf 0 (T^[k] ω))) μ :=
      (hsum1_int.add hsum2_int).const_mul _
    have hae_le : ∀ᵐ ω ∂μ, |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω) -
          birkhoffAverage ℝ T fInf n ω| ≤
        (n : ℝ)⁻¹ * (∑ k ∈ Finset.range (n - N), makerTailSup f fInf N (T^[k] ω) +
          ∑ k ∈ Finset.Ico (n - N) n, makerTailSup f fInf 0 (T^[k] ω)) := by
      filter_upwards [horb_fin] with ω hfinω
      exact abs_makerAverage_sub_birkhoffAverage_le hfinω hnN
    have hint_le := integral_mono_ae hleft_int hrhs_int hae_le
    have hcomp_g (Midx k : ℕ) :
        ∫ ω, makerTailSup f fInf Midx (T^[k] ω) ∂μ = ∫ ω, makerTailSup f fInf Midx ω ∂μ := by
      have hmpk := hT.iterate k
      have hm : AEStronglyMeasurable (makerTailSup f fInf Midx) (μ.map (T^[k])) :=
        hmpk.map_eq.symm ▸ (hg_int Midx).aestronglyMeasurable
      rw [← integral_map hmpk.aemeasurable hm, hmpk.map_eq]
    have hs1 : ∫ ω, ∑ k ∈ Finset.range (n - N), makerTailSup f fInf N (T^[k] ω) ∂μ =
        ((n - N : ℕ) : ℝ) * ∫ ω, makerTailSup f fInf N ω ∂μ := by
      rw [integral_finsetSum (Finset.range (n - N))
        (f := fun k ω ↦ makerTailSup f fInf N (T^[k] ω))
        fun k _ ↦ (hT.iterate k).integrable_comp_of_integrable (hg_int N)]
      simp_rw [hcomp_g N, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hs2 : ∫ ω, ∑ k ∈ Finset.Ico (n - N) n, makerTailSup f fInf 0 (T^[k] ω) ∂μ =
        (N : ℝ) * ∫ ω, makerTailSup f fInf 0 ω ∂μ := by
      rw [integral_finsetSum (Finset.Ico (n - N) n)
        (f := fun k ω ↦ makerTailSup f fInf 0 (T^[k] ω))
        fun k _ ↦ (hT.iterate k).integrable_comp_of_integrable (hg_int 0)]
      simp_rw [hcomp_g 0, Finset.sum_const, Nat.card_Ico,
        show n - (n - N) = N by omega, nsmul_eq_mul]
    rw [integral_const_mul, integral_add hsum1_int hsum2_int, hs1, hs2] at hint_le
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hratio_le : ((n - N : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; exact Nat.cast_le.mpr (Nat.sub_le n N)
    have h_int_nn : 0 ≤ ∫ ω, makerTailSup f fInf N ω ∂μ :=
      integral_nonneg fun _ ↦ makerTailSup_nonneg N _
    calc ∫ ω, |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω) -
            birkhoffAverage ℝ T fInf n ω| ∂μ
        ≤ (n : ℝ)⁻¹ * (((n - N : ℕ) : ℝ) * ∫ ω, makerTailSup f fInf N ω ∂μ +
            (N : ℝ) * ∫ ω, makerTailSup f fInf 0 ω ∂μ) := hint_le
      _ = (((n - N : ℕ) : ℝ) / (n : ℝ)) * ∫ ω, makerTailSup f fInf N ω ∂μ +
            ((N : ℝ) / (n : ℝ)) * ∫ ω, makerTailSup f fInf 0 ω ∂μ := by
          simp only [div_eq_mul_inv]; ring
      _ ≤ 1 * ∫ ω, makerTailSup f fInf N ω ∂μ +
            ((N : ℝ) / (n : ℝ)) * ∫ ω, makerTailSup f fInf 0 ω ∂μ := by
          gcongr
      _ = ∫ ω, makerTailSup f fInf N ω ∂μ +
            ((N : ℝ) / (n : ℝ)) * ∫ ω, makerTailSup f fInf 0 ω ∂μ := by rw [one_mul]
  have htail_lt : ((N : ℝ) / (n : ℝ)) * ∫ ω, makerTailSup f fInf 0 ω ∂μ < ε / 4 := by
    have h1 := hM₁ n hn1
    have hnn : 0 ≤ ((N : ℝ) / (n : ℝ)) * ∫ ω, makerTailSup f fInf 0 ω ∂μ :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg n))
        (integral_nonneg fun _ ↦ makerTailSup_nonneg 0 _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
  have hbirk_lt : ∫ ω, |birkhoffAverage ℝ T fInf n ω -
      μ[fInf | MeasurableSpace.invariants T] ω| ∂μ < ε / 2 := by
    have h2 := hM₂ n hn2
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  linarith

private lemma condExp_invariants_ae_eq_integral_of_ergodic [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) {fInf : Ω → ℝ} (hfInf : Integrable fInf μ) :
    μ[fInf | MeasurableSpace.invariants T] =ᵐ[μ] fun _ ↦ ∫ ω', fInf ω' ∂μ := by
  filter_upwards [hT.toMeasurePreserving.ae_tendsto_birkhoffAverage_condExp hfInf,
    hT.ae_tendsto_birkhoffAverage_integral hfInf] with ω h1 h2
  exact tendsto_nhds_unique h1 h2

/-- **Ergodic Maker Theorem (almost-everywhere form)**: if $T$ is ergodic for a probability
measure $μ$, $f_n \to f_\infty$ $μ$-almost everywhere, and $|f_n| \le M$ $μ$-almost everywhere for
an integrable function $M \in L^1(μ)$, then
$\frac{1}{n} \sum_{k=0}^{n-1} f_{n-1-k}(T^k ω) \to \int f_\infty\,dμ$ for $μ$-almost every $ω$. -/
theorem ae_tendsto_makerAverage_integral_of_ergodic [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {f : ℕ → Ω → ℝ} {fInf M : Ω → ℝ} (hf_meas : ∀ n : ℕ, Measurable (f n))
    (hfInf_meas : Measurable fInf) (hM_int : Integrable M μ)
    (hdom : ∀ n : ℕ, ∀ᵐ ω ∂μ, |f n ω| ≤ M ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f n ω) atTop (𝓝 (fInf ω))) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω))
      atTop (𝓝 (∫ ω', fInf ω' ∂μ)) := by
  obtain ⟨_, hfInf_int⟩ := ae_abs_le_and_integrable_limit (μ := μ) hfInf_meas hM_int hdom hlim
  have hce := condExp_invariants_ae_eq_integral_of_ergodic hT hfInf_int
  filter_upwards [hT.toMeasurePreserving.ae_tendsto_makerAverage_condExp
    hf_meas hfInf_meas hM_int hdom hlim, hce] with ω hω hωce
  rwa [hωce] at hω

/-- **Ergodic Maker Theorem ($L^1$ form)**: under the hypotheses of
`ae_tendsto_makerAverage_integral_of_ergodic`, the moving-index Cesàro averages converge in
$L^1(μ)$ to the constant $\int f_\infty\,dμ$. -/
theorem tendsto_integral_abs_makerAverage_integral_of_ergodic [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) {f : ℕ → Ω → ℝ} {fInf M : Ω → ℝ}
    (hf_meas : ∀ n : ℕ, Measurable (f n)) (hfInf_meas : Measurable fInf)
    (hM_int : Integrable M μ) (hdom : ∀ n : ℕ, ∀ᵐ ω ∂μ, |f n ω| ≤ M ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f n ω) atTop (𝓝 (fInf ω))) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω) -
        ∫ ω', fInf ω' ∂μ| ∂μ) atTop (𝓝 0) := by
  obtain ⟨_, hfInf_int⟩ := ae_abs_le_and_integrable_limit (μ := μ) hfInf_meas hM_int hdom hlim
  have hce := condExp_invariants_ae_eq_integral_of_ergodic hT hfInf_int
  refine (hT.toMeasurePreserving.tendsto_integral_abs_makerAverage_condExp
    hf_meas hfInf_meas hM_int hdom hlim).congr fun n ↦ integral_congr_ae ?_
  filter_upwards [hce] with ω hω using by rw [hω]

end MakerErgodic

section Witnesses

private noncomputable def fairBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  refine ⟨?_⟩
  simp [fairBoolMeasure, ENNReal.inv_two_add_inv_two]

private lemma ergodic_boolNot_fairBoolMeasure : Ergodic Bool.not fairBoolMeasure := by
  have hmp : MeasurePreserving Bool.not fairBoolMeasure fairBoolMeasure := by
    refine ⟨Measurable.of_discrete, ?_⟩
    rw [fairBoolMeasure, Measure.map_add _ _ Measurable.of_discrete,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Measure.map_dirac, Measure.map_dirac]
    simpa [Bool.not_true, Bool.not_false] using add_comm
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) ((2⁻¹ : ℝ≥0∞) • Measure.dirac true)
  refine Ergodic.of_preimage_eq hmp fun s _ hs ↦ ?_
  have hpre (b : Bool) : b ∈ s ↔ (!b) ∈ s := by
    change b ∈ s ↔ b ∈ Bool.not ⁻¹' s
    rw [hs]
  rw [Filter.eventuallyEmptyOrUniv_iff]
  by_cases ht : true ∈ s
  · have hf : false ∈ s := by simpa using (hpre true).mp ht
    have huniv : s = Set.univ := by
      ext b; cases b <;> simp [ht, hf]
    left; simp [huniv]
  · have hf : false ∉ s := by simpa using mt (hpre true).mpr ht
    have hempty : s = ∅ := by
      ext b; cases b <;> simp [ht, hf]
    right; simp [hempty]

private lemma integral_fairBoolMeasure (g : Bool → ℝ) :
    ∫ b, g b ∂fairBoolMeasure = (2⁻¹ : ℝ) * g true + (2⁻¹ : ℝ) * g false := by
  have hi : Integrable g fairBoolMeasure := by
    have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
    have hbd : ∀ b : Bool, ‖g b‖ ≤ max ‖g true‖ ‖g false‖ := fun b ↦ by
      cases b <;> simp
    exact (integrable_const _).mono' (Measurable.of_discrete (f := g)).aestronglyMeasurable
      (Eventually.of_forall hbd)
  have hi1 : Integrable g ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
    hi.mono_measure (Measure.le_add_right le_rfl)
  have hi2 : Integrable g ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    hi.mono_measure (Measure.le_add_left le_rfl)
  rw [fairBoolMeasure, integral_add_measure hi1 hi2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- **Nontrivial separation witnesses for Maker's ergodic theorem**: on the nontrivial probability
space `Bool` equipped with the fair Bernoulli measure and the ergodic negation map `Bool.not`,
there exist sequences $(f_n)$ satisfying uniform exponential tail bounds (hence integrable
maximal envelope) and $L^1$ domination such that:
1. $f_n^{(0)}(\omega) = (-1)^{\mathbf{1}_{\omega=\mathrm{false}}} + \frac{1}{n+1}$ converges to
   a zero-mean limit, so its Maker averages converge almost everywhere to $0$; and
2. $f_n^{(1)}(\omega) = 2\mathbf{1}_{\omega=\mathrm{true}} + \frac{1}{n+1}$ converges to a
   limit of mean $1 > 0$, so its Maker averages converge almost everywhere to $1 \ne 0$. -/
theorem exists_nontrivial_makerAverage_zero_and_pos :
    Nontrivial Bool ∧
      (∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (T : Bool → Bool)
          (f : ℕ → Bool → ℝ) (fInf M : Bool → ℝ),
          Ergodic T μ ∧ (∀ n : ℕ, Measurable (f n)) ∧ Measurable fInf ∧ Integrable M μ ∧
            Integrable (fun ω ↦ (⨆ n : ℕ, ENNReal.ofReal (f n ω)).toReal) μ ∧
            (∀ n : ℕ, ∀ᵐ ω ∂μ, |f n ω| ≤ M ω) ∧
            (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f n ω) atTop (𝓝 (fInf ω))) ∧
            ∫ ω', fInf ω' ∂μ = 0 ∧
            (∀ᵐ ω ∂μ, Tendsto
              (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω))
              atTop (𝓝 (0 : ℝ)))) ∧
      (∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (T : Bool → Bool)
          (f : ℕ → Bool → ℝ) (fInf M : Bool → ℝ) (L : ℝ),
          Ergodic T μ ∧ 0 < L ∧ (∀ n : ℕ, Measurable (f n)) ∧ Measurable fInf ∧
            Integrable M μ ∧
            Integrable (fun ω ↦ (⨆ n : ℕ, ENNReal.ofReal (f n ω)).toReal) μ ∧
            (∀ n : ℕ, ∀ᵐ ω ∂μ, |f n ω| ≤ M ω) ∧
            (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f n ω) atTop (𝓝 (fInf ω))) ∧
            ∫ ω', fInf ω' ∂μ = L ∧
            (∀ᵐ ω ∂μ, Tendsto
              (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω))
              atTop (𝓝 L))) := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  have hErg : Ergodic Bool.not fairBoolMeasure := ergodic_boolNot_fairBoolMeasure
  refine ⟨inferInstance, ?_, ?_⟩
  · let f₀ : ℕ → Bool → ℝ := fun n b ↦ (if b then (1 : ℝ) else -1) + 1 / ((n : ℝ) + 1)
    let fInf₀ : Bool → ℝ := fun b ↦ if b then 1 else -1
    let M₀ : Bool → ℝ := fun _ ↦ 2
    have hM₀_int : Integrable M₀ fairBoolMeasure := integrable_const 2
    have htail₀ (k : ℕ) : fairBoolMeasure {ω : Bool | ∃ n : ℕ, (k : ℝ) < f₀ n ω} ≤
        ENNReal.ofReal (Real.exp 2 * Real.exp (-(1 : ℝ) * (k : ℝ))) := by
      rcases lt_or_ge k 2 with hk | hk
      · have h1 : (1 : ℝ) ≤ Real.exp 2 * Real.exp (-(1 : ℝ) * (k : ℝ)) := by
          rw [← Real.exp_add]
          have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
          exact Real.one_le_exp (by linarith)
        exact (measure_mono (Set.subset_univ _)).trans
          (measure_univ.le.trans (ENNReal.one_le_ofReal.mpr h1))
      · have hempty : {ω : Bool | ∃ n : ℕ, (k : ℝ) < f₀ n ω} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
            not_lt]
          intro n
          have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
          cases ω <;> dsimp only [f₀] <;> norm_num <;> linarith
        rw [hempty, measure_empty]; exact bot_le
    have hsup₀ : Integrable (fun ω ↦ (⨆ n : ℕ, ENNReal.ofReal (f₀ n ω)).toReal) fairBoolMeasure :=
      integrable_iSup_of_exp_tail_le (fun _ ↦ Measurable.of_discrete)
        (Real.exp_pos 2).le zero_lt_one htail₀
    have hdom₀ (n : ℕ) : ∀ᵐ ω ∂fairBoolMeasure, |f₀ n ω| ≤ M₀ ω :=
      Eventually.of_forall fun ω ↦ by
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        cases ω <;> dsimp only [f₀, M₀] <;> rw [abs_le] <;> constructor <;> norm_num <;> linarith
    have hlim₀ : ∀ᵐ ω ∂fairBoolMeasure, Tendsto (fun n : ℕ ↦ f₀ n ω) atTop (𝓝 (fInf₀ ω)) :=
      Eventually.of_forall fun ω ↦ by
        simpa [f₀, fInf₀] using tendsto_const_nhds.add tendsto_inv_nat_add_one
    have hint₀ : ∫ ω', fInf₀ ω' ∂fairBoolMeasure = 0 := by
      rw [integral_fairBoolMeasure]; simp [fInf₀]
    have hae₀ := ae_tendsto_makerAverage_integral_of_ergodic hErg
      (fun _ ↦ Measurable.of_discrete) Measurable.of_discrete hM₀_int hdom₀ hlim₀
    rw [hint₀] at hae₀
    exact ⟨fairBoolMeasure, inferInstance, Bool.not, f₀, fInf₀, M₀, hErg,
      fun _ ↦ Measurable.of_discrete, Measurable.of_discrete, hM₀_int, hsup₀, hdom₀, hlim₀,
      hint₀, hae₀⟩
  · let f₁ : ℕ → Bool → ℝ := fun n b ↦ (if b then (2 : ℝ) else 0) + 1 / ((n : ℝ) + 1)
    let fInf₁ : Bool → ℝ := fun b ↦ if b then 2 else 0
    let M₁ : Bool → ℝ := fun _ ↦ 3
    have hM₁_int : Integrable M₁ fairBoolMeasure := integrable_const 3
    have htail₁ (k : ℕ) : fairBoolMeasure {ω : Bool | ∃ n : ℕ, (k : ℝ) < f₁ n ω} ≤
        ENNReal.ofReal (Real.exp 3 * Real.exp (-(1 : ℝ) * (k : ℝ))) := by
      rcases lt_or_ge k 3 with hk | hk
      · have h1 : (1 : ℝ) ≤ Real.exp 3 * Real.exp (-(1 : ℝ) * (k : ℝ)) := by
          rw [← Real.exp_add]
          have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
          exact Real.one_le_exp (by linarith)
        exact (measure_mono (Set.subset_univ _)).trans
          (measure_univ.le.trans (ENNReal.one_le_ofReal.mpr h1))
      · have hempty : {ω : Bool | ∃ n : ℕ, (k : ℝ) < f₁ n ω} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
            not_lt]
          intro n
          have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
          cases ω <;> dsimp only [f₁] <;> norm_num <;> linarith
        rw [hempty, measure_empty]; exact bot_le
    have hsup₁ : Integrable (fun ω ↦ (⨆ n : ℕ, ENNReal.ofReal (f₁ n ω)).toReal) fairBoolMeasure :=
      integrable_iSup_of_exp_tail_le (fun _ ↦ Measurable.of_discrete)
        (Real.exp_pos 3).le zero_lt_one htail₁
    have hdom₁ (n : ℕ) : ∀ᵐ ω ∂fairBoolMeasure, |f₁ n ω| ≤ M₁ ω :=
      Eventually.of_forall fun ω ↦ by
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        cases ω <;> dsimp only [f₁, M₁] <;> rw [abs_le] <;> constructor <;> norm_num <;> linarith
    have hlim₁ : ∀ᵐ ω ∂fairBoolMeasure, Tendsto (fun n : ℕ ↦ f₁ n ω) atTop (𝓝 (fInf₁ ω)) :=
      Eventually.of_forall fun ω ↦ by
        simpa [f₁, fInf₁] using tendsto_const_nhds.add tendsto_inv_nat_add_one
    have hint₁ : ∫ ω', fInf₁ ω' ∂fairBoolMeasure = 1 := by
      rw [integral_fairBoolMeasure]; norm_num [fInf₁]
    have hae₁ := ae_tendsto_makerAverage_integral_of_ergodic hErg
      (fun _ ↦ Measurable.of_discrete) Measurable.of_discrete hM₁_int hdom₁ hlim₁
    rw [hint₁] at hae₁
    exact ⟨fairBoolMeasure, inferInstance, Bool.not, f₁, fInf₁, M₁, 1, hErg, zero_lt_one,
      fun _ ↦ Measurable.of_discrete, Measurable.of_discrete, hM₁_int, hsup₁, hdom₁, hlim₁,
      hint₁, hae₁⟩

end Witnesses

end MeasureTheory
