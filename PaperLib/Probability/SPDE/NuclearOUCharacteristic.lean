/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SPDE.NuclearDualPaths
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Martingale.Basic
import PaperLib.Probability.Martingale.ContinuousExponential
import PaperLib.Probability.Martingale.DyadicStopping
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Conditional Characteristic Function for Nuclear Ornstein–Uhlenbeck Laws

This module proves the Holley–Stroock conditional characteristic function identity for
continuous-path generalized Ornstein–Uhlenbeck martingale laws in the strong dual $N'_\beta$ of a
real Fréchet space $N$, under standard Lean axioms.

## Main declarations

- `PaperLib.ProbabilityTheory.condExp_cexp_nuclearOU_of_martingale`: any continuous-path Borel
  probability
  measure on $D([0, T], N'_\beta)$ solving the first- and second-moment generalized
  Ornstein–Uhlenbeck martingale problem satisfies the conditional characteristic function formula
  $\mathbb{E}[e^{i \xi Y_t(x)} \mid \mathcal{F}_s] =
    \exp(i \xi Y_s(S_{t-s} x) - \frac{1}{2}\xi^2 \int_0^{t-s} B(S_r x, S_r x)\,dr)$.
-/

public section

open Filter Set MeasureTheory TopologicalSpace
open scoped NNReal ENNReal Topology Uniformity

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Part 1: Continuous Paths, Bilinear Continuity, and Elementary Bounds -/

section Preliminaries

private lemma isClosed_range_ofContinuous {T : ℝ} {E : Type*} [UniformSpace E] :
    IsClosed (Set.range (SkorokhodIcc.ofContinuous :
      C(Set.Icc (0 : ℝ) T, E) → SkorokhodIcc T E)) := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  suffices hcont : Continuous ⇑f from ⟨⟨⇑f, hcont⟩, SkorokhodIcc.ext fun _ ↦ rfl⟩
  rw [continuous_iff_continuousAt]; intro t₀; rw [ContinuousAt, Filter.tendsto_def]; intro U hU
  obtain ⟨U₀, hU₀_uni, hU₀_sub⟩ := UniformSpace.mem_nhds_iff.mp hU
  obtain ⟨V, hV_uni, _, hV_comp⟩ := comp_symm_of_uniformity hU₀_uni
  obtain ⟨W, hW_uni, hW_symm, hW_comp⟩ := comp_symm_of_uniformity hV_uni
  obtain ⟨g, ⟨γ, _, hγW⟩, ⟨g₀, rfl⟩⟩ := mem_closure_iff_nhds.mp hf _
    ((SkorokhodIcc.nhds_hasBasis f).mem_of_mem (i := (1, W)) ⟨zero_lt_one, hW_uni⟩)
  have hnhds : ∀ᶠ s in 𝓝 t₀, g₀ (γ.symm s) ∈ SetRel.ball W (g₀ (γ.symm t₀)) :=
    ((g₀.continuous.comp γ.symm.continuous).continuousAt (x := t₀))
      (UniformSpace.mem_nhds_iff.mpr ⟨W, hW_uni, Subset.rfl⟩)
  filter_upwards [hnhds] with s hs
  have h1 : (f s, g₀ (γ.symm s)) ∈ W := by
    simpa [SkorokhodIcc.ofContinuous_apply, γ.apply_symm_apply] using hγW (γ.symm s)
  have h2 : (f t₀, g₀ (γ.symm t₀)) ∈ W := by
    simpa [SkorokhodIcc.ofContinuous_apply, γ.apply_symm_apply] using hγW (γ.symm t₀)
  exact hU₀_sub (hV_comp ⟨g₀ (γ.symm t₀), hW_comp ⟨g₀ (γ.symm s), h1, hs⟩,
    hW_comp ⟨f t₀, hW_symm h2, refl_mem_uniformity hW_uni⟩⟩)

private lemma ae_continuous_of_measure_range_ofContinuous_eq_one {T : ℝ} {E : Type*}
    [UniformSpace E] {ν : MeasureTheory.ProbabilityMeasure (SkorokhodIcc T E)}
    (hcont : ν.toMeasure (Set.range (SkorokhodIcc.ofContinuous :
      C(Set.Icc (0 : ℝ) T, E) → SkorokhodIcc T E)) = 1) :
    ∀ᵐ (Y : SkorokhodIcc T E) ∂ν.toMeasure, Continuous ⇑Y := by
  let CΩ : Set (SkorokhodIcc T E) :=
    Set.range (SkorokhodIcc.ofContinuous : C(Set.Icc (0 : ℝ) T, E) → SkorokhodIcc T E)
  have hnull : ν.toMeasure CΩᶜ = 0 := by
    rw [measure_compl isClosed_range_ofContinuous.measurableSet (measure_ne_top ν.toMeasure _),
      measure_univ, hcont, tsub_self]
  have hmem : ∀ᵐ (Y : SkorokhodIcc T E) ∂ν.toMeasure, Y ∈ CΩ := by rw [ae_iff]; exact hnull
  filter_upwards [hmem] with Y hY
  rcases hY with ⟨f, rfl⟩; simpa [SkorokhodIcc.coe_ofContinuous] using f.continuous

private lemma continuousOn_bilin_semigroup_diag {N : Type*} [AddCommGroup N] [Module ℝ N]
    [UniformSpace N] [IsFrechetSpace ℝ N] {S : ℝ → N →L[ℝ] N}
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    (B : N →L[ℝ] N →L[ℝ] ℝ) (x : N) :
    ContinuousOn (fun r : ℝ ↦ B (S r x) (S r x)) (Set.Ici 0) := by
  have := IsFrechetSpace.isUniformAddGroup (𝕜 := ℝ) (E := N)
  obtain ⟨pB, hpB_cont, hpB_le⟩ := exists_continuous_seminorm_bilin_le B
  intro r₀ hr₀; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  have hS_t : Tendsto (fun r : ℝ ↦ S r x) (𝓝[Set.Ici 0] r₀) (𝓝 (S r₀ x)) := hScont x r₀ hr₀
  have hdiff_t : Tendsto (fun r : ℝ ↦ S r x - S r₀ x) (𝓝[Set.Ici 0] r₀) (𝓝 0) := by
    simpa only [sub_self] using hS_t.sub (tendsto_const_nhds (x := S r₀ x))
  have hsub_t : Tendsto (fun r : ℝ ↦ pB (S r x - S r₀ x)) (𝓝[Set.Ici 0] r₀) (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using
      (hpB_cont.continuousAt (x := 0)).tendsto.comp hdiff_t
  have hprod : Tendsto (fun r : ℝ ↦ pB (S r x - S r₀ x) * (pB (S r x) + pB (S r₀ x)))
      (𝓝[Set.Ici 0] r₀) (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      hsub_t.mul (((hpB_cont.continuousAt (x := S r₀ x)).tendsto.comp hS_t).add tendsto_const_nhds)
  filter_upwards [(Metric.tendsto_nhds.mp hprod) ε hε] with r hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (apply_nonneg pB _)
    (add_nonneg (apply_nonneg pB _) (apply_nonneg pB _)))] at hr
  rw [Real.dist_eq, show B (S r x) (S r x) - B (S r₀ x) (S r₀ x) =
    B (S r x - S r₀ x) (S r x) + B (S r₀ x) (S r x - S r₀ x) by
    rw [map_sub, sub_apply, map_sub]; ring]
  linarith [abs_add_le (B (S r x - S r₀ x) (S r x)) (B (S r₀ x) (S r x - S r₀ x)),
    hpB_le (S r x - S r₀ x) (S r x), hpB_le (S r₀ x) (S r x - S r₀ x)]

private lemma continuous_eval_semigroup_prod {N : Type*} [AddCommGroup N] [Module ℝ N]
    [UniformSpace N] [IsFrechetSpace ℝ N] {T : ℝ} {S : ℝ → N →L[ℝ] N}
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    {Y : SkorokhodIcc T (StrongDual ℝ N)} (hY : Continuous ⇑Y) (y : N) :
    Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ Y p.1 (S (p.2 : ℝ) y)) := by
  have := IsFrechetSpace.isUniformAddGroup (𝕜 := ℝ) (E := N)
  have : ContinuousSMul ℝ N := (PolynormableSpace.withSeminorms ℝ N).continuousSMul
  obtain ⟨pY, hpY_cont, hpY_le⟩ := SkorokhodIcc.exists_continuous_seminorm_eval_le Y
  rw [continuous_iff_continuousAt]; intro ⟨u₀, w₀⟩; rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hS_t : Tendsto (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ S (p.2 : ℝ) y)
      (𝓝 (u₀, w₀)) (𝓝 (S (w₀ : ℝ) y)) :=
    (hScont y (w₀ : ℝ) w₀.2.1).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto
        (.of_forall fun p ↦ p.2.2.1))
  have hdiff_t : Tendsto (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦
      S (p.2 : ℝ) y - S (w₀ : ℝ) y) (𝓝 (u₀, w₀)) (𝓝 0) := by
    simpa only [sub_self] using hS_t.sub (tendsto_const_nhds (x := S (w₀ : ℝ) y))
  have hp_t : Tendsto (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦
      pY (S (p.2 : ℝ) y - S (w₀ : ℝ) y)) (𝓝 (u₀, w₀)) (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using
      (hpY_cont.continuousAt (x := 0)).tendsto.comp hdiff_t
  have hY_t : Tendsto (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦
      Y p.1 (S (w₀ : ℝ) y)) (𝓝 (u₀, w₀)) (𝓝 (Y u₀ (S (w₀ : ℝ) y))) :=
    ((SkorokhodIcc.strongDualEvalCLM (S (w₀ : ℝ) y)).continuous.comp
      (hY.comp continuous_fst)).continuousAt.tendsto
  filter_upwards [(Metric.tendsto_nhds.mp hp_t) (ε / 2) (half_pos hε),
    (Metric.tendsto_nhds.mp hY_t) (ε / 2) (half_pos hε)] with p hp1 hp2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg pY _)] at hp1
  rw [Real.dist_eq] at hp2 ⊢
  rw [show Y p.1 (S (p.2 : ℝ) y) - Y u₀ (S (w₀ : ℝ) y) =
    Y p.1 (S (p.2 : ℝ) y - S (w₀ : ℝ) y) + (Y p.1 (S (w₀ : ℝ) y) - Y u₀ (S (w₀ : ℝ) y)) by
    rw [map_sub]; ring]
  linarith [abs_add_le (Y p.1 (S (p.2 : ℝ) y - S (w₀ : ℝ) y))
    (Y p.1 (S (w₀ : ℝ) y) - Y u₀ (S (w₀ : ℝ) y)), hpY_le p.1 (S (p.2 : ℝ) y - S (w₀ : ℝ) y)]

private lemma continuous_martingale_path {N : Type*} [AddCommGroup N] [Module ℝ N]
    [UniformSpace N] [IsFrechetSpace ℝ N] {T : ℝ} (hT : 0 < T) (A : N →L[ℝ] N)
    {Y : SkorokhodIcc T (StrongDual ℝ N)} (hY : Continuous ⇑Y) (y : N) :
    Continuous (fun u : Set.Icc (0 : ℝ) T ↦
      Y u y - Y ⟨0, le_rfl, hT.le⟩ y -
        ∫ r in (0 : ℝ)..(u : ℝ), Set.IccExtend hT.le (fun w ↦ Y w (A y)) r) := by
  have : ContinuousSMul ℝ N := (PolynormableSpace.withSeminorms ℝ N).continuousSMul
  have hExt : Continuous (Set.IccExtend hT.le (fun w : Set.Icc (0 : ℝ) T ↦ Y w (A y))) :=
    ((SkorokhodIcc.strongDualEvalCLM (A y)).continuous.comp hY).comp continuous_projIcc
  exact (((SkorokhodIcc.strongDualEvalCLM y).continuous.comp hY).sub continuous_const).sub
    ((intervalIntegral.continuous_primitive (fun a b ↦ hExt.intervalIntegrable a b) 0).comp
      continuous_subtype_val)

private lemma norm_cexp_I_mul_add_real (ξ x y : ℝ) :
    ‖Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ) + (y : ℂ))‖ = Real.exp y := by
  rw [show Complex.I * (ξ : ℂ) * (x : ℂ) + (y : ℂ) =
    Complex.I * ((ξ * x : ℝ) : ℂ) + (y : ℂ) by push_cast; ring, Complex.exp_add, norm_mul,
    Complex.norm_exp_I_mul_ofReal, one_mul, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos y)]

private lemma norm_cexp_I_mul_mul_sub_one_le (ξ θ : ℝ) :
    ‖Complex.exp (Complex.I * (ξ : ℂ) * (θ : ℂ)) - 1‖ ≤ |ξ| * |θ| := by
  rw [show Complex.I * (ξ : ℂ) * (θ : ℂ) = Complex.I * ((ξ * θ : ℝ) : ℂ) by push_cast; ring,
    ← abs_mul]
  set φ : ℝ := ξ * θ
  have hsq : ‖Complex.exp (Complex.I * (φ : ℂ)) - 1‖ ^ 2 = (2 * Real.sin (φ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_comm Complex.I (φ : ℂ)]
    have hcos : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
      have := Real.cos_two_mul' (φ / 2); rw [mul_div_cancel₀ φ two_ne_zero] at this
      linarith [Real.sin_sq_add_cos_sq (φ / 2)]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos two_pos]
  calc 2 * |Real.sin (φ / 2)| ≤ 2 * |φ / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs two_pos.le
    _ = |φ| := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), mul_div_cancel₀ _ two_ne_zero]

private lemma norm_cexp_I_mul_mul_sub_one_le_two (ξ θ : ℝ) :
    ‖Complex.exp (Complex.I * (ξ : ℂ) * (θ : ℂ)) - 1‖ ≤ 2 := by
  rw [show Complex.I * (ξ : ℂ) * (θ : ℂ) = Complex.I * ((ξ * θ : ℝ) : ℂ) by push_cast; ring]
  exact (norm_sub_le _ _).trans (by rw [Complex.norm_exp_I_mul_ofReal, norm_one]; norm_num)

private lemma exists_div_two_pow_lt_of_nonneg {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, x / (2 ^ n : ℝ) < δ := by
  by_cases h0 : x = 0
  · exact ⟨0, fun n _ ↦ by simp [h0, hδ]⟩
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ hp) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpow : (2 ^ N : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
    rw [one_div, inv_pow, lt_div_iff₀ hp] at hN
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 ^ n : ℝ))]
    have hmul := mul_lt_mul_of_pos_right hN (by positivity : (0 : ℝ) < (2 ^ N : ℝ))
    have hc : (2 ^ N : ℝ)⁻¹ * x * (2 ^ N : ℝ) = x := by field_simp
    nlinarith

private lemma integral_range_sum {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → Ω → E) (m : ℕ) (hf : ∀ k < m, Integrable (f k) μ) :
    ∫ ω, ∑ k ∈ Finset.range m, f k ω ∂μ = ∑ k ∈ Finset.range m, ∫ ω, f k ω ∂μ := by
  suffices h : Integrable (fun ω ↦ ∑ k ∈ Finset.range m, f k ω) μ ∧
      ∫ ω, ∑ k ∈ Finset.range m, f k ω ∂μ = ∑ k ∈ Finset.range m, ∫ ω, f k ω ∂μ from h.2
  induction m with
  | zero => exact ⟨by simp, by simp⟩
  | succ m ih =>
    have ihm := ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
    have hfm := hf m (Nat.lt_succ_self m)
    refine ⟨(ihm.1.add hfm).congr (.of_forall fun ω ↦ by simp [Finset.sum_range_succ]), ?_⟩
    simp_rw [Finset.sum_range_succ]; rw [integral_add ihm.1 hfm, ihm.2]

private lemma sum_dyadic_straddle_le {T : ℝ} {s t τ : Set.Icc (0 : ℝ) T} (hst : s ≤ t)
    {n : ℕ} {f : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hnon : ∀ k < 2 ^ n, (dyadicGridPt s t hst n (k + 1) ≤ τ ∨ τ ≤ dyadicGridPt s t hst n k) →
      f k ≤ a)
    (hstr : ∀ k < 2 ^ n, dyadicGridPt s t hst n k < τ → τ < dyadicGridPt s t hst n (k + 1) →
      f k ≤ b) :
    ∑ k ∈ Finset.range (2 ^ n), f k ≤ (2 ^ n : ℝ) * a + b := by
  classical
  let S_str := (Finset.range (2 ^ n)).filter fun k ↦
    dyadicGridPt s t hst n k < τ ∧ τ < dyadicGridPt s t hst n (k + 1)
  have hcard : S_str.card ≤ 1 := Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ by
    have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2
    by_contra hne; rcases lt_or_gt_of_ne hne with h12 | h21
    · exact not_lt_of_ge (dyadicGridPt_mono s t hst n (Nat.succ_le_of_lt h12)) (lt_trans h2.1 h1.2)
    · exact not_lt_of_ge (dyadicGridPt_mono s t hst n (Nat.succ_le_of_lt h21)) (lt_trans h1.1 h2.2)
  have hle : ∑ k ∈ Finset.range (2 ^ n), f k ≤
      ∑ k ∈ Finset.range (2 ^ n), (a + if k ∈ S_str then b else 0) :=
    Finset.sum_le_sum fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      by_cases hmem : k ∈ S_str
      · have hs := (Finset.mem_filter.mp hmem).2
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem)]; linarith [hstr k hk' hs.1 hs.2]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hmem h), add_zero]
        refine hnon k hk' ?_; by_contra hboth; push Not at hboth
        exact hmem (Finset.mem_filter.mpr ⟨hk, hboth.2, hboth.1⟩)
  have hsum_str : (∑ k ∈ Finset.range (2 ^ n), if k ∈ S_str then b else 0) ≤ b := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
      Finset.sum_const, nsmul_eq_mul]
    have : (S_str.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    nlinarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] at hle
  linarith

end Preliminaries

/-! ### Part 2: Countable-Supremum Adapted Gauge and Stopped Riemann Sums -/

section GaugeAndRiemann

private noncomputable def ouGauge {N : Type*} [AddCommGroup N] [Module ℝ N] [TopologicalSpace N]
    {T : ℝ} (A : N →L[ℝ] N) (S : ℝ → N →L[ℝ] N) (x : N)
    (q : ℕ → Set.Icc (0 : ℝ) T) (u : Set.Icc (0 : ℝ) T)
    (Y : SkorokhodIcc T (StrongDual ℝ N)) : ℝ :=
  (⨆ (i : ℕ) (j : ℕ), ENNReal.ofReal
    (max |Y (min (q i) u) (S (q j : ℝ) x)| |Y (min (q i) u) (S (q j : ℝ) (A x))|)).toReal

private lemma stronglyMeasurable_ouGauge {N : Type*} [AddCommGroup N] [Module ℝ N]
    [TopologicalSpace N] {T : ℝ} (A : N →L[ℝ] N) (S : ℝ → N →L[ℝ] N) (x : N)
    (q : ℕ → Set.Icc (0 : ℝ) T)
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (StrongDual ℝ N)))}
    (hℱ_eval : ∀ (u v : Set.Icc (0 : ℝ) T), u ≤ v → ∀ z : N,
      StronglyMeasurable[ℱ v] (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y u z))
    (u : Set.Icc (0 : ℝ) T) :
    StronglyMeasurable[ℱ u] (ouGauge A S x q u) :=
  (ENNReal.measurable_toReal.comp (Measurable.iSup fun i ↦ Measurable.iSup fun j ↦
    ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp
        (hℱ_eval (min (q i) u) u (min_le_right _ _) (S (q j : ℝ) x)).measurable).max
      (continuous_abs.measurable.comp (hℱ_eval (min (q i) u) u (min_le_right _ _)
        (S (q j : ℝ) (A x))).measurable)))).stronglyMeasurable

private lemma ouGauge_le_of_forall {N : Type*} [AddCommGroup N] [Module ℝ N] [TopologicalSpace N]
    {T : ℝ} (A : N →L[ℝ] N) (S : ℝ → N →L[ℝ] N) (x : N) (q : ℕ → Set.Icc (0 : ℝ) T)
    {u : Set.Icc (0 : ℝ) T} {Y : SkorokhodIcc T (StrongDual ℝ N)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ r : Set.Icc (0 : ℝ) T, r ≤ u → ∀ w : Set.Icc (0 : ℝ) T,
      max |Y r (S (w : ℝ) x)| |Y r (S (w : ℝ) (A x))| ≤ C) :
    ouGauge A S x q u Y ≤ C :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_le fun i ↦ iSup_le fun j ↦
    ENNReal.ofReal_le_ofReal (h (min (q i) u) (min_le_right _ _) (q j)))).trans_eq
    (ENNReal.toReal_ofReal hC)

private lemma max_eval_le_ouGauge {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [IsFrechetSpace ℝ N] {T : ℝ} (A : N →L[ℝ] N) {S : ℝ → N →L[ℝ] N}
    (hScont : ∀ z : N, ContinuousOn (fun t : ℝ ↦ S t z) (Set.Ici 0))
    {q : ℕ → Set.Icc (0 : ℝ) T} (hq : DenseRange q)
    {Y : SkorokhodIcc T (StrongDual ℝ N)} (hY : Continuous ⇑Y)
    (x : N) {r u w : Set.Icc (0 : ℝ) T} (hru : r ≤ u) :
    max |Y r (S (w : ℝ) x)| |Y r (S (w : ℝ) (A x))| ≤ ouGauge A S x q u Y := by
  let g : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → ℝ :=
    fun p ↦ max |Y p.1 (S (p.2 : ℝ) x)| |Y p.1 (S (p.2 : ℝ) (A x))|
  have hg_cont : Continuous g :=
    (continuous_abs.comp (continuous_eval_semigroup_prod hScont hY x)).max
      (continuous_abs.comp (continuous_eval_semigroup_prod hScont hY (A x)))
  have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
  have hsup_ne_top : (⨆ (i : ℕ) (j : ℕ), ENNReal.ofReal (g (min (q i) u, q j))) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := max M 0))
      (iSup_le fun i ↦ iSup_le fun j ↦ ENNReal.ofReal_le_ofReal (by
        have h1 := hM (min (q i) u, q j) (Set.mem_univ _)
        rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))] at h1
        exact le_trans h1 (le_max_left M 0)))
  obtain ⟨a_seq, ha_mem, ha⟩ := mem_closure_iff_seq_limit.mp (hq r)
  obtain ⟨b_seq, hb_mem, hb⟩ := mem_closure_iff_seq_limit.mp (hq w)
  have hmin_t : Tendsto (fun m ↦ min (a_seq m) u) atTop (𝓝 r) := by
    simpa only [min_eq_left hru] using ha.min (tendsto_const_nhds (x := u))
  refine le_of_tendsto ((hg_cont.continuousAt.tendsto).comp (hmin_t.prodMk_nhds hb))
    (.of_forall fun m ↦ ?_)
  change g (min (a_seq m) u, b_seq m) ≤ ouGauge A S x q u Y
  obtain ⟨i, hi⟩ := ha_mem m; obtain ⟨j, hj⟩ := hb_mem m; rw [← hi, ← hj]
  exact (ENNReal.toReal_ofReal (le_trans (abs_nonneg _) (le_max_left _ _))).symm.trans_le
    (ENNReal.toReal_mono hsup_ne_top (le_iSup_of_le i (le_iSup_of_le j le_rfl)))

private lemma monotone_ouGauge {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [IsFrechetSpace ℝ N] {T : ℝ} (A : N →L[ℝ] N) {S : ℝ → N →L[ℝ] N}
    (hScont : ∀ z : N, ContinuousOn (fun t : ℝ ↦ S t z) (Set.Ici 0))
    {q : ℕ → Set.Icc (0 : ℝ) T} (hq : DenseRange q)
    {Y : SkorokhodIcc T (StrongDual ℝ N)} (hY : Continuous ⇑Y) (x : N) :
    Monotone (fun u : Set.Icc (0 : ℝ) T ↦ ouGauge A S x q u Y) := fun _ _ hu ↦
  ouGauge_le_of_forall A S x q ENNReal.toReal_nonneg fun _ hru₁ _ ↦
    max_eval_le_ouGauge A hScont hq hY x (le_trans hru₁ hu)

private lemma continuous_ouGauge {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [IsFrechetSpace ℝ N] {T : ℝ} (A : N →L[ℝ] N) {S : ℝ → N →L[ℝ] N}
    (hScont : ∀ z : N, ContinuousOn (fun t : ℝ ↦ S t z) (Set.Ici 0))
    {q : ℕ → Set.Icc (0 : ℝ) T} (hq : DenseRange q)
    {Y : SkorokhodIcc T (StrongDual ℝ N)} (hY : Continuous ⇑Y) (x : N) :
    Continuous (fun u : Set.Icc (0 : ℝ) T ↦ ouGauge A S x q u Y) := by
  let g : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → ℝ :=
    fun p ↦ max |Y p.1 (S (p.2 : ℝ) x)| |Y p.1 (S (p.2 : ℝ) (A x))|
  have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hg_unif := CompactSpace.uniformContinuous_of_continuous
    ((continuous_abs.comp (continuous_eval_semigroup_prod hScont hY x)).max
      (continuous_abs.comp (continuous_eval_semigroup_prod hScont hY (A x))))
  have hmono := monotone_ouGauge A hScont hq hY x
  rw [Metric.continuous_iff]; intro u₀ ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp hg_unif (ε / 2) (half_pos hε)
  refine ⟨δ, hδpos, fun u hu ↦ ?_⟩; rw [Real.dist_eq]
  have hstep : ∀ a b : Set.Icc (0 : ℝ) T, a ≤ b → dist a b < δ →
      ouGauge A S x q b Y ≤ ouGauge A S x q a Y + ε / 2 := fun a b hab hdist ↦
    ouGauge_le_of_forall A S x q (add_nonneg ENNReal.toReal_nonneg (half_pos hε).le)
      fun r hrb w ↦ by
        have hr_dist : dist (r, w) (min r a, w) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          by_cases hra : r ≤ a
          · rw [min_eq_left hra, dist_self]; exact hδpos
          · push Not at hra
            rw [min_eq_right hra.le, Subtype.dist_eq, Real.dist_eq,
              abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hra))]
            rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab))] at hdist
            linarith [show (r : ℝ) ≤ (b : ℝ) from hrb]
        have hg_diff : |g (r, w) - g (min r a, w)| < ε / 2 := by
          simpa [Real.dist_eq] using hδ hr_dist
        linarith [(abs_sub_le_iff.mp hg_diff.le).1,
          max_eval_le_ouGauge A hScont hq hY x (min_le_right r a) (w := w)]
  rcases le_total u u₀ with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr (hmono hle)), neg_sub]; linarith [hstep u u₀ hle hu]
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hle))]; rw [dist_comm] at hu
    linarith [hstep u₀ u hle hu]

private lemma tendsto_riemannSum_stopped {T : ℝ} {s t a : Set.Icc (0 : ℝ) T}
    (hst : s ≤ t) (hsa : s ≤ a) (hat : a ≤ t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (s : ℝ) (t : ℝ))) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (2 ^ n),
      f (dyadicGridPt s t hst n (j + 1) : ℝ) *
        (((dyadicGridPt s t hst n (j + 1) ⊓ a : Set.Icc (0 : ℝ) T) : ℝ) -
         ((dyadicGridPt s t hst n j ⊓ a : Set.Icc (0 : ℝ) T) : ℝ)))
      atTop (𝓝 (∫ r in (s : ℝ)..(a : ℝ), f r)) := by
  have hf_unif := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.tendsto_nhds]; intro ε hε
  set ε' : ℝ := ε / ((t : ℝ) - (s : ℝ) + 1)
  have hε'_pos : 0 < ε' := div_pos hε (by linarith [show (s : ℝ) ≤ (t : ℝ) from hst])
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hf_unif ε' hε'_pos
  obtain ⟨N, hN⟩ := exists_div_two_pow_lt_of_nonneg (sub_nonneg.mpr hst) hδpos
  rw [Filter.eventually_atTop]; refine ⟨N, fun n hn ↦ ?_⟩
  let u : ℕ → ℝ := fun j ↦ ((dyadicGridPt s t hst n j ⊓ a : Set.Icc (0 : ℝ) T) : ℝ)
  have hu_mem : ∀ j, u j ∈ Set.Icc (s : ℝ) (t : ℝ) := fun j ↦
    ⟨le_inf (dyadicGridPt_ge_left s t hst n j) hsa,
      le_trans inf_le_left (dyadicGridPt_le_right s t hst n j)⟩
  have hu_mono : ∀ j, u j ≤ u (j + 1) := fun j ↦
    inf_le_inf_right a (dyadicGridPt_mono s t hst n (Nat.le_succ j))
  have hu0 : u 0 = (s : ℝ) := by simp only [u, dyadicGridPt_zero, inf_eq_left.mpr hsa]
  have hu2 : u (2 ^ n) = (a : ℝ) := by simp only [u, dyadicGridPt_two_pow, inf_eq_right.mpr hat]
  have hint_sum : ∑ j ∈ Finset.range (2 ^ n), ∫ r in u j..u (j + 1), f r =
      ∫ r in (s : ℝ)..(a : ℝ), f r := by
    rw [← hu0, ← hu2]; exact intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦
      (hf.mono (Set.uIcc_subset_Icc (hu_mem j) (hu_mem (j + 1)))).intervalIntegrable
  rw [Real.dist_eq, ← hint_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range (2 ^ n),
      |f (dyadicGridPt s t hst n (j + 1) : ℝ) * (u (j + 1) - u j) -
        ∫ r in u j..u (j + 1), f r| ≤ ε' * (u (j + 1) - u j) := fun j hj ↦ by
    have hjlt := Finset.mem_range.mp hj
    rw [show f (dyadicGridPt s t hst n (j + 1) : ℝ) * (u (j + 1) - u j) =
        ∫ _ in u j..u (j + 1), f (dyadicGridPt s t hst n (j + 1) : ℝ) by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm],
      ← intervalIntegral.integral_sub intervalIntegrable_const
        ((hf.mono (Set.uIcc_subset_Icc (hu_mem j) (hu_mem (j + 1)))).intervalIntegrable)]
    by_cases heq : u j = u (j + 1)
    · simp [heq]
    · have hlt_u : u j < u (j + 1) := lt_of_le_of_ne (hu_mono j) heq
      have huj_eq : u j = (dyadicGridPt s t hst n j : ℝ) := by
        change min (dyadicGridPt s t hst n j : ℝ) (a : ℝ) = (dyadicGridPt s t hst n j : ℝ)
        rcases le_or_gt (dyadicGridPt s t hst n j : ℝ) (a : ℝ) with h1 | h1
        · exact min_eq_left h1
        · have h1' : u j = (a : ℝ) := min_eq_right h1.le
          have h2' : u (j + 1) = (a : ℝ) :=
            min_eq_right (le_trans h1.le (dyadicGridPt_mono s t hst n (Nat.le_succ j)))
          linarith
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hu_mono j))] using
        intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun r ↦ f (dyadicGridPt s t hst n (j + 1) : ℝ) - f r)
          (a := u j) (b := u (j + 1)) (C := ε') fun r hr ↦ by
          rw [Set.uIoc_of_le (hu_mono j)] at hr
          have hr_dist : dist (dyadicGridPt s t hst n (j + 1) : ℝ) r < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
              (le_trans hr.2 (inf_le_left : u (j + 1) ≤ (dyadicGridPt s t hst n (j + 1) : ℝ))))]
            linarith [hr.1, huj_eq, dyadicGridPt_sub_eq s t hst hjlt, hN n hn]
          simpa [Real.norm_eq_abs, Real.dist_eq] using
            (hδ _ ⟨dyadicGridPt_ge_left s t hst n (j + 1), dyadicGridPt_le_right s t hst n (j + 1)⟩
              _ ⟨le_trans (hu_mem j).1 hr.1.le, le_trans hr.2 (hu_mem (j + 1)).2⟩ hr_dist).le
  calc |∑ j ∈ Finset.range (2 ^ n), _|
      ≤ ∑ j ∈ Finset.range (2 ^ n), ε' * (u (j + 1) - u j) :=
        le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm)
    _ = ε' * ((a : ℝ) - (s : ℝ)) := by rw [← Finset.mul_sum, Finset.sum_range_sub, hu0, hu2]
    _ ≤ ε' * ((t : ℝ) - (s : ℝ)) := mul_le_mul_of_nonneg_left
        (sub_le_sub_right (show (a : ℝ) ≤ (t : ℝ) from hat) _) hε'_pos.le
    _ < ε := by
        dsimp only [ε']
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [show (s : ℝ) ≤ (t : ℝ) from hst])]
        nlinarith [show (s : ℝ) ≤ (t : ℝ) from hst]

end GaugeAndRiemann

/-! ### Part 3: Conditional Characteristic Function Formula -/

section ConditionalCharFun

variable {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N] [IsFrechetSpace ℝ N]

private noncomputable def ouMart {T : ℝ} (hT : 0 < T) (A : N →L[ℝ] N) (z : N)
    (u : Set.Icc (0 : ℝ) T) (Y : SkorokhodIcc T (StrongDual ℝ N)) : ℝ :=
  Y u z - Y ⟨0, le_rfl, hT.le⟩ z -
    ∫ r in (0 : ℝ)..(u : ℝ), Set.IccExtend hT.le (fun w ↦ Y w (A z)) r

private lemma aestronglyMeasurable_stopped_eval_semigroup {T : ℝ} (hT : 0 < T)
    {S : ℝ → N →L[ℝ] N} (hScont : ∀ z : N, ContinuousOn (fun t : ℝ ↦ S t z) (Set.Ici 0))
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (StrongDual ℝ N)))}
    (hℱ_eval : ∀ (u v : Set.Icc (0 : ℝ) T), u ≤ v → ∀ z : N,
      StronglyMeasurable[ℱ v] (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y u z))
    {ν : MeasureTheory.ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))}
    (hY_ae_cont : ∀ᵐ (Y : SkorokhodIcc T (StrongDual ℝ N)) ∂ν.toMeasure, Continuous ⇑Y)
    (x : N) {s t : Set.Icc (0 : ℝ) T} (hst : s ≤ t)
    {H : Set.Icc (0 : ℝ) T → SkorokhodIcc T (StrongDual ℝ N) → ℝ}
    (hH_sm : ∀ u, StronglyMeasurable[ℱ u] (H u)) (R : ℝ) (n k : ℕ) :
    AEStronglyMeasurable (fun Y ↦
      Y (dyadicGridPt s t hst n k ⊓ dyadicHittingTime s t hst H R Y)
        (S ((t : ℝ) - ((dyadicGridPt s t hst n k ⊓ dyadicHittingTime s t hst H R Y :
          Set.Icc (0 : ℝ) T) : ℝ)) x)) ν.toMeasure := by
  let X1 : Set.Icc (0 : ℝ) T → SkorokhodIcc T (StrongDual ℝ N) → ℝ :=
    fun u Y ↦ Y u (S (max ((t : ℝ) - (u : ℝ)) 0) x)
  have hX1_cont : ∀ᵐ (Y : SkorokhodIcc T (StrongDual ℝ N)) ∂ν.toMeasure,
      Continuous (fun u ↦ X1 u Y) := by
    filter_upwards [hY_ae_cont] with Y hY
    have hsub_mem : ∀ u : Set.Icc (0 : ℝ) T, max ((t : ℝ) - (u : ℝ)) 0 ∈ Set.Icc (0 : ℝ) T :=
      fun u ↦ ⟨le_max_right _ _, max_le (by linarith [t.2.2, u.2.1]) hT.le⟩
    exact (continuous_eval_semigroup_prod hScont hY x).comp (continuous_id.prodMk
      (Continuous.subtype_mk ((continuous_const.sub continuous_subtype_val).max continuous_const)
        hsub_mem))
  refine (aestronglyMeasurable_stopped_dyadicHittingTime
    (fun u ↦ hℱ_eval u u le_rfl _) hX1_cont s t hst hH_sm R n k).congr (.of_forall fun Y ↦ ?_)
  have hle : ((dyadicGridPt s t hst n k ⊓ dyadicHittingTime s t hst H R Y :
      Set.Icc (0 : ℝ) T) : ℝ) ≤ (t : ℝ) :=
    le_trans inf_le_left (dyadicGridPt_le_right s t hst n k)
  dsimp only [X1]; rw [max_eq_left (sub_nonneg.mpr hle)]

omit [IsFrechetSpace ℝ N] in
private lemma integral_bilin_le_const {T : ℝ} {S : ℝ → N →L[ℝ] N} {B : N →L[ℝ] N →L[ℝ] ℝ}
    (hB_nn : ∀ z : N, 0 ≤ B z z) (x : N) {s t a : Set.Icc (0 : ℝ) T}
    (hsa : s ≤ a) (hat : a ≤ t) {MB : ℝ} (hMB_nn : 0 ≤ MB)
    (hB_le : ∀ r ∈ Set.Icc (s : ℝ) (t : ℝ), B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x) ≤ MB) :
    ∫ r in (s : ℝ)..(a : ℝ), B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x) ≤
      MB * ((t : ℝ) - (s : ℝ)) := by
  have hsa' : (s : ℝ) ≤ (a : ℝ) := hsa
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r ↦ B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x))
    (a := (s : ℝ)) (b := (a : ℝ)) (C := MB) fun r hr ↦ by
    rw [Set.uIoc_of_le hsa'] at hr; rw [Real.norm_eq_abs, abs_of_nonneg (hB_nn _)]
    exact hB_le r ⟨hr.1.le, le_trans hr.2 hat⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsa')] at h1
  exact le_trans (le_abs_self _) (le_trans h1
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (show (a : ℝ) ≤ (t : ℝ) from hat) _) hMB_nn))

section OUError

variable {T : ℝ} (hT : 0 < T) {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N}
  (hSadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t))
  (hScont : ∀ z : N, ContinuousOn (fun t : ℝ ↦ S t z) (Set.Ici 0))
  (hScomm : ∀ (z : N) (r : ℝ), 0 ≤ r → S r (A z) = A (S r z))
  (hSduhamel : ∀ (z : N) (φ : StrongDual ℝ N) (r : ℝ), 0 ≤ r →
    φ (S r z) - φ z = ∫ r' in (0 : ℝ)..r, φ (S r' (A z)))

include hSadd hScont hScomm hSduhamel

omit hScont hScomm in
private lemma ouErr_formula {Y : SkorokhodIcc T (StrongDual ℝ N)} (hY : Continuous ⇑Y)
    (x : N) {s t : Set.Icc (0 : ℝ) T} (hst : s ≤ t) {n k : ℕ} (hk : k < 2 ^ n)
    {u : Set.Icc (0 : ℝ) T} :
    let tk := dyadicGridPt s t hst n k; let tk1 := dyadicGridPt s t hst n (k + 1)
    let xk1 := S ((t : ℝ) - (tk1 : ℝ)) x
    (Y u (S ((t : ℝ) - (u : ℝ)) x) - Y tk (S ((t : ℝ) - (tk : ℝ)) x)) -
      (ouMart hT A xk1 u Y - ouMart hT A xk1 tk Y) =
      Y u (S ((t : ℝ) - (u : ℝ)) x - xk1) +
        ((∫ r in (tk : ℝ)..(u : ℝ), Set.IccExtend hT.le (fun w ↦ Y w (A xk1)) r) -
         (∫ r in (0 : ℝ)..(((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ)), Y tk (S r (A xk1)))) := by
  intro tk tk1 xk1
  have : ContinuousSMul ℝ N := (PolynormableSpace.withSeminorms ℝ N).continuousSMul
  have hYA : Continuous (Set.IccExtend hT.le (fun w : Set.Icc (0 : ℝ) T ↦ Y w (A xk1))) :=
    ((SkorokhodIcc.strongDualEvalCLM (A xk1)).continuous.comp hY).comp continuous_projIcc
  have hint_sub := intervalIntegral.integral_add_adjacent_intervals
    (hYA.intervalIntegrable (μ := volume) 0 (tk : ℝ))
    (hYA.intervalIntegrable (μ := volume) (tk : ℝ) (u : ℝ))
  set h := ((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ)
  have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hst) (by positivity)
  have ht1_nn : 0 ≤ (t : ℝ) - (tk1 : ℝ) := sub_nonneg.mpr (dyadicGridPt_le_right s t hst n (k + 1))
  have hxk_eq : S ((t : ℝ) - (tk : ℝ)) x = S h xk1 := by
    dsimp only [xk1]
    rw [show (t : ℝ) - (tk : ℝ) = h + ((t : ℝ) - (tk1 : ℝ)) by
      linarith [dyadicGridPt_sub_eq s t hst hk],
      hSadd h ((t : ℝ) - (tk1 : ℝ)) hh_nn ht1_nn, ContinuousLinearMap.comp_apply]
  have hduh : Y tk (S ((t : ℝ) - (tk : ℝ)) x) - Y tk xk1 =
    ∫ r in (0 : ℝ)..h, Y tk (S r (A xk1)) := by
    rw [hxk_eq]; exact hSduhamel xk1 (Y tk) h hh_nn
  dsimp only [ouMart]; rw [map_sub]; linarith

omit hSduhamel in
private lemma abs_integral_drift_le {q : ℕ → Set.Icc (0 : ℝ) T} (hq : DenseRange q)
    {Y : SkorokhodIcc T (StrongDual ℝ N)} (hY : Continuous ⇑Y)
    (x : N) {s t : Set.Icc (0 : ℝ) T} (hst : s ≤ t) {R : ℝ} {n k : ℕ} (hk : k < 2 ^ n)
    {u : Set.Icc (0 : ℝ) T} (hHlt : ouGauge A S x q (dyadicGridPt s t hst n k) Y < R)
    (hku : dyadicGridPt s t hst n k ≤ u) (hu1 : u ≤ dyadicGridPt s t hst n (k + 1))
    (hu_tau : u ≤ dyadicHittingTime s t hst (ouGauge A S x q) R Y) :
    let tk := dyadicGridPt s t hst n k; let tk1 := dyadicGridPt s t hst n (k + 1)
    let xk1 := S ((t : ℝ) - (tk1 : ℝ)) x; let h := ((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ)
    |(∫ r in (tk : ℝ)..(u : ℝ), Set.IccExtend hT.le (fun w ↦ Y w (A xk1)) r) -
     (∫ r in (0 : ℝ)..h, Y tk (S r (A xk1)))| ≤ 2 * R * h := by
  intro tk tk1 xk1 h
  have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hst) (by positivity)
  have htk_diff : (tk1 : ℝ) - (tk : ℝ) = h := dyadicGridPt_sub_eq s t hst hk
  have ht1_nn : 0 ≤ (t : ℝ) - (tk1 : ℝ) := sub_nonneg.mpr (dyadicGridPt_le_right s t hst n (k + 1))
  have hH_u : ouGauge A S x q u Y ≤ R :=
    le_of_le_dyadicHittingTime s t hst (ouGauge A S x q) R (continuous_ouGauge A hScont hq hY x)
      (le_trans (monotone_ouGauge A hScont hq hY x (dyadicGridPt_ge_left s t hst n k)) hHlt.le)
      (le_trans (dyadicGridPt_ge_left s t hst n k) hku) hu_tau
  have hAxk1 : A xk1 = S ((t : ℝ) - (tk1 : ℝ)) (A x) :=
    (hScomm x ((t : ℝ) - (tk1 : ℝ)) ht1_nn).symm
  have hku' : (tk : ℝ) ≤ (u : ℝ) := hku
  have h1 : |∫ r in (tk : ℝ)..(u : ℝ), Set.IccExtend hT.le (fun w ↦ Y w (A xk1)) r| ≤ R * h := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun r ↦ Set.IccExtend hT.le (fun w ↦ Y w (A xk1)) r)
      (a := (tk : ℝ)) (b := (u : ℝ)) (C := R) fun r hr ↦ by
      rw [Set.uIoc_of_le hku'] at hr
      have hr_mem : r ∈ Set.Icc (0 : ℝ) T := ⟨le_trans tk.2.1 hr.1.le, le_trans hr.2 u.2.2⟩
      rw [Set.IccExtend_of_mem (h := hT.le) _ hr_mem, Real.norm_eq_abs, hAxk1]
      exact le_trans (le_max_right _ _) (le_trans (max_eval_le_ouGauge A hScont hq hY x
        (r := ⟨r, hr_mem⟩) (u := u) (w := ⟨(t : ℝ) - (tk1 : ℝ), ht1_nn,
          by linarith [t.2.2, tk1.2.1]⟩) hr.2) hH_u)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hku')] at hbd
    exact le_trans hbd (mul_le_mul_of_nonneg_left (by linarith [show (u : ℝ) ≤ (tk1 : ℝ) from hu1])
      (le_trans ENNReal.toReal_nonneg hHlt.le))
  have h2 : |∫ r in (0 : ℝ)..h, Y tk (S r (A xk1))| ≤ R * h := by
    simpa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hh_nn] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun r ↦ Y tk (S r (A xk1))) (a := (0 : ℝ)) (b := h) (C := R) fun r hr ↦ by
        rw [Set.uIoc_of_le hh_nn] at hr
        have hcomp : S r (A xk1) = S (r + ((t : ℝ) - (tk1 : ℝ))) (A x) := by
          rw [hAxk1, hSadd r ((t : ℝ) - (tk1 : ℝ)) hr.1.le ht1_nn, ContinuousLinearMap.comp_apply]
        rw [Real.norm_eq_abs, hcomp]
        exact le_trans (le_max_right _ _) (le_trans (max_eval_le_ouGauge A hScont hq hY x
          (r := tk) (u := tk) (w := ⟨r + ((t : ℝ) - (tk1 : ℝ)), add_nonneg hr.1.le ht1_nn,
            by linarith [hr.2, htk_diff, t.2.2, tk.2.1]⟩) le_rfl) hHlt.le)
  linarith [abs_sub (∫ r in (tk : ℝ)..(u : ℝ), Set.IccExtend hT.le (fun w ↦ Y w (A xk1)) r)
    (∫ r in (0 : ℝ)..h, Y tk (S r (A xk1)))]

private lemma ouErr_small_of_ge {Y : SkorokhodIcc T (StrongDual ℝ N)} (hY : Continuous ⇑Y)
    (x : N) {s t : Set.Icc (0 : ℝ) T} (hst : s ≤ t) {ε δ : ℝ}
    (hmodA : ∀ p₁ p₂ : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T, dist p₁ p₂ < δ →
      |Y p₁.1 (S (p₁.2 : ℝ) (A x)) - Y p₂.1 (S (p₂.2 : ℝ) (A x))| < ε)
    {n k : ℕ} (hk : k < 2 ^ n) (hh_lt : ((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ) < δ) :
    let tk := dyadicGridPt s t hst n k; let tk1 := dyadicGridPt s t hst n (k + 1)
    let xk1 := S ((t : ℝ) - (tk1 : ℝ)) x
    |(Y tk1 (S ((t : ℝ) - (tk1 : ℝ)) x) - Y tk (S ((t : ℝ) - (tk : ℝ)) x)) -
      (ouMart hT A xk1 tk1 Y - ouMart hT A xk1 tk Y)| ≤
        ε * (((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ)) := by
  intro tk tk1 xk1; set h := ((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ)
  have : ContinuousSMul ℝ N := (PolynormableSpace.withSeminorms ℝ N).continuousSMul
  rw [ouErr_formula hT hSadd hSduhamel hY x hst hk (u := tk1), sub_self, map_zero, zero_add]
  have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hst) (by positivity)
  have htk_diff : (tk1 : ℝ) - (tk : ℝ) = h := dyadicGridPt_sub_eq s t hst hk
  have ht1_nn : 0 ≤ (t : ℝ) - (tk1 : ℝ) := sub_nonneg.mpr (dyadicGridPt_le_right s t hst n (k + 1))
  have hAxk1 : A xk1 = S ((t : ℝ) - (tk1 : ℝ)) (A x) :=
    (hScomm x ((t : ℝ) - (tk1 : ℝ)) ht1_nn).symm
  have hshift : ∫ r in (tk : ℝ)..(tk1 : ℝ), Set.IccExtend hT.le (fun w ↦ Y w (A xk1)) r =
      ∫ r in (0 : ℝ)..h, Set.IccExtend hT.le (fun w ↦ Y w (A xk1)) (r + (tk : ℝ)) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun z ↦ Set.IccExtend hT.le (fun w ↦ Y w (A xk1)) z) (tk : ℝ) (a := (0 : ℝ)) (b := h)
    rw [zero_add, show h + (tk : ℝ) = (tk1 : ℝ) by linarith [htk_diff]] at hcomp; exact hcomp.symm
  have hint1 : IntervalIntegrable
      (fun r ↦ Set.IccExtend hT.le (fun w ↦ Y w (A xk1)) (r + (tk : ℝ))) volume 0 h :=
    ((((SkorokhodIcc.strongDualEvalCLM (A xk1)).continuous.comp hY).comp
      continuous_projIcc).comp (continuous_id.add continuous_const)).intervalIntegrable 0 h
  have hint2 : IntervalIntegrable (fun r ↦ Y tk (S r (A xk1))) volume 0 h :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hh_nn]
      exact ((Y tk).continuous.comp_continuousOn (hScont (A xk1))).mono fun r hr ↦ hr.1)
  rw [hshift, ← intervalIntegral.integral_sub hint1 hint2]
  simpa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hh_nn] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun r ↦ Set.IccExtend hT.le (fun w ↦ Y w (A xk1)) (r + (tk : ℝ)) - Y tk (S r (A xk1)))
      (a := (0 : ℝ)) (b := h) (C := ε) fun r hr ↦ by
      rw [Set.uIoc_of_le hh_nn] at hr
      have hr_mem : r + (tk : ℝ) ∈ Set.Icc (0 : ℝ) T :=
        ⟨by linarith [hr.1, tk.2.1], by linarith [hr.2, htk_diff, tk1.2.2]⟩
      have hcomp : S r (A xk1) = S (r + ((t : ℝ) - (tk1 : ℝ))) (A x) := by
        rw [hAxk1, hSadd r ((t : ℝ) - (tk1 : ℝ)) hr.1.le ht1_nn, ContinuousLinearMap.comp_apply]
      rw [Set.IccExtend_of_mem (h := hT.le) _ hr_mem, Real.norm_eq_abs, hcomp, hAxk1]
      refine (hmodA
        (⟨r + (tk : ℝ), hr_mem⟩, ⟨(t : ℝ) - (tk1 : ℝ), ht1_nn, by linarith [t.2.2, tk1.2.1]⟩)
        (tk, ⟨r + ((t : ℝ) - (tk1 : ℝ)), add_nonneg hr.1.le ht1_nn,
          by linarith [hr.2, htk_diff, t.2.2, tk.2.1]⟩) ?_).le
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Subtype.dist_eq, Real.dist_eq]; simpa [abs_of_pos hr.1] using lt_of_le_of_lt hr.2 hh_lt
      · rw [Subtype.dist_eq, Real.dist_eq,
          show ((t : ℝ) - (tk1 : ℝ)) - (r + ((t : ℝ) - (tk1 : ℝ))) = -r by ring,
          abs_neg, abs_of_pos hr.1]; exact lt_of_le_of_lt hr.2 hh_lt

private lemma ouErr_small_of_straddle {q : ℕ → Set.Icc (0 : ℝ) T} (hq : DenseRange q)
    {Y : SkorokhodIcc T (StrongDual ℝ N)} (hY : Continuous ⇑Y)
    (x : N) {s t : Set.Icc (0 : ℝ) T} (hst : s ≤ t) {R ε δ : ℝ}
    (hmodX : ∀ p₁ p₂ : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T, dist p₁ p₂ < δ →
      |Y p₁.1 (S (p₁.2 : ℝ) x) - Y p₂.1 (S (p₂.2 : ℝ) x)| < ε)
    {n k : ℕ} (hk : k < 2 ^ n) (hh_lt : ((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ) < δ)
    (hHlt : ouGauge A S x q (dyadicGridPt s t hst n k) Y < R)
    (hgt_tk : dyadicGridPt s t hst n k < dyadicHittingTime s t hst (ouGauge A S x q) R Y)
    (hlt_tk1 : dyadicHittingTime s t hst (ouGauge A S x q) R Y <
      dyadicGridPt s t hst n (k + 1)) :
    let tk := dyadicGridPt s t hst n k; let tk1 := dyadicGridPt s t hst n (k + 1)
    let τ := dyadicHittingTime s t hst (ouGauge A S x q) R Y
    let xk1 := S ((t : ℝ) - (tk1 : ℝ)) x
    |(Y τ (S ((t : ℝ) - (τ : ℝ)) x) - Y tk (S ((t : ℝ) - (tk : ℝ)) x)) -
      (ouMart hT A xk1 τ Y - ouMart hT A xk1 tk Y)| ≤
      ε + 2 * R * (((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ)) := by
  intro tk tk1 τ xk1
  rw [ouErr_formula hT hSadd hSduhamel hY x hst hk (u := τ)]
  have htk_diff := dyadicGridPt_sub_eq s t hst hk
  have h0 : |Y τ (S ((t : ℝ) - (τ : ℝ)) x - xk1)| ≤ ε := by
    rw [map_sub]
    refine (hmodX
      (τ, ⟨(t : ℝ) - (τ : ℝ), sub_nonneg.mpr (dyadicHittingTime_le_right s t hst _ R Y),
        by linarith [t.2.2, τ.2.1]⟩)
      (τ, ⟨(t : ℝ) - (tk1 : ℝ), sub_nonneg.mpr (dyadicGridPt_le_right s t hst n (k + 1)),
        by linarith [t.2.2, tk1.2.1]⟩) ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq,
      show ((t : ℝ) - (τ : ℝ)) - ((t : ℝ) - (tk1 : ℝ)) = (tk1 : ℝ) - (τ : ℝ) by ring,
      abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hlt_tk1))]
    linarith [show (tk : ℝ) < (τ : ℝ) from hgt_tk]
  exact le_trans (abs_add_le _ _) (add_le_add h0
    (abs_integral_drift_le hT hSadd hScont hScomm hq hY x hst hk hHlt hgt_tk.le hlt_tk1.le le_rfl))

private lemma stopped_setIntegral_eq_of_lt {B : N →L[ℝ] N →L[ℝ] ℝ} (hB_nn : ∀ z : N, 0 ≤ B z z)
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (StrongDual ℝ N)))}
    (hℱ_eval : ∀ (u v : Set.Icc (0 : ℝ) T), u ≤ v → ∀ z : N,
      StronglyMeasurable[ℱ v] (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y u z))
    {ν : MeasureTheory.ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))}
    (hY_ae_cont : ∀ᵐ (Y : SkorokhodIcc T (StrongDual ℝ N)) ∂ν.toMeasure, Continuous ⇑Y)
    (hmart : ∀ z : N, Martingale (ouMart hT A z) ℱ ν.toMeasure ∧
      Martingale (fun u Y ↦ ouMart hT A z u Y ^ 2 - (u : ℝ) * B z z) ℱ ν.toMeasure)
    {q : ℕ → Set.Icc (0 : ℝ) T} (hq : DenseRange q)
    (x : N) {s t : Set.Icc (0 : ℝ) T} (hlt : (s : ℝ) < (t : ℝ)) {MB : ℝ} (hMB_nn : 0 ≤ MB)
    (hfB_cont : ContinuousOn (fun r : ℝ ↦ B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x))
      (Set.Icc (s : ℝ) (t : ℝ)))
    (hB_le : ∀ r ∈ Set.Icc (s : ℝ) (t : ℝ), B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x) ≤ MB)
    (ξ R : ℝ) (hR : 0 < R)
    {A_set : Set (SkorokhodIcc T (StrongDual ℝ N))} (hA : MeasurableSet[ℱ s] A_set) :
    let H := ouGauge A S x q; let τ := dyadicHittingTime s t hlt.le H R
    let Zlim : SkorokhodIcc T (StrongDual ℝ N) → ℂ := fun Y ↦ Complex.exp
      (Complex.I * (ξ : ℂ) * (Y (τ Y) (S ((t : ℝ) - (τ Y : ℝ)) x) : ℂ) +
        ((ξ : ℂ) ^ 2 / 2) *
          Complex.ofReal (∫ r in (s : ℝ)..(τ Y : ℝ),
            B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x)))
    AEStronglyMeasurable Zlim ν.toMeasure ∧
    (∀ Y, ‖Zlim Y‖ ≤ Real.exp ((ξ ^ 2 / 2) * MB * ((t : ℝ) - (s : ℝ)))) ∧
    ∫ Y in A_set, Zlim Y ∂ν.toMeasure =
      ∫ Y in A_set, Complex.exp
        (Complex.I * (ξ : ℂ) * (Y s (S ((t : ℝ) - (s : ℝ)) x) : ℂ)) ∂ν.toMeasure := by
  classical
  intro H τ Zlim
  have hst : s ≤ t := hlt.le
  have hA_top : MeasurableSet A_set := ℱ.le s A_set hA
  have hH_sm : ∀ u, StronglyMeasurable[ℱ u] (H u) := stronglyMeasurable_ouGauge A S x q hℱ_eval
  let C_exp : ℝ := Real.exp ((ξ ^ 2 / 2) * MB * ((t : ℝ) - (s : ℝ)))
  have hC_exp_pos : 0 < C_exp := Real.exp_pos _
  let tk : ℕ → ℕ → Set.Icc (0 : ℝ) T := fun n k ↦ dyadicGridPt s t hst n k
  let uk : ℕ → ℕ → SkorokhodIcc T (StrongDual ℝ N) → Set.Icc (0 : ℝ) T := fun n k Y ↦ tk n k ⊓ τ Y
  let xk : ℕ → ℕ → N := fun n k ↦ S ((t : ℝ) - (tk n k : ℝ)) x
  let vk : ℕ → ℕ → SkorokhodIcc T (StrongDual ℝ N) → ℝ := fun n j Y ↦
    (ξ ^ 2 / 2) * B (xk n (j + 1)) (xk n (j + 1)) * ((uk n (j + 1) Y : ℝ) - (uk n j Y : ℝ))
  let Z : ℕ → ℕ → SkorokhodIcc T (StrongDual ℝ N) → ℂ := fun n k Y ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (Y (uk n k Y) (S ((t : ℝ) - (uk n k Y : ℝ)) x) : ℂ) +
      ∑ j ∈ Finset.range k, (vk n j Y : ℂ))
  let Zdet : ℕ → ℕ → SkorokhodIcc T (StrongDual ℝ N) → ℂ := fun n k Y ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (Y (tk n k) (xk n k) : ℂ) +
      ∑ j ∈ Finset.range k, (((ξ ^ 2 / 2) * B (xk n (j + 1)) (xk n (j + 1)) *
        (((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ)) : ℝ) : ℂ))
  let Ek : ℕ → ℕ → Set.Icc (0 : ℝ) T → SkorokhodIcc T (StrongDual ℝ N) → ℂ := fun n k u Y ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (ouMart hT A (xk n (k + 1)) u Y : ℂ) +
      ((ξ : ℂ) ^ 2 / 2) * ((u : ℝ) * B (xk n (k + 1)) (xk n (k + 1)) : ℂ))
  let Gk : ℕ → ℕ → SkorokhodIcc T (StrongDual ℝ N) → ℂ := fun n k ↦
    A_set.indicator fun Y ↦ if H (tk n k) Y < R then Zdet n k Y * (Ek n k (tk n k) Y)⁻¹ else 0
  have hZ_norm : ∀ n k Y, k ≤ 2 ^ n → ‖Z n k Y‖ ≤ C_exp := fun n k Y hk ↦ by
    have hcast : (∑ j ∈ Finset.range k, (vk n j Y : ℂ)) =
        ((∑ j ∈ Finset.range k, vk n j Y : ℝ) : ℂ) := by push_cast; rfl
    simp only [Z, hcast, norm_cexp_I_mul_add_real]; refine Real.exp_le_exp.mpr ?_
    calc ∑ j ∈ Finset.range k, vk n j Y
        ≤ ∑ j ∈ Finset.range k, (ξ ^ 2 / 2) * MB * ((uk n (j + 1) Y : ℝ) - (uk n j Y : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hB_le _ ⟨dyadicGridPt_ge_left s t hst n (j + 1),
              dyadicGridPt_le_right s t hst n (j + 1)⟩) (by positivity))
            (sub_nonneg.mpr (inf_le_inf_right (τ Y) (dyadicGridPt_mono s t hst n (Nat.le_succ j))))
      _ = (ξ ^ 2 / 2) * MB * ((uk n k Y : ℝ) - (uk n 0 Y : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun j ↦ (uk n j Y : ℝ)) k]
      _ ≤ (ξ ^ 2 / 2) * MB * ((t : ℝ) - (s : ℝ)) := by
          gcongr
          · exact le_trans inf_le_left (dyadicGridPt_le_right s t hst n k)
          · exact le_inf (dyadicGridPt_ge_left s t hst n 0)
              (dyadicHittingTime_ge_left s t hst H R Y)
  have hZdet_norm : ∀ n k Y, k ≤ 2 ^ n → ‖Zdet n k Y‖ ≤ C_exp := fun n k Y hk ↦ by
    have hcast : (∑ j ∈ Finset.range k, (((ξ ^ 2 / 2) * B (xk n (j + 1)) (xk n (j + 1)) *
          (((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ)) : ℝ) : ℂ)) =
        ((∑ j ∈ Finset.range k, (ξ ^ 2 / 2) * B (xk n (j + 1)) (xk n (j + 1)) *
          (((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    simp only [Zdet, hcast, norm_cexp_I_mul_add_real]; refine Real.exp_le_exp.mpr ?_
    calc ∑ j ∈ Finset.range k, (ξ ^ 2 / 2) * B (xk n (j + 1)) (xk n (j + 1)) *
          (((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ))
        ≤ ∑ _j ∈ Finset.range k, (ξ ^ 2 / 2) * MB * (((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hB_le _ ⟨dyadicGridPt_ge_left s t hst n (j + 1),
              dyadicGridPt_le_right s t hst n (j + 1)⟩) (by positivity))
            (div_nonneg (sub_nonneg.mpr hst) (by positivity))
      _ ≤ (2 ^ n : ℝ) * ((ξ ^ 2 / 2) * MB * (((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; gcongr; exact_mod_cast hk
      _ = (ξ ^ 2 / 2) * MB * ((t : ℝ) - (s : ℝ)) := by
          field_simp [(by positivity : (2 ^ n : ℝ) ≠ 0)]
  have hEk_norm : ∀ n k u Y,
      ‖Ek n k u Y‖ = Real.exp (ξ ^ 2 / 2 * ((u : ℝ) * B (xk n (k + 1)) (xk n (k + 1)))) :=
    fun n k u Y ↦ by
      have heq : ((ξ : ℂ) ^ 2 / 2) * ((u : ℝ) * B (xk n (k + 1)) (xk n (k + 1)) : ℂ) =
          (((ξ ^ 2 / 2 * ((u : ℝ) * B (xk n (k + 1)) (xk n (k + 1)))) : ℝ) : ℂ) := by
        push_cast; ring
      simpa only [Ek, heq] using norm_cexp_I_mul_add_real ξ (ouMart hT A (xk n (k + 1)) u Y)
        (ξ ^ 2 / 2 * ((u : ℝ) * B (xk n (k + 1)) (xk n (k + 1))))
  have huk_aem : ∀ n k, AEStronglyMeasurable (fun Y ↦ (uk n k Y : ℝ)) ν.toMeasure := fun n k ↦
    aestronglyMeasurable_stopped_dyadicHittingTime (X := fun u _ ↦ (u : ℝ))
      (fun _ ↦ stronglyMeasurable_const) (.of_forall fun _ ↦ continuous_subtype_val)
      s t hst hH_sm R n k
  have hZ_aem : ∀ n k, AEStronglyMeasurable (Z n k) ν.toMeasure := fun n k ↦ by
    refine Complex.continuous_exp.comp_aestronglyMeasurable
      ((aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (aestronglyMeasurable_stopped_eval_semigroup hT hScont hℱ_eval hY_ae_cont x hst hH_sm R n
          k))).add ?_)
    rw [show (fun Y ↦ ∑ j ∈ Finset.range k, (vk n j Y : ℂ)) =
        ∑ j ∈ Finset.range k, fun Y ↦ (vk n j Y : ℂ) by ext Y; simp]
    exact Finset.aestronglyMeasurable_sum (Finset.range k) fun j _ ↦
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.mul ((huk_aem n (j + 1)).sub (huk_aem n j)))
  have hZ_int : ∀ n k, k ≤ 2 ^ n → Integrable (Z n k) ν.toMeasure := fun n k hk ↦
    Integrable.of_bound (hZ_aem n k) C_exp (.of_forall fun Y ↦ hZ_norm n k Y hk)
  have hEk_mart : ∀ n k, Martingale (Ek n k) ℱ ν.toMeasure := fun n k ↦
    martingale_cexp_of_continuous_quadVar_linear (hB_nn _)
      (by filter_upwards [hY_ae_cont] with Y hY; exact continuous_martingale_path hT A hY _)
      (hmart (xk n (k + 1))).1 (hmart (xk n (k + 1))).2 ξ
  have hEk_cont : ∀ n k, ∀ᵐ (Y : SkorokhodIcc T (StrongDual ℝ N)) ∂ν.toMeasure,
      Continuous (fun u ↦ Ek n k u Y) := fun n k ↦ by
    filter_upwards [hY_ae_cont] with Y hY
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_martingale_path hT A hY (xk n (k + 1))))).add
      (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_subtype_val).mul
        continuous_const))).cexp
  have hGk_sm : ∀ n k, StronglyMeasurable[ℱ (tk n k)] (Gk n k) := fun n k ↦ by
    have hZdet_sm : StronglyMeasurable[ℱ (tk n k)] (Zdet n k) :=
      Complex.continuous_exp.comp_stronglyMeasurable
        ((stronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_stronglyMeasurable
          (hℱ_eval (tk n k) (tk n k) le_rfl (xk n k)))).add stronglyMeasurable_const)
    have hEk_inv_sm : StronglyMeasurable[ℱ (tk n k)] (fun Y ↦ (Ek n k (tk n k) Y)⁻¹) := by
      rw [show (fun Y ↦ (Ek n k (tk n k) Y)⁻¹) = fun Y ↦
          Complex.exp (-(Complex.I * (ξ : ℂ) * (ouMart hT A (xk n (k + 1)) (tk n k) Y : ℂ) +
            ((ξ : ℂ) ^ 2 / 2) * ((tk n k : ℝ) * B (xk n (k + 1)) (xk n (k + 1)) : ℂ))) by
        ext Y; rw [Complex.exp_neg]]
      exact Complex.continuous_exp.comp_stronglyMeasurable
        (((stronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_stronglyMeasurable
          ((hmart (xk n (k + 1))).1.1 (tk n k)))).add stronglyMeasurable_const).neg)
    have hite : StronglyMeasurable[ℱ (tk n k)]
        (fun Y ↦ if H (tk n k) Y < R then Zdet n k Y * (Ek n k (tk n k) Y)⁻¹ else 0) := by
      rw [show (fun Y ↦ if H (tk n k) Y < R then Zdet n k Y * (Ek n k (tk n k) Y)⁻¹ else 0) =
          Set.indicator {Y | H (tk n k) Y < R} (fun Y ↦ Zdet n k Y * (Ek n k (tk n k) Y)⁻¹) by
        ext Y; by_cases h : H (tk n k) Y < R <;> simp [h]]
      exact (hZdet_sm.mul hEk_inv_sm).indicator
        (measurableSet_lt (hH_sm (tk n k)).measurable measurable_const)
    exact hite.indicator (ℱ.mono (dyadicGridPt_ge_left s t hst n k) _ hA)
  have hGk_bdd : ∀ n k, k ≤ 2 ^ n → ∀ Y, ‖Gk n k Y‖ ≤ C_exp := fun n k hk Y ↦ by
    by_cases hYA : Y ∈ A_set
    · simp only [Gk, Set.indicator_of_mem hYA]
      split_ifs
      · rw [norm_mul, norm_inv, hEk_norm]
        exact (mul_le_mul (hZdet_norm n k Y hk) (inv_le_one_of_one_le₀ (Real.one_le_exp
          (mul_nonneg (by positivity) (mul_nonneg (tk n k).2.1 (hB_nn _))))) (by positivity)
          hC_exp_pos.le).trans_eq (mul_one _)
      · rw [norm_zero]; exact hC_exp_pos.le
    · simp only [Gk, Set.indicator_of_notMem hYA, norm_zero]; exact hC_exp_pos.le
  have hG_int_zero : ∀ n k, k < 2 ^ n →
      ∫ Y, Gk n k Y * (Ek n k (uk n (k + 1) Y) Y - Ek n k (uk n k Y) Y) ∂ν.toMeasure = 0 :=
    fun n k hk ↦ integral_stopped_martingale_sub_eq_zero (hEk_mart n k) (hEk_cont n k)
      (C := Real.exp (ξ ^ 2 / 2 * (T * B (xk n (k + 1)) (xk n (k + 1)))))
      (fun u Y ↦ by
        rw [hEk_norm]; exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u.2.2 (hB_nn _)) (by positivity)))
      hst hH_sm R (hGk_sm n k) ⟨C_exp, hGk_bdd n k hk.le⟩
  have hGE_int : ∀ n k, k < 2 ^ n →
      Integrable (fun Y ↦ Gk n k Y * (Ek n k (uk n (k + 1) Y) Y - Ek n k (uk n k Y) Y))
        ν.toMeasure := fun n k hk ↦ by
    have hEk_aem : ∀ j, AEStronglyMeasurable (fun Y ↦ Ek n k (uk n j Y) Y) ν.toMeasure := fun j ↦
      Complex.continuous_exp.comp_aestronglyMeasurable
        ((aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (aestronglyMeasurable_stopped_dyadicHittingTime (hmart (xk n (k + 1))).1.1
            (by filter_upwards [hY_ae_cont] with Y hY; exact continuous_martingale_path hT A hY _)
            s t hst hH_sm R n j))).add
          (aestronglyMeasurable_const.mul ((Complex.continuous_ofReal.comp_aestronglyMeasurable
            (huk_aem n j)).mul aestronglyMeasurable_const)))
    let CE := Real.exp (ξ ^ 2 / 2 * (T * B (xk n (k + 1)) (xk n (k + 1))))
    refine Integrable.of_bound (((hGk_sm n k).mono (ℱ.le _)).aestronglyMeasurable.mul
      ((hEk_aem (k + 1)).sub (hEk_aem k))) (C_exp * (2 * CE)) (.of_forall fun Y ↦ ?_)
    rw [norm_mul]
    refine mul_le_mul (hGk_bdd n k hk.le Y) ?_ (norm_nonneg _) hC_exp_pos.le
    have hb : ∀ u : Set.Icc (0 : ℝ) T, ‖Ek n k u Y‖ ≤ CE := fun u ↦ by
      rw [hEk_norm]; exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u.2.2 (hB_nn _)) (by positivity))
    linarith [norm_sub_le (Ek n k (uk n (k + 1) Y) Y) (Ek n k (uk n k Y) Y),
      hb (uk n (k + 1) Y), hb (uk n k Y)]
  have htk_lt_t : ∀ {n k}, k < 2 ^ n → tk n k < t := fun {n k} hk ↦ by
    change (tk n k : ℝ) < (t : ℝ); rw [dyadicGridPt_coe, min_eq_left hk.le]
    have : ((k : ℝ) / (2 ^ n : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast hk
    nlinarith
  have hstep_rem : ∀ (n k : ℕ) (hk : k < 2 ^ n) {Y : SkorokhodIcc T (StrongDual ℝ N)},
      Continuous ⇑Y →
      ‖A_set.indicator (fun Y ↦ Z n (k + 1) Y - Z n k Y) Y -
        Gk n k Y * (Ek n k (uk n (k + 1) Y) Y - Ek n k (uk n k Y) Y)‖ ≤
      if H (tk n k) Y < R then
        C_exp * ‖Complex.exp (Complex.I * (ξ : ℂ) *
          (((Y (uk n (k + 1) Y) (S ((t : ℝ) - (uk n (k + 1) Y : ℝ)) x) - Y (tk n k) (xk n k)) -
            (ouMart hT A (xk n (k + 1)) (uk n (k + 1) Y) Y -
              ouMart hT A (xk n (k + 1)) (tk n k) Y) : ℝ) : ℂ)) - 1‖
      else 0 := fun n k hk Y hY ↦ by
    have hlt_iff := lt_dyadicHittingTime_iff_lt_of_continuous_monotone s t hst H R
      (continuous_ouGauge A hScont hq hY x) (monotone_ouGauge A hScont hq hY x)
      (dyadicGridPt_ge_left s t hst n k) (htk_lt_t hk)
    by_cases hH : H (tk n k) Y < R
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hH)]
      have htk_lt_τ : tk n k < τ Y := hlt_iff.mpr hH
      have huk_eq : uk n k Y = tk n k := inf_eq_left.mpr htk_lt_τ.le
      have hZ_eq_det : Z n k Y = Zdet n k Y := by
        simp only [Z, Zdet, huk_eq, xk]
        refine congrArg Complex.exp (congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_))
        have hjlt := Finset.mem_range.mp hj
        have huj : uk n j Y = tk n j :=
          inf_eq_left.mpr (le_trans (dyadicGridPt_mono s t hst n hjlt.le) htk_lt_τ.le)
        have huj1 : uk n (j + 1) Y = tk n (j + 1) := inf_eq_left.mpr
          (le_trans (dyadicGridPt_mono s t hst n (Nat.succ_le_of_lt hjlt)) htk_lt_τ.le)
        simp only [vk, huj, huj1]; rw [dyadicGridPt_sub_eq s t hst (lt_trans hjlt hk)]
      by_cases hYA : Y ∈ A_set
      · simp only [Set.indicator_of_mem hYA, Gk, hH, ↓reduceIte, huk_eq]
        set Eratio : ℂ := Ek n k (uk n (k + 1) Y) Y * (Ek n k (tk n k) Y)⁻¹
        set err : ℝ := (Y (uk n (k + 1) Y) (S ((t : ℝ) - (uk n (k + 1) Y : ℝ)) x) -
            Y (tk n k) (xk n k)) - (ouMart hT A (xk n (k + 1)) (uk n (k + 1) Y) Y -
              ouMart hT A (xk n (k + 1)) (tk n k) Y)
        have hZk1_eq : Z n (k + 1) Y =
            Zdet n k Y * Eratio * Complex.exp (Complex.I * (ξ : ℂ) * (err : ℂ)) := by
          rw [← hZ_eq_det]; simp only [Z, Eratio, Ek, huk_eq, Finset.sum_range_succ,
            ← Complex.exp_neg, ← Complex.exp_add]
          congr 1; simp only [err, vk, huk_eq, xk]; push_cast; ring
        have halg : (Z n (k + 1) Y - Z n k Y) - Zdet n k Y * (Ek n k (tk n k) Y)⁻¹ *
              (Ek n k (uk n (k + 1) Y) Y - Ek n k (tk n k) Y) =
            (Zdet n k Y * Eratio) * (Complex.exp (Complex.I * (ξ : ℂ) * (err : ℂ)) - 1) := by
          rw [hZk1_eq, hZ_eq_det]
          have hinv : (Ek n k (tk n k) Y)⁻¹ * Ek n k (tk n k) Y = 1 :=
            inv_mul_cancel₀ (Complex.exp_ne_zero _)
          dsimp only [Eratio]; linear_combination Zdet n k Y * hinv
        rw [halg, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hnp : ‖Zdet n k Y * Eratio‖ = ‖Z n (k + 1) Y‖ := by
          calc ‖Zdet n k Y * Eratio‖
              = ‖Zdet n k Y * Eratio‖ * ‖Complex.exp (Complex.I * ((ξ * err : ℝ) : ℂ))‖ := by
                rw [Complex.norm_exp_I_mul_ofReal, mul_one]
            _ = ‖Zdet n k Y * Eratio * Complex.exp (Complex.I * (ξ : ℂ) * (err : ℂ))‖ := by
                rw [← norm_mul]; congr 3; push_cast; ring
            _ = ‖Z n (k + 1) Y‖ := by rw [← hZk1_eq]
        rw [hnp]; exact hZ_norm n (k + 1) Y (Nat.succ_le_of_lt hk)
      · simp only [Set.indicator_of_notMem hYA, Gk, zero_mul, sub_zero, norm_zero]
        exact mul_nonneg hC_exp_pos.le (norm_nonneg _)
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hH h)]
      have hτ_le : τ Y ≤ tk n k := not_lt.mp (mt hlt_iff.mp hH)
      have huk_eq : uk n k Y = τ Y := inf_eq_right.mpr hτ_le
      have huk1_eq : uk n (k + 1) Y = τ Y :=
        inf_eq_right.mpr (le_trans hτ_le (dyadicGridPt_mono s t hst n (Nat.le_succ k)))
      have hZeq : Z n (k + 1) Y = Z n k Y := by
        simp only [Z, Finset.sum_range_succ, vk, huk_eq, huk1_eq, sub_self, mul_zero,
          Complex.ofReal_zero, add_zero]
      have hG0 : Gk n k Y = 0 := by
        by_cases hYA : Y ∈ A_set
        · simp [Gk, Set.indicator_of_mem hYA, hH]
        · simp [Gk, Set.indicator_of_notMem hYA]
      simp [hZeq, hG0]
  let D : ℕ → SkorokhodIcc T (StrongDual ℝ N) → ℝ := fun n Y ↦
    ‖∑ k ∈ Finset.range (2 ^ n), (A_set.indicator (fun Y ↦ Z n (k + 1) Y - Z n k Y) Y -
      Gk n k Y * (Ek n k (uk n (k + 1) Y) Y - Ek n k (uk n k Y) Y))‖
  have hD_le : ∀ {n : ℕ} {Y : SkorokhodIcc T (StrongDual ℝ N)} (hY : Continuous ⇑Y)
      {a_err b_err : ℝ} (ha : 0 ≤ a_err) (hb : 0 ≤ b_err)
      (hreg : ∀ k < 2 ^ n, H (tk n k) Y < R → tk n (k + 1) ≤ τ Y →
        |(Y (tk n (k + 1)) (S ((t : ℝ) - (tk n (k + 1) : ℝ)) x) - Y (tk n k) (xk n k)) -
          (ouMart hT A (xk n (k + 1)) (tk n (k + 1)) Y -
            ouMart hT A (xk n (k + 1)) (tk n k) Y)| ≤ a_err)
      (hstr : ∀ k < 2 ^ n, H (tk n k) Y < R → tk n k < τ Y → τ Y < tk n (k + 1) →
        ‖Complex.exp (Complex.I * (ξ : ℂ) *
          (((Y (τ Y) (S ((t : ℝ) - (τ Y : ℝ)) x) - Y (tk n k) (xk n k)) -
            (ouMart hT A (xk n (k + 1)) (τ Y) Y -
              ouMart hT A (xk n (k + 1)) (tk n k) Y) : ℝ) : ℂ)) - 1‖ ≤ b_err),
      D n Y ≤ C_exp * ((2 ^ n : ℝ) * (|ξ| * a_err) + b_err) :=
    fun {n Y} hY {a_err b_err} ha hb hreg hstr ↦ le_trans (norm_sum_le _ _) (by
      have h1 := sum_dyadic_straddle_le (τ := τ Y) hst (n := n)
        (f := fun k ↦ ‖A_set.indicator (fun Y ↦ Z n (k + 1) Y - Z n k Y) Y -
          Gk n k Y * (Ek n k (uk n (k + 1) Y) Y - Ek n k (uk n k Y) Y)‖)
        (mul_nonneg hC_exp_pos.le (mul_nonneg (abs_nonneg ξ) ha)) (mul_nonneg hC_exp_pos.le hb)
        (fun k hk hor ↦ by
          refine le_trans (hstep_rem n k hk hY) ?_
          by_cases hH : H (tk n k) Y < R
          · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hH)]
            have htk_lt_τ : tk n k < τ Y :=
              (lt_dyadicHittingTime_iff_lt_of_continuous_monotone s t hst H R
                (continuous_ouGauge A hScont hq hY x) (monotone_ouGauge A hScont hq hY x)
                (dyadicGridPt_ge_left s t hst n k) (htk_lt_t hk)).mpr hH
            have hle1 : tk n (k + 1) ≤ τ Y := hor.resolve_right (not_le_of_gt htk_lt_τ)
            rw [show uk n (k + 1) Y = tk n (k + 1) from inf_eq_left.mpr hle1]
            exact mul_le_mul_of_nonneg_left (le_trans (norm_cexp_I_mul_mul_sub_one_le _ _)
              (mul_le_mul_of_nonneg_left (hreg k hk hH hle1) (abs_nonneg ξ))) hC_exp_pos.le
          · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hH h)]
            exact mul_nonneg hC_exp_pos.le (mul_nonneg (abs_nonneg ξ) ha))
        (fun k hk hgt hlt1 ↦ by
          refine le_trans (hstep_rem n k hk hY) ?_
          by_cases hH : H (tk n k) Y < R
          · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hH),
              show uk n (k + 1) Y = τ Y from inf_eq_right.mpr hlt1.le]
            exact mul_le_mul_of_nonneg_left (hstr k hk hH hgt hlt1) hC_exp_pos.le
          · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hH h)]
            exact mul_nonneg hC_exp_pos.le hb)
      linarith)
  have hD_bdd : ∀ n, ∀ᵐ (Y : SkorokhodIcc T (StrongDual ℝ N)) ∂ν.toMeasure,
      ‖D n Y‖ ≤ C_exp * (2 * |ξ| * R * ((t : ℝ) - (s : ℝ)) + 2) := fun n ↦ by
    filter_upwards [hY_ae_cont] with Y hY
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have h1 := hD_le (n := n) hY
      (a_err := 2 * R * (((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ))) (b_err := 2)
      (mul_nonneg (mul_nonneg two_pos.le hR.le) (div_nonneg (sub_nonneg.mpr hst) (by positivity)))
      two_pos.le
      (fun k hk hH hle1 ↦ by
        rw [ouErr_formula hT hSadd hSduhamel hY x hst hk (u := tk n (k + 1)), sub_self,
          map_zero, zero_add]
        exact abs_integral_drift_le hT hSadd hScont hScomm hq hY x hst hk hH
          (dyadicGridPt_mono s t hst n (Nat.le_succ k)) le_rfl hle1)
      (fun _ _ _ _ _ ↦ norm_cexp_I_mul_mul_sub_one_le_two _ _)
    rwa [show (2 ^ n : ℝ) * (|ξ| * (2 * R * (((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ)))) + 2 =
        2 * |ξ| * R * ((t : ℝ) - (s : ℝ)) + 2 by
      field_simp [(by positivity : (2 ^ n : ℝ) ≠ 0)]] at h1
  have hD_lim : ∀ᵐ (Y : SkorokhodIcc T (StrongDual ℝ N)) ∂ν.toMeasure,
      Tendsto (fun n ↦ D n Y) atTop (𝓝 0) := by
    filter_upwards [hY_ae_cont] with Y hY
    have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
    rw [Metric.tendsto_nhds]; intro η hη
    have hden_pos : 0 < 2 * C_exp * (|ξ| * ((t : ℝ) - (s : ℝ) + 1) + 1) := by
      have : 0 ≤ |ξ| * ((t : ℝ) - (s : ℝ) + 1) := mul_nonneg (abs_nonneg ξ) (by linarith)
      positivity
    set ε : ℝ := η / (2 * C_exp * (|ξ| * ((t : ℝ) - (s : ℝ) + 1) + 1))
    have hε_pos : 0 < ε := div_pos hη hden_pos
    obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (continuous_eval_semigroup_prod hScont hY x))
      ε hε_pos
    obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous
        (continuous_eval_semigroup_prod hScont hY (A x))) ε hε_pos
    set δ : ℝ := min (min δ₁ δ₂) (ε / (2 * R))
    obtain ⟨N, hN⟩ := exists_div_two_pow_lt_of_nonneg (sub_nonneg.mpr hst)
      (lt_min (lt_min hδ₁pos hδ₂pos) (div_pos hε_pos (mul_pos two_pos hR)))
    rw [Filter.eventually_atTop]; refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hh_lt : ((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ) < δ := hN n hn
    have h2Rh : 2 * R * (((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ)) ≤ ε := by
      have hle := le_trans hh_lt.le (min_le_right _ _)
      rw [le_div_iff₀ (mul_pos two_pos hR)] at hle; linarith
    have h1 := hD_le (n := n) hY
      (a_err := ε * (((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ))) (b_err := |ξ| * (2 * ε))
      (mul_nonneg hε_pos.le (div_nonneg (sub_nonneg.mpr hst) (by positivity)))
      (mul_nonneg (abs_nonneg ξ) (by positivity))
      (fun k hk _ _ ↦ ouErr_small_of_ge hT hSadd hScont hScomm hSduhamel hY x hst
        (fun p₁ p₂ hp ↦ by simpa [Real.dist_eq] using hδ₂ hp) hk
        (lt_of_lt_of_le hh_lt (le_trans (min_le_left _ _) (min_le_right _ _))))
      (fun k hk hH hgt hlt1 ↦ le_trans (norm_cexp_I_mul_mul_sub_one_le _ _)
        (mul_le_mul_of_nonneg_left (le_trans (ouErr_small_of_straddle hT hSadd hScont hScomm
          hSduhamel hq hY x hst (fun p₁ p₂ hp ↦ by simpa [Real.dist_eq] using hδ₁ hp) hk
          (lt_of_lt_of_le hh_lt (le_trans (min_le_left _ _) (min_le_left _ _))) hH hgt hlt1)
          (by linarith)) (abs_nonneg ξ)))
    rw [show (2 ^ n : ℝ) * (|ξ| * (ε * (((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ)))) + |ξ| * (2 * ε) =
        |ξ| * (ε * ((t : ℝ) - (s : ℝ))) + |ξ| * (2 * ε) by
      field_simp [(by positivity : (2 ^ n : ℝ) ≠ 0)]] at h1
    have hε_eq : ε * (2 * C_exp * (|ξ| * ((t : ℝ) - (s : ℝ) + 1) + 1)) = η :=
      div_mul_cancel₀ η hden_pos.ne'
    have hnn : 0 ≤ C_exp * |ξ| * ε * ((t : ℝ) - (s : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hC_exp_pos.le (abs_nonneg ξ)) hε_pos.le)
        (sub_nonneg.mpr hst)
    have hpos_e : 0 < 2 * C_exp * ε := mul_pos (mul_pos two_pos hC_exp_pos) hε_pos
    linarith
  have hD_aem : ∀ n, AEStronglyMeasurable (D n) ν.toMeasure := fun n ↦ by
    refine continuous_norm.comp_aestronglyMeasurable ?_
    rw [show (fun Y ↦ ∑ k ∈ Finset.range (2 ^ n),
        (A_set.indicator (fun Y ↦ Z n (k + 1) Y - Z n k Y) Y -
          Gk n k Y * (Ek n k (uk n (k + 1) Y) Y - Ek n k (uk n k Y) Y))) =
        ∑ k ∈ Finset.range (2 ^ n), fun Y ↦
          A_set.indicator (fun Y ↦ Z n (k + 1) Y - Z n k Y) Y -
            Gk n k Y * (Ek n k (uk n (k + 1) Y) Y - Ek n k (uk n k Y) Y) by ext Y; simp]
    exact Finset.aestronglyMeasurable_sum (Finset.range (2 ^ n)) fun k hk ↦
      (((hZ_aem n (k + 1)).sub (hZ_aem n k)).indicator hA_top).sub
        (hGE_int n k (Finset.mem_range.mp hk)).aestronglyMeasurable
  have hD_int_tendsto : Tendsto (fun n ↦ ∫ Y, D n Y ∂ν.toMeasure) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ ↦ C_exp * (2 * |ξ| * R * ((t : ℝ) - (s : ℝ)) + 2)) hD_aem (integrable_const _)
      hD_bdd hD_lim
  have hdiff_tendsto : Tendsto
      (fun n ↦ ∫ Y in A_set, (Z n (2 ^ n) Y - Z n 0 Y) ∂ν.toMeasure) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n ↦ ∫ Y, D n Y ∂ν.toMeasure) (fun n ↦ ?_) hD_int_tendsto
    have htele : (fun Y ↦ A_set.indicator (fun Y ↦ Z n (2 ^ n) Y - Z n 0 Y) Y) =
        fun Y ↦ ∑ k ∈ Finset.range (2 ^ n),
          A_set.indicator (fun Y ↦ Z n (k + 1) Y - Z n k Y) Y := by
      ext Y; by_cases hYA : Y ∈ A_set
      · simp [Set.indicator_of_mem hYA, Finset.sum_range_sub (fun k ↦ Z n k Y)]
      · simp [Set.indicator_of_notMem hYA]
    have hsum_eq : ∫ Y in A_set, (Z n (2 ^ n) Y - Z n 0 Y) ∂ν.toMeasure =
        ∫ Y, ∑ k ∈ Finset.range (2 ^ n),
          (A_set.indicator (fun Y ↦ Z n (k + 1) Y - Z n k Y) Y -
            Gk n k Y * (Ek n k (uk n (k + 1) Y) Y - Ek n k (uk n k Y) Y)) ∂ν.toMeasure := by
      rw [← integral_indicator hA_top, htele]
      have hint_ind : ∀ k < 2 ^ n,
          Integrable (A_set.indicator (fun Y ↦ Z n (k + 1) Y - Z n k Y)) ν.toMeasure :=
        fun k hk ↦ ((hZ_int n (k + 1) (Nat.succ_le_of_lt hk)).sub
          (hZ_int n k hk.le)).indicator hA_top
      rw [integral_range_sum _ (2 ^ n) hint_ind,
        integral_range_sum (fun k Y ↦ A_set.indicator (fun Y ↦ Z n (k + 1) Y - Z n k Y) Y -
          Gk n k Y * (Ek n k (uk n (k + 1) Y) Y - Ek n k (uk n k Y) Y)) (2 ^ n)
          fun k hk ↦ (hint_ind k hk).sub (hGE_int n k hk)]
      exact Finset.sum_congr rfl fun k hk ↦ by
        have hk' := Finset.mem_range.mp hk
        rw [integral_sub (hint_ind k hk') (hGE_int n k hk'), hG_int_zero n k hk', sub_zero]
    rw [hsum_eq]; exact norm_integral_le_integral_norm _
  let Z0 : SkorokhodIcc T (StrongDual ℝ N) → ℂ := fun Y ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (Y s (S ((t : ℝ) - (s : ℝ)) x) : ℂ))
  have hZ0_eq : ∀ n Y, Z n 0 Y = Z0 Y := fun n Y ↦ by
    have hu0 : uk n 0 Y = s := by
      dsimp only [uk, tk]; rw [dyadicGridPt_zero]
      exact inf_eq_left.mpr (dyadicHittingTime_ge_left s t hst H R Y)
    simp [Z, Z0, hu0]
  have hZ2_tendsto : ∀ Y, Tendsto (fun n ↦ Z n (2 ^ n) Y) atTop (𝓝 (Zlim Y)) := fun Y ↦ by
    have hZ2 : ∀ n, Z n (2 ^ n) Y =
        Complex.exp (Complex.I * (ξ : ℂ) * (Y (τ Y) (S ((t : ℝ) - (τ Y : ℝ)) x) : ℂ) +
          (((ξ ^ 2 / 2) * ∑ j ∈ Finset.range (2 ^ n),
            B (S ((t : ℝ) - (tk n (j + 1) : ℝ)) x) (S ((t : ℝ) - (tk n (j + 1) : ℝ)) x) *
              ((uk n (j + 1) Y : ℝ) - (uk n j Y : ℝ)) : ℝ) : ℂ)) := fun n ↦ by
      have hu2 : uk n (2 ^ n) Y = τ Y := by
        dsimp only [uk, tk]; rw [dyadicGridPt_two_pow]
        exact inf_eq_right.mpr (dyadicHittingTime_le_right s t hst H R Y)
      simp only [Z, hu2]; congr 2; rw [Finset.mul_sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [vk, xk, mul_assoc]
    simp_rw [hZ2]
    have hcast_eq : ((ξ : ℂ) ^ 2 / 2) *
        Complex.ofReal (∫ r in (s : ℝ)..(τ Y : ℝ), B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x)) =
        (((ξ ^ 2 / 2) * ∫ r in (s : ℝ)..(τ Y : ℝ),
          B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x) : ℝ) : ℂ) := by push_cast; ring
    dsimp only [Zlim]; rw [hcast_eq]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (tendsto_riemannSum_stopped hst
          (dyadicHittingTime_ge_left s t hst H R Y)
          (dyadicHittingTime_le_right s t hst H R Y) hfB_cont))))
  have hZlim_aem : AEStronglyMeasurable Zlim ν.toMeasure :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ hZ_aem n (2 ^ n)) (.of_forall hZ2_tendsto)
  have hZlim_bdd : ∀ Y, ‖Zlim Y‖ ≤ C_exp := fun Y ↦ by
    have hcast_eq : ((ξ : ℂ) ^ 2 / 2) *
        Complex.ofReal (∫ r in (s : ℝ)..(τ Y : ℝ), B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x)) =
        (((ξ ^ 2 / 2) * ∫ r in (s : ℝ)..(τ Y : ℝ),
          B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x) : ℝ) : ℂ) := by push_cast; ring
    dsimp only [Zlim]; rw [hcast_eq, norm_cexp_I_mul_add_real]; refine Real.exp_le_exp.mpr ?_
    have := integral_bilin_le_const hB_nn x (dyadicHittingTime_ge_left s t hst H R Y)
      (dyadicHittingTime_le_right s t hst H R Y) hMB_nn hB_le
    nlinarith [show (0 : ℝ) ≤ ξ ^ 2 / 2 by positivity]
  refine ⟨hZlim_aem, hZlim_bdd, ?_⟩
  have hzero : ∫ Y in A_set, (Zlim Y - Z0 Y) ∂ν.toMeasure = 0 :=
    tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun _ ↦ C_exp + C_exp)
      (fun n ↦ ((hZ_aem n (2 ^ n)).sub (hZ_aem n 0)).restrict) (integrable_const _)
      (fun n ↦ .of_forall fun Y ↦ le_trans (norm_sub_le _ _)
        (add_le_add (hZ_norm n (2 ^ n) Y le_rfl) (hZ_norm n 0 Y (Nat.zero_le _))))
      (.of_forall fun Y ↦ by
        dsimp only [Pi.sub_apply]; simp_rw [hZ0_eq]; exact (hZ2_tendsto Y).sub tendsto_const_nhds))
      hdiff_tendsto
  have hZ0_int : IntegrableOn Z0 A_set ν.toMeasure :=
    (Integrable.of_bound (Complex.continuous_exp.comp_stronglyMeasurable
      (stronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_stronglyMeasurable
        ((hℱ_eval s s le_rfl _).mono (ℱ.le s))))).aestronglyMeasurable 1 (.of_forall fun Y ↦ by
      dsimp only [Pi.mul_apply]
      rw [show Complex.I * (ξ : ℂ) * (Y s (S ((t : ℝ) - (s : ℝ)) x) : ℂ) =
        Complex.I * ((ξ * Y s (S ((t : ℝ) - (s : ℝ)) x) : ℝ) : ℂ) by push_cast; ring]
      exact (Complex.norm_exp_I_mul_ofReal _).le)).integrableOn
  have hZlim_int : IntegrableOn Zlim A_set ν.toMeasure :=
    (Integrable.of_bound hZlim_aem C_exp (.of_forall hZlim_bdd)).integrableOn
  rw [integral_sub hZlim_int hZ0_int, sub_eq_zero] at hzero
  exact hzero

end OUError

end ConditionalCharFun

/-- **Holley–Stroock conditional characteristic function formula**: any continuous-path Borel
probability measure on $D([0, T], N'_\beta)$ ($T > 0$, $N$ real Fréchet) solving the first- and
second-moment generalized Ornstein–Uhlenbeck martingale problem satisfies the conditional
characteristic function identity for every $x \in N$, $0 \le s \le t \le T$, and $\xi \in
\mathbb{R}$. -/
theorem condExp_cexp_nuclearOU_of_martingale
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [IsFrechetSpace ℝ N]
    {T : ℝ} (hT : 0 < T) {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N}
    (hS0 : S 0 = ContinuousLinearMap.id ℝ N)
    (hSadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t))
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    (hScomm : ∀ (x : N) (t : ℝ), 0 ≤ t → S t (A x) = A (S t x))
    (hSduhamel : ∀ (x : N) (φ : StrongDual ℝ N) (t : ℝ), 0 ≤ t →
      φ (S t x) - φ x = ∫ r in (0 : ℝ)..t, φ (S r (A x)))
    {B : N →L[ℝ] N →L[ℝ] ℝ}
    (hB_nn : ∀ x : N, 0 ≤ B x x)
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (StrongDual ℝ N)))}
    (hℱ_eval : ∀ (u v : Set.Icc (0 : ℝ) T), u ≤ v → ∀ x : N,
      StronglyMeasurable[ℱ v] (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y u x))
    {ν : MeasureTheory.ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))}
    (hcont : ν.toMeasure (Set.range (SkorokhodIcc.ofContinuous :
      C(Set.Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N))) = 1)
    (hmart : ∀ x : N,
      let M := fun (u : Set.Icc (0 : ℝ) T) (Y : SkorokhodIcc T (StrongDual ℝ N)) ↦
        Y u x - Y ⟨0, le_rfl, hT.le⟩ x -
          ∫ r in (0 : ℝ)..(u : ℝ), Set.IccExtend hT.le (fun w ↦ Y w (A x)) r
      Martingale M ℱ ν.toMeasure ∧
      Martingale (fun u Y ↦ M u Y ^ 2 - (u : ℝ) * B x x) ℱ ν.toMeasure)
    (x : N) {s t : Set.Icc (0 : ℝ) T} (hst : (s : ℝ) ≤ (t : ℝ)) (ξ : ℝ) :
    ν.toMeasure[fun Y ↦ Complex.exp (Complex.I * (ξ : ℂ) * (Y t x : ℂ)) | ℱ s] =ᵐ[ν.toMeasure]
      fun Y ↦ Complex.exp
        (Complex.I * (ξ : ℂ) * (Y s (S ((t : ℝ) - (s : ℝ)) x) : ℂ) -
          ((ξ : ℂ) ^ 2 / 2) *
            Complex.ofReal (∫ r in (0 : ℝ)..((t : ℝ) - (s : ℝ)), B (S r x) (S r x))) := by
  let f : SkorokhodIcc T (StrongDual ℝ N) → ℂ :=
    fun Y ↦ Complex.exp (Complex.I * (ξ : ℂ) * (Y t x : ℂ))
  let I_B : ℝ := ∫ r in (0 : ℝ)..((t : ℝ) - (s : ℝ)), B (S r x) (S r x)
  let g : SkorokhodIcc T (StrongDual ℝ N) → ℂ := fun Y ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (Y s (S ((t : ℝ) - (s : ℝ)) x) : ℂ) -
      ((ξ : ℂ) ^ 2 / 2) * Complex.ofReal I_B)
  have hf_int : Integrable f ν.toMeasure :=
    Integrable.of_bound (Complex.continuous_exp.comp_stronglyMeasurable
      (stronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_stronglyMeasurable
        ((hℱ_eval t t le_rfl x).mono (ℱ.le t))))).aestronglyMeasurable 1 (.of_forall fun Y ↦ by
      dsimp only [f]
      rw [show Complex.I * (ξ : ℂ) * (Y t x : ℂ) =
        Complex.I * ((ξ * Y t x : ℝ) : ℂ) by push_cast; ring]
      exact (Complex.norm_exp_I_mul_ofReal _).le)
  have hg_sm : StronglyMeasurable[ℱ s] g :=
    Complex.continuous_exp.comp_stronglyMeasurable
      ((stronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_stronglyMeasurable
        (hℱ_eval s s le_rfl (S ((t : ℝ) - (s : ℝ)) x)))).sub stronglyMeasurable_const)
  have hg_int : Integrable g ν.toMeasure :=
    Integrable.of_bound (hg_sm.mono (ℱ.le s)).aestronglyMeasurable
      (Real.exp (-(ξ ^ 2 / 2 * I_B))) (.of_forall fun Y ↦ by
        dsimp only [g]
        rw [show Complex.I * (ξ : ℂ) * (Y s (S ((t : ℝ) - (s : ℝ)) x) : ℂ) -
            ((ξ : ℂ) ^ 2 / 2) * Complex.ofReal I_B =
            Complex.I * (ξ : ℂ) * (Y s (S ((t : ℝ) - (s : ℝ)) x) : ℂ) +
              ((-(ξ ^ 2 / 2 * I_B) : ℝ) : ℂ) by push_cast; ring, norm_cexp_I_mul_add_real])
  rcases eq_or_lt_of_le hst with heq | hlt
  · have hst_eq : s = t := Subtype.ext heq; subst hst_eq
    have hfg : g = f := by ext Y; simp [f, g, I_B, hS0]
    change ν.toMeasure[f | ℱ s] =ᵐ[ν.toMeasure] g; rw [hfg]
    exact .of_forall (congrFun (condExp_of_stronglyMeasurable (ℱ.le s)
      (Complex.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.mul
        (Complex.continuous_ofReal.comp_stronglyMeasurable (hℱ_eval s s le_rfl x)))) hf_int))
  · refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hf_int
      (fun _ _ _ ↦ hg_int.integrableOn) (fun A_set hA _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
    have hY_ae_cont := ae_continuous_of_measure_range_ofContinuous_eq_one hcont
    have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
    obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (Set.Icc (0 : ℝ) T)
    let H := ouGauge A S x q
    have hfB_cont : ContinuousOn (fun r : ℝ ↦ B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x))
        (Set.Icc (s : ℝ) (t : ℝ)) :=
      (continuousOn_bilin_semigroup_diag hScont B x).comp
        (continuousOn_const.sub continuousOn_id) fun r hr ↦ sub_nonneg.mpr hr.2
    obtain ⟨MB₀, hMB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hfB_cont
    let MB : ℝ := max MB₀ 0
    have hB_le : ∀ r ∈ Set.Icc (s : ℝ) (t : ℝ),
        B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x) ≤ MB := fun r hr ↦ by
      have h1 := hMB₀ r hr; rw [Real.norm_eq_abs, abs_of_nonneg (hB_nn _)] at h1
      exact le_trans h1 (le_max_left _ _)
    let C_exp : ℝ := Real.exp ((ξ ^ 2 / 2) * MB * ((t : ℝ) - (s : ℝ)))
    let F : ℕ → SkorokhodIcc T (StrongDual ℝ N) → ℂ := fun m Y ↦
      let τm := dyadicHittingTime s t hlt.le H ((m : ℝ) + 1) Y
      Complex.exp (Complex.I * (ξ : ℂ) * (Y τm (S ((t : ℝ) - (τm : ℝ)) x) : ℂ) +
        ((ξ : ℂ) ^ 2 / 2) *
          Complex.ofReal (∫ r in (s : ℝ)..(τm : ℝ), B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x)))
    have hF_all : ∀ m : ℕ, AEStronglyMeasurable (F m) ν.toMeasure ∧ (∀ Y, ‖F m Y‖ ≤ C_exp) ∧
        ∫ Y in A_set, F m Y ∂ν.toMeasure = ∫ Y in A_set,
          Complex.exp (Complex.I * (ξ : ℂ) * (Y s (S ((t : ℝ) - (s : ℝ)) x) : ℂ)) ∂ν.toMeasure :=
      fun m ↦ stopped_setIntegral_eq_of_lt hT hSadd hScont hScomm hSduhamel hB_nn hℱ_eval
        hY_ae_cont hmart hq x hlt (le_max_right _ _) hfB_cont hB_le ξ ((m : ℝ) + 1)
        (by positivity) hA
    have hIB_eq : ∫ r in (s : ℝ)..(t : ℝ), B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x) = I_B := by
      simpa [I_B, sub_self] using intervalIntegral.integral_comp_sub_left
        (fun r ↦ B (S r x) (S r x)) (t : ℝ) (a := (s : ℝ)) (b := (t : ℝ))
    have hF_lim : ∀ᵐ (Y : SkorokhodIcc T (StrongDual ℝ N)) ∂(ν.toMeasure.restrict A_set),
        Tendsto (fun m ↦ F m Y) atTop
          (𝓝 (Complex.exp (Complex.I * (ξ : ℂ) * (Y t x : ℂ) +
            ((ξ : ℂ) ^ 2 / 2) * Complex.ofReal I_B))) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hY_ae_cont] with Y hY
      have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
      obtain ⟨B_Y, hB_Y⟩ := isCompact_univ.exists_bound_of_continuousOn
        (continuous_ouGauge A hScont hq hY x).continuousOn
      obtain ⟨M, hM⟩ := exists_nat_gt B_Y
      refine tendsto_atTop_of_eventually_const (i₀ := M) fun m hm ↦ ?_
      have hτ_eq : dyadicHittingTime s t hlt.le H ((m : ℝ) + 1) Y = t :=
        dyadicHittingTime_eq_right_of_lt s t hlt.le H ((m : ℝ) + 1) fun u _ ↦ by
          have h1 := hB_Y u (Set.mem_univ u)
          rw [Real.norm_eq_abs,
            abs_of_nonneg (show 0 ≤ ouGauge A S x q u Y from ENNReal.toReal_nonneg)] at h1
          have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
      simp only [F, hτ_eq, sub_self, hS0, ContinuousLinearMap.id_apply, hIB_eq]
    have hlim_eq : ∫ Y in A_set, Complex.exp (Complex.I * (ξ : ℂ) * (Y t x : ℂ) +
          ((ξ : ℂ) ^ 2 / 2) * Complex.ofReal I_B) ∂ν.toMeasure =
        ∫ Y in A_set, Complex.exp
          (Complex.I * (ξ : ℂ) * (Y s (S ((t : ℝ) - (s : ℝ)) x) : ℂ)) ∂ν.toMeasure :=
      tendsto_nhds_unique
        (tendsto_integral_of_dominated_convergence (fun _ ↦ C_exp) (fun m ↦ (hF_all m).1.restrict)
          (integrable_const C_exp) (fun m ↦ .of_forall (hF_all m).2.1) hF_lim)
        (by simp [fun m ↦ (hF_all m).2.2])
    set c : ℂ := Complex.exp (-(((ξ : ℂ) ^ 2 / 2) * Complex.ofReal I_B))
    have hmul := congrArg (c * ·) hlim_eq
    rw [← integral_const_mul, ← integral_const_mul] at hmul
    rw [show (fun Y ↦ c * Complex.exp (Complex.I * (ξ : ℂ) * (Y t x : ℂ) +
        ((ξ : ℂ) ^ 2 / 2) * Complex.ofReal I_B)) = f by
      ext Y; simp only [c, f, ← Complex.exp_add]; congr 1; ring,
      show (fun Y ↦ c * Complex.exp
        (Complex.I * (ξ : ℂ) * (Y s (S ((t : ℝ) - (s : ℝ)) x) : ℂ))) = g by
      ext Y; simp only [c, g, ← Complex.exp_add]; congr 1; ring] at hmul
    exact hmul.symm

end PaperLib.ProbabilityTheory
