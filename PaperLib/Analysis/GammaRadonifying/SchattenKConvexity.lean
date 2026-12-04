/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GammaRadonifying.SchattenMehler

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Pisier's Theorem: Gaussian `K`-Convexity of Schatten Classes (`1 < p < ∞`)

This module proves Pisier's theorem establishing dimension-free Gaussian `K`-convexity of Schatten
classes `SchattenEnd ℂ K p` (`1 < p < ∞`) uniformly across all complete complex Hilbert spaces `K`.

Specifically, combining the lens-curve `L²(stdGaussian; S^p(K))` contraction
`PaperLib.L2_complexMehlerSimpleFunc_lens_le` and the lens-contour Hermite projection identity
`PaperLib.integral_pisierLensCurve_inner_complexMehlerL2` from
`PaperLib.Analysis.GammaRadonifying.SchattenMehler`, we bound the real degree-1 Gaussian chaos
projection on finite-rank simple functions, extend by density to all of `L²(stdGaussian; S^p(K))`,
and transfer to circular standard complex Gaussians (`TauCeti.schatten_hasGaussianKConvexity`).

## Main declarations

* `TauCeti.schatten_hasGaussianKConvexity`: Pisier's theorem — for every `1 < p < ∞`, there exists
  `K_p > 0` depending only on `p` (uniform across all complete complex Hilbert spaces `K`) such that
  `HasGaussianKConvexity (SchattenEnd ℂ K p hp.le) K_p`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory
  Real Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology lp

namespace TauCeti

section PisierSchattenKConvexity

private lemma toCLM_sum_skc {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {p : ℝ} {hp : 1 ≤ p} {ι : Type*} (s : Finset ι)
    (f : ι → SchattenEnd ℂ K p hp) :
    (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap := by
  rw [← OperatorGauge.Carrier.toContinuousLinearMapL_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ OperatorGauge.Carrier.toContinuousLinearMapL_apply (f i)

private lemma memLp_circGauss_sum_skc {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (x : Fin n → E) :
    MemLp (fun g : EuclideanSpace ℝ (Fin n × Fin 2) ↦ ∑ j : Fin n, circGauss g j • x j) 2
      (stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))) := by
  let L : EuclideanSpace ℝ (Fin n × Fin 2) →L[ℝ] E :=
    ∑ j : Fin n,
      ((EuclideanSpace.proj (𝕜 := ℝ) (j, 0)).smulRight (((1 / √2 : ℝ) : ℂ) • x j) +
       (EuclideanSpace.proj (𝕜 := ℝ) (j, 1)).smulRight ((Complex.I / √2) • x j))
  have hL (g : EuclideanSpace ℝ (Fin n × Fin 2)) :
      (∑ j : Fin n, circGauss g j • x j) = L g := by
    simp only [L, sum_apply, add_apply, smulRight_apply, circGauss_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((↑(g (j, 0)) + Complex.I * ↑(g (j, 1))) / ↑√2) • x j =
      g (j, 0) • (((1 / √2 : ℝ) : ℂ) • x j) + g (j, 1) • ((Complex.I / ↑√2) • x j)
    rw [← Complex.coe_smul (g (j, 0)), ← Complex.coe_smul (g (j, 1)),
      smul_smul, smul_smul, ← add_smul]
    congr 1; push_cast; ring
  simp_rw [hL]
  exact L.comp_memLp' (IsGaussian.memLp_id _ 2 (by simp))

private lemma complexGaussianSecondMoment_eq_sqrt_L2_skc {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (x : Fin n → E) :
    complexGaussianSecondMoment x =
      √(∫ g : EuclideanSpace ℝ (Fin n × Fin 2), ‖∑ j : Fin n, circGauss g j • x j‖ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))) := by
  have hsq := complexGaussianSecondMoment_sq x
  simp_rw [← circGauss_def] at hsq
  rw [← hsq, Real.sqrt_sq (complexGaussianSecondMoment_nonneg x)]

private lemma eLpNorm_two_eq_ofReal_sqrt_skc {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal √(∫ g, ‖f g‖ ^ 2 ∂μ) := by
  have hint : Integrable (fun g ↦ ‖f g‖ ^ 2) μ := hf.integrable_norm_pow two_ne_zero
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
  congr 1
  exact lintegral_congr fun g ↦ by
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma memLp_simpleFunc_stdGaussian_skc {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : SimpleFunc (EuclideanSpace ℝ (Fin n × Fin 2)) E) :
    MemLp f 2 (stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))) :=
  (SimpleFunc.memLp_iff_finMeasSupp two_ne_zero ENNReal.ofNat_ne_top).2
    (SimpleFunc.finMeasSupp_iff_support.2
      (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top _ _)))

private lemma norm_integral_operatorTrace_symm_skc {α K : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : 1 / p + 1 / q = 1)
    {Y : α → SchattenEnd ℂ K p hp} {F : α → SchattenEnd ℂ K q hq}
    (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) :
    ‖∫ g, ((adjoint (Y g).toContinuousLinearMap).comp
        (F g).toContinuousLinearMap).operatorTrace ∂μ‖ =
      ‖∫ g, ((adjoint (F g).toContinuousLinearMap).comp
        (Y g).toContinuousLinearMap).operatorTrace ∂μ‖ := by
  have hInt := (integrable_and_norm_integral_operatorTrace_le_L2 hp hq hpq hF hY).1
  have hconj := (Complex.conjCLE.toContinuousLinearMap).integral_comp_comm hInt
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hconj
  have hpt (g : α) :
      conj (((adjoint (F g).toContinuousLinearMap).comp
          (Y g).toContinuousLinearMap).operatorTrace) =
        ((adjoint (Y g).toContinuousLinearMap).comp
          (F g).toContinuousLinearMap).operatorTrace := by
    rw [← Complex.star_def, ← ContinuousLinearMap.operatorTrace_adjoint, adjoint_comp,
      adjoint_adjoint]
  simp_rw [hpt] at hconj
  rw [hconj, Complex.norm_conj]

private lemma coord_memLp_skc (n : ℕ) (idx : Fin n × Fin 2) :
    MemLp (fun g : EuclideanSpace ℝ (Fin n × Fin 2) ↦ (g idx : ℂ)) 2
      (stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))) :=
  Complex.ofRealCLM.comp_memLp'
    ((EuclideanSpace.proj (𝕜 := ℝ) idx).comp_memLp' (IsGaussian.memLp_id _ 2 (by simp)))

private lemma r_min_pos_skc {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    let α : ℝ := Real.pi * θ / 2
    α ∈ Set.Ioo 0 (Real.pi / 2) ∧ 0 < (1 / 2 : ℝ) * √((1 - Real.cos α) / 2) := by
  intro α
  have hα : α ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by dsimp only [α]; exact div_pos (mul_pos Real.pi_pos hθ.1) two_pos,
     by dsimp only [α]; nlinarith [Real.pi_pos, hθ.2]⟩
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
  have hcos_lt1 : Real.cos α < 1 := by
    nlinarith [Real.cos_sq_add_sin_sq α, sq_pos_of_pos hsin_pos]
  exact ⟨hα, mul_pos (by norm_num) (Real.sqrt_pos.2 (by linarith))⟩

private lemma sum_coord_memLp_skc {n : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {p : ℝ} {hp : 1 ≤ p} {ι : Type} [Fintype ι]
    (c_fn : ι → EuclideanSpace ℝ (Fin n × Fin 2) → ℂ) (v : ι → SchattenEnd ℂ K p hp)
    (hc : ∀ i, MemLp (c_fn i) 2 (stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2)))) :
    MemLp (fun g : EuclideanSpace ℝ (Fin n × Fin 2) ↦ ∑ i : ι, c_fn i g • v i) 2
      (stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))) := by
  classical
  let Ω := EuclideanSpace ℝ (Fin n × Fin 2)
  let μ := stdGaussian Ω
  have h1 (s : Finset ι) : MemLp (fun g : Ω ↦ ∑ i ∈ s, c_fn i g • v i) 2 μ := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty, ← Pi.zero_def] using
        (MemLp.zero : MemLp (0 : Ω → SchattenEnd ℂ K p hp) 2 μ)
    | @insert i₀ t hi₀ ih =>
      have heq : (fun g : Ω ↦ ∑ i ∈ insert i₀ t, c_fn i g • v i) =
          (fun g : Ω ↦ c_fn i₀ g • v i₀) + fun g : Ω ↦ ∑ i ∈ t, c_fn i g • v i := by
        funext g; rw [Finset.sum_insert hi₀, Pi.add_apply]
      exact heq ▸ (((ContinuousLinearMap.id ℂ ℂ).smulRight (v i₀)).comp_memLp' (hc i₀)).add ih
  exact h1 Finset.univ

private lemma realChaos_id_simple_skc
    {p : ℝ} (hp : 1 < p) {α r_min : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2))
    (hr_min_pos : 0 < r_min)
    (hr_min : ∀ φ ∈ Set.Icc 0 (Real.pi / 2), r_min ≤ ‖pisierLensCurve (1 / 2) α φ‖ ∧
      ‖pisierLensCurve (1 / 2) α φ‖ ≤ 1 / 2)
    (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (n : ℕ) (G : SimpleFunc (EuclideanSpace ℝ (Fin n × Fin 2)) (K →L[ℂ] K))
    (hG_fin' : ∀ g, (G g : K →ₗ[ℂ] K).HasFiniteRange)
    (F_test : finiteRankSimpleFuncs (stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))) K)
    (P_real : EuclideanSpace ℝ (Fin n × Fin 2) → SchattenEnd ℂ K p hp.le)
    (d : Fin n × Fin 2 → SchattenEnd ℂ K p hp.le)
    (hd_def : ∀ idx, d idx =
      ∫ g', (g' idx : ℂ) • (⟨G g', mem_schatten_of_finiteRank p hp.le
        (Module.Finite.iff_fg.2 (hG_fin' g'))⟩ : SchattenEnd ℂ K p hp.le)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2)))
    (hPreal_def : ∀ g, P_real g = ∑ idx : Fin n × Fin 2, (g idx : ℂ) • d idx) :
    let Ω := EuclideanSpace ℝ (Fin n × Fin 2)
    let μ := stdGaussian Ω
    let indG : (K →L[ℂ] K) → Lp ℂ 2 μ := fun A ↦
      (memLp_indicator_const 2 (G.measurableSet_fiber A).nullMeasurableSet (1 : ℂ)
        (Or.inr (measure_ne_top _ _))).toLp ((G ⁻¹' {A}).indicator fun _ ↦ (1 : ℂ))
    let indF : (K →L[ℂ] K) → Lp ℂ 2 μ := fun B ↦
      (memLp_indicator_const 2 (F_test.1.measurableSet_fiber B).nullMeasurableSet (1 : ℂ)
        (Or.inr (measure_ne_top _ _))).toLp ((F_test.1 ⁻¹' {B}).indicator fun _ ↦ (1 : ℂ))
    let γp := pisierLensCurve (1 / 2) α
    let γm := pisierLensCurve (-1 / 2) α
    let dγp := fun φ : ℝ ↦
      -(2 : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ)) /
        ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ 2
    let dγm := fun φ : ℝ ↦ -dγp φ
    let Ψ : ℂ → ℂ := fun w ↦
      ∑ B ∈ F_test.1.range, ∑ A ∈ G.range,
        ((adjoint B).comp A).operatorTrace *
          ⟪indF B, complexMehlerL2 (Fin n × Fin 2) w (indG A)⟫_ℂ;
    -(2 * (Real.pi : ℂ) * Complex.I) *
      ∫ g, ((adjoint (F_test.1 g)).comp (P_real g).toContinuousLinearMap).operatorTrace ∂μ =
      (∫ φ in (0 : ℝ)..(Real.pi / 2), (γp φ ^ 2)⁻¹ * dγp φ * Ψ (γp φ)) +
        (∫ φ in (0 : ℝ)..(Real.pi / 2), (γm φ ^ 2)⁻¹ * dγm φ * Ψ (γm φ)) := by
  classical
  intro Ω μ indG indF γp γm dγp dγm Ψ
  have hcont_inner (B A : K →L[ℂ] K) (γ dγ : ℝ → ℂ)
      (hγ : ContinuousOn γ (Set.Icc 0 (Real.pi / 2)))
      (hdγ : ContinuousOn dγ (Set.Icc 0 (Real.pi / 2)))
      (hb : ∀ φ ∈ Set.Icc 0 (Real.pi / 2), ‖γ φ‖ ≤ 1 / 2 ∧ γ φ ≠ 0) :
      ContinuousOn (fun φ ↦ (γ φ ^ 2)⁻¹ * dγ φ *
        (((adjoint B).comp A).operatorTrace *
          ⟪indF B, complexMehlerL2 (Fin n × Fin 2) (γ φ) (indG A)⟫_ℂ))
        (Set.Icc 0 (Real.pi / 2)) :=
    (((hγ.pow 2).inv₀ fun φ hφ ↦ pow_ne_zero 2 (hb φ hφ).2).mul hdγ).mul
      (continuousOn_const.mul <|
        (differentiableOn_inner_complexMehlerL2 (indF B) (indG A)).continuousOn.comp hγ
          fun φ hφ ↦ by rw [Metric.mem_ball, dist_zero_right]; linarith [(hb φ hφ).1])
  have hpi2_nn : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have huIcc : uIcc (0 : ℝ) (Real.pi / 2) = Set.Icc 0 (Real.pi / 2) := uIcc_of_le hpi2_nn
  have hγp_c : ContinuousOn γp (Set.Icc 0 (Real.pi / 2)) :=
    fun φ hφ ↦ (hasDerivAt_pisierLensCurve (1 / 2) α φ hα hφ).continuousAt.continuousWithinAt
  have hdγp_c : ContinuousOn dγp (Set.Icc 0 (Real.pi / 2)) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun φ hφ ↦
      pow_ne_zero 2 (pisierLensCurve_bounds hα hφ).2.2.1
  have hγm_eq (φ : ℝ) : γm φ = -γp φ := by
    change pisierLensCurve (-1 / 2) α φ = -pisierLensCurve (1 / 2) α φ
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]; exact pisierLensCurve_neg (1 / 2) α φ
  have hγp_b (φ : ℝ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) : ‖γp φ‖ ≤ 1 / 2 ∧ γp φ ≠ 0 :=
    ⟨(hr_min φ hφ).2, fun h0 ↦ by
      have h1 : r_min ≤ ‖γp φ‖ := (hr_min φ hφ).1
      rw [h0, norm_zero] at h1; exact not_lt_of_ge h1 hr_min_pos⟩
  have hγm_b (φ : ℝ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) : ‖γm φ‖ ≤ 1 / 2 ∧ γm φ ≠ 0 := by
    rw [hγm_eq, norm_neg, neg_ne_zero]; exact hγp_b φ hφ
  have hpull (γ dγ : ℝ → ℂ) (hγ : ContinuousOn γ (Set.Icc 0 (Real.pi / 2)))
      (hdγ : ContinuousOn dγ (Set.Icc 0 (Real.pi / 2)))
      (hb : ∀ φ ∈ Set.Icc 0 (Real.pi / 2), ‖γ φ‖ ≤ 1 / 2 ∧ γ φ ≠ 0) :
      (∫ φ in (0 : ℝ)..(Real.pi / 2), (γ φ ^ 2)⁻¹ * dγ φ * Ψ (γ φ)) =
        ∑ B ∈ F_test.1.range, ∑ A ∈ G.range, ((adjoint B).comp A).operatorTrace *
          ∫ φ in (0 : ℝ)..(Real.pi / 2),
            (γ φ ^ 2)⁻¹ * dγ φ *
              ⟪indF B, complexMehlerL2 (Fin n × Fin 2) (γ φ) (indG A)⟫_ℂ := by
    have hcont_B (B : K →L[ℂ] K) : ContinuousOn
        (fun φ ↦ ∑ A ∈ G.range, (γ φ ^ 2)⁻¹ * dγ φ *
          (((adjoint B).comp A).operatorTrace *
            ⟪indF B, complexMehlerL2 (Fin n × Fin 2) (γ φ) (indG A)⟫_ℂ))
        (Set.Icc 0 (Real.pi / 2)) := by
      induction G.range using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; fun_prop
      | @insert A s hA ih =>
        have heq : (fun φ ↦ ∑ A' ∈ insert A s, (γ φ ^ 2)⁻¹ * dγ φ *
            (((adjoint B).comp A').operatorTrace *
              ⟪indF B, complexMehlerL2 (Fin n × Fin 2) (γ φ) (indG A')⟫_ℂ)) =
          (fun φ ↦ (γ φ ^ 2)⁻¹ * dγ φ *
              (((adjoint B).comp A).operatorTrace *
                ⟪indF B, complexMehlerL2 (Fin n × Fin 2) (γ φ) (indG A)⟫_ℂ)) +
            fun φ ↦ ∑ A' ∈ s, (γ φ ^ 2)⁻¹ * dγ φ *
              (((adjoint B).comp A').operatorTrace *
                ⟪indF B, complexMehlerL2 (Fin n × Fin 2) (γ φ) (indG A')⟫_ℂ) := by
          funext φ; rw [Finset.sum_insert hA, Pi.add_apply]
        rw [heq]; exact (hcont_inner B A γ dγ hγ hdγ hb).add ih
    have hrew : (fun φ ↦ (γ φ ^ 2)⁻¹ * dγ φ * Ψ (γ φ)) =
        fun φ ↦ ∑ B ∈ F_test.1.range, ∑ A ∈ G.range,
          (γ φ ^ 2)⁻¹ * dγ φ * (((adjoint B).comp A).operatorTrace *
            ⟪indF B, complexMehlerL2 (Fin n × Fin 2) (γ φ) (indG A)⟫_ℂ) := by
      ext φ; dsimp only [Ψ]; simp_rw [Finset.mul_sum]
    rw [hrew, intervalIntegral.integral_finsetSum fun B _ ↦
      ContinuousOn.intervalIntegrable (huIcc ▸ hcont_B B)]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun A _ ↦
      ContinuousOn.intervalIntegrable (huIcc ▸ hcont_inner B A γ dγ hγ hdγ hb)]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hmul_comm : (fun φ ↦ (γ φ ^ 2)⁻¹ * dγ φ * (((adjoint B).comp A).operatorTrace *
        ⟪indF B, complexMehlerL2 (Fin n × Fin 2) (γ φ) (indG A)⟫_ℂ)) =
        fun φ ↦ ((adjoint B).comp A).operatorTrace *
          ((γ φ ^ 2)⁻¹ * dγ φ *
            ⟪indF B, complexMehlerL2 (Fin n × Fin 2) (γ φ) (indG A)⟫_ℂ) := by
      ext φ; ring
    rw [hmul_comm, intervalIntegral.integral_const_mul]
  rw [hpull γp dγp hγp_c hdγp_c hγp_b,
    hpull γm dγm (hγp_c.neg.congr fun φ _ ↦ hγm_eq φ) hdγp_c.neg hγm_b,
    ← Finset.sum_add_distrib]
  have hdγp_deriv {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
      dγp φ = deriv (pisierLensCurve (1 / 2) α) φ :=
    (hasDerivAt_pisierLensCurve (1 / 2) α φ hα hφ).deriv.symm
  have hdγm_deriv {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
      dγm φ = deriv (pisierLensCurve (-(1 / 2)) α) φ := by
    have hder := (hasDerivAt_pisierLensCurve (-(1 / 2)) α φ hα hφ).deriv
    dsimp only [dγm, dγp]
    rw [hder]
    push_cast; ring
  have hpair_BA (B A : K →L[ℂ] K) :
      ((adjoint B).comp A).operatorTrace *
          (∫ φ in (0 : ℝ)..(Real.pi / 2), (γp φ ^ 2)⁻¹ * dγp φ *
            ⟪indF B, complexMehlerL2 (Fin n × Fin 2) (γp φ) (indG A)⟫_ℂ) +
        ((adjoint B).comp A).operatorTrace *
          (∫ φ in (0 : ℝ)..(Real.pi / 2), (γm φ ^ 2)⁻¹ * dγm φ *
            ⟪indF B, complexMehlerL2 (Fin n × Fin 2) (γm φ) (indG A)⟫_ℂ) =
        -(2 * (Real.pi : ℂ) * Complex.I) *
          ∑ idx : Fin n × Fin 2, ((adjoint B).comp A).operatorTrace *
            (conj ((stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indF B) (Pi.single idx 1)) *
              (stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indG A) (Pi.single idx 1)) := by
    have hp_congr :
        (∫ φ in (0 : ℝ)..(Real.pi / 2), (γp φ ^ 2)⁻¹ * dγp φ *
          ⟪indF B, complexMehlerL2 (Fin n × Fin 2) (γp φ) (indG A)⟫_ℂ) =
        ∫ φ in (0 : ℝ)..(Real.pi / 2),
          (pisierLensCurve (1 / 2) α φ ^ 2)⁻¹ * deriv (pisierLensCurve (1 / 2) α) φ *
            ⟪indF B, complexMehlerL2 (Fin n × Fin 2)
              (pisierLensCurve (1 / 2) α φ) (indG A)⟫_ℂ := by
      refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
      rw [huIcc] at hφ
      dsimp only [γp]
      rw [hdγp_deriv hφ]
    have hm_congr :
        (∫ φ in (0 : ℝ)..(Real.pi / 2), (γm φ ^ 2)⁻¹ * dγm φ *
          ⟪indF B, complexMehlerL2 (Fin n × Fin 2) (γm φ) (indG A)⟫_ℂ) =
        ∫ φ in (0 : ℝ)..(Real.pi / 2),
          (pisierLensCurve (-(1 / 2)) α φ ^ 2)⁻¹ * deriv (pisierLensCurve (-(1 / 2)) α) φ *
            ⟪indF B, complexMehlerL2 (Fin n × Fin 2)
              (pisierLensCurve (-(1 / 2)) α φ) (indG A)⟫_ℂ := by
      refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
      rw [huIcc] at hφ
      have hneg_eq : γm φ = pisierLensCurve (-(1 / 2)) α φ := by
        change pisierLensCurve (-1 / 2) α φ = pisierLensCurve (-(1 / 2)) α φ
        ring_nf
      rw [hneg_eq, hdγm_deriv hφ]
    rw [hp_congr, hm_congr, ← mul_add,
      PaperLib.integral_pisierLensCurve_inner_complexMehlerL2 ⟨by norm_num, by norm_num⟩ hα,
      ← mul_assoc, mul_comm (((adjoint B).comp A).operatorTrace), mul_assoc, Finset.mul_sum]
  have hrhs_sum :
      (∑ B ∈ F_test.1.range, (∑ A ∈ G.range, ((adjoint B).comp A).operatorTrace *
          (∫ φ in (0 : ℝ)..(Real.pi / 2), (γp φ ^ 2)⁻¹ * dγp φ *
            ⟪indF B, complexMehlerL2 (Fin n × Fin 2) (γp φ) (indG A)⟫_ℂ) +
        ∑ A ∈ G.range, ((adjoint B).comp A).operatorTrace *
          (∫ φ in (0 : ℝ)..(Real.pi / 2), (γm φ ^ 2)⁻¹ * dγm φ *
            ⟪indF B, complexMehlerL2 (Fin n × Fin 2) (γm φ) (indG A)⟫_ℂ))) =
      -(2 * (Real.pi : ℂ) * Complex.I) *
        ∑ idx : Fin n × Fin 2, ∑ B ∈ F_test.1.range, ∑ A ∈ G.range,
          ((adjoint B).comp A).operatorTrace *
            (conj ((stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indF B) (Pi.single idx 1)) *
              (stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indG A) (Pi.single idx 1)) := by
    calc ∑ B ∈ F_test.1.range, (∑ A ∈ G.range, ((adjoint B).comp A).operatorTrace *
            (∫ φ in (0 : ℝ)..(Real.pi / 2), (γp φ ^ 2)⁻¹ * dγp φ *
              ⟪indF B, complexMehlerL2 (Fin n × Fin 2) (γp φ) (indG A)⟫_ℂ) +
          ∑ A ∈ G.range, ((adjoint B).comp A).operatorTrace *
            (∫ φ in (0 : ℝ)..(Real.pi / 2), (γm φ ^ 2)⁻¹ * dγm φ *
              ⟪indF B, complexMehlerL2 (Fin n × Fin 2) (γm φ) (indG A)⟫_ℂ))
        = ∑ B ∈ F_test.1.range, ∑ A ∈ G.range, -(2 * (Real.pi : ℂ) * Complex.I) *
            ∑ idx : Fin n × Fin 2, ((adjoint B).comp A).operatorTrace *
              (conj ((stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indF B)
                  (Pi.single idx 1)) *
                (stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indG A) (Pi.single idx 1)) := by
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun A _ ↦ hpair_BA B A
      _ = -(2 * (Real.pi : ℂ) * Complex.I) *
            ∑ B ∈ F_test.1.range, ∑ A ∈ G.range, ∑ idx : Fin n × Fin 2,
              ((adjoint B).comp A).operatorTrace *
                (conj ((stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indF B)
                    (Pi.single idx 1)) *
                  (stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indG A) (Pi.single idx 1)) := by
          simp_rw [← Finset.mul_sum]
      _ = -(2 * (Real.pi : ℂ) * Complex.I) *
            ∑ idx : Fin n × Fin 2, ∑ B ∈ F_test.1.range, ∑ A ∈ G.range,
              ((adjoint B).comp A).operatorTrace *
                (conj ((stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indF B)
                    (Pi.single idx 1)) *
                  (stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indG A) (Pi.single idx 1)) := by
          congr 1
          have h1 :
              (∑ B ∈ F_test.1.range, ∑ A ∈ G.range, ∑ idx : Fin n × Fin 2,
                ((adjoint B).comp A).operatorTrace *
                  (conj ((stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indF B)
                      (Pi.single idx 1)) *
                    (stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indG A)
                      (Pi.single idx 1))) =
              ∑ B ∈ F_test.1.range, ∑ idx : Fin n × Fin 2, ∑ A ∈ G.range,
                ((adjoint B).comp A).operatorTrace *
                  (conj ((stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indF B)
                      (Pi.single idx 1)) *
                    (stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indG A)
                      (Pi.single idx 1)) :=
            Finset.sum_congr rfl fun B _ ↦ Finset.sum_comm
          rw [h1, Finset.sum_comm]
  rw [hrhs_sum]; congr 1
  let G_car_sub : Ω → SchattenEnd ℂ K p hp.le := fun g' ↦
    ⟨G g', mem_schatten_of_finiteRank p hp.le (Module.Finite.iff_fg.2 (hG_fin' g'))⟩
  have hG_car_mem : MemLp G_car_sub 2 μ := by
    let g_sf : SimpleFunc Ω (SchattenEnd ℂ K p hp.le) :=
      G.map fun A ↦ if hA : A ∈ G.range then
        ⟨A, mem_schatten_of_finiteRank p hp.le (by
          obtain ⟨g₀, rfl⟩ := SimpleFunc.mem_range.1 hA
          exact Module.Finite.iff_fg.2 (hG_fin' g₀))⟩
      else 0
    have heq : G_car_sub = ⇑g_sf := by
      funext g'; simp [G_car_sub, g_sf]
    rw [heq]; exact memLp_simpleFunc_stdGaussian_skc g_sf
  have hd_sum (idx : Fin n × Fin 2) :
      (d idx).toContinuousLinearMap =
        ∑ A ∈ G.range,
          ((stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indG A) (Pi.single idx 1)) • A := by
    have hg_int : Integrable (fun g' ↦ (g' idx : ℂ) • G_car_sub g') μ :=
      ((coord_memLp_skc n idx).norm.integrable_mul hG_car_mem.norm).mono'
        ((coord_memLp_skc n idx).aestronglyMeasurable.smul hG_car_mem.aestronglyMeasurable)
        (.of_forall fun _ ↦ (norm_smul _ _).le)
    have hclm := (OperatorGauge.Carrier.toContinuousLinearMapL
      ((OperatorIdealFamily.schatten ℂ p hp.le).operatorGauge K K)).integral_comp_comm hg_int
    simp only [OperatorGauge.Carrier.toContinuousLinearMapL_apply] at hclm
    rw [hd_def idx, ← hclm]
    have hpt (g' : Ω) : ((g' idx : ℂ) • G_car_sub g').toContinuousLinearMap =
        ∑ A ∈ G.range, ((g' idx : ℂ) * (G ⁻¹' {A}).indicator (fun _ ↦ (1 : ℂ)) g') • A := by
      rw [OperatorGauge.Carrier.toContinuousLinearMap_smul]
      change (g' idx : ℂ) • G g' = _
      rw [Finset.sum_eq_single (G g')]
      · rw [Set.indicator_of_mem rfl, mul_one]
      · intro A _ hne
        rw [Set.indicator_of_notMem (show g' ∉ G ⁻¹' {A} from fun h ↦ hne h.symm),
          mul_zero, zero_smul]
      · intro h; exact absurd (G.mem_range_self g') h
    have hint_A (A : K →L[ℂ] K) :
        Integrable (fun g' : Ω ↦
          ((g' idx : ℂ) * (G ⁻¹' {A}).indicator (fun _ ↦ (1 : ℂ)) g') • A) μ := by
      have hm : Measurable fun g' : Ω ↦ (G ⁻¹' {A}).indicator (fun _ ↦ (1 : ℂ)) g' :=
        measurable_const.indicator (G.measurableSet_fiber A)
      refine (((coord_memLp_skc n idx).integrable one_le_two).norm.mono'
        ((coord_memLp_skc n idx).aestronglyMeasurable.mul hm.aestronglyMeasurable)
        (.of_forall fun g' ↦ ?_)).smul_const A
      change ‖(g' idx : ℂ) * (G ⁻¹' {A}).indicator (fun _ ↦ (1 : ℂ)) g'‖ ≤ _
      rw [norm_mul]; by_cases h : g' ∈ G ⁻¹' {A} <;> simp [h]
    simp_rw [hpt]; rw [integral_finsetSum _ fun A _ ↦ hint_A A]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [integral_smul_const]; congr 1
    rw [HilbertBasis.repr_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [PaperLib.coeFn_stdGaussianHermiteBasis_single idx,
      (memLp_indicator_const 2 (G.measurableSet_fiber A).nullMeasurableSet (1 : ℂ)
        (Or.inr (measure_ne_top _ _))).coeFn_toLp] with g' h1 h2
    rw [RCLike.inner_apply, h1, h2, Complex.conj_ofReal, mul_comm]
  have htc_BA' (B : K →L[ℂ] K) (hB : B ∈ F_test.1.range)
      (A : K →L[ℂ] K) (hA : A ∈ G.range) :
      (adjoint B).comp A ∈
        ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule := by
    obtain ⟨g₀, rfl⟩ := SimpleFunc.mem_range.1 hB
    obtain ⟨g₁, rfl⟩ := SimpleFunc.mem_range.1 hA
    exact adjoint_comp_mem_traceClass_of_holder one_le_two one_le_two (by norm_num)
      (mem_schatten_of_finiteRank 2 one_le_two
        (Module.Finite.iff_fg.2 (((mem_finiteRankSimpleFuncs_iff μ).1 F_test.2).2 g₀)))
      (mem_schatten_of_finiteRank 2 one_le_two (Module.Finite.iff_fg.2 (hG_fin' g₁)))
  let bK := (exists_hilbertBasis ℂ K).choose_spec.choose
  have htr_Preal (g : Ω) :
      ((adjoint (F_test.1 g)).comp (P_real g).toContinuousLinearMap).operatorTrace =
        ∑ idx : Fin n × Fin 2, ∑ B ∈ F_test.1.range, ∑ A ∈ G.range,
          ((adjoint B).comp A).operatorTrace *
            (((F_test.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g * (g idx : ℂ)) *
              (stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indG A) (Pi.single idx 1)) := by
    rw [hPreal_def g, toCLM_sum_skc]
    have hF_pt : adjoint (F_test.1 g) =
        ∑ B ∈ F_test.1.range,
          ((F_test.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g) • adjoint B := by
      rw [Finset.sum_eq_single (F_test.1 g)]
      · rw [Set.indicator_of_mem rfl, one_smul]
      · intro B _ hne
        rw [Set.indicator_of_notMem (show g ∉ F_test.1 ⁻¹' {B} from fun h ↦ hne h.symm),
          zero_smul]
      · intro h; exact absurd (F_test.1.mem_range_self g) h
    rw [hF_pt]
    have hexp :
        (∑ B ∈ F_test.1.range,
            ((F_test.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g) • adjoint B).comp
          (∑ idx : Fin n × Fin 2, ((g idx : ℂ) • d idx).toContinuousLinearMap) =
        ∑ idx : Fin n × Fin 2, ∑ B ∈ F_test.1.range, ∑ A ∈ G.range,
          (((F_test.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g * (g idx : ℂ)) *
            (stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indG A) (Pi.single idx 1)) •
            ((adjoint B).comp A) := by
      ext v; simp_rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, hd_sum]
      simp only [sum_apply, smul_apply, comp_apply, map_sum, map_smul, Finset.smul_sum,
        smul_smul]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun A _ ↦ by
        congr 1; ring
    rw [hexp, ContinuousLinearMap.operatorTrace_finset_sum]
    · refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [ContinuousLinearMap.operatorTrace_finset_sum]
      · refine Finset.sum_congr rfl fun B hB ↦ ?_
        rw [ContinuousLinearMap.operatorTrace_finset_sum]
        · exact Finset.sum_congr rfl fun A _ ↦ by
            rw [ContinuousLinearMap.operatorTrace_smul, mul_comm]
        · intro A hA
          exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
            (Submodule.smul_mem _ _ (htc_BA' B hB A hA)) bK
      · intro B hB
        exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
          (Submodule.sum_mem _ fun A hA ↦ Submodule.smul_mem _ _ (htc_BA' B hB A hA)) bK
    · intro idx _
      exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
        (Submodule.sum_mem _ fun B hB ↦ Submodule.sum_mem _ fun A hA ↦
          Submodule.smul_mem _ _ (htc_BA' B hB A hA)) bK
  simp_rw [htr_Preal]
  let w_indF (idx : Fin n × Fin 2) (B : K →L[ℂ] K) (g : Ω) : ℂ :=
    (F_test.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g * (g idx : ℂ)
  have hint_indF (idx : Fin n × Fin 2) (B : K →L[ℂ] K) :
      Integrable (w_indF idx B) μ ∧
      ∫ g : Ω, w_indF idx B g ∂μ =
        conj ((stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indF B) (Pi.single idx 1)) := by
    have hm : Measurable fun g : Ω ↦ (F_test.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g :=
      measurable_const.indicator (F_test.1.measurableSet_fiber B)
    refine ⟨(((coord_memLp_skc n idx).integrable one_le_two).norm.mono'
      (hm.aestronglyMeasurable.mul (coord_memLp_skc n idx).aestronglyMeasurable)
      (.of_forall fun g ↦ by
        change ‖(F_test.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g * (g idx : ℂ)‖ ≤ _
        rw [norm_mul]; by_cases h : g ∈ F_test.1 ⁻¹' {B} <;> simp [h])),
      ?_⟩
    have hrepr :
        conj ((stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indF B) (Pi.single idx 1)) =
          ⟪indF B, stdGaussianHermiteBasis (Fin n × Fin 2) (Pi.single idx 1)⟫_ℂ := by
      rw [HilbertBasis.repr_apply_apply, inner_conj_symm]
    rw [hrepr, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [PaperLib.coeFn_stdGaussianHermiteBasis_single idx,
      (memLp_indicator_const 2 (F_test.1.measurableSet_fiber B).nullMeasurableSet (1 : ℂ)
        (Or.inr (measure_ne_top _ _))).coeFn_toLp] with g h1g h2g
    dsimp only [w_indF]; rw [RCLike.inner_apply, h1g, h2g]
    by_cases h : g ∈ F_test.1 ⁻¹' {B} <;> simp [h]
  have hterm_int (idx : Fin n × Fin 2) (B A : K →L[ℂ] K) :
      Integrable (fun g : Ω ↦ ((adjoint B).comp A).operatorTrace *
        (w_indF idx B g *
          (stdGaussianHermiteBasis (Fin n × Fin 2)).repr (indG A) (Pi.single idx 1))) μ :=
    ((hint_indF idx B).1.mul_const _).const_mul _
  rw [integral_finsetSum _ fun idx _ ↦ integrable_finsetSum _ fun B _ ↦
    integrable_finsetSum _ fun A _ ↦ hterm_int idx B A]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [integral_finsetSum _ fun B _ ↦
    integrable_finsetSum _ fun A _ ↦ hterm_int idx B A]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [integral_finsetSum _ fun A _ ↦ hterm_int idx B A]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [integral_const_mul, integral_mul_const, (hint_indF idx B).2]

private lemma realChaos_bound_simple_skc
    {p p₀ θ : ℝ} (hp : 1 < p) (hp₀ : 1 < p₀) (hθ : θ ∈ Set.Ioo 0 1)
    (hp_θ : 1 / p = (1 - θ) / p₀ + θ / 2)
    (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (n : ℕ) (G_car : SimpleFunc (EuclideanSpace ℝ (Fin n × Fin 2)) (SchattenEnd ℂ K p hp.le))
    (hG_fin : ∀ g, ((G_car g).toContinuousLinearMap : K →ₗ[ℂ] K).HasFiniteRange) :
    let α : ℝ := Real.pi * θ / 2
    let r_min : ℝ := (1 / 2) * √((1 - Real.cos α) / 2)
    let C_real : ℝ := (2 * r_min ^ 2)⁻¹
    let μ := stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))
    let d (idx : Fin n × Fin 2) := ∫ g', (g' idx : ℂ) • G_car g' ∂μ
    √(∫ g, ‖∑ idx : Fin n × Fin 2, (g idx : ℂ) • d idx‖ ^ 2 ∂μ) ≤
      C_real * √(∫ g, ‖G_car g‖ ^ 2 ∂μ) := by
  classical
  intro α r_min C_real μ d
  let Ω := EuclideanSpace ℝ (Fin n × Fin 2)
  obtain ⟨hα, hr_min_pos⟩ := r_min_pos_skc hθ
  have hCreal_pos : 0 < C_real := inv_pos.2 (by positivity)
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := .conjExponent hp
  have hq : 1 ≤ q := hpq.symm.lt.le
  have hpq_inv : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
  let G : SimpleFunc Ω (K →L[ℂ] K) := G_car.map OperatorGauge.Carrier.toContinuousLinearMap
  have hG_fin' (g : Ω) : (G g : K →ₗ[ℂ] K).HasFiniteRange := by
    simpa [G, SimpleFunc.map_apply] using hG_fin g
  let P_real : Ω → SchattenEnd ℂ K p hp.le := fun g ↦ ∑ idx : Fin n × Fin 2, (g idx : ℂ) • d idx
  have hPreal_mem : MemLp P_real 2 μ :=
    sum_coord_memLp_skc (fun idx g ↦ (g idx : ℂ)) d (coord_memLp_skc n)
  set L_G : ℝ := √(∫ g, ‖G_car g‖ ^ 2 ∂μ)
  refine norm_L2_schatten_le_of_trace_pairing (hpq := hpq.symm) hPreal_mem
    (mul_nonneg hCreal_pos.le (Real.sqrt_nonneg _)) fun F_test ↦ ?_
  let F_car_map (B : K →L[ℂ] K) : SchattenEnd ℂ K q hq :=
    if hB : B ∈ F_test.1.range then
      ⟨B, mem_schatten_of_finiteRank q hq (by
        obtain ⟨g₀, rfl⟩ := SimpleFunc.mem_range.1 hB
        exact Module.Finite.iff_fg.2 (((mem_finiteRankSimpleFuncs_iff μ).1 F_test.2).2 g₀))⟩
    else 0
  let F_car : SimpleFunc Ω (SchattenEnd ℂ K q hq) := F_test.1.map F_car_map
  have hF_car_mem : MemLp F_car 2 μ := memLp_simpleFunc_stdGaussian_skc F_car
  have hF_car_clm (g : Ω) : (F_car g).toContinuousLinearMap = F_test.1 g := by
    simp only [F_car, SimpleFunc.map_apply, F_car_map, dite_eq_left (F_test.1.mem_range_self g)]
  set L_F : ℝ := √(∫ g, ((OperatorIdealFamily.schatten ℂ q hq).gauge (F_test.1 g)).toReal ^ 2 ∂μ)
  have hLF_car : √(∫ g, ‖F_car g‖ ^ 2 ∂μ) = L_F := by
    dsimp only [L_F]; congr 1
    exact integral_congr_ae (.of_forall fun g ↦ by
      dsimp only; rw [SchattenSpace.norm_def, hF_car_clm g])
  simp_rw [← hF_car_clm]
  rw [norm_integral_operatorTrace_symm_skc hp.le hq hpq_inv hPreal_mem hF_car_mem]
  let indG (A : K →L[ℂ] K) : Lp ℂ 2 μ :=
    (memLp_indicator_const 2 (G.measurableSet_fiber A).nullMeasurableSet (1 : ℂ)
      (Or.inr (measure_ne_top _ _))).toLp ((G ⁻¹' {A}).indicator fun _ ↦ (1 : ℂ))
  let indF (B : K →L[ℂ] K) : Lp ℂ 2 μ :=
    (memLp_indicator_const 2 (F_test.1.measurableSet_fiber B).nullMeasurableSet (1 : ℂ)
      (Or.inr (measure_ne_top _ _))).toLp ((F_test.1 ⁻¹' {B}).indicator fun _ ↦ (1 : ℂ))
  let γp := pisierLensCurve (1 / 2) α
  let γm := pisierLensCurve (-1 / 2) α
  let dγp := fun φ : ℝ ↦
    -(2 : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ)) /
      ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ 2
  let dγm := fun φ : ℝ ↦ -dγp φ
  let Ψ (w : ℂ) : ℂ :=
    ∑ B ∈ F_test.1.range, ∑ A ∈ G.range,
      ((adjoint B).comp A).operatorTrace * ⟪indF B, complexMehlerL2 (Fin n × Fin 2) w (indG A)⟫_ℂ
  have htc_BA' (B : K →L[ℂ] K) (hB : B ∈ F_test.1.range)
      (A : K →L[ℂ] K) (hA : A ∈ G.range) :
      (adjoint B).comp A ∈
        ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule := by
    obtain ⟨g₀, rfl⟩ := SimpleFunc.mem_range.1 hB
    obtain ⟨g₁, rfl⟩ := SimpleFunc.mem_range.1 hA
    exact adjoint_comp_mem_traceClass_of_holder one_le_two one_le_two (by norm_num)
      (mem_schatten_of_finiteRank 2 one_le_two
        (Module.Finite.iff_fg.2 (((mem_finiteRankSimpleFuncs_iff μ).1 F_test.2).2 g₀)))
      (mem_schatten_of_finiteRank 2 one_le_two (Module.Finite.iff_fg.2 (hG_fin' g₁)))
  let bK := (exists_hilbertBasis ℂ K).choose_spec.choose
  have hΨ_bound (ε : ℝ) (hε : |ε| ≤ 1 / 2) (φ : ℝ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
      ‖Ψ (pisierLensCurve ε α φ)‖ ≤ L_F * L_G := by
    let w := pisierLensCurve ε α φ
    obtain ⟨Hw, hHw_mem, hHw_clm⟩ :=
      PaperLib.exists_schattenEnd_memLp_complexMehlerSimpleFunc G hG_fin' w p hp.le
    have hΨ_eq : Ψ w = ∫ g, ((adjoint (F_car g).toContinuousLinearMap).comp
        (Hw g).toContinuousLinearMap).operatorTrace ∂μ := by
      have htr_ae :
          (fun g ↦ ((adjoint (F_car g).toContinuousLinearMap).comp
              (Hw g).toContinuousLinearMap).operatorTrace) =ᵐ[μ]
            fun g ↦ ∑ B ∈ F_test.1.range, ∑ A ∈ G.range,
              ((adjoint B).comp A).operatorTrace *
                (conj (indF B g) * complexMehlerL2 (Fin n × Fin 2) w (indG A) g) := by
        filter_upwards [(eventually_all_finset F_test.1.range).2 fun B _ ↦
          (memLp_indicator_const 2 (F_test.1.measurableSet_fiber B).nullMeasurableSet (1 : ℂ)
            (Or.inr (measure_ne_top _ _))).coeFn_toLp] with g hgF
        rw [hF_car_clm g, hHw_clm g]
        have hF_sum : adjoint (F_test.1 g) =
            ∑ B ∈ F_test.1.range, (conj (indF B g)) • adjoint B := by
          rw [Finset.sum_eq_single (F_test.1 g)]
          · rw [hgF _ (F_test.1.mem_range_self g), Set.indicator_of_mem rfl, map_one, one_smul]
          · intro B hB hne
            rw [hgF B hB, Set.indicator_of_notMem (show g ∉ F_test.1 ⁻¹' {B} from fun h ↦
              hne h.symm), map_zero, zero_smul]
          · intro h; exact absurd (F_test.1.mem_range_self g) h
        rw [PaperLib.complexMehlerSimpleFunc_def, hF_sum]
        have hexp :
            (∑ B ∈ F_test.1.range, (conj (indF B g)) • adjoint B).comp
                (∑ A ∈ G.range, (complexMehlerL2 (Fin n × Fin 2) w (indG A) g) • A) =
              ∑ B ∈ F_test.1.range, ∑ A ∈ G.range,
                (conj (indF B g) * complexMehlerL2 (Fin n × Fin 2) w (indG A) g) •
                  ((adjoint B).comp A) := by
          ext v
          simp only [sum_apply, smul_apply, comp_apply, map_sum, map_smul, Finset.smul_sum,
            smul_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun A _ ↦ by
            rw [mul_comm]
        rw [hexp, ContinuousLinearMap.operatorTrace_finset_sum]
        · refine Finset.sum_congr rfl fun B hB ↦ ?_
          rw [ContinuousLinearMap.operatorTrace_finset_sum]
          · exact Finset.sum_congr rfl fun A _ ↦ by
              rw [ContinuousLinearMap.operatorTrace_smul, mul_comm]
          · intro A hA
            exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
              (Submodule.smul_mem _ _ (htc_BA' B hB A hA)) bK
        · intro B hB
          exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
            (Submodule.sum_mem _ fun A hA ↦ Submodule.smul_mem _ _ (htc_BA' B hB A hA)) bK
      symm; rw [integral_congr_ae htr_ae]
      have hint_BA (B A : K →L[ℂ] K) :
          Integrable (fun g ↦ conj (indF B g) *
            complexMehlerL2 (Fin n × Fin 2) w (indG A) g) μ ∧
          ∫ g, conj (indF B g) * complexMehlerL2 (Fin n × Fin 2) w (indG A) g ∂μ =
            ⟪indF B, complexMehlerL2 (Fin n × Fin 2) w (indG A)⟫_ℂ := by
        have h1 := L2.integrable_inner (𝕜 := ℂ) (indF B)
          (complexMehlerL2 (Fin n × Fin 2) w (indG A))
        have heq (g : Ω) :
            conj (indF B g) * complexMehlerL2 (Fin n × Fin 2) w (indG A) g =
              ⟪indF B g, complexMehlerL2 (Fin n × Fin 2) w (indG A) g⟫_ℂ := by
          rw [RCLike.inner_apply]; ring
        simp_rw [heq]
        exact ⟨h1, (L2.inner_def (indF B) (complexMehlerL2 (Fin n × Fin 2) w (indG A))).symm⟩
      rw [integral_finsetSum _ fun B _ ↦
        integrable_finsetSum _ fun A _ ↦ (hint_BA B A).1.const_mul _]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [integral_finsetSum _ fun A _ ↦ (hint_BA B A).1.const_mul _]
      exact Finset.sum_congr rfl fun A _ ↦ by rw [integral_const_mul, (hint_BA B A).2]
    rw [hΨ_eq]
    refine (norm_integral_operatorTrace_le_L2 hp.le hq hpq_inv hF_car_mem hHw_mem).trans ?_
    rw [hLF_car]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    have h1 : ∫ g, ‖Hw g‖ ^ 2 ∂μ =
        ∫ g, ((OperatorIdealFamily.schatten ℂ p hp.le).gauge
          (PaperLib.complexMehlerSimpleFunc w G g)).toReal ^ 2 ∂μ :=
      integral_congr_ae (.of_forall fun g ↦ by dsimp only; rw [SchattenSpace.norm_def, hHw_clm g])
    have h2 : ∫ g, ((OperatorIdealFamily.schatten ℂ p hp.le).gauge (G g)).toReal ^ 2 ∂μ =
        ∫ g, ‖G_car g‖ ^ 2 ∂μ :=
      integral_congr_ae (.of_forall fun g ↦ by
        dsimp only [G]; rw [SimpleFunc.map_apply, ← SchattenSpace.norm_def])
    rw [h1]
    exact (PaperLib.L2_complexMehlerSimpleFunc_lens_le hp hp₀ hθ hp_θ hε hφ G hG_fin').trans_eq h2
  have hPreal_id :
      -(2 * (Real.pi : ℂ) * Complex.I) *
        ∫ g, ((adjoint (F_car g).toContinuousLinearMap).comp
          (P_real g).toContinuousLinearMap).operatorTrace ∂μ =
        (∫ φ in (0 : ℝ)..(Real.pi / 2), (γp φ ^ 2)⁻¹ * dγp φ * Ψ (γp φ)) +
          (∫ φ in (0 : ℝ)..(Real.pi / 2), (γm φ ^ 2)⁻¹ * dγm φ * Ψ (γm φ)) := by
    simp_rw [hF_car_clm]
    exact realChaos_id_simple_skc hp hα hr_min_pos
      (fun φ hφ ↦ ⟨(pisierLensCurve_bounds hα hφ).2.2.2.1, (pisierLensCurve_bounds hα hφ).2.2.2.2⟩)
      K n G hG_fin' F_test P_real d (fun idx ↦ rfl) (fun g ↦ rfl)
  have hpi2_nn : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hcont_bound (γ dγ : ℝ → ℂ) (ε : ℝ) (hε : |ε| ≤ 1 / 2)
      (hγ_eq : ∀ φ, γ φ = pisierLensCurve ε α φ)
      (hbd : ∀ φ ∈ Set.Icc 0 (Real.pi / 2), r_min ≤ ‖γ φ‖ ∧ ‖dγ φ‖ ≤ 1) :
      ‖∫ φ in (0 : ℝ)..(Real.pi / 2), (γ φ ^ 2)⁻¹ * dγ φ * Ψ (γ φ)‖ ≤
        ((r_min ^ 2)⁻¹ * (L_F * L_G)) * (Real.pi / 2) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (r_min ^ 2)⁻¹ * (L_F * L_G)) fun φ hφ ↦ ?_).trans_eq
      (by rw [sub_zero, abs_of_nonneg hpi2_nn])
    rw [Set.uIoc_of_le hpi2_nn] at hφ
    obtain ⟨hge, hdle⟩ := hbd φ ⟨hφ.1.le, hφ.2⟩
    rw [norm_mul, norm_mul, norm_inv, norm_pow]
    calc (‖γ φ‖ ^ 2)⁻¹ * ‖dγ φ‖ * ‖Ψ (γ φ)‖
        ≤ (r_min ^ 2)⁻¹ * 1 * (L_F * L_G) :=
          mul_le_mul
            (mul_le_mul (inv_anti₀ (sq_pos_of_pos hr_min_pos)
              (pow_le_pow_left₀ hr_min_pos.le hge 2)) hdle (norm_nonneg _) (by positivity))
            (hγ_eq φ ▸ hΨ_bound ε hε φ ⟨hφ.1.le, hφ.2⟩) (norm_nonneg _) (by positivity)
      _ = (r_min ^ 2)⁻¹ * (L_F * L_G) := by ring
  have hbd_p := hcont_bound γp dγp (1 / 2) (by norm_num) (fun _ ↦ rfl) fun φ hφ ↦
    ⟨(pisierLensCurve_bounds hα hφ).2.2.2.1, norm_deriv_pisierLensCurve_le hα hφ⟩
  have hbd_m := hcont_bound γm dγm (-1 / 2) (by norm_num) (fun _ ↦ rfl) fun φ hφ ↦ by
    have hneg : γm φ = -γp φ := by
      change pisierLensCurve (-1 / 2) α φ = -pisierLensCurve (1 / 2) α φ
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]; exact pisierLensCurve_neg (1 / 2) α φ
    rw [hneg, norm_neg, show dγm φ = -dγp φ from rfl, norm_neg]
    exact ⟨(pisierLensCurve_bounds hα hφ).2.2.2.1, norm_deriv_pisierLensCurve_le hα hφ⟩
  have hlhs :
      ‖-(2 * (Real.pi : ℂ) * Complex.I) *
          ∫ g, ((adjoint (F_car g).toContinuousLinearMap).comp
            (P_real g).toContinuousLinearMap).operatorTrace ∂μ‖ =
        (2 * Real.pi) * ‖∫ g, ((adjoint (F_car g).toContinuousLinearMap).comp
          (P_real g).toContinuousLinearMap).operatorTrace ∂μ‖ := by
    rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * Real.pi)
  rw [← hlhs, hPreal_id]
  refine ((norm_add_le _ _).trans (add_le_add hbd_p hbd_m)).trans_eq ?_
  dsimp only [C_real]; field_simp [hr_min_pos.ne']; ring

private lemma realChaos_bound_all_skc
    {p p₀ θ : ℝ} (hp : 1 < p) (hp₀ : 1 < p₀) (hθ : θ ∈ Set.Ioo 0 1)
    (hp_θ : 1 / p = (1 - θ) / p₀ + θ / 2)
    (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (n : ℕ) (F : EuclideanSpace ℝ (Fin n × Fin 2) → SchattenEnd ℂ K p hp.le)
    (hF : MemLp F 2 (stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2)))) :
    let α : ℝ := Real.pi * θ / 2
    let r_min : ℝ := (1 / 2) * √((1 - Real.cos α) / 2)
    let C_real : ℝ := (2 * r_min ^ 2)⁻¹
    let μ := stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))
    let d (idx : Fin n × Fin 2) := ∫ g', (g' idx : ℂ) • F g' ∂μ
    √(∫ g, ‖∑ idx : Fin n × Fin 2, (g idx : ℂ) • d idx‖ ^ 2 ∂μ) ≤
      C_real * √(∫ g, ‖F g‖ ^ 2 ∂μ) := by
  classical
  intro α r_min C_real μ d
  let Ω := EuclideanSpace ℝ (Fin n × Fin 2)
  obtain ⟨_, hr_min_pos⟩ := r_min_pos_skc hθ
  have hCreal_pos : 0 < C_real := inv_pos.2 (by positivity)
  have hcoord_sq (idx : Fin n × Fin 2) : ∫ g : Ω, ‖(g idx : ℂ)‖ ^ 2 ∂μ ≤ 1 := by
    have h1 : (fun g : Ω ↦ ‖(g idx : ℂ)‖ ^ 2) =ᵐ[μ]
        fun g : Ω ↦ ‖stdGaussianHermiteBasis (Fin n × Fin 2) (Pi.single idx 1) g‖ ^ 2 := by
      filter_upwards [PaperLib.coeFn_stdGaussianHermiteBasis_single idx] with g hg; rw [hg]
    rw [integral_congr_ae h1]
    have hn := (stdGaussianHermiteBasis (Fin n × Fin 2)).orthonormal.1 (Pi.single idx 1)
    have heLp : eLpNorm (stdGaussianHermiteBasis (Fin n × Fin 2) (Pi.single idx 1)) 2 μ = 1 := by
      rw [← Lp.eNorm_def, ← ofReal_norm, hn, ENNReal.ofReal_one]
    rw [eLpNorm_two_eq_ofReal_sqrt_skc (Lp.memLp _), ← ENNReal.ofReal_one] at heLp
    exact Real.sqrt_le_one.1 ((ENNReal.ofReal_le_ofReal_iff zero_le_one).1 heLp.le)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let N_idx : ℝ := (2 * n : ℝ) + 1
  let δ : ℝ := ε / (2 * (C_real + N_idx))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  obtain ⟨g₁, hg₁_err, _⟩ := hF.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofNat_ne_top
    (ENNReal.ofReal_pos.2 (half_pos hδ_pos)).ne'
  let S₁ : Finset (SchattenEnd ℂ K p hp.le) := g₁.range.filter (· ≠ 0)
  let δ_val (X : SchattenEnd ℂ K p hp.le) : ℝ :=
    (δ / 2) / ((S₁.card + 1 : ℕ) * ((μ (g₁ ⁻¹' {X})).toReal.sqrt + 1))
  have happrox (X : SchattenEnd ℂ K p hp.le) :
      ∃ R : SchattenEnd ℂ K p hp.le,
        Module.Finite ℂ (LinearMap.range (R.toContinuousLinearMap : K →ₗ[ℂ] K)) ∧
        (X ∈ S₁ → ‖X - R‖ < δ_val X) ∧ (X = 0 → R = 0) := by
    by_cases hX : X ∈ S₁
    · obtain ⟨R, hR_fin, hR_lt⟩ := X.exists_finiteRank_norm_sub_lt (by positivity : 0 < δ_val X)
      exact ⟨R, hR_fin, fun _ ↦ hR_lt, fun h0 ↦ absurd h0 (Finset.mem_filter.1 hX).2⟩
    · exact ⟨0, by
        rw [show LinearMap.range
          (((0 : SchattenEnd ℂ K p hp.le).toContinuousLinearMap) : K →ₗ[ℂ] K) = ⊥ by simp]
        infer_instance, fun h ↦ absurd h hX, fun _ ↦ rfl⟩
  choose approxR happroxR_fin happroxR_err happroxR_zero using happrox
  let g₀ : SimpleFunc Ω (SchattenEnd ℂ K p hp.le) := g₁.map approxR
  have hg₀_mem : MemLp g₀ 2 μ := memLp_simpleFunc_stdGaussian_skc g₀
  have hg₁_sub_g₀ : eLpNorm (⇑g₁ - ⇑g₀) 2 μ ≤ ENNReal.ofReal (δ / 2) := by
    have hfun_eq : (⇑g₁ - ⇑g₀ : Ω → SchattenEnd ℂ K p hp.le) =
        ∑ X ∈ S₁, (g₁ ⁻¹' {X}).indicator (fun _ ↦ X - approxR X) := by
      funext x; rw [Pi.sub_apply, SimpleFunc.map_apply, Finset.sum_apply]
      by_cases h0 : g₁ x = 0
      · rw [h0, happroxR_zero 0 rfl, sub_self]; symm
        exact Finset.sum_eq_zero fun X hX ↦ Set.indicator_of_notMem
          (show x ∉ g₁ ⁻¹' {X} from fun h ↦
            (Finset.mem_filter.1 hX).2 (by have : g₁ x = X := h; rw [← this, h0])) _
      · rw [Finset.sum_eq_single (g₁ x)]
        · rw [Set.indicator_of_mem rfl]
        · intro X _ hne
          exact Set.indicator_of_notMem (show x ∉ g₁ ⁻¹' {X} from fun h ↦ hne h.symm) _
        · intro hnot; exact (hnot (Finset.mem_filter.2 ⟨g₁.mem_range_self x, h0⟩)).elim
    rw [hfun_eq]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    calc ∑ X ∈ S₁, eLpNorm ((g₁ ⁻¹' {X}).indicator (fun _ ↦ X - approxR X)) 2 μ
        ≤ ∑ _X ∈ S₁, ENNReal.ofReal ((δ / 2) / (S₁.card + 1 : ℕ)) :=
          Finset.sum_le_sum fun X hX ↦ by
            rw [eLpNorm_indicator_const (g₁.measurableSet_fiber X).nullMeasurableSet
              two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat, ← ofReal_norm,
              show μ (g₁ ⁻¹' {X}) ^ (1 / (2 : ℝ)) = ENNReal.ofReal (μ (g₁ ⁻¹' {X})).toReal.sqrt by
                rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
                  (by positivity), ENNReal.ofReal_toReal (measure_lt_top _ _).ne],
              ← ENNReal.ofReal_mul (norm_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hden_pos : (0 : ℝ) < (μ (g₁ ⁻¹' {X})).toReal.sqrt + 1 := by positivity
            calc ‖X - approxR X‖ * (μ (g₁ ⁻¹' {X})).toReal.sqrt
                ≤ δ_val X * (μ (g₁ ⁻¹' {X})).toReal.sqrt :=
                  mul_le_mul_of_nonneg_right (happroxR_err X hX).le (Real.sqrt_nonneg _)
              _ = ((δ / 2) / (S₁.card + 1 : ℕ)) *
                    ((μ (g₁ ⁻¹' {X})).toReal.sqrt / ((μ (g₁ ⁻¹' {X})).toReal.sqrt + 1)) := by
                  dsimp only [δ_val]; field_simp [hden_pos.ne']
              _ ≤ _ := (mul_le_mul_of_nonneg_left ((div_le_one hden_pos).2 (by linarith))
                  (by positivity)).trans_eq (mul_one _)
      _ ≤ ENNReal.ofReal (δ / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (S₁.card : ℝ) * (δ / 2 / (S₁.card + 1 : ℕ))
              = (δ / 2) * ((S₁.card : ℝ) / ((S₁.card : ℝ) + 1)) := by push_cast; ring
            _ ≤ δ / 2 := (mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith))
                (by positivity)).trans_eq (mul_one _)
  have hF_sub_g₀ : √(∫ g, ‖(F - ⇑g₀) g‖ ^ 2 ∂μ) ≤ δ := by
    have heLp : eLpNorm (F - ⇑g₀) 2 μ ≤ ENNReal.ofReal δ := by
      rw [show (F - ⇑g₀ : Ω → _) = (F - ⇑g₁) + (⇑g₁ - ⇑g₀) by ext g; simp [sub_add_sub_cancel]]
      refine (eLpNorm_add_le one_le_two).trans ((add_le_add hg₁_err.le hg₁_sub_g₀).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rw [eLpNorm_two_eq_ofReal_sqrt_skc (hF.sub hg₀_mem)] at heLp
    exact (ENNReal.ofReal_le_ofReal_iff hδ_pos.le).1 heLp
  have hg₀_le_F : √(∫ g, ‖g₀ g‖ ^ 2 ∂μ) ≤ √(∫ g, ‖F g‖ ^ 2 ∂μ) + δ := by
    have heLp : eLpNorm g₀ 2 μ ≤ eLpNorm F 2 μ + eLpNorm (F - ⇑g₀) 2 μ := by
      conv_lhs => rw [show (⇑g₀ : Ω → _) = F - (F - ⇑g₀) by ext g; simp [sub_sub_cancel]]
      exact eLpNorm_sub_le one_le_two
    rw [eLpNorm_two_eq_ofReal_sqrt_skc hg₀_mem, eLpNorm_two_eq_ofReal_sqrt_skc hF,
      eLpNorm_two_eq_ofReal_sqrt_skc (hF.sub hg₀_mem),
      ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at heLp
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 heLp).trans (by linarith)
  let d₀ (idx : Fin n × Fin 2) := ∫ g', (g' idx : ℂ) • g₀ g' ∂μ
  have hd_diff (idx : Fin n × Fin 2) : ‖d idx - d₀ idx‖ ≤ δ := by
    have hintF : Integrable (fun g' ↦ (g' idx : ℂ) • F g') μ :=
      ((coord_memLp_skc n idx).norm.integrable_mul hF.norm).mono'
        ((coord_memLp_skc n idx).aestronglyMeasurable.smul hF.aestronglyMeasurable)
        (.of_forall fun _ ↦ (norm_smul _ _).le)
    have hint0 : Integrable (fun g' ↦ (g' idx : ℂ) • g₀ g') μ :=
      ((coord_memLp_skc n idx).norm.integrable_mul hg₀_mem.norm).mono'
        ((coord_memLp_skc n idx).aestronglyMeasurable.smul hg₀_mem.aestronglyMeasurable)
        (.of_forall fun _ ↦ (norm_smul _ _).le)
    have hsub : d idx - d₀ idx = ∫ g', (g' idx : ℂ) • (F g' - g₀ g') ∂μ := by
      dsimp only [d, d₀]; rw [← integral_sub hintF hint0]
      exact integral_congr_ae (.of_forall fun _ ↦ (smul_sub _ _ _).symm)
    rw [hsub]
    have hprod : Integrable (fun g' ↦ ‖(g' idx : ℂ)‖ * ‖(F - ⇑g₀) g'‖) μ :=
      (coord_memLp_skc n idx).norm.integrable_mul (hF.sub hg₀_mem).norm
    have h1 : Integrable (fun g' ↦ (δ * ‖(g' idx : ℂ)‖ ^ 2 + δ⁻¹ * ‖(F - ⇑g₀) g'‖ ^ 2) / 2) μ :=
      (((coord_memLp_skc n idx).integrable_norm_pow two_ne_zero |>.const_mul δ).add
        ((hF.sub hg₀_mem).integrable_norm_pow two_ne_zero |>.const_mul δ⁻¹)).div_const 2
    refine (norm_integral_le_integral_norm _).trans
      (((integral_mono (hintF.sub hint0 |>.congr (.of_forall fun _ ↦ (smul_sub _ _ _).symm)).norm
        hprod fun _ ↦ by rw [norm_smul]; rfl).trans
        (integral_mono hprod h1 fun g' ↦ ?_)).trans ?_)
    · rw [le_div_iff₀ two_pos]
      have hsq : 2 * δ * (‖(g' idx : ℂ)‖ * ‖(F - ⇑g₀) g'‖) ≤
          δ ^ 2 * ‖(g' idx : ℂ)‖ ^ 2 + ‖(F - ⇑g₀) g'‖ ^ 2 := by
        linarith [sq_nonneg (δ * ‖(g' idx : ℂ)‖ - ‖(F - ⇑g₀) g'‖)]
      calc ‖(g' idx : ℂ)‖ * ‖(F - ⇑g₀) g'‖ * 2
          = δ⁻¹ * (2 * δ * (‖(g' idx : ℂ)‖ * ‖(F - ⇑g₀) g'‖)) := by field_simp [hδ_pos.ne']
        _ ≤ δ⁻¹ * (δ ^ 2 * ‖(g' idx : ℂ)‖ ^ 2 + ‖(F - ⇑g₀) g'‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (inv_nonneg.2 hδ_pos.le)
        _ = δ * ‖(g' idx : ℂ)‖ ^ 2 + δ⁻¹ * ‖(F - ⇑g₀) g'‖ ^ 2 := by field_simp [hδ_pos.ne']
    · rw [integral_div, integral_add
        ((coord_memLp_skc n idx).integrable_norm_pow two_ne_zero |>.const_mul δ)
        ((hF.sub hg₀_mem).integrable_norm_pow two_ne_zero |>.const_mul δ⁻¹),
        integral_const_mul, integral_const_mul]
      have hF_sq : ∫ g', ‖(F - ⇑g₀) g'‖ ^ 2 ∂μ ≤ δ ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hF_sub_g₀ 2
        rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at this
      have hinv_le : δ⁻¹ * ∫ g', ‖(F - ⇑g₀) g'‖ ^ 2 ∂μ ≤ δ :=
        (mul_le_mul_of_nonneg_left hF_sq (inv_nonneg.2 hδ_pos.le)).trans_eq
          (by field_simp [hδ_pos.ne'])
      nlinarith [hcoord_sq idx]
  have hP_mem (v : Fin n × Fin 2 → SchattenEnd ℂ K p hp.le) :
      MemLp (fun g : Ω ↦ ∑ idx : Fin n × Fin 2, (g idx : ℂ) • v idx) 2 μ :=
    sum_coord_memLp_skc (fun idx g ↦ (g idx : ℂ)) v (coord_memLp_skc n)
  have hP_diff :
      √(∫ g, ‖∑ idx : Fin n × Fin 2, (g idx : ℂ) • (d idx - d₀ idx)‖ ^ 2 ∂μ) ≤ N_idx * δ := by
    have heLp :
        eLpNorm (fun g : Ω ↦ ∑ idx : Fin n × Fin 2, (g idx : ℂ) • (d idx - d₀ idx)) 2 μ ≤
          ENNReal.ofReal (N_idx * δ) := by
      rw [show (fun g : Ω ↦ ∑ idx : Fin n × Fin 2, (g idx : ℂ) • (d idx - d₀ idx)) =
          ∑ idx : Fin n × Fin 2, fun g : Ω ↦ (g idx : ℂ) • (d idx - d₀ idx) by
        funext g; simp only [Finset.sum_apply]]
      refine (eLpNorm_sum_le one_le_two).trans ?_
      calc ∑ idx : Fin n × Fin 2, eLpNorm (fun g : Ω ↦ (g idx : ℂ) • (d idx - d₀ idx)) 2 μ
          ≤ ∑ _idx : Fin n × Fin 2, ENNReal.ofReal δ := Finset.sum_le_sum fun idx _ ↦ by
              have hmem_idx : MemLp (fun g : Ω ↦ (g idx : ℂ) • (d idx - d₀ idx)) 2 μ :=
                ((ContinuousLinearMap.id ℂ ℂ).smulRight (d idx - d₀ idx)).comp_memLp'
                  (coord_memLp_skc n idx)
              rw [eLpNorm_two_eq_ofReal_sqrt_skc hmem_idx]
              refine ENNReal.ofReal_le_ofReal ?_
              simp_rw [norm_smul, mul_pow, integral_mul_const]
              rw [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _),
                Real.sqrt_sq (norm_nonneg _)]
              exact (mul_le_mul (Real.sqrt_le_one.2 (hcoord_sq idx)) (hd_diff idx)
                (norm_nonneg _) zero_le_one).trans_eq (one_mul δ)
        _ ≤ ENNReal.ofReal (N_idx * δ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (by dsimp only [N_idx]; push_cast; nlinarith)
    rw [eLpNorm_two_eq_ofReal_sqrt_skc (hP_mem _)] at heLp
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 heLp
  have htri :
      √(∫ g, ‖∑ idx : Fin n × Fin 2, (g idx : ℂ) • d idx‖ ^ 2 ∂μ) ≤
        √(∫ g, ‖∑ idx : Fin n × Fin 2, (g idx : ℂ) • d₀ idx‖ ^ 2 ∂μ) +
          √(∫ g, ‖∑ idx : Fin n × Fin 2, (g idx : ℂ) • (d idx - d₀ idx)‖ ^ 2 ∂μ) := by
    have heLp : eLpNorm (fun g : Ω ↦ ∑ idx : Fin n × Fin 2, (g idx : ℂ) • d idx) 2 μ ≤
        eLpNorm (fun g : Ω ↦ ∑ idx : Fin n × Fin 2, (g idx : ℂ) • d₀ idx) 2 μ +
          eLpNorm (fun g : Ω ↦ ∑ idx : Fin n × Fin 2, (g idx : ℂ) • (d idx - d₀ idx)) 2 μ := by
      rw [show (fun g : Ω ↦ ∑ idx : Fin n × Fin 2, (g idx : ℂ) • d idx) =
          (fun g : Ω ↦ ∑ idx : Fin n × Fin 2, (g idx : ℂ) • d₀ idx) +
            fun g : Ω ↦ ∑ idx : Fin n × Fin 2, (g idx : ℂ) • (d idx - d₀ idx) by
        funext g; rw [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun idx _ ↦ by rw [← smul_add, add_sub_cancel]]
      exact eLpNorm_add_le one_le_two
    rw [eLpNorm_two_eq_ofReal_sqrt_skc (hP_mem _), eLpNorm_two_eq_ofReal_sqrt_skc (hP_mem _),
      eLpNorm_two_eq_ofReal_sqrt_skc (hP_mem _),
      ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at heLp
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 heLp
  have hsimple_g₀ := realChaos_bound_simple_skc hp hp₀ hθ hp_θ K n g₀ fun g ↦
    LinearMap.hasFiniteRange_iff_range.2 (Module.Finite.iff_fg.1 (happroxR_fin (g₁ g)))
  have herr_sum : (C_real + N_idx) * δ ≤ ε := by
    dsimp only [δ]
    have h1 : (C_real + N_idx) * (ε / (2 * (C_real + N_idx))) = ε / 2 := by
      field_simp [(show 0 < C_real + N_idx by positivity).ne']
    linarith
  calc √(∫ g, ‖∑ idx : Fin n × Fin 2, (g idx : ℂ) • d idx‖ ^ 2 ∂μ)
      ≤ C_real * (√(∫ g, ‖F g‖ ^ 2 ∂μ) + δ) + N_idx * δ :=
        htri.trans (add_le_add (hsimple_g₀.trans
          (mul_le_mul_of_nonneg_left hg₀_le_F hCreal_pos.le)) hP_diff)
    _ = C_real * √(∫ g, ‖F g‖ ^ 2 ∂μ) + (C_real + N_idx) * δ := by ring
    _ ≤ C_real * √(∫ g, ‖F g‖ ^ 2 ∂μ) + ε := add_le_add le_rfl herr_sum

/-- **Pisier's Theorem:** for every `1 < p < ∞`, there exists a constant `K_p > 0` depending
**only** on `p` (uniform across all complete complex Hilbert spaces `K`) such that
`SchattenEnd ℂ K p hp.le` has Gaussian `K`-convexity with constant `K_p`. -/
theorem schatten_hasGaussianKConvexity {p : ℝ} (hp : 1 < p) :
    ∃ K_p > 0, ∀ (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
      HasGaussianKConvexity (SchattenEnd ℂ K p hp.le) K_p := by
  have hex_interp : ∃ (p₀ θ : ℝ), 1 < p₀ ∧ θ ∈ Set.Ioo 0 1 ∧ 1 / p = (1 - θ) / p₀ + θ / 2 := by
    rcases lt_trichotomy p 2 with hp_lt | rfl | hp_gt
    · let p₀ : ℝ := (1 + p) / 2
      have hp₀ : 1 < p₀ := by dsimp only [p₀]; linarith
      have hp₀_lt : p₀ < p := by dsimp only [p₀]; linarith
      have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
      have hp_pos : 0 < p := zero_lt_one.trans hp
      have hden_pos : 0 < 1 / p₀ - 1 / 2 :=
        sub_pos.2 (one_div_lt_one_div_of_lt hp₀_pos (hp₀_lt.trans hp_lt))
      have h2p₀ : 2 - p₀ ≠ 0 := by linarith [hp₀_lt.trans hp_lt]
      let θ : ℝ := (1 / p₀ - 1 / p) / (1 / p₀ - 1 / 2)
      refine ⟨p₀, θ, hp₀, ⟨div_pos (sub_pos.2 (one_div_lt_one_div_of_lt hp₀_pos hp₀_lt)) hden_pos,
        (div_lt_one hden_pos).2 (sub_lt_sub_left (one_div_lt_one_div_of_lt hp_pos hp_lt) _)⟩, ?_⟩
      dsimp only [θ]; field_simp [hden_pos.ne', hp₀_pos.ne', hp_pos.ne', h2p₀]; ring
    · exact ⟨2, 1 / 2, one_lt_two, ⟨by norm_num, by norm_num⟩, by norm_num⟩
    · let p₀ : ℝ := 2 * p
      have hp₀ : 1 < p₀ := by dsimp only [p₀]; linarith
      have hp_lt_p₀ : p < p₀ := by dsimp only [p₀]; linarith
      have hp_pos : 0 < p := zero_lt_one.trans hp
      have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
      have hden_pos : 0 < 1 / 2 - 1 / p₀ :=
        sub_pos.2 (one_div_lt_one_div_of_lt two_pos (hp_gt.trans hp_lt_p₀))
      have hp₀2 : p₀ - 2 ≠ 0 := by linarith [hp_gt.trans hp_lt_p₀]
      let θ : ℝ := (1 / p - 1 / p₀) / (1 / 2 - 1 / p₀)
      refine ⟨p₀, θ, hp₀, ⟨div_pos (sub_pos.2 (one_div_lt_one_div_of_lt hp_pos hp_lt_p₀)) hden_pos,
        (div_lt_one hden_pos).2 (sub_lt_sub_right (one_div_lt_one_div_of_lt two_pos hp_gt) _)⟩, ?_⟩
      dsimp only [θ]; field_simp [hden_pos.ne', hp₀_pos.ne', hp_pos.ne', hp₀2]; ring
  obtain ⟨p₀, θ, hp₀, hθ, hp_θ⟩ := hex_interp
  let α : ℝ := Real.pi * θ / 2
  let r_min : ℝ := (1 / 2) * √((1 - Real.cos α) / 2)
  have hr_min_pos : 0 < r_min := (r_min_pos_skc hθ).2
  let C_real : ℝ := (2 * r_min ^ 2)⁻¹
  refine ⟨2 * C_real, by positivity, fun K _ _ _ ↦ ?_⟩
  rw [hasGaussianKConvexity_def]
  refine ⟨by positivity, fun n F hF ↦ ?_⟩
  classical
  let Ω := EuclideanSpace ℝ (Fin n × Fin 2)
  let μ := stdGaussian Ω
  let flip1 : Ω ≃ₗᵢ[ℝ] Ω :=
    { toFun g := WithLp.toLp 2 fun idx : Fin n × Fin 2 ↦
        if idx.2 = 0 then g (idx.1, 0) else -g (idx.1, 1)
      invFun g := WithLp.toLp 2 fun idx : Fin n × Fin 2 ↦
        if idx.2 = 0 then g (idx.1, 0) else -g (idx.1, 1)
      map_add' x y := by
        ext idx
        change (if idx.2 = 0 then x (idx.1, 0) + y (idx.1, 0) else -(x (idx.1, 1) + y (idx.1, 1))) =
          (if idx.2 = 0 then x (idx.1, 0) else -x (idx.1, 1)) +
            (if idx.2 = 0 then y (idx.1, 0) else -y (idx.1, 1))
        split_ifs <;> ring
      map_smul' r x := by
        ext idx
        change (if idx.2 = 0 then r * x (idx.1, 0) else -(r * x (idx.1, 1))) =
          r * (if idx.2 = 0 then x (idx.1, 0) else -x (idx.1, 1))
        split_ifs <;> ring
      left_inv x := by ext ⟨_, k⟩; fin_cases k <;> simp
      right_inv x := by ext ⟨_, k⟩; fin_cases k <;> simp
      norm_map' _ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
        exact Finset.sum_congr rfl fun ⟨_, k⟩ _ ↦ by fin_cases k <;> simp }
  let swap01 : Ω ≃ₗᵢ[ℝ] Ω :=
    { toFun g := WithLp.toLp 2 fun idx : Fin n × Fin 2 ↦
        if idx.2 = 0 then g (idx.1, 1) else g (idx.1, 0)
      invFun g := WithLp.toLp 2 fun idx : Fin n × Fin 2 ↦
        if idx.2 = 0 then g (idx.1, 1) else g (idx.1, 0)
      map_add' x y := by
        ext idx
        change (if idx.2 = 0 then x (idx.1, 1) + y (idx.1, 1) else x (idx.1, 0) + y (idx.1, 0)) =
          (if idx.2 = 0 then x (idx.1, 1) else x (idx.1, 0)) +
            (if idx.2 = 0 then y (idx.1, 1) else y (idx.1, 0))
        split_ifs <;> rfl
      map_smul' r x := by
        ext idx
        change (if idx.2 = 0 then r * x (idx.1, 1) else r * x (idx.1, 0)) =
          r * (if idx.2 = 0 then x (idx.1, 1) else x (idx.1, 0))
        split_ifs <;> rfl
      left_inv x := by ext ⟨_, k⟩; fin_cases k <;> simp
      right_inv x := by ext ⟨_, k⟩; fin_cases k <;> simp
      norm_map' _ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [add_comm] }
  have hmp_isom (U : Ω ≃ₗᵢ[ℝ] Ω) : MeasurePreserving U μ μ := by
    refine ⟨U.continuous.measurable, ?_⟩
    apply Measure.ext_of_charFun; funext z
    rw [charFun_eq_charFunDual_toDualMap, charFun_eq_charFunDual_toDualMap]
    change charFunDual (μ.map U.toContinuousLinearMap) (InnerProductSpace.toDualMap ℝ Ω z) = _
    rw [charFunDual_map]
    have hcomp : (InnerProductSpace.toDualMap ℝ Ω z).comp U.toContinuousLinearMap =
        innerSL ℝ (U.symm z) := by
      ext w; change ⟪z, U w⟫_ℝ = ⟪U.symm z, w⟫_ℝ
      simpa only [LinearIsometryEquiv.apply_symm_apply] using U.inner_map_map (U.symm z) w
    rw [hcomp, charFunDual_stdGaussian, charFunDual_stdGaussian]; simp [U.symm.norm_map]
  let d0 (j : Fin n) : SchattenEnd ℂ K p hp.le := ∫ g', (g' (j, 0) : ℂ) • F g' ∂μ
  let d1 (j : Fin n) : SchattenEnd ℂ K p hp.le := ∫ g', (g' (j, 1) : ℂ) • F g' ∂μ
  let P_all : Ω → SchattenEnd ℂ K p hp.le :=
    fun g ↦ ∑ idx : Fin n × Fin 2, (g idx : ℂ) • ∫ g', (g' idx : ℂ) • F g' ∂μ
  have hPall_mem : MemLp P_all 2 μ := sum_coord_memLp_skc (fun idx g ↦ (g idx : ℂ)) _
    (coord_memLp_skc n)
  have hreal_to_circ (v : Fin n → SchattenEnd ℂ K p hp.le) :
      complexGaussianSecondMoment v ≤
        √2 * √(∫ g, ‖∑ j : Fin n, (g (j, 0) : ℂ) • v j‖ ^ 2 ∂μ) := by
    let S0 : Ω → SchattenEnd ℂ K p hp.le := fun g ↦ ∑ j : Fin n, (g (j, 0) : ℂ) • v j
    let S1 : Ω → SchattenEnd ℂ K p hp.le := fun g ↦ ∑ j : Fin n, (g (j, 1) : ℂ) • v j
    have hS0_mem : MemLp S0 2 μ :=
      sum_coord_memLp_skc (fun j g ↦ (g (j, 0) : ℂ)) v fun j ↦ coord_memLp_skc n (j, 0)
    have hS1_eLp : eLpNorm S1 2 μ = eLpNorm S0 2 μ := by
      rw [show S1 = S0 ∘ swap01 by funext g; exact Finset.sum_congr rfl fun _ _ ↦ by simp [swap01]]
      exact eLpNorm_comp_measurePreserving hS0_mem.aestronglyMeasurable (hmp_isom swap01)
    have hcirc_decomp :
        (fun g : Ω ↦ ∑ j : Fin n, circGauss g j • v j) =
          ((1 / √2 : ℝ) : ℂ) • S0 + (Complex.I / √2) • S1 := by
      funext g
      simp only [Pi.add_apply, Pi.smul_apply, S0, S1, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [circGauss_def, smul_smul, smul_smul, ← add_smul]; congr 1; push_cast; ring
    have heLp : eLpNorm (fun g : Ω ↦ ∑ j : Fin n, circGauss g j • v j) 2 μ ≤
        ENNReal.ofReal (√2 * √(∫ g, ‖S0 g‖ ^ 2 ∂μ)) := by
      rw [hcirc_decomp]
      refine (eLpNorm_add_le one_le_two).trans ?_
      have hS0_nrm :
          eLpNorm (((1 / √2 : ℝ) : ℂ) • S0) 2 μ =
            ENNReal.ofReal (1 / √2 * √(∫ g, ‖S0 g‖ ^ 2 ∂μ)) := by
        rw [eLpNorm_const_smul, eLpNorm_two_eq_ofReal_sqrt_skc hS0_mem, ← ofReal_norm,
          Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
      have hS1_nrm :
          eLpNorm ((Complex.I / √2) • S1) 2 μ =
            ENNReal.ofReal (1 / √2 * √(∫ g, ‖S0 g‖ ^ 2 ∂μ)) := by
        rw [eLpNorm_const_smul, hS1_eLp, eLpNorm_two_eq_ofReal_sqrt_skc hS0_mem, ← ofReal_norm,
          norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
      rw [hS0_nrm, hS1_nrm, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      have h2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
      field_simp [(Real.sqrt_pos.2 two_pos).ne']; rw [h2]; ring
    rw [eLpNorm_two_eq_ofReal_sqrt_skc (memLp_circGauss_sum_skc v)] at heLp
    rw [complexGaussianSecondMoment_eq_sqrt_L2_skc]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 heLp
  have havg_bound {U₁ U₂ : Ω → Ω} (hU₁ : MeasurePreserving U₁ μ μ) (hU₂ : MeasurePreserving U₂ μ μ)
      (v : Fin n → SchattenEnd ℂ K p hp.le)
      (hsplit : (fun g : Ω ↦ ∑ j : Fin n, (g (j, 0) : ℂ) • v j) =
        ((1 / 2 : ℝ) : ℂ) • (P_all ∘ U₁) + ((1 / 2 : ℝ) : ℂ) • (P_all ∘ U₂)) :
      √(∫ g, ‖∑ j : Fin n, (g (j, 0) : ℂ) • v j‖ ^ 2 ∂μ) ≤ √(∫ g, ‖P_all g‖ ^ 2 ∂μ) := by
    have hS0_mem : MemLp (fun g : Ω ↦ ∑ j : Fin n, (g (j, 0) : ℂ) • v j) 2 μ :=
      sum_coord_memLp_skc (fun j g ↦ (g (j, 0) : ℂ)) v fun j ↦ coord_memLp_skc n (j, 0)
    have heLp :
        eLpNorm (fun g : Ω ↦ ∑ j : Fin n, (g (j, 0) : ℂ) • v j) 2 μ ≤ eLpNorm P_all 2 μ := by
      rw [hsplit]
      refine (eLpNorm_add_le one_le_two).trans ?_
      rw [eLpNorm_const_smul, eLpNorm_const_smul,
        eLpNorm_comp_measurePreserving hPall_mem.aestronglyMeasurable hU₁,
        eLpNorm_comp_measurePreserving hPall_mem.aestronglyMeasurable hU₂,
        ← add_mul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      norm_num
    rw [eLpNorm_two_eq_ofReal_sqrt_skc hS0_mem, eLpNorm_two_eq_ofReal_sqrt_skc hPall_mem] at heLp
    exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 heLp
  have hP_all_expand (g : Ω) :
      P_all g = ∑ j : Fin n, ((g (j, 0) : ℂ) • d0 j + (g (j, 1) : ℂ) • d1 j) := by
    dsimp only [P_all, d0, d1]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ ↦ Fin.sum_univ_two _
  have hflip1_0 (g : Ω) (j : Fin n) : flip1 g (j, 0) = g (j, 0) := rfl
  have hflip1_1 (g : Ω) (j : Fin n) : flip1 g (j, 1) = -g (j, 1) := rfl
  have hswap01_0 (g : Ω) (j : Fin n) : swap01 g (j, 0) = g (j, 1) := rfl
  have hswap01_1 (g : Ω) (j : Fin n) : swap01 g (j, 1) = g (j, 0) := rfl
  have hd0_bound : √(∫ g, ‖∑ j : Fin n, (g (j, 0) : ℂ) • d0 j‖ ^ 2 ∂μ) ≤
      √(∫ g, ‖P_all g‖ ^ 2 ∂μ) :=
    havg_bound (MeasurePreserving.id μ) (hmp_isom flip1) d0 <| by
      funext g
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Function.comp_apply, Function.comp_apply,
        id_eq, hP_all_expand g, hP_all_expand (flip1 g), Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hflip1_0, hflip1_1, Complex.ofReal_neg, neg_smul, smul_add, smul_add, smul_neg,
        add_add_add_comm, add_neg_cancel, add_zero, ← add_smul, smul_smul]
      norm_num
  have hd1_bound : √(∫ g, ‖∑ j : Fin n, (g (j, 0) : ℂ) • d1 j‖ ^ 2 ∂μ) ≤
      √(∫ g, ‖P_all g‖ ^ 2 ∂μ) := by
    have hneg_mem : MeasurePreserving ((-1 : ℝ) • · : Ω → Ω) μ μ := by
      let negIsom : Ω ≃ₗᵢ[ℝ] Ω :=
        { toFun g := -g, invFun g := -g, map_add' _ _ := neg_add _ _,
          map_smul' _ _ := (smul_neg _ _).symm, left_inv := neg_neg, right_inv := neg_neg,
          norm_map' := norm_neg }
      simpa [negIsom] using hmp_isom negIsom
    refine havg_bound (hmp_isom swap01) (hneg_mem.comp ((hmp_isom flip1).comp (hmp_isom swap01)))
      d1 ?_
    funext g
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Function.comp_apply, Function.comp_apply,
      Function.comp_apply, Function.comp_apply, hP_all_expand (swap01 g),
      hP_all_expand ((-1 : ℝ) • flip1 (swap01 g)), Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0 : ((-1 : ℝ) • flip1 (swap01 g)) (j, 0) = -g (j, 1) := by
      change (-1 : ℝ) * flip1 (swap01 g) (j, 0) = _; rw [hflip1_0, hswap01_0]; ring
    have h1 : ((-1 : ℝ) • flip1 (swap01 g)) (j, 1) = g (j, 0) := by
      change (-1 : ℝ) * flip1 (swap01 g) (j, 1) = _; rw [hflip1_1, hswap01_1]; ring
    rw [hswap01_0, hswap01_1, h0, h1, Complex.ofReal_neg, neg_smul, smul_add, smul_add, smul_neg,
      add_add_add_comm, add_neg_cancel, zero_add, ← add_smul, smul_smul]
    norm_num
  have hPreal_all := realChaos_bound_all_skc hp hp₀ hθ hp_θ K n F hF
  let c (j : Fin n) : SchattenEnd ℂ K p hp.le := ∫ g', conj (circGauss g' j) • F g' ∂μ
  have hc_eq : c = ((1 / √2 : ℝ) : ℂ) • d0 + (-Complex.I / √2) • d1 := by
    funext j; simp only [c, Pi.add_apply, Pi.smul_apply, d0, d1]
    have hint (k : Fin 2) : Integrable (fun g' ↦ (g' (j, k) : ℂ) • F g') μ :=
      ((coord_memLp_skc n (j, k)).norm.integrable_mul hF.norm).mono'
        ((coord_memLp_skc n (j, k)).aestronglyMeasurable.smul hF.aestronglyMeasurable)
        (.of_forall fun _ ↦ (norm_smul _ _).le)
    have h0_int : Integrable (fun g' : Ω ↦ ((1 / √2 : ℝ) : ℂ) • ((g' (j, 0) : ℂ) • F g')) μ :=
      (hint 0).smul (((1 / √2 : ℝ) : ℂ))
    have h1_int : Integrable (fun g' : Ω ↦ (-Complex.I / √2) • ((g' (j, 1) : ℂ) • F g')) μ :=
      (hint 1).smul (-Complex.I / √2)
    rw [← integral_smul, ← integral_smul, ← integral_add h0_int h1_int]
    refine integral_congr_ae (.of_forall fun g' ↦ ?_)
    dsimp only
    rw [circGauss_def, smul_smul, smul_smul, ← add_smul]; congr 1
    simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  calc complexGaussianSecondMoment c
      = complexGaussianSecondMoment (((1 / √2 : ℝ) : ℂ) • d0 + (-Complex.I / √2) • d1) := by
        rw [← hc_eq]
    _ ≤ complexGaussianSecondMoment (((1 / √2 : ℝ) : ℂ) • d0) +
          complexGaussianSecondMoment ((-Complex.I / √2) • d1) :=
        complexGaussianSecondMoment_add_le _ _
    _ = (1 / √2) * complexGaussianSecondMoment d0 +
          (1 / √2) * complexGaussianSecondMoment d1 := by
        rw [show complexGaussianSecondMoment (((1 / √2 : ℝ) : ℂ) • d0) =
              ‖((1 / √2 : ℝ) : ℂ)‖ * complexGaussianSecondMoment d0 from
              complexGaussianSecondMoment_smul _ _,
          show complexGaussianSecondMoment ((-Complex.I / √2) • d1) =
              ‖(-Complex.I / √2 : ℂ)‖ * complexGaussianSecondMoment d1 from
              complexGaussianSecondMoment_smul _ _,
          Complex.norm_real, Real.norm_of_nonneg (by positivity),
          norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
    _ ≤ (1 / √2) * (√2 * √(∫ g, ‖P_all g‖ ^ 2 ∂μ)) +
          (1 / √2) * (√2 * √(∫ g, ‖P_all g‖ ^ 2 ∂μ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            ((hreal_to_circ d0).trans (mul_le_mul_of_nonneg_left hd0_bound (by positivity)))
            (by positivity))
          (mul_le_mul_of_nonneg_left
            ((hreal_to_circ d1).trans (mul_le_mul_of_nonneg_left hd1_bound (by positivity)))
            (by positivity))
    _ = 2 * √(∫ g, ‖P_all g‖ ^ 2 ∂μ) := by field_simp [(Real.sqrt_pos.2 two_pos).ne']; ring
    _ ≤ (2 * C_real) * √(∫ g, ‖F g‖ ^ 2 ∂μ) := by
        linarith [mul_le_mul_of_nonneg_left hPreal_all two_pos.le]

end PisierSchattenKConvexity

end TauCeti
