/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.EmpiricalProcess.Bracketing

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.Probability.Independence.InfinitePi

/-!
# Uniform Law of Large Numbers for Dominated Convex Random Integrands

Shapiro's Uniform Law of Large Numbers (ULLN) for random integrands `F : E → Ξ → ℝ` that are
convex in `x ∈ E` on an open domain `U` and dominated by an integrable envelope `G ∈ L¹(P)`,
proved unconditionally under standard Lean axioms:

1. **Uniform Lipschitz envelope (`ProbabilityTheory.exists_convex_lipschitz_envelope`)**: on any
   compact subset `K ⊆ U` of an open set `U ⊆ E` in a finite-dimensional real inner product space,
   convexity of `x ↦ F x a` on `U` together with `∀ x ∈ U, ∀ a, |F x a| ≤ G a` forces a
   deterministic constant `L > 0` (`L = 2 / δ`) such that
   `|F x a - F y a| ≤ (L * G a) * dist x y` for all `x, y ∈ K` and `a : Ξ`.
2. **Expectation regularity**: `ConvexOn ℝ U (fun x ↦ ∫ a, F x a ∂P)` and continuity on `U`
   (`ProbabilityTheory.continuousOn_integral_of_dominated_convex`).
3. **Convex ULLN (`ProbabilityTheory.isGlivenkoCantelliAlong_of_convex_dominated`)**: finite
   $L^1(P)$-bracketing entropy at every scale `ε > 0`, Glivenko–Cantelli convergence along every
   pairwise independent sequence `X : ℕ → Ω → Ξ` with common law `P`, canonical product-space
   ULLN on `P^{⊗ℕ}`, and explicit `sSup` pointwise uniform convergence on nonempty compact
   subsets `K ⊆ U`.
4. **Nontrivial witnesses**: positive witness `F x a = |x - a|` on `[-1, 1] ⊆ (-2, 2)` and
   non-dominated failure witness.

## Main results

* `ProbabilityTheory.exists_convex_lipschitz_envelope`: uniform deterministic Lipschitz factor on
  compact subsets of an open domain for dominated convex random integrands.
* `ProbabilityTheory.convexOn_integral_of_convexOn`,
  `ProbabilityTheory.continuousOn_integral_of_dominated_convex`: convexity and local Lipschitz
  continuity of the expectation functional on open domains.
* `ProbabilityTheory.bracketingNumber_image_lt_top_of_convex_dominated`,
  `ProbabilityTheory.isGlivenkoCantelliAlong_of_convex_dominated`,
  `ProbabilityTheory.isGlivenkoCantelli_of_convex_dominated`,
  `ProbabilityTheory.ae_tendsto_iSup_empirical_sub_integral_of_convex_dominated`,
  `ProbabilityTheory.ae_tendsto_iSup_empirical_sub_integral_infinitePi_of_convex_dominated`:
  finite $L^1(P)$-bracketing entropy and Shapiro's convex uniform strong law of large numbers.
* `ProbabilityTheory.exists_nontrivial_convexUniformLaw_witness`,
  `ProbabilityTheory.exists_convexUniformLaw_non_dominated_witness`: nontrivial positive and
  integrability-sharpness witnesses.

## References

* A. Shapiro, *Asymptotic properties of statistical estimators in stochastic programming*,
  Ann. Statist. **17** (1989), 841–858, doi:10.1214/aos/1176347146.
* A. Shapiro, D. Dentcheva, and A. Ruszczyński, *Lectures on Stochastic Programming: Modeling and
  Theory* (2nd ed.), SIAM (2014), Theorem 7.48, doi:10.1137/1.9781611973433.
* R. T. Rockafellar, *Convex Analysis*, Princeton Univ. Press (1970),
  doi:10.1515/9781400873173.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, Springer
  (1996), doi:10.1007/978-1-4757-2545-2.
* A. Wald, *Note on the consistency of the maximum likelihood estimate*, Ann. Math. Statistics
  **20** (1949), 595–601, doi:10.1214/aoms/1177729952.

## Tags

empirical process, Glivenko-Cantelli, uniform law of large numbers, convex integrand, bracketing
-/

public section

open Filter MeasureTheory Set Topology
open scoped ProbabilityTheory

namespace ProbabilityTheory

section UniformLipschitz

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Uniform Lipschitz envelope from convexity and pointwise domination**: if `U ⊆ E` is open,
`K ⊆ U` is compact, `x ↦ F x a` is convex on `U` for each `a`, and `|F x a| ≤ G a` on `U`,
then there exists `L > 0` such that `|F x a - F y a| ≤ (L * G a) * dist x y` for all
`x, y ∈ K` and `a : Ξ`. -/
theorem exists_convex_lipschitz_envelope {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {F : E → Ξ → ℝ} {G : Ξ → ℝ}
    (hconv : ∀ a : Ξ, ConvexOn ℝ U (fun x ↦ F x a))
    (hdom : ∀ x ∈ U, ∀ a : Ξ, |F x a| ≤ G a) :
    ∃ L > (0 : ℝ), ∀ x ∈ K, ∀ y ∈ K, ∀ a : Ξ,
      |F x a - F y a| ≤ (L * G a) * dist x y := by
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨2 / δ, by positivity, fun x hx y hy a ↦ ?_⟩
  have hsub_le : ∀ u ∈ K, ∀ v ∈ K, F u a - F v a ≤ (2 / δ * G a) * dist u v := fun u hu v hv ↦ by
    obtain ⟨p, hp⟩ := (hconv a).exists_forall_add_inner_le hU (hKU hu)
    have hball : Metric.closedBall u δ ⊆ U :=
      (Metric.closedBall_subset_cthickening hu δ).trans hKδ
    have hnorm : δ * ‖p‖ ≤ 2 * G a :=
      TauCeti.mul_norm_le_of_forall_add_inner_le hδ.le hball
        (fun z hz ↦ hdom z (hball hz) a) hp
    have hp_le : ‖p‖ ≤ (2 / δ) * G a := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith
    have hsup := hp v (hKU hv)
    have hinner : F u a - F v a ≤ inner ℝ (u - v) p := by
      have hlin := inner_neg_left (𝕜 := ℝ) (v - u) p
      rw [neg_sub] at hlin
      linarith
    have hcs : inner ℝ (u - v) p ≤ dist u v * ‖p‖ := by
      rw [dist_eq_norm]
      exact real_inner_le_norm (u - v) p
    have hmul : dist u v * ‖p‖ ≤ dist u v * ((2 / δ) * G a) :=
      mul_le_mul_of_nonneg_left hp_le dist_nonneg
    have hle : F u a - F v a ≤ dist u v * ((2 / δ) * G a) := hinner.trans (hcs.trans hmul)
    linarith
  exact abs_sub_le_iff.2 ⟨hsub_le x hx y hy, by
    simpa only [dist_comm y x] using hsub_le y hy x hx⟩

end UniformLipschitz

section ExpectationRegularity

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ξ]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem integrable_of_abs_le_on {P : Measure Ξ} {S U : Set E} (hSU : S ⊆ U)
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hmeas : ∀ x ∈ S, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ x ∈ U, ∀ a : Ξ, |F x a| ≤ G a) :
    ∀ x ∈ S, Integrable (fun a ↦ F x a) P := fun x hx ↦
  hG_int.mono' (hmeas x hx).aestronglyMeasurable
    (ae_of_all P fun a ↦ by simpa only [Real.norm_eq_abs] using hdom x (hSU hx) a)

/-- Convexity of the integral `x ↦ ∫ a, F x a ∂P` on a convex set `U` when each `F (·, a)` is
convex on `U` and `P`-integrable at every `x ∈ U`. -/
theorem convexOn_integral_of_convexOn {P : Measure Ξ} {U : Set E} (hU : Convex ℝ U)
    {F : E → Ξ → ℝ} (hconv : ∀ a : Ξ, ConvexOn ℝ U (fun x ↦ F x a))
    (hint : ∀ x ∈ U, Integrable (fun a ↦ F x a) P) :
    ConvexOn ℝ U (fun x ↦ ∫ a, F x a ∂P) := by
  refine ⟨hU, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmem : a • x + b • y ∈ U := hU hx hy ha hb hab
  have hcomb : (fun ξ ↦ F (a • x + b • y) ξ) ≤
      (fun ξ ↦ a * F x ξ + b * F y ξ) := fun ξ ↦ by
    simpa [smul_eq_mul] using (hconv ξ).2 hx hy ha hb hab
  have hint_rhs : Integrable (fun ξ ↦ a * F x ξ + b * F y ξ) P :=
    ((hint x hx).const_mul a).add ((hint y hy).const_mul b)
  calc ∫ ξ, F (a • x + b • y) ξ ∂P
      ≤ ∫ ξ, (a * F x ξ + b * F y ξ) ∂P := integral_mono (hint _ hmem) hint_rhs hcomb
    _ = a * (∫ ξ, F x ξ ∂P) + b * (∫ ξ, F y ξ ∂P) := by
        rw [integral_add ((hint x hx).const_mul a) ((hint y hy).const_mul b),
          integral_const_mul, integral_const_mul]

/-- Local Lipschitz continuity on compact subsets `K ⊆ U` and continuity on an open set `U` of
the expectation `x ↦ ∫ a, F x a ∂P` under convex integrable domination. -/
theorem continuousOn_integral_of_dominated_convex [FiniteDimensional ℝ E]
    {P : Measure Ξ} {U : Set E} (hU : IsOpen U)
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hconv : ∀ a : Ξ, ConvexOn ℝ U (fun x ↦ F x a))
    (hmeas : ∀ x ∈ U, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ x ∈ U, ∀ a : Ξ, |F x a| ≤ G a) :
    ContinuousOn (fun x ↦ ∫ a, F x a ∂P) U := by
  have hint := integrable_of_abs_le_on Subset.rfl hG_int hmeas hdom
  intro x hx
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.1 hU x hx
  have hcb_sub : Metric.closedBall x (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball_sub
  obtain ⟨L, hL, hlip⟩ :=
    exists_convex_lipschitz_envelope hU (isCompact_closedBall x (r / 2)) hcb_sub hconv hdom
  let M : ℝ := L * ∫ a, G a ∂P
  have hM_nonneg : 0 ≤ M := mul_nonneg hL.le
    (integral_nonneg fun a ↦ (abs_nonneg _).trans (hdom x hx a))
  refine Metric.continuousWithinAt_iff.2 fun ε hε ↦ ?_
  let δ : ℝ := min (r / 2) (ε / (M + 1))
  have hδ : 0 < δ := lt_min (half_pos hr) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun y hyU hy_dist ↦ ?_⟩
  have hy_cb : y ∈ Metric.closedBall x (r / 2) := hy_dist.le.trans (min_le_left _ _)
  have hx_cb : x ∈ Metric.closedBall x (r / 2) := Metric.mem_closedBall_self (half_pos hr).le
  have hsub_int : (∫ a, F y a ∂P) - (∫ a, F x a ∂P) = ∫ a, (F y a - F x a) ∂P :=
    (integral_sub (hint y hyU) (hint x hx)).symm
  rw [Real.dist_eq, hsub_int]
  have hnorm_int : ‖∫ a, (F y a - F x a) ∂P‖ ≤ ∫ a, ‖F y a - F x a‖ ∂P :=
    norm_integral_le_integral_norm _
  have hint_bnd : ∫ a, ‖F y a - F x a‖ ∂P ≤ ∫ a, (L * G a) * dist y x ∂P := by
    refine integral_mono ((hint y hyU).sub (hint x hx)).norm
      ((hG_int.const_mul L).mul_const _) fun a ↦ ?_
    simpa only [Real.norm_eq_abs] using hlip y hy_cb x hx_cb a
  have hcalc : ∫ a, (L * G a) * dist y x ∂P = M * dist y x := by
    rw [integral_mul_const, integral_const_mul]
  have hle : M * dist y x < ε := by
    have h1 : dist y x < ε / (M + 1) := hy_dist.trans_le (min_le_right _ _)
    calc M * dist y x ≤ M * (ε / (M + 1)) := by gcongr
      _ < (M + 1) * (ε / (M + 1)) := by
          have : 0 < ε / (M + 1) := div_pos hε (by positivity)
          linarith
      _ = ε := mul_div_cancel₀ ε (by positivity)
  simpa only [Real.norm_eq_abs] using hnorm_int.trans_lt (hint_bnd.trans_lt (hcalc ▸ hle))

end ExpectationRegularity

section ConvexULLN

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace Ξ]

/-- Finite $L^1(P)$-bracketing entropy for `(fun x a ↦ F x a) '' K` when `F (·, a)` is convex
on an open set `U ⊇ K` (`K` compact) and dominated on `U` by `G ∈ L^1(P)`. -/
theorem bracketingNumber_image_lt_top_of_convex_dominated {P : Measure Ξ} {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hconv : ∀ a : Ξ, ConvexOn ℝ U (fun x ↦ F x a))
    (hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ x ∈ U, ∀ a : Ξ, |F x a| ≤ G a) {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber P ε ((fun x a ↦ F x a) '' K) < ⊤ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [bracketingNumber_empty]
  obtain ⟨L, hL, hlip⟩ := exists_convex_lipschitz_envelope hU hK hKU hconv hdom
  have hLG_nonneg : ∀ a, 0 ≤ L * G a := fun a ↦
    mul_nonneg hL.le ((abs_nonneg (F x₀ a)).trans (hdom x₀ (hKU hx₀) a))
  exact bracketingNumber_image_lt_top_of_lipschitz (hG_int.const_mul L) hLG_nonneg
    hK.totallyBounded (integrable_of_abs_le_on hKU hG_int hmeas hdom) hlip hε

/-- **Shapiro's Convex Uniform Law of Large Numbers** along any pairwise independent sequence
`X : ℕ → Ω → Ξ` with common pushforward law `P`. -/
theorem isGlivenkoCantelliAlong_of_convex_dominated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ξ} {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hconv : ∀ a : Ξ, ConvexOn ℝ U (fun x ↦ F x a))
    (hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ x ∈ U, ∀ a : Ξ, |F x a| ≤ G a)
    {μ : Measure Ω} {X : ℕ → Ω → Ξ} (hX : ∀ n, Measurable (X n))
    (hmap : ∀ n, μ.map (X n) = P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    IsGlivenkoCantelliAlong P ((fun x a ↦ F x a) '' K) μ X := by
  refine isGlivenkoCantelliAlong_of_bracketingNumber_lt_top ?_ ?_ hX hmap hindep
  · rintro _ ⟨x, hx, rfl⟩; exact hmeas x hx
  · exact fun ε hε ↦ bracketingNumber_image_lt_top_of_convex_dominated hU hK hKU hG_int
      hconv hmeas hdom hε

/-- Canonical product-space Convex Uniform Law of Large Numbers on `P^{⊗ℕ}`. -/
theorem isGlivenkoCantelli_of_convex_dominated {P : Measure Ξ} [IsProbabilityMeasure P]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hconv : ∀ a : Ξ, ConvexOn ℝ U (fun x ↦ F x a))
    (hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ x ∈ U, ∀ a : Ξ, |F x a| ≤ G a) :
    IsGlivenkoCantelli P ((fun x a ↦ F x a) '' K) :=
  isGlivenkoCantelliAlong_of_convex_dominated hU hK hKU hG_int hconv hmeas hdom
    (fun n ↦ measurable_pi_apply n)
    (fun n ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) n).map_eq)
    (fun _ _ hij ↦ (TauCeti.Probability.iIndepFun_eval_infinitePi _).indepFun hij)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem empiricalSupDiscrepancy_image_eq_sSup {P : Measure Ξ} {K : Set E}
    (_hKne : K.Nonempty) {F : E → Ξ → ℝ} {n : ℕ} (seq : ℕ → Ξ) :
    empiricalSupDiscrepancy P ((fun x a ↦ F x a) '' K) (fun k : Fin (n + 1) ↦ seq k) =
      sSup ((fun x : E ↦
        |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), F x (seq k) -
          ∫ a, F x a ∂P|) '' K) := by
  rw [empiricalSupDiscrepancy_def, Set.image_image]
  congr 2
  ext x
  simp [empiricalExpectation_def, Fin.sum_univ_eq_sum_range (fun k ↦ F x (seq k))]

/-- Explicit uniform-supremum convergence of sample averages to expectations on nonempty compact
`K ⊆ U` along any pairwise independent sequence `X : ℕ → Ω → Ξ` with common law `P`. -/
theorem ae_tendsto_iSup_empirical_sub_integral_of_convex_dominated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ξ} {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKne : K.Nonempty)
    (hKU : K ⊆ U) {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hconv : ∀ a : Ξ, ConvexOn ℝ U (fun x ↦ F x a))
    (hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ x ∈ U, ∀ a : Ξ, |F x a| ≤ G a)
    {μ : Measure Ω} {X : ℕ → Ω → Ξ} (hX : ∀ n, Measurable (X n))
    (hmap : ∀ n, μ.map (X n) = P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦
        sSup ((fun x : E ↦
          |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), F x (X k ω) -
            ∫ a, F x a ∂P|) '' K))
      atTop (𝓝 0) := by
  have hgc := isGlivenkoCantelliAlong_of_convex_dominated hU hK hKU hG_int hconv hmeas hdom hX hmap
    hindep
  rw [isGlivenkoCantelliAlong_iff] at hgc
  filter_upwards [hgc] with ω hω
  refine hω.congr fun n ↦ ?_
  exact empiricalSupDiscrepancy_image_eq_sSup hKne (fun k ↦ X k ω)

/-- Product-space explicit uniform-supremum convergence on `P^{⊗ℕ}`. -/
theorem ae_tendsto_iSup_empirical_sub_integral_infinitePi_of_convex_dominated
    {P : Measure Ξ} [IsProbabilityMeasure P] {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKne : K.Nonempty) (hKU : K ⊆ U) {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hconv : ∀ a : Ξ, ConvexOn ℝ U (fun x ↦ F x a))
    (hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ x ∈ U, ∀ a : Ξ, |F x a| ≤ G a) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), Tendsto
      (fun n : ℕ ↦
        sSup ((fun x : E ↦
          |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), F x (ω k) -
            ∫ a, F x a ∂P|) '' K))
      atTop (𝓝 0) :=
  ae_tendsto_iSup_empirical_sub_integral_of_convex_dominated hU hK hKne hKU hG_int hconv hmeas hdom
    (fun n ↦ measurable_pi_apply n)
    (fun n ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) n).map_eq)
    (fun _ _ hij ↦ (TauCeti.Probability.iIndepFun_eval_infinitePi _).indepFun hij)

end ConvexULLN

section Witnesses

/-- Positive `[Nontrivial]` witness for convex ULLN on `ℝ`: `F x a = |x - a|` on
`K = [-1, 1] ⊆ U = (-2, 2)` with `P = (1/2) δ_{-1} + (1/2) δ_1` satisfies finite bracketing
numbers, `IsGlivenkoCantelli`, and uniform `sSup` convergence on `P^{⊗ℕ}`. -/
theorem exists_nontrivial_convexUniformLaw_witness :
    let P : Measure ℝ := (1 / 2 : ENNReal) • Measure.dirac (-1) +
      (1 / 2 : ENNReal) • Measure.dirac 1
    let F : ℝ → ℝ → ℝ := fun x a ↦ |x - a|
    let K : Set ℝ := Set.Icc (-1) 1
    IsProbabilityMeasure P ∧
      (∀ ε > 0, bracketingNumber P ε ((fun x a ↦ F x a) '' K) < ⊤) ∧
      IsGlivenkoCantelli P ((fun x a ↦ F x a) '' K) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), Tendsto
        (fun n : ℕ ↦ sSup ((fun x : ℝ ↦
          |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), F x (ω k) -
            ∫ a, F x a ∂P|) '' K)) atTop (𝓝 0) := by
  intro P F K
  let U : Set ℝ := Set.Ioo (-2) 2
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  let G : ℝ → ℝ := fun a ↦ 2 + |a|
  have hG_int : Integrable G P := by
    refine Integrable.add_measure ?_ ?_
    · exact (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
    · exact (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
  have hconv : ∀ a : ℝ, ConvexOn ℝ U (fun x ↦ F x a) := fun a ↦ by
    refine ⟨convex_Ioo (-2) 2, fun x _ y _ s t hs ht hst ↦ ?_⟩
    simp only [F, smul_eq_mul]
    have hlin : s * x + t * y - a = s * (x - a) + t * (y - a) := by
      have : a = (s + t) * a := by rw [hst, one_mul]
      linarith
    rw [hlin]
    calc |s * (x - a) + t * (y - a)|
        ≤ |s * (x - a)| + |t * (y - a)| := abs_add_le _ _
      _ = s * |x - a| + t * |y - a| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
  have hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P := fun x _ ↦
    (continuous_const.sub continuous_id).abs.measurable.aemeasurable
  have hdom : ∀ x ∈ U, ∀ a : ℝ, |F x a| ≤ G a := fun x hx a ↦ by
    simp only [F, G, abs_abs]
    have hxabs : |x| ≤ 2 := abs_le.2 ⟨hx.1.le, hx.2.le⟩
    exact (abs_sub x a).trans (add_le_add_left hxabs _)
  have hKne : K.Nonempty := ⟨0, by simp [K]⟩
  have hKU : K ⊆ U := Set.Icc_subset_Ioo (by norm_num) (by norm_num)
  refine ⟨hP_prob,
    fun ε hε ↦ bracketingNumber_image_lt_top_of_convex_dominated isOpen_Ioo isCompact_Icc hKU
      hG_int hconv hmeas hdom hε,
    isGlivenkoCantelli_of_convex_dominated isOpen_Ioo isCompact_Icc hKU hG_int hconv hmeas hdom,
    ae_tendsto_iSup_empirical_sub_integral_infinitePi_of_convex_dominated
      isOpen_Ioo isCompact_Icc hKne hKU hG_int hconv hmeas hdom⟩

private theorem tsum_ofReal_nat_succ_inv_eq_top :
    ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1)⁻¹) = ⊤ := by
  have hnot : ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
    intro hsum
    have hnat : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
      rw [← summable_nat_add_iff 1]
      simpa [Nat.cast_add, Nat.cast_one] using hsum
    exact Real.not_summable_natCast_inv hnat
  by_contra hne
  have hbd : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ ≤
      (∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1)⁻¹)).toReal := fun N ↦ by
    have hto : ENNReal.ofReal (∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹) ≤
        ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ by positivity)]
      exact sum_le_tsum (Finset.range N)
    exact (ENNReal.ofReal_le_iff_le_toReal hne).1 hto
  exact hnot (summable_of_sum_range_le (fun _ ↦ by positivity) hbd)

/-- Sharpness witness showing integrable domination cannot be dropped:
`F x n = (1 + x ^ 2) * (n + 1)` under the normalized `1 / (n + 1)^2` law `P` on `ℕ` is convex
for every `n`, yet `F 0` is not `P`-integrable and admits no `L^1(P)` majorant. -/
theorem exists_convexUniformLaw_non_dominated_witness :
    let w : ℕ → ENNReal := fun n ↦ ENNReal.ofReal (((n : ℝ) + 1) ^ 2)⁻¹
    let Z : ENNReal := ∑' n : ℕ, w n
    let P : Measure ℕ := Measure.sum fun n : ℕ ↦ (w n / Z) • Measure.dirac n
    let F : ℝ → ℕ → ℝ := fun x n ↦ (1 + x ^ 2) * ((n : ℝ) + 1)
    IsProbabilityMeasure P ∧
      (∀ n : ℕ, ConvexOn ℝ Set.univ (fun x ↦ F x n)) ∧
      ¬ Integrable (fun n : ℕ ↦ F 0 n) P := by
  intro w Z P F
  have hw_summable : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h := (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 2)).comp_injective
      Nat.succ_injective
    exact h.congr fun n ↦ by simp [Nat.cast_succ]
  have hZ_ne_top : Z ≠ ⊤ := by
    dsimp [Z, w]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hw_summable]
    exact ENNReal.ofReal_ne_top
  have hZ_pos : 0 < Z := by
    have h0 : 0 < w 0 := by simp [w]
    exact lt_of_lt_of_le h0 (le_tsum w 0)
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, div_eq_mul_inv,
      ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel hZ_pos.ne' hZ_ne_top
  refine ⟨hP_prob, fun n ↦ ?_, fun hint ↦ ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hsq := (even_two.convexOn_pow (𝕜 := ℝ)).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [F, smul_eq_mul] at hsq ⊢
    nlinarith [show 0 ≤ (n : ℝ) + 1 by positivity]
  · have hint_norm := hint.2
    rw [HasFiniteIntegral] at hint_norm
    have hlt : ∫⁻ n : ℕ, ‖F 0 n‖ₑ ∂P = ⊤ := by
      rw [lintegral_sum_measure]
      have hterm : ∀ n : ℕ, ∫⁻ m : ℕ, ‖F 0 m‖ₑ ∂((w n / Z) • Measure.dirac n) =
          ENNReal.ofReal (((n : ℝ) + 1)⁻¹) / Z := fun n ↦ by
        have hn : 0 < (n : ℝ) + 1 := by positivity
        rw [lintegral_smul_measure, lintegral_dirac]
        simp only [F, zero_pow (by norm_num : 2 ≠ 0), add_zero, one_mul, smul_eq_mul,
          Real.eNorm_eq_ofReal_abs, abs_of_pos hn, w]
        rw [div_eq_mul_inv, mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv]
        congr 2
        field_simp [hn.ne']
      simp_rw [hterm, div_eq_mul_inv, ENNReal.tsum_mul_right, tsum_ofReal_nat_succ_inv_eq_top]
      exact ENNReal.top_mul (ENNReal.inv_ne_zero.2 hZ_ne_top)
    exact hint_norm.ne hlt

end Witnesses

end ProbabilityTheory
