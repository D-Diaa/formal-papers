/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.HilbertGaussian

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Homogeneous Gaussian Scale Mixtures on Separable Hilbert Spaces

This module constructs and analyzes homogeneous scale mixtures of centered Hilbert-space Gaussian
measures (`homogeneousGaussianMixture P α`), replacing finite-dimensional Lebesgue dilation scaling
on infinite-dimensional real Hilbert spaces $H$:

1. **Dilation equivariance of `hilbertGaussian 0 P` (`map_smul_hilbertGaussian`)**: for every
   bounded operator $P : H \to_L[\mathbb{R}] H$ and scalar $c \in \mathbb{R}$, pushing forward
   `hilbertGaussian 0 P` along $x \mapsto c \cdot x$ yields `hilbertGaussian 0 (c ^ 2 • P)`; in
   particular `hilbertGaussian 0 ((2 * s) • P)` is the pushforward along $x \mapsto \sqrt{2s}\,x$
   for every $s \ge 0$, and $s \mapsto \mu_{2 s P}(E)$ is Borel measurable for every Borel set $E$.
2. **Homogeneous Gaussian mixture (`homogeneousGaussianMixture P α`)**: defines
   $\nu_\alpha(E) = \int_0^\infty s^{\alpha / 2 - 1} \mu_{2 s P}(E) \, \mathrm{d}s$ via the joint
   product pushforward, proving the Tonelli `lintegral` and Fubini Bochner `integral` identities
   against the scale family $\mu_{2 s P}$.
3. **Homogeneity, infinitude, and full topological support**: proves total-mass divergence
   $\nu_\alpha(H) = \infty$, exact dilation homogeneity
   $(D_\omega)_\# \nu_\alpha = |\omega|^{-\alpha} \nu_\alpha$ for $\omega \neq 0$, and full
   topological support $\mathrm{supp}\,\nu_\alpha = H$ whenever $P$ is positive, trace-class, and
   injective ($\ker P = \perp$).

## Main declarations

- `ProbabilityTheory.map_smul_hilbertGaussian`
- `ProbabilityTheory.hilbertGaussian_two_mul_smul_eq_map`
- `ProbabilityTheory.measurable_hilbertGaussian_two_mul_smul_apply`
- `ProbabilityTheory.homogeneousGaussianMixture`
- `ProbabilityTheory.homogeneousGaussianMixture_apply`
- `ProbabilityTheory.lintegral_homogeneousGaussianMixture`
- `ProbabilityTheory.integral_homogeneousGaussianMixture`
- `ProbabilityTheory.homogeneousGaussianMixture_univ_eq_top`
- `ProbabilityTheory.map_smul_homogeneousGaussianMixture`
- `ProbabilityTheory.lintegral_smul_homogeneousGaussianMixture`
- `ProbabilityTheory.isOpenPosMeasure_homogeneousGaussianMixture`
- `ProbabilityTheory.support_homogeneousGaussianMixture_eq_univ`
- `ProbabilityTheory.exists_homogeneousGaussianMixture_l2_witness`

## Source correspondence

- Section (`\label{sec:homogeneous-gaussian-scale-mixture}`):
  - Proposition (`\label{prop:hgm-dilation-and-measurability}`): `map_smul_hilbertGaussian`,
    `hilbertGaussian_two_mul_smul_eq_map`, `measurable_hilbertGaussian_two_mul_smul_apply`
  - Definition & Theorem (`\label{thm:hgm-mixture-integration}`): `homogeneousGaussianMixture`,
    `homogeneousGaussianMixture_def`, `homogeneousGaussianMixture_apply`,
    `lintegral_homogeneousGaussianMixture`, `integral_homogeneousGaussianMixture`
  - Theorem (`\label{thm:hgm-homogeneity-and-support}`):
    `homogeneousGaussianMixture_univ_eq_top`, `map_smul_homogeneousGaussianMixture`,
    `lintegral_smul_homogeneousGaussianMixture`, `isOpenPosMeasure_homogeneousGaussianMixture`,
    `support_homogeneousGaussianMixture_eq_univ`
  - Example (`\label{ex:hgm-l2-witness}`): `exists_homogeneousGaussianMixture_l2_witness`
-/

public section

open Filter Finset MeasureTheory InnerProductSpace ContinuousLinearMap Complex Set
open scoped ENNReal NNReal Topology RealInnerProductSpace lp ProbabilityTheory

namespace ProbabilityTheory

/-! ### Dilation equivariance and Borel measurability of centered Hilbert Gaussians -/

section DilationAndMeasurability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma isPositive_smul_nonneg {P : H →L[ℝ] H} (hP : P.IsPositive) {a : ℝ} (ha : 0 ≤ a) :
    (a • P).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪(a • P) x, y⟫_ℝ = ⟪x, (a • P) y⟫_ℝ
    rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    congr 1
    exact hP.isSymmetric x y
  · rw [smul_apply, inner_smul_left, RCLike.conj_to_real]
    exact mul_nonneg ha (by simpa using hP.re_inner_nonneg_left x)

variable [CompleteSpace H]

private lemma isPositive_and_nuclearENorm_smul_iff {P : H →L[ℝ] H} {a : ℝ} (ha : 0 < a) :
    ((a • P).IsPositive ∧ (a • P).nuclearENorm < ∞) ↔ (P.IsPositive ∧ P.nuclearENorm < ∞) := by
  refine ⟨fun ⟨hpos, hfin⟩ ↦ ⟨?_, ?_⟩, fun ⟨hpos, hfin⟩ ↦ ⟨?_, ?_⟩⟩
  · have h1 : a⁻¹ • (a • P) = P := inv_smul_smul₀ ha.ne' P
    rw [← h1]
    exact isPositive_smul_nonneg hpos (inv_pos.2 ha).le
  · have htc : a • P ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
      rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass]
    have htcP : P ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
      rw [← inv_smul_smul₀ ha.ne' P]
      exact Submodule.smul_mem _ a⁻¹ htc
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at htcP
  · exact isPositive_smul_nonneg hpos ha.le
  · have htcP : P ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
      rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass]
      exact hfin
    have htc : a • P ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
      Submodule.smul_mem _ a htcP
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at htc

variable [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- **Dilation pushforward of `hilbertGaussian 0 P`.** For every `P : H →L[ℝ] H` and scalar
`c : ℝ`, `(hilbertGaussian 0 P).map (fun x : H ↦ c • x) = hilbertGaussian 0 (c ^ 2 • P)`. -/
theorem map_smul_hilbertGaussian (P : H →L[ℝ] H) (c : ℝ) :
    (hilbertGaussian 0 P).map (fun x : H ↦ c • x) = hilbertGaussian 0 (c ^ 2 • P) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, sq, mul_zero, hilbertGaussian_zero]
    rw [Measure.map_const, measure_univ, one_smul]
  · by_cases hP : P.IsPositive ∧ P.nuclearENorm < ∞
    · have htcP : P ∈
          ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
        rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
          TauCeti.OperatorIdealFamily.operatorGauge_apply,
          TauCeti.OperatorIdealFamily.gauge_traceClass]
        exact hP.2
      have hpos2 : (c ^ 2 • P).IsPositive := isPositive_smul_nonneg hP.1 (sq_nonneg c)
      have htc2 : c ^ 2 • P ∈
          ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
        Submodule.smul_mem _ (c ^ 2) htcP
      let L : H →L[ℝ] H := c • ContinuousLinearMap.id ℝ H
      have hmap_eq : (hilbertGaussian 0 P).map (fun x : H ↦ c • x) =
          (hilbertGaussian 0 P).map L := rfl
      rw [hmap_eq]
      refine Measure.ext_of_charFun (funext fun t ↦ ?_)
      have hcharL : charFun ((hilbertGaussian 0 P).map L) t =
          charFun (hilbertGaussian 0 P) (c • t) := by
        rw [charFun_apply, charFun_apply, integral_map L.measurable.aemeasurable (by fun_prop)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [L]
        rw [smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real]
      rw [hcharL, charFun_hilbertGaussian 0 hP.1 htcP (c • t),
        charFun_hilbertGaussian 0 hpos2 htc2 t]
      congr 1
      simp only [inner_zero_right, ofReal_zero, zero_mul, ContinuousLinearMap.map_smul,
        smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      push_cast
      ring
    · have hP2 : ¬ ((c ^ 2 • P).IsPositive ∧ (c ^ 2 • P).nuclearENorm < ∞) := by
        rwa [isPositive_and_nuclearENorm_smul_iff (sq_pos_of_ne_zero hc)]
      rw [hilbertGaussian_of_not 0 hP, hilbertGaussian_of_not 0 hP2]
      ext E hE
      simp

/-- For every `s ≥ 0`, `hilbertGaussian 0 ((2 * s) • P)` is the pushforward of
`hilbertGaussian 0 P` along `x ↦ √(2 * s) • x`. -/
theorem hilbertGaussian_two_mul_smul_eq_map (P : H →L[ℝ] H) {s : ℝ} (hs : 0 ≤ s) :
    hilbertGaussian 0 ((2 * s) • P) =
      (hilbertGaussian 0 P).map (fun x : H ↦ Real.sqrt (2 * s) • x) := by
  rw [map_smul_hilbertGaussian, Real.sq_sqrt (by positivity)]

/-- For every Borel set `E : Set H`, the scale map `s ↦ hilbertGaussian 0 ((2 * max s 0) • P) E`
is Borel measurable on `ℝ` (and coincides with `hilbertGaussian 0 ((2 * s) • P) E` on `(0, ∞)`). -/
theorem measurable_hilbertGaussian_two_mul_smul_apply (P : H →L[ℝ] H) {E : Set H}
    (hE : MeasurableSet E) :
    Measurable (fun s : ℝ ↦ hilbertGaussian 0 ((2 * max s 0) • P) E) := by
  have heq : (fun s : ℝ ↦ hilbertGaussian 0 ((2 * max s 0) • P) E) =
      fun s : ℝ ↦ ∫⁻ x : H, E.indicator (1 : H → ℝ≥0∞) (Real.sqrt (2 * max s 0) • x)
        ∂hilbertGaussian 0 P := by
    ext s
    have hsm : Measurable (fun x : H ↦ Real.sqrt (2 * max s 0) • x) := by fun_prop
    rw [hilbertGaussian_two_mul_smul_eq_map P (le_max_right s 0),
      Measure.map_apply hsm hE, ← lintegral_indicator_one (hsm hE)]
    rfl
  rw [heq]
  have hjoint : Measurable (fun sx : ℝ × H ↦
      E.indicator (1 : H → ℝ≥0∞) (Real.sqrt (2 * max sx.1 0) • sx.2)) := by
    refine (measurable_const.indicator hE).comp ?_
    exact (Continuous.measurable (by fun_prop :
      Continuous fun sx : ℝ × H ↦ Real.sqrt (2 * max sx.1 0) • sx.2))
  exact hjoint.lintegral_prod_right'

end DilationAndMeasurability

/-! ### Homogeneous Gaussian scale mixture measure and Tonelli/Fubini integration -/

section MixtureConstruction

private noncomputable def scaleMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun s : ℝ ↦ ENNReal.ofReal (s ^ (α / 2 - 1)))

private instance instSFiniteScaleMeasure (α : ℝ) : SFinite (scaleMeasure α) :=
  inferInstanceAs (SFinite ((volume.restrict (Ioi (0 : ℝ))).withDensity _))

private lemma measurable_scaleWeight (α : ℝ) :
    Measurable (fun s : ℝ ↦ ENNReal.ofReal (s ^ (α / 2 - 1))) := by
  fun_prop

private lemma continuous_scaleAction {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    Continuous (fun sx : ℝ × H ↦ Real.sqrt (2 * max sx.1 0) • sx.2) := by
  fun_prop

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- **Homogeneous Gaussian scale mixture** $\nu_\alpha(E) = \int_0^\infty \mu_{2 s P}(E)
s^{\alpha/2 - 1}\,\mathrm{d}s$ on a real Hilbert space $H$, constructed as the pushforward of
$(\mathrm{scaleMeasure}\;\alpha) \otimes \mu_P$ along $(s, x) \mapsto \sqrt{2 \max(s, 0)}\,x$. -/
noncomputable def homogeneousGaussianMixture (P : H →L[ℝ] H) (α : ℝ) : Measure H :=
  ((scaleMeasure α).prod (hilbertGaussian 0 P)).map
    (fun sx : ℝ × H ↦ Real.sqrt (2 * max sx.1 0) • sx.2)

/-- Unfolding identity for `homogeneousGaussianMixture`. -/
theorem homogeneousGaussianMixture_def (P : H →L[ℝ] H) (α : ℝ) :
    homogeneousGaussianMixture P α =
      (((volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun s : ℝ ↦ ENNReal.ofReal (s ^ (α / 2 - 1)))).prod (hilbertGaussian 0 P)).map
        (fun sx : ℝ × H ↦ Real.sqrt (2 * max sx.1 0) • sx.2) := (rfl)

/-- **Tonelli `lintegral` identity for `homogeneousGaussianMixture`.** For every measurable
nonnegative `F : H → ℝ≥0∞`, `∫⁻ ξ, F ξ ∂homogeneousGaussianMixture P α` equals
`∫⁻ s in Ioi 0, ENNReal.ofReal (s ^ (α / 2 - 1)) * ∫⁻ ξ, F ξ ∂hilbertGaussian 0 ((2 * s) • P)`. -/
theorem lintegral_homogeneousGaussianMixture (P : H →L[ℝ] H) (α : ℝ) {F : H → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ξ, F ξ ∂homogeneousGaussianMixture P α =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (α / 2 - 1)) *
        ∫⁻ ξ, F ξ ∂hilbertGaussian 0 ((2 * s) • P) := by
  let act : ℝ × H → H := fun sx ↦ Real.sqrt (2 * max sx.1 0) • sx.2
  have hact_meas : Measurable act := continuous_scaleAction.measurable
  rw [homogeneousGaussianMixture, lintegral_map hF hact_meas,
    show (fun a : ℝ × H ↦ F (act a)) = F ∘ act from rfl,
    lintegral_prod _ (hF.comp hact_meas).aemeasurable, scaleMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_scaleWeight α)]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 ≤ s := hs.out.le
    dsimp only [Pi.mul_apply, Function.comp_apply, act]
    congr 1
    rw [hilbertGaussian_two_mul_smul_eq_map P hs0,
      lintegral_map hF (by fun_prop : Measurable fun x : H ↦ Real.sqrt (2 * s) • x),
      max_eq_left hs0]
  · exact (hF.comp hact_meas).lintegral_prod_right'

/-- **Set evaluation of `homogeneousGaussianMixture`.** For every Borel set `E : Set H`,
`homogeneousGaussianMixture P α E = ∫⁻ s in Ioi 0, ofReal (s ^ (α / 2 - 1)) * μ_{2sP}(E)`. -/
theorem homogeneousGaussianMixture_apply (P : H →L[ℝ] H) (α : ℝ) {E : Set H}
    (hE : MeasurableSet E) :
    homogeneousGaussianMixture P α E =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (α / 2 - 1)) *
        hilbertGaussian 0 ((2 * s) • P) E := by
  have hm : Measurable (E.indicator (1 : H → ℝ≥0∞)) := measurable_one.indicator hE
  rw [← lintegral_indicator_one hE]
  refine (lintegral_homogeneousGaussianMixture P α hm).trans ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [lintegral_indicator_one hE]

/-- **Bochner `integral` identity for `homogeneousGaussianMixture`.** Whenever `F : H → E` is
Bochner integrable with respect to `homogeneousGaussianMixture P α`,
`∫ ξ, F ξ ∂ν_α = ∫ s in Ioi 0, s ^ (α / 2 - 1) • ∫ ξ, F ξ ∂μ_{2sP}`. -/
theorem integral_homogeneousGaussianMixture {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : H →L[ℝ] H) (α : ℝ) {F : H → E}
    (hF : Integrable F (homogeneousGaussianMixture P α)) :
    ∫ ξ, F ξ ∂homogeneousGaussianMixture P α =
      ∫ s in Ioi (0 : ℝ), s ^ (α / 2 - 1) •
        ∫ ξ, F ξ ∂hilbertGaussian 0 ((2 * s) • P) := by
  let act : ℝ × H → H := fun sx ↦ Real.sqrt (2 * max sx.1 0) • sx.2
  have hact_meas : Measurable act := continuous_scaleAction.measurable
  have hcomp_int : Integrable (F ∘ act) ((scaleMeasure α).prod (hilbertGaussian 0 P)) :=
    (integrable_map_measure hF.aestronglyMeasurable hact_meas.aemeasurable).1 hF
  rw [homogeneousGaussianMixture, integral_map hact_meas.aemeasurable hF.aestronglyMeasurable,
    show (fun x : ℝ × H ↦ F (act x)) = F ∘ act from rfl,
    integral_prod (F ∘ act) hcomp_int, scaleMeasure,
    integral_withDensity_eq_integral_toReal_smul (measurable_scaleWeight α)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs_pos : 0 < s := hs
  have hrpow_nn : 0 ≤ s ^ (α / 2 - 1) := Real.rpow_nonneg hs_pos.le _
  rw [ENNReal.toReal_ofReal hrpow_nn]
  congr 1
  rw [hilbertGaussian_two_mul_smul_eq_map P hs_pos.le]
  let c : ℝ := Real.sqrt (2 * s)
  have hc_ne : c ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  let e : H ≃ₜ H := Homeomorph.smulOfNeZero c hc_ne
  have he_emb : MeasurableEmbedding e := e.isClosedEmbedding.measurableEmbedding
  rw [show (fun x : H ↦ Real.sqrt (2 * s) • x) = e from rfl]
  by_cases hFs : AEStronglyMeasurable F ((hilbertGaussian 0 P).map e)
  · rw [integral_map e.continuous.measurable.aemeasurable hFs]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only [act, Function.comp_apply, e, c]
      rw [max_eq_left hs_pos.le]
      rfl)
  · rw [integral_non_aestronglyMeasurable hFs]
    have hnot : ¬ AEStronglyMeasurable (F ∘ e) (hilbertGaussian 0 P) := by
      rwa [he_emb.aestronglyMeasurable_map_iff] at hFs
    have hnot' : ¬ AEStronglyMeasurable (fun x : H ↦ (F ∘ act) (s, x)) (hilbertGaussian 0 P) := by
      convert hnot using 2
      ext x
      simp [act, e, c, max_eq_left hs_pos.le]
    exact integral_non_aestronglyMeasurable hnot'

end MixtureConstruction

/-! ### Dilation homogeneity, infinitude, and full topological support -/

section HomogeneityAndSupport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

private lemma setLIntegral_comp_mul_left_Ioi {g : ℝ → ℝ≥0∞} (hg : Measurable g) {b : ℝ}
    (hb : 0 < b) :
    ∫⁻ s in Ioi (0 : ℝ), g (b * s) = ENNReal.ofReal b⁻¹ * ∫⁻ u in Ioi (0 : ℝ), g u := by
  have h1 : ∫⁻ s in Ioi (0 : ℝ), g (b * s) =
      ∫⁻ s, ((Ioi (0 : ℝ)).indicator g) (b * s) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : 0 < s
    · have hbs : 0 < b * s := mul_pos hb hs
      simp [Set.indicator_of_mem, hs, hbs]
    · have hbs : ¬ (0 < b * s) := fun h ↦ hs (pos_of_mul_pos_right h hb.le)
      simp [Set.indicator_of_notMem, hs, hbs]
  rw [h1, ← lintegral_map (hg.indicator measurableSet_Ioi) (measurable_const_mul b),
    Real.map_volume_mul_left hb.ne', lintegral_smul_measure, smul_eq_mul,
    abs_of_pos (inv_pos.2 hb), lintegral_indicator measurableSet_Ioi]

/-- **Total-mass infinitude of `homogeneousGaussianMixture`.** For every `P` and `α : ℝ`,
`homogeneousGaussianMixture P α Set.univ = ∞`. -/
theorem homogeneousGaussianMixture_univ_eq_top (P : H →L[ℝ] H) (α : ℝ) :
    homogeneousGaussianMixture P α Set.univ = ∞ := by
  rw [homogeneousGaussianMixture_apply P α MeasurableSet.univ]
  have h1 : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (α / 2 - 1)) *
      hilbertGaussian 0 ((2 * s) • P) Set.univ) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (α / 2 - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [measure_univ, mul_one]
  rw [h1]
  by_contra hlt
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (α / 2 - 1)) (Ioi (0 : ℝ)) := by
    refine ⟨(ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi), ?_⟩
    · exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl hx.out.ne'
    · rw [HasFiniteIntegral]
      refine (setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_).trans_lt
        (lt_top_iff_ne_top.2 hlt)
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hs.out.le _)]
  exact not_integrableOn_Ioi_rpow (α / 2 - 1) hint

/-- **Exact dilation homogeneity (`(D_ω)_# ν_α = |ω|^{-α} ν_α`).** For every `ω ≠ 0`, pushing
`homogeneousGaussianMixture P α` forward along `a ↦ ω • a` yields
`ENNReal.ofReal (|ω| ^ (-α)) • homogeneousGaussianMixture P α`. -/
theorem map_smul_homogeneousGaussianMixture (P : H →L[ℝ] H) (α : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (homogeneousGaussianMixture P α).map (fun a : H ↦ ω • a) =
      ENNReal.ofReal (|ω| ^ (-α)) • homogeneousGaussianMixture P α := by
  ext E hE
  have hsmul_meas : Measurable (fun a : H ↦ ω • a) := by fun_prop
  rw [Measure.map_apply hsmul_meas hE, smul_apply, smul_eq_mul,
    homogeneousGaussianMixture_apply P α (hsmul_meas hE),
    homogeneousGaussianMixture_apply P α hE]
  have hstep : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (α / 2 - 1)) *
      hilbertGaussian 0 ((2 * s) • P) ((fun a : H ↦ ω • a) ⁻¹' E)) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (α / 2 - 1)) *
          hilbertGaussian 0 ((2 * (ω ^ 2 * s)) • P) E := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    congr 1
    rw [← Measure.map_apply hsmul_meas hE, map_smul_hilbertGaussian, smul_smul]
    have hmul : ω ^ 2 * (2 * s) = 2 * (ω ^ 2 * s) := by ring
    rw [hmul]
  rw [hstep]
  let b : ℝ := ω ^ 2
  have hb : 0 < b := sq_pos_of_ne_zero hω
  let g : ℝ → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal ((max u 0) ^ (α / 2 - 1)) * hilbertGaussian 0 ((2 * max u 0) • P) E
  have hg_meas : Measurable g :=
    ((ENNReal.measurable_ofReal.comp ((measurable_id.max measurable_const).pow_const _))).mul
      (measurable_hilbertGaussian_two_mul_smul_apply P hE)
  have hg_comp_meas : Measurable (fun s : ℝ ↦ g (b * s)) := hg_meas.comp (measurable_const_mul b)
  have hconv : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (α / 2 - 1)) *
      hilbertGaussian 0 ((2 * (b * s)) • P) E) =
        ENNReal.ofReal (b ^ (1 - α / 2)) * ∫⁻ s in Ioi (0 : ℝ), g (b * s) := by
    rw [← lintegral_const_mul _ hg_comp_meas]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := hs
    have hbs0 : 0 < b * s := mul_pos hb hs0
    have hs_eq : ENNReal.ofReal (s ^ (α / 2 - 1)) =
        ENNReal.ofReal (b ^ (1 - α / 2)) * ENNReal.ofReal ((b * s) ^ (α / 2 - 1)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _), Real.mul_rpow hb.le hs0.le,
        ← mul_assoc, ← Real.rpow_add hb]
      congr 1
      have hexp1 : 1 - α / 2 + (α / 2 - 1) = (0 : ℝ) := by ring
      rw [hexp1, Real.rpow_zero, one_mul]
    dsimp only [g]
    rw [max_eq_left hbs0.le, hs_eq, mul_assoc]
  rw [hconv, setLIntegral_comp_mul_left_Ioi hg_meas hb, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
  have hexp : b ^ (1 - α / 2) * b⁻¹ = |ω| ^ (-α) := by
    have hb_abs : b = |ω| ^ (2 : ℝ) := by
      dsimp only [b]
      rw [← sq_abs, Real.rpow_two]
    rw [← Real.rpow_neg_one b, ← Real.rpow_add hb]
    have h1 : (1 - α / 2 + -1 : ℝ) = - (α / 2) := by ring
    rw [h1, hb_abs, ← Real.rpow_mul (abs_nonneg ω)]
    congr 1
    ring
  rw [hexp]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  dsimp only [g]
  rw [max_eq_left hu.out.le]

/-- **Integrated homogeneous change of variables (`eq:homogeneous-change`).** For every `ω ≠ 0`
and measurable `F : H → ℝ≥0∞`,
`∫⁻ a, F (ω • a) ∂ν_α = ENNReal.ofReal (|ω| ^ (-α)) * ∫⁻ ξ, F ξ ∂ν_α`. -/
theorem lintegral_smul_homogeneousGaussianMixture (P : H →L[ℝ] H) (α : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    {F : H → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ a, F (ω • a) ∂homogeneousGaussianMixture P α =
      ENNReal.ofReal (|ω| ^ (-α)) * ∫⁻ ξ, F ξ ∂homogeneousGaussianMixture P α := by
  rw [← lintegral_map hF (by fun_prop : Measurable fun a : H ↦ ω • a),
    map_smul_homogeneousGaussianMixture P α hω, lintegral_smul_measure, smul_eq_mul]

/-- **Open-set positivity (`IsOpenPosMeasure`) of `homogeneousGaussianMixture`.** When `P` is
positive, trace-class, and injective (`LinearMap.ker P = ⊥`), `homogeneousGaussianMixture P α`
assigns strictly positive measure to every nonempty open subset of `H`. -/
theorem isOpenPosMeasure_homogeneousGaussianMixture {P : H →L[ℝ] H} (hpos : P.IsPositive)
    (htc : P ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hker : LinearMap.ker (P : H →ₗ[ℝ] H) = ⊥) (α : ℝ) :
    (homogeneousGaussianMixture P α).IsOpenPosMeasure := by
  refine ⟨fun U hU hne ↦ ?_⟩
  rw [homogeneousGaussianMixture_apply P α hU.measurableSet]
  let f : ℝ → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal ((max s 0) ^ (α / 2 - 1)) * hilbertGaussian 0 ((2 * max s 0) • P) U
  have hf_meas : Measurable f :=
    ((ENNReal.measurable_ofReal.comp ((measurable_id.max measurable_const).pow_const _))).mul
      (measurable_hilbertGaussian_two_mul_smul_apply P hU.measurableSet)
  have heq : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (α / 2 - 1)) *
      hilbertGaussian 0 ((2 * s) • P) U) = ∫⁻ s in Ioi (0 : ℝ), f s := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    dsimp only [f]
    rw [max_eq_left hs.out.le]
  rw [heq]
  refine (lintegral_pos_iff_support hf_meas).2 ?_ |>.ne'
  have hsupp_meas : MeasurableSet (Function.support f) :=
    hf_meas (measurableSet_singleton 0).compl
  have hsub : Ioi (0 : ℝ) ⊆ Function.support f ∩ Ioi (0 : ℝ) := by
    intro s hs
    have hs_pos : 0 < s := hs
    refine ⟨?_, hs⟩
    rw [Function.mem_support]
    dsimp only [f]
    rw [max_eq_left hs_pos.le]
    refine mul_ne_zero (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hs_pos _)).ne' ?_
    have h2s_pos : 0 < 2 * s := by positivity
    have hpos_s : ((2 * s) • P).IsPositive := isPositive_smul_nonneg hpos h2s_pos.le
    have htc_s : (2 * s) • P ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
      Submodule.smul_mem _ (2 * s) htc
    have hker_s :
        LinearMap.ker (centeredCovarianceOperator (hilbertGaussian 0 ((2 * s) • P)) : H →ₗ[ℝ] H) =
          ⊥ := by
      rw [centeredCovarianceOperator_hilbertGaussian 0 hpos_s htc_s, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, smul_apply, smul_eq_zero] at hx
      rcases hx with h0 | hPx
      · linarith
      · exact (Submodule.eq_bot_iff _).1 hker x hPx
    have hop := IsGaussian.isOpenPosMeasure_of_ker_centeredCovarianceOperator_eq_bot hker_s
    exact hop.open_pos U hU hne
  rw [Measure.restrict_apply hsupp_meas]
  have hvol : (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ)) := by simp
  exact hvol.trans_le (measure_mono hsub)

/-- **Full topological support of `homogeneousGaussianMixture`.** Whenever `P` is positive,
trace-class, and injective, `(homogeneousGaussianMixture P α).support = Set.univ`. -/
theorem support_homogeneousGaussianMixture_eq_univ {P : H →L[ℝ] H} (hpos : P.IsPositive)
    (htc : P ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hker : LinearMap.ker (P : H →ₗ[ℝ] H) = ⊥) (α : ℝ) :
    (homogeneousGaussianMixture P α).support = Set.univ := by
  have := isOpenPosMeasure_homogeneousGaussianMixture hpos htc hker α
  exact Measure.support_eq_univ

end HomogeneityAndSupport

/-! ### Infinite-dimensional witness on `ℓ²(ℕ, ℝ)` -/

section Witness

/-- Non-vacuous infinite-dimensional witness on `ℓ²(ℕ, ℝ)`: the diagonal operator `P` with
eigenvalues `2^{-(n+1)}` induces a `homogeneousGaussianMixture P 1` with infinite total mass, full
topological support `Set.univ`, and exact `|ω|⁻¹` dilation scaling. -/
theorem exists_homogeneousGaussianMixture_l2_witness :
    let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    have : SecondCountableTopology ℓ^2(ℕ, ℝ) := UniformSpace.secondCountable_of_separable ℓ^2(ℕ, ℝ)
    ∃ P : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ),
      P.IsPositive ∧
      P ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule ∧
      LinearMap.ker (P : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) = ⊥ ∧
      homogeneousGaussianMixture P 1 Set.univ = ∞ ∧
      (homogeneousGaussianMixture P 1).support = Set.univ ∧
      (homogeneousGaussianMixture P 1).map (fun a : ℓ^2(ℕ, ℝ) ↦ (2 : ℝ) • a) =
        ENNReal.ofReal ((2 : ℝ) ^ (-(1 : ℝ))) • homogeneousGaussianMixture P 1 := by
  let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
  have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
  have : SecondCountableTopology ℓ^2(ℕ, ℝ) := UniformSpace.secondCountable_of_separable ℓ^2(ℕ, ℝ)
  let b : HilbertBasis ℕ ℝ ℓ^2(ℕ, ℝ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ^2(ℕ, ℝ))
  let lam : ℕ → ℝ := fun n ↦ ((2 : ℝ)⁻¹) ^ (n + 1)
  have hlam_pos (n : ℕ) : 0 < lam n := by positivity
  have hsum_abs : Summable fun n : ℕ ↦ |lam n| :=
    ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
      (2 : ℝ)⁻¹).congr fun n ↦ by rw [abs_of_pos (hlam_pos n)]; dsimp only [lam]; ring
  have h_bdd : Memℓp lam ∞ := by
    refine memℓp_infty_iff.2 ⟨1, Set.forall_mem_range.2 fun n ↦ ?_⟩
    rw [Real.norm_of_nonneg (hlam_pos n).le]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  let P := hilbertBasisDiagCLM b lam
  have hpos : P.IsPositive := isPositive_hilbertBasisDiagCLM b fun n ↦ (hlam_pos n).le
  have htc : P ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule := hilbertBasisDiagCLM_mem_traceClass b hsum_abs
  have hker : LinearMap.ker (P : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) = ⊥ :=
    (ker_hilbertBasisDiagCLM_eq_bot_iff b h_bdd).2 fun n ↦ (hlam_pos n).ne'
  refine ⟨P, hpos, htc, hker, homogeneousGaussianMixture_univ_eq_top P 1,
    support_homogeneousGaussianMixture_eq_univ hpos htc hker 1, ?_⟩
  simpa using map_smul_homogeneousGaussianMixture P 1 (ω := 2) (by norm_num)

end Witness

end ProbabilityTheory
