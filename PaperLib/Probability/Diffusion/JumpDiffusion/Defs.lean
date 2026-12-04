module

public import PaperLib.Probability.Diffusion.JumpDiffusion.Basic
public import PaperLib.Probability.Diffusion.JumpDiffusion.StableMeasure
public import PaperLib.Probability.StochasticIntegration.EuclideanIntegral
public import PaperLib.Probability.StochasticIntegration.PoissonIntegral.Measure
public import Mathlib.Probability.Kernel.Invariance

import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlow
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Symmetric Jump-Diffusion SDE Realizations, Scaling Laws, and Base Witnesses

Canonical difference generators, $\alpha$-stable scaling laws, and genuine stochastic-integral
realization structures for Euclidean jump-diffusion stochastic differential equations driven by
symmetric pure-jump Lévy processes:

1. **Synchronous-coupling difference generator** (`jumpSDEDiffGenerator`):
   the difference operator on $\mathbb{R}^d \times \mathbb{R}^d$ pairing drift differences
   $f(y_1) - f(y_2)$ and compensated jump differences $(\delta(y_1) - \delta(y_2)) h$ against $\nu$.
2. **Exact $\alpha$-stable scaling laws**
   (`PaperLib.ProbabilityTheory.symmetricCosineExponent_smul_of_map_smul`,
   `PaperLib.ProbabilityTheory.jumpDiffusionGenerator_timeRescale`,
   `PaperLib.ProbabilityTheory.jumpSDEDiffGenerator_timeRescale`): exact covariance of symmetric
   cosine exponents, single-point jump-diffusion generators, and difference generators under
   $\alpha$-homogeneous spatial dilations.
3. **Filtered symmetric Lévy drivers and stochastic-integral SDE realizations**:
   `PaperLib.ProbabilityTheory.HasSymmetricLevyDriver`,
   `PaperLib.ProbabilityTheory.jumpSDESmallIntegrand`,
   `PaperLib.ProbabilityTheory.jumpSDEJumpIntegral`,
   `PaperLib.ProbabilityTheory.jumpSDETransitionKernel`,
   `PaperLib.ProbabilityTheory.HasCadlagJumpSDEFlow`, and
   `PaperLib.ProbabilityTheory.IsSymmetricJumpSDERealization`, indexed on $\mathbb{R}_{\ge 0}$,
   using `ProbabilityTheory.IsFilteredPoissonRandomMeasure` with $\mathcal{F}$-independent Lévy
   increments, pathwise jump-counting coupling between $N$ and $L$, and compensated-plus-Poisson
   stochastic integration.
4. **Deterministic ODE base case at $\nu = 0$ and dissipativity sharpness**:
   unconditional realization of $(f, \delta, 0)$ via `pathwiseFlow`
   (`PaperLib.ProbabilityTheory.exists_isSymmetricJumpSDERealization_zero_levyMeasure`) and
   non-existence of invariant Borel probability measures for nonzero constant-drift translation
   semigroups (`PaperLib.ProbabilityTheory.not_exists_invariant_probMeasure_translation_semigroup`).

## Main declarations

* `PaperLib.ProbabilityTheory.jumpSDEDiffGenerator`,
  `PaperLib.ProbabilityTheory.jumpSDEDiffGenerator_def`,
  `PaperLib.ProbabilityTheory.jumpSDEDiffGenerator_diag`,
  `PaperLib.ProbabilityTheory.jumpSDEDiffGenerator_zero_measure`,
  `PaperLib.ProbabilityTheory.jumpSDEDiffGenerator_const`.
* `PaperLib.ProbabilityTheory.symmetricCosineExponent_smul_of_map_smul`,
  `PaperLib.ProbabilityTheory.jumpDiffusionGenerator_timeRescale`,
  `PaperLib.ProbabilityTheory.jumpSDEDiffGenerator_timeRescale`.
* `PaperLib.ProbabilityTheory.HasSymmetricLevyDriver`,
  `PaperLib.ProbabilityTheory.HasSymmetricLevyDriver.sigmaFinite`,
  `PaperLib.ProbabilityTheory.HasSymmetricLevyDriver.isProbabilityMeasure`.
* `PaperLib.ProbabilityTheory.jumpSDESmallIntegrand`,
  `PaperLib.ProbabilityTheory.jumpSDEJumpIntegral`,
  `PaperLib.ProbabilityTheory.jumpSDETransitionKernel`,
  `PaperLib.ProbabilityTheory.isMarkovKernel_jumpSDETransitionKernel`.
* `PaperLib.ProbabilityTheory.HasCadlagJumpSDEFlow`,
  `PaperLib.ProbabilityTheory.HasCadlagJumpSDEFlow.adapted_Y`,
  `PaperLib.ProbabilityTheory.HasCadlagJumpSDEFlow.stronglyMeasurable_Y_at`,
  `PaperLib.ProbabilityTheory.HasCadlagJumpSDEFlow.measurable_Y_at`,
  `PaperLib.ProbabilityTheory.HasCadlagJumpSDEFlow.transitionKernel`.
* `PaperLib.ProbabilityTheory.IsSymmetricJumpSDERealization`,
  `PaperLib.ProbabilityTheory.IsSymmetricJumpSDERealization.isProbabilityMeasure`,
  `PaperLib.ProbabilityTheory.IsSymmetricJumpSDERealization.isLevyMeasure`,
  `PaperLib.ProbabilityTheory.IsSymmetricJumpSDERealization.transitionKernel`,
  `PaperLib.ProbabilityTheory.IsSymmetricJumpSDERealization.isMarkovKernel_transitionKernel`.
* `PaperLib.ProbabilityTheory.exists_isSymmetricJumpSDERealization_zero_levyMeasure`,
  `PaperLib.ProbabilityTheory.not_exists_invariant_probMeasure_translation_semigroup`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
  TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Synchronous-coupling difference generator -/

section DiffGenerator

variable {d : ℕ}

/-- **Synchronous-coupling difference generator** acting on a test function
`v : EuclideanSpace ℝ (Fin d) → ℝ` at a pair of states `(y₁, y₂)`: combines the drift difference
pairing `fderiv ℝ v (y₁ - y₂) (f y₁ - f y₂)` with the compensated nonlocal jump increment driven
by `δ y₁ - δ y₂` against `ν`. -/
def jumpSDEDiffGenerator (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ v (y₁ - y₂) (f y₁ - f y₂) +
    ∫ h in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
      (v ((y₁ - y₂) + (δ y₁ - δ y₂) h) - v (y₁ - y₂) -
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
          (fun h' ↦ fderiv ℝ v (y₁ - y₂) ((δ y₁ - δ y₂) h')) h) ∂ν

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.jumpSDEDiffGenerator`. -/
theorem jumpSDEDiffGenerator_def (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    jumpSDEDiffGenerator f δ ν v y₁ y₂ =
      fderiv ℝ v (y₁ - y₂) (f y₁ - f y₂) +
        ∫ h in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
          (v ((y₁ - y₂) + (δ y₁ - δ y₂) h) - v (y₁ - y₂) -
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
              (fun h' ↦ fderiv ℝ v (y₁ - y₂) ((δ y₁ - δ y₂) h')) h) ∂ν := by rfl

@[simp]
theorem jumpSDEDiffGenerator_diag (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    jumpSDEDiffGenerator f δ ν v y y = 0 := by simp [jumpSDEDiffGenerator_def]

@[simp]
theorem jumpSDEDiffGenerator_zero_measure (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    jumpSDEDiffGenerator f δ 0 v y₁ y₂ = fderiv ℝ v (y₁ - y₂) (f y₁ - f y₂) := by
  simp [jumpSDEDiffGenerator_def]

@[simp]
theorem jumpSDEDiffGenerator_const (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    jumpSDEDiffGenerator f δ ν (fun _ ↦ c) y₁ y₂ = 0 := by simp [jumpSDEDiffGenerator_def]

end DiffGenerator

/-! ### 2. Exact $\alpha$-stable scaling laws -/

section ScalingLaws

/-- Positive dilation homogeneity of `symmetricCosineExponent` under an $\alpha$-scaling jump
measure `ν`: if `ν.map (r • ·) = r ^ α • ν` for `r > 0`, then
`symmetricCosineExponent ν (r • ξ) = r ^ α * symmetricCosineExponent ν ξ`. -/
theorem symmetricCosineExponent_smul_of_map_smul {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {α r : ℝ} (hr : 0 < r)
    (hmap : ν.map (fun z ↦ r • z) = ENNReal.ofReal (r ^ α) • ν)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    symmetricCosineExponent ν (r • ξ) = r ^ α * symmetricCosineExponent ν ξ := by
  rw [symmetricCosineExponent_def, symmetricCosineExponent_def]
  have hinner : ∀ z : EuclideanSpace ℝ (Fin d), ⟪r • ξ, z⟫_ℝ = ⟪ξ, r • z⟫_ℝ := fun z ↦ by
    rw [real_inner_smul_left, real_inner_smul_right]
  simp_rw [hinner]
  let φ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    Homeomorph.smulOfNeZero r hr.ne'
  have hchg := φ.measurableEmbedding.integral_map (μ := ν) (fun w ↦ Real.cos ⟪ξ, w⟫_ℝ - 1)
  have hφ_eq : (fun x ↦ Real.cos ⟪ξ, φ x⟫_ℝ - 1) = fun z ↦ Real.cos ⟪ξ, r • z⟫_ℝ - 1 := rfl
  have hmap' : ν.map φ = ENNReal.ofReal (r ^ α) • ν := hmap
  rw [hφ_eq, hmap', integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hr α).le] at hchg
  exact hchg.symm

private lemma integrableOn_and_setIntegral_cutoff_diff_zero {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (hsymm : ν.map Neg.neg = ν) {c : ℝ} (hc : 0 < c)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    let D : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator L w -
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) c).indicator L w
    IntegrableOn D ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) ν ∧
      ∫ w in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))), D w ∂ν = 0 := by
  intro D
  let r₁ : ℝ := min 1 c; let r₂ : ℝ := max 1 c
  have hr₁ : 0 < r₁ := lt_min zero_lt_one hc
  let B0 (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 r
  let A : Set (EuclideanSpace ℝ (Fin d)) := B0 r₂ \ B0 r₁
  have hA_meas : MeasurableSet A :=
    isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet
  have hνA_lt : ν A < ⊤ :=
    (measure_mono fun w hw ↦ (not_le.mp (by simpa [B0, Metric.mem_closedBall] using hw.2)).le
      ).trans_lt (hν.measure_norm_ge_lt_top hr₁)
  have : IsFiniteMeasure (ν.restrict A) := isFiniteMeasure_restrict.mpr hνA_lt.ne
  have hD_meas : Measurable D :=
    (L.measurable.indicator isClosed_closedBall.measurableSet).sub
      (L.measurable.indicator isClosed_closedBall.measurableSet)
  have hD_supp : ∀ w ∉ A, D w = 0 := fun w hw ↦ by
    by_cases hw1 : w ∈ B0 r₁
    · have hle : ‖w‖ ≤ r₁ := by simpa [B0, Metric.mem_closedBall] using hw1
      have hm1 : w ∈ B0 1 := by simp [B0, Metric.mem_closedBall, hle.trans (min_le_left 1 c)]
      have hmc : w ∈ B0 c := by simp [B0, Metric.mem_closedBall, hle.trans (min_le_right 1 c)]
      simp [D, B0, hm1, hmc]
    · have hgt : r₂ < ‖w‖ := not_le.mp
        (by simpa [B0, Metric.mem_closedBall] using (fun h2 ↦ hw ⟨h2, hw1⟩))
      have hm1 : w ∉ B0 1 := by
        simp [B0, Metric.mem_closedBall, not_le.mpr ((le_max_left 1 c).trans_lt hgt)]
      have hmc : w ∉ B0 c := by
        simp [B0, Metric.mem_closedBall, not_le.mpr ((le_max_right 1 c).trans_lt hgt)]
      simp [D, B0, hm1, hmc]
  have hD_eq_ind : A.indicator D = D := by ext w; by_cases hw : w ∈ A <;> simp [hw, hD_supp w]
  have hD_int_A : IntegrableOn D A ν := by
    refine Integrable.of_bound hD_meas.aestronglyMeasurable (2 * ‖L‖ * r₂) ?_
    filter_upwards [ae_restrict_mem hA_meas] with w hw
    have hw_norm : ‖w‖ ≤ r₂ := by simpa [B0, Metric.mem_closedBall] using hw.1
    have hLw : ‖L w‖ ≤ ‖L‖ * r₂ :=
      (L.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw_norm (norm_nonneg L))
    calc ‖D w‖ ≤ ‖(B0 1).indicator L w‖ + ‖(B0 c).indicator L w‖ := norm_sub_le _ _
      _ ≤ ‖L‖ * r₂ + ‖L‖ * r₂ := add_le_add ((norm_indicator_le_norm_self L w).trans hLw)
          ((norm_indicator_le_norm_self L w).trans hLw)
      _ = 2 * ‖L‖ * r₂ := by ring
  refine ⟨(hD_eq_ind ▸ hD_int_A.integrable_indicator hA_meas : Integrable D ν).integrableOn, ?_⟩
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) := Homeomorph.neg _
  have hrest_neg : (ν.restrict ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))).map e =
      ν.restrict ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
    ext S hS
    rw [e.measurableEmbedding.map_apply, Measure.restrict_apply (e.continuous.measurable hS),
      Measure.restrict_apply hS]
    have hpre : e ⁻¹' S ∩ {0}ᶜ = Neg.neg ⁻¹' (S ∩ {0}ᶜ) := by ext z; simp [e]
    rw [hpre, ← Measure.map_apply measurable_neg (hS.inter (measurableSet_singleton 0).compl),
      hsymm]
  have hchg := e.measurableEmbedding.integral_map
    (μ := ν.restrict ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) D
  rw [hrest_neg] at hchg
  have hodd : ∀ w, D (e w) = -D w := fun w ↦ by
    change D (-w) = -D w
    have hb1 : (-w ∈ B0 1) ↔ w ∈ B0 1 := by simp [B0, Metric.mem_closedBall]
    have hbc : (-w ∈ B0 c) ↔ w ∈ B0 c := by simp [B0, Metric.mem_closedBall]
    by_cases h1 : w ∈ B0 1 <;> by_cases hc' : w ∈ B0 c <;> simp [D, B0, hb1, hbc, h1, hc', map_neg]
  simp_rw [hodd, integral_neg] at hchg
  linarith

private lemma setIntegral_compensated_jump_smul {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (hsymm : ν.map Neg.neg = ν) {α : ℝ}
    (hscale : ∀ ⦃r : ℝ⦄, 0 < r → ν.map (fun z ↦ r • z) = ENNReal.ofReal (r ^ α) • ν)
    {c : ℝ} (hc : 0 < c) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    (∫ z in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
      (g (c • z) - (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun z' ↦ L (c • z')) z) ∂ν) =
      c ^ α * ∫ w in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        (g w - (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator L w) ∂ν := by
  let φ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    Homeomorph.smulOfNeZero c hc.ne'
  have hrest_map : (ν.restrict ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))).map φ =
      ENNReal.ofReal (c ^ α) • ν.restrict ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
    ext S hS
    rw [φ.measurableEmbedding.map_apply, Measure.restrict_apply (φ.continuous.measurable hS),
      smul_apply, smul_eq_mul, Measure.restrict_apply hS]
    have hpre : φ ⁻¹' S ∩ {0}ᶜ = (fun z ↦ c • z) ⁻¹' (S ∩ {0}ᶜ) := by
      ext z; simp [φ, Homeomorph.smulOfNeZero_apply, smul_eq_zero_iff_right hc.ne']
    rw [hpre, ← Measure.map_apply (measurable_const_smul c)
      (hS.inter (measurableSet_singleton 0).compl), hscale hc, smul_apply, smul_eq_mul]
  let Fc : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    g w - (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) c).indicator L w
  let F1 : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    g w - (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator L w
  have hcomp_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦
      g (c • z) - (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun z' ↦ L (c • z')) z) = fun z ↦ Fc (φ z) := by
    ext z
    have hball : (z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ↔
        c • z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) c := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact ⟨fun hz ↦ by simpa only [mul_one] using mul_le_mul_of_nonneg_left hz hc.le,
        fun hz ↦ le_of_mul_le_mul_left (by simpa only [mul_one] using hz) hc⟩
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
    · simp [Fc, φ, Homeomorph.smulOfNeZero_apply, hz, hball.mp hz]
    · simp [Fc, φ, Homeomorph.smulOfNeZero_apply, hz, mt hball.mpr hz]
  have hchg := φ.measurableEmbedding.integral_map
    (μ := ν.restrict ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) Fc
  rw [hrest_map, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hc α).le] at hchg
  rw [hcomp_eq, ← hchg]; congr 1
  obtain ⟨hD_int, hD_zero⟩ := integrableOn_and_setIntegral_cutoff_diff_zero hν hsymm hc L
  let D : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator L w -
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) c).indicator L w
  have hFc_eq : Fc = fun w ↦ F1 w + D w := by ext w; dsimp [Fc, F1, D]; ring
  by_cases hF1 : IntegrableOn F1 ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) ν
  · rw [hFc_eq, integral_add hF1 hD_int, hD_zero, add_zero]
  · have hFc : ¬ IntegrableOn Fc ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) ν := fun hFc_int ↦ by
      have heq : Fc - D = F1 := by ext w; dsimp [Fc, F1, D]; ring
      exact hF1 (heq ▸ hFc_int.sub hD_int)
    rw [integral_undef hFc, integral_undef hF1]

/-- **Exact $\alpha$-stable scaling of `jumpDiffusionGenerator`**: for any symmetric Lévy measure
`ν` satisfying `ν.map (r • ·) = r ^ α • ν` (`α > 0`, `r > 0`) and any `ε > 0`, rescaling drift by
`ε⁻¹` and dispersion by `ε ^ (-1 / α)` multiplies `jumpDiffusionGenerator` by `ε⁻¹`. -/
theorem jumpDiffusionGenerator_timeRescale {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (hsymm : ν.map Neg.neg = ν) {α ε : ℝ} (hα : 0 < α)
    (hscale : ∀ ⦃r : ℝ⦄, 0 < r → ν.map (fun z ↦ r • z) = ENNReal.ofReal (r ^ α) • ν)
    (hε : 0 < ε) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    jumpDiffusionGenerator (ε⁻¹ • f) (ε ^ (-1 / α) • δ) ν u y =
      ε⁻¹ * jumpDiffusionGenerator f δ ν u y := by
  let c : ℝ := ε ^ (-1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos hε _
  have hcα : c ^ α = ε⁻¹ := by
    rw [← Real.rpow_mul hε.le, div_mul_cancel₀ (-1) hα.ne', Real.rpow_neg_one]
  rw [jumpDiffusionGenerator_def, jumpDiffusionGenerator_def]
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (fderiv ℝ u y).comp (δ y)
  have hjump := setIntegral_compensated_jump_smul hν hsymm hscale hc
    (fun w ↦ u (y + δ y w) - u y) L
  have hlhs : (∫ z in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
      (u (y + (c • δ) y z) - u y - (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun z' ↦ fderiv ℝ u y ((c • δ) y z')) z) ∂ν) =
      ∫ z in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        ((u (y + δ y (c • z)) - u y) -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun z' ↦ L (c • z')) z) ∂ν := by
    congr 1; ext z
    simp only [L, ContinuousLinearMap.comp_apply, Pi.smul_apply, smul_apply, map_smul]
  change (∫ z in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
      (u (y + (c • δ) y z) - u y - (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun z' ↦ fderiv ℝ u y ((c • δ) y z')) z) ∂ν) + fderiv ℝ u y ((ε⁻¹ • f) y) = _
  rw [hlhs, hjump, hcα, Pi.smul_apply, map_smul, smul_eq_mul, mul_add]
  rfl

/-- **Exact $\alpha$-stable scaling of `jumpSDEDiffGenerator`**: for any symmetric Lévy measure
`ν` satisfying `ν.map (r • ·) = r ^ α • ν` (`α > 0`, `r > 0`) and any `ε > 0`, rescaling drift by
`ε⁻¹` and dispersion by `ε ^ (-1 / α)` multiplies `jumpSDEDiffGenerator` by `ε⁻¹`. -/
theorem jumpSDEDiffGenerator_timeRescale {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (hsymm : ν.map Neg.neg = ν) {α ε : ℝ} (hα : 0 < α)
    (hscale : ∀ ⦃r : ℝ⦄, 0 < r → ν.map (fun z ↦ r • z) = ENNReal.ofReal (r ^ α) • ν)
    (hε : 0 < ε) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    jumpSDEDiffGenerator (ε⁻¹ • f) (ε ^ (-1 / α) • δ) ν v y₁ y₂ =
      ε⁻¹ * jumpSDEDiffGenerator f δ ν v y₁ y₂ := by
  let c : ℝ := ε ^ (-1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos hε _
  have hcα : c ^ α = ε⁻¹ := by
    rw [← Real.rpow_mul hε.le, div_mul_cancel₀ (-1) hα.ne', Real.rpow_neg_one]
  rw [jumpSDEDiffGenerator_def, jumpSDEDiffGenerator_def]
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (fderiv ℝ v (y₁ - y₂)).comp (δ y₁ - δ y₂)
  have hjump := setIntegral_compensated_jump_smul hν hsymm hscale hc
    (fun w ↦ v ((y₁ - y₂) + (δ y₁ - δ y₂) w) - v (y₁ - y₂)) L
  have hlhs : (∫ h in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
      (v ((y₁ - y₂) + ((c • δ) y₁ - (c • δ) y₂) h) - v (y₁ - y₂) -
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
          (fun h' ↦ fderiv ℝ v (y₁ - y₂) (((c • δ) y₁ - (c • δ) y₂) h')) h) ∂ν) =
      ∫ h in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        ((v ((y₁ - y₂) + (δ y₁ - δ y₂) (c • h)) - v (y₁ - y₂)) -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun h' ↦ L (c • h')) h) ∂ν := by
    congr 1; ext h
    have hdiff : ∀ z, ((c • δ) y₁ - (c • δ) y₂) z = (δ y₁ - δ y₂) (c • z) := fun z ↦ by
      simp [smul_sub, map_smul]
    simp only [L, ContinuousLinearMap.comp_apply, hdiff]
  change fderiv ℝ v (y₁ - y₂) ((ε⁻¹ • f) y₁ - (ε⁻¹ • f) y₂) +
      (∫ h in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        (v ((y₁ - y₂) + ((c • δ) y₁ - (c • δ) y₂) h) - v (y₁ - y₂) -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun h' ↦ fderiv ℝ v (y₁ - y₂) (((c • δ) y₁ - (c • δ) y₂) h')) h) ∂ν) = _
  have hdrift : fderiv ℝ v (y₁ - y₂) ((ε⁻¹ • f) y₁ - (ε⁻¹ • f) y₂) =
      ε⁻¹ * fderiv ℝ v (y₁ - y₂) (f y₁ - f y₂) := by
    rw [show (ε⁻¹ • f) y₁ - (ε⁻¹ • f) y₂ = ε⁻¹ • (f y₁ - f y₂) by simp [smul_sub],
      map_smul, smul_eq_mul]
  rw [hlhs, hjump, hcα, hdrift, mul_add]
  rfl

end ScalingLaws

/-! ### 3. Filtered symmetric Lévy drivers and stochastic-integral jump-SDE realizations -/

section RealizationStructures

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- **Filtered symmetric pure-jump Lévy driver**: `ν` is a reflection-symmetric Lévy measure on
`EuclideanSpace ℝ (Fin d)`, `L : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)` is an `ℱ`-adapted càdlàg
process starting at `0` with `ℱ`-independent increments realizing `pureJumpLevyTriplet ν hν` on
`(Ω, μ)`, and `N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))` is a filtered Poisson random
measure (`IsFilteredPoissonRandomMeasure`) coupled pathwise to the jumps of `L`. -/
structure HasSymmetricLevyDriver
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (μ : Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) (L : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))) : Prop where
  /-- The jump intensity measure `ν` is a Lévy measure on `ℝ^d`. -/
  isLevyMeasure : IsLevyMeasure ν
  /-- Reflection symmetry `ν.map Neg.neg = ν` of the jump measure `ν`. -/
  map_neg_eq : ν.map Neg.neg = ν
  /-- `L` realizes the pure-jump Lévy triplet `(0, 0, ν)` on `(Ω, μ)`. -/
  isLevyTripletProcess : IsLevyTripletProcess (pureJumpLevyTriplet ν isLevyMeasure) L μ
  /-- `L` is strongly `ℱ`-adapted on `ℝ≥0`. -/
  stronglyAdapted_L : StronglyAdapted ℱ L
  /-- Increments `L t - L s` (`s ≤ t`) are independent of `ℱ s` under `μ`. -/
  indep_incr : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    Indep (.comap (fun ω ↦ L t ω - L s ω) inferInstance) (ℱ s) μ
  /-- Every sample path `t ↦ L t ω` is càdlàg on `ℝ≥0`. -/
  isCadlag_L : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ L t ω)
  /-- Initial condition `L 0 ω = 0`. -/
  zero_L : ∀ ω, L 0 ω = 0
  /-- `N` is a filtered Poisson random measure on `ℝ≥0 × ℝ^d` with intensity `nnvolume × ν`. -/
  isFilteredPoissonRandomMeasure : IsFilteredPoissonRandomMeasure ℱ N ν μ
  /-- Almost surely, `N ω` coincides with the jump counting measure of `L · ω` on
  `(0, ∞) × (ℝ^d \ {0})`. -/
  ae_jumpCount_eq : ∀ᵐ ω ∂μ, ∀ {S : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d))},
    MeasurableSet S →
      N ω S = ∑' s : ℝ≥0,
        ({u : ℝ≥0 | 0 < u ∧ pathJump (fun r : ℝ ↦ L r.toNNReal ω) (u : ℝ) ≠ 0 ∧
            (u, pathJump (fun r : ℝ ↦ L r.toNNReal ω) (u : ℝ)) ∈ S}).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) s

namespace HasSymmetricLevyDriver

variable {ν : Measure (EuclideanSpace ℝ (Fin d))} {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {L : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}

/-- Automatic `σ`-finiteness of the Lévy jump measure `ν`. -/
theorem sigmaFinite (h : HasSymmetricLevyDriver ν μ ℱ L N) : SigmaFinite ν :=
  h.isLevyMeasure.sigmaFinite

/-- The underlying sample measure `μ` of a symmetric Lévy driver is a probability measure. -/
theorem isProbabilityMeasure (h : HasSymmetricLevyDriver ν μ ℱ L N) : IsProbabilityMeasure μ :=
  h.isFilteredPoissonRandomMeasure.isProbabilityMeasure

end HasSymmetricLevyDriver

/-- Small-jump compensated-Poisson integrand
`z ↦ 1_{‖z‖ ≤ R}(z) · δ(Y_{s-}^y(ω)) z` in `EuclideanSpace ℝ (Fin d)`. -/
def jumpSDESmallIntegrand
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (s : ℝ≥0) (ω : Ω) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
    (fun z' ↦ δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (s : ℝ)) z') z

omit mΩ in
/-- Definitional unfolding of `PaperLib.ProbabilityTheory.jumpSDESmallIntegrand`. -/
theorem jumpSDESmallIntegrand_def
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    jumpSDESmallIntegrand δ Y y R = fun (s : ℝ≥0) ω z ↦
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
        (fun z' ↦ δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (s : ℝ)) z') z := by rfl

omit mΩ in
/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.jumpSDESmallIntegrand`. -/
@[simp, grind =]
theorem jumpSDESmallIntegrand_apply
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (s : ℝ≥0) (ω : Ω) (z : EuclideanSpace ℝ (Fin d)) :
    jumpSDESmallIntegrand δ Y y R s ω z =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
        (fun z' ↦ δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (s : ℝ)) z') z := by rfl

/-- Stochastic jump-integral process
`M_t^y(ω) = ∫_{(0, t] × {‖z‖ ≤ 1}} δ(Y_{s-}^y) z dÑ + ∫_{(0, t] × {‖z‖ > 1}} δ(Y_{s-}^y) z dN`
associated to `(ℱ, N, ν, μ, δ, Y)`. -/
def jumpSDEJumpIntegral
    (ℱ : Filtration ℝ≥0 mΩ) (N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (μ : Measure Ω)
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  euclideanCompensatedPoissonIntegral ℱ N ν μ (jumpSDESmallIntegrand δ Y y 1) t ω +
    ∫ p in Set.Ioc (0 : ℝ≥0) t ×ˢ
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
      δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2 ∂(N ω)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.jumpSDEJumpIntegral`. -/
theorem jumpSDEJumpIntegral_def
    (ℱ : Filtration ℝ≥0 mΩ) (N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (μ : Measure Ω)
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    jumpSDEJumpIntegral ℱ N ν μ δ Y = fun y t ω ↦
      euclideanCompensatedPoissonIntegral ℱ N ν μ (jumpSDESmallIntegrand δ Y y 1) t ω +
        ∫ p in Set.Ioc (0 : ℝ≥0) t ×ˢ
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
          δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2 ∂(N ω) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.jumpSDEJumpIntegral`. -/
@[simp, grind =]
theorem jumpSDEJumpIntegral_apply
    (ℱ : Filtration ℝ≥0 mΩ) (N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (μ : Measure Ω)
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    jumpSDEJumpIntegral ℱ N ν μ δ Y y t ω =
      euclideanCompensatedPoissonIntegral ℱ N ν μ (jumpSDESmallIntegrand δ Y y 1) t ω +
        ∫ p in Set.Ioc (0 : ℝ≥0) t ×ˢ
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
          δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2 ∂(N ω) := by rfl

/-- Canonical one-time transition kernel `y ↦ μ.map (Y y t)` attached to a jointly measurable
stochastic flow `Y : ℝ^d → ℝ≥0 → Ω → ℝ^d` on a finite-measure space `(Ω, μ)`. -/
def jumpSDETransitionKernel (μ : Measure Ω) [SFinite μ]
    (Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hY : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ≥0 × Ω ↦ Y q.1 q.2.1 q.2.2))
    (t : ℝ≥0) : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun y := μ.map (Y y t)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have hYt : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ Y p.1 t p.2) :=
      hY.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have hind : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Y p.1 t p.2)) :=
      (measurable_const.indicator hB).comp hYt
    have heq : (fun y ↦ (μ.map (Y y t)) B) =
        fun y ↦ ∫⁻ ω, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Y y t ω) ∂μ := by
      ext y
      have hYy : Measurable (Y y t) := hYt.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hYy hB, ← lintegral_indicator_one (hYy hB)]
      rfl
    rw [heq]
    exact hind.lintegral_prod_right'

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.jumpSDETransitionKernel`. -/
@[simp, grind =]
theorem jumpSDETransitionKernel_apply (μ : Measure Ω) [SFinite μ]
    (Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hY : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ≥0 × Ω ↦ Y q.1 q.2.1 q.2.2))
    (t : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) :
    jumpSDETransitionKernel μ Y hY t y = μ.map (Y y t) := by rfl

/-- When `μ` is a probability measure, `jumpSDETransitionKernel μ Y hY t` is a Markov kernel at
every `t : ℝ≥0`. -/
theorem isMarkovKernel_jumpSDETransitionKernel (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hY : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ≥0 × Ω ↦ Y q.1 q.2.1 q.2.2))
    (t : ℝ≥0) : IsMarkovKernel (jumpSDETransitionKernel μ Y hY t) := by
  refine ⟨fun y ↦ ?_⟩
  rw [jumpSDETransitionKernel_apply]
  have hYy : Measurable (Y y t) :=
    hY.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact (Measure.isProbabilityMeasure_map_iff hYy.aemeasurable).mpr inferInstance

/-- **Càdlàg adapted stochastic-integral jump-SDE flow**: an indexed family
`Y : ℝ^d → ℝ≥0 → Ω → ℝ^d` solving
`Y_t^y = y + ∫_0^t f(Y_s^y) ds + ∫_{(0, t] × {‖z‖ ≤ 1}} δ(Y_{s-}^y) z dÑ`
`+ ∫_{(0, t] × {‖z‖ > 1}} δ(Y_{s-}^y) z dN`
almost surely at each `t : ℝ≥0`, with compensated small-jump `L²` integrability and almost-sure
large-jump `N ω`-integrability at every truncation radius `R > 0`. -/
structure HasCadlagJumpSDEFlow
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
    (Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Every coordinate trajectory `Y y` is strongly `ℱ`-adapted. -/
  stronglyAdapted_Y : ∀ y, StronglyAdapted ℱ (Y y)
  /-- Every sample path `t ↦ Y y t ω` is càdlàg on `ℝ≥0`. -/
  isCadlag_Y : ∀ y ω, IsCadlag (fun t : ℝ≥0 ↦ Y y t ω)
  /-- Initial condition `Y y 0 ω = y`. -/
  zero_Y : ∀ y ω, Y y 0 ω = y
  /-- Joint Borel measurability of `(y, t, ω) ↦ Y y t ω`. -/
  measurable_Y : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ≥0 × Ω ↦ Y q.1 q.2.1 q.2.2)
  /-- Almost-sure pathwise Lebesgue integrability of `s ↦ f (Y y s ω)` on `[0, t]`. -/
  integrableOn_drift_ae : ∀ y (t : ℝ≥0), ∀ᵐ ω ∂μ,
    IntegrableOn (fun s : ℝ ↦ f (Y y s.toNNReal ω)) (Set.Icc 0 (t : ℝ)) volume
  /-- Compensated-Poisson `L²` integrability of `jumpSDESmallIntegrand δ Y y R` for every `R > 0`.
  -/
  integrable_small : ∀ y {R : ℝ}, 0 < R →
    IsEuclideanCompensatedPoissonIntegrable ℱ ν μ (jumpSDESmallIntegrand δ Y y R)
  /-- Almost-sure pathwise `N ω`-integrability of the large-jump integrand on `(0, t] × {‖z‖ > R}`
  for every `R > 0`. -/
  integrable_big_ae : ∀ y {R : ℝ}, 0 < R → ∀ t : ℝ≥0, ∀ᵐ ω ∂μ,
    IntegrableOn
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
        δ (pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (p.1 : ℝ)) p.2)
      (Set.Ioc 0 t ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ) (N ω)
  /-- Stochastic-integral SDE identity `μ`-almost surely at each `(y, t)`. -/
  ae_eq_integral : ∀ y (t : ℝ≥0), ∀ᵐ ω ∂μ,
    Y y t ω = y + (∫ s in Set.Icc (0 : ℝ) (t : ℝ), f (Y y s.toNNReal ω)) +
      jumpSDEJumpIntegral ℱ N ν μ δ Y y t ω

namespace HasCadlagJumpSDEFlow

variable {ν : Measure (EuclideanSpace ℝ (Fin d))}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
  {Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- Adaptedness projection of `HasCadlagJumpSDEFlow`. -/
theorem adapted_Y (h : HasCadlagJumpSDEFlow ν f δ μ ℱ N Y)
    (y : EuclideanSpace ℝ (Fin d)) : Adapted ℱ (Y y) :=
  stronglyAdapted_iff_adapted.mp (h.stronglyAdapted_Y y)

/-- Strong `ℱ t`-measurability at a fixed time `t : ℝ≥0`. -/
theorem stronglyMeasurable_Y_at (h : HasCadlagJumpSDEFlow ν f δ μ ℱ N Y)
    (y : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : StronglyMeasurable[ℱ t] (Y y t) :=
  h.stronglyAdapted_Y y t

/-- Measurability of `Y y t` at a fixed initial point `y` and time `t : ℝ≥0`. -/
theorem measurable_Y_at (h : HasCadlagJumpSDEFlow ν f δ μ ℱ N Y)
    (y : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : Measurable (Y y t) :=
  h.measurable_Y.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Canonical one-time transition kernel family `t y ↦ μ.map (Y y t)`. -/
def transitionKernel (h : HasCadlagJumpSDEFlow ν f δ μ ℱ N Y) [SFinite μ] :
    ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  jumpSDETransitionKernel μ Y h.measurable_Y

@[simp, grind =]
theorem transitionKernel_apply (h : HasCadlagJumpSDEFlow ν f δ μ ℱ N Y) [SFinite μ]
    (t : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) :
    h.transitionKernel t y = μ.map (Y y t) := by rfl

end HasCadlagJumpSDEFlow

/-- **Filtered realization of a symmetric Lévy-driven jump SDE**: pairs a filtered symmetric
pure-jump Lévy driver `(L, N)` (`HasSymmetricLevyDriver`) with an adapted càdlàg stochastic-integral
solution flow `Y` (`HasCadlagJumpSDEFlow`). -/
structure IsSymmetricJumpSDERealization
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (L : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
    (Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The filtered symmetric pure-jump Lévy driver `(L, N)`. -/
  driver : HasSymmetricLevyDriver ν μ ℱ L N
  /-- The adapted càdlàg stochastic-integral SDE solution flow `Y`. -/
  flow : HasCadlagJumpSDEFlow ν f δ μ ℱ N Y

namespace IsSymmetricJumpSDERealization

variable {ν : Measure (EuclideanSpace ℝ (Fin d))}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {L : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
  {Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- Probability-measure projection of `IsSymmetricJumpSDERealization`. -/
theorem isProbabilityMeasure (h : IsSymmetricJumpSDERealization ν f δ μ ℱ L N Y) :
    IsProbabilityMeasure μ :=
  h.driver.isProbabilityMeasure

/-- Lévy-measure projection of `IsSymmetricJumpSDERealization`. -/
theorem isLevyMeasure (h : IsSymmetricJumpSDERealization ν f δ μ ℱ L N Y) :
    IsLevyMeasure ν :=
  h.driver.isLevyMeasure

/-- Canonical one-time transition kernel family `t y ↦ μ.map (Y y t)` of a realization. -/
def transitionKernel (h : IsSymmetricJumpSDERealization ν f δ μ ℱ L N Y) :
    ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  h.flow.transitionKernel

@[simp, grind =]
theorem transitionKernel_apply (h : IsSymmetricJumpSDERealization ν f δ μ ℱ L N Y)
    (t : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) :
    h.transitionKernel t y = μ.map (Y y t) := by rfl

/-- At every `t : ℝ≥0`, `h.transitionKernel t` is a Markov kernel. -/
theorem isMarkovKernel_transitionKernel (h : IsSymmetricJumpSDERealization ν f δ μ ℱ L N Y)
    (t : ℝ≥0) : IsMarkovKernel (h.transitionKernel t) := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  exact isMarkovKernel_jumpSDETransitionKernel μ Y h.flow.measurable_Y t

end IsSymmetricJumpSDERealization

end RealizationStructures

/-! ### 4. Unconditional ODE base realization at $\nu = 0$ and translation non-invariance -/

section BaseWitnesses

/-- **Deterministic ODE base-case witness at `ν = 0`**: for any globally Lipschitz coefficient
pair `(f, δ)`, the Picard–Lindelöf flow `pathwiseFlow f (fun _ ↦ 0)` realizes `(f, δ, 0)` on the
trivial singleton probability space unconditionally under standard Lean axioms. -/
theorem exists_isSymmetricJumpSDERealization_zero_levyMeasure {d : ℕ} {L_f L_δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hlip : IsLipschitzJumpSDECoeff L_f L_δ f δ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ≥0 mΩ)
      (L : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
      (N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
      (Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsSymmetricJumpSDERealization 0 f δ μ ℱ L N Y := by
  have hf_lip : LipschitzWith (Real.toNNReal L_f) f :=
    (lipschitzWith_iff_norm_sub_le (C := Real.toNNReal L_f)).mpr fun y₁ y₂ ↦ by
      rw [Real.coe_toNNReal L_f hlip.drift_lip_nonneg]; exact hlip.norm_drift_sub_le y₁ y₂
  let μ : @Measure Unit ⊤ := Measure.dirac ()
  let ℱ : Filtration ℝ≥0 (⊤ : MeasurableSpace Unit) := Filtration.const ℝ≥0 ⊤ le_rfl
  let L : ℝ≥0 → Unit → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ 0
  let N : Unit → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)) := fun _ ↦ 0
  let Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Unit → EuclideanSpace ℝ (Fin d) :=
    fun y t _ ↦ pathwiseFlow f (fun _ ↦ 0) y (t : ℝ)
  have hν : IsLevyMeasure (0 : Measure (EuclideanSpace ℝ (Fin d))) := isLevyMeasure_zero
  have hτ : ∀ t : ℝ≥0, levyKhintchineSemigroup (pureJumpLevyTriplet 0 hν) t = Measure.dirac 0 :=
    fun t ↦ (levyKhintchineSemigroup_eq_of_charFun (μ := (Measure.dirac 0 :
      Measure (EuclideanSpace ℝ (Fin d)))) fun u ↦ by
      rw [charFun_dirac, levyKhintchineExponent_pureJumpLevyTriplet_eq hν (by simp)]
      simp [symmetricCosineExponent_def]).symm
  have hN_prm : IsFilteredPoissonRandomMeasure ℱ N 0 μ := by
    refine ⟨?_, fun s ↦ by simp only [N, Measure.restrict_zero]; exact measurable_const, fun s ↦ ?_⟩
    · refine isPoissonRandomMeasure_of_laplaceFunctional measurable_const fun g hg ↦ ?_
      simp [μ, N]
    · simp only [N]
      rw [MeasurableSpace.comap_const]
      exact indep_bot_left (ℱ s)
  have hdrv : HasSymmetricLevyDriver (0 : Measure (EuclideanSpace ℝ (Fin d))) μ ℱ L N := by
    refine ⟨hν, by simp, ?_, fun _ ↦ stronglyMeasurable_const, fun s t _ ↦ ?_,
      fun _ ↦ ⟨fun _ ↦ continuousWithinAt_const, fun _ ↦ ⟨0, tendsto_const_nhds⟩⟩,
      fun _ ↦ rfl, hN_prm, ae_of_all _ fun _ S _ ↦ ?_⟩
    · refine (isLevyTripletProcess_iff (pureJumpLevyTriplet 0 hν) L μ).mpr
        ⟨ae_of_all _ fun _ ↦ rfl,
         fun s t ↦ by simp only [L, sub_zero]; exact indepFun_const_right _ 0,
         fun t ↦ by simp only [L]; exact ⟨aemeasurable_const, by simp [μ, hτ t]⟩,
         fun s t ↦ by simp only [L, sub_zero]; exact ⟨aemeasurable_const, by simp [μ, hτ t]⟩⟩
    · simp only [L, sub_zero]
      rw [MeasurableSpace.comap_const]
      exact indep_bot_left (ℱ s)
    · have hlim0 : ∀ u : ℝ≥0, 0 < u →
          pathLeftLim (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d))) (u : ℝ) = 0 :=
        fun u hu ↦ pathLeftLim_eq_of_tendsto (NNReal.coe_pos.mpr hu) tendsto_const_nhds
      simp only [N, FunLike.coe_zero, Pi.zero_apply]
      rw [eq_comm, tsum_eq_zero_iff]
      intro s
      refine Set.indicator_of_notMem ?_ 1
      intro hs
      simp only [Set.mem_ofPred_eq, pathJump_def, L] at hs
      rw [hlim0 s hs.1, sub_zero] at hs
      exact hs.2.1 rfl
  refine ⟨Unit, ⊤, μ, ℱ, L, N, Y, ⟨hdrv, ?_⟩⟩
  have hY_cont : ∀ y, Continuous (fun t : ℝ≥0 ↦ pathwiseFlow f (fun _ ↦ 0) y (t : ℝ)) := fun y ↦
    (continuous_pathwiseFlow f continuous_const y).comp NNReal.continuous_coe
  have hY_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ≥0 × Unit ↦ Y q.1 q.2.1 q.2.2) :=
    ((continuous_uncurry_pathwiseFlow hf_lip continuous_const).comp
      (continuous_fst.prodMk
        (NNReal.continuous_coe.comp (continuous_fst.comp continuous_snd)))).measurable
  have h_path_left : ∀ y (s : ℝ≥0) (ω : Unit),
      pathLeftLim (fun r : ℝ ↦ Y y r.toNNReal ω) (s : ℝ) =
        pathwiseFlow f (fun _ ↦ 0) y (s : ℝ) := fun y s _ ↦ by
    let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ pathwiseFlow f (fun _ ↦ 0) y r.toNNReal
    have hφ_cont : Continuous φ :=
      (continuous_pathwiseFlow f continuous_const y).comp
        (NNReal.continuous_coe.comp continuous_real_toNNReal)
    by_cases hs : s = 0
    · subst hs; simp [Y, pathwiseFlow_zero]
    · have hs_pos : 0 < s := pos_iff_ne_zero.mpr hs
      change pathLeftLim φ (s : ℝ) = pathwiseFlow f (fun _ ↦ 0) y (s : ℝ)
      rw [pathLeftLim_eq_of_continuousAt (NNReal.coe_pos.mpr hs_pos) hφ_cont.continuousAt]
      dsimp [φ]; rw [max_eq_left s.coe_nonneg]
  have h_small : ∀ y {R : ℝ}, 0 < R →
      IsEuclideanCompensatedPoissonIntegrable ℱ (0 : Measure (EuclideanSpace ℝ (Fin d))) μ
        (jumpSDESmallIntegrand δ Y y R) := by
    intro y R _
    let gFlow : ℝ≥0 → Unit → EuclideanSpace ℝ (Fin d) :=
      fun s _ ↦ pathwiseFlow f (fun _ ↦ 0) y (s : ℝ)
    have hg_ad : StronglyAdapted ℱ gFlow := fun _ ↦ stronglyMeasurable_const
    have hg_pred : IsStronglyPredictable ℱ gFlow :=
      hg_ad.isStronglyPredictable_of_isLeftContinuous
        fun _ t₀ ↦ (hY_cont y).continuousAt.continuousWithinAt
    refine isEuclideanCompensatedPoissonIntegrable_iff.mpr fun i ↦ ⟨?_, fun S ↦ ?_⟩
    · have hg_fst : StronglyMeasurable[ℱ.predictable.prod inferInstance]
          (fun p : (ℝ≥0 × Unit) × EuclideanSpace ℝ (Fin d) ↦ gFlow p.1.1 p.1.2) :=
        hg_pred.comp_measurable measurable_fst
      have hΨ_cont : Continuous
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (δ q.1 q.2) i) :=
        (EuclideanSpace.proj i).continuous.comp
          ((hlip.continuous_dispersion.comp continuous_fst).clm_apply continuous_snd)
      have h_pair_sm : StronglyMeasurable[ℱ.predictable.prod inferInstance]
          (fun p : (ℝ≥0 × Unit) × EuclideanSpace ℝ (Fin d) ↦ (gFlow p.1.1 p.1.2, p.2)) :=
        hg_fst.prodMk measurable_snd.stronglyMeasurable
      have h_main_sm : StronglyMeasurable[ℱ.predictable.prod inferInstance]
          (fun p : (ℝ≥0 × Unit) × EuclideanSpace ℝ (Fin d) ↦ (δ (gFlow p.1.1 p.1.2) p.2) i) :=
        hΨ_cont.comp_stronglyMeasurable h_pair_sm
      have h_set_meas : MeasurableSet[ℱ.predictable.prod inferInstance]
          (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
        @MeasurableSet.prod _ _ ℱ.predictable inferInstance _ _
          (@MeasurableSet.univ _ ℱ.predictable) isClosed_closedBall.measurableSet
      have h_ind_eq : (fun p : (ℝ≥0 × Unit) × EuclideanSpace ℝ (Fin d) ↦
          jumpSDESmallIntegrand δ Y y R p.1.1 p.1.2 p.2 i) =
          (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
            fun p ↦ (δ (gFlow p.1.1 p.1.2) p.2) i := by
        ext ⟨⟨s, ω⟩, z⟩
        by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R <;>
          simp [jumpSDESmallIntegrand_apply, gFlow, h_path_left y s ω, hz]
      rw [h_ind_eq]
      exact h_main_sm.indicator h_set_meas
    · rw [Measure.prod_zero, MemLp, eLpNorm_measure_zero]; exact ENNReal.zero_lt_top
  refine ⟨fun _ _ ↦ stronglyMeasurable_const,
    fun y _ ↦ ⟨fun t₀ ↦ (hY_cont y).continuousAt.continuousWithinAt,
      fun t₀ ↦ ⟨pathwiseFlow f (fun _ ↦ 0) y (t₀ : ℝ),
        (hY_cont y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩,
    fun y _ ↦ by simp [Y, pathwiseFlow_zero], hY_meas,
    fun y t ↦ ae_of_all _ fun _ ↦
      (hf_lip.continuous.comp ((continuous_pathwiseFlow f continuous_const y).comp
        (NNReal.continuous_coe.comp continuous_real_toNNReal))).integrableOn_Icc,
    h_small, fun y R _ t ↦ ae_of_all _ fun _ ↦ by simp [N, IntegrableOn], ?_⟩
  intro y t
  have hsq0 : ∫ ω, ‖euclideanCompensatedPoissonIntegral ℱ N
      (0 : Measure (EuclideanSpace ℝ (Fin d))) μ (jumpSDESmallIntegrand δ Y y 1) t ω‖ ^ 2 ∂μ =
      0 := by
    rw [integral_norm_sq_euclideanCompensatedPoissonIntegral hN_prm (h_small y zero_lt_one) t,
      Measure.prod_zero, integral_zero_measure]
  rw [integral_dirac' _ _ measurable_from_top.stronglyMeasurable] at hsq0
  have h_eucl0 : euclideanCompensatedPoissonIntegral ℱ N
      (0 : Measure (EuclideanSpace ℝ (Fin d))) μ (jumpSDESmallIntegrand δ Y y 1) t () = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  refine ae_of_all _ fun ω ↦ ?_
  rw [jumpSDEJumpIntegral_apply]
  have hωu : ω = () := Subsingleton.elim ω ()
  rw [hωu, h_eucl0]
  have hN0 : N () = 0 := rfl
  rw [hN0, Measure.restrict_zero, integral_zero_measure, add_zero, add_zero]
  have hint_eq : (∫ s in Set.Icc (0 : ℝ) (t : ℝ), f (Y y s.toNNReal ())) =
      ∫ s in (0 : ℝ)..(t : ℝ), f (pathwiseFlow f (fun _ ↦ 0) y s) := by
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t), ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    simp [Y, Real.coe_toNNReal s hs.1]
  dsimp only [Y]
  rw [show (∫ s in Set.Icc (0 : ℝ) (t : ℝ), f (pathwiseFlow f (fun _ ↦ 0) y s.toNNReal)) =
      ∫ s in (0 : ℝ)..(t : ℝ), f (pathwiseFlow f (fun _ ↦ 0) y s) from hint_eq,
    pathwiseFlow_eq_integral hf_lip continuous_const y (t : ℝ)]
  simp

/-- **Sharpness of strict dissipativity**: for any nonzero drift vector `v ∈ ℝ^d \ {0}`, the
translation semigroup `t y ↦ dirac (y + t • v)` admits no invariant Borel probability measure on
`ℝ^d`. -/
theorem not_exists_invariant_probMeasure_translation_semigroup {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ¬ ∃ (π : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure π ∧
      ∀ t : ℝ≥0,
        (Kernel.deterministic (fun y ↦ y + (t : ℝ) • v)
          (measurable_id.add measurable_const)).Invariant π := by
  rintro ⟨π, hπ_prob, hπ_inv⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hcov : (⋃ n : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) = Set.univ :=
    Metric.iUnion_closedBall_nat 0
  have hlim : Tendsto (fun n : ℕ ↦ π (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)))
      atTop (𝓝 (π Set.univ)) := by
    rw [← hcov]
    exact tendsto_measure_iUnion_atTop fun _ _ hmn ↦
      Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn)
  rw [measure_univ] at hlim
  obtain ⟨N₀, hN₀⟩ := ((tendsto_order.mp hlim).1 (1 / 2 : ℝ≥0∞) (by norm_num)).exists
  let R : ℝ := N₀
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have ht_pos : 0 < 2 * R / ‖v‖ + 1 := by positivity
  let t : ℝ≥0 := ⟨2 * R / ‖v‖ + 1, ht_pos.le⟩
  let κ := Kernel.deterministic (fun y : EuclideanSpace ℝ (Fin d) ↦ y + (t : ℝ) • v)
    (measurable_id.add measurable_const)
  have hinv := (hπ_inv t).def
  have hbind : π ((fun y ↦ y + (t : ℝ) • v) ⁻¹' B) = π B := by
    have heval := congrArg (fun m : Measure _ ↦ m B) hinv
    rw [Measure.bind_apply hB_meas κ.aemeasurable] at heval
    simp only [κ, Kernel.deterministic_apply, Measure.dirac_apply' _ hB_meas] at heval
    have hpre : ∀ a, B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (a + (t : ℝ) • v) =
        ((fun y ↦ y + (t : ℝ) • v) ⁻¹' B).indicator 1 a :=
      fun a ↦ by by_cases h : a + (t : ℝ) • v ∈ B <;> simp [h]
    simp_rw [hpre] at heval
    have hB_pre : MeasurableSet ((fun y : EuclideanSpace ℝ (Fin d) ↦ y + (t : ℝ) • v) ⁻¹' B) :=
      hB_meas.preimage (measurable_id.add measurable_const)
    rw [lintegral_indicator_one hB_pre] at heval
    exact heval
  have hdisj : Disjoint B ((fun y ↦ y + (t : ℝ) • v) ⁻¹' B) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [B, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hx1 hx2
    have hnorm : ‖(t : ℝ) • v‖ ≤ 2 * R := by
      have h1 : (t : ℝ) • v = (x + (t : ℝ) • v) - x := by abel
      rw [h1]
      exact (norm_sub_le _ _).trans (by linarith)
    rw [norm_smul, Real.norm_of_nonneg t.coe_nonneg] at hnorm
    have hgt : 2 * R < (t : ℝ) * ‖v‖ := by
      dsimp [t]
      calc 2 * R < 2 * R + ‖v‖ := lt_add_of_pos_right _ hv_pos
        _ = (2 * R / ‖v‖ + 1) * ‖v‖ := by field_simp [hv_pos.ne']
    linarith
  have hsum_le : π B + π ((fun y ↦ y + (t : ℝ) • v) ⁻¹' B) ≤ 1 := by
    rw [← measure_union hdisj ((measurable_id.add measurable_const) hB_meas)]
    exact measure_mono (Set.subset_univ _) |>.trans_eq measure_univ
  rw [hbind] at hsum_le
  rw [one_div] at hN₀
  have hgt_one : (1 : ℝ≥0∞) < π B + π B := by
    calc (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ := ENNReal.inv_two_add_inv_two.symm
      _ < π B + π B := ENNReal.add_lt_add hN₀ hN₀
  exact (not_le_of_gt hgt_one) hsum_le

end BaseWitnesses

end PaperLib.ProbabilityTheory
