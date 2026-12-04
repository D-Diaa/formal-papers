module

public import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
public import PaperLib.MeasureTheory.OptimalTransport.IntegralProbabilityMetric.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Reproducing Kernel Hilbert Spaces, Mean Embeddings, and Squared-MMD Quadratic Forms

This module bridges Maximum Mean Discrepancy (MMD) IPMs (`MeasureTheory.rkhsUnitBall`,
`MeasureTheory.rkhsContUnitBall`) to the canonical Bochner-integral mean embedding and MMD API in
`PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding` (`RKHS.featureMap`,
`RKHS.meanEmbedding`, `RKHS.mmd`) and develops empirical Gram quadratic-form theory under standard
Lean axioms:

1. **Continuous RKHS unit ball and norm-compactness**: continuity of functions in an RKHS with
   continuous kernel, convexity, symmetry, nonemptiness, and norm-compactness of
   `MeasureTheory.rkhsContUnitBall` in `C(X, ℝ)` over compact spaces via weak-$*$ compactness of
   the dual unit ball and finite $\varepsilon$-nets on the compact feature image.
2. **Integrability, Hilbert norm MMD identity, energy formula, and weak continuity**: Bochner
   integrability of `RKHS.featureMap H` for finite measures on compact spaces (and weighted
   empirical measures), exact identification `ipmDist (rkhsUnitBall) μ ν = RKHS.mmd H μ ν`,
   Fubini product-measure representation of `⟪RKHS.meanEmbedding H μ, RKHS.meanEmbedding H ν⟫_ℝ`
   and `RKHS.mmd H μ ν ^ 2`, and sequential weak continuity on finite measures.
3. **Empirical Gram quadratic forms, PSD convexity, and barycenter variance identity**: finite
   empirical measures (`MeasureTheory.weightedEmpiricalMeasure`), Gram matrices
   (`MeasureTheory.rkhsGramMatrix`), positive-semidefiniteness
   (`MeasureTheory.posSemidef_rkhsGramMatrix`), two-sample and shared-support squared-MMD quadratic
   form identities, convexity of `MeasureTheory.kernelQuadraticForm` on $\mathbb{R}^N$ and
   $\mathbb{R}_{\ge 0}^N$, and the exact weighted barycenter variance decomposition and closed-form
   variable elimination.
4. **Calibration witness on `[0, 1]`**: explicit instantiation on
   `MeasureTheory.unitIntervalOuterRKHS` (`k(x, y) = x * y`) with Dirac MMD calibration.

## Main declarations

* `MeasureTheory.continuous_of_rkhs`, `MeasureTheory.rkhsContUnitBall`,
  `MeasureTheory.coe_image_rkhsContUnitBall_eq`, `MeasureTheory.nonempty_rkhsContUnitBall`,
  `MeasureTheory.convex_rkhsContUnitBall`, `MeasureTheory.neg_mem_rkhsContUnitBall`,
  `MeasureTheory.isCompact_rkhsContUnitBall`, `MeasureTheory.isClosed_rkhsContUnitBall`.
* `MeasureTheory.integrable_featureMap_of_continuous_kernel`,
  `MeasureTheory.ipmEDist_rkhsUnitBall_eq_ofReal_mmd`, `MeasureTheory.ipmDist_rkhsUnitBall_eq_mmd`,
  `MeasureTheory.ipmContinuousEDist_rkhsContUnitBall_eq_ofReal_mmd`,
  `MeasureTheory.ipmContinuousDist_rkhsContUnitBall_eq_mmd`.
* `MeasureTheory.inner_meanEmbedding_eq_integral_prod`,
  `MeasureTheory.ipmDist_rkhsUnitBall_sq_eq_integral_prod`,
  `MeasureTheory.ipmContinuousDist_rkhsContUnitBall_sq_eq_integral_prod`,
  `MeasureTheory.tendsto_meanEmbedding`, `MeasureTheory.tendsto_ipmContinuousDist_rkhsContUnitBall`,
  `MeasureTheory.tendsto_ipmDist_rkhsUnitBall`.
* `MeasureTheory.weightedEmpiricalMeasure`,
  `MeasureTheory.isFiniteMeasure_weightedEmpiricalMeasure`,
  `MeasureTheory.integral_weightedEmpiricalMeasure`,
  `MeasureTheory.integrable_featureMap_weightedEmpiricalMeasure`,
  `MeasureTheory.meanEmbedding_weightedEmpiricalMeasure`, `MeasureTheory.kernelQuadraticForm`,
  `MeasureTheory.rkhsGramMatrix`, `MeasureTheory.posSemidef_rkhsGramMatrix`,
  `MeasureTheory.ipmDist_rkhsUnitBall_empirical_sq`,
  `MeasureTheory.ipmDist_rkhsUnitBall_empirical_sq_of_measurable`,
  `MeasureTheory.ipmDist_rkhsUnitBall_empirical_shared_sq`,
  `MeasureTheory.kernelQuadraticForm_convex_identity`,
  `MeasureTheory.convexOn_kernelQuadraticForm`,
  `MeasureTheory.convexOn_kernelQuadraticForm_nonneg`,
  `MeasureTheory.weighted_kernelQuadraticForm_sub_eq`,
  `MeasureTheory.weighted_kernelQuadraticForm_sub_le`, `MeasureTheory.uBar_nonneg`.
* `MeasureTheory.unitIntervalOuterRKHS`, `MeasureTheory.continuous_unitIntervalOuterRKHS_kernel`,
  `MeasureTheory.ipmContinuousDist_unitIntervalOuterRKHS_dirac`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Matrix Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Continuous RKHS Unit Ball and Norm-Compactness -/

section ContinuousRKHS

private lemma continuous_kernel_of_apply_one {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) :
    Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2) := by
  have heq : (fun p : X × X ↦ RKHS.kernel H p.1 p.2) =
      fun p : X × X ↦ (RKHS.kernel H p.1 p.2 1) • ContinuousLinearMap.id ℝ ℝ := by
    refine funext fun p ↦ ContinuousLinearMap.ext fun r ↦ ?_
    change RKHS.kernel H p.1 p.2 r = (RKHS.kernel H p.1 p.2 1) * r
    conv_lhs => rw [← mul_one r, ← smul_eq_mul, map_smul]
    rw [smul_eq_mul, mul_comm]
  rw [heq]
  exact hk.smul continuous_const

private lemma rkhs_kernel_one_symm {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (x y : X) :
    RKHS.kernel H x y 1 = RKHS.kernel H y x 1 := by
  have h1 := RKHS.kernel_inner H x y (1 : ℝ) (1 : ℝ)
  have h2 := RKHS.kernel_inner H y x (1 : ℝ) (1 : ℝ)
  simp only [RCLike.inner_apply, conj_trivial, one_mul] at h1 h2
  rw [h1, real_inner_comm, ← h2]

private lemma continuous_kerFun_one {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) :
    Continuous (fun x : X ↦ RKHS.kerFun H x 1) :=
  ((RKHS.continuous_kernel_iff_continuous_kerFun H).mp
    (continuous_kernel_of_apply_one hk)).clm_apply continuous_const

/-- Every element `f : H` of a real reproducing kernel Hilbert space with continuous kernel is
continuous on `X`. -/
theorem continuous_of_rkhs {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) (f : H) :
    Continuous (f : X → ℝ) :=
  RKHS.continuous_of_continuous_kernel (continuous_kernel_of_apply_one hk) f

/-- The closed unit ball of a real RKHS with continuous kernel, embedded into `C(X, ℝ)`. -/
def rkhsContUnitBall (X H : Type*) [TopologicalSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) : Set C(X, ℝ) :=
  {g | ∃ f : H, ‖f‖ ≤ 1 ∧ ContinuousMap.mk f (continuous_of_rkhs hk f) = g}

/-- Definitional unfolding of `MeasureTheory.rkhsContUnitBall`. -/
lemma rkhsContUnitBall_def (X H : Type*) [TopologicalSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) :
    rkhsContUnitBall X H hk =
      {g | ∃ f : H, ‖f‖ ≤ 1 ∧ ContinuousMap.mk f (continuous_of_rkhs hk f) = g} := by rfl

/-- Membership characterization for `MeasureTheory.rkhsContUnitBall`. -/
@[simp, grind =] lemma mem_rkhsContUnitBall_iff {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)} {g : C(X, ℝ)} :
    g ∈ rkhsContUnitBall X H hk ↔ ∃ f : H, ‖f‖ ≤ 1 ∧ (f : X → ℝ) = g := by
  simp only [rkhsContUnitBall, Set.mem_ofPred_eq]
  exact exists_congr fun f ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by subst h; rfl, fun h ↦ ContinuousMap.ext fun x ↦ congrFun h x⟩

/-- Coercing `MeasureTheory.rkhsContUnitBall` to `X → ℝ` recovers `MeasureTheory.rkhsUnitBall`.
-/
@[simp, grind =] theorem coe_image_rkhsContUnitBall_eq {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) :
    ((↑) : C(X, ℝ) → X → ℝ) '' rkhsContUnitBall X H hk = rkhsUnitBall (X := X) (H := H) := by
  ext φ
  simp only [Set.mem_image, mem_rkhsContUnitBall_iff, mem_rkhsUnitBall_iff]
  constructor
  · rintro ⟨g, ⟨f, hf, hfg⟩, rfl⟩
    exact ⟨f, hf, hfg⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, continuous_of_rkhs hk f⟩, ⟨f, hf, rfl⟩, rfl⟩

/-- `MeasureTheory.rkhsContUnitBall` is nonempty (containing `0`). -/
theorem nonempty_rkhsContUnitBall {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) :
    (rkhsContUnitBall X H hk).Nonempty := by
  refine ⟨0, mem_rkhsContUnitBall_iff.mpr ⟨0, by simp, ?_⟩⟩
  ext x
  simp

/-- `MeasureTheory.rkhsContUnitBall` is convex. -/
theorem convex_rkhsContUnitBall {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) :
    Convex ℝ (rkhsContUnitBall X H hk) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab
  rw [mem_rkhsContUnitBall_iff] at hg₁ hg₂ ⊢
  obtain ⟨f₁, hf₁, hfg₁⟩ := hg₁
  obtain ⟨f₂, hf₂, hfg₂⟩ := hg₂
  refine ⟨a • f₁ + b • f₂, ?_, ?_⟩
  · calc ‖a • f₁ + b • f₂‖
        ≤ ‖a • f₁‖ + ‖b • f₂‖ := norm_add_le _ _
      _ = a * ‖f₁‖ + b * ‖f₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hf₁ ha)
        (mul_le_mul_of_nonneg_left hf₂ hb)
      _ = 1 := by linarith
  · ext x
    simp [hfg₁, hfg₂]

/-- `MeasureTheory.rkhsContUnitBall` is symmetric under negation. -/
theorem neg_mem_rkhsContUnitBall {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) {g : C(X, ℝ)}
    (hg : g ∈ rkhsContUnitBall X H hk) : -g ∈ rkhsContUnitBall X H hk := by
  rw [mem_rkhsContUnitBall_iff] at hg ⊢
  obtain ⟨f, hf, hfg⟩ := hg
  refine ⟨-f, by simpa using hf, ?_⟩
  ext x
  simp [hfg]

/-- Norm-compactness of `MeasureTheory.rkhsContUnitBall` in `C(X, ℝ)` when `X` is compact. -/
theorem isCompact_rkhsContUnitBall {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) :
    IsCompact (rkhsContUnitBall X H hk) := by
  classical
  let W : Set (WeakDual ℝ H) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) 1
  have hW : IsCompact W := WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) 1
  let toH : WeakDual ℝ H → H := fun ξ ↦
    (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual ξ)
  let Ψ : WeakDual ℝ H → C(X, ℝ) := fun ξ ↦
    ⟨toH ξ, continuous_of_rkhs hk (toH ξ)⟩
  have h_img : Ψ '' W = rkhsContUnitBall X H hk := by
    ext g
    rw [Set.mem_image, mem_rkhsContUnitBall_iff]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      refine ⟨toH ξ, ?_, rfl⟩
      simpa [W, toH, Metric.mem_closedBall, dist_zero_right] using hξ
    · rintro ⟨f, hf, hfg⟩
      refine ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H f), ?_, ?_⟩
      · simpa [W, Metric.mem_closedBall, dist_zero_right] using hf
      · ext x
        have htoH : toH (StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H f)) = f := by
          simp [toH]
        rw [ContinuousMap.coe_mk, htoH]
        exact congrFun hfg x
  have hφ_comp : IsCompact (Set.range (fun x : X ↦ RKHS.kerFun H x 1)) :=
    isCompact_range (continuous_kerFun_one hk)
  have hΨ_cont : ContinuousOn Ψ W := by
    intro ξ₀ hξ₀
    rw [ContinuousWithinAt, ContinuousMap.tendsto_iff_tendstoUniformly,
      Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨t, ht_cov⟩ := hφ_comp.elim_finite_subcover
      (fun x' : X ↦ Metric.ball (RKHS.kerFun H x' 1) (ε / 4))
      (fun _ ↦ Metric.isOpen_ball)
      (by rintro _ ⟨x, rfl⟩; exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩)
    let U : Set (WeakDual ℝ H) :=
      ⋂ x' ∈ t, {ξ : WeakDual ℝ H | |ξ (RKHS.kerFun H x' 1) - ξ₀ (RKHS.kerFun H x' 1)| < ε / 4}
    have hU_open : IsOpen U := isOpen_biInter_finset fun x' _ ↦
      isOpen_lt (continuous_abs.comp
        ((WeakDual.eval_continuous (RKHS.kerFun H x' 1)).sub continuous_const))
        continuous_const
    have hξ₀_mem : ξ₀ ∈ U :=
      Set.mem_iInter₂.mpr fun x' _ ↦ by
        simp only [Set.mem_ofPred_eq, sub_self, abs_zero]
        positivity
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hU_open.mem_nhds hξ₀_mem] with ξ hξU hξW x
    have h_norm_le : ∀ η ∈ W, ‖toH η‖ ≤ 1 := fun η hη ↦ by
      simpa [W, toH, Metric.mem_closedBall, dist_zero_right] using hη
    obtain ⟨x', hx't, hx'⟩ := Set.mem_iUnion₂.mp (ht_cov ⟨x, rfl⟩)
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    have h_eval : ∀ η : WeakDual ℝ H, ∀ z : H, ⟪toH η, z⟫_ℝ = η z := fun η z ↦ by
      simp [toH, InnerProductSpace.toDual_symm_apply]
    have hx1 : (toH ξ : X → ℝ) x = ⟪toH ξ, RKHS.kerFun H x 1⟫_ℝ := by
      rw [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul]
    have hx0 : (toH ξ₀ : X → ℝ) x = ⟪toH ξ₀, RKHS.kerFun H x 1⟫_ℝ := by
      rw [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul]
    have hdiff : Ψ ξ₀ x - Ψ ξ x =
        ⟪toH ξ₀ - toH ξ, RKHS.kerFun H x 1 - RKHS.kerFun H x' 1⟫_ℝ +
          (ξ₀ (RKHS.kerFun H x' 1) - ξ (RKHS.kerFun H x' 1)) := by
      simp only [ContinuousMap.coe_mk, Ψ, hx1, hx0]
      rw [inner_sub_right, inner_sub_left, inner_sub_left,
        h_eval ξ₀ (RKHS.kerFun H x' 1), h_eval ξ (RKHS.kerFun H x' 1)]
      ring
    rw [Real.dist_eq, hdiff]
    have h1 : |⟪toH ξ₀ - toH ξ, RKHS.kerFun H x 1 - RKHS.kerFun H x' 1⟫_ℝ| ≤ ε / 2 := by
      calc |⟪toH ξ₀ - toH ξ, RKHS.kerFun H x 1 - RKHS.kerFun H x' 1⟫_ℝ|
          ≤ ‖toH ξ₀ - toH ξ‖ * ‖RKHS.kerFun H x 1 - RKHS.kerFun H x' 1‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (‖toH ξ₀‖ + ‖toH ξ‖) * (ε / 4) :=
          mul_le_mul (norm_sub_le _ _) hx'.le (norm_nonneg _) (by positivity)
        _ ≤ (1 + 1) * (ε / 4) :=
          mul_le_mul_of_nonneg_right (add_le_add (h_norm_le ξ₀ hξ₀) (h_norm_le ξ hξW))
            (by positivity)
        _ = ε / 2 := by ring
    have h2 : |ξ₀ (RKHS.kerFun H x' 1) - ξ (RKHS.kerFun H x' 1)| < ε / 4 := by
      rw [abs_sub_comm]
      exact Set.mem_iInter₂.mp hξU x' hx't
    linarith [abs_add_le (⟪toH ξ₀ - toH ξ, RKHS.kerFun H x 1 - RKHS.kerFun H x' 1⟫_ℝ)
      (ξ₀ (RKHS.kerFun H x' 1) - ξ (RKHS.kerFun H x' 1))]
  rw [← h_img]
  exact hW.image_of_continuousOn hΨ_cont

/-- Norm-closedness of `MeasureTheory.rkhsContUnitBall` in `C(X, ℝ)` when `X` is compact. -/
theorem isClosed_rkhsContUnitBall {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) :
    IsClosed (rkhsContUnitBall X H hk) :=
  (isCompact_rkhsContUnitBall hk).isClosed

end ContinuousRKHS

/-! ### 2. Bochner Integrability of `RKHS.featureMap` and MMD Identifications -/

section KernelMeanEmbedding

private lemma continuous_featureMap {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) :
    Continuous (RKHS.featureMap H) :=
  continuous_kerFun_one hk

private lemma exists_norm_featureMap_le {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖RKHS.featureMap H x‖ ≤ C := by
  by_cases hX : Nonempty X
  · have hcont : Continuous (fun x : X ↦ ‖RKHS.featureMap H x‖) :=
      (continuous_featureMap hk).norm
    obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
    exact ⟨‖RKHS.featureMap H x₀‖, norm_nonneg _, fun x ↦ hx₀ (Set.mem_univ x)⟩
  · rw [not_nonempty_iff] at hX
    exact ⟨0, le_rfl, fun x ↦ isEmptyElim x⟩

/-- On a compact space with open sets measurable, a continuous kernel guarantees Bochner
integrability of `RKHS.featureMap H` against every finite measure `μ`. -/
theorem integrable_featureMap_of_continuous_kernel {X H : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (RKHS.featureMap H) μ := by
  obtain ⟨C, _, hC⟩ := exists_norm_featureMap_le hk
  exact Integrable.of_bound (continuous_featureMap hk).aestronglyMeasurable_of_compactSpace C
    (ae_of_all _ fun x ↦ hC x)

private lemma ipmEDist_rkhsUnitBall_eq_ofReal_mmd_of_integrable {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {μ ν : Measure X} (hμ : Integrable (RKHS.featureMap H) μ)
    (hν : Integrable (RKHS.featureMap H) ν) :
    ipmEDist (rkhsUnitBall (X := X) (H := H)) μ ν = ENNReal.ofReal (RKHS.mmd H μ ν) := by
  have hle : ipmEDist (rkhsUnitBall (X := X) (H := H)) μ ν ≤ ENNReal.ofReal (RKHS.mmd H μ ν) := by
    refine ipmEDist_le_ofReal fun g hg ↦ ?_
    rcases (mem_rkhsUnitBall_iff.mp hg) with ⟨f, hf_norm, hfg⟩
    refine ⟨hfg ▸ RKHS.integrable_coe_of_integrable_featureMap f hμ,
      hfg ▸ RKHS.integrable_coe_of_integrable_featureMap f hν, ?_⟩
    rw [← hfg]
    exact (RKHS.abs_integral_sub_le_norm_mul_mmd f hμ hν).trans
      ((mul_le_mul_of_nonneg_right hf_norm (RKHS.mmd_nonneg μ ν)).trans (one_mul _).le)
  refine le_antisymm hle ?_
  rw [RKHS.mmd_eq_sSup_unitBall hμ hν]
  have hne :
      ((fun f : H ↦ |∫ x, f x ∂μ - ∫ x, f x ∂ν|) '' Metric.closedBall 0 1).Nonempty :=
    ⟨0, 0, Metric.mem_closedBall_self zero_le_one, by simp⟩
  by_cases htop : ipmEDist (rkhsUnitBall (X := X) (H := H)) μ ν = ⊤
  · rw [htop]; exact le_top
  · rw [← ENNReal.ofReal_toReal htop]
    refine ENNReal.ofReal_le_ofReal (csSup_le hne ?_)
    rintro _ ⟨f, hf_norm, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hf_norm
    exact (ENNReal.toReal_ofReal (abs_nonneg _)).symm.trans_le
      (ENNReal.toReal_mono htop
        (le_ipmEDist (G := rkhsUnitBall (X := X) (H := H))
          (mem_rkhsUnitBall_iff.mpr ⟨f, hf_norm, rfl⟩)
          (RKHS.integrable_coe_of_integrable_featureMap f hμ)
          (RKHS.integrable_coe_of_integrable_featureMap f hν)))

/-- Hilbert norm identity for extended RKHS Maximum Mean Discrepancy:
`ipmEDist (rkhsUnitBall) μ ν` equals `ENNReal.ofReal (RKHS.mmd H μ ν)`. -/
theorem ipmEDist_rkhsUnitBall_eq_ofReal_mmd {X H : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ipmEDist (rkhsUnitBall (X := X) (H := H)) μ ν =
      ENNReal.ofReal (RKHS.mmd H μ ν) :=
  ipmEDist_rkhsUnitBall_eq_ofReal_mmd_of_integrable
    (integrable_featureMap_of_continuous_kernel hk μ)
    (integrable_featureMap_of_continuous_kernel hk ν)

/-- Hilbert norm identity for real-valued RKHS Maximum Mean Discrepancy:
`ipmDist (rkhsUnitBall) μ ν = RKHS.mmd H μ ν`. -/
theorem ipmDist_rkhsUnitBall_eq_mmd {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ipmDist (rkhsUnitBall (X := X) (H := H)) μ ν = RKHS.mmd H μ ν := by
  rw [ipmDist_def, ipmEDist_rkhsUnitBall_eq_ofReal_mmd hk μ ν,
    ENNReal.toReal_ofReal (RKHS.mmd_nonneg μ ν)]

/-- Hilbert norm identity for extended continuous RKHS Maximum Mean Discrepancy. -/
theorem ipmContinuousEDist_rkhsContUnitBall_eq_ofReal_mmd {X H : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ipmContinuousEDist (rkhsContUnitBall X H hk) μ ν = ENNReal.ofReal (RKHS.mmd H μ ν) := by
  rw [ipmContinuousEDist_def, coe_image_rkhsContUnitBall_eq,
    ipmEDist_rkhsUnitBall_eq_ofReal_mmd hk μ ν]

/-- Hilbert norm identity for real-valued continuous RKHS Maximum Mean Discrepancy. -/
theorem ipmContinuousDist_rkhsContUnitBall_eq_mmd {X H : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ipmContinuousDist (rkhsContUnitBall X H hk) μ ν = RKHS.mmd H μ ν := by
  rw [ipmContinuousDist_def, ipmContinuousEDist_rkhsContUnitBall_eq_ofReal_mmd hk μ ν,
    ENNReal.toReal_ofReal (RKHS.mmd_nonneg μ ν)]

end KernelMeanEmbedding

/-! ### 3. Double-Integral Energy Formula and Sequential Weak Continuity -/

section EnergyAndWeakContinuity

private lemma integrable_kernel_prod {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun z : X × X ↦ RKHS.kernel H z.1 z.2 1) (μ.prod ν) := by
  borelize H
  let φ : X → H := RKHS.featureMap H
  have hφ_cont : Continuous φ := continuous_featureMap hk
  let S := Set.range φ
  have hS_sep : SeparableSpace S := (isCompact_range hφ_cont).isSeparable.separableSpace
  have hS_sec : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  have hψ_meas : Measurable (Set.rangeFactorization φ) := (hφ_cont.subtype_mk _).measurable
  let F : S × S → ℝ := fun p ↦ ⟪(p.1 : H), (p.2 : H)⟫_ℝ
  have hF_meas : Measurable F :=
    (continuous_subtype_val.fst'.inner continuous_subtype_val.snd').measurable
  have hpair_meas : Measurable
      (fun z : X × X ↦ (Set.rangeFactorization φ z.1, Set.rangeFactorization φ z.2)) :=
    (hψ_meas.comp measurable_fst).prodMk (hψ_meas.comp measurable_snd)
  have h_eq : (fun z : X × X ↦ RKHS.kernel H z.1 z.2 1) =
      fun z : X × X ↦ F (Set.rangeFactorization φ z.1, Set.rangeFactorization φ z.2) := by
    ext ⟨x, y⟩
    exact (RKHS.featureMap_inner_featureMap (H := H) x y).symm
  have hmeas : Measurable (fun z : X × X ↦ RKHS.kernel H z.1 z.2 1) := by
    rw [h_eq]
    exact hF_meas.comp hpair_meas
  obtain ⟨C, hC0, hC⟩ := exists_norm_featureMap_le hk
  refine Integrable.of_bound hmeas.aestronglyMeasurable (C * C) (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
  rw [Real.norm_eq_abs, ← RKHS.featureMap_inner_featureMap (H := H) x y]
  exact (abs_real_inner_le_norm (RKHS.featureMap H x) (RKHS.featureMap H y)).trans
    (mul_le_mul (hC x) (hC y) (norm_nonneg _) hC0)

/-- Double-integral energy identity for the inner product of two kernel mean embeddings:
`⟪RKHS.meanEmbedding H μ, RKHS.meanEmbedding H ν⟫_ℝ = ∫ z, RKHS.kernel H z.1 z.2 1 ∂(μ.prod ν)`.
-/
theorem inner_meanEmbedding_eq_integral_prod {X H : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ⟪RKHS.meanEmbedding H μ, RKHS.meanEmbedding H ν⟫_ℝ =
      ∫ z : X × X, RKHS.kernel H z.1 z.2 1 ∂(μ.prod ν) := by
  have hμ := integrable_featureMap_of_continuous_kernel hk μ
  have hν := integrable_featureMap_of_continuous_kernel hk ν
  rw [RKHS.inner_meanEmbedding_eq_double_integral hμ hν,
    integral_prod_symm _ (integrable_kernel_prod hk μ ν)]

/-- Double-integral energy formula for the squared RKHS Maximum Mean Discrepancy:
`ipmDist (rkhsUnitBall) μ ν ^ 2 = ∫ z, k(z.1, z.2) ∂(μ.prod μ) - 2 * ∫ z, k(z.1, z.2) ∂(μ.prod ν)
  + ∫ z, k(z.1, z.2) ∂(ν.prod ν)`. -/
theorem ipmDist_rkhsUnitBall_sq_eq_integral_prod {X H : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ipmDist (rkhsUnitBall (X := X) (H := H)) μ ν ^ 2 =
      ∫ z : X × X, RKHS.kernel H z.1 z.2 1 ∂(μ.prod μ) -
        2 * ∫ z : X × X, RKHS.kernel H z.1 z.2 1 ∂(μ.prod ν) +
        ∫ z : X × X, RKHS.kernel H z.1 z.2 1 ∂(ν.prod ν) := by
  have hμ := integrable_featureMap_of_continuous_kernel hk μ
  have hν := integrable_featureMap_of_continuous_kernel hk ν
  rw [ipmDist_rkhsUnitBall_eq_mmd hk μ ν, RKHS.mmd_sq_eq_double_integral hμ hν,
    ← integral_prod_symm _ (integrable_kernel_prod hk μ μ),
    ← integral_prod_symm _ (integrable_kernel_prod hk μ ν),
    ← integral_prod_symm _ (integrable_kernel_prod hk ν ν)]

/-- Double-integral energy formula for the squared continuous RKHS Maximum Mean Discrepancy. -/
theorem ipmContinuousDist_rkhsContUnitBall_sq_eq_integral_prod {X H : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ipmContinuousDist (rkhsContUnitBall X H hk) μ ν ^ 2 =
      ∫ z : X × X, RKHS.kernel H z.1 z.2 1 ∂(μ.prod μ) -
        2 * ∫ z : X × X, RKHS.kernel H z.1 z.2 1 ∂(μ.prod ν) +
        ∫ z : X × X, RKHS.kernel H z.1 z.2 1 ∂(ν.prod ν) := by
  rw [ipmContinuousDist_def, ipmContinuousEDist_def, coe_image_rkhsContUnitBall_eq,
    ← ipmDist_def, ipmDist_rkhsUnitBall_sq_eq_integral_prod hk μ ν]

private lemma norm_meanEmbedding_le {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (μ : Measure X) [IsFiniteMeasure μ] {C : ℝ} (_hC0 : 0 ≤ C)
    (hC : ∀ x : X, ‖RKHS.featureMap H x‖ ≤ C) :
    ‖RKHS.meanEmbedding H μ‖ ≤ (μ Set.univ).toReal * C := by
  rw [RKHS.meanEmbedding_def]
  calc ‖∫ x, RKHS.featureMap H x ∂μ‖
      ≤ ∫ x, ‖RKHS.featureMap H x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, C ∂μ :=
      integral_mono (integrable_featureMap_of_continuous_kernel hk μ).norm (integrable_const C) hC
    _ = (μ Set.univ).toReal * C := by
      rw [integral_const, smul_eq_mul, Measure.real_def]

/-- Sequential weak convergence of finite measures on a compact space implies norm convergence of
`RKHS.meanEmbedding H` in `H`. -/
theorem tendsto_meanEmbedding {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    {μs : ℕ → Measure X} {μ : Measure X}
    (hμ_fin : ∀ k, IsFiniteMeasure (μs k)) (hμ : IsFiniteMeasure μ)
    (hμ_tend : ∀ φ : C(X, ℝ), Tendsto (fun k ↦ ∫ x, φ x ∂μs k) atTop (𝓝 (∫ x, φ x ∂μ))) :
    Tendsto (fun k ↦ RKHS.meanEmbedding H (μs k)) atTop (𝓝 (RKHS.meanEmbedding H μ)) := by
  classical
  have hmass_tend : Tendsto (fun k ↦ (μs k Set.univ).toReal) atTop (𝓝 (μ Set.univ).toReal) := by
    simpa [integral_const, Measure.real_def] using hμ_tend 1
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hmass_tend).exists_norm_le
  let M : ℝ := max B (μ Set.univ).toReal
  have hM0 : 0 ≤ M := le_trans ENNReal.toReal_nonneg (le_max_right B _)
  have hμs_mass : ∀ k, (μs k Set.univ).toReal ≤ M := fun k ↦
    (le_abs_self _).trans ((hB _ ⟨k, rfl⟩).trans (le_max_left B _))
  have hμ_mass : (μ Set.univ).toReal ≤ M := le_max_right B _
  obtain ⟨C, hC0, hC⟩ := exists_norm_featureMap_le hk
  let R : ℝ := M * C
  have hR0 : 0 ≤ R := mul_nonneg hM0 hC0
  have hΦs_norm : ∀ k, ‖RKHS.meanEmbedding H (μs k)‖ ≤ R := fun k ↦
    (norm_meanEmbedding_le hk (μs k) hC0 hC).trans
      (mul_le_mul_of_nonneg_right (hμs_mass k) hC0)
  have hΦ_norm : ‖RKHS.meanEmbedding H μ‖ ≤ R :=
    (norm_meanEmbedding_le hk μ hC0 hC).trans (mul_le_mul_of_nonneg_right hμ_mass hC0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε ^ 2 / (4 * (M + 1))
  have hη : 0 < η := by positivity
  let δ : ℝ := η / (4 * (R + 1))
  have hδ : 0 < δ := by positivity
  have hφ_comp : IsCompact (Set.range (RKHS.featureMap H : X → H)) :=
    isCompact_range (continuous_featureMap hk)
  obtain ⟨t, ht_cov⟩ := hφ_comp.elim_finite_subcover
    (fun x' : X ↦ Metric.ball (RKHS.featureMap H x') δ)
    (fun _ ↦ Metric.isOpen_ball)
    (by rintro _ ⟨x, rfl⟩; exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩)
  have hev : ∀ᶠ k in atTop, ∀ x' ∈ t,
      |⟪RKHS.meanEmbedding H (μs k) - RKHS.meanEmbedding H μ, RKHS.featureMap H x'⟫_ℝ| ≤
        η / 2 := by
    rw [eventually_all_finset]
    intro x' _
    let ψ : C(X, ℝ) := ⟨RKHS.featureMap H x', continuous_of_rkhs hk (RKHS.featureMap H x')⟩
    have ht : Tendsto
        (fun k ↦ ⟪RKHS.meanEmbedding H (μs k) - RKHS.meanEmbedding H μ,
          RKHS.featureMap H x'⟫_ℝ)
        atTop (𝓝 0) := by
      have heq : (fun k ↦
          ⟪RKHS.meanEmbedding H (μs k) - RKHS.meanEmbedding H μ,
            RKHS.featureMap H x'⟫_ℝ) =
          fun k ↦ ∫ x, ψ x ∂μs k - ∫ x, ψ x ∂μ := by
        ext k
        rw [inner_sub_left,
          show ⟪RKHS.meanEmbedding H (μs k), RKHS.featureMap H x'⟫_ℝ =
              ⟪RKHS.featureMap H x', RKHS.meanEmbedding H (μs k)⟫_ℝ from real_inner_comm _ _,
          show ⟪RKHS.meanEmbedding H μ, RKHS.featureMap H x'⟫_ℝ =
              ⟪RKHS.featureMap H x', RKHS.meanEmbedding H μ⟫_ℝ from real_inner_comm _ _,
          RKHS.inner_meanEmbedding (RKHS.featureMap H x')
            (integrable_featureMap_of_continuous_kernel hk (μs k)),
          RKHS.inner_meanEmbedding (RKHS.featureMap H x')
            (integrable_featureMap_of_continuous_kernel hk μ)]
        rfl
      rw [heq, ← sub_self (∫ x, ψ x ∂μ)]
      exact (hμ_tend ψ).sub tendsto_const_nhds
    rw [eventually_atTop]
    obtain ⟨N', hN'⟩ := Metric.tendsto_atTop.mp ht (η / 2) (by positivity)
    exact ⟨N', fun k hk' ↦ by simpa [Real.dist_eq] using (hN' k hk').le⟩
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun k hkN ↦ ?_⟩
  let Δ : H := RKHS.meanEmbedding H (μs k) - RKHS.meanEmbedding H μ
  have hΔ_norm : ‖Δ‖ ≤ 2 * R := by
    calc ‖Δ‖ ≤ ‖RKHS.meanEmbedding H (μs k)‖ + ‖RKHS.meanEmbedding H μ‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add (hΦs_norm k) hΦ_norm
      _ = 2 * R := by ring
  have hpt_le : ∀ x : X, ‖Δ x‖ ≤ η := fun x ↦ by
    obtain ⟨x', hx't, hx'⟩ := Set.mem_iUnion₂.mp (ht_cov ⟨x, rfl⟩)
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    have hx : Δ x = ⟪Δ, RKHS.featureMap H x - RKHS.featureMap H x'⟫_ℝ +
        ⟪Δ, RKHS.featureMap H x'⟫_ℝ := by
      rw [inner_sub_right, RKHS.inner_featureMap, sub_add_cancel]
    rw [Real.norm_eq_abs, hx]
    have h1 : |⟪Δ, RKHS.featureMap H x - RKHS.featureMap H x'⟫_ℝ| ≤ η / 2 := by
      calc |⟪Δ, RKHS.featureMap H x - RKHS.featureMap H x'⟫_ℝ|
          ≤ ‖Δ‖ * ‖RKHS.featureMap H x - RKHS.featureMap H x'‖ := abs_real_inner_le_norm _ _
        _ ≤ (2 * R) * δ := mul_le_mul hΔ_norm hx'.le (norm_nonneg _) (by positivity)
        _ = (2 * R / (4 * (R + 1))) * η := by dsimp only [δ]; ring
        _ ≤ (1 / 2) * η := mul_le_mul_of_nonneg_right
          ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)) hη.le
        _ = η / 2 := by ring
    have h2 : |⟪Δ, RKHS.featureMap H x'⟫_ℝ| ≤ η / 2 := hN k hkN x' hx't
    linarith [abs_add_le (⟪Δ, RKHS.featureMap H x - RKHS.featureMap H x'⟫_ℝ)
      (⟪Δ, RKHS.featureMap H x'⟫_ℝ)]
  have hint_bound : ∀ (ν : Measure X) [IsFiniteMeasure ν], (ν Set.univ).toReal ≤ M →
      |∫ x, Δ x ∂ν| ≤ M * η := fun ν _ hν_mass ↦ by
    have hΔν : Integrable (fun x ↦ Δ x) ν :=
      RKHS.integrable_coe_of_integrable_featureMap Δ
        (integrable_featureMap_of_continuous_kernel hk ν)
    calc |∫ x, Δ x ∂ν|
        = ‖∫ x, Δ x ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖Δ x‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _, η ∂ν :=
        integral_mono hΔν.norm (integrable_const η) hpt_le
      _ = (ν Set.univ).toReal * η := by rw [integral_const, smul_eq_mul, Measure.real_def]
      _ ≤ M * η := mul_le_mul_of_nonneg_right hν_mass hη.le
  have hsq : ‖Δ‖ ^ 2 < ε ^ 2 := by
    have hμk_int := integrable_featureMap_of_continuous_kernel hk (μs k)
    have hμ_int := integrable_featureMap_of_continuous_kernel hk μ
    have hid : ‖Δ‖ ^ 2 = ∫ x, Δ x ∂μs k - ∫ x, Δ x ∂μ := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪Δ, RKHS.meanEmbedding H (μs k) - RKHS.meanEmbedding H μ⟫_ℝ = _
      rw [inner_sub_right, RKHS.inner_meanEmbedding Δ hμk_int, RKHS.inner_meanEmbedding Δ hμ_int]
    have hle1 := hint_bound (μs k) (hμs_mass k)
    have hle2 := hint_bound μ hμ_mass
    have h2M : 2 * M * η ≤ ε ^ 2 / 2 := by
      change 2 * M * (ε ^ 2 / (4 * (M + 1))) ≤ ε ^ 2 / 2
      have hM1 : M + 1 ≠ 0 := by positivity
      calc 2 * M * (ε ^ 2 / (4 * (M + 1)))
          = (M / (M + 1)) * (ε ^ 2 / 2) := by field_simp; ring
        _ ≤ 1 * (ε ^ 2 / 2) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
        _ = ε ^ 2 / 2 := one_mul _
    linarith [abs_le.mp hle1, abs_le.mp hle2, show (0 : ℝ) < ε ^ 2 from sq_pos_of_pos hε]
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

/-- Sequential weak continuity of `ipmContinuousDist (rkhsContUnitBall X H hk)` on finite measures
over a compact space `X`. -/
theorem tendsto_ipmContinuousDist_rkhsContUnitBall {X H : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    {μs νs : ℕ → Measure X} {μ ν : Measure X}
    (hμ_fin : ∀ k, IsFiniteMeasure (μs k)) (hν_fin : ∀ k, IsFiniteMeasure (νs k))
    (hμ : IsFiniteMeasure μ) (hν : IsFiniteMeasure ν)
    (hμ_tend : ∀ φ : C(X, ℝ), Tendsto (fun k ↦ ∫ x, φ x ∂μs k) atTop (𝓝 (∫ x, φ x ∂μ)))
    (hν_tend : ∀ φ : C(X, ℝ), Tendsto (fun k ↦ ∫ x, φ x ∂νs k) atTop (𝓝 (∫ x, φ x ∂ν))) :
    Tendsto (fun k ↦ ipmContinuousDist (rkhsContUnitBall X H hk) (μs k) (νs k)) atTop
      (𝓝 (ipmContinuousDist (rkhsContUnitBall X H hk) μ ν)) := by
  simp_rw [ipmContinuousDist_rkhsContUnitBall_eq_mmd hk, RKHS.mmd_def]
  exact ((tendsto_meanEmbedding hk hμ_fin hμ hμ_tend).sub
    (tendsto_meanEmbedding hk hν_fin hν hν_tend)).norm

/-- Sequential weak continuity of `ipmDist (rkhsUnitBall)` on finite measures over a compact
space `X`. -/
theorem tendsto_ipmDist_rkhsUnitBall {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hk : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    {μs νs : ℕ → Measure X} {μ ν : Measure X}
    (hμ_fin : ∀ k, IsFiniteMeasure (μs k)) (hν_fin : ∀ k, IsFiniteMeasure (νs k))
    (hμ : IsFiniteMeasure μ) (hν : IsFiniteMeasure ν)
    (hμ_tend : ∀ φ : C(X, ℝ), Tendsto (fun k ↦ ∫ x, φ x ∂μs k) atTop (𝓝 (∫ x, φ x ∂μ)))
    (hν_tend : ∀ φ : C(X, ℝ), Tendsto (fun k ↦ ∫ x, φ x ∂νs k) atTop (𝓝 (∫ x, φ x ∂ν))) :
    Tendsto (fun k ↦ ipmDist (rkhsUnitBall (X := X) (H := H)) (μs k) (νs k)) atTop
      (𝓝 (ipmDist (rkhsUnitBall (X := X) (H := H)) μ ν)) := by
  simp_rw [ipmDist_rkhsUnitBall_eq_mmd hk, RKHS.mmd_def]
  exact ((tendsto_meanEmbedding hk hμ_fin hμ hμ_tend).sub
    (tendsto_meanEmbedding hk hν_fin hν hν_tend)).norm

end EnergyAndWeakContinuity

/-! ### 4. Empirical Gram Quadratic Forms, PSD Convexity, and Barycenter Variance Identity -/

section EmpiricalAndBarycenter

/-- Empirical nonnegative measure `∑ i ∈ s, (w i : ℝ≥0∞) • Measure.dirac (x i)` supported on
`{x i | i ∈ s}`. -/
def weightedEmpiricalMeasure {X ι : Type*} [MeasurableSpace X] (s : Finset ι) (w : ι → ℝ≥0)
    (x : ι → X) : Measure X :=
  ∑ i ∈ s, (w i : ℝ≥0∞) • Measure.dirac (x i)

/-- Definitional unfolding of `MeasureTheory.weightedEmpiricalMeasure`. -/
lemma weightedEmpiricalMeasure_def {X ι : Type*} [MeasurableSpace X] (s : Finset ι) (w : ι → ℝ≥0)
    (x : ι → X) :
    weightedEmpiricalMeasure s w x = ∑ i ∈ s, (w i : ℝ≥0∞) • Measure.dirac (x i) := by rfl

/-- `MeasureTheory.weightedEmpiricalMeasure` over `∅` is `0`. -/
@[simp, grind =] theorem weightedEmpiricalMeasure_empty {X ι : Type*} [MeasurableSpace X]
    (w : ι → ℝ≥0) (x : ι → X) : weightedEmpiricalMeasure (∅ : Finset ι) w x = 0 := by
  simp [weightedEmpiricalMeasure_def]

/-- `MeasureTheory.weightedEmpiricalMeasure` over a singleton `{i}`. -/
@[simp, grind =] theorem weightedEmpiricalMeasure_singleton {X ι : Type*} [MeasurableSpace X]
    (i : ι) (w : ι → ℝ≥0) (x : ι → X) :
    weightedEmpiricalMeasure ({i} : Finset ι) w x = (w i : ℝ≥0∞) • Measure.dirac (x i) := by
  rw [weightedEmpiricalMeasure_def, Finset.sum_singleton]

instance instIsFiniteMeasureWeightedEmpiricalMeasure {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (w : ι → ℝ≥0) (x : ι → X) :
    IsFiniteMeasure (weightedEmpiricalMeasure s w x) := by
  classical
  rw [weightedEmpiricalMeasure_def]
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    infer_instance
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hsmul : IsFiniteMeasure ((w i : ℝ≥0∞) • Measure.dirac (x i)) :=
      ⟨by rw [smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ Set.univ)⟩
    exact ⟨by rw [add_apply]
              exact ENNReal.add_lt_top.mpr
                ⟨measure_lt_top _ Set.univ, measure_lt_top _ Set.univ⟩⟩

/-- Every `MeasureTheory.weightedEmpiricalMeasure` with finite weights is a finite measure. -/
theorem isFiniteMeasure_weightedEmpiricalMeasure {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (w : ι → ℝ≥0) (x : ι → X) :
    IsFiniteMeasure (weightedEmpiricalMeasure s w x) :=
  inferInstance

/-- Any function `f : X → ℝ` is integrable against `MeasureTheory.weightedEmpiricalMeasure`
when singletons are measurable. -/
theorem integrable_weightedEmpiricalMeasure {X ι : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (s : Finset ι) (w : ι → ℝ≥0) (x : ι → X) (f : X → ℝ) :
    Integrable f (weightedEmpiricalMeasure s w x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [weightedEmpiricalMeasure_def, Finset.sum_insert hi, ← weightedEmpiricalMeasure_def]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top).add_measure ih

/-- Integration against `MeasureTheory.weightedEmpiricalMeasure` when singletons are measurable:
`∫ z, f z ∂weightedEmpiricalMeasure s w x = ∑ i ∈ s, (w i : ℝ) * f (x i)`. -/
@[simp, grind =] theorem integral_weightedEmpiricalMeasure {X ι : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (s : Finset ι) (w : ι → ℝ≥0) (x : ι → X) (f : X → ℝ) :
    ∫ z, f z ∂weightedEmpiricalMeasure s w x = ∑ i ∈ s, (w i : ℝ) * f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [weightedEmpiricalMeasure_def, Finset.sum_insert hi, ← weightedEmpiricalMeasure_def,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top)
        (integrable_weightedEmpiricalMeasure s w x f),
      integral_smul_measure, integral_dirac, ENNReal.coe_toReal, smul_eq_mul, ih,
      Finset.sum_insert hi]

/-- Any strongly measurable function `f : X → ℝ` is integrable against
`MeasureTheory.weightedEmpiricalMeasure` on an arbitrary measurable space. -/
theorem integrable_weightedEmpiricalMeasure' {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (w : ι → ℝ≥0) (x : ι → X) {f : X → ℝ} (hf : StronglyMeasurable f) :
    Integrable f (weightedEmpiricalMeasure s w x) := by
  classical
  have hdirac : ∀ a : X, Integrable f (Measure.dirac a) := fun a ↦
    ⟨hf.aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_dirac' _ hf.eNorm]
      exact ENNReal.coe_lt_top⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [weightedEmpiricalMeasure_def, Finset.sum_insert hi, ← weightedEmpiricalMeasure_def]
    exact ((hdirac (x i)).smul_measure ENNReal.coe_ne_top).add_measure ih

/-- Integration of a strongly measurable function against
`MeasureTheory.weightedEmpiricalMeasure` on an arbitrary measurable space. -/
theorem integral_weightedEmpiricalMeasure' {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (w : ι → ℝ≥0) (x : ι → X) {f : X → ℝ} (hf : StronglyMeasurable f) :
    ∫ z, f z ∂weightedEmpiricalMeasure s w x = ∑ i ∈ s, (w i : ℝ) * f (x i) := by
  classical
  have hdirac : ∀ a : X, Integrable f (Measure.dirac a) := fun a ↦
    ⟨hf.aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_dirac' _ hf.eNorm]
      exact ENNReal.coe_lt_top⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [weightedEmpiricalMeasure_def, Finset.sum_insert hi, ← weightedEmpiricalMeasure_def,
      integral_add_measure ((hdirac (x i)).smul_measure ENNReal.coe_ne_top)
        (integrable_weightedEmpiricalMeasure' s w x hf),
      integral_smul_measure, integral_dirac' f (x i) hf, ENNReal.coe_toReal, smul_eq_mul, ih,
      Finset.sum_insert hi]

/-- When singletons are measurable, `RKHS.featureMap H` is Bochner integrable against any
`MeasureTheory.weightedEmpiricalMeasure`. -/
theorem integrable_featureMap_weightedEmpiricalMeasure {X H ι : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (s : Finset ι) (w : ι → ℝ≥0) (x : ι → X) :
    Integrable (RKHS.featureMap H) (weightedEmpiricalMeasure s w x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [weightedEmpiricalMeasure_def, Finset.sum_insert hi, ← weightedEmpiricalMeasure_def]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top).add_measure ih

/-- Kernel mean embedding of a weighted empirical measure:
`RKHS.meanEmbedding H (weightedEmpiricalMeasure s w x)` equals
`∑ i ∈ s, (w i : ℝ) • RKHS.featureMap H (x i)`. -/
theorem meanEmbedding_weightedEmpiricalMeasure {X H ι : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (s : Finset ι) (w : ι → ℝ≥0) (x : ι → X) :
    RKHS.meanEmbedding H (weightedEmpiricalMeasure s w x) =
      ∑ i ∈ s, (w i : ℝ) • RKHS.featureMap H (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [weightedEmpiricalMeasure_def, Finset.sum_insert hi, ← weightedEmpiricalMeasure_def,
      RKHS.meanEmbedding_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top)
        (integrable_featureMap_weightedEmpiricalMeasure s w x),
      RKHS.meanEmbedding_smul_measure, RKHS.meanEmbedding_dirac, ENNReal.coe_toReal, ih,
      Finset.sum_insert hi]

/-- Real quadratic form `x ⬝ᵥ (M *ᵥ x)` associated with a matrix `M : Matrix n n ℝ`. -/
def kernelQuadraticForm {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  dotProduct x (M *ᵥ x)

/-- Definitional unfolding of `MeasureTheory.kernelQuadraticForm`. -/
lemma kernelQuadraticForm_def {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x : n → ℝ) :
    kernelQuadraticForm M x = dotProduct x (M *ᵥ x) := by rfl

/-- `MeasureTheory.kernelQuadraticForm` of the zero matrix vanishes. -/
@[simp, grind =] theorem kernelQuadraticForm_zero_left {n : Type*} [Fintype n] (x : n → ℝ) :
    kernelQuadraticForm (0 : Matrix n n ℝ) x = 0 := by
  simp [kernelQuadraticForm_def]

/-- `MeasureTheory.kernelQuadraticForm` at the zero vector vanishes. -/
@[simp, grind =] theorem kernelQuadraticForm_zero_right {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) :
    kernelQuadraticForm M 0 = 0 := by
  simp [kernelQuadraticForm_def]

/-- Evenness of `MeasureTheory.kernelQuadraticForm` under negation. -/
@[simp, grind =] theorem kernelQuadraticForm_neg {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (x : n → ℝ) :
    kernelQuadraticForm M (-x) = kernelQuadraticForm M x := by
  simp [kernelQuadraticForm_def, Matrix.mulVec_neg]

/-- Quadratic homogeneity of `MeasureTheory.kernelQuadraticForm` under scalar multiplication. -/
@[simp, grind =] theorem kernelQuadraticForm_smul {n : Type*} [Fintype n]
    (c : ℝ) (M : Matrix n n ℝ) (x : n → ℝ) :
    kernelQuadraticForm M (c • x) = c ^ 2 * kernelQuadraticForm M x := by
  simp only [kernelQuadraticForm_def, dotProduct_smul, Matrix.mulVec_smul, smul_dotProduct,
    smul_eq_mul]
  ring

/-- Double-sum expansion of `MeasureTheory.kernelQuadraticForm`. -/
theorem kernelQuadraticForm_eq_sum {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x : n → ℝ) :
    kernelQuadraticForm M x = ∑ i : n, ∑ j : n, x i * M i j * x j := by
  simp only [kernelQuadraticForm_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma dotProduct_mulVec_comm_of_transpose {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : Mᵀ = M) (x y : n → ℝ) :
    dotProduct x (M *ᵥ y) = dotProduct y (M *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]

/-- Polarization expansion of `kernelQuadraticForm M (x + y)` for symmetric `M`. -/
theorem kernelQuadraticForm_add {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : Mᵀ = M)
    (x y : n → ℝ) :
    kernelQuadraticForm M (x + y) =
      kernelQuadraticForm M x + 2 * dotProduct x (M *ᵥ y) + kernelQuadraticForm M y := by
  simp only [kernelQuadraticForm_def, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  rw [dotProduct_mulVec_comm_of_transpose hM y x]
  ring

/-- Polarization expansion of `kernelQuadraticForm M (x - y)` for symmetric `M`. -/
theorem kernelQuadraticForm_sub {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : Mᵀ = M)
    (x y : n → ℝ) :
    kernelQuadraticForm M (x - y) =
      kernelQuadraticForm M x - 2 * dotProduct x (M *ᵥ y) + kernelQuadraticForm M y := by
  rw [sub_eq_add_neg, kernelQuadraticForm_add hM x (-y), Matrix.mulVec_neg, dotProduct_neg,
    kernelQuadraticForm_neg]
  ring

/-- Nonnegativity of `MeasureTheory.kernelQuadraticForm` for positive-semidefinite matrices. -/
theorem kernelQuadraticForm_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (x : n → ℝ) :
    0 ≤ kernelQuadraticForm M x := by
  simpa [kernelQuadraticForm_def] using hM.dotProduct_mulVec_nonneg x

/-- Kernel Gram matrix `(RKHS.kernel H (x i) (y j) 1)` for sample families `x : m → X` and
`y : n → X`. -/
def rkhsGramMatrix (H : Type*) {X m n : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (x : m → X) (y : n → X) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ RKHS.kernel H (x i) (y j) 1

/-- Definitional unfolding of `MeasureTheory.rkhsGramMatrix`. -/
lemma rkhsGramMatrix_def (H : Type*) {X m n : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (x : m → X) (y : n → X) :
    rkhsGramMatrix H x y = Matrix.of fun i j ↦ RKHS.kernel H (x i) (y j) 1 := by rfl

/-- Entrywise evaluation of `MeasureTheory.rkhsGramMatrix`. -/
@[simp, grind =] theorem rkhsGramMatrix_apply (H : Type*) {X m n : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (x : m → X) (y : n → X) (i : m) (j : n) :
    rkhsGramMatrix H x y i j = RKHS.kernel H (x i) (y j) 1 := by rfl

/-- Transpose identity `(rkhsGramMatrix H x y)ᵀ = rkhsGramMatrix H y x`. -/
theorem rkhsGramMatrix_transpose (H : Type*) {X m n : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (x : m → X) (y : n → X) :
    (rkhsGramMatrix H x y)ᵀ = rkhsGramMatrix H y x := by
  ext i j
  simp [rkhs_kernel_one_symm]

/-- Symmetry of the self-Gram matrix `(rkhsGramMatrix H x x)ᵀ = rkhsGramMatrix H x x`. -/
theorem rkhsGramMatrix_self_transpose (H : Type*) {X n : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (x : n → X) :
    (rkhsGramMatrix H x x)ᵀ = rkhsGramMatrix H x x :=
  rkhsGramMatrix_transpose H x x

/-- Positive-semidefiniteness of the kernel Gram matrix `rkhsGramMatrix H x x`. -/
theorem posSemidef_rkhsGramMatrix {X H n : Type*} [Finite n] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (x : n → X) :
    (rkhsGramMatrix H x x).PosSemidef := by
  have := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
  · ext i j
    simp [rkhs_kernel_one_symm]
  · have hquad : star w ⬝ᵥ (rkhsGramMatrix H x x *ᵥ w) =
        ‖∑ i : n, w i • RKHS.featureMap H (x i)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right,
        RKHS.featureMap_inner_featureMap]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial, rkhsGramMatrix_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [rkhs_kernel_one_symm (x i) (x j)]
      ring
    rw [hquad]
    exact sq_nonneg _

private lemma rkhs_sum_inner_sum {X H ιA ιB : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (sA : Finset ιA) (wA : ιA → ℝ≥0) (pA : ιA → X)
    (sB : Finset ιB) (wB : ιB → ℝ≥0) (pB : ιB → X) :
    ⟪∑ i ∈ sA, (wA i : ℝ) • RKHS.featureMap H (pA i),
      ∑ j ∈ sB, (wB j : ℝ) • RKHS.featureMap H (pB j)⟫_ℝ =
    ∑ i ∈ sA, ∑ j ∈ sB, (wA i : ℝ) * RKHS.kernel H (pA i) (pB j) 1 * (wB j : ℝ) := by
  rw [sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, RKHS.featureMap_inner_featureMap]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rkhs_kernel_one_symm (pA i) (pB j)]
  ring

/-- Two-sample empirical squared-MMD double-sum identity over finite index sets when singletons are
measurable. -/
theorem ipmDist_rkhsUnitBall_empirical_finset_sq {X H ι₁ ι₂ : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ]
    (s₁ : Finset ι₁) (a : ι₁ → ℝ≥0) (x : ι₁ → X)
    (s₂ : Finset ι₂) (b : ι₂ → ℝ≥0) (y : ι₂ → X) :
    ipmDist (rkhsUnitBall (X := X) (H := H))
        (weightedEmpiricalMeasure s₁ a x) (weightedEmpiricalMeasure s₂ b y) ^ 2 =
      (∑ i ∈ s₁, ∑ i' ∈ s₁, (a i : ℝ) * RKHS.kernel H (x i) (x i') 1 * (a i' : ℝ)) -
        2 * (∑ i ∈ s₁, ∑ j ∈ s₂, (a i : ℝ) * RKHS.kernel H (x i) (y j) 1 * (b j : ℝ)) +
        (∑ j ∈ s₂, ∑ j' ∈ s₂, (b j : ℝ) * RKHS.kernel H (y j) (y j') 1 * (b j' : ℝ)) := by
  have hed : ipmEDist (rkhsUnitBall (X := X) (H := H))
      (weightedEmpiricalMeasure s₁ a x) (weightedEmpiricalMeasure s₂ b y) =
      ENNReal.ofReal
        (RKHS.mmd H (weightedEmpiricalMeasure s₁ a x) (weightedEmpiricalMeasure s₂ b y)) :=
    ipmEDist_rkhsUnitBall_eq_ofReal_mmd_of_integrable
      (integrable_featureMap_weightedEmpiricalMeasure s₁ a x)
      (integrable_featureMap_weightedEmpiricalMeasure s₂ b y)
  rw [ipmDist_def, hed, ENNReal.toReal_ofReal (RKHS.mmd_nonneg _ _), RKHS.mmd_def,
    meanEmbedding_weightedEmpiricalMeasure, meanEmbedding_weightedEmpiricalMeasure,
    norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    rkhs_sum_inner_sum s₁ a x s₁ a x, rkhs_sum_inner_sum s₁ a x s₂ b y,
    rkhs_sum_inner_sum s₂ b y s₂ b y]

/-- Two-sample empirical squared-MMD Gram quadratic form identity on an arbitrary measurable space
with measurable singletons:
`ipmDist (rkhsUnitBall) (weightedEmpiricalMeasure univ a x) (weightedEmpiricalMeasure univ b y) ^ 2`
`= aᵀ G_xx a - 2 aᵀ G_xy b + bᵀ G_yy b`. -/
theorem ipmDist_rkhsUnitBall_empirical_sq {X H m n : Type*} [Fintype m] [Fintype n]
    [MeasurableSpace X] [MeasurableSingletonClass X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (a : m → ℝ≥0) (x : m → X) (b : n → ℝ≥0) (y : n → X) :
    ipmDist (rkhsUnitBall (X := X) (H := H))
        (weightedEmpiricalMeasure Finset.univ a x) (weightedEmpiricalMeasure Finset.univ b y) ^ 2 =
      kernelQuadraticForm (rkhsGramMatrix H x x) (fun i ↦ (a i : ℝ)) -
        2 * dotProduct (fun i ↦ (a i : ℝ)) (rkhsGramMatrix H x y *ᵥ fun j ↦ (b j : ℝ)) +
        kernelQuadraticForm (rkhsGramMatrix H y y) (fun j ↦ (b j : ℝ)) := by
  have hcross : dotProduct (fun i ↦ (a i : ℝ)) (rkhsGramMatrix H x y *ᵥ fun j ↦ (b j : ℝ)) =
      ∑ i : m, ∑ j : n, (a i : ℝ) * RKHS.kernel H (x i) (y j) 1 * (b j : ℝ) := by
    simp only [dotProduct, Matrix.mulVec, rkhsGramMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [ipmDist_rkhsUnitBall_empirical_finset_sq Finset.univ a x Finset.univ b y,
    kernelQuadraticForm_eq_sum, kernelQuadraticForm_eq_sum, hcross]
  simp only [rkhsGramMatrix_apply]

/-- Two-sample empirical squared-MMD Gram quadratic form identity on an arbitrary measurable space
whose RKHS elements are measurable, without requiring `MeasurableSingletonClass X`. -/
theorem ipmDist_rkhsUnitBall_empirical_sq_of_measurable {X H m n : Type*} [Fintype m] [Fintype n]
    [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (hmeas : ∀ f : H, Measurable (f : X → ℝ))
    (a : m → ℝ≥0) (x : m → X) (b : n → ℝ≥0) (y : n → X) :
    ipmDist (rkhsUnitBall (X := X) (H := H))
        (weightedEmpiricalMeasure Finset.univ a x) (weightedEmpiricalMeasure Finset.univ b y) ^ 2 =
      kernelQuadraticForm (rkhsGramMatrix H x x) (fun i ↦ (a i : ℝ)) -
        2 * dotProduct (fun i ↦ (a i : ℝ)) (rkhsGramMatrix H x y *ᵥ fun j ↦ (b j : ℝ)) +
        kernelQuadraticForm (rkhsGramMatrix H y y) (fun j ↦ (b j : ℝ)) := by
  let μ₁ := weightedEmpiricalMeasure Finset.univ a x
  let μ₂ := weightedEmpiricalMeasure Finset.univ b y
  let u₁ : H := ∑ i : m, (a i : ℝ) • RKHS.featureMap H (x i)
  let u₂ : H := ∑ j : n, (b j : ℝ) • RKHS.featureMap H (y j)
  let v : H := u₁ - u₂
  have hint₁ (f : H) : Integrable f μ₁ :=
    integrable_weightedEmpiricalMeasure' Finset.univ a x (hmeas f).stronglyMeasurable
  have hint₂ (f : H) : Integrable f μ₂ :=
    integrable_weightedEmpiricalMeasure' Finset.univ b y (hmeas f).stronglyMeasurable
  have hinner (f : H) : ∫ z, f z ∂μ₁ - ∫ z, f z ∂μ₂ = ⟪f, v⟫_ℝ := by
    rw [integral_weightedEmpiricalMeasure' Finset.univ a x (hmeas f).stronglyMeasurable,
      integral_weightedEmpiricalMeasure' Finset.univ b y (hmeas f).stronglyMeasurable]
    simp [v, u₁, u₂, inner_sub_right, inner_sum, inner_smul_right, RKHS.inner_featureMap]
  have hed : ipmEDist (rkhsUnitBall (X := X) (H := H)) μ₁ μ₂ = ENNReal.ofReal ‖v‖ := by
    refine le_antisymm (ipmEDist_le_ofReal fun g hg ↦ ?_) ?_
    · rcases (mem_rkhsUnitBall_iff.mp hg) with ⟨f, hf_norm, hfg⟩
      refine ⟨hfg ▸ hint₁ f, hfg ▸ hint₂ f, ?_⟩
      rw [← hfg, hinner f]
      exact (abs_real_inner_le_norm f v).trans
        ((mul_le_mul_of_nonneg_right hf_norm (norm_nonneg v)).trans (one_mul _).le)
    · by_cases hv : v = 0
      · simp [v, hv]
      · let f : H := ‖v‖⁻¹ • v
        have hf_norm : ‖f‖ ≤ 1 := le_of_eq (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])
        have hval : ∫ z, f z ∂μ₁ - ∫ z, f z ∂μ₂ = ‖v‖ := by
          rw [hinner f, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]
        simpa [hval, abs_of_nonneg (norm_nonneg v)] using
          le_ipmEDist (G := rkhsUnitBall (X := X) (H := H))
            (mem_rkhsUnitBall_iff.mpr ⟨f, hf_norm, rfl⟩) (hint₁ f) (hint₂ f)
  have hsq : ipmDist (rkhsUnitBall (X := X) (H := H)) μ₁ μ₂ ^ 2 =
      ⟪u₁, u₁⟫_ℝ - 2 * ⟪u₁, u₂⟫_ℝ + ⟪u₂, u₂⟫_ℝ := by
    rw [ipmDist_def, hed, ENNReal.toReal_ofReal (norm_nonneg v)]
    change ‖u₁ - u₂‖ ^ 2 = _
    rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hcross : dotProduct (fun i ↦ (a i : ℝ)) (rkhsGramMatrix H x y *ᵥ fun j ↦ (b j : ℝ)) =
      ∑ i : m, ∑ j : n, (a i : ℝ) * RKHS.kernel H (x i) (y j) 1 * (b j : ℝ) := by
    simp only [dotProduct, Matrix.mulVec, rkhsGramMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsq, rkhs_sum_inner_sum Finset.univ a x Finset.univ a x,
    rkhs_sum_inner_sum Finset.univ a x Finset.univ b y,
    rkhs_sum_inner_sum Finset.univ b y Finset.univ b y,
    kernelQuadraticForm_eq_sum, kernelQuadraticForm_eq_sum, hcross]
  simp only [rkhsGramMatrix_apply]

/-- Shared-support empirical squared-MMD Gram quadratic form identity:
`ipmDist (rkhsUnitBall) (weightedEmpiricalMeasure univ u z) (weightedEmpiricalMeasure univ v z)^2`
`= kernelQuadraticForm (rkhsGramMatrix H z z) (fun i ↦ (u i : ℝ) - (v i : ℝ))`. -/
theorem ipmDist_rkhsUnitBall_empirical_shared_sq {X H n : Type*} [Fintype n]
    [MeasurableSpace X] [MeasurableSingletonClass X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (z : n → X) (u v : n → ℝ≥0) :
    ipmDist (rkhsUnitBall (X := X) (H := H))
        (weightedEmpiricalMeasure Finset.univ u z) (weightedEmpiricalMeasure Finset.univ v z) ^ 2 =
      kernelQuadraticForm (rkhsGramMatrix H z z) (fun i ↦ (u i : ℝ) - (v i : ℝ)) := by
  change _ = kernelQuadraticForm (rkhsGramMatrix H z z) ((fun i ↦ (u i : ℝ)) - (fun i ↦ (v i : ℝ)))
  rw [ipmDist_rkhsUnitBall_empirical_sq u z v z,
    kernelQuadraticForm_sub (rkhsGramMatrix_self_transpose H z)]

/-- Exact algebraic convexity identity for symmetric quadratic forms:
`(1 - t) * Q_G(u) + t * Q_G(v) - Q_G((1 - t) • u + t • v) = t * (1 - t) * Q_G(u - v)`. -/
theorem kernelQuadraticForm_convex_identity {n : Type*} [Fintype n] {G : Matrix n n ℝ}
    (hG : Gᵀ = G) (u v : n → ℝ) (t : ℝ) :
    (1 - t) * kernelQuadraticForm G u + t * kernelQuadraticForm G v -
      kernelQuadraticForm G ((1 - t) • u + t • v) =
    t * (1 - t) * kernelQuadraticForm G (u - v) := by
  rw [kernelQuadraticForm_add hG ((1 - t) • u) (t • v),
    kernelQuadraticForm_smul (1 - t) G u, kernelQuadraticForm_smul t G v,
    kernelQuadraticForm_sub hG u v]
  simp only [dotProduct_smul, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Convexity of `MeasureTheory.kernelQuadraticForm G` on `Set.univ` whenever `G.PosSemidef`. -/
theorem convexOn_kernelQuadraticForm {n : Type*} [Fintype n] {G : Matrix n n ℝ}
    (hG : G.PosSemidef) :
    ConvexOn ℝ Set.univ (kernelQuadraticForm G) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hG_symm : Gᵀ = G := by
    ext i j
    simpa using (hG.isHermitian.apply j i).symm
  have ha_eq : a = 1 - b := by linarith
  have hb_le : b ≤ 1 := by linarith
  have hid := kernelQuadraticForm_convex_identity hG_symm u v b
  have hquad_nonneg : 0 ≤ kernelQuadraticForm G (u - v) := kernelQuadraticForm_nonneg hG (u - v)
  have hprod_nonneg : 0 ≤ b * (1 - b) * kernelQuadraticForm G (u - v) :=
    mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hb_le)) hquad_nonneg
  rw [ha_eq]
  simp only [smul_eq_mul]
  linarith

/-- Convexity of `MeasureTheory.kernelQuadraticForm G` on the nonnegative orthant
`{w : n → ℝ | ∀ i, 0 ≤ w i}` whenever `G.PosSemidef`. -/
theorem convexOn_kernelQuadraticForm_nonneg {n : Type*} [Fintype n] {G : Matrix n n ℝ}
    (hG : G.PosSemidef) :
    ConvexOn ℝ {w : n → ℝ | ∀ i, 0 ≤ w i} (kernelQuadraticForm G) := by
  refine (convexOn_kernelQuadraticForm hG).subset (Set.subset_univ _) ?_
  intro u hu v hv a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i))

/-- Exact weighted barycenter variance decomposition for symmetric quadratic forms:
when `∑ i ∈ I, ρ i = 1` and `Gᵀ = G`,
`∑ i ∈ I, ρ i * kernelQuadraticForm G (u i - β) =
  (∑ i ∈ I, ρ i * kernelQuadraticForm G (u i - uBar)) + kernelQuadraticForm G (uBar - β)`
where `uBar = ∑ j ∈ I, ρ j • u j`. -/
theorem weighted_kernelQuadraticForm_sub_eq {ι n : Type*} [Fintype n] (I : Finset ι)
    (G : Matrix n n ℝ) (hG : Gᵀ = G) (ρ : ι → ℝ) (hρ : ∑ i ∈ I, ρ i = 1)
    (u : ι → n → ℝ) (β : n → ℝ) :
    ∑ i ∈ I, ρ i * kernelQuadraticForm G (u i - β) =
      (∑ i ∈ I, ρ i * kernelQuadraticForm G (u i - ∑ j ∈ I, ρ j • u j)) +
        kernelQuadraticForm G ((∑ j ∈ I, ρ j • u j) - β) := by
  let uBar : n → ℝ := ∑ j ∈ I, ρ j • u j
  have hsplit : ∀ i : ι,
      kernelQuadraticForm G (u i - β) =
        kernelQuadraticForm G (u i - uBar) +
          2 * dotProduct (u i - uBar) (G *ᵥ (uBar - β)) +
          kernelQuadraticForm G (uBar - β) := fun i ↦ by
    simpa only [sub_add_sub_cancel] using kernelQuadraticForm_add hG (u i - uBar) (uBar - β)
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  have hcross : ∑ i ∈ I, ρ i * (2 * dotProduct (u i - uBar) (G *ᵥ (uBar - β))) = 0 := by
    have hrew : (∑ i ∈ I, ρ i * (2 * dotProduct (u i - uBar) (G *ᵥ (uBar - β)))) =
        2 * dotProduct (∑ i ∈ I, ρ i • (u i - uBar)) (G *ᵥ (uBar - β)) := by
      rw [sum_dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_dotProduct, smul_eq_mul]
      ring
    have hsum_zero : (∑ i ∈ I, ρ i • (u i - uBar)) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul, hρ, one_smul, sub_self]
    rw [hrew, hsum_zero, zero_dotProduct, mul_zero]
  have hlast : ∑ i ∈ I, ρ i * kernelQuadraticForm G (uBar - β) =
      kernelQuadraticForm G (uBar - β) := by
    rw [← Finset.sum_mul, hρ, one_mul]
  rw [hcross, hlast, add_zero]

/-- Closed-form global optimality of the weighted barycenter `∑ j ∈ I, ρ j • u j` for
positive-semidefinite `G` when `∑ i ∈ I, ρ i = 1`. -/
theorem weighted_kernelQuadraticForm_sub_le {ι n : Type*} [Fintype n] (I : Finset ι)
    (G : Matrix n n ℝ) (hG : G.PosSemidef) (ρ : ι → ℝ) (hρ : ∑ i ∈ I, ρ i = 1)
    (u : ι → n → ℝ) (β : n → ℝ) :
    ∑ i ∈ I, ρ i * kernelQuadraticForm G (u i - ∑ j ∈ I, ρ j • u j) ≤
      ∑ i ∈ I, ρ i * kernelQuadraticForm G (u i - β) := by
  have hG_symm : Gᵀ = G := by
    ext i j
    simpa using (hG.isHermitian.apply j i).symm
  rw [weighted_kernelQuadraticForm_sub_eq I G hG_symm ρ hρ u β]
  exact le_add_of_nonneg_right (kernelQuadraticForm_nonneg hG _)

/-- Nonnegativity preservation of the weighted Euclidean barycenter `∑ j ∈ I, ρ j • u j` under
nonnegative weights `0 ≤ ρ i` and nonnegative vectors `0 ≤ u i r`. -/
theorem uBar_nonneg {ι n : Type*} (I : Finset ι) (ρ : ι → ℝ) (u : ι → n → ℝ)
    (hρ : ∀ i ∈ I, 0 ≤ ρ i) (hu : ∀ i ∈ I, ∀ r, 0 ≤ u i r) (r : n) :
    0 ≤ (∑ j ∈ I, ρ j • u j) r := by
  rw [Finset.sum_apply]
  exact Finset.sum_nonneg fun j hj ↦ mul_nonneg (hρ j hj) (hu j hj r)

end EmpiricalAndBarycenter

/-! ### 5. Calibration Witness on `[0, 1]` -/

section Witnesses

/-- Concrete real reproducing kernel Hilbert space on `[0, 1]` generated by the continuous
product kernel `k(x, y) = x * y`. -/
abbrev unitIntervalOuterRKHS :=
  RKHS.OfKernel (RKHS.outerKernel ℝ (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))

private lemma unitIntervalOuterRKHS_kernel_one
    (x y : Set.Icc (0 : ℝ) 1) :
    RKHS.kernel unitIntervalOuterRKHS x y 1 = (x : ℝ) * (y : ℝ) := by
  rw [RKHS.OfKernel.kernel_ofKernel, RKHS.outerKernel_apply, rankOne_apply,
    RCLike.inner_apply, conj_trivial, one_mul, smul_eq_mul, mul_comm]

/-- Continuity of the product kernel `k(x, y) = x * y` on `[0, 1] × [0, 1]`. -/
theorem continuous_unitIntervalOuterRKHS_kernel :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      RKHS.kernel unitIntervalOuterRKHS p.1 p.2 1) := by
  simp_rw [unitIntervalOuterRKHS_kernel_one]
  exact continuous_subtype_val.fst'.mul continuous_subtype_val.snd'

/-- Calibration witness for `MeasureTheory.ipmContinuousDist` on `MeasureTheory.rkhsContUnitBall`
over `[0, 1]` with the linear kernel `k(x, y) = x * y`: the MMD between `δ₀` and `δ₁` equals `1`.
-/
theorem ipmContinuousDist_unitIntervalOuterRKHS_dirac :
    ipmContinuousDist
        (rkhsContUnitBall (Set.Icc (0 : ℝ) 1) unitIntervalOuterRKHS
          continuous_unitIntervalOuterRKHS_kernel)
        (Measure.dirac ⟨0, left_mem_Icc.mpr zero_le_one⟩)
        (Measure.dirac ⟨1, right_mem_Icc.mpr zero_le_one⟩) = 1 := by
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  rw [ipmContinuousDist_rkhsContUnitBall_eq_mmd, RKHS.mmd_def,
    RKHS.meanEmbedding_dirac, RKHS.meanEmbedding_dirac]
  have hsq : ‖RKHS.featureMap unitIntervalOuterRKHS x₀ -
      RKHS.featureMap unitIntervalOuterRKHS x₁‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      RKHS.featureMap_inner_featureMap, RKHS.featureMap_inner_featureMap,
      RKHS.featureMap_inner_featureMap, RKHS.featureMap_inner_featureMap,
      unitIntervalOuterRKHS_kernel_one, unitIntervalOuterRKHS_kernel_one,
      unitIntervalOuterRKHS_kernel_one, unitIntervalOuterRKHS_kernel_one]
    simp [x₀, x₁]
  nlinarith [norm_nonneg (RKHS.featureMap unitIntervalOuterRKHS x₀ -
    RKHS.featureMap unitIntervalOuterRKHS x₁)]

end Witnesses

end MeasureTheory
