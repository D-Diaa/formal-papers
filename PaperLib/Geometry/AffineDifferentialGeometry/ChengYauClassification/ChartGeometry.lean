module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.BlaschkeGeometry

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Uniform Blaschke Chart Geometry and Omori–Yau Barrier

This file establishes the uniform Blaschke chart geometry for a smooth strictly convex bounded
domain `D : SmoothStrictlyConvexDomain n`:

- `TauCeti.iteratedFDeriv_comp_affine`: exact formula for higher derivatives of affine pullbacks.
- `TauCeti.SmoothStrictlyConvexDomain.exists_uniformChartRadius`: existence of a uniform Blaschke
  chart radius `r₀ > 0` with uniform equivalence of `-ρ`, uniform ellipticity (`1/2` to `2`), and
  uniform `C²` bounds for the pulled-back Blaschke metric `G_{x₀}`.
- `TauCeti.SmoothStrictlyConvexDomain.norm_ringInverse_chartInvSqrt_comp_le`: uniform chart
  transition bound `‖S_{x₁}⁻¹ ∘ S_{x₀}‖ ≤ √2`.
- `TauCeti.SmoothStrictlyConvexDomain.barrier` and `barrier_chart_bounds`: positive exhaustion
  barrier `φ(x) = log(maxNegRho + 1) - log(-ρ(x))` with universal `C¹` and `C²` bounds at every
  Blaschke chart origin.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace NNReal Real

namespace TauCeti

/-! ### Higher Derivatives of Affine Pullbacks -/

section AffinePullback

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `k`-th iterated Fréchet derivative of `f ∘ (y ↦ x₀ + S y)` for a smooth map `f` and
continuous linear map `S`. -/
lemma iteratedFDeriv_comp_affine {f : E → F} (hf : ContDiff ℝ ∞ f) (x₀ : E) (S : E →L[ℝ] E) :
    ∀ (k : ℕ) (y : E),
      iteratedFDeriv ℝ k (fun z ↦ f (x₀ + S z)) y =
        (iteratedFDeriv ℝ k f (x₀ + S y)).compContinuousLinearMap fun _ ↦ S
  | 0, y => by
    ext m
    simp [iteratedFDeriv_zero_apply]
  | k + 1, y => by
    have hIH : iteratedFDeriv ℝ k (fun z ↦ f (x₀ + S z)) =
        fun z ↦ (iteratedFDeriv ℝ k f (x₀ + S z)).compContinuousLinearMap fun _ ↦ S :=
      funext (iteratedFDeriv_comp_affine hf x₀ S k)
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k ↦ S)
    have hfk : ContDiff ℝ ∞ (iteratedFDeriv ℝ k f) := hf.iteratedFDeriv_right (by simp)
    have hd1 : HasFDerivAt (fun z ↦ iteratedFDeriv ℝ k f (x₀ + S z))
        (fderiv ℝ (iteratedFDeriv ℝ k f) (x₀ + S y) ∘L S) y :=
      (hfk.differentiable (by simp) (x₀ + S y)).hasFDerivAt.comp y
        ((S.hasFDerivAt (x := y)).const_add x₀)
    have hd2 : HasFDerivAt (iteratedFDeriv ℝ k (fun z ↦ f (x₀ + S z)))
        (L ∘L (fderiv ℝ (iteratedFDeriv ℝ k f) (x₀ + S y) ∘L S)) y := by
      rw [hIH]
      exact L.hasFDerivAt.comp y hd1
    ext m
    rw [iteratedFDeriv_succ_apply_left, hd2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, L,
      ContinuousMultilinearMap.compContinuousLinearMapL_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_succ_apply_left]
    rfl

lemma norm_iteratedFDeriv_comp_affine_le {f : E → F} (hf : ContDiff ℝ ∞ f) (x₀ : E)
    (S : E →L[ℝ] E) (k : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ k (fun z ↦ f (x₀ + S z)) y‖ ≤
      ‖iteratedFDeriv ℝ k f (x₀ + S y)‖ * ‖S‖ ^ k := by
  rw [iteratedFDeriv_comp_affine hf x₀ S k y]
  calc ‖(iteratedFDeriv ℝ k f (x₀ + S y)).compContinuousLinearMap fun _ ↦ S‖
      ≤ ‖iteratedFDeriv ℝ k f (x₀ + S y)‖ * ∏ _i : Fin k, ‖S‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ k f (x₀ + S y)‖ * ‖S‖ ^ k := by simp

end AffinePullback

private lemma norm_fderiv_gradient_eq_norm_iteratedFDeriv_two {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (∇ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
  change ‖iteratedFDeriv ℝ 1 ((InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ f) x‖ = _
  rw [(InnerProductSpace.toDual ℝ E).symm.norm_iteratedFDeriv_comp_left,
    norm_iteratedFDeriv_fderiv]

/-! ### Uniform Blaschke Chart Geometry -/

namespace SmoothStrictlyConvexDomain

variable {n : ℕ} (D : SmoothStrictlyConvexDomain n)

local notation "E" => EuclideanSpace ℝ (Fin n)

private lemma chartMap_eq_add (x₀ y : E) : D.chartMap x₀ y = x₀ + D.chartInvSqrt x₀ y := rfl

private lemma pulledBackMetric_eq_comp (x₀ y : E) :
    D.pulledBackMetric x₀ y =
      D.chartInvSqrt x₀ ∘L D.blaschkeMetric (D.chartMap x₀ y) ∘L D.chartInvSqrt x₀ := rfl

private lemma chartScaledRho_eq_mul (x₀ y : E) :
    D.chartScaledRho x₀ y = (-D.ρ x₀)⁻¹ * (-D.ρ (D.chartMap x₀ y)) := rfl

/-- Maximum value of `-D.ρ` on `closure D.domain`. -/
def maxNegRho : ℝ :=
  sSup ((fun x ↦ -D.ρ x) '' closure D.domain)

lemma neg_rho_le_maxNegRho {x : E} (hx : x ∈ closure D.domain) : -D.ρ x ≤ D.maxNegRho := by
  refine le_csSup ?_ (mem_image_of_mem _ hx)
  exact (D.isCompact_closure_domain.image D.smooth.continuous.neg).bddAbove

lemma maxNegRho_pos : 0 < D.maxNegRho := by
  obtain ⟨x₀, hx₀⟩ := D.nonempty
  exact lt_of_lt_of_le (neg_pos.mpr hx₀) (D.neg_rho_le_maxNegRho (subset_closure hx₀))

lemma norm_chartInvSqrt_le {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    ‖D.chartInvSqrt x₀‖ ≤ Real.sqrt (2 * (-D.ρ x₀) / D.c₀) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (D.norm_chartInvSqrt_apply_le hx₀)

lemma pulledBackMetric_eq_chartScaledRho {x₀ y : E} (hx₀ : x₀ ∈ D.domain)
    (hy : D.chartMap x₀ y ∈ D.domain) :
    D.pulledBackMetric x₀ y =
      -(2 * D.chartScaledRho x₀ y)⁻¹ • fderiv ℝ (∇ (D.chartScaledRho x₀)) y +
        (4 * (D.chartScaledRho x₀ y) ^ 2)⁻¹ •
          (InnerProductSpace.toDual ℝ E (∇ (D.chartScaledRho x₀) y)).smulRight
            (∇ (D.chartScaledRho x₀) y) := by
  have hpos₀ : 0 < -D.ρ x₀ := neg_pos.mpr hx₀
  have hposy : 0 < -D.ρ (D.chartMap x₀ y) := neg_pos.mpr hy
  have hρne : D.ρ x₀ ≠ 0 := hx₀.ne
  have hρyne : D.ρ (D.chartMap x₀ y) ≠ 0 := hy.ne
  have hS := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
    (D.posDef_blaschkeMetric hx₀)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [D.pulledBackMetric_eq_comp, ContinuousLinearMap.comp_apply, D.blaschkeMetric_apply hy,
    map_add, map_smul, add_apply, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    InnerProductSpace.toDual_apply_apply, D.fderiv_gradient_chartScaledRho hx₀ y,
    D.gradient_chartScaledRho hx₀ y, smul_neg, smul_smul, inner_neg_left, inner_smul_left,
    RCLike.conj_to_real, D.chartScaledRho_eq_mul]
  have hs : ⟪D.chartInvSqrt x₀ (∇ D.ρ (D.chartMap x₀ y)), v⟫_ℝ =
      ⟪∇ D.ρ (D.chartMap x₀ y), D.chartInvSqrt x₀ v⟫_ℝ := hS _ _
  rw [hs]
  congr 1
  · rw [← neg_smul]
    congr 1
    field_simp [hpos₀.ne', hposy.ne', hρne, hρyne]
  · rw [← neg_smul]
    congr 1
    field_simp [hpos₀.ne', hposy.ne', hρne, hρyne]

/-- **Uniform Blaschke chart geometry**: there exists `r₀ > 0` (depending only on `D`) such that
for every `x₀ ∈ Ω`, `T_{x₀}` maps `closedBall 0 (2 * r₀)` into `Ω`, `-ρ` varies by at most a
factor of `2`, and the pulled-back Blaschke metric `G_{x₀}` is uniformly elliptic (`1/2` to `2`)
with uniformly bounded `C²` norm. -/
theorem exists_uniformChartRadius :
    ∃ r₀ : D.ChartRadius, D.IsUniformChartRadius r₀ := by
  obtain ⟨R₀, hR₀⟩ := D.isCompact_closure_domain.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 0 + 1
  let K : Set E := closedBall (0 : E) R
  have hK_cpt : IsCompact K := isCompact_closedBall 0 R
  have hK_sub : ∀ x ∈ closure D.domain, ∀ w : E, ‖w‖ ≤ 1 → x + w ∈ K := fun x hx w hw ↦ by
    have hx' : ‖x‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hR₀ hx
    rw [mem_closedBall, dist_zero_right]
    calc ‖x + w‖ ≤ ‖x‖ + ‖w‖ := norm_add_le x w
      _ ≤ R₀ + 1 := add_le_add hx' hw
      _ ≤ R := by dsimp only [R]; linarith [le_max_left R₀ 0]
  have hcont_d : ∀ k : ℕ, ContinuousOn (iteratedFDeriv ℝ k D.ρ) K := fun k ↦
    (D.smooth.continuous_iteratedFDeriv (hm := by simp)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hK_cpt.exists_bound_of_continuousOn (hcont_d 2)
  obtain ⟨M₃, hM₃⟩ := hK_cpt.exists_bound_of_continuousOn (hcont_d 3)
  obtain ⟨M₄, hM₄⟩ := hK_cpt.exists_bound_of_continuousOn (hcont_d 4)
  let M : ℝ := max (max (max M₂ M₃) M₄) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM2 : ∀ x ∈ K, ‖iteratedFDeriv ℝ 2 D.ρ x‖ ≤ M := fun x hx ↦
    (hM₂ x hx).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hM3 : ∀ x ∈ K, ‖iteratedFDeriv ℝ 3 D.ρ x‖ ≤ M := fun x hx ↦
    (hM₃ x hx).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hM4 : ∀ x ∈ K, ‖iteratedFDeriv ℝ 4 D.ρ x‖ ≤ M := fun x hx ↦
    (hM₄ x hx).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hM2_grad : ∀ x ∈ K, ‖fderiv ℝ (∇ D.ρ) x‖ ≤ M := fun x hx ↦ by
    rw [norm_fderiv_gradient_eq_norm_iteratedFDeriv_two x]
    exact hM2 x hx
  -- Step 2: Choose `r₁ > 0` keeping `T_{x₀}(closedBall 0 (2 r₁)) ⊆ K` and `chartScaledRho ≈ 1`.
  let s_max : ℝ := D.maxNegRho
  have hs_max : 0 < s_max := D.maxNegRho_pos
  let S_bnd : ℝ := Real.sqrt (2 * s_max / D.c₀)
  have hS_bnd_pos : 0 < S_bnd := Real.sqrt_pos.mpr (div_pos (by positivity) D.hc₀)
  let L₁ : ℝ := 2 + 2 * M / D.c₀
  have hL₁_pos : 0 < L₁ := by have := D.hc₀; positivity
  let r₁ : ℝ := min (min (1 / (2 * S_bnd)) (1 / (4 * L₁))) (1 / 2)
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_S : 2 * r₁ * S_bnd ≤ 1 := by
    have h1 : r₁ ≤ 1 / (2 * S_bnd) := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : r₁ * (2 * S_bnd) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hr₁_L : 2 * r₁ * L₁ ≤ 1 / 2 := by
    have h1 : r₁ ≤ 1 / (4 * L₁) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : r₁ * (4 * L₁) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hr₁_half : 2 * r₁ ≤ 1 := by
    have h1 : r₁ ≤ 1 / 2 := min_le_right _ _
    linarith
  have hmapsK : ∀ x₀ ∈ D.domain, ∀ y ∈ closedBall (0 : E) (2 * r₁), D.chartMap x₀ y ∈ K := by
    intro x₀ hx₀ y hy
    have hy' : ‖y‖ ≤ 2 * r₁ := by simpa [mem_closedBall, dist_zero_right] using hy
    have hS : ‖D.chartInvSqrt x₀ y‖ ≤ 1 := by
      have h1 := D.norm_chartInvSqrt_apply_le hx₀ y
      have h2 : Real.sqrt (2 * (-D.ρ x₀) / D.c₀) ≤ S_bnd :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (D.neg_rho_le_maxNegRho (subset_closure hx₀)) (by norm_num))
          D.hc₀.le)
      calc ‖D.chartInvSqrt x₀ y‖
          ≤ Real.sqrt (2 * (-D.ρ x₀) / D.c₀) * ‖y‖ := h1
        _ ≤ S_bnd * (2 * r₁) := mul_le_mul h2 hy' (norm_nonneg _) hS_bnd_pos.le
        _ ≤ 1 := by linarith [hr₁_S]
    exact hK_sub x₀ (subset_closure hx₀) (D.chartInvSqrt x₀ y) hS
  have hd1_rho : ∀ x₀ ∈ D.domain, ∀ y ∈ closedBall (0 : E) (2 * r₁),
      ‖fderiv ℝ (D.chartScaledRho x₀) y‖ ≤ L₁ := by
    intro x₀ hx₀ y hy
    have hpos₀ : 0 < -D.ρ x₀ := neg_pos.mpr hx₀
    have hρne : D.ρ x₀ ≠ 0 := hx₀.ne
    have hy' : ‖y‖ ≤ 2 * r₁ := by simpa [mem_closedBall, dist_zero_right] using hy
    have hgrad_diff : ‖∇ D.ρ (D.chartMap x₀ y) - ∇ D.ρ x₀‖ ≤ M * ‖D.chartInvSqrt x₀ y‖ := by
      have hmv := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (D.contDiffAt_gradient_rho z).differentiableAt (by simp))
        hM2_grad (hmapsK x₀ hx₀ 0 (mem_closedBall_self (by positivity))) (hmapsK x₀ hx₀ y hy)
      simpa [D.chartMap_eq_add] using hmv
    refine ContinuousLinearMap.opNorm_le_bound _ hL₁_pos.le fun v ↦ ?_
    rw [D.fderiv_chartScaledRho, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos₀), Real.norm_eq_abs,
      ← inner_gradient_left]
    have hsplit : ⟪∇ D.ρ (D.chartMap x₀ y), D.chartInvSqrt x₀ v⟫_ℝ =
        ⟪∇ D.ρ x₀, D.chartInvSqrt x₀ v⟫_ℝ +
          ⟪∇ D.ρ (D.chartMap x₀ y) - ∇ D.ρ x₀, D.chartInvSqrt x₀ v⟫_ℝ := by
      rw [inner_sub_left]; ring
    rw [hsplit]
    have hterm1 : |⟪∇ D.ρ x₀, D.chartInvSqrt x₀ v⟫_ℝ| ≤ 2 * (-D.ρ x₀) * ‖v‖ :=
      D.abs_inner_gradient_rho_chartInvSqrt_le hx₀ v
    have hS_sq : Real.sqrt (2 * (-D.ρ x₀) / D.c₀) ^ 2 = 2 * (-D.ρ x₀) / D.c₀ :=
      Real.sq_sqrt (div_nonneg (by positivity) D.hc₀.le)
    have hterm2 : |⟪∇ D.ρ (D.chartMap x₀ y) - ∇ D.ρ x₀, D.chartInvSqrt x₀ v⟫_ℝ| ≤
        (2 * M / D.c₀) * (-D.ρ x₀) * ‖v‖ := by
      have h1 := abs_real_inner_le_norm (∇ D.ρ (D.chartMap x₀ y) - ∇ D.ρ x₀) (D.chartInvSqrt x₀ v)
      have h2 := D.norm_chartInvSqrt_apply_le hx₀ y
      have h3 := D.norm_chartInvSqrt_apply_le hx₀ v
      calc |⟪∇ D.ρ (D.chartMap x₀ y) - ∇ D.ρ x₀, D.chartInvSqrt x₀ v⟫_ℝ|
          ≤ ‖∇ D.ρ (D.chartMap x₀ y) - ∇ D.ρ x₀‖ * ‖D.chartInvSqrt x₀ v‖ := h1
        _ ≤ (M * (Real.sqrt (2 * (-D.ρ x₀) / D.c₀) * ‖y‖)) *
              (Real.sqrt (2 * (-D.ρ x₀) / D.c₀) * ‖v‖) := by
            refine mul_le_mul (hgrad_diff.trans (mul_le_mul_of_nonneg_left h2 hM_pos.le)) h3
              (norm_nonneg _) (by positivity)
        _ = M * (Real.sqrt (2 * (-D.ρ x₀) / D.c₀) ^ 2) * ‖y‖ * ‖v‖ := by ring
        _ = (2 * M / D.c₀) * (-D.ρ x₀) * ‖y‖ * ‖v‖ := by rw [hS_sq]; ring
        _ ≤ (2 * M / D.c₀) * (-D.ρ x₀) * 1 * ‖v‖ := by
            have hy1 : ‖y‖ ≤ 1 := hy'.trans hr₁_half
            have hc : 0 ≤ (2 * M / D.c₀) * (-D.ρ x₀) := by have := D.hc₀; positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy1 hc) (norm_nonneg v)
        _ = (2 * M / D.c₀) * (-D.ρ x₀) * ‖v‖ := by ring
    have htri : |⟪∇ D.ρ x₀, D.chartInvSqrt x₀ v⟫_ℝ +
        ⟪∇ D.ρ (D.chartMap x₀ y) - ∇ D.ρ x₀, D.chartInvSqrt x₀ v⟫_ℝ| ≤
        (2 + 2 * M / D.c₀) * (-D.ρ x₀) * ‖v‖ := by
      calc _ ≤ |⟪∇ D.ρ x₀, D.chartInvSqrt x₀ v⟫_ℝ| +
              |⟪∇ D.ρ (D.chartMap x₀ y) - ∇ D.ρ x₀, D.chartInvSqrt x₀ v⟫_ℝ| := abs_add_le _ _
        _ ≤ 2 * (-D.ρ x₀) * ‖v‖ + (2 * M / D.c₀) * (-D.ρ x₀) * ‖v‖ := add_le_add hterm1 hterm2
        _ = (2 + 2 * M / D.c₀) * (-D.ρ x₀) * ‖v‖ := by ring
    calc (-D.ρ x₀)⁻¹ * |⟪∇ D.ρ x₀, D.chartInvSqrt x₀ v⟫_ℝ +
            ⟪∇ D.ρ (D.chartMap x₀ y) - ∇ D.ρ x₀, D.chartInvSqrt x₀ v⟫_ℝ|
        ≤ (-D.ρ x₀)⁻¹ * ((2 + 2 * M / D.c₀) * (-D.ρ x₀) * ‖v‖) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hpos₀.le)
      _ = L₁ * ‖v‖ := by dsimp only [L₁]; field_simp [hpos₀.ne', hρne, D.hc₀.ne']
  have hrho_equiv₁ : ∀ x₀ ∈ D.domain, ∀ y ∈ closedBall (0 : E) (2 * r₁),
      (1 / 2 : ℝ) ≤ D.chartScaledRho x₀ y ∧ D.chartScaledRho x₀ y ≤ 2 := by
    intro x₀ hx₀ y hy
    have hmv := (convex_closedBall (0 : E) (2 * r₁)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ ((D.contDiff_chartScaledRho x₀).differentiable (by simp) z))
      (hd1_rho x₀ hx₀) (mem_closedBall_self (by positivity)) hy
    rw [D.chartScaledRho_zero hx₀, sub_zero, Real.norm_eq_abs] at hmv
    have hy' : ‖y‖ ≤ 2 * r₁ := by simpa [mem_closedBall, dist_zero_right] using hy
    have hhalf : |D.chartScaledRho x₀ y - 1| ≤ 1 / 2 :=
      hmv.trans ((mul_le_mul_of_nonneg_left hy' hL₁_pos.le).trans (by linarith [hr₁_L]))
    rw [abs_le] at hhalf
    constructor <;> linarith
  have hmaps₁ : ∀ x₀ ∈ D.domain, MapsTo (D.chartMap x₀) (closedBall 0 (2 * r₁)) D.domain := by
    intro x₀ hx₀ y hy
    have h1 := (hrho_equiv₁ x₀ hx₀ y hy).1
    have hpos₀ : 0 < -D.ρ x₀ := neg_pos.mpr hx₀
    change D.ρ (D.chartMap x₀ y) < 0
    have hmul := mul_le_mul_of_nonneg_left h1 hpos₀.le
    rw [D.chartScaledRho_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos₀.ne', one_mul] at hmul
    linarith
  -- Step 3: Uniform bounds on `D^k(chartScaledRho x₀)` (`k = 2, 3, 4`) on `closedBall 0 (2 r₁)`.
  let C_hi : ℝ := max (2 * M / D.c₀) (max ((2 * M / D.c₀) * S_bnd) ((2 * M / D.c₀) * S_bnd ^ 2))
  have hC_hi_pos : 0 < C_hi := by
    have := D.hc₀
    exact lt_of_lt_of_le (by positivity : 0 < 2 * M / D.c₀) (le_max_left _ _)
  have hdk_rho : ∀ (k : ℕ), 2 ≤ k → k ≤ 4 →
      ∀ x₀ ∈ D.domain, ∀ y ∈ closedBall (0 : E) (2 * r₁),
        ‖iteratedFDeriv ℝ k (D.chartScaledRho x₀) y‖ ≤ C_hi := by
    intro k hk2 hk4 x₀ hx₀ y hy
    have hpos₀ : 0 < -D.ρ x₀ := neg_pos.mpr hx₀
    have hK : D.chartMap x₀ y ∈ K := hmapsK x₀ hx₀ y hy
    have hpull : ‖iteratedFDeriv ℝ k (D.chartScaledRho x₀) y‖ ≤
        (-D.ρ x₀)⁻¹ * (‖iteratedFDeriv ℝ k D.ρ (D.chartMap x₀ y)‖ * ‖D.chartInvSqrt x₀‖ ^ k) := by
      have heq : D.chartScaledRho x₀ =
          (-((-D.ρ x₀)⁻¹)) • (fun z ↦ D.ρ (x₀ + D.chartInvSqrt x₀ z)) := by
        ext z; simp [D.chartScaledRho_eq_mul, D.chartMap_eq_add]
      have hcd : ContDiffAt ℝ k (fun z ↦ D.ρ (x₀ + D.chartInvSqrt x₀ z)) y :=
        ((D.smooth.comp (D.contDiff_chartMap x₀)).contDiffAt).of_le (by simp)
      rw [heq, iteratedFDeriv_const_smul_apply hcd, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos (inv_pos.mpr hpos₀)]
      exact mul_le_mul_of_nonneg_left
        (norm_iteratedFDeriv_comp_affine_le D.smooth x₀ (D.chartInvSqrt x₀) k y)
        (inv_nonneg.mpr hpos₀.le)
    have hS2 : ‖D.chartInvSqrt x₀‖ ^ 2 ≤ 2 * (-D.ρ x₀) / D.c₀ := by
      have h1 := D.norm_chartInvSqrt_le hx₀
      have hsq : Real.sqrt (2 * (-D.ρ x₀) / D.c₀) ^ 2 = 2 * (-D.ρ x₀) / D.c₀ :=
        Real.sq_sqrt (div_nonneg (by positivity) D.hc₀.le)
      nlinarith [norm_nonneg (D.chartInvSqrt x₀), Real.sqrt_nonneg (2 * (-D.ρ x₀) / D.c₀)]
    have hS1 : ‖D.chartInvSqrt x₀‖ ≤ S_bnd :=
      (D.norm_chartInvSqrt_le hx₀).trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (D.neg_rho_le_maxNegRho (subset_closure hx₀)) (by norm_num))
        D.hc₀.le))
    have hMk : ‖iteratedFDeriv ℝ k D.ρ (D.chartMap x₀ y)‖ ≤ M := by
      interval_cases k
      · exact hM2 _ hK
      · exact hM3 _ hK
      · exact hM4 _ hK
    have hpow : ‖D.chartInvSqrt x₀‖ ^ k ≤ (2 * (-D.ρ x₀) / D.c₀) * S_bnd ^ (k - 2) := by
      have hk_eq : k = 2 + (k - 2) := (Nat.add_sub_of_le hk2).symm
      conv_lhs => rw [hk_eq, pow_add]
      exact mul_le_mul hS2 (pow_le_pow_left₀ (norm_nonneg _) hS1 _) (pow_nonneg (norm_nonneg _) _)
        (div_nonneg (by positivity) D.hc₀.le)
    have hfin : (-D.ρ x₀)⁻¹ * (M * ((2 * (-D.ρ x₀) / D.c₀) * S_bnd ^ (k - 2))) =
        (2 * M / D.c₀) * S_bnd ^ (k - 2) := by
      have hρne : D.ρ x₀ ≠ 0 := hx₀.ne
      field_simp [hpos₀.ne', hρne, D.hc₀.ne']
    have hbound : ‖iteratedFDeriv ℝ k (D.chartScaledRho x₀) y‖ ≤
        (2 * M / D.c₀) * S_bnd ^ (k - 2) := by
      calc ‖iteratedFDeriv ℝ k (D.chartScaledRho x₀) y‖
          ≤ (-D.ρ x₀)⁻¹ * (‖iteratedFDeriv ℝ k D.ρ (D.chartMap x₀ y)‖ * ‖D.chartInvSqrt x₀‖ ^ k) :=
            hpull
        _ ≤ (-D.ρ x₀)⁻¹ * (M * ((2 * (-D.ρ x₀) / D.c₀) * S_bnd ^ (k - 2))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hMk hpow (pow_nonneg (norm_nonneg _) _)
              hM_pos.le) (inv_nonneg.mpr hpos₀.le)
        _ = (2 * M / D.c₀) * S_bnd ^ (k - 2) := hfin
    refine hbound.trans ?_
    interval_cases k
    · simp only [Nat.sub_self, pow_zero, mul_one]; exact le_max_left _ _
    · simp only [show 3 - 2 = 1 by rfl, pow_one]; exact (le_max_left _ _).trans (le_max_right _ _)
    · simp only [show 4 - 2 = 2 by rfl]; exact (le_max_right _ _).trans (le_max_right _ _)
  -- Step 4: Smooth algebraic map `P(a, b, B) = -(2a)⁻¹ B + (4a²)⁻¹ (b ⊗ b)` on `{a > 0}`.
  let Jet := ℝ × E × (E →L[ℝ] E)
  let P : Jet → (E →L[ℝ] E) := fun q ↦
    -(2 * q.1)⁻¹ • q.2.2 + (4 * q.1 ^ 2)⁻¹ • (InnerProductSpace.toDual ℝ E q.2.1).smulRight q.2.1
  let U_jet : Set Jet := {q | 0 < q.1}
  have hU_jet_open : IsOpen U_jet := isOpen_lt continuous_const continuous_fst
  have hP_smooth : ContDiffOn ℝ ∞ P U_jet := by
    intro q hq
    have hq1 : q.1 ≠ 0 := ne_of_gt hq
    have h2 : ContDiffAt ℝ ∞ (fun p : Jet ↦ -(2 * p.1)⁻¹) q :=
      ((contDiffAt_const.mul contDiffAt_fst).inv (by positivity : 2 * q.1 ≠ 0)).neg
    have h4 : ContDiffAt ℝ ∞ (fun p : Jet ↦ (4 * p.1 ^ 2)⁻¹) q :=
      (contDiffAt_const.mul (contDiffAt_fst.pow 2)).inv (by positivity : 4 * q.1 ^ 2 ≠ 0)
    have hb : ContDiffAt ℝ ∞ (fun p : Jet ↦ p.2.1) q := contDiffAt_fst.comp q contDiffAt_snd
    have hB : ContDiffAt ℝ ∞ (fun p : Jet ↦ p.2.2) q := contDiffAt_snd.comp q contDiffAt_snd
    have hrank1 : ContDiffAt ℝ ∞
        (fun p : Jet ↦ (InnerProductSpace.toDual ℝ E p.2.1).smulRight p.2.1) q :=
      ((ContinuousLinearMap.smulRightL ℝ E E).contDiff.contDiffAt.comp q
        ((InnerProductSpace.toDual ℝ E).contDiff.contDiffAt.comp q hb)).clm_apply hb
    exact ((h2.smul hB).add (h4.smul hrank1)).contDiffWithinAt
  let B_jet : ℝ := max L₁ C_hi
  have hB_jet_pos : 0 < B_jet := lt_of_lt_of_le hL₁_pos (le_max_left _ _)
  let K_jet : Set Jet :=
    Icc (1 / 2 : ℝ) 2 ×ˢ (closedBall (0 : E) B_jet ×ˢ closedBall (0 : E →L[ℝ] E) B_jet)
  have hK_jet_cpt : IsCompact K_jet :=
    isCompact_Icc.prod ((isCompact_closedBall 0 B_jet).prod (isCompact_closedBall 0 B_jet))
  have hK_jet_sub : K_jet ⊆ U_jet := fun q hq ↦ lt_of_lt_of_le (by norm_num) hq.1.1
  have hP_cont : ∀ i : ℕ, ContinuousOn (iteratedFDeriv ℝ i P) K_jet := fun i ↦ by
    have h1 := hP_smooth.continuousOn_iteratedFDerivWithin (m := i) (by simp)
      hU_jet_open.uniqueDiffOn
    refine (h1.mono hK_jet_sub).congr fun q hq ↦ ?_
    exact (iteratedFDerivWithin_of_isOpen i hU_jet_open (hK_jet_sub hq)).symm
  obtain ⟨MP0, hMP0⟩ := hK_jet_cpt.exists_bound_of_continuousOn (hP_cont 0)
  obtain ⟨MP1, hMP1⟩ := hK_jet_cpt.exists_bound_of_continuousOn (hP_cont 1)
  obtain ⟨MP2, hMP2⟩ := hK_jet_cpt.exists_bound_of_continuousOn (hP_cont 2)
  let MP : ℝ := max (max (max MP0 MP1) MP2) 1
  have hMP_pos : 0 < MP := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMP_bnd : ∀ i ≤ 2, ∀ q ∈ K_jet, ‖iteratedFDeriv ℝ i P q‖ ≤ MP := fun i hi q hq ↦ by
    interval_cases i
    · exact (hMP0 q hq).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    · exact (hMP1 q hq).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    · exact (hMP2 q hq).trans ((le_max_right _ _).trans (le_max_left _ _))
  let DJ : ℝ := max B_jet 1
  have hDJ_pos : 0 < DJ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hG_C2 : ∀ x₀ ∈ D.domain, ∀ y ∈ closedBall (0 : E) (2 * r₁),
      ‖D.pulledBackMetric x₀ y‖ ≤ MP ∧
      ‖fderiv ℝ (D.pulledBackMetric x₀) y‖ ≤ MP * DJ ∧
      ‖iteratedFDeriv ℝ 2 (D.pulledBackMetric x₀) y‖ ≤ 2 * MP * DJ ^ 2 := by
    intro x₀ hx₀ y hy
    let J : E → Jet := fun z ↦
      (D.chartScaledRho x₀ z, ∇ (D.chartScaledRho x₀) z, fderiv ℝ (∇ (D.chartScaledRho x₀)) z)
    have h0_s : ContDiff ℝ ∞ (D.chartScaledRho x₀) := D.contDiff_chartScaledRho x₀
    have h1_s : ContDiff ℝ ∞ (∇ (D.chartScaledRho x₀)) :=
      (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (h0_s.fderiv_right (m := ∞) (by simp))
    have h2_s : ContDiff ℝ ∞ (fderiv ℝ (∇ (D.chartScaledRho x₀))) :=
      h1_s.fderiv_right (m := ∞) (by simp)
    have hJ_smooth : ContDiff ℝ ∞ J := h0_s.prodMk (h1_s.prodMk h2_s)
    have hJ_mem : J y ∈ K_jet := by
      refine ⟨hrho_equiv₁ x₀ hx₀ y hy, ?_, ?_⟩
      · rw [mem_closedBall, dist_zero_right, norm_gradient_eq_norm_fderiv]
        exact (hd1_rho x₀ hx₀ y hy).trans (le_max_left _ _)
      · rw [mem_closedBall, dist_zero_right,
          norm_fderiv_gradient_eq_norm_iteratedFDeriv_two y]
        exact (hdk_rho 2 le_rfl (by norm_num) x₀ hx₀ y hy).trans (le_max_right _ _)
    have heq_nhds : D.pulledBackMetric x₀ =ᶠ[𝓝 y] P ∘ J := by
      have hopen : IsOpen (D.chartMap x₀ ⁻¹' D.domain) :=
        D.isOpen_domain.preimage (D.contDiff_chartMap x₀).continuous
      filter_upwards [hopen.mem_nhds (hmaps₁ x₀ hx₀ hy)] with z hz
      exact D.pulledBackMetric_eq_chartScaledRho hx₀ hz
    have hnorm_grad_d : ∀ m : ℕ, ‖iteratedFDeriv ℝ m (∇ (D.chartScaledRho x₀)) y‖ =
        ‖iteratedFDeriv ℝ (m + 1) (D.chartScaledRho x₀) y‖ := fun m ↦ by
      have heq : ∇ (D.chartScaledRho x₀) =
          (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ (D.chartScaledRho x₀) := rfl
      rw [heq, (InnerProductSpace.toDual ℝ E).symm.norm_iteratedFDeriv_comp_left,
        norm_iteratedFDeriv_fderiv]
    have hnorm_hess_d : ∀ m : ℕ, ‖iteratedFDeriv ℝ m (fderiv ℝ (∇ (D.chartScaledRho x₀))) y‖ =
        ‖iteratedFDeriv ℝ (m + 2) (D.chartScaledRho x₀) y‖ := fun m ↦ by
      rw [norm_iteratedFDeriv_fderiv, hnorm_grad_d (m + 1)]
    have hJ_deriv : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i J y‖ ≤ DJ ^ i := by
      intro i hi1 hi2
      have hprod : ‖iteratedFDeriv ℝ i J y‖ ≤ max (‖iteratedFDeriv ℝ i (D.chartScaledRho x₀) y‖)
          (max ‖iteratedFDeriv ℝ i (∇ (D.chartScaledRho x₀)) y‖
            ‖iteratedFDeriv ℝ i (fderiv ℝ (∇ (D.chartScaledRho x₀))) y‖) := by
        have hp1 := iteratedFDeriv_prodMk (n := ∞) (i := i) (x := y)
          h0_s.contDiffAt (h1_s.prodMk h2_s).contDiffAt (by simp)
        have hp2 := iteratedFDeriv_prodMk (n := ∞) (i := i) (x := y)
          h1_s.contDiffAt h2_s.contDiffAt (by simp)
        refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
        have hJm : iteratedFDeriv ℝ i J y m =
            (iteratedFDeriv ℝ i (D.chartScaledRho x₀) y m,
              (iteratedFDeriv ℝ i (∇ (D.chartScaledRho x₀)) y m,
                iteratedFDeriv ℝ i (fderiv ℝ (∇ (D.chartScaledRho x₀))) y m)) := by
          change iteratedFDeriv ℝ i (fun z ↦ (D.chartScaledRho x₀ z,
            (∇ (D.chartScaledRho x₀) z, fderiv ℝ (∇ (D.chartScaledRho x₀)) z))) y m = _
          rw [hp1]
          simp only [ContinuousMultilinearMap.prod_apply, hp2]
        rw [hJm, Prod.norm_def, Prod.norm_def]
        refine max_le ?_ (max_le ?_ ?_)
        · exact (ContinuousMultilinearMap.le_opNorm _ m).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
        · exact (ContinuousMultilinearMap.le_opNorm _ m).trans
            (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
        · exact (ContinuousMultilinearMap.le_opNorm _ m).trans
            (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
      have hDJ_pow : B_jet ≤ DJ ^ i := by
        calc B_jet ≤ DJ := le_max_left _ _
          _ = DJ ^ 1 := (pow_one DJ).symm
          _ ≤ DJ ^ i := pow_le_pow_right₀ (le_max_right _ _) hi1
      refine hprod.trans (max_le ?_ (max_le ?_ ?_))
      · interval_cases i
        · rw [norm_iteratedFDeriv_one]
          exact ((hd1_rho x₀ hx₀ y hy).trans (le_max_left _ _)).trans hDJ_pow
        · exact ((hdk_rho 2 le_rfl (by norm_num) x₀ hx₀ y hy).trans
            (le_max_right _ _)).trans hDJ_pow
      · rw [hnorm_grad_d]
        interval_cases i
        · exact ((hdk_rho 2 le_rfl (by norm_num) x₀ hx₀ y hy).trans
            (le_max_right _ _)).trans hDJ_pow
        · exact ((hdk_rho 3 (by norm_num) (by norm_num) x₀ hx₀ y hy).trans
            (le_max_right _ _)).trans hDJ_pow
      · rw [hnorm_hess_d]
        interval_cases i
        · exact ((hdk_rho 3 (by norm_num) (by norm_num) x₀ hx₀ y hy).trans
            (le_max_right _ _)).trans hDJ_pow
        · exact ((hdk_rho 4 (by norm_num) le_rfl x₀ hx₀ y hy).trans
            (le_max_right _ _)).trans hDJ_pow
    have hV_open : IsOpen (J ⁻¹' U_jet) := hU_jet_open.preimage hJ_smooth.continuous
    have hyV : y ∈ J ⁻¹' U_jet := hK_jet_sub hJ_mem
    have hcomp_bnd : ∀ i : ℕ, i ≤ 2 →
        ‖iteratedFDeriv ℝ i (P ∘ J) y‖ ≤ (i.factorial : ℝ) * MP * DJ ^ i := fun i hi ↦ by
      have h1 := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := i) (N := ∞)
        hP_smooth hJ_smooth.contDiffOn (by simp) hU_jet_open.uniqueDiffOn hV_open.uniqueDiffOn
        (mapsTo_preimage J U_jet) hyV (C := MP) (D := DJ)
        (fun j hj ↦ by
          rw [iteratedFDerivWithin_of_isOpen j hU_jet_open (hK_jet_sub hJ_mem)]
          exact hMP_bnd j (hj.trans hi) (J y) hJ_mem)
        (fun j hj1 hji ↦ by
          rw [iteratedFDerivWithin_of_isOpen j hV_open hyV]
          exact hJ_deriv j hj1 (hji.trans hi))
      rwa [iteratedFDerivWithin_of_isOpen i hV_open hyV] at h1
    refine ⟨?_, ?_, ?_⟩
    · rw [heq_nhds.eq_of_nhds, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
      simpa using hcomp_bnd 0 (by norm_num)
    · rw [heq_nhds.fderiv_eq, ← norm_iteratedFDeriv_one (𝕜 := ℝ)]
      simpa using hcomp_bnd 1 (by norm_num)
    · rw [(heq_nhds.iteratedFDeriv ℝ 2).eq_of_nhds]
      simpa [Nat.factorial] using hcomp_bnd 2 le_rfl
  -- Step 5: Shrink `r₀ ≤ r₁` so `‖G_{x₀}(y) - id‖ ≤ 1 / 2` on `closedBall 0 (2 r₀)`.
  let L_G : ℝ := MP * DJ
  have hL_G_pos : 0 < L_G := mul_pos hMP_pos hDJ_pos
  let r₀_val : ℝ := min r₁ (1 / (4 * L_G))
  have hr₀_pos : 0 < r₀_val := by positivity
  have hr₀_le : r₀_val ≤ r₁ := min_le_left _ _
  have hr₀_sub : closedBall (0 : E) (2 * r₀_val) ⊆ closedBall (0 : E) (2 * r₁) :=
    closedBall_subset_closedBall (by linarith)
  let r₀ : D.ChartRadius :=
    ⟨r₀_val, hr₀_pos, fun x₀ hx₀ ↦ (hmaps₁ x₀ hx₀).mono_left hr₀_sub⟩
  refine ⟨r₀, ?_, ?_, ?_⟩
  · intro x₀ hx₀ y hy
    have h1 := hrho_equiv₁ x₀ hx₀ y (hr₀_sub hy)
    have hpos₀ : 0 < -D.ρ x₀ := neg_pos.mpr hx₀
    constructor
    · have := mul_le_mul_of_nonneg_left h1.1 hpos₀.le
      rw [D.chartScaledRho_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos₀.ne', one_mul] at this
      linarith
    · have := mul_le_mul_of_nonneg_left h1.2 hpos₀.le
      rw [D.chartScaledRho_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos₀.ne', one_mul] at this
      linarith
  · intro x₀ hx₀ y hy v
    have hdiff_G : ∀ z ∈ closedBall (0 : E) (2 * r₀_val),
        DifferentiableAt ℝ (D.pulledBackMetric x₀) z := fun z hz ↦ by
      have hopen : IsOpen (D.chartMap x₀ ⁻¹' D.domain) :=
        D.isOpen_domain.preimage (D.contDiff_chartMap x₀).continuous
      have hmem : z ∈ D.chartMap x₀ ⁻¹' D.domain := hmaps₁ x₀ hx₀ (hr₀_sub hz)
      have heq : D.pulledBackMetric x₀ =ᶠ[𝓝 z] P ∘ fun w ↦
          (D.chartScaledRho x₀ w, ∇ (D.chartScaledRho x₀) w,
            fderiv ℝ (∇ (D.chartScaledRho x₀)) w) := by
        filter_upwards [hopen.mem_nhds hmem] with w hw
        exact D.pulledBackMetric_eq_chartScaledRho hx₀ hw
      have hJ_s : ContDiffAt ℝ ∞ (fun w ↦ (D.chartScaledRho x₀ w, ∇ (D.chartScaledRho x₀) w,
          fderiv ℝ (∇ (D.chartScaledRho x₀)) w)) z := by
        have h0 := D.contDiff_chartScaledRho x₀
        have h1 := (InnerProductSpace.toDual ℝ E).symm.contDiff.comp
          (h0.fderiv_right (m := ∞) (by simp))
        exact (h0.prodMk (h1.prodMk (h1.fderiv_right (m := ∞) (by simp)))).contDiffAt
      have hPz : ContDiffAt ℝ ∞ P (D.chartScaledRho x₀ z, ∇ (D.chartScaledRho x₀) z,
          fderiv ℝ (∇ (D.chartScaledRho x₀)) z) :=
        hP_smooth.contDiffAt (hU_jet_open.mem_nhds (by
          change 0 < D.chartScaledRho x₀ z
          linarith [(hrho_equiv₁ x₀ hx₀ z (hr₀_sub hz)).1]))
      exact ((hPz.comp z hJ_s).differentiableAt (by simp)).congr_of_eventuallyEq heq
    have hmv := (convex_closedBall (0 : E) (2 * r₀_val)).norm_image_sub_le_of_norm_fderiv_le
      hdiff_G (fun z hz ↦ (hG_C2 x₀ hx₀ z (hr₀_sub hz)).2.1)
      (mem_closedBall_self (by positivity)) hy
    rw [D.pulledBackMetric_zero hx₀, sub_zero] at hmv
    have hy' : ‖y‖ ≤ 2 * r₀_val := by simpa [mem_closedBall, dist_zero_right] using hy
    have h2rL : 2 * r₀_val * L_G ≤ 1 / 2 := by
      have h1 : r₀_val ≤ 1 / (4 * L_G) := min_le_right _ _
      have h2 : r₀_val * (4 * L_G) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
      linarith
    have hnorm_diff : ‖D.pulledBackMetric x₀ y - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 :=
      hmv.trans ((mul_le_mul_of_nonneg_left hy' hL_G_pos.le).trans (by linarith))
    have hinner_diff : |⟪D.pulledBackMetric x₀ y v, v⟫_ℝ - ‖v‖ ^ 2| ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
      have hsub : ⟪D.pulledBackMetric x₀ y v, v⟫_ℝ - ‖v‖ ^ 2 =
          ⟪(D.pulledBackMetric x₀ y - ContinuousLinearMap.id ℝ E) v, v⟫_ℝ := by
        rw [sub_apply, ContinuousLinearMap.id_apply, inner_sub_left, real_inner_self_eq_norm_sq]
      rw [hsub]
      calc |⟪(D.pulledBackMetric x₀ y - ContinuousLinearMap.id ℝ E) v, v⟫_ℝ|
          ≤ ‖(D.pulledBackMetric x₀ y - ContinuousLinearMap.id ℝ E) v‖ * ‖v‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (‖D.pulledBackMetric x₀ y - ContinuousLinearMap.id ℝ E‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
        _ = ‖D.pulledBackMetric x₀ y - ContinuousLinearMap.id ℝ E‖ * ‖v‖ ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hnorm_diff (sq_nonneg _)
    rw [abs_le] at hinner_diff
    constructor <;> linarith
  · refine ⟨max MP (max L_G (2 * MP * DJ ^ 2)), fun x₀ hx₀ y hy ↦ ?_⟩
    obtain ⟨h0, h1, h2⟩ := hG_C2 x₀ hx₀ y (hr₀_sub hy)
    exact ⟨h0.trans (le_max_left _ _), h1.trans ((le_max_left _ _).trans (le_max_right _ _)),
      h2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-! ### Transition Map Bounds and Omori–Yau Barrier -/

lemma norm_ringInverse_chartInvSqrt_comp_sq {x₀ y : E} (hx₀ : x₀ ∈ D.domain)
    (hy : D.chartMap x₀ y ∈ D.domain) (v : E) :
    ‖Ring.inverse (D.chartInvSqrt (D.chartMap x₀ y)) (D.chartInvSqrt x₀ v)‖ ^ 2 =
      ⟪D.pulledBackMetric x₀ y v, v⟫_ℝ := by
  set x₁ := D.chartMap x₀ y
  have hS₁ := D.isSymmetric_blaschkeMetric hy
  have hP₁ := D.posDef_blaschkeMetric hy
  have hSU₁ : IsUnit (D.chartInvSqrt x₁) :=
    isUnit_of_forall_inner_pos (posDef_posDefInvSqrt hS₁ hP₁)
  have hSymInv : (Ring.inverse (D.chartInvSqrt x₁)).toLinearMap.IsSymmetric :=
    isSymmetric_ringInverse (isSymmetric_posDefInvSqrt hS₁ hP₁) hSU₁
  have hsq : Ring.inverse (D.chartInvSqrt x₁) ∘L Ring.inverse (D.chartInvSqrt x₁) =
      D.blaschkeMetric x₁ := by
    have hcomp : D.chartInvSqrt x₁ ∘L D.blaschkeMetric x₁ ∘L D.chartInvSqrt x₁ =
        ContinuousLinearMap.id ℝ E :=
      posDefInvSqrt_comp_self_comp_posDefInvSqrt hS₁ hP₁
    have h1 : Ring.inverse (D.chartInvSqrt x₁) ∘L (D.chartInvSqrt x₁ ∘L D.blaschkeMetric x₁ ∘L
        D.chartInvSqrt x₁) ∘L Ring.inverse (D.chartInvSqrt x₁) =
        Ring.inverse (D.chartInvSqrt x₁) ∘L ContinuousLinearMap.id ℝ E ∘L
          Ring.inverse (D.chartInvSqrt x₁) := by
      rw [hcomp]
    have hL : Ring.inverse (D.chartInvSqrt x₁) ∘L D.chartInvSqrt x₁ =
        ContinuousLinearMap.id ℝ E := Ring.inverse_mul_cancel _ hSU₁
    have hR : D.chartInvSqrt x₁ ∘L Ring.inverse (D.chartInvSqrt x₁) =
        ContinuousLinearMap.id ℝ E := Ring.mul_inverse_cancel _ hSU₁
    simp only [ContinuousLinearMap.id_comp] at h1
    calc Ring.inverse (D.chartInvSqrt x₁) ∘L Ring.inverse (D.chartInvSqrt x₁)
        = (Ring.inverse (D.chartInvSqrt x₁) ∘L D.chartInvSqrt x₁) ∘L D.blaschkeMetric x₁ ∘L
            (D.chartInvSqrt x₁ ∘L Ring.inverse (D.chartInvSqrt x₁)) := by
          simpa [ContinuousLinearMap.comp_assoc] using h1.symm
      _ = D.blaschkeMetric x₁ := by
          rw [hL, hR, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  rw [← real_inner_self_eq_norm_sq]
  have hs1 := hSymInv (D.chartInvSqrt x₀ v) (Ring.inverse (D.chartInvSqrt x₁) (D.chartInvSqrt x₀ v))
  change ⟪Ring.inverse (D.chartInvSqrt x₁) (D.chartInvSqrt x₀ v),
      Ring.inverse (D.chartInvSqrt x₁) (D.chartInvSqrt x₀ v)⟫_ℝ =
    ⟪D.chartInvSqrt x₀ v,
      (Ring.inverse (D.chartInvSqrt x₁) ∘L Ring.inverse (D.chartInvSqrt x₁))
        (D.chartInvSqrt x₀ v)⟫_ℝ at hs1
  rw [hs1, hsq, real_inner_comm]
  have hs0 := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
    (D.posDef_blaschkeMetric hx₀) (D.blaschkeMetric x₁ (D.chartInvSqrt x₀ v)) v
  change ⟪D.chartInvSqrt x₀ (D.blaschkeMetric x₁ (D.chartInvSqrt x₀ v)), v⟫_ℝ =
    ⟪D.blaschkeMetric x₁ (D.chartInvSqrt x₀ v), D.chartInvSqrt x₀ v⟫_ℝ at hs0
  rw [← hs0]
  rfl

lemma norm_ringInverse_chartInvSqrt_comp_le {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) {x₀ y : E} (hx₀ : x₀ ∈ D.domain)
    (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) (v : E) :
    ‖Ring.inverse (D.chartInvSqrt (D.chartMap x₀ y)) (D.chartInvSqrt x₀ v)‖ ≤
      Real.sqrt 2 * ‖v‖ := by
  have hsq : ‖Ring.inverse (D.chartInvSqrt (D.chartMap x₀ y)) (D.chartInvSqrt x₀ v)‖ ^ 2 ≤
      (Real.sqrt 2 * ‖v‖) ^ 2 := by
    rw [D.norm_ringInverse_chartInvSqrt_comp_sq hx₀ (r₀.mapsTo x₀ hx₀ hy) v,
      mul_pow, Real.sq_sqrt (by norm_num)]
    exact (hr₀.elliptic x₀ hx₀ y hy v).2
  have hr : 0 ≤ Real.sqrt 2 * ‖v‖ := by positivity
  nlinarith [sq_nonneg (‖Ring.inverse (D.chartInvSqrt (D.chartMap x₀ y)) (D.chartInvSqrt x₀ v)‖ -
    Real.sqrt 2 * ‖v‖), norm_nonneg (Ring.inverse (D.chartInvSqrt (D.chartMap x₀ y))
    (D.chartInvSqrt x₀ v))]

/-- Positive Omori–Yau exhaustion barrier `φ(x) = log(maxNegRho + 1) - log(-ρ(x))` on `Ω`. -/
def barrier (x : E) : ℝ :=
  Real.log (D.maxNegRho + 1) - Real.log (-D.ρ x)

lemma barrier_pos {x : E} (hx : x ∈ D.domain) : 0 < D.barrier x := by
  have hpos : 0 < -D.ρ x := neg_pos.mpr hx
  have hlt : -D.ρ x < D.maxNegRho + 1 :=
    lt_of_le_of_lt (D.neg_rho_le_maxNegRho (subset_closure hx)) (by linarith)
  exact sub_pos.mpr (Real.log_lt_log hpos hlt)

lemma contDiffOn_barrier : ContDiffOn ℝ ∞ D.barrier D.domain := fun x hx ↦ by
  have hne : -D.ρ x ≠ 0 := (neg_pos.mpr hx).ne'
  exact (contDiffAt_const.sub (D.smooth.contDiffAt.neg.log hne)).contDiffWithinAt

/-- Universal `C¹` and `C²` bounds for `D.barrier ∘ D.chartMap x₀` at the chart origin `0`. -/
lemma barrier_chart_bounds {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    ‖fderiv ℝ (D.barrier ∘ D.chartMap x₀) 0‖ ≤ 2 ∧
    ∀ v : E, 2 * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ (D.barrier ∘ D.chartMap x₀)) 0 v, v⟫_ℝ ∧
      ⟪fderiv ℝ (∇ (D.barrier ∘ D.chartMap x₀)) 0 v, v⟫_ℝ ≤ 4 * ‖v‖ ^ 2 := by
  have hpos₀ : 0 < -D.ρ x₀ := neg_pos.mpr hx₀
  have hρne : D.ρ x₀ ≠ 0 := hx₀.ne
  have hopen : IsOpen (D.chartMap x₀ ⁻¹' D.domain) :=
    D.isOpen_domain.preimage (D.contDiff_chartMap x₀).continuous
  have h0mem : (0 : E) ∈ D.chartMap x₀ ⁻¹' D.domain := by simpa using hx₀
  let C₀ : ℝ := Real.log ((D.maxNegRho + 1) / (-D.ρ x₀))
  have heq : (D.barrier ∘ D.chartMap x₀) =ᶠ[𝓝 (0 : E)]
      fun y ↦ C₀ - Real.log (D.chartScaledRho x₀ y) := by
    filter_upwards [hopen.mem_nhds h0mem] with y hy
    have hposy : 0 < -D.ρ (D.chartMap x₀ y) := neg_pos.mpr hy
    have hM1 : 0 < D.maxNegRho + 1 := by linarith [D.maxNegRho_pos]
    simp only [Function.comp_apply, barrier, D.chartScaledRho_eq_mul, C₀]
    rw [Real.log_div hM1.ne' hpos₀.ne', Real.log_mul (inv_pos.mpr hpos₀).ne' hposy.ne',
      Real.log_inv]
    ring
  have hgrad_nhds : ∇ (D.barrier ∘ D.chartMap x₀) =ᶠ[𝓝 (0 : E)]
      fun y ↦ -((D.chartScaledRho x₀ y)⁻¹ • ∇ (D.chartScaledRho x₀) y) := by
    filter_upwards [hopen.mem_nhds h0mem, heq.eventuallyEq_nhds] with y hy heqy
    have hsy : 0 < D.chartScaledRho x₀ y :=
      mul_pos (inv_pos.mpr hpos₀) (neg_pos.mpr hy)
    have hd : HasFDerivAt (fun z ↦ C₀ - Real.log (D.chartScaledRho x₀ z))
        (-((D.chartScaledRho x₀ y)⁻¹ • fderiv ℝ (D.chartScaledRho x₀) y)) y := by
      have h1 := ((D.contDiff_chartScaledRho x₀).differentiable (by simp) y).hasFDerivAt.log hsy.ne'
      have h2 := (hasFDerivAt_const C₀ y).sub h1
      exact h2.congr_fderiv (by simp)
    rw [gradient, heqy.fderiv_eq, hd.fderiv, map_neg, map_smul]
    rfl
  have hd1_0 : ‖fderiv ℝ (D.chartScaledRho x₀) 0‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    rw [D.fderiv_chartScaledRho, chartMap_zero, neg_apply, smul_apply,
      ContinuousLinearMap.comp_apply, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos₀), Real.norm_eq_abs, ← inner_gradient_left]
    calc (-D.ρ x₀)⁻¹ * |⟪∇ D.ρ x₀, D.chartInvSqrt x₀ v⟫_ℝ|
        ≤ (-D.ρ x₀)⁻¹ * (2 * (-D.ρ x₀) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (D.abs_inner_gradient_rho_chartInvSqrt_le hx₀ v)
            (inv_nonneg.mpr hpos₀.le)
      _ = 2 * ‖v‖ := by field_simp [hpos₀.ne', hρne]
  have h1_eq : fderiv ℝ (D.barrier ∘ D.chartMap x₀) 0 = -fderiv ℝ (D.chartScaledRho x₀) 0 := by
    have hgrad0 : ∇ (D.barrier ∘ D.chartMap x₀) 0 = -∇ (D.chartScaledRho x₀) 0 := by
      simpa [D.chartScaledRho_zero hx₀] using hgrad_nhds.eq_of_nhds
    have := congrArg (InnerProductSpace.toDual ℝ E) hgrad0
    simpa [gradient, map_neg] using this
  have hhess_0 : ∀ v : E, fderiv ℝ (∇ (D.barrier ∘ D.chartMap x₀)) 0 v =
      ⟪∇ (D.chartScaledRho x₀) 0, v⟫_ℝ • ∇ (D.chartScaledRho x₀) 0 -
        fderiv ℝ (∇ (D.chartScaledRho x₀)) 0 v := fun v ↦ by
    have hsy : D.chartScaledRho x₀ 0 = 1 := D.chartScaledRho_zero hx₀
    have hinv : HasFDerivAt (fun y ↦ (D.chartScaledRho x₀ y)⁻¹)
        (-(fderiv ℝ (D.chartScaledRho x₀) 0)) 0 := by
      have h1 := ((D.contDiff_chartScaledRho x₀).differentiable (by simp) 0).hasFDerivAt
      have h2 := (hasDerivAt_inv (by rw [hsy]; norm_num)).comp_hasFDerivAt 0 h1
      refine h2.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [hsy]
    have hgr : HasFDerivAt (∇ (D.chartScaledRho x₀)) (fderiv ℝ (∇ (D.chartScaledRho x₀)) 0) 0 := by
      have hc : ContDiff ℝ ∞ (∇ (D.chartScaledRho x₀)) :=
        (InnerProductSpace.toDual ℝ E).symm.contDiff.comp
          ((D.contDiff_chartScaledRho x₀).fderiv_right (m := ∞) (by simp))
      exact (hc.differentiable (by simp) 0).hasFDerivAt
    have hsm : HasFDerivAt (fun y ↦ -((D.chartScaledRho x₀ y)⁻¹ • ∇ (D.chartScaledRho x₀) y))
        (-((D.chartScaledRho x₀ 0)⁻¹ • fderiv ℝ (∇ (D.chartScaledRho x₀)) 0 +
          (-(fderiv ℝ (D.chartScaledRho x₀) 0)).smulRight (∇ (D.chartScaledRho x₀) 0))) 0 :=
      (hinv.smul hgr).neg
    rw [hgrad_nhds.fderiv_eq, hsm.fderiv]
    simp only [hsy, inv_one, one_smul, neg_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      inner_gradient_left, neg_smul]
    abel
  refine ⟨by rw [h1_eq, norm_neg]; exact hd1_0, fun v ↦ ?_⟩
  have hmetric := D.pulledBackMetric_eq_chartScaledRho hx₀
    (by simpa using hx₀ : D.chartMap x₀ 0 ∈ D.domain)
  rw [D.pulledBackMetric_zero hx₀, D.chartScaledRho_zero hx₀] at hmetric
  have hmid : ‖v‖ ^ 2 = -(1 / 2 : ℝ) * ⟪fderiv ℝ (∇ (D.chartScaledRho x₀)) 0 v, v⟫_ℝ +
      (1 / 4 : ℝ) * ⟪∇ (D.chartScaledRho x₀) 0, v⟫_ℝ ^ 2 := by
    have h := congrArg (fun L : E →L[ℝ] E ↦ ⟪L v, v⟫_ℝ) hmetric
    simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real] at h
    linarith [show ⟪∇ (D.chartScaledRho x₀) 0, v⟫_ℝ * ⟪∇ (D.chartScaledRho x₀) 0, v⟫_ℝ =
      ⟪∇ (D.chartScaledRho x₀) 0, v⟫_ℝ ^ 2 by ring]
  have hval : ⟪fderiv ℝ (∇ (D.barrier ∘ D.chartMap x₀)) 0 v, v⟫_ℝ =
      2 * ‖v‖ ^ 2 + (1 / 2 : ℝ) * ⟪∇ (D.chartScaledRho x₀) 0, v⟫_ℝ ^ 2 := by
    rw [hhess_0 v, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    have : ⟪∇ (D.chartScaledRho x₀) 0, v⟫_ℝ * ⟪∇ (D.chartScaledRho x₀) 0, v⟫_ℝ =
        ⟪∇ (D.chartScaledRho x₀) 0, v⟫_ℝ ^ 2 := by ring
    linarith
  have hq : ⟪∇ (D.chartScaledRho x₀) 0, v⟫_ℝ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
    have habs : |⟪∇ (D.chartScaledRho x₀) 0, v⟫_ℝ| ≤ 2 * ‖v‖ := by
      rw [inner_gradient_left]
      exact (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right hd1_0 (norm_nonneg v))
    rw [← sq_abs]
    nlinarith [abs_nonneg ⟪∇ (D.chartScaledRho x₀) 0, v⟫_ℝ, norm_nonneg v]
  constructor <;> nlinarith [sq_nonneg ⟪∇ (D.chartScaledRho x₀) 0, v⟫_ℝ]

end SmoothStrictlyConvexDomain

end TauCeti
