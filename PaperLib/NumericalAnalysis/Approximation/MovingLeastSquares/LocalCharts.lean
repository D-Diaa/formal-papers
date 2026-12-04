module

public import PaperLib.NumericalAnalysis.Approximation.MovingLeastSquares.PolynomialNorming

import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Charted Moving Least Squares Unisolvency, Lebesgue Stability, and Smooth Convergence

This module establishes uniform moving least squares (MLS) discrete unisolvency, pointwise
Lebesgue constant bounds, local quasi-best approximation estimates, and global $O(h_X^{K+1})$
smooth error bounds for ansatz families represented locally via bi-Lipschitz Euclidean charts and
nonvanishing modulation weights under standard Lean axioms:

1. **Uniform local bi-Lipschitz MLS chart structure
   (`PaperLib.MovingLeastSquares.LocalMLSChart`)**:
   the chart bundle `LocalMLSChart`, reduced local pullback `reducedPullback`, minimum
   support-radius multiplier `minRadiusFactor`, admissible fill-distance thresholds `maxFillDist`
   and `diamFillThreshold`, uniform stability constant `mlsStabilityConst`, and smooth error
   factor `smoothErrorConst`.
2. **Charted radial MLS unisolvency, Lebesgue bounds, and $O(h_X^{K+1})$ error transfer
   (`PaperLib.MovingLeastSquares.LocalMLSChart`)**:
   discrete radial unisolvency `isMLSUnisolvent_radial`, sharp and stability-packaged Lebesgue
   bounds `one_add_mlsLebesgueConst_le_raw` and `one_add_mlsLebesgueConst_le`, elementwise and
   infimum local quasi-optimality bounds `norm_mlsEval_sub_le` and `norm_mlsEval_sub_le_sInf`,
   global $O(h_X^{K+1})$ convergence `norm_mlsEval_sub_le_pow_fillDist`, and automatic
   mesh-positivity/two-node error packages `mls_error_bounds_of_diam` and
   `exists_mls_error_bounds` on infinite spaces with positive diameter.
3. **Global Euclidean instantiation and small-radius failure benchmark
   (`PaperLib.MovingLeastSquares`)**:
   canonical global Euclidean chart `euclideanLocalMLSChart` on $\mathbb{R}^s$ and the negative
   unisolvency witness `not_isMLSUnisolvent_radial_small_radius_fin_one` on $\mathbb{R}^1$ when
   the support radius falls below node spacing.

## Main declarations

* `PaperLib.MovingLeastSquares.LocalMLSChart`,
  `PaperLib.MovingLeastSquares.LocalMLSChart.reducedPullback`,
  `PaperLib.MovingLeastSquares.LocalMLSChart.minRadiusFactor`,
  `PaperLib.MovingLeastSquares.LocalMLSChart.maxFillDist`,
  `PaperLib.MovingLeastSquares.LocalMLSChart.diamFillThreshold`,
  `PaperLib.MovingLeastSquares.LocalMLSChart.mlsStabilityConst`,
  `PaperLib.MovingLeastSquares.LocalMLSChart.smoothErrorConst`.
* `PaperLib.MovingLeastSquares.LocalMLSChart.isMLSUnisolvent_radial`,
  `PaperLib.MovingLeastSquares.LocalMLSChart.one_add_mlsLebesgueConst_le_raw`,
  `PaperLib.MovingLeastSquares.LocalMLSChart.one_add_mlsLebesgueConst_le`,
  `PaperLib.MovingLeastSquares.LocalMLSChart.norm_mlsEval_sub_le`,
  `PaperLib.MovingLeastSquares.LocalMLSChart.norm_mlsEval_sub_le_sInf`,
  `PaperLib.MovingLeastSquares.LocalMLSChart.norm_mlsEval_sub_le_pow_fillDist`,
  `PaperLib.MovingLeastSquares.LocalMLSChart.mls_error_bounds_of_diam`,
  `PaperLib.MovingLeastSquares.LocalMLSChart.exists_mls_error_bounds`.
* `PaperLib.MovingLeastSquares.euclideanLocalMLSChart`,
  `PaperLib.MovingLeastSquares.not_isMLSUnisolvent_radial_small_radius_fin_one`.

## References

* David Levin, *The approximation power of moving least-squares*, Math. Comp. **67** (1998),
  no. 224, 1517–1531, `doi:10.1090/s0025-5718-98-00974-0`.
* Holger Wendland, *Scattered Data Approximation*, Cambridge Monographs on Applied and
  Computational Mathematics **17**, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511617539`.
-/

public section

open Set Filter Function QuasiUniformity
open scoped InnerProductSpace Topology ContDiff

namespace PaperLib.MovingLeastSquares

/-! ### 1. Uniform local bi-Lipschitz MLS chart structure and stability parameters -/

/-- A uniform family of local bi-Lipschitz Euclidean charts with nonvanishing modulation factor
representing a local MLS ansatz family `G : α → Submodule ℂ (α → ℂ)` on geodesic balls of radius
`r₀ > 0`. -/
structure LocalMLSChart {α : Type*} (dX : α → α → ℝ) (s K : ℕ)
    (G : α → Submodule ℂ (α → ℂ)) where
  /-- Uniform geodesic chart radius $r_0 > 0$. -/
  r₀ : ℝ
  /-- Lower bi-Lipschitz constant $L_1 > 0$. -/
  L₁ : ℝ
  /-- Upper bi-Lipschitz constant $L_2 \ge L_1$. -/
  L₂ : ℝ
  /-- Lower modulus bound $c_\omega > 0$ of the local weight factor. -/
  cω : ℝ
  /-- Upper modulus bound $C_\omega \ge c_\omega$ of the local weight factor. -/
  Cω : ℝ
  /-- Local Euclidean chart $\psi_x : \alpha \to \mathbb{R}^s$ centered at $x$. -/
  chart : α → α → EuclideanSpace ℝ (Fin s)
  /-- Local chart inverse $\psi_x^{-1} : \mathbb{R}^s \to \alpha$ around $0$. -/
  invChart : α → EuclideanSpace ℝ (Fin s) → α
  /-- Nonvanishing complex modulation factor $\omega_x : \alpha \to \mathbb{C}$ normalized at
  $x$. -/
  weightFactor : α → α → ℂ
  /-- Strict positivity of `r₀`. -/
  hr₀ : 0 < r₀
  /-- Strict positivity of `L₁`. -/
  hL₁ : 0 < L₁
  /-- Ordering `L₁ ≤ L₂`. -/
  hL₁₂ : L₁ ≤ L₂
  /-- Strict positivity of `cω`. -/
  hcω : 0 < cω
  /-- Ordering `cω ≤ Cω`. -/
  hcCω : cω ≤ Cω
  /-- Centering `chart x x = 0`. -/
  chart_self : ∀ x : α, chart x x = 0
  /-- Bi-Lipschitz bounds of `chart x` on `forwardOpenBall dX x r₀`. -/
  biLip : ∀ x : α, ∀ u ∈ forwardOpenBall dX x r₀, ∀ v ∈ forwardOpenBall dX x r₀,
    L₁ * dX u v ≤ ‖chart x u - chart x v‖ ∧ ‖chart x u - chart x v‖ ≤ L₂ * dX u v
  /-- Basepoint normalization `invChart x 0 = x`. -/
  invChart_zero : ∀ x : α, invChart x 0 = x
  /-- Left-inverse property `invChart x (chart x u) = u` on `forwardOpenBall dX x r₀`. -/
  invChart_left : ∀ x : α, ∀ u ∈ forwardOpenBall dX x r₀, invChart x (chart x u) = u
  /-- Right-inverse and distance bound of `invChart x` on `Metric.closedBall 0 (L₁ * r₀ / 2)`. -/
  chart_invChart : ∀ x : α,
    ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) (L₁ * r₀ / 2),
      chart x (invChart x w) = w ∧ dX x (invChart x w) ≤ ‖w‖ / L₁
  /-- Normalization `weightFactor x x = 1` at the chart center. -/
  weightFactor_self : ∀ x : α, weightFactor x x = 1
  /-- Two-sided modulus bounds on `weightFactor x` over `forwardOpenBall dX x r₀`. -/
  weightFactor_bounds : ∀ x : α, ∀ u ∈ forwardOpenBall dX x r₀,
    cω ≤ ‖weightFactor x u‖ ∧ ‖weightFactor x u‖ ≤ Cω
  /-- Local representation of every `g ∈ G x` on `forwardOpenBall dX x r₀` as
  `weightFactor x * (p ∘ chart x)` for some `p ∈ complexEuclideanPolySubspace s K`. -/
  ansatz_to_poly : ∀ x : α, ∀ g ∈ G x, ∃ p ∈ complexEuclideanPolySubspace s K,
    ∀ u ∈ forwardOpenBall dX x r₀, g u = weightFactor x u * p (chart x u)
  /-- Realization of every `p ∈ complexEuclideanPolySubspace s K` on `forwardOpenBall dX x r₀` by
  an element `g ∈ G x`. -/
  poly_to_ansatz : ∀ x : α, ∀ p ∈ complexEuclideanPolySubspace s K, ∃ g ∈ G x,
    ∀ u ∈ forwardOpenBall dX x r₀, g u = weightFactor x u * p (chart x u)
  /-- Unique continuation for `G x`: vanishing on `forwardOpenBall dX x r₀` forces global
  vanishing. -/
  ansatz_eq_zero_of_ball : ∀ x : α, ∀ g ∈ G x, (∀ u ∈ forwardOpenBall dX x r₀, g u = 0) → g = 0

namespace LocalMLSChart

section ChartTheory

variable {α : Type*} {dX : α → α → ℝ} {s K : ℕ} {G : α → Submodule ℂ (α → ℂ)}
  (M : LocalMLSChart dX s K G)

/-- Reduced local chart pullback $w \mapsto f(\psi_x^{-1}(w)) / \omega_x(\psi_x^{-1}(w))$. -/
noncomputable def reducedPullback (f : α → ℂ) (x : α) (w : EuclideanSpace ℝ (Fin s)) : ℂ :=
  f (M.invChart x w) / M.weightFactor x (M.invChart x w)

/-- Definitional formula for `LocalMLSChart.reducedPullback`. -/
theorem reducedPullback_def (f : α → ℂ) (x : α) (w : EuclideanSpace ℝ (Fin s)) :
    M.reducedPullback f x w = f (M.invChart x w) / M.weightFactor x (M.invChart x w) := by rfl

@[simp, grind =]
theorem reducedPullback_apply (f : α → ℂ) (x : α) (w : EuclideanSpace ℝ (Fin s)) :
    M.reducedPullback f x w = f (M.invChart x w) / M.weightFactor x (M.invChart x w) := by rfl

/-- Minimum support-radius multiplier $\rho = 4 \theta_{s,K} L_2 / L_1 > 0$. -/
noncomputable def minRadiusFactor : ℝ :=
  4 * normingScaleThreshold s K * M.L₂ / M.L₁

/-- Definitional formula for `LocalMLSChart.minRadiusFactor`. -/
theorem minRadiusFactor_def :
    M.minRadiusFactor = 4 * normingScaleThreshold s K * M.L₂ / M.L₁ := by rfl

/-- Strict positivity of `LocalMLSChart.minRadiusFactor`. -/
theorem minRadiusFactor_pos : 0 < M.minRadiusFactor := by
  have hL₁ := M.hL₁
  have hL₂ : 0 < M.L₂ := M.hL₁.trans_le M.hL₁₂
  have hθ := normingScaleThreshold_pos s K
  rw [minRadiusFactor_def]; positivity

/-- Maximum chart-admissible fill distance $h_0(R) = r_0 / (2 R)$. -/
noncomputable def maxFillDist (R : ℝ) : ℝ := M.r₀ / (2 * R)

/-- Definitional formula for `LocalMLSChart.maxFillDist`. -/
theorem maxFillDist_def (R : ℝ) : M.maxFillDist R = M.r₀ / (2 * R) := by rfl

/-- Strict positivity of `M.maxFillDist R` for `0 < R`. -/
theorem maxFillDist_pos {R : ℝ} (hR : 0 < R) : 0 < M.maxFillDist R := by
  rw [maxFillDist_def]; have hr₀ := M.hr₀; positivity

/-- Diameter-guarded admissible fill-distance threshold
$h_0^{\mathrm{diam}}(d_0, R) = \min(r_0 / (2 R),\, d_0 / 3)$, ensuring both chart containment and
$|X| \ge 2$ whenever two ambient points at distance $d_0 > 0$ exist. -/
noncomputable def diamFillThreshold (d₀ R : ℝ) : ℝ :=
  min (M.maxFillDist R) (d₀ / 3)

/-- Definitional formula for `LocalMLSChart.diamFillThreshold`. -/
theorem diamFillThreshold_def (d₀ R : ℝ) :
    M.diamFillThreshold d₀ R = min (M.maxFillDist R) (d₀ / 3) := by rfl

/-- Strict positivity of `M.diamFillThreshold d₀ R` when `0 < d₀` and `0 < R`. -/
theorem diamFillThreshold_pos {d₀ R : ℝ} (hd₀ : 0 < d₀) (hR : 0 < R) :
    0 < M.diamFillThreshold d₀ R := by
  rw [diamFillThreshold_def]
  exact lt_min (M.maxFillDist_pos hR) (by positivity)

/-- Uniform MLS stability constant bounding $1 + \Lambda(x)$ and absorbing $\max(1, R^{K+1})$. -/
noncomputable def mlsStabilityConst (φ : ℝ → ℝ) (c R : ℝ) : ℝ :=
  (1 + (1 + M.L₂ / M.L₁ * R * c) ^ s * (2 / M.cω * Real.sqrt (φ 0 / φ (1 / 2)))) *
    max 1 (R ^ (K + 1))

/-- Definitional formula for `LocalMLSChart.mlsStabilityConst`. -/
theorem mlsStabilityConst_def (φ : ℝ → ℝ) (c R : ℝ) :
    M.mlsStabilityConst φ c R =
      (1 + (1 + M.L₂ / M.L₁ * R * c) ^ s * (2 / M.cω * Real.sqrt (φ 0 / φ (1 / 2)))) *
        max 1 (R ^ (K + 1)) := by rfl

/-- Strict positivity of `M.mlsStabilityConst φ c R` for positive `R`, `c ≥ 1`, and radial profile
`φ`. -/
theorem mlsStabilityConst_pos {φ : ℝ → ℝ} (hφ : IsRadialMLSProfile φ) {c R : ℝ}
    (hc : 1 ≤ c) (hR : 0 < R) : 0 < M.mlsStabilityConst φ c R := by
  rw [mlsStabilityConst_def]
  have hL₁ := M.hL₁; have hL₂ : 0 < M.L₂ := M.hL₁.trans_le M.hL₁₂; have hcω := M.hcω
  have hφ0 := hφ.pos_zero; have hφh := hφ.pos_half
  have hbase : 0 ≤ 1 + M.L₂ / M.L₁ * R * c := by positivity
  have hterm : 0 ≤ (1 + M.L₂ / M.L₁ * R * c) ^ s *
      (2 / M.cω * Real.sqrt (φ 0 / φ (1 / 2))) := by positivity
  have hmax : 0 < max (1 : ℝ) (R ^ (K + 1)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  positivity

/-- Function-dependent smooth error factor $C_{\mathrm{err}}(M_f) > 0$ depending only on
$(s, K, L_2, C_\omega, M_f)$ and independent of $(\phi, c, R, X)$. -/
noncomputable def smoothErrorConst (Mf : ℝ) : ℝ :=
  max 1 (2 * M.Cω * (s : ℝ) ^ (K + 1) * M.L₂ ^ (K + 1) * Mf / ((K + 1).factorial : ℝ))

/-- Definitional formula for `LocalMLSChart.smoothErrorConst`. -/
theorem smoothErrorConst_def (Mf : ℝ) :
    M.smoothErrorConst Mf =
      max 1 (2 * M.Cω * (s : ℝ) ^ (K + 1) * M.L₂ ^ (K + 1) * Mf /
        ((K + 1).factorial : ℝ)) := by rfl

/-- Strict positivity of `M.smoothErrorConst Mf`. -/
theorem smoothErrorConst_pos (Mf : ℝ) : 0 < M.smoothErrorConst Mf := by
  rw [smoothErrorConst_def]; exact lt_of_lt_of_le zero_lt_one (le_max_left 1 _)

/-! ### 2. Charted radial MLS unisolvency, Lebesgue bounds, and $O(h_X^{K+1})$ error transfer -/

private lemma norm_chart_le {x u : α} (hd : IsMetricDist dX)
    (hu : u ∈ forwardOpenBall dX x M.r₀) : ‖M.chart x u‖ ≤ M.L₂ * dX x u := by
  have hx : x ∈ forwardOpenBall dX x M.r₀ := by
    rw [mem_forwardOpenBall, hd.isWeakMetric.self]
    exact M.hr₀
  have hb := (M.biLip x u hu x hx).2
  rwa [M.chart_self x, sub_zero, hd.isPseudometric.symm u x] at hb

private lemma radius_pos_and_le_half_r₀ {R h : ℝ} (hR : M.minRadiusFactor ≤ R) (hh_pos : 0 < h)
    (hh_le : h ≤ M.maxFillDist R) : 0 < R * h ∧ R * h ≤ M.r₀ / 2 := by
  have hR_pos : 0 < R := M.minRadiusFactor_pos.trans_le hR
  refine ⟨mul_pos hR_pos hh_pos, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hh_le hR_pos.le
  rw [maxFillDist_def] at hmul
  calc R * h ≤ R * (M.r₀ / (2 * R)) := hmul
    _ = M.r₀ / 2 := by field_simp [hR_pos.ne']

private lemma exists_chart_norming_finset (hd : IsMetricDist dX) {R : ℝ}
    (hR : M.minRadiusFactor ≤ R) {X : Finset α} (hX : X.Nonempty)
    (hh_pos : 0 < fillDistWith dX (X : Set α) Set.univ)
    (hh_le : fillDistWith dX (X : Set α) Set.univ ≤ M.maxFillDist R) (x : α) :
    let hX_val := fillDistWith dX (X : Set α) Set.univ
    let δ := R * hX_val
    let rE := M.L₁ * δ / 2
    ∃ Sx : Finset α, ∃ hSx : Sx.Nonempty,
      (∀ z ∈ Sx, z ∈ X ∧ dX x z ≤ δ / 2 ∧ ‖M.chart x z‖ ≤ rE) ∧
      (∀ p ∈ complexEuclideanPolySubspace s K,
        ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) rE,
          ‖p w‖ ≤ 2 * Sx.sup' hSx (fun z ↦ ‖p (M.chart x z)‖)) := by
  classical
  dsimp only
  set hX_val := fillDistWith dX (X : Set α) Set.univ
  set δ := R * hX_val
  set rE := M.L₁ * δ / 2
  obtain ⟨hδ_pos, hδ_le⟩ := M.radius_pos_and_le_half_r₀ hR hh_pos hh_le
  have hL₁ := M.hL₁; have hL₂ : 0 < M.L₂ := M.hL₁.trans_le M.hL₁₂
  have hθ2 := two_le_normingScaleThreshold s K
  have hR_bound : 4 * normingScaleThreshold s K * M.L₂ ≤ R * M.L₁ :=
    (div_le_iff₀ hL₁).mp (by rwa [minRadiusFactor_def] at hR)
  have hrE_gt : M.L₂ * hX_val < rE := by
    simp only [rE, δ]
    have hlt : 2 * M.L₂ < M.L₁ * R := by nlinarith
    have hmul := mul_lt_mul_of_pos_right hlt hh_pos
    linarith
  have hrE_pos : 0 < rE := by positivity
  have hbdd_univ : BddAbove ((fun z ↦ infDistWith dX z (X : Set α)) '' Set.univ) := by
    by_contra hnb
    have h0 := hh_pos
    rw [show hX_val = fillDistWith dX (X : Set α) Set.univ from rfl, fillDistWith_def,
      Real.sSup_of_not_bddAbove hnb] at h0
    linarith
  let Sx : Finset α := X.filter fun z ↦ dX x z ≤ δ / 2 ∧ ‖M.chart x z‖ ≤ rE
  have hnear : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) rE,
      ∃ z ∈ Sx, ‖w - M.chart x z‖ ≤ rE / normingScaleThreshold s K := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    let r' := rE - M.L₂ * hX_val
    have hr'_pos : 0 < r' := sub_pos.mpr hrE_gt
    let w' : EuclideanSpace ℝ (Fin s) := if ‖w‖ ≤ r' then w else (r' / ‖w‖) • w
    have hw'_norm : ‖w'‖ ≤ r' := by
      simp only [w']; split_ifs with hle
      · exact hle
      · push Not at hle
        have hw0 : 0 < ‖w‖ := hr'_pos.trans hle
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr'_pos.le hw0.le),
          div_mul_cancel₀ _ hw0.ne']
    have hww' : ‖w - w'‖ ≤ M.L₂ * hX_val := by
      simp only [w']; split_ifs with hle
      · rw [sub_self, norm_zero]; positivity
      · push Not at hle
        have hw0 : 0 < ‖w‖ := hr'_pos.trans hle
        have hcoef : 1 - r' / ‖w‖ = (‖w‖ - r') / ‖w‖ := by field_simp [hw0.ne']
        have heq : w - (r' / ‖w‖) • w = ((‖w‖ - r') / ‖w‖) • w := by
          calc w - (r' / ‖w‖) • w = (1 : ℝ) • w - (r' / ‖w‖) • w := by rw [one_smul]
            _ = (1 - r' / ‖w‖) • w := (sub_smul 1 (r' / ‖w‖) w).symm
            _ = ((‖w‖ - r') / ‖w‖) • w := by rw [hcoef]
        rw [heq, norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hle.le) hw0.le),
          div_mul_cancel₀ _ hw0.ne']
        linarith
    have hw'_ball : w' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) (M.L₁ * M.r₀ / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hr'_le : r' ≤ M.L₁ * M.r₀ / 2 := by
        have hr'_rE : r' ≤ rE := by simp only [r']; linarith [mul_pos hL₂ hh_pos]
        have hrE_le : rE ≤ M.L₁ * M.r₀ / 2 := by
          simp only [rE]; have := M.hr₀; nlinarith
        exact hr'_rE.trans hrE_le
      exact hw'_norm.trans hr'_le
    obtain ⟨hchart_inv, hd_inv⟩ := M.chart_invChart x w' hw'_ball
    let y' := M.invChart x w'
    obtain ⟨z, hzX, hy'z⟩ := exists_mem_le_fillDistWith_univ dX hX hbdd_univ y'
    have hxz : dX x z ≤ δ / 2 := by
      have h1 : dX x y' ≤ (rE - M.L₂ * hX_val) / M.L₁ :=
        hd_inv.trans ((div_le_div_iff_of_pos_right hL₁).mpr hw'_norm)
      have h2 : (rE - M.L₂ * hX_val) / M.L₁ + hX_val ≤ rE / M.L₁ := by
        rw [sub_div]
        have hdiv : 1 ≤ M.L₂ / M.L₁ := (one_le_div hL₁).mpr M.hL₁₂
        have hh_le_mul : hX_val ≤ M.L₂ * hX_val / M.L₁ := by
          rw [mul_div_right_comm]; exact le_mul_of_one_le_left hh_pos.le hdiv
        linarith
      have h3 : rE / M.L₁ = δ / 2 := by simp only [rE]; field_simp [hL₁.ne']
      exact (hd.isWeakMetric.triangle x y' z).trans ((add_le_add h1 hy'z).trans (h2.trans_eq h3))
    have hy'_ball : y' ∈ forwardOpenBall dX x M.r₀ := by
      rw [mem_forwardOpenBall]
      have hr'_rE : r' ≤ rE := by simp only [r']; linarith [mul_pos hL₂ hh_pos]
      have hd_y' : dX x y' ≤ rE / M.L₁ :=
        hd_inv.trans ((div_le_div_iff_of_pos_right hL₁).mpr (hw'_norm.trans hr'_rE))
      have h3 : rE / M.L₁ = δ / 2 := by simp only [rE]; field_simp [hL₁.ne']
      linarith [M.hr₀]
    have hz_ball : z ∈ forwardOpenBall dX x M.r₀ := by
      rw [mem_forwardOpenBall]
      linarith [M.hr₀]
    have hcz_w' : ‖M.chart x z - w'‖ ≤ M.L₂ * hX_val := by
      rw [← hchart_inv]
      have hb := (M.biLip x z hz_ball y' hy'_ball).2
      rw [hd.isPseudometric.symm z y'] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hy'z hL₂.le)
    have hcz_norm : ‖M.chart x z‖ ≤ rE := by
      calc ‖M.chart x z‖ = ‖w' + (M.chart x z - w')‖ := by abel_nf
        _ ≤ ‖w'‖ + ‖M.chart x z - w'‖ := norm_add_le _ _
        _ ≤ r' + M.L₂ * hX_val := add_le_add hw'_norm hcz_w'
        _ = rE := sub_add_cancel _ _
    refine ⟨z, Finset.mem_filter.mpr ⟨hzX, hxz, hcz_norm⟩, ?_⟩
    have htot : ‖w - M.chart x z‖ ≤ 2 * M.L₂ * hX_val := by
      calc ‖w - M.chart x z‖ = ‖(w - w') - (M.chart x z - w')‖ := by abel_nf
        _ ≤ ‖w - w'‖ + ‖M.chart x z - w'‖ := norm_sub_le _ _
        _ ≤ M.L₂ * hX_val + M.L₂ * hX_val := add_le_add hww' hcz_w'
        _ = 2 * M.L₂ * hX_val := by ring
    refine htot.trans ?_
    rw [le_div_iff₀ (normingScaleThreshold_pos s K)]
    simp only [rE, δ]
    have h4 : 2 * M.L₂ * normingScaleThreshold s K ≤ M.L₁ * R / 2 := by linarith
    calc 2 * M.L₂ * hX_val * normingScaleThreshold s K
        = (2 * M.L₂ * normingScaleThreshold s K) * hX_val := by ring
      _ ≤ (M.L₁ * R / 2) * hX_val := mul_le_mul_of_nonneg_right h4 hh_pos.le
      _ = M.L₁ * (R * hX_val) / 2 := by ring
  obtain ⟨z₀, hz₀Sx, _⟩ := hnear 0 (Metric.mem_closedBall_self hrE_pos.le)
  have hSx_ne : Sx.Nonempty := ⟨z₀, hz₀Sx⟩
  refine ⟨Sx, hSx_ne, fun z hz ↦ ?_, fun p hp w hw ↦ ?_⟩
  · obtain ⟨hzX, hxz, hcz⟩ := Finset.mem_filter.mp hz
    exact ⟨hzX, hxz, hcz⟩
  · let ZE : Finset (EuclideanSpace ℝ (Fin s)) := Sx.image (M.chart x)
    have hZE_ne : ZE.Nonempty := ⟨M.chart x z₀, Finset.mem_image_of_mem _ hz₀Sx⟩
    have hZE_sub : (ZE : Set (EuclideanSpace ℝ (Fin s))) ⊆ Metric.closedBall 0 rE := by
      intro u hu
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨_, _, hcz⟩ := Finset.mem_filter.mp hz
      rw [Metric.mem_closedBall, dist_zero_right]; exact hcz
    have hZE_fill :
        fillDistWith dist (ZE : Set (EuclideanSpace ℝ (Fin s))) (Metric.closedBall 0 rE) ≤
          rE / normingScaleThreshold s K := by
      rw [fillDistWith_def]
      have hBr_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) rE).Nonempty :=
        ⟨0, Metric.mem_closedBall_self hrE_pos.le⟩
      refine csSup_le (hBr_ne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      dsimp only
      obtain ⟨z, hz, huz⟩ := hnear u hu
      rw [infDistWith_of_nonempty dist u (Finset.coe_nonempty.mpr hZE_ne)]
      have hbdd : BddBelow (dist u '' (ZE : Set (EuclideanSpace ℝ (Fin s)))) :=
        ⟨0, by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg⟩
      exact (csInf_le hbdd ⟨M.chart x z, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz),
        rfl⟩).trans (by rwa [dist_eq_norm])
    have hpw := norm_le_two_mul_sup'_of_fillDist_closedBall hrE_pos hZE_ne hZE_sub hZE_fill hp hw
    have hsup_le : ZE.sup' hZE_ne (fun u ↦ ‖p u‖) ≤ Sx.sup' hSx_ne (fun z ↦ ‖p (M.chart x z)‖) :=
      Finset.sup'_le hZE_ne _ fun u hu ↦ by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
        exact Finset.le_sup' (fun z ↦ ‖p (M.chart x z)‖) hz
    linarith

private lemma local_norming_nodes (hd : IsMetricDist dX) {R : ℝ} (hR : M.minRadiusFactor ≤ R)
    {X : Finset α} (hX : X.Nonempty) (hh_pos : 0 < fillDistWith dX (X : Set α) Set.univ)
    (hh_le : fillDistWith dX (X : Set α) Set.univ ≤ M.maxFillDist R) (x : α)
    {g : α → ℂ} (hg : g ∈ G x) :
    let δ := R * fillDistWith dX (X : Set α) Set.univ
    ∃ zMax ∈ X, dX x zMax ≤ δ / 2 ∧ ‖g x‖ ≤ (2 / M.cω) * ‖g zMax‖ := by
  dsimp only
  set hX_val := fillDistWith dX (X : Set α) Set.univ
  set δ := R * hX_val
  obtain ⟨hδ_pos, hδ_le⟩ := M.radius_pos_and_le_half_r₀ hR hh_pos hh_le
  have hrE_pos : 0 < M.L₁ * δ / 2 := by have := M.hL₁; positivity
  obtain ⟨Sx, hSx, hSx_mem, hSx_norm⟩ :=
    M.exists_chart_norming_finset hd hR hX hh_pos hh_le x
  obtain ⟨p, hp, hgp⟩ := M.ansatz_to_poly x g hg
  have hp0 := hSx_norm p hp 0 (Metric.mem_closedBall_self hrE_pos.le)
  have hgx : g x = p 0 := by
    have hx_ball : x ∈ forwardOpenBall dX x M.r₀ := by
      rw [mem_forwardOpenBall, hd.isWeakMetric.self]
      exact M.hr₀
    rw [hgp x hx_ball, M.weightFactor_self x, M.chart_self x, one_mul]
  obtain ⟨zMax, hzMaxSx, hzMax_eq⟩ := Finset.exists_mem_eq_sup' hSx (fun z ↦ ‖p (M.chart x z)‖)
  obtain ⟨hzMaxX, hzMaxd, _⟩ := hSx_mem zMax hzMaxSx
  have hzMax_ball : zMax ∈ forwardOpenBall dX x M.r₀ := by
    rw [mem_forwardOpenBall]
    linarith [M.hr₀]
  have hgzMax : ‖p (M.chart x zMax)‖ ≤ M.cω⁻¹ * ‖g zMax‖ := by
    have heq := hgp zMax hzMax_ball
    have hw_bd := (M.weightFactor_bounds x zMax hzMax_ball).1
    have hw_pos : 0 < ‖M.weightFactor x zMax‖ := M.hcω.trans_le hw_bd
    have hnorm : ‖g zMax‖ = ‖M.weightFactor x zMax‖ * ‖p (M.chart x zMax)‖ := by
      rw [heq, norm_mul]
    calc ‖p (M.chart x zMax)‖ = ‖g zMax‖ / ‖M.weightFactor x zMax‖ := by
          rw [hnorm, mul_div_cancel_left₀ _ hw_pos.ne']
      _ ≤ ‖g zMax‖ / M.cω := div_le_div_of_nonneg_left (norm_nonneg _) M.hcω hw_bd
      _ = M.cω⁻¹ * ‖g zMax‖ := div_eq_inv_mul _ _
  refine ⟨zMax, hzMaxX, hzMaxd, ?_⟩
  rw [hgx]
  calc ‖p 0‖ ≤ 2 * ‖p (M.chart x zMax)‖ := by rwa [← hzMax_eq]
    _ ≤ 2 * (M.cω⁻¹ * ‖g zMax‖) := mul_le_mul_of_nonneg_left hgzMax (by norm_num)
    _ = (2 / M.cω) * ‖g zMax‖ := by ring

/-- Discrete radial MLS unisolvency: for `M.minRadiusFactor ≤ R`,
`0 < fillDistWith dX X Set.univ ≤ M.maxFillDist R`, and `δ = R * fillDistWith dX X Set.univ`,
the active stencil inside `forwardOpenBall dX x δ` is discretely unisolvent for `G x` at every
`x : α`. -/
theorem isMLSUnisolvent_radial (hd : IsMetricDist dX) {φ : ℝ → ℝ} (hφ : IsRadialMLSProfile φ)
    {R : ℝ} (hR : M.minRadiusFactor ≤ R) {X : Finset α} (hX : X.Nonempty)
    (hh_pos : 0 < fillDistWith dX (X : Set α) Set.univ)
    (hh_le : fillDistWith dX (X : Set α) Set.univ ≤ M.maxFillDist R) (x : α) :
    let δ := R * fillDistWith dX (X : Set α) Set.univ
    IsMLSUnisolvent (fun i : X ↦ radialWeightWith dX φ δ x i.1) Subtype.val (G x) := by
  dsimp only
  set hX_val := fillDistWith dX (X : Set α) Set.univ
  set δ := R * hX_val
  obtain ⟨hδ_pos, hδ_le⟩ := M.radius_pos_and_le_half_r₀ hR hh_pos hh_le
  have hrE_pos : 0 < M.L₁ * δ / 2 := by have := M.hL₁; positivity
  obtain ⟨Sx, hSx, hSx_mem, hSx_norm⟩ :=
    M.exists_chart_norming_finset hd hR hX hh_pos hh_le x
  rw [isMLSUnisolvent_iff]
  intro g hg hvan
  obtain ⟨p, hp, hgp⟩ := M.ansatz_to_poly x g hg
  have hsup0 : Sx.sup' hSx (fun z ↦ ‖p (M.chart x z)‖) ≤ 0 := by
    refine Finset.sup'_le hSx _ fun z hzSx ↦ ?_
    obtain ⟨hzX, hxz, _⟩ := hSx_mem z hzSx
    have hw_pos : 0 < radialWeightWith dX φ δ x z :=
      (radialWeightWith_pos_iff hd hφ hδ_pos x z).mpr (by rw [mem_forwardOpenBall]; linarith)
    have hgz0 : g z = 0 := hvan ⟨z, hzX⟩ hw_pos.ne'
    have hz_ball : z ∈ forwardOpenBall dX x M.r₀ := by
      rw [mem_forwardOpenBall]
      linarith [M.hr₀]
    have hw_ne : M.weightFactor x z ≠ 0 :=
      norm_ne_zero_iff.mp (M.hcω.trans_le (M.weightFactor_bounds x z hz_ball).1).ne'
    have hpz0 : p (M.chart x z) = 0 :=
      (mul_eq_zero.mp ((hgp z hz_ball).symm.trans hgz0)).resolve_left hw_ne
    simp [hpz0]
  have hp_ball : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) (M.L₁ * δ / 2),
      p w = 0 := fun w hw ↦ by
    have hle := hSx_norm p hp w hw
    exact norm_le_zero_iff.mp (by linarith)
  have hp0 : p = 0 := eq_zero_of_eq_zero_on_closedBall hp hrE_pos hp_ball
  exact M.ansatz_eq_zero_of_ball x g hg fun u hu ↦ by simp [hgp u hu, hp0]

private lemma card_active_forwardOpenBall_le (hd : IsMetricDist dX) {R c : ℝ}
    (hR : M.minRadiusFactor ≤ R) (hc : 1 ≤ c) {X : Finset α} (hcard : 2 ≤ X.card)
    (hh_pos : 0 < fillDistWith dX (X : Set α) Set.univ)
    (hh_le : fillDistWith dX (X : Set α) Set.univ ≤ M.maxFillDist R)
    (hqu : fillDistWith dX (X : Set α) Set.univ / sepRadiusWith dX (X : Set α) ≤ c) (x : α)
    [DecidablePred fun z ↦ dX x z < R * fillDistWith dX (X : Set α) Set.univ] :
    ((X.filter fun z ↦ dX x z < R * fillDistWith dX (X : Set α) Set.univ).card : ℝ) ≤
      (1 + M.L₂ / M.L₁ * R * c) ^ s := by
  classical
  rw [Finset.filter_congr_decidable]
  let hX_val := fillDistWith dX (X : Set α) Set.univ
  let qX := sepRadiusWith dX (X : Set α)
  let δ := R * hX_val
  let Xact := X.filter fun z ↦ dX x z < δ
  have hR_pos : 0 < R := M.minRadiusFactor_pos.trans_le hR
  obtain ⟨hδ_pos, hδ_le⟩ := M.radius_pos_and_le_half_r₀ hR hh_pos hh_le
  have hq_pos : 0 < qX := sepRadiusWith_pos hd hcard
  have hL₁ := M.hL₁; have hL₂ : 0 < M.L₂ := M.hL₁.trans_le M.hL₁₂
  have hbase : 0 ≤ M.L₂ / M.L₁ * R * c := by positivity
  by_cases hact1 : Xact.card ≤ 1
  · have h1 : (Xact.card : ℝ) ≤ 1 := by exact_mod_cast hact1
    have hpow : (1 : ℝ) ≤ (1 + M.L₂ / M.L₁ * R * c) ^ s := one_le_pow₀ (by linarith)
    exact h1.trans hpow
  · push Not at hact1
    have hinj : Set.InjOn (M.chart x) (Xact : Set α) := fun u hu v hv huv ↦ by
      by_contra hne
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      have hu_r : u ∈ forwardOpenBall dX x M.r₀ := by
        rw [mem_forwardOpenBall]
        linarith [M.hr₀]
      have hv_r : v ∈ forwardOpenBall dX x M.r₀ := by
        rw [mem_forwardOpenBall]
        linarith [M.hr₀]
      have hb := (M.biLip x u hu_r v hv_r).1
      rw [huv, sub_self, norm_zero] at hb
      have hd_pos : 0 < dX u v := hd.isWeakMetric.pos_iff.mpr hne
      linarith [mul_pos hL₁ hd_pos]
    let Yact : Finset (EuclideanSpace ℝ (Fin s)) := Xact.image (M.chart x)
    let SY : Set (EuclideanSpace ℝ (Fin s)) := (Yact : Set (EuclideanSpace ℝ (Fin s)))
    have hYcard : Yact.card = Xact.card := Finset.card_image_of_injOn hinj
    have hY1 : 1 < Yact.card := by omega
    have hYsep_ge : M.L₁ * qX ≤ Metric.separationRadius SY := by
      rw [← sepRadiusWith_dist, sepRadiusWith_def]
      obtain ⟨u₁, u₂, hu₁, hu₂, hne12⟩ := Finset.one_lt_card_iff.mp hY1
      have hu₁S : u₁ ∈ SY := Finset.mem_coe.mpr hu₁
      have hu₂S : u₂ ∈ SY := Finset.mem_coe.mpr hu₂
      have hSne : ((fun p : SY × SY ↦ dist p.1.1 p.2.1) '' {p : SY × SY | p.1 ≠ p.2}).Nonempty :=
        ⟨dist u₁ u₂, (⟨u₁, hu₁S⟩, ⟨u₂, hu₂S⟩), fun h ↦ hne12 (congrArg Subtype.val h), rfl⟩
      have hle : 2 * (M.L₁ * qX) ≤ sInf ((fun p : SY × SY ↦ dist p.1.1 p.2.1) ''
          {p : SY × SY | p.1 ≠ p.2}) := by
        refine le_csInf hSne ?_
        rintro _ ⟨⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩, hw12, rfl⟩
        dsimp only
        obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw₁)
        obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw₂)
        have hz12 : z₁ ≠ z₂ := fun h ↦ hw12 (Subtype.ext (congrArg (M.chart x) h))
        obtain ⟨hz₁X, hz₁d⟩ := Finset.mem_filter.mp hz₁
        obtain ⟨hz₂X, hz₂d⟩ := Finset.mem_filter.mp hz₂
        have hz₁r : z₁ ∈ forwardOpenBall dX x M.r₀ := by
          rw [mem_forwardOpenBall]
          linarith [M.hr₀]
        have hz₂r : z₂ ∈ forwardOpenBall dX x M.r₀ := by
          rw [mem_forwardOpenBall]
          linarith [M.hr₀]
        rw [dist_eq_norm]
        calc 2 * (M.L₁ * qX) = M.L₁ * (2 * qX) := by ring
          _ ≤ M.L₁ * dX z₁ z₂ :=
              mul_le_mul_of_nonneg_left (two_mul_sepRadiusWith_le hd hz₁X hz₂X hz12) hL₁.le
          _ ≤ ‖M.chart x z₁ - M.chart x z₂‖ := (M.biLip x z₁ hz₁r z₂ hz₂r).1
      linarith
    have hYsep_pos : 0 < Metric.separationRadius SY := (mul_pos hL₁ hq_pos).trans_le hYsep_ge
    have hY_ball : Yact.filter (fun w ↦ w ∈ Metric.ball 0 (M.L₂ * δ)) = Yact := by
      refine Finset.filter_eq_self.mpr fun w hw ↦ ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨_, hzd⟩ := Finset.mem_filter.mp hz
      have hzr : z ∈ forwardOpenBall dX x M.r₀ := by
        rw [mem_forwardOpenBall]
        linarith [M.hr₀]
      rw [Metric.mem_ball, dist_zero_right]
      exact (M.norm_chart_le hd hzr).trans_lt (mul_lt_mul_of_pos_left hzd hL₂)
    have hpack := Metric.finset_card_filter_ball_le Yact hYsep_pos 0 (mul_nonneg hL₂.le hδ_pos.le)
    rw [hY_ball, hYcard] at hpack
    have hdiv : (M.L₂ * δ) / Metric.separationRadius (Yact : Set (EuclideanSpace ℝ (Fin s))) ≤
        M.L₂ / M.L₁ * R * c := by
      calc (M.L₂ * δ) / Metric.separationRadius SY
          ≤ (M.L₂ * δ) / (M.L₁ * qX) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hL₁ hq_pos) hYsep_ge
        _ = M.L₂ / M.L₁ * R * (hX_val / qX) := by simp only [δ]; field_simp [hL₁.ne', hq_pos.ne']
        _ ≤ M.L₂ / M.L₁ * R * c :=
            mul_le_mul_of_nonneg_left hqu (by positivity)
    have hpow : (1 + M.L₂ * δ / Metric.separationRadius (Yact : Set (EuclideanSpace ℝ (Fin s)))) ^
        s ≤ (1 + M.L₂ / M.L₁ * R * c) ^ s :=
      pow_le_pow_left₀ (by positivity) (by linarith) s
    exact hpack.trans hpow

/-- Sharp unscaled MLS Lebesgue constant bound: under `M.minRadiusFactor ≤ R`, `1 ≤ c`,
`2 ≤ X.card`, `0 < h_X ≤ M.maxFillDist R`, and `h_X / q_X ≤ c`, the pointwise MLS Lebesgue
constant satisfies
`1 + Λ(x) ≤ 1 + (1 + L₂ / L₁ * R * c) ^ s * (2 / cω * √(φ 0 / φ (1 / 2)))`. -/
theorem one_add_mlsLebesgueConst_le_raw (hd : IsMetricDist dX) {φ : ℝ → ℝ}
    (hφ : IsRadialMLSProfile φ) {R c : ℝ} (hR : M.minRadiusFactor ≤ R) (hc : 1 ≤ c)
    {X : Finset α} (hcard : 2 ≤ X.card)
    (hh_pos : 0 < fillDistWith dX (X : Set α) Set.univ)
    (hh_le : fillDistWith dX (X : Set α) Set.univ ≤ M.maxFillDist R)
    (hqu : fillDistWith dX (X : Set α) Set.univ / sepRadiusWith dX (X : Set α) ≤ c) (x : α) :
    let δ := R * fillDistWith dX (X : Set α) Set.univ
    1 + mlsLebesgueConst (fun i : X ↦ radialWeightWith dX φ δ x i.1) Subtype.val (G x) x ≤
      1 + (1 + M.L₂ / M.L₁ * R * c) ^ s * (2 / M.cω * Real.sqrt (φ 0 / φ (1 / 2))) := by
  classical
  dsimp only
  set hX_val := fillDistWith dX (X : Set α) Set.univ
  set δ := R * hX_val
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  have hR_pos : 0 < R := M.minRadiusFactor_pos.trans_le hR
  have hδ_pos : 0 < δ := mul_pos hR_pos hh_pos
  set w : X → ℝ := fun i ↦ radialWeightWith dX φ δ x i.1
  have hw_nn : ∀ i : X, 0 ≤ w i := fun i ↦ radialWeightWith_nonneg hd hφ hδ_pos x i.1
  have hφ_half : 0 < φ (1 / 2) := hφ.pos_half
  have hshape_le : ∀ i : X, dX x i.1 < δ →
      ‖shapeWeight w Subtype.val (G x) x i‖ ≤
        (2 / M.cω) * Real.sqrt (φ 0 / φ (1 / 2)) := fun i _ ↦ by
    rw [shapeWeight_eq_localFit_single]
    let e_i : X → ℂ := Pi.single i (1 : ℂ)
    let gStar := localFit w Subtype.val (G x) e_i
    have hgStar_mem : gStar ∈ G x := localFit_mem w Subtype.val (G x) e_i
    obtain ⟨zMax, hzMaxX, hzMaxd, hgx⟩ :=
      M.local_norming_nodes hd hR hXne hh_pos hh_le x hgStar_mem
    let iMax : X := ⟨zMax, hzMaxX⟩
    have hw_zMax : φ (1 / 2) ≤ w iMax := by
      simp only [w, iMax, radialWeightWith_def]
      exact hφ.antitoneOn (div_nonneg (hd.isWeakMetric.nonneg x zMax) hδ_pos.le) (by norm_num)
        ((div_le_div_iff₀ hδ_pos (by norm_num)).mpr (by linarith))
    have henergy := discreteNormSq_localFit_le hw_nn Subtype.val (G x) e_i
    have hsingle_sum : ∑ j : X, w j * ‖e_i j‖ ^ 2 = w i := by
      rw [Finset.sum_eq_single i]
      · simp [e_i]
      · intro j _ hji; simp [e_i, Pi.single_eq_of_ne hji]
      · intro hi'; exact (hi' (Finset.mem_univ i)).elim
    rw [hsingle_sum] at henergy
    have hwi_le : w i ≤ φ 0 := by
      simp only [w, radialWeightWith_def]
      exact hφ.antitoneOn (Set.mem_Ici.mpr le_rfl)
        (div_nonneg (hd.isWeakMetric.nonneg x i.1) hδ_pos.le)
        (div_nonneg (hd.isWeakMetric.nonneg x i.1) hδ_pos.le)
    have hterm_le : φ (1 / 2) * ‖gStar zMax‖ ^ 2 ≤ φ 0 := by
      calc φ (1 / 2) * ‖gStar zMax‖ ^ 2
          ≤ w iMax * ‖gStar iMax.1‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hw_zMax (sq_nonneg _)
        _ ≤ discreteNormSq w Subtype.val gStar := by
            rw [discreteNormSq_def]
            exact Finset.single_le_sum (f := fun j : X ↦ w j * ‖gStar j.1‖ ^ 2)
              (fun j _ ↦ mul_nonneg (hw_nn j) (sq_nonneg _))
              (Finset.mem_univ iMax)
        _ ≤ φ 0 := henergy.trans hwi_le
    have hgz_le : ‖gStar zMax‖ ≤ Real.sqrt (φ 0 / φ (1 / 2)) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ hφ_half).mpr (by linarith))
    exact hgx.trans (mul_le_mul_of_nonneg_left hgz_le (by have := M.hcω; positivity))
  let Iact : Finset X := Finset.univ.filter fun i : X ↦ dX x i.1 < δ
  have hsum_eq : mlsLebesgueConst w Subtype.val (G x) x =
      ∑ i ∈ Iact, ‖shapeWeight w Subtype.val (G x) x i‖ := by
    rw [mlsLebesgueConst_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : X ↦ dX x i.1 < δ)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : X ↦ ¬ dX x i.1 < δ),
        ‖shapeWeight w Subtype.val (G x) x i‖ = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      have hwi0 : w i = 0 := by
        by_contra hne
        have hpos : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hne)
        exact hi.2 ((radialWeightWith_pos_iff hd hφ hδ_pos x i.1).mp hpos)
      rw [shapeWeight_eq_zero_of_weight_eq_zero hwi0, norm_zero]
    rw [hzero, add_zero]
  have hIcard : Iact.card = (X.filter fun z ↦ dX x z < δ).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · rw [Finset.mem_filter] at hi ⊢; exact ⟨i.2, hi.2⟩
    · intro z hz; rw [Finset.mem_filter] at hz
      exact ⟨⟨z, hz.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2⟩, rfl⟩
  have hcard_le : ((X.filter fun z ↦ dX x z < δ).card : ℝ) ≤ (1 + M.L₂ / M.L₁ * R * c) ^ s :=
    M.card_active_forwardOpenBall_le hd hR hc hcard hh_pos hh_le hqu x
  rw [hsum_eq]
  let Kφ : ℝ := (2 / M.cω) * Real.sqrt (φ 0 / φ (1 / 2))
  have hKφ : 0 ≤ Kφ := by dsimp only [Kφ]; have := M.hcω; positivity
  have h1 : ∑ i ∈ Iact, ‖shapeWeight w Subtype.val (G x) x i‖ ≤ (Iact.card : ℝ) * Kφ := by
    calc ∑ i ∈ Iact, ‖shapeWeight w Subtype.val (G x) x i‖
        ≤ ∑ _i ∈ Iact, Kφ :=
          Finset.sum_le_sum fun i hi ↦ hshape_le i (Finset.mem_filter.mp hi).2
      _ = (Iact.card : ℝ) * Kφ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hIcard] at h1
  have h2 : ((X.filter fun z ↦ dX x z < δ).card : ℝ) * Kφ ≤
      (1 + M.L₂ / M.L₁ * R * c) ^ s * Kφ := mul_le_mul_of_nonneg_right hcard_le hKφ
  linarith

/-- Uniform MLS Lebesgue constant bound in terms of `M.mlsStabilityConst φ c R`. -/
theorem one_add_mlsLebesgueConst_le (hd : IsMetricDist dX) {φ : ℝ → ℝ} (hφ : IsRadialMLSProfile φ)
    {R c : ℝ} (hR : M.minRadiusFactor ≤ R) (hc : 1 ≤ c) {X : Finset α} (hcard : 2 ≤ X.card)
    (hh_pos : 0 < fillDistWith dX (X : Set α) Set.univ)
    (hh_le : fillDistWith dX (X : Set α) Set.univ ≤ M.maxFillDist R)
    (hqu : fillDistWith dX (X : Set α) Set.univ / sepRadiusWith dX (X : Set α) ≤ c) (x : α) :
    let δ := R * fillDistWith dX (X : Set α) Set.univ
    1 + mlsLebesgueConst (fun i : X ↦ radialWeightWith dX φ δ x i.1) Subtype.val (G x) x ≤
      M.mlsStabilityConst φ c R := by
  dsimp only
  have hraw := M.one_add_mlsLebesgueConst_le_raw hd hφ hR hc hcard hh_pos hh_le hqu x
  dsimp only at hraw
  rw [mlsStabilityConst_def]
  have hnn : 0 ≤ 1 + mlsLebesgueConst
      (fun i : X ↦ radialWeightWith dX φ (R * fillDistWith dX (X : Set α) Set.univ) x i.1)
      Subtype.val (G x) x := by
    linarith [mlsLebesgueConst_nonneg
      (fun i : X ↦ radialWeightWith dX φ (R * fillDistWith dX (X : Set α) Set.univ) x i.1)
      Subtype.val (G x) x]
  exact hraw.trans (le_mul_of_one_le_right (hnn.trans hraw) (le_max_left 1 _))

private lemma bddAbove_ansatz_on_ball (hd : IsMetricDist dX) {δ : ℝ}
    (hδ_le : δ ≤ M.r₀ / 2) (x : α) {g : α → ℂ} (hg : g ∈ G x) :
    BddAbove ((fun u ↦ ‖g u‖) '' forwardOpenBall dX x δ) := by
  obtain ⟨p, hp, hgp⟩ := M.ansatz_to_poly x g hg
  have hp_cont := continuous_norm.comp (continuous_of_mem_complexEuclideanPolySubspace hp)
  obtain ⟨Mp, hMp⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin s))
    (M.L₂ * max δ 0)).image hp_cont).bddAbove
  refine ⟨M.Cω * Mp, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  dsimp only
  have hδ0 : 0 ≤ max δ 0 := le_max_right _ _
  have hur : u ∈ forwardOpenBall dX x M.r₀ := by
    rw [mem_forwardOpenBall] at hu ⊢; linarith [M.hr₀]
  rw [hgp u hur, norm_mul]
  have hw_le := (M.weightFactor_bounds x u hur).2
  have hcu : M.chart x u ∈ Metric.closedBall 0 (M.L₂ * max δ 0) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (M.norm_chart_le hd hur).trans
      (mul_le_mul_of_nonneg_left ((mem_forwardOpenBall.mp hu).le.trans (le_max_left _ _))
        (M.hL₁.trans_le M.hL₁₂).le)
  exact mul_le_mul hw_le (hMp ⟨M.chart x u, hcu, rfl⟩) (norm_nonneg _)
    (M.hcω.le.trans M.hcCω)

private lemma radial_local_setup (hd : IsMetricDist dX) {φ : ℝ → ℝ} (hφ : IsRadialMLSProfile φ)
    {R : ℝ} (hR : M.minRadiusFactor ≤ R) {X : Finset α} (hcard : 2 ≤ X.card)
    (hh_pos : 0 < fillDistWith dX (X : Set α) Set.univ)
    (hh_le : fillDistWith dX (X : Set α) Set.univ ≤ M.maxFillDist R) (x : α) :
    let δ := R * fillDistWith dX (X : Set α) Set.univ
    0 < δ ∧ δ ≤ M.r₀ / 2 ∧
      (∀ i : X, 0 ≤ radialWeightWith dX φ δ x i.1) ∧
      IsMLSUnisolvent (fun i : X ↦ radialWeightWith dX φ δ x i.1) Subtype.val (G x) ∧
      x ∈ forwardOpenBall dX x δ := by
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hδ_pos, hδ_le⟩ := M.radius_pos_and_le_half_r₀ hR hh_pos hh_le
  refine ⟨hδ_pos, hδ_le, fun i ↦ radialWeightWith_nonneg hd hφ hδ_pos x i.1,
    M.isMLSUnisolvent_radial hd hφ hR hXne hh_pos hh_le x, ?_⟩
  rw [mem_forwardOpenBall, hd.isWeakMetric.self]
  exact hδ_pos

/-- Elementwise local MLS quasi-optimality bound: for any `g ∈ G x` and `f` with bounded residual
on `forwardOpenBall dX x δ`, the MLS approximation error at `x` is bounded by
`M.mlsStabilityConst φ c R * sSup ((fun u ↦ ‖f u - g u‖) '' forwardOpenBall dX x δ)`. -/
theorem norm_mlsEval_sub_le (hd : IsMetricDist dX) {φ : ℝ → ℝ} (hφ : IsRadialMLSProfile φ)
    {R c : ℝ} (hR : M.minRadiusFactor ≤ R) (hc : 1 ≤ c) {X : Finset α} (hcard : 2 ≤ X.card)
    (hh_pos : 0 < fillDistWith dX (X : Set α) Set.univ)
    (hh_le : fillDistWith dX (X : Set α) Set.univ ≤ M.maxFillDist R)
    (hqu : fillDistWith dX (X : Set α) Set.univ / sepRadiusWith dX (X : Set α) ≤ c)
    {f : α → ℂ} (x : α) {g : α → ℂ} (hg : g ∈ G x)
    (hbdd : BddAbove ((fun u ↦ ‖f u - g u‖) '' forwardOpenBall dX x
      (R * fillDistWith dX (X : Set α) Set.univ))) :
    let δ := R * fillDistWith dX (X : Set α) Set.univ
    ‖mlsEval (fun z (i : X) ↦ radialWeightWith dX φ δ z i.1) Subtype.val G
        (fun i : X ↦ f i.1) x - f x‖ ≤
      M.mlsStabilityConst φ c R * sSup ((fun u ↦ ‖f u - g u‖) '' forwardOpenBall dX x δ) := by
  dsimp only
  set δ := R * fillDistWith dX (X : Set α) Set.univ
  obtain ⟨hδ_pos, _, hw, huni, hx_mem⟩ :=
    M.radial_local_setup hd hφ hR hcard hh_pos hh_le x
  have hsup_nn : 0 ≤ sSup ((fun u ↦ ‖f u - g u‖) '' forwardOpenBall dX x δ) :=
    (norm_nonneg _).trans (le_csSup hbdd ⟨x, hx_mem, rfl⟩)
  rw [norm_sub_rev]
  refine (norm_sub_mlsEval_le hw huni f hg (le_csSup hbdd ⟨x, hx_mem, rfl⟩) fun i hwi ↦ ?_).trans
    (mul_le_mul_of_nonneg_right
      (M.one_add_mlsLebesgueConst_le hd hφ hR hc hcard hh_pos hh_le hqu x) hsup_nn)
  have hpos : 0 < radialWeightWith dX φ δ x i.1 := lt_of_le_of_ne (hw i) (Ne.symm hwi)
  exact le_csSup hbdd ⟨i.1, (radialWeightWith_pos_iff hd hφ hδ_pos x i.1).mp hpos, rfl⟩

/-- Infimum-form local MLS quasi-optimality bound: for any `f : α → ℂ` bounded on
`forwardOpenBall dX x δ`, the MLS error at `x` is bounded by `M.mlsStabilityConst φ c R` times
the best uniform approximation error from `G x` on `forwardOpenBall dX x δ`. -/
theorem norm_mlsEval_sub_le_sInf (hd : IsMetricDist dX) {φ : ℝ → ℝ} (hφ : IsRadialMLSProfile φ)
    {R c : ℝ} (hR : M.minRadiusFactor ≤ R) (hc : 1 ≤ c) {X : Finset α} (hcard : 2 ≤ X.card)
    (hh_pos : 0 < fillDistWith dX (X : Set α) Set.univ)
    (hh_le : fillDistWith dX (X : Set α) Set.univ ≤ M.maxFillDist R)
    (hqu : fillDistWith dX (X : Set α) Set.univ / sepRadiusWith dX (X : Set α) ≤ c)
    {f : α → ℂ} (x : α)
    (hf : BddAbove ((fun u ↦ ‖f u‖) '' forwardOpenBall dX x
      (R * fillDistWith dX (X : Set α) Set.univ))) :
    let δ := R * fillDistWith dX (X : Set α) Set.univ
    ‖mlsEval (fun z (i : X) ↦ radialWeightWith dX φ δ z i.1) Subtype.val G
        (fun i : X ↦ f i.1) x - f x‖ ≤
      M.mlsStabilityConst φ c R *
        sInf ((fun g : α → ℂ ↦ sSup ((fun u ↦ ‖f u - g u‖) '' forwardOpenBall dX x δ)) ''
          (G x : Set (α → ℂ))) := by
  dsimp only
  set δ := R * fillDistWith dX (X : Set α) Set.univ
  obtain ⟨hδ_pos, hδ_le, hw, huni, hx_mem⟩ :=
    M.radial_local_setup hd hφ hR hcard hh_pos hh_le x
  obtain ⟨Bf, hBf⟩ := hf
  have hbdd : ∀ g ∈ G x, BddAbove ((fun u ↦ ‖f u - g u‖) '' forwardOpenBall dX x δ) :=
    fun g hg ↦ by
      obtain ⟨Bg, hBg⟩ := M.bddAbove_ansatz_on_ball hd hδ_le x hg
      refine ⟨Bf + Bg, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (norm_sub_le _ _).trans (add_le_add (hBf ⟨u, hu, rfl⟩) (hBg ⟨u, hu, rfl⟩))
  have hinf_nn : 0 ≤ sInf ((fun g : α → ℂ ↦
      sSup ((fun u ↦ ‖f u - g u‖) '' forwardOpenBall dX x δ)) '' (G x : Set (α → ℂ))) := by
    refine Real.sInf_nonneg ?_
    rintro _ ⟨g, hg, rfl⟩
    exact (norm_nonneg _).trans (le_csSup (hbdd g hg) ⟨x, hx_mem, rfl⟩)
  rw [norm_sub_rev]
  refine (norm_sub_mlsEval_le_sInf hw huni hx_mem (fun i hwi ↦ ?_) hbdd).trans
    (mul_le_mul_of_nonneg_right
      (M.one_add_mlsLebesgueConst_le hd hφ hR hc hcard hh_pos hh_le hqu x) hinf_nn)
  exact (radialWeightWith_pos_iff hd hφ hδ_pos x i.1).mp (lt_of_le_of_ne (hw i) (Ne.symm hwi))

private lemma bddAbove_iteratedFDeriv_ball {k : ℕ}
    {a : EuclideanSpace ℝ (Fin s)} {r : ℝ} {U : Set (EuclideanSpace ℝ (Fin s))}
    (hU : IsOpen U) (hsub : Metric.closedBall a r ⊆ U) {q : EuclideanSpace ℝ (Fin s) → ℝ}
    (hq : ContDiffOn ℝ k q U) (w : Fin k → Fin s) :
    BddAbove ((fun z ↦ |iteratedFDeriv ℝ k q z (fun i ↦ EuclideanSpace.single (w i) 1)|) ''
      Metric.ball a r) := by
  have hfd : ContinuousOn (iteratedFDeriv ℝ k q) (Metric.closedBall a r) := fun z hz ↦
    ((hq.contDiffAt (hU.mem_nhds (hsub hz))).iteratedFDeriv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  exact ((isCompact_closedBall a r).image_of_continuousOn
    (Continuous.comp_continuousOn continuous_abs (hfd.eval_const _))).bddAbove.mono
    (Set.image_mono Metric.ball_subset_closedBall)

/-- Global $O(h_X^{K+1})$ MLS error bound for smooth functions: if the real and imaginary parts of
`M.reducedPullback f x` are $C^{K+1}$ on an open neighborhood of
`Metric.closedBall 0 (M.L₂ * M.r₀ / 2)` with $(K+1)$-st coordinate derivative seminorms on
`Metric.ball 0 (M.L₂ * M.r₀ / 2)` bounded by `Mf`, then the MLS error at `x` is bounded by
`M.smoothErrorConst Mf * M.mlsStabilityConst φ c R * h_X ^ (K + 1)`. -/
theorem norm_mlsEval_sub_le_pow_fillDist (hd : IsMetricDist dX) {φ : ℝ → ℝ}
    (hφ : IsRadialMLSProfile φ) {R c : ℝ} (hR : M.minRadiusFactor ≤ R) (hc : 1 ≤ c)
    {X : Finset α} (hcard : 2 ≤ X.card)
    (hh_pos : 0 < fillDistWith dX (X : Set α) Set.univ)
    (hh_le : fillDistWith dX (X : Set α) Set.univ ≤ M.maxFillDist R)
    (hqu : fillDistWith dX (X : Set α) Set.univ / sepRadiusWith dX (X : Set α) ≤ c)
    {f : α → ℂ} {Mf : ℝ} {x : α}
    {U : Set (EuclideanSpace ℝ (Fin s))} (hU : IsOpen U)
    (hU_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) (M.L₂ * M.r₀ / 2) ⊆ U)
    (hre : ContDiffOn ℝ (K + 1) (fun w ↦ (M.reducedPullback f x w).re) U)
    (him : ContDiffOn ℝ (K + 1) (fun w ↦ (M.reducedPullback f x w).im) U)
    (hsem_re : Shepard.derivSeminorm (K + 1)
      (Metric.ball 0 (M.L₂ * M.r₀ / 2)) (fun w ↦ (M.reducedPullback f x w).re) ≤ Mf)
    (hsem_im : Shepard.derivSeminorm (K + 1)
      (Metric.ball 0 (M.L₂ * M.r₀ / 2)) (fun w ↦ (M.reducedPullback f x w).im) ≤ Mf) :
    let δ := R * fillDistWith dX (X : Set α) Set.univ
    ‖mlsEval (fun z (i : X) ↦ radialWeightWith dX φ δ z i.1) Subtype.val G
        (fun i : X ↦ f i.1) x - f x‖ ≤
      M.smoothErrorConst Mf * M.mlsStabilityConst φ c R *
        (fillDistWith dX (X : Set α) Set.univ) ^ (K + 1) := by
  dsimp only
  set hX_val := fillDistWith dX (X : Set α) Set.univ
  set δ := R * hX_val
  have hR_pos : 0 < R := M.minRadiusFactor_pos.trans_le hR
  obtain ⟨hδ_pos, hδ_le, hw, huni, hx_mem⟩ :=
    M.radial_local_setup hd hφ hR hcard hh_pos hh_le x
  have hL₂ : 0 < M.L₂ := M.hL₁.trans_le M.hL₁₂
  let p := complexTaylorPoly K 0 (M.reducedPullback f x)
  have hp : p ∈ complexEuclideanPolySubspace s K :=
    complexTaylorPoly_mem_complexEuclideanPolySubspace K 0 (M.reducedPullback f x)
  obtain ⟨g, hg, hgp⟩ := M.poly_to_ansatz x p hp
  have hsub_δ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) (M.L₂ * δ) ⊆ U :=
    (Metric.closedBall_subset_closedBall (by nlinarith)).trans hU_sub
  have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin s)) (M.L₂ * δ) ⊆
      Metric.ball 0 (M.L₂ * M.r₀ / 2) := Metric.ball_subset_ball (by nlinarith)
  have hre_nat : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞)
      (fun w ↦ (M.reducedPullback f x w).re) U := by simpa using hre
  have him_nat : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞)
      (fun w ↦ (M.reducedPullback f x w).im) U := by simpa using him
  have hsem_re' := (Shepard.derivSeminorm_mono (K + 1) hball_sub _
    (bddAbove_iteratedFDeriv_ball hU hU_sub hre_nat)).trans hsem_re
  have hsem_im' := (Shepard.derivSeminorm_mono (K + 1) hball_sub _
    (bddAbove_iteratedFDeriv_ball hU hU_sub him_nat)).trans hsem_im
  let B := M.smoothErrorConst Mf * R ^ (K + 1) * hX_val ^ (K + 1)
  have hpt : ∀ u ∈ forwardOpenBall dX x δ, ‖f u - g u‖ ≤ B := fun u hu ↦ by
    have hur : u ∈ forwardOpenBall dX x M.r₀ := by
      rw [mem_forwardOpenBall] at hu ⊢
      linarith [M.hr₀]
    have hinv : M.invChart x (M.chart x u) = u := M.invChart_left x u hur
    have hw_ne : M.weightFactor x u ≠ 0 :=
      norm_ne_zero_iff.mp (M.hcω.trans_le (M.weightFactor_bounds x u hur).1).ne'
    have hfu : f u = M.weightFactor x u * M.reducedPullback f x (M.chart x u) := by
      rw [reducedPullback_apply, hinv, mul_div_cancel₀ _ hw_ne]
    rw [hfu, hgp u hur, ← mul_sub, norm_mul]
    have hcu : M.chart x u ∈ Metric.closedBall 0 (M.L₂ * δ) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (M.norm_chart_le hd hur).trans
        (mul_le_mul_of_nonneg_left (mem_forwardOpenBall.mp hu).le hL₂.le)
    have htay := norm_sub_complexTaylorPoly_le_closedBall (by positivity) hU hsub_δ hre him hcu
    have hCω_pos : 0 < M.Cω := M.hcω.trans_le M.hcCω
    have hraw : ‖M.weightFactor x u‖ * ‖M.reducedPullback f x (M.chart x u) - p (M.chart x u)‖ ≤
        (2 * M.Cω * (s : ℝ) ^ (K + 1) * M.L₂ ^ (K + 1) * Mf / ((K + 1).factorial : ℝ)) *
          R ^ (K + 1) * hX_val ^ (K + 1) := by
      calc ‖M.weightFactor x u‖ * ‖M.reducedPullback f x (M.chart x u) - p (M.chart x u)‖
          ≤ M.Cω * (((s : ℝ) ^ (K + 1) * (M.L₂ * δ) ^ (K + 1) / ((K + 1).factorial : ℝ)) *
              (Mf + Mf)) :=
            mul_le_mul (M.weightFactor_bounds x u hur).2
              (htay.trans (mul_le_mul_of_nonneg_left (add_le_add hsem_re' hsem_im')
                (by positivity))) (norm_nonneg _) hCω_pos.le
        _ = (2 * M.Cω * (s : ℝ) ^ (K + 1) * M.L₂ ^ (K + 1) * Mf / ((K + 1).factorial : ℝ)) *
              R ^ (K + 1) * hX_val ^ (K + 1) := by simp only [δ, mul_pow]; ring
    rw [show B = M.smoothErrorConst Mf * R ^ (K + 1) * hX_val ^ (K + 1) from rfl,
      smoothErrorConst_def]
    exact hraw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)) (by positivity))
  rw [norm_sub_rev]
  have hmls := norm_sub_mlsEval_le (w := fun z (i : X) ↦ radialWeightWith dX φ δ z i.1)
    (G := G) hw huni f hg (hpt x hx_mem) fun i hwi ↦
      hpt i.1 ((radialWeightWith_pos_iff hd hφ hδ_pos x i.1).mp
        (lt_of_le_of_ne (hw i) (Ne.symm hwi)))
  let Cleb := 1 + (1 + M.L₂ / M.L₁ * R * c) ^ s * (2 / M.cω * Real.sqrt (φ 0 / φ (1 / 2)))
  have hCleb : 1 + mlsLebesgueConst (fun i : X ↦ radialWeightWith dX φ δ x i.1) Subtype.val
      (G x) x ≤ Cleb :=
    M.one_add_mlsLebesgueConst_le_raw hd hφ hR hc hcard hh_pos hh_le hqu x
  have hCf_pos := M.smoothErrorConst_pos Mf
  have hB_nn : 0 ≤ B := by simp only [B]; positivity
  have hleb_nn := mlsLebesgueConst_nonneg
    (fun i : X ↦ radialWeightWith dX φ δ x i.1) Subtype.val (G x) x
  have hCleb_nn : 0 ≤ Cleb := by linarith
  calc ‖f x - mlsEval (fun z (i : X) ↦ radialWeightWith dX φ δ z i.1) Subtype.val G
          (fun i : X ↦ f i.1) x‖
      ≤ Cleb * B := hmls.trans (mul_le_mul_of_nonneg_right hCleb hB_nn)
    _ = M.smoothErrorConst Mf * (Cleb * R ^ (K + 1)) * hX_val ^ (K + 1) := by
        simp only [B]; ring
    _ ≤ M.smoothErrorConst Mf * (Cleb * max 1 (R ^ (K + 1))) * hX_val ^ (K + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (le_max_right 1 _) hCleb_nn) hCf_pos.le)
          (by positivity)
    _ = M.smoothErrorConst Mf * M.mlsStabilityConst φ c R * hX_val ^ (K + 1) := by
        rw [mlsStabilityConst_def]

/-- Unified MLS unisolvency, Lebesgue stability, local quasi-optimality, and global $O(h_X^{K+1})$
smooth convergence on an infinite ambient space relative to two reference points `a₀, b₀`: for
**every** nonempty finite node set `X` satisfying only
`h_X ≤ M.diamFillThreshold (dX a₀ b₀) R` and `h_X / q_X ≤ c` (which is non-vacuous whenever
`0 < dX a₀ b₀` by `diamFillThreshold_pos`), both `0 < h_X` and `2 ≤ X.card` follow automatically
without extra hypotheses. -/
theorem mls_error_bounds_of_diam [Infinite α] (hd : IsMetricDist dX)
    (hbdd : ∀ X : Finset α, BddAbove ((fun z ↦ infDistWith dX z (X : Set α)) '' Set.univ))
    {a₀ b₀ : α} {φ : ℝ → ℝ} (hφ : IsRadialMLSProfile φ)
    {R c : ℝ} (hR : M.minRadiusFactor ≤ R) (hc : 1 ≤ c)
    {X : Finset α} (hX : X.Nonempty)
    (hh_le : fillDistWith dX (X : Set α) Set.univ ≤ M.diamFillThreshold (dX a₀ b₀) R)
    (hqu : fillDistWith dX (X : Set α) Set.univ / sepRadiusWith dX (X : Set α) ≤ c) :
    let hX_val := fillDistWith dX (X : Set α) Set.univ
    let δ := R * hX_val
    (∀ x : α, IsMLSUnisolvent (fun i : X ↦ radialWeightWith dX φ δ x i.1) Subtype.val (G x)) ∧
    (∀ x : α, 1 + mlsLebesgueConst (fun i : X ↦ radialWeightWith dX φ δ x i.1) Subtype.val
      (G x) x ≤ M.mlsStabilityConst φ c R) ∧
    (∀ (f : α → ℂ) (x : α), BddAbove ((fun u ↦ ‖f u‖) '' forwardOpenBall dX x δ) →
      ‖mlsEval (fun z (i : X) ↦ radialWeightWith dX φ δ z i.1) Subtype.val G
          (fun i : X ↦ f i.1) x - f x‖ ≤
        M.mlsStabilityConst φ c R *
          sInf ((fun g : α → ℂ ↦ sSup ((fun u ↦ ‖f u - g u‖) '' forwardOpenBall dX x δ)) ''
            (G x : Set (α → ℂ)))) ∧
    (∀ (f : α → ℂ) {Mf : ℝ} (x : α) {U : Set (EuclideanSpace ℝ (Fin s))},
      IsOpen U → Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) (M.L₂ * M.r₀ / 2) ⊆ U →
      ContDiffOn ℝ (K + 1) (fun w ↦ (M.reducedPullback f x w).re) U →
      ContDiffOn ℝ (K + 1) (fun w ↦ (M.reducedPullback f x w).im) U →
      Shepard.derivSeminorm (K + 1) (Metric.ball 0 (M.L₂ * M.r₀ / 2))
        (fun w ↦ (M.reducedPullback f x w).re) ≤ Mf →
      Shepard.derivSeminorm (K + 1) (Metric.ball 0 (M.L₂ * M.r₀ / 2))
        (fun w ↦ (M.reducedPullback f x w).im) ≤ Mf →
      ‖mlsEval (fun z (i : X) ↦ radialWeightWith dX φ δ z i.1) Subtype.val G
          (fun i : X ↦ f i.1) x - f x‖ ≤
        M.smoothErrorConst Mf * M.mlsStabilityConst φ c R * hX_val ^ (K + 1)) := by
  dsimp only
  have hh_pos : 0 < fillDistWith dX (X : Set α) Set.univ :=
    fillDistWith_univ_pos_of_infinite hd hX (hbdd X)
  have hh_max : fillDistWith dX (X : Set α) Set.univ ≤ M.maxFillDist R := by
    rw [diamFillThreshold_def] at hh_le
    exact hh_le.trans (min_le_left _ _)
  have hh_diam : fillDistWith dX (X : Set α) Set.univ ≤ dX a₀ b₀ / 3 := by
    rw [diamFillThreshold_def] at hh_le
    exact hh_le.trans (min_le_right _ _)
  have hlt_ab : 2 * fillDistWith dX (X : Set α) Set.univ < dX a₀ b₀ := by linarith
  have hcard : 2 ≤ X.card :=
    card_ge_two_of_fillDistWith_lt hd hX (hbdd X) hlt_ab
  refine ⟨fun x ↦ M.isMLSUnisolvent_radial hd hφ hR hX hh_pos hh_max x,
    fun x ↦ M.one_add_mlsLebesgueConst_le hd hφ hR hc hcard hh_pos hh_max hqu x,
    fun f x hf ↦ M.norm_mlsEval_sub_le_sInf hd hφ hR hc hcard hh_pos hh_max hqu x hf,
    fun f {Mf} x {U} hU hU_sub hre him hsem_re hsem_im ↦
      M.norm_mlsEval_sub_le_pow_fillDist hd hφ hR hc hcard hh_pos hh_max hqu hU hU_sub
        hre him hsem_re hsem_im⟩

/-- Existential threshold form of `mls_error_bounds_of_diam`: on an infinite space with two
distinct points `a₀, b₀`, there exist `ρ > 0` and, for every `R ≥ ρ`, a threshold `h₀ > 0` such
that every radial cutoff profile `φ` and quasi-uniformity ratio `c ≥ 1` admit a stability constant
`C > 0` guaranteeing radial unisolvency, Lebesgue bound `1 + Λ ≤ C`, local quasi-optimality, and
global $O(h_X^{K+1})$ smooth convergence for all nonempty `X : Finset α` with `h_X ≤ h₀` and
`h_X / q_X ≤ c`. -/
theorem exists_mls_error_bounds [Infinite α] (hd : IsMetricDist dX)
    (hbdd : ∀ X : Finset α, BddAbove ((fun z ↦ infDistWith dX z (X : Set α)) '' Set.univ))
    {a₀ b₀ : α} (hab : 0 < dX a₀ b₀) :
    ∃ ρ > 0, ∀ R ≥ ρ, ∃ h₀ > 0, ∀ {φ : ℝ → ℝ}, IsRadialMLSProfile φ → ∀ c ≥ 1,
      ∃ C > 0, ∀ {X : Finset α}, X.Nonempty →
        fillDistWith dX (X : Set α) Set.univ ≤ h₀ →
        fillDistWith dX (X : Set α) Set.univ / sepRadiusWith dX (X : Set α) ≤ c →
        let hX_val := fillDistWith dX (X : Set α) Set.univ
        let δ := R * hX_val
        (∀ x : α, IsMLSUnisolvent (fun i : X ↦ radialWeightWith dX φ δ x i.1) Subtype.val (G x)) ∧
        (∀ x : α, 1 + mlsLebesgueConst (fun i : X ↦ radialWeightWith dX φ δ x i.1) Subtype.val
          (G x) x ≤ C) ∧
        (∀ (f : α → ℂ) (x : α), BddAbove ((fun u ↦ ‖f u‖) '' forwardOpenBall dX x δ) →
          ‖mlsEval (fun z (i : X) ↦ radialWeightWith dX φ δ z i.1) Subtype.val G
              (fun i : X ↦ f i.1) x - f x‖ ≤
            C * sInf ((fun g : α → ℂ ↦
              sSup ((fun u ↦ ‖f u - g u‖) '' forwardOpenBall dX x δ)) ''
              (G x : Set (α → ℂ)))) ∧
        (∀ (f : α → ℂ) {Mf : ℝ} (x : α) {U : Set (EuclideanSpace ℝ (Fin s))},
          IsOpen U → Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) (M.L₂ * M.r₀ / 2) ⊆ U →
          ContDiffOn ℝ (K + 1) (fun w ↦ (M.reducedPullback f x w).re) U →
          ContDiffOn ℝ (K + 1) (fun w ↦ (M.reducedPullback f x w).im) U →
          Shepard.derivSeminorm (K + 1) (Metric.ball 0 (M.L₂ * M.r₀ / 2))
            (fun w ↦ (M.reducedPullback f x w).re) ≤ Mf →
          Shepard.derivSeminorm (K + 1) (Metric.ball 0 (M.L₂ * M.r₀ / 2))
            (fun w ↦ (M.reducedPullback f x w).im) ≤ Mf →
          ‖mlsEval (fun z (i : X) ↦ radialWeightWith dX φ δ z i.1) Subtype.val G
              (fun i : X ↦ f i.1) x - f x‖ ≤
            M.smoothErrorConst Mf * C * hX_val ^ (K + 1)) := by
  refine ⟨M.minRadiusFactor, M.minRadiusFactor_pos, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := M.minRadiusFactor_pos.trans_le hR
  refine ⟨M.diamFillThreshold (dX a₀ b₀) R, M.diamFillThreshold_pos hab hR_pos,
    fun {φ} hφ c hc ↦ ⟨M.mlsStabilityConst φ c R, M.mlsStabilityConst_pos hφ hc hR_pos,
      fun hX hh_le hqu ↦ M.mls_error_bounds_of_diam hd hbdd hφ hR hc hX hh_le hqu⟩⟩

end ChartTheory

end LocalMLSChart

/-! ### 3. Global Euclidean instantiation and small-radius failure benchmark -/

/-- Canonical global `LocalMLSChart` on `EuclideanSpace ℝ (Fin s)` for the constant polynomial
ansatz family `fun _ ↦ complexEuclideanPolySubspace s K` with unit chart parameters
`r₀ = L₁ = L₂ = cω = Cω = 1`, `chart x u = u - x`, `invChart x w = x + w`, and
`weightFactor _ _ = 1`. -/
def euclideanLocalMLSChart (s K : ℕ) :
    LocalMLSChart dist s K (fun _ ↦ complexEuclideanPolySubspace s K) where
  r₀ := 1
  L₁ := 1
  L₂ := 1
  cω := 1
  Cω := 1
  chart x u := u - x
  invChart x w := x + w
  weightFactor _ _ := 1
  hr₀ := zero_lt_one
  hL₁ := zero_lt_one
  hL₁₂ := le_rfl
  hcω := zero_lt_one
  hcCω := le_rfl
  chart_self x := sub_self x
  biLip x u _ v _ := by
    have hsub : (u - x) - (v - x) = u - v := by abel
    rw [hsub, ← dist_eq_norm, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  invChart_zero x := add_zero x
  invChart_left x u _ := add_sub_cancel x u
  chart_invChart x w _ := by
    refine ⟨add_sub_cancel_left x w, ?_⟩
    rw [dist_eq_norm, show x - (x + w) = -w by abel, norm_neg, div_one]
  weightFactor_self _ := rfl
  weightFactor_bounds _ _ _ := by simp
  ansatz_to_poly x g hg := by
    refine ⟨fun w ↦ g (x + w), ?_, fun u _ ↦ by simp [add_sub_cancel]⟩
    simpa [one_smul] using affine_mem_complexEuclideanPolySubspace hg x 1
  poly_to_ansatz x p hp := by
    refine ⟨fun u ↦ p (u - x), ?_, fun u _ ↦ by simp⟩
    convert affine_mem_complexEuclideanPolySubspace hp (-x) 1 using 1
    ext u; simp [sub_eq_add_neg, add_comm]
  ansatz_eq_zero_of_ball x g hg hvan := by
    refine eq_zero_of_eq_zero_on_closedBall hg (x₀ := x) (r := 1 / 2) (by norm_num)
      fun u hu ↦ hvan u ?_
    rw [mem_forwardOpenBall, dist_comm]
    rw [Metric.mem_closedBall] at hu
    linarith

@[simp]
theorem euclideanLocalMLSChart_r₀ (s K : ℕ) : (euclideanLocalMLSChart s K).r₀ = 1 := by rfl

@[simp]
theorem euclideanLocalMLSChart_L₁ (s K : ℕ) : (euclideanLocalMLSChart s K).L₁ = 1 := by rfl

@[simp]
theorem euclideanLocalMLSChart_L₂ (s K : ℕ) : (euclideanLocalMLSChart s K).L₂ = 1 := by rfl

@[simp]
theorem euclideanLocalMLSChart_cω (s K : ℕ) : (euclideanLocalMLSChart s K).cω = 1 := by rfl

@[simp]
theorem euclideanLocalMLSChart_Cω (s K : ℕ) : (euclideanLocalMLSChart s K).Cω = 1 := by rfl

@[simp]
theorem euclideanLocalMLSChart_chart (s K : ℕ) (x u : EuclideanSpace ℝ (Fin s)) :
    (euclideanLocalMLSChart s K).chart x u = u - x := by rfl

@[simp]
theorem euclideanLocalMLSChart_invChart (s K : ℕ) (x w : EuclideanSpace ℝ (Fin s)) :
    (euclideanLocalMLSChart s K).invChart x w = x + w := by rfl

@[simp]
theorem euclideanLocalMLSChart_weightFactor (s K : ℕ) (x u : EuclideanSpace ℝ (Fin s)) :
    (euclideanLocalMLSChart s K).weightFactor x u = 1 := by rfl

/-- Hypothesis-sharpness witness on `Fin 1`: for any radial MLS cutoff profile `φ`, choosing the
support radius `δ = 1` strictly smaller than the node spacing on the two-node configuration
`{0, 2 e₀} ⊂ ℝ¹` at evaluation center `x = 0` leaves only `{0}` active (`φ 2 = 0`), destroying
discrete unisolvency for `complexEuclideanPolySubspace 1 1`. -/
theorem not_isMLSUnisolvent_radial_small_radius_fin_one {φ : ℝ → ℝ}
    (hφ : IsRadialMLSProfile φ) :
    let X : Finset (EuclideanSpace ℝ (Fin 1)) := {0, EuclideanSpace.single 0 2}
    ¬ IsMLSUnisolvent
      (fun i : X ↦ radialWeightWith dist φ 1 0 i.1)
      Subtype.val
      (complexEuclideanPolySubspace 1 1) := by
  dsimp only
  let e₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  intro huni
  let g : EuclideanSpace ℝ (Fin 1) → ℂ := fun u ↦ (u 0 : ℂ)
  have hg : g ∈ complexEuclideanPolySubspace 1 1 := by
    rw [mem_complexEuclideanPolySubspace_iff]
    refine ⟨?_, ?_⟩
    · have hmem : RadialBasis.euclideanMonomial 1 (fun _ ↦ 1) ∈
          RadialBasis.euclideanPolySubspace 1 1 :=
        RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by simp)
      convert hmem using 1
      ext u; simp [g, RadialBasis.euclideanMonomial_def]
    · have hz : (fun u : EuclideanSpace ℝ (Fin 1) ↦ (g u).im) = 0 := by ext u; simp [g]
      rw [hz]; exact (RadialBasis.euclideanPolySubspace 1 1).zero_mem
  have hg0 := huni.eq_zero hg fun i hwi ↦ by
    have hi : i.1 = 0 ∨ i.1 = e₂ := by
      have hm := i.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm
    rcases hi with h0 | he2
    · simp [g, h0]
    · exfalso
      apply hwi
      rw [he2, radialWeightWith_def, dist_zero_left, div_one]
      have hnorm : ‖e₂‖ = 2 := by
        rw [EuclideanSpace.norm_eq]
        simp [e₂, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hnorm]
      exact hφ.eq_zero_of_one_le (by norm_num)
  have h1 : g (EuclideanSpace.single 0 1) = 0 := congrFun hg0 (EuclideanSpace.single 0 1)
  have h1' : g (EuclideanSpace.single 0 1) = 1 := by simp [g]
  rw [h1'] at h1
  exact one_ne_zero h1

end PaperLib.MovingLeastSquares

end
