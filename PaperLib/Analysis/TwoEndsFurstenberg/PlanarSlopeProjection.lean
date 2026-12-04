module

public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
public import PaperLib.MeasureTheory.Geometric.AhlforsRegular
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Planar Slope Projections, Frostman--Ahlfors Bridges, and Projection Sharpness Witnesses

Standard Lean axioms for discretized planar projection theorems in `EuclideanSpace ℝ (Fin 2)`:

- **Planar slope projections and the Kaufman exponent**:
  - `Metric.planarSlopeProj`: the planar slope-projection functional
    $\pi_\theta(x_0, x_1) = x_0 + \theta x_1$ on `EuclideanSpace ℝ (Fin 2)`, with continuity,
    measurability, $\sqrt{1 + \theta^2}$-Lipschitz continuity, and anisotropic scaling
    `Metric.planarAnisotropicScale` / `Metric.planarAnisotropicScaleHomeomorph`.
  - `Metric.kaufmanProjDim`: the sharp Kaufman--Marstrand--Ren--Wang projection exponent
    $d_{\mathrm{K}}(s, \tau) = \min((s + \tau) / 2, \min(s, 1))$ with positivity and regime
    identities.
  - `Metric.externalCoveringNumber_smul_eq` and `Metric.coveringNumber_smul_eq`: exact dilation
    invariance of external and internal covering numbers on real seminormed spaces.
- **Frostman and Ahlfors regularity bridges**:
  - `MeasureTheory.measure_closedBall_le_of_measure_ball_le`,
    `MeasureTheory.isFrostmanMeasure_of_closedBall_le_on`,
    `MeasureTheory.isFrostmanMeasure_of_support_subset`, and
    `MeasureTheory.IsFrostmanMeasure.mono_exp_unit`: open-to-closed and support-to-ambient
    Frostman extension and unit-scale exponent monotonicity.
  - `MeasureTheory.one_le_mul_diam_support_rpow`,
    `MeasureTheory.inv_rpow_le_diam_support`,
    `MeasureTheory.isAhlforsRegularUpTo_of_diam_support_pos`, and
    `MeasureTheory.isFrostmanMeasure_of_diam_support_pos`: uniform positive scale horizon
    $R_0 = c_2^{-1/s}$ and global $(s, 2^s c_2, 1)$-Frostman upgrade for probability measures
    with bounded positive-diameter support satisfying Ahlfors bounds up to $\mathrm{diam}(K)$.
  - `MeasureTheory.IsFrostmanMeasure.map_planarAnisotropicScale`,
    `MeasureTheory.IsFrostmanMeasure.map_div_const_real`, and
    `MeasureTheory.IsAhlforsRegularUpTo.map_planarAnisotropicScale`: anisotropic bi-Lipschitz
    rescaling bridges from $\overline{B}(0, R)$ to $\overline{B}(0, 1)$.
- **Endpoint base case, joint witness, and hypothesis-sharpness counterexamples (under standard Lean
  axioms)**:
  - `MeasureTheory.exists_le_externalCoveringNumber_planarSlopeProj_of_min_le`: unconditional
    endpoint base case for $\eta \ge \min(s, 1)$ and $\delta \in (0, 1]$.
  - `MeasureTheory.planarRayMeasure`: isometric pushforward of normalized Lebesgue measure on
    $[0, 1/2]$ along any unit vector $u \in \mathbb{R}^2$, yielding the horizontal-segment joint
    intended-domain witness (`MeasureTheory.horizSegmentMeasure`), Dirac atom non-atomicity
    sharpness (`MeasureTheory.coveringNumber_planarSlopeProj_dirac`,
    `MeasureTheory.not_isAhlforsRegularUpTo_dirac_of_pos`), vertical-segment $\tau > 0$ sharpness
    (`MeasureTheory.vertSegment_direction_sharpness`), and tilted-segment bounded-slope sharpness
    (`MeasureTheory.tiltedSegment_unbounded_slope_sharpness`).

## Main declarations

- `Metric.planarSlopeProj`, `Metric.planarAnisotropicScale`,
  `Metric.planarAnisotropicScaleHomeomorph`, `Metric.kaufmanProjDim`
- `Metric.externalCoveringNumber_smul_eq`, `Metric.coveringNumber_smul_eq`
- `MeasureTheory.measure_closedBall_le_of_measure_ball_le`,
  `MeasureTheory.isFrostmanMeasure_of_closedBall_le_on`,
  `MeasureTheory.isFrostmanMeasure_of_support_subset`,
  `MeasureTheory.IsFrostmanMeasure.mono_exp_unit`
- `MeasureTheory.one_le_mul_diam_support_rpow`,
  `MeasureTheory.inv_rpow_le_diam_support`,
  `MeasureTheory.isAhlforsRegularUpTo_of_diam_support_pos`,
  `MeasureTheory.isFrostmanMeasure_of_diam_support_pos`
- `MeasureTheory.IsFrostmanMeasure.map_planarAnisotropicScale`,
  `MeasureTheory.IsFrostmanMeasure.map_div_const_real`,
  `MeasureTheory.IsAhlforsRegularUpTo.map_planarAnisotropicScale`
- `MeasureTheory.exists_le_externalCoveringNumber_planarSlopeProj_of_min_le`,
  `MeasureTheory.planarRayMeasure`, `MeasureTheory.horizSegmentMeasure`,
  `MeasureTheory.horizSegment_joint_witness`,
  `MeasureTheory.coveringNumber_planarSlopeProj_dirac`,
  `MeasureTheory.not_isAhlforsRegularUpTo_dirac_of_pos`,
  `MeasureTheory.vertSegment_direction_sharpness`,
  `MeasureTheory.tiltedSegment_unbounded_slope_sharpness`
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace

namespace Metric

/-! ### 1. Planar slope projections, Kaufman exponent, and covering-number dilation -/

section PlanarSlopeProj

private lemma norm_sq_plane (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma dist_sq_plane (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane]; rfl

/-- The planar slope projection $\pi_\theta(x_0, x_1) = x_0 + \theta x_1$ on
`EuclideanSpace ℝ (Fin 2)` for slope parameter $\theta \in \mathbb{R}$. -/
def planarSlopeProj (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 + θ * p 1

/-- Definitional unfolding of `Metric.planarSlopeProj`. -/
lemma planarSlopeProj_def (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarSlopeProj θ p = p 0 + θ * p 1 := rfl

/-- Pointwise evaluation of `Metric.planarSlopeProj`. -/
@[simp, grind =]
lemma planarSlopeProj_apply (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarSlopeProj θ p = p 0 + θ * p 1 := rfl

/-- `Metric.planarSlopeProj` maps the origin to $0$. -/
lemma planarSlopeProj_zero_right (θ : ℝ) : planarSlopeProj θ 0 = 0 := by
  simp [planarSlopeProj_apply]

/-- At slope $\theta = 0$, `Metric.planarSlopeProj` extracts the first coordinate. -/
lemma planarSlopeProj_zero_left (p : EuclideanSpace ℝ (Fin 2)) :
    planarSlopeProj 0 p = p 0 := by
  simp [planarSlopeProj_apply]

/-- Additivity of `Metric.planarSlopeProj θ`. -/
lemma planarSlopeProj_add (θ : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    planarSlopeProj θ (p + q) = planarSlopeProj θ p + planarSlopeProj θ q := by
  simp only [planarSlopeProj_apply, PiLp.add_apply]; ring

/-- Real scalar homogeneity of `Metric.planarSlopeProj θ`. -/
lemma planarSlopeProj_smul (θ c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarSlopeProj θ (c • p) = c * planarSlopeProj θ p := by
  simp only [planarSlopeProj_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Continuity of `Metric.planarSlopeProj θ`. -/
@[fun_prop]
lemma continuous_planarSlopeProj (θ : ℝ) : Continuous (planarSlopeProj θ) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).add
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

/-- Borel measurability of `Metric.planarSlopeProj θ`. -/
@[fun_prop]
lemma measurable_planarSlopeProj (θ : ℝ) : Measurable (planarSlopeProj θ) :=
  (continuous_planarSlopeProj θ).measurable

/-- Cauchy--Schwarz distance bound $|\pi_\theta(p) - \pi_\theta(q)| \le
\sqrt{1 + \theta^2}\,\mathrm{dist}(p, q)$. -/
theorem dist_planarSlopeProj_le (θ : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (planarSlopeProj θ p) (planarSlopeProj θ q) ≤ √(1 + θ ^ 2) * dist p q := by
  rw [Real.dist_eq, planarSlopeProj_apply, planarSlopeProj_apply]
  have hsq : ((p 0 + θ * p 1) - (q 0 + θ * q 1)) ^ 2 ≤
      (√(1 + θ ^ 2) * dist p q) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), dist_sq_plane]
    nlinarith [sq_nonneg (θ * (p 0 - q 0) - (p 1 - q 1))]
  have hrhs : 0 ≤ √(1 + θ ^ 2) * dist p q := by positivity
  nlinarith [sq_abs ((p 0 + θ * p 1) - (q 0 + θ * q 1)),
    abs_nonneg ((p 0 + θ * p 1) - (q 0 + θ * q 1))]

/-- `Metric.planarSlopeProj θ` is $\sqrt{1 + \theta^2}$-Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_planarSlopeProj (θ : ℝ) :
    LipschitzWith (Real.toNNReal √(1 + θ ^ 2)) (planarSlopeProj θ) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [Real.coe_toNNReal _ (by positivity)]
    exact dist_planarSlopeProj_le θ p q

/-- The planar anisotropic scaling map $\Phi_S(x_0, x_1) = (x_0 / S^2, x_1 / S)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarAnisotropicScale (S : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0 / S ^ 2, p 1 / S]

/-- Definitional unfolding of `Metric.planarAnisotropicScale`. -/
lemma planarAnisotropicScale_def (S : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarAnisotropicScale S p =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0 / S ^ 2, p 1 / S] := rfl

/-- First coordinate of `Metric.planarAnisotropicScale S p`. -/
@[simp]
lemma planarAnisotropicScale_apply_zero (S : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarAnisotropicScale S p 0 = p 0 / S ^ 2 := rfl

/-- Second coordinate of `Metric.planarAnisotropicScale S p`. -/
@[simp]
lemma planarAnisotropicScale_apply_one (S : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarAnisotropicScale S p 1 = p 1 / S := rfl

/-- Continuity of `Metric.planarAnisotropicScale S`. -/
@[fun_prop]
lemma continuous_planarAnisotropicScale (S : ℝ) : Continuous (planarAnisotropicScale S) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).div_const (S ^ 2)
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).div_const S

/-- For $S \neq 0$, `Metric.planarAnisotropicScale S` is a homeomorphism of
`EuclideanSpace ℝ (Fin 2)` with inverse $(y_0, y_1) \mapsto (S^2 y_0, S y_1)$. -/
noncomputable def planarAnisotropicScaleHomeomorph {S : ℝ} (hS : S ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := planarAnisotropicScale S
  invFun q := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![S ^ 2 * q 0, S * q 1]
  left_inv p := by
    ext i
    fin_cases i
    · change S ^ 2 * (p 0 / S ^ 2) = p 0; field_simp [hS]
    · change S * (p 1 / S) = p 1; field_simp [hS]
  right_inv q := by
    ext i
    fin_cases i
    · change (S ^ 2 * q 0) / S ^ 2 = q 0; field_simp [hS]
    · change (S * q 1) / S = q 1; field_simp [hS]
  continuous_toFun := continuous_planarAnisotropicScale S
  continuous_invFun := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
    · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)

@[simp]
lemma planarAnisotropicScaleHomeomorph_apply {S : ℝ} (hS : S ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    planarAnisotropicScaleHomeomorph hS p = planarAnisotropicScale S p := rfl

@[simp]
lemma planarAnisotropicScaleHomeomorph_symm_apply_zero {S : ℝ} (hS : S ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (planarAnisotropicScaleHomeomorph hS).symm q 0 = S ^ 2 * q 0 := rfl

@[simp]
lemma planarAnisotropicScaleHomeomorph_symm_apply_one {S : ℝ} (hS : S ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (planarAnisotropicScaleHomeomorph hS).symm q 1 = S * q 1 := rfl

/-- Anisotropic scaling equivariance:
$\pi_{\theta / S}(\Phi_S(p)) = S^{-2}\,\pi_\theta(p)$ for $S \neq 0$. -/
theorem planarSlopeProj_planarAnisotropicScale {S : ℝ} (hS : S ≠ 0) (θ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    planarSlopeProj (θ / S) (planarAnisotropicScale S p) =
      (S ^ 2)⁻¹ * planarSlopeProj θ p := by
  simp only [planarSlopeProj_apply, planarAnisotropicScale_apply_zero,
    planarAnisotropicScale_apply_one]
  field_simp [hS]

/-- Set-level anisotropic scaling equivariance:
$\pi_{\theta / S}(\Phi_S(K)) = S^{-2} \cdot \pi_\theta(K)$ for $S \neq 0$. -/
theorem image_planarSlopeProj_planarAnisotropicScale {S : ℝ} (hS : S ≠ 0) (θ : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 2))) :
    planarSlopeProj (θ / S) '' (planarAnisotropicScale S '' K) =
      (S ^ 2)⁻¹ • (planarSlopeProj θ '' K) := by
  ext y
  simp only [mem_image, Set.mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨planarSlopeProj θ p, ⟨p, hp, rfl⟩,
      (planarSlopeProj_planarAnisotropicScale hS θ p).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨planarAnisotropicScale S p, ⟨p, hp, rfl⟩,
      planarSlopeProj_planarAnisotropicScale hS θ p⟩

/-- Upper Lipschitz bound $\mathrm{dist}(\Phi_S(p), \Phi_S(q)) \le S^{-1}\,\mathrm{dist}(p, q)$
for $S \ge 1$. -/
theorem dist_planarAnisotropicScale_le {S : ℝ} (hS : 1 ≤ S)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (planarAnisotropicScale S p) (planarAnisotropicScale S q) ≤ S⁻¹ * dist p q := by
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hS2 : 1 ≤ S ^ 2 := by nlinarith
  have h0 : (p 0 / S ^ 2 - q 0 / S ^ 2) ^ 2 ≤ (p 0 - q 0) ^ 2 / S ^ 2 := by
    rw [← sub_div, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  have h1 : (p 1 / S - q 1 / S) ^ 2 = (p 1 - q 1) ^ 2 / S ^ 2 := by rw [← sub_div, div_pow]
  have hsq : dist (planarAnisotropicScale S p) (planarAnisotropicScale S q) ^ 2 ≤
      (S⁻¹ * dist p q) ^ 2 := by
    rw [dist_sq_plane, mul_pow, inv_pow, dist_sq_plane]
    simp only [planarAnisotropicScale_apply_zero, planarAnisotropicScale_apply_one]
    have hrew : (S ^ 2)⁻¹ * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) =
        (p 0 - q 0) ^ 2 / S ^ 2 + (p 1 - q 1) ^ 2 / S ^ 2 := by ring
    linarith
  nlinarith [dist_nonneg (x := planarAnisotropicScale S p) (y := planarAnisotropicScale S q),
    mul_nonneg (inv_nonneg.mpr hS0.le) (dist_nonneg (x := p) (y := q))]

/-- Lower co-Lipschitz bound $S^{-2}\,\mathrm{dist}(p, q) \le \mathrm{dist}(\Phi_S(p), \Phi_S(q))$
for $S \ge 1$. -/
theorem le_dist_planarAnisotropicScale {S : ℝ} (hS : 1 ≤ S)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (S ^ 2)⁻¹ * dist p q ≤ dist (planarAnisotropicScale S p) (planarAnisotropicScale S q) := by
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hS2 : 1 ≤ S ^ 2 := by nlinarith
  have h0 : (p 0 - q 0) ^ 2 / S ^ 4 = (p 0 / S ^ 2 - q 0 / S ^ 2) ^ 2 := by
    rw [← sub_div, div_pow]; ring
  have h1 : (p 1 - q 1) ^ 2 / S ^ 4 ≤ (p 1 / S - q 1 / S) ^ 2 := by
    rw [← sub_div, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  have hsq : ((S ^ 2)⁻¹ * dist p q) ^ 2 ≤
      dist (planarAnisotropicScale S p) (planarAnisotropicScale S q) ^ 2 := by
    rw [dist_sq_plane, mul_pow, inv_pow, dist_sq_plane]
    simp only [planarAnisotropicScale_apply_zero, planarAnisotropicScale_apply_one]
    have hrew : ((S ^ 2) ^ 2)⁻¹ * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) =
        (p 0 - q 0) ^ 2 / S ^ 4 + (p 1 - q 1) ^ 2 / S ^ 4 := by ring
    linarith
  nlinarith [dist_nonneg (x := planarAnisotropicScale S p) (y := planarAnisotropicScale S q),
    mul_nonneg (inv_nonneg.mpr (sq_nonneg S)) (dist_nonneg (x := p) (y := q))]

/-- For $1 \le S$ and $R \le S$, `Metric.planarAnisotropicScale S` maps
$\overline{B}(0, R)$ into $\overline{B}(0, 1)$. -/
lemma planarAnisotropicScale_mem_closedBall_zero_one {S R : ℝ} (hS1 : 1 ≤ S) (hRS : R ≤ S)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Metric.closedBall 0 R) :
    planarAnisotropicScale S p ∈ Metric.closedBall 0 1 := by
  have hS0 : 0 < S := zero_lt_one.trans_le hS1
  have h0 : planarAnisotropicScale S 0 = 0 := by
    ext i; fin_cases i <;> simp
  rw [Metric.mem_closedBall] at hp ⊢
  calc dist (planarAnisotropicScale S p) 0
      = dist (planarAnisotropicScale S p) (planarAnisotropicScale S 0) := by rw [h0]
    _ ≤ S⁻¹ * dist p 0 := dist_planarAnisotropicScale_le hS1 p 0
    _ ≤ S⁻¹ * S := mul_le_mul_of_nonneg_left (hp.trans hRS) (inv_nonneg.mpr hS0.le)
    _ = 1 := inv_mul_cancel₀ hS0.ne'

/-- The sharp Kaufman--Marstrand--Ren--Wang planar projection exponent
$d_{\mathrm{K}}(s, \tau) = \min((s + \tau) / 2, \min(s, 1))$. -/
noncomputable def kaufmanProjDim (s τ : ℝ) : ℝ :=
  min ((s + τ) / 2) (min s 1)

/-- Definitional unfolding of `Metric.kaufmanProjDim`. -/
lemma kaufmanProjDim_def (s τ : ℝ) :
    kaufmanProjDim s τ = min ((s + τ) / 2) (min s 1) := rfl

/-- Strict positivity of `Metric.kaufmanProjDim s τ` for $s, \tau > 0$. -/
lemma kaufmanProjDim_pos {s τ : ℝ} (hs : 0 < s) (hτ : 0 < τ) :
    0 < kaufmanProjDim s τ := by
  rw [kaufmanProjDim_def]
  exact lt_min (by linarith) (lt_min hs zero_lt_one)

/-- `Metric.kaufmanProjDim s τ` is bounded above by $\min(s, 1)$. -/
lemma kaufmanProjDim_le_min (s τ : ℝ) : kaufmanProjDim s τ ≤ min s 1 :=
  min_le_right _ _

/-- `Metric.kaufmanProjDim s τ` is bounded above by $s$. -/
lemma kaufmanProjDim_le_s (s τ : ℝ) : kaufmanProjDim s τ ≤ s :=
  (kaufmanProjDim_le_min s τ).trans (min_le_left _ _)

/-- `Metric.kaufmanProjDim s τ` is bounded above by $1$. -/
lemma kaufmanProjDim_le_one (s τ : ℝ) : kaufmanProjDim s τ ≤ 1 :=
  (kaufmanProjDim_le_min s τ).trans (min_le_right _ _)

/-- Sub-critical regime: when $s \le \tau$ and $s \le 1$, `Metric.kaufmanProjDim s τ = s`. -/
lemma kaufmanProjDim_eq_s_of_le {s τ : ℝ} (hst : s ≤ τ) (hs1 : s ≤ 1) :
    kaufmanProjDim s τ = s := by
  rw [kaufmanProjDim_def, min_eq_left hs1, min_eq_right (by linarith)]

/-- One-dimensional regime: at $s = 1$ with $\tau \le 1$,
`Metric.kaufmanProjDim 1 τ = (1 + τ) / 2`. -/
@[simp]
lemma kaufmanProjDim_one_left {τ : ℝ} (hτ : τ ≤ 1) :
    kaufmanProjDim 1 τ = (1 + τ) / 2 := by
  rw [kaufmanProjDim_def, min_self, min_eq_left (by linarith)]

/-- Super-critical regime: when $\tau \le 1$ and $2 - \tau \le s$,
`Metric.kaufmanProjDim s τ = 1`. -/
lemma kaufmanProjDim_eq_one_of_two_sub_le {s τ : ℝ} (hτ : τ ≤ 1) (hs : 2 - τ ≤ s) :
    kaufmanProjDim s τ = 1 := by
  rw [kaufmanProjDim_def, min_eq_right (by linarith : 1 ≤ s),
    min_eq_right (by linarith : 1 ≤ (s + τ) / 2)]

private lemma externalCoveringNumber_smul_le_aux {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (a δ : ℝ≥0) (A : Set E) :
    externalCoveringNumber (a * δ) ((a : ℝ) • A) ≤ externalCoveringNumber δ A := by
  let f : E → E := fun x ↦ (a : ℝ) • x
  have hf : LipschitzWith a f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_smul₀, Real.norm_of_nonneg a.coe_nonneg]
  have himg : (a : ℝ) • A = f '' A := Set.image_smul.symm
  rw [himg, externalCoveringNumber]
  exact le_iInf₂ fun C hC ↦
    (hC.image_lipschitz hf).externalCoveringNumber_le_encard.trans (Set.encard_image_le f C)

/-- Positive scalar dilation invariance of external covering numbers on any real seminormed
space: for $a > 0$, $\mathcal{N}_{a\delta}^{\mathrm{ext}}(a \cdot A) =
\mathcal{N}_\delta^{\mathrm{ext}}(A)$. -/
theorem externalCoveringNumber_smul_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ≥0} (ha : 0 < a) (δ : ℝ≥0) (A : Set E) :
    externalCoveringNumber (a * δ) ((a : ℝ) • A) = externalCoveringNumber δ A := by
  refine le_antisymm (externalCoveringNumber_smul_le_aux a δ A) ?_
  have h1 := externalCoveringNumber_smul_le_aux a⁻¹ (a * δ) ((a : ℝ) • A)
  rwa [inv_mul_cancel_left₀ ha.ne', NNReal.coe_inv, smul_smul,
    inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr ha.ne'), one_smul] at h1

private lemma coveringNumber_smul_le_aux {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (a δ : ℝ≥0) (A : Set E) :
    coveringNumber (a * δ) ((a : ℝ) • A) ≤ coveringNumber δ A := by
  let f : E → E := fun x ↦ (a : ℝ) • x
  have hf : LipschitzWith a f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_smul₀, Real.norm_of_nonneg a.coe_nonneg]
  have himg : (a : ℝ) • A = f '' A := Set.image_smul.symm
  rw [himg, coveringNumber]
  exact le_iInf₂ fun C hCA ↦ le_iInf fun hC ↦
    ((hC.image_lipschitz hf).coveringNumber_le_encard (image_mono hCA)).trans
      (Set.encard_image_le f C)

/-- Positive scalar dilation invariance of internal covering numbers on any real seminormed
space: for $a > 0$, $\mathcal{N}_{a\delta}(a \cdot A) = \mathcal{N}_\delta(A)$. -/
theorem coveringNumber_smul_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ≥0} (ha : 0 < a) (δ : ℝ≥0) (A : Set E) :
    coveringNumber (a * δ) ((a : ℝ) • A) = coveringNumber δ A := by
  refine le_antisymm (coveringNumber_smul_le_aux a δ A) ?_
  have h1 := coveringNumber_smul_le_aux a⁻¹ (a * δ) ((a : ℝ) • A)
  rwa [inv_mul_cancel_left₀ ha.ne', NNReal.coe_inv, smul_smul,
    inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr ha.ne'), one_smul] at h1

end PlanarSlopeProj

end Metric

namespace MeasureTheory

/-! ### 2. Frostman and positive-diameter Ahlfors regularity bridges -/

section FrostmanAndAhlforsBridges

/-- Outer radial approximation upgrades an open-ball Frostman bound
$\nu(B(x, r)) \le C r^\tau$ on $x \in S$, $r > 0$ to the exact-constant closed-ball bound
$\nu(\overline{B}(x, r)) \le C r^\tau$ on $x \in S$, $r > 0$. -/
theorem measure_closedBall_le_of_measure_ball_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {ν : Measure X} {S : Set X} {τ C : ℝ}
    (h : ∀ x ∈ S, ∀ r : ℝ, 0 < r → ν (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ τ)) :
    ∀ x ∈ S, ∀ r : ℝ, 0 < r → ν (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ τ) := by
  intro x hx r hr
  let t : ℕ → ℝ := fun n ↦ r + 1 / ((n : ℝ) + 1)
  have ht_tendsto : Tendsto t atTop (𝓝 r) := by
    have hzero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [t] using tendsto_const_nhds.add hzero
  have hcont : ContinuousAt (fun u : ℝ ↦ ENNReal.ofReal (C * u ^ τ)) r :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_rpow_const r τ (Or.inl hr.ne')))
  refine ge_of_tendsto (hcont.tendsto.comp ht_tendsto) (Eventually.of_forall fun n ↦ ?_)
  have hr_lt : r < t n := by dsimp [t]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  exact (measure_mono (Metric.closedBall_subset_ball hr_lt)).trans (h x hx (t n) (hr.trans hr_lt))

private lemma measure_closedBall_zero_eq_zero_of_on {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {ν : Measure X} {S : Set X} {τ C : ℝ} (hτ : 0 < τ)
    (hS : ν Sᶜ = 0)
    (h : ∀ x ∈ S, ∀ r : ℝ, 0 < r → ν (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ τ))
    (y : X) :
    ν (Metric.closedBall y 0) = 0 := by
  by_cases hne : (Metric.closedBall y 0 ∩ S).Nonempty
  · obtain ⟨x, hxy, hxS⟩ := hne
    rw [Metric.mem_closedBall] at hxy
    have hyx : dist y x = 0 := by
      rw [dist_comm]; exact le_antisymm hxy dist_nonneg
    have hsub : ∀ n : ℕ, Metric.closedBall y 0 ⊆ Metric.closedBall x (1 / ((n : ℝ) + 1)) := by
      intro n z hz
      rw [Metric.mem_closedBall] at hz ⊢
      have hzn : dist z x ≤ dist z y + dist y x := dist_triangle z y x
      linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C * (1 / ((n : ℝ) + 1)) ^ τ))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hrp : Tendsto (fun n : ℕ ↦ C * (1 / ((n : ℝ) + 1)) ^ τ) atTop (𝓝 0) := by
        simpa [Real.zero_rpow hτ.ne'] using (hdiv.rpow_const (Or.inr hτ.le)).const_mul C
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hrp
    exact nonpos_iff_eq_zero.mp <|
      ge_of_tendsto htend (Eventually.of_forall fun n ↦
        (measure_mono (hsub n)).trans (h x hxS _ (by positivity)))
  · exact measure_mono_null
      (fun z hz ↦ fun hzS ↦ hne ⟨z, hz, hzS⟩) hS

/-- Support-to-ambient Frostman extension: if $\nu(X \setminus S) = 0$, $\tau > 0$, $C \ge 0$,
$r_0 > 0$, and $\nu(\overline{B}(x, r)) \le C r^\tau$ for all $x \in S$ and $r > 0$, then
$\nu$ is a $(\tau, 2^\tau C, r_0)$-Frostman measure on $X$. -/
theorem isFrostmanMeasure_of_closedBall_le_on {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {ν : Measure X} {S : Set X} {τ C : ℝ} {r₀ : ℝ≥0}
    (hτ : 0 < τ) (hC : 0 ≤ C) (hr₀ : 0 < r₀) (hS : ν Sᶜ = 0)
    (h : ∀ x ∈ S, ∀ r : ℝ, 0 < r → ν (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ τ)) :
    IsFrostmanMeasure ν τ (ENNReal.ofReal (2 ^ τ * C)) r₀ := by
  refine isFrostmanMeasure_of_closedBall_le hr₀ ENNReal.ofReal_ne_top fun y r _ ↦ ?_
  rcases eq_zero_or_pos r with rfl | hr_pos
  · simp [measure_closedBall_zero_eq_zero_of_on hτ hS h y]
  · by_cases hne : (Metric.closedBall y (r : ℝ) ∩ S).Nonempty
    · obtain ⟨x, hxy, hxS⟩ := hne
      have hsub : Metric.closedBall y (r : ℝ) ⊆ Metric.closedBall x (2 * (r : ℝ)) := fun z hz ↦ by
        rw [Metric.mem_closedBall] at hxy hz ⊢
        have htri := dist_triangle z y x
        rw [dist_comm y x] at htri
        linarith
      have hrR : (0 : ℝ) < (r : ℝ) := hr_pos
      calc ν (Metric.closedBall y (r : ℝ))
          ≤ ν (Metric.closedBall x (2 * (r : ℝ))) := measure_mono hsub
        _ ≤ ENNReal.ofReal (C * (2 * (r : ℝ)) ^ τ) := h x hxS (2 * (r : ℝ)) (by positivity)
        _ = ENNReal.ofReal (2 ^ τ * C) * (r : ℝ≥0∞) ^ τ := by
            have hrew : C * (2 * (r : ℝ)) ^ τ = (2 ^ τ * C) * (r : ℝ) ^ τ := by
              rw [Real.mul_rpow zero_le_two hrR.le]; ring
            rw [hrew, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hrR,
              ENNReal.ofReal_coe_nnreal]
    · have hsub_compl : Metric.closedBall y (r : ℝ) ⊆ Sᶜ := fun z hz hzS ↦ hne ⟨z, hz, hzS⟩
      have hnull : ν (Metric.closedBall y (r : ℝ)) = 0 := measure_mono_null hsub_compl hS
      simp [hnull]

/-- Ambient Frostman constructor on `Set.univ`: if $\tau > 0$, $C \ge 0$, $r_0 > 0$, and
$\nu(\overline{B}(x, r)) \le C r^\tau$ for all $x \in X$ and $r > 0$, then $\nu$ is a
$(\tau, C, r_0)$-Frostman measure on $X$ with exact constant $C$. -/
theorem isFrostmanMeasure_of_closedBall_le_univ {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {ν : Measure X} {τ C : ℝ} {r₀ : ℝ≥0}
    (hτ : 0 < τ) (hC : 0 ≤ C) (hr₀ : 0 < r₀)
    (h : ∀ x : X, ∀ r : ℝ, 0 < r → ν (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ τ)) :
    IsFrostmanMeasure ν τ (ENNReal.ofReal C) r₀ := by
  refine isFrostmanMeasure_of_closedBall_le hr₀ ENNReal.ofReal_ne_top fun y r _ ↦ ?_
  rcases eq_zero_or_pos r with rfl | hr_pos
  · have h0 := measure_closedBall_zero_eq_zero_of_on (S := univ) hτ (by simp)
      (fun x _ r hr ↦ h x r hr) y
    simp [h0]
  · have hrR : (0 : ℝ) < (r : ℝ) := hr_pos
    calc ν (Metric.closedBall y (r : ℝ))
        ≤ ENNReal.ofReal (C * (r : ℝ) ^ τ) := h y (r : ℝ) hrR
      _ = ENNReal.ofReal C * (r : ℝ≥0∞) ^ τ := by
          rw [ENNReal.ofReal_mul hC, ← ENNReal.ofReal_rpow_of_pos hrR, ENNReal.ofReal_coe_nnreal]

/-- On a second-countable pseudo-metric space, if $\mathrm{supp}(\nu) \subseteq S$ and
$\nu(\overline{B}(x, r)) \le C r^\tau$ for all $x \in S$ and $r > 0$ ($\tau > 0$, $C \ge 0$,
$r_0 > 0$), then $\nu$ is a $(\tau, 2^\tau C, r_0)$-Frostman measure on $X$. -/
theorem isFrostmanMeasure_of_support_subset {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [SecondCountableTopology X] {ν : Measure X} {S : Set X} {τ C : ℝ}
    {r₀ : ℝ≥0} (hτ : 0 < τ) (hC : 0 ≤ C) (hr₀ : 0 < r₀) (hsupp : ν.support ⊆ S)
    (h : ∀ x ∈ S, ∀ r : ℝ, 0 < r → ν (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ τ)) :
    IsFrostmanMeasure ν τ (ENNReal.ofReal (2 ^ τ * C)) r₀ :=
  isFrostmanMeasure_of_closedBall_le_on hτ hC hr₀
    (measure_mono_null (compl_subset_compl.mpr hsupp) Measure.measure_compl_support) h

/-- Unit-scale Frostman exponent monotonicity: if $\nu$ is $(\tau, C, 1)$-Frostman and
$\eta \le \tau$, then $\nu$ is $(\eta, C, 1)$-Frostman. -/
theorem IsFrostmanMeasure.mono_exp_unit {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    {ν : Measure X} {τ η : ℝ} {C : ℝ≥0∞} (hν : IsFrostmanMeasure ν τ C 1) (hητ : η ≤ τ) :
    IsFrostmanMeasure ν η C 1 := by
  rw [isFrostmanMeasure_iff] at hν ⊢
  refine ⟨hν.1, hν.2.1, fun x r hr1 ↦ (hν.2.2 x r hr1).trans ?_⟩
  exact mul_le_mul_right (ENNReal.rpow_le_rpow_of_exponent_ge hr1 hητ) C

/-- If $\mu$ is a Borel probability measure on a second-countable metric space $X$ with bounded
support $K = \mathrm{supp}(\mu)$ of positive diameter $D = \mathrm{diam}(K) > 0$ satisfying
$\mu(\overline{B}(x, D)) \le c_2 D^s$ at some $x \in K$, then $1 \le c_2 D^s$. -/
theorem one_le_mul_diam_support_rpow {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {s c₂ : ℝ} (hc₂ : 0 < c₂) (hbdd : Bornology.IsBounded μ.support)
    (hdiam : 0 < Metric.diam μ.support)
    (hup : ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → r ≤ Metric.diam μ.support →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * r ^ s)) :
    1 ≤ c₂ * (Metric.diam μ.support) ^ s := by
  obtain ⟨x₀, hx₀⟩ := Measure.nonempty_support (NeZero.ne μ)
  have hsub : μ.support ⊆ Metric.closedBall x₀ (Metric.diam μ.support) := fun y hy ↦
    Metric.mem_closedBall.mpr (Metric.dist_le_diam_of_mem hbdd hy hx₀)
  have h1 : (1 : ℝ≥0∞) ≤ μ μ.support := by
    calc (1 : ℝ≥0∞)
        = μ univ := measure_univ.symm
      _ = μ (μ.support ∪ μ.supportᶜ) := by rw [union_compl_self]
      _ ≤ μ μ.support + μ μ.supportᶜ := measure_union_le _ _
      _ = μ μ.support := by simp [Measure.measure_compl_support]
  have hle : ENNReal.ofReal 1 ≤ ENNReal.ofReal (c₂ * (Metric.diam μ.support) ^ s) := by
    simpa using h1.trans ((measure_mono hsub).trans (hup x₀ hx₀ _ hdiam le_rfl))
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc₂.le (Real.rpow_nonneg hdiam.le s))).mp hle

/-- Under the hypotheses of `MeasureTheory.one_le_mul_diam_support_rpow` with $s > 0$, the
support diameter is bounded below by the $\mu$-independent threshold $c_2^{-1/s} > 0$. -/
theorem inv_rpow_le_diam_support {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {s c₂ : ℝ} (hs : 0 < s) (hc₂ : 0 < c₂) (hbdd : Bornology.IsBounded μ.support)
    (hdiam : 0 < Metric.diam μ.support)
    (hup : ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → r ≤ Metric.diam μ.support →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * r ^ s)) :
    c₂⁻¹ ^ (1 / s) ≤ Metric.diam μ.support := by
  have h1 := one_le_mul_diam_support_rpow hc₂ hbdd hdiam hup
  have hinv : c₂⁻¹ ≤ (Metric.diam μ.support) ^ s := by
    rw [inv_eq_one_div, div_le_iff₀' hc₂]
    exact h1
  calc c₂⁻¹ ^ (1 / s)
      ≤ ((Metric.diam μ.support) ^ s) ^ (1 / s) :=
        Real.rpow_le_rpow (inv_nonneg.mpr hc₂.le) hinv (by positivity)
    _ = Metric.diam μ.support := by
        rw [← Real.rpow_mul hdiam.le, mul_one_div_cancel hs.ne', Real.rpow_one]

/-- Positive-diameter probability-measure Ahlfors upgrade to fixed scale: if $\mu$ is a
probability measure on a second-countable metric space with bounded support of positive diameter
$D > 0$ satisfying $c_1 r^s \le \mu(\overline{B}(x, r)) \le c_2 r^s$ for all
$x \in \mathrm{supp}(\mu)$ and $0 < r \le D$ ($s, c_1, c_2 > 0$), then $\mu$ is Ahlfors
$(s, c_1, c_2)$-regular on $\mathrm{supp}(\mu)$ up to the $\mu$-independent scale
$R_0 = c_2^{-1/s} > 0$. -/
theorem isAhlforsRegularUpTo_of_diam_support_pos {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {s c₁ c₂ : ℝ} (hs : 0 < s) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbdd : Bornology.IsBounded μ.support) (hdiam : 0 < Metric.diam μ.support)
    (hreg : ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → r ≤ Metric.diam μ.support →
      ENNReal.ofReal (c₁ * r ^ s) ≤ μ (Metric.closedBall x r) ∧
        μ (Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * r ^ s)) :
    IsAhlforsRegularUpTo μ s c₁ c₂ (ENNReal.ofReal (c₂⁻¹ ^ (1 / s))) μ.support := by
  have hR_pos : 0 < c₂⁻¹ ^ (1 / s) := Real.rpow_pos_of_pos (inv_pos.mpr hc₂) (1 / s)
  have hR_le : c₂⁻¹ ^ (1 / s) ≤ Metric.diam μ.support :=
    inv_rpow_le_diam_support hs hc₂ hbdd hdiam fun x hx r hr0 hr ↦ (hreg x hx r hr0 hr).2
  rw [isAhlforsRegularUpTo_iff]
  refine ⟨hs.le, hc₁, hc₂, ENNReal.ofReal_pos.mpr hR_pos, fun x hx r hr0 hrR ↦ ?_⟩
  have hr_lt : r < c₂⁻¹ ^ (1 / s) := (ENNReal.ofReal_lt_ofReal_iff hR_pos).mp hrR
  have hr_diam : r ≤ Metric.diam μ.support := hr_lt.le.trans hR_le
  have hinter : μ (μ.support ∩ Metric.closedBall x r) = μ (Metric.closedBall x r) := by
    refine le_antisymm (measure_mono inter_subset_right) ?_
    calc μ (Metric.closedBall x r)
        ≤ μ (μ.support ∩ Metric.closedBall x r) + μ (μ.supportᶜ) := by
          refine (measure_mono (fun z hz ↦ ?_)).trans (measure_union_le _ _)
          by_cases hzs : z ∈ μ.support
          · exact Or.inl ⟨hzs, hz⟩
          · exact Or.inr hzs
      _ = μ (μ.support ∩ Metric.closedBall x r) := by simp [Measure.measure_compl_support]
  rw [hinter]
  exact hreg x hx r hr0 hr_diam

/-- Positive-diameter probability-measure Frostman upgrade: under the upper bound of
`MeasureTheory.one_le_mul_diam_support_rpow` with $s, c_2 > 0$, $\mu$ is globally
$(s, 2^s c_2, 1)$-Frostman on $X$. -/
theorem isFrostmanMeasure_of_diam_support_pos {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {s c₂ : ℝ} (hs : 0 < s) (hc₂ : 0 < c₂) (hbdd : Bornology.IsBounded μ.support)
    (hdiam : 0 < Metric.diam μ.support)
    (hup : ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → r ≤ Metric.diam μ.support →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * r ^ s)) :
    IsFrostmanMeasure μ s (ENNReal.ofReal (2 ^ s * c₂)) 1 := by
  have h1 := one_le_mul_diam_support_rpow hc₂ hbdd hdiam hup
  refine isFrostmanMeasure_of_support_subset hs hc₂.le zero_lt_one Subset.rfl fun x hx r hr0 ↦ ?_
  rcases le_or_gt r (Metric.diam μ.support) with hr_le | hr_gt
  · exact hup x hx r hr0 hr_le
  · have hmass : μ (Metric.closedBall x r) ≤ ENNReal.ofReal 1 := by
      calc μ (Metric.closedBall x r)
          ≤ μ univ := measure_mono (subset_univ _)
        _ = ENNReal.ofReal 1 := by simp
    refine hmass.trans (ENNReal.ofReal_le_ofReal (h1.trans ?_))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hdiam.le hr_gt.le hs.le) hc₂.le

end FrostmanAndAhlforsBridges

/-! ### 3. Anisotropic rescaling pushforward bridges on $\mathbb{R}^2$ and $\mathbb{R}$ -/

section AnisotropicRescalingBridges

/-- Upgrading the cutoff radius of an $(s, C, r_0)$-Frostman probability measure ($s \ge 0$,
$r_0 > 0$) to unit scale $1$, with constant $\max(C, r_0^{-s})$. -/
theorem IsFrostmanMeasure.scale_up_unit_of_isProbabilityMeasure {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {s : ℝ} (hs : 0 ≤ s)
    {C : ℝ≥0∞} {r₀ : ℝ≥0} (hr₀ : 0 < r₀) (hμ : IsFrostmanMeasure μ s C r₀) :
    IsFrostmanMeasure μ s (max C (((r₀⁻¹ : ℝ≥0) : ℝ≥0∞) ^ s)) 1 := by
  have hr₀_inv_top : (((r₀⁻¹ : ℝ≥0) : ℝ≥0∞) ^ s) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs ENNReal.coe_ne_top
  refine ⟨zero_lt_one, (max_lt hμ.const_ne_top.lt_top hr₀_inv_top.lt_top).ne, fun x r _ ↦ ?_⟩
  rcases le_or_gt r r₀ with hle | hgt
  · exact (hμ.measure_closedEBall_le x hle).trans
      (mul_le_mul_left (le_max_left _ _) (r ^ s))
  · calc μ (Metric.closedEBall x r)
        ≤ μ univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ = (((r₀⁻¹ : ℝ≥0) : ℝ≥0∞) ^ s) * (r₀ : ℝ≥0∞) ^ s := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hs, ← ENNReal.coe_mul,
            inv_mul_cancel₀ hr₀.ne', ENNReal.coe_one, ENNReal.one_rpow]
      _ ≤ (((r₀⁻¹ : ℝ≥0) : ℝ≥0∞) ^ s) * r ^ s :=
          mul_le_mul_right (ENNReal.rpow_le_rpow hgt.le hs) _
      _ ≤ max C (((r₀⁻¹ : ℝ≥0) : ℝ≥0∞) ^ s) * r ^ s :=
          mul_le_mul_left (le_max_right _ _) _

/-- Pushing an $(s, C, 1)$-Frostman probability measure on $\mathbb{R}^2$ forward by
`Metric.planarAnisotropicScale S` ($s \ge 0$, $S \ge 1$) produces an
$(s, S^{2s} \max(C, 1), 1)$-Frostman probability measure. -/
theorem IsFrostmanMeasure.map_planarAnisotropicScale
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ]
    {s : ℝ} {C : ℝ≥0∞} {S : ℝ} (hμ : IsFrostmanMeasure μ s C 1) (hs : 0 ≤ s) (hS : 1 ≤ S) :
    IsFrostmanMeasure (μ.map (Metric.planarAnisotropicScale S)) s
      (ENNReal.ofReal (S ^ (2 * s)) * max C 1) 1 := by
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hm : Measurable (Metric.planarAnisotropicScale S) :=
    (Metric.continuous_planarAnisotropicScale S).measurable
  let r₀ : ℝ≥0 := ⟨(S ^ 2)⁻¹, by positivity⟩
  have hr₀_val : (r₀ : ℝ) = (S ^ 2)⁻¹ := rfl
  have hr₀_pos : 0 < r₀ := by exact_mod_cast inv_pos.mpr (sq_pos_of_pos hS0)
  have hsmall : IsFrostmanMeasure (μ.map (Metric.planarAnisotropicScale S)) s
      (ENNReal.ofReal (S ^ (2 * s)) * C) r₀ := by
    refine isFrostmanMeasure_of_closedBall_le hr₀_pos
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ.const_ne_top) fun q r hr ↦ ?_
    rw [Measure.map_apply hm Metric.isClosed_closedBall.measurableSet]
    let e := Metric.planarAnisotropicScaleHomeomorph hS0.ne'
    let p : EuclideanSpace ℝ (Fin 2) := e.symm q
    have heq_q : Metric.planarAnisotropicScale S p = q := e.apply_symm_apply q
    have hpre : Metric.planarAnisotropicScale S ⁻¹' Metric.closedBall q (r : ℝ) ⊆
        Metric.closedBall p (S ^ 2 * (r : ℝ)) := fun z hz ↦ by
      rw [mem_preimage, Metric.mem_closedBall, ← heq_q] at hz
      rw [Metric.mem_closedBall]
      have hlow := Metric.le_dist_planarAnisotropicScale hS z p
      have hmul := mul_le_mul_of_nonneg_left (hlow.trans hz) (sq_nonneg S)
      rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hS0.ne'), one_mul] at hmul
    rcases eq_zero_or_pos r with rfl | hr_pos
    · calc μ (Metric.planarAnisotropicScale S ⁻¹' Metric.closedBall q (0 : ℝ≥0))
          ≤ μ (Metric.closedBall p 0) := by simpa using measure_mono hpre
        _ ≤ C * (0 : ℝ≥0∞) ^ s := by
            simpa [Metric.closedEBall_coe] using hμ.measure_closedEBall_le p zero_le_one
        _ ≤ (ENNReal.ofReal (S ^ (2 * s)) * C) * (0 : ℝ≥0∞) ^ s := by
            have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (S ^ (2 * s)) := by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hS (by positivity))
            calc C * (0 : ℝ≥0∞) ^ s = 1 * (C * (0 : ℝ≥0∞) ^ s) := (one_mul _).symm
              _ ≤ ENNReal.ofReal (S ^ (2 * s)) * (C * (0 : ℝ≥0∞) ^ s) :=
                  mul_le_mul_left h1le _
              _ = (ENNReal.ofReal (S ^ (2 * s)) * C) * (0 : ℝ≥0∞) ^ s := (mul_assoc _ _ _).symm
    · have hrR : (0 : ℝ) < (r : ℝ) := hr_pos
      let R_nn : ℝ≥0 := ⟨S ^ 2 * (r : ℝ), by positivity⟩
      have hR_val : (R_nn : ℝ) = S ^ 2 * (r : ℝ) := rfl
      have hR_le : (R_nn : ℝ≥0∞) ≤ 1 := by
        rw [ENNReal.coe_le_one_iff]
        change S ^ 2 * (r : ℝ) ≤ 1
        have hr_le : (r : ℝ) ≤ (S ^ 2)⁻¹ := hr
        exact (mul_le_mul_of_nonneg_left hr_le (sq_nonneg S)).trans_eq
          (mul_inv_cancel₀ (pow_ne_zero 2 hS0.ne'))
      calc μ (Metric.planarAnisotropicScale S ⁻¹' Metric.closedBall q (r : ℝ))
          ≤ μ (Metric.closedBall p (R_nn : ℝ)) := measure_mono hpre
        _ = μ (Metric.closedEBall p (R_nn : ℝ≥0∞)) := by rw [Metric.closedEBall_coe]
        _ ≤ C * (R_nn : ℝ≥0∞) ^ s := hμ.measure_closedEBall_le p hR_le
        _ = (ENNReal.ofReal (S ^ (2 * s)) * C) * (r : ℝ≥0∞) ^ s := by
            have hRn : (R_nn : ℝ≥0∞) = ENNReal.ofReal (S ^ 2) * (r : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_coe_nnreal, hR_val, ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_coe_nnreal]
            have hpow : (S ^ 2) ^ s = S ^ (2 * s) := by
              rw [← Real.rpow_natCast S 2, ← Real.rpow_mul hS0.le, Nat.cast_ofNat]
            rw [hRn, ENNReal.mul_rpow_of_nonneg _ _ hs,
              ENNReal.ofReal_rpow_of_pos (sq_pos_of_pos hS0), hpow, ← mul_assoc, mul_comm C]
  refine (hsmall.scale_up_unit_of_isProbabilityMeasure hs hr₀_pos).mono_const ?_
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (max_lt hμ.const_ne_top.lt_top ENNReal.one_lt_top).ne)
  have hr₀_inv_eq : (((r₀⁻¹ : ℝ≥0) : ℝ≥0∞) ^ s) = ENNReal.ofReal (S ^ (2 * s)) * 1 := by
    have hcoe : ((r₀⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (S ^ 2) := by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, hr₀_val, inv_inv]
    rw [hcoe, mul_one, ENNReal.ofReal_rpow_of_pos (sq_pos_of_pos hS0),
      ← Real.rpow_natCast S 2, ← Real.rpow_mul hS0.le, Nat.cast_ofNat]
  rw [hr₀_inv_eq]
  exact max_le (mul_le_mul_right (le_max_left C 1) _) (mul_le_mul_right (le_max_right C 1) _)

/-- Pushing a $(\tau, C, 1)$-Frostman probability measure on $\mathbb{R}$ forward by
$\theta \mapsto \theta / S$ ($\tau \ge 0$, $S \ge 1$) produces a
$(\tau, S^\tau \max(C, 1), 1)$-Frostman probability measure. -/
theorem IsFrostmanMeasure.map_div_const_real
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {τ : ℝ} {C : ℝ≥0∞} {S : ℝ}
    (hν : IsFrostmanMeasure ν τ C 1) (hτ : 0 ≤ τ) (hS : 1 ≤ S) :
    IsFrostmanMeasure (ν.map (fun θ : ℝ ↦ θ / S)) τ
      (ENNReal.ofReal (S ^ τ) * max C 1) 1 := by
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hm : Measurable (fun θ : ℝ ↦ θ / S) := (continuous_id.div_const S).measurable
  let r₀ : ℝ≥0 := ⟨S⁻¹, inv_nonneg.mpr hS0.le⟩
  have hr₀_val : (r₀ : ℝ) = S⁻¹ := rfl
  have hr₀_pos : 0 < r₀ := by exact_mod_cast inv_pos.mpr hS0
  have hsmall : IsFrostmanMeasure (ν.map (fun θ : ℝ ↦ θ / S)) τ
      (ENNReal.ofReal (S ^ τ) * C) r₀ := by
    refine isFrostmanMeasure_of_closedBall_le hr₀_pos
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν.const_ne_top) fun y r hr ↦ ?_
    rw [Measure.map_apply hm Metric.isClosed_closedBall.measurableSet]
    have hpre : (fun θ : ℝ ↦ θ / S) ⁻¹' Metric.closedBall y (r : ℝ) ⊆
        Metric.closedBall (S * y) (S * (r : ℝ)) := fun θ hθ ↦ by
      rw [mem_preimage, Metric.mem_closedBall, Real.dist_eq] at hθ
      rw [Metric.mem_closedBall, Real.dist_eq]
      have hdiff : θ - S * y = S * (θ / S - y) := by field_simp [hS0.ne']
      rw [hdiff, abs_mul, abs_of_pos hS0]
      exact mul_le_mul_of_nonneg_left hθ hS0.le
    rcases eq_zero_or_pos r with rfl | hr_pos
    · calc ν ((fun θ : ℝ ↦ θ / S) ⁻¹' Metric.closedBall y (0 : ℝ≥0))
          ≤ ν (Metric.closedBall (S * y) 0) := by simpa using measure_mono hpre
        _ ≤ C * (0 : ℝ≥0∞) ^ τ := by
            simpa [Metric.closedEBall_coe] using hν.measure_closedEBall_le (S * y) zero_le_one
        _ ≤ (ENNReal.ofReal (S ^ τ) * C) * (0 : ℝ≥0∞) ^ τ := by
            have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (S ^ τ) := by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hS hτ)
            calc C * (0 : ℝ≥0∞) ^ τ = 1 * (C * (0 : ℝ≥0∞) ^ τ) := (one_mul _).symm
              _ ≤ ENNReal.ofReal (S ^ τ) * (C * (0 : ℝ≥0∞) ^ τ) := mul_le_mul_left h1le _
              _ = (ENNReal.ofReal (S ^ τ) * C) * (0 : ℝ≥0∞) ^ τ := (mul_assoc _ _ _).symm
    · have hrR : (0 : ℝ) < (r : ℝ) := hr_pos
      let R_nn : ℝ≥0 := ⟨S * (r : ℝ), by positivity⟩
      have hR_val : (R_nn : ℝ) = S * (r : ℝ) := rfl
      have hR_le : (R_nn : ℝ≥0∞) ≤ 1 := by
        rw [ENNReal.coe_le_one_iff]
        change S * (r : ℝ) ≤ 1
        have hr_le : (r : ℝ) ≤ S⁻¹ := hr
        exact (mul_le_mul_of_nonneg_left hr_le hS0.le).trans_eq (mul_inv_cancel₀ hS0.ne')
      calc ν ((fun θ : ℝ ↦ θ / S) ⁻¹' Metric.closedBall y (r : ℝ))
          ≤ ν (Metric.closedBall (S * y) (R_nn : ℝ)) := measure_mono hpre
        _ = ν (Metric.closedEBall (S * y) (R_nn : ℝ≥0∞)) := by rw [Metric.closedEBall_coe]
        _ ≤ C * (R_nn : ℝ≥0∞) ^ τ := hν.measure_closedEBall_le (S * y) hR_le
        _ = (ENNReal.ofReal (S ^ τ) * C) * (r : ℝ≥0∞) ^ τ := by
            have hRn : (R_nn : ℝ≥0∞) = ENNReal.ofReal S * (r : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_coe_nnreal, hR_val, ENNReal.ofReal_mul hS0.le,
                ENNReal.ofReal_coe_nnreal]
            rw [hRn, ENNReal.mul_rpow_of_nonneg _ _ hτ,
              ENNReal.ofReal_rpow_of_pos hS0, ← mul_assoc, mul_comm C]
  refine (hsmall.scale_up_unit_of_isProbabilityMeasure hτ hr₀_pos).mono_const ?_
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (max_lt hν.const_ne_top.lt_top ENNReal.one_lt_top).ne)
  have hr₀_inv_eq : (((r₀⁻¹ : ℝ≥0) : ℝ≥0∞) ^ τ) = ENNReal.ofReal (S ^ τ) * 1 := by
    have hcoe : ((r₀⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal S := by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, hr₀_val, inv_inv]
    rw [hcoe, mul_one, ENNReal.ofReal_rpow_of_pos hS0]
  rw [hr₀_inv_eq]
  exact max_le (mul_le_mul_right (le_max_left C 1) _) (mul_le_mul_right (le_max_right C 1) _)

private lemma support_map_homeomorph {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (h : X ≃ₜ Y) (hm : Measurable h) (μ : Measure X) :
    (μ.map h).support = h '' μ.support := by
  ext y
  rw [(nhds_basis_opens y).mem_measureSupport, mem_image]
  refine ⟨fun hy ↦ ⟨h.symm y, ?_, h.apply_symm_apply y⟩, fun ⟨x, hx, hxy⟩ u ⟨hxu, hu⟩ ↦ ?_⟩
  · rw [(nhds_basis_opens (h.symm y)).mem_measureSupport]
    rintro u ⟨hxu, hu⟩
    have hu' : IsOpen (h.symm ⁻¹' u) := h.symm.continuous.isOpen_preimage u hu
    have hpos := hy (h.symm ⁻¹' u) ⟨hxu, hu'⟩
    rw [Measure.map_apply hm hu'.measurableSet] at hpos
    rwa [show h ⁻¹' (h.symm ⁻¹' u) = u by ext z; simp] at hpos
  · subst hxy
    rw [Measure.map_apply hm hu.measurableSet]
    exact ((nhds_basis_opens x).mem_measureSupport.mp hx) (h ⁻¹' u)
      ⟨hxu, h.continuous.isOpen_preimage u hu⟩

/-- Support of the pushforward of a Borel measure on $\mathbb{R}^2$ under
`Metric.planarAnisotropicScale S` ($S \neq 0$). -/
lemma support_map_planarAnisotropicScale (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    {S : ℝ} (hS : S ≠ 0) :
    (μ.map (Metric.planarAnisotropicScale S)).support =
      Metric.planarAnisotropicScale S '' μ.support :=
  support_map_homeomorph (Metric.planarAnisotropicScaleHomeomorph hS)
    (Metric.continuous_planarAnisotropicScale S).measurable μ

/-- Support of the pushforward of a Borel measure on $\mathbb{R}$ under $\theta \mapsto \theta / S$
($S \neq 0$). -/
lemma support_map_div_const_real (ν : Measure ℝ) {S : ℝ} (hS : S ≠ 0) :
    (ν.map (fun θ : ℝ ↦ θ / S)).support = (fun θ : ℝ ↦ θ / S) '' ν.support := by
  let h : ℝ ≃ₜ ℝ :=
    { toFun := fun θ ↦ θ / S
      invFun := fun y ↦ S * y
      left_inv := fun θ ↦ by field_simp [hS]
      right_inv := fun y ↦ by field_simp [hS]
      continuous_toFun := continuous_id.div_const S
      continuous_invFun := continuous_const.mul continuous_id }
  exact support_map_homeomorph h (continuous_id.div_const S).measurable ν

/-- Pushing an Ahlfors $(s, c_1, c_2)$-regular measure on $\mathrm{supp}(\mu)$ up to $R_0$
forward along `Metric.planarAnisotropicScale S` ($S \ge 1$) produces an Ahlfors
$(s, c_1 S^s, c_2 S^{2s})$-regular measure up to scale $R_0 / S^2$. -/
theorem IsAhlforsRegularUpTo.map_planarAnisotropicScale
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {S : ℝ}
    (hμ : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ μ.support) (hS : 1 ≤ S) :
    IsAhlforsRegularUpTo (μ.map (Metric.planarAnisotropicScale S)) s
      (c₁ * S ^ s) (c₂ * S ^ (2 * s)) (R₀ / ENNReal.ofReal (S ^ 2))
      (μ.map (Metric.planarAnisotropicScale S)).support := by
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hm : Measurable (Metric.planarAnisotropicScale S) :=
    (Metric.continuous_planarAnisotropicScale S).measurable
  have hc₁_pos : 0 < c₁ * S ^ s := mul_pos hμ.c₁_pos (Real.rpow_pos_of_pos hS0 s)
  have hc₂_pos : 0 < c₂ * S ^ (2 * s) := mul_pos hμ.c₂_pos (Real.rpow_pos_of_pos hS0 (2 * s))
  have hR'_pos : 0 < R₀ / ENNReal.ofReal (S ^ 2) :=
    ENNReal.div_pos hμ.R₀_pos.ne' ENNReal.ofReal_ne_top
  rw [isAhlforsRegularUpTo_iff]
  refine ⟨hμ.nonneg_dim, hc₁_pos, hc₂_pos, hR'_pos, fun y hy r hr0 hrR' ↦ ?_⟩
  rw [support_map_planarAnisotropicScale μ hS0.ne'] at hy ⊢
  obtain ⟨x, hx, rfl⟩ := hy
  have hmeas_set : MeasurableSet
      ((Metric.planarAnisotropicScale S '' μ.support) ∩
        Metric.closedBall (Metric.planarAnisotropicScale S x) r) := by
    rw [← support_map_planarAnisotropicScale μ hS0.ne']
    exact Measure.isClosed_support.measurableSet.inter Metric.isClosed_closedBall.measurableSet
  rw [Measure.map_apply hm hmeas_set]
  have hinj : Function.Injective (Metric.planarAnisotropicScale S) :=
    (Metric.planarAnisotropicScaleHomeomorph hS0.ne').injective
  have hpre_inter :
      Metric.planarAnisotropicScale S ⁻¹'
        ((Metric.planarAnisotropicScale S '' μ.support) ∩
          Metric.closedBall (Metric.planarAnisotropicScale S x) r) =
      μ.support ∩
        (Metric.planarAnisotropicScale S ⁻¹'
          Metric.closedBall (Metric.planarAnisotropicScale S x) r) := by
    rw [preimage_inter, hinj.preimage_image]
  rw [hpre_inter]
  have hS2r_lt : ENNReal.ofReal (S ^ 2 * r) < R₀ := by
    rw [ENNReal.ofReal_mul (sq_nonneg S), mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hS0)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp hrR'
  have hSr_le_S2r : S * r ≤ S ^ 2 * r :=
    mul_le_mul_of_nonneg_right (by nlinarith) hr0.le
  have hSr_lt : ENNReal.ofReal (S * r) < R₀ :=
    (ENNReal.ofReal_le_ofReal hSr_le_S2r).trans_lt hS2r_lt
  have hsub_low : Metric.closedBall x (S * r) ⊆
      Metric.planarAnisotropicScale S ⁻¹'
        Metric.closedBall (Metric.planarAnisotropicScale S x) r := fun z hz ↦ by
    rw [Metric.mem_closedBall] at hz
    rw [mem_preimage, Metric.mem_closedBall]
    exact (Metric.dist_planarAnisotropicScale_le hS z x).trans
      ((mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hS0.le)).trans_eq
        (inv_mul_cancel_left₀ hS0.ne' r))
  have hsub_up :
      Metric.planarAnisotropicScale S ⁻¹'
        Metric.closedBall (Metric.planarAnisotropicScale S x) r ⊆
      Metric.closedBall x (S ^ 2 * r) := fun z hz ↦ by
    rw [mem_preimage, Metric.mem_closedBall] at hz
    rw [Metric.mem_closedBall]
    have hlow := Metric.le_dist_planarAnisotropicScale hS z x
    have hmul := mul_le_mul_of_nonneg_left (hlow.trans hz) (sq_nonneg S)
    rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hS0.ne'), one_mul] at hmul
  constructor
  · calc ENNReal.ofReal (c₁ * S ^ s * r ^ s)
        = ENNReal.ofReal (c₁ * (S * r) ^ s) := by
            rw [Real.mul_rpow hS0.le hr0.le]; ring_nf
      _ ≤ μ (μ.support ∩ Metric.closedBall x (S * r)) :=
          hμ.le_measure_inter_closedBall hx (mul_pos hS0 hr0) hSr_lt
      _ ≤ μ (μ.support ∩
            (Metric.planarAnisotropicScale S ⁻¹'
              Metric.closedBall (Metric.planarAnisotropicScale S x) r)) :=
          measure_mono (inter_subset_inter_right _ hsub_low)
  · calc μ (μ.support ∩
          (Metric.planarAnisotropicScale S ⁻¹'
            Metric.closedBall (Metric.planarAnisotropicScale S x) r))
        ≤ μ (μ.support ∩ Metric.closedBall x (S ^ 2 * r)) :=
          measure_mono (inter_subset_inter_right _ hsub_up)
      _ ≤ ENNReal.ofReal (c₂ * (S ^ 2 * r) ^ s) :=
          hμ.measure_inter_closedBall_le hx (mul_pos (sq_pos_of_pos hS0) hr0) hS2r_lt
      _ = ENNReal.ofReal (c₂ * S ^ (2 * s) * r ^ s) := by
          congr 1
          rw [Real.mul_rpow (sq_nonneg S) hr0.le, ← Real.rpow_natCast S 2,
            ← Real.rpow_mul hS0.le, Nat.cast_ofNat]
          ring

end AnisotropicRescalingBridges

/-! ### 4. endpoint base case, segment witnesses, and sharpness counterexamples (under standard Lean
  axioms) -/

section BaseCaseAndSharpness

private lemma support_dirac_eq_singleton {X : Type*} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (x : X) :
    (Measure.dirac x).support = {x} := by
  ext y
  rw [(nhds_basis_opens y).mem_measureSupport, mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy u ⟨hyu, hu⟩ ↦ ?_⟩
  · by_contra hne
    have hpos := hy ({x}ᶜ) ⟨hne, isOpen_compl_singleton⟩
    rw [Measure.dirac_apply' x isOpen_compl_singleton.measurableSet] at hpos; simp at hpos
  · subst hy; rw [Measure.dirac_apply' y hu.measurableSet]; simp [hyu]

/-- **Endpoint base case ($\eta \ge \min(s, 1)$)**: for every $\delta \le 1$,
$s \in \mathbb{R}$, $\eta \ge \min(s, 1)$, and all Borel probability measures $\mu$ on
$\mathbb{R}^2$ and $\nu$ on $\mathbb{R}$, some $\theta \in \mathrm{supp}(\nu)$ satisfies
$\mathcal{N}_\delta^{\mathrm{ext}}(\pi_\theta(\mathrm{supp}(\mu))) \ge
\delta^{-\min(s, 1) + \eta}$. -/
theorem exists_le_externalCoveringNumber_planarSlopeProj_of_min_le
    {δ : ℝ≥0} (hδ1 : δ ≤ 1) {s η : ℝ} (hη : min s 1 ≤ η)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ θ ∈ ν.support,
      ((δ : ℝ≥0∞) ^ (-min s 1 + η)) ≤
        (Metric.externalCoveringNumber δ (Metric.planarSlopeProj θ '' μ.support) : ℝ≥0∞) := by
  obtain ⟨θ, hθ⟩ := Measure.nonempty_support (NeZero.ne ν)
  obtain ⟨p, hp⟩ := Measure.nonempty_support (NeZero.ne μ)
  refine ⟨θ, hθ, ?_⟩
  have hcov_pos : 0 < Metric.externalCoveringNumber δ (Metric.planarSlopeProj θ '' μ.support) :=
    Metric.externalCoveringNumber_pos_iff.mpr ⟨Metric.planarSlopeProj θ p, p, hp, rfl⟩
  have h1le_cov :
      (1 : ℝ≥0∞) ≤
        (Metric.externalCoveringNumber δ (Metric.planarSlopeProj θ '' μ.support) : ℝ≥0∞) := by
    exact_mod_cast Order.one_le_iff_pos.mpr hcov_pos
  have hrpow_le : ((δ : ℝ≥0∞) ^ (-min s 1 + η)) ≤ 1 := by
    have hexp : 0 ≤ -min s 1 + η := by linarith
    have hδ_le : (δ : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_one_iff.mpr hδ1
    calc (δ : ℝ≥0∞) ^ (-min s 1 + η)
        ≤ (1 : ℝ≥0∞) ^ (-min s 1 + η) := ENNReal.rpow_le_rpow hδ_le hexp
      _ = 1 := ENNReal.one_rpow _
  exact hrpow_le.trans h1le_cov

/-- Normalized Lebesgue probability measure $2\,\lambda|_{[0, 1/2]}$ on
$[0, 1/2] \subset \mathbb{R}$. -/
noncomputable def unitHalfSegmentMeasure : Measure ℝ :=
  (2 : ℝ≥0∞) • volume.restrict (Icc (0 : ℝ) (1 / 2))

private lemma unitHalfSegmentMeasure_Icc_eq_one :
    unitHalfSegmentMeasure (Icc (0 : ℝ) (1 / 2)) = 1 := by
  simp only [unitHalfSegmentMeasure, smul_apply, Measure.restrict_apply measurableSet_Icc,
    inter_self, Real.volume_Icc, sub_zero, smul_eq_mul]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
  norm_num

/-- `MeasureTheory.unitHalfSegmentMeasure` is a Borel probability measure on $\mathbb{R}$. -/
instance isProbabilityMeasure_unitHalfSegmentMeasure :
    IsProbabilityMeasure unitHalfSegmentMeasure where
  measure_univ := by
    simp only [unitHalfSegmentMeasure, smul_apply, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero, smul_eq_mul]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
    norm_num

/-- The support of `MeasureTheory.unitHalfSegmentMeasure` is $[0, 1/2]$. -/
lemma support_unitHalfSegmentMeasure :
    unitHalfSegmentMeasure.support = Icc (0 : ℝ) (1 / 2) := by
  have hsmul : unitHalfSegmentMeasure.support =
      (volume.restrict (Icc (0 : ℝ) (1 / 2))).support := by
    ext x; simp [unitHalfSegmentMeasure, Measure.mem_support_iff]
  rw [hsmul]
  refine Subset.antisymm ?_ ?_
  · exact Measure.support_restrict_subset.trans
      (inter_subset_left.trans (by rw [isClosed_Icc.closure_eq]))
  · have hopen : Ioo (0 : ℝ) (1 / 2) ⊆ (volume.restrict (Icc (0 : ℝ) (1 / 2))).support := by
      have hint : interior (Icc (0 : ℝ) (1 / 2)) ∩ (volume : Measure ℝ).support ⊆
          (volume.restrict (Icc (0 : ℝ) (1 / 2))).support := Measure.interior_inter_support
      rwa [interior_Icc, Measure.support_eq_univ, inter_univ] at hint
    have hcl := closure_mono hopen
    rwa [closure_Ioo (by norm_num), Measure.isClosed_support.closure_eq] at hcl

/-- `MeasureTheory.unitHalfSegmentMeasure` is a $(1, 4, 1)$-Frostman measure on $\mathbb{R}$. -/
lemma isFrostmanMeasure_unitHalfSegmentMeasure :
    IsFrostmanMeasure unitHalfSegmentMeasure 1 4 1 := by
  have hsub : IsFrostmanMeasure (volume.restrict (Icc (0 : ℝ) (1 / 2))) 1 2 1 := by
    refine isFrostmanMeasure_of_closedBall_le zero_lt_one ENNReal.ofNat_ne_top fun x r _ ↦ ?_
    calc (volume.restrict (Icc (0 : ℝ) (1 / 2))) (Metric.closedBall x r)
        ≤ volume (Metric.closedBall x r) := Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal (2 * (r : ℝ)) := Real.volume_closedBall x r
      _ = 2 * (r : ℝ≥0∞) ^ (1 : ℝ) := by
          rw [ENNReal.rpow_one, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
            ENNReal.ofReal_coe_nnreal]
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  simpa [unitHalfSegmentMeasure, show (2 : ℝ≥0∞) * 2 = 4 by norm_num] using hsub.smul h2

/-- `MeasureTheory.unitHalfSegmentMeasure` is Ahlfors $(1, 1, 4)$-regular on $[0, 1/2]$ up to
scale $1/2$. -/
lemma isAhlforsRegularUpTo_unitHalfSegmentMeasure :
    IsAhlforsRegularUpTo unitHalfSegmentMeasure 1 1 4 (ENNReal.ofReal (1 / 2))
      (Icc (0 : ℝ) (1 / 2)) := by
  rw [isAhlforsRegularUpTo_iff]
  refine ⟨zero_le_one, zero_lt_one, by norm_num, ENNReal.ofReal_pos.mpr (by norm_num),
    fun x hx r hr0 hr_lt ↦ ?_⟩
  have hr_half : r < 1 / 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hr_lt
  rw [Real.rpow_one, one_mul]
  constructor
  · rcases le_or_gt x (1 / 4) with hx_lo | hx_hi
    · have hinter : Icc x (x + r / 2) ∩ Icc (0 : ℝ) (1 / 2) = Icc x (x + r / 2) :=
        inter_eq_left.mpr fun y hy ↦ ⟨hx.1.trans hy.1, hy.2.trans (by linarith)⟩
      have hsub : Icc x (x + r / 2) ⊆ Icc (0 : ℝ) (1 / 2) ∩ Metric.closedBall x r := by
        intro y hy
        refine ⟨⟨hx.1.trans hy.1, hy.2.trans (by linarith)⟩, ?_⟩
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      calc ENNReal.ofReal r
          = unitHalfSegmentMeasure (Icc x (x + r / 2)) := by
              simp only [unitHalfSegmentMeasure, smul_apply,
                Measure.restrict_apply measurableSet_Icc, hinter, Real.volume_Icc, smul_eq_mul]
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_mul zero_le_two]
              congr 1; ring
        _ ≤ unitHalfSegmentMeasure (Icc (0 : ℝ) (1 / 2) ∩ Metric.closedBall x r) :=
            measure_mono hsub
    · have hinter : Icc (x - r / 2) x ∩ Icc (0 : ℝ) (1 / 2) = Icc (x - r / 2) x :=
        inter_eq_left.mpr fun y hy ↦
          ⟨(by linarith : 0 ≤ x - r / 2).trans hy.1, hy.2.trans hx.2⟩
      have hsub : Icc (x - r / 2) x ⊆ Icc (0 : ℝ) (1 / 2) ∩ Metric.closedBall x r := by
        intro y hy
        refine ⟨⟨(by linarith : 0 ≤ x - r / 2).trans hy.1, hy.2.trans hx.2⟩, ?_⟩
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      calc ENNReal.ofReal r
          = unitHalfSegmentMeasure (Icc (x - r / 2) x) := by
              simp only [unitHalfSegmentMeasure, smul_apply,
                Measure.restrict_apply measurableSet_Icc, hinter, Real.volume_Icc, smul_eq_mul]
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_mul zero_le_two]
              congr 1; ring
        _ ≤ unitHalfSegmentMeasure (Icc (0 : ℝ) (1 / 2) ∩ Metric.closedBall x r) :=
            measure_mono hsub
  · calc unitHalfSegmentMeasure (Icc (0 : ℝ) (1 / 2) ∩ Metric.closedBall x r)
        ≤ unitHalfSegmentMeasure (Metric.closedBall x r) := measure_mono inter_subset_right
      _ ≤ (2 : ℝ≥0∞) * volume (Metric.closedBall x r) := by
          simp only [unitHalfSegmentMeasure, smul_apply, smul_eq_mul]
          exact mul_le_mul_right (Measure.restrict_apply_le _ _) 2
      _ = ENNReal.ofReal (4 * r) := by
          rw [Real.volume_closedBall, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul zero_le_two]
          congr 1; ring

/-- Pushforward of `MeasureTheory.unitHalfSegmentMeasure` along the ray $t \mapsto t u$ in
`EuclideanSpace ℝ (Fin 2)` for a vector $u \in \mathbb{R}^2$. -/
noncomputable def planarRayMeasure (u : EuclideanSpace ℝ (Fin 2)) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  unitHalfSegmentMeasure.map (fun t : ℝ ↦ t • u)

/-- For every $u \in \mathbb{R}^2$, `MeasureTheory.planarRayMeasure u` is a Borel probability
measure on $\mathbb{R}^2$. -/
instance isProbabilityMeasure_planarRayMeasure (u : EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure (planarRayMeasure u) := by
  dsimp [planarRayMeasure]; infer_instance

private lemma isometry_smul_unit {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    Isometry (fun t : ℝ ↦ t • u) :=
  Isometry.of_dist_eq fun t s ↦ by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hu, mul_one, Real.dist_eq]

/-- For a unit vector $u \in \mathbb{R}^2$ ($\|u\| = 1$), the support of
`MeasureTheory.planarRayMeasure u` is $\{t u : t \in [0, 1/2]\}$. -/
lemma support_planarRayMeasure {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    (planarRayMeasure u).support = (fun t : ℝ ↦ t • u) '' Icc (0 : ℝ) (1 / 2) := by
  have hiso := isometry_smul_unit hu
  have hcl : Topology.IsClosedEmbedding (fun t : ℝ ↦ t • u) := hiso.isClosedEmbedding
  have hm : Measurable (fun t : ℝ ↦ t • u) := hcl.continuous.measurable
  rw [planarRayMeasure, ← support_unitHalfSegmentMeasure]
  ext p
  rw [(nhds_basis_opens p).mem_measureSupport, mem_image]
  refine ⟨fun hp ↦ ?_, fun ⟨t, ht, htp⟩ v ⟨hpv, hv⟩ ↦ ?_⟩
  · by_contra hnot
    have hclosed_range : IsClosed (range (fun t : ℝ ↦ t • u)) := hcl.isClosed_range
    by_cases hpr : p ∈ range (fun t : ℝ ↦ t • u)
    · obtain ⟨t, rfl⟩ := hpr
      have ht_not : t ∉ unitHalfSegmentMeasure.support := fun ht ↦ hnot ⟨t, ht, rfl⟩
      obtain ⟨w, ⟨htw, hw_open⟩, hw0⟩ :=
        (nhds_basis_opens t).notMem_measureSupport.mp ht_not
      obtain ⟨v, hv_open, hv_pre⟩ := hcl.isInducing.isOpen_iff.mp hw_open
      have htv : t • u ∈ v := by
        change t ∈ (fun s : ℝ ↦ s • u) ⁻¹' v
        rwa [hv_pre]
      have hpos := hp v ⟨htv, hv_open⟩
      rw [Measure.map_apply hm hv_open.measurableSet, hv_pre, hw0] at hpos
      exact lt_irrefl 0 hpos
    · have hpos := hp (range (fun t : ℝ ↦ t • u))ᶜ ⟨hpr, hclosed_range.isOpen_compl⟩
      rw [Measure.map_apply hm hclosed_range.isOpen_compl.measurableSet] at hpos
      have hempty : (fun t : ℝ ↦ t • u) ⁻¹' (range (fun t : ℝ ↦ t • u))ᶜ = ∅ := by
        ext t; simp
      rw [hempty, measure_empty] at hpos
      exact lt_irrefl 0 hpos
  · subst htp
    rw [Measure.map_apply hm hv.measurableSet]
    exact ((nhds_basis_opens t).mem_measureSupport.mp ht)
      ((fun s : ℝ ↦ s • u) ⁻¹' v) ⟨hpv, hcl.continuous.isOpen_preimage v hv⟩

/-- For $\|u\| = 1$, `MeasureTheory.planarRayMeasure u` is supported inside the open unit ball
$B(0, 1) \subset \mathbb{R}^2$ and has support diameter $1/2$. -/
lemma support_planarRayMeasure_subset_ball_and_diam {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    (planarRayMeasure u).support ⊆ Metric.ball 0 1 ∧
      Metric.diam (planarRayMeasure u).support = 1 / 2 := by
  rw [support_planarRayMeasure hu]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, hu, mul_one, Real.norm_of_nonneg ht.1]
    linarith [ht.2]
  · rw [(isometry_smul_unit hu).diam_image, Real.diam_Icc (by norm_num)]; norm_num

/-- For $\|u\| = 1$, `MeasureTheory.planarRayMeasure u` is $(1, 4, 1)$-Frostman and Ahlfors
$(1, 1, 4)$-regular on its support up to scale $1/2$. -/
theorem isFrostman_and_ahlfors_planarRayMeasure {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    IsFrostmanMeasure (planarRayMeasure u) 1 4 1 ∧
      IsAhlforsRegularUpTo (planarRayMeasure u) 1 1 4 (ENNReal.ofReal (1 / 2))
        (planarRayMeasure u).support := by
  have hiso := isometry_smul_unit hu
  have hm : Measurable (fun t : ℝ ↦ t • u) := hiso.continuous.measurable
  refine ⟨?_, ?_⟩
  · refine isFrostmanMeasure_of_closedBall_le zero_lt_one ENNReal.ofNat_ne_top fun p r hr1 ↦ ?_
    rw [planarRayMeasure, Measure.map_apply hm Metric.isClosed_closedBall.measurableSet]
    have hpre : (fun t : ℝ ↦ t • u) ⁻¹' Metric.closedBall p (r : ℝ) ⊆
        Metric.closedBall ⟪p, u⟫_ℝ (r : ℝ) := fun t ht ↦ by
      rw [mem_preimage, Metric.mem_closedBall, dist_eq_norm] at ht
      rw [Metric.mem_closedBall, Real.dist_eq]
      have horth : ‖(t - ⟪p, u⟫_ℝ) • u + (⟪p, u⟫_ℝ • u - p)‖ ^ 2 =
          |t - ⟪p, u⟫_ℝ| ^ 2 + ‖⟪p, u⟫_ℝ • u - p‖ ^ 2 := by
        have hinner : ⟪(t - ⟪p, u⟫_ℝ) • u, ⟪p, u⟫_ℝ • u - p⟫_ℝ = 0 := by
          rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
            hu, one_pow, mul_one, real_inner_comm u p, RCLike.conj_to_real, sub_self, mul_zero]
        rw [norm_add_sq_real, hinner, mul_zero, add_zero, norm_smul, hu, mul_one,
          Real.norm_eq_abs]
      have hsum : (t - ⟪p, u⟫_ℝ) • u + (⟪p, u⟫_ℝ • u - p) = t • u - p := by
        rw [sub_smul]; abel
      rw [hsum] at horth
      have hsq : |t - ⟪p, u⟫_ℝ| ^ 2 ≤ (r : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ‖⟪p, u⟫_ℝ • u - p‖, norm_nonneg (t • u - p), r.coe_nonneg]
      nlinarith [abs_nonneg (t - ⟪p, u⟫_ℝ), r.coe_nonneg]
    calc unitHalfSegmentMeasure ((fun t : ℝ ↦ t • u) ⁻¹' Metric.closedBall p (r : ℝ))
        ≤ unitHalfSegmentMeasure (Metric.closedBall ⟪p, u⟫_ℝ (r : ℝ)) := measure_mono hpre
      _ = unitHalfSegmentMeasure (Metric.closedEBall ⟪p, u⟫_ℝ (r : ℝ≥0∞)) := by
          rw [Metric.closedEBall_coe]
      _ ≤ 4 * (r : ℝ≥0∞) ^ (1 : ℝ) :=
          isFrostmanMeasure_unitHalfSegmentMeasure.measure_closedEBall_le _
            (ENNReal.coe_le_one_iff.mpr hr1)
  · rw [isAhlforsRegularUpTo_iff]
    refine ⟨zero_le_one, zero_lt_one, by norm_num, ENNReal.ofReal_pos.mpr (by norm_num),
      fun p hp r hr0 hr_lt ↦ ?_⟩
    rw [support_planarRayMeasure hu] at hp ⊢
    obtain ⟨t, ht, rfl⟩ := hp
    have hmeas_inter : MeasurableSet
        (((fun s : ℝ ↦ s • u) '' Icc (0 : ℝ) (1 / 2)) ∩ Metric.closedBall (t • u) r) := by
      rw [← support_planarRayMeasure hu]
      exact Measure.isClosed_support.measurableSet.inter Metric.isClosed_closedBall.measurableSet
    rw [planarRayMeasure, Measure.map_apply hm hmeas_inter]
    have hpre_eq :
        (fun s : ℝ ↦ s • u) ⁻¹'
          (((fun s : ℝ ↦ s • u) '' Icc (0 : ℝ) (1 / 2)) ∩ Metric.closedBall (t • u) r) =
        Icc (0 : ℝ) (1 / 2) ∩ Metric.closedBall t r := by
      ext s
      simp only [mem_preimage, mem_inter_iff, hiso.injective.mem_set_image,
        Metric.mem_closedBall, hiso.dist_eq]
    rw [hpre_eq]
    exact ⟨isAhlforsRegularUpTo_unitHalfSegmentMeasure.le_measure_inter_closedBall ht hr0 hr_lt,
      isAhlforsRegularUpTo_unitHalfSegmentMeasure.measure_inter_closedBall_le ht hr0 hr_lt⟩

/-- Normalized one-dimensional Lebesgue measure on the horizontal segment
$[0, 1/2] \times \{0\} \subset B(0, 1) \subset \mathbb{R}^2$. -/
noncomputable def horizSegmentMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  planarRayMeasure ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0])

/-- `MeasureTheory.horizSegmentMeasure` is a Borel probability measure on $\mathbb{R}^2$. -/
instance isProbabilityMeasure_horizSegmentMeasure :
    IsProbabilityMeasure horizSegmentMeasure :=
  isProbabilityMeasure_planarRayMeasure _

private lemma norm_horizUnit :
    ‖((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq :
      ‖((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0])]

private lemma support_volume_restrict_Icc {a b : ℝ} (hab : a < b) :
    (volume.restrict (Icc a b)).support = Icc a b := by
  refine Subset.antisymm ?_ ?_
  · exact Measure.support_restrict_subset.trans
      (inter_subset_left.trans (by rw [isClosed_Icc.closure_eq]))
  · have hopen : Ioo a b ⊆ (volume.restrict (Icc a b)).support := by
      have hint : interior (Icc a b) ∩ (volume : Measure ℝ).support ⊆
          (volume.restrict (Icc a b)).support := Measure.interior_inter_support
      rwa [interior_Icc, Measure.support_eq_univ, inter_univ] at hint
    have hcl := closure_mono hopen
    rwa [closure_Ioo hab.ne, Measure.isClosed_support.closure_eq] at hcl

/-- **Horizontal-segment joint intended-domain witness**: `horizSegmentMeasure` on $\mathbb{R}^2$
and `volume.restrict (Icc 0 1)` on $\mathbb{R}$ are Borel probability measures supported in
$B(0, 1)$ and $[0, 1] \subseteq \overline{B}(0, 1)$, respectively, satisfying positive support
diameter $1/2$, Ahlfors $(1, 1, 4)$-regularity up to $1/2$, $(1, 4, 1)$-Frostman and
$(1, 2, 1)$-Frostman bounds, and
$\mathcal{N}_\delta^{\mathrm{ext}}(\pi_\theta(\mathrm{supp}(\mu_0))) \ge (4\delta)^{-1}$ for all
$\delta \in (0, 1]$ and $\theta \in \mathbb{R}$. -/
theorem horizSegment_joint_witness :
    let μ₀ := horizSegmentMeasure
    let ν₀ : Measure ℝ := volume.restrict (Icc 0 1)
    IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure ν₀ ∧
      μ₀.support ⊆ Metric.ball 0 1 ∧ Metric.diam μ₀.support = 1 / 2 ∧
      ν₀.support = Icc 0 1 ∧ ν₀.support ⊆ Metric.closedBall 0 1 ∧
      IsFrostmanMeasure μ₀ 1 4 1 ∧
      IsAhlforsRegularUpTo μ₀ 1 1 4 (ENNReal.ofReal (1 / 2)) μ₀.support ∧
      IsFrostmanMeasure ν₀ 1 2 1 ∧
      ∀ ⦃δ : ℝ≥0⦄, 0 < δ → δ ≤ 1 → ∀ θ : ℝ,
        (4 * (δ : ℝ≥0∞))⁻¹ ≤
          (Metric.externalCoveringNumber δ (Metric.planarSlopeProj θ '' μ₀.support) : ℝ≥0∞) := by
  dsimp only
  have hprob_ν : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hgeom := support_planarRayMeasure_subset_ball_and_diam norm_horizUnit
  have hreg := isFrostman_and_ahlfors_planarRayMeasure norm_horizUnit
  have hsupp_ν : (volume.restrict (Icc (0 : ℝ) 1)).support = Icc 0 1 :=
    support_volume_restrict_Icc zero_lt_one
  have hsub_ν : (volume.restrict (Icc (0 : ℝ) 1)).support ⊆ Metric.closedBall 0 1 := by
    rw [hsupp_ν]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2
  refine ⟨inferInstance, hprob_ν, hgeom.1, hgeom.2, hsupp_ν, hsub_ν,
    hreg.1, hreg.2, isFrostmanMeasure_volume_restrict_Icc, fun δ hδ0 hδ1 θ ↦ ?_⟩
  have himg : Metric.planarSlopeProj θ '' horizSegmentMeasure.support = Icc (0 : ℝ) (1 / 2) := by
    rw [horizSegmentMeasure, support_planarRayMeasure norm_horizUnit]
    ext y
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      simpa [Metric.planarSlopeProj_apply] using ht
    · intro hy
      refine ⟨y • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0], ⟨y, hy, rfl⟩, ?_⟩
      simp [Metric.planarSlopeProj_apply]
  rw [himg]
  have hmass : (1 : ℝ≥0∞) ≤
      (Metric.externalCoveringNumber δ (Icc (0 : ℝ) (1 / 2)) : ℝ≥0∞) * (4 * (δ : ℝ≥0∞)) := by
    have hle :=
      isFrostmanMeasure_unitHalfSegmentMeasure.measure_le_externalCoveringNumber_mul
        (by norm_num) hδ0 (ENNReal.coe_le_one_iff.mpr hδ1) (Icc (0 : ℝ) (1 / 2))
    rwa [unitHalfSegmentMeasure_Icc_eq_one, ENNReal.rpow_one] at hle
  have h4_ne_zero : (4 * (δ : ℝ≥0∞)) ≠ 0 :=
    mul_ne_zero (by norm_num) (ENNReal.coe_ne_zero.mpr hδ0.ne')
  have h4_ne_top : (4 * (δ : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top
  calc (4 * (δ : ℝ≥0∞))⁻¹
      ≤ ((Metric.externalCoveringNumber δ (Icc (0 : ℝ) (1 / 2)) : ℝ≥0∞) *
          (4 * (δ : ℝ≥0∞))) * (4 * (δ : ℝ≥0∞))⁻¹ := by
        simpa using mul_le_mul_left hmass (4 * (δ : ℝ≥0∞))⁻¹
    _ = (Metric.externalCoveringNumber δ (Icc (0 : ℝ) (1 / 2)) : ℝ≥0∞) := by
        rw [mul_assoc, ENNReal.mul_inv_cancel h4_ne_zero h4_ne_top, mul_one]

/-- **Necessity of non-atomicity / positive diameter**: for the Dirac probability measure
$\delta_0$ on $\mathbb{R}^2$, every scale $\delta \ge 0$ and slope $\theta \in \mathbb{R}$ satisfy
$\mathcal{N}_\delta(\pi_\theta(\mathrm{supp}(\delta_0))) = 1$. -/
theorem coveringNumber_planarSlopeProj_dirac (δ : ℝ≥0) (θ : ℝ) :
    Metric.coveringNumber δ
      (Metric.planarSlopeProj θ '' (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))).support) = 1 := by
  rw [support_dirac_eq_singleton, image_singleton, Metric.planarSlopeProj_zero_right,
    Metric.coveringNumber_singleton]

/-- A Dirac probability measure $\delta_x$ fails `MeasureTheory.IsAhlforsRegularUpTo` on its
support whenever $s > 0$ and $R_0 > 0$. -/
theorem not_isAhlforsRegularUpTo_dirac_of_pos {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (x : X) {s : ℝ} (hs : 0 < s) (c₁ c₂ : ℝ) {R₀ : ℝ≥0∞} :
    ¬ IsAhlforsRegularUpTo (Measure.dirac x) s c₁ c₂ R₀ (Measure.dirac x).support := by
  intro h
  have hsupp := support_dirac_eq_singleton x
  obtain ⟨r₀, -, hr₀0, hr₀R⟩ := ENNReal.lt_iff_exists_real_btwn.mp h.R₀_pos
  have hr₀ : 0 < r₀ := ENNReal.ofReal_pos.mp hr₀0
  have h2c : 0 < 2 * c₂ := mul_pos two_pos h.c₂_pos
  let r : ℝ := min (r₀ / 2) ((2 * c₂)⁻¹ ^ (1 / s))
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (Real.rpow_pos_of_pos (inv_pos.mpr h2c) _)
  have hr_lt : ENNReal.ofReal r < R₀ :=
    (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (by linarith))).trans_lt hr₀R
  have hx_mem : x ∈ (Measure.dirac x).support := by simp [hsupp]
  have hup := h.measure_inter_closedBall_le hx_mem hr_pos hr_lt
  have hmass : (Measure.dirac x) ((Measure.dirac x).support ∩ Metric.closedBall x r) = 1 := by
    rw [hsupp, Measure.dirac_apply' x
      (isClosed_singleton.measurableSet.inter Metric.isClosed_closedBall.measurableSet)]
    simp [Metric.mem_closedBall_self hr_pos.le]
  rw [hmass] at hup
  have h1 : 1 ≤ c₂ * r ^ s :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h.c₂_pos.le (Real.rpow_nonneg hr_pos.le s))).mp
      (by simpa using hup)
  have hrs : r ^ s ≤ (2 * c₂)⁻¹ :=
    (Real.rpow_le_rpow hr_pos.le (min_le_right _ _) hs.le).trans_eq <| by
      rw [← Real.rpow_mul (inv_nonneg.mpr h2c.le), one_div_mul_cancel hs.ne', Real.rpow_one]
  have hhalf : c₂ * r ^ s ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hrs h.c₂_pos.le).trans_eq (by field_simp [h.c₂_pos.ne'])
  linarith

/-- **Necessity of positive Frostman exponent $\tau > 0$ on $\nu$**: there exist a Borel
probability measure $\mu_{\mathrm{vert}}$ on $B(0, 1) \subset \mathbb{R}^2$ that is
$(1, 4, 1)$-Frostman and Ahlfors $(1, 1, 4)$-regular up to $1/2$ with
$\mathrm{diam}(\mathrm{supp}(\mu_{\mathrm{vert}})) = 1/2$, and a $(0, 1, 1)$-Frostman Borel
probability measure $\nu = \delta_0$ supported in $[0, 1] \subseteq \overline{B}(0, 1)$, such that
$\mathcal{N}_\delta(\pi_\theta(\mathrm{supp}(\mu_{\mathrm{vert}}))) = 1$ for every $\delta \ge 0$
and $\theta \in \mathrm{supp}(\nu)$. -/
theorem vertSegment_direction_sharpness :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (ν : Measure ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ.support ⊆ Metric.ball 0 1 ∧ Metric.diam μ.support = 1 / 2 ∧
      ν.support ⊆ Icc 0 1 ∧ ν.support ⊆ Metric.closedBall 0 1 ∧
      IsFrostmanMeasure μ 1 4 1 ∧
      IsAhlforsRegularUpTo μ 1 1 4 (ENNReal.ofReal (1 / 2)) μ.support ∧
      IsFrostmanMeasure ν 0 1 1 ∧
      ∀ (δ : ℝ≥0), ∀ θ ∈ ν.support,
        Metric.coveringNumber δ (Metric.planarSlopeProj θ '' μ.support) = 1 := by
  let v : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  have hv : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v]
    nlinarith [norm_nonneg v]
  have hgeom := support_planarRayMeasure_subset_ball_and_diam hv
  have hreg := isFrostman_and_ahlfors_planarRayMeasure hv
  have hsupp_dirac := support_dirac_eq_singleton (0 : ℝ)
  have hfrost_dirac : IsFrostmanMeasure (Measure.dirac (0 : ℝ)) 0 1 1 :=
    ⟨zero_lt_one, ENNReal.one_ne_top, fun x r _ ↦ by
      calc (Measure.dirac (0 : ℝ)) (Metric.closedEBall x r)
          ≤ (Measure.dirac (0 : ℝ)) univ := measure_mono (subset_univ _)
        _ = 1 * r ^ (0 : ℝ) := by simp⟩
  refine ⟨planarRayMeasure v, Measure.dirac 0, inferInstance, inferInstance,
    hgeom.1, hgeom.2,
    by rw [hsupp_dirac]; simp,
    by rw [hsupp_dirac]; simp,
    hreg.1, hreg.2, hfrost_dirac, fun δ θ hθ ↦ ?_⟩
  rw [hsupp_dirac, mem_singleton_iff] at hθ
  subst hθ
  have himg : Metric.planarSlopeProj 0 '' (planarRayMeasure v).support = {0} := by
    rw [support_planarRayMeasure hv]
    ext y
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨t, _, rfl⟩, rfl⟩
      simp [v, Metric.planarSlopeProj_apply]
    · rintro rfl
      refine ⟨(0 : ℝ) • v, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩, ?_⟩
      simp
  rw [himg, Metric.coveringNumber_singleton]

/-- **Necessity of bounded slope support $\mathrm{supp}(\nu) \subseteq \overline{B}(0, R)$**: for
every scale $\delta > 0$, there exist a Borel probability measure $\mu_\delta$ on
$B(0, 1) \subset \mathbb{R}^2$ that is $(1, 4, 1)$-Frostman and Ahlfors $(1, 1, 4)$-regular up to
$1/2$ with $\mathrm{diam}(\mathrm{supp}(\mu_\delta)) = 1/2$, and a $(1, 2, 1)$-Frostman Borel
probability measure $\nu_\delta$ on $\mathbb{R}$ (with slope support
$[\delta^{-1}, \delta^{-1} + 1]$), such that
$\mathcal{N}_\delta(\pi_\theta(\mathrm{supp}(\mu_\delta))) = 1$ for every
$\theta \in \mathrm{supp}(\nu_\delta)$. -/
theorem tiltedSegment_unbounded_slope_sharpness {δ : ℝ≥0} (hδ0 : 0 < δ) :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (ν : Measure ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ.support ⊆ Metric.ball 0 1 ∧ Metric.diam μ.support = 1 / 2 ∧
      IsFrostmanMeasure μ 1 4 1 ∧
      IsAhlforsRegularUpTo μ 1 1 4 (ENNReal.ofReal (1 / 2)) μ.support ∧
      IsFrostmanMeasure ν 1 2 1 ∧
      ∀ θ ∈ ν.support,
        Metric.coveringNumber δ (Metric.planarSlopeProj θ '' μ.support) = 1 := by
  let M : ℝ := (δ : ℝ)⁻¹
  have hδR : (0 : ℝ) < (δ : ℝ) := hδ0
  have hM_pos : 0 < M := inv_pos.mpr hδR
  let D : ℝ := √(1 + M ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  let u : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-M / D, 1 / D]
  have hu0 : u 0 = -M / D := rfl
  have hu1 : u 1 = 1 / D := rfl
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hu0, hu1]
      dsimp [D]
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
      have hne : 1 + M ^ 2 ≠ 0 := by positivity
      field_simp [hne]; ring
    nlinarith [norm_nonneg u]
  have hgeom := support_planarRayMeasure_subset_ball_and_diam hu
  have hreg := isFrostman_and_ahlfors_planarRayMeasure hu
  let ν : Measure ℝ := volume.restrict (Icc M (M + 1))
  have hprob_ν : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  have hsupp_ν : ν.support = Icc M (M + 1) := support_volume_restrict_Icc (by linarith)
  have hfrost_ν : IsFrostmanMeasure ν 1 2 1 := by
    refine isFrostmanMeasure_of_closedBall_le zero_lt_one ENNReal.ofNat_ne_top fun x r _ ↦ ?_
    calc ν (Metric.closedBall x r)
        ≤ volume (Metric.closedBall x r) := Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal (2 * (r : ℝ)) := Real.volume_closedBall x r
      _ = 2 * (r : ℝ≥0∞) ^ (1 : ℝ) := by
          rw [ENNReal.rpow_one, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
            ENNReal.ofReal_coe_nnreal]
  refine ⟨planarRayMeasure u, ν, inferInstance, hprob_ν, hgeom.1, hgeom.2,
    hreg.1, hreg.2, hfrost_ν, fun θ hθ ↦ ?_⟩
  rw [hsupp_ν] at hθ
  let S_proj : Set ℝ := Metric.planarSlopeProj θ '' (planarRayMeasure u).support
  have h0_mem : (0 : ℝ) ∈ S_proj := by
    refine ⟨0, ?_, Metric.planarSlopeProj_zero_right θ⟩
    rw [support_planarRayMeasure hu]
    exact ⟨0, ⟨le_rfl, by norm_num⟩, zero_smul ℝ u⟩
  have hcov_zero : Metric.IsCover δ S_proj {(0 : ℝ)} := by
    rintro y ⟨p, hp, rfl⟩
    rw [support_planarRayMeasure hu] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    refine ⟨0, mem_singleton 0, ?_⟩
    change edist (Metric.planarSlopeProj θ (t • u)) 0 ≤ (δ : ℝ≥0∞)
    rw [edist_dist, Real.dist_eq, sub_zero]
    have hval : Metric.planarSlopeProj θ (t • u) = t * (θ - M) / D := by
      simp only [Metric.planarSlopeProj_apply, PiLp.smul_apply, smul_eq_mul, hu0, hu1]
      field_simp [hD_pos.ne']; ring
    have hM_le_D : M ≤ D := by
      dsimp [D]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have habs : |Metric.planarSlopeProj θ (t • u)| ≤ (δ : ℝ) := by
      rw [hval, abs_div, abs_mul, abs_of_nonneg ht.1, abs_of_pos hD_pos,
        abs_of_nonneg (sub_nonneg.mpr hθ.1)]
      have hnum : t * (θ - M) ≤ 1 / 2 := by nlinarith [ht.1, ht.2, hθ.1, hθ.2]
      calc t * (θ - M) / D
          ≤ (1 / 2) / M := by
            exact (div_le_div_of_nonneg_right hnum hD_pos.le).trans
              (div_le_div_of_nonneg_left (by norm_num) hM_pos hM_le_D)
        _ = (δ : ℝ) / 2 := by dsimp [M]; rw [div_inv_eq_mul]; ring
        _ ≤ (δ : ℝ) := by linarith
    exact (ENNReal.ofReal_le_ofReal habs).trans_eq ENNReal.ofReal_coe_nnreal
  refine le_antisymm ?_ ?_
  · exact (hcov_zero.coveringNumber_le_encard (singleton_subset_iff.mpr h0_mem)).trans_eq (by simp)
  · exact Order.one_le_iff_pos.mpr (Metric.coveringNumber_pos_iff.mpr ⟨0, h0_mem⟩)

end BaseCaseAndSharpness

end MeasureTheory
