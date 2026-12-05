module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Planar Ellipses, Affine Measure, and Inscribed Extremality

Curated Euclidean geometry infrastructure on `EuclideanSpace ℝ (Fin 2)` (and `Fin (d + 1)` for
upper half-balls):

* **Planar ellipses**: axis-aligned `axisEllipse`, boundary `axisEllipseBoundary`, general affine
  `affineEllipse`, and `upperTriLinearMap`, with `_def` and `@[simp, grind =]` APIs, determinant
  formula $\det = ab$, diagonal equivalence, closed-ball specialization, orthogonal
  right-invariance, convexity, compactness, closedness, and Borel measurability.
* **Planar Lebesgue measure & vertical-chord integral**: unconditional
  $\lambda_2(\mathrm{affineEllipse}(c, A)) = |\det A|\,\pi$ (including singular $\det A = 0$),
  $\lambda_2(\mathrm{axisEllipse}(c, a, b)) = \pi a b$ ($a, b > 0$), interval integrability, and
  $\int_{-a}^a 2 b \sqrt{1 - (x/a)^2}\,dx = \pi a b$ ($a \ne 0$).
* **Explicit planar RQ upper-triangularization**: for every linear map
  $A \colon \mathbb{R}^2 \to \mathbb{R}^2$, an explicit linear isometry equivalence $R$ with
  $A \circ R = \mathrm{upperTri}(a, b, d)$, $a, b \ge 0$, and $|\det A| = a b$.
* **Upper half-balls, semicircles, and inscribed rectangles (Stewart--Niven)**: `upperHalfBall`,
  `upperSemicircle`, `IsInscribedRectInSemicircle`, `IsInscribedRectInSemiEllipse`, containment,
  exact planar area $2 x y$, and sharp upper bounds $2 x y \le R^2$ and $2 x y \le A B$ with iff
  equality characterizations.
* **Dimension-$d$ hemisphere extremality identity**: derivatives, strict unimodality, and unique
  sharp maxima at $u = 1/d$ for $u \mapsto u(1 - u)^{d - 1}$ on $[0, 1]$ ($d \ge 2$) and
  $u \mapsto u / (1 + u)^{d + 1}$ on $[0, \infty)$ ($d \ge 1$), logarithmic derivative identities
  sharing the sign factor $1 - d u$, and non-proportionality on $(0, 1)$.
* **Concrete positive and negative witnesses**: explicit points, singular ellipses, optimal and
  suboptimal inscribed rectangles, and non-membership witnesses.

## Main declarations

* `EuclideanGeometry.axisEllipse`, `EuclideanGeometry.axisEllipseBoundary`,
  `EuclideanGeometry.affineEllipse`, `EuclideanGeometry.upperTriLinearMap`,
  `EuclideanGeometry.det_upperTriLinearMap`, `EuclideanGeometry.axisEllipse_eq_affineEllipse`,
  `EuclideanGeometry.axisEllipse_eq_closedBall`, `EuclideanGeometry.affineEllipse_comp_isometry`.
* `EuclideanGeometry.volume_affineEllipse`, `EuclideanGeometry.measureReal_affineEllipse`,
  `EuclideanGeometry.measureReal_axisEllipse`,
  `EuclideanGeometry.intervalIntegrable_ellipse_vertical_chord`,
  `EuclideanGeometry.integral_ellipse_vertical_chord`.
* `EuclideanGeometry.exists_linearIsometryEquiv_comp_eq_upperTriLinearMap`,
  `EuclideanGeometry.exists_upperTriLinearMap_affineEllipse`.
* `EuclideanGeometry.upperHalfBall`, `EuclideanGeometry.upperSemicircle`,
  `EuclideanGeometry.mem_upperSemicircle_iff_sq`,
  `EuclideanGeometry.IsInscribedRectInSemicircle`, `EuclideanGeometry.IsInscribedRectInSemiEllipse`,
  `EuclideanGeometry.inscribedRect_subset_upperSemicircle`,
  `EuclideanGeometry.measureReal_symmRect`, `EuclideanGeometry.measureReal_inscribedRect`,
  `EuclideanGeometry.two_mul_le_sq_of_isInscribedRectInSemicircle`,
  `EuclideanGeometry.two_mul_eq_sq_iff_of_isInscribedRectInSemicircle`,
  `EuclideanGeometry.two_mul_le_mul_of_isInscribedRectInSemiEllipse`,
  `EuclideanGeometry.two_mul_eq_mul_iff_of_isInscribedRectInSemiEllipse`.
* `EuclideanGeometry.hasDerivAt_hemisphereBoxObj`, `EuclideanGeometry.hemisphereBoxObj_le_max`,
  `EuclideanGeometry.hemisphereBoxObj_eq_max_iff`,
  `EuclideanGeometry.hasDerivAt_hemisphereEllipsoidObj`,
  `EuclideanGeometry.hemisphereEllipsoidObj_le_max`,
  `EuclideanGeometry.hemisphereEllipsoidObj_eq_max_iff`,
  `EuclideanGeometry.logDeriv_hemisphereBoxObj`,
  `EuclideanGeometry.logDeriv_hemisphereEllipsoidObj`,
  `EuclideanGeometry.not_exists_const_mul_hemisphereBoxObj_eq_hemisphereEllipsoidObj`.
-/

@[expose] public section

open MeasureTheory Set

namespace EuclideanGeometry

/-! ### Internal Coordinate Helpers -/

private noncomputable abbrev stdE0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private noncomputable abbrev stdE1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

private lemma norm_sq_fin_two (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma eq_zero_of_sqrt_sq_add_sq_eq_zero {x y : ℝ} (h : Real.sqrt (x ^ 2 + y ^ 2) = 0) :
    x = 0 ∧ y = 0 := by
  have hsq : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = 0 := by rw [h]; norm_num
  rw [Real.sq_sqrt (by positivity)] at hsq
  exact ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩

private lemma mem_closedBall_zero_fin_two_iff_sq {r : ℝ} (hr : 0 ≤ r)
    {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ↔ u 0 ^ 2 + u 1 ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg u) hr, norm_sq_fin_two]

private lemma linearMap_fin_two_apply
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    A u i = A stdE0 i * u 0 + A stdE1 i * u 1 := by
  have hu : u = u 0 • stdE0 + u 1 • stdE1 := by
    ext j
    fin_cases j <;> simp [stdE0, stdE1]
  conv_lhs => rw [hu]
  simp [map_add, map_smul, mul_comm]

private lemma det_fin_two_eq
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det A = A stdE0 0 * A stdE1 1 - A stdE1 0 * A stdE0 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h0 : b 0 = stdE0 := by ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have h1 : b 1 = stdE1 := by ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  simp only [LinearMap.toMatrix_apply, h0, h1, b, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]

private noncomputable def orthoLinearIsometryEquiv (p q s : ℝ)
    (hpq : p ^ 2 + q ^ 2 = 1) (hs : s ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := WithLp.toLp 2 ![-(s * q) * u 0 + p * u 1, s * p * u 0 + q * u 1]
  invFun v := WithLp.toLp 2 ![s * (-q * v 0 + p * v 1), p * v 0 + q * v 1]
  left_inv u := by
    ext i; fin_cases i
    · change s * (-q * (-(s * q) * u 0 + p * u 1) + p * (s * p * u 0 + q * u 1)) = u 0
      linear_combination (s ^ 2 * u 0) * hpq + u 0 * hs
    · change p * (-(s * q) * u 0 + p * u 1) + q * (s * p * u 0 + q * u 1) = u 1
      linear_combination u 1 * hpq
  right_inv v := by
    ext i; fin_cases i
    · change -(s * q) * (s * (-q * v 0 + p * v 1)) + p * (p * v 0 + q * v 1) = v 0
      linear_combination v 0 * hpq + (q ^ 2 * v 0 - p * q * v 1) * hs
    · change s * p * (s * (-q * v 0 + p * v 1)) + q * (p * v 0 + q * v 1) = v 1
      linear_combination v 1 * hpq + (p ^ 2 * v 1 - p * q * v 0) * hs
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp <;> ring
  norm_map' u := by
    change ‖WithLp.toLp 2 ![-(s * q) * u 0 + p * u 1, s * p * u 0 + q * u 1]‖ = ‖u‖
    have hsq : ‖WithLp.toLp 2 ![-(s * q) * u 0 + p * u 1, s * p * u 0 + q * u 1]‖ ^ 2 =
        ‖u‖ ^ 2 := by
      rw [norm_sq_fin_two, norm_sq_fin_two]
      change (-(s * q) * u 0 + p * u 1) ^ 2 + (s * p * u 0 + q * u 1) ^ 2 = u 0 ^ 2 + u 1 ^ 2
      linear_combination (s ^ 2 * u 0 ^ 2 + u 1 ^ 2) * hpq + u 0 ^ 2 * hs
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-(s * q) * u 0 + p * u 1, s * p * u 0 + q * u 1]),
      norm_nonneg u]

/-! ### Planar Ellipses: Axis-Aligned and General Affine -/

section PlanarEllipses

/-- The closed axis-aligned planar ellipse centered at $c \in \mathbb{R}^2$ with semi-axes $a, b$:
$\{p \in \mathbb{R}^2 \mid (p_0 - c_0)^2 / a^2 + (p_1 - c_1)^2 / b^2 \le 1\}$. -/
def axisEllipse (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (p 0 - c 0) ^ 2 / a ^ 2 + (p 1 - c 1) ^ 2 / b ^ 2 ≤ 1}

theorem axisEllipse_def (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    axisEllipse c a b = {p | (p 0 - c 0) ^ 2 / a ^ 2 + (p 1 - c 1) ^ 2 / b ^ 2 ≤ 1} :=
  rfl

@[simp, grind =]
theorem mem_axisEllipse_iff {c p : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} :
    p ∈ axisEllipse c a b ↔ (p 0 - c 0) ^ 2 / a ^ 2 + (p 1 - c 1) ^ 2 / b ^ 2 ≤ 1 :=
  Iff.rfl

/-- The boundary curve of the axis-aligned planar ellipse centered at $c \in \mathbb{R}^2$ with
semi-axes $a, b$: $\{p \in \mathbb{R}^2 \mid (p_0 - c_0)^2 / a^2 + (p_1 - c_1)^2 / b^2 = 1\}$. -/
def axisEllipseBoundary (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (p 0 - c 0) ^ 2 / a ^ 2 + (p 1 - c 1) ^ 2 / b ^ 2 = 1}

theorem axisEllipseBoundary_def (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    axisEllipseBoundary c a b =
      {p | (p 0 - c 0) ^ 2 / a ^ 2 + (p 1 - c 1) ^ 2 / b ^ 2 = 1} :=
  rfl

@[simp, grind =]
theorem mem_axisEllipseBoundary_iff {c p : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} :
    p ∈ axisEllipseBoundary c a b ↔ (p 0 - c 0) ^ 2 / a ^ 2 + (p 1 - c 1) ^ 2 / b ^ 2 = 1 :=
  Iff.rfl

/-- The boundary of an axis-aligned ellipse is contained in the closed ellipse. -/
theorem axisEllipseBoundary_subset_axisEllipse (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    axisEllipseBoundary c a b ⊆ axisEllipse c a b := fun _ hp ↦ le_of_eq hp

/-- The closed affine planar ellipse centered at $c \in \mathbb{R}^2$ with linear generator
$A \colon \mathbb{R}^2 \to \mathbb{R}^2$: $(u \mapsto c + A u) '' \overline{B}(0, 1)$. -/
noncomputable def affineEllipse (c : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun u ↦ c + A u) '' Metric.closedBall 0 1

theorem affineEllipse_def (c : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    affineEllipse c A = (fun u ↦ c + A u) '' Metric.closedBall 0 1 :=
  rfl

@[simp, grind =]
theorem mem_affineEllipse_iff {c p : EuclideanSpace ℝ (Fin 2)}
    {A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)} :
    p ∈ affineEllipse c A ↔
      ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, c + A u = p :=
  Iff.rfl

/-- The upper-triangular planar linear map $(u_0, u_1) \mapsto (a u_0 + d u_1, b u_1)$ on
$\mathbb{R}^2$. Setting $d = 0$ yields the diagonal scaling $(u_0, u_1) \mapsto (a u_0, b u_1)$. -/
noncomputable def upperTriLinearMap (a b d : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := WithLp.toLp 2 ![a * u 0 + d * u 1, b * u 1]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp <;> ring

theorem upperTriLinearMap_def (a b d : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    upperTriLinearMap a b d u = WithLp.toLp 2 ![a * u 0 + d * u 1, b * u 1] :=
  rfl

@[simp, grind =]
theorem upperTriLinearMap_apply_zero (a b d : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    upperTriLinearMap a b d u 0 = a * u 0 + d * u 1 :=
  rfl

@[simp, grind =]
theorem upperTriLinearMap_apply_one (a b d : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    upperTriLinearMap a b d u 1 = b * u 1 :=
  rfl

/-- Determinant of the upper-triangular linear map `upperTriLinearMap a b d`: $\det = a b$. -/
@[simp]
theorem det_upperTriLinearMap (a b d : ℝ) :
    LinearMap.det (upperTriLinearMap a b d) = a * b := by
  rw [det_fin_two_eq]
  simp [stdE0, stdE1]

/-- The center $c$ lies in `axisEllipse c a b` unconditionally. -/
theorem center_mem_axisEllipse (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    c ∈ axisEllipse c a b := by
  simp

/-- The center $c$ lies in `affineEllipse c A` unconditionally. -/
theorem center_mem_affineEllipse (c : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    c ∈ affineEllipse c A :=
  ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩

/-- For positive semi-axes $a, b > 0$, `axisEllipse c a b` coincides with the affine ellipse
generated by the diagonal map `upperTriLinearMap a b 0`. -/
theorem axisEllipse_eq_affineEllipse (c : EuclideanSpace ℝ (Fin 2)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    axisEllipse c a b = affineEllipse c (upperTriLinearMap a b 0) := by
  ext p
  simp only [mem_axisEllipse_iff, mem_affineEllipse_iff]
  constructor
  · intro hp
    refine ⟨WithLp.toLp 2 ![(p 0 - c 0) / a, (p 1 - c 1) / b], ?_, ?_⟩
    · rw [mem_closedBall_zero_fin_two_iff_sq zero_le_one]
      simpa only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, one_pow] using hp
    · ext i; fin_cases i <;> simp [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne']
  · rintro ⟨u, hu, rfl⟩
    rw [mem_closedBall_zero_fin_two_iff_sq zero_le_one] at hu
    have h0 : ((c + upperTriLinearMap a b 0 u) 0 - c 0) ^ 2 / a ^ 2 = u 0 ^ 2 := by
      simp only [PiLp.add_apply, upperTriLinearMap_apply_zero, zero_mul, add_zero,
        add_sub_cancel_left, mul_pow]
      exact mul_div_cancel_left₀ (u 0 ^ 2) (pow_ne_zero 2 ha.ne')
    have h1 : ((c + upperTriLinearMap a b 0 u) 1 - c 1) ^ 2 / b ^ 2 = u 1 ^ 2 := by
      simp only [PiLp.add_apply, upperTriLinearMap_apply_one, add_sub_cancel_left, mul_pow]
      exact mul_div_cancel_left₀ (u 1 ^ 2) (pow_ne_zero 2 hb.ne')
    rw [h0, h1]
    simpa only [one_pow] using hu

/-- When $a = b = r > 0$, `axisEllipse c r r` coincides with `Metric.closedBall c r`. -/
theorem axisEllipse_eq_closedBall (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    axisEllipse c r r = Metric.closedBall c r := by
  ext p
  rw [mem_axisEllipse_iff, Metric.mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg (p - c)) hr.le, norm_sq_fin_two]
  simp only [PiLp.sub_apply]
  rw [← add_div, div_le_one (sq_pos_of_pos hr)]

/-- Pre-composing the linear generator of `affineEllipse` with any linear isometry equivalence
preserves the affine ellipse. -/
theorem affineEllipse_comp_isometry (c : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    affineEllipse c (A.comp R.toLinearMap) = affineEllipse c A := by
  have himg : R '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = Metric.closedBall 0 1 := by
    rw [R.image_closedBall, map_zero]
  rw [affineEllipse_def, affineEllipse_def]
  conv_rhs => rw [← himg, Set.image_image]
  rfl

/-- Every affine ellipse is convex. -/
theorem convex_affineEllipse (c : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ (affineEllipse c A) := by
  let f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (AffineMap.const ℝ _ c) + A.toAffineMap
  have h : affineEllipse c A = f '' Metric.closedBall 0 1 := by
    ext p
    simp [f, affineEllipse_def]
  rw [h]
  exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).affine_image f

/-- Every affine ellipse is compact. -/
theorem isCompact_affineEllipse (c : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsCompact (affineEllipse c A) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image
    (continuous_const.add A.continuous_of_finiteDimensional)

/-- Every affine ellipse is closed. -/
theorem isClosed_affineEllipse (c : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsClosed (affineEllipse c A) :=
  (isCompact_affineEllipse c A).isClosed

/-- Every affine ellipse is Borel measurable. -/
theorem measurableSet_affineEllipse (c : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (affineEllipse c A) :=
  (isClosed_affineEllipse c A).measurableSet

/-- Every axis-aligned ellipse is closed (unconditionally in $a, b$). -/
theorem isClosed_axisEllipse (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    IsClosed (axisEllipse c a b) := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact isClosed_le ((((h0.sub continuous_const).pow 2).div_const (a ^ 2)).add
    (((h1.sub continuous_const).pow 2).div_const (b ^ 2))) continuous_const

/-- For $a, b > 0$, `axisEllipse c a b` is convex. -/
theorem convex_axisEllipse (c : EuclideanSpace ℝ (Fin 2)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Convex ℝ (axisEllipse c a b) := by
  rw [axisEllipse_eq_affineEllipse c ha hb]
  exact convex_affineEllipse c (upperTriLinearMap a b 0)

/-- For $a, b > 0$, `axisEllipse c a b` is compact. -/
theorem isCompact_axisEllipse (c : EuclideanSpace ℝ (Fin 2)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsCompact (axisEllipse c a b) := by
  rw [axisEllipse_eq_affineEllipse c ha hb]
  exact isCompact_affineEllipse c (upperTriLinearMap a b 0)

/-- Every axis-aligned ellipse is Borel measurable (unconditionally in $a, b$). -/
theorem measurableSet_axisEllipse (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    MeasurableSet (axisEllipse c a b) :=
  (isClosed_axisEllipse c a b).measurableSet

end PlanarEllipses

/-! ### Exact 2D Lebesgue Measure and Vertical-Chord Integral -/

section EllipseMeasure

/-- Exact extended planar Lebesgue measure of an affine ellipse:
$\lambda_2(\mathrm{affineEllipse}(c, A)) = |\det A| \cdot \pi$ unconditionally (including singular
maps with $\det A = 0$). -/
theorem volume_affineEllipse (c : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    volume (affineEllipse c A) = ENNReal.ofReal |LinearMap.det A| * ENNReal.ofReal Real.pi := by
  have himg : affineEllipse c A = (c + ·) '' (A '' Metric.closedBall 0 1) := by
    rw [affineEllipse_def, Set.image_image]
  rw [himg, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    EuclideanSpace.volume_closedBall_fin_two]
  simp

/-- Exact real-valued planar Lebesgue measure of an affine ellipse:
$\lambda_2(\mathrm{affineEllipse}(c, A)) = |\det A|\,\pi$ unconditionally (including singular maps
with $\det A = 0$). -/
theorem measureReal_affineEllipse (c : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    volume.real (affineEllipse c A) = |LinearMap.det A| * Real.pi := by
  rw [measureReal_def, volume_affineEllipse, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal Real.pi_pos.le]

/-- Exact real-valued planar Lebesgue measure of an axis-aligned ellipse with $a, b > 0$:
$\lambda_2(\mathrm{axisEllipse}(c, a, b)) = \pi a b$. -/
theorem measureReal_axisEllipse (c : EuclideanSpace ℝ (Fin 2)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    volume.real (axisEllipse c a b) = Real.pi * a * b := by
  rw [axisEllipse_eq_affineEllipse c ha hb, measureReal_affineEllipse, det_upperTriLinearMap,
    abs_of_pos (mul_pos ha hb)]
  ring

/-- The vertical-chord length $x \mapsto 2 b \sqrt{1 - (x / a)^2}$ is interval-integrable on
$[-a, a]$ for all $a, b \in \mathbb{R}$. -/
theorem intervalIntegrable_ellipse_vertical_chord (a b : ℝ) :
    IntervalIntegrable (fun x ↦ 2 * b * Real.sqrt (1 - (x / a) ^ 2)) volume (-a) a :=
  (continuous_const.mul (Real.continuous_sqrt.comp
    (continuous_const.sub ((continuous_id.div_const a).pow 2)))).intervalIntegrable (-a) a

/-- Vertical-chord area integral for an ellipse: for all $a \ne 0$ and $b \in \mathbb{R}$,
$\int_{-a}^a 2 b \sqrt{1 - (x / a)^2}\,dx = \pi a b$. -/
theorem integral_ellipse_vertical_chord {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∫ x in (-a)..a, 2 * b * Real.sqrt (1 - (x / a) ^ 2) = Real.pi * a * b := by
  rw [intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_div (f := fun u : ℝ ↦ Real.sqrt (1 - u ^ 2))
    (a := -a) (b := a) ha
  rw [neg_div, div_self ha, smul_eq_mul] at h
  rw [h, integral_sqrt_one_sub_sq]
  ring

end EllipseMeasure

/-! ### Explicit Planar RQ Upper-Triangularization -/

section UpperTriangularization

/-- Explicit planar RQ factorization: for every linear map $A \colon \mathbb{R}^2 \to \mathbb{R}^2$,
there exist a linear isometry equivalence $R \colon \mathbb{R}^2 \simeq_{\mathrm{li}} \mathbb{R}^2$
and scalars $a, b, d \in \mathbb{R}$ with $a \ge 0$, $b \ge 0$, $|\det A| = a b$, and
$A \circ R = \mathrm{upperTri}(a, b, d)$. -/
theorem exists_linearIsometryEquiv_comp_eq_upperTriLinearMap
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ∃ (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (a b d : ℝ),
      0 ≤ a ∧ 0 ≤ b ∧ |LinearMap.det A| = a * b ∧
        A.comp R.toLinearMap = upperTriLinearMap a b d := by
  set a₀₀ : ℝ := A stdE0 0
  set a₀₁ : ℝ := A stdE1 0
  set a₁₀ : ℝ := A stdE0 1
  set a₁₁ : ℝ := A stdE1 1
  have hdet : LinearMap.det A = a₀₀ * a₁₁ - a₀₁ * a₁₀ := det_fin_two_eq A
  set r₁ : ℝ := Real.sqrt (a₁₀ ^ 2 + a₁₁ ^ 2)
  by_cases hr₁ : r₁ = 0
  · obtain ⟨ha₁₀, ha₁₁⟩ := eq_zero_of_sqrt_sq_add_sq_eq_zero hr₁
    have hdet0 : LinearMap.det A = 0 := by rw [hdet, ha₁₀, ha₁₁]; ring
    set r₀ : ℝ := Real.sqrt (a₀₀ ^ 2 + a₀₁ ^ 2)
    by_cases hr₀ : r₀ = 0
    · obtain ⟨ha₀₀, ha₀₁⟩ := eq_zero_of_sqrt_sq_add_sq_eq_zero hr₀
      refine ⟨LinearIsometryEquiv.refl ℝ _, 0, 0, 0, le_rfl, le_rfl, by simp [hdet0], ?_⟩
      ext u i; fin_cases i
      · change A u 0 = 0 * u 0 + 0 * u 1
        rw [linearMap_fin_two_apply]; change a₀₀ * u 0 + a₀₁ * u 1 = _; rw [ha₀₀, ha₀₁]
      · change A u 1 = 0 * u 1
        rw [linearMap_fin_two_apply]; change a₁₀ * u 0 + a₁₁ * u 1 = _; rw [ha₁₀, ha₁₁]; ring
    · have hr₀_pos : 0 < r₀ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr₀)
      have hr₀_sq : r₀ ^ 2 = a₀₀ ^ 2 + a₀₁ ^ 2 := Real.sq_sqrt (by positivity)
      set p : ℝ := -a₀₁ / r₀
      set q : ℝ := a₀₀ / r₀
      have hpq : p ^ 2 + q ^ 2 = 1 := by
        dsimp [p, q]; field_simp [hr₀_pos.ne']; linarith
      let R := orthoLinearIsometryEquiv p q (-1) hpq (by norm_num)
      refine ⟨R, r₀, 0, 0, hr₀_pos.le, le_rfl, by simp [hdet0], ?_⟩
      ext u i; fin_cases i
      · change A (R u) 0 = r₀ * u 0 + 0 * u 1
        rw [linearMap_fin_two_apply]
        change a₀₀ * (-(-1 * q) * u 0 + p * u 1) + a₀₁ * (-1 * p * u 0 + q * u 1) = _
        dsimp [p, q]; field_simp [hr₀_pos.ne']
        linear_combination -u 0 * hr₀_sq
      · change A (R u) 1 = 0 * u 1
        rw [linearMap_fin_two_apply]
        change a₁₀ * (R u 0) + a₁₁ * (R u 1) = _; rw [ha₁₀, ha₁₁]; ring
  · have hr₁_pos : 0 < r₁ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr₁)
    have hr₁_sq : r₁ ^ 2 = a₁₀ ^ 2 + a₁₁ ^ 2 := Real.sq_sqrt (by positivity)
    set p : ℝ := a₁₀ / r₁
    set q : ℝ := a₁₁ / r₁
    have hpq : p ^ 2 + q ^ 2 = 1 := by
      dsimp [p, q]; field_simp [hr₁_pos.ne']; linarith
    set s : ℝ := if LinearMap.det A ≤ 0 then 1 else -1
    have hs : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hs_det : -(s * LinearMap.det A) = |LinearMap.det A| := by
      dsimp [s]; split_ifs with h
      · rw [one_mul, abs_of_nonpos h]
      · rw [neg_one_mul, neg_neg, abs_of_pos (lt_of_not_ge h)]
    let R := orthoLinearIsometryEquiv p q s hpq hs
    set a : ℝ := |LinearMap.det A| / r₁
    set d : ℝ := a₀₀ * p + a₀₁ * q
    refine ⟨R, a, r₁, d, div_nonneg (abs_nonneg _) hr₁_pos.le, hr₁_pos.le,
      (div_mul_cancel₀ _ hr₁_pos.ne').symm, ?_⟩
    ext u i; fin_cases i
    · change A (R u) 0 = a * u 0 + d * u 1
      rw [linearMap_fin_two_apply]
      change a₀₀ * (-(s * q) * u 0 + p * u 1) + a₀₁ * (s * p * u 0 + q * u 1) = _
      have hc0 : a₀₀ * -(s * q) + a₀₁ * (s * p) = a := by
        dsimp [a, p, q]; rw [← hs_det, hdet]; field_simp [hr₁_pos.ne']; ring
      linear_combination u 0 * hc0
    · change A (R u) 1 = r₁ * u 1
      rw [linearMap_fin_two_apply]
      change a₁₀ * (-(s * q) * u 0 + p * u 1) + a₁₁ * (s * p * u 0 + q * u 1) = _
      dsimp [p, q]; field_simp [hr₁_pos.ne']
      linear_combination -u 1 * hr₁_sq

/-- Every planar affine ellipse `affineEllipse c A` can be represented using an upper-triangular
linear map `upperTriLinearMap a b d` with $a \ge 0$, $b \ge 0$, and $|\det A| = a b$. -/
theorem exists_upperTriLinearMap_affineEllipse (c : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ∃ a b d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ |LinearMap.det A| = a * b ∧
      affineEllipse c A = affineEllipse c (upperTriLinearMap a b d) := by
  rcases exists_linearIsometryEquiv_comp_eq_upperTriLinearMap A with
    ⟨R, a, b, d, ha, hb, hdet, hcomp⟩
  exact ⟨a, b, d, ha, hb, hdet, by rw [← hcomp, affineEllipse_comp_isometry]⟩

end UpperTriangularization

/-! ### Upper Half-Balls, Semicircles, and Inscribed Rectangles (Stewart--Niven) -/

section SemicircleAndRectangles

/-- The closed upper half-ball (hemisphere) of radius $R$ in $\mathbb{R}^{d + 1}$:
$\{p \in \mathbb{R}^{d + 1} \mid \|p\| \le R \land p_d \ge 0\}$. -/
def upperHalfBall (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {p | ‖p‖ ≤ R ∧ 0 ≤ p (Fin.last d)}

theorem upperHalfBall_def (d : ℕ) (R : ℝ) :
    upperHalfBall d R = {p | ‖p‖ ≤ R ∧ 0 ≤ p (Fin.last d)} :=
  rfl

@[simp, grind =]
theorem mem_upperHalfBall_iff {d : ℕ} {R : ℝ} {p : EuclideanSpace ℝ (Fin (d + 1))} :
    p ∈ upperHalfBall d R ↔ ‖p‖ ≤ R ∧ 0 ≤ p (Fin.last d) :=
  Iff.rfl

/-- Every closed upper half-ball is closed. -/
theorem isClosed_upperHalfBall (d : ℕ) (R : ℝ) : IsClosed (upperHalfBall d R) :=
  (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)))

/-- Every closed upper half-ball is compact. -/
theorem isCompact_upperHalfBall (d : ℕ) (R : ℝ) : IsCompact (upperHalfBall d R) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R).of_isClosed_subset
    (isClosed_upperHalfBall d R) fun _ hp ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hp.1

/-- Every closed upper half-ball is convex. -/
theorem convex_upperHalfBall (d : ℕ) (R : ℝ) : Convex ℝ (upperHalfBall d R) := by
  have heq : upperHalfBall d R =
      Metric.closedBall 0 R ∩ {p : EuclideanSpace ℝ (Fin (d + 1)) | 0 ≤ p (Fin.last d)} := by
    ext p; simp [Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact (convex_closedBall 0 R).inter fun x hx y hy a b ha hb _ ↦
    add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- Every closed upper half-ball is Borel measurable. -/
theorem measurableSet_upperHalfBall (d : ℕ) (R : ℝ) : MeasurableSet (upperHalfBall d R) :=
  (isClosed_upperHalfBall d R).measurableSet

/-- The closed upper semicircle of radius $R$ in $\mathbb{R}^2$, i.e., `upperHalfBall 1 R`. -/
def upperSemicircle (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  upperHalfBall 1 R

theorem upperSemicircle_def (R : ℝ) : upperSemicircle R = upperHalfBall 1 R :=
  rfl

@[simp, grind =]
theorem mem_upperSemicircle_iff {R : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ upperSemicircle R ↔ ‖p‖ ≤ R ∧ 0 ≤ p 1 :=
  Iff.rfl

/-- Coordinate characterization of `upperSemicircle R` for $R \ge 0$:
$p \in \mathrm{upperSemicircle}(R) \iff p_0^2 + p_1^2 \le R^2 \land p_1 \ge 0$. -/
theorem mem_upperSemicircle_iff_sq {R : ℝ} (hR : 0 ≤ R) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ upperSemicircle R ↔ p 0 ^ 2 + p 1 ^ 2 ≤ R ^ 2 ∧ 0 ≤ p 1 := by
  rw [mem_upperSemicircle_iff, ← sq_le_sq₀ (norm_nonneg p) hR, norm_sq_fin_two]

/-- Predicate expressing that the symmetric rectangle $[-x, x] \times [0, y]$ is inscribed in the
upper semicircle of radius $R$: $x > 0$, $y > 0$, and $x^2 + y^2 = R^2$. -/
def IsInscribedRectInSemicircle (R x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = R ^ 2

theorem isInscribedRectInSemicircle_def (R x y : ℝ) :
    IsInscribedRectInSemicircle R x y = (0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = R ^ 2) :=
  rfl

@[simp, grind =]
theorem isInscribedRectInSemicircle_iff {R x y : ℝ} :
    IsInscribedRectInSemicircle R x y ↔ 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = R ^ 2 :=
  Iff.rfl

/-- Every rectangle inscribed in the upper semicircle of radius $R \ge 0$ is contained in
`upperSemicircle R`. -/
theorem inscribedRect_subset_upperSemicircle {R x y : ℝ} (hR : 0 ≤ R)
    (h : IsInscribedRectInSemicircle R x y) :
    {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (-x) x ∧ p 1 ∈ Icc 0 y} ⊆ upperSemicircle R := by
  intro p ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩
  rw [mem_upperSemicircle_iff_sq hR]
  exact ⟨by nlinarith [h.2.2], hy₁⟩

/-- Exact real-valued planar Lebesgue measure of a symmetric axis-aligned rectangle
$[-x, x] \times [0, y]$ for $x \ge 0$ and $y \ge 0$: area equals $2 x y$. -/
theorem measureReal_symmRect {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    volume.real {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (-x) x ∧ p 1 ∈ Icc 0 y} =
      2 * x * y := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume (volume.prod volume) :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpre : {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (-x) x ∧ p 1 ∈ Icc 0 y} =
      e ⁻¹' (Icc (-x) x ×ˢ Icc 0 y) := rfl
  rw [measureReal_def, hpre,
    he.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

/-- The area of an inscribed rectangle $[-x, x] \times [0, y]$ satisfying
`IsInscribedRectInSemicircle R x y` equals $2 x y$. -/
theorem measureReal_inscribedRect {R x y : ℝ} (h : IsInscribedRectInSemicircle R x y) :
    volume.real {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (-x) x ∧ p 1 ∈ Icc 0 y} =
      2 * x * y :=
  measureReal_symmRect h.1.le h.2.1.le

/-- Stewart's sharp area bound for a rectangle inscribed in a semicircle: $2 x y \le R^2$. -/
theorem two_mul_le_sq_of_isInscribedRectInSemicircle {R x y : ℝ}
    (h : IsInscribedRectInSemicircle R x y) :
    2 * x * y ≤ R ^ 2 := by
  nlinarith [sq_nonneg (x - y), h.2.2]

/-- Equality in Stewart's semicircle area bound holds if and only if $x = y$. -/
theorem two_mul_eq_sq_iff_eq_of_isInscribedRectInSemicircle {R x y : ℝ}
    (h : IsInscribedRectInSemicircle R x y) :
    2 * x * y = R ^ 2 ↔ x = y := by
  rcases h with ⟨_, _, hsq⟩
  exact ⟨fun heq ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
    fun heq ↦ by rw [heq] at hsq ⊢; linarith⟩

/-- Sharp equality characterization for a rectangle inscribed in a semicircle of radius $R \ge 0$:
$2 x y = R^2$ if and only if $x = y = R \sqrt{2} / 2$. -/
theorem two_mul_eq_sq_iff_of_isInscribedRectInSemicircle {R x y : ℝ} (hR : 0 ≤ R)
    (h : IsInscribedRectInSemicircle R x y) :
    2 * x * y = R ^ 2 ↔ x = R * Real.sqrt 2 / 2 ∧ y = R * Real.sqrt 2 / 2 := by
  rw [two_mul_eq_sq_iff_eq_of_isInscribedRectInSemicircle h]
  rcases h with ⟨hx, _, hsq⟩
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro rfl
    have hval : x = R * Real.sqrt 2 / 2 := by
      have : (R * Real.sqrt 2 / 2) ^ 2 = R ^ 2 / 2 := by
        linear_combination (R ^ 2 / 4) * hsqrt
      nlinarith [show 0 ≤ R * Real.sqrt 2 / 2 by positivity]
    exact ⟨hval, hval⟩
  · rintro ⟨hx', hy'⟩; rw [hx', hy']

/-- Predicate expressing that the symmetric rectangle $[-x, x] \times [0, y]$ is inscribed in the
upper semi-ellipse with semi-axes $(A, B)$: $x > 0$, $y > 0$, and $x^2 / A^2 + y^2 / B^2 = 1$. -/
def IsInscribedRectInSemiEllipse (A B x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ x ^ 2 / A ^ 2 + y ^ 2 / B ^ 2 = 1

theorem isInscribedRectInSemiEllipse_def (A B x y : ℝ) :
    IsInscribedRectInSemiEllipse A B x y = (0 < x ∧ 0 < y ∧ x ^ 2 / A ^ 2 + y ^ 2 / B ^ 2 = 1) :=
  rfl

@[simp, grind =]
theorem isInscribedRectInSemiEllipse_iff {A B x y : ℝ} :
    IsInscribedRectInSemiEllipse A B x y ↔ 0 < x ∧ 0 < y ∧ x ^ 2 / A ^ 2 + y ^ 2 / B ^ 2 = 1 :=
  Iff.rfl

/-- Affine rescaling equivalence: for $A, B > 0$, a rectangle is inscribed in the semi-ellipse
$(A, B)$ if and only if $(x/A, y/B)$ is inscribed in the unit upper semicircle. -/
theorem isInscribedRectInSemiEllipse_iff_semicircle {A B x y : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    IsInscribedRectInSemiEllipse A B x y ↔ IsInscribedRectInSemicircle 1 (x / A) (y / B) := by
  simp only [isInscribedRectInSemiEllipse_iff, isInscribedRectInSemicircle_iff,
    div_pos_iff_of_pos_right hA, div_pos_iff_of_pos_right hB, div_pow, one_pow]

/-- Every rectangle inscribed in the upper semi-ellipse with semi-axes $(A, B)$ is contained in the
upper half of `axisEllipse 0 A B`. -/
theorem inscribedRect_subset_semiEllipse {A B x y : ℝ} (h : IsInscribedRectInSemiEllipse A B x y) :
    {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (-x) x ∧ p 1 ∈ Icc 0 y} ⊆
      axisEllipse 0 A B ∩ {p | 0 ≤ p 1} := by
  intro p ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩
  refine ⟨?_, hy₁⟩
  rw [mem_axisEllipse_iff]
  simp only [PiLp.zero_apply, sub_zero]
  have h1 : p 0 ^ 2 / A ^ 2 ≤ x ^ 2 / A ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg A)
  have h2 : p 1 ^ 2 / B ^ 2 ≤ y ^ 2 / B ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg B)
  linarith [h.2.2]

/-- Niven's sharp area bound for a rectangle inscribed in a semi-ellipse: for $A, B > 0$,
$2 x y \le A B$. -/
theorem two_mul_le_mul_of_isInscribedRectInSemiEllipse {A B x y : ℝ}
    (hA : 0 < A) (hB : 0 < B) (h : IsInscribedRectInSemiEllipse A B x y) :
    2 * x * y ≤ A * B := by
  have hs := two_mul_le_sq_of_isInscribedRectInSemicircle
    ((isInscribedRectInSemiEllipse_iff_semicircle hA hB).mp h)
  have hmul := mul_le_mul_of_nonneg_right hs (mul_pos hA hB).le
  have hlhs : 2 * (x / A) * (y / B) * (A * B) = 2 * x * y := by field_simp [hA.ne', hB.ne']
  linarith

private lemma two_mul_div_eq_one_iff {A B x y : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    2 * (x / A) * (y / B) = 1 ^ 2 ↔ 2 * x * y = A * B := by
  constructor
  · intro heq
    have hmul := congrArg (· * (A * B)) heq
    have hlhs : 2 * (x / A) * (y / B) * (A * B) = 2 * x * y := by field_simp [hA, hB]
    linarith
  · intro heq; field_simp [hA, hB]; linarith

/-- Equality in Niven's semi-ellipse area bound holds if and only if $x / A = y / B$. -/
theorem two_mul_eq_mul_iff_div_eq_of_isInscribedRectInSemiEllipse {A B x y : ℝ}
    (hA : 0 < A) (hB : 0 < B) (h : IsInscribedRectInSemiEllipse A B x y) :
    2 * x * y = A * B ↔ x / A = y / B := by
  rw [← two_mul_div_eq_one_iff hA.ne' hB.ne']
  exact two_mul_eq_sq_iff_eq_of_isInscribedRectInSemicircle
    ((isInscribedRectInSemiEllipse_iff_semicircle hA hB).mp h)

/-- Sharp equality characterization for a rectangle inscribed in a semi-ellipse ($A, B > 0$):
$2 x y = A B$ if and only if $x = A \sqrt{2} / 2$ and $y = B \sqrt{2} / 2$. -/
theorem two_mul_eq_mul_iff_of_isInscribedRectInSemiEllipse {A B x y : ℝ}
    (hA : 0 < A) (hB : 0 < B) (h : IsInscribedRectInSemiEllipse A B x y) :
    2 * x * y = A * B ↔ x = A * Real.sqrt 2 / 2 ∧ y = B * Real.sqrt 2 / 2 := by
  have hs := two_mul_eq_sq_iff_of_isInscribedRectInSemicircle zero_le_one
    ((isInscribedRectInSemiEllipse_iff_semicircle hA hB).mp h)
  rw [← two_mul_div_eq_one_iff hA.ne' hB.ne', hs, one_mul]
  constructor
  · rintro ⟨hx, hy⟩
    rw [div_eq_iff hA.ne'] at hx; rw [div_eq_iff hB.ne'] at hy
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx, hy⟩
    exact ⟨by rw [hx]; field_simp [hA.ne'], by rw [hy]; field_simp [hB.ne']⟩

end SemicircleAndRectangles

/-! ### Dimension-$d$ Hemisphere Extremality Identity -/

section HemisphereExtremality

/-- Derivative of the cylinder/box objective $f(u) = u (1 - u)^{d - 1}$ for $d \ge 2$:
$f'(u) = (1 - d u)(1 - u)^{d - 2}$. -/
theorem hasDerivAt_hemisphereBoxObj {d : ℕ} (hd : 2 ≤ d) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * (1 - t) ^ (d - 1))
      ((1 - (d : ℝ) * u) * (1 - u) ^ (d - 2)) u := by
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (d - 1))
      (((d - 1 : ℕ) : ℝ) * (1 - u) ^ (d - 1 - 1) * (-1)) u :=
    ((hasDerivAt_id u).const_sub (1 : ℝ)).pow (d - 1)
  have hmul : HasDerivAt (fun t : ℝ ↦ t * (1 - t) ^ (d - 1))
      (1 * (1 - u) ^ (d - 1) + u * (((d - 1 : ℕ) : ℝ) * (1 - u) ^ (d - 1 - 1) * (-1))) u :=
    (hasDerivAt_id u).fun_mul hpow
  refine hmul.congr_deriv ?_
  have h1 : (1 - u) ^ (d - 1) = (1 - u) * (1 - u) ^ (d - 2) := by
    rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [h1, show d - 1 - 1 = d - 2 by omega, hcast]
  ring

/-- The cylinder/box objective $u \mapsto u(1 - u)^{d - 1}$ is strictly increasing on $[0, 1/d]$ for
$d \ge 2$. -/
theorem hemisphereBoxObj_strictMonoOn {d : ℕ} (hd : 2 ≤ d) :
    StrictMonoOn (fun t : ℝ ↦ t * (1 - t) ^ (d - 1)) (Icc 0 (1 / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / (d : ℝ))) (by fun_prop) fun u hu ↦ ?_
  rw [interior_Icc] at hu
  rw [(hasDerivAt_hemisphereBoxObj hd u).deriv]
  have hdu : (d : ℝ) * u < 1 := (lt_div_iff₀' hd_pos).mp hu.2
  have h1d : 1 / (d : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ d)) hd_pos.le
  exact mul_pos (by linarith) (pow_pos (by linarith [hu.2]) _)

/-- The cylinder/box objective $u \mapsto u(1 - u)^{d - 1}$ is strictly decreasing on $[1/d, 1]$ for
$d \ge 2$. -/
theorem hemisphereBoxObj_strictAntiOn {d : ℕ} (hd : 2 ≤ d) :
    StrictAntiOn (fun t : ℝ ↦ t * (1 - t) ^ (d - 1)) (Icc (1 / (d : ℝ)) 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  refine strictAntiOn_of_deriv_neg (convex_Icc (1 / (d : ℝ)) 1) (by fun_prop) fun u hu ↦ ?_
  rw [interior_Icc] at hu
  rw [(hasDerivAt_hemisphereBoxObj hd u).deriv]
  have hdu : 1 < (d : ℝ) * u := (div_lt_iff₀' hd_pos).mp hu.1
  exact mul_neg_of_neg_of_pos (by linarith) (pow_pos (sub_pos.mpr hu.2) _)

/-- Sharp upper bound for the cylinder/box objective on $[0, 1]$: for every $d \ge 2$ and
$u \in [0, 1]$, $u (1 - u)^{d - 1} \le \frac{1}{d} (1 - \frac{1}{d})^{d - 1}$. -/
theorem hemisphereBoxObj_le_max {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    u * (1 - u) ^ (d - 1) ≤ (1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) ^ (d - 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h1d_le : 1 / (d : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ d)) hd_pos.le
  rcases le_total u (1 / (d : ℝ)) with hle | hge
  · exact (hemisphereBoxObj_strictMonoOn hd).monotoneOn ⟨hu.1, hle⟩ ⟨by positivity, le_rfl⟩ hle
  · exact (hemisphereBoxObj_strictAntiOn hd).antitoneOn ⟨le_rfl, h1d_le⟩ ⟨hge, hu.2⟩ hge

/-- Unique maximizer of the cylinder/box objective on $[0, 1]$: for $d \ge 2$ and $u \in [0, 1]$,
$u (1 - u)^{d - 1} = \frac{1}{d}(1 - \frac{1}{d})^{d - 1}$ if and only if $u = 1 / d$. -/
theorem hemisphereBoxObj_eq_max_iff {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    u * (1 - u) ^ (d - 1) = (1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) ^ (d - 1) ↔ u = 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h1d_le : 1 / (d : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ d)) hd_pos.le
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rcases lt_trichotomy u (1 / (d : ℝ)) with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt ((hemisphereBoxObj_strictMonoOn hd)
      ⟨hu.1, hlt.le⟩ ⟨by positivity, le_rfl⟩ hlt))
  · rfl
  · exact absurd heq (ne_of_lt ((hemisphereBoxObj_strictAntiOn hd)
      ⟨le_rfl, h1d_le⟩ ⟨hgt.le, hu.2⟩ hgt))

/-- Derivative of the inscribed ellipsoid objective $g(u) = u / (1 + u)^{d + 1}$ at any $u \ne -1$:
$g'(u) = (1 - d u) / (1 + u)^{d + 2}$. -/
theorem hasDerivAt_hemisphereEllipsoidObj (d : ℕ) {u : ℝ} (hu : 1 + u ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t / (1 + t) ^ (d + 1))
      ((1 - (d : ℝ) * u) / (1 + u) ^ (d + 2)) u := by
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (d + 1))
      (((d + 1 : ℕ) : ℝ) * (1 + u) ^ d * 1) u :=
    ((hasDerivAt_id u).const_add (1 : ℝ)).pow (d + 1)
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / (1 + t) ^ (d + 1))
      ((1 * (1 + u) ^ (d + 1) - u * (((d + 1 : ℕ) : ℝ) * (1 + u) ^ d * 1)) /
        ((1 + u) ^ (d + 1)) ^ 2) u :=
    (hasDerivAt_id u).fun_div hpow (pow_ne_zero (d + 1) hu)
  refine hdiv.congr_deriv ?_
  push_cast
  field_simp [hu]
  ring

/-- The inscribed ellipsoid objective $u \mapsto u / (1 + u)^{d + 1}$ is strictly increasing on
$[0, 1/d]$ for $d \ge 1$. -/
theorem hemisphereEllipsoidObj_strictMonoOn {d : ℕ} (hd : 1 ≤ d) :
    StrictMonoOn (fun t : ℝ ↦ t / (1 + t) ^ (d + 1)) (Icc 0 (1 / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / (d : ℝ))) ?_ fun u hu ↦ ?_
  · exact continuousOn_id.div ((continuousOn_const.add continuousOn_id).pow (d + 1))
      fun t ht ↦ pow_ne_zero (d + 1) (by linarith [ht.1])
  · rw [interior_Icc] at hu
    have hpos : 0 < 1 + u := by linarith [hu.1]
    rw [(hasDerivAt_hemisphereEllipsoidObj d hpos.ne').deriv]
    exact div_pos (by linarith [(lt_div_iff₀' hd_pos).mp hu.2]) (pow_pos hpos _)

/-- The inscribed ellipsoid objective $u \mapsto u / (1 + u)^{d + 1}$ is strictly decreasing on
$[1/d, \infty)$ for $d \ge 1$. -/
theorem hemisphereEllipsoidObj_strictAntiOn {d : ℕ} (hd : 1 ≤ d) :
    StrictAntiOn (fun t : ℝ ↦ t / (1 + t) ^ (d + 1)) (Ici (1 / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1d : 0 < 1 / (d : ℝ) := by positivity
  refine strictAntiOn_of_deriv_neg (convex_Ici (1 / (d : ℝ))) ?_ fun u hu ↦ ?_
  · exact continuousOn_id.div ((continuousOn_const.add continuousOn_id).pow (d + 1))
      fun t ht ↦ pow_ne_zero (d + 1) (by linarith [ht.out])
  · rw [interior_Ici] at hu
    have hpos : 0 < 1 + u := by linarith [hu.out]
    rw [(hasDerivAt_hemisphereEllipsoidObj d hpos.ne').deriv]
    exact div_neg_of_neg_of_pos (by linarith [(div_lt_iff₀' hd_pos).mp hu]) (pow_pos hpos _)

/-- Sharp upper bound for the inscribed ellipsoid objective on $[0, \infty)$: for every $d \ge 1$
and $u \ge 0$, $u / (1 + u)^{d + 1} \le (1 / d) / (1 + 1 / d)^{d + 1}$. -/
theorem hemisphereEllipsoidObj_le_max {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 ≤ u) :
    u / (1 + u) ^ (d + 1) ≤ (1 / (d : ℝ)) / (1 + 1 / (d : ℝ)) ^ (d + 1) := by
  rcases le_total u (1 / (d : ℝ)) with hle | hge
  · exact (hemisphereEllipsoidObj_strictMonoOn hd).monotoneOn ⟨hu, hle⟩ ⟨by positivity, le_rfl⟩ hle
  · exact (hemisphereEllipsoidObj_strictAntiOn hd).antitoneOn le_rfl hge hge

/-- Unique maximizer of the inscribed ellipsoid objective on $[0, \infty)$: for $d \ge 1$ and
$u \ge 0$, $u / (1 + u)^{d + 1} = (1 / d) / (1 + 1 / d)^{d + 1}$ if and only if $u = 1 / d$. -/
theorem hemisphereEllipsoidObj_eq_max_iff {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 ≤ u) :
    u / (1 + u) ^ (d + 1) = (1 / (d : ℝ)) / (1 + 1 / (d : ℝ)) ^ (d + 1) ↔ u = 1 / (d : ℝ) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rcases lt_trichotomy u (1 / (d : ℝ)) with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt ((hemisphereEllipsoidObj_strictMonoOn hd)
      ⟨hu, hlt.le⟩ ⟨by positivity, le_rfl⟩ hlt))
  · rfl
  · exact absurd heq (ne_of_lt ((hemisphereEllipsoidObj_strictAntiOn hd) le_rfl hgt.le hgt))

/-- Logarithmic derivative of the cylinder/box objective $f(u) = u(1 - u)^{d - 1}$:
for $d \ge 2$, $u \ne 0$, and $u \ne 1$, $f'(u) / f(u) = (1 - d u) / (u (1 - u))$. -/
theorem logDeriv_hemisphereBoxObj {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    deriv (fun t : ℝ ↦ t * (1 - t) ^ (d - 1)) u / (u * (1 - u) ^ (d - 1)) =
      (1 - (d : ℝ) * u) / (u * (1 - u)) := by
  rw [(hasDerivAt_hemisphereBoxObj hd u).deriv,
    show (1 - u) ^ (d - 1) = (1 - u) * (1 - u) ^ (d - 2) by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']]
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  field_simp [hu0, h1u]

/-- Logarithmic derivative of the inscribed ellipsoid objective $g(u) = u / (1 + u)^{d + 1}$:
for $d \in \mathbb{N}$, $u \ne 0$, and $1 + u \ne 0$, $g'(u) / g(u) = (1 - d u) / (u (1 + u))$. -/
theorem logDeriv_hemisphereEllipsoidObj (d : ℕ) {u : ℝ} (hu0 : u ≠ 0) (hu1 : 1 + u ≠ 0) :
    deriv (fun t : ℝ ↦ t / (1 + t) ^ (d + 1)) u / (u / (1 + u) ^ (d + 1)) =
      (1 - (d : ℝ) * u) / (u * (1 + u)) := by
  rw [(hasDerivAt_hemisphereEllipsoidObj d hu1).deriv]
  field_simp [hu0, hu1]
  ring

/-- Although $f(u) = u(1 - u)^{d - 1}$ and $g(u) = u / (1 + u)^{d + 1}$ share the exact same unique
maximizer $u = 1/d$ and logarithmic-derivative numerator $1 - du$, they are NOT constant multiples
of each other on $(0, 1)$ for any $d \ge 2$. -/
theorem not_exists_const_mul_hemisphereBoxObj_eq_hemisphereEllipsoidObj {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ C : ℝ, ∀ u ∈ Ioo (0 : ℝ) 1, u / (1 + u) ^ (d + 1) = C * (u * (1 - u) ^ (d - 1)) := by
  rintro ⟨C, hC⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set u₀ : ℝ := 1 / (2 * (d : ℝ))
  have hu₀_pos : 0 < u₀ := by positivity
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hu₀_lt : u₀ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h1u₀ : 1 + u₀ ≠ 0 := by linarith
  have hsub_u₀ : 1 - u₀ ≠ 0 := by linarith
  have hev : (fun t : ℝ ↦ C * (t * (1 - t) ^ (d - 1))) =ᶠ[nhds u₀]
      (fun t : ℝ ↦ t / (1 + t) ^ (d + 1)) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hu₀_pos hu₀_lt) fun t ht ↦ (hC t ht).symm
  have hderiv_eq : deriv (fun t : ℝ ↦ t / (1 + t) ^ (d + 1)) u₀ =
      C * deriv (fun t : ℝ ↦ t * (1 - t) ^ (d - 1)) u₀ := by
    rw [(hasDerivAt_hemisphereEllipsoidObj d h1u₀).deriv, (hasDerivAt_hemisphereBoxObj hd u₀).deriv]
    exact ((hasDerivAt_hemisphereEllipsoidObj d h1u₀).congr_of_eventuallyEq hev).unique
      ((hasDerivAt_hemisphereBoxObj hd u₀).const_mul C)
  have hval_eq : u₀ / (1 + u₀) ^ (d + 1) = C * (u₀ * (1 - u₀) ^ (d - 1)) :=
    hC u₀ ⟨hu₀_pos, hu₀_lt⟩
  have hC_ne : C ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hval_eq
    linarith [div_pos hu₀_pos (pow_pos (by linarith : 0 < 1 + u₀) (d + 1))]
  have hlog : (1 - (d : ℝ) * u₀) / (u₀ * (1 + u₀)) = (1 - (d : ℝ) * u₀) / (u₀ * (1 - u₀)) := by
    rw [← logDeriv_hemisphereEllipsoidObj d hu₀_pos.ne' h1u₀,
      ← logDeriv_hemisphereBoxObj hd hu₀_pos.ne' hu₀_lt.ne, hderiv_eq, hval_eq,
      mul_div_mul_left _ _ hC_ne]
  have hnum : 1 - (d : ℝ) * u₀ = 1 / 2 := by dsimp [u₀]; field_simp [hd_pos.ne']; ring
  rw [hnum] at hlog
  have hden : u₀ * (1 + u₀) = u₀ * (1 - u₀) := by
    have hmul := congrArg (fun x ↦ x * (u₀ * (1 + u₀)) * (u₀ * (1 - u₀))) hlog
    field_simp [mul_ne_zero hu₀_pos.ne' h1u₀, mul_ne_zero hu₀_pos.ne' hsub_u₀] at hmul
    linarith
  linarith [mul_left_cancel₀ hu₀_pos.ne' hden]

end HemisphereExtremality

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Non-vacuity and non-triviality of `axisEllipse`: for every center $c$, $a \ne 0$, and $b$,
there exist points both inside and outside `axisEllipse c a b`. -/
theorem exists_mem_and_not_mem_axisEllipse (c : EuclideanSpace ℝ (Fin 2)) {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) :
    (∃ p, p ∈ axisEllipse c a b) ∧ (∃ q, q ∉ axisEllipse c a b) := by
  refine ⟨⟨c, center_mem_axisEllipse c a b⟩, ⟨c + WithLp.toLp 2 ![2 * a, 0], ?_⟩⟩
  simp only [mem_axisEllipse_iff, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_sub_cancel_left, add_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div]
  have : (2 * a) ^ 2 / a ^ 2 = 4 := by field_simp [ha]; ring
  linarith

/-- Concrete boundary witness: $(2, 0)$ lies on `axisEllipseBoundary 0 2 1`. -/
theorem mem_axisEllipseBoundary_witness :
    WithLp.toLp 2 ![(2 : ℝ), 0] ∈ axisEllipseBoundary 0 2 1 := by
  simp [axisEllipseBoundary_def]

/-- Concrete exterior witness: $(3, 0)$ does not lie in `axisEllipse 0 2 1`. -/
theorem not_mem_axisEllipse_witness :
    WithLp.toLp 2 ![(3 : ℝ), 0] ∉ axisEllipse 0 2 1 := by
  simp only [mem_axisEllipse_iff, PiLp.zero_apply, sub_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- Positive and negative membership witnesses for the sheared affine ellipse
`affineEllipse 0 (upperTriLinearMap 2 1 1)`. -/
theorem exists_mem_and_not_mem_affineEllipse_upperTri :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ affineEllipse 0 (upperTriLinearMap 2 1 1) ∧
      WithLp.toLp 2 ![(3 : ℝ), 0] ∉ affineEllipse 0 (upperTriLinearMap 2 1 1) := by
  refine ⟨center_mem_affineEllipse 0 (upperTriLinearMap 2 1 1), ?_⟩
  rintro ⟨u, hu, heq⟩
  rw [mem_closedBall_zero_fin_two_iff_sq zero_le_one] at hu
  have h0 : 2 * u 0 + u 1 = 3 := by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
  have h1 : u 1 = 0 := by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
  nlinarith

/-- Singular affine ellipse witness: `upperTriLinearMap 1 0 0` produces a degenerate segment
containing $(1, 0)$, excluding $(0, 1)$, and having planar Lebesgue measure $0$. -/
theorem measureReal_affineEllipse_singular_witness :
    volume.real (affineEllipse 0 (upperTriLinearMap 1 0 0)) = 0 ∧
      WithLp.toLp 2 ![(1 : ℝ), 0] ∈ affineEllipse 0 (upperTriLinearMap 1 0 0) ∧
      WithLp.toLp 2 ![(0 : ℝ), 1] ∉ affineEllipse 0 (upperTriLinearMap 1 0 0) := by
  refine ⟨by rw [measureReal_affineEllipse, det_upperTriLinearMap]; simp,
    ⟨WithLp.toLp 2 ![1, 0], by rw [mem_closedBall_zero_fin_two_iff_sq zero_le_one]; norm_num,
      by ext i; fin_cases i <;> simp⟩, ?_⟩
  rintro ⟨u, _, heq⟩
  simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq

/-- Positive and negative witnesses for `upperSemicircle 1`. -/
theorem exists_mem_and_not_mem_upperSemicircle :
    WithLp.toLp 2 ![(0 : ℝ), 1] ∈ upperSemicircle 1 ∧
      WithLp.toLp 2 ![(0 : ℝ), -1] ∉ upperSemicircle 1 ∧
      WithLp.toLp 2 ![(2 : ℝ), 0] ∉ upperSemicircle 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [mem_upperSemicircle_iff_sq zero_le_one]; norm_num)

/-- Optimal witness for `IsInscribedRectInSemicircle`: $R = 1$, $x = y = \sqrt{2} / 2$. -/
theorem isInscribedRectInSemicircle_optimal_witness :
    IsInscribedRectInSemicircle 1 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) ∧
      2 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (1 : ℝ) ^ 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨by positivity, by positivity, ?_⟩, ?_⟩ <;> linear_combination (1 / 2) * hsq

/-- Suboptimal witness for `IsInscribedRectInSemicircle`: $(3, 4, 5)$ gives
$2 \cdot 3 \cdot 4 = 24 < 25$. -/
theorem isInscribedRectInSemicircle_suboptimal_witness :
    IsInscribedRectInSemicircle 5 3 4 ∧ (2 : ℝ) * 3 * 4 < 5 ^ 2 := by
  simp only [isInscribedRectInSemicircle_iff]; norm_num

/-- Negative witness for `IsInscribedRectInSemicircle`: $(1, 1)$ is not inscribed in radius $1$. -/
theorem not_isInscribedRectInSemicircle_witness :
    ¬ IsInscribedRectInSemicircle 1 1 1 := by
  simp only [isInscribedRectInSemicircle_iff]; norm_num

/-- Optimal witness for `IsInscribedRectInSemiEllipse`: $(A, B) = (2, 3)$,
$(x, y) = (\sqrt{2}, 3\sqrt{2}/2)$ attains $2 x y = 6$. -/
theorem isInscribedRectInSemiEllipse_optimal_witness :
    IsInscribedRectInSemiEllipse 2 3 (Real.sqrt 2) (3 * Real.sqrt 2 / 2) ∧
      2 * Real.sqrt 2 * (3 * Real.sqrt 2 / 2) = 2 * 3 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨by positivity, by positivity, by linear_combination (1 / 2) * hsq⟩,
    by linear_combination 3 * hsq⟩

/-- Suboptimal witness for `IsInscribedRectInSemiEllipse`: $(A, B) = (5, 10)$, $(x, y) = (3, 8)$
gives $2 \cdot 3 \cdot 8 = 48 < 50$. -/
theorem isInscribedRectInSemiEllipse_suboptimal_witness :
    IsInscribedRectInSemiEllipse 5 10 3 8 ∧ (2 : ℝ) * 3 * 8 < 5 * 10 := by
  simp only [isInscribedRectInSemiEllipse_iff]; norm_num

/-- Negative witness for `IsInscribedRectInSemiEllipse`: $(2, 3)$ is not inscribed in $(2, 3)$. -/
theorem not_isInscribedRectInSemiEllipse_witness :
    ¬ IsInscribedRectInSemiEllipse 2 3 2 3 := by
  simp only [isInscribedRectInSemiEllipse_iff]; norm_num

end Witnesses

end EuclideanGeometry
