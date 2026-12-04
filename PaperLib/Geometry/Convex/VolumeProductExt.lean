/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.AffineIsoperimetric.BlaschkeSantalo

import PaperLib.Geometry.Euclidean.Ellipse

/-!
# The Mahler–Santaló Volume Product and Planar Blaschke–Santaló Witnesses

This module defines the **Mahler–Santaló volume product**
$\mathcal{P}(K) = \mathrm{vol}(K) \cdot \mathrm{vol}(K^\circ)$ for convex bodies $K \subseteq E$
with $0 \in \mathrm{int}(K)$ in a finite-dimensional real inner product space $E$, develops its
$\mathrm{GL}(E)$-invariance and Steiner monotonicity API on top of
`PaperLib.Geometry.AffineIsoperimetric.BlaschkeSantalo`, and packages the dimension-$n$ and
planar (`π ^ 2`) Blaschke–Santaló inequalities together with positive equality witnesses and a
sharpness counterexample showing that origin symmetry cannot be omitted. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `ConvexBody.volumeProduct`: the Mahler–Santaló volume product
  $\mathcal{P}(K) = \mathrm{vol}(K) \cdot \mathrm{vol}(K^\circ)$ of a convex body $K$ containing
  $0$ in its interior.

## Main results

- `ConvexBody.volumeProduct_def`, `ConvexBody.volumeProduct_nonneg`, `ConvexBody.volumeProduct_pos`,
  `ConvexBody.volumeProduct_polarBody`, `ConvexBody.volumeProduct_closedBall`,
  `ConvexBody.volumeProduct_map_linearEquiv`, `ConvexBody.volumeProduct_map_continuousLinearEquiv`,
  `ConvexBody.volumeProduct_centeredEllipsoid`: positivity, polar duality, centered-ball
  invariance, full $\mathrm{GL}(E)$-invariance, and constant value on centered ellipsoids.
- `ConvexBody.volumeProduct_le_volumeProduct_steinerSymmetral`,
  `ConvexBody.volumeProduct_le_volumeProduct_iteratedSteinerSymmetral`: Steiner symmetrization
  monotonicity for origin-symmetric convex bodies.
- `ConvexBody.volumeProduct_le_volume_unitBall_sq`,
  `ConvexBody.volumeProduct_le_volume_unitBall_sq_fin`, `ConvexBody.volumeProduct_le_pi_sq_finTwo`:
  general, $n$-dimensional, and planar (`π ^ 2`) Blaschke–Santaló inequalities.
- `ConvexBody.volumeProduct_unitBall_finTwo`,
  `ConvexBody.exists_centeredEllipsoid_volumeProduct_eq_pi_sq_finTwo`,
  `ConvexBody.exists_not_isOriginSymmetric_pi_sq_lt_volumeProduct_finTwo`: planar equality witnesses
  (unit disk and non-circular ellipse) and a shifted-disk sharpness counterexample showing that
  origin symmetry cannot be omitted.

## References

- M. Meyer and A. Pajor, *On the Blaschke–Santaló inequality*, Archiv der Mathematik **55**
  (1990), 82–93, `doi:10.1007/bf01199119`.
- E. Lutwak and G. Zhang, *Blaschke–Santaló inequalities*, Journal of Differential Geometry **47**
  (1997), no. 1, 1–16, `doi:10.4310/jdg/1214460036`.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press, 1993,
  `doi:10.1017/cbo9780511526282`.
- S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, *Asymptotic Geometric Analysis, Part I*,
  Mathematical Surveys and Monographs **202**, American Mathematical Society, 2015,
  `doi:10.1090/surv/202`.

## Tags

Mahler–Santaló volume product, Blaschke–Santaló inequality, convex body, polar body,
Steiner symmetrization
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Pointwise Topology

namespace ConvexBody

/-! ### The Mahler–Santaló volume product and linear invariance -/

section VolumeProduct

section VolumeProductCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Mahler–Santaló volume product $\mathcal{P}(K) = \mathrm{vol}(K) \cdot \mathrm{vol}(K^\circ)$
of a convex body $K$ containing $0$ in its interior. -/
@[expose] noncomputable def volumeProduct (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) : ℝ :=
  volume.real (K : Set E) * volume.real (K.polarBody hK : Set E)

/-- Definitional unfolding of `ConvexBody.volumeProduct`. -/
theorem volumeProduct_def (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    K.volumeProduct hK = volume.real (K : Set E) * volume.real (K.polarBody hK : Set E) :=
  rfl

/-- The volume product is nonnegative. -/
theorem volumeProduct_nonneg (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    0 ≤ K.volumeProduct hK :=
  mul_nonneg measureReal_nonneg measureReal_nonneg

private lemma volume_real_pos_of_zero_mem_interior {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) : 0 < volume.real (K : Set E) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume ⟨0, hK⟩).trans_le (measure_mono interior_subset)).ne'
    K.isCompact.measure_lt_top.ne

/-- The volume product of any convex body with $0 \in \mathrm{int}(K)$ is strictly positive. -/
theorem volumeProduct_pos (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    0 < K.volumeProduct hK :=
  mul_pos (volume_real_pos_of_zero_mem_interior hK)
    (volume_real_pos_of_zero_mem_interior (K.zero_mem_interior_polarBody hK))

/-- Polar duality preserves the volume product: $\mathcal{P}(K^\circ) = \mathcal{P}(K)$. -/
@[simp, grind =]
theorem volumeProduct_polarBody (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.polarBody hK).volumeProduct (K.zero_mem_interior_polarBody hK) = K.volumeProduct hK := by
  rw [volumeProduct_def, volumeProduct_def, K.polarBody_polarBody hK, mul_comm]

/-- For every radius $R > 0$, the centered closed ball $\overline{B}(0, R)$ has volume product
equal to $\mathrm{vol}(\overline{B}(0, 1))^2$. -/
@[simp, grind =]
theorem volumeProduct_closedBall {R : ℝ} (hR : 0 < R) :
    (closedBall (0 : E) _ hR.le).volumeProduct (zero_mem_interior_closedBall hR) =
      volume.real (Metric.closedBall (0 : E) 1) ^ 2 := by
  rw [volumeProduct_def, polarBody_closedBall hR, coe_closedBall, coe_closedBall,
    Measure.addHaar_real_closedBall' volume (0 : E) hR.le,
    Measure.addHaar_real_closedBall' volume (0 : E) (inv_nonneg.mpr hR.le),
    inv_pow, sq]
  have hRpow : R ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ hR.ne'
  field_simp [hRpow]

end VolumeProductCore

section LinearEquivInvariance

open PaperLib.ConvexBody (mapCLM coe_mapCLM)

private lemma map_eq_mapCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) (T : E →L[ℝ] E) : K.map T = mapCLM T K :=
  ConvexBody.ext (by rw [coe_map, coe_mapCLM])

private theorem zero_mem_interior_map_linearEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T : E ≃ₗ[ℝ] E) {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) :
    (0 : E) ∈ interior (K.map T.toContinuousLinearEquiv.toContinuousLinearMap : Set E) := by
  rw [map_eq_mapCLM]
  exact zero_mem_interior_mapCLM_equiv T.toContinuousLinearEquiv hK

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Continuous-linear-equivalence invariance of `ConvexBody.volumeProduct`. -/
theorem volumeProduct_map_continuousLinearEquiv (T : E ≃L[ℝ] E) (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E))
    {hTK : (0 : E) ∈ interior (K.map T.toContinuousLinearMap : Set E)} :
    (K.map T.toContinuousLinearMap).volumeProduct hTK = K.volumeProduct hK := by
  have hmap : K.map T.toContinuousLinearMap = mapCLM T.toContinuousLinearMap K :=
    map_eq_mapCLM K T.toContinuousLinearMap
  simpa only [volumeProduct_def, hmap] using volume_mul_volume_polarBody_mapCLM_equiv T K hK

/-- **$\mathrm{GL}(E)$-invariance of the volume product**: for every linear equivalence
$T \colon E \simeq_{\mathbb{R}} E$, $\mathcal{P}(T(K)) = \mathcal{P}(K)$. -/
theorem volumeProduct_map_linearEquiv (T : E ≃ₗ[ℝ] E) (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E))
    {hTK : (0 : E) ∈ interior (K.map T.toContinuousLinearEquiv.toContinuousLinearMap : Set E)} :
    (K.map T.toContinuousLinearEquiv.toContinuousLinearMap).volumeProduct hTK =
      K.volumeProduct hK :=
  volumeProduct_map_continuousLinearEquiv T.toContinuousLinearEquiv K hK

/-- **Equality for all centered ellipsoids**: every linear-equivalence image $T(\overline{B}(0, 1))$
of the unit ball attains volume product $\mathrm{vol}(\overline{B}(0, 1))^2$. -/
theorem volumeProduct_centeredEllipsoid (T : E ≃ₗ[ℝ] E)
    {hTB : (0 : E) ∈ interior
      (((closedBall (0 : E) 1 zero_le_one).map
        T.toContinuousLinearEquiv.toContinuousLinearMap) : Set E)} :
    ((closedBall (0 : E) 1 zero_le_one).map
        T.toContinuousLinearEquiv.toContinuousLinearMap).volumeProduct hTB =
      volume.real (Metric.closedBall (0 : E) 1) ^ 2 := by
  rw [volumeProduct_map_linearEquiv T _ (zero_mem_interior_closedBall zero_lt_one),
    volumeProduct_closedBall zero_lt_one]

end LinearEquivInvariance

end VolumeProduct

/-! ### Steiner monotonicity and the Blaschke–Santaló inequality -/

section BlaschkeSantalo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Steiner monotonicity of the volume product**: for an origin-symmetric convex body $K$ with
$0 \in \mathrm{int}(K)$ and any direction $u \in E$, $\mathcal{P}(K) \le \mathcal{P}(S_u K)$. -/
theorem volumeProduct_le_volumeProduct_steinerSymmetral {K : ConvexBody E}
    (hSym : K.IsOriginSymmetric) (hK : (0 : E) ∈ interior (K : Set E)) (u : E) :
    K.volumeProduct hK ≤
      (K.steinerSymmetral u).volumeProduct (zero_mem_interior_steinerSymmetral hK u) := by
  rw [volumeProduct_def, volumeProduct_def, K.volume_steinerSymmetral u]
  exact mul_le_mul_of_nonneg_left (volume_polarBody_le_steinerSymmetral hSym hK u)
    measureReal_nonneg

/-- **Iterated Steiner monotonicity of the volume product**: for an origin-symmetric convex body
$K$ with $0 \in \mathrm{int}(K)$, any sequence of directions $u \colon \mathbb{N} \to E$, and any
$n \in \mathbb{N}$, $\mathcal{P}(K) \le \mathcal{P}(S_{u_{n-1}} \cdots S_{u_0} K)$. -/
theorem volumeProduct_le_volumeProduct_iteratedSteinerSymmetral {K : ConvexBody E}
    (hSym : K.IsOriginSymmetric) (hK : (0 : E) ∈ interior (K : Set E)) (u : ℕ → E) (n : ℕ) :
    K.volumeProduct hK ≤
      (K.iteratedSteinerSymmetral u n).volumeProduct
        (zero_mem_interior_iteratedSteinerSymmetral hK u n) := by
  rw [volumeProduct_def, volumeProduct_def, K.volume_iteratedSteinerSymmetral u n]
  exact mul_le_mul_of_nonneg_left (volume_polarBody_le_iteratedSteinerSymmetral hSym hK u n)
    measureReal_nonneg

/-- **Blaschke–Santaló Inequality**: for every origin-symmetric convex body $K$ with
$0 \in \mathrm{int}(K)$ in a finite-dimensional real inner product space $E$,
$$
  \mathcal{P}(K) = \mathrm{vol}(K) \cdot \mathrm{vol}(K^\circ)
    \le \mathrm{vol}(\overline{B}(0, 1))^2.
$$ -/
theorem volumeProduct_le_volume_unitBall_sq {K : ConvexBody E} (hSym : K.IsOriginSymmetric)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    K.volumeProduct hK ≤ volume.real (Metric.closedBall (0 : E) 1) ^ 2 :=
  volume_mul_volume_polarBody_le hSym hK

/-- **Blaschke–Santaló Inequality in `EuclideanSpace ℝ (Fin n)`**: explicit dimension-$n$
statement for every origin-symmetric convex body $K$ with $0 \in \mathrm{int}(K)$. -/
theorem volumeProduct_le_volume_unitBall_sq_fin {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hSym : K.IsOriginSymmetric)
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    K.volumeProduct hK ≤ volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ^ 2 :=
  volumeProduct_le_volume_unitBall_sq hSym hK

private lemma volumeReal_closedBall_finTwo (c : EuclideanSpace ℝ (Fin 2)) :
    volume.real (Metric.closedBall c 1) = Real.pi := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two]
  simp [ENNReal.toReal_ofReal Real.pi_pos.le]

/-- **Planar Blaschke–Santaló Inequality**: for every origin-symmetric convex body
$K \subseteq \mathbb{R}^2$ with $0 \in \mathrm{int}(K)$,
$$
  \mathrm{vol}(K) \cdot \mathrm{vol}(K^\circ) \le \pi^2.
$$ -/
theorem volumeProduct_le_pi_sq_finTwo {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hSym : K.IsOriginSymmetric)
    (hK : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2)))) :
    K.volumeProduct hK ≤ Real.pi ^ 2 := by
  simpa only [volumeReal_closedBall_finTwo 0] using volumeProduct_le_volume_unitBall_sq hSym hK

end BlaschkeSantalo

/-! ### Positive equality witnesses and negative sharpness counterexample in `ℝ²` -/

section Witnesses

private lemma norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma axisEllipse_subset_shiftedDisk_polarBody
    {c cE : EuclideanSpace ℝ (Fin 2)} (hc : c = WithLp.toLp 2 ![1 / 2, 0])
    (hcE : cE = WithLp.toLp 2 ![-(2 / 3), 0])
    (hK : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (closedBall c 1 zero_le_one : Set _)) :
    EuclideanGeometry.axisEllipse cE (4 / 3) (2 / Real.sqrt 3) ⊆
      ((closedBall c 1 zero_le_one).polarBody hK : Set _) := by
  intro y hy
  rw [EuclideanGeometry.mem_axisEllipse_iff, hcE] at hy
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha2 : (4 / 3 : ℝ) ^ 2 = 16 / 9 := by norm_num
  have hb2 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by rw [div_pow, hsq3]; norm_num
  have hcE0 : (WithLp.toLp 2 ![-(2 / 3 : ℝ), 0]) 0 = -(2 / 3) := rfl
  have hcE1 : (WithLp.toLp 2 ![-(2 / 3 : ℝ), 0]) 1 = 0 := rfl
  rw [hcE0, hcE1, ha2, hb2] at hy
  have hy_quad : (3 / 4 : ℝ) * (y 0) ^ 2 + y 0 + (y 1) ^ 2 ≤ 1 := by linarith
  have hy_lin : (1 / 2 : ℝ) * y 0 ≤ 1 := by
    nlinarith [sq_nonneg (y 0 - 2), sq_nonneg (y 1), hy_quad]
  have hsq_le : ‖y‖ ^ 2 ≤ (1 - (1 / 2 : ℝ) * y 0) ^ 2 := by
    rw [norm_sq_finTwo]
    nlinarith [hy_quad]
  have hnorm_le : ‖y‖ ≤ 1 - (1 / 2 : ℝ) * y 0 :=
    le_of_sq_le_sq hsq_le (sub_nonneg.mpr hy_lin)
  rw [coe_polarBody, InnerProductSpace.mem_oneSidedPolar]
  intro x hx
  rw [coe_closedBall, Metric.mem_closedBall, dist_eq_norm] at hx
  have hcx : ⟪c, y⟫_ℝ = (1 / 2 : ℝ) * y 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hc]
    change y 0 * star (1 / 2 : ℝ) + y 1 * star (0 : ℝ) = (1 / 2 : ℝ) * y 0
    simp [mul_comm]
  have hx_split : ⟪x, y⟫_ℝ = ⟪c, y⟫_ℝ + ⟪x - c, y⟫_ℝ := by
    rw [inner_sub_left]
    ring
  have hcs : ⟪x - c, y⟫_ℝ ≤ ‖y‖ :=
    (real_inner_le_norm (x - c) y).trans
      ((mul_le_mul_of_nonneg_right hx (norm_nonneg y)).trans_eq (one_mul _))
  linarith

/-- Positive equality witness: the centered unit disk in `EuclideanSpace ℝ (Fin 2)` is
origin-symmetric, contains `0` in its interior, and attains the Blaschke–Santaló bound `π ^ 2`. -/
theorem volumeProduct_unitBall_finTwo :
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).volumeProduct
        (zero_mem_interior_closedBall zero_lt_one) = Real.pi ^ 2 := by
  rw [volumeProduct_closedBall zero_lt_one, volumeReal_closedBall_finTwo]

/-- Positive non-circular equality witness: there exists a centered non-circular ellipse in
`EuclideanSpace ℝ (Fin 2)` (with semi-axes `2` and `1`) that is origin-symmetric, contains `0` in
its interior, and attains the exact Blaschke–Santaló bound `π ^ 2`. -/
theorem exists_centeredEllipsoid_volumeProduct_eq_pi_sq_finTwo :
    ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
      (hK : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2)))),
      K.IsOriginSymmetric ∧
      K ≠ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one ∧
      K.volumeProduct hK = Real.pi ^ 2 := by
  let T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![2 * x 0, x 1]
      invFun := fun y ↦ WithLp.toLp 2 ![y 0 / 2, y 1]
      left_inv := fun x ↦ by
        ext i
        fin_cases i
        · exact mul_div_cancel_left₀ (x 0) two_ne_zero
        · rfl
      right_inv := fun y ↦ by
        ext i
        fin_cases i
        · exact mul_div_cancel₀ (y 0) two_ne_zero
        · rfl
      map_add' := fun x y ↦ by
        ext i
        fin_cases i
        · exact mul_add 2 (x 0) (y 0)
        · rfl
      map_smul' := fun r x ↦ by
        ext i
        fin_cases i
        · change 2 * (r * x 0) = r * (2 * x 0)
          ring
        · rfl }
  let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).map
      T.toContinuousLinearEquiv.toContinuousLinearMap
  have hK : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) :=
    zero_mem_interior_map_linearEquiv T (zero_mem_interior_closedBall zero_lt_one)
  have hSym : K.IsOriginSymmetric :=
    (isOriginSymmetric_closedBall_zero (E := EuclideanSpace ℝ (Fin 2)) zero_le_one).map _
  have hne : K ≠ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one := by
    intro heq
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he0_ball : e0 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one := by
      rw [← SetLike.mem_coe, coe_closedBall, mem_closedBall_zero_iff]
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [norm_sq_finTwo]
        simp [e0]
      nlinarith [norm_nonneg e0]
    have hmemK : T e0 ∈ K := by
      rw [← SetLike.mem_coe, coe_map]
      exact ⟨e0, SetLike.mem_coe.mpr he0_ball, rfl⟩
    rw [heq, ← SetLike.mem_coe, coe_closedBall, mem_closedBall_zero_iff] at hmemK
    have hsq : ‖T e0‖ ^ 2 = 4 := by
      rw [norm_sq_finTwo]
      change (2 * (1 : ℝ)) ^ 2 + (0 : ℝ) ^ 2 = 4
      norm_num
    nlinarith [norm_nonneg (T e0)]
  refine ⟨K, hK, hSym, hne, ?_⟩
  rw [volumeProduct_centeredEllipsoid T, volumeReal_closedBall_finTwo]

/-- **Hypothesis-sharpness negative witness**: dropping origin symmetry invalidates the
Blaschke–Santaló inequality even when $0 \in \mathrm{int}(K)$. Specifically, the shifted unit disk
$\overline{B}((1/2, 0), 1)$ in `EuclideanSpace ℝ (Fin 2)` contains `0` in its interior, is not
origin-symmetric, and has polar body containing the axis-aligned ellipse centered at $(-2/3, 0)$
with semi-axes $4/3$ and $2/\sqrt{3}$, giving $\mathcal{P}(K) \ge \frac{8}{3\sqrt{3}}\pi^2 > \pi^2$.
-/
theorem exists_not_isOriginSymmetric_pi_sq_lt_volumeProduct_finTwo :
    ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
      (hK : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2)))),
      ¬ K.IsOriginSymmetric ∧ Real.pi ^ 2 < K.volumeProduct hK := by
  -- Step 1: Define the shifted unit disk `K = closedBall (1 / 2, 0) 1` and verify `0 ∈ int(K)`.
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := closedBall c 1 zero_le_one
  have hc_norm : ‖c‖ = 1 / 2 := by
    have hsq : ‖c‖ ^ 2 = (1 / 2) ^ 2 := by
      rw [norm_sq_finTwo]
      simp [c]
    nlinarith [norm_nonneg c]
  have hK : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆ (K : Set _) := by
      intro x hx
      rw [coe_closedBall, Metric.mem_closedBall, dist_eq_norm]
      have hx' : ‖x‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have htri : ‖x - c‖ ≤ ‖x‖ + ‖c‖ := norm_sub_le x c
      linarith
    exact interior_mono hball
      (mem_interior_iff_mem_nhds.mpr (Metric.ball_mem_nhds 0 (by norm_num)))
  -- Step 2: Refute origin symmetry using `(3 / 2, 0) ∈ K` and `-(3 / 2, 0) ∉ K`.
  have hNotSym : ¬ K.IsOriginSymmetric := by
    intro hSym
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 0]
    have hp_mem : p ∈ K := by
      rw [← SetLike.mem_coe, coe_closedBall, Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖p - c‖ ^ 2 = 1 := by
        rw [norm_sq_finTwo]
        change (3 / 2 - 1 / 2 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2 = 1
        norm_num
      nlinarith [norm_nonneg (p - c)]
    have hneg_mem : -p ∈ K := hSym.neg_mem hp_mem
    rw [← SetLike.mem_coe, coe_closedBall, Metric.mem_closedBall, dist_eq_norm] at hneg_mem
    have hsq : ‖-p - c‖ ^ 2 = 4 := by
      rw [norm_sq_finTwo]
      change (-(3 / 2 : ℝ) - 1 / 2) ^ 2 + (-0 - 0 : ℝ) ^ 2 = 4
      norm_num
    nlinarith [norm_nonneg (-p - c)]
  -- Step 3: Inscribe the ellipse `E` in `K°` and compare volumes to show `π ^ 2 < P(K)`.
  let cE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(2 / 3), 0]
  let a : ℝ := 4 / 3
  let b : ℝ := 2 / Real.sqrt 3
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hE_sub : EuclideanGeometry.axisEllipse cE a b ⊆ (K.polarBody hK : Set _) :=
    axisEllipse_subset_shiftedDisk_polarBody rfl rfl hK
  have hK_vol : volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) = Real.pi := by
    rw [coe_closedBall, volumeReal_closedBall_finTwo]
  have hE_vol : volume.real (EuclideanGeometry.axisEllipse cE a b) = Real.pi * a * b :=
    EuclideanGeometry.measureReal_axisEllipse cE ha_pos hb_pos
  have hP_ge : Real.pi * a * b ≤ volume.real (K.polarBody hK : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hE_vol]
    exact measureReal_mono hE_sub (K.polarBody hK).isCompact.measure_lt_top.ne
  have hab_gt : 1 < a * b := by
    dsimp [a, b]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs_pos : 0 < Real.sqrt 3 := by positivity
    rw [show (4 / 3 : ℝ) * (2 / Real.sqrt 3) = 8 / (3 * Real.sqrt 3) by ring,
      one_lt_div (by positivity)]
    nlinarith [hsq3, hs_pos]
  refine ⟨K, hK, hNotSym, ?_⟩
  rw [volumeProduct_def, hK_vol]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2 : Real.pi ^ 2 < Real.pi * (Real.pi * a * b) := by
    have hrew : Real.pi * (Real.pi * a * b) = Real.pi ^ 2 * (a * b) := by ring
    rw [hrew]
    nlinarith [sq_pos_of_pos hpi_pos, hab_gt]
  exact hpi2.trans_le (mul_le_mul_of_nonneg_left hP_ge hpi_pos.le)

end Witnesses

end ConvexBody
