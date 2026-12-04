module

public import PaperLib.LinearAlgebra.Quaternion.RealEmbedding
public import TauCeti.Analysis.Quaternion.Basic
public import TauCeti.Analysis.Quaternion.UnitaryMatrix
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Quaternionic Euclidean Space, Unitary Action, Korányi Distance, and Möbius Automorphisms

Foundational geometric and analytic infrastructure on the quaternionic Euclidean space
$\mathbb{H}^n = \mathrm{PiLp}\;2\;(\mathrm{Fin}\;n \to \mathbb{H})$:

1. **Borel measure and Euclidean isometry bridge**: scoped Borel measurable structure on
   $\mathbb{H}$, the real linear isometry equivalence
   `PaperLib.Quaternion.vecToRealIsometry` between `PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]` and
   `EuclideanSpace ℝ (Fin 4 × Fin n)` preserving volume and the uniform sphere probability measure,
   and the real dimension formula `PaperLib.Quaternion.sphere_finrank_piLp_quaternion`.
2. **Quaternionic Hermitian inner product**: `PaperLib.Quaternion.quatInner x y = ∑ i, star (x i) *
   y i`
   with full algebraic, right-$\mathbb{H}$-sesquilinear, real-inner-product, Cauchy–Schwarz,
   non-vanishing on `Metric.ball 0 1 × Metric.closedBall 0 1`, and sphere equality APIs.
3. **`Sp(n)Sp(1)` unitary action and transitivity**: `PaperLib.Quaternion.quatUnitaryMulVec` and
   `PaperLib.Quaternion.quatSpAction`, bundled as real linear isometries
      `PaperLib.Quaternion.quatSpLinearIsometryEquiv` preserving the ball, closed ball, sphere,
   volume, and
   uniform sphere measure, together with transitivity of `Sp(n)` on the unit sphere
   `Metric.sphere 0 1` (`PaperLib.Quaternion.exists_quatUnitaryMulVec_single_zero`).
4. **Non-isotropic Korányi-type distance**:
      `PaperLib.Quaternion.quatNonisotropicDist a b = √‖1 - quatInner a b‖`, proved nonnegative,
   symmetric,
   `Sp(n)Sp(1)`-invariant, satisfying the triangle inequality on `Metric.closedBall 0 1`,
   characterizing equality and Euclidean comparison bounds on `Metric.sphere 0 1`, and failing
   interior reflexivity (`PaperLib.Quaternion.quatNonisotropicDist_self`,
      `PaperLib.Quaternion.quatNonisotropicDist_self_of_mem_ball`,
   `PaperLib.Quaternion.quatNonisotropicDist_self_pos`,
   `PaperLib.Quaternion.quatNonisotropicDist_zero_self`).
5. **Quaternionic unit ball Möbius automorphisms**: `PaperLib.Quaternion.quatMobiusFactor`,
      `PaperLib.Quaternion.quatMobiusMatrix`, and `PaperLib.Quaternion.quatUnitBallMobius`, with
   full matrix/projection
   identities, the two-point inner-product, norm, and Korányi identities
   (`PaperLib.Quaternion.one_sub_quatInner_quatUnitBallMobius`,
   `PaperLib.Quaternion.norm_one_sub_quatInner_quatUnitBallMobius`,
   `PaperLib.Quaternion.quatNonisotropicDist_quatUnitBallMobius`), the single-point norm identity
   `PaperLib.Quaternion.one_sub_norm_quatUnitBallMobius_sq` and two-sided norm bounds
   (`PaperLib.Quaternion.le_one_sub_norm_quatUnitBallMobius_sq`,
      `PaperLib.Quaternion.one_sub_norm_quatUnitBallMobius_sq_le`), ball/closed-ball/sphere
   preservation,
      involution law, `C^∞` regularity, sphere homeomorphism
   `PaperLib.Quaternion.quatUnitBallMobiusSphere`,
   and a nondegenerate `n = 2` witness.

## Main declarations

* `PaperLib.Quaternion.instMeasurableSpaceQuaternion`,
  `PaperLib.Quaternion.instBorelSpaceQuaternion`,
    `PaperLib.Quaternion.vecToRealIsometry`,
  `PaperLib.Quaternion.measurePreserving_vecToRealIsometry`,
  `PaperLib.Quaternion.map_uniformSphereMeasure_vecToRealIsometry`,
  `PaperLib.Quaternion.sphere_finrank_piLp_quaternion`.
* `PaperLib.Quaternion.quatInner`, `PaperLib.Quaternion.quatInner_def`,
  `PaperLib.Quaternion.quatInner_self`,
  `PaperLib.Quaternion.re_quatInner`, `PaperLib.Quaternion.quatInner_op_smul_left`,
  `PaperLib.Quaternion.quatInner_op_smul_right`, `PaperLib.Quaternion.norm_quatInner_le`,
    `PaperLib.Quaternion.one_sub_quatInner_ne_zero`,
  `PaperLib.Quaternion.quatInner_eq_one_iff_of_mem_sphere`.
* `PaperLib.Quaternion.quatUnitaryMulVec`, `PaperLib.Quaternion.quatSpAction`,
  `PaperLib.Quaternion.quatInner_quatSpAction`, `PaperLib.Quaternion.quatSpLinearIsometryEquiv`,
  `PaperLib.Quaternion.measurePreserving_quatSpLinearIsometryEquiv`,
  `PaperLib.Quaternion.map_uniformSphereMeasure_quatSpAction`,
  `PaperLib.Quaternion.exists_quatUnitaryMulVec_single_zero`,
  `PaperLib.Quaternion.exists_quatUnitaryMulVec_eq_smul_single_zero`.
* `PaperLib.Quaternion.quatNonisotropicDist`, `PaperLib.Quaternion.quatNonisotropicDist_symm`,
    `PaperLib.Quaternion.quatNonisotropicDist_quatSpAction`,
  `PaperLib.Quaternion.quatNonisotropicDist_triangle`,
    `PaperLib.Quaternion.quatNonisotropicDist_self`,
  `PaperLib.Quaternion.quatNonisotropicDist_self_of_mem_ball`,
    `PaperLib.Quaternion.quatNonisotropicDist_self_pos`,
  `PaperLib.Quaternion.quatNonisotropicDist_zero_self`,
  `PaperLib.Quaternion.quatNonisotropicDist_eq_zero_iff_of_mem_sphere`,
  `PaperLib.Quaternion.norm_sub_div_sqrt_two_le_quatNonisotropicDist`,
  `PaperLib.Quaternion.quatNonisotropicDist_le_sqrt_norm_sub`.
* `PaperLib.Quaternion.quatMobiusFactor`, `PaperLib.Quaternion.quatMobiusMatrix`,
    `PaperLib.Quaternion.quatUnitBallMobius`,
  `PaperLib.Quaternion.one_sub_quatInner_quatUnitBallMobius`,
  `PaperLib.Quaternion.norm_one_sub_quatInner_quatUnitBallMobius`,
  `PaperLib.Quaternion.quatNonisotropicDist_quatUnitBallMobius`,
  `PaperLib.Quaternion.one_sub_norm_quatUnitBallMobius_sq`,
  `PaperLib.Quaternion.le_one_sub_norm_quatUnitBallMobius_sq`,
  `PaperLib.Quaternion.one_sub_norm_quatUnitBallMobius_sq_le`,
    `PaperLib.Quaternion.mapsTo_ball_quatUnitBallMobius`,
  `PaperLib.Quaternion.mapsTo_closedBall_quatUnitBallMobius`,
    `PaperLib.Quaternion.mapsTo_sphere_quatUnitBallMobius`,
  `PaperLib.Quaternion.quatUnitBallMobius_quatUnitBallMobius`,
    `PaperLib.Quaternion.contDiffAt_quatUnitBallMobius`,
  `PaperLib.Quaternion.contDiffOn_quatUnitBallMobius_ball`,
    `PaperLib.Quaternion.contDiffOn_quatUnitBallMobius_ne_zero`,
  `PaperLib.Quaternion.quatUnitBallMobiusSphere`,
  `PaperLib.Quaternion.exists_nondegenerate_quatUnitBallMobius_fin_two`.
-/

public section

open Filter Function MeasureTheory Metric MulOpposite Set
open scoped ContDiff Matrix Quaternion RealInnerProductSpace RightActions

namespace PaperLib.Quaternion

open _root_.Quaternion

/-! ### 1. Borel Measure & Real Euclidean Isometry Bridge -/

section BorelAndIsometry

/-- Scoped Borel measurable space structure on the real quaternions `ℍ[ℝ]`. -/
noncomputable scoped instance instMeasurableSpaceQuaternion : MeasurableSpace ℍ[ℝ] :=
  borel ℍ[ℝ]

/-- Scoped `BorelSpace` instance accompanying `PaperLib.Quaternion.instMeasurableSpaceQuaternion`.
-/
scoped instance instBorelSpaceQuaternion : BorelSpace ℍ[ℝ] :=
  ⟨rfl⟩

/-- The real linear isometric equivalence
`(PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4 × Fin n)` induced by
`Quaternion.vecToRealLinearEquiv`. -/
noncomputable def vecToRealIsometry (n : ℕ) :
    (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4 × Fin n) where
  toLinearEquiv :=
    ((WithLp.linearEquiv 2 ℝ (Fin n → ℍ[ℝ])).trans (vecToRealLinearEquiv ℝ (Fin n))).trans
      (WithLp.linearEquiv 2 ℝ (Fin 4 × Fin n → ℝ)).symm
  norm_map' x := by
    change ‖(WithLp.linearEquiv 2 ℝ (Fin 4 × Fin n → ℝ)).symm (vecToRealLinearEquiv ℝ (Fin n)
      ((WithLp.linearEquiv 2 ℝ (Fin n → ℍ[ℝ])) x))‖ = ‖x‖
    rw [WithLp.coe_symm_linearEquiv, WithLp.coe_linearEquiv, vecToRealLinearEquiv_apply,
      norm_toLp_vecToReal]

/-- Evaluation formula for `PaperLib.Quaternion.vecToRealIsometry`. -/
@[simp, grind =]
theorem vecToRealIsometry_apply {n : ℕ} (x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    vecToRealIsometry n x = WithLp.toLp 2 (vecToReal (WithLp.ofLp x)) := by
  change (WithLp.linearEquiv 2 ℝ (Fin 4 × Fin n → ℝ)).symm
    (vecToRealLinearEquiv ℝ (Fin n) ((WithLp.linearEquiv 2 ℝ (Fin n → ℍ[ℝ])) x)) = _
  rw [WithLp.coe_symm_linearEquiv, WithLp.coe_linearEquiv, vecToRealLinearEquiv_apply]

/-- Evaluation formula for `(PaperLib.Quaternion.vecToRealIsometry n).symm`. -/
@[simp, grind =]
theorem vecToRealIsometry_symm_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin 4 × Fin n)) :
    (vecToRealIsometry n).symm v =
      WithLp.toLp 2 ((vecToRealLinearEquiv ℝ (Fin n)).symm (WithLp.ofLp v)) := by
  change (WithLp.linearEquiv 2 ℝ (Fin n → ℍ[ℝ])).symm ((vecToRealLinearEquiv ℝ (Fin n)).symm
    ((WithLp.linearEquiv 2 ℝ (Fin 4 × Fin n → ℝ)) v)) = _
  rw [WithLp.coe_symm_linearEquiv, WithLp.coe_linearEquiv]

/-- The coordinate isometry `PaperLib.Quaternion.vecToRealIsometry n` preserves canonical Lebesgue
volume. -/
theorem measurePreserving_vecToRealIsometry (n : ℕ) :
    MeasurePreserving (vecToRealIsometry n) volume volume := (vecToRealIsometry n).measurePreserving

/-- `PaperLib.Quaternion.vecToRealIsometry n` pushes the uniform sphere probability measure on
`Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1` forward to the uniform sphere probability
measure on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 4 × Fin n)) 1`. -/
theorem map_uniformSphereMeasure_vecToRealIsometry (n : ℕ) :
    (TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])).map
        (Subtype.map (vecToRealIsometry n) fun _ hx ↦ by simpa using hx) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4 × Fin n)) :=
  (vecToRealIsometry n).map_uniformSphereMeasure

/-- The real dimension of `PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]` equals `4 * n`. -/
@[simp]
theorem sphere_finrank_piLp_quaternion (n : ℕ) :
    Module.finrank ℝ (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) = 4 * n := by
  simpa using TauCeti.finrank_piLp_quaternion 2 (Fin n)

end BorelAndIsometry

/-! ### 2. Quaternionic Hermitian Inner Product -/

section QuatInner

/-- The quaternionic Hermitian inner product $\langle x, y \rangle_{\mathbb{H}} =
\sum_{i=0}^{n-1} \overline{x_i}\,y_i$ on `PiLp 2 (fun _ : Fin n ↦ ℍ[ℝ])`, conjugate-linear on the
left and right-$\mathbb{H}$-linear on the right. -/
def quatInner {n : ℕ} (x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : ℍ[ℝ] :=
  ∑ i : Fin n, star (x i) * y i

/-- Defining formula for `PaperLib.Quaternion.quatInner`. -/
theorem quatInner_def {n : ℕ} (x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatInner x y = ∑ i : Fin n, star (x i) * y i :=
  (rfl)

@[simp, grind =]
theorem quatInner_zero_left {n : ℕ} (y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatInner 0 y = 0 := by simp [quatInner_def]

@[simp, grind =]
theorem quatInner_zero_right {n : ℕ} (x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatInner x 0 = 0 := by simp [quatInner_def]

@[simp, grind =]
theorem quatInner_add_left {n : ℕ} (x₁ x₂ y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatInner (x₁ + x₂) y = quatInner x₁ y + quatInner x₂ y := by
  simp [quatInner_def, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem quatInner_add_right {n : ℕ} (x y₁ y₂ : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatInner x (y₁ + y₂) = quatInner x y₁ + quatInner x y₂ := by
  simp [quatInner_def, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem quatInner_sub_left {n : ℕ} (x₁ x₂ y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatInner (x₁ - x₂) y = quatInner x₁ y - quatInner x₂ y := by
  simp [quatInner_def, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem quatInner_sub_right {n : ℕ} (x y₁ y₂ : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatInner x (y₁ - y₂) = quatInner x y₁ - quatInner x y₂ := by
  simp [quatInner_def, mul_sub, Finset.sum_sub_distrib]

@[simp, grind =]
theorem quatInner_neg_left {n : ℕ} (x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatInner (-x) y = -quatInner x y := by simp [quatInner_def, Finset.sum_neg_distrib]

@[simp, grind =]
theorem quatInner_neg_right {n : ℕ} (x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatInner x (-y) = -quatInner x y := by simp [quatInner_def, Finset.sum_neg_distrib]

@[simp, grind =]
theorem quatInner_smul_real_left {n : ℕ} (r : ℝ) (x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatInner (r • x) y = r • quatInner x y := by simp [quatInner_def, Finset.smul_sum]

@[simp, grind =]
theorem quatInner_smul_real_right {n : ℕ} (r : ℝ) (x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatInner x (r • y) = r • quatInner x y := by simp [quatInner_def, Finset.smul_sum]

/-- Conjugate symmetry of `PaperLib.Quaternion.quatInner`: `star (quatInner x y) = quatInner y x`.
-/
@[simp, grind =]
theorem quatInner_star {n : ℕ} (x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    star (quatInner x y) = quatInner y x := by simp [quatInner_def, star_sum]

/-- Self inner product identity: `quatInner x x = ((‖x‖ ^ 2 : ℝ) : ℍ[ℝ])`. -/
@[simp, grind =]
theorem quatInner_self {n : ℕ} (x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatInner x x = ((‖x‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  simpa [quatInner_def, dotProduct] using TauCeti.star_dotProduct_self_ofLp x

/-- The real part of `quatInner x y` equals the real Euclidean inner product `inner ℝ x y`. -/
@[simp, grind =]
theorem re_quatInner {n : ℕ} (x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    (quatInner x y).re = inner ℝ x y := by
  rw [quatInner_def, PiLp.inner_apply]
  change (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) (∑ i : Fin n, star (x i) * y i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [QuaternionAlgebra.reₗ_apply, Quaternion.inner_def, Quaternion.re_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

/-- Left right-action sesquilinearity: `quatInner (x <• p) y = star p * quatInner x y`. -/
@[simp, grind =]
theorem quatInner_op_smul_left {n : ℕ} (x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (p : ℍ[ℝ]) :
    quatInner (x <• p) y = star p * quatInner x y := by
  simp [quatInner_def, Finset.mul_sum, mul_assoc]

/-- Right right-action linearity: `quatInner x (y <• p) = quatInner x y * p`. -/
@[simp, grind =]
theorem quatInner_op_smul_right {n : ℕ} (x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (p : ℍ[ℝ]) :
    quatInner x (y <• p) = quatInner x y * p := by
  simp [quatInner_def, Finset.sum_mul, mul_assoc]

/-- Quaternionic Cauchy–Schwarz inequality: `‖quatInner x y‖ ≤ ‖x‖ * ‖y‖`. -/
theorem norm_quatInner_le {n : ℕ} (x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    ‖quatInner x y‖ ≤ ‖x‖ * ‖y‖ := by
  by_cases h0 : quatInner x y = 0
  · rw [h0, norm_zero]; positivity
  let u : ℍ[ℝ] := (‖quatInner x y‖⁻¹ : ℝ) • star (quatInner x y)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      Quaternion.norm_star, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hre : (quatInner x (y <• u)).re = ‖quatInner x y‖ := by
    rw [quatInner_op_smul_right]; dsimp only [u]
    rw [mul_smul_comm, Quaternion.self_mul_star, ← Quaternion.coe_mul_eq_smul,
      Quaternion.normSq_eq_norm_mul_self, ← Quaternion.coe_mul, Quaternion.re_coe, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0), one_mul]
  calc ‖quatInner x y‖ = inner ℝ x (y <• u) := by rw [← re_quatInner, hre]
    _ ≤ ‖x‖ * ‖y <• u‖ := real_inner_le_norm x (y <• u)
    _ = ‖x‖ * ‖y‖ := by rw [norm_smul, norm_op, hu, one_mul]

/-- For `a ∈ Metric.ball 0 1` and `q ∈ Metric.closedBall 0 1`, `1 - quatInner a q ≠ 0`. -/
theorem one_sub_quatInner_ne_zero {n : ℕ} {a q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (hq : q ∈ Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    1 - quatInner a q ≠ 0 := by
  rw [mem_ball_zero_iff] at ha; rw [mem_closedBall_zero_iff] at hq
  have hlt : ‖quatInner a q‖ < 1 :=
    (norm_quatInner_le a q).trans_lt (by nlinarith [norm_nonneg a, norm_nonneg q])
  intro h; rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- For unit vectors `x, y ∈ Metric.sphere 0 1`, `quatInner x y = 1` if and only if `x = y`. -/
theorem quatInner_eq_one_iff_of_mem_sphere {n : ℕ} {x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hx : x ∈ Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (hy : y ∈ Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    quatInner x y = 1 ↔ x = y := by
  rw [mem_sphere_zero_iff_norm] at hx hy
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [hx]⟩
  have hre : inner ℝ x y = 1 := by rw [← re_quatInner, h, Quaternion.re_one]
  have hsq : ‖x - y‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hx, hy, hre]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

end QuatInner

/-! ### 3. `Sp(n)Sp(1)` Unitary Action & Transitivity on `S^{4n-1}` -/

section SpAction

/-- Left action of a quaternionic unitary matrix `U ∈ Sp(n)` on `PiLp 2 (fun _ : Fin n ↦ ℍ[ℝ])`. -/
def quatUnitaryMulVec {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] :=
  WithLp.toLp 2 (U.1 *ᵥ q.ofLp)

/-- Defining formula for `PaperLib.Quaternion.quatUnitaryMulVec`. -/
theorem quatUnitaryMulVec_def {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatUnitaryMulVec U q = WithLp.toLp 2 (U.1 *ᵥ q.ofLp) :=
  (rfl)

/-- Joint `Sp(n)Sp(1)` action `(U, p) · q = (U q) p̄` on `PiLp 2 (fun _ : Fin n ↦ ℍ[ℝ])`. -/
def quatSpAction {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] :=
  quatUnitaryMulVec U q <• star p.1

/-- Defining formula for `PaperLib.Quaternion.quatSpAction`. -/
theorem quatSpAction_def {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatSpAction U p q = quatUnitaryMulVec U q <• star p.1 :=
  (rfl)

@[simp, grind =]
theorem quatUnitaryMulVec_one {n : ℕ} (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatUnitaryMulVec (1 : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) q = q := by
  simp [quatUnitaryMulVec_def]

@[simp, grind =]
theorem quatUnitaryMulVec_mul {n : ℕ} (U₁ U₂ : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatUnitaryMulVec U₁ (quatUnitaryMulVec U₂ q) = quatUnitaryMulVec (U₁ * U₂) q := by
  simp [quatUnitaryMulVec_def, Matrix.mulVec_mulVec]

theorem quatUnitaryMulVec_op_smul {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (r : ℍ[ℝ]) :
    quatUnitaryMulVec U (q <• r) = quatUnitaryMulVec U q <• r := by
  simpa [quatUnitaryMulVec_def] using TauCeti.quaternionUnitaryIsometry_op_smul U q r

@[simp, grind =]
theorem quatSpAction_one {n : ℕ} (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatSpAction (1 : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (1 : unitary ℍ[ℝ]) q = q := by
  simp [quatSpAction_def]

@[simp, grind =]
theorem quatSpAction_mul {n : ℕ} (U₁ U₂ : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (p₁ p₂ : unitary ℍ[ℝ]) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatSpAction U₁ p₁ (quatSpAction U₂ p₂ q) = quatSpAction (U₁ * U₂) (p₁ * p₂) q := by
  rw [quatSpAction_def, quatSpAction_def, quatSpAction_def, quatUnitaryMulVec_op_smul,
    quatUnitaryMulVec_mul, smul_smul, ← MulOpposite.op_mul, ← star_mul]
  rfl

/-- `Sp(n)` preserves `quatInner` identically. -/
@[simp, grind =]
theorem quatInner_quatUnitaryMulVec {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatInner (quatUnitaryMulVec U x) (quatUnitaryMulVec U y) = quatInner x y := by
  change star (U.1 *ᵥ x.ofLp) ⬝ᵥ (U.1 *ᵥ y.ofLp) = star x.ofLp ⬝ᵥ y.ofLp
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose, U.2.1, Matrix.vecMul_one]

/-- `Sp(n)Sp(1)` conjugates `quatInner`:
`quatInner (quatSpAction U p x) (quatSpAction U p y) = p.1 * quatInner x y * star p.1`. -/
@[simp, grind =]
theorem quatInner_quatSpAction {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (p : unitary ℍ[ℝ]) (x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatInner (quatSpAction U p x) (quatSpAction U p y) = p.1 * quatInner x y * star p.1 := by
  rw [quatSpAction_def, quatSpAction_def, quatInner_op_smul_left, quatInner_op_smul_right,
    quatInner_quatUnitaryMulVec, star_star, mul_assoc]

private lemma norm_unitary_quaternion (p : unitary ℍ[ℝ]) : ‖p.1‖ = 1 := by
  have h : ‖p.1‖ * ‖p.1‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self]
    have hmul : (star p.1 * p.1).re = (1 : ℍ[ℝ]).re := congrArg QuaternionAlgebra.re p.2.1
    rwa [Quaternion.star_mul_self, Quaternion.re_coe, Quaternion.re_one] at hmul
  nlinarith [norm_nonneg p.1]

/-- The `Sp(n)Sp(1)` action is norm-preserving. -/
@[simp, grind =]
theorem norm_quatSpAction {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (p : unitary ℍ[ℝ]) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    ‖quatSpAction U p q‖ = ‖q‖ := by
  have hU : ‖quatUnitaryMulVec U q‖ = ‖q‖ := by
    rw [quatUnitaryMulVec_def, ← TauCeti.quaternionUnitaryIsometry_apply U q]
    exact (TauCeti.quaternionUnitaryIsometry (Fin n) U).norm_map q
  rw [quatSpAction_def, norm_smul, norm_op, Quaternion.norm_star, norm_unitary_quaternion p,
    one_mul, hU]

/-- The `Sp(n)Sp(1)` action bundled as a real linear isometric equivalence on
`PiLp 2 (fun _ : Fin n ↦ ℍ[ℝ])`. -/
noncomputable def quatSpLinearIsometryEquiv {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (p : unitary ℍ[ℝ]) :
    (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) ≃ₗᵢ[ℝ] (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) where
  toFun := quatSpAction U p
  invFun := quatSpAction U⁻¹ p⁻¹
  left_inv q := by simp [quatSpAction_mul]
  right_inv q := by simp [quatSpAction_mul]
  map_add' x y := by
    simp [quatSpAction_def, quatUnitaryMulVec_def, Matrix.mulVec_add, smul_add]
  map_smul' r x := by
    rw [quatSpAction_def, quatSpAction_def, quatUnitaryMulVec_def, quatUnitaryMulVec_def]
    refine PiLp.ext fun i ↦ ?_
    simp [Matrix.mulVec_smul]
  norm_map' := norm_quatSpAction U p

@[simp, grind =]
theorem quatSpLinearIsometryEquiv_apply {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (p : unitary ℍ[ℝ]) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatSpLinearIsometryEquiv U p q = quatSpAction U p q :=
  (rfl)

@[simp, grind =]
theorem quatSpLinearIsometryEquiv_symm_apply {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (p : unitary ℍ[ℝ]) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    (quatSpLinearIsometryEquiv U p).symm q = quatSpAction U⁻¹ p⁻¹ q :=
  (rfl)

/-- `quatSpAction U p` maps `Metric.ball 0 1` into itself. -/
theorem mapsTo_ball_quatSpAction {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (p : unitary ℍ[ℝ]) :
    MapsTo (quatSpAction U p) (Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
      (Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :=
  fun _ hq ↦ by simpa [mem_ball_zero_iff] using hq

/-- `quatSpAction U p` maps `Metric.closedBall 0 1` into itself. -/
theorem mapsTo_closedBall_quatSpAction {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (p : unitary ℍ[ℝ]) :
    MapsTo (quatSpAction U p) (Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
      (Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :=
  fun _ hq ↦ by simpa [mem_closedBall_zero_iff] using hq

/-- `quatSpAction U p` maps `Metric.sphere 0 1` into itself. -/
theorem mapsTo_sphere_quatSpAction {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (p : unitary ℍ[ℝ]) :
    MapsTo (quatSpAction U p) (Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
      (Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :=
  fun _ hq ↦ by simpa [mem_sphere_zero_iff_norm] using hq

/-- `quatSpLinearIsometryEquiv U p` preserves canonical Lebesgue volume on `ℍ^n`. -/
theorem measurePreserving_quatSpLinearIsometryEquiv {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ]) :
    MeasurePreserving (quatSpLinearIsometryEquiv U p) volume volume :=
  (quatSpLinearIsometryEquiv U p).measurePreserving

/-- `quatSpAction U p` preserves the uniform sphere probability measure on `Metric.sphere 0 1`. -/
theorem map_uniformSphereMeasure_quatSpAction {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ]) :
    (TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])).map
        (Subtype.map (quatSpAction U p) (mapsTo_sphere_quatSpAction U p)) =
      TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :=
  (quatSpLinearIsometryEquiv U p).map_uniformSphereMeasure

/-- **Transitivity of `Sp(n)` on the unit sphere `S^{4n-1}`**: for `1 ≤ n` and every unit vector
`ζ : PiLp 2 (fun _ : Fin n ↦ ℍ[ℝ])`, there exists `U ∈ Sp(n)` sending `e₀` to `ζ`. -/
theorem exists_quatUnitaryMulVec_single_zero {n : ℕ} (hn : 1 ≤ n)
    (ζ : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (hζ : ‖ζ‖ = 1) :
    ∃ U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]),
      quatUnitaryMulVec U (WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ 1)) = ζ := by
  obtain ⟨U, hU⟩ :=
    TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq (⟨0, by omega⟩ : Fin n) hζ
  exact ⟨U, by simpa [quatUnitaryMulVec_def] using hU⟩

/-- Every vector `b : PiLp 2 (fun _ : Fin n ↦ ℍ[ℝ])` (`1 ≤ n`) can be rotated by a quaternionic
unitary matrix `U ∈ Sp(n)` to `‖b‖ • e₀`. -/
theorem exists_quatUnitaryMulVec_eq_smul_single_zero {n : ℕ} (hn : 1 ≤ n)
    (b : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    ∃ U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]),
      quatUnitaryMulVec U b = ‖b‖ • WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ (1 : ℍ[ℝ])) := by
  by_cases hb : b = 0
  · subst hb
    exact ⟨1, by simp⟩
  have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  let ζ : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] := ‖b‖⁻¹ • b
  have hζ : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg b)), inv_mul_cancel₀ hnb]
  obtain ⟨V, hV⟩ := exists_quatUnitaryMulVec_single_zero hn ζ hζ
  refine ⟨V⁻¹, ?_⟩
  have hVinv : quatUnitaryMulVec V⁻¹ ζ = WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ 1) := by
    rw [← hV, quatUnitaryMulVec_mul, inv_mul_cancel, quatUnitaryMulVec_one]
  have hb_eq : b = ‖b‖ • ζ := by
    dsimp only [ζ]
    rw [smul_smul, mul_inv_cancel₀ hnb, one_smul]
  conv_lhs => rw [hb_eq]
  rw [← hVinv, quatUnitaryMulVec_def, quatUnitaryMulVec_def]
  refine PiLp.ext fun i ↦ ?_
  simp [Matrix.mulVec_smul]

end SpAction

/-! ### 4. Non-Isotropic Korányi-Type Distance -/

section NonisotropicDist

/-- The non-isotropic Korányi-type distance
$d_{\mathbb{H}}(a, b) = \sqrt{\|1 - \langle a, b \rangle_{\mathbb{H}}\|}$ on
`PiLp 2 (fun _ : Fin n ↦ ℍ[ℝ])`. On `Metric.sphere 0 1` this defines a genuine metric; in the
interior of the unit ball reflexivity fails (`d_{\mathbb{H}}(0, 0) = 1`). -/
noncomputable def quatNonisotropicDist {n : ℕ} (a b : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : ℝ :=
  Real.sqrt ‖1 - quatInner a b‖

/-- Defining formula for `PaperLib.Quaternion.quatNonisotropicDist`. -/
theorem quatNonisotropicDist_def {n : ℕ} (a b : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatNonisotropicDist a b = Real.sqrt ‖1 - quatInner a b‖ :=
  (rfl)

/-- Nonnegativity of `PaperLib.Quaternion.quatNonisotropicDist`. -/
theorem quatNonisotropicDist_nonneg {n : ℕ} (a b : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    0 ≤ quatNonisotropicDist a b :=
  Real.sqrt_nonneg _

/-- Symmetry of `PaperLib.Quaternion.quatNonisotropicDist` for all `a, b : PiLp 2 (fun _ : Fin n ↦
ℍ[ℝ])`. -/
theorem quatNonisotropicDist_symm {n : ℕ} (a b : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatNonisotropicDist a b = quatNonisotropicDist b a := by
  rw [quatNonisotropicDist_def, quatNonisotropicDist_def]
  have hstar : star (1 - quatInner a b) = 1 - quatInner b a := by
    simp
  rw [← hstar, Quaternion.norm_star]

/-- `Sp(n)Sp(1)`-invariance of `PaperLib.Quaternion.quatNonisotropicDist`. -/
@[simp, grind =]
theorem quatNonisotropicDist_quatSpAction {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
    (a b : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatNonisotropicDist (quatSpAction U p a) (quatSpAction U p b) = quatNonisotropicDist a b := by
  rw [quatNonisotropicDist_def, quatNonisotropicDist_def, quatInner_quatSpAction]
  have h1 : (1 : ℍ[ℝ]) - p.1 * quatInner a b * star p.1 =
      p.1 * (1 - quatInner a b) * star p.1 := by
    rw [mul_sub, sub_mul, mul_one, p.2.2]
  rw [h1, norm_mul, norm_mul, Quaternion.norm_star, norm_unitary_quaternion p, one_mul, mul_one]

/-- Self-distance formula: `quatNonisotropicDist x x = √|1 - ‖x‖²|`. -/
theorem quatNonisotropicDist_self {n : ℕ} (x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatNonisotropicDist x x = Real.sqrt |1 - ‖x‖ ^ 2| := by
  rw [quatNonisotropicDist_def, quatInner_self, ← Quaternion.coe_one, ← Quaternion.coe_sub,
    Quaternion.norm_coe, Real.norm_eq_abs]

/-- Interior self-distance formula on `Metric.ball 0 1`:
`quatNonisotropicDist x x = √(1 - ‖x‖²)`. -/
theorem quatNonisotropicDist_self_of_mem_ball {n : ℕ}
    {x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hx : x ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    quatNonisotropicDist x x = Real.sqrt (1 - ‖x‖ ^ 2) := by
  rw [mem_ball_zero_iff] at hx
  rw [quatNonisotropicDist_self, abs_of_nonneg (by nlinarith [norm_nonneg x])]

/-- Failure of interior reflexivity on `Metric.ball 0 1`: `0 < quatNonisotropicDist x x`. -/
theorem quatNonisotropicDist_self_pos {n : ℕ}
    {x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hx : x ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    0 < quatNonisotropicDist x x := by
  rw [quatNonisotropicDist_self_of_mem_ball hx]
  exact Real.sqrt_pos.mpr (by rw [mem_ball_zero_iff] at hx; nlinarith [norm_nonneg x])

/-- Failure of interior reflexivity: `quatNonisotropicDist 0 0 = 1`. -/
@[simp]
theorem quatNonisotropicDist_zero_self {n : ℕ} :
    quatNonisotropicDist (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 0 = 1 := by
  simp [quatNonisotropicDist_def]

/-- Scalar quaternion triangle estimate for `1 - star p * q` with `‖p‖, ‖q‖ ≤ 1` and `r ∈ [0, 1]`:
`‖1 - star p * q‖ ≤ ‖1 - r • star p‖ + ‖1 - r • q‖`. -/
private lemma norm_one_sub_star_mul_le {p q : ℍ[ℝ]} {r : ℝ}
    (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖1 - star p * q‖ ≤ ‖1 - r • star p‖ + ‖1 - r • q‖ := by
  have hmob (z : ℍ[ℝ]) (hz : ‖z‖ ≤ 1) : ‖(r : ℍ[ℝ]) - z‖ ≤ ‖1 - r • z‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 : ‖(r : ℍ[ℝ]) - z‖ ^ 2 = r ^ 2 - 2 * r * z.re + ‖z‖ ^ 2 := by
      simp only [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
        Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, zero_sub]
      ring
    have h2 : ‖(1 : ℍ[ℝ]) - r • z‖ ^ 2 = 1 - 2 * r * z.re + r ^ 2 * ‖z‖ ^ 2 := by
      simp only [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
        Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
        Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
        smul_eq_mul, zero_sub]
      ring
    rw [h1, h2]
    have hprod : 0 ≤ (1 - r ^ 2) * (1 - ‖z‖ ^ 2) :=
      mul_nonneg (by nlinarith) (by nlinarith [norm_nonneg z])
    linarith
  have hid : (1 : ℍ[ℝ]) - star p * q = (1 - r • star p) + star p * ((r : ℍ[ℝ]) - q) := by
    rw [mul_sub, ← Quaternion.coe_mul_eq_smul, Quaternion.coe_commutes]; abel
  calc ‖1 - star p * q‖ = ‖(1 - r • star p) + star p * ((r : ℍ[ℝ]) - q)‖ := by rw [hid]
    _ ≤ ‖1 - r • star p‖ + ‖star p * ((r : ℍ[ℝ]) - q)‖ := norm_add_le _ _
    _ = ‖1 - r • star p‖ + ‖p‖ * ‖(r : ℍ[ℝ]) - q‖ := by rw [norm_mul, Quaternion.norm_star]
    _ ≤ ‖1 - r • star p‖ + 1 * ‖1 - r • q‖ := by gcongr; exact hmob q hq
    _ = ‖1 - r • star p‖ + ‖1 - r • q‖ := by rw [one_mul]

private lemma norm_sq_coord_add_update_zero {n : ℕ}
    (x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (i₀ : Fin n) :
    ‖x i₀‖ ^ 2 + ‖WithLp.toLp 2 (Function.update x.ofLp i₀ 0)‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [Function.update_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **Triangle inequality for the non-isotropic distance on `Metric.closedBall 0 1`**:
`quatNonisotropicDist a c ≤ quatNonisotropicDist a b + quatNonisotropicDist b c`. -/
theorem quatNonisotropicDist_triangle {n : ℕ} {a b c : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (hb : b ∈ Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (hc : c ∈ Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    quatNonisotropicDist a c ≤ quatNonisotropicDist a b + quatNonisotropicDist b c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 (x : PiLp 2 fun _ : Fin 0 ↦ ℍ[ℝ]) : x = 0 := Subsingleton.elim _ _
    rw [h0 a, h0 b, h0 c, quatNonisotropicDist_zero_self]
    norm_num
  obtain ⟨U, hUb⟩ := exists_quatUnitaryMulVec_eq_smul_single_zero hn b
  let a' := quatSpAction U 1 a
  let b' := quatSpAction U 1 b
  let c' := quatSpAction U 1 c
  have ha' : ‖a'‖ ≤ 1 := by simpa [a', mem_closedBall_zero_iff] using ha
  have hc' : ‖c'‖ ≤ 1 := by simpa [c', mem_closedBall_zero_iff] using hc
  rw [← quatNonisotropicDist_quatSpAction U 1 a c, ← quatNonisotropicDist_quatSpAction U 1 a b,
    ← quatNonisotropicDist_quatSpAction U 1 b c]
  change quatNonisotropicDist a' c' ≤ quatNonisotropicDist a' b' + quatNonisotropicDist b' c'
  let i₀ : Fin n := ⟨0, hn⟩
  let r : ℝ := ‖b‖
  have hr_nn : 0 ≤ r := norm_nonneg b
  have hr_le : r ≤ 1 := mem_closedBall_zero_iff.mp hb
  have hb'_eq : b' = r • WithLp.toLp 2 (Pi.single i₀ (1 : ℍ[ℝ])) := by
    simpa [b', quatSpAction_def, r, i₀] using hUb
  have hab' : quatInner a' b' = r • star (a' i₀) := by
    rw [hb'_eq, quatInner_smul_real_right, quatInner_def]
    simp [Pi.single_apply]
  have hbc' : quatInner b' c' = r • c' i₀ := by
    rw [hb'_eq, quatInner_smul_real_left, quatInner_def]
    simp [Pi.single_apply, apply_ite star]
  let tailA : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] := WithLp.toLp 2 (Function.update a'.ofLp i₀ 0)
  let tailC : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] := WithLp.toLp 2 (Function.update c'.ofLp i₀ 0)
  have hinner_split : quatInner a' c' = star (a' i₀) * c' i₀ + quatInner tailA tailC := by
    rw [quatInner_def, quatInner_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 : star (tailA i₀) * tailC i₀ = 0 := by simp [tailA, tailC]
    rw [h0, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [tailA, tailC, Finset.ne_of_mem_erase hj]
  have htailA_sq := norm_sq_coord_add_update_zero a' i₀
  have htailC_sq := norm_sq_coord_add_update_zero c' i₀
  have h1a : 1 - ‖a' i₀‖ ≤ ‖1 - quatInner a' b'‖ := by
    have hnorm_ab : ‖quatInner a' b'‖ ≤ ‖a' i₀‖ := by
      rw [hab', norm_smul, Real.norm_of_nonneg hr_nn, Quaternion.norm_star]
      nlinarith [norm_nonneg (a' i₀)]
    have htri := norm_sub_norm_le (1 : ℍ[ℝ]) (quatInner a' b'); rw [norm_one] at htri; linarith
  have h1c : 1 - ‖c' i₀‖ ≤ ‖1 - quatInner b' c'‖ := by
    have hnorm_bc : ‖quatInner b' c'‖ ≤ ‖c' i₀‖ := by
      rw [hbc', norm_smul, Real.norm_of_nonneg hr_nn]
      nlinarith [norm_nonneg (c' i₀)]
    have htri := norm_sub_norm_le (1 : ℍ[ℝ]) (quatInner b' c'); rw [norm_one] at htri; linarith
  have ha'_sq : ‖a'‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a']
  have hc'_sq : ‖c'‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c']
  have ha0_le : ‖a' i₀‖ ≤ 1 := by nlinarith [norm_nonneg (a' i₀), sq_nonneg ‖tailA‖]
  have hc0_le : ‖c' i₀‖ ≤ 1 := by nlinarith [norm_nonneg (c' i₀), sq_nonneg ‖tailC‖]
  have htailA_le : ‖tailA‖ ^ 2 ≤ 2 * ‖1 - quatInner a' b'‖ := by
    nlinarith [norm_nonneg (a' i₀), norm_nonneg (1 - quatInner a' b')]
  have htailC_le : ‖tailC‖ ^ 2 ≤ 2 * ‖1 - quatInner b' c'‖ := by
    nlinarith [norm_nonneg (c' i₀), norm_nonneg (1 - quatInner b' c')]
  have htail_cs : ‖quatInner tailA tailC‖ ≤
      2 * Real.sqrt ‖1 - quatInner a' b'‖ * Real.sqrt ‖1 - quatInner b' c'‖ := by
    calc ‖quatInner tailA tailC‖ ≤ ‖tailA‖ * ‖tailC‖ := norm_quatInner_le tailA tailC
      _ ≤ Real.sqrt (2 * ‖1 - quatInner a' b'‖) * Real.sqrt (2 * ‖1 - quatInner b' c'‖) :=
          mul_le_mul (Real.le_sqrt_of_sq_le htailA_le) (Real.le_sqrt_of_sq_le htailC_le)
            (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt 2 * Real.sqrt 2) *
          Real.sqrt ‖1 - quatInner a' b'‖ * Real.sqrt ‖1 - quatInner b' c'‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]; ring
      _ = 2 * Real.sqrt ‖1 - quatInner a' b'‖ * Real.sqrt ‖1 - quatInner b' c'‖ := by
          rw [Real.mul_self_sqrt (by positivity)]
  have hscalar : ‖(1 : ℍ[ℝ]) - star (a' i₀) * c' i₀‖ ≤
      ‖1 - quatInner a' b'‖ + ‖1 - quatInner b' c'‖ := by
    rw [hab', hbc']; exact norm_one_sub_star_mul_le ha0_le hc0_le hr_nn hr_le
  rw [quatNonisotropicDist_def, quatNonisotropicDist_def, quatNonisotropicDist_def]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : ‖1 - quatInner a' c'‖ ≤ ‖1 - star (a' i₀) * c' i₀‖ + ‖quatInner tailA tailC‖ := by
    rw [hinner_split, sub_add_eq_sub_sub]; exact norm_sub_le _ _
  have hsq : (Real.sqrt ‖1 - quatInner a' b'‖ + Real.sqrt ‖1 - quatInner b' c'‖) ^ 2 =
      ‖1 - quatInner a' b'‖ + ‖1 - quatInner b' c'‖ +
        2 * Real.sqrt ‖1 - quatInner a' b'‖ * Real.sqrt ‖1 - quatInner b' c'‖ := by
    rw [add_sq, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]; ring
  linarith

/-- On `Metric.sphere 0 1`, `quatNonisotropicDist x y = 0` if and only if `x = y`. -/
theorem quatNonisotropicDist_eq_zero_iff_of_mem_sphere {n : ℕ}
    {x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hx : x ∈ Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (hy : y ∈ Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    quatNonisotropicDist x y = 0 ↔ x = y := by
  rw [quatNonisotropicDist_def, Real.sqrt_eq_zero (norm_nonneg _), norm_eq_zero, sub_eq_zero,
    eq_comm]
  exact quatInner_eq_one_iff_of_mem_sphere hx hy

/-- Lower Euclidean comparison bound on `Metric.sphere 0 1`:
`‖x - y‖ / √2 ≤ quatNonisotropicDist x y`. -/
theorem norm_sub_div_sqrt_two_le_quatNonisotropicDist {n : ℕ}
    {x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hx : x ∈ Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (hy : y ∈ Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    ‖x - y‖ / Real.sqrt 2 ≤ quatNonisotropicDist x y := by
  rw [mem_sphere_zero_iff_norm] at hx hy
  have hsq : ‖x - y‖ ^ 2 / 2 ≤ ‖1 - quatInner x y‖ := by
    have hsq_re : (1 - quatInner x y).re ^ 2 ≤ ‖1 - quatInner x y‖ ^ 2 := by
      rw [sq ‖1 - quatInner x y‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      nlinarith [sq_nonneg (1 - quatInner x y).imI, sq_nonneg (1 - quatInner x y).imJ,
        sq_nonneg (1 - quatInner x y).imK]
    have hre : 1 - (quatInner x y).re ≤ ‖1 - quatInner x y‖ := by
      have : (1 - quatInner x y).re ≤ ‖1 - quatInner x y‖ := by
        nlinarith [norm_nonneg (1 - quatInner x y)]
      simpa using this
    have hnorm : ‖x - y‖ ^ 2 = 2 * (1 - (quatInner x y).re) := by
      rw [norm_sub_sq_real, hx, hy, re_quatInner]; ring
    linarith
  rw [quatNonisotropicDist_def]
  refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (norm_nonneg _)]
  exact hsq

/-- Upper Euclidean comparison bound on `Metric.sphere 0 1`:
`quatNonisotropicDist x y ≤ √‖x - y‖`. -/
theorem quatNonisotropicDist_le_sqrt_norm_sub {n : ℕ}
    {x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hx : x ∈ Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    quatNonisotropicDist x y ≤ Real.sqrt ‖x - y‖ := by
  rw [mem_sphere_zero_iff_norm] at hx
  rw [quatNonisotropicDist_def]
  refine Real.sqrt_le_sqrt ?_
  have h1 : (1 : ℍ[ℝ]) - quatInner x y = quatInner x (x - y) := by
    rw [quatInner_sub_right, quatInner_self, hx]
    simp
  rw [h1]
  simpa [hx] using norm_quatInner_le x (x - y)

end NonisotropicDist

/-! ### 5. Quaternionic Unit Ball Möbius Automorphisms -/

section QuatMobius

/-- The radial Möbius scaling factor `s_a = √(1 - ‖a‖²)`. -/
noncomputable def quatMobiusFactor {n : ℕ} (a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : ℝ :=
  Real.sqrt (1 - ‖a‖ ^ 2)

/-- Defining formula for `PaperLib.Quaternion.quatMobiusFactor`. -/
theorem quatMobiusFactor_def {n : ℕ} (a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatMobiusFactor a = Real.sqrt (1 - ‖a‖ ^ 2) :=
  (rfl)

@[simp, grind =]
theorem quatMobiusFactor_zero {n : ℕ} :
    quatMobiusFactor (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) = 1 := by
  simp [quatMobiusFactor_def]

/-- The Hermitian quaternionic Möbius projection matrix
$A_a = \frac{1 - s_a}{\|a\|^2} a a^* + s_a I$ for $a \neq 0$, and $A_0 = I$. -/
noncomputable def quatMobiusMatrix {n : ℕ} (a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    Matrix (Fin n) (Fin n) ℍ[ℝ] :=
  @ite (Matrix (Fin n) (Fin n) ℍ[ℝ]) (a = 0) (Classical.propDecidable (a = 0)) 1
    (((1 - quatMobiusFactor a) / ‖a‖ ^ 2) • Matrix.of (fun i j ↦ a i * star (a j)) +
      quatMobiusFactor a • 1)

/-- Defining formula for `PaperLib.Quaternion.quatMobiusMatrix`. -/
theorem quatMobiusMatrix_def {n : ℕ} (a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatMobiusMatrix a =
      @ite (Matrix (Fin n) (Fin n) ℍ[ℝ]) (a = 0) (Classical.propDecidable (a = 0)) 1
        (((1 - quatMobiusFactor a) / ‖a‖ ^ 2) • Matrix.of (fun i j ↦ a i * star (a j)) +
          quatMobiusFactor a • 1) :=
  (rfl)

@[simp, grind =]
theorem quatMobiusMatrix_zero {n : ℕ} :
    quatMobiusMatrix (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) = 1 := by
  simp [quatMobiusMatrix_def]

/-- Explicit formula for `PaperLib.Quaternion.quatMobiusMatrix a` when `a ≠ 0`. -/
theorem quatMobiusMatrix_of_ne_zero {n : ℕ} {a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (ha : a ≠ 0) :
    quatMobiusMatrix a =
      ((1 - quatMobiusFactor a) / ‖a‖ ^ 2) • Matrix.of (fun i j ↦ a i * star (a j)) +
        quatMobiusFactor a • 1 := by
  simp [quatMobiusMatrix_def, ha]

/-- `quatMobiusMatrix a` is Hermitian: `(quatMobiusMatrix a)ᴴ = quatMobiusMatrix a`. -/
@[simp, grind =]
theorem quatMobiusMatrix_conjTranspose {n : ℕ} (a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    (quatMobiusMatrix a)ᴴ = quatMobiusMatrix a := by
  by_cases ha : a = 0
  · subst ha; simp
  rw [quatMobiusMatrix_of_ne_zero ha]
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm]

/-- Action of `quatMobiusMatrix a` on an arbitrary vector `q`:
`WithLp.toLp 2 (quatMobiusMatrix a *ᵥ q.ofLp) = a <• (((1 - s_a) / ‖a‖²) • quatInner a q) + s_a • q`
for `a ≠ 0`. -/
theorem toLp_quatMobiusMatrix_mulVec_of_ne_zero {n : ℕ}
    {a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (ha : a ≠ 0) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    WithLp.toLp 2 (quatMobiusMatrix a *ᵥ q.ofLp) =
      ((1 - quatMobiusFactor a) / ‖a‖ ^ 2) • (a <• quatInner a q) + quatMobiusFactor a • q := by
  refine PiLp.ext fun i ↦ ?_
  rw [quatMobiusMatrix_of_ne_zero ha]
  simp only [Matrix.mulVec, dotProduct, PiLp.add_apply, PiLp.smul_apply, op_smul_eq_mul,
    quatInner_def, Finset.mul_sum]
  simp [Matrix.one_apply, add_mul, Finset.sum_add_distrib, Finset.smul_sum, mul_assoc]

/-- `quatMobiusMatrix a` fixes `a`: `quatMobiusMatrix a *ᵥ a.ofLp = a.ofLp`. -/
@[simp, grind =]
theorem quatMobiusMatrix_mulVec_self {n : ℕ} (a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatMobiusMatrix a *ᵥ a.ofLp = a.ofLp := by
  by_cases ha : a = 0
  · subst ha; simp
  have hna : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hvec := toLp_quatMobiusMatrix_mulVec_of_ne_zero ha a; rw [quatInner_self] at hvec
  refine funext fun i ↦ ?_
  have h := congrArg (fun v : PiLp 2 (fun _ : Fin n ↦ ℍ[ℝ]) ↦ v i) hvec
  change (quatMobiusMatrix a *ᵥ a.ofLp) i = _ at h; rw [h]
  simp only [PiLp.add_apply, PiLp.smul_apply, op_smul_eq_mul, Quaternion.mul_coe_eq_smul,
    smul_smul, ← add_smul]
  rw [div_mul_cancel₀ _ hna, sub_add_cancel, one_smul]

/-- On vectors orthogonal to `a` (`quatInner a q = 0`), `quatMobiusMatrix a` acts by real scaling
`quatMobiusFactor a • q.ofLp`. -/
theorem quatMobiusMatrix_mulVec_of_quatInner_eq_zero {n : ℕ}
    {a q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (h : quatInner a q = 0) :
    quatMobiusMatrix a *ᵥ q.ofLp = quatMobiusFactor a • q.ofLp := by
  by_cases ha : a = 0
  · subst ha; simp
  simpa [h] using congrArg WithLp.ofLp (toLp_quatMobiusMatrix_mulVec_of_ne_zero ha q)

/-- Quadratic identity for `quatMobiusMatrix a` on `a ∈ Metric.closedBall 0 1`:
`WithLp.toLp 2 (quatMobiusMatrix a *ᵥ (quatMobiusMatrix a *ᵥ q.ofLp)) =`
`(1 - ‖a‖²) • q + a <• quatInner a q`. -/
theorem quatMobiusMatrix_sq_mulVec {n : ℕ} {a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    WithLp.toLp 2 (quatMobiusMatrix a *ᵥ (quatMobiusMatrix a *ᵥ q.ofLp)) =
      (1 - ‖a‖ ^ 2) • q + a <• quatInner a q := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  have ha1 : 0 ≤ 1 - ‖a‖ ^ 2 := by rw [mem_closedBall_zero_iff] at ha; nlinarith [norm_nonneg a]
  have hs2 : quatMobiusFactor a ^ 2 = 1 - ‖a‖ ^ 2 := Real.sq_sqrt ha1
  have hna : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha0)
  have h1 := toLp_quatMobiusMatrix_mulVec_of_ne_zero ha0 q
  have hinner : quatInner a (WithLp.toLp 2 (quatMobiusMatrix a *ᵥ q.ofLp)) = quatInner a q := by
    rw [h1, quatInner_add_right, quatInner_smul_real_right, quatInner_smul_real_right,
      quatInner_op_smul_right, quatInner_self, Quaternion.coe_mul_eq_smul, smul_smul,
      div_mul_cancel₀ _ hna, ← add_smul, sub_add_cancel, one_smul]
  have h2 := toLp_quatMobiusMatrix_mulVec_of_ne_zero ha0
    (WithLp.toLp 2 (quatMobiusMatrix a *ᵥ q.ofLp))
  rw [WithLp.ofLp_toLp, hinner, h1] at h2
  rw [h2, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, ← sq, hs2]
  have hcoeff : (1 - quatMobiusFactor a) / ‖a‖ ^ 2 +
      quatMobiusFactor a * ((1 - quatMobiusFactor a) / ‖a‖ ^ 2) = 1 := by
    have hfac : (1 - quatMobiusFactor a) * (1 + quatMobiusFactor a) = ‖a‖ ^ 2 := by nlinarith [hs2]
    field_simp [hna]; linarith [hfac]
  rw [hcoeff, one_smul, add_comm]

/-- Inner product identity:
`quatInner a (WithLp.toLp 2 (quatMobiusMatrix a *ᵥ q.ofLp)) = quatInner a q`. -/
theorem quatInner_quatMobiusMatrix_mulVec {n : ℕ} (a q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatInner a (WithLp.toLp 2 (quatMobiusMatrix a *ᵥ q.ofLp)) = quatInner a q := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  have hna : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha0)
  rw [toLp_quatMobiusMatrix_mulVec_of_ne_zero ha0 q, quatInner_add_right,
    quatInner_smul_real_right, quatInner_smul_real_right, quatInner_op_smul_right,
    quatInner_self, Quaternion.coe_mul_eq_smul, smul_smul, div_mul_cancel₀ _ hna,
    ← add_smul, sub_add_cancel, one_smul]

/-- The involutive quaternionic Möbius automorphism
$\varphi_a(q) = (a - A_a q)(1 - \langle a, q \rangle_{\mathbb{H}})^{-1}$ on
`PiLp 2 (fun _ : Fin n ↦ ℍ[ℝ])`. -/
noncomputable def quatUnitBallMobius {n : ℕ} (a q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] :=
  (a - WithLp.toLp 2 (quatMobiusMatrix a *ᵥ q.ofLp)) <• (1 - quatInner a q)⁻¹

/-- Defining formula for `PaperLib.Quaternion.quatUnitBallMobius`. -/
theorem quatUnitBallMobius_def {n : ℕ} (a q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatUnitBallMobius a q =
      (a - WithLp.toLp 2 (quatMobiusMatrix a *ᵥ q.ofLp)) <• (1 - quatInner a q)⁻¹ :=
  (rfl)

@[simp, grind =]
theorem quatUnitBallMobius_zero_left {n : ℕ} (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatUnitBallMobius (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) q = -q := by simp [quatUnitBallMobius_def]

@[simp, grind =]
theorem quatUnitBallMobius_zero_right {n : ℕ} (a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatUnitBallMobius a 0 = a := by simp [quatUnitBallMobius_def]

@[simp, grind =]
theorem quatUnitBallMobius_self {n : ℕ} (a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatUnitBallMobius a a = 0 := by simp [quatUnitBallMobius_def]

/-- Inner product of `quatMobiusMatrix a`-transformed vectors for `a ∈ Metric.closedBall 0 1`:
`quatInner (A_a p) (A_a q) = (1 - ‖a‖²) • quatInner p q + quatInner p a * quatInner a q`. -/
private lemma quatInner_quatMobiusMatrix_mulVec_both {n : ℕ}
    {a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (p q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatInner (WithLp.toLp 2 (quatMobiusMatrix a *ᵥ p.ofLp))
        (WithLp.toLp 2 (quatMobiusMatrix a *ᵥ q.ofLp)) =
      (1 - ‖a‖ ^ 2) • quatInner p q + quatInner p a * quatInner a q := by
  have hinner : quatInner (WithLp.toLp 2 (quatMobiusMatrix a *ᵥ p.ofLp))
        (WithLp.toLp 2 (quatMobiusMatrix a *ᵥ q.ofLp)) =
      quatInner p (WithLp.toLp 2 (quatMobiusMatrix a *ᵥ (quatMobiusMatrix a *ᵥ q.ofLp))) := by
    change star (quatMobiusMatrix a *ᵥ p.ofLp) ⬝ᵥ (quatMobiusMatrix a *ᵥ q.ofLp) =
      star p.ofLp ⬝ᵥ (quatMobiusMatrix a *ᵥ (quatMobiusMatrix a *ᵥ q.ofLp))
    calc star (quatMobiusMatrix a *ᵥ p.ofLp) ⬝ᵥ (quatMobiusMatrix a *ᵥ q.ofLp)
        = (star p.ofLp ᵥ* (quatMobiusMatrix a)ᴴ) ⬝ᵥ (quatMobiusMatrix a *ᵥ q.ofLp) := by
            rw [Matrix.star_mulVec]
      _ = (star p.ofLp ᵥ* quatMobiusMatrix a) ⬝ᵥ (quatMobiusMatrix a *ᵥ q.ofLp) := by
            rw [quatMobiusMatrix_conjTranspose]
      _ = star p.ofLp ⬝ᵥ (quatMobiusMatrix a *ᵥ (quatMobiusMatrix a *ᵥ q.ofLp)) := by
            rw [← Matrix.dotProduct_mulVec]
  rw [hinner, quatMobiusMatrix_sq_mulVec ha q, quatInner_add_right, quatInner_smul_real_right,
    quatInner_op_smul_right]

/-- Norm squared of the numerator `a - A_a q` for `a ∈ Metric.closedBall 0 1`:
`‖a - A_a q‖² = ‖1 - ⟨a, q⟩‖² - (1 - ‖a‖²)(1 - ‖q‖²)`. -/
private lemma norm_sub_quatMobiusMatrix_mulVec_sq {n : ℕ}
    {a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    ‖a - WithLp.toLp 2 (quatMobiusMatrix a *ᵥ q.ofLp)‖ ^ 2 =
      ‖1 - quatInner a q‖ ^ 2 - (1 - ‖a‖ ^ 2) * (1 - ‖q‖ ^ 2) := by
  let Aq : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] := WithLp.toLp 2 (quatMobiusMatrix a *ᵥ q.ofLp)
  have hAq_sq : ‖Aq‖ ^ 2 = (1 - ‖a‖ ^ 2) * ‖q‖ ^ 2 + ‖quatInner a q‖ ^ 2 := by
    have hinner := quatInner_quatMobiusMatrix_mulVec_both ha q q
    change quatInner Aq Aq = _ at hinner
    rw [quatInner_self, quatInner_self, ← quatInner_star a q, Quaternion.star_mul_self,
      Quaternion.normSq_eq_norm_mul_self, ← sq, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul,
      ← Quaternion.coe_add, Quaternion.coe_inj] at hinner
    exact hinner
  have hre_aq : inner ℝ a Aq = (quatInner a q).re := by
    rw [← re_quatInner, quatInner_quatMobiusMatrix_mulVec]
  have hden : ‖1 - quatInner a q‖ ^ 2 = 1 - 2 * (quatInner a q).re + ‖quatInner a q‖ ^ 2 := by
    simp only [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, zero_sub]
    ring
  rw [norm_sub_sq_real, hre_aq, hAq_sq, hden]; ring

/-- **Two-point Möbius inner-product identity** on `Metric.ball 0 1 × Metric.closedBall 0 1`:
`1 - quatInner (quatUnitBallMobius a p) (quatUnitBallMobius a q)` equals
`((1 - ‖a‖² : ℝ) : ℍ[ℝ]) * (1 - quatInner p a)⁻¹ * (1 - quatInner p q) * (1 - quatInner a q)⁻¹`. -/
theorem one_sub_quatInner_quatUnitBallMobius {n : ℕ}
    {a p q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (hp : p ∈ Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (hq : q ∈ Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    1 - quatInner (quatUnitBallMobius a p) (quatUnitBallMobius a q) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℍ[ℝ]) * (1 - quatInner p a)⁻¹ *
        (1 - quatInner p q) * (1 - quatInner a q)⁻¹ := by
  have hpa : 1 - quatInner p a ≠ 0 := by
    rw [show 1 - quatInner p a = star (1 - quatInner a p) by simp]
    exact star_ne_zero.mpr (one_sub_quatInner_ne_zero ha hp)
  have haq : 1 - quatInner a q ≠ 0 := one_sub_quatInner_ne_zero ha hq
  let Ap : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] := WithLp.toLp 2 (quatMobiusMatrix a *ᵥ p.ofLp)
  let Aq : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] := WithLp.toLp 2 (quatMobiusMatrix a *ᵥ q.ofLp)
  have hinner_num : quatInner (a - Ap) (a - Aq) =
      ((‖a‖ ^ 2 : ℝ) : ℍ[ℝ]) - quatInner a q - quatInner p a +
        ((1 - ‖a‖ ^ 2) • quatInner p q + quatInner p a * quatInner a q) := by
    have hAp_a : quatInner Ap a = quatInner p a := by
      rw [← quatInner_star, quatInner_quatMobiusMatrix_mulVec, quatInner_star]
    rw [quatInner_sub_left, quatInner_sub_right, quatInner_sub_right, quatInner_self, hAp_a,
      quatInner_quatMobiusMatrix_mulVec,
      quatInner_quatMobiusMatrix_mulVec_both (ball_subset_closedBall ha) p q]
    abel
  have hmid : (1 - quatInner p a) * (1 - quatInner a q) - quatInner (a - Ap) (a - Aq) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℍ[ℝ]) * (1 - quatInner p q) := by
    rw [hinner_num, mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one,
      ← Quaternion.coe_mul_eq_smul, mul_sub, mul_one, Quaternion.coe_sub, Quaternion.coe_one]
    abel
  have hphi : quatInner (quatUnitBallMobius a p) (quatUnitBallMobius a q) =
      (1 - quatInner p a)⁻¹ * quatInner (a - Ap) (a - Aq) * (1 - quatInner a q)⁻¹ := by
    rw [quatUnitBallMobius_def, quatUnitBallMobius_def, quatInner_op_smul_left,
      quatInner_op_smul_right, star_inv₀, star_sub, star_one, quatInner_star, mul_assoc]
  calc
    1 - quatInner (quatUnitBallMobius a p) (quatUnitBallMobius a q)
        = (1 - quatInner p a)⁻¹ * ((1 - quatInner p a) * (1 - quatInner a q)) *
            (1 - quatInner a q)⁻¹ -
          (1 - quatInner p a)⁻¹ * quatInner (a - Ap) (a - Aq) * (1 - quatInner a q)⁻¹ := by
          rw [hphi, ← mul_assoc _ (1 - quatInner p a), inv_mul_cancel₀ hpa, one_mul,
            mul_inv_cancel₀ haq]
    _ = (1 - quatInner p a)⁻¹ *
          ((1 - quatInner p a) * (1 - quatInner a q) - quatInner (a - Ap) (a - Aq)) *
          (1 - quatInner a q)⁻¹ := by rw [← sub_mul, ← mul_sub]
    _ = ((1 - ‖a‖ ^ 2 : ℝ) : ℍ[ℝ]) * (1 - quatInner p a)⁻¹ *
          (1 - quatInner p q) * (1 - quatInner a q)⁻¹ := by
          rw [hmid]
          simp only [mul_assoc]
          rw [← mul_assoc (1 - quatInner p a)⁻¹, ← Quaternion.coe_commutes (1 - ‖a‖ ^ 2),
            mul_assoc ((1 - ‖a‖ ^ 2 : ℝ) : ℍ[ℝ])]

/-- Norm of `1 - quatInner (quatUnitBallMobius a p) (quatUnitBallMobius a q)` on
`Metric.ball 0 1 × Metric.closedBall 0 1`. -/
theorem norm_one_sub_quatInner_quatUnitBallMobius {n : ℕ}
    {a p q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (hp : p ∈ Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (hq : q ∈ Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    ‖1 - quatInner (quatUnitBallMobius a p) (quatUnitBallMobius a q)‖ =
      (1 - ‖a‖ ^ 2) * ‖1 - quatInner p q‖ / (‖1 - quatInner p a‖ * ‖1 - quatInner a q‖) := by
  have ha1 : 0 ≤ 1 - ‖a‖ ^ 2 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
  rw [one_sub_quatInner_quatUnitBallMobius ha hp hq, norm_mul, norm_mul, norm_mul, norm_inv,
    norm_inv, Quaternion.norm_coe, Real.norm_of_nonneg ha1]
  ring

/-- Korányi distance transformation law under `quatUnitBallMobius a` for
`a ∈ Metric.ball 0 1` and `p, q ∈ Metric.closedBall 0 1`. -/
theorem quatNonisotropicDist_quatUnitBallMobius {n : ℕ}
    {a p q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (hp : p ∈ Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (hq : q ∈ Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    quatNonisotropicDist (quatUnitBallMobius a p) (quatUnitBallMobius a q) =
      Real.sqrt (1 - ‖a‖ ^ 2) * quatNonisotropicDist p q /
        (quatNonisotropicDist p a * quatNonisotropicDist a q) := by
  have ha1 : 0 ≤ 1 - ‖a‖ ^ 2 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
  simp only [quatNonisotropicDist_def]
  rw [norm_one_sub_quatInner_quatUnitBallMobius ha hp hq, Real.sqrt_div (by positivity),
    Real.sqrt_mul ha1, Real.sqrt_mul (norm_nonneg _)]

/-- Fundamental quaternionic Möbius norm identity on `Metric.ball 0 1 × Metric.closedBall 0 1`:
`1 - ‖quatUnitBallMobius a q‖² = (1 - ‖a‖²) * (1 - ‖q‖²) / ‖1 - quatInner a q‖²`. -/
theorem one_sub_norm_quatUnitBallMobius_sq {n : ℕ} {a q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (hq : q ∈ Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    1 - ‖quatUnitBallMobius a q‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖q‖ ^ 2) / ‖1 - quatInner a q‖ ^ 2 := by
  have hd : ‖1 - quatInner a q‖ ≠ 0 := norm_ne_zero_iff.mpr (one_sub_quatInner_ne_zero ha hq)
  rw [quatUnitBallMobius_def, norm_smul, norm_op, norm_inv, mul_pow, inv_pow,
    norm_sub_quatMobiusMatrix_mulVec_sq (ball_subset_closedBall ha) q]
  field_simp [hd]
  ring

private lemma norm_one_sub_quatInner_bounds {n : ℕ} {a q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    1 - ‖q‖ ≤ ‖1 - quatInner a q‖ ∧ ‖1 - quatInner a q‖ ≤ 1 + ‖q‖ := by
  rw [mem_ball_zero_iff] at ha
  have hcs : ‖quatInner a q‖ ≤ ‖q‖ :=
    (norm_quatInner_le a q).trans (by nlinarith [norm_nonneg a, norm_nonneg q])
  have h1 := norm_sub_norm_le (1 : ℍ[ℝ]) (quatInner a q)
  have h2 := norm_sub_le (1 : ℍ[ℝ]) (quatInner a q)
  rw [norm_one] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Two-sided Möbius norm lower bound on `Metric.ball 0 1 × Metric.ball 0 1`:
`(1 - ‖a‖²) * ((1 - ‖q‖) / (1 + ‖q‖)) ≤ 1 - ‖quatUnitBallMobius a q‖²`. -/
theorem le_one_sub_norm_quatUnitBallMobius_sq {n : ℕ} {a q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (hq : q ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    (1 - ‖a‖ ^ 2) * ((1 - ‖q‖) / (1 + ‖q‖)) ≤ 1 - ‖quatUnitBallMobius a q‖ ^ 2 := by
  have hq' := mem_ball_zero_iff.mp hq
  have ha' := mem_ball_zero_iff.mp ha
  have h1q_pos : 0 < 1 - ‖q‖ := sub_pos.mpr hq'
  have hq1_pos : 0 < 1 + ‖q‖ := by linarith [norm_nonneg q]
  have hnum_nn : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖q‖ ^ 2) := by
    refine mul_nonneg ?_ ?_ <;> nlinarith [norm_nonneg a, norm_nonneg q]
  obtain ⟨_, hhi⟩ := norm_one_sub_quatInner_bounds ha (q := q)
  have hden_pos : 0 < ‖1 - quatInner a q‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (one_sub_quatInner_ne_zero ha (ball_subset_closedBall hq)))
  have hdiv := div_le_div_of_nonneg_left hnum_nn hden_pos (pow_le_pow_left₀ (norm_nonneg _) hhi 2)
  rw [← one_sub_norm_quatUnitBallMobius_sq ha (ball_subset_closedBall hq)] at hdiv
  have hid : (1 - ‖a‖ ^ 2) * ((1 - ‖q‖) / (1 + ‖q‖)) =
      (1 - ‖a‖ ^ 2) * (1 - ‖q‖ ^ 2) / (1 + ‖q‖) ^ 2 := by
    have hne : 1 + ‖q‖ ≠ 0 := hq1_pos.ne'; field_simp [hne]; ring
  rwa [hid]

/-- Two-sided Möbius norm upper bound on `Metric.ball 0 1 × Metric.ball 0 1`:
`1 - ‖quatUnitBallMobius a q‖² ≤ (1 - ‖a‖²) * ((1 + ‖q‖) / (1 - ‖q‖))`. -/
theorem one_sub_norm_quatUnitBallMobius_sq_le {n : ℕ} {a q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (hq : q ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    1 - ‖quatUnitBallMobius a q‖ ^ 2 ≤ (1 - ‖a‖ ^ 2) * ((1 + ‖q‖) / (1 - ‖q‖)) := by
  have hq' := mem_ball_zero_iff.mp hq; have ha' := mem_ball_zero_iff.mp ha
  have h1q_pos : 0 < 1 - ‖q‖ := sub_pos.mpr hq'
  have hnum_nn : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖q‖ ^ 2) := by
    refine mul_nonneg ?_ ?_ <;> nlinarith [norm_nonneg a, norm_nonneg q]
  obtain ⟨hlo, _⟩ := norm_one_sub_quatInner_bounds ha (q := q)
  have hdiv := div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos h1q_pos)
    (pow_le_pow_left₀ h1q_pos.le hlo 2)
  rw [← one_sub_norm_quatUnitBallMobius_sq ha (ball_subset_closedBall hq)] at hdiv
  have hid : (1 - ‖a‖ ^ 2) * ((1 + ‖q‖) / (1 - ‖q‖)) =
      (1 - ‖a‖ ^ 2) * (1 - ‖q‖ ^ 2) / (1 - ‖q‖) ^ 2 := by
    have hne : 1 - ‖q‖ ≠ 0 := h1q_pos.ne'; field_simp [hne]; ring
  rwa [hid]

/-- `quatUnitBallMobius a` maps `Metric.ball 0 1` into itself for `a ∈ Metric.ball 0 1`. -/
theorem mapsTo_ball_quatUnitBallMobius {n : ℕ} {a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    MapsTo (quatUnitBallMobius a) (Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
      (Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) := by
  intro q hq
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
  have hq1 : 0 < 1 - ‖q‖ ^ 2 := by rw [mem_ball_zero_iff] at hq; nlinarith [norm_nonneg q]
  have hden : 0 < ‖1 - quatInner a q‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (one_sub_quatInner_ne_zero ha (ball_subset_closedBall hq)))
  have hpos : 0 < 1 - ‖quatUnitBallMobius a q‖ ^ 2 := by
    rw [one_sub_norm_quatUnitBallMobius_sq ha (ball_subset_closedBall hq)]; positivity
  rw [mem_ball_zero_iff]; nlinarith [norm_nonneg (quatUnitBallMobius a q)]

/-- `quatUnitBallMobius a` maps `Metric.closedBall 0 1` into itself for `a ∈ Metric.ball 0 1`. -/
theorem mapsTo_closedBall_quatUnitBallMobius {n : ℕ} {a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    MapsTo (quatUnitBallMobius a) (Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
      (Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) := by
  intro q hq
  have ha1 : 0 ≤ 1 - ‖a‖ ^ 2 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
  have hq1 : 0 ≤ 1 - ‖q‖ ^ 2 := by rw [mem_closedBall_zero_iff] at hq; nlinarith [norm_nonneg q]
  have hnn : 0 ≤ 1 - ‖quatUnitBallMobius a q‖ ^ 2 := by
    rw [one_sub_norm_quatUnitBallMobius_sq ha hq]; positivity
  rw [mem_closedBall_zero_iff]; nlinarith [norm_nonneg (quatUnitBallMobius a q)]

/-- `quatUnitBallMobius a` maps `Metric.sphere 0 1` into itself for `a ∈ Metric.ball 0 1`. -/
theorem mapsTo_sphere_quatUnitBallMobius {n : ℕ} {a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    MapsTo (quatUnitBallMobius a) (Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
      (Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) := by
  intro q hq
  have h0 : 1 - ‖quatUnitBallMobius a q‖ ^ 2 = 0 := by
    rw [one_sub_norm_quatUnitBallMobius_sq ha (sphere_subset_closedBall hq),
      mem_sphere_zero_iff_norm.mp hq]; simp
  rw [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg (quatUnitBallMobius a q)]

/-- **Involution law**: `quatUnitBallMobius a (quatUnitBallMobius a q) = q` for all
`a ∈ Metric.ball 0 1` and `q ∈ Metric.closedBall 0 1`. -/
@[simp]
theorem quatUnitBallMobius_quatUnitBallMobius {n : ℕ} {a q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (hq : q ∈ Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    quatUnitBallMobius a (quatUnitBallMobius a q) = q := by
  have hd : 1 - quatInner a q ≠ 0 := one_sub_quatInner_ne_zero ha hq
  have ha1_pos : 0 < 1 - ‖a‖ ^ 2 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
  have ha1_ne : ((1 - ‖a‖ ^ 2 : ℝ) : ℍ[ℝ]) ≠ 0 := by
    rw [ne_eq, ← Quaternion.coe_zero, Quaternion.coe_inj]; exact ha1_pos.ne'
  set w := quatUnitBallMobius a q
  have haw : quatInner a w = (((‖a‖ ^ 2 : ℝ) : ℍ[ℝ]) - quatInner a q) * (1 - quatInner a q)⁻¹ := by
    dsimp only [w]
    rw [quatUnitBallMobius_def, quatInner_op_smul_right, quatInner_sub_right, quatInner_self,
      quatInner_quatMobiusMatrix_mulVec]
  have h1_sub_aw : 1 - quatInner a w = ((1 - ‖a‖ ^ 2 : ℝ) : ℍ[ℝ]) * (1 - quatInner a q)⁻¹ := by
    rw [haw]; nth_rw 1 [← mul_inv_cancel₀ hd]; rw [← sub_mul]
    congr 1; rw [Quaternion.coe_sub, Quaternion.coe_one]; abel
  have hinv : (1 - quatInner a w)⁻¹ = (1 - quatInner a q) * ((1 - ‖a‖ ^ 2 : ℝ) : ℍ[ℝ])⁻¹ := by
    rw [h1_sub_aw, mul_inv_rev, inv_inv]
  have hAw : WithLp.toLp 2 (quatMobiusMatrix a *ᵥ w.ofLp) =
      (a - ((1 - ‖a‖ ^ 2) • q + a <• quatInner a q)) <• (1 - quatInner a q)⁻¹ := by
    have hmul : quatMobiusMatrix a *ᵥ w.ofLp =
        (a.ofLp - quatMobiusMatrix a *ᵥ (quatMobiusMatrix a *ᵥ q.ofLp)) <•
          (1 - quatInner a q)⁻¹ := by
      dsimp only [w]; rw [quatUnitBallMobius_def]
      change quatMobiusMatrix a *ᵥ
        (op (1 - quatInner a q)⁻¹ • (a.ofLp - quatMobiusMatrix a *ᵥ q.ofLp)) = _
      rw [Matrix.mulVec_smul, Matrix.mulVec_sub, quatMobiusMatrix_mulVec_self]
    rw [hmul]; refine PiLp.ext fun i ↦ ?_
    have hsq := congrArg (fun v : PiLp 2 (fun _ : Fin n ↦ ℍ[ℝ]) ↦ v i)
      (quatMobiusMatrix_sq_mulVec (ball_subset_closedBall ha) q)
    simp only [Pi.smul_apply, Pi.sub_apply, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.add_apply, op_smul_eq_mul] at hsq ⊢
    rw [hsq]
  have hnum : a - WithLp.toLp 2 (quatMobiusMatrix a *ᵥ w.ofLp) =
      ((1 - ‖a‖ ^ 2) • q) <• (1 - quatInner a q)⁻¹ := by
    rw [hAw]; refine PiLp.ext fun i ↦ ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, op_smul_eq_mul]
    calc a i - (a i - ((1 - ‖a‖ ^ 2) • q i + a i * quatInner a q)) * (1 - quatInner a q)⁻¹
        = (a i * (1 - quatInner a q) -
            (a i - ((1 - ‖a‖ ^ 2) • q i + a i * quatInner a q))) * (1 - quatInner a q)⁻¹ := by
          symm; conv_lhs => rw [sub_mul, mul_inv_cancel_right₀ hd]
      _ = ((1 - ‖a‖ ^ 2) • q i) * (1 - quatInner a q)⁻¹ := by
          congr 1; rw [mul_sub, mul_one]; abel
  change quatUnitBallMobius a w = q; rw [quatUnitBallMobius_def, hnum, hinv]
  refine PiLp.ext fun i ↦ ?_
  simp only [PiLp.smul_apply, op_smul_eq_mul, mul_assoc, inv_mul_cancel_left₀ hd]
  rw [← Quaternion.mul_coe_eq_smul, mul_assoc, mul_inv_cancel₀ ha1_ne, mul_one]

private noncomputable def quatInnerCLM {n : ℕ} (a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) →L[ℝ] ℍ[ℝ] :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ quatInner a x
      map_add' := quatInner_add_right a
      map_smul' := fun r x ↦ quatInner_smul_real_right r a x } ‖a‖ (norm_quatInner_le a)

private noncomputable def quatMobiusMatrixCLM {n : ℕ} (a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) →L[ℝ] (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (quatMobiusMatrix a *ᵥ x.ofLp)
      map_add' := fun x y ↦ by refine PiLp.ext fun i ↦ ?_; simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by refine PiLp.ext fun i ↦ ?_; simp [Matrix.mulVec_smul] }

private noncomputable def quatRightSmulCLM (n : ℕ) :
    (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) →L[ℝ] ℍ[ℝ] →L[ℝ] (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun p ↦ x <• p
          map_add' := fun p₁ p₂ ↦ by rw [MulOpposite.op_add, add_smul]
          map_smul' := fun r p ↦ by
            refine PiLp.ext fun i ↦ ?_
            change x i * (r • p) = r • (x i * p); exact mul_smul_comm r (x i) p }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun p ↦ smul_add (op p) x₁ x₂
      map_smul' := fun r x ↦ LinearMap.ext fun p ↦ PiLp.ext fun i ↦ by
        change (r • x i) * p = r • (x i * p); exact smul_mul_assoc r (x i) p }
    1 (fun x p ↦ by change ‖x <• p‖ ≤ 1 * ‖x‖ * ‖p‖; rw [one_mul, norm_smul, norm_op, mul_comm])

private lemma quatInnerCLM_apply {n : ℕ} (a x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatInnerCLM a x = quatInner a x := rfl

private lemma quatMobiusMatrixCLM_apply {n : ℕ} (a x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatMobiusMatrixCLM a x = WithLp.toLp 2 (quatMobiusMatrix a *ᵥ x.ofLp) := rfl

private lemma quatRightSmulCLM_apply {n : ℕ} (x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (p : ℍ[ℝ]) :
    quatRightSmulCLM n x p = x <• p := rfl

/-- Real smoothness of `q ↦ quatUnitBallMobius a q` at every `q` with `1 - quatInner a q ≠ 0`. -/
theorem contDiffAt_quatUnitBallMobius {n : ℕ} {a q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (h : 1 - quatInner a q ≠ 0) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (quatUnitBallMobius a) q := by
  have hfun : quatUnitBallMobius a =
      fun x ↦ quatRightSmulCLM n (a - quatMobiusMatrixCLM a x)
        (Ring.inverse (1 - quatInnerCLM a x)) := by
    funext x
    rw [quatUnitBallMobius_def, quatRightSmulCLM_apply, quatMobiusMatrixCLM_apply,
      quatInnerCLM_apply, Ring.inverse_eq_inv']
  rw [hfun]
  have hnum : ContDiffAt ℝ m (fun x ↦ a - quatMobiusMatrixCLM a x) q :=
    contDiffAt_const.sub (quatMobiusMatrixCLM a).contDiff.contDiffAt
  have hq_ne : 1 - quatInnerCLM a q ≠ 0 := by simpa [quatInnerCLM_apply] using h
  have hden : ContDiffAt ℝ m (fun x ↦ Ring.inverse (1 - quatInnerCLM a x)) q :=
    (contDiffAt_ringInverse ℝ (Units.mk0 (1 - quatInnerCLM a q) hq_ne)).comp q
      (contDiffAt_const.sub (quatInnerCLM a).contDiff.contDiffAt)
  exact ((quatRightSmulCLM n).contDiff.contDiffAt.comp q hnum).clm_apply hden

/-- `quatUnitBallMobius a` is `C^∞` on `Metric.ball 0 1` for `a ∈ Metric.ball 0 1`. -/
theorem contDiffOn_quatUnitBallMobius_ball {n : ℕ} {a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    ContDiffOn ℝ ⊤ (quatUnitBallMobius a) (Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :=
  fun _ hq ↦
    (contDiffAt_quatUnitBallMobius
      (one_sub_quatInner_ne_zero ha (ball_subset_closedBall hq))).contDiffWithinAt

/-- `quatUnitBallMobius a` is `C^∞` on the open locus `{q | 1 - quatInner a q ≠ 0}`. -/
theorem contDiffOn_quatUnitBallMobius_ne_zero {n : ℕ} (a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    ContDiffOn ℝ ⊤ (quatUnitBallMobius a)
      {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] | 1 - quatInner a q ≠ 0} :=
  fun _ hq ↦ (contDiffAt_quatUnitBallMobius hq).contDiffWithinAt

private lemma continuousOn_closedBall_quatUnitBallMobius {n : ℕ}
    {a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    ContinuousOn (quatUnitBallMobius a)
      (Metric.closedBall (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :=
  fun _ hq ↦ (contDiffAt_quatUnitBallMobius (one_sub_quatInner_ne_zero ha hq)
    (m := 0)).continuousAt.continuousWithinAt

/-- The quaternionic Möbius involution restricted to the unit sphere `Metric.sphere 0 1`, bundled
as a self-homeomorphism `sphere 0 1 ≃ₜ sphere 0 1`. -/
noncomputable def quatUnitBallMobiusSphere {n : ℕ} {a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ≃ₜ
      Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 where
  toFun η := ⟨quatUnitBallMobius a η.1, mapsTo_sphere_quatUnitBallMobius ha η.2⟩
  invFun η := ⟨quatUnitBallMobius a η.1, mapsTo_sphere_quatUnitBallMobius ha η.2⟩
  left_inv η :=
    Subtype.ext (quatUnitBallMobius_quatUnitBallMobius ha (sphere_subset_closedBall η.2))
  right_inv η :=
    Subtype.ext (quatUnitBallMobius_quatUnitBallMobius ha (sphere_subset_closedBall η.2))
  continuous_toFun :=
    ((continuousOn_closedBall_quatUnitBallMobius ha).comp_continuous continuous_subtype_val
      fun η ↦ sphere_subset_closedBall η.2).subtype_mk _
  continuous_invFun :=
    ((continuousOn_closedBall_quatUnitBallMobius ha).comp_continuous continuous_subtype_val
      fun η ↦ sphere_subset_closedBall η.2).subtype_mk _

@[simp, grind =]
theorem coe_quatUnitBallMobiusSphere_apply {n : ℕ} {a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    (quatUnitBallMobiusSphere ha η : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) = quatUnitBallMobius a η.1 :=
  (rfl)

@[simp, grind =]
theorem quatUnitBallMobiusSphere_symm {n : ℕ} {a : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (ha : a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    (quatUnitBallMobiusSphere ha).symm = quatUnitBallMobiusSphere ha :=
  (rfl)

/-- Nontrivial `n = 2` non-vacuity witness: there exist `a ∈ ball 0 1` and `ζ ∈ sphere 0 1` in
`ℍ²` with non-real `quatInner a ζ` such that `quatUnitBallMobius a ζ` lies on `sphere 0 1` and
differs from both `a` and `-ζ`. -/
theorem exists_nondegenerate_quatUnitBallMobius_fin_two :
    ∃ a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ[ℝ]) 1,
      ∃ ζ ∈ Metric.sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ[ℝ]) 1,
        (quatInner a ζ).imI ≠ 0 ∧
        quatUnitBallMobius a ζ ∈ Metric.sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ[ℝ]) 1 ∧
        quatUnitBallMobius a ζ ≠ a ∧ quatUnitBallMobius a ζ ≠ -ζ := by
  let a : PiLp 2 fun _ : Fin 2 ↦ ℍ[ℝ] := WithLp.toLp 2 ![((1 / 2 : ℝ) : ℍ[ℝ]), 0]
  let ζ : PiLp 2 fun _ : Fin 2 ↦ ℍ[ℝ] := WithLp.toLp 2 ![⟨0, 1, 0, 0⟩, 0]
  have hnorm : ‖a‖ = 1 / 2 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [a]
  have ha : a ∈ Metric.ball (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ[ℝ]) 1 := by
    rw [mem_ball_zero_iff, hnorm]; norm_num
  have hζ_norm : ‖ζ‖ = 1 := by
    have hqi : ‖(⟨0, 1, 0, 0⟩ : ℍ[ℝ])‖ = 1 := by
      have hsq : ‖(⟨0, 1, 0, 0⟩ : ℍ[ℝ])‖ * ‖(⟨0, 1, 0, 0⟩ : ℍ[ℝ])‖ = 1 := by
        rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; norm_num
      nlinarith [norm_nonneg (⟨0, 1, 0, 0⟩ : ℍ[ℝ])]
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [ζ, hqi]
  have hζ : ζ ∈ Metric.sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ[ℝ]) 1 := by
    rw [mem_sphere_zero_iff_norm]; exact hζ_norm
  have hinner : quatInner a ζ = ⟨0, 1 / 2, 0, 0⟩ := by
    rw [quatInner_def, Fin.sum_univ_two]; dsimp only [a, ζ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_zero, zero_mul, add_zero,
      Quaternion.star_coe, Quaternion.coe_mul_eq_smul]
    ext <;> simp
  have him : (quatInner a ζ).imI ≠ 0 := by rw [hinner]; norm_num
  have hmob_mem := mapsTo_sphere_quatUnitBallMobius ha hζ
  have hne_a : quatUnitBallMobius a ζ ≠ a := by
    intro h; have h1 : ‖quatUnitBallMobius a ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hmob_mem
    rw [h, hnorm] at h1; norm_num at h1
  have hne_neg : quatUnitBallMobius a ζ ≠ -ζ := by
    intro h
    have h0 := congrArg (fun v : PiLp 2 (fun _ : Fin 2 ↦ ℍ[ℝ]) ↦ quatInner a v) h
    have hinner_mob : quatInner a (quatUnitBallMobius a ζ) =
        (((1 / 4 : ℝ) : ℍ[ℝ]) - ⟨0, 1 / 2, 0, 0⟩) * (1 - ⟨0, 1 / 2, 0, 0⟩)⁻¹ := by
      rw [quatUnitBallMobius_def, quatInner_op_smul_right, quatInner_sub_right, quatInner_self,
        quatInner_quatMobiusMatrix_mulVec, hnorm, hinner]; norm_num
    rw [hinner_mob, quatInner_neg_right, hinner] at h0
    have hd : (1 : ℍ[ℝ]) - ⟨0, 1 / 2, 0, 0⟩ ≠ 0 := by
      intro hzero; have hre := congrArg QuaternionAlgebra.re hzero; norm_num at hre
    have hmul := congrArg (· * (1 - (⟨0, 1 / 2, 0, 0⟩ : ℍ[ℝ]))) h0
    rw [inv_mul_cancel_right₀ hd] at hmul
    have hre := congrArg QuaternionAlgebra.re hmul
    simp only [Quaternion.re_sub, Quaternion.re_coe, Quaternion.re_neg, Quaternion.re_mul,
      Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
      Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.imI_neg,
      Quaternion.imJ_neg, Quaternion.imK_neg] at hre
    norm_num at hre
  exact ⟨a, ha, ζ, hζ, him, hmob_mem, hne_a, hne_neg⟩

end QuatMobius

end PaperLib.Quaternion
