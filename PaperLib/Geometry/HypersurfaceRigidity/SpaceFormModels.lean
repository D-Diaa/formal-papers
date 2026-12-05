module

public import PaperLib.Geometry.SpaceForm.ModelMetric
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Space-Form Models `ℝⁿ`, `ℍⁿ`, and `𝕊ⁿ₊`, Isometric Bridges, and Geodesic Balls

Unified Layer 3 differential-geometric infrastructure (`namespace HypersurfaceRigidity`) for the
three simply connected constant-curvature model space forms `SpaceForm k n` (`ℝⁿ`, `ℍⁿ`, `𝕊ⁿ₊`):
geodesic distances and parallel transport, isometric bridges to `SpaceForm.HyperbolicSpace n (-1)`
and `SpaceForm.SphereSpace n 1` transferring the triangle inequality, geodesic balls and spheres,
closed-ball compactness, tangent spaces, projections, exponential map, sphere outward normals, and
intrinsic/tangential gradients.

## Main declarations

* `HypersurfaceRigidity.minkowskiInner`, `HypersurfaceRigidity.HyperbolicSpace`,
  `HypersurfaceRigidity.hypOrigin`, `HypersurfaceRigidity.hypDist`,
  `HypersurfaceRigidity.hyperbolicToModelMetric`, `HypersurfaceRigidity.hypDist_triangle`,
  `HypersurfaceRigidity.hypParallelTransport`, `HypersurfaceRigidity.OpenHemisphere`,
  `HypersurfaceRigidity.hemisphereNorthPole`, `HypersurfaceRigidity.hemisphereDist`,
  `HypersurfaceRigidity.openHemisphereToSphereSpace`,
  `HypersurfaceRigidity.hemisphereDist_triangle`,
  `HypersurfaceRigidity.hemisphereParallelTransport`.
* `HypersurfaceRigidity.SpaceFormKind`, `HypersurfaceRigidity.SpaceForm`,
  `HypersurfaceRigidity.SpaceFormAmbient`, `HypersurfaceRigidity.spaceFormDist`,
  `HypersurfaceRigidity.spaceFormDist_triangle`, `HypersurfaceRigidity.spaceFormBall`,
  `HypersurfaceRigidity.spaceFormClosedBall`, `HypersurfaceRigidity.spaceFormSphere`,
  `HypersurfaceRigidity.isCompact_spaceFormClosedBall_euclidean`,
  `HypersurfaceRigidity.isCompact_spaceFormClosedBall_hyperbolic`,
  `HypersurfaceRigidity.isCompact_spaceFormClosedBall_openHemisphere`.
* `HypersurfaceRigidity.spaceFormParallelTransport`, `HypersurfaceRigidity.spaceFormVal`,
  `HypersurfaceRigidity.spaceFormInner`, `HypersurfaceRigidity.spaceFormTangentNorm`,
  `HypersurfaceRigidity.IsSpaceFormTangent`, `HypersurfaceRigidity.spaceFormTangentProj`,
  `HypersurfaceRigidity.spaceFormExp`, `HypersurfaceRigidity.spaceFormSphereOutwardNormal`,
  `HypersurfaceRigidity.minkowskiGrad`, `HypersurfaceRigidity.spaceFormGrad`,
  `HypersurfaceRigidity.spaceFormSphereTangentialGrad`.
-/

@[expose] public section
open PaperLib.Geometry.Hyperbolic
namespace HypersurfaceRigidity
open Metric Set
open scoped Topology
local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Hyperbolic Space `ℍⁿ` (Minkowski Hyperboloid Model) and Isometric Model Bridge -/

/-- The Minkowski bilinear form `⟨x, y⟩_M = -x₀ y₀ + ∑_{i=1}^n x_i y_i` on `ℝ^{n+1}`. -/
def minkowskiInner {n : ℕ} (x y : Euc[n + 1]) : ℝ :=
  -(x 0 * y 0) + ∑ i : Fin n, x i.succ * y i.succ

section Minkowski
variable {n : ℕ} (x y z : Euc[n + 1])
theorem minkowskiInner_def :
    minkowskiInner x y = -(x 0 * y 0) + ∑ i : Fin n, x i.succ * y i.succ := rfl

/-- Symmetry of the Minkowski bilinear form. -/
theorem minkowskiInner_comm : minkowskiInner x y = minkowskiInner y x := by
  simp only [minkowskiInner_def, mul_comm]

@[simp, grind =] theorem minkowskiInner_zero_left : minkowskiInner (0 : Euc[n + 1]) y = 0 := by
  simp [minkowskiInner_def]

@[simp, grind =] theorem minkowskiInner_zero_right : minkowskiInner x (0 : Euc[n + 1]) = 0 := by
  simp [minkowskiInner_def]

/-- Left additivity of the Minkowski bilinear form. -/
theorem minkowskiInner_add_left :
    minkowskiInner (x + y) z = minkowskiInner x z + minkowskiInner y z := by
  simp only [minkowskiInner_def, PiLp.add_apply, add_mul, Finset.sum_add_distrib]; ring

/-- Right additivity of the Minkowski bilinear form. -/
theorem minkowskiInner_add_right :
    minkowskiInner x (y + z) = minkowskiInner x y + minkowskiInner x z := by
  rw [minkowskiInner_comm, minkowskiInner_add_left, minkowskiInner_comm y, minkowskiInner_comm z]

/-- Left homogeneity of the Minkowski bilinear form. -/
theorem minkowskiInner_smul_left (c : ℝ) : minkowskiInner (c • x) y = c * minkowskiInner x y := by
  simp only [minkowskiInner_def, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

/-- Right homogeneity of the Minkowski bilinear form. -/
theorem minkowskiInner_smul_right (c : ℝ) : minkowskiInner x (c • y) = c * minkowskiInner x y := by
  rw [minkowskiInner_comm, minkowskiInner_smul_left, minkowskiInner_comm]

/-- Left-subtraction distributivity of the Minkowski bilinear form. -/
theorem minkowskiInner_sub_left :
    minkowskiInner (x - y) z = minkowskiInner x z - minkowskiInner y z := by
  simp only [minkowskiInner_def, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring

/-- Right-subtraction distributivity of the Minkowski bilinear form. -/
theorem minkowskiInner_sub_right :
    minkowskiInner x (y - z) = minkowskiInner x y - minkowskiInner x z := by
  rw [minkowskiInner_comm, minkowskiInner_sub_left, minkowskiInner_comm y, minkowskiInner_comm z]
end Minkowski

/-- Hyperbolic `n`-space `ℍⁿ` modeled as `{x ∈ ℝ^{n+1} : x₀ > 0 ∧ ⟨x, x⟩_M = -1}`. -/
def HyperbolicSpace (n : ℕ) : Type := {x : Euc[n + 1] // 0 < x 0 ∧ minkowskiInner x x = -1}

/-- Subspace topology on `HyperbolicSpace n` inherited from `ℝ^{n+1}`. -/
noncomputable instance instTopologicalSpaceHyperbolicSpace (n : ℕ) :
    TopologicalSpace (HyperbolicSpace n) :=
  inferInstanceAs (TopologicalSpace {x : Euc[n + 1] // 0 < x 0 ∧ minkowskiInner x x = -1})

/-- Ambient Euclidean bornology on `HyperbolicSpace n`. -/
noncomputable instance instBornologyHyperbolicSpace (n : ℕ) : Bornology (HyperbolicSpace n) :=
  inferInstanceAs (Bornology {x : Euc[n + 1] // 0 < x 0 ∧ minkowskiInner x x = -1})

/-- The canonical basepoint `(1, 0, …, 0) ∈ ℍⁿ`. -/
noncomputable def hypOrigin (n : ℕ) : HyperbolicSpace n :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by
    refine ⟨by simp, ?_⟩; simp [minkowskiInner_def, Fin.succ_ne_zero]⟩

@[simp, grind =] theorem coe_hypOrigin (n : ℕ) :
    (hypOrigin n).1 = EuclideanSpace.single 0 (1 : ℝ) := rfl

/-- Hyperbolic space `ℍ^{n+1}` is nontrivial. -/
theorem nontrivial_hyperbolicSpace (n : ℕ) : Nontrivial (HyperbolicSpace (n + 1)) := by
  let qVec : Euc[n + 2] :=
    Real.sqrt 2 • EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ)
  have hq : 0 < qVec 0 ∧ minkowskiInner qVec qVec = -1 := by
    refine ⟨by simp [qVec], ?_⟩; rw [minkowskiInner_def]
    have hsum : ∑ i : Fin (n + 1), qVec i.succ * qVec i.succ = 1 := by
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp [qVec]
      · intro b _ hb; simp [qVec, Fin.succ_ne_zero,
          show b.succ ≠ (1 : Fin (n + 2)) from fun h ↦ hb (Fin.succ_injective _ h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [show qVec 0 = Real.sqrt 2 by simp [qVec], hsum, ← sq,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  refine ⟨⟨hypOrigin (n + 1), ⟨qVec, hq⟩, fun h ↦ ?_⟩⟩
  have h0 : (1 : ℝ) = Real.sqrt 2 := by
    simpa [coe_hypOrigin, qVec] using
      congrFun (congrArg (fun p : HyperbolicSpace (n + 1) ↦ WithLp.ofLp p.1) h) 0
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

section Hyperbolic
variable {n : ℕ} (p q : HyperbolicSpace n)
private lemma minkowskiInner_hyperbolic_decomp :
    let px : Euc[n] := WithLp.toLp 2 (fun i : Fin n ↦ p.1 i.succ)
    let qx : Euc[n] := WithLp.toLp 2 (fun i : Fin n ↦ q.1 i.succ)
    (p.1 0) ^ 2 = 1 + ‖px‖ ^ 2 ∧ (q.1 0) ^ 2 = 1 + ‖qx‖ ^ 2 ∧
      minkowskiInner p.1 q.1 = -(p.1 0 * q.1 0) + inner ℝ px qx := by
  intro px qx
  have hnorm_eq : ∀ r : HyperbolicSpace n,
      (r.1 0) ^ 2 = 1 + ‖(WithLp.toLp 2 (fun i : Fin n ↦ r.1 i.succ) : Euc[n])‖ ^ 2 := fun r ↦ by
    have h := r.2.2; rw [minkowskiInner_def] at h
    have hn : ‖(WithLp.toLp 2 (fun i : Fin n ↦ r.1 i.succ) : Euc[n])‖ ^ 2 =
        ∑ i : Fin n, r.1 i.succ * r.1 i.succ := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
    linarith
  have hinner : inner ℝ px qx = ∑ i : Fin n, p.1 i.succ * q.1 i.succ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [px, qx, mul_comm]
  exact ⟨hnorm_eq p, hnorm_eq q, by rw [minkowskiInner_def, hinner]⟩

/-- Reverse Cauchy–Schwarz inequality on `ℍⁿ`: `⟨p, q⟩_M ≤ -1`. -/
theorem minkowskiInner_le_neg_one : minkowskiInner p.1 q.1 ≤ -1 := by
  set px : Euc[n] := WithLp.toLp 2 (fun i : Fin n ↦ p.1 i.succ)
  set qx : Euc[n] := WithLp.toLp 2 (fun i : Fin n ↦ q.1 i.succ)
  rcases minkowskiInner_hyperbolic_decomp p q with ⟨hp, hq, hM⟩
  have hprod_sq : (1 + ‖px‖ * ‖qx‖) ^ 2 ≤ (p.1 0 * q.1 0) ^ 2 := by
    have h1 : (p.1 0 * q.1 0) ^ 2 = (1 + ‖px‖ ^ 2) * (1 + ‖qx‖ ^ 2) := by rw [mul_pow, hp, hq]
    nlinarith [sq_nonneg (‖px‖ - ‖qx‖)]
  nlinarith [mul_nonneg p.2.1.le q.2.1.le, (by positivity : 0 ≤ 1 + ‖px‖ * ‖qx‖),
    real_inner_le_norm px qx]

/-- Equality holds in `⟨p, q⟩_M ≤ -1` if and only if `p = q`. -/
theorem minkowskiInner_eq_neg_one_iff : minkowskiInner p.1 q.1 = -1 ↔ p = q := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ p.2.2⟩
  set px : Euc[n] := WithLp.toLp 2 (fun i : Fin n ↦ p.1 i.succ)
  set qx : Euc[n] := WithLp.toLp 2 (fun i : Fin n ↦ q.1 i.succ)
  rcases minkowskiInner_hyperbolic_decomp p q with ⟨hp, hq, hM⟩
  have hcs := real_inner_le_norm px qx
  have hprod_sq : (p.1 0 * q.1 0) ^ 2 - (1 + ‖px‖ * ‖qx‖) ^ 2 = (‖px‖ - ‖qx‖) ^ 2 := by
    rw [mul_pow, hp, hq]; ring
  have hprod : 1 + ‖px‖ * ‖qx‖ ≤ p.1 0 * q.1 0 := by
    nlinarith [sq_nonneg (‖px‖ - ‖qx‖), mul_nonneg p.2.1.le q.2.1.le,
      (by positivity : 0 ≤ 1 + ‖px‖ * ‖qx‖)]
  have heq_inner : inner ℝ px qx = ‖px‖ * ‖qx‖ := by linarith
  have hnorm_eq : ‖px‖ = ‖qx‖ := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [mul_nonneg p.2.1.le q.2.1.le, (by positivity : 0 ≤ 1 + ‖px‖ * ‖qx‖)] :
      (‖px‖ - ‖qx‖) ^ 2 = 0))
  have h0_eq : p.1 0 = q.1 0 := by nlinarith [hp, hq, hnorm_eq, p.2.1, q.2.1]
  have hpx_eq : px = qx := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by rw [norm_sub_sq_real, heq_inner, hnorm_eq]; ring)))
  apply Subtype.ext; ext i
  exact Fin.cases h0_eq (fun j ↦ congrFun (congrArg WithLp.ofLp hpx_eq) j) i

/-- Geodesic distance on `ℍⁿ`: `d_ℍ(p, q) = arcosh(-⟨p, q⟩_M)`. -/
noncomputable def hypDist : ℝ := Real.arcosh (-minkowskiInner p.1 q.1)

theorem hypDist_def : hypDist p q = Real.arcosh (-minkowskiInner p.1 q.1) := rfl

/-- Hyperbolic geodesic distance is nonnegative. -/
theorem hypDist_nonneg : 0 ≤ hypDist p q :=
  Real.arcosh_nonneg (by linarith [minkowskiInner_le_neg_one p q])

@[simp, grind =] theorem hypDist_self : hypDist p p = 0 := by simp [hypDist_def, p.2.2]

/-- Symmetry of hyperbolic geodesic distance. -/
theorem hypDist_comm : hypDist p q = hypDist q p := by simp only [hypDist_def, minkowskiInner_comm]

/-- Hyperbolic geodesic distance vanishes if and only if the points coincide. -/
theorem hypDist_eq_zero_iff : hypDist p q = 0 ↔ p = q := by
  rw [hypDist_def, Real.arcosh_eq_zero_iff (by linarith [minkowskiInner_le_neg_one p q]),
    neg_eq_iff_eq_neg, minkowskiInner_eq_neg_one_iff]
end Hyperbolic

/-- Explicit isometric equivalence `ℍⁿ ≃ SpaceForm.HyperbolicSpace n (-1)`. -/
noncomputable def hyperbolicToModelMetric (n : ℕ) :
    HyperbolicSpace n ≃ _root_.SpaceForm.HyperbolicSpace n (-1) where
  toFun p := ⟨HyperboloidSpace.ofHyperboloid
    ⟨(p.1 0, WithLp.toLp 2 (fun i : Fin n ↦ p.1 i.succ)), by
      rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def]
      have h := p.2.2; rw [minkowskiInner_def] at h
      have hn : ‖(WithLp.toLp 2 (fun i : Fin n ↦ p.1 i.succ) : Euc[n])‖ ^ 2 =
          ∑ i : Fin n, p.1 i.succ * p.1 i.succ := by
        rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
      exact ⟨p.2.1, by linarith⟩⟩⟩
  invFun q := ⟨WithLp.toLp 2 (Fin.cases (q.toHyperboloid : ℝ × Euc[n]).1
      (fun i : Fin n ↦ (q.toHyperboloid : ℝ × Euc[n]).2 i)), by
    set u := q.toHyperboloid
    have hsum : ∑ i : Fin n, (u : ℝ × Euc[n]).2 i * (u : ℝ × Euc[n]).2 i =
        ‖(u : ℝ × Euc[n]).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
    refine ⟨by simpa using TauCeti.Hyperboloid.time_pos u, ?_⟩; rw [minkowskiInner_def]
    change -((u : ℝ × Euc[n]).1 * (u : ℝ × Euc[n]).1) +
      ∑ i : Fin n, (u : ℝ × Euc[n]).2 i * (u : ℝ × Euc[n]).2 i = -1
    rw [hsum]; linarith [TauCeti.Hyperboloid.time_sq u]⟩
  left_inv p := by
    apply Subtype.ext; ext j
    refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp [_root_.SpaceForm.HyperbolicSpace.toHyperboloid_def]
  right_inv q := by
    apply _root_.SpaceForm.HyperbolicSpace.ext; apply
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
    ext <;> simp [_root_.SpaceForm.HyperbolicSpace.toHyperboloid_def]

@[simp, grind =] theorem coe_toHyperboloid_hyperbolicToModelMetric {n : ℕ}
    (p : HyperbolicSpace n) : ((hyperbolicToModelMetric n p).toHyperboloid : ℝ × Euc[n]) =
      (p.1 0, WithLp.toLp 2 (fun i : Fin n ↦ p.1 i.succ)) := by
  rw [_root_.SpaceForm.HyperbolicSpace.toHyperboloid_def]; rfl

/-- `hyperbolicToModelMetric n` preserves geodesic distance identically. -/
@[simp, grind =] theorem dist_hyperbolicToModelMetric {n : ℕ} (p q : HyperbolicSpace n) :
    dist (hyperbolicToModelMetric n p) (hyperbolicToModelMetric n q) = hypDist p q := by
  have hcosh := _root_.SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist (by norm_num : (-1 : ℝ) < 0)
    (hyperbolicToModelMetric n p) (hyperbolicToModelMetric n q)
  rw [show (-(-1 : ℝ)) = 1 by ring, Real.sqrt_one, one_mul,
    coe_toHyperboloid_hyperbolicToModelMetric, coe_toHyperboloid_hyperbolicToModelMetric,
    TauCeti.lorentzForm_apply] at hcosh
  have heq : Real.cosh (dist (hyperbolicToModelMetric n p) (hyperbolicToModelMetric n q)) =
      -minkowskiInner p.1 q.1 := by linarith [(minkowskiInner_hyperbolic_decomp p q).2.2]
  rw [hypDist_def, ← heq, Real.arcosh_cosh dist_nonneg]

/-- Triangle inequality for the geodesic distance `hypDist` on `ℍⁿ`. -/
theorem hypDist_triangle {n : ℕ} (p q r : HyperbolicSpace n) :
    hypDist p r ≤ hypDist p q + hypDist q r := by
  rw [← dist_hyperbolicToModelMetric, ← dist_hyperbolicToModelMetric,
    ← dist_hyperbolicToModelMetric]
  exact dist_triangle _ _ _

section HyperbolicParallelTransport
variable {n : ℕ} (p q : HyperbolicSpace n)
/-- Parallel transport along the unique geodesic in `ℍⁿ` from `p` to `q`. -/
noncomputable def hypParallelTransport (v : Euc[n + 1]) : Euc[n + 1] :=
  v + (minkowskiInner v q.1 / (1 - minkowskiInner p.1 q.1)) • (p.1 + q.1)

theorem hypParallelTransport_def (v : Euc[n + 1]) : hypParallelTransport p q v =
    v + (minkowskiInner v q.1 / (1 - minkowskiInner p.1 q.1)) • (p.1 + q.1) := rfl

/-- Parallel transport from `p` to `p` acts as the identity on `T_p ℍⁿ`. -/
theorem hypParallelTransport_self {v : Euc[n + 1]} (hv : minkowskiInner v p.1 = 0) :
    hypParallelTransport p p v = v := by simp [hypParallelTransport_def, hv]

/-- Parallel transport maps every ambient vector into `T_q ℍⁿ`. -/
theorem minkowskiInner_hypParallelTransport_target_eq_zero (v : Euc[n + 1]) :
    minkowskiInner (hypParallelTransport p q v) q.1 = 0 := by
  have hden : 1 - minkowskiInner p.1 q.1 ≠ 0 := by linarith [minkowskiInner_le_neg_one p q]
  rw [hypParallelTransport_def, minkowskiInner_add_left, minkowskiInner_smul_left,
    minkowskiInner_add_left, q.2.2]
  field_simp [hden]; ring

/-- Parallel transport along the unique geodesic in `ℍⁿ` preserves the Minkowski inner product. -/
theorem minkowskiInner_hypParallelTransport {u v : Euc[n + 1]}
    (hu : minkowskiInner u p.1 = 0) (hv : minkowskiInner v p.1 = 0) :
    minkowskiInner (hypParallelTransport p q u) (hypParallelTransport p q v) =
      minkowskiInner u v := by
  have hden : 1 - minkowskiInner p.1 q.1 ≠ 0 := by linarith [minkowskiInner_le_neg_one p q]
  have hpq : minkowskiInner (p.1 + q.1) (p.1 + q.1) = 2 * (minkowskiInner p.1 q.1 - 1) := by
    rw [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right,
      p.2.2, q.2.2, minkowskiInner_comm q.1 p.1]; ring
  have hupq : minkowskiInner u (p.1 + q.1) = minkowskiInner u q.1 := by
    rw [minkowskiInner_add_right, hu, zero_add]
  have hvpq : minkowskiInner (p.1 + q.1) v = minkowskiInner v q.1 := by
    rw [minkowskiInner_comm, minkowskiInner_add_right, hv, zero_add]
  rw [hypParallelTransport_def, hypParallelTransport_def, minkowskiInner_add_left,
    minkowskiInner_add_right, minkowskiInner_add_right, minkowskiInner_smul_right,
    minkowskiInner_smul_left, minkowskiInner_smul_left, minkowskiInner_smul_right, hupq, hvpq, hpq]
  field_simp [hden]; ring

private lemma minkowskiInner_hyperbolic_tangent_aux {v : Euc[n + 1]}
    (hv : minkowskiInner p.1 v = 0) :
    let vx : Euc[n] := WithLp.toLp 2 (fun i : Fin n ↦ v i.succ)
    ‖vx‖ ^ 2 ≤ (p.1 0) ^ 2 * minkowskiInner v v ∧
      (v 0) ^ 2 ≤ ((p.1 0) ^ 2 - 1) * minkowskiInner v v := by
  set px : Euc[n] := WithLp.toLp 2 (fun i : Fin n ↦ p.1 i.succ)
  set vx : Euc[n] := WithLp.toLp 2 (fun i : Fin n ↦ v i.succ)
  have hp : (p.1 0) ^ 2 = 1 + ‖px‖ ^ 2 := (minkowskiInner_hyperbolic_decomp p p).1
  have hv_norm : ‖vx‖ ^ 2 = ∑ i : Fin n, v i.succ * v i.succ := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [vx, sq]
  have hvM : minkowskiInner v v = -(v 0) ^ 2 + ‖vx‖ ^ 2 := by rw [minkowskiInner_def, hv_norm, sq]
  have hpv : inner ℝ px vx = p.1 0 * v 0 := by
    have h : inner ℝ px vx = ∑ i : Fin n, p.1 i.succ * v i.succ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [px, vx, mul_comm]
    rw [minkowskiInner_def] at hv; linarith
  have hcs : (p.1 0 * v 0) ^ 2 ≤ ‖px‖ ^ 2 * ‖vx‖ ^ 2 := by
    rw [← hpv, ← mul_pow]
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm px vx) 2
  constructor <;> nlinarith [hp, hvM, hcs]

/-- The Minkowski quadratic form is nonnegative on every tangent space `T_p ℍⁿ`. -/
theorem minkowskiInner_self_nonneg_of_tangent {v : Euc[n + 1]} (hv : minkowskiInner p.1 v = 0) :
    0 ≤ minkowskiInner v v := by
  nlinarith [(minkowskiInner_hyperbolic_tangent_aux p hv).1, sq_pos_of_pos p.2.1,
    sq_nonneg ‖(WithLp.toLp 2 (fun i : Fin n ↦ v i.succ) : Euc[n])‖]

/-- A tangent vector `v ∈ T_p ℍⁿ` is null for the Minkowski form if and only if `v = 0`. -/
theorem minkowskiInner_self_eq_zero_iff_of_tangent {v : Euc[n + 1]}
    (hv : minkowskiInner p.1 v = 0) : minkowskiInner v v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ minkowskiInner_zero_left 0⟩
  set vx : Euc[n] := WithLp.toLp 2 (fun i : Fin n ↦ v i.succ)
  rcases minkowskiInner_hyperbolic_tangent_aux p hv with ⟨h1, h2⟩
  have hvx : vx = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [norm_nonneg vx]))
  have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0)])
  ext i; exact Fin.cases hv0 (fun j ↦ congrFun (congrArg WithLp.ofLp hvx) j) i
end HyperbolicParallelTransport

/-! ### 2. Open Hemisphere `𝕊ⁿ₊` and Isometric Sphere Bridge -/

/-- The open northern hemisphere `𝕊ⁿ₊ = {x ∈ ℝ^{n+1} : ‖x‖ = 1 ∧ x₀ > 0}`. -/
def OpenHemisphere (n : ℕ) : Type := {x : Euc[n + 1] // ‖x‖ = 1 ∧ 0 < x 0}

/-- Subspace topology on `OpenHemisphere n` inherited from `ℝ^{n+1}`. -/
noncomputable instance instTopologicalSpaceOpenHemisphere (n : ℕ) :
    TopologicalSpace (OpenHemisphere n) :=
  inferInstanceAs (TopologicalSpace {x : Euc[n + 1] // ‖x‖ = 1 ∧ 0 < x 0})

/-- Ambient Euclidean bornology on `OpenHemisphere n`. -/
noncomputable instance instBornologyOpenHemisphere (n : ℕ) : Bornology (OpenHemisphere n) :=
  inferInstanceAs (Bornology {x : Euc[n + 1] // ‖x‖ = 1 ∧ 0 < x 0})

/-- The north pole `(1, 0, …, 0) ∈ 𝕊ⁿ₊`. -/
noncomputable def hemisphereNorthPole (n : ℕ) : OpenHemisphere n :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩

@[simp, grind =] theorem coe_hemisphereNorthPole (n : ℕ) :
    (hemisphereNorthPole n).1 = EuclideanSpace.single 0 (1 : ℝ) := rfl

/-- The open hemisphere `𝕊^{n+1}_+` is nontrivial. -/
theorem nontrivial_openHemisphere (n : ℕ) : Nontrivial (OpenHemisphere (n + 1)) := by
  let qVec : Euc[n + 2] := (3 / 5 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
    (4 / 5 : ℝ) • EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ)
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 2))
  have hne : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
  have hq : ‖qVec‖ = 1 ∧ 0 < qVec 0 := by
    have hsq : ‖qVec‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        horth.2 hne, horth.1 0, horth.1 1, Real.norm_eq_abs, Real.norm_eq_abs]; norm_num
    exact ⟨by nlinarith [norm_nonneg qVec], by simp [qVec]⟩
  refine ⟨⟨hemisphereNorthPole (n + 1), ⟨qVec, hq⟩, fun h ↦ ?_⟩⟩
  have h0 : (1 : ℝ) = 3 / 5 := by
    simpa [coe_hemisphereNorthPole, qVec] using
      congrFun (congrArg (fun p : OpenHemisphere (n + 1) ↦ WithLp.ofLp p.1) h) 0
  norm_num at h0

section Hemisphere
variable {n : ℕ} (p q : OpenHemisphere n)
/-- Any two points in the open hemisphere have inner product strictly greater than `-1`. -/
theorem neg_one_lt_inner_openHemisphere : -1 < inner ℝ p.1 q.1 := by
  have hle : -1 ≤ inner ℝ p.1 q.1 := by
    have h := neg_le_of_abs_le (abs_real_inner_le_norm p.1 q.1); rwa [p.2.1, q.2.1, mul_one] at h
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hnorm : ‖p.1 + q.1‖ ^ 2 = 0 := by rw [norm_add_sq_real, p.2.1, q.2.1, ← heq]; ring
  have h0 : p.1 0 + q.1 0 = 0 := by
    simpa using congrFun (congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))) 0
  linarith [p.2.2, q.2.2]

/-- Any two points in the open hemisphere have inner product at most `1`. -/
theorem inner_openHemisphere_le_one : inner ℝ p.1 q.1 ≤ 1 := by
  have h := real_inner_le_norm p.1 q.1; rwa [p.2.1, q.2.1, mul_one] at h

/-- Two points in the open hemisphere have inner product `1` if and only if they coincide. -/
theorem inner_openHemisphere_eq_one_iff : inner ℝ p.1 q.1 = 1 ↔ p = q := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h, real_inner_self_eq_norm_sq, q.2.1, one_pow]⟩
  have hnorm : ‖p.1 - q.1‖ ^ 2 = 0 := by rw [norm_sub_sq_real, p.2.1, q.2.1, heq]; ring
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)))

/-- Geodesic distance on the open hemisphere: `d_𝕊(p, q) = arccos⟨p, q⟩`. -/
noncomputable def hemisphereDist : ℝ := Real.arccos (inner ℝ p.1 q.1)

theorem hemisphereDist_def : hemisphereDist p q = Real.arccos (inner ℝ p.1 q.1) := rfl

/-- Spherical geodesic distance on `𝕊ⁿ₊` is nonnegative. -/
theorem hemisphereDist_nonneg : 0 ≤ hemisphereDist p q := Real.arccos_nonneg _

@[simp, grind =] theorem hemisphereDist_self : hemisphereDist p p = 0 := by
  rw [hemisphereDist_def, real_inner_self_eq_norm_sq, p.2.1, one_pow, Real.arccos_one]

/-- Symmetry of geodesic distance on `𝕊ⁿ₊`. -/
theorem hemisphereDist_comm : hemisphereDist p q = hemisphereDist q p := by
  simp only [hemisphereDist_def, real_inner_comm]

/-- Geodesic distance on `𝕊ⁿ₊` vanishes if and only if the points coincide. -/
theorem hemisphereDist_eq_zero_iff : hemisphereDist p q = 0 ↔ p = q := by
  rw [hemisphereDist_def, Real.arccos_eq_zero, ← inner_openHemisphere_eq_one_iff]
  exact ⟨fun h ↦ le_antisymm (inner_openHemisphere_le_one p q) h, fun h ↦ h.ge⟩

/-- Geodesic distance on the open hemisphere is strictly less than `π`. -/
theorem hemisphereDist_lt_pi : hemisphereDist p q < Real.pi :=
  Real.arccos_lt_pi.mpr (neg_one_lt_inner_openHemisphere p q)
end Hemisphere

/-- Explicit isometric inclusion `𝕊ⁿ₊ → SpaceForm.SphereSpace n 1` into the unit sphere. -/
def openHemisphereToSphereSpace (n : ℕ) (p : OpenHemisphere n) :
    _root_.SpaceForm.SphereSpace n 1 := ⟨⟨p.1, by simp [p.2.1]⟩⟩

theorem openHemisphereToSphereSpace_def {n : ℕ} (p : OpenHemisphere n) :
    openHemisphereToSphereSpace n p = ⟨⟨p.1, by simp [p.2.1]⟩⟩ := rfl

@[simp, grind =] theorem coe_val_openHemisphereToSphereSpace {n : ℕ} (p : OpenHemisphere n) :
    ((openHemisphereToSphereSpace n p).val : Euc[n + 1]) = p.1 := rfl

/-- `openHemisphereToSphereSpace n` preserves geodesic distance identically. -/
@[simp, grind =] theorem dist_openHemisphereToSphereSpace {n : ℕ} (p q : OpenHemisphere n) :
    dist (openHemisphereToSphereSpace n p) (openHemisphereToSphereSpace n q) =
      hemisphereDist p q := by
  rw [_root_.SpaceForm.SphereSpace.dist_eq_of_pos zero_lt_one, Real.sqrt_one, div_one,
    coe_val_openHemisphereToSphereSpace, coe_val_openHemisphereToSphereSpace, hemisphereDist_def]

/-- Triangle inequality for the geodesic distance `hemisphereDist` on `𝕊ⁿ₊`. -/
theorem hemisphereDist_triangle {n : ℕ} (p q r : OpenHemisphere n) :
    hemisphereDist p r ≤ hemisphereDist p q + hemisphereDist q r := by
  rw [← dist_openHemisphereToSphereSpace, ← dist_openHemisphereToSphereSpace,
    ← dist_openHemisphereToSphereSpace]
  exact dist_triangle _ _ _

section HemisphereParallelTransport
variable {n : ℕ} (p q : OpenHemisphere n)
/-- Parallel transport along the unique minimizing geodesic in `𝕊ⁿ₊` from `p` to `q`. -/
noncomputable def hemisphereParallelTransport (v : Euc[n + 1]) : Euc[n + 1] :=
  v - (inner ℝ v q.1 / (1 + inner ℝ p.1 q.1)) • (p.1 + q.1)

theorem hemisphereParallelTransport_def (v : Euc[n + 1]) : hemisphereParallelTransport p q v =
    v - (inner ℝ v q.1 / (1 + inner ℝ p.1 q.1)) • (p.1 + q.1) := rfl

/-- Parallel transport from `p` to `p` acts as the identity on `T_p 𝕊ⁿ₊`. -/
theorem hemisphereParallelTransport_self {v : Euc[n + 1]} (hv : inner ℝ v p.1 = 0) :
    hemisphereParallelTransport p p v = v := by simp [hemisphereParallelTransport_def, hv]

/-- Parallel transport maps every ambient vector into `T_q 𝕊ⁿ₊`. -/
theorem inner_hemisphereParallelTransport_target_eq_zero (v : Euc[n + 1]) :
    inner ℝ (hemisphereParallelTransport p q v) q.1 = 0 := by
  have hden : 1 + inner ℝ p.1 q.1 ≠ 0 := by linarith [neg_one_lt_inner_openHemisphere p q]
  rw [hemisphereParallelTransport_def, inner_sub_left, real_inner_smul_left, inner_add_left,
    real_inner_self_eq_norm_sq, q.2.1, one_pow]
  field_simp [hden]; ring

/-- Parallel transport along the unique geodesic in `𝕊ⁿ₊` preserves the Euclidean inner product. -/
theorem inner_hemisphereParallelTransport {u v : Euc[n + 1]}
    (hu : inner ℝ u p.1 = 0) (hv : inner ℝ v p.1 = 0) :
    inner ℝ (hemisphereParallelTransport p q u) (hemisphereParallelTransport p q v) =
      inner ℝ u v := by
  have hden : 1 + inner ℝ p.1 q.1 ≠ 0 := by linarith [neg_one_lt_inner_openHemisphere p q]
  have hpq : inner ℝ (p.1 + q.1) (p.1 + q.1) = 2 * (1 + inner ℝ p.1 q.1) := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, p.2.1, q.2.1, real_inner_comm q.1 p.1]; ring
  have hupq : inner ℝ u (p.1 + q.1) = inner ℝ u q.1 := by rw [inner_add_right, hu, zero_add]
  have hvpq : inner ℝ (p.1 + q.1) v = inner ℝ v q.1 := by
    rw [real_inner_comm, inner_add_right, hv, zero_add]
  rw [hemisphereParallelTransport_def, hemisphereParallelTransport_def, inner_sub_left,
    inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, hupq, hvpq, hpq]
  field_simp [hden]; ring
end HemisphereParallelTransport

/-! ### 3. Unified Space-Form Dispatch, Topology, Metric Balls, and Closed-Ball Compactness -/

/-- Indicator for the three model space forms `𝕄ⁿ_+`: `ℝⁿ`, `ℍⁿ`, and `𝕊ⁿ₊`. -/
inductive SpaceFormKind : Type where
  | euclidean | hyperbolic | openHemisphere
  deriving DecidableEq

/-- The underlying point carrier of the `n`-dimensional space form of kind `k`. -/
def SpaceForm : SpaceFormKind → ℕ → Type
  | .euclidean, n => Euc[n]
  | .hyperbolic, n => HyperbolicSpace n
  | .openHemisphere, n => OpenHemisphere n

/-- The ambient Euclidean space carrying tangent vectors for the space form of kind `k`. -/
def SpaceFormAmbient : SpaceFormKind → ℕ → Type
  | .euclidean, n => Euc[n]
  | .hyperbolic, n => Euc[n + 1]
  | .openHemisphere, n => Euc[n + 1]

/-- Canonical topology on `SpaceForm k n`, induced from the ambient Euclidean topology. -/
noncomputable instance instTopologicalSpaceSpaceForm (k : SpaceFormKind) (n : ℕ) :
    TopologicalSpace (SpaceForm k n) := match k with
  | .euclidean => inferInstanceAs (TopologicalSpace Euc[n])
  | .hyperbolic => inferInstanceAs (TopologicalSpace (HyperbolicSpace n))
  | .openHemisphere => inferInstanceAs (TopologicalSpace (OpenHemisphere n))

/-- Canonical bornology on `SpaceForm k n`, induced from the ambient Euclidean norm. -/
noncomputable instance instBornologySpaceForm (k : SpaceFormKind) (n : ℕ) :
    Bornology (SpaceForm k n) := match k with
  | .euclidean => inferInstanceAs (Bornology Euc[n])
  | .hyperbolic => inferInstanceAs (Bornology (HyperbolicSpace n))
  | .openHemisphere => inferInstanceAs (Bornology (OpenHemisphere n))

/-- Geodesic distance on the unified space form `𝕄ⁿ_+`. -/
noncomputable def spaceFormDist : {k : SpaceFormKind} → {n : ℕ} →
    SpaceForm k n → SpaceForm k n → ℝ
  | .euclidean, n, p, q => @dist Euc[n] _ p q
  | .hyperbolic, _, p, q => hypDist p q
  | .openHemisphere, _, p, q => hemisphereDist p q

@[simp, grind =] theorem spaceFormDist_euclidean {n : ℕ} (p q : Euc[n]) :
    spaceFormDist (k := .euclidean) p q = dist p q := rfl

@[simp, grind =] theorem spaceFormDist_hyperbolic {n : ℕ} (p q : HyperbolicSpace n) :
    spaceFormDist (k := .hyperbolic) p q = hypDist p q := rfl

@[simp, grind =] theorem spaceFormDist_openHemisphere {n : ℕ} (p q : OpenHemisphere n) :
    spaceFormDist (k := .openHemisphere) p q = hemisphereDist p q := rfl

section UnifiedSpaceForm
variable {k : SpaceFormKind} {n : ℕ}
/-- Unified space-form geodesic distance is nonnegative. -/
theorem spaceFormDist_nonneg (p q : SpaceForm k n) : 0 ≤ spaceFormDist p q := by
  cases k <;> [exact @dist_nonneg Euc[n] _ p q; exact hypDist_nonneg p q;
    exact hemisphereDist_nonneg p q]

@[simp, grind =] theorem spaceFormDist_self (p : SpaceForm k n) : spaceFormDist p p = 0 := by
  cases k <;> [exact @dist_self Euc[n] _ p; exact hypDist_self p; exact hemisphereDist_self p]

/-- Symmetry of unified space-form geodesic distance. -/
theorem spaceFormDist_comm (p q : SpaceForm k n) : spaceFormDist p q = spaceFormDist q p := by
  cases k <;> [exact @dist_comm Euc[n] _ p q; exact hypDist_comm p q;
    exact hemisphereDist_comm p q]

/-- Unified space-form geodesic distance vanishes if and only if the points coincide. -/
theorem spaceFormDist_eq_zero_iff (p q : SpaceForm k n) : spaceFormDist p q = 0 ↔ p = q := by
  cases k <;> [exact @dist_eq_zero Euc[n] _ p q; exact hypDist_eq_zero_iff p q;
    exact hemisphereDist_eq_zero_iff p q]

/-- Triangle inequality for `spaceFormDist` across all three space forms. -/
theorem spaceFormDist_triangle (p q r : SpaceForm k n) :
    spaceFormDist p r ≤ spaceFormDist p q + spaceFormDist q r := by
  cases k <;> [exact @dist_triangle Euc[n] _ p q r; exact hypDist_triangle p q r;
    exact hemisphereDist_triangle p q r]

/-- Open geodesic ball `B_r^d(c)` in `𝕄ⁿ_+`. -/
def spaceFormBall (c : SpaceForm k n) (r : ℝ) : Set (SpaceForm k n) := {p | spaceFormDist p c < r}

theorem spaceFormBall_def (c : SpaceForm k n) (r : ℝ) :
    spaceFormBall c r = {p | spaceFormDist p c < r} := rfl

@[simp, grind =] theorem mem_spaceFormBall_iff {c p : SpaceForm k n} {r : ℝ} :
    p ∈ spaceFormBall c r ↔ spaceFormDist p c < r := Iff.rfl

/-- Closed geodesic ball `B̄_r^d(c)` in `𝕄ⁿ_+`. -/
def spaceFormClosedBall (c : SpaceForm k n) (r : ℝ) : Set (SpaceForm k n) :=
  {p | spaceFormDist p c ≤ r}

theorem spaceFormClosedBall_def (c : SpaceForm k n) (r : ℝ) :
    spaceFormClosedBall c r = {p | spaceFormDist p c ≤ r} := rfl

@[simp, grind =] theorem mem_spaceFormClosedBall_iff {c p : SpaceForm k n} {r : ℝ} :
    p ∈ spaceFormClosedBall c r ↔ spaceFormDist p c ≤ r := Iff.rfl

/-- Geodesic sphere `∂B_r^d(c)` in `𝕄ⁿ_+`. -/
def spaceFormSphere (c : SpaceForm k n) (r : ℝ) : Set (SpaceForm k n) :=
  {p | spaceFormDist p c = r}

theorem spaceFormSphere_def (c : SpaceForm k n) (r : ℝ) :
    spaceFormSphere c r = {p | spaceFormDist p c = r} := rfl

@[simp, grind =] theorem mem_spaceFormSphere_iff {c p : SpaceForm k n} {r : ℝ} :
    p ∈ spaceFormSphere c r ↔ spaceFormDist p c = r := Iff.rfl
end UnifiedSpaceForm

/-- Every closed geodesic ball in Euclidean space `ℝⁿ` is compact. -/
theorem isCompact_spaceFormClosedBall_euclidean {n : ℕ} (c : Euc[n]) (r : ℝ) :
    IsCompact (spaceFormClosedBall (k := .euclidean) c r) := isCompact_closedBall c r

private lemma continuous_minkowskiInner_self (n : ℕ) :
    Continuous (fun x : Euc[n + 1] ↦ minkowskiInner x x) := by
  simp only [minkowskiInner_def]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.mul
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).neg).add
    ((ContDiff.sum (n := (1 : ℕ)) fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i.succ).contDiff.mul
      (EuclideanSpace.proj (𝕜 := ℝ) i.succ).contDiff).continuous)

private lemma continuous_minkowskiInner_left {n : ℕ} (y : Euc[n + 1]) :
    Continuous (fun x : Euc[n + 1] ↦ minkowskiInner x y) := by
  simp only [minkowskiInner_def]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.mul continuous_const).neg).add
    ((ContDiff.sum (n := (1 : ℕ)) fun i _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i.succ).contDiff.mul contDiff_const).continuous)

/-- Every closed geodesic ball in hyperbolic space `ℍⁿ` is compact. -/
theorem isCompact_spaceFormClosedBall_hyperbolic {n : ℕ} (c : HyperbolicSpace n) (r : ℝ) :
    IsCompact (spaceFormClosedBall (k := .hyperbolic) c r) := by
  let S : Set (HyperbolicSpace n) := {p | hypDist p c ≤ r}; change IsCompact S
  rcases lt_or_ge r 0 with hr | hr
  · have hemp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      not_lt_of_ge (hypDist_nonneg p c) (lt_of_le_of_lt hp hr)
    exact hemp ▸ isCompact_empty
  · have hemb : Topology.IsEmbedding (Subtype.val : HyperbolicSpace n → Euc[n + 1]) :=
      Topology.IsEmbedding.subtypeVal
    refine hemb.isCompact_iff.mpr ?_
    set T : Set Euc[n + 1] :=
      {x | 0 ≤ x 0} ∩ {x | minkowskiInner x x = -1} ∩ {x | -minkowskiInner x c.1 ≤ Real.cosh r}
    have hT_eq : (Subtype.val : HyperbolicSpace n → _) '' S = T := by
      ext x; constructor
      · rintro ⟨(p : HyperbolicSpace n), hp, rfl⟩; have hp_le : hypDist p c ≤ r := hp
        rw [hypDist_def, ← Real.arcosh_cosh hr, Real.arcosh_le_arcosh
          (by linarith [minkowskiInner_le_neg_one p c]) (Real.cosh_pos r)] at hp_le
        exact ⟨⟨p.2.1.le, p.2.2⟩, hp_le⟩
      · rintro ⟨⟨(hx0 : 0 ≤ x 0), (hxM : minkowskiInner x x = -1)⟩,
          (hxc : -minkowskiInner x c.1 ≤ Real.cosh r)⟩
        have hx0_pos : 0 < x 0 := lt_of_le_of_ne hx0 fun h0 ↦ by
          rw [minkowskiInner_def, ← h0] at hxM; linarith [show 0 ≤ ∑ i : Fin n,
            x i.succ * x i.succ from Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _]
        let p : HyperbolicSpace n := ⟨x, hx0_pos, hxM⟩
        refine ⟨p, ?_, rfl⟩; change hypDist p c ≤ r; rw [hypDist_def, ← Real.arcosh_cosh hr,
          Real.arcosh_le_arcosh (by linarith [minkowskiInner_le_neg_one p c]) (Real.cosh_pos r)]
        exact hxc
    rw [hT_eq]
    have hclosed : IsClosed T :=
      ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
        (isClosed_eq (continuous_minkowskiInner_self n) continuous_const)).inter
        (isClosed_le (continuous_minkowskiInner_left c.1).neg continuous_const)
    set M : ℝ := Real.cosh (r + hypDist c (hypOrigin n))
    have hbdd : Bornology.IsBounded T := by
      refine isBounded_iff_forall_norm_le.mpr ⟨2 * M, fun x hx ↦ ?_⟩
      rw [← hT_eq] at hx; rcases hx with ⟨(p : HyperbolicSpace n), hp, rfl⟩
      have hp0_dist : hypDist p (hypOrigin n) = Real.arcosh (p.1 0) := by
        rw [hypDist_def, coe_hypOrigin, minkowskiInner_def]; simp [Fin.succ_ne_zero]
      have htri : Real.arcosh (p.1 0) ≤ r + hypDist c (hypOrigin n) := by
        linarith [hp0_dist, hypDist_triangle p c (hypOrigin n), (show hypDist p c ≤ r from hp)]
      have hp0_le : p.1 0 ≤ M := by
        have hpos_rhs : 0 ≤ r + hypDist c (hypOrigin n) :=
          add_nonneg hr (hypDist_nonneg c (hypOrigin n))
        rwa [← Real.arcosh_cosh hpos_rhs, Real.arcosh_le_arcosh p.2.1 (Real.cosh_pos _)] at htri
      have hnorm_sq : ‖p.1‖ ^ 2 = 2 * (p.1 0) ^ 2 - 1 := by
        have hM := p.2.2; rw [minkowskiInner_def] at hM
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        have hsum : ∑ i : Fin n, ‖p.1 i.succ‖ ^ 2 = ∑ i : Fin n, p.1 i.succ * p.1 i.succ :=
          Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]
        rw [Real.norm_eq_abs, sq_abs, hsum]; linarith
      nlinarith [Real.one_le_cosh (r + hypDist c (hypOrigin n)), norm_nonneg p.1, p.2.1]
    exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩

private lemma arccos_le_iff_cos_le {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy0 : 0 ≤ y)
    (hyπ : y ≤ Real.pi) : Real.arccos x ≤ y ↔ Real.cos y ≤ x := by
  conv_lhs => rw [← Real.arccos_cos hy0 hyπ]
  exact Real.strictAntiOn_arccos.le_iff_ge hx (Real.cos_mem_Icc y)

/-- Every closed geodesic ball `B̄_r^d(c)` in `𝕊ⁿ_+` with `d_𝕊(c, o_𝕊) + r < π / 2` is compact. -/
theorem isCompact_spaceFormClosedBall_openHemisphere {n : ℕ} {c : OpenHemisphere n} {r : ℝ}
    (hr : hemisphereDist c (hemisphereNorthPole n) + r < Real.pi / 2) :
    IsCompact (spaceFormClosedBall (k := .openHemisphere) c r) := by
  let S : Set (OpenHemisphere n) := {p | hemisphereDist p c ≤ r}; change IsCompact S
  rcases lt_or_ge r 0 with hr0 | hr0
  · have hemp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      not_lt_of_ge (hemisphereDist_nonneg p c) (lt_of_le_of_lt hp hr0)
    exact hemp ▸ isCompact_empty
  · have hemb : Topology.IsEmbedding (Subtype.val : OpenHemisphere n → Euc[n + 1]) :=
      Topology.IsEmbedding.subtypeVal
    refine hemb.isCompact_iff.mpr ?_; set α : ℝ := hemisphereDist c (hemisphereNorthPole n) + r
    have hα0 : 0 ≤ α := add_nonneg (hemisphereDist_nonneg c _) hr0
    have hα_pi : α ≤ Real.pi := by linarith [Real.pi_pos]
    have hr_pi : r ≤ Real.pi := by
      linarith [hemisphereDist_nonneg c (hemisphereNorthPole n), Real.pi_pos]
    have hcosα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
    set T : Set Euc[n + 1] :=
      {x | ‖x‖ = 1} ∩ {x | Real.cos α ≤ x 0} ∩ {x | Real.cos r ≤ inner ℝ x c.1}
    have hT_eq : (Subtype.val : OpenHemisphere n → _) '' S = T := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩
        have htri : hemisphereDist p (hemisphereNorthPole n) ≤ α := by
          linarith [hemisphereDist_triangle p c (hemisphereNorthPole n),
            (show hemisphereDist p c ≤ r from hp)]
        have hp0_inner : inner ℝ p.1 (hemisphereNorthPole n).1 = p.1 0 := by
          rw [coe_hemisphereNorthPole, EuclideanSpace.inner_single_right]; simp
        have hcos_p0 : Real.cos α ≤ p.1 0 := by
          rw [← hp0_inner, ← arccos_le_iff_cos_le
            ⟨(neg_one_lt_inner_openHemisphere p _).le, inner_openHemisphere_le_one p _⟩ hα0 hα_pi]
          exact htri
        exact ⟨⟨p.2.1, hcos_p0⟩, (arccos_le_iff_cos_le ⟨(neg_one_lt_inner_openHemisphere p c).le,
          inner_openHemisphere_le_one p c⟩ hr0 hr_pi).mp hp⟩
      · rintro ⟨⟨hnorm, hx0⟩, hxc⟩
        let p : OpenHemisphere n := ⟨x, hnorm, lt_of_lt_of_le hcosα_pos hx0⟩
        exact ⟨p, (arccos_le_iff_cos_le ⟨(neg_one_lt_inner_openHemisphere p c).le,
          inner_openHemisphere_le_one p c⟩ hr0 hr_pi).mpr hxc, rfl⟩
    rw [hT_eq]
    have hclosed : IsClosed T :=
      ((isClosed_eq continuous_norm continuous_const).inter
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)).inter
        (isClosed_le continuous_const (continuous_id.inner continuous_const))
    exact Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hclosed, isBounded_iff_forall_norm_le.mpr ⟨1, fun _ hx ↦ hx.1.1.le⟩⟩

/-! ### 4. Intrinsic Tangent Geometry, Exponential Map, Normals, and Gradients -/

/-- Parallel transport along the unique geodesic in `𝕄ⁿ_+` from `p` to `q`. -/
noncomputable def spaceFormParallelTransport : {k : SpaceFormKind} → {n : ℕ} →
    SpaceForm k n → SpaceForm k n → SpaceFormAmbient k n → SpaceFormAmbient k n
  | .euclidean, _, _, _, v => v
  | .hyperbolic, _, p, q, v => hypParallelTransport p q v
  | .openHemisphere, _, p, q, v => hemisphereParallelTransport p q v

/-- Canonical normed additive commutative group structure on `SpaceFormAmbient k n`. -/
noncomputable instance instNormedAddCommGroupSpaceFormAmbient (k : SpaceFormKind) (n : ℕ) :
    NormedAddCommGroup (SpaceFormAmbient k n) := match k with
  | .euclidean => inferInstanceAs (NormedAddCommGroup Euc[n])
  | .hyperbolic => inferInstanceAs (NormedAddCommGroup Euc[n + 1])
  | .openHemisphere => inferInstanceAs (NormedAddCommGroup Euc[n + 1])

/-- Canonical real inner product space structure on `SpaceFormAmbient k n`. -/
noncomputable instance instInnerProductSpaceSpaceFormAmbient (k : SpaceFormKind) (n : ℕ) :
    InnerProductSpace ℝ (SpaceFormAmbient k n) := match k with
  | .euclidean => inferInstanceAs (InnerProductSpace ℝ Euc[n])
  | .hyperbolic => inferInstanceAs (InnerProductSpace ℝ Euc[n + 1])
  | .openHemisphere => inferInstanceAs (InnerProductSpace ℝ Euc[n + 1])

/-- Canonical ambient embedding of `SpaceForm k n` into `SpaceFormAmbient k n`. -/
def spaceFormVal {k : SpaceFormKind} {n : ℕ} : SpaceForm k n → SpaceFormAmbient k n := match k with
  | .euclidean => fun (p : Euc[n]) ↦ p
  | .hyperbolic => fun (p : HyperbolicSpace n) ↦ p.1
  | .openHemisphere => fun (p : OpenHemisphere n) ↦ p.1

/-- Intrinsic space-form inner product on `SpaceFormAmbient k n`. -/
noncomputable def spaceFormInner (k : SpaceFormKind) (n : ℕ) :
    SpaceFormAmbient k n → SpaceFormAmbient k n → ℝ := match k with
  | .euclidean => fun (u v : Euc[n]) ↦ inner ℝ u v
  | .hyperbolic => fun (u v : Euc[n + 1]) ↦ minkowskiInner u v
  | .openHemisphere => fun (u v : Euc[n + 1]) ↦ inner ℝ u v

/-- Intrinsic Riemannian tangent norm on `T_p 𝕄ⁿ_+`. -/
noncomputable def spaceFormTangentNorm (k : SpaceFormKind) (n : ℕ) : SpaceFormAmbient k n → ℝ :=
  match k with
  | .euclidean => fun (v : Euc[n]) ↦ ‖v‖
  | .hyperbolic => fun (v : Euc[n + 1]) ↦ Real.sqrt (minkowskiInner v v)
  | .openHemisphere => fun (v : Euc[n + 1]) ↦ ‖v‖

/-- Tangency condition asserting that an ambient vector `v` lies in `T_p 𝕄ⁿ_+`. -/
def IsSpaceFormTangent {k : SpaceFormKind} {n : ℕ} :
    SpaceForm k n → SpaceFormAmbient k n → Prop := match k with
  | .euclidean => fun _ _ ↦ True
  | .hyperbolic => fun (p : HyperbolicSpace n) v ↦ minkowskiInner p.1 v = 0
  | .openHemisphere => fun (p : OpenHemisphere n) (v : Euc[n + 1]) ↦ inner ℝ p.1 v = 0

/-- Orthogonal projection of an ambient vector `v` onto `T_p 𝕄ⁿ_+`. -/
noncomputable def spaceFormTangentProj {k : SpaceFormKind} {n : ℕ} :
    SpaceForm k n → SpaceFormAmbient k n → SpaceFormAmbient k n := match k with
  | .euclidean => fun _ v ↦ v
  | .hyperbolic => fun (p : HyperbolicSpace n) (v : Euc[n + 1]) ↦ v + minkowskiInner p.1 v • p.1
  | .openHemisphere => fun (p : OpenHemisphere n) (v : Euc[n + 1]) ↦ v - inner ℝ p.1 v • p.1

section SpaceFormTangentSimp
variable {n : ℕ}
@[simp, grind =] theorem spaceFormParallelTransport_euclidean (p q v : Euc[n]) :
    spaceFormParallelTransport (k := .euclidean) p q v = v := rfl

@[simp, grind =] theorem spaceFormParallelTransport_hyperbolic (p q : HyperbolicSpace n)
    (v : Euc[n + 1]) :
    spaceFormParallelTransport (k := .hyperbolic) p q v = hypParallelTransport p q v := rfl

@[simp, grind =] theorem spaceFormParallelTransport_openHemisphere (p q : OpenHemisphere n)
    (v : Euc[n + 1]) :
    spaceFormParallelTransport (k := .openHemisphere) p q v = hemisphereParallelTransport p q v :=
  rfl

@[simp, grind =] theorem spaceFormVal_euclidean (p : Euc[n]) :
    spaceFormVal (k := .euclidean) p = p := rfl

@[simp, grind =] theorem spaceFormVal_hyperbolic (p : HyperbolicSpace n) :
    spaceFormVal (k := .hyperbolic) p = p.1 := rfl

@[simp, grind =] theorem spaceFormVal_openHemisphere (p : OpenHemisphere n) :
    spaceFormVal (k := .openHemisphere) p = p.1 := rfl

@[simp, grind =] theorem spaceFormInner_euclidean (u v : Euc[n]) :
    spaceFormInner .euclidean n u v = inner ℝ u v := rfl

@[simp, grind =] theorem spaceFormInner_hyperbolic (u v : Euc[n + 1]) :
    spaceFormInner .hyperbolic n u v = minkowskiInner u v := rfl

@[simp, grind =] theorem spaceFormInner_openHemisphere (u v : Euc[n + 1]) :
    spaceFormInner .openHemisphere n u v = inner ℝ u v := rfl

@[simp, grind =] theorem spaceFormTangentNorm_euclidean (v : Euc[n]) :
    spaceFormTangentNorm .euclidean n v = ‖v‖ := rfl

@[simp, grind =] theorem spaceFormTangentNorm_hyperbolic (v : Euc[n + 1]) :
    spaceFormTangentNorm .hyperbolic n v = Real.sqrt (minkowskiInner v v) := rfl

@[simp, grind =] theorem spaceFormTangentNorm_openHemisphere (v : Euc[n + 1]) :
    spaceFormTangentNorm .openHemisphere n v = ‖v‖ := rfl

@[simp] theorem isSpaceFormTangent_euclidean (p v : Euc[n]) :
    IsSpaceFormTangent (k := .euclidean) p v := trivial

@[simp, grind =] theorem isSpaceFormTangent_hyperbolic (p : HyperbolicSpace n) (v : Euc[n + 1]) :
    IsSpaceFormTangent (k := .hyperbolic) p v ↔ minkowskiInner p.1 v = 0 := Iff.rfl

@[simp, grind =] theorem isSpaceFormTangent_openHemisphere (p : OpenHemisphere n) (v : Euc[n + 1]) :
    IsSpaceFormTangent (k := .openHemisphere) p v ↔ inner ℝ p.1 v = 0 := Iff.rfl

@[simp, grind =] theorem spaceFormTangentProj_euclidean (p v : Euc[n]) :
    spaceFormTangentProj (k := .euclidean) p v = v := rfl

@[simp, grind =] theorem spaceFormTangentProj_hyperbolic (p : HyperbolicSpace n) (v : Euc[n + 1]) :
    spaceFormTangentProj (k := .hyperbolic) p v = v + minkowskiInner p.1 v • p.1 := rfl

@[simp, grind =] theorem spaceFormTangentProj_openHemisphere (p : OpenHemisphere n)
    (v : Euc[n + 1]) :
    spaceFormTangentProj (k := .openHemisphere) p v = v - inner ℝ p.1 v • p.1 := rfl
end SpaceFormTangentSimp

/-- The intrinsic space-form tangent norm is always nonnegative. -/
theorem spaceFormTangentNorm_nonneg (k : SpaceFormKind) (n : ℕ) (v : SpaceFormAmbient k n) :
    0 ≤ spaceFormTangentNorm k n v := by
  cases k <;> [exact norm_nonneg (v : Euc[n]); exact Real.sqrt_nonneg _;
    exact norm_nonneg (v : Euc[n + 1])]

@[simp] theorem spaceFormTangentNorm_zero (k : SpaceFormKind) (n : ℕ) :
    spaceFormTangentNorm k n 0 = 0 := by
  cases k with
  | euclidean => exact norm_zero
  | hyperbolic =>
    rw [norm_eq_zero.mp (@norm_zero (SpaceFormAmbient .hyperbolic n) _)]
    exact (by simp : Real.sqrt (minkowskiInner (0 : Euc[n + 1]) 0) = 0)
  | openHemisphere => exact norm_zero

@[simp] theorem isSpaceFormTangent_zero {k : SpaceFormKind} {n : ℕ} (p : SpaceForm k n) :
    IsSpaceFormTangent p 0 := by
  cases k with
  | euclidean => trivial
  | hyperbolic =>
    rw [norm_eq_zero.mp (@norm_zero (SpaceFormAmbient .hyperbolic n) _)]
    exact minkowskiInner_zero_right (spaceFormVal (k := .hyperbolic) p)
  | openHemisphere =>
    rw [norm_eq_zero.mp (@norm_zero (SpaceFormAmbient .openHemisphere n) _)]
    exact inner_zero_right (spaceFormVal (k := .openHemisphere) p)

/-- Negative witness: the position vector of `hypOrigin n` is not tangent to `ℍⁿ`. -/
theorem not_isSpaceFormTangent_hypOrigin_self (n : ℕ) :
    ¬ IsSpaceFormTangent (k := .hyperbolic) (hypOrigin n) (hypOrigin n).1 := by
  rw [isSpaceFormTangent_hyperbolic, (hypOrigin n).2.2]; norm_num

/-- Geodesic parallel transport from `p` to `p` fixes every tangent vector at `p`. -/
@[simp] theorem spaceFormParallelTransport_self {k : SpaceFormKind} {n : ℕ}
    {p : SpaceForm k n} {v : SpaceFormAmbient k n} (hv : IsSpaceFormTangent p v) :
    spaceFormParallelTransport p p v = v := by
  cases k with
  | euclidean => rfl
  | hyperbolic => exact (show ∀ (p : HyperbolicSpace n) (v : Euc[n + 1]),
      minkowskiInner p.1 v = 0 → hypParallelTransport p p v = v from fun p _ h ↦
        hypParallelTransport_self p (by rwa [minkowskiInner_comm])) p v hv
  | openHemisphere => exact (show ∀ (p : OpenHemisphere n) (v : Euc[n + 1]),
      inner ℝ p.1 v = 0 → hemisphereParallelTransport p p v = v from fun p _ h ↦
        hemisphereParallelTransport_self p (by rwa [real_inner_comm])) p v hv

/-- Orthogonal projection always lands in `T_p 𝕄ⁿ_+`. -/
theorem isSpaceFormTangent_spaceFormTangentProj {k : SpaceFormKind} {n : ℕ}
    (p : SpaceForm k n) (v : SpaceFormAmbient k n) :
    IsSpaceFormTangent p (spaceFormTangentProj p v) := by
  cases k with
  | euclidean => trivial
  | hyperbolic => exact (show ∀ (p : HyperbolicSpace n) (v : Euc[n + 1]),
      minkowskiInner p.1 (v + minkowskiInner p.1 v • p.1) = 0 from fun p v ↦ by
        rw [minkowskiInner_add_right, minkowskiInner_smul_right, p.2.2]; ring) p v
  | openHemisphere => exact (show ∀ (p : OpenHemisphere n) (v : Euc[n + 1]),
      inner ℝ p.1 (v - inner ℝ p.1 v • p.1) = 0 from fun p v ↦ by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, p.2.1]; ring) p v

/-- Orthogonal tangent projection fixes every tangent vector. -/
theorem spaceFormTangentProj_of_tangent {k : SpaceFormKind} {n : ℕ}
    {p : SpaceForm k n} {v : SpaceFormAmbient k n} (hv : IsSpaceFormTangent p v) :
    spaceFormTangentProj p v = v := by
  cases k with
  | euclidean => rfl
  | hyperbolic => exact (show ∀ (p : HyperbolicSpace n) (v : Euc[n + 1]),
      minkowskiInner p.1 v = 0 → v + minkowskiInner p.1 v • p.1 = v from
      fun _ _ h ↦ by rw [h, zero_smul, add_zero]) p v hv
  | openHemisphere => exact (show ∀ (p : OpenHemisphere n) (v : Euc[n + 1]),
      inner ℝ p.1 v = 0 → v - inner ℝ p.1 v • p.1 = v from
      fun _ _ h ↦ by rw [h, zero_smul, sub_zero]) p v hv

/-- A tangent vector has zero intrinsic norm if and only if it is the zero vector. -/
theorem spaceFormTangentNorm_eq_zero_iff_of_tangent {k : SpaceFormKind} {n : ℕ}
    {p : SpaceForm k n} {v : SpaceFormAmbient k n} (hv : IsSpaceFormTangent p v) :
    spaceFormTangentNorm k n v = 0 ↔ v = 0 := by
  cases k with
  | euclidean => exact norm_eq_zero
  | hyperbolic =>
    rw [norm_eq_zero.mp (@norm_zero (SpaceFormAmbient .hyperbolic n) _)]
    exact (show ∀ (p : HyperbolicSpace n) (v : Euc[n + 1]),
      minkowskiInner p.1 v = 0 → (Real.sqrt (minkowskiInner v v) = 0 ↔ v = 0) from fun p v h ↦ by
        rw [Real.sqrt_eq_zero (minkowskiInner_self_nonneg_of_tangent p h),
          minkowskiInner_self_eq_zero_iff_of_tangent p h]) p v hv
  | openHemisphere => exact norm_eq_zero

/-- The square of the intrinsic tangent norm equals the intrinsic inner product with itself. -/
theorem spaceFormTangentNorm_sq_of_tangent {k : SpaceFormKind} {n : ℕ}
    {p : SpaceForm k n} {v : SpaceFormAmbient k n} (hv : IsSpaceFormTangent p v) :
    spaceFormTangentNorm k n v ^ 2 = spaceFormInner k n v v := by
  cases k <;> [exact (real_inner_self_eq_norm_sq (v : Euc[n])).symm;
    exact Real.sq_sqrt (minkowskiInner_self_nonneg_of_tangent p hv);
    exact (real_inner_self_eq_norm_sq (v : Euc[n + 1])).symm]

/-- Scaling a tangent vector scales its intrinsic norm by `|c|`. -/
theorem spaceFormTangentNorm_smul_of_tangent {k : SpaceFormKind} {n : ℕ}
    {p : SpaceForm k n} {v : SpaceFormAmbient k n} (hv : IsSpaceFormTangent p v) (c : ℝ) :
    spaceFormTangentNorm k n (c • v) = |c| * spaceFormTangentNorm k n v := by
  cases k with
  | euclidean => exact (show ∀ u : Euc[n], ‖c • u‖ = |c| * ‖u‖ from
      fun _ ↦ by rw [norm_smul, Real.norm_eq_abs]) v
  | hyperbolic => exact (show ∀ (p : HyperbolicSpace n) (u : Euc[n + 1]), minkowskiInner p.1 u = 0 →
      Real.sqrt (minkowskiInner (c • u) (c • u)) = |c| * Real.sqrt (minkowskiInner u u) from
      fun p _ h ↦ by rw [minkowskiInner_smul_left, minkowskiInner_smul_right, ← mul_assoc, ← sq,
        Real.sqrt_mul' (c ^ 2) (minkowskiInner_self_nonneg_of_tangent p h),
        Real.sqrt_sq_eq_abs]) p v hv
  | openHemisphere => exact (show ∀ u : Euc[n + 1], ‖c • u‖ = |c| * ‖u‖ from
      fun _ ↦ by rw [norm_smul, Real.norm_eq_abs]) v

/-- Parallel transport preserves the intrinsic tangent norm on `T_p 𝕄ⁿ_+`. -/
theorem spaceFormTangentNorm_spaceFormParallelTransport {k : SpaceFormKind} {n : ℕ}
    (p q : SpaceForm k n) {v : SpaceFormAmbient k n} (hv : IsSpaceFormTangent p v) :
    spaceFormTangentNorm k n (spaceFormParallelTransport p q v) = spaceFormTangentNorm k n v := by
  cases k with
  | euclidean => rfl
  | hyperbolic => exact (show ∀ (p q : HyperbolicSpace n) (v : Euc[n + 1]),
      minkowskiInner p.1 v = 0 →
      Real.sqrt (minkowskiInner (hypParallelTransport p q v) (hypParallelTransport p q v)) =
        Real.sqrt (minkowskiInner v v) from fun p q v h ↦ by
      have h' : minkowskiInner v p.1 = 0 := by rwa [minkowskiInner_comm]
      rw [minkowskiInner_hypParallelTransport p q h' h']) p q v hv
  | openHemisphere => exact (show ∀ (p q : OpenHemisphere n) (v : Euc[n + 1]),
      inner ℝ p.1 v = 0 → ‖hemisphereParallelTransport p q v‖ = ‖v‖ from fun p q v h ↦ by
      have h' : inner ℝ v p.1 = 0 := by rwa [real_inner_comm]
      have hsq : ‖hemisphereParallelTransport p q v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        exact inner_hemisphereParallelTransport p q h' h'
      nlinarith [norm_nonneg (hemisphereParallelTransport p q v), norm_nonneg v]) p q v hv

/-- Geodesic exponential map `exp_p(v)` in the ambient space of `𝕄ⁿ_+`. -/
noncomputable def spaceFormExp (k : SpaceFormKind) (n : ℕ) :
    SpaceForm k n → SpaceFormAmbient k n → SpaceFormAmbient k n := match k with
  | .euclidean => fun (p v : Euc[n]) ↦ p + v
  | .hyperbolic => fun (p : HyperbolicSpace n) (v : Euc[n + 1]) ↦
      let t := spaceFormTangentNorm .hyperbolic n v
      if t = 0 then p.1 else Real.cosh t • p.1 + (Real.sinh t / t) • v
  | .openHemisphere => fun (p : OpenHemisphere n) (v : Euc[n + 1]) ↦
      let t := ‖v‖; if t = 0 then p.1 else Real.cos t • p.1 + (Real.sin t / t) • v

@[simp] theorem spaceFormExp_zero (k : SpaceFormKind) (n : ℕ) (p : SpaceForm k n) :
    spaceFormExp k n p 0 = spaceFormVal p := by
  cases k with
  | euclidean =>
    rw [norm_eq_zero.mp (@norm_zero (SpaceFormAmbient .euclidean n) _)]
    exact (show ∀ q : Euc[n], q + 0 = q from add_zero) p
  | hyperbolic =>
    rw [norm_eq_zero.mp (@norm_zero (SpaceFormAmbient .hyperbolic n) _)]
    exact (show ∀ q : HyperbolicSpace n, (let t := Real.sqrt (minkowskiInner (0 : Euc[n + 1]) 0)
      if t = 0 then q.1 else Real.cosh t • q.1 + (Real.sinh t / t) • 0) = q.1 from
      fun _ ↦ by simp) p
  | openHemisphere =>
    rw [norm_eq_zero.mp (@norm_zero (SpaceFormAmbient .openHemisphere n) _)]
    exact (show ∀ q : OpenHemisphere n, (let t := ‖(0 : Euc[n + 1])‖
      if t = 0 then q.1 else Real.cos t • q.1 + (Real.sin t / t) • 0) = q.1 from fun _ ↦ by simp) p

/-- For every tangent vector `v ∈ T_p ℍⁿ`, `exp_p(v)` lies in `ℍⁿ`. -/
theorem spaceFormExp_hyp_mem {n : ℕ} (p : HyperbolicSpace n) {v : Euc[n + 1]}
    (hv : IsSpaceFormTangent (k := .hyperbolic) p v) :
    0 < (show Euc[n + 1] from spaceFormExp .hyperbolic n p v) 0 ∧
      minkowskiInner (spaceFormExp .hyperbolic n p v) (spaceFormExp .hyperbolic n p v) = -1 := by
  dsimp only [spaceFormExp]; set t := spaceFormTangentNorm .hyperbolic n v
  by_cases ht : t = 0
  · simp only [ht, ↓reduceIte]; exact p.2
  · simp only [ht, ↓reduceIte]
    have ht_pos : 0 < t := lt_of_le_of_ne (spaceFormTangentNorm_nonneg .hyperbolic n v) (Ne.symm ht)
    have ht_sq : t ^ 2 = minkowskiInner v v := spaceFormTangentNorm_sq_of_tangent hv
    have hv0_sq : (v 0) ^ 2 ≤ ((p.1 0) ^ 2 - 1) * t ^ 2 :=
      ht_sq ▸ (minkowskiInner_hyperbolic_tangent_aux p hv).2
    have hv0_ge : -(p.1 0 * t) ≤ v 0 := by nlinarith [mul_nonneg p.2.1.le ht_pos.le, sq_nonneg t]
    have hcosh_gt : Real.sinh t < Real.cosh t := by
      rw [Real.cosh_eq, Real.sinh_eq]; linarith [Real.exp_pos (-t)]
    refine ⟨?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hv0_ge (div_pos (Real.sinh_pos_iff.mpr ht_pos) ht_pos).le
      have h2 : Real.sinh t / t * -(p.1 0 * t) = -(Real.sinh t * p.1 0) := by field_simp [ht]
      nlinarith [p.2.1, h1, h2]
    · have hv_comm : minkowskiInner v p.1 = 0 := by rwa [minkowskiInner_comm]
      rw [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right,
        minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_smul_left,
        minkowskiInner_smul_right, minkowskiInner_smul_left, minkowskiInner_smul_right,
        minkowskiInner_smul_left, minkowskiInner_smul_right, p.2.2, hv, hv_comm, ← ht_sq]
      field_simp [ht]; linear_combination -t * Real.cosh_sq_sub_sinh_sq t

/-- For every tangent vector `v ∈ T_p 𝕊ⁿ_+`, `exp_p(v)` has unit Euclidean norm. -/
theorem spaceFormExp_hemisphere_norm {n : ℕ} (p : OpenHemisphere n) {v : Euc[n + 1]}
    (hv : IsSpaceFormTangent (k := .openHemisphere) p v) :
    ‖(spaceFormExp .openHemisphere n p v : Euc[n + 1])‖ = 1 := by
  dsimp only [spaceFormExp]; set t := ‖v‖
  by_cases ht : t = 0
  · simp only [ht, ↓reduceIte]; exact p.2.1
  · simp only [ht, ↓reduceIte]
    have hsq : ‖Real.cos t • p.1 + (Real.sin t / t) • v‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hv, p.2.1, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
        show ‖v‖ = t from rfl]
      simp only [mul_zero, add_zero, one_pow, mul_one]; field_simp [ht]
      exact Real.cos_sq_add_sin_sq t
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg (Real.cos t • p.1 + (Real.sin t / t) • v)])

private lemma exp_smul_unit_aux {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c s : ℝ → ℝ} (hc0 : c 0 = 1) (hs0 : s 0 = 0) (heven : ∀ x, c |x| = c x)
    (hodd : ∀ x, s (-x) = -s x) (p u : E) (t : ℝ) :
    (if |t| = 0 then p else c |t| • p + (s |t| / |t|) • (t • u)) = c t • p + s t • u := by
  by_cases ht : t = 0
  · subst ht; simp [hc0, hs0]
  · have hmul : (s |t| / |t|) * t = s t := by
      rcases lt_or_gt_of_ne ht with hneg | hpos
      · rw [abs_of_neg hneg, hodd]; field_simp [hneg.ne]
      · rw [abs_of_pos hpos]; field_simp [hpos.ne]
    simp only [abs_ne_zero.mpr ht, ↓reduceIte, heven, smul_smul, hmul]

/-- Unified unit-speed geodesic formula for `spaceFormExp k n p (t • u)`. -/
theorem spaceFormExp_smul_unit {k : SpaceFormKind} {n : ℕ} (p : SpaceForm k n)
    {u : SpaceFormAmbient k n} (hu : IsSpaceFormTangent p u)
    (hu_norm : spaceFormTangentNorm k n u = 1) (t : ℝ) :
    spaceFormExp k n p (t • u) =
      (match (motive := ∀ k, SpaceForm k n → SpaceFormAmbient k n → SpaceFormAmbient k n) k with
      | .euclidean => fun (p u : Euc[n]) ↦ p + t • u
      | .hyperbolic => fun (p : HyperbolicSpace n) (u : Euc[n + 1]) ↦
          Real.cosh t • p.1 + Real.sinh t • u
      | .openHemisphere => fun (p : OpenHemisphere n) (u : Euc[n + 1]) ↦
          Real.cos t • p.1 + Real.sin t • u) p u := by
  cases k with
  | euclidean => rfl
  | hyperbolic =>
    have hn : spaceFormTangentNorm .hyperbolic n (t • u) = |t| := by
      rw [spaceFormTangentNorm_smul_of_tangent hu t, hu_norm, mul_one]
    exact (show ∀ (p : HyperbolicSpace n) (u : Euc[n + 1]),
      Real.sqrt (minkowskiInner (t • u) (t • u)) = |t| →
      (let s := Real.sqrt (minkowskiInner (t • u) (t • u))
       if s = 0 then p.1 else Real.cosh s • p.1 + (Real.sinh s / s) • (t • u)) =
        Real.cosh t • p.1 + Real.sinh t • u from fun p u hn ↦ by
        dsimp only; rw [hn]
        exact exp_smul_unit_aux Real.cosh_zero Real.sinh_zero Real.cosh_abs Real.sinh_neg p.1 u t)
      p u hn
  | openHemisphere =>
    exact (show ∀ (p : OpenHemisphere n) (u : Euc[n + 1]), ‖u‖ = 1 →
      (let s := ‖t • u‖
       if s = 0 then p.1 else Real.cos s • p.1 + (Real.sin s / s) • (t • u)) =
        Real.cos t • p.1 + Real.sin t • u from fun p u hn ↦ by
        dsimp only; rw [norm_smul, Real.norm_eq_abs, hn, mul_one]
        exact exp_smul_unit_aux Real.cos_zero Real.sin_zero Real.cos_abs Real.sin_neg p.1 u t)
      p u hu_norm

/-- Outward unit normal in `T_p 𝕄ⁿ_+` to the geodesic sphere `∂B_r^d(c)`. -/
noncomputable def spaceFormSphereOutwardNormal (k : SpaceFormKind) (n : ℕ) :
    SpaceForm k n → ℝ → SpaceForm k n → SpaceFormAmbient k n := match k with
  | .euclidean => fun (c : Euc[n]) r (p : Euc[n]) ↦ r⁻¹ • (p - c)
  | .hyperbolic => fun (c : HyperbolicSpace n) r p ↦ (Real.sinh r)⁻¹ • (Real.cosh r • p.1 - c.1)
  | .openHemisphere => fun (c : OpenHemisphere n) r p ↦ (Real.sin r)⁻¹ • (Real.cos r • p.1 - c.1)

private lemma hyp_mem_sphere_inner {n : ℕ} {c p : HyperbolicSpace n} {r : ℝ}
    (hp : hypDist p c = r) : minkowskiInner p.1 c.1 = -Real.cosh r := by
  have h := Real.cosh_arcosh (x := -minkowskiInner p.1 c.1)
    (by linarith [minkowskiInner_le_neg_one p c])
  rw [← hypDist_def, hp] at h; linarith

private lemma hemi_mem_sphere_inner {n : ℕ} {c p : OpenHemisphere n} {r : ℝ}
    (hp : hemisphereDist p c = r) : inner ℝ p.1 c.1 = Real.cos r := by
  have h := Real.cos_arccos (neg_one_lt_inner_openHemisphere p c).le
    (inner_openHemisphere_le_one p c)
  rw [← hemisphereDist_def, hp] at h; exact h.symm

/-- The outward normal to `∂B_r^d(c)` at `p` lies in `T_p 𝕄ⁿ_+`. -/
theorem isSpaceFormTangent_spaceFormSphereOutwardNormal {k : SpaceFormKind} {n : ℕ}
    {c p : SpaceForm k n} {r : ℝ} (hp : p ∈ spaceFormSphere c r) :
    IsSpaceFormTangent p (spaceFormSphereOutwardNormal k n c r p) := by
  cases k with
  | euclidean => trivial
  | hyperbolic => exact (show ∀ (c p : HyperbolicSpace n), hypDist p c = r →
      minkowskiInner p.1 ((Real.sinh r)⁻¹ • (Real.cosh r • p.1 - c.1)) = 0 from fun _ p hp ↦ by
        rw [minkowskiInner_smul_right, minkowskiInner_sub_right, minkowskiInner_smul_right,
          p.2.2, hyp_mem_sphere_inner hp]; ring) c p hp
  | openHemisphere => exact (show ∀ (c p : OpenHemisphere n), hemisphereDist p c = r →
      inner ℝ p.1 ((Real.sin r)⁻¹ • (Real.cos r • p.1 - c.1)) = 0 from fun _ p hp ↦ by
        rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, p.2.1, hemi_mem_sphere_inner hp]; ring) c p hp

/-- The outward normal of `∂B_r^d(c)` (`r > 0`) has unit intrinsic tangent norm. -/
theorem spaceFormTangentNorm_spaceFormSphereOutwardNormal {k : SpaceFormKind} {n : ℕ}
    {c p : SpaceForm k n} {r : ℝ} (hr : 0 < r) (hp : p ∈ spaceFormSphere c r) :
    spaceFormTangentNorm k n (spaceFormSphereOutwardNormal k n c r p) = 1 := by
  cases k with
  | euclidean => exact (show ∀ (c p : Euc[n]), dist p c = r → ‖r⁻¹ • (p - c)‖ = 1 from
      fun _ _ hp ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm, hp,
          inv_mul_cancel₀ hr.ne']) c p hp
  | hyperbolic => exact (show ∀ (c p : HyperbolicSpace n), hypDist p c = r →
      Real.sqrt (minkowskiInner ((Real.sinh r)⁻¹ • (Real.cosh r • p.1 - c.1))
        ((Real.sinh r)⁻¹ • (Real.cosh r • p.1 - c.1))) = 1 from fun c p hp ↦ by
      have hdiff : minkowskiInner (Real.cosh r • p.1 - c.1) (Real.cosh r • p.1 - c.1) =
          Real.sinh r ^ 2 := by
        rw [minkowskiInner_sub_left, minkowskiInner_sub_right, minkowskiInner_sub_right,
          minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_smul_left,
          minkowskiInner_smul_right, minkowskiInner_comm c.1 p.1, p.2.2, c.2.2,
          hyp_mem_sphere_inner hp]; linarith [Real.cosh_sq_sub_sinh_sq r]
      rw [minkowskiInner_smul_left, minkowskiInner_smul_right, hdiff,
        show (Real.sinh r)⁻¹ * ((Real.sinh r)⁻¹ * Real.sinh r ^ 2) = 1 by
          field_simp [(Real.sinh_pos_iff.mpr hr).ne'], Real.sqrt_one]) c p hp
  | openHemisphere => exact (show ∀ (c p : OpenHemisphere n), hemisphereDist p c = r →
      ‖(Real.sin r)⁻¹ • (Real.cos r • p.1 - c.1)‖ = 1 from fun c p hp ↦ by
      have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr (hp ▸ hemisphereDist_lt_pi p c)
      have hdiff_sq : ‖Real.cos r • p.1 - c.1‖ ^ 2 = Real.sin r ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, p.2.1, c.2.1,
          real_inner_smul_left, hemi_mem_sphere_inner hp]; linarith [Real.cos_sq_add_sin_sq r]
      have hdiff : ‖Real.cos r • p.1 - c.1‖ = Real.sin r := by
        nlinarith [norm_nonneg (Real.cos r • p.1 - c.1), hsin]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin), hdiff,
        inv_mul_cancel₀ hsin.ne']) c p hp

/-- Ambient Minkowski gradient of `Ψ : ℝ^{n+1} → ℝ` at `x`, negating coordinate `0`. -/
noncomputable def minkowskiGrad {n : ℕ} (Ψ : Euc[n + 1] → ℝ) (x : Euc[n + 1]) : Euc[n + 1] :=
  WithLp.toLp 2 (fun i : Fin (n + 1) ↦ if i = 0 then -(gradient Ψ x 0) else gradient Ψ x i)

theorem minkowskiGrad_def {n : ℕ} (Ψ : Euc[n + 1] → ℝ) (x : Euc[n + 1]) : minkowskiGrad Ψ x =
    WithLp.toLp 2 (fun i : Fin (n + 1) ↦ if i = 0 then -(gradient Ψ x 0) else gradient Ψ x i) := rfl

/-- `minkowskiInner (minkowskiGrad Ψ x) v` equals `inner ℝ (gradient Ψ x) v`. -/
theorem minkowskiInner_minkowskiGrad {n : ℕ} (Ψ : Euc[n + 1] → ℝ) (x v : Euc[n + 1]) :
    minkowskiInner (minkowskiGrad Ψ x) v = inner ℝ (gradient Ψ x) v := by
  rw [minkowskiInner_def, PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [minkowskiGrad_def, Fin.succ_ne_zero, ↓reduceIte, RCLike.inner_apply, conj_trivial,
    PiLp.toLp_apply]; ring_nf; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

@[simp] theorem minkowskiGrad_const {n : ℕ} (c : ℝ) (x : Euc[n + 1]) :
    minkowskiGrad (fun _ ↦ c) x = 0 := by ext i; simp [minkowskiGrad_def]

@[simp, grind =] theorem minkowskiGrad_zero {n : ℕ} (x : Euc[n + 1]) :
    minkowskiGrad (0 : Euc[n + 1] → ℝ) x = 0 := minkowskiGrad_const 0 x

/-- Intrinsic space-form Riemannian gradient `∇_𝕄 Ψ(p) ∈ T_p 𝕄ⁿ_+` of `Ψ` at `p`. -/
noncomputable def spaceFormGrad (k : SpaceFormKind) (n : ℕ) :
    SpaceForm k n → (SpaceFormAmbient k n → ℝ) → SpaceFormAmbient k n := match k with
  | .euclidean =>
    let f : Euc[n] → (Euc[n] → ℝ) → Euc[n] := fun p Ψ ↦ gradient Ψ p; f
  | .hyperbolic =>
    let f : HyperbolicSpace n → (Euc[n + 1] → ℝ) → Euc[n + 1] := fun p Ψ ↦
      spaceFormTangentProj (k := .hyperbolic) p (minkowskiGrad Ψ p.1); f
  | .openHemisphere =>
    let f : OpenHemisphere n → (Euc[n + 1] → ℝ) → Euc[n + 1] := fun p Ψ ↦
      let g : Euc[n + 1] := gradient Ψ p.1
      spaceFormTangentProj (k := .openHemisphere) p g; f

/-- The intrinsic space-form gradient always lies in `T_p 𝕄ⁿ_+`. -/
theorem isSpaceFormTangent_spaceFormGrad (k : SpaceFormKind) (n : ℕ)
    (p : SpaceForm k n) (Ψ : SpaceFormAmbient k n → ℝ) :
    IsSpaceFormTangent p (spaceFormGrad k n p Ψ) := by
  cases k <;> [trivial; exact isSpaceFormTangent_spaceFormTangentProj p _;
    exact isSpaceFormTangent_spaceFormTangentProj p _]

@[simp] theorem spaceFormGrad_const (k : SpaceFormKind) (n : ℕ) (p : SpaceForm k n) (c : ℝ) :
    spaceFormGrad k n p (fun _ ↦ c) = 0 := by
  cases k with
  | euclidean => exact (show ∀ q : Euc[n], gradient (fun _ : Euc[n] ↦ c) q = 0 from
      fun q ↦ gradient_const (𝕜 := ℝ) (F := Euc[n]) q c) p
  | hyperbolic => exact (show ∀ q : HyperbolicSpace n,
      spaceFormTangentProj (k := .hyperbolic) q (minkowskiGrad (fun _ ↦ c) q.1) = 0 from fun q ↦ by
        rw [minkowskiGrad_const]
        exact spaceFormTangentProj_of_tangent (isSpaceFormTangent_zero (k := .hyperbolic) q)) p
  | openHemisphere => exact (show ∀ q : OpenHemisphere n,
      let g : Euc[n + 1] := gradient (fun _ : Euc[n + 1] ↦ c) q.1
      spaceFormTangentProj (k := .openHemisphere) q g = 0 from fun q ↦
        have hg : gradient (fun _ : Euc[n + 1] ↦ c) q.1 = 0 :=
          gradient_const (𝕜 := ℝ) (F := Euc[n + 1]) q.1 c
        (congrArg (spaceFormTangentProj (k := .openHemisphere) q) hg).trans
          (spaceFormTangentProj_of_tangent (isSpaceFormTangent_zero (k := .openHemisphere) q))) p

@[simp, grind =] theorem spaceFormGrad_zero (k : SpaceFormKind) (n : ℕ) (p : SpaceForm k n) :
    spaceFormGrad k n p 0 = 0 := spaceFormGrad_const k n p 0

/-- Intrinsic tangential gradient of `Ψ` along `spaceFormSphere c r` at `p`. -/
noncomputable def spaceFormSphereTangentialGrad (k : SpaceFormKind) (n : ℕ)
    (c : SpaceForm k n) (r : ℝ) (p : SpaceForm k n) (Ψ : SpaceFormAmbient k n → ℝ) :
    SpaceFormAmbient k n :=
  spaceFormGrad k n p Ψ -
    spaceFormInner k n (spaceFormGrad k n p Ψ) (spaceFormSphereOutwardNormal k n c r p) •
      spaceFormSphereOutwardNormal k n c r p

theorem spaceFormSphereTangentialGrad_def (k : SpaceFormKind) (n : ℕ)
    (c : SpaceForm k n) (r : ℝ) (p : SpaceForm k n) (Ψ : SpaceFormAmbient k n → ℝ) :
    spaceFormSphereTangentialGrad k n c r p Ψ = spaceFormGrad k n p Ψ -
      spaceFormInner k n (spaceFormGrad k n p Ψ) (spaceFormSphereOutwardNormal k n c r p) •
        spaceFormSphereOutwardNormal k n c r p := rfl

private lemma spaceFormInner_zero_left (k : SpaceFormKind) (n : ℕ) (v : SpaceFormAmbient k n) :
    spaceFormInner k n 0 v = 0 := by
  cases k <;> [exact inner_zero_left (v : Euc[n]); exact minkowskiInner_zero_left (v : Euc[n + 1]);
    exact inner_zero_left (v : Euc[n + 1])]

@[simp] theorem spaceFormSphereTangentialGrad_const (k : SpaceFormKind) (n : ℕ)
    (c : SpaceForm k n) (r : ℝ) (p : SpaceForm k n) (a : ℝ) :
    spaceFormSphereTangentialGrad k n c r p (fun _ ↦ a) = 0 := by
  rw [spaceFormSphereTangentialGrad_def, spaceFormGrad_const, spaceFormInner_zero_left,
    zero_smul, sub_zero]

@[simp, grind =] theorem spaceFormSphereTangentialGrad_zero (k : SpaceFormKind) (n : ℕ)
    (c : SpaceForm k n) (r : ℝ) (p : SpaceForm k n) :
    spaceFormSphereTangentialGrad k n c r p 0 = 0 := spaceFormSphereTangentialGrad_const k n c r p 0

end HypersurfaceRigidity
