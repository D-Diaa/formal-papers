module

public import PaperLib.Geometry.Riemannian.SphereExitTime.Coordinates
public import Mathlib.Topology.MetricSpace.Closeds
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.Cap
import PaperLib.MeasureTheory.Integral.SphereSlice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

/-!
# Spherical Caps, Hausdorff Regularity, Polar Slices, and Radial Generator Intertwining

Develops intrinsic geometry, probability kernels, polar-slice disintegration, and Markov
generator intertwining of closed spherical caps on `RoundSphere n = S^{n+1} ⊂ ℝ^{n+2}` (`n : ℕ`).
All proofs use standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.RoundSphere`, `PaperLib.ProbabilityTheory.sphereNorthPole`,
  `PaperLib.ProbabilityTheory.sphereSouthPole`, `PaperLib.ProbabilityTheory.sphereGeodesicDist`,
  `PaperLib.ProbabilityTheory.sphericalCap`, `PaperLib.ProbabilityTheory.sphereClosedCapCompact`,
  `PaperLib.ProbabilityTheory.sphericalCapMeasure`,
  `PaperLib.ProbabilityTheory.sphericalCapKernel`, `PaperLib.ProbabilityTheory.sphereUnitNormal`,
  `PaperLib.ProbabilityTheory.sinPowIntegral`, `PaperLib.ProbabilityTheory.sphericalCapDrift`.
* `PaperLib.ProbabilityTheory.sSup_image_sphereGeodesicDist_sphericalCap`,
  `PaperLib.ProbabilityTheory.strictMonoOn_sphericalCap`,
  `PaperLib.ProbabilityTheory.injOn_sphericalCap`,
  `PaperLib.ProbabilityTheory.injOn_sphereClosedCapCompact`,
  `PaperLib.ProbabilityTheory.lipschitzWith_sphereClosedCapCompact`,
  `PaperLib.ProbabilityTheory.dist_sphereClosedCapCompact_le`.
* `PaperLib.ProbabilityTheory.integrable_inner_uniformSphereMeasure_iff`,
  `PaperLib.ProbabilityTheory.integral_inner_uniformSphereMeasure`,
  `PaperLib.ProbabilityTheory.map_sphereGeodesicDist_uniformSphereMeasure`,
  `PaperLib.ProbabilityTheory.uniformSphereMeasure_real_sphericalCap`,
  `PaperLib.ProbabilityTheory.integral_inner_sphericalCapMeasure`,
  `PaperLib.ProbabilityTheory.integral_sphereGeodesicDist_sphericalCapMeasure`.
* `PaperLib.ProbabilityTheory.integrable_fullCouplingDrift_sphericalCapMeasure`,
  `PaperLib.ProbabilityTheory.integral_fullCouplingDrift_sphericalCapMeasure`,
  `PaperLib.ProbabilityTheory.integral_fullCouplingDrift_sphericalCapMeasure_zero_ne`,
  `PaperLib.ProbabilityTheory.hasDerivAt_integral_inner_sphericalCapMeasure`,
  `PaperLib.ProbabilityTheory.hasDerivAt_deriv_integral_inner_sphericalCapMeasure`, and
`PaperLib.ProbabilityTheory.sphericalCapDrift_mul_deriv_add_deriv_deriv_eq_integral_laplaceBeltrami`
  (radial generator intertwining).

## References

* E. P. Hsu, *Stochastic Analysis on Manifolds*, GSM 38, AMS, 2002.
* I. Chavel, *Eigenvalues in Riemannian Geometry*, Academic Press, 1984.
* K. Coulibaly-Pasquier and L. Miclo, *Mém. Soc. Math. Fr. (N.S.)* 171 (2021).
* L. C. G. Rogers and J. W. Pitman, *Ann. Probab.* 9 (1981).
* W. S. Kendall, *Stochastics* 19 (1986).
-/

public section

noncomputable section

open ProbabilityTheory TopologicalSpace
open Bundle Filter Manifold MeasureTheory Metric Module Real Set TauCeti TauCeti.Probability
open scoped ContDiff ENNReal Manifold NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Sphere Geometry, Geodesic Distance, and Closed Spherical Caps -/

/-- The unit round sphere $\mathbb{S}^{n+1} \subset \mathbb{R}^{n+2}$. -/
abbrev RoundSphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1

/-- The north pole $x_0 = e_0 = (1, 0, \dots, 0) \in \mathbb{S}^{n+1}$. -/
@[expose] def sphereNorthPole (n : ℕ) : RoundSphere n := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphereNorthPole`. -/
theorem sphereNorthPole_def (n : ℕ) :
    sphereNorthPole n = ⟨EuclideanSpace.single 0 1, by simp⟩ := rfl

@[simp, grind =]
theorem coe_sphereNorthPole (n : ℕ) :
    (sphereNorthPole n : EuclideanSpace ℝ (Fin (n + 2))) = EuclideanSpace.single 0 1 := rfl

/-- The antipodal south pole $-x_0 = -e_0 = (-1, 0, \dots, 0) \in \mathbb{S}^{n+1}$. -/
@[expose] def sphereSouthPole (n : ℕ) : RoundSphere n := ⟨-(EuclideanSpace.single 0 1), by simp⟩

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphereSouthPole`. -/
theorem sphereSouthPole_def (n : ℕ) :
    sphereSouthPole n = ⟨-(EuclideanSpace.single 0 1), by simp⟩ := rfl

@[simp, grind =] theorem coe_sphereSouthPole (n : ℕ) :
    (sphereSouthPole n : EuclideanSpace ℝ (Fin (n + 2))) = -(EuclideanSpace.single 0 1) := rfl

/-- The south pole is the antipode of the north pole. -/
theorem sphereSouthPole_eq_neg_sphereNorthPole (n : ℕ) :
    sphereSouthPole n = -sphereNorthPole n := rfl

/-- Polar geodesic distance $\rho(x, y) = \arccos\langle x, y \rangle$ on $\mathbb{S}^{n+1}$. -/
@[expose] def sphereGeodesicDist {n : ℕ} (x y : RoundSphere n) : ℝ :=
  Real.arccos ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphereGeodesicDist`. -/
theorem sphereGeodesicDist_def {n : ℕ} (x y : RoundSphere n) :
    sphereGeodesicDist x y =
      Real.arccos ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫ :=
  rfl

/-- `PaperLib.ProbabilityTheory.sphereGeodesicDist` agrees with
`TauCeti.Manifold.spherePolarDist`. -/
theorem sphereGeodesicDist_eq_spherePolarDist {n : ℕ} (x y : RoundSphere n) :
    sphereGeodesicDist x y = TauCeti.Manifold.spherePolarDist x y := by
  rw [sphereGeodesicDist_def, TauCeti.Manifold.spherePolarDist_apply]

private lemma inner_coe_mem_Icc {n : ℕ} (x y : RoundSphere n) :
    ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫ ∈
      Set.Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin (n + 2))) y
  rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at h; exact abs_le.mp h

/-- Geodesic distance on $\mathbb{S}^{n+1}$ takes values in $[0, \pi]$. -/
theorem sphereGeodesicDist_mem_Icc {n : ℕ} (x y : RoundSphere n) :
    sphereGeodesicDist x y ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- Geodesic distance on $\mathbb{S}^{n+1}$ is nonnegative. -/
theorem sphereGeodesicDist_nonneg {n : ℕ} (x y : RoundSphere n) :
    0 ≤ sphereGeodesicDist x y := (sphereGeodesicDist_mem_Icc x y).1

/-- Geodesic distance on $\mathbb{S}^{n+1}$ is bounded above by $\pi$. -/
theorem sphereGeodesicDist_le_pi {n : ℕ} (x y : RoundSphere n) :
    sphereGeodesicDist x y ≤ Real.pi := (sphereGeodesicDist_mem_Icc x y).2

@[simp, grind =] theorem cos_sphereGeodesicDist {n : ℕ} (x y : RoundSphere n) :
    Real.cos (sphereGeodesicDist x y) =
      ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫ :=
  Real.cos_arccos (inner_coe_mem_Icc x y).1 (inner_coe_mem_Icc x y).2

/-- Sine of the geodesic distance equals $\sqrt{1 - \langle x, y \rangle^2}$. -/
theorem sin_sphereGeodesicDist {n : ℕ} (x y : RoundSphere n) :
    Real.sin (sphereGeodesicDist x y) =
      Real.sqrt
        (1 - ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫ ^ 2) :=
  Real.sin_arccos _

@[simp, grind =] theorem sphereGeodesicDist_self {n : ℕ} (x : RoundSphere n) :
    sphereGeodesicDist x x = 0 := by
  rw [sphereGeodesicDist_def, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
    Real.arccos_one]

/-- Symmetry of `sphereGeodesicDist`. -/
theorem sphereGeodesicDist_symm {n : ℕ} (x y : RoundSphere n) :
    sphereGeodesicDist x y = sphereGeodesicDist y x := by
  rw [sphereGeodesicDist_def, sphereGeodesicDist_def, real_inner_comm]

@[simp, grind =] theorem sphereGeodesicDist_neg_right {n : ℕ} (x : RoundSphere n) :
    sphereGeodesicDist x (-x) = Real.pi := by
  rw [sphereGeodesicDist_def, coe_neg_sphere, inner_neg_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere x, one_pow, Real.arccos_neg_one]

@[simp, grind =] theorem sphereGeodesicDist_neg_left {n : ℕ} (x : RoundSphere n) :
    sphereGeodesicDist (-x) x = Real.pi := by
  rw [sphereGeodesicDist_symm, sphereGeodesicDist_neg_right]

@[simp, grind =] theorem sphereGeodesicDist_north_south (n : ℕ) :
    sphereGeodesicDist (sphereNorthPole n) (sphereSouthPole n) = Real.pi :=
  sphereGeodesicDist_neg_right (sphereNorthPole n)

/-- The north and south poles on $\mathbb{S}^{n+1}$ are distinct. -/
theorem sphereNorthPole_ne_sphereSouthPole (n : ℕ) :
    sphereNorthPole n ≠ sphereSouthPole n := fun h ↦
  Real.pi_ne_zero (by rw [← sphereGeodesicDist_north_south n, ← h, sphereGeodesicDist_self])

/-- Squared Euclidean chordal distance $\|x - y\|^2 = 2(1 - \cos\rho(x, y))$. -/
theorem dist_sq_eq_two_mul_one_sub_cos_sphereGeodesicDist {n : ℕ} (x y : RoundSphere n) :
    dist x y ^ 2 = 2 * (1 - Real.cos (sphereGeodesicDist x y)) := by
  rw [Metric.dist_sq_unitSphere_eq, cos_sphereGeodesicDist]

/-- Squared Euclidean chordal distance to $-x$: $\|y - (-x)\|^2 = 2(1 + \cos\rho(x, y))$. -/
theorem dist_neg_sq_eq_two_mul_one_add_cos_sphereGeodesicDist {n : ℕ} (x y : RoundSphere n) :
    dist y (-x) ^ 2 = 2 * (1 + Real.cos (sphereGeodesicDist x y)) := by
  rw [Metric.dist_sq_unitSphere_eq, coe_neg_sphere, inner_neg_right, real_inner_comm,
    cos_sphereGeodesicDist]; ring

@[simp, grind =] theorem sphereGeodesicDist_eq_zero_iff {n : ℕ} {x y : RoundSphere n} :
    sphereGeodesicDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ dist_eq_zero.mp (sq_eq_zero_iff.mp ?_), fun h ↦ h ▸ sphereGeodesicDist_self x⟩
  rw [dist_sq_eq_two_mul_one_sub_cos_sphereGeodesicDist, h, Real.cos_zero, sub_self, mul_zero]

@[simp, grind =] theorem sphereGeodesicDist_eq_pi_iff {n : ℕ} {x y : RoundSphere n} :
    sphereGeodesicDist x y = Real.pi ↔ y = -x := by
  refine ⟨fun h ↦ dist_eq_zero.mp (sq_eq_zero_iff.mp ?_),
    fun h ↦ h ▸ sphereGeodesicDist_neg_right x⟩
  rw [dist_neg_sq_eq_two_mul_one_add_cos_sphereGeodesicDist, h, Real.cos_pi]; ring

/-- Continuity of `sphereGeodesicDist x`. -/
@[fun_prop]
theorem continuous_sphereGeodesicDist {n : ℕ} (x : RoundSphere n) :
    Continuous (sphereGeodesicDist x) :=
  Real.continuous_arccos.comp (continuous_const.inner continuous_subtype_val)

/-- Orthogonal invariance of `sphereGeodesicDist` under `O(n + 2)`. -/
@[simp, grind =]
theorem sphereGeodesicDist_unitSphereEquiv {n : ℕ}
    (e : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (x y : RoundSphere n) :
    sphereGeodesicDist (e.unitSphereEquiv x) (e.unitSphereEquiv y) = sphereGeodesicDist x y := by
  rw [sphereGeodesicDist_def, sphereGeodesicDist_def,
    LinearIsometryEquiv.coe_unitSphereEquiv_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
    e.inner_map_map]

/-- Closed spherical cap $\overline{B}_{\mathbb{S}^{n+1}}(x, r) = \{y \mid \rho(x, y) \le r\}$. -/
@[expose] def sphericalCap {n : ℕ} (x : RoundSphere n) (r : ℝ) : Set (RoundSphere n) :=
  {y | sphereGeodesicDist x y ≤ r}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphericalCap`. -/
theorem sphericalCap_def {n : ℕ} (x : RoundSphere n) (r : ℝ) :
    sphericalCap x r = {y | sphereGeodesicDist x y ≤ r} := rfl

@[simp, grind =] theorem mem_sphericalCap_iff {n : ℕ} {x y : RoundSphere n} {r : ℝ} :
    y ∈ sphericalCap x r ↔ sphereGeodesicDist x y ≤ r := Iff.rfl

/-- For `0 ≤ r`, the center `x` belongs to `sphericalCap x r`. -/
theorem self_mem_sphericalCap {n : ℕ} (x : RoundSphere n) {r : ℝ} (hr : 0 ≤ r) :
    x ∈ sphericalCap x r := by simpa only [mem_sphericalCap_iff, sphereGeodesicDist_self] using hr

@[simp, grind =]
theorem sphericalCap_zero {n : ℕ} (x : RoundSphere n) : sphericalCap x 0 = {x} := by
  ext y; simp only [mem_sphericalCap_iff, mem_singleton_iff]
  exact ⟨fun h ↦ (sphereGeodesicDist_eq_zero_iff.mp
    (le_antisymm h (sphereGeodesicDist_nonneg x y))).symm, fun h ↦ by simp [h]⟩

/-- For strictly negative radius `r < 0`, `sphericalCap x r` is empty. -/
theorem sphericalCap_of_lt_zero {n : ℕ} (x : RoundSphere n) {r : ℝ} (hr : r < 0) :
    sphericalCap x r = ∅ := by
  ext y; simp only [mem_sphericalCap_iff, mem_empty_iff_false, iff_false, not_le]
  exact hr.trans_le (sphereGeodesicDist_nonneg x y)

/-- For `r ≤ 0`, `sphericalCap x r` equals `{x}` if `r = 0` and `∅` if `r < 0`. -/
theorem sphericalCap_of_le_zero {n : ℕ} (x : RoundSphere n) {r : ℝ} (hr : r ≤ 0) :
    sphericalCap x r = if r = 0 then {x} else ∅ := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp
  · simp [hlt.ne, sphericalCap_of_lt_zero x hlt]

/-- For `π ≤ r`, `sphericalCap x r` is the entire sphere. -/
theorem sphericalCap_eq_univ_of_pi_le {n : ℕ} (x : RoundSphere n) {r : ℝ} (hr : Real.pi ≤ r) :
    sphericalCap x r = Set.univ :=
  eq_univ_iff_forall.mpr fun y ↦ (sphereGeodesicDist_le_pi x y).trans hr

@[simp, grind =] theorem sphericalCap_pi {n : ℕ} (x : RoundSphere n) :
    sphericalCap x Real.pi = Set.univ := sphericalCap_eq_univ_of_pi_le x le_rfl

/-- Closed spherical caps are monotone in the radius `r`. -/
theorem sphericalCap_mono {n : ℕ} (x : RoundSphere n) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    sphericalCap x r₁ ⊆ sphericalCap x r₂ := fun _ hy ↦ hy.trans h

/-- Closed spherical caps are closed subsets of `RoundSphere n`. -/
theorem isClosed_sphericalCap {n : ℕ} (x : RoundSphere n) (r : ℝ) :
    IsClosed (sphericalCap x r) := isClosed_le (continuous_sphereGeodesicDist x) continuous_const

/-- Closed spherical caps are compact subsets of `RoundSphere n`. -/
theorem isCompact_sphericalCap {n : ℕ} (x : RoundSphere n) (r : ℝ) :
    IsCompact (sphericalCap x r) := by
  have : CompactSpace (RoundSphere n) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
  exact (isClosed_sphericalCap x r).isCompact

/-- Closed spherical caps are Borel measurable sets in `RoundSphere n`. -/
theorem measurableSet_sphericalCap {n : ℕ} (x : RoundSphere n) (r : ℝ) :
    MeasurableSet (sphericalCap x r) := (isClosed_sphericalCap x r).measurableSet

/-- Preimage of a spherical cap under an orthogonal sphere equivalence. -/
@[simp, grind =] theorem preimage_unitSphereEquiv_sphericalCap {n : ℕ}
    (e : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (x : RoundSphere n) (r : ℝ) :
    e.unitSphereEquiv ⁻¹' sphericalCap (e.unitSphereEquiv x) r = sphericalCap x r := by
  ext y; simp only [mem_preimage, mem_sphericalCap_iff, sphereGeodesicDist_unitSphereEquiv]

/-- Image of a spherical cap under an orthogonal sphere equivalence. -/
@[simp, grind =] theorem image_unitSphereEquiv_sphericalCap {n : ℕ}
    (e : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (x : RoundSphere n) (r : ℝ) :
    e.unitSphereEquiv '' sphericalCap x r = sphericalCap (e.unitSphereEquiv x) r := by
  rw [Equiv.image_eq_preimage_symm, LinearIsometryEquiv.unitSphereEquiv_symm]
  ext y; simp only [mem_preimage, mem_sphericalCap_iff]
  rw [← sphereGeodesicDist_unitSphereEquiv e x (e.symm.unitSphereEquiv y),
    ← LinearIsometryEquiv.unitSphereEquiv_symm, Equiv.apply_symm_apply]

/-- Clamped nonempty compact spherical cap $\overline{B}_{\mathbb{S}^{n+1}}(x, \max(r, 0))$. -/
@[expose] def sphereClosedCapCompact {n : ℕ} (x : RoundSphere n) (r : ℝ) :
    TopologicalSpace.NonemptyCompacts (RoundSphere n) :=
  ⟨⟨sphericalCap x (max r 0), isCompact_sphericalCap x (max r 0)⟩,
    ⟨x, self_mem_sphericalCap x (le_max_right r 0)⟩⟩

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphereClosedCapCompact`. -/
theorem sphereClosedCapCompact_def {n : ℕ} (x : RoundSphere n) (r : ℝ) :
    sphereClosedCapCompact x r =
      ⟨⟨sphericalCap x (max r 0), isCompact_sphericalCap x (max r 0)⟩,
        ⟨x, self_mem_sphericalCap x (le_max_right r 0)⟩⟩ := rfl

@[simp, grind =] theorem coe_sphereClosedCapCompact {n : ℕ} (x : RoundSphere n) (r : ℝ) :
    (sphereClosedCapCompact x r : Set (RoundSphere n)) = sphericalCap x (max r 0) := rfl

@[simp, grind =] theorem mem_sphereClosedCapCompact_iff {n : ℕ} {x y : RoundSphere n} {r : ℝ} :
    y ∈ sphereClosedCapCompact x r ↔ sphereGeodesicDist x y ≤ max r 0 := Iff.rfl

/-- For `0 ≤ r`, the carrier of `sphereClosedCapCompact x r` is `sphericalCap x r`. -/
theorem coe_sphereClosedCapCompact_of_nonneg {n : ℕ} (x : RoundSphere n) {r : ℝ} (hr : 0 ≤ r) :
    (sphereClosedCapCompact x r : Set (RoundSphere n)) = sphericalCap x r := by
  rw [coe_sphereClosedCapCompact, max_eq_left hr]

/-! ### 2. Spherical-Cap Probability Measure and Markov Kernel -/

private lemma isOpenPosMeasure_uniformSphereMeasure (n : ℕ) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))).IsOpenPosMeasure := by
  rw [uniformSphereMeasure_def]
  exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

/-- Every spherical cap of strictly positive radius has strictly positive uniform measure. -/
theorem uniformSphereMeasure_sphericalCap_pos {n : ℕ} (x : RoundSphere n) {r : ℝ} (hr : 0 < r) :
    0 < uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) (sphericalCap x r) := by
  have := isOpenPosMeasure_uniformSphereMeasure n
  let U : Set (RoundSphere n) := {y | sphereGeodesicDist x y < r}
  exact ((isOpen_lt (continuous_sphereGeodesicDist x) continuous_const).measure_pos
    (uniformSphereMeasure _) ⟨x, by simpa only [U, mem_ofPred_eq, sphereGeodesicDist_self] using hr⟩
    ).trans_le (measure_mono fun _ hy ↦ mem_sphericalCap_iff.mpr (le_of_lt hy))

/-- Spherical-cap probability measure $\Lambda(x, r, \cdot)$ on $\mathbb{S}^{n+1}$: $\delta_x$ for
$r \le 0$ and $\mu_{\mathbb{S}^{n+1}}(\cdot \mid \overline{B}_{\mathbb{S}^{n+1}}(x, r))$ for
$r > 0$. -/
@[expose] def sphericalCapMeasure (n : ℕ) (x : RoundSphere n) (r : ℝ) : Measure (RoundSphere n) :=
  if r ≤ 0 then Measure.dirac x
  else (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))))[|sphericalCap x r]

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphericalCapMeasure`. -/
theorem sphericalCapMeasure_def (n : ℕ) (x : RoundSphere n) (r : ℝ) :
    sphericalCapMeasure n x r =
      if r ≤ 0 then Measure.dirac x
      else (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))))[|sphericalCap x r] := rfl

/-- For `r ≤ 0`, `sphericalCapMeasure n x r` equals `Measure.dirac x`. -/
theorem sphericalCapMeasure_of_le_zero (n : ℕ) (x : RoundSphere n) {r : ℝ} (hr : r ≤ 0) :
    sphericalCapMeasure n x r = Measure.dirac x := by simp [sphericalCapMeasure_def, hr]

@[simp, grind =] theorem sphericalCapMeasure_zero (n : ℕ) (x : RoundSphere n) :
    sphericalCapMeasure n x 0 = Measure.dirac x := sphericalCapMeasure_of_le_zero n x le_rfl

/-- For `0 < r`, `sphericalCapMeasure n x r` is the uniform measure conditioned on the cap. -/
theorem sphericalCapMeasure_of_pos (n : ℕ) (x : RoundSphere n) {r : ℝ} (hr : 0 < r) :
    sphericalCapMeasure n x r =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))))[|sphericalCap x r] := by
  simp [sphericalCapMeasure_def, not_le.mpr hr]

/-- For `π ≤ r`, `sphericalCapMeasure n x r` equals `uniformSphereMeasure`. -/
theorem sphericalCapMeasure_of_pi_le (n : ℕ) (x : RoundSphere n) {r : ℝ} (hr : Real.pi ≤ r) :
    sphericalCapMeasure n x r = uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) := by
  rw [sphericalCapMeasure_of_pos n x (Real.pi_pos.trans_le hr),
    sphericalCap_eq_univ_of_pi_le x hr, cond_univ]

@[simp, grind =] theorem sphericalCapMeasure_pi (n : ℕ) (x : RoundSphere n) :
    sphericalCapMeasure n x Real.pi = uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) :=
  sphericalCapMeasure_of_pi_le n x le_rfl

/-- `sphericalCapMeasure n x r` is a probability measure for every center `x` and radius `r`. -/
instance isProbabilityMeasure_sphericalCapMeasure (n : ℕ) (x : RoundSphere n) (r : ℝ) :
    IsProbabilityMeasure (sphericalCapMeasure n x r) := by
  rw [sphericalCapMeasure_def]; split_ifs with hr
  · infer_instance
  · exact cond_isProbabilityMeasure (uniformSphereMeasure_sphericalCap_pos x (not_le.mp hr)).ne'

private lemma disjoint_ball_neg_sphericalCap_of_sq_le {n : ℕ} (x : RoundSphere n) {r δ : ℝ}
    (hr0 : 0 ≤ r) (hr : r < Real.pi) (hδ : δ ^ 2 ≤ 2 * (1 + Real.cos r)) :
    Disjoint (Metric.ball (-x) δ) (sphericalCap x r) := by
  rw [Set.disjoint_left]; intro y hy_ball hy_cap
  have hcos := Real.antitoneOn_cos (sphereGeodesicDist_mem_Icc x y) ⟨hr0, hr.le⟩ hy_cap
  have hdist_sq : δ ^ 2 ≤ dist y (-x) ^ 2 := by
    rw [dist_neg_sq_eq_two_mul_one_add_cos_sphereGeodesicDist]; linarith
  have hlt : dist y (-x) < δ := by simpa only [Metric.mem_ball, dist_comm] using hy_ball
  nlinarith [dist_nonneg (x := y) (y := -x)]

/-- Set-level antipodal ball avoidance: for `r < π`, some open ball around `-x` is disjoint from
`sphericalCap x r`. -/
theorem exists_disjoint_ball_neg_sphericalCap {n : ℕ} (x : RoundSphere n) {r : ℝ}
    (hr : r < Real.pi) :
    ∃ δ : ℝ, 0 < δ ∧ Disjoint (Metric.ball (-x) δ) (sphericalCap x r) := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact ⟨1, zero_lt_one, by rw [sphericalCap_of_lt_zero x hr0]; exact disjoint_empty _⟩
  · have hcos_gt : -1 < Real.cos r := by
      simpa only [Real.cos_pi] using Real.strictAntiOn_cos ⟨hr0, hr.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hr
    have hpos : 0 < 2 * (1 + Real.cos r) := by linarith
    exact ⟨Real.sqrt (2 * (1 + Real.cos r)), Real.sqrt_pos.mpr hpos,
      disjoint_ball_neg_sphericalCap_of_sq_le x hr0 hr (Real.sq_sqrt hpos.le).le⟩

/-- Antipodal open-ball avoidance: for `r < π`, some open ball around `-x` has zero mass under
`sphericalCapMeasure n x r`. -/
theorem exists_ball_neg_sphericalCapMeasure_eq_zero (n : ℕ) (x : RoundSphere n) {r : ℝ}
    (hr : r < Real.pi) :
    ∃ δ : ℝ, 0 < δ ∧ sphericalCapMeasure n x r (Metric.ball (-x) δ) = 0 := by
  rcases le_or_gt r 0 with hr0 | hr0
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [sphericalCapMeasure_of_le_zero n x hr0,
      Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet]
    have hnot : x ∉ Metric.ball (-x) 1 := fun hmem ↦ by
      have hsq : dist x (-x) ^ 2 = 4 := by
        rw [dist_neg_sq_eq_two_mul_one_add_cos_sphereGeodesicDist, sphereGeodesicDist_self,
          Real.cos_zero]; norm_num
      have hlt : dist x (-x) < 1 := by simpa only [Metric.mem_ball, dist_comm] using hmem
      nlinarith [dist_nonneg (x := x) (y := -x)]
    simp [hnot]
  · obtain ⟨δ, hδ_pos, hdisj⟩ := exists_disjoint_ball_neg_sphericalCap x hr
    refine ⟨δ, hδ_pos, ?_⟩
    rw [sphericalCapMeasure_of_pos n x hr0, cond_apply (measurableSet_sphericalCap x r),
      hdisj.symm.inter_eq, measure_empty, mul_zero]

private lemma map_unitSphereEquiv_uniformSphereMeasure {n : ℕ}
    (e : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2))) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))).map e.unitSphereEquiv =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) := by
  have hfun : (⇑e.unitSphereEquiv : RoundSphere n → RoundSphere n) =
      Subtype.map e (fun z hz ↦ by simpa using hz) :=
    funext fun z ↦ Subtype.ext (LinearIsometryEquiv.coe_unitSphereEquiv_apply e z)
  rw [hfun]; exact e.map_uniformSphereMeasure

/-- `O(n + 2)`-equivariance of `sphericalCapMeasure`. -/
theorem map_unitSphereEquiv_sphericalCapMeasure (n : ℕ)
    (e : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (x : RoundSphere n) (r : ℝ) :
    (sphericalCapMeasure n x r).map (LinearIsometryEquiv.unitSphereEquiv e) =
      sphericalCapMeasure n (LinearIsometryEquiv.unitSphereEquiv e x) r := by
  have hmeas := (LinearIsometryEquiv.isometry_unitSphereEquiv e).continuous.measurable
  rcases le_or_gt r 0 with hr | hr
  · rw [sphericalCapMeasure_of_le_zero n x hr, sphericalCapMeasure_of_le_zero n _ hr]
    exact Measure.ext fun B hB ↦ by simp [Measure.dirac_apply' _ hB]
  · rw [sphericalCapMeasure_of_pos n x hr, sphericalCapMeasure_of_pos n _ hr]
    have hpre : ∀ S : Set (RoundSphere n), MeasurableSet S →
        uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) (e.unitSphereEquiv ⁻¹' S) =
          uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) S := fun S hS ↦ by
      rw [← Measure.map_apply hmeas hS, map_unitSphereEquiv_uniformSphereMeasure e]
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply hmeas hB, cond_apply (measurableSet_sphericalCap x r),
      cond_apply (measurableSet_sphericalCap _ r), ← preimage_unitSphereEquiv_sphericalCap e x r,
      ← preimage_inter, hpre _ (measurableSet_sphericalCap _ r),
      hpre _ ((measurableSet_sphericalCap _ r).inter hB)]

/-- Borel measurability of `r ↦ sphericalCapMeasure n x r`. -/
theorem measurable_sphericalCapMeasure (n : ℕ) (x : RoundSphere n) :
    Measurable (sphericalCapMeasure n x) := by
  refine Measure.measurable_of_measurable_coe _ fun A _ ↦ ?_
  have hcap : Monotone fun r : ℝ ↦
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) (sphericalCap x r) :=
    fun _ _ h ↦ measure_mono (sphericalCap_mono x h)
  have hinter : Monotone fun r : ℝ ↦
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) (sphericalCap x r ∩ A) :=
    fun _ _ h ↦ measure_mono (inter_subset_inter_left A (sphericalCap_mono x h))
  have hite : Measurable fun r : ℝ ↦
      if r ≤ 0 then Measure.dirac x A
      else (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) (sphericalCap x r))⁻¹ *
        uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) (sphericalCap x r ∩ A) :=
    Measurable.ite measurableSet_Iic measurable_const ((hcap.measurable.inv).mul hinter.measurable)
  convert hite using 1; ext r
  by_cases hr : r ≤ 0 <;>
    simp [sphericalCapMeasure_def, hr, cond_apply (measurableSet_sphericalCap x r)]

/-- The spherical-cap Markov kernel sending `r` to `sphericalCapMeasure n x r`. -/
@[expose] def sphericalCapKernel (n : ℕ) (x : RoundSphere n) : Kernel ℝ (RoundSphere n) :=
  ⟨sphericalCapMeasure n x, measurable_sphericalCapMeasure n x⟩

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphericalCapKernel`. -/
theorem sphericalCapKernel_def (n : ℕ) (x : RoundSphere n) :
    sphericalCapKernel n x = ⟨sphericalCapMeasure n x, measurable_sphericalCapMeasure n x⟩ := rfl

@[simp, grind =] theorem sphericalCapKernel_apply (n : ℕ) (x : RoundSphere n) (r : ℝ) :
    sphericalCapKernel n x r = sphericalCapMeasure n x r := rfl

/-- `sphericalCapKernel n x` is a Markov kernel. -/
instance isMarkovKernel_sphericalCapKernel (n : ℕ) (x : RoundSphere n) :
    IsMarkovKernel (sphericalCapKernel n x) :=
  ⟨fun r ↦ by rw [sphericalCapKernel_apply]; infer_instance⟩

/-! ### 3. Inward Geodesic Unit Normal, Gradient Identity, and Radial Cap Drift -/

/-- Inward geodesic unit normal
$N(x, y) = \|x - \langle x, y \rangle y\|^{-1}(x - \langle x, y \rangle y)$ pointing toward `x`. -/
@[expose] def sphereUnitNormal {n : ℕ} (x y : RoundSphere n) : EuclideanSpace ℝ (Fin (n + 2)) :=
  let v : EuclideanSpace ℝ (Fin (n + 2)) :=
    (x : EuclideanSpace ℝ (Fin (n + 2))) -
      ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫ •
        (y : EuclideanSpace ℝ (Fin (n + 2)))
  ‖v‖⁻¹ • v

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphereUnitNormal`. -/
theorem sphereUnitNormal_def {n : ℕ} (x y : RoundSphere n) :
    sphereUnitNormal x y =
      ‖(x : EuclideanSpace ℝ (Fin (n + 2))) -
        ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫ •
          (y : EuclideanSpace ℝ (Fin (n + 2)))‖⁻¹ •
      ((x : EuclideanSpace ℝ (Fin (n + 2))) -
        ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫ •
          (y : EuclideanSpace ℝ (Fin (n + 2)))) := rfl

/-- Tangency of `sphereUnitNormal`: $\langle y, N(x, y) \rangle = 0$ for all `x, y`. -/
@[simp, grind =] theorem inner_sphereUnitNormal_self {n : ℕ} (x y : RoundSphere n) :
    ⟪(y : EuclideanSpace ℝ (Fin (n + 2))), sphereUnitNormal x y⟫ = 0 := by
  rw [sphereUnitNormal_def, inner_smul_right, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y, one_pow, mul_one, real_inner_comm,
    sub_self, mul_zero]

@[simp, grind =] theorem sphereUnitNormal_self {n : ℕ} (x : RoundSphere n) :
    sphereUnitNormal x x = 0 := by
  rw [sphereUnitNormal_def, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
    one_smul, sub_self, smul_zero]

@[simp, grind =] theorem sphereUnitNormal_neg {n : ℕ} (x : RoundSphere n) :
    sphereUnitNormal x (-x) = 0 := by
  rw [sphereUnitNormal_def, coe_neg_sphere, inner_neg_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere x, one_pow, smul_neg, neg_smul, one_smul, neg_neg, sub_self, smul_zero]

private lemma norm_sq_tangentProj {n : ℕ} (x y : RoundSphere n) :
    ‖(x : EuclideanSpace ℝ (Fin (n + 2))) -
      ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫ •
        (y : EuclideanSpace ℝ (Fin (n + 2)))‖ ^ 2 =
      1 - ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere x,
    norm_eq_of_mem_sphere y, inner_smul_right, mul_pow, sq_abs]; ring

private lemma inner_coe_mem_Ioo_of_ne {n : ℕ} {x y : RoundSphere n}
    (hyx : y ≠ x) (hy_neg : y ≠ -x) :
    ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫ ∈
      Set.Ioo (-1 : ℝ) 1 := by
  have hmem := inner_coe_mem_Icc x y
  refine ⟨lt_of_le_of_ne hmem.1 fun h ↦ hy_neg ?_, lt_of_le_of_ne hmem.2 fun h ↦ hyx ?_⟩
  · exact sphereGeodesicDist_eq_pi_iff.mp (by rw [sphereGeodesicDist_def, ← h, Real.arccos_neg_one])
  · exact (sphereGeodesicDist_eq_zero_iff.mp
      (by rw [sphereGeodesicDist_def, h, Real.arccos_one])).symm

/-- Away from the poles `±x`, `sphereUnitNormal x y` has unit Euclidean norm. -/
theorem norm_sphereUnitNormal {n : ℕ} {x y : RoundSphere n} (hyx : y ≠ x) (hy_neg : y ≠ -x) :
    ‖sphereUnitNormal x y‖ = 1 := by
  have hioo := inner_coe_mem_Ioo_of_ne hyx hy_neg
  set v : EuclideanSpace ℝ (Fin (n + 2)) :=
    (x : EuclideanSpace ℝ (Fin (n + 2))) -
      ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫ •
        (y : EuclideanSpace ℝ (Fin (n + 2)))
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hsq := norm_sq_tangentProj x y; change ‖v‖ ^ 2 = _ at hsq
    rw [hv0, norm_zero, zero_pow two_ne_zero] at hsq; nlinarith [hioo.1, hioo.2]
  rw [sphereUnitNormal_def]; change ‖‖v‖⁻¹ • v‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]

/-- Inner product of `sphereUnitNormal x y` with `x` equals $\sin\rho(x, y)$. -/
theorem inner_sphereUnitNormal_base {n : ℕ} (x y : RoundSphere n) :
    ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), sphereUnitNormal x y⟫ =
      Real.sin (sphereGeodesicDist x y) := by
  set v : EuclideanSpace ℝ (Fin (n + 2)) :=
    (x : EuclideanSpace ℝ (Fin (n + 2))) -
      ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫ •
        (y : EuclideanSpace ℝ (Fin (n + 2)))
  have hnorm_v : ‖v‖ = Real.sin (sphereGeodesicDist x y) := by
    rw [sin_sphereGeodesicDist, ← Real.sqrt_sq (norm_nonneg v)]
    exact congrArg Real.sqrt (norm_sq_tangentProj x y)
  rw [sphereUnitNormal_def]; change ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), ‖v‖⁻¹ • v⟫ = _
  rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere x, one_pow, ← pow_two, ← norm_sq_tangentProj x y]
  change ‖v‖⁻¹ * ‖v‖ ^ 2 = _; rw [pow_two, ← mul_assoc]
  by_cases hv : ‖v‖ = 0
  · simp [hv, ← hnorm_v]
  · rw [inv_mul_cancel₀ hv, one_mul, hnorm_v]

/-- `O(n + 2)`-equivariance of `sphereUnitNormal`. -/
@[simp, grind =]
theorem sphereUnitNormal_unitSphereEquiv {n : ℕ}
    (e : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (x y : RoundSphere n) :
    sphereUnitNormal (e.unitSphereEquiv x) (e.unitSphereEquiv y) = e (sphereUnitNormal x y) := by
  have hv : (e.unitSphereEquiv x : EuclideanSpace ℝ (Fin (n + 2))) -
      ⟪(e.unitSphereEquiv x : EuclideanSpace ℝ (Fin (n + 2))),
        (e.unitSphereEquiv y : EuclideanSpace ℝ (Fin (n + 2)))⟫ •
        (e.unitSphereEquiv y : EuclideanSpace ℝ (Fin (n + 2))) =
      e ((x : EuclideanSpace ℝ (Fin (n + 2))) -
        ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫ •
          (y : EuclideanSpace ℝ (Fin (n + 2)))) := by simp [map_sub, map_smul, e.inner_map_map]
  rw [sphereUnitNormal_def, sphereUnitNormal_def, hv, e.norm_map, map_smul]

/-- Away from `±x`, `sphereUnitNormal x y` equals the ambient image of the negative Riemannian
gradient $-\nabla_{\mathbb{S}^{n+1}} \rho(x, \cdot)(y)$. -/
theorem mvfderiv_coe_neg_mgradient_sphereGeodesicDist {n : ℕ} {x y : RoundSphere n}
    (hyx : y ≠ x) (hy_neg : y ≠ -x) :
    mvfderiv (𝓡 (n + 1)) ((↑) : RoundSphere n → EuclideanSpace ℝ (Fin (n + 2))) y
        (-TauCeti.Manifold.mgradient (𝓡 (n + 1)) (sphereGeodesicDist x) y) =
      sphereUnitNormal x y := by
  set h : RoundSphere n → ℝ :=
    fun q ↦ ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (q : EuclideanSpace ℝ (Fin (n + 2)))⟫
  have hc := inner_coe_mem_Ioo_of_ne hyx hy_neg
  have hh_diff : MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ) h y := by
    have heq : h = innerSL ℝ (x : EuclideanSpace ℝ (Fin (n + 2))) ∘
        ((↑) : RoundSphere n → EuclideanSpace ℝ (Fin (n + 2))) :=
      funext fun q ↦ (innerSL_apply_apply ℝ _ _).symm
    rw [heq]
    exact ((innerSL ℝ (x : EuclideanSpace ℝ (Fin (n + 2)))).contDiff.contMDiff.comp
      (contMDiff_coe_sphere (m := 1)) y).mdifferentiableAt one_ne_zero
  have harc := Real.hasDerivAt_arccos hc.1.ne' hc.2.ne
  have hgrad_eq : TauCeti.Manifold.mgradient (𝓡 (n + 1)) (sphereGeodesicDist x) y =
      (-(Real.sqrt (1 - h y ^ 2))⁻¹) • TauCeti.Manifold.mgradient (𝓡 (n + 1)) h y := by
    refine (TauCeti.Manifold.eq_mgradient_iff.mpr fun w ↦ ?_).symm
    have hcomp : sphereGeodesicDist x = Real.arccos ∘ h := rfl
    rw [real_inner_smul_left, TauCeti.Manifold.inner_mgradient, hcomp,
      TauCeti.mvfderiv_scalar_comp hh_diff harc.differentiableAt, harc.deriv,
      smul_apply, smul_eq_mul, one_div]
  have hnorm_v : ‖(x : EuclideanSpace ℝ (Fin (n + 2))) -
      h y • (y : EuclideanSpace ℝ (Fin (n + 2)))‖ = Real.sqrt (1 - h y ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_tangentProj x y]
  rw [hgrad_eq, neg_smul, neg_neg, ContinuousLinearMap.map_smul,
    TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere, ← hnorm_v]; rfl

/-- Equivalent `sphereTangentEquiv` formulation of the geodesic-normal gradient identity. -/
theorem coe_sphereTangentEquiv_neg_mgradient_sphereGeodesicDist {n : ℕ} {x y : RoundSphere n}
    (hyx : y ≠ x) (hy_neg : y ≠ -x) :
    (TauCeti.sphereTangentEquiv y
        (-TauCeti.Manifold.mgradient (𝓡 (n + 1)) (sphereGeodesicDist x) y) :
      EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal x y := by
  rw [TauCeti.coe_sphereTangentEquiv_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    mvfderiv_coe_neg_mgradient_sphereGeodesicDist hyx hy_neg]

/-- The sine-power integral $I_n(r) = \int_0^r \sin^n u\,\mathrm{d}u$. -/
@[expose] def sinPowIntegral (n : ℕ) (r : ℝ) : ℝ := ∫ u in (0 : ℝ)..r, Real.sin u ^ n

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sinPowIntegral`. -/
theorem sinPowIntegral_def (n : ℕ) (r : ℝ) :
    sinPowIntegral n r = ∫ u in (0 : ℝ)..r, Real.sin u ^ n := rfl

@[simp, grind =]
theorem sinPowIntegral_zero (n : ℕ) : sinPowIntegral n 0 = 0 := by simp [sinPowIntegral_def]

/-- At `n = 0`, `sinPowIntegral 0 r = r` for all `r : ℝ`. -/
theorem sinPowIntegral_zero_dim (r : ℝ) : sinPowIntegral 0 r = r := by simp [sinPowIntegral_def]

/-- Derivative of `sinPowIntegral n` at `r` is `Real.sin r ^ n`. -/
theorem hasDerivAt_sinPowIntegral (n : ℕ) (r : ℝ) :
    HasDerivAt (sinPowIntegral n) (Real.sin r ^ n) r := by
  have hcont : Continuous (fun u : ℝ ↦ Real.sin u ^ n) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 r)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 r)) hcont.continuousAt

/-- Strict positivity of `sinPowIntegral n r` on `(0, π]`. -/
theorem sinPowIntegral_pos (n : ℕ) {r : ℝ} (hr0 : 0 < r) (hrpi : r ≤ Real.pi) :
    0 < sinPowIntegral n r := by
  have hcont : Continuous (fun u : ℝ ↦ Real.sin u ^ n) := by fun_prop
  rw [sinPowIntegral_def,
    intervalIntegral.integral_pos_iff_support_of_nonneg_ae' _ (hcont.intervalIntegrable 0 r)]
  · refine ⟨hr0, (Real.volume_Ioo ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hr0)).trans_le
      (measure_mono fun u hu ↦ ⟨?_, hu.1, hu.2.le⟩)⟩
    exact pow_ne_zero n (Real.sin_pos_of_pos_of_lt_pi hu.1 (hu.2.trans_le hrpi)).ne'
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall fun u hu ↦ ?_
    rw [Set.uIoc_of_le hr0.le] at hu
    exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (hu.2.trans hrpi)) n

/-- Nonnegativity of `sinPowIntegral n r` on `[0, π]`. -/
theorem sinPowIntegral_nonneg (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    0 ≤ sinPowIntegral n r := by
  rcases eq_or_lt_of_le hr0 with rfl | hpos
  · simp
  · exact (sinPowIntegral_pos n hpos hrpi).le

/-- Spherical radial cap drift $b_n(r) = \frac{2\sin^n r}{I_n(r)} - n\frac{\cos r}{\sin r}$. -/
@[expose] def sphericalCapDrift (n : ℕ) (r : ℝ) : ℝ :=
  2 * Real.sin r ^ n / sinPowIntegral n r - (n : ℝ) * (Real.cos r / Real.sin r)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphericalCapDrift`. -/
theorem sphericalCapDrift_def (n : ℕ) (r : ℝ) :
    sphericalCapDrift n r =
      2 * Real.sin r ^ n / sinPowIntegral n r - (n : ℝ) * (Real.cos r / Real.sin r) := rfl

/-- At `n = 0`, `sphericalCapDrift 0 r = 2 / r`. -/
theorem sphericalCapDrift_zero_dim (r : ℝ) : sphericalCapDrift 0 r = 2 / r := by
  simp [sphericalCapDrift_def, sinPowIntegral_zero_dim]

/-! ### 4. Hausdorff Regularity of Spherical Caps -/

private lemma exists_ortho_unit_roundSphere {n : ℕ} (x : RoundSphere n) :
    ∃ u : RoundSphere n,
      ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (u : EuclideanSpace ℝ (Fin (n + 2)))⟫ = 0 := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin (n + 2)))‖ = 1 := norm_eq_of_mem_sphere x
  have hdim : 0 < Module.finrank ℝ (Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin (n + 2)))})ᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin (n + 2)))})
    have hspan :
        Module.finrank ℝ (Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin (n + 2)))}) = 1 :=
      finrank_span_singleton (by intro h; rw [h, norm_zero] at hx; norm_num at hx)
    rw [hspan, finrank_euclideanSpace_fin] at hsum; omega
  have : Nontrivial (Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin (n + 2)))})ᗮ :=
    Module.nontrivial_of_finrank_pos hdim
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : (Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin (n + 2)))})ᗮ)
  have hv_norm : ‖(v : EuclideanSpace ℝ (Fin (n + 2)))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (by simpa using hv_ne)
  refine ⟨⟨‖(v : EuclideanSpace ℝ (Fin (n + 2)))‖⁻¹ • (v : EuclideanSpace ℝ (Fin (n + 2))), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hv_norm]⟩, ?_⟩
  simp [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2]

private lemma exists_greatCircle_eq {n : ℕ} (x z : RoundSphere n) :
    ∃ (u : RoundSphere n)
      (hxu : ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (u : EuclideanSpace ℝ (Fin (n + 2)))⟫ = 0),
      TauCeti.greatCircle x u hxu (sphereGeodesicDist x z) = z := by
  by_cases hpole : z = x ∨ z = -x
  · obtain ⟨u, hxu⟩ := exists_ortho_unit_roundSphere x
    refine ⟨u, hxu, ?_⟩
    rcases hpole with rfl | rfl
    · simp
    · rw [sphereGeodesicDist_neg_right]; ext1; simp
  · push Not at hpole
    have hc := inner_coe_mem_Ioo_of_ne hpole.1 hpole.2
    set c : ℝ := ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (z : EuclideanSpace ℝ (Fin (n + 2)))⟫
    set w : EuclideanSpace ℝ (Fin (n + 2)) :=
      (z : EuclideanSpace ℝ (Fin (n + 2))) - c • (x : EuclideanSpace ℝ (Fin (n + 2)))
    have hxw : ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), w⟫ = 0 := by
      simp [w, inner_sub_right, inner_smul_right, norm_eq_of_mem_sphere x, c]
    have hw_sq : ‖w‖ ^ 2 = 1 - c ^ 2 := by
      have hcomm : ⟪(z : EuclideanSpace ℝ (Fin (n + 2))), (x : EuclideanSpace ℝ (Fin (n + 2)))⟫ =
          c := real_inner_comm _ _
      simpa only [w, hcomm] using norm_sq_tangentProj z x
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hw_sq; nlinarith [hc.1, hc.2]
    let u : RoundSphere n := ⟨‖w‖⁻¹ • w, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hw_pos.ne']⟩
    refine ⟨u, by simp [u, inner_smul_right, hxw], Subtype.ext ?_⟩
    rw [TauCeti.coe_greatCircle_apply, cos_sphereGeodesicDist, sin_sphereGeodesicDist]
    change c • (x : EuclideanSpace ℝ (Fin (n + 2))) +
        Real.sqrt (1 - c ^ 2) • (‖w‖⁻¹ • w) = (z : EuclideanSpace ℝ (Fin (n + 2)))
    rw [← hw_sq, Real.sqrt_sq hw_pos.le, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
    dsimp only [w]; abel

/-- Every geodesic distance `r ∈ [0, π]` from `x : RoundSphere n` is attained on `RoundSphere n`.
-/
theorem exists_sphereGeodesicDist_eq {n : ℕ} (x : RoundSphere n) {r : ℝ}
    (hr : r ∈ Set.Icc 0 Real.pi) :
    ∃ y : RoundSphere n, sphereGeodesicDist x y = r := by
  obtain ⟨u, hxu⟩ := exists_ortho_unit_roundSphere x
  exact ⟨TauCeti.greatCircle x u hxu r, by
    rw [sphereGeodesicDist_def, real_inner_comm, TauCeti.inner_greatCircle_left,
      Real.arccos_cos hr.1 hr.2]⟩

/-- On `[0, π]`, the supremum of `sphereGeodesicDist x` over `sphericalCap x r` equals `r`. -/
theorem sSup_image_sphereGeodesicDist_sphericalCap {n : ℕ} (x : RoundSphere n) {r : ℝ}
    (hr : r ∈ Set.Icc 0 Real.pi) :
    sSup (sphereGeodesicDist x '' sphericalCap x r) = r := by
  obtain ⟨y₀, hy₀⟩ := exists_sphereGeodesicDist_eq x hr
  have hy₀_mem : y₀ ∈ sphericalCap x r := by rw [mem_sphericalCap_iff, hy₀]
  exact le_antisymm
    (csSup_le ⟨r, ⟨y₀, hy₀_mem, hy₀⟩⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hy))
    (le_csSup ⟨r, by rintro _ ⟨y, hy, rfl⟩; exact hy⟩ ⟨y₀, hy₀_mem, hy₀⟩)

/-- On `[0, π]`, the closed spherical cap `r ↦ sphericalCap x r` is strictly increasing. -/
theorem strictMonoOn_sphericalCap {n : ℕ} (x : RoundSphere n) :
    StrictMonoOn (sphericalCap x) (Set.Icc 0 Real.pi) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  refine LE.le.ssubset_of_ne (sphericalCap_mono x hlt.le) fun heq ↦ hlt.ne ?_
  have hsup := congrArg (fun S ↦ sSup (sphereGeodesicDist x '' S)) heq
  rwa [sSup_image_sphereGeodesicDist_sphericalCap x hr₁,
    sSup_image_sphereGeodesicDist_sphericalCap x hr₂] at hsup

/-- On `[0, π]`, `r ↦ sphericalCap x r` is injective. -/
theorem injOn_sphericalCap {n : ℕ} (x : RoundSphere n) :
    Set.InjOn (sphericalCap x) (Set.Icc 0 Real.pi) := (strictMonoOn_sphericalCap x).injOn

/-- On `[0, π]`, `r ↦ sphereClosedCapCompact x r` is injective. -/
theorem injOn_sphereClosedCapCompact {n : ℕ} (x : RoundSphere n) :
    Set.InjOn (sphereClosedCapCompact x) (Set.Icc 0 Real.pi) := by
  intro r₁ hr₁ r₂ hr₂ heq
  have hset := congrArg (SetLike.coe : NonemptyCompacts (RoundSphere n) → Set (RoundSphere n)) heq
  rw [coe_sphereClosedCapCompact_of_nonneg x hr₁.1,
    coe_sphereClosedCapCompact_of_nonneg x hr₂.1] at hset
  exact injOn_sphericalCap x hr₁ hr₂ hset

private lemma hausdorffDist_sphericalCap_le_of_le {n : ℕ} (x : RoundSphere n) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (h12 : s₁ ≤ s₂) (hs₂ : s₂ ≤ Real.pi) :
    Metric.hausdorffDist (sphericalCap x s₁) (sphericalCap x s₂) ≤ s₂ - s₁ := by
  refine Metric.hausdorffDist_le_of_mem_dist (sub_nonneg.mpr h12)
    (fun y hy ↦ ⟨y, sphericalCap_mono x h12 hy, by simp [sub_nonneg.mpr h12]⟩) fun z hz ↦ ?_
  rcases le_or_gt (sphereGeodesicDist x z) s₁ with hle | hgt
  · exact ⟨z, hle, by simp [sub_nonneg.mpr h12]⟩
  · obtain ⟨u, hxu, hγz⟩ := exists_greatCircle_eq x z
    refine ⟨TauCeti.greatCircle x u hxu s₁, ?_, ?_⟩
    · rw [mem_sphericalCap_iff, sphereGeodesicDist_def, real_inner_comm,
        TauCeti.inner_greatCircle_left, Real.arccos_cos hs₁ (h12.trans hs₂)]
    · rw [← hγz, TauCeti.dist_greatCircle]
      have hsin_le : |Real.sin ((sphereGeodesicDist x z - s₁) / 2)| ≤
          (sphereGeodesicDist x z - s₁) / 2 :=
        Real.abs_sin_le_abs.trans_eq (abs_of_pos (by linarith))
      have hz_le : sphereGeodesicDist x z ≤ s₂ := hz
      linarith

/-- Global `1`-Lipschitz Hausdorff bound for clamped spherical caps:
$d_{\mathrm{H}}(\overline{B}(x, \max(r_1, 0)), \overline{B}(x, \max(r_2, 0))) \le |r_1 - r_2|$. -/
theorem dist_sphereClosedCapCompact_le {n : ℕ} (x : RoundSphere n) (r₁ r₂ : ℝ) :
    dist (sphereClosedCapCompact x r₁) (sphereClosedCapCompact x r₂) ≤ |r₁ - r₂| := by
  let clamp : ℝ → ℝ := fun r ↦ min (max r 0) Real.pi
  have hcap_clamp : ∀ r : ℝ, sphericalCap x (max r 0) = sphericalCap x (clamp r) := fun r ↦ by
    dsimp only [clamp]; rcases le_or_gt (max r 0) Real.pi with hle | hgt
    · rw [min_eq_left hle]
    · rw [min_eq_right hgt.le, sphericalCap_eq_univ_of_pi_le x hgt.le, sphericalCap_pi]
  have hclamp_mem : ∀ r : ℝ, clamp r ∈ Set.Icc 0 Real.pi := fun r ↦
    ⟨le_min (le_max_right r 0) Real.pi_pos.le, min_le_right _ _⟩
  have hclamp_lip : |clamp r₁ - clamp r₂| ≤ |r₁ - r₂| := by
    dsimp only [clamp]; simp only [min_def, max_def]
    split_ifs <;>
      (rw [abs_le]; constructor <;> linarith [le_abs_self (r₁ - r₂), neg_le_abs (r₁ - r₂)])
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, coe_sphereClosedCapCompact,
    coe_sphereClosedCapCompact, hcap_clamp r₁, hcap_clamp r₂]
  rcases le_total (clamp r₁) (clamp r₂) with hle | hle
  · refine (hausdorffDist_sphericalCap_le_of_le x (hclamp_mem r₁).1 hle (hclamp_mem r₂).2).trans ?_
    rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hclamp_lip
  · rw [Metric.hausdorffDist_comm]
    refine (hausdorffDist_sphericalCap_le_of_le x (hclamp_mem r₂).1 hle (hclamp_mem r₁).2).trans ?_
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hclamp_lip

/-- `r ↦ sphereClosedCapCompact x r` is globally `1`-Lipschitz in the Hausdorff metric. -/
theorem lipschitzWith_sphereClosedCapCompact {n : ℕ} (x : RoundSphere n) :
    LipschitzWith 1 (sphereClosedCapCompact x) :=
  LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
      dist_sphereClosedCapCompact_le x r₁ r₂

/-! ### 5. Polar-Slice Disintegration and Exact Cap Volume -/

private lemma sinPowIntegral_pi_eq_integral_cos_pow (n : ℕ) :
    sinPowIntegral n Real.pi = ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ n := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun s ↦ Real.cos s ^ n) (Real.pi / 2)
    (a := 0) (b := Real.pi)
  rw [sub_zero, show Real.pi / 2 - Real.pi = -Real.pi / 2 by ring] at hsub
  rw [sinPowIntegral_def, ← hsub]; simp_rw [Real.cos_pi_div_two_sub]

private lemma exists_unitSphereEquiv_eq {n : ℕ} (x y : RoundSphere n) :
    ∃ e : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)),
      e.unitSphereEquiv x = y :=
  MulAction.exists_smul_eq
    (EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2))) x y

private def polarSliceDensity (n : ℕ) (θ : ℝ) : ℝ :=
  (Set.Icc (0 : ℝ) Real.pi).indicator (fun u ↦ (sinPowIntegral n Real.pi)⁻¹ * Real.sin u ^ n) θ

private lemma polarSliceDensity_nonneg (n : ℕ) (θ : ℝ) : 0 ≤ polarSliceDensity n θ := by
  dsimp only [polarSliceDensity]
  by_cases hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi
  · simp only [hθ, indicator_of_mem]
    exact mul_nonneg (inv_nonneg.mpr (sinPowIntegral_pos n Real.pi_pos le_rfl).le)
      (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) n)
  · simp [hθ]

private lemma measurable_polarSliceDensity (n : ℕ) : Measurable (polarSliceDensity n) :=
  ((continuous_const.mul (Real.continuous_sin.pow n)).measurable).indicator measurableSet_Icc

/-- Pushforward law of `sphereGeodesicDist x` under `uniformSphereMeasure`: Lebesgue density
$\theta \mapsto I_n(\pi)^{-1} \sin^n\theta\,\mathbf{1}_{[0, \pi]}(\theta)$. -/
theorem map_sphereGeodesicDist_uniformSphereMeasure (n : ℕ) (x : RoundSphere n) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))).map (sphereGeodesicDist x) =
      volume.withDensity (fun θ ↦ ENNReal.ofReal
        ((Set.Icc (0 : ℝ) Real.pi).indicator
          (fun u ↦ (sinPowIntegral n Real.pi)⁻¹ * Real.sin u ^ n) θ)) := by
  let eLast : RoundSphere n := ⟨EuclideanSpace.single (Fin.last (n + 1)) 1, by simp⟩
  obtain ⟨e, he⟩ := exists_unitSphereEquiv_eq eLast x
  have hred : (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))).map (sphereGeodesicDist x) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))).map (sphereGeodesicDist eLast) := by
    rw [← he]; nth_rw 1 [← map_unitSphereEquiv_uniformSphereMeasure e]
    rw [Measure.map_map (continuous_sphereGeodesicDist _).measurable
      (LinearIsometryEquiv.isometry_unitSphereEquiv e).continuous.measurable]
    congr 1; ext y; exact sphereGeodesicDist_unitSphereEquiv e eLast y
  rw [hred]
  change (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))).map (sphereGeodesicDist eLast) =
      volume.withDensity (fun θ ↦ ENNReal.ofReal (polarSliceDensity n θ))
  have hwd_fin : IsFiniteMeasure
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (polarSliceDensity n θ))) := by
    refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hcont : Continuous (fun u : ℝ ↦ (sinPowIntegral n Real.pi)⁻¹ * Real.sin u ^ n) := by
      fun_prop
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (polarSliceDensity_nonneg n))).mp
      (hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc).2
  refine Measure.ext fun A hA ↦ ?_
  have hlhs_fin : ((uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))).map
      (sphereGeodesicDist eLast)) A ≠ ⊤ := measure_ne_top _ _
  have hrhs_fin : (volume.withDensity (fun θ ↦ ENNReal.ofReal (polarSliceDensity n θ))) A ≠ ⊤ :=
    measure_ne_top _ _
  have hlhs : (((uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))).map
      (sphereGeodesicDist eLast)) A).toReal =
      (sinPowIntegral n Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, A.indicator (fun _ ↦ (1 : ℝ)) θ * Real.sin θ ^ n := by
    have hpre_meas := (continuous_sphereGeodesicDist eLast).measurable hA
    rw [Measure.map_apply (continuous_sphereGeodesicDist eLast).measurable hA,
      ← measureReal_def, ← integral_indicator_one hpre_meas, uniformSphereMeasure_def]
    have hφ_iv : IntervalIntegrable
        (fun s : ℝ ↦ Real.cos s ^ n * A.indicator (fun _ ↦ (1 : ℝ)) (Real.pi / 2 - s))
        volume (-Real.pi / 2) (Real.pi / 2) := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mpr
        (IntegrableOn.of_bound measure_Ioc_lt_top
          (((Real.continuous_cos.pow n).measurable.mul
            ((measurable_const.indicator hA).comp
              (measurable_const.sub measurable_id))).aestronglyMeasurable) 1 ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      rw [Real.norm_eq_abs, abs_mul]
      have hc1 : |Real.cos s ^ n| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one s)
      have ha1 : |A.indicator (fun _ ↦ (1 : ℝ)) (Real.pi / 2 - s)| ≤ 1 := by
        by_cases hmem : Real.pi / 2 - s ∈ A <;> simp [hmem]
      exact (mul_le_mul hc1 ha1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hcomp := MeasureTheory.integral_toSphere_fin_succ_comp n
      (g := (sphereGeodesicDist eLast ⁻¹' A).indicator (1 : RoundSphere n → ℝ))
      (f := fun _ ↦ (1 : ℝ))
      (φ := fun s ↦ A.indicator (fun _ ↦ (1 : ℝ)) (Real.pi / 2 - s))
      (measurable_const.indicator hpre_meas).aestronglyMeasurable (integrable_const 1) hφ_iv
      fun η s hs ↦ by
        have hdist : sphereGeodesicDist eLast (MeasureTheory.sphereSlice η s) =
            Real.pi / 2 - s := by
          rw [sphereGeodesicDist_def]
          have hin : ⟪(eLast : EuclideanSpace ℝ (Fin (n + 2))),
              (MeasureTheory.sphereSlice η s : EuclideanSpace ℝ (Fin (n + 2)))⟫ = Real.sin s := by
            simp [eLast, EuclideanSpace.inner_single_left]
          rw [hin, ← Real.cos_pi_div_two_sub,
            Real.arccos_cos (by linarith [hs.2]) (by linarith [hs.1])]
        by_cases hmem : Real.pi / 2 - s ∈ A <;>
          simp [Set.indicator, Set.mem_preimage, hdist, hmem]
    have hc₁_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real Set.univ :=
      ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
        (measure_ne_top _ _)
    have hI_pos : 0 < sinPowIntegral n Real.pi := sinPowIntegral_pos n Real.pi_pos le_rfl
    have htoReal_inv : (((volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere
        Set.univ)⁻¹).toReal =
        (sinPowIntegral n Real.pi *
          (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real Set.univ)⁻¹ := by
      rw [ENNReal.toReal_inv, ← measureReal_def, MeasureTheory.toSphere_real_univ_fin_succ n,
        ← sinPowIntegral_pi_eq_integral_cos_pow]
    rw [integral_smul_measure, smul_eq_mul, htoReal_inv, hcomp, integral_const, smul_eq_mul,
      mul_one]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun s ↦ Real.cos s ^ n * A.indicator (fun _ ↦ (1 : ℝ)) (Real.pi / 2 - s))
      (Real.pi / 2) (a := 0) (b := Real.pi)
    rw [sub_zero, show Real.pi / 2 - Real.pi = -Real.pi / 2 by ring] at hsub
    rw [← hsub]
    simp_rw [Real.cos_pi_div_two_sub, sub_sub_cancel, mul_comm (Real.sin _ ^ n)]
    field_simp [hI_pos.ne', hc₁_pos.ne']
  have hrhs : ((volume.withDensity (fun θ ↦ ENNReal.ofReal (polarSliceDensity n θ))) A).toReal =
      (sinPowIntegral n Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, A.indicator (fun _ ↦ (1 : ℝ)) θ * Real.sin θ ^ n := by
    rw [← measureReal_def, ← integral_indicator_one hA,
      integral_withDensity_eq_integral_toReal_smul (measurable_polarSliceDensity n).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hrew : (fun θ ↦ (ENNReal.ofReal (polarSliceDensity n θ)).toReal •
        A.indicator (1 : ℝ → ℝ) θ) =
        (Set.Icc 0 Real.pi).indicator (fun θ ↦ (sinPowIntegral n Real.pi)⁻¹ *
          (A.indicator (fun _ ↦ (1 : ℝ)) θ * Real.sin θ ^ n)) := by
      ext θ; rw [ENNReal.toReal_ofReal (polarSliceDensity_nonneg n θ), smul_eq_mul]
      by_cases hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi <;> by_cases hθA : θ ∈ A <;>
        simp [polarSliceDensity, hθ, hθA]
    rw [hrew, integral_indicator measurableSet_Icc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_const_mul]
  rw [← ENNReal.ofReal_toReal hlhs_fin, ← ENNReal.ofReal_toReal hrhs_fin, hlhs, hrhs]

private lemma integrable_polarSliceDensity_mul_iff (n : ℕ) (φ : ℝ → ℝ) :
    Integrable (fun θ ↦ polarSliceDensity n θ * φ θ) volume ↔
      IntervalIntegrable (fun θ ↦ φ θ * Real.sin θ ^ n) volume 0 Real.pi := by
  have hIpos : 0 < sinPowIntegral n Real.pi := sinPowIntegral_pos n Real.pi_pos le_rfl
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  change Integrable (fun θ ↦ polarSliceDensity n θ * φ θ) volume ↔
    IntegrableOn (fun θ ↦ φ θ * Real.sin θ ^ n) (Set.Ioc 0 Real.pi) volume
  rw [← integrable_indicator_iff measurableSet_Ioc]
  have hae : (fun θ ↦ polarSliceDensity n θ * φ θ) =ᵐ[volume]
      fun θ ↦ (sinPowIntegral n Real.pi)⁻¹ *
        (Set.Ioc 0 Real.pi).indicator (fun u ↦ φ u * Real.sin u ^ n) θ := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with θ hne0
    by_cases hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi
    · have hθ' : θ ∈ Set.Ioc 0 Real.pi := ⟨lt_of_le_of_ne hθ.1 (Ne.symm hne0), hθ.2⟩
      simp only [polarSliceDensity, hθ, hθ', Set.indicator_of_mem]
      ring
    · have hθ' : θ ∉ Set.Ioc 0 Real.pi := fun h ↦ hθ ⟨h.1.le, h.2⟩
      simp [polarSliceDensity, hθ, hθ']
  rw [integrable_congr hae]
  exact ⟨fun h ↦ (h.const_mul (sinPowIntegral n Real.pi)).congr
      (ae_of_all _ fun _ ↦ mul_inv_cancel_left₀ hIpos.ne' _),
    fun h ↦ h.const_mul (sinPowIntegral n Real.pi)⁻¹⟩

private lemma aestronglyMeasurable_map_sphereGeodesicDist {n : ℕ} (x : RoundSphere n)
    {φ : ℝ → ℝ} (hiv : IntervalIntegrable (fun θ ↦ φ θ * Real.sin θ ^ n) volume 0 Real.pi) :
    AEStronglyMeasurable φ
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))).map (sphereGeodesicDist x)) := by
  have hint_mul := (integrable_polarSliceDensity_mul_iff n φ).mpr hiv
  rw [map_sphereGeodesicDist_uniformSphereMeasure n x]
  change AEStronglyMeasurable φ
    (volume.withDensity fun θ ↦ (Real.toNNReal (polarSliceDensity n θ) : ℝ≥0∞))
  rw [aestronglyMeasurable_withDensity_iff (measurable_polarSliceDensity n).real_toNNReal]
  simpa only [smul_eq_mul, Real.coe_toNNReal _ (polarSliceDensity_nonneg n _)] using hint_mul.1

/-- Integrability of `y ↦ φ (sphereGeodesicDist x y)` under `uniformSphereMeasure` is equivalent
to interval integrability of `θ ↦ φ θ * Real.sin θ ^ n` on `[0, π]`. -/
theorem integrable_sphereGeodesicDist_uniformSphereMeasure_iff (n : ℕ) (x : RoundSphere n)
    (φ : ℝ → ℝ) :
    Integrable (fun y : RoundSphere n ↦ φ (sphereGeodesicDist x y))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) ↔
      IntervalIntegrable (fun θ ↦ φ θ * Real.sin θ ^ n) volume 0 Real.pi := by
  constructor
  · intro hint
    let eLast : RoundSphere n := ⟨EuclideanSpace.single (Fin.last (n + 1)) 1, by simp⟩
    obtain ⟨e, he⟩ := exists_unitSphereEquiv_eq eLast x
    have hmap_ν := map_unitSphereEquiv_uniformSphereMeasure e
    have hint_last : Integrable (fun y : RoundSphere n ↦ φ (sphereGeodesicDist eLast y))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) := by
      have hcomp : (fun y : RoundSphere n ↦ φ (sphereGeodesicDist eLast y)) =
          (fun z : RoundSphere n ↦ φ (sphereGeodesicDist x z)) ∘ e.unitSphereEquiv := by
        ext y; simp [← he]
      rw [hcomp]
      exact (integrable_map_measure (by rw [hmap_ν]; exact hint.1)
        (LinearIsometryEquiv.isometry_unitSphereEquiv e).continuous.measurable.aemeasurable).mp
        (by rwa [hmap_ν])
    have hint_sph : Integrable (fun y : RoundSphere n ↦ φ (sphereGeodesicDist eLast y))
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere := by
      have hsmul : (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere =
          ((volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere Set.univ) •
            uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) := by
        rw [uniformSphereMeasure_def, smul_smul,
          ENNReal.mul_inv_cancel
            (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)) (measure_ne_top _ _),
          one_smul]
      rw [hsmul]; exact hint_last.smul_measure (measure_ne_top _ _)
    have hlat := ((MeasureTheory.integrable_toSphere_fin_succ_iff n hint_sph.1).mp
      hint_sph).integral_prod_right
    have hab : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    rw [integrable_withDensity_iff_integrable_smul'
      (by fun_prop : Measurable fun s : ℝ ↦ ENNReal.ofReal (Real.cos s ^ n))
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hlat
    have hlat_iv : IntervalIntegrable (fun s : ℝ ↦ Real.cos s ^ n *
        ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          φ (sphereGeodesicDist eLast (MeasureTheory.sphereSlice η s))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere)
        volume (-Real.pi / 2) (Real.pi / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      refine hlat.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [smul_eq_mul, ENNReal.toReal_ofReal
        (pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], hs.2⟩) n)]
    set c₁ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real Set.univ
    have hc₁_pos : 0 < c₁ :=
      ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
        (measure_ne_top _ _)
    have hlat_iv2 : IntervalIntegrable (fun s : ℝ ↦ Real.cos s ^ n * φ (Real.pi / 2 - s))
        volume (-Real.pi / 2) (Real.pi / 2) := by
      refine (hlat_iv.const_mul c₁⁻¹).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc,
        ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (Real.pi / 2))] with s hs hne
      rw [Set.uIoc_of_le hab] at hs
      have hs_ioo : s ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
        ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
      have hslice : ∀ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          sphereGeodesicDist eLast (MeasureTheory.sphereSlice η s) = Real.pi / 2 - s := fun η ↦ by
        rw [sphereGeodesicDist_def]
        have hin : ⟪(eLast : EuclideanSpace ℝ (Fin (n + 2))),
            (MeasureTheory.sphereSlice η s : EuclideanSpace ℝ (Fin (n + 2)))⟫ = Real.sin s := by
          simp [eLast, EuclideanSpace.inner_single_left]
        rw [hin, ← Real.cos_pi_div_two_sub,
          Real.arccos_cos (by linarith [hs_ioo.2]) (by linarith [hs_ioo.1])]
      simp_rw [hslice, integral_const, smul_eq_mul]
      dsimp only [c₁] at hc₁_pos ⊢; field_simp [hc₁_pos.ne']
    have hsub := hlat_iv2.comp_sub_left (Real.pi / 2)
    rw [sub_self, show Real.pi / 2 - -Real.pi / 2 = Real.pi by ring] at hsub
    exact hsub.symm.congr fun θ _ ↦ by simp only [Real.cos_pi_div_two_sub, sub_sub_cancel, mul_comm]
  · intro hint
    have hint_mul := (integrable_polarSliceDensity_mul_iff n φ).mpr hint
    have hint_wd : Integrable φ
        ((uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))).map (sphereGeodesicDist x)) := by
      rw [map_sphereGeodesicDist_uniformSphereMeasure n x]
      change Integrable φ (volume.withDensity fun θ ↦ ENNReal.ofReal (polarSliceDensity n θ))
      rw [integrable_withDensity_iff_integrable_smul'
        (measurable_polarSliceDensity n).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact hint_mul.congr (ae_of_all _ fun θ ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (polarSliceDensity_nonneg n θ), smul_eq_mul])
    exact (integrable_map_measure (aestronglyMeasurable_map_sphereGeodesicDist x hint)
      (continuous_sphereGeodesicDist x).measurable.aemeasurable).mp hint_wd

/-- Polar-slice integral formula for `φ ∘ sphereGeodesicDist x` under `uniformSphereMeasure`. -/
theorem integral_sphereGeodesicDist_uniformSphereMeasure (n : ℕ) (x : RoundSphere n)
    (φ : ℝ → ℝ) :
    ∫ y : RoundSphere n, φ (sphereGeodesicDist x y)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) =
      (sinPowIntegral n Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, φ θ * Real.sin θ ^ n := by
  by_cases hint : Integrable (fun y : RoundSphere n ↦ φ (sphereGeodesicDist x y))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))))
  · have hiv := (integrable_sphereGeodesicDist_uniformSphereMeasure_iff n x φ).mp hint
    rw [← integral_map (continuous_sphereGeodesicDist x).measurable.aemeasurable
      (aestronglyMeasurable_map_sphereGeodesicDist x hiv),
      map_sphereGeodesicDist_uniformSphereMeasure n x]
    change ∫ θ, φ θ ∂volume.withDensity (fun θ ↦ ENNReal.ofReal (polarSliceDensity n θ)) = _
    rw [integral_withDensity_eq_integral_toReal_smul
      (measurable_polarSliceDensity n).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hrew : (fun θ ↦ (ENNReal.ofReal (polarSliceDensity n θ)).toReal • φ θ) =
        (Set.Icc 0 Real.pi).indicator
          (fun θ ↦ (sinPowIntegral n Real.pi)⁻¹ * (φ θ * Real.sin θ ^ n)) := by
      ext θ; rw [ENNReal.toReal_ofReal (polarSliceDensity_nonneg n θ), smul_eq_mul]
      by_cases hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi
      · simp only [polarSliceDensity, hθ, indicator_of_mem]; ring
      · simp [polarSliceDensity, hθ]
    rw [hrew, integral_indicator measurableSet_Icc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_const_mul]
  · have hnot_iv : ¬ IntervalIntegrable (fun θ ↦ φ θ * Real.sin θ ^ n) volume 0 Real.pi :=
      mt (integrable_sphereGeodesicDist_uniformSphereMeasure_iff n x φ).mpr hint
    have hnot_ioc : ¬ IntegrableOn (fun θ ↦ φ θ * Real.sin θ ^ n) (Set.Ioc 0 Real.pi) volume :=
      mt (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr hnot_iv
    rw [integral_undef hint, intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_undef hnot_ioc, mul_zero]

/-- Polar-slice integrability characterization for `y ↦ h ⟪x, y⟫` under `uniformSphereMeasure`. -/
theorem integrable_inner_uniformSphereMeasure_iff (n : ℕ) (x : RoundSphere n) (h : ℝ → ℝ) :
    Integrable
      (fun y : RoundSphere n ↦
        h ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) ↔
      IntervalIntegrable (fun θ ↦ h (Real.cos θ) * Real.sin θ ^ n) volume 0 Real.pi := by
  simpa only [cos_sphereGeodesicDist] using
    integrable_sphereGeodesicDist_uniformSphereMeasure_iff n x (fun θ ↦ h (Real.cos θ))

/-- Polar-slice disintegration formula for `y ↦ h ⟪x, y⟫` under `uniformSphereMeasure`. -/
theorem integral_inner_uniformSphereMeasure (n : ℕ) (x : RoundSphere n) (h : ℝ → ℝ) :
    ∫ y : RoundSphere n,
        h ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) =
      (sinPowIntegral n Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, h (Real.cos θ) * Real.sin θ ^ n := by
  simpa only [cos_sphereGeodesicDist] using
    integral_sphereGeodesicDist_uniformSphereMeasure n x (fun θ ↦ h (Real.cos θ))

/-- Any function `h` continuous on `[-1, 1]` yields an integrable radial observable
`y ↦ h ⟪x, y⟫` under `uniformSphereMeasure`. -/
theorem integrable_inner_uniformSphereMeasure_of_continuous (n : ℕ) (x : RoundSphere n)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc (-1 : ℝ) 1)) :
    Integrable
      (fun y : RoundSphere n ↦
        h ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) := by
  have hcont : Continuous (fun y : RoundSphere n ↦
      h ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫) :=
    hh.comp_continuous (continuous_const.inner continuous_subtype_val) (inner_coe_mem_Icc x)
  exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma intervalIntegral_indicator_Iic_mul_sin_pow (n : ℕ) {r : ℝ}
    (hr : r ∈ Set.Icc 0 Real.pi) {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun θ ↦ φ θ * Real.sin θ ^ n) volume 0 r) :
    IntervalIntegrable (fun θ ↦ (Set.Iic r).indicator φ θ * Real.sin θ ^ n) volume 0 Real.pi ∧
      ∫ θ in (0 : ℝ)..Real.pi, (Set.Iic r).indicator φ θ * Real.sin θ ^ n =
        ∫ θ in (0 : ℝ)..r, φ θ * Real.sin θ ^ n := by
  have hleft_iv : IntervalIntegrable
      (fun θ ↦ (Set.Iic r).indicator φ θ * Real.sin θ ^ n) volume 0 r :=
    hφ.congr fun θ hθ ↦ by rw [Set.uIoc_of_le hr.1] at hθ; simp [hθ.2]
  have hright_iv : IntervalIntegrable
      (fun θ ↦ (Set.Iic r).indicator φ θ * Real.sin θ ^ n) volume r Real.pi :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun θ hθ ↦ by
      rw [Set.uIoc_of_le hr.2] at hθ; simp [not_le.mpr hθ.1]
  refine ⟨hleft_iv.trans hright_iv, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft_iv hright_iv]
  have hleft : ∫ θ in (0 : ℝ)..r, (Set.Iic r).indicator φ θ * Real.sin θ ^ n =
      ∫ θ in (0 : ℝ)..r, φ θ * Real.sin θ ^ n :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun θ hθ ↦ by
      rw [Set.uIoc_of_le hr.1] at hθ; simp [hθ.2])
  have hright : ∫ θ in r..Real.pi, (Set.Iic r).indicator φ θ * Real.sin θ ^ n = 0 := by
    have hae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc r Real.pi →
        (Set.Iic r).indicator φ θ * Real.sin θ ^ n = (0 : ℝ) :=
      Eventually.of_forall fun θ hθ ↦ by rw [Set.uIoc_of_le hr.2] at hθ; simp [not_le.mpr hθ.1]
    rw [intervalIntegral.integral_congr_ae hae]; simp
  rw [hleft, hright, add_zero]

/-- Exact normalized uniform probability of `sphericalCap x r` for `r ∈ [0, π]`:
$\mu_{\mathbb{S}^{n+1}}(\overline{B}_{\mathbb{S}^{n+1}}(x, r)) = I_n(r) / I_n(\pi)$. -/
theorem uniformSphereMeasure_real_sphericalCap (n : ℕ) (x : RoundSphere n) {r : ℝ}
    (hr : r ∈ Set.Icc 0 Real.pi) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))).real (sphericalCap x r) =
      sinPowIntegral n r / sinPowIntegral n Real.pi := by
  have hpre : sphereGeodesicDist x ⁻¹' Set.Iic r = sphericalCap x r := rfl
  have hcont : Continuous (fun θ : ℝ ↦ (1 : ℝ) * Real.sin θ ^ n) := by fun_prop
  have hmeas := (continuous_sphereGeodesicDist x).measurable (measurableSet_Iic (a := r))
  rw [← hpre, ← integral_indicator_one hmeas]
  change ∫ y : RoundSphere n, (Set.Iic r).indicator (fun _ ↦ (1 : ℝ)) (sphereGeodesicDist x y)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) = _
  rw [integral_sphereGeodesicDist_uniformSphereMeasure,
    (intervalIntegral_indicator_Iic_mul_sin_pow n hr (hcont.intervalIntegrable 0 r)).2]
  simp [sinPowIntegral_def, div_eq_inv_mul]

/-- Exact `ℝ≥0∞`-valued uniform measure of `sphericalCap x r` for `r ∈ [0, π]`. -/
theorem uniformSphereMeasure_sphericalCap (n : ℕ) (x : RoundSphere n) {r : ℝ}
    (hr : r ∈ Set.Icc 0 Real.pi) :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) (sphericalCap x r) =
      ENNReal.ofReal (sinPowIntegral n r / sinPowIntegral n Real.pi) := by
  rw [← uniformSphereMeasure_real_sphericalCap n x hr, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Integrability of `y ↦ φ (sphereGeodesicDist x y)` under `sphericalCapMeasure n x r` for
`r ∈ (0, π)` is equivalent to interval integrability of `θ ↦ φ θ * Real.sin θ ^ n` on `[0, r]`. -/
theorem integrable_sphereGeodesicDist_sphericalCapMeasure_iff (n : ℕ) (x : RoundSphere n)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 Real.pi) (φ : ℝ → ℝ) :
    Integrable (fun y : RoundSphere n ↦ φ (sphereGeodesicDist x y)) (sphericalCapMeasure n x r) ↔
      IntervalIntegrable (fun θ ↦ φ θ * Real.sin θ ^ n) volume 0 r := by
  have hcap_pos := uniformSphereMeasure_sphericalCap_pos x hr.1
  rw [sphericalCapMeasure_of_pos n x hr.1, _root_.ProbabilityTheory.cond,
    integrable_smul_measure (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (ENNReal.inv_ne_top.mpr hcap_pos.ne')]
  change IntegrableOn (fun y : RoundSphere n ↦ φ (sphereGeodesicDist x y)) (sphericalCap x r)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) ↔ _
  rw [← integrable_indicator_iff (measurableSet_sphericalCap x r)]
  have hind_eq : (sphericalCap x r).indicator (fun y : RoundSphere n ↦ φ (sphereGeodesicDist x y)) =
      fun y : RoundSphere n ↦ ((Set.Iic r).indicator φ) (sphereGeodesicDist x y) := by
    ext y; by_cases hy : sphereGeodesicDist x y ≤ r <;> simp [sphericalCap_def, hy]
  rw [hind_eq, integrable_sphereGeodesicDist_uniformSphereMeasure_iff]
  have hsub : Set.uIcc 0 r ⊆ Set.uIcc 0 Real.pi := by
    rw [Set.uIcc_of_le hr.1.le, Set.uIcc_of_le Real.pi_pos.le]
    exact Set.Icc_subset_Icc_right hr.2.le
  refine ⟨fun h ↦ (h.mono_set hsub).congr
    fun θ hθ ↦ by rw [Set.uIoc_of_le hr.1.le] at hθ; simp [hθ.2],
    fun h ↦ (intervalIntegral_indicator_Iic_mul_sin_pow n ⟨hr.1.le, hr.2.le⟩ h).1⟩

/-- Cap polar-slice integral formula for `y ↦ φ (sphereGeodesicDist x y)` when `r ∈ (0, π)`. -/
theorem integral_sphereGeodesicDist_sphericalCapMeasure (n : ℕ) (x : RoundSphere n)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 Real.pi) (φ : ℝ → ℝ) :
    ∫ y : RoundSphere n, φ (sphereGeodesicDist x y) ∂sphericalCapMeasure n x r =
      (sinPowIntegral n r)⁻¹ * ∫ θ in (0 : ℝ)..r, φ θ * Real.sin θ ^ n := by
  by_cases hint : Integrable (fun y : RoundSphere n ↦ φ (sphereGeodesicDist x y))
      (sphericalCapMeasure n x r)
  · have hiv := (integrable_sphereGeodesicDist_sphericalCapMeasure_iff n x hr φ).mp hint
    rw [sphericalCapMeasure_of_pos n x hr.1, _root_.ProbabilityTheory.cond,
      integral_smul_measure, smul_eq_mul,
      ← integral_indicator (measurableSet_sphericalCap x r)]
    have hind_eq : (sphericalCap x r).indicator
        (fun y : RoundSphere n ↦ φ (sphereGeodesicDist x y)) =
        fun y : RoundSphere n ↦ ((Set.Iic r).indicator φ) (sphereGeodesicDist x y) := by
      ext y; by_cases hy : sphereGeodesicDist x y ≤ r <;> simp [sphericalCap_def, hy]
    have hI_r : 0 < sinPowIntegral n r := sinPowIntegral_pos n hr.1 hr.2.le
    have hI_pi : 0 < sinPowIntegral n Real.pi := sinPowIntegral_pos n Real.pi_pos le_rfl
    have htoReal : (((uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))))
        (sphericalCap x r))⁻¹).toReal = sinPowIntegral n Real.pi / sinPowIntegral n r := by
      rw [uniformSphereMeasure_sphericalCap n x ⟨hr.1.le, hr.2.le⟩,
        ← ENNReal.ofReal_inv_of_pos (div_pos hI_r hI_pi), inv_div,
        ENNReal.toReal_ofReal (div_pos hI_pi hI_r).le]
    rw [hind_eq, htoReal, integral_sphereGeodesicDist_uniformSphereMeasure,
      (intervalIntegral_indicator_Iic_mul_sin_pow n ⟨hr.1.le, hr.2.le⟩ hiv).2]
    field_simp [hI_r.ne', hI_pi.ne']
  · have hnot_iv : ¬ IntervalIntegrable (fun θ ↦ φ θ * Real.sin θ ^ n) volume 0 r :=
      mt (integrable_sphereGeodesicDist_sphericalCapMeasure_iff n x hr φ).mpr hint
    have hnot_ioc : ¬ IntegrableOn (fun θ ↦ φ θ * Real.sin θ ^ n) (Set.Ioc 0 r) volume :=
      mt (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mpr hnot_iv
    rw [integral_undef hint, intervalIntegral.integral_of_le hr.1.le,
      integral_undef hnot_ioc, mul_zero]

/-- Cap polar-slice integrability characterization for `y ↦ h ⟪x, y⟫` when `r ∈ (0, π)`. -/
theorem integrable_inner_sphericalCapMeasure_iff (n : ℕ) (x : RoundSphere n)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 Real.pi) (h : ℝ → ℝ) :
    Integrable
      (fun y : RoundSphere n ↦
        h ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫)
      (sphericalCapMeasure n x r) ↔
      IntervalIntegrable (fun θ ↦ h (Real.cos θ) * Real.sin θ ^ n) volume 0 r := by
  simpa only [cos_sphereGeodesicDist] using
    integrable_sphereGeodesicDist_sphericalCapMeasure_iff n x hr (fun θ ↦ h (Real.cos θ))

/-- Cap polar-slice integral formula for `y ↦ h ⟪x, y⟫` when `r ∈ (0, π)`. -/
theorem integral_inner_sphericalCapMeasure (n : ℕ) (x : RoundSphere n)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 Real.pi) (h : ℝ → ℝ) :
    ∫ y : RoundSphere n,
        h ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫
        ∂sphericalCapMeasure n x r =
      (sinPowIntegral n r)⁻¹ * ∫ θ in (0 : ℝ)..r, h (Real.cos θ) * Real.sin θ ^ n := by
  simpa only [cos_sphereGeodesicDist] using
    integral_sphereGeodesicDist_sphericalCapMeasure n x hr (fun θ ↦ h (Real.cos θ))

/-! ### 6. Cap-Averaged Full-Coupling Drift and Radial Generator Intertwining -/

private lemma fullCouplingDrift_mul_sin_pow_eq {n : ℕ} (hn : 1 ≤ n) {r θ : ℝ}
    (hr : r ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.uIoc 0 r) :
    (n : ℝ) * (2 * (Real.cos θ / Real.sin θ) - Real.cos r / Real.sin r) * Real.sin θ ^ n =
      2 * ((n : ℝ) * Real.sin θ ^ (n - 1) * Real.cos θ) -
        ((n : ℝ) * (Real.cos r / Real.sin r)) * Real.sin θ ^ n := by
  rw [Set.uIoc_of_le hr.1.le] at hθ
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans_lt hr.2)).ne'
  have hpow : Real.sin θ ^ n = Real.sin θ ^ (n - 1) * Real.sin θ := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  rw [hpow]; field_simp [hsin_ne]

/-- For `1 ≤ n` and `r ∈ (0, π)`, `y ↦ n * (2 * cot ρ(x, y) - cot r)` is integrable under
`sphericalCapMeasure n x r`. -/
theorem integrable_fullCouplingDrift_sphericalCapMeasure {n : ℕ} (hn : 1 ≤ n)
    (x : RoundSphere n) {r : ℝ} (hr : r ∈ Set.Ioo 0 Real.pi) :
    Integrable (fun y : RoundSphere n ↦
      (n : ℝ) * (2 * (Real.cos (sphereGeodesicDist x y) / Real.sin (sphereGeodesicDist x y)) -
        Real.cos r / Real.sin r)) (sphericalCapMeasure n x r) := by
  rw [integrable_sphereGeodesicDist_sphericalCapMeasure_iff n x hr
    (fun θ ↦ (n : ℝ) * (2 * (Real.cos θ / Real.sin θ) - Real.cos r / Real.sin r))]
  have hcont : Continuous (fun θ : ℝ ↦ 2 * ((n : ℝ) * Real.sin θ ^ (n - 1) * Real.cos θ) -
      ((n : ℝ) * (Real.cos r / Real.sin r)) * Real.sin θ ^ n) := by fun_prop
  exact (hcont.intervalIntegrable 0 r).congr fun θ hθ ↦
    (fullCouplingDrift_mul_sin_pow_eq hn hr hθ).symm

/-- **Cap projection of the full-coupling drift (`1 ≤ n`)**: for `1 ≤ n`, `x : RoundSphere n`,
and `r ∈ (0, π)`, the cap average of `y ↦ n * (2 * cot ρ(x, y) - cot r)` under
`sphericalCapMeasure n x r` equals `sphericalCapDrift n r`. -/
theorem integral_fullCouplingDrift_sphericalCapMeasure {n : ℕ} (hn : 1 ≤ n)
    (x : RoundSphere n) {r : ℝ} (hr : r ∈ Set.Ioo 0 Real.pi) :
    ∫ y : RoundSphere n,
        (n : ℝ) * (2 * (Real.cos (sphereGeodesicDist x y) / Real.sin (sphereGeodesicDist x y)) -
          Real.cos r / Real.sin r) ∂sphericalCapMeasure n x r =
      sphericalCapDrift n r := by
  rw [integral_sphereGeodesicDist_sphericalCapMeasure n x hr
    (fun θ ↦ (n : ℝ) * (2 * (Real.cos θ / Real.sin θ) - Real.cos r / Real.sin r)),
    intervalIntegral.integral_congr_ae
      (Eventually.of_forall fun θ hθ ↦ fullCouplingDrift_mul_sin_pow_eq hn hr hθ)]
  have h1 : Continuous (fun θ : ℝ ↦ 2 * ((n : ℝ) * Real.sin θ ^ (n - 1) * Real.cos θ)) := by
    fun_prop
  have h2 : Continuous (fun θ : ℝ ↦ ((n : ℝ) * (Real.cos r / Real.sin r)) * Real.sin θ ^ n) := by
    fun_prop
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable 0 r) (h2.intervalIntegrable 0 r),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← sinPowIntegral_def]
  have hftc : ∫ θ in (0 : ℝ)..r, (n : ℝ) * Real.sin θ ^ (n - 1) * Real.cos θ = Real.sin r ^ n := by
    have hderiv : ∀ θ ∈ Set.uIcc 0 r, HasDerivAt (fun u : ℝ ↦ Real.sin u ^ n)
        ((n : ℝ) * Real.sin θ ^ (n - 1) * Real.cos θ) θ :=
      fun θ _ ↦ ((Real.hasDerivAt_sin θ).pow n).congr_deriv (by ring)
    have hc : Continuous (fun θ : ℝ ↦ (n : ℝ) * Real.sin θ ^ (n - 1) * Real.cos θ) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable 0 r),
      Real.sin_zero, zero_pow (by omega : n ≠ 0), sub_zero]
  have hIpos : 0 < sinPowIntegral n r := sinPowIntegral_pos n hr.1 hr.2.le
  rw [hftc, sphericalCapDrift_def]; field_simp [hIpos.ne']

/-- **`n = 0` sharpness witness**: at `n = 0` and `r ∈ (0, π)`, the full-coupling drift integrand
vanishes identically whereas `sphericalCapDrift 0 r = 2 / r > 0`. -/
theorem integral_fullCouplingDrift_sphericalCapMeasure_zero_ne (x : RoundSphere 0)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 Real.pi) :
    (∫ y : RoundSphere 0,
        (0 : ℝ) * (2 * (Real.cos (sphereGeodesicDist x y) / Real.sin (sphereGeodesicDist x y)) -
          Real.cos r / Real.sin r) ∂sphericalCapMeasure 0 x r) ≠
      sphericalCapDrift 0 r := by
  simp only [zero_mul, integral_zero, sphericalCapDrift_zero_dim]; exact (div_pos two_pos hr.1).ne

private lemma hasDerivAt_sin_pow_cot (n : ℕ) {u : ℝ} (hsin : Real.sin u ≠ 0) :
    HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ n)
      ((n : ℝ) * (Real.cos u / Real.sin u) * Real.sin u ^ n) u := by
  rcases n with _ | m
  · simp only [pow_zero, Nat.cast_zero, zero_mul]; exact hasDerivAt_const u 1
  · refine ((Real.hasDerivAt_sin u).pow (m + 1)).congr_deriv ?_
    simp only [Nat.add_sub_cancel, pow_succ]; field_simp [hsin]

private lemma hasDerivAt_radial_profile_ratio (n : ℕ) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 Real.pi) :
    let F : ℝ → ℝ := fun w ↦ ∫ θ in (0 : ℝ)..w, h (Real.cos θ) * Real.sin θ ^ n
    let G : ℝ → ℝ := fun w ↦ F w / sinPowIntegral n w
    HasDerivAt G ((h (Real.cos u) - G u) * (Real.sin u ^ n / sinPowIntegral n u)) u := by
  intro F G
  have hcont : Continuous (fun θ : ℝ ↦ h (Real.cos θ) * Real.sin θ ^ n) :=
    (hh.continuous.comp Real.continuous_cos).mul (Real.continuous_sin.pow n)
  have hF : HasDerivAt F (h (Real.cos u) * Real.sin u ^ n) u :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 u)) hcont.continuousAt
  have hIpos : 0 < sinPowIntegral n u := sinPowIntegral_pos n hu.1 hu.2.le
  refine (hF.div (hasDerivAt_sinPowIntegral n u) hIpos.ne').congr_deriv ?_
  dsimp only [G]; field_simp [hIpos.ne']

private lemma hasDerivAt_deriv_psi_mul_sin_pow (n : ℕ) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (θ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (-Real.sin u * deriv h (Real.cos u)) * Real.sin u ^ n)
      (((1 - Real.cos θ ^ 2) * deriv (deriv h) (Real.cos θ) -
        ((n + 1 : ℕ) : ℝ) * Real.cos θ * deriv h (Real.cos θ)) * Real.sin θ ^ n) θ := by
  have hd_dh : HasDerivAt (fun u : ℝ ↦ deriv h (Real.cos u))
      (deriv (deriv h) (Real.cos θ) * (-Real.sin θ)) θ :=
    ((hh.differentiable_deriv_two (Real.cos θ)).hasDerivAt).comp θ (Real.hasDerivAt_cos θ)
  have hd_psi' : HasDerivAt (fun u : ℝ ↦ -Real.sin u * deriv h (Real.cos u))
      (Real.sin θ ^ 2 * deriv (deriv h) (Real.cos θ) - Real.cos θ * deriv h (Real.cos θ)) θ :=
    (((Real.hasDerivAt_sin θ).neg).mul hd_dh).congr_deriv (by dsimp only [Pi.neg_apply]; ring)
  rcases n with _ | m
  · simp only [pow_zero, mul_one, zero_add, Nat.cast_one, one_mul]
    exact hd_psi'.congr_deriv (by rw [Real.sin_sq])
  · have hd_pow : HasDerivAt (fun u : ℝ ↦ Real.sin u ^ (m + 1))
        ((m + 1 : ℝ) * Real.sin θ ^ m * Real.cos θ) θ :=
      ((Real.hasDerivAt_sin θ).pow (m + 1)).congr_deriv
        (by simp only [Nat.add_sub_cancel]; push_cast; ring)
    refine (hd_psi'.mul hd_pow).congr_deriv ?_
    rw [Real.sin_sq]; push_cast; rw [pow_succ]; ring

/-- **Radial generator intertwining (first and second differentiability + ODE identity)**:
for every `n : ℕ`, `x : RoundSphere n`, `r ∈ (0, π)`, and `h : ℝ → ℝ` with `ContDiff ℝ 2 h`,
setting `f y := h ⟪x, y⟫` and `g u := ∫ y, f y ∂sphericalCapMeasure n x u`, `g` is twice
differentiable at `r` and satisfies
`sphericalCapDrift n r * deriv g r + deriv (deriv g) r =`
`∫ y, Δ_{S^{n+1}} f y ∂sphericalCapMeasure n x r`. -/
theorem radial_generator_intertwining_sphericalCapMeasure (n : ℕ) (x : RoundSphere n)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 Real.pi) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    let f : RoundSphere n → ℝ :=
      fun y ↦ h ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫
    let g : ℝ → ℝ := fun u ↦ ∫ y, f y ∂sphericalCapMeasure n x u
    HasDerivAt g (deriv g r) r ∧ HasDerivAt (deriv g) (deriv (deriv g) r) r ∧
      sphericalCapDrift n r * deriv g r + deriv (deriv g) r =
        ∫ y, TauCeti.Manifold.laplaceBeltrami (𝓡 (n + 1)) f y ∂sphericalCapMeasure n x r := by
  intro f g
  let F : ℝ → ℝ := fun u ↦ ∫ θ in (0 : ℝ)..u, h (Real.cos θ) * Real.sin θ ^ n
  let G : ℝ → ℝ := fun u ↦ F u / sinPowIntegral n u
  let G₁ : ℝ → ℝ := fun u ↦ (h (Real.cos u) - G u) * (Real.sin u ^ n / sinPowIntegral n u)
  have hEqOn : Set.EqOn g G (Set.Ioo 0 Real.pi) := fun u hu ↦ by
    dsimp only [g, f, G, F]; rw [integral_inner_sphericalCapMeasure n x hu h, div_eq_inv_mul]
  have hderiv_g_on : ∀ u ∈ Set.Ioo 0 Real.pi, HasDerivAt g (G₁ u) u := fun u hu ↦
    (hasDerivAt_radial_profile_ratio n hh hu).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu) hEqOn)
  have hev_dg : deriv g =ᶠ[𝓝 r] G₁ :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun u hu ↦ (hderiv_g_on u hu).deriv
  have hg_r : HasDerivAt g (deriv g r) r := by rw [(hderiv_g_on r hr).deriv]; exact hderiv_g_on r hr
  have hd_psi : HasDerivAt (fun u : ℝ ↦ h (Real.cos u)) (-Real.sin r * deriv h (Real.cos r)) r :=
    (((hh.differentiable (by norm_num) (Real.cos r)).hasDerivAt).comp r
      (Real.hasDerivAt_cos r)).congr_deriv (by ring)
  have hd_A := hd_psi.sub (hasDerivAt_radial_profile_ratio n hh hr)
  have hsin_r : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have hI_r : 0 < sinPowIntegral n r := sinPowIntegral_pos n hr.1 hr.2.le
  set B : ℝ → ℝ := fun u ↦ Real.sin u ^ n / sinPowIntegral n u
  have hd_B : HasDerivAt B (B r * ((n : ℝ) * (Real.cos r / Real.sin r) - B r)) r :=
    ((hasDerivAt_sin_pow_cot n hsin_r.ne').div (hasDerivAt_sinPowIntegral n r)
      hI_r.ne').congr_deriv (by dsimp only [B]; field_simp [hI_r.ne'])
  have hd_G₁ : HasDerivAt G₁
      ((-Real.sin r * deriv h (Real.cos r)) * B r - sphericalCapDrift n r * G₁ r) r := by
    refine (hd_A.mul hd_B).congr_deriv ?_
    have hAB : (h (Real.cos r) - G r) * B r = G₁ r := rfl
    rw [sphericalCapDrift_def]
    change (-Real.sin r * deriv h (Real.cos r) - G₁ r) * B r +
        (h (Real.cos r) - G r) * (B r * ((n : ℝ) * (Real.cos r / Real.sin r) - B r)) = _
    rw [← mul_assoc (h (Real.cos r) - G r), hAB]; dsimp only [B]; ring
  have hdg_r := hd_G₁.congr_of_eventuallyEq hev_dg
  refine ⟨hg_r, by rw [hdg_r.deriv]; exact hdg_r, ?_⟩
  rw [(hderiv_g_on r hr).deriv, hdg_r.deriv]
  have hlhs : sphericalCapDrift n r * G₁ r +
      ((-Real.sin r * deriv h (Real.cos r)) * B r - sphericalCapDrift n r * G₁ r) =
      (sinPowIntegral n r)⁻¹ * ((-Real.sin r * deriv h (Real.cos r)) * Real.sin r ^ n) := by
    dsimp only [B]; ring
  rw [hlhs]
  let L : ℝ → ℝ := fun t ↦ (1 - t ^ 2) * deriv (deriv h) t - ((n + 1 : ℕ) : ℝ) * t * deriv h t
  have hftc : ∫ θ in (0 : ℝ)..r, L (Real.cos θ) * Real.sin θ ^ n =
      (-Real.sin r * deriv h (Real.cos r)) * Real.sin r ^ n := by
    have hh1 : ContDiff ℝ 1 (deriv h) := (show ContDiff ℝ (1 + 1) h from hh).deriv'
    have _ : Continuous (deriv (deriv h)) := hh1.continuous_deriv_one
    have _ : Continuous (deriv h) := hh1.continuous
    have hcont_L : Continuous (fun θ : ℝ ↦ L (Real.cos θ) * Real.sin θ ^ n) := by
      dsimp only [L]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ hasDerivAt_deriv_psi_mul_sin_pow n hh θ) (hcont_L.intervalIntegrable 0 r),
      Real.sin_zero, neg_zero, zero_mul, zero_mul, sub_zero]
  have hlap : ∀ y : RoundSphere n, TauCeti.Manifold.laplaceBeltrami (𝓡 (n + 1)) f y =
      L ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫ :=
    fun _ ↦ TauCeti.Manifold.laplaceBeltrami_comp_inner_coe_sphere (n := n + 1) x hh.contDiffAt
  simp_rw [hlap]; rw [integral_inner_sphericalCapMeasure n x hr L, hftc]

/-- First differentiability at `r ∈ (0, π)` of the cap-averaged radial profile for `C²` `h`. -/
theorem hasDerivAt_integral_inner_sphericalCapMeasure (n : ℕ) (x : RoundSphere n)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 Real.pi) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    let g : ℝ → ℝ := fun u ↦ ∫ y : RoundSphere n,
      h ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫
      ∂sphericalCapMeasure n x u
    HasDerivAt g (deriv g r) r := (radial_generator_intertwining_sphericalCapMeasure n x hr hh).1

/-- Second differentiability at `r ∈ (0, π)` of the cap-averaged radial profile for `C²` `h`. -/
theorem hasDerivAt_deriv_integral_inner_sphericalCapMeasure (n : ℕ) (x : RoundSphere n)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 Real.pi) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    let g : ℝ → ℝ := fun u ↦ ∫ y : RoundSphere n,
      h ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫
      ∂sphericalCapMeasure n x u
    HasDerivAt (deriv g) (deriv (deriv g) r) r :=
  (radial_generator_intertwining_sphericalCapMeasure n x hr hh).2.1

/-- **Exact radial Markov generator intertwining on $\mathbb{S}^{n+1}$**: for every `n : ℕ`,
`x : RoundSphere n`, `r ∈ (0, π)`, and `C²` function `h : ℝ → ℝ`, putting `f y := h ⟪x, y⟫` and
`g u := ∫ y, f y ∂sphericalCapMeasure n x u`,
`sphericalCapDrift n r * deriv g r + deriv (deriv g) r =`
`∫ y, Δ_{S^{n+1}} f y ∂sphericalCapMeasure n x r`. -/
theorem sphericalCapDrift_mul_deriv_add_deriv_deriv_eq_integral_laplaceBeltrami
    (n : ℕ) (x : RoundSphere n) {r : ℝ} (hr : r ∈ Set.Ioo 0 Real.pi)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    let f : RoundSphere n → ℝ :=
      fun y ↦ h ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫
    let g : ℝ → ℝ := fun u ↦ ∫ y, f y ∂sphericalCapMeasure n x u
    sphericalCapDrift n r * deriv g r + deriv (deriv g) r =
      ∫ y, TauCeti.Manifold.laplaceBeltrami (𝓡 (n + 1)) f y ∂sphericalCapMeasure n x r :=
  (radial_generator_intertwining_sphericalCapMeasure n x hr hh).2.2

end PaperLib.ProbabilityTheory

end
