module

public import PaperLib.Geometry.Euclidean.QuadrilateralMetric.Basic
public import PaperLib.Geometry.Euclidean.Tetrahedron

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane
import Mathlib.Geometry.Euclidean.Sphere.Ptolemy

/-!
# Pech's Identity, Universal Ptolemy's Inequality, and Cyclic Quadrilaterals

This module establishes Pech's polynomial decomposition of the five-by-five Cayley–Menger
determinant on six-edge distance vectors `r : EuclideanSpace ℝ (Fin 6)`, the gradient
proportionality and circumradius identities on the cyclic locus `ptolemyPoly r = 0`, the universal
Ptolemy inequality in arbitrary real inner product spaces, the bidirectional planar and spatial
characterization of `ptolemyPoly (quadDistVec q) = 0`, and concrete examples:

* **Ptolemy, Pech cofactor, and cubic defect polynomials** (`ptolemyPoly`, `pechQPoly`,
  `pechKPoly`): smoothness, homogeneity, explicit Fréchet derivative `fderiv_ptolemyPoly_apply`,
  and isometric gradient norm `‖fderiv ℝ ptolemyPoly r‖ = ‖r‖` (equivalently
  `∑ e, (fderiv ℝ ptolemyPoly r (EuclideanSpace.single e 1)) ^ 2 = ‖r‖ ^ 2`).
* **Pech's identity and cyclic gradient proportionality**
  (`cayleyMengerFour_eq_two_mul_ptolemyPoly_mul_pechQPoly_sub_sq`,
  `fderiv_cayleyMengerFour_eq_smul_fderiv_ptolemyPoly`): exact identity
  `cayleyMengerFour r = 2 * (ptolemyPoly r * pechQPoly r - pechKPoly r ^ 2)`, forced coplanarity
  `cayleyMengerFour r = 0 ∧ pechKPoly r = 0` whenever `0 ≤ cayleyMengerFour r` and
  `ptolemyPoly r = 0`, and gradient proportionality
  `fderiv ℝ cayleyMengerFour r = (2 * pechQPoly r) • fderiv ℝ ptolemyPoly r`.
* **Universal Ptolemy's inequality and bidirectional converse**
  (`ptolemyPoly_quadDistVec_nonneg`, `cospherical_imp_satisfiesStrictQuadTriangle`,
  `ptolemyPoly_quadDistVec_eq_zero_iff`): `0 ≤ ptolemyPoly (quadDistVec q)` in every real inner
  product space (reusing `EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist` via spherical
  inversion), strict triangle inequalities and realizability for injective cospherical four-tuples,
  and equivalence of `ptolemyPoly (quadDistVec q) = 0` with `Cospherical (Set.range q)` and
  intersecting open diagonals `(openSegment ℝ (q 0) (q 2) ∩ openSegment ℝ (q 1) (q 3)).Nonempty`
  for injective non-collinear four-tuples.
* **Circumradius identity and strict positivity of `pechQPoly`**
  (`two_mul_pechQPoly_quadDistVec_eq`, `IsQuadRealizable.pechQPoly_pos`): exact identity
  `2 * pechQPoly (quadDistVec q) = (4 / R ^ 2) * ∏ e : Fin 6, quadDistVec q e` for an injective
  planar cyclic quadrilateral with intersecting open diagonals on `Metric.sphere c R` (`0 < R`),
  and strict positivity `0 < pechQPoly r` for every realizable vector `r` with `ptolemyPoly r = 0`.
* **Concrete examples** (`unitSquareQuad`, `rhombusQuad`, `regularTetrahedronVertices`,
  `metricViolatingVec`, `cayleyMengerViolatingVec`): planar cyclic, planar non-cyclic convex,
  spatial tetrahedral, and non-realizable six-edge distance vectors.

## Main declarations

* `EuclideanGeometry.ptolemyPoly`, `EuclideanGeometry.pechQPoly`, `EuclideanGeometry.pechKPoly`
* `EuclideanGeometry.fderiv_ptolemyPoly_apply`,
  `EuclideanGeometry.sum_fderiv_ptolemyPoly_single_sq`,
  `EuclideanGeometry.norm_fderiv_ptolemyPoly`
* `EuclideanGeometry.cayleyMengerFour_eq_two_mul_ptolemyPoly_mul_pechQPoly_sub_sq`,
  `EuclideanGeometry.cayleyMengerFour_eq_zero_and_pechKPoly_eq_zero_of_ptolemyPoly_eq_zero`,
  `EuclideanGeometry.fderiv_cayleyMengerFour_eq_smul_fderiv_ptolemyPoly`
* `EuclideanGeometry.ptolemyPoly_quadDistVec_nonneg`,
  `EuclideanGeometry.cospherical_imp_satisfiesStrictQuadTriangle`,
  `EuclideanGeometry.cospherical_imp_isQuadRealizable`,
  `EuclideanGeometry.ptolemyPoly_quadDistVec_eq_zero_iff`
* `EuclideanGeometry.two_mul_pechQPoly_quadDistVec_eq`,
  `EuclideanGeometry.pechQPoly_pos_of_isQuadRealizable_of_ptolemyPoly_eq_zero`,
  `EuclideanGeometry.IsQuadRealizable.pechQPoly_pos`
* `EuclideanGeometry.unitSquareQuad`, `EuclideanGeometry.rhombusQuad`,
  `EuclideanGeometry.metricViolatingVec`, `EuclideanGeometry.cayleyMengerViolatingVec`
-/

open scoped EuclideanGeometry Real RealInnerProductSpace

namespace EuclideanGeometry

/-! ### 1. Ptolemy, Pech cofactor, and cubic defect polynomials -/

section PechPolynomials

/-- The homogeneous quadratic Ptolemy polynomial `r 0 * r 5 + r 2 * r 3 - r 1 * r 4` on six-edge
distance vectors `r : EuclideanSpace ℝ (Fin 6)`. -/
@[expose] public def ptolemyPoly (r : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  r 0 * r 5 + r 2 * r 3 - r 1 * r 4

/-- Definitional unfolding of `EuclideanGeometry.ptolemyPoly`. -/
public theorem ptolemyPoly_def (r : EuclideanSpace ℝ (Fin 6)) :
    ptolemyPoly r = r 0 * r 5 + r 2 * r 3 - r 1 * r 4 := rfl

/-- Pech's homogeneous degree-4 cofactor polynomial `Q(r)` on six-edge distance vectors
`r : EuclideanSpace ℝ (Fin 6)`. -/
@[expose] public def pechQPoly (r : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  r 0 * r 5 * (r 1 ^ 2 + r 4 ^ 2 + r 2 ^ 2 + r 3 ^ 2 - r 0 ^ 2 - r 5 ^ 2) +
    r 2 * r 3 * (r 0 ^ 2 + r 5 ^ 2 - r 3 ^ 2 - r 2 ^ 2 + r 1 ^ 2 + r 4 ^ 2) -
    r 1 * r 4 * (r 0 ^ 2 + r 5 ^ 2 + r 2 ^ 2 + r 3 ^ 2 - r 1 ^ 2 - r 4 ^ 2)

/-- Definitional unfolding of `EuclideanGeometry.pechQPoly`. -/
public theorem pechQPoly_def (r : EuclideanSpace ℝ (Fin 6)) :
    pechQPoly r =
      r 0 * r 5 * (r 1 ^ 2 + r 4 ^ 2 + r 2 ^ 2 + r 3 ^ 2 - r 0 ^ 2 - r 5 ^ 2) +
        r 2 * r 3 * (r 0 ^ 2 + r 5 ^ 2 - r 3 ^ 2 - r 2 ^ 2 + r 1 ^ 2 + r 4 ^ 2) -
        r 1 * r 4 * (r 0 ^ 2 + r 5 ^ 2 + r 2 ^ 2 + r 3 ^ 2 - r 1 ^ 2 - r 4 ^ 2) := rfl

/-- Pech's homogeneous cubic defect polynomial
`r 0 * r 1 * r 3 - r 0 * r 2 * r 4 + r 1 * r 2 * r 5 - r 3 * r 4 * r 5` on six-edge distance
vectors `r : EuclideanSpace ℝ (Fin 6)`. -/
@[expose] public def pechKPoly (r : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  r 0 * r 1 * r 3 - r 0 * r 2 * r 4 + r 1 * r 2 * r 5 - r 3 * r 4 * r 5

/-- Definitional unfolding of `EuclideanGeometry.pechKPoly`. -/
public theorem pechKPoly_def (r : EuclideanSpace ℝ (Fin 6)) :
    pechKPoly r = r 0 * r 1 * r 3 - r 0 * r 2 * r 4 + r 1 * r 2 * r 5 - r 3 * r 4 * r 5 := rfl

@[simp, grind =]
public theorem ptolemyPoly_zero : ptolemyPoly 0 = 0 := by simp [ptolemyPoly]

@[simp, grind =]
public theorem pechQPoly_zero : pechQPoly 0 = 0 := by simp [pechQPoly]

@[simp, grind =]
public theorem pechKPoly_zero : pechKPoly 0 = 0 := by simp [pechKPoly]

@[simp]
public theorem ptolemyPoly_smul (c : ℝ) (r : EuclideanSpace ℝ (Fin 6)) :
    ptolemyPoly (c • r) = c ^ 2 * ptolemyPoly r := by
  simp only [ptolemyPoly, PiLp.smul_apply, smul_eq_mul]; ring

@[simp]
public theorem pechQPoly_smul (c : ℝ) (r : EuclideanSpace ℝ (Fin 6)) :
    pechQPoly (c • r) = c ^ 4 * pechQPoly r := by
  simp only [pechQPoly, PiLp.smul_apply, smul_eq_mul]; ring

@[simp]
public theorem pechKPoly_smul (c : ℝ) (r : EuclideanSpace ℝ (Fin 6)) :
    pechKPoly (c • r) = c ^ 3 * pechKPoly r := by
  simp only [pechKPoly, PiLp.smul_apply, smul_eq_mul]; ring

/-- `ptolemyPoly` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 6)`. -/
public theorem contDiff_ptolemyPoly : ContDiff ℝ ⊤ ptolemyPoly := by
  have hcoord : ∀ e : Fin 6, ContDiff ℝ ⊤ (fun r : EuclideanSpace ℝ (Fin 6) ↦ r e) :=
    fun e ↦ (EuclideanSpace.proj (𝕜 := ℝ) e).contDiff
  unfold ptolemyPoly
  fun_prop

/-- `pechQPoly` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 6)`. -/
public theorem contDiff_pechQPoly : ContDiff ℝ ⊤ pechQPoly := by
  have hcoord : ∀ e : Fin 6, ContDiff ℝ ⊤ (fun r : EuclideanSpace ℝ (Fin 6) ↦ r e) :=
    fun e ↦ (EuclideanSpace.proj (𝕜 := ℝ) e).contDiff
  unfold pechQPoly
  fun_prop

/-- `pechKPoly` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 6)`. -/
public theorem contDiff_pechKPoly : ContDiff ℝ ⊤ pechKPoly := by
  have hcoord : ∀ e : Fin 6, ContDiff ℝ ⊤ (fun r : EuclideanSpace ℝ (Fin 6) ↦ r e) :=
    fun e ↦ (EuclideanSpace.proj (𝕜 := ℝ) e).contDiff
  unfold pechKPoly
  fun_prop

private noncomputable def ptolemyGradVec (r : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![r 5, -r 4, r 3, r 2, -r 1, r 0]

private lemma hasFDerivAt_ptolemyPoly (r : EuclideanSpace ℝ (Fin 6)) :
    HasFDerivAt ptolemyPoly
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6))) (ptolemyGradVec r)) r := by
  have hp : ∀ e : Fin 6, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 6) ↦ x e)
      (EuclideanSpace.proj (𝕜 := ℝ) e) r :=
    fun e ↦ (EuclideanSpace.proj (𝕜 := ℝ) e).hasFDerivAt
  have hraw := ((hp 0).mul (hp 5)).add ((hp 2).mul (hp 3)) |>.sub ((hp 1).mul (hp 4))
  convert hraw using 1
  · ext v
    simp [ptolemyPoly]
  · ext v
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_six]
    simp [ptolemyGradVec, EuclideanSpace.proj]
    ring

/-- Explicit evaluation of the Fréchet derivative of `ptolemyPoly` at `r` along `v`. -/
@[simp, grind =]
public theorem fderiv_ptolemyPoly_apply (r v : EuclideanSpace ℝ (Fin 6)) :
    fderiv ℝ ptolemyPoly r v =
      r 5 * v 0 - r 4 * v 1 + r 3 * v 2 + r 2 * v 3 - r 1 * v 4 + r 0 * v 5 := by
  rw [(hasFDerivAt_ptolemyPoly r).fderiv, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_six]
  simp [ptolemyGradVec]
  ring

/-- The sum of squared partial derivatives of `ptolemyPoly` at `r` equals `‖r‖ ^ 2`. -/
public theorem sum_fderiv_ptolemyPoly_single_sq (r : EuclideanSpace ℝ (Fin 6)) :
    ∑ e : Fin 6, (fderiv ℝ ptolemyPoly r (EuclideanSpace.single e 1)) ^ 2 = ‖r‖ ^ 2 := by
  rw [Fin.sum_univ_six, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_six]
  simp [fderiv_ptolemyPoly_apply]
  ring

/-- The operator norm of `fderiv ℝ ptolemyPoly r` equals the Euclidean norm `‖r‖`. -/
@[simp]
public theorem norm_fderiv_ptolemyPoly (r : EuclideanSpace ℝ (Fin 6)) :
    ‖fderiv ℝ ptolemyPoly r‖ = ‖r‖ := by
  rw [(hasFDerivAt_ptolemyPoly r).fderiv, LinearIsometryEquiv.norm_map]
  have hsq : ‖ptolemyGradVec r‖ ^ 2 = ‖r‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp [ptolemyGradVec, dotProduct, Fin.sum_univ_six]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end PechPolynomials

/-! ### 2. Pech's identity, forced coplanarity, and parallel gradients -/

section PechIdentity

/-- **Pech's polynomial identity**: for every six-edge vector `r : EuclideanSpace ℝ (Fin 6)`,
`cayleyMengerFour r = 2 * (ptolemyPoly r * pechQPoly r - pechKPoly r ^ 2)`. -/
theorem cayleyMengerFour_eq_two_mul_ptolemyPoly_mul_pechQPoly_sub_sq
    (r : EuclideanSpace ℝ (Fin 6)) :
    cayleyMengerFour r = 2 * (ptolemyPoly r * pechQPoly r - pechKPoly r ^ 2) := by
  rw [cayleyMengerFour_eq_poly, ptolemyPoly_def, pechQPoly_def, pechKPoly_def]
  ring

/-- Whenever `0 ≤ cayleyMengerFour r` and `ptolemyPoly r = 0`, both `cayleyMengerFour r = 0`
(coplanarity) and `pechKPoly r = 0` hold. -/
theorem cayleyMengerFour_eq_zero_and_pechKPoly_eq_zero_of_ptolemyPoly_eq_zero
    {r : EuclideanSpace ℝ (Fin 6)} (hcm : 0 ≤ cayleyMengerFour r) (hp : ptolemyPoly r = 0) :
    cayleyMengerFour r = 0 ∧ pechKPoly r = 0 := by
  have hid := cayleyMengerFour_eq_two_mul_ptolemyPoly_mul_pechQPoly_sub_sq r
  rw [hp, zero_mul, zero_sub] at hid
  have hk_sq : pechKPoly r ^ 2 = 0 := by nlinarith [sq_nonneg (pechKPoly r)]
  exact ⟨by linarith, sq_eq_zero_iff.mp hk_sq⟩

/-- **Cyclic gradient proportionality**: at any point `r` where `ptolemyPoly r = 0` and
`pechKPoly r = 0`, the Fréchet derivative of `cayleyMengerFour` is `(2 * pechQPoly r)` times the
Fréchet derivative of `ptolemyPoly`. -/
theorem fderiv_cayleyMengerFour_eq_smul_fderiv_ptolemyPoly {r : EuclideanSpace ℝ (Fin 6)}
    (hp : ptolemyPoly r = 0) (hk : pechKPoly r = 0) :
    fderiv ℝ cayleyMengerFour r = (2 * pechQPoly r) • fderiv ℝ ptolemyPoly r := by
  have hdP : HasFDerivAt ptolemyPoly (fderiv ℝ ptolemyPoly r) r :=
    (contDiff_ptolemyPoly.differentiable (by decide) r).hasFDerivAt
  have hdQ : HasFDerivAt pechQPoly (fderiv ℝ pechQPoly r) r :=
    (contDiff_pechQPoly.differentiable (by decide) r).hasFDerivAt
  have hdK : HasFDerivAt pechKPoly (fderiv ℝ pechKPoly r) r :=
    (contDiff_pechKPoly.differentiable (by decide) r).hasFDerivAt
  have hdCM : HasFDerivAt (fun x ↦ 2 * (ptolemyPoly x * pechQPoly x - pechKPoly x * pechKPoly x))
      ((2 : ℝ) • ((ptolemyPoly r • fderiv ℝ pechQPoly r + pechQPoly r • fderiv ℝ ptolemyPoly r) -
        (pechKPoly r • fderiv ℝ pechKPoly r + pechKPoly r • fderiv ℝ pechKPoly r))) r :=
    ((hdP.mul hdQ).sub (hdK.mul hdK)).const_mul (2 : ℝ)
  have hfun : cayleyMengerFour =
      fun x ↦ 2 * (ptolemyPoly x * pechQPoly x - pechKPoly x * pechKPoly x) := by
    ext x
    rw [cayleyMengerFour_eq_two_mul_ptolemyPoly_mul_pechQPoly_sub_sq, sq]
  rw [← hfun, hp, hk] at hdCM
  simpa [smul_smul] using hdCM.fderiv

/-- For any realizable six-edge vector `r` satisfying `ptolemyPoly r = 0`,
`fderiv ℝ cayleyMengerFour r = (2 * pechQPoly r) • fderiv ℝ ptolemyPoly r`. -/
theorem IsQuadRealizable.fderiv_cayleyMengerFour_eq_smul_fderiv_ptolemyPoly
    {r : EuclideanSpace ℝ (Fin 6)} (hr : IsQuadRealizable r) (hp : ptolemyPoly r = 0) :
    fderiv ℝ cayleyMengerFour r = (2 * pechQPoly r) • fderiv ℝ ptolemyPoly r :=
  EuclideanGeometry.fderiv_cayleyMengerFour_eq_smul_fderiv_ptolemyPoly hp
    (cayleyMengerFour_eq_zero_and_pechKPoly_eq_zero_of_ptolemyPoly_eq_zero hr.2.1 hp).2

end PechIdentity

/-! ### 3. Universal Ptolemy's inequality and bidirectional converse -/

section UniversalPtolemy

/-- **Universal Ptolemy's inequality**: for any four points `q : Fin 4 → E` in any real inner
product space `E`, `0 ≤ ptolemyPoly (quadDistVec q)`. Reuses
`EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist` (proved via spherical inversion around
`q 0`). -/
theorem ptolemyPoly_quadDistVec_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : Fin 4 → E) : 0 ≤ ptolemyPoly (quadDistVec q) := by
  have h := mul_dist_le_mul_dist_add_mul_dist (q 0) (q 1) (q 2) (q 3)
  rw [ptolemyPoly_def]
  simp only [Fin.isValue, quadDistVec_apply, quadEdgeEquiv_zero, quadEdgeEquiv_one,
    quadEdgeEquiv_two, quadEdgeEquiv_three, quadEdgeEquiv_four, quadEdgeEquiv_five]
  linarith [mul_comm (dist (q 1) (q 2)) (dist (q 0) (q 3))]

/-- Four distinct cospherical points in a real inner product space have no collinear three-element
subsets, and hence satisfy `SatisfiesStrictQuadTriangle (quadDistVec q)`. -/
theorem cospherical_imp_satisfiesStrictQuadTriangle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {q : Fin 4 → E} (hinj : Function.Injective q)
    (hcosph : Cospherical (Set.range q)) :
    SatisfiesStrictQuadTriangle (quadDistVec q) := by
  rw [satisfiesStrictQuadTriangle_quadDistVec_iff]
  intro i j k hij hjk hik
  rw [← affineIndependent_iff_not_collinear_set]
  exact hcosph.affineIndependent_of_mem_of_ne (Set.mem_range_self i) (Set.mem_range_self j)
    (Set.mem_range_self k) (hinj.ne hij) (hinj.ne hik) (hinj.ne hjk)

/-- Any injective cospherical four-tuple in a real inner product space has a realizable mutual
distance vector `IsQuadRealizable (quadDistVec q)`. -/
theorem cospherical_imp_isQuadRealizable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {q : Fin 4 → E} (hinj : Function.Injective q)
    (hcosph : Cospherical (Set.range q)) :
    IsQuadRealizable (quadDistVec q) :=
  ⟨quadDistVec_apply_nonneg q, cayleyMengerFour_quadDistVec_nonneg q,
    cospherical_imp_satisfiesStrictQuadTriangle hinj hcosph⟩

private lemma mem_openSegment_iff_sbtw_of_ne {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x y z : E} (hxz : x ≠ z) : y ∈ openSegment ℝ x z ↔ Sbtw ℝ x y z := by
  rw [openSegment_eq_image_lineMap, sbtw_iff_mem_image_Ioo_and_ne, and_iff_left hxz]

private lemma range_fin_four {α : Type*} (q : Fin 4 → α) :
    Set.range q = {q 0, q 1, q 2, q 3} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-- **Bidirectional converse of Ptolemy's theorem**: for any injective, non-collinear four-tuple
`q : Fin 4 → E` in a real inner product space `E` (and in particular for
`q : Fin 4 → EuclideanSpace ℝ (Fin 2)`), `ptolemyPoly (quadDistVec q) = 0` holds if and only if
`Cospherical (Set.range q)` and the open diagonal segments `openSegment ℝ (q 0) (q 2)` and
`openSegment ℝ (q 1) (q 3)` intersect. -/
theorem ptolemyPoly_quadDistVec_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {q : Fin 4 → E} (hinj : Function.Injective q)
    (hncol : ¬ Collinear ℝ (Set.range q)) :
    ptolemyPoly (quadDistVec q) = 0 ↔
      Cospherical (Set.range q) ∧
        (openSegment ℝ (q 0) (q 2) ∩ openSegment ℝ (q 1) (q 3)).Nonempty := by
  constructor
  · intro hp0
    have hq10 : q 1 ≠ q 0 := hinj.ne (by decide)
    have hq20 : q 2 ≠ q 0 := hinj.ne (by decide)
    have hq30 : q 3 ≠ q 0 := hinj.ne (by decide)
    let b' : E := inversion (q 0) 1 (q 1)
    let c' : E := inversion (q 0) 1 (q 2)
    let d' : E := inversion (q 0) 1 (q 3)
    have hd_inv : dist b' c' + dist c' d' = dist b' d' := by
      have hbc := dist_inversion_inversion hq10 hq20 1
      have hcd := dist_inversion_inversion hq20 hq30 1
      have hbd := dist_inversion_inversion hq10 hq30 1
      have hd1 : dist (q 1) (q 0) ≠ 0 := dist_ne_zero.mpr hq10
      have hd2 : dist (q 2) (q 0) ≠ 0 := dist_ne_zero.mpr hq20
      have hd3 : dist (q 3) (q 0) ≠ 0 := dist_ne_zero.mpr hq30
      rw [ptolemyPoly_def] at hp0
      simp only [Fin.isValue, quadDistVec_apply, quadEdgeEquiv_zero, quadEdgeEquiv_one,
        quadEdgeEquiv_two, quadEdgeEquiv_three, quadEdgeEquiv_four, quadEdgeEquiv_five,
        dist_comm (q 0)] at hp0
      change dist b' c' + dist c' d' = dist b' d'
      rw [hbc, hcd, hbd]
      field_simp [hd1, hd2, hd3]
      linarith
    have hwbtw : Wbtw ℝ b' c' d' := dist_add_dist_eq_iff.mp hd_inv
    have hinv_inj : Function.Injective (inversion (q 0) 1) := inversion_injective (q 0) one_ne_zero
    have hsbtw : Sbtw ℝ b' c' d' :=
      ⟨hwbtw, hinv_inj.ne (hinj.ne (by decide)), hinv_inj.ne (hinj.ne (by decide))⟩
    let L : AffineSubspace ℝ E := line[ℝ, b', d']
    have hb'L : b' ∈ L := left_mem_affineSpan_pair ℝ b' d'
    have hd'L : d' ∈ L := right_mem_affineSpan_pair ℝ b' d'
    have hc'L : c' ∈ L := hwbtw.mem_affineSpan
    have hq0_notL : q 0 ∉ L := by
      intro hq0L
      have hsub : Set.range q ⊆ (L : Set E) := by
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact hq0L
        · simpa [b', inversion_inversion _ one_ne_zero] using
            mapsTo_inversion_affineSubspace_of_mem (R := 1) hq0L hb'L
        · simpa [c', inversion_inversion _ one_ne_zero] using
            mapsTo_inversion_affineSubspace_of_mem (R := 1) hq0L hc'L
        · simpa [d', inversion_inversion _ one_ne_zero] using
            mapsTo_inversion_affineSubspace_of_mem (R := 1) hq0L hd'L
      have hle : vectorSpan ℝ (Set.range q) ≤ vectorSpan ℝ {b', d'} := by
        rw [← direction_affineSpan, ← direction_affineSpan]
        exact AffineSubspace.direction_le (affineSpan_le.mpr hsub)
      exact hncol ((Submodule.rank_mono hle).trans (collinear_pair ℝ b' d'))
    have hbd_ne : b' ≠ d' := hsbtw.left_ne_right
    obtain ⟨⟨t, ⟨ht0, ht1⟩, hct⟩, hcb, hcd⟩ := hsbtw
    let vLine : E := d' - b'
    have hv_pos : 0 < ⟪vLine, vLine⟫ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hbd_ne.symm))
    let sProj : ℝ := ⟪q 0 - b', vLine⟫ / ⟪vLine, vLine⟫
    let p₀ : E := AffineMap.lineMap b' d' sProj
    have hp₀L : p₀ ∈ L := AffineMap.lineMap_mem sProj hb'L hd'L
    have hp₀_ne : p₀ ≠ q 0 := fun heq ↦ hq0_notL (heq ▸ hp₀L)
    have hp₀_eq : p₀ = b' + sProj • vLine := by
      dsimp [p₀, vLine]
      rw [AffineMap.lineMap_apply_module]
      module
    have horth_v : ⟪vLine, q 0 - p₀⟫ = 0 := by
      have hsub_p : q 0 - p₀ = (q 0 - b') - sProj • vLine := by rw [hp₀_eq]; abel
      rw [hsub_p, inner_sub_right, real_inner_smul_right, real_inner_comm (q 0 - b') vLine]
      dsimp [sProj]
      rw [div_mul_cancel₀ _ hv_pos.ne', sub_self]
    let y : E := Equiv.pointReflection p₀ (q 0)
    have hy_ne : y ≠ q 0 := by
      intro hy
      have hm : midpoint ℝ (q 0) y = p₀ := midpoint_pointReflection_right p₀ (q 0)
      rw [hy, midpoint_self] at hm
      exact hp₀_ne hm.symm
    have hline_perp : ∀ r : ℝ,
        AffineMap.lineMap b' d' r ∈ (AffineSubspace.perpBisector (q 0) y : Set E) := by
      intro r
      rw [AffineSubspace.mem_coe, AffineSubspace.mem_perpBisector_pointReflection_iff_inner_eq_zero]
      have hr_sub : AffineMap.lineMap b' d' r -ᵥ p₀ = (r - sProj) • vLine := by
        change AffineMap.lineMap b' d' r - p₀ = (r - sProj) • (d' - b')
        rw [hp₀_eq, AffineMap.lineMap_apply_module]
        module
      rw [hr_sub, vsub_eq_sub, real_inner_smul_left, horth_v, mul_zero]
    let o : E := inversion (q 0) 1 y
    let R : ℝ := 1 ^ 2 / dist y (q 0)
    let S : Sphere E := ⟨o, R⟩
    have hmem_S : ∀ i : Fin 4, q i ∈ S := by
      intro i
      fin_cases i
      · simp only [S, mem_sphere, o, R]
        exact dist_center_inversion (q 0) y 1 |>.trans (by rw [dist_comm])
      · have hpre : q 1 ∈ inversion (q 0) 1 ⁻¹' AffineSubspace.perpBisector (q 0) y := by
          simpa [b', AffineMap.lineMap_apply_zero] using hline_perp 0
        rw [preimage_inversion_perpBisector one_ne_zero hy_ne] at hpre
        exact hpre.1
      · have hpre : q 2 ∈ inversion (q 0) 1 ⁻¹' AffineSubspace.perpBisector (q 0) y := by
          simpa [c', hct] using hline_perp t
        rw [preimage_inversion_perpBisector one_ne_zero hy_ne] at hpre
        exact hpre.1
      · have hpre : q 3 ∈ inversion (q 0) 1 ⁻¹' AffineSubspace.perpBisector (q 0) y := by
          simpa [d', AffineMap.lineMap_apply_one] using hline_perp 1
        rw [preimage_inversion_perpBisector one_ne_zero hy_ne] at hpre
        exact hpre.1
    have hcosph : Cospherical (Set.range q) := by
      rw [cospherical_iff_exists_sphere]
      exact ⟨S, by rintro _ ⟨i, rfl⟩; exact hmem_S i⟩
    refine ⟨hcosph, ?_⟩
    have ht0' : 0 < t := lt_of_le_of_ne ht0 fun h ↦ hcb <| by
      rw [← hct, ← h, AffineMap.lineMap_apply_zero]
    have ht1' : t < 1 := lt_of_le_of_ne ht1 fun h ↦ hcd <| by
      rw [← hct, h, AffineMap.lineMap_apply_one]
    have hvec_inv : c' - q 0 = (1 - t) • (b' - q 0) + t • (d' - q 0) := by
      rw [← hct, AffineMap.lineMap_apply_module]
      module
    have hb_v : b' - q 0 = (1 / dist (q 1) (q 0)) ^ 2 • (q 1 - q 0) :=
      inversion_vsub_center (q 0) 1 (q 1)
    have hc_v : c' - q 0 = (1 / dist (q 2) (q 0)) ^ 2 • (q 2 - q 0) :=
      inversion_vsub_center (q 0) 1 (q 2)
    have hd_v : d' - q 0 = (1 / dist (q 3) (q 0)) ^ 2 • (q 3 - q 0) :=
      inversion_vsub_center (q 0) 1 (q 3)
    rw [hb_v, hc_v, hd_v, smul_smul, smul_smul] at hvec_inv
    let α₁ : ℝ := (1 - t) * (1 / dist (q 1) (q 0)) ^ 2
    let α₂ : ℝ := (1 / dist (q 2) (q 0)) ^ 2
    let α₃ : ℝ := t * (1 / dist (q 3) (q 0)) ^ 2
    have hα₁ : 0 < α₁ := mul_pos (sub_pos.mpr ht1') (sq_pos_of_pos (one_div_pos.mpr
      (dist_pos.mpr hq10)))
    have hα₂ : 0 < α₂ := sq_pos_of_pos (one_div_pos.mpr (dist_pos.mpr hq20))
    have hα₃ : 0 < α₃ := mul_pos ht0' (sq_pos_of_pos (one_div_pos.mpr (dist_pos.mpr hq30)))
    have hα_sum : 0 < α₁ + α₃ := add_pos hα₁ hα₃
    let u : ℝ := α₃ / (α₁ + α₃)
    have hu_mem : u ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hα₃ hα_sum, (div_lt_one hα_sum).mpr (by linarith)⟩
    let x : E := AffineMap.lineMap (q 1) (q 3) u
    have hx_13 : x ∈ openSegment ℝ (q 1) (q 3) := lineMap_mem_openSegment ℝ (q 1) (q 3) hu_mem
    have hsbtw_13 : Sbtw ℝ (q 1) x (q 3) :=
      (mem_openSegment_iff_sbtw_of_ne (hinj.ne (by decide))).mp hx_13
    have hx_dist : dist x S.center < S.radius := by
      rw [dist_comm]
      exact S.dist_center_lt_radius_of_sbtw (hmem_S 1) (hmem_S 3) hsbtw_13
    have hx_sub : x - q 0 = (α₂ / (α₁ + α₃)) • (q 2 - q 0) := by
      have h1u : 1 - u = α₁ / (α₁ + α₃) := by
        dsimp [u]
        field_simp [hα_sum.ne']
        ring
      have hlin : x - q 0 = (1 - u) • (q 1 - q 0) + u • (q 3 - q 0) := by
        dsimp [x]
        rw [AffineMap.lineMap_apply_module]
        have hu1 : (1 - u) + u = 1 := sub_add_cancel 1 u
        calc
          (1 - u) • q 1 + u • q 3 - q 0
              = (1 - u) • q 1 + u • q 3 - ((1 - u) + u) • q 0 := by rw [hu1, one_smul]
          _ = (1 - u) • (q 1 - q 0) + u • (q 3 - q 0) := by module
      rw [hlin, h1u]
      calc
        (α₁ / (α₁ + α₃)) • (q 1 - q 0) + u • (q 3 - q 0)
            = (α₁ + α₃)⁻¹ • (α₁ • (q 1 - q 0) + α₃ • (q 3 - q 0)) := by
              dsimp only [u]
              rw [div_eq_inv_mul, div_eq_inv_mul]
              module
        _ = (α₁ + α₃)⁻¹ • (α₂ • (q 2 - q 0)) := by rw [← hvec_inv]
        _ = (α₂ / (α₁ + α₃)) • (q 2 - q 0) := by rw [smul_smul, ← div_eq_inv_mul]
    have hx_col : Collinear ℝ ({q 0, x, q 2} : Set E) := by
      have hmem_line : x ∈ line[ℝ, q 0, q 2] := by
        have hl : x = AffineMap.lineMap (q 0) (q 2) (α₂ / (α₁ + α₃)) := by
          rw [AffineMap.lineMap_apply_module]
          calc
            x = q 0 + (x - q 0) := (add_sub_cancel (q 0) x).symm
            _ = q 0 + (α₂ / (α₁ + α₃)) • (q 2 - q 0) := by rw [hx_sub]
            _ = (1 - α₂ / (α₁ + α₃)) • q 0 + (α₂ / (α₁ + α₃)) • q 2 := by module
        rw [hl]
        exact AffineMap.lineMap_mem _ (left_mem_affineSpan_pair ℝ (q 0) (q 2))
          (right_mem_affineSpan_pair ℝ (q 0) (q 2))
      rw [Set.insert_comm (q 0) x]
      exact collinear_insert_of_mem_affineSpan_pair hmem_line
    have hsbtw_02 : Sbtw ℝ (q 0) x (q 2) :=
      sbtw_of_collinear_of_dist_center_lt_radius hx_col (hmem_S 0) hx_dist (hmem_S 2)
        (hinj.ne (by decide))
    exact ⟨x, (mem_openSegment_iff_sbtw_of_ne (hinj.ne (by decide))).mpr hsbtw_02, hx_13⟩
  · rintro ⟨hcosph, x, hx02, hx13⟩
    have hs02 : Sbtw ℝ (q 0) x (q 2) :=
      (mem_openSegment_iff_sbtw_of_ne (hinj.ne (by decide))).mp hx02
    have hs13 : Sbtw ℝ (q 1) x (q 3) :=
      (mem_openSegment_iff_sbtw_of_ne (hinj.ne (by decide))).mp hx13
    rw [range_fin_four] at hcosph
    have hpt := mul_dist_add_mul_dist_eq_mul_dist_of_cospherical hcosph
      (angle_eq_pi_iff_sbtw.mpr hs02) (angle_eq_pi_iff_sbtw.mpr hs13)
    rw [ptolemyPoly_def]
    simp only [Fin.isValue, quadDistVec_apply, quadEdgeEquiv_zero, quadEdgeEquiv_one,
      quadEdgeEquiv_two, quadEdgeEquiv_three, quadEdgeEquiv_four, quadEdgeEquiv_five]
    rw [dist_comm (q 3) (q 0)] at hpt
    linarith

end UniversalPtolemy

/-! ### 4. Circumradius identity and strict positivity of `pechQPoly` -/

section CircumradiusAndPositivity

private lemma abs_half_planarCross_eq_prod_div_four_radius
    {c p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    (hp₀ : p₀ ∈ Metric.sphere c R) (hp₁ : p₁ ∈ Metric.sphere c R) (hp₂ : p₂ ∈ Metric.sphere c R)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂) :
    |2⁻¹ * planarCross (p₁ - p₀) (p₂ - p₀)| =
      dist p₀ p₁ * dist p₀ p₂ * dist p₁ p₂ / (4 * R) := by
  have hcosph : Cospherical ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨c, R, by rintro p (rfl | rfl | rfl) <;> simpa [Metric.mem_sphere]⟩
  have hind : AffineIndependent ℝ ![p₀, p₁, p₂] := hcosph.affineIndependent_of_ne h01 h02 h12
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![p₀, p₁, p₂], hind⟩
  have hspan_top : affineSpan ℝ (Set.range t.points) = ⊤ := by
    refine hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr ?_
    simp
  have hc_mem : c ∈ affineSpan ℝ (Set.range t.points) := by rw [hspan_top]; trivial
  have hR_eq : t.circumradius = R :=
    (t.eq_circumradius_of_dist_eq hc_mem fun i ↦ by
      fin_cases i <;> simpa [t, Metric.mem_sphere]).symm
  have hsin_law := t.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 1) (i₂ := 0) (i₃ := 2)
    (by decide) (by decide) (by decide)
  rw [hR_eq] at hsin_law
  have hsin_pos : 0 < Real.sin (∠ p₁ p₀ p₂) :=
    sin_pos_of_not_collinear ((Set.insert_comm p₀ p₁ {p₂}) ▸
      affineIndependent_iff_not_collinear_set.mp hind)
  have hsin_val : Real.sin (∠ p₁ p₀ p₂) = dist p₁ p₂ / (2 * R) := by
    have hR2 : (2 * R : ℝ) ≠ 0 := by positivity
    have hs0 : Real.sin (∠ p₁ p₀ p₂) ≠ 0 := hsin_pos.ne'
    change dist p₁ p₂ / Real.sin (∠ p₁ p₀ p₂) = 2 * R at hsin_law
    field_simp [hR2, hs0] at hsin_law ⊢
    linarith
  have hcross_sq : planarCross (p₁ - p₀) (p₂ - p₀) ^ 2 =
      (dist p₀ p₁ * dist p₀ p₂ * Real.sin (∠ p₁ p₀ p₂)) ^ 2 := by
    have hlag := planarCross_sq_add_inner_sq (p₁ - p₀) (p₂ - p₀)
    have hpyth := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle (p₁ - p₀) (p₂ - p₀))
    have hcos_norm := InnerProductGeometry.cos_angle_mul_norm_mul_norm (p₁ - p₀) (p₂ - p₀)
    have h1 : ‖p₁ - p₀‖ = dist p₀ p₁ := by rw [← dist_eq_norm, dist_comm]
    have h2 : ‖p₂ - p₀‖ = dist p₀ p₂ := by rw [← dist_eq_norm, dist_comm]
    have hang : InnerProductGeometry.angle (p₁ - p₀) (p₂ - p₀) = ∠ p₁ p₀ p₂ := rfl
    rw [hang] at hpyth hcos_norm
    rw [h1, h2] at hcos_norm
    have hsin_sq : 1 - Real.cos (∠ p₁ p₀ p₂) ^ 2 = Real.sin (∠ p₁ p₀ p₂) ^ 2 := by linarith
    calc
      planarCross (p₁ - p₀) (p₂ - p₀) ^ 2
          = ‖p₁ - p₀‖ ^ 2 * ‖p₂ - p₀‖ ^ 2 - ⟪p₁ - p₀, p₂ - p₀⟫ ^ 2 := by linarith [hlag]
      _ = dist p₀ p₁ ^ 2 * dist p₀ p₂ ^ 2 -
          (Real.cos (∠ p₁ p₀ p₂) * (dist p₀ p₁ * dist p₀ p₂)) ^ 2 := by rw [h1, h2, ← hcos_norm]
      _ = (1 - Real.cos (∠ p₁ p₀ p₂) ^ 2) * (dist p₀ p₁ * dist p₀ p₂) ^ 2 := by ring
      _ = Real.sin (∠ p₁ p₀ p₂) ^ 2 * (dist p₀ p₁ * dist p₀ p₂) ^ 2 := by rw [hsin_sq]
      _ = (dist p₀ p₁ * dist p₀ p₂ * Real.sin (∠ p₁ p₀ p₂)) ^ 2 := by ring
  have habs_cross : |planarCross (p₁ - p₀) (p₂ - p₀)| =
      dist p₀ p₁ * dist p₀ p₂ * Real.sin (∠ p₁ p₀ p₂) := by
    have hrhs : 0 ≤ dist p₀ p₁ * dist p₀ p₂ * Real.sin (∠ p₁ p₀ p₂) := by positivity
    rw [← sq_abs] at hcross_sq
    exact (sq_eq_sq₀ (abs_nonneg _) hrhs).mp hcross_sq
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹), habs_cross, hsin_val]
  ring

private lemma planarQuadSignedArea_zero_mul_one_neg {q : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hncol : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
      ¬ Collinear ℝ ({q i, q j, q k} : Set (EuclideanSpace ℝ (Fin 2))))
    (hinter : (openSegment ℝ (q 0) (q 2) ∩ openSegment ℝ (q 1) (q 3)).Nonempty) :
    planarQuadSignedArea q 0 * planarQuadSignedArea q 1 < 0 := by
  obtain ⟨x, hx02, hx13⟩ := hinter
  rcases hx02 with ⟨a₀, a₂, ha₀, ha₂, ha_sum, hx_eq⟩
  rcases hx13 with ⟨b₁, b₃, hb₁, hb₃, hb_sum, hxeq⟩
  rw [← hx_eq] at hxeq
  let c : Fin 4 → ℝ := ![a₀, -b₁, a₂, 0]
  have hrel : ∑ j ∈ Finset.univ.erase (3 : Fin 4), c j • (q j - q 3) = 0 := by
    have huniv : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
    rw [huniv]
    simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, c, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hsub : a₀ • q 0 + a₂ • q 2 - (b₁ • q 1 + b₃ • q 3) = 0 := sub_eq_zero.mpr hxeq.symm
    have h3 : b₃ = a₀ - b₁ + a₂ := by linarith
    rw [h3] at hsub
    calc
      a₀ • (q 0 - q 3) + (-b₁ • (q 1 - q 3) + a₂ • (q 2 - q 3))
          = a₀ • q 0 + a₂ • q 2 - (b₁ • q 1 + (a₀ - b₁ + a₂) • q 3) := by module
      _ = 0 := hsub
  obtain ⟨μ, hμ⟩ := (kernel_planar_rel_eq_span_planarQuadSignedArea hncol 3 c).mp hrel
  have h0 : a₀ = μ * planarQuadSignedArea q 0 := hμ 0 (by decide)
  have h1 : -b₁ = μ * planarQuadSignedArea q 1 := hμ 1 (by decide)
  have hprod : -(a₀ * b₁) = μ ^ 2 * (planarQuadSignedArea q 0 * planarQuadSignedArea q 1) := by
    calc
      -(a₀ * b₁) = a₀ * (-b₁) := by ring
      _ = (μ * planarQuadSignedArea q 0) * (μ * planarQuadSignedArea q 1) := by rw [h0, h1]
      _ = μ ^ 2 * (planarQuadSignedArea q 0 * planarQuadSignedArea q 1) := by ring
  have hab_neg : -(a₀ * b₁) < 0 := neg_lt_zero.mpr (mul_pos ha₀ hb₁)
  by_contra hnonneg
  push Not at hnonneg
  have : 0 ≤ μ ^ 2 * (planarQuadSignedArea q 0 * planarQuadSignedArea q 1) :=
    mul_nonneg (sq_nonneg μ) hnonneg
  linarith

/-- **Circumradius identity for `pechQPoly`**: for any injective planar cyclic quadrilateral
`q : Fin 4 → EuclideanSpace ℝ (Fin 2)` on `Metric.sphere c R` (`0 < R`) whose open diagonals
`openSegment ℝ (q 0) (q 2)` and `openSegment ℝ (q 1) (q 3)` intersect,
`2 * pechQPoly (quadDistVec q) = (4 / R ^ 2) * ∏ e : Fin 6, quadDistVec q e`. -/
theorem two_mul_pechQPoly_quadDistVec_eq {q : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hinj : Function.Injective q)
    (hsph : Set.range q ⊆ Metric.sphere c R) (hR : 0 < R)
    (hinter : (openSegment ℝ (q 0) (q 2) ∩ openSegment ℝ (q 1) (q 3)).Nonempty) :
    2 * pechQPoly (quadDistVec q) = (4 / R ^ 2) * ∏ e : Fin 6, quadDistVec q e := by
  have hcosph : Cospherical (Set.range q) :=
    ⟨c, R, fun p hp ↦ Metric.mem_sphere.mp (hsph hp)⟩
  have hr_real : IsQuadRealizable (quadDistVec q) := cospherical_imp_isQuadRealizable hinj hcosph
  have hncol_triple : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
      ¬ Collinear ℝ ({q i, q j, q k} : Set (EuclideanSpace ℝ (Fin 2))) :=
    (satisfiesStrictQuadTriangle_quadDistVec_iff q).mp hr_real.2.2
  have hncol_range : ¬ Collinear ℝ (Set.range q) := by
    intro hcol
    refine hncol_triple 0 1 2 (by decide) (by decide) (by decide) (hcol.subset ?_)
    rintro _ (rfl | rfl | rfl) <;> exact Set.mem_range_self _
  have hp0 : ptolemyPoly (quadDistVec q) = 0 :=
    (ptolemyPoly_quadDistVec_eq_zero_iff hinj hncol_range).mpr ⟨hcosph, hinter⟩
  have hfderiv := hr_real.fderiv_cayleyMengerFour_eq_smul_fderiv_ptolemyPoly hp0
  have heval := congrArg (fun L : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single 0 1)) hfderiv
  rw [fderiv_cayleyMengerFour_quadDistVec_apply, smul_apply,
    fderiv_ptolemyPoly_apply] at heval
  simp only [Fin.isValue, Fin.sum_univ_six, PiLp.single_apply, ↓reduceIte,
    Fin.reduceEq, mul_one, mul_zero, add_zero, sub_zero, quadEdgeEquiv_zero, smul_eq_mul] at heval
  have hneg := planarQuadSignedArea_zero_mul_one_neg hncol_triple hinter
  have habs_prod : -(planarQuadSignedArea q 0 * planarQuadSignedArea q 1) =
      |planarQuadSignedArea q 0| * |planarQuadSignedArea q 1| := by
    rw [← abs_mul, abs_of_neg hneg]
  have hα0 : |planarQuadSignedArea q 0| =
      quadDistVec q 3 * quadDistVec q 4 * quadDistVec q 5 / (4 * R) := by
    rw [planarQuadSignedArea_zero]
    exact abs_half_planarCross_eq_prod_div_four_radius hR
      (hsph (Set.mem_range_self 1)) (hsph (Set.mem_range_self 2)) (hsph (Set.mem_range_self 3))
      (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
  have hα1 : |planarQuadSignedArea q 1| =
      quadDistVec q 1 * quadDistVec q 2 * quadDistVec q 5 / (4 * R) := by
    rw [planarQuadSignedArea_one, abs_neg]
    exact abs_half_planarCross_eq_prod_div_four_radius hR
      (hsph (Set.mem_range_self 0)) (hsph (Set.mem_range_self 2)) (hsph (Set.mem_range_self 3))
      (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
  have hprod6 : ∏ e : Fin 6, quadDistVec q e =
      quadDistVec q 0 * quadDistVec q 1 * quadDistVec q 2 *
        quadDistVec q 3 * quadDistVec q 4 * quadDistVec q 5 := Fin.prod_univ_six _
  have hlhs : -64 * quadDistVec q 0 * planarQuadSignedArea q 0 * planarQuadSignedArea q 1 =
      ((4 / R ^ 2) * ∏ e : Fin 6, quadDistVec q e) * quadDistVec q 5 := by
    calc
      -64 * quadDistVec q 0 * planarQuadSignedArea q 0 * planarQuadSignedArea q 1
          = 64 * quadDistVec q 0 * (-(planarQuadSignedArea q 0 * planarQuadSignedArea q 1)) := by
            ring
      _ = 64 * quadDistVec q 0 * (|planarQuadSignedArea q 0| * |planarQuadSignedArea q 1|) := by
            rw [habs_prod]
      _ = ((4 / R ^ 2) * ∏ e : Fin 6, quadDistVec q e) * quadDistVec q 5 := by
            rw [hα0, hα1, hprod6]
            field_simp [hR.ne']
            ring
  rw [hlhs] at heval
  exact mul_right_cancel₀ (hr_real.pos 5).ne' heval.symm

/-- **Strict positivity of Pech's cofactor**: for every realizable six-edge vector `r` satisfying
`ptolemyPoly r = 0`, `0 < pechQPoly r`. -/
theorem pechQPoly_pos_of_isQuadRealizable_of_ptolemyPoly_eq_zero {r : EuclideanSpace ℝ (Fin 6)}
    (hr : IsQuadRealizable r) (hp : ptolemyPoly r = 0) : 0 < pechQPoly r := by
  have hcm0 : cayleyMengerFour r = 0 :=
    (cayleyMengerFour_eq_zero_and_pechKPoly_eq_zero_of_ptolemyPoly_eq_zero hr.2.1 hp).1
  obtain ⟨q, hncol, rfl⟩ :=
    (isQuadRealizable_and_cayleyMengerFour_eq_zero_iff_exists_planar r).mp ⟨hr, hcm0⟩
  have hinj : Function.Injective q := hr.2.2.injective_of_quadDistVec
  have hncol_range : ¬ Collinear ℝ (Set.range q) := by
    intro hcol
    refine hncol 0 1 2 (by decide) (by decide) (by decide) (hcol.subset ?_)
    rintro _ (rfl | rfl | rfl) <;> exact Set.mem_range_self _
  obtain ⟨hcosph, hinter⟩ := (ptolemyPoly_quadDistVec_eq_zero_iff hinj hncol_range).mp hp
  obtain ⟨c, R, hcr⟩ := hcosph
  have hsph : Set.range q ⊆ Metric.sphere c R := fun p hp' ↦ Metric.mem_sphere.mpr (hcr p hp')
  have hR_pos : 0 < R := by
    have hd0 : dist (q 0) c = R := hcr (q 0) (Set.mem_range_self 0)
    have hd1 : dist (q 1) c = R := hcr (q 1) (Set.mem_range_self 1)
    have h01 : 0 < dist (q 0) (q 1) := hr.pos 0
    have htri := dist_triangle_right (q 0) (q 1) c
    linarith
  have hid := two_mul_pechQPoly_quadDistVec_eq hinj hsph hR_pos hinter
  have hprod_pos : 0 < ∏ e : Fin 6, quadDistVec q e :=
    Finset.prod_pos fun e _ ↦ hr.pos e
  have hrhs_pos : 0 < (4 / R ^ 2) * ∏ e : Fin 6, quadDistVec q e := by positivity
  linarith

/-- Dot-notation alias of `pechQPoly_pos_of_isQuadRealizable_of_ptolemyPoly_eq_zero`. -/
theorem IsQuadRealizable.pechQPoly_pos {r : EuclideanSpace ℝ (Fin 6)} (hr : IsQuadRealizable r)
    (hp : ptolemyPoly r = 0) : 0 < pechQPoly r :=
  pechQPoly_pos_of_isQuadRealizable_of_ptolemyPoly_eq_zero hr hp

end CircumradiusAndPositivity

/-! ### 5. Domain-authentic planar, spatial, and non-metric witnesses -/

section Witnesses

/-- Vertices `(0, 0), (1, 0), (1, 1), (0, 1)` of the unit square in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitSquareQuad : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => WithLp.toLp 2 ![1, 1]
  | 3 => WithLp.toLp 2 ![0, 1]

/-- Definitional unfolding of `EuclideanGeometry.unitSquareQuad`. -/
theorem unitSquareQuad_def (i : Fin 4) :
    unitSquareQuad i =
      match i with
      | 0 => WithLp.toLp 2 ![0, 0]
      | 1 => WithLp.toLp 2 ![1, 0]
      | 2 => WithLp.toLp 2 ![1, 1]
      | 3 => WithLp.toLp 2 ![0, 1] := by
  fin_cases i <;> rfl

/-- Vertices `(1, 0), (0, 2), (-1, 0), (0, -2)` of a non-cyclic convex rhombus in
`EuclideanSpace ℝ (Fin 2)` with diagonals of lengths `2` and `4`. -/
noncomputable def rhombusQuad : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 2]
  | 2 => WithLp.toLp 2 ![-1, 0]
  | 3 => WithLp.toLp 2 ![0, -2]

/-- Definitional unfolding of `EuclideanGeometry.rhombusQuad`. -/
theorem rhombusQuad_def (i : Fin 4) :
    rhombusQuad i =
      match i with
      | 0 => WithLp.toLp 2 ![1, 0]
      | 1 => WithLp.toLp 2 ![0, 2]
      | 2 => WithLp.toLp 2 ![-1, 0]
      | 3 => WithLp.toLp 2 ![0, -2] := by
  fin_cases i <;> rfl

/-- Strictly positive six-edge vector `(1, 1, 1, 1, 1, 3)` violating the triangle inequality on
`{0, 2, 3}`. -/
noncomputable def metricViolatingVec : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![1, 1, 1, 1, 1, 3]

/-- Definitional unfolding of `EuclideanGeometry.metricViolatingVec`. -/
theorem metricViolatingVec_def :
    metricViolatingVec = WithLp.toLp 2 ![1, 1, 1, 1, 1, 3] := rfl

/-- Six-edge vector `(1, 7/4, 1, 1, 7/4, 1)` satisfying `SatisfiesStrictQuadTriangle` on all four
triangles while violating `0 ≤ cayleyMengerFour` and `0 ≤ ptolemyPoly`. -/
noncomputable def cayleyMengerViolatingVec : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![1, 7 / 4, 1, 1, 7 / 4, 1]

/-- Definitional unfolding of `EuclideanGeometry.cayleyMengerViolatingVec`. -/
theorem cayleyMengerViolatingVec_def :
    cayleyMengerViolatingVec = WithLp.toLp 2 ![1, 7 / 4, 1, 1, 7 / 4, 1] := rfl

private lemma fin2_dist_eq_sqrt_coord (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_eq_norm, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring_nf

/-- Positive planar witness: `unitSquareQuad` is cospherical with intersecting open diagonals, has
realizable distance vector, `ptolemyPoly = 0`, `cayleyMengerFour = 0`, and `pechQPoly = 8 > 0`. -/
theorem isQuadRealizable_and_ptolemyPoly_eq_zero_unitSquareQuad :
    Cospherical (Set.range unitSquareQuad) ∧
      (openSegment ℝ (unitSquareQuad 0) (unitSquareQuad 2) ∩
        openSegment ℝ (unitSquareQuad 1) (unitSquareQuad 3)).Nonempty ∧
      IsQuadRealizable (quadDistVec unitSquareQuad) ∧
      ptolemyPoly (quadDistVec unitSquareQuad) = 0 ∧
      pechQPoly (quadDistVec unitSquareQuad) = 8 := by
  have hd0 : quadDistVec unitSquareQuad 0 = 1 := by
    simp [quadDistVec_apply, unitSquareQuad, fin2_dist_eq_sqrt_coord]
  have hd1 : quadDistVec unitSquareQuad 1 = Real.sqrt 2 := by
    simp [quadDistVec_apply, unitSquareQuad, fin2_dist_eq_sqrt_coord]; norm_num
  have hd2 : quadDistVec unitSquareQuad 2 = 1 := by
    simp [quadDistVec_apply, unitSquareQuad, fin2_dist_eq_sqrt_coord]
  have hd3 : quadDistVec unitSquareQuad 3 = 1 := by
    simp [quadDistVec_apply, unitSquareQuad, fin2_dist_eq_sqrt_coord]
  have hd4 : quadDistVec unitSquareQuad 4 = Real.sqrt 2 := by
    simp [quadDistVec_apply, unitSquareQuad, fin2_dist_eq_sqrt_coord]; norm_num
  have hd5 : quadDistVec unitSquareQuad 5 = 1 := by
    simp [quadDistVec_apply, unitSquareQuad, fin2_dist_eq_sqrt_coord]
  have hcosph : Cospherical (Set.range unitSquareQuad) := by
    refine ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], Real.sqrt (1 / 2), ?_⟩
    rintro _ ⟨i, rfl⟩
    fin_cases i <;>
      · rw [fin2_dist_eq_sqrt_coord]
        congr 1
        simp [unitSquareQuad]
        norm_num
  have hinj : Function.Injective unitSquareQuad := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [unitSquareQuad] at hij ⊢
  have hinter : (openSegment ℝ (unitSquareQuad 0) (unitSquareQuad 2) ∩
      openSegment ℝ (unitSquareQuad 1) (unitSquareQuad 3)).Nonempty := by
    refine ⟨AffineMap.lineMap (unitSquareQuad 0) (unitSquareQuad 2) (1 / 2 : ℝ), ?_, ?_⟩
    · rw [openSegment_eq_image_lineMap]
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    · rw [openSegment_eq_image_lineMap]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      ext c
      (fin_cases c <;> simp [AffineMap.lineMap_apply_module, unitSquareQuad]); norm_num
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
  have hsq2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  refine ⟨hcosph, hinter, cospherical_imp_isQuadRealizable hinj hcosph, ?_, ?_⟩
  · rw [ptolemyPoly_def, hd0, hd1, hd2, hd3, hd4, hd5, hsq2]; ring
  · rw [pechQPoly_def, hd0, hd1, hd2, hd3, hd4, hd5, hsq2', hsq2]; ring

/-- Negative planar cyclic witness: `rhombusQuad` is convex with intersecting open diagonals and
realizable distance vector, yet `ptolemyPoly (quadDistVec rhombusQuad) = 2 > 0` and its vertices
are not cospherical. -/
theorem ptolemyPoly_pos_and_not_cospherical_rhombusQuad :
    IsQuadRealizable (quadDistVec rhombusQuad) ∧
      (openSegment ℝ (rhombusQuad 0) (rhombusQuad 2) ∩
        openSegment ℝ (rhombusQuad 1) (rhombusQuad 3)).Nonempty ∧
      ptolemyPoly (quadDistVec rhombusQuad) = 2 ∧
      ¬ Cospherical (Set.range rhombusQuad) := by
  have hd0 : quadDistVec rhombusQuad 0 = Real.sqrt 5 := by
    simp [quadDistVec_apply, rhombusQuad, fin2_dist_eq_sqrt_coord]; norm_num
  have hd1 : quadDistVec rhombusQuad 1 = 2 := by
    rw [quadDistVec_apply, quadEdgeEquiv_one, fin2_dist_eq_sqrt_coord]
    simp [rhombusQuad]; norm_num
  have hd2 : quadDistVec rhombusQuad 2 = Real.sqrt 5 := by
    simp [quadDistVec_apply, rhombusQuad, fin2_dist_eq_sqrt_coord]; norm_num
  have hd3 : quadDistVec rhombusQuad 3 = Real.sqrt 5 := by
    simp [quadDistVec_apply, rhombusQuad, fin2_dist_eq_sqrt_coord]; norm_num
  have hd4 : quadDistVec rhombusQuad 4 = 4 := by
    rw [quadDistVec_apply, quadEdgeEquiv_four, fin2_dist_eq_sqrt_coord]
    simp [rhombusQuad]; norm_num
  have hd5 : quadDistVec rhombusQuad 5 = Real.sqrt 5 := by
    simp [quadDistVec_apply, rhombusQuad, fin2_dist_eq_sqrt_coord]; norm_num
  have hncol : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
      ¬ Collinear ℝ ({rhombusQuad i, rhombusQuad j, rhombusQuad k} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    intro i j k hij hjk hik
    rw [← planarCross_ne_zero_iff_not_collinear]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (try exact False.elim (hij rfl)) <;>
      (try exact False.elim (hjk rfl)) <;>
      (try exact False.elim (hik rfl)) <;>
      simp [planarCross_def, rhombusQuad] <;> norm_num
  have hinj : Function.Injective rhombusQuad :=
    ((satisfiesStrictQuadTriangle_quadDistVec_iff rhombusQuad).mpr hncol).injective_of_quadDistVec
  have hncol_range : ¬ Collinear ℝ (Set.range rhombusQuad) := by
    intro hcol
    refine hncol 0 1 2 (by decide) (by decide) (by decide) (hcol.subset ?_)
    rintro _ (rfl | rfl | rfl) <;> exact Set.mem_range_self _
  have hinter : (openSegment ℝ (rhombusQuad 0) (rhombusQuad 2) ∩
      openSegment ℝ (rhombusQuad 1) (rhombusQuad 3)).Nonempty := by
    refine ⟨0, ?_, ?_⟩
    · rw [openSegment_eq_image_lineMap]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      ext c
      (fin_cases c <;> simp [AffineMap.lineMap_apply_module, rhombusQuad]); norm_num
    · rw [openSegment_eq_image_lineMap]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      ext c
      (fin_cases c <;> simp [AffineMap.lineMap_apply_module, rhombusQuad]); norm_num
  have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by positivity)
  have hpt : ptolemyPoly (quadDistVec rhombusQuad) = 2 := by
    rw [ptolemyPoly_def, hd0, hd1, hd2, hd3, hd4, hd5, hsq5]; ring
  refine ⟨⟨quadDistVec_apply_nonneg _, cayleyMengerFour_quadDistVec_nonneg _,
    (satisfiesStrictQuadTriangle_quadDistVec_iff _).mpr hncol⟩, hinter, hpt, ?_⟩
  intro hcosph
  have hp0 := (ptolemyPoly_quadDistVec_eq_zero_iff hinj hncol_range).mpr ⟨hcosph, hinter⟩
  linarith

/-- Spatial non-planar witness: `regularTetrahedronVertices` in `EuclideanSpace ℝ (Fin 3)` has
`IsQuadRealizable`, `cayleyMengerFour = 2048 > 0`, and `ptolemyPoly = 8 > 0`. -/
theorem isQuadRealizable_and_cayleyMengerFour_pos_regularTetrahedron :
    IsQuadRealizable (quadDistVec regularTetrahedronVertices) ∧
      cayleyMengerFour (quadDistVec regularTetrahedronVertices) = 2048 ∧
      ptolemyPoly (quadDistVec regularTetrahedronVertices) = 8 := by
  have hcm : cayleyMengerFour (quadDistVec regularTetrahedronVertices) = 2048 := by
    have hbridge := cayleyMengerDet_eq_cayleyMengerFour regularTetrahedron
    have hdet := regularTetrahedron.cayleyMengerDet_three
    rw [volume_regularTetrahedron] at hdet
    change regularTetrahedron.cayleyMengerDet =
      cayleyMengerFour (quadDistVec regularTetrahedronVertices) at hbridge
    linarith
  have hd_sq : ∀ e : Fin 6, quadDistVec regularTetrahedronVertices e ^ 2 = 8 := by
    intro e
    rw [quadDistVec_apply, dist_eq_norm, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases e <;>
      simp [regularTetrahedronVertices_def] <;>
      norm_num
  have hd_eq : ∀ e : Fin 6, quadDistVec regularTetrahedronVertices e = Real.sqrt 8 := by
    intro e
    rw [← Real.sqrt_sq (quadDistVec_apply_nonneg _ e), hd_sq e]
  have hncol : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
      ¬ Collinear ℝ ({regularTetrahedronVertices i, regularTetrahedronVertices j,
        regularTetrahedronVertices k} : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro i j k hij hjk hik
    rw [← affineIndependent_iff_not_collinear_set]
    have hinj_idx : Function.Injective ![i, j, k] := by
      intro a b hab
      rcases a with ⟨_ | _ | _ | _, ha⟩ <;> rcases b with ⟨_ | _ | _ | _, hb⟩ <;>
        (try omega) <;> dsimp at hab
      · exact False.elim (hij hab)
      · exact False.elim (hik hab)
      · exact False.elim (hij hab.symm)
      · exact False.elim (hjk hab)
      · exact False.elim (hik hab.symm)
      · exact False.elim (hjk hab.symm)
    have hcomp := affineIndependent_regularTetrahedronVertices.comp_embedding ⟨![i, j, k], hinj_idx⟩
    convert hcomp using 1
    ext x
    fin_cases x <;> rfl
  refine ⟨⟨quadDistVec_apply_nonneg _, by linarith,
    (satisfiesStrictQuadTriangle_quadDistVec_iff _).mpr hncol⟩, hcm, ?_⟩
  rw [ptolemyPoly_def]
  simp only [hd_eq, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 8)]
  ring

/-- Non-metric sharpness witnesses on `EuclideanSpace ℝ (Fin 6)`:
* `metricViolatingVec` has strictly positive coordinates yet fails `SatisfiesStrictQuadTriangle`
  (and hence fails `IsQuadRealizable`).
* `cayleyMengerViolatingVec` satisfies `SatisfiesStrictQuadTriangle` yet has
  `cayleyMengerFour < 0` and `ptolemyPoly < 0`, hence fails `IsQuadRealizable`. -/
theorem not_satisfiesStrictQuadTriangle_and_not_isQuadRealizable_witnesses :
    ((∀ e : Fin 6, 0 < metricViolatingVec e) ∧
      ¬ SatisfiesStrictQuadTriangle metricViolatingVec ∧
      ¬ IsQuadRealizable metricViolatingVec) ∧
    (SatisfiesStrictQuadTriangle cayleyMengerViolatingVec ∧
      cayleyMengerFour cayleyMengerViolatingVec < 0 ∧
      ptolemyPoly cayleyMengerViolatingVec < 0 ∧
      ¬ IsQuadRealizable cayleyMengerViolatingVec) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro e
    fin_cases e <;> simp [metricViolatingVec]
  · intro hst
    have h := hst 2 0 3 (by decide) (by decide) (by decide)
    simp [metricViolatingVec] at h
    linarith
  · intro hr
    have h := hr.2.2 2 0 3 (by decide) (by decide) (by decide)
    simp [metricViolatingVec] at h
    linarith
  · intro i j k hij hjk hik
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (try contradiction) <;>
      simp [cayleyMengerViolatingVec] <;> norm_num
  · rw [cayleyMengerFour_eq_poly]
    simp [cayleyMengerViolatingVec]
    norm_num
  · rw [ptolemyPoly_def]
    simp [cayleyMengerViolatingVec]
    norm_num
  · intro hr
    have hcm : cayleyMengerFour cayleyMengerViolatingVec < 0 := by
      rw [cayleyMengerFour_eq_poly]
      simp [cayleyMengerViolatingVec]
      norm_num
    linarith [hr.2.1]

end Witnesses

end EuclideanGeometry
