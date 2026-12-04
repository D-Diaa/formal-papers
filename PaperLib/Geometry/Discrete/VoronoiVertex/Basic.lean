module

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# Voronoi Vertices, Circumcenter Linear Systems, and Smooth Non-Degeneracy

Linear-system formulation, nonsingularity characterization, circumcenter and Voronoi-cell
identifications, overdetermined cospherical degeneracy, and smooth ($C^\infty$) dependence for
Voronoi vertices of $(d + 1)$ sites in $d$-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)`.

## Main definitions

- `PaperLib.EuclideanGeometry.voronoiMatrix`: the $d \times d$ site-difference matrix of
  $(d + 1)$ sites.
- `PaperLib.EuclideanGeometry.voronoiRhs`: the $d$-vector of squared-norm differences.
- `PaperLib.EuclideanGeometry.voronoiVertex`: the linear-system Voronoi vertex (circumcenter) of
  $(d + 1)$ sites.

## Main results

- `PaperLib.EuclideanGeometry.voronoiMatrix_apply`,
  `PaperLib.EuclideanGeometry.voronoiRhs_apply`,
  `PaperLib.EuclideanGeometry.voronoiVertex_apply`: entrywise and coordinate evaluation lemmas.
- `PaperLib.EuclideanGeometry.voronoiMatrix_mulVec_eq_iff_dist_sq`,
  `PaperLib.EuclideanGeometry.voronoiMatrix_mulVec_eq_iff`: equidistance equivalences for the
  linear system.
- `PaperLib.EuclideanGeometry.isUnit_det_voronoiMatrix_iff_affineIndependent`,
  `PaperLib.EuclideanGeometry.voronoiMatrix_det_ne_zero_iff_affineIndependent`: nonsingularity
  characterizations via affine independence.
- `PaperLib.EuclideanGeometry.dist_voronoiVertex_eq`,
  `PaperLib.EuclideanGeometry.eq_voronoiVertex_of_dist_eq`,
  `PaperLib.EuclideanGeometry.existsUnique_dist_eq_of_affineIndependent`,
  `PaperLib.EuclideanGeometry.voronoiVertex_eq_circumcenter`,
  `PaperLib.EuclideanGeometry.voronoiVertex_mem_voronoiCell`: uniqueness, simplex circumcenter
  coincidence, and closed Voronoi cell membership.
- `PaperLib.EuclideanGeometry.cospherical_iff_exists_dist_eq`,
  `PaperLib.EuclideanGeometry.mem_sphere_voronoiVertex_of_cospherical`,
  `PaperLib.EuclideanGeometry.cospherical_iff_dist_last_voronoiVertex_eq`: overdetermined
  cospherical degeneracy criteria for $(d + 2)$ sites.
- `PaperLib.EuclideanGeometry.contDiff_det_voronoiMatrix`,
  `PaperLib.EuclideanGeometry.isOpen_det_voronoiMatrix_ne_zero`,
  `PaperLib.EuclideanGeometry.contDiffOn_voronoiVertex`,
  `PaperLib.EuclideanGeometry.differentiableAt_voronoiVertex`: $C^\infty$ smoothness and Fréchet
  differentiability on the non-degenerate open locus.

## References

- Franz Aurenhammer, *Voronoi diagrams—a survey of a fundamental geometric data structure*,
  ACM Computing Surveys 23 (1991), no. 3, 345–405, DOI `10.1145/116873.116880`.
- Franz Aurenhammer, Rolf Klein, and Der-Tsai Lee,
  *Voronoi Diagrams and Delaunay Triangulations*, World Scientific, 2012, DOI `10.1142/8685`.
- Jiří Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics, vol. 212,
  Springer, 2002, DOI `10.1007/978-1-4613-0039-7`.
-/

public section

open scoped Real InnerProductSpace Matrix EuclideanSpace
open EuclideanGeometry (Cospherical)

namespace PaperLib.EuclideanGeometry

variable {d : ℕ}

/-! ### Linear-System Formulation of Voronoi Vertices -/

/-- The `d × d` site-difference matrix of `(d + 1)` sites
`x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)`, whose `i`-th row has entries
`x i.succ j - x 0 j`. -/
def voronoiMatrix (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ x i.succ j - x 0 j

/-- Entrywise evaluation of `PaperLib.EuclideanGeometry.voronoiMatrix`. -/
@[grind =]
theorem voronoiMatrix_apply (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    voronoiMatrix x i j = x i.succ j - x 0 j := by
  rfl

/-- The `d`-vector of squared-norm differences associated to `(d + 1)` sites
`x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)`, with `i`-th coordinate
`‖x i.succ‖ ^ 2 - ‖x 0‖ ^ 2`. -/
noncomputable def voronoiRhs (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    Fin d → ℝ :=
  fun i ↦ ‖x i.succ‖ ^ 2 - ‖x 0‖ ^ 2

/-- Coordinate evaluation of `PaperLib.EuclideanGeometry.voronoiRhs`. -/
@[grind =]
theorem voronoiRhs_apply (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    voronoiRhs x i = ‖x i.succ‖ ^ 2 - ‖x 0‖ ^ 2 := by
  rfl

/-- The Voronoi vertex (circumcenter) of `(d + 1)` sites
`x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)`, defined by solving the linear system
`(voronoiMatrix x) *ᵥ v = (1 / 2 : ℝ) • voronoiRhs x`. When `voronoiMatrix x` is singular,
Mathlib's matrix inverse returns `0`. -/
noncomputable def voronoiVertex (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((1 / 2 : ℝ) • ((voronoiMatrix x)⁻¹ *ᵥ voronoiRhs x))

/-- Coordinate evaluation of `PaperLib.EuclideanGeometry.voronoiVertex`. -/
@[grind =]
theorem voronoiVertex_apply (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    voronoiVertex x i = (1 / 2 : ℝ) * ((voronoiMatrix x)⁻¹ *ᵥ voronoiRhs x) i := by
  rfl

/-! ### Equidistance and Affine-Independence Equivalences -/

private lemma euclideanSpace_norm_sq (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 = ∑ j : Fin d, u j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma euclideanSpace_dist_sq (u w : EuclideanSpace ℝ (Fin d)) :
    dist u w ^ 2 = ‖u‖ ^ 2 - 2 * (∑ j : Fin d, w j * u j) + ‖w‖ ^ 2 := by
  rw [dist_eq_norm, euclideanSpace_norm_sq]
  have hexp :
      ∑ j : Fin d, (u - w) j ^ 2 =
        ∑ j : Fin d, (u j ^ 2 - 2 * (w j * u j) + w j ^ 2) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.sub_apply]
    ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← euclideanSpace_norm_sq, ← euclideanSpace_norm_sq]

/-- Squared-distance equidistance equivalence: for any `v : EuclideanSpace ℝ (Fin d)`, the linear
system `(voronoiMatrix x).mulVec v.ofLp = (1 / 2 : ℝ) • voronoiRhs x` holds if and only if
`dist v (x i) ^ 2 = dist v (x 0) ^ 2` for every `i : Fin (d + 1)`. -/
theorem voronoiMatrix_mulVec_eq_iff_dist_sq
    (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    (voronoiMatrix x).mulVec v.ofLp = (1 / 2 : ℝ) • voronoiRhs x ↔
      ∀ i : Fin (d + 1), dist v (x i) ^ 2 = dist v (x 0) ^ 2 := by
  rw [funext_iff, Fin.forall_fin_succ]
  simp only [true_and]
  refine forall_congr' fun i ↦ ?_
  have hdiff :
      dist v (x i.succ) ^ 2 - dist v (x 0) ^ 2 =
        voronoiRhs x i - 2 * ((voronoiMatrix x).mulVec v.ofLp i) := by
    rw [euclideanSpace_dist_sq v (x i.succ), euclideanSpace_dist_sq v (x 0), voronoiRhs_apply,
      Matrix.mulVec, dotProduct]
    have hsum :
        ∑ j : Fin d, voronoiMatrix x i j * v.ofLp j =
          (∑ j : Fin d, x i.succ j * v j) - (∑ j : Fin d, x 0 j * v j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [voronoiMatrix_apply]
      change (x i.succ j - x 0 j) * v j = x i.succ j * v j - x 0 j * v j
      ring
    rw [hsum]
    ring
  simp only [Pi.smul_apply, smul_eq_mul, voronoiRhs_apply] at hdiff ⊢
  constructor
  · intro hi
    have hzero : dist v (x i.succ) ^ 2 - dist v (x 0) ^ 2 = 0 := by
      rw [hdiff, hi]
      ring
    exact sub_eq_zero.mp hzero
  · intro hi
    linarith [hdiff, hi]

/-- Linear-system equidistance equivalence: for any `v : EuclideanSpace ℝ (Fin d)`,
`(voronoiMatrix x).mulVec v.ofLp = (1 / 2 : ℝ) • voronoiRhs x` holds if and only if
`dist v (x i) = dist v (x 0)` for every `i : Fin (d + 1)`. -/
theorem voronoiMatrix_mulVec_eq_iff
    (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    (voronoiMatrix x).mulVec v.ofLp = (1 / 2 : ℝ) • voronoiRhs x ↔
      ∀ i : Fin (d + 1), dist v (x i) = dist v (x 0) := by
  rw [voronoiMatrix_mulVec_eq_iff_dist_sq]
  refine forall_congr' fun i ↦ ?_
  exact sq_eq_sq₀ (dist_nonneg (x := v) (y := x i)) (dist_nonneg (x := v) (y := x 0))

private def finSuccSubtypeEquiv (d : ℕ) : Fin d ≃ {k : Fin (d + 1) // k ≠ 0} where
  toFun i := ⟨i.succ, Fin.succ_ne_zero i⟩
  invFun k := k.1.pred k.2
  left_inv i := Fin.pred_succ i
  right_inv k := Subtype.ext (Fin.succ_pred k.1 k.2)

/-- Nonsingularity / affine-independence equivalence (unit determinant form):
`IsUnit (voronoiMatrix x).det` if and only if `AffineIndependent ℝ x`. -/
theorem isUnit_det_voronoiMatrix_iff_affineIndependent
    (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    IsUnit (voronoiMatrix x).det ↔ AffineIndependent ℝ x := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  let e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  have hrow :
      (voronoiMatrix x).row =
        (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin d → ℝ)) ∘
          (fun i : Fin d ↦ x i.succ - x 0) := by
    ext i j
    rfl
  rw [hrow, e.linearIndependent_iff, affineIndependent_iff_linearIndependent_vsub ℝ x 0]
  · have hcomp :
        (fun i : Fin d ↦ x i.succ - x 0) =
          (fun k : {k : Fin (d + 1) // k ≠ 0} ↦ x k -ᵥ x 0) ∘ finSuccSubtypeEquiv d := by
      ext i j
      rfl
    rw [hcomp]
    exact linearIndependent_equiv (finSuccSubtypeEquiv d)
  · exact LinearEquiv.ker e

/-- Nonsingularity / affine-independence equivalence (nonzero determinant form):
`(voronoiMatrix x).det ≠ 0` if and only if `AffineIndependent ℝ x`. -/
theorem voronoiMatrix_det_ne_zero_iff_affineIndependent
    (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    (voronoiMatrix x).det ≠ 0 ↔ AffineIndependent ℝ x := by
  rw [← isUnit_iff_ne_zero]
  exact isUnit_det_voronoiMatrix_iff_affineIndependent x

/-! ### Uniqueness, Circumcenter Coincidence, and Voronoi Cell Membership -/

/-- When `(d + 1)` sites `x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)` are affinely independent,
`voronoiVertex x` is equidistant from all `d + 1` sites. -/
theorem dist_voronoiVertex_eq {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : AffineIndependent ℝ x) (i : Fin (d + 1)) :
    dist (voronoiVertex x) (x i) = dist (voronoiVertex x) (x 0) := by
  refine (voronoiMatrix_mulVec_eq_iff x (voronoiVertex x)).mp ?_ i
  have hunit : IsUnit (voronoiMatrix x).det :=
    (isUnit_det_voronoiMatrix_iff_affineIndependent x).mpr hx
  change (voronoiMatrix x).mulVec ((1 / 2 : ℝ) • ((voronoiMatrix x)⁻¹ *ᵥ voronoiRhs x)) =
    (1 / 2 : ℝ) • voronoiRhs x
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Uniqueness of the equidistant point: if `x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)` is
affinely independent and `v` is equidistant from all `d + 1` sites, then `v = voronoiVertex x`. -/
theorem eq_voronoiVertex_of_dist_eq {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : AffineIndependent ℝ x) {v : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i : Fin (d + 1), dist v (x i) = dist v (x 0)) :
    v = voronoiVertex x := by
  have hmul : (voronoiMatrix x).mulVec v.ofLp = (1 / 2 : ℝ) • voronoiRhs x :=
    (voronoiMatrix_mulVec_eq_iff x v).mpr hv
  have hunit : IsUnit (voronoiMatrix x).det :=
    (isUnit_det_voronoiMatrix_iff_affineIndependent x).mpr hx
  have hofLp : v.ofLp = (voronoiVertex x).ofLp := by
    calc
      v.ofLp = (1 : Matrix (Fin d) (Fin d) ℝ).mulVec v.ofLp := (Matrix.one_mulVec v.ofLp).symm
      _ = ((voronoiMatrix x)⁻¹ * voronoiMatrix x).mulVec v.ofLp := by
          rw [Matrix.nonsing_inv_mul _ hunit]
      _ = (voronoiMatrix x)⁻¹.mulVec ((voronoiMatrix x).mulVec v.ofLp) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = (voronoiMatrix x)⁻¹.mulVec ((1 / 2 : ℝ) • voronoiRhs x) := by rw [hmul]
      _ = (1 / 2 : ℝ) • ((voronoiMatrix x)⁻¹.mulVec (voronoiRhs x)) :=
          Matrix.mulVec_smul _ _ _
      _ = (voronoiVertex x).ofLp := rfl
  exact WithLp.ofLp_injective 2 hofLp

/-- Existence and uniqueness of the point equidistant from `(d + 1)` affinely independent sites
in `EuclideanSpace ℝ (Fin d)`. -/
theorem existsUnique_dist_eq_of_affineIndependent {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : AffineIndependent ℝ x) :
    ∃! v : EuclideanSpace ℝ (Fin d), ∀ i : Fin (d + 1), dist v (x i) = dist v (x 0) :=
  ⟨voronoiVertex x, dist_voronoiVertex_eq hx, fun _ hv ↦ eq_voronoiVertex_of_dist_eq hx hv⟩

/-- Coincidence with the simplex circumcenter: for any affinely independent family
`x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)`, `voronoiVertex x` equals the circumcenter of the
`d`-simplex `⟨x, hx⟩`. -/
theorem voronoiVertex_eq_circumcenter {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : AffineIndependent ℝ x) :
    voronoiVertex x =
      (⟨x, hx⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumcenter := by
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d := ⟨x, hx⟩
  have htop : affineSpan ℝ (Set.range x) = ⊤ :=
    hx.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Fintype.card_fin])
  have hmem : voronoiVertex x ∈ affineSpan ℝ (Set.range s.points) := by
    change voronoiVertex x ∈ affineSpan ℝ (Set.range x)
    rw [htop]
    exact AffineSubspace.mem_top ℝ (EuclideanSpace ℝ (Fin d)) _
  refine s.eq_circumcenter_of_dist_eq hmem (r := dist (voronoiVertex x) (x 0)) fun i ↦ ?_
  rw [dist_comm]
  exact dist_voronoiVertex_eq hx i

/-- Closed Voronoi cell membership: if `x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)` is affinely
independent and no site in `S` is strictly closer to `voronoiVertex x` than `x 0`, then
`voronoiVertex x` lies in `Metric.voronoiCell S (x i)` for every `i : Fin (d + 1)`. -/
theorem voronoiVertex_mem_voronoiCell {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : AffineIndependent ℝ x) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ y ∈ S, dist (voronoiVertex x) (x 0) ≤ dist (voronoiVertex x) y)
    (i : Fin (d + 1)) :
    voronoiVertex x ∈ Metric.voronoiCell S (x i) := by
  rw [Metric.mem_voronoiCell_iff]
  intro y hy
  rw [dist_voronoiVertex_eq hx i]
  exact hS y hy

/-! ### Overdetermined Cospherical Degeneracy for `(d + 2)` Sites -/

/-- A family `y : Fin (d + 2) → EuclideanSpace ℝ (Fin d)` has cospherical range if and only if
there exists `v : EuclideanSpace ℝ (Fin d)` equidistant from all `d + 2` sites. -/
theorem cospherical_iff_exists_dist_eq (y : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) :
    Cospherical (Set.range y) ↔
      ∃ v : EuclideanSpace ℝ (Fin d), ∀ i : Fin (d + 2), dist v (y i) = dist v (y 0) := by
  constructor
  · rintro ⟨v, r, hv⟩
    refine ⟨v, fun i ↦ ?_⟩
    rw [dist_comm v (y i), dist_comm v (y 0), hv (y i) ⟨i, rfl⟩, hv (y 0) ⟨0, rfl⟩]
  · rintro ⟨v, hv⟩
    refine ⟨v, dist v (y 0), ?_⟩
    rintro p ⟨i, rfl⟩
    rw [dist_comm, hv i]

/-- Overdetermined cospherical condition: if `y : Fin (d + 2) → EuclideanSpace ℝ (Fin d)` has
affinely independent `(d + 1)`-prefix `y ∘ Fin.castSucc` and all `d + 2` sites are equidistant from
`v`, then `v` equals `voronoiVertex (y ∘ Fin.castSucc)` and the `(d + 2)`-th site
`y (Fin.last (d + 1))` lies at the exact same distance from `voronoiVertex (y ∘ Fin.castSucc)`. -/
theorem mem_sphere_voronoiVertex_of_cospherical {y : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (hy : AffineIndependent ℝ (y ∘ Fin.castSucc)) {v : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i : Fin (d + 2), dist v (y i) = dist v (y 0)) :
    v = voronoiVertex (y ∘ Fin.castSucc) ∧
      dist (voronoiVertex (y ∘ Fin.castSucc)) (y (Fin.last (d + 1))) =
        dist (voronoiVertex (y ∘ Fin.castSucc)) (y 0) := by
  have hv_eq : v = voronoiVertex (y ∘ Fin.castSucc) :=
    eq_voronoiVertex_of_dist_eq hy fun i ↦ hv i.castSucc
  refine ⟨hv_eq, ?_⟩
  simpa [hv_eq] using hv (Fin.last (d + 1))

/-- Single-equation cospherical criterion for `(d + 2)` sites whose first `(d + 1)` sites are
affinely independent: `Cospherical (Set.range y)` holds if and only if `y (Fin.last (d + 1))`
has the same distance to `voronoiVertex (y ∘ Fin.castSucc)` as `y 0`. -/
theorem cospherical_iff_dist_last_voronoiVertex_eq {y : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (hy : AffineIndependent ℝ (y ∘ Fin.castSucc)) :
    Cospherical (Set.range y) ↔
      dist (voronoiVertex (y ∘ Fin.castSucc)) (y (Fin.last (d + 1))) =
        dist (voronoiVertex (y ∘ Fin.castSucc)) (y 0) := by
  rw [cospherical_iff_exists_dist_eq]
  constructor
  · rintro ⟨v, hv⟩
    exact (mem_sphere_voronoiVertex_of_cospherical hy hv).2
  · intro hlast
    refine ⟨voronoiVertex (y ∘ Fin.castSucc), fun i ↦ ?_⟩
    exact Fin.lastCases hlast (fun j ↦ dist_voronoiVertex_eq hy j) i

/-! ### Smoothness ($C^\infty$) on the Non-Degenerate Open Locus -/

private lemma contDiff_siteCoord (i : Fin (d + 1)) (j : Fin d) :
    ContDiff ℝ ⊤ (fun x : Fin (d + 1) → EuclideanSpace ℝ (Fin d) ↦ x i j) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).contDiff.comp
    (contDiff_apply ℝ (fun _ : Fin (d + 1) ↦ EuclideanSpace ℝ (Fin d)) i)

private lemma contDiff_voronoiMatrix_entry (i j : Fin d) :
    ContDiff ℝ ⊤ (fun x : Fin (d + 1) → EuclideanSpace ℝ (Fin d) ↦ voronoiMatrix x i j) := by
  simpa only [voronoiMatrix_apply] using (contDiff_siteCoord i.succ j).sub (contDiff_siteCoord 0 j)

/-- The determinant `x ↦ (voronoiMatrix x).det` is `C^∞` on
`(Fin (d + 1) → EuclideanSpace ℝ (Fin d))`. -/
@[fun_prop]
theorem contDiff_det_voronoiMatrix :
    ContDiff ℝ ⊤ (fun x : Fin (d + 1) → EuclideanSpace ℝ (Fin d) ↦ (voronoiMatrix x).det) :=
  ContDiff.matrix_det contDiff_voronoiMatrix_entry

/-- The non-degenerate locus `{x | (voronoiMatrix x).det ≠ 0}` is open in
`Fin (d + 1) → EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_det_voronoiMatrix_ne_zero :
    IsOpen {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d) | (voronoiMatrix x).det ≠ 0} :=
  isOpen_ne.preimage contDiff_det_voronoiMatrix.continuous

private lemma contDiff_adjugate_voronoiMatrix_entry (i j : Fin d) :
    ContDiff ℝ ⊤
      (fun x : Fin (d + 1) → EuclideanSpace ℝ (Fin d) ↦ (voronoiMatrix x).adjugate i j) := by
  have hexp :
      (fun x : Fin (d + 1) → EuclideanSpace ℝ (Fin d) ↦ (voronoiMatrix x).adjugate i j) =
        fun x ↦ ((voronoiMatrix x).updateRow j (Pi.single i (1 : ℝ))).det := by
    funext x
    exact Matrix.adjugate_apply _ _ _
  rw [hexp]
  refine ContDiff.matrix_det fun k l ↦ ?_
  by_cases hkj : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_apply, hkj, ite_false]
    exact contDiff_voronoiMatrix_entry k l

private lemma contDiff_siteNormSq (i : Fin (d + 1)) :
    ContDiff ℝ ⊤ (fun x : Fin (d + 1) → EuclideanSpace ℝ (Fin d) ↦ ‖x i‖ ^ 2) := by
  have hexp :
      (fun x : Fin (d + 1) → EuclideanSpace ℝ (Fin d) ↦ ‖x i‖ ^ 2) =
        fun x ↦ ∑ j : Fin d, x i j ^ 2 := by
    funext x
    exact euclideanSpace_norm_sq (x i)
  rw [hexp]
  exact ContDiff.sum fun j _ ↦ (contDiff_siteCoord i j).pow 2

private lemma contDiff_voronoiRhs_entry (i : Fin d) :
    ContDiff ℝ ⊤ (fun x : Fin (d + 1) → EuclideanSpace ℝ (Fin d) ↦ voronoiRhs x i) := by
  simpa only [voronoiRhs_apply] using (contDiff_siteNormSq i.succ).sub (contDiff_siteNormSq 0)

/-- The Voronoi vertex map `voronoiVertex` is `C^∞` (`ContDiffOn ℝ ⊤`) on the open locus
`{x | (voronoiMatrix x).det ≠ 0}` of non-degenerate site configurations. -/
@[fun_prop]
theorem contDiffOn_voronoiVertex :
    ContDiffOn ℝ ⊤ (voronoiVertex (d := d)) {x | (voronoiMatrix x).det ≠ 0} := by
  let U : Set (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) := {x | (voronoiMatrix x).det ≠ 0}
  let solFun : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → (Fin d → ℝ) :=
    fun x ↦ (1 / 2 : ℝ) • ((voronoiMatrix x)⁻¹ *ᵥ voronoiRhs x)
  have hsol : ContDiffOn ℝ ⊤ solFun U := by
    rw [contDiffOn_pi]
    intro i
    have hexp :
        (fun x ↦ solFun x i) =
          fun x ↦ (1 / 2 : ℝ) *
            ∑ j : Fin d, ((voronoiMatrix x).det⁻¹ * (voronoiMatrix x).adjugate i j) *
              voronoiRhs x j := by
      funext x
      simp only [solFun, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.inv_def,
        Matrix.smul_apply, Ring.inverse_eq_inv]
    rw [hexp]
    refine contDiffOn_const.mul (ContDiffOn.sum fun j _ ↦ ?_)
    refine ((contDiff_det_voronoiMatrix.contDiffOn.inv fun _ hx ↦ hx).mul
      (contDiff_adjugate_voronoiMatrix_entry i j).contDiffOn).mul
      (contDiff_voronoiRhs_entry j).contDiffOn
  have hcomp :
      (voronoiVertex (d := d)) =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm ∘ solFun := by
    funext x
    rfl
  rw [hcomp]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff.comp_contDiffOn hsol

/-- At any non-degenerate site configuration `(voronoiMatrix x).det ≠ 0`, `voronoiVertex` is
Fréchet differentiable. -/
@[fun_prop]
theorem differentiableAt_voronoiVertex {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : (voronoiMatrix x).det ≠ 0) :
    DifferentiableAt ℝ (voronoiVertex (d := d)) x :=
  ((contDiffOn_voronoiVertex (d := d)).contDiffAt
    (isOpen_det_voronoiMatrix_ne_zero.mem_nhds hx)).differentiableAt (by simp)

/-! ### Concrete $\mathbb{R}^2$ and $\mathbb{R}^3$ Witnesses -/

-- Standard right-triangle 3-site configuration in R^2: (0, 0), (1, 0), (0, 1).
private def triangleSites2D : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

-- The Voronoi matrix of `triangleSites2D` has determinant `1 ≠ 0`.
private theorem det_voronoiMatrix_triangleSites2D :
    (voronoiMatrix triangleSites2D).det = 1 ∧ (voronoiMatrix triangleSites2D).det ≠ 0 := by
  have hdet : (voronoiMatrix triangleSites2D).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [triangleSites2D, voronoiMatrix_apply]
  exact ⟨hdet, by rw [hdet]; norm_num⟩

-- `triangleSites2D` is affinely independent in R^2.
private theorem affineIndependent_triangleSites2D : AffineIndependent ℝ triangleSites2D :=
  (voronoiMatrix_det_ne_zero_iff_affineIndependent triangleSites2D).mp
    det_voronoiMatrix_triangleSites2D.2

-- The Voronoi vertex of `triangleSites2D` is `(1 / 2, 1 / 2)`.
private theorem voronoiVertex_triangleSites2D :
    voronoiVertex triangleSites2D = WithLp.toLp 2 ![1 / 2, 1 / 2] := by
  symm
  refine eq_voronoiVertex_of_dist_eq affineIndependent_triangleSites2D fun i ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, euclideanSpace_dist_sq, euclideanSpace_dist_sq]
  fin_cases i <;> simp [triangleSites2D, euclideanSpace_norm_sq]

-- Standard orthogonal-corner 4-site configuration in R^3:
-- (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1).
private def cornerSites3D : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0],
    WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]

-- The Voronoi matrix of `cornerSites3D` is the `3 × 3` identity matrix.
private theorem voronoiMatrix_cornerSites3D : voronoiMatrix cornerSites3D = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cornerSites3D, voronoiMatrix_apply]

-- The Voronoi matrix of `cornerSites3D` has determinant `1 ≠ 0`.
private theorem det_voronoiMatrix_cornerSites3D :
    (voronoiMatrix cornerSites3D).det = 1 ∧ (voronoiMatrix cornerSites3D).det ≠ 0 := by
  have hdet : (voronoiMatrix cornerSites3D).det = 1 := by
    rw [voronoiMatrix_cornerSites3D, Matrix.det_one]
  exact ⟨hdet, by rw [hdet]; norm_num⟩

-- `cornerSites3D` is affinely independent in R^3.
private theorem affineIndependent_cornerSites3D : AffineIndependent ℝ cornerSites3D :=
  (voronoiMatrix_det_ne_zero_iff_affineIndependent cornerSites3D).mp
    det_voronoiMatrix_cornerSites3D.2

-- The Voronoi vertex of `cornerSites3D` is `(1 / 2, 1 / 2, 1 / 2)`.
private theorem voronoiVertex_cornerSites3D :
    voronoiVertex cornerSites3D = WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2] := by
  symm
  refine eq_voronoiVertex_of_dist_eq affineIndependent_cornerSites3D fun i ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, euclideanSpace_dist_sq, euclideanSpace_dist_sq]
  fin_cases i <;> simp [cornerSites3D, euclideanSpace_norm_sq, Fin.sum_univ_three]

-- `(1 / 2, 1 / 2, 1 / 2)` belongs to the closed Voronoi cell of every site in `cornerSites3D`.
private theorem voronoiVertex_mem_voronoiCell_cornerSites3D (i : Fin 4) :
    voronoiVertex cornerSites3D ∈
      Metric.voronoiCell (Set.range cornerSites3D) (cornerSites3D i) := by
  refine voronoiVertex_mem_voronoiCell affineIndependent_cornerSites3D ?_ i
  rintro y ⟨j, rfl⟩
  rw [dist_voronoiVertex_eq affineIndependent_cornerSites3D j]

-- Degenerate 5-point cospherical configuration in R^3 obtained by appending (1, 1, 1)
-- to `cornerSites3D` on the sphere of radius sqrt(3) / 2 centered at (1 / 2, 1 / 2, 1 / 2).
private def cosphericalSites3D : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0],
    WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![1, 1, 1]]

private lemma cosphericalSites3D_prefix :
    (cosphericalSites3D ∘ Fin.castSucc) = cornerSites3D := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

-- `cosphericalSites3D` has affinely independent 4-site prefix and is cospherical with center
-- `voronoiVertex cornerSites3D = (1 / 2, 1 / 2, 1 / 2)`.
private theorem cospherical_cosphericalSites3D :
    AffineIndependent ℝ (cosphericalSites3D ∘ Fin.castSucc) ∧
      Cospherical (Set.range cosphericalSites3D) := by
  have hy : AffineIndependent ℝ (cosphericalSites3D ∘ Fin.castSucc) := by
    rw [cosphericalSites3D_prefix]
    exact affineIndependent_cornerSites3D
  refine ⟨hy, (cospherical_iff_dist_last_voronoiVertex_eq hy).mpr ?_⟩
  rw [cosphericalSites3D_prefix, voronoiVertex_cornerSites3D,
    ← sq_eq_sq₀ dist_nonneg dist_nonneg, euclideanSpace_dist_sq, euclideanSpace_dist_sq]
  simp [cosphericalSites3D, euclideanSpace_norm_sq, Fin.sum_univ_three]
  norm_num

-- Non-cospherical 5-point configuration in R^3 obtained by appending (2, 2, 2)
-- to `cornerSites3D`.
private def nonCosphericalSites3D : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0],
    WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![2, 2, 2]]

private lemma nonCosphericalSites3D_prefix :
    (nonCosphericalSites3D ∘ Fin.castSucc) = cornerSites3D := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

-- `nonCosphericalSites3D` has affinely independent 4-site prefix and is not cospherical.
private theorem not_cospherical_nonCosphericalSites3D :
    AffineIndependent ℝ (nonCosphericalSites3D ∘ Fin.castSucc) ∧
      ¬ Cospherical (Set.range nonCosphericalSites3D) := by
  have hy : AffineIndependent ℝ (nonCosphericalSites3D ∘ Fin.castSucc) := by
    rw [nonCosphericalSites3D_prefix]
    exact affineIndependent_cornerSites3D
  refine ⟨hy, fun hc ↦ ?_⟩
  have hdist := (cospherical_iff_dist_last_voronoiVertex_eq hy).mp hc
  rw [nonCosphericalSites3D_prefix, voronoiVertex_cornerSites3D] at hdist
  have hsq :
      dist (WithLp.toLp 2 (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ))
          (nonCosphericalSites3D (Fin.last 4)) ^ 2 =
        dist (WithLp.toLp 2 (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ))
          (nonCosphericalSites3D 0) ^ 2 := by
    rw [hdist]
  rw [euclideanSpace_dist_sq, euclideanSpace_dist_sq] at hsq
  simp [nonCosphericalSites3D, euclideanSpace_norm_sq, Fin.sum_univ_three] at hsq
  norm_num at hsq

end PaperLib.EuclideanGeometry

end
