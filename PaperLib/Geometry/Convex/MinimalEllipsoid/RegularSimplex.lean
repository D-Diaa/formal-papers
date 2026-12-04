module

public import PaperLib.Geometry.Convex.MinimalEllipsoid.Basic
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.AffineSpace.Basis

/-!
# Minimal Circumscribed Ellipsoids of Simplices and Volume Extremality

This module develops the minimal-volume circumscribed ellipsoid theory for nondegenerate
`n`-simplices in `n`-dimensional real inner product spaces (`n ≥ 1`), building on
`PaperLib.Convex.IsMinimalEllipsoid` (`PaperLib.Geometry.Convex.MinimalEllipsoid.Basic`) and
`Affine.Simplex` (`Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic`).

## Main definitions

- `PaperLib.Affine.stdRegularUnitSimplex`: canonical regular unit `n`-simplex in
  `EuclideanSpace ℝ (Fin n)`.
- `PaperLib.Affine.Simplex.affineEquivFromStdRegular`: canonical affine equivalence mapping
  `stdRegularUnitSimplex n` to an arbitrary `n`-simplex `S`.
- `PaperLib.Affine.Simplex.minimalEllipsoid`: minimal circumscribed ellipsoid of `S`.
- `PaperLib.Affine.Simplex.subfaceCentroid`, `PaperLib.Affine.Simplex.oppositeSubfaceCentroid`,
  `PaperLib.Affine.Simplex.rayCoeff`, `PaperLib.Affine.Simplex.ellipsoidRayPoint`: barycentric
  face centroids and ray boundary intersections.

## Main results

- `PaperLib.Affine.stdRegularUnitSimplex_norm`, `stdRegularUnitSimplex_inner_ne`,
  `stdRegularUnitSimplex_sum_eq_zero`, `stdRegularUnitSimplex_centroid`,
  `stdRegularUnitSimplex_dist_ne`, `stdRegularUnitSimplex_equilateral`,
  `stdRegularUnitSimplex_frame`, `stdRegularUnitSimplex_closedBall_sub_convexHull`,
  `stdRegularUnitSimplex_isAffineLownerPosition_range`,
  `stdRegularUnitSimplex_isAffineLownerPosition_convexHull`,
  `stdRegularUnitSimplex_isMinimalEllipsoid_range`,
  `stdRegularUnitSimplex_isMinimalEllipsoid_convexHull`.
- `PaperLib.Affine.Simplex.affineEquivFromStdRegular_apply_std`,
  `affineEquivFromStdRegular_unique`, `affineEquivFromStdRegular_zero`.
- `PaperLib.Affine.Simplex.minimalEllipsoid_eq_image_closedBall`,
  `minimalEllipsoid_isMinimalEllipsoid`, `minimalEllipsoid_isMinimalEllipsoid_convexHull`,
  `minimalEllipsoid_eq_of_isMinimalEllipsoid`, `points_mem_frontier_minimalEllipsoid`,
  `center_minimalEllipsoid`, `minimalEllipsoid_map_affineEquiv`,
  `minimalEllipsoid_eq_closedBall_iff`.
- `PaperLib.Affine.Simplex.rayCoeff_pos`, `rayCoeff_sq`, `subfaceCentroid_map_affineEquiv`,
  `ellipsoidRayPoint_map_affineEquiv`,
  `existsUnique_pos_subfaceCentroid_add_smul_mem_frontier_minimalEllipsoid`.
- `PaperLib.Affine.Simplex.exists_equilateral_simplex_inscribed_sphere`,
  `measureReal_convexHull_simplex_le_of_subset_closedBall`,
  `measureReal_convexHull_simplex_eq_iff_equilateral_sphere`.

## References

- Fritz John, *Extremum Problems with Inequalities as Subsidiary Conditions*, in *Traces and
  Emergence of Nonlinear Programming*, Birkhäuser, 2013, pp. 197–215.
  DOI: `10.1007/978-3-0348-0439-4_9`.
- Branko Grünbaum, *Partitions of mass-distributions and of convex bodies by hyperplanes*,
  Pacific J. Math. 10 (1960), 1257–1261. DOI: `10.2140/pjm.1960.10.1257`.
- Rolf Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press, 1993.
  DOI: `10.1017/cbo9780511526282`.
- Peter M. Gruber, *Convex and Discrete Geometry*, Springer, 2007.
  DOI: `10.1007/978-3-540-71133-9`.
-/

open _root_.Convex PaperLib.Convex Finset InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped _root_.Affine InnerProductSpace Pointwise RealInnerProductSpace

namespace PaperLib.Affine

open _root_.Affine

/-! ### Canonical regular unit `n`-simplex in `EuclideanSpace ℝ (Fin n)` -/

section StdRegularUnitSimplex

private noncomputable def stdBasisVec (n : ℕ) (k : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.basisFun (Fin n) ℝ k

private noncomputable def stdOnesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  ∑ k : Fin n, stdBasisVec n k

private theorem inner_stdBasisVec_self (n : ℕ) (k : Fin n) :
    ⟪stdBasisVec n k, stdBasisVec n k⟫_ℝ = 1 := by
  dsimp [stdBasisVec]
  rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 k, one_pow]

private theorem inner_stdBasisVec_ne (n : ℕ) {k l : Fin n} (hkl : k ≠ l) :
    ⟪stdBasisVec n k, stdBasisVec n l⟫_ℝ = 0 :=
  (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.2 hkl

private theorem inner_stdBasisVec_ones (n : ℕ) (k : Fin n) :
    ⟪stdBasisVec n k, stdOnesVec n⟫_ℝ = 1 := by
  simp only [stdOnesVec, inner_sum]
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ inner_stdBasisVec_ne n hjk.symm)
    (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
  exact inner_stdBasisVec_self n k

private theorem inner_ones_ones (n : ℕ) :
    ⟪stdOnesVec n, stdOnesVec n⟫_ℝ = (n : ℝ) := by
  calc ⟪stdOnesVec n, stdOnesVec n⟫_ℝ
      = ∑ k : Fin n, ⟪stdBasisVec n k, stdOnesVec n⟫_ℝ := sum_inner _ _ _
    _ = (n : ℝ) := by simp [inner_stdBasisVec_ones]

private noncomputable def stdRegularVertex (n : ℕ) (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin n) :=
  Fin.lastCases
    ((1 / Real.sqrt (n : ℝ)) • stdOnesVec n)
    (fun k ↦ Real.sqrt (((n : ℝ) + 1) / n) • stdBasisVec n k -
      ((1 + Real.sqrt ((n : ℝ) + 1)) / ((n : ℝ) * Real.sqrt n)) • stdOnesVec n)
    i

private theorem inner_stdRegularVertex_self (n : ℕ) [NeZero n] (i : Fin (n + 1)) :
    ⟪stdRegularVertex n i, stdRegularVertex n i⟫_ℝ = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
  have hsn_sq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn_pos.le
  have hsn1_sq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simp only [stdRegularVertex, Fin.lastCases_last, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, inner_ones_ones]
    field_simp [hsn_ne]; exact hsn_sq.symm
  · simp only [stdRegularVertex, Fin.lastCases_castSucc]
    set a : ℝ := Real.sqrt (((n : ℝ) + 1) / n)
    set b : ℝ := (1 + Real.sqrt ((n : ℝ) + 1)) / ((n : ℝ) * Real.sqrt n)
    have ha_sq : a ^ 2 = ((n : ℝ) + 1) / n := Real.sq_sqrt (by positivity)
    have hb_sq : b ^ 2 = (1 + Real.sqrt ((n : ℝ) + 1)) ^ 2 / ((n : ℝ) ^ 3) := by
      dsimp [b]; rw [div_pow, mul_pow, hsn_sq]; ring
    have hek : ⟪stdBasisVec n k, stdBasisVec n k⟫_ℝ = 1 := inner_stdBasisVec_self n k
    have he1 : ⟪stdBasisVec n k, stdOnesVec n⟫_ℝ = 1 := inner_stdBasisVec_ones n k
    have h1e : ⟪stdOnesVec n, stdBasisVec n k⟫_ℝ = 1 := by rw [real_inner_comm, he1]
    have h11 : ⟪stdOnesVec n, stdOnesVec n⟫_ℝ = n := inner_ones_ones n
    have hexp : ⟪a • stdBasisVec n k - b • stdOnesVec n,
        a • stdBasisVec n k - b • stdOnesVec n⟫_ℝ = a ^ 2 - 2 * a * b + b ^ 2 * n := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real, hek, he1, h1e, h11]; ring
    rw [hexp, ha_sq, hb_sq]
    have hab : a * b = (Real.sqrt ((n : ℝ) + 1) * (1 + Real.sqrt ((n : ℝ) + 1))) / (n : ℝ) ^ 2 := by
      dsimp [a, b]
      rw [Real.sqrt_div (by positivity), div_mul_div_comm,
        show Real.sqrt (n : ℝ) * ((n : ℝ) * Real.sqrt n) = (n : ℝ) ^ 2 by
          calc Real.sqrt (n : ℝ) * ((n : ℝ) * Real.sqrt n)
              = (n : ℝ) * (Real.sqrt (n : ℝ) ^ 2) := by ring
            _ = (n : ℝ) ^ 2 := by rw [hsn_sq]; ring]
    rw [show 2 * a * b = 2 * (a * b) by ring, hab]
    field_simp [hn_ne]; nlinarith [hsn1_sq]

private theorem inner_stdRegularVertex_ne (n : ℕ) [NeZero n] {i j : Fin (n + 1)} (hij : i ≠ j) :
    ⟪stdRegularVertex n i, stdRegularVertex n j⟫_ℝ = -(1 : ℝ) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
  have hsn_sq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn_pos.le
  have hsn1_sq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  set a : ℝ := Real.sqrt (((n : ℝ) + 1) / n)
  set b : ℝ := (1 + Real.sqrt ((n : ℝ) + 1)) / ((n : ℝ) * Real.sqrt n)
  have hab : a * b = (Real.sqrt ((n : ℝ) + 1) * (1 + Real.sqrt ((n : ℝ) + 1))) / (n : ℝ) ^ 2 := by
    dsimp [a, b]
    rw [Real.sqrt_div (by positivity), div_mul_div_comm,
      show Real.sqrt (n : ℝ) * ((n : ℝ) * Real.sqrt n) = (n : ℝ) ^ 2 by
        calc Real.sqrt (n : ℝ) * ((n : ℝ) * Real.sqrt n)
            = (n : ℝ) * (Real.sqrt (n : ℝ) ^ 2) := by ring
          _ = (n : ℝ) ^ 2 := by rw [hsn_sq]; ring]
  have hb_sq : b ^ 2 = (1 + Real.sqrt ((n : ℝ) + 1)) ^ 2 / ((n : ℝ) ^ 3) := by
    dsimp [b]; rw [div_pow, mul_pow, hsn_sq]; ring
  have hcast_last (k : Fin n) :
      ⟪stdRegularVertex n k.castSucc, stdRegularVertex n (Fin.last n)⟫_ℝ = -(1 : ℝ) / n := by
    simp only [stdRegularVertex, Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real, inner_stdBasisVec_ones, inner_ones_ones]
    rw [Real.sqrt_div (by positivity)]
    field_simp [hn_ne, hsn_ne]; nlinarith [hsn_sq]
  revert hij
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · refine Fin.lastCases (fun h ↦ False.elim (h rfl)) (fun l _ ↦ ?_) j
    rw [real_inner_comm]; exact hcast_last l
  · refine Fin.lastCases (fun _ ↦ hcast_last k) (fun l hij ↦ ?_) j
    by_cases hkl : k = l
    · subst hkl; exact False.elim (hij rfl)
    simp only [stdRegularVertex, Fin.lastCases_castSucc]
    have hekl : ⟪stdBasisVec n k, stdBasisVec n l⟫_ℝ = 0 := inner_stdBasisVec_ne n hkl
    have he1 : ⟪stdBasisVec n k, stdOnesVec n⟫_ℝ = 1 := inner_stdBasisVec_ones n k
    have h1l : ⟪stdOnesVec n, stdBasisVec n l⟫_ℝ = 1 := by
      rw [real_inner_comm, inner_stdBasisVec_ones]
    have h11 : ⟪stdOnesVec n, stdOnesVec n⟫_ℝ = n := inner_ones_ones n
    have hexp : ⟪a • stdBasisVec n k - b • stdOnesVec n,
        a • stdBasisVec n l - b • stdOnesVec n⟫_ℝ = -2 * (a * b) + b ^ 2 * n := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real, hekl, he1, h1l, h11]; ring
    rw [hexp, hab, hb_sq]
    field_simp [hn_ne]; nlinarith [hsn1_sq]

private theorem sum_stdRegularVertex_eq_zero (n : ℕ) [NeZero n] :
    ∑ i : Fin (n + 1), stdRegularVertex n i = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
  rw [Fin.sum_univ_castSucc]
  simp only [stdRegularVertex, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.sum_sub_distrib,
    ← Finset.smul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hones : ∑ x : Fin n, stdBasisVec n x = stdOnesVec n := rfl
  rw [hones, ← Nat.cast_smul_eq_nsmul ℝ n (stdOnesVec n), smul_smul, ← sub_smul, ← add_smul]
  have hcoef : Real.sqrt (((n : ℝ) + 1) / n) -
      ((1 + Real.sqrt ((n : ℝ) + 1)) / ((n : ℝ) * Real.sqrt n)) * (n : ℝ) +
      1 / Real.sqrt (n : ℝ) = 0 := by
    rw [Real.sqrt_div (by positivity)]
    field_simp [hn_ne, hsn_ne]; ring
  rw [hcoef, zero_smul]

private theorem affineIndependent_stdRegularVertex (n : ℕ) [NeZero n] :
    AffineIndependent ℝ (stdRegularVertex n) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_lin i
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [Finset.univ.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero w (stdRegularVertex n)
    hw_sum (0 : EuclideanSpace ℝ (Fin n)), Finset.weightedVSubOfPoint_apply] at hw_lin
  simp only [vsub_eq_sub, sub_zero] at hw_lin
  have hinner : ⟪∑ j : Fin (n + 1), w j • stdRegularVertex n j, stdRegularVertex n i⟫_ℝ = 0 := by
    rw [hw_lin, inner_zero_left]
  rw [sum_inner] at hinner
  have hsplit : ∑ j : Fin (n + 1), ⟪w j • stdRegularVertex n j, stdRegularVertex n i⟫_ℝ =
      w i * (1 + 1 / (n : ℝ)) - (1 / (n : ℝ)) * ∑ j : Fin (n + 1), w j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [inner_smul_left, RCLike.conj_to_real, inner_stdRegularVertex_self]
    have herase : ∑ j ∈ Finset.univ.erase i, w j *
        ⟪stdRegularVertex n j, stdRegularVertex n i⟫_ℝ =
        -(1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i, w j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [inner_stdRegularVertex_ne n (Finset.ne_of_mem_erase hj)]; ring
    rw [herase]; ring
  rw [hsplit, hw_sum, mul_zero, sub_zero] at hinner
  have hpos : (0 : ℝ) < 1 + 1 / (n : ℝ) := by positivity
  nlinarith

/-- The **canonical regular unit `n`-simplex** `Δ_{reg, n}` in `EuclideanSpace ℝ (Fin n)`
(`n ≥ 1`), with all `n + 1` vertices on the unit sphere and centroid `0`. -/
public noncomputable def stdRegularUnitSimplex (n : ℕ) [NeZero n] :
    Simplex ℝ (EuclideanSpace ℝ (Fin n)) n where
  points := stdRegularVertex n
  independent := affineIndependent_stdRegularVertex n

private theorem stdRegularUnitSimplex_points_eq (n : ℕ) [NeZero n] (i : Fin (n + 1)) :
    (stdRegularUnitSimplex n).points i = stdRegularVertex n i :=
  rfl

@[simp]
public theorem stdRegularUnitSimplex_norm (n : ℕ) [NeZero n] (i : Fin (n + 1)) :
    ‖(stdRegularUnitSimplex n).points i‖ = 1 := by
  have hsq : ‖(stdRegularUnitSimplex n).points i‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, stdRegularUnitSimplex_points_eq]
    exact (inner_stdRegularVertex_self n i).trans (one_pow 2).symm
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq

public theorem stdRegularUnitSimplex_inner_ne (n : ℕ) [NeZero n] {i j : Fin (n + 1)}
    (hij : i ≠ j) :
    ⟪(stdRegularUnitSimplex n).points i, (stdRegularUnitSimplex n).points j⟫_ℝ = -(1 : ℝ) / n :=
  inner_stdRegularVertex_ne n hij

public theorem stdRegularUnitSimplex_sum_eq_zero (n : ℕ) [NeZero n] :
    ∑ i : Fin (n + 1), (stdRegularUnitSimplex n).points i = 0 :=
  sum_stdRegularVertex_eq_zero n

public theorem stdRegularUnitSimplex_centroid (n : ℕ) [NeZero n] :
    (stdRegularUnitSimplex n).centroid = 0 := by
  rw [Simplex.centroid_eq_smul_sum_vsub_vadd (s := stdRegularUnitSimplex n) (i := 0)]
  simp only [vsub_eq_sub, vadd_eq_add, Finset.sum_sub_distrib, stdRegularUnitSimplex_sum_eq_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, zero_sub, smul_neg]
  have hcard : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [← Nat.cast_smul_eq_nsmul ℝ (n + 1), hcard, smul_smul, inv_mul_cancel₀ (by positivity),
    one_smul, neg_add_cancel]

public theorem stdRegularUnitSimplex_dist_ne (n : ℕ) [NeZero n] {i j : Fin (n + 1)}
    (hij : i ≠ j) :
    dist ((stdRegularUnitSimplex n).points i) ((stdRegularUnitSimplex n).points j) =
      Real.sqrt (2 * ((n : ℝ) + 1) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [dist_eq_norm]
  have hsq : ‖(stdRegularUnitSimplex n).points i - (stdRegularUnitSimplex n).points j‖ ^ 2 =
      Real.sqrt (2 * ((n : ℝ) + 1) / n) ^ 2 := by
    rw [norm_sub_sq_real, stdRegularUnitSimplex_norm, stdRegularUnitSimplex_norm,
      stdRegularUnitSimplex_inner_ne n hij, Real.sq_sqrt (by positivity)]
    field_simp [hn_pos.ne']; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 hsq

public theorem stdRegularUnitSimplex_equilateral (n : ℕ) [NeZero n] :
    (stdRegularUnitSimplex n).Equilateral :=
  ⟨Real.sqrt (2 * ((n : ℝ) + 1) / n), fun _ _ hij ↦ stdRegularUnitSimplex_dist_ne n hij⟩

private noncomputable def stdSimplexDiffBasis (n : ℕ) [NeZero n] :
    Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := by
  have hinj : Function.Injective (fun k : Fin n ↦
      (⟨k.succ, Fin.succ_ne_zero k⟩ : {x : Fin (n + 1) // x ≠ 0})) := fun a b h ↦
    Fin.succ_injective _ (Subtype.mk.inj h)
  have hli : LinearIndependent ℝ (fun k : Fin n ↦
      (stdRegularUnitSimplex n).points k.succ - (stdRegularUnitSimplex n).points 0) := by
    convert ((affineIndependent_iff_linearIndependent_vsub ℝ (stdRegularUnitSimplex n).points 0).1
      (stdRegularUnitSimplex n).independent).comp _ hinj using 1
    ext k; simp [vsub_eq_sub]
  refine Basis.mk hli (ge_of_eq (Submodule.eq_top_of_finrank_eq ?_))
  rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]

private theorem span_stdRegularUnitSimplex_eq_top (n : ℕ) [NeZero n] :
    Submodule.span ℝ (Set.range (stdRegularUnitSimplex n).points) = ⊤ := by
  rw [eq_top_iff]; intro z _
  have hz : z ∈ Submodule.span ℝ (Set.range (⇑(stdSimplexDiffBasis n))) := by
    rw [(stdSimplexDiffBasis n).span_eq]; trivial
  refine Submodule.span_le.2 ?_ hz
  rintro _ ⟨k, rfl⟩
  dsimp [stdSimplexDiffBasis]
  rw [Basis.mk_apply]
  exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self k.succ))
    (Submodule.subset_span (Set.mem_range_self 0))

/-- **Tight-frame identity for `stdRegularUnitSimplex`.** For every `x ∈ EuclideanSpace ℝ (Fin n)`,
`∑ i, ⟪v_i, x⟫_ℝ • v_i = ((n + 1) / n) • x`. -/
public theorem stdRegularUnitSimplex_frame (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin (n + 1),
        ⟪(stdRegularUnitSimplex n).points i, x⟫_ℝ • (stdRegularUnitSimplex n).points i =
      (((n : ℝ) + 1) / n) • x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  let F : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ∑ i : Fin (n + 1),
      ((rankOne ℝ ((stdRegularUnitSimplex n).points i) ((stdRegularUnitSimplex n).points i) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  have hFv (k : Fin (n + 1)) :
      F ((stdRegularUnitSimplex n).points k) =
        (((n : ℝ) + 1) / n) • (stdRegularUnitSimplex n).points k := by
    simp only [F, LinearMap.sum_apply, ContinuousLinearMap.coe_coe, rankOne_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), stdRegularUnitSimplex_points_eq,
      show ⟪stdRegularVertex n k, stdRegularVertex n k⟫_ℝ = 1 from
        inner_stdRegularVertex_self n k, one_smul]
    have herase : ∑ i ∈ Finset.univ.erase k,
        ⟪(stdRegularUnitSimplex n).points i, stdRegularVertex n k⟫_ℝ •
          (stdRegularUnitSimplex n).points i =
        (-(1 : ℝ) / n) • ∑ i ∈ Finset.univ.erase k, (stdRegularUnitSimplex n).points i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [stdRegularUnitSimplex_points_eq,
        inner_stdRegularVertex_ne n (Finset.ne_of_mem_erase hi)]
    have hsum_erase : ∑ i ∈ Finset.univ.erase k, (stdRegularUnitSimplex n).points i =
        -stdRegularVertex n k := by
      have h0 := stdRegularUnitSimplex_sum_eq_zero n
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), stdRegularUnitSimplex_points_eq] at h0
      exact eq_neg_of_add_eq_zero_right h0
    rw [herase, hsum_erase, smul_neg, ← sub_eq_add_neg]
    calc stdRegularVertex n k - (-(1 : ℝ) / n) • stdRegularVertex n k
        = (1 - -(1 : ℝ) / n) • stdRegularVertex n k := by module
      _ = (((n : ℝ) + 1) / n) • stdRegularVertex n k := by
          congr 1; field_simp [hn_pos.ne']; ring
  have hFeq : F = (((n : ℝ) + 1) / n) • LinearMap.id := by
    refine LinearMap.ext fun z ↦ ?_
    have hz : z ∈ Submodule.span ℝ (Set.range (stdRegularUnitSimplex n).points) := by
      rw [span_stdRegularUnitSimplex_eq_top]; trivial
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by simp [map_add, hu, hv])
      (fun c u _ hu ↦ by simp [map_smul, hu]) hz
    obtain ⟨k, rfl⟩ := hy
    simpa [LinearMap.smul_apply] using hFv k
  simpa [F, LinearMap.sum_apply, ContinuousLinearMap.coe_coe, rankOne_apply] using
    LinearMap.congr_fun hFeq x

/-- The closed ball of radius `1 / n` around `0` lies inside `convexHull ℝ (Set.range v)` for
`v = (stdRegularUnitSimplex n).points`. -/
public theorem stdRegularUnitSimplex_closedBall_sub_convexHull (n : ℕ) [NeZero n] :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / (n : ℝ)) ⊆
      convexHull ℝ (Set.range (stdRegularUnitSimplex n).points) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  let w : Fin (n + 1) → ℝ := fun i ↦
    1 / ((n : ℝ) + 1) + ((n : ℝ) / ((n : ℝ) + 1)) *
      ⟪(stdRegularUnitSimplex n).points i, x⟫_ℝ
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ by
    dsimp [w]
    have hinner : |⟪(stdRegularUnitSimplex n).points i, x⟫_ℝ| ≤ 1 / (n : ℝ) := by
      calc |⟪(stdRegularUnitSimplex n).points i, x⟫_ℝ|
          ≤ ‖(stdRegularUnitSimplex n).points i‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ = 1 * ‖x‖ := by rw [stdRegularUnitSimplex_norm]
        _ ≤ 1 / (n : ℝ) := by linarith
    have hlow : -(1 / (n : ℝ)) ≤ ⟪(stdRegularUnitSimplex n).points i, x⟫_ℝ := (abs_le.1 hinner).1
    have hmul : ((n : ℝ) / ((n : ℝ) + 1)) * (-(1 / (n : ℝ))) ≤
        ((n : ℝ) / ((n : ℝ) + 1)) * ⟪(stdRegularUnitSimplex n).points i, x⟫_ℝ :=
      mul_le_mul_of_nonneg_left hlow (by positivity)
    have hcancel : ((n : ℝ) / ((n : ℝ) + 1)) * (-(1 / (n : ℝ))) = -(1 / ((n : ℝ) + 1)) := by
      field_simp [hn_pos.ne']
    linarith
  have hw_sum : ∑ i : Fin (n + 1), w i = 1 := by
    simp only [w, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner, stdRegularUnitSimplex_sum_eq_zero,
      inner_zero_left, mul_zero, add_zero]
    push_cast
    field_simp
  have hw_comb : ∑ i : Fin (n + 1), w i • (stdRegularUnitSimplex n).points i = x := by
    simp only [w, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      stdRegularUnitSimplex_sum_eq_zero, smul_zero, zero_add]
    have hsmul : ∑ i : Fin (n + 1),
        (((n : ℝ) / ((n : ℝ) + 1)) * ⟪(stdRegularUnitSimplex n).points i, x⟫_ℝ) •
          (stdRegularUnitSimplex n).points i =
        ((n : ℝ) / ((n : ℝ) + 1)) • ∑ i : Fin (n + 1),
          ⟪(stdRegularUnitSimplex n).points i, x⟫_ℝ • (stdRegularUnitSimplex n).points i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_smul]
    rw [hsmul, stdRegularUnitSimplex_frame, smul_smul]
    have hcancel : ((n : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / n) = 1 := by
      field_simp [hn_pos.ne']
    rw [hcancel, one_smul]
  have hcm : Finset.univ.centerMass w (stdRegularUnitSimplex n).points =
      ∑ i : Fin (n + 1), w i • (stdRegularUnitSimplex n).points i :=
    Finset.centerMass_eq_of_sum_1 Finset.univ _ hw_sum
  rw [← hw_comb, ← hcm]
  exact Finset.centerMass_mem_convexHull Finset.univ (fun i _ ↦ hw_nonneg i)
    (by linarith) (fun i _ ↦ Set.mem_range_self i)

/-- The vertex set of `stdRegularUnitSimplex n` is in affine Löwner position. -/
public theorem stdRegularUnitSimplex_isAffineLownerPosition_range (n : ℕ) [NeZero n] :
    IsAffineLownerPosition (Set.range (stdRegularUnitSimplex n).points) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  refine isAffineLownerPosition_iff.2 ⟨?_, fun S w hmaps ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    rw [mem_closedBall_zero_iff, stdRegularUnitSimplex_norm]
  · have hsum_le : ∑ i : Fin (n + 1), ‖S ((stdRegularUnitSimplex n).points i) + w‖ ^ 2 ≤
        (n : ℝ) + 1 := by
      calc ∑ i : Fin (n + 1), ‖S ((stdRegularUnitSimplex n).points i) + w‖ ^ 2
          ≤ ∑ _i : Fin (n + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have h1 := mem_closedBall_zero_iff.1 (hmaps (Set.mem_range_self i))
            nlinarith [norm_nonneg (S ((stdRegularUnitSimplex n).points i) + w)]
        _ = (n : ℝ) + 1 := by simp
    have hsum_expand : ∑ i : Fin (n + 1), ‖S ((stdRegularUnitSimplex n).points i) + w‖ ^ 2 =
        ∑ i : Fin (n + 1), ‖S ((stdRegularUnitSimplex n).points i)‖ ^ 2 +
          ((n : ℝ) + 1) * ‖w‖ ^ 2 := by
      simp only [norm_add_sq_real, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Finset.mul_sum, ← sum_inner, ← map_sum,
        stdRegularUnitSimplex_sum_eq_zero, map_zero, inner_zero_left, mul_zero]
      rw [nsmul_eq_mul]; push_cast; ring
    let Sₗ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := S
    let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Sₗ ∘ₗ Sₗ.adjoint
    have hA_symm : A.IsSymmetric := fun x y ↦ by
      simp only [A, LinearMap.coe_comp, Function.comp_apply, ← Sₗ.adjoint_inner_left,
        Sₗ.adjoint_inner_right]
    have hA_nonneg : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ := fun x ↦ by
      simp only [A, LinearMap.coe_comp, Function.comp_apply, ← Sₗ.adjoint_inner_left,
        real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    let b := hA_symm.eigenvectorBasis hdim
    let lam := hA_symm.eigenvalues hdim
    have hlam_nonneg : ∀ k, 0 ≤ lam k := fun k ↦
      eigenvalue_nonneg_of_nonneg (hA_symm.hasEigenvalue_eigenvalues hdim k) hA_nonneg
    have htrace_eq : ∑ i : Fin (n + 1), ‖S ((stdRegularUnitSimplex n).points i)‖ ^ 2 =
        (((n : ℝ) + 1) / n) * ∑ k : Fin n, lam k := by
      have hparseval (i : Fin (n + 1)) :
          ‖S ((stdRegularUnitSimplex n).points i)‖ ^ 2 =
            ∑ k : Fin n, ⟪b k, S ((stdRegularUnitSimplex n).points i)⟫_ℝ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← b.sum_repr (S ((stdRegularUnitSimplex n).points i))]
        simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [b.orthonormal.2 hjk, mul_zero])
            (fun hk ↦ False.elim (hk (Finset.mem_univ k))),
          Finset.sum_eq_single k (fun j _ hjk ↦ by rw [b.orthonormal.2 hjk.symm, mul_zero])
            (fun hk ↦ False.elim (hk (Finset.mem_univ k))),
          real_inner_self_eq_norm_sq (b k), b.orthonormal.1 k, one_pow, mul_one, sq]
      simp_rw [hparseval]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hadj (i : Fin (n + 1)) :
          ⟪b k, S ((stdRegularUnitSimplex n).points i)⟫_ℝ ^ 2 =
            ⟪⟪(stdRegularUnitSimplex n).points i, Sₗ.adjoint (b k)⟫_ℝ •
              (stdRegularUnitSimplex n).points i, Sₗ.adjoint (b k)⟫_ℝ := by
        rw [inner_smul_left, RCLike.conj_to_real]
        have hadj_eq : ⟪b k, S ((stdRegularUnitSimplex n).points i)⟫_ℝ =
            ⟪(stdRegularUnitSimplex n).points i, Sₗ.adjoint (b k)⟫_ℝ := by
          rw [real_inner_comm]
          exact (Sₗ.adjoint_inner_right ((stdRegularUnitSimplex n).points i) (b k)).symm
        rw [hadj_eq, sq]
      simp_rw [hadj]
      rw [← sum_inner, stdRegularUnitSimplex_frame, inner_smul_left, RCLike.conj_to_real]
      have hAb : A (b k) = lam k • b k := hA_symm.apply_eigenvectorBasis hdim k
      have hlam_k : ⟪Sₗ.adjoint (b k), Sₗ.adjoint (b k)⟫_ℝ = lam k := by
        rw [Sₗ.adjoint_inner_left]
        change ⟪b k, A (b k)⟫_ℝ = lam k
        rw [hAb, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow,
          mul_one]
      rw [hlam_k]
    have hmean_le : (1 / (n : ℝ)) * ∑ k : Fin n, lam k ≤ 1 := by
      rw [hsum_expand, htrace_eq] at hsum_le
      have hw_nonneg : 0 ≤ ((n : ℝ) + 1) * ‖w‖ ^ 2 := by positivity
      have h1 : (((n : ℝ) + 1) / n) * ∑ k : Fin n, lam k ≤ (n : ℝ) + 1 := by linarith
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      nlinarith [h1, hpos, show (((n : ℝ) + 1) / n) * ∑ k : Fin n, lam k =
        ((n : ℝ) + 1) * ((1 / (n : ℝ)) * ∑ k : Fin n, lam k) by ring]
    have hamgm : ∏ k : Fin n, lam k ≤ 1 := by
      have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin n ↦ (1 / (n : ℝ))) lam (fun _ _ ↦ by positivity)
        (by simp [hn_pos.ne']) (fun k _ ↦ hlam_nonneg k)
      simp only [← Finset.mul_sum] at hgm
      have hle1 : (∏ k : Fin n, lam k ^ (1 / (n : ℝ))) ≤ 1 := hgm.trans hmean_le
      have hpow : (∏ k : Fin n, lam k ^ (1 / (n : ℝ))) ^ n ≤ (1 : ℝ) ^ n :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hlam_nonneg k) _) hle1 n
      rw [one_pow, ← Finset.prod_pow] at hpow
      refine le_trans (le_of_eq ?_) hpow
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hlam_nonneg k), one_div_mul_cancel hn_pos.ne',
        Real.rpow_one]
    have hdet_sq : |S.det| ^ 2 = ∏ k : Fin n, lam k := by
      have hAdet : A.det = ∏ k : Fin n, lam k := by
        rw [← LinearMap.det_toMatrix b.toBasis, show LinearMap.toMatrix b.toBasis b.toBasis A =
          Matrix.diagonal lam from by
            ext i j
            have hAi : A (b j) = lam j • b j := hA_symm.apply_eigenvectorBasis hdim j
            by_cases hij : i = j <;> simp [hij, LinearMap.toMatrix_apply, hAi], Matrix.det_diagonal]
      let e₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      have hadj_det : Sₗ.adjoint.det = Sₗ.det := by
        rw [← LinearMap.det_toMatrix e₀, ← LinearMap.det_toMatrix e₀,
          LinearMap.toMatrix_adjoint (EuclideanSpace.basisFun (Fin n) ℝ)
            (EuclideanSpace.basisFun (Fin n) ℝ),
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose]
      rw [sq_abs, sq, ← hAdet]
      change Sₗ.det * Sₗ.det = (Sₗ ∘ₗ Sₗ.adjoint).det
      rw [LinearMap.det_comp, hadj_det, mul_comm]
    nlinarith [abs_nonneg S.det]

/-- The closed convex hull of `stdRegularUnitSimplex n` is in affine Löwner position. -/
public theorem stdRegularUnitSimplex_isAffineLownerPosition_convexHull (n : ℕ) [NeZero n] :
    IsAffineLownerPosition (convexHull ℝ (Set.range (stdRegularUnitSimplex n).points)) :=
  (isAffineLownerPosition_convexHull_iff _).2 (stdRegularUnitSimplex_isAffineLownerPosition_range n)

/-- `closedBall 0 1` is the minimal circumscribed ellipsoid of `stdRegularUnitSimplex n`. -/
public theorem stdRegularUnitSimplex_isMinimalEllipsoid_range (n : ℕ) [NeZero n] :
    IsMinimalEllipsoid (Set.range (stdRegularUnitSimplex n).points)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (isMinimalEllipsoid_closedBall_one_iff _).2 (stdRegularUnitSimplex_isAffineLownerPosition_range n)

/-- `closedBall 0 1` is the minimal circumscribed ellipsoid of `convexHull ℝ (Set.range v)`. -/
public theorem stdRegularUnitSimplex_isMinimalEllipsoid_convexHull (n : ℕ) [NeZero n] :
    IsMinimalEllipsoid (convexHull ℝ (Set.range (stdRegularUnitSimplex n).points))
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (isMinimalEllipsoid_convexHull_iff _ _).2 (stdRegularUnitSimplex_isMinimalEllipsoid_range n)

end StdRegularUnitSimplex

public section

/-! ### Minimal circumscribed ellipsoid and barycentric ray geometry of an `n`-simplex -/

namespace Simplex

section MinimalEllipsoidSimplex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} [NeZero n]

private noncomputable def basisFromSimplex (hn : finrank ℝ V = n) (S : Simplex ℝ V n) :
    Basis (Fin n) ℝ V := by
  have hinj : Function.Injective (fun k : Fin n ↦
      (⟨k.succ, Fin.succ_ne_zero k⟩ : {x : Fin (n + 1) // x ≠ 0})) := fun a b h ↦
    Fin.succ_injective _ (Subtype.mk.inj h)
  have hli : LinearIndependent ℝ (fun k : Fin n ↦ S.points k.succ - S.points 0) := by
    convert
      ((affineIndependent_iff_linearIndependent_vsub ℝ S.points 0).1 S.independent).comp _ hinj
      using 1
    ext k; simp [vsub_eq_sub]
  refine Basis.mk hli (ge_of_eq (Submodule.eq_top_of_finrank_eq ?_))
  rw [finrank_span_eq_card hli, Fintype.card_fin, hn]

omit [NeZero n] in
private theorem basisFromSimplex_apply (hn : finrank ℝ V = n) (S : Simplex ℝ V n) (k : Fin n) :
    basisFromSimplex hn S k = S.points k.succ - S.points 0 := by
  dsimp [basisFromSimplex]
  rw [Basis.mk_apply]

private noncomputable def stdIsometryEquiv (hn : finrank ℝ V = n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] V :=
  ((stdOrthonormalBasis ℝ V).reindex (finCongr hn)).repr.symm

/-- The unique affine equivalence `EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] V` mapping the vertices of
`stdRegularUnitSimplex n` to the vertices of an `n`-simplex `S` in an `n`-dimensional real inner
product space `V`. -/
noncomputable def affineEquivFromStdRegular (hn : finrank ℝ V = n) (S : Simplex ℝ V n) :
    EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] V :=
  ((basisFromSimplex finrank_euclideanSpace_fin (stdRegularUnitSimplex n)).equiv
    (basisFromSimplex hn S) (Equiv.refl (Fin n))).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ V
      (S.points 0 - ((basisFromSimplex finrank_euclideanSpace_fin (stdRegularUnitSimplex n)).equiv
        (basisFromSimplex hn S) (Equiv.refl (Fin n))) ((stdRegularUnitSimplex n).points 0)))

theorem affineEquivFromStdRegular_apply_std (hn : finrank ℝ V = n) (S : Simplex ℝ V n)
    (i : Fin (n + 1)) :
    affineEquivFromStdRegular hn S ((stdRegularUnitSimplex n).points i) = S.points i := by
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · change ((basisFromSimplex finrank_euclideanSpace_fin (stdRegularUnitSimplex n)).equiv
        (basisFromSimplex hn S) (Equiv.refl (Fin n))).toAffineEquiv.trans
      (AffineEquiv.constVAdd ℝ V
        (S.points 0 - ((basisFromSimplex finrank_euclideanSpace_fin (stdRegularUnitSimplex n)).equiv
          (basisFromSimplex hn S) (Equiv.refl (Fin n))) ((stdRegularUnitSimplex n).points 0)))
      ((stdRegularUnitSimplex n).points 0) = S.points 0
    simp only [AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
      AffineEquiv.constVAdd_apply, vadd_eq_add, sub_add_cancel]
  · have hL :
        ((basisFromSimplex finrank_euclideanSpace_fin (stdRegularUnitSimplex n)).equiv
          (basisFromSimplex hn S) (Equiv.refl (Fin n)))
          (basisFromSimplex finrank_euclideanSpace_fin (stdRegularUnitSimplex n) k) =
          basisFromSimplex hn S k := by
      simp only [Basis.equiv_apply, Equiv.refl_apply]
    rw [basisFromSimplex_apply, basisFromSimplex_apply] at hL
    have hv : (stdRegularUnitSimplex n).points k.succ =
        ((stdRegularUnitSimplex n).points k.succ - (stdRegularUnitSimplex n).points 0) +
          (stdRegularUnitSimplex n).points 0 := by abel
    change ((basisFromSimplex finrank_euclideanSpace_fin (stdRegularUnitSimplex n)).equiv
        (basisFromSimplex hn S) (Equiv.refl (Fin n))).toAffineEquiv.trans
      (AffineEquiv.constVAdd ℝ V
        (S.points 0 - ((basisFromSimplex finrank_euclideanSpace_fin (stdRegularUnitSimplex n)).equiv
          (basisFromSimplex hn S) (Equiv.refl (Fin n))) ((stdRegularUnitSimplex n).points 0)))
      ((stdRegularUnitSimplex n).points k.succ) = S.points k.succ
    simp only [AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
      AffineEquiv.constVAdd_apply, vadd_eq_add]
    rw [hv, LinearEquiv.map_add, hL]
    abel

theorem affineEquivFromStdRegular_unique (hn : finrank ℝ V = n) (S : Simplex ℝ V n)
    {A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] V}
    (hA : ∀ i : Fin (n + 1), A ((stdRegularUnitSimplex n).points i) = S.points i) :
    A = affineEquivFromStdRegular hn S := by
  set B := affineEquivFromStdRegular hn S
  have hA_eq (x : EuclideanSpace ℝ (Fin n)) : A x = A.linear x + A 0 := by
    simpa [vadd_eq_add] using A.map_vadd 0 x
  have hB_eq (x : EuclideanSpace ℝ (Fin n)) : B x = B.linear x + B 0 := by
    simpa [vadd_eq_add] using B.map_vadd 0 x
  have hlin : A.linear = B.linear := by
    apply LinearEquiv.toLinearMap_injective
    refine (basisFromSimplex finrank_euclideanSpace_fin (stdRegularUnitSimplex n)).ext fun k ↦ ?_
    simp only [LinearEquiv.coe_coe]
    rw [basisFromSimplex_apply]
    have hkA := hA k.succ; have h0A := hA 0
    have hkB := affineEquivFromStdRegular_apply_std hn S k.succ
    have h0B := affineEquivFromStdRegular_apply_std hn S 0
    rw [hA_eq] at hkA h0A; rw [hB_eq] at hkB h0B
    rw [map_sub, map_sub]
    calc A.linear ((stdRegularUnitSimplex n).points k.succ) -
          A.linear ((stdRegularUnitSimplex n).points 0)
        = (A.linear ((stdRegularUnitSimplex n).points k.succ) + A 0) -
            (A.linear ((stdRegularUnitSimplex n).points 0) + A 0) := by abel
      _ = S.points k.succ - S.points 0 := by rw [hkA, h0A]
      _ = (B.linear ((stdRegularUnitSimplex n).points k.succ) + B 0) -
            (B.linear ((stdRegularUnitSimplex n).points 0) + B 0) := by rw [hkB, h0B]
      _ = B.linear ((stdRegularUnitSimplex n).points k.succ) -
            B.linear ((stdRegularUnitSimplex n).points 0) := by abel
  have h0A := hA 0; have h0B := affineEquivFromStdRegular_apply_std hn S 0
  rw [hA_eq, hlin] at h0A; rw [hB_eq] at h0B
  have hzero : A 0 = B 0 := add_left_cancel (h0A.trans h0B.symm)
  ext x; rw [hA_eq, hB_eq, hlin, hzero]

theorem affineEquivFromStdRegular_zero (hn : finrank ℝ V = n) (S : Simplex ℝ V n) :
    affineEquivFromStdRegular hn S 0 = S.centroid := by
  set A := affineEquivFromStdRegular hn S
  have hA_eq (x : EuclideanSpace ℝ (Fin n)) : A x = A.linear x + A 0 := by
    simpa [vadd_eq_add] using A.map_vadd 0 x
  have hsum_v : ∑ i : Fin (n + 1), (stdRegularUnitSimplex n).points i = 0 :=
    stdRegularUnitSimplex_sum_eq_zero n
  have hsum_diff : ∑ i : Fin (n + 1),
      ((stdRegularUnitSimplex n).points i - (stdRegularUnitSimplex n).points 0) =
      -(((n : ℝ) + 1) • (stdRegularUnitSimplex n).points 0) := by
    simp only [Finset.sum_sub_distrib, hsum_v, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, zero_sub]
    have hcard : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [← Nat.cast_smul_eq_nsmul ℝ (n + 1), hcard]
  have hmap_sum : ∑ i : Fin (n + 1), (S.points i - S.points 0) =
      A.linear (-(((n : ℝ) + 1) • (stdRegularUnitSimplex n).points 0)) := by
    rw [← hsum_diff, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := affineEquivFromStdRegular_apply_std hn S i
    have h0 := affineEquivFromStdRegular_apply_std hn S 0
    rw [hA_eq] at hi h0
    rw [map_sub, ← hi, ← h0]; abel
  have hcent := S.centroid_eq_smul_sum_vsub_vadd (i := 0)
  simp only [vsub_eq_sub, vadd_eq_add] at hcent
  have h0_eq : A ((stdRegularUnitSimplex n).points 0) = S.points 0 :=
    affineEquivFromStdRegular_apply_std hn S 0
  rw [hA_eq] at h0_eq
  rw [hcent, hmap_sum, map_neg, map_smul, smul_neg, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]
  exact eq_add_of_sub_eq (by rw [← h0_eq]; abel)

/-- The **minimal circumscribed ellipsoid** `E(S)` of an `n`-simplex `S` in an `n`-dimensional
real inner product space `V` (`n ≥ 1`), defined canonically as the image of `closedBall 0 1`
under `affineEquivFromStdRegular hn S`. -/
noncomputable def minimalEllipsoid (hn : finrank ℝ V = n) (S : Simplex ℝ V n) : Set V :=
  (affineEquivFromStdRegular hn S) '' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

theorem minimalEllipsoid_eq_image_closedBall (hn : finrank ℝ V = n) (S : Simplex ℝ V n) :
    minimalEllipsoid hn S =
      (affineEquivFromStdRegular hn S) '' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  simp only [minimalEllipsoid]

private noncomputable def affineSelfEquivFromBall (hn : finrank ℝ V = n) (S : Simplex ℝ V n) :
    V ≃ᵃ[ℝ] V :=
  (stdIsometryEquiv hn).symm.toLinearEquiv.toAffineEquiv.trans (affineEquivFromStdRegular hn S)

private theorem affineSelfEquivFromBall_image_closedBall (hn : finrank ℝ V = n)
    (S : Simplex ℝ V n) :
    affineSelfEquivFromBall hn S '' closedBall (0 : V) 1 = minimalEllipsoid hn S := by
  have hball : (stdIsometryEquiv hn).symm '' closedBall (0 : V) 1 =
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext x; simp only [Set.mem_image, mem_closedBall_zero_iff]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ by rw [← hxy, LinearIsometryEquiv.norm_map]; exact hy,
      fun hx ↦ ⟨stdIsometryEquiv hn x, by simpa using hx, (stdIsometryEquiv hn).symm_apply_apply x⟩⟩
  rw [minimalEllipsoid_eq_image_closedBall, ← hball, ← Set.image_comp]
  rfl

private theorem affineSelfEquivFromBall_zero (hn : finrank ℝ V = n) (S : Simplex ℝ V n) :
    affineSelfEquivFromBall hn S 0 = S.centroid := by
  simp [affineSelfEquivFromBall, affineEquivFromStdRegular_zero hn S]

/-- `minimalEllipsoid hn S` is a minimal circumscribed ellipsoid of the vertex set of `S`. -/
theorem minimalEllipsoid_isMinimalEllipsoid (hn : finrank ℝ V = n) (S : Simplex ℝ V n) :
    IsMinimalEllipsoid (Set.range S.points) (minimalEllipsoid hn S) := by
  let Φ := stdIsometryEquiv hn
  let e := affineSelfEquivFromBall hn S
  have heΦ (i : Fin (n + 1)) : e (Φ ((stdRegularUnitSimplex n).points i)) = S.points i := by
    simp only [e, affineSelfEquivFromBall, Φ, AffineEquiv.trans_apply,
      LinearEquiv.coe_toAffineEquiv, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.symm_apply_apply]
    exact affineEquivFromStdRegular_apply_std hn S i
  have hrange : Set.range S.points = e '' (Φ '' Set.range (stdRegularUnitSimplex n).points) := by
    ext y; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (heΦ i).trans hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, (heΦ i).symm.trans hi⟩⟩
  rw [hrange, ← affineSelfEquivFromBall_image_closedBall hn S,
    isMinimalEllipsoid_image_affineEquiv_iff, isMinimalEllipsoid_closedBall_one_iff]
  refine isAffineLownerPosition_iff.2 ⟨fun _ ⟨x, hx, h⟩ ↦ by
      rw [← h, mem_closedBall_zero_iff, Φ.norm_map]
      exact mem_closedBall_zero_iff.1
        ((stdRegularUnitSimplex_isAffineLownerPosition_range n).subset_closedBall hx),
    fun T w hmaps ↦ ?_⟩
  let T' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Φ.symm.toContinuousLinearEquiv : V →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
      (T.comp (Φ.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] V))
  have hmaps' : MapsTo (fun x ↦ T' x + Φ.symm w) (Set.range (stdRegularUnitSimplex n).points)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := fun x hx ↦ by
    have h1 := mem_closedBall_zero_iff.1 (hmaps ⟨x, hx, rfl⟩)
    have hadd : T' x + Φ.symm w = Φ.symm (T (Φ x) + w) := by
      change Φ.symm (T (Φ x)) + Φ.symm w = Φ.symm (T (Φ x) + w)
      exact (Φ.symm.map_add _ _).symm
    dsimp only
    rw [mem_closedBall_zero_iff, hadd, Φ.symm.norm_map]
    exact h1
  have hdet := (stdRegularUnitSimplex_isAffineLownerPosition_range n).abs_det_le_one hmaps'
  have hdet_eq : T'.det = T.det := by
    change ((Φ.symm.toLinearEquiv : V →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ
      (T : V →ₗ[ℝ] V) ∘ₗ
      (Φ.symm.toLinearEquiv.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V)).det =
      (T : V →ₗ[ℝ] V).det
    exact LinearMap.det_conj (T : V →ₗ[ℝ] V) Φ.symm.toLinearEquiv
  rwa [hdet_eq] at hdet

/-- `minimalEllipsoid hn S` is a minimal circumscribed ellipsoid of
`convexHull ℝ (Set.range S.points)`. -/
theorem minimalEllipsoid_isMinimalEllipsoid_convexHull (hn : finrank ℝ V = n) (S : Simplex ℝ V n) :
    IsMinimalEllipsoid (convexHull ℝ (Set.range S.points)) (minimalEllipsoid hn S) :=
  (isMinimalEllipsoid_convexHull_iff _ _).2 (minimalEllipsoid_isMinimalEllipsoid hn S)

/-- Any minimal circumscribed ellipsoid of `S` coincides with `minimalEllipsoid hn S`. -/
theorem minimalEllipsoid_eq_of_isMinimalEllipsoid (hn : finrank ℝ V = n) (S : Simplex ℝ V n)
    {E : Set V} (hE : IsMinimalEllipsoid (Set.range S.points) E) :
    E = minimalEllipsoid hn S :=
  hE.eq_of_isMinimalEllipsoid (minimalEllipsoid_isMinimalEllipsoid hn S)

/-- Every vertex of `S` lies on the frontier `frontier (minimalEllipsoid hn S)`. -/
theorem points_mem_frontier_minimalEllipsoid (hn : finrank ℝ V = n) (S : Simplex ℝ V n)
    (i : Fin (n + 1)) :
    S.points i ∈ frontier (minimalEllipsoid hn S) := by
  rw [← affineSelfEquivFromBall_image_closedBall hn S,
    IsEllipsoid.frontier_eq_image_sphere (e := affineSelfEquivFromBall hn S) rfl]
  refine ⟨stdIsometryEquiv hn ((stdRegularUnitSimplex n).points i), ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, stdRegularUnitSimplex_norm]
  · simp [affineSelfEquivFromBall, affineEquivFromStdRegular_apply_std hn S i]

/-- The center of `minimalEllipsoid hn S` coincides with the centroid `S.centroid`. -/
theorem center_minimalEllipsoid (hn : finrank ℝ V = n) (S : Simplex ℝ V n) :
    IsEllipsoid.center (minimalEllipsoid_isMinimalEllipsoid hn S).isEllipsoid = S.centroid :=
  (IsEllipsoid.center_eq_of_image_closedBall_eq
    (minimalEllipsoid_isMinimalEllipsoid hn S).isEllipsoid
    (affineSelfEquivFromBall_image_closedBall hn S)).trans (affineSelfEquivFromBall_zero hn S)

/-- Minimal circumscribed ellipsoids of simplices commute with affine equivalences. -/
theorem minimalEllipsoid_map_affineEquiv (hn : finrank ℝ V = n) (S : Simplex ℝ V n)
    (f : V ≃ᵃ[ℝ] V) :
    minimalEllipsoid hn (S.map f.toAffineMap f.injective) = f '' minimalEllipsoid hn S := by
  refine (minimalEllipsoid_eq_of_isMinimalEllipsoid hn (S.map f.toAffineMap f.injective) ?_).symm
  have hrange : Set.range (S.map f.toAffineMap f.injective).points = f '' Set.range S.points := by
    ext y
    simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨S.points a, ⟨a, rfl⟩, ha⟩, fun ⟨_, ⟨a, rfl⟩, ha⟩ ↦ ⟨a, ha⟩⟩
  rw [hrange]
  exact (minimalEllipsoid_isMinimalEllipsoid hn S).image_affineEquiv f

/-- **Ball rigidity.** `minimalEllipsoid hn S` is a Euclidean closed ball in `V` if and only if
`S` is equilateral; when `S` is equilateral, the center is `S.centroid`. -/
theorem minimalEllipsoid_eq_closedBall_iff (hn : finrank ℝ V = n) (S : Simplex ℝ V n) :
    (∃ (c₀ : V) (r : ℝ), 0 < r ∧ minimalEllipsoid hn S = closedBall c₀ r) ↔ S.Equilateral := by
  constructor
  · rintro ⟨c₀, r, hr, hball⟩
    have hc₀ : c₀ = S.centroid := by
      have hc1 : IsEllipsoid.center (isEllipsoid_closedBall c₀ hr) = c₀ :=
        IsEllipsoid.center_closedBall c₀ hr
      have hc2 : IsEllipsoid.center (minimalEllipsoid_isMinimalEllipsoid hn S).isEllipsoid =
          S.centroid :=
        center_minimalEllipsoid hn S
      rw [← hc1, ← hc2]
      exact IsEllipsoid.center_eq_of_eq (isEllipsoid_closedBall c₀ hr)
        (minimalEllipsoid_isMinimalEllipsoid hn S).isEllipsoid hball.symm
    subst hc₀
    refine ⟨r * Real.sqrt (2 * ((n : ℝ) + 1) / n), fun i j hij ↦ ?_⟩
    set A := affineEquivFromStdRegular hn S
    let T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] V := A.linear
    have hA_apply (x : EuclideanSpace ℝ (Fin n)) : A x = T x + S.centroid := by
      have h1 : A x = T x + A 0 := by simpa [T, vadd_eq_add] using A.map_vadd 0 x
      rw [h1, affineEquivFromStdRegular_zero hn S]
    have hT_ball : T '' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 = closedBall (0 : V) r := by
      have himg : A '' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 = closedBall S.centroid r :=
        (minimalEllipsoid_eq_image_closedBall hn S).symm.trans hball
      ext y; simp only [Set.mem_image, mem_closedBall, dist_eq_norm, sub_zero]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ?_⟩
      · have hmem : T x + S.centroid ∈ closedBall S.centroid r :=
          himg.subset ⟨x, mem_closedBall_zero_iff.2 hx, hA_apply x⟩
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right] at hmem
        rwa [← hxy]
      · obtain ⟨x, hx, hxy⟩ := himg.symm.subset
          (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]; exact hy :
            y + S.centroid ∈ closedBall S.centroid r)
        rw [mem_closedBall_zero_iff] at hx
        rw [hA_apply] at hxy
        exact ⟨x, hx, add_right_cancel hxy⟩
    have hT_norm (x : EuclideanSpace ℝ (Fin n)) : ‖T x‖ = r * ‖x‖ := by
      by_cases hx : x = 0
      · simp [hx]
      have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hle : ‖T x‖ ≤ r * ‖x‖ := by
        have hmem := hT_ball.subset ⟨‖x‖⁻¹ • x, mem_closedBall_zero_iff.2 (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxpos.le),
            inv_mul_cancel₀ hxpos.ne']), rfl⟩
        rw [mem_closedBall_zero_iff, map_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hxpos.le)] at hmem
        have hmul := (inv_mul_le_iff₀ hxpos).1 hmem
        linarith
      have hge : r * ‖x‖ ≤ ‖T x‖ := by
        have hTx_ne : T x ≠ 0 := by simpa using T.injective.ne hx
        have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.2 hTx_ne
        have hmem : (r * ‖T x‖⁻¹) • T x ∈ closedBall (0 : V) r := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
            mul_assoc, inv_mul_cancel₀ hTx_pos.ne', mul_one]
        obtain ⟨u, hu, hu_eq⟩ := hT_ball.symm.subset hmem
        have hu_x : u = (r * ‖T x‖⁻¹) • x := T.injective (hu_eq.trans (map_smul T _ x).symm)
        rw [mem_closedBall_zero_iff, hu_x, norm_smul, Real.norm_of_nonneg (by positivity)] at hu
        have hmul := mul_le_mul_of_nonneg_left hu hTx_pos.le
        have hcancel : ‖T x‖ * (r * ‖T x‖⁻¹ * ‖x‖) = r * ‖x‖ := by
          calc ‖T x‖ * (r * ‖T x‖⁻¹ * ‖x‖) = (‖T x‖ * ‖T x‖⁻¹) * (r * ‖x‖) := by ring
            _ = r * ‖x‖ := by rw [mul_inv_cancel₀ hTx_pos.ne']; ring
        rw [hcancel, mul_one] at hmul
        exact hmul
      exact le_antisymm hle hge
    have hpij : S.points i - S.points j =
        T ((stdRegularUnitSimplex n).points i - (stdRegularUnitSimplex n).points j) := by
      have hi := affineEquivFromStdRegular_apply_std hn S i
      have hj := affineEquivFromStdRegular_apply_std hn S j
      rw [hA_apply] at hi hj
      rw [← hi, ← hj, map_sub]; abel
    rw [dist_eq_norm, hpij, hT_norm, ← dist_eq_norm, stdRegularUnitSimplex_dist_ne n hij]
  · rintro ⟨a, ha⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have ha_pos : 0 < a := by
      have h10 : (0 : Fin (n + 1)) ≠ Fin.last n := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        exact NeZero.ne n hv.symm
      rw [← ha 0 (Fin.last n) h10, dist_pos]
      exact S.independent.injective.ne h10
    let r : ℝ := a * Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1)))
    have hr_pos : 0 < r := mul_pos ha_pos (Real.sqrt_pos.2 (by positivity))
    have hr_sq : r ^ 2 = a ^ 2 * ((n : ℝ) / (2 * ((n : ℝ) + 1))) := by
      dsimp [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hnorm_c (i : Fin (n + 1)) : ‖S.points i - S.centroid‖ ^ 2 = r ^ 2 := by
      have hdiff : ((n : ℝ) + 1) • (S.points i - S.centroid) =
          ∑ k : Fin (n + 1), (S.points i - S.points k) := by
        have h0 := congrArg Neg.neg (S.smul_centroid_vsub_point_eq_sum_vsub i)
        simp only [vsub_eq_sub, ← Finset.sum_neg_distrib, neg_sub] at h0
        rwa [← smul_neg, neg_sub] at h0
      have hsq1 : (((n : ℝ) + 1) ^ 2) * ‖S.points i - S.centroid‖ ^ 2 =
          ‖∑ k : Fin (n + 1), (S.points i - S.points k)‖ ^ 2 := by
        rw [← hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      have hpol (k l : Fin (n + 1)) :
          ⟪S.points i - S.points k, S.points i - S.points l⟫_ℝ =
            (1 / 2 : ℝ) * (‖S.points i - S.points k‖ ^ 2 + ‖S.points i - S.points l‖ ^ 2 -
              ‖S.points k - S.points l‖ ^ 2) := by
        have hid : (S.points i - S.points k) - (S.points i - S.points l) =
            S.points l - S.points k := by abel
        have hsub := norm_sub_sq_real (S.points i - S.points k) (S.points i - S.points l)
        rw [hid, norm_sub_rev] at hsub
        linarith
      have hsum_d (m : Fin (n + 1)) : ∑ k : Fin (n + 1), ‖S.points m - S.points k‖ ^ 2 =
          (n : ℝ) * a ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), sub_self, norm_zero, sq, mul_zero,
          zero_add]
        have herase : ∑ k ∈ Finset.univ.erase m, ‖S.points m - S.points k‖ ^ 2 =
            ∑ _k ∈ Finset.univ.erase m, a ^ 2 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [← dist_eq_norm, ha m k (Finset.ne_of_mem_erase hk).symm]
        rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
      have hsq2 : ‖∑ k : Fin (n + 1), (S.points i - S.points k)‖ ^ 2 =
          (n : ℝ) * ((n : ℝ) + 1) * a ^ 2 / 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp_rw [inner_sum, hpol]
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_d,
          Nat.cast_add, Nat.cast_one]
        ring
      rw [hsq2] at hsq1
      have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hcancel : (((n : ℝ) + 1) ^ 2) * (a ^ 2 * ((n : ℝ) / (2 * ((n : ℝ) + 1)))) =
          (n : ℝ) * ((n : ℝ) + 1) * a ^ 2 / 2 := by
        field_simp [hpos1.ne']
      rw [hr_sq]
      exact mul_left_cancel₀ (sq_pos_of_pos hpos1).ne' (hsq1.trans hcancel.symm)
    have hinner_ij {i j : Fin (n + 1)} (hij : i ≠ j) :
        ⟪S.points i - S.centroid, S.points j - S.centroid⟫_ℝ = -(1 / (n : ℝ)) * r ^ 2 := by
      have hid : (S.points i - S.centroid) - (S.points j - S.centroid) =
          S.points i - S.points j := by abel
      have hsub := norm_sub_sq_real (S.points i - S.centroid) (S.points j - S.centroid)
      rw [hid, hnorm_c i, hnorm_c j, ← dist_eq_norm, ha i j hij] at hsub
      have hinner_val :
          ⟪S.points i - S.centroid, S.points j - S.centroid⟫_ℝ = r ^ 2 - a ^ 2 / 2 := by
        linarith
      rw [hinner_val, hr_sq]
      field_simp [hn_pos.ne']; ring
    set A := affineEquivFromStdRegular hn S
    let T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] V := A.linear
    have hA_apply (x : EuclideanSpace ℝ (Fin n)) : A x = T x + S.centroid := by
      have h1 : A x = T x + A 0 := by simpa [T, vadd_eq_add] using A.map_vadd 0 x
      rw [h1, affineEquivFromStdRegular_zero hn S]
    have hT_v (i : Fin (n + 1)) :
        T ((stdRegularUnitSimplex n).points i) = S.points i - S.centroid := by
      have hi := affineEquivFromStdRegular_apply_std hn S i
      rw [hA_apply] at hi; exact eq_sub_of_add_eq hi
    have hT_inner (i j : Fin (n + 1)) :
        ⟪T ((stdRegularUnitSimplex n).points i), T ((stdRegularUnitSimplex n).points j)⟫_ℝ =
          r ^ 2 * ⟪(stdRegularUnitSimplex n).points i, (stdRegularUnitSimplex n).points j⟫_ℝ := by
      rw [hT_v i, hT_v j]
      by_cases hij : i = j
      · subst hij
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm_c i,
          stdRegularUnitSimplex_norm, one_pow, mul_one]
      · rw [hinner_ij hij, stdRegularUnitSimplex_inner_ne n hij]; ring
    have hT_norm (x : EuclideanSpace ℝ (Fin n)) : ‖T x‖ = r * ‖x‖ := by
      have hx : x ∈ Submodule.span ℝ (Set.range (stdRegularUnitSimplex n).points) := by
        rw [span_stdRegularUnitSimplex_eq_top]; trivial
      obtain ⟨w, hw⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hx
      have hsq : ‖T x‖ ^ 2 = (r * ‖x‖) ^ 2 := by
        rw [← hw, map_finsuppSum, ← real_inner_self_eq_norm_sq, mul_pow,
          ← real_inner_self_eq_norm_sq]
        simp only [Finsupp.sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hT_inner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    refine ⟨S.centroid, r, hr_pos, ?_⟩
    rw [minimalEllipsoid_eq_image_closedBall]
    ext y; simp only [Set.mem_image, mem_closedBall, dist_eq_norm, sub_zero]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨T.symm (y - S.centroid), ?_, ?_⟩⟩
    · rw [← hxy, hA_apply, add_sub_cancel_right, hT_norm]; nlinarith
    · have hnorm_symm : r * ‖T.symm (y - S.centroid)‖ = ‖y - S.centroid‖ := by
        simpa [T.apply_symm_apply] using (hT_norm (T.symm (y - S.centroid))).symm
      nlinarith
    · rw [hA_apply, T.apply_symm_apply, sub_add_cancel]

end MinimalEllipsoidSimplex

/-! ### Opposite-face barycentric rays on the minimal ellipsoid of a simplex -/

section BarycentricRays

/-- The centroid `g_J = (1 / |J|) • ∑ j ∈ J, S.points j` of the subface indexed by `J`. -/
noncomputable def subfaceCentroid {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (S : Simplex ℝ V n) (J : Finset (Fin (n + 1))) : V :=
  ((J.card : ℝ)⁻¹) • ∑ j ∈ J, S.points j

/-- The centroid `h_J = (1 / (n + 1 - |J|)) • ∑ j ∈ Jᶜ, S.points j` of the opposite face. -/
noncomputable def oppositeSubfaceCentroid {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (S : Simplex ℝ V n) (J : Finset (Fin (n + 1))) : V :=
  (((n + 1 - J.card : ℕ) : ℝ)⁻¹) • ∑ j ∈ Jᶜ, S.points j

/-- The radial expansion factor `ϱ = √(m * n / (n - m + 1))` for an `m`-subset of `n + 1`
vertices. -/
noncomputable def rayCoeff (n m : ℕ) : ℝ :=
  Real.sqrt (((m : ℝ) * n) / ((n : ℝ) - m + 1))

/-- The barycentric ray point `y_J = (1 + ϱ) • S.centroid - ϱ • g_J` on the boundary of `E(S)`. -/
noncomputable def ellipsoidRayPoint {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (S : Simplex ℝ V n) (J : Finset (Fin (n + 1))) : V :=
  (1 + rayCoeff n J.card) • S.centroid - rayCoeff n J.card • subfaceCentroid S J

theorem rayCoeff_pos {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) : 0 < rayCoeff n m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hden : (0 : ℝ) < (n : ℝ) - m + 1 := by
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    linarith
  exact Real.sqrt_pos.2 (div_pos (mul_pos hm_pos hn_pos) hden)

theorem rayCoeff_sq {n m : ℕ} (hmn : m ≤ n) :
    rayCoeff n m ^ 2 = ((m : ℝ) * n) / ((n : ℝ) - m + 1) := by
  have hden : 0 ≤ (n : ℝ) - m + 1 := by
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    linarith
  exact Real.sq_sqrt (by positivity)

theorem subfaceCentroid_map_affineEquiv {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (S : Simplex ℝ V n) (f : V ≃ᵃ[ℝ] V) {J : Finset (Fin (n + 1))} (hJ : 1 ≤ J.card) :
    subfaceCentroid (S.map f.toAffineMap f.injective) J = f (subfaceCentroid S J) := by
  have hm_pos : (0 : ℝ) < J.card := Nat.cast_pos.2 (by omega)
  have hf_eq (x : V) : f x = f.linear x + f 0 := by
    simpa [vadd_eq_add] using f.map_vadd 0 x
  have hsum_f : ∑ j ∈ J, f (S.points j) =
      f.linear (∑ j ∈ J, S.points j) + (J.card : ℝ) • f 0 := by
    have hcongr : ∑ j ∈ J, f (S.points j) = ∑ j ∈ J, (f.linear (S.points j) + f 0) :=
      Finset.sum_congr rfl fun j _ ↦ hf_eq (S.points j)
    rw [hcongr, Finset.sum_add_distrib, map_sum, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ J.card]
  change ((J.card : ℝ)⁻¹) • ∑ j ∈ J, f (S.points j) = f (subfaceCentroid S J)
  rw [subfaceCentroid, hsum_f, hf_eq (((J.card : ℝ)⁻¹) • ∑ j ∈ J, S.points j),
    smul_add, map_smul, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]

theorem ellipsoidRayPoint_map_affineEquiv {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (S : Simplex ℝ V n) (f : V ≃ᵃ[ℝ] V) {J : Finset (Fin (n + 1))} (hJ : 1 ≤ J.card) :
    ellipsoidRayPoint (S.map f.toAffineMap f.injective) J = f (ellipsoidRayPoint S J) := by
  have hcent : (S.map f.toAffineMap f.injective).centroid = f S.centroid := by
    have h1 := subfaceCentroid_map_affineEquiv S f (J := Finset.univ) (by simp)
    have h2 : ∀ (T : Simplex ℝ V n), subfaceCentroid T Finset.univ = T.centroid := fun T ↦ by
      rw [subfaceCentroid, T.centroid_eq_smul_sum_vsub_vadd (i := 0)]
      simp only [vsub_eq_sub, vadd_eq_add, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
      have hcard : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [← Nat.cast_smul_eq_nsmul ℝ (n + 1), hcard, smul_sub, smul_smul,
        inv_mul_cancel₀ (by positivity), one_smul, sub_add_cancel]
    rwa [h2, h2] at h1
  have hf_eq (x : V) : f x = f.linear x + f 0 := by
    simpa [vadd_eq_add] using f.map_vadd 0 x
  rw [ellipsoidRayPoint, ellipsoidRayPoint, hcent, subfaceCentroid_map_affineEquiv S f hJ,
    hf_eq (S.centroid), hf_eq (subfaceCentroid S J),
    hf_eq ((1 + rayCoeff n J.card) • S.centroid - rayCoeff n J.card • subfaceCentroid S J),
    map_sub f.linear, map_smul f.linear, map_smul f.linear, smul_add, smul_add]
  module

/-- **Opposite-face barycentric ray intersection.** For any `J ⊆ Fin (n + 1)` with `1 ≤ J.card ≤ n`,
`g_J ∈ E(S)`, `h_J ≠ g_J`, `S.centroid` lies strictly between `g_J` and `h_J` inside
`interior E(S)`, and the ray `{g_J + t • (h_J - g_J) | t > 0}` meets `frontier E(S)` at the
unique positive parameter `t_J = ((n + 1 - |J|) / (n + 1)) * (1 + ϱ)`, producing
`y_J = (1 + ϱ) • S.centroid - ϱ • g_J`. -/
theorem existsUnique_pos_subfaceCentroid_add_smul_mem_frontier_minimalEllipsoid
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} [NeZero n] (hn : finrank ℝ V = n) (S : Simplex ℝ V n)
    {J : Finset (Fin (n + 1))} (hJ1 : 1 ≤ J.card) (hJn : J.card ≤ n) :
    subfaceCentroid S J ∈ minimalEllipsoid hn S ∧
      oppositeSubfaceCentroid S J ≠ subfaceCentroid S J ∧
      S.centroid = subfaceCentroid S J +
        (((n + 1 - J.card : ℕ) : ℝ) / ((n : ℝ) + 1)) •
          (oppositeSubfaceCentroid S J - subfaceCentroid S J) ∧
      (∃! t : ℝ, 0 < t ∧
        subfaceCentroid S J + t • (oppositeSubfaceCentroid S J - subfaceCentroid S J) ∈
          frontier (minimalEllipsoid hn S)) ∧
      subfaceCentroid S J +
        ((((n + 1 - J.card : ℕ) : ℝ) / ((n : ℝ) + 1)) * (1 + rayCoeff n J.card)) •
          (oppositeSubfaceCentroid S J - subfaceCentroid S J) =
        ellipsoidRayPoint S J := by
  have hm_pos : (0 : ℝ) < J.card := Nat.cast_pos.2 (by omega)
  have hrem_pos : (0 : ℝ) < (n + 1 - J.card : ℕ) := Nat.cast_pos.2 (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum_split : ∑ j ∈ J, S.points j + ∑ j ∈ Jᶜ, S.points j =
      ((n : ℝ) + 1) • S.centroid := by
    rw [Finset.sum_add_sum_compl]
    have h1 := S.smul_centroid_vsub_point_eq_sum_vsub 0
    simp only [vsub_eq_sub, ← Nat.cast_smul_eq_nsmul ℝ (n + 1), Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
    have hcard : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcard, smul_sub] at h1
    exact sub_left_inj.1 h1.symm
  have hg_sum : (J.card : ℝ) • subfaceCentroid S J = ∑ j ∈ J, S.points j := by
    rw [subfaceCentroid, smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
  have hh_sum : ((n + 1 - J.card : ℕ) : ℝ) • oppositeSubfaceCentroid S J =
      ∑ j ∈ Jᶜ, S.points j := by
    rw [oppositeSubfaceCentroid, smul_smul, mul_inv_cancel₀ hrem_pos.ne', one_smul]
  have hcent_rel : S.centroid = subfaceCentroid S J +
      (((n + 1 - J.card : ℕ) : ℝ) / ((n : ℝ) + 1)) •
        (oppositeSubfaceCentroid S J - subfaceCentroid S J) := by
    symm
    apply smul_right_injective V hn1_pos.ne'
    dsimp only
    have hcard_sum : (J.card : ℝ) + ((n + 1 - J.card : ℕ) : ℝ) = (n : ℝ) + 1 := by
      exact_mod_cast Nat.add_sub_cancel' (by omega : J.card ≤ n + 1)
    calc ((n : ℝ) + 1) • (subfaceCentroid S J +
          (((n + 1 - J.card : ℕ) : ℝ) / ((n : ℝ) + 1)) •
            (oppositeSubfaceCentroid S J - subfaceCentroid S J))
        = ((n : ℝ) + 1) • subfaceCentroid S J +
            ((n + 1 - J.card : ℕ) : ℝ) • (oppositeSubfaceCentroid S J - subfaceCentroid S J) := by
          rw [smul_add, smul_smul, mul_div_cancel₀ _ hn1_pos.ne']
      _ = ((n : ℝ) + 1 - ((n + 1 - J.card : ℕ) : ℝ)) • subfaceCentroid S J +
            ((n + 1 - J.card : ℕ) : ℝ) • oppositeSubfaceCentroid S J := by module
      _ = (J.card : ℝ) • subfaceCentroid S J +
            ((n + 1 - J.card : ℕ) : ℝ) • oppositeSubfaceCentroid S J := by
          congr 2; linarith
      _ = ((n : ℝ) + 1) • S.centroid := by rw [hg_sum, hh_sum, hsum_split]
  have hg_mem : subfaceCentroid S J ∈ minimalEllipsoid hn S := by
    have hconv : subfaceCentroid S J ∈ convexHull ℝ (Set.range S.points) := by
      have hcm := J.centerMass_mem_convexHull (w := fun _ ↦ (1 : ℝ)) (z := S.points)
        (fun _ _ ↦ zero_le_one)
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact hm_pos)
        (fun j _ ↦ Set.mem_range_self j)
      have heq_cm : J.centerMass (fun _ ↦ (1 : ℝ)) S.points = subfaceCentroid S J := by
        simp [Finset.centerMass, subfaceCentroid]
      rwa [heq_cm] at hcm
    exact (minimalEllipsoid_isMinimalEllipsoid_convexHull hn S).subset hconv
  have hne : oppositeSubfaceCentroid S J ≠ subfaceCentroid S J := by
    intro heq
    let w : Fin (n + 1) → ℝ := fun j ↦
      if j ∈ J then (J.card : ℝ)⁻¹ else -(((n + 1 - J.card : ℕ) : ℝ)⁻¹)
    have hw_sum : ∑ j : Fin (n + 1), w j = 0 := by
      rw [← Finset.sum_add_sum_compl J]
      have hs1 : ∑ j ∈ J, w j = 1 := by
        have hcongr : ∑ j ∈ J, w j = ∑ _j ∈ J, (J.card : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun j hj ↦ by simp [w, hj]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']
      have hs2 : ∑ j ∈ Jᶜ, w j = -1 := by
        have hcongr : ∑ j ∈ Jᶜ, w j = ∑ _j ∈ Jᶜ, -(((n + 1 - J.card : ℕ) : ℝ)⁻¹) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [w, Finset.mem_compl.1 hj]
        rw [hcongr, Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul,
          mul_neg, mul_inv_cancel₀ hrem_pos.ne']
      linarith
    have hw_vsub : Finset.univ.weightedVSub S.points w = 0 := by
      rw [Finset.univ.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero w S.points hw_sum
        (0 : V), Finset.weightedVSubOfPoint_apply]
      simp only [vsub_eq_sub, sub_zero]
      rw [← Finset.sum_add_sum_compl J]
      have hs1 : ∑ j ∈ J, w j • S.points j = subfaceCentroid S J := by
        rw [subfaceCentroid, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [w, hj]
      have hs2 : ∑ j ∈ Jᶜ, w j • S.points j = -oppositeSubfaceCentroid S J := by
        rw [oppositeSubfaceCentroid, ← neg_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j ∉ J := Finset.mem_compl.1 hj
        simp [w, hj']
      rw [hs1, hs2, heq, add_neg_cancel]
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1 (by omega : 0 < J.card)
    have hw_j₀ := (affineIndependent_iff_of_fintype ℝ S.points).1 S.independent w hw_sum hw_vsub j₀
    simp only [w, hj₀, ↓reduceIte, inv_eq_zero] at hw_j₀
    exact hm_pos.ne' hw_j₀
  have hray_eq : subfaceCentroid S J +
      ((((n + 1 - J.card : ℕ) : ℝ) / ((n : ℝ) + 1)) * (1 + rayCoeff n J.card)) •
        (oppositeSubfaceCentroid S J - subfaceCentroid S J) =
      ellipsoidRayPoint S J := by
    have hstep : (((n + 1 - J.card : ℕ) : ℝ) / ((n : ℝ) + 1)) •
        (oppositeSubfaceCentroid S J - subfaceCentroid S J) = S.centroid - subfaceCentroid S J :=
      eq_sub_of_add_eq' hcent_rel.symm
    calc subfaceCentroid S J +
          ((((n + 1 - J.card : ℕ) : ℝ) / ((n : ℝ) + 1)) * (1 + rayCoeff n J.card)) •
            (oppositeSubfaceCentroid S J - subfaceCentroid S J)
        = subfaceCentroid S J + (1 + rayCoeff n J.card) •
            ((((n + 1 - J.card : ℕ) : ℝ) / ((n : ℝ) + 1)) •
              (oppositeSubfaceCentroid S J - subfaceCentroid S J)) := by
          rw [mul_comm, mul_smul]
      _ = subfaceCentroid S J + (1 + rayCoeff n J.card) • (S.centroid - subfaceCentroid S J) := by
          rw [hstep]
      _ = ellipsoidRayPoint S J := by rw [ellipsoidRayPoint]; module
  have hfront_y : ellipsoidRayPoint S J ∈ frontier (minimalEllipsoid hn S) := by
    let Φ := stdIsometryEquiv hn
    let e := affineSelfEquivFromBall hn S
    rw [← affineSelfEquivFromBall_image_closedBall hn S,
      IsEllipsoid.frontier_eq_image_sphere (e := e) rfl]
    let gStar : EuclideanSpace ℝ (Fin n) := subfaceCentroid (stdRegularUnitSimplex n) J
    let S' : Simplex ℝ V n :=
      (stdRegularUnitSimplex n).map Φ.toAffineEquiv.toAffineMap Φ.toAffineEquiv.injective
    have hAg : e (Φ gStar) = subfaceCentroid S J := by
      have hS'_g : subfaceCentroid S' J = Φ gStar := by
        change ((J.card : ℝ)⁻¹) • ∑ j ∈ J, Φ ((stdRegularUnitSimplex n).points j) =
          Φ (((J.card : ℝ)⁻¹) • ∑ j ∈ J, (stdRegularUnitSimplex n).points j)
        rw [← map_sum, ← map_smul]
      have hmap : subfaceCentroid (S'.map e.toAffineMap e.injective) J = e (subfaceCentroid S' J) :=
        subfaceCentroid_map_affineEquiv S' e hJ1
      have hsimp_eq : S'.map e.toAffineMap e.injective = S := by
        ext i
        change e (Φ ((stdRegularUnitSimplex n).points i)) = S.points i
        simp only [e, affineSelfEquivFromBall, Φ, AffineEquiv.trans_apply,
          LinearEquiv.coe_toAffineEquiv, LinearIsometryEquiv.coe_toLinearEquiv,
          LinearIsometryEquiv.symm_apply_apply]
        exact affineEquivFromStdRegular_apply_std hn S i
      rw [← hS'_g, ← hmap, hsimp_eq]
    have hAy : e (-(rayCoeff n J.card) • Φ gStar) = ellipsoidRayPoint S J := by
      have he_eq (x : V) : e x = e.linear x + e 0 := by
        simpa [vadd_eq_add] using e.map_vadd 0 x
      have hAg' : e.linear (Φ gStar) + S.centroid = subfaceCentroid S J := by
        rw [he_eq (Φ gStar), affineSelfEquivFromBall_zero hn S] at hAg
        exact hAg
      have hlin_g : e.linear (Φ gStar) = subfaceCentroid S J - S.centroid :=
        eq_sub_of_add_eq hAg'
      calc e (-(rayCoeff n J.card) • Φ gStar)
          = e.linear (-(rayCoeff n J.card) • Φ gStar) + e 0 := he_eq _
        _ = -(rayCoeff n J.card) • (subfaceCentroid S J - S.centroid) + S.centroid := by
            rw [affineSelfEquivFromBall_zero hn S, LinearEquiv.map_smul, hlin_g]
        _ = ellipsoidRayPoint S J := by rw [ellipsoidRayPoint]; module
    have hgStar_norm_sq : ‖gStar‖ ^ 2 = (1 / rayCoeff n J.card) ^ 2 := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
      dsimp [gStar, subfaceCentroid]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, ← real_inner_self_eq_norm_sq,
        sum_inner]
      simp_rw [inner_sum]
      have hsum_inner : ∑ x ∈ J, ∑ y ∈ J,
          ⟪(stdRegularUnitSimplex n).points x, (stdRegularUnitSimplex n).points y⟫_ℝ =
          (J.card : ℝ) * (1 - ((J.card : ℝ) - 1) / n) := by
        have hrow (x : Fin (n + 1)) (hx : x ∈ J) :
            ∑ y ∈ J, ⟪(stdRegularUnitSimplex n).points x, (stdRegularUnitSimplex n).points y⟫_ℝ =
              1 - ((J.card : ℝ) - 1) / n := by
          rw [← Finset.add_sum_erase _ _ hx, real_inner_self_eq_norm_sq,
            stdRegularUnitSimplex_norm, one_pow]
          have herase : ∑ y ∈ J.erase x,
              ⟪(stdRegularUnitSimplex n).points x, (stdRegularUnitSimplex n).points y⟫_ℝ =
              (-(1 : ℝ) / n) * ((J.card : ℝ) - 1) := by
            have hcongr : ∑ y ∈ J.erase x,
                ⟪(stdRegularUnitSimplex n).points x, (stdRegularUnitSimplex n).points y⟫_ℝ =
                ∑ _y ∈ J.erase x, (-(1 : ℝ) / n) :=
              Finset.sum_congr rfl fun y hy ↦
                stdRegularUnitSimplex_inner_ne n (Finset.ne_of_mem_erase hy).symm
            rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hx, nsmul_eq_mul,
              Nat.cast_sub hJ1, Nat.cast_one]; ring
          rw [herase]; ring
        rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_inner, one_div, inv_pow, inv_pow, rayCoeff_sq hJn]
      have hden_ne : (n : ℝ) - (J.card : ℝ) + 1 ≠ 0 := by
        have : (J.card : ℝ) ≤ n := Nat.cast_le.2 hJn
        linarith
      field_simp [hm_pos.ne', hn_pos.ne', hden_ne]; ring
    have hgStar_norm : ‖gStar‖ = 1 / rayCoeff n J.card :=
      (sq_eq_sq₀ (norm_nonneg _) (by have := rayCoeff_pos hJ1 hJn; positivity)).1 hgStar_norm_sq
    refine ⟨-(rayCoeff n J.card) • Φ gStar, ?_, hAy⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (rayCoeff_pos hJ1 hJn), Φ.norm_map, hgStar_norm, one_div,
      mul_inv_cancel₀ (rayCoeff_pos hJ1 hJn).ne']
  have huniq : ∃! t : ℝ, 0 < t ∧
      subfaceCentroid S J + t • (oppositeSubfaceCentroid S J - subfaceCentroid S J) ∈
        frontier (minimalEllipsoid hn S) := by
    have h_ex :=
      IsEllipsoid.existsUnique_pos_add_smul_mem_frontier
        (minimalEllipsoid_isMinimalEllipsoid hn S).isEllipsoid hg_mem hne.symm
        ⟨((n + 1 - J.card : ℕ) : ℝ) / ((n : ℝ) + 1), by positivity, by
          rw [← hcent_rel, ← center_minimalEllipsoid hn S]
          exact IsEllipsoid.center_mem_interior
            (minimalEllipsoid_isMinimalEllipsoid hn S).isEllipsoid⟩
    obtain ⟨_, _, hu⟩ := h_ex
    have ht_val : 0 < (((n + 1 - J.card : ℕ) : ℝ) / ((n : ℝ) + 1)) * (1 + rayCoeff n J.card) := by
      have := rayCoeff_pos hJ1 hJn; positivity
    refine ⟨_, ⟨ht_val, hray_eq.symm ▸ hfront_y⟩, fun t ht ↦ ?_⟩
    exact (hu t ht).trans (hu _ ⟨ht_val, hray_eq.symm ▸ hfront_y⟩).symm
  exact ⟨hg_mem, hne, hcent_rel, huniq, hray_eq⟩

end BarycentricRays

/-! ### Volume extremality of inscribed regular simplices in a ball -/

section VolumeExtremality

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} [NeZero n]

private theorem minimalEllipsoid_eq_closedBall_of_equilateral_sphere
    (hn : finrank ℝ V = n) {S_reg : Simplex ℝ V n}
    (hreg_eq : S_reg.Equilateral) {c : V} {R : ℝ}
    (hreg_sph : ∀ i, S_reg.points i ∈ sphere c R) :
    minimalEllipsoid hn S_reg = closedBall c R := by
  obtain ⟨c₀, r₀, hr₀, hball⟩ := (minimalEllipsoid_eq_closedBall_iff hn S_reg).2 hreg_eq
  have hfront : frontier (minimalEllipsoid hn S_reg) = sphere c₀ r₀ := by
    rw [hball, frontier_closedBall _ hr₀.ne']
  have hdist0 : ∀ i, ‖S_reg.points i - c₀‖ = r₀ := fun i ↦ by
    have hi := points_mem_frontier_minimalEllipsoid hn S_reg i
    rwa [hfront, mem_sphere, dist_eq_norm] at hi
  have hdistc : ∀ i, ‖S_reg.points i - c‖ = R := fun i ↦ by
    have hi := hreg_sph i; rwa [mem_sphere, dist_eq_norm] at hi
  have hc_eq : c₀ = c := by
    have horth (k : Fin n) : ⟪S_reg.points k.succ - S_reg.points 0, c - c₀⟫_ℝ = 0 := by
      have hexp1 : ‖S_reg.points k.succ - c₀‖ ^ 2 - ‖S_reg.points k.succ - c‖ ^ 2 =
          2 * ⟪S_reg.points k.succ, c - c₀⟫_ℝ + (‖c₀‖ ^ 2 - ‖c‖ ^ 2) := by
        rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]; ring
      have hexp0 : ‖S_reg.points 0 - c₀‖ ^ 2 - ‖S_reg.points 0 - c‖ ^ 2 =
          2 * ⟪S_reg.points 0, c - c₀⟫_ℝ + (‖c₀‖ ^ 2 - ‖c‖ ^ 2) := by
        rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]; ring
      rw [hdist0 k.succ, hdistc k.succ] at hexp1; rw [hdist0 0, hdistc 0] at hexp0
      rw [inner_sub_left]; linarith
    have hmem_span : c - c₀ ∈ Submodule.span ℝ
        (Set.range (fun k : Fin n ↦ S_reg.points k.succ - S_reg.points 0)) := by
      have hb_eq : (fun k : Fin n ↦ S_reg.points k.succ - S_reg.points 0) =
          ⇑(basisFromSimplex hn S_reg) := by
        ext k; exact (basisFromSimplex_apply hn S_reg k).symm
      rw [hb_eq, (basisFromSimplex hn S_reg).span_eq]; trivial
    have hself : ⟪c - c₀, c - c₀⟫_ℝ = 0 := by
      refine Submodule.span_induction (p := fun x _ ↦ ⟪x, c - c₀⟫_ℝ = 0)
        (fun y hy ↦ ?_) (inner_zero_left _)
        (fun u v _ _ hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
        (fun a u _ hu ↦ by rw [inner_smul_left, RCLike.conj_to_real, hu, mul_zero]) hmem_span
      obtain ⟨k, rfl⟩ := hy; exact horth k
    exact (sub_eq_zero.1 (inner_self_eq_zero.1 hself)).symm
  subst hc_eq; have hr_eq : r₀ = R := by rw [← hdist0 0, hdistc 0]
  rwa [hr_eq] at hball

private theorem measureReal_simplex_and_ellipsoid_eq
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (hn : finrank ℝ V = n) (T : Simplex ℝ V n) :
    let Φ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] V := stdIsometryEquiv hn
    let ν : Measure (EuclideanSpace ℝ (Fin n)) := Measure.map Φ.symm μ
    let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (Φ.symm.toLinearEquiv : V →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ
        ((affineEquivFromStdRegular hn T).linear : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V)
    μ.real (convexHull ℝ (Set.range T.points)) =
      |L.det| * ν.real (convexHull ℝ (Set.range (stdRegularUnitSimplex n).points)) ∧
    μ.real (minimalEllipsoid hn T) =
      |L.det| * ν.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  dsimp only
  let Φ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] V := stdIsometryEquiv hn
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := Measure.map Φ.symm μ
  have : ν.IsAddHaarMeasure := Φ.symm.toContinuousLinearEquiv.isAddHaarMeasure_map μ
  let A := affineEquivFromStdRegular hn T
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Φ.symm.toLinearEquiv : V →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ
      (A.linear : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V)
  have hmap_set (K : Set (EuclideanSpace ℝ (Fin n))) :
      Φ.symm '' (A '' K) = (Φ.symm (A 0) +ᵥ (L '' K)) := by
    ext z; simp only [Set.mem_image, mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨L x, ⟨x, hx, rfl⟩, ?_⟩
      have hAx : A x = A.linear x + A 0 := by simpa [vadd_eq_add] using A.map_vadd 0 x
      rw [hAx, map_add, add_comm]; rfl
    · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
      refine ⟨A x, ⟨x, hx, rfl⟩, ?_⟩
      have hAx : A x = A.linear x + A 0 := by simpa [vadd_eq_add] using A.map_vadd 0 x
      rw [hAx, map_add, add_comm]; exact h
  have hmeas_push (S : Set V) (hS : MeasurableSet S) :
      ν.real (Φ.symm '' S) = μ.real S := by
    have hemb : MeasurableEmbedding Φ.symm :=
      Φ.symm.toContinuousLinearEquiv.toHomeomorph.isOpenEmbedding.measurableEmbedding
    rw [measureReal_def, measureReal_def,
      Measure.map_apply hemb.measurable (hemb.measurableSet_image.2 hS),
      Set.preimage_image_eq _ Φ.symm.injective]
  have hconvA : convexHull ℝ (Set.range T.points) =
      A '' convexHull ℝ (Set.range (stdRegularUnitSimplex n).points) := by
    have himg : A '' convexHull ℝ (Set.range (stdRegularUnitSimplex n).points) =
        convexHull ℝ (A '' Set.range (stdRegularUnitSimplex n).points) :=
      A.toAffineMap.image_convexHull _
    rw [himg]
    congr 1; ext y; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (affineEquivFromStdRegular_apply_std hn T i).trans hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, (affineEquivFromStdRegular_apply_std hn T i).symm.trans hi⟩⟩
  refine ⟨?_, ?_⟩
  · rw [← hmeas_push _ ((Set.finite_range T.points).isCompact_convexHull (𝕜 := ℝ)).measurableSet,
      hconvA, hmap_set, measureReal_def, measure_vadd, ν.addHaar_image_linearMap L,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def]
  · rw [← hmeas_push _
        (minimalEllipsoid_isMinimalEllipsoid hn T).isEllipsoid.isConvexBody.isCompact.measurableSet,
      minimalEllipsoid_eq_image_closedBall, hmap_set, measureReal_def, measure_vadd,
      ν.addHaar_image_linearMap L, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      ← measureReal_def]

/-- Existence of an equilateral `n`-simplex inscribed in `sphere c R` (`R > 0`) in any
`n`-dimensional real inner product space (`n ≥ 1`). -/
theorem exists_equilateral_simplex_inscribed_sphere (hn : finrank ℝ V = n) (c : V) {R : ℝ}
    (hR : 0 < R) :
    ∃ S : Simplex ℝ V n, S.Equilateral ∧ ∀ i : Fin (n + 1), S.points i ∈ sphere c R := by
  let Φ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] V := stdIsometryEquiv hn
  let f : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] V :=
    (AffineEquiv.homothetyUnitsMulHom (0 : EuclideanSpace ℝ (Fin n)) (Units.mk0 R hR.ne')).trans
      (Φ.toLinearEquiv.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ V c))
  have hf_pt (i : Fin (n + 1)) :
      ((stdRegularUnitSimplex n).map f.toAffineMap f.injective).points i =
        c + R • Φ ((stdRegularUnitSimplex n).points i) := by
    simp [f, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  refine ⟨(stdRegularUnitSimplex n).map f.toAffineMap f.injective, ?_, fun i ↦ ?_⟩
  · obtain ⟨a, ha⟩ := stdRegularUnitSimplex_equilateral n
    refine ⟨R * a, fun i j hij ↦ ?_⟩
    rw [dist_eq_norm, hf_pt i, hf_pt j, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub,
      norm_smul, Real.norm_of_nonneg hR.le, Φ.norm_map, ← dist_eq_norm, ha i j hij]
  · rw [mem_sphere, dist_eq_norm, hf_pt i, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hR.le, Φ.norm_map, stdRegularUnitSimplex_norm, mul_one]

/-- **Maximal volume of inscribed regular simplices in a ball.** For any additive Borel Haar
measure `μ` on an `n`-dimensional real inner product space `V` (`n ≥ 1`), any `n`-simplex `S`
contained in `closedBall c R` (`R > 0`) has `μ.real`-volume at most that of an equilateral
`n`-simplex inscribed in `sphere c R`. -/
theorem measureReal_convexHull_simplex_le_of_subset_closedBall
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (hn : finrank ℝ V = n) {c : V} {R : ℝ} (hR : 0 < R)
    {S S_reg : Simplex ℝ V n}
    (hS : Set.range S.points ⊆ closedBall c R)
    (hreg_eq : S_reg.Equilateral) (hreg_sph : ∀ i, S_reg.points i ∈ sphere c R) :
    μ.real (convexHull ℝ (Set.range S.points)) ≤
      μ.real (convexHull ℝ (Set.range S_reg.points)) := by
  let Φ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] V := stdIsometryEquiv hn
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := Measure.map Φ.symm μ
  have : ν.IsAddHaarMeasure := Φ.symm.toContinuousLinearEquiv.isAddHaarMeasure_map μ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hK₀_comp : IsCompact (convexHull ℝ (Set.range (stdRegularUnitSimplex n).points)) :=
    (Set.finite_range (stdRegularUnitSimplex n).points).isCompact_convexHull (𝕜 := ℝ)
  have hK₀_int : (interior (convexHull ℝ (Set.range (stdRegularUnitSimplex n).points))).Nonempty :=
    ⟨0, (interior_mono (stdRegularUnitSimplex_closedBall_sub_convexHull n))
      (by rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin n)) (by positivity)]
          exact mem_ball_self (by positivity : (0 : ℝ) < 1 / (n : ℝ)))⟩
  have hK₀_pos : 0 < ν.real (convexHull ℝ (Set.range (stdRegularUnitSimplex n).points)) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos
      ((isOpen_interior.measure_pos ν hK₀_int).trans_le (measure_mono interior_subset)).ne'
      hK₀_comp.measure_ne_top
  have hB₀_pos : 0 < ν.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isEllipsoid_closedBall_one.measureReal_pos ν
  obtain ⟨hS_conv, hS_ell⟩ := measureReal_simplex_and_ellipsoid_eq μ hn S
  obtain ⟨hreg_conv, hreg_ell⟩ := measureReal_simplex_and_ellipsoid_eq μ hn S_reg
  have hvol_ell : μ.real (minimalEllipsoid hn S) ≤ μ.real (minimalEllipsoid hn S_reg) := by
    rw [minimalEllipsoid_eq_closedBall_of_equilateral_sphere hn hreg_eq hreg_sph]
    exact ((isMinimalEllipsoid_iff_minimal_volume μ _ _).1
      (minimalEllipsoid_isMinimalEllipsoid hn S)).2.2 (closedBall c R)
      (isEllipsoid_closedBall c hR) hS
  rw [hS_ell, hreg_ell, mul_le_mul_iff_left₀ hB₀_pos] at hvol_ell
  rw [hS_conv, hreg_conv]
  exact mul_le_mul_of_nonneg_right hvol_ell hK₀_pos.le

/-- **Equality case in ball simplex volume extremality.** For `S` with vertices in `closedBall c R`,
equality of volume with an inscribed equilateral simplex holds iff `S` is equilateral with all
vertices on `sphere c R`. -/
theorem measureReal_convexHull_simplex_eq_iff_equilateral_sphere
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (hn : finrank ℝ V = n) {c : V} {R : ℝ} (hR : 0 < R)
    {S S_reg : Simplex ℝ V n}
    (hS : Set.range S.points ⊆ closedBall c R)
    (hreg_eq : S_reg.Equilateral) (hreg_sph : ∀ i, S_reg.points i ∈ sphere c R) :
    μ.real (convexHull ℝ (Set.range S.points)) =
      μ.real (convexHull ℝ (Set.range S_reg.points)) ↔
      S.Equilateral ∧ ∀ i, S.points i ∈ sphere c R := by
  constructor
  · intro heq
    let Φ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] V := stdIsometryEquiv hn
    let ν : Measure (EuclideanSpace ℝ (Fin n)) := Measure.map Φ.symm μ
    have : ν.IsAddHaarMeasure := Φ.symm.toContinuousLinearEquiv.isAddHaarMeasure_map μ
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have hK₀_comp : IsCompact (convexHull ℝ (Set.range (stdRegularUnitSimplex n).points)) :=
      (Set.finite_range (stdRegularUnitSimplex n).points).isCompact_convexHull (𝕜 := ℝ)
    have hK₀_int :
        (interior (convexHull ℝ (Set.range (stdRegularUnitSimplex n).points))).Nonempty :=
      ⟨0, (interior_mono (stdRegularUnitSimplex_closedBall_sub_convexHull n))
        (by rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin n)) (by positivity)]
            exact mem_ball_self (by positivity : (0 : ℝ) < 1 / (n : ℝ)))⟩
    have hK₀_pos : 0 < ν.real (convexHull ℝ (Set.range (stdRegularUnitSimplex n).points)) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos
        ((isOpen_interior.measure_pos ν hK₀_int).trans_le (measure_mono interior_subset)).ne'
        hK₀_comp.measure_ne_top
    obtain ⟨hS_conv, hS_ell⟩ := measureReal_simplex_and_ellipsoid_eq μ hn S
    obtain ⟨hreg_conv, hreg_ell⟩ := measureReal_simplex_and_ellipsoid_eq μ hn S_reg
    rw [hS_conv, hreg_conv, mul_eq_mul_right_iff] at heq
    have hdet_eq := heq.resolve_right hK₀_pos.ne'
    have hvol_ell : μ.real (minimalEllipsoid hn S) = μ.real (closedBall c R) := by
      rw [hS_ell, hdet_eq, ← hreg_ell,
        minimalEllipsoid_eq_closedBall_of_equilateral_sphere hn hreg_eq hreg_sph]
    have hmin_ball : IsMinimalEllipsoid (Set.range S.points) (closedBall c R) :=
      (isMinimalEllipsoid_iff_minimal_volume μ _ _).2
        ⟨isEllipsoid_closedBall c hR, hS, fun E' hE' hSE' ↦ by
          rw [← hvol_ell]
          exact ((isMinimalEllipsoid_iff_minimal_volume μ _ _).1
            (minimalEllipsoid_isMinimalEllipsoid hn S)).2.2 E' hE' hSE'⟩
    have hball : minimalEllipsoid hn S = closedBall c R :=
      (minimalEllipsoid_eq_of_isMinimalEllipsoid hn S hmin_ball).symm
    refine ⟨(minimalEllipsoid_eq_closedBall_iff hn S).1 ⟨c, R, hR, hball⟩, fun i ↦ ?_⟩
    have hi := points_mem_frontier_minimalEllipsoid hn S i
    rwa [hball, frontier_closedBall _ hR.ne'] at hi
  · rintro ⟨hSeq, hSsph⟩
    refine le_antisymm
      (measureReal_convexHull_simplex_le_of_subset_closedBall μ hn hR hS hreg_eq hreg_sph)
      (measureReal_convexHull_simplex_le_of_subset_closedBall μ hn hR ?_ hSeq hSsph)
    rintro _ ⟨i, rfl⟩; exact sphere_subset_closedBall (hreg_sph i)

end VolumeExtremality
end Simplex
end
end PaperLib.Affine
