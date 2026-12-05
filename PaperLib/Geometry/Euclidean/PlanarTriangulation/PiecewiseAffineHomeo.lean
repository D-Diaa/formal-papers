module

public import PaperLib.Geometry.Euclidean.PlanarTriangulation.CombinatorialIsomorphism
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.EMetricSpace.Lipschitz

import PaperLib.Analysis.Quasiconformal.PlaneDiskObstruction
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.LocallyFinite

/-!
# Piecewise-Affine Homeomorphism Between Planar and Hyperbolic Triangulations

This module establishes the Euclidean affine and measure-theoretic foundations for planar
triangulations together with the canonical piecewise-affine homeomorphism induced by a
combinatorial isomorphism `PlanarToHyperbolicIso T H` from `ℝ²` onto the Beltrami–Klein open
unit disk `Metric.ball 0 1`.

## Main declarations

* `PaperLib.EuclideanGeometry.basisPairEquiv`, `PaperLib.EuclideanGeometry.basisPairEquiv_apply`,
  `PaperLib.EuclideanGeometry.basisPairEquiv_symm_apply_zero`,
  `PaperLib.EuclideanGeometry.basisPairEquiv_symm_apply_one`,
  `PaperLib.EuclideanGeometry.det_basisPairEquiv`: continuous linear equivalence on `ℝ²` associated
  with a non-collinear pair of vectors.
* `PaperLib.EuclideanGeometry.mem_interior_convexHull_triple_iff`,
  `PaperLib.EuclideanGeometry.interior_convexHull_eq_empty_of_card_le_two`,
  `PaperLib.EuclideanGeometry.volume_convexHull_diff_interior_eq_zero`: strict positive barycentric
  characterization of triangle interiors, emptiness of low-dimensional interiors, and Lebesgue
  nullity of triangle boundaries in `ℝ²`.
* `PaperLib.EuclideanGeometry.PlanarTriangulation.countable_faces`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.faceVertex`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.faceVertex_injective`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.face_eq_triple_faceVertex`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.faceVertex_det_ne_zero`: countability of faces
  and canonical vertex enumeration on planar triangulations.
* `PaperLib.EuclideanGeometry.PlanarToHyperbolicIso.mapFace`, `mapFace_mem`, `mem_mapFace_iff`,
  `mapFace_injOn`, `exists_face_mapFace_eq`, `mapFace_eq_triple`, `mapFace_det_ne_zero`:
  face correspondence under `PlanarToHyperbolicIso T H`.
* `PaperLib.EuclideanGeometry.PlanarToHyperbolicIso.faceLinear`, `faceLinear_def`,
  `faceLinear_apply_sub_one`, `faceLinear_apply_sub_two`: per-face affine linear part.
* `PaperLib.EuclideanGeometry.PlanarToHyperbolicIso.piecewiseAffineMap`, `piecewiseAffineMap_def`,
  `piecewiseAffineMap_apply`, `piecewiseAffineMap_vertex`, `continuous_piecewiseAffineMap`,
  `piecewiseAffineMap_eq_faceLinear`, `bijOn_piecewiseAffineMap`,
  `piecewiseAffineMap_inv_eqOn_face`, `locallyLipschitzOn_piecewiseAffineMap`,
  `locallyLipschitzOn_piecewiseAffineMap_inv`: global piecewise-affine bijection `ℝ² → ball 0 1`
  whose forward and inverse maps are locally Lipschitz.
-/

public section

open scoped Real InnerProductSpace EuclideanGeometry Topology

namespace PaperLib.EuclideanGeometry

open _root_.HyperbolicGeometry (HyperbolicTriangulation)

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private abbrev mkE2 (x y : ℝ) : E₂ := WithLp.toLp 2 ![x, y]

private lemma e2_ext {x y : E₂} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

/-! ### Section 1: Two-Dimensional Basis Equivalences, Barycentric Geometry, and Null Measure -/

/-- Continuous linear equivalence on `ℝ²` sending the standard basis vectors `(1, 0)` and
`(0, 1)` to two non-collinear vectors `u` and `v` (`⟪rot90 u, v⟫_ℝ ≠ 0`). -/
noncomputable def basisPairEquiv (u v : EuclideanSpace ℝ (Fin 2))
    (hD : inner ℝ (rot90 u) v ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let D := inner ℝ (rot90 u) v
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun α ↦ α 0 • u + α 1 • v
      map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul]; module
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module
      invFun := fun x ↦ mkE2 (-inner ℝ (rot90 v) x / D) (inner ℝ (rot90 u) x / D)
      left_inv := fun α ↦ e2_ext
        (by change -inner ℝ (rot90 v) (α 0 • u + α 1 • v) / D = α 0
            rw [inner_add_right, inner_smul_right, inner_smul_right, inner_rot90_self,
              inner_rot90_comm v u]; dsimp only [D]; field_simp [hD]; ring)
        (by change inner ℝ (rot90 u) (α 0 • u + α 1 • v) / D = α 1
            rw [inner_add_right, inner_smul_right, inner_smul_right, inner_rot90_self]
            dsimp only [D]; field_simp [hD]; ring)
      right_inv := fun x ↦ by
        apply e2_ext <;>
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
          simp only [inner_rot90_eq_det]; ring }

/-- Forward evaluation of `PaperLib.EuclideanGeometry.basisPairEquiv` on coordinates `α : ℝ²`. -/
@[simp] theorem basisPairEquiv_apply (u v : EuclideanSpace ℝ (Fin 2))
    (hD : inner ℝ (rot90 u) v ≠ 0) (α : EuclideanSpace ℝ (Fin 2)) :
    basisPairEquiv u v hD α = α 0 • u + α 1 • v := by rfl

/-- First coordinate of `(PaperLib.EuclideanGeometry.basisPairEquiv u v hD).symm x`. -/
@[simp] theorem basisPairEquiv_symm_apply_zero (u v : EuclideanSpace ℝ (Fin 2))
    (hD : inner ℝ (rot90 u) v ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    (basisPairEquiv u v hD).symm x 0 = -inner ℝ (rot90 v) x / inner ℝ (rot90 u) v := by rfl

/-- Second coordinate of `(PaperLib.EuclideanGeometry.basisPairEquiv u v hD).symm x`. -/
@[simp] theorem basisPairEquiv_symm_apply_one (u v : EuclideanSpace ℝ (Fin 2))
    (hD : inner ℝ (rot90 u) v ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    (basisPairEquiv u v hD).symm x 1 = inner ℝ (rot90 u) x / inner ℝ (rot90 u) v := by rfl

/-- Determinant of `PaperLib.EuclideanGeometry.basisPairEquiv u v hD` equals `⟪rot90 u, v⟫_ℝ`. -/
theorem det_basisPairEquiv (u v : EuclideanSpace ℝ (Fin 2)) (hD : inner ℝ (rot90 u) v ≠ 0) :
    LinearMap.det (basisPairEquiv u v hD :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = inner ℝ (rot90 u) v := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb0 : b 0 = mkE2 1 0 := e2_ext (by simp [b]) (by simp [b])
  have hb1 : b 1 = mkE2 0 1 := e2_ext (by simp [b]) (by simp [b])
  rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, hb0, hb1]
  have he0 : basisPairEquiv u v hD (mkE2 1 0) = u := by simp [basisPairEquiv_apply]
  have he1 : basisPairEquiv u v hD (mkE2 0 1) = v := by simp [basisPairEquiv_apply]
  change (b.repr (basisPairEquiv u v hD (mkE2 1 0))) 0 *
      (b.repr (basisPairEquiv u v hD (mkE2 0 1))) 1 -
    (b.repr (basisPairEquiv u v hD (mkE2 0 1))) 0 *
      (b.repr (basisPairEquiv u v hD (mkE2 1 0))) 1 = _
  rw [he0, he1]; simp only [b, EuclideanSpace.basisFun_repr, inner_rot90_eq_det]; ring

private lemma det_ne_zero_of_affineIndependent {t : Finset E₂}
    (ht : AffineIndependent ℝ (fun v : t ↦ (v : E₂))) {p q r : E₂}
    (hp : p ∈ t) (hq : q ∈ t) (hr : r ∈ t) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    inner ℝ (rot90 (q - p)) (r - p) ≠ 0 := by
  intro hdet; rw [inner_rot90_eq_det] at hdet
  have hlin :=
    (affineIndependent_iff_linearIndependent_vsub ℝ (fun v : t ↦ (v : E₂)) ⟨p, hp⟩).mp ht
  let iq : {v : t // v ≠ ⟨p, hp⟩} := ⟨⟨q, hq⟩, fun h ↦ hpq (congrArg Subtype.val h).symm⟩
  let ir : {v : t // v ≠ ⟨p, hp⟩} := ⟨⟨r, hr⟩, fun h ↦ hpr (congrArg Subtype.val h).symm⟩
  have hiqr : iq ≠ ir := fun h ↦ hqr (congrArg (fun z ↦ (z.1 : E₂)) h)
  have hstep (k : Fin 2) (hk0 : (q - p) k ≠ 0)
      (hcomb : (r - p) k • (q - p) + (-(q - p) k) • (r - p) = 0) : False := by
    classical
    let g : {v : t // v ≠ ⟨p, hp⟩} → ℝ :=
      fun i ↦ if i = iq then (r - p) k else if i = ir then -(q - p) k else 0
    have hzero := linearIndependent_iff'.mp hlin ({iq, ir} : Finset _) g
      (by rw [Finset.sum_pair hiqr]; simpa [g, hiqr.symm, vsub_eq_sub, iq, ir] using hcomb)
    exact hk0 (neg_eq_zero.mp (by simpa [g, hiqr.symm] using hzero ir (by simp)))
  by_cases h0 : (q - p) 0 = 0
  · exact hstep 1 (fun h ↦ sub_ne_zero.mpr hpq.symm (e2_ext h0 h)) (e2_ext
      (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; linarith)
      (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring))
  · exact hstep 0 h0 (e2_ext
      (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring)
      (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; linarith))

private noncomputable def bary0 (p q r x : E₂) : ℝ :=
  inner ℝ (rot90 (r - q)) (x - q) / inner ℝ (rot90 (q - p)) (r - p)

private noncomputable def bary1 (p q r x : E₂) : ℝ :=
  inner ℝ (rot90 (p - r)) (x - r) / inner ℝ (rot90 (q - p)) (r - p)

private noncomputable def bary2 (p q r x : E₂) : ℝ :=
  inner ℝ (rot90 (q - p)) (x - p) / inner ℝ (rot90 (q - p)) (r - p)

private lemma bary_sum_eq_one {p q r : E₂}
    (hdet : inner ℝ (rot90 (q - p)) (r - p) ≠ 0) (x : E₂) :
    bary0 p q r x + bary1 p q r x + bary2 p q r x = 1 := by
  simp only [bary0, bary1, bary2]; rw [← add_div, ← add_div, div_eq_one_iff_eq hdet]
  simp only [inner_rot90_eq_det, PiLp.sub_apply]; ring

private lemma bary_comb_eq {p q r : E₂} (hdet : inner ℝ (rot90 (q - p)) (r - p) ≠ 0) (x : E₂) :
    bary0 p q r x • p + bary1 p q r x • q + bary2 p q r x • r = x := by
  apply e2_ext <;>
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, bary0, bary1, bary2]
    field_simp [hdet]; simp only [inner_rot90_eq_det, PiLp.sub_apply]; ring

private lemma bary_unique {p q r x : E₂} (hdet : inner ℝ (rot90 (q - p)) (r - p) ≠ 0)
    {a b c : ℝ} (hsum : a + b + c = 1) (hx : a • p + b • q + c • r = x) :
    a = bary0 p q r x ∧ b = bary1 p q r x ∧ c = bary2 p q r x := by
  have hb : b = bary1 p q r x := by
    have hx1 : x - r = a • (p - r) + b • (q - r) := by
      calc x - r = a • p + b • q + c • r - (a + b + c) • r := by rw [hx, hsum, one_smul]
        _ = _ := by module
    have heq : inner ℝ (rot90 (p - r)) (x - r) = b * inner ℝ (rot90 (q - p)) (r - p) := by
      rw [hx1, inner_add_right, inner_smul_right, inner_smul_right, inner_rot90_self,
        mul_zero, zero_add]
      simp only [inner_rot90_eq_det, PiLp.sub_apply]; ring
    rw [bary1, heq, mul_div_cancel_right₀ _ hdet]
  have hc : c = bary2 p q r x := by
    have hx2 : x - p = b • (q - p) + c • (r - p) := by
      calc x - p = a • p + b • q + c • r - (a + b + c) • p := by rw [hx, hsum, one_smul]
        _ = _ := by module
    rw [bary2, hx2, inner_add_right, inner_smul_right, inner_smul_right, inner_rot90_self,
      mul_zero, zero_add, mul_div_cancel_right₀ _ hdet]
  exact ⟨by linarith [bary_sum_eq_one hdet x], hb, hc⟩

private lemma mem_convexHull_triple_iff {p q r x : E₂}
    (hdet : inner ℝ (rot90 (q - p)) (r - p) ≠ 0) :
    x ∈ convexHull ℝ (({p, q, r} : Finset E₂) : Set E₂) ↔
      0 ≤ bary0 p q r x ∧ 0 ≤ bary1 p q r x ∧ 0 ≤ bary2 p q r x := by
  have hpq : p ≠ q := by rintro rfl; simp at hdet
  have hpr : p ≠ r := by rintro rfl; simp at hdet
  have hqr : q ≠ r := by rintro rfl; exact hdet (inner_rot90_self _)
  rw [Finset.mem_convexHull']
  refine ⟨fun ⟨w, hw0, hw1, hwx⟩ ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  · obtain ⟨ha, hb, hc⟩ := bary_unique hdet
      (by simpa [Finset.sum_insert, hpq, hpr, hqr, add_assoc] using hw1)
      (by simpa [Finset.sum_insert, hpq, hpr, hqr, add_assoc] using hwx)
    exact ⟨ha ▸ hw0 p (by simp), hb ▸ hw0 q (by simp), hc ▸ hw0 r (by simp)⟩
  · let w : E₂ → ℝ := fun v ↦
      if v = p then bary0 p q r x else if v = q then bary1 p q r x else bary2 p q r x
    refine ⟨w, fun y hy ↦ ?_, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp [w, hpq.symm, hpr.symm, hqr.symm, h0, h1, h2]
    · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        hpq, hpr, hqr, or_self, not_false_eq_true, w, ↓reduceIte, hpq.symm, hpr.symm, hqr.symm]
      linarith [bary_sum_eq_one hdet x]
    · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        hpq, hpr, hqr, or_self, not_false_eq_true, w, ↓reduceIte, hpq.symm, hpr.symm, hqr.symm]
      rw [← add_assoc]; exact bary_comb_eq hdet x

private lemma not_mem_interior_of_forall_inner_nonneg {S : Set E₂} {x ν a : E₂}
    (hν : ν ≠ 0) (hx : inner ℝ ν (x - a) = 0) (hS : ∀ y ∈ S, 0 ≤ inner ℝ ν (y - a)) :
    x ∉ interior S := by
  intro hxI; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxI
  have hn : 0 < ‖ν‖ := norm_pos_iff.mpr hν
  let y : E₂ := x + (-(ε / (2 * ‖ν‖))) • ν
  have hyB : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity : 0 < ε / (2 * ‖ν‖)),
      show ε / (2 * ‖ν‖) * ‖ν‖ = ε / 2 by field_simp [hn.ne']]; linarith
  have hy0 := hS y (interior_subset (hball hyB))
  rw [show y - a = (x - a) + (-(ε / (2 * ‖ν‖))) • ν by simp [y]; abel,
    inner_add_right, hx, zero_add, inner_smul_right, real_inner_self_eq_norm_sq] at hy0
  nlinarith [show 0 < ε / (2 * ‖ν‖) * ‖ν‖ ^ 2 by positivity]

private lemma not_mem_interior_of_bary_zero {S : Set E₂} {u v x : E₂} {D : ℝ} (huv : u ≠ v)
    (hD : D ≠ 0) (hx : inner ℝ (rot90 (v - u)) (x - u) / D = 0)
    (hS : ∀ y ∈ S, 0 ≤ inner ℝ (rot90 (v - u)) (y - u) / D) : x ∉ interior S := by
  let sgn : ℝ := if 0 < D then 1 else -1
  have hsgn : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
  have hrot : rot90 (v - u) ≠ 0 :=
    fun h ↦ sub_ne_zero.mpr huv.symm (rot90.injective (by simpa using h))
  refine not_mem_interior_of_forall_inner_nonneg (smul_ne_zero hsgn hrot)
    (by rw [real_inner_smul_left, (div_eq_zero_iff.mp hx).resolve_right hD, mul_zero])
    fun y hy ↦ by
      rw [real_inner_smul_left]; have h0 := hS y hy
      dsimp [sgn]; split_ifs with hDp
      · rw [one_mul]; exact (div_nonneg_iff.mp h0).elim (·.1) (fun h ↦ absurd hDp (not_lt.mpr h.2))
      · have hDn : D < 0 := lt_of_le_of_ne (not_lt.mp hDp) hD
        nlinarith [(div_nonneg_iff.mp h0).elim (fun h ↦ absurd h.2 (not_le.mpr hDn)) (·.1)]

private lemma mem_interior_convexHull_triple_bary_iff {p q r x : E₂}
    (hdet : inner ℝ (rot90 (q - p)) (r - p) ≠ 0) :
    x ∈ interior (convexHull ℝ (({p, q, r} : Finset E₂) : Set E₂)) ↔
      0 < bary0 p q r x ∧ 0 < bary1 p q r x ∧ 0 < bary2 p q r x := by
  have hcont (a b : E₂) : Continuous fun y : E₂ ↦
      inner ℝ (rot90 a) (y - b) / inner ℝ (rot90 (q - p)) (r - p) := by fun_prop
  let U : Set E₂ := {y | 0 < bary0 p q r y ∧ 0 < bary1 p q r y ∧ 0 < bary2 p q r y}
  have hS_open : IsOpen U := (isOpen_lt continuous_const (hcont (r - q) q)).inter
    ((isOpen_lt continuous_const (hcont (p - r) r)).inter
      (isOpen_lt continuous_const (hcont (q - p) p)))
  refine ⟨fun hx ↦ ?_, fun hx ↦ interior_maximal
    (show U ⊆ _ from fun _ hy ↦ (mem_convexHull_triple_iff hdet).mpr
      ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩) hS_open hx⟩
  have h0x := (mem_convexHull_triple_iff hdet).mp (interior_subset hx)
  have hpq : p ≠ q := by rintro rfl; simp at hdet
  have hpr : p ≠ r := by rintro rfl; simp at hdet
  have hqr : q ≠ r := by rintro rfl; exact hdet (inner_rot90_self _)
  exact ⟨lt_of_le_of_ne h0x.1 fun h ↦ not_mem_interior_of_bary_zero hqr hdet h.symm
      (fun y hy ↦ ((mem_convexHull_triple_iff hdet).mp hy).1) hx,
    lt_of_le_of_ne h0x.2.1 fun h ↦ not_mem_interior_of_bary_zero hpr.symm hdet h.symm
      (fun y hy ↦ ((mem_convexHull_triple_iff hdet).mp hy).2.1) hx,
    lt_of_le_of_ne h0x.2.2 fun h ↦ not_mem_interior_of_bary_zero hpq hdet h.symm
      (fun y hy ↦ ((mem_convexHull_triple_iff hdet).mp hy).2.2) hx⟩

/-- A point `x : ℝ²` lies in the interior of the nondegenerate triangle `convexHull ℝ {p, q, r}`
if and only if it is a strictly positive affine combination of `p`, `q`, and `r`. -/
theorem mem_interior_convexHull_triple_iff {p q r x : EuclideanSpace ℝ (Fin 2)}
    (hdet : inner ℝ (rot90 (q - p)) (r - p) ≠ 0) :
    x ∈ interior (convexHull ℝ
        (({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))) ↔
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ a • p + b • q + c • r = x := by
  rw [mem_interior_convexHull_triple_bary_iff hdet]
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨bary0 p q r x, bary1 p q r x, bary2 p q r x, h0, h1, h2,
      bary_sum_eq_one hdet x, bary_comb_eq hdet x⟩,
    fun ⟨a, b, c, ha, hb, hc, hsum, hcomb⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := bary_unique hdet hsum hcomb
  exact ⟨ha, hb, hc⟩

/-- The interior in `ℝ²` of the convex hull of at most two points is empty. -/
theorem interior_convexHull_eq_empty_of_card_le_two
    {s : Finset (EuclideanSpace ℝ (Fin 2))} (hs : s.card ≤ 2) :
    interior (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2)))) = ∅ := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩; · simp
  obtain ⟨ν, hν0, hνs⟩ : ∃ ν : E₂, ν ≠ 0 ∧ ∀ v ∈ s, inner ℝ ν (v - a) = 0 := by
    by_cases hex : ∃ b ∈ s, b ≠ a
    · obtain ⟨b, hb, hba⟩ := hex
      have hs_eq : s = {a, b} := (Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, ha, hb])
        (by rw [Finset.card_pair hba.symm]; exact hs)).symm
      refine ⟨rot90 (b - a), fun h ↦ sub_ne_zero.mpr hba (rot90.injective (by simpa using h)),
        fun v hv ↦ ?_⟩
      rw [hs_eq] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> [simp; rw [inner_rot90_self]]
    · push Not at hex
      exact ⟨mkE2 1 0, fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
          (by simpa using congrArg (fun z : E₂ ↦ z (0 : Fin 2)) h),
        fun v hv ↦ by rw [hex v hv, sub_self, inner_zero_right]⟩
  have hsub : convexHull ℝ (s : Set E₂) ⊆ {x : E₂ | inner ℝ ν (x - a) = 0} := fun x hx ↦ by
    obtain ⟨w, _, hw1, rfl⟩ := (Finset.mem_convexHull').mp hx
    have hsum : (∑ v ∈ s, w v • v) - a = ∑ v ∈ s, w v • (v - a) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
    simp only [Set.mem_ofPred_eq, hsum, inner_sum, inner_smul_right]
    exact Finset.sum_eq_zero fun v hv ↦ by rw [hνs v hv, mul_zero]
  rw [Set.eq_empty_iff_forall_notMem]
  exact fun x hx ↦ not_mem_interior_of_forall_inner_nonneg hν0 (hsub (interior_subset hx))
    (fun y hy ↦ (hsub hy).ge) hx

private lemma volume_inner_sub_eq_zero {ν a : E₂} (hν : ν ≠ 0) :
    MeasureTheory.volume {x : E₂ | inner ℝ ν (x - a) = 0} = 0 := by
  let S : AffineSubspace ℝ E₂ := AffineSubspace.mk' a (Submodule.span ℝ {ν})ᗮ
  have hSeq : {x : E₂ | inner ℝ ν (x - a) = 0} = (S : Set E₂) := by
    ext x; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk',
      vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_right, S]
  have hne : S ≠ ⊤ := fun htop ↦ by
    have hmem : a + ν ∈ (S : Set E₂) := htop ▸ Set.mem_univ _
    rw [← hSeq] at hmem
    simp only [Set.mem_ofPred_eq, add_sub_cancel_left, real_inner_self_eq_norm_sq] at hmem
    exact hν (norm_eq_zero.mp (sq_eq_zero_iff.mp hmem))
  rw [hSeq]; exact MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume S hne

/-- The boundary `convexHull ℝ t \ interior (convexHull ℝ t)` of any nondegenerate triangle `t`
in `ℝ²` has Lebesgue measure zero. -/
theorem volume_convexHull_diff_interior_eq_zero {t : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : t.card = 3)
    (ht : AffineIndependent ℝ (fun v : t ↦ (v : EuclideanSpace ℝ (Fin 2)))) :
    MeasureTheory.volume
      (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) \
        interior (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))))) = 0 := by
  obtain ⟨p, q, r, hpq, hpr, hqr, ht_eq⟩ := Finset.card_eq_three.mp hcard
  have hdet := det_ne_zero_of_affineIndependent ht (ht_eq ▸ by simp) (ht_eq ▸ by simp)
    (ht_eq ▸ by simp) hpq hpr hqr
  have hsub : convexHull ℝ (t : Set E₂) \ interior (convexHull ℝ (t : Set E₂)) ⊆
      {x : E₂ | inner ℝ (rot90 (r - q)) (x - q) = 0} ∪
      ({x : E₂ | inner ℝ (rot90 (p - r)) (x - r) = 0} ∪
       {x : E₂ | inner ℝ (rot90 (q - p)) (x - p) = 0}) := fun x ⟨hxC, hxI⟩ ↦ by
    rw [ht_eq, mem_convexHull_triple_iff hdet] at hxC
    rw [ht_eq, mem_interior_convexHull_triple_bary_iff hdet] at hxI
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
    exact hxI ⟨lt_of_le_of_ne hxC.1 (div_ne_zero hnot.1 hdet).symm,
      lt_of_le_of_ne hxC.2.1 (div_ne_zero hnot.2.1 hdet).symm,
      lt_of_le_of_ne hxC.2.2 (div_ne_zero hnot.2.2 hdet).symm⟩
  exact MeasureTheory.measure_mono_null hsub
    (MeasureTheory.measure_union_null (volume_inner_sub_eq_zero
        (fun h ↦ sub_ne_zero.mpr hqr.symm (rot90.injective (by simpa using h))))
      (MeasureTheory.measure_union_null (volume_inner_sub_eq_zero
          (fun h ↦ sub_ne_zero.mpr hpr (rot90.injective (by simpa using h))))
        (volume_inner_sub_eq_zero
          (fun h ↦ sub_ne_zero.mpr hpq.symm (rot90.injective (by simpa using h))))))

/-! ### Section 2: Face Enumeration and Piecewise-Affine Homeomorphism -/

private lemma affineMap_apply_sum_eq {α F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : E₂ →ᵃ[ℝ] F) (s : Finset α) (w : α → ℝ) (g : α → E₂) (hw1 : ∑ i ∈ s, w i = 1) :
    A (∑ i ∈ s, w i • g i) = ∑ i ∈ s, w i • A (g i) := by
  have heq (x : E₂) : A x = A.linear x + A 0 := by simpa [vadd_eq_add] using A.map_vadd (0 : E₂) x
  rw [heq (∑ i ∈ s, w i • g i), map_sum]; simp_rw [map_smul]
  have hsum : ∑ i ∈ s, w i • A (g i) = ∑ i ∈ s, (w i • A.linear (g i) + w i • A 0) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [heq (g i), smul_add]
  rw [hsum, Finset.sum_add_distrib, ← Finset.sum_smul, hw1, one_smul]

private lemma affineMap_apply_three {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : E₂ →ᵃ[ℝ] F) (a b c : ℝ) (p₀ p₁ p₂ : E₂) (hsum : a + b + c = 1) :
    A (a • p₀ + b • p₁ + c • p₂) = a • A p₀ + b • A p₁ + c • A p₂ := by
  have h := affineMap_apply_sum_eq A Finset.univ ![a, b, c] ![p₀, p₁, p₂]
    (by simpa [Fin.sum_univ_three, add_assoc] using hsum)
  simpa [Fin.sum_univ_three, add_assoc] using h

private lemma face_triple_vertices (T : PlanarTriangulation) {t : Finset E₂} (ht : t ∈ T.faces) :
    ∃ p₀ p₁ p₂ : T.vertices, p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧
      t = {(p₀ : E₂), (p₁ : E₂), (p₂ : E₂)} := by
  obtain ⟨a, b, c, hab, hac, hbc, ht_eq⟩ := Finset.card_eq_three.mp (T.card_eq_three t ht)
  exact ⟨⟨a, (T.mem_vertices_iff a).mpr ⟨t, ht, ht_eq ▸ by simp⟩⟩,
    ⟨b, (T.mem_vertices_iff b).mpr ⟨t, ht, ht_eq ▸ by simp⟩⟩,
    ⟨c, (T.mem_vertices_iff c).mpr ⟨t, ht, ht_eq ▸ by simp⟩⟩,
    fun h ↦ hab (congrArg Subtype.val h), fun h ↦ hac (congrArg Subtype.val h),
    fun h ↦ hbc (congrArg Subtype.val h), ht_eq⟩

namespace PlanarTriangulation

/-- A locally finite planar triangulation has countably many triangular faces. -/
theorem countable_faces (T : PlanarTriangulation) :
    Countable {t : Finset (EuclideanSpace ℝ (Fin 2)) // t ∈ T.faces} := by
  have hsub : T.faces ⊆ ⋃ n : ℕ,
      {t ∈ T.faces | (convexHull ℝ (t : Set E₂) ∩ Metric.closedBall (0 : E₂) n).Nonempty} := by
    intro t ht
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [T.card_eq_three t ht]; omega)
    refine Set.mem_iUnion.mpr ⟨⌈‖v‖⌉₊, ht, v, subset_convexHull ℝ _ hv, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]; exact Nat.le_ceil _
  exact ((Set.countable_iUnion fun (n : ℕ) ↦
    (T.locallyFinite (Metric.closedBall (0 : E₂) n) Metric.isBounded_closedBall).countable).mono
      hsub).to_subtype

/-- Canonical enumeration `Fin 3 → T.vertices` of the three distinct vertices of a triangular
face `t ∈ T.faces`. -/
noncomputable def faceVertex (T : PlanarTriangulation)
    (t : {t : Finset (EuclideanSpace ℝ (Fin 2)) // t ∈ T.faces}) (i : Fin 3) : T.vertices :=
  match i with
  | ⟨0, _⟩ => (face_triple_vertices T t.2).choose
  | ⟨1, _⟩ => (face_triple_vertices T t.2).choose_spec.choose
  | ⟨2, _⟩ => (face_triple_vertices T t.2).choose_spec.choose_spec.choose

/-- `T.faceVertex t` enumerates three pairwise distinct vertices. -/
theorem faceVertex_injective (T : PlanarTriangulation)
    (t : {t : Finset (EuclideanSpace ℝ (Fin 2)) // t ∈ T.faces}) :
    Function.Injective (T.faceVertex t) := by
  have ⟨h01, h02, h12, _⟩ := (face_triple_vertices T t.2).choose_spec.choose_spec.choose_spec
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [faceVertex] at hij
  · rfl
  · exact absurd hij h01
  · exact absurd hij h02
  · exact absurd hij.symm h01
  · rfl
  · exact absurd hij h12
  · exact absurd hij.symm h02
  · exact absurd hij.symm h12
  · rfl

/-- Every face `t ∈ T.faces` equals `{T.faceVertex t 0, T.faceVertex t 1, T.faceVertex t 2}`. -/
theorem face_eq_triple_faceVertex (T : PlanarTriangulation)
    (t : {t : Finset (EuclideanSpace ℝ (Fin 2)) // t ∈ T.faces}) :
    t.1 = {(T.faceVertex t 0 : EuclideanSpace ℝ (Fin 2)),
      (T.faceVertex t 1 : EuclideanSpace ℝ (Fin 2)),
      (T.faceVertex t 2 : EuclideanSpace ℝ (Fin 2))} :=
  (face_triple_vertices T t.2).choose_spec.choose_spec.choose_spec.2.2.2

/-- Non-vanishing planar determinant for the oriented edges from `T.faceVertex t 0`. -/
theorem faceVertex_det_ne_zero (T : PlanarTriangulation)
    (t : {t : Finset (EuclideanSpace ℝ (Fin 2)) // t ∈ T.faces}) :
    inner ℝ (rot90 ((T.faceVertex t 1 : EuclideanSpace ℝ (Fin 2)) - T.faceVertex t 0))
      ((T.faceVertex t 2 : EuclideanSpace ℝ (Fin 2)) - T.faceVertex t 0) ≠ 0 :=
  have hinj := T.faceVertex_injective t
  have ht_eq := T.face_eq_triple_faceVertex t
  det_ne_zero_of_affineIndependent (T.affineIndependent t.1 t.2)
    (ht_eq ▸ by simp) (ht_eq ▸ by simp) (ht_eq ▸ by simp)
    (fun h ↦ hinj.ne (by decide : (0 : Fin 3) ≠ 1) (Subtype.ext h))
    (fun h ↦ hinj.ne (by decide : (0 : Fin 3) ≠ 2) (Subtype.ext h))
    (fun h ↦ hinj.ne (by decide : (1 : Fin 3) ≠ 2) (Subtype.ext h))

end PlanarTriangulation

namespace PlanarToHyperbolicIso

/-- Image of a planar vertex finset `t` under a combinatorial isomorphism
`iso : PlanarToHyperbolicIso T H`. -/
noncomputable def mapFace {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H) (t : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact ((t.subtype (· ∈ T.vertices)).image iso.toEquiv).image (fun q : H.vertices ↦ (q : E₂))

/-- `iso.mapFace` sends every planar face of `T` to a hyperbolic face of `H`. -/
theorem mapFace_mem {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H) {t : Finset (EuclideanSpace ℝ (Fin 2))} (ht : t ∈ T.faces) :
    iso.mapFace t ∈ H.faces := by
  classical
  let s := t.subtype (· ∈ T.vertices)
  have hsub : s.image (fun v : T.vertices ↦ (v : E₂)) = t := by
    ext v; simp only [s, Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨(·.2), fun hv ↦ ⟨(T.mem_vertices_iff v).mpr ⟨t, ht, hv⟩, hv⟩⟩
  exact (iso.map_face s).mp (hsub ▸ ht)

/-- Membership of a hyperbolic vertex `q : H.vertices` in `iso.mapFace t`. -/
theorem mem_mapFace_iff {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H) (t : Finset (EuclideanSpace ℝ (Fin 2))) (q : H.vertices) :
    (q : EuclideanSpace ℝ (Fin 2)) ∈ iso.mapFace t ↔
      ((iso.toEquiv.symm q : T.vertices) : EuclideanSpace ℝ (Fin 2)) ∈ t := by
  classical
  simp only [mapFace, Finset.mem_image, Finset.mem_subtype]
  exact ⟨fun ⟨_, ⟨_, ha, hq⟩, hqv⟩ ↦ by
      rwa [← (iso.toEquiv.eq_symm_apply).mpr (hq.trans (Subtype.ext hqv))],
    fun h ↦ ⟨q, ⟨iso.toEquiv.symm q, h, iso.toEquiv.apply_symm_apply q⟩, rfl⟩⟩

/-- `iso.mapFace` is injective on `T.faces`. -/
theorem mapFace_injOn {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H) : Set.InjOn iso.mapFace T.faces :=
  fun t₁ ht₁ t₂ ht₂ heq ↦ by
    ext v; constructor <;> intro hv
    · have hm : (iso.toEquiv ⟨v, (T.mem_vertices_iff v).mpr ⟨t₁, ht₁, hv⟩⟩ : E₂) ∈
          iso.mapFace t₂ := by
        rw [← heq, mem_mapFace_iff, iso.toEquiv.symm_apply_apply]; exact hv
      rwa [mem_mapFace_iff, iso.toEquiv.symm_apply_apply] at hm
    · have hm : (iso.toEquiv ⟨v, (T.mem_vertices_iff v).mpr ⟨t₂, ht₂, hv⟩⟩ : E₂) ∈
          iso.mapFace t₁ := by
        rw [heq, mem_mapFace_iff, iso.toEquiv.symm_apply_apply]; exact hv
      rwa [mem_mapFace_iff, iso.toEquiv.symm_apply_apply] at hm

/-- Every hyperbolic face `t' ∈ H.faces` is the image under `iso.mapFace` of a planar face
`t ∈ T.faces`. -/
theorem exists_face_mapFace_eq {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H) {t' : Finset (EuclideanSpace ℝ (Fin 2))}
    (ht' : t' ∈ H.faces) :
    ∃ t ∈ T.faces, iso.mapFace t = t' := by
  classical
  let s' := t'.subtype (· ∈ H.vertices)
  let s := s'.image iso.toEquiv.symm
  let t := s.image (fun p : T.vertices ↦ (p : E₂))
  have hs'_img : s'.image (fun q : H.vertices ↦ (q : E₂)) = t' := by
    ext v; simp only [s', Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨(·.2), fun hv ↦ ⟨(H.mem_vertices_iff v).mpr ⟨t', ht', hv⟩, hv⟩⟩
  have hs_img : s.image iso.toEquiv = s' := by rw [Finset.image_image]; simp
  have ht_sub : t.subtype (· ∈ T.vertices) = s := by
    ext p; simp only [Finset.mem_subtype, t, Finset.mem_image]
    exact ⟨fun ⟨q, hq, hpq⟩ ↦ (Subtype.ext hpq) ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩
  refine ⟨t, (iso.map_face s).mpr (by rw [hs_img, hs'_img]; exact ht'), ?_⟩
  rw [mapFace, ht_sub, hs_img, hs'_img]

/-- Image of a planar face `t` under `iso.mapFace` as a vertex triple in `H`. -/
theorem mapFace_eq_triple {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H)
    (t : {t : Finset (EuclideanSpace ℝ (Fin 2)) // t ∈ T.faces}) :
    iso.mapFace t.1 = {(iso.toEquiv (T.faceVertex t 0) : EuclideanSpace ℝ (Fin 2)),
      (iso.toEquiv (T.faceVertex t 1) : EuclideanSpace ℝ (Fin 2)),
      (iso.toEquiv (T.faceVertex t 2) : EuclideanSpace ℝ (Fin 2))} := by
  classical
  have ht_eq := T.face_eq_triple_faceVertex t
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have hmem := (iso.mem_mapFace_iff t.1
      ⟨v, (H.mem_vertices_iff v).mpr ⟨_, iso.mapFace_mem t.2, hv⟩⟩).mp hv
    have hmem' : ((iso.toEquiv.symm ⟨v, (H.mem_vertices_iff v).mpr
        ⟨_, iso.mapFace_mem t.2, hv⟩⟩ : T.vertices) : E₂) ∈
        ({(T.faceVertex t 0 : E₂), (T.faceVertex t 1 : E₂),
          (T.faceVertex t 2 : E₂)} : Finset E₂) := by
      simpa [ht_eq] using hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem'
    rcases hmem' with h | h | h
    · left; exact congrArg (fun z : H.vertices ↦ (z : E₂))
        ((iso.toEquiv.symm_apply_eq).mp (Subtype.ext h))
    · right; left; exact congrArg (fun z : H.vertices ↦ (z : E₂))
        ((iso.toEquiv.symm_apply_eq).mp (Subtype.ext h))
    · right; right; exact congrArg (fun z : H.vertices ↦ (z : E₂))
        ((iso.toEquiv.symm_apply_eq).mp (Subtype.ext h))
  · rcases hv with rfl | rfl | rfl <;>
    · rw [mem_mapFace_iff, iso.toEquiv.symm_apply_apply, ht_eq]; simp

/-- Non-vanishing planar determinant for the Klein-disk image edges of a planar face `t`. -/
theorem mapFace_det_ne_zero {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H)
    (t : {t : Finset (EuclideanSpace ℝ (Fin 2)) // t ∈ T.faces}) :
    inner ℝ (rot90 ((iso.toEquiv (T.faceVertex t 1) : EuclideanSpace ℝ (Fin 2)) -
        iso.toEquiv (T.faceVertex t 0)))
      ((iso.toEquiv (T.faceVertex t 2) : EuclideanSpace ℝ (Fin 2)) -
        iso.toEquiv (T.faceVertex t 0)) ≠ 0 :=
  have hinj := T.faceVertex_injective t
  have ht'_eq := iso.mapFace_eq_triple t
  det_ne_zero_of_affineIndependent (H.affineIndependent _ (iso.mapFace_mem t.2))
    (ht'_eq ▸ by simp) (ht'_eq ▸ by simp) (ht'_eq ▸ by simp)
    (fun h ↦ hinj.ne (by decide : (0 : Fin 3) ≠ 1) (iso.toEquiv.injective (Subtype.ext h)))
    (fun h ↦ hinj.ne (by decide : (0 : Fin 3) ≠ 2) (iso.toEquiv.injective (Subtype.ext h)))
    (fun h ↦ hinj.ne (by decide : (1 : Fin 3) ≠ 2) (iso.toEquiv.injective (Subtype.ext h)))

/-- Linear part `ℝ² ≃L[ℝ] ℝ²` of the affine map induced by `iso` on the planar face `t`. -/
noncomputable def faceLinear {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H)
    (t : {t : Finset (EuclideanSpace ℝ (Fin 2)) // t ∈ T.faces}) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (basisPairEquiv ((T.faceVertex t 1 : E₂) - T.faceVertex t 0)
      ((T.faceVertex t 2 : E₂) - T.faceVertex t 0) (T.faceVertex_det_ne_zero t)).symm.trans
    (basisPairEquiv ((iso.toEquiv (T.faceVertex t 1) : E₂) - iso.toEquiv (T.faceVertex t 0))
      ((iso.toEquiv (T.faceVertex t 2) : E₂) - iso.toEquiv (T.faceVertex t 0))
      (iso.mapFace_det_ne_zero t))

/-- Definitional decomposition of `iso.faceLinear t` into basis-pair equivalences. -/
theorem faceLinear_def {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H)
    (t : {t : Finset (EuclideanSpace ℝ (Fin 2)) // t ∈ T.faces}) :
    iso.faceLinear t =
      (basisPairEquiv ((T.faceVertex t 1 : EuclideanSpace ℝ (Fin 2)) - T.faceVertex t 0)
        ((T.faceVertex t 2 : EuclideanSpace ℝ (Fin 2)) - T.faceVertex t 0)
        (T.faceVertex_det_ne_zero t)).symm.trans
      (basisPairEquiv ((iso.toEquiv (T.faceVertex t 1) : EuclideanSpace ℝ (Fin 2)) -
          iso.toEquiv (T.faceVertex t 0))
        ((iso.toEquiv (T.faceVertex t 2) : EuclideanSpace ℝ (Fin 2)) -
          iso.toEquiv (T.faceVertex t 0))
        (iso.mapFace_det_ne_zero t)) := by rfl

/-- Action of `iso.faceLinear t` on the first edge `T.faceVertex t 1 - T.faceVertex t 0`. -/
@[simp] theorem faceLinear_apply_sub_one {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H)
    (t : {t : Finset (EuclideanSpace ℝ (Fin 2)) // t ∈ T.faces}) :
    iso.faceLinear t ((T.faceVertex t 1 : EuclideanSpace ℝ (Fin 2)) - T.faceVertex t 0) =
      (iso.toEquiv (T.faceVertex t 1) : EuclideanSpace ℝ (Fin 2)) -
        iso.toEquiv (T.faceVertex t 0) :=
  (congrArg (basisPairEquiv _ _ (iso.mapFace_det_ne_zero t))
    ((basisPairEquiv ((T.faceVertex t 1 : E₂) - T.faceVertex t 0)
      ((T.faceVertex t 2 : E₂) - T.faceVertex t 0)
      (T.faceVertex_det_ne_zero t)).symm_apply_eq.mpr (by simp [basisPairEquiv_apply] :
        basisPairEquiv _ _ _ (mkE2 1 0) = _).symm)).trans (by simp [basisPairEquiv_apply])

/-- Action of `iso.faceLinear t` on the second edge `T.faceVertex t 2 - T.faceVertex t 0`. -/
@[simp] theorem faceLinear_apply_sub_two {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H)
    (t : {t : Finset (EuclideanSpace ℝ (Fin 2)) // t ∈ T.faces}) :
    iso.faceLinear t ((T.faceVertex t 2 : EuclideanSpace ℝ (Fin 2)) - T.faceVertex t 0) =
      (iso.toEquiv (T.faceVertex t 2) : EuclideanSpace ℝ (Fin 2)) -
        iso.toEquiv (T.faceVertex t 0) :=
  (congrArg (basisPairEquiv _ _ (iso.mapFace_det_ne_zero t))
    ((basisPairEquiv ((T.faceVertex t 1 : E₂) - T.faceVertex t 0)
      ((T.faceVertex t 2 : E₂) - T.faceVertex t 0)
      (T.faceVertex_det_ne_zero t)).symm_apply_eq.mpr (by simp [basisPairEquiv_apply] :
        basisPairEquiv _ _ _ (mkE2 0 1) = _).symm)).trans (by simp [basisPairEquiv_apply])

private noncomputable def faceAffineMap {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H) (t : {t : Finset E₂ // t ∈ T.faces}) : E₂ →ᵃ[ℝ] E₂ :=
  let L := iso.faceLinear t
  { toFun := fun x ↦ (iso.toEquiv (T.faceVertex t 0) : E₂) + L (x - T.faceVertex t 0)
    linear := (L : E₂ →ₗ[ℝ] E₂)
    map_vadd' := fun x v ↦ by
      simp only [vadd_eq_add]
      rw [show v + x - (T.faceVertex t 0 : E₂) = v + (x - T.faceVertex t 0) by abel, map_add]
      change (iso.toEquiv (T.faceVertex t 0) : E₂) + (L v + L (x - T.faceVertex t 0)) =
        L v + ((iso.toEquiv (T.faceVertex t 0) : E₂) + L (x - T.faceVertex t 0)); abel }

private lemma faceAffineMap_image_convexHull {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H) (t : {t : Finset E₂ // t ∈ T.faces}) :
    faceAffineMap iso t '' convexHull ℝ (t.1 : Set E₂) =
      convexHull ℝ (iso.mapFace t.1 : Set E₂) := by
  let A := faceAffineMap iso t
  have hA0 : A (T.faceVertex t 0 : E₂) = iso.toEquiv (T.faceVertex t 0) := by
    simp [A, faceAffineMap]
  have hA1 : A (T.faceVertex t 1 : E₂) = iso.toEquiv (T.faceVertex t 1) := by
    change (iso.toEquiv (T.faceVertex t 0) : E₂) +
      iso.faceLinear t ((T.faceVertex t 1 : E₂) - T.faceVertex t 0) = _
    rw [faceLinear_apply_sub_one]; abel
  have hA2 : A (T.faceVertex t 2 : E₂) = iso.toEquiv (T.faceVertex t 2) := by
    change (iso.toEquiv (T.faceVertex t 0) : E₂) +
      iso.faceLinear t ((T.faceVertex t 2 : E₂) - T.faceVertex t 0) = _
    rw [faceLinear_apply_sub_two]; abel
  have himg : A '' (t.1 : Set E₂) = (iso.mapFace t.1 : Set E₂) := by
    rw [iso.mapFace_eq_triple t, T.face_eq_triple_faceVertex t]; ext y; simp [A, hA0, hA1, hA2]
  exact (AffineMap.image_convexHull A (t.1 : Set E₂)).trans (by rw [himg])

/-- Continuous piecewise-affine map `ℝ² → ℝ²` interpolating the vertex bijection `iso.toEquiv`
coordinatewise across the triangles of `T`. -/
noncomputable def piecewiseAffineMap {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  mkE2 (T.piecewiseAffine (fun p ↦ (iso.toEquiv p : E₂) 0) x)
       (T.piecewiseAffine (fun p ↦ (iso.toEquiv p : E₂) 1) x)

/-- Definitional formula for `PlanarToHyperbolicIso.piecewiseAffineMap`. -/
theorem piecewiseAffineMap_def {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H) :
    iso.piecewiseAffineMap = fun x ↦
      WithLp.toLp 2 ![T.piecewiseAffine (fun p ↦ (iso.toEquiv p : EuclideanSpace ℝ (Fin 2)) 0) x,
        T.piecewiseAffine (fun p ↦ (iso.toEquiv p : EuclideanSpace ℝ (Fin 2)) 1) x] := by rfl

/-- Pointwise coordinate formula for `iso.piecewiseAffineMap x`. -/
theorem piecewiseAffineMap_apply {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H) (x : EuclideanSpace ℝ (Fin 2)) :
    iso.piecewiseAffineMap x =
      WithLp.toLp 2 ![T.piecewiseAffine (fun p ↦ (iso.toEquiv p : EuclideanSpace ℝ (Fin 2)) 0) x,
        T.piecewiseAffine (fun p ↦ (iso.toEquiv p : EuclideanSpace ℝ (Fin 2)) 1) x] := by rfl

/-- On every planar vertex `p : T.vertices`, `iso.piecewiseAffineMap p` equals `iso.toEquiv p`. -/
@[simp] theorem piecewiseAffineMap_vertex {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H) (p : T.vertices) :
    iso.piecewiseAffineMap (p : EuclideanSpace ℝ (Fin 2)) =
      (iso.toEquiv p : EuclideanSpace ℝ (Fin 2)) := by
  apply e2_ext <;>
  · simp only [piecewiseAffineMap, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact T.piecewiseAffine_vertex _ p

/-- Global continuity of `iso.piecewiseAffineMap` on `ℝ²`. -/
theorem continuous_piecewiseAffineMap {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H) : Continuous iso.piecewiseAffineMap := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hc0 := (T.continuous_piecewiseAffine (fun p ↦ (iso.toEquiv p : E₂) 0)).continuousAt (x := x)
  have hc1 := (T.continuous_piecewiseAffine (fun p ↦ (iso.toEquiv p : E₂) 1)).continuousAt (x := x)
  rw [Metric.continuousAt_iff] at hc0 hc1 ⊢; intro ε hε
  obtain ⟨δ₀, hδ₀, h0⟩ := hc0 (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁, h1⟩ := hc1 (ε / 2) (half_pos hε)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun {y} hy ↦ ?_⟩
  have d0 := abs_lt.mp (Real.dist_eq _ _ ▸ h0 (hy.trans_le (min_le_left _ _)))
  have d1 := abs_lt.mp (Real.dist_eq _ _ ▸ h1 (hy.trans_le (min_le_right _ _)))
  rw [dist_eq_norm]; refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, star_trivial, PiLp.sub_apply, piecewiseAffineMap,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_lt_sq' (by linarith [d0.1]) d0.2, sq_lt_sq' (by linarith [d1.1]) d1.2]

/-- On each closed planar triangle `convexHull ℝ t`, `iso.piecewiseAffineMap` coincides with the
affine map `x ↦ iso.toEquiv (T.faceVertex t 0) + iso.faceLinear t (x - T.faceVertex t 0)`. -/
theorem piecewiseAffineMap_eq_faceLinear {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H)
    (t : {t : Finset (EuclideanSpace ℝ (Fin 2)) // t ∈ T.faces})
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ (t.1 : Set (EuclideanSpace ℝ (Fin 2)))) :
    iso.piecewiseAffineMap x =
      (iso.toEquiv (T.faceVertex t 0) : EuclideanSpace ℝ (Fin 2)) +
        iso.faceLinear t (x - T.faceVertex t 0) := by
  let p₀ := T.faceVertex t 0; let p₁ := T.faceVertex t 1; let p₂ := T.faceVertex t 2
  have hDp := T.faceVertex_det_ne_zero t
  let b₀ := bary0 p₀ p₁ p₂ x; let b₁ := bary1 p₀ p₁ p₂ x; let b₂ := bary2 p₀ p₁ p₂ x
  have hbsum := bary_sum_eq_one hDp x; have hbcomb := bary_comb_eq hDp x
  have ht_eq := T.face_eq_triple_faceVertex t
  have hp0m : (p₀ : E₂) ∈ t.1 := ht_eq ▸ by simp [p₀]
  have hp1m : (p₁ : E₂) ∈ t.1 := ht_eq ▸ by simp [p₁]
  have hp2m : (p₂ : E₂) ∈ t.1 := ht_eq ▸ by simp [p₂]
  obtain ⟨A₀, hA₀⟩ := T.exists_affineMap_eqOn_face (fun p ↦ (iso.toEquiv p : E₂) 0) t.2
  obtain ⟨A₁, hA₁⟩ := T.exists_affineMap_eqOn_face (fun p ↦ (iso.toEquiv p : E₂) 1) t.2
  have hcoord (A : E₂ →ᵃ[ℝ] ℝ) (k : Fin 2)
      (hA : Set.EqOn (T.piecewiseAffine (fun p ↦ (iso.toEquiv p : E₂) k)) A
        (convexHull ℝ (t.1 : Set E₂))) :
      T.piecewiseAffine (fun p ↦ (iso.toEquiv p : E₂) k) x =
        b₀ * (iso.toEquiv p₀ : E₂) k + b₁ * (iso.toEquiv p₁ : E₂) k +
          b₂ * (iso.toEquiv p₂ : E₂) k := by
    rw [hA hx, ← hbcomb, affineMap_apply_three A b₀ b₁ b₂ p₀ p₁ p₂ hbsum]
    rw [← hA (subset_convexHull ℝ _ hp0m), ← hA (subset_convexHull ℝ _ hp1m),
      ← hA (subset_convexHull ℝ _ hp2m), T.piecewiseAffine_vertex, T.piecewiseAffine_vertex,
      T.piecewiseAffine_vertex, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hxsub : x - (p₀ : E₂) = b₁ • ((p₁ : E₂) - p₀) + b₂ • ((p₂ : E₂) - p₀) := by
    calc x - (p₀ : E₂) = (b₀ • (p₀ : E₂) + b₁ • (p₁ : E₂) + b₂ • (p₂ : E₂)) -
          (b₀ + b₁ + b₂) • (p₀ : E₂) := by rw [hbcomb, hbsum, one_smul]
      _ = _ := by module
  rw [hxsub, map_add, map_smul, map_smul, faceLinear_apply_sub_one, faceLinear_apply_sub_two]
  apply e2_ext
  · change T.piecewiseAffine (fun p ↦ (iso.toEquiv p : E₂) 0) x = _
    rw [hcoord A₀ 0 hA₀]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((iso.toEquiv p₀ : E₂) 0) * hbsum
  · change T.piecewiseAffine (fun p ↦ (iso.toEquiv p : E₂) 1) x = _
    rw [hcoord A₁ 1 hA₁]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((iso.toEquiv p₀ : E₂) 1) * hbsum

/-- `iso.piecewiseAffineMap` restricts to a bijection from `ℝ²` onto `Metric.ball 0 1`. -/
theorem bijOn_piecewiseAffineMap {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H) :
    Set.BijOn iso.piecewiseAffineMap Set.univ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  classical
  have himg (t : Finset E₂) (ht : t ∈ T.faces) {x : E₂} (hx : x ∈ convexHull ℝ (t : Set E₂)) :
      iso.piecewiseAffineMap x ∈ convexHull ℝ (iso.mapFace t : Set E₂) := by
    rw [← faceAffineMap_image_convexHull iso ⟨t, ht⟩]
    exact ⟨x, hx, (iso.piecewiseAffineMap_eq_faceLinear ⟨t, ht⟩ hx).symm⟩
  have hcov_T (x : E₂) : ∃ t ∈ T.faces, x ∈ convexHull ℝ (t : Set E₂) := by
    have hx : x ∈ ⋃ t ∈ T.faces, convexHull ℝ (t : Set E₂) := by rw [T.iUnion_convexHull]; trivial
    simpa only [Set.mem_iUnion, exists_prop] using hx
  refine ⟨fun x _ ↦ ?_, fun x₁ _ x₂ _ h12 ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨t, ht, hxt⟩ := hcov_T x
    exact convexHull_min (fun v hv ↦ H.vertices_mem_ball _ (iso.mapFace_mem ht) v hv)
      (convex_ball (0 : E₂) 1) (himg t ht hxt)
  · obtain ⟨t₁, ht₁, hxt₁⟩ := hcov_T x₁; obtain ⟨t₂, ht₂, hxt₂⟩ := hcov_T x₂
    let y := iso.piecewiseAffineMap x₁
    have hy_cap : y ∈ convexHull ℝ ((iso.mapFace t₁ ∩ iso.mapFace t₂ : Finset E₂) :
        Set E₂) := by
      rw [← H.inter_convexHull _ (iso.mapFace_mem ht₁) _ (iso.mapFace_mem ht₂)]
      exact ⟨himg t₁ ht₁ hxt₁, by dsimp only [y]; rw [h12]; exact himg t₂ ht₂ hxt₂⟩
    obtain ⟨w, hw0, hw1, hwy⟩ := (Finset.mem_convexHull').mp hy_cap
    let pre : E₂ → E₂ := fun v' ↦
      if hv : v' ∈ H.vertices then ((iso.toEquiv.symm ⟨v', hv⟩ : T.vertices) : E₂) else 0
    let s' := iso.mapFace t₁ ∩ iso.mapFace t₂
    let xstar := ∑ v' ∈ s', w v' • pre v'
    have hxstar_mem (t : Finset E₂) (ht : t ∈ T.faces) (hsub : s' ⊆ iso.mapFace t) :
        xstar ∈ convexHull ℝ (t : Set E₂) := by
      refine (convex_convexHull ℝ (t : Set E₂)).sum_mem hw0 hw1 fun v' hv' ↦ ?_
      have hv'H := (H.mem_vertices_iff v').mpr ⟨_, iso.mapFace_mem ht, hsub hv'⟩
      dsimp only [pre]; simp only [hv'H, ↓reduceDIte]
      exact subset_convexHull ℝ _ ((iso.mem_mapFace_iff t ⟨v', hv'H⟩).mp (hsub hv'))
    have hxstar_1 := hxstar_mem t₁ ht₁ Finset.inter_subset_left
    have hxstar_2 := hxstar_mem t₂ ht₂ Finset.inter_subset_right
    have hpa_star : iso.piecewiseAffineMap xstar = y := by
      let A := faceAffineMap iso ⟨t₁, ht₁⟩
      have hA_pa {z : E₂} (hz : z ∈ convexHull ℝ (t₁ : Set E₂)) :
          iso.piecewiseAffineMap z = A z := iso.piecewiseAffineMap_eq_faceLinear ⟨t₁, ht₁⟩ hz
      rw [hA_pa hxstar_1]; dsimp only [xstar]; rw [affineMap_apply_sum_eq A s' w pre hw1, ← hwy]
      refine Finset.sum_congr rfl fun v' hv' ↦ congrArg (w v' • ·) ?_
      have hv'1 := Finset.inter_subset_left hv'
      have hv'H := (H.mem_vertices_iff v').mpr ⟨_, iso.mapFace_mem ht₁, hv'1⟩
      have hpre_t1 : pre v' ∈ t₁ := by
        dsimp only [pre]; simp only [hv'H, ↓reduceDIte]
        exact (iso.mem_mapFace_iff t₁ ⟨v', hv'H⟩).mp hv'1
      have hpre_V := (T.mem_vertices_iff _).mpr ⟨t₁, ht₁, hpre_t1⟩
      rw [← hA_pa (subset_convexHull ℝ (t₁ : Set E₂) hpre_t1)]
      apply e2_ext <;>
      · simp only [piecewiseAffineMap, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [T.piecewiseAffine_vertex _ ⟨pre v', hpre_V⟩]
        have heq : (⟨pre v', hpre_V⟩ : T.vertices) = iso.toEquiv.symm ⟨v', hv'H⟩ :=
          Subtype.ext (by dsimp only [pre]; simp [hv'H])
        rw [heq, iso.toEquiv.apply_symm_apply]
    have huniq (t : Finset E₂) (ht : t ∈ T.faces) {a b : E₂} (ha : a ∈ convexHull ℝ (t : Set E₂))
        (hb : b ∈ convexHull ℝ (t : Set E₂))
        (hab : iso.piecewiseAffineMap a = iso.piecewiseAffineMap b) : a = b := by
      rw [iso.piecewiseAffineMap_eq_faceLinear ⟨t, ht⟩ ha,
        iso.piecewiseAffineMap_eq_faceLinear ⟨t, ht⟩ hb] at hab
      exact sub_left_inj.mp ((iso.faceLinear ⟨t, ht⟩).injective (add_left_cancel hab))
    exact (huniq t₁ ht₁ hxt₁ hxstar_1 hpa_star.symm).trans
      (huniq t₂ ht₂ hxstar_2 hxt₂ (hpa_star.trans h12))
  · have hy' : y ∈ ⋃ t' ∈ H.faces, convexHull ℝ (t' : Set E₂) := by
      rw [H.iUnion_convexHull]; exact hy
    simp only [Set.mem_iUnion, exists_prop] at hy'; obtain ⟨t', ht', hyt'⟩ := hy'
    obtain ⟨t, ht, rfl⟩ := iso.exists_face_mapFace_eq ht'
    rw [← faceAffineMap_image_convexHull iso ⟨t, ht⟩] at hyt'
    obtain ⟨x, hx, hAx⟩ := hyt'
    exact ⟨x, Set.mem_univ _, (iso.piecewiseAffineMap_eq_faceLinear ⟨t, ht⟩ hx).trans hAx⟩

/-- Inverse formula for `iso.piecewiseAffineMap` on each closed hyperbolic triangle
`convexHull ℝ (iso.mapFace t.1)`. -/
theorem piecewiseAffineMap_inv_eqOn_face {T : PlanarTriangulation} {H : HyperbolicTriangulation}
    (iso : PlanarToHyperbolicIso T H)
    (t : {t : Finset (EuclideanSpace ℝ (Fin 2)) // t ∈ T.faces})
    {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ convexHull ℝ (iso.mapFace t.1 : Set (EuclideanSpace ℝ (Fin 2)))) :
    Function.invFunOn iso.piecewiseAffineMap Set.univ y =
      (T.faceVertex t 0 : EuclideanSpace ℝ (Fin 2)) +
        (iso.faceLinear t).symm (y - iso.toEquiv (T.faceVertex t 0)) := by
  rw [← faceAffineMap_image_convexHull iso t] at hy; obtain ⟨x, hx, rfl⟩ := hy
  have hpa : iso.piecewiseAffineMap x = faceAffineMap iso t x :=
    iso.piecewiseAffineMap_eq_faceLinear t hx
  rw [← hpa, iso.bijOn_piecewiseAffineMap.invOn_invFunOn.1 (Set.mem_univ x), hpa]
  dsimp only [faceAffineMap, AffineMap.coe_mk]; simp

private lemma lipschitzOnWith_affine_shift (L : E₂ →L[ℝ] E₂) (a b : E₂) (s : Set E₂) :
    LipschitzOnWith ‖L‖₊ (fun x : E₂ ↦ b + L (x - a)) s :=
  LipschitzOnWith.of_dist_le_mul fun x₁ _ x₂ _ ↦ by
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
    exact L.le_opNorm (x₁ - x₂)

/-- `iso.piecewiseAffineMap` is locally Lipschitz on `ℝ²`. -/
theorem locallyLipschitzOn_piecewiseAffineMap {T : PlanarTriangulation}
    {H : HyperbolicTriangulation} (iso : PlanarToHyperbolicIso T H) :
    LocallyLipschitzOn Set.univ iso.piecewiseAffineMap := by
  refine locallyLipschitzOn_of_locallyFinite_closed_lipschitzOnWith isOpen_univ (fun x _ ↦ ?_)
    (fun (t : {t : Finset E₂ // t ∈ T.faces}) ↦ t.1.finite_toSet.isClosed_convexHull ℝ)
    (fun x _ ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
      ((T.locallyFinite (Metric.ball x 1) Metric.isBounded_ball).preimage
        Subtype.coe_injective.injOn).subset fun t ht ↦ ⟨t.2, ht⟩⟩)
    iso.continuous_piecewiseAffineMap.continuousOn fun t ↦ ?_
  · have hx : x ∈ ⋃ f ∈ T.faces, convexHull ℝ (f : Set E₂) := by rw [T.iUnion_convexHull]; trivial
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨f, hf, hxf⟩ := hx; exact Set.mem_iUnion.mpr ⟨⟨f, hf⟩, hxf⟩
  · let L : E₂ →L[ℝ] E₂ := iso.faceLinear t
    have hL := lipschitzOnWith_affine_shift L (T.faceVertex t 0) (iso.toEquiv (T.faceVertex t 0))
      (convexHull ℝ (t.1 : Set E₂) ∩ Set.univ)
    exact ⟨‖L‖₊, fun x₁ hx₁ x₂ hx₂ ↦ by
      rw [iso.piecewiseAffineMap_eq_faceLinear t hx₁.1,
        iso.piecewiseAffineMap_eq_faceLinear t hx₂.1]
      exact hL hx₁ hx₂⟩

/-- The inverse map of `iso.piecewiseAffineMap` is locally Lipschitz on `Metric.ball 0 1`. -/
theorem locallyLipschitzOn_piecewiseAffineMap_inv {T : PlanarTriangulation}
    {H : HyperbolicTriangulation} (iso : PlanarToHyperbolicIso T H) :
    LocallyLipschitzOn (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (Function.invFunOn iso.piecewiseAffineMap Set.univ) := by
  let gInv := Function.invFunOn iso.piecewiseAffineMap Set.univ
  let ι := {t : Finset E₂ // t ∈ T.faces}
  let s' : ι → Set E₂ := fun t ↦ convexHull ℝ (iso.mapFace t.1 : Set E₂)
  have hcov : Metric.ball (0 : E₂) 1 ⊆ ⋃ t : ι, s' t := fun y hy ↦ by
    have hy' : y ∈ ⋃ t' ∈ H.faces, convexHull ℝ (t' : Set E₂) := by
      rw [H.iUnion_convexHull]; exact hy
    simp only [Set.mem_iUnion, exists_prop] at hy'
    obtain ⟨t', ht', hyt'⟩ := hy'; obtain ⟨t, ht, rfl⟩ := iso.exists_face_mapFace_eq ht'
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hyt'⟩
  have hfin_ball : ∀ y ∈ Metric.ball (0 : E₂) 1, ∃ r > 0,
      Metric.closedBall y r ⊆ Metric.ball (0 : E₂) 1 ∧
      {t : ι | (s' t ∩ Metric.closedBall y r).Nonempty}.Finite := fun y hy ↦ by
    let r := (1 - ‖y‖) / 2
    have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    have hsub : Metric.closedBall y r ⊆ Metric.ball (0 : E₂) 1 := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz; rw [mem_ball_zero_iff]
      dsimp [r] at hz; linarith [norm_add_le (z - y) y, show ‖(z - y) + y‖ = ‖z‖ by simp]
    refine ⟨r, by dsimp [r]; linarith, hsub, (H.finite_faces_inter_closedBall hsub).preimage
      (fun t₁ _ t₂ _ heq ↦ Subtype.ext (iso.mapFace_injOn t₁.2 t₂.2 heq))
      |>.subset fun t ht ↦ ⟨iso.mapFace_mem t.2, ht⟩⟩
  have hlip : ∀ t : ι, ∃ C : NNReal, LipschitzOnWith C gInv (s' t ∩ Metric.ball (0 : E₂) 1) :=
    fun t ↦ let L : E₂ →L[ℝ] E₂ := (iso.faceLinear t).symm
      let hL := lipschitzOnWith_affine_shift L (iso.toEquiv (T.faceVertex t 0))
        (T.faceVertex t 0) (s' t ∩ Metric.ball (0 : E₂) 1)
      ⟨‖L‖₊, fun y₁ hy₁ y₂ hy₂ ↦ by
        dsimp only [gInv]
        rw [iso.piecewiseAffineMap_inv_eqOn_face t hy₁.1,
          iso.piecewiseAffineMap_inv_eqOn_face t hy₂.1]
        exact hL hy₁ hy₂⟩
  have hcont : ContinuousOn gInv (Metric.ball (0 : E₂) 1) := fun y hy ↦ by
    obtain ⟨r, hr, hsub, hfin⟩ := hfin_ball y hy
    let F := hfin.toFinset; let cov : F → Set E₂ := fun t ↦ s' t.1 ∩ Metric.closedBall y r
    have hcov_eq : Metric.closedBall y r ⊆ ⋃ t : F, cov t := fun z hz ↦ by
      obtain ⟨t, hzt⟩ := Set.mem_iUnion.mp (hcov (hsub hz))
      exact Set.mem_iUnion.mpr ⟨⟨t, hfin.mem_toFinset.mpr ⟨z, hzt, hz⟩⟩, ⟨hzt, hz⟩⟩
    have hcont_un := (locallyFinite_of_finite cov).continuousOn_iUnion
      (fun t ↦ ((iso.mapFace t.1.1).finite_toSet.isClosed_convexHull ℝ).inter
        Metric.isClosed_closedBall)
      fun t ↦ ContinuousOn.congr (f := fun z ↦
          (T.faceVertex t.1 0 : E₂) +
            (iso.faceLinear t.1).symm (z - iso.toEquiv (T.faceVertex t.1 0)))
        (continuous_const.add ((iso.faceLinear t.1).symm.continuous.comp
          (continuous_id.sub continuous_const))).continuousOn
        fun z hz ↦ iso.piecewiseAffineMap_inv_eqOn_face t.1 hz.1
    exact ((hcont_un.mono hcov_eq).continuousWithinAt
      (Metric.mem_closedBall_self hr.le)).mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds y hr))
  refine locallyLipschitzOn_of_locallyFinite_closed_lipschitzOnWith Metric.isOpen_ball hcov
    (fun t ↦ (iso.mapFace t.1).finite_toSet.isClosed_convexHull ℝ) (fun y hy ↦ ?_) hcont hlip
  obtain ⟨r, hr, _, hfin⟩ := hfin_ball y hy
  exact ⟨Metric.ball y r, Metric.ball_mem_nhds y hr,
    hfin.subset fun t ⟨z, hzs, hzb⟩ ↦ ⟨z, hzs, Metric.ball_subset_closedBall hzb⟩⟩

end PlanarToHyperbolicIso

end PaperLib.EuclideanGeometry
