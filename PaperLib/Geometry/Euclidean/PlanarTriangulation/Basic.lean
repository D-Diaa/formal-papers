module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.AffineSpace.Independent

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Locally Finite Geometric Triangulations of the Euclidean Plane

Foundational theory of locally finite geometric triangulations of `ℝ²`
(`EuclideanSpace ℝ (Fin 2)`): counterclockwise `π/2` rotation `rot90`, `PlanarTriangulation`,
`vertices`, `oneSkeleton`, opposite triangles along edges (`leftFace`, `rightFace`,
`leftOppVertex`, `rightOppVertex`), star telescoping (`finsum_leftFace_sub_rightFace_eq_zero`),
star convexity (`mem_interior_convexHull_neighbors`), non-collinearity (`not_collinear_neighbors`),
positive barycentric weights (`exists_pos_barycentric_weights`), and piecewise-affine interpolants
(`piecewiseAffine`).

## Main declarations

* `PaperLib.EuclideanGeometry.rot90`, `PaperLib.EuclideanGeometry.inner_rot90_eq_det`,
  `PaperLib.EuclideanGeometry.inner_rot90_comm`: `π/2` rotation and `2 × 2` determinant.
* `PaperLib.EuclideanGeometry.PlanarTriangulation`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.vertices`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.oneSkeleton`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.connected_oneSkeleton`: locally finite
  triangulations, vertex set, 1-skeleton, and connectedness.
* `PaperLib.EuclideanGeometry.PlanarTriangulation.leftFace`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.rightFace`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.leftOppVertex`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.rightOppVertex`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.finsum_leftFace_sub_rightFace_eq_zero`:
  opposite faces along directed edges and vertex star telescoping.
* `PaperLib.EuclideanGeometry.PlanarTriangulation.mem_interior_convexHull_neighbors`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.not_collinear_neighbors`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.exists_pos_barycentric_weights`: star convexity,
  non-collinearity, and strictly positive barycentric weights.
* `PaperLib.EuclideanGeometry.PlanarTriangulation.piecewiseAffine`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.continuous_piecewiseAffine`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.piecewiseAffine_const`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.piecewiseAffine_add`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.exists_vertex_ge_and_segment_ge`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.piecewiseAffine_sublinear_of_boundedEdges`:
  piecewise-affine interpolants and their analytical properties.
-/

public section

namespace PaperLib.EuclideanGeometry

open scoped Real InnerProductSpace

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private lemma r2_ext {x y : R2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma r2_inner (u v : R2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma r2_norm_sq (u : R2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, r2_inner]; ring

private def mkR2 (x y : ℝ) : R2 := WithLp.toLp 2 ![x, y]

@[simp] private lemma mkR2_zero (x y : ℝ) : mkR2 x y 0 = x := rfl

@[simp] private lemma mkR2_one (x y : ℝ) : mkR2 x y 1 = y := rfl

/-! ### Section 1: Counterclockwise `π/2` Rotation -/

/-- Counterclockwise rotation by `π / 2` on `EuclideanSpace ℝ (Fin 2)`, sending `(x, y)` to
`(-y, x)`. -/
def rot90 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![-v 1, v 0]
  invFun v := WithLp.toLp 2 ![v 1, -v 0]
  map_add' _ _ := by apply r2_ext <;> simp [add_comm]
  map_smul' _ _ := by apply r2_ext <;> simp
  left_inv _ := by apply r2_ext <;> simp
  right_inv _ := by apply r2_ext <;> simp
  norm_map' v := by
    let w : R2 := WithLp.toLp 2 ![-v 1, v 0]
    exact (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v)).mp
      (by rw [r2_norm_sq, r2_norm_sq]; simp [w]; ring)

@[simp] theorem rot90_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 0 = -v 1 := by rfl

@[simp] theorem rot90_apply_one (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 1 = v 0 := by rfl

@[simp] theorem rot90_rot90 (v : EuclideanSpace ℝ (Fin 2)) : rot90 (rot90 v) = -v := by
  apply r2_ext <;> simp

@[simp] theorem rot90_symm_eq_neg (v : EuclideanSpace ℝ (Fin 2)) : rot90.symm v = -rot90 v := by
  apply r2_ext
  · change v 1 = -(-v 1); ring
  · change -v 0 = -(v 0); rfl

/-- The `2 × 2` determinant formula `⟪rot90 u, v⟫ = u 0 * v 1 - u 1 * v 0`. -/
theorem inner_rot90_eq_det (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (rot90 u) v = u 0 * v 1 - u 1 * v 0 := by rw [r2_inner]; simp; ring

@[simp] theorem inner_rot90_self (v : EuclideanSpace ℝ (Fin 2)) : inner ℝ (rot90 v) v = 0 := by
  rw [inner_rot90_eq_det]; ring

/-- Skew-symmetry of `(u, v) ↦ ⟪rot90 u, v⟫`. -/
theorem inner_rot90_comm (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (rot90 u) v = -inner ℝ (rot90 v) u := by
  rw [inner_rot90_eq_det, inner_rot90_eq_det]; ring

/-! ### Private 2D Triangle & Barycentric Helpers -/

section TriangleHelpers

private lemma inner_rot90_swap_base (p q r : R2) :
    inner ℝ (rot90 (p - q)) (r - q) = -inner ℝ (rot90 (q - p)) (r - p) := by
  rw [inner_rot90_eq_det, inner_rot90_eq_det]; simp only [PiLp.sub_apply]; ring

private lemma det_ne_zero_of_affineIndependent {t : Finset R2}
    (ht : AffineIndependent ℝ (fun v : t ↦ (v : R2))) {p q r : R2}
    (hp : p ∈ t) (hq : q ∈ t) (hr : r ∈ t) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    inner ℝ (rot90 (q - p)) (r - p) ≠ 0 := by
  intro hdet; rw [inner_rot90_eq_det] at hdet
  have hlin :=
    (affineIndependent_iff_linearIndependent_vsub ℝ (fun v : t ↦ (v : R2)) ⟨p, hp⟩).mp ht
  let iq : {v : t // v ≠ ⟨p, hp⟩} := ⟨⟨q, hq⟩, fun h ↦ hpq (congrArg Subtype.val h).symm⟩
  let ir : {v : t // v ≠ ⟨p, hp⟩} := ⟨⟨r, hr⟩, fun h ↦ hpr (congrArg Subtype.val h).symm⟩
  have hiqr : iq ≠ ir := fun h ↦ hqr (congrArg (fun z ↦ (z.1 : R2)) h)
  have hc : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • (q - p) + b • (r - p) = 0 := by
    by_cases h0 : (q - p) 0 = 0
    · refine ⟨-(r - p) 1, (q - p) 1,
        Or.inr fun h1 ↦ (sub_ne_zero.mpr hpq.symm) (r2_ext h0 h1), r2_ext ?_ ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet; rw [h0, mul_zero, zero_add, hdet]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring
    · refine ⟨-(r - p) 0, (q - p) 0, Or.inr h0, r2_ext ?_ ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; linarith
  obtain ⟨a, b, hab, heq⟩ := hc
  classical
  let g : {v : t // v ≠ ⟨p, hp⟩} → ℝ := fun i ↦ if i = iq then a else if i = ir then b else 0
  have hzero := linearIndependent_iff'.mp hlin ({iq, ir} : Finset _) g (by
    rw [Finset.sum_pair hiqr]; simpa [g, hiqr.symm, vsub_eq_sub, iq, ir] using heq)
  exact hab.elim (· (by simpa [g] using hzero iq (Finset.mem_insert_self _ _)))
    (· (by simpa [g, hiqr.symm] using
      hzero ir (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))

private noncomputable def bary0 (p q r x : R2) : ℝ :=
  inner ℝ (rot90 (r - q)) (x - q) / inner ℝ (rot90 (q - p)) (r - p)

private noncomputable def bary1 (p q r x : R2) : ℝ :=
  inner ℝ (rot90 (p - r)) (x - r) / inner ℝ (rot90 (q - p)) (r - p)

private noncomputable def bary2 (p q r x : R2) : ℝ :=
  inner ℝ (rot90 (q - p)) (x - p) / inner ℝ (rot90 (q - p)) (r - p)

private lemma bary_sum_eq_one {p q r : R2}
    (hdet : inner ℝ (rot90 (q - p)) (r - p) ≠ 0) (x : R2) :
    bary0 p q r x + bary1 p q r x + bary2 p q r x = 1 := by
  simp only [bary0, bary1, bary2]; rw [← add_div, ← add_div, div_eq_one_iff_eq hdet]
  simp only [inner_rot90_eq_det, PiLp.sub_apply]; ring

private lemma bary_comb_eq {p q r : R2} (hdet : inner ℝ (rot90 (q - p)) (r - p) ≠ 0) (x : R2) :
    bary0 p q r x • p + bary1 p q r x • q + bary2 p q r x • r = x := by
  apply r2_ext <;> · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, bary0, bary1, bary2]
                     field_simp [hdet]; simp only [inner_rot90_eq_det, PiLp.sub_apply]; ring

private lemma bary_unique {p q r x : R2} (hdet : inner ℝ (rot90 (q - p)) (r - p) ≠ 0)
    {a b c : ℝ} (hsum : a + b + c = 1) (hx : a • p + b • q + c • r = x) :
    a = bary0 p q r x ∧ b = bary1 p q r x ∧ c = bary2 p q r x := by
  have hx0 : x - q = a • (p - q) + c • (r - q) := by
    calc x - q = a • p + b • q + c • r - (a + b + c) • q := by rw [hx, hsum, one_smul]
      _ = _ := by module
  have hx1 : x - r = a • (p - r) + b • (q - r) := by
    calc x - r = a • p + b • q + c • r - (a + b + c) • r := by rw [hx, hsum, one_smul]
      _ = _ := by module
  have hx2 : x - p = b • (q - p) + c • (r - p) := by
    calc x - p = a • p + b • q + c • r - (a + b + c) • p := by rw [hx, hsum, one_smul]
      _ = _ := by module
  have hD0 : inner ℝ (rot90 (r - q)) (p - q) = inner ℝ (rot90 (q - p)) (r - p) := by
    simp only [inner_rot90_eq_det, PiLp.sub_apply]; ring
  have hD1 : inner ℝ (rot90 (p - r)) (q - r) = inner ℝ (rot90 (q - p)) (r - p) := by
    simp only [inner_rot90_eq_det, PiLp.sub_apply]; ring
  exact ⟨by simp only [bary0, hx0, inner_add_right, inner_smul_right, inner_rot90_self, mul_zero,
      add_zero, hD0, mul_div_cancel_right₀ _ hdet],
    by simp only [bary1, hx1, inner_add_right, inner_smul_right, inner_rot90_self, mul_zero,
      zero_add, hD1, mul_div_cancel_right₀ _ hdet],
    by simp only [bary2, hx2, inner_add_right, inner_smul_right, inner_rot90_self, mul_zero,
      zero_add, mul_div_cancel_right₀ _ hdet]⟩

private lemma mem_convexHull_triple_iff {p q r x : R2}
    (hdet : inner ℝ (rot90 (q - p)) (r - p) ≠ 0) :
    x ∈ convexHull ℝ (({p, q, r} : Finset R2) : Set R2) ↔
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
  · let w : R2 → ℝ := fun v ↦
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

private lemma finset_card_three_third {t : Finset R2} (hcard : t.card = 3)
    {p q : R2} (hp : p ∈ t) (hq : q ∈ t) (hpq : p ≠ q) :
    ∃ r ∈ t, r ≠ p ∧ r ≠ q ∧ t = {p, q, r} := by
  have hsub : ({p, q} : Finset R2) ⊆ t := by simp [Finset.insert_subset_iff, hp, hq]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair hpq])
  have hrm : r ∈ t \ {p, q} := hr ▸ Finset.mem_singleton_self r
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hrm
  refine ⟨r, hrm.1, hrm.2.1, hrm.2.2, ?_⟩
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hv ↦ ?_, by rintro (rfl | rfl | rfl) <;> [exact hp; exact hq; exact hrm.1]⟩
  by_cases h1 : v = p; · exact Or.inl h1
  by_cases h2 : v = q; · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr (Finset.mem_singleton.mp (hr ▸ Finset.mem_sdiff.mpr ⟨hv, by simp [h1, h2]⟩)))

private lemma third_eq_of_det_ne_zero {p q r r' : R2} (hr : r ∈ ({p, q, r'} : Finset R2))
    (hdet : inner ℝ (rot90 (q - p)) (r - p) ≠ 0) : r = r' := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · simp at hdet
  · exact False.elim (hdet (inner_rot90_self _))
  · rfl

private noncomputable def triAffineMap (p q r : R2) (up uq ur : ℝ) : R2 →ᵃ[ℝ] ℝ :=
  let D := inner ℝ (rot90 (q - p)) (r - p)
  { toFun := fun x ↦ bary0 p q r x * up + bary1 p q r x * uq + bary2 p q r x * ur
    linear :=
      { toFun := fun v ↦ (inner ℝ (rot90 (r - q)) v / D) * up +
          (inner ℝ (rot90 (p - r)) v / D) * uq + (inner ℝ (rot90 (q - p)) v / D) * ur
        map_add' := fun _ _ ↦ by simp only [inner_add_right, add_div]; ring
        map_smul' := fun _ _ ↦ by
          simp only [inner_smul_right, mul_div_assoc, RingHom.id_apply]; ring }
    map_vadd' := fun x v ↦ by
      change bary0 p q r (v + x) * up + bary1 p q r (v + x) * uq + bary2 p q r (v + x) * ur =
        ((inner ℝ (rot90 (r - q)) v / D) * up + (inner ℝ (rot90 (p - r)) v / D) * uq +
          (inner ℝ (rot90 (q - p)) v / D) * ur) +
        (bary0 p q r x * up + bary1 p q r x * uq + bary2 p q r x * ur)
      simp only [bary0, bary1, bary2, D]
      have h1 : v + x - q = v + (x - q) := by abel
      have h2 : v + x - r = v + (x - r) := by abel
      have h3 : v + x - p = v + (x - p) := by abel
      rw [h1, h2, h3, inner_add_right, inner_add_right, inner_add_right]
      simp only [add_div]; ring }

private lemma continuous_triAffineMap (p q r : R2) (up uq ur : ℝ) :
    Continuous (triAffineMap p q r up uq ur) := by
  change Continuous fun x : R2 ↦ bary0 p q r x * up + bary1 p q r x * uq + bary2 p q r x * ur
  unfold bary0 bary1 bary2; fun_prop

private lemma triAffineMap_vertices {p q r : R2} (hdet : inner ℝ (rot90 (q - p)) (r - p) ≠ 0)
    (up uq ur : ℝ) :
    triAffineMap p q r up uq ur p = up ∧ triAffineMap p q r up uq ur q = uq ∧
    triAffineMap p q r up uq ur r = ur := by
  have heval : ∀ {a b c : ℝ}, a + b + c = 1 →
      triAffineMap p q r up uq ur (a • p + b • q + c • r) = a * up + b * uq + c * ur := by
    intro a b c hsum; obtain ⟨ha, hb, hc⟩ := bary_unique hdet hsum rfl
    change bary0 p q r _ * up + bary1 p q r _ * uq + bary2 p q r _ * ur = _
    rw [← ha, ← hb, ← hc]
  exact ⟨by simpa using heval (a := 1) (b := 0) (c := 0) (by norm_num),
    by simpa using heval (a := 0) (b := 1) (c := 0) (by norm_num),
    by simpa using heval (a := 0) (b := 0) (c := 1) (by norm_num)⟩

private lemma affineMap_apply_eq (A : R2 →ᵃ[ℝ] ℝ) (x : R2) : A x = A.linear x + A 0 := by
  simpa [vadd_eq_add] using A.map_vadd (0 : R2) x

private lemma affineMap_apply_convexComb (A : R2 →ᵃ[ℝ] ℝ) {s : Finset R2} {w : R2 → ℝ}
    (hw1 : ∑ v ∈ s, w v = 1) : A (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v * A v := by
  rw [affineMap_apply_eq A (∑ v ∈ s, w v • v), map_sum]; simp_rw [map_smul, smul_eq_mul]
  have hsum : ∑ v ∈ s, w v * A v = ∑ v ∈ s, (w v * A.linear v + w v * A 0) :=
    Finset.sum_congr rfl fun v _ ↦ by rw [affineMap_apply_eq A v, mul_add]
  rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]

private lemma affineMap_apply_two (A : R2 →ᵃ[ℝ] ℝ) {a b : ℝ} (hab : a + b = 1)
    (x y : R2) : A (a • x + b • y) = a * A x + b * A y := by
  rw [affineMap_apply_eq A, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    affineMap_apply_eq A x, affineMap_apply_eq A y]
  have h : a * A.linear x + b * A.linear y + (a + b) * A 0 =
      a * (A.linear x + A 0) + b * (A.linear y + A 0) := by ring
  rw [hab, one_mul] at h; exact h

end TriangleHelpers

/-! ### Section 2: `PlanarTriangulation` Structure & 1-Skeleton -/

/-- A locally finite geometric triangulation of the Euclidean plane `ℝ²`. -/
@[ext]
structure PlanarTriangulation where
  /-- The set of triangles, each represented by its 3-element vertex `Finset`. -/
  faces : Set (Finset (EuclideanSpace ℝ (Fin 2)))
  /-- Every face has exactly three vertices. -/
  card_eq_three : ∀ t ∈ faces, t.card = 3
  /-- The vertices of every face are affinely independent (nondegenerate triangles). -/
  affineIndependent : ∀ t ∈ faces,
    AffineIndependent ℝ (fun v : t ↦ (v : EuclideanSpace ℝ (Fin 2)))
  /-- The closed triangles cover the entire plane `ℝ²`. -/
  iUnion_convexHull :
    ⋃ t ∈ faces, convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) = Set.univ
  /-- Any two triangles meet along the convex hull of their shared vertices. -/
  inter_convexHull : ∀ t₁ ∈ faces, ∀ t₂ ∈ faces,
    convexHull ℝ (t₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
      convexHull ℝ (t₂ : Set (EuclideanSpace ℝ (Fin 2))) =
    convexHull ℝ
      ((t₁ ∩ t₂ : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))
  /-- Every bounded subset of `ℝ²` meets only finitely many triangles. -/
  locallyFinite : ∀ K : Set (EuclideanSpace ℝ (Fin 2)), Bornology.IsBounded K →
    {t ∈ faces | (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) ∩ K).Nonempty}.Finite

namespace PlanarTriangulation

/-- The vertex set of a planar triangulation `T`. -/
def vertices (T : PlanarTriangulation) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ t ∈ T.faces, (t : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `PlanarTriangulation.vertices`. -/
theorem vertices_def (T : PlanarTriangulation) :
    T.vertices = ⋃ t ∈ T.faces, (t : Set (EuclideanSpace ℝ (Fin 2))) := by rfl

theorem mem_vertices_iff (T : PlanarTriangulation) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ T.vertices ↔ ∃ t ∈ T.faces, x ∈ t := by simp [vertices]

/-- The 1-skeleton graph of a planar triangulation `T`: two distinct vertices are adjacent iff
they belong to a common triangle of `T`. -/
def oneSkeleton (T : PlanarTriangulation) : SimpleGraph T.vertices where
  Adj p q := p ≠ q ∧ ∃ t ∈ T.faces,
    (p : EuclideanSpace ℝ (Fin 2)) ∈ t ∧ (q : EuclideanSpace ℝ (Fin 2)) ∈ t
  symm := ⟨fun _ _ ⟨hne, t, ht, hp, hq⟩ ↦ ⟨hne.symm, t, ht, hq, hp⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `PlanarTriangulation.oneSkeleton`. -/
theorem oneSkeleton_def (T : PlanarTriangulation) (p q : T.vertices) :
    T.oneSkeleton.Adj p q ↔ p ≠ q ∧ ∃ t ∈ T.faces,
      (p : EuclideanSpace ℝ (Fin 2)) ∈ t ∧ (q : EuclideanSpace ℝ (Fin 2)) ∈ t := by rfl

theorem oneSkeleton_adj_iff (T : PlanarTriangulation) (p q : T.vertices) :
    T.oneSkeleton.Adj p q ↔ p ≠ q ∧ ∃ t ∈ T.faces,
      (p : EuclideanSpace ℝ (Fin 2)) ∈ t ∧ (q : EuclideanSpace ℝ (Fin 2)) ∈ t := by rfl

private lemma exists_face_mem_convexHull (T : PlanarTriangulation) (x : R2) :
    ∃ t ∈ T.faces, x ∈ convexHull ℝ (t : Set R2) := by
  have hx : x ∈ ⋃ t ∈ T.faces, convexHull ℝ (t : Set R2) := by rw [T.iUnion_convexHull]; trivial
  simpa only [Set.mem_iUnion, exists_prop] using hx

private lemma mk_adj (T : PlanarTriangulation) {p : T.vertices} {t : Finset R2} (ht : t ∈ T.faces)
    (hp : (p : R2) ∈ t) {v : R2} (hv : v ∈ t) (hne : v ≠ (p : R2)) :
    T.oneSkeleton.Adj p ⟨v, (T.mem_vertices_iff v).mpr ⟨t, ht, hv⟩⟩ :=
  ⟨fun h ↦ hne (congrArg Subtype.val h).symm, t, ht, hp, hv⟩

/-- Every bounded subset of `ℝ²` contains only finitely many vertices of `T`. -/
theorem finite_vertices_inter_of_isBounded (T : PlanarTriangulation)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Bornology.IsBounded K) :
    (T.vertices ∩ K).Finite := by
  refine ((T.locallyFinite K hK).biUnion fun t _ ↦ t.finite_toSet).subset ?_
  rintro x ⟨hxV, hxK⟩; obtain ⟨t, ht, hxt⟩ := (T.mem_vertices_iff x).mp hxV
  exact Set.mem_biUnion ⟨ht, ⟨x, subset_convexHull ℝ (t : Set R2) hxt, hxK⟩⟩ hxt

/-- The vertex set of a planar triangulation is closed in `ℝ²`. -/
theorem isClosed_vertices (T : PlanarTriangulation) : IsClosed T.vertices := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro x hx
  have hfin := T.finite_vertices_inter_of_isBounded (K := Metric.ball x 1) Metric.isBounded_ball
  refine Filter.mem_of_superset ((Metric.isOpen_ball.sdiff hfin.isClosed).mem_nhds
    ⟨Metric.mem_ball_self zero_lt_one, fun h ↦ hx h.1⟩) fun y ⟨hyB, hy⟩ hyV ↦ hy ⟨hyV, hyB⟩

/-- The vertex set of a planar triangulation is countable. -/
theorem countable_vertices (T : PlanarTriangulation) : T.vertices.Countable := by
  have hunion : T.vertices = ⋃ n : ℕ, T.vertices ∩ Metric.closedBall 0 n := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun hx ↦ ⟨⌈‖x‖⌉₊, hx, Nat.le_ceil _⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hunion]
  exact Set.countable_iUnion fun _ ↦
    (T.finite_vertices_inter_of_isBounded Metric.isBounded_closedBall).countable

/-- Every planar triangulation has at least one vertex. -/
theorem nonempty_vertices (T : PlanarTriangulation) : T.vertices.Nonempty := by
  obtain ⟨t, ht, _⟩ := T.exists_face_mem_convexHull 0
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [T.card_eq_three t ht]; omega)
  exact ⟨v, (T.mem_vertices_iff v).mpr ⟨t, ht, hv⟩⟩

/-- Every planar triangulation has at least two distinct vertices. -/
theorem nontrivial_vertices (T : PlanarTriangulation) : T.vertices.Nontrivial := by
  obtain ⟨t, ht, _⟩ := T.exists_face_mem_convexHull 0
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by rw [T.card_eq_three t ht]; omega)
  exact ⟨u, (T.mem_vertices_iff u).mpr ⟨t, ht, hu⟩,
    v, (T.mem_vertices_iff v).mpr ⟨t, ht, hv⟩, huv⟩

/-- Every planar triangulation has infinitely many vertices. -/
theorem infinite_vertices (T : PlanarTriangulation) : T.vertices.Infinite := by
  intro hfin
  have huniv : (Set.univ : Set R2) ⊆ convexHull ℝ T.vertices := by
    rw [← T.iUnion_convexHull]
    exact Set.iUnion₂_subset fun t ht ↦
      convexHull_mono fun v hv ↦ (T.mem_vertices_iff v).mpr ⟨t, ht, hv⟩
  obtain ⟨C, hC⟩ :=
    ((hfin.isCompact_convexHull ℝ).isBounded.subset huniv).subset_closedBall (0 : R2)
  have hnorm : ‖mkR2 (max C 0 + 1) 0‖ ≤ C := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_univ (mkR2 (max C 0 + 1) 0))
  have hsq : ‖mkR2 (max C 0 + 1) 0‖ ^ 2 = (max C 0 + 1) ^ 2 := by rw [r2_norm_sq]; simp
  nlinarith [norm_nonneg (mkR2 (max C 0 + 1) 0), le_max_left C 0, le_max_right C 0]

/-- Every vertex belongs to only finitely many triangles of `T`. -/
theorem finite_incidentFaces (T : PlanarTriangulation) (p : T.vertices) :
    {t ∈ T.faces | (p : EuclideanSpace ℝ (Fin 2)) ∈ t}.Finite :=
  (T.locallyFinite {(p : R2)} Bornology.isBounded_singleton).subset fun t ⟨ht, hpt⟩ ↦
    ⟨ht, ⟨p, subset_convexHull ℝ (t : Set R2) hpt, Set.mem_singleton _⟩⟩

/-- Every vertex has finite degree in the 1-skeleton of `T`. -/
theorem finite_neighborSet (T : PlanarTriangulation) (p : T.vertices) :
    (T.oneSkeleton.neighborSet p).Finite := by
  have hsub : Subtype.val '' T.oneSkeleton.neighborSet p ⊆
      ⋃ t ∈ {t ∈ T.faces | (p : R2) ∈ t}, (t : Set R2) := by
    rintro _ ⟨q, ⟨_, t, ht, hp, hqt⟩, rfl⟩; exact Set.mem_biUnion ⟨ht, hp⟩ hqt
  exact (((T.finite_incidentFaces p).biUnion fun t _ ↦ t.finite_toSet).subset
    hsub).of_finite_image Subtype.val_injective.injOn

private lemma isClosed_biUnion_convexHull (T : PlanarTriangulation) {S : Set (Finset R2)}
    (hS : S ⊆ T.faces) : IsClosed (⋃ t ∈ S, convexHull ℝ (t : Set R2)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro x hx
  let F := {t ∈ S | (convexHull ℝ (t : Set R2) ∩ Metric.ball x 1).Nonempty}
  have hF : F.Finite :=
    (T.locallyFinite (Metric.ball x 1) Metric.isBounded_ball).subset fun _ h ↦ ⟨hS h.1, h.2⟩
  have hclosed := hF.isClosed_biUnion fun t _ ↦ t.finite_toSet.isClosed_convexHull ℝ
  have hxF : x ∉ ⋃ t ∈ F, convexHull ℝ (t : Set R2) := by
    simp only [Set.mem_iUnion, exists_prop]; rintro ⟨_, htF, hxt⟩
    exact hx (Set.mem_biUnion htF.1 hxt)
  refine Filter.mem_of_superset
    ((Metric.isOpen_ball.sdiff hclosed).mem_nhds ⟨Metric.mem_ball_self zero_lt_one, hxF⟩) ?_
  rintro y ⟨hyB, hyF⟩ hyS; simp only [Set.mem_iUnion, exists_prop] at hyS
  obtain ⟨_, htS, hyt⟩ := hyS; exact hyF (Set.mem_biUnion ⟨htS, ⟨y, hyt, hyB⟩⟩ hyt)

/-- The 1-skeleton of every planar triangulation is connected. -/
theorem connected_oneSkeleton (T : PlanarTriangulation) : T.oneSkeleton.Connected := by
  obtain ⟨v₀, hv₀⟩ := T.nonempty_vertices; let p₀ : T.vertices := ⟨v₀, hv₀⟩
  have hreach : ∀ q : T.vertices, T.oneSkeleton.Reachable p₀ q := by
    let C : Set T.vertices := {p | T.oneSkeleton.Reachable p₀ p}
    let S₁ : Set (Finset R2) := {t ∈ T.faces | ∀ v ∈ t, ∃ p ∈ C, (p : R2) = v}
    let S₂ : Set (Finset R2) := {t ∈ T.faces | ∀ v ∈ t, ¬ ∃ p ∈ C, (p : R2) = v}
    have hsplit : ∀ t ∈ T.faces, t ∈ S₁ ∨ t ∈ S₂ := fun t ht ↦ by
      by_cases h : ∃ v ∈ t, ∃ p ∈ C, (p : R2) = v
      · left; refine ⟨ht, fun w hw ↦ ?_⟩; obtain ⟨v, hvt, p, hpC, rfl⟩ := h
        let pw : T.vertices := ⟨w, (T.mem_vertices_iff w).mpr ⟨t, ht, hw⟩⟩
        refine ⟨pw, ?_, rfl⟩
        by_cases hwp : w = (p : R2)
        · exact (Subtype.ext hwp.symm : p = pw) ▸ hpC
        · exact hpC.trans (T.mk_adj ht hvt hw hwp).reachable
      · right; push Not at h; exact ⟨ht, fun v hvt ⟨p, hpC, hpv⟩ ↦ h v hvt p hpC hpv⟩
    let U₁ : Set R2 := ⋃ t ∈ S₁, convexHull ℝ (t : Set R2)
    let U₂ : Set R2 := ⋃ t ∈ S₂, convexHull ℝ (t : Set R2)
    have hU₁ : IsClosed U₁ := T.isClosed_biUnion_convexHull fun _ h ↦ h.1
    have hU₂ : IsClosed U₂ := T.isClosed_biUnion_convexHull fun _ h ↦ h.1
    have hunion : Set.univ ⊆ U₁ ∪ U₂ := fun x _ ↦ by
      obtain ⟨t, ht, hxt⟩ := T.exists_face_mem_convexHull x
      exact (hsplit t ht).elim (fun h1 ↦ Or.inl (Set.mem_biUnion h1 hxt))
        (fun h2 ↦ Or.inr (Set.mem_biUnion h2 hxt))
    have hdisj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [U₁, U₂, Set.mem_iUnion, exists_prop] at hx1 hx2
      obtain ⟨t₁, ht₁, hxt₁⟩ := hx1; obtain ⟨t₂, ht₂, hxt₂⟩ := hx2
      have hinter : x ∈ convexHull ℝ ((t₁ ∩ t₂ : Finset R2) : Set R2) := by
        rw [← T.inter_convexHull t₁ ht₁.1 t₂ ht₂.1]; exact ⟨hxt₁, hxt₂⟩
      have hempty : t₁ ∩ t₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
        ht₂.2 v (Finset.mem_inter.mp hv).2 (ht₁.2 v (Finset.mem_inter.mp hv).1)
      simp [hempty] at hinter
    have hne1 : U₁.Nonempty := by
      obtain ⟨t, ht, hpt⟩ := (T.mem_vertices_iff v₀).mp hv₀
      have ht1 : t ∈ S₁ := (hsplit t ht).resolve_right fun h2 ↦
        h2.2 v₀ hpt ⟨p₀, SimpleGraph.Reachable.refl p₀, rfl⟩
      exact ⟨v₀, Set.mem_biUnion ht1 (subset_convexHull ℝ (t : Set R2) hpt)⟩
    have hU₂_empty : U₂ = ∅ := by
      by_contra hne; obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne; obtain ⟨y, hy1⟩ := hne1
      rcases isPreconnected_univ U₁ᶜ U₂ᶜ hU₁.isOpen_compl hU₂.isOpen_compl
        (fun z _ ↦ by
          by_contra hz; simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hz
          exact Set.disjoint_left.mp hdisj hz.1 hz.2)
        ⟨x, Set.mem_univ _, Set.disjoint_right.mp hdisj hx⟩
        ⟨y, Set.mem_univ _, Set.disjoint_left.mp hdisj hy1⟩ with ⟨z, _, hz1, hz2⟩
      exact (hunion (Set.mem_univ z)).elim hz1 hz2
    intro q; obtain ⟨t, ht, hqt⟩ := (T.mem_vertices_iff q).mp q.2
    rcases hsplit t ht with h1 | h2
    · obtain ⟨p, hpC, hpq⟩ := h1.2 q hqt; exact (Subtype.ext hpq) ▸ hpC
    · have hqU₂ : (q : R2) ∈ U₂ :=
        Set.mem_biUnion h2 (subset_convexHull ℝ (t : Set R2) hqt)
      rw [hU₂_empty] at hqU₂; exact False.elim hqU₂
  exact @SimpleGraph.Connected.mk _ _ (fun p q ↦ (hreach p).symm.trans (hreach q)) ⟨p₀⟩

/-! ### Section 3: Opposite Triangles Along Every Edge & Star Telescoping -/

private lemma mem_face_of_bary0_ne_zero (T : PlanarTriangulation)
    {t t₀ : Finset R2} (ht : t ∈ T.faces) (ht₀ : t₀ ∈ T.faces)
    {p q r x : R2} (ht₀_eq : t₀ = {p, q, r}) (hdet : inner ℝ (rot90 (q - p)) (r - p) ≠ 0)
    (hx : x ∈ convexHull ℝ (t : Set R2)) (hx₀ : x ∈ convexHull ℝ (t₀ : Set R2))
    (hb0 : bary0 p q r x ≠ 0) : p ∈ t := by
  by_contra hnot
  have hqr : q ≠ r := by rintro rfl; exact hdet (inner_rot90_self _)
  have hinter : x ∈ convexHull ℝ ((t ∩ t₀ : Finset R2) : Set R2) := by
    rw [← T.inter_convexHull t ht t₀ ht₀]; exact ⟨hx, hx₀⟩
  have hsub : t ∩ t₀ ⊆ ({q, r} : Finset R2) := fun v hv ↦ by
    have hv₀ : v ∈ ({p, q, r} : Finset R2) := ht₀_eq ▸ (Finset.mem_inter.mp hv).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv₀ ⊢
    rcases hv₀ with rfl | h | h
    · exact False.elim (hnot (Finset.mem_inter.mp hv).1)
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨w, _, hw1, hwx⟩ :=
    (Finset.mem_convexHull').mp (convexHull_mono (Finset.coe_subset.mpr hsub) hinter)
  rw [Finset.sum_pair hqr] at hw1 hwx
  have hb := bary_unique hdet (a := 0) (b := w q) (c := w r) (by linarith) (by simpa using hwx)
  exact hb0 hb.1.symm

private lemma mem_face_of_mem_convexHull_vertex (T : PlanarTriangulation)
    {t : Finset R2} (ht : t ∈ T.faces) {p : T.vertices}
    (hp : (p : R2) ∈ convexHull ℝ (t : Set R2)) : (p : R2) ∈ t := by
  obtain ⟨t₀, ht₀, hpt₀⟩ := (T.mem_vertices_iff p).mp p.2
  have hcard : 1 < t₀.card := by rw [T.card_eq_three t₀ ht₀]; omega
  obtain ⟨q, hq, hpq⟩ := Finset.exists_mem_ne hcard (p : R2)
  obtain ⟨r, hr, hrp, hrq, ht₀_eq⟩ :=
    finset_card_three_third (T.card_eq_three t₀ ht₀) hpt₀ hq hpq.symm
  have hdet := det_ne_zero_of_affineIndependent (T.affineIndependent t₀ ht₀)
    hpt₀ hq hr hpq.symm hrp.symm hrq.symm
  have hb := (bary_unique hdet (a := 1) (b := 0) (c := 0) (by norm_num) (by simp : _ = (p : R2))).1
  exact T.mem_face_of_bary0_ne_zero ht ht₀ ht₀_eq hdet hp
    (subset_convexHull ℝ (t₀ : Set R2) hpt₀) (by linarith)

private lemma edge_mem_of_midpoint_mem (T : PlanarTriangulation)
    {p q : T.vertices} (h : T.oneSkeleton.Adj p q) {t : Finset R2} (ht : t ∈ T.faces)
    (hm : ((1 / 2 : ℝ) • (p : R2) + (1 / 2 : ℝ) • (q : R2)) ∈
      convexHull ℝ (t : Set R2)) : (p : R2) ∈ t ∧ (q : R2) ∈ t := by
  obtain ⟨hne, t₀, ht₀, hpt₀, hqt₀⟩ := h
  have hpq : (p : R2) ≠ (q : R2) := fun heq ↦ hne (Subtype.ext heq)
  obtain ⟨r₀, hr₀, hrp, hrq, ht₀_eq⟩ :=
    finset_card_three_third (T.card_eq_three t₀ ht₀) hpt₀ hqt₀ hpq
  have hdet := det_ne_zero_of_affineIndependent (T.affineIndependent t₀ ht₀)
    hpt₀ hqt₀ hr₀ hpq hrp.symm hrq.symm
  let m : R2 := (1 / 2 : ℝ) • (p : R2) + (1 / 2 : ℝ) • (q : R2)
  have hbm := bary_unique hdet (a := 1 / 2) (b := 1 / 2) (c := 0) (by norm_num)
    (by simp [m] : (1 / 2 : ℝ) • (p : R2) + (1 / 2 : ℝ) • (q : R2) + (0 : ℝ) • r₀ = m)
  have hm0 : m ∈ convexHull ℝ (t₀ : Set R2) := by
    rw [ht₀_eq, mem_convexHull_triple_iff hdet, ← hbm.1, ← hbm.2.1, ← hbm.2.2]; norm_num
  have hdet' : inner ℝ (rot90 ((p : R2) - q)) (r₀ - q) ≠ 0 := by
    rw [inner_rot90_swap_base]; exact neg_ne_zero.mpr hdet
  have hbm' := bary_unique hdet' (a := 1 / 2) (b := 1 / 2) (c := 0) (by norm_num)
    (by simp [m, add_comm] :
      (1 / 2 : ℝ) • (q : R2) + (1 / 2 : ℝ) • (p : R2) + (0 : ℝ) • r₀ = m)
  refine ⟨T.mem_face_of_bary0_ne_zero ht ht₀ ht₀_eq hdet hm hm0 (by linarith [hbm.1]),
    T.mem_face_of_bary0_ne_zero ht ht₀ ?_ hdet' hm hm0 (by linarith [hbm'.1])⟩
  rw [ht₀_eq]; ext v; simp [or_left_comm]

/-- Along every directed edge `p → q` of `T`, there is a unique triangle of `T` lying to the
left of `p → q` (i.e. whose opposite vertex `r` satisfies `0 < ⟪rot90 (q - p), r - p⟫`). -/
theorem existsUnique_leftFace (T : PlanarTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) :
    ∃! t, t ∈ T.faces ∧ (p : EuclideanSpace ℝ (Fin 2)) ∈ t ∧
      (q : EuclideanSpace ℝ (Fin 2)) ∈ t ∧
      ∃ r ∈ t, 0 < inner ℝ (rot90 ((q : EuclideanSpace ℝ (Fin 2)) - p)) (r - p) := by
  have hpq : (p : R2) ≠ (q : R2) := fun heq ↦ h.1 (Subtype.ext heq)
  let m : R2 := (1 / 2 : ℝ) • (p : R2) + (1 / 2 : ℝ) • (q : R2)
  let n : R2 := rot90 ((q : R2) - p)
  have hn_pos : 0 < ‖n‖ ^ 2 := by
    have hnn : n ≠ 0 := fun h0 ↦
      sub_ne_zero.mpr hpq.symm (rot90.injective (by simpa [n] using h0))
    exact sq_pos_of_pos (norm_pos_iff.mpr hnn)
  have hshift : ∀ c : ℝ, inner ℝ n ((m + c • n) - p) = c * ‖n‖ ^ 2 := fun c ↦ by
    have hxm : (m + c • n) - p = (1 / 2 : ℝ) • ((q : R2) - p) + c • n := by
      simp only [m]; module
    rw [hxm, inner_add_right, inner_smul_right, inner_smul_right, inner_rot90_self, mul_zero,
      zero_add, real_inner_self_eq_norm_sq]
  have h_exist : ∃ t, t ∈ T.faces ∧ (p : R2) ∈ t ∧ (q : R2) ∈ t ∧
      ∃ r ∈ t, 0 < inner ℝ n (r - p) := by
    let x : ℕ → R2 := fun k ↦ m + ((1 : ℝ) / ((k : ℝ) + 1)) • n
    choose tf htf_mem htf_x using fun k ↦ T.exists_face_mem_convexHull (x k)
    let F := {t ∈ T.faces | (convexHull ℝ (t : Set R2) ∩ Metric.closedBall m ‖n‖).Nonempty}
    have htf_F : ∀ k, tf k ∈ F := fun k ↦ ⟨htf_mem k, ⟨x k, htf_x k, by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      calc ‖x k - m‖ = (1 / ((k : ℝ) + 1)) * ‖n‖ := by
            simp [x, norm_smul, Real.norm_of_nonneg hk_pos.le]
        _ ≤ 1 * ‖n‖ := by gcongr; exact div_le_one_of_le₀ (by linarith) hk_pos.le
        _ = ‖n‖ := one_mul _⟩⟩
    have : Finite F := (T.locallyFinite _ Metric.isBounded_closedBall).to_subtype
    obtain ⟨t, hinf⟩ := Finite.exists_infinite_fiber (f := fun k : ℕ ↦ (⟨tf k, htf_F k⟩ : F))
    have hfreq : ∀ N : ℕ, ∃ k ≥ N, x k ∈ convexHull ℝ (t.1 : Set R2) := fun N ↦ by
      by_contra hno; push Not at hno
      have hsub :
          (fun k : ℕ ↦ (⟨tf k, htf_F k⟩ : F)) ⁻¹' {t} ⊆ (Finset.range N : Set ℕ) := by
        intro k hk; simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff] at hk
        by_contra hge; simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hge
        exact hno k hge (hk ▸ htf_x k)
      exact not_finite_iff_infinite.mpr hinf ((Finset.range N).finite_toSet.subset hsub).to_subtype
    have hm_mem : m ∈ convexHull ℝ (t.1 : Set R2) := by
      rw [← (t.1.finite_toSet.isClosed_convexHull ℝ).closure_eq, Metric.mem_closure_iff]
      intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (‖n‖ / ε)
      obtain ⟨k, hkN, hxk⟩ := hfreq N; refine ⟨x k, hxk, ?_⟩; rw [dist_comm, dist_eq_norm]
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hlt : ‖n‖ / ε < (k : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hkN)
      calc ‖x k - m‖ = ‖n‖ / ((k : ℝ) + 1) := by
            simp [x, norm_smul, Real.norm_of_nonneg hk_pos.le, div_eq_mul_inv, mul_comm]
        _ < ε := (div_lt_iff₀ hk_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hlt])
    obtain ⟨hpt, hqt⟩ := T.edge_mem_of_midpoint_mem h t.2.1 hm_mem
    obtain ⟨r, hrt, hrp, hrq, ht_eq⟩ :=
      finset_card_three_third (T.card_eq_three t.1 t.2.1) hpt hqt hpq
    have hdet := det_ne_zero_of_affineIndependent (T.affineIndependent t.1 t.2.1)
      hpt hqt hrt hpq hrp.symm hrq.symm
    obtain ⟨k, _, hxk⟩ := hfreq 0; rw [ht_eq, mem_convexHull_triple_iff hdet] at hxk
    have hpos_num : 0 < inner ℝ n (x k - p) := by rw [hshift]; positivity
    have hpos_det : 0 < inner ℝ n (r - p) := by
      by_contra hle; have hb2 : 0 ≤ inner ℝ n (x k - p) / inner ℝ n (r - p) := hxk.2.2
      linarith [div_neg_of_pos_of_neg hpos_num (lt_of_le_of_ne (not_lt.mp hle) hdet)]
    exact ⟨t.1, t.2.1, hpt, hqt, r, hrt, hpos_det⟩
  obtain ⟨t₁, ht₁, hp₁, hq₁, r₁, hr₁, hpos₁⟩ := h_exist
  refine ⟨t₁, ⟨ht₁, hp₁, hq₁, r₁, hr₁, hpos₁⟩, ?_⟩
  rintro t₂ ⟨ht₂, hp₂, hq₂, r₂, hr₂, hpos₂⟩; by_contra hne_t
  obtain ⟨r₁', _, hr₁p, hr₁q, ht₁_eq⟩ :=
    finset_card_three_third (T.card_eq_three t₁ ht₁) hp₁ hq₁ hpq
  obtain ⟨r₂', _, _, _, ht₂_eq⟩ :=
    finset_card_three_third (T.card_eq_three t₂ ht₂) hp₂ hq₂ hpq
  obtain rfl := third_eq_of_det_ne_zero (ht₁_eq ▸ hr₁) hpos₁.ne'
  obtain rfl := third_eq_of_det_ne_zero (ht₂_eq ▸ hr₂) hpos₂.ne'
  let c : R2 → ℝ := fun r ↦ |inner ℝ (rot90 (r - q)) n / inner ℝ n (r - p)| +
    |inner ℝ (rot90 ((p : R2) - r)) n / inner ℝ n (r - p)| + 1
  let ε : ℝ := 1 / (4 * max (c r₁) (c r₂))
  have hmax_pos : 0 < max (c r₁) (c r₂) := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hε_pos : 0 < ε := by positivity
  let z : R2 := m + ε • n
  have hz_mem : ∀ {r : R2} (hpos : 0 < inner ℝ n (r - p)), ε * c r ≤ 1 / 2 →
      z ∈ convexHull ℝ (({(p : R2), (q : R2), r} : Finset R2) : Set R2) := by
    intro r hpos hε_le; rw [mem_convexHull_triple_iff hpos.ne']
    have hbm := bary_unique hpos.ne' (a := 1 / 2) (b := 1 / 2) (c := 0) (by norm_num)
      (by simp [m] : (1 / 2 : ℝ) • (p : R2) + (1 / 2 : ℝ) • (q : R2) + (0 : ℝ) • r = m)
    have hb0 : bary0 p q r z =
        1 / 2 + ε * (inner ℝ (rot90 (r - q)) n / inner ℝ n (r - p)) := by
      have : z - q = (m - q) + ε • n := by simp [z]; abel
      rw [bary0, this, inner_add_right, inner_smul_right, add_div, mul_div_assoc]
      change bary0 p q r m + _ = _; rw [← hbm.1]
    have hb1 : bary1 p q r z =
        1 / 2 + ε * (inner ℝ (rot90 ((p : R2) - r)) n / inner ℝ n (r - p)) := by
      have : z - r = (m - r) + ε • n := by simp [z]; abel
      rw [bary1, this, inner_add_right, inner_smul_right, add_div, mul_div_assoc]
      change bary1 p q r m + _ = _; rw [← hbm.2.1]
    refine ⟨?_, ?_, by rw [bary2, hshift]; positivity⟩
    · rw [hb0]; have := mul_le_mul_of_nonneg_left
        (neg_abs_le (inner ℝ (rot90 (r - q)) n / inner ℝ n (r - p))) hε_pos.le
      nlinarith [abs_nonneg (inner ℝ (rot90 ((p : R2) - r)) n / inner ℝ n (r - p))]
    · rw [hb1]; have := mul_le_mul_of_nonneg_left
        (neg_abs_le (inner ℝ (rot90 ((p : R2) - r)) n / inner ℝ n (r - p))) hε_pos.le
      nlinarith [abs_nonneg (inner ℝ (rot90 (r - q)) n / inner ℝ n (r - p))]
  have hε_bound : ∀ a : ℝ, a ≤ max (c r₁) (c r₂) → ε * a ≤ 1 / 2 := fun a ha ↦ by
    calc ε * a ≤ ε * max (c r₁) (c r₂) := by gcongr
      _ = 1 / 4 := by simp only [ε]; field_simp [hmax_pos.ne']
      _ ≤ 1 / 2 := by norm_num
  have hinter : z ∈ convexHull ℝ ((t₁ ∩ t₂ : Finset R2) : Set R2) := by
    rw [← T.inter_convexHull t₁ ht₁ t₂ ht₂]
    exact ⟨ht₁_eq ▸ hz_mem hpos₁ (hε_bound _ (le_max_left _ _)),
      ht₂_eq ▸ hz_mem hpos₂ (hε_bound _ (le_max_right _ _))⟩
  have hcap : t₁ ∩ t₂ = {(p : R2), (q : R2)} := by
    ext v; rw [Finset.mem_inter, ht₁_eq, ht₂_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, by rintro (rfl | rfl) <;> simp⟩
    rintro ⟨(rfl | rfl | rfl), (h | h | h)⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact False.elim (hr₁p h)
    · exact False.elim (hr₁q h)
    · exact False.elim (hne_t (by rw [ht₂_eq, ht₁_eq, h]))
  obtain ⟨w, _, hw1, hwx⟩ := (Finset.mem_convexHull').mp (hcap ▸ hinter)
  rw [Finset.sum_pair hpq] at hw1 hwx
  have hz_sub : z - p = w q • ((q : R2) - p) := by
    calc z - p = w p • (p : R2) + w q • (q : R2) - (w p + w q) • (p : R2) := by
          rw [hwx, hw1, one_smul]
      _ = _ := by module
  have h0 : inner ℝ n (z - p) = 0 := by rw [hz_sub, inner_smul_right, inner_rot90_self, mul_zero]
  rw [hshift] at h0; linarith [mul_pos hε_pos hn_pos]

/-- Along every directed edge `p → q` of `T`, there is a unique triangle of `T` lying to the
right of `p → q` (i.e. whose opposite vertex `r` satisfies `⟪rot90 (q - p), r - p⟫ < 0`). -/
theorem existsUnique_rightFace (T : PlanarTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) :
    ∃! t, t ∈ T.faces ∧ (p : EuclideanSpace ℝ (Fin 2)) ∈ t ∧
      (q : EuclideanSpace ℝ (Fin 2)) ∈ t ∧
      ∃ r ∈ t, inner ℝ (rot90 ((q : EuclideanSpace ℝ (Fin 2)) - p)) (r - p) < 0 := by
  obtain ⟨t, ht, huniq⟩ := T.existsUnique_leftFace q p h.symm
  refine ⟨t, ⟨ht.1, ht.2.2.1, ht.2.1, ?_⟩, fun t' ⟨ht', hp', hq', r, hrt', hneg⟩ ↦
    huniq t' ⟨ht', hq', hp', r, hrt', by rw [inner_rot90_swap_base]; linarith⟩⟩
  obtain ⟨r, hrt, hpos⟩ := ht.2.2.2
  exact ⟨r, hrt, by rw [inner_rot90_swap_base] at hpos; linarith⟩

/-- The unique face of `T` lying to the left of the directed edge `p → q`. -/
noncomputable def leftFace (T : PlanarTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (T.existsUnique_leftFace p q h).choose

/-- The unique face of `T` lying to the right of the directed edge `p → q`. -/
noncomputable def rightFace (T : PlanarTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (T.existsUnique_rightFace p q h).choose

/-- `leftFace p q h` belongs to `T.faces`. -/
theorem leftFace_mem (T : PlanarTriangulation) (p q : T.vertices) (h : T.oneSkeleton.Adj p q) :
    T.leftFace p q h ∈ T.faces := (T.existsUnique_leftFace p q h).choose_spec.1.1

/-- `rightFace p q h` belongs to `T.faces`. -/
theorem rightFace_mem (T : PlanarTriangulation) (p q : T.vertices) (h : T.oneSkeleton.Adj p q) :
    T.rightFace p q h ∈ T.faces := (T.existsUnique_rightFace p q h).choose_spec.1.1

/-- Reversing a directed edge exchanges its left and right faces. -/
theorem leftFace_eq_rightFace_symm (T : PlanarTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : T.leftFace p q h = T.rightFace q p h.symm := by
  have hL := (T.existsUnique_leftFace p q h).choose_spec.1
  obtain ⟨r, hr, hpos⟩ := hL.2.2.2
  exact (T.existsUnique_rightFace q p h.symm).choose_spec.2 (T.leftFace p q h)
    ⟨hL.1, hL.2.2.1, hL.2.1, r, hr, by rw [inner_rot90_swap_base]; linarith⟩

/-- Reversing a directed edge exchanges its right and left faces. -/
theorem rightFace_eq_leftFace_symm (T : PlanarTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : T.rightFace p q h = T.leftFace q p h.symm :=
  (T.leftFace_eq_rightFace_symm q p h.symm).symm

/-- The third vertex of `T.leftFace p q h`, lying strictly to the left of `p → q`. -/
noncomputable def leftOppVertex (T : PlanarTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : EuclideanSpace ℝ (Fin 2) :=
  (T.existsUnique_leftFace p q h).choose_spec.1.2.2.2.choose

/-- The third vertex of `T.rightFace p q h`, lying strictly to the right of `p → q`. -/
noncomputable def rightOppVertex (T : PlanarTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : EuclideanSpace ℝ (Fin 2) :=
  (T.existsUnique_rightFace p q h).choose_spec.1.2.2.2.choose

/-- The left opposite vertex lies strictly to the left of `p → q`. -/
theorem inner_rot90_leftOppVertex_pos (T : PlanarTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) :
    0 < inner ℝ (rot90 ((q : EuclideanSpace ℝ (Fin 2)) - p)) (T.leftOppVertex p q h - p) :=
  (T.existsUnique_leftFace p q h).choose_spec.1.2.2.2.choose_spec.2

/-- The right opposite vertex lies strictly to the right of `p → q`. -/
theorem inner_rot90_rightOppVertex_neg (T : PlanarTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) :
    inner ℝ (rot90 ((q : EuclideanSpace ℝ (Fin 2)) - p)) (T.rightOppVertex p q h - p) < 0 :=
  (T.existsUnique_rightFace p q h).choose_spec.1.2.2.2.choose_spec.2

/-- The vertex triple of `leftFace p q h` is `{p, q, leftOppVertex p q h}`. -/
theorem leftFace_eq_triple (T : PlanarTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) :
    T.leftFace p q h = {(p : EuclideanSpace ℝ (Fin 2)), (q : EuclideanSpace ℝ (Fin 2)),
      T.leftOppVertex p q h} := by
  have hspec := (T.existsUnique_leftFace p q h).choose_spec.1
  have hr_mem : T.leftOppVertex p q h ∈ T.leftFace p q h := hspec.2.2.2.choose_spec.1
  obtain ⟨r', _, _, _, heq⟩ := finset_card_three_third (T.card_eq_three _ hspec.1)
    hspec.2.1 hspec.2.2.1 (fun heq ↦ h.1 (Subtype.ext heq))
  change T.leftFace p q h = _ at heq
  rw [third_eq_of_det_ne_zero (heq ▸ hr_mem) (T.inner_rot90_leftOppVertex_pos p q h).ne']
  exact heq

/-- The vertex triple of `rightFace p q h` is `{p, q, rightOppVertex p q h}`. -/
theorem rightFace_eq_triple (T : PlanarTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) :
    T.rightFace p q h = {(p : EuclideanSpace ℝ (Fin 2)), (q : EuclideanSpace ℝ (Fin 2)),
      T.rightOppVertex p q h} := by
  have hspec := (T.existsUnique_rightFace p q h).choose_spec.1
  have hr_mem : T.rightOppVertex p q h ∈ T.rightFace p q h := hspec.2.2.2.choose_spec.1
  obtain ⟨r', _, _, _, heq⟩ := finset_card_three_third (T.card_eq_three _ hspec.1)
    hspec.2.1 hspec.2.2.1 (fun heq ↦ h.1 (Subtype.ext heq))
  change T.rightFace p q h = _ at heq
  rw [third_eq_of_det_ne_zero (heq ▸ hr_mem) (T.inner_rot90_rightOppVertex_neg p q h).ne]
  exact heq

/-- `leftOppVertex p q h` belongs to `T.vertices`. -/
theorem leftOppVertex_mem_vertices (T : PlanarTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : T.leftOppVertex p q h ∈ T.vertices :=
  (T.mem_vertices_iff _).mpr ⟨T.leftFace p q h, T.leftFace_mem p q h,
    (T.existsUnique_leftFace p q h).choose_spec.1.2.2.2.choose_spec.1⟩

/-- `rightOppVertex p q h` belongs to `T.vertices`. -/
theorem rightOppVertex_mem_vertices (T : PlanarTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : T.rightOppVertex p q h ∈ T.vertices :=
  (T.mem_vertices_iff _).mpr ⟨T.rightFace p q h, T.rightFace_mem p q h,
    (T.existsUnique_rightFace p q h).choose_spec.1.2.2.2.choose_spec.1⟩

/-- Reversing a directed edge exchanges `leftOppVertex` and `rightOppVertex`. -/
theorem leftOppVertex_eq_rightOppVertex_symm (T : PlanarTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : T.leftOppVertex p q h = T.rightOppVertex q p h.symm := by
  have hface := T.leftFace_eq_rightFace_symm p q h
  rw [T.leftFace_eq_triple p q h, T.rightFace_eq_triple q p h.symm] at hface
  have hmem : T.leftOppVertex p q h ∈
      ({(p : R2), (q : R2), T.rightOppVertex q p h.symm} : Finset R2) := by
    have hm : T.leftOppVertex p q h ∈
        ({(q : R2), (p : R2), T.rightOppVertex q p h.symm} : Finset R2) := hface ▸ by simp
    simpa [or_left_comm] using hm
  exact third_eq_of_det_ne_zero hmem (T.inner_rot90_leftOppVertex_pos p q h).ne'

/-- Every face of `T` containing an edge `{p, q}` is either `leftFace p q h` or
`rightFace p q h`. -/
theorem eq_leftFace_or_rightFace (T : PlanarTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) {t : Finset (EuclideanSpace ℝ (Fin 2))}
    (ht : t ∈ T.faces) (hp : (p : EuclideanSpace ℝ (Fin 2)) ∈ t)
    (hq : (q : EuclideanSpace ℝ (Fin 2)) ∈ t) :
    t = T.leftFace p q h ∨ t = T.rightFace p q h := by
  have hpq : (p : R2) ≠ (q : R2) := fun heq ↦ h.1 (Subtype.ext heq)
  obtain ⟨r, hr, hrp, hrq, _⟩ := finset_card_three_third (T.card_eq_three t ht) hp hq hpq
  have hdet := det_ne_zero_of_affineIndependent (T.affineIndependent t ht)
    hp hq hr hpq hrp.symm hrq.symm
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · exact Or.inr ((T.existsUnique_rightFace p q h).choose_spec.2 t ⟨ht, hp, hq, r, hr, hneg⟩)
  · exact Or.inl ((T.existsUnique_leftFace p q h).choose_spec.2 t ⟨ht, hp, hq, r, hr, hpos⟩)

private lemma sum_star_bij {M : Type*} [AddCommGroup M] (T : PlanarTriangulation)
    (p : T.vertices) (g : Finset R2 → M) (s : ℝ) (hs : s ≠ 0)
    (F : ∀ q : T.vertices, T.oneSkeleton.Adj p q → Finset R2)
    (opp : ∀ q : T.vertices, T.oneSkeleton.Adj p q → R2)
    (hmem : ∀ (q : T.vertices) (h : T.oneSkeleton.Adj p q), F q h ∈ T.faces)
    (htri : ∀ (q : T.vertices) (h : T.oneSkeleton.Adj p q), F q h = {(p : R2), (q : R2), opp q h})
    (hpos : ∀ (q : T.vertices) (h : T.oneSkeleton.Adj p q),
      0 < s * inner ℝ (rot90 ((q : R2) - p)) (opp q h - p))
    (huniq : ∀ (q : T.vertices) (h : T.oneSkeleton.Adj p q) t,
      t ∈ T.faces → (p : R2) ∈ t → (q : R2) ∈ t →
      (∃ r ∈ t, 0 < s * inner ℝ (rot90 ((q : R2) - p)) (r - p)) → t = F q h) :
    ∑ q : (T.finite_neighborSet p).toFinset, g (F q.1 ((Set.Finite.mem_toFinset _).mp q.2)) =
      ∑ t ∈ (T.finite_incidentFaces p).toFinset, g t := by
  refine Finset.sum_bij (fun q _ ↦ F q.1 ((Set.Finite.mem_toFinset _).mp q.2))
    (fun q _ ↦ by
      have hq := (Set.Finite.mem_toFinset _).mp q.2
      exact (Set.Finite.mem_toFinset _).mpr ⟨hmem q.1 hq, by rw [htri q.1 hq]; simp⟩)
    (fun q₁ _ q₂ _ heq ↦ by
      have h1 := (Set.Finite.mem_toFinset _).mp q₁.2
      have h2 := (Set.Finite.mem_toFinset _).mp q₂.2
      by_contra hne
      have hne' : (q₁.1 : R2) ≠ (q₂.1 : R2) := fun h ↦ hne (Subtype.ext (Subtype.ext h))
      have hq2_eq : (q₂.1 : R2) = opp q₁.1 h1 := by
        have hm : (q₂.1 : R2) ∈ F q₁.1 h1 := heq ▸ by rw [htri q₂.1 h2]; simp
        rw [htri q₁.1 h1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact False.elim (h2.1 (Subtype.ext h.symm))
        · exact False.elim (hne' h.symm)
        · exact h
      have hq1_eq : (q₁.1 : R2) = opp q₂.1 h2 := by
        have hm : (q₁.1 : R2) ∈ F q₂.1 h2 := heq.symm ▸ by rw [htri q₁.1 h1]; simp
        rw [htri q₂.1 h2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact False.elim (h1.1 (Subtype.ext h.symm))
        · exact False.elim (hne' h)
        · exact h
      have hp1 := hpos q₁.1 h1; have hp2 := hpos q₂.1 h2
      rw [← hq2_eq] at hp1; rw [← hq1_eq, inner_rot90_comm, mul_neg] at hp2; linarith)
    (fun t ht ↦ by
      rw [Set.Finite.mem_toFinset] at ht
      have hc : 1 < t.card := by rw [T.card_eq_three t ht.1]; omega
      obtain ⟨v₁, hv₁, hpv₁⟩ := Finset.exists_mem_ne hc (p : R2)
      obtain ⟨v₂, hv₂, hv₂p, hv₂v₁, _⟩ :=
        finset_card_three_third (T.card_eq_three t ht.1) ht.2 hv₁ hpv₁.symm
      have hdet := det_ne_zero_of_affineIndependent (T.affineIndependent t ht.1)
        ht.2 hv₁ hv₂ hpv₁.symm hv₂p.symm hv₂v₁.symm
      have h1 := T.mk_adj ht.1 ht.2 hv₁ hpv₁; have h2 := T.mk_adj ht.1 ht.2 hv₂ hv₂p
      rcases lt_or_gt_of_ne (mul_ne_zero hs hdet) with hneg | hpos'
      · refine ⟨⟨_, (Set.Finite.mem_toFinset _).mpr h2⟩, Finset.mem_univ _, ?_⟩
        exact (huniq _ h2 t ht.1 ht.2 hv₂
          ⟨v₁, hv₁, by rw [inner_rot90_comm, mul_neg]; linarith⟩).symm
      · exact ⟨⟨_, (Set.Finite.mem_toFinset _).mpr h1⟩, Finset.mem_univ _,
          (huniq _ h1 t ht.1 ht.2 hv₁ ⟨v₂, hv₂, hpos'⟩).symm⟩)
    (fun _ _ ↦ rfl)

/-- Vertex star telescoping: summing `g (leftFace p q) - g (rightFace p q)` over all neighbors `q`
of `p` vanishes because both `q ↦ leftFace p q` and `q ↦ rightFace p q` biject the neighbors of
`p` onto the faces incident to `p`. -/
theorem finsum_leftFace_sub_rightFace_eq_zero {M : Type*} [AddCommGroup M]
    (T : PlanarTriangulation) (p : T.vertices) (g : Finset (EuclideanSpace ℝ (Fin 2)) → M)
    [DecidablePred (T.oneSkeleton.Adj p)] :
    ∑ᶠ q : T.vertices, (if h : T.oneSkeleton.Adj p q then
      g (T.leftFace p q h) - g (T.rightFace p q h) else 0) = 0 := by
  classical
  let N := (T.finite_neighborSet p).toFinset
  have hsupp : Function.support (fun q : T.vertices ↦
      if h : T.oneSkeleton.Adj p q then g (T.leftFace p q h) - g (T.rightFace p q h) else 0) ⊆
      (N : Set T.vertices) := fun q hq ↦ by
    simp only [Function.mem_support] at hq
    by_cases hadj : T.oneSkeleton.Adj p q
    · simpa [N, SimpleGraph.mem_neighborSet] using hadj
    · exact False.elim (hq (dite_eq_right hadj))
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hsum_eq : ∑ q ∈ N, (if h : T.oneSkeleton.Adj p q then
        g (T.leftFace p q h) - g (T.rightFace p q h) else 0) =
      (∑ q : N, g (T.leftFace p q.1 ((Set.Finite.mem_toFinset _).mp q.2))) -
      (∑ q : N, g (T.rightFace p q.1 ((Set.Finite.mem_toFinset _).mp q.2))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_coe_sort N]
    exact Finset.sum_congr rfl fun q _ ↦ dite_eq_left ((Set.Finite.mem_toFinset _).mp q.2)
  rw [hsum_eq, sub_eq_zero]
  have hL := T.sum_star_bij p g 1 one_ne_zero (T.leftFace p) (T.leftOppVertex p)
    (T.leftFace_mem p) (T.leftFace_eq_triple p)
    (fun q h ↦ by simpa using T.inner_rot90_leftOppVertex_pos p q h)
    (fun q h t ht hp hq ⟨r, hr, hp'⟩ ↦
      (T.existsUnique_leftFace p q h).choose_spec.2 t ⟨ht, hp, hq, r, hr, by simpa using hp'⟩)
  have hR := T.sum_star_bij p g (-1) (by norm_num) (T.rightFace p) (T.rightOppVertex p)
    (T.rightFace_mem p) (T.rightFace_eq_triple p)
    (fun q h ↦ by linarith [T.inner_rot90_rightOppVertex_neg p q h])
    (fun q h t ht hp hq ⟨r, hr, hp'⟩ ↦
      (T.existsUnique_rightFace p q h).choose_spec.2 t ⟨ht, hp, hq, r, hr, by linarith⟩)
  rw [hL, hR]

/-! ### Section 4: Positive Barycentric Weights & Non-Collinearity of Vertex Stars -/

private lemma exists_ball_subset_star (T : PlanarTriangulation) (p : T.vertices) :
    ∃ ε > 0, Metric.ball (p : R2) ε ⊆
      ⋃ t ∈ {t ∈ T.faces | (p : R2) ∈ t}, convexHull ℝ (t : Set R2) := by
  let F_out : Set (Finset R2) := {t ∈ T.faces | (p : R2) ∉ t}
  have hclosed := T.isClosed_biUnion_convexHull (S := F_out) fun _ h ↦ h.1
  have hp_not : (p : R2) ∉ ⋃ t ∈ F_out, convexHull ℝ (t : Set R2) := by
    simp only [Set.mem_iUnion, exists_prop]
    rintro ⟨t, ⟨ht, hnot⟩, hpt⟩; exact hnot (T.mem_face_of_mem_convexHull_vertex ht hpt)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (p : R2) hp_not
  refine ⟨ε, hε, fun z hz ↦ ?_⟩
  obtain ⟨t, ht, hzt⟩ := T.exists_face_mem_convexHull z
  have hpt : (p : R2) ∈ t := by
    by_contra hnot; exact hball hz (Set.mem_biUnion ⟨ht, hnot⟩ hzt)
  exact Set.mem_biUnion ⟨ht, hpt⟩ hzt

private lemma exists_neighbor_inner_pos (T : PlanarTriangulation) (p : T.vertices)
    {v : R2} (hv : v ≠ 0) :
    ∃ q : T.vertices, T.oneSkeleton.Adj p q ∧ 0 < inner ℝ v ((q : R2) - p) := by
  obtain ⟨ε, hε, hball⟩ := T.exists_ball_subset_star p
  let δ : ℝ := ε / (2 * ‖v‖); have hδ : 0 < δ := by positivity
  let z : R2 := (p : R2) + δ • v
  have hz_ball : z ∈ Metric.ball (p : R2) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖z - p‖ = ε / 2 := by
      simp only [z, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le, δ]
      have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv; field_simp [hvn]
    linarith
  have hz_star := hball hz_ball; simp only [Set.mem_iUnion, exists_prop] at hz_star
  obtain ⟨t, ⟨ht, hpt⟩, hzt⟩ := hz_star
  obtain ⟨w, hw0, hw1, hwx⟩ := (Finset.mem_convexHull').mp hzt
  have hsum_pos : 0 < ∑ u ∈ t, w u * inner ℝ v (u - p) := by
    have hz_sub : z - p = ∑ u ∈ t, w u • (u - p) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hwx]
    have h1 : inner ℝ v (z - p) = ∑ u ∈ t, w u * inner ℝ v (u - p) := by
      rw [hz_sub, inner_sum]; simp_rw [inner_smul_right]
    rw [← h1]; simp only [z, add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq]
    have : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv); positivity
  have hex : ∃ u ∈ t, 0 < w u * inner ℝ v (u - p) := by
    by_contra hall; push Not at hall; linarith [Finset.sum_nonpos hall]
  obtain ⟨u, hut, hpos⟩ := hex
  have hup : u ≠ (p : R2) := by rintro rfl; simp at hpos
  have hinner_pos : 0 < inner ℝ v (u - p) := by
    by_contra hle
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (hw0 u hut) (not_lt.mp hle))) hpos
  exact ⟨_, T.mk_adj ht hpt hut hup, hinner_pos⟩

/-- Every vertex of `T` lies in the interior of the convex hull of its 1-skeleton neighbors. -/
theorem mem_interior_convexHull_neighbors (T : PlanarTriangulation) (p : T.vertices) :
    (p : EuclideanSpace ℝ (Fin 2)) ∈
      interior (convexHull ℝ ((↑) '' T.oneSkeleton.neighborSet p)) := by
  let S : Set R2 := (↑) '' T.oneSkeleton.neighborSet p
  have hp_mem : (p : R2) ∈ convexHull ℝ S := by
    by_contra hp_not
    obtain ⟨f, u, hfp, hfu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ S)
      (((T.finite_neighborSet p).image _).isClosed_convexHull ℝ) hp_not
    let v : R2 := (InnerProductSpace.toDual ℝ R2).symm f
    have hv_eq : ∀ z : R2, f z = inner ℝ v z := fun z ↦ by simp [v]
    have hv_ne : v ≠ 0 := by
      intro hv0; obtain ⟨t, ht, hpt⟩ := (T.mem_vertices_iff p).mp p.2
      have hc : 1 < t.card := by rw [T.card_eq_three t ht]; omega
      obtain ⟨w, hwt, hwp⟩ := Finset.exists_mem_ne hc (p : R2)
      have hfq := hfu w (subset_convexHull ℝ S ⟨_, T.mk_adj ht hpt hwt hwp, rfl⟩)
      rw [hv_eq, hv0, inner_zero_left] at hfp hfq; linarith
    obtain ⟨q, hq, hpos⟩ := T.exists_neighbor_inner_pos p (neg_ne_zero.mpr hv_ne)
    have hfq := hfu (q : R2) (subset_convexHull ℝ S ⟨q, hq, rfl⟩)
    rw [hv_eq] at hfp hfq; rw [inner_neg_left, inner_sub_right] at hpos; linarith
  obtain ⟨ε, hε, hball⟩ := T.exists_ball_subset_star p
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (p : R2) hε) (hball.trans ?_)
  refine Set.iUnion₂_subset fun t ⟨ht, hpt⟩ ↦
    convexHull_min (fun w hwt ↦ ?_) (convex_convexHull ℝ S)
  by_cases hwp : w = (p : R2)
  · exact hwp ▸ hp_mem
  · exact subset_convexHull ℝ S ⟨_, T.mk_adj ht hpt hwt hwp, rfl⟩

/-- The neighbors of a vertex in a planar triangulation can never all lie on a single line. -/
theorem not_collinear_neighbors (T : PlanarTriangulation) (p : T.vertices)
    (ν : EuclideanSpace ℝ (Fin 2)) (hν : ν ≠ 0) (t₀ : ℝ) :
    ¬ ∀ q, T.oneSkeleton.Adj p q → inner ℝ ν (q : EuclideanSpace ℝ (Fin 2)) = t₀ := by
  intro hall
  rcases le_or_gt (inner ℝ ν (p : R2)) t₀ with hle | hgt
  · obtain ⟨q, hq, hpos⟩ := T.exists_neighbor_inner_pos p (neg_ne_zero.mpr hν)
    rw [inner_neg_left, inner_sub_right, hall q hq] at hpos; linarith
  · obtain ⟨q, hq, hpos⟩ := T.exists_neighbor_inner_pos p hν
    rw [inner_sub_right, hall q hq] at hpos; linarith

/-- Every vertex of `T` can be written as a strictly positive convex combination of its 1-skeleton
neighbors. -/
theorem exists_pos_barycentric_weights (T : PlanarTriangulation) (p : T.vertices) :
    ∃ a : T.vertices → ℝ,
      (∀ q, T.oneSkeleton.Adj p q → 0 < a q) ∧
      (∀ q, ¬ T.oneSkeleton.Adj p q → a q = 0) ∧ (∑ᶠ q, a q = 1) ∧
      (∑ᶠ q, a q • (q : EuclideanSpace ℝ (Fin 2)) = (p : EuclideanSpace ℝ (Fin 2))) := by
  classical
  let N : Finset T.vertices := (T.finite_neighborSet p).toFinset
  have hN_ne : N.Nonempty := by
    obtain ⟨t, ht, hpt⟩ := (T.mem_vertices_iff p).mp p.2
    have hc : 1 < t.card := by rw [T.card_eq_three t ht]; omega
    obtain ⟨w, hwt, hwp⟩ := Finset.exists_mem_ne hc (p : R2)
    exact ⟨_, (Set.Finite.mem_toFinset _).mpr (T.mk_adj ht hpt hwt hwp)⟩
  have hk_pos : (0 : ℝ) < (N.card : ℝ) := Nat.cast_pos.mpr hN_ne.card_pos
  let c : R2 := ((1 : ℝ) / N.card) • ∑ q ∈ N, (q : R2)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (T.mem_interior_convexHull_neighbors p))
  let t : ℝ := min (1 / 2) (δ / (2 * (‖(p : R2) - c‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le : t ≤ 1 / 2 := min_le_left _ _
  have h1mt_pos : 0 < 1 - t := by linarith
  let y : R2 := (1 / (1 - t)) • ((p : R2) - t • c)
  have hy_ball : y ∈ Metric.ball (p : R2) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hy_sub : y - p = (t / (1 - t)) • ((p : R2) - c) := by
      have h1 : (1 / (1 - t)) - (1 : ℝ) = t / (1 - t) := by field_simp [h1mt_pos.ne']; ring
      calc y - (p : R2)
          = (1 / (1 - t)) • (p : R2) - (t / (1 - t)) • c - (1 : ℝ) • (p : R2) := by
            simp only [y, smul_sub, smul_smul, one_smul, one_div_mul_eq_div]
        _ = (1 / (1 - t) - 1) • (p : R2) - (t / (1 - t)) • c := by rw [sub_smul]; abel
        _ = (t / (1 - t)) • ((p : R2) - c) := by rw [h1, smul_sub]
    rw [hy_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hdiv : t / (1 - t) ≤ 2 * t := by rw [div_le_iff₀ h1mt_pos]; nlinarith
    have hden : 2 * (‖(p : R2) - c‖ + 1) ≠ 0 := by positivity
    have ht_le2 : t ≤ δ / (2 * (‖(p : R2) - c‖ + 1)) := min_le_right _ _
    calc (t / (1 - t)) * ‖(p : R2) - c‖ ≤ (2 * t) * ‖(p : R2) - c‖ := by gcongr
      _ ≤ (2 * (δ / (2 * (‖(p : R2) - c‖ + 1)))) * ‖(p : R2) - c‖ := by gcongr
      _ = δ * (‖(p : R2) - c‖ / (‖(p : R2) - c‖ + 1)) := by field_simp [hden]
      _ < δ * 1 := by gcongr; exact (div_lt_one (by positivity)).mpr (by linarith)
      _ = δ := mul_one _
  have hy_hull : y ∈ convexHull ℝ ((N.image Subtype.val : Finset R2) : Set R2) := by
    have heq : ((N.image Subtype.val : Finset R2) : Set R2) =
        (↑) '' T.oneSkeleton.neighborSet p := by ext z; simp [N]
    rw [heq]; exact hball hy_ball
  obtain ⟨w, hw0, hw1, hwy⟩ := (Finset.mem_convexHull').mp hy_hull
  have hw1' : ∑ q ∈ N, w (q : R2) = 1 := by
    simpa [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)] using hw1
  have hwy' : ∑ q ∈ N, w (q : R2) • (q : R2) = y := by
    simpa [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)] using hwy
  let a : T.vertices → ℝ :=
    fun q ↦ if q ∈ N then t / (N.card : ℝ) + (1 - t) * w (q : R2) else 0
  have hsupp : Function.support a ⊆ (N : Set T.vertices) := fun q hq ↦ by
    by_contra hnot; exact hq (ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h))
  refine ⟨a, fun q hq ↦ ?_, fun q hq ↦ ?_, ?_, ?_⟩
  · have hqN : q ∈ N := (Set.Finite.mem_toFinset _).mpr hq
    simp only [a, hqN, ↓reduceIte]
    nlinarith [hw0 (q : R2) (Finset.mem_image_of_mem _ hqN), div_pos ht_pos hk_pos]
  · simp [a, show q ∉ N from fun h ↦ hq ((Set.Finite.mem_toFinset _).mp h)]
  · rw [finsum_eq_sum_of_support_subset _ hsupp]
    have hs : ∑ q ∈ N, a q = ∑ q ∈ N, (t / (N.card : ℝ) + (1 - t) * w (q : R2)) :=
      Finset.sum_congr rfl fun q hq ↦ by simp [a, hq]
    rw [hs, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ hk_pos.ne', ← Finset.mul_sum, hw1', mul_one]; ring
  · rw [finsum_eq_sum_of_support_subset _ (fun q hq ↦ hsupp fun ha0 ↦ hq (by simp [ha0]))]
    have hs : ∑ q ∈ N, a q • (q : R2) =
        ∑ q ∈ N, (t / (N.card : ℝ) + (1 - t) * w (q : R2)) • (q : R2) :=
      Finset.sum_congr rfl fun q hq ↦ by simp [a, hq]
    rw [hs]; simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hwy']
    have hc_eq : (t / (N.card : ℝ)) • ∑ q ∈ N, (q : R2) = t • c := by
      simp only [c, smul_smul, div_eq_mul_inv, one_mul]
    rw [hc_eq]; simp only [y, smul_smul, mul_one_div_cancel h1mt_pos.ne', one_smul]; abel

/-! ### Section 5: Piecewise-Affine Interpolant -/

private lemma exists_faceAffineMap (T : PlanarTriangulation) (u : T.vertices → ℝ)
    {t : Finset R2} (ht : t ∈ T.faces) :
    ∃ A : R2 →ᵃ[ℝ] ℝ, Continuous A ∧
      ∀ v (hv : v ∈ t), A v = u ⟨v, (T.mem_vertices_iff v).mpr ⟨t, ht, hv⟩⟩ := by
  obtain ⟨p, q, r, hpq, hpr, hqr, ht_eq⟩ := Finset.card_eq_three.mp (T.card_eq_three t ht)
  have hpt : p ∈ t := ht_eq ▸ by simp
  have hqt : q ∈ t := ht_eq ▸ by simp
  have hrt : r ∈ t := ht_eq ▸ by simp
  have hdet := det_ne_zero_of_affineIndependent (T.affineIndependent t ht) hpt hqt hrt hpq hpr hqr
  let up := u ⟨p, (T.mem_vertices_iff p).mpr ⟨t, ht, hpt⟩⟩
  let uq := u ⟨q, (T.mem_vertices_iff q).mpr ⟨t, ht, hqt⟩⟩
  let ur := u ⟨r, (T.mem_vertices_iff r).mpr ⟨t, ht, hrt⟩⟩
  refine ⟨triAffineMap p q r up uq ur, continuous_triAffineMap p q r up uq ur, fun v hv ↦ ?_⟩
  have hverts := triAffineMap_vertices hdet up uq ur
  rw [ht_eq] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> [exact hverts.1; exact hverts.2.1; exact hverts.2.2]

private noncomputable def faceAffineMap (T : PlanarTriangulation) (u : T.vertices → ℝ)
    {t : Finset R2} (ht : t ∈ T.faces) : R2 →ᵃ[ℝ] ℝ :=
  (T.exists_faceAffineMap u ht).choose

private lemma continuous_faceAffineMap (T : PlanarTriangulation) (u : T.vertices → ℝ)
    {t : Finset R2} (ht : t ∈ T.faces) : Continuous (T.faceAffineMap u ht) :=
  (T.exists_faceAffineMap u ht).choose_spec.1

private lemma faceAffineMap_vertex (T : PlanarTriangulation) (u : T.vertices → ℝ)
    {t : Finset R2} (ht : t ∈ T.faces) {v : R2} (hv : v ∈ t) :
    T.faceAffineMap u ht v = u ⟨v, (T.mem_vertices_iff v).mpr ⟨t, ht, hv⟩⟩ :=
  (T.exists_faceAffineMap u ht).choose_spec.2 v hv

private lemma faceAffineMap_eq_on_inter (T : PlanarTriangulation) (u : T.vertices → ℝ)
    {t₁ t₂ : Finset R2} (ht₁ : t₁ ∈ T.faces) (ht₂ : t₂ ∈ T.faces) {x : R2}
    (hx₁ : x ∈ convexHull ℝ (t₁ : Set R2)) (hx₂ : x ∈ convexHull ℝ (t₂ : Set R2)) :
    T.faceAffineMap u ht₁ x = T.faceAffineMap u ht₂ x := by
  have hinter : x ∈ convexHull ℝ ((t₁ ∩ t₂ : Finset R2) : Set R2) := by
    rw [← T.inter_convexHull t₁ ht₁ t₂ ht₂]; exact ⟨hx₁, hx₂⟩
  obtain ⟨w, _, hw1, rfl⟩ := (Finset.mem_convexHull').mp hinter
  rw [affineMap_apply_convexComb _ hw1, affineMap_apply_convexComb _ hw1]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Finset.mem_inter] at hv
  rw [T.faceAffineMap_vertex u ht₁ hv.1, T.faceAffineMap_vertex u ht₂ hv.2]

/-- The continuous piecewise-affine interpolant of a vertex function `u : T.vertices → ℝ` on
`ℝ²`, agreeing with `u` at every vertex and affine on every closed triangle of `T`. -/
noncomputable def piecewiseAffine (T : PlanarTriangulation) (u : T.vertices → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Classical.choose (show ∃ y : ℝ,
      ∀ (t : Finset (EuclideanSpace ℝ (Fin 2))) (ht : t ∈ T.faces)
        (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ),
        (∀ v (hv : v ∈ t), A v = u ⟨v, (T.mem_vertices_iff v).mpr ⟨t, ht, hv⟩⟩) →
        x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) → y = A x by
    obtain ⟨t₀, ht₀, hxt₀⟩ := T.exists_face_mem_convexHull x
    refine ⟨T.faceAffineMap u ht₀ x, fun t ht A hA hxt ↦ ?_⟩
    rw [T.faceAffineMap_eq_on_inter u ht₀ ht hxt₀ hxt]
    obtain ⟨w, _, hw1, rfl⟩ := (Finset.mem_convexHull').mp hxt
    rw [affineMap_apply_convexComb _ hw1, affineMap_apply_convexComb A hw1]
    exact Finset.sum_congr rfl fun v hv ↦ by rw [T.faceAffineMap_vertex u ht hv, hA v hv])

private lemma piecewiseAffine_eq_faceAffineMap (T : PlanarTriangulation) (u : T.vertices → ℝ)
    {t : Finset R2} (ht : t ∈ T.faces) {x : R2} (hx : x ∈ convexHull ℝ (t : Set R2)) :
    T.piecewiseAffine u x = T.faceAffineMap u ht x :=
  (Classical.choose_spec (p := fun y : ℝ ↦
      ∀ (t : Finset R2) (ht : t ∈ T.faces) (A : R2 →ᵃ[ℝ] ℝ),
        (∀ v (hv : v ∈ t), A v = u ⟨v, (T.mem_vertices_iff v).mpr ⟨t, ht, hv⟩⟩) →
        x ∈ convexHull ℝ (t : Set R2) → y = A x) _) t ht (T.faceAffineMap u ht)
    (fun _ hv ↦ T.faceAffineMap_vertex u ht hv) hx

@[simp]
theorem piecewiseAffine_vertex (T : PlanarTriangulation) (u : T.vertices → ℝ) (p : T.vertices) :
    T.piecewiseAffine u p = u p := by
  obtain ⟨t, ht, hpt⟩ := (T.mem_vertices_iff p).mp p.2
  rw [T.piecewiseAffine_eq_faceAffineMap u ht (subset_convexHull ℝ (t : Set R2) hpt),
    T.faceAffineMap_vertex u ht hpt]

/-- On every closed triangle `t` of `T`, `T.piecewiseAffine u` agrees with an affine map
`ℝ² →ᵃ[ℝ] ℝ`. -/
theorem exists_affineMap_eqOn_face (T : PlanarTriangulation) (u : T.vertices → ℝ)
    {t : Finset (EuclideanSpace ℝ (Fin 2))} (ht : t ∈ T.faces) :
    ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ,
      Set.EqOn (T.piecewiseAffine u) A (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨T.faceAffineMap u ht, fun _ hx ↦ T.piecewiseAffine_eq_faceAffineMap u ht hx⟩

/-- The piecewise-affine interpolant of any vertex function is continuous on `ℝ²`. -/
theorem continuous_piecewiseAffine (T : PlanarTriangulation) (u : T.vertices → ℝ) :
    Continuous (T.piecewiseAffine u) := by
  rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]; intro ε hε
  let F_x : Set (Finset R2) := {t ∈ T.faces | x ∈ convexHull ℝ (t : Set R2)}
  let F_out : Set (Finset R2) := {t ∈ T.faces | x ∉ convexHull ℝ (t : Set R2)}
  have hFx_fin : F_x.Finite := (T.locallyFinite {x} Bornology.isBounded_singleton).subset
    fun t ⟨ht, hxt⟩ ↦ ⟨ht, ⟨x, hxt, Set.mem_singleton x⟩⟩
  have hclosed := T.isClosed_biUnion_convexHull (S := F_out) fun _ h ↦ h.1
  have hx_not : x ∉ ⋃ t ∈ F_out, convexHull ℝ (t : Set R2) := by
    simp only [Set.mem_iUnion, exists_prop]; rintro ⟨_, ⟨_, hnot⟩, hxt⟩; exact hnot hxt
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl x hx_not
  have hcont : ∀ t : Finset R2, ∃ δ > 0, ∀ (ht : t ∈ T.faces) y, dist y x < δ →
      dist (T.faceAffineMap u ht y) (T.faceAffineMap u ht x) < ε := fun t ↦ by
    by_cases ht : t ∈ T.faces
    · obtain ⟨δ, hδ, h⟩ :=
        Metric.continuousAt_iff.mp (T.continuous_faceAffineMap u ht).continuousAt ε hε
      exact ⟨δ, hδ, fun _ y hy ↦ h hy⟩
    · exact ⟨1, zero_lt_one, fun ht' ↦ False.elim (ht ht')⟩
  choose δf hδf_pos hδf using hcont
  classical
  let s : Finset (Finset R2) := hFx_fin.toFinset
  have hs_ne : s.Nonempty := by
    obtain ⟨t, ht, hxt⟩ := T.exists_face_mem_convexHull x
    exact ⟨t, (Set.Finite.mem_toFinset _).mpr ⟨ht, hxt⟩⟩
  let δ : ℝ := s.inf' hs_ne (fun t ↦ min δ₀ (δf t))
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun t _ ↦ lt_min hδ₀ (hδf_pos t)
  refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
  obtain ⟨t₀, ht₀⟩ := hs_ne
  have hy_not_out : y ∉ ⋃ t ∈ F_out, convexHull ℝ (t : Set R2) :=
    hball₀ (lt_of_lt_of_le hy ((Finset.inf'_le _ ht₀).trans (min_le_left _ _)))
  obtain ⟨t, ht, hyt⟩ := T.exists_face_mem_convexHull y
  have hxt : x ∈ convexHull ℝ (t : Set R2) := by
    by_contra hnot; exact hy_not_out (Set.mem_biUnion ⟨ht, hnot⟩ hyt)
  have ht_s : t ∈ s := (Set.Finite.mem_toFinset _).mpr ⟨ht, hxt⟩
  have hle : δ ≤ δf t := (Finset.inf'_le _ ht_s).trans (min_le_right _ _)
  rw [T.piecewiseAffine_eq_faceAffineMap u ht hyt, T.piecewiseAffine_eq_faceAffineMap u ht hxt]
  exact hδf t ht y (lt_of_lt_of_le hy hle)

/-- Subtracting a global affine map from vertex values subtracts the same affine map from the
piecewise-affine interpolant. -/
theorem piecewiseAffine_sub_affineMap (T : PlanarTriangulation) (u : T.vertices → ℝ)
    (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    T.piecewiseAffine (fun p ↦ u p - A p) x = T.piecewiseAffine u x - A x := by
  obtain ⟨t, ht, hxt⟩ := T.exists_face_mem_convexHull x
  rw [T.piecewiseAffine_eq_faceAffineMap _ ht hxt, T.piecewiseAffine_eq_faceAffineMap u ht hxt]
  obtain ⟨w, _, hw1, rfl⟩ := (Finset.mem_convexHull').mp hxt
  rw [affineMap_apply_convexComb _ hw1, affineMap_apply_convexComb _ hw1,
    affineMap_apply_convexComb A hw1, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v hv ↦ by
    rw [T.faceAffineMap_vertex _ ht hv, T.faceAffineMap_vertex u ht hv]; ring

/-- Negating vertex values negates the piecewise-affine interpolant. -/
theorem piecewiseAffine_neg (T : PlanarTriangulation) (u : T.vertices → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    T.piecewiseAffine (-u) x = -T.piecewiseAffine u x := by
  obtain ⟨t, ht, hxt⟩ := T.exists_face_mem_convexHull x
  rw [T.piecewiseAffine_eq_faceAffineMap _ ht hxt, T.piecewiseAffine_eq_faceAffineMap u ht hxt]
  obtain ⟨w, _, hw1, rfl⟩ := (Finset.mem_convexHull').mp hxt
  rw [affineMap_apply_convexComb _ hw1, affineMap_apply_convexComb _ hw1,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun v hv ↦ by
    rw [T.faceAffineMap_vertex _ ht hv, T.faceAffineMap_vertex u ht hv]; simp

/-- Constant vertex values produce the constant piecewise-affine interpolant. -/
@[simp]
theorem piecewiseAffine_const (T : PlanarTriangulation) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    T.piecewiseAffine (fun _ ↦ c) x = c := by
  obtain ⟨t, ht, hxt⟩ := T.exists_face_mem_convexHull x
  rw [T.piecewiseAffine_eq_faceAffineMap _ ht hxt]
  obtain ⟨w, _, hw1, rfl⟩ := (Finset.mem_convexHull').mp hxt
  rw [affineMap_apply_convexComb _ hw1]
  have hsum : ∑ v ∈ t, w v * T.faceAffineMap (fun _ ↦ c) ht v = ∑ v ∈ t, w v * c :=
    Finset.sum_congr rfl fun v hv ↦ by rw [T.faceAffineMap_vertex _ ht hv]
  rw [hsum, ← Finset.sum_mul, hw1, one_mul]

/-- Adding two vertex functions adds their piecewise-affine interpolants. -/
theorem piecewiseAffine_add (T : PlanarTriangulation) (u v : T.vertices → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    T.piecewiseAffine (u + v) x = T.piecewiseAffine u x + T.piecewiseAffine v x := by
  obtain ⟨t, ht, hxt⟩ := T.exists_face_mem_convexHull x
  rw [T.piecewiseAffine_eq_faceAffineMap _ ht hxt,
    T.piecewiseAffine_eq_faceAffineMap u ht hxt,
    T.piecewiseAffine_eq_faceAffineMap v ht hxt]
  obtain ⟨w, _, hw1, rfl⟩ := (Finset.mem_convexHull').mp hxt
  rw [affineMap_apply_convexComb _ hw1, affineMap_apply_convexComb _ hw1,
    affineMap_apply_convexComb _ hw1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [T.faceAffineMap_vertex _ ht hp, T.faceAffineMap_vertex u ht hp,
      T.faceAffineMap_vertex v ht hp]
    simp [mul_add]

/-- Segment maximum principle: from every point `z ∈ ℝ²` there is a vertex `p` of a triangle
containing `z` such that `piecewiseAffine u z ≤ u p` and `piecewiseAffine u` stays at least
`piecewiseAffine u z` along the entire segment `[z, p]`. -/
theorem exists_vertex_ge_and_segment_ge (T : PlanarTriangulation) (u : T.vertices → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ p : T.vertices, T.piecewiseAffine u z ≤ u p ∧
      ∀ y ∈ segment ℝ z (p : EuclideanSpace ℝ (Fin 2)),
        T.piecewiseAffine u z ≤ T.piecewiseAffine u y := by
  obtain ⟨t, ht, hzt⟩ := T.exists_face_mem_convexHull z
  have ht_ne : t.Nonempty := Finset.card_pos.mp (by rw [T.card_eq_three t ht]; omega)
  obtain ⟨v, hvt, hv_max⟩ := t.exists_max_image (T.faceAffineMap u ht) ht_ne
  let p : T.vertices := ⟨v, (T.mem_vertices_iff v).mpr ⟨t, ht, hvt⟩⟩
  have hle : T.piecewiseAffine u z ≤ u p := by
    rw [T.piecewiseAffine_eq_faceAffineMap u ht hzt, ← T.faceAffineMap_vertex u ht hvt]
    obtain ⟨w, hw0, hw1, rfl⟩ := (Finset.mem_convexHull').mp hzt
    rw [affineMap_apply_convexComb _ hw1]
    calc ∑ q ∈ t, w q * T.faceAffineMap u ht q
        ≤ ∑ q ∈ t, w q * T.faceAffineMap u ht v :=
          Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left (hv_max q hq) (hw0 q hq)
      _ = T.faceAffineMap u ht v := by rw [← Finset.sum_mul, hw1, one_mul]
  refine ⟨p, hle, fun y ⟨a, b, ha, hb, hab, hy⟩ ↦ ?_⟩; subst hy
  have hy_hull : a • z + b • (p : R2) ∈ convexHull ℝ (t : Set R2) :=
    (convex_convexHull ℝ (t : Set R2)) hzt (subset_convexHull ℝ (t : Set R2) hvt) ha hb hab
  rw [T.piecewiseAffine_eq_faceAffineMap u ht hy_hull,
    affineMap_apply_two (T.faceAffineMap u ht) hab z p,
    ← T.piecewiseAffine_eq_faceAffineMap u ht hzt, T.faceAffineMap_vertex u ht hvt]
  change T.piecewiseAffine u z ≤ a * T.piecewiseAffine u z + b * u p
  calc T.piecewiseAffine u z = (a + b) * T.piecewiseAffine u z := by rw [hab, one_mul]
    _ = a * T.piecewiseAffine u z + b * T.piecewiseAffine u z := by ring
    _ ≤ a * T.piecewiseAffine u z + b * u p := by gcongr

/-- If `u` has bounded range on the vertices of `T`, then `T.piecewiseAffine u` has bounded range
on `ℝ²`. -/
theorem isBounded_range_piecewiseAffine_of_isBounded_range (T : PlanarTriangulation)
    {u : T.vertices → ℝ} (hu : Bornology.IsBounded (Set.range u)) :
    Bornology.IsBounded (Set.range (T.piecewiseAffine u)) := by
  obtain ⟨C, hC⟩ := hu.subset_closedBall (0 : ℝ)
  have hC' : ∀ p : T.vertices, |u p| ≤ C := fun p ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hC ⟨p, rfl⟩
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  obtain ⟨t, ht, hxt⟩ := T.exists_face_mem_convexHull x
  rw [T.piecewiseAffine_eq_faceAffineMap u ht hxt]
  obtain ⟨w, hw0, hw1, rfl⟩ := (Finset.mem_convexHull').mp hxt
  rw [affineMap_apply_convexComb _ hw1]
  calc |∑ v ∈ t, w v * T.faceAffineMap u ht v|
      ≤ ∑ v ∈ t, |w v * T.faceAffineMap u ht v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ t, w v * C := Finset.sum_le_sum fun v hv ↦ by
        rw [abs_mul, abs_of_nonneg (hw0 v hv), T.faceAffineMap_vertex u ht hv]
        exact mul_le_mul_of_nonneg_left (hC' _) (hw0 v hv)
    _ = C := by rw [← Finset.sum_mul, hw1, one_mul]

/-- Along any edge of the 1-skeleton of `T`, `T.piecewiseAffine u` interpolates linearly between
the endpoint values. -/
theorem piecewiseAffine_affine_on_edge (T : PlanarTriangulation) (u : T.vertices → ℝ)
    {p q : T.vertices} (h : T.oneSkeleton.Adj p q) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    T.piecewiseAffine u ((1 - s) • (p : EuclideanSpace ℝ (Fin 2)) +
      s • (q : EuclideanSpace ℝ (Fin 2))) = (1 - s) * u p + s * u q := by
  obtain ⟨_, t, ht, hpt, hqt⟩ := h
  have hz : (1 - s) • (p : R2) + s • (q : R2) ∈ convexHull ℝ (t : Set R2) :=
    (convex_convexHull ℝ (t : Set R2)) (subset_convexHull ℝ (t : Set R2) hpt)
      (subset_convexHull ℝ (t : Set R2) hqt) (by linarith) hs0 (by ring)
  rw [T.piecewiseAffine_eq_faceAffineMap u ht hz,
    affineMap_apply_two (T.faceAffineMap u ht) (by ring) p q,
    T.faceAffineMap_vertex u ht hpt, T.faceAffineMap_vertex u ht hqt]

/-- If `T` has uniformly bounded edge lengths and `u` has sublinear growth on `T.vertices`, then
its piecewise-affine interpolant `T.piecewiseAffine u` has sublinear growth on `ℝ²`. -/
theorem piecewiseAffine_sublinear_of_boundedEdges (T : PlanarTriangulation)
    (u : T.vertices → ℝ) {D : ℝ}
    (hD : ∀ p q : T.vertices, T.oneSkeleton.Adj p q →
      dist (p : EuclideanSpace ℝ (Fin 2)) q ≤ D)
    (hu : ∀ ε > 0, ∃ R : ℝ, ∀ p : T.vertices,
      R ≤ ‖(p : EuclideanSpace ℝ (Fin 2))‖ → |u p| ≤ ε * ‖(p : EuclideanSpace ℝ (Fin 2))‖) :
    ∀ ε > 0, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), R ≤ ‖x‖ →
      |T.piecewiseAffine u x| ≤ ε * ‖x‖ := by
  have hD_nonneg : 0 ≤ D := by
    obtain ⟨t, ht, _⟩ := T.exists_face_mem_convexHull 0
    have hc : 1 < t.card := by rw [T.card_eq_three t ht]; omega
    obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp hc
    let p₁ : T.vertices := ⟨v₁, (T.mem_vertices_iff v₁).mpr ⟨t, ht, hv₁⟩⟩
    exact dist_nonneg.trans (hD p₁ _ (T.mk_adj ht hv₁ hv₂ hne.symm))
  intro ε hε; obtain ⟨R₁, hR₁⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨max (max R₁ 0 + D) (2 * D + 1), fun x hx ↦ ?_⟩
  have hx1 : max R₁ 0 + D ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hx2 : 2 * D + 1 ≤ ‖x‖ := (le_max_right _ _).trans hx
  obtain ⟨t, ht, hxt⟩ := T.exists_face_mem_convexHull x
  rw [T.piecewiseAffine_eq_faceAffineMap u ht hxt]
  obtain ⟨w, hw0, hw1, rfl⟩ := (Finset.mem_convexHull').mp hxt
  rw [affineMap_apply_convexComb _ hw1]
  let z : R2 := ∑ v' ∈ t, w v' • v'
  calc |∑ v ∈ t, w v * T.faceAffineMap u ht v|
      ≤ ∑ v ∈ t, |w v * T.faceAffineMap u ht v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ t, w v * (ε * ‖z‖) := Finset.sum_le_sum fun v hv ↦ by
        rw [abs_mul, abs_of_nonneg (hw0 v hv), T.faceAffineMap_vertex u ht hv]
        refine mul_le_mul_of_nonneg_left ?_ (hw0 v hv)
        let pv : T.vertices := ⟨v, (T.mem_vertices_iff v).mpr ⟨t, ht, hv⟩⟩
        have hdist : ‖z - v‖ ≤ D := by
          have hsub : z - v = ∑ v' ∈ t, w v' • (v' - v) := by
            simp_rw [z, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
          rw [hsub]
          calc ‖∑ v' ∈ t, w v' • (v' - v)‖
              ≤ ∑ v' ∈ t, ‖w v' • (v' - v)‖ := norm_sum_le _ _
            _ ≤ ∑ v' ∈ t, w v' * D := Finset.sum_le_sum fun v' hv' ↦ by
                rw [norm_smul, Real.norm_of_nonneg (hw0 v' hv')]
                refine mul_le_mul_of_nonneg_left ?_ (hw0 v' hv')
                by_cases hvv' : v' = v
                · simpa [hvv'] using hD_nonneg
                · have hd := hD pv _ (T.mk_adj ht hv hv' hvv')
                  simpa [pv, dist_eq_norm, norm_sub_rev] using hd
            _ = D := by rw [← Finset.sum_mul, hw1, one_mul]
        have htri1 : ‖z‖ ≤ ‖z - v‖ + ‖v‖ := by simpa using norm_add_le (z - v) v
        have htri2 : ‖v‖ ≤ ‖z‖ + ‖z - v‖ := by simpa using norm_sub_le z (z - v)
        calc |u pv| ≤ (ε / 2) * ‖v‖ := hR₁ pv (by linarith [le_max_left R₁ 0])
          _ ≤ (ε / 2) * (2 * ‖z‖) := by gcongr; linarith
          _ = ε * ‖z‖ := by ring
    _ = ε * ‖z‖ := by rw [← Finset.sum_mul, hw1, one_mul]

end PlanarTriangulation

end PaperLib.EuclideanGeometry
