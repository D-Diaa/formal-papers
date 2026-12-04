module

public import PaperLib.Geometry.Hyperbolic.KleinBall
public import PaperLib.Geometry.Hyperbolic.LambertQuad
public import PaperLib.Geometry.Hyperbolic.Trigonometry.SecondLaw
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import PaperLib.Geometry.Euclidean.PlanarTriangulation.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Locally Finite Geometric Triangulations of the Beltrami–Klein Hyperbolic Disk

Foundational theory of locally finite geometric triangulations of the Beltrami–Klein disk
`Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`: `HyperbolicTriangulation`, `vertices`,
`kleinPoint`, `hyperboloidPoint`, `oneSkeleton`, `hyperbolicEdgeLength`, `hyperbolicInteriorAngle`,
Euclidean-to-hyperbolic boundedness, vertex infinitude, 1-skeleton connectedness, open star
neighborhoods, unique left/right faces along directed edges, single-orbit cyclic vertex links
(`nextNeighbor`), and hyperbolic trigonometric edge bounds
(`cosh_hyperbolicEdgeLength_le_of_angle_ge`). All results are proved under standard Lean axioms.

## Main declarations

* `HyperbolicGeometry.isBounded_kleinBall_of_subset_closedBall`,
  `HyperbolicGeometry.HyperbolicTriangulation`
* `HyperbolicGeometry.HyperbolicTriangulation.{vertices, kleinPoint, hyperboloidPoint,
  oneSkeleton, hyperbolicEdgeLength, hyperbolicInteriorAngle, finite_faces_inter_closedBall,
  finite_vertices_inter_of_isBounded, finite_vertices_inter_closedBall, finite_incidentFaces,
  finite_neighborSet, nonempty_vertices, nontrivial_vertices, infinite_vertices,
  connected_oneSkeleton, exists_ball_subset_star, existsUnique_leftFace, existsUnique_rightFace,
  leftFace, rightFace, leftOppVertex, rightOppVertex, eq_leftFace_or_rightFace, nextNeighbor,
  bijective_nextNeighbor, adj_nextNeighbor, nextNeighbor_nextNeighbor, single_orbit_nextNeighbor,
  cosh_hyperbolicEdgeLength_le_of_angle_ge}`
-/

public section

namespace HyperbolicGeometry

open Set
open PaperLib.EuclideanGeometry
  (rot90 rot90_apply_zero rot90_apply_one inner_rot90_eq_det inner_rot90_self inner_rot90_comm)
open TauCeti (hyperboloid)
open PaperLib.Geometry.Hyperbolic
open TauCeti.Hyperboloid (hyperboloidDist hyperboloidAngle IsNoncollinearTriple)
open PaperLib.Geometry.Hyperbolic
open scoped InnerProductSpace

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private lemma e2_ext {x y : E₂} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma unit_e0_norm : ‖(WithLp.toLp 2 ![1, 0] : E₂)‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]

/-! ### Section 1: Euclidean-to-Beltrami–Klein Boundedness & Triangulation Structure -/

/-- Any Euclidean closed ball contained in `Metric.ball (0 : E₂) 1` pulls back to a bounded
subset of `PaperLib.Geometry.Hyperbolic.KleinBall (EuclideanSpace ℝ (Fin 2))`. -/
theorem isBounded_kleinBall_of_subset_closedBall
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hsub : Metric.closedBall c r ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Bornology.IsBounded
      {u : PaperLib.Geometry.Hyperbolic.KleinBall (EuclideanSpace ℝ (Fin 2)) |
        u.toBall.1 ∈ Metric.closedBall c r} := by
  by_cases hr : r < 0
  · rw [Metric.closedBall_eq_empty.mpr hr]
    simpa only [mem_empty_iff_false, Set.ofPred_false] using Bornology.isBounded_empty
  have hr0 : 0 ≤ r := not_lt.mp hr
  have hnorm_add : ‖c‖ + r < 1 := by
    by_cases hc : c = 0
    · subst hc
      have hw : r • (WithLp.toLp 2 ![1, 0] : E₂) ∈ Metric.closedBall (0 : E₂) r := by
        simp [Metric.mem_closedBall, norm_smul, Real.norm_of_nonneg hr0, unit_e0_norm]
      simpa [norm_smul, Real.norm_of_nonneg hr0, unit_e0_norm] using mem_ball_zero_iff.mp (hsub hw)
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hw : (1 + r / ‖c‖) • c ∈ Metric.closedBall c r := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg (div_nonneg hr0 hc_pos.le), div_mul_cancel₀ _ hc_pos.ne']
      have hw_ball := mem_ball_zero_iff.mp (hsub hw)
      rwa [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
        div_mul_cancel₀ _ hc_pos.ne'] at hw_ball
  let R := ‖c‖ + r
  have hsR_pos : 0 < Real.sqrt (1 - R ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [add_nonneg (norm_nonneg c) hr0])
  have hinv_ge : 1 ≤ (Real.sqrt (1 - R ^ 2))⁻¹ :=
    (one_le_inv₀ hsR_pos).mpr (Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg R]))
  refine (Metric.isBounded_iff_subset_closedBall KleinBall.origin).mpr
    ⟨Real.arcosh (Real.sqrt (1 - R ^ 2))⁻¹, fun u hu ↦ ?_⟩
  have hdist : ‖u.toBall.1 - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have hu_norm : ‖u.toBall.1‖ ≤ R := by
    have htr := norm_add_le (u.toBall.1 - c) c; rw [sub_add_cancel] at htr; linarith
  have hcosh_le : Real.cosh (dist u KleinBall.origin) ≤
      Real.cosh (Real.arcosh (Real.sqrt (1 - R ^ 2))⁻¹) := by
    rw [KleinBall.cosh_dist, Real.cosh_arcosh hinv_ge]
    simp only [KleinBall.val_origin, inner_zero_right, sub_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one, one_div]
    exact inv_anti₀ hsR_pos (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg u.toBall.1]))
  have hle := Real.cosh_le_cosh.mp hcosh_le
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (Real.arcosh_nonneg hinv_ge)] at hle
  rwa [Metric.mem_closedBall]

/-- A locally finite geometric triangulation of the Beltrami–Klein hyperbolic disk
`Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
@[ext]
structure HyperbolicTriangulation where
  /-- The set of triangles, each represented by its 3-element vertex `Finset`. -/
  faces : Set (Finset (EuclideanSpace ℝ (Fin 2)))
  /-- Every triangle has exactly three vertices. -/
  card_eq_three : ∀ t ∈ faces, t.card = 3
  /-- Every vertex of every triangle lies in the open Beltrami–Klein unit disk. -/
  vertices_mem_ball : ∀ t ∈ faces, ∀ v ∈ t, v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  /-- The vertices of every triangle are affinely independent (nondegenerate). -/
  affineIndependent : ∀ t ∈ faces,
    AffineIndependent ℝ (fun v : t ↦ (v : EuclideanSpace ℝ (Fin 2)))
  /-- The closed Euclidean triangles cover the entire open unit disk. -/
  iUnion_convexHull : ⋃ t ∈ faces, convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) =
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  /-- Any two triangles meet along the convex hull of their shared vertices. -/
  inter_convexHull : ∀ t₁ ∈ faces, ∀ t₂ ∈ faces,
    convexHull ℝ (t₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
      convexHull ℝ (t₂ : Set (EuclideanSpace ℝ (Fin 2))) =
    convexHull ℝ
      ((t₁ ∩ t₂ : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))
  /-- Every bounded subset of `KleinBall (EuclideanSpace ℝ (Fin 2))` meets finitely
  many triangles. -/
  locallyFinite : ∀ K : Set (PaperLib.Geometry.Hyperbolic.KleinBall (EuclideanSpace ℝ (Fin 2))),
    Bornology.IsBounded K →
    {t ∈ faces | (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) ∩
      ((fun u : KleinBall (EuclideanSpace ℝ (Fin 2)) ↦ u.toBall.1) '' K)).Nonempty}.Finite

namespace HyperbolicTriangulation

section TriangleHelpers

private lemma inner_rot90_swap_base (p q r : E₂) :
    inner ℝ (rot90 (p - q)) (r - q) = -inner ℝ (rot90 (q - p)) (r - p) := by
  rw [inner_rot90_eq_det, inner_rot90_eq_det]; simp only [PiLp.sub_apply]; ring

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
  obtain ⟨k, hk0⟩ : ∃ k : Fin 2, (q - p) k ≠ 0 := by
    by_contra hall; push Not at hall; exact sub_ne_zero.mpr hpq.symm (e2_ext (hall 0) (hall 1))
  have hcomb : (r - p) k • (q - p) + (-(q - p) k) • (r - p) = 0 := by
    have hk01 : k = 0 ∨ k = 1 := by omega
    apply e2_ext <;> rcases hk01 with rfl | rfl <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; linarith
  classical
  let g : {v : t // v ≠ ⟨p, hp⟩} → ℝ :=
    fun i ↦ if i = iq then (r - p) k else if i = ir then -(q - p) k else 0
  have hzero := linearIndependent_iff'.mp hlin ({iq, ir} : Finset _) g (by
    rw [Finset.sum_pair hiqr]; simpa [g, hiqr.symm, vsub_eq_sub, iq, ir] using hcomb)
  exact hk0 (neg_eq_zero.mp (by
    simpa [g, hiqr.symm] using hzero ir (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))

private lemma pos_det_of_mem_convexHull_triple {p q r x : E₂}
    (hx : x ∈ convexHull ℝ (({p, q, r} : Finset E₂) : Set E₂))
    (hpos : 0 < inner ℝ (rot90 (q - p)) (x - p)) :
    0 < inner ℝ (rot90 (q - p)) (r - p) := by
  obtain ⟨w, hw0, hw1, hwx⟩ := (Finset.mem_convexHull').mp hx
  have hsub : x - p = ∑ y ∈ ({p, q, r} : Finset E₂), w y • (y - p) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hwx]
  rw [hsub, inner_sum] at hpos; by_contra hle; push Not at hle
  have hsum_le : ∑ y ∈ ({p, q, r} : Finset E₂),
      inner ℝ (rot90 (q - p)) (w y • (y - p)) ≤ 0 := Finset.sum_nonpos fun y hy ↦ by
    rw [inner_smul_right]; refine mul_nonpos_of_nonneg_of_nonpos (hw0 y hy) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [sub_self, inner_zero_right]
    · rw [inner_rot90_self]
    · exact hle
  linarith

private lemma combo3_mem_convexHull {p q r : E₂} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : a + b + c = 1) :
    a • p + b • q + c • r ∈ convexHull ℝ (({p, q, r} : Finset E₂) : Set E₂) := by
  have hs : ∀ x ∈ ({p, q, r} : Finset E₂),
      x ∈ convexHull ℝ (({p, q, r} : Finset E₂) : Set E₂) := fun _ hx ↦ subset_convexHull ℝ _ hx
  rcases eq_or_lt_of_le (by linarith : c ≤ 1) with rfl | hc1
  · simpa [show a = 0 by linarith, show b = 0 by linarith] using hs r (by simp)
  have hd : 0 < 1 - c := sub_pos.mpr hc1
  have hpq := (convex_convexHull ℝ _) (hs p (by simp)) (hs q (by simp)) (div_nonneg ha hd.le)
    (div_nonneg hb hd.le) (by rw [← add_div, div_eq_one_iff_eq hd.ne']; linarith)
  have hcomb := (convex_convexHull ℝ _) hpq (hs r (by simp)) hd.le hc (by linarith)
  rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hd.ne',
    mul_div_cancel₀ _ hd.ne'] at hcomb

private lemma exists_pos_midpoint_add_mem_convexHull {p q r : E₂}
    (hpos : 0 < inner ℝ (rot90 (q - p)) (r - p)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) + ε • rot90 (q - p) ∈
        convexHull ℝ (({p, q, r} : Finset E₂) : Set E₂) := by
  let n : E₂ := rot90 (q - p); let D : ℝ := inner ℝ n (r - p)
  let c : ℝ := |inner ℝ (rot90 (r - q)) n / D| + |inner ℝ (rot90 (p - r)) n / D| + 1
  have hc_pos : 0 < c := by positivity
  refine ⟨1 / (2 * c), by positivity, fun ε hε0 hε ↦ ?_⟩
  have hεc : ε * c ≤ 1 / 2 := calc
    ε * c ≤ (1 / (2 * c)) * c := by gcongr
    _ = 1 / 2 := by field_simp [hc_pos.ne']
  have hD : (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) ≠ 0 := by
    have hpos' : 0 < D := hpos
    rw [show D = (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) by
      simp [D, n, inner_rot90_eq_det, PiLp.sub_apply]] at hpos'
    exact hpos'.ne'
  let a := 1 / 2 + ε * (inner ℝ (rot90 (r - q)) n / D)
  let b := 1 / 2 + ε * (inner ℝ (rot90 (p - r)) n / D)
  let c₀ := ε * (inner ℝ n n / D)
  have hnonneg : ∀ u v : ℝ, ε * (|u| + |v| + 1) ≤ 1 / 2 → 0 ≤ 1 / 2 + ε * u := fun u v h ↦ by
    have := mul_le_mul_of_nonneg_left (neg_abs_le u) hε0; nlinarith [abs_nonneg v]
  have hc0 : 0 ≤ c₀ := by
    have hD_pos : 0 < D := hpos
    change 0 ≤ ε * (inner ℝ n n / D); rw [real_inner_self_eq_norm_sq]; positivity
  have hsum : a + b + c₀ = 1 := by
    simp only [a, b, c₀, D, n, inner_rot90_eq_det, rot90_apply_zero,
      rot90_apply_one, PiLp.sub_apply]; field_simp [hD]; ring
  have hcomb : a • p + b • q + c₀ • r = ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) + ε • n := by
    apply e2_ext <;> · simp only [a, b, c₀, D, n, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      inner_rot90_eq_det, rot90_apply_zero, rot90_apply_one,
      PiLp.sub_apply]; field_simp [hD]; ring
  have hεc_b : ε * (|inner ℝ (rot90 (p - r)) n / D| + |inner ℝ (rot90 (r - q)) n / D| + 1) ≤
      1 / 2 := by
    dsimp only [c] at hεc; rwa [add_comm |inner ℝ (rot90 (r - q)) n / D|] at hεc
  exact hcomb ▸ combo3_mem_convexHull (hnonneg _ _ hεc) (hnonneg _ _ hεc_b) hc0 hsum

private lemma finset_card_three_third {t : Finset E₂} (hcard : t.card = 3)
    {p q : E₂} (hp : p ∈ t) (hq : q ∈ t) (hpq : p ≠ q) :
    ∃ r ∈ t, r ≠ p ∧ r ≠ q ∧ t = {p, q, r} := by
  have hsub : ({p, q} : Finset E₂) ⊆ t := by simp [Finset.insert_subset_iff, hp, hq]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair hpq])
  have hrm := hr ▸ Finset.mem_singleton_self r
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hrm
  refine ⟨r, hrm.1, hrm.2.1, hrm.2.2, ?_⟩
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hv ↦ ?_, by rintro (rfl | rfl | rfl) <;> [exact hp; exact hq; exact hrm.1]⟩
  by_cases h1 : v = p; · exact Or.inl h1
  by_cases h2 : v = q; · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr (Finset.mem_singleton.mp (hr ▸ Finset.mem_sdiff.mpr ⟨hv, by simp [h1, h2]⟩)))

private lemma third_eq_of_det_ne_zero {p q r r' : E₂} (hr : r ∈ ({p, q, r'} : Finset E₂))
    (hdet : inner ℝ (rot90 (q - p)) (r - p) ≠ 0) : r = r' := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · simp at hdet
  · exact False.elim (hdet (inner_rot90_self _))
  · rfl

end TriangleHelpers

/-! ### Section 2: Core Vertex, 1-Skeleton, Hyperbolic Metric, and Angle API -/

/-- The vertex set of a hyperbolic triangulation `T`. -/
def vertices (T : HyperbolicTriangulation) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ t ∈ T.faces, (t : Set (EuclideanSpace ℝ (Fin 2)))

theorem vertices_def (T : HyperbolicTriangulation) :
    T.vertices = ⋃ t ∈ T.faces, (t : Set (EuclideanSpace ℝ (Fin 2))) := by rfl

@[simp] theorem mem_vertices_iff (T : HyperbolicTriangulation) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ T.vertices ↔ ∃ t ∈ T.faces, x ∈ t := by simp [vertices]

/-- Every vertex of `T` lies in the open Beltrami–Klein unit disk. -/
theorem vertex_mem_ball (T : HyperbolicTriangulation) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ T.vertices) : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  let ⟨t, ht, hxt⟩ := (T.mem_vertices_iff x).mp hx; T.vertices_mem_ball t ht x hxt

theorem vertices_subset_ball (T : HyperbolicTriangulation) :
    T.vertices ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun _ hx ↦ T.vertex_mem_ball hx

/-- Canonical lift of a vertex `p : T.vertices` into `PaperLib.Geometry.Hyperbolic.KleinBall E₂`. -/
noncomputable def kleinPoint (T : HyperbolicTriangulation) (p : T.vertices) :
    PaperLib.Geometry.Hyperbolic.KleinBall (EuclideanSpace ℝ (Fin 2)) :=
  KleinBall.ofBall ⟨p.1, T.vertex_mem_ball p.2⟩

theorem kleinPoint_def (T : HyperbolicTriangulation) (p : T.vertices) :
    T.kleinPoint p = KleinBall.ofBall ⟨p.1, T.vertex_mem_ball p.2⟩ := by rfl

@[simp] theorem val_kleinPoint (T : HyperbolicTriangulation) (p : T.vertices) :
    (T.kleinPoint p).toBall.1 = p.1 := by simp [kleinPoint]

theorem kleinPoint_injective (T : HyperbolicTriangulation) : Function.Injective T.kleinPoint :=
  fun _ _ h ↦ Subtype.ext (by simpa using congrArg (fun u : KleinBall E₂ ↦ u.toBall.1) h)

@[simp] theorem kleinPoint_inj (T : HyperbolicTriangulation) {p q : T.vertices} :
    T.kleinPoint p = T.kleinPoint q ↔ p = q := T.kleinPoint_injective.eq_iff

/-- Canonical lift of a vertex `p : T.vertices` onto `TauCeti.hyperboloid E₂`. -/
noncomputable def hyperboloidPoint (T : HyperbolicTriangulation) (p : T.vertices) :
    TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)) :=
  (hyperboloidToKlein.symm (T.kleinPoint p)).toHyperboloid

theorem hyperboloidPoint_def (T : HyperbolicTriangulation) (p : T.vertices) :
    T.hyperboloidPoint p =
      (hyperboloidToKlein.symm (T.kleinPoint p)).toHyperboloid := by rfl

theorem hyperboloidPoint_injective (T : HyperbolicTriangulation) :
    Function.Injective T.hyperboloidPoint := fun _ _ h ↦
  T.kleinPoint_injective
    (hyperboloidToKlein.symm.injective (HyperboloidSpace.toHyperboloid.injective h))

@[simp] theorem hyperboloidPoint_inj (T : HyperbolicTriangulation) {p q : T.vertices} :
    T.hyperboloidPoint p = T.hyperboloidPoint q ↔ p = q := T.hyperboloidPoint_injective.eq_iff

/-- The 1-skeleton graph of `T`: two distinct vertices are adjacent iff they share a triangle. -/
def oneSkeleton (T : HyperbolicTriangulation) : SimpleGraph T.vertices where
  Adj p q := p ≠ q ∧ ∃ t ∈ T.faces,
    (p : EuclideanSpace ℝ (Fin 2)) ∈ t ∧ (q : EuclideanSpace ℝ (Fin 2)) ∈ t
  symm := ⟨fun _ _ ⟨hne, t, ht, hp, hq⟩ ↦ ⟨hne.symm, t, ht, hq, hp⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem oneSkeleton_def (T : HyperbolicTriangulation) (p q : T.vertices) :
    T.oneSkeleton.Adj p q ↔ p ≠ q ∧ ∃ t ∈ T.faces,
      (p : EuclideanSpace ℝ (Fin 2)) ∈ t ∧ (q : EuclideanSpace ℝ (Fin 2)) ∈ t := Iff.rfl

@[simp] theorem oneSkeleton_adj_iff (T : HyperbolicTriangulation) (p q : T.vertices) :
    T.oneSkeleton.Adj p q ↔ p ≠ q ∧ ∃ t ∈ T.faces,
      (p : EuclideanSpace ℝ (Fin 2)) ∈ t ∧ (q : EuclideanSpace ℝ (Fin 2)) ∈ t := Iff.rfl

/-- Hyperbolic distance between two vertices `u, v : T.vertices` in the Beltrami–Klein metric. -/
noncomputable def hyperbolicEdgeLength (T : HyperbolicTriangulation) (u v : T.vertices) : ℝ :=
  dist (T.kleinPoint u) (T.kleinPoint v)

theorem hyperbolicEdgeLength_def (T : HyperbolicTriangulation) (u v : T.vertices) :
    T.hyperbolicEdgeLength u v = dist (T.kleinPoint u) (T.kleinPoint v) := by rfl

/-- Hyperbolic distance on `hyperboloid E₂` agrees with `T.hyperbolicEdgeLength`. -/
theorem hyperboloidDist_hyperboloidPoint (T : HyperbolicTriangulation) (u v : T.vertices) :
    TauCeti.Hyperboloid.hyperboloidDist (T.hyperboloidPoint u) (T.hyperboloidPoint v) =
      T.hyperbolicEdgeLength u v := by
  rw [hyperboloidPoint_def, hyperboloidPoint_def, ← HyperboloidSpace.dist_eq,
    hyperboloidToKlein.symm.isometry.dist_eq, hyperbolicEdgeLength_def]

theorem hyperbolicEdgeLength_nonneg (T : HyperbolicTriangulation) (u v : T.vertices) :
    0 ≤ T.hyperbolicEdgeLength u v := dist_nonneg

theorem hyperbolicEdgeLength_comm (T : HyperbolicTriangulation) (u v : T.vertices) :
    T.hyperbolicEdgeLength u v = T.hyperbolicEdgeLength v u := dist_comm _ _

@[simp] theorem hyperbolicEdgeLength_self (T : HyperbolicTriangulation) (u : T.vertices) :
    T.hyperbolicEdgeLength u u = 0 := dist_self _

theorem hyperbolicEdgeLength_pos_iff (T : HyperbolicTriangulation) (u v : T.vertices) :
    0 < T.hyperbolicEdgeLength u v ↔ u ≠ v := by
  rw [hyperbolicEdgeLength_def, dist_pos, ne_eq, T.kleinPoint_inj]

/-- Intrinsic hyperbolic interior angle at vertex `v` between rays toward `u` and `w`. -/
noncomputable def hyperbolicInteriorAngle (T : HyperbolicTriangulation) (v u w : T.vertices) :
    ℝ :=
  hyperboloidAngle (T.hyperboloidPoint v) (T.hyperboloidPoint u) (T.hyperboloidPoint w)

theorem hyperbolicInteriorAngle_def (T : HyperbolicTriangulation) (v u w : T.vertices) :
    T.hyperbolicInteriorAngle v u w =
      TauCeti.Hyperboloid.hyperboloidAngle (T.hyperboloidPoint v) (T.hyperboloidPoint u)
        (T.hyperboloidPoint w) := by rfl

theorem hyperbolicInteriorAngle_comm (T : HyperbolicTriangulation) (v u w : T.vertices) :
    T.hyperbolicInteriorAngle v u w = T.hyperbolicInteriorAngle v w u :=
  TauCeti.Hyperboloid.hyperboloidAngle_comm _ _ _

private lemma exists_face_mem_convexHull (T : HyperbolicTriangulation) {x : E₂}
    (hx : x ∈ Metric.ball (0 : E₂) 1) : ∃ t ∈ T.faces, x ∈ convexHull ℝ (t : Set E₂) := by
  rw [← T.iUnion_convexHull] at hx; simpa only [Set.mem_iUnion, exists_prop] using hx

private lemma mk_adj (T : HyperbolicTriangulation) {p : T.vertices} {t : Finset E₂}
    (ht : t ∈ T.faces) (hp : (p : E₂) ∈ t) {v : E₂} (hv : v ∈ t) (hne : v ≠ (p : E₂)) :
    T.oneSkeleton.Adj p ⟨v, (T.mem_vertices_iff v).mpr ⟨t, ht, hv⟩⟩ :=
  ⟨fun h ↦ hne (congrArg Subtype.val h).symm, t, ht, hp, hv⟩

/-- Every Euclidean closed ball in `Metric.ball (0 : E₂) 1` meets only finitely many triangles. -/
theorem finite_faces_inter_closedBall (T : HyperbolicTriangulation)
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hsub : Metric.closedBall c r ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    {t ∈ T.faces | (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) ∩
      Metric.closedBall c r).Nonempty}.Finite :=
  (T.locallyFinite {u | u.toBall.1 ∈ Metric.closedBall c r}
    (isBounded_kleinBall_of_subset_closedBall hsub)).subset fun _ ⟨ht, x, hxt, hxc⟩ ↦
    ⟨ht, x, hxt, KleinBall.ofBall ⟨x, hsub hxc⟩, hxc, rfl⟩

/-- Every bounded subset of `KleinBall E₂` contains only finitely many vertices of `T`. -/
theorem finite_vertices_inter_of_isBounded (T : HyperbolicTriangulation)
    {K : Set (KleinBall (EuclideanSpace ℝ (Fin 2)))} (hK : Bornology.IsBounded K) :
    (T.vertices ∩
      ((fun u : KleinBall (EuclideanSpace ℝ (Fin 2)) ↦ u.toBall.1) '' K)).Finite :=
  ((T.locallyFinite K hK).biUnion fun t _ ↦ t.finite_toSet).subset fun x ⟨hxV, hxK⟩ ↦
    let ⟨t, ht, hxt⟩ := (T.mem_vertices_iff x).mp hxV
    Set.mem_biUnion ⟨ht, ⟨x, subset_convexHull ℝ (t : Set E₂) hxt, hxK⟩⟩ hxt

/-- Every Euclidean closed ball in `Metric.ball (0 : E₂) 1` contains finitely many vertices. -/
theorem finite_vertices_inter_closedBall (T : HyperbolicTriangulation)
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hsub : Metric.closedBall c r ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (T.vertices ∩ Metric.closedBall c r).Finite :=
  ((T.finite_faces_inter_closedBall hsub).biUnion fun t _ ↦ t.finite_toSet).subset
    fun x ⟨hxV, hxc⟩ ↦ let ⟨t, ht, hxt⟩ := (T.mem_vertices_iff x).mp hxV
      Set.mem_biUnion ⟨ht, ⟨x, subset_convexHull ℝ (t : Set E₂) hxt, hxc⟩⟩ hxt

/-- Every vertex belongs to only finitely many triangles of `T`. -/
theorem finite_incidentFaces (T : HyperbolicTriangulation) (p : T.vertices) :
    {t ∈ T.faces | (p : EuclideanSpace ℝ (Fin 2)) ∈ t}.Finite :=
  (T.locallyFinite {T.kleinPoint p} Bornology.isBounded_singleton).subset fun t ⟨ht, hpt⟩ ↦
    ⟨ht, ⟨p, subset_convexHull ℝ (t : Set E₂) hpt, ⟨T.kleinPoint p, rfl, T.val_kleinPoint p⟩⟩⟩

/-- Every vertex has finite degree in the 1-skeleton of `T`. -/
theorem finite_neighborSet (T : HyperbolicTriangulation) (p : T.vertices) :
    (T.oneSkeleton.neighborSet p).Finite :=
  (((T.finite_incidentFaces p).biUnion fun t _ ↦ t.finite_toSet).preimage
    Subtype.val_injective.injOn).subset fun _ ⟨_, _, ht, hp, hqt⟩ ↦ Set.mem_biUnion ⟨ht, hp⟩ hqt

theorem nonempty_vertices (T : HyperbolicTriangulation) : T.vertices.Nonempty :=
  let ⟨t, ht, _⟩ := T.exists_face_mem_convexHull (Metric.mem_ball_self zero_lt_one)
  let ⟨v, hv⟩ := Finset.card_pos.mp (by rw [T.card_eq_three t ht]; omega)
  ⟨v, (T.mem_vertices_iff v).mpr ⟨t, ht, hv⟩⟩

theorem nontrivial_vertices (T : HyperbolicTriangulation) : T.vertices.Nontrivial :=
  let ⟨t, ht, _⟩ := T.exists_face_mem_convexHull (Metric.mem_ball_self zero_lt_one)
  let ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by rw [T.card_eq_three t ht]; omega)
  ⟨u, (T.mem_vertices_iff u).mpr ⟨t, ht, hu⟩, v, (T.mem_vertices_iff v).mpr ⟨t, ht, hv⟩, huv⟩

/-- Every hyperbolic triangulation has infinitely many vertices. -/
theorem infinite_vertices (T : HyperbolicTriangulation) : T.vertices.Infinite := by
  intro hfin
  have hne : hfin.toFinset.Nonempty :=
    let ⟨v, hv⟩ := T.nonempty_vertices; ⟨v, hfin.mem_toFinset.mpr hv⟩
  let M : ℝ := hfin.toFinset.sup' hne (fun v : E₂ ↦ ‖v‖)
  have hM_lt : M < 1 := (Finset.sup'_lt_iff hne).mpr fun v hv ↦
    mem_ball_zero_iff.mp (T.vertex_mem_ball (hfin.mem_toFinset.mp hv))
  have hM_nonneg : 0 ≤ M :=
    let ⟨_, hv⟩ := hne; (norm_nonneg _).trans (Finset.le_sup' (fun w : E₂ ↦ ‖w‖) hv)
  have hball_sub : Metric.ball (0 : E₂) 1 ⊆ Metric.closedBall (0 : E₂) M := by
    rw [← T.iUnion_convexHull]
    exact Set.iUnion₂_subset fun t ht ↦
      (convexHull_mono fun v hv ↦ (T.mem_vertices_iff v).mpr ⟨t, ht, hv⟩).trans
        (convexHull_min (fun v hv ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact Finset.le_sup' (fun w : E₂ ↦ ‖w‖) (hfin.mem_toFinset.mpr hv))
          (convex_closedBall (0 : E₂) M))
  have hz_norm : ‖((M + 1) / 2) • (WithLp.toLp 2 ![1, 0] : E₂)‖ = (M + 1) / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), unit_e0_norm, mul_one]
  have hz_cb := hball_sub (mem_ball_zero_iff.mpr (by rw [hz_norm]; linarith))
  rw [Metric.mem_closedBall, dist_zero_right, hz_norm] at hz_cb; linarith

private lemma closedBall_half_subset_ball {x : E₂} (hx : x ∈ Metric.ball (0 : E₂) 1) :
    Metric.closedBall x ((1 - ‖x‖) / 2) ⊆ Metric.ball (0 : E₂) 1 := fun y hy ↦ by
  rw [mem_ball_zero_iff] at hx ⊢
  have hxy : ‖y - x‖ ≤ (1 - ‖x‖) / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  linarith [show ‖y‖ ≤ ‖y - x‖ + ‖x‖ by simpa using norm_add_le (y - x) x]

private lemma isOpen_ball_sdiff_biUnion (T : HyperbolicTriangulation) {S : Set (Finset E₂)}
    (hS : S ⊆ T.faces) :
    IsOpen (Metric.ball (0 : E₂) 1 \ ⋃ t ∈ S, convexHull ℝ (t : Set E₂)) := by
  rw [isOpen_iff_mem_nhds]; rintro x ⟨hxB, hxU⟩
  let r := (1 - ‖x‖) / 2
  have hr : 0 < r := by dsimp only [r]; linarith [mem_ball_zero_iff.mp hxB]
  have hsub := closedBall_half_subset_ball hxB
  let F := {t ∈ S | (convexHull ℝ (t : Set E₂) ∩ Metric.closedBall x r).Nonempty}
  have hF : F.Finite := (T.finite_faces_inter_closedBall hsub).subset fun _ h ↦ ⟨hS h.1, h.2⟩
  refine Filter.mem_of_superset ((Metric.isOpen_ball.sdiff
    (hF.isClosed_biUnion fun t _ ↦ t.finite_toSet.isClosed_convexHull ℝ)).mem_nhds
    ⟨Metric.mem_ball_self hr, fun hm ↦ by
      simp only [Set.mem_iUnion, exists_prop] at hm
      exact hxU (Set.mem_biUnion hm.choose_spec.1.1 hm.choose_spec.2)⟩)
    fun y ⟨hyB, hyF⟩ ↦ ⟨hsub (Metric.ball_subset_closedBall hyB), fun hm ↦ by
      simp only [Set.mem_iUnion, exists_prop] at hm; obtain ⟨t, htS, hyt⟩ := hm
      exact hyF (Set.mem_biUnion ⟨htS, ⟨y, hyt, Metric.ball_subset_closedBall hyB⟩⟩ hyt)⟩

/-- The 1-skeleton of every hyperbolic triangulation is connected. -/
theorem connected_oneSkeleton (T : HyperbolicTriangulation) : T.oneSkeleton.Connected := by
  obtain ⟨v₀, hv₀⟩ := T.nonempty_vertices; let p₀ : T.vertices := ⟨v₀, hv₀⟩
  have hreach : ∀ q : T.vertices, T.oneSkeleton.Reachable p₀ q := by
    let C : Set T.vertices := {p | T.oneSkeleton.Reachable p₀ p}
    let S₁ : Set (Finset E₂) := {t ∈ T.faces | ∀ v ∈ t, ∃ p ∈ C, (p : E₂) = v}
    let S₂ : Set (Finset E₂) := {t ∈ T.faces | ∀ v ∈ t, ¬ ∃ p ∈ C, (p : E₂) = v}
    have hsplit : ∀ t ∈ T.faces, t ∈ S₁ ∨ t ∈ S₂ := fun t ht ↦ by
      by_cases h : ∃ v ∈ t, ∃ p ∈ C, (p : E₂) = v
      · left; refine ⟨ht, fun w hw ↦ ?_⟩; obtain ⟨v, hvt, p, hpC, rfl⟩ := h
        let pw : T.vertices := ⟨w, (T.mem_vertices_iff w).mpr ⟨t, ht, hw⟩⟩
        exact ⟨pw, if hwp : w = (p : E₂) then (Subtype.ext hwp.symm : p = pw) ▸ hpC
          else hpC.trans (T.mk_adj ht hvt hw hwp).reachable, rfl⟩
      · right; push Not at h; exact ⟨ht, fun v hvt ⟨p, hpC, hpv⟩ ↦ h v hvt p hpC hpv⟩
    let U₁ : Set E₂ := ⋃ t ∈ S₁, convexHull ℝ (t : Set E₂)
    let U₂ : Set E₂ := ⋃ t ∈ S₂, convexHull ℝ (t : Set E₂)
    have hunion : Metric.ball (0 : E₂) 1 ⊆ U₁ ∪ U₂ := fun x hx ↦
      let ⟨t, ht, hxt⟩ := T.exists_face_mem_convexHull hx
      (hsplit t ht).elim (fun h1 ↦ Or.inl (Set.mem_biUnion h1 hxt))
        (fun h2 ↦ Or.inr (Set.mem_biUnion h2 hxt))
    have hdisj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [U₁, U₂, Set.mem_iUnion, exists_prop] at hx1 hx2
      obtain ⟨t₁, ht₁, hxt₁⟩ := hx1; obtain ⟨t₂, ht₂, hxt₂⟩ := hx2
      have hinter : x ∈ convexHull ℝ ((t₁ ∩ t₂ : Finset E₂) : Set E₂) := by
        rw [← T.inter_convexHull t₁ ht₁.1 t₂ ht₂.1]; exact ⟨hxt₁, hxt₂⟩
      have hempty : t₁ ∩ t₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
        ht₂.2 v (Finset.mem_inter.mp hv).2 (ht₁.2 v (Finset.mem_inter.mp hv).1)
      simp [hempty] at hinter
    have hne1 : U₁.Nonempty := by
      obtain ⟨t, ht, hpt⟩ := (T.mem_vertices_iff v₀).mp hv₀
      exact ⟨v₀, Set.mem_biUnion ((hsplit t ht).resolve_right fun h2 ↦
        h2.2 v₀ hpt ⟨p₀, SimpleGraph.Reachable.refl p₀, rfl⟩) (subset_convexHull ℝ _ hpt)⟩
    have hU₂_empty : U₂ = ∅ := by
      by_contra hne; obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne; obtain ⟨y, hy1⟩ := hne1
      have hsub_ball : ∀ {S : Set (Finset E₂)}, (∀ t ∈ S, t ∈ T.faces) →
          (⋃ t ∈ S, convexHull ℝ (t : Set E₂)) ⊆ Metric.ball (0 : E₂) 1 := fun hS ↦
        Set.iUnion₂_subset fun t ht ↦
          convexHull_min (fun v hv ↦ T.vertices_mem_ball t (hS t ht) v hv) (convex_ball 0 1)
      have hxB := hsub_ball (S := S₂) (fun _ h ↦ h.1) hx
      have hyB := hsub_ball (S := S₁) (fun _ h ↦ h.1) hy1
      rcases (convex_ball (0 : E₂) 1).isPreconnected (Metric.ball 0 1 \ U₁) (Metric.ball 0 1 \ U₂)
        (T.isOpen_ball_sdiff_biUnion fun _ h ↦ h.1) (T.isOpen_ball_sdiff_biUnion fun _ h ↦ h.1)
        (fun z hz ↦ by
          by_contra hz_not
          simp only [Set.mem_union, Set.mem_sdiff, not_or, not_and, not_not] at hz_not
          exact Set.disjoint_left.mp hdisj (hz_not.1 hz) (hz_not.2 hz))
        ⟨x, hxB, hxB, Set.disjoint_right.mp hdisj hx⟩
        ⟨y, hyB, hyB, Set.disjoint_left.mp hdisj hy1⟩ with ⟨z, hzB, ⟨_, hz1⟩, ⟨_, hz2⟩⟩
      exact (hunion hzB).elim hz1 hz2
    intro q; obtain ⟨t, ht, hqt⟩ := (T.mem_vertices_iff q).mp q.2
    rcases hsplit t ht with h1 | h2
    · obtain ⟨p, hpC, hpq⟩ := h1.2 q hqt; exact (Subtype.ext hpq) ▸ hpC
    · exact False.elim (show (q : E₂) ∈ (∅ : Set E₂) from
        hU₂_empty ▸ Set.mem_biUnion h2 (subset_convexHull ℝ (t : Set E₂) hqt))
  exact @SimpleGraph.Connected.mk _ _ (fun p q ↦ (hreach p).symm.trans (hreach q)) ⟨p₀⟩

private lemma mem_face_of_inner_rot90_ne_zero (T : HyperbolicTriangulation)
    {t t₀ : Finset E₂} (ht : t ∈ T.faces) (ht₀ : t₀ ∈ T.faces)
    {p q r x : E₂} (ht₀_eq : t₀ = {p, q, r}) (hqr : q ≠ r)
    (hx : x ∈ convexHull ℝ (t : Set E₂)) (hx₀ : x ∈ convexHull ℝ (t₀ : Set E₂))
    (hdet : inner ℝ (rot90 (r - q)) (x - q) ≠ 0) : p ∈ t := by
  by_contra hnot
  have hinter : x ∈ convexHull ℝ ((t ∩ t₀ : Finset E₂) : Set E₂) := by
    rw [← T.inter_convexHull t ht t₀ ht₀]; exact ⟨hx, hx₀⟩
  have hsub : t ∩ t₀ ⊆ ({q, r} : Finset E₂) := fun v hv ↦ by
    obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
    rw [ht₀_eq] at hv2; simp only [Finset.mem_insert, Finset.mem_singleton] at hv2 ⊢
    exact hv2.resolve_left fun h ↦ hnot (h ▸ hv1)
  obtain ⟨w, _, hw1, hwx⟩ :=
    (Finset.mem_convexHull').mp (convexHull_mono (Finset.coe_subset.mpr hsub) hinter)
  rw [Finset.sum_pair hqr] at hw1 hwx
  have hxq : x - q = w r • (r - q) := by
    calc x - q = w q • q + w r • r - (w q + w r) • q := by rw [hwx, hw1, one_smul]
      _ = _ := by module
  exact hdet (by rw [hxq, inner_smul_right, inner_rot90_self, mul_zero])

private lemma mem_face_of_mem_convexHull_vertex (T : HyperbolicTriangulation)
    {t : Finset E₂} (ht : t ∈ T.faces) {p : T.vertices}
    (hp : (p : E₂) ∈ convexHull ℝ (t : Set E₂)) : (p : E₂) ∈ t := by
  obtain ⟨t₀, ht₀, hpt₀⟩ := (T.mem_vertices_iff p).mp p.2
  obtain ⟨q, hq, hpq⟩ := Finset.exists_mem_ne (by rw [T.card_eq_three t₀ ht₀]; omega) (p : E₂)
  obtain ⟨r, hr, hrp, hrq, ht₀_eq⟩ :=
    finset_card_three_third (T.card_eq_three t₀ ht₀) hpt₀ hq hpq.symm
  exact T.mem_face_of_inner_rot90_ne_zero ht ht₀ ht₀_eq hrq.symm hp (subset_convexHull ℝ _ hpt₀)
    (by
      rw [show inner ℝ (rot90 (r - q)) ((p : E₂) - q) = inner ℝ (rot90 (q - p)) (r - p) by
        simp only [inner_rot90_eq_det, PiLp.sub_apply]; ring]
      exact det_ne_zero_of_affineIndependent (T.affineIndependent t₀ ht₀)
        hpt₀ hq hr hpq.symm hrp.symm hrq.symm)

/-- Every vertex `p` admits an open Euclidean ball inside `Metric.ball (0 : E₂) 1` covered
entirely by the closed triangles incident to `p`. -/
theorem exists_ball_subset_star (T : HyperbolicTriangulation) (p : T.vertices) :
    ∃ ε > 0, Metric.ball (p : EuclideanSpace ℝ (Fin 2)) ε ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      Metric.ball (p : EuclideanSpace ℝ (Fin 2)) ε ⊆
        ⋃ t ∈ {t ∈ T.faces | (p : EuclideanSpace ℝ (Fin 2)) ∈ t},
          convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) := by
  let F_out : Set (Finset E₂) := {t ∈ T.faces | (p : E₂) ∉ t}
  have hp_not : (p : E₂) ∉ ⋃ t ∈ F_out, convexHull ℝ (t : Set E₂) := by
    simp only [Set.mem_iUnion, exists_prop]
    rintro ⟨t, ⟨ht, hnot⟩, hpt⟩; exact hnot (T.mem_face_of_mem_convexHull_vertex ht hpt)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (T.isOpen_ball_sdiff_biUnion (S := F_out) fun _ h ↦ h.1)
    (p : E₂) ⟨T.vertex_mem_ball p.2, hp_not⟩
  refine ⟨ε, hε, fun z hz ↦ (hball hz).1, fun z hz ↦ ?_⟩
  obtain ⟨t, ht, hzt⟩ := T.exists_face_mem_convexHull (hball hz).1
  exact Set.mem_biUnion ⟨ht, by by_contra hn; exact (hball hz).2 (Set.mem_biUnion ⟨ht, hn⟩ hzt)⟩
    hzt

/-! ### Section 3: Opposite Faces, Single-Orbit Neighbor Link, and Trigonometric Bounds -/

private lemma edge_mem_of_midpoint_mem (T : HyperbolicTriangulation)
    {p q : T.vertices} (h : T.oneSkeleton.Adj p q) {t : Finset E₂} (ht : t ∈ T.faces)
    (hm : ((1 / 2 : ℝ) • (p : E₂) + (1 / 2 : ℝ) • (q : E₂)) ∈
      convexHull ℝ (t : Set E₂)) : (p : E₂) ∈ t ∧ (q : E₂) ∈ t := by
  obtain ⟨hne, t₀, ht₀, hpt₀, hqt₀⟩ := h
  have hpq : (p : E₂) ≠ (q : E₂) := fun heq ↦ hne (Subtype.ext heq)
  obtain ⟨r₀, hr₀, hrp, hrq, ht₀_eq⟩ :=
    finset_card_three_third (T.card_eq_three t₀ ht₀) hpt₀ hqt₀ hpq
  have hdet := det_ne_zero_of_affineIndependent (T.affineIndependent t₀ ht₀)
    hpt₀ hqt₀ hr₀ hpq hrp.symm hrq.symm
  let m : E₂ := (1 / 2 : ℝ) • (p : E₂) + (1 / 2 : ℝ) • (q : E₂)
  have hm0 : m ∈ convexHull ℝ (t₀ : Set E₂) :=
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ hpt₀) (subset_convexHull ℝ _ hqt₀)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨T.mem_face_of_inner_rot90_ne_zero ht ht₀ ht₀_eq hrq.symm hm hm0 (by
      rw [show inner ℝ (rot90 (r₀ - q)) (m - q) = (1 / 2 : ℝ) * inner ℝ (rot90 (q - p)) (r₀ - p)
        by simp only [m, inner_rot90_eq_det, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]; ring]
      exact mul_ne_zero (by norm_num) hdet),
    T.mem_face_of_inner_rot90_ne_zero ht ht₀ (by rw [ht₀_eq]; ext v; simp [or_left_comm])
      hrp.symm hm hm0 (by
      rw [show inner ℝ (rot90 (r₀ - p)) (m - p) = -(1 / 2 : ℝ) * inner ℝ (rot90 (q - p)) (r₀ - p)
        by simp only [m, inner_rot90_eq_det, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]; ring]
      exact mul_ne_zero (by norm_num) hdet)⟩

/-- Along `p → q`, there is a unique face to the left, i.e., with third vertex `r` satisfying
`0 < (q - p) 0 * (r - p) 1 - (q - p) 1 * (r - p) 0`. -/
theorem existsUnique_leftFace (T : HyperbolicTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) :
    ∃! t, t ∈ T.faces ∧ (p : EuclideanSpace ℝ (Fin 2)) ∈ t ∧
      (q : EuclideanSpace ℝ (Fin 2)) ∈ t ∧
      ∃ r ∈ t, 0 < ((q : EuclideanSpace ℝ (Fin 2)) - (p : EuclideanSpace ℝ (Fin 2))) 0 *
          (r - (p : EuclideanSpace ℝ (Fin 2))) 1 -
        ((q : EuclideanSpace ℝ (Fin 2)) - (p : EuclideanSpace ℝ (Fin 2))) 1 *
          (r - (p : EuclideanSpace ℝ (Fin 2))) 0 := by
  have hpq : (p : E₂) ≠ (q : E₂) := fun heq ↦ h.1 (Subtype.ext heq)
  let m : E₂ := (1 / 2 : ℝ) • (p : E₂) + (1 / 2 : ℝ) • (q : E₂)
  have hmB : m ∈ Metric.ball (0 : E₂) 1 := (convex_ball (0 : E₂) 1)
    (T.vertex_mem_ball p.2) (T.vertex_mem_ball q.2) (by norm_num) (by norm_num) (by norm_num)
  let r₀ := (1 - ‖m‖) / 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith [mem_ball_zero_iff.mp hmB]
  let n : E₂ := rot90 ((q : E₂) - p)
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr fun h0 ↦
    sub_ne_zero.mpr hpq.symm (rot90.injective (by simpa [n] using h0))
  have hshift : ∀ c : ℝ, inner ℝ n ((m + c • n) - p) = c * ‖n‖ ^ 2 := fun c ↦ by
    rw [show (m + c • n) - p = (1 / 2 : ℝ) • ((q : E₂) - p) + c • n by simp only [m]; module,
      inner_add_right, inner_smul_right, inner_smul_right, inner_rot90_self, mul_zero, zero_add,
      real_inner_self_eq_norm_sq]
  have h_exist : ∃ t, t ∈ T.faces ∧ (p : E₂) ∈ t ∧ (q : E₂) ∈ t ∧
      ∃ r ∈ t, 0 < inner ℝ n (r - p) := by
    let x : ℕ → E₂ := fun k ↦ m + ((r₀ / ((k : ℝ) + 1)) / ‖n‖) • n
    have hx_norm : ∀ k : ℕ, ‖x k - m‖ = r₀ / ((k : ℝ) + 1) := fun k ↦ by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hn_pos.ne']
    have hx_cb : ∀ k : ℕ, x k ∈ Metric.closedBall m r₀ := fun k ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, hx_norm k]
      exact div_le_self hr₀_pos.le (by linarith)
    have hsub := closedBall_half_subset_ball hmB
    choose tf htf_mem htf_x using fun k ↦ T.exists_face_mem_convexHull (hsub (hx_cb k))
    let F := {t ∈ T.faces | (convexHull ℝ (t : Set E₂) ∩ Metric.closedBall m r₀).Nonempty}
    have : Finite F := (T.finite_faces_inter_closedBall hsub).to_subtype
    obtain ⟨t, hinf⟩ := Finite.exists_infinite_fiber
      (f := fun k : ℕ ↦ (⟨tf k, ⟨htf_mem k, x k, htf_x k, hx_cb k⟩⟩ : F))
    have hfreq : ∀ N : ℕ, ∃ k ≥ N, x k ∈ convexHull ℝ (t.1 : Set E₂) := fun N ↦
      let ⟨k, hk, hlt⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt N
      ⟨k, hlt.le, (Subtype.ext_iff.mp hk) ▸ htf_x k⟩
    have hm_mem : m ∈ convexHull ℝ (t.1 : Set E₂) := by
      rw [← (t.1.finite_toSet.isClosed_convexHull ℝ).closure_eq, Metric.mem_closure_iff]
      intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (r₀ / ε); obtain ⟨k, hkN, hxk⟩ := hfreq N
      refine ⟨x k, hxk, ?_⟩
      rw [dist_comm, dist_eq_norm, hx_norm k, div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      nlinarith [(div_lt_iff₀ hε).mp hN, (Nat.cast_le (α := ℝ)).mpr hkN]
    obtain ⟨hpt, hqt⟩ := T.edge_mem_of_midpoint_mem h t.2.1 hm_mem
    obtain ⟨r, hrt, _, _, ht_eq⟩ := finset_card_three_third (T.card_eq_three t.1 t.2.1) hpt hqt hpq
    obtain ⟨k, _, hxk⟩ := hfreq 0
    exact ⟨t.1, t.2.1, hpt, hqt, r, hrt,
      pos_det_of_mem_convexHull_triple (ht_eq ▸ hxk) (by rw [hshift]; positivity)⟩
  simp_rw [← inner_rot90_eq_det]
  obtain ⟨t₁, ht₁, hp₁, hq₁, r₁, hr₁, hpos₁⟩ := h_exist
  refine ⟨t₁, ⟨ht₁, hp₁, hq₁, r₁, hr₁, hpos₁⟩, ?_⟩
  rintro t₂ ⟨ht₂, hp₂, hq₂, r₂, hr₂, hpos₂⟩; by_contra hne_t
  obtain ⟨_, _, hr₁p, hr₁q, ht₁_eq⟩ := finset_card_three_third (T.card_eq_three t₁ ht₁) hp₁ hq₁ hpq
  obtain ⟨_, _, _, _, ht₂_eq⟩ := finset_card_three_third (T.card_eq_three t₂ ht₂) hp₂ hq₂ hpq
  obtain rfl := third_eq_of_det_ne_zero (ht₁_eq ▸ hr₁) hpos₁.ne'
  obtain rfl := third_eq_of_det_ne_zero (ht₂_eq ▸ hr₂) hpos₂.ne'
  obtain ⟨ε₁, hε₁, hz₁⟩ := exists_pos_midpoint_add_mem_convexHull hpos₁
  obtain ⟨ε₂, hε₂, hz₂⟩ := exists_pos_midpoint_add_mem_convexHull hpos₂
  let ε := min ε₁ ε₂; have hε : 0 < ε := lt_min hε₁ hε₂
  have hr₁_mem : r₁ ∈ t₂ := T.mem_face_of_inner_rot90_ne_zero ht₂ ht₁
    (by rw [ht₁_eq]; ext v; simp [or_comm, or_left_comm]) hpq
    (ht₂_eq ▸ hz₂ ε hε.le (min_le_right _ _)) (ht₁_eq ▸ hz₁ ε hε.le (min_le_left _ _))
    (by rw [hshift]; positivity)
  rw [ht₂_eq] at hr₁_mem
  rcases (by simpa [hr₁p, hr₁q] using hr₁_mem : r₁ = r₂) with rfl
  exact hne_t (ht₂_eq.trans ht₁_eq.symm)

/-- Along `p → q`, there is a unique face to the right. -/
theorem existsUnique_rightFace (T : HyperbolicTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) :
    ∃! t, t ∈ T.faces ∧ (p : EuclideanSpace ℝ (Fin 2)) ∈ t ∧
      (q : EuclideanSpace ℝ (Fin 2)) ∈ t ∧
      ∃ r ∈ t, ((q : EuclideanSpace ℝ (Fin 2)) - (p : EuclideanSpace ℝ (Fin 2))) 0 *
          (r - (p : EuclideanSpace ℝ (Fin 2))) 1 -
        ((q : EuclideanSpace ℝ (Fin 2)) - (p : EuclideanSpace ℝ (Fin 2))) 1 *
          (r - (p : EuclideanSpace ℝ (Fin 2))) 0 < 0 := by
  simp_rw [← inner_rot90_eq_det]
  have hL := T.existsUnique_leftFace q p h.symm; simp_rw [← inner_rot90_eq_det] at hL
  obtain ⟨t, ⟨ht1, hq, hp, r, hrt, hpos⟩, huniq⟩ := hL
  exact ⟨t, ⟨ht1, hp, hq, r, hrt, by rw [inner_rot90_swap_base] at hpos; linarith⟩,
    fun t' ⟨ht', hp', hq', r', hrt', hneg⟩ ↦
      huniq t' ⟨ht', hq', hp', r', hrt', by rw [inner_rot90_swap_base]; linarith⟩⟩

/-- The unique face of `T` lying to the left of the directed edge `p → q`. -/
noncomputable def leftFace (T : HyperbolicTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (T.existsUnique_leftFace p q h).choose

/-- The unique face of `T` lying to the right of the directed edge `p → q`. -/
noncomputable def rightFace (T : HyperbolicTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (T.existsUnique_rightFace p q h).choose

theorem leftFace_mem (T : HyperbolicTriangulation) (p q : T.vertices) (h : T.oneSkeleton.Adj p q) :
    T.leftFace p q h ∈ T.faces := (T.existsUnique_leftFace p q h).choose_spec.1.1

theorem rightFace_mem (T : HyperbolicTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : T.rightFace p q h ∈ T.faces :=
  (T.existsUnique_rightFace p q h).choose_spec.1.1

/-- Reversing a directed edge exchanges its left and right faces. -/
theorem leftFace_eq_rightFace_symm (T : HyperbolicTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : T.leftFace p q h = T.rightFace q p h.symm := by
  have hL := (T.existsUnique_leftFace p q h).choose_spec.1; obtain ⟨r, hr, hpos⟩ := hL.2.2.2
  rw [← inner_rot90_eq_det] at hpos
  exact (T.existsUnique_rightFace q p h.symm).choose_spec.2 (T.leftFace p q h)
    ⟨hL.1, hL.2.2.1, hL.2.1, r, hr, by rw [← inner_rot90_eq_det, inner_rot90_swap_base]; linarith⟩

theorem rightFace_eq_leftFace_symm (T : HyperbolicTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : T.rightFace p q h = T.leftFace q p h.symm :=
  (T.leftFace_eq_rightFace_symm q p h.symm).symm

/-- The third vertex of `T.leftFace p q h`, lying strictly to the left of `p → q`. -/
noncomputable def leftOppVertex (T : HyperbolicTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : EuclideanSpace ℝ (Fin 2) :=
  (T.existsUnique_leftFace p q h).choose_spec.1.2.2.2.choose

/-- The third vertex of `T.rightFace p q h`, lying strictly to the right of `p → q`. -/
noncomputable def rightOppVertex (T : HyperbolicTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : EuclideanSpace ℝ (Fin 2) :=
  (T.existsUnique_rightFace p q h).choose_spec.1.2.2.2.choose

private lemma inner_rot90_leftOppVertex_pos (T : HyperbolicTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) :
    0 < inner ℝ (rot90 ((q : E₂) - p)) (T.leftOppVertex p q h - p) := by
  rw [inner_rot90_eq_det]; exact (T.existsUnique_leftFace p q h).choose_spec.1.2.2.2.choose_spec.2

private lemma inner_rot90_rightOppVertex_neg (T : HyperbolicTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) :
    inner ℝ (rot90 ((q : E₂) - p)) (T.rightOppVertex p q h - p) < 0 := by
  rw [inner_rot90_eq_det]; exact (T.existsUnique_rightFace p q h).choose_spec.1.2.2.2.choose_spec.2

theorem leftOppVertex_mem_vertices (T : HyperbolicTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : T.leftOppVertex p q h ∈ T.vertices :=
  (T.mem_vertices_iff _).mpr ⟨T.leftFace p q h, T.leftFace_mem p q h,
    (T.existsUnique_leftFace p q h).choose_spec.1.2.2.2.choose_spec.1⟩

theorem rightOppVertex_mem_vertices (T : HyperbolicTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : T.rightOppVertex p q h ∈ T.vertices :=
  (T.mem_vertices_iff _).mpr ⟨T.rightFace p q h, T.rightFace_mem p q h,
    (T.existsUnique_rightFace p q h).choose_spec.1.2.2.2.choose_spec.1⟩

private lemma card3_eq_triple {t : Finset E₂} (hc : t.card = 3) {p q r : E₂}
    (hp : p ∈ t) (hq : q ∈ t) (hr : r ∈ t) (hpq : p ≠ q)
    (hdet : inner ℝ (rot90 (q - p)) (r - p) ≠ 0) : t = {p, q, r} := by
  obtain ⟨r₀, _, _, _, heq⟩ := finset_card_three_third hc hp hq hpq
  exact (third_eq_of_det_ne_zero (heq ▸ hr) hdet) ▸ heq

/-- The vertex triple of `leftFace p q h` is `{p, q, leftOppVertex p q h}`. -/
theorem leftFace_eq_triple (T : HyperbolicTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) :
    T.leftFace p q h = {(p : EuclideanSpace ℝ (Fin 2)), (q : EuclideanSpace ℝ (Fin 2)),
      T.leftOppVertex p q h} :=
  let hs := (T.existsUnique_leftFace p q h).choose_spec.1
  card3_eq_triple (T.card_eq_three _ hs.1) hs.2.1 hs.2.2.1 hs.2.2.2.choose_spec.1
    (fun heq ↦ h.1 (Subtype.ext heq)) (T.inner_rot90_leftOppVertex_pos p q h).ne'

/-- The vertex triple of `rightFace p q h` is `{p, q, rightOppVertex p q h}`. -/
theorem rightFace_eq_triple (T : HyperbolicTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) :
    T.rightFace p q h = {(p : EuclideanSpace ℝ (Fin 2)), (q : EuclideanSpace ℝ (Fin 2)),
      T.rightOppVertex p q h} :=
  let hs := (T.existsUnique_rightFace p q h).choose_spec.1
  card3_eq_triple (T.card_eq_three _ hs.1) hs.2.1 hs.2.2.1 hs.2.2.2.choose_spec.1
    (fun heq ↦ h.1 (Subtype.ext heq)) (T.inner_rot90_rightOppVertex_neg p q h).ne

private lemma mem_leftFace_self (T : HyperbolicTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) :
    (p : E₂) ∈ T.leftFace p q h ∧ (q : E₂) ∈ T.leftFace p q h ∧
      T.leftOppVertex p q h ∈ T.leftFace p q h := by rw [T.leftFace_eq_triple p q h]; simp

/-- Every face of `T` containing `{p, q}` is either `leftFace p q h` or `rightFace p q h`. -/
theorem eq_leftFace_or_rightFace (T : HyperbolicTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) {t : Finset (EuclideanSpace ℝ (Fin 2))}
    (ht : t ∈ T.faces) (hp : (p : EuclideanSpace ℝ (Fin 2)) ∈ t)
    (hq : (q : EuclideanSpace ℝ (Fin 2)) ∈ t) :
    t = T.leftFace p q h ∨ t = T.rightFace p q h := by
  have hpq : (p : E₂) ≠ (q : E₂) := fun heq ↦ h.1 (Subtype.ext heq)
  obtain ⟨r, hr, hrp, hrq, _⟩ := finset_card_three_third (T.card_eq_three t ht) hp hq hpq
  rcases lt_or_gt_of_ne (det_ne_zero_of_affineIndependent (T.affineIndependent t ht)
    hp hq hr hpq hrp.symm hrq.symm) with hneg | hpos
  · exact Or.inr ((T.existsUnique_rightFace p q h).choose_spec.2 t ⟨ht, hp, hq, r, hr,
      by rwa [← inner_rot90_eq_det]⟩)
  · exact Or.inl ((T.existsUnique_leftFace p q h).choose_spec.2 t ⟨ht, hp, hq, r, hr,
      by rwa [← inner_rot90_eq_det]⟩)

/-- Cyclic link step around `p`: sends a neighbor `q` of `p` to `T.leftOppVertex p q h`. -/
noncomputable def nextNeighbor (T : HyperbolicTriangulation) (p : T.vertices) :
    T.oneSkeleton.neighborSet p → T.oneSkeleton.neighborSet p := fun q ↦
  ⟨⟨T.leftOppVertex p q.1 q.2, T.leftOppVertex_mem_vertices p q.1 q.2⟩, by
    have hpos := T.inner_rot90_leftOppVertex_pos p q.1 q.2
    have hne : T.leftOppVertex p q.1 q.2 ≠ (p : E₂) := fun heq ↦ by
      rw [heq, sub_self, inner_zero_right] at hpos; exact lt_irrefl _ hpos
    exact ⟨fun heq ↦ hne (congrArg Subtype.val heq).symm, T.leftFace p q.1 q.2,
      T.leftFace_mem p q.1 q.2, (T.mem_leftFace_self p q.1 q.2).1,
      (T.mem_leftFace_self p q.1 q.2).2.2⟩⟩

@[simp] theorem val_nextNeighbor (T : HyperbolicTriangulation) (p : T.vertices)
    (q : T.oneSkeleton.neighborSet p) :
    ((T.nextNeighbor p q).1 : EuclideanSpace ℝ (Fin 2)) = T.leftOppVertex p q.1 q.2 := by rfl

private lemma leftFace_injective (T : HyperbolicTriangulation) (p : T.vertices) :
    Function.Injective (fun q : T.oneSkeleton.neighborSet p ↦ T.leftFace p q.1 q.2) := by
  intro q₁ q₂ heq; dsimp only at heq; by_contra hne
  have hne' : (q₁.1 : E₂) ≠ (q₂.1 : E₂) := fun h ↦ hne (Subtype.ext (Subtype.ext h))
  have opp : ∀ {a b : T.oneSkeleton.neighborSet p},
      T.leftFace p a.1 a.2 = T.leftFace p b.1 b.2 → (a.1 : E₂) ≠ (b.1 : E₂) →
      (b.1 : E₂) = T.leftOppVertex p a.1 a.2 := fun {a b} hab hne_ab ↦ by
    have hm : (b.1 : E₂) ∈ T.leftFace p a.1 a.2 := hab ▸ (T.mem_leftFace_self p b.1 b.2).2.1
    rw [T.leftFace_eq_triple p a.1 a.2] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact (hm.resolve_left fun h ↦ b.2.1 (Subtype.ext h.symm)).resolve_left hne_ab.symm
  have hp1 := T.inner_rot90_leftOppVertex_pos p q₁.1 q₁.2
  have hp2 := T.inner_rot90_leftOppVertex_pos p q₂.1 q₂.2
  rw [← opp heq hne'] at hp1; rw [← opp heq.symm hne'.symm, inner_rot90_comm] at hp2; linarith

private lemma rightFace_eq_of_eq {T : HyperbolicTriangulation} {p a b : T.vertices}
    {ha : T.oneSkeleton.Adj p a} {hb : T.oneSkeleton.Adj p b} (h : a = b) :
    T.rightFace p a ha = T.rightFace p b hb := by subst h; rfl

private lemma leftFace_eq_rightFace_nextNeighbor (T : HyperbolicTriangulation)
    (p : T.vertices) (q : T.oneSkeleton.neighborSet p) :
    T.leftFace p q.1 q.2 = T.rightFace p (T.nextNeighbor p q).1 (T.nextNeighbor p q).2 := by
  have hpos := T.inner_rot90_leftOppVertex_pos p q.1 q.2
  refine (T.existsUnique_rightFace p _ (T.nextNeighbor p q).2).choose_spec.2
    (T.leftFace p q.1 q.2) ⟨T.leftFace_mem p q.1 q.2, (T.mem_leftFace_self p q.1 q.2).1,
      (T.mem_leftFace_self p q.1 q.2).2.2, (q.1 : E₂), (T.mem_leftFace_self p q.1 q.2).2.1, ?_⟩
  rw [← inner_rot90_eq_det, inner_rot90_comm]
  change -inner ℝ (rot90 ((q.1 : E₂) - p)) (T.leftOppVertex p q.1 q.2 - p) < 0; linarith

/-- `T.nextNeighbor p` is a bijection on the neighbor set of `p`. -/
theorem bijective_nextNeighbor (T : HyperbolicTriangulation) (p : T.vertices) :
    Function.Bijective (T.nextNeighbor p) := by
  have : Finite (T.oneSkeleton.neighborSet p) := (T.finite_neighborSet p).to_subtype
  refine Finite.injective_iff_bijective.mp fun q₁ q₂ h ↦ T.leftFace_injective p ?_
  exact (T.leftFace_eq_rightFace_nextNeighbor p q₁).trans
    ((rightFace_eq_of_eq (congrArg Subtype.val h)).trans
      (T.leftFace_eq_rightFace_nextNeighbor p q₂).symm)

/-- In `leftFace p q`, `q` is adjacent in `T.oneSkeleton` to `T.nextNeighbor p q`. -/
theorem adj_nextNeighbor (T : HyperbolicTriangulation) (p : T.vertices)
    (q : T.oneSkeleton.neighborSet p) : T.oneSkeleton.Adj q.1 (T.nextNeighbor p q).1 := by
  have hpos := T.inner_rot90_leftOppVertex_pos p q.1 q.2
  have hne : (q.1 : E₂) ≠ T.leftOppVertex p q.1 q.2 := fun heq ↦ by
    rw [← heq, inner_rot90_self] at hpos; exact lt_irrefl _ hpos
  exact ⟨fun heq ↦ hne (congrArg Subtype.val heq), T.leftFace p q.1 q.2,
    T.leftFace_mem p q.1 q.2, (T.mem_leftFace_self p q.1 q.2).2.1,
    (T.mem_leftFace_self p q.1 q.2).2.2⟩

/-- Stepping counterclockwise twice around the boundary of `leftFace p q` returns to `p`. -/
theorem nextNeighbor_nextNeighbor (T : HyperbolicTriangulation) (p : T.vertices)
    (q : T.oneSkeleton.neighborSet p) :
    (T.nextNeighbor q.1 ⟨(T.nextNeighbor p q).1, T.adj_nextNeighbor p q⟩).1 = p := by
  let r : T.vertices := (T.nextNeighbor p q).1
  have hadj : T.oneSkeleton.Adj q.1 r := T.adj_nextNeighbor p q
  have hr_val : (r : E₂) = T.leftOppVertex p q.1 q.2 := T.val_nextNeighbor p q
  have hpos := T.inner_rot90_leftOppVertex_pos p q.1 q.2
  have hdet_rot : 0 < inner ℝ (rot90 ((r : E₂) - q.1)) ((p : E₂) - q.1) := by
    rw [inner_rot90_eq_det] at hpos ⊢; rw [hr_val]; simp only [PiLp.sub_apply] at hpos ⊢; linarith
  have hface : T.leftFace q.1 r hadj = T.leftFace p q.1 q.2 :=
    ((T.existsUnique_leftFace q.1 r hadj).choose_spec.2 (T.leftFace p q.1 q.2)
      ⟨T.leftFace_mem p q.1 q.2, (T.mem_leftFace_self p q.1 q.2).2.1,
        hr_val ▸ (T.mem_leftFace_self p q.1 q.2).2.2, (p : E₂),
        (T.mem_leftFace_self p q.1 q.2).1, by rwa [← inner_rot90_eq_det]⟩).symm
  have hp_mem : (p : E₂) ∈ T.leftFace q.1 r hadj := hface ▸ (T.mem_leftFace_self p q.1 q.2).1
  rw [T.leftFace_eq_triple q.1 r hadj] at hp_mem
  exact Subtype.ext (third_eq_of_det_ne_zero
    (by simpa [or_left_comm] using hp_mem :
      (p : E₂) ∈ ({(q.1 : E₂), (r : E₂), T.leftOppVertex q.1 r hadj} : Finset E₂))
    hdet_rot.ne').symm

private lemma isPreconnected_ball_sdiff_singleton (p : E₂) {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected (Metric.ball p δ \ {p}) := by
  have hrank : 1 < Module.rank ℝ E₂ := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  let e : E₂ := WithLp.toLp 2 ![1, 0]; let R : Set E₂ := (fun t : ℝ ↦ p + t • e) '' Ioo 0 δ
  have hR_pc : IsPreconnected R := isPreconnected_Ioo.image _
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hnorm_e : ∀ t ≥ (0 : ℝ), dist (p + t • e) p = t := fun t ht ↦ by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht, unit_e0_norm, mul_one]
  have hEq : Metric.ball p δ \ {p} = ⋃ r ∈ Ioo (0 : ℝ) δ, (R ∪ Metric.sphere p r) := by
    ext y; simp only [Set.mem_sdiff, Metric.mem_ball, Set.mem_singleton_iff, Set.mem_iUnion,
      Set.mem_union, exists_prop]
    refine ⟨fun ⟨hyδ, hyp⟩ ↦
      ⟨dist y p, ⟨dist_pos.mpr hyp, hyδ⟩, Or.inr (Metric.mem_sphere.mpr rfl)⟩, ?_⟩
    rintro ⟨r, ⟨hr0, hrδ⟩, ⟨t, ⟨ht0, htδ⟩, rfl⟩ | hyS⟩
    · exact ⟨by rwa [hnorm_e t ht0.le], fun h ↦ by linarith [hnorm_e t ht0.le, dist_eq_zero.mpr h]⟩
    · rw [Metric.mem_sphere] at hyS
      exact ⟨hyS ▸ hrδ, fun h ↦ by linarith [hyS, dist_eq_zero.mpr h]⟩
  rw [hEq, ← Set.sUnion_image]
  refine isPreconnected_sUnion (p + (δ / 2) • e) _
    (by rintro _ ⟨_, _, rfl⟩; exact Or.inl ⟨δ / 2, ⟨half_pos hδ, half_lt_self hδ⟩, rfl⟩) ?_
  rintro _ ⟨r, hr, rfl⟩
  exact hR_pc.union' ⟨p + r • e, ⟨r, hr, rfl⟩, Metric.mem_sphere.mpr (hnorm_e r hr.1.le)⟩
    (isPreconnected_sphere hrank p r)

/-- Every vertex link is a single cycle under `T.nextNeighbor p`. -/
theorem single_orbit_nextNeighbor (T : HyperbolicTriangulation) (p : T.vertices) :
    ∀ q₁ q₂ : T.oneSkeleton.neighborSet p, ∃ m : ℕ, (T.nextNeighbor p)^[m] q₁ = q₂ := by
  intro q₁ q₂; by_contra hnot
  let f := T.nextNeighbor p; have hf_inj : Function.Injective f := (T.bijective_nextNeighbor p).1
  let O : Set (T.oneSkeleton.neighborSet p) := {q | ∃ m : ℕ, f^[m] q₁ = q}
  have hO_fwd : ∀ q ∈ O, f q ∈ O :=
    fun q ⟨m, hm⟩ ↦ ⟨m + 1, by rw [Function.iterate_succ_apply', hm]⟩
  have hO_bwd : ∀ q, f q ∈ O → q ∈ O := fun q ⟨m, hm⟩ ↦ by
    cases m with
    | zero =>
      have : Finite (T.oneSkeleton.neighborSet p) := (T.finite_neighborSet p).to_subtype
      obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ f^[k] q₁)
      obtain ⟨d, hd, hcyc⟩ : ∃ d ≥ 1, f^[d] q₁ = q₁ := by
        rcases lt_or_gt_of_ne hij with h | h
        · exact ⟨j - i, Nat.sub_pos_of_lt h, Function.Injective.iterate hf_inj i
            (by rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le, heq])⟩
        · exact ⟨i - j, Nat.sub_pos_of_lt h, Function.Injective.iterate hf_inj j
            (by rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le, heq.symm])⟩
      rw [← Nat.succ_pred_eq_of_pos hd, Function.iterate_succ_apply'] at hcyc
      exact ⟨d.pred, hf_inj (hcyc.trans hm)⟩
    | succ k => exact ⟨k, hf_inj (by rw [← Function.iterate_succ_apply' f k q₁, hm])⟩
  let F₁ : Set (Finset E₂) := {t ∈ T.faces | (p : E₂) ∈ t ∧ ∃ q ∈ O, t = T.leftFace p q.1 q.2}
  let F₂ : Set (Finset E₂) := {t ∈ T.faces | (p : E₂) ∈ t ∧ t ∉ F₁}
  let U₁ : Set E₂ := ⋃ t ∈ F₁, convexHull ℝ (t : Set E₂)
  let U₂ : Set E₂ := ⋃ t ∈ F₂, convexHull ℝ (t : Set E₂)
  have hclosed : ∀ {S : Set (Finset E₂)}, (∀ t ∈ S, t ∈ T.faces ∧ (p : E₂) ∈ t) →
      IsClosed (⋃ t ∈ S, convexHull ℝ (t : Set E₂)) := fun hS ↦
    ((T.finite_incidentFaces p).subset hS).isClosed_biUnion
      fun t _ ↦ t.finite_toSet.isClosed_convexHull ℝ
  have hU₁_closed : IsClosed U₁ := hclosed fun _ ht ↦ ⟨ht.1, ht.2.1⟩
  have hU₂_closed : IsClosed U₂ := hclosed fun _ ht ↦ ⟨ht.1, ht.2.1⟩
  have hinter_sub : U₁ ∩ U₂ ⊆ {(p : E₂)} := by
    rintro x ⟨hx1, hx2⟩
    simp only [U₁, U₂, Set.mem_iUnion, exists_prop] at hx1 hx2
    obtain ⟨t₁, ht₁, hxt₁⟩ := hx1; obtain ⟨t₂, ht₂, hxt₂⟩ := hx2
    have hinter : x ∈ convexHull ℝ ((t₁ ∩ t₂ : Finset E₂) : Set E₂) := by
      rw [← T.inter_convexHull t₁ ht₁.1 t₂ ht₂.1]; exact ⟨hxt₁, hxt₂⟩
    have hcap_eq : t₁ ∩ t₂ = {(p : E₂)} := by
      by_contra hne_cap
      have hp_cap : (p : E₂) ∈ t₁ ∩ t₂ := Finset.mem_inter.mpr ⟨ht₁.2.1, ht₂.2.1⟩
      obtain ⟨w, hw_cap, hwp⟩ : ∃ w ∈ t₁ ∩ t₂, w ≠ (p : E₂) := by
        by_contra hall; push Not at hall; apply hne_cap; ext v
        simp only [Finset.mem_singleton]; exact ⟨fun hv ↦ hall v hv, fun hv ↦ hv ▸ hp_cap⟩
      obtain ⟨hw₁, hw₂⟩ := Finset.mem_inter.mp hw_cap
      let qw : T.oneSkeleton.neighborSet p :=
        ⟨⟨w, (T.mem_vertices_iff w).mpr ⟨t₁, ht₁.1, hw₁⟩⟩, T.mk_adj ht₁.1 ht₁.2.1 hw₁ hwp⟩
      have ht₁_lr := T.eq_leftFace_or_rightFace p qw.1 qw.2 ht₁.1 ht₁.2.1 hw₁
      have ht₂_lr := T.eq_leftFace_or_rightFace p qw.1 qw.2 ht₂.1 ht₂.2.1 hw₂
      have hne_t : t₁ ≠ t₂ := fun h ↦ ht₂.2.2 (h ▸ ht₁)
      have hLneR : T.leftFace p qw.1 qw.2 ≠ T.rightFace p qw.1 qw.2 := fun h ↦ by
        have hm : T.leftOppVertex p qw.1 qw.2 ∈ T.rightFace p qw.1 qw.2 :=
          h ▸ (T.mem_leftFace_self p qw.1 qw.2).2.2
        rw [T.rightFace_eq_triple p qw.1 qw.2] at hm
        have heq := third_eq_of_det_ne_zero hm (T.inner_rot90_leftOppVertex_pos p qw.1 qw.2).ne'
        linarith [T.inner_rot90_leftOppVertex_pos p qw.1 qw.2,
          heq ▸ T.inner_rot90_rightOppVertex_neg p qw.1 qw.2]
      obtain ⟨q₀, hq₀O, ht₁_eq⟩ := ht₁.2.2
      rcases ht₁_lr with ht₁L | ht₁R
      · have ht₂R := ht₂_lr.resolve_left fun ht₂L ↦ hne_t (ht₁L.trans ht₂L.symm)
        have hqwO : qw ∈ O := (T.leftFace_injective p (ht₁L.symm.trans ht₁_eq)) ▸ hq₀O
        obtain ⟨qr, hqr⟩ := (T.bijective_nextNeighbor p).2 qw
        have hqr_face : T.leftFace p qr.1 qr.2 = t₂ := by
          rw [T.leftFace_eq_rightFace_nextNeighbor p qr]
          exact (rightFace_eq_of_eq (congrArg Subtype.val hqr)).trans ht₂R.symm
        exact ht₂.2.2 ⟨ht₂.1, ht₂.2.1, qr,
          hO_bwd qr (show T.nextNeighbor p qr ∈ O from hqr ▸ hqwO), hqr_face.symm⟩
      · have ht₂L := ht₂_lr.resolve_right fun ht₂R ↦ hne_t (ht₁R.trans ht₂R.symm)
        have hw_mem : w ∈ T.leftFace p q₀.1 q₀.2 := ht₁_eq ▸ hw₁
        rw [T.leftFace_eq_triple p q₀.1 q₀.2] at hw_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
        have hqw_eq : qw = f q₀ := Subtype.ext (Subtype.ext
          ((hw_mem.resolve_left hwp).resolve_left fun h ↦ hLneR (by
            have hqq : qw = q₀ := Subtype.ext (Subtype.ext h)
            rw [hqq, ← ht₁_eq, ht₁R, hqq])))
        exact ht₂.2.2 ⟨ht₂.1, ht₂.2.1, f q₀, hO_fwd q₀ hq₀O, hqw_eq ▸ ht₂L⟩
    simpa [hcap_eq] using hinter
  obtain ⟨δ, hδ_pos, _, hball_star⟩ := T.exists_ball_subset_star p
  have hunion : Metric.ball (p : E₂) δ ⊆ U₁ ∪ U₂ := fun z hz ↦ by
    obtain ⟨t, ⟨ht, hpt⟩, hzt⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hball_star hz
    by_cases ht1 : t ∈ F₁ <;> [exact Or.inl (Set.mem_biUnion ht1 hzt);
      exact Or.inr (Set.mem_biUnion ⟨ht, hpt, ht1⟩ hzt)]
  have hseg : ∀ q : T.oneSkeleton.neighborSet p, ∃ z ∈ Metric.ball (p : E₂) δ \ {(p : E₂)},
      z ∈ convexHull ℝ (T.leftFace p q.1 q.2 : Set E₂) := fun q ↦ by
    have hnp : 0 < ‖(q.1 : E₂) - p‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ q.2.1 (Subtype.ext h).symm)
    let s := min (1 / 2 : ℝ) (δ / (2 * ‖(q.1 : E₂) - p‖)); have hs : 0 < s := by positivity
    have hd : dist ((1 - s) • (p : E₂) + s • (q.1 : E₂)) p = s * ‖(q.1 : E₂) - p‖ := by
      rw [dist_eq_norm, show (1 - s) • (p : E₂) + s • (q.1 : E₂) - p = s • ((q.1 : E₂) - p)
        by module, norm_smul, Real.norm_of_nonneg hs.le]
    refine ⟨_, ⟨by rw [Metric.mem_ball, hd]; calc
        s * ‖(q.1 : E₂) - p‖ ≤ (δ / (2 * ‖(q.1 : E₂) - p‖)) * ‖(q.1 : E₂) - p‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ = δ / 2 := by field_simp [hnp.ne']
        _ < δ := half_lt_self hδ_pos, dist_pos.mp (by rw [hd]; positivity)⟩,
      (convex_convexHull ℝ _) (subset_convexHull ℝ _ (T.mem_leftFace_self p q.1 q.2).1)
        (subset_convexHull ℝ _ (T.mem_leftFace_self p q.1 q.2).2.1)
        (by linarith [min_le_left (1 / 2 : ℝ) (δ / (2 * ‖(q.1 : E₂) - p‖))]) hs.le (by ring)⟩
  have ht₁_F₁ : T.leftFace p q₁.1 q₁.2 ∈ F₁ :=
    ⟨T.leftFace_mem p q₁.1 q₁.2, (T.mem_leftFace_self p q₁.1 q₁.2).1, q₁, ⟨0, rfl⟩, rfl⟩
  have ht₂_F₂ : T.leftFace p q₂.1 q₂.2 ∈ F₂ :=
    ⟨T.leftFace_mem p q₂.1 q₂.2, (T.mem_leftFace_self p q₂.1 q₂.2).1,
      fun ⟨_, _, q, hqO, heq⟩ ↦ hnot (T.leftFace_injective p heq ▸ hqO)⟩
  obtain ⟨z₁, ⟨hz₁_B, hz₁_ne⟩, hz₁_conv⟩ := hseg q₁
  obtain ⟨z₂, ⟨hz₂_B, hz₂_ne⟩, hz₂_conv⟩ := hseg q₂
  rcases isPreconnected_ball_sdiff_singleton (p : E₂) hδ_pos U₁ᶜ U₂ᶜ
    hU₁_closed.isOpen_compl hU₂_closed.isOpen_compl
    (fun z ⟨_, hz_ne⟩ ↦ by
      by_contra hz_not; simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hz_not
      exact hz_ne (hinter_sub hz_not))
    ⟨z₂, ⟨hz₂_B, hz₂_ne⟩,
      fun hz₂_U₁ ↦ hz₂_ne (hinter_sub ⟨hz₂_U₁, Set.mem_biUnion ht₂_F₂ hz₂_conv⟩)⟩
    ⟨z₁, ⟨hz₁_B, hz₁_ne⟩,
      fun hz₁_U₂ ↦ hz₁_ne (hinter_sub ⟨Set.mem_biUnion ht₁_F₁ hz₁_conv, hz₁_U₂⟩)⟩
    with ⟨z, ⟨hzB, _⟩, hz1, hz2⟩
  exact (hunion hzB).elim hz1 hz2

private lemma sin_ge_sin_of_mem_Icc_pi_sub {θ₀ φ : ℝ} (hθ₀ : 0 < θ₀) (hpi : θ₀ < Real.pi / 2)
    (h1 : θ₀ ≤ φ) (h2 : φ ≤ Real.pi - θ₀) : Real.sin θ₀ ≤ Real.sin φ := by
  by_cases hhalf : φ ≤ Real.pi / 2
  · exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], hpi.le⟩ ⟨by linarith [Real.pi_pos], hhalf⟩ h1
  · rw [← Real.sin_pi_sub φ]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], hpi.le⟩ ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)

/-- Uniform hyperbolic edge-length and side-ratio upper bounds from a lower angle bound `θ₀ > 0`. -/
theorem cosh_hyperbolicEdgeLength_le_of_angle_ge (T : HyperbolicTriangulation)
    {u v w : T.vertices} {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hu : θ₀ ≤ T.hyperbolicInteriorAngle u v w)
    (hv : θ₀ ≤ T.hyperbolicInteriorAngle v w u)
    (hw : θ₀ ≤ T.hyperbolicInteriorAngle w u v) :
    Real.cosh (T.hyperbolicEdgeLength u v) ≤ 2 / Real.sin θ₀ ^ 2 ∧
      Real.sinh (T.hyperbolicEdgeLength u w) / Real.sinh (T.hyperbolicEdgeLength u v) ≤
        (Real.sin θ₀)⁻¹ ∧
      0 < T.hyperbolicEdgeLength u v ∧
      T.hyperbolicEdgeLength u v ≤ Real.arcosh (2 / Real.sin θ₀ ^ 2) := by
  let p := T.hyperboloidPoint u; let q := T.hyperboloidPoint v; let r := T.hyperboloidPoint w
  have hpq : p ≠ q := T.hyperboloidPoint_injective.ne huv
  have hqr : q ≠ r := T.hyperboloidPoint_injective.ne hvw
  have hrp : r ≠ p := T.hyperboloidPoint_injective.ne hwu
  let α := hyperboloidAngle p q r; let β := hyperboloidAngle q r p
  let γ := hyperboloidAngle r p q
  have hα_ge : θ₀ ≤ α := hu; have hβ_ge : θ₀ ≤ β := hv; have hγ_ge : θ₀ ≤ γ := hw
  have hnc : IsNoncollinearTriple p q r := by
    by_contra hnot
    have hlt_pi : ¬ (α < Real.pi) := fun hlt ↦
      hnot ((TauCeti.Hyperboloid.isNoncollinearTriple_iff_angle_mem_Ioo p q r).mpr
        ⟨hpq.symm, hrp, lt_of_lt_of_le hθ₀ hα_ge, hlt⟩)
    have hsum := (TauCeti.Hyperboloid.hyperboloidAngle_eq_pi_iff hpq.symm hrp).mp
      (le_antisymm (TauCeti.Hyperboloid.hyperboloidAngle_le_pi p q r) (not_lt.mp hlt_pi))
    have hβ_zero : β = 0 := (TauCeti.Hyperboloid.hyperboloidAngle_eq_zero_iff hqr.symm hpq).mpr
      (by rw [TauCeti.Hyperboloid.hyperboloidDist_comm r p,
            TauCeti.Hyperboloid.hyperboloidDist_comm q p, hsum, add_sub_cancel_left,
            abs_of_nonneg (TauCeti.Hyperboloid.hyperboloidDist_nonneg p r)])
    linarith
  have hsum_lt : α + β + γ < Real.pi := TauCeti.Hyperboloid.hyperboloidAngle_sum_lt_pi hnc
  have hθ₀_pi2 : θ₀ < Real.pi / 2 := by linarith
  have hsin_pos : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hsinα := sin_ge_sin_of_mem_Icc_pi_sub hθ₀ hθ₀_pi2 hα_ge (by linarith)
  have hsinβ := sin_ge_sin_of_mem_Icc_pi_sub hθ₀ hθ₀_pi2 hβ_ge (by linarith)
  have hsinγ := sin_ge_sin_of_mem_Icc_pi_sub hθ₀ hθ₀_pi2 hγ_ge (by linarith)
  have hcosh_le : Real.cosh (T.hyperbolicEdgeLength u v) ≤ 2 / Real.sin θ₀ ^ 2 := by
    rw [← T.hyperboloidDist_hyperboloidPoint u v]
    change Real.cosh (hyperboloidDist p q) ≤ _
    rw [TauCeti.Hyperboloid.cosh_hyperboloidDist_eq_second_law_of_cosines hnc.rot.rot]
    refine div_le_div₀ (by norm_num) ?_ (sq_pos_of_pos hsin_pos) ?_
    · nlinarith [Real.neg_one_le_cos α, Real.cos_le_one α, Real.neg_one_le_cos β,
        Real.cos_le_one β, Real.cos_le_one γ]
    · rw [sq]; exact mul_le_mul hsinα hsinβ hsin_pos.le (le_trans hsin_pos.le hsinα)
  have hduv_pos : 0 < T.hyperbolicEdgeLength u v := (T.hyperbolicEdgeLength_pos_iff u v).mpr huv
  have hratio_le : Real.sinh (T.hyperbolicEdgeLength u w) / Real.sinh (T.hyperbolicEdgeLength u v) ≤
      (Real.sin θ₀)⁻¹ := by
    have hsines := TauCeti.Hyperboloid.sinh_div_sin_hyperboloidAngle_eq_right hnc
    have hratio_eq : Real.sinh (T.hyperbolicEdgeLength u w) /
        Real.sinh (T.hyperbolicEdgeLength u v) = Real.sin β / Real.sin γ := by
      rw [← T.hyperboloidDist_hyperboloidPoint u w, ← T.hyperboloidDist_hyperboloidPoint u v]
      have hsh_q_pos : 0 < Real.sinh (hyperboloidDist p q) := by
        rw [T.hyperboloidDist_hyperboloidPoint u v]; exact Real.sinh_pos_iff.mpr hduv_pos
      rw [div_eq_div_iff hsh_q_pos.ne' (lt_of_lt_of_le hsin_pos hsinγ).ne']
      linarith [(div_eq_div_iff (lt_of_lt_of_le hsin_pos hsinβ).ne'
        (lt_of_lt_of_le hsin_pos hsinγ).ne').mp hsines]
    rw [hratio_eq, ← one_div]; exact div_le_div₀ zero_le_one (Real.sin_le_one β) hsin_pos hsinγ
  have hlen_le : T.hyperbolicEdgeLength u v ≤ Real.arcosh (2 / Real.sin θ₀ ^ 2) := by
    rw [← Real.arcosh_cosh hduv_pos.le]
    exact (Real.arcosh_le_arcosh (Real.cosh_pos _) (by positivity)).mpr hcosh_le
  exact ⟨hcosh_le, hratio_le, hduv_pos, hlen_le⟩

end HyperbolicTriangulation

end HyperbolicGeometry
