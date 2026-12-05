module

public import PaperLib.Geometry.Euclidean.PlanarTriangulation.Basic
public import PaperLib.Geometry.Hyperbolic.Triangulation

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Cyclic Vertex Links and Planar-to-Hyperbolic Combinatorial Isomorphism

This module proves single-orbit cyclic vertex-link properties for locally finite geometric
triangulations of `ℝ²` (`PlanarTriangulation.nextNeighbor`, `bijective_nextNeighbor`,
`adj_nextNeighbor`, `nextNeighbor_nextNeighbor`, `single_orbit_nextNeighbor`), and constructs a
combinatorial isomorphism between any two `k`-regular (`k ≥ 3`) planar and hyperbolic
triangulations (`PaperLib.EuclideanGeometry.PlanarToHyperbolicIso`,
`PaperLib.EuclideanGeometry.exists_planarToHyperbolicIso_pointing`,
`PaperLib.EuclideanGeometry.exists_planarToHyperbolicIso`) via dart transport and Lebesgue-number
grid homotopy. All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.EuclideanGeometry.PlanarTriangulation.nextNeighbor`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.val_nextNeighbor`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.bijective_nextNeighbor`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.adj_nextNeighbor`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.nextNeighbor_nextNeighbor`,
  `PaperLib.EuclideanGeometry.PlanarTriangulation.single_orbit_nextNeighbor`: cyclic
  counterclockwise vertex-link permutation for planar triangulations.
* `PaperLib.EuclideanGeometry.PlanarToHyperbolicIso`: combinatorial isomorphism preserving
  adjacency, triangular faces, and counterclockwise `leftOppVertex`.
* `PaperLib.EuclideanGeometry.exists_planarToHyperbolicIso_pointing`,
  `PaperLib.EuclideanGeometry.exists_planarToHyperbolicIso`: existence of a combinatorial
  isomorphism between `k`-regular (`k ≥ 3`) planar and hyperbolic triangulations.
-/

public section

namespace PaperLib.EuclideanGeometry

open scoped InnerProductSpace
open _root_.HyperbolicGeometry (HyperbolicTriangulation)

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private abbrev mkE2 (x y : ℝ) : E₂ := WithLp.toLp 2 ![x, y]

private lemma e2_ext {x y : E₂} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

/-! ### Section 1: Cyclic Vertex Links for Planar Triangulations -/

private lemma sum_filter_inter_eq {M : Type*} [AddCommMonoid M] {t₀ t : Finset E₂} (f : E₂ → M) :
    ∑ v ∈ Finset.univ.filter (fun v : t₀ ↦ (v : E₂) ∈ t), f v = ∑ y ∈ t₀ ∩ t, f y := by
  classical
  exact Finset.sum_bij (fun v _ ↦ (v : E₂))
    (fun v hv ↦ Finset.mem_inter.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩)
    (fun _ _ _ _ huv ↦ Subtype.ext huv) (fun y hy ↦ ⟨⟨y, (Finset.mem_inter.mp hy).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hy).2⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma mem_face_of_barycentric_pos {t₀ t : Finset E₂}
    (ht₀ : AffineIndependent ℝ (fun v : t₀ ↦ (v : E₂)))
    (hinter : convexHull ℝ (t₀ : Set E₂) ∩ convexHull ℝ (t : Set E₂) =
      convexHull ℝ ((t₀ ∩ t : Finset E₂) : Set E₂))
    {w : t₀ → ℝ} (hw0 : ∀ v, 0 ≤ w v) (hw1 : ∑ v : t₀, w v = 1)
    (hx : (∑ v : t₀, w v • (v : E₂)) ∈ convexHull ℝ (t : Set E₂))
    {p : t₀} (hwp : 0 < w p) : (p : E₂) ∈ t := by
  classical
  have hx₀ : (∑ v : t₀, w v • (v : E₂)) ∈ convexHull ℝ (t₀ : Set E₂) := by
    have hm := affineCombination_mem_convexHull (s := Finset.univ)
      (v := fun v : t₀ ↦ (v : E₂)) (w := w) (fun v _ ↦ hw0 v) hw1
    rw [affineCombination_eq_centerMass hw1, Finset.centerMass_eq_of_sum_1 _ _ hw1] at hm
    simpa [Subtype.range_coe] using hm
  have hcap : (∑ v : t₀, w v • (v : E₂)) ∈ convexHull ℝ ((t₀ ∩ t : Finset E₂) : Set E₂) :=
    hinter ▸ ⟨hx₀, hx⟩
  rw [Finset.mem_convexHull'] at hcap; obtain ⟨w', _, hw'1, hw'x⟩ := hcap
  let w'' : t₀ → ℝ := fun v ↦ if (v : E₂) ∈ t then w' v else 0
  have hw''1 : ∑ v : t₀, w'' v = 1 := by
    change ∑ v : t₀, (if (v : E₂) ∈ t then w' v else 0) = 1
    rw [← Finset.sum_filter, sum_filter_inter_eq w', hw'1]
  have hw''x : ∑ v : t₀, w'' v • (v : E₂) = ∑ v : t₀, w v • (v : E₂) := by
    simp_rw [show ∀ v : t₀, w'' v • (v : E₂) = if (v : E₂) ∈ t then w' v • (v : E₂) else 0
      from fun v ↦ by simp [w'', ite_smul]]
    rw [← Finset.sum_filter, sum_filter_inter_eq (fun y ↦ w' y • y), hw'x]
  have haff : Finset.univ.affineCombination ℝ (fun v : t₀ ↦ (v : E₂)) w'' =
      Finset.univ.affineCombination ℝ (fun v : t₀ ↦ (v : E₂)) w := by
    rw [affineCombination_eq_centerMass hw''1, Finset.centerMass_eq_of_sum_1 _ _ hw''1,
      affineCombination_eq_centerMass hw1, Finset.centerMass_eq_of_sum_1 _ _ hw1, hw''x]
  have heq := (ht₀.affineCombination_eq_iff_eq hw''1 hw1).mp haff p (Finset.mem_univ p)
  by_contra hpt; have : w'' p = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hpt h); linarith

private lemma mem_face_of_vertex_mem_convexHull {t₀ t : Finset E₂}
    (ht₀ : AffineIndependent ℝ (fun v : t₀ ↦ (v : E₂)))
    (hinter : convexHull ℝ (t₀ : Set E₂) ∩ convexHull ℝ (t : Set E₂) =
      convexHull ℝ ((t₀ ∩ t : Finset E₂) : Set E₂))
    {p : E₂} (hpt₀ : p ∈ t₀) (hpt : p ∈ convexHull ℝ (t : Set E₂)) : p ∈ t := by
  classical
  exact mem_face_of_barycentric_pos ht₀ hinter (fun v ↦ by split_ifs <;> norm_num) (by simp)
    (by simpa [ite_smul] using hpt :
      (∑ v : t₀, (if v = ⟨p, hpt₀⟩ then (1 : ℝ) else 0) • (v : E₂)) ∈ _)
    (p := ⟨p, hpt₀⟩) (by simp)

private lemma exists_ball_avoiding_faces {U : Set E₂} {faces : Set (Finset E₂)}
    (hU : ⋃ t ∈ faces, convexHull ℝ (t : Set E₂) = U)
    (hloc : ∀ c r, Metric.closedBall c r ⊆ U →
      {t ∈ faces | (convexHull ℝ (t : Set E₂) ∩ Metric.closedBall c r).Nonempty}.Finite)
    {x : E₂} {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall x r ⊆ U)
    {p : E₂} (hp : ∀ t ∈ faces, x ∈ convexHull ℝ (t : Set E₂) → p ∈ t) :
    ∃ δ > 0, Metric.ball x δ ⊆ U ∧
      Metric.ball x δ ⊆ ⋃ t ∈ {t ∈ faces | p ∈ t}, convexHull ℝ (t : Set E₂) ∧
      ∀ y ∈ Metric.ball x δ, ∀ t ∈ faces, y ∈ convexHull ℝ (t : Set E₂) → p ∈ t := by
  classical
  let F : Set (Finset E₂) :=
    {t ∈ faces | (convexHull ℝ (t : Set E₂) ∩ Metric.closedBall x r).Nonempty ∧ p ∉ t}
  have hxK : x ∉ ⋃ t ∈ F, convexHull ℝ (t : Set E₂) := by
    simp only [Set.mem_iUnion, exists_prop]
    rintro ⟨t, ⟨ht, _, hpt⟩, hxt⟩; exact hpt (hp t ht hxt)
  have hF_fin : F.Finite := (hloc x r hsub).subset fun _ ht ↦ ⟨ht.1, ht.2.1⟩
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.mp (hF_fin.isClosed_biUnion fun t _ ↦
    t.finite_toSet.isClosed_convexHull ℝ).isOpen_compl x hxK
  have hmem : ∀ y ∈ Metric.ball x (min ε r), ∀ t ∈ faces, y ∈ convexHull ℝ (t : Set E₂) → p ∈ t :=
    fun y hy t ht hyt ↦ by
      by_contra hpt
      exact hεs ((Metric.mem_ball.mp hy).trans_le (min_le_left _ _)) (Set.mem_biUnion
        ⟨ht, ⟨y, hyt, (Metric.mem_ball.mp hy).le.trans (min_le_right _ _)⟩, hpt⟩ hyt)
  refine ⟨min ε r, lt_min hε hr, fun _ hy ↦
    hsub ((Metric.mem_ball.mp hy).le.trans (min_le_right _ _)), fun y hy ↦ ?_, hmem⟩
  have hyU : y ∈ ⋃ t ∈ faces, convexHull ℝ (t : Set E₂) :=
    hU.symm ▸ hsub ((Metric.mem_ball.mp hy).le.trans (min_le_right _ _))
  simp only [Set.mem_iUnion, exists_prop] at hyU ⊢
  obtain ⟨t, ht, hyt⟩ := hyU; exact ⟨t, ⟨ht, hmem y hy t ht hyt⟩, hyt⟩

namespace PlanarTriangulation

private lemma third_eq_of_det_ne_zero {p q r s : E₂}
    (hr : r ∈ ({p, q, s} : Finset E₂)) (hdet : inner ℝ (rot90 (q - p)) (r - p) ≠ 0) : r = s := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · simp at hdet
  · exact False.elim (hdet (inner_rot90_self _))
  · rfl

private lemma mem_leftFace_self (T : PlanarTriangulation) (p q : T.vertices)
    (h : T.oneSkeleton.Adj p q) : (p : E₂) ∈ T.leftFace p q h ∧ (q : E₂) ∈ T.leftFace p q h ∧
      T.leftOppVertex p q h ∈ T.leftFace p q h := by rw [T.leftFace_eq_triple p q h]; simp

/-- Cyclic counterclockwise step around `p` sending a neighbor `q` to
`T.leftOppVertex p q h`. -/
noncomputable def nextNeighbor (T : PlanarTriangulation) (p : T.vertices) :
    T.oneSkeleton.neighborSet p → T.oneSkeleton.neighborSet p := fun q ↦
  ⟨⟨T.leftOppVertex p q.1 q.2, T.leftOppVertex_mem_vertices p q.1 q.2⟩, by
    have hpos := T.inner_rot90_leftOppVertex_pos p q.1 q.2
    have hne : T.leftOppVertex p q.1 q.2 ≠ (p : E₂) := fun heq ↦ by
      rw [heq, sub_self, inner_zero_right] at hpos; exact lt_irrefl _ hpos
    exact (T.oneSkeleton_adj_iff _ _).mpr ⟨fun heq ↦ hne (congrArg Subtype.val heq).symm,
      T.leftFace p q.1 q.2, T.leftFace_mem p q.1 q.2, (T.mem_leftFace_self p q.1 q.2).1,
      (T.mem_leftFace_self p q.1 q.2).2.2⟩⟩

@[simp] theorem val_nextNeighbor (T : PlanarTriangulation) (p : T.vertices)
    (q : T.oneSkeleton.neighborSet p) :
    ((T.nextNeighbor p q).1 : EuclideanSpace ℝ (Fin 2)) = T.leftOppVertex p q.1 q.2 := by rfl

private lemma leftFace_injective (T : PlanarTriangulation) (p : T.vertices) :
    Function.Injective (fun q : T.oneSkeleton.neighborSet p ↦ T.leftFace p q.1 q.2) := by
  intro q₁ q₂ heq; dsimp only at heq; by_contra hne
  have hne' : (q₁.1 : E₂) ≠ (q₂.1 : E₂) := fun h ↦ hne (Subtype.ext (Subtype.ext h))
  have opp {a b : T.oneSkeleton.neighborSet p}
      (hab : T.leftFace p a.1 a.2 = T.leftFace p b.1 b.2) (hne_ab : (a.1 : E₂) ≠ (b.1 : E₂)) :
      (b.1 : E₂) = T.leftOppVertex p a.1 a.2 := by
    have hm : (b.1 : E₂) ∈ T.leftFace p a.1 a.2 := hab ▸ (T.mem_leftFace_self p b.1 b.2).2.1
    rw [T.leftFace_eq_triple p a.1 a.2] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact (hm.resolve_left fun h ↦ b.2.ne (Subtype.ext h.symm)).resolve_left hne_ab.symm
  have hp1 := T.inner_rot90_leftOppVertex_pos p q₁.1 q₁.2
  have hp2 := T.inner_rot90_leftOppVertex_pos p q₂.1 q₂.2
  rw [← opp heq hne'] at hp1; rw [← opp heq.symm hne'.symm, inner_rot90_comm] at hp2; linarith

private lemma rightFace_eq_of_eq {T : PlanarTriangulation} {p a b : T.vertices}
    {ha : T.oneSkeleton.Adj p a} {hb : T.oneSkeleton.Adj p b} (h : a = b) :
    T.rightFace p a ha = T.rightFace p b hb := by subst h; rfl

private lemma leftFace_eq_rightFace_nextNeighbor (T : PlanarTriangulation)
    (p : T.vertices) (q : T.oneSkeleton.neighborSet p) :
    T.leftFace p q.1 q.2 = T.rightFace p (T.nextNeighbor p q).1 (T.nextNeighbor p q).2 := by
  have hpos := T.inner_rot90_leftOppVertex_pos p q.1 q.2
  have hneg : inner ℝ (rot90 (((T.nextNeighbor p q).1 : E₂) - p)) ((q.1 : E₂) - p) < 0 := by
    rw [T.val_nextNeighbor p q, inner_rot90_comm]; linarith
  refine (T.eq_leftFace_or_rightFace p (T.nextNeighbor p q).1 (T.nextNeighbor p q).2
    (T.leftFace_mem p q.1 q.2) (T.mem_leftFace_self p q.1 q.2).1
    (T.val_nextNeighbor p q ▸ (T.mem_leftFace_self p q.1 q.2).2.2)).resolve_left fun hL ↦ ?_
  have hqm : (q.1 : E₂) ∈ T.leftFace p (T.nextNeighbor p q).1 (T.nextNeighbor p q).2 :=
    hL ▸ (T.mem_leftFace_self p q.1 q.2).2.1
  rw [T.leftFace_eq_triple p (T.nextNeighbor p q).1 (T.nextNeighbor p q).2] at hqm
  have hqeq := third_eq_of_det_ne_zero hqm hneg.ne
  linarith [T.inner_rot90_leftOppVertex_pos p (T.nextNeighbor p q).1 (T.nextNeighbor p q).2,
    hqeq ▸ hneg]

/-- `T.nextNeighbor p` is a bijection on the neighbor set of `p`. -/
theorem bijective_nextNeighbor (T : PlanarTriangulation) (p : T.vertices) :
    Function.Bijective (T.nextNeighbor p) := by
  have : Finite (T.oneSkeleton.neighborSet p) := (T.finite_neighborSet p).to_subtype
  exact Finite.injective_iff_bijective.mp fun q₁ q₂ h ↦ T.leftFace_injective p
    ((T.leftFace_eq_rightFace_nextNeighbor p q₁).trans
      ((rightFace_eq_of_eq (congrArg Subtype.val h)).trans
        (T.leftFace_eq_rightFace_nextNeighbor p q₂).symm))

/-- In `leftFace p q`, `q` is adjacent in `T.oneSkeleton` to `T.nextNeighbor p q`. -/
theorem adj_nextNeighbor (T : PlanarTriangulation) (p : T.vertices)
    (q : T.oneSkeleton.neighborSet p) : T.oneSkeleton.Adj q.1 (T.nextNeighbor p q).1 := by
  have hpos := T.inner_rot90_leftOppVertex_pos p q.1 q.2
  have hne : (q.1 : E₂) ≠ T.leftOppVertex p q.1 q.2 := fun heq ↦ by
    rw [← heq, inner_rot90_self] at hpos; exact lt_irrefl _ hpos
  exact (T.oneSkeleton_adj_iff _ _).mpr ⟨fun heq ↦ hne (congrArg Subtype.val heq),
    T.leftFace p q.1 q.2, T.leftFace_mem p q.1 q.2,
    (T.mem_leftFace_self p q.1 q.2).2.1, (T.mem_leftFace_self p q.1 q.2).2.2⟩

/-- Stepping counterclockwise twice around the boundary of `leftFace p q` returns to `p`. -/
theorem nextNeighbor_nextNeighbor (T : PlanarTriangulation) (p : T.vertices)
    (q : T.oneSkeleton.neighborSet p) :
    (T.nextNeighbor q.1 ⟨(T.nextNeighbor p q).1, T.adj_nextNeighbor p q⟩).1 = p := by
  let r : T.vertices := (T.nextNeighbor p q).1; have hadj := T.adj_nextNeighbor p q
  have hr_val : (r : E₂) = T.leftOppVertex p q.1 q.2 := T.val_nextNeighbor p q
  have hpos := T.inner_rot90_leftOppVertex_pos p q.1 q.2
  have hdet_rot : 0 < inner ℝ (rot90 ((r : E₂) - q.1)) ((p : E₂) - q.1) := by
    rw [inner_rot90_eq_det] at hpos ⊢; rw [hr_val]; simp only [PiLp.sub_apply] at hpos ⊢; linarith
  have hface : T.leftFace q.1 r hadj = T.leftFace p q.1 q.2 := by
    refine ((T.eq_leftFace_or_rightFace q.1 r hadj (T.leftFace_mem p q.1 q.2)
      (T.mem_leftFace_self p q.1 q.2).2.1
      (hr_val ▸ (T.mem_leftFace_self p q.1 q.2).2.2)).resolve_right fun hR ↦ ?_).symm
    have hpm : (p : E₂) ∈ T.rightFace q.1 r hadj := hR ▸ (T.mem_leftFace_self p q.1 q.2).1
    rw [T.rightFace_eq_triple q.1 r hadj] at hpm
    have hpeq := third_eq_of_det_ne_zero hpm hdet_rot.ne'
    linarith [T.inner_rot90_rightOppVertex_neg q.1 r hadj, hpeq ▸ hdet_rot]
  have hp_mem : (p : E₂) ∈ T.leftFace q.1 r hadj := hface ▸ (T.mem_leftFace_self p q.1 q.2).1
  rw [T.leftFace_eq_triple q.1 r hadj] at hp_mem
  exact Subtype.ext (third_eq_of_det_ne_zero (by simpa [or_left_comm] using hp_mem :
    (p : E₂) ∈ ({(q.1 : E₂), (r : E₂), T.leftOppVertex q.1 r hadj} : Finset E₂))
    hdet_rot.ne').symm

private lemma isPreconnected_ball_sdiff_singleton (p : E₂) {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected (Metric.ball p δ \ {p}) := by
  have hrank : 1 < Module.rank ℝ E₂ := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  let e : E₂ := mkE2 1 0
  have hne_e : ‖e‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, e]
  let R : Set E₂ := (fun t : ℝ ↦ p + t • e) '' Set.Ioo 0 δ
  have hR_pc : IsPreconnected R := isPreconnected_Ioo.image _
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hnorm_e (t : ℝ) (ht : 0 ≤ t) : dist (p + t • e) p = t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht, hne_e, mul_one]
  have hEq : Metric.ball p δ \ {p} = ⋃ r ∈ Set.Ioo (0 : ℝ) δ, (R ∪ Metric.sphere p r) := by
    ext y; simp only [Set.mem_sdiff, Metric.mem_ball, Set.mem_singleton_iff, Set.mem_iUnion,
      Set.mem_union, exists_prop]
    refine ⟨fun ⟨hyδ, hyp⟩ ↦ ⟨dist y p, ⟨dist_pos.mpr hyp, hyδ⟩,
      Or.inr (Metric.mem_sphere.mpr rfl)⟩, ?_⟩
    rintro ⟨r, ⟨hr0, hrδ⟩, ⟨t, ⟨ht0, htδ⟩, rfl⟩ | hyS⟩
    · exact ⟨by rwa [hnorm_e t ht0.le],
        fun h ↦ by linarith [hnorm_e t ht0.le, dist_eq_zero.mpr h]⟩
    · rw [Metric.mem_sphere] at hyS
      exact ⟨hyS ▸ hrδ, fun h ↦ by linarith [hyS, dist_eq_zero.mpr h]⟩
  rw [hEq, ← Set.sUnion_image]
  refine isPreconnected_sUnion (p + (δ / 2) • e)
    ((fun r ↦ R ∪ Metric.sphere p r) '' Set.Ioo 0 δ)
    (by rintro _ ⟨_, _, rfl⟩; exact Or.inl ⟨δ / 2, ⟨half_pos hδ, half_lt_self hδ⟩, rfl⟩)
    fun _ ⟨r, hr, heq⟩ ↦ heq ▸ hR_pc.union'
      ⟨p + r • e, ⟨r, hr, rfl⟩, Metric.mem_sphere.mpr (hnorm_e r hr.1.le)⟩
      (isPreconnected_sphere hrank p r)

/-- Every vertex link of a planar triangulation is a single cycle under `T.nextNeighbor p`. -/
theorem single_orbit_nextNeighbor (T : PlanarTriangulation) (p : T.vertices) :
    ∀ q₁ q₂ : T.oneSkeleton.neighborSet p, ∃ m : ℕ, (T.nextNeighbor p)^[m] q₁ = q₂ := by
  intro q₁ q₂; by_contra hnot
  let f := T.nextNeighbor p; have hf_inj : Function.Injective f := (T.bijective_nextNeighbor p).1
  let O : Set (T.oneSkeleton.neighborSet p) := {q | ∃ m : ℕ, f^[m] q₁ = q}
  have hO_fwd : ∀ q ∈ O, f q ∈ O := fun q ⟨m, hm⟩ ↦
    ⟨m + 1, by rw [Function.iterate_succ_apply', hm]⟩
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
  have hclosed {S : Set (Finset E₂)} (hS : ∀ t ∈ S, t ∈ T.faces ∧ (p : E₂) ∈ t) :
      IsClosed (⋃ t ∈ S, convexHull ℝ (t : Set E₂)) :=
    ((T.finite_incidentFaces p).subset hS).isClosed_biUnion fun t _ ↦
      t.finite_toSet.isClosed_convexHull ℝ
  have hU₁_closed : IsClosed U₁ := hclosed fun _ ht ↦ ⟨ht.1, ht.2.1⟩
  have hU₂_closed : IsClosed U₂ := hclosed fun _ ht ↦ ⟨ht.1, ht.2.1⟩
  have hinter_sub : U₁ ∩ U₂ ⊆ {(p : E₂)} := by
    rintro x ⟨hx1, hx2⟩; simp only [U₁, U₂, Set.mem_iUnion, exists_prop] at hx1 hx2
    obtain ⟨t₁, ht₁, hxt₁⟩ := hx1; obtain ⟨t₂, ht₂, hxt₂⟩ := hx2
    have hcap_eq : t₁ ∩ t₂ = {(p : E₂)} := by
      by_contra hne_cap
      obtain ⟨w, hw_cap, hwp⟩ : ∃ w ∈ t₁ ∩ t₂, w ≠ (p : E₂) := by
        by_contra hall; push Not at hall; apply hne_cap; ext v; simp only [Finset.mem_singleton]
        exact ⟨fun hv ↦ hall v hv, fun hv ↦ hv ▸ Finset.mem_inter.mpr ⟨ht₁.2.1, ht₂.2.1⟩⟩
      obtain ⟨hw₁, hw₂⟩ := Finset.mem_inter.mp hw_cap
      let qw : T.oneSkeleton.neighborSet p :=
        ⟨⟨w, (T.mem_vertices_iff w).mpr ⟨t₁, ht₁.1, hw₁⟩⟩,
          (T.oneSkeleton_adj_iff _ _).mpr
            ⟨fun h ↦ hwp (congrArg Subtype.val h).symm, t₁, ht₁.1, ht₁.2.1, hw₁⟩⟩
      have hne_t : t₁ ≠ t₂ := fun h ↦ ht₂.2.2 (h ▸ ht₁)
      have hLneR : T.leftFace p qw.1 qw.2 ≠ T.rightFace p qw.1 qw.2 := fun h ↦ by
        have hm : T.leftOppVertex p qw.1 qw.2 ∈ T.rightFace p qw.1 qw.2 :=
          h ▸ (T.mem_leftFace_self p qw.1 qw.2).2.2
        rw [T.rightFace_eq_triple p qw.1 qw.2] at hm
        have heq := third_eq_of_det_ne_zero hm (T.inner_rot90_leftOppVertex_pos p qw.1 qw.2).ne'
        linarith [T.inner_rot90_leftOppVertex_pos p qw.1 qw.2,
          heq ▸ T.inner_rot90_rightOppVertex_neg p qw.1 qw.2]
      obtain ⟨q₀, hq₀O, ht₁_eq⟩ := ht₁.2.2
      rcases T.eq_leftFace_or_rightFace p qw.1 qw.2 ht₁.1 ht₁.2.1 hw₁ with ht₁L | ht₁R
      · have ht₂R := (T.eq_leftFace_or_rightFace p qw.1 qw.2 ht₂.1 ht₂.2.1 hw₂).resolve_left
          fun ht₂L ↦ hne_t (ht₁L.trans ht₂L.symm)
        obtain ⟨qr, hqr⟩ := (T.bijective_nextNeighbor p).2 qw
        have hqr_face : T.leftFace p qr.1 qr.2 = t₂ := by
          rw [T.leftFace_eq_rightFace_nextNeighbor p qr]
          exact (rightFace_eq_of_eq (congrArg Subtype.val hqr)).trans ht₂R.symm
        exact ht₂.2.2 ⟨ht₂.1, ht₂.2.1, qr, hO_bwd qr (show T.nextNeighbor p qr ∈ O from
          hqr ▸ ((T.leftFace_injective p (ht₁L.symm.trans ht₁_eq)) ▸ hq₀O)), hqr_face.symm⟩
      · have ht₂L := (T.eq_leftFace_or_rightFace p qw.1 qw.2 ht₂.1 ht₂.2.1 hw₂).resolve_right
          fun ht₂R ↦ hne_t (ht₁R.trans ht₂R.symm)
        have hw_mem : w ∈ T.leftFace p q₀.1 q₀.2 := ht₁_eq ▸ hw₁
        rw [T.leftFace_eq_triple p q₀.1 q₀.2] at hw_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
        have hqw_eq : qw = f q₀ := Subtype.ext (Subtype.ext
          ((hw_mem.resolve_left hwp).resolve_left fun h ↦ hLneR (by
            have hqq : qw = q₀ := Subtype.ext (Subtype.ext h); rw [hqq, ← ht₁_eq, ht₁R, hqq])))
        exact ht₂.2.2 ⟨ht₂.1, ht₂.2.1, f q₀, hO_fwd q₀ hq₀O, hqw_eq ▸ ht₂L⟩
    simpa [hcap_eq] using
      (T.inter_convexHull t₁ ht₁.1 t₂ ht₂.1 ▸ ⟨hxt₁, hxt₂⟩ :
        x ∈ convexHull ℝ ((t₁ ∩ t₂ : Finset E₂) : Set E₂))
  obtain ⟨t₀, ht₀, hpt₀⟩ := (T.mem_vertices_iff (p : E₂)).mp p.2
  obtain ⟨δ, hδ_pos, _, hball_star, _⟩ := exists_ball_avoiding_faces T.iUnion_convexHull
    (fun _ _ _ ↦ T.locallyFinite _ Metric.isBounded_closedBall) zero_lt_one (Set.subset_univ _)
    (fun t ht hpx ↦ mem_face_of_vertex_mem_convexHull (T.affineIndependent t₀ ht₀)
      (T.inter_convexHull t₀ ht₀ t ht) hpt₀ hpx)
  have hunion : Metric.ball (p : E₂) δ ⊆ U₁ ∪ U₂ := fun z hz ↦ by
    obtain ⟨t, ⟨ht, hpt⟩, hzt⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hball_star hz
    by_cases ht1 : t ∈ F₁; · exact Or.inl (Set.mem_biUnion ht1 hzt)
    · exact Or.inr (Set.mem_biUnion ⟨ht, hpt, ht1⟩ hzt)
  have hseg (q : T.oneSkeleton.neighborSet p) : ∃ z ∈ Metric.ball (p : E₂) δ \ {(p : E₂)},
      z ∈ convexHull ℝ (T.leftFace p q.1 q.2 : Set E₂) := by
    have hnp : 0 < ‖(q.1 : E₂) - p‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ q.2.ne (Subtype.ext h).symm)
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
  obtain ⟨z₁, ⟨hz₁_B, hz₁_ne⟩, hz₁_conv⟩ := hseg q₁
  obtain ⟨z₂, ⟨hz₂_B, hz₂_ne⟩, hz₂_conv⟩ := hseg q₂
  rcases isPreconnected_ball_sdiff_singleton (p : E₂) hδ_pos U₁ᶜ U₂ᶜ
    hU₁_closed.isOpen_compl hU₂_closed.isOpen_compl (fun z ⟨_, hz_ne⟩ ↦ by
      by_contra hz_not; simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hz_not
      exact hz_ne (hinter_sub hz_not))
    ⟨z₂, ⟨hz₂_B, hz₂_ne⟩, fun hz₂_U₁ ↦ hz₂_ne (hinter_sub ⟨hz₂_U₁, Set.mem_biUnion
      ⟨T.leftFace_mem p q₂.1 q₂.2, (T.mem_leftFace_self p q₂.1 q₂.2).1,
        fun ⟨_, _, q, hqO, heq⟩ ↦ hnot (T.leftFace_injective p heq ▸ hqO)⟩ hz₂_conv⟩)⟩
    ⟨z₁, ⟨hz₁_B, hz₁_ne⟩, fun hz₁_U₂ ↦ hz₁_ne (hinter_sub ⟨Set.mem_biUnion
      ⟨T.leftFace_mem p q₁.1 q₁.2, (T.mem_leftFace_self p q₁.1 q₁.2).1, q₁, ⟨0, rfl⟩, rfl⟩
      hz₁_conv, hz₁_U₂⟩)⟩
    with ⟨z, ⟨hzB, _⟩, hz_not_U₁, hz_not_U₂⟩
  rcases hunion hzB with hz1 | hz2 <;> [exact hz_not_U₁ hz1; exact hz_not_U₂ hz2]

end PlanarTriangulation

/-! ### Section 2: Unified Chart Star-Cover and Homotopy Invariance -/

private structure RegTriChart where
  U : Set E₂
  isOpen_U : IsOpen U
  convex_U : Convex ℝ U
  faces : Set (Finset E₂)
  card_eq_three : ∀ t ∈ faces, t.card = 3
  vertices_mem_U : ∀ t ∈ faces, ∀ v ∈ t, v ∈ U
  affineIndependent : ∀ t ∈ faces, AffineIndependent ℝ (fun v : t ↦ (v : E₂))
  iUnion_convexHull : ⋃ t ∈ faces, convexHull ℝ (t : Set E₂) = U
  inter_convexHull : ∀ t₁ ∈ faces, ∀ t₂ ∈ faces,
    convexHull ℝ (t₁ : Set E₂) ∩ convexHull ℝ (t₂ : Set E₂) =
      convexHull ℝ ((t₁ ∩ t₂ : Finset E₂) : Set E₂)
  locallyFinite_closedBall : ∀ c : E₂, ∀ r : ℝ, Metric.closedBall c r ⊆ U →
    {t ∈ faces | (convexHull ℝ (t : Set E₂) ∩ Metric.closedBall c r).Nonempty}.Finite
  V : Set E₂
  mem_V_iff : ∀ x, x ∈ V ↔ ∃ t ∈ faces, x ∈ t
  G : SimpleGraph V
  G_adj_iff : ∀ p q : V, G.Adj p q ↔ p ≠ q ∧ ∃ t ∈ faces, (p : E₂) ∈ t ∧ (q : E₂) ∈ t
  connected_G : G.Connected
  leftOppVertex : ∀ p q : V, G.Adj p q → E₂
  leftFace_eq_triple_mem : ∀ p q (h : G.Adj p q),
    ({(p : E₂), (q : E₂), leftOppVertex p q h} : Finset E₂) ∈ faces
  eq_left_or_right : ∀ p q (h : G.Adj p q) {t : Finset E₂},
    t ∈ faces → (p : E₂) ∈ t → (q : E₂) ∈ t →
    t = {(p : E₂), (q : E₂), leftOppVertex p q h} ∨
      t = {(p : E₂), (q : E₂), leftOppVertex q p h.symm}
  nextNeighbor : ∀ p : V, G.neighborSet p → G.neighborSet p
  val_nextNeighbor : ∀ p q, ((nextNeighbor p q).1 : E₂) = leftOppVertex p q.1 q.2
  bijective_nextNeighbor : ∀ p, Function.Bijective (nextNeighbor p)
  adj_nextNeighbor : ∀ p q, G.Adj q.1 (nextNeighbor p q).1
  nextNeighbor_nextNeighbor : ∀ p q,
    (nextNeighbor q.1 ⟨(nextNeighbor p q).1, (SimpleGraph.mem_neighborSet _ _ _).mpr
      (adj_nextNeighbor p q)⟩).1 = p
  single_orbit_nextNeighbor : ∀ p q₁ q₂, ∃ m : ℕ, (nextNeighbor p)^[m] q₁ = q₂
  deg : ℕ
  three_le_deg : 3 ≤ deg
  regular : ∀ p : V, Nat.card (G.neighborSet p) = deg

private noncomputable def RegTriChart.ofPlanar (T : PlanarTriangulation) (k : ℕ) (hk : 3 ≤ k)
    (hT : ∀ p, Nat.card (T.oneSkeleton.neighborSet p) = k) : RegTriChart :=
  { U := Set.univ, isOpen_U := isOpen_univ, convex_U := convex_univ, faces := T.faces,
    card_eq_three := T.card_eq_three, vertices_mem_U _ _ _ _ := Set.mem_univ _,
    affineIndependent := T.affineIndependent, iUnion_convexHull := T.iUnion_convexHull,
    inter_convexHull := T.inter_convexHull,
    locallyFinite_closedBall _ _ _ := T.locallyFinite _ Metric.isBounded_closedBall,
    V := T.vertices, mem_V_iff := T.mem_vertices_iff, G := T.oneSkeleton,
    G_adj_iff := T.oneSkeleton_adj_iff, connected_G := T.connected_oneSkeleton,
    leftOppVertex := T.leftOppVertex,
    leftFace_eq_triple_mem p q h := T.leftFace_eq_triple p q h ▸ T.leftFace_mem p q h,
    eq_left_or_right p q h t ht hp hq := by
      classical
      rcases T.eq_leftFace_or_rightFace p q h ht hp hq with hL | hR
      · left; rw [hL, T.leftFace_eq_triple]
      · right; rw [hR, T.rightFace_eq_leftFace_symm, T.leftFace_eq_triple]
        ext v; simp [Finset.mem_insert, Finset.mem_singleton, or_left_comm],
    nextNeighbor := T.nextNeighbor, val_nextNeighbor := T.val_nextNeighbor,
    bijective_nextNeighbor := T.bijective_nextNeighbor, adj_nextNeighbor := T.adj_nextNeighbor,
    nextNeighbor_nextNeighbor := T.nextNeighbor_nextNeighbor,
    single_orbit_nextNeighbor := T.single_orbit_nextNeighbor,
    deg := k, three_le_deg := hk, regular := hT }

private noncomputable def RegTriChart.ofHyperbolic (H : HyperbolicTriangulation) (k : ℕ)
    (hk : 3 ≤ k) (hH : ∀ q, Nat.card (H.oneSkeleton.neighborSet q) = k) : RegTriChart :=
  { U := Metric.ball (0 : E₂) 1, isOpen_U := Metric.isOpen_ball, convex_U := convex_ball 0 1,
    faces := H.faces, card_eq_three := H.card_eq_three, vertices_mem_U := H.vertices_mem_ball,
    affineIndependent := H.affineIndependent, iUnion_convexHull := H.iUnion_convexHull,
    inter_convexHull := H.inter_convexHull,
    locallyFinite_closedBall _ _ hsub := H.finite_faces_inter_closedBall hsub,
    V := H.vertices, mem_V_iff := H.mem_vertices_iff, G := H.oneSkeleton,
    G_adj_iff := H.oneSkeleton_adj_iff, connected_G := H.connected_oneSkeleton,
    leftOppVertex := H.leftOppVertex,
    leftFace_eq_triple_mem p q h := H.leftFace_eq_triple p q h ▸ H.leftFace_mem p q h,
    eq_left_or_right p q h t ht hp hq := by
      classical
      rcases H.eq_leftFace_or_rightFace p q h ht hp hq with hL | hR
      · left; rw [hL, H.leftFace_eq_triple]
      · right; rw [hR, H.rightFace_eq_leftFace_symm, H.leftFace_eq_triple]
        ext v; simp [Finset.mem_insert, Finset.mem_singleton, or_left_comm],
    nextNeighbor := H.nextNeighbor, val_nextNeighbor := H.val_nextNeighbor,
    bijective_nextNeighbor := H.bijective_nextNeighbor, adj_nextNeighbor := H.adj_nextNeighbor,
    nextNeighbor_nextNeighbor := H.nextNeighbor_nextNeighbor,
    single_orbit_nextNeighbor := H.single_orbit_nextNeighbor,
    deg := k, three_le_deg := hk, regular := hH }

private abbrev mkNbr {C : RegTriChart} {p q : C.V} (h : C.G.Adj p q) : C.G.neighborSet p :=
  ⟨q, (SimpleGraph.mem_neighborSet _ _ _).mpr h⟩

private lemma RegTriChart.convexHull_subset_U (C : RegTriChart) {t : Finset E₂}
    (ht : t ∈ C.faces) : convexHull ℝ (t : Set E₂) ⊆ C.U :=
  convexHull_min (C.vertices_mem_U t ht) C.convex_U

private lemma RegTriChart.shareFace_of_adj (C : RegTriChart) {a b : C.V} (h : C.G.Adj a b) :
    ∃ t ∈ C.faces, (a : E₂) ∈ t ∧ (b : E₂) ∈ t := ((C.G_adj_iff a b).mp h).2

private lemma RegTriChart.adj_of_mem_face_ne (C : RegTriChart) {t : Finset E₂} (ht : t ∈ C.faces)
    {a b : C.V} (ha : (a : E₂) ∈ t) (hb : (b : E₂) ∈ t) (hne : a ≠ b) : C.G.Adj a b :=
  (C.G_adj_iff a b).mpr ⟨hne, t, ht, ha, hb⟩

private lemma RegTriChart.nn_nn_eq {C : RegTriChart} {p q r : C.V} (hpq : C.G.Adj p q)
    (hr : ((C.nextNeighbor p (mkNbr hpq)).1 : E₂) = (r : E₂)) (hqr : C.G.Adj q r) :
    (C.nextNeighbor q (mkNbr hqr)).1 = p := by
  have h := C.nextNeighbor_nextNeighbor p (mkNbr hpq)
  change (C.nextNeighbor q ⟨(C.nextNeighbor p (mkNbr hpq)).1, _⟩).1 = p at h
  rwa [show (⟨(C.nextNeighbor p (mkNbr hpq)).1, (SimpleGraph.mem_neighborSet _ _ _).mpr
    (C.adj_nextNeighbor p (mkNbr hpq))⟩ : C.G.neighborSet q) = mkNbr hqr from
    Subtype.ext (Subtype.ext hr)] at h

private lemma RegTriChart.nextNeighbor_iterate_deg (C : RegTriChart) (p : C.V)
    (q : C.G.neighborSet p) : (C.nextNeighbor p)^[C.deg] q = q := by
  have hk_pos : 0 < C.deg := by have := C.three_le_deg; omega
  have : Finite (C.G.neighborSet p) := Nat.finite_of_card_ne_zero (by rw [C.regular p]; omega)
  let _ := Fintype.ofFinite (C.G.neighborSet p)
  have hcard : Fintype.card (C.G.neighborSet p) = C.deg := by
    rw [← Nat.card_eq_fintype_card, C.regular p]
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun r : Fin (C.deg + 1) ↦ (C.nextNeighbor p)^[r.1] q)
    (by rw [hcard, Fintype.card_fin]; omega)
  have hf_inj := (C.bijective_nextNeighbor p).1
  obtain ⟨d, hd0, hdle, hdcyc⟩ : ∃ d : ℕ, 0 < d ∧ d ≤ C.deg ∧ (C.nextNeighbor p)^[d] q = q := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · refine ⟨j.1 - i.1, Nat.sub_pos_of_lt h, by omega, Function.Injective.iterate hf_inj i.1 ?_⟩
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le]; exact heq.symm
    · refine ⟨i.1 - j.1, Nat.sub_pos_of_lt h, by omega, Function.Injective.iterate hf_inj j.1 ?_⟩
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le]; exact heq
  have hmul (n : ℕ) : (C.nextNeighbor p)^[d * n] q = q := by
    induction n with
    | zero => rfl
    | succ _ ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hdcyc]
  have hsurj : Function.Surjective (fun r : Fin d ↦ (C.nextNeighbor p)^[r.1] q) := fun w ↦ by
    obtain ⟨m, hm⟩ := C.single_orbit_nextNeighbor p q w; refine ⟨⟨m % d, Nat.mod_lt m hd0⟩, ?_⟩
    conv_rhs => rw [← hm, ← Nat.div_add_mod m d, add_comm, Function.iterate_add_apply, hmul]
  obtain rfl : d = C.deg :=
    le_antisymm hdle (by simpa [hcard] using Fintype.card_le_of_surjective _ hsurj)
  exact hdcyc

private lemma RegTriChart.nextNeighbor_iterate_mod (C : RegTriChart) (p : C.V)
    (q : C.G.neighborSet p) (m : ℕ) :
    (C.nextNeighbor p)^[m] q = (C.nextNeighbor p)^[m % C.deg] q := by
  conv_lhs => rw [← Nat.div_add_mod m C.deg, add_comm, Function.iterate_add_apply]
  have hmul (n : ℕ) : (C.nextNeighbor p)^[C.deg * n] q = q := by
    induction n with
    | zero => rfl
    | succ _ ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, C.nextNeighbor_iterate_deg p q]
  rw [hmul]

private lemma nextNeighbor_iterate_mod_k {C : RegTriChart} {k : ℕ} (hC : C.deg = k)
    (p : C.V) (q : C.G.neighborSet p) (m : ℕ) :
    (C.nextNeighbor p)^[m] q = (C.nextNeighbor p)^[m % k] q :=
  hC ▸ C.nextNeighbor_iterate_mod p q m

private lemma RegTriChart.stepIndex_bijective (C : RegTriChart) (p : C.V)
    (q : C.G.neighborSet p) :
    Function.Bijective (fun s : Fin C.deg ↦ (C.nextNeighbor p)^[s.1] q) := by
  have hk_pos : 0 < C.deg := by have := C.three_le_deg; omega
  have : Finite (C.G.neighborSet p) := Nat.finite_of_card_ne_zero (by rw [C.regular p]; omega)
  let _ := Fintype.ofFinite (C.G.neighborSet p)
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun w ↦ ?_,
    by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, C.regular p]⟩
  obtain ⟨m, hm⟩ := C.single_orbit_nextNeighbor p q w
  exact ⟨⟨m % C.deg, Nat.mod_lt m hk_pos⟩, by dsimp only; rw [← C.nextNeighbor_iterate_mod, hm]⟩

private lemma RegTriChart.exists_adj (C : RegTriChart) (p : C.V) : ∃ q : C.V, C.G.Adj p q := by
  obtain ⟨⟨q, hq⟩⟩ :=
    (Nat.card_pos_iff.mp (by rw [C.regular p]; have := C.three_le_deg; omega)).1
  exact ⟨q, hq⟩

private noncomputable def starOpen (C : RegTriChart) (p : C.V) : Set E₂ :=
  {x ∈ C.U | ∀ t ∈ C.faces, x ∈ convexHull ℝ (t : Set E₂) → (p : E₂) ∈ t}

private lemma isOpen_starOpen (C : RegTriChart) (p : C.V) : IsOpen (starOpen C p) := by
  rw [Metric.isOpen_iff]; intro x ⟨hxU, hxstar⟩
  obtain ⟨r', hr'0, hr'sub⟩ := Metric.isOpen_iff.mp C.isOpen_U x hxU
  obtain ⟨δ, hδ0, hδU, _, hδP⟩ := exists_ball_avoiding_faces C.iUnion_convexHull
    C.locallyFinite_closedBall (half_pos hr'0)
    ((Metric.closedBall_subset_ball (half_lt_self hr'0)).trans hr'sub) hxstar
  exact ⟨δ, hδ0, fun y hy ↦ ⟨hδU hy, hδP y hy⟩⟩

private lemma iUnion_starOpen (C : RegTriChart) : C.U ⊆ ⋃ p : C.V, starOpen C p := by
  classical
  intro x hxU
  have hx : x ∈ ⋃ t ∈ C.faces, convexHull ℝ (t : Set E₂) := C.iUnion_convexHull.symm ▸ hxU
  simp only [Set.mem_iUnion, exists_prop] at hx; obtain ⟨t₀, ht₀, hxt₀⟩ := hx
  rw [Finset.mem_convexHull'] at hxt₀; obtain ⟨w, hw0, hw1, hwx⟩ := hxt₀
  obtain ⟨p, hpt₀, hwp⟩ : ∃ p ∈ t₀, 0 < w p := by
    by_contra hall; push Not at hall; linarith [Finset.sum_nonpos fun v hv ↦ hall v hv]
  refine Set.mem_iUnion.mpr ⟨⟨p, (C.mem_V_iff p).mpr ⟨t₀, ht₀, hpt₀⟩⟩, hxU, fun t ht hxt ↦ ?_⟩
  exact mem_face_of_barycentric_pos (C.affineIndependent t₀ ht₀) (C.inter_convexHull t₀ ht₀ t ht)
    (fun v ↦ hw0 v.1 v.2) (by rw [Finset.sum_coe_sort t₀ w]; exact hw1)
    (by rw [Finset.sum_coe_sort t₀ (fun y ↦ w y • y), hwx]; exact hxt) (p := ⟨p, hpt₀⟩) hwp

private lemma nerve_starOpen (C : RegTriChart) {x : E₂} (hx : x ∈ C.U) :
    ∃ t ∈ C.faces, ∀ p : C.V, x ∈ starOpen C p → (p : E₂) ∈ t := by
  have hx' : x ∈ ⋃ t ∈ C.faces, convexHull ℝ (t : Set E₂) := C.iUnion_convexHull.symm ▸ hx
  simp only [Set.mem_iUnion, exists_prop] at hx'; obtain ⟨t, ht, hxt⟩ := hx'
  exact ⟨t, ht, fun p hp ↦ hp.2 t ht hxt⟩

private lemma vertex_mem_starOpen_self (C : RegTriChart) (v : C.V) : (v : E₂) ∈ starOpen C v := by
  obtain ⟨t₀, ht₀, hvt₀⟩ := (C.mem_V_iff (v : E₂)).mp v.2
  exact ⟨C.vertices_mem_U t₀ ht₀ v hvt₀, fun t ht hvt ↦ mem_face_of_vertex_mem_convexHull
    (C.affineIndependent t₀ ht₀) (C.inter_convexHull t₀ ht₀ t ht) hvt₀ hvt⟩

/-! #### Dart Transport and Ladder Homotopy -/

private lemma fin_val_one {k : ℕ} (hk : 3 ≤ k) [NeZero k] : (1 : Fin k).1 = 1 :=
  (Fin.val_one' k).trans (Nat.mod_eq_of_lt (by omega))

private lemma fin_val_neg_add {k : ℕ} [NeZero k] {r : Fin k} (hr : r ≠ 0) : (-r).1 + r.1 = k := by
  rw [Fin.val_neg, ite_eq_right_iff.mpr fun h ↦ False.elim (hr h)]; have := r.isLt; omega

private lemma fin_one_ne_zero {k : ℕ} (hk : 3 ≤ k) [NeZero k] : (1 : Fin k) ≠ 0 := fun h ↦ by
  have := congrArg Fin.val h; rw [fin_val_one hk, Fin.val_zero] at this; omega

private lemma fin_val_add_one {k : ℕ} (hk : 3 ≤ k) [NeZero k] (s : Fin k) :
    (s + 1).1 = (s.1 + 1) % k := by rw [Fin.val_add, fin_val_one hk]

private lemma fin_val_sub_one_add {k : ℕ} (hk : 3 ≤ k) [NeZero k] (s : Fin k) :
    ((s - 1).1 + 1) % k = s.1 := by
  have h := congrArg Fin.val (sub_add_cancel s 1); rwa [Fin.val_add, fin_val_one hk] at h

private abbrev CDart (C : RegTriChart) := {e : C.V × C.V // C.G.Adj e.1 e.2}

private noncomputable def dAlpha {C : RegTriChart} (d : CDart C) : CDart C :=
  ⟨(d.1.2, d.1.1), d.2.symm⟩

@[simp] private lemma dAlpha_dAlpha {C : RegTriChart} (d : CDart C) :
    dAlpha (dAlpha d) = d := Subtype.ext rfl

private noncomputable def dRho {C : RegTriChart} (d : CDart C) : CDart C :=
  ⟨(d.1.1, (C.nextNeighbor d.1.1 (mkNbr d.2)).1), (C.nextNeighbor d.1.1 (mkNbr d.2)).2⟩

private lemma dRho_iterate_fst {C : RegTriChart} (d : CDart C) (m : ℕ) :
    (dRho^[m] d).1.1 = d.1.1 := by
  induction m generalizing d with
  | zero => rfl | succ m ih => rw [Function.iterate_succ_apply]; exact ih (dRho d)

private lemma dRho_iterate_snd {C : RegTriChart} (d : CDart C) (m : ℕ) :
    (dRho^[m] d).1.2 = ((C.nextNeighbor d.1.1)^[m] (mkNbr d.2)).1 := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact ih (dRho d)

private lemma dRho_iterate_add_fin {C : RegTriChart} {k : ℕ} (hC : C.deg = k)
    (d : CDart C) (s₁ s₂ : Fin k) : dRho^[s₂.1] (dRho^[s₁.1] d) = dRho^[(s₁ + s₂).1] d := by
  rw [← Function.iterate_add_apply, add_comm]
  refine Subtype.ext (Prod.ext (by simp [dRho_iterate_fst]) ?_)
  rw [dRho_iterate_snd, dRho_iterate_snd, nextNeighbor_iterate_mod_k hC,
    nextNeighbor_iterate_mod_k hC (m := (s₁ + s₂).1)]; simp [Fin.val_add]

private lemma dRho_neg_cancel {C : RegTriChart} {k : ℕ} [NeZero k] (hC : C.deg = k)
    (r : Fin k) (d : CDart C) : dRho^[(-r).1] (dRho^[r.1] d) = d := by
  rw [dRho_iterate_add_fin hC, add_neg_cancel]; rfl

private noncomputable def dStep {C : RegTriChart} (k : ℕ) (s : Fin k) (d : CDart C) : CDart C :=
  dAlpha (dRho^[s.1] d)

private noncomputable def dEval {C : RegTriChart} (k : ℕ) (w : List (Fin k))
    (d : CDart C) : CDart C := w.foldl (fun x s ↦ dStep k s x) d

@[simp] private lemma dEval_nil {C : RegTriChart} (k : ℕ) (d : CDart C) :
    dEval k [] d = d := rfl

@[simp] private lemma dEval_cons {C : RegTriChart} (k : ℕ) (s : Fin k) (w : List (Fin k))
    (d : CDart C) : dEval k (s :: w) d = dEval k w (dStep k s d) := rfl

private lemma dEval_append {C : RegTriChart} (k : ℕ) (w₁ w₂ : List (Fin k)) (d : CDart C) :
    dEval k (w₁ ++ w₂) d = dEval k w₂ (dEval k w₁ d) := List.foldl_append

@[simp] private lemma dStep_zero {C : RegTriChart} (k : ℕ) [NeZero k] (d : CDart C) :
    dStep k 0 d = dAlpha d := rfl

private lemma dEval_step_zero {C : RegTriChart} (k : ℕ) [NeZero k] (s : Fin k) (d : CDart C) :
    dEval k [s, 0] d = dRho^[s.1] d := by simp [dEval, dStep]

private lemma dStep_add_rho {C : RegTriChart} {k : ℕ} (hC : C.deg = k)
    (d : CDart C) (s₁ s₂ : Fin k) : dStep k s₁ (dRho^[s₂.1] d) = dStep k (s₂ + s₁) d := by
  simp only [dStep, dRho_iterate_add_fin hC]

private lemma dStep_injective {C : RegTriChart} {k : ℕ} (s : Fin k) :
    Function.Injective (dStep (C := C) k s) := fun x y hxy ↦ by
  have h1 : dRho^[s.1] x = dRho^[s.1] y := by
    have := congrArg dAlpha hxy; simpa [dStep] using this
  have hfst : x.1.1 = y.1.1 := by simpa [dRho_iterate_fst] using congrArg (fun d ↦ d.1.1) h1
  have hsnd : x.1.2 = y.1.2 := by
    have h2 : ((C.nextNeighbor x.1.1)^[s.1] (mkNbr x.2)).1 =
        ((C.nextNeighbor y.1.1)^[s.1] (mkNbr y.2)).1 := by
      simpa [dRho_iterate_snd] using congrArg (fun d ↦ d.1.2) h1
    rcases x with ⟨⟨x1, x2⟩, _⟩; rcases y with ⟨⟨y1, y2⟩, _⟩
    dsimp only at hfst h2; subst hfst
    exact congrArg Subtype.val
      (Function.Injective.iterate (C.bijective_nextNeighbor x1).1 s.1 (Subtype.ext h2))
  exact Subtype.ext (Prod.ext hfst hsnd)

private lemma dEval_injective {C : RegTriChart} (k : ℕ) (w : List (Fin k)) :
    Function.Injective (dEval (C := C) k w) := by
  induction w with
  | nil => exact fun _ _ h ↦ h
  | cons s _ ih => exact fun _ _ h ↦ dStep_injective s (ih h)

private lemma nextNeighbor_pred_eq {C : RegTriChart} {k : ℕ} [NeZero k] (hC : C.deg = k)
    (hk : 3 ≤ k) (p : C.V) {a b : C.G.neighborSet p} (h : C.nextNeighbor p a = b) :
    (C.nextNeighbor p)^[(-1 : Fin k).1] b = a := by
  have hsum := fin_val_neg_add (fin_one_ne_zero hk); rw [fin_val_one hk] at hsum
  apply (C.bijective_nextNeighbor p).1
  rw [← Function.iterate_succ_apply' (C.nextNeighbor p), Nat.succ_eq_add_one, hsum, ← hC,
    C.nextNeighbor_iterate_deg, h]

private lemma dEval_one_one {C : RegTriChart} {k : ℕ} [NeZero k] (hk : 3 ≤ k) (hC : C.deg = k)
    (x : CDart C) : dEval k [1, 1] x = dRho^[(-1 : Fin k).1] (dAlpha x) := by
  let a := x.1.1; let b := C.nextNeighbor a (mkNbr x.2)
  have hbc : C.G.Adj x.1.2 b.1 := C.adj_nextNeighbor a (mkNbr x.2)
  have hcb_nn : (C.nextNeighbor x.1.2 (mkNbr hbc)).1 = a :=
    C.nextNeighbor_nextNeighbor a (mkNbr x.2)
  have hba_nn : (C.nextNeighbor b.1 (mkNbr b.2.symm)).1 = x.1.2 :=
    C.nn_nn_eq hbc (congrArg Subtype.val hcb_nn) b.2.symm
  have h1 : dStep k 1 x = ⟨(b.1, a), b.2.symm⟩ := by
    refine Subtype.ext (Prod.ext ?_ (dRho_iterate_fst x _))
    change (dRho^[(1 : Fin k).1] x).1.2 = b.1
    rw [dRho_iterate_snd, fin_val_one hk, Function.iterate_one]
  have hLHS : dEval k [1, 1] x = ⟨(x.1.2, b.1), hbc⟩ := by
    rw [dEval_cons, h1, dEval_cons, dEval_nil]
    refine Subtype.ext (Prod.ext ?_ (dRho_iterate_fst _ _))
    change (dRho^[(1 : Fin k).1] (⟨(b.1, a), b.2.symm⟩ : CDart C)).1.2 = x.1.2
    rw [dRho_iterate_snd, fin_val_one hk, Function.iterate_one]; exact hba_nn
  have hRHS : dRho^[(-1 : Fin k).1] (dAlpha x) = ⟨(x.1.2, b.1), hbc⟩ := by
    refine Subtype.ext (Prod.ext (dRho_iterate_fst _ _) ?_); rw [dRho_iterate_snd]
    exact congrArg Subtype.val (nextNeighbor_pred_eq hC hk x.1.2
      (a := mkNbr hbc) (b := mkNbr x.2.symm) (Subtype.ext hcb_nn))
  exact hLHS.trans hRHS.symm

private lemma dEval_triangle_left {C : RegTriChart} {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (hC : C.deg = k) (d : CDart C) (s : Fin k) :
    dEval k [s + 1, 1] d = dRho^[(-1 : Fin k).1] (dStep k s d) := by
  rw [dEval_cons, dEval_cons, dEval_nil,
    show dStep k (s + 1) d = dStep k 1 (dRho^[s.1] d) from (dStep_add_rho hC d 1 s).symm,
    show dStep k 1 (dStep k 1 (dRho^[s.1] d)) = dEval k [1, 1] (dRho^[s.1] d) from rfl,
    dEval_one_one hk hC]; rfl

private lemma dEval_triangle_right {C : RegTriChart} {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (hC : C.deg = k) (d : CDart C) (s : Fin k) :
    dEval k [s - 1, -1] d = dRho^[(1 : Fin k).1] (dStep k s d) := by
  have h := congrArg dAlpha (dEval_one_one hk hC (dRho^[(s - 1).1] d))
  have hL : dAlpha (dEval k [1, 1] (dRho^[(s - 1).1] d)) =
      dRho^[(1 : Fin k).1] (dStep k s d) := by
    rw [dEval_cons, dEval_cons, dEval_nil,
      show dStep k 1 (dRho^[(s - 1).1] d) = dStep k ((s - 1) + 1) d from dStep_add_rho hC d 1 _,
      sub_add_cancel]
    simp only [dStep, dAlpha_dAlpha]
  exact h.symm.trans hL

private noncomputable def edgeStepIndex (C : RegTriChart) {k : ℕ} [NeZero k] (hC : C.deg = k)
    (d : CDart C) (b : C.V) : Fin k := by
  classical
  exact if h : C.G.Adj d.1.1 b then
    Fin.cast hC (Function.surjInv (C.stepIndex_bijective d.1.1 (mkNbr d.2)).2 (mkNbr h)) else 0

private lemma dStep_edgeStepIndex {C : RegTriChart} {k : ℕ} [NeZero k] (hC : C.deg = k)
    (d : CDart C) {b : C.V} (h : C.G.Adj d.1.1 b) :
    dStep k (edgeStepIndex C hC d b) d = ⟨(b, d.1.1), h.symm⟩ := by
  have hbij := C.stepIndex_bijective d.1.1 (mkNbr d.2)
  have hidx : (edgeStepIndex C hC d b).1 = (Function.surjInv hbij.2 (mkNbr h)).1 := by
    simp [edgeStepIndex, h]
  refine Subtype.ext (Prod.ext ?_ (dRho_iterate_fst _ _))
  change (dRho^[(edgeStepIndex C hC d b).1] d).1.2 = b
  rw [dRho_iterate_snd, hidx]; exact congrArg Subtype.val (Function.surjInv_eq hbij.2 (mkNbr h))

private lemma edgeStepIndex_eq_iff {C : RegTriChart} {k : ℕ} [NeZero k] (hC : C.deg = k)
    (d : CDart C) {b : C.V} (h : C.G.Adj d.1.1 b) (s : Fin k) :
    edgeStepIndex C hC d b = s ↔ ((C.nextNeighbor d.1.1)^[s.1] (mkNbr d.2)).1 = b := by
  have hbij := C.stepIndex_bijective d.1.1 (mkNbr d.2); refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · subst heq; have h1 := congrArg (fun x : CDart C ↦ x.1.1) (dStep_edgeStepIndex hC d h)
    rwa [show (dStep k (edgeStepIndex C hC d b) d).1.1 =
      ((C.nextNeighbor d.1.1)^[(edgeStepIndex C hC d b).1] (mkNbr d.2)).1 from
      dRho_iterate_snd _ _] at h1
  · let s₀ := Function.surjInv hbij.2 (mkNbr h)
    have h0 : ((C.nextNeighbor d.1.1)^[s₀.1] (mkNbr d.2)).1 = b := by
      simpa [s₀] using congrArg Subtype.val (Function.surjInv_eq hbij.2 (mkNbr h))
    have hs₀ : s₀ = Fin.cast hC.symm s := hbij.1 (Subtype.ext (h0.trans heq.symm))
    rw [show edgeStepIndex C hC d b = Fin.cast hC s₀ by simp [edgeStepIndex, h, s₀],
      hs₀, Fin.cast_cast, Fin.cast_eq_self]

private lemma edgeStepIndex_rho {C : RegTriChart} {k : ℕ} [NeZero k] (hC : C.deg = k)
    (d : CDart C) {b : C.V} (h : C.G.Adj d.1.1 b) (r : Fin k) :
    edgeStepIndex C hC (dRho^[r.1] d) b = edgeStepIndex C hC d b - r := by
  rw [edgeStepIndex_eq_iff hC _ (by rwa [dRho_iterate_fst])]
  have hcalc := (edgeStepIndex_eq_iff hC d h (edgeStepIndex C hC d b)).mp rfl
  let s := edgeStepIndex C hC d b
  have hsub : dStep k (s - r) (dRho^[r.1] d) = dStep k s d := by
    rw [dStep_add_rho hC, add_sub_cancel]
  rw [← dRho_iterate_snd (dRho^[r.1] d) (s - r).1]
  change (dStep k (s - r) (dRho^[r.1] d)).1.1 = b
  rw [hsub, show (dStep k s d).1.1 = ((C.nextNeighbor d.1.1)^[s.1] (mkNbr d.2)).1 from
    dRho_iterate_snd d s.1]
  exact hcalc

private noncomputable def step1 (C₁ C₂ : RegTriChart) {k : ℕ} [NeZero k] (h₁ : C₁.deg = k)
    (a : C₁.V) (p : CDart C₁ × CDart C₂) : CDart C₁ × CDart C₂ := by
  classical
  exact if p.1.1.1 = a then p else
    let s := edgeStepIndex C₁ h₁ p.1 a; (dStep k s p.1, dStep k s p.2)

private lemma step1_self {C₁ C₂ : RegTriChart} {k : ℕ} [NeZero k] {h₁ : C₁.deg = k}
    {a : C₁.V} {p : CDart C₁ × CDart C₂} (h : p.1.1.1 = a) : step1 C₁ C₂ h₁ a p = p := by
  dsimp only [step1]; exact ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)

private lemma step1_ne {C₁ C₂ : RegTriChart} {k : ℕ} [NeZero k] {h₁ : C₁.deg = k}
    {a : C₁.V} {p : CDart C₁ × CDart C₂} (h : p.1.1.1 ≠ a) :
    step1 C₁ C₂ h₁ a p =
      (dStep k (edgeStepIndex C₁ h₁ p.1 a) p.1, dStep k (edgeStepIndex C₁ h₁ p.1 a) p.2) := by
  dsimp only [step1]; exact ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

private lemma step1_fst_eq {C₁ C₂ : RegTriChart} {k : ℕ} [NeZero k] (h₁ : C₁.deg = k)
    {a : C₁.V} {p : CDart C₁ × CDart C₂} (h : p.1.1.1 = a ∨ C₁.G.Adj p.1.1.1 a) :
    (step1 C₁ C₂ h₁ a p).1.1.1 = a := by
  rcases h with rfl | hadj; · rw [step1_self rfl]
  · rw [step1_ne hadj.ne, dStep_edgeStepIndex h₁ p.1 hadj]

private lemma step1_dRho {C₁ C₂ : RegTriChart} {k : ℕ} [NeZero k] (h₁ : C₁.deg = k)
    (h₂ : C₂.deg = k) {a : C₁.V} {p : CDart C₁ × CDart C₂}
    (h : p.1.1.1 = a ∨ C₁.G.Adj p.1.1.1 a) (r : Fin k) :
    ∃ r' : Fin k, step1 C₁ C₂ h₁ a (dRho^[r.1] p.1, dRho^[r.1] p.2) =
      (dRho^[r'.1] (step1 C₁ C₂ h₁ a p).1, dRho^[r'.1] (step1 C₁ C₂ h₁ a p).2) := by
  by_cases heq : p.1.1.1 = a
  · exact ⟨r, by rw [step1_self (by rwa [dRho_iterate_fst]), step1_self heq]⟩
  · have hadj := h.resolve_left heq; refine ⟨0, ?_⟩
    rw [step1_ne (by rwa [dRho_iterate_fst]), step1_ne heq, edgeStepIndex_rho h₁ p.1 hadj r,
      dStep_add_rho h₁, dStep_add_rho h₂, add_sub_cancel]; rfl

private lemma triangle_move_step1 (C₁ C₂ : RegTriChart) {k : ℕ} [NeZero k] (h₁ : C₁.deg = k)
    (h₂ : C₂.deg = k) (hk : 3 ≤ k) (p : CDart C₁ × CDart C₂) {y z : C₁.V}
    {t : Finset E₂} (ht : t ∈ C₁.faces) (hx : (p.1.1.1 : E₂) ∈ t) (hy : (y : E₂) ∈ t)
    (hz : (z : E₂) ∈ t) : ∃ r : Fin k, step1 C₁ C₂ h₁ y (step1 C₁ C₂ h₁ z p) =
      (dRho^[r.1] (step1 C₁ C₂ h₁ y p).1, dRho^[r.1] (step1 C₁ C₂ h₁ y p).2) := by
  by_cases hxy : p.1.1.1 = y
  · by_cases hxz : p.1.1.1 = z; · exact ⟨0, by rw [step1_self hxz, step1_self hxy]; rfl⟩
    have hadj := C₁.adj_of_mem_face_ne ht hx hz hxz; let s := edgeStepIndex C₁ h₁ p.1 z
    have hd1 : dStep k s p.1 = ⟨(z, p.1.1.1), hadj.symm⟩ := dStep_edgeStepIndex h₁ p.1 hadj
    have hs2 : edgeStepIndex C₁ h₁ (dStep k s p.1) y = 0 := by
      rw [hd1, edgeStepIndex_eq_iff h₁ _ (hxy ▸ hadj.symm)]; simp [hxy]
    refine ⟨s, ?_⟩
    rw [step1_ne hxz, step1_ne (by rw [hd1]; exact fun h ↦ hxz (hxy.trans h.symm)),
      step1_self hxy]
    change (dStep k (edgeStepIndex C₁ h₁ (dStep k s p.1) y) (dStep k s p.1),
      dStep k (edgeStepIndex C₁ h₁ (dStep k s p.1) y) (dStep k s p.2)) = _
    rw [hs2]; simp [dStep]
  · by_cases hxz : p.1.1.1 = z; · exact ⟨0, by rw [step1_self hxz]; rfl⟩
    by_cases hzy : z = y
    · subst hzy; have hadj := C₁.adj_of_mem_face_ne ht hx hz hxz
      exact ⟨0, by rw [step1_ne hxz, step1_self (by rw [dStep_edgeStepIndex h₁ p.1 hadj])]; rfl⟩
    have hxy_adj := C₁.adj_of_mem_face_ne ht hx hy hxy
    have hxz_adj := C₁.adj_of_mem_face_ne ht hx hz hxz
    have hzy_adj := C₁.adj_of_mem_face_ne ht hz hy hzy
    let s₁ := edgeStepIndex C₁ h₁ p.1 y
    have hL1 (s_z s_zy : Fin k) (hsz : edgeStepIndex C₁ h₁ p.1 z = s_z)
        (hszy : edgeStepIndex C₁ h₁ (dStep k s_z p.1) y = s_zy) :
        step1 C₁ C₂ h₁ y (step1 C₁ C₂ h₁ z p) =
          (dEval k [s_z, s_zy] p.1, dEval k [s_z, s_zy] p.2) := by
      rw [step1_ne hxz, hsz]
      have hfst : (dStep k s_z p.1).1.1 = z := by rw [← hsz, dStep_edgeStepIndex h₁ p.1 hxz_adj]
      rw [step1_ne (by rw [hfst]; exact hzy), hszy]; rfl
    have hR1 : step1 C₁ C₂ h₁ y p = (dStep k s₁ p.1, dStep k s₁ p.2) := step1_ne hxy
    rcases C₁.eq_left_or_right p.1.1.1 y hxy_adj ht hx hy with htL | htR
    · have hz_opp : (z : E₂) = C₁.leftOppVertex p.1.1.1 y hxy_adj := by
        rw [htL] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        exact (hz.resolve_left fun h ↦ hxz (Subtype.ext h.symm)).resolve_left
          fun h ↦ hzy (Subtype.ext h)
      have hs_z : edgeStepIndex C₁ h₁ p.1 z = s₁ + 1 := by
        rw [edgeStepIndex_eq_iff h₁ p.1 hxz_adj, fin_val_add_one hk,
          ← nextNeighbor_iterate_mod_k h₁, add_comm s₁.1 1, Function.iterate_add_apply,
          Function.iterate_one,
          show (C₁.nextNeighbor p.1.1.1)^[s₁.1] (mkNbr p.1.2) = mkNbr hxy_adj from
            Subtype.ext ((edgeStepIndex_eq_iff h₁ p.1 hxy_adj s₁).mp rfl)]
        exact Subtype.ext ((C₁.val_nextNeighbor _ _).trans hz_opp.symm)
      have hd_z : dStep k (s₁ + 1) p.1 = ⟨(z, p.1.1.1), hxz_adj.symm⟩ := by
        rw [← hs_z]; exact dStep_edgeStepIndex h₁ p.1 hxz_adj
      have hnn1 := C₁.nn_nn_eq hxy_adj ((C₁.val_nextNeighbor _ _).trans hz_opp.symm) hzy_adj.symm
      have hs_zy : edgeStepIndex C₁ h₁ (dStep k (s₁ + 1) p.1) y = 1 := by
        rw [hd_z, edgeStepIndex_eq_iff h₁ _ hzy_adj, fin_val_one hk, Function.iterate_one]
        exact C₁.nn_nn_eq hzy_adj.symm (congrArg Subtype.val hnn1) hxz_adj.symm
      refine ⟨-1, ?_⟩; rw [hL1 (s₁ + 1) 1 hs_z hs_zy, hR1,
        dEval_triangle_left hk h₁ p.1 s₁, dEval_triangle_left hk h₂ p.2 s₁]
    · have hz_opp : (z : E₂) = C₁.leftOppVertex y p.1.1.1 hxy_adj.symm := by
        rw [htR] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        exact (hz.resolve_left fun h ↦ hxz (Subtype.ext h.symm)).resolve_left
          fun h ↦ hzy (Subtype.ext h)
      have hnn_xz :=
        C₁.nn_nn_eq hxy_adj.symm ((C₁.val_nextNeighbor _ _).trans hz_opp.symm) hxz_adj
      have hs_z : edgeStepIndex C₁ h₁ p.1 z = s₁ - 1 := by
        rw [edgeStepIndex_eq_iff h₁ p.1 hxz_adj]
        have hinj :
            C₁.nextNeighbor p.1.1.1 ((C₁.nextNeighbor p.1.1.1)^[(s₁ - 1).1] (mkNbr p.1.2)) =
              C₁.nextNeighbor p.1.1.1 (mkNbr hxz_adj) := by
          rw [← Function.iterate_succ_apply' (C₁.nextNeighbor p.1.1.1), Nat.succ_eq_add_one,
            nextNeighbor_iterate_mod_k h₁, fin_val_sub_one_add hk]
          exact Subtype.ext (((edgeStepIndex_eq_iff h₁ p.1 hxy_adj s₁).mp rfl).trans hnn_xz.symm)
        exact congrArg (fun x : C₁.G.neighborSet p.1.1.1 ↦ x.1)
          ((C₁.bijective_nextNeighbor p.1.1.1).1 hinj)
      have hd_z : dStep k (s₁ - 1) p.1 = ⟨(z, p.1.1.1), hxz_adj.symm⟩ := by
        rw [← hs_z]; exact dStep_edgeStepIndex h₁ p.1 hxz_adj
      have hs_zy : edgeStepIndex C₁ h₁ (dStep k (s₁ - 1) p.1) y = -1 := by
        rw [hd_z, edgeStepIndex_eq_iff h₁ _ hzy_adj]
        exact congrArg Subtype.val (nextNeighbor_pred_eq h₁ hk z (a := mkNbr hzy_adj)
          (b := mkNbr hxz_adj.symm)
          (Subtype.ext (C₁.nn_nn_eq hxz_adj (congrArg Subtype.val hnn_xz) hzy_adj)))
      refine ⟨1, ?_⟩; rw [hL1 (s₁ - 1) (-1) hs_z hs_zy, hR1,
        dEval_triangle_right hk h₁ p.1 s₁, dEval_triangle_right hk h₂ p.2 s₁]

private noncomputable def chainEval (C₁ C₂ : RegTriChart) {k : ℕ} [NeZero k] (h₁ : C₁.deg = k)
    (d₁ : CDart C₁) (d₂ : CDart C₂) (f : ℕ → C₁.V) : ℕ → CDart C₁ × CDart C₂
  | 0 => (d₁, d₂)
  | n + 1 => step1 C₁ C₂ h₁ (f (n + 1)) (chainEval C₁ C₂ h₁ d₁ d₂ f n)

private lemma ladder_homotopy (C₁ C₂ : RegTriChart) {k : ℕ} [NeZero k] (h₁ : C₁.deg = k)
    (h₂ : C₂.deg = k) (hk : 3 ≤ k) (d₁ : CDart C₁) (d₂ : CDart C₂) (f g : ℕ → C₁.V) (N : ℕ)
    (hf0 : f 0 = d₁.1.1) (hg0 : g 0 = d₁.1.1) (hfN : f N = g N)
    (hsq : ∀ i < N, ∃ t ∈ C₁.faces, (f i : E₂) ∈ t ∧ (f (i + 1) : E₂) ∈ t ∧
      (g i : E₂) ∈ t ∧ (g (i + 1) : E₂) ∈ t) :
    (chainEval C₁ C₂ h₁ d₁ d₂ f N).2.1.1 = (chainEval C₁ C₂ h₁ d₁ d₂ g N).2.1.1 := by
  have hfst (h : ℕ → C₁.V) (hh0 : h 0 = d₁.1.1)
      (hsh : ∀ i < N, ∃ t ∈ C₁.faces, (h i : E₂) ∈ t ∧ (h (i + 1) : E₂) ∈ t)
      (n : ℕ) (hn : n ≤ N) : (chainEval C₁ C₂ h₁ d₁ d₂ h n).1.1.1 = h n := by
    induction n with
    | zero => simpa [chainEval] using hh0.symm
    | succ n ih =>
      obtain ⟨t, ht, ha, hb⟩ := hsh n (by omega); have ihn := ih (by omega); apply step1_fst_eq h₁
      by_cases heq : (chainEval C₁ C₂ h₁ d₁ d₂ h n).1.1.1 = h (n + 1); · exact Or.inl heq
      · exact Or.inr (C₁.adj_of_mem_face_ne ht (ihn ▸ ha) hb heq)
  have hmain : ∀ n ≤ N, ∃ r : Fin k, step1 C₁ C₂ h₁ (g n) (chainEval C₁ C₂ h₁ d₁ d₂ f n) =
      (dRho^[r.1] (chainEval C₁ C₂ h₁ d₁ d₂ g n).1,
       dRho^[r.1] (chainEval C₁ C₂ h₁ d₁ d₂ g n).2) := fun n hn ↦ by
    induction n with
    | zero => exact ⟨0, by rw [chainEval, chainEval, step1_self hg0.symm]; rfl⟩
    | succ n ih =>
      obtain ⟨r, hr⟩ := ih (by omega); obtain ⟨t, ht, hfn, hfn1, hgn, hgn1⟩ := hsq n (by omega)
      have hx_fst : (chainEval C₁ C₂ h₁ d₁ d₂ f n).1.1.1 = f n :=
        hfst f hf0 (fun i hi ↦ let ⟨t, ht, h1, h2, _⟩ := hsq i hi; ⟨t, ht, h1, h2⟩) n (by omega)
      have hy_fst : (chainEval C₁ C₂ h₁ d₁ d₂ g n).1.1.1 = g n := hfst g hg0
        (fun i hi ↦ let ⟨t, ht, _, _, h3, h4⟩ := hsq i hi; ⟨t, ht, h3, h4⟩) n (by omega)
      obtain ⟨r₁, hr₁⟩ := triangle_move_step1 C₁ C₂ h₁ h₂ hk (chainEval C₁ C₂ h₁ d₁ d₂ f n)
        ht (hx_fst ▸ hfn) hgn1 hfn1
      obtain ⟨r₂, hr₂⟩ := triangle_move_step1 C₁ C₂ h₁ h₂ hk (chainEval C₁ C₂ h₁ d₁ d₂ f n)
        ht (hx_fst ▸ hfn) hgn1 hgn
      have hadj_g : (chainEval C₁ C₂ h₁ d₁ d₂ g n).1.1.1 = g (n + 1) ∨
          C₁.G.Adj (chainEval C₁ C₂ h₁ d₁ d₂ g n).1.1.1 (g (n + 1)) := by
        by_cases heq : (chainEval C₁ C₂ h₁ d₁ d₂ g n).1.1.1 = g (n + 1); · exact Or.inl heq
        · exact Or.inr (C₁.adj_of_mem_face_ne ht (hy_fst ▸ hgn) hgn1 heq)
      obtain ⟨r', hr'⟩ := step1_dRho h₁ h₂ hadj_g r; rw [hr] at hr₂
      have hsub := hr₂.symm.trans hr'
      have hmid : step1 C₁ C₂ h₁ (g (n + 1)) (chainEval C₁ C₂ h₁ d₁ d₂ f n) =
          (dRho^[(-r₂ + r').1] (chainEval C₁ C₂ h₁ d₁ d₂ g (n + 1)).1,
           dRho^[(-r₂ + r').1] (chainEval C₁ C₂ h₁ d₁ d₂ g (n + 1)).2) := by
        have h1 := congrArg (fun p : CDart C₁ × CDart C₂ ↦ dRho^[(-r₂).1] p.1) hsub
        have h2 := congrArg (fun p : CDart C₁ × CDart C₂ ↦ dRho^[(-r₂).1] p.2) hsub
        dsimp only at h1 h2
        rw [dRho_neg_cancel h₁, dRho_iterate_add_fin h₁, add_comm r' (-r₂)] at h1
        rw [dRho_neg_cancel h₂, dRho_iterate_add_fin h₂, add_comm r' (-r₂)] at h2
        exact Prod.ext h1 h2
      refine ⟨(-r₂ + r') + r₁, ?_⟩
      change step1 C₁ C₂ h₁ (g (n + 1)) (step1 C₁ C₂ h₁ (f (n + 1)) _) = _
      rw [hr₁, hmid]
      exact Prod.ext (dRho_iterate_add_fin h₁ _ _ _) (dRho_iterate_add_fin h₂ _ _ _)
  obtain ⟨r, hr⟩ := hmain N le_rfl
  have hfN_fst : (chainEval C₁ C₂ h₁ d₁ d₂ f N).1.1.1 = f N :=
    hfst f hf0 (fun i hi ↦ let ⟨t, ht, h1, h2, _⟩ := hsq i hi; ⟨t, ht, h1, h2⟩) N le_rfl
  rw [step1_self (hfN_fst.trans hfN)] at hr
  simpa [dRho_iterate_fst] using congrArg (fun p : CDart C₁ × CDart C₂ ↦ p.2.1.1) hr

private noncomputable def clamp01 (u : ℝ) : ℝ := max 0 (min 1 u)

private lemma pwl_eq_seg {m : ℕ} (v : ℕ → E₂) {j : ℕ} (hj : j < m) {t : ℝ}
    (ht0 : (j : ℝ) / m ≤ t) (ht1 : t ≤ ((j + 1 : ℕ) : ℝ) / m) :
    v 0 + ∑ i ∈ Finset.range m, clamp01 ((m : ℝ) * t - i) • (v (i + 1) - v i) =
      (1 - ((m : ℝ) * t - j)) • v j + ((m : ℝ) * t - j) • v (j + 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmt0 : (j : ℝ) ≤ m * t := by rwa [div_le_iff₀ hm_pos, mul_comm] at ht0
  have hmt1 : (m : ℝ) * t ≤ (j : ℝ) + 1 := by
    have := (le_div_iff₀ hm_pos).mp ht1; push_cast at this; linarith
  let term (i : ℕ) : E₂ := clamp01 ((m : ℝ) * t - i) • (v (i + 1) - v i)
  change v 0 + ∑ i ∈ Finset.range m, term i = _
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive term (Nat.zero_le (j + 1)) hj,
    ← Finset.sum_Ico_consecutive term (Nat.zero_le j) (Nat.le_succ j),
    ← Finset.range_eq_Ico, Nat.Ico_succ_singleton, Finset.sum_singleton]
  have hleft : ∑ i ∈ Finset.range j, term i = v j - v 0 := by
    calc ∑ i ∈ Finset.range j, term i
        = ∑ i ∈ Finset.range j, (v (i + 1) - v i) := Finset.sum_congr rfl fun i hi ↦ by
          have hi' : (i : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.mp hi
          simp [term, clamp01, min_eq_left (by linarith : 1 ≤ (m : ℝ) * t - i)]
      _ = v j - v 0 := Finset.sum_range_sub v j
  have hmid : term j = ((m : ℝ) * t - j) • (v (j + 1) - v j) := by
    simp [term, clamp01, min_eq_right (by linarith : (m : ℝ) * t - j ≤ 1),
      max_eq_right (by linarith : 0 ≤ (m : ℝ) * t - j)]
  have hright : ∑ i ∈ Finset.Ico (j + 1) m, term i = 0 := Finset.sum_eq_zero fun i hi ↦ by
    have hi' : (j : ℝ) + 1 ≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
    have hu : (m : ℝ) * t - i ≤ 0 := by linarith
    simp [term, clamp01, min_eq_right (hu.trans zero_le_one), hu]
  rw [hleft, hmid, hright, add_zero, ← add_assoc, add_sub_cancel]; module

private lemma div_succ_eq_self_or_succ (n : ℕ) {L : ℕ} (hL : 0 < L) :
    (n + 1) / L = n / L ∨ (n + 1) / L = n / L + 1 := by
  have hdiv : n = L * (n / L) + n % L := (Nat.div_add_mod n L).symm
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt (Nat.mod_lt n hL)) with hlt | heq
  · left; rw [show n + 1 = L * (n / L) + (n % L + 1) by omega, Nat.mul_add_div hL,
      Nat.div_eq_of_lt hlt, add_zero]
  · right; rw [show n + 1 = L * (n / L + 1) by linarith [Nat.mul_add_one L (n / L)],
      Nat.mul_div_cancel_left _ hL]

private lemma closed_dart_walk_preserves_base_vertex (C₁ C₂ : RegTriChart) {k : ℕ} [NeZero k]
    (h₁ : C₁.deg = k) (h₂ : C₂.deg = k) (hk : 3 ≤ k) (d₀ : CDart C₁) (d₀' : CDart C₂)
    (w : List (Fin k)) (hw : dEval k w d₀ = d₀) : (dEval k w d₀').1.1 = d₀'.1.1 := by
  classical
  by_cases hw_nil : w = []; · subst hw_nil; rfl
  let m : ℕ := w.length; have hm : 0 < m := List.length_pos_of_ne_nil hw_nil
  let v₀ : C₁.V := d₀.1.1; let v (i : ℕ) : C₁.V := (dEval k (w.take i) d₀).1.1
  have hv0 : v 0 = v₀ := rfl; have hvm : v m = v₀ := by simp [v, m, hw, v₀]
  have hv_adj (i : ℕ) (hi : i < m) : C₁.G.Adj (v i) (v (i + 1)) := by
    have htake : w.take (i + 1) = w.take i ++ [w[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
    have hstep : dEval k (w.take (i + 1)) d₀ = dStep k w[i] (dEval k (w.take i) d₀) := by
      rw [htake, dEval_append]; rfl
    have h2 : (dEval k (w.take (i + 1)) d₀).1.2 = v i := by rw [hstep]; exact dRho_iterate_fst _ _
    simpa [v, h2] using (dEval k (w.take (i + 1)) d₀).2.symm
  let edgeFace (j : ℕ) : Finset E₂ :=
    if h : j < m then (C₁.shareFace_of_adj (hv_adj j h)).choose else default
  have hedgeFace (j : ℕ) (hj : j < m) : edgeFace j ∈ C₁.faces ∧ (v j : E₂) ∈ edgeFace j ∧
      (v (j + 1) : E₂) ∈ edgeFace j := by
    simpa [edgeFace, hj] using (C₁.shareFace_of_adj (hv_adj j hj)).choose_spec
  let γ (t : ℝ) : E₂ := (v 0 : E₂) +
    ∑ i ∈ Finset.range m, clamp01 ((m : ℝ) * t - i) • ((v (i + 1) : E₂) - (v i : E₂))
  have hγ_cont : Continuous γ := continuous_const.add (continuous_finsetSum _ fun _ _ ↦
    ((continuous_const.max (continuous_const.min
      ((continuous_const.mul continuous_id).sub continuous_const))).smul continuous_const))
  have hγ_seg (j : ℕ) (hj : j < m) (t : ℝ) (ht0 : (j : ℝ) / m ≤ t)
      (ht1 : t ≤ ((j + 1 : ℕ) : ℝ) / m) : γ t ∈ convexHull ℝ (edgeFace j : Set E₂) := by
    change (v 0 : E₂) + _ ∈ _; rw [pwl_eq_seg (fun i ↦ (v i : E₂)) hj ht0 ht1]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hmt0 : 0 ≤ (m : ℝ) * t - j := by linarith [(div_le_iff₀ hm_pos).mp ht0]
    have hmt1 : (m : ℝ) * t - j ≤ 1 := by
      have := (le_div_iff₀ hm_pos).mp ht1; push_cast at this; linarith
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (hedgeFace j hj).2.1)
      (subset_convexHull ℝ _ (hedgeFace j hj).2.2) (by linarith) hmt0 (by ring)
  have hγ0 : γ 0 = v₀ := by
    simpa [γ, hv0] using
      pwl_eq_seg (m := m) (fun i ↦ (v i : E₂)) (j := 0) hm (t := 0) (by simp) (by positivity)
  have hγ1 : γ 1 = v₀ := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm1 : (m - 1 : ℕ) + 1 = m := Nat.sub_add_cancel hm
    have hp := pwl_eq_seg (fun i ↦ (v i : E₂)) (Nat.sub_lt hm zero_lt_one)
      (by rw [div_le_one hm_pos]; exact_mod_cast Nat.sub_le m 1)
      (by rw [hm1, div_self hm_pos.ne'])
    have hm_sub : (m : ℝ) * 1 - ((m - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_pred hm]; ring
    change (v 0 : E₂) + _ = v₀; rw [hp, hm_sub, hm1, hvm]; simp
  let H (p : ℝ × ℝ) : E₂ := (1 - p.2) • γ p.1 + p.2 • (v₀ : E₂)
  have hH_v0 (s : ℝ) : (1 - s) • (v₀ : E₂) + s • (v₀ : E₂) = v₀ := by
    rw [← add_smul, sub_add_cancel, one_smul]
  have hH_cont : Continuous H := ((continuous_const.sub continuous_snd).smul
    (hγ_cont.comp continuous_fst)).add (continuous_snd.smul continuous_const)
  have hH_U : ∀ p ∈ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1), H p ∈ C₁.U := by
    rintro ⟨x, s⟩ ⟨⟨hx0, hx1⟩, ⟨hs0, hs1⟩⟩; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hxU : γ x ∈ C₁.U := by
      by_cases hx_eq : x = 1; · rw [hx_eq, hγ1]; exact (vertex_mem_starOpen_self C₁ v₀).1
      · let j := ⌊(m : ℝ) * x⌋₊
        have hj : j < m := Nat.floor_lt (by positivity) |>.mpr
          (by nlinarith [lt_of_le_of_ne hx1 hx_eq])
        exact C₁.convexHull_subset_U (hedgeFace j hj).1 (hγ_seg j hj x
          (by rw [div_le_iff₀ hm_pos, mul_comm]; exact Nat.floor_le (by positivity))
          (by rw [le_div_iff₀ hm_pos, mul_comm]; push_cast; exact (Nat.lt_floor_add_one _).le))
    exact C₁.convex_U hxU (vertex_mem_starOpen_self C₁ v₀).1 (by linarith) hs0 (by ring)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc.prod isCompact_Icc)
    (fun p : C₁.V ↦ (isOpen_starOpen C₁ p).preimage hH_cont) fun z hz ↦ by
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (iUnion_starOpen C₁ (hH_U z hz))
      exact Set.mem_iUnion.mpr ⟨p, hp⟩
  obtain ⟨L, hLgt⟩ := exists_nat_gt (1 / ((m : ℝ) * δ) + 1)
  have hL : 1 ≤ L := by
    have : (0 : ℝ) < 1 / ((m : ℝ) * δ) := by positivity
    exact Nat.le_of_lt (by exact_mod_cast (by linarith : (1 : ℝ) < L))
  let N := L * m; have hN : 0 < N := Nat.mul_pos hL hm
  have hN_inv : (1 : ℝ) / N < δ := by
    have hmδ : 0 < (m : ℝ) * δ := mul_pos (Nat.cast_pos.mpr hm) hδ
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN)]
    calc (1 : ℝ) = ((m : ℝ) * δ) * (1 / ((m : ℝ) * δ)) := by field_simp [hmδ.ne']
      _ < ((m : ℝ) * δ) * L := mul_lt_mul_of_pos_left (by linarith) hmδ
      _ = δ * N := by push_cast [N]; ring
  have hIcc {a : ℕ} (ha : a ≤ N) : (a : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast ha) (by positivity)⟩
  let q (i j : ℕ) : C₁.V := if h : i < N ∧ j < N then
    (hleb ((i : ℝ) / N, (j : ℝ) / N) ⟨hIcc h.1.le, hIcc h.2.le⟩).choose else v₀
  have hq_mem (i j : ℕ) (hi : i < N) (hj : j < N) (x s : ℝ) (hx0 : (i : ℝ) / N ≤ x)
      (hx1 : x ≤ ((i + 1 : ℕ) : ℝ) / N) (hs0 : (j : ℝ) / N ≤ s)
      (hs1 : s ≤ ((j + 1 : ℕ) : ℝ) / N) : H (x, s) ∈ starOpen C₁ (q i j) := by
    have hspec := (hleb ((i : ℝ) / N, (j : ℝ) / N) ⟨hIcc hi.le, hIcc hj.le⟩).choose_spec
    simp only [q, hi, hj, and_self, dite_true]; refine hspec ?_
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; dsimp only
    have h0 : (0 : ℝ) ≤ 1 / N := by positivity
    have hdiv (r : ℕ) : ((r + 1 : ℕ) : ℝ) / N - (r : ℝ) / N = 1 / N := by push_cast; ring
    exact (max_le (abs_le.mpr ⟨by linarith, by linarith [hdiv i]⟩)
      (abs_le.mpr ⟨by linarith, by linarith [hdiv j]⟩)).trans_lt hN_inv
  have hq_box (r j : ℕ) (hr : r < N) (hj : j < N) (i' j' : ℕ) (hi' : i' = r ∨ i' = r + 1)
      (hj' : j' = j ∨ j' = j + 1) :
      H (((r + 1 : ℕ) : ℝ) / N, ((j + 1 : ℕ) : ℝ) / N) ∈ starOpen C₁ (q i' j') := by
    by_cases hlt : i' < N ∧ j' < N
    · refine hq_mem i' j' hlt.1 hlt.2 _ _ ?_ ?_ ?_ ?_ <;> exact div_le_div_of_nonneg_right
        (by rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> exact_mod_cast (by omega))
        (by positivity)
    · have hN_ne : (N : ℝ) ≠ 0 := by positivity
      have hHc : H (((r + 1 : ℕ) : ℝ) / N, ((j + 1 : ℕ) : ℝ) / N) = v₀ := by
        rcases not_and_or.mp hlt with hiN | hjN
        · have hr1 : r + 1 = N := by rcases hi' with rfl | rfl <;> omega
          simp only [H, hr1, div_self hN_ne, hγ1]; exact hH_v0 _
        · have hj1 : j + 1 = N := by rcases hj' with rfl | rfl <;> omega
          simp only [H, hj1, div_self hN_ne, sub_self, zero_smul, one_smul, zero_add]
      simp only [q, hlt, dite_false, hHc]; exact vertex_mem_starOpen_self C₁ v₀
  let rowFn (j i : ℕ) : C₁.V := if i = 0 then v₀ else q (i - 1) j
  have hrow_eq (j : ℕ) (hj : j < N) : (chainEval C₁ C₂ h₁ d₀ d₀' (rowFn j) (N + 1)).2.1.1 =
      (chainEval C₁ C₂ h₁ d₀ d₀' (rowFn (j + 1)) (N + 1)).2.1.1 := by
    refine ladder_homotopy C₁ C₂ h₁ h₂ hk d₀ d₀' (rowFn j) (rowFn (j + 1)) (N + 1) rfl rfl
      (by simp [rowFn, q]) fun i hi ↦ ?_
    cases i with
    | zero =>
      have hc0 : H (0, ((j + 1 : ℕ) : ℝ) / N) = v₀ := by simp only [H, hγ0]; exact hH_v0 _
      have h00 : (v₀ : E₂) ∈ starOpen C₁ (q 0 j) := by
        rw [← hc0]; exact hq_mem 0 j hN hj 0 _ (by simp) (by positivity)
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by positivity)) le_rfl
      have h01 : (v₀ : E₂) ∈ starOpen C₁ (q 0 (j + 1)) := by
        by_cases hj1 : j + 1 < N
        · rw [← hc0]; exact hq_mem 0 (j + 1) hN hj1 0 _ (by simp) (by positivity) le_rfl
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (j + 1)) (by positivity))
        · simpa [q, hj1] using vertex_mem_starOpen_self C₁ v₀
      obtain ⟨t, ht, htc⟩ := nerve_starOpen C₁ (vertex_mem_starOpen_self C₁ v₀).1
      exact ⟨t, ht, htc _ (vertex_mem_starOpen_self C₁ v₀), htc _ h00,
        htc _ (vertex_mem_starOpen_self C₁ v₀), htc _ h01⟩
    | succ r =>
      let c : ℝ × ℝ := (((r + 1 : ℕ) : ℝ) / N, ((j + 1 : ℕ) : ℝ) / N)
      obtain ⟨t, ht, htc⟩ := nerve_starOpen C₁ (hH_U c ⟨hIcc (by omega), hIcc hj⟩)
      exact ⟨t, ht, htc _ (hq_box r j (by omega) hj r j (Or.inl rfl) (Or.inl rfl)),
        htc _ (hq_box r j (by omega) hj (r + 1) j (Or.inr rfl) (Or.inl rfl)),
        htc _ (hq_box r j (by omega) hj r (j + 1) (Or.inl rfl) (Or.inr rfl)),
        htc _ (hq_box r j (by omega) hj (r + 1) (j + 1) (Or.inr rfl) (Or.inr rfl))⟩
  have hrows : ∀ j ≤ N, (chainEval C₁ C₂ h₁ d₀ d₀' (rowFn 0) (N + 1)).2.1.1 =
      (chainEval C₁ C₂ h₁ d₀ d₀' (rowFn j) (N + 1)).2.1.1 := fun j hj ↦ by
    induction j with
    | zero => rfl | succ j ih => exact (ih (by omega)).trans (hrow_eq j (by omega))
  have htop : (chainEval C₁ C₂ h₁ d₀ d₀' (rowFn N) (N + 1)).2.1.1 = d₀'.1.1 := by
    have hconst (i : ℕ) (hi : i ≤ N + 1) : chainEval C₁ C₂ h₁ d₀ d₀' (rowFn N) i = (d₀, d₀') := by
      induction i with
      | zero => rfl
      | succ i ih => rw [chainEval, ih (by omega), show rowFn N (i + 1) = v₀ by simp [rowFn, q],
          step1_self (show (d₀, d₀').1.1.1 = v₀ from rfl)]
    rw [hconst (N + 1) le_rfl]
  let f_pad (i : ℕ) : C₁.V := if i = 0 then v₀ else v ((i - 1) / L)
  have hf_bot : ∀ n ≤ N, chainEval C₁ C₂ h₁ d₀ d₀' f_pad (n + 1) =
      (dEval k (w.take (n / L)) d₀, dEval k (w.take (n / L)) d₀') := fun n hn ↦ by
    induction n with
    | zero =>
      simp only [chainEval, Nat.zero_div, List.take_zero, dEval_nil]
      rw [show f_pad 1 = v₀ by simp [f_pad, hv0], step1_self (show (d₀, d₀').1.1.1 = v₀ from rfl)]
    | succ n ih =>
      have ihn := ih (by omega); have hf_t : f_pad (n + 2) = v ((n + 1) / L) := by simp [f_pad]
      rw [chainEval, ihn, hf_t]
      rcases div_succ_eq_self_or_succ n hL with hsame | hnext
      · rw [hsame]; exact step1_self rfl
      · rw [hnext]; set j := n / L
        have hj_lt : j < m := Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_left (by calc
          L * (j + 1) = L * ((n + 1) / L) := by rw [hnext]
          _ ≤ n + 1 := Nat.mul_div_le (n + 1) L
          _ ≤ L * m := hn) hL)
        have hadj := hv_adj j hj_lt
        have htake : w.take (j + 1) = w.take j ++ [w[j]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hj_lt]; rfl
        have hs : edgeStepIndex C₁ h₁ (dEval k (w.take j) d₀) (v (j + 1)) = w[j] := by
          rw [edgeStepIndex_eq_iff h₁ _ hadj]
          have hstep : (dStep k w[j] (dEval k (w.take j) d₀)).1.1 = v (j + 1) := by
            dsimp only [v]; rw [htake, dEval_append]; rfl
          rwa [show (dStep k w[j] (dEval k (w.take j) d₀)).1.1 =
            ((C₁.nextNeighbor (dEval k (w.take j) d₀).1.1)^[w[j].1]
              (mkNbr (dEval k (w.take j) d₀).2)).1 from dRho_iterate_snd _ _] at hstep
        rw [step1_ne hadj.ne, hs, htake, dEval_append, dEval_append]; rfl
  have hbot : (dEval k w d₀').1.1 = (chainEval C₁ C₂ h₁ d₀ d₀' (rowFn 0) (N + 1)).2.1.1 := by
    have hL_bot : (chainEval C₁ C₂ h₁ d₀ d₀' f_pad (N + 1)).2.1.1 =
        (chainEval C₁ C₂ h₁ d₀ d₀' (rowFn 0) (N + 1)).2.1.1 := by
      refine ladder_homotopy C₁ C₂ h₁ h₂ hk d₀ d₀' f_pad (rowFn 0) (N + 1) rfl rfl
        (by simp [f_pad, rowFn, N, Nat.mul_div_cancel_left m hL, hvm, q]) fun i hi ↦ ?_
      have hq0 (j : ℕ) (hj : j < m) (r : ℕ) (hr0 : j * L ≤ r) (hr1 : r ≤ (j + 1) * L) :
          (q r 0 : E₂) ∈ edgeFace j := by
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hrN : r ≤ N := hr1.trans ((Nat.mul_le_mul_right _ hj).trans_eq (Nat.mul_comm m L))
        have h0 : H ((r : ℝ) / N, 0) ∈ starOpen C₁ (q r 0) := by
          by_cases hr_lt : r < N
          · exact hq_mem r 0 hr_lt hN _ _ le_rfl (div_le_div_of_nonneg_right
              (by exact_mod_cast Nat.le_succ r) (by positivity)) (by simp) (by positivity)
          · have hr_eq : r = N := le_antisymm hrN (Nat.le_of_not_lt hr_lt)
            simp only [hr_eq, div_self hN_pos.ne', H, hγ1, q, lt_irrefl, false_and, dite_false]
            rw [hH_v0 0]; exact vertex_mem_starOpen_self C₁ v₀
        have hx0 : (j : ℝ) / m ≤ (r : ℝ) / N := by
          rw [div_le_div_iff₀ hm_pos hN_pos]
          calc (j : ℝ) * N = ((j * L : ℕ) : ℝ) * m := by push_cast [N]; ring
            _ ≤ (r : ℝ) * m := mul_le_mul_of_nonneg_right (by exact_mod_cast hr0) hm_pos.le
        have hx1 : (r : ℝ) / N ≤ ((j + 1 : ℕ) : ℝ) / m := by
          rw [div_le_div_iff₀ hN_pos hm_pos]
          calc (r : ℝ) * m ≤ (((j + 1) * L : ℕ) : ℝ) * m :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hr1) hm_pos.le
            _ = ((j + 1 : ℕ) : ℝ) * N := by push_cast [N]; ring
        exact h0.2 (edgeFace j) (hedgeFace j hj).1 (by simpa [H] using hγ_seg j hj _ hx0 hx1)
      cases i with
      | zero => exact ⟨edgeFace 0, (hedgeFace 0 hm).1,
          by simpa [f_pad, hv0] using (hedgeFace 0 hm).2.1,
          by simpa [f_pad, hv0] using (hedgeFace 0 hm).2.1,
          by simpa [rowFn, hv0] using (hedgeFace 0 hm).2.1, hq0 0 hm 0 (by simp) (Nat.zero_le _)⟩
      | succ r =>
        set j := r / L; have hrN : r < N := Nat.lt_of_succ_lt_succ hi
        have hj_lt : j < m := by change r < L * m at hrN; exact Nat.div_lt_of_lt_mul hrN
        have hj1 : r + 1 ≤ (j + 1) * L := by
          have hlt := Nat.lt_div_mul_add hL (a := r)
          change r < j * L + L at hlt; rw [Nat.succ_mul]; omega
        refine ⟨edgeFace j, (hedgeFace j hj_lt).1,
          by simpa [f_pad] using (hedgeFace j hj_lt).2.1, ?_,
          hq0 j hj_lt r (Nat.div_mul_le_self r L) (by omega),
          hq0 j hj_lt (r + 1) ((Nat.div_mul_le_self r L).trans (Nat.le_succ r)) hj1⟩
        simp only [f_pad, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
        rcases div_succ_eq_self_or_succ r hL with hsame | hnext
        · rw [hsame]; exact (hedgeFace j hj_lt).2.1
        · rw [hnext]; exact (hedgeFace j hj_lt).2.2
    have hev2 := congrArg (fun p : CDart C₁ × CDart C₂ ↦ p.2.1.1) (hf_bot N le_rfl)
    rw [Nat.mul_div_cancel_left m hL, show w.take m = w from List.take_length] at hev2
    exact hev2.symm.trans hL_bot
  exact hbot.trans ((hrows N le_rfl).trans htop)

private lemma closed_dart_walk_invariant (C₁ C₂ : RegTriChart) {k : ℕ} [NeZero k]
    (h₁ : C₁.deg = k) (h₂ : C₂.deg = k) (hk : 3 ≤ k) (d₀ : CDart C₁) (d₀' : CDart C₂)
    (w : List (Fin k)) (hw : dEval k w d₀ = d₀) : dEval k w d₀' = d₀' := by
  have hfst := closed_dart_walk_preserves_base_vertex C₁ C₂ h₁ h₂ hk d₀ d₀' w hw
  have hw2 : dEval k ([0] ++ w ++ [0]) (dAlpha d₀) = dAlpha d₀ := by
    simp only [dEval_append, dEval_cons, dEval_nil, dStep_zero, dAlpha_dAlpha, hw]
  have hsnd : (dEval k w d₀').1.2 = d₀'.1.2 := by
    have h2 := closed_dart_walk_preserves_base_vertex C₁ C₂ h₁ h₂ hk (dAlpha d₀) (dAlpha d₀')
      ([0] ++ w ++ [0]) hw2
    simp only [dEval_append, dEval_cons, dEval_nil, dStep_zero, dAlpha_dAlpha] at h2; exact h2
  exact Subtype.ext (Prod.ext hfst hsnd)

private lemma exists_word_reaching_dart (C : RegTriChart) {k : ℕ} [NeZero k] (hC : C.deg = k)
    (d₀ d : CDart C) : ∃ w : List (Fin k), dEval k w d₀ = d := by
  have hwalk : ∀ (a b : C.V) (p : C.G.Walk a b) (da : CDart C), da.1.1 = a →
      ∃ w : List (Fin k), (dEval k w da).1.1 = b := fun a b p ↦ by
    induction p with
    | nil => intro da ha; exact ⟨[], ha⟩
    | @cons a x b hadj _ ih =>
      intro da ha; let s := edgeStepIndex C hC da x
      obtain ⟨w', hw'⟩ := ih (dStep k s da) (by rw [dStep_edgeStepIndex hC da (ha ▸ hadj)])
      exact ⟨s :: w', hw'⟩
  obtain ⟨p⟩ := C.connected_G d₀.1.1 d.1.1; obtain ⟨w₁, hw₁⟩ := hwalk d₀.1.1 d.1.1 p d₀ rfl
  let d₁ := dEval k w₁ d₀
  obtain ⟨m, hm⟩ := C.single_orbit_nextNeighbor d₁.1.1 (mkNbr d₁.2) (mkNbr (hw₁ ▸ d.2))
  let s : Fin k := ⟨m % k, Nat.mod_lt m (Nat.pos_of_ne_zero (NeZero.ne k))⟩
  refine ⟨w₁ ++ [s, 0], ?_⟩; rw [dEval_append, dEval_step_zero]
  refine Subtype.ext (Prod.ext ((dRho_iterate_fst d₁ s.1).trans hw₁) ?_)
  rw [dRho_iterate_snd]; change ((C.nextNeighbor d₁.1.1)^[m % k] (mkNbr d₁.2)).1 = d.1.2
  rw [← nextNeighbor_iterate_mod_k hC]; exact congrArg Subtype.val hm

private structure ChartIso (C₁ C₂ : RegTriChart) where
  toEquiv : C₁.V ≃ C₂.V
  map_adj : ∀ {p q : C₁.V}, C₁.G.Adj p q ↔ C₂.G.Adj (toEquiv p) (toEquiv q)
  map_opp : ∀ (p q : C₁.V) (h : C₁.G.Adj p q),
    (toEquiv ⟨C₁.leftOppVertex p q h, (C₁.mem_V_iff _).mpr
      ⟨_, C₁.leftFace_eq_triple_mem p q h, by simp⟩⟩ : E₂) =
      C₂.leftOppVertex (toEquiv p) (toEquiv q) (map_adj.mp h)

private lemma exists_chart_iso (C₁ C₂ : RegTriChart) {k : ℕ}
    (h₁ : C₁.deg = k) (h₂ : C₂.deg = k) (hk : 3 ≤ k) (d₀ : CDart C₁) (d₀' : CDart C₂) :
    ∃ φ : ChartIso C₁ C₂, φ.toEquiv d₀.1.1 = d₀'.1.1 ∧ φ.toEquiv d₀.1.2 = d₀'.1.2 := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hwell (A B : RegTriChart) (hA : A.deg = k) (hB : B.deg = k) (a₀ : CDart A) (b₀ : CDart B)
      (w₁ w₂ : List (Fin k)) (heq : dEval k w₁ a₀ = dEval k w₂ a₀) :
      dEval k w₁ b₀ = dEval k w₂ b₀ := by
    obtain ⟨wb, hwb⟩ := exists_word_reaching_dart A hA (dEval k w₁ a₀) a₀
    have h1' := closed_dart_walk_invariant A B hA hB hk a₀ b₀ (w₁ ++ wb)
      (by rw [dEval_append, hwb])
    have h2' := closed_dart_walk_invariant A B hA hB hk a₀ b₀ (w₂ ++ wb)
      (by rw [dEval_append, ← heq, hwb])
    rw [dEval_append] at h1' h2'; exact dEval_injective k wb (h1'.trans h2'.symm)
  let dartF (d : CDart C₁) : CDart C₂ :=
    dEval k (exists_word_reaching_dart C₁ h₁ d₀ d).choose d₀'
  let dartG (d' : CDart C₂) : CDart C₁ :=
    dEval k (exists_word_reaching_dart C₂ h₂ d₀' d').choose d₀
  have hdartF_eval (w : List (Fin k)) : dartF (dEval k w d₀) = dEval k w d₀' :=
    hwell C₁ C₂ h₁ h₂ d₀ d₀' _ w (exists_word_reaching_dart C₁ h₁ d₀ (dEval k w d₀)).choose_spec
  have hdartG_eval (w : List (Fin k)) : dartG (dEval k w d₀') = dEval k w d₀ :=
    hwell C₂ C₁ h₂ h₁ d₀' d₀ _ w (exists_word_reaching_dart C₂ h₂ d₀' (dEval k w d₀')).choose_spec
  have hFG (d : CDart C₁) : dartG (dartF d) = d := by
    obtain ⟨w, hw⟩ := exists_word_reaching_dart C₁ h₁ d₀ d; rw [← hw, hdartF_eval, hdartG_eval]
  have hGF (d' : CDart C₂) : dartF (dartG d') = d' := by
    obtain ⟨w, hw⟩ := exists_word_reaching_dart C₂ h₂ d₀' d'; rw [← hw, hdartG_eval, hdartF_eval]
  have hF_alpha (d : CDart C₁) : dartF (dAlpha d) = dAlpha (dartF d) := by
    obtain ⟨w, hw⟩ := exists_word_reaching_dart C₁ h₁ d₀ d
    rw [← hw, show dAlpha (dEval k w d₀) = dEval k (w ++ [0]) d₀ by rw [dEval_append]; rfl,
      hdartF_eval, hdartF_eval, dEval_append]; rfl
  have hG_alpha (d' : CDart C₂) : dartG (dAlpha d') = dAlpha (dartG d') := by
    obtain ⟨w, hw⟩ := exists_word_reaching_dart C₂ h₂ d₀' d'
    rw [← hw, show dAlpha (dEval k w d₀') = dEval k (w ++ [0]) d₀' by rw [dEval_append]; rfl,
      hdartG_eval, hdartG_eval, dEval_append]; rfl
  have hrho_eval (C : RegTriChart) (x : CDart C) : dRho x = dEval k [1, 0] x := by
    rw [dEval_step_zero, fin_val_one hk, Function.iterate_one]
  have hF_rho (d : CDart C₁) : dartF (dRho d) = dRho (dartF d) := by
    obtain ⟨w, hw⟩ := exists_word_reaching_dart C₁ h₁ d₀ d
    rw [← hw, hrho_eval C₁, ← dEval_append, hdartF_eval, hdartF_eval,
      dEval_append, ← hrho_eval C₂]
  have hG_rho (d' : CDart C₂) : dartG (dRho d') = dRho (dartG d') := by
    obtain ⟨w, hw⟩ := exists_word_reaching_dart C₂ h₂ d₀' d'
    rw [← hw, hrho_eval C₂, ← dEval_append, hdartG_eval, hdartG_eval,
      dEval_append, ← hrho_eval C₁]
  have hfst_congr {A B : RegTriChart} (F : CDart A → CDart B)
      (hFrho : ∀ x, F (dRho x) = dRho (F x)) {d₁ d₂ : CDart A} (heq : d₁.1.1 = d₂.1.1) :
      (F d₁).1.1 = (F d₂).1.1 := by
    obtain ⟨m, hm⟩ := A.single_orbit_nextNeighbor d₁.1.1 (mkNbr d₁.2) (mkNbr (heq ▸ d₂.2))
    have hd₂ : dRho^[m] d₁ = d₂ := Subtype.ext (Prod.ext ((dRho_iterate_fst d₁ m).trans heq)
      (by rw [dRho_iterate_snd]; exact congrArg Subtype.val hm))
    have hFm (n : ℕ) (x : CDart A) : F (dRho^[n] x) = dRho^[n] (F x) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hFrho, ih]
    rw [← hd₂, hFm, dRho_iterate_fst]
  let toF (p : C₁.V) : C₂.V :=
    (dartF ⟨(p, (C₁.exists_adj p).choose), (C₁.exists_adj p).choose_spec⟩).1.1
  let toG (q : C₂.V) : C₁.V :=
    (dartG ⟨(q, (C₂.exists_adj q).choose), (C₂.exists_adj q).choose_spec⟩).1.1
  have htoF_dart (d : CDart C₁) : toF d.1.1 = (dartF d).1.1 := hfst_congr dartF hF_rho rfl
  have htoG_dart (d' : CDart C₂) : toG d'.1.1 = (dartG d').1.1 := hfst_congr dartG hG_rho rfl
  let φ : C₁.V ≃ C₂.V :=
    { toFun := toF, invFun := toG
      left_inv p := by
        let d : CDart C₁ := ⟨(p, (C₁.exists_adj p).choose), (C₁.exists_adj p).choose_spec⟩
        change toG (dartF d).1.1 = p; rw [htoG_dart (dartF d), hFG d]
      right_inv q := by
        let d' : CDart C₂ := ⟨(q, (C₂.exists_adj q).choose), (C₂.exists_adj q).choose_spec⟩
        change toF (dartG d').1.1 = q; rw [htoF_dart (dartG d'), hGF d'] }
  have hφ_adj {p q : C₁.V} : C₁.G.Adj p q ↔ C₂.G.Adj (φ p) (φ q) := ⟨fun hpq ↦ by
    let d : CDart C₁ := ⟨(p, q), hpq⟩; have h1' := htoF_dart d
    have h2' := htoF_dart (dAlpha d); rw [hF_alpha] at h2'
    change toF q = (dAlpha (dartF d)).1.1 at h2'
    change C₂.G.Adj (toF p) (toF q); rw [h1', h2']; exact (dartF d).2, fun hφpq ↦ by
    let d' : CDart C₂ := ⟨(φ p, φ q), hφpq⟩
    have h1' : p = (dartG d').1.1 := (φ.left_inv p).symm.trans (htoG_dart d')
    have h2' : q = (dartG d').1.2 := by
      have := htoG_dart (dAlpha d'); rw [hG_alpha] at this; exact (φ.left_inv q).symm.trans this
    rw [h1', h2']; exact (dartG d').2⟩
  have hφ_opp (p q : C₁.V) (h : C₁.G.Adj p q) : (φ ⟨C₁.leftOppVertex p q h,
      (C₁.mem_V_iff _).mpr ⟨_, C₁.leftFace_eq_triple_mem p q h, by simp⟩⟩ : E₂) =
      C₂.leftOppVertex (φ p) (φ q) (hφ_adj.mp h) := by
    let d : CDart C₁ := ⟨(p, q), h⟩; have h1' : φ p = (dartF d).1.1 := htoF_dart d
    have h2' : φ q = (dartF d).1.2 := by have := htoF_dart (dAlpha d); rwa [hF_alpha] at this
    have h3' : φ ⟨C₁.leftOppVertex p q h, (C₁.mem_V_iff _).mpr
        ⟨_, C₁.leftFace_eq_triple_mem p q h, by simp⟩⟩ = (dartF (dRho d)).1.2 := by
      have hdr : (dRho d).1.2 = C₁.leftOppVertex p q h := C₁.val_nextNeighbor p ⟨q, h⟩
      have h3 := htoF_dart (dAlpha (dRho d)); rw [hF_alpha] at h3
      exact (congrArg (fun x : C₁.V ↦ φ x) (Subtype.ext hdr.symm)).trans h3
    have hdF : dartF d = ⟨(φ p, φ q), hφ_adj.mp h⟩ := Subtype.ext (Prod.ext h1'.symm h2'.symm)
    rw [h3', hF_rho, hdF]; exact C₂.val_nextNeighbor (φ p) (mkNbr (hφ_adj.mp h))
  refine ⟨⟨φ, hφ_adj, hφ_opp⟩, ?_, ?_⟩
  · have := htoF_dart d₀; rwa [show dartF d₀ = d₀' from hdartF_eval []] at this
  · have := htoF_dart (dAlpha d₀); rwa [hF_alpha, show dartF d₀ = d₀' from hdartF_eval []] at this

/-! ### Section 3: Planar-to-Hyperbolic Combinatorial Isomorphism -/

/-- Combinatorial isomorphism between a planar triangulation `T` and a hyperbolic triangulation
`H`, preserving adjacency, triangular faces, and counterclockwise `leftOppVertex`. -/
@[ext]
structure PlanarToHyperbolicIso (T : PlanarTriangulation) (H : HyperbolicTriangulation) where
  /-- Underlying bijection between vertex sets. -/
  toEquiv : T.vertices ≃ H.vertices
  /-- Equivalence preserves 1-skeleton adjacency in both directions. -/
  map_adj : ∀ {p q : T.vertices},
    T.oneSkeleton.Adj p q ↔ H.oneSkeleton.Adj (toEquiv p) (toEquiv q)
  /-- Equivalence preserves triangular faces in both directions. -/
  map_face : ∀ t : Finset T.vertices,
    t.image (fun v ↦ v.1) ∈ T.faces ↔ (t.image toEquiv).image (fun v ↦ v.1) ∈ H.faces
  /-- Equivalence preserves counterclockwise opposite vertices along directed edges. -/
  map_leftOppVertex : ∀ (p q : T.vertices) (h : T.oneSkeleton.Adj p q),
    (toEquiv ⟨T.leftOppVertex p q h, T.leftOppVertex_mem_vertices p q h⟩ :
      EuclideanSpace ℝ (Fin 2)) = H.leftOppVertex (toEquiv p) (toEquiv q) (map_adj.mp h)

/-- Any `k`-regular (`k ≥ 3`) planar and hyperbolic triangulations admit a combinatorial
isomorphism sending a chosen directed edge `(p₀, p₁)` of `T` to a chosen directed edge
`(q₀, q₁)` of `H`. -/
theorem exists_planarToHyperbolicIso_pointing
    (T : PlanarTriangulation) (H : HyperbolicTriangulation) {k : ℕ} (hk : 3 ≤ k)
    (hT : ∀ p, Nat.card (T.oneSkeleton.neighborSet p) = k)
    (hH : ∀ q, Nat.card (H.oneSkeleton.neighborSet q) = k)
    (p₀ p₁ : T.vertices) (hp : T.oneSkeleton.Adj p₀ p₁)
    (q₀ q₁ : H.vertices) (hq : H.oneSkeleton.Adj q₀ q₁) :
    ∃ iso : PlanarToHyperbolicIso T H, iso.toEquiv p₀ = q₀ ∧ iso.toEquiv p₁ = q₁ := by
  classical
  let C₁ := RegTriChart.ofPlanar T k hk hT; let C₂ := RegTriChart.ofHyperbolic H k hk hH
  obtain ⟨iso, hp0, hp1⟩ := exists_chart_iso C₁ C₂ (k := k)
    (show C₁.deg = k from rfl) (show C₂.deg = k from rfl) hk ⟨(p₀, p₁), hp⟩ ⟨(q₀, q₁), hq⟩
  let φ := iso.toEquiv
  have mapTri (A B : RegTriChart) (ψ : ChartIso A B) (t : Finset A.V)
      (ht : t.image (fun v ↦ v.1) ∈ A.faces) :
      (t.image ψ.toEquiv).image (fun v ↦ v.1) ∈ B.faces := by
    have hcard : (t.image (fun v : A.V ↦ v.1)).card = 3 := A.card_eq_three _ ht
    have ht_card : 2 ≤ t.card := by
      have := Finset.card_image_le (f := fun v : A.V ↦ v.1) (s := t); omega
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < t.card)
    have hadj_ab := A.adj_of_mem_face_ne ht (Finset.mem_image_of_mem _ ha)
      (Finset.mem_image_of_mem _ hb) hab
    have heq_triple {x y : A.V} (hxy : A.G.Adj x y)
        (hteq : t.image (fun v : A.V ↦ v.1) = {(x : E₂), (y : E₂), A.leftOppVertex x y hxy}) :
        (t.image ψ.toEquiv).image (fun v : B.V ↦ v.1) ∈ B.faces := by
      let z : A.V := ⟨A.leftOppVertex x y hxy,
        (A.mem_V_iff _).mpr ⟨_, A.leftFace_eq_triple_mem x y hxy, by simp⟩⟩
      have hmem_t (v : A.V) (hv : v.1 ∈ t.image (fun u : A.V ↦ u.1)) : v ∈ t := by
        obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp hv; rwa [Subtype.ext hu'] at hu
      have hx := hmem_t x (by rw [hteq]; simp); have hy := hmem_t y (by rw [hteq]; simp)
      have hz := hmem_t z (by rw [hteq]; simp [z])
      have ht_eq3 : t = {x, y, z} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hw ↦ ?_, by rintro (rfl | rfl | rfl) <;> assumption⟩
        have hwm := Finset.mem_image_of_mem (fun u : A.V ↦ u.1) hw
        rw [hteq] at hwm; simp only [Finset.mem_insert, Finset.mem_singleton] at hwm
        rcases hwm with h | h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Subtype.ext h))
      rw [ht_eq3]; simp only [Finset.image_insert, Finset.image_singleton]
      rw [ψ.map_opp x y hxy]
      exact B.leftFace_eq_triple_mem (ψ.toEquiv x) (ψ.toEquiv y) (ψ.map_adj.mp hxy)
    rcases A.eq_left_or_right a b hadj_ab ht (Finset.mem_image_of_mem _ ha)
        (Finset.mem_image_of_mem _ hb) with hL | hR
    · exact heq_triple hadj_ab hL
    · exact heq_triple hadj_ab.symm
        (by rw [hR]; ext v; simp [Finset.mem_insert, Finset.mem_singleton, or_left_comm])
  let iso_symm : ChartIso C₂ C₁ :=
    { toEquiv := φ.symm
      map_adj {a b} := by rw [iso.map_adj, φ.apply_symm_apply, φ.apply_symm_apply]
      map_opp a b h := by
        have hadj_s : C₁.G.Adj (φ.symm a) (φ.symm b) := by
          rwa [iso.map_adj, φ.apply_symm_apply, φ.apply_symm_apply]
        have hz : φ ⟨C₁.leftOppVertex (φ.symm a) (φ.symm b) hadj_s, (C₁.mem_V_iff _).mpr
            ⟨_, C₁.leftFace_eq_triple_mem (φ.symm a) (φ.symm b) hadj_s, by simp⟩⟩ =
            ⟨C₂.leftOppVertex a b h, (C₂.mem_V_iff _).mpr
              ⟨_, C₂.leftFace_eq_triple_mem a b h, by simp⟩⟩ :=
          Subtype.ext ((iso.map_opp (φ.symm a) (φ.symm b) hadj_s).trans
            (by dsimp only [φ]; simp only [Equiv.apply_symm_apply]))
        exact congrArg (fun x : C₁.V ↦ (x : E₂)) (φ.symm_apply_eq.mpr hz.symm) }
  have hface (t : Finset T.vertices) :
      t.image (fun v ↦ v.1) ∈ T.faces ↔ (t.image φ).image (fun v ↦ v.1) ∈ H.faces :=
    ⟨fun ht ↦ mapTri C₁ C₂ iso t ht, fun ht ↦ by
      let t₁ : Finset C₁.V := t
      have hback := mapTri C₂ C₁ iso_symm (t₁.image φ) ht
      have himg : (t₁.image φ).image iso_symm.toEquiv = t₁ := by
        rw [Finset.image_image]
        simp [iso_symm, Function.comp_def]
      rwa [himg] at hback⟩
  exact ⟨⟨φ, iso.map_adj, hface, iso.map_opp⟩, hp0, hp1⟩

/-- Any `k`-regular (`k ≥ 3`) planar and hyperbolic triangulations are combinatorially
isomorphic. -/
theorem exists_planarToHyperbolicIso
    (T : PlanarTriangulation) (H : HyperbolicTriangulation) {k : ℕ} (hk : 3 ≤ k)
    (hT : ∀ p, Nat.card (T.oneSkeleton.neighborSet p) = k)
    (hH : ∀ q, Nat.card (H.oneSkeleton.neighborSet q) = k) :
    Nonempty (PlanarToHyperbolicIso T H) := by
  obtain ⟨p₀⟩ := T.nonempty_vertices.to_subtype
  obtain ⟨p₁⟩ := (Nat.card_pos_iff.mp (by rw [hT p₀]; omega)).1
  obtain ⟨q₀⟩ := H.nonempty_vertices.to_subtype
  obtain ⟨q₁⟩ := (Nat.card_pos_iff.mp (by rw [hH q₀]; omega)).1
  obtain ⟨iso, _⟩ := exists_planarToHyperbolicIso_pointing T H hk hT hH p₀ p₁ p₁.2 q₀ q₁ q₁.2
  exact ⟨iso⟩

end PaperLib.EuclideanGeometry

