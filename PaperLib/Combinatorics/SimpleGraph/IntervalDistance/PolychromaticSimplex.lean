module

public import PaperLib.Combinatorics.SimpleGraph.IntervalDistance.Basic
public import PaperLib.Geometry.Convex.BorsukCovering.Basic

import PaperLib.AlgebraicTopology.Sphere.Degree
import PaperLib.Topology.Dimension.EuclideanDimension

/-!
# Polychromatic Regular Unit Simplices and Higher-Dimensional Interval-Distance Lower Bounds

This module proves the general $n$-dimensional polychromatic regular unit simplex theorem and the
resulting quadratic chromatic number lower bound $\binom{n + 2}{2} = (n + 1)(n + 2) / 2$ for
ambient interval-distance graphs `PaperLib.SimpleGraph.intervalDistGraph (EuclideanSpace ℝ (Fin n))
(1 - ε) (1 + ε)` (`ε > 0`) and `PaperLib.SimpleGraph.intervalDistGraph (EuclideanSpace ℝ (Fin n))
1 d` (`1 < d`):

1. **Moment-curve subspace avoidance**:
   `PaperLib.EuclideanSpace.exists_mem_sphere_notMem_submodules` constructs a unit vector in
   `EuclideanSpace ℝ (Fin (m + 1))` avoiding any finite family of proper submodules via the
   algebraic moment curve $t \mapsto (1, t, \dots, t^m)$.
2. **Color-component `2η'`-graph and thickening**: `PaperLib.Metric.colorStepGraph`,
   `PaperLib.Metric.colorComponentSet`, diameter bounds `< 1 - ε + 2η'`, neighborhood-multiplicity
   bounds, and compact $\delta_0$-thickening
   `PaperLib.Metric.exists_closed_cover_thickening_of_not_isPolychromaticOn`.
3. **Cube and sphere polychromatic theorems**:
   `PaperLib.EuclideanSpace.exists_isPolychromatic_of_proper_cube` via Lebesgue's brick covering
   theorem (`not_hasCoveringDimLT_unitCube`), and
   `PaperLib.EuclideanSpace.exists_isPolychromaticOn_sphere_of_proper` via spherical degree theory
   (`ContinuousMap.sphereDegree`).
4. **Regular unit simplex geometry and main theorems**:
   `PaperLib.EuclideanSpace.regularUnitSimplex`, `PaperLib.EuclideanSpace.dist_regularUnitSimplex`,
   `PaperLib.EuclideanSpace.barycenter_dist_sq_of_regularUnitSimplex`,
   `PaperLib.EuclideanSpace.exists_isometry_sphere_regularUnitSimplex`,
   `PaperLib.EuclideanSpace.exists_polychromatic_regularUnitSimplex`,
   `PaperLib.SimpleGraph.choose_two_le_chromaticNumber_intervalDistGraph_euclidean`,
   `PaperLib.SimpleGraph.mul_div_two_le_chromaticNumber_intervalDistGraph_euclidean`,
   `PaperLib.SimpleGraph.choose_two_le_chromaticNumber_intervalDistGraph_euclidean_of_one_lt`,
   `PaperLib.SimpleGraph.six_le_chromaticNumber_intervalDistGraph_plane_of_pos`, and
   `PaperLib.SimpleGraph.six_le_chromaticNumber_intervalDistGraph_plane_of_one_lt`.

## Main declarations

- `PaperLib.EuclideanSpace.exists_mem_sphere_notMem_submodules`
- `PaperLib.Metric.colorStepGraph`, `PaperLib.Metric.colorStepGraph_def`,
  `PaperLib.Metric.colorStepGraph_adj`, `PaperLib.Metric.colorComponentSet`,
  `PaperLib.Metric.colorComponentSet_def`, `PaperLib.Metric.mem_colorComponentSet_iff`,
  `PaperLib.Metric.colorComponentSet_subset`, `PaperLib.Metric.isClosed_colorComponentSet`,
  `PaperLib.Metric.colorComponentSet_nonempty`, `PaperLib.Metric.iUnion_colorComponentSet`,
  `PaperLib.Metric.eq_color_and_dist_lt_of_colorStepGraph_walk`,
  `PaperLib.Metric.eq_color_and_dist_lt_of_colorStepGraph_connectedComponent`,
  `PaperLib.Metric.diam_colorComponentSet_le`,
  `PaperLib.Metric.ncard_colorComponentSet_le_of_not_isPolychromaticOn`,
  `PaperLib.Metric.exists_closed_cover_thickening_of_not_isPolychromaticOn`
- `PaperLib.EuclideanSpace.exists_isPolychromatic_of_proper_cube`
- `PaperLib.EuclideanSpace.exists_isPolychromaticOn_sphere_of_proper`
- `PaperLib.EuclideanSpace.regularUnitSimplex`, `PaperLib.EuclideanSpace.regularUnitSimplex_def`,
  `PaperLib.EuclideanSpace.regularUnitSimplex_zero`,
  `PaperLib.EuclideanSpace.regularUnitSimplex_succ`,
  `PaperLib.EuclideanSpace.regularUnitSimplex_of_pos`,
  `PaperLib.EuclideanSpace.dist_regularUnitSimplex`,
  `PaperLib.EuclideanSpace.barycenter_dist_sq_of_regularUnitSimplex`,
  `PaperLib.EuclideanSpace.exists_isometry_sphere_regularUnitSimplex`,
  `PaperLib.EuclideanSpace.exists_dist_eq_one_of_regularUnitSimplex`,
  `PaperLib.EuclideanSpace.exists_polychromatic_regularUnitSimplex`,
  `PaperLib.SimpleGraph.Coloring.exists_polychromatic_regularUnitSimplex`,
  `PaperLib.SimpleGraph.choose_two_le_chromaticNumber_intervalDistGraph_euclidean`,
  `PaperLib.SimpleGraph.mul_div_two_le_chromaticNumber_intervalDistGraph_euclidean`,
  `PaperLib.SimpleGraph.choose_two_le_chromaticNumber_intervalDistGraph_euclidean_of_one_lt`,
  `PaperLib.SimpleGraph.six_le_chromaticNumber_intervalDistGraph_plane_of_pos`,
  `PaperLib.SimpleGraph.six_le_chromaticNumber_intervalDistGraph_plane_of_one_lt`

## References

- D. G. Larman and C. A. Rogers, *The realization of distances within sets in Euclidean space*,
  Mathematika (1972), doi:10.1112/s0025579300004903.
- P. Erdős, R. L. Graham, P. Montgomery, B. L. Rothschild, J. Spencer, and E. G. Straus,
  *Euclidean Ramsey theorems. I*, Journal of Combinatorial Theory, Series A (1973),
  doi:10.1016/0097-3165(73)90011-3.
- E. Naslund, *Monochromatic equilateral triangles in the unit distance graph*,
  Bulletin of the London Mathematical Society (2020), doi:10.1112/blms.12359.
- A. Soifer, *The Mathematical Coloring Book*, Springer (2009),
  doi:10.1007/978-0-387-74642-5.
- J. Matoušek, *Lectures on Discrete Geometry*, Springer (2002),
  doi:10.1007/978-1-4613-0039-7.
-/

public section

namespace PaperLib

open _root_.Metric Set
open scoped BigOperators Function RealInnerProductSpace

/-! ### 1. Moment-curve subspace avoidance -/

namespace EuclideanSpace

private lemma exists_poly_orthogonal_of_ne_top {m : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1)))} (hW : W ≠ ⊤) :
    ∃ P : Polynomial ℝ, P ≠ 0 ∧
      ∀ t : ℝ, (WithLp.toLp 2 (fun j : Fin (m + 1) ↦ t ^ (j : ℕ))) ∈ W → P.IsRoot t := by
  have hW_perp : Wᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hW
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_perp
  let P : Polynomial ℝ := ∑ j : Fin (m + 1), Polynomial.C (u j) * Polynomial.X ^ (j : ℕ)
  refine ⟨P, ?_, fun t ht ↦ ?_⟩
  · have hcoord : ∃ j : Fin (m + 1), u j ≠ 0 := by
      by_contra! hzero
      exact hu_ne (PiLp.ext hzero)
    obtain ⟨j₀, hj₀⟩ := hcoord
    intro hP0
    have hcoeff0 : P.coeff (j₀ : ℕ) = 0 := by rw [hP0, Polynomial.coeff_zero]
    have hcoeff_eq : P.coeff (j₀ : ℕ) = u j₀ := by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j₀]
      · simp
      · intro j _ hne
        simp [Fin.val_ne_of_ne hne.symm]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ j₀))
    exact hj₀ (hcoeff_eq.symm.trans hcoeff0)
  · rw [Polynomial.IsRoot, Polynomial.eval_finsetSum]
    have hinner : inner ℝ (WithLp.toLp 2 (fun j : Fin (m + 1) ↦ t ^ (j : ℕ))) u = 0 :=
      Submodule.inner_right_of_mem_orthogonal ht hu_mem
    have hsum : (∑ j : Fin (m + 1),
        (Polynomial.C (u j) * Polynomial.X ^ (j : ℕ)).eval t) =
        inner ℝ (WithLp.toLp 2 (fun j : Fin (m + 1) ↦ t ^ (j : ℕ))) u := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Real.inner_apply, mul_comm]
    exact hsum.trans hinner

/-- Given any finite collection `S` of proper submodules of `EuclideanSpace ℝ (Fin (m + 1))`,
there exists a unit vector `q ∈ Metric.sphere 0 1` avoiding every submodule `W ∈ S`. -/
theorem exists_mem_sphere_notMem_submodules {m : ℕ}
    (S : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1)))))
    (hS : ∀ W ∈ S, W ≠ ⊤) :
    ∃ q ∈ _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, ∀ W ∈ S, q ∉ W := by
  classical
  let E := EuclideanSpace ℝ (Fin (m + 1))
  choose P hP_ne hP_root using
    fun W : {W : Submodule ℝ E // W ∈ S} ↦ exists_poly_orthogonal_of_ne_top (hS W.1 W.2)
  let R : Finset ℝ := S.attach.biUnion fun W ↦ (P W).roots.toFinset
  obtain ⟨t, htR⟩ := Infinite.exists_notMem_finset R
  let γ : E := WithLp.toLp 2 (fun j : Fin (m + 1) ↦ t ^ (j : ℕ))
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have h0' := congrArg (fun v : E ↦ v ⟨0, Nat.succ_pos m⟩) h0
    simp [γ] at h0'
  have hnorm_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ_ne
  refine ⟨‖γ‖⁻¹ • γ, ?_, fun W hW hmem ↦ ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
  · have hγ_mem : γ ∈ W := by
      have hsmul := W.smul_mem ‖γ‖ hmem
      rwa [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul] at hsmul
    have hroot : (P ⟨W, hW⟩).IsRoot t := hP_root ⟨W, hW⟩ t hγ_mem
    have ht_roots : t ∈ (P ⟨W, hW⟩).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hP_ne ⟨W, hW⟩)).mpr hroot)
    exact htR (Finset.mem_biUnion.mpr ⟨⟨W, hW⟩, Finset.mem_attach S ⟨W, hW⟩, ht_roots⟩)

end EuclideanSpace

/-! ### 2. Color-component `2η'`-graph and compact thickening -/

namespace Metric

section ColorComponentGraph

/-- The `2η'`-graph on a finite point set `V : Finset E` under coloring `c : E → α`, joining
distinct vertices `u ≠ v` of the same color `c u.1 = c v.1` with `dist u.1 v.1 ≤ 2 * η'`. -/
def colorStepGraph {E α : Type*} [MetricSpace E] (c : E → α) (η' : ℝ) (V : Finset E) :
    _root_.SimpleGraph V where
  Adj u v := u ≠ v ∧ c u.1 = c v.1 ∧ dist u.1 v.1 ≤ 2 * η'
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, by rw [dist_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `PaperLib.Metric.colorStepGraph`. -/
theorem colorStepGraph_def {E α : Type*} [MetricSpace E] (c : E → α) (η' : ℝ) (V : Finset E) :
    colorStepGraph c η' V =
      _root_.SimpleGraph.mk (fun u v : V ↦ u ≠ v ∧ c u.1 = c v.1 ∧ dist u.1 v.1 ≤ 2 * η')
        ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, by rw [dist_comm]; exact h.2.2⟩⟩
        ⟨fun _ h ↦ h.1 rfl⟩ := by
  rfl

/-- Adjacency characterization in `PaperLib.Metric.colorStepGraph`. -/
@[simp, grind =]
theorem colorStepGraph_adj {E α : Type*} [MetricSpace E] {c : E → α} {η' : ℝ} {V : Finset E}
    {u v : V} :
    (colorStepGraph c η' V).Adj u v ↔ u ≠ v ∧ c u.1 = c v.1 ∧ dist u.1 v.1 ≤ 2 * η' :=
  Iff.rfl

/-- Closed neighborhood `F_K` associated to a connected component `K` of `colorStepGraph c η' V`
inside a subset `X : Set E`. -/
def colorComponentSet {E α : Type*} [MetricSpace E] (X : Set E) (c : E → α) (η' : ℝ)
    (V : Finset E) (K : (colorStepGraph c η' V).ConnectedComponent) : Set E :=
  ⋃ (v : V) (_ : (colorStepGraph c η' V).connectedComponentMk v = K), closedBall v.1 η' ∩ X

/-- Definitional expansion of `PaperLib.Metric.colorComponentSet`. -/
theorem colorComponentSet_def {E α : Type*} [MetricSpace E] (X : Set E) (c : E → α) (η' : ℝ)
    (V : Finset E) (K : (colorStepGraph c η' V).ConnectedComponent) :
    colorComponentSet X c η' V K =
      ⋃ (v : V) (_ : (colorStepGraph c η' V).connectedComponentMk v = K),
        closedBall v.1 η' ∩ X := by
  rfl

/-- Membership characterization for `PaperLib.Metric.colorComponentSet`. -/
theorem mem_colorComponentSet_iff {E α : Type*} [MetricSpace E] {X : Set E} {c : E → α}
    {η' : ℝ} {V : Finset E} {K : (colorStepGraph c η' V).ConnectedComponent} {x : E} :
    x ∈ colorComponentSet X c η' V K ↔
      x ∈ X ∧ ∃ v : V, (colorStepGraph c η' V).connectedComponentMk v = K ∧
        dist x v.1 ≤ η' := by
  simp only [colorComponentSet, mem_iUnion, mem_inter_iff, mem_closedBall]
  exact ⟨fun ⟨v, hvK, hdist, hx⟩ ↦ ⟨hx, v, hvK, hdist⟩,
    fun ⟨hx, v, hvK, hdist⟩ ↦ ⟨v, hvK, hdist, hx⟩⟩

/-- Every component set `colorComponentSet X c η' V K` is contained in `X`. -/
theorem colorComponentSet_subset {E α : Type*} [MetricSpace E] {X : Set E} {c : E → α}
    {η' : ℝ} {V : Finset E} (K : (colorStepGraph c η' V).ConnectedComponent) :
    colorComponentSet X c η' V K ⊆ X :=
  fun _ hx ↦ (mem_colorComponentSet_iff.mp hx).1

/-- When `X` is closed in `E`, every `colorComponentSet X c η' V K` is closed. -/
theorem isClosed_colorComponentSet {E α : Type*} [MetricSpace E] {X : Set E} (hX : IsClosed X)
    {c : E → α} {η' : ℝ} {V : Finset E}
    (K : (colorStepGraph c η' V).ConnectedComponent) :
    IsClosed (colorComponentSet X c η' V K) := by
  rw [colorComponentSet_def]
  exact isClosed_iUnion_of_finite fun _ ↦ isClosed_iUnion_of_finite fun _ ↦
    isClosed_closedBall.inter hX

/-- When `(V : Set E) ⊆ X` and `0 ≤ η'`, every `colorComponentSet X c η' V K` is nonempty. -/
theorem colorComponentSet_nonempty {E α : Type*} [MetricSpace E] {X : Set E} {c : E → α}
    {η' : ℝ} (hη' : 0 ≤ η') {V : Finset E} (hVX : (V : Set E) ⊆ X)
    (K : (colorStepGraph c η' V).ConnectedComponent) :
    (colorComponentSet X c η' V K).Nonempty := by
  obtain ⟨v, rfl⟩ := Quot.exists_rep K
  exact ⟨v.1, mem_colorComponentSet_iff.mpr
    ⟨hVX v.2, v, rfl, (dist_self v.1).symm ▸ hη'⟩⟩

/-- When `V` is an `η'`-net for `X` (`X ⊆ ⋃ v ∈ V, closedBall v η'`), the sets
`colorComponentSet X c η' V K` cover `X`. -/
theorem iUnion_colorComponentSet {E α : Type*} [MetricSpace E] {X : Set E} {c : E → α}
    {η' : ℝ} {V : Finset E} (hcov : X ⊆ ⋃ v ∈ V, closedBall v η') :
    (⋃ K, colorComponentSet X c η' V K) = X := by
  refine Subset.antisymm (iUnion_subset fun K ↦ colorComponentSet_subset K) fun x hxX ↦ ?_
  obtain ⟨v, hvV, hxv⟩ := mem_iUnion₂.mp (hcov hxX)
  exact mem_iUnion.mpr ⟨(colorStepGraph c η' V).connectedComponentMk ⟨v, hvV⟩,
    mem_colorComponentSet_iff.mpr ⟨hxX, ⟨v, hvV⟩, rfl, mem_closedBall.mp hxv⟩⟩

/-- Along any walk in `colorStepGraph c η' V` (with `0 < ε < 1`, `2 * η' ≤ ε`, `(V : Set E) ⊆ X`,
and `c` proper on `X` for `intervalDistGraph E (1 - ε) (1 + ε)`), the endpoints share the same
color and lie at distance strictly less than `1 - ε`. -/
theorem eq_color_and_dist_lt_of_colorStepGraph_walk {E α : Type*} [MetricSpace E] {X : Set E}
    {c : E → α} {ε η' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (h2η : 2 * η' ≤ ε)
    {V : Finset E} (hVX : (V : Set E) ⊆ X)
    (hc : ∀ x ∈ X, ∀ y ∈ X, (SimpleGraph.intervalDistGraph E (1 - ε) (1 + ε)).Adj x y →
      c x ≠ c y)
    {u v : V} (p : (colorStepGraph c η' V).Walk u v) :
    c u.1 = c v.1 ∧ dist u.1 v.1 < 1 - ε := by
  induction p with
  | nil => exact ⟨rfl, by simpa using sub_pos.mpr hε1⟩
  | @cons a b w hab q ih =>
    have hab' := colorStepGraph_adj.mp hab
    have hcol : c a.1 = c w.1 := hab'.2.1.trans ih.1
    refine ⟨hcol, ?_⟩
    have htri : dist a.1 w.1 < 1 := by
      have := dist_triangle a.1 b.1 w.1
      linarith [hab'.2.2, ih.2]
    by_contra! hge
    have hdist_pos : 0 < dist a.1 w.1 := (sub_pos.mpr hε1).trans_le hge
    have hadj : (SimpleGraph.intervalDistGraph E (1 - ε) (1 + ε)).Adj a.1 w.1 :=
      SimpleGraph.intervalDistGraph_adj.mpr
        ⟨dist_pos.mp hdist_pos, hge, htri.le.trans (by linarith)⟩
    exact hc a.1 (hVX a.2) w.1 (hVX w.2) hadj hcol

/-- Any two vertices in the same connected component of `colorStepGraph c η' V` share the same
color and lie at distance strictly less than `1 - ε`. -/
theorem eq_color_and_dist_lt_of_colorStepGraph_connectedComponent {E α : Type*} [MetricSpace E]
    {X : Set E} {c : E → α} {ε η' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (h2η : 2 * η' ≤ ε)
    {V : Finset E} (hVX : (V : Set E) ⊆ X)
    (hc : ∀ x ∈ X, ∀ y ∈ X, (SimpleGraph.intervalDistGraph E (1 - ε) (1 + ε)).Adj x y →
      c x ≠ c y)
    {u v : V}
    (hK : (colorStepGraph c η' V).connectedComponentMk u =
      (colorStepGraph c η' V).connectedComponentMk v) :
    c u.1 = c v.1 ∧ dist u.1 v.1 < 1 - ε := by
  obtain ⟨p⟩ := _root_.SimpleGraph.ConnectedComponent.exact hK
  exact eq_color_and_dist_lt_of_colorStepGraph_walk hε0 hε1 h2η hVX hc p

/-- Diameter bound for `colorComponentSet X c η' V K`: every pair of points in `F_K` has distance
strictly less than `1 - ε + 2 * η'`, so `Metric.diam (colorComponentSet X c η' V K)` is at most
`1 - ε + 2 * η'`. -/
theorem diam_colorComponentSet_le {E α : Type*} [MetricSpace E] {X : Set E} {c : E → α}
    {ε η' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hη' : 0 ≤ η') (h2η : 2 * η' ≤ ε)
    {V : Finset E} (hVX : (V : Set E) ⊆ X)
    (hc : ∀ x ∈ X, ∀ y ∈ X, (SimpleGraph.intervalDistGraph E (1 - ε) (1 + ε)).Adj x y →
      c x ≠ c y)
    (K : (colorStepGraph c η' V).ConnectedComponent) :
    _root_.Metric.diam (colorComponentSet X c η' V K) ≤ 1 - ε + 2 * η' := by
  refine _root_.Metric.diam_le_of_forall_dist_le (by linarith) fun x hx y hy ↦ ?_
  obtain ⟨-, u, huK, hxu⟩ := mem_colorComponentSet_iff.mp hx
  obtain ⟨-, v, hvK, hyv⟩ := mem_colorComponentSet_iff.mp hy
  have huv := eq_color_and_dist_lt_of_colorStepGraph_connectedComponent hε0 hε1 h2η hVX hc
    (huK.trans hvK.symm)
  have h1 := dist_triangle x u.1 y
  have h2 := dist_triangle u.1 v.1 y
  rw [dist_comm y v.1] at hyv
  linarith [huv.2]

/-- If `x ∈ X` is not `(m + 1)`-polychromatic on `X` at radius `η > η'`, then `x` belongs to at
most `m` component sets `colorComponentSet X c η' V K`. -/
theorem ncard_colorComponentSet_le_of_not_isPolychromaticOn {E α : Type*} [MetricSpace E]
    {X : Set E} {c : E → α} {η η' : ℝ} (hη'η : η' < η) {V : Finset E} (hVX : (V : Set E) ⊆ X)
    {m : ℕ} {x : E} (hx : ¬ IsPolychromaticOn X c η (m + 1) x) :
    {K : (colorStepGraph c η' V).ConnectedComponent |
      x ∈ colorComponentSet X c η' V K}.ncard ≤ m := by
  classical
  let G := colorStepGraph c η' V
  let S : Finset G.ConnectedComponent :=
    Finset.univ.filter fun K ↦ x ∈ colorComponentSet X c η' V K
  have hS_eq : {K : G.ConnectedComponent | x ∈ colorComponentSet X c η' V K} = (S : Set _) := by
    ext K
    simp [S]
  rw [hS_eq, Set.ncard_coe_finset]
  by_contra! hgt
  have hmem : ∀ K : S, ∃ v : V, G.connectedComponentMk v = K.1 ∧ dist x v.1 ≤ η' := fun K ↦
    (mem_colorComponentSet_iff.mp (Finset.mem_filter.mp K.2).2).2
  choose w hwK hwx using hmem
  have hw_inj : Function.Injective (fun K : S ↦ (w K).1) := by
    intro K₁ K₂ heq
    have hv : w K₁ = w K₂ := Subtype.ext heq
    exact Subtype.ext ((hwK K₁).symm.trans (congrArg G.connectedComponentMk hv |>.trans (hwK K₂)))
  have hc_inj : Function.Injective (fun K : S ↦ c (w K).1) := by
    intro K₁ K₂ hcol
    by_contra hne
    have hv_ne : w K₁ ≠ w K₂ := fun heq ↦ hne (Subtype.ext
      ((hwK K₁).symm.trans (congrArg G.connectedComponentMk heq |>.trans (hwK K₂))))
    have hdist : dist (w K₁).1 (w K₂).1 ≤ 2 * η' := by
      have htri := dist_triangle (w K₁).1 x (w K₂).1
      rw [dist_comm (w K₁).1 x] at htri
      linarith [hwx K₁, hwx K₂]
    have hadj : G.Adj (w K₁) (w K₂) := colorStepGraph_adj.mpr ⟨hv_ne, hcol, hdist⟩
    have hK_eq : K₁.1 = K₂.1 :=
      (hwK K₁).symm.trans
        (_root_.SimpleGraph.ConnectedComponent.sound hadj.reachable |>.trans (hwK K₂))
    exact hne (Subtype.ext hK_eq)
  obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  let T : Finset E := A.attach.image fun K ↦ (w ⟨K.1, hAS K.2⟩).1
  have hT_card : T.card = m + 1 := by
    have hinj : Function.Injective fun K : A ↦ (w ⟨K.1, hAS K.2⟩).1 := fun a b h ↦
      Subtype.ext (congrArg (Subtype.val : S → G.ConnectedComponent) (hw_inj h))
    dsimp only [T]
    rw [Finset.card_image_of_injective A.attach hinj, Finset.card_attach, hAcard]
  have hT_sub : (T : Set E) ⊆ ball x η ∩ X := by
    intro y hy
    obtain ⟨K, -, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨mem_ball.mpr (by rw [dist_comm]; exact (hwx ⟨K.1, hAS K.2⟩).trans_lt hη'η),
      hVX (w ⟨K.1, hAS K.2⟩).2⟩
  have hT_inj : Set.InjOn c (T : Set E) := by
    intro y₁ hy₁ y₂ hy₂ hcol
    obtain ⟨K₁, -, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨K₂, -, rfl⟩ := Finset.mem_image.mp hy₂
    have heq := hc_inj hcol
    rw [Subtype.ext_iff] at heq
    rw [congrArg (fun K : S ↦ (w K).1) (Subtype.ext heq)]
  exact hx (isPolychromaticOn_iff.mpr ⟨T, hT_card, hT_sub, hT_inj⟩)

/-- **Compact thickened component-cover lemma**: if a compact set `X : Set E` carries a proper
coloring `c : E → α` of `intervalDistGraph E (1 - ε) (1 + ε)` (`0 < ε < 1`) with no
`(m + 1)`-polychromatic point on `X` at radius `η > 0`, then there exist `N : ℕ` (with `N = 0`
when `X = ∅`), a cover `F : Fin N → Set E` of `X` by nonempty closed subsets `F i ⊆ X` with
representatives `p i ∈ F i`, and a uniform thickening radius `δ₀ ∈ (0, ε / 6)` such that any two
points in the `δ₀`-neighborhood `{x | infDist x (F i) < δ₀}` lie at distance `< 1` and every
`x ∈ X` lies in the `δ₀`-neighborhood of at most `m` sets `F i`. -/
theorem exists_closed_cover_thickening_of_not_isPolychromaticOn {E α : Type*} [MetricSpace E]
    {X : Set E} (hX_comp : IsCompact X) {c : E → α} {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : 0 < η)
    (hc : ∀ x ∈ X, ∀ y ∈ X, (SimpleGraph.intervalDistGraph E (1 - ε) (1 + ε)).Adj x y →
      c x ≠ c y)
    {m : ℕ} (hno : ∀ x ∈ X, ¬ IsPolychromaticOn X c η (m + 1) x) :
    ∃ (N : ℕ) (F : Fin N → Set E) (p : Fin N → E) (δ₀ : ℝ),
      0 < δ₀ ∧ δ₀ < ε / 6 ∧
      (∀ i, IsClosed (F i) ∧ F i ⊆ X ∧ p i ∈ F i) ∧
      X ⊆ (⋃ i, F i) ∧
      (∀ i, ∀ x y : E, infDist x (F i) < δ₀ → infDist y (F i) < δ₀ → dist x y < 1) ∧
      (∀ x ∈ X, {i : Fin N | infDist x (F i) < δ₀}.ncard ≤ m) := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · exact ⟨0, Fin.elim0, Fin.elim0, ε / 7, by positivity, by linarith,
      fun i ↦ i.elim0, empty_subset _, fun i ↦ i.elim0, fun _ h ↦ h.elim⟩
  let η' : ℝ := min (η / 2) (ε / 3)
  have hη'_pos : 0 < η' := lt_min (half_pos hη) (by positivity)
  have hη'η : η' < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have h2η' : 2 * η' ≤ 2 * (ε / 3) := by
    have : η' ≤ ε / 3 := min_le_right _ _
    linarith
  have h2η'_lt : 2 * η' < ε := by linarith
  obtain ⟨V_set, hVX_sub, hV_fin, hV_cov⟩ := hX_comp.elim_finite_subcover_image
    (fun x _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, mem_ball_self hη'_pos⟩)
  let V : Finset E := hV_fin.toFinset
  have hVX : (V : Set E) ⊆ X := by simpa [V, hV_fin.coe_toFinset] using hVX_sub
  have hV_closed_cov : X ⊆ ⋃ v ∈ V, closedBall v η' := by
    intro x hx
    obtain ⟨v, hv_set, hxv⟩ := mem_iUnion₂.mp (hV_cov hx)
    exact mem_iUnion₂.mpr ⟨v, hV_fin.mem_toFinset.mpr hv_set, ball_subset_closedBall hxv⟩
  let G := colorStepGraph c η' V
  have : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let e : G.ConnectedComponent ≃ Fin (Fintype.card G.ConnectedComponent) := Fintype.equivFin _
  let N : ℕ := Fintype.card G.ConnectedComponent
  let F : Fin N → Set E := fun i ↦ colorComponentSet X c η' V (e.symm i)
  have hF_closed : ∀ i, IsClosed (F i) := fun i ↦
    isClosed_colorComponentSet hX_comp.isClosed (e.symm i)
  have hF_sub : ∀ i, F i ⊆ X := fun i ↦ colorComponentSet_subset (e.symm i)
  choose p hp using fun i ↦ colorComponentSet_nonempty hη'_pos.le hVX (e.symm i)
  have hF_ne : ∀ i, (F i).Nonempty := fun i ↦ ⟨p i, hp i⟩
  have hF_cov : X ⊆ ⋃ i, F i := by
    intro x hx
    have hx' : x ∈ ⋃ K, colorComponentSet X c η' V K :=
      (iUnion_colorComponentSet hV_closed_cov).symm ▸ hx
    obtain ⟨K, hK⟩ := mem_iUnion.mp hx'
    exact mem_iUnion.mpr ⟨e K, by simpa [F] using hK⟩
  have hF_diam : ∀ i, ∀ x ∈ F i, ∀ y ∈ F i, dist x y ≤ 1 - ε + 2 * η' := fun i x hx y hy ↦
    (dist_le_diam_of_mem (hX_comp.isBounded.subset (hF_sub i)) hx hy).trans
      (diam_colorComponentSet_le hε0 hε1 hη'_pos.le h2η'_lt.le hVX hc (e.symm i))
  have h_mult_F : ∀ x ∈ X, {i : Fin N | x ∈ F i}.ncard ≤ m := by
    intro x hx
    have hcard := ncard_colorComponentSet_le_of_not_isPolychromaticOn hη'η hVX (hno x hx)
    rw [← Set.ncard_image_of_injective _ e.symm.injective]
    have himg : e.symm '' {i : Fin N | x ∈ F i} =
        {K : G.ConnectedComponent | x ∈ colorComponentSet X c η' V K} := by
      ext K
      refine ⟨?_, fun hK ↦ ⟨e K, ?_, e.symm_apply_apply K⟩⟩
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · change x ∈ colorComponentSet X c η' V (e.symm (e K))
        rwa [e.symm_apply_apply]
    rwa [himg]
  have hlocal : ∀ x : E, ∃ r > 0, x ∈ X →
      ∀ y ∈ ball x r, ∀ i : Fin N, infDist y (F i) < r → x ∈ F i := by
    intro x
    let Cx : Finset (Fin N) := Finset.univ.filter fun i ↦ x ∉ F i
    by_cases hCx : Cx.Nonempty
    · let r := (Cx.inf' hCx fun i ↦ infDist x (F i)) / 2
      have hr_pos : 0 < r := by
        apply half_pos
        rw [Finset.lt_inf'_iff]
        intro i hi
        exact ((hF_closed i).notMem_iff_infDist_pos (hF_ne i)).mp (Finset.mem_filter.mp hi).2
      refine ⟨r, hr_pos, fun _ y hy i hyi ↦ ?_⟩
      by_contra hxi
      have hiCx : i ∈ Cx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
      have h2r : 2 * r ≤ infDist x (F i) := by
        dsimp [r]
        linarith [Finset.inf'_le (fun j ↦ infDist x (F j)) hiCx]
      have htri : infDist x (F i) ≤ infDist y (F i) + dist x y := infDist_le_infDist_add_dist
      rw [mem_ball, dist_comm] at hy
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hCx
      refine ⟨1, zero_lt_one, fun _ _ _ i _ ↦ ?_⟩
      by_contra hxi
      have hiCx : i ∈ Cx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
      rw [hCx] at hiCx
      exact Finset.notMem_empty i hiCx
  choose rad hrad_pos hrad_prop using hlocal
  have hcov_ball : X ⊆ ⋃ x ∈ X, ball x (rad x) := fun x hx ↦
    mem_iUnion₂.mpr ⟨x, hx, mem_ball_self (hrad_pos x)⟩
  obtain ⟨J_set, hJX_sub, hJ_fin, hJ_cov⟩ := hX_comp.elim_finite_subcover_image
    (fun x _ ↦ isOpen_ball) hcov_ball
  let J : Finset E := hJ_fin.toFinset
  have hJX : ∀ z ∈ J, z ∈ X := fun z hz ↦ hJX_sub (hJ_fin.mem_toFinset.mp hz)
  have hJ_ne : J.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hX_ne
    obtain ⟨z, hzJ, -⟩ := mem_iUnion₂.mp (hJ_cov hx₀)
    exact ⟨z, hJ_fin.mem_toFinset.mpr hzJ⟩
  let δ₀ : ℝ := min (ε / 7) (J.inf' hJ_ne rad)
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min (by positivity) ?_
    rw [Finset.lt_inf'_iff]
    intro z _
    exact hrad_pos z
  have hδ₀_lt : δ₀ < ε / 6 := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨N, F, p, δ₀, hδ₀_pos, hδ₀_lt, fun i ↦ ⟨hF_closed i, hF_sub i, hp i⟩, hF_cov,
    fun i x y hx hy ↦ ?_, fun y hyX ↦ ?_⟩
  · obtain ⟨x', hx', hxx'⟩ := (infDist_lt_iff (hF_ne i)).mp hx
    obtain ⟨y', hy', hyy'⟩ := (infDist_lt_iff (hF_ne i)).mp hy
    have hxy' := hF_diam i x' hx' y' hy'
    have h1 := dist_triangle x x' y
    have h2 := dist_triangle x' y' y
    rw [dist_comm y y'] at hyy'
    linarith
  · obtain ⟨z, hzJ_set, hyz⟩ := mem_iUnion₂.mp (hJ_cov hyX)
    have hzJ : z ∈ J := hJ_fin.mem_toFinset.mpr hzJ_set
    have hzX : z ∈ X := hJX z hzJ
    have hδ_le : δ₀ ≤ rad z := (min_le_right _ _).trans (Finset.inf'_le rad hzJ)
    have hsub : {i : Fin N | infDist y (F i) < δ₀} ⊆ {i : Fin N | z ∈ F i} := fun i hi ↦
      hrad_prop z hzX y hyz i (hi.trans_le hδ_le)
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (h_mult_F z hzX)

end ColorComponentGraph

end Metric

/-! ### 3. Cube polychromatic theorem -/

namespace EuclideanSpace

/-- **Cube polychromatic theorem**: for every `n : ℕ`, `0 < ε < 1`, `η > 0`, and every proper
coloring `c` of `PaperLib.SimpleGraph.intervalDistGraph (EuclideanSpace ℝ (Fin n)) (1 - ε)
(1 + ε)`, there exists an `(n + 1)`-polychromatic point `x : EuclideanSpace ℝ (Fin n)` at radius
`η`. -/
theorem exists_isPolychromatic_of_proper_cube {n : ℕ} {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : 0 < η) {α : Type*} {c : EuclideanSpace ℝ (Fin n) → α}
    (hc : ∀ {u v},
      (SimpleGraph.intervalDistGraph (EuclideanSpace ℝ (Fin n)) (1 - ε) (1 + ε)).Adj u v →
      c u ≠ c v) :
    ∃ x : EuclideanSpace ℝ (Fin n), Metric.IsPolychromatic c η (n + 1) x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, Metric.isPolychromaticOn_iff.mpr ⟨{0}, Finset.card_singleton 0, ?_, by simp⟩⟩
    simp [_root_.Metric.mem_ball_self hη]
  by_contra! hno
  let E := EuclideanSpace ℝ (Fin n)
  let Q : Set E := {x : E | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}
  have hQ_eq : Q = (_root_.EuclideanSpace.equiv (Fin n) ℝ).symm ''
      (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    refine ⟨fun hx ↦ ⟨(_root_.EuclideanSpace.equiv (Fin n) ℝ) x, fun j _ ↦ hx j,
      (_root_.EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply x⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩ j
    exact hy j trivial
  have hQ_comp : IsCompact Q := by
    rw [hQ_eq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (_root_.EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  have : CompactSpace Q := isCompact_iff_compactSpace.mp hQ_comp
  refine not_hasCoveringDimLT_unitCube n
    (_root_.Metric.hasCoveringDimLT_iff_forall_pos_exists_isOpen_cover.mpr fun δ hδ ↦ ?_)
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (1 / δ)
  let R : ℕ := R₀ + 1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hR_inv : 1 / (R : ℝ) < δ := by
    have hlt : 1 / δ < (R : ℝ) := hR₀.trans (by exact_mod_cast Nat.lt_succ_self R₀)
    exact (div_lt_iff₀ hR_pos).mpr ((div_lt_iff₀ hδ).mp hlt |>.trans_eq (mul_comm _ _))
  let B : Set E := {x : E | ∀ j, x j ∈ Set.Icc (0 : ℝ) (R : ℝ)}
  have hB_eq : B = (_root_.EuclideanSpace.equiv (Fin n) ℝ).symm ''
      (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) (R : ℝ)) := by
    ext x
    refine ⟨fun hx ↦ ⟨(_root_.EuclideanSpace.equiv (Fin n) ℝ) x, fun j _ ↦ hx j,
      (_root_.EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply x⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩ j
    exact hy j trivial
  have hB_comp : IsCompact B := by
    rw [hB_eq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (_root_.EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  have hno_B : ∀ x ∈ B, ¬ Metric.IsPolychromaticOn B c η (n + 1) x := fun x _ hx ↦
    hno x (hx.mono_set (Set.subset_univ _))
  obtain ⟨N, F, -, δ₀, hδ₀_pos, -, -, hF_cov, hF_dist, hF_mult⟩ :=
    Metric.exists_closed_cover_thickening_of_not_isPolychromaticOn hB_comp hε0 hε1 hη
      (fun u _ v _ hadj ↦ hc hadj) hno_B
  let scale : Q → E := fun x ↦ (R : ℝ) • x.1
  have hscale_cont : Continuous scale :=
    (continuous_const : Continuous fun _ : Q ↦ (R : ℝ)).smul continuous_subtype_val
  have hscale_mem : ∀ x : Q, scale x ∈ B := fun x j ↦ by
    have hxj := x.2 j
    refine ⟨mul_nonneg hR_pos.le hxj.1, ?_⟩
    change (R : ℝ) * x.1 j ≤ (R : ℝ)
    exact mul_le_of_le_one_right hR_pos.le hxj.2
  let V : Fin N → Set Q := fun i ↦ {x : Q | _root_.Metric.infDist (scale x) (F i) < δ₀}
  refine ⟨N, V, fun i ↦ isOpen_lt ((_root_.Metric.continuous_infDist_pt (F i)).comp hscale_cont)
      continuous_const, eq_univ_of_forall fun x ↦ ?_, fun x ↦ ?_, fun i x hx y hy ↦ ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (hF_cov (hscale_mem x))
    refine mem_iUnion.mpr ⟨i, ?_⟩
    change _root_.Metric.infDist (scale x) (F i) < δ₀
    rwa [_root_.Metric.infDist_zero_of_mem hi]
  · exact hF_mult (scale x) (hscale_mem x)
  · have hdist_scale : dist (scale x) (scale y) < 1 := hF_dist i (scale x) (scale y) hx hy
    have hdist_eq : dist (scale x) (scale y) = (R : ℝ) * dist x y := by
      change dist ((R : ℝ) • x.1) ((R : ℝ) • y.1) = (R : ℝ) * dist x.1 y.1
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hR_pos]
    rw [hdist_eq] at hdist_scale
    have hlt : dist x y < 1 / (R : ℝ) := (lt_div_iff₀' hR_pos).mpr hdist_scale
    exact hlt.trans hR_inv

/-! ### 4. Sphere polychromatic theorem -/

private lemma sphere_inner_pos_of_dist_lt_one {m : ℕ} {r : ℝ} (hr : 1 / Real.sqrt 2 < r)
    {x p : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) r)
    (hp : p ∈ _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) r) (hdist : dist x p < 1) :
    0 < inner ℝ p x := by
  have hr_pos : 0 < r := lt_trans (by positivity) hr
  have hsqrt_pos : 0 < 1 / Real.sqrt 2 := by positivity
  have hsq : (1 / Real.sqrt 2) ^ 2 < r ^ 2 := sq_lt_sq' (by linarith) hr
  have h12 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hr2 : 1 < 2 * r ^ 2 := by linarith
  have hnorm_sq_lt : ‖x - p‖ ^ 2 < 1 := by
    rw [← dist_eq_norm]
    exact (sq_lt_one_iff₀ dist_nonneg).mpr hdist
  have hsub := norm_sub_sq_real x p
  rw [mem_sphere_zero_iff_norm.mp hx, mem_sphere_zero_iff_norm.mp hp, real_inner_comm] at hsub
  linarith

/-- **Sphere polychromatic theorem**: for every `m : ℕ`, `r > 1 / Real.sqrt 2`, `0 < ε < 1`,
`η > 0`, and every coloring `c : EuclideanSpace ℝ (Fin (m + 1)) → α` proper on
`S := Metric.sphere 0 r` for `intervalDistGraph _ (1 - ε) (1 + ε)`, there exists `x ∈ S` that is
`(m + 1)`-polychromatic on `S` at radius `η`. -/
theorem exists_isPolychromaticOn_sphere_of_proper {m : ℕ} {r ε η : ℝ}
    (hr : 1 / Real.sqrt 2 < r) (hε0 : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    {α : Type*} {c : EuclideanSpace ℝ (Fin (m + 1)) → α}
    (hc : ∀ x ∈ _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ∀ y ∈ _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      (SimpleGraph.intervalDistGraph (EuclideanSpace ℝ (Fin (m + 1))) (1 - ε) (1 + ε)).Adj x y →
      c x ≠ c y) :
    ∃ x ∈ _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      Metric.IsPolychromaticOn
        (_root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) r) c η (m + 1) x := by
  classical
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let S : Set E := _root_.Metric.sphere (0 : E) r
  have hr_pos : 0 < r := lt_trans (by positivity) hr
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · let x₀ : E := _root_.EuclideanSpace.single 0 r
    have hx₀ : x₀ ∈ S := by
      rw [mem_sphere_zero_iff_norm]
      dsimp only [x₀, _root_.EuclideanSpace.single]
      rw [PiLp.norm_single, Real.norm_of_nonneg hr_pos.le]
    refine ⟨x₀, hx₀,
      Metric.isPolychromaticOn_iff.mpr ⟨{x₀}, Finset.card_singleton x₀, ?_, by simp⟩⟩
    rw [Finset.coe_singleton, Set.singleton_subset_iff]
    exact ⟨_root_.Metric.mem_ball_self hη, hx₀⟩
  by_contra! hno
  have hS_comp : IsCompact S := isCompact_sphere (0 : E) r
  obtain ⟨N, F, p, δ₀, hδ₀_pos, -, hF_props, hF_cov, hF_dist, hF_mult⟩ :=
    Metric.exists_closed_cover_thickening_of_not_isPolychromaticOn hS_comp hε0 hε1 hη hc hno
  let w : Fin N → E → ℝ := fun i x ↦ max 0 (δ₀ - _root_.Metric.infDist x (F i))
  have hw_cont : ∀ i, Continuous (w i) := fun i ↦
    continuous_const.max (continuous_const.sub (_root_.Metric.continuous_infDist_pt (F i)))
  have hw_nonneg : ∀ i x, 0 ≤ w i x := fun i x ↦ le_max_left 0 _
  have hw_sum_pos : ∀ x ∈ S, 0 < ∑ i : Fin N, w i x := fun x hx ↦ by
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hF_cov hx)
    refine Finset.sum_pos' (fun i _ ↦ hw_nonneg i x) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have hinf0 : _root_.Metric.infDist x (F i₀) = 0 := _root_.Metric.infDist_zero_of_mem hi₀
    simpa [w, hinf0] using hδ₀_pos
  have hp_inner_pos : ∀ {x : E}, x ∈ S → ∀ {i : Fin N}, 0 < w i x → 0 < inner ℝ (p i) x := by
    intro x hx i hwi
    have hinf_lt : _root_.Metric.infDist x (F i) < δ₀ := by
      have hpos : 0 < δ₀ - _root_.Metric.infDist x (F i) := by
        by_contra! hle
        dsimp only [w] at hwi
        rw [max_eq_left hle] at hwi
        exact lt_irrefl 0 hwi
      linarith
    have hp_inf : _root_.Metric.infDist (p i) (F i) < δ₀ :=
      (_root_.Metric.infDist_zero_of_mem (hF_props i).2.2).symm ▸ hδ₀_pos
    exact sphere_inner_pos_of_dist_lt_one hr hx ((hF_props i).2.1 (hF_props i).2.2)
      (hF_dist i x (p i) hinf_lt hp_inf)
  let φ : E → E := fun x ↦ (∑ i : Fin N, w i x)⁻¹ • ∑ i : Fin N, w i x • p i
  have hφ_inner_pos : ∀ x ∈ S, 0 < inner ℝ (φ x) x := fun x hx ↦ by
    dsimp only [φ]
    rw [real_inner_smul_left, sum_inner]
    refine mul_pos (inv_pos.mpr (hw_sum_pos x hx)) ?_
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hF_cov hx)
    have hi₀_pos : 0 < w i₀ x := by
      have hinf0 : _root_.Metric.infDist x (F i₀) = 0 := _root_.Metric.infDist_zero_of_mem hi₀
      simpa [w, hinf0] using hδ₀_pos
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rw [real_inner_smul_left]
      rcases eq_or_lt_of_le (hw_nonneg i x) with h0 | hpos
      · rw [← h0, zero_mul]
      · exact mul_nonneg hpos.le (hp_inner_pos hx hpos).le
    · rw [real_inner_smul_left]
      exact mul_pos hi₀_pos (hp_inner_pos hx hi₀_pos)
  let g : _root_.Metric.sphere (0 : E) 1 → E := fun u ↦ φ (r • (u : E))
  have hg_mem : ∀ u : _root_.Metric.sphere (0 : E) 1, r • (u : E) ∈ S := fun u ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos,
      mem_sphere_zero_iff_norm.mp u.2, mul_one]
  have hg_cont : Continuous g := by
    have hscale : Continuous (fun u : _root_.Metric.sphere (0 : E) 1 ↦ r • (u : E)) :=
      (continuous_const : Continuous fun _ : _root_.Metric.sphere (0 : E) 1 ↦ r).smul
        continuous_subtype_val
    have hinv : Continuous
        (fun u : _root_.Metric.sphere (0 : E) 1 ↦ (∑ i : Fin N, w i (r • u.1))⁻¹) :=
      Continuous.inv₀ (continuous_finsetSum _ fun i _ ↦ (hw_cont i).comp hscale)
        fun u ↦ (hw_sum_pos _ (hg_mem u)).ne'
    exact hinv.smul
      (continuous_finsetSum _ fun i _ ↦ ((hw_cont i).comp hscale).smul continuous_const)
  have hg_inner_pos :
      ∀ u : _root_.Metric.sphere (0 : E) 1, 0 < inner ℝ (g u) (u : E) := fun u ↦ by
    have hpos := hφ_inner_pos _ (hg_mem u)
    change 0 < inner ℝ (g u) (r • (u : E)) at hpos
    rw [real_inner_smul_right] at hpos
    exact (mul_pos_iff_of_pos_left hr_pos).mp hpos
  have hg_ne : ∀ u : _root_.Metric.sphere (0 : E) 1, g u ≠ 0 := fun u hu ↦ by
    have hpos := hg_inner_pos u
    rw [hu, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  have hf_mem :
      ∀ u : _root_.Metric.sphere (0 : E) 1, ‖g u‖⁻¹ • g u ∈ _root_.Metric.sphere (0 : E) 1 :=
    fun u ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hg_ne u))),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hg_ne u))]
  let f : C(_root_.Metric.sphere (0 : E) 1, _root_.Metric.sphere (0 : E) 1) :=
    ⟨fun u ↦ ⟨‖g u‖⁻¹ • g u, hf_mem u⟩,
      ((hg_cont.norm.inv₀ fun u ↦ norm_ne_zero_iff.mpr (hg_ne u)).smul hg_cont).subtype_mk hf_mem⟩
  have hf_ne_neg : ∀ u : _root_.Metric.sphere (0 : E) 1, f u ≠ -u := fun u hneg ↦ by
    have hval : ‖g u‖⁻¹ • g u = -(u : E) := congrArg Subtype.val hneg
    have h1 := congrArg (fun v : E ↦ inner ℝ v (u : E)) hval
    rw [real_inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp u.2, one_pow] at h1
    have hpos : 0 < ‖g u‖⁻¹ * inner ℝ (g u) (u : E) :=
      mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hg_ne u))) (hg_inner_pos u)
    linarith
  have hdeg1 : f.sphereDegree = 1 := ContinuousMap.sphereDegree_eq_one_of_forall_ne_neg hf_ne_neg
  let Ssub : Finset (Submodule ℝ E) :=
    ((Finset.univ : Finset (Fin N)).powerset.filter fun T : Finset (Fin N) ↦ T.card ≤ m).image
      fun T : Finset (Fin N) ↦ Submodule.span ℝ ((T.image p : Finset E) : Set E)
  have hSsub_proper : ∀ W ∈ Ssub, W ≠ ⊤ := by
    intro W hW
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hW
    have hTm : T.card ≤ m := (Finset.mem_filter.mp hT).2
    have hfin_le : Module.finrank ℝ (Submodule.span ℝ ((T.image p : Finset E) : Set E)) ≤ m :=
      (finrank_span_finset_le_card (T.image p)).trans (Finset.card_image_le.trans hTm)
    intro htop
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfin_le
    omega
  obtain ⟨q, hq_sph, hq_avoid⟩ := exists_mem_sphere_notMem_submodules Ssub hSsub_proper
  have hq_not_range : ⟨q, hq_sph⟩ ∉ Set.range f := by
    rintro ⟨u, hu⟩
    have hq_eq : q = ‖g u‖⁻¹ • g u := (congrArg Subtype.val hu).symm
    let Tu : Finset (Fin N) :=
      Finset.univ.filter fun i ↦ _root_.Metric.infDist (r • (u : E)) (F i) < δ₀
    have hTu_card : Tu.card ≤ m := by
      have hmult := hF_mult (r • (u : E)) (hg_mem u)
      have hset :
          {i : Fin N | _root_.Metric.infDist (r • (u : E)) (F i) < δ₀} = (Tu : Set (Fin N)) := by
        ext i; simp [Tu]
      rwa [hset, Set.ncard_coe_finset] at hmult
    let Wu : Submodule ℝ E := Submodule.span ℝ ((Tu.image p : Finset E) : Set E)
    have hWu_mem : Wu ∈ Ssub := Finset.mem_image.mpr
      ⟨Tu, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hTu_card⟩, rfl⟩
    have hgu_mem : g u ∈ Wu := by
      dsimp only [g, φ]
      refine Wu.smul_mem _ (Wu.sum_mem fun i _ ↦ ?_)
      by_cases hi : i ∈ Tu
      · exact Wu.smul_mem _
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem p hi)))
      · have hge : δ₀ ≤ _root_.Metric.infDist (r • (u : E)) (F i) := by
          simpa [Tu] using hi
        have hw0 : w i (r • (u : E)) = 0 := max_eq_left (sub_nonpos.mpr hge)
        rw [hw0, zero_smul]
        exact Wu.zero_mem
    have hq_mem : q ∈ Wu := hq_eq ▸ Wu.smul_mem _ hgu_mem
    exact hq_avoid Wu hWu_mem hq_mem
  have hdeg0 : f.sphereDegree = 0 := ContinuousMap.sphereDegree_eq_zero_of_notMem_range hq_not_range
  omega

/-! ### 5. Regular unit simplex geometry and main theorems -/

/-- Explicit regular unit `n`-simplex
`regularUnitSimplex n : Fin (n + 1) → EuclideanSpace ℝ (Fin n)` with pairwise distances `1`
(taking `0` when `n = 0`). -/
noncomputable def regularUnitSimplex (n : ℕ) (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  if 1 ≤ n then (Real.sqrt 2)⁻¹ • regularSimplexVertex n i else 0

/-- Definitional expansion of `PaperLib.EuclideanSpace.regularUnitSimplex`. -/
theorem regularUnitSimplex_def (n : ℕ) :
    regularUnitSimplex n =
      fun i ↦ if 1 ≤ n then (Real.sqrt 2)⁻¹ • regularSimplexVertex n i else 0 := by
  rfl

/-- Evaluation of `PaperLib.EuclideanSpace.regularUnitSimplex` at dimension `0`. -/
@[simp, grind =]
theorem regularUnitSimplex_zero (i : Fin 1) : regularUnitSimplex 0 i = 0 := by
  simp [regularUnitSimplex]

/-- Evaluation of `PaperLib.EuclideanSpace.regularUnitSimplex` in positive dimension `n + 1`. -/
@[simp, grind =]
theorem regularUnitSimplex_succ (n : ℕ) (i : Fin (n + 2)) :
    regularUnitSimplex (n + 1) i = (Real.sqrt 2)⁻¹ • regularSimplexVertex (n + 1) i := by
  simp [regularUnitSimplex]

/-- Evaluation of `PaperLib.EuclideanSpace.regularUnitSimplex` for any `1 ≤ n`. -/
theorem regularUnitSimplex_of_pos {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    regularUnitSimplex n i = (Real.sqrt 2)⁻¹ • regularSimplexVertex n i := by
  simp [regularUnitSimplex, hn]

/-- Distinct vertices of `PaperLib.EuclideanSpace.regularUnitSimplex n` lie at distance `1`. -/
theorem dist_regularUnitSimplex {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    dist (regularUnitSimplex n i) (regularUnitSimplex n j) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (Fin.ext (by omega)) hij
  · rw [regularUnitSimplex_of_pos hn, regularUnitSimplex_of_pos hn, dist_smul₀,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
      dist_regularSimplexVertex_eq_sqrt_two hn hij,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- For `k` vertices `v : Fin k → EuclideanSpace ℝ (Fin n)` with pairwise distance `1`, the
squared distance from any `v i` to the barycenter `(k : ℝ)⁻¹ • ∑ j, v j` equals
`((k : ℝ) - 1) / (2 * k)`. -/
theorem barycenter_dist_sq_of_regularUnitSimplex {n k : ℕ}
    (v : Fin k → EuclideanSpace ℝ (Fin n)) (hv : ∀ i j, i ≠ j → dist (v i) (v j) = 1)
    (i : Fin k) :
    ‖v i - ((k : ℝ)⁻¹ • ∑ j : Fin k, v j)‖ ^ 2 = ((k : ℝ) - 1) / (2 * k) := by
  let E := EuclideanSpace ℝ (Fin n)
  let c : E := (k : ℝ)⁻¹ • ∑ j : Fin k, v j
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr i.pos
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hsum_zero : ∑ l : Fin k, (v l - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp only [c]
    rw [smul_smul, mul_inv_cancel₀ hk_ne, one_smul, sub_self]
  let S : ℝ := ∑ l : Fin k, ‖v l - c‖ ^ 2
  have hrow : ∀ a : Fin k, (k : ℝ) * ‖v a - c‖ ^ 2 + S = (k : ℝ) - 1 := by
    intro a
    have hlhs : ∑ l : Fin k, ‖v a - v l‖ ^ 2 = (k : ℝ) - 1 := by
      have hterm : ∀ l : Fin k, ‖v a - v l‖ ^ 2 = if l = a then (0 : ℝ) else 1 := fun l ↦ by
        by_cases hla : l = a
        · subst hla; simp
        · simp only [hla, ↓reduceIte]
          rw [← dist_eq_norm, hv a l (Ne.symm hla), one_pow]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [↓reduceIte, zero_add]
      have hsub : ∀ l ∈ Finset.univ.erase a, (if l = a then (0 : ℝ) else 1) = 1 := fun l hl ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hl)
      rw [Finset.sum_congr rfl hsub, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub i.pos, Nat.cast_one]
    have hrhs : ∑ l : Fin k, ‖v a - v l‖ ^ 2 = (k : ℝ) * ‖v a - c‖ ^ 2 + S := by
      have hdiff : ∀ l : Fin k,
          ‖v a - v l‖ ^ 2 = ‖v a - c‖ ^ 2 - 2 * inner ℝ (v a - c) (v l - c) + ‖v l - c‖ ^ 2 :=
        fun l ↦ by
          rw [show v a - v l = (v a - c) - (v l - c) by abel, norm_sub_sq_real]
      simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum,
        hsum_zero, inner_zero_right, mul_zero, sub_zero]
      rfl
    exact hrhs.symm.trans hlhs
  have hS_eq : S = ((k : ℝ) - 1) / 2 := by
    have hsum_rows : ∑ a : Fin k, ((k : ℝ) * ‖v a - c‖ ^ 2 + S) =
        ∑ _a : Fin k, ((k : ℝ) - 1) :=
      Finset.sum_congr rfl fun a _ ↦ hrow a
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hsum_rows
    have h2S : (k : ℝ) * (2 * S) = (k : ℝ) * ((k : ℝ) - 1) := by
      change (k : ℝ) * S + (k : ℝ) * S = (k : ℝ) * ((k : ℝ) - 1) at hsum_rows
      linarith
    have h2S' : 2 * S = (k : ℝ) - 1 := mul_left_cancel₀ hk_ne h2S
    linarith
  have hi := hrow i
  rw [hS_eq] at hi
  have hmul' : ‖v i - c‖ ^ 2 * (2 * (k : ℝ)) = (k : ℝ) - 1 := by linarith
  exact (eq_div_iff (by positivity : 2 * (k : ℝ) ≠ 0)).mpr hmul'

/-- Given `1 ≤ k ≤ n` and `k` vertices `v : Fin k → EuclideanSpace ℝ (Fin n)` at pairwise distance
`1`, there is an isometry `ψ : EuclideanSpace ℝ (Fin (n - k + 1)) → EuclideanSpace ℝ (Fin n)`
sending every point of the sphere of radius `Real.sqrt (((k : ℝ) + 1) / (2 * k))` around `0` to
points at distance `1` from every `v i`. -/
theorem exists_isometry_sphere_regularUnitSimplex {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) (hv : ∀ i j, i ≠ j → dist (v i) (v j) = 1) :
    ∃ ψ : EuclideanSpace ℝ (Fin (n - k + 1)) → EuclideanSpace ℝ (Fin n),
      Isometry ψ ∧
        ∀ u ∈ _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - k + 1)))
          (Real.sqrt (((k : ℝ) + 1) / (2 * k))),
          ∀ i : Fin k, dist (ψ u) (v i) = 1 := by
  let E := EuclideanSpace ℝ (Fin n)
  let c : E := (k : ℝ)⁻¹ • ∑ i : Fin k, v i
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hsum_zero : ∑ i : Fin k, (v i - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp only [c]
    rw [smul_smul, mul_inv_cancel₀ hk_ne, one_smul, sub_self]
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range fun i : Fin k ↦ v i - c)
  let i₀ : Fin k := ⟨0, hk⟩
  let S₀ : Finset E := (Finset.univ.erase i₀).image fun i ↦ v i - c
  have hW_le : W ≤ Submodule.span ℝ (S₀ : Set E) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = i₀
    · subst hi
      have heq : v i₀ - c = - ∑ j ∈ Finset.univ.erase i₀, (v j - c) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum_zero
        exact eq_neg_of_add_eq_zero_left hsum_zero
      change v i₀ - c ∈ _
      rw [heq]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hj)))
    · exact Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)))
  have hfin_W : Module.finrank ℝ W ≤ k - 1 := by
    refine (Submodule.finrank_mono hW_le).trans ?_
    refine (finrank_span_finset_le_card S₀).trans ?_
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hfin_orth : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = n := by
    rw [Submodule.finrank_add_finrank_orthogonal W, finrank_euclideanSpace_fin]
  have hdim_le : n - k + 1 ≤ Module.finrank ℝ Wᗮ := by omega
  let b := stdOrthonormalBasis ℝ Wᗮ
  let e : Fin (n - k + 1) → E := fun j ↦ (b ⟨j.1, lt_of_lt_of_le j.isLt hdim_le⟩ : E)
  have he_orth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    change inner ℝ (b ⟨j₁.1, lt_of_lt_of_le j₁.isLt hdim_le⟩)
      (b ⟨j₂.1, lt_of_lt_of_le j₂.isLt hdim_le⟩) = if j₁ = j₂ then 1 else 0
    have hbo := orthonormal_iff_ite.mp b.orthonormal ⟨j₁.1, lt_of_lt_of_le j₁.isLt hdim_le⟩
      ⟨j₂.1, lt_of_lt_of_le j₂.isLt hdim_le⟩
    split_ifs with h
    · subst h
      rw [hbo]
      simp
    · have hne : (⟨j₁.1, lt_of_lt_of_le j₁.isLt hdim_le⟩ : Fin (Module.finrank ℝ Wᗮ)) ≠
          ⟨j₂.1, lt_of_lt_of_le j₂.isLt hdim_le⟩ := fun h' ↦
        h (Fin.ext (congrArg (Fin.val : Fin (Module.finrank ℝ Wᗮ) → ℕ) h'))
      rw [hbo]
      simp [hne]
  let ψ : EuclideanSpace ℝ (Fin (n - k + 1)) → E :=
    fun u ↦ c + ∑ j : Fin (n - k + 1), u j • e j
  have hL_norm_sq : ∀ u : EuclideanSpace ℝ (Fin (n - k + 1)),
      ‖∑ j : Fin (n - k + 1), u j • e j‖ ^ 2 = ‖u‖ ^ 2 := fun u ↦ by
    rw [← real_inner_self_eq_norm_sq, he_orth.inner_sum u u Finset.univ,
      _root_.EuclideanSpace.norm_sq_eq]
    simp [sq]
  refine ⟨ψ, Isometry.of_dist_eq fun u₁ u₂ ↦ ?_, fun u hu i ↦ ?_⟩
  · have hsub : ψ u₁ - ψ u₂ = ∑ j : Fin (n - k + 1), (u₁ - u₂) j • e j := by
      dsimp only [ψ]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [sub_smul]
    rw [dist_eq_norm, dist_eq_norm, hsub]
    have hsq := hL_norm_sq (u₁ - u₂)
    rwa [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at hsq
  · let L : E := ∑ j : Fin (n - k + 1), u j • e j
    have hL_mem : L ∈ Wᗮ := Wᗮ.sum_mem fun j _ ↦ Wᗮ.smul_mem _ (b _).2
    have hvi_mem : v i - c ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hinner0 : inner ℝ L (v i - c) = 0 := Submodule.inner_left_of_mem_orthogonal hvi_mem hL_mem
    have hL_sq : ‖L‖ ^ 2 = ((k : ℝ) + 1) / (2 * k) := by
      rw [hL_norm_sq u, mem_sphere_zero_iff_norm.mp hu, Real.sq_sqrt (by positivity)]
    have hvi_sq : ‖v i - c‖ ^ 2 = ((k : ℝ) - 1) / (2 * k) :=
      barycenter_dist_sq_of_regularUnitSimplex v hv i
    have hdist_sq : dist (ψ u) (v i) ^ 2 = 1 := by
      have hsub : ψ u - v i = L - (v i - c) := by dsimp only [ψ, L]; abel
      rw [dist_eq_norm, hsub, norm_sub_sq_real, hinner0, hL_sq, hvi_sq]
      field_simp [hk_ne]
      ring
    exact (pow_eq_one_iff_of_nonneg dist_nonneg (by norm_num : 2 ≠ 0)).mp hdist_sq

/-- Given `1 ≤ n` and `n` vertices `v : Fin n → EuclideanSpace ℝ (Fin n)` with pairwise distance
`1`, there exists `w : EuclideanSpace ℝ (Fin n)` at distance `1` from every `v i`. -/
theorem exists_dist_eq_one_of_regularUnitSimplex {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → EuclideanSpace ℝ (Fin n)) (hv : ∀ i j, i ≠ j → dist (v i) (v j) = 1) :
    ∃ w : EuclideanSpace ℝ (Fin n), ∀ i : Fin n, dist w (v i) = 1 := by
  obtain ⟨ψ, -, hψ⟩ := exists_isometry_sphere_regularUnitSimplex hn le_rfl v hv
  let r : ℝ := Real.sqrt (((n : ℝ) + 1) / (2 * n))
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  let u : EuclideanSpace ℝ (Fin (n - n + 1)) := _root_.EuclideanSpace.single ⟨0, Nat.succ_pos _⟩ r
  have hu : u ∈ _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - n + 1))) r := by
    rw [mem_sphere_zero_iff_norm]
    dsimp only [u, _root_.EuclideanSpace.single]
    rw [PiLp.norm_single, Real.norm_of_nonneg hr_nonneg]
  exact ⟨ψ u, hψ u hu⟩

private lemma one_div_sqrt_two_lt_simplex_radius {k : ℕ} (hk : 1 ≤ k) :
    1 / Real.sqrt 2 < Real.sqrt (((k : ℝ) + 1) / (2 * k)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqrt1 : 1 / Real.sqrt 2 = Real.sqrt (1 / 2) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  rw [hsqrt1]
  refine Real.sqrt_lt_sqrt (by norm_num) ?_
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

private lemma exists_polychromatic_regularUnitSimplex_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε1 : 1 ≤ ε) {α : Type*} {c : EuclideanSpace ℝ (Fin n) → α}
    (hc : ∀ {u v},
      (SimpleGraph.intervalDistGraph (EuclideanSpace ℝ (Fin n)) (1 - ε) (1 + ε)).Adj u v →
      c u ≠ c v) :
    ∃ (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) (C : Fin (n + 1) → Finset α),
      (∀ i j, i ≠ j → dist (v i) (v j) = 1) ∧
      Pairwise (Disjoint on C) ∧
      (∀ k : Fin (n + 1), (C k).card = n + 1 - k.1) ∧
      (∀ k : Fin (n + 1), ∀ col ∈ C k, ∃ y ∈ _root_.Metric.ball (v k) ε, c y = col) ∧
      C (Fin.last n) = {c (v (Fin.last n))} := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let v := regularUnitSimplex n
  let δ : ℝ := min ε (1 / 3)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_third : δ ≤ 1 / 3 := min_le_right _ _
  let e₀ : E := _root_.EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀, _root_.EuclideanSpace.single]; rw [PiLp.norm_single, norm_one]
  let p : ∀ (k : Fin n), Fin (n + 1 - k.1) → E := fun k j ↦
    v k.castSucc + ((j.1 + 1 : ℝ) * (δ / (n + 2 : ℝ))) • e₀
  let T : Fin (n + 1) → Finset E := fun k ↦
    if h : k.1 < n then (Finset.univ : Finset (Fin (n + 1 - k.1))).image (p ⟨k.1, h⟩)
    else {v (Fin.last n)}
  have hp_inj : ∀ k : Fin n, Function.Injective (p k) := fun k j₁ j₂ heq ↦ by
    have h1 : ((j₁.1 + 1 : ℝ) * (δ / (n + 2 : ℝ))) • e₀ =
        ((j₂.1 + 1 : ℝ) * (δ / (n + 2 : ℝ))) • e₀ := add_left_cancel heq
    have h2 : (j₁.1 + 1 : ℝ) * (δ / (n + 2 : ℝ)) = (j₂.1 + 1 : ℝ) * (δ / (n + 2 : ℝ)) := by
      have h' := congrArg (fun x : E ↦ x ⟨0, hn⟩) h1
      dsimp only [e₀, _root_.EuclideanSpace.single] at h'
      rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, PiLp.single_apply] at h'
      simpa using h'
    have hdiv_ne : (δ / (n + 2 : ℝ)) ≠ 0 := (div_pos hδ_pos (by positivity)).ne'
    have h3 : (j₁.1 + 1 : ℝ) = (j₂.1 + 1 : ℝ) := mul_right_cancel₀ hdiv_ne h2
    have h4 : j₁.1 = j₂.1 := by exact_mod_cast (add_right_cancel h3)
    exact Fin.ext h4
  have hT_card : ∀ k : Fin (n + 1), (T k).card = n + 1 - k.1 := fun k ↦ by
    dsimp only [T]
    split_ifs with hk
    · rw [Finset.card_image_of_injective _ (hp_inj ⟨k.1, hk⟩), Finset.card_fin]
    · have hkn : k.1 = n := by omega
      rw [Finset.card_singleton, hkn, Nat.add_sub_cancel_left]
  have hT_ball : ∀ k : Fin (n + 1), ∀ y ∈ T k, y ∈ _root_.Metric.ball (v k) δ := fun k y hy ↦ by
    dsimp only [T] at hy
    split_ifs at hy with hk
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      have hcast : (⟨k.1, hk⟩ : Fin n).castSucc = k := Fin.ext rfl
      dsimp only [p]
      rw [_root_.Metric.mem_ball, dist_eq_norm, hcast, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
      have hj_lt : (j.1 + 1 : ℝ) < (n + 2 : ℝ) := by exact_mod_cast (by omega : j.1 + 1 < n + 2)
      have hn2_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
      rw [← mul_div_assoc, div_lt_iff₀ hn2_pos, mul_comm δ]
      exact mul_lt_mul_of_pos_right hj_lt hδ_pos
    · rw [Finset.mem_singleton] at hy
      have hlast : k = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := k.isLt; omega)
      subst hy hlast
      exact _root_.Metric.mem_ball_self hδ_pos
  have hcolor_ne : ∀ {k₁ k₂ : Fin (n + 1)} {y₁ y₂ : E},
      y₁ ∈ T k₁ → y₂ ∈ T k₂ → y₁ ≠ y₂ → c y₁ ≠ c y₂ := by
    intro k₁ k₂ y₁ y₂ hy₁ hy₂ hne
    have hd1 : dist y₁ (v k₁) < δ := _root_.Metric.mem_ball.mp (hT_ball k₁ y₁ hy₁)
    have hd2 : dist y₂ (v k₂) < δ := _root_.Metric.mem_ball.mp (hT_ball k₂ y₂ hy₂)
    have hdist_pos : 0 < dist y₁ y₂ := dist_pos.mpr hne
    have hdist_le : dist y₁ y₂ ≤ 1 + ε := by
      by_cases hk12 : k₁ = k₂
      · subst hk12
        have htri := dist_triangle y₁ (v k₁) y₂
        rw [dist_comm (v k₁) y₂] at htri
        linarith
      · have hv12 := dist_regularUnitSimplex hk12 (n := n)
        have h1 := dist_triangle y₁ (v k₁) y₂
        have h2 := dist_triangle (v k₁) (v k₂) y₂
        rw [dist_comm (v k₂) y₂] at h2
        dsimp only [v] at hv12 h1 h2 hd1 hd2
        linarith
    exact hc (SimpleGraph.intervalDistGraph_adj.mpr ⟨hne, by linarith, hdist_le⟩)
  let C : Fin (n + 1) → Finset α := fun k ↦ (T k).image c
  refine ⟨v, C, fun _ _ hij ↦ dist_regularUnitSimplex hij, fun k₁ k₂ hk12 ↦ ?_,
    fun k ↦ ?_, fun k col hcol ↦ ?_, ?_⟩
  · change Disjoint (C k₁) (C k₂)
    rw [Finset.disjoint_left]
    intro col h1 h2
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp h2
    have hne : y₁ ≠ y₂ := by
      intro hy_eq
      subst hy_eq
      have hd1 := _root_.Metric.mem_ball.mp (hT_ball k₁ y₁ hy₁)
      have hd2 := _root_.Metric.mem_ball.mp (hT_ball k₂ y₁ hy₂)
      have hv12 := dist_regularUnitSimplex hk12 (n := n)
      have htri := dist_triangle (v k₁) y₁ (v k₂)
      rw [dist_comm (v k₁) y₁] at htri
      dsimp only [v] at hv12 hd1 hd2 htri
      linarith
    exact hcolor_ne hy₁ hy₂ hne heq.symm
  · rw [Finset.card_image_of_injOn (fun y₁ hy₁ y₂ hy₂ heq ↦ by
      by_contra hne
      exact hcolor_ne hy₁ hy₂ hne heq), hT_card k]
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hcol
    exact ⟨y, _root_.Metric.ball_subset_ball hδ_le_ε (hT_ball k y hy), rfl⟩
  · simp [C, T]

private lemma exists_polychromatic_regularUnitSimplex_ind {n : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) {α : Type*} {c : EuclideanSpace ℝ (Fin n) → α}
    (hc : ∀ {u v},
      (SimpleGraph.intervalDistGraph (EuclideanSpace ℝ (Fin n)) (1 - ε) (1 + ε)).Adj u v →
      c u ≠ c v) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∃ (v : Fin k → EuclideanSpace ℝ (Fin n)) (T : Fin k → Finset (EuclideanSpace ℝ (Fin n))),
        (∀ i j, i ≠ j → dist (v i) (v j) = 1) ∧
        (∀ i, (T i).card = n + 1 - i.1) ∧
        (∀ i, (T i : Set (EuclideanSpace ℝ (Fin n))) ⊆ _root_.Metric.ball (v i) (ε / 2)) ∧
        (∀ i, Set.InjOn c (T i : Set (EuclideanSpace ℝ (Fin n)))) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  intro k hk hkn
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · obtain ⟨x₀, hx₀⟩ := exists_isPolychromatic_of_proper_cube hε hε1 (half_pos hε) hc
      obtain ⟨Tx₀, hcard, hsub, hinj⟩ := Metric.isPolychromaticOn_iff.mp hx₀
      refine ⟨fun _ ↦ x₀, fun _ ↦ Tx₀, fun i j hij ↦ absurd (Fin.ext (by omega)) hij,
        fun i ↦ by simpa [Fin.eq_zero i] using hcard,
        fun _ ↦ hsub.trans (Set.inter_subset_left), fun _ ↦ hinj⟩
    · obtain ⟨v, T, hv_dist, hT_card, hT_ball, hT_inj⟩ := ih hk_pos (by omega)
      obtain ⟨ψ, hψ_iso, hψ_dist⟩ :=
        exists_isometry_sphere_regularUnitSimplex hk_pos (by omega) v hv_dist
      let r : ℝ := Real.sqrt (((k : ℝ) + 1) / (2 * k))
      have hr_gt : 1 / Real.sqrt 2 < r := one_div_sqrt_two_lt_simplex_radius hk_pos
      have hc_pull : ∀ x ∈ _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - k + 1))) r,
          ∀ y ∈ _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - k + 1))) r,
          (SimpleGraph.intervalDistGraph (EuclideanSpace ℝ (Fin (n - k + 1)))
            (1 - ε) (1 + ε)).Adj x y →
          c (ψ x) ≠ c (ψ y) := fun x _ y _ hadj ↦ by
        rw [SimpleGraph.intervalDistGraph_adj] at hadj
        exact hc (SimpleGraph.intervalDistGraph_adj.mpr
          ⟨hψ_iso.injective.ne hadj.1, by rw [hψ_iso.dist_eq]; exact hadj.2⟩)
      obtain ⟨u, hu_sph, hu_poly⟩ :=
        exists_isPolychromaticOn_sphere_of_proper (m := n - k) hr_gt hε hε1 (half_pos hε) hc_pull
      obtain ⟨Tu, hTu_card, hTu_sub, hTu_inj⟩ := Metric.isPolychromaticOn_iff.mp hu_poly
      let v_new := ψ u
      let T_new : Finset E := Tu.image ψ
      refine ⟨Fin.snoc v v_new, Fin.snoc T T_new, fun i j hij ↦ ?_, fun i ↦ ?_,
        fun i ↦ ?_, fun i ↦ ?_⟩
      · induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last => exact absurd rfl hij
          | cast j' =>
            rw [Fin.snoc_last, Fin.snoc_castSucc]
            exact hψ_dist u hu_sph j'
        | cast i' =>
          induction j using Fin.lastCases with
          | last =>
            rw [Fin.snoc_castSucc, Fin.snoc_last, dist_comm]
            exact hψ_dist u hu_sph i'
          | cast j' =>
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hv_dist i' j' (fun h ↦ hij (congrArg Fin.castSucc h))
      · induction i using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last, Fin.val_last]
          rw [Finset.card_image_of_injective _ hψ_iso.injective, hTu_card]
          omega
        | cast i' =>
          rw [Fin.snoc_castSucc, Fin.val_castSucc]
          exact hT_card i'
      · induction i using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last, Fin.snoc_last]
          intro y hy
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          have hz_ball := (hTu_sub hz).1
          rw [_root_.Metric.mem_ball] at hz_ball ⊢
          simpa [v_new, hψ_iso.dist_eq] using hz_ball
        | cast i' =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hT_ball i'
      · induction i using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last]
          intro y₁ hy₁ y₂ hy₂ hcol
          obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₁)
          obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₂)
          exact congrArg ψ (hTu_inj hz₁ hz₂ hcol)
        | cast i' =>
          rw [Fin.snoc_castSucc]
          exact hT_inj i'

/-- **Polychromatic regular unit simplex theorem**: for every `n : ℕ`, `ε > 0`, type `α`, and
every proper coloring `c` of `PaperLib.SimpleGraph.intervalDistGraph (EuclideanSpace ℝ (Fin n))
(1 - ε) (1 + ε)`, there exist a regular unit `n`-simplex
`v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)` and pairwise disjoint color sets
`C : Fin (n + 1) → Finset α` with `(C k).card = n + 1 - k.1`, every color in `C k` realized in
`Metric.ball (v k) ε`, and `C (Fin.last n) = {c (v (Fin.last n))}`. -/
theorem exists_polychromatic_regularUnitSimplex {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {α : Type*} {c : EuclideanSpace ℝ (Fin n) → α}
    (hc : ∀ {u v},
      (SimpleGraph.intervalDistGraph (EuclideanSpace ℝ (Fin n)) (1 - ε) (1 + ε)).Adj u v →
      c u ≠ c v) :
    ∃ (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) (C : Fin (n + 1) → Finset α),
      (∀ i j, i ≠ j → dist (v i) (v j) = 1) ∧
      Pairwise (Disjoint on C) ∧
      (∀ k : Fin (n + 1), (C k).card = n + 1 - k.1) ∧
      (∀ k : Fin (n + 1), ∀ col ∈ C k, ∃ y ∈ _root_.Metric.ball (v k) ε, c y = col) ∧
      C (Fin.last n) = {c (v (Fin.last n))} := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨regularUnitSimplex 0, fun _ ↦ {c 0}, fun i j hij ↦ absurd (Fin.ext (by omega)) hij,
      fun i j hij ↦ absurd (Fin.ext (by omega)) hij, fun k ↦ by simp, fun k col hcol ↦ ?_, rfl⟩
    rw [Finset.mem_singleton] at hcol
    exact ⟨0, by simpa [regularUnitSimplex] using hε, hcol.symm⟩
  rcases le_or_gt 1 ε with hε1 | hε1
  · exact exists_polychromatic_regularUnitSimplex_of_one_le hn hε hε1 hc
  obtain ⟨v, T, hv_dist, hT_card, hT_ball, hT_inj⟩ :=
    exists_polychromatic_regularUnitSimplex_ind hε hε1 hc n hn le_rfl
  obtain ⟨v_last, hv_last⟩ := exists_dist_eq_one_of_regularUnitSimplex hn v hv_dist
  let v_all : Fin (n + 1) → E := Fin.snoc v v_last
  let T_all : Fin (n + 1) → Finset E := Fin.snoc T {v_last}
  let C : Fin (n + 1) → Finset α := fun k ↦ (T_all k).image c
  have hv_all_dist : ∀ i j : Fin (n + 1), i ≠ j → dist (v_all i) (v_all j) = 1 := by
    intro i j hij
    dsimp only [v_all]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j' => rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hv_last j'
    | cast i' =>
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_castSucc, Fin.snoc_last, dist_comm]; exact hv_last i'
      | cast j' =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hv_dist i' j' (fun h ↦ hij (congrArg Fin.castSucc h))
  have hT_all_ball :
      ∀ k : Fin (n + 1), (T_all k : Set E) ⊆ _root_.Metric.ball (v_all k) (ε / 2) := by
    intro k
    dsimp only [T_all, v_all]
    induction k using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.snoc_last]
      simp [_root_.Metric.mem_ball_self (half_pos hε)]
    | cast k' =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hT_ball k'
  have hT_all_card : ∀ k : Fin (n + 1), (T_all k).card = n + 1 - k.1 := by
    intro k
    induction k using Fin.lastCases with
    | last => simp [T_all]
    | cast k' => simpa [T_all] using hT_card k'
  have hT_all_inj : ∀ k : Fin (n + 1), Set.InjOn c (T_all k : Set E) := by
    intro k
    induction k using Fin.lastCases with
    | last => simp [T_all, Set.injOn_singleton]
    | cast k' => simpa [T_all] using hT_inj k'
  refine ⟨v_all, C, hv_all_dist, fun k₁ k₂ hk12 ↦ ?_, fun k ↦ ?_, fun k col hcol ↦ ?_, ?_⟩
  · change Disjoint (C k₁) (C k₂)
    rw [Finset.disjoint_left]
    intro col h1 h2
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y₂, hy₂, hcol⟩ := Finset.mem_image.mp h2
    have hd1 : dist y₁ (v_all k₁) < ε / 2 := _root_.Metric.mem_ball.mp (hT_all_ball k₁ hy₁)
    have hd2 : dist y₂ (v_all k₂) < ε / 2 := _root_.Metric.mem_ball.mp (hT_all_ball k₂ hy₂)
    have hv12 := hv_all_dist k₁ k₂ hk12
    have hlow : 1 - ε < dist y₁ y₂ := by
      have htri := dist_triangle (v_all k₁) y₁ (v_all k₂)
      have htri2 := dist_triangle y₁ y₂ (v_all k₂)
      rw [dist_comm (v_all k₁) y₁] at htri
      linarith
    have hupp : dist y₁ y₂ < 1 + ε := by
      have h1' := dist_triangle y₁ (v_all k₁) y₂
      have h2' := dist_triangle (v_all k₁) (v_all k₂) y₂
      rw [dist_comm (v_all k₂) y₂] at h2'
      linarith
    have hne : y₁ ≠ y₂ := dist_pos.mp (lt_trans (sub_pos.mpr hε1) hlow)
    exact hc (SimpleGraph.intervalDistGraph_adj.mpr ⟨hne, hlow.le, hupp.le⟩) hcol.symm
  · rw [Finset.card_image_of_injOn (hT_all_inj k), hT_all_card k]
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hcol
    exact ⟨y, _root_.Metric.ball_subset_ball (half_le_self hε.le) (hT_all_ball k hy), rfl⟩
  · simp [C, T_all, v_all]

end EuclideanSpace

/-! ### 6. Chromatic number lower bounds for higher-dimensional interval-distance graphs -/

namespace SimpleGraph

private lemma sum_fin_succ_sub (n : ℕ) :
    ∑ k : Fin (n + 1), (n + 1 - k.1) = (n + 2).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hcast : ∀ k : Fin (n + 1), n + 1 + 1 - k.succ.1 = n + 1 - k.1 := fun k ↦ by
      simp [Fin.val_succ]
    simp_rw [hcast, Fin.val_zero, Nat.sub_zero, ih]
    rw [Nat.choose_succ_succ (n + 2) 1, Nat.choose_one_right, Nat.add_comm]

/-- Coloring wrapper for `PaperLib.EuclideanSpace.exists_polychromatic_regularUnitSimplex`. -/
theorem Coloring.exists_polychromatic_regularUnitSimplex {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {α : Type*}
    (c : (intervalDistGraph (EuclideanSpace ℝ (Fin n)) (1 - ε) (1 + ε)).Coloring α) :
    ∃ (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) (C : Fin (n + 1) → Finset α),
      (∀ i j, i ≠ j → Dist.dist (v i) (v j) = 1) ∧
      Pairwise (Disjoint on C) ∧
      (∀ k : Fin (n + 1), (C k).card = n + 1 - k.1) ∧
      (∀ k : Fin (n + 1), ∀ col ∈ C k, ∃ y ∈ _root_.Metric.ball (v k) ε, c y = col) ∧
      C (Fin.last n) = {c (v (Fin.last n))} :=
  EuclideanSpace.exists_polychromatic_regularUnitSimplex hε fun hadj ↦ c.valid hadj

/-- **Higher-dimensional interval-distance chromatic lower bound**: for every `n : ℕ` and
`ε > 0`, `((n + 2).choose 2 : ℕ∞) ≤ (intervalDistGraph (EuclideanSpace ℝ (Fin n)) (1 - ε)
(1 + ε)).chromaticNumber`. -/
theorem choose_two_le_chromaticNumber_intervalDistGraph_euclidean (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (((n + 2).choose 2 : ℕ) : ℕ∞) ≤
      (intervalDistGraph (EuclideanSpace ℝ (Fin n)) (1 - ε) (1 + ε)).chromaticNumber := by
  rw [_root_.SimpleGraph.le_chromaticNumber_iff_colorable]
  intro m ⟨c⟩
  obtain ⟨-, C, -, hdisj, hcard, -, -⟩ := Coloring.exists_polychromatic_regularUnitSimplex hε c
  have hsum : (Finset.univ.biUnion C).card = ∑ k : Fin (n + 1), (C k).card :=
    Finset.card_biUnion fun i _ j _ hij ↦ hdisj hij
  have hle : (Finset.univ.biUnion C).card ≤ m :=
    (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Finset.card_fin m)
  rw [hsum] at hle
  simp_rw [hcard, sum_fin_succ_sub] at hle
  exact hle

/-- Triangular-product form of the higher-dimensional interval-distance chromatic lower bound:
`(((n + 1) * (n + 2) / 2 : ℕ) : ℕ∞) ≤ (intervalDistGraph (EuclideanSpace ℝ (Fin n)) (1 - ε)
(1 + ε)).chromaticNumber` for all `n : ℕ` and `ε > 0`. -/
theorem mul_div_two_le_chromaticNumber_intervalDistGraph_euclidean (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (((n + 1) * (n + 2) / 2 : ℕ) : ℕ∞) ≤
      (intervalDistGraph (EuclideanSpace ℝ (Fin n)) (1 - ε) (1 + ε)).chromaticNumber := by
  have heq : (n + 1) * (n + 2) / 2 = (n + 2).choose 2 := by
    rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega, Nat.mul_comm]
  rw [heq]
  exact choose_two_le_chromaticNumber_intervalDistGraph_euclidean n hε

/-- Asymmetric interval-distance chromatic lower bound: for every `n : ℕ` and `d > 1`,
`((n + 2).choose 2 : ℕ∞) ≤ (intervalDistGraph (EuclideanSpace ℝ (Fin n)) 1 d).chromaticNumber`. -/
theorem choose_two_le_chromaticNumber_intervalDistGraph_euclidean_of_one_lt (n : ℕ) {d : ℝ}
    (hd : 1 < d) :
    (((n + 2).choose 2 : ℕ) : ℕ∞) ≤
      (intervalDistGraph (EuclideanSpace ℝ (Fin n)) 1 d).chromaticNumber := by
  have hε : 0 < (d - 1) / (d + 1) := div_pos (by linarith) (by linarith)
  rw [chromaticNumber_intervalDistGraph_unit_left_eq hd.le]
  exact choose_two_le_chromaticNumber_intervalDistGraph_euclidean n hε

/-- Planar interval-distance chromatic lower bound (`n = 2`): for every `ε > 0`,
`6 ≤ (intervalDistGraph (EuclideanSpace ℝ (Fin 2)) (1 - ε) (1 + ε)).chromaticNumber`. -/
theorem six_le_chromaticNumber_intervalDistGraph_plane_of_pos {ε : ℝ} (hε : 0 < ε) :
    6 ≤ (intervalDistGraph (EuclideanSpace ℝ (Fin 2)) (1 - ε) (1 + ε)).chromaticNumber := by
  have h := choose_two_le_chromaticNumber_intervalDistGraph_euclidean 2 hε
  norm_num at h
  exact h

/-- Asymmetric planar interval-distance chromatic lower bound (`n = 2`): for every `d > 1`,
`6 ≤ (intervalDistGraph (EuclideanSpace ℝ (Fin 2)) 1 d).chromaticNumber`. -/
theorem six_le_chromaticNumber_intervalDistGraph_plane_of_one_lt {d : ℝ} (hd : 1 < d) :
    6 ≤ (intervalDistGraph (EuclideanSpace ℝ (Fin 2)) 1 d).chromaticNumber := by
  have h := choose_two_le_chromaticNumber_intervalDistGraph_euclidean_of_one_lt 2 hd
  norm_num at h
  exact h

end SimpleGraph

end PaperLib
