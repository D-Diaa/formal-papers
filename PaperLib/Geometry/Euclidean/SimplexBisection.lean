/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.SimplexMetric

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Longest-Edge Simplex Bisection and Kearfott's Diameter Contraction Theorem

This module develops the affine, convex, and Euclidean metric theory of longest-edge midpoint
bisection of $m$-simplices, culminating in Kearfott's theorem (1978) on geometric diameter
contraction across blocks of $m$ successive longest-edge bisections. All results are proved under
standard Lean axioms.

## Main definitions

- `PaperLib.Affine.Simplex.IsLongestEdge`: ordered distinct vertex pairs attaining
  `Affine.Simplex.maxEdgeLength`.
- `PaperLib.Affine.Simplex.bisectChild`: lower and upper midpoint bisection children replacing one
  endpoint of an edge $(x_i, x_j)$ ($i \ne j$) by `midpoint ℝ (s.points i) (s.points j)`.
- `PaperLib.Affine.Simplex.IsBisectionStep`, `PaperLib.Affine.Simplex.IsIteratedBisection`,
  `PaperLib.Affine.Simplex.IsBisectionChain`: single-step longest-edge bisections, $p$-step
  iterated refinements, and infinite longest-edge bisection chains.
- `PaperLib.Affine.Simplex.stdBisectChildTwo`, `PaperLib.Affine.Simplex.stdSecondBisectTwo`:
  concrete two-dimensional planar bisection children on `Affine.Simplex.stdEuclideanSimplex 2`.

## Main results

- `PaperLib.Affine.Simplex.exists_isLongestEdge`: existence of longest edges for $m \ge 1$.
- `PaperLib.Affine.Simplex.affineIndependent_update_midpoint`,
  `PaperLib.Affine.Simplex.bisectChild_closedSimplex_subset`,
  `PaperLib.Affine.Simplex.closedSimplex_eq_union_bisectChild`,
  `PaperLib.Affine.Simplex.maxEdgeLength_bisectChild_le`: affine independence of midpoint-updated
  vertices, exact closed-hull decomposition
  $\Delta(s_{\mathrm{low}}) \cup \Delta(s_{\mathrm{up}}) = \Delta(s)$, and non-expansion of
  `Affine.Simplex.maxEdgeLength`.
- `PaperLib.Affine.Simplex.IsBisectionChain.isIteratedBisection`,
  `PaperLib.Affine.Simplex.IsIteratedBisection.closedSimplex_subset`,
  `PaperLib.Affine.Simplex.IsIteratedBisection.maxEdgeLength_le`: nested closed-simplex hulls and
  monotonic edge bounds along iterated bisections and chains.
- `PaperLib.Affine.Simplex.dist_midpoint_le_sqrt_three_div_two_mul_of_isLongestEdge`,
  `PaperLib.Affine.Simplex.maxEdgeLength_le_sqrt_three_div_two_mul_of_iterated_dim`,
  `PaperLib.Affine.Simplex.maxEdgeLength_le_kearfott`,
  `PaperLib.Affine.Simplex.diam_closedSimplex_le_kearfott`,
  `PaperLib.Affine.Simplex.dist_centroid_le_kearfott`,
  `PaperLib.Affine.Simplex.IsBisectionChain.tendsto_maxEdgeLength_zero`: Apollonius median bound,
  $m$-step block contraction, **Kearfott's Theorem**
  $L(s_p) \le (\sqrt{3} / 2)^{\lfloor p / m \rfloor} L(s_0)$, barycenter approximation bound, and
  geometric convergence $L(\sigma_p) \to 0$.
- `PaperLib.Affine.Simplex.stdBisectChildTwo_false_maxEdgeLength`,
  `PaperLib.Affine.Simplex.stdSecondBisectTwo_maxEdgeLength`: concrete two-dimensional witnesses on
  `Affine.Simplex.stdEuclideanSimplex 2` in $\mathbb{R}^2$.

## References

* R. B. Kearfott, *A proof of convergence and an error bound for the method of bisection in ℝⁿ*
  (1978), Mathematics of Computation 32, 1147–1153, `doi:10.1090/s0025-5718-1978-0494897-3`.

## Tags

simplex, longest-edge bisection, Kearfott theorem, diameter contraction, Euclidean geometry
-/

public section

open Filter Set
open Affine (Simplex)
open Affine.Simplex
open scoped Topology

namespace PaperLib.Affine.Simplex

/-! ### Longest edges of simplices -/

section LongestEdge

variable {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] [PseudoMetricSpace E]

/-- An ordered pair of vertex indices `(i, j)` is a longest edge of the real `m`-simplex `s` if
`i ≠ j` and `dist (s.points i) (s.points j) = s.maxEdgeLength`. -/
@[expose] def IsLongestEdge (s : Simplex ℝ E m) (i j : Fin (m + 1)) : Prop :=
  i ≠ j ∧ dist (s.points i) (s.points j) = s.maxEdgeLength

/-- Definitional unfolding of `PaperLib.Affine.Simplex.IsLongestEdge`. -/
theorem isLongestEdge_def (s : Simplex ℝ E m) (i j : Fin (m + 1)) :
    IsLongestEdge s i j = (i ≠ j ∧ dist (s.points i) (s.points j) = s.maxEdgeLength) := rfl

/-- Characterization of `PaperLib.Affine.Simplex.IsLongestEdge`. -/
@[grind =] theorem isLongestEdge_iff (s : Simplex ℝ E m) {i j : Fin (m + 1)} :
    IsLongestEdge s i j ↔ i ≠ j ∧ dist (s.points i) (s.points j) = s.maxEdgeLength := Iff.rfl

/-- The two vertex indices of a longest edge are distinct. -/
theorem IsLongestEdge.ne {s : Simplex ℝ E m} {i j : Fin (m + 1)}
    (h : IsLongestEdge s i j) : i ≠ j := h.1

/-- The distance between the endpoints of a longest edge equals `s.maxEdgeLength`. -/
theorem IsLongestEdge.dist_eq {s : Simplex ℝ E m} {i j : Fin (m + 1)}
    (h : IsLongestEdge s i j) : dist (s.points i) (s.points j) = s.maxEdgeLength := h.2

/-- Reversing the endpoint order of a longest edge yields a longest edge. -/
theorem IsLongestEdge.symm {s : Simplex ℝ E m} {i j : Fin (m + 1)}
    (h : IsLongestEdge s i j) : IsLongestEdge s j i := ⟨h.1.symm, by rw [dist_comm, h.2]⟩

/-- Symmetry equivalence for `PaperLib.Affine.Simplex.IsLongestEdge`. -/
theorem isLongestEdge_comm (s : Simplex ℝ E m) (i j : Fin (m + 1)) :
    IsLongestEdge s i j ↔ IsLongestEdge s j i := ⟨IsLongestEdge.symm, IsLongestEdge.symm⟩

/-- Every positive-dimensional real simplex ($m \ge 1$) possesses at least one longest edge. -/
theorem exists_isLongestEdge [NeZero m] (s : Simplex ℝ E m) :
    ∃ i j : Fin (m + 1), IsLongestEdge s i j := by
  obtain ⟨i, j, hij⟩ := exists_dist_eq_vertexMaxEdgeLength s.points
  by_cases hne : i ≠ j
  · exact ⟨i, j, hne, hij⟩
  · push Not at hne; subst hne; rw [dist_self] at hij
    have h0last : (0 : Fin (m + 1)) ≠ Fin.last m :=
      fun h ↦ (NeZero.ne m) (congrArg Fin.val h).symm
    refine ⟨0, Fin.last m, h0last, le_antisymm
      (s.dist_points_le_maxEdgeLength 0 (Fin.last m)) ?_⟩
    rw [maxEdgeLength_def, ← hij]; exact dist_nonneg

end LongestEdge

/-! ### Midpoint bisection children and convex-hull decomposition -/

section BisectChildAffine

variable {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma midpoint_eq_half_smul_add (x y : E) :
    midpoint ℝ x y = (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y := by
  rw [midpoint_eq_smul_add, invOf_eq_inv, smul_add]

/-- Replacing vertex `i` of a real `m`-simplex `s` by the midpoint of `(s.points i, s.points j)`
for `i ≠ j` preserves affine independence over `ℝ`. -/
theorem affineIndependent_update_midpoint (s : Simplex ℝ E m) {i j : Fin (m + 1)}
    (hij : i ≠ j) :
    AffineIndependent ℝ
      (Function.update s.points i (midpoint ℝ (s.points i) (s.points j))) := by
  let p' : Fin (m + 1) → E := Function.update s.points i (midpoint ℝ (s.points i) (s.points j))
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro w₁ w₂ hw₁ hw₂ heq
  rw [Finset.affineCombination_eq_linear_combination Finset.univ p' w₁ hw₁,
    Finset.affineCombination_eq_linear_combination Finset.univ p' w₂ hw₂] at heq
  let T : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun w k ↦
    w k - (if k = i then (2⁻¹ : ℝ) * w i else 0) + (if k = j then (2⁻¹ : ℝ) * w i else 0)
  have hT_sum : ∀ w : Fin (m + 1) → ℝ, ∑ k, T w k = ∑ k, w k := fun w ↦ by
    simp only [T, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  have hT_comb : ∀ w : Fin (m + 1) → ℝ, ∑ k, T w k • s.points k = ∑ k, w k • p' k := fun w ↦ by
    have hpt : ∀ k, w k • p' k =
        w k • s.points k +
          if k = i then w i • (midpoint ℝ (s.points i) (s.points j) - s.points i) else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp only [p', Function.update_self, ↓reduceIte, smul_sub]
        abel
      · simp [p', hk]
    have hexp : ∀ k, T w k • s.points k =
        w k • s.points k - (if k = i then ((2⁻¹ : ℝ) * w i) • s.points i else 0) +
          (if k = j then ((2⁻¹ : ℝ) * w i) • s.points j else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [T, hij, sub_smul]
      · by_cases hkj : k = j
        · subst hkj; simp [T, hki, add_smul]
        · simp [T, hki, hkj]
    simp_rw [hpt, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [midpoint_eq_half_smul_add, smul_sub, smul_add, smul_smul, smul_smul, mul_comm (w i)]
    have hmid : ((2⁻¹ : ℝ) * w i) • s.points i + ((2⁻¹ : ℝ) * w i) • s.points j -
        w i • s.points i =
        ((2⁻¹ : ℝ) * w i) • s.points j - ((2⁻¹ : ℝ) * w i) • s.points i := by
      rw [← sub_add_eq_add_sub, ← sub_smul, show (2⁻¹ : ℝ) * w i - w i = -((2⁻¹ : ℝ) * w i) by ring,
        neg_smul]
      abel
    rw [hmid]; abel
  have hTeq : T w₁ = T w₂ := s.barycentric_coords_injective
    ((hT_sum w₁).trans hw₁) ((hT_sum w₂).trans hw₂)
    ((hT_comb w₁).trans (heq.trans (hT_comb w₂).symm))
  have hwi : w₁ i = w₂ i := by
    have hi := congr_fun hTeq i
    simp only [T, ↓reduceIte, hij, add_zero] at hi
    linarith
  ext k
  have hk := congr_fun hTeq k
  dsimp only [T] at hk
  rw [hwi] at hk
  linarith

/-- Replacing vertex `i` (when `upper = false`) or vertex `j` (when `upper = true`) by
`midpoint ℝ (s.points i) (s.points j)` for `i ≠ j` preserves affine independence over `ℝ`. -/
theorem affineIndependent_bisectChild_points (s : Simplex ℝ E m) {i j : Fin (m + 1)}
    (hij : i ≠ j) (upper : Bool) :
    AffineIndependent ℝ
      (Function.update s.points (cond upper j i) (midpoint ℝ (s.points i) (s.points j))) := by
  cases upper
  · exact affineIndependent_update_midpoint s hij
  · rw [Bool.cond_true, midpoint_comm]
    exact affineIndependent_update_midpoint s hij.symm

/-- The lower (`upper = false`, replacing `i`) or upper (`upper = true`, replacing `j`) child
simplex obtained by bisecting the edge `(i, j)` (`i ≠ j`) of `s` at its midpoint. -/
@[expose] noncomputable def bisectChild (s : Simplex ℝ E m) {i j : Fin (m + 1)} (hij : i ≠ j)
    (upper : Bool) : Simplex ℝ E m where
  points := Function.update s.points (cond upper j i) (midpoint ℝ (s.points i) (s.points j))
  independent := affineIndependent_bisectChild_points s hij upper

/-- Definitional unfolding of `PaperLib.Affine.Simplex.bisectChild`. -/
theorem bisectChild_def (s : Simplex ℝ E m) {i j : Fin (m + 1)} (hij : i ≠ j)
    (upper : Bool) :
    bisectChild s hij upper =
      ⟨Function.update s.points (cond upper j i) (midpoint ℝ (s.points i) (s.points j)),
        affineIndependent_bisectChild_points s hij upper⟩ := rfl

/-- Vertex family of `PaperLib.Affine.Simplex.bisectChild`. -/
@[simp, grind =] theorem bisectChild_points (s : Simplex ℝ E m) {i j : Fin (m + 1)}
    (hij : i ≠ j) (upper : Bool) :
    (bisectChild s hij upper).points =
      Function.update s.points (cond upper j i) (midpoint ℝ (s.points i) (s.points j)) := rfl

/-- Vertex family of the lower bisection child (`upper = false`), replacing vertex `i`. -/
theorem bisectChild_points_false (s : Simplex ℝ E m) {i j : Fin (m + 1)} (hij : i ≠ j) :
    (bisectChild s hij false).points =
      Function.update s.points i (midpoint ℝ (s.points i) (s.points j)) := rfl

/-- Vertex family of the upper bisection child (`upper = true`), replacing vertex `j`. -/
theorem bisectChild_points_true (s : Simplex ℝ E m) {i j : Fin (m + 1)} (hij : i ≠ j) :
    (bisectChild s hij true).points =
      Function.update s.points j (midpoint ℝ (s.points i) (s.points j)) := rfl

/-- Evaluating `bisectChild` at the replaced index `cond upper j i` yields the edge midpoint. -/
theorem bisectChild_points_replaced (s : Simplex ℝ E m) {i j : Fin (m + 1)} (hij : i ≠ j)
    (upper : Bool) :
    (bisectChild s hij upper).points (cond upper j i) =
      midpoint ℝ (s.points i) (s.points j) := by
  rw [bisectChild_points, Function.update_self]

/-- Evaluating `bisectChild` away from the replaced index `cond upper j i` leaves vertices
unchanged. -/
theorem bisectChild_points_of_ne (s : Simplex ℝ E m) {i j : Fin (m + 1)} (hij : i ≠ j)
    (upper : Bool) {k : Fin (m + 1)} (hk : k ≠ cond upper j i) :
    (bisectChild s hij upper).points k = s.points k := by
  rw [bisectChild_points, Function.update_of_ne hk]

/-- Swapping the edge endpoints `(i, j)` and negating `upper` produces the identical child
simplex. -/
theorem bisectChild_symm (s : Simplex ℝ E m) {i j : Fin (m + 1)} (hij : i ≠ j)
    (upper : Bool) : bisectChild s hij.symm (!upper) = bisectChild s hij upper := by
  ext k; cases upper <;> simp [midpoint_comm]

/-- The closed simplex of either midpoint bisection child is contained in `s.closedSimplex`. -/
theorem bisectChild_closedSimplex_subset (s : Simplex ℝ E m) {i j : Fin (m + 1)}
    (hij : i ≠ j) (upper : Bool) :
    (bisectChild s hij upper).closedSimplex ⊆ s.closedSimplex := by
  rw [closedSimplex_def]
  refine convexHull_min ?_ s.convex_closedSimplex
  rintro _ ⟨k, rfl⟩
  by_cases hk : k = cond upper j i
  · rw [hk, bisectChild_points_replaced]
    exact s.convex_closedSimplex.midpoint_mem
      (s.point_mem_closedSimplex i) (s.point_mem_closedSimplex j)
  · rw [bisectChild_points_of_ne s hij upper hk]
    exact s.point_mem_closedSimplex k

private lemma mem_bisectChild_false_of_barycentric (s : Simplex ℝ E m)
    {i j : Fin (m + 1)} (hij : i ≠ j) {α : Fin (m + 1) → ℝ} (hα0 : ∀ k, 0 ≤ α k)
    (hα1 : ∑ k, α k = 1) (hle : α i ≤ α j) :
    ∑ k, α k • s.points k ∈ (bisectChild s hij false).closedSimplex := by
  rw [(bisectChild s hij false).mem_closedSimplex_iff]
  let β : Fin (m + 1) → ℝ := fun k ↦
    α k + (if k = i then α i else 0) - (if k = j then α i else 0)
  refine ⟨β, fun k ↦ ?_, ?_, ?_⟩
  · dsimp only [β]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, hij, sub_zero]
      linarith [hα0 k]
    · by_cases hkj : k = j
      · subst hkj
        simp only [hki, ↓reduceIte, add_zero, sub_nonneg]
        exact hle
      · simp [hki, hkj, hα0 k]
  · simp only [β, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hα1]
    ring
  · have hterm : ∀ k, β k • (bisectChild s hij false).points k =
        α k • s.points k +
          (if k = i then (α i) • s.points j else 0) -
          (if k = j then (α i) • s.points j else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki
        simp only [β, ↓reduceIte, hij, sub_zero, bisectChild_points, Bool.cond_false,
          Function.update_self, midpoint_eq_half_smul_add, smul_add, smul_smul]
        have htwo : (α k + α k) * (2⁻¹ : ℝ) = α k := by ring
        rw [htwo]
      · by_cases hkj : k = j
        · subst hkj
          simp only [β, hki, ↓reduceIte, add_zero, bisectChild_points, Bool.cond_false,
            Function.update_of_ne hki, sub_smul]
        · simp [β, hki, hkj]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    abel

/-- The closed hulls of the lower and upper bisection children along any edge `(i, j)` (`i ≠ j`)
cover `s.closedSimplex` exactly. -/
theorem closedSimplex_eq_union_bisectChild (s : Simplex ℝ E m) {i j : Fin (m + 1)}
    (hij : i ≠ j) :
    (bisectChild s hij false).closedSimplex ∪ (bisectChild s hij true).closedSimplex =
      s.closedSimplex := by
  refine Subset.antisymm
    (union_subset (bisectChild_closedSimplex_subset s hij false)
      (bisectChild_closedSimplex_subset s hij true))
    fun y hy ↦ ?_
  obtain ⟨α, hα0, hα1, rfl⟩ := s.mem_closedSimplex_iff.mp hy
  rcases le_total (α i) (α j) with hle | hle
  · exact Or.inl (mem_bisectChild_false_of_barycentric s hij hα0 hα1 hle)
  · refine Or.inr ?_
    rw [← bisectChild_symm s hij true]
    exact mem_bisectChild_false_of_barycentric s hij.symm hα0 hα1 hle

end BisectChildAffine

section BisectChildNormed

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bisecting any edge `(i, j)` (`i ≠ j`) does not increase `maxEdgeLength`. -/
theorem maxEdgeLength_bisectChild_le (s : Simplex ℝ E m) {i j : Fin (m + 1)} (hij : i ≠ j)
    (upper : Bool) : (bisectChild s hij upper).maxEdgeLength ≤ s.maxEdgeLength := by
  rw [maxEdgeLength_def, vertexMaxEdgeLength_le_iff]
  intro a b
  exact s.dist_le_maxEdgeLength_of_mem_closedSimplex
    (bisectChild_closedSimplex_subset s hij upper
      ((bisectChild s hij upper).point_mem_closedSimplex a))
    (bisectChild_closedSimplex_subset s hij upper
      ((bisectChild s hij upper).point_mem_closedSimplex b))

end BisectChildNormed

/-! ### Longest-edge bisection steps, iterated bisections, and chains -/

section BisectionRelations

variable {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] [PseudoMetricSpace E]

/-- `IsBisectionStep s s'` holds if `s'` is obtained from `s` by bisecting a longest edge of `s`. -/
@[expose] def IsBisectionStep (s s' : Simplex ℝ E m) : Prop :=
  ∃ (i j : Fin (m + 1)) (hij : i ≠ j) (upper : Bool),
    IsLongestEdge s i j ∧ s' = bisectChild s hij upper

/-- Definitional unfolding of `PaperLib.Affine.Simplex.IsBisectionStep`. -/
theorem isBisectionStep_def (s s' : Simplex ℝ E m) :
    IsBisectionStep s s' =
      ∃ (i j : Fin (m + 1)) (hij : i ≠ j) (upper : Bool),
        IsLongestEdge s i j ∧ s' = bisectChild s hij upper := rfl

/-- Existential characterization of `PaperLib.Affine.Simplex.IsBisectionStep`. -/
@[grind =] theorem isBisectionStep_iff (s s' : Simplex ℝ E m) :
    IsBisectionStep s s' ↔
      ∃ (i j : Fin (m + 1)) (hij : i ≠ j) (upper : Bool),
        IsLongestEdge s i j ∧ s' = bisectChild s hij upper := Iff.rfl

/-- Any longest edge `(i, j)` of `s` and branch choice `upper : Bool` yields a valid bisection
step `IsBisectionStep s (bisectChild s h.ne upper)`. -/
theorem IsLongestEdge.isBisectionStep {s : Simplex ℝ E m} {i j : Fin (m + 1)}
    (h : IsLongestEdge s i j) (upper : Bool) :
    IsBisectionStep s (bisectChild s h.ne upper) := ⟨i, j, h.ne, upper, h, rfl⟩

/-- Every longest-edge bisection step can be presented as a lower child (`upper = false`) by
orienting the longest edge so that its first endpoint is the replaced vertex. -/
theorem isBisectionStep_iff_false (s s' : Simplex ℝ E m) :
    IsBisectionStep s s' ↔
      ∃ (i j : Fin (m + 1)) (hij : i ≠ j),
        IsLongestEdge s i j ∧ s' = bisectChild s hij false := by
  constructor
  · rintro ⟨i, j, hij, upper, hlong, rfl⟩
    cases upper
    · exact ⟨i, j, hij, hlong, rfl⟩
    · exact ⟨j, i, hij.symm, hlong.symm, (bisectChild_symm s hij true).symm⟩
  · rintro ⟨i, j, hij, hlong, rfl⟩; exact ⟨i, j, hij, false, hlong, rfl⟩

/-- Every positive-dimensional real simplex ($m \ge 1$) admits at least one longest-edge bisection
child. -/
theorem exists_isBisectionStep [NeZero m] (s : Simplex ℝ E m) :
    ∃ s' : Simplex ℝ E m, IsBisectionStep s s' := by
  obtain ⟨i, j, hlong⟩ := exists_isLongestEdge s
  exact ⟨bisectChild s hlong.ne false, hlong.isBisectionStep false⟩

/-- A single longest-edge bisection step shrinks the closed simplex by inclusion. -/
theorem IsBisectionStep.closedSimplex_subset {s s' : Simplex ℝ E m}
    (h : IsBisectionStep s s') : s'.closedSimplex ⊆ s.closedSimplex := by
  obtain ⟨i, j, hij, upper, -, rfl⟩ := h; exact bisectChild_closedSimplex_subset s hij upper

/-- `IsIteratedBisection p s₀ sₚ` holds when `sₚ` is produced from `s₀` by `p` successive
longest-edge bisection steps. -/
inductive IsIteratedBisection : ℕ → Simplex ℝ E m → Simplex ℝ E m → Prop
  | zero (s : Simplex ℝ E m) : IsIteratedBisection 0 s s
  | succ {p : ℕ} {s₀ sₚ sₚ' : Simplex ℝ E m} :
      IsIteratedBisection p s₀ sₚ → IsBisectionStep sₚ sₚ' →
        IsIteratedBisection (p + 1) s₀ sₚ'

/-- Zero-step iterated bisection coincides with equality. -/
@[simp, grind =] theorem isIteratedBisection_zero_iff {s₀ s' : Simplex ℝ E m} :
    IsIteratedBisection 0 s₀ s' ↔ s' = s₀ := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .zero _

/-- Step-by-step existential characterization of `PaperLib.Affine.Simplex.IsIteratedBisection`. -/
@[grind =] theorem isIteratedBisection_succ_iff {p : ℕ} {s₀ s' : Simplex ℝ E m} :
    IsIteratedBisection (p + 1) s₀ s' ↔
      ∃ sₚ : Simplex ℝ E m, IsIteratedBisection p s₀ sₚ ∧ IsBisectionStep sₚ s' := by
  constructor
  · intro h; cases h with | succ hiter hstep => exact ⟨_, hiter, hstep⟩
  · rintro ⟨_, hiter, hstep⟩; exact .succ hiter hstep

/-- One-step iterated bisection coincides with `PaperLib.Affine.Simplex.IsBisectionStep`. -/
theorem isIteratedBisection_one_iff {s₀ s₁ : Simplex ℝ E m} :
    IsIteratedBisection 1 s₀ s₁ ↔ IsBisectionStep s₀ s₁ := by
  simp [isIteratedBisection_succ_iff]

/-- Every single longest-edge bisection step is a `1`-step iterated bisection. -/
theorem IsBisectionStep.isIteratedBisection {s₀ s₁ : Simplex ℝ E m}
    (h : IsBisectionStep s₀ s₁) : IsIteratedBisection 1 s₀ s₁ := .succ (.zero s₀) h

/-- Transitivity of iterated longest-edge bisection across `p + q` steps. -/
theorem IsIteratedBisection.trans {p q : ℕ} {s₀ s₁ s₂ : Simplex ℝ E m}
    (h₁ : IsIteratedBisection p s₀ s₁) (h₂ : IsIteratedBisection q s₁ s₂) :
    IsIteratedBisection (p + q) s₀ s₂ := by
  induction q generalizing s₂ with
  | zero => rw [isIteratedBisection_zero_iff] at h₂; subst h₂; exact h₁
  | succ q ih =>
    obtain ⟨s', hq, hstep⟩ := isIteratedBisection_succ_iff.mp h₂
    exact .succ (ih hq) hstep

/-- Prepending a single longest-edge bisection step at the start of a `p`-step sequence produces a
`(p + 1)`-step iterated bisection. -/
theorem IsIteratedBisection.head {p : ℕ} {s₀ s₁ s₂ : Simplex ℝ E m}
    (h₀ : IsBisectionStep s₀ s₁) (h₁ : IsIteratedBisection p s₁ s₂) :
    IsIteratedBisection (p + 1) s₀ s₂ := by
  simpa [Nat.add_comm] using h₀.isIteratedBisection.trans h₁

/-- Splitting characterization of `(p + q)`-step iterated longest-edge bisection. -/
theorem isIteratedBisection_add_iff {p q : ℕ} {s₀ s₂ : Simplex ℝ E m} :
    IsIteratedBisection (p + q) s₀ s₂ ↔
      ∃ s₁ : Simplex ℝ E m,
        IsIteratedBisection p s₀ s₁ ∧ IsIteratedBisection q s₁ s₂ := by
  induction q generalizing s₂ with
  | zero => simp
  | succ q ih =>
    rw [← Nat.add_assoc, isIteratedBisection_succ_iff]
    refine ⟨fun ⟨s', hpq, hstep⟩ ↦ ?_, fun ⟨s₁, hp, hq'⟩ ↦ ?_⟩
    · obtain ⟨s₁, hp, hq⟩ := ih.mp hpq; exact ⟨s₁, hp, .succ hq hstep⟩
    · obtain ⟨s', hq, hstep⟩ := isIteratedBisection_succ_iff.mp hq'
      exact ⟨s', ih.mpr ⟨s₁, hp, hq⟩, hstep⟩

/-- Iterated longest-edge bisection preserves closed-simplex inclusion $\Delta(s_p) \subseteq
\Delta(s_0)$. -/
theorem IsIteratedBisection.closedSimplex_subset {p : ℕ} {s₀ sₚ : Simplex ℝ E m}
    (h : IsIteratedBisection p s₀ sₚ) : sₚ.closedSimplex ⊆ s₀.closedSimplex := by
  induction h with
  | zero => exact Subset.rfl
  | succ _ hstep ih => exact hstep.closedSimplex_subset.trans ih

/-- An infinite sequence $\sigma \colon \mathbb{N} \to \mathrm{Simplex}(\mathbb{R}, E, m)$ is a
longest-edge bisection chain if every consecutive transition is a longest-edge bisection step. -/
@[expose] def IsBisectionChain (σ : ℕ → Simplex ℝ E m) : Prop :=
  ∀ p : ℕ, IsBisectionStep (σ p) (σ (p + 1))

/-- Definitional unfolding of `PaperLib.Affine.Simplex.IsBisectionChain`. -/
theorem isBisectionChain_def (σ : ℕ → Simplex ℝ E m) :
    IsBisectionChain σ = ∀ p : ℕ, IsBisectionStep (σ p) (σ (p + 1)) := rfl

/-- Universal step characterization of `PaperLib.Affine.Simplex.IsBisectionChain`. -/
@[grind =] theorem isBisectionChain_iff (σ : ℕ → Simplex ℝ E m) :
    IsBisectionChain σ ↔ ∀ p : ℕ, IsBisectionStep (σ p) (σ (p + 1)) := Iff.rfl

/-- Extracting the `p`-th bisection step from a longest-edge bisection chain. -/
theorem IsBisectionChain.step {σ : ℕ → Simplex ℝ E m} (h : IsBisectionChain σ) (p : ℕ) :
    IsBisectionStep (σ p) (σ (p + 1)) := h p

/-- Along a longest-edge bisection chain $\sigma$, the `p`-th simplex $\sigma(p)$ is a `p`-step
iterated bisection of $\sigma(0)$. -/
theorem IsBisectionChain.isIteratedBisection {σ : ℕ → Simplex ℝ E m}
    (h : IsBisectionChain σ) (p : ℕ) : IsIteratedBisection p (σ 0) (σ p) := by
  induction p with
  | zero => exact .zero (σ 0)
  | succ p ih => exact .succ ih (h p)

/-- Along a longest-edge bisection chain $\sigma$, $\sigma(q + p)$ is a `p`-step iterated bisection
of $\sigma(q)$. -/
theorem IsBisectionChain.isIteratedBisection_add {σ : ℕ → Simplex ℝ E m}
    (h : IsBisectionChain σ) (q p : ℕ) : IsIteratedBisection p (σ q) (σ (q + p)) := by
  induction p with
  | zero => simp
  | succ p ih => exact .succ ih (h (q + p))

/-- Every positive-dimensional real simplex ($m \ge 1$) is the initial simplex of an infinite
longest-edge bisection chain. -/
theorem exists_isBisectionChain [NeZero m] (s₀ : Simplex ℝ E m) :
    ∃ σ : ℕ → Simplex ℝ E m, σ 0 = s₀ ∧ IsBisectionChain σ := by
  classical
  let σ : ℕ → Simplex ℝ E m :=
    Nat.rec s₀ (fun _ s ↦ (exists_isBisectionStep s).choose)
  exact ⟨σ, rfl, fun p ↦ (exists_isBisectionStep (σ p)).choose_spec⟩

end BisectionRelations

section BisectionNormedMonotone

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A single longest-edge bisection step does not increase `maxEdgeLength`. -/
theorem IsBisectionStep.maxEdgeLength_le {s s' : Simplex ℝ E m}
    (h : IsBisectionStep s s') : s'.maxEdgeLength ≤ s.maxEdgeLength := by
  obtain ⟨i, j, hij, upper, -, rfl⟩ := h
  exact maxEdgeLength_bisectChild_le s hij upper

/-- Iterated longest-edge bisection does not increase `maxEdgeLength`. -/
theorem IsIteratedBisection.maxEdgeLength_le {p : ℕ} {s₀ sₚ : Simplex ℝ E m}
    (h : IsIteratedBisection p s₀ sₚ) : sₚ.maxEdgeLength ≤ s₀.maxEdgeLength := by
  induction h with
  | zero => exact le_rfl
  | succ _ hstep ih => exact hstep.maxEdgeLength_le.trans ih

end BisectionNormedMonotone

/-! ### Apollonius median bound and Kearfott's theorem -/

section Kearfott

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Apollonius median bound on a longest edge**: if `(i, j)` is a longest edge of a Euclidean
simplex `s`, then the distance from every vertex `s.points k` to the midpoint of `(s.points i,
s.points j)` is at most $(\sqrt{3} / 2) L(s)$. -/
theorem dist_midpoint_le_sqrt_three_div_two_mul_of_isLongestEdge (s : Simplex ℝ E m)
    {i j : Fin (m + 1)} (h : IsLongestEdge s i j) (k : Fin (m + 1)) :
    dist (s.points k) (midpoint ℝ (s.points i) (s.points j)) ≤
      (Real.sqrt 3 / 2) * s.maxEdgeLength := by
  have hapoll := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
    (s.points k) (s.points i) (s.points j)
  have hki : dist (s.points k) (s.points i) ^ 2 ≤ s.maxEdgeLength ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (s.dist_points_le_maxEdgeLength k i) 2
  have hkj : dist (s.points k) (s.points j) ^ 2 ≤ s.maxEdgeLength ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (s.dist_points_le_maxEdgeLength k j) 2
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmid_sq : dist (s.points k) (midpoint ℝ (s.points i) (s.points j)) ^ 2 ≤
      ((Real.sqrt 3 / 2) * s.maxEdgeLength) ^ 2 := by
    rw [h.dist_eq] at hapoll
    calc dist (s.points k) (midpoint ℝ (s.points i) (s.points j)) ^ 2
        ≤ (3 / 4) * s.maxEdgeLength ^ 2 := by linarith
      _ = ((Real.sqrt 3 / 2) * s.maxEdgeLength) ^ 2 := by
          rw [mul_pow, div_pow, hsq3]; ring
  have hnonneg : 0 ≤ (Real.sqrt 3 / 2) * s.maxEdgeLength :=
    mul_nonneg (by positivity) s.maxEdgeLength_nonneg
  exact (abs_le_of_sq_le_sq' hmid_sq hnonneg).2

/-- In the lower bisection child `bisectChild s h.ne false` of a longest edge `(i, j)` of `s`,
every edge incident to the newly inserted midpoint at index `i` has length at most
$(\sqrt{3} / 2) L(s)$. -/
theorem dist_bisectChild_false_le_sqrt_three_div_two_mul_of_isLongestEdge
    (s : Simplex ℝ E m) {i j : Fin (m + 1)} (h : IsLongestEdge s i j)
    (k : Fin (m + 1)) :
    dist ((bisectChild s h.ne false).points i) ((bisectChild s h.ne false).points k) ≤
      (Real.sqrt 3 / 2) * s.maxEdgeLength := by
  by_cases hki : k = i
  · subst hki
    rw [dist_self]
    exact mul_nonneg (by positivity) s.maxEdgeLength_nonneg
  · rw [bisectChild_points_false, Function.update_self, Function.update_of_ne hki, dist_comm]
    exact dist_midpoint_le_sqrt_three_div_two_mul_of_isLongestEdge s h k

/-- Tag-invariant lemma for Kearfott's theorem: after `t ≤ m` longest-edge bisection steps from
`s₀` to `sₜ`, either $L(s_t) \le (\sqrt{3}/2) L(s_0)$ already holds, or there exists an
original-vertex indicator `isOrig : Fin (m + 1) → Bool` with at most `m + 1 - t` vertices tagged
`true` such that every edge having at least one `false`-tagged endpoint has length at most
$(\sqrt{3}/2) L(s_0)$. -/
private lemma kearfott_tag_invariant {t : ℕ} (ht : t ≤ m) {s₀ sₜ : Simplex ℝ E m}
    (hiter : IsIteratedBisection t s₀ sₜ) :
    sₜ.maxEdgeLength ≤ (Real.sqrt 3 / 2) * s₀.maxEdgeLength ∨
      ∃ isOrig : Fin (m + 1) → Bool,
        (Finset.univ.filter (fun u ↦ isOrig u = true)).card ≤ m + 1 - t ∧
        ∀ u v : Fin (m + 1), (isOrig u = false ∨ isOrig v = false) →
          dist (sₜ.points u) (sₜ.points v) ≤ (Real.sqrt 3 / 2) * s₀.maxEdgeLength := by
  induction hiter with
  | zero s₀ =>
    refine Or.inr ⟨fun _ ↦ true, ?_, ?_⟩
    · simp
    · intro u v huv
      simp at huv
  | @succ t s₀ sₜ sₜ' hprev hstep ih =>
    rcases ih (by omega) with hle | ⟨isOrig, hcard, hdist⟩
    · exact Or.inl (hstep.maxEdgeLength_le.trans hle)
    · rcases le_or_gt sₜ.maxEdgeLength ((Real.sqrt 3 / 2) * s₀.maxEdgeLength) with hle | hgt
      · exact Or.inl (hstep.maxEdgeLength_le.trans hle)
      · obtain ⟨i, j, hij, hlong, rfl⟩ := (isBisectionStep_iff_false sₜ sₜ').mp hstep
        have hi_true : isOrig i = true := by
          cases hbool : isOrig i
          · exfalso
            exact hgt.not_ge (hlong.dist_eq ▸ hdist i j (Or.inl hbool))
          · rfl
        let isOrig' : Fin (m + 1) → Bool := Function.update isOrig i false
        refine Or.inr ⟨isOrig', ?_, ?_⟩
        · have hfilter : Finset.univ.filter (fun u ↦ isOrig' u = true) =
              (Finset.univ.filter (fun u ↦ isOrig u = true)).erase i := by
            ext u
            by_cases hui : u = i
            · subst hui; simp [isOrig']
            · simp [isOrig', hui]
          have himem : i ∈ Finset.univ.filter (fun u ↦ isOrig u = true) := by
            simp [hi_true]
          have hpos : 1 ≤ (Finset.univ.filter (fun u ↦ isOrig u = true)).card :=
            Finset.card_pos.mpr ⟨i, himem⟩
          rw [hfilter, Finset.card_erase_of_mem himem]
          omega
        · have hnew : ∀ w : Fin (m + 1),
              dist ((bisectChild sₜ hij false).points i)
                ((bisectChild sₜ hij false).points w) ≤
                (Real.sqrt 3 / 2) * s₀.maxEdgeLength := fun w ↦
            (dist_bisectChild_false_le_sqrt_three_div_two_mul_of_isLongestEdge sₜ hlong w).trans
              (mul_le_mul_of_nonneg_left hprev.maxEdgeLength_le (by positivity))
          intro u v huv
          by_cases hui : u = i
          · subst hui; exact hnew v
          · by_cases hvi : v = i
            · subst hvi; rw [dist_comm]; exact hnew u
            · rw [bisectChild_points_false, Function.update_of_ne hui, Function.update_of_ne hvi]
              apply hdist u v
              simpa [isOrig', hui, hvi] using huv

/-- **$m$-step block contraction**: in any real inner product space, `m` successive longest-edge
bisection steps shrink `maxEdgeLength` by at least $\sqrt{3} / 2$. -/
theorem maxEdgeLength_le_sqrt_three_div_two_mul_of_iterated_dim {s₀ sₘ : Simplex ℝ E m}
    (h : IsIteratedBisection m s₀ sₘ) :
    sₘ.maxEdgeLength ≤ (Real.sqrt 3 / 2) * s₀.maxEdgeLength := by
  rcases kearfott_tag_invariant le_rfl h with hle | ⟨isOrig, hcard, hdist⟩
  · exact hle
  · have hle_one : (Finset.univ.filter (fun u ↦ isOrig u = true)).card ≤ 1 := by
      omega
    rw [maxEdgeLength_def, vertexMaxEdgeLength_le_iff]
    intro u v
    by_cases huv : u = v
    · subst huv
      rw [dist_self]
      exact mul_nonneg (by positivity) s₀.maxEdgeLength_nonneg
    · apply hdist u v
      by_contra hboth
      push Not at hboth
      obtain ⟨hu, hv⟩ := hboth
      have hu_mem : u ∈ Finset.univ.filter (fun w ↦ isOrig w = true) := by
        simpa using Bool.eq_true_of_not_eq_false hu
      have hv_mem : v ∈ Finset.univ.filter (fun w ↦ isOrig w = true) := by
        simpa using Bool.eq_true_of_not_eq_false hv
      exact huv (Finset.card_le_one.mp hle_one u hu_mem v hv_mem)

private lemma maxEdgeLength_le_pow_of_iterated_mul {q : ℕ} {s₀ s' : Simplex ℝ E m}
    (h : IsIteratedBisection (m * q) s₀ s') :
    s'.maxEdgeLength ≤ (Real.sqrt 3 / 2) ^ q * s₀.maxEdgeLength := by
  induction q generalizing s' with
  | zero =>
    rw [Nat.mul_zero, isIteratedBisection_zero_iff] at h
    subst h
    simp
  | succ q ih =>
    rw [Nat.mul_succ, isIteratedBisection_add_iff] at h
    obtain ⟨s₁, hq, hm⟩ := h
    calc s'.maxEdgeLength
        ≤ (Real.sqrt 3 / 2) * s₁.maxEdgeLength :=
          maxEdgeLength_le_sqrt_three_div_two_mul_of_iterated_dim hm
      _ ≤ (Real.sqrt 3 / 2) * ((Real.sqrt 3 / 2) ^ q * s₀.maxEdgeLength) :=
          mul_le_mul_of_nonneg_left (ih hq) (by positivity)
      _ = (Real.sqrt 3 / 2) ^ (q + 1) * s₀.maxEdgeLength := by
          rw [pow_succ', mul_assoc]

/-- **Kearfott's Theorem (1978)**: for any $m$-simplex $s_0$ in a real inner product space and any
$m$-simplex $s_p$ produced after $p$ longest-edge bisection steps from $s_0$ (with nontrivial
exponent $\lfloor p / m \rfloor$ when $m \ge 1$),
$$L(s_p) \le \left(\frac{\sqrt{3}}{2}\right)^{\lfloor p / m \rfloor} L(s_0).$$ -/
theorem maxEdgeLength_le_kearfott {p : ℕ} {s₀ sₚ : Simplex ℝ E m}
    (h : IsIteratedBisection p s₀ sₚ) :
    sₚ.maxEdgeLength ≤ (Real.sqrt 3 / 2) ^ (p / m) * s₀.maxEdgeLength := by
  have hp : m * (p / m) + p % m = p := Nat.div_add_mod p m
  rw [← hp, isIteratedBisection_add_iff] at h
  obtain ⟨s₁, hblock, hrem⟩ := h
  exact hrem.maxEdgeLength_le.trans (maxEdgeLength_le_pow_of_iterated_mul hblock)

/-- Metric diameter formulation of **Kearfott's Theorem (1978)** on closed simplices:
$$\mathrm{diam}(\Delta(s_p)) \le \left(\frac{\sqrt{3}}{2}\right)^{\lfloor p / m \rfloor}
\mathrm{diam}(\Delta(s_0)).$$ -/
theorem diam_closedSimplex_le_kearfott {p : ℕ} {s₀ sₚ : Simplex ℝ E m}
    (h : IsIteratedBisection p s₀ sₚ) :
    Metric.diam sₚ.closedSimplex ≤
      (Real.sqrt 3 / 2) ^ (p / m) * Metric.diam s₀.closedSimplex := by
  simpa only [diam_closedSimplex_eq_maxEdgeLength] using maxEdgeLength_le_kearfott h

/-- Barycenter approximation error bound after $p$ longest-edge bisection steps:
every $x \in \Delta(s_p)$ satisfies
$$d(x, G(s_p)) \le \frac{m}{m + 1} \left(\frac{\sqrt{3}}{2}\right)^{\lfloor p / m \rfloor}
L(s_0).$$ -/
theorem dist_centroid_le_kearfott {p : ℕ} {s₀ sₚ : Simplex ℝ E m}
    (h : IsIteratedBisection p s₀ sₚ) {x : E} (hx : x ∈ sₚ.closedSimplex) :
    dist x sₚ.centroid ≤
      ((m : ℝ) / (m + 1 : ℝ)) * (Real.sqrt 3 / 2) ^ (p / m) * s₀.maxEdgeLength := by
  calc dist x sₚ.centroid
      ≤ ((m : ℝ) / (m + 1 : ℝ)) * sₚ.maxEdgeLength :=
        sₚ.dist_centroid_le_mul_maxEdgeLength hx
    _ ≤ ((m : ℝ) / (m + 1 : ℝ)) * ((Real.sqrt 3 / 2) ^ (p / m) * s₀.maxEdgeLength) :=
        mul_le_mul_of_nonneg_left (maxEdgeLength_le_kearfott h) (by positivity)
    _ = ((m : ℝ) / (m + 1 : ℝ)) * (Real.sqrt 3 / 2) ^ (p / m) * s₀.maxEdgeLength := by
        ring

/-- Kearfott's bound specialized along an infinite longest-edge bisection chain $\sigma$. -/
theorem IsBisectionChain.maxEdgeLength_le_kearfott
    {σ : ℕ → Simplex ℝ E m} (h : IsBisectionChain σ) (p : ℕ) :
    (σ p).maxEdgeLength ≤ (Real.sqrt 3 / 2) ^ (p / m) * (σ 0).maxEdgeLength :=
  PaperLib.Affine.Simplex.maxEdgeLength_le_kearfott (h.isIteratedBisection p)

/-- Along any infinite longest-edge bisection chain $\sigma$ of $m$-simplices ($m \ge 1$) in a
real inner product space, the longest edge length $(\sigma_p).\mathrm{maxEdgeLength}$ converges to
$0$ as $p \to \infty$. -/
theorem IsBisectionChain.tendsto_maxEdgeLength_zero [NeZero m]
    {σ : ℕ → Simplex ℝ E m} (h : IsBisectionChain σ) :
    Tendsto (fun p ↦ (σ p).maxEdgeLength) atTop (𝓝 0) := by
  have hlt1 : Real.sqrt 3 / 2 < 1 := by
    have hs3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hdiv : Tendsto (fun p : ℕ ↦ p / m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨m * b, fun p hp ↦ (Nat.le_div_iff_mul_le (NeZero.pos m)).mpr (by linarith)⟩
  have hpow : Tendsto (fun p : ℕ ↦ (Real.sqrt 3 / 2) ^ (p / m) * (σ 0).maxEdgeLength)
      atTop (𝓝 0) := by
    simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).comp hdiv).mul_const
        (σ 0).maxEdgeLength
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun p ↦ (σ p).maxEdgeLength_nonneg) h.maxEdgeLength_le_kearfott

end Kearfott

/-! ### Concrete planar bisection witnesses on `stdEuclideanSimplex 2` -/

section PlanarWitness

private lemma maxEdgeLength_fin3_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [PseudoMetricSpace E] (s : Simplex ℝ E 2) {M : ℝ} (hM : 0 ≤ M)
    (h01 : dist (s.points 0) (s.points 1) ≤ M)
    (h02 : dist (s.points 0) (s.points 2) ≤ M)
    (h12 : dist (s.points 1) (s.points 2) ≤ M) : s.maxEdgeLength ≤ M := by
  rw [maxEdgeLength_def, vertexMaxEdgeLength_le_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp only
  all_goals first
    | (rw [dist_self]; exact hM)
    | exact h01
    | exact h02
    | exact h12
    | (rw [dist_comm]; first | exact h01 | exact h02 | exact h12)

private lemma stdEuclideanSimplex_two_dist_one_two :
    dist ((stdEuclideanSimplex 2).points 1) ((stdEuclideanSimplex 2).points 2) = Real.sqrt 2 := by
  rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
    stdEuclideanSimplex_points_succ, stdEuclideanSimplex_points_succ, dist_eq_norm,
    EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte, Fin.zero_ne_one,
    one_ne_zero, sub_zero, zero_sub, norm_one, norm_neg]
  norm_num

private lemma stdEuclideanSimplex_two_dist_zero_one :
    dist ((stdEuclideanSimplex 2).points 0) ((stdEuclideanSimplex 2).points 1) = 1 := by
  change dist (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 (1 : ℝ)) = 1
  simp [dist_eq_norm]

private lemma stdEuclideanSimplex_two_dist_zero_two :
    dist ((stdEuclideanSimplex 2).points 0) ((stdEuclideanSimplex 2).points 2) = 1 := by
  change dist (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 1 (1 : ℝ)) = 1
  simp [dist_eq_norm]

/-- The hypotenuse `(1, 2)` connecting `(1, 0)` and `(0, 1)` is a longest edge of
`stdEuclideanSimplex 2`. -/
theorem stdEuclideanSimplex_two_isLongestEdge_one_two :
    IsLongestEdge (stdEuclideanSimplex 2) 1 2 :=
  ⟨by decide, by rw [stdEuclideanSimplex_two_dist_one_two, stdEuclideanSimplex_two_maxEdgeLength]⟩

/-- Leg `(0, 1)` of length `1` is not a longest edge of `stdEuclideanSimplex 2` (whose longest
edge has length $\sqrt{2}$). -/
theorem stdEuclideanSimplex_two_not_isLongestEdge_zero_one :
    ¬ IsLongestEdge (stdEuclideanSimplex 2) 0 1 := by
  rw [isLongestEdge_iff, stdEuclideanSimplex_two_dist_zero_one,
    stdEuclideanSimplex_two_maxEdgeLength]
  rintro ⟨-, h⟩
  have hsq : (1 : ℝ) ^ 2 = Real.sqrt 2 ^ 2 := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- The lower (`upper = false`) and upper (`upper = true`) children obtained by bisecting the
hypotenuse `(1, 2)` of `stdEuclideanSimplex 2`. -/
@[expose] noncomputable def stdBisectChildTwo (upper : Bool) :
    Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  bisectChild (stdEuclideanSimplex 2) (by decide : (1 : Fin 3) ≠ 2) upper

/-- Definitional unfolding of `PaperLib.Affine.Simplex.stdBisectChildTwo`. -/
theorem stdBisectChildTwo_def (upper : Bool) :
    stdBisectChildTwo upper =
      bisectChild (stdEuclideanSimplex 2) (by decide : (1 : Fin 3) ≠ 2) upper := rfl

/-- Vertex family of `PaperLib.Affine.Simplex.stdBisectChildTwo`. -/
@[simp, grind =] theorem stdBisectChildTwo_points (upper : Bool) :
    (stdBisectChildTwo upper).points =
      Function.update (stdEuclideanSimplex 2).points (cond upper 2 1)
        (midpoint ℝ ((stdEuclideanSimplex 2).points 1) ((stdEuclideanSimplex 2).points 2)) := rfl

/-- Both hypotenuse children `stdBisectChildTwo upper` are valid longest-edge bisection steps from
`stdEuclideanSimplex 2`. -/
theorem isBisectionStep_stdBisectChildTwo (upper : Bool) :
    IsBisectionStep (stdEuclideanSimplex 2) (stdBisectChildTwo upper) :=
  stdEuclideanSimplex_two_isLongestEdge_one_two.isBisectionStep upper

/-- The closed hulls of `stdBisectChildTwo false` and `stdBisectChildTwo true` partition the
standard Euclidean $2$-simplex `TauCeti.fullSimplex 2`. -/
theorem union_stdBisectChildTwo_closedSimplex :
    (stdBisectChildTwo false).closedSimplex ∪ (stdBisectChildTwo true).closedSimplex =
      TauCeti.fullSimplex 2 := by
  rw [stdBisectChildTwo_def, stdBisectChildTwo_def,
    closedSimplex_eq_union_bisectChild (stdEuclideanSimplex 2), stdEuclideanSimplex_closedSimplex]

private lemma dist_zero_midpoint_one_two :
    dist ((stdEuclideanSimplex 2).points 0)
      (midpoint ℝ ((stdEuclideanSimplex 2).points 1) ((stdEuclideanSimplex 2).points 2)) =
      Real.sqrt 2 / 2 := by
  rw [stdEuclideanSimplex_points_zero, show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
    show (2 : Fin 3) = (1 : Fin 2).succ from rfl, stdEuclideanSimplex_points_succ,
    stdEuclideanSimplex_points_succ, midpoint_eq_smul_add, invOf_eq_inv, dist_zero_left, norm_smul,
    Real.norm_of_nonneg (by positivity), EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte, Fin.zero_ne_one,
    one_ne_zero, add_zero, zero_add, norm_one]
  norm_num; ring

private lemma dist_two_midpoint_one_two :
    dist ((stdEuclideanSimplex 2).points 2)
      (midpoint ℝ ((stdEuclideanSimplex 2).points 1) ((stdEuclideanSimplex 2).points 2)) =
      Real.sqrt 2 / 2 := by
  have hsub : (stdEuclideanSimplex 2).points 2 -
      midpoint ℝ ((stdEuclideanSimplex 2).points 1) ((stdEuclideanSimplex 2).points 2) =
      (2⁻¹ : ℝ) • ((stdEuclideanSimplex 2).points 2 - (stdEuclideanSimplex 2).points 1) := by
    rw [midpoint_eq_half_smul_add, smul_sub]
    calc (stdEuclideanSimplex 2).points 2 -
          ((2⁻¹ : ℝ) • (stdEuclideanSimplex 2).points 1 +
            (2⁻¹ : ℝ) • (stdEuclideanSimplex 2).points 2)
        = (1 - (2⁻¹ : ℝ)) • (stdEuclideanSimplex 2).points 2 -
            (2⁻¹ : ℝ) • (stdEuclideanSimplex 2).points 1 := by rw [sub_smul, one_smul]; abel
      _ = (2⁻¹ : ℝ) • (stdEuclideanSimplex 2).points 2 -
            (2⁻¹ : ℝ) • (stdEuclideanSimplex 2).points 1 := by norm_num
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm,
    dist_comm, stdEuclideanSimplex_two_dist_one_two]; ring

/-- After one longest-edge bisection of `stdEuclideanSimplex 2`, the child `stdBisectChildTwo
false` (with vertices `(0, 0)`, `(1/2, 1/2)`, `(0, 1)`) has longest edge length `1`. -/
@[simp, grind =] theorem stdBisectChildTwo_false_maxEdgeLength :
    (stdBisectChildTwo false).maxEdgeLength = 1 := by
  have h02 :
      dist ((stdBisectChildTwo false).points 0) ((stdBisectChildTwo false).points 2) = 1 := by
    simpa [stdBisectChildTwo_points] using stdEuclideanSimplex_two_dist_zero_two
  have h01 : dist ((stdBisectChildTwo false).points 0) ((stdBisectChildTwo false).points 1) =
      Real.sqrt 2 / 2 := by
    simpa [stdBisectChildTwo_points] using dist_zero_midpoint_one_two
  have h12 : dist ((stdBisectChildTwo false).points 1) ((stdBisectChildTwo false).points 2) =
      Real.sqrt 2 / 2 := by
    rw [dist_comm]; simpa [stdBisectChildTwo_points] using dist_two_midpoint_one_two
  have hle1 : Real.sqrt 2 / 2 ≤ 1 := by
    have hs2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith
  refine le_antisymm ?_ (h02 ▸ (stdBisectChildTwo false).dist_points_le_maxEdgeLength 0 2)
  exact maxEdgeLength_fin3_le (stdBisectChildTwo false) zero_le_one
    (h01.trans_le hle1) h02.le (h12.trans_le hle1)

/-- In `stdBisectChildTwo false`, the vertical leg `(0, 2)` of length `1` is the unique longest
edge up to orientation. -/
theorem stdBisectChildTwo_false_isLongestEdge_zero_two :
    IsLongestEdge (stdBisectChildTwo false) 0 2 := by
  refine ⟨by decide, ?_⟩
  rw [stdBisectChildTwo_false_maxEdgeLength]
  simpa [stdBisectChildTwo_points] using stdEuclideanSimplex_two_dist_zero_two

/-- Second-generation child obtained by bisecting the longest edge `(0, 2)` of
`stdBisectChildTwo false`, yielding vertices `(0, 1/2)`, `(1/2, 1/2)`, `(0, 1)`. -/
@[expose] noncomputable def stdSecondBisectTwo : Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  bisectChild (stdBisectChildTwo false) (by decide : (0 : Fin 3) ≠ 2) false

/-- Definitional unfolding of `PaperLib.Affine.Simplex.stdSecondBisectTwo`. -/
theorem stdSecondBisectTwo_def :
    stdSecondBisectTwo =
      bisectChild (stdBisectChildTwo false) (by decide : (0 : Fin 3) ≠ 2) false := rfl

/-- Vertex family of `PaperLib.Affine.Simplex.stdSecondBisectTwo`. -/
@[simp, grind =] theorem stdSecondBisectTwo_points :
    stdSecondBisectTwo.points =
      Function.update (stdBisectChildTwo false).points 0
        (midpoint ℝ ((stdBisectChildTwo false).points 0)
          ((stdBisectChildTwo false).points 2)) := rfl

/-- `stdSecondBisectTwo` is a `2`-step iterated longest-edge bisection of
`stdEuclideanSimplex 2`. -/
theorem isIteratedBisection_two_stdSecondBisectTwo :
    IsIteratedBisection 2 (stdEuclideanSimplex 2) stdSecondBisectTwo :=
  .succ (isBisectionStep_stdBisectChildTwo false).isIteratedBisection
    (stdBisectChildTwo_false_isLongestEdge_zero_two.isBisectionStep false)

/-- After a full $2$-step Kearfott block on `stdEuclideanSimplex 2`, `stdSecondBisectTwo` has
longest edge length $\sqrt{2} / 2$. -/
@[simp, grind =] theorem stdSecondBisectTwo_maxEdgeLength :
    stdSecondBisectTwo.maxEdgeLength = Real.sqrt 2 / 2 := by
  have hp0 : stdSecondBisectTwo.points 0 = EuclideanSpace.single 1 (2⁻¹ : ℝ) := by
    rw [stdSecondBisectTwo_points, Function.update_self, stdBisectChildTwo_points,
      Bool.cond_false, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), stdEuclideanSimplex_points_zero,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl, stdEuclideanSimplex_points_succ,
      midpoint_eq_smul_add, invOf_eq_inv, zero_add]
    ext k; simp [PiLp.single_apply]
  have hp1 : stdSecondBisectTwo.points 1 =
      (2⁻¹ : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) := by
    rw [stdSecondBisectTwo_points, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      stdBisectChildTwo_points, Bool.cond_false, Function.update_self,
      show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
      stdEuclideanSimplex_points_succ, stdEuclideanSimplex_points_succ,
      midpoint_eq_smul_add, invOf_eq_inv]
  have hp2 : stdSecondBisectTwo.points 2 = EuclideanSpace.single 1 (1 : ℝ) := by
    rw [stdSecondBisectTwo_points, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
      stdBisectChildTwo_points, Bool.cond_false,
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl, stdEuclideanSimplex_points_succ]
  have h12 : dist (stdSecondBisectTwo.points 1) (stdSecondBisectTwo.points 2) =
      Real.sqrt 2 / 2 := by
    rw [dist_comm]
    simpa [stdSecondBisectTwo_points, stdBisectChildTwo_points] using dist_two_midpoint_one_two
  have h01 : dist (stdSecondBisectTwo.points 0) (stdSecondBisectTwo.points 1) = 1 / 2 := by
    have hdiff : stdSecondBisectTwo.points 0 - stdSecondBisectTwo.points 1 =
        -(EuclideanSpace.single 0 (2⁻¹ : ℝ)) := by
      rw [hp0, hp1]; ext k; simp [PiLp.single_apply]
    rw [dist_eq_norm, hdiff, norm_neg, PiLp.norm_single, Real.norm_eq_abs]; norm_num
  have h02 : dist (stdSecondBisectTwo.points 0) (stdSecondBisectTwo.points 2) = 1 / 2 := by
    have hdiff : stdSecondBisectTwo.points 0 - stdSecondBisectTwo.points 2 =
        -(EuclideanSpace.single 1 (2⁻¹ : ℝ)) := by
      rw [hp0, hp2]; ext k
      simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.single_apply]; split_ifs <;> ring
    rw [dist_eq_norm, hdiff, norm_neg, PiLp.norm_single, Real.norm_eq_abs]; norm_num
  have hhalf_le : (1 / 2 : ℝ) ≤ Real.sqrt 2 / 2 := by
    have h1le : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  refine le_antisymm ?_ (h12 ▸ stdSecondBisectTwo.dist_points_le_maxEdgeLength 1 2)
  exact maxEdgeLength_fin3_le stdSecondBisectTwo (by positivity)
    (h01.trans_le hhalf_le) (h02.trans_le hhalf_le) h12.le

/-- Concrete planar instantiation of Kearfott's bound after `p = 2` bisections of
`stdEuclideanSimplex 2`: $\mathrm{maxEdgeLength}(\mathrm{stdSecondBisectTwo}) \le
(\sqrt{3} / 2) \sqrt{2}$. -/
theorem stdSecondBisectTwo_maxEdgeLength_le_kearfott :
    stdSecondBisectTwo.maxEdgeLength ≤ (Real.sqrt 3 / 2) * Real.sqrt 2 := by
  simpa [stdEuclideanSimplex_two_maxEdgeLength] using
    maxEdgeLength_le_kearfott isIteratedBisection_two_stdSecondBisectTwo

end PlanarWitness

end PaperLib.Affine.Simplex
