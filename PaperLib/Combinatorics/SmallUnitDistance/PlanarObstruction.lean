module

public import PaperLib.Combinatorics.SmallUnitDistance.Basic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Geometry.Euclidean.Basic

/-!
# Planar Forbidden Subgraphs, 3D Realizations, and Reiman's $K_{2,t}$-Free Bound

This module develops the metric obstructions, forbidden-subgraph hierarchy ($K_4$, $K_{2,3}$,
$W_5$), three-dimensional separation realizations in `ℝ³`, and Reiman's quadratic cherry and
Kővári--Sós--Turán upper bounds for two-dimensional real inner product spaces
(`Module.rank ℝ E = 2`) and finite simple graphs.

## Main declarations

- `SimpleGraph.eq_of_unit_dist_two_centers`, `SimpleGraph.ncard_common_unit_sphere_le_two`,
  `SimpleGraph.eq_or_dist_eq_sqrt_three_of_shared_unit_base`,
  `SimpleGraph.dist_ne_one_of_shared_unit_base`, `SimpleGraph.not_exists_unit_five_wheel_points`
- `SimpleGraph.wheelFiveGraph`, `SimpleGraph.triangularDipyramidGraph`,
  `SimpleGraph.triangularDipyramidStrictEmbeddingFinThree`,
  `SimpleGraph.triangularDipyramidEmbeddingFinThree`, `SimpleGraph.wheelFiveStrictEmbeddingFinThree`
- `SimpleGraph.IsUnitDistRealizable.cliqueFree_four`,
  `SimpleGraph.IsUnitDistRealizable.completeBipartiteGraph_two_three_free`,
  `SimpleGraph.IsUnitDistRealizable.wheelFiveGraph_free`,
  `SimpleGraph.cliqueFree_four_wheelFiveGraph`,
  `SimpleGraph.completeBipartiteGraph_two_three_free_wheelFiveGraph`,
  `SimpleGraph.not_isUnitDistRealizable_wheelFiveGraph`
- `SimpleGraph.completeBipartiteGraph_two_free_iff`,
  `SimpleGraph.completeBipartiteGraph_two_free_iff_ncard_commonNeighbors`,
  `SimpleGraph.sum_degree_mul_sub_one_le_of_k2t_free`,
  `SimpleGraph.two_mul_card_edgeFinset_mul_sub_le_of_k2t_free`,
  `SimpleGraph.card_edgeFinset_le_reiman_of_k2t_free`,
  `SimpleGraph.extremalNumber_completeBipartiteGraph_two_le_reiman`,
  `SimpleGraph.maxUnitDistances_le_extremalNumber_k23`, `SimpleGraph.maxUnitDistances_le_reiman`,
  `SimpleGraph.reiman_three_le_asymp`, `SimpleGraph.planarMaxUnitDistances_le_reiman`

## Source correspondence

- `subsec:sud-planar-obstructions`: planar metric obstructions, forbidden unit-distance subgraphs,
  three-dimensional separation realizations, and Reiman's $K_{2,t}$-free extremal bound.
- `lem:sud-planar-circle-diamond`: `SimpleGraph.eq_of_unit_dist_two_centers`,
  `SimpleGraph.ncard_common_unit_sphere_le_two`, `SimpleGraph.add_eq_of_unit_neighbors`,
  `SimpleGraph.eq_or_dist_eq_sqrt_three_of_shared_unit_base`,
  `SimpleGraph.dist_ne_one_of_shared_unit_base`, `SimpleGraph.not_exists_unit_five_wheel_points`.
- `def:sud-wheel-five`: `SimpleGraph.wheelFiveGraph`, `SimpleGraph.wheelFiveGraph_def`,
  `SimpleGraph.wheelFiveGraph_adj`, `SimpleGraph.card_edgeFinset_wheelFiveGraph`,
  `SimpleGraph.natCard_edgeSet_wheelFiveGraph`, `SimpleGraph.degree_wheelFiveGraph_zero`,
  `SimpleGraph.degree_wheelFiveGraph_of_ne_zero`.
- `thm:sud-planar-forbidden-subgraphs`: `SimpleGraph.IsUnitDistRealizable.cliqueFree_four`,
  `SimpleGraph.IsUnitDistRealizable.cliqueFree_four_plane`,
  `SimpleGraph.IsUnitDistRealizable.completeBipartiteGraph_two_three_free`,
  `SimpleGraph.IsUnitDistRealizable.completeBipartiteGraph_two_three_free_plane`,
  `SimpleGraph.IsUnitDistRealizable.wheelFiveGraph_free`,
  `SimpleGraph.IsUnitDistRealizable.wheelFiveGraph_free_plane`,
  `SimpleGraph.cliqueFree_four_wheelFiveGraph`,
  `SimpleGraph.completeBipartiteGraph_two_three_free_wheelFiveGraph`,
  `SimpleGraph.not_isUnitDistRealizable_wheelFiveGraph`,
  `SimpleGraph.not_isUnitDistRealizable_wheelFiveGraph_plane`,
  `SimpleGraph.triangularDipyramidGraph`, `SimpleGraph.triangularDipyramidGraph_def`,
  `SimpleGraph.triangularDipyramidGraph_adj`,
  `SimpleGraph.card_edgeFinset_triangularDipyramidGraph`,
  `SimpleGraph.natCard_edgeSet_triangularDipyramidGraph`,
  `SimpleGraph.triangularDipyramidStrictEmbeddingFinThree`,
  `SimpleGraph.triangularDipyramidEmbeddingFinThree`,
  `SimpleGraph.triangularDipyramidEmbeddingFinThree_def`,
  `SimpleGraph.triangularDipyramidEmbeddingFinThree_p`,
  `SimpleGraph.isStrictUnitDistRealizable_triangularDipyramidGraph_fin_three`,
  `SimpleGraph.isUnitDistRealizable_triangularDipyramidGraph_fin_three`,
  `SimpleGraph.isStrictUnitDistRealizable_top_fin_four_fin_three`,
  `SimpleGraph.isUnitDistRealizable_completeBipartiteGraph_two_three_fin_three`,
  `SimpleGraph.euclideanMaxUnitDistances_three_four`,
  `SimpleGraph.nine_le_euclideanMaxUnitDistances_three_five`,
  `SimpleGraph.wheelFiveStrictEmbeddingFinThree`,
  `SimpleGraph.isStrictUnitDistRealizable_wheelFiveGraph_fin_three`,
  `SimpleGraph.isUnitDistRealizable_wheelFiveGraph_fin_three`.
- `thm:sud-reiman-kovari-sos-turan`: `SimpleGraph.completeBipartiteGraph_two_free_iff`,
  `SimpleGraph.completeBipartiteGraph_two_free_iff_ncard_commonNeighbors`,
  `SimpleGraph.sum_degree_mul_sub_one_le_of_k2t_free`,
  `SimpleGraph.two_mul_card_edgeFinset_mul_sub_le_of_k2t_free`,
  `SimpleGraph.card_edgeFinset_le_reiman_of_k2t_free`,
  `SimpleGraph.extremalNumber_completeBipartiteGraph_two_le_reiman`,
  `SimpleGraph.extremalNumber_completeBipartiteGraph_two_le_floor_reiman`,
  `SimpleGraph.maxUnitDistances_le_extremalNumber_k23`, `SimpleGraph.maxUnitDistances_le_reiman`,
  `SimpleGraph.reiman_three_le_asymp`, `SimpleGraph.planarMaxUnitDistances_le_reiman`,
  `SimpleGraph.planarMaxUnitDistances_le_floor_reiman`.
-/

public section

namespace SimpleGraph

/-! ### Planar unit-circle intersections, shared-base triangles, and 5-wheel obstruction -/

section PlanarMetricObstructions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def linearIsometryEquivFinTwo (hdim : Module.rank ℝ E = 2) :
    E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := by
  have hfin : Module.Finite ℝ E := Module.finite_of_rank_eq_nat (n := 2) hdim
  have hfr : Module.finrank ℝ E = 2 := Module.finrank_eq_of_rank_eq (n := 2) hdim
  exact ((stdOrthonormalBasis ℝ E).reindex (finCongr hfr)).repr

private theorem rank_euclideanSpace_fin_two :
    Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
  rw [← Module.finrank_eq_rank ℝ (EuclideanSpace ℝ (Fin 2)), finrank_euclideanSpace_fin]
  rfl

/-- In any two-dimensional real inner product space `E` (`Module.rank ℝ E = 2`), two distinct
centers `c₁ ≠ c₂` have at most two common unit-distance neighbors: among any three points `p₁, p₂,
p₃` at distance `1` from both `c₁` and `c₂`, at least two coincide. -/
theorem eq_of_unit_dist_two_centers (hdim : Module.rank ℝ E = 2) {c₁ c₂ p₁ p₂ p₃ : E}
    (hc : c₁ ≠ c₂) (h11 : Dist.dist p₁ c₁ = 1) (h12 : Dist.dist p₁ c₂ = 1)
    (h21 : Dist.dist p₂ c₁ = 1) (h22 : Dist.dist p₂ c₂ = 1)
    (h31 : Dist.dist p₃ c₁ = 1) (h32 : Dist.dist p₃ c₂ = 1) :
    p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃ := by
  by_cases hp : p₁ = p₂
  · exact Or.inl hp
  · have hfin : FiniteDimensional ℝ E := Module.finite_of_rank_eq_nat (n := 2) hdim
    have hfr : Module.finrank ℝ E = 2 := Module.finrank_eq_of_rank_eq (n := 2) hdim
    rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hfr hc hp
      h11 h21 h31 h12 h22 h32 with h31' | h32'
    · exact Or.inr (Or.inl h31'.symm)
    · exact Or.inr (Or.inr h32'.symm)

/-- In any two-dimensional real inner product space `E` (`Module.rank ℝ E = 2`), the intersection
of the two unit circles centered at distinct points `c₁ ≠ c₂` has `Set.ncard` at most `2`. -/
theorem ncard_common_unit_sphere_le_two (hdim : Module.rank ℝ E = 2) {c₁ c₂ : E}
    (hc : c₁ ≠ c₂) :
    {p : E | Dist.dist p c₁ = 1 ∧ Dist.dist p c₂ = 1}.ncard ≤ 2 := by
  let S : Set E := {p : E | Dist.dist p c₁ = 1 ∧ Dist.dist p c₂ = 1}
  by_cases hsub : S.Subsingleton
  · rcases hsub.eq_empty_or_singleton with hS | ⟨x, hS⟩
    · change S.ncard ≤ 2; rw [hS]; simp
    · change S.ncard ≤ 2; rw [hS]; simp
  · obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Set.not_subsingleton_iff.mp hsub
    have hsub2 : S ⊆ {p₁, p₂} := fun p₃ hp₃ ↦ by
      rcases eq_of_unit_dist_two_centers hdim hc hp₁.1 hp₁.2 hp₂.1 hp₂.2 hp₃.1 hp₃.2 with
        h | h | h
      · exact absurd h hp₁₂
      · exact Set.mem_insert_iff.mpr (Or.inl h.symm)
      · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h.symm))
    exact (Set.ncard_le_ncard hsub2).trans ((Set.ncard_insert_le p₁ {p₂}).trans (by simp))

private lemma sq_add_sq_eq_zero_iff {a b : ℝ} : a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h ↦ ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩,
   fun ⟨ha, hb⟩ ↦ by rw [ha, hb]; norm_num⟩

private theorem add_eq_of_unit_neighbors_plane {x y z : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hyx : ‖y - x‖ = 1) (hzx : ‖z - x‖ = 1) (hyz : y ≠ z) :
    y + z = x := by
  set x0 := x 0; set x1 := x 1; set y0 := y 0; set y1 := y 1; set z0 := z 0; set z1 := z 1
  have norm_plane : ∀ {v : EuclideanSpace ℝ (Fin 2)}, ‖v‖ = 1 → v 0 ^ 2 + v 1 ^ 2 = 1 :=
    fun {v} hv ↦ by
      have h := congrArg (· ^ 2) hv
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
  have hx2 : x0 ^ 2 + x1 ^ 2 = 1 := norm_plane hx
  have hy2 : y0 ^ 2 + y1 ^ 2 = 1 := norm_plane hy
  have hz2 : z0 ^ 2 + z1 ^ 2 = 1 := norm_plane hz
  have hyx2 : (y0 - x0) ^ 2 + (y1 - x1) ^ 2 = 1 := norm_plane hyx
  have hzx2 : (z0 - x0) ^ 2 + (z1 - x1) ^ 2 = 1 := norm_plane hzx
  have hdot1 : x0 * (y0 - z0) + x1 * (y1 - z1) = 0 := by linarith
  have hdot2 : x0 * (y0 + z0 - x0) + x1 * (y1 + z1 - x1) = 0 := by linarith
  have hdot3 : (y0 - z0) * (y0 + z0 - x0) + (y1 - z1) * (y1 + z1 - x1) = 0 := by linarith
  have hd_pos : (y0 - z0) ^ 2 + (y1 - z1) ^ 2 ≠ 0 := by
    rw [ne_eq, sq_add_sq_eq_zero_iff]; rintro ⟨h0, h1⟩
    apply hyz; ext i; fin_cases i
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
  have hprod : ((y0 - z0) ^ 2 + (y1 - z1) ^ 2) *
      ((y0 + z0 - x0) ^ 2 + (y1 + z1 - x1) ^ 2) = 0 := by
    have hgram : (x0 ^ 2 + x1 ^ 2) *
        ((y0 - z0) ^ 2 + (y1 - z1) ^ 2) * ((y0 + z0 - x0) ^ 2 + (y1 + z1 - x1) ^ 2) =
        (x0 * (y0 - z0) + x1 * (y1 - z1)) ^ 2 * ((y0 + z0 - x0) ^ 2 + (y1 + z1 - x1) ^ 2) +
        (x0 * (y0 + z0 - x0) + x1 * (y1 + z1 - x1)) ^ 2 * ((y0 - z0) ^ 2 + (y1 - z1) ^ 2) +
        (x0 ^ 2 + x1 ^ 2) *
          ((y0 - z0) * (y0 + z0 - x0) + (y1 - z1) * (y1 + z1 - x1)) ^ 2 -
        2 * (x0 * (y0 - z0) + x1 * (y1 - z1)) * (x0 * (y0 + z0 - x0) + x1 * (y1 + z1 - x1)) *
          ((y0 - z0) * (y0 + z0 - x0) + (y1 - z1) * (y1 + z1 - x1)) := by ring
    rw [hx2, one_mul, hdot1, hdot2, hdot3] at hgram; linarith
  rcases sq_add_sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod).resolve_left hd_pos) with ⟨hq0, hq1⟩
  ext i; fin_cases i
  · exact sub_eq_zero.mp hq0
  · exact sub_eq_zero.mp hq1

/-- In a two-dimensional real inner product space `E` (`Module.rank ℝ E = 2`), if `y ≠ z` are
distinct unit vectors at unit distance from a unit vector `x`, then `y + z = x`. -/
theorem add_eq_of_unit_neighbors (hdim : Module.rank ℝ E = 2) {x y z : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hyx : ‖y - x‖ = 1) (hzx : ‖z - x‖ = 1) (hyz : y ≠ z) :
    y + z = x := by
  let φ := linearIsometryEquivFinTwo hdim
  apply φ.injective; rw [map_add]
  refine add_eq_of_unit_neighbors_plane ?_ ?_ ?_ ?_ ?_ (fun h ↦ hyz (φ.injective h))
  · rw [LinearIsometryEquiv.norm_map, hx]
  · rw [LinearIsometryEquiv.norm_map, hy]
  · rw [LinearIsometryEquiv.norm_map, hz]
  · rw [← map_sub, LinearIsometryEquiv.norm_map, hyx]
  · rw [← map_sub, LinearIsometryEquiv.norm_map, hzx]

/-- Opposite-apex rigidity of two unit equilateral triangles sharing a unit base `[a, b]` in a
two-dimensional real inner product space `E`: either `c = d` or `dist c d = √3`. -/
theorem eq_or_dist_eq_sqrt_three_of_shared_unit_base (hdim : Module.rank ℝ E = 2)
    {a b c d : E} (hab : Dist.dist a b = 1) (hac : Dist.dist a c = 1) (hbc : Dist.dist b c = 1)
    (had : Dist.dist a d = 1) (hbd : Dist.dist b d = 1) :
    c = d ∨ Dist.dist c d = Real.sqrt 3 := by
  by_cases hcd : c = d
  · exact Or.inl hcd
  · right
    have hu : ‖b - a‖ = 1 := by rwa [← _root_.dist_eq_norm']
    have hv : ‖c - a‖ = 1 := by rwa [← _root_.dist_eq_norm']
    have hw : ‖d - a‖ = 1 := by rwa [← _root_.dist_eq_norm']
    have hvu : ‖(c - a) - (b - a)‖ = 1 := by
      rw [sub_sub_sub_cancel_right, ← _root_.dist_eq_norm', hbc]
    have hwu : ‖(d - a) - (b - a)‖ = 1 := by
      rw [sub_sub_sub_cancel_right, ← _root_.dist_eq_norm', hbd]
    have hsum : (c - a) + (d - a) = b - a :=
      add_eq_of_unit_neighbors hdim hu hv hw hvu hwu (fun h ↦ hcd (sub_left_injective h))
    have hpar := parallelogram_law_with_norm ℝ (c - a) (d - a)
    have hsq : ‖c - d‖ ^ 2 = 3 := by
      have hsub : (c - a) - (d - a) = c - d := sub_sub_sub_cancel_right c d a
      rw [hsum, hsub, hu, hv, hw] at hpar; nlinarith
    rw [_root_.dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (c - d)), hsq]

/-- Distinct apexes `c ≠ d` of two unit equilateral triangles sharing a unit base `[a, b]` in a
two-dimensional real inner product space cannot lie at unit distance. -/
theorem dist_ne_one_of_shared_unit_base (hdim : Module.rank ℝ E = 2)
    {a b c d : E} (hcd : c ≠ d) (hab : Dist.dist a b = 1) (hac : Dist.dist a c = 1)
    (hbc : Dist.dist b c = 1) (had : Dist.dist a d = 1) (hbd : Dist.dist b d = 1) :
    Dist.dist c d ≠ 1 := by
  have hd :=
    (eq_or_dist_eq_sqrt_three_of_shared_unit_base hdim hab hac hbc had hbd).resolve_left hcd
  rw [hd]; intro h1
  have hsq : (Real.sqrt 3) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h1
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- Unit-circle $5$-walk obstruction in a two-dimensional real inner product space `E`: there do
not exist a hub `v₀ : E` and five pairwise distinct points `u : Fin 5 → E` on the unit circle
around `v₀` with consecutive cyclic distances equal to `1`. -/
theorem not_exists_unit_five_wheel_points (hdim : Module.rank ℝ E = 2) :
    ¬ ∃ (v₀ : E) (u : Fin 5 → E), Function.Injective u ∧
      (∀ i : Fin 5, Dist.dist (u i) v₀ = 1) ∧
      (∀ i : Fin 5, Dist.dist (u ⟨(i.val + 1) % 5, by omega⟩) (u i) = 1) := by
  rintro ⟨v₀, u, hinj, hhub, hrim⟩
  let x : Fin 5 → E := fun i ↦ u i - v₀
  have hx_norm : ∀ i : Fin 5, ‖x i‖ = 1 := fun i ↦ by rw [← _root_.dist_eq_norm]; exact hhub i
  have hx_inj : Function.Injective x := fun i j hij ↦ hinj (sub_left_injective hij)
  have hstep : ∀ i : Fin 5, ‖x ⟨(i.val + 1) % 5, by omega⟩ - x i‖ = 1 := fun i ↦ by
    dsimp only [x]; rw [sub_sub_sub_cancel_right, ← _root_.dist_eq_norm]; exact hrim i
  have heq1 : x 0 + x 2 = x 1 :=
    add_eq_of_unit_neighbors hdim (hx_norm 1) (hx_norm 0) (hx_norm 2)
      (by rw [norm_sub_rev]; exact hstep 0) (hstep 1) (fun h ↦ by have := hx_inj h; omega)
  have heq2 : x 1 + x 3 = x 2 :=
    add_eq_of_unit_neighbors hdim (hx_norm 2) (hx_norm 1) (hx_norm 3)
      (by rw [norm_sub_rev]; exact hstep 1) (hstep 2) (fun h ↦ by have := hx_inj h; omega)
  have heq3 : x 2 + x 4 = x 3 :=
    add_eq_of_unit_neighbors hdim (hx_norm 3) (hx_norm 2) (hx_norm 4)
      (by rw [norm_sub_rev]; exact hstep 2) (hstep 3) (fun h ↦ by have := hx_inj h; omega)
  have heq4 : x 3 + x 0 = x 4 :=
    add_eq_of_unit_neighbors hdim (hx_norm 4) (hx_norm 3) (hx_norm 0)
      (by rw [norm_sub_rev]; exact hstep 3) (hstep 4) (fun h ↦ by have := hx_inj h; omega)
  have hx2 : x 2 = x 1 - x 0 := eq_sub_of_add_eq' heq1
  have hx3 : x 3 = -x 0 := by have h := eq_sub_of_add_eq' heq2; rw [hx2] at h; rw [h]; abel
  have hx4 : x 4 = -x 1 := by have h := eq_sub_of_add_eq' heq3; rw [hx3, hx2] at h; rw [h]; abel
  have hx1_zero : x 1 = 0 := by
    have h := heq4; rw [hx3, hx4, neg_add_cancel] at h; exact neg_eq_zero.mp h.symm
  have h1 : ‖x 1‖ = 1 := hx_norm 1
  rw [hx1_zero, norm_zero] at h1; norm_num at h1

end PlanarMetricObstructions

/-! ### The 5-spoked wheel graph $W_5$ and the triangular dipyramid $K_5 \setminus \{e\}$ -/

/-- The $5$-spoked wheel graph $W_5$ on `Fin 6`, with hub `0` adjacent to all five rim vertices
`1, 2, 3, 4, 5` and rim cycle `1 - 2 - 3 - 4 - 5 - 1`. -/
@[expose] def wheelFiveGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
      (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 5)
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Definitional expansion of `SimpleGraph.wheelFiveGraph`. -/
theorem wheelFiveGraph_def :
    wheelFiveGraph = SimpleGraph.mk
      (fun u v : Fin 6 ↦
        (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
          (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
          (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
          (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 5))
      ⟨fun u v h ↦ by revert u v h; decide⟩ ⟨fun u h ↦ by revert u h; decide⟩ := rfl

/-- Adjacency characterization in the $5$-spoked wheel graph `SimpleGraph.wheelFiveGraph`. -/
@[simp, grind =]
theorem wheelFiveGraph_adj {u v : Fin 6} :
    wheelFiveGraph.Adj u v ↔
      (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
        (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
        (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 5) := Iff.rfl

/-- Decidable adjacency instance on `SimpleGraph.wheelFiveGraph`. -/
instance instDecidableRelWheelFiveGraphAdj : DecidableRel wheelFiveGraph.Adj := fun u v ↦ by
  rw [wheelFiveGraph_adj]; infer_instance

/-- The $5$-spoked wheel graph $W_5$ has `10` edges. -/
@[simp, grind =]
theorem card_edgeFinset_wheelFiveGraph : wheelFiveGraph.edgeFinset.card = 10 := by decide

/-- `Nat.card` of the edge set of $W_5$ equals `10`. -/
theorem natCard_edgeSet_wheelFiveGraph : Nat.card wheelFiveGraph.edgeSet = 10 := by
  rw [Nat.card_eq_fintype_card, wheelFiveGraph.card_edgeSet, card_edgeFinset_wheelFiveGraph]

/-- The hub vertex `0` of $W_5$ has degree `5`. -/
@[simp, grind =]
theorem degree_wheelFiveGraph_zero : wheelFiveGraph.degree 0 = 5 := by decide

/-- Every rim vertex `v ≠ 0` of $W_5$ has degree `3`. -/
theorem degree_wheelFiveGraph_of_ne_zero {v : Fin 6} (hv : v ≠ 0) :
    wheelFiveGraph.degree v = 3 := by revert v hv; decide

/-- The $9$-edge triangular dipyramid graph $K_5 \setminus \{\{3, 4\}\}$ on `Fin 5`, in which all
pairs of distinct vertices except `{3, 4}` are adjacent. -/
@[expose] def triangularDipyramidGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ¬ ((u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.triangularDipyramidGraph`. -/
theorem triangularDipyramidGraph_def :
    triangularDipyramidGraph = SimpleGraph.mk
      (fun u v : Fin 5 ↦ u ≠ v ∧ ¬ ((u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)))
      ⟨fun u v h ↦ by revert u v h; decide⟩ ⟨fun _ h ↦ h.1 rfl⟩ := rfl

/-- Adjacency characterization in `SimpleGraph.triangularDipyramidGraph`. -/
@[simp, grind =]
theorem triangularDipyramidGraph_adj {u v : Fin 5} :
    triangularDipyramidGraph.Adj u v ↔
      u ≠ v ∧ ¬ ((u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)) := Iff.rfl

/-- Decidable adjacency instance on `SimpleGraph.triangularDipyramidGraph`. -/
instance instDecidableRelTriangularDipyramidGraphAdj :
    DecidableRel triangularDipyramidGraph.Adj := fun u v ↦ by
  rw [triangularDipyramidGraph_adj]; infer_instance

/-- The triangular dipyramid graph on `Fin 5` has `9` edges. -/
@[simp, grind =]
theorem card_edgeFinset_triangularDipyramidGraph :
    triangularDipyramidGraph.edgeFinset.card = 9 := by decide

/-- `Nat.card` of the edge set of `triangularDipyramidGraph` equals `9`. -/
theorem natCard_edgeSet_triangularDipyramidGraph :
    Nat.card triangularDipyramidGraph.edgeSet = 9 := by
  rw [Nat.card_eq_fintype_card, triangularDipyramidGraph.card_edgeSet,
    card_edgeFinset_triangularDipyramidGraph]

/-! ### Planar forbidden subgraphs ($K_4$, $K_{2,3}$, $W_5$) and $W_5$ separation -/

section PlanarForbiddenSubgraphs

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : SimpleGraph V}

/-- Every simple graph unit-distance realizable in a two-dimensional real inner product space `E`
(`Module.rank ℝ E = 2`) is $K_4$-free (`G.CliqueFree 4`). -/
theorem IsUnitDistRealizable.cliqueFree_four (hdim : Module.rank ℝ E = 2)
    (hG : G.IsUnitDistRealizable E) : G.CliqueFree 4 := by
  rw [cliqueFree_iff_isEmpty_copy_top_fin]; refine ⟨fun f ↦ ?_⟩
  obtain ⟨U⟩ := isUnitDistRealizable_iff.mp hG
  let q : Fin 4 ↪ E := f.toEmbedding.trans U.p
  have hadj : ∀ (i j : Fin 4), i ≠ j → Dist.dist (q i) (q j) = 1 := fun i j hij ↦
    U.unit_dist (f.toHom.map_adj (by simpa using hij))
  exact dist_ne_one_of_shared_unit_base hdim
    (fun h23 ↦ (by decide : (2 : Fin 4) ≠ 3) (q.injective h23))
    (hadj 0 1 (by decide)) (hadj 0 2 (by decide)) (hadj 1 2 (by decide))
    (hadj 0 3 (by decide)) (hadj 1 3 (by decide)) (hadj 2 3 (by decide))

/-- Specialization of `IsUnitDistRealizable.cliqueFree_four` to `EuclideanSpace ℝ (Fin 2)`. -/
theorem IsUnitDistRealizable.cliqueFree_four_plane
    (hG : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2))) : G.CliqueFree 4 :=
  hG.cliqueFree_four rank_euclideanSpace_fin_two

/-- Every simple graph unit-distance realizable in a two-dimensional real inner product space `E`
(`Module.rank ℝ E = 2`) is $K_{2,3}$-free. -/
theorem IsUnitDistRealizable.completeBipartiteGraph_two_three_free
    (hdim : Module.rank ℝ E = 2) (hG : G.IsUnitDistRealizable E) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Free G := by
  rintro ⟨f⟩; obtain ⟨U⟩ := isUnitDistRealizable_iff.mp hG
  let q : Fin 2 ⊕ Fin 3 ↪ E := f.toEmbedding.trans U.p
  have hb : ∀ (i : Fin 2) (j : Fin 3), Dist.dist (q (.inr j)) (q (.inl i)) = 1 := fun i j ↦
    U.unit_dist (f.toHom.map_adj (by simp))
  have hc : q (.inl 0) ≠ q (.inl 1) :=
    fun h ↦ (by decide : (Sum.inl 0 : Fin 2 ⊕ Fin 3) ≠ Sum.inl 1) (q.injective h)
  rcases eq_of_unit_dist_two_centers hdim hc
    (hb 0 0) (hb 1 0) (hb 0 1) (hb 1 1) (hb 0 2) (hb 1 2) with h | h | h
  · exact (by decide : (Sum.inr 0 : Fin 2 ⊕ Fin 3) ≠ Sum.inr 1) (q.injective h)
  · exact (by decide : (Sum.inr 0 : Fin 2 ⊕ Fin 3) ≠ Sum.inr 2) (q.injective h)
  · exact (by decide : (Sum.inr 1 : Fin 2 ⊕ Fin 3) ≠ Sum.inr 2) (q.injective h)

/-- Specialization of `IsUnitDistRealizable.completeBipartiteGraph_two_three_free` to
`EuclideanSpace ℝ (Fin 2)`. -/
theorem IsUnitDistRealizable.completeBipartiteGraph_two_three_free_plane
    (hG : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2))) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Free G :=
  hG.completeBipartiteGraph_two_three_free rank_euclideanSpace_fin_two

/-- Every simple graph unit-distance realizable in a two-dimensional real inner product space `E`
(`Module.rank ℝ E = 2`) is $W_5$-free. -/
theorem IsUnitDistRealizable.wheelFiveGraph_free
    (hdim : Module.rank ℝ E = 2) (hG : G.IsUnitDistRealizable E) :
    wheelFiveGraph.Free G := by
  rintro ⟨f⟩; obtain ⟨U⟩ := isUnitDistRealizable_iff.mp hG
  let q : Fin 6 ↪ E := f.toEmbedding.trans U.p
  let rim : Fin 5 → Fin 6 := Fin.succ
  have hrim_inj : Function.Injective rim := Fin.succ_injective 5
  refine not_exists_unit_five_wheel_points hdim ⟨q 0, q ∘ rim, q.injective.comp hrim_inj, ?_, ?_⟩
  · intro i
    exact U.unit_dist (f.toHom.map_adj (by fin_cases i <;> decide))
  · intro i
    exact U.unit_dist (f.toHom.map_adj (by fin_cases i <;> decide))

/-- Specialization of `IsUnitDistRealizable.wheelFiveGraph_free` to `EuclideanSpace ℝ (Fin 2)`. -/
theorem IsUnitDistRealizable.wheelFiveGraph_free_plane
    (hG : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2))) :
    wheelFiveGraph.Free G :=
  hG.wheelFiveGraph_free rank_euclideanSpace_fin_two

/-- The $5$-spoked wheel graph $W_5$ is $K_4$-free. -/
theorem cliqueFree_four_wheelFiveGraph : wheelFiveGraph.CliqueFree 4 := by
  rw [← cliqueFinset_eq_empty_iff]; decide

/-- The $5$-spoked wheel graph $W_5$ is $K_{2,3}$-free. -/
theorem completeBipartiteGraph_two_three_free_wheelFiveGraph :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Free wheelFiveGraph := by
  rintro ⟨f⟩
  have hcard : ∀ ⦃u v : Fin 6⦄, u ≠ v →
      (wheelFiveGraph.neighborFinset u ∩ wheelFiveGraph.neighborFinset v).card ≤ 2 := by decide
  have hu_ne : f (.inl 0) ≠ f (.inl 1) :=
    fun h ↦ (by decide : (Sum.inl 0 : Fin 2 ⊕ Fin 3) ≠ Sum.inl 1) (f.injective h)
  let R : Finset (Fin 6) :=
    Finset.univ.map ⟨fun j : Fin 3 ↦ f (.inr j), fun _ _ h ↦ Sum.inr_injective (f.injective h)⟩
  have hR_sub : R ⊆
      wheelFiveGraph.neighborFinset (f (.inl 0)) ∩
        wheelFiveGraph.neighborFinset (f (.inl 1)) := by
    intro w hw; rcases Finset.mem_map.mp hw with ⟨j, _, rfl⟩
    rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
    exact ⟨f.toHom.map_adj (by simp), f.toHom.map_adj (by simp)⟩
  have hle : R.card ≤ 2 := (Finset.card_le_card hR_sub).trans (hcard hu_ne)
  simp [R] at hle

/-- Although $W_5$ is both $K_4$-free and $K_{2,3}$-free, it is not unit-distance realizable in any
two-dimensional real inner product space `E` (`Module.rank ℝ E = 2`). -/
theorem not_isUnitDistRealizable_wheelFiveGraph (hdim : Module.rank ℝ E = 2) :
    ¬ wheelFiveGraph.IsUnitDistRealizable E :=
  fun hW ↦ hW.wheelFiveGraph_free hdim IsContained.rfl

/-- $W_5$ is not unit-distance realizable in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isUnitDistRealizable_wheelFiveGraph_plane :
    ¬ wheelFiveGraph.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2)) :=
  not_isUnitDistRealizable_wheelFiveGraph rank_euclideanSpace_fin_two

end PlanarForbiddenSubgraphs

/-! ### Three-dimensional realizations of $K_4$, $K_{2,3}$, $K_5 \setminus \{e\}$, and $W_5$ -/

section ThreeDimensionalRealizations

private noncomputable def dipyramidCoords : Fin 5 → Fin 3 → ℝ
  | 0 => ![0, 0, 0]
  | 1 => ![1, 0, 0]
  | 2 => ![1 / 2, Real.sqrt 3 / 2, 0]
  | 3 => ![1 / 2, Real.sqrt 3 / 6, Real.sqrt 6 / 3]
  | 4 => ![1 / 2, Real.sqrt 3 / 6, -Real.sqrt 6 / 3]

private noncomputable def dipyramidPoint (i : Fin 5) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (dipyramidCoords i)

private lemma dist_sq_dipyramidPoint {i j : Fin 5} (hij : i ≠ j) :
    Dist.dist (dipyramidPoint i) (dipyramidPoint j) ^ 2 =
      if triangularDipyramidGraph.Adj i j then 1 else 8 / 3 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [_root_.dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [dipyramidPoint, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, add_assoc]
  fin_cases i <;> fin_cases j
  all_goals try exact absurd rfl hij
  all_goals
    first
    | (rw [ite_eq_left (by decide)]; dsimp [dipyramidCoords]; nlinarith [hsq3, hsq6])
    | (rw [ite_eq_right (by decide)]; dsimp [dipyramidCoords]; nlinarith [hsq3, hsq6])

private lemma dipyramidPoint_injective : Function.Injective dipyramidPoint := by
  intro i j hij; by_contra hne
  have hsq := dist_sq_dipyramidPoint hne
  rw [hij, _root_.dist_self, zero_pow (by positivity)] at hsq
  split_ifs at hsq <;> norm_num at hsq

private lemma dipyramidPoint_adj_iff {i j : Fin 5} :
    triangularDipyramidGraph.Adj i j ↔ Dist.dist (dipyramidPoint i) (dipyramidPoint j) = 1 := by
  by_cases hij : i = j
  · subst hij; simp [_root_.dist_self]
  · have hdist_one :
        Dist.dist (dipyramidPoint i) (dipyramidPoint j) = 1 ↔
          Dist.dist (dipyramidPoint i) (dipyramidPoint j) ^ 2 = 1 :=
      ⟨fun h ↦ by rw [h, one_pow],
       fun h ↦ by nlinarith [_root_.dist_nonneg (x := dipyramidPoint i) (y := dipyramidPoint j)]⟩
    rw [hdist_one, dist_sq_dipyramidPoint hij]
    split_ifs with hadj
    · exact iff_of_true hadj rfl
    · exact iff_of_false hadj (by norm_num)

/-- Explicit strict unit-distance embedding of `triangularDipyramidGraph` into `ℝ³`. -/
noncomputable def triangularDipyramidStrictEmbeddingFinThree :
    triangularDipyramidGraph.StrictUnitDistEmbedding (EuclideanSpace ℝ (Fin 3)) where
  p := ⟨dipyramidPoint, dipyramidPoint_injective⟩
  adj_iff := dipyramidPoint_adj_iff

/-- Explicit unit-distance embedding of `triangularDipyramidGraph` into `ℝ³`. -/
@[expose] noncomputable def triangularDipyramidEmbeddingFinThree :
    triangularDipyramidGraph.UnitDistEmbedding (EuclideanSpace ℝ (Fin 3)) :=
  triangularDipyramidStrictEmbeddingFinThree.toUnitDistEmbedding

/-- Definitional expansion of `SimpleGraph.triangularDipyramidEmbeddingFinThree`. -/
theorem triangularDipyramidEmbeddingFinThree_def :
    triangularDipyramidEmbeddingFinThree =
      triangularDipyramidStrictEmbeddingFinThree.toUnitDistEmbedding := rfl

/-- The underlying vertex placement of `SimpleGraph.triangularDipyramidEmbeddingFinThree` agrees
with `SimpleGraph.triangularDipyramidStrictEmbeddingFinThree.p`. -/
@[simp, grind =]
theorem triangularDipyramidEmbeddingFinThree_p :
    triangularDipyramidEmbeddingFinThree.p = triangularDipyramidStrictEmbeddingFinThree.p := rfl

/-- The $9$-edge triangular dipyramid graph is strictly unit-distance realizable in `ℝ³`. -/
theorem isStrictUnitDistRealizable_triangularDipyramidGraph_fin_three :
    triangularDipyramidGraph.IsStrictUnitDistRealizable (EuclideanSpace ℝ (Fin 3)) :=
  isStrictUnitDistRealizable_iff.mpr ⟨triangularDipyramidStrictEmbeddingFinThree⟩

/-- The $9$-edge triangular dipyramid graph is unit-distance realizable in `ℝ³`. -/
theorem isUnitDistRealizable_triangularDipyramidGraph_fin_three :
    triangularDipyramidGraph.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 3)) :=
  isStrictUnitDistRealizable_triangularDipyramidGraph_fin_three.isUnitDistRealizable

/-- The complete graph `K_4 = (⊤ : SimpleGraph (Fin 4))` is strictly unit-distance realizable in
`ℝ³` as a regular tetrahedron of unit edge length. -/
theorem isStrictUnitDistRealizable_top_fin_four_fin_three :
    (⊤ : SimpleGraph (Fin 4)).IsStrictUnitDistRealizable (EuclideanSpace ℝ (Fin 3)) := by
  refine isStrictUnitDistRealizable_triangularDipyramidGraph_fin_three.of_embedding
    { toFun := Fin.castSucc
      inj' := Fin.castSucc_injective 4
      map_rel_iff' := fun {i j} ↦ ?_ }
  fin_cases i <;> fin_cases j <;> decide

/-- The complete bipartite graph $K_{2,3}$ is unit-distance realizable in `ℝ³`, realized between
the two apexes `{3, 4}` and the equatorial triangle `{0, 1, 2}` of the triangular dipyramid. -/
theorem isUnitDistRealizable_completeBipartiteGraph_two_three_fin_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsUnitDistRealizable (EuclideanSpace ℝ (Fin 3)) := by
  let emb : Fin 2 ⊕ Fin 3 → Fin 5
    | .inl 0 => 3
    | .inl 1 => 4
    | .inr 0 => 0
    | .inr 1 => 1
    | .inr 2 => 2
  refine isUnitDistRealizable_triangularDipyramidGraph_fin_three.of_copy
    { toHom :=
        { toFun := emb
          map_rel' := fun {a b} hadj ↦ by
            rcases a with i | j <;> rcases b with i' | j'
            · simp at hadj
            · fin_cases i <;> fin_cases j' <;> decide
            · fin_cases j <;> fin_cases i' <;> decide
            · simp at hadj }
      injective' := fun a b hab ↦ by revert a b hab; decide }

/-- In three-dimensional Euclidean space `ℝ³`, `u_3(4) = 6` (attained by the regular tetrahedron
`K_4`). -/
@[simp, grind =]
theorem euclideanMaxUnitDistances_three_four : euclideanMaxUnitDistances 3 4 = 6 := by
  rw [euclideanMaxUnitDistances_def]
  apply le_antisymm
  · exact (maxUnitDistances_le_choose_two (EuclideanSpace ℝ (Fin 3)) 4).trans (by decide)
  · have hle := card_edgeFinset_le_maxUnitDistances (Fintype.card_fin 4)
      isStrictUnitDistRealizable_top_fin_four_fin_three.isUnitDistRealizable
    have htop : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide
    rwa [htop] at hle

/-- In three-dimensional Euclidean space `ℝ³`, `9 ≤ u_3(5)` (witnessed by the $9$-edge triangular
dipyramid). -/
theorem nine_le_euclideanMaxUnitDistances_three_five : 9 ≤ euclideanMaxUnitDistances 3 5 := by
  rw [euclideanMaxUnitDistances_def]
  have hle := natCard_edgeSet_le_maxUnitDistances
    isUnitDistRealizable_triangularDipyramidGraph_fin_three
  rwa [natCard_edgeSet_triangularDipyramidGraph] at hle

private noncomputable def pentR : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 10)

private noncomputable def pentH : ℝ := Real.sqrt ((5 - Real.sqrt 5) / 10)

private noncomputable def pentC1 : ℝ := (Real.sqrt 5 - 1) / 4

private noncomputable def pentC2 : ℝ := -(Real.sqrt 5 + 1) / 4

private noncomputable def pentS1 : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 8)

private noncomputable def pentS2 : ℝ := Real.sqrt ((5 - Real.sqrt 5) / 8)

private noncomputable def pentCoords : Fin 6 → Fin 3 → ℝ
  | 0 => ![0, 0, pentH]
  | 1 => ![pentR, 0, 0]
  | 2 => ![pentR * pentC1, pentR * pentS1, 0]
  | 3 => ![pentR * pentC2, pentR * pentS2, 0]
  | 4 => ![pentR * pentC2, -pentR * pentS2, 0]
  | 5 => ![pentR * pentC1, -pentR * pentS1, 0]

private noncomputable def wheelFivePoint (i : Fin 6) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (pentCoords i)

private lemma sqrt5_props : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 ∧ Real.sqrt 5 ^ 2 = 5 := by
  refine ⟨?_, ?_, Real.sq_sqrt (by norm_num)⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma pent_props :
    pentR ^ 2 = (5 + Real.sqrt 5) / 10 ∧
    pentH ^ 2 = (5 - Real.sqrt 5) / 10 ∧
    pentS1 ^ 2 = (5 + Real.sqrt 5) / 8 ∧
    pentS2 ^ 2 = (5 - Real.sqrt 5) / 8 ∧
    pentS1 * pentS2 = Real.sqrt 5 / 4 ∧
    pentC1 ^ 2 + pentS1 ^ 2 = 1 ∧
    pentC2 ^ 2 + pentS2 ^ 2 = 1 := by
  obtain ⟨h2, h3, hsq5⟩ := sqrt5_props
  have hp1 : 0 < (5 + Real.sqrt 5) / 10 := by linarith
  have hp2 : 0 < (5 - Real.sqrt 5) / 10 := by linarith
  have hp3 : 0 < (5 + Real.sqrt 5) / 8 := by linarith
  have hp4 : 0 < (5 - Real.sqrt 5) / 8 := by linarith
  have hS1 : pentS1 ^ 2 = (5 + Real.sqrt 5) / 8 := Real.sq_sqrt hp3.le
  have hS2 : pentS2 ^ 2 = (5 - Real.sqrt 5) / 8 := Real.sq_sqrt hp4.le
  refine ⟨Real.sq_sqrt hp1.le, Real.sq_sqrt hp2.le, hS1, hS2, ?_,
    by dsimp only [pentC1]; nlinarith [hS1, hsq5],
    by dsimp only [pentC2]; nlinarith [hS2, hsq5]⟩
  dsimp only [pentS1, pentS2]; rw [← Real.sqrt_mul hp3.le]
  have hprod : (5 + Real.sqrt 5) / 8 * ((5 - Real.sqrt 5) / 8) = (Real.sqrt 5 / 4) ^ 2 := by
    nlinarith [hsq5]
  rw [hprod, Real.sqrt_sq (by linarith)]

private lemma dist_sq_wheelFivePoint {i j : Fin 6} :
    Dist.dist (wheelFivePoint i) (wheelFivePoint j) ^ 2 =
      (pentCoords i 0 - pentCoords j 0) ^ 2 +
      (pentCoords i 1 - pentCoords j 1) ^ 2 +
      (pentCoords i 2 - pentCoords j 2) ^ 2 := by
  rw [_root_.dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [wheelFivePoint, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, add_assoc]

private lemma wheelFive_edge_identities :
    pentR ^ 2 + pentH ^ 2 = 1 ∧
    (pentR * pentC1) ^ 2 + (pentR * pentS1) ^ 2 + pentH ^ 2 = 1 ∧
    (pentR * pentC2) ^ 2 + (pentR * pentS2) ^ 2 + pentH ^ 2 = 1 ∧
    (pentR - pentR * pentC1) ^ 2 + (pentR * pentS1) ^ 2 = 1 ∧
    (pentR * pentC1 - pentR * pentC2) ^ 2 + (pentR * pentS1 - pentR * pentS2) ^ 2 = 1 ∧
    (2 * (pentR * pentS2)) ^ 2 = 1 ∧
    (pentR - pentR * pentC2) ^ 2 + (pentR * pentS2) ^ 2 = (3 + Real.sqrt 5) / 2 ∧
    (pentR * pentC1 - pentR * pentC2) ^ 2 + (pentR * pentS1 + pentR * pentS2) ^ 2 =
      (3 + Real.sqrt 5) / 2 ∧
    (2 * (pentR * pentS1)) ^ 2 = (3 + Real.sqrt 5) / 2 ∧
    (3 + Real.sqrt 5) / 2 ≠ 1 := by
  obtain ⟨h2, _, hsq5⟩ := sqrt5_props
  obtain ⟨hR2, hH2, hS12, hS22, hS12m, hCS1, hCS2⟩ := pent_props
  have h1 : pentR ^ 2 + pentH ^ 2 = 1 := by linarith
  refine ⟨h1, by nlinarith [h1, hCS1, sq_nonneg pentR], by nlinarith [h1, hCS2, sq_nonneg pentR],
    ?_, ?_, ?_, ?_, ?_, ?_, by linarith⟩
  · have hf : (pentR - pentR * pentC1) ^ 2 + (pentR * pentS1) ^ 2 =
        pentR ^ 2 * ((1 - pentC1) ^ 2 + pentS1 ^ 2) := by ring
    rw [hf, hR2, hS12]; dsimp [pentC1]; nlinarith [hsq5]
  · have hf : (pentR * pentC1 - pentR * pentC2) ^ 2 + (pentR * pentS1 - pentR * pentS2) ^ 2 =
        pentR ^ 2 * ((pentC1 - pentC2) ^ 2 + pentS1 ^ 2 + pentS2 ^ 2 - 2 * (pentS1 * pentS2)) := by
      ring
    rw [hf, hR2, hS12, hS22, hS12m]; dsimp [pentC1, pentC2]; nlinarith [hsq5]
  · have hf : (2 * (pentR * pentS2)) ^ 2 = 4 * pentR ^ 2 * pentS2 ^ 2 := by ring
    rw [hf, hR2, hS22]; nlinarith [hsq5]
  · have hf : (pentR - pentR * pentC2) ^ 2 + (pentR * pentS2) ^ 2 =
        pentR ^ 2 * ((1 - pentC2) ^ 2 + pentS2 ^ 2) := by ring
    rw [hf, hR2, hS22]; dsimp [pentC2]; nlinarith [hsq5]
  · have hf : (pentR * pentC1 - pentR * pentC2) ^ 2 + (pentR * pentS1 + pentR * pentS2) ^ 2 =
        pentR ^ 2 * ((pentC1 - pentC2) ^ 2 + pentS1 ^ 2 + pentS2 ^ 2 + 2 * (pentS1 * pentS2)) := by
      ring
    rw [hf, hR2, hS12, hS22, hS12m]; dsimp [pentC1, pentC2]; nlinarith [hsq5]
  · have hf : (2 * (pentR * pentS1)) ^ 2 = 4 * pentR ^ 2 * pentS1 ^ 2 := by ring
    rw [hf, hR2, hS12]; nlinarith [hsq5]

private lemma dist_sq_wheelFivePoint_ne {i j : Fin 6} (hij : i ≠ j) :
    Dist.dist (wheelFivePoint i) (wheelFivePoint j) ^ 2 =
      if wheelFiveGraph.Adj i j then 1 else (3 + Real.sqrt 5) / 2 := by
  obtain ⟨id1, id1a, id1b, id2, id3, id4, id5, id6, id7, _⟩ := wheelFive_edge_identities
  rw [dist_sq_wheelFivePoint]
  fin_cases i <;> fin_cases j
  all_goals try exact absurd rfl hij
  all_goals
    first
    | (rw [ite_eq_left (by decide)]; dsimp [pentCoords]; linarith [id1, id1a, id1b, id2, id3, id4])
    | (rw [ite_eq_right (by decide)]; dsimp [pentCoords]; linarith [id5, id6, id7])

private lemma wheelFivePoint_injective : Function.Injective wheelFivePoint := by
  obtain ⟨h2, _, _⟩ := sqrt5_props
  intro i j hij; by_contra hne
  have hsq := dist_sq_wheelFivePoint_ne hne
  rw [hij, _root_.dist_self, zero_pow (by positivity)] at hsq
  split_ifs at hsq <;> linarith

private lemma wheelFivePoint_adj_iff {i j : Fin 6} :
    wheelFiveGraph.Adj i j ↔ Dist.dist (wheelFivePoint i) (wheelFivePoint j) = 1 := by
  by_cases hij : i = j
  · subst hij; simp [_root_.dist_self]
  · have hdist_one :
        Dist.dist (wheelFivePoint i) (wheelFivePoint j) = 1 ↔
          Dist.dist (wheelFivePoint i) (wheelFivePoint j) ^ 2 = 1 :=
      ⟨fun h ↦ by rw [h, one_pow],
       fun h ↦ by nlinarith [_root_.dist_nonneg (x := wheelFivePoint i) (y := wheelFivePoint j)]⟩
    rw [hdist_one, dist_sq_wheelFivePoint_ne hij]
    obtain ⟨_, _, _, _, _, _, _, _, _, hne1⟩ := wheelFive_edge_identities
    split_ifs with hadj
    · exact iff_of_true hadj rfl
    · exact iff_of_false hadj hne1

/-- Explicit strict unit-distance embedding of $W_5$ into `ℝ³` as a regular pentagonal pyramid of
unit edge length (all non-adjacent rim chords have squared length `(3 + √5) / 2 ≠ 1`). -/
noncomputable def wheelFiveStrictEmbeddingFinThree :
    wheelFiveGraph.StrictUnitDistEmbedding (EuclideanSpace ℝ (Fin 3)) where
  p := ⟨wheelFivePoint, wheelFivePoint_injective⟩
  adj_iff := wheelFivePoint_adj_iff

/-- The $5$-spoked wheel graph $W_5$ is strictly unit-distance realizable in `ℝ³`. -/
theorem isStrictUnitDistRealizable_wheelFiveGraph_fin_three :
    wheelFiveGraph.IsStrictUnitDistRealizable (EuclideanSpace ℝ (Fin 3)) :=
  isStrictUnitDistRealizable_iff.mpr ⟨wheelFiveStrictEmbeddingFinThree⟩

/-- The $5$-spoked wheel graph $W_5$ is unit-distance realizable in `ℝ³`. -/
theorem isUnitDistRealizable_wheelFiveGraph_fin_three :
    wheelFiveGraph.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 3)) :=
  isStrictUnitDistRealizable_wheelFiveGraph_fin_three.isUnitDistRealizable

end ThreeDimensionalRealizations

/-! ### Bounded common-neighbor cherry inequality and Reiman's $K_{2,t}$-free bound -/

section ReimanBound

/-- Common-neighbor characterization of $K_{2,t}$-freeness (`t ≥ 1`) using `neighborFinset`: a
finite simple graph `G` is $K_{2,t}$-free iff every pair of distinct vertices `u ≠ v` has at most
`t - 1` common neighbors. -/
theorem completeBipartiteGraph_two_free_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) :
    (completeBipartiteGraph (Fin 2) (Fin t)).Free G ↔
      ∀ ⦃u v : V⦄, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ t - 1 := by
  rw [Free, completeBipartiteGraph_isContained_iff]; simp only [Fintype.card_fin]
  constructor
  · intro hfree u v huv; by_contra! hlt; apply hfree
    have hcard : t ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := by omega
    obtain ⟨right, hsub, hrcard⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨{u, v}, right, Finset.card_pair huv, hrcard, fun a ha b hb ↦ ?_⟩
    have hb' := Finset.mem_inter.mp (hsub hb)
    rcases Finset.mem_insert.mp ha with ha' | ha'
    · rw [ha']; exact (G.mem_neighborFinset u b).mp hb'.1
    · rw [Finset.mem_singleton.mp ha']; exact (G.mem_neighborFinset v b).mp hb'.2
  · rintro hbound ⟨left, right, hlcard, hrcard, hcomp⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hlcard
    have hsub : right ⊆ G.neighborFinset u ∩ G.neighborFinset v := fun w hw ↦ by
      rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset]
      exact ⟨hcomp (Finset.mem_insert_self u {v}) hw,
        hcomp (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) hw⟩
    have hle := (Finset.card_le_card hsub).trans (hbound huv); omega

/-- Decidability-free common-neighbor characterization of $K_{2,t}$-freeness (`t ≥ 1`) via
`Set.ncard (G.commonNeighbors u v) ≤ t - 1`. -/
theorem completeBipartiteGraph_two_free_iff_ncard_commonNeighbors {V : Type*} [Finite V]
    {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) :
    (completeBipartiteGraph (Fin 2) (Fin t)).Free G ↔
      ∀ ⦃u v : V⦄, u ≠ v → (G.commonNeighbors u v).ncard ≤ t - 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [completeBipartiteGraph_two_free_iff ht]
  refine forall_congr' fun u ↦ forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  have heq : ((G.neighborFinset u ∩ G.neighborFinset v : Finset V) : Set V) =
      G.commonNeighbors u v := by
    rw [Finset.coe_inter, G.coe_neighborFinset, G.coe_neighborFinset, G.commonNeighbors_eq]
  rw [← heq, Set.ncard_coe_finset]

private lemma offDiag_card_eq_mul_sub_one {α : Type*} (s : Finset α) :
    s.offDiag.card = s.card * (s.card - 1) := by
  rw [Finset.offDiag_card]
  cases s.card with
  | zero => rfl
  | succ k =>
    change (k + 1) * (k + 1) - (k + 1) = (k + 1) * k
    rw [Nat.mul_succ, Nat.add_sub_cancel]

/-- Exact ordered-cherry double-counting inequality for $K_{2,t}$-free finite graphs (`t ≥ 1`):
`∑ v, d(v)(d(v) - 1) ≤ (t - 1) * (|V| * (|V| - 1))`. -/
theorem sum_degree_mul_sub_one_le_of_k2t_free {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) :
    ∑ v : V, G.degree v * (G.degree v - 1) ≤
      (t - 1) * (Fintype.card V * (Fintype.card V - 1)) := by
  classical
  have hcn := (completeBipartiteGraph_two_free_iff ht).mp hfree
  let offDiagV : Finset (V × V) := Finset.univ.offDiag
  have hswap : ∑ v : V, ∑ uw ∈ offDiagV, (if G.Adj v uw.1 ∧ G.Adj v uw.2 then 1 else 0) =
      ∑ uw ∈ offDiagV, ∑ v : V, (if G.Adj v uw.1 ∧ G.Adj v uw.2 then 1 else 0) :=
    Finset.sum_comm
  have hleft : ∑ v : V, ∑ uw ∈ offDiagV, (if G.Adj v uw.1 ∧ G.Adj v uw.2 then 1 else 0) =
      ∑ v : V, G.degree v * (G.degree v - 1) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hsub_eq : (offDiagV.filter fun uw ↦ G.Adj v uw.1 ∧ G.Adj v uw.2) =
        (G.neighborFinset v).offDiag := by
      ext ⟨u, w⟩
      simp only [offDiagV, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        G.mem_neighborFinset]; tauto
    rw [hsub_eq, offDiag_card_eq_mul_sub_one, G.card_neighborFinset_eq_degree]
  have hright : ∑ uw ∈ offDiagV, ∑ v : V, (if G.Adj v uw.1 ∧ G.Adj v uw.2 then 1 else 0) ≤
      (t - 1) * (Fintype.card V * (Fintype.card V - 1)) := by
    have hterm : ∀ uw ∈ offDiagV,
        ∑ v : V, (if G.Adj v uw.1 ∧ G.Adj v uw.2 then 1 else 0) ≤ t - 1 := by
      rintro ⟨u, w⟩ huw
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hinter : (Finset.univ.filter fun v ↦ G.Adj v u ∧ G.Adj v w) =
          G.neighborFinset u ∩ G.neighborFinset w := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          G.mem_neighborFinset, G.adj_comm]
      rw [hinter]; exact hcn (Finset.mem_offDiag.mp huw).2.2
    calc ∑ uw ∈ offDiagV, ∑ v : V, (if G.Adj v uw.1 ∧ G.Adj v uw.2 then 1 else 0)
        ≤ ∑ _uw ∈ offDiagV, (t - 1) := Finset.sum_le_sum hterm
      _ = offDiagV.card * (t - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (t - 1) * (Fintype.card V * (Fintype.card V - 1)) := by
          rw [mul_comm, offDiag_card_eq_mul_sub_one, Finset.card_univ]
  linarith

/-- Integer quadratic cherry inequality for $K_{2,t}$-free finite graphs (`t ≥ 1`):
`2m(2m - n) ≤ (t - 1) n^2 (n - 1)`, valid unconditionally for every `n = Fintype.card V ≥ 0`. -/
theorem two_mul_card_edgeFinset_mul_sub_le_of_k2t_free {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) :
    (2 * (G.edgeFinset.card : ℤ)) * (2 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ)) ≤
      ((t : ℤ) - 1) * (Fintype.card V : ℤ) ^ 2 * ((Fintype.card V : ℤ) - 1) := by
  have hcherry_nat := sum_degree_mul_sub_one_le_of_k2t_free ht hfree
  by_cases hn0 : Fintype.card V = 0
  · have hm0 : G.edgeFinset.card = 0 := by
      have hle := G.card_edgeFinset_le_card_choose_two
      rw [hn0] at hle; exact Nat.eq_zero_of_le_zero hle
    rw [hn0, hm0]; norm_num
  · have hn1 : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hn0
    have hcs : (∑ v : V, (G.degree v : ℤ)) ^ 2 ≤
        (Fintype.card V : ℤ) * ∑ v : V, (G.degree v : ℤ) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℤ))
        (fun v ↦ (G.degree v : ℤ))
    have hsum_deg : ∑ v : V, (G.degree v : ℤ) = 2 * (G.edgeFinset.card : ℤ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hterm_eq : ∀ v : V,
        ((G.degree v * (G.degree v - 1) : ℕ) : ℤ) =
          (G.degree v : ℤ) ^ 2 - (G.degree v : ℤ) := fun v ↦ by
      cases G.degree v with | zero => simp | succ d => push_cast; ring
    have hcherry_int :
        ∑ v : V, ((G.degree v : ℤ) ^ 2 - (G.degree v : ℤ)) ≤
          ((t : ℤ) - 1) * ((Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1)) := by
      have hcast : (↑(∑ v : V, G.degree v * (G.degree v - 1)) : ℤ) ≤
          ↑((t - 1) * (Fintype.card V * (Fintype.card V - 1))) := by exact_mod_cast hcherry_nat
      rw [Nat.cast_sum] at hcast; simp only [hterm_eq] at hcast
      have hrhs : (↑((t - 1) * (Fintype.card V * (Fintype.card V - 1))) : ℤ) =
          ((t : ℤ) - 1) * ((Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1)) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ht, Nat.cast_sub hn1, Nat.cast_one]
      rwa [hrhs] at hcast
    rw [Finset.sum_sub_distrib, hsum_deg] at hcherry_int; rw [hsum_deg] at hcs
    have hmul := mul_le_mul_of_nonneg_left hcherry_int (Nat.cast_nonneg (Fintype.card V))
    nlinarith [hcs, hmul]

/-- Closed real Reiman upper bound for any nonempty finite $K_{2,t}$-free simple graph (`t ≥ 1`,
`1 ≤ Fintype.card V`): `|E(G)| ≤ |V| / 4 * (1 + √(1 + 4(t - 1)(|V| - 1)))`. -/
theorem card_edgeFinset_le_reiman_of_k2t_free {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ Fintype.card V)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) :
    (G.edgeFinset.card : ℝ) ≤
      (Fintype.card V : ℝ) / 4 *
        (1 + Real.sqrt (1 + 4 * ((t : ℝ) - 1) * ((Fintype.card V : ℝ) - 1))) := by
  have hquad_real :
      (2 * (G.edgeFinset.card : ℝ)) * (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ)) ≤
        ((t : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1) := by
    exact_mod_cast two_mul_card_edgeFinset_mul_sub_le_of_k2t_free ht hfree
  have ht' : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have hn' : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr hn
  set n : ℝ := (Fintype.card V : ℝ)
  set m : ℝ := (G.edgeFinset.card : ℝ)
  set rad : ℝ := 1 + 4 * ((t : ℝ) - 1) * (n - 1)
  have hn_nonneg : 0 ≤ n := by linarith
  have hrad_nonneg : 0 ≤ rad := by dsimp [rad]; nlinarith
  have hsq : (4 * m - n) ^ 2 ≤ (n * Real.sqrt rad) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_nonneg]; dsimp [rad]; nlinarith [hquad_real]
  have hle : 4 * m - n ≤ n * Real.sqrt rad :=
    (abs_le_of_sq_le_sq' hsq (mul_nonneg hn_nonneg (Real.sqrt_nonneg rad))).2
  linarith

/-- Reiman's real upper bound on the Turán extremal number `ex(n, K_{2,t})` (`t ≥ 1`, `n ≥ 1`). -/
theorem extremalNumber_completeBipartiteGraph_two_le_reiman {t n : ℕ} (ht : 1 ≤ t)
    (hn : 1 ≤ n) :
    (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) ≤
      (n : ℝ) / 4 * (1 + Real.sqrt (1 + 4 * ((t : ℝ) - 1) * ((n : ℝ) - 1))) := by
  have hbnd_nonneg : (0 : ℝ) ≤
      (n : ℝ) / 4 * (1 + Real.sqrt (1 + 4 * ((t : ℝ) - 1) * ((n : ℝ) - 1))) := by positivity
  have hcard : extremalNumber n (completeBipartiteGraph (Fin 2) (Fin t)) =
      extremalNumber (Fintype.card (Fin n)) (completeBipartiteGraph (Fin 2) (Fin t)) := by
    rw [Fintype.card_fin]
  rw [hcard,
    extremalNumber_le_iff_of_nonneg (completeBipartiteGraph (Fin 2) (Fin t)) hbnd_nonneg]
  intro G _ hfree
  simpa [Fintype.card_fin] using
    card_edgeFinset_le_reiman_of_k2t_free ht (by simpa using hn) hfree

/-- Floor-form Reiman bound on `ex(n, K_{2,t})` (`t ≥ 1`, `n ≥ 1`). -/
theorem extremalNumber_completeBipartiteGraph_two_le_floor_reiman {t n : ℕ} (ht : 1 ≤ t)
    (hn : 1 ≤ n) :
    extremalNumber n (completeBipartiteGraph (Fin 2) (Fin t)) ≤
      ⌊(n : ℝ) / 4 * (1 + Real.sqrt (1 + 4 * ((t : ℝ) - 1) * ((n : ℝ) - 1)))⌋₊ :=
  Nat.le_floor (extremalNumber_completeBipartiteGraph_two_le_reiman ht hn)

/-- Every two-dimensional real inner product space `E` (`Module.rank ℝ E = 2`) satisfies
`u_E(n) ≤ ex(n, K_{2,3})` for all `n : ℕ`. -/
theorem maxUnitDistances_le_extremalNumber_k23 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : Module.rank ℝ E = 2) (n : ℕ) :
    maxUnitDistances E n ≤ extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 3)) := by
  refine maxUnitDistances_le_of_forall fun G hG ↦ ?_
  classical
  rw [Nat.card_eq_fintype_card, G.card_edgeSet]
  simpa [Fintype.card_fin] using
    card_edgeFinset_le_extremalNumber (hG.completeBipartiteGraph_two_three_free hdim)

/-- Reiman's planar unit-distance upper bound for any two-dimensional real inner product space `E`
(`Module.rank ℝ E = 2`) and `n ≥ 1`: `u_E(n) ≤ n / 4 * (1 + √(8n - 7))`. -/
theorem maxUnitDistances_le_reiman {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : Module.rank ℝ E = 2) {n : ℕ} (hn : 1 ≤ n) :
    (maxUnitDistances E n : ℝ) ≤ (n : ℝ) / 4 * (1 + Real.sqrt (8 * (n : ℝ) - 7)) := by
  have hex : (maxUnitDistances E n : ℝ) ≤
      (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 3)) : ℝ) := by
    exact_mod_cast maxUnitDistances_le_extremalNumber_k23 hdim n
  have hreiman := extremalNumber_completeBipartiteGraph_two_le_reiman (t := 3) (by norm_num) hn
  have hrad : 1 + 4 * (((3 : ℕ) : ℝ) - 1) * ((n : ℝ) - 1) = 8 * (n : ℝ) - 7 := by norm_num; ring
  rw [hrad] at hreiman; exact hex.trans hreiman

/-- Asymptotic majorant `(n / 4) * (1 + √(8n - 7)) ≤ n * √n / √2 + n / 4` for `n ≥ 1`. -/
theorem reiman_three_le_asymp {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / 4 * (1 + Real.sqrt (8 * (n : ℝ) - 7)) ≤
      (n : ℝ) * Real.sqrt (n : ℝ) / Real.sqrt 2 + (n : ℝ) / 4 := by
  have hn_pos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsqrt8n : Real.sqrt (8 * (n : ℝ) - 7) ≤ 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
    have hle : Real.sqrt (8 * (n : ℝ) - 7) ≤ Real.sqrt (8 * (n : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    have h8 : Real.sqrt (8 * (n : ℝ)) = 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rwa [h8] at hle
  have hdiv : (n : ℝ) / 4 * (2 * Real.sqrt 2 * Real.sqrt (n : ℝ)) =
      (n : ℝ) * Real.sqrt (n : ℝ) / Real.sqrt 2 := by
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num))]
    calc (n : ℝ) / 4 * (2 * Real.sqrt 2 * Real.sqrt (n : ℝ)) * Real.sqrt 2
        = (n : ℝ) * Real.sqrt (n : ℝ) * (Real.sqrt 2 * Real.sqrt 2) / 2 := by ring
      _ = (n : ℝ) * Real.sqrt (n : ℝ) := by rw [hsq2]; ring
  have hmul : (n : ℝ) / 4 * (1 + Real.sqrt (8 * (n : ℝ) - 7)) ≤
      (n : ℝ) / 4 * (1 + 2 * Real.sqrt 2 * Real.sqrt (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- Reiman's closed real upper bound specialized to `planarMaxUnitDistances n` (`n ≥ 1`). -/
theorem planarMaxUnitDistances_le_reiman {n : ℕ} (hn : 1 ≤ n) :
    (planarMaxUnitDistances n : ℝ) ≤ (n : ℝ) / 4 * (1 + Real.sqrt (8 * (n : ℝ) - 7)) := by
  rw [planarMaxUnitDistances_def]
  exact maxUnitDistances_le_reiman rank_euclideanSpace_fin_two hn

/-- Floor-form Reiman upper bound on `planarMaxUnitDistances n` (`n ≥ 1`). -/
theorem planarMaxUnitDistances_le_floor_reiman {n : ℕ} (hn : 1 ≤ n) :
    planarMaxUnitDistances n ≤ ⌊(n : ℝ) / 4 * (1 + Real.sqrt (8 * (n : ℝ) - 7))⌋₊ :=
  Nat.le_floor (planarMaxUnitDistances_le_reiman hn)

end ReimanBound

end SimpleGraph
