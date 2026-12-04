module

public import PaperLib.Geometry.Discrete.HexagonTiling.Tiling
public import PaperLib.Geometry.Discrete.HexagonTiling.CosineTriple

/-!
# Hexagon Minkowski Infimum Distance and Coset Colourings

Exact squared Minkowski infimum distance formula and coset `k`-colouring separation theorems for
unit-diameter rectilinear hexagons in `EuclideanSpace ℝ (Fin 2)`:

* **Minkowski difference and tile infimum distance
  (`PaperLib.Polygon.hull_sub_hull_rectilinearHexagon`,
  `PaperLib.Polygon.pairInfDist_closedHexTile_eq`,
  `PaperLib.Polygon.IsRectilinearHexParam.pairInfDist_halfOpenHexTile_eq`)**:
  central symmetry yields `hull - hull = 2 • hull`, reducing `PaperLib.Metric.pairInfDist` between
  distinct tiles to `Metric.infDist (Λ_H(w - z)) (2 • hull)`.
* **Strip-free squared infimum distance (`PaperLib.Polygon.hexCosQuad`,
  `PaperLib.Polygon.hexCosInfDistSq`, `PaperLib.Polygon.hexSRPolyCoeff`)**: because `0 < x₀ < 1` and
  `|x₂| < x₀` imply `y₀ < y₂`, every nonzero lattice translation lies on one of three symmetry axes
  or in one of three open corner cones, reducing `Metric.infDist (Λ_H(z), 2 • hull)²` globally to
  `hexCosInfDistSq p q r z`, and specializing on semi-regular hexagons `semiRegularHexagon r` to
  exact integer quadratics `hexSRPolyCoeff z`.
* **Coset `k`-colourings (`PaperLib.Polygon.hexTileIndex`,
  `PaperLib.Polygon.hexCosetColoring`)**: strict separation `dist x y < 1 ∨ d < dist x y` for
  same-coloured points, forbidding distance `1` and `[1, d)` whenever
  `1 ≤ d ≤ infDist (Λ_H(z), 2 • hull)` for all `z ∈ L \ {0}`.

## Main declarations

* `PaperLib.Polygon.hull_sub_hull_rectilinearHexagon`,
  `PaperLib.Polygon.pairInfDist_closedHexTile_eq`,
  `PaperLib.Polygon.IsRectilinearHexParam.pairInfDist_halfOpenHexTile_eq`.
* `PaperLib.Polygon.hexCosQuad`, `PaperLib.Polygon.hexCosInfDistSq`,
  `PaperLib.Polygon.hexCosInfDistSq_zero`, `PaperLib.Polygon.hexCosInfDistSq_neg`,
  `PaperLib.Polygon.IsRectilinearHexParam.sq_infDist_hexLatticeVec_eq_hexCosInfDistSq`,
  `PaperLib.Polygon.IsRectilinearHexParam.sq_pairInfDist_halfOpenHexTile_eq`.
* `PaperLib.Polygon.hexSRPolyCoeff`, `PaperLib.Polygon.hexCosInfDistSq_semiRegular`,
  `PaperLib.Polygon.sq_pairInfDist_halfOpenHexTile_semiRegular`.
* `PaperLib.Polygon.hexTileIndex`,
  `PaperLib.Polygon.IsRectilinearHexParam.mem_halfOpenHexTile_hexTileIndex`,
  `PaperLib.Polygon.IsRectilinearHexParam.hexTileIndex_eq_iff`,
  `PaperLib.Polygon.hexCosetColoring`,
  `PaperLib.Polygon.IsRectilinearHexParam.hexCosetColoring_eq_of_mem`,
  `PaperLib.Polygon.IsRectilinearHexParam.dist_lt_one_or_gt_of_hexCosetColoring_eq`,
  `PaperLib.Polygon.IsRectilinearHexParam.dist_ne_one_and_not_mem_Ico_of_hexCosetColoring_eq`.
-/

public section

open Metric Set PaperLib.Metric PaperLib.EuclideanGeometry _root_.Polygon
open scoped Pointwise RealInnerProductSpace

namespace PaperLib.Polygon

/-! ### Section 1: Minkowski Difference and Strip-Free Squared Infimum Distance -/

section TileInfDist

/-- Minkowski self-difference identity: `hull - hull = (2 : ℝ) • hull` for every
`rectilinearHexagon x₀ x₂`. -/
theorem hull_sub_hull_rectilinearHexagon (x₀ x₂ : ℝ) :
    (rectilinearHexagon x₀ x₂).hull ℝ - (rectilinearHexagon x₀ x₂).hull ℝ =
      (2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ := by
  ext w
  simp only [Set.mem_sub, Set.mem_smul_set]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨(1 / 2 : ℝ) • (a - b), ?_, by rw [smul_smul]; norm_num⟩
    have hneg : -b ∈ (rectilinearHexagon x₀ x₂).hull ℝ := neg_mem_hull_rectilinearHexagon hb
    have hconv := (rectilinearHexagon x₀ x₂).convex_hull ℝ ha hneg
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [sub_eq_add_neg, smul_add] using hconv
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a, ha, -a, neg_mem_hull_rectilinearHexagon ha, ?_⟩
    rw [sub_neg_eq_add, two_smul]

/-- Translation and Minkowski reduction for closed hexagonal tiles `closedHexTile x₀ x₂ z`. -/
theorem pairInfDist_closedHexTile_eq (x₀ x₂ : ℝ) (z w : ℤ × ℤ) :
    pairInfDist (closedHexTile x₀ x₂ z) (closedHexTile x₀ x₂ w) =
      Metric.infDist (hexLatticeVec x₀ x₂ (w - z))
        ((2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ) := by
  have hne : ((rectilinearHexagon x₀ x₂).hull ℝ).Nonempty :=
    ⟨_, (rectilinearHexagon x₀ x₂).apply_mem_hull ℝ 0⟩
  rw [closedHexTile_def, closedHexTile_def, pairInfDist_vadd_eq_infDist_sub _ _ hne hne,
    ← hexLatticeVec_sub, hull_sub_hull_rectilinearHexagon]

/-- Translation and Minkowski reduction for half-open hexagonal tiles `halfOpenHexTile x₀ x₂ z`. -/
theorem IsRectilinearHexParam.pairInfDist_halfOpenHexTile_eq {x₀ x₂ : ℝ}
    (h : IsRectilinearHexParam x₀ x₂) (z w : ℤ × ℤ) :
    pairInfDist (halfOpenHexTile x₀ x₂ z) (halfOpenHexTile x₀ x₂ w) =
      Metric.infDist (hexLatticeVec x₀ x₂ (w - z))
        ((2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ) := by
  rw [← pairInfDist_closure (h.nonempty_halfOpenHexTile z) (h.nonempty_halfOpenHexTile w),
    h.closure_halfOpenHexTile z, h.closure_halfOpenHexTile w, pairInfDist_closedHexTile_eq]

/-- Pairwise-cosine quadratic form
`(c₀² + c₁² + c₂² + 2 * p * c₀ * c₁ + 2 * q * c₁ * c₂ + 2 * r * c₀ * c₂) / 4`. -/
noncomputable def hexCosQuad (p q r c₀ c₁ c₂ : ℝ) : ℝ :=
  (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + 2 * p * c₀ * c₁ + 2 * q * c₁ * c₂ + 2 * r * c₀ * c₂) / 4

/-- Definitional unfolding of `PaperLib.Polygon.hexCosQuad`. -/
theorem hexCosQuad_def (p q r c₀ c₁ c₂ : ℝ) :
    hexCosQuad p q r c₀ c₁ c₂ =
      (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + 2 * p * c₀ * c₁ + 2 * q * c₁ * c₂ + 2 * r * c₀ * c₂) / 4 := by
  rfl

/-- Strip-free squared infimum distance `infDist (Λ_H(i, j), 2 • conv(H))²` expressed in
cosine-triple coordinates `(p, q, r)`. -/
noncomputable def hexCosInfDistSq (p q r : ℝ) (z : ℤ × ℤ) : ℝ :=
  let n : ℤ × ℤ := if z.2 < 0 ∨ (z.2 = 0 ∧ z.1 < 0) then -z else z
  let i := n.1
  let j := n.2
  if n = 0 then 0
  else if j = 0 then ((i : ℝ) - 1) ^ 2 * ((1 + p) / 2)
  else if i = 0 then ((j : ℝ) - 1) ^ 2 * ((1 + q) / 2)
  else if i + j = 0 then ((j : ℝ) - 1) ^ 2 * ((1 - r) / 2)
  else if 1 ≤ i ∧ 1 ≤ j then hexCosQuad p q r i (i + j - 2) j
  else if i ≤ -1 ∧ 1 ≤ i + j then hexCosQuad p q r i (i + j) (j - 2)
  else hexCosQuad p q r (i + 2) (i + j) j

/-- Definitional unfolding of `PaperLib.Polygon.hexCosInfDistSq`. -/
theorem hexCosInfDistSq_def (p q r : ℝ) (z : ℤ × ℤ) :
    hexCosInfDistSq p q r z =
      let n : ℤ × ℤ := if z.2 < 0 ∨ (z.2 = 0 ∧ z.1 < 0) then -z else z
      let i := n.1
      let j := n.2
      if n = 0 then 0
      else if j = 0 then ((i : ℝ) - 1) ^ 2 * ((1 + p) / 2)
      else if i = 0 then ((j : ℝ) - 1) ^ 2 * ((1 + q) / 2)
      else if i + j = 0 then ((j : ℝ) - 1) ^ 2 * ((1 - r) / 2)
      else if 1 ≤ i ∧ 1 ≤ j then hexCosQuad p q r i (i + j - 2) j
      else if i ≤ -1 ∧ 1 ≤ i + j then hexCosQuad p q r i (i + j) (j - 2)
      else hexCosQuad p q r (i + 2) (i + j) j := by
  rfl

/-- Evaluation of `PaperLib.Polygon.hexCosInfDistSq` at `0`. -/
@[simp, grind =] theorem hexCosInfDistSq_zero (p q r : ℝ) :
    hexCosInfDistSq p q r 0 = 0 := by
  simp [hexCosInfDistSq_def]

private def hexNormZ (z : ℤ × ℤ) : ℤ × ℤ :=
  if z.2 < 0 ∨ (z.2 = 0 ∧ z.1 < 0) then -z else z

private lemma hexNormZ_neg (z : ℤ × ℤ) : hexNormZ (-z) = hexNormZ z := by
  rcases z with ⟨i, j⟩
  rw [hexNormZ, hexNormZ]
  by_cases hj0 : j = 0
  · subst hj0
    by_cases hi0 : i = 0
    · subst hi0; decide
    · rcases lt_or_gt_of_ne hi0 with hi | hi
      · rw [ite_eq_right (by simp; omega), ite_eq_left (Or.inr ⟨rfl, hi⟩)]
      · rw [ite_eq_left (Or.inr ⟨rfl, by simp; omega⟩), ite_eq_right (by omega), neg_neg]
  · rcases lt_or_gt_of_ne hj0 with hj | hj
    · rw [ite_eq_right (by simp; omega), ite_eq_left (Or.inl hj)]
    · rw [ite_eq_left (Or.inl (by simp; omega)), ite_eq_right (by omega), neg_neg]

/-- Sign-reflection invariance of `PaperLib.Polygon.hexCosInfDistSq`. -/
@[simp, grind =] theorem hexCosInfDistSq_neg (p q r : ℝ) (z : ℤ × ℤ) :
    hexCosInfDistSq p q r (-z) = hexCosInfDistSq p q r z := by
  rw [hexCosInfDistSq_def, hexCosInfDistSq_def]
  exact congrArg (fun n : ℤ × ℤ ↦
    let i := n.1
    let j := n.2
    if n = 0 then 0
    else if j = 0 then ((i : ℝ) - 1) ^ 2 * ((1 + p) / 2)
    else if i = 0 then ((j : ℝ) - 1) ^ 2 * ((1 + q) / 2)
    else if i + j = 0 then ((j : ℝ) - 1) ^ 2 * ((1 - r) / 2)
    else if 1 ≤ i ∧ 1 ≤ j then hexCosQuad p q r i (i + j - 2) j
    else if i ≤ -1 ∧ 1 ≤ i + j then hexCosQuad p q r i (i + j) (j - 2)
    else hexCosQuad p q r (i + 2) (i + j) j) (hexNormZ_neg z)

private lemma infDist_neg_two_smul_hull (x₀ x₂ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist (-u) ((2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ) =
      Metric.infDist u ((2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ) := by
  have hsym : ∀ w, w ∈ (2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ ↔
      -w ∈ (2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ := by
    intro w
    simp only [Set.mem_smul_set]
    constructor <;> rintro ⟨a, ha, haw⟩ <;> refine ⟨-a, neg_mem_hull_rectilinearHexagon ha, ?_⟩
    · rw [smul_neg, haw]
    · rw [smul_neg, haw, neg_neg]
  have hne : ((2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ).Nonempty :=
    ⟨_, ⟨_, (rectilinearHexagon x₀ x₂).apply_mem_hull ℝ 0, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · rw [Metric.le_infDist hne]
    rintro w hw
    have hle := Metric.infDist_le_dist_of_mem (x := -u) ((hsym w).mp hw)
    simpa [dist_neg_neg] using hle
  · rw [Metric.le_infDist hne]
    rintro w hw
    have hle := Metric.infDist_le_dist_of_mem (x := u) ((hsym w).mp hw)
    rw [dist_eq_norm] at hle
    rwa [dist_eq_norm, show -u - w = -(u - -w) by abel, norm_neg]

private lemma mem_two_smul_hull_of_inner_two_smul {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ (2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ)
    (g : ℤ × ℤ) :
    ⟪w, hexLatticeVec x₀ x₂ g⟫ ≤ ‖hexLatticeVec x₀ x₂ g‖ ^ 2 := by
  obtain ⟨x, hx, rfl⟩ := hw
  have hvor := (h.mem_closedHexTile_zero_iff_voronoi.mp (closedHexTile_zero x₀ x₂ ▸ hx)) g
  have hsq : ‖x‖ ^ 2 ≤ ‖x - hexLatticeVec x₀ x₂ g‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvor 2
  have hn := norm_sub_sq_real x (hexLatticeVec x₀ x₂ g)
  rw [real_inner_smul_left]
  linarith

private lemma hexLatticeVec_one_zero_mem_two_smul_hull (x₀ x₂ : ℝ) :
    hexLatticeVec x₀ x₂ (1, 0) ∈ (2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ := by
  refine ⟨midpoint ℝ (rectilinearHexagon x₀ x₂ 0) (rectilinearHexagon x₀ x₂ 1),
    ((rectilinearHexagon x₀ x₂).convex_hull ℝ).midpoint_mem
      ((rectilinearHexagon x₀ x₂).apply_mem_hull ℝ 0)
      ((rectilinearHexagon x₀ x₂).apply_mem_hull ℝ 1), ?_⟩
  dsimp only
  rw [midpoint_eq_smul_add, invOf_eq_inv, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
    hexLatticeVec_one_zero, rectilinearHexagon_zero, rectilinearHexagon_one, add_pt2]
  congr 1 <;> ring

private lemma hexLatticeVec_zero_one_mem_two_smul_hull (x₀ x₂ : ℝ) :
    hexLatticeVec x₀ x₂ (0, 1) ∈ (2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ := by
  refine ⟨midpoint ℝ (rectilinearHexagon x₀ x₂ 1) (rectilinearHexagon x₀ x₂ 2),
    ((rectilinearHexagon x₀ x₂).convex_hull ℝ).midpoint_mem
      ((rectilinearHexagon x₀ x₂).apply_mem_hull ℝ 1)
      ((rectilinearHexagon x₀ x₂).apply_mem_hull ℝ 2), ?_⟩
  dsimp only
  rw [midpoint_eq_smul_add, invOf_eq_inv, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
    hexLatticeVec_zero_one, rectilinearHexagon_one, rectilinearHexagon_two, add_pt2]
  congr 1 <;> ring

private lemma hexLatticeVec_neg_one_one_mem_two_smul_hull (x₀ x₂ : ℝ) :
    hexLatticeVec x₀ x₂ (-1, 1) ∈ (2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ := by
  refine ⟨midpoint ℝ (rectilinearHexagon x₀ x₂ 2) (rectilinearHexagon x₀ x₂ 3),
    ((rectilinearHexagon x₀ x₂).convex_hull ℝ).midpoint_mem
      ((rectilinearHexagon x₀ x₂).apply_mem_hull ℝ 2)
      ((rectilinearHexagon x₀ x₂).apply_mem_hull ℝ 3), ?_⟩
  dsimp only
  rw [midpoint_eq_smul_add, invOf_eq_inv, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
    show ((-1 : ℤ), (1 : ℤ)) = (0, 1) - (1, 0) by rfl, hexLatticeVec_sub, hexLatticeVec_zero_one,
    hexLatticeVec_one_zero, rectilinearHexagon_two, rectilinearHexagon_three, sub_pt2, add_pt2]
  congr 1 <;> ring

private lemma sq_infDist_zsmul_latticeGen {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂)
    {g : ℤ × ℤ} (hg_ne : g ≠ 0)
    (hg_mem : hexLatticeVec x₀ x₂ g ∈ (2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ)
    {n : ℤ} (hn : 1 ≤ n) :
    Metric.infDist (hexLatticeVec x₀ x₂ (n • g))
        ((2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ) ^ 2 =
      ((n : ℝ) - 1) ^ 2 * ‖hexLatticeVec x₀ x₂ g‖ ^ 2 := by
  set e := hexLatticeVec x₀ x₂ g
  have he_ne : e ≠ 0 := fun he0 ↦
    hg_ne (h.hexLatticeVec_injective (he0.trans (hexLatticeVec_zero x₀ x₂).symm))
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he_ne
  have hn0 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hne : ((2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ).Nonempty := ⟨e, hg_mem⟩
  have hEq : Metric.infDist (hexLatticeVec x₀ x₂ (n • g))
      ((2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ) = ((n : ℝ) - 1) * ‖e‖ := by
    refine le_antisymm ?_ ?_
    · refine (Metric.infDist_le_dist_of_mem hg_mem).trans_eq ?_
      rw [hexLatticeVec_zsmul, dist_eq_norm,
        show (n : ℝ) • e - e = ((n : ℝ) - 1) • e by rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg hn0]
    · rw [Metric.le_infDist hne]
      intro w hw
      have hinner : ⟪w, e⟫ ≤ ‖e‖ ^ 2 := mem_two_smul_hull_of_inner_two_smul h hw g
      have hdiff : ((n : ℝ) - 1) * ‖e‖ ^ 2 ≤ ⟪hexLatticeVec x₀ x₂ (n • g) - w, e⟫ := by
        rw [hexLatticeVec_zsmul, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        linarith
      have hcs : ⟪hexLatticeVec x₀ x₂ (n • g) - w, e⟫ ≤
          ‖hexLatticeVec x₀ x₂ (n • g) - w‖ * ‖e‖ := real_inner_le_norm _ _
      rw [← dist_eq_norm] at hcs
      have hmul : (((n : ℝ) - 1) * ‖e‖) * ‖e‖ ≤
          dist (hexLatticeVec x₀ x₂ (n • g)) w * ‖e‖ := by linarith
      exact le_of_mul_le_mul_right hmul he_pos
  rw [hEq, mul_pow]

private lemma infDist_eq_norm_of_cone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {u wStar n₁ n₂ : E} (hw : wStar ∈ K)
    (h₁ : ∀ w ∈ K, ⟪w, n₁⟫ ≤ ⟪wStar, n₁⟫) (h₂ : ∀ w ∈ K, ⟪w, n₂⟫ ≤ ⟪wStar, n₂⟫)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hu : u - wStar = c₁ • n₁ + c₂ • n₂) :
    Metric.infDist u K = ‖u - wStar‖ := by
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hw).trans_eq (dist_eq_norm _ _)) ?_
  rw [Metric.le_infDist ⟨wStar, hw⟩]
  intro w hw_K
  rw [dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hinner : 0 ≤ ⟪u - wStar, wStar - w⟫ := by
    have hA : ⟪n₁, wStar - w⟫ = ⟪wStar, n₁⟫ - ⟪w, n₁⟫ := by
      rw [real_inner_comm, inner_sub_left]
    have hB : ⟪n₂, wStar - w⟫ = ⟪wStar, n₂⟫ - ⟪w, n₂⟫ := by
      rw [real_inner_comm, inner_sub_left]
    rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left, hA, hB]
    exact add_nonneg (mul_nonneg hc₁ (sub_nonneg.mpr (h₁ w hw_K)))
      (mul_nonneg hc₂ (sub_nonneg.mpr (h₂ w hw_K)))
  have hexp : ‖u - w‖ ^ 2 =
      ‖u - wStar‖ ^ 2 + 2 * ⟪u - wStar, wStar - w⟫ + ‖wStar - w‖ ^ 2 := by
    have hs := norm_add_sq_real (u - wStar) (wStar - w)
    rw [show u - wStar + (wStar - w) = u - w by abel] at hs
    exact hs
  linarith [sq_nonneg ‖wStar - w‖]

private lemma norm_sq_lattice_gen_one_zero (x₀ x₂ : ℝ) :
    ‖hexLatticeVec x₀ x₂ (1, 0)‖ ^ 2 = (1 + hexCosP x₀) / 2 := by
  rw [hexLatticeVec_one_zero, norm_pt2_sq, hexCosP_def]
  ring

private lemma norm_sq_lattice_gen_zero_one {x₀ x₂ : ℝ} (hx₀ : x₀ ^ 2 ≤ 1) (hx₂ : x₂ ^ 2 ≤ 1) :
    ‖hexLatticeVec x₀ x₂ (0, 1)‖ ^ 2 = (1 + hexCosQ x₀ x₂) / 2 := by
  rw [hexLatticeVec_zero_one, norm_pt2_sq, hexCosQ_def]
  have hy₀ : Real.sqrt (1 - x₀ ^ 2) ^ 2 = 1 - x₀ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx₀)
  have hy₂ : Real.sqrt (1 - x₂ ^ 2) ^ 2 = 1 - x₂ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx₂)
  nlinarith [hy₀, hy₂]

private lemma norm_sq_lattice_gen_neg_one_one {x₀ x₂ : ℝ} (hx₀ : x₀ ^ 2 ≤ 1) (hx₂ : x₂ ^ 2 ≤ 1) :
    ‖hexLatticeVec x₀ x₂ (-1, 1)‖ ^ 2 = (1 - hexCosR x₀ x₂) / 2 := by
  rw [show ((-1 : ℤ), (1 : ℤ)) = (0, 1) - (1, 0) by rfl, hexLatticeVec_sub,
    hexLatticeVec_zero_one, hexLatticeVec_one_zero, sub_pt2, norm_pt2_sq, hexCosR_def]
  have hy₀ : Real.sqrt (1 - x₀ ^ 2) ^ 2 = 1 - x₀ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx₀)
  have hy₂ : Real.sqrt (1 - x₂ ^ 2) ^ 2 = 1 - x₂ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx₂)
  nlinarith [hy₀, hy₂]

private lemma norm_sq_comb_eq_hexCosQuad {x₀ x₂ : ℝ} (hx₀ : x₀ ^ 2 ≤ 1) (hx₂ : x₂ ^ 2 ≤ 1)
    (c₀ c₁ c₂ : ℝ) :
    ‖(1 / 2 : ℝ) • (c₀ • ((2 : ℝ) • rectilinearHexagon x₀ x₂ 0) +
        c₁ • ((2 : ℝ) • rectilinearHexagon x₀ x₂ 1) +
        c₂ • ((2 : ℝ) • rectilinearHexagon x₀ x₂ 2))‖ ^ 2 =
      hexCosQuad (hexCosP x₀) (hexCosQ x₀ x₂) (hexCosR x₀ x₂) c₀ c₁ c₂ := by
  rw [rectilinearHexagon_zero, rectilinearHexagon_one, rectilinearHexagon_two,
    hexCosQuad_def, hexCosP_def, hexCosQ_def, hexCosR_def]
  simp only [smul_pt2, add_pt2, norm_pt2_sq]
  set y₀ := Real.sqrt (1 - x₀ ^ 2)
  set y₂ := Real.sqrt (1 - x₂ ^ 2)
  have hy₀ : y₀ ^ 2 = 1 - x₀ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx₀)
  have hy₂ : y₂ ^ 2 = 1 - x₂ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx₂)
  linear_combination ((c₁ - c₀) ^ 2 / 4) * hy₀ + (c₂ ^ 2 / 4) * hy₂

private lemma two_smul_vertex_one_eq_alpha_beta {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) :
    let y₀ := Real.sqrt (1 - x₀ ^ 2)
    let y₂ := Real.sqrt (1 - x₂ ^ 2)
    let α₀ := (x₀ * y₂ - y₀ * x₂) / (x₀ * (y₀ + y₂))
    let β₀ := 2 * y₀ / (y₀ + y₂)
    (0 < α₀ ∧ α₀ < 1) ∧ (0 < β₀ ∧ β₀ < 1) ∧ (1 < α₀ + β₀ ∧ α₀ + β₀ < 2) ∧
      (2 : ℝ) • rectilinearHexagon x₀ x₂ 1 =
        α₀ • hexLatticeVec x₀ x₂ (1, 0) + β₀ • hexLatticeVec x₀ x₂ (0, 1) := by
  set y₀ := Real.sqrt (1 - x₀ ^ 2)
  set y₂ := Real.sqrt (1 - x₂ ^ 2)
  set α₀ := (x₀ * y₂ - y₀ * x₂) / (x₀ * (y₀ + y₂))
  set β₀ := 2 * y₀ / (y₀ + y₂)
  have hx₀ := h.pos
  have hy₀ := h.sqrt_one_sub_sq_pos
  have hy₂ := h.sqrt_one_sub_sq_right_pos
  have hy_lt : y₀ < y₂ := h.sqrt_lt_sqrt
  have hys : 0 < y₀ + y₂ := add_pos hy₀ hy₂
  have hden : 0 < x₀ * (y₀ + y₂) := mul_pos hx₀ hys
  have hcross : |x₂ * y₀| < x₀ * y₂ := by
    have hsq : |x₂ * y₀| ^ 2 < (x₀ * y₂) ^ 2 := by
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt h.one_sub_sq_pos.le,
        Real.sq_sqrt h.one_sub_sq_right_pos.le]
      nlinarith [h.sq_lt_sq]
    exact (sq_lt_sq₀ (abs_nonneg _) (mul_pos hx₀ hy₂).le).mp hsq
  have hα_pos : 0 < α₀ := div_pos (by linarith [(abs_lt.mp hcross).2]) hden
  have hα_lt : α₀ < 1 := by
    rw [div_lt_one hden]
    have hx_add : 0 < x₀ + x₂ := by linarith [(abs_lt.mp h.abs_lt).1]
    nlinarith [mul_pos hy₀ hx_add]
  have hβ_pos : 0 < β₀ := div_pos (by positivity) hys
  have hβ_lt : β₀ < 1 := (div_lt_one hys).mpr (by linarith)
  have hsum_gt : 1 < α₀ + β₀ := by
    rw [show α₀ + β₀ = (x₀ * (y₀ + y₂) + y₀ * (x₀ - x₂)) / (x₀ * (y₀ + y₂)) by
      dsimp only [α₀, β₀]; field_simp [hx₀.ne', hys.ne']; ring]
    rw [one_lt_div hden]
    have hx_sub : 0 < x₀ - x₂ := by linarith [(abs_lt.mp h.abs_lt).2]
    linarith [mul_pos hy₀ hx_sub]
  have hsum_lt : α₀ + β₀ < 2 := by
    rw [show α₀ + β₀ = (2 * (x₀ * (y₀ + y₂)) - (x₀ * y₂ + y₀ * x₂)) / (x₀ * (y₀ + y₂)) by
      dsimp only [α₀, β₀]; field_simp [hx₀.ne', hys.ne']; ring]
    rw [div_lt_iff₀ hden]
    linarith [(abs_lt.mp hcross).1]
  refine ⟨⟨hα_pos, hα_lt⟩, ⟨hβ_pos, hβ_lt⟩, ⟨hsum_gt, hsum_lt⟩, ?_⟩
  rw [rectilinearHexagon_one, hexLatticeVec_one_zero, hexLatticeVec_zero_one, smul_pt2, smul_pt2,
    smul_pt2, add_pt2, pt2_inj]
  constructor
  · field_simp [hx₀.ne', hys.ne']; ring
  · field_simp [hys.ne']; ring

private lemma sq_infDist_hexLatticeVec_of_pos {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂)
    {i j : ℤ} (hij : 0 < j ∨ (j = 0 ∧ 0 < i)) :
    Metric.infDist (hexLatticeVec x₀ x₂ (i, j))
        ((2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ) ^ 2 =
      hexCosInfDistSq (hexCosP x₀) (hexCosQ x₀ x₂) (hexCosR x₀ x₂) (i, j) := by
  have hx₀ : x₀ ^ 2 ≤ 1 := by nlinarith [h.pos, h.lt_one]
  have hx₂ : x₂ ^ 2 ≤ 1 := by linarith [hx₀, h.sq_lt_sq]
  have hn_cond : ¬ (j < 0 ∨ (j = 0 ∧ i < 0)) := by omega
  have hij_ne : (i, j) ≠ 0 := by rcases hij with hj | ⟨rfl, hi⟩ <;> simp [Prod.ext_iff] <;> omega
  rw [hexCosInfDistSq_def, ite_eq_right hn_cond]
  dsimp only
  rw [ite_eq_right hij_ne]
  by_cases hj0 : j = 0
  · subst hj0
    rw [ite_eq_left rfl]
    have hi : 1 ≤ i := by rcases hij with hlt | ⟨_, hlt⟩ <;> omega
    have hpow := sq_infDist_zsmul_latticeGen h (g := ((1 : ℤ), (0 : ℤ))) (by decide)
      (hexLatticeVec_one_zero_mem_two_smul_hull x₀ x₂) hi
    rwa [show i • ((1 : ℤ), (0 : ℤ)) = (i, 0) by ext <;> simp,
      norm_sq_lattice_gen_one_zero x₀ x₂] at hpow
  · rw [ite_eq_right hj0]
    have hj_pos : 0 < j := by omega
    by_cases hi0 : i = 0
    · subst hi0
      rw [ite_eq_left rfl]
      have hpow := sq_infDist_zsmul_latticeGen h (g := ((0 : ℤ), (1 : ℤ))) (by decide)
        (hexLatticeVec_zero_one_mem_two_smul_hull x₀ x₂) hj_pos
      rwa [show j • ((0 : ℤ), (1 : ℤ)) = (0, j) by ext <;> simp,
        norm_sq_lattice_gen_zero_one hx₀ hx₂] at hpow
    · rw [ite_eq_right hi0]
      by_cases hij0 : i + j = 0
      · rw [ite_eq_left hij0]
        have hi_eq : i = -j := by omega
        subst hi_eq
        have hpow := sq_infDist_zsmul_latticeGen h (g := ((-1 : ℤ), (1 : ℤ))) (by decide)
          (hexLatticeVec_neg_one_one_mem_two_smul_hull x₀ x₂) hj_pos
        rwa [show j • ((-1 : ℤ), (1 : ℤ)) = (-j, j) by ext <;> simp,
          norm_sq_lattice_gen_neg_one_one hx₀ hx₂] at hpow
      · rw [ite_eq_right hij0]
        obtain ⟨⟨hα0, hα1⟩, ⟨hβ0, hβ1⟩, ⟨hab1, hab2⟩, hw1⟩ :=
          two_smul_vertex_one_eq_alpha_beta h
        set K₂ := (2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ
        set e₁ := hexLatticeVec x₀ x₂ (1, 0)
        set e₂ := hexLatticeVec x₀ x₂ (0, 1)
        set e₃ := hexLatticeVec x₀ x₂ (-1, 1)
        have he₃ : e₃ = e₂ - e₁ := by
          dsimp [e₃, e₂, e₁]
          rw [show ((-1 : ℤ), (1 : ℤ)) = (0, 1) - (1, 0) by rfl, hexLatticeVec_sub]
        set w₀ := (2 : ℝ) • rectilinearHexagon x₀ x₂ 0
        set w₁ := (2 : ℝ) • rectilinearHexagon x₀ x₂ 1
        set w₂ := (2 : ℝ) • rectilinearHexagon x₀ x₂ 2
        have hw_mem : ∀ m : Fin 6, (2 : ℝ) • rectilinearHexagon x₀ x₂ m ∈ K₂ := fun m ↦
          ⟨_, (rectilinearHexagon x₀ x₂).apply_mem_hull ℝ m, rfl⟩
        have he₁_eq : e₁ = (1 / 2 : ℝ) • (w₀ + w₁) := by
          change hexLatticeVec x₀ x₂ (1, 0) =
            (1 / 2 : ℝ) • ((2 : ℝ) • rectilinearHexagon x₀ x₂ 0 +
              (2 : ℝ) • rectilinearHexagon x₀ x₂ 1)
          rw [hexLatticeVec_one_zero, rectilinearHexagon_zero, rectilinearHexagon_one,
            smul_pt2, smul_pt2, add_pt2, smul_pt2]
          congr 1 <;> ring
        have he₂_eq : e₂ = (1 / 2 : ℝ) • (w₁ + w₂) := by
          change hexLatticeVec x₀ x₂ (0, 1) =
            (1 / 2 : ℝ) • ((2 : ℝ) • rectilinearHexagon x₀ x₂ 1 +
              (2 : ℝ) • rectilinearHexagon x₀ x₂ 2)
          rw [hexLatticeVec_zero_one, rectilinearHexagon_one, rectilinearHexagon_two,
            smul_pt2, smul_pt2, add_pt2, smul_pt2]
          congr 1 <;> ring
        have hlat_eq : hexLatticeVec x₀ x₂ (i, j) =
            (1 / 2 : ℝ) • ((i : ℝ) • w₀ + ((i : ℝ) + j) • w₁ + (j : ℝ) • w₂) := by
          rw [show (i, j) = i • ((1 : ℤ), (0 : ℤ)) + j • ((0 : ℤ), (1 : ℤ)) by ext <;> simp,
            hexLatticeVec_add, hexLatticeVec_zsmul, hexLatticeVec_zsmul]
          change (i : ℝ) • e₁ + (j : ℝ) • e₂ = _
          rw [he₁_eq, he₂_eq]
          module
        have hw1_e₁ : ⟪w₁, e₁⟫ = ‖e₁‖ ^ 2 := by
          change ⟪(2 : ℝ) • rectilinearHexagon x₀ x₂ 1, hexLatticeVec x₀ x₂ (1, 0)⟫ =
            ‖hexLatticeVec x₀ x₂ (1, 0)‖ ^ 2
          rw [real_inner_smul_left, two_inner_vertex_one_eq_norm_sq_one_zero]
        have hw1_e₂ : ⟪w₁, e₂⟫ = ‖e₂‖ ^ 2 := by
          change ⟪(2 : ℝ) • rectilinearHexagon x₀ x₂ 1, hexLatticeVec x₀ x₂ (0, 1)⟫ =
            ‖hexLatticeVec x₀ x₂ (0, 1)‖ ^ 2
          rw [real_inner_smul_left, h.two_inner_vertex_one_eq_norm_sq_zero_one]
        have hlat_ij : hexLatticeVec x₀ x₂ (i, j) = (i : ℝ) • e₁ + (j : ℝ) • e₂ := by
          rw [show (i, j) = i • ((1 : ℤ), (0 : ℤ)) + j • ((0 : ℤ), (1 : ℤ)) by ext <;> simp,
            hexLatticeVec_add, hexLatticeVec_zsmul, hexLatticeVec_zsmul]
        by_cases hsec1 : 1 ≤ i ∧ 1 ≤ j
        · rw [ite_eq_left hsec1]
          have hc₁ : 0 ≤ (i : ℝ) - (x₀ * Real.sqrt (1 - x₂ ^ 2) -
              Real.sqrt (1 - x₀ ^ 2) * x₂) / (x₀ * (Real.sqrt (1 - x₀ ^ 2) +
              Real.sqrt (1 - x₂ ^ 2))) := by
            have : (1 : ℝ) ≤ i := by exact_mod_cast hsec1.1
            linarith
          have hc₂ : 0 ≤ (j : ℝ) - 2 * Real.sqrt (1 - x₀ ^ 2) /
              (Real.sqrt (1 - x₀ ^ 2) + Real.sqrt (1 - x₂ ^ 2)) := by
            have : (1 : ℝ) ≤ j := by exact_mod_cast hsec1.2
            linarith
          have hid := infDist_eq_norm_of_cone (u := hexLatticeVec x₀ x₂ (i, j)) (wStar := w₁)
            (hw_mem 1)
            (fun w hw ↦ (mem_two_smul_hull_of_inner_two_smul h hw (1, 0)).trans_eq hw1_e₁.symm)
            (fun w hw ↦ (mem_two_smul_hull_of_inner_two_smul h hw (0, 1)).trans_eq hw1_e₂.symm)
            hc₁ hc₂ (by rw [hlat_ij, hw1]; module)
          rw [hid, hlat_eq, show (1 / 2 : ℝ) • ((i : ℝ) • w₀ + ((i : ℝ) + j) • w₁ + (j : ℝ) • w₂) -
              w₁ = (1 / 2 : ℝ) • ((i : ℝ) • w₀ + ((i : ℝ) + j - 2) • w₁ + (j : ℝ) • w₂) by
            module, norm_sq_comb_eq_hexCosQuad hx₀ hx₂]
        · rw [ite_eq_right hsec1]
          have hi_neg : i ≤ -1 := by omega
          by_cases hsec2 : i ≤ -1 ∧ 1 ≤ i + j
          · rw [ite_eq_left hsec2]
            have hw2_def : w₂ = (2 : ℝ) • e₂ - w₁ := by rw [he₂_eq]; module
            have hw2_e₂ : ⟪w₂, e₂⟫ = ‖e₂‖ ^ 2 := by
              rw [hw2_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw1_e₂]
              ring
            have hw2_e₃ : ⟪w₂, e₃⟫ = ‖e₃‖ ^ 2 := by
              have he₃_w2 : e₃ = (1 / 2 : ℝ) • (w₂ - w₀) := by rw [he₃, he₁_eq, he₂_eq]; module
              have hnorm0 : ‖w₀‖ ^ 2 = 1 := by
                change ‖(2 : ℝ) • rectilinearHexagon x₀ x₂ 0‖ ^ 2 = 1
                rw [norm_smul, Real.norm_of_nonneg zero_le_two,
                  norm_rectilinearHexagon_apply hx₀ hx₂ 0]; norm_num
              have hnorm2 : ‖w₂‖ ^ 2 = 1 := by
                change ‖(2 : ℝ) • rectilinearHexagon x₀ x₂ 2‖ ^ 2 = 1
                rw [norm_smul, Real.norm_of_nonneg zero_le_two,
                  norm_rectilinearHexagon_apply hx₀ hx₂ 2]; norm_num
              have hw2_sub : ⟪w₂, w₂ - w₀⟫ = 1 - ⟪w₂, w₀⟫ := by
                rw [inner_sub_right, real_inner_self_eq_norm_sq, hnorm2]
              have he3_sq : ‖(1 / 2 : ℝ) • (w₂ - w₀)‖ ^ 2 = (1 / 2) * (1 - ⟪w₂, w₀⟫) := by
                rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, norm_sub_sq_real,
                  hnorm2, hnorm0]
                ring
              rw [he₃_w2, real_inner_smul_right, hw2_sub, he3_sq]
            have hc₁ : 0 ≤ ((i : ℝ) + j) - (2 - ((x₀ * Real.sqrt (1 - x₂ ^ 2) -
                Real.sqrt (1 - x₀ ^ 2) * x₂) / (x₀ * (Real.sqrt (1 - x₀ ^ 2) +
                Real.sqrt (1 - x₂ ^ 2))) + 2 * Real.sqrt (1 - x₀ ^ 2) /
                (Real.sqrt (1 - x₀ ^ 2) + Real.sqrt (1 - x₂ ^ 2)))) := by
              have : (1 : ℝ) ≤ (i : ℝ) + j := by exact_mod_cast hsec2.2
              linarith
            have hc₂ : 0 ≤ -(i : ℝ) - (x₀ * Real.sqrt (1 - x₂ ^ 2) -
                Real.sqrt (1 - x₀ ^ 2) * x₂) / (x₀ * (Real.sqrt (1 - x₀ ^ 2) +
                Real.sqrt (1 - x₂ ^ 2))) := by
              have : (1 : ℝ) ≤ -(i : ℝ) := by exact_mod_cast (by omega : 1 ≤ -i)
              linarith
            have hid := infDist_eq_norm_of_cone (u := hexLatticeVec x₀ x₂ (i, j)) (wStar := w₂)
              (hw_mem 2)
              (fun w hw ↦ (mem_two_smul_hull_of_inner_two_smul h hw (0, 1)).trans_eq hw2_e₂.symm)
              (fun w hw ↦ (mem_two_smul_hull_of_inner_two_smul h hw (-1, 1)).trans_eq hw2_e₃.symm)
              hc₁ hc₂ (by
                rw [hlat_ij, hw2_def, hw1]
                change _ = _ • e₂ + _ • e₃
                rw [he₃]; module)
            rw [hid, hlat_eq, show (1 / 2 : ℝ) • ((i : ℝ) • w₀ + ((i : ℝ) + j) • w₁ +
                (j : ℝ) • w₂) - w₂ =
                (1 / 2 : ℝ) • ((i : ℝ) • w₀ + ((i : ℝ) + j) • w₁ + ((j : ℝ) - 2) • w₂) by
              module, norm_sq_comb_eq_hexCosQuad hx₀ hx₂]
          · rw [ite_eq_right hsec2]
            have hsec3 : i + j ≤ -1 := by omega
            have hw3_def : (2 : ℝ) • rectilinearHexagon x₀ x₂ 3 = -w₀ := by
              change (2 : ℝ) • rectilinearHexagon x₀ x₂ 3 =
                -((2 : ℝ) • rectilinearHexagon x₀ x₂ 0)
              rw [show (3 : Fin 6) = 0 + 3 by decide, rectilinearHexagon_add_three, smul_neg]
            have hw3_eq : -w₀ = w₁ - (2 : ℝ) • e₁ := by rw [he₁_eq]; module
            have hw3_ne₁ : ⟪-w₀, -e₁⟫ = ‖-e₁‖ ^ 2 := by
              have hsub1 : ⟪w₁ - (2 : ℝ) • e₁, e₁⟫ = -‖e₁‖ ^ 2 := by
                rw [inner_sub_left, hw1_e₁, real_inner_smul_left, real_inner_self_eq_norm_sq]
                ring
              rw [hw3_eq, inner_neg_right, norm_neg, hsub1, neg_neg]
            have hw3_e₃ : ⟪-w₀, e₃⟫ = ‖e₃‖ ^ 2 := by
              have he₃_w2 : e₃ = (1 / 2 : ℝ) • (w₂ - w₀) := by rw [he₃, he₁_eq, he₂_eq]; module
              have hnorm0 : ‖w₀‖ ^ 2 = 1 := by
                change ‖(2 : ℝ) • rectilinearHexagon x₀ x₂ 0‖ ^ 2 = 1
                rw [norm_smul, Real.norm_of_nonneg zero_le_two,
                  norm_rectilinearHexagon_apply hx₀ hx₂ 0]; norm_num
              have hnorm2 : ‖w₂‖ ^ 2 = 1 := by
                change ‖(2 : ℝ) • rectilinearHexagon x₀ x₂ 2‖ ^ 2 = 1
                rw [norm_smul, Real.norm_of_nonneg zero_le_two,
                  norm_rectilinearHexagon_apply hx₀ hx₂ 2]; norm_num
              have hw0_sub : ⟪w₀, w₂ - w₀⟫ = ⟪w₂, w₀⟫ - 1 := by
                rw [inner_sub_right, real_inner_self_eq_norm_sq, hnorm0, real_inner_comm]
              have he3_sq : ‖(1 / 2 : ℝ) • (w₂ - w₀)‖ ^ 2 = (1 / 2) * (1 - ⟪w₂, w₀⟫) := by
                rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, norm_sub_sq_real,
                  hnorm2, hnorm0]
                ring
              rw [he₃_w2, inner_neg_left, real_inner_smul_right, hw0_sub, he3_sq]
              ring
            have hm_e₁ : ∀ w ∈ K₂, ⟪w, -e₁⟫ ≤ ⟪-w₀, -e₁⟫ := fun w hw ↦ by
              rw [hw3_ne₁, norm_neg]
              have hv := mem_two_smul_hull_of_inner_two_smul h hw (-1, 0)
              have hlat_neg : hexLatticeVec x₀ x₂ ((-1 : ℤ), (0 : ℤ)) = -e₁ := by
                change hexLatticeVec x₀ x₂ (-((1 : ℤ), (0 : ℤ))) = -hexLatticeVec x₀ x₂ (1, 0)
                exact hexLatticeVec_neg x₀ x₂ (1, 0)
              rwa [hlat_neg, norm_neg] at hv
            have hc₁ : 0 ≤ -((i : ℝ) + j) - (2 - ((x₀ * Real.sqrt (1 - x₂ ^ 2) -
                Real.sqrt (1 - x₀ ^ 2) * x₂) / (x₀ * (Real.sqrt (1 - x₀ ^ 2) +
                Real.sqrt (1 - x₂ ^ 2))) + 2 * Real.sqrt (1 - x₀ ^ 2) /
                (Real.sqrt (1 - x₀ ^ 2) + Real.sqrt (1 - x₂ ^ 2)))) := by
              have : (1 : ℝ) ≤ -((i : ℝ) + j) := by exact_mod_cast (by omega : 1 ≤ -(i + j))
              linarith
            have hc₂ : 0 ≤ (j : ℝ) - 2 * Real.sqrt (1 - x₀ ^ 2) /
                (Real.sqrt (1 - x₀ ^ 2) + Real.sqrt (1 - x₂ ^ 2)) := by
              have : (1 : ℝ) ≤ j := by exact_mod_cast hj_pos
              linarith
            have hid := infDist_eq_norm_of_cone (u := hexLatticeVec x₀ x₂ (i, j)) (wStar := -w₀)
              (hw3_def ▸ hw_mem 3) hm_e₁
              (fun w hw ↦ (mem_two_smul_hull_of_inner_two_smul h hw (-1, 1)).trans_eq hw3_e₃.symm)
              hc₁ hc₂ (by
                rw [hlat_ij, hw3_eq, hw1]
                change _ = _ • -e₁ + _ • e₃
                rw [he₃]; module)
            rw [hid, hlat_eq, show (1 / 2 : ℝ) • ((i : ℝ) • w₀ + ((i : ℝ) + j) • w₁ +
                (j : ℝ) • w₂) - (-w₀) =
                (1 / 2 : ℝ) • (((i : ℝ) + 2) • w₀ + ((i : ℝ) + j) • w₁ + (j : ℝ) • w₂) by
              module, norm_sq_comb_eq_hexCosQuad hx₀ hx₂]

/-- Exact squared Minkowski infimum distance identity on `hexLatticeVec x₀ x₂ z`:
`Metric.infDist (hexLatticeVec x₀ x₂ z) ((2 : ℝ) • hull)² = hexCosInfDistSq p q r z`. -/
theorem IsRectilinearHexParam.sq_infDist_hexLatticeVec_eq_hexCosInfDistSq {x₀ x₂ : ℝ}
    (h : IsRectilinearHexParam x₀ x₂) (z : ℤ × ℤ) :
    Metric.infDist (hexLatticeVec x₀ x₂ z)
        ((2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ) ^ 2 =
      hexCosInfDistSq (hexCosP x₀) (hexCosQ x₀ x₂) (hexCosR x₀ x₂) z := by
  rcases z with ⟨i, j⟩
  by_cases hzero : (i, j) = (0, 0)
  · rcases hzero with ⟨rfl, rfl⟩
    rw [show ((0 : ℤ), (0 : ℤ)) = 0 from rfl, hexLatticeVec_zero, hexCosInfDistSq_zero]
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ := by
      refine ⟨0, ?_, smul_zero 2⟩
      have h0 := (rectilinearHexagon x₀ x₂).apply_mem_hull ℝ 0
      have h3 : -rectilinearHexagon x₀ x₂ 0 ∈ (rectilinearHexagon x₀ x₂).hull ℝ :=
        neg_mem_hull_rectilinearHexagon h0
      have hmid := ((rectilinearHexagon x₀ x₂).convex_hull ℝ).midpoint_mem h0 h3
      have hmid0 : midpoint ℝ (rectilinearHexagon x₀ x₂ 0) (-rectilinearHexagon x₀ x₂ 0) = 0 := by
        rw [midpoint_eq_smul_add, invOf_eq_inv, add_neg_cancel, smul_zero]
      rwa [hmid0] at hmid
    rw [Metric.infDist_zero_of_mem h0]; norm_num
  · by_cases hpos : 0 < j ∨ (j = 0 ∧ 0 < i)
    · exact sq_infDist_hexLatticeVec_of_pos h hpos
    · have hneg : 0 < -j ∨ (-j = 0 ∧ 0 < -i) := by
        rcases eq_or_ne j 0 with rfl | hj
        · right; exact ⟨rfl, by have : i ≠ 0 := fun hi ↦ hzero (by simp [hi]); omega⟩
        · left; omega
      rw [← infDist_neg_two_smul_hull, ← hexLatticeVec_neg, ← hexCosInfDistSq_neg]
      exact sq_infDist_hexLatticeVec_of_pos h hneg

/-- Exact squared set-to-set infimum distance between two half-open tiles
`halfOpenHexTile x₀ x₂ z` and `halfOpenHexTile x₀ x₂ w`. -/
theorem IsRectilinearHexParam.sq_pairInfDist_halfOpenHexTile_eq {x₀ x₂ : ℝ}
    (h : IsRectilinearHexParam x₀ x₂) (z w : ℤ × ℤ) :
    pairInfDist (halfOpenHexTile x₀ x₂ z) (halfOpenHexTile x₀ x₂ w) ^ 2 =
      hexCosInfDistSq (hexCosP x₀) (hexCosQ x₀ x₂) (hexCosR x₀ x₂) (w - z) := by
  rw [h.pairInfDist_halfOpenHexTile_eq, h.sq_infDist_hexLatticeVec_eq_hexCosInfDistSq]

/-- Integer quadratic polynomial coefficients `(A, B, C)` such that for every semi-regular
parameter `r : ℝ`, `hexCosInfDistSq (1 - 2 * r²) r (-r) z = (A * r² + B * r + C) / 4`. -/
def hexSRPolyCoeff (z : ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let n : ℤ × ℤ := if z.2 < 0 ∨ (z.2 = 0 ∧ z.1 < 0) then -z else z
  let i := n.1
  let j := n.2
  if n = 0 then (0, 0, 0)
  else if j = 0 then (-4 * (i - 1) ^ 2, 0, 4 * (i - 1) ^ 2)
  else if i = 0 ∨ i + j = 0 then (0, 2 * (j - 1) ^ 2, 2 * (j - 1) ^ 2)
  else
    let c :=
      if 1 ≤ i ∧ 1 ≤ j then (i, i + j - 2, j)
      else if i ≤ -1 ∧ 1 ≤ i + j then (i, i + j, j - 2)
      else (i + 2, i + j, j)
    (-4 * c.1 * c.2.1, 2 * c.2.2 * (c.2.1 - c.1),
      c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2 + 2 * c.1 * c.2.1)

/-- Definitional unfolding of `PaperLib.Polygon.hexSRPolyCoeff`. -/
theorem hexSRPolyCoeff_def (z : ℤ × ℤ) :
    hexSRPolyCoeff z =
      let n : ℤ × ℤ := if z.2 < 0 ∨ (z.2 = 0 ∧ z.1 < 0) then -z else z
      let i := n.1
      let j := n.2
      if n = 0 then (0, 0, 0)
      else if j = 0 then (-4 * (i - 1) ^ 2, 0, 4 * (i - 1) ^ 2)
      else if i = 0 ∨ i + j = 0 then (0, 2 * (j - 1) ^ 2, 2 * (j - 1) ^ 2)
      else
        let c :=
          if 1 ≤ i ∧ 1 ≤ j then (i, i + j - 2, j)
          else if i ≤ -1 ∧ 1 ≤ i + j then (i, i + j, j - 2)
          else (i + 2, i + j, j)
        (-4 * c.1 * c.2.1, 2 * c.2.2 * (c.2.1 - c.1),
          c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2 + 2 * c.1 * c.2.1) := by rfl

/-- Exact integer quadratic polynomial specialization of `PaperLib.Polygon.hexCosInfDistSq` for
semi-regular parameters `(p, q, r_cos) = (1 - 2 * r², r, -r)`. -/
theorem hexCosInfDistSq_semiRegular (r : ℝ) (z : ℤ × ℤ) :
    hexCosInfDistSq (1 - 2 * r ^ 2) r (-r) z =
      let c := hexSRPolyCoeff z
      ((c.1 : ℝ) * r ^ 2 + (c.2.1 : ℝ) * r + (c.2.2 : ℝ)) / 4 := by
  rw [hexCosInfDistSq_def, hexSRPolyCoeff_def]
  dsimp only
  set n := if z.2 < 0 ∨ (z.2 = 0 ∧ z.1 < 0) then -z else z
  by_cases hn0 : n = 0
  · simp [hn0]
  · rw [ite_eq_right hn0, ite_eq_right hn0]
    by_cases hj0 : n.2 = 0
    · rw [ite_eq_left hj0, ite_eq_left hj0]; push_cast; ring
    · rw [ite_eq_right hj0, ite_eq_right hj0]
      by_cases hi0 : n.1 = 0
      · rw [ite_eq_left hi0, ite_eq_left (Or.inl hi0)]; push_cast; ring
      · rw [ite_eq_right hi0]
        by_cases hij0 : n.1 + n.2 = 0
        · rw [ite_eq_left hij0, ite_eq_left (Or.inr hij0)]; push_cast; ring
        · rw [ite_eq_right hij0, ite_eq_right (not_or.mpr ⟨hi0, hij0⟩)]
          by_cases h1 : 1 ≤ n.1 ∧ 1 ≤ n.2
          · rw [ite_eq_left h1, ite_eq_left h1, hexCosQuad_def]; push_cast; ring
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : n.1 ≤ -1 ∧ 1 ≤ n.1 + n.2
            · rw [ite_eq_left h2, ite_eq_left h2, hexCosQuad_def]; push_cast; ring
            · rw [ite_eq_right h2, ite_eq_right h2, hexCosQuad_def]; push_cast; ring

/-- Exact integer quadratic specialization of `pairInfDist` for semi-regular half-open
tiles (`0 < r < 1`). -/
theorem sq_pairInfDist_halfOpenHexTile_semiRegular {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (z w : ℤ × ℤ) :
    pairInfDist (halfOpenHexTile (Real.sqrt (1 - r ^ 2)) 0 z)
        (halfOpenHexTile (Real.sqrt (1 - r ^ 2)) 0 w) ^ 2 =
      let c := hexSRPolyCoeff (w - z)
      ((c.1 : ℝ) * r ^ 2 + (c.2.1 : ℝ) * r + (c.2.2 : ℝ)) / 4 := by
  have hp := isRectilinearHexParam_semiRegularHexagon hr0 hr1
  rw [hp.sq_pairInfDist_halfOpenHexTile_eq]
  have htrip := hexCosineTriple_semiRegular hr0.le hr1.le
  rw [hexCosineTriple_def, Prod.mk.injEq, Prod.mk.injEq] at htrip
  rcases htrip with ⟨hp_eq, hq_eq, hr_eq⟩
  rw [hp_eq, hq_eq, hr_eq]
  exact hexCosInfDistSq_semiRegular r (w - z)

end TileInfDist

/-! ### Section 2: Coset `k`-Colourings and Strict Boundary Separation -/

section CosetColoring

/-- Unique half-open tile index `z : ℤ × ℤ` containing `x` (returning `0` if none contains `x`). -/
noncomputable def hexTileIndex (x₀ x₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℤ × ℤ := by
  classical
  exact if hx : ∃ z : ℤ × ℤ, x ∈ halfOpenHexTile x₀ x₂ z then hx.choose else 0

/-- Definitional unfolding of `PaperLib.Polygon.hexTileIndex`. -/
theorem hexTileIndex_def (x₀ x₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hexTileIndex x₀ x₂ x = (by
      classical
      exact if hx : ∃ z : ℤ × ℤ, x ∈ halfOpenHexTile x₀ x₂ z then hx.choose else 0) := by
  rfl

/-- For valid parameters, `x` always lies in `halfOpenHexTile x₀ x₂ (hexTileIndex x₀ x₂ x)`. -/
theorem IsRectilinearHexParam.mem_halfOpenHexTile_hexTileIndex {x₀ x₂ : ℝ}
    (h : IsRectilinearHexParam x₀ x₂) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ halfOpenHexTile x₀ x₂ (hexTileIndex x₀ x₂ x) := by
  have hex : ∃ z : ℤ × ℤ, x ∈ halfOpenHexTile x₀ x₂ z :=
    (h.existsUnique_mem_halfOpenHexTile x).exists
  rw [hexTileIndex_def, dite_eq_left hex]
  exact hex.choose_spec

/-- Characterization `hexTileIndex x₀ x₂ x = z ↔ x ∈ halfOpenHexTile x₀ x₂ z`. -/
theorem IsRectilinearHexParam.hexTileIndex_eq_iff {x₀ x₂ : ℝ}
    (h : IsRectilinearHexParam x₀ x₂) (x : EuclideanSpace ℝ (Fin 2)) (z : ℤ × ℤ) :
    hexTileIndex x₀ x₂ x = z ↔ x ∈ halfOpenHexTile x₀ x₂ z := by
  refine ⟨fun heq ↦ heq ▸ h.mem_halfOpenHexTile_hexTileIndex x, fun hx ↦ ?_⟩
  obtain ⟨u, _, hu⟩ := h.existsUnique_mem_halfOpenHexTile x
  exact (hu _ (h.mem_halfOpenHexTile_hexTileIndex x)).trans (hu _ hx).symm

/-- Coset `k`-colouring `ℝ² → (ℤ × ℤ) ⧸ L` sending each point in `halfOpenHexTile x₀ x₂ z` to the
coset `z + L`. -/
noncomputable def hexCosetColoring (x₀ x₂ : ℝ) (L : AddSubgroup (ℤ × ℤ))
    (x : EuclideanSpace ℝ (Fin 2)) : (ℤ × ℤ) ⧸ L :=
  QuotientAddGroup.mk (hexTileIndex x₀ x₂ x)

/-- Definitional unfolding of `PaperLib.Polygon.hexCosetColoring`. -/
theorem hexCosetColoring_def (x₀ x₂ : ℝ) (L : AddSubgroup (ℤ × ℤ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    hexCosetColoring x₀ x₂ L x = QuotientAddGroup.mk (hexTileIndex x₀ x₂ x) := by rfl

/-- Evaluation of `PaperLib.Polygon.hexCosetColoring` on points in `halfOpenHexTile x₀ x₂ z`. -/
theorem IsRectilinearHexParam.hexCosetColoring_eq_of_mem {x₀ x₂ : ℝ}
    (h : IsRectilinearHexParam x₀ x₂) (L : AddSubgroup (ℤ × ℤ)) {z : ℤ × ℤ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfOpenHexTile x₀ x₂ z) :
    hexCosetColoring x₀ x₂ L x = QuotientAddGroup.mk z := by
  rw [hexCosetColoring_def, (h.hexTileIndex_eq_iff x z).mpr hx]

private lemma pairInfDist_halfOpenHexTile_lt_dist {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂)
    {zx zy : ℤ × ℤ} (hneq : zx ≠ zy) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ halfOpenHexTile x₀ x₂ zx) (hy : y ∈ halfOpenHexTile x₀ x₂ zy) :
    pairInfDist (halfOpenHexTile x₀ x₂ zx) (halfOpenHexTile x₀ x₂ zy) < dist x y := by
  have hle : pairInfDist (halfOpenHexTile x₀ x₂ zx) (halfOpenHexTile x₀ x₂ zy) ≤ dist x y :=
    pairInfDist_le_dist_of_mem hx hy
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hx₀' : x - hexLatticeVec x₀ x₂ zx ∈ halfOpenBaseHexTile x₀ x₂ := by
    rwa [halfOpenHexTile_def, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm,
      ← sub_eq_add_neg] at hx
  have hy₀' : y - hexLatticeVec x₀ x₂ zy ∈ halfOpenBaseHexTile x₀ x₂ := by
    rwa [halfOpenHexTile_def, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm,
      ← sub_eq_add_neg] at hy
  set x₀' := x - hexLatticeVec x₀ x₂ zx
  set y₀' := y - hexLatticeVec x₀ x₂ zy
  set u := hexLatticeVec x₀ x₂ (zy - zx)
  set w := x₀' - y₀'
  have hx₀_hull : x₀' ∈ (rectilinearHexagon x₀ x₂).hull ℝ := (mem_halfOpenBaseHexTile_iff.mp hx₀').1
  have hy₀_hull : y₀' ∈ (rectilinearHexagon x₀ x₂).hull ℝ := (mem_halfOpenBaseHexTile_iff.mp hy₀').1
  have hw_mem : w ∈ (2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ := by
    rw [← hull_sub_hull_rectilinearHexagon]
    exact Set.sub_mem_sub hx₀_hull hy₀_hull
  have hdist_uw : dist u w = dist x y := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev x y]
    congr 1; dsimp [u, w, x₀', y₀']; rw [hexLatticeVec_sub]; abel
  have hinf_eq : Metric.infDist u ((2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ) = dist u w := by
    rw [← h.pairInfDist_halfOpenHexTile_eq zx zy, heq, hdist_uw]
  have hinf_pos : 0 < Metric.infDist u ((2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ) := by
    refine lt_of_le_of_ne Metric.infDist_nonneg ?_
    intro h0
    have h0' : dist u w = 0 := hinf_eq.symm.trans h0.symm
    rw [dist_eq_zero] at h0'
    have hxy : x = y := by
      have hsub : y - x = 0 := by
        calc y - x = u - w := by dsimp [u, w, x₀', y₀']; rw [hexLatticeVec_sub]; abel
          _ = 0 := sub_eq_zero.mpr h0'
      exact (sub_eq_zero.mp hsub).symm
    exact (Set.disjoint_left.mp (h.pairwise_disjoint_halfOpenHexTile hneq) hx) (hxy ▸ hy)
  have hhalf_w_not_int : (1 / 2 : ℝ) • w ∉ interior ((rectilinearHexagon x₀ x₂).hull ℝ) := by
    intro hw_int
    have h2_open : w ∈ interior ((2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ) := by
      let f := (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero :
        EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
      have himg : f '' (rectilinearHexagon x₀ x₂).hull ℝ =
          (2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ := by
        ext a; simp [f, Set.mem_smul_set]
      rw [← himg, ← f.image_interior]
      refine ⟨(1 / 2 : ℝ) • w, hw_int, ?_⟩
      simp [f, smul_smul]
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h2_open)
    have hduw_pos : 0 < dist u w := by linarith
    set t := min (1 / 2 : ℝ) (ε / (2 * dist u w))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set w' := w + t • (u - w)
    have hw'_mem : w' ∈ (2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ := by
      refine interior_subset (hball (Metric.mem_ball.mpr ?_))
      rw [dist_eq_norm, show w' - w = t • (u - w) by simp [w'], norm_smul,
        Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
      calc t * dist u w ≤ (ε / (2 * dist u w)) * dist u w :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
        _ = ε / 2 := by field_simp [hduw_pos.ne']
        _ < ε := half_lt_self hε
    have hle' := Metric.infDist_le_dist_of_mem (x := u) hw'_mem
    have hlt' : dist u w' < dist u w := by
      rw [dist_eq_norm, show u - w' = (1 - t) • (u - w) by dsimp [w']; module, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr ht_lt.le), ← dist_eq_norm]
      nlinarith
    linarith
  obtain ⟨g, hg_ne, hx_tile, hy_tile⟩ :=
    h.exists_mem_closedHexTile_of_boundary_two_smul hx₀_hull hy₀_hull hhalf_w_not_int
  rcases lt_trichotomy (toLex g) (toLex (0 : ℤ × ℤ)) with hlt | heq_lex | hgt
  · exact (mem_halfOpenBaseHexTile_iff.mp hx₀').2 g hlt hx_tile
  · exact hg_ne (toLex.injective heq_lex)
  · have hneg_lt : toLex (-g) < toLex (0 : ℤ × ℤ) := by
      rcases g with ⟨ga, gb⟩
      simp only [Prod.Lex.toLex_lt_toLex, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero,
        Prod.snd_zero] at hgt ⊢
      omega
    exact (mem_halfOpenBaseHexTile_iff.mp hy₀').2 (-g) hneg_lt hy_tile

/-- Coset `k`-colouring strict separation: any two points `x, y` sharing the same colour under
`PaperLib.Polygon.hexCosetColoring x₀ x₂ L` satisfy `dist x y < 1` (when in the same tile) or
`d < dist x y` (when in distinct tiles, provided `d ≤ infDist (Λ_H(z), 2 • conv(H))` for all
`z ∈ L \ {0}`). -/
theorem IsRectilinearHexParam.dist_lt_one_or_gt_of_hexCosetColoring_eq {x₀ x₂ : ℝ}
    (h : IsRectilinearHexParam x₀ x₂) (L : AddSubgroup (ℤ × ℤ)) {d : ℝ}
    (hd : ∀ z ∈ L, z ≠ 0 → d ≤ Metric.infDist (hexLatticeVec x₀ x₂ z)
      ((2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ))
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : hexCosetColoring x₀ x₂ L x = hexCosetColoring x₀ x₂ L y) :
    dist x y < 1 ∨ d < dist x y := by
  set zx := hexTileIndex x₀ x₂ x
  set zy := hexTileIndex x₀ x₂ y
  have hx : x ∈ halfOpenHexTile x₀ x₂ zx := h.mem_halfOpenHexTile_hexTileIndex x
  have hy : y ∈ halfOpenHexTile x₀ x₂ zy := h.mem_halfOpenHexTile_hexTileIndex y
  by_cases hsame : zx = zy
  · exact Or.inl (h.dist_lt_one_of_mem_halfOpenHexTile hx (hsame ▸ hy))
  · refine Or.inr ?_
    have hzL : zy - zx ∈ L := by
      have hq : QuotientAddGroup.mk zx = (QuotientAddGroup.mk zy : (ℤ × ℤ) ⧸ L) := hxy
      rw [QuotientAddGroup.eq, neg_add_eq_sub] at hq
      exact hq
    have hz0 : zy - zx ≠ 0 := sub_ne_zero.mpr (Ne.symm hsame)
    have hd_le := hd (zy - zx) hzL hz0
    rw [← h.pairInfDist_halfOpenHexTile_eq zx zy] at hd_le
    exact hd_le.trans_lt (pairInfDist_halfOpenHexTile_lt_dist h hsame hx hy)

/-- Forbidden-distance corollary of
`IsRectilinearHexParam.dist_lt_one_or_gt_of_hexCosetColoring_eq`: when `1 ≤ d`, no two points of
the same colour lie at distance `1`, at distance `d`, or in `[1, d)`. -/
theorem IsRectilinearHexParam.dist_ne_one_and_not_mem_Ico_of_hexCosetColoring_eq {x₀ x₂ : ℝ}
    (h : IsRectilinearHexParam x₀ x₂) (L : AddSubgroup (ℤ × ℤ)) {d : ℝ} (hd1 : 1 ≤ d)
    (hd : ∀ z ∈ L, z ≠ 0 → d ≤ Metric.infDist (hexLatticeVec x₀ x₂ z)
      ((2 : ℝ) • (rectilinearHexagon x₀ x₂).hull ℝ))
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : hexCosetColoring x₀ x₂ L x = hexCosetColoring x₀ x₂ L y) :
    dist x y ≠ 1 ∧ dist x y ≠ d ∧ dist x y ∉ Set.Ico 1 d := by
  rcases h.dist_lt_one_or_gt_of_hexCosetColoring_eq L hd hxy with hlt | hgt
  · exact ⟨hlt.ne, (hlt.trans_le hd1).ne, fun hmem ↦ not_le_of_gt hlt hmem.1⟩
  · exact ⟨(lt_of_le_of_lt hd1 hgt).ne', hgt.ne', fun hmem ↦ not_le_of_gt hgt hmem.2.le⟩

end CosetColoring

end PaperLib.Polygon
