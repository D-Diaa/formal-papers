module

public import PaperLib.Geometry.MetricMagnitude.FormalMagnitude
public import PaperLib.Geometry.MetricMagnitude.HomogeneousJoin
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Formal Homogeneous Join Formulas, Complete Bipartite Graphs, and Forests

This module develops the formal generating-function and rational-function (`GenRat`) theory of
magnitude for finite homogeneous metric spaces, metric joins, complete bipartite graphs
$K_{m, n}$, and finite acyclic graphs (forests and trees), together with the corresponding
small-scale magnitude limits:

1. **Formal normalized distance generating function (`Metric.formalAvgDistGenFun`)**:
   $N_X^{\mathrm{form}}(q) = |X|^{-1} \sum_{x' \in X} q^{d(x_0, x')}$ in `GenRat`,
   basepoint independence on homogeneous spaces (`Metric.formalAvgDistGenFun_eq_of_isHomogeneous`),
   universal scale definition (`Metric.formalAvgDistGenFun_isDefinedAt`), recovery of
   `Metric.avgDistGenFun` (`Metric.evalGenRat_formalAvgDistGenFun`), nonvanishing on finite metric
   spaces (`Metric.formalAvgDistGenFun_ne_zero`), and explicit evaluation on
   `Metric.EquidistantSpace` (`Metric.formalAvgDistGenFun_equidistantSpace`).
2. **Formal Speyer formula**: constant formal weighting `Metric.isFormalWeighting_homogeneous` and
   `Metric.formalMag_of_isHomogeneous` ($\mathrm{Mag}(X) = N_X^{\mathrm{form}}(q)^{-1}$).
3. **Formal magnitude of the join of two homogeneous spaces**: nonvanishing of the $2 \times 2$
   block determinant `Metric.formalAvgDistGenFun_mul_sub_sq_ne_zero`, explicit partwise weighting
   `Metric.formalMetricJoinWeighting`, `Metric.isFormalWeighting_metricJoin`, and
   `Metric.formalMag_metricJoin`.
4. **Complete bipartite graphs $K_{m, n}$**: closed-form formal magnitude
   `Metric.formalMag_completeBipartiteGraph` via the isometric equivalence $X_2^m * X_2^n \simeq_i
   K_{m, n}$, and `Metric.hasSmallScaleMagnitudeLimit_one_completeBipartiteGraph`
   (handling both $(m - 1)(n - 1) \neq 1$ and $K_{2, 2}$).
5. **Finite forests and trees (extended-metric formal magnitude)**: extended-metric formal
   similarity matrix `Metric.graphFormalSimilarityMatrix`, real extended-metric similarity matrix
   `Metric.graphSimilarityMatrix` and magnitude `Metric.graphMagnitude`, Leinster's explicit forest
   weighting `Metric.forestFormalWeighting`, `Metric.isFormalWeighting_forest`,
   `Metric.graphFormalMag_of_isAcyclic`, small-scale connected-component limit
   `Metric.tendsto_graphMagnitude_of_isAcyclic`, and tree corollaries `Metric.formalMag_of_isTree`
   and `Metric.hasSmallScaleMagnitudeLimit_one_of_isTree_via_formalMag`.

## Main declarations

* `Metric.formalAvgDistGenFun`, `Metric.formalAvgDistGenFun_def`,
  `Metric.formalAvgDistGenFun_eq_of_isHomogeneous`, `Metric.formalAvgDistGenFun_isDefinedAt`,
  `Metric.evalGenRat_formalAvgDistGenFun`, `Metric.formalAvgDistGenFun_ne_zero`,
  `Metric.formalAvgDistGenFun_equidistantSpace`.
* `Metric.isFormalWeighting_homogeneous`, `Metric.formalMag_of_isHomogeneous`.
* `Metric.formalAvgDistGenFun_mul_sub_sq_ne_zero`, `Metric.formalMetricJoinWeighting`,
  `Metric.formalMetricJoinWeighting_def`, `Metric.formalMetricJoinWeighting_inl`,
  `Metric.formalMetricJoinWeighting_inr`, `Metric.isFormalWeighting_metricJoin`,
  `Metric.formalMag_metricJoin`.
* `Metric.instDecidableEqWithGraphDistFromVert`, `Metric.instFintypeWithGraphDistFromVert`,
  `Metric.instNonemptyWithGraphDistFromVert`, `Metric.formalMag_completeBipartiteGraph`,
  `Metric.hasSmallScaleMagnitudeLimit_one_completeBipartiteGraph`.
* `Metric.graphFormalSimilarityMatrix`, `Metric.graphFormalSimilarityMatrix_def`,
  `Metric.graphFormalSimilarityMatrix_apply`,
  `Metric.genPolyConstTerm_det_graphFormalSimilarityMatrix`,
  `Metric.det_graphFormalSimilarityMatrix_ne_zero`,
  `Metric.isUnit_graphFormalSimilarityMatrix_genRat`, `Metric.graphFormalMag`,
  `Metric.graphFormalMag_def`, `Metric.graphFormalMag_eq_formalMag`,
  `Metric.graphSimilarityMatrix`, `Metric.graphSimilarityMatrix_def`,
  `Metric.graphSimilarityMatrix_apply`, `Metric.graphMagnitude`, `Metric.graphMagnitude_def`,
  `Metric.forestFormalWeighting`, `Metric.forestFormalWeighting_def`,
  `Metric.isFormalWeighting_forest`, `Metric.graphFormalMag_of_isAcyclic`,
  `Metric.tendsto_graphMagnitude_of_isAcyclic`, `Metric.formalMag_of_isTree`,
  `Metric.hasSmallScaleMagnitudeLimit_one_of_isTree_via_formalMag`.
-/

@[expose] public section

open Filter Matrix Set PaperLib
open scoped Topology

namespace Metric

/-! ### 1. Formal normalized distance generating function $N_X^{\mathrm{form}}(q)$ -/

section FormalAvgDistGenFun

/-- The formal normalized distance generating function
$N_X^{\mathrm{form}}(q) = |X|^{-1} \sum_{x' \in X} q^{d(x_0, x')} \in \mathbb{Q}(q^{\mathbb{R}})$
of a nonempty finite pseudo-metric space `X`. -/
noncomputable def formalAvgDistGenFun (X : Type*) [PseudoMetricSpace X] [Fintype X]
    [Nonempty X] : GenRat :=
  (Fintype.card X : GenRat)⁻¹ *
    ∑ x' : X, genRatMonomial ⟨dist (Classical.arbitrary X) x', dist_nonneg⟩

/-- Definitional unfolding of `Metric.formalAvgDistGenFun`. -/
lemma formalAvgDistGenFun_def (X : Type*) [PseudoMetricSpace X] [Fintype X] [Nonempty X] :
    formalAvgDistGenFun X =
      (Fintype.card X : GenRat)⁻¹ *
        ∑ x' : X, genRatMonomial ⟨dist (Classical.arbitrary X) x', dist_nonneg⟩ := rfl

private lemma nnreal_dist_eq_nndist {X : Type*} [PseudoMetricSpace X] (x y : X) :
    NNReal.mk (dist x y) dist_nonneg = nndist x y :=
  NNReal.eq (coe_nndist x y).symm

private lemma toNNReal_dist {X : Type*} [PseudoMetricSpace X] (x y : X) :
    (dist x y).toNNReal = NNReal.mk (dist x y) dist_nonneg :=
  NNReal.eq (Real.coe_toNNReal (dist x y) dist_nonneg)

/-- On a finite nonempty homogeneous pseudo-metric space `X`, `formalAvgDistGenFun X` equals
`(|X| : GenRat)⁻¹ * ∑ x' : X, genRatMonomial ⟨dist x x', dist_nonneg⟩` for any `x : X`. -/
theorem formalAvgDistGenFun_eq_of_isHomogeneous {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [Nonempty X] (hX : IsHomogeneous X) (x : X) :
    formalAvgDistGenFun X =
      (Fintype.card X : GenRat)⁻¹ * ∑ x' : X, genRatMonomial ⟨dist x x', dist_nonneg⟩ := by
  rw [formalAvgDistGenFun_def]
  congr 1
  have hsum := hX.sum_eq (fun d : ℝ ↦ genRatMonomial d.toNNReal) (Classical.arbitrary X) x
  have hlhs :
      (∑ x' : X, genRatMonomial (dist (Classical.arbitrary X) x').toNNReal) =
        ∑ x' : X, genRatMonomial (NNReal.mk (dist (Classical.arbitrary X) x') dist_nonneg) :=
    Finset.sum_congr rfl fun x' _ ↦ congrArg genRatMonomial (toNNReal_dist _ x')
  have hrhs :
      (∑ x' : X, genRatMonomial (dist x x').toNNReal) =
        ∑ x' : X, genRatMonomial (NNReal.mk (dist x x') dist_nonneg) :=
    Finset.sum_congr rfl fun x' _ ↦ congrArg genRatMonomial (toNNReal_dist x x')
  rw [hlhs, hrhs] at hsum
  exact hsum

private noncomputable def distSumGenPoly (X : Type*) [PseudoMetricSpace X] [Fintype X]
    (x₀ : X) : GenPoly :=
  ∑ x' : X, genPolyMonomial (NNReal.mk (dist x₀ x') dist_nonneg)

private lemma formalAvgDistGenFun_eq_div_card (X : Type*) [PseudoMetricSpace X] [Fintype X]
    [Nonempty X] :
    formalAvgDistGenFun X =
      algebraMap GenPoly GenRat (distSumGenPoly X (Classical.arbitrary X)) /
        algebraMap GenPoly GenRat (Fintype.card X : GenPoly) := by
  rw [formalAvgDistGenFun_def, distSumGenPoly, map_sum, map_natCast, div_eq_inv_mul]
  rfl

private lemma genPolyConstTerm_distSumGenPoly {X : Type*} [MetricSpace X] [Fintype X]
    (x₀ : X) : genPolyConstTerm (distSumGenPoly X x₀) = 1 := by
  classical
  rw [distSumGenPoly, map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
  have hdiag : genPolyConstTerm (genPolyMonomial (NNReal.mk (dist x₀ x₀) dist_nonneg)) = 1 := by
    have hz : NNReal.mk (dist x₀ x₀) dist_nonneg = (0 : NNReal) := NNReal.eq (dist_self x₀)
    rw [hz, genPolyMonomial_zero, map_one]
  have hoff :
      ∑ x' ∈ Finset.univ.erase x₀,
        genPolyConstTerm (genPolyMonomial (NNReal.mk (dist x₀ x') dist_nonneg)) = 0 := by
    refine Finset.sum_eq_zero fun x' hx' ↦ ?_
    have hne : x₀ ≠ x' := (Finset.ne_of_mem_erase hx').symm
    have hpos : NNReal.mk (dist x₀ x') dist_nonneg ≠ (0 : NNReal) := fun h0 ↦
      hne (dist_eq_zero.mp (congrArg NNReal.toReal h0))
    exact genPolyConstTerm_monomial_of_ne_zero hpos
  rw [hdiag, hoff, add_zero]

/-- For every finite nonempty pseudo-metric space `X`, `formalAvgDistGenFun X` is defined at
every positive scale `0 < q`. -/
@[simp]
theorem formalAvgDistGenFun_isDefinedAt (X : Type*) [PseudoMetricSpace X] [Fintype X]
    [Nonempty X] (q : ℝ) (hq : 0 < q) :
    (formalAvgDistGenFun X).IsDefinedAt q hq := by
  rw [formalAvgDistGenFun_eq_div_card]
  refine GenRat.isDefinedAt_div_of_ne_zero hq _ ?_
  rw [evalGenPoly_natCast]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- Evaluating `formalAvgDistGenFun X` at any positive scale `0 < q` recovers
`Metric.avgDistGenFun X q`. -/
@[simp, grind =]
theorem evalGenRat_formalAvgDistGenFun (X : Type*) [PseudoMetricSpace X] [Fintype X] [Nonempty X]
    (q : ℝ) (hq : 0 < q) :
    evalGenRat q hq (formalAvgDistGenFun X) = avgDistGenFun X q := by
  rw [formalAvgDistGenFun_def, avgDistGenFun_def]
  have hcard_ne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv_def : ((Fintype.card X : GenRat)⁻¹).IsDefinedAt q hq := by
    rw [inv_eq_one_div]
    exact (GenRat.isDefinedAt_one q hq).div (GenRat.isDefinedAt_natCast _ q hq)
      (by simp [hcard_ne])
  let f : X → GenRat := fun x' ↦ genRatMonomial (NNReal.mk (dist (Classical.arbitrary X) x')
    dist_nonneg)
  have hsum_def : (∑ x' : X, f x').IsDefinedAt q hq :=
    GenRat.IsDefinedAt.sum Finset.univ fun x' _ ↦ GenRat.isDefinedAt_genRatMonomial _ q hq
  change evalGenRat q hq ((Fintype.card X : GenRat)⁻¹ * ∑ x' : X, f x') = _
  rw [evalGenRat_mul hq hinv_def hsum_def, inv_eq_one_div,
    evalGenRat_div_of_isDefinedAt hq (GenRat.isDefinedAt_one q hq)
      (GenRat.isDefinedAt_natCast _ q hq) (by simp [hcard_ne]),
    evalGenRat_one, evalGenRat_natCast, one_div,
    evalGenRat_sum Finset.univ hq fun x' _ ↦ GenRat.isDefinedAt_genRatMonomial _ q hq]
  congr 1
  exact Finset.sum_congr rfl fun x' _ ↦ evalGenRat_genRatMonomial q hq _

/-- On any finite nonempty metric space `X`, `formalAvgDistGenFun X` is nonzero in `GenRat`. -/
theorem formalAvgDistGenFun_ne_zero (X : Type*) [MetricSpace X] [Fintype X] [Nonempty X] :
    formalAvgDistGenFun X ≠ 0 := by
  rw [formalAvgDistGenFun_eq_div_card]
  have hnum : distSumGenPoly X (Classical.arbitrary X) ≠ 0 := fun h0 ↦ by
    have hc := genPolyConstTerm_distSumGenPoly (Classical.arbitrary X)
    rw [h0, map_zero] at hc
    exact zero_ne_one hc
  have hnum_rat : algebraMap GenPoly GenRat (distSumGenPoly X (Classical.arbitrary X)) ≠ 0 := by
    rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]
    exact hnum
  have hden_rat : algebraMap GenPoly GenRat (Fintype.card X : GenPoly) ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact div_ne_zero hnum_rat hden_rat

/-- Explicit formula for `formalAvgDistGenFun` on the equidistant metric space
`EquidistantSpace n r`:
$N_{X_r^n}^{\mathrm{form}}(q) = (1 + (n - 1) q^r) / n$. -/
theorem formalAvgDistGenFun_equidistantSpace (n : ℕ) [NeZero n] {r : ℝ} [hr : Fact (0 < r)] :
    formalAvgDistGenFun (EquidistantSpace n r) =
      (1 + ((n : GenRat) - 1) * genRatMonomial ⟨r, hr.out.le⟩) / (n : GenRat) := by
  let x₀ : EquidistantSpace n r := ⟨0⟩
  rw [formalAvgDistGenFun_eq_of_isHomogeneous (isHomogeneous_equidistantSpace n) x₀,
    card_equidistantSpace, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
  have hdiag :
      genRatMonomial (NNReal.mk (dist x₀ x₀) dist_nonneg) = 1 := by
    have hz : NNReal.mk (dist x₀ x₀) dist_nonneg = (0 : NNReal) := NNReal.eq (dist_self x₀)
    rw [hz, genRatMonomial_zero]
  have herase :
      ∑ x' ∈ Finset.univ.erase x₀, genRatMonomial (NNReal.mk (dist x₀ x') dist_nonneg) =
        ((n : GenRat) - 1) * genRatMonomial (NNReal.mk r hr.out.le) := by
    have hcongr :
        ∑ x' ∈ Finset.univ.erase x₀, genRatMonomial (NNReal.mk (dist x₀ x') dist_nonneg) =
          ∑ _x' ∈ Finset.univ.erase x₀, genRatMonomial (NNReal.mk r hr.out.le) :=
      Finset.sum_congr rfl fun x' hx' ↦ by
        have hne : x₀ ≠ x' := (Finset.ne_of_mem_erase hx').symm
        congr 1
        exact NNReal.eq (by simp [dist_equidistantSpace, hne])
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ,
      card_equidistantSpace, nsmul_eq_mul, Nat.cast_sub NeZero.one_le, Nat.cast_one]
  change (n : GenRat)⁻¹ *
      (genRatMonomial (NNReal.mk (dist x₀ x₀) dist_nonneg) +
        ∑ x' ∈ Finset.univ.erase x₀, genRatMonomial (NNReal.mk (dist x₀ x') dist_nonneg)) = _
  rw [hdiag, herase, div_eq_inv_mul]
  rfl

end FormalAvgDistGenFun

/-! ### 2. Formal Speyer formula for finite homogeneous metric spaces -/

section FormalSpeyer

/-- On any finite nonempty homogeneous metric space `X`, the constant vector
`fun _ ↦ ((Fintype.card X : GenRat) * formalAvgDistGenFun X)⁻¹` is a formal weighting. -/
theorem isFormalWeighting_homogeneous {X : Type*} [MetricSpace X] [Fintype X] [Nonempty X]
    (hX : IsHomogeneous X) :
    IsFormalWeighting X (fun _ ↦ ((Fintype.card X : GenRat) * formalAvgDistGenFun X)⁻¹) := by
  have hcard : (Fintype.card X : GenRat) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hN : formalAvgDistGenFun X ≠ 0 := formalAvgDistGenFun_ne_zero X
  rw [isFormalWeighting_iff_sum]
  intro x
  rw [← Finset.sum_mul]
  have hsum : ∑ y : X, genRatMonomial (nndist x y) =
      (Fintype.card X : GenRat) * formalAvgDistGenFun X := by
    have hrow := formalAvgDistGenFun_eq_of_isHomogeneous hX x
    have hcongr :
        (∑ y : X, genRatMonomial (NNReal.mk (dist x y) dist_nonneg)) =
          ∑ y : X, genRatMonomial (nndist x y) :=
      Finset.sum_congr rfl fun y _ ↦ congrArg genRatMonomial (nnreal_dist_eq_nndist x y)
    change formalAvgDistGenFun X =
      (Fintype.card X : GenRat)⁻¹ *
        ∑ y : X, genRatMonomial (NNReal.mk (dist x y) dist_nonneg) at hrow
    rw [hcongr] at hrow
    rw [hrow, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
  rw [hsum, mul_inv_cancel₀ (mul_ne_zero hcard hN)]

/-- **Formal Speyer formula**: on any finite nonempty homogeneous metric space `X`,
$\mathrm{Mag}(X) = N_X^{\mathrm{form}}(q)^{-1}$ in `GenRat`. -/
theorem formalMag_of_isHomogeneous {X : Type*} [MetricSpace X] [Fintype X] [DecidableEq X]
    [Nonempty X] (hX : IsHomogeneous X) :
    formalMag X = (formalAvgDistGenFun X)⁻¹ := by
  have hcard : (Fintype.card X : GenRat) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [formalMag_eq_sum_of_isFormalWeighting (isFormalWeighting_homogeneous hX),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ hcard, one_mul]

end FormalSpeyer

/-! ### 3. Formal magnitude of the join of two homogeneous metric spaces -/

section FormalMetricJoin

/-- On any pair of finite nonempty metric spaces `X` and `Y`, the $2 \times 2$ block determinant
$N_X^{\mathrm{form}}(q) N_Y^{\mathrm{form}}(q) - q^2$ is nonzero in `GenRat`. -/
theorem formalAvgDistGenFun_mul_sub_sq_ne_zero (X Y : Type*) [MetricSpace X] [MetricSpace Y]
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    formalAvgDistGenFun X * formalAvgDistGenFun Y - genRatMonomial 1 ^ 2 ≠ 0 := by
  let PX : GenPoly := distSumGenPoly X (Classical.arbitrary X)
  let PY : GenPoly := distSumGenPoly Y (Classical.arbitrary Y)
  let cX : GenPoly := (Fintype.card X : GenPoly)
  let cY : GenPoly := (Fintype.card Y : GenPoly)
  let F : GenPoly := PX * PY - cX * cY * genPolyMonomial 1 ^ 2
  have hcF : genPolyConstTerm F = 1 := by
    dsimp [F]
    rw [map_sub, map_mul, map_mul, map_mul, map_pow,
      genPolyConstTerm_distSumGenPoly, genPolyConstTerm_distSumGenPoly,
      genPolyConstTerm_monomial_of_ne_zero one_ne_zero]
    ring
  have hF_ne : F ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hcF; exact zero_ne_one hcF
  have hF_rat : algebraMap GenPoly GenRat F ≠ 0 := by
    rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]
    exact hF_ne
  have hcX_rat : (Fintype.card X : GenRat) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcY_rat : (Fintype.card Y : GenRat) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq :
      (Fintype.card X : GenRat) * (Fintype.card Y : GenRat) *
          (formalAvgDistGenFun X * formalAvgDistGenFun Y - genRatMonomial 1 ^ 2) =
        algebraMap GenPoly GenRat F := by
    rw [formalAvgDistGenFun_eq_div_card X, formalAvgDistGenFun_eq_div_card Y,
      map_natCast, map_natCast]
    have hF_eq :
        algebraMap GenPoly GenRat F =
          algebraMap GenPoly GenRat PX * algebraMap GenPoly GenRat PY -
            (Fintype.card X : GenRat) * (Fintype.card Y : GenRat) * genRatMonomial 1 ^ 2 := by
      dsimp [F, cX, cY]
      rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_natCast, map_natCast,
        ← genRatMonomial_def]
    rw [hF_eq]
    field_simp [hcX_rat, hcY_rat]
    rfl
  intro h0
  rw [h0, mul_zero] at heq
  exact hF_rat heq.symm

/-- Explicit partwise-constant formal weighting on `MetricJoin X Y` solving the reduced
$2 \times 2$ system over `GenRat`. -/
noncomputable def formalMetricJoinWeighting (X Y : Type*) [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    MetricJoin X Y → GenRat :=
  fun z ↦
    match z.toSum with
    | Sum.inl _ =>
        (formalAvgDistGenFun Y - genRatMonomial 1) /
          ((Fintype.card X : GenRat) *
            (formalAvgDistGenFun X * formalAvgDistGenFun Y - genRatMonomial 1 ^ 2))
    | Sum.inr _ =>
        (formalAvgDistGenFun X - genRatMonomial 1) /
          ((Fintype.card Y : GenRat) *
            (formalAvgDistGenFun X * formalAvgDistGenFun Y - genRatMonomial 1 ^ 2))

/-- Definitional unfolding of `Metric.formalMetricJoinWeighting`. -/
lemma formalMetricJoinWeighting_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (z : MetricJoin X Y) :
    formalMetricJoinWeighting X Y z =
      match z.toSum with
      | Sum.inl _ =>
          (formalAvgDistGenFun Y - genRatMonomial 1) /
            ((Fintype.card X : GenRat) *
              (formalAvgDistGenFun X * formalAvgDistGenFun Y - genRatMonomial 1 ^ 2))
      | Sum.inr _ =>
          (formalAvgDistGenFun X - genRatMonomial 1) /
            ((Fintype.card Y : GenRat) *
              (formalAvgDistGenFun X * formalAvgDistGenFun Y - genRatMonomial 1 ^ 2)) := rfl

/-- Left-part value of `Metric.formalMetricJoinWeighting`. -/
@[simp, grind =]
theorem formalMetricJoinWeighting_inl {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (x : X) :
    formalMetricJoinWeighting X Y (MetricJoin.inl x) =
      (formalAvgDistGenFun Y - genRatMonomial 1) /
        ((Fintype.card X : GenRat) *
          (formalAvgDistGenFun X * formalAvgDistGenFun Y - genRatMonomial 1 ^ 2)) := rfl

/-- Right-part value of `Metric.formalMetricJoinWeighting`. -/
@[simp, grind =]
theorem formalMetricJoinWeighting_inr {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (y : Y) :
    formalMetricJoinWeighting X Y (MetricJoin.inr y) =
      (formalAvgDistGenFun X - genRatMonomial 1) /
        ((Fintype.card Y : GenRat) *
          (formalAvgDistGenFun X * formalAvgDistGenFun Y - genRatMonomial 1 ^ 2)) := rfl

private lemma nndist_metricJoin_inl_inl {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Fact (∀ x₁ x₂ : X, dist x₁ x₂ ≤ 2)] [Fact (∀ y₁ y₂ : Y, dist y₁ y₂ ≤ 2)] (x₁ x₂ : X) :
    nndist (MetricJoin.inl x₁ : MetricJoin X Y) (MetricJoin.inl x₂) = nndist x₁ x₂ :=
  NNReal.eq (by rw [coe_nndist, coe_nndist, MetricJoin.dist_inl_inl])

private lemma nndist_metricJoin_inr_inr {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Fact (∀ x₁ x₂ : X, dist x₁ x₂ ≤ 2)] [Fact (∀ y₁ y₂ : Y, dist y₁ y₂ ≤ 2)] (y₁ y₂ : Y) :
    nndist (MetricJoin.inr y₁ : MetricJoin X Y) (MetricJoin.inr y₂) = nndist y₁ y₂ :=
  NNReal.eq (by rw [coe_nndist, coe_nndist, MetricJoin.dist_inr_inr])

private lemma nndist_metricJoin_inl_inr {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Fact (∀ x₁ x₂ : X, dist x₁ x₂ ≤ 2)] [Fact (∀ y₁ y₂ : Y, dist y₁ y₂ ≤ 2)] (x : X) (y : Y) :
    nndist (MetricJoin.inl x : MetricJoin X Y) (MetricJoin.inr y) = 1 :=
  NNReal.eq (by rw [coe_nndist, MetricJoin.dist_inl_inr, NNReal.coe_one])

private lemma nndist_metricJoin_inr_inl {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Fact (∀ x₁ x₂ : X, dist x₁ x₂ ≤ 2)] [Fact (∀ y₁ y₂ : Y, dist y₁ y₂ ≤ 2)] (y : Y) (x : X) :
    nndist (MetricJoin.inr y : MetricJoin X Y) (MetricJoin.inl x) = 1 :=
  NNReal.eq (by rw [coe_nndist, MetricJoin.dist_inr_inl, NNReal.coe_one])

/-- When `X` and `Y` are finite nonempty homogeneous metric spaces of diameter at most `2`,
`Metric.formalMetricJoinWeighting X Y` is a formal weighting on `MetricJoin X Y`. -/
theorem isFormalWeighting_metricJoin {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [Fact (∀ x₁ x₂ : X, dist x₁ x₂ ≤ 2)] [Fact (∀ y₁ y₂ : Y, dist y₁ y₂ ≤ 2)]
    (hX : IsHomogeneous X) (hY : IsHomogeneous Y) :
    IsFormalWeighting (MetricJoin X Y) (formalMetricJoinWeighting X Y) := by
  have hcardX : (Fintype.card X : GenRat) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardY : (Fintype.card Y : GenRat) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hden : formalAvgDistGenFun X * formalAvgDistGenFun Y - genRatMonomial 1 ^ 2 ≠ 0 :=
    formalAvgDistGenFun_mul_sub_sq_ne_zero X Y
  rw [isFormalWeighting_iff_sum]
  intro z
  rw [MetricJoin.sum_eq]
  rcases z with ⟨x | y⟩
  · change
      (∑ x' : X, genRatMonomial (nndist (MetricJoin.inl x : MetricJoin X Y) (MetricJoin.inl x')) *
          formalMetricJoinWeighting X Y (MetricJoin.inl x')) +
        ∑ y' : Y, genRatMonomial (nndist (MetricJoin.inl x : MetricJoin X Y) (MetricJoin.inr y')) *
          formalMetricJoinWeighting X Y (MetricJoin.inr y') = 1
    simp only [nndist_metricJoin_inl_inl, nndist_metricJoin_inl_inr, formalMetricJoinWeighting_inl,
      formalMetricJoinWeighting_inr, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have hsumX : ∑ x' : X, genRatMonomial (nndist x x') =
        (Fintype.card X : GenRat) * formalAvgDistGenFun X := by
      have hrow := formalAvgDistGenFun_eq_of_isHomogeneous hX x
      have hcongr :
          (∑ x' : X, genRatMonomial (NNReal.mk (dist x x') dist_nonneg)) =
            ∑ x' : X, genRatMonomial (nndist x x') :=
        Finset.sum_congr rfl fun x' _ ↦ congrArg genRatMonomial (nnreal_dist_eq_nndist x x')
      change formalAvgDistGenFun X =
        (Fintype.card X : GenRat)⁻¹ *
          ∑ x' : X, genRatMonomial (NNReal.mk (dist x x') dist_nonneg) at hrow
      rw [hcongr] at hrow
      rw [hrow, ← mul_assoc, mul_inv_cancel₀ hcardX, one_mul]
    rw [hsumX]
    field_simp [hcardX, hcardY, hden]
    ring
  · change
      (∑ x' : X, genRatMonomial (nndist (MetricJoin.inr y : MetricJoin X Y) (MetricJoin.inl x')) *
          formalMetricJoinWeighting X Y (MetricJoin.inl x')) +
        ∑ y' : Y, genRatMonomial (nndist (MetricJoin.inr y : MetricJoin X Y) (MetricJoin.inr y')) *
          formalMetricJoinWeighting X Y (MetricJoin.inr y') = 1
    simp only [nndist_metricJoin_inr_inl, nndist_metricJoin_inr_inr, formalMetricJoinWeighting_inl,
      formalMetricJoinWeighting_inr, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have hsumY : ∑ y' : Y, genRatMonomial (nndist y y') =
        (Fintype.card Y : GenRat) * formalAvgDistGenFun Y := by
      have hrow := formalAvgDistGenFun_eq_of_isHomogeneous hY y
      have hcongr :
          (∑ y' : Y, genRatMonomial (NNReal.mk (dist y y') dist_nonneg)) =
            ∑ y' : Y, genRatMonomial (nndist y y') :=
        Finset.sum_congr rfl fun y' _ ↦ congrArg genRatMonomial (nnreal_dist_eq_nndist y y')
      change formalAvgDistGenFun Y =
        (Fintype.card Y : GenRat)⁻¹ *
          ∑ y' : Y, genRatMonomial (NNReal.mk (dist y y') dist_nonneg) at hrow
      rw [hcongr] at hrow
      rw [hrow, ← mul_assoc, mul_inv_cancel₀ hcardY, one_mul]
    rw [hsumY]
    have hden' : formalAvgDistGenFun Y * formalAvgDistGenFun X - genRatMonomial 1 ^ 2 ≠ 0 := by
      rwa [mul_comm]
    field_simp [hcardX, hcardY, hden, hden']
    ring

/-- **Formal magnitude of the join of two homogeneous spaces**: for finite nonempty homogeneous
metric spaces `X` and `Y` of diameter at most `2`,
$\mathrm{Mag}(X * Y) = \frac{N_X^{\mathrm{form}}(q) + N_Y^{\mathrm{form}}(q) - 2 q}
{N_X^{\mathrm{form}}(q) N_Y^{\mathrm{form}}(q) - q^2}$. -/
theorem formalMag_metricJoin {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    [Fact (∀ x₁ x₂ : X, dist x₁ x₂ ≤ 2)] [Fact (∀ y₁ y₂ : Y, dist y₁ y₂ ≤ 2)]
    (hX : IsHomogeneous X) (hY : IsHomogeneous Y) :
    formalMag (MetricJoin X Y) =
      (formalAvgDistGenFun X + formalAvgDistGenFun Y - 2 * genRatMonomial 1) /
        (formalAvgDistGenFun X * formalAvgDistGenFun Y - genRatMonomial 1 ^ 2) := by
  have hcardX : (Fintype.card X : GenRat) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardY : (Fintype.card Y : GenRat) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hden : formalAvgDistGenFun X * formalAvgDistGenFun Y - genRatMonomial 1 ^ 2 ≠ 0 :=
    formalAvgDistGenFun_mul_sub_sq_ne_zero X Y
  rw [formalMag_eq_sum_of_isFormalWeighting (isFormalWeighting_metricJoin hX hY), MetricJoin.sum_eq]
  simp only [formalMetricJoinWeighting_inl, formalMetricJoinWeighting_inr, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp [hcardX, hcardY, hden]
  ring

end FormalMetricJoin

/-! ### 4. Complete bipartite graphs $K_{m, n}$ and their one-point property -/

section CompleteBipartite

/-- `DecidableEq` instance on `SimpleGraph.WithGraphDist Γ` transported from `V`. -/
instance instDecidableEqWithGraphDistFromVert {V : Type*} (Γ : SimpleGraph V) [DecidableEq V] :
    DecidableEq Γ.WithGraphDist := fun x y ↦
  decidable_of_iff (x.toVert = y.toVert)
    ⟨fun h ↦ SimpleGraph.WithGraphDist.ext h, fun h ↦ congrArg SimpleGraph.WithGraphDist.toVert h⟩

/-- `Fintype` instance on `SimpleGraph.WithGraphDist Γ` transported from `V`. -/
instance instFintypeWithGraphDistFromVert {V : Type*} (Γ : SimpleGraph V) [Fintype V] :
    Fintype Γ.WithGraphDist :=
  Fintype.ofEquiv V
    ⟨.ofVert, SimpleGraph.WithGraphDist.toVert, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Nonempty` instance on `SimpleGraph.WithGraphDist Γ` when `V` is nonempty. -/
instance instNonemptyWithGraphDistFromVert {V : Type*} (Γ : SimpleGraph V) [hV : Nonempty V] :
    Nonempty Γ.WithGraphDist :=
  ⟨.ofVert hV.some⟩

private lemma genRatMonomial_two_eq_sq : genRatMonomial (2 : NNReal) = genRatMonomial 1 ^ 2 := by
  rw [sq, ← genRatMonomial_add]
  congr 1
  norm_num

private lemma completeBipartite_den_ne_zero (m n : ℕ) :
    (1 + genRatMonomial 1) *
        (1 - ((m : GenRat) - 1) * ((n : GenRat) - 1) * genRatMonomial 2) ≠ 0 := by
  let p : GenPoly :=
    (1 + genPolyMonomial 1) * (1 - ((m : GenPoly) - 1) * ((n : GenPoly) - 1) * genPolyMonomial 2)
  have hc : genPolyConstTerm p = 1 := by
    dsimp [p]
    rw [map_mul, map_add, map_one, map_sub, map_one, map_mul,
      genPolyConstTerm_monomial_of_ne_zero one_ne_zero,
      genPolyConstTerm_monomial_of_ne_zero two_ne_zero]
    ring
  have hp_ne : p ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hc; exact zero_ne_one hc
  have hmap :
      algebraMap GenPoly GenRat p =
        (1 + genRatMonomial 1) *
          (1 - ((m : GenRat) - 1) * ((n : GenRat) - 1) * genRatMonomial 2) := by
    dsimp [p]
    simp only [map_mul, map_add, map_sub, map_one, map_natCast, ← genRatMonomial_def]
  rw [← hmap, ne_eq, IsFractionRing.to_map_eq_zero_iff]
  exact hp_ne

/-- Closed-form formal magnitude of the complete bipartite graph $K_{m, n}$ ($m, n \ge 1$) with
its shortest-walk metric:
$\mathrm{Mag}(K_{m, n}) = \frac{(m + n) - (2 m n - m - n) q}{(1 + q)(1 - (m - 1)(n - 1) q^2)}$. -/
theorem formalMag_completeBipartiteGraph (m n : ℕ) [NeZero m] [NeZero n] :
    formalMag (completeBipartiteGraph (Fin m) (Fin n)).WithGraphDist =
      ((m + n : GenRat) - (2 * (m : GenRat) * n - m - n) * genRatMonomial 1) /
        ((1 + genRatMonomial 1) *
          (1 - ((m : GenRat) - 1) * ((n : GenRat) - 1) * genRatMonomial 2)) := by
  rw [← formalMag_congr_isometryEquiv (metricJoinEquidistantTwoIsoCompleteBipartite m n),
    formalMag_metricJoin (isHomogeneous_equidistantSpace m) (isHomogeneous_equidistantSpace n),
    formalAvgDistGenFun_equidistantSpace m, formalAvgDistGenFun_equidistantSpace n]
  have hm : (m : GenRat) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn : (n : GenRat) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h2_eq : (⟨(2 : ℝ), by norm_num⟩ : NNReal) = (2 : NNReal) := NNReal.eq rfl
  have hden_join :
      ((1 + ((m : GenRat) - 1) * genRatMonomial (2 : NNReal)) / (m : GenRat)) *
          ((1 + ((n : GenRat) - 1) * genRatMonomial (2 : NNReal)) / (n : GenRat)) -
          genRatMonomial 1 ^ 2 ≠ 0 := by
    rw [← h2_eq, ← formalAvgDistGenFun_equidistantSpace m (r := 2),
      ← formalAvgDistGenFun_equidistantSpace n (r := 2)]
    exact formalAvgDistGenFun_mul_sub_sq_ne_zero _ _
  have hden_kb :
      (1 + genRatMonomial 1) *
          (1 - ((m : GenRat) - 1) * ((n : GenRat) - 1) * genRatMonomial (2 : NNReal)) ≠ 0 :=
    completeBipartite_den_ne_zero m n
  change
    ((1 + ((m : GenRat) - 1) * genRatMonomial ⟨2, by norm_num⟩) / (m : GenRat) +
        (1 + ((n : GenRat) - 1) * genRatMonomial ⟨2, by norm_num⟩) / (n : GenRat) -
        2 * genRatMonomial 1) /
      ((1 + ((m : GenRat) - 1) * genRatMonomial ⟨2, by norm_num⟩) / (m : GenRat) *
        ((1 + ((n : GenRat) - 1) * genRatMonomial ⟨2, by norm_num⟩) / (n : GenRat)) -
        genRatMonomial 1 ^ 2) = _
  rw [h2_eq]
  rw [div_eq_div_iff hden_join hden_kb, genRatMonomial_two_eq_sq]
  have hfac :
      (((1 + ((m : GenRat) - 1) * genRatMonomial 1 ^ 2) / (m : GenRat) +
          (1 + ((n : GenRat) - 1) * genRatMonomial 1 ^ 2) / (n : GenRat) -
          2 * genRatMonomial 1) *
        ((1 + genRatMonomial 1) *
          (1 - ((m : GenRat) - 1) * ((n : GenRat) - 1) * genRatMonomial 1 ^ 2)) -
        ((m + n : GenRat) - (2 * (m : GenRat) * n - m - n) * genRatMonomial 1) *
        ((1 + ((m : GenRat) - 1) * genRatMonomial 1 ^ 2) / (m : GenRat) *
          ((1 + ((n : GenRat) - 1) * genRatMonomial 1 ^ 2) / (n : GenRat)) -
          genRatMonomial 1 ^ 2)) * ((m : GenRat) * (n : GenRat)) = 0 := by
    field_simp [hm, hn]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (mul_ne_zero hm hn))

private lemma completeBipartite_ratFun_isDefinedAt (m n : ℕ) {q : ℝ} (hq : 0 < q)
    (hden : (1 + q) * (1 - ((m : ℝ) - 1) * ((n : ℝ) - 1) * q ^ 2) ≠ 0) :
    (((m + n : GenRat) - (2 * (m : GenRat) * n - m - n) * genRatMonomial 1) /
      ((1 + genRatMonomial 1) *
        (1 - ((m : GenRat) - 1) * ((n : GenRat) - 1) * genRatMonomial 2))).IsDefinedAt q hq ∧
    evalGenRat q hq
      (((m + n : GenRat) - (2 * (m : GenRat) * n - m - n) * genRatMonomial 1) /
        ((1 + genRatMonomial 1) *
          (1 - ((m : GenRat) - 1) * ((n : GenRat) - 1) * genRatMonomial 2))) =
      (((m : ℝ) + n) - (2 * (m : ℝ) * n - m - n) * q) /
        ((1 + q) * (1 - ((m : ℝ) - 1) * ((n : ℝ) - 1) * q ^ 2)) := by
  let a : GenPoly :=
    ((m : GenPoly) + n) - (2 * (m : GenPoly) * n - m - n) * genPolyMonomial 1
  let b : GenPoly :=
    (1 + genPolyMonomial 1) * (1 - ((m : GenPoly) - 1) * ((n : GenPoly) - 1) * genPolyMonomial 2)
  have ha_eval : evalGenPoly q hq a = ((m : ℝ) + n) - (2 * (m : ℝ) * n - m - n) * q := by
    dsimp [a]
    simp only [map_sub, map_add, map_mul, map_natCast, map_ofNat, evalGenPoly_monomial,
      NNReal.coe_one, Real.rpow_one]
  have hb_eval :
      evalGenPoly q hq b = (1 + q) * (1 - ((m : ℝ) - 1) * ((n : ℝ) - 1) * q ^ 2) := by
    dsimp [b]
    simp only [map_mul, map_add, map_sub, map_one, map_natCast, evalGenPoly_monomial,
      NNReal.coe_one, Real.rpow_one, NNReal.coe_ofNat, Real.rpow_two]
  have hfrac :
      ((m + n : GenRat) - (2 * (m : GenRat) * n - m - n) * genRatMonomial 1) /
          ((1 + genRatMonomial 1) *
            (1 - ((m : GenRat) - 1) * ((n : GenRat) - 1) * genRatMonomial 2)) =
        algebraMap GenPoly GenRat a / algebraMap GenPoly GenRat b := by
    dsimp [a, b]
    simp only [map_sub, map_add, map_mul, map_one, map_natCast, map_ofNat, ← genRatMonomial_def]
  have hb_ne : evalGenPoly q hq b ≠ 0 := by rwa [hb_eval]
  rw [hfrac]
  exact ⟨GenRat.isDefinedAt_div_of_ne_zero hq a hb_ne,
    by rw [evalGenRat_div hq hb_ne, ha_eval, hb_eval]⟩

/-- Every nonempty complete bipartite graph $K_{m, n}$ ($m, n \ge 1$) satisfies the one-point
property at small scales (`MagnitudeHomology.HasSmallScaleMagnitudeLimit _ 1`), including the
degenerate cancellation case $K_{2, 2}$. -/
theorem hasSmallScaleMagnitudeLimit_one_completeBipartiteGraph (m n : ℕ) [NeZero m] [NeZero n] :
    MagnitudeHomology.HasSmallScaleMagnitudeLimit
      (completeBipartiteGraph (Fin m) (Fin n)).WithGraphDist 1 := by
  refine hasSmallScaleMagnitudeLimit_of_tendsto_nhdsNE_one ?_
  by_cases h22 : ((m : ℝ) - 1) * ((n : ℝ) - 1) = 1
  · have hmn : m = 2 ∧ n = 2 := by
      have hm1 : 1 ≤ m := NeZero.one_le
      have hn1 : 1 ≤ n := NeZero.one_le
      have hnat : (m - 1) * (n - 1) = 1 := by
        have hcast : (((m - 1) * (n - 1) : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_sub hn1, Nat.cast_one]
          simpa using h22
        exact Nat.cast_injective hcast
      rcases mul_eq_one.mp hnat with ⟨hm', hn'⟩
      omega
    rcases hmn with ⟨rfl, rfl⟩
    have hform :
        formalMag (completeBipartiteGraph (Fin 2) (Fin 2)).WithGraphDist =
          4 / (1 + genRatMonomial 1) ^ 2 := by
      rw [formalMag_completeBipartiteGraph]
      have hden_kb :
          (1 + genRatMonomial 1) *
              (1 - ((2 : GenRat) - 1) * ((2 : GenRat) - 1) * genRatMonomial (2 : NNReal)) ≠ 0 :=
        completeBipartite_den_ne_zero 2 2
      have h1q : (1 + genRatMonomial 1) ^ 2 ≠ 0 := by
        intro h0
        have h0' : (1 + genRatMonomial 1) *
            (1 - ((2 : GenRat) - 1) * ((2 : GenRat) - 1) * genRatMonomial (2 : NNReal)) = 0 := by
          rw [genRatMonomial_two_eq_sq]
          linear_combination (1 - genRatMonomial 1) * h0
        exact hden_kb h0'
      change
        ((2 + 2 : GenRat) - (2 * (2 : GenRat) * 2 - 2 - 2) * genRatMonomial 1) /
            ((1 + genRatMonomial 1) *
              (1 - ((2 : GenRat) - 1) * ((2 : GenRat) - 1) * genRatMonomial (2 : NNReal))) =
          4 / (1 + genRatMonomial 1) ^ 2
      rw [div_eq_div_iff hden_kb h1q, genRatMonomial_two_eq_sq]
      ring
    have hev :
        (fun q : ℝ ↦
            if hq : 0 < q then
              evalGenRat q hq (formalMag (completeBipartiteGraph (Fin 2) (Fin 2)).WithGraphDist)
            else 0) =ᶠ[𝓝[≠] 1]
          fun q : ℝ ↦ (4 : ℝ) / (1 + q) ^ 2 := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds one_pos)] with q hq
      have hq_pos : 0 < q := hq
      simp only [hq_pos, ↓reduceDIte, hform]
      have hb_ne : evalGenPoly q hq_pos ((1 + genPolyMonomial 1) ^ 2) ≠ 0 := by
        simp only [map_pow, map_add, map_one, evalGenPoly_monomial, NNReal.coe_one, Real.rpow_one]
        positivity
      have hfrac :
          (4 : GenRat) / (1 + genRatMonomial 1) ^ 2 =
            algebraMap GenPoly GenRat 4 /
              algebraMap GenPoly GenRat ((1 + genPolyMonomial 1) ^ 2) := by
        simp only [map_ofNat, map_pow, map_add, map_one, ← genRatMonomial_def]
      rw [hfrac, evalGenRat_div hq_pos hb_ne]
      simp only [map_ofNat, map_pow, map_add, map_one, evalGenPoly_monomial, NNReal.coe_one,
        Real.rpow_one]
    have hcont :
        Tendsto (fun q : ℝ ↦ (4 : ℝ) / (1 + q) ^ 2) (𝓝[≠] 1) (𝓝 1) := by
      have hlim : Tendsto (fun q : ℝ ↦ (4 : ℝ) / (1 + q) ^ 2) (𝓝 1)
          (𝓝 ((4 : ℝ) / (1 + 1) ^ 2)) :=
        tendsto_const_nhds.div (((tendsto_const_nhds.add tendsto_id).pow 2)) (by norm_num)
      rw [show (4 : ℝ) / (1 + 1) ^ 2 = 1 by norm_num] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
    exact hcont.congr' hev.symm
  · have hden1 : (1 + (1 : ℝ)) * (1 - ((m : ℝ) - 1) * ((n : ℝ) - 1) * (1 : ℝ) ^ 2) ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp h0 with h2 | hsub
      · norm_num at h2
      · exact h22 (by linarith)
    have hcont_den :
        ContinuousAt (fun q : ℝ ↦ (1 + q) * (1 - ((m : ℝ) - 1) * ((n : ℝ) - 1) * q ^ 2)) 1 :=
      ((continuous_const.add continuous_id).mul
        (continuous_const.sub (continuous_const.mul (continuous_pow 2)))).continuousAt
    have hev_den :
        ∀ᶠ q : ℝ in 𝓝 (1 : ℝ),
          (1 + q) * (1 - ((m : ℝ) - 1) * ((n : ℝ) - 1) * q ^ 2) ≠ 0 :=
      hcont_den.tendsto.eventually_ne hden1
    have hev :
        (fun q : ℝ ↦
            if hq : 0 < q then
              evalGenRat q hq (formalMag (completeBipartiteGraph (Fin m) (Fin n)).WithGraphDist)
            else 0) =ᶠ[𝓝[≠] 1]
          fun q : ℝ ↦
            (((m : ℝ) + n) - (2 * (m : ℝ) * n - m - n) * q) /
              ((1 + q) * (1 - ((m : ℝ) - 1) * ((n : ℝ) - 1) * q ^ 2)) := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds one_pos),
        eventually_nhdsWithin_of_eventually_nhds hev_den] with q hq hq_den
      have hq_pos : 0 < q := hq
      simp only [hq_pos, ↓reduceDIte, formalMag_completeBipartiteGraph]
      exact (completeBipartite_ratFun_isDefinedAt m n hq_pos hq_den).2
    have hlim :
        Tendsto
          (fun q : ℝ ↦
            (((m : ℝ) + n) - (2 * (m : ℝ) * n - m - n) * q) /
              ((1 + q) * (1 - ((m : ℝ) - 1) * ((n : ℝ) - 1) * q ^ 2)))
          (𝓝[≠] 1) (𝓝 1) := by
      have hval :
          (((m : ℝ) + n) - (2 * (m : ℝ) * n - m - n) * 1) /
            ((1 + (1 : ℝ)) * (1 - ((m : ℝ) - 1) * ((n : ℝ) - 1) * (1 : ℝ) ^ 2)) = 1 := by
        have hnum_eq :
            ((m : ℝ) + n) - (2 * (m : ℝ) * n - m - n) * 1 =
              (1 + (1 : ℝ)) * (1 - ((m : ℝ) - 1) * ((n : ℝ) - 1) * (1 : ℝ) ^ 2) := by
          ring
        rw [hnum_eq, div_self hden1]
      have ht :
          Tendsto
            (fun q : ℝ ↦
              (((m : ℝ) + n) - (2 * (m : ℝ) * n - m - n) * q) /
                ((1 + q) * (1 - ((m : ℝ) - 1) * ((n : ℝ) - 1) * q ^ 2)))
            (𝓝 1)
            (𝓝
              ((((m : ℝ) + n) - (2 * (m : ℝ) * n - m - n) * 1) /
                ((1 + (1 : ℝ)) * (1 - ((m : ℝ) - 1) * ((n : ℝ) - 1) * (1 : ℝ) ^ 2)))) :=
        ((tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)).div
          ((tendsto_const_nhds.add tendsto_id).mul
            (tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_id.pow 2)))) hden1)
      rw [hval] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    exact hlim.congr' hev.symm

end CompleteBipartite

/-! ### 5. Extended-metric formal magnitude and small-scale limit of finite forests and trees -/

section ForestAndTree

variable {V : Type*}

/-- Extended-metric formal similarity matrix of a finite simple graph `G`, with entries
`genPolyMonomial (G.dist u v : NNReal)` when `G.Reachable u v` and `0` (`q^∞ = 0`) otherwise. -/
noncomputable def graphFormalSimilarityMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V GenPoly :=
  Matrix.of fun u v ↦ if G.Reachable u v then genPolyMonomial (G.dist u v : NNReal) else 0

/-- Definitional unfolding of `Metric.graphFormalSimilarityMatrix`. -/
lemma graphFormalSimilarityMatrix_def [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphFormalSimilarityMatrix G =
      Matrix.of fun u v ↦ if G.Reachable u v then genPolyMonomial (G.dist u v : NNReal) else 0 :=
  rfl

/-- Entrywise evaluation of `Metric.graphFormalSimilarityMatrix`. -/
@[simp, grind =]
lemma graphFormalSimilarityMatrix_apply [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    graphFormalSimilarityMatrix G u v =
      if G.Reachable u v then genPolyMonomial (G.dist u v : NNReal) else 0 := rfl

/-- On any finite simple graph `G`, the determinant of `graphFormalSimilarityMatrix G` has
constant term `1`. -/
@[simp]
theorem genPolyConstTerm_det_graphFormalSimilarityMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    genPolyConstTerm (graphFormalSimilarityMatrix G).det = 1 := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have hmap : (graphFormalSimilarityMatrix G).map genPolyConstTerm = 1 := by
    ext u v
    rw [Matrix.map_apply, graphFormalSimilarityMatrix_apply]
    by_cases huv : u = v
    · subst huv
      simp
    · rw [Matrix.one_apply_ne huv]
      by_cases hreach : G.Reachable u v
      · simp only [hreach, ↓reduceIte]
        exact genPolyConstTerm_monomial_of_ne_zero
          (Nat.cast_ne_zero.mpr (hreach.pos_dist_of_ne huv).ne')
      · simp only [hreach, ↓reduceIte, map_zero]
  rw [hmap, Matrix.det_one]

/-- On any finite simple graph `G`, `det (graphFormalSimilarityMatrix G) ≠ 0` in `GenPoly`. -/
@[simp]
theorem det_graphFormalSimilarityMatrix_ne_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (graphFormalSimilarityMatrix G).det ≠ 0 := by
  intro h0
  have h1 := genPolyConstTerm_det_graphFormalSimilarityMatrix G
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- On any finite simple graph `G`, `graphFormalSimilarityMatrix G` mapped to `GenRat` is
invertible. -/
theorem isUnit_graphFormalSimilarityMatrix_genRat [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsUnit ((graphFormalSimilarityMatrix G).map (algebraMap GenPoly GenRat)) := by
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    isUnit_iff_ne_zero, ne_eq, IsFractionRing.to_map_eq_zero_iff]
  exact det_graphFormalSimilarityMatrix_ne_zero G

/-- Extended-metric formal magnitude of a finite simple graph `G` in `GenRat`, defined as the sum
of all entries of `((graphFormalSimilarityMatrix G).map (algebraMap GenPoly GenRat))⁻¹`. -/
noncomputable def graphFormalMag [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : GenRat :=
  ∑ u : V, ∑ v : V, ((graphFormalSimilarityMatrix G).map (algebraMap GenPoly GenRat))⁻¹ u v

/-- Definitional unfolding of `Metric.graphFormalMag`. -/
lemma graphFormalMag_def [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphFormalMag G =
      ∑ u : V, ∑ v : V, ((graphFormalSimilarityMatrix G).map (algebraMap GenPoly GenRat))⁻¹ u v :=
  rfl

private lemma graphFormalMag_eq_sum_of_mulVec_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → GenRat}
    (hw : ((graphFormalSimilarityMatrix G).map (algebraMap GenPoly GenRat)) *ᵥ w = 1) :
    graphFormalMag G = ∑ v : V, w v := by
  have hdet : IsUnit ((graphFormalSimilarityMatrix G).map (algebraMap GenPoly GenRat)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_graphFormalSimilarityMatrix_genRat G)
  have hw_eq : w = ((graphFormalSimilarityMatrix G).map (algebraMap GenPoly GenRat))⁻¹ *ᵥ 1 := by
    have h := congrArg ((graphFormalSimilarityMatrix G).map (algebraMap GenPoly GenRat))⁻¹.mulVec hw
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at h
  rw [graphFormalMag_def, hw_eq]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp [Matrix.mulVec, dotProduct]

/-- For a connected finite simple graph `G`, `graphFormalMag G` agrees with
`formalMag G.WithGraphDist`. -/
theorem graphFormalMag_eq_formalMag [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [hconn : Fact G.Connected] :
    graphFormalMag G = formalMag G.WithGraphDist := by
  let φ : GenPoly →+* GenRat := algebraMap GenPoly GenRat
  let e : G.WithGraphDist ≃ V :=
    ⟨SimpleGraph.WithGraphDist.toVert, SimpleGraph.WithGraphDist.ofVert,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsub_poly :
      (graphFormalSimilarityMatrix G).submatrix e e = formalSimilarityMatrix G.WithGraphDist := by
    refine Matrix.ext fun x y ↦ ?_
    rw [Matrix.submatrix_apply, graphFormalSimilarityMatrix_apply,
      formalSimilarityMatrix_apply_nndist]
    dsimp [e]
    simp only [hconn.out x.toVert y.toVert, ↓reduceIte]
    rw [show ((G.dist x.toVert y.toVert : ℕ) : NNReal) = nndist x y from
      NNReal.eq (by simp [coe_nndist, SimpleGraph.realDist_def])]
  have hsub :
      ((graphFormalSimilarityMatrix G).map φ).submatrix e e =
        (formalSimilarityMatrix G.WithGraphDist).map φ := by
    rw [← hsub_poly]
    ext x y
    rfl
  have hinv :
      ((formalSimilarityMatrix G.WithGraphDist).map φ)⁻¹ =
        (((graphFormalSimilarityMatrix G).map φ)⁻¹).submatrix e e := by
    rw [← hsub, Matrix.inv_submatrix_equiv]
  rw [formalMag_def, graphFormalMag_def, hinv]
  simp only [Matrix.submatrix_apply]
  have hsymm :
      (∑ u : V, ∑ v : V, ((graphFormalSimilarityMatrix G).map φ)⁻¹ u v) =
        ∑ x : G.WithGraphDist, ∑ y : G.WithGraphDist,
          ((graphFormalSimilarityMatrix G).map φ)⁻¹ (e x) (e y) := by
    refine (e.sum_comp fun u ↦ ∑ v : V, ((graphFormalSimilarityMatrix G).map φ)⁻¹ u v).symm.trans ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact (e.sum_comp fun v ↦ ((graphFormalSimilarityMatrix G).map φ)⁻¹ (e x) v).symm
  exact hsymm

/-- Real extended-metric similarity matrix of a simple graph `G` at scale `q : ℝ`, with entries
`q ^ (G.dist u v : ℝ)` when `G.Reachable u v` and `0` (`q^∞ = 0`) otherwise. -/
noncomputable def graphSimilarityMatrix (G : SimpleGraph V) (q : ℝ) : Matrix V V ℝ := by
  classical exact Matrix.of fun u v ↦ if G.Reachable u v then q ^ (G.dist u v : ℝ) else 0

/-- Definitional unfolding of `Metric.graphSimilarityMatrix`. -/
lemma graphSimilarityMatrix_def (G : SimpleGraph V) (q : ℝ) :
    graphSimilarityMatrix G q =
      by classical exact Matrix.of fun u v ↦ if G.Reachable u v then q ^ (G.dist u v : ℝ) else 0 :=
  rfl

/-- Entrywise evaluation of `Metric.graphSimilarityMatrix`. -/
@[simp, grind =]
lemma graphSimilarityMatrix_apply (G : SimpleGraph V) (q : ℝ) (u v : V) :
    graphSimilarityMatrix G q u v =
      by classical exact if G.Reachable u v then q ^ (G.dist u v : ℝ) else 0 := by
  classical rfl

/-- Entrywise evaluation of `graphFormalSimilarityMatrix G` at `q > 0` recovers
`graphSimilarityMatrix G q`. -/
@[simp]
theorem map_evalGenPoly_graphFormalSimilarityMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ) (hq : 0 < q) :
    (graphFormalSimilarityMatrix G).map (evalGenPoly q hq) = graphSimilarityMatrix G q := by
  ext u v
  rw [Matrix.map_apply, graphFormalSimilarityMatrix_apply, graphSimilarityMatrix_apply]
  by_cases hreach : G.Reachable u v
  · simp [hreach]
  · simp [hreach]

/-- Real extended-metric magnitude of a finite simple graph `G` at scale `q : ℝ`, defined as the
sum of all entries of `(graphSimilarityMatrix G q)⁻¹`. -/
noncomputable def graphMagnitude [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (q : ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, (graphSimilarityMatrix G q)⁻¹ u v

/-- Definitional unfolding of `Metric.graphMagnitude`. -/
lemma graphMagnitude_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (q : ℝ) :
    graphMagnitude G q = ∑ u : V, ∑ v : V, (graphSimilarityMatrix G q)⁻¹ u v := rfl

/-- At any positive scale `0 < q`, `graphSimilarityMatrix G q` is invertible if and only if
`evalGenPoly q hq (graphFormalSimilarityMatrix G).det ≠ 0`. -/
theorem isUnit_graphSimilarityMatrix_iff_evalGenPoly_det_ne_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℝ} (hq : 0 < q) :
    IsUnit (graphSimilarityMatrix G q) ↔
      evalGenPoly q hq (graphFormalSimilarityMatrix G).det ≠ 0 := by
  rw [← map_evalGenPoly_graphFormalSimilarityMatrix G q hq, Matrix.isUnit_iff_isUnit_det,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]

/-- On any finite simple graph `G`, `graphSimilarityMatrix G (Real.exp (-t))` is invertible for all
sufficiently small `t > 0`. -/
theorem eventually_isUnit_graphSimilarityMatrix_exp_nhdsGT_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), IsUnit (graphSimilarityMatrix G (Real.exp (-t))) := by
  classical
  have hc0 : (graphFormalSimilarityMatrix G).det.coeff 0 ≠ 0 := by
    change genPolyConstTerm (graphFormalSimilarityMatrix G).det ≠ 0
    rw [genPolyConstTerm_det_graphFormalSimilarityMatrix]
    exact one_ne_zero
  filter_upwards [eventually_evalGenPoly_exp_ne_zero_nhdsGT_zero hc0] with t ht
  exact (isUnit_graphSimilarityMatrix_iff_evalGenPoly_det_ne_zero G (Real.exp_pos (-t))).mpr ht

private theorem graphFormalMag_eq_sum_adjugate_div_det [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphFormalMag G =
      algebraMap GenPoly GenRat (∑ u : V, ∑ v : V, (graphFormalSimilarityMatrix G).adjugate u v) /
        algebraMap GenPoly GenRat (graphFormalSimilarityMatrix G).det := by
  let φ : GenPoly →+* GenRat := algebraMap GenPoly GenRat
  let Z : Matrix V V GenPoly := graphFormalSimilarityMatrix G
  have hdet : (Z.map φ).det = φ Z.det := by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hadj : (Z.map φ).adjugate = Z.adjugate.map φ := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply]
  have hinv : (Z.map φ)⁻¹ = (φ Z.det)⁻¹ • Z.adjugate.map φ := by
    rw [Matrix.inv_def, hdet, hadj, Ring.inverse_eq_inv']
  rw [graphFormalMag_def, hinv]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div,
    ← map_sum]
  rfl

/-- Evaluating `graphFormalMag G` at any positive scale `0 < q` where `graphSimilarityMatrix G q`
is invertible recovers `graphMagnitude G q`. -/
theorem evalGenRat_graphFormalMag_eq_graphMagnitude [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℝ} (hq : 0 < q)
    (hu : IsUnit (graphSimilarityMatrix G q)) :
    evalGenRat q hq (graphFormalMag G) = graphMagnitude G q := by
  have hdet_ne : evalGenPoly q hq (graphFormalSimilarityMatrix G).det ≠ 0 :=
    (isUnit_graphSimilarityMatrix_iff_evalGenPoly_det_ne_zero G hq).mp hu
  rw [graphFormalMag_eq_sum_adjugate_div_det, evalGenRat_div hq hdet_ne]
  have hnum :
      evalGenPoly q hq (∑ u : V, ∑ v : V, (graphFormalSimilarityMatrix G).adjugate u v) =
        ∑ u : V, ∑ v : V, (graphSimilarityMatrix G q).adjugate u v := by
    simp_rw [map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have hadj := congrArg (fun M ↦ M u v)
      ((evalGenPoly q hq).map_adjugate (graphFormalSimilarityMatrix G))
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply,
      map_evalGenPoly_graphFormalSimilarityMatrix] using hadj
  have hden : evalGenPoly q hq (graphFormalSimilarityMatrix G).det =
      (graphSimilarityMatrix G q).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_evalGenPoly_graphFormalSimilarityMatrix]
  have hinv : (graphSimilarityMatrix G q)⁻¹ =
      ((graphSimilarityMatrix G q).det)⁻¹ • (graphSimilarityMatrix G q).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hnum, hden, graphMagnitude_def, hinv]
  simp only [Matrix.smul_apply, smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div]

/-- Leinster's explicit formal weighting on a finite graph/forest:
$w_v = 1 - \deg(v) \frac{q}{1 + q} \in \mathbb{Q}(q^{\mathbb{R}})$. -/
noncomputable def forestFormalWeighting [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : GenRat :=
  1 - (G.degree v : GenRat) * (genRatMonomial 1 / (1 + genRatMonomial 1))

/-- Definitional unfolding of `Metric.forestFormalWeighting`. -/
lemma forestFormalWeighting_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    forestFormalWeighting G v =
      1 - (G.degree v : GenRat) * (genRatMonomial 1 / (1 + genRatMonomial 1)) := rfl

private lemma one_add_genRatMonomial_one_ne_zero : 1 + genRatMonomial 1 ≠ 0 := by
  have hp : 1 + genPolyMonomial 1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg genPolyConstTerm h0
    rw [map_add, map_one, genPolyConstTerm_monomial_of_ne_zero one_ne_zero, add_zero, map_zero]
      at hc
    exact one_ne_zero hc
  have hmap : 1 + genRatMonomial 1 = algebraMap GenPoly GenRat (1 + genPolyMonomial 1) := by
    rw [map_add, map_one, genRatMonomial_def]
  rw [hmap, ne_eq, IsFractionRing.to_map_eq_zero_iff]
  exact hp

private lemma genRatMonomial_natCast (d : ℕ) :
    genRatMonomial (d : NNReal) = genRatMonomial 1 ^ d := by
  rw [genRatMonomial_def, genRatMonomial_def, ← map_pow, genPolyMonomial_pow, nsmul_eq_mul,
    mul_one]

private lemma sum_degree_mul_reachable_eq_sum_edges [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (u : V) (f : V → GenRat) :
    (∑ v ∈ Finset.univ.filter (fun v ↦ F.Reachable u v), (F.degree v : GenRat) * f v) =
      ∑ e ∈ F.edgeFinset.filter (fun e ↦ ∀ v ∈ e, F.Reachable u v),
        ∑ d ∈ Finset.univ.filter (fun d : F.Dart ↦ d.edge = e), f d.fst := by
  let R : Finset V := Finset.univ.filter (fun v ↦ F.Reachable u v)
  let D : Finset F.Dart := Finset.univ.filter (fun d : F.Dart ↦ F.Reachable u d.fst)
  let E : Finset (Sym2 V) := F.edgeFinset.filter (fun e ↦ ∀ v ∈ e, F.Reachable u v)
  have hL : ∑ v ∈ R, (F.degree v : GenRat) * f v = ∑ d ∈ D, f d.fst := by
    have hmap : ∀ d ∈ D, d.fst ∈ R := fun d hd ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun d ↦ f d.fst)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_reach : F.Reachable u v := (Finset.mem_filter.mp hv).2
    have hfib : D.filter (fun d ↦ d.fst = v) = Finset.univ.filter (fun d : F.Dart ↦ d.fst = v) := by
      ext d
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl
      exact hv_reach
    rw [hfib, Finset.sum_congr rfl (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]),
      Finset.sum_const, F.dart_fst_fiber_card_eq_degree v, nsmul_eq_mul]
  have hR : ∑ e ∈ E, ∑ d ∈ Finset.univ.filter (fun d : F.Dart ↦ d.edge = e), f d.fst =
      ∑ d ∈ D, f d.fst := by
    have hmap : ∀ d ∈ D, d.edge ∈ E := fun d hd ↦ by
      have hd_reach : F.Reachable u d.fst := (Finset.mem_filter.mp hd).2
      refine Finset.mem_filter.mpr ⟨F.mem_edgeFinset.mpr d.edge_mem, fun v hv ↦ ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact hd_reach
      · exact hd_reach.trans d.adj.reachable
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun d ↦ f d.fst)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, D]
    exact ⟨fun hde ↦ ⟨(Finset.mem_filter.mp he).2 d.fst (hde ▸ Sym2.mem_mk_left d.fst d.snd), hde⟩,
      fun hd ↦ hd.2⟩
  exact hL.trans hR.symm

private lemma sum_dart_edge_fiber [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (f : V → GenRat) (d₀ : F.Dart) :
    (∑ d ∈ Finset.univ.filter (fun d : F.Dart ↦ d.edge = d₀.edge), f d.fst) =
      f d₀.fst + f d₀.snd := by
  rw [SimpleGraph.Dart.edge_fiber d₀, Finset.sum_pair d₀.symm_ne.symm]
  rfl

private lemma isAcyclic_parent_edge_sum [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hF : F.IsAcyclic) (u : V) :
    (∑ e ∈ F.edgeFinset.filter (fun e ↦ ∀ v ∈ e, F.Reachable u v),
        ∑ d ∈ Finset.univ.filter (fun d : F.Dart ↦ d.edge = e),
          genRatMonomial 1 ^ F.dist u d.fst) =
      (1 + genRatMonomial 1) *
        ∑ v ∈ (Finset.univ.filter (fun v ↦ F.Reachable u v)).erase u,
          genRatMonomial 1 ^ (F.dist u v - 1) := by
  let R : Finset V := Finset.univ.filter (fun v ↦ F.Reachable u v)
  have hpath_exists : ∀ v ∈ R.erase u,
      ∃ p : F.Walk u v, p.IsPath ∧ p.length = F.dist u v := fun v hv ↦
    (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2.exists_path_of_dist
  choose P hP_path hP_len using fun (v : V) (hv : v ∈ R.erase u) ↦ hpath_exists v hv
  let parent : ∀ v ∈ R.erase u, V := fun v hv ↦ (P v hv).penultimate
  have hadj_parent : ∀ v hv, F.Adj (parent v hv) v := fun v hv ↦
    (P v hv).adj_penultimate (SimpleGraph.Walk.not_nil_of_ne (Finset.ne_of_mem_erase hv).symm)
  have hdist_parent : ∀ v hv, F.dist u (parent v hv) + 1 = F.dist u v := fun v hv ↦ by
    have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    have hlen_drop : (P v hv).dropLast.length + 1 = (P v hv).length := by
      rw [← SimpleGraph.Walk.length_concat _ (hadj_parent v hv),
        SimpleGraph.Walk.concat_dropLast (hadj_parent v hv)]
    have hle : F.dist u (parent v hv) ≤ F.dist u v - 1 := by
      have hd : F.dist u (P v hv).penultimate ≤ (P v hv).dropLast.length :=
        SimpleGraph.dist_le (P v hv).dropLast
      have hp : (P v hv).length = F.dist u v := hP_len v hv
      change F.dist u (P v hv).penultimate ≤ F.dist u v - 1
      omega
    have htri := (hadj_parent v hv).reachable.dist_triangle_right u
    have h1 : F.dist (parent v hv) v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hadj_parent v hv)
    have hpos : 0 < F.dist u v :=
      (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2.pos_dist_of_ne hne
    omega
  have hparent_uniq : ∀ (v : V) (hv : v ∈ R.erase u) (w : V),
      F.Adj v w → F.dist u w + 1 = F.dist u v → w = parent v hv := by
    intro v hv w hadj hw_dist
    have hw_reach : F.Reachable u w :=
      (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2.trans hadj.reachable
    obtain ⟨q, hq_path, hq_len⟩ := hw_reach.exists_path_of_dist
    have hv_not_mem : v ∉ q.support := by
      intro hvq
      have hlen_take := SimpleGraph.Walk.length_takeUntil_le_length q hvq
      have hle_take : F.dist u v ≤ (q.takeUntil v hvq).length := SimpleGraph.dist_le _
      omega
    have hq_concat : (q.concat hadj.symm).IsPath :=
      hq_path.concat hv_not_mem hadj.symm
    have hpeq : q.concat hadj.symm = P v hv :=
      Subtype.mk.inj <| (hF.subsingleton_path u v).elim ⟨_, hq_concat⟩ ⟨P v hv, hP_path v hv⟩
    have hw_supp : w ∈ (P v hv).support := by
      rw [← hpeq]
      exact SimpleGraph.Walk.support_subset_support_concat q hadj.symm q.end_mem_support
    exact hF.eq_penultimate_of_adj_end (hP_path v hv) hadj hw_supp
  rw [Finset.mul_sum]
  refine (Finset.sum_bij (fun v hv ↦ s(v, parent v hv)) ?_ ?_ ?_ ?_).symm
  · intro v hv
    have hv_reach : F.Reachable u v := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
    refine Finset.mem_filter.mpr ⟨F.mem_edgeFinset.mpr ((hadj_parent v hv).symm), fun x hx ↦ ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hv_reach
    · exact hv_reach.trans (hadj_parent v hv).symm.reachable
  · intro v₁ hv₁ v₂ hv₂ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hvv, _⟩ | ⟨hvw, hwv⟩
    · exact hvv
    · exfalso
      have h1 := hdist_parent v₁ hv₁
      have h2 := hdist_parent v₂ hv₂
      rw [← hvw, ← hwv] at h2
      omega
  · intro e he
    have he_edge : e ∈ F.edgeSet := F.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
    have he_reach : ∀ x ∈ e, F.Reachable u x := (Finset.mem_filter.mp he).2
    rcases e with ⟨a, b⟩
    have hadj : F.Adj a b := F.mem_edgeSet.mp he_edge
    have ha_reach : F.Reachable u a := he_reach a (Sym2.mem_mk_left a b)
    have hb_reach : F.Reachable u b := he_reach b (Sym2.mem_mk_right a b)
    rcases hF.dist_eq_dist_add_one_of_adj_of_reachable u hadj ha_reach with hdist | hdist
    · have ha_ne : a ≠ u := by
        intro rfl
        simp at hdist
      have ha_mem : a ∈ R.erase u :=
        Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_reach⟩⟩
      refine ⟨a, ha_mem, ?_⟩
      rw [hparent_uniq a ha_mem b hadj hdist.symm]
    · have hb_ne : b ≠ u := by
        intro rfl
        simp at hdist
      have hb_mem : b ∈ R.erase u :=
        Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_reach⟩⟩
      refine ⟨b, hb_mem, ?_⟩
      rw [hparent_uniq b hb_mem a hadj.symm hdist.symm, Sym2.eq_swap]
  · intro v hv
    let d₀ : F.Dart := ⟨(v, parent v hv), (hadj_parent v hv).symm⟩
    have hd₀_edge : d₀.edge = s(v, parent v hv) := rfl
    rw [← hd₀_edge, sum_dart_edge_fiber F (fun w ↦ genRatMonomial 1 ^ F.dist u w) d₀]
    have hsub : F.dist u (parent v hv) = F.dist u v - 1 := by
      have h := hdist_parent v hv
      omega
    have hpos : 1 ≤ F.dist u v := by
      have h := hdist_parent v hv
      omega
    have hfst : d₀.fst = v := rfl
    have hsnd : d₀.snd = parent v hv := rfl
    rw [hfst, hsnd, hsub]
    cases hd : F.dist u v with
    | zero => omega
    | succ k =>
      simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, pow_succ]
      ring

/-- **Leinster's forest weighting theorem**: for any finite acyclic graph (forest) `F`,
`forestFormalWeighting F` satisfies `(graphFormalSimilarityMatrix F) *ᵥ w = 1` over `GenRat`. -/
theorem isFormalWeighting_forest [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hF : F.IsAcyclic) :
    ((graphFormalSimilarityMatrix F).map (algebraMap GenPoly GenRat)) *ᵥ
      forestFormalWeighting F = 1 := by
  ext u
  have h1q : 1 + genRatMonomial 1 ≠ 0 := one_add_genRatMonomial_one_ne_zero
  change
    (∑ v : V,
        (algebraMap GenPoly GenRat (graphFormalSimilarityMatrix F u v)) *
          forestFormalWeighting F v) = 1
  let R : Finset V := Finset.univ.filter (fun v ↦ F.Reachable u v)
  have hfilter :
      (∑ v : V,
          (algebraMap GenPoly GenRat (graphFormalSimilarityMatrix F u v)) *
            forestFormalWeighting F v) =
        ∑ v ∈ R,
          genRatMonomial 1 ^ F.dist u v *
            (1 - (F.degree v : GenRat) * (genRatMonomial 1 / (1 + genRatMonomial 1))) := by
    have hite :
        (∑ v : V,
            (algebraMap GenPoly GenRat (graphFormalSimilarityMatrix F u v)) *
              forestFormalWeighting F v) =
          ∑ v : V,
            if F.Reachable u v then
              genRatMonomial 1 ^ F.dist u v *
                (1 - (F.degree v : GenRat) * (genRatMonomial 1 / (1 + genRatMonomial 1)))
            else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hreach : F.Reachable u v
      · simp [graphFormalSimilarityMatrix_apply, hreach, ← genRatMonomial_def,
          genRatMonomial_natCast, forestFormalWeighting_def]
      · simp [graphFormalSimilarityMatrix_apply, hreach]
    rw [hite, ← Finset.sum_filter]
  rw [hfilter]
  have hsplit :
      (∑ v ∈ R,
          genRatMonomial 1 ^ F.dist u v *
            (1 - (F.degree v : GenRat) * (genRatMonomial 1 / (1 + genRatMonomial 1)))) =
        (∑ v ∈ R, genRatMonomial 1 ^ F.dist u v) -
          (genRatMonomial 1 / (1 + genRatMonomial 1)) *
            (∑ v ∈ R, (F.degree v : GenRat) * genRatMonomial 1 ^ F.dist u v) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hsplit, sum_degree_mul_reachable_eq_sum_edges F u (fun v ↦ genRatMonomial 1 ^ F.dist u v),
    isAcyclic_parent_edge_sum F hF u]
  have hu_mem : u ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u⟩
  have hR_split :
      (∑ v ∈ R, genRatMonomial 1 ^ F.dist u v) =
        1 + ∑ v ∈ R.erase u, genRatMonomial 1 ^ F.dist u v := by
    rw [← Finset.add_sum_erase R _ hu_mem, SimpleGraph.dist_self, pow_zero]
  have hcancel :
      (genRatMonomial 1 / (1 + genRatMonomial 1)) *
          ((1 + genRatMonomial 1) *
            ∑ v ∈ R.erase u, genRatMonomial 1 ^ (F.dist u v - 1)) =
        ∑ v ∈ R.erase u, genRatMonomial 1 ^ F.dist u v := by
    rw [← mul_assoc, div_mul_cancel₀ _ h1q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hreach : F.Reachable u v := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
    have hpos : 1 ≤ F.dist u v := hreach.pos_dist_of_ne (Finset.ne_of_mem_erase hv).symm
    cases hd : F.dist u v with
    | zero => omega
    | succ k =>
      simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, pow_succ]
      ring
  rw [hR_split, hcancel]
  ring

/-- **Formal magnitude of a finite forest**: for any finite acyclic graph `F`,
$\mathrm{Mag}_{\mathrm{graph}}(F) = |\pi_0(F)| + |E(F)| \frac{1 - q}{1 + q} \in
\mathbb{Q}(q^{\mathbb{R}})$. -/
theorem graphFormalMag_of_isAcyclic [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hF : F.IsAcyclic) :
    graphFormalMag F =
      (Fintype.card F.ConnectedComponent : GenRat) +
        (F.edgeFinset.card : GenRat) * ((1 - genRatMonomial 1) / (1 + genRatMonomial 1)) := by
  have h1q : 1 + genRatMonomial 1 ≠ 0 := one_add_genRatMonomial_one_ne_zero
  rw [graphFormalMag_eq_sum_of_mulVec_one F (isFormalWeighting_forest F hF)]
  simp only [forestFormalWeighting_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, ← Finset.sum_mul, ← Nat.cast_sum, F.sum_degrees_eq_twice_card_edges]
  have hcomp : F.edgeFinset.card + Fintype.card F.ConnectedComponent = Fintype.card V := by
    have hnc := hF.ncard_edgeSet_add_card_connectedComponent
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      Nat.card_eq_fintype_card (α := V), Nat.card_eq_fintype_card (α := F.ConnectedComponent)]
      at hnc
    exact hnc
  have hcardV :
      (Fintype.card V : GenRat) =
        (Fintype.card F.ConnectedComponent : GenRat) + (F.edgeFinset.card : GenRat) := by
    rw [← hcomp, Nat.cast_add, add_comm]
  rw [hcardV, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [h1q]
  ring

/-- **Small-scale magnitude limit of a finite forest**: for any finite acyclic graph `F`,
$\lim_{t \to 0^+} \mathrm{Mag}_{\mathrm{graph}}(F; \mathrm{e}^{-t}) = |\pi_0(F)|$. -/
theorem tendsto_graphMagnitude_of_isAcyclic [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hF : F.IsAcyclic) :
    Tendsto (fun t : ℝ ↦ graphMagnitude F (Real.exp (-t))) (𝓝[>] 0)
      (𝓝 (Fintype.card F.ConnectedComponent : ℝ)) := by
  let inst₀ : Fintype F.ConnectedComponent := inferInstance
  let c : ℕ := @Fintype.card F.ConnectedComponent inst₀
  classical
  have hev :
      (fun t : ℝ ↦
          (c : ℝ) +
            (F.edgeFinset.card : ℝ) * ((1 - Real.exp (-t)) / (1 + Real.exp (-t)))) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ graphMagnitude F (Real.exp (-t)) := by
    filter_upwards [eventually_isUnit_graphSimilarityMatrix_exp_nhdsGT_zero F] with t hu
    have hq_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    rw [← evalGenRat_graphFormalMag_eq_graphMagnitude F hq_pos hu,
      graphFormalMag_of_isAcyclic F hF]
    have hden_ne : evalGenPoly (Real.exp (-t)) hq_pos (1 + genPolyMonomial 1) ≠ 0 := by
      simp only [map_add, map_one, evalGenPoly_monomial, NNReal.coe_one, Real.rpow_one]
      positivity
    have hfrac :
        (1 - genRatMonomial 1) / (1 + genRatMonomial 1) =
          algebraMap GenPoly GenRat (1 - genPolyMonomial 1) /
            algebraMap GenPoly GenRat (1 + genPolyMonomial 1) := by
      simp only [map_sub, map_add, map_one, ← genRatMonomial_def]
    have hrat_def : ((1 - genRatMonomial 1) / (1 + genRatMonomial 1)).IsDefinedAt
        (Real.exp (-t)) hq_pos := by
      rw [hfrac]
      exact GenRat.isDefinedAt_div_of_ne_zero hq_pos _ hden_ne
    have hrat_eval :
        evalGenRat (Real.exp (-t)) hq_pos ((1 - genRatMonomial 1) / (1 + genRatMonomial 1)) =
          (1 - Real.exp (-t)) / (1 + Real.exp (-t)) := by
      rw [hfrac, evalGenRat_div hq_pos hden_ne]
      simp only [map_sub, map_add, map_one, evalGenPoly_monomial, NNReal.coe_one, Real.rpow_one]
    rw [evalGenRat_add hq_pos (GenRat.isDefinedAt_natCast _ _ hq_pos)
        ((GenRat.isDefinedAt_natCast _ _ hq_pos).mul hrat_def),
      evalGenRat_natCast,
      evalGenRat_mul hq_pos (GenRat.isDefinedAt_natCast _ _ hq_pos) hrat_def,
      evalGenRat_natCast, hrat_eval]
    refine congrArg (fun k : ℕ ↦ (k : ℝ) + _) ?_
    exact congrArg (@Fintype.card F.ConnectedComponent) (Subsingleton.elim inst₀ _)
  have hlim_exp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝 0) (𝓝 (Real.exp (-0))) :=
      (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto
    rw [neg_zero, Real.exp_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hlim :
      Tendsto
        (fun t : ℝ ↦
          (c : ℝ) + (F.edgeFinset.card : ℝ) * ((1 - Real.exp (-t)) / (1 + Real.exp (-t))))
        (𝓝[>] 0) (𝓝 (c : ℝ)) := by
    have hlim_frac :
        Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) / (1 + Real.exp (-t))) (𝓝[>] 0)
          (𝓝 (((1 : ℝ) - 1) / (1 + 1))) :=
      (tendsto_const_nhds.sub hlim_exp).div (tendsto_const_nhds.add hlim_exp) (by norm_num)
    rw [show ((1 : ℝ) - 1) / (1 + 1) = 0 by norm_num] at hlim_frac
    have htot :
        Tendsto
          (fun t : ℝ ↦
            (c : ℝ) + (F.edgeFinset.card : ℝ) * ((1 - Real.exp (-t)) / (1 + Real.exp (-t))))
          (𝓝[>] 0) (𝓝 ((c : ℝ) + (F.edgeFinset.card : ℝ) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hlim_frac)
    simpa only [mul_zero, add_zero] using htot
  exact hlim.congr' hev

/-- **Formal magnitude of a finite tree**: for any finite tree `T`,
$\mathrm{Mag}(T) = 1 + |E(T)| \frac{1 - q}{1 + q} \in \mathbb{Q}(q^{\mathbb{R}})$. -/
theorem formalMag_of_isTree [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) [Fact T.Connected] :
    formalMag T.WithGraphDist =
      1 + (T.edgeFinset.card : GenRat) * ((1 - genRatMonomial 1) / (1 + genRatMonomial 1)) := by
  rw [← graphFormalMag_eq_formalMag T, graphFormalMag_of_isAcyclic T hT.isAcyclic]
  have hsub : Subsingleton T.ConnectedComponent :=
    hT.connected.preconnected.subsingleton_connectedComponent
  have hne : Nonempty T.ConnectedComponent :=
    ⟨T.connectedComponentMk hT.connected.nonempty.some⟩
  have hcard : Fintype.card T.ConnectedComponent = 1 :=
    Fintype.card_eq_one_iff_nonempty_unique.mpr ⟨uniqueOfSubsingleton hne.some⟩
  rw [hcard, Nat.cast_one]

/-- Every finite tree `T` equipped with its shortest-walk metric `T.WithGraphDist` satisfies the
one-point property at small scales (`MagnitudeHomology.HasSmallScaleMagnitudeLimit _ 1`). -/
theorem hasSmallScaleMagnitudeLimit_one_of_isTree_via_formalMag [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) [Fact T.Connected] :
    MagnitudeHomology.HasSmallScaleMagnitudeLimit T.WithGraphDist 1 := by
  classical
  refine hasSmallScaleMagnitudeLimit_of_tendsto_nhdsNE_one ?_
  have hev :
      (fun q : ℝ ↦ if hq : 0 < q then evalGenRat q hq (formalMag T.WithGraphDist) else 0) =ᶠ[𝓝[≠] 1]
        fun q : ℝ ↦ 1 + (T.edgeFinset.card : ℝ) * ((1 - q) / (1 + q)) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds one_pos)] with q hq
    have hq_pos : 0 < q := hq
    simp only [hq_pos, ↓reduceDIte, formalMag_of_isTree T hT]
    have hden_ne : evalGenPoly q hq_pos (1 + genPolyMonomial 1) ≠ 0 := by
      simp only [map_add, map_one, evalGenPoly_monomial, NNReal.coe_one, Real.rpow_one]
      positivity
    have hfrac :
        (1 - genRatMonomial 1) / (1 + genRatMonomial 1) =
          algebraMap GenPoly GenRat (1 - genPolyMonomial 1) /
            algebraMap GenPoly GenRat (1 + genPolyMonomial 1) := by
      simp only [map_sub, map_add, map_one, ← genRatMonomial_def]
    have hrat_def : ((1 - genRatMonomial 1) / (1 + genRatMonomial 1)).IsDefinedAt q hq_pos := by
      rw [hfrac]
      exact GenRat.isDefinedAt_div_of_ne_zero hq_pos _ hden_ne
    have hrat_eval :
        evalGenRat q hq_pos ((1 - genRatMonomial 1) / (1 + genRatMonomial 1)) =
          (1 - q) / (1 + q) := by
      rw [hfrac, evalGenRat_div hq_pos hden_ne]
      simp only [map_sub, map_add, map_one, evalGenPoly_monomial, NNReal.coe_one, Real.rpow_one]
    rw [evalGenRat_add hq_pos (GenRat.isDefinedAt_one q hq_pos)
        ((GenRat.isDefinedAt_natCast _ _ hq_pos).mul hrat_def),
      evalGenRat_one,
      evalGenRat_mul hq_pos (GenRat.isDefinedAt_natCast _ _ hq_pos) hrat_def,
      evalGenRat_natCast, hrat_eval]
  have hlim :
      Tendsto (fun q : ℝ ↦ 1 + (T.edgeFinset.card : ℝ) * ((1 - q) / (1 + q)))
        (𝓝[≠] 1) (𝓝 1) := by
    have hlim_frac :
        Tendsto (fun q : ℝ ↦ (1 - q) / (1 + q)) (𝓝 1) (𝓝 (((1 : ℝ) - 1) / (1 + 1))) :=
      (tendsto_const_nhds.sub tendsto_id).div (tendsto_const_nhds.add tendsto_id) (by norm_num)
    rw [show ((1 : ℝ) - 1) / (1 + 1) = 0 by norm_num] at hlim_frac
    have htot :
        Tendsto (fun q : ℝ ↦ (1 : ℝ) + (T.edgeFinset.card : ℝ) * ((1 - q) / (1 + q)))
          (𝓝 1) (𝓝 (1 + (T.edgeFinset.card : ℝ) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hlim_frac)
    simp only [mul_zero, add_zero] at htot
    exact htot.mono_left nhdsWithin_le_nhds
  exact hlim.congr' hev.symm

end ForestAndTree

end Metric
