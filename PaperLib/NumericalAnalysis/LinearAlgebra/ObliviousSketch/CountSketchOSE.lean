/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs
public import PaperLib.Probability.Concentration.CountSketch

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# CountSketch Oblivious Subspace Embedding Theorem

This module bridges the CountSketch squared-norm subspace embedding bound from
`PaperLib.Probability.Concentration.CountSketch`
(`Matrix.probReal_countSketch_subspaceEmbedding`) to the canonical norm-form oblivious subspace
embedding interface `Matrix.IsObliviousSubspaceEmbedding` in
`PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs`, unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Norm-form subspace embedding for CountSketch
   (`PaperLib.Matrix.probReal_countSketchMatrixMeasure_isNormSubspaceEmbedding`)**: for any
   `s > 0`, `A : Matrix (Fin m) (Fin d) ℝ`, `0 < ε < 1`, `0 < δ`, and
   `2 * d ^ 2 / (ε ^ 2 * δ) ≤ s`, `Matrix.countSketchMatrixMeasure s m hs` produces a norm-form
   `ε`-subspace embedding of `LinearMap.range A.toEuclideanLin` with probability at least `1 - δ`.
2. **Rank-zero base case
   (`PaperLib.Matrix.isObliviousSubspaceEmbedding_countSketchMatrixMeasure_zero`)**: at `r = 0`,
   `Matrix.countSketchMatrixMeasure s m hs` is a `(0, ε, δ)`-oblivious subspace embedding for all
   `s > 0`, `m : ℕ`, `0 ≤ ε < 1`, and `0 ≤ δ ≤ 1`.
3. **CountSketch oblivious subspace embedding theorem
   (`PaperLib.Matrix.isObliviousSubspaceEmbedding_countSketchMatrixMeasure`)**: for all
   `s, m, r : ℕ` with `0 < s`, `0 < ε < 1`, `0 < δ ≤ 1`, and `2 * r ^ 2 / (ε ^ 2 * δ) ≤ s`,
   `Matrix.countSketchMatrixMeasure s m hs` is an `(r, ε, δ)`-oblivious subspace embedding.
4. **Rank-two impossibility theorem
   (`PaperLib.Matrix.not_isObliviousSubspaceEmbedding_countSketch_rank_two`)**: at `s = 1`, `m = 2`,
   `r = 2`, `ε = 1 / 2`, and `δ = 1 / 2`, `Matrix.countSketchMatrixMeasure 1 2` is not a
   `(2, 1 / 2, 1 / 2)`-oblivious subspace embedding because every `1 × 2` realization has rank at
   most `1 < 2`.

## Main results

- `PaperLib.Matrix.probReal_countSketchMatrixMeasure_isNormSubspaceEmbedding`
- `PaperLib.Matrix.isObliviousSubspaceEmbedding_countSketchMatrixMeasure_zero`
- `PaperLib.Matrix.isObliviousSubspaceEmbedding_countSketchMatrixMeasure`
- `PaperLib.Matrix.not_isObliviousSubspaceEmbedding_countSketch_rank_two`

## References

- Kenneth L. Clarkson and David P. Woodruff, *Low Rank Approximation and Regression in Input
  Sparsity Time*, STOC 2013 (`arXiv:1207.6365`, `doi:10.48550/arxiv.1207.6365`).
- Xiangrui Meng and Michael W. Mahoney, *Low-distortion Subspace Embeddings in Input-sparsity Time
  and Applications to Robust Linear Regression*, STOC 2013 (`arXiv:1210.3135`,
  `doi:10.48550/arxiv.1210.3135`).
- Jelani Nelson and Huy L. Nguyên, *OSNAP: Faster Numerical Linear Algebra Algorithms via Sparser
  Subspace Embeddings*, FOCS 2013 (`doi:10.1109/focs.2013.21`).
- David P. Woodruff, *Sketching as a Tool for Numerical Linear Algebra*, Foundations and Trends in
  Theoretical Computer Science, 2014 (`doi:10.1561/0400000060`).
- Roman Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018
  (`ISBN 978-1-108-41519-4`, `doi:10.1017/9781108231596`).
-/

public section

open Matrix MeasureTheory

namespace PaperLib.Matrix

section CountSketchOSE

/-- Norm-form subspace embedding bound for `Matrix.countSketchMatrixMeasure`: for `0 < s`,
`A : Matrix (Fin m) (Fin d) ℝ`, `0 < ε < 1`, `0 < δ`, and `2 * d ^ 2 / (ε ^ 2 * δ) ≤ s`,
`countSketchMatrixMeasure s m hs` yields an `ε`-norm subspace embedding for
`LinearMap.range A.toEuclideanLin` with probability at least `1 - δ`. -/
theorem probReal_countSketchMatrixMeasure_isNormSubspaceEmbedding {s m d : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin d) ℝ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hs_ge : 2 * (d : ℝ) ^ 2 / (ε ^ 2 * δ) ≤ (s : ℝ)) :
    1 - δ ≤ (countSketchMatrixMeasure s m hs).real
      {S : Matrix (Fin s) (Fin m) ℝ |
        S.IsNormSubspaceEmbedding (LinearMap.range A.toEuclideanLin) ε} :=
  (probReal_countSketch_subspaceEmbedding hs A hε0 hε1 hδ0 hs_ge).trans
    (measureReal_mono fun _ hS ↦ IsSubspaceEmbedding.to_isNormSubspaceEmbedding hS)

/-- At rank `r = 0`, `Matrix.countSketchMatrixMeasure s m hs` is a `(0, ε, δ)`-oblivious subspace
embedding for every `0 < s`, `m : ℕ`, `0 ≤ ε < 1`, and `0 ≤ δ ≤ 1`. -/
theorem isObliviousSubspaceEmbedding_countSketchMatrixMeasure_zero (s m : ℕ) (hs : 0 < s)
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsObliviousSubspaceEmbedding (countSketchMatrixMeasure s m hs) 0 ε δ := by
  refine ⟨inferInstance, hε0, hε1, hδ0, hδ1, fun W hW ↦ ?_⟩
  have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW
  have huniv :
      {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding W ε} = Set.univ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, isNormSubspaceEmbedding_iff,
      hε0, hε1, true_and]
    intro y hy
    rw [hWbot, Submodule.mem_bot] at hy
    simp [hy]
  rw [huniv, probReal_univ]
  linarith

/-- **CountSketch Oblivious Subspace Embedding Theorem**: for `0 < s`, `0 < ε < 1`, `0 < δ ≤ 1`,
and `2 * r ^ 2 / (ε ^ 2 * δ) ≤ s`, `Matrix.countSketchMatrixMeasure s m hs` is an
`(r, ε, δ)`-oblivious subspace embedding. -/
theorem isObliviousSubspaceEmbedding_countSketchMatrixMeasure {s m r : ℕ} (hs : 0 < s)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hs_ge : 2 * (r : ℝ) ^ 2 / (ε ^ 2 * δ) ≤ (s : ℝ)) :
    IsObliviousSubspaceEmbedding (countSketchMatrixMeasure s m hs) r ε δ := by
  rw [isObliviousSubspaceEmbedding_iff_orthonormal_cols]
  refine ⟨inferInstance, hε0.le, hε1, hδ0.le, hδ1, fun U _ ↦
    probReal_countSketchMatrixMeasure_isNormSubspaceEmbedding hs U hε0 hε1 hδ0 hs_ge⟩

end CountSketchOSE

section Witnesses

-- Concrete positive sanity check at `s = 64`, `m = 3`, `r = 2`, `ε = 1 / 2`, and `δ = 1 / 2`.
example :
    IsObliviousSubspaceEmbedding (countSketchMatrixMeasure 64 3 (by decide)) 2 (1 / 2) (1 / 2) :=
  isObliviousSubspaceEmbedding_countSketchMatrixMeasure (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Rank-two impossibility for `s = 1`: `Matrix.countSketchMatrixMeasure 1 2` cannot be a
`(2, 1 / 2, 1 / 2)`-oblivious subspace embedding because every `1 × 2` realization has rank at
most `1 < 2`. -/
theorem not_isObliviousSubspaceEmbedding_countSketch_rank_two :
    ¬ IsObliviousSubspaceEmbedding
        (countSketchMatrixMeasure 1 2 (by decide)) 2 (1 / 2) (1 / 2) := by
  intro hμ
  have hW : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = 2 := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  have hpos :
      0 < (countSketchMatrixMeasure 1 2 (by decide)).real
        {S : Matrix (Fin 1) (Fin 2) ℝ | S.IsNormSubspaceEmbedding ⊤ (1 / 2)} :=
    lt_of_lt_of_le (by norm_num) (hμ.prob_subspace_ge hW)
  have hne :
      {S : Matrix (Fin 1) (Fin 2) ℝ | S.IsNormSubspaceEmbedding ⊤ (1 / 2)}.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hemp ↦ by
      rw [hemp, measureReal_empty] at hpos
      exact lt_irrefl 0 hpos
  obtain ⟨S, hS⟩ := hne
  have hinj : Function.Injective S.toEuclideanLin := fun _x _y hxy ↦
    hS.injOn Submodule.mem_top Submodule.mem_top hxy
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hfin
  omega

end Witnesses

end PaperLib.Matrix
