module

public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixCompletion.Coherence
public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixCompletion.QueryTree

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Adaptive Low-Rank Matrix Completion (Krishnamurthy–Singh)

This module formalizes the Krishnamurthy–Singh adaptive column-space matrix completion algorithm
(`PaperLib.Matrix.ksAdaptiveMatrixComplete`) inside `namespace PaperLib.Matrix`, together with
deterministic query and rank bounds, the full probabilistic recovery guarantee under subspace
coherence, and concrete positive and rank-budget sharpness witnesses:

1. **Algorithm and sampling space**: `PaperLib.Matrix.ksBlockSize` defines the column-wise uniform
   row sample budget `m₀ = ⌈12 μ₀ r log(2 r² / δ)⌉`, `PaperLib.Matrix.ksRowBlockMeasure` and
   `PaperLib.Matrix.ksMeasure` construct the uniform product sampling measures,
   `PaperLib.Matrix.ksBasisMatrix` packs the accumulated basis columns, and
   `PaperLib.Matrix.ksAdaptiveStep` / `PaperLib.Matrix.ksAdaptiveMatrixComplete` realize the
   adaptive `PaperLib.ProbabilityTheory.AdaptiveQueryTree` algorithm (with explicit domain guards
   and a direct full-query branch when `n ≤ m₀ + r`) independently of `M`.
2. **Deterministic query and rank bounds**:
   `PaperLib.Matrix.queryCount_ksAdaptiveMatrixComplete_le_nat` proves the unconditional bound
   `queryCount ≤ n * m₀ + 2 * n * r` via a telescoping rank-growth invariant along `seqFin`;
   `PaperLib.Matrix.queryCount_ksAdaptiveMatrixComplete_le` deduces the
   `36 μ₀ n r log²(2 r² / δ)` bound; and `PaperLib.Matrix.rank_eval_ksAdaptiveMatrixComplete_le`
   shows that outputs outside the full-matrix branch always have rank at most `r`.
3. **Probabilistic recovery via Matrix Chernoff and sequential supermartingale**:
   `PaperLib.Matrix.ksAdaptiveMatrixComplete_spec` combines orthonormal column-space extension,
   leverage-score monotonicity (`PaperLib.Matrix.leverageScore_eq_norm_sq_starProjection`,
   `PaperLib.Submodule.norm_sq_starProjection_mono`), the lower-tail Matrix Chernoff bound
   (`Matrix.probReal_minEigenvalue_sum_le_exp_div_three`), and the rank-budget sequential
   stopping-time theorem (`PaperLib.ProbabilityTheory.measureReal_seqRun_fail_le_of_rankBudget`) to
   prove exact recovery with probability at least `1 - δ`.
4. **Coherence and `r ≥ 2` corollaries, plus concrete witnesses**:
   `PaperLib.Matrix.ksAdaptiveMatrixComplete_of_coherence` and
   `PaperLib.Matrix.ksAdaptiveMatrixComplete_rank_ge_two` package the bound in terms of
   `PaperLib.Submodule.coherence`; concrete witnesses verify exact `Fin 2` rank-`1` recovery and
   sharpness when the rank budget `r` is set below `M.rank`.

## Main declarations

- `PaperLib.Matrix.ksBlockSize`, `PaperLib.Matrix.ksBlockSize_def`,
  `PaperLib.Matrix.ksBlockSize_zero_left`.
- `PaperLib.Matrix.ksRowBlockMeasure`, `PaperLib.Matrix.ksRowBlockMeasure_def`,
  `PaperLib.Matrix.instIsProbabilityMeasureKsRowBlockMeasure`, `PaperLib.Matrix.ksMeasure`,
  `PaperLib.Matrix.ksMeasure_def`, `PaperLib.Matrix.ksMeasure_eq_pi`,
  `PaperLib.Matrix.instIsProbabilityMeasureKsMeasure`.
- `PaperLib.Matrix.ksBasisMatrix`, `PaperLib.Matrix.ksBasisMatrix_def`,
  `PaperLib.Matrix.ksBasisMatrix_apply`, `PaperLib.Matrix.ksAdaptiveStep`,
  `PaperLib.Matrix.ksAdaptiveStep_def`, `PaperLib.Matrix.ksAdaptiveMatrixComplete`,
  `PaperLib.Matrix.ksAdaptiveMatrixComplete_def`,
  `PaperLib.Matrix.ksAdaptiveMatrixComplete_zero_rank`,
  `PaperLib.Matrix.ksAdaptiveMatrixComplete_zero_dim`,
  `PaperLib.Matrix.ksAdaptiveMatrixComplete_of_one_le`,
  `PaperLib.Matrix.ksAdaptiveMatrixComplete_of_lt_one`,
  `PaperLib.Matrix.ksAdaptiveMatrixComplete_of_le`,
  `PaperLib.Matrix.ksAdaptiveMatrixComplete_of_lt`.
- `PaperLib.Matrix.queryCount_ksAdaptiveMatrixComplete_le_nat`,
  `PaperLib.Matrix.queryCount_ksAdaptiveMatrixComplete_le`,
  `PaperLib.Matrix.eval_ksAdaptiveMatrixComplete_of_le`,
  `PaperLib.Matrix.rank_eval_ksAdaptiveMatrixComplete_le`.
- `PaperLib.Matrix.ksAdaptiveMatrixComplete_spec`,
  `PaperLib.Matrix.ksAdaptiveMatrixComplete_of_coherence`,
  `PaperLib.Matrix.ksAdaptiveMatrixComplete_rank_ge_two`.
- `PaperLib.Matrix.ksAdaptiveMatrixComplete_witness_fin_two`,
  `PaperLib.Matrix.ksAdaptiveMatrixComplete_rank_budget_sharpness_fin_two`,
  `PaperLib.Matrix.ksAdaptiveMatrixComplete_rank_budget_sharpness`.
-/

public section

open MeasureTheory ProbabilityTheory
open PaperLib.ProbabilityTheory
open scoped InnerProductSpace Matrix MatrixOrder

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Block Size, Uniform Sampling Measures, and Adaptive Query Tree -/

section AlgorithmDefs

/-- Sample block size `⌈12 * μ₀ * r * log (2 * r² / δ)⌉` per column in the Krishnamurthy–Singh
adaptive matrix completion algorithm. -/
noncomputable def ksBlockSize (r : ℕ) (μ₀ δ : ℝ) : ℕ :=
  Nat.ceil (12 * μ₀ * (r : ℝ) * Real.log (2 * (r : ℝ) ^ 2 / δ))

/-- Definitional expansion of `PaperLib.Matrix.ksBlockSize`. -/
theorem ksBlockSize_def (r : ℕ) (μ₀ δ : ℝ) :
    ksBlockSize r μ₀ δ = Nat.ceil (12 * μ₀ * (r : ℝ) * Real.log (2 * (r : ℝ) ^ 2 / δ)) := by rfl

/-- When `r = 0`, `PaperLib.Matrix.ksBlockSize` is `0`. -/
@[simp, grind =]
theorem ksBlockSize_zero_left (μ₀ δ : ℝ) : ksBlockSize 0 μ₀ δ = 0 := by
  simp [ksBlockSize_def]

/-- Independent uniform row-index sampling measure on `Fin m₀ → Fin n` for `n > 0`. -/
noncomputable def ksRowBlockMeasure (n m₀ : ℕ) [NeZero n] : Measure (Fin m₀ → Fin n) :=
  Measure.pi fun _ : Fin m₀ ↦ (PMF.ofFintype (fun _ : Fin n ↦ ((n : ENNReal)⁻¹)) (by
    simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n))
      (ENNReal.natCast_ne_top n)])).toMeasure

/-- Definitional expansion of `PaperLib.Matrix.ksRowBlockMeasure`. -/
theorem ksRowBlockMeasure_def (n m₀ : ℕ) [NeZero n] :
    ksRowBlockMeasure n m₀ = Measure.pi fun _ : Fin m₀ ↦
      (PMF.ofFintype (fun _ : Fin n ↦ ((n : ENNReal)⁻¹)) (by
        simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n))
          (ENNReal.natCast_ne_top n)])).toMeasure := by rfl

/-- `PaperLib.Matrix.ksRowBlockMeasure` is a probability measure whenever `[NeZero n]`. -/
instance instIsProbabilityMeasureKsRowBlockMeasure (n m₀ : ℕ) [NeZero n] :
    IsProbabilityMeasure (ksRowBlockMeasure n m₀) := by rw [ksRowBlockMeasure_def]; infer_instance

/-- Joint column-wise uniform row-block sampling measure on `Fin n → Fin m₀ → Fin n` (totalized
via `Measure.dirac` at `n = 0`). -/
noncomputable def ksMeasure (n m₀ : ℕ) : Measure (Fin n → Fin m₀ → Fin n) :=
  if hn : 0 < n then
    have : NeZero n := ⟨hn.ne'⟩
    Measure.pi fun _ : Fin n ↦ ksRowBlockMeasure n m₀
  else Measure.dirac fun i ↦ False.elim (hn (Nat.zero_lt_of_lt i.2))

/-- Definitional expansion of `PaperLib.Matrix.ksMeasure`. -/
theorem ksMeasure_def (n m₀ : ℕ) :
    ksMeasure n m₀ = if hn : 0 < n then
        have : NeZero n := ⟨hn.ne'⟩
        Measure.pi fun _ : Fin n ↦ ksRowBlockMeasure n m₀
      else Measure.dirac fun i ↦ False.elim (hn (Nat.zero_lt_of_lt i.2)) := by rfl

/-- For `[NeZero n]`, `PaperLib.Matrix.ksMeasure n m₀` equals the product of
`PaperLib.Matrix.ksRowBlockMeasure`. -/
@[simp, grind =]
theorem ksMeasure_eq_pi (n m₀ : ℕ) [NeZero n] :
    ksMeasure n m₀ = Measure.pi fun _ : Fin n ↦ ksRowBlockMeasure n m₀ := by
  rw [ksMeasure_def]; split_ifs with hn
  · rfl
  · exact False.elim (hn (NeZero.pos n))

/-- `PaperLib.Matrix.ksMeasure n m₀` is a probability measure for all `n m₀ : ℕ`. -/
instance instIsProbabilityMeasureKsMeasure (n m₀ : ℕ) : IsProbabilityMeasure (ksMeasure n m₀) := by
  rw [ksMeasure_def]; split_ifs with hn
  · have : NeZero n := ⟨hn.ne'⟩; infer_instance
  · infer_instance

/-- Matrix whose columns are the vectors in `basis : List (Fin n → ℝ)` in order. -/
def ksBasisMatrix {n : ℕ} (basis : List (Fin n → ℝ)) : Matrix (Fin n) (Fin basis.length) ℝ :=
  Matrix.of fun i (t : Fin basis.length) ↦ basis[t.1] i

/-- Definitional expansion of `PaperLib.Matrix.ksBasisMatrix`. -/
theorem ksBasisMatrix_def {n : ℕ} (basis : List (Fin n → ℝ)) :
    ksBasisMatrix basis = Matrix.of fun i (t : Fin basis.length) ↦ basis[t.1] i := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.ksBasisMatrix`. -/
@[simp, grind =]
theorem ksBasisMatrix_apply {n : ℕ} (basis : List (Fin n → ℝ)) (i : Fin n)
    (t : Fin basis.length) : ksBasisMatrix basis i t = basis[t.1] i := by rfl

section AdaptiveStepSec

attribute [local instance 10] Classical.propDecidable

/-- Single column step of the Krishnamurthy–Singh adaptive matrix completion algorithm at column
`j : Fin n` with row block `a : Fin m₀ → Fin n`, transforming `(basis, cols)`. -/
noncomputable def ksAdaptiveStep (n r m₀ : ℕ) (j : Fin n) (a : Fin m₀ → Fin n)
    (s : List (Fin n → ℝ) × (Fin n → Fin n → ℝ)) :
    AdaptiveQueryTree (Fin n × Fin n) ℝ (List (Fin n → ℝ) × (Fin n → Fin n → ℝ)) :=
  let B_mat := ksBasisMatrix s.1
  AdaptiveQueryTree.queryFin (fun t : Fin m₀ ↦ (a t, j)) fun v_obs ↦
    if v_obs ∈ LinearMap.range ((B_mat.submatrix a id).mulVecLin) then
      if hinj : Function.Injective B_mat.mulVec then
        let τ : Fin s.1.length → Fin n :=
          Classical.choose (exists_isUnit_row_submatrix_of_mulVec_injective hinj)
        AdaptiveQueryTree.queryFin (fun t : Fin s.1.length ↦ (τ t, j)) fun v_τ ↦
          let col_j : Fin n → ℝ := B_mat *ᵥ ((B_mat.submatrix τ id)⁻¹ *ᵥ v_τ)
          .done (s.1, Function.update s.2 j col_j)
      else .done s
    else if s.1.length < r then
      AdaptiveQueryTree.queryFin (fun i : Fin n ↦ (i, j)) fun col_j ↦
        .done (s.1 ++ [col_j], Function.update s.2 j col_j)
    else .done s

/-- Definitional expansion of `PaperLib.Matrix.ksAdaptiveStep`. -/
theorem ksAdaptiveStep_def (n r m₀ : ℕ) (j : Fin n) (a : Fin m₀ → Fin n)
    (s : List (Fin n → ℝ) × (Fin n → Fin n → ℝ)) :
    ksAdaptiveStep n r m₀ j a s =
      let B_mat := ksBasisMatrix s.1
      AdaptiveQueryTree.queryFin (fun t : Fin m₀ ↦ (a t, j)) fun v_obs ↦
        if v_obs ∈ LinearMap.range ((B_mat.submatrix a id).mulVecLin) then
          if hinj : Function.Injective B_mat.mulVec then
            let τ : Fin s.1.length → Fin n :=
              Classical.choose (exists_isUnit_row_submatrix_of_mulVec_injective hinj)
            AdaptiveQueryTree.queryFin (fun t : Fin s.1.length ↦ (τ t, j)) fun v_τ ↦
              let col_j : Fin n → ℝ := B_mat *ᵥ ((B_mat.submatrix τ id)⁻¹ *ᵥ v_τ)
              .done (s.1, Function.update s.2 j col_j)
          else .done s
        else if s.1.length < r then
          AdaptiveQueryTree.queryFin (fun i : Fin n ↦ (i, j)) fun col_j ↦
            .done (s.1 ++ [col_j], Function.update s.2 j col_j)
        else .done s := by rfl

/-- The Krishnamurthy–Singh adaptive matrix completion algorithm as a deterministic
`PaperLib.ProbabilityTheory.AdaptiveQueryTree` driven by column-wise row samples `ω`. -/
noncomputable def ksAdaptiveMatrixComplete (n r : ℕ) (μ₀ δ : ℝ)
    (ω : Fin n → Fin (ksBlockSize r μ₀ δ) → Fin n) :
    AdaptiveQueryTree (Fin n × Fin n) ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  let m₀ := ksBlockSize r μ₀ δ
  if r = 0 ∨ n = 0 ∨ 1 ≤ δ ∨ μ₀ < 1 then .done 0
  else if n ≤ m₀ + r then
    AdaptiveQueryTree.queryFin (fun k : Fin (n * n) ↦ finProdFinEquiv.symm k) fun vals ↦
      .done (Matrix.of fun i j ↦ vals (finProdFinEquiv (i, j)))
  else
    (AdaptiveQueryTree.seqFin (([], 0) : List (Fin n → ℝ) × (Fin n → Fin n → ℝ))
      fun j s ↦ ksAdaptiveStep n r m₀ j (ω j) s).bind fun s ↦
      .done (Matrix.of fun i j ↦ s.2 j i)

/-- Definitional expansion of `PaperLib.Matrix.ksAdaptiveMatrixComplete`. -/
theorem ksAdaptiveMatrixComplete_def (n r : ℕ) (μ₀ δ : ℝ)
    (ω : Fin n → Fin (ksBlockSize r μ₀ δ) → Fin n) :
    ksAdaptiveMatrixComplete n r μ₀ δ ω =
      let m₀ := ksBlockSize r μ₀ δ
      if r = 0 ∨ n = 0 ∨ 1 ≤ δ ∨ μ₀ < 1 then .done 0
      else if n ≤ m₀ + r then
        AdaptiveQueryTree.queryFin (fun k : Fin (n * n) ↦ finProdFinEquiv.symm k) fun vals ↦
          .done (Matrix.of fun i j ↦ vals (finProdFinEquiv (i, j)))
      else
        (AdaptiveQueryTree.seqFin (([], 0) : List (Fin n → ℝ) × (Fin n → Fin n → ℝ))
          fun j s ↦ ksAdaptiveStep n r m₀ j (ω j) s).bind fun s ↦
          .done (Matrix.of fun i j ↦ s.2 j i) := by rfl

end AdaptiveStepSec

/-- When `r = 0`, `PaperLib.Matrix.ksAdaptiveMatrixComplete` immediately returns `0`. -/
@[simp, grind =]
theorem ksAdaptiveMatrixComplete_zero_rank (n : ℕ) (μ₀ δ : ℝ)
    (ω : Fin n → Fin (ksBlockSize 0 μ₀ δ) → Fin n) :
    ksAdaptiveMatrixComplete n 0 μ₀ δ ω = .done 0 := by
  simp [ksAdaptiveMatrixComplete_def]

/-- When `n = 0`, `PaperLib.Matrix.ksAdaptiveMatrixComplete` immediately returns `0`. -/
@[simp, grind =]
theorem ksAdaptiveMatrixComplete_zero_dim (r : ℕ) (μ₀ δ : ℝ)
    (ω : Fin 0 → Fin (ksBlockSize r μ₀ δ) → Fin 0) :
    ksAdaptiveMatrixComplete 0 r μ₀ δ ω = .done 0 := by
  simp [ksAdaptiveMatrixComplete_def]

/-- When `1 ≤ δ`, `PaperLib.Matrix.ksAdaptiveMatrixComplete` immediately returns `0`. -/
@[simp, grind =]
theorem ksAdaptiveMatrixComplete_of_one_le {n r : ℕ} {μ₀ δ : ℝ} (hδ : 1 ≤ δ)
    (ω : Fin n → Fin (ksBlockSize r μ₀ δ) → Fin n) :
    ksAdaptiveMatrixComplete n r μ₀ δ ω = .done 0 := by
  simp [ksAdaptiveMatrixComplete_def, hδ]

/-- When `μ₀ < 1`, `PaperLib.Matrix.ksAdaptiveMatrixComplete` immediately returns `0`. -/
@[simp, grind =]
theorem ksAdaptiveMatrixComplete_of_lt_one {n r : ℕ} {μ₀ δ : ℝ} (hμ₀ : μ₀ < 1)
    (ω : Fin n → Fin (ksBlockSize r μ₀ δ) → Fin n) :
    ksAdaptiveMatrixComplete n r μ₀ δ ω = .done 0 := by
  simp [ksAdaptiveMatrixComplete_def, hμ₀]

/-- In the small-dimension regime `n ≤ m₀ + r` (outside the trivial guards),
`PaperLib.Matrix.ksAdaptiveMatrixComplete` queries all `n * n` entries directly. -/
theorem ksAdaptiveMatrixComplete_of_le {n r : ℕ} {μ₀ δ : ℝ}
    (hr : r ≠ 0) (hn : n ≠ 0) (hδ : δ < 1) (hμ₀ : 1 ≤ μ₀)
    (hle : n ≤ ksBlockSize r μ₀ δ + r)
    (ω : Fin n → Fin (ksBlockSize r μ₀ δ) → Fin n) :
    ksAdaptiveMatrixComplete n r μ₀ δ ω =
      AdaptiveQueryTree.queryFin (fun k : Fin (n * n) ↦ finProdFinEquiv.symm k) fun vals ↦
        .done (Matrix.of fun i j ↦ vals (finProdFinEquiv (i, j))) := by
  simp [ksAdaptiveMatrixComplete_def, hr, hn, not_le.mpr hδ, not_lt.mpr hμ₀, hle]

/-- In the adaptive regime `m₀ + r < n` (outside the trivial guards),
`PaperLib.Matrix.ksAdaptiveMatrixComplete` runs
`PaperLib.ProbabilityTheory.AdaptiveQueryTree.seqFin` over the `n` columns. -/
theorem ksAdaptiveMatrixComplete_of_lt {n r : ℕ} {μ₀ δ : ℝ}
    (hr : r ≠ 0) (hn : n ≠ 0) (hδ : δ < 1) (hμ₀ : 1 ≤ μ₀)
    (hlt : ksBlockSize r μ₀ δ + r < n)
    (ω : Fin n → Fin (ksBlockSize r μ₀ δ) → Fin n) :
    ksAdaptiveMatrixComplete n r μ₀ δ ω =
      (AdaptiveQueryTree.seqFin (([], 0) : List (Fin n → ℝ) × (Fin n → Fin n → ℝ))
        fun j s ↦ ksAdaptiveStep n r (ksBlockSize r μ₀ δ) j (ω j) s).bind fun s ↦
        .done (Matrix.of fun i j ↦ s.2 j i) := by
  simp [ksAdaptiveMatrixComplete_def, hr, hn, not_le.mpr hδ, not_lt.mpr hμ₀, Nat.not_le.mpr hlt]

end AlgorithmDefs

/-! ### 2. Deterministic Query Complexity and Output Rank Bounds -/

section DeterministicBounds

private lemma ksAdaptiveStep_eval_length {n r m₀ : ℕ} (j : Fin n) (a : Fin m₀ → Fin n)
    (s : List (Fin n → ℝ) × (Fin n → Fin n → ℝ)) (x : (Fin n × Fin n) → ℝ)
    (hlen : s.1.length ≤ r) :
    let s' := (ksAdaptiveStep n r m₀ j a s).eval x
    s.1.length ≤ s'.1.length ∧ s'.1.length ≤ r ∧
      (ksAdaptiveStep n r m₀ j a s).queryCount x ≤
        m₀ + r + (s'.1.length - s.1.length) * n := by
  classical
  rw [ksAdaptiveStep_def]
  simp only [AdaptiveQueryTree.eval_queryFin, AdaptiveQueryTree.queryCount_queryFin]
  split_ifs with hmem hinj hlt
  · simp only [AdaptiveQueryTree.eval_queryFin, AdaptiveQueryTree.eval_done,
      AdaptiveQueryTree.queryCount_queryFin, AdaptiveQueryTree.queryCount_done, add_zero]
    exact ⟨le_rfl, hlen, by simp only [Nat.sub_self, zero_mul, add_zero]; omega⟩
  · simp only [AdaptiveQueryTree.eval_done, AdaptiveQueryTree.queryCount_done, add_zero]
    exact ⟨le_rfl, hlen, by omega⟩
  · simp only [AdaptiveQueryTree.eval_queryFin, AdaptiveQueryTree.eval_done,
      AdaptiveQueryTree.queryCount_queryFin, AdaptiveQueryTree.queryCount_done, add_zero,
      List.length_append, List.length_singleton, Nat.add_sub_cancel_left, one_mul]
    exact ⟨Nat.le_succ _, hlt, by omega⟩
  · simp only [AdaptiveQueryTree.eval_done, AdaptiveQueryTree.queryCount_done, add_zero]
    exact ⟨le_rfl, hlen, by omega⟩

private lemma queryCount_seqFin_ksAdaptiveStep_le {n r m₀ : ℕ} :
    ∀ {N : ℕ} (init : List (Fin n → ℝ) × (Fin n → Fin n → ℝ))
      (f : Fin N → Fin n) (a : Fin N → Fin m₀ → Fin n) (x : (Fin n × Fin n) → ℝ),
      init.1.length ≤ r →
      (AdaptiveQueryTree.seqFin init fun j s ↦ ksAdaptiveStep n r m₀ (f j) (a j) s).queryCount x ≤
        N * (m₀ + r) + (r - init.1.length) * n
  | 0, _, _, _, _, _ => by simp
  | N + 1, init, f, a, x, hlen => by
    rw [AdaptiveQueryTree.seqFin_succ, AdaptiveQueryTree.queryCount_bind]
    have hstep := ksAdaptiveStep_eval_length (f 0) (a 0) init x hlen
    dsimp only at hstep
    rcases hstep with ⟨hle_len, hle_r, hq0⟩
    have hih := queryCount_seqFin_ksAdaptiveStep_le
      ((ksAdaptiveStep n r m₀ (f 0) (a 0) init).eval x)
      (fun j ↦ f j.succ) (fun j ↦ a j.succ) x hle_r
    have hmul :
        (((ksAdaptiveStep n r m₀ (f 0) (a 0) init).eval x).1.length - init.1.length) * n +
          (r - ((ksAdaptiveStep n r m₀ (f 0) (a 0) init).eval x).1.length) * n =
        (r - init.1.length) * n := by
      rw [← Nat.add_mul]; congr 1; omega
    calc (ksAdaptiveStep n r m₀ (f 0) (a 0) init).queryCount x +
          (AdaptiveQueryTree.seqFin ((ksAdaptiveStep n r m₀ (f 0) (a 0) init).eval x)
            fun j s ↦ ksAdaptiveStep n r m₀ (f j.succ) (a j.succ) s).queryCount x
        ≤ (m₀ + r + (((ksAdaptiveStep n r m₀ (f 0) (a 0) init).eval x).1.length -
            init.1.length) * n) +
          (N * (m₀ + r) + (r - ((ksAdaptiveStep n r m₀ (f 0) (a 0) init).eval x).1.length) * n) :=
          Nat.add_le_add hq0 hih
      _ = (N + 1) * (m₀ + r) + (r - init.1.length) * n := by nlinarith

/-- **Unconditional natural-number query bound**: on any matrix `M` and sampling table `ω`,
`PaperLib.Matrix.ksAdaptiveMatrixComplete` executes at most `n * ksBlockSize r μ₀ δ + 2 * n * r`
entry queries. -/
theorem queryCount_ksAdaptiveMatrixComplete_le_nat (n r : ℕ) (μ₀ δ : ℝ)
    (ω : Fin n → Fin (ksBlockSize r μ₀ δ) → Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    (ksAdaptiveMatrixComplete n r μ₀ δ ω).queryCount (fun p ↦ M p.1 p.2) ≤
      n * ksBlockSize r μ₀ δ + 2 * n * r := by
  by_cases hr : r = 0
  · subst hr; simp
  by_cases hn : n = 0
  · subst hn; simp
  by_cases hδ : 1 ≤ δ
  · simp [hδ]
  by_cases hμ₀ : μ₀ < 1
  · simp [hμ₀]
  have hδ_lt : δ < 1 := lt_of_not_ge hδ
  have hμ₀_le : 1 ≤ μ₀ := le_of_not_gt hμ₀
  by_cases hle : n ≤ ksBlockSize r μ₀ δ + r
  · rw [ksAdaptiveMatrixComplete_of_le hr hn hδ_lt hμ₀_le hle]
    simp only [AdaptiveQueryTree.queryCount_queryFin, AdaptiveQueryTree.queryCount_done, add_zero]
    have hnn : n * n ≤ n * (ksBlockSize r μ₀ δ + r) := Nat.mul_le_mul_left n hle
    nlinarith
  · have hlt : ksBlockSize r μ₀ δ + r < n := lt_of_not_ge hle
    rw [ksAdaptiveMatrixComplete_of_lt hr hn hδ_lt hμ₀_le hlt]
    simp only [AdaptiveQueryTree.queryCount_bind, AdaptiveQueryTree.queryCount_done, add_zero]
    have hseq := queryCount_seqFin_ksAdaptiveStep_le (n := n) (r := r) (m₀ := ksBlockSize r μ₀ δ)
      ([], 0) (fun j ↦ j) ω (fun p ↦ M p.1 p.2) (Nat.zero_le r)
    simp only [List.length_nil, Nat.sub_zero] at hseq
    nlinarith

private lemma one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    have h := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
    linarith
  have hlog : Real.log (1 / 2 : ℝ) < Real.log (Real.exp (-1 / 2)) :=
    Real.log_lt_log (by norm_num) hexp
  rw [Real.log_exp, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hlog
  linarith

/-- **Real-valued sample-complexity bound**: whenever `1 ≤ μ₀` and `0 < δ`, on every matrix `M`
and sampling table `ω`, `PaperLib.Matrix.ksAdaptiveMatrixComplete` executes at most
`36 * μ₀ * n * r * (Real.log (2 * r² / δ)) ^ 2` queries. -/
theorem queryCount_ksAdaptiveMatrixComplete_le {n r : ℕ} {μ₀ δ : ℝ}
    (hμ₀ : 1 ≤ μ₀) (hδ : 0 < δ)
    (ω : Fin n → Fin (ksBlockSize r μ₀ δ) → Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    ((ksAdaptiveMatrixComplete n r μ₀ δ ω).queryCount (fun p ↦ M p.1 p.2) : ℝ) ≤
      36 * μ₀ * (n : ℝ) * (r : ℝ) * (Real.log (2 * (r : ℝ) ^ 2 / δ)) ^ 2 := by
  by_cases hr : r = 0
  · subst hr; simp
  by_cases hn : n = 0
  · subst hn; simp
  by_cases hδ1 : 1 ≤ δ
  · rw [ksAdaptiveMatrixComplete_of_one_le hδ1]
    simp only [AdaptiveQueryTree.queryCount_done, Nat.cast_zero]
    positivity
  have hδ_lt : δ < 1 := lt_of_not_ge hδ1
  have hr_ge : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have harg : (2 : ℝ) < 2 * (r : ℝ) ^ 2 / δ := by
    have h1 : (2 : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by nlinarith
    rw [lt_div_iff₀ hδ]; nlinarith
  set L : ℝ := Real.log (2 * (r : ℝ) ^ 2 / δ)
  have hL_gt : (1 / 2 : ℝ) < L := one_half_lt_log_two.trans (Real.log_lt_log two_pos harg)
  have hL_nn : 0 ≤ L := by linarith
  have hm₀_le : (ksBlockSize r μ₀ δ : ℝ) ≤ 12 * μ₀ * (r : ℝ) * L + 1 := by
    rw [ksBlockSize_def]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hpoly : 12 * L + 3 ≤ 36 * L ^ 2 := by
    have hsq : 0 ≤ 3 * (6 * L + 1) * (2 * L - 1) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hnat : ((ksAdaptiveMatrixComplete n r μ₀ δ ω).queryCount (fun p ↦ M p.1 p.2) : ℝ) ≤
      (n : ℝ) * (ksBlockSize r μ₀ δ : ℝ) + 2 * (n : ℝ) * (r : ℝ) := by
    exact_mod_cast queryCount_ksAdaptiveMatrixComplete_le_nat n r μ₀ δ ω M
  have h12r : (1 : ℝ) + 2 * (r : ℝ) ≤ 3 * μ₀ * (r : ℝ) := by nlinarith
  calc ((ksAdaptiveMatrixComplete n r μ₀ δ ω).queryCount (fun p ↦ M p.1 p.2) : ℝ)
      ≤ (n : ℝ) * (12 * μ₀ * (r : ℝ) * L + 1) + 2 * (n : ℝ) * (r : ℝ) := by
        nlinarith [hm₀_le, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    _ = (n : ℝ) * (12 * μ₀ * (r : ℝ) * L + (1 + 2 * (r : ℝ))) := by ring
    _ ≤ (n : ℝ) * (12 * μ₀ * (r : ℝ) * L + 3 * μ₀ * (r : ℝ)) := by
        nlinarith [h12r, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    _ = μ₀ * (n : ℝ) * (r : ℝ) * (12 * L + 3) := by ring
    _ ≤ μ₀ * (n : ℝ) * (r : ℝ) * (36 * L ^ 2) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = 36 * μ₀ * (n : ℝ) * (r : ℝ) * L ^ 2 := by ring

/-- When `n ≤ ksBlockSize r μ₀ δ + r` (outside the trivial guards),
`PaperLib.Matrix.ksAdaptiveMatrixComplete` recovers `M` deterministically on every `ω`. -/
theorem eval_ksAdaptiveMatrixComplete_of_le {n r : ℕ} {μ₀ δ : ℝ}
    (hr : r ≠ 0) (hn : n ≠ 0) (hδ : δ < 1) (hμ₀ : 1 ≤ μ₀)
    (hle : n ≤ ksBlockSize r μ₀ δ + r)
    (ω : Fin n → Fin (ksBlockSize r μ₀ δ) → Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    (ksAdaptiveMatrixComplete n r μ₀ δ ω).eval (fun p ↦ M p.1 p.2) = M := by
  rw [ksAdaptiveMatrixComplete_of_le hr hn hδ hμ₀ hle]
  simp only [AdaptiveQueryTree.eval_queryFin, AdaptiveQueryTree.eval_done]
  ext i j
  simp

private lemma ksBasisMatrix_append_mulVec {n : ℕ} (basis : List (Fin n → ℝ)) (v : Fin n → ℝ)
    (w : Fin (basis ++ [v]).length → ℝ) :
    ksBasisMatrix (basis ++ [v]) *ᵥ w =
      ksBasisMatrix basis *ᵥ (fun t : Fin basis.length ↦ w ⟨t.1, by simp⟩) +
        w ⟨basis.length, by simp⟩ • v := by
  ext i
  let e : Fin (basis.length + 1) ≃ Fin (basis ++ [v]).length := finCongr (by simp)
  rw [mulVec, dotProduct, ← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  have hsum :
      ∑ t : Fin basis.length,
          ksBasisMatrix (basis ++ [v]) i (e t.castSucc) * w (e t.castSucc) =
        (ksBasisMatrix basis *ᵥ (fun t : Fin basis.length ↦ w ⟨t.1, by simp⟩)) i := by
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have he1 : e t.castSucc = ⟨t.1, by simp⟩ := rfl
    rw [he1, ksBasisMatrix_apply, ksBasisMatrix_apply, List.getElem_append_left t.isLt]
  have he_last : e (Fin.last basis.length) = ⟨basis.length, by simp⟩ := rfl
  rw [hsum, he_last]
  simp [ksBasisMatrix_apply, mul_comm]

private lemma range_ksBasisMatrix_append_le {n : ℕ} (basis : List (Fin n → ℝ))
    (v : Fin n → ℝ) :
    LinearMap.range (ksBasisMatrix basis).mulVecLin ≤
      LinearMap.range (ksBasisMatrix (basis ++ [v])).mulVecLin := by
  rintro _ ⟨c, rfl⟩
  let e : Fin (basis ++ [v]).length ≃ Fin (basis.length + 1) := finCongr (by simp)
  let w : Fin (basis ++ [v]).length → ℝ := fun k ↦ Fin.snoc (α := fun _ ↦ ℝ) c 0 (e k)
  refine ⟨w, ?_⟩
  rw [mulVecLin_apply, ksBasisMatrix_append_mulVec]
  have hc : (fun t : Fin basis.length ↦ w ⟨t.1, by simp⟩) = c := by
    ext t
    have he1 : e ⟨t.1, by simp⟩ = t.castSucc := Fin.ext rfl
    simp [w, he1]
  have h0 : w ⟨basis.length, by simp⟩ = 0 := by
    have he2 : e ⟨basis.length, by simp⟩ = Fin.last basis.length := Fin.ext rfl
    simp [w, he2]
  rw [hc, h0, zero_smul, add_zero]
  rfl

private lemma mem_range_ksBasisMatrix_append_self {n : ℕ} (basis : List (Fin n → ℝ))
    (v : Fin n → ℝ) :
    v ∈ LinearMap.range (ksBasisMatrix (basis ++ [v])).mulVecLin := by
  let w : Fin (basis ++ [v]).length → ℝ := Pi.single ⟨basis.length, by simp⟩ 1
  refine ⟨w, ?_⟩
  rw [mulVecLin_apply, ksBasisMatrix_append_mulVec]
  have hc : (fun t : Fin basis.length ↦ w ⟨t.1, by simp⟩) = 0 := by
    ext t
    have hne : (⟨t.1, by simp⟩ : Fin (basis ++ [v]).length) ≠ ⟨basis.length, by simp⟩ :=
      Fin.ne_of_lt t.isLt
    simp [w, Pi.single_eq_of_ne hne]
  have h1 : w ⟨basis.length, by simp⟩ = 1 := by simp [w]
  rw [hc, mulVec_zero, zero_add, h1, one_smul]

private lemma ksAdaptiveStep_cols_mem_range {n r m₀ : ℕ} (j : Fin n) (a : Fin m₀ → Fin n)
    (s : List (Fin n → ℝ) × (Fin n → Fin n → ℝ)) (x : (Fin n × Fin n) → ℝ)
    (hlen : s.1.length ≤ r)
    (hcols : ∀ k : Fin n, s.2 k ∈ LinearMap.range (ksBasisMatrix s.1).mulVecLin) :
    ((ksAdaptiveStep n r m₀ j a s).eval x).1.length ≤ r ∧
      ∀ k : Fin n, ((ksAdaptiveStep n r m₀ j a s).eval x).2 k ∈
        LinearMap.range (ksBasisMatrix ((ksAdaptiveStep n r m₀ j a s).eval x).1).mulVecLin := by
  classical
  refine ⟨(ksAdaptiveStep_eval_length j a s x hlen).2.1, ?_⟩
  by_cases hmem :
      (fun t ↦ x (a t, j)) ∈ LinearMap.range (((ksBasisMatrix s.1).submatrix a id).mulVecLin)
  · by_cases hinj : Function.Injective (ksBasisMatrix s.1).mulVec
    · have hs :
          (ksAdaptiveStep n r m₀ j a s).eval x =
            (s.1, Function.update s.2 j
              (ksBasisMatrix s.1 *ᵥ (((ksBasisMatrix s.1).submatrix
                (Classical.choose (exists_isUnit_row_submatrix_of_mulVec_injective hinj)) id)⁻¹ *ᵥ
                  fun t ↦ x (Classical.choose
                    (exists_isUnit_row_submatrix_of_mulVec_injective hinj) t, j)))) := by
        simp only [ksAdaptiveStep_def, AdaptiveQueryTree.eval_queryFin, hmem, ↓reduceIte, hinj,
          ↓reduceDIte, AdaptiveQueryTree.eval_done]
      rw [hs]; dsimp only; intro k
      by_cases hk : k = j
      · subst hk; rw [Function.update_self]; exact ⟨_, rfl⟩
      · rw [Function.update_of_ne hk]; exact hcols k
    · have hs : (ksAdaptiveStep n r m₀ j a s).eval x = s := by
        simp only [ksAdaptiveStep_def, AdaptiveQueryTree.eval_queryFin, hmem, ↓reduceIte, hinj,
          ↓reduceDIte, AdaptiveQueryTree.eval_done]
      rw [hs]; exact hcols
  · by_cases hlt : s.1.length < r
    · have hs :
          (ksAdaptiveStep n r m₀ j a s).eval x =
            (s.1 ++ [fun i ↦ x (i, j)], Function.update s.2 j (fun i ↦ x (i, j))) := by
        simp only [ksAdaptiveStep_def, AdaptiveQueryTree.eval_queryFin, hmem, ↓reduceIte, hlt,
          AdaptiveQueryTree.eval_done]
      rw [hs]; dsimp only; intro k
      by_cases hk : k = j
      · subst hk; rw [Function.update_self]; exact mem_range_ksBasisMatrix_append_self s.1 _
      · rw [Function.update_of_ne hk]; exact range_ksBasisMatrix_append_le s.1 _ (hcols k)
    · have hs : (ksAdaptiveStep n r m₀ j a s).eval x = s := by
        simp only [ksAdaptiveStep_def, AdaptiveQueryTree.eval_queryFin, hmem, ↓reduceIte, hlt,
          AdaptiveQueryTree.eval_done]
      rw [hs]; exact hcols

private lemma seqFin_ksAdaptiveStep_cols_mem_range {n r m₀ : ℕ} :
    ∀ {N : ℕ} (init : List (Fin n → ℝ) × (Fin n → Fin n → ℝ))
      (f : Fin N → Fin n) (a : Fin N → Fin m₀ → Fin n) (x : (Fin n × Fin n) → ℝ),
      init.1.length ≤ r →
      (∀ k : Fin n, init.2 k ∈ LinearMap.range (ksBasisMatrix init.1).mulVecLin) →
      ((AdaptiveQueryTree.seqFin init fun j s ↦
          ksAdaptiveStep n r m₀ (f j) (a j) s).eval x).1.length ≤ r ∧
        ∀ k : Fin n,
          ((AdaptiveQueryTree.seqFin init fun j s ↦
              ksAdaptiveStep n r m₀ (f j) (a j) s).eval x).2 k ∈
            LinearMap.range (ksBasisMatrix
              ((AdaptiveQueryTree.seqFin init fun j s ↦
                ksAdaptiveStep n r m₀ (f j) (a j) s).eval x).1).mulVecLin
  | 0, init, _, _, _, hlen, hcols => by
    simp only [AdaptiveQueryTree.seqFin_zero, AdaptiveQueryTree.eval_done]
    exact ⟨hlen, hcols⟩
  | N + 1, init, f, a, x, hlen, hcols => by
    have hs1 := ksAdaptiveStep_cols_mem_range (f 0) (a 0) init x hlen hcols
    have hrec := seqFin_ksAdaptiveStep_cols_mem_range
      ((ksAdaptiveStep n r m₀ (f 0) (a 0) init).eval x)
      (fun j ↦ f j.succ) (fun j ↦ a j.succ) x hs1.1 hs1.2
    have hseq :
        (AdaptiveQueryTree.seqFin init fun j s ↦ ksAdaptiveStep n r m₀ (f j) (a j) s).eval x =
          (AdaptiveQueryTree.seqFin ((ksAdaptiveStep n r m₀ (f 0) (a 0) init).eval x)
            fun j s ↦ ksAdaptiveStep n r m₀ (f j.succ) (a j.succ) s).eval x := by
      rw [AdaptiveQueryTree.seqFin_succ, AdaptiveQueryTree.eval_bind]
    rw [hseq]
    exact hrec

/-- **Rank budget guarantee**: outside the small-dimension full-matrix branch (`n ≤ m₀ + r`),
the matrix returned by `PaperLib.Matrix.ksAdaptiveMatrixComplete` always has rank at most `r`. -/
theorem rank_eval_ksAdaptiveMatrixComplete_le {n r : ℕ} {μ₀ δ : ℝ}
    (hbranch : r = 0 ∨ n = 0 ∨ 1 ≤ δ ∨ μ₀ < 1 ∨ ksBlockSize r μ₀ δ + r < n)
    (ω : Fin n → Fin (ksBlockSize r μ₀ δ) → Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    ((ksAdaptiveMatrixComplete n r μ₀ δ ω).eval (fun p ↦ M p.1 p.2)).rank ≤ r := by
  by_cases hr : r = 0
  · subst hr; simp
  by_cases hn : n = 0
  · subst hn; simp
  by_cases hδ : 1 ≤ δ
  · simp [hδ]
  by_cases hμ₀ : μ₀ < 1
  · simp [hμ₀]
  have hlt : ksBlockSize r μ₀ δ + r < n := by
    rcases hbranch with h | h | h | h | h
    · exact False.elim (hr h)
    · exact False.elim (hn h)
    · exact False.elim (hδ h)
    · exact False.elim (hμ₀ h)
    · exact h
  have hδ_lt : δ < 1 := lt_of_not_ge hδ
  have hμ₀_le : 1 ≤ μ₀ := le_of_not_gt hμ₀
  rw [ksAdaptiveMatrixComplete_of_lt hr hn hδ_lt hμ₀_le hlt]
  simp only [AdaptiveQueryTree.eval_bind, AdaptiveQueryTree.eval_done]
  set s' := (AdaptiveQueryTree.seqFin (([], 0) : List (Fin n → ℝ) × (Fin n → Fin n → ℝ))
    fun j s ↦ ksAdaptiveStep n r (ksBlockSize r μ₀ δ) j (ω j) s).eval (fun p ↦ M p.1 p.2)
  have hinv : s'.1.length ≤ r ∧
      ∀ k : Fin n, s'.2 k ∈ LinearMap.range (ksBasisMatrix s'.1).mulVecLin :=
    seqFin_ksAdaptiveStep_cols_mem_range (n := n) (r := r) (m₀ := ksBlockSize r μ₀ δ)
      ([], 0) (fun j ↦ j) ω (fun p ↦ M p.1 p.2) (Nat.zero_le r) (fun _ ↦ Submodule.zero_mem _)
  have hrange :
      LinearMap.range (Matrix.of fun i j ↦ s'.2 j i).mulVecLin ≤
        LinearMap.range (ksBasisMatrix s'.1).mulVecLin := by
    rintro _ ⟨v, rfl⟩
    have hsum : (Matrix.of fun i j ↦ s'.2 j i) *ᵥ v = ∑ j : Fin n, v j • s'.2 j := by
      ext i; simp [mulVec, dotProduct, mul_comm]
    rw [mulVecLin_apply, hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hinv.2 j)
  have hfin : (Matrix.of fun i j ↦ s'.2 j i).rank ≤ (ksBasisMatrix s'.1).rank := by
    rw [Matrix.rank, Matrix.rank]
    exact Submodule.finrank_mono hrange
  exact hfin.trans ((ksBasisMatrix s'.1).rank_le_card_width.trans (by simpa using hinv.1))

end DeterministicBounds

/-! ### 3. Matrix Chernoff Column-Discovery Bound and Main Recovery Theorem -/

section RecoveryProof

open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal

private lemma dotProduct_vecMulVec_self {d : ℕ} (v x : Fin d → ℝ) :
    star x ⬝ᵥ (Matrix.vecMulVec v v) *ᵥ x = (v ⬝ᵥ x) ^ 2 := by
  simp only [star_trivial, dotProduct, mulVec, Matrix.vecMulVec_apply, Finset.mul_sum,
    Finset.sum_mul, sq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma posSemidef_vecMulVec_self {d : ℕ} (v : Fin d → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [vecMulVec_apply, mul_comm]) fun x ↦ by
    rw [dotProduct_vecMulVec_self]; exact sq_nonneg _

private lemma mul_vecMulVec_le_of_dotProduct_le {d : ℕ} (v : Fin d → ℝ) {c R : ℝ}
    (hc : 0 ≤ c) (hlev : c * ∑ k : Fin d, v k ^ 2 ≤ R) :
    c • Matrix.vecMulVec v v ≤ R • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [Matrix.le_iff]
  have hH : (R • (1 : Matrix (Fin d) (Fin d) ℝ) - c • Matrix.vecMulVec v v).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_one,
      star_trivial, star_trivial, conjTranspose_eq_transpose_of_trivial]
    congr 1; ext i j; simp [vecMulVec_apply]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  have h1 : star x ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x = ∑ k : Fin d, x k ^ 2 := by
    simp [dotProduct, one_mulVec, sq]
  have hcs : (v ⬝ᵥ x) ^ 2 ≤ (∑ k : Fin d, v k ^ 2) * ∑ k : Fin d, x k ^ 2 := by
    simpa [dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v x
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, h1,
    dotProduct_vecMulVec_self, sub_nonneg]
  calc c * (v ⬝ᵥ x) ^ 2 ≤ c * ((∑ k : Fin d, v k ^ 2) * ∑ k : Fin d, x k ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hc
    _ = (c * ∑ k : Fin d, v k ^ 2) * ∑ k : Fin d, x k ^ 2 := by ring
    _ ≤ R * ∑ k : Fin d, x k ^ 2 :=
        mul_le_mul_of_nonneg_right hlev (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma ksRowBlockMeasure_mem_range_prob_le {n r m₀ : ℕ} [NeZero n] (hm₀ : 0 < m₀)
    {μ₀ δ : ℝ} (hμ₀ : 1 ≤ μ₀) (hδ : 0 < δ)
    (hm₀_ceil : 12 * μ₀ * (r : ℝ) * Real.log (2 * (r : ℝ) ^ 2 / δ) ≤ (m₀ : ℝ))
    {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hU_coh : ∀ i : Fin n, ‖U.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 ≤
      μ₀ * (r : ℝ) / (n : ℝ))
    (basis : List (Fin n → ℝ)) (hB_inj : Function.Injective (ksBasisMatrix basis).mulVec)
    (hB_range : LinearMap.range (ksBasisMatrix basis).toEuclideanLin ≤ U)
    (hB_len : basis.length < r)
    {col_j : Fin n → ℝ} (hcol_U : WithLp.toLp 2 col_j ∈ U)
    (hcol_not : col_j ∉ LinearMap.range (ksBasisMatrix basis).mulVecLin) :
    (ksRowBlockMeasure n m₀).real
      {a : Fin m₀ → Fin n |
        (fun t ↦ col_j (a t)) ∈
          LinearMap.range (((ksBasisMatrix basis).submatrix a id).mulVecLin)} ≤
      δ / (r : ℝ) := by
  let B_mat := ksBasisMatrix basis
  let U_curr : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range B_mat.toEuclideanLin
  have hfin : Module.finrank ℝ U_curr = basis.length := by
    rw [finrank_range_toEuclideanLin_eq_rank,
      (Matrix.rank_eq_card_iff_mulVec_injective B_mat).mpr hB_inj, Fintype.card_fin]
  let b : OrthonormalBasis (Fin basis.length) ℝ U_curr :=
    (stdOrthonormalBasis ℝ U_curr).reindex (finCongr hfin)
  let col_E : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 col_j
  have hcol_not_curr : col_E ∉ U_curr := fun ⟨v, hv⟩ ↦ hcol_not
    ⟨v.ofLp, by simpa [col_E, toLpLin_apply] using congrArg WithLp.ofLp hv⟩
  let y : EuclideanSpace ℝ (Fin n) := col_E - U_curr.starProjection col_E
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have heq : col_E = U_curr.starProjection col_E := sub_eq_zero.mp hy0
    rw [heq] at hcol_not_curr; exact hcol_not_curr (U_curr.starProjection_apply_mem col_E)
  have hy_U : y ∈ U := U.sub_mem hcol_U (hB_range (U_curr.starProjection_apply_mem col_E))
  have hy_orth : ∀ u ∈ U_curr, ⟪u, y⟫_ℝ = 0 := fun u hu ↦
    (real_inner_comm _ _).trans (U_curr.starProjection_inner_eq_zero col_E u hu)
  let y_hat : EuclideanSpace ℝ (Fin n) := ‖y‖⁻¹ • y
  have hy_hat_norm : ‖y_hat‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]
  have hy_hat_U : y_hat ∈ U := U.smul_mem _ hy_U
  have hy_hat_orth : ∀ u ∈ U_curr, ⟪u, y_hat⟫_ℝ = 0 := fun u hu ↦ by
    rw [inner_smul_right, hy_orth u hu, mul_zero]
  let d : ℕ := basis.length + 1
  let Z_vec : Fin d → EuclideanSpace ℝ (Fin n) :=
    Fin.lastCases y_hat fun t ↦ (b t : EuclideanSpace ℝ (Fin n))
  let Z : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i k ↦ (Z_vec k).ofLp i
  have hZ_apply (i : Fin n) (k : Fin d) : Z i k = (Z_vec k).ofLp i := rfl
  have hZ_unit : Z.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext k₁ k₂
    have hinner : ⟪Z_vec k₁, Z_vec k₂⟫_ℝ = if k₁ = k₂ then 1 else 0 := by
      cases k₁ using Fin.lastCases with
      | last =>
        cases k₂ using Fin.lastCases with
        | last => simp [Z_vec, hy_hat_norm]
        | cast t₂ =>
          simp only [Z_vec, Fin.lastCases_last, Fin.lastCases_castSucc]
          rw [real_inner_comm, hy_hat_orth _ (b t₂).2]; simp [Fin.ne_of_gt t₂.castSucc_lt_last]
      | cast t₁ =>
        cases k₂ using Fin.lastCases with
        | last =>
          simp only [Z_vec, Fin.lastCases_castSucc, Fin.lastCases_last]
          rw [hy_hat_orth _ (b t₁).2]; simp [Fin.ne_of_lt t₁.castSucc_lt_last]
        | cast t₂ =>
          simp only [Z_vec, Fin.lastCases_castSucc]
          simpa [Submodule.coe_inner, Fin.castSucc_inj] using
            orthonormal_iff_ite.mp b.orthonormal t₁ t₂
    rw [Matrix.mul_apply, Matrix.one_apply, ← hinner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conjTranspose_apply, star_trivial, hZ_apply, hZ_apply, RCLike.inner_apply, conj_trivial,
      mul_comm]
  have hZ_range : LinearMap.range Z.toEuclideanLin ≤ U := by
    rintro _ ⟨x, rfl⟩
    have hsum : Z.toEuclideanLin x = ∑ k : Fin d, x.ofLp k • Z_vec k := by
      ext i
      simp only [toLpLin_apply, mulVec, dotProduct, hZ_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsum]
    refine U.sum_mem fun k _ ↦ U.smul_mem _ ?_
    cases k using Fin.lastCases with
    | last => simpa [Z_vec] using hy_hat_U
    | cast t => simpa [Z_vec] using hB_range (b t).2
  let μ := ksRowBlockMeasure n m₀
  let X : Fin m₀ → (Fin m₀ → Fin n) → Matrix (Fin d) (Fin d) ℝ :=
    fun t a ↦ ((n : ℝ) / (m₀ : ℝ)) • Matrix.vecMulVec (Z (a t)) (Z (a t))
  have hX_ind : iIndepFun X μ :=
    (iIndepFun_pi (X := fun _ : Fin m₀ ↦ (id : Fin n → Fin n)) (fun _ ↦ aemeasurable_id)).comp
      (fun _ i ↦ ((n : ℝ) / (m₀ : ℝ)) • Matrix.vecMulVec (Z i) (Z i))
      (fun _ ↦ measurable_of_finite _)
  have hX_meas (t : Fin m₀) : AEMeasurable (X t) μ := (measurable_of_finite (X t)).aemeasurable
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀
  have hhr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hB_len)
  have hnm_nn : (0 : ℝ) ≤ (n : ℝ) / (m₀ : ℝ) := div_nonneg hn_pos.le hm₀_pos.le
  have hX_nonneg : ∀ t ∈ (Finset.univ : Finset (Fin m₀)), ∀ a, 0 ≤ X t a := fun t _ a ↦
    Matrix.nonneg_iff_posSemidef.mpr ((posSemidef_vecMulVec_self (Z (a t))).smul hnm_nn)
  let R : ℝ := μ₀ * (r : ℝ) / (m₀ : ℝ)
  have hR_pos : 0 < R := by positivity
  have hX_le (t : Fin m₀) : ∀ᵐ a ∂μ, X t a ≤ R • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Filter.Eventually.of_forall fun a ↦ mul_vecMulVec_le_of_dotProduct_le _ hnm_nn ?_
    have hlev : ∑ k : Fin d, Z (a t) k ^ 2 = Z.leverageScore (a t) := by
      rw [leverageScore_def]; simp [Real.norm_eq_abs, sq_abs]
    rw [hlev, leverageScore_eq_norm_sq_starProjection hZ_unit]
    calc ((n : ℝ) / (m₀ : ℝ)) *
          ‖(LinearMap.range Z.toEuclideanLin).starProjection
              (EuclideanSpace.single (a t) (1 : ℝ))‖ ^ 2
        ≤ ((n : ℝ) / (m₀ : ℝ)) * (μ₀ * (r : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left
            ((PaperLib.Submodule.norm_sq_starProjection_mono hZ_range _).trans (hU_coh (a t)))
              hnm_nn
      _ = R := by dsimp only [R]; field_simp [hn_pos.ne', hm₀_pos.ne']
  have hmean : ∑ t : Fin m₀, ∫ a, X t a ∂μ = (1 : Matrix (Fin d) (Fin d) ℝ) := by
    let p_unif : PMF (Fin n) := PMF.ofFintype (fun _ : Fin n ↦ ((n : ENNReal)⁻¹)) (by
      simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)])
    let g : Fin n → Matrix (Fin d) (Fin d) ℝ :=
      fun i ↦ ((n : ℝ) / (m₀ : ℝ)) • Matrix.vecMulVec (Z i) (Z i)
    have hsingle (t : Fin m₀) :
        ∫ a, X t a ∂μ = ((m₀ : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      have hmp := measurePreserving_eval (fun _ : Fin m₀ ↦ p_unif.toMeasure) t
      have hint_eq : ∫ a, X t a ∂μ = ∫ i, g i ∂p_unif.toMeasure := by
        change ∫ a, g (a t) ∂(ksRowBlockMeasure n m₀) = ∫ i, g i ∂p_unif.toMeasure
        rw [ksRowBlockMeasure_def]
        exact (integral_map (measurable_pi_apply t).aemeasurable
          (measurable_of_finite g).aestronglyMeasurable).symm.trans (by rw [hmp.map_eq])
      rw [hint_eq, PMF.integral_eq_sum]
      have hterm (i : Fin n) :
          (p_unif i).toReal • g i = ((m₀ : ℝ)⁻¹ : ℝ) • Matrix.vecMulVec (Z i) (Z i) := by
        simp only [p_unif, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          g, smul_smul]
        congr 1; field_simp [hn_pos.ne', hm₀_pos.ne']
      simp_rw [hterm, ← Finset.smul_sum]; congr 1
      have hZZ : ∑ i : Fin n, Matrix.vecMulVec (Z i) (Z i) = Zᴴ * Z := by
        ext k₁ k₂; rw [Matrix.sum_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp [Matrix.vecMulVec_apply, conjTranspose_apply]
      rw [hZZ, isUnitaryCols_iff.mp hZ_unit]
    rw [Finset.sum_congr rfl fun t _ ↦ hsingle t, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hm₀_pos.ne',
      one_smul]
  have hchernoff := probReal_minEigenvalue_sum_le_exp_div_three hX_ind hX_meas hR_pos zero_le_one
    (s := Finset.univ) (μ_min := 1) (δ := 1 / 2) hX_nonneg (fun t _ ↦ hX_le t)
    (by rw [hmean, one_smul]) (by norm_num) (by norm_num)
  have hsub :
      {a : Fin m₀ → Fin n |
        (fun t ↦ col_j (a t)) ∈
          LinearMap.range (((ksBasisMatrix basis).submatrix a id).mulVecLin)} ⊆
        {a : Fin m₀ → Fin n |
          (isHermitian_sum_of_nonneg hX_nonneg a).minEigenvalue ≤ (1 - 1 / 2) * 1} := by
    intro a ⟨c, hc⟩
    let c_E : EuclideanSpace ℝ (Fin basis.length) := WithLp.toLp 2 c
    let u₀ : EuclideanSpace ℝ (Fin n) := U_curr.starProjection col_E - B_mat.toEuclideanLin c_E
    have hu₀ : u₀ ∈ U_curr := U_curr.sub_mem (U_curr.starProjection_apply_mem col_E) ⟨c_E, rfl⟩
    let x_vec : Fin d → ℝ := Fin.lastCases ‖y‖ fun t ↦ b.repr ⟨u₀, hu₀⟩ t
    let x_E : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x_vec
    have hx_apply (k : Fin d) : x_E.ofLp k = x_vec k := rfl
    have hx_ne : x_E ≠ 0 := fun hx0 ↦ hy_ne (norm_eq_zero.mp (by
      have hlast : x_E.ofLp (Fin.last basis.length) = 0 := by rw [hx0]; rfl
      simpa [hx_apply, x_vec] using hlast))
    have hZ_mul : Z *ᵥ x_vec = col_j - B_mat *ᵥ c := by
      have hu₀_eq : ∑ t : Fin basis.length, b.repr ⟨u₀, hu₀⟩ t • (b t : EuclideanSpace ℝ (Fin n)) =
          u₀ := by
        simpa [Submodule.coe_sum, SetLike.val_smul] using
          congrArg (Subtype.val : U_curr → EuclideanSpace ℝ (Fin n)) (b.sum_repr ⟨u₀, hu₀⟩)
      have hZE : Z.toEuclideanLin x_E = col_E - B_mat.toEuclideanLin c_E := by
        have hsum : Z.toEuclideanLin x_E = ∑ k : Fin d, x_vec k • Z_vec k := by
          ext i
          simp only [toLpLin_apply, mulVec, dotProduct, hZ_apply, WithLp.ofLp_sum,
            WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [hx_apply, mul_comm]
        rw [hsum, Fin.sum_univ_castSucc,
          show ∑ t : Fin basis.length, x_vec t.castSucc • Z_vec t.castSucc = u₀ by
            simpa [x_vec, Z_vec] using hu₀_eq,
          show x_vec (Fin.last basis.length) • Z_vec (Fin.last basis.length) = y by
            simp only [x_vec, Z_vec, Fin.lastCases_last, y_hat, smul_smul]
            rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy_ne), one_smul]]
        simp only [u₀, y]; abel
      simpa [toLpLin_apply, col_E, c_E] using congrArg WithLp.ofLp hZE
    have hZ_row_zero (t : Fin m₀) : Z (a t) ⬝ᵥ x_vec = 0 := by
      have ht := congrFun hZ_mul (a t)
      have hct := congrFun hc t
      simp only [mulVecLin_apply, submatrix_apply, id_eq, mulVec, dotProduct,
        Pi.sub_apply] at ht hct
      change ∑ k : Fin d, Z (a t) k * x_vec k = col_j (a t) - ∑ k, B_mat (a t) k * c k at ht
      rw [hct, sub_self] at ht; exact ht
    have hX_apply (t : Fin m₀) (k j' : Fin d) :
        X t a k j' = ((n : ℝ) / (m₀ : ℝ)) * (Z (a t) k * Z (a t) j') := rfl
    have hquad_zero : RCLike.re ⟪x_E, (∑ t : Fin m₀, X t a).toEuclideanLin x_E⟫_ℝ = 0 := by
      rw [RCLike.re_to_real, PiLp.inner_apply, Finset.sum_eq_zero]
      intro k _
      have hmul_k : ((∑ t : Fin m₀, X t a).toEuclideanLin x_E).ofLp k = 0 := by
        simp only [toLpLin_apply, mulVec, dotProduct, Matrix.sum_apply, hX_apply, hx_apply]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hfactor :
            ∑ j' : Fin d, ((n : ℝ) / (m₀ : ℝ)) * (Z (a t) k * Z (a t) j') * x_vec j' =
              ((n : ℝ) / (m₀ : ℝ)) * Z (a t) k * (Z (a t) ⬝ᵥ x_vec) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j' _ ↦ by ring
        rw [hfactor, hZ_row_zero t, mul_zero]
      rw [RCLike.inner_apply, hmul_k, conj_trivial, zero_mul]
    have hmin := (isHermitian_sum_of_nonneg hX_nonneg a).minEigenvalue_mul_norm_sq_le_re_inner x_E
    rw [hquad_zero] at hmin
    exact (nonpos_of_mul_nonpos_left hmin (sq_pos_of_pos (norm_pos_iff.mpr hx_ne))).trans
      (by norm_num)
  have hexp_arg : -(1 / 2 : ℝ) ^ 2 * 1 / (3 * R) = -(m₀ : ℝ) / (12 * μ₀ * (r : ℝ)) := by
    dsimp only [R]; field_simp [hm₀_pos.ne', hhr_pos.ne']; ring
  have hlog_le : Real.log (2 * (r : ℝ) ^ 2 / δ) ≤ (m₀ : ℝ) / (12 * μ₀ * (r : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; linarith [hm₀_ceil]
  have hexp_le : Real.exp (-(m₀ : ℝ) / (12 * μ₀ * (r : ℝ))) ≤ δ / (2 * (r : ℝ) ^ 2) := by
    rw [show -(m₀ : ℝ) / (12 * μ₀ * (r : ℝ)) = -((m₀ : ℝ) / (12 * μ₀ * (r : ℝ))) by ring]
    exact (Real.exp_le_exp.mpr (neg_le_neg hlog_le)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
  have hd_le : (Fintype.card (Fin d) : ℝ) ≤ (r : ℝ) := by
    rw [Fintype.card_fin]; exact_mod_cast hB_len
  refine (measureReal_mono hsub).trans (hchernoff.trans ?_)
  rw [hexp_arg]
  calc (Fintype.card (Fin d) : ℝ) * Real.exp (-(m₀ : ℝ) / (12 * μ₀ * (r : ℝ)))
      ≤ (r : ℝ) * (δ / (2 * (r : ℝ) ^ 2)) :=
        mul_le_mul hd_le hexp_le (Real.exp_pos _).le hhr_pos.le
    _ = δ / (2 * (r : ℝ)) := by field_simp [hhr_pos.ne']
    _ ≤ δ / (r : ℝ) := div_le_div_of_nonneg_left hδ.le hhr_pos (by linarith)

private lemma mulVec_injective_append_of_notMem {n : ℕ} (basis : List (Fin n → ℝ))
    (hB : Function.Injective (ksBasisMatrix basis).mulVec) {col_j : Fin n → ℝ}
    (hnot : col_j ∉ LinearMap.range (ksBasisMatrix basis).mulVecLin) :
    Function.Injective (ksBasisMatrix (basis ++ [col_j])).mulVec := by
  intro u v huv
  set w := u - v
  have hdiff : ksBasisMatrix (basis ++ [col_j]) *ᵥ w = 0 := by
    rw [mulVec_sub, huv, sub_self]
  rw [ksBasisMatrix_append_mulVec] at hdiff
  have hw_last : w ⟨basis.length, by simp⟩ = 0 := by
    by_contra hne
    apply hnot
    refine ⟨(-w ⟨basis.length, by simp⟩)⁻¹ •
      (fun t : Fin basis.length ↦ w ⟨t.1, by simp⟩), ?_⟩
    rw [mulVecLin_apply, mulVec_smul]
    ext i
    have hi := congrFun hdiff i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    field_simp [hne]; linarith
  have hw_head : (fun t : Fin basis.length ↦ w ⟨t.1, by simp⟩) = 0 := by
    apply hB; rw [mulVec_zero]; simpa [hw_last] using hdiff
  have hw0 : w = 0 := by
    ext k
    by_cases hk : k.1 < basis.length
    · exact congrFun hw_head ⟨k.1, hk⟩
    · have hk_val : k.1 = basis.length := by
        have hk_le := k.isLt
        simp only [List.length_append, List.length_singleton] at hk_le
        omega
      have hk_eq : k = ⟨basis.length, by simp⟩ := Fin.ext hk_val
      rw [hk_eq, hw_last]; rfl
  exact sub_eq_zero.mp hw0

private lemma col_eq_mulVec_of_mem_range {n : ℕ} (basis : List (Fin n → ℝ))
    {col_j : Fin n → ℝ} (hcol_mem : col_j ∈ LinearMap.range (ksBasisMatrix basis).mulVecLin)
    (τ : Fin basis.length → Fin n) (hτ : IsUnit ((ksBasisMatrix basis).submatrix τ id)) :
    ksBasisMatrix basis *ᵥ (((ksBasisMatrix basis).submatrix τ id)⁻¹ *ᵥ (fun t ↦ col_j (τ t))) =
      col_j := by
  rcases hcol_mem with ⟨c, rfl⟩
  have hdet : IsUnit ((ksBasisMatrix basis).submatrix τ id).det :=
    (isUnit_iff_isUnit_det _).mp hτ
  have hτ_vec : (fun t ↦ ((ksBasisMatrix basis).mulVecLin c) (τ t)) =
      (ksBasisMatrix basis).submatrix τ id *ᵥ c := by
    ext t; simp [mulVec, dotProduct]
  rw [hτ_vec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hdet,
    Matrix.mul_one]
  rfl

private lemma ksAdaptiveStep_eval_of_mem_range {n r m₀ : ℕ} (j : Fin n) (a : Fin m₀ → Fin n)
    (s : List (Fin n → ℝ) × (Fin n → Fin n → ℝ)) (M : Matrix (Fin n) (Fin n) ℝ)
    (hB_inj : Function.Injective (ksBasisMatrix s.1).mulVec)
    (hcol_mem : M.col j ∈ LinearMap.range (ksBasisMatrix s.1).mulVecLin) :
    (ksAdaptiveStep n r m₀ j a s).eval (fun p ↦ M p.1 p.2) =
      (s.1, Function.update s.2 j (M.col j)) := by
  classical
  rcases hcol_mem with ⟨c, hc⟩
  have hobs : (fun t ↦ M (a t) j) ∈
      LinearMap.range (((ksBasisMatrix s.1).submatrix a id).mulVecLin) := by
    refine ⟨c, ?_⟩
    ext t; simpa [mulVecLin_apply, mulVec, dotProduct, col_apply] using congrFun hc (a t)
  simp only [ksAdaptiveStep_def, AdaptiveQueryTree.eval_queryFin, hobs, ↓reduceIte, hB_inj,
    ↓reduceDIte, AdaptiveQueryTree.eval_done]
  let τ : Fin s.1.length → Fin n :=
    Classical.choose (exists_isUnit_row_submatrix_of_mulVec_injective hB_inj)
  have hτ : IsUnit ((ksBasisMatrix s.1).submatrix τ id) :=
    Classical.choose_spec (exists_isUnit_row_submatrix_of_mulVec_injective hB_inj)
  exact congrArg (s.1, ·) (congrArg (Function.update s.2 j)
    (col_eq_mulVec_of_mem_range s.1 ⟨c, hc⟩ τ hτ))

private lemma ksAdaptiveStep_eval_of_not_mem_obs {n r m₀ : ℕ} (j : Fin n) (a : Fin m₀ → Fin n)
    (s : List (Fin n → ℝ) × (Fin n → Fin n → ℝ)) (M : Matrix (Fin n) (Fin n) ℝ)
    (hlt : s.1.length < r)
    (hnot : (fun t ↦ M (a t) j) ∉
      LinearMap.range (((ksBasisMatrix s.1).submatrix a id).mulVecLin)) :
    (ksAdaptiveStep n r m₀ j a s).eval (fun p ↦ M p.1 p.2) =
      (s.1 ++ [M.col j], Function.update s.2 j (M.col j)) := by
  classical
  simp only [ksAdaptiveStep_def, AdaptiveQueryTree.eval_queryFin]
  by_cases hmem : (fun t ↦ M (a t) j) ∈
      LinearMap.range (((ksBasisMatrix s.1).submatrix a id).mulVecLin)
  · exact False.elim (hnot hmem)
  · simp only [hmem, ↓reduceIte, hlt, AdaptiveQueryTree.eval_queryFin, AdaptiveQueryTree.eval_done]
    rfl

private noncomputable def ksTrackStep {n r m₀ : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (validB : List (Fin n → ℝ) × (Fin n → Fin n → ℝ) → Finset (Fin n) → Bool)
    (j : Fin n) (st : (List (Fin n → ℝ) × (Fin n → Fin n → ℝ)) × Finset (Fin n) × Bool)
    (a : Fin m₀ → Fin n) :
    (List (Fin n → ℝ) × (Fin n → Fin n → ℝ)) × Finset (Fin n) × Bool :=
  ((ksAdaptiveStep n r m₀ j a st.1).eval (fun p ↦ M p.1 p.2),
    insert j st.2.1, st.2.2 && validB st.1 st.2.1)

private lemma seqRun_ksTrackStep_eq_foldl {n r m₀ : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (validB : List (Fin n → ℝ) × (Fin n → Fin n → ℝ) → Finset (Fin n) → Bool)
    (ω : Fin n → Fin m₀ → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n) (init : List (Fin n → ℝ) × (Fin n → Fin n → ℝ))
      (doneInit : Finset (Fin n)) (flagInit : Bool),
      let res := seqRun (init, doneInit, flagInit) (ksTrackStep (r := r) M validB) k ω
      res.1 =
        Fin.foldl k
          (fun s j ↦ (ksAdaptiveStep n r m₀ ⟨j.1, j.2.trans_le hk⟩
            (ω ⟨j.1, j.2.trans_le hk⟩) s).eval (fun p ↦ M p.1 p.2)) init ∧
        res.2.1 = doneInit ∪ (Finset.univ.filter fun j : Fin n ↦ j.1 < k)
  | 0, _, _, _, _ => by simp [seqRun_zero, Fin.foldl_zero]
  | k + 1, hk, init, doneInit, flagInit => by
    have hk_lt : k < n := hk
    have hih := seqRun_ksTrackStep_eq_foldl (r := r) M validB ω k hk_lt.le init doneInit flagInit
    rw [seqRun_succ_of_lt _ _ hk_lt]
    refine ⟨?_, ?_⟩
    · rw [Fin.foldl_succ_last]; exact congrArg
        (fun s ↦ (ksAdaptiveStep n r m₀ ⟨k, hk_lt⟩ (ω ⟨k, hk_lt⟩) s).eval (fun p ↦ M p.1 p.2))
        hih.1
    · dsimp only [ksTrackStep]; rw [hih.2]; ext i
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | hi | hi)
        · exact Or.inr (Nat.lt_succ_self _)
        · exact Or.inl hi
        · exact Or.inr (Nat.lt_succ_of_lt hi)
      · rintro (hi | hi)
        · exact Or.inr (Or.inl hi)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inl (Fin.ext h)

private lemma range_ksBasisMatrix_append_le_U {n : ℕ}
    {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (basis : List (Fin n → ℝ))
    (hB_range : LinearMap.range (ksBasisMatrix basis).toEuclideanLin ≤ U)
    {v : Fin n → ℝ} (hv : WithLp.toLp 2 v ∈ U) :
    LinearMap.range (ksBasisMatrix (basis ++ [v])).toEuclideanLin ≤ U := by
  rintro _ ⟨w, rfl⟩
  have hmul : (ksBasisMatrix (basis ++ [v])).toEuclideanLin w =
      (ksBasisMatrix basis).toEuclideanLin
        (WithLp.toLp 2 fun t : Fin basis.length ↦ w.ofLp ⟨t.1, by simp⟩) +
        w.ofLp ⟨basis.length, by simp⟩ • WithLp.toLp 2 v := by
    apply WithLp.ofLp_injective 2
    simpa [toLpLin_apply] using ksBasisMatrix_append_mulVec basis v w.ofLp
  rw [hmul]
  exact U.add_mem (hB_range ⟨_, rfl⟩) (U.smul_mem _ hv)

private lemma update_col_eq_of_done {n : ℕ} {cols : Fin n → Fin n → ℝ} {j : Fin n}
    {M : Matrix (Fin n) (Fin n) ℝ} {done : Finset (Fin n)}
    (hdone : ∀ i ∈ done, cols i = M.col i) :
    ∀ i ∈ insert j done, Function.update cols j (M.col j) i = M.col i := by
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi'
  · simp
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hdone i hi']

/-- **Krishnamurthy–Singh adaptive matrix completion theorem**: given `1 ≤ μ₀`, `0 < δ`, a matrix
`M : Matrix (Fin n) (Fin n) ℝ` whose column space lies in `U` of dimension at most `r`, and
coordinate-projection bound `‖U.starProjection e_i‖² ≤ μ₀ * r / n` for every `i`, the adaptive
algorithm uses at most `36 * μ₀ * n * r * (Real.log (2 * r² / δ))²` queries on every sample table
`ω` and recovers `M` exactly with probability at least `1 - δ` under `PaperLib.Matrix.ksMeasure`. -/
theorem ksAdaptiveMatrixComplete_spec (n r : ℕ) (μ₀ δ : ℝ) (hμ₀ : 1 ≤ μ₀) (hδ : 0 < δ)
    (M : Matrix (Fin n) (Fin n) ℝ) (U : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hMU : LinearMap.range M.toEuclideanLin ≤ U) (hUr : Module.finrank ℝ U ≤ r)
    (hU_coh : ∀ i : Fin n,
      ‖U.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 ≤ μ₀ * (r : ℝ) / (n : ℝ)) :
    (∀ ω, ((ksAdaptiveMatrixComplete n r μ₀ δ ω).queryCount (fun p ↦ M p.1 p.2) : ℝ) ≤
      36 * μ₀ * (n : ℝ) * (r : ℝ) * (Real.log (2 * (r : ℝ) ^ 2 / δ)) ^ 2) ∧
    1 - δ ≤ (ksMeasure n (ksBlockSize r μ₀ δ)).real
      {ω | (ksAdaptiveMatrixComplete n r μ₀ δ ω).eval (fun p ↦ M p.1 p.2) = M} := by
  classical
  refine ⟨fun ω ↦ queryCount_ksAdaptiveMatrixComplete_le hμ₀ hδ ω M, ?_⟩
  by_cases hr : r = 0
  · subst hr
    have hUbot : U = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hUr)
    have hM0 : M = 0 := by
      ext i j
      have hj : WithLp.toLp 2 (M.col j) ∈ U := hMU ⟨EuclideanSpace.single j 1, by
        ext k; simp [toLpLin_apply, col_apply]⟩
      rw [hUbot, Submodule.mem_bot] at hj
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hj
    have hev : ∀ ω, (ksAdaptiveMatrixComplete n 0 μ₀ δ ω).eval (fun p ↦ M p.1 p.2) = M :=
      fun ω ↦ by rw [ksAdaptiveMatrixComplete_zero_rank, AdaptiveQueryTree.eval_done, hM0]
    simp only [hev, Set.ofPred_true, probReal_univ]; linarith
  by_cases hn : n = 0
  · subst hn
    have hM0 : M = 0 := Subsingleton.elim _ _
    have hev : ∀ ω, (ksAdaptiveMatrixComplete 0 r μ₀ δ ω).eval (fun p ↦ M p.1 p.2) = M :=
      fun ω ↦ by rw [ksAdaptiveMatrixComplete_zero_dim, AdaptiveQueryTree.eval_done, hM0]
    simp only [hev, Set.ofPred_true, probReal_univ]; linarith
  by_cases hδ1 : 1 ≤ δ
  · have hnn : (0 : ℝ) ≤ (ksMeasure n (ksBlockSize r μ₀ δ)).real
        {ω | (ksAdaptiveMatrixComplete n r μ₀ δ ω).eval (fun p ↦ M p.1 p.2) = M} :=
      measureReal_nonneg
    linarith
  have hδ_lt : δ < 1 := lt_of_not_ge hδ1
  let m₀ := ksBlockSize r μ₀ δ
  by_cases hle : n ≤ m₀ + r
  · have hev : ∀ ω, (ksAdaptiveMatrixComplete n r μ₀ δ ω).eval (fun p ↦ M p.1 p.2) = M :=
      fun ω ↦ eval_ksAdaptiveMatrixComplete_of_le hr hn hδ_lt hμ₀ hle ω M
    simp only [hev, Set.ofPred_true, probReal_univ]; linarith
  have hlt : m₀ + r < n := lt_of_not_ge hle
  have hne : NeZero n := ⟨hn⟩
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
  have hm₀_ceil : 12 * μ₀ * (r : ℝ) * Real.log (2 * (r : ℝ) ^ 2 / δ) ≤ (m₀ : ℝ) := by
    rw [show m₀ = ksBlockSize r μ₀ δ from rfl, ksBlockSize_def]; exact Nat.le_ceil _
  have hm₀_pos : 0 < m₀ := by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr_pos
    have harg : (2 : ℝ) < 2 * (r : ℝ) ^ 2 / δ := by
      have h1 : (2 : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by nlinarith
      rw [lt_div_iff₀ hδ]; nlinarith
    have hprod_pos : 0 < 12 * μ₀ * (r : ℝ) * Real.log (2 * (r : ℝ) ^ 2 / δ) :=
      mul_pos (by positivity) (Real.log_pos (by linarith))
    exact_mod_cast hprod_pos.trans_le hm₀_ceil
  let valid : List (Fin n → ℝ) × (Fin n → Fin n → ℝ) → Finset (Fin n) → Prop :=
    fun s done ↦
      Function.Injective (ksBasisMatrix s.1).mulVec ∧
      LinearMap.range (ksBasisMatrix s.1).toEuclideanLin ≤ U ∧
      s.1.length ≤ r ∧ ∀ i ∈ done, s.2 i = M.col i
  let validB : List (Fin n → ℝ) × (Fin n → Fin n → ℝ) → Finset (Fin n) → Bool :=
    fun s done ↦ decide (valid s done)
  let STrack := (List (Fin n → ℝ) × (Fin n → Fin n → ℝ)) × Finset (Fin n) × Bool
  let initT : STrack := (([], 0), ∅, true)
  let stepT : Fin n → STrack → (Fin m₀ → Fin n) → STrack := ksTrackStep (r := r) M validB
  let okT : STrack → Bool := fun st ↦ st.2.2 && validB st.1 st.2.1
  let rankT : STrack → ℕ := fun st ↦ st.1.1.length
  have hok_iff (st : STrack) : okT st = true ↔ st.2.2 = true ∧ valid st.1 st.2.1 := by
    simp [okT, validB]
  have hcol_U (j : Fin n) : WithLp.toLp 2 (M.col j) ∈ U := hMU ⟨EuclideanSpace.single j 1, by
    ext k; simp [toLpLin_apply, col_apply]⟩
  have hinit_ok : okT initT = true := by
    rw [hok_iff]
    refine ⟨rfl, fun u v _ ↦ by ext t; exact t.elim0, ?_, Nat.zero_le r,
      fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
    rintro _ ⟨v, rfl⟩
    have hv0 : (ksBasisMatrix ([] : List (Fin n → ℝ))).toEuclideanLin v = 0 := by
      ext i; simp [toLpLin_apply]
    rw [hv0]; exact U.zero_mem
  have hfail_abs : ∀ (j : Fin n) (st : STrack) (a : Fin m₀ → Fin n),
      okT st = false → okT (stepT j st a) = false := fun j st a hst ↦ by
    dsimp only [okT, stepT, ksTrackStep] at hst ⊢; rw [hst, Bool.false_and]
  have hpassive : ∀ (j : Fin n) (st : STrack), okT st = true →
      M.col j ∈ LinearMap.range (ksBasisMatrix st.1.1).mulVecLin →
      ∀ a : Fin m₀ → Fin n, okT (stepT j st a) = true ∧ rankT st ≤ rankT (stepT j st a) := by
    intro j st hst hj_mem a
    obtain ⟨_, hB_inj, hB_range, hB_len, hdone⟩ := (hok_iff st).mp hst
    have hstep_eq := ksAdaptiveStep_eval_of_mem_range (r := r) j a st.1 M hB_inj hj_mem
    have hst1 : (stepT j st a).1 = (st.1.1, Function.update st.1.2 j (M.col j)) := hstep_eq
    have hst21 : (stepT j st a).2.1 = insert j st.2.1 := rfl
    have hst22 : (stepT j st a).2.2 = okT st := rfl
    refine ⟨(hok_iff _).mpr ?_, ?_⟩
    · rw [hst1, hst21, hst22]
      exact ⟨hst, hB_inj, hB_range, hB_len, update_col_eq_of_done hdone⟩
    · simp [rankT, hst1]
  have hfull : ∀ (j : Fin n) (st : STrack), okT st = true → r ≤ rankT st →
      ∀ a : Fin m₀ → Fin n, okT (stepT j st a) = true ∧ rankT st ≤ rankT (stepT j st a) := by
    intro j st hst hrle a
    obtain ⟨_, hB_inj, hB_range, hB_len, _⟩ := (hok_iff st).mp hst
    have hfin_eq :
        Module.finrank ℝ (LinearMap.range (ksBasisMatrix st.1.1).toEuclideanLin) = r := by
      rw [finrank_range_toEuclideanLin_eq_rank,
        (Matrix.rank_eq_card_iff_mulVec_injective (ksBasisMatrix st.1.1)).mpr hB_inj,
        Fintype.card_fin, le_antisymm hB_len hrle]
    have hrange_eq := Submodule.eq_of_le_of_finrank_le hB_range (hUr.trans_eq hfin_eq.symm)
    have hj_mem : M.col j ∈ LinearMap.range (ksBasisMatrix st.1.1).mulVecLin := by
      obtain ⟨v, hv⟩ : WithLp.toLp 2 (M.col j) ∈
          LinearMap.range (ksBasisMatrix st.1.1).toEuclideanLin := hrange_eq.symm ▸ hcol_U j
      exact ⟨v.ofLp, by simpa [toLpLin_apply] using congrArg WithLp.ofLp hv⟩
    exact hpassive j st hst hj_mem a
  have hstep_budget : ∀ (j : Fin n) (st : STrack), okT st = true → rankT st < r →
      (∀ a : Fin m₀ → Fin n, okT (stepT j st a) = true ∧ rankT st ≤ rankT (stepT j st a)) ∨
        ((ksRowBlockMeasure n m₀).real {a | okT (stepT j st a) = false} ≤ δ / (r : ℝ) ∧
          ∀ a : Fin m₀ → Fin n, okT (stepT j st a) = true →
            rankT st + 1 ≤ rankT (stepT j st a)) := by
    intro j st hst hlt_r
    obtain ⟨_, hB_inj, hB_range, _, hdone⟩ := (hok_iff st).mp hst
    by_cases hj_mem : M.col j ∈ LinearMap.range (ksBasisMatrix st.1.1).mulVecLin
    · exact Or.inl (hpassive j st hst hj_mem)
    · right
      have hfail_sub : {a : Fin m₀ → Fin n | okT (stepT j st a) = false} ⊆
          {a : Fin m₀ → Fin n | (fun t ↦ M.col j (a t)) ∈
            LinearMap.range (((ksBasisMatrix st.1.1).submatrix a id).mulVecLin)} := by
        intro a ha; by_contra hnot
        have hstep_eq := ksAdaptiveStep_eval_of_not_mem_obs j a st.1 M hlt_r hnot
        have hlen' : (st.1.1 ++ [M.col j]).length ≤ r := by simpa using Nat.succ_le_of_lt hlt_r
        have hst1 : (stepT j st a).1 =
            (st.1.1 ++ [M.col j], Function.update st.1.2 j (M.col j)) := hstep_eq
        have hst21 : (stepT j st a).2.1 = insert j st.2.1 := rfl
        have hst22 : (stepT j st a).2.2 = okT st := rfl
        have hok' : okT (stepT j st a) = true := by
          rw [hok_iff, hst1, hst21, hst22]
          exact ⟨hst, mulVec_injective_append_of_notMem st.1.1 hB_inj hj_mem,
            range_ksBasisMatrix_append_le_U st.1.1 hB_range (hcol_U j), hlen',
            update_col_eq_of_done hdone⟩
        change okT (stepT j st a) = false at ha; rw [hok'] at ha; cases ha
      have hprob := ksRowBlockMeasure_mem_range_prob_le hm₀_pos hμ₀ hδ hm₀_ceil hU_coh
        st.1.1 hB_inj hB_range hlt_r (hcol_U j) hj_mem
      refine ⟨(measureReal_mono hfail_sub).trans hprob, fun a ha ↦ ?_⟩
      by_cases hobs : (fun t ↦ M.col j (a t)) ∈
          LinearMap.range (((ksBasisMatrix st.1.1).submatrix a id).mulVecLin)
      · exfalso
        obtain ⟨v, hv⟩ : ∃ v : Fin st.1.1.length → ℝ,
            (ksAdaptiveStep n r m₀ j a st.1).eval (fun p ↦ M p.1 p.2) =
              (st.1.1, Function.update st.1.2 j (ksBasisMatrix st.1.1 *ᵥ v)) := by
          simp only [ksAdaptiveStep_def, AdaptiveQueryTree.eval_queryFin,
            show (fun t ↦ M (a t) j) ∈ _ from hobs, ↓reduceIte, hB_inj, ↓reduceDIte,
            AdaptiveQueryTree.eval_done]
          exact ⟨_, rfl⟩
        have hvalid' := ((hok_iff _).mp ha).2
        have hcol_eq := hvalid'.2.2.2 j (Finset.mem_insert_self j st.2.1)
        dsimp only [stepT, ksTrackStep] at hcol_eq
        rw [hv] at hcol_eq; dsimp only at hcol_eq; rw [Function.update_self] at hcol_eq
        exact hj_mem ⟨v, hcol_eq⟩
      · have hstep_eq := ksAdaptiveStep_eval_of_not_mem_obs j a st.1 M hlt_r hobs
        simp [rankT, stepT, ksTrackStep, hstep_eq]
  have hfail_bound :=
    measureReal_seqRun_fail_le_of_rankBudget (fun _ : Fin n ↦ ksRowBlockMeasure n m₀)
      initT stepT okT rankT r (δ / (r : ℝ)) (div_nonneg hδ.le (Nat.cast_nonneg r))
      hinit_ok rfl hfail_abs hfull hstep_budget
  have hfail_le_delta :
      (ksMeasure n m₀).real {ω | okT (seqRun initT stepT n ω) = false} ≤ δ := by
    rw [ksMeasure_eq_pi]; exact hfail_bound.trans_eq (mul_div_cancel₀ δ (Nat.cast_ne_zero.mpr hr))
  have hsub_good :
      {ω | okT (seqRun initT stepT n ω) = true} ⊆
        {ω | (ksAdaptiveMatrixComplete n r μ₀ δ ω).eval (fun p ↦ M p.1 p.2) = M} := by
    intro ω hω
    change (ksAdaptiveMatrixComplete n r μ₀ δ ω).eval (fun p ↦ M p.1 p.2) = M
    have hproj := seqRun_ksTrackStep_eq_foldl (r := r) (m₀ := m₀) M validB ω n le_rfl ([], 0) ∅ true
    have hvalid_end := ((hok_iff _).mp hω).2
    have hdone_univ : (seqRun initT stepT n ω).2.1 = Finset.univ := by
      rw [hproj.2, Finset.empty_union]; ext j; simp
    have hcols_eq : ∀ j : Fin n, (seqRun initT stepT n ω).1.2 j = M.col j := fun j ↦
      hvalid_end.2.2.2 j (hdone_univ ▸ Finset.mem_univ j)
    rw [ksAdaptiveMatrixComplete_of_lt hr hn hδ_lt hμ₀ hlt]
    simp only [AdaptiveQueryTree.eval_bind, AdaptiveQueryTree.eval_done,
      AdaptiveQueryTree.eval_seqFin]
    rw [show Fin.foldl n (fun s j ↦ (ksAdaptiveStep n r m₀ j (ω j) s).eval (fun p ↦ M p.1 p.2))
      ([], 0) = (seqRun initT stepT n ω).1 from hproj.1.symm]
    ext i j; simp [hcols_eq j]
  have hcompl_eq :
      {ω | okT (seqRun initT stepT n ω) = false}ᶜ =
        {ω | okT (seqRun initT stepT n ω) = true} := by
    ext ω; cases h : okT (seqRun initT stepT n ω) <;> simp [h]
  have hgood_ge : 1 - δ ≤ (ksMeasure n m₀).real {ω | okT (seqRun initT stepT n ω) = true} := by
    rw [← hcompl_eq, measureReal_compl MeasurableSet.of_discrete, probReal_univ]; linarith
  exact hgood_ge.trans (measureReal_mono hsub_good)

/-- **Subspace-coherence form of Krishnamurthy–Singh adaptive matrix completion**: given
`1 ≤ μ₀`, `0 < δ`, `LinearMap.range M.toEuclideanLin ≤ U`, `Module.finrank ℝ U ≤ r`, and
`PaperLib.Submodule.coherence U ≤ μ₀`, the algorithm uses at most
`36 * μ₀ * n * r * (Real.log (2 * r² / δ))²` queries and recovers `M` with probability at least
`1 - δ`. -/
theorem ksAdaptiveMatrixComplete_of_coherence (n r : ℕ) (μ₀ δ : ℝ) (hμ₀ : 1 ≤ μ₀)
    (hδ : 0 < δ) (M : Matrix (Fin n) (Fin n) ℝ)
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hMU : LinearMap.range M.toEuclideanLin ≤ U) (hUr : Module.finrank ℝ U ≤ r)
    (hU_coh : PaperLib.Submodule.coherence U ≤ μ₀) :
    (∀ ω, ((ksAdaptiveMatrixComplete n r μ₀ δ ω).queryCount (fun p ↦ M p.1 p.2) : ℝ) ≤
      36 * μ₀ * (n : ℝ) * (r : ℝ) * (Real.log (2 * (r : ℝ) ^ 2 / δ)) ^ 2) ∧
    1 - δ ≤ (ksMeasure n (ksBlockSize r μ₀ δ)).real
      {ω | (ksAdaptiveMatrixComplete n r μ₀ δ ω).eval (fun p ↦ M p.1 p.2) = M} := by
  refine ksAdaptiveMatrixComplete_spec n r μ₀ δ hμ₀ hδ M U hMU hUr fun i ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  have h1 := PaperLib.Submodule.norm_sq_starProjection_single_le U i
  rw [Fintype.card_fin] at h1
  have hmul : PaperLib.Submodule.coherence U * (Module.finrank ℝ U : ℝ) ≤ μ₀ * (r : ℝ) :=
    mul_le_mul hU_coh (by exact_mod_cast hUr) (Nat.cast_nonneg _) (by positivity)
  exact h1.trans (div_le_div_of_nonneg_right hmul hn_pos.le)

/-- **Rank `≥ 2` logarithmic simplification**: when `2 ≤ r`, `1 ≤ μ₀`, `0 < δ`, and
`PaperLib.Submodule.coherence U ≤ μ₀`, the query bound simplifies to
`144 * μ₀ * n * r * (Real.log (r² / δ))²` with recovery probability at least `1 - δ`. -/
theorem ksAdaptiveMatrixComplete_rank_ge_two (n r : ℕ) (μ₀ δ : ℝ) (hr2 : 2 ≤ r)
    (hμ₀ : 1 ≤ μ₀) (hδ : 0 < δ) (M : Matrix (Fin n) (Fin n) ℝ)
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hMU : LinearMap.range M.toEuclideanLin ≤ U) (hUr : Module.finrank ℝ U ≤ r)
    (hU_coh : PaperLib.Submodule.coherence U ≤ μ₀) :
    (∀ ω, ((ksAdaptiveMatrixComplete n r μ₀ δ ω).queryCount (fun p ↦ M p.1 p.2) : ℝ) ≤
      144 * μ₀ * (n : ℝ) * (r : ℝ) * (Real.log ((r : ℝ) ^ 2 / δ)) ^ 2) ∧
    1 - δ ≤ (ksMeasure n (ksBlockSize r μ₀ δ)).real
      {ω | (ksAdaptiveMatrixComplete n r μ₀ δ ω).eval (fun p ↦ M p.1 p.2) = M} := by
  have hbase := ksAdaptiveMatrixComplete_of_coherence n r μ₀ δ hμ₀ hδ M U hMU hUr hU_coh
  refine ⟨fun ω ↦ ?_, hbase.2⟩
  by_cases hδ1 : 1 ≤ δ
  · rw [ksAdaptiveMatrixComplete_of_one_le hδ1]
    simp only [AdaptiveQueryTree.queryCount_done, CharP.cast_eq_zero]
    positivity
  have hr_ge : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hratio : (2 : ℝ) < (r : ℝ) ^ 2 / δ := by rw [lt_div_iff₀ hδ]; nlinarith
  have harg1 : (1 : ℝ) ≤ 2 * (r : ℝ) ^ 2 / δ := by
    rw [show (2 : ℝ) * (r : ℝ) ^ 2 / δ = 2 * ((r : ℝ) ^ 2 / δ) by ring]; linarith
  have hle_sq : 2 * (r : ℝ) ^ 2 / δ ≤ ((r : ℝ) ^ 2 / δ) ^ 2 := by
    calc 2 * (r : ℝ) ^ 2 / δ = 2 * ((r : ℝ) ^ 2 / δ) := by ring
      _ ≤ ((r : ℝ) ^ 2 / δ) * ((r : ℝ) ^ 2 / δ) :=
          mul_le_mul_of_nonneg_right hratio.le (by positivity)
      _ = ((r : ℝ) ^ 2 / δ) ^ 2 := (sq _).symm
  have hlog_le : Real.log (2 * (r : ℝ) ^ 2 / δ) ≤ 2 * Real.log ((r : ℝ) ^ 2 / δ) := by
    calc Real.log (2 * (r : ℝ) ^ 2 / δ) ≤ Real.log (((r : ℝ) ^ 2 / δ) ^ 2) :=
          Real.log_le_log (by positivity) hle_sq
      _ = 2 * Real.log ((r : ℝ) ^ 2 / δ) := by rw [Real.log_pow, Nat.cast_ofNat]
  have hsq_le : (Real.log (2 * (r : ℝ) ^ 2 / δ)) ^ 2 ≤ 4 * (Real.log ((r : ℝ) ^ 2 / δ)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.log_nonneg harg1) hlog_le 2; nlinarith
  calc ((ksAdaptiveMatrixComplete n r μ₀ δ ω).queryCount (fun p ↦ M p.1 p.2) : ℝ)
      ≤ 36 * μ₀ * (n : ℝ) * (r : ℝ) * (Real.log (2 * (r : ℝ) ^ 2 / δ)) ^ 2 := hbase.1 ω
    _ ≤ 36 * μ₀ * (n : ℝ) * (r : ℝ) * (4 * (Real.log ((r : ℝ) ^ 2 / δ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = 144 * μ₀ * (n : ℝ) * (r : ℝ) * (Real.log ((r : ℝ) ^ 2 / δ)) ^ 2 := by ring

end RecoveryProof

/-! ### 4. Concrete Positive and Rank-Budget Sharpness Witnesses -/

section Witnesses

/-- **Positive `Fin 2` witness**: for the rank-`1` coherent matrix `[[1, 2], [1, 2]]` whose column
space `span {![1, 1]}` has coherence `1`, `PaperLib.Matrix.ksAdaptiveMatrixComplete` with
`(r = 1, μ₀ = 1, δ = 1 / 4)` uses exactly `4` queries (at most `36 * 1 * 2 * 1 * (Real.log 8)²`)
and recovers `M` with exact probability `1 ≥ 1 - 1 / 4`. -/
theorem ksAdaptiveMatrixComplete_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 2
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 1]}
    M.rank = 1 ∧ PaperLib.Submodule.coherence U = 1 ∧
      (∀ ω, (ksAdaptiveMatrixComplete 2 1 1 (1 / 4) ω).queryCount (fun p ↦ M p.1 p.2) = 4 ∧
        ((ksAdaptiveMatrixComplete 2 1 1 (1 / 4) ω).queryCount (fun p ↦ M p.1 p.2) : ℝ) ≤
          36 * 1 * ((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) *
            (Real.log (2 * ((1 : ℕ) : ℝ) ^ 2 / (1 / 4))) ^ 2) ∧
      (ksMeasure 2 (ksBlockSize 1 1 (1 / 4))).real
        {ω | (ksAdaptiveMatrixComplete 2 1 1 (1 / 4) ω).eval (fun p ↦ M p.1 p.2) = M} = 1 ∧
      1 - (1 / 4 : ℝ) ≤ (ksMeasure 2 (ksBlockSize 1 1 (1 / 4))).real
        {ω | (ksAdaptiveMatrixComplete 2 1 1 (1 / 4) ω).eval (fun p ↦ M p.1 p.2) = M} := by
  intro M U
  have hU_coh : PaperLib.Submodule.coherence U = 1 := PaperLib.Submodule.coherence_span_ones_fin_two
  have hMU : LinearMap.range M.toEuclideanLin ≤ U := by
    rintro _ ⟨x, rfl⟩; refine Submodule.mem_span_singleton.mpr ⟨x.ofLp 0 + 2 * x.ofLp 1, ?_⟩
    ext i; fin_cases i <;> simp [M, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]
  have hfinU : Module.finrank ℝ U = 1 := finrank_span_singleton fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0; norm_num at h1
  have hrank : M.rank = 1 := by
    rw [rank_eq_finrank_range_toEuclideanLin]
    have hne : LinearMap.range M.toEuclideanLin ≠ ⊥ := fun hbot ↦ by
      have hmem : M.toEuclideanLin (EuclideanSpace.single 0 1) ∈ LinearMap.range M.toEuclideanLin :=
        ⟨_, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hmem
      simp [M, toLpLin_apply, Function.swap] at h00
    have hpos : 0 < Module.finrank ℝ (LinearMap.range M.toEuclideanLin) :=
      Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hne)
    have hle := (Submodule.finrank_mono hMU).trans_eq hfinU; omega
  have hm₀_ge : 2 ≤ ksBlockSize 1 1 (1 / 4) + 1 := by
    have h1 : (1 : ℝ) < 12 * 1 * ((1 : ℕ) : ℝ) * Real.log (2 * ((1 : ℕ) : ℝ) ^ 2 / (1 / 4)) := by
      have hlog8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow, Nat.cast_ofNat]
      have hlog := one_half_lt_log_two; norm_num at *; linarith
    have hceil : 1 ≤ ksBlockSize 1 1 (1 / 4) := by
      rw [ksBlockSize_def]; exact Nat.one_le_cast.mp (h1.le.trans (Nat.le_ceil _))
    omega
  have hspec := ksAdaptiveMatrixComplete_of_coherence 2 1 1 (1 / 4) le_rfl (by norm_num) M U
    hMU hfinU.le hU_coh.le
  have hev : ∀ ω, (ksAdaptiveMatrixComplete 2 1 1 (1 / 4) ω).eval (fun p ↦ M p.1 p.2) = M :=
    fun ω ↦ eval_ksAdaptiveMatrixComplete_of_le one_ne_zero (by decide) (by norm_num) le_rfl
      hm₀_ge ω M
  have hprob : (ksMeasure 2 (ksBlockSize 1 1 (1 / 4))).real
      {ω | (ksAdaptiveMatrixComplete 2 1 1 (1 / 4) ω).eval (fun p ↦ M p.1 p.2) = M} = 1 := by
    simp only [hev, Set.ofPred_true, probReal_univ]
  refine ⟨hrank, hU_coh, fun ω ↦ ⟨?_, hspec.1 ω⟩, hprob, hspec.2⟩
  rw [ksAdaptiveMatrixComplete_of_le one_ne_zero (by decide) (by norm_num) le_rfl hm₀_ge]; simp

/-- **Negative `Fin 2` rank-budget sharpness witness**: on `M = 1 : Matrix (Fin 2) (Fin 2) ℝ`
(`M.rank = 2`, `PaperLib.Submodule.coherence ⊤ = 1`), setting rank budget `r = 0 < M.rank` causes
`PaperLib.Matrix.ksAdaptiveMatrixComplete` to output `0 ≠ 1` on every sample table `ω`, yielding
recovery probability `0 < 1 - 1 / 4`. -/
theorem ksAdaptiveMatrixComplete_rank_budget_sharpness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    M.rank = 2 ∧
      PaperLib.Submodule.coherence (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = 1 ∧
      (∀ ω, ((ksAdaptiveMatrixComplete 2 0 1 (1 / 4) ω).eval (fun p ↦ M p.1 p.2)).rank <
          M.rank ∧
        (ksAdaptiveMatrixComplete 2 0 1 (1 / 4) ω).eval (fun p ↦ M p.1 p.2) ≠ M) ∧
      (ksMeasure 2 (ksBlockSize 0 1 (1 / 4))).real
        {ω | (ksAdaptiveMatrixComplete 2 0 1 (1 / 4) ω).eval (fun p ↦ M p.1 p.2) = M} = 0 := by
  intro M
  have hrank : M.rank = 2 := by simp [M]
  have hne : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 1 := fun h0 ↦ by
    simpa using congrFun (congrFun h0 0) 0
  refine ⟨hrank, PaperLib.Submodule.coherence_top_fin_two, fun ω ↦ ?_, ?_⟩
  · rw [ksAdaptiveMatrixComplete_zero_rank, AdaptiveQueryTree.eval_done]
    exact ⟨by simp [hrank], hne⟩
  · simp [ksAdaptiveMatrixComplete_zero_rank, M, hne]

/-- **Sharpness of the rank budget `finrank ℝ U ≤ r` in the adaptive regime (`r = 1 < 2`)**: on
dimension `n = 2 * ksBlockSize 1 1 (1 / 4) + 2` (`> m₀ + 1`), the orthogonal rank-`2` matrix
with columns `(1, 1, …)` and `(1, -1, 1, -1, …)` has coherence `1` (`≤ μ₀ = 1`) and `M.rank = 2`,
yet setting `r = 1 < 2` forces every output of `PaperLib.Matrix.ksAdaptiveMatrixComplete` to have
rank at most `1`, so recovery fails on every `ω` (`prob = 0 < 1 - 1 / 4`). -/
theorem ksAdaptiveMatrixComplete_rank_budget_sharpness :
    let k : ℕ := ksBlockSize 1 1 (1 / 4) + 1
    let n : ℕ := 2 * k
    let u₀ : Fin n → ℝ := fun _ ↦ 1
    let u₁ : Fin n → ℝ := fun i ↦ if i.1 % 2 = 0 then 1 else -1
    let M : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦ if j.1 = 0 then u₀ i else if j.1 = 1 then u₁ i else 0
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range M.toEuclideanLin
    M.rank = 2 ∧ PaperLib.Submodule.coherence U = 1 ∧
      (∀ ω, ((ksAdaptiveMatrixComplete n 1 1 (1 / 4) ω).eval (fun p ↦ M p.1 p.2)).rank ≤ 1 ∧
        (ksAdaptiveMatrixComplete n 1 1 (1 / 4) ω).eval (fun p ↦ M p.1 p.2) ≠ M) ∧
      (ksMeasure n (ksBlockSize 1 1 (1 / 4))).real
        {ω | (ksAdaptiveMatrixComplete n 1 1 (1 / 4) ω).eval (fun p ↦ M p.1 p.2) = M} = 0 := by
  intro k n u₀ u₁ M U
  have hlt : ksBlockSize 1 1 (1 / 4) + 1 < n := by dsimp [n, k]; omega
  let e₀ : Fin n := ⟨0, by dsimp [n, k]; omega⟩
  let e₁ : Fin n := ⟨1, by dsimp [n, k]; omega⟩
  have he01 : e₀ ≠ e₁ := by simp [e₀, e₁]
  let q₀ : EuclideanSpace ℝ (Fin n) := (Real.sqrt n)⁻¹ • WithLp.toLp 2 u₀
  let q₁ : EuclideanSpace ℝ (Fin n) := (Real.sqrt n)⁻¹ • WithLp.toLp 2 u₁
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by dsimp [n, k]; omega)
  have hsq_u₀ : ∑ i : Fin n, u₀ i ^ 2 = n := by simp [u₀]
  have hsq_u₁ : ∑ i : Fin n, u₁ i ^ 2 = n := by
    have h1 : ∀ i : Fin n, u₁ i ^ 2 = 1 := fun i ↦ by dsimp only [u₁]; split_ifs <;> norm_num
    simp [h1]
  have hdot_01 : ∑ i : Fin n, u₀ i * u₁ i = 0 := by
    have hsplit : ∀ m : ℕ, ∑ i : Fin (2 * m), (if i.1 % 2 = 0 then (1 : ℝ) else -1) = 0 := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hcast : ∀ a : Fin (2 * m),
            (if (a.castSucc.castSucc : Fin (2 * m + 1 + 1)).1 % 2 = 0 then (1 : ℝ) else -1) =
              if a.1 % 2 = 0 then 1 else -1 := fun _ ↦ rfl
        have h2 : (2 * m) % 2 = 0 := by omega
        simp_rw [hcast]; rw [ih]; simp [h2]
    simpa [u₀, u₁] using hsplit k
  have hq0_sq : ∑ i : Fin n, q₀.ofLp i ^ 2 = 1 := by
    simp only [q₀, PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
      hsq_u₀, inv_pow, Real.sq_sqrt hn_pos.le, inv_mul_cancel₀ hn_pos.ne']
  have hq1_sq : ∑ i : Fin n, q₁.ofLp i ^ 2 = 1 := by
    simp only [q₁, PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
      hsq_u₁, inv_pow, Real.sq_sqrt hn_pos.le, inv_mul_cancel₀ hn_pos.ne']
  have hq01_inner : ∑ i : Fin n, q₀.ofLp i * q₁.ofLp i = 0 := by
    have hpull : ∑ x : Fin n, ((Real.sqrt n)⁻¹ * u₀ x) * ((Real.sqrt n)⁻¹ * u₁ x) =
        (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ * ∑ x : Fin n, u₀ x * u₁ x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    simpa only [q₀, q₁, PiLp.smul_apply, smul_eq_mul, hdot_01, mul_zero] using hpull
  let Q : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then q₀.ofLp i else q₁.ofLp i
  have hQ_unit : Q.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext a b
    fin_cases a <;> fin_cases b
    · simpa [Q, Matrix.mul_apply, conjTranspose_apply, sq] using hq0_sq
    · simpa [Q, Matrix.mul_apply, conjTranspose_apply] using hq01_inner
    · simpa [Q, Matrix.mul_apply, conjTranspose_apply, mul_comm] using hq01_inner
    · simpa [Q, Matrix.mul_apply, conjTranspose_apply, sq] using hq1_sq
  have hM_mul_eval (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
      (M.toEuclideanLin v).ofLp i = v.ofLp e₀ * u₀ i + v.ofLp e₁ * u₁ i := by
    simp only [toLpLin_apply, mulVec, dotProduct]
    have hrest : ∑ j ∈ (Finset.univ.erase e₀).erase e₁, M i j * v.ofLp j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hj
      have hj0' : j.1 ≠ 0 := fun h ↦ hj.2.1 (Fin.ext h)
      have hj1' : j.1 ≠ 1 := fun h ↦ hj.1 (Fin.ext h)
      simp only [M, Matrix.of_apply, hj0', ↓reduceIte, hj1', zero_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he01.symm, Finset.mem_univ e₁⟩),
      hrest, add_zero]
    have he0_val : e₀.1 = 0 := rfl
    have he1_val : e₁.1 = 1 := rfl
    have hM0 : M i e₀ = u₀ i := by simp only [M, Matrix.of_apply, he0_val, ↓reduceIte]
    have hM1 : M i e₁ = u₁ i := by
      simp only [M, Matrix.of_apply, he1_val, Nat.one_ne_zero, ↓reduceIte]
    rw [hM0, hM1]; ring
  have hQ_mul_eval (v : EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
      (Q.toEuclideanLin v).ofLp i = v.ofLp 0 * q₀.ofLp i + v.ofLp 1 * q₁.ofLp i := by
    simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, Q, Matrix.of_apply,
      ↓reduceIte, Fin.isValue, one_ne_zero]; ring
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hU_eq : U = LinearMap.range Q.toEuclideanLin := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨WithLp.toLp 2 ![Real.sqrt n * v.ofLp e₀, Real.sqrt n * v.ofLp e₁], ?_⟩
      ext i; rw [hM_mul_eval, hQ_mul_eval]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        q₀, q₁, PiLp.smul_apply, smul_eq_mul]; field_simp [hsqrt_ne]
    · rintro _ ⟨v, rfl⟩
      refine ⟨WithLp.toLp 2 fun j ↦
        if j = e₀ then (Real.sqrt n)⁻¹ * v.ofLp 0
        else if j = e₁ then (Real.sqrt n)⁻¹ * v.ofLp 1 else 0, ?_⟩
      ext i; rw [hQ_mul_eval, hM_mul_eval]
      simp only [↓reduceIte, he01.symm, q₀, q₁, PiLp.smul_apply, smul_eq_mul]; ring
  have hrank : M.rank = 2 := by
    rw [rank_eq_finrank_range_toEuclideanLin]; change Module.finrank ℝ U = 2
    rw [hU_eq, finrank_range_toEuclideanLin_eq_rank, hQ_unit.rank_eq_card, Fintype.card_fin]
  have hcoh : PaperLib.Submodule.coherence U = 1 := by
    rw [hU_eq, coherence_range_toEuclideanLin_of_isUnitaryCols hQ_unit]
    have hlev : ∀ i : Fin n, Q.leverageScore i = 2 / (n : ℝ) := fun i ↦ by
      rw [leverageScore_def, Fin.sum_univ_two]
      have hq0i : ‖Q i 0‖ ^ 2 = (n : ℝ)⁻¹ := by
        simp [Q, q₀, u₀, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hn_pos.le]
      have hq1i : ‖Q i 1‖ ^ 2 = (n : ℝ)⁻¹ := by
        have hu1sq : (if i.1 % 2 = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
        simp only [Q, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte, q₁, PiLp.smul_apply,
          smul_eq_mul, u₁, Real.norm_eq_abs, sq_abs, mul_pow, hu1sq, mul_one,
          inv_pow, Real.sq_sqrt hn_pos.le]
      rw [hq0i, hq1i]; ring
    simp_rw [hlev, Finset.sup'_const]; simp only [Fintype.card_fin, Nat.cast_ofNat]
    field_simp [hn_pos.ne']
  have hrank_le : ∀ ω, ((ksAdaptiveMatrixComplete n 1 1 (1 / 4) ω).eval
      (fun p ↦ M p.1 p.2)).rank ≤ 1 := fun ω ↦
    rank_eval_ksAdaptiveMatrixComplete_le (Or.inr (Or.inr (Or.inr (Or.inr hlt)))) ω M
  have hne_M : ∀ ω, (ksAdaptiveMatrixComplete n 1 1 (1 / 4) ω).eval (fun p ↦ M p.1 p.2) ≠ M :=
    fun ω hEq ↦ by have h1 := hrank_le ω; rw [hEq, hrank] at h1; omega
  refine ⟨hrank, hcoh, fun ω ↦ ⟨hrank_le ω, hne_M ω⟩, ?_⟩
  have hempty : {ω | (ksAdaptiveMatrixComplete n 1 1 (1 / 4) ω).eval (fun p ↦ M p.1 p.2) = M} =
      ∅ := by ext ω; simp [hne_M ω]
  rw [hempty, measureReal_empty]

end Witnesses

end PaperLib.Matrix
