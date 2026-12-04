/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Two-Babel Coherence and Column-Span Orthogonal Projections

Column correlations, `2`-Babel coherence `μ₂(Φ, Λ)`, subset Restricted Isometry Property
(`PaperLib.Matrix.IsSubsetRIP`), column-span projections (`PaperLib.Matrix.colSpanProj`,
`PaperLib.Matrix.colSpanOrthProj`), self/cross-correlation bounds, and concrete `Fin 3`
sharpness and non-vacuity examples over `ℝ`. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Matrix.colEuclideanVec`, `PaperLib.Matrix.colEuclideanLin`: columns of a matrix
  `A : Matrix m n 𝕜` viewed in `EuclideanSpace 𝕜 m` and the induced synthesis operator
  `(n → 𝕜) →ₗ[𝕜] EuclideanSpace 𝕜 m`.
* `PaperLib.Matrix.colCorrelation`: normalized absolute inner product between columns `i` and `j`.
* `PaperLib.Matrix.babelCoherence`: `2`-Babel coherence `μ₂(A, Λ)`.
* `PaperLib.Matrix.IsSubsetRIP`: subset Restricted Isometry Property on `J : Finset n` with
  constant `δ ≥ 0`.
* `PaperLib.Matrix.colSpanSubmodule`, `PaperLib.Matrix.colSpanProj`,
  `PaperLib.Matrix.colSpanOrthProj`: `𝕜`-linear span of columns indexed by `J` and orthogonal
  projections onto `S_J` and `S_Jᗮ`.
* `PaperLib.Matrix.babelPositiveWitnessMatrix`, `PaperLib.Matrix.babelSharpnessWitnessMatrix`:
  concrete `3 × 3` real dictionaries illustrating strict bounds and sharpness.

## Main results

* `PaperLib.Matrix.norm_colSpanProj_colEuclideanVec_sq_le`: projection energy upper bound
  `‖P_J φ_k‖² ≤ (μ₂(J)² / (1 - δ)) * ‖φ_k‖²`.
* `PaperLib.Matrix.colCorrelation_colSpanOrthProj_self_sq_ge`,
  `PaperLib.Matrix.sqrt_le_colCorrelation_colSpanOrthProj_self`,
  `PaperLib.Matrix.colCorrelation_colSpanOrthProj_self_ge`,
  `PaperLib.Matrix.colSpanOrthProj_colEuclideanVec_ne_zero`: self-correlation lower bounds and
  nonvanishing of the orthogonal residual `Q_J φ_k`.
* `PaperLib.Matrix.sum_inner_colSpanOrthProj_sq_le_mul_norm_sq`,
  `PaperLib.Matrix.sum_inner_colSpanOrthProj_sq_le`,
  `PaperLib.Matrix.sum_inner_colSpanOrthProj_sq_div_norm_orthProj_le`: unnormalized and
  normalized cross-correlation upper bounds between `Λ \ J` and `Q_J φ_k`.
* `PaperLib.Matrix.babelPositiveWitness_bounds`, `PaperLib.Matrix.babelSharpnessWitness_bounds`:
  non-vacuity and sharpness verifications on `Fin 3` over `ℝ`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*,
  Birkhäuser, New York, 2013, doi:10.1007/978-0-8176-4948-7.
* M. Elad, *Sparse and Redundant Representations*, Springer, New York, 2010,
  doi:10.1007/978-1-4419-7011-4.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
* J. A. Tropp, *Greed is Good: Algorithmic Results for Sparse Approximation*,
  IEEE Trans. Inform. Theory **50** (2004), no. 10, 2231–2242, doi:10.1109/tit.2004.834793.
* R. Gribonval and M. Nielsen, *Sparse representations in unions of bases*,
  IEEE Trans. Inform. Theory **49** (2003), no. 12, 3320–3325, doi:10.1109/tit.2003.820031.
* E. J. Candès, *The restricted isometry property and its implications for compressed sensing*,
  C. R. Math. Acad. Sci. Paris **346** (2008), no. 9–10, 589–592,
  doi:10.1016/j.crma.2008.03.014.

## Tags

two-Babel coherence, restricted isometry property, column correlation, orthogonal projection,
compressed sensing
-/

public section

open _root_.Matrix
open scoped InnerProductSpace ComplexConjugate

namespace PaperLib.Matrix

section ColumnVectors

variable {m n 𝕜 : Type*}

/-- The `j`-th column of `A : Matrix m n 𝕜` viewed in `EuclideanSpace 𝕜 m`. -/
def colEuclideanVec (A : Matrix m n 𝕜) (j : n) : EuclideanSpace 𝕜 m := WithLp.toLp 2 (A.col j)

/-- Definitional unfolding of `PaperLib.Matrix.colEuclideanVec`. -/
theorem colEuclideanVec_def (A : Matrix m n 𝕜) (j : n) :
    colEuclideanVec A j = WithLp.toLp 2 (A.col j) := by rfl

/-- Coordinate evaluation of `PaperLib.Matrix.colEuclideanVec`. -/
@[simp, grind =] theorem colEuclideanVec_apply (A : Matrix m n 𝕜) (j : n) (i : m) :
    colEuclideanVec A j i = A i j := by rfl

/-- `colEuclideanVec A j` vanishes if and only if the `j`-th column of `A` vanishes. -/
theorem colEuclideanVec_eq_zero_iff [RCLike 𝕜] (A : Matrix m n 𝕜) (j : n) :
    colEuclideanVec A j = 0 ↔ A.col j = 0 :=
  ⟨fun h ↦ funext fun i ↦ congr_arg (· i) h, fun h ↦ by ext i; exact congr_fun h i⟩

/-- Squared Euclidean norm of `colEuclideanVec A j`. -/
theorem norm_colEuclideanVec_sq [RCLike 𝕜] [Fintype m] (A : Matrix m n 𝕜) (j : n) :
    ‖colEuclideanVec A j‖ ^ 2 = ∑ i : m, ‖A i j‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

/-- Linear map sending `v : n → 𝕜` to `A *ᵥ v` in `EuclideanSpace 𝕜 m`. -/
def colEuclideanLin [RCLike 𝕜] [Fintype n] (A : Matrix m n 𝕜) :
    (n → 𝕜) →ₗ[𝕜] EuclideanSpace 𝕜 m where
  toFun v := WithLp.toLp 2 (A *ᵥ v)
  map_add' _ _ := by ext; simp [_root_.Matrix.mulVec_add]
  map_smul' _ _ := by ext; simp [_root_.Matrix.mulVec_smul]

/-- Definitional unfolding of `PaperLib.Matrix.colEuclideanLin`. -/
theorem colEuclideanLin_def [RCLike 𝕜] [Fintype n] (A : Matrix m n 𝕜) (v : n → 𝕜) :
    colEuclideanLin A v = WithLp.toLp 2 (A *ᵥ v) := by rfl

/-- Coordinate evaluation of `PaperLib.Matrix.colEuclideanLin`. -/
@[simp, grind =] theorem colEuclideanLin_apply [RCLike 𝕜] [Fintype n] (A : Matrix m n 𝕜)
    (v : n → 𝕜) (i : m) : colEuclideanLin A v i = ∑ j : n, A i j * v j := by rfl

/-- Expansion of `colEuclideanLin A v` as a linear combination of the columns of `A`. -/
theorem colEuclideanLin_eq_sum [RCLike 𝕜] [Fintype n] (A : Matrix m n 𝕜) (v : n → 𝕜) :
    colEuclideanLin A v = ∑ j : n, v j • colEuclideanVec A j := by
  ext i; simp [mul_comm]

/-- Expansion of `colEuclideanLin A v` over a support `J` containing `supp(v)`. -/
theorem colEuclideanLin_eq_sum_of_support [RCLike 𝕜] [Fintype n] {A : Matrix m n 𝕜}
    {J : Finset n} {v : n → 𝕜} (hv : ∀ j, j ∉ J → v j = 0) :
    colEuclideanLin A v = ∑ j ∈ J, v j • colEuclideanVec A j := by
  rw [colEuclideanLin_eq_sum, ← Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ by
    simp [hv j hj]]

/-- Action of `colEuclideanLin A` on a single-coordinate vector `Pi.single j c`. -/
@[simp] theorem colEuclideanLin_single [RCLike 𝕜] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜)
    (j : n) (c : 𝕜) : colEuclideanLin A (Pi.single j c) = c • colEuclideanVec A j := by
  rw [colEuclideanLin_eq_sum]
  simp [Pi.single_apply]

end ColumnVectors

section ColumnCorrelation

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]

/-- Normalized absolute inner product between columns `i` and `j`; `0` if either vanishes. -/
noncomputable def colCorrelation (A : Matrix m n 𝕜) (i j : n) : ℝ :=
  ‖⟪colEuclideanVec A i, colEuclideanVec A j⟫_𝕜‖ /
    (‖colEuclideanVec A i‖ * ‖colEuclideanVec A j‖)

/-- Definitional unfolding of `PaperLib.Matrix.colCorrelation`. -/
theorem colCorrelation_def (A : Matrix m n 𝕜) (i j : n) :
    colCorrelation A i j =
      ‖⟪colEuclideanVec A i, colEuclideanVec A j⟫_𝕜‖ /
        (‖colEuclideanVec A i‖ * ‖colEuclideanVec A j‖) := by rfl

/-- Column correlation is nonnegative. -/
theorem colCorrelation_nonneg (A : Matrix m n 𝕜) (i j : n) : 0 ≤ colCorrelation A i j :=
  div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Column correlation is symmetric in its column indices. -/
theorem colCorrelation_symm (A : Matrix m n 𝕜) (i j : n) :
    colCorrelation A i j = colCorrelation A j i := by
  rw [colCorrelation_def, colCorrelation_def, ← inner_conj_symm (colEuclideanVec A j),
    RCLike.norm_conj, mul_comm]

/-- Column correlation is at most `1`. -/
theorem colCorrelation_le_one (A : Matrix m n 𝕜) (i j : n) : colCorrelation A i j ≤ 1 := by
  rw [colCorrelation_def]
  by_cases h : ‖colEuclideanVec A i‖ * ‖colEuclideanVec A j‖ = 0
  · simp [h]
  exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h))).mpr (norm_inner_le_norm _ _)

/-- Column correlation vanishes when the left column is zero. -/
theorem colCorrelation_eq_zero_of_left {A : Matrix m n 𝕜} {i : n} (j : n)
    (hi : colEuclideanVec A i = 0) : colCorrelation A i j = 0 := by
  simp [colCorrelation_def, hi]

/-- Column correlation vanishes when the right column is zero. -/
theorem colCorrelation_eq_zero_of_right (i : n) {A : Matrix m n 𝕜} {j : n}
    (hj : colEuclideanVec A j = 0) : colCorrelation A i j = 0 := by
  simp [colCorrelation_def, hj]

/-- Self-correlation of any nonzero column equals `1`. -/
theorem colCorrelation_self_of_ne_zero {A : Matrix m n 𝕜} {i : n}
    (hi : colEuclideanVec A i ≠ 0) : colCorrelation A i i = 1 := by
  have hn : ‖colEuclideanVec A i‖ ≠ 0 := norm_ne_zero_iff.mpr hi
  rw [colCorrelation_def, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_coe_norm, sq,
    div_self (mul_ne_zero hn hn)]

/-- Expresses `‖⟪colEuclideanVec A i, colEuclideanVec A j⟫_𝕜‖` via `colCorrelation`. -/
theorem norm_inner_colEuclideanVec_eq_colCorrelation_mul (A : Matrix m n 𝕜) (i j : n) :
    ‖⟪colEuclideanVec A i, colEuclideanVec A j⟫_𝕜‖ =
      colCorrelation A i j * ‖colEuclideanVec A i‖ * ‖colEuclideanVec A j‖ := by
  by_cases hi : colEuclideanVec A i = 0
  · simp [hi, colCorrelation_eq_zero_of_left]
  by_cases hj : colEuclideanVec A j = 0
  · simp [hj, colCorrelation_eq_zero_of_right]
  rw [colCorrelation_def, mul_assoc,
    div_mul_cancel₀ _ (mul_pos (norm_pos_iff.mpr hi) (norm_pos_iff.mpr hj)).ne']

/-- For unit-norm columns, `colCorrelation A i j` equals the inner product magnitude. -/
theorem colCorrelation_eq_norm_inner_of_norm_eq_one {A : Matrix m n 𝕜} {i j : n}
    (hi : ‖colEuclideanVec A i‖ = 1) (hj : ‖colEuclideanVec A j‖ = 1) :
    colCorrelation A i j = ‖⟪colEuclideanVec A i, colEuclideanVec A j⟫_𝕜‖ := by
  simp [colCorrelation_def, hi, hj]

private lemma norm_inner_colEuclideanVec_le {A : Matrix m n 𝕜} {i k : n}
    (hi : ‖colEuclideanVec A i‖ ≤ 1) :
    ‖⟪colEuclideanVec A k, colEuclideanVec A i⟫_𝕜‖ ≤
      colCorrelation A i k * ‖colEuclideanVec A k‖ := by
  rw [← inner_conj_symm, RCLike.norm_conj, norm_inner_colEuclideanVec_eq_colCorrelation_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (colCorrelation_nonneg A i k) hi)
    (norm_nonneg _)

end ColumnCorrelation

section BabelCoherenceDef

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]

/-- `2`-Babel coherence `μ₂(A, Λ) := sup_{k ∉ Λ} √(∑ i ∈ Λ, corr(i, k)²)` (`0` if `Λ = univ`). -/
noncomputable def babelCoherence (A : Matrix m n 𝕜) (Λ : Finset n) : ℝ :=
  sSup (insert (0 : ℝ)
    {r : ℝ | ∃ k : n, k ∉ Λ ∧ r = Real.sqrt (∑ i ∈ Λ, colCorrelation A i k ^ 2)})

/-- Definitional unfolding of `PaperLib.Matrix.babelCoherence`. -/
theorem babelCoherence_def (A : Matrix m n 𝕜) (Λ : Finset n) :
    babelCoherence A Λ =
      sSup (insert (0 : ℝ)
        {r : ℝ | ∃ k : n, k ∉ Λ ∧ r = Real.sqrt (∑ i ∈ Λ, colCorrelation A i k ^ 2)}) := by rfl

private lemma sum_colCorrelation_sq_le_card (A : Matrix m n 𝕜) (Λ : Finset n) (k : n) :
    ∑ i ∈ Λ, colCorrelation A i k ^ 2 ≤ Λ.card := by
  simpa using Finset.sum_le_card_nsmul Λ (fun i ↦ colCorrelation A i k ^ 2) 1 fun i _ ↦ by
    nlinarith [colCorrelation_nonneg A i k, colCorrelation_le_one A i k]

private lemma bddAbove_babelCoherence_set (A : Matrix m n 𝕜) (Λ : Finset n) :
    BddAbove (insert (0 : ℝ)
      {r : ℝ | ∃ k : n, k ∉ Λ ∧ r = Real.sqrt (∑ i ∈ Λ, colCorrelation A i k ^ 2)}) :=
  ⟨Real.sqrt Λ.card, fun _ h ↦ by
    rcases h with rfl | ⟨k, -, rfl⟩
    · positivity
    · exact Real.sqrt_le_sqrt (sum_colCorrelation_sq_le_card A Λ k)⟩

/-- `2`-Babel coherence is nonnegative. -/
theorem babelCoherence_nonneg (A : Matrix m n 𝕜) (Λ : Finset n) : 0 ≤ babelCoherence A Λ :=
  le_csSup (bddAbove_babelCoherence_set A Λ) (Set.mem_insert 0 _)

/-- Every exterior column `k ∉ Λ` satisfies `√(∑ i ∈ Λ, corr(i, k)²) ≤ μ₂(A, Λ)`. -/
theorem sqrt_sum_colCorrelation_sq_le_babelCoherence {A : Matrix m n 𝕜} {Λ : Finset n}
    {k : n} (hk : k ∉ Λ) :
    Real.sqrt (∑ i ∈ Λ, colCorrelation A i k ^ 2) ≤ babelCoherence A Λ :=
  le_csSup (bddAbove_babelCoherence_set A Λ) (Set.mem_insert_of_mem 0 ⟨k, hk, rfl⟩)

/-- Every exterior column `k ∉ Λ` satisfies `∑ i ∈ Λ, corr(i, k)² ≤ μ₂(A, Λ)²`. -/
theorem sum_colCorrelation_sq_le_babelCoherence_sq {A : Matrix m n 𝕜} {Λ : Finset n}
    {k : n} (hk : k ∉ Λ) :
    ∑ i ∈ Λ, colCorrelation A i k ^ 2 ≤ babelCoherence A Λ ^ 2 :=
  (Real.sqrt_le_left (babelCoherence_nonneg A Λ)).mp
    (sqrt_sum_colCorrelation_sq_le_babelCoherence hk)

/-- Characterization of `babelCoherence A Λ ≤ C` for `0 ≤ C`. -/
theorem babelCoherence_le_iff {A : Matrix m n 𝕜} {Λ : Finset n} {C : ℝ} (hC : 0 ≤ C) :
    babelCoherence A Λ ≤ C ↔
      ∀ k : n, k ∉ Λ → Real.sqrt (∑ i ∈ Λ, colCorrelation A i k ^ 2) ≤ C :=
  ⟨fun h _ hk ↦ (sqrt_sum_colCorrelation_sq_le_babelCoherence hk).trans h, fun h ↦ csSup_le
    (Set.insert_nonempty 0 _) fun _ hr ↦ by rcases hr with rfl | ⟨k, hk, rfl⟩; exacts [hC, h k hk]⟩

/-- The `2`-Babel coherence on the empty index set is `0`. -/
@[simp] theorem babelCoherence_empty (A : Matrix m n 𝕜) : babelCoherence A ∅ = 0 :=
  le_antisymm ((babelCoherence_le_iff le_rfl).mpr fun _ _ ↦ by simp) (babelCoherence_nonneg A _)

/-- The `2`-Babel coherence on `Finset.univ` is `0`. -/
@[simp] theorem babelCoherence_univ [Fintype n] (A : Matrix m n 𝕜) :
    babelCoherence A Finset.univ = 0 :=
  le_antisymm ((babelCoherence_le_iff le_rfl).mpr fun k hk ↦ by simp at hk)
    (babelCoherence_nonneg A _)

/-- Universal cardinality upper bound `babelCoherence A Λ ≤ √|Λ|`. -/
theorem babelCoherence_le_sqrt_card (A : Matrix m n 𝕜) (Λ : Finset n) :
    babelCoherence A Λ ≤ Real.sqrt Λ.card :=
  (babelCoherence_le_iff (Real.sqrt_nonneg _)).mpr fun k _ ↦
    Real.sqrt_le_sqrt (sum_colCorrelation_sq_le_card A Λ k)

/-- Fixed-column correlation sums are monotone in the summation subset `J ⊆ Λ`. -/
@[gcongr] theorem sum_colCorrelation_sq_mono (A : Matrix m n 𝕜) {J Λ : Finset n} (hJΛ : J ⊆ Λ)
    (k : n) : ∑ i ∈ J, colCorrelation A i k ^ 2 ≤ ∑ i ∈ Λ, colCorrelation A i k ^ 2 :=
  Finset.sum_le_sum_of_subset_of_nonneg hJΛ fun _ _ _ ↦ sq_nonneg _

end BabelCoherenceDef

section SubsetRIP

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Subset Restricted Isometry Property of `Φ : Matrix m n 𝕜` on `J : Finset n` with `δ ≥ 0`. -/
def IsSubsetRIP (Φ : Matrix m n 𝕜) (J : Finset n) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ v : n → 𝕜, (∀ j, j ∉ J → v j = 0) →
    (1 - δ) * (∑ j ∈ J, ‖v j‖ ^ 2) ≤ ‖colEuclideanLin Φ v‖ ^ 2 ∧
      ‖colEuclideanLin Φ v‖ ^ 2 ≤ (1 + δ) * (∑ j ∈ J, ‖v j‖ ^ 2)

/-- Definitional unfolding of `PaperLib.Matrix.IsSubsetRIP`. -/
theorem isSubsetRIP_def (Φ : Matrix m n 𝕜) (J : Finset n) (δ : ℝ) :
    IsSubsetRIP Φ J δ = (0 ≤ δ ∧ ∀ v : n → 𝕜, (∀ j, j ∉ J → v j = 0) →
      (1 - δ) * (∑ j ∈ J, ‖v j‖ ^ 2) ≤ ‖colEuclideanLin Φ v‖ ^ 2 ∧
        ‖colEuclideanLin Φ v‖ ^ 2 ≤ (1 + δ) * (∑ j ∈ J, ‖v j‖ ^ 2)) := by rfl

/-- Characterization of `PaperLib.Matrix.IsSubsetRIP`. -/
theorem isSubsetRIP_iff {Φ : Matrix m n 𝕜} {J : Finset n} {δ : ℝ} :
    IsSubsetRIP Φ J δ ↔ 0 ≤ δ ∧ ∀ v : n → 𝕜, (∀ j, j ∉ J → v j = 0) →
      (1 - δ) * (∑ j ∈ J, ‖v j‖ ^ 2) ≤ ‖colEuclideanLin Φ v‖ ^ 2 ∧
        ‖colEuclideanLin Φ v‖ ^ 2 ≤ (1 + δ) * (∑ j ∈ J, ‖v j‖ ^ 2) := Iff.rfl

/-- Nonnegativity of the subset restricted isometry constant `δ`. -/
theorem IsSubsetRIP.delta_nonneg {Φ : Matrix m n 𝕜} {J : Finset n} {δ : ℝ}
    (h : IsSubsetRIP Φ J δ) : 0 ≤ δ := h.1

/-- Lower quadratic bound from `IsSubsetRIP Φ J δ`. -/
theorem IsSubsetRIP.lower_bound {Φ : Matrix m n 𝕜} {J : Finset n} {δ : ℝ}
    (h : IsSubsetRIP Φ J δ) {v : n → 𝕜} (hv : ∀ j, j ∉ J → v j = 0) :
    (1 - δ) * (∑ j ∈ J, ‖v j‖ ^ 2) ≤ ‖colEuclideanLin Φ v‖ ^ 2 := (h.2 v hv).1

/-- Upper quadratic bound from `IsSubsetRIP Φ J δ`. -/
theorem IsSubsetRIP.upper_bound {Φ : Matrix m n 𝕜} {J : Finset n} {δ : ℝ}
    (h : IsSubsetRIP Φ J δ) {v : n → 𝕜} (hv : ∀ j, j ∉ J → v j = 0) :
    ‖colEuclideanLin Φ v‖ ^ 2 ≤ (1 + δ) * (∑ j ∈ J, ‖v j‖ ^ 2) := (h.2 v hv).2

/-- Upper Euclidean norm bound from `IsSubsetRIP Φ J δ`. -/
theorem IsSubsetRIP.norm_colEuclideanLin_le {Φ : Matrix m n 𝕜} {J : Finset n} {δ : ℝ}
    (h : IsSubsetRIP Φ J δ) {v : n → 𝕜} (hv : ∀ j, j ∉ J → v j = 0) :
    ‖colEuclideanLin Φ v‖ ≤ Real.sqrt (1 + δ) * Real.sqrt (∑ j ∈ J, ‖v j‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (by linarith [h.delta_nonneg])]
  exact Real.sqrt_le_sqrt (h.upper_bound hv)

/-- Monotonicity of `PaperLib.Matrix.IsSubsetRIP` under shrinking `J` and increasing `δ`. -/
theorem IsSubsetRIP.mono {Φ : Matrix m n 𝕜} {J₁ J₂ : Finset n} {δ₁ δ₂ : ℝ}
    (hJ : J₁ ⊆ J₂) (hδ : δ₁ ≤ δ₂) (h : IsSubsetRIP Φ J₂ δ₁) : IsSubsetRIP Φ J₁ δ₂ := by
  refine ⟨h.delta_nonneg.trans hδ, fun v hv ↦ ?_⟩
  obtain ⟨hL, hU⟩ := h.2 v fun j hj ↦ hv j fun hj₁ ↦ hj (hJ hj₁)
  rw [(Finset.sum_subset hJ fun j _ hj ↦ by simp [hv j hj]).symm] at hL hU
  have hs : 0 ≤ ∑ j ∈ J₁, ‖v j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hs).trans hL,
    hU.trans (mul_le_mul_of_nonneg_right (by linarith) hs)⟩

/-- Every matrix satisfies `IsSubsetRIP Φ ∅ δ` for any `δ ≥ 0`. -/
theorem isSubsetRIP_empty (Φ : Matrix m n 𝕜) {δ : ℝ} (hδ : 0 ≤ δ) : IsSubsetRIP Φ ∅ δ :=
  ⟨hδ, fun v hv ↦ by simp [colEuclideanLin_eq_sum_of_support hv]⟩

/-- An orthonormal column family on `J` satisfies `IsSubsetRIP Φ J 0`. -/
theorem isSubsetRIP_of_orthonormal {Φ : Matrix m n 𝕜} {J : Finset n}
    (hnorm : ∀ i ∈ J, ‖colEuclideanVec Φ i‖ = 1)
    (horth : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ⟪colEuclideanVec Φ i, colEuclideanVec Φ j⟫_𝕜 = 0) :
    IsSubsetRIP Φ J 0 := by
  refine ⟨le_rfl, fun v hv ↦ ?_⟩
  rw [colEuclideanLin_eq_sum_of_support hv]
  have hsq : ‖∑ j ∈ J, v j • colEuclideanVec Φ j‖ ^ 2 = ∑ j ∈ J, ‖v j‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right]
    have hterm : ∀ i ∈ J, ∑ j ∈ J, starRingEnd 𝕜 (v i) * (v j *
        ⟪colEuclideanVec Φ i, colEuclideanVec Φ j⟫_𝕜) = ((‖v i‖ ^ 2 : ℝ) : 𝕜) := fun i hi ↦ by
      rw [Finset.sum_eq_single i (fun j hj hij ↦ by simp [horth i hi j hj hij.symm])
        (fun hni ↦ absurd hi hni), inner_self_eq_norm_sq_to_K, hnorm i hi]
      simp [RCLike.conj_mul]
    rw [Finset.sum_congr rfl hterm, ← map_sum, RCLike.ofReal_re]
  rw [hsq]
  norm_num

end SubsetRIP

section ColumnSpanSubmodule

variable {m n 𝕜 : Type*} [RCLike 𝕜]

/-- The `𝕜`-linear span of columns `colEuclideanVec Φ j` (`j ∈ J`) in `EuclideanSpace 𝕜 m`. -/
def colSpanSubmodule (Φ : Matrix m n 𝕜) (J : Finset n) : Submodule 𝕜 (EuclideanSpace 𝕜 m) :=
  Submodule.span 𝕜 ((fun j ↦ colEuclideanVec Φ j) '' (J : Set n))

/-- Definitional unfolding of `PaperLib.Matrix.colSpanSubmodule`. -/
theorem colSpanSubmodule_def (Φ : Matrix m n 𝕜) (J : Finset n) :
    colSpanSubmodule Φ J =
      Submodule.span 𝕜 ((fun j ↦ colEuclideanVec Φ j) '' (J : Set n)) := by rfl

/-- Each column indexed by `j ∈ J` lies in `colSpanSubmodule Φ J`. -/
theorem colEuclideanVec_mem_colSpanSubmodule (Φ : Matrix m n 𝕜) {J : Finset n} {j : n}
    (hj : j ∈ J) : colEuclideanVec Φ j ∈ colSpanSubmodule Φ J :=
  Submodule.subset_span ⟨j, hj, rfl⟩

/-- Any synthesis vector `colEuclideanLin Φ v` supported on `J` lies in `colSpanSubmodule Φ J`. -/
theorem colEuclideanLin_mem_colSpanSubmodule [Fintype n] (Φ : Matrix m n 𝕜) {J : Finset n}
    {v : n → 𝕜} (hv : ∀ j, j ∉ J → v j = 0) :
    colEuclideanLin Φ v ∈ colSpanSubmodule Φ J := by
  rw [colEuclideanLin_eq_sum_of_support hv]
  exact Submodule.sum_mem _ fun _ hj ↦ Submodule.smul_mem _ _
    (colEuclideanVec_mem_colSpanSubmodule Φ hj)

/-- Characterization of `colSpanSubmodule Φ J` by `J`-supported coefficient vectors. -/
theorem mem_colSpanSubmodule_iff [Fintype n] (Φ : Matrix m n 𝕜) (J : Finset n)
    (x : EuclideanSpace 𝕜 m) : x ∈ colSpanSubmodule Φ J ↔
      ∃ v : n → 𝕜, (∀ j, j ∉ J → v j = 0) ∧ x = colEuclideanLin Φ v := by
  classical
  refine ⟨fun hx ↦ ?_, fun ⟨v, hv, hx⟩ ↦ hx ▸ colEuclideanLin_mem_colSpanSubmodule Φ hv⟩
  rw [colSpanSubmodule_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    rcases hy with ⟨j, hj, rfl⟩
    exact ⟨Pi.single j 1, fun i hi ↦
      Pi.single_eq_of_ne (fun hij ↦ hi (by subst hij; exact hj)) 1, by simp⟩
  | zero => exact ⟨0, fun _ _ ↦ rfl, by simp⟩
  | add _ _ _ _ hy hz =>
    rcases hy, hz with ⟨⟨u, hu, rfl⟩, ⟨w, hw, rfl⟩⟩
    exact ⟨u + w, fun j hj ↦ by simp [hu j hj, hw j hj], by rw [map_add]⟩
  | smul c _ _ hy =>
    rcases hy with ⟨u, hu, rfl⟩
    exact ⟨c • u, fun j hj ↦ by simp [hu j hj], by rw [map_smul]⟩

/-- Monotonicity of `colSpanSubmodule Φ` under subset inclusion `J₁ ⊆ J₂`. -/
@[gcongr] theorem colSpanSubmodule_mono (Φ : Matrix m n 𝕜) {J₁ J₂ : Finset n} (hJ : J₁ ⊆ J₂) :
    colSpanSubmodule Φ J₁ ≤ colSpanSubmodule Φ J₂ :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hJ))

end ColumnSpanSubmodule

section ColumnSpanProjections

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]

/-- Characterization of `(colSpanSubmodule Φ J)ᗮ` by orthogonality to the `J`-columns. -/
theorem mem_orthogonal_colSpanSubmodule_iff (Φ : Matrix m n 𝕜) (J : Finset n)
    (x : EuclideanSpace 𝕜 m) :
    x ∈ (colSpanSubmodule Φ J)ᗮ ↔ ∀ j ∈ J, ⟪colEuclideanVec Φ j, x⟫_𝕜 = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h j hj ↦ h _ (colEuclideanVec_mem_colSpanSubmodule Φ hj), fun h u hu ↦ ?_⟩
  rw [colSpanSubmodule_def] at hu
  induction hu using Submodule.span_induction with
  | mem _ hy => rcases hy with ⟨j, hj, rfl⟩; exact h j hj
  | zero => simp
  | add _ _ _ _ hy hz => simp [inner_add_left, hy, hz]
  | smul _ _ _ hy => simp [inner_smul_left, hy]

/-- Every finite-column span `colSpanSubmodule Φ J` admits an orthogonal projection. -/
theorem hasOrthogonalProjection_colSpanSubmodule (Φ : Matrix m n 𝕜) (J : Finset n) :
    (colSpanSubmodule Φ J).HasOrthogonalProjection := by
  have := FiniteDimensional.completeSpace 𝕜 (colSpanSubmodule Φ J)
  infer_instance

/-- Orthogonal projection onto `colSpanSubmodule Φ J`. -/
noncomputable def colSpanProj (Φ : Matrix m n 𝕜) (J : Finset n) :
    EuclideanSpace 𝕜 m →L[𝕜] EuclideanSpace 𝕜 m :=
  have := hasOrthogonalProjection_colSpanSubmodule Φ J
  (colSpanSubmodule Φ J).starProjection

/-- Definitional unfolding of `PaperLib.Matrix.colSpanProj`. -/
theorem colSpanProj_def (Φ : Matrix m n 𝕜) (J : Finset n) :
    colSpanProj Φ J = @Submodule.starProjection 𝕜 (EuclideanSpace 𝕜 m) _ _ _
      (colSpanSubmodule Φ J) (hasOrthogonalProjection_colSpanSubmodule Φ J) := by rfl

/-- Orthogonal projection onto `(colSpanSubmodule Φ J)ᗮ`. -/
noncomputable def colSpanOrthProj (Φ : Matrix m n 𝕜) (J : Finset n) :
    EuclideanSpace 𝕜 m →L[𝕜] EuclideanSpace 𝕜 m :=
  have := hasOrthogonalProjection_colSpanSubmodule Φ J
  (colSpanSubmodule Φ J)ᗮ.starProjection

/-- Definitional unfolding of `PaperLib.Matrix.colSpanOrthProj`. -/
theorem colSpanOrthProj_def (Φ : Matrix m n 𝕜) (J : Finset n) :
    colSpanOrthProj Φ J = @Submodule.starProjection 𝕜 (EuclideanSpace 𝕜 m) _ _ _
      (colSpanSubmodule Φ J)ᗮ (@Submodule.instHasOrthogonalProjectionOrthogonal 𝕜 _ _ _ _
        (colSpanSubmodule Φ J) (hasOrthogonalProjection_colSpanSubmodule Φ J)) := by rfl

/-- Images of `colSpanProj Φ J` belong to `colSpanSubmodule Φ J`. -/
theorem colSpanProj_apply_mem (Φ : Matrix m n 𝕜) (J : Finset n) (x : EuclideanSpace 𝕜 m) :
    colSpanProj Φ J x ∈ colSpanSubmodule Φ J := by
  have := hasOrthogonalProjection_colSpanSubmodule Φ J
  simp [colSpanProj_def]

/-- Images of `colSpanOrthProj Φ J` belong to `(colSpanSubmodule Φ J)ᗮ`. -/
theorem colSpanOrthProj_apply_mem (Φ : Matrix m n 𝕜) (J : Finset n) (x : EuclideanSpace 𝕜 m) :
    colSpanOrthProj Φ J x ∈ (colSpanSubmodule Φ J)ᗮ := by
  have := hasOrthogonalProjection_colSpanSubmodule Φ J
  simp [colSpanOrthProj_def]

/-- Orthogonal decomposition `colSpanProj Φ J x + colSpanOrthProj Φ J x = x`. -/
theorem colSpanProj_add_colSpanOrthProj (Φ : Matrix m n 𝕜) (J : Finset n)
    (x : EuclideanSpace 𝕜 m) : colSpanProj Φ J x + colSpanOrthProj Φ J x = x := by
  have := hasOrthogonalProjection_colSpanSubmodule Φ J
  simp [colSpanProj_def, colSpanOrthProj_def]

/-- Pythagorean identity `‖x‖² = ‖colSpanProj Φ J x‖² + ‖colSpanOrthProj Φ J x‖²`. -/
theorem norm_sq_eq_norm_colSpanProj_sq_add_colSpanOrthProj_sq (Φ : Matrix m n 𝕜) (J : Finset n)
    (x : EuclideanSpace 𝕜 m) :
    ‖x‖ ^ 2 = ‖colSpanProj Φ J x‖ ^ 2 + ‖colSpanOrthProj Φ J x‖ ^ 2 := by
  have := hasOrthogonalProjection_colSpanSubmodule Φ J
  simpa [colSpanProj_def, colSpanOrthProj_def]
    using (colSpanSubmodule Φ J).norm_sq_eq_add_norm_sq_starProjection x

/-- `colSpanOrthProj Φ J` is a symmetric linear projection. -/
theorem isSymmetricProjection_colSpanOrthProj (Φ : Matrix m n 𝕜) (J : Finset n) :
    (colSpanOrthProj Φ J : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m).IsSymmetricProjection := by
  have := hasOrthogonalProjection_colSpanSubmodule Φ J
  simp [colSpanOrthProj_def]

/-- Self-adjointness of `colSpanProj Φ J` in the inner product. -/
theorem inner_colSpanProj_left (Φ : Matrix m n 𝕜) (J : Finset n) (x y : EuclideanSpace 𝕜 m) :
    ⟪colSpanProj Φ J x, y⟫_𝕜 = ⟪x, colSpanProj Φ J y⟫_𝕜 := by
  have := hasOrthogonalProjection_colSpanSubmodule Φ J
  simpa [colSpanProj_def] using (colSpanSubmodule Φ J).inner_starProjection_left_eq_right x y

/-- Self-adjointness of `colSpanOrthProj Φ J` in the inner product. -/
theorem inner_colSpanOrthProj_left (Φ : Matrix m n 𝕜) (J : Finset n) (x y : EuclideanSpace 𝕜 m) :
    ⟪colSpanOrthProj Φ J x, y⟫_𝕜 = ⟪x, colSpanOrthProj Φ J y⟫_𝕜 := by
  have := hasOrthogonalProjection_colSpanSubmodule Φ J
  simpa [colSpanOrthProj_def] using (colSpanSubmodule Φ J)ᗮ.inner_starProjection_left_eq_right x y

/-- Idempotence of `colSpanProj Φ J`. -/
theorem colSpanProj_idempotent (Φ : Matrix m n 𝕜) (J : Finset n) (x : EuclideanSpace 𝕜 m) :
    colSpanProj Φ J (colSpanProj Φ J x) = colSpanProj Φ J x := by
  have := hasOrthogonalProjection_colSpanSubmodule Φ J
  simpa [colSpanProj_def] using
    (colSpanSubmodule Φ J).starProjection_eq_self_iff.mpr (colSpanProj_apply_mem Φ J x)

/-- Idempotence of `colSpanOrthProj Φ J`. -/
theorem colSpanOrthProj_idempotent (Φ : Matrix m n 𝕜) (J : Finset n) (x : EuclideanSpace 𝕜 m) :
    colSpanOrthProj Φ J (colSpanOrthProj Φ J x) = colSpanOrthProj Φ J x := by
  have := hasOrthogonalProjection_colSpanSubmodule Φ J
  simpa [colSpanOrthProj_def] using
    (colSpanSubmodule Φ J)ᗮ.starProjection_eq_self_iff.mpr (colSpanOrthProj_apply_mem Φ J x)

/-- Inner product `⟪x, colSpanOrthProj Φ J x⟫_𝕜` equals `‖colSpanOrthProj Φ J x‖²`. -/
theorem inner_colSpanOrthProj_self (Φ : Matrix m n 𝕜) (J : Finset n) (x : EuclideanSpace 𝕜 m) :
    ⟪x, colSpanOrthProj Φ J x⟫_𝕜 = ((‖colSpanOrthProj Φ J x‖ ^ 2 : ℝ) : 𝕜) := by
  rw [← colSpanOrthProj_idempotent Φ J x, ← inner_colSpanOrthProj_left Φ J x _,
    colSpanOrthProj_idempotent, inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), RCLike.ofReal_pow]

private lemma colSpanOrthProj_self_ratio {Φ : Matrix m n 𝕜} {J : Finset n} {k : n}
    (hq : colSpanOrthProj Φ J (colEuclideanVec Φ k) ≠ 0) :
    ‖⟪colEuclideanVec Φ k, colSpanOrthProj Φ J (colEuclideanVec Φ k)⟫_𝕜‖ /
        (‖colEuclideanVec Φ k‖ * ‖colSpanOrthProj Φ J (colEuclideanVec Φ k)‖) =
      ‖colSpanOrthProj Φ J (colEuclideanVec Φ k)‖ / ‖colEuclideanVec Φ k‖ := by
  rw [inner_colSpanOrthProj_self, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _), sq,
    mul_comm ‖colEuclideanVec Φ k‖, mul_div_mul_left _ _ (norm_pos_iff.mpr hq).ne']

private lemma sum_div_unit_mul_sq {Φ : Matrix m n 𝕜} {R Λ : Finset n} (hR : R ⊆ Λ)
    (hunit : ∀ j ∈ Λ, ‖colEuclideanVec Φ j‖ = 1) (q : EuclideanSpace 𝕜 m) (r : ℝ) :
    ∑ i ∈ R, ‖⟪colEuclideanVec Φ i, q⟫_𝕜‖ ^ 2 / (‖colEuclideanVec Φ i‖ * r) ^ 2 =
      (∑ i ∈ R, ‖⟪colEuclideanVec Φ i, q⟫_𝕜‖ ^ 2) / r ^ 2 := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hunit i (hR hi), one_mul]

end ColumnSpanProjections

section MainBounds

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Projection energy bound `‖P_J φ_k‖² ≤ (μ₂(J)² / (1 - δ)) ‖φ_k‖²`. -/
theorem norm_colSpanProj_colEuclideanVec_sq_le {Φ : Matrix m n 𝕜} {J : Finset n} {δ : ℝ}
    (hunit : ∀ j ∈ J, ‖colEuclideanVec Φ j‖ ≤ 1) (hrip : IsSubsetRIP Φ J δ) (hδ : δ < 1)
    {k : n} (hk : k ∉ J) :
    ‖colSpanProj Φ J (colEuclideanVec Φ k)‖ ^ 2 ≤
      (babelCoherence Φ J ^ 2 / (1 - δ)) * ‖colEuclideanVec Φ k‖ ^ 2 := by
  -- Step 1: represent `P_J φ_k` on `J` and express `‖p‖²` via `⟪φ_k, p⟫`.
  set p := colSpanProj Φ J (colEuclideanVec Φ k)
  obtain ⟨c, hc_supp, hp_eq⟩ := (mem_colSpanSubmodule_iff Φ J p).mp (colSpanProj_apply_mem Φ J _)
  have hinner : ⟪colEuclideanVec Φ k, p⟫_𝕜 = ((‖p‖ ^ 2 : ℝ) : 𝕜) := by
    dsimp only [p]
    rw [← colSpanProj_idempotent Φ J _, ← inner_colSpanProj_left Φ J _ _,
      colSpanProj_idempotent, inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), RCLike.ofReal_pow]
  -- Step 2: apply Cauchy–Schwarz and bound the coefficient and correlation sums.
  have hnorm_le : ‖p‖ ^ 2 ≤ ∑ j ∈ J, ‖c j‖ * ‖⟪colEuclideanVec Φ k, colEuclideanVec Φ j⟫_𝕜‖ := by
    rw [← abs_of_nonneg (sq_nonneg ‖p‖), ← RCLike.norm_ofReal (K := 𝕜), ← hinner, hp_eq,
      colEuclideanLin_eq_sum_of_support hc_supp, inner_sum]
    simp_rw [inner_smul_right]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
  have hs : ∑ j ∈ J, ‖⟪colEuclideanVec Φ k, colEuclideanVec Φ j⟫_𝕜‖ ^ 2 ≤
      ∑ j ∈ J, (colCorrelation Φ j k * ‖colEuclideanVec Φ k‖) ^ 2 :=
    Finset.sum_le_sum fun j hj ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_colEuclideanVec_le (hunit j hj)) 2
  simp_rw [mul_pow, ← Finset.sum_mul] at hs
  have hrip_c : ∑ j ∈ J, ‖c j‖ ^ 2 ≤ ‖p‖ ^ 2 / (1 - δ) :=
    (le_div_iff₀ (sub_pos.mpr hδ)).mpr (by rw [mul_comm, hp_eq]; exact hrip.lower_bound hc_supp)
  -- Step 3: combine the two bounds and cancel `‖p‖²` when `‖p‖ > 0`.
  have hmul := ((pow_le_pow_left₀ (sq_nonneg _) hnorm_le 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq J (fun j ↦ ‖c j‖) _)).trans (mul_le_mul hrip_c
      (hs.trans (mul_le_mul_of_nonneg_right (sum_colCorrelation_sq_le_babelCoherence_sq hk)
        (sq_nonneg _)))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (div_nonneg (sq_nonneg _) (sub_pos.mpr hδ).le))
  exact (eq_or_lt_of_le (sq_nonneg ‖p‖)).elim (fun h ↦ by rw [← h]; positivity) fun h ↦
    le_of_mul_le_mul_left (by convert hmul using 1 <;> ring) h

/-- Squared self-correlation lower bound for `colSpanOrthProj Φ J`. -/
theorem colCorrelation_colSpanOrthProj_self_sq_ge {Φ : Matrix m n 𝕜} {J : Finset n} {δ : ℝ}
    (hunit : ∀ j ∈ J, ‖colEuclideanVec Φ j‖ ≤ 1) (hrip : IsSubsetRIP Φ J δ) (hδ : δ < 1)
    {k : n} (hk : k ∉ J) (hk0 : colEuclideanVec Φ k ≠ 0) :
    1 - babelCoherence Φ J ^ 2 / (1 - δ) ≤
      (‖⟪colEuclideanVec Φ k, colSpanOrthProj Φ J (colEuclideanVec Φ k)⟫_𝕜‖ /
        (‖colEuclideanVec Φ k‖ * ‖colSpanOrthProj Φ J (colEuclideanVec Φ k)‖)) ^ 2 := by
  have hproj := norm_colSpanProj_colEuclideanVec_sq_le hunit hrip hδ hk
  have hpyth := norm_sq_eq_norm_colSpanProj_sq_add_colSpanOrthProj_sq Φ J (colEuclideanVec Φ k)
  have hk_pos : 0 < ‖colEuclideanVec Φ k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk0)
  by_cases hq : colSpanOrthProj Φ J (colEuclideanVec Φ k) = 0
  · rw [hq, norm_zero, zero_pow two_ne_zero, add_zero] at hpyth
    simpa [hq] using sub_nonpos.mpr (le_of_mul_le_mul_right (by simpa using hpyth ▸ hproj) hk_pos)
  · rw [colSpanOrthProj_self_ratio hq, div_pow]
    exact (le_div_iff₀ hk_pos).mpr (by linarith)

/-- Square-root self-correlation lower bound for `colSpanOrthProj Φ J`. -/
theorem sqrt_le_colCorrelation_colSpanOrthProj_self {Φ : Matrix m n 𝕜} {J : Finset n} {δ : ℝ}
    (hunit : ∀ j ∈ J, ‖colEuclideanVec Φ j‖ ≤ 1) (hrip : IsSubsetRIP Φ J δ) (hδ : δ < 1)
    {k : n} (hk : k ∉ J) (hk0 : colEuclideanVec Φ k ≠ 0) :
    Real.sqrt (1 - babelCoherence Φ J ^ 2 / (1 - δ)) ≤
      ‖⟪colEuclideanVec Φ k, colSpanOrthProj Φ J (colEuclideanVec Φ k)⟫_𝕜‖ /
        (‖colEuclideanVec Φ k‖ * ‖colSpanOrthProj Φ J (colEuclideanVec Φ k)‖) :=
  Real.sqrt_le_left (by positivity) |>.mpr
    (colCorrelation_colSpanOrthProj_self_sq_ge hunit hrip hδ hk hk0)

/-- Self-correlation lower bound `1 - μ₂(J)² / (1 - δ) ≤ corr(φ_k, Q_J φ_k)`. -/
theorem colCorrelation_colSpanOrthProj_self_ge {Φ : Matrix m n 𝕜} {J : Finset n} {δ : ℝ}
    (hunit : ∀ j ∈ J, ‖colEuclideanVec Φ j‖ ≤ 1) (hrip : IsSubsetRIP Φ J δ) (hδ : δ < 1)
    {k : n} (hk : k ∉ J) (hk0 : colEuclideanVec Φ k ≠ 0) :
    1 - babelCoherence Φ J ^ 2 / (1 - δ) ≤
      ‖⟪colEuclideanVec Φ k, colSpanOrthProj Φ J (colEuclideanVec Φ k)⟫_𝕜‖ /
        (‖colEuclideanVec Φ k‖ * ‖colSpanOrthProj Φ J (colEuclideanVec Φ k)‖) :=
  (colCorrelation_colSpanOrthProj_self_sq_ge hunit hrip hδ hk hk0).trans <| by
    have hle : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → r ^ 2 ≤ r := fun _ _ _ ↦ by nlinarith
    exact hle _ (by positivity) (div_le_one_of_le₀ (norm_inner_le_norm _ _) (by positivity))

/-- Nonvanishing of `Q_J φ_k` when `φ_k ≠ 0` and `μ₂(J)² / (1 - δ) < 1`. -/
theorem colSpanOrthProj_colEuclideanVec_ne_zero {Φ : Matrix m n 𝕜} {J : Finset n} {δ : ℝ}
    (hunit : ∀ j ∈ J, ‖colEuclideanVec Φ j‖ ≤ 1) (hrip : IsSubsetRIP Φ J δ) (hδ : δ < 1)
    (hmu : babelCoherence Φ J ^ 2 / (1 - δ) < 1) {k : n} (hk : k ∉ J)
    (hk0 : colEuclideanVec Φ k ≠ 0) : colSpanOrthProj Φ J (colEuclideanVec Φ k) ≠ 0 := by
  intro hq
  have h := colCorrelation_colSpanOrthProj_self_sq_ge hunit hrip hδ hk hk0
  simp [hq] at h
  linarith

/-- Unnormalized cross-correlation bound between `Λ \ J` and the orthogonal residual `Q_J φ_k`. -/
theorem sum_inner_colSpanOrthProj_sq_le_mul_norm_sq [DecidableEq n] {Φ : Matrix m n 𝕜}
    {J Λ : Finset n} {δJ δRem : ℝ} (hJΛ : J ⊆ Λ)
    (hunit : ∀ j ∈ Λ, ‖colEuclideanVec Φ j‖ ≤ 1) (hripJ : IsSubsetRIP Φ J δJ) (hδJ : δJ < 1)
    (hripRem : IsSubsetRIP Φ (Λ \ J) δRem) {k : n} (hk : k ∉ Λ) :
    ∑ i ∈ Λ \ J, ‖⟪colEuclideanVec Φ i, colSpanOrthProj Φ J (colEuclideanVec Φ k)⟫_𝕜‖ ^ 2 ≤
      (babelCoherence Φ (Λ \ J) + Real.sqrt ((1 + δRem) / (1 - δJ)) * babelCoherence Φ J) ^ 2 *
        ‖colEuclideanVec Φ k‖ ^ 2 := by
  -- Step 1: decompose `(⟪φ_i, Q_J φ_k⟫)_{i ∈ R}` as `u₁ - u₂` with `Q_J φ_k = φ_k - P_J φ_k`.
  set R : Finset n := Λ \ J
  set p := colSpanProj Φ J (colEuclideanVec Φ k)
  let w : n → 𝕜 := fun i ↦ if i ∈ R then ⟪colEuclideanVec Φ i, p⟫_𝕜 else 0
  let u₁ : EuclideanSpace 𝕜 n :=
    WithLp.toLp 2 fun i ↦ if i ∈ R then ⟪colEuclideanVec Φ i, colEuclideanVec Φ k⟫_𝕜 else 0
  let u₂ : EuclideanSpace 𝕜 n := WithLp.toLp 2 w
  have hu_diff : ‖u₁ - u₂‖ ^ 2 = ∑ i ∈ R,
      ‖⟪colEuclideanVec Φ i, colSpanOrthProj Φ J (colEuclideanVec Φ k)⟫_𝕜‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_subset (Finset.subset_univ R) fun i _ hi ↦ by
      simp [u₁, u₂, w, hi]]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp [p, u₁, u₂, w, hi, eq_sub_of_add_eq' (colSpanProj_add_colSpanOrthProj Φ J _),
        inner_sub_right]
  -- Step 2: bound `‖u₁‖` by `μ₂(R) ‖φ_k‖`.
  have hu₁_bd : ‖u₁‖ ≤ babelCoherence Φ R * ‖colEuclideanVec Φ k‖ := by
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (babelCoherence_nonneg Φ R) (norm_nonneg _))).mp ?_
    have hs : ∑ i ∈ R, ‖u₁ i‖ ^ 2 ≤
        (∑ i ∈ R, colCorrelation Φ i k ^ 2) * ‖colEuclideanVec Φ k‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [show u₁ i = ⟪colEuclideanVec Φ i, colEuclideanVec Φ k⟫_𝕜 from by simp [u₁, hi],
        ← inner_conj_symm (colEuclideanVec Φ i), RCLike.norm_conj, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_inner_colEuclideanVec_le (hunit i (Finset.sdiff_subset hi))) 2
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_subset (Finset.subset_univ R) fun i _ hi ↦ by
      simp [u₁, hi], mul_pow]
    exact hs.trans (mul_le_mul_of_nonneg_right (sum_colCorrelation_sq_le_babelCoherence_sq
      fun h ↦ hk (Finset.sdiff_subset h)) (sq_nonneg _))
  -- Step 3: bound `‖u₂‖` via the RIP upper bound on `R` and the projection energy bound on `J`.
  have hu₂_bd : ‖u₂‖ ≤ Real.sqrt ((1 + δRem) / (1 - δJ)) * babelCoherence Φ J *
      ‖colEuclideanVec Φ k‖ := by
    have hw : ∀ i, i ∉ R → w i = 0 := fun i hi ↦ by simp [w, hi]
    have hu₂_sq : ‖u₂‖ ^ 2 = ∑ i ∈ R, ‖w i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_subset (Finset.subset_univ R) fun i _ hi ↦ by
        simp [u₂, w, hi]]
    have hinner_w : ⟪p, colEuclideanLin Φ w⟫_𝕜 = ((‖u₂‖ ^ 2 : ℝ) : 𝕜) := by
      rw [colEuclideanLin_eq_sum_of_support hw, inner_sum, hu₂_sq, RCLike.ofReal_sum]
      simp_rw [inner_smul_right]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [show w i = ⟪colEuclideanVec Φ i, p⟫_𝕜 from by simp [w, hi],
        ← inner_conj_symm p (colEuclideanVec Φ i), RCLike.mul_conj]
      push_cast
      simp
    have hu₂_le : ‖u₂‖ ^ 2 ≤ (1 + δRem) * ‖p‖ ^ 2 := by
      rcases eq_or_lt_of_le (sq_nonneg ‖u₂‖) with hu0 | hu_pos
      · rw [← hu0]; exact mul_nonneg (by linarith [hripRem.delta_nonneg]) (sq_nonneg _)
      have h1 := (pow_le_pow_left₀ (norm_nonneg _)
        (norm_inner_le_norm (𝕜 := 𝕜) p (colEuclideanLin Φ w)) 2).trans ((mul_pow _ _ _).trans_le
          (mul_le_mul_of_nonneg_left (hripRem.upper_bound hw) (sq_nonneg _)))
      rw [hinner_w, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _), ← hu₂_sq] at h1
      exact le_of_mul_le_mul_right (by convert h1 using 1 <;> ring) hu_pos
    refine (sq_le_sq₀ (norm_nonneg u₂) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (babelCoherence_nonneg Φ J)) (norm_nonneg _))).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (by linarith [hripRem.delta_nonneg])
      (sub_pos.mpr hδJ).le)]
    exact hu₂_le.trans ((mul_le_mul_of_nonneg_left (norm_colSpanProj_colEuclideanVec_sq_le
      (fun j hj ↦ hunit j (hJΛ hj)) hripJ hδJ (fun h ↦ hk (hJΛ h)))
      (by linarith [hripRem.delta_nonneg])).trans_eq (by ring))
  -- Step 4: combine via the triangle inequality `‖u₁ - u₂‖ ≤ ‖u₁‖ + ‖u₂‖`.
  rw [← hu_diff, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le u₁ u₂).trans ((add_le_add hu₁_bd hu₂_bd).trans_eq (by ring))) 2

/-- Repaired cross-correlation upper bound between `Λ \ J` and `Q_J φ_k` normalized by `‖φ_k‖`. -/
theorem sum_inner_colSpanOrthProj_sq_le [DecidableEq n] {Φ : Matrix m n 𝕜} {J Λ : Finset n}
    {δJ δRem : ℝ} (hJΛ : J ⊆ Λ) (hunit : ∀ j ∈ Λ, ‖colEuclideanVec Φ j‖ = 1)
    (hripJ : IsSubsetRIP Φ J δJ) (hδJ : δJ < 1) (hripRem : IsSubsetRIP Φ (Λ \ J) δRem)
    {k : n} (hk : k ∉ Λ) :
    ∑ i ∈ Λ \ J, ‖⟪colEuclideanVec Φ i, colSpanOrthProj Φ J (colEuclideanVec Φ k)⟫_𝕜‖ ^ 2 /
          (‖colEuclideanVec Φ i‖ * ‖colEuclideanVec Φ k‖) ^ 2 ≤
      (babelCoherence Φ (Λ \ J) + Real.sqrt ((1 + δRem) / (1 - δJ)) * babelCoherence Φ J) ^ 2 := by
  by_cases hk0 : colEuclideanVec Φ k = 0
  · simp [hk0, sq_nonneg]
  rw [sum_div_unit_mul_sq Finset.sdiff_subset hunit]
  exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hk0))).mpr
    (sum_inner_colSpanOrthProj_sq_le_mul_norm_sq hJΛ (fun j hj ↦ (hunit j hj).le)
      hripJ hδJ hripRem hk)

/-- Normalized cross-correlation upper bound dividing by `‖Q_J φ_k‖²` when
`μ₂(J)² / (1 - δ_J) < 1`. -/
theorem sum_inner_colSpanOrthProj_sq_div_norm_orthProj_le [DecidableEq n] {Φ : Matrix m n 𝕜}
    {J Λ : Finset n} {δJ δRem : ℝ} (hJΛ : J ⊆ Λ) (hunit : ∀ j ∈ Λ, ‖colEuclideanVec Φ j‖ = 1)
    (hripJ : IsSubsetRIP Φ J δJ) (hδJ : δJ < 1) (hripRem : IsSubsetRIP Φ (Λ \ J) δRem)
    (hmu : babelCoherence Φ J ^ 2 / (1 - δJ) < 1) {k : n} (hk : k ∉ Λ) :
    ∑ i ∈ Λ \ J, ‖⟪colEuclideanVec Φ i, colSpanOrthProj Φ J (colEuclideanVec Φ k)⟫_𝕜‖ ^ 2 /
          (‖colEuclideanVec Φ i‖ * ‖colSpanOrthProj Φ J (colEuclideanVec Φ k)‖) ^ 2 ≤
      (babelCoherence Φ (Λ \ J) + Real.sqrt ((1 + δRem) / (1 - δJ)) * babelCoherence Φ J) ^ 2 /
        (1 - babelCoherence Φ J ^ 2 / (1 - δJ)) := by
  have hden : 0 < 1 - babelCoherence Φ J ^ 2 / (1 - δJ) := sub_pos.mpr hmu
  by_cases hk0 : colEuclideanVec Φ k = 0
  · simp [hk0, div_nonneg (sq_nonneg _) hden.le]
  have hq_ne := colSpanOrthProj_colEuclideanVec_ne_zero (fun j hj ↦ (hunit j (hJΛ hj)).le)
    hripJ hδJ hmu (fun h ↦ hk (hJΛ h)) hk0
  have hself := colCorrelation_colSpanOrthProj_self_sq_ge (fun j hj ↦ (hunit j (hJΛ hj)).le)
    hripJ hδJ (fun h ↦ hk (hJΛ h)) hk0
  rw [colSpanOrthProj_self_ratio hq_ne, div_pow,
    le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hk0))] at hself
  have hsum := sum_inner_colSpanOrthProj_sq_le_mul_norm_sq hJΛ (fun j hj ↦ (hunit j hj).le)
    hripJ hδJ hripRem hk
  rw [sum_div_unit_mul_sq Finset.sdiff_subset hunit,
    div_le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hq_ne)) hden]
  have h1 := mul_le_mul_of_nonneg_right hsum hden.le
  rw [mul_right_comm, mul_assoc] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hself (sq_nonneg _))

end MainBounds

section Witnesses

/-- Concrete `3 × 3` real dictionary: `φ₀ = (1, 0, 0)`, `φ₁ = (3/5, 4/5, 0)`,
`φ₂ = (12/25, -9/25, 4/5)`. -/
noncomputable def babelPositiveWitnessMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  _root_.Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 3 / 5 | 0, 2 => 12 / 25
    | 1, 0 => 0 | 1, 1 => 4 / 5 | 1, 2 => -9 / 25
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 4 / 5

/-- Definitional unfolding of `PaperLib.Matrix.babelPositiveWitnessMatrix`. -/
theorem babelPositiveWitnessMatrix_def :
    babelPositiveWitnessMatrix = _root_.Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 3 / 5 | 0, 2 => 12 / 25
      | 1, 0 => 0 | 1, 1 => 4 / 5 | 1, 2 => -9 / 25
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 4 / 5 := by rfl

/-- Entry evaluation of `PaperLib.Matrix.babelPositiveWitnessMatrix`. -/
@[simp, grind =] theorem babelPositiveWitnessMatrix_apply (i j : Fin 3) :
    babelPositiveWitnessMatrix i j = match i, j with
      | 0, 0 => 1 | 0, 1 => 3 / 5 | 0, 2 => 12 / 25
      | 1, 0 => 0 | 1, 1 => 4 / 5 | 1, 2 => -9 / 25
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 4 / 5 := by rfl

/-- Concrete `3 × 3` real dictionary: `φ₀ = (1, 0, 0)`, `φ₁ = (0, 1, 0)`,
`φ₂ = (0, 3/5, 4/5)`. -/
noncomputable def babelSharpnessWitnessMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  _root_.Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 3 / 5
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 4 / 5

/-- Definitional unfolding of `PaperLib.Matrix.babelSharpnessWitnessMatrix`. -/
theorem babelSharpnessWitnessMatrix_def :
    babelSharpnessWitnessMatrix = _root_.Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 3 / 5
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 4 / 5 := by rfl

/-- Entry evaluation of `PaperLib.Matrix.babelSharpnessWitnessMatrix`. -/
@[simp, grind =] theorem babelSharpnessWitnessMatrix_apply (i j : Fin 3) :
    babelSharpnessWitnessMatrix i j = match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 3 / 5
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 4 / 5 := by rfl

private lemma colSpanOrthProj_eq_lin {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {Φ : Matrix m n 𝕜} {J : Finset n} {x : EuclideanSpace 𝕜 m} (c : n → 𝕜)
    (hc : ∀ j, j ∉ J → c j = 0)
    (hq : ∀ j ∈ J, ⟪colEuclideanVec Φ j, x - colEuclideanLin Φ c⟫_𝕜 = 0) :
    colSpanOrthProj Φ J x = x - colEuclideanLin Φ c :=
  have := hasOrthogonalProjection_colSpanSubmodule Φ J
  eq_sub_of_add_eq' ((by
    simpa [colSpanProj_def] using Submodule.eq_starProjection_of_mem_orthogonal'
      (colEuclideanLin_mem_colSpanSubmodule Φ hc)
      ((mem_orthogonal_colSpanSubmodule_iff Φ J _).mpr hq) (add_sub_cancel _ _).symm :
    colSpanProj Φ J x = colEuclideanLin Φ c) ▸ colSpanProj_add_colSpanOrthProj Φ J x)

private lemma fin3_inner (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

private lemma fin3_norm_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sq_abs]

private lemma fin3_norm_eq {v : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖v‖ ^ 2 = r ^ 2) : ‖v‖ = r := by nlinarith [norm_nonneg v]

private lemma babelPositiveWitness_col_norm (j : Fin 3) :
    ‖colEuclideanVec babelPositiveWitnessMatrix j‖ = 1 := fin3_norm_eq zero_le_one <| by
  rw [fin3_norm_sq]
  fin_cases j <;> simp <;> norm_num

private lemma babelSharpnessWitness_col_norm (j : Fin 3) :
    ‖colEuclideanVec babelSharpnessWitnessMatrix j‖ = 1 := fin3_norm_eq zero_le_one <| by
  rw [fin3_norm_sq]
  fin_cases j <;> simp
  norm_num

private lemma babelPositiveWitness_isSubsetRIP :
    IsSubsetRIP babelPositiveWitnessMatrix ({0, 1} : Finset (Fin 3)) (3 / 5) := by
  refine ⟨by norm_num, fun v hv ↦ ?_⟩
  have hnorm : ‖colEuclideanLin babelPositiveWitnessMatrix v‖ ^ 2 =
      v 0 ^ 2 + (6 / 5) * v 0 * v 1 + v 1 ^ 2 := by
    rw [fin3_norm_sq]
    simp [Fin.sum_univ_three, hv 2 (by decide)]
    ring
  rw [hnorm, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  simp only [Real.norm_eq_abs, sq_abs]
  exact ⟨by nlinarith [sq_nonneg (v 0 + v 1)], by nlinarith [sq_nonneg (v 0 - v 1)]⟩

private lemma babelPositiveWitness_babelCoherence :
    babelCoherence babelPositiveWitnessMatrix ({0, 1} : Finset (Fin 3)) = 12 / 25 := by
  have hsum2 : Real.sqrt (∑ i ∈ ({0, 1} : Finset (Fin 3)),
      colCorrelation babelPositiveWitnessMatrix i 2 ^ 2) = 12 / 25 := by
    rw [Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp_rw [colCorrelation_eq_norm_inner_of_norm_eq_one (babelPositiveWitness_col_norm _)
      (babelPositiveWitness_col_norm _), Real.norm_eq_abs, fin3_inner]
    simp
    norm_num
  refine le_antisymm ((babelCoherence_le_iff (by norm_num)).mpr fun k hk ↦ ?_)
    (hsum2 ▸ sqrt_sum_colCorrelation_sq_le_babelCoherence (by decide))
  fin_cases k <;> simp_all

/-- Non-vacuity example on `Fin 3` over `ℝ` with non-orthogonal columns (`δ = 3/5`,
`μ₂({0, 1}) = 12/25`), verifying strict self-correlation and cross-correlation inequalities. -/
theorem babelPositiveWitness_bounds :
    IsSubsetRIP babelPositiveWitnessMatrix ({0, 1} : Finset (Fin 3)) (3 / 5) ∧
    babelCoherence babelPositiveWitnessMatrix ({0, 1} : Finset (Fin 3)) = 12 / 25 ∧
    (53 / 125 : ℝ) < (‖⟪colEuclideanVec babelPositiveWitnessMatrix 2,
      colSpanOrthProj babelPositiveWitnessMatrix ({0, 1} : Finset (Fin 3))
        (colEuclideanVec babelPositiveWitnessMatrix 2)⟫_ℝ‖ /
      (‖colEuclideanVec babelPositiveWitnessMatrix 2‖ *
        ‖colSpanOrthProj babelPositiveWitnessMatrix
          ({0, 1} : Finset (Fin 3)) (colEuclideanVec babelPositiveWitnessMatrix 2)‖)) ^ 2 ∧
    0 < ∑ i ∈ ({0, 1} : Finset (Fin 3)) \ {0},
      ‖⟪colEuclideanVec babelPositiveWitnessMatrix i,
        colSpanOrthProj babelPositiveWitnessMatrix ({0} : Finset (Fin 3))
          (colEuclideanVec babelPositiveWitnessMatrix 2)⟫_ℝ‖ ^ 2 /
      (‖colEuclideanVec babelPositiveWitnessMatrix i‖ *
        ‖colSpanOrthProj babelPositiveWitnessMatrix
          ({0} : Finset (Fin 3)) (colEuclideanVec babelPositiveWitnessMatrix 2)‖) ^ 2 := by
  let M := babelPositiveWitnessMatrix
  let q2 := colEuclideanVec M 2 - colEuclideanLin M ![(3 / 4 : ℝ), -9 / 20, 0]
  have hp2 : colSpanOrthProj M {0, 1} (colEuclideanVec M 2) = q2 := colSpanOrthProj_eq_lin _
    (fun j hj ↦ by fin_cases j <;> simp_all) fun j hj ↦ by
      rw [fin3_inner]
      fin_cases j <;> simp [M, Fin.sum_univ_three] at hj ⊢ <;> norm_num
  let q0 := colEuclideanVec M 2 - colEuclideanLin M ![(12 / 25 : ℝ), 0, 0]
  have hp0 : colSpanOrthProj M {0} (colEuclideanVec M 2) = q0 := colSpanOrthProj_eq_lin _
    (fun j hj ↦ by fin_cases j <;> simp_all) fun j hj ↦ by
      rw [Finset.mem_singleton.mp hj, fin3_inner]
      simp [M, Fin.sum_univ_three]
  have hq2_n : ‖q2‖ = 4 / 5 := fin3_norm_eq (by norm_num) <| by
    rw [fin3_norm_sq]; simp [q2, M, Fin.sum_univ_three]; norm_num
  have hq0_sq : ‖q0‖ ^ 2 = 481 / 625 := by
    rw [fin3_norm_sq]; simp [q0, M, Fin.sum_univ_three]; norm_num
  refine ⟨babelPositiveWitness_isSubsetRIP, babelPositiveWitness_babelCoherence, ?_, ?_⟩
  · dsimp only [M] at hp2
    rw [hp2, babelPositiveWitness_col_norm 2, hq2_n,
      show ⟪colEuclideanVec babelPositiveWitnessMatrix 2, q2⟫_ℝ = 16 / 25 from by
        rw [fin3_inner]; simp [q2, M, Fin.sum_univ_three]; norm_num]
    norm_num
  · dsimp only [M] at hp0
    rw [show ({0, 1} : Finset (Fin 3)) \ {0} = {1} by decide, Finset.sum_singleton, hp0,
      babelPositiveWitness_col_norm 1, one_mul, hq0_sq,
      show ⟪colEuclideanVec babelPositiveWitnessMatrix 1, q0⟫_ℝ = -36 / 125 from by
        rw [fin3_inner]; simp [q0, M, Fin.sum_univ_three]; norm_num]
    norm_num

/-- Sharpness example on `Fin 3` over `ℝ`: with orthonormal `Λ = {0, 1}` and `J = {0}`,
`δ_Λ = δ_J = δ_Rem = 0` and `μ₂(J) = 0`, yet `∑ i ∈ Λ \ J, corr(φ_i, Q_J φ_2)² = 9/25 > 0`
attaining equality in `sum_inner_colSpanOrthProj_sq_div_norm_orthProj_le`. -/
theorem babelSharpnessWitness_bounds :
    IsSubsetRIP babelSharpnessWitnessMatrix ({0, 1} : Finset (Fin 3)) 0 ∧
    IsSubsetRIP babelSharpnessWitnessMatrix ({0} : Finset (Fin 3)) 0 ∧
    IsSubsetRIP babelSharpnessWitnessMatrix (({0, 1} : Finset (Fin 3)) \ {0}) 0 ∧
    babelCoherence babelSharpnessWitnessMatrix ({0} : Finset (Fin 3)) = 0 ∧
    babelCoherence babelSharpnessWitnessMatrix (({0, 1} : Finset (Fin 3)) \ {0}) = 3 / 5 ∧
    babelCoherence babelSharpnessWitnessMatrix ({0} : Finset (Fin 3)) / (1 - 0) <
      ∑ i ∈ ({0, 1} : Finset (Fin 3)) \ {0},
        ‖⟪colEuclideanVec babelSharpnessWitnessMatrix i,
          colSpanOrthProj babelSharpnessWitnessMatrix ({0} : Finset (Fin 3))
            (colEuclideanVec babelSharpnessWitnessMatrix 2)⟫_ℝ‖ ^ 2 /
        (‖colEuclideanVec babelSharpnessWitnessMatrix i‖ *
          ‖colSpanOrthProj babelSharpnessWitnessMatrix ({0} : Finset (Fin 3))
            (colEuclideanVec babelSharpnessWitnessMatrix 2)‖) ^ 2 ∧
    ∑ i ∈ ({0, 1} : Finset (Fin 3)) \ {0},
        ‖⟪colEuclideanVec babelSharpnessWitnessMatrix i,
          colSpanOrthProj babelSharpnessWitnessMatrix ({0} : Finset (Fin 3))
            (colEuclideanVec babelSharpnessWitnessMatrix 2)⟫_ℝ‖ ^ 2 /
        (‖colEuclideanVec babelSharpnessWitnessMatrix i‖ *
          ‖colSpanOrthProj babelSharpnessWitnessMatrix ({0} : Finset (Fin 3))
            (colEuclideanVec babelSharpnessWitnessMatrix 2)‖) ^ 2 =
      (babelCoherence babelSharpnessWitnessMatrix (({0, 1} : Finset (Fin 3)) \ {0}) +
        Real.sqrt ((1 + 0) / (1 - 0)) *
          babelCoherence babelSharpnessWitnessMatrix ({0} : Finset (Fin 3))) ^ 2 /
        (1 - babelCoherence babelSharpnessWitnessMatrix ({0} : Finset (Fin 3)) ^ 2 /
          (1 - 0)) := by
  let M := babelSharpnessWitnessMatrix
  have hripΛ : IsSubsetRIP M ({0, 1} : Finset (Fin 3)) 0 :=
    isSubsetRIP_of_orthonormal (fun i _ ↦ babelSharpnessWitness_col_norm i) fun i _ j _ hij ↦ by
      rw [fin3_inner]
      fin_cases i <;> fin_cases j <;> simp_all [M]
  have hsdiff : ({0, 1} : Finset (Fin 3)) \ {0} = {1} := by decide
  have hinner (i j : Fin 3) : ⟪colEuclideanVec M i, colEuclideanVec M j⟫_ℝ = match i, j with
      | 0, 0 | 1, 1 | 2, 2 => 1 | 1, 2 | 2, 1 => 3 / 5 | _, _ => 0 := by
    rw [fin3_inner]
    fin_cases i <;> fin_cases j <;> simp [M]
    norm_num
  have hcorr (i j : Fin 3) : colCorrelation M i j =
      |⟪colEuclideanVec M i, colEuclideanVec M j⟫_ℝ| := by
    rw [colCorrelation_eq_norm_inner_of_norm_eq_one (babelSharpnessWitness_col_norm i)
      (babelSharpnessWitness_col_norm j), Real.norm_eq_abs]
  have hμJ : babelCoherence M ({0} : Finset (Fin 3)) = 0 :=
    le_antisymm ((babelCoherence_le_iff le_rfl).mpr fun k hk ↦ by
      fin_cases k <;> simp [hcorr, hinner] at hk ⊢) (babelCoherence_nonneg M _)
  have hμRem : babelCoherence M (({0, 1} : Finset (Fin 3)) \ {0}) = 3 / 5 := by
    rw [hsdiff]
    refine le_antisymm ((babelCoherence_le_iff (by norm_num)).mpr fun k hk ↦ ?_) ?_
    · fin_cases k
      · rw [Finset.sum_singleton, hcorr, hinner]; norm_num
      · exact absurd (by decide) hk
      · rw [Finset.sum_singleton, hcorr, hinner, Real.sqrt_le_left (by norm_num)]; norm_num
    · simpa [hcorr 1 2, hinner 1 2, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)] using
        sqrt_sum_colCorrelation_sq_le_babelCoherence (A := M) (Λ := {1}) (k := 2) (by decide)
  have hproj : colSpanOrthProj M {0} (colEuclideanVec M 2) = colEuclideanVec M 2 := by
    have := hasOrthogonalProjection_colSpanSubmodule M {0}
    simpa [colSpanOrthProj_def] using (colSpanSubmodule M {0})ᗮ.starProjection_eq_self_iff.mpr
      ((mem_orthogonal_colSpanSubmodule_iff M _ _).mpr fun j hj ↦
        (Finset.mem_singleton.mp hj).symm ▸ hinner 0 2)
  have hlhs : ∑ i ∈ ({0, 1} : Finset (Fin 3)) \ {0},
      ‖⟪colEuclideanVec M i, colSpanOrthProj M ({0} : Finset (Fin 3))
        (colEuclideanVec M 2)⟫_ℝ‖ ^ 2 /
      (‖colEuclideanVec M i‖ * ‖colSpanOrthProj M ({0} : Finset (Fin 3))
        (colEuclideanVec M 2)‖) ^ 2 = 9 / 25 := by
    rw [hsdiff, Finset.sum_singleton, hproj, babelSharpnessWitness_col_norm 1,
      babelSharpnessWitness_col_norm 2, hinner 1 2]
    norm_num
  refine ⟨hripΛ, hripΛ.mono (by decide) le_rfl, hripΛ.mono (by decide) le_rfl, hμJ, hμRem, ?_, ?_⟩
  · dsimp only [M] at hlhs hμJ; rw [hlhs, hμJ]; norm_num
  · dsimp only [M] at hlhs hμJ hμRem; rw [hlhs, hμJ, hμRem]; norm_num

end Witnesses

end PaperLib.Matrix
