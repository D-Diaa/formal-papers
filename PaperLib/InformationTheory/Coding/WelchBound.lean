module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Welch Bound for Complex Unit-Norm Codebooks

This module develops the Welch lower bound on the maximum off-diagonal cross-correlation magnitude
of finite complex unit-norm codebooks in $\mathbb{C}^K$, its complete equality characterization
via equiangular tight frames, concrete simplex witnesses, and asymptotic optimality for sequences
of codebooks:

1. **Complex unit-norm codebooks and cross-correlation**:
   `InformationTheory.ComplexCodebook` (families of $N$ unit vectors in
   `EuclideanSpace ℂ (Fin K)`), the pairwise Hermitian inner product
   `InformationTheory.codebookInner`, and the maximum off-diagonal cross-correlation magnitude
   `InformationTheory.maxCrossCorrelation` with subcodebook monotonicity
   `InformationTheory.maxCrossCorrelation_subcodebook_le`.
2. **Gram/frame duality and the Welch lower bound**:
   the Welch bound `InformationTheory.welchBound`
   ($\sqrt{(N - K)/((N - 1) K)}$), the Gram/frame Frobenius trace identity
   `InformationTheory.sum_norm_codebookInner_sq_eq`, the first Welch sum-of-squares inequality
   `InformationTheory.sq_card_le_dim_mul_sum_norm_codebookInner_sq`, and the Welch lower bound
   `InformationTheory.welchBound_le_maxCrossCorrelation` for $K < N$.
3. **Equality characterization (MWBE codebooks and equiangular tight frames)**:
   `InformationTheory.maxCrossCorrelation_eq_welchBound_iff` showing that equality holds in the
   Welch bound if and only if every pair of distinct codewords achieves cross-correlation magnitude
   `welchBound N K`, the Minimum Welch Bound Equality predicate `InformationTheory.IsMWBECodebook`,
   and the equivalence `InformationTheory.isMWBECodebook_iff_equiangular_tight_frame` with
   equiangular tight frames.
4. **Simplex witnesses and asymptotic optimality**:
   the regular complex simplex `InformationTheory.simplexThreeTwoCodebook` in $\mathbb{C}^2$
   attaining the Welch bound $1/2$, non-optimal and boundary sharpness witnesses
   (`InformationTheory.nonOptimalThreeTwoCodebook`, `InformationTheory.orthonormalTwoTwoCodebook`),
   the general $(K+1, K)$ harmonic simplex family `InformationTheory.harmonicSimplexCodebook`,
   and asymptotic Welch optimality `InformationTheory.IsAsymptoticallyOptimalCodebookFamily`.

## Main declarations

* `InformationTheory.ComplexCodebook`, `InformationTheory.one_le_dim_of_nonempty`: unit-norm
  complex codebook structure and non-emptiness dimension bound.
* `InformationTheory.codebookInner`, `InformationTheory.codebookInner_def`,
  `InformationTheory.codebookInner_self`, `InformationTheory.codebookInner_symm`,
  `InformationTheory.norm_codebookInner_eq_norm_inner`,
  `InformationTheory.norm_codebookInner_le_one`: pairwise codebook inner product and properties.
* `InformationTheory.maxCrossCorrelation`, `InformationTheory.maxCrossCorrelation_def`,
  `InformationTheory.maxCrossCorrelation_nonneg`, `InformationTheory.le_maxCrossCorrelation`,
  `InformationTheory.maxCrossCorrelation_le_iff`,
  `InformationTheory.exists_norm_codebookInner_eq_maxCrossCorrelation`,
  `InformationTheory.ComplexCodebook.subcodebook`,
  `InformationTheory.maxCrossCorrelation_subcodebook_le`: maximum off-diagonal cross-correlation.
* `InformationTheory.welchBound`, `InformationTheory.welchBound_def`,
  `InformationTheory.welchBound_nonneg`, `InformationTheory.welchBound_sq`,
  `InformationTheory.welchBound_pos`, `InformationTheory.welchBound_lt_one`: Welch lower bound
  function and basic properties.
* `InformationTheory.sum_norm_codebookInner_sq_eq`,
  `InformationTheory.sq_card_le_dim_mul_sum_norm_codebookInner_sq`,
  `InformationTheory.mul_sub_le_dim_mul_sum_offDiag_norm_sq`,
  `InformationTheory.welchBound_le_maxCrossCorrelation`,
  `InformationTheory.maxCrossCorrelation_eq_welchBound_iff`: Gram/frame trace identity, Welch
  lower bound, and equality characterization.
* `InformationTheory.IsMWBECodebook`, `InformationTheory.isMWBECodebook_def`,
  `InformationTheory.isMWBECodebook_iff`,
  `InformationTheory.isMWBECodebook_iff_equiangular_tight_frame`,
  `InformationTheory.simplexThreeTwoCodebook`,
  `InformationTheory.isMWBECodebook_simplexThreeTwoCodebook`,
  `InformationTheory.nonOptimalThreeTwoCodebook`,
  `InformationTheory.not_isMWBECodebook_nonOptimalThreeTwoCodebook`,
  `InformationTheory.orthonormalTwoTwoCodebook`,
  `InformationTheory.maxCrossCorrelation_orthonormalTwoTwoCodebook`,
  `InformationTheory.harmonicSimplexCodebook`,
  `InformationTheory.isMWBECodebook_harmonicSimplexCodebook`: MWBE codebooks, ETF equivalence,
  and concrete witnesses.
* `InformationTheory.IsAsymptoticallyOptimalCodebookFamily`,
  `InformationTheory.isAsymptoticallyOptimalCodebookFamily_def`,
  `InformationTheory.isAsymptoticallyOptimalCodebookFamily_iff`,
  `InformationTheory.isAsymptoticallyOptimalCodebookFamily_iff_inv_tendsto`,
  `InformationTheory.isAsymptoticallyOptimalCodebookFamily_of_eventually_isMWBECodebook`,
  `InformationTheory.isAsymptoticallyOptimalCodebookFamily_harmonicSimplex`: asymptotic Welch
  optimality for codebook sequences.
-/

@[expose] public section

namespace InformationTheory

/-! ### Complex Unit-Norm Codebooks and Pairwise Inner Products -/

section CodebookBasics

/-- A complex unit-norm codebook consisting of `N` unit vectors in `ℂ^K`. -/
@[ext]
structure ComplexCodebook (N K : ℕ) where
  /-- The `i`-th unit-norm codeword vector in `ℂ^K`. -/
  codeword : Fin N → EuclideanSpace ℂ (Fin K)
  /-- Every codeword has Euclidean norm `1`. -/
  norm_codeword : ∀ i : Fin N, ‖codeword i‖ = 1

/-- Every codeword has squared Euclidean norm `1`. -/
theorem norm_codeword_sq {N K : ℕ} (C : ComplexCodebook N K) (i : Fin N) :
    ‖C.codeword i‖ ^ 2 = 1 := by
  rw [C.norm_codeword i, one_pow]

/-- The squared coordinate norms of each codeword sum to `1`. -/
theorem sum_norm_codeword_coord_sq {N K : ℕ} (C : ComplexCodebook N K) (i : Fin N) :
    ∑ r : Fin K, ‖C.codeword i r‖ ^ 2 = 1 := by
  rw [← EuclideanSpace.norm_sq_eq, C.norm_codeword i, one_pow]

/-- Any nonempty complex unit-norm codebook requires ambient dimension `1 ≤ K`. -/
theorem one_le_dim_of_nonempty {N K : ℕ} (C : ComplexCodebook N K) (hN : 0 < N) : 1 ≤ K := by
  by_contra hK
  have hK0 : K = 0 := by omega
  subst hK0
  have h0 : C.codeword ⟨0, hN⟩ = 0 := Subsingleton.elim _ _
  have hnorm := C.norm_codeword ⟨0, hN⟩
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- The standard Hermitian inner product `∑ r : Fin K, C.codeword i r * star (C.codeword j r)`
between the `i`-th and `j`-th codewords of `C`. -/
def codebookInner {N K : ℕ} (C : ComplexCodebook N K) (i j : Fin N) : ℂ :=
  ∑ r : Fin K, C.codeword i r * star (C.codeword j r)

/-- Definitional unfolding of `InformationTheory.codebookInner`. -/
theorem codebookInner_def {N K : ℕ} (C : ComplexCodebook N K) (i j : Fin N) :
    codebookInner C i j = ∑ r : Fin K, C.codeword i r * star (C.codeword j r) := rfl

private lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]

/-- The self-inner product of any codeword is `1`. -/
@[simp]
theorem codebookInner_self {N K : ℕ} (C : ComplexCodebook N K) (i : Fin N) :
    codebookInner C i i = 1 := by
  rw [codebookInner_def]
  simp only [complex_mul_star_self, ← Complex.ofReal_sum, sum_norm_codeword_coord_sq,
    Complex.ofReal_one]

/-- Conjugate symmetry of `codebookInner`: `codebookInner C j i = star (codebookInner C i j)`. -/
theorem codebookInner_symm {N K : ℕ} (C : ComplexCodebook N K) (i j : Fin N) :
    codebookInner C j i = star (codebookInner C i j) := by
  simp only [codebookInner_def, star_sum, star_mul', star_star, mul_comm]

/-- Simplification of `star (codebookInner C i j)` to `codebookInner C j i`. -/
@[simp]
theorem star_codebookInner {N K : ℕ} (C : ComplexCodebook N K) (i j : Fin N) :
    star (codebookInner C i j) = codebookInner C j i :=
  (codebookInner_symm C i j).symm

/-- Symmetry of the magnitude of `codebookInner`. -/
theorem norm_codebookInner_symm {N K : ℕ} (C : ComplexCodebook N K) (i j : Fin N) :
    ‖codebookInner C j i‖ = ‖codebookInner C i j‖ := by
  rw [codebookInner_symm, norm_star]

/-- The magnitude of the self-inner product of any codeword is `1`. -/
theorem norm_codebookInner_self {N K : ℕ} (C : ComplexCodebook N K) (i : Fin N) :
    ‖codebookInner C i i‖ = 1 := by
  rw [codebookInner_self, norm_one]

/-- The magnitude of `codebookInner C i j` coincides with the `EuclideanSpace` inner product
norm `‖inner ℂ (C.codeword i) (C.codeword j)‖`. -/
theorem norm_codebookInner_eq_norm_inner {N K : ℕ} (C : ComplexCodebook N K) (i j : Fin N) :
    ‖codebookInner C i j‖ = ‖inner ℂ (C.codeword i) (C.codeword j)‖ := by
  have hinner : inner ℂ (C.codeword i) (C.codeword j) = codebookInner C j i := by
    rw [PiLp.inner_apply, codebookInner_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [RCLike.inner_apply, Complex.star_def]
  rw [hinner, norm_codebookInner_symm]

/-- By Cauchy--Schwarz and unit norm of codewords, `‖codebookInner C i j‖ ≤ 1`. -/
theorem norm_codebookInner_le_one {N K : ℕ} (C : ComplexCodebook N K) (i j : Fin N) :
    ‖codebookInner C i j‖ ≤ 1 := by
  rw [norm_codebookInner_eq_norm_inner]
  calc
    ‖inner ℂ (C.codeword i) (C.codeword j)‖
      ≤ ‖C.codeword i‖ * ‖C.codeword j‖ := norm_inner_le_norm _ _
    _ = 1 * 1 := by rw [C.norm_codeword i, C.norm_codeword j]
    _ = 1 := mul_one 1

end CodebookBasics

/-! ### Maximum Off-Diagonal Cross-Correlation and the Welch Bound -/

section MaxCrossCorrelationAndWelchBound

/-- The maximum off-diagonal cross-correlation magnitude
`max_{i ≠ j} ‖codebookInner C i j‖` of a complex unit-norm codebook `C` (defaulting to `0` when
`N ≤ 1`). -/
noncomputable def maxCrossCorrelation {N K : ℕ} (C : ComplexCodebook N K) : ℝ :=
  sSup { x : ℝ | ∃ i j : Fin N, i ≠ j ∧ x = ‖codebookInner C i j‖ }

/-- Definitional unfolding of `InformationTheory.maxCrossCorrelation`. -/
theorem maxCrossCorrelation_def {N K : ℕ} (C : ComplexCodebook N K) :
    maxCrossCorrelation C =
      sSup { x : ℝ | ∃ i j : Fin N, i ≠ j ∧ x = ‖codebookInner C i j‖ } := rfl

private lemma bddAbove_offDiagCrossCorr {N K : ℕ} (C : ComplexCodebook N K) :
    BddAbove { x : ℝ | ∃ i j : Fin N, i ≠ j ∧ x = ‖codebookInner C i j‖ } :=
  ⟨1, fun _ ⟨i, j, _, hx⟩ ↦ hx ▸ norm_codebookInner_le_one C i j⟩

/-- The maximum off-diagonal cross-correlation is always nonnegative. -/
theorem maxCrossCorrelation_nonneg {N K : ℕ} (C : ComplexCodebook N K) :
    0 ≤ maxCrossCorrelation C := by
  by_cases hN : 2 ≤ N
  · let i₀ : Fin N := ⟨0, by omega⟩
    let j₀ : Fin N := ⟨1, by omega⟩
    have hij : i₀ ≠ j₀ := fun h ↦ zero_ne_one (congrArg Fin.val h)
    exact (norm_nonneg _).trans
      (le_csSup (bddAbove_offDiagCrossCorr C) ⟨i₀, j₀, hij, rfl⟩)
  · have hemp : { x : ℝ | ∃ i j : Fin N, i ≠ j ∧ x = ‖codebookInner C i j‖ } = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro i j hij _
      exact hij (Fin.ext (by omega))
    rw [maxCrossCorrelation_def, hemp, Real.sSup_empty]

/-- The maximum off-diagonal cross-correlation never exceeds `1`. -/
theorem maxCrossCorrelation_le_one {N K : ℕ} (C : ComplexCodebook N K) :
    maxCrossCorrelation C ≤ 1 := by
  by_cases hN : 2 ≤ N
  · let i₀ : Fin N := ⟨0, by omega⟩
    let j₀ : Fin N := ⟨1, by omega⟩
    have hij : i₀ ≠ j₀ := fun h ↦ zero_ne_one (congrArg Fin.val h)
    exact csSup_le ⟨‖codebookInner C i₀ j₀‖, i₀, j₀, hij, rfl⟩
      (fun _ ⟨i, j, _, hx⟩ ↦ hx ▸ norm_codebookInner_le_one C i j)
  · have hemp : { x : ℝ | ∃ i j : Fin N, i ≠ j ∧ x = ‖codebookInner C i j‖ } = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro i j hij _
      exact hij (Fin.ext (by omega))
    rw [maxCrossCorrelation_def, hemp, Real.sSup_empty]
    exact zero_le_one

/-- Every off-diagonal cross-correlation magnitude is bounded above by `maxCrossCorrelation C`. -/
theorem le_maxCrossCorrelation {N K : ℕ} (C : ComplexCodebook N K) {i j : Fin N}
    (hij : i ≠ j) : ‖codebookInner C i j‖ ≤ maxCrossCorrelation C :=
  le_csSup (bddAbove_offDiagCrossCorr C) ⟨i, j, hij, rfl⟩

/-- For `2 ≤ N` and `0 ≤ B`, `maxCrossCorrelation C ≤ B` holds if and only if every distinct
pair of codewords has cross-correlation magnitude at most `B`. -/
theorem maxCrossCorrelation_le_iff {N K : ℕ} (C : ComplexCodebook N K) (hN : 2 ≤ N)
    {B : ℝ} (_hB : 0 ≤ B) :
    maxCrossCorrelation C ≤ B ↔ ∀ i j : Fin N, i ≠ j → ‖codebookInner C i j‖ ≤ B := by
  refine ⟨fun h i j hij ↦ (le_maxCrossCorrelation C hij).trans h, fun h ↦ ?_⟩
  let i₀ : Fin N := ⟨0, by omega⟩
  let j₀ : Fin N := ⟨1, by omega⟩
  have hij₀ : i₀ ≠ j₀ := fun h' ↦ zero_ne_one (congrArg Fin.val h')
  exact csSup_le ⟨‖codebookInner C i₀ j₀‖, i₀, j₀, hij₀, rfl⟩
    (fun _ ⟨i, j, hij, hx⟩ ↦ hx ▸ h i j hij)

/-- When `2 ≤ N`, the maximum off-diagonal cross-correlation is attained by some distinct pair of
codewords. -/
theorem exists_norm_codebookInner_eq_maxCrossCorrelation {N K : ℕ}
    (C : ComplexCodebook N K) (hN : 2 ≤ N) :
    ∃ i j : Fin N, i ≠ j ∧ ‖codebookInner C i j‖ = maxCrossCorrelation C := by
  classical
  let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let vals : Finset ℝ := pairs.image fun p ↦ ‖codebookInner C p.1 p.2‖
  have hp0 : (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ zero_ne_one (congrArg Fin.val h)⟩
  have hne : vals.Nonempty := ⟨_, Finset.mem_image.mpr ⟨_, hp0, rfl⟩⟩
  have hset : (vals : Set ℝ) = { x : ℝ | ∃ i j : Fin N, i ≠ j ∧ x = ‖codebookInner C i j‖ } := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_image, vals, pairs, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_ofPred_eq, Prod.exists]
    exact ⟨fun ⟨i, j, hij, hx⟩ ↦ ⟨i, j, hij, hx.symm⟩, fun ⟨i, j, hij, hx⟩ ↦ ⟨i, j, hij, hx.symm⟩⟩
  have hsup : maxCrossCorrelation C = vals.max' hne := by
    rw [maxCrossCorrelation_def, ← hset]
    refine le_antisymm (csSup_le (Finset.Nonempty.to_set hne) fun x hx ↦ ?_) ?_
    · exact Finset.le_max' vals x (Finset.mem_coe.mp hx)
    · exact le_csSup vals.bddAbove (Finset.mem_coe.mpr (Finset.max'_mem vals hne))
  obtain ⟨⟨i, j⟩, hij, hval⟩ := Finset.mem_image.mp (Finset.max'_mem vals hne)
  exact ⟨i, j, (Finset.mem_filter.mp hij).2, hval.trans hsup.symm⟩

/-- Restriction of a codebook `C : ComplexCodebook N K` along an injective index embedding
`f : Fin M ↪ Fin N`. -/
def ComplexCodebook.subcodebook {M N K : ℕ} (C : ComplexCodebook N K)
    (f : Fin M ↪ Fin N) : ComplexCodebook M K where
  codeword i := C.codeword (f i)
  norm_codeword i := C.norm_codeword (f i)

/-- Passing to a subcodebook cannot increase the maximum off-diagonal cross-correlation. -/
theorem maxCrossCorrelation_subcodebook_le {M N K : ℕ} (C : ComplexCodebook N K)
    (f : Fin M ↪ Fin N) :
    maxCrossCorrelation (C.subcodebook f) ≤ maxCrossCorrelation C := by
  by_cases hM : 2 ≤ M
  · have hN : 2 ≤ N := by
      have hcard := Fintype.card_le_of_injective f f.injective
      rw [Fintype.card_fin, Fintype.card_fin] at hcard
      exact hM.trans hcard
    rw [maxCrossCorrelation_le_iff _ hM (maxCrossCorrelation_nonneg C)]
    intro i j hij
    have hinner : codebookInner (C.subcodebook f) i j = codebookInner C (f i) (f j) := rfl
    rw [hinner]
    exact le_maxCrossCorrelation C (f.injective.ne hij)
  · have hemp :
        { x : ℝ | ∃ i j : Fin M, i ≠ j ∧ x = ‖codebookInner (C.subcodebook f) i j‖ } = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro i j hij _
      exact hij (Fin.ext (by omega))
    rw [maxCrossCorrelation_def, hemp, Real.sSup_empty]
    exact maxCrossCorrelation_nonneg C

/-- The Welch lower bound `√((N - K) / ((N - 1) * K))` on the maximum off-diagonal
cross-correlation magnitude of `N` unit-norm vectors in `ℂ^K`. -/
noncomputable def welchBound (N K : ℕ) : ℝ :=
  Real.sqrt (((N : ℝ) - K) / (((N : ℝ) - 1) * K))

/-- Definitional unfolding of `InformationTheory.welchBound`. -/
theorem welchBound_def (N K : ℕ) :
    welchBound N K = Real.sqrt (((N : ℝ) - K) / (((N : ℝ) - 1) * K)) := rfl

/-- The Welch bound is always nonnegative. -/
theorem welchBound_nonneg (N K : ℕ) : 0 ≤ welchBound N K :=
  Real.sqrt_nonneg _

/-- Squared value of `welchBound N K` in the overcomplete regime `1 ≤ K < N`. -/
theorem welchBound_sq {N K : ℕ} (hK : 1 ≤ K) (hKN : K < N) :
    welchBound N K ^ 2 = ((N : ℝ) - K) / (((N : ℝ) - 1) * K) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKN' : (K : ℝ) < N := by exact_mod_cast hKN
  have hsub : (0 : ℝ) < (N : ℝ) - K := sub_pos.mpr hKN'
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  rw [welchBound_def, Real.sq_sqrt (by positivity)]

/-- Positivity of `welchBound N K` in the overcomplete regime `1 ≤ K < N`. -/
theorem welchBound_pos {N K : ℕ} (hK : 1 ≤ K) (hKN : K < N) :
    0 < welchBound N K := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKN' : (K : ℝ) < N := by exact_mod_cast hKN
  have hsub : (0 : ℝ) < (N : ℝ) - K := sub_pos.mpr hKN'
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  rw [welchBound_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- In the overcomplete regime `1 ≤ K < N`, the Welch bound never exceeds `1`. -/
theorem welchBound_le_one {N K : ℕ} (hK : 1 ≤ K) (hKN : K < N) :
    welchBound N K ≤ 1 := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKN' : (K : ℝ) < N := by exact_mod_cast hKN
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  rw [welchBound_def, Real.sqrt_le_one, div_le_one (by positivity)]
  nlinarith

/-- For `2 ≤ K < N`, the Welch bound is strictly less than `1`. -/
theorem welchBound_lt_one {N K : ℕ} (hK : 2 ≤ K) (hKN : K < N) :
    welchBound N K < 1 := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKN' : (K : ℝ) < N := by exact_mod_cast hKN
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
  have hsub : (0 : ℝ) < (N : ℝ) - K := sub_pos.mpr hKN'
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlt : ((N : ℝ) - K) / (((N : ℝ) - 1) * K) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  rw [welchBound_def]
  exact (Real.sqrt_lt_sqrt (by positivity) hlt).trans_eq Real.sqrt_one

end MaxCrossCorrelationAndWelchBound

/-! ### Gram/Frame Trace Duality, the Welch Bound, and Equality Characterization -/

section WelchBoundTheorem

private lemma norm_sum_sq_eq_re_sum {κ : Type*} [Fintype κ] (f : κ → ℂ) :
    ‖∑ a : κ, f a‖ ^ 2 = (∑ a : κ, ∑ b : κ, f a * star (f b)).re := by
  rw [← Complex.ofReal_re (‖∑ a : κ, f a‖ ^ 2), ← complex_mul_star_self, Finset.sum_mul]
  refine congrArg Complex.re (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [star_sum, Finset.mul_sum]

/-- **Gram/frame Frobenius trace identity**: the sum of squared inner-product magnitudes over all
ordered codeword pairs equals the Frobenius norm squared of the frame operator matrix
`S_{u,v} = ∑ i, C.codeword i u * star (C.codeword i v)`. -/
theorem sum_norm_codebookInner_sq_eq {N K : ℕ} (C : ComplexCodebook N K) :
    (∑ i : Fin N, ∑ j : Fin N, ‖codebookInner C i j‖ ^ 2) =
      ∑ u : Fin K, ∑ v : Fin K, ‖∑ i : Fin N, C.codeword i u * star (C.codeword i v)‖ ^ 2 := by
  simp only [codebookInner_def, norm_sum_sq_eq_re_sum, ← Complex.re_sum, star_mul', star_star]
  refine congrArg Complex.re ?_
  have s1 : ∀ i : Fin N, (∑ j : Fin N, ∑ u : Fin K, ∑ v : Fin K,
      C.codeword i u * star (C.codeword j u) * (star (C.codeword i v) * C.codeword j v)) =
        ∑ u : Fin K, ∑ j : Fin N, ∑ v : Fin K,
          C.codeword i u * star (C.codeword j u) * (star (C.codeword i v) * C.codeword j v) :=
    fun _ ↦ Finset.sum_comm
  simp only [s1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [show ∀ i : Fin N, (∑ j : Fin N, ∑ v : Fin K,
      C.codeword i u * star (C.codeword j u) * (star (C.codeword i v) * C.codeword j v)) =
        ∑ v : Fin K, ∑ j : Fin N,
          C.codeword i u * star (C.codeword j u) * (star (C.codeword i v) * C.codeword j v)
    from fun _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma diag_row_norm_sq_le_sum {N K : ℕ} (C : ComplexCodebook N K) (u : Fin K) :
    (∑ i : Fin N, ‖C.codeword i u‖ ^ 2) ^ 2 ≤
      ∑ v : Fin K, ‖∑ i : Fin N, C.codeword i u * star (C.codeword i v)‖ ^ 2 := by
  have hdiag : (∑ i : Fin N, ‖C.codeword i u‖ ^ 2) ^ 2 =
      ‖∑ i : Fin N, C.codeword i u * star (C.codeword i u)‖ ^ 2 := by
    simp only [complex_mul_star_self, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [hdiag]
  exact Finset.single_le_sum
    (f := fun v : Fin K ↦ ‖∑ i : Fin N, C.codeword i u * star (C.codeword i v)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ u)

/-- **First Welch sum-of-squares inequality**: for every complex unit-norm codebook
`C : ComplexCodebook N K`, `N ^ 2 ≤ K * ∑ i, ∑ j, ‖codebookInner C i j‖ ^ 2`. -/
theorem sq_card_le_dim_mul_sum_norm_codebookInner_sq {N K : ℕ} (C : ComplexCodebook N K) :
    (N : ℝ) ^ 2 ≤ (K : ℝ) * ∑ i : Fin N, ∑ j : Fin N, ‖codebookInner C i j‖ ^ 2 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hK : 1 ≤ K := one_le_dim_of_nonempty C (Nat.pos_of_ne_zero hN0)
    have hK_nn : (0 : ℝ) ≤ K := by positivity
    have hsum : (∑ u : Fin K, ∑ i : Fin N, ‖C.codeword i u‖ ^ 2) = N := by
      rw [Finset.sum_comm]
      simp only [sum_norm_codeword_coord_sq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hcs : (N : ℝ) ^ 2 ≤ (K : ℝ) * ∑ u : Fin K, (∑ i : Fin N, ‖C.codeword i u‖ ^ 2) ^ 2 := by
      rw [← hsum]
      simpa only [Finset.card_univ, Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun u : Fin K ↦ ∑ i : Fin N, ‖C.codeword i u‖ ^ 2)
    rw [sum_norm_codebookInner_sq_eq]
    exact hcs.trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ diag_row_norm_sq_le_sum C u) hK_nn)

private lemma sum_norm_codebookInner_sq_eq_card_add_offDiag {N K : ℕ} (C : ComplexCodebook N K) :
    (∑ i : Fin N, ∑ j : Fin N, ‖codebookInner C i j‖ ^ 2) =
      (N : ℝ) + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ‖codebookInner C i j‖ ^ 2 := by
  have hrow : ∀ i : Fin N, (∑ j : Fin N, ‖codebookInner C i j‖ ^ 2) =
      1 + ∑ j ∈ Finset.univ.erase i, ‖codebookInner C i j‖ ^ 2 := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), norm_codebookInner_self, one_pow]
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **Off-diagonal cross-correlation energy lower bound**: for every complex unit-norm codebook
`C : ComplexCodebook N K`,
`N * (N - K) ≤ K * ∑ i, ∑ j ∈ Finset.univ.erase i, ‖codebookInner C i j‖ ^ 2`. -/
theorem mul_sub_le_dim_mul_sum_offDiag_norm_sq {N K : ℕ} (C : ComplexCodebook N K) :
    (N : ℝ) * ((N : ℝ) - K) ≤
      (K : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ‖codebookInner C i j‖ ^ 2 := by
  have h1 := sq_card_le_dim_mul_sum_norm_codebookInner_sq C
  rw [sum_norm_codebookInner_sq_eq_card_add_offDiag] at h1
  linarith

/-- Squared form of the Welch bound for `K < N`. -/
theorem welchBound_sq_le_maxCrossCorrelation_sq {N K : ℕ}
    (C : ComplexCodebook N K) (hKN : K < N) :
    welchBound N K ^ 2 ≤ maxCrossCorrelation C ^ 2 := by
  have hK : 1 ≤ K := one_le_dim_of_nonempty C (by omega)
  have hN2 : 2 ≤ N := by omega
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hoff_le : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ‖codebookInner C i j‖ ^ 2) ≤
      (N : ℝ) * ((N : ℝ) - 1) * maxCrossCorrelation C ^ 2 := by
    have hterm : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
        ‖codebookInner C i j‖ ^ 2 ≤ maxCrossCorrelation C ^ 2 := fun i j hj ↦ by
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      exact pow_le_pow_left₀ (norm_nonneg _) (le_maxCrossCorrelation C hij) 2
    have hcard_erase : ∀ i : Fin N, ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := fun i ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    calc
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ‖codebookInner C i j‖ ^ 2)
        ≤ ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, maxCrossCorrelation C ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hterm i j hj
      _ = ∑ i : Fin N, ((N : ℝ) - 1) * maxCrossCorrelation C ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
      _ = (N : ℝ) * ((N : ℝ) - 1) * maxCrossCorrelation C ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hlow := mul_sub_le_dim_mul_sum_offDiag_norm_sq C
  have hcomb : (N : ℝ) * ((N : ℝ) - K) ≤
      (N : ℝ) * (((N : ℝ) - 1) * (K : ℝ) * maxCrossCorrelation C ^ 2) := by
    calc
      (N : ℝ) * ((N : ℝ) - K)
        ≤ (K : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ‖codebookInner C i j‖ ^ 2 := hlow
      _ ≤ (K : ℝ) * ((N : ℝ) * ((N : ℝ) - 1) * maxCrossCorrelation C ^ 2) :=
          mul_le_mul_of_nonneg_left hoff_le hK_pos.le
      _ = (N : ℝ) * (((N : ℝ) - 1) * (K : ℝ) * maxCrossCorrelation C ^ 2) := by ring
  have hcancel : (N : ℝ) - K ≤ ((N : ℝ) - 1) * (K : ℝ) * maxCrossCorrelation C ^ 2 :=
    le_of_mul_le_mul_left hcomb hN_pos
  rw [welchBound_sq hK hKN, div_le_iff₀ (mul_pos hNm1_pos hK_pos)]
  linarith

/-- **Welch lower bound**: for any complex unit-norm codebook `C : ComplexCodebook N K` with
`K < N`, the maximum off-diagonal cross-correlation magnitude is at least
`welchBound N K = √((N - K) / ((N - 1) * K))`. -/
theorem welchBound_le_maxCrossCorrelation {N K : ℕ}
    (C : ComplexCodebook N K) (hKN : K < N) :
    welchBound N K ≤ maxCrossCorrelation C := by
  have hK : 1 ≤ K := one_le_dim_of_nonempty C (by omega)
  have hsq : ((N : ℝ) - K) / (((N : ℝ) - 1) * K) ≤ maxCrossCorrelation C ^ 2 := by
    rw [← welchBound_sq hK hKN]
    exact welchBound_sq_le_maxCrossCorrelation_sq C hKN
  rw [welchBound_def]
  calc
    Real.sqrt (((N : ℝ) - K) / (((N : ℝ) - 1) * K))
      ≤ Real.sqrt (maxCrossCorrelation C ^ 2) := Real.sqrt_le_sqrt hsq
    _ = maxCrossCorrelation C := Real.sqrt_sq (maxCrossCorrelation_nonneg C)

/-- **Welch equality characterization**: for `K < N`, `maxCrossCorrelation C = welchBound N K`
if and only if every distinct pair of codewords achieves cross-correlation magnitude
`welchBound N K`. -/
theorem maxCrossCorrelation_eq_welchBound_iff {N K : ℕ}
    (C : ComplexCodebook N K) (hKN : K < N) :
    maxCrossCorrelation C = welchBound N K ↔
      ∀ i j : Fin N, i ≠ j → ‖codebookInner C i j‖ = welchBound N K := by
  have hK : 1 ≤ K := one_le_dim_of_nonempty C (by omega)
  have hN2 : 2 ≤ N := by omega
  refine ⟨fun hmax i j hij ↦ ?_, fun heq ↦ ?_⟩
  · have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
    have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      linarith
    have hcard_erase : ∀ r : Fin N, ((Finset.univ.erase r).card : ℝ) = (N : ℝ) - 1 := fun r ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have hconst_sum :
        (∑ r : Fin N, ∑ _s ∈ Finset.univ.erase r, welchBound N K ^ 2) =
          (N : ℝ) * ((N : ℝ) - K) / K := by
      have h1 : (∑ r : Fin N, ∑ _s ∈ Finset.univ.erase r, welchBound N K ^ 2) =
          (N : ℝ) * ((N : ℝ) - 1) * welchBound N K ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul, hcard_erase, Finset.card_univ,
          Fintype.card_fin]
        ring
      rw [h1, welchBound_sq hK hKN]
      field_simp [hNm1_ne, hK_pos.ne']
    have hlow : (N : ℝ) * ((N : ℝ) - K) / K ≤
        ∑ r : Fin N, ∑ s ∈ Finset.univ.erase r, ‖codebookInner C r s‖ ^ 2 := by
      rw [div_le_iff₀ hK_pos, mul_comm _ (K : ℝ)]
      exact mul_sub_le_dim_mul_sum_offDiag_norm_sq C
    have hterm_le : ∀ r : Fin N, ∀ s ∈ Finset.univ.erase r,
        ‖codebookInner C r s‖ ^ 2 ≤ welchBound N K ^ 2 := fun r s hs ↦ by
      have hrs : r ≠ s := (Finset.ne_of_mem_erase hs).symm
      have hle : ‖codebookInner C r s‖ ≤ welchBound N K :=
        hmax ▸ le_maxCrossCorrelation C hrs
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hsum_le :
        (∑ r : Fin N, ∑ s ∈ Finset.univ.erase r, ‖codebookInner C r s‖ ^ 2) ≤
          ∑ r : Fin N, ∑ _s ∈ Finset.univ.erase r, welchBound N K ^ 2 :=
      Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s hs ↦ hterm_le r s hs
    have hsum_eq :
        (∑ r : Fin N, ∑ s ∈ Finset.univ.erase r, ‖codebookInner C r s‖ ^ 2) =
          ∑ r : Fin N, ∑ _s ∈ Finset.univ.erase r, welchBound N K ^ 2 :=
      le_antisymm hsum_le (hconst_sum.symm ▸ hlow)
    have hrow_eq := (Finset.sum_eq_sum_iff_of_le (fun r _ ↦
      Finset.sum_le_sum fun s hs ↦ hterm_le r s hs)).mp hsum_eq i (Finset.mem_univ i)
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hsq_eq := (Finset.sum_eq_sum_iff_of_le (hterm_le i)).mp hrow_eq j hj_mem
    exact (sq_eq_sq₀ (norm_nonneg _) (welchBound_nonneg N K)).mp hsq_eq
  · refine le_antisymm ?_ (welchBound_le_maxCrossCorrelation C hKN)
    rw [maxCrossCorrelation_le_iff C hN2 (welchBound_nonneg N K)]
    exact fun i j hij ↦ le_of_eq (heq i j hij)

end WelchBoundTheorem

/-! ### Minimum Welch Bound Equality (MWBE), ETF Equivalence, and Concrete Witnesses -/

section MWBEAndWitnesses

/-- A complex unit-norm codebook `C : ComplexCodebook N K` is a *Minimum Welch Bound Equality*
(MWBE) codebook if `K < N` and `maxCrossCorrelation C = welchBound N K`. -/
def IsMWBECodebook {N K : ℕ} (C : ComplexCodebook N K) : Prop :=
  K < N ∧ maxCrossCorrelation C = welchBound N K

/-- Definitional unfolding of `InformationTheory.IsMWBECodebook`. -/
theorem isMWBECodebook_def {N K : ℕ} (C : ComplexCodebook N K) :
    IsMWBECodebook C = (K < N ∧ maxCrossCorrelation C = welchBound N K) := rfl

/-- Equivalence characterization of `InformationTheory.IsMWBECodebook`. -/
@[simp, grind =]
theorem isMWBECodebook_iff {N K : ℕ} (C : ComplexCodebook N K) :
    IsMWBECodebook C ↔ K < N ∧ maxCrossCorrelation C = welchBound N K := Iff.rfl

/-- `IsMWBECodebook C` holds iff `K < N` and every distinct pair of codewords achieves
cross-correlation magnitude `welchBound N K`. -/
theorem isMWBECodebook_iff_forall_norm_codebookInner_eq {N K : ℕ} (C : ComplexCodebook N K) :
    IsMWBECodebook C ↔
      K < N ∧ ∀ i j : Fin N, i ≠ j → ‖codebookInner C i j‖ = welchBound N K := by
  rw [isMWBECodebook_iff]
  exact and_congr_right fun hKN ↦ maxCrossCorrelation_eq_welchBound_iff C hKN

private lemma sq_sum_eq_card_mul_sum_sq_iff {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i : ι, f i) ^ 2 = (Fintype.card ι : ℝ) * ∑ i : ι, f i ^ 2 ↔
      ∀ i : ι, (Fintype.card ι : ℝ) * f i = ∑ j : ι, f j := by
  let S : ℝ := ∑ i : ι, f i
  let n : ℝ := (Fintype.card ι : ℝ)
  have hid : ∑ i : ι, (n * f i - S) ^ 2 = n * (n * (∑ i : ι, f i ^ 2) - S ^ 2) := by
    have hexp : ∀ i : ι, (n * f i - S) ^ 2 = n ^ 2 * f i ^ 2 - 2 * n * S * f i + S ^ 2 :=
      fun _ ↦ by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change n ^ 2 * (∑ i : ι, f i ^ 2) - 2 * n * S * S + n * S ^ 2 =
      n * (n * (∑ i : ι, f i ^ 2) - S ^ 2)
    ring
  rcases eq_or_ne (Fintype.card ι) 0 with h0 | hn0
  · have hemp : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp
  · have hn_pos : 0 < n := by
      dsimp [n]
      exact_mod_cast Nat.pos_of_ne_zero hn0
    refine ⟨fun heq i ↦ ?_, fun hall ↦ ?_⟩
    · have hsum0 : ∑ j : ι, (n * f j - S) ^ 2 = 0 := by
        rw [hid, ← heq]
        ring
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0
        i (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
    · have hsum0 : ∑ j : ι, (n * f j - S) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hall j, sub_self, sq, mul_zero]
      rw [hid] at hsum0
      have hdiff0 := (mul_eq_zero.mp hsum0).resolve_left hn_pos.ne'
      exact (sub_eq_zero.mp hdiff0).symm

private lemma tight_frame_of_isMWBECodebook {N K : ℕ} (C : ComplexCodebook N K)
    (hmwbe : IsMWBECodebook C) (u v : Fin K) :
    (∑ i : Fin N, C.codeword i u * star (C.codeword i v)) =
      if u = v then (N : ℂ) / K else 0 := by
  obtain ⟨hKN, hmax⟩ := hmwbe
  have hK : 1 ≤ K := one_le_dim_of_nonempty C (by omega)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hN2 : 2 ≤ N := by omega
  have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have heq_all := (maxCrossCorrelation_eq_welchBound_iff C hKN).mp hmax
  have hcard_erase : ∀ r : Fin N, ((Finset.univ.erase r).card : ℝ) = (N : ℝ) - 1 := fun r ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have htot_eq : (∑ i : Fin N, ∑ j : Fin N, ‖codebookInner C i j‖ ^ 2) = (N : ℝ) ^ 2 / K := by
    rw [sum_norm_codebookInner_sq_eq_card_add_offDiag]
    have hoff : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ‖codebookInner C i j‖ ^ 2) =
        (N : ℝ) * ((N : ℝ) - 1) * welchBound N K ^ 2 := by
      calc
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ‖codebookInner C i j‖ ^ 2)
          = ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, welchBound N K ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
            rw [heq_all i j (Finset.ne_of_mem_erase hj).symm]
        _ = (N : ℝ) * ((N : ℝ) - 1) * welchBound N K ^ 2 := by
            simp only [Finset.sum_const, nsmul_eq_mul, hcard_erase, Finset.card_univ,
              Fintype.card_fin]
            ring
    rw [hoff, welchBound_sq hK hKN]
    field_simp [hNm1_ne, hK_pos.ne']
    ring
  have hsum : (∑ w : Fin K, ∑ i : Fin N, ‖C.codeword i w‖ ^ 2) = N := by
    rw [Finset.sum_comm]
    simp only [sum_norm_codeword_coord_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hcs : (N : ℝ) ^ 2 ≤ (K : ℝ) * ∑ w : Fin K, (∑ i : Fin N, ‖C.codeword i w‖ ^ 2) ^ 2 := by
    rw [← hsum]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun w : Fin K ↦ ∑ i : Fin N, ‖C.codeword i w‖ ^ 2)
  have hdiag_tot : (∑ w : Fin K, (∑ i : Fin N, ‖C.codeword i w‖ ^ 2) ^ 2) ≤
      ∑ w : Fin K, ∑ z : Fin K, ‖∑ i : Fin N, C.codeword i w * star (C.codeword i z)‖ ^ 2 :=
    Finset.sum_le_sum fun w _ ↦ diag_row_norm_sq_le_sum C w
  have hgram_eq :
      (∑ w : Fin K, ∑ z : Fin K, ‖∑ i : Fin N, C.codeword i w * star (C.codeword i z)‖ ^ 2) =
        (N : ℝ) ^ 2 / K := by
    rw [← sum_norm_codebookInner_sq_eq, htot_eq]
  have hcs_eq :
      (∑ w : Fin K, ∑ i : Fin N, ‖C.codeword i w‖ ^ 2) ^ 2 =
        (Fintype.card (Fin K) : ℝ) *
          ∑ w : Fin K, (∑ i : Fin N, ‖C.codeword i w‖ ^ 2) ^ 2 := by
    rw [hsum, Fintype.card_fin]
    refine le_antisymm hcs ?_
    rw [← le_div_iff₀' hK_pos]
    exact hdiag_tot.trans_eq hgram_eq
  have hdiag_eq :
      (∑ w : Fin K, (∑ i : Fin N, ‖C.codeword i w‖ ^ 2) ^ 2) =
        ∑ w : Fin K, ∑ z : Fin K, ‖∑ i : Fin N, C.codeword i w * star (C.codeword i z)‖ ^ 2 := by
    refine le_antisymm hdiag_tot ?_
    rw [hgram_eq, div_le_iff₀' hK_pos]
    exact hcs
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have hrow_norm := (sq_sum_eq_card_mul_sum_sq_iff
      (fun w : Fin K ↦ ∑ i : Fin N, ‖C.codeword i w‖ ^ 2)).mp hcs_eq u
    rw [Fintype.card_fin, hsum] at hrow_norm
    have hreal_eq : (∑ i : Fin N, ‖C.codeword i u‖ ^ 2) = (N : ℝ) / K := by
      rw [eq_div_iff hK_pos.ne', mul_comm]
      exact hrow_norm
    simp only [complex_mul_star_self, ← Complex.ofReal_sum, hreal_eq, Complex.ofReal_div,
      Complex.ofReal_natCast]
  · simp only [huv, ↓reduceIte]
    have hrow_u := (Finset.sum_eq_sum_iff_of_le (fun w _ ↦ diag_row_norm_sq_le_sum C w)).mp
      hdiag_eq u (Finset.mem_univ u)
    have hdiag_u : (∑ i : Fin N, ‖C.codeword i u‖ ^ 2) ^ 2 =
        ‖∑ i : Fin N, C.codeword i u * star (C.codeword i u)‖ ^ 2 := by
      simp only [complex_mul_star_self, ← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hdiag_u, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), left_eq_add] at hrow_u
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
    have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hrow_u v hv_mem
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

private lemma isMWBECodebook_of_equiangular_tight_frame {N K : ℕ} (C : ComplexCodebook N K)
    (hKN : K < N) {c : ℝ}
    (hequi : ∀ i j : Fin N, i ≠ j → ‖codebookInner C i j‖ = c)
    (hframe : ∀ u v : Fin K,
      (∑ i : Fin N, C.codeword i u * star (C.codeword i v)) =
        if u = v then (N : ℂ) / K else 0) :
    IsMWBECodebook C := by
  have hK : 1 ≤ K := one_le_dim_of_nonempty C (by omega)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hN2 : 2 ≤ N := by omega
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hc_nn : 0 ≤ c := by
    let i₀ : Fin N := ⟨0, by omega⟩
    let j₀ : Fin N := ⟨1, by omega⟩
    have hij₀ : i₀ ≠ j₀ := fun h ↦ zero_ne_one (congrArg Fin.val h)
    rw [← hequi i₀ j₀ hij₀]
    exact norm_nonneg _
  have hgram : (∑ i : Fin N, ∑ j : Fin N, ‖codebookInner C i j‖ ^ 2) = (N : ℝ) ^ 2 / K := by
    rw [sum_norm_codebookInner_sq_eq]
    simp only [hframe]
    have hterm : ∀ u : Fin K,
        (∑ v : Fin K, ‖if u = v then (N : ℂ) / K else 0‖ ^ 2) = ((N : ℝ) / K) ^ 2 := fun u ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      simp only [↓reduceIte]
      have herase : (∑ v ∈ Finset.univ.erase u, ‖if u = v then (N : ℂ) / K else 0‖ ^ 2) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have huv' : u ≠ v := (Finset.ne_of_mem_erase hv).symm
          simp only [huv', ↓reduceIte, norm_zero, sq, mul_zero]
      rw [herase, add_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hK_pos.ne']
  have hcard_erase : ∀ r : Fin N, ((Finset.univ.erase r).card : ℝ) = (N : ℝ) - 1 := fun r ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hoff : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ‖codebookInner C i j‖ ^ 2) =
      (N : ℝ) * ((N : ℝ) - 1) * c ^ 2 := by
    calc
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ‖codebookInner C i j‖ ^ 2)
        = ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, c ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hequi i j (Finset.ne_of_mem_erase hj).symm]
      _ = (N : ℝ) * ((N : ℝ) - 1) * c ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard_erase, Finset.card_univ,
            Fintype.card_fin]
          ring
  have htot := sum_norm_codebookInner_sq_eq_card_add_offDiag C
  rw [hgram, hoff] at htot
  have hc_sq : c ^ 2 = welchBound N K ^ 2 := by
    rw [welchBound_sq hK hKN]
    have hN_ne : (N : ℝ) ≠ 0 := by
      have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      exact this.ne'
    have hNm1_ne : (N : ℝ) - 1 ≠ 0 := hNm1_pos.ne'
    have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
    have hmul : (N : ℝ) * (((N : ℝ) - 1) * K * c ^ 2) = (N : ℝ) * ((N : ℝ) - K) := by
      have htot' : (N : ℝ) ^ 2 = (K : ℝ) * ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * c ^ 2) := by
        have := congrArg (fun x : ℝ ↦ (K : ℝ) * x) htot
        rw [mul_div_cancel₀ _ hK_ne] at this
        exact this
      linarith
    have hmul' : ((N : ℝ) - 1) * K * c ^ 2 = (N : ℝ) - K := mul_left_cancel₀ hN_ne hmul
    rw [eq_div_iff (mul_ne_zero hNm1_ne hK_ne)]
    linarith
  have hc_eq : c = welchBound N K :=
    (sq_eq_sq₀ hc_nn (welchBound_nonneg N K)).mp hc_sq
  rw [isMWBECodebook_iff_forall_norm_codebookInner_eq]
  exact ⟨hKN, fun i j hij ↦ (hequi i j hij).trans hc_eq⟩

/-- **Equiangular tight frame (ETF) equivalence**: a complex unit-norm codebook
`C : ComplexCodebook N K` achieves Minimum Welch Bound Equality (`IsMWBECodebook C`) if and only
if `K < N`, `C` is equiangular (all off-diagonal inner-product magnitudes are equal), and the
codewords form a tight frame (`∑ i, C.codeword i u * star (C.codeword i v) = (N / K) δ_{u,v}`). -/
theorem isMWBECodebook_iff_equiangular_tight_frame {N K : ℕ} (C : ComplexCodebook N K) :
    IsMWBECodebook C ↔
      K < N ∧
      (∃ c : ℝ, ∀ i j : Fin N, i ≠ j → ‖codebookInner C i j‖ = c) ∧
      (∀ u v : Fin K,
        (∑ i : Fin N, C.codeword i u * star (C.codeword i v)) =
          if u = v then (N : ℂ) / K else 0) := by
  refine ⟨fun hmwbe ↦ ?_, fun ⟨hKN, ⟨_, hequi⟩, hframe⟩ ↦
    isMWBECodebook_of_equiangular_tight_frame C hKN hequi hframe⟩
  refine ⟨hmwbe.1, ⟨welchBound N K, ?_⟩, tight_frame_of_isMWBECodebook C hmwbe⟩
  exact (maxCrossCorrelation_eq_welchBound_iff C hmwbe.1).mp hmwbe.2

/-! #### Concrete Simplex and Boundary Witnesses -/

private lemma sq_sqrt_half : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 :=
  Real.mul_self_sqrt (by norm_num)

private lemma sq_sqrt_three : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

private lemma norm_invSqrtTwo_val : ‖(⟨Real.sqrt (1 / 2), 0⟩ : ℂ)‖ = Real.sqrt (1 / 2) := by
  simp [Complex.norm_def, Complex.normSq_apply]

private lemma norm_omegaThree_val : ‖(⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ)‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  have hns : (-1 / 2 : ℝ) * (-1 / 2) + (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 1 := by
    nlinarith [sq_sqrt_three]
  rw [hns, Real.sqrt_one]

/-- The regular complex simplex (`3` unit vectors in `ℂ^2` formed from cube roots of unity):
`((1, 1)/√2, (1, ω)/√2, (1, ω^2)/√2)` where `ω = -1/2 + (√3/2)i`. -/
noncomputable def simplexThreeTwoCodebook : ComplexCodebook 3 2 where
  codeword
    | ⟨0, _⟩ => WithLp.toLp 2 ![⟨Real.sqrt (1 / 2), 0⟩, ⟨Real.sqrt (1 / 2), 0⟩]
    | ⟨1, _⟩ => WithLp.toLp 2
        ![⟨Real.sqrt (1 / 2), 0⟩, ⟨Real.sqrt (1 / 2), 0⟩ * ⟨-1 / 2, Real.sqrt 3 / 2⟩]
    | ⟨2, _⟩ => WithLp.toLp 2
        ![⟨Real.sqrt (1 / 2), 0⟩, ⟨Real.sqrt (1 / 2), 0⟩ * (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ) ^ 2]
  norm_codeword := by
    intro i
    have hsq : ∀ v : EuclideanSpace ℂ (Fin 2), ‖v‖ ^ 2 = 1 → ‖v‖ = 1 := fun v hv ↦ by
      nlinarith [norm_nonneg v]
    fin_cases i
    · apply hsq
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, norm_invSqrtTwo_val]
      nlinarith [sq_sqrt_half]
    · apply hsq
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, norm_mul, norm_invSqrtTwo_val, norm_omegaThree_val, mul_one]
      nlinarith [sq_sqrt_half]
    · apply hsq
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, norm_mul, norm_pow, norm_invSqrtTwo_val, norm_omegaThree_val,
        one_pow, mul_one]
      nlinarith [sq_sqrt_half]

/-- Exact value `welchBound 3 2 = 1 / 2`. -/
theorem welchBound_three_two : welchBound 3 2 = 1 / 2 := by
  rw [welchBound_def]
  have h1 : (((3 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) / ((((3 : ℕ) : ℝ) - 1) * ((2 : ℕ) : ℝ)) =
      (1 / 2) ^ 2 := by norm_num
  rw [h1, Real.sqrt_sq (by norm_num)]

private lemma norm_quarter_sqrt_three (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ‖(⟨1 / 4, s * (Real.sqrt 3 / 4)⟩ : ℂ)‖ = 1 / 2 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hns : (1 / 4 : ℝ) * (1 / 4) +
      (s * (Real.sqrt 3 / 4)) * (s * (Real.sqrt 3 / 4)) = (1 / 2) ^ 2 := by
    have : (s * (Real.sqrt 3 / 4)) * (s * (Real.sqrt 3 / 4)) =
        (s * s) * ((Real.sqrt 3 * Real.sqrt 3) / 16) := by ring
    rw [this, hs2, sq_sqrt_three]
    norm_num
  rw [hns, Real.sqrt_sq (by norm_num)]

private lemma norm_codebookInner_simplexThreeTwoCodebook_of_ne {i j : Fin 3} (hij : i ≠ j) :
    ‖codebookInner simplexThreeTwoCodebook i j‖ = 1 / 2 := by
  have hinv2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hsqrt2.ne']
    exact (Real.sq_sqrt (by norm_num)).symm
  have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsqrt3]
  have h01 : ‖codebookInner simplexThreeTwoCodebook 0 1‖ = 1 / 2 := by
    have hval : codebookInner simplexThreeTwoCodebook 0 1 =
        ⟨1 / 4, (-1) * (Real.sqrt 3 / 4)⟩ := by
      apply Complex.ext
      · simp [codebookInner_def, Fin.sum_univ_two, simplexThreeTwoCodebook, Complex.mul_re]
        ring_nf
        rw [hinv2]
        ring
      · simp [codebookInner_def, Fin.sum_univ_two, simplexThreeTwoCodebook, Complex.mul_im]
        ring_nf
        rw [hinv2]
        ring
    rw [hval]
    exact norm_quarter_sqrt_three (-1) (Or.inr rfl)
  have h02 : ‖codebookInner simplexThreeTwoCodebook 0 2‖ = 1 / 2 := by
    have hval : codebookInner simplexThreeTwoCodebook 0 2 =
        ⟨1 / 4, 1 * (Real.sqrt 3 / 4)⟩ := by
      apply Complex.ext
      · simp [codebookInner_def, Fin.sum_univ_two, simplexThreeTwoCodebook, sq,
          Complex.mul_re, Complex.mul_im]
        ring_nf
        rw [hinv2, hsqrt3]
        ring
      · simp [codebookInner_def, Fin.sum_univ_two, simplexThreeTwoCodebook, sq,
          Complex.mul_re, Complex.mul_im]
        ring_nf
        rw [hinv2]
        ring
    rw [hval]
    exact norm_quarter_sqrt_three 1 (Or.inl rfl)
  have h12 : ‖codebookInner simplexThreeTwoCodebook 1 2‖ = 1 / 2 := by
    have hval : codebookInner simplexThreeTwoCodebook 1 2 =
        ⟨1 / 4, (-1) * (Real.sqrt 3 / 4)⟩ := by
      apply Complex.ext
      · simp [codebookInner_def, Fin.sum_univ_two, simplexThreeTwoCodebook, sq,
          Complex.mul_re, Complex.mul_im]
        ring_nf
        rw [hinv2, hsqrt3]
        ring
      · simp [codebookInner_def, Fin.sum_univ_two, simplexThreeTwoCodebook, sq,
          Complex.mul_re, Complex.mul_im]
        ring_nf
        rw [hinv2, hsqrt3_3]
        ring
    rw [hval]
    exact norm_quarter_sqrt_three (-1) (Or.inr rfl)
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01
  · exact h02
  · rw [norm_codebookInner_symm]; exact h01
  · exact absurd rfl hij
  · exact h12
  · rw [norm_codebookInner_symm]; exact h02
  · rw [norm_codebookInner_symm]; exact h12
  · exact absurd rfl hij

/-- The regular complex simplex `simplexThreeTwoCodebook` achieves the Welch bound
`maxCrossCorrelation simplexThreeTwoCodebook = 1 / 2`. -/
theorem maxCrossCorrelation_simplexThreeTwoCodebook :
    maxCrossCorrelation simplexThreeTwoCodebook = 1 / 2 := by
  rw [← welchBound_three_two, maxCrossCorrelation_eq_welchBound_iff _ (by omega : 2 < 3)]
  intro i j hij
  rw [welchBound_three_two]
  exact norm_codebookInner_simplexThreeTwoCodebook_of_ne hij

/-- `simplexThreeTwoCodebook` is a Minimum Welch Bound Equality codebook. -/
theorem isMWBECodebook_simplexThreeTwoCodebook :
    IsMWBECodebook simplexThreeTwoCodebook :=
  ⟨by omega, maxCrossCorrelation_simplexThreeTwoCodebook.trans welchBound_three_two.symm⟩

/-- A non-optimal codebook of `3` pairwise non-collinear unit vectors in `ℂ^2`:
`((1, 0), (0, 1), (1/√2, 1/√2))`. -/
noncomputable def nonOptimalThreeTwoCodebook : ComplexCodebook 3 2 where
  codeword
    | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0]
    | ⟨1, _⟩ => WithLp.toLp 2 ![0, 1]
    | ⟨2, _⟩ => WithLp.toLp 2 ![⟨Real.sqrt (1 / 2), 0⟩, ⟨Real.sqrt (1 / 2), 0⟩]
  norm_codeword := by
    intro i
    have hsq : ∀ v : EuclideanSpace ℂ (Fin 2), ‖v‖ ^ 2 = 1 → ‖v‖ = 1 := fun v hv ↦ by
      nlinarith [norm_nonneg v]
    fin_cases i
    · apply hsq; simp [EuclideanSpace.norm_sq_eq]
    · apply hsq; simp [EuclideanSpace.norm_sq_eq]
    · apply hsq
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, norm_invSqrtTwo_val]
      nlinarith [sq_sqrt_half]

/-- `nonOptimalThreeTwoCodebook` strictly exceeds the Welch bound `1 / 2` and therefore fails
`IsMWBECodebook`. -/
theorem not_isMWBECodebook_nonOptimalThreeTwoCodebook :
    ¬ IsMWBECodebook nonOptimalThreeTwoCodebook := by
  intro ⟨_, hmax⟩
  have h02 : codebookInner nonOptimalThreeTwoCodebook 0 2 = ⟨Real.sqrt (1 / 2), 0⟩ := by
    simp only [codebookInner_def, Fin.sum_univ_two, nonOptimalThreeTwoCodebook,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    apply Complex.ext <;> simp
  have hle : ‖codebookInner nonOptimalThreeTwoCodebook 0 2‖ ≤
      maxCrossCorrelation nonOptimalThreeTwoCodebook :=
    le_maxCrossCorrelation nonOptimalThreeTwoCodebook (by decide)
  rw [h02, norm_invSqrtTwo_val, hmax, welchBound_three_two] at hle
  have hsq : Real.sqrt (1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Standard orthonormal basis codebook in `ℂ^2` (`N = K = 2`), demonstrating sharpness of the
strict overcompleteness condition `K < N`. -/
noncomputable def orthonormalTwoTwoCodebook : ComplexCodebook 2 2 where
  codeword
    | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0]
    | ⟨1, _⟩ => WithLp.toLp 2 ![0, 1]
  norm_codeword := by
    intro i
    have hsq : ∀ v : EuclideanSpace ℂ (Fin 2), ‖v‖ ^ 2 = 1 → ‖v‖ = 1 := fun v hv ↦ by
      nlinarith [norm_nonneg v]
    fin_cases i <;> (apply hsq; simp [EuclideanSpace.norm_sq_eq])

/-- The orthonormal codebook `orthonormalTwoTwoCodebook` has zero off-diagonal cross-correlation,
matching `welchBound 2 2 = 0`. -/
theorem maxCrossCorrelation_orthonormalTwoTwoCodebook :
    maxCrossCorrelation orthonormalTwoTwoCodebook = 0 := by
  refine le_antisymm ?_ (maxCrossCorrelation_nonneg _)
  rw [maxCrossCorrelation_le_iff _ (by omega : 2 ≤ 2) le_rfl]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp [codebookInner_def, Fin.sum_univ_two, orthonormalTwoTwoCodebook]
  · simp [codebookInner_def, Fin.sum_univ_two, orthonormalTwoTwoCodebook]
  · exact absurd rfl hij

/-- The `(K + 1, K)` harmonic simplex codebook for `1 ≤ K`, obtained by dropping the DC column
from the `(K + 1) × (K + 1)` discrete Fourier transform matrix and normalizing by `1 / √K`. -/
noncomputable def harmonicSimplexCodebook (K : ℕ) (hK : 1 ≤ K) : ComplexCodebook (K + 1) K where
  codeword i := WithLp.toLp 2 fun r : Fin K ↦
    ((Real.sqrt K : ℝ) : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * ((i : ℕ) : ℂ) * (((r : ℕ) + 1 : ℕ) : ℂ) /
        ((K + 1 : ℕ) : ℂ))
  norm_codeword i := by
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
    have hsq : ‖WithLp.toLp 2 (fun r : Fin K ↦
        ((Real.sqrt K : ℝ) : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * ((i : ℕ) : ℂ) * (((r : ℕ) + 1 : ℕ) : ℂ) /
            ((K + 1 : ℕ) : ℂ)))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ r : Fin K,
          ‖((Real.sqrt K : ℝ) : ℂ)⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * ((i : ℕ) : ℂ) * (((r : ℕ) + 1 : ℕ) : ℂ) /
              ((K + 1 : ℕ) : ℂ))‖ ^ 2 = (K : ℝ)⁻¹ := fun r ↦ by
        have hexp_norm :
            ‖Complex.exp (2 * Real.pi * Complex.I * ((i : ℕ) : ℂ) * (((r : ℕ) + 1 : ℕ) : ℂ) /
              ((K + 1 : ℕ) : ℂ))‖ = 1 := by
          have harg :
              2 * Real.pi * Complex.I * ((i : ℕ) : ℂ) * (((r : ℕ) + 1 : ℕ) : ℂ) /
                ((K + 1 : ℕ) : ℂ) =
                ((2 * Real.pi * (i : ℝ) * (((r : ℕ) + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
                  Complex.I := by
            push_cast
            ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp_norm, mul_one, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hK_pos.le]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_inv_cancel₀ hK_pos.ne']
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun r : Fin K ↦
      ((Real.sqrt K : ℝ) : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * ((i : ℕ) : ℂ) * (((r : ℕ) + 1 : ℕ) : ℂ) /
          ((K + 1 : ℕ) : ℂ))))]

private lemma star_exp_ofReal_mul_I (x : ℝ) :
    star (Complex.exp ((x : ℂ) * Complex.I)) = Complex.exp (((-x : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

/-- Every `(K + 1, K)` harmonic simplex codebook (`1 ≤ K`) achieves Minimum Welch Bound Equality. -/
theorem isMWBECodebook_harmonicSimplexCodebook (K : ℕ) (hK : 1 ≤ K) :
    IsMWBECodebook (harmonicSimplexCodebook K hK) := by
  rw [isMWBECodebook_iff_forall_norm_codebookInner_eq]
  refine ⟨Nat.lt_succ_self K, fun i j hij ↦ ?_⟩
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hKp1_pos : (0 : ℝ) < (K + 1 : ℕ) := by positivity
  let θ : ℝ := 2 * Real.pi * ((i : ℝ) - (j : ℝ)) / ((K + 1 : ℕ) : ℝ)
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hz_pow : ∀ m : ℕ,
      z ^ m = Complex.exp (((2 * Real.pi * ((i : ℝ) - (j : ℝ)) * (m : ℝ) /
        ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := fun m ↦ by
    dsimp [z, θ]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hz_Kp1 : z ^ (K + 1) = 1 := by
    rw [hz_pow (K + 1)]
    have harg :
        ((2 * Real.pi * ((i : ℝ) - (j : ℝ)) * ((K + 1 : ℕ) : ℝ) /
          ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I =
          (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have : ((K + 1 : ℕ) : ℝ) ≠ 0 := hKp1_pos.ne'
      have hdiv : 2 * Real.pi * ((i : ℝ) - (j : ℝ)) * ((K + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) =
          ((i : ℝ) - (j : ℝ)) * (2 * Real.pi) := by
        field_simp [this]
      rw [hdiv]
      push_cast
      ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hz_ne_one : z ≠ 1 := by
    intro hz1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hz1
    have hre : (θ : ℂ) * Complex.I = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
    have hquot : ((i : ℝ) - (j : ℝ)) / ((K + 1 : ℕ) : ℝ) = (n : ℝ) := by
      have hmul : (θ : ℂ) = (n : ℂ) * (2 * Real.pi) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        calc
          (θ : ℂ) * Complex.I = (n : ℂ) * (2 * Real.pi * Complex.I) := hre
          _ = (n : ℂ) * (2 * Real.pi) * Complex.I := by ring
      have hmulR : θ = (n : ℝ) * (2 * Real.pi) := by exact_mod_cast hmul
      dsimp [θ] at hmulR
      have h2pi : 2 * Real.pi ≠ 0 := by positivity
      apply mul_left_cancel₀ h2pi
      calc
        2 * Real.pi * (((i : ℝ) - (j : ℝ)) / ((K + 1 : ℕ) : ℝ)) = θ := by
          dsimp [θ]; ring
        _ = (n : ℝ) * (2 * Real.pi) := hmulR
        _ = 2 * Real.pi * (n : ℝ) := by ring
    have hint : (i : ℤ) - (j : ℤ) = n * ((K + 1 : ℕ) : ℤ) := by
      have hreal : (i : ℝ) - (j : ℝ) = (n : ℝ) * ((K + 1 : ℕ) : ℝ) := by
        exact (div_eq_iff hKp1_pos.ne').mp hquot
      exact_mod_cast hreal
    have hi_lt : (i : ℤ) < (K + 1 : ℕ) := by exact_mod_cast i.isLt
    have hj_lt : (j : ℤ) < (K + 1 : ℕ) := by exact_mod_cast j.isLt
    have hi_nn : (0 : ℤ) ≤ i := Nat.cast_nonneg _
    have hj_nn : (0 : ℤ) ≤ j := Nat.cast_nonneg _
    have hij_ne : (i : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hij)
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · have : n ≤ -1 := by omega
      have : n * ((K + 1 : ℕ) : ℤ) ≤ -1 * ((K + 1 : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_right this (by positivity)
      omega
    · rw [zero_mul] at hint
      exact hij_ne hint
    · have : 1 ≤ n := by omega
      have : 1 * ((K + 1 : ℕ) : ℤ) ≤ n * ((K + 1 : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_right this (by positivity)
      omega
  have hgeom : (∑ m ∈ Finset.range (K + 1), z ^ m) = 0 := by
    rw [geom_sum_eq hz_ne_one, hz_Kp1, sub_self, zero_div]
  have hsum_fin : (∑ r : Fin K, z ^ ((r : ℕ) + 1)) = -1 := by
    have hsplit : (∑ m ∈ Finset.range (K + 1), z ^ m) =
        z ^ 0 + ∑ r ∈ Finset.range K, z ^ (r + 1) := by
      rw [Finset.sum_range_succ']
      ring
    rw [hsplit, pow_zero, ← Fin.sum_univ_eq_sum_range] at hgeom
    exact eq_neg_of_add_eq_zero_right hgeom
  have hinner : codebookInner (harmonicSimplexCodebook K hK) i j =
      (((K : ℝ)⁻¹ : ℝ) : ℂ) * (-1) := by
    rw [codebookInner_def]
    have hterm : ∀ r : Fin K,
        (harmonicSimplexCodebook K hK).codeword i r *
          star ((harmonicSimplexCodebook K hK).codeword j r) =
          (((K : ℝ)⁻¹ : ℝ) : ℂ) * z ^ ((r : ℕ) + 1) := fun r ↦ by
      simp only [harmonicSimplexCodebook]
      have harg_i :
          2 * Real.pi * Complex.I * ((i : ℕ) : ℂ) * (((r : ℕ) + 1 : ℕ) : ℂ) /
            ((K + 1 : ℕ) : ℂ) =
            ((2 * Real.pi * (i : ℝ) * (((r : ℕ) + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
              Complex.I := by
        push_cast; ring
      have harg_j :
          2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) * (((r : ℕ) + 1 : ℕ) : ℂ) /
            ((K + 1 : ℕ) : ℂ) =
            ((2 * Real.pi * (j : ℝ) * (((r : ℕ) + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
              Complex.I := by
        push_cast; ring
      rw [← Complex.ofReal_inv, harg_i, harg_j, star_mul', star_exp_ofReal_mul_I,
        Complex.star_def, Complex.conj_ofReal, hz_pow ((r : ℕ) + 1)]
      have hsqrt_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
      have hscale : (((Real.sqrt K : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt K : ℝ)⁻¹ : ℝ) : ℂ) =
          (((K : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        field_simp [hsqrt_pos.ne', hK_pos.ne']
        exact (Real.sq_sqrt hK_pos.le).symm
      have hexp_mul :
          Complex.exp (((2 * Real.pi * (i : ℝ) * (((r : ℕ) + 1 : ℕ) : ℝ) /
            ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(2 * Real.pi * (j : ℝ) * (((r : ℕ) + 1 : ℕ) : ℝ) /
            ((K + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * Real.pi * ((i : ℝ) - (j : ℝ)) * (((r : ℕ) + 1 : ℕ) : ℝ) /
            ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring
      calc
        _ = ((((Real.sqrt K : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt K : ℝ)⁻¹ : ℝ) : ℂ)) *
              (Complex.exp (((2 * Real.pi * (i : ℝ) * (((r : ℕ) + 1 : ℕ) : ℝ) /
                ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((-(2 * Real.pi * (j : ℝ) * (((r : ℕ) + 1 : ℕ) : ℝ) /
                ((K + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)) := by ring
        _ = (((K : ℝ)⁻¹ : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * ((i : ℝ) - (j : ℝ)) * (((r : ℕ) + 1 : ℕ) : ℝ) /
                ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by rw [hscale, hexp_mul]
    simp only [hterm, ← Finset.mul_sum, hsum_fin]
  have hwelch : welchBound (K + 1) K = (K : ℝ)⁻¹ := by
    rw [welchBound_def]
    have hnum : (((K + 1 : ℕ) : ℝ) - (K : ℝ)) / ((((K + 1 : ℕ) : ℝ) - 1) * (K : ℝ)) =
        ((K : ℝ)⁻¹) ^ 2 := by
      push_cast
      field_simp [hK_pos.ne']
      ring
    rw [hnum, Real.sqrt_sq (inv_nonneg.mpr hK_pos.le)]
  rw [hinner, hwelch, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hK_pos.le),
    norm_neg, norm_one, mul_one]

end MWBEAndWitnesses

/-! ### Asymptotic Welch Optimality for Codebook Sequences -/

section AsymptoticOptimality

/-- A sequence of complex unit-norm codebooks `C n : ComplexCodebook (N n) (K n)` is
*asymptotically optimal* (with respect to the Welch bound) if the ratio
`welchBound (N n) (K n) / maxCrossCorrelation (C n)` tends to `1` as `n → ∞`. -/
def IsAsymptoticallyOptimalCodebookFamily (N K : ℕ → ℕ)
    (C : ∀ n, ComplexCodebook (N n) (K n)) : Prop :=
  Filter.Tendsto (fun n ↦ welchBound (N n) (K n) / maxCrossCorrelation (C n))
    Filter.atTop (nhds 1)

/-- Definitional unfolding of `InformationTheory.IsAsymptoticallyOptimalCodebookFamily`. -/
theorem isAsymptoticallyOptimalCodebookFamily_def (N K : ℕ → ℕ)
    (C : ∀ n, ComplexCodebook (N n) (K n)) :
    IsAsymptoticallyOptimalCodebookFamily N K C =
      Filter.Tendsto (fun n ↦ welchBound (N n) (K n) / maxCrossCorrelation (C n))
        Filter.atTop (nhds 1) := rfl

/-- Equivalence characterization of `InformationTheory.IsAsymptoticallyOptimalCodebookFamily`. -/
@[simp, grind =]
theorem isAsymptoticallyOptimalCodebookFamily_iff (N K : ℕ → ℕ)
    (C : ∀ n, ComplexCodebook (N n) (K n)) :
    IsAsymptoticallyOptimalCodebookFamily N K C ↔
      Filter.Tendsto (fun n ↦ welchBound (N n) (K n) / maxCrossCorrelation (C n))
        Filter.atTop (nhds 1) := Iff.rfl

/-- Asymptotic Welch optimality is equivalent to the reciprocal ratio
`maxCrossCorrelation (C n) / welchBound (N n) (K n)` tending to `1`. -/
theorem isAsymptoticallyOptimalCodebookFamily_iff_inv_tendsto (N K : ℕ → ℕ)
    (C : ∀ n, ComplexCodebook (N n) (K n)) :
    IsAsymptoticallyOptimalCodebookFamily N K C ↔
      Filter.Tendsto (fun n ↦ maxCrossCorrelation (C n) / welchBound (N n) (K n))
        Filter.atTop (nhds 1) := by
  rw [isAsymptoticallyOptimalCodebookFamily_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hinv := h.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr fun n ↦ ?_
    exact inv_div _ _
  · have hinv := h.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr fun n ↦ ?_
    rw [inv_div]

/-- Any sequence of codebooks that is eventually MWBE is asymptotically optimal. -/
theorem isAsymptoticallyOptimalCodebookFamily_of_eventually_isMWBECodebook
    (N K : ℕ → ℕ) (C : ∀ n, ComplexCodebook (N n) (K n))
    (hevent : ∀ᶠ n in Filter.atTop, IsMWBECodebook (C n)) :
    IsAsymptoticallyOptimalCodebookFamily N K C := by
  rw [isAsymptoticallyOptimalCodebookFamily_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hevent] with n ⟨hKN, hmax⟩
  have hK : 1 ≤ K n := one_le_dim_of_nonempty (C n) (by omega)
  have hpos : 0 < welchBound (N n) (K n) := welchBound_pos hK hKN
  rw [hmax, div_self hpos.ne']

/-- The growing-dimension family of `(n + 2, n + 1)` harmonic simplex codebooks is
asymptotically optimal with respect to the Welch bound. -/
theorem isAsymptoticallyOptimalCodebookFamily_harmonicSimplex :
    IsAsymptoticallyOptimalCodebookFamily (fun n ↦ n + 2) (fun n ↦ n + 1)
      (fun n ↦ harmonicSimplexCodebook (n + 1) (Nat.succ_pos n)) :=
  isAsymptoticallyOptimalCodebookFamily_of_eventually_isMWBECodebook _ _ _
    (Filter.Eventually.of_forall fun n ↦ isMWBECodebook_harmonicSimplexCodebook (n + 1)
      (Nat.succ_pos n))

end AsymptoticOptimality

end InformationTheory
