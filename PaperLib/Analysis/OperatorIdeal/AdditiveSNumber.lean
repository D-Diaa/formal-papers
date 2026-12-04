module

public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Basic
public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Duality
public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.KolmogorovCalculus
public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Pietsch
public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Separation
public import TauCeti.Analysis.Normed.Operator.SNumbers.Approximation

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Additive $s$-Number Sequences, Prefix Sums, and Quasi-Normed Banach Operator Ideals

This module develops additive $s$-number sequences in the sense of Pietsch, their finite prefix
sums $K_k^{(s)}(T) = \sum_{j < k} s_j(T)$, and universe-polymorphic quasi-normed Banach operator
ideals under standard Lean axioms.

1. **Additive $s$-number sequences**: `OperatorIdeal.IsAdditiveSNumberSequence` extends
   `TauCeti.SNumbers.IsSNumberSequence` with mixed-index subadditivity
   $s_{m+n}(S + T) \le s_m(S) + s_n(T)$. All three classical scales—approximation numbers
   (`TauCeti.SNumbers.approximation`), Kolmogorov numbers (`TauCeti.SNumbers.kolmogorov`, over a
   complete scalar field), and Gelfand numbers (`TauCeti.SNumbers.gelfand`)—are additive.
2. **Prefix sums and rank-one normalization**: `OperatorIdeal.sNumberPrefixSum` defines
   $K_k^{(s)}(T) = \sum_{j < k} s_j(T)$ with monotonicity, homogeneity, two-sided ideal
   inequalities, $k$-Lipschitz continuity in operator norm, the factor-$2$ prefix-sum
   subadditivity bound $K_k^{(s)}(S + T) \le 2 (K_k^{(s)}(S) + K_k^{(s)}(T))$, and exact
   rank-one evaluation $K_k^{(s)}(f \otimes y) = \|f\| \|y\|$ ($k \ge 1$) via
   `LinearMap.rank_smulRight_le_one` and `ContinuousLinearMap.rank_smulRight_le_one`.
3. **Banach operator ideals and quasi-norms**: `OperatorIdeal.BanachOperatorIdeal` packages
   universe-polymorphic ideals of bounded operators between Banach spaces containing all rank-one
   maps, together with `OperatorIdeal.IsClosedBanachIdeal` (implying completeness of each ideal
   submodule and containment of finite-rank and approximable operators over a complete field),
   `OperatorIdeal.BanachIdealQuasiNorm` (Pietsch's quasi-norm axioms with rank-one normalization
   and quasi-triangle constant $c \ge 1$), Pietsch's automatic norm domination $\|T\| \le Q(T)$ via
   Hahn–Banach (`OperatorIdeal.BanachIdealQuasiNorm.norm_le_of_mem`), and
   `OperatorIdeal.IsCompleteBanachIdeal`.
4. **Concrete witnesses**: the full bounded operator ideal `OperatorIdeal.boundedOperatorIdeal`
   with both its operator norm (`OperatorIdeal.operatorNormQuasiNorm`) and its complete prefix-sum
   quasi-norms (`OperatorIdeal.prefixSumQuasiNorm`, $c = 2$), the closed approximable ideal
   `OperatorIdeal.approximableOperatorIdeal`, exact evaluation on `EuclideanSpace ℂ (Fin 2)`, and
   a rank-one sum pair on $\ell_1^2(\mathbb{R}) \to \ell_\infty^2(\mathbb{R})$ demonstrating strict
   failure of $1$-subadditivity ($K_2^{(s)}(S + T) = 3 > 2 = K_2^{(s)}(S) + K_2^{(s)}(T)$) for
   approximation, Kolmogorov, and Gelfand numbers.

## Main declarations

* `LinearMap.rank_smulRight_le_one`, `ContinuousLinearMap.rank_smulRight_le_one`: rank at most one
  for rank-one linear and continuous linear maps.
* `OperatorIdeal.IsAdditiveSNumberSequence`,
  `OperatorIdeal.IsAdditiveSNumberSequence.of_add_index_le`,
  `OperatorIdeal.isAdditiveSNumberSequence_approximation`,
  `OperatorIdeal.isAdditiveSNumberSequence_kolmogorov`,
  `OperatorIdeal.isAdditiveSNumberSequence_gelfand`: additive $s$-number sequences and their
  classical instances.
* `OperatorIdeal.sNumberPrefixSum`, `OperatorIdeal.sNumberPrefixSum_add_le`,
  `OperatorIdeal.sNumberPrefixSum_smulRight`, `OperatorIdeal.abs_sNumberPrefixSum_sub_le`:
  prefix sums of $s$-numbers, factor-$2$ subadditivity, and rank-one evaluation.
* `OperatorIdeal.BanachOperatorIdeal`, `OperatorIdeal.IsClosedBanachIdeal`,
  `OperatorIdeal.BanachOperatorIdeal.finiteRank_mem`,
  `OperatorIdeal.IsClosedBanachIdeal.completeSpace_submodule`,
  `OperatorIdeal.BanachIdealQuasiNorm`, `OperatorIdeal.BanachIdealQuasiNorm.norm_le_of_mem`,
  `OperatorIdeal.IsCompleteBanachIdeal`: Banach operator ideals, quasi-norms, completeness, and
  Pietsch's automatic norm domination.
* `OperatorIdeal.boundedOperatorIdeal`, `OperatorIdeal.operatorNormQuasiNorm`,
  `OperatorIdeal.prefixSumQuasiNorm`, `OperatorIdeal.approximableOperatorIdeal`,
  `OperatorIdeal.sNumberPrefixSum_id_euclidFinTwo`,
  `OperatorIdeal.exists_sNumberPrefixSum_add_gt_add_piLpFinTwo`,
  `OperatorIdeal.exists_prefixSumQuasiNorm_add_gt_add`: concrete witnesses and strict
  quasi-triangle separation.
-/

public section

open scoped NNReal

universe u v

namespace LinearMap

/-- Every rank-one linear map `f.smulRight y` has rank at most `1`. -/
theorem rank_smulRight_le_one {𝕜 E F : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] (f : E →ₗ[𝕜] 𝕜) (y : F) :
    LinearMap.rank (f.smulRight y) ≤ 1 := by
  refine (Submodule.rank_mono ?_).trans (by simpa using rank_span_le ({y} : Set F))
  rintro z ⟨x, rfl⟩
  exact Submodule.smul_mem _ (f x) (Submodule.subset_span (Set.mem_singleton y))

end LinearMap

namespace ContinuousLinearMap

/-- Every continuous rank-one operator `f.smulRight y` has rank at most `1`. -/
theorem rank_smulRight_le_one {𝕜 E F : Type*} [DivisionRing 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] [ContinuousSMul 𝕜 F] (f : StrongDual 𝕜 E) (y : F) :
    (f.smulRight y).rank ≤ 1 :=
  LinearMap.rank_smulRight_le_one f.toLinearMap y

end ContinuousLinearMap

namespace OperatorIdeal

open TauCeti.SNumbers

section Additive

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]

/-- An `s`-number sequence is **additive** in the sense of Pietsch when it satisfies
mixed-index subadditivity `s (S + T) (m + n) ≤ s S m + s T n`. -/
structure IsAdditiveSNumberSequence (s : SNumberFamily 𝕜) : Prop extends IsSNumberSequence s where
  /-- Mixed-index subadditivity `s (S + T) (m + n) ≤ s S m + s T n`. -/
  add_index_le : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (S T : X →L[𝕜] Y) (m n : ℕ),
    s (S + T) (m + n) ≤ s S m + s T n

/-- Construct an additive `s`-number sequence directly from the norm, antitonicity,
mixed-index subadditivity, two-sided ideal, rank-vanishing, and Euclidean normalization
axioms; the single-index perturbation bound `add_le` follows from `add_index_le` at `(n, 0)`. -/
theorem IsAdditiveSNumberSequence.of_add_index_le {s : SNumberFamily 𝕜}
    (norm : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y), s T 0 = ‖T‖₊)
    (antitone : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y), Antitone (s T))
    (add_index_le : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (S T : X →L[𝕜] Y) (m n : ℕ),
      s (S + T) (m + n) ≤ s S m + s T n)
    (comp_le : ∀ {W X Y Z : Type u}
      [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
      (B : Y →L[𝕜] Z) (T : X →L[𝕜] Y) (A : W →L[𝕜] X) (n : ℕ),
      s (B ∘L T ∘L A) n ≤ ‖B‖₊ * s T n * ‖A‖₊)
    (eq_zero_of_rank_le : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {T : X →L[𝕜] Y} {n : ℕ},
      T.rank ≤ n → s T n = 0)
    (normalize : ∀ n : ℕ, s (ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin (n + 1)))) n = 1) :
    IsAdditiveSNumberSequence s where
  norm := norm
  antitone := antitone
  add_le S T n := by simpa [norm T] using add_index_le S T n 0
  comp_le := comp_le
  eq_zero_of_rank_le := eq_zero_of_rank_le
  normalize := normalize
  add_index_le := add_index_le

namespace IsAdditiveSNumberSequence

variable {s : SNumberFamily 𝕜} (hs : IsAdditiveSNumberSequence s)

include hs

variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Even-index specialization of mixed-index subadditivity: `s (S + T) (2 * k) ≤ s S k + s T k`. -/
theorem add_even_le (S T : X →L[𝕜] Y) (k : ℕ) :
    s (S + T) (2 * k) ≤ s S k + s T k := by
  simpa only [two_mul] using hs.add_index_le S T k k

/-- Odd-index specialization of mixed-index subadditivity:
`s (S + T) (2 * k + 1) ≤ s S k + s T k`. -/
theorem add_odd_le (S T : X →L[𝕜] Y) (k : ℕ) :
    s (S + T) (2 * k + 1) ≤ s S k + s T k :=
  (hs.antitone (S + T) (Nat.le_succ (2 * k))).trans (hs.add_even_le S T k)

/-- Halved-index subadditivity `s (S + T) j ≤ s S (j / 2) + s T (j / 2)` for all `j : ℕ`. -/
theorem add_div_two_le (S T : X →L[𝕜] Y) (j : ℕ) :
    s (S + T) j ≤ s S (j / 2) + s T (j / 2) := by
  rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
  · simpa [Nat.mul_div_right _ (by omega : 0 < 2)] using hs.add_even_le S T q
  · simpa [show (2 * q + 1) / 2 = q by omega] using hs.add_odd_le S T q

end IsAdditiveSNumberSequence

/-- Approximation numbers form an additive `s`-number sequence over every nontrivially normed
field. -/
theorem isAdditiveSNumberSequence_approximation :
    IsAdditiveSNumberSequence (approximation (𝕜 := 𝕜)) where
  toIsSNumberSequence := isSNumberSequence_approximation
  add_index_le S T m n := by
    simpa only [approximation_apply] using ContinuousLinearMap.singularValue_add_index_le S T m n

/-- Kolmogorov numbers form an additive `s`-number sequence over every complete nontrivially
normed field. -/
theorem isAdditiveSNumberSequence_kolmogorov [CompleteSpace 𝕜] :
    IsAdditiveSNumberSequence (kolmogorov (𝕜 := 𝕜)) where
  toIsSNumberSequence := isSNumberSequence_kolmogorov
  add_index_le S T m n := by
    simpa only [kolmogorov_apply] using ContinuousLinearMap.kolmogorovNumber_add_index_le S T m n

/-- Gelfand numbers form an additive `s`-number sequence over every nontrivially normed field. -/
theorem isAdditiveSNumberSequence_gelfand :
    IsAdditiveSNumberSequence (gelfand (𝕜 := 𝕜)) where
  toIsSNumberSequence := isSNumberSequence_gelfand
  add_index_le S T m n := by
    simpa only [gelfand_apply] using ContinuousLinearMap.gelfandNumber_add_index_le S T m n

end Additive

section PrefixSum

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]

/-- The `k`-th prefix sum `∑ j ∈ Finset.range k, s T j` of an `s`-number sequence `s`. -/
noncomputable def sNumberPrefixSum (s : SNumberFamily 𝕜) {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) (k : ℕ) : ℝ≥0 :=
  ∑ j ∈ Finset.range k, s T j

/-- Definitional formula for `TauCeti.SNumbers.sNumberPrefixSum`. -/
theorem sNumberPrefixSum_def (s : SNumberFamily 𝕜) {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) (k : ℕ) :
    sNumberPrefixSum s T k = ∑ j ∈ Finset.range k, s T j := by
  rw [sNumberPrefixSum]

/-- The zeroth prefix sum vanishes. -/
@[simp]
theorem sNumberPrefixSum_zero (s : SNumberFamily 𝕜) {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) : sNumberPrefixSum s T 0 = 0 := by
  simp [sNumberPrefixSum_def]

/-- Successor recurrence for `sNumberPrefixSum`. -/
theorem sNumberPrefixSum_succ (s : SNumberFamily 𝕜) {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) (k : ℕ) :
    sNumberPrefixSum s T (k + 1) = sNumberPrefixSum s T k + s T k := by
  rw [sNumberPrefixSum_def, sNumberPrefixSum_def, Finset.sum_range_succ]

/-- Prefix sums increase monotonically with the index `k`. -/
theorem monotone_sNumberPrefixSum (s : SNumberFamily 𝕜) {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) : Monotone (sNumberPrefixSum s T) := by
  intro _ _ hkl
  rw [sNumberPrefixSum_def, sNumberPrefixSum_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hkl)

section SNumberSequence

variable {s : SNumberFamily 𝕜} (hs : IsSNumberSequence s)
variable {W X Y Z : Type u}
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

include hs

/-- The first prefix sum of an `s`-number sequence equals the operator norm `‖T‖₊`. -/
@[simp]
theorem sNumberPrefixSum_one (T : X →L[𝕜] Y) : sNumberPrefixSum s T 1 = ‖T‖₊ := by
  simp [sNumberPrefixSum_succ, hs.norm]

/-- Every prefix sum of the zero operator vanishes. -/
@[simp]
theorem zero_sNumberPrefixSum (k : ℕ) :
    sNumberPrefixSum s (0 : X →L[𝕜] Y) k = 0 := by
  simp [sNumberPrefixSum_def, hs.zero]

/-- For `k > 0`, the prefix sum dominates the operator norm `‖T‖₊`. -/
theorem nnnorm_le_sNumberPrefixSum (T : X →L[𝕜] Y) {k : ℕ} (hk : 0 < k) :
    ‖T‖₊ ≤ sNumberPrefixSum s T k :=
  (sNumberPrefixSum_one hs T) ▸ monotone_sNumberPrefixSum s T hk

/-- Scalar homogeneity of prefix sums:
`sNumberPrefixSum s (c • T) k = ‖c‖₊ * sNumberPrefixSum s T k`. -/
@[simp]
theorem sNumberPrefixSum_smul (c : 𝕜) (T : X →L[𝕜] Y) (k : ℕ) :
    sNumberPrefixSum s (c • T) k = ‖c‖₊ * sNumberPrefixSum s T k := by
  simp [sNumberPrefixSum_def, hs.smul, Finset.mul_sum]

/-- Negation invariance of prefix sums. -/
@[simp]
theorem sNumberPrefixSum_neg (T : X →L[𝕜] Y) (k : ℕ) :
    sNumberPrefixSum s (-T) k = sNumberPrefixSum s T k := by
  simp [sNumberPrefixSum_def, hs.neg]

/-- Two-sided ideal inequality for prefix sums:
`sNumberPrefixSum s (B ∘L T ∘L A) k ≤ ‖B‖₊ * sNumberPrefixSum s T k * ‖A‖₊`. -/
theorem sNumberPrefixSum_comp_le (B : Y →L[𝕜] Z) (T : X →L[𝕜] Y) (A : W →L[𝕜] X) (k : ℕ) :
    sNumberPrefixSum s (B ∘L T ∘L A) k ≤ ‖B‖₊ * sNumberPrefixSum s T k * ‖A‖₊ := by
  simp only [sNumberPrefixSum_def, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ hs.comp_le B T A j

/-- Left composition bound for prefix sums:
`sNumberPrefixSum s (B ∘L T) k ≤ ‖B‖₊ * sNumberPrefixSum s T k`. -/
theorem sNumberPrefixSum_comp_left_le (B : Y →L[𝕜] Z) (T : X →L[𝕜] Y) (k : ℕ) :
    sNumberPrefixSum s (B ∘L T) k ≤ ‖B‖₊ * sNumberPrefixSum s T k := by
  simp only [sNumberPrefixSum_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ hs.comp_le_left B T j

/-- Right composition bound for prefix sums:
`sNumberPrefixSum s (T ∘L A) k ≤ sNumberPrefixSum s T k * ‖A‖₊`. -/
theorem sNumberPrefixSum_comp_right_le (T : X →L[𝕜] Y) (A : W →L[𝕜] X) (k : ℕ) :
    sNumberPrefixSum s (T ∘L A) k ≤ sNumberPrefixSum s T k * ‖A‖₊ := by
  simp only [sNumberPrefixSum_def, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ hs.comp_le_right T A j

/-- Upper bound by `k * ‖T‖₊`. -/
theorem sNumberPrefixSum_le_mul_nnnorm (T : X →L[𝕜] Y) (k : ℕ) :
    sNumberPrefixSum s T k ≤ k * ‖T‖₊ := by
  simpa [sNumberPrefixSum_def] using
    Finset.sum_le_sum fun j (_ : j ∈ Finset.range k) ↦ hs.le_nnnorm T j

/-- Lipschitz bound for prefix sums:
`|(sNumberPrefixSum s S k : ℝ) - sNumberPrefixSum s T k| ≤ k * ‖S - T‖`. -/
theorem abs_sNumberPrefixSum_sub_le (S T : X →L[𝕜] Y) (k : ℕ) :
    |(sNumberPrefixSum s S k : ℝ) - sNumberPrefixSum s T k| ≤ k * ‖S - T‖ := by
  simp only [sNumberPrefixSum_def, NNReal.coe_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Finset.range k, |(s S j : ℝ) - s T j|
      ≤ ∑ _ ∈ Finset.range k, ‖S - T‖ :=
        Finset.sum_le_sum fun j _ ↦ hs.abs_sub_le S T j
    _ = k * ‖S - T‖ := by simp

/-- The `k`-th prefix sum is `k`-Lipschitz in the operator norm. -/
theorem lipschitzWith_sNumberPrefixSum (k : ℕ) :
    LipschitzWith k fun T : X →L[𝕜] Y ↦ sNumberPrefixSum s T k :=
  LipschitzWith.of_dist_le_mul fun S T ↦ by
    simpa [NNReal.dist_eq, dist_eq_norm] using abs_sNumberPrefixSum_sub_le hs S T k

/-- Each prefix sum depends continuously on the operator in the operator-norm topology. -/
theorem continuous_sNumberPrefixSum (k : ℕ) :
    Continuous fun T : X →L[𝕜] Y ↦ sNumberPrefixSum s T k :=
  (lipschitzWith_sNumberPrefixSum hs k).continuous

/-- For every `k > 0`, the `k`-th prefix sum of a rank-one operator `f.smulRight y` equals
`‖f‖₊ * ‖y‖₊`. -/
@[simp]
theorem sNumberPrefixSum_smulRight {k : ℕ} (hk : 0 < k) (f : StrongDual 𝕜 X) (y : Y) :
    sNumberPrefixSum s (f.smulRight y) k = ‖f‖₊ * ‖y‖₊ := by
  have h1 : s (f.smulRight y) 0 = ‖f‖₊ * ‖y‖₊ := by
    rw [hs.norm, ContinuousLinearMap.nnNorm_smulRight_apply]
  have htail : ∀ j ∈ Finset.range k, j ≠ 0 → s (f.smulRight y) j = 0 := fun j _ hj ↦
    hs.eq_zero_of_rank_le <|
      (ContinuousLinearMap.rank_smulRight_le_one f y).trans (by
        exact_mod_cast Nat.pos_of_ne_zero hj)
  rw [sNumberPrefixSum_def, Finset.sum_eq_single 0]
  · exact h1
  · exact fun j hj hne ↦ htail j hj hne
  · intro h0
    exact absurd (Finset.mem_range.mpr hk) h0

end SNumberSequence

private theorem sum_range_two_mul_div_two (f : ℕ → ℝ≥0) (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k), f (j / 2) = 2 * ∑ q ∈ Finset.range k, f q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      show (2 * k + 1) / 2 = k by omega,
      show (2 * k) / 2 = k by simp [Nat.mul_div_right _ (by omega : 0 < 2)],
      Finset.sum_range_succ]
    ring

/-- **Factor-of-2 prefix-sum subadditivity**: for every additive `s`-number sequence `s`,
`sNumberPrefixSum s (S + T) k ≤ 2 * (sNumberPrefixSum s S k + sNumberPrefixSum s T k)`. -/
theorem sNumberPrefixSum_add_le {s : SNumberFamily 𝕜} (hs : IsAdditiveSNumberSequence s)
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (S T : X →L[𝕜] Y) (k : ℕ) :
    sNumberPrefixSum s (S + T) k ≤ 2 * (sNumberPrefixSum s S k + sNumberPrefixSum s T k) := by
  calc sNumberPrefixSum s (S + T) k
      = ∑ j ∈ Finset.range k, s (S + T) j := sNumberPrefixSum_def s (S + T) k
    _ ≤ ∑ j ∈ Finset.range k, (s S (j / 2) + s T (j / 2)) :=
        Finset.sum_le_sum fun j _ ↦ hs.add_div_two_le S T j
    _ ≤ ∑ j ∈ Finset.range (2 * k), (s S (j / 2) + s T (j / 2)) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_mul_of_pos_left k two_pos))
    _ = 2 * ∑ q ∈ Finset.range k, (s S q + s T q) :=
        sum_range_two_mul_div_two (fun q ↦ s S q + s T q) k
    _ = 2 * (sNumberPrefixSum s S k + sNumberPrefixSum s T k) := by
        rw [Finset.sum_add_distrib, sNumberPrefixSum_def, sNumberPrefixSum_def]

end PrefixSum

section Ideals

/-- A universe-polymorphic **Banach operator ideal** over `𝕜`: a choice of subset
`carrier ⊆ (X →L[𝕜] Y)` for all pairs of Banach spaces `X, Y : Type v` over `𝕜` containing all
continuous rank-one operators and closed under addition and two-sided composition with bounded
operators. -/
structure BanachOperatorIdeal (𝕜 : Type u) [NontriviallyNormedField 𝕜] where
  /-- The component set of operators in `X →L[𝕜] Y` belonging to the ideal. -/
  carrier : ∀ {X Y : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y], Set (X →L[𝕜] Y)
  /-- Every continuous rank-one operator `f.smulRight y` belongs to the ideal. -/
  smulRight_mem : ∀ {X Y : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (f : StrongDual 𝕜 X) (y : Y), f.smulRight y ∈ carrier
  /-- The ideal is closed under addition. -/
  add_mem : ∀ {X Y : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {S T : X →L[𝕜] Y}, S ∈ carrier → T ∈ carrier → S + T ∈ carrier
  /-- The ideal is closed under two-sided composition with bounded linear operators. -/
  comp_mem : ∀ {X₀ X Y Y₀ : Type v}
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [CompleteSpace X₀]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [CompleteSpace Y₀]
    (ζ : Y →L[𝕜] Y₀) {T : X →L[𝕜] Y} (η : X₀ →L[𝕜] X),
    T ∈ carrier → ζ ∘L T ∘L η ∈ carrier

namespace BanachOperatorIdeal

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]

/-- Two Banach operator ideals are equal when their components agree on every pair of Banach
spaces. -/
@[ext]
theorem ext {I J : BanachOperatorIdeal.{u, v} 𝕜}
    (h : ∀ {X Y : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
      I.carrier (X := X) (Y := Y) = J.carrier (X := X) (Y := Y)) : I = J := by
  cases I
  cases J
  congr
  funext X Y _ _ _ _ _ _
  exact h

variable (I : BanachOperatorIdeal.{u, v} 𝕜)
variable {X₀ X Y Y₀ : Type v}
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [CompleteSpace Y₀]

/-- The zero operator belongs to every Banach operator ideal. -/
theorem zero_mem : (0 : X →L[𝕜] Y) ∈ I.carrier := by
  simpa only [ContinuousLinearMap.zero_smulRight] using
    I.smulRight_mem (0 : StrongDual 𝕜 X) (0 : Y)

/-- Every Banach operator ideal is closed under scalar multiplication. -/
theorem smul_mem (c : 𝕜) {T : X →L[𝕜] Y} (hT : T ∈ I.carrier) : c • T ∈ I.carrier := by
  have hcomp : (c • ContinuousLinearMap.id 𝕜 Y) ∘L T ∘L ContinuousLinearMap.id 𝕜 X = c • T := by
    ext x
    simp
  rw [← hcomp]
  exact I.comp_mem _ _ hT

/-- Every Banach operator ideal is closed under negation. -/
theorem neg_mem {T : X →L[𝕜] Y} (hT : T ∈ I.carrier) : -T ∈ I.carrier := by
  simpa using I.smul_mem (-1 : 𝕜) hT

/-- Every Banach operator ideal is closed under subtraction. -/
theorem sub_mem {S T : X →L[𝕜] Y} (hS : S ∈ I.carrier) (hT : T ∈ I.carrier) :
    S - T ∈ I.carrier := by
  rw [sub_eq_add_neg]
  exact I.add_mem hS (I.neg_mem hT)

/-- Left composition with a bounded operator preserves ideal membership. -/
theorem comp_left_mem (ζ : Y →L[𝕜] Y₀) {T : X →L[𝕜] Y} (hT : T ∈ I.carrier) :
    ζ ∘L T ∈ I.carrier := by
  simpa only [ContinuousLinearMap.comp_id] using I.comp_mem ζ (ContinuousLinearMap.id 𝕜 X) hT

/-- Right composition with a bounded operator preserves ideal membership. -/
theorem comp_right_mem {T : X →L[𝕜] Y} (η : X₀ →L[𝕜] X) (hT : T ∈ I.carrier) :
    T ∘L η ∈ I.carrier := by
  simpa only [ContinuousLinearMap.id_comp] using I.comp_mem (ContinuousLinearMap.id 𝕜 Y) η hT

variable (X Y) in
/-- Each component of a Banach operator ideal is a `𝕜`-linear submodule of `X →L[𝕜] Y`. -/
def submodule : Submodule 𝕜 (X →L[𝕜] Y) where
  carrier := I.carrier
  zero_mem' := I.zero_mem
  add_mem' hS hT := I.add_mem hS hT
  smul_mem' c _ hT := I.smul_mem c hT

/-- Membership in `I.submodule X Y` is membership in `I.carrier`. -/
@[simp]
theorem mem_submodule_iff {T : X →L[𝕜] Y} : T ∈ I.submodule X Y ↔ T ∈ I.carrier :=
  Iff.rfl

/-- Over a complete scalar field, every bounded operator with finite-dimensional range belongs to
every Banach operator ideal. -/
theorem finiteRank_mem [CompleteSpace 𝕜] {T : X →L[𝕜] Y}
    (hT : (T : X →ₗ[𝕜] Y).HasFiniteRange) : T ∈ I.carrier := by
  have : FiniteDimensional 𝕜 (LinearMap.range (T : X →ₗ[𝕜] Y)) := Module.Finite.iff_fg.mpr hT
  let b := Module.finBasis 𝕜 (LinearMap.range (T : X →ₗ[𝕜] Y))
  let f (i : Fin (Module.finrank 𝕜 (LinearMap.range (T : X →ₗ[𝕜] Y)))) : StrongDual 𝕜 X :=
    (LinearMap.toContinuousLinearMap (b.coord i)) ∘L T.rangeRestrict
  have hrepr : T = ∑ i, (f i).smulRight (b i : Y) := by
    ext x
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, f,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply]
    simpa only [Submodule.coe_sum, Submodule.coe_smul,
      ContinuousLinearMap.coe_codRestrict_apply] using
      (congrArg Subtype.val (b.sum_repr (T.rangeRestrict x))).symm
  rw [hrepr]
  exact Submodule.sum_mem (I.submodule X Y) fun i _ ↦ I.smulRight_mem (f i) (b i : Y)

/-- Over a complete scalar field, every bounded operator of rank at most `n : ℕ` belongs to
every Banach operator ideal. -/
theorem mem_of_rank_le [CompleteSpace 𝕜] {T : X →L[𝕜] Y} {n : ℕ} (hT : T.rank ≤ n) :
    T ∈ I.carrier := by
  have : FiniteDimensional 𝕜 (LinearMap.range (T : X →ₗ[𝕜] Y)) :=
    Module.rank_lt_aleph0_iff.mp (hT.trans_lt Cardinal.natCast_lt_aleph0)
  exact I.finiteRank_mem (Module.Finite.iff_fg.mp inferInstance)

end BanachOperatorIdeal

/-- A Banach operator ideal is **closed** if every component `I.carrier ⊆ (X →L[𝕜] Y)` is closed
for the operator-norm topology. -/
def IsClosedBanachIdeal {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    (I : BanachOperatorIdeal.{u, v} 𝕜) : Prop :=
  ∀ {X Y : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
    IsClosed (I.carrier (X := X) (Y := Y))

/-- Definitional characterization of `OperatorIdeal.IsClosedBanachIdeal`. -/
theorem isClosedBanachIdeal_def {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    (I : BanachOperatorIdeal.{u, v} 𝕜) :
    IsClosedBanachIdeal I ↔
      ∀ {X Y : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
        IsClosed (I.carrier (X := X) (Y := Y)) :=
  Iff.rfl

/-- Unfolding characterization of `OperatorIdeal.IsClosedBanachIdeal`. -/
@[simp]
theorem isClosedBanachIdeal_iff {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {I : BanachOperatorIdeal.{u, v} 𝕜} :
    IsClosedBanachIdeal I ↔
      ∀ {X Y : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
        IsClosed (I.carrier (X := X) (Y := Y)) :=
  Iff.rfl

namespace IsClosedBanachIdeal

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {I : BanachOperatorIdeal.{u, v} 𝕜}

/-- Each component of a closed Banach operator ideal is closed in operator norm. -/
theorem isClosed (hI : IsClosedBanachIdeal I) {X Y : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] :
    IsClosed (I.carrier (X := X) (Y := Y)) :=
  hI

/-- Every component submodule of a closed Banach operator ideal is a complete normed space
under the induced operator norm. -/
theorem completeSpace_submodule (hI : IsClosedBanachIdeal I) (X Y : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] :
    CompleteSpace (I.submodule X Y) :=
  (hI.isClosed (X := X) (Y := Y)).completeSpace_coe

/-- Over a complete scalar field, every closed Banach operator ideal contains the operator-norm
closure of finite-rank operators. -/
theorem closure_finiteRank_subset [CompleteSpace 𝕜] (hI : IsClosedBanachIdeal I)
    (X Y : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] :
    closure {T : X →L[𝕜] Y | (T : X →ₗ[𝕜] Y).HasFiniteRange} ⊆ I.carrier (X := X) (Y := Y) :=
  closure_minimal (fun _ hT ↦ I.finiteRank_mem hT) (hI.isClosed (X := X) (Y := Y))

end IsClosedBanachIdeal

/-- A **Banach ideal quasi-norm** on a Banach operator ideal `I` in the sense of Pietsch: a
nonnegative functional on bounded operators normalized by `Q(f ⊗ y) = ‖f‖ ‖y‖` on rank-one maps,
satisfying the `const`-quasi-triangle inequality (`const ≥ 1`) and the two-sided ideal inequality
on `I.carrier`. -/
structure BanachIdealQuasiNorm {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    (I : BanachOperatorIdeal.{u, v} 𝕜) where
  /-- The underlying real-valued quasi-norm on bounded operators. -/
  toFun : ∀ {X Y : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y], (X →L[𝕜] Y) → ℝ
  /-- Nonnegativity of the quasi-norm. -/
  nonneg : ∀ {X Y : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] (T : X →L[𝕜] Y), 0 ≤ toFun T
  /-- The quasi-triangle constant `c ≥ 1`. -/
  const : ℝ
  /-- The quasi-triangle constant satisfies `1 ≤ const`. -/
  one_le_const : 1 ≤ const
  /-- Rank-one normalization: `toFun (f.smulRight y) = ‖f‖ * ‖y‖`. -/
  map_smulRight : ∀ {X Y : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (f : StrongDual 𝕜 X) (y : Y), toFun (f.smulRight y) = ‖f‖ * ‖y‖
  /-- Quasi-triangle inequality on `I.carrier`: `toFun (S + T) ≤ const * (toFun S + toFun T)`. -/
  map_add_le : ∀ {X Y : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] {S T : X →L[𝕜] Y},
    S ∈ I.carrier → T ∈ I.carrier → toFun (S + T) ≤ const * (toFun S + toFun T)
  /-- Two-sided ideal inequality on `I.carrier`:
  `toFun (ζ ∘L T ∘L η) ≤ ‖ζ‖ * toFun T * ‖η‖`. -/
  map_comp_le : ∀ {X₀ X Y Y₀ : Type v}
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [CompleteSpace X₀]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [CompleteSpace Y₀]
    (ζ : Y →L[𝕜] Y₀) {T : X →L[𝕜] Y} (η : X₀ →L[𝕜] X),
    T ∈ I.carrier → toFun (ζ ∘L T ∘L η) ≤ ‖ζ‖ * toFun T * ‖η‖

namespace BanachIdealQuasiNorm

section Basic

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {I : BanachOperatorIdeal.{u, v} 𝕜}

/-- Extensionality for `BanachIdealQuasiNorm` when both `const` and `toFun` agree. -/
@[ext]
theorem ext {Q₁ Q₂ : BanachIdealQuasiNorm I} (hc : Q₁.const = Q₂.const)
    (hf : ∀ {X Y : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] (T : X →L[𝕜] Y),
      Q₁.toFun T = Q₂.toFun T) : Q₁ = Q₂ := by
  cases Q₁
  cases Q₂
  simp only [mk.injEq]
  refine ⟨?_, hc⟩
  funext X Y _ _ _ _ _ _ T
  exact hf T

variable (Q : BanachIdealQuasiNorm I)
variable {X₀ X Y Y₀ : Type v}
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [CompleteSpace Y₀]

/-- Left composition bound for a Banach ideal quasi-norm. -/
theorem map_comp_left_le (ζ : Y →L[𝕜] Y₀) {T : X →L[𝕜] Y} (hT : T ∈ I.carrier) :
    Q.toFun (ζ ∘L T) ≤ ‖ζ‖ * Q.toFun T := by
  have hid : ‖ContinuousLinearMap.id 𝕜 X‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc Q.toFun (ζ ∘L T)
      = Q.toFun (ζ ∘L T ∘L ContinuousLinearMap.id 𝕜 X) := by
        rw [ContinuousLinearMap.comp_id]
    _ ≤ ‖ζ‖ * Q.toFun T * ‖ContinuousLinearMap.id 𝕜 X‖ := Q.map_comp_le ζ _ hT
    _ ≤ ‖ζ‖ * Q.toFun T * 1 :=
        mul_le_mul_of_nonneg_left hid (mul_nonneg (norm_nonneg ζ) (Q.nonneg T))
    _ = ‖ζ‖ * Q.toFun T := mul_one _

/-- Right composition bound for a Banach ideal quasi-norm. -/
theorem map_comp_right_le {T : X →L[𝕜] Y} (η : X₀ →L[𝕜] X) (hT : T ∈ I.carrier) :
    Q.toFun (T ∘L η) ≤ Q.toFun T * ‖η‖ := by
  have hid : ‖ContinuousLinearMap.id 𝕜 Y‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc Q.toFun (T ∘L η)
      = Q.toFun (ContinuousLinearMap.id 𝕜 Y ∘L T ∘L η) := by
        rw [ContinuousLinearMap.id_comp]
    _ ≤ ‖ContinuousLinearMap.id 𝕜 Y‖ * Q.toFun T * ‖η‖ := Q.map_comp_le _ η hT
    _ ≤ 1 * Q.toFun T * ‖η‖ := by
        have hq : 0 ≤ Q.toFun T := Q.nonneg T
        gcongr
    _ = Q.toFun T * ‖η‖ := by rw [one_mul]

/-- Every Banach ideal quasi-norm vanishes on the zero operator. -/
@[simp]
theorem map_zero : Q.toFun (0 : X →L[𝕜] Y) = 0 := by
  simpa only [ContinuousLinearMap.zero_smulRight, norm_zero, zero_mul] using
    Q.map_smulRight (0 : StrongDual 𝕜 X) (0 : Y)

/-- Absolute scalar homogeneity on `I.carrier`. -/
theorem map_smul {T : X →L[𝕜] Y} (hT : T ∈ I.carrier) (c : 𝕜) :
    Q.toFun (c • T) = ‖c‖ * Q.toFun T := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Q.map_zero]
  have hle (a : 𝕜) {S : X →L[𝕜] Y} (hS : S ∈ I.carrier) :
      Q.toFun (a • S) ≤ ‖a‖ * Q.toFun S := by
    have hcomp : a • S = (a • ContinuousLinearMap.id 𝕜 Y) ∘L S := by
      ext x
      simp
    rw [hcomp]
    refine (Q.map_comp_left_le (a • ContinuousLinearMap.id 𝕜 Y) hS).trans ?_
    have hnorm : ‖a • ContinuousLinearMap.id 𝕜 Y‖ ≤ ‖a‖ :=
      (norm_smul_le a _).trans (mul_le_of_le_one_right (norm_nonneg a)
        ContinuousLinearMap.norm_id_le)
    exact mul_le_mul_of_nonneg_right hnorm (Q.nonneg S)
  refine (hle c hT).antisymm ?_
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  calc ‖c‖ * Q.toFun T
      = ‖c‖ * Q.toFun (c⁻¹ • (c • T)) := by rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖ * (‖c⁻¹‖ * Q.toFun (c • T)) :=
        mul_le_mul_of_nonneg_left (hle c⁻¹ (I.smul_mem c hT)) hc_pos.le
    _ = Q.toFun (c • T) := by
        rw [← mul_assoc, norm_inv, mul_inv_cancel₀ hc_pos.ne', one_mul]

/-- Negation invariance on `I.carrier`. -/
theorem map_neg {T : X →L[𝕜] Y} (hT : T ∈ I.carrier) : Q.toFun (-T) = Q.toFun T := by
  simpa using Q.map_smul hT (-1 : 𝕜)

end Basic

section RCLike

variable {𝕜 : Type u} [RCLike 𝕜] {I : BanachOperatorIdeal.{u, v} 𝕜}

/-- **Pietsch's automatic norm domination**: over `ℝ` or `ℂ`, every Banach ideal quasi-norm
dominates the operator norm on `I.carrier`. -/
theorem norm_le_of_mem (Q : BanachIdealQuasiNorm I) {X Y : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {T : X →L[𝕜] Y} (hT : T ∈ I.carrier) : ‖T‖ ≤ Q.toFun T := by
  refine ContinuousLinearMap.opNorm_le_bound T (Q.nonneg T) fun x ↦ ?_
  by_cases hx : T x = 0
  · simp [hx, mul_nonneg (Q.nonneg T) (norm_nonneg x)]
  obtain ⟨f, hf_norm, hf_val⟩ := exists_dual_vector 𝕜 (T x) (norm_ne_zero_iff.mpr hx)
  set ζ : Y →L[𝕜] Y := f.smulRight (T x)
  have hcomp : ζ ∘L T = (f.comp T).smulRight (T x) := by
    ext z
    simp [ζ]
  have hq_eq : Q.toFun (ζ ∘L T) = ‖f.comp T‖ * ‖T x‖ := by
    rw [hcomp]
    exact Q.map_smulRight (f.comp T) (T x)
  have hq_le : Q.toFun (ζ ∘L T) ≤ ‖T x‖ * Q.toFun T := by
    refine (Q.map_comp_left_le ζ hT).trans ?_
    rw [show ‖ζ‖ = ‖T x‖ by simp [ζ, ContinuousLinearMap.norm_smulRight_apply, hf_norm]]
  have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hx
  have hfT_le : ‖f.comp T‖ ≤ Q.toFun T := by
    have hmul : ‖f.comp T‖ * ‖T x‖ ≤ Q.toFun T * ‖T x‖ := by
      rw [← hq_eq]
      exact hq_le.trans_eq (mul_comm _ _)
    exact le_of_mul_le_mul_right hmul hTx_pos
  calc ‖T x‖
      = ‖(f (T x) : 𝕜)‖ := by rw [hf_val, norm_algebraMap', norm_norm]
    _ = ‖(f.comp T) x‖ := rfl
    _ ≤ ‖f.comp T‖ * ‖x‖ := (f.comp T).le_opNorm x
    _ ≤ Q.toFun T * ‖x‖ := mul_le_mul_of_nonneg_right hfT_le (norm_nonneg x)

/-- Definiteness of a Banach ideal quasi-norm on `I.carrier` over `ℝ` or `ℂ`:
`Q.toFun T = 0 ↔ T = 0`. -/
theorem eq_zero_iff_of_mem (Q : BanachIdealQuasiNorm I) {X Y : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {T : X →L[𝕜] Y} (hT : T ∈ I.carrier) : Q.toFun T = 0 ↔ T = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ h0 ▸ Q.map_zero⟩
  have hnorm : ‖T‖ ≤ 0 := h0 ▸ Q.norm_le_of_mem hT
  exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg T))

end RCLike

end BanachIdealQuasiNorm

/-- A Banach operator ideal equipped with a quasi-norm `(I, Q)` is **complete** if for every pair
of Banach spaces `X, Y : Type v`, every `Q`-Cauchy sequence in `I.carrier` converges in `Q` to an
operator in `I.carrier`. -/
def IsCompleteBanachIdeal {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    (I : BanachOperatorIdeal.{u, v} 𝕜) (Q : BanachIdealQuasiNorm I) : Prop :=
  ∀ {X Y : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (T : ℕ → X →L[𝕜] Y),
    (∀ n, T n ∈ I.carrier) →
    (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, Q.toFun (T m - T n) < ε) →
    ∃ L ∈ I.carrier, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, Q.toFun (T n - L) < ε

/-- Definitional characterization of `OperatorIdeal.IsCompleteBanachIdeal`. -/
theorem isCompleteBanachIdeal_def {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    (I : BanachOperatorIdeal.{u, v} 𝕜) (Q : BanachIdealQuasiNorm I) :
    IsCompleteBanachIdeal I Q ↔
      ∀ {X Y : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
        (T : ℕ → X →L[𝕜] Y),
        (∀ n, T n ∈ I.carrier) →
        (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, Q.toFun (T m - T n) < ε) →
        ∃ L ∈ I.carrier, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, Q.toFun (T n - L) < ε :=
  Iff.rfl

/-- Unfolding characterization of `OperatorIdeal.IsCompleteBanachIdeal`. -/
theorem isCompleteBanachIdeal_iff {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {I : BanachOperatorIdeal.{u, v} 𝕜} {Q : BanachIdealQuasiNorm I} :
    IsCompleteBanachIdeal I Q ↔
      ∀ {X Y : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
        (T : ℕ → X →L[𝕜] Y),
        (∀ n, T n ∈ I.carrier) →
        (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, Q.toFun (T m - T n) < ε) →
        ∃ L ∈ I.carrier, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, Q.toFun (T n - L) < ε :=
  Iff.rfl

namespace BanachIdealQuasiNorm

variable {𝕜 : Type u} [RCLike 𝕜] {I : BanachOperatorIdeal.{u, v} 𝕜}

/-- Over `ℝ` or `ℂ`, any `Q`-Cauchy sequence in `I.carrier` is Cauchy in the operator norm. -/
theorem cauchySeq_of_quasiNorm_cauchy (Q : BanachIdealQuasiNorm I) {X Y : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {T : ℕ → X →L[𝕜] Y} (hmem : ∀ n, T n ∈ I.carrier)
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, Q.toFun (T m - T n) < ε) :
    CauchySeq T := by
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := hcauchy ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm]
  exact (Q.norm_le_of_mem (I.sub_mem (hmem m) (hmem n))).trans_lt (hN m hm n hn)

/-- Over `ℝ` or `ℂ`, `Q`-convergence in `I.carrier` implies operator-norm convergence and
uniqueness of the limit. -/
theorem tendsto_opNorm_and_unique (Q : BanachIdealQuasiNorm I) {X Y : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {T : ℕ → X →L[𝕜] Y} (hmem : ∀ n, T n ∈ I.carrier)
    {L₁ L₂ : X →L[𝕜] Y} (hL₁ : L₁ ∈ I.carrier) (hL₂ : L₂ ∈ I.carrier)
    (hconv₁ : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, Q.toFun (T n - L₁) < ε)
    (hconv₂ : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, Q.toFun (T n - L₂) < ε) :
    Filter.Tendsto T Filter.atTop (nhds L₁) ∧ L₁ = L₂ := by
  refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hconv₁ ε hε
    exact ⟨N, fun n hn ↦ (dist_eq_norm (T n) L₁).symm ▸
      (Q.norm_le_of_mem (I.sub_mem (hmem n) hL₁)).trans_lt (hN n hn)⟩
  · suffices Q.toFun (L₁ - L₂) = 0 from
      sub_eq_zero.mp ((Q.eq_zero_iff_of_mem (I.sub_mem hL₁ hL₂)).mp this)
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (Q.nonneg _)
    have hconst : 0 < Q.const := zero_lt_one.trans_le Q.one_le_const
    obtain ⟨N₁, hN₁⟩ := hconv₁ (ε / (2 * Q.const)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hconv₂ (ε / (2 * Q.const)) (by positivity)
    let n := max N₁ N₂
    have hsplit : L₁ - L₂ = -(T n - L₁) + (T n - L₂) := by abel
    have hq1 : Q.toFun (-(T n - L₁)) = Q.toFun (T n - L₁) :=
      Q.map_neg (I.sub_mem (hmem n) hL₁)
    calc Q.toFun (L₁ - L₂)
        = Q.toFun (-(T n - L₁) + (T n - L₂)) := by rw [hsplit]
      _ ≤ Q.const * (Q.toFun (-(T n - L₁)) + Q.toFun (T n - L₂)) :=
          Q.map_add_le (I.neg_mem (I.sub_mem (hmem n) hL₁)) (I.sub_mem (hmem n) hL₂)
      _ = Q.const * (Q.toFun (T n - L₁) + Q.toFun (T n - L₂)) := by rw [hq1]
      _ ≤ Q.const * (ε / (2 * Q.const) + ε / (2 * Q.const)) := by
          gcongr
          · exact (hN₁ n (le_max_left _ _)).le
          · exact (hN₂ n (le_max_right _ _)).le
      _ = 0 + ε := by field_simp; ring

end BanachIdealQuasiNorm

section Witnesses

/-- The full bounded operator ideal `X →L[𝕜] Y` on Banach spaces. -/
def boundedOperatorIdeal (𝕜 : Type u) [NontriviallyNormedField 𝕜] :
    BanachOperatorIdeal.{u, v} 𝕜 where
  carrier := Set.univ
  smulRight_mem _ _ := Set.mem_univ _
  add_mem _ _ := Set.mem_univ _
  comp_mem := by intros; exact Set.mem_univ _

/-- Every bounded operator belongs to `boundedOperatorIdeal 𝕜`. -/
@[simp]
theorem mem_boundedOperatorIdeal {𝕜 : Type u} [NontriviallyNormedField 𝕜] {X Y : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] (T : X →L[𝕜] Y) :
    T ∈ (boundedOperatorIdeal.{u, v} 𝕜).carrier := by
  rw [boundedOperatorIdeal]
  exact Set.mem_univ T

/-- The full bounded operator ideal is closed in operator norm. -/
theorem isClosedBanachIdeal_boundedOperatorIdeal (𝕜 : Type u) [NontriviallyNormedField 𝕜] :
    IsClosedBanachIdeal (boundedOperatorIdeal.{u, v} 𝕜) := by
  intro X Y _ _ _ _ _ _
  rw [boundedOperatorIdeal]
  exact isClosed_univ

/-- The operator norm as a `BanachIdealQuasiNorm` (`const = 1`) on `boundedOperatorIdeal 𝕜`. -/
noncomputable def operatorNormQuasiNorm (𝕜 : Type u) [NontriviallyNormedField 𝕜] :
    BanachIdealQuasiNorm (boundedOperatorIdeal.{u, v} 𝕜) where
  toFun T := ‖T‖
  nonneg T := norm_nonneg T
  const := 1
  one_le_const := le_rfl
  map_smulRight f y := ContinuousLinearMap.norm_smulRight_apply f y
  map_add_le := by
    intro X Y _ _ _ _ _ _ S T _ _
    exact (norm_add_le S T).trans_eq (one_mul _).symm
  map_comp_le := by
    intro X₀ X Y Y₀ _ _ _ _ _ _ _ _ _ _ _ _ ζ T η _
    calc ‖ζ ∘L T ∘L η‖ ≤ ‖ζ‖ * ‖T ∘L η‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖ζ‖ * (‖T‖ * ‖η‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg ζ)
      _ = ‖ζ‖ * ‖T‖ * ‖η‖ := (mul_assoc _ _ _).symm

/-- Evaluation of `operatorNormQuasiNorm`. -/
@[simp]
theorem operatorNormQuasiNorm_toFun {𝕜 : Type u} [NontriviallyNormedField 𝕜] {X Y : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] (T : X →L[𝕜] Y) :
    (operatorNormQuasiNorm.{u, v} 𝕜).toFun T = ‖T‖ := by
  rw [operatorNormQuasiNorm]

/-- Quasi-triangle constant of `operatorNormQuasiNorm`. -/
@[simp]
theorem operatorNormQuasiNorm_const (𝕜 : Type u) [NontriviallyNormedField 𝕜] :
    (operatorNormQuasiNorm.{u, v} 𝕜).const = 1 := by
  rw [operatorNormQuasiNorm]

/-- The full bounded operator ideal equipped with the operator norm is complete. -/
theorem isCompleteBanachIdeal_operatorNorm (𝕜 : Type u) [NontriviallyNormedField 𝕜] :
    IsCompleteBanachIdeal (boundedOperatorIdeal.{u, v} 𝕜) (operatorNormQuasiNorm.{u, v} 𝕜) := by
  intro X Y _ _ _ _ _ _ T _ hcauchy
  have hC : CauchySeq T := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simpa only [dist_eq_norm, operatorNormQuasiNorm_toFun] using hN m hm n hn
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨L, mem_boundedOperatorIdeal L, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  simpa only [dist_eq_norm, operatorNormQuasiNorm_toFun] using hN n hn

/-- For any additive `s`-number sequence `s` and `k > 0`, the prefix sum `sNumberPrefixSum s · k`
defines a genuine `BanachIdealQuasiNorm` with quasi-triangle constant `2` on
`boundedOperatorIdeal.{u, u} 𝕜`. -/
noncomputable def prefixSumQuasiNorm {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    (s : SNumberFamily 𝕜) (hs : IsAdditiveSNumberSequence s)
    (k : ℕ) (hk : 0 < k) :
    BanachIdealQuasiNorm (boundedOperatorIdeal.{u, u} 𝕜) where
  toFun T := (sNumberPrefixSum s T k : ℝ)
  nonneg T := (sNumberPrefixSum s T k).coe_nonneg
  const := 2
  one_le_const := by norm_num
  map_smulRight f y := by
    rw [sNumberPrefixSum_smulRight hs.toIsSNumberSequence hk f y]
    simp [NNReal.coe_mul]
  map_add_le := by
    intro X Y _ _ _ _ _ _ S T _ _
    exact_mod_cast sNumberPrefixSum_add_le hs S T k
  map_comp_le := by
    intro X₀ X Y Y₀ _ _ _ _ _ _ _ _ _ _ _ _ ζ T η _
    exact_mod_cast sNumberPrefixSum_comp_le hs.toIsSNumberSequence ζ T η k

/-- Evaluation of `prefixSumQuasiNorm`. -/
@[simp]
theorem prefixSumQuasiNorm_toFun {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    (s : SNumberFamily 𝕜) (hs : IsAdditiveSNumberSequence s)
    (k : ℕ) (hk : 0 < k) {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] (T : X →L[𝕜] Y) :
    (prefixSumQuasiNorm s hs k hk).toFun T = (sNumberPrefixSum s T k : ℝ) := by
  rw [prefixSumQuasiNorm]

/-- Quasi-triangle constant of `prefixSumQuasiNorm`. -/
@[simp]
theorem prefixSumQuasiNorm_const {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    (s : SNumberFamily 𝕜) (hs : IsAdditiveSNumberSequence s)
    (k : ℕ) (hk : 0 < k) :
    (prefixSumQuasiNorm s hs k hk).const = 2 := by
  rw [prefixSumQuasiNorm]

/-- Because `‖T‖ ≤ K_k^{(s)}(T) ≤ k ‖T‖` for `k > 0`, `prefixSumQuasiNorm` makes
`boundedOperatorIdeal` a complete quasi-normed Banach operator ideal. -/
theorem isCompleteBanachIdeal_prefixSumQuasiNorm {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    (s : SNumberFamily 𝕜) (hs : IsAdditiveSNumberSequence s)
    (k : ℕ) (hk : 0 < k) :
    IsCompleteBanachIdeal (boundedOperatorIdeal.{u, u} 𝕜) (prefixSumQuasiNorm s hs k hk) := by
  intro X Y _ _ _ _ _ _ T _ hcauchy
  have hC : CauchySeq T := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hnorm : ‖T m - T n‖ ≤ sNumberPrefixSum s (T m - T n) k := by
      exact_mod_cast nnnorm_le_sNumberPrefixSum hs.toIsSNumberSequence (T m - T n) hk
    exact hnorm.trans_lt (by simpa only [prefixSumQuasiNorm_toFun] using hN m hm n hn)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨L, mem_boundedOperatorIdeal L, fun ε hε ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL (ε / k) (div_pos hε hk_pos)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : (sNumberPrefixSum s (T n - L) k : ℝ) ≤ k * ‖T n - L‖ := by
    exact_mod_cast sNumberPrefixSum_le_mul_nnnorm hs.toIsSNumberSequence (T n - L) k
  have hdist : ‖T n - L‖ < ε / k := (dist_eq_norm (T n) L) ▸ hN n hn
  calc (prefixSumQuasiNorm s hs k hk).toFun (T n - L)
      = (sNumberPrefixSum s (T n - L) k : ℝ) := prefixSumQuasiNorm_toFun s hs k hk _
    _ ≤ k * ‖T n - L‖ := hle
    _ < k * (ε / k) := mul_lt_mul_of_pos_left hdist hk_pos
    _ = ε := mul_div_cancel₀ ε hk_pos.ne'

/-- The **approximable Banach operator ideal**: operators in the operator-norm closure of
continuous finite-rank operators. -/
def approximableOperatorIdeal (𝕜 : Type u) [NontriviallyNormedField 𝕜] :
    BanachOperatorIdeal.{u, v} 𝕜 where
  carrier {X Y} _ _ _ _ _ _ := closure {T : X →L[𝕜] Y | (T : X →ₗ[𝕜] Y).HasFiniteRange}
  smulRight_mem {X Y} _ _ _ _ _ _ f y := subset_closure <| by
    have hle : LinearMap.range ((f.smulRight y : X →L[𝕜] Y) : X →ₗ[𝕜] Y) ≤
        Submodule.span 𝕜 {y} := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ (f x) (Submodule.subset_span rfl)
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({y} : Set Y)) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton y)
    have : FiniteDimensional 𝕜 (LinearMap.range ((f.smulRight y : X →L[𝕜] Y) : X →ₗ[𝕜] Y)) :=
      Submodule.finiteDimensional_of_le hle
    exact Module.Finite.iff_fg.mp inferInstance
  add_mem {X Y} _ _ _ _ _ _ {S T} hS hT := by
    rw [Metric.mem_closure_iff] at hS hT ⊢
    intro ε hε
    obtain ⟨S', hS', hSS'⟩ := hS (ε / 2) (half_pos hε)
    obtain ⟨T', hT', hTT'⟩ := hT (ε / 2) (half_pos hε)
    refine ⟨S' + T', ?_, ?_⟩
    · simpa [ContinuousLinearMap.toLinearMap_add] using hS'.add hT'
    · calc dist (S + T) (S' + T')
          ≤ dist S S' + dist T T' := dist_add_add_le S T S' T'
        _ < ε / 2 + ε / 2 := add_lt_add hSS' hTT'
        _ = ε := add_halves ε
  comp_mem {X₀ X Y Y₀} _ _ _ _ _ _ _ _ _ _ _ _ ζ {T} η hT := by
    have hcont : Continuous (fun A : X →L[𝕜] Y ↦ ζ ∘L A ∘L η) :=
      (ContinuousLinearMap.compL 𝕜 X₀ Y Y₀ ζ).continuous.comp
        ((ContinuousLinearMap.compL 𝕜 X₀ X Y).flip η).continuous
    exact closure_mono (by
      rintro _ ⟨A, hA, rfl⟩
      exact (hA.comp_left _).comp_right _)
      (image_closure_subset_closure_image hcont ⟨T, hT, rfl⟩)

/-- The approximable Banach operator ideal is closed in operator norm. -/
theorem isClosedBanachIdeal_approximableOperatorIdeal (𝕜 : Type u) [NontriviallyNormedField 𝕜] :
    IsClosedBanachIdeal (approximableOperatorIdeal.{u, v} 𝕜) := by
  intro X Y _ _ _ _ _ _
  rw [approximableOperatorIdeal]
  exact isClosed_closure

end Witnesses

end Ideals

section ConcreteWitnesses

/-- Exact evaluation of `sNumberPrefixSum` on the identity of `EuclideanSpace ℂ (Fin 2)` for
every `s`-number sequence `s`: `0` at `k = 0`, `1` at `k = 1`, and `2` for `k ≥ 2`. -/
theorem sNumberPrefixSum_id_euclidFinTwo {s : SNumberFamily ℂ} (hs : IsSNumberSequence s)
    (k : ℕ) :
    sNumberPrefixSum s (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) k =
      if k = 0 then 0 else if k = 1 then 1 else 2 := by
  have hs1 : s (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) 1 = 1 := hs.normalize 1
  have hrank : (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))).rank ≤ (2 : ℕ) := by
    have hle : (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))).rank ≤
        Module.rank ℂ (EuclideanSpace ℂ (Fin 2)) :=
      LinearMap.rank_le_domain _
    have hdim : Module.rank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    exact hle.trans_eq hdim
  have hsge : ∀ j : ℕ, 2 ≤ j →
      s (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) j = 0 := fun j hj ↦
    hs.eq_zero_of_rank_le (hrank.trans (by exact_mod_cast hj))
  rcases k with _ | _ | m
  · simp
  · simp [sNumberPrefixSum_one hs]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_eq_right]
    induction m with
    | zero =>
      rw [zero_add, show (2 : ℕ) = 1 + 1 from rfl, sNumberPrefixSum_succ,
        sNumberPrefixSum_one hs, hs1,
        show (‖ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))‖₊ : ℝ≥0) = 1 from
          NNReal.coe_injective (by simp)]
      norm_num
    | succ m ih =>
      rw [show m + 1 + 2 = (m + 2) + 1 from rfl, sNumberPrefixSum_succ, ih, hsge (m + 2) (by omega),
        add_zero]

private noncomputable def piLpOneToTopPlusFun :
    StrongDual ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x 0 + x 1
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun c x ↦ by simp; ring }
    1 fun x ↦ by
      rw [one_mul, Real.norm_eq_abs]
      have h1 : ‖x‖ = |x 0| + |x 1| := by
        rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
        simp [Real.norm_eq_abs]
      rw [h1]
      exact abs_add_le _ _

private noncomputable def piLpOneToTopMinusFun :
    StrongDual ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x 0 - x 1
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun c x ↦ by simp; ring }
    1 fun x ↦ by
      rw [one_mul, Real.norm_eq_abs]
      have h1 : ‖x‖ = |x 0| + |x 1| := by
        rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
        simp [Real.norm_eq_abs]
      rw [h1]
      exact abs_sub _ _

private theorem nnnorm_piLpOneToTopPlusFun : ‖piLpOneToTopPlusFun‖₊ = 1 := by
  apply NNReal.coe_injective
  rw [coe_nnNorm, NNReal.coe_one]
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · let e₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      simp [e₀]
    have h := piLpOneToTopPlusFun.le_opNorm e₀
    have hval : piLpOneToTopPlusFun e₀ = 1 := by simp [piLpOneToTopPlusFun, e₀]
    simpa [he₀, hval] using h

private theorem nnnorm_piLpOneToTopMinusFun : ‖piLpOneToTopMinusFun‖₊ = 1 := by
  apply NNReal.coe_injective
  rw [coe_nnNorm, NNReal.coe_one]
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · let e₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      simp [e₀]
    have h := piLpOneToTopMinusFun.le_opNorm e₀
    have hval : piLpOneToTopMinusFun e₀ = 1 := by simp [piLpOneToTopMinusFun, e₀]
    simpa [he₀, hval] using h

private noncomputable def piLpTopPlusVec : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp ⊤ ![1, 1]

private noncomputable def piLpTopMinusVec : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp ⊤ ![1, -1]

private theorem nnnorm_piLpTopPlusVec : ‖piLpTopPlusVec‖₊ = 1 := by
  apply NNReal.coe_injective
  rw [coe_nnNorm, NNReal.coe_one, ← PiLp.norm_ofLp]
  refine le_antisymm (pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i ↦ ?_) ?_
  · fin_cases i <;> simp [piLpTopPlusVec]
  · simpa [piLpTopPlusVec] using norm_le_pi_norm piLpTopPlusVec.ofLp 0

private theorem nnnorm_piLpTopMinusVec : ‖piLpTopMinusVec‖₊ = 1 := by
  apply NNReal.coe_injective
  rw [coe_nnNorm, NNReal.coe_one, ← PiLp.norm_ofLp]
  refine le_antisymm (pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i ↦ ?_) ?_
  · fin_cases i <;> simp [piLpTopMinusVec]
  · simpa [piLpTopMinusVec] using norm_le_pi_norm piLpTopMinusVec.ofLp 0

/-- **Strict failure of 1-subadditivity for `sNumberPrefixSum`**: on the Banach space pair
`(ℓ₁²(ℝ), ℓ_∞²(ℝ))`, there exist two rank-one contractions `S, T` such that for all three
classical additive `s`-number sequences (`approximation`, `kolmogorov`, `gelfand`),
`K₂(S) = 1`, `K₂(T) = 1`, and `K₂(S + T) = 3 > 2 = K₂(S) + K₂(T)` (while `3 ≤ 4` by the
factor-of-`2` bound `sNumberPrefixSum_add_le`). -/
theorem exists_sNumberPrefixSum_add_gt_add_piLpFinTwo :
    ∃ S T : PiLp 1 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp ⊤ (fun _ : Fin 2 ↦ ℝ),
      ‖S‖₊ = 1 ∧ ‖T‖₊ = 1 ∧
      sNumberPrefixSum approximation S 2 = 1 ∧ sNumberPrefixSum approximation T 2 = 1 ∧
      sNumberPrefixSum approximation (S + T) 2 = 3 ∧
      sNumberPrefixSum kolmogorov S 2 = 1 ∧ sNumberPrefixSum kolmogorov T 2 = 1 ∧
      sNumberPrefixSum kolmogorov (S + T) 2 = 3 ∧
      sNumberPrefixSum gelfand S 2 = 1 ∧ sNumberPrefixSum gelfand T 2 = 1 ∧
      sNumberPrefixSum gelfand (S + T) 2 = 3 := by
  let S := piLpOneToTopPlusFun.smulRight piLpTopPlusVec
  let T := piLpOneToTopMinusFun.smulRight piLpTopMinusVec
  have hS_norm : ‖S‖₊ = 1 := by
    simp [S, ContinuousLinearMap.nnNorm_smulRight_apply, nnnorm_piLpOneToTopPlusFun,
      nnnorm_piLpTopPlusVec]
  have hT_norm : ‖T‖₊ = 1 := by
    simp [T, ContinuousLinearMap.nnNorm_smulRight_apply, nnnorm_piLpOneToTopMinusFun,
      nnnorm_piLpTopMinusVec]
  have hS_app : sNumberPrefixSum approximation S 2 = 1 := by
    rw [sNumberPrefixSum_smulRight isSNumberSequence_approximation (by omega),
      nnnorm_piLpOneToTopPlusFun, nnnorm_piLpTopPlusVec, mul_one]
  have hT_app : sNumberPrefixSum approximation T 2 = 1 := by
    rw [sNumberPrefixSum_smulRight isSNumberSequence_approximation (by omega),
      nnnorm_piLpOneToTopMinusFun, nnnorm_piLpTopMinusVec, mul_one]
  have hS_kol : sNumberPrefixSum kolmogorov S 2 = 1 := by
    rw [sNumberPrefixSum_smulRight isSNumberSequence_kolmogorov (by omega),
      nnnorm_piLpOneToTopPlusFun, nnnorm_piLpTopPlusVec, mul_one]
  have hT_kol : sNumberPrefixSum kolmogorov T 2 = 1 := by
    rw [sNumberPrefixSum_smulRight isSNumberSequence_kolmogorov (by omega),
      nnnorm_piLpOneToTopMinusFun, nnnorm_piLpTopMinusVec, mul_one]
  have hS_gel : sNumberPrefixSum gelfand S 2 = 1 := by
    rw [sNumberPrefixSum_smulRight isSNumberSequence_gelfand (by omega),
      nnnorm_piLpOneToTopPlusFun, nnnorm_piLpTopPlusVec, mul_one]
  have hT_gel : sNumberPrefixSum gelfand T 2 = 1 := by
    rw [sNumberPrefixSum_smulRight isSNumberSequence_gelfand (by omega),
      nnnorm_piLpOneToTopMinusFun, nnnorm_piLpTopMinusVec, mul_one]
  have hsum_apply (x : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2) :
      (S + T) x i = 2 * x i := by
    fin_cases i <;>
      simp [S, T, piLpOneToTopPlusFun, piLpOneToTopMinusFun, piLpTopPlusVec, piLpTopMinusVec] <;>
      ring
  have hST_norm : ‖S + T‖₊ = 2 := by
    apply NNReal.coe_injective
    rw [coe_nnNorm, NNReal.coe_ofNat]
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
      rw [← PiLp.norm_ofLp, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have h1 : ‖x‖ = |x 0| + |x 1| := by
        rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
        simp [Real.norm_eq_abs]
      change |(S + T) x i| ≤ 2 * ‖x‖
      rw [hsum_apply x i, abs_mul, abs_of_pos two_pos, h1]
      fin_cases i <;> dsimp <;> linarith [abs_nonneg (x 0), abs_nonneg (x 1)]
    · let e₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![1, 0]
      have he₀ : ‖e₀‖ = 1 := by
        rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
        simp [e₀]
      have hle := (S + T).le_opNorm e₀
      rw [he₀, mul_one] at hle
      have h0 : 2 ≤ ‖(S + T) e₀‖ := by
        have hcomp := norm_le_pi_norm ((S + T) e₀).ofLp 0
        have heval : ((S + T) e₀).ofLp 0 = 2 := by
          rw [hsum_apply e₀ 0]
          simp [e₀]
        rwa [heval, Real.norm_eq_abs, abs_of_pos two_pos, PiLp.norm_ofLp] at hcomp
      linarith
  have hrank2 : (1 : Cardinal) < Module.rank ℝ (⊤ : Submodule ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ))) := by
    rw [rank_top, (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)).rank_eq, rank_fin_fun]
    norm_num
  have hbern_ge : 1 ≤ (S + T).bernsteinNumber 1 := by
    refine (S + T).le_bernsteinNumber (V := ⊤) hrank2 fun x _ ↦ ?_
    rw [NNReal.coe_one, one_mul]
    have h1 : ‖x‖ = |x 0| + |x 1| := by
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    have h0 := norm_le_pi_norm ((S + T) x).ofLp 0
    have h1' := norm_le_pi_norm ((S + T) x).ofLp 1
    rw [PiLp.norm_ofLp] at h0 h1'
    have h0' : 2 * |x 0| ≤ ‖(S + T) x‖ := by
      have ha : ((S + T) x).ofLp 0 = 2 * x.ofLp 0 := hsum_apply x 0
      rw [ha, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos] at h0
      exact h0
    have h1'' : 2 * |x 1| ≤ ‖(S + T) x‖ := by
      have ha : ((S + T) x).ofLp 1 = 2 * x.ofLp 1 := hsum_apply x 1
      rw [ha, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos] at h1'
      exact h1'
    linarith
  have hsing_le : (S + T).singularValue 1 ≤ 1 := by
    have hrankS : S.rank ≤ 1 := ContinuousLinearMap.rank_smulRight_le_one _ _
    refine ((S + T).singularValue_le_nnnorm_sub hrankS).trans ?_
    rw [add_sub_cancel_left, hT_norm]
  have hsing_eq : (S + T).singularValue 1 = 1 :=
    le_antisymm hsing_le (hbern_ge.trans ((S + T).bernsteinNumber_le_gelfandNumber 1 |>.trans
      ((S + T).gelfandNumber_le_singularValue 1)))
  have hgel_eq : (S + T).gelfandNumber 1 = 1 :=
    le_antisymm ((S + T).gelfandNumber_le_singularValue 1 |>.trans_eq hsing_eq)
      (hbern_ge.trans ((S + T).bernsteinNumber_le_gelfandNumber 1))
  have hkol_eq : (S + T).kolmogorovNumber 1 = 1 :=
    le_antisymm ((S + T).kolmogorovNumber_le_singularValue 1 |>.trans_eq hsing_eq)
      (hbern_ge.trans ((S + T).bernsteinNumber_le_kolmogorovNumber 1))
  have hST_app : sNumberPrefixSum approximation (S + T) 2 = 3 := by
    calc sNumberPrefixSum approximation (S + T) 2
        = sNumberPrefixSum approximation (S + T) 1 + approximation (S + T) 1 :=
          sNumberPrefixSum_succ approximation (S + T) 1
      _ = ‖S + T‖₊ + (S + T).singularValue 1 := by
          rw [sNumberPrefixSum_one isSNumberSequence_approximation, approximation_apply]
      _ = 3 := by rw [hST_norm, hsing_eq]; norm_num
  have hST_kol : sNumberPrefixSum kolmogorov (S + T) 2 = 3 := by
    calc sNumberPrefixSum kolmogorov (S + T) 2
        = sNumberPrefixSum kolmogorov (S + T) 1 + kolmogorov (S + T) 1 :=
          sNumberPrefixSum_succ kolmogorov (S + T) 1
      _ = ‖S + T‖₊ + (S + T).kolmogorovNumber 1 := by
          rw [sNumberPrefixSum_one isSNumberSequence_kolmogorov, kolmogorov_apply]
      _ = 3 := by rw [hST_norm, hkol_eq]; norm_num
  have hST_gel : sNumberPrefixSum gelfand (S + T) 2 = 3 := by
    calc sNumberPrefixSum gelfand (S + T) 2
        = sNumberPrefixSum gelfand (S + T) 1 + gelfand (S + T) 1 :=
          sNumberPrefixSum_succ gelfand (S + T) 1
      _ = ‖S + T‖₊ + (S + T).gelfandNumber 1 := by
          rw [sNumberPrefixSum_one isSNumberSequence_gelfand, gelfand_apply]
      _ = 3 := by rw [hST_norm, hgel_eq]; norm_num
  exact ⟨S, T, hS_norm, hT_norm, hS_app, hT_app, hST_app, hS_kol, hT_kol, hST_kol,
    hS_gel, hT_gel, hST_gel⟩

/-- On the Banach ideal quasi-norm `prefixSumQuasiNorm approximation _ 2 _`, the strict
separation `Q(S) + Q(T) = 2 < 3 = Q(S + T)` witnesses that the quasi-triangle constant cannot be
improved to `1`. -/
theorem exists_prefixSumQuasiNorm_add_gt_add :
    let Q := prefixSumQuasiNorm
      (approximation (𝕜 := ℝ)) isAdditiveSNumberSequence_approximation 2 (by omega)
    ∃ S T : PiLp 1 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp ⊤ (fun _ : Fin 2 ↦ ℝ),
      Q.toFun S + Q.toFun T < Q.toFun (S + T) := by
  intro Q
  obtain ⟨S, T, _, _, hS, hT, hST, _⟩ := exists_sNumberPrefixSum_add_gt_add_piLpFinTwo
  refine ⟨S, T, ?_⟩
  simp only [Q, prefixSumQuasiNorm_toFun, hS, hT, hST]
  norm_num

end ConcreteWitnesses

end OperatorIdeal
