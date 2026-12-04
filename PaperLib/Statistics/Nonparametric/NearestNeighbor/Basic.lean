module

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import PaperLib.Statistics.Nonparametric.Regression
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Canonical $k$-Nearest Neighbor Regression, Cone Covering, Stone's Lemma, and Ball VC Dimension

Finite-sample $k$-nearest neighbor ($k$-NN) regression on pseudo-metric spaces and Euclidean spaces
$\mathbb{R}^p$: canonical lexicographic tie-breaking permutation via `Tuple.sort`, $k$-NN index
sets, uniform local weights, the $k$-NN regression estimator, the $k$-NN radius, joint Borel
measurability, finite cone coverings of the Euclidean unit sphere, cone distance contraction,
Stone's deterministic cone bound and expectation inequality, and the Vapnik--Chervonenkis dimension
bound $\mathrm{VC}(\mathcal{B}_p) \le p + 2$ for open Euclidean balls.

## Main declarations

- `ProbabilityTheory.knnPerm`, `ProbabilityTheory.knnIndices`, `ProbabilityTheory.knnUniformWeight`,
  `ProbabilityTheory.knnRegression`, `ProbabilityTheory.knnRadius`: canonical lexicographic $k$-NN
  ordering, index set, weights, regression estimator, and $k$-NN radius on any pseudo-metric space.
- `ProbabilityTheory.card_knnIndices_eq`, `ProbabilityTheory.knnUniformWeight_nonneg`,
  `ProbabilityTheory.sum_knnUniformWeight_eq_one`, `ProbabilityTheory.sum_knnUniformWeight_sq_eq`,
  `ProbabilityTheory.knnRegression_eq_linearSmoother`, `ProbabilityTheory.abs_knnRegression_le`,
  `ProbabilityTheory.dist_le_dist_of_mem_knnIndices`,
  `ProbabilityTheory.dist_le_knnRadius_of_mem_knnIndices`,
  `ProbabilityTheory.knnRadius_le_iff`, `ProbabilityTheory.knnRadius_lt_iff`,
  `ProbabilityTheory.knnPerm_symm_val_eq_card`,
  `ProbabilityTheory.mem_knnIndices_iff_natCard`: finite-sample algebraic, order, and rank API.
- `ProbabilityTheory.measurableSet_mem_knnIndices`, `ProbabilityTheory.measurable_knnUniformWeight`,
  `ProbabilityTheory.measurable_knnRegression`, `ProbabilityTheory.measurable_knnRadius`: joint
  Borel measurability on second-countable Borel pseudo-metric spaces.
- `ProbabilityTheory.exists_cone_cover`, `ProbabilityTheory.coneCoverCard`,
  `ProbabilityTheory.coneCoverVec`, `ProbabilityTheory.cone_dist_lt_of_norm_le`,
  `ProbabilityTheory.knn_stone_lemma`, `ProbabilityTheory.integral_sum_knnUniformWeight_mul_le`:
  finite cone coverings of $\mathbb{S}^{p-1}$, strict cone contraction, Stone's deterministic cone
  bound, and Stone's expectation inequality for i.i.d. and exchangeable Euclidean covariates.
- `ProbabilityTheory.openBalls`, `ProbabilityTheory.rationalOpenBalls`,
  `ProbabilityTheory.hasVCDimLe_openBalls`, `ProbabilityTheory.hasVCDimLe_rationalOpenBalls`:
  Euclidean open balls and their VC-dimension bound $p + 2$.
-/

public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Canonical $k$-NN Ordering, Index Set, Weights, Estimator, and Radius -/

section KNNDefinitions
variable {𝒳 : Type*} [PseudoMetricSpace 𝒳]

/-- Canonical $k$-NN ordering permutation of `Fin n` sorting covariates $X_0, \dots, X_{n-1}$ by
nondecreasing distance $\mathrm{dist}(X_i, x)$ to query point $x$, breaking ties by increasing
index $i$ via `Tuple.sort`. -/
noncomputable def knnPerm {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i : Fin n ↦ dist (X i) x)

/-- Definitional expansion of `knnPerm`. -/
lemma knnPerm_def {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) :
    knnPerm X x = Tuple.sort (fun i : Fin n ↦ dist (X i) x) := by rfl

/-- Distances along `knnPerm X x` are monotone nondecreasing. -/
theorem monotone_dist_knnPerm {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) :
    Monotone (fun j : Fin n ↦ dist (X (knnPerm X x j)) x) :=
  Tuple.monotone_sort (fun i : Fin n ↦ dist (X i) x)

/-- `knnPerm X x` breaks distance ties in increasing index order. -/
theorem isStable_dist_knnPerm {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) :
    IsStable (fun i : Fin n ↦ dist (X i) x) (knnPerm X x) :=
  Tuple.isStable_sort (fun i : Fin n ↦ dist (X i) x)

attribute [local irreducible] knnPerm

/-- Along $\sigma = \mathrm{knnPerm}\;X\;x$, strictly increasing ranks strictly increase the
lexicographic pair $(\mathrm{dist}(X_{\sigma(j)}, x), \sigma(j))$. -/
theorem strictMono_lex_knnPerm {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) {a b : Fin n} (hab : a < b) :
    dist (X (knnPerm X x a)) x < dist (X (knnPerm X x b)) x ∨
      (dist (X (knnPerm X x a)) x = dist (X (knnPerm X x b)) x ∧
        knnPerm X x a < knnPerm X x b) := by
  rcases (monotone_dist_knnPerm X x hab.le).eq_or_lt with heq | hlt
  · exact Or.inr ⟨heq, lt_of_le_of_ne (isStable_dist_knnPerm X x hab.le heq)
      ((knnPerm X x).injective.ne hab.ne)⟩
  · exact Or.inl hlt

/-- Rank comparison under `(knnPerm X x).symm` coincides with the strict lexicographic order on
$(\mathrm{dist}(X_j, x), j)$. -/
theorem knnPerm_symm_lt_iff {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) (j i : Fin n) :
    (knnPerm X x).symm j < (knnPerm X x).symm i ↔
      dist (X j) x < dist (X i) x ∨ (dist (X j) x = dist (X i) x ∧ j < i) := by
  refine ⟨fun hlt ↦ by simpa only [Equiv.apply_symm_apply] using strictMono_lex_knnPerm X x hlt,
    fun hlex ↦ ?_⟩
  rcases lt_trichotomy ((knnPerm X x).symm j) ((knnPerm X x).symm i) with hlt | heq | hgt
  · exact hlt
  · cases (knnPerm X x).symm.injective heq
    rcases hlex with h | ⟨_, h⟩ <;> exact (lt_irrefl _ h).elim
  · have hrev := strictMono_lex_knnPerm X x hgt
    simp only [Equiv.apply_symm_apply] at hrev
    rcases hlex with h1 | ⟨he1, h2⟩ <;> rcases hrev with h1' | ⟨he1', h2'⟩
    · exact (lt_asymm h1 h1').elim
    · exact (ne_of_lt h1 he1'.symm).elim
    · exact (ne_of_lt h1' he1.symm).elim
    · exact (lt_asymm h2 h2').elim

/-- Explicit rank formula for `(knnPerm X x).symm i`: it counts how many indices
$j \in \mathrm{Fin}\,n$ precede $i$ in the lexicographic order on $(\mathrm{dist}(X_j, x), j)$. -/
theorem knnPerm_symm_val_eq_card {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) (i : Fin n) :
    ((knnPerm X x).symm i : ℕ) =
      Nat.card {j : Fin n //
        dist (X j) x < dist (X i) x ∨ (dist (X j) x = dist (X i) x ∧ j < i)} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hset : Finset.univ.filter (fun j : Fin n ↦
        dist (X j) x < dist (X i) x ∨ (dist (X j) x = dist (X i) x ∧ j < i)) =
      Finset.univ.filter (fun j : Fin n ↦ (knnPerm X x).symm j < (knnPerm X x).symm i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, knnPerm_symm_lt_iff]
  have hbij : (Finset.univ.filter fun j : Fin n ↦
      (knnPerm X x).symm j < (knnPerm X x).symm i).card =
      (Finset.Iio ((knnPerm X x).symm i)).card := by
    refine Finset.card_bij (fun j _ ↦ (knnPerm X x).symm j) (fun j hj ↦ by simpa using hj)
      (fun _ _ _ _ h ↦ (knnPerm X x).symm.injective h) fun r hr ↦ ?_
    exact ⟨knnPerm X x r, by simpa using hr, by simp⟩
  rw [hset, hbij, Fin.card_Iio]

/-- The index set $N_k(x) \subseteq \mathrm{Fin}\,n$ of the $k$ nearest neighbors of $x$ among
$X_0, \dots, X_{n-1}$ under the canonical lexicographic permutation `knnPerm X x`. -/
noncomputable def knnIndices {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ((knnPerm X x).symm i : ℕ) < k

/-- Definitional expansion of `knnIndices`. -/
lemma knnIndices_def {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) (k : ℕ) :
    knnIndices X x k = Finset.univ.filter fun i ↦ ((knnPerm X x).symm i : ℕ) < k := by rfl

/-- Membership characterization for `knnIndices`. -/
@[simp, grind =] theorem mem_knnIndices_iff {n : ℕ} {X : Fin n → 𝒳} {x : 𝒳} {k : ℕ}
    {i : Fin n} :
    i ∈ knnIndices X x k ↔ ((knnPerm X x).symm i : ℕ) < k := by
  simp [knnIndices_def]

/-- Cardinality characterization of membership in `knnIndices`: $i \in N_k(x)$ iff strictly fewer
than $k$ indices precede $i$ in the lexicographic order on $(\mathrm{dist}(X_j, x), j)$. -/
theorem mem_knnIndices_iff_natCard {n : ℕ} {X : Fin n → 𝒳} {x : 𝒳} {k : ℕ} {i : Fin n} :
    i ∈ knnIndices X x k ↔
      Nat.card {j : Fin n //
        dist (X j) x < dist (X i) x ∨ (dist (X j) x = dist (X i) x ∧ j < i)} < k := by
  rw [mem_knnIndices_iff, knnPerm_symm_val_eq_card]

/-- For $k = 0$, `knnIndices X x 0` is empty. -/
@[simp, grind =] theorem knnIndices_zero {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) :
    knnIndices X x 0 = ∅ := by
  ext i; simp

/-- Whenever $k \le n$, `knnIndices X x k` has exact cardinality $k$. -/
theorem card_knnIndices_eq {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) {k : ℕ} (hk : k ≤ n) :
    (knnIndices X x k).card = k := by
  have hbij : (knnIndices X x k).card =
      (Finset.univ.filter fun r : Fin n ↦ (r : ℕ) < k).card := by
    refine Finset.card_bij (fun i _ ↦ (knnPerm X x).symm i) ?_ ?_ ?_
    · intro i hi; simpa [mem_knnIndices_iff] using hi
    · intro i₁ _ i₂ _ h; exact (knnPerm X x).symm.injective h
    · intro r hr
      exact ⟨knnPerm X x r, by simpa [mem_knnIndices_iff] using hr, by simp⟩
  rw [hbij]
  refine Finset.card_bij (fun (r : Fin n) _ ↦ (r : ℕ)) ?_ ?_ ?_ |>.trans (Finset.card_range k)
  · intro r hr; simpa using hr
  · intro r₁ _ r₂ _ h; exact Fin.ext h
  · intro m hm
    have hm_lt : m < k := Finset.mem_range.mp hm
    exact ⟨⟨m, hm_lt.trans_le hk⟩, by simp [hm_lt], rfl⟩

/-- For any $k \in \mathbb{N}$, `(knnIndices X x k).card ≤ k`. -/
theorem card_knnIndices_le {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) (k : ℕ) :
    (knnIndices X x k).card ≤ k := by
  rcases le_or_gt k n with hkn | hnk
  · exact (card_knnIndices_eq X x hkn).le
  · exact ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)).trans hnk.le

/-- Every selected $k$-nearest neighbor is at least as close to $x$ as every non-selected point. -/
theorem dist_le_dist_of_mem_knnIndices {n : ℕ} {X : Fin n → 𝒳} {x : 𝒳} {k : ℕ} {i j : Fin n}
    (hi : i ∈ knnIndices X x k) (hj : j ∉ knnIndices X x k) :
    dist (X i) x ≤ dist (X j) x := by
  rw [mem_knnIndices_iff] at hi hj
  have hle : (knnPerm X x).symm i ≤ (knnPerm X x).symm j := by
    rw [Fin.le_iff_val_le_val]; omega
  simpa only [Equiv.apply_symm_apply] using monotone_dist_knnPerm X x hle

/-- If $i \in N_k(x)$, strictly fewer than $k$ sample points lie strictly closer to $x$ than
$X_i$. -/
theorem card_dist_lt_of_mem_knnIndices {n : ℕ} {X : Fin n → 𝒳} {x : 𝒳} {k : ℕ} {i : Fin n}
    (hi : i ∈ knnIndices X x k) :
    Nat.card {j : Fin n // dist (X j) x < dist (X i) x} < k := by
  classical
  have hlt := mem_knnIndices_iff_natCard.mp hi
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hlt ⊢
  refine (Finset.card_le_card fun j hj ↦ ?_).trans_lt hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact Or.inl hj

/-- Uniform $k$-nearest neighbor local weight
$W_{k, i}(X; x) = k^{-1} \mathbf{1}_{i \in N_k(x)}$. -/
noncomputable def knnUniformWeight {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) (k : ℕ) (i : Fin n) : ℝ :=
  if i ∈ knnIndices X x k then (k : ℝ)⁻¹ else 0

/-- Definitional expansion of `knnUniformWeight`. -/
lemma knnUniformWeight_def {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) (k : ℕ) :
    knnUniformWeight X x k = fun i ↦ if i ∈ knnIndices X x k then (k : ℝ)⁻¹ else 0 := by rfl

/-- Pointwise evaluation of `knnUniformWeight`. -/
@[grind =] lemma knnUniformWeight_apply {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) (k : ℕ) (i : Fin n) :
    knnUniformWeight X x k i = if i ∈ knnIndices X x k then (k : ℝ)⁻¹ else 0 := by rfl

/-- Every $k$-NN weight is nonnegative. -/
theorem knnUniformWeight_nonneg {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) (k : ℕ) (i : Fin n) :
    0 ≤ knnUniformWeight X x k i := by
  rw [knnUniformWeight_apply]; split_ifs <;> positivity

/-- Every $k$-NN weight is at most $k^{-1}$. -/
theorem knnUniformWeight_le_inv {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) (k : ℕ) (i : Fin n) :
    knnUniformWeight X x k i ≤ (k : ℝ)⁻¹ := by
  rw [knnUniformWeight_apply]
  split_ifs
  · exact le_rfl
  · positivity

/-- Every $k$-NN weight is at most $1$. -/
theorem knnUniformWeight_le_one {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) (k : ℕ) (i : Fin n) :
    knnUniformWeight X x k i ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [knnUniformWeight_apply]
  · exact (knnUniformWeight_le_inv X x k i).trans
      (inv_le_one_of_one_le₀ (by exact_mod_cast hk))

/-- Whenever $0 < k \le n$, the $k$-NN weights sum to $1$. -/
theorem sum_knnUniformWeight_eq_one {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) {k : ℕ}
    (hk₀ : 0 < k) (hkn : k ≤ n) :
    ∑ i : Fin n, knnUniformWeight X x k i = 1 := by
  simp only [knnUniformWeight_apply, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    card_knnIndices_eq X x hkn, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk₀.ne')

/-- Whenever $0 < k \le n$, the squared $k$-NN weights sum to $k^{-1}$. -/
theorem sum_knnUniformWeight_sq_eq {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) {k : ℕ}
    (hk₀ : 0 < k) (hkn : k ≤ n) :
    ∑ i : Fin n, knnUniformWeight X x k i ^ 2 = (k : ℝ)⁻¹ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₀.ne'
  have hsq : ∀ i : Fin n, knnUniformWeight X x k i ^ 2 =
      if i ∈ knnIndices X x k then ((k : ℝ)⁻¹) ^ 2 else 0 := fun i ↦ by
    rw [knnUniformWeight_apply]; split_ifs <;> simp
  simp only [hsq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    card_knnIndices_eq X x hkn, nsmul_eq_mul]
  field_simp [hk_ne]

/-- The $k$-nearest neighbor regression estimator
$\widetilde{m}_k(x) = k^{-1} \sum_{i \in N_k(x)} Y_i$. -/
noncomputable def knnRegression {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → ℝ) (k : ℕ) (x : 𝒳) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i ∈ knnIndices X x k, Y i

/-- Definitional expansion of `knnRegression`. -/
lemma knnRegression_def {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → ℝ) (k : ℕ) :
    knnRegression X Y k = fun x ↦ (k : ℝ)⁻¹ * ∑ i ∈ knnIndices X x k, Y i := by rfl

/-- Pointwise evaluation of `knnRegression`. -/
@[grind =] lemma knnRegression_apply {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → ℝ) (k : ℕ) (x : 𝒳) :
    knnRegression X Y k x = (k : ℝ)⁻¹ * ∑ i ∈ knnIndices X x k, Y i := by rfl

/-- `knnRegression` coincides with the general `linearSmoother` evaluated at
`knnUniformWeight X x k`. -/
theorem knnRegression_eq_linearSmoother {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → ℝ) (k : ℕ) (x : 𝒳) :
    knnRegression X Y k x = linearSmoother (knnUniformWeight X x k) Y := by
  rw [knnRegression_apply, linearSmoother_apply, Finset.mul_sum]
  symm
  calc ∑ i : Fin n, knnUniformWeight X x k i * Y i
      = ∑ i : Fin n, if i ∈ knnIndices X x k then (k : ℝ)⁻¹ * Y i else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [knnUniformWeight_apply]; split_ifs <;> simp
    _ = ∑ i ∈ knnIndices X x k, (k : ℝ)⁻¹ * Y i := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Boundedness of `knnRegression`: if $|Y_i| \le \gamma$ for all $i$ and $0 < k \le n$, then
$|\widetilde{m}_k(x)| \le \gamma$. -/
theorem abs_knnRegression_le {n : ℕ} (X : Fin n → 𝒳) {Y : Fin n → ℝ} {k : ℕ} (x : 𝒳) {γ : ℝ}
    (hk₀ : 0 < k) (hkn : k ≤ n) (hY : ∀ i, |Y i| ≤ γ) :
    |knnRegression X Y k x| ≤ γ := by
  rw [knnRegression_eq_linearSmoother, linearSmoother_apply]
  calc |∑ i : Fin n, knnUniformWeight X x k i * Y i|
      ≤ ∑ i : Fin n, |knnUniformWeight X x k i * Y i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, knnUniformWeight X x k i * |Y i| :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (knnUniformWeight_nonneg X x k i)]
    _ ≤ ∑ i : Fin n, knnUniformWeight X x k i * γ :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hY i) (knnUniformWeight_nonneg X x k i)
    _ = γ := by rw [← Finset.sum_mul, sum_knnUniformWeight_eq_one X x hk₀ hkn, one_mul]

/-- Distance from $x$ to its $k$-th nearest neighbor among $X_0, \dots, X_{n-1}$, guarded to $0$
when $k = 0$ or $k > n$. -/
noncomputable def knnRadius {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) (k : ℕ) : ℝ :=
  if h : 0 < k ∧ k ≤ n then dist (X (knnPerm X x ⟨k - 1, by omega⟩)) x else 0

/-- Definitional expansion of `knnRadius`. -/
lemma knnRadius_def {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) (k : ℕ) :
    knnRadius X x k =
      if h : 0 < k ∧ k ≤ n then dist (X (knnPerm X x ⟨k - 1, by omega⟩)) x else 0 := by rfl

/-- `knnRadius` is always nonnegative. -/
theorem knnRadius_nonneg {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) (k : ℕ) :
    0 ≤ knnRadius X x k := by
  rw [knnRadius_def]; split_ifs <;> [exact dist_nonneg; exact le_rfl]

/-- Every $k$-nearest neighbor lies within distance `knnRadius X x k` of $x$. -/
theorem dist_le_knnRadius_of_mem_knnIndices {n : ℕ} {X : Fin n → 𝒳} {x : 𝒳} {k : ℕ} {i : Fin n}
    (hk₀ : 0 < k) (hkn : k ≤ n) (hi : i ∈ knnIndices X x k) :
    dist (X i) x ≤ knnRadius X x k := by
  rw [knnRadius_def]
  split_ifs with h
  · have hlt : ((knnPerm X x).symm i : ℕ) < k := mem_knnIndices_iff.mp hi
    have hle : (knnPerm X x).symm i ≤ ⟨k - 1, by omega⟩ := by
      rw [Fin.le_iff_val_le_val]
      exact Nat.le_pred_of_lt hlt
    simpa only [Equiv.apply_symm_apply] using monotone_dist_knnPerm X x hle
  · exact absurd ⟨hk₀, hkn⟩ h

/-- Threshold characterization of `knnRadius X x k ≤ r`: for $0 < k \le n$, it holds iff at least
$k$ sample points lie in the closed ball $\overline{B}(x, r)$. -/
theorem knnRadius_le_iff {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) {k : ℕ} (hk₀ : 0 < k) (hkn : k ≤ n)
    (r : ℝ) :
    knnRadius X x k ≤ r ↔ k ≤ Nat.card {i : Fin n // dist (X i) x ≤ r} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, knnRadius_def]
  split_ifs with h
  · have hmono := monotone_dist_knnPerm X x
    have h1 :=
      (Tuple.lt_card_le_iff_apply_le_of_monotone (j := ⟨k - 1, by omega⟩) (a := r) hmono).symm
    have hcard : (Finset.univ.filter fun i : Fin n ↦ dist (X (knnPerm X x i)) x ≤ r).card =
        (Finset.univ.filter fun i : Fin n ↦ dist (X i) x ≤ r).card := by
      refine Finset.card_bij (fun i _ ↦ knnPerm X x i) ?_ ?_ ?_
      · intro i hi; simpa using hi
      · intro i₁ _ i₂ _ h; exact (knnPerm X x).injective h
      · intro j hj
        exact ⟨(knnPerm X x).symm j, by simpa using hj, by simp⟩
    rw [h1, hcard]
    change k - 1 < _ ↔ _
    omega
  · exact absurd ⟨hk₀, hkn⟩ h

/-- Strict threshold characterization of `knnRadius X x k < r`: for $0 < k \le n$, it holds iff at
least $k$ sample points lie in the open ball $B(x, r)$. -/
theorem knnRadius_lt_iff {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) {k : ℕ} (hk₀ : 0 < k) (hkn : k ≤ n)
    (r : ℝ) :
    knnRadius X x k < r ↔ k ≤ Nat.card {i : Fin n // dist (X i) x < r} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, knnRadius_def]
  split_ifs with h
  · have hmono := monotone_dist_knnPerm X x
    have h1 :=
      (Tuple.lt_card_lt_iff_apply_lt_of_monotone (j := ⟨k - 1, by omega⟩) (a := r) hmono).symm
    have hcard : (Finset.univ.filter fun i : Fin n ↦ dist (X (knnPerm X x i)) x < r).card =
        (Finset.univ.filter fun i : Fin n ↦ dist (X i) x < r).card := by
      refine Finset.card_bij (fun i _ ↦ knnPerm X x i) ?_ ?_ ?_
      · intro i hi; simpa using hi
      · intro i₁ _ i₂ _ h; exact (knnPerm X x).injective h
      · intro j hj
        exact ⟨(knnPerm X x).symm j, by simpa using hj, by simp⟩
    rw [h1, hcard]
    change k - 1 < _ ↔ _
    omega
  · exact absurd ⟨hk₀, hkn⟩ h

end KNNDefinitions

attribute [local irreducible] knnIndices knnUniformWeight knnRegression knnRadius

/-! ### 2. Joint Borel Measurability of $k$-NN Objects -/

section KNNMeasurability
variable {𝒳 : Type*} [PseudoMetricSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
  [SecondCountableTopology 𝒳]

private lemma measurable_dist_eval {n : ℕ} (i : Fin n) :
    Measurable (fun p : (Fin n → 𝒳) × 𝒳 ↦ dist (p.1 i) p.2) :=
  continuous_dist.measurable.comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)

/-- For every fixed index $i \in \mathrm{Fin}\,n$, the selection event
$\{(X, x) \mid i \in N_k(x)\}$ is jointly Borel measurable. -/
theorem measurableSet_mem_knnIndices {n : ℕ} (k : ℕ) (i : Fin n) :
    MeasurableSet {p : (Fin n → 𝒳) × 𝒳 | i ∈ knnIndices p.1 p.2 k} := by
  classical
  let E : Fin n → Set ((Fin n → 𝒳) × 𝒳) := fun j ↦
    {q | dist (q.1 j) q.2 < dist (q.1 i) q.2 ∨
      (dist (q.1 j) q.2 = dist (q.1 i) q.2 ∧ j < i)}
  have hE_meas : ∀ j : Fin n, MeasurableSet (E j) := fun j ↦
    (measurableSet_lt (measurable_dist_eval (𝒳 := 𝒳) j) (measurable_dist_eval (𝒳 := 𝒳) i)).union
      ((measurableSet_eq_fun (measurable_dist_eval (𝒳 := 𝒳) j)
        (measurable_dist_eval (𝒳 := 𝒳) i)).inter (MeasurableSet.const (j < i)))
  have hmeas_sum : Measurable (fun p : (Fin n → 𝒳) × 𝒳 ↦
      ∑ j : Fin n, (E j).indicator (fun _ ↦ (1 : ℕ)) p) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.indicator (hE_meas j)
  have hset : {p : (Fin n → 𝒳) × 𝒳 | i ∈ knnIndices p.1 p.2 k} =
      {p : (Fin n → 𝒳) × 𝒳 | ∑ j : Fin n, (E j).indicator (fun _ ↦ (1 : ℕ)) p < k} := by
    ext p
    simp only [mem_ofPred_eq, mem_knnIndices_iff_natCard, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.card_filter]
    refine iff_of_eq (congrArg (· < k) (Finset.sum_congr rfl fun j _ ↦ ?_))
    change (if p ∈ E j then 1 else 0) = (E j).indicator (fun _ ↦ (1 : ℕ)) p
    split_ifs with hj
    · exact (Set.indicator_of_mem hj (fun _ ↦ (1 : ℕ))).symm
    · exact (Set.indicator_of_notMem hj (fun _ ↦ (1 : ℕ))).symm
  rw [hset]
  exact measurableSet_lt hmeas_sum measurable_const

/-- Joint Borel measurability of `knnUniformWeight` in $(X, x)$. -/
theorem measurable_knnUniformWeight {n : ℕ} (k : ℕ) (i : Fin n) :
    Measurable (fun p : (Fin n → 𝒳) × 𝒳 ↦ knnUniformWeight p.1 p.2 k i) := by
  let S : Set ((Fin n → 𝒳) × 𝒳) := {q | i ∈ knnIndices q.1 q.2 k}
  have hfun : (fun p : (Fin n → 𝒳) × 𝒳 ↦ knnUniformWeight p.1 p.2 k i) =
      S.indicator (fun _ ↦ (k : ℝ)⁻¹) := by
    ext p
    rw [knnUniformWeight_apply]
    change (if p ∈ S then (k : ℝ)⁻¹ else 0) = S.indicator (fun _ ↦ (k : ℝ)⁻¹) p
    split_ifs with h
    · exact (Set.indicator_of_mem h (fun _ ↦ (k : ℝ)⁻¹)).symm
    · exact (Set.indicator_of_notMem h (fun _ ↦ (k : ℝ)⁻¹)).symm
  rw [hfun]
  exact measurable_const.indicator (measurableSet_mem_knnIndices k i)

/-- Compositional Borel measurability of `knnUniformWeight`. -/
theorem measurable_knnUniformWeight_comp {α : Type*} [MeasurableSpace α] {n : ℕ}
    {X : α → Fin n → 𝒳} {x : α → 𝒳} (hX : Measurable X) (hx : Measurable x)
    (k : ℕ) (i : Fin n) :
    Measurable (fun a ↦ knnUniformWeight (X a) (x a) k i) := by
  have hw := (measurable_knnUniformWeight (𝒳 := 𝒳) k i).comp (hX.prodMk hx)
  dsimp only [Function.comp_def] at hw
  exact hw

/-- Joint Borel measurability of `knnRegression` in $((X, Y), x)$. -/
theorem measurable_knnRegression {n : ℕ} (k : ℕ) :
    Measurable (fun p : ((Fin n → 𝒳) × (Fin n → ℝ)) × 𝒳 ↦
      knnRegression p.1.1 p.1.2 k p.2) := by
  have hfun : (fun p : ((Fin n → 𝒳) × (Fin n → ℝ)) × 𝒳 ↦ knnRegression p.1.1 p.1.2 k p.2) =
      fun p ↦ ∑ i : Fin n, knnUniformWeight p.1.1 p.2 k i * p.1.2 i := by
    ext p; rw [knnRegression_eq_linearSmoother, linearSmoother_apply]
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hw : Measurable (fun p : ((Fin n → 𝒳) × (Fin n → ℝ)) × 𝒳 ↦ knnUniformWeight p.1.1 p.2 k i) :=
    measurable_knnUniformWeight_comp (measurable_fst.comp measurable_fst) measurable_snd k i
  have hy : Measurable (fun p : ((Fin n → 𝒳) × (Fin n → ℝ)) × 𝒳 ↦ p.1.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  exact hw.mul hy

/-- Compositional Borel measurability of `knnRegression`. -/
theorem measurable_knnRegression_comp {α : Type*} [MeasurableSpace α] {n : ℕ}
    {X : α → Fin n → 𝒳} {Y : α → Fin n → ℝ} {x : α → 𝒳}
    (hX : Measurable X) (hY : Measurable Y) (hx : Measurable x) (k : ℕ) :
    Measurable (fun a ↦ knnRegression (X a) (Y a) k (x a)) := by
  have hm := (measurable_knnRegression (𝒳 := 𝒳) k).comp ((hX.prodMk hY).prodMk hx)
  dsimp only [Function.comp_def] at hm
  exact hm

/-- Joint Borel measurability of `knnRadius` in $(X, x)$. -/
theorem measurable_knnRadius {n : ℕ} (k : ℕ) :
    Measurable (fun p : (Fin n → 𝒳) × 𝒳 ↦ knnRadius p.1 p.2 k) := by
  classical
  by_cases h : 0 < k ∧ k ≤ n
  · refine measurable_of_Iic fun r ↦ ?_
    let E : Fin n → Set ((Fin n → 𝒳) × 𝒳) := fun i ↦ {q | dist (q.1 i) q.2 ≤ r}
    have heq : (fun p : (Fin n → 𝒳) × 𝒳 ↦ knnRadius p.1 p.2 k) ⁻¹' Iic r =
        {p : (Fin n → 𝒳) × 𝒳 |
          k ≤ ∑ i : Fin n, (E i).indicator (fun _ ↦ (1 : ℕ)) p} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_Iic, mem_ofPred_eq,
        knnRadius_le_iff p.1 p.2 h.1 h.2, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Finset.card_filter]
      refine iff_of_eq (congrArg (k ≤ ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
      change (if p ∈ E i then 1 else 0) = (E i).indicator (fun _ ↦ (1 : ℕ)) p
      split_ifs with hd
      · exact (Set.indicator_of_mem hd (fun _ ↦ (1 : ℕ))).symm
      · exact (Set.indicator_of_notMem hd (fun _ ↦ (1 : ℕ))).symm
    rw [heq]
    refine measurableSet_le measurable_const (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    exact measurable_const.indicator
      (measurableSet_le (measurable_dist_eval (𝒳 := 𝒳) i) measurable_const)
  · have hzero : (fun p : (Fin n → 𝒳) × 𝒳 ↦ knnRadius p.1 p.2 k) = fun _ ↦ 0 := by
      ext p
      rw [knnRadius_def, dite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    rw [hzero]
    exact measurable_const

end KNNMeasurability

/-! ### 3. Cone Covering, Cone Contraction, and Stone's Lemma -/

section ConeAndStone

/-- **Cone covering lemma** for `EuclideanSpace ℝ (Fin p)`: there exist finitely many unit vectors
$u_0, \dots, u_{\gamma - 1}$ in $\mathbb{R}^p$ such that every nonzero $z \in \mathbb{R}^p$ lies in
a cone $\{z \ne 0 \mid \|\|z\|^{-1} z - u_m\| < 1/2\}$. -/
theorem exists_cone_cover (p : ℕ) :
    ∃ (γ : ℕ) (u : Fin γ → EuclideanSpace ℝ (Fin p)),
      (∀ m, ‖u m‖ = 1) ∧
        ∀ z : EuclideanSpace ℝ (Fin p), z ≠ 0 → ∃ m, ‖‖z‖⁻¹ • z - u m‖ < 1 / 2 := by
  classical
  have hcomp : IsCompact (sphere (0 : EuclideanSpace ℝ (Fin p)) 1) := isCompact_sphere 0 1
  have hcov : sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ⊆
      ⋃ y ∈ sphere (0 : EuclideanSpace ℝ (Fin p)) 1, ball y (1 / 2) := fun y hy ↦
    mem_biUnion hy (mem_ball_self (by norm_num))
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ :=
    hcomp.elim_finite_subcover_image (fun y _ ↦ isOpen_ball) hcov
  let t : Finset (EuclideanSpace ℝ (Fin p)) := hs_fin.toFinset
  let e : Fin t.card ≃ t := t.equivFin.symm
  refine ⟨t.card, fun m ↦ (e m : EuclideanSpace ℝ (Fin p)), fun m ↦ ?_, fun z hz ↦ ?_⟩
  · have hmem : (e m : EuclideanSpace ℝ (Fin p)) ∈ sphere (0 : EuclideanSpace ℝ (Fin p)) 1 :=
      hs_sub (hs_fin.mem_toFinset.mp (e m).2)
    simpa [mem_sphere_zero_iff_norm] using hmem
  · have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hunit : ‖z‖⁻¹ • z ∈ sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hz_norm.le), inv_mul_cancel₀ hz_norm.ne']
    obtain ⟨y, hy_s, hy_ball⟩ := mem_iUnion₂.mp (hs_cov hunit)
    have hy_t : y ∈ t := hs_fin.mem_toFinset.mpr hy_s
    refine ⟨e.symm ⟨y, hy_t⟩, ?_⟩
    dsimp only
    rw [Equiv.apply_symm_apply]
    rw [mem_ball, dist_eq_norm] at hy_ball
    exact hy_ball

/-- Canonical cone covering number $\gamma_p$ of the unit sphere in `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def coneCoverCard (p : ℕ) : ℕ :=
  (exists_cone_cover p).choose

/-- Canonical unit-vector cone centers $u_0, \dots, u_{\gamma_p - 1}$ in
`EuclideanSpace ℝ (Fin p)`. -/
noncomputable def coneCoverVec (p : ℕ) : Fin (coneCoverCard p) → EuclideanSpace ℝ (Fin p) :=
  (exists_cone_cover p).choose_spec.choose

/-- Every canonical cone center `coneCoverVec p m` has unit norm. -/
theorem norm_coneCoverVec (p : ℕ) (m : Fin (coneCoverCard p)) :
    ‖coneCoverVec p m‖ = 1 :=
  (exists_cone_cover p).choose_spec.choose_spec.1 m

/-- Every nonzero vector $z \in \mathbb{R}^p$ satisfies $\|\|z\|^{-1} z - u_m\| < 1/2$ for some
canonical cone center `coneCoverVec p m`. -/
theorem exists_coneCoverVec_dist_lt (p : ℕ) {z : EuclideanSpace ℝ (Fin p)} (hz : z ≠ 0) :
    ∃ m : Fin (coneCoverCard p), ‖‖z‖⁻¹ • z - coneCoverVec p m‖ < 1 / 2 :=
  (exists_cone_cover p).choose_spec.choose_spec.2 z hz

/-- **Cone distance contraction**: in any real normed vector space, two nonzero vectors $x, y$ in
the same $1/2$-cone around $u$ with $0 < \|x\| \le \|y\|$ satisfy $\|y - x\| < \|y\|$ strictly. -/
theorem cone_dist_lt_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y u : E} (hx_pos : 0 < ‖x‖) (hxy : ‖x‖ ≤ ‖y‖)
    (hx_cone : ‖‖x‖⁻¹ • x - u‖ < 1 / 2) (hy_cone : ‖‖y‖⁻¹ • y - u‖ < 1 / 2) :
    ‖y - x‖ < ‖y‖ := by
  have hy_pos : 0 < ‖y‖ := hx_pos.trans_le hxy
  have hunit_diff : ‖‖y‖⁻¹ • y - ‖x‖⁻¹ • x‖ < 1 := by
    calc ‖‖y‖⁻¹ • y - ‖x‖⁻¹ • x‖
        = ‖(‖y‖⁻¹ • y - u) + (u - ‖x‖⁻¹ • x)‖ := by abel_nf
      _ ≤ ‖‖y‖⁻¹ • y - u‖ + ‖u - ‖x‖⁻¹ • x‖ := norm_add_le _ _
      _ = ‖‖y‖⁻¹ • y - u‖ + ‖‖x‖⁻¹ • x - u‖ := by rw [norm_sub_rev u]
      _ < 1 / 2 + 1 / 2 := add_lt_add hy_cone hx_cone
      _ = 1 := by norm_num
  have hdecomp : y - x = (1 - ‖x‖ / ‖y‖) • y + ‖x‖ • (‖y‖⁻¹ • y - ‖x‖⁻¹ • x) := by
    rw [sub_smul, one_smul, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul,
      div_eq_mul_inv]
    abel
  have hcoeff_nn : 0 ≤ 1 - ‖x‖ / ‖y‖ := sub_nonneg.mpr ((div_le_one hy_pos).mpr hxy)
  calc ‖y - x‖
      = ‖(1 - ‖x‖ / ‖y‖) • y + ‖x‖ • (‖y‖⁻¹ • y - ‖x‖⁻¹ • x)‖ := by rw [hdecomp]
    _ ≤ ‖(1 - ‖x‖ / ‖y‖) • y‖ + ‖‖x‖ • (‖y‖⁻¹ • y - ‖x‖⁻¹ • x)‖ := norm_add_le _ _
    _ = (1 - ‖x‖ / ‖y‖) * ‖y‖ + ‖x‖ * ‖‖y‖⁻¹ • y - ‖x‖⁻¹ • x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hcoeff_nn,
            Real.norm_of_nonneg hx_pos.le]
    _ < (1 - ‖x‖ / ‖y‖) * ‖y‖ + ‖x‖ * 1 := by gcongr
    _ = ‖y‖ := by
          rw [mul_one, sub_mul, one_mul, div_mul_cancel₀ _ hy_pos.ne', sub_add_cancel]

/-- **Stone's deterministic cone bound**: for any $n + 1$ points $z_0, \dots, z_n \in \mathbb{R}^p$
and $k \in \mathbb{N}$, the number of indices $i \in \mathrm{Fin}\,n$ such that $z_i \ne z_n$ and
$z_n$ (placed in slot $i$) is among the $k$ nearest neighbors of $z_i$ in the remaining $n$ points
is at most $k \cdot \gamma_p$. -/
theorem knn_stone_lemma {p n k : ℕ} (z : Fin (n + 1) → EuclideanSpace ℝ (Fin p)) :
    Nat.card {i : Fin n //
      z i.castSucc ≠ z (Fin.last n) ∧
        i ∈ knnIndices (Function.update (fun j : Fin n ↦ z j.castSucc) i (z (Fin.last n)))
          (z i.castSucc) k} ≤ k * coneCoverCard p := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    z i.castSucc ≠ z (Fin.last n) ∧
      i ∈ knnIndices (Function.update (fun j : Fin n ↦ z j.castSucc) i (z (Fin.last n)))
        (z i.castSucc) k
  let y : Fin n → EuclideanSpace ℝ (Fin p) := fun i ↦ z i.castSucc - z (Fin.last n)
  let Sm : Fin (coneCoverCard p) → Finset (Fin n) := fun m ↦
    S.filter fun i ↦ ‖‖y i‖⁻¹ • y i - coneCoverVec p m‖ < 1 / 2
  have hS_sub : S ⊆ Finset.univ.biUnion Sm := by
    intro i hi
    have hne : y i ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hi).2.1
    obtain ⟨m, hm⟩ := exists_coneCoverVec_dist_lt p hne
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, Finset.mem_filter.mpr ⟨hi, hm⟩⟩
  have hSm_card : ∀ m : Fin (coneCoverCard p), (Sm m).card ≤ k := by
    intro m
    by_contra hgt
    push Not at hgt
    have hne : (Sm m).Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hgt)
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := (Sm m).exists_max_image (fun i ↦ ‖y i‖) hne
    have hi₀_S : i₀ ∈ S := (Finset.mem_filter.mp hi₀_mem).1
    have hi₀_cone : ‖‖y i₀‖⁻¹ • y i₀ - coneCoverVec p m‖ < 1 / 2 :=
      (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_knn : i₀ ∈ knnIndices
        (Function.update (fun j : Fin n ↦ z j.castSucc) i₀ (z (Fin.last n))) (z i₀.castSucc) k :=
      (Finset.mem_filter.mp hi₀_S).2.2
    have hlt_card := card_dist_lt_of_mem_knnIndices hi₀_knn
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hlt_card
    have herase_sub : (Sm m).erase i₀ ⊆ Finset.univ.filter fun j : Fin n ↦
        dist (Function.update (fun r : Fin n ↦ z r.castSucc) i₀ (z (Fin.last n)) j)
          (z i₀.castSucc) <
        dist (Function.update (fun r : Fin n ↦ z r.castSucc) i₀ (z (Fin.last n)) i₀)
          (z i₀.castSucc) := by
      intro j hj
      rcases Finset.mem_erase.mp hj with ⟨hj_ne, hj_mem⟩
      have hj_S : j ∈ S := (Finset.mem_filter.mp hj_mem).1
      have hj_cone : ‖‖y j‖⁻¹ • y j - coneCoverVec p m‖ < 1 / 2 :=
        (Finset.mem_filter.mp hj_mem).2
      have hj_pos : 0 < ‖y j‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hj_S).2.1)
      have hj_le : ‖y j‖ ≤ ‖y i₀‖ := hi₀_max j hj_mem
      have hdist_lt : ‖y i₀ - y j‖ < ‖y i₀‖ :=
        cone_dist_lt_of_norm_le hj_pos hj_le hj_cone hi₀_cone
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Function.update_of_ne hj_ne, Function.update_self, dist_eq_norm]
      have hsub1 : z j.castSucc - z i₀.castSucc = -(y i₀ - y j) := by dsimp [y]; abel
      have hsub2 : z (Fin.last n) - z i₀.castSucc = -y i₀ := by dsimp [y]; abel
      rw [hsub1, hsub2, norm_neg, norm_neg]
      exact hdist_lt
    have hcard_erase : k ≤ ((Sm m).erase i₀).card := by
      rw [Finset.card_erase_of_mem hi₀_mem]; omega
    exact not_lt_of_ge (hcard_erase.trans (Finset.card_le_card herase_sub)) hlt_card
  calc S.card
      ≤ (Finset.univ.biUnion Sm).card := Finset.card_le_card hS_sub
    _ ≤ ∑ m : Fin (coneCoverCard p), (Sm m).card := Finset.card_biUnion_le
    _ ≤ ∑ _m : Fin (coneCoverCard p), k := Finset.sum_le_sum fun m _ ↦ hSm_card m
    _ = k * coneCoverCard p := by simp [Nat.mul_comm]

/-- **Stone's expectation inequality** for pairwise-transposition-exchangeable Euclidean covariates:
for any nonnegative measurable $f : \mathbb{R}^p \to \mathbb{R}$ with $f \circ X_n \in L^1(\mu)$
and $0 < k \le n$,
$\mathbb{E}\bigl[\sum_{i=0}^{n-1} W_{k, i}(X_{<n}; X_n) f(X_i)\bigr] \le
(1 + \gamma_p) \mathbb{E}[f(X_n)]$. -/
theorem integral_sum_knnUniformWeight_mul_le_of_exchangeable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p n k : ℕ} (hk₀ : 0 < k) (hkn : k ≤ n)
    {X : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin p)} (hX_meas : ∀ j, Measurable (X j))
    (hexch : ∀ i : Fin n,
      IdentDistrib (fun ω j ↦ X (Equiv.swap i.castSucc (Fin.last n) j) ω)
        (fun ω j ↦ X j ω) μ μ)
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable (fun ω ↦ f (X (Fin.last n) ω)) μ) :
    ∫ ω, ∑ i : Fin n,
        knnUniformWeight (fun j : Fin n ↦ X j.castSucc ω) (X (Fin.last n) ω) k i *
          f (X i.castSucc ω) ∂μ
      ≤ (1 + (coneCoverCard p : ℝ)) * ∫ ω, f (X (Fin.last n) ω) ∂μ := by
  classical
  have hX_tuple : Measurable (fun ω (j : Fin (n + 1)) ↦ X j ω) :=
    measurable_pi_iff.mpr hX_meas
  let W : (Fin (n + 1) → EuclideanSpace ℝ (Fin p)) → Fin n → ℝ :=
    fun z i ↦ knnUniformWeight (fun j : Fin n ↦ z j.castSucc) (z (Fin.last n)) k i
  have hW_meas : ∀ i : Fin n, Measurable (fun z ↦ W z i) := fun i ↦
    measurable_knnUniformWeight_comp
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc)
      (measurable_pi_apply (Fin.last n)) k i
  let G : Fin n → (Fin (n + 1) → EuclideanSpace ℝ (Fin p)) → ℝ :=
    fun i z ↦ if z i.castSucc ≠ z (Fin.last n) then W z i * f (z i.castSucc) else 0
  let D : (Fin (n + 1) → EuclideanSpace ℝ (Fin p)) → ℝ :=
    fun z ↦ ∑ i : Fin n, if z i.castSucc = z (Fin.last n) then W z i * f (z i.castSucc) else 0
  have hG_meas : ∀ i : Fin n, Measurable (G i) := fun i ↦ by
    let Sg : Set (Fin (n + 1) → EuclideanSpace ℝ (Fin p)) :=
      {z | z i.castSucc ≠ z (Fin.last n)}
    have hset : MeasurableSet Sg :=
      (measurableSet_eq_fun (measurable_pi_apply i.castSucc)
        (measurable_pi_apply (Fin.last n))).compl
    have heq : G i = Sg.indicator (fun z ↦ W z i * f (z i.castSucc)) := by
      ext z
      change (if z ∈ Sg then W z i * f (z i.castSucc) else 0) =
        Sg.indicator (fun z ↦ W z i * f (z i.castSucc)) z
      split_ifs with h
      · exact (Set.indicator_of_mem h (fun z ↦ W z i * f (z i.castSucc))).symm
      · exact (Set.indicator_of_notMem h (fun z ↦ W z i * f (z i.castSucc))).symm
    rw [heq]
    exact ((hW_meas i).mul (hf_meas.comp (measurable_pi_apply i.castSucc))).indicator hset
  have hD_meas : Measurable D := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    let Sd : Set (Fin (n + 1) → EuclideanSpace ℝ (Fin p)) :=
      {z | z i.castSucc = z (Fin.last n)}
    have hset : MeasurableSet Sd :=
      measurableSet_eq_fun (measurable_pi_apply i.castSucc) (measurable_pi_apply (Fin.last n))
    have heq : (fun z : Fin (n + 1) → EuclideanSpace ℝ (Fin p) ↦
        if z i.castSucc = z (Fin.last n) then W z i * f (z i.castSucc) else 0) =
        Sd.indicator (fun z ↦ W z i * f (z i.castSucc)) := by
      ext z
      change (if z ∈ Sd then W z i * f (z i.castSucc) else 0) =
        Sd.indicator (fun z ↦ W z i * f (z i.castSucc)) z
      split_ifs with h
      · exact (Set.indicator_of_mem h (fun z ↦ W z i * f (z i.castSucc))).symm
      · exact (Set.indicator_of_notMem h (fun z ↦ W z i * f (z i.castSucc))).symm
    rw [heq]
    exact ((hW_meas i).mul (hf_meas.comp (measurable_pi_apply i.castSucc))).indicator hset
  have hf_int_i : ∀ i : Fin n, Integrable (fun ω ↦ f (X i.castSucc ω)) μ := fun i ↦ by
    have hid : IdentDistrib (fun ω ↦ X i.castSucc ω) (fun ω ↦ X (Fin.last n) ω) μ μ := by
      have := (hexch i).comp (measurable_pi_apply (Fin.last n))
      simpa only [Function.comp_def, Equiv.swap_apply_right] using this
    exact (hid.comp hf_meas).integrable_iff.mpr hf_int
  have hG_int : ∀ i : Fin n, Integrable (fun ω ↦ G i (fun j ↦ X j ω)) μ := fun i ↦ by
    refine (hf_int_i i).mono' ((hG_meas i).comp hX_tuple).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ G i (fun j ↦ X j ω) := by
      dsimp [G, W]
      by_cases h : X i.castSucc ω ≠ X (Fin.last n) ω
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
        exact mul_nonneg (knnUniformWeight_nonneg _ _ _ _) (hf_nn _)
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    rw [Real.norm_of_nonneg hnn]
    dsimp [G, W]
    by_cases h : X i.castSucc ω ≠ X (Fin.last n) ω
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
      exact (mul_le_mul_of_nonneg_right (knnUniformWeight_le_one _ _ _ _)
        (hf_nn _)).trans_eq (one_mul _)
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
      exact hf_nn _
  have hD_le : ∀ z, D z ≤ f (z (Fin.last n)) := fun z ↦ by
    calc D z
        = ∑ i : Fin n,
            (if z i.castSucc = z (Fin.last n) then W z i else 0) * f (z (Fin.last n)) :=
            Finset.sum_congr rfl fun i _ ↦ by split_ifs with h <;> simp [h]
      _ = (∑ i : Fin n, if z i.castSucc = z (Fin.last n) then W z i else 0) *
            f (z (Fin.last n)) := by
            rw [Finset.sum_mul]
      _ ≤ (∑ i : Fin n, W z i) * f (z (Fin.last n)) := by
            refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (hf_nn _)
            split_ifs
            · exact le_rfl
            · exact knnUniformWeight_nonneg _ _ _ _
      _ = f (z (Fin.last n)) := by
            rw [sum_knnUniformWeight_eq_one _ _ hk₀ hkn, one_mul]
  have hD_int : Integrable (fun ω ↦ D (fun j ↦ X j ω)) μ := by
    refine hf_int.mono' (hD_meas.comp hX_tuple).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ D (fun j ↦ X j ω) := Finset.sum_nonneg fun i _ ↦ by
      split_ifs
      · exact mul_nonneg (knnUniformWeight_nonneg _ _ _ _) (hf_nn _)
      · exact le_rfl
    rw [Real.norm_of_nonneg hnn]
    exact hD_le (fun j ↦ X j ω)
  have hsplit : (fun ω ↦ ∑ i : Fin n, W (fun j ↦ X j ω) i * f (X i.castSucc ω)) =
      fun ω ↦ D (fun j ↦ X j ω) + ∑ i : Fin n, G i (fun j ↦ X j ω) := by
    ext ω
    dsimp [D, G]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : X i.castSucc ω = X (Fin.last n) ω <;> simp [h]
  have hswap_eq : ∀ i : Fin n,
      ∫ ω, G i (fun j ↦ X j ω) ∂μ =
        ∫ ω, G i (fun j ↦ X (Equiv.swap i.castSucc (Fin.last n) j) ω) ∂μ := fun i ↦
    ((hexch i).comp (hG_meas i)).integral_eq.symm
  have hG_swap_int : ∀ i : Fin n,
      Integrable (fun ω ↦ G i (fun j ↦ X (Equiv.swap i.castSucc (Fin.last n) j) ω)) μ := fun i ↦
    ((hexch i).comp (hG_meas i)).integrable_iff.mpr (hG_int i)
  have hswap_sum_le : ∀ z : Fin (n + 1) → EuclideanSpace ℝ (Fin p),
      ∑ i : Fin n, G i (fun j ↦ z (Equiv.swap i.castSucc (Fin.last n) j)) ≤
        (coneCoverCard p : ℝ) * f (z (Fin.last n)) := by
    intro z
    let P : Fin n → Prop := fun i ↦
      z i.castSucc ≠ z (Fin.last n) ∧
        i ∈ knnIndices (Function.update (fun j : Fin n ↦ z j.castSucc) i (z (Fin.last n)))
          (z i.castSucc) k
    have hterm : ∀ i : Fin n,
        G i (fun j ↦ z (Equiv.swap i.castSucc (Fin.last n) j)) =
          (if P i then (k : ℝ)⁻¹ else 0) * f (z (Fin.last n)) := by
      intro i
      have hupd : (fun j : Fin n ↦ z (Equiv.swap i.castSucc (Fin.last n) j.castSucc)) =
          Function.update (fun j : Fin n ↦ z j.castSucc) i (z (Fin.last n)) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · have h1 : j.castSucc ≠ i.castSucc := fun h ↦ hj (Fin.castSucc_injective n h)
          have h2 : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
          simp [Equiv.swap_apply_of_ne_of_ne h1 h2, hj]
      dsimp [G, W, P]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, hupd,
        ne_comm (a := z (Fin.last n))]
      split_ifs with hne hboth hboth'
      · rw [knnUniformWeight_apply]
        split_ifs with hmem
        · rfl
        · exact absurd hboth.2 hmem
      · rw [knnUniformWeight_apply]
        split_ifs with hmem
        · exact absurd ⟨hne, hmem⟩ hboth
        · simp
      · exact absurd hboth'.1 hne
      · simp
    simp_rw [hterm, ← Finset.sum_mul]
    have hcard_eq : (∑ i : Fin n, if P i then (k : ℝ)⁻¹ else 0) =
        ((Finset.univ.filter P).card : ℝ) * (k : ℝ)⁻¹ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hcard_eq]
    refine mul_le_mul_of_nonneg_right ?_ (hf_nn _)
    have hle_nat : (Finset.univ.filter P).card ≤ k * coneCoverCard p := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact knn_stone_lemma (k := k) z
    have hle : ((Finset.univ.filter P).card : ℝ) ≤ (k : ℝ) * (coneCoverCard p : ℝ) := by
      exact_mod_cast hle_nat
    calc ((Finset.univ.filter P).card : ℝ) * (k : ℝ)⁻¹
        ≤ ((k : ℝ) * (coneCoverCard p : ℝ)) * (k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (Nat.cast_nonneg k))
      _ = (coneCoverCard p : ℝ) := by
          rw [mul_comm (k : ℝ), mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk₀.ne'), mul_one]
  change ∫ ω, ∑ i : Fin n, W (fun j ↦ X j ω) i * f (X i.castSucc ω) ∂μ ≤ _
  rw [hsplit, integral_add hD_int (integrable_finsetSum Finset.univ fun i _ ↦ hG_int i)]
  have hI1 : ∫ ω, D (fun j ↦ X j ω) ∂μ ≤ ∫ ω, f (X (Fin.last n) ω) ∂μ :=
    integral_mono hD_int hf_int fun ω ↦ hD_le (fun j ↦ X j ω)
  have hI2 : ∫ ω, ∑ i : Fin n, G i (fun j ↦ X j ω) ∂μ ≤
      (coneCoverCard p : ℝ) * ∫ ω, f (X (Fin.last n) ω) ∂μ := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hG_int i]
    calc ∑ i : Fin n, ∫ ω, G i (fun j ↦ X j ω) ∂μ
        = ∑ i : Fin n, ∫ ω, G i (fun j ↦ X (Equiv.swap i.castSucc (Fin.last n) j) ω) ∂μ :=
            Finset.sum_congr rfl fun i _ ↦ hswap_eq i
      _ = ∫ ω, ∑ i : Fin n, G i (fun j ↦ X (Equiv.swap i.castSucc (Fin.last n) j) ω) ∂μ :=
            (integral_finsetSum Finset.univ fun i _ ↦ hG_swap_int i).symm
      _ ≤ ∫ ω, (coneCoverCard p : ℝ) * f (X (Fin.last n) ω) ∂μ :=
            integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ hG_swap_int i)
              (hf_int.const_mul _) fun ω ↦ hswap_sum_le (fun j ↦ X j ω)
      _ = (coneCoverCard p : ℝ) * ∫ ω, f (X (Fin.last n) ω) ∂μ := integral_const_mul _ _
  linarith

/-- **Stone's expectation inequality** for i.i.d. Euclidean covariates $X_0, \dots, X_n$. -/
theorem integral_sum_knnUniformWeight_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p n k : ℕ} (hk₀ : 0 < k) (hkn : k ≤ n)
    {X : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin p)} (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X μ)
    (hX_ident : ∀ j, IdentDistrib (X j) (X (Fin.last n)) μ μ)
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable (fun ω ↦ f (X (Fin.last n) ω)) μ) :
    ∫ ω, ∑ i : Fin n,
        knnUniformWeight (fun j : Fin n ↦ X j.castSucc ω) (X (Fin.last n) ω) k i *
          f (X i.castSucc ω) ∂μ
      ≤ (1 + (coneCoverCard p : ℝ)) * ∫ ω, f (X (Fin.last n) ω) ∂μ := by
  refine integral_sum_knnUniformWeight_mul_le_of_exchangeable hk₀ hkn hX_meas (fun i ↦ ?_)
    hf_meas hf_nn hf_int
  let τ := Equiv.swap i.castSucc (Fin.last n)
  have hmap_id : μ.map (fun ω j ↦ X j ω) =
      Measure.pi (fun _ : Fin (n + 1) ↦ μ.map (X (Fin.last n))) := by
    rw [hX_indep.map_fun_eq_pi_map fun j ↦ (hX_meas j).aemeasurable]
    exact congrArg Measure.pi (funext fun j ↦ (hX_ident j).map_eq)
  have hX_tuple : Measurable (fun ω (j : Fin (n + 1)) ↦ X j ω) := measurable_pi_iff.mpr hX_meas
  have hX_tau : Measurable (fun ω (j : Fin (n + 1)) ↦ X (τ j) ω) :=
    measurable_pi_iff.mpr fun j ↦ hX_meas (τ j)
  refine ⟨hX_tau.aemeasurable, hX_tuple.aemeasurable, ?_⟩
  have hcomp : (fun ω (j : Fin (n + 1)) ↦ X (τ j) ω) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin p)) τ.symm) ∘
        (fun ω (j : Fin (n + 1)) ↦ X j ω) := by
    funext ω j
    simp only [Function.comp_apply]
    simpa [τ.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin p))
        τ.symm (fun k ↦ X k ω) (τ j)).symm
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.piCongrLeft _ _).measurable hX_tuple, hmap_id]
  exact (MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin (n + 1) ↦ μ.map (X (Fin.last n))) τ.symm).map_eq

end ConeAndStone

/-! ### 4. Open Euclidean Balls and VC Dimension Bound -/

section OpenBallsVC

/-- The family of all open balls $B(c, r)$ in `EuclideanSpace ℝ (Fin p)`. -/
def openBalls (p : ℕ) : Set (Set (EuclideanSpace ℝ (Fin p))) :=
  {s | ∃ (c : EuclideanSpace ℝ (Fin p)) (r : ℝ), s = ball c r}

/-- Definitional expansion of `openBalls`. -/
lemma openBalls_def (p : ℕ) :
    openBalls p = {s | ∃ (c : EuclideanSpace ℝ (Fin p)) (r : ℝ), s = ball c r} := by rfl

/-- Membership characterization for `openBalls`. -/
@[simp, grind =] theorem mem_openBalls_iff {p : ℕ} {s : Set (EuclideanSpace ℝ (Fin p))} :
    s ∈ openBalls p ↔ ∃ (c : EuclideanSpace ℝ (Fin p)) (r : ℝ), s = ball c r := by rfl

/-- The countable subfamily of open balls in `EuclideanSpace ℝ (Fin p)` with rational center
coordinates and rational radius. -/
def rationalOpenBalls (p : ℕ) : Set (Set (EuclideanSpace ℝ (Fin p))) :=
  {s | ∃ (q : Fin p → ℚ) (r : ℚ),
    s = ball (WithLp.toLp 2 fun j : Fin p ↦ (q j : ℝ)) (r : ℝ)}

/-- Definitional expansion of `rationalOpenBalls`. -/
lemma rationalOpenBalls_def (p : ℕ) :
    rationalOpenBalls p = {s | ∃ (q : Fin p → ℚ) (r : ℚ),
      s = ball (WithLp.toLp 2 fun j : Fin p ↦ (q j : ℝ)) (r : ℝ)} := by rfl

/-- Membership characterization for `rationalOpenBalls`. -/
@[simp, grind =] theorem mem_rationalOpenBalls_iff {p : ℕ} {s : Set (EuclideanSpace ℝ (Fin p))} :
    s ∈ rationalOpenBalls p ↔ ∃ (q : Fin p → ℚ) (r : ℚ),
      s = ball (WithLp.toLp 2 fun j : Fin p ↦ (q j : ℝ)) (r : ℝ) := by rfl

/-- Every rational open ball belongs to `openBalls p`. -/
theorem rationalOpenBalls_subset_openBalls (p : ℕ) :
    rationalOpenBalls p ⊆ openBalls p := by
  rintro s ⟨q, r, rfl⟩
  exact ⟨WithLp.toLp 2 fun j ↦ (q j : ℝ), (r : ℝ), rfl⟩

/-- `rationalOpenBalls p` is countable. -/
theorem countable_rationalOpenBalls (p : ℕ) : (rationalOpenBalls p).Countable := by
  have heq : rationalOpenBalls p =
      range (fun qr : (Fin p → ℚ) × ℚ ↦
        ball (WithLp.toLp 2 fun j : Fin p ↦ (qr.1 j : ℝ)) (qr.2 : ℝ)) := by
    ext s; simp [rationalOpenBalls_def, Prod.exists, eq_comm]
  rw [heq]
  exact Set.countable_range _

/-- Every set in `openBalls p` is Borel measurable. -/
theorem measurableSet_of_mem_openBalls {p : ℕ} {s : Set (EuclideanSpace ℝ (Fin p))}
    (hs : s ∈ openBalls p) : MeasurableSet s := by
  rcases hs with ⟨c, r, rfl⟩
  exact measurableSet_ball

/-- **VC dimension of open balls in $\mathbb{R}^p$**: `openBalls p` has Vapnik--Chervonenkis
dimension at most $p + 2$. Proved by lifting $x \mapsto (1, x, \|x\|^2)$ into the
$(p + 2)$-dimensional space $\mathbb{R} \times \mathbb{R}^p \times \mathbb{R}$. -/
theorem hasVCDimLe_openBalls (p : ℕ) : HasVCDimLe (openBalls p) (p + 2) := by
  classical
  intro S hS_card hshat
  let V := ℝ × EuclideanSpace ℝ (Fin p) × ℝ
  let φ : S → V := fun x ↦
    (1, (x : EuclideanSpace ℝ (Fin p)), ‖(x : EuclideanSpace ℝ (Fin p))‖ ^ 2)
  have hfinrank : Module.finrank ℝ V = p + 2 := by
    dsimp [V]
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  have hnot_indep : ¬ LinearIndependent ℝ φ := by
    intro hindep
    have hle := hindep.fintype_card_le_finrank
    rw [Fintype.card_coe, hS_card, hfinrank] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_indep
  obtain ⟨a, ha_sum, x₀, hx₀_ne⟩ := hnot_indep
  have hpos_coeff : ∃ b : S → ℝ, (∑ x : S, b x • φ x = 0) ∧ ∃ x₁ : S, 0 < b x₁ := by
    rcases lt_or_gt_of_ne hx₀_ne with hlt | hgt
    · refine ⟨fun x ↦ -a x, ?_, x₀, neg_pos.mpr hlt⟩
      simp only [neg_smul, Finset.sum_neg_distrib, ha_sum, neg_zero]
    · exact ⟨a, ha_sum, x₀, hgt⟩
  obtain ⟨b, hb_sum, x₁, hx₁_pos⟩ := hpos_coeff
  let T : Set (EuclideanSpace ℝ (Fin p)) := {y | ∃ h : y ∈ S, 0 < b ⟨y, h⟩}
  have hT_sub : T ⊆ (S : Set (EuclideanSpace ℝ (Fin p))) := fun y hy ↦ hy.1
  obtain ⟨B, hB_mem, hB_eq⟩ := (shattersSet_iff.mp hshat) hT_sub
  rcases hB_mem with ⟨c, r, rfl⟩
  have hr_pos : 0 < r := by
    have hx₁_T : (x₁ : EuclideanSpace ℝ (Fin p)) ∈ T := ⟨x₁.2, hx₁_pos⟩
    have hx₁_B : (x₁ : EuclideanSpace ℝ (Fin p)) ∈ ball c r := by
      have : (x₁ : EuclideanSpace ℝ (Fin p)) ∈ (S : Set _) ∩ ball c r := hB_eq.symm ▸ hx₁_T
      exact this.2
    exact dist_nonneg.trans_lt (mem_ball.mp hx₁_B)
  let ℓ : V →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (‖c‖ ^ 2 - r ^ 2) * v.1 - 2 * inner ℝ c v.2.1 + v.2.2
      map_add' := fun u v ↦ by
        change (‖c‖ ^ 2 - r ^ 2) * (u.1 + v.1) - 2 * inner ℝ c (u.2.1 + v.2.1) + (u.2.2 + v.2.2) =
          ((‖c‖ ^ 2 - r ^ 2) * u.1 - 2 * inner ℝ c u.2.1 + u.2.2) +
            ((‖c‖ ^ 2 - r ^ 2) * v.1 - 2 * inner ℝ c v.2.1 + v.2.2)
        rw [inner_add_right]
        ring
      map_smul' := fun t v ↦ by
        change (‖c‖ ^ 2 - r ^ 2) * (t * v.1) - 2 * inner ℝ c (t • v.2.1) + t * v.2.2 =
          t * ((‖c‖ ^ 2 - r ^ 2) * v.1 - 2 * inner ℝ c v.2.1 + v.2.2)
        rw [inner_smul_right]
        ring }
  have hℓ_eval : ∀ x : EuclideanSpace ℝ (Fin p),
      ℓ (1, x, ‖x‖ ^ 2) = ‖x - c‖ ^ 2 - r ^ 2 := fun x ↦ by
    change (‖c‖ ^ 2 - r ^ 2) * 1 - 2 * inner ℝ c x + ‖x‖ ^ 2 = ‖x - c‖ ^ 2 - r ^ 2
    rw [norm_sub_sq_real, real_inner_comm x c]
    ring
  have hℓ_lt_iff : ∀ x : S, ℓ (φ x) < 0 ↔ 0 < b x := by
    intro x
    rw [hℓ_eval (x : EuclideanSpace ℝ (Fin p)), sub_lt_zero]
    have hball_iff : ‖(x : EuclideanSpace ℝ (Fin p)) - c‖ ^ 2 < r ^ 2 ↔
        (x : EuclideanSpace ℝ (Fin p)) ∈ ball c r := by
      rw [mem_ball, dist_eq_norm, sq_lt_sq, abs_of_nonneg (norm_nonneg _), abs_of_pos hr_pos]
    rw [hball_iff]
    have hx_mem : (x : EuclideanSpace ℝ (Fin p)) ∈ ball c r ↔
        (x : EuclideanSpace ℝ (Fin p)) ∈ T := by
      rw [← hB_eq]; simp
    rw [hx_mem]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨x.2, h⟩⟩
  have hsum_zero : ∑ x : S, b x * ℓ (φ x) = 0 := by
    have := congrArg ℓ hb_sum
    simpa [map_sum, map_smul, smul_eq_mul] using this
  have hterm_le : ∀ x : S, b x * ℓ (φ x) ≤ 0 := fun x ↦ by
    by_cases hpos : 0 < b x
    · exact mul_nonpos_of_nonneg_of_nonpos hpos.le ((hℓ_lt_iff x).mpr hpos).le
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hpos)
        (le_of_not_gt (mt (hℓ_lt_iff x).mp hpos))
  have hx₁_lt : b x₁ * ℓ (φ x₁) < 0 :=
    mul_neg_of_pos_of_neg hx₁_pos ((hℓ_lt_iff x₁).mpr hx₁_pos)
  have hsum_lt : ∑ x : S, b x * ℓ (φ x) < 0 := by
    simpa using Finset.sum_lt_sum (fun x _ ↦ hterm_le x) ⟨x₁, Finset.mem_univ x₁, hx₁_lt⟩
  linarith

/-- The countable family `rationalOpenBalls p` also has VC dimension at most $p + 2$. -/
theorem hasVCDimLe_rationalOpenBalls (p : ℕ) : HasVCDimLe (rationalOpenBalls p) (p + 2) :=
  (hasVCDimLe_openBalls p).mono_left (rationalOpenBalls_subset_openBalls p)

end OpenBallsVC

end ProbabilityTheory
