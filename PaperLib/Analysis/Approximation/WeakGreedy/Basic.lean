module

public import PaperLib.Analysis.Approximation.KolmogorovWidth

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Normed.Module.Annihilator

/-!
# Weak Greedy Algorithms: Determinant Projection Lemma and General Product Bounds

This module establishes the foundational linear-algebraic and functional-analytic inequalities
governing weak greedy subspace-selection algorithms relative to Kolmogorov $n$-widths:

1. **Real binary entropy product bounds** (`Real.rpow_neg_mul_one_sub_rpow_le_two`,
   `Real.div_rpow_mul_div_sub_rpow_le_two`, `Real.div_pow_mul_div_sub_pow_le_two_pow`), bounding
   $x^{-x} (1 - x)^{x - 1} \le 2$ and $((K / m)^{m / K}) ((K / (K - m))^{1 - m / K}) \le 2$ via
   Shannon's binary entropy inequality.
2. **Lower-triangular determinant projection inequality**
   (`Matrix.prod_diag_sq_le_of_lowerTriangular`), bounding the squared diagonal product
   $\prod_{i < K} G_{i,i}^2$ of a lower-triangular $K \times K$ real matrix by complementary
   orthogonal-projection row energies onto any $m$-dimensional subspace $W \le \mathbb{R}^K$ and
   its orthogonal complement $W^\perp$.
3. **Finite prefix spans** (`Metric.prefixSpan`), giving the subspace spanned by the first $n$
   elements of a sequence $f : \mathbb{N} \to E$ together with monotonicity, recurrence, and
   `finrank`/`rank` bounds.
4. **General Hilbert shifted-representative and Banach dual weak-greedy product bounds**
   (`Metric.prod_worstApproxError_prefixSpan_sq_le_hilbert`,
   `Metric.prod_worstApproxError_prefixSpan_sq_le_hilbert_self`,
   `Metric.prod_worstApproxError_prefixSpan_sq_le_banach`,
   `Metric.prod_worstApproxError_prefixSpan_sq_le_banach_self`), controlling blocks of $K$
   consecutive squared worst-case approximation errors in terms of the initial prefix error and
   `Metric.kolmogorovWidth ℝ S m`, accompanied by concrete positive and negative witnesses on
   `EuclideanSpace ℝ (Fin 3)` and `Matrix (Fin 2) (Fin 2) ℝ`.

## Main declarations

* `Real.rpow_neg_mul_one_sub_rpow_le_two`, `Real.div_rpow_mul_div_sub_rpow_le_two`,
  `Real.div_pow_mul_div_sub_pow_le_two_pow`: binary-entropy product bounds.
* `Matrix.prod_diag_sq_le_of_lowerTriangular`: lower-triangular determinant orthogonal-projection
  inequality on `EuclideanSpace ℝ (Fin K)`.
* `Metric.prefixSpan`, `Metric.prefixSpan_def`, `Metric.prefixSpan_zero`,
  `Metric.prefixSpan_succ`, `Metric.prefixSpan_mono`, `Metric.apply_mem_prefixSpan`,
  `Metric.prefixSpan_le_of_forall_mem`, `Metric.instFiniteDimensionalPrefixSpan`,
  `Metric.finrank_prefixSpan_le`, `Metric.rank_prefixSpan_le`: prefix-span submodule calculus and
  dimension bounds.
* `Metric.prod_worstApproxError_prefixSpan_sq_le_hilbert`,
  `Metric.prod_worstApproxError_prefixSpan_sq_le_hilbert_self`: Hilbert-space shifted-representative
  and direct weak-greedy product bounds.
* `Metric.prod_worstApproxError_prefixSpan_sq_le_banach`,
  `Metric.prod_worstApproxError_prefixSpan_sq_le_banach_self`: Banach/seminormed-space dual
  weak-greedy product bounds.
* `Matrix.prod_diag_sq_lowerTriangular_two_witness`,
  `Metric.euclideanThree_mem_prefixSpan_two_witness`,
  `Metric.euclideanThree_not_mem_prefixSpan_two_witness`,
  `Metric.euclideanThree_weakGreedy_hilbert_witness`: concrete `[Nontrivial]` witnesses.
-/

@[expose] public section

open scoped InnerProductSpace

/-! ### Binary Entropy Product Inequalities -/

namespace Real

/-- Exponentiated Shannon binary entropy bound: for every `x ∈ (0, 1)`,
$x^{-x} (1 - x)^{x - 1} \le 2$. -/
theorem rpow_neg_mul_one_sub_rpow_le_two {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x ^ (-x) * (1 - x) ^ (x - 1) ≤ 2 := by
  have hx1' : 0 < 1 - x := sub_pos.mpr hx1
  calc
    x ^ (-x) * (1 - x) ^ (x - 1)
        = exp (log x * (-x)) * exp (log (1 - x) * (x - 1)) := by
            rw [rpow_def_of_pos hx0, rpow_def_of_pos hx1']
    _ = exp (binEntropy x) := by
            rw [← exp_add, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
            congr 1
            ring
    _ ≤ exp (log 2) := exp_le_exp.mpr binEntropy_le_log_two
    _ = 2 := exp_log (by positivity)

/-- Rational binary-entropy product bound: for integers `1 ≤ m < K`,
$(K / m)^{m / K} (K / (K - m))^{1 - m / K} \le 2$. -/
theorem div_rpow_mul_div_sub_rpow_le_two {m K : ℕ} (hm : 1 ≤ m) (hmK : m < K) :
    ((K : ℝ) / m) ^ ((m : ℝ) / K) * ((K : ℝ) / (K - m : ℕ)) ^ (1 - (m : ℝ) / K) ≤ 2 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmK_cast : (m : ℝ) < K := by exact_mod_cast hmK
  have hK_pos : (0 : ℝ) < K := hm_pos.trans hmK_cast
  set x : ℝ := (m : ℝ) / K
  have hx0 : 0 < x := div_pos hm_pos hK_pos
  have hx1 : x < 1 := (div_lt_one hK_pos).mpr hmK_cast
  have hsub_eq : 1 - x = ((K - m : ℕ) : ℝ) / K := by
    rw [Nat.cast_sub hmK.le, sub_div, div_self hK_pos.ne']
  have h1 : ((K : ℝ) / m) ^ x = x ^ (-x) := by
    have hinv : (K : ℝ) / m = x⁻¹ := by simp [x]
    rw [hinv, inv_rpow hx0.le, ← rpow_neg hx0.le]
  have h2 : ((K : ℝ) / (K - m : ℕ)) ^ (1 - x) = (1 - x) ^ (x - 1) := by
    have hinv : (K : ℝ) / (K - m : ℕ) = (1 - x)⁻¹ := by
      rw [hsub_eq, inv_div]
    have h1x : 0 ≤ 1 - x := (sub_pos.mpr hx1).le
    rw [hinv, inv_rpow h1x, ← rpow_neg h1x, neg_sub]
  rw [h1, h2]
  exact rpow_neg_mul_one_sub_rpow_le_two hx0 hx1

/-- Integer-exponent binary-entropy product bound: for integers `1 ≤ m < K`,
$(K / m)^m (K / (K - m))^{K - m} \le 2^K$. -/
theorem div_pow_mul_div_sub_pow_le_two_pow {m K : ℕ} (hm : 1 ≤ m) (hmK : m < K) :
    ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) ≤ (2 : ℝ) ^ K := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmK_cast : (m : ℝ) < K := by exact_mod_cast hmK
  have hK_pos : (0 : ℝ) < K := hm_pos.trans hmK_cast
  have hsub_pos : (0 : ℝ) < (K - m : ℕ) := by
    have hKm : 1 ≤ K - m := by omega
    exact_mod_cast hKm
  have ha : 0 ≤ (K : ℝ) / m := (div_pos hK_pos hm_pos).le
  have hb : 0 ≤ (K : ℝ) / (K - m : ℕ) := (div_pos hK_pos hsub_pos).le
  have hbase := div_rpow_mul_div_sub_rpow_le_two hm hmK
  have hpow := rpow_le_rpow
    (mul_nonneg (rpow_nonneg ha _) (rpow_nonneg hb _)) hbase hK_pos.le
  rw [mul_rpow (rpow_nonneg ha _) (rpow_nonneg hb _),
    ← rpow_mul ha, ← rpow_mul hb,
    div_mul_cancel₀ _ hK_pos.ne',
    sub_mul, one_mul, div_mul_cancel₀ _ hK_pos.ne',
    ← Nat.cast_sub hmK.le, rpow_natCast, rpow_natCast, rpow_natCast] at hpow
  exact hpow

end Real

/-! ### Lower-Triangular Determinant Projection Inequality -/

namespace Matrix

private lemma prod_le_mean_pow {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) :
    (∏ i : Fin n, u i) ≤ ((1 / (n : ℝ)) * ∑ i : Fin n, u i) ^ n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let w : Fin n → ℝ := fun _ ↦ 1 / (n : ℝ)
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin n)) w u
    (fun _ _ ↦ by positivity) (by simp [w, hn_pos.ne']) (fun i _ ↦ hu i)
  have hsum_eq : ∑ i : Fin n, w i * u i = (1 / (n : ℝ)) * ∑ i : Fin n, u i := by
    simp [w, Finset.mul_sum]
  rw [hsum_eq] at hamgm
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hu i) _) hamgm n
  have hprod_eq : (∏ i : Fin n, u i ^ w i) ^ n = ∏ i : Fin n, u i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast (u i ^ w i) n, ← Real.rpow_mul (hu i)]
    simp [w, hn_pos.ne']
  rwa [hprod_eq] at hpow

private lemma norm_starProjection_sq_eq_sum_inner_sq {K d : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin K))) (b : OrthonormalBasis (Fin d) ℝ U)
    (x : EuclideanSpace ℝ (Fin K)) :
    ‖U.starProjection x‖ ^ 2 = ∑ a : Fin d, ⟪(b a : EuclideanSpace ℝ (Fin K)), x⟫_ℝ ^ 2 := by
  have hnorm : ‖U.starProjection x‖ = ‖U.orthogonalProjectionOnto x‖ := Submodule.norm_coe _
  rw [hnorm, ← b.repr.norm_map (U.orthogonalProjectionOnto x), EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [b.repr_apply_apply, U.inner_orthogonalProjectionOnto_eq_of_mem_left]

/-- **Lower-triangular determinant projection inequality**: for integers `1 ≤ m < K`, any
lower-triangular real matrix `G : Matrix (Fin K) (Fin K) ℝ`, and any `m`-dimensional subspace
`W ≤ EuclideanSpace ℝ (Fin K)`, the product of the squared diagonal entries of `G` is bounded by
the product of the `m`-th power of the average squared norm of the orthogonal projections of the
rows of `G` onto `W` and the `(K - m)`-th power of the average squared norm of their orthogonal
residuals. -/
theorem prod_diag_sq_le_of_lowerTriangular {K m : ℕ} (hm : 1 ≤ m) (hmK : m < K)
    (G : Matrix (Fin K) (Fin K) ℝ) (hG : ∀ i j : Fin K, i < j → G i j = 0)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin K))) (hW : Module.finrank ℝ W = m) :
    (∏ i : Fin K, G i i ^ 2) ≤
      ((1 / (m : ℝ)) * ∑ i : Fin K,
        ‖W.starProjection (WithLp.toLp 2 (fun j ↦ G i j))‖ ^ 2) ^ m *
      ((1 / ((K - m : ℕ) : ℝ)) * ∑ i : Fin K,
        ‖WithLp.toLp 2 (fun j ↦ G i j) -
          W.starProjection (WithLp.toLp 2 (fun j ↦ G i j))‖ ^ 2) ^ (K - m) := by
  classical
  have hfinK : Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) = K := finrank_euclideanSpace_fin
  have hW_orth : Module.finrank ℝ Wᗮ = K - m := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    omega
  let eW : OrthonormalBasis (Fin m) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let eW' : OrthonormalBasis (Fin (K - m)) ℝ Wᗮ :=
    (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hW_orth)
  let u : Fin m ⊕ Fin (K - m) → EuclideanSpace ℝ (Fin K) :=
    Sum.elim (fun a ↦ (eW a : EuclideanSpace ℝ (Fin K)))
      (fun b ↦ (eW' b : EuclideanSpace ℝ (Fin K)))
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    rintro (a₁ | b₁) (a₂ | b₂)
    · simpa [u] using orthonormal_iff_ite.mp eW.orthonormal a₁ a₂
    · simp only [u, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal (eW a₁).2 (eW' b₂).2
    · simp only [u, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      exact Submodule.inner_left_of_mem_orthogonal (eW a₂).2 (eW' b₁).2
    · simpa [u] using orthonormal_iff_ite.mp eW'.orthonormal b₁ b₂
  have hcard : Fintype.card (Fin m ⊕ Fin (K - m)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hfinK]
    omega
  let eSum : OrthonormalBasis (Fin m ⊕ Fin (K - m)) ℝ (EuclideanSpace ℝ (Fin K)) :=
    (basisOfLinearIndependentOfCardEqFinrank' u hu.linearIndependent hcard).toOrthonormalBasis
      (by rwa [coe_basisOfLinearIndependentOfCardEqFinrank'])
  have heSum_apply : ∀ s : Fin m ⊕ Fin (K - m), eSum s = u s := fun s ↦ by
    simp [eSum, coe_basisOfLinearIndependentOfCardEqFinrank']
  let σ : Fin m ⊕ Fin (K - m) ≃ Fin K :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmK.le))
  let e : OrthonormalBasis (Fin K) ℝ (EuclideanSpace ℝ (Fin K)) := eSum.reindex σ
  let b₀ : OrthonormalBasis (Fin K) ℝ (EuclideanSpace ℝ (Fin K)) :=
    EuclideanSpace.basisFun (Fin K) ℝ
  let g : Fin K → EuclideanSpace ℝ (Fin K) := fun i ↦ WithLp.toLp 2 (fun j ↦ G i j)
  let cols : Fin K → EuclideanSpace ℝ (Fin K) := fun r ↦ WithLp.toLp 2 (fun i ↦ ⟪e r, g i⟫_ℝ)
  have hb₀_mat : b₀.toBasis.toMatrix g = Gᵀ := by ext j i; simp [b₀, g, Module.Basis.toMatrix_apply]
  have hdet_g : b₀.toBasis.det g = ∏ i : Fin K, G i i := by
    have hGL : G.IsLowerTriangular := fun i j hij ↦ hG i j hij
    rw [Module.Basis.det_apply, hb₀_mat, Matrix.det_transpose,
      Matrix.det_of_isLowerTriangular G hGL]
  have hcols_mat : b₀.toBasis.toMatrix cols = (e.toBasis.toMatrix g)ᵀ := by
    ext i r
    simp [b₀, cols, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      e.repr_apply_apply]
  have hdet_cols : b₀.toBasis.det cols = e.toBasis.det g := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, hcols_mat, Matrix.det_transpose]
  have hdet_sq : (∏ i : Fin K, G i i ^ 2) = ‖b₀.toBasis.det cols‖ ^ 2 := by
    have hnorm_eq : ‖b₀.toBasis.det g‖ ^ 2 = ‖e.toBasis.det g‖ ^ 2 :=
      (b₀.det_gram_eq_norm_det_sq g).symm.trans (e.det_gram_eq_norm_det_sq g)
    rw [hdet_cols, ← hnorm_eq, hdet_g, Real.norm_eq_abs, sq_abs, Finset.prod_pow]
  have hhad : ‖b₀.toBasis.det cols‖ ^ 2 ≤ ∏ r : Fin K, ‖cols r‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) (b₀.norm_det_le_prod_norm cols) 2
    rwa [← Finset.prod_pow] at hpow
  have hsplit : (∏ r : Fin K, ‖cols r‖ ^ 2) =
      (∏ a : Fin m, ‖cols (σ (Sum.inl a))‖ ^ 2) *
      (∏ b : Fin (K - m), ‖cols (σ (Sum.inr b))‖ ^ 2) := by
    rw [← σ.prod_comp (fun r ↦ ‖cols r‖ ^ 2), Fintype.prod_sum_type]
  have hnorm_inl : ∀ a : Fin m, ‖cols (σ (Sum.inl a))‖ ^ 2 =
      ∑ i : Fin K, ⟪(eW a : EuclideanSpace ℝ (Fin K)), g i⟫_ℝ ^ 2 := fun a ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [cols, e, OrthonormalBasis.reindex_apply, heSum_apply, u]
  have hnorm_inr : ∀ b : Fin (K - m), ‖cols (σ (Sum.inr b))‖ ^ 2 =
      ∑ i : Fin K, ⟪(eW' b : EuclideanSpace ℝ (Fin K)), g i⟫_ℝ ^ 2 := fun b ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [cols, e, OrthonormalBasis.reindex_apply, heSum_apply, u]
  have hsum_inl : (∑ a : Fin m, ‖cols (σ (Sum.inl a))‖ ^ 2) =
      ∑ i : Fin K, ‖W.starProjection (g i)‖ ^ 2 := by
    simp_rw [hnorm_inl]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (norm_starProjection_sq_eq_sum_inner_sq W eW (g i)).symm
  have hsum_inr : (∑ b : Fin (K - m), ‖cols (σ (Sum.inr b))‖ ^ 2) =
      ∑ i : Fin K, ‖g i - W.starProjection (g i)‖ ^ 2 := by
    simp_rw [hnorm_inr]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← W.starProjection_orthogonal_val (g i)]
    exact (norm_starProjection_sq_eq_sum_inner_sq Wᗮ eW' (g i)).symm
  have hKm : 1 ≤ K - m := by omega
  have hleft := prod_le_mean_pow hm (fun a ↦ ‖cols (σ (Sum.inl a))‖ ^ 2) (fun _ ↦ sq_nonneg _)
  have hright := prod_le_mean_pow hKm (fun b ↦ ‖cols (σ (Sum.inr b))‖ ^ 2) (fun _ ↦ sq_nonneg _)
  rw [hsum_inl] at hleft; rw [hsum_inr] at hright
  calc
    (∏ i : Fin K, G i i ^ 2) = ‖b₀.toBasis.det cols‖ ^ 2 := hdet_sq
    _ ≤ ∏ r : Fin K, ‖cols r‖ ^ 2 := hhad
    _ = (∏ a : Fin m, ‖cols (σ (Sum.inl a))‖ ^ 2) *
          (∏ b : Fin (K - m), ‖cols (σ (Sum.inr b))‖ ^ 2) := hsplit
    _ ≤ ((1 / (m : ℝ)) * ∑ i : Fin K, ‖W.starProjection (g i)‖ ^ 2) ^ m *
          ((1 / ((K - m : ℕ) : ℝ)) * ∑ i : Fin K, ‖g i - W.starProjection (g i)‖ ^ 2) ^ (K - m) :=
      mul_le_mul hleft hright
        (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
        (pow_nonneg (by positivity) _)

end Matrix

/-! ### Prefix-Span Submodules -/

namespace Metric

section PrefixSpanSemiring

/-- The `𝕜`-submodule spanned by the first `n` terms `f 0, ..., f (n - 1)` of a sequence
`f : ℕ → E`. -/
def prefixSpan (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (f : ℕ → E) (n : ℕ) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (f '' {i : ℕ | i < n})

/-- Definitional formula for `Metric.prefixSpan`. -/
theorem prefixSpan_def (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (f : ℕ → E) (n : ℕ) :
    prefixSpan 𝕜 f n = Submodule.span 𝕜 (f '' {i : ℕ | i < n}) :=
  rfl

@[simp, grind =]
theorem prefixSpan_zero (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (f : ℕ → E) :
    prefixSpan 𝕜 f 0 = ⊥ := by
  simp [prefixSpan_def]

/-- Extending a prefix by one term adjoins `Submodule.span 𝕜 {f n}`. -/
theorem prefixSpan_succ (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (f : ℕ → E) (n : ℕ) :
    prefixSpan 𝕜 f (n + 1) = prefixSpan 𝕜 f n ⊔ Submodule.span 𝕜 {f n} := by
  have hset : {i : ℕ | i < n + 1} = {i : ℕ | i < n} ∪ {n} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    omega
  rw [prefixSpan_def, prefixSpan_def, hset, Set.image_union, Set.image_singleton,
    Submodule.span_union]

/-- `Metric.prefixSpan 𝕜 f` is monotone in the prefix length `n`. -/
theorem prefixSpan_mono (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (f : ℕ → E) :
    Monotone (prefixSpan 𝕜 f) := by
  intro m n hmn
  refine Submodule.span_mono (Set.image_mono ?_)
  intro i hi
  exact lt_of_lt_of_le hi hmn

/-- Every term `f k` with `k < n` belongs to `Metric.prefixSpan 𝕜 f n`. -/
theorem apply_mem_prefixSpan (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    {f : ℕ → E} {k n : ℕ} (hk : k < n) :
    f k ∈ prefixSpan 𝕜 f n :=
  Submodule.subset_span ⟨k, hk, rfl⟩

/-- `Metric.prefixSpan 𝕜 f n` is contained in a submodule `W` whenever `f k ∈ W` for all `k < n`. -/
theorem prefixSpan_le_of_forall_mem {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    {f : ℕ → E} {n : ℕ} {W : Submodule 𝕜 E} (h : ∀ k < n, f k ∈ W) :
    prefixSpan 𝕜 f n ≤ W := by
  rw [prefixSpan_def, Submodule.span_le]
  rintro _ ⟨k, hk, rfl⟩
  exact h k hk

end PrefixSpanSemiring

section PrefixSpanDivisionRing

/-- Over a division ring, every finite prefix span is finite-dimensional. -/
instance instFiniteDimensionalPrefixSpan (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (f : ℕ → E) (n : ℕ) :
    FiniteDimensional 𝕜 (prefixSpan 𝕜 f n) := by
  rw [prefixSpan_def]
  exact FiniteDimensional.span_of_finite 𝕜 ((Set.finite_lt_nat n).image f)

/-- Over a division ring, `Metric.prefixSpan 𝕜 f n` has `finrank` at most `n`. -/
theorem finrank_prefixSpan_le (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (f : ℕ → E) (n : ℕ) :
    Module.finrank 𝕜 (prefixSpan 𝕜 f n) ≤ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [prefixSpan_succ]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (prefixSpan 𝕜 f k)
      (Submodule.span 𝕜 {f k})
    have hspan : Module.finrank 𝕜 (Submodule.span 𝕜 ({f k} : Set E)) ≤ 1 := by
      rcases eq_or_ne (f k) 0 with hfk | hfk
      · rw [hfk, Submodule.span_zero_singleton, finrank_bot]
        exact zero_le_one
      · rw [finrank_span_singleton hfk]
    omega

/-- Over a division ring, `Metric.prefixSpan 𝕜 f n` has `Module.rank` at most `n`. -/
theorem rank_prefixSpan_le (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (f : ℕ → E) (n : ℕ) :
    Module.rank 𝕜 (prefixSpan 𝕜 f n) ≤ n := by
  rw [← Module.finrank_eq_rank]
  exact_mod_cast finrank_prefixSpan_le 𝕜 f n

end PrefixSpanDivisionRing

/-! ### Shared Finite-Dimensional Extension and Kolmogorov Infimization Helpers -/

section WeakGreedyHelpers

private lemma exists_subspace_le_and_finrank_eq {K m : ℕ} (hmK : m ≤ K)
    (W₀ : Submodule ℝ (EuclideanSpace ℝ (Fin K))) (hW₀ : Module.finrank ℝ W₀ ≤ m) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin K)), W₀ ≤ W ∧ Module.finrank ℝ W = m := by
  have hfinK : Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) = K := finrank_euclideanSpace_fin
  let d := Module.finrank ℝ W₀
  have hd_orth : Module.finrank ℝ W₀ᗮ = K - d := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W₀
    omega
  have hmd : m - d ≤ K - d := by omega
  let b : OrthonormalBasis (Fin (K - d)) ℝ W₀ᗮ :=
    (stdOrthonormalBasis ℝ W₀ᗮ).reindex (finCongr hd_orth)
  let emb : Fin (m - d) ↪ Fin (K - d) := Fin.castLEEmb hmd
  let v : Fin (m - d) → EuclideanSpace ℝ (Fin K) := fun r ↦ (b (emb r) : EuclideanSpace ℝ (Fin K))
  have hv_lin : LinearIndependent ℝ v := by
    have hb_lin : LinearIndependent ℝ (fun s ↦ (b s : EuclideanSpace ℝ (Fin K))) :=
      b.toBasis.linearIndependent.map' W₀ᗮ.subtype W₀ᗮ.ker_subtype
    exact hb_lin.comp emb emb.injective
  let W₁ : Submodule ℝ (EuclideanSpace ℝ (Fin K)) := Submodule.span ℝ (Set.range v)
  have hW₁_le : W₁ ≤ W₀ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact (b (emb r)).2
  have hW₁_finrank : Module.finrank ℝ W₁ = m - d := by
    rw [finrank_span_eq_card hv_lin, Fintype.card_fin]
  have hinf : Module.finrank ℝ (W₀ ⊓ W₁ : Submodule ℝ (EuclideanSpace ℝ (Fin K))) = 0 := by
    have hbot : W₀ ⊓ W₁ = ⊥ :=
      eq_bot_iff.mpr ((inf_le_inf_left W₀ hW₁_le).trans (Submodule.inf_orthogonal_eq_bot W₀).le)
    simp [hbot]
  refine ⟨W₀ ⊔ W₁, le_sup_left, ?_⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W₀ W₁
  omega

private lemma finrank_map_le_of_rank_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X_m : Submodule ℝ E} {m K : ℕ} (hXm : Module.rank ℝ X_m ≤ m)
    (T : E →ₗ[ℝ] EuclideanSpace ℝ (Fin K)) :
    Module.finrank ℝ (X_m.map T) ≤ m := by
  have hlift := (lift_rank_map_le T X_m).trans (Cardinal.lift_le.mpr hXm)
  rw [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff, ← Module.finrank_eq_rank] at hlift
  exact_mod_cast hlift

private lemma norm_sub_starProjection_le_mul_infDist {E : Type*} [SeminormedAddCommGroup E]
    [Module ℝ E] {K : ℕ} (T : E →ₗ[ℝ] EuclideanSpace ℝ (Fin K)) {L : ℝ} (hL : 0 ≤ L)
    (hT : ∀ z : E, ‖T z‖ ≤ L * ‖z‖) (X_m : Submodule ℝ E)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin K))} (hW : X_m.map T ≤ W) (x : E) :
    ‖T x - W.starProjection (T x)‖ ≤ L * Metric.infDist x (X_m : Set E) := by
  rw [← infDist_eq_norm_sub_starProjection W (T x)]
  rcases hL.eq_or_lt with rfl | hLpos
  · have hTx : T x = 0 := norm_le_zero_iff.mp (by simpa using hT x)
    simp [hTx, Metric.infDist_zero_of_mem W.zero_mem]
  · have : Nonempty (X_m : Set E) := ⟨0, X_m.zero_mem⟩
    conv_rhs => rw [Metric.infDist_eq_iInf]
    rw [← div_le_iff₀' hLpos]
    refine le_ciInf fun v ↦ ?_
    rw [div_le_iff₀' hLpos]
    calc
      Metric.infDist (T x) (W : Set (EuclideanSpace ℝ (Fin K)))
          ≤ dist (T x) (T v) := Metric.infDist_le_dist_of_mem (hW ⟨v.1, v.2, rfl⟩)
      _ = ‖T (x - v)‖ := by rw [dist_eq_norm, ← map_sub]
      _ ≤ L * dist x (v : E) := by rw [dist_eq_norm]; exact hT (x - v)

private lemma prod_sq_le_of_lowerTriangular_row_bounds {K m : ℕ} (hm : 1 ≤ m) (hmK : m < K)
    {γ_diag B_proj B_err : ℝ} (hγ_pos : 0 < γ_diag) (hBp : 0 ≤ B_proj) (σ_err : Fin K → ℝ)
    (G : Matrix (Fin K) (Fin K) ℝ) (hG_lower : ∀ i j : Fin K, i < j → G i j = 0)
    (hG_diag : ∀ i : Fin K, (γ_diag * σ_err i) ^ 2 ≤ G i i ^ 2)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin K))) (hW : Module.finrank ℝ W = m)
    (hproj : ∀ i : Fin K, ‖W.starProjection (WithLp.toLp 2 (fun j ↦ G i j))‖ ^ 2 ≤ B_proj)
    (herr : ∀ i : Fin K,
      ‖WithLp.toLp 2 (fun j ↦ G i j) -
        W.starProjection (WithLp.toLp 2 (fun j ↦ G i j))‖ ^ 2 ≤ B_err) :
    (∏ i : Fin K, σ_err i ^ 2) ≤
      γ_diag⁻¹ ^ (2 * K) * ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
        B_proj ^ m * B_err ^ (K - m) := by
  have hdiag_prod : γ_diag ^ (2 * K) * (∏ i : Fin K, σ_err i ^ 2) ≤ ∏ i : Fin K, G i i ^ 2 := by
    have hprod : (∏ i : Fin K, (γ_diag * σ_err i) ^ 2) ≤ ∏ i : Fin K, G i i ^ 2 := by
      gcongr (∏ _i : Fin K, ?_) with i; exact hG_diag i
    have hlhs : (∏ i : Fin K, (γ_diag * σ_err i) ^ 2) =
        γ_diag ^ (2 * K) * ∏ i : Fin K, σ_err i ^ 2 := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    rwa [← hlhs]
  have hsum_proj : (1 / (m : ℝ)) * ∑ i : Fin K,
      ‖W.starProjection (WithLp.toLp 2 (fun j ↦ G i j))‖ ^ 2 ≤ ((K : ℝ) / m) * B_proj := by
    have hsum : ∑ i : Fin K, ‖W.starProjection (WithLp.toLp 2 (fun j ↦ G i j))‖ ^ 2 ≤
        (K : ℝ) * B_proj :=
      (Finset.sum_le_sum fun i _ ↦ hproj i).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  have hsum_err : (1 / ((K - m : ℕ) : ℝ)) * ∑ i : Fin K,
      ‖WithLp.toLp 2 (fun j ↦ G i j) -
        W.starProjection (WithLp.toLp 2 (fun j ↦ G i j))‖ ^ 2 ≤
      ((K : ℝ) / (K - m : ℕ)) * B_err := by
    have hsum : ∑ i : Fin K, ‖WithLp.toLp 2 (fun j ↦ G i j) -
        W.starProjection (WithLp.toLp 2 (fun j ↦ G i j))‖ ^ 2 ≤ (K : ℝ) * B_err :=
      (Finset.sum_le_sum fun i _ ↦ herr i).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  have hdet := (hdiag_prod.trans
    (Matrix.prod_diag_sq_le_of_lowerTriangular hm hmK G hG_lower W hW)).trans
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hsum_proj m)
      (pow_le_pow_left₀ (by positivity) hsum_err (K - m))
      (pow_nonneg (by positivity) _) (pow_nonneg (by positivity) _))
  have hmul := mul_le_mul_of_nonneg_left hdet (pow_nonneg (inv_nonneg.mpr hγ_pos.le) (2 * K))
  have hcancel : γ_diag⁻¹ ^ (2 * K) * (γ_diag ^ (2 * K) * ∏ i : Fin K, σ_err i ^ 2) =
      ∏ i : Fin K, σ_err i ^ 2 := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hγ_pos.ne', one_pow, one_mul]
  rw [hcancel] at hmul
  exact hmul.trans_eq (by rw [mul_pow, mul_pow]; ring)

private lemma le_mul_kolmogorovWidth_pow_of_forall_subspace {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] {S : Set E} (hS_bdd : Bornology.IsBounded S)
    {m p : ℕ} (hp : 1 ≤ p) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ X_m : Submodule ℝ E, Module.rank ℝ X_m ≤ m → A ≤ C * worstApproxError S X_m ^ p) :
    A ≤ C * kolmogorovWidth ℝ S m ^ p := by
  rcases hC.eq_or_lt with rfl | hC_pos
  · have h0 := h ⊥ (by simp)
    simpa using h0
  · have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
    have hdiv_nonneg : 0 ≤ A / C := div_nonneg hA hC_pos.le
    have hroot : (A / C) ^ (1 / (p : ℝ)) ≤ kolmogorovWidth ℝ S m := by
      refine (le_kolmogorovWidth_iff hS_bdd).mpr fun X_m hXm ↦ ?_
      have herr_nonneg : 0 ≤ worstApproxError S X_m := worstApproxError_nonneg S X_m
      have hdiv : A / C ≤ worstApproxError S X_m ^ p :=
        (div_le_iff₀' hC_pos).mpr (h X_m hXm)
      have hrpow := Real.rpow_le_rpow hdiv_nonneg hdiv (by positivity : 0 ≤ 1 / (p : ℝ))
      rwa [← Real.rpow_natCast (worstApproxError S X_m) p,
        ← Real.rpow_mul herr_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrpow
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hdiv_nonneg _) hroot p
    rw [← Real.rpow_natCast ((A / C) ^ (1 / (p : ℝ))) p,
      ← Real.rpow_mul hdiv_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
    exact (div_le_iff₀' hC_pos).mp hpow

end WeakGreedyHelpers

/-! ### General Hilbert Shifted-Representative Weak-Greedy Product Bound -/

section HilbertWeakGreedy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **General Hilbert-space shifted-representative weak-greedy product bound**: given a bounded
subset `S : Set E` of a real inner product space, sequences `f y : ℕ → E` such that
`y (M + i) - f (M + i) ∈ prefixSpan ℝ f (M + i)` for `0 ≤ i < K`, diagonal weak-greedy lower
bounds with constant `γ_diag > 0`, distance bounds to `prefixSpan ℝ f M` with constant `c_proj ≥ 0`,
and distance bounds to rank-`≤ m` subspaces with constant `c_err ≥ 0` (`1 ≤ m < K`), the product of
the `K` consecutive squared worst-case errors `worstApproxError S (prefixSpan ℝ f (M + i)) ^ 2` is
bounded in terms of `worstApproxError S (prefixSpan ℝ f M) ^ (2 * m)` and
`kolmogorovWidth ℝ S m ^ (2 * (K - m))`. -/
theorem prod_worstApproxError_prefixSpan_sq_le_hilbert {S : Set E}
    (hS_bdd : Bornology.IsBounded S) (f y : ℕ → E) {γ_diag c_proj c_err : ℝ}
    (hγ_pos : 0 < γ_diag) (hcp : 0 ≤ c_proj) (hce : 0 ≤ c_err) {M K m : ℕ}
    (hm : 1 ≤ m) (hmK : m < K)
    (hy_sub : ∀ i : Fin K, y (M + i) - f (M + i) ∈ prefixSpan ℝ f (M + i))
    (hdiag : ∀ i : Fin K,
      γ_diag * worstApproxError S (prefixSpan ℝ f (M + i)) ≤
        Metric.infDist (f (M + i)) (prefixSpan ℝ f (M + i) : Set E))
    (hrow : ∀ i : Fin K,
      Metric.infDist (y (M + i)) (prefixSpan ℝ f M : Set E) ≤
        c_proj * worstApproxError S (prefixSpan ℝ f M))
    (hdist : ∀ X_m : Submodule ℝ E, Module.rank ℝ X_m ≤ m →
      ∀ i : Fin K, Metric.infDist (y (M + i)) (X_m : Set E) ≤ c_err * worstApproxError S X_m) :
    (∏ i : Fin K, worstApproxError S (prefixSpan ℝ f (M + i)) ^ 2) ≤
      (γ_diag⁻¹ ^ (2 * K) * c_proj ^ (2 * m) * c_err ^ (2 * (K - m))) *
        ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
        worstApproxError S (prefixSpan ℝ f M) ^ (2 * m) *
        kolmogorovWidth ℝ S m ^ (2 * (K - m)) := by
  classical
  have hKm_pos : 1 ≤ 2 * (K - m) := by omega
  have hσM_nonneg : 0 ≤ worstApproxError S (prefixSpan ℝ f M) := worstApproxError_nonneg _ _
  by_cases hzero : ∃ i : Fin K, worstApproxError S (prefixSpan ℝ f (M + i)) = 0
  · rcases hzero with ⟨i₀, hi₀⟩
    have hlhs : (∏ i : Fin K, worstApproxError S (prefixSpan ℝ f (M + i)) ^ 2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hlhs]
    have hd_nonneg : 0 ≤ kolmogorovWidth ℝ S m := kolmogorovWidth_nonneg ℝ S m
    positivity
  · push Not at hzero
    let U : ℕ → Submodule ℝ E := fun k ↦ prefixSpan ℝ f (M + k)
    let r : Fin K → E := fun i ↦ f (M + i) - (U i).starProjection (f (M + i))
    have hr_pos : ∀ i : Fin K, 0 < ‖r i‖ := fun i ↦ by
      have herr_pos : 0 < worstApproxError S (U i) :=
        lt_of_le_of_ne (worstApproxError_nonneg S (U i)) (Ne.symm (hzero i))
      have hmul_pos : 0 < γ_diag * worstApproxError S (U i) := mul_pos hγ_pos herr_pos
      exact hmul_pos.trans_le
        ((hdiag i).trans_eq (infDist_eq_norm_sub_starProjection (U i) (f (M + i))))
    let φ : Fin K → E := fun i ↦ ‖r i‖⁻¹ • r i
    have hφ_mem_orth : ∀ i : Fin K, φ i ∈ (U i)ᗮ := fun i ↦
      Submodule.smul_mem _ _ (Submodule.sub_starProjection_mem_orthogonal (f (M + i)))
    have hφ_mem_next : ∀ i : Fin K, φ i ∈ U (i + 1) := fun i ↦ by
      have hf_mem : f (M + i) ∈ U (i + 1) :=
        apply_mem_prefixSpan ℝ (by omega : M + (i : ℕ) < M + ((i : ℕ) + 1))
      have hp_mem : (U i).starProjection (f (M + i)) ∈ U (i + 1) :=
        prefixSpan_mono ℝ f (by omega : M + (i : ℕ) ≤ M + ((i : ℕ) + 1))
          (Submodule.starProjection_apply_mem (U i) (f (M + i)))
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hf_mem hp_mem)
    have hφ_on : Orthonormal ℝ φ := by
      rw [orthonormal_iff_ite]
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hi_mem : φ i ∈ U j :=
          prefixSpan_mono ℝ f (by omega : M + ((i : ℕ) + 1) ≤ M + (j : ℕ)) (hφ_mem_next i)
        simp [hij.ne, Submodule.inner_right_of_mem_orthogonal hi_mem (hφ_mem_orth j)]
      · simp only [↓reduceIte, real_inner_self_eq_norm_sq]
        have hnorm : ‖φ i‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hr_pos i).ne']
        rw [hnorm, one_pow]
      · have hj_mem : φ j ∈ U i :=
          prefixSpan_mono ℝ f (by omega : M + ((j : ℕ) + 1) ≤ M + (i : ℕ)) (hφ_mem_next j)
        simp [hji.ne', Submodule.inner_left_of_mem_orthogonal hj_mem (hφ_mem_orth i)]
    let G : Matrix (Fin K) (Fin K) ℝ := fun i j ↦ ⟪φ j, y (M + i)⟫_ℝ
    have hG_lower : ∀ i j : Fin K, i < j → G i j = 0 := fun i j hij ↦ by
      have hy_mem : y (M + i) ∈ U (i + 1) := by
        have hsub : y (M + i) - f (M + i) ∈ U (i + 1) :=
          prefixSpan_mono ℝ f (by omega : M + (i : ℕ) ≤ M + ((i : ℕ) + 1)) (hy_sub i)
        have hf_mem : f (M + i) ∈ U (i + 1) :=
          apply_mem_prefixSpan ℝ (by omega : M + (i : ℕ) < M + ((i : ℕ) + 1))
        simpa using Submodule.add_mem _ hsub hf_mem
      have hy_Uj : y (M + i) ∈ U j :=
        prefixSpan_mono ℝ f (by omega : M + ((i : ℕ) + 1) ≤ M + (j : ℕ)) hy_mem
      exact Submodule.inner_left_of_mem_orthogonal hy_Uj (hφ_mem_orth j)
    have hG_diag : ∀ i : Fin K, (γ_diag * worstApproxError S (U i)) ^ 2 ≤ G i i ^ 2 := fun i ↦ by
      have hdecomp : y (M + i) =
          ((y (M + i) - f (M + i)) + (U i).starProjection (f (M + i))) + r i := by simp [r]
      have hu_mem : (y (M + i) - f (M + i)) + (U i).starProjection (f (M + i)) ∈ U i :=
        Submodule.add_mem _ (hy_sub i) (Submodule.starProjection_apply_mem (U i) (f (M + i)))
      have hGii : G i i = ‖r i‖ := by
        change ⟪φ i, y (M + i)⟫_ℝ = ‖r i‖
        rw [hdecomp, inner_add_right,
          Submodule.inner_left_of_mem_orthogonal hu_mem (hφ_mem_orth i), zero_add]
        simp only [φ, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (hr_pos i).ne', one_mul]
      have hle : γ_diag * worstApproxError S (U i) ≤ G i i := by
        rw [hGii, ← infDist_eq_norm_sub_starProjection (U i) (f (M + i))]; exact hdiag i
      exact pow_le_pow_left₀ (mul_nonneg hγ_pos.le (worstApproxError_nonneg _ _)) hle 2
    let T : E →ₗ[ℝ] EuclideanSpace ℝ (Fin K) :=
      (WithLp.linearEquiv 2 ℝ (Fin K → ℝ)).symm.toLinearMap.comp
        (LinearMap.pi fun j ↦ (innerSL ℝ (φ j)).toLinearMap)
    have hT_norm_sq : ∀ z : E, ‖T z‖ ^ 2 ≤ ‖z‖ ^ 2 := fun z ↦ by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [T, Real.norm_eq_abs, sq_abs] using hφ_on.sum_inner_products_le (s := Finset.univ) z
    have hT_norm : ∀ z : E, ‖T z‖ ≤ 1 * ‖z‖ := fun z ↦ by
      rw [one_mul]; nlinarith [hT_norm_sq z, norm_nonneg (T z), norm_nonneg z]
    let g : Fin K → EuclideanSpace ℝ (Fin K) := fun i ↦ WithLp.toLp 2 (fun j ↦ G i j)
    have hg_norm_sq : ∀ i : Fin K,
        ‖g i‖ ^ 2 ≤ (c_proj * worstApproxError S (prefixSpan ℝ f M)) ^ 2 := fun i ↦ by
      let p₀ := (prefixSpan ℝ f M).starProjection (y (M + i))
      have hTp₀ : T (y (M + i) - p₀) = g i := by
        ext j; change ⟪φ j, y (M + i) - p₀⟫_ℝ = ⟪φ j, y (M + i)⟫_ℝ
        have hp₀_Uj : p₀ ∈ U j := prefixSpan_mono ℝ f (by omega : M ≤ M + (j : ℕ))
          (Submodule.starProjection_apply_mem (prefixSpan ℝ f M) (y (M + i)))
        rw [inner_sub_right, Submodule.inner_left_of_mem_orthogonal hp₀_Uj (hφ_mem_orth j),
          sub_zero]
      rw [← hTp₀]
      exact (hT_norm_sq _).trans ((by
        rw [← infDist_eq_norm_sub_starProjection (prefixSpan ℝ f M) (y (M + i))]
        exact pow_le_pow_left₀ Metric.infDist_nonneg (hrow i) 2))
    set C_front : ℝ :=
      (γ_diag⁻¹ ^ (2 * K) * c_proj ^ (2 * m) * c_err ^ (2 * (K - m))) *
        ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
        worstApproxError S (prefixSpan ℝ f M) ^ (2 * m)
    have hC_nonneg : 0 ≤ C_front := by positivity
    have hprod_nonneg : 0 ≤ ∏ i : Fin K, worstApproxError S (U i) ^ 2 :=
      Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
    refine le_mul_kolmogorovWidth_pow_of_forall_subspace hS_bdd hKm_pos hprod_nonneg hC_nonneg
      fun X_m hXm ↦ ?_
    obtain ⟨W, hW_sub, hW_dim⟩ := exists_subspace_le_and_finrank_eq hmK.le (X_m.map T)
      (finrank_map_le_of_rank_le hXm T)
    have hproj_le : ∀ i : Fin K,
        ‖W.starProjection (g i)‖ ^ 2 ≤
          (c_proj * worstApproxError S (prefixSpan ℝ f M)) ^ 2 := fun i ↦
      (pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le (g i)) 2).trans
        (hg_norm_sq i)
    have herr_le : ∀ i : Fin K,
        ‖g i - W.starProjection (g i)‖ ^ 2 ≤
          (c_err * worstApproxError S X_m) ^ 2 := fun i ↦ by
      have h1 : ‖g i - W.starProjection (g i)‖ ≤ 1 * Metric.infDist (y (M + i)) (X_m : Set E) :=
        norm_sub_starProjection_le_mul_infDist T zero_le_one hT_norm X_m hW_sub (y (M + i))
      rw [one_mul] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans (hdist X_m hXm i)) 2
    have hbound := prod_sq_le_of_lowerTriangular_row_bounds hm hmK hγ_pos (sq_nonneg _)
      (fun i ↦ worstApproxError S (U i)) G hG_lower hG_diag W hW_dim hproj_le herr_le
    refine hbound.trans_eq ?_
    simp only [C_front, mul_pow, ← pow_mul]; ring

/-- **Direct Hilbert-space weak-greedy product bound**: when `f (M + i) ∈ S` and `f (M + i)`
achieves at least a `γ_diag`-fraction of `worstApproxError S (prefixSpan ℝ f (M + i))` for every
`0 ≤ i < K` (`1 ≤ m < K`), the product of the `K` consecutive squared worst-case errors is bounded
by `γ_diag⁻¹ ^ (2 * K) * (K / m) ^ m * (K / (K - m)) ^ (K - m) *
worstApproxError S (prefixSpan ℝ f M) ^ (2 * m) * kolmogorovWidth ℝ S m ^ (2 * (K - m))`. -/
theorem prod_worstApproxError_prefixSpan_sq_le_hilbert_self {S : Set E}
    (hS_bdd : Bornology.IsBounded S) (f : ℕ → E) {γ_diag : ℝ} (hγ_pos : 0 < γ_diag)
    {M K m : ℕ} (hm : 1 ≤ m) (hmK : m < K)
    (hf : ∀ i : Fin K, f (M + i) ∈ S)
    (hdiag : ∀ i : Fin K,
      γ_diag * worstApproxError S (prefixSpan ℝ f (M + i)) ≤
        Metric.infDist (f (M + i)) (prefixSpan ℝ f (M + i) : Set E)) :
    (∏ i : Fin K, worstApproxError S (prefixSpan ℝ f (M + i)) ^ 2) ≤
      γ_diag⁻¹ ^ (2 * K) * ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
        worstApproxError S (prefixSpan ℝ f M) ^ (2 * m) *
        kolmogorovWidth ℝ S m ^ (2 * (K - m)) := by
  have h := prod_worstApproxError_prefixSpan_sq_le_hilbert hS_bdd f f hγ_pos
    zero_le_one zero_le_one hm hmK
    (fun i ↦ by simp)
    hdiag
    (fun i ↦ by
      rw [one_mul]
      exact infDist_le_worstApproxError (bddAbove_image_infDist_of_isBounded hS_bdd _) (hf i))
    (fun X_m _ i ↦ by
      rw [one_mul]
      exact infDist_le_worstApproxError (bddAbove_image_infDist_of_isBounded hS_bdd X_m) (hf i))
  simpa using h

end HilbertWeakGreedy

/-! ### General Banach Dual Weak-Greedy Product Bound -/

section BanachWeakGreedy

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **General Banach/seminormed-space dual weak-greedy product bound**: in any real seminormed
space (complete or not), given a bounded subset `S : Set E`, a sequence `f : ℕ → E`, diagonal
weak-greedy lower bounds with `γ_diag > 0`, distance bounds to `prefixSpan ℝ f M` with
`c_proj ≥ 0`, and distance bounds to rank-`≤ m` subspaces with `c_err ≥ 0` (`1 ≤ m < K`), the
product of the `K` consecutive squared worst-case errors is bounded with the Hahn–Banach dual factor
`K ^ K`. -/
theorem prod_worstApproxError_prefixSpan_sq_le_banach {S : Set E}
    (hS_bdd : Bornology.IsBounded S) (f : ℕ → E) {γ_diag c_proj c_err : ℝ}
    (hγ_pos : 0 < γ_diag) (hcp : 0 ≤ c_proj) (hce : 0 ≤ c_err) {M K m : ℕ}
    (hm : 1 ≤ m) (hmK : m < K)
    (hdiag : ∀ i : Fin K,
      γ_diag * worstApproxError S (prefixSpan ℝ f (M + i)) ≤
        Metric.infDist (f (M + i)) (prefixSpan ℝ f (M + i) : Set E))
    (hrow : ∀ i : Fin K,
      Metric.infDist (f (M + i)) (prefixSpan ℝ f M : Set E) ≤
        c_proj * worstApproxError S (prefixSpan ℝ f M))
    (hdist : ∀ X_m : Submodule ℝ E, Module.rank ℝ X_m ≤ m →
      ∀ i : Fin K, Metric.infDist (f (M + i)) (X_m : Set E) ≤ c_err * worstApproxError S X_m) :
    (∏ i : Fin K, worstApproxError S (prefixSpan ℝ f (M + i)) ^ 2) ≤
      (γ_diag⁻¹ ^ (2 * K) * (K : ℝ) ^ K * c_proj ^ (2 * m) * c_err ^ (2 * (K - m))) *
        ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
        worstApproxError S (prefixSpan ℝ f M) ^ (2 * m) *
        kolmogorovWidth ℝ S m ^ (2 * (K - m)) := by
  classical
  have hKm_pos : 1 ≤ 2 * (K - m) := by omega
  have hσM_nonneg : 0 ≤ worstApproxError S (prefixSpan ℝ f M) := worstApproxError_nonneg _ _
  let U : ℕ → Submodule ℝ E := fun k ↦ prefixSpan ℝ f (M + k)
  choose ℓ hℓ_ker hℓ_norm hℓ_diag using fun j : Fin K ↦
    Submodule.exists_dual_eq_infDist (U j) (f (M + j))
  let G : Matrix (Fin K) (Fin K) ℝ := fun i j ↦ ℓ j (f (M + i))
  have hG_lower : ∀ i j : Fin K, i < j → G i j = 0 := fun i j hij ↦
    hℓ_ker j (f (M + i)) (apply_mem_prefixSpan ℝ (by omega : M + (i : ℕ) < M + (j : ℕ)))
  have hG_diag : ∀ i : Fin K, (γ_diag * worstApproxError S (U i)) ^ 2 ≤ G i i ^ 2 := fun i ↦ by
    have hle : γ_diag * worstApproxError S (U i) ≤ G i i := by
      change γ_diag * worstApproxError S (U i) ≤ ℓ i (f (M + i))
      rw [hℓ_diag i]; exact hdiag i
    exact pow_le_pow_left₀ (mul_nonneg hγ_pos.le (worstApproxError_nonneg _ _)) hle 2
  have hG_entry_le : ∀ i j : Fin K,
      |G i j| ≤ c_proj * worstApproxError S (prefixSpan ℝ f M) := fun i j ↦ by
    refine (?_ : |G i j| ≤ Metric.infDist (f (M + i)) (prefixSpan ℝ f M : Set E)).trans (hrow i)
    have : Nonempty (prefixSpan ℝ f M : Set E) := ⟨0, (prefixSpan ℝ f M).zero_mem⟩
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun u ↦ ?_
    have hu_Uj : (u : E) ∈ U j := prefixSpan_mono ℝ f (by omega : M ≤ M + (j : ℕ)) u.2
    have hsub : G i j = ℓ j (f (M + i) - u) := by
      change ℓ j (f (M + i)) = ℓ j (f (M + i) - u); rw [map_sub, hℓ_ker j u hu_Uj, sub_zero]
    rw [hsub, ← Real.norm_eq_abs, dist_eq_norm]
    exact ((ℓ j).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (hℓ_norm j) (norm_nonneg _)).trans_eq (one_mul _))
  let T : E →ₗ[ℝ] EuclideanSpace ℝ (Fin K) :=
    (WithLp.linearEquiv 2 ℝ (Fin K → ℝ)).symm.toLinearMap.comp
      (LinearMap.pi fun j ↦ (ℓ j).toLinearMap)
  have hT_norm_sq : ∀ z : E, ‖T z‖ ^ 2 ≤ (K : ℝ) * ‖z‖ ^ 2 := fun z ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by simp : ∑ _j : Fin K, ‖z‖ ^ 2 = _)
    have h1 : |ℓ j z| ≤ ‖z‖ := by
      rw [← Real.norm_eq_abs]
      exact ((ℓ j).le_opNorm z).trans
        ((mul_le_mul_of_nonneg_right (hℓ_norm j) (norm_nonneg z)).trans_eq (one_mul _))
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hT_norm : ∀ z : E, ‖T z‖ ≤ Real.sqrt K * ‖z‖ := fun z ↦ by
    have hsq : ‖T z‖ ^ 2 ≤ (Real.sqrt K * ‖z‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]; exact hT_norm_sq z
    nlinarith [hsq, norm_nonneg (T z), (by positivity : 0 ≤ Real.sqrt K * ‖z‖)]
  let g : Fin K → EuclideanSpace ℝ (Fin K) := fun i ↦ WithLp.toLp 2 (fun j ↦ G i j)
  have hg_norm_sq : ∀ i : Fin K,
      ‖g i‖ ^ 2 ≤ (K : ℝ) * (c_proj * worstApproxError S (prefixSpan ℝ f M)) ^ 2 := fun i ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (by simp : ∑ _j : Fin K, (c_proj * worstApproxError S (prefixSpan ℝ f M)) ^ 2 = _)
    rw [← sq_abs (G i j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hG_entry_le i j) 2
  set C_front : ℝ :=
    (γ_diag⁻¹ ^ (2 * K) * (K : ℝ) ^ K * c_proj ^ (2 * m) * c_err ^ (2 * (K - m))) *
      ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
      worstApproxError S (prefixSpan ℝ f M) ^ (2 * m)
  have hC_nonneg : 0 ≤ C_front := by positivity
  have hprod_nonneg : 0 ≤ ∏ i : Fin K, worstApproxError S (U i) ^ 2 :=
    Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  refine le_mul_kolmogorovWidth_pow_of_forall_subspace hS_bdd hKm_pos hprod_nonneg hC_nonneg
    fun X_m hXm ↦ ?_
  obtain ⟨W, hW_sub, hW_dim⟩ := exists_subspace_le_and_finrank_eq hmK.le (X_m.map T)
    (finrank_map_le_of_rank_le hXm T)
  have hproj_le : ∀ i : Fin K,
      ‖W.starProjection (g i)‖ ^ 2 ≤
        (K : ℝ) * (c_proj * worstApproxError S (prefixSpan ℝ f M)) ^ 2 := fun i ↦
    (pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le (g i)) 2).trans
      (hg_norm_sq i)
  have herr_le : ∀ i : Fin K,
      ‖g i - W.starProjection (g i)‖ ^ 2 ≤
        (K : ℝ) * (c_err * worstApproxError S X_m) ^ 2 := fun i ↦ by
    have h1 : ‖g i - W.starProjection (g i)‖ ≤
        Real.sqrt K * Metric.infDist (f (M + i)) (X_m : Set E) :=
      norm_sub_starProjection_le_mul_infDist T (Real.sqrt_nonneg _) hT_norm X_m hW_sub (f (M + i))
    have h2 : ‖g i - W.starProjection (g i)‖ ≤
        Real.sqrt K * (c_err * worstApproxError S X_m) :=
      h1.trans (mul_le_mul_of_nonneg_left (hdist X_m hXm i) (Real.sqrt_nonneg _))
    have hpow := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)] at hpow
  have hbound := prod_sq_le_of_lowerTriangular_row_bounds hm hmK hγ_pos (by positivity)
    (fun i ↦ worstApproxError S (U i)) G hG_lower hG_diag W hW_dim hproj_le herr_le
  refine hbound.trans_eq ?_
  have hK_pow : (K : ℝ) ^ m * (K : ℝ) ^ (K - m) = (K : ℝ) ^ K := by
    rw [← pow_add, Nat.add_sub_of_le hmK.le]
  simp only [C_front, mul_pow, ← pow_mul]
  rw [← hK_pow]; ring

/-- **Direct Banach/seminormed-space weak-greedy product bound**: when `f (M + i) ∈ S` and
`f (M + i)` achieves at least a `γ_diag`-fraction of `worstApproxError S (prefixSpan ℝ f (M + i))`
for every `0 ≤ i < K` (`1 ≤ m < K`), the product of the `K` consecutive squared worst-case errors is
bounded with the dual factor `K ^ K` and `c_proj = c_err = 1`. -/
theorem prod_worstApproxError_prefixSpan_sq_le_banach_self {S : Set E}
    (hS_bdd : Bornology.IsBounded S) (f : ℕ → E) {γ_diag : ℝ} (hγ_pos : 0 < γ_diag)
    {M K m : ℕ} (hm : 1 ≤ m) (hmK : m < K)
    (hf : ∀ i : Fin K, f (M + i) ∈ S)
    (hdiag : ∀ i : Fin K,
      γ_diag * worstApproxError S (prefixSpan ℝ f (M + i)) ≤
        Metric.infDist (f (M + i)) (prefixSpan ℝ f (M + i) : Set E)) :
    (∏ i : Fin K, worstApproxError S (prefixSpan ℝ f (M + i)) ^ 2) ≤
      (γ_diag⁻¹ ^ (2 * K) * (K : ℝ) ^ K) *
        ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
        worstApproxError S (prefixSpan ℝ f M) ^ (2 * m) *
        kolmogorovWidth ℝ S m ^ (2 * (K - m)) := by
  have h := prod_worstApproxError_prefixSpan_sq_le_banach hS_bdd f hγ_pos
    zero_le_one zero_le_one hm hmK hdiag
    (fun i ↦ by
      rw [one_mul]
      exact infDist_le_worstApproxError (bddAbove_image_infDist_of_isBounded hS_bdd _) (hf i))
    (fun X_m _ i ↦ by
      rw [one_mul]
      exact infDist_le_worstApproxError (bddAbove_image_infDist_of_isBounded hS_bdd X_m) (hf i))
  simpa using h

end BanachWeakGreedy

end Metric

/-! ### Concrete `[Nontrivial]` Witnesses -/

namespace Matrix

/-- Active nontrivial witness for `Matrix.prod_diag_sq_le_of_lowerTriangular` on `2 × 2` real
matrices (`m = 1`, `K = 2`) with strictly positive diagonal product `1`. -/
theorem prod_diag_sq_lowerTriangular_two_witness :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ i j : Fin 2, i < j → G i j = 0) ∧
      Module.finrank ℝ W = 1 ∧
      0 < (∏ i : Fin 2, G i i ^ 2) ∧
      (∏ i : Fin 2, G i i ^ 2) ≤
        ((1 / (1 : ℝ)) * ∑ i : Fin 2,
          ‖W.starProjection (WithLp.toLp 2 (fun j ↦ G i j))‖ ^ 2) ^ 1 *
        ((1 / ((2 - 1 : ℕ) : ℝ)) * ∑ i : Fin 2,
          ‖WithLp.toLp 2 (fun j ↦ G i j) -
            W.starProjection (WithLp.toLp 2 (fun j ↦ G i j))‖ ^ 2) ^ (2 - 1) := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  have hG : ∀ i j : Fin 2, i < j → G i j = 0 := fun i j hij ↦ by
    simp [G, Matrix.one_apply_ne hij.ne]
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [e₀] at h0
  have hW : Module.finrank ℝ W = 1 := finrank_span_singleton he₀_ne
  have hpos : 0 < (∏ i : Fin 2, G i i ^ 2) := by
    simp [G]
  refine ⟨G, W, hG, hW, hpos, ?_⟩
  simpa using prod_diag_sq_le_of_lowerTriangular le_rfl (by omega) G hG W hW

end Matrix

namespace Metric

section EuclideanThreeWitnesses

/-- Positive `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 3)`: the first standard basis vector
`e₀` belongs to `prefixSpan ℝ f 2` for `f k = e_k` (`k < 3`). -/
theorem euclideanThree_mem_prefixSpan_two_witness :
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈
      prefixSpan ℝ
        (fun k ↦ if hk : k < 3 then
          EuclideanSpace.single (⟨k, hk⟩ : Fin 3) (1 : ℝ) else 0) 2 := by
  have hmem := apply_mem_prefixSpan ℝ
    (f := fun k ↦ if hk : k < 3 then
      EuclideanSpace.single (⟨k, hk⟩ : Fin 3) (1 : ℝ) else 0)
    (by omega : 0 < 2)
  simpa using hmem

/-- Negative `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 3)`: the third standard basis vector
`e₂` does not belong to `prefixSpan ℝ f 2` for `f k = e_k` (`k < 2`, else `0`). -/
theorem euclideanThree_not_mem_prefixSpan_two_witness :
    EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∉
      prefixSpan ℝ
        (fun k ↦ if hk : k < 2 then
          EuclideanSpace.single (⟨k, by omega⟩ : Fin 3) (1 : ℝ) else 0) 2 := by
  let f : ℕ → EuclideanSpace ℝ (Fin 3) :=
    fun k ↦ if hk : k < 2 then EuclideanSpace.single (⟨k, by omega⟩ : Fin 3) (1 : ℝ) else 0
  let coord₂ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (2 : Fin 3)).comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
  have hle : prefixSpan ℝ f 2 ≤ LinearMap.ker coord₂ := by
    refine prefixSpan_le_of_forall_mem fun k hk ↦ ?_
    rw [LinearMap.mem_ker]
    have hk2 : k = 0 ∨ k = 1 := by omega
    rcases hk2 with rfl | rfl <;> simp [f, coord₂]
  intro hmem
  have hzero : coord₂ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := hle hmem
  simp [coord₂] at hzero

/-- Active `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 3)` for
`Metric.prod_worstApproxError_prefixSpan_sq_le_hilbert`: on the orthonormal dictionary
`S = {e₀, e₁, e₂}` with `f k = e_k` (`k < 3`), `M = 0`, `K = 2`, `m = 1`, and `γ_diag = 1`, all
hypotheses hold and the squared-error product is strictly positive (`= 1`). -/
theorem euclideanThree_weakGreedy_hilbert_witness :
    let S : Set (EuclideanSpace ℝ (Fin 3)) :=
      Set.range (fun j : Fin 3 ↦ EuclideanSpace.single j (1 : ℝ))
    let f : ℕ → EuclideanSpace ℝ (Fin 3) :=
      fun k ↦ if hk : k < 3 then EuclideanSpace.single (⟨k, hk⟩ : Fin 3) (1 : ℝ) else 0
    Bornology.IsBounded S ∧
      (∀ i : Fin 2, f (0 + i) ∈ S) ∧
      (∀ i : Fin 2,
        1 * worstApproxError S (prefixSpan ℝ f (0 + i)) ≤
          Metric.infDist (f (0 + i)) (prefixSpan ℝ f (0 + i) : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (∏ i : Fin 2, worstApproxError S (prefixSpan ℝ f (0 + i)) ^ 2) = 1 ∧
      0 < (∏ i : Fin 2, worstApproxError S (prefixSpan ℝ f (0 + i)) ^ 2) ∧
      (∏ i : Fin 2, worstApproxError S (prefixSpan ℝ f (0 + i)) ^ 2) ≤
        (1 : ℝ)⁻¹ ^ (2 * 2) * ((2 : ℝ) / 1) ^ 1 * ((2 : ℝ) / (2 - 1 : ℕ)) ^ (2 - 1) *
          worstApproxError S (prefixSpan ℝ f 0) ^ (2 * 1) *
          kolmogorovWidth ℝ S 1 ^ (2 * (2 - 1)) := by
  intro S f
  have hS_bdd : Bornology.IsBounded S := (Set.finite_range _).isBounded
  have hf_mem : ∀ i : Fin 2, f (0 + i) ∈ S := fun i ↦ by
    have hi : (i : ℕ) < 3 := by omega
    exact ⟨⟨i, hi⟩, by simp [f, hi]⟩
  have herr_le_one : ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)), worstApproxError S V ≤ 1 :=
    fun V ↦ worstApproxError_le zero_le_one <| by
      rintro _ ⟨j, rfl⟩
      exact (Metric.infDist_le_dist_of_mem V.zero_mem).trans_eq (by simp [dist_zero_right])
  have hinf_ge_one : ∀ i : Fin 2,
      1 ≤ Metric.infDist (f (0 + i))
        (prefixSpan ℝ f (0 + i) : Set (EuclideanSpace ℝ (Fin 3))) := fun i ↦ by
    have hi3 : (i : ℕ) < 3 := by omega
    let idx : Fin 3 := ⟨i, hi3⟩
    let coord : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
      (LinearMap.proj idx).comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
    have hker : prefixSpan ℝ f (0 + i) ≤ LinearMap.ker coord := by
      refine prefixSpan_le_of_forall_mem fun k hk ↦ ?_
      rw [LinearMap.mem_ker]
      have hi_cases : i = 0 ∨ i = 1 := by omega
      rcases hi_cases with rfl | rfl
      · simp at hk
      · have hk0 : k = 0 := by simpa using hk
        subst hk0; simp [f, coord, idx]
    have : Nonempty (prefixSpan ℝ f (0 + i) : Set (EuclideanSpace ℝ (Fin 3))) :=
      ⟨0, (prefixSpan ℝ f (0 + i)).zero_mem⟩
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun v ↦ ?_
    have hv0 : (v : EuclideanSpace ℝ (Fin 3)).ofLp idx = 0 := hker v.2
    have hfi1 : (f i).ofLp idx = 1 := by simp [f, hi3, idx]
    rw [dist_eq_norm]
    have hcoord_le : |(f (0 + i) - (v : EuclideanSpace ℝ (Fin 3))).ofLp idx| ≤
        ‖f (0 + i) - (v : EuclideanSpace ℝ (Fin 3))‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (f (0 + i) - (v : EuclideanSpace ℝ (Fin 3))) idx
    have hcoord_eq : |(f (0 + i) - (v : EuclideanSpace ℝ (Fin 3))).ofLp idx| = 1 := by
      simp [hfi1, hv0]
    rwa [hcoord_eq] at hcoord_le
  have herr_eq_one : ∀ i : Fin 2, worstApproxError S (prefixSpan ℝ f (0 + i)) = 1 := fun i ↦
    le_antisymm (herr_le_one _)
      ((hinf_ge_one i).trans
        (infDist_le_worstApproxError (bddAbove_image_infDist_of_isBounded hS_bdd _) (hf_mem i)))
  have hdiag : ∀ i : Fin 2,
      1 * worstApproxError S (prefixSpan ℝ f (0 + i)) ≤
        Metric.infDist (f (0 + i)) (prefixSpan ℝ f (0 + i) : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun i ↦ by rw [one_mul, herr_eq_one i]; exact hinf_ge_one i
  have hprod_eq : (∏ i : Fin 2, worstApproxError S (prefixSpan ℝ f (0 + i)) ^ 2) = 1 := by
    rw [Fin.prod_univ_two, herr_eq_one 0, herr_eq_one 1]; norm_num
  refine ⟨hS_bdd, hf_mem, hdiag, hprod_eq, by rw [hprod_eq]; exact zero_lt_one, ?_⟩
  simpa using prod_worstApproxError_prefixSpan_sq_le_hilbert_self hS_bdd f one_pos le_rfl
    (by omega) hf_mem hdiag

end EuclideanThreeWitnesses

end Metric
