/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Hilbert–Schmidt Canonical Series and Approximation-Number Uniqueness

This module develops the $\mathbb{N}$-indexed Schmidt series representation of compact operators
between Hilbert spaces over $\mathbb{R}$ or $\mathbb{C}$:

1. **Extension of finite orthonormal families:** in any infinite-dimensional inner product space,
   every finite orthonormal tuple extends to an infinite orthonormal sequence
   (`Orthonormal.exists_nat_extension_of_not_finiteDimensional`).
2. **Pointwise-to-norm convergence upgrade:** if a bounded operator $T : E \to_L F$ is the
   pointwise limit of partial sums $\sum_{k < N} s_k \langle e_k, \cdot \rangle f_k$ for an
   antitone nonnegative sequence $(s_k)$ and pairwise orthogonal families $(e_k)$, $(f_k)$ of
   norms at most $1$, then the tail operator norms satisfy
   $\|T - \sum_{k \in I} s_k \langle e_k, \cdot \rangle f_k\| \le s_N$ whenever
   $\{0, \dots, N-1\} \subseteq I$. When $s_k \to 0$, the series converges unconditionally in
   operator norm, $T$ is compact (for complete $F$), and the Pythagorean identity
   $\|Tx\|^2 = \sum_k s_k^2 |\langle e_k, x\rangle|^2$ holds.
3. **Uniqueness and exact tail singular values:** if additionally $\|e_k\| = \|f_k\| = 1$ whenever
   $s_k > 0$, then $a_n(T) = s_n$ for all $n \in \mathbb{N}$ (in particular
   $\|T\| = s_0 = \|Te_0\|$) and the $N$-th remainder has exact approximation numbers
   $a_n(T - S_N) = s_{N+n}$.
4. **Characterization of compact operators:** both a universal $\mathbb{N}$-indexed Schmidt
   characterization valid for arbitrary (possibly finite-dimensional) Hilbert spaces and an
   orthonormal-sequence characterization on infinite-dimensional Hilbert spaces.

## Main declarations

- `Orthonormal.exists_nat_extension_of_not_finiteDimensional`
- `ContinuousLinearMap.rank_sum_rankOne_le`,
  `ContinuousLinearMap.sum_norm_inner_sq_le_of_pairwise_inner_eq_zero`,
  `ContinuousLinearMap.norm_sub_finset_sum_rankOne_le_of_tendsto_pointwise`,
  `ContinuousLinearMap.norm_sub_sum_rankOne_le_of_tendsto_pointwise`,
  `ContinuousLinearMap.hasSum_rankOne_of_tendsto_pointwise`,
  `ContinuousLinearMap.tendsto_sum_rankOne_of_tendsto_pointwise`,
  `ContinuousLinearMap.isCompactOperator_of_tendsto_pointwise_rankOne`,
  `ContinuousLinearMap.hasSum_norm_sq_apply_of_tendsto_pointwise`,
  `ContinuousLinearMap.apply_left_of_tendsto_pointwise_rankOne`,
  `ContinuousLinearMap.singularValue_eq_of_tendsto_pointwise_rankOne`,
  `ContinuousLinearMap.norm_eq_zero_term_of_tendsto_pointwise_rankOne`,
  `ContinuousLinearMap.norm_apply_zero_term_eq_norm_of_tendsto_pointwise_rankOne`,
  `ContinuousLinearMap.singularValue_sub_sum_rankOne_of_tendsto_pointwise`,
  `ContinuousLinearMap.norm_sub_sum_rankOne_eq_of_tendsto_pointwise`,
  `ContinuousLinearMap.singularValue_sub_finset_sum_rankOne_le_of_tendsto_pointwise`
- `IsCompactOperator.exists_schmidt_nat`,
  `IsCompactOperator.exists_orthonormal_schmidt_nat`,
  `ContinuousLinearMap.isCompactOperator_iff_exists_schmidt_nat`,
  `ContinuousLinearMap.isCompactOperator_iff_exists_orthonormal_schmidt_nat`
-/

public section

open Filter Finset Topology InnerProductSpace
open scoped NNReal InnerProductSpace

/-! ### Extending finite orthonormal families in infinite-dimensional spaces -/

namespace Orthonormal

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- In an infinite-dimensional inner product space, every finite family of vectors has a unit
vector orthogonal to all of its members. -/
private theorem exists_unit_orthogonal_of_not_finiteDimensional
    (hE : ¬ FiniteDimensional 𝕜 E) {n : ℕ} (v : Fin n → E) :
    ∃ y : E, ‖y‖ = 1 ∧ ∀ i : Fin n, ⟪v i, y⟫_𝕜 = 0 := by
  set V : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range v)
  have hVfin : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  have hVne : V ≠ ⊤ := fun htop ↦ hE (Module.Finite.equiv (LinearEquiv.ofTop V htop))
  have hex : ∃ x : E, x ∉ V := by
    by_contra! hall
    exact hVne (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨x, hx⟩ := hex
  set w : E := x - V.starProjection x
  have hw_orth : w ∈ Vᗮ := V.sub_starProjection_mem_orthogonal x
  have hw_ne : w ≠ 0 := fun h0 ↦ hx <| by
    have : x = V.starProjection x := sub_eq_zero.mp h0
    rw [this]
    exact Submodule.coe_mem _
  refine ⟨((‖w‖⁻¹ : ℝ) : 𝕜) • w, ?_, fun i ↦ ?_⟩
  · simp [norm_smul, norm_ne_zero_iff.mpr hw_ne]
  · rw [inner_smul_right,
      (Submodule.mem_orthogonal V w).mp hw_orth (v i) (Submodule.subset_span ⟨i, rfl⟩),
      mul_zero]

/-- **Extending a finite orthonormal tuple to an infinite orthonormal sequence.** In an
infinite-dimensional inner product space `E`, any orthonormal family `u : Fin k → E` extends to an
orthonormal sequence `e : ℕ → E` with `e i = u i` for every `i : Fin k`. -/
theorem exists_nat_extension_of_not_finiteDimensional
    (hE : ¬ FiniteDimensional 𝕜 E) {k : ℕ} {u : Fin k → E} (hu : Orthonormal 𝕜 u) :
    ∃ e : ℕ → E, Orthonormal 𝕜 e ∧ ∀ i : Fin k, e i = u i := by
  have hstep : ∀ (n : ℕ) (v : Fin n → E), ∃ y : E, ‖y‖ = 1 ∧ ∀ i : Fin n, ⟪v i, y⟫_𝕜 = 0 :=
    fun _ v ↦ exists_unit_orthogonal_of_not_finiteDimensional hE v
  choose pick hpick_norm hpick_orth using hstep
  let build : ∀ n : ℕ, Fin n → E :=
    Nat.rec Fin.elim0 fun n prev ↦
      Fin.snoc prev (if h : n < k then u ⟨n, h⟩ else pick n prev)
  let e : ℕ → E := fun n ↦
    if h : n < k then u ⟨n, h⟩ else pick n (build n)
  have hbuild_eq : ∀ (n : ℕ) (i : Fin n), build n i = e i := by
    intro n
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      intro i
      change Fin.snoc (α := fun _ ↦ E) (build n) (e n) i = e i
      refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j ↦ ?_) i
      rw [Fin.snoc_castSucc, ih j]; rfl
  have he_lt (i : Fin k) : e i = u i := by
    simp [e, i.isLt]
  have he_norm (n : ℕ) : ‖e n‖ = 1 := by
    simp only [e]
    split_ifs with h
    · exact hu.1 ⟨n, h⟩
    · exact hpick_norm n (build n)
  have he_orth_lt {i j : ℕ} (hij : i < j) : ⟪e i, e j⟫_𝕜 = 0 := by
    by_cases hj : j < k
    · have hi : i < k := hij.trans hj
      simp only [e, hi, hj, ↓reduceDIte]
      exact hu.2 (by simp [Fin.ext_iff, hij.ne])
    · have hej : e j = pick j (build j) := by simp [e, hj]
      rw [hej, ← hbuild_eq j ⟨i, hij⟩]
      exact hpick_orth j (build j) ⟨i, hij⟩
  refine ⟨e, ⟨he_norm, fun i j hij ↦ ?_⟩, he_lt⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact he_orth_lt h
  · rw [← inner_conj_symm, he_orth_lt h, map_zero]

end Orthonormal

/-! ### Pointwise-to-norm Schmidt series upgrade and singular-value uniqueness -/

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **Rank bound for a finite sum of rank-one operators.** Any finite linear combination of
rank-one operators indexed by a finset `I` has rank at most `I.card`. -/
theorem rank_sum_rankOne_le {ι : Type*} (I : Finset ι) (c : ι → 𝕜) (f : ι → F) (e : ι → E) :
    (∑ i ∈ I, c i • rankOne 𝕜 (f i) (e i)).rank ≤ I.card := by
  classical
  have hle : LinearMap.range ((∑ i ∈ I, c i • rankOne 𝕜 (f i) (e i) : E →L[𝕜] F) : E →ₗ[𝕜] F) ≤
      Submodule.span 𝕜 ((I.image f : Finset F) : Set F) := by
    rintro _ ⟨x, rfl⟩
    change (∑ i ∈ I, c i • rankOne 𝕜 (f i) (e i)) x ∈ _
    rw [sum_apply]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    simp only [smul_apply, rankOne_apply]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hi))))
  refine (Submodule.rank_mono hle).trans ((rank_span_finset_le _).trans ?_)
  exact_mod_cast Finset.card_image_le

/-- **Bessel inequality for sub-unit pairwise orthogonal families.** If `e : ι → E` is pairwise
orthogonal with `‖e i‖ ≤ 1` for all `i`, then `∑ i ∈ s, ‖⟪e i, x⟫‖² ≤ ‖x‖²` for every finite set
`s` and `x : E`. -/
theorem sum_norm_inner_sq_le_of_pairwise_inner_eq_zero {ι : Type*} {e : ι → E}
    (he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) (he_norm : ∀ i, ‖e i‖ ≤ 1)
    (s : Finset ι) (x : E) :
    ∑ i ∈ s, ‖⟪e i, x⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  let u : {i : ι // e i ≠ 0} → E := fun i ↦ ((‖e i.1‖⁻¹ : ℝ) : 𝕜) • e i.1
  have hu : Orthonormal 𝕜 u := TauCeti.orthonormal_inv_norm_smul_of_pairwise_inner_eq_zero he_orth
  let s' : Finset {i : ι // e i ≠ 0} := s.subtype fun i ↦ e i ≠ 0
  have hsum_eq : ∑ i ∈ s, ‖⟪e i, x⟫_𝕜‖ ^ 2 = ∑ i ∈ s', ‖⟪e i.1, x⟫_𝕜‖ ^ 2 := by
    have hsub : ∑ i ∈ s', ‖⟪e i.1, x⟫_𝕜‖ ^ 2 = ∑ i ∈ s with e i ≠ 0, ‖⟪e i, x⟫_𝕜‖ ^ 2 :=
      Finset.sum_subtype_eq_sum_filter (fun i ↦ ‖⟪e i, x⟫_𝕜‖ ^ 2)
    rw [hsub, ← Finset.sum_filter_add_sum_filter_not s (fun i ↦ e i ≠ 0)]
    have hzero : ∑ i ∈ s with ¬ e i ≠ 0, ‖⟪e i, x⟫_𝕜‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have h0 : e i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
      simp [h0]
    rw [hzero, add_zero]
  rw [hsum_eq]
  have hterm : ∀ i ∈ s', ‖⟪e i.1, x⟫_𝕜‖ ^ 2 ≤ ‖⟪u i, x⟫_𝕜‖ ^ 2 := fun i _ ↦ by
    have hne : ‖e i.1‖ ≠ 0 := norm_ne_zero_iff.mpr i.2
    have hmul1 : (‖e i.1‖ : 𝕜) * ((‖e i.1‖⁻¹ : ℝ) : 𝕜) = 1 := by
      norm_cast
      exact mul_inv_cancel₀ hne
    have he_eq : e i.1 = (‖e i.1‖ : 𝕜) • u i := by
      simp only [u, smul_smul, hmul1, one_smul]
    conv_lhs => rw [he_eq]
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, RCLike.norm_ofReal, abs_norm, mul_pow]
    have hsq : ‖e i.1‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (e i.1), he_norm i.1]
    nlinarith [sq_nonneg ‖⟪u i, x⟫_𝕜‖]
  exact (Finset.sum_le_sum hterm).trans (hu.sum_inner_products_le x)

/-- Norm bound for a finite Schmidt sum whose weights are all bounded by `c ≥ 0`. -/
private theorem norm_sum_rankOne_apply_le {s : ℕ → ℝ} {e : ℕ → E} {f : ℕ → F}
    (hs_nonneg : ∀ k, 0 ≤ s k)
    (he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) (he_norm : ∀ k, ‖e k‖ ≤ 1)
    (hf_orth : Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) (hf_norm : ∀ k, ‖f k‖ ≤ 1)
    {J : Finset ℕ} {c : ℝ} (hc : 0 ≤ c) (hJc : ∀ k ∈ J, s k ≤ c) (x : E) :
    ‖∑ k ∈ J, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x‖ ≤ c * ‖x‖ := by
  have hv_orth : Pairwise fun i j ↦
      ⟪((s i : 𝕜) • rankOne 𝕜 (f i) (e i)) x, ((s j : 𝕜) • rankOne 𝕜 (f j) (e j)) x⟫_𝕜 = 0 := by
    intro i j hij
    simp only [smul_apply, rankOne_apply, inner_smul_left, inner_smul_right,
      hf_orth hij, mul_zero]
  have hsq : ‖∑ k ∈ J, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hv_orth.set_pairwise _),
      mul_pow]
    calc
      ∑ k ∈ J, ‖((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x‖ ^ 2
          ≤ ∑ k ∈ J, c ^ 2 * ‖⟪e k, x⟫_𝕜‖ ^ 2 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        simp only [smul_apply, rankOne_apply, norm_smul,
          RCLike.norm_ofReal, abs_of_nonneg (hs_nonneg k)]
        rw [mul_pow, mul_pow]
        have hf1 : ‖f k‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (f k), hf_norm k]
        have hs1 : s k ^ 2 ≤ c ^ 2 := by nlinarith [hs_nonneg k, hJc k hk]
        calc
          s k ^ 2 * (‖⟪e k, x⟫_𝕜‖ ^ 2 * ‖f k‖ ^ 2)
              ≤ s k ^ 2 * (‖⟪e k, x⟫_𝕜‖ ^ 2 * 1) := by gcongr
          _ = s k ^ 2 * ‖⟪e k, x⟫_𝕜‖ ^ 2 := by rw [mul_one]
          _ ≤ c ^ 2 * ‖⟪e k, x⟫_𝕜‖ ^ 2 := by gcongr
      _ = c ^ 2 * ∑ k ∈ J, ‖⟪e k, x⟫_𝕜‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ c ^ 2 * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sum_norm_inner_sq_le_of_pairwise_inner_eq_zero he_orth he_norm J x) (sq_nonneg c)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg x)) two_ne_zero).mp hsq

/-- **Finset tail operator-norm bound for a pointwise Schmidt series.** If `T` is the pointwise
limit of the partial sums of `k ↦ s k • rankOne 𝕜 (f k) (e k)` with `s` antitone nonnegative and
`e, f` pairwise orthogonal of norms `≤ 1`, then for every finset `I ⊇ Finset.range N`,
`‖T - ∑ k ∈ I, (s k : 𝕜) • rankOne 𝕜 (f k) (e k)‖ ≤ s N`. -/
theorem norm_sub_finset_sum_rankOne_le_of_tendsto_pointwise
    {T : E →L[𝕜] F} {s : ℕ → ℝ} {e : ℕ → E} {f : ℕ → F}
    (hs_anti : Antitone s) (hs_nonneg : ∀ k, 0 ≤ s k)
    (he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) (he_norm : ∀ k, ‖e k‖ ≤ 1)
    (hf_orth : Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) (hf_norm : ∀ k, ‖f k‖ ≤ 1)
    (hpoint : ∀ x : E, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x) atTop (𝓝 (T x)))
    {N : ℕ} {I : Finset ℕ} (hNI : Finset.range N ⊆ I) :
    ‖T - ∑ k ∈ I, (s k : 𝕜) • rankOne 𝕜 (f k) (e k)‖ ≤ s N := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (hs_nonneg N) fun x ↦ ?_
  let S : Finset ℕ → F := fun J ↦ ∑ k ∈ J, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x
  have hlim : Tendsto (fun M ↦ ‖S (Finset.range M) - S I‖) atTop (𝓝 ‖T x - S I‖) :=
    ((hpoint x).sub tendsto_const_nhds).norm
  have hbound : ∀ᶠ M in atTop, ‖S (Finset.range M) - S I‖ ≤ s N * ‖x‖ := by
    let M₀ : ℕ := max N (I.sup id + 1)
    filter_upwards [eventually_ge_atTop M₀] with M hM
    have hIM : I ⊆ Finset.range M := fun k hk ↦ by
      rw [Finset.mem_range]
      have hle : k ≤ I.sup id := Finset.le_sup (f := id) hk
      have hM1 : I.sup id + 1 ≤ M := (le_max_right N _).trans hM
      omega
    have hsub : S (Finset.range M) - S I = S (Finset.range M \ I) := by
      simp only [S, Finset.sum_sdiff_eq_sub hIM]
    rw [hsub]
    refine norm_sum_rankOne_apply_le hs_nonneg he_orth he_norm hf_orth hf_norm (hs_nonneg N) ?_ x
    intro k hk
    have hk_not : k ∉ Finset.range N := fun h ↦ (Finset.mem_sdiff.mp hk).2 (hNI h)
    exact hs_anti (not_lt.mp (by simpa using hk_not))
  have hle := le_of_tendsto hlim hbound
  simpa only [S, sub_apply, sum_apply] using hle

/-- **Prefix tail operator-norm bound for a pointwise Schmidt series.** Under the hypotheses of
`norm_sub_finset_sum_rankOne_le_of_tendsto_pointwise`, the `N`-th remainder has operator norm at
most `s N`. -/
theorem norm_sub_sum_rankOne_le_of_tendsto_pointwise
    {T : E →L[𝕜] F} {s : ℕ → ℝ} {e : ℕ → E} {f : ℕ → F}
    (hs_anti : Antitone s) (hs_nonneg : ∀ k, 0 ≤ s k)
    (he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) (he_norm : ∀ k, ‖e k‖ ≤ 1)
    (hf_orth : Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) (hf_norm : ∀ k, ‖f k‖ ≤ 1)
    (hpoint : ∀ x : E, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x) atTop (𝓝 (T x)))
    (N : ℕ) :
    ‖T - ∑ k ∈ Finset.range N, (s k : 𝕜) • rankOne 𝕜 (f k) (e k)‖ ≤ s N :=
  norm_sub_finset_sum_rankOne_le_of_tendsto_pointwise hs_anti hs_nonneg he_orth he_norm hf_orth
    hf_norm hpoint Subset.rfl

/-- **Pointwise-to-unconditional operator-norm convergence.** If a Schmidt series with antitone
nonnegative weights tending to `0` converges pointwise to `T`, then it converges unconditionally
to `T` in the operator-norm topology. -/
theorem hasSum_rankOne_of_tendsto_pointwise
    {T : E →L[𝕜] F} {s : ℕ → ℝ} {e : ℕ → E} {f : ℕ → F}
    (hs_anti : Antitone s) (hs_nonneg : ∀ k, 0 ≤ s k) (hs_zero : Tendsto s atTop (𝓝 0))
    (he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) (he_norm : ∀ k, ‖e k‖ ≤ 1)
    (hf_orth : Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) (hf_norm : ∀ k, ‖f k‖ ≤ 1)
    (hpoint : ∀ x : E, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x) atTop (𝓝 (T x))) :
    HasSum (fun k ↦ (s k : 𝕜) • rankOne 𝕜 (f k) (e k)) T := by
  change Tendsto (fun I : Finset ℕ ↦ ∑ k ∈ I, (s k : 𝕜) • rankOne 𝕜 (f k) (e k)) atTop (𝓝 T)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hs_zero) ε hε
  refine ⟨Finset.range N, fun I hNI ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hle := norm_sub_finset_sum_rankOne_le_of_tendsto_pointwise hs_anti hs_nonneg he_orth he_norm
    hf_orth hf_norm hpoint hNI
  have hsN : s N < ε := by
    have := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hs_nonneg N)] at this
  exact hle.trans_lt hsN

/-- **Pointwise-to-norm convergence of Schmidt partial sums.** Under the hypotheses of
`hasSum_rankOne_of_tendsto_pointwise`, the partial sums over `Finset.range N` converge to `T` in
operator norm. -/
theorem tendsto_sum_rankOne_of_tendsto_pointwise
    {T : E →L[𝕜] F} {s : ℕ → ℝ} {e : ℕ → E} {f : ℕ → F}
    (hs_anti : Antitone s) (hs_nonneg : ∀ k, 0 ≤ s k) (hs_zero : Tendsto s atTop (𝓝 0))
    (he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) (he_norm : ∀ k, ‖e k‖ ≤ 1)
    (hf_orth : Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) (hf_norm : ∀ k, ‖f k‖ ≤ 1)
    (hpoint : ∀ x : E, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x) atTop (𝓝 (T x))) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (s k : 𝕜) • rankOne 𝕜 (f k) (e k)) atTop (𝓝 T) :=
  (hasSum_rankOne_of_tendsto_pointwise hs_anti hs_nonneg hs_zero he_orth he_norm hf_orth hf_norm
    hpoint).tendsto_sum_nat

/-- **Sufficiency for compactness.** If `F` is complete and `T : E →L[𝕜] F` admits a pointwise
convergent Schmidt series with antitone nonnegative weights tending to `0`, then `T` is compact. -/
theorem isCompactOperator_of_tendsto_pointwise_rankOne [CompleteSpace F]
    {T : E →L[𝕜] F} {s : ℕ → ℝ} {e : ℕ → E} {f : ℕ → F}
    (hs_anti : Antitone s) (hs_nonneg : ∀ k, 0 ≤ s k) (hs_zero : Tendsto s atTop (𝓝 0))
    (he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) (he_norm : ∀ k, ‖e k‖ ≤ 1)
    (hf_orth : Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) (hf_norm : ∀ k, ‖f k‖ ≤ 1)
    (hpoint : ∀ x : E, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x) atTop (𝓝 (T x))) :
    IsCompactOperator T := by
  refine isCompactOperator_of_tendsto_singularValue ?_
  refine tendsto_singularValue_nhds_zero_iff.mpr
    ⟨fun N ↦ ∑ k ∈ Finset.range N, (s k : 𝕜) • rankOne 𝕜 (f k) (e k), fun N ↦ ?_,
      tendsto_sum_rankOne_of_tendsto_pointwise hs_anti hs_nonneg hs_zero he_orth he_norm hf_orth
        hf_norm hpoint⟩
  simpa using rank_sum_rankOne_le (Finset.range N) (fun k ↦ (s k : 𝕜)) f e

/-- **Pythagorean norm identity for a Schmidt series.** When `‖f k‖ = 1` on `{k | 0 < s k}`,
`HasSum (fun k ↦ s k ^ 2 * ‖⟪e k, x⟫‖ ^ 2) (‖T x‖ ^ 2)` for every `x : E`. -/
theorem hasSum_norm_sq_apply_of_tendsto_pointwise
    {T : E →L[𝕜] F} {s : ℕ → ℝ} {e : ℕ → E} {f : ℕ → F}
    (hs_anti : Antitone s) (hs_nonneg : ∀ k, 0 ≤ s k) (hs_zero : Tendsto s atTop (𝓝 0))
    (he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) (he_norm : ∀ k, ‖e k‖ ≤ 1)
    (hf_orth : Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) (hf_norm : ∀ k, ‖f k‖ ≤ 1)
    (hf_unit : ∀ k, 0 < s k → ‖f k‖ = 1)
    (hpoint : ∀ x : E, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x) atTop (𝓝 (T x)))
    (x : E) :
    HasSum (fun k ↦ s k ^ 2 * ‖⟪e k, x⟫_𝕜‖ ^ 2) (‖T x‖ ^ 2) := by
  have hsum : HasSum (fun k ↦ ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x) (T x) :=
    (hasSum_rankOne_of_tendsto_pointwise hs_anti hs_nonneg hs_zero he_orth he_norm hf_orth hf_norm
      hpoint).mapL (ContinuousLinearMap.apply 𝕜 F x)
  have hv_orth : Pairwise fun i j ↦
      ⟪((s i : 𝕜) • rankOne 𝕜 (f i) (e i)) x, ((s j : 𝕜) • rankOne 𝕜 (f j) (e j)) x⟫_𝕜 = 0 := by
    intro i j hij
    simp only [smul_apply, rankOne_apply, inner_smul_left, inner_smul_right,
      hf_orth hij, mul_zero]
  refine (TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero hv_orth hsum).congr_fun fun k ↦ ?_
  simp only [smul_apply, rankOne_apply, norm_smul,
    RCLike.norm_ofReal, abs_of_nonneg (hs_nonneg k)]
  rcases eq_or_lt_of_le (hs_nonneg k) with hk0 | hkpos
  · simp [← hk0]
  · rw [hf_unit k hkpos, mul_one, mul_pow]

/-- Evaluating a pointwise Schmidt series at `e k` yields `(s k : 𝕜) • f k`. -/
theorem apply_left_of_tendsto_pointwise_rankOne
    {T : E →L[𝕜] F} {s : ℕ → ℝ} {e : ℕ → E} {f : ℕ → F}
    (hs_nonneg : ∀ k, 0 ≤ s k)
    (he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0)
    (he_unit : ∀ k, 0 < s k → ‖e k‖ = 1)
    (hpoint : ∀ x : E, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x) atTop (𝓝 (T x)))
    (k : ℕ) :
    T (e k) = (s k : 𝕜) • f k := by
  have hconst : ∀ᶠ N in atTop,
      (∑ j ∈ Finset.range N, ((s j : 𝕜) • rankOne 𝕜 (f j) (e j)) (e k)) = (s k : 𝕜) • f k := by
    filter_upwards [eventually_ge_atTop (k + 1)] with N hN
    have hkN : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single k]
    · simp only [smul_apply, rankOne_apply]
      rcases eq_or_lt_of_le (hs_nonneg k) with hk0 | hkpos
      · simp [← hk0]
      · rw [inner_self_eq_norm_sq_to_K, he_unit k hkpos]
        simp
    · intro j _ hjk
      simp [he_orth hjk]
    · intro hk_not
      exact absurd hkN hk_not
  exact tendsto_nhds_unique (hpoint (e k))
    (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))

/-- **Uniqueness of Schmidt coefficients.** If `T` admits a pointwise Schmidt series with antitone
nonnegative weights `(s k)` and pairwise orthogonal families `(e k)`, `(f k)` of norms `≤ 1` and
unit norm whenever `0 < s k`, then `(T.singularValue n : ℝ) = s n` for every `n : ℕ`. -/
theorem singularValue_eq_of_tendsto_pointwise_rankOne
    {T : E →L[𝕜] F} {s : ℕ → ℝ} {e : ℕ → E} {f : ℕ → F}
    (hs_anti : Antitone s) (hs_nonneg : ∀ k, 0 ≤ s k)
    (he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) (he_norm : ∀ k, ‖e k‖ ≤ 1)
    (he_unit : ∀ k, 0 < s k → ‖e k‖ = 1)
    (hf_orth : Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) (hf_norm : ∀ k, ‖f k‖ ≤ 1)
    (hf_unit : ∀ k, 0 < s k → ‖f k‖ = 1)
    (hpoint : ∀ x : E, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x) atTop (𝓝 (T x)))
    (n : ℕ) :
    (T.singularValue n : ℝ) = s n := by
  refine le_antisymm ?_ ?_
  · have hR : (∑ k ∈ Finset.range n, (s k : 𝕜) • rankOne 𝕜 (f k) (e k)).rank ≤ n := by
      simpa using rank_sum_rankOne_le (Finset.range n) (fun k ↦ (s k : 𝕜)) f e
    have h1 : (T.singularValue n : ℝ) ≤
        ‖T - ∑ k ∈ Finset.range n, (s k : 𝕜) • rankOne 𝕜 (f k) (e k)‖ := by
      exact_mod_cast T.singularValue_le_nnnorm_sub hR
    exact h1.trans (norm_sub_sum_rankOne_le_of_tendsto_pointwise hs_anti hs_nonneg he_orth he_norm
      hf_orth hf_norm hpoint n)
  · rcases eq_or_lt_of_le (hs_nonneg n) with hn0 | hnpos
    · exact hn0 ▸ NNReal.coe_nonneg _
    have hpos_le : ∀ i : Fin (n + 1), 0 < s i := fun i ↦
      hnpos.trans_le (hs_anti (Nat.lt_succ_iff.mp i.isLt))
    let v : Fin (n + 1) → E := fun i ↦ e i
    have hv_ortho : Orthonormal 𝕜 v :=
      ⟨fun i ↦ he_unit i (hpos_le i), fun i j hij ↦ he_orth (by simpa [Fin.ext_iff] using hij)⟩
    refine T.le_singularValue_of_linearIndependent hv_ortho.linearIndependent fun x hx ↦ ?_
    obtain ⟨c, rfl⟩ : ∃ c : Fin (n + 1) → 𝕜, x = ∑ i : Fin (n + 1), c i • e i := by
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, rfl⟩ := hx
      exact ⟨c, rfl⟩
    have hx_orth : Pairwise fun (i j : Fin (n + 1)) ↦ ⟪c i • e i, c j • e j⟫_𝕜 = 0 := by
      intro i j hij
      simp [inner_smul_left, inner_smul_right, he_orth (by simpa [Fin.ext_iff] using hij)]
    have hTx_eq : T (∑ i : Fin (n + 1), c i • e i) =
        ∑ i : Fin (n + 1), (c i * (s i : 𝕜)) • f i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, apply_left_of_tendsto_pointwise_rankOne hs_nonneg he_orth he_unit hpoint i,
        smul_smul]
    have hTx_orth : Pairwise fun (i j : Fin (n + 1)) ↦
        ⟪(c i * (s i : 𝕜)) • f i, (c j * (s j : 𝕜)) • f j⟫_𝕜 = 0 := by
      intro i j hij
      simp [inner_smul_left, inner_smul_right, hf_orth (by simpa [Fin.ext_iff] using hij)]
    have hsq : (s n * ‖∑ i : Fin (n + 1), c i • e i‖) ^ 2 ≤
        ‖T (∑ i : Fin (n + 1), c i • e i)‖ ^ 2 := by
      rw [mul_pow, hTx_eq,
        TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hx_orth.set_pairwise _),
        TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hTx_orth.set_pairwise _),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, norm_smul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hs_nonneg i),
        he_unit i (hpos_le i), hf_unit i (hpos_le i), mul_one, mul_one, mul_pow]
      have hsi : s n ^ 2 ≤ s i ^ 2 := by
        nlinarith [hs_nonneg n, hs_anti (Nat.lt_succ_iff.mp i.isLt)]
      nlinarith [sq_nonneg ‖c i‖]
    exact (pow_le_pow_iff_left₀ (mul_nonneg (hs_nonneg n) (norm_nonneg _)) (norm_nonneg _)
      two_ne_zero).mp hsq

/-- **Operator norm from a Schmidt series.** The operator norm of `T` equals its leading Schmidt
coefficient `s 0`. -/
theorem norm_eq_zero_term_of_tendsto_pointwise_rankOne
    {T : E →L[𝕜] F} {s : ℕ → ℝ} {e : ℕ → E} {f : ℕ → F}
    (hs_anti : Antitone s) (hs_nonneg : ∀ k, 0 ≤ s k)
    (he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) (he_norm : ∀ k, ‖e k‖ ≤ 1)
    (he_unit : ∀ k, 0 < s k → ‖e k‖ = 1)
    (hf_orth : Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) (hf_norm : ∀ k, ‖f k‖ ≤ 1)
    (hf_unit : ∀ k, 0 < s k → ‖f k‖ = 1)
    (hpoint : ∀ x : E, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x) atTop (𝓝 (T x))) :
    ‖T‖ = s 0 := by
  simpa [singularValue_zero] using
    singularValue_eq_of_tendsto_pointwise_rankOne hs_anti hs_nonneg he_orth he_norm he_unit
      hf_orth hf_norm hf_unit hpoint 0

/-- **Norm attainment at the first Schmidt vector.** `‖T (e 0)‖ = ‖T‖`. -/
theorem norm_apply_zero_term_eq_norm_of_tendsto_pointwise_rankOne
    {T : E →L[𝕜] F} {s : ℕ → ℝ} {e : ℕ → E} {f : ℕ → F}
    (hs_anti : Antitone s) (hs_nonneg : ∀ k, 0 ≤ s k)
    (he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) (he_norm : ∀ k, ‖e k‖ ≤ 1)
    (he_unit : ∀ k, 0 < s k → ‖e k‖ = 1)
    (hf_orth : Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) (hf_norm : ∀ k, ‖f k‖ ≤ 1)
    (hf_unit : ∀ k, 0 < s k → ‖f k‖ = 1)
    (hpoint : ∀ x : E, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x) atTop (𝓝 (T x))) :
    ‖T (e 0)‖ = ‖T‖ := by
  rw [norm_eq_zero_term_of_tendsto_pointwise_rankOne hs_anti hs_nonneg he_orth he_norm he_unit
    hf_orth hf_norm hf_unit hpoint,
    apply_left_of_tendsto_pointwise_rankOne hs_nonneg he_orth he_unit hpoint 0,
    norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hs_nonneg 0)]
  rcases eq_or_lt_of_le (hs_nonneg 0) with h0 | hpos
  · simp [← h0]
  · rw [hf_unit 0 hpos, mul_one]

/-- **Exact approximation numbers of a Schmidt remainder.** Subtracting the first `N` Schmidt
terms shifts the approximation numbers by `N`: `aₙ(T - S_N) = s (N + n)`. -/
theorem singularValue_sub_sum_rankOne_of_tendsto_pointwise
    {T : E →L[𝕜] F} {s : ℕ → ℝ} {e : ℕ → E} {f : ℕ → F}
    (hs_anti : Antitone s) (hs_nonneg : ∀ k, 0 ≤ s k)
    (he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) (he_norm : ∀ k, ‖e k‖ ≤ 1)
    (he_unit : ∀ k, 0 < s k → ‖e k‖ = 1)
    (hf_orth : Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) (hf_norm : ∀ k, ‖f k‖ ≤ 1)
    (hf_unit : ∀ k, 0 < s k → ‖f k‖ = 1)
    (hpoint : ∀ x : E, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x) atTop (𝓝 (T x)))
    (N n : ℕ) :
    ((T - ∑ k ∈ Finset.range N, (s k : 𝕜) • rankOne 𝕜 (f k) (e k)).singularValue n : ℝ) =
      s (N + n) := by
  refine singularValue_eq_of_tendsto_pointwise_rankOne
    (s := fun k ↦ s (N + k)) (e := fun k ↦ e (N + k)) (f := fun k ↦ f (N + k))
    (fun _ _ h ↦ hs_anti (Nat.add_le_add_left h N)) (fun k ↦ hs_nonneg (N + k))
    (fun _ _ h ↦ he_orth (fun heq ↦ h (Nat.add_left_cancel heq))) (fun k ↦ he_norm (N + k))
    (fun k hk ↦ he_unit (N + k) hk)
    (fun _ _ h ↦ hf_orth (fun heq ↦ h (Nat.add_left_cancel heq))) (fun k ↦ hf_norm (N + k))
    (fun k hk ↦ hf_unit (N + k) hk) (fun x ↦ ?_) n
  have hshift : Tendsto
      (fun M ↦ ∑ k ∈ Finset.range (N + M), ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x)
      atTop (𝓝 (T x)) :=
    (hpoint x).comp ((tendsto_add_atTop_nat N).congr fun M ↦ Nat.add_comm M N)
  have hsub := hshift.sub (tendsto_const_nhds (x :=
    ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x))
  have hlim_eq :
      (T - ∑ k ∈ Finset.range N, (s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x =
        T x - ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x := by
    simp [sub_apply, sum_apply]
  rw [hlim_eq]
  refine hsub.congr' (Eventually.of_forall fun M ↦ ?_)
  rw [Finset.sum_range_add, add_sub_cancel_left]

/-- **Exact tail operator norm of a Schmidt series.** The operator norm of the `N`-th remainder
equals `s N`. -/
theorem norm_sub_sum_rankOne_eq_of_tendsto_pointwise
    {T : E →L[𝕜] F} {s : ℕ → ℝ} {e : ℕ → E} {f : ℕ → F}
    (hs_anti : Antitone s) (hs_nonneg : ∀ k, 0 ≤ s k)
    (he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) (he_norm : ∀ k, ‖e k‖ ≤ 1)
    (he_unit : ∀ k, 0 < s k → ‖e k‖ = 1)
    (hf_orth : Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) (hf_norm : ∀ k, ‖f k‖ ≤ 1)
    (hf_unit : ∀ k, 0 < s k → ‖f k‖ = 1)
    (hpoint : ∀ x : E, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x) atTop (𝓝 (T x)))
    (N : ℕ) :
    ‖T - ∑ k ∈ Finset.range N, (s k : 𝕜) • rankOne 𝕜 (f k) (e k)‖ = s N := by
  simpa [singularValue_zero] using
    singularValue_sub_sum_rankOne_of_tendsto_pointwise hs_anti hs_nonneg he_orth he_norm he_unit
      hf_orth hf_norm hf_unit hpoint N 0

/-- **Approximation-number bound for arbitrary finset Schmidt tails.** If `Finset.range N ⊆ I`,
then `aₙ(T - ∑ k ∈ I, s_k • rankOne (f k) (e k)) ≤ s (N + n)` for every `n : ℕ`. -/
theorem singularValue_sub_finset_sum_rankOne_le_of_tendsto_pointwise
    {T : E →L[𝕜] F} {s : ℕ → ℝ} {e : ℕ → E} {f : ℕ → F}
    (hs_anti : Antitone s) (hs_nonneg : ∀ k, 0 ≤ s k)
    (he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) (he_norm : ∀ k, ‖e k‖ ≤ 1)
    (hf_orth : Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) (hf_norm : ∀ k, ‖f k‖ ≤ 1)
    (hpoint : ∀ x : E, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x) atTop (𝓝 (T x)))
    {N : ℕ} {I : Finset ℕ} (hNI : Finset.range N ⊆ I) (n : ℕ) :
    ((T - ∑ k ∈ I, (s k : 𝕜) • rankOne 𝕜 (f k) (e k)).singularValue n : ℝ) ≤ s (N + n) := by
  classical
  let J : Finset ℕ := Finset.Ico N (N + n) \ I
  let R : E →L[𝕜] F := ∑ k ∈ J, (s k : 𝕜) • rankOne 𝕜 (f k) (e k)
  have hJ_card : J.card ≤ n := by
    calc
      J.card ≤ (Finset.Ico N (N + n)).card := Finset.card_le_card Finset.sdiff_subset
      _ = n := by simp
  have hR_rank : R.rank ≤ n :=
    (rank_sum_rankOne_le J (fun k ↦ (s k : 𝕜)) f e).trans (by exact_mod_cast hJ_card)
  have hdisj : Disjoint I J := disjoint_sdiff_self_right
  have hsub_eq : (T - ∑ k ∈ I, (s k : 𝕜) • rankOne 𝕜 (f k) (e k)) - R =
      T - ∑ k ∈ I ∪ J, (s k : 𝕜) • rankOne 𝕜 (f k) (e k) := by
    rw [Finset.sum_union hdisj, sub_sub]
  have hrange_sub : Finset.range (N + n) ⊆ I ∪ J := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    by_cases hkI : k ∈ I
    · exact Finset.mem_union_left J hkI
    · refine Finset.mem_union_right I (Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨?_, hk⟩, hkI⟩)
      by_contra hlt
      exact hkI (hNI (Finset.mem_range.mpr (not_le.mp hlt)))
  have h1 : ((T - ∑ k ∈ I, (s k : 𝕜) • rankOne 𝕜 (f k) (e k)).singularValue n : ℝ) ≤
      ‖(T - ∑ k ∈ I, (s k : 𝕜) • rankOne 𝕜 (f k) (e k)) - R‖ := by
    exact_mod_cast (T - ∑ k ∈ I, (s k : 𝕜) • rankOne 𝕜 (f k) (e k)).singularValue_le_nnnorm_sub
      hR_rank
  rw [hsub_eq] at h1
  exact h1.trans (norm_sub_finset_sum_rankOne_le_of_tendsto_pointwise hs_anti hs_nonneg he_orth
    he_norm hf_orth hf_norm hpoint hrange_sub)

end ContinuousLinearMap

/-! ### Existence and characterization of compact operators by Schmidt series -/

section SchmidtExistence

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Every positive cofinitely null family on a nonempty type attains its global maximum. -/
private theorem exists_isMax_of_pos_of_tendsto_cofinite {ι : Type*} [Nonempty ι] {r : ι → ℝ}
    (hpos : ∀ i, 0 < r i) (hr : Tendsto r cofinite (𝓝 0)) :
    ∃ m : ι, ∀ i : ι, r i ≤ r m := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  have hfin : {i : ι | r i₀ ≤ r i}.Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using hr.eventually_lt_const (hpos i₀)
  have hi₀_mem : i₀ ∈ hfin.toFinset := hfin.mem_toFinset.2 (le_refl (r i₀))
  obtain ⟨m, -, hm_max⟩ := Finset.exists_max_image hfin.toFinset r ⟨i₀, hi₀_mem⟩
  refine ⟨m, fun i ↦ ?_⟩
  by_cases hi : i ∈ hfin.toFinset
  · exact hm_max i hi
  · exact (not_le.1 fun hle ↦ hi (hfin.mem_toFinset.2 hle)).le.trans (hm_max i₀ hi₀_mem)

/-- Every positive cofinitely null family on an infinite type can be enumerated by `ℕ` in
nonincreasing order. -/
private theorem exists_equiv_nat_antitone_of_pos_of_tendsto_cofinite {ι : Type*} [Infinite ι]
    {r : ι → ℝ} (hpos : ∀ i, 0 < r i) (hr : Tendsto r cofinite (𝓝 0)) :
    ∃ e : ℕ ≃ ι, Antitone (r ∘ e) := by
  classical
  have hmax_compl (s : Finset ι) : ∃ m : {i : ι // i ∉ s}, ∀ j : {i : ι // i ∉ s}, r j ≤ r m := by
    obtain ⟨x, hx⟩ := s.finite_toSet.infinite_compl.nonempty
    have : Nonempty {i : ι // i ∉ s} := ⟨⟨x, hx⟩⟩
    exact exists_isMax_of_pos_of_tendsto_cofinite (fun j ↦ hpos j.1)
      (hr.comp Subtype.val_injective.tendsto_cofinite)
  choose pick hpick using hmax_compl
  let step : ∀ n : ℕ, Fin n → ι :=
    Nat.rec Fin.elim0 fun _ prev ↦ Fin.snoc prev (pick (Finset.univ.image prev)).1
  let f : ℕ → ι := fun n ↦ (pick (Finset.univ.image (step n))).1
  have hstep_val (n : ℕ) : ∀ k : Fin n, step n k = f k.1 := by
    induction n with
    | zero => intro k; exact Fin.elim0 k
    | succ n ih =>
      intro k
      change Fin.snoc (α := fun _ ↦ ι) (step n) (f n) k = f k.1
      refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j ↦ ?_) k
      rw [Fin.snoc_castSucc, ih j]; rfl
  have hf_notMem (n : ℕ) : f n ∉ Finset.univ.image (step n) :=
    (pick (Finset.univ.image (step n))).2
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hlt
    · exact (hf_notMem b (hab ▸ Finset.mem_image.2 ⟨⟨a, hlt⟩, Finset.mem_univ _,
        hstep_val b ⟨a, hlt⟩⟩)).elim
    · rfl
    · exact (hf_notMem a (hab.symm ▸ Finset.mem_image.2 ⟨⟨b, hlt⟩, Finset.mem_univ _,
        hstep_val a ⟨b, hlt⟩⟩)).elim
  have hf_max (n : ℕ) (i : ι) (hi : ∀ k < n, i ≠ f k) : r i ≤ r (f n) := by
    refine hpick (Finset.univ.image (step n)) ⟨i, fun hmem ↦ ?_⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hmem
    exact hi k.1 k.2 (hstep_val n k)
  have hf_anti : Antitone (r ∘ f) :=
    antitone_nat_of_succ_le fun n ↦ hf_max n (f (n + 1)) fun k hk h_eq ↦
      (Nat.ne_of_gt (Nat.lt_succ_of_lt hk)) (hf_inj h_eq)
  have hf_surj : Function.Surjective f := fun i ↦ by
    by_contra hnot
    have hfin : {j : ι | r i ≤ r j}.Finite := by
      simpa only [Filter.eventually_cofinite, not_lt] using hr.eventually_lt_const (hpos i)
    exact Set.infinite_range_of_injective hf_inj <|
      hfin.subset (by rintro _ ⟨n, rfl⟩; exact hf_max n i fun k _ hk ↦ hnot ⟨k, hk.symm⟩)
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hf_anti⟩

/-- **Existence of an `ℕ`-indexed Schmidt decomposition for any compact operator.** For any
complete Hilbert space `E`, inner product space `F`, and compact operator `T : E →L[𝕜] F`, there
exist pairwise orthogonal sequences `e : ℕ → E` and `f : ℕ → F` of norms `≤ 1` and unit norm
wherever `0 < T.singularValue k`, such that
`HasSum (fun k ↦ ((T.singularValue k : ℝ) : 𝕜) • rankOne 𝕜 (f k) (e k)) T` in operator norm. -/
theorem IsCompactOperator.exists_schmidt_nat [CompleteSpace E] {T : E →L[𝕜] F}
    (hT : IsCompactOperator T) :
    ∃ (e : ℕ → E) (f : ℕ → F),
      (Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) ∧ (∀ k, ‖e k‖ ≤ 1) ∧
      (∀ k, 0 < T.singularValue k → ‖e k‖ = 1) ∧
      (Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) ∧ (∀ k, ‖f k‖ ≤ 1) ∧
      (∀ k, 0 < T.singularValue k → ‖f k‖ = 1) ∧
      HasSum (fun k ↦ ((T.singularValue k : ℝ) : 𝕜) • rankOne 𝕜 (f k) (e k)) T := by
  classical
  obtain ⟨ι, e₀, f₀, σ, _, he₀, hf₀, hσ_pos, hσ_null, hsum, -⟩ :=
    hT.exists_orthonormal_hasSum_rankOne
  by_cases hfin : Finite ι
  · cases nonempty_fintype ι
    let m := Fintype.card ι
    let φ₀ : Fin m ≃ ι := (Fintype.equivFin ι).symm
    let φ : Fin m ≃ ι := (Tuple.sortDesc fun j : Fin m ↦ σ (φ₀ j)).trans φ₀
    have hφ_anti : Antitone fun j : Fin m ↦ σ (φ j) :=
      Tuple.antitone_sortDesc fun j : Fin m ↦ σ (φ₀ j)
    let s : ℕ → ℝ := fun k ↦ if hk : k < m then σ (φ ⟨k, hk⟩) else 0
    let e : ℕ → E := fun k ↦ if hk : k < m then e₀ (φ ⟨k, hk⟩) else 0
    let f : ℕ → F := fun k ↦ if hk : k < m then f₀ (φ ⟨k, hk⟩) else 0
    have hs_anti : Antitone s := fun a b hab ↦ by
      simp only [s]
      split_ifs with hb ha ha
      · exact hφ_anti (Fin.mk_le_mk.mpr hab)
      · omega
      · exact (hσ_pos _).le
      · exact le_rfl
    have hs_nonneg (k : ℕ) : 0 ≤ s k := by
      simp only [s]
      split_ifs with hk
      · exact (hσ_pos _).le
      · exact le_rfl
    have he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0 := fun i j hij ↦ by
      simp only [e]
      split_ifs with hi hj hj
      · exact he₀.2 fun h ↦ hij (by simpa [Fin.ext_iff] using φ.injective h)
      · simp
      · simp
      · simp
    have he_norm (k : ℕ) : ‖e k‖ ≤ 1 := by
      simp only [e]
      split_ifs with hk
      · exact (he₀.1 _).le
      · simp
    have he_unit (k : ℕ) (hk : 0 < s k) : ‖e k‖ = 1 := by
      have hkm : k < m := by
        by_contra hnot; simp [s, hnot] at hk
      simp [e, hkm, he₀.1]
    have hf_orth : Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0 := fun i j hij ↦ by
      simp only [f]
      split_ifs with hi hj hj
      · exact hf₀.2 fun h ↦ hij (by simpa [Fin.ext_iff] using φ.injective h)
      · simp
      · simp
      · simp
    have hf_norm (k : ℕ) : ‖f k‖ ≤ 1 := by
      simp only [f]
      split_ifs with hk
      · exact (hf₀.1 _).le
      · simp
    have hf_unit (k : ℕ) (hk : 0 < s k) : ‖f k‖ = 1 := by
      have hkm : k < m := by
        by_contra hnot; simp [s, hnot] at hk
      simp [f, hkm, hf₀.1]
    have hhasSum_s : HasSum (fun k ↦ (s k : 𝕜) • rankOne 𝕜 (f k) (e k)) T := by
      have hT_eq : T = ∑ i : ι, (σ i : 𝕜) • rankOne 𝕜 (f₀ i) (e₀ i) :=
        hsum.unique (hasSum_fintype _)
      have hfin_sum : ∑ k ∈ Finset.range m, (s k : 𝕜) • rankOne 𝕜 (f k) (e k) = T := by
        rw [hT_eq, ← φ.sum_comp, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [s, e, f, j.isLt]
      rw [← hfin_sum]
      refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
      have hkm : ¬ k < m := by simpa using hk
      simp [s, hkm]
    have hpoint : ∀ x : E, Tendsto
        (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x) atTop (𝓝 (T x)) :=
      fun x ↦ (hhasSum_s.mapL (ContinuousLinearMap.apply 𝕜 F x)).tendsto_sum_nat
    have hsing : ∀ k, (T.singularValue k : ℝ) = s k :=
      ContinuousLinearMap.singularValue_eq_of_tendsto_pointwise_rankOne hs_anti hs_nonneg
        he_orth he_norm he_unit hf_orth hf_norm hf_unit hpoint
    refine ⟨e, f, he_orth, he_norm, fun k hk ↦ he_unit k (by rw [← hsing]; exact_mod_cast hk),
      hf_orth, hf_norm, fun k hk ↦ hf_unit k (by rw [← hsing]; exact_mod_cast hk), ?_⟩
    simpa only [hsing] using hhasSum_s
  · have : Infinite ι := not_finite_iff_infinite.mp hfin
    obtain ⟨φ, hφ_anti⟩ := exists_equiv_nat_antitone_of_pos_of_tendsto_cofinite hσ_pos hσ_null
    let s : ℕ → ℝ := fun k ↦ σ (φ k)
    let e : ℕ → E := fun k ↦ e₀ (φ k)
    let f : ℕ → F := fun k ↦ f₀ (φ k)
    have he : Orthonormal 𝕜 e := he₀.comp φ φ.injective
    have hf : Orthonormal 𝕜 f := hf₀.comp φ φ.injective
    have hhasSum_s : HasSum (fun k ↦ (s k : 𝕜) • rankOne 𝕜 (f k) (e k)) T :=
      (φ.hasSum_iff).mpr hsum
    have hpoint : ∀ x : E, Tendsto
        (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x) atTop (𝓝 (T x)) :=
      fun x ↦ (hhasSum_s.mapL (ContinuousLinearMap.apply 𝕜 F x)).tendsto_sum_nat
    have hsing : ∀ k, (T.singularValue k : ℝ) = s k :=
      ContinuousLinearMap.singularValue_eq_of_tendsto_pointwise_rankOne hφ_anti
        (fun k ↦ (hσ_pos _).le) he.2 (fun k ↦ (he.1 k).le) (fun k _ ↦ he.1 k)
        hf.2 (fun k ↦ (hf.1 k).le) (fun k _ ↦ hf.1 k) hpoint
    refine ⟨e, f, he.2, fun k ↦ (he.1 k).le, fun k _ ↦ he.1 k,
      hf.2, fun k ↦ (hf.1 k).le, fun k _ ↦ hf.1 k, ?_⟩
    simpa only [hsing] using hhasSum_s

/-- **Existence of an orthonormal `ℕ`-indexed Schmidt decomposition on infinite-dimensional
spaces.** If `E` is a complete infinite-dimensional Hilbert space, `F` is an infinite-dimensional
inner product space, and `T : E →L[𝕜] F` is compact, then there exist orthonormal sequences
`e : ℕ → E` and `f : ℕ → F` with
`HasSum (fun k ↦ ((T.singularValue k : ℝ) : 𝕜) • rankOne 𝕜 (f k) (e k)) T` in operator norm. -/
theorem IsCompactOperator.exists_orthonormal_schmidt_nat [CompleteSpace E]
    (hE : ¬ FiniteDimensional 𝕜 E) (hF : ¬ FiniteDimensional 𝕜 F)
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) :
    ∃ (e : ℕ → E) (f : ℕ → F), Orthonormal 𝕜 e ∧ Orthonormal 𝕜 f ∧
      HasSum (fun k ↦ ((T.singularValue k : ℝ) : 𝕜) • rankOne 𝕜 (f k) (e k)) T := by
  obtain ⟨e₀, f₀, he_orth, _, he_unit, hf_orth, _, hf_unit, hsum⟩ := hT.exists_schmidt_nat
  by_cases hpos : ∀ k, 0 < T.singularValue k
  · exact ⟨e₀, f₀, ⟨fun k ↦ he_unit k (hpos k), he_orth⟩,
      ⟨fun k ↦ hf_unit k (hpos k), hf_orth⟩, hsum⟩
  · push Not at hpos
    classical
    let m : ℕ := Nat.find hpos
    have hm_zero : T.singularValue m = 0 := le_antisymm (Nat.find_spec hpos) zero_le
    have hlt_pos : ∀ i : Fin m, 0 < T.singularValue i := fun i ↦
      lt_of_not_ge (Nat.find_min hpos i.isLt)
    have hge_zero : ∀ k, m ≤ k → T.singularValue k = 0 := fun k hk ↦
      le_antisymm ((T.antitone_singularValue hk).trans_eq hm_zero) zero_le
    have huE : Orthonormal 𝕜 (fun i : Fin m ↦ e₀ i) :=
      ⟨fun i ↦ he_unit i (hlt_pos i), fun i j hij ↦ he_orth (by simpa [Fin.ext_iff] using hij)⟩
    have huF : Orthonormal 𝕜 (fun i : Fin m ↦ f₀ i) :=
      ⟨fun i ↦ hf_unit i (hlt_pos i), fun i j hij ↦ hf_orth (by simpa [Fin.ext_iff] using hij)⟩
    obtain ⟨e, he, he_eq⟩ := huE.exists_nat_extension_of_not_finiteDimensional hE
    obtain ⟨f, hf, hf_eq⟩ := huF.exists_nat_extension_of_not_finiteDimensional hF
    refine ⟨e, f, he, hf, hsum.congr_fun fun k ↦ ?_⟩
    by_cases hkm : k < m
    · rw [he_eq ⟨k, hkm⟩, hf_eq ⟨k, hkm⟩]
    · simp [hge_zero k (not_lt.mp hkm)]

/-- **Structure characterization of compact operators on arbitrary Hilbert spaces.** A bounded
operator `T : E →L[𝕜] F` between Hilbert spaces is compact if and only if it admits a pointwise
convergent Schmidt series with antitone nonnegative weights tending to `0` and pairwise orthogonal
sequences of norms `≤ 1` and unit norm on positive weights. -/
theorem ContinuousLinearMap.isCompactOperator_iff_exists_schmidt_nat
    [CompleteSpace E] [CompleteSpace F] {T : E →L[𝕜] F} :
    IsCompactOperator T ↔
      ∃ (s : ℕ → ℝ) (e : ℕ → E) (f : ℕ → F),
        Antitone s ∧ (∀ k, 0 ≤ s k) ∧ Tendsto s atTop (𝓝 0) ∧
        (Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) ∧ (∀ k, ‖e k‖ ≤ 1) ∧
        (∀ k, 0 < s k → ‖e k‖ = 1) ∧
        (Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) ∧ (∀ k, ‖f k‖ ≤ 1) ∧
        (∀ k, 0 < s k → ‖f k‖ = 1) ∧
        ∀ x : E, Tendsto
          (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x)
          atTop (𝓝 (T x)) := by
  constructor
  · intro hT
    obtain ⟨e, f, he_orth, he_norm, he_unit, hf_orth, hf_norm, hf_unit, hsum⟩ :=
      hT.exists_schmidt_nat
    refine ⟨fun k ↦ (T.singularValue k : ℝ), e, f,
      fun _ _ h ↦ NNReal.coe_le_coe.mpr (T.antitone_singularValue h),
      fun _ ↦ NNReal.coe_nonneg _,
      by simpa using NNReal.tendsto_coe.mpr hT.tendsto_singularValue,
      he_orth, he_norm, fun k hk ↦ he_unit k (by exact_mod_cast hk),
      hf_orth, hf_norm, fun k hk ↦ hf_unit k (by exact_mod_cast hk),
      fun x ↦ (hsum.mapL (ContinuousLinearMap.apply 𝕜 F x)).tendsto_sum_nat⟩
  · rintro ⟨s, e, f, hs_anti, hs_nonneg, hs_zero, he_orth, he_norm, _,
      hf_orth, hf_norm, _, hpoint⟩
    exact ContinuousLinearMap.isCompactOperator_of_tendsto_pointwise_rankOne hs_anti hs_nonneg
      hs_zero he_orth he_norm hf_orth hf_norm hpoint

/-- **Structure characterization of compact operators on infinite-dimensional Hilbert spaces.**
When `E` and `F` are infinite-dimensional Hilbert spaces, a bounded operator `T : E →L[𝕜] F` is
compact if and only if it is the pointwise sum of a Schmidt series with antitone nonnegative
weights tending to `0` and orthonormal sequences `e : ℕ → E`, `f : ℕ → F`. -/
theorem ContinuousLinearMap.isCompactOperator_iff_exists_orthonormal_schmidt_nat
    [CompleteSpace E] [CompleteSpace F]
    (hE : ¬ FiniteDimensional 𝕜 E) (hF : ¬ FiniteDimensional 𝕜 F) {T : E →L[𝕜] F} :
    IsCompactOperator T ↔
      ∃ (s : ℕ → ℝ) (e : ℕ → E) (f : ℕ → F),
        Antitone s ∧ (∀ k, 0 ≤ s k) ∧ Tendsto s atTop (𝓝 0) ∧
        Orthonormal 𝕜 e ∧ Orthonormal 𝕜 f ∧
        ∀ x : E, Tendsto
          (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x)
          atTop (𝓝 (T x)) := by
  constructor
  · intro hT
    obtain ⟨e, f, he, hf, hsum⟩ := hT.exists_orthonormal_schmidt_nat hE hF
    refine ⟨fun k ↦ (T.singularValue k : ℝ), e, f,
      fun _ _ h ↦ NNReal.coe_le_coe.mpr (T.antitone_singularValue h),
      fun _ ↦ NNReal.coe_nonneg _,
      by simpa using NNReal.tendsto_coe.mpr hT.tendsto_singularValue,
      he, hf, fun x ↦ (hsum.mapL (ContinuousLinearMap.apply 𝕜 F x)).tendsto_sum_nat⟩
  · rintro ⟨s, e, f, hs_anti, hs_nonneg, hs_zero, he, hf, hpoint⟩
    exact ContinuousLinearMap.isCompactOperator_of_tendsto_pointwise_rankOne hs_anti hs_nonneg
      hs_zero he.2 (fun k ↦ (he.1 k).le) hf.2 (fun k ↦ (hf.1 k).le) hpoint

end SchmidtExistence
