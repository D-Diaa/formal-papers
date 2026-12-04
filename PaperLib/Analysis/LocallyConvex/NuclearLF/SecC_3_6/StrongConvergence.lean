/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_6.Schatten

import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_6.Schmidt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Schmidt Convergence, Finite-Rank Density, and Strong-to-Schatten Continuity

This module develops unconditional Schmidt convergence in the finite-exponent Schatten–von Neumann
Banach spaces $\mathcal{S}_p(E, F)$ ($1 \le p < \infty$), finite-rank approximation and density,
strong-to-Schatten convergence theorems (both for uniformly bounded operator nets and for strongly
convergent sequences via Banach–Steinhaus), orthogonal projection and Hilbert-sum resolutions of
the identity in $\mathcal{S}_p$, and trace-class ($p = 1$) continuity applications.

## Main declarations

All declarations live in namespace `TauCeti.OperatorIdealFamily`:

- **Schmidt convergence and finite-rank density:** `norm_schatten_sub_sum_rankOne_eq`,
  `hasSum_schattenRankOne_of_tendsto_pointwise`, `exists_schmidt_hasSum_schatten`,
  `exists_orthonormal_schmidt_hasSum_schatten`, `exists_sum_schattenRankOne_norm_sub_lt`,
  `exists_hasFiniteRange_norm_sub_lt`, `dense_setOf_hasFiniteRange_schatten`,
  `topologicalClosure_span_schattenRankOne_eq_top`.
- **Strong-to-Schatten convergence:** `tendsto_schattenCompLeftCLM_rankOne_of_tendsto_apply`,
  `tendsto_schattenCompLeftCLM_of_hasFiniteRange`,
  `tendsto_schattenCompRightCLM_rankOne_of_tendsto_adjoint_apply`,
  `tendsto_schattenCompRightCLM_of_hasFiniteRange`,
  `tendsto_schattenCompLeftCLM_of_eventually_norm_le`,
  `tendsto_schattenCompRightCLM_of_eventually_norm_le`,
  `tendsto_schattenCompLeft_compRight_of_eventually_norm_le`,
  `tendsto_schattenCompLeft_compRight_diag_of_eventually_norm_le`,
  `tendsto_schattenCompLeftCLM_of_tendsto_pointwise`,
  `tendsto_schattenCompRightCLM_of_tendsto_adjoint_pointwise`,
  `tendsto_schattenCompRightCLM_of_isSelfAdjoint_tendsto_pointwise`,
  `tendsto_schattenCompLeft_compRight_of_tendsto_pointwise`,
  `tendsto_schattenCompLeft_compRight_diag_of_tendsto_pointwise`,
  `tendsto_schattenCompLeft_compRight_of_isSelfAdjoint_tendsto_pointwise`,
  `tendsto_schattenCompLeftCLM_of_tendsto_pointwiseCLM`,
  `tendsto_schattenCompLeft_compRight_of_tendsto_pointwiseCLM`.
- **Projection and Hilbert-sum resolutions and trace continuity:**
  `hasSum_schattenCompLeftCLM_of_isStarProjection`,
  `tendsto_sum_schattenCompLeftCLM_of_isStarProjection`,
  `hasSum_schattenCompRightCLM_of_isStarProjection`,
  `tendsto_sum_schattenCompRightCLM_of_isStarProjection`,
  `tendsto_finset_sum_schattenCompLeft_compRight_of_isStarProjection`,
  `hasSum_schattenCompLeftCLM_of_isHilbertSum`, `hasSum_schattenCompRightCLM_of_isHilbertSum`,
  `tendsto_finset_sum_schattenCompLeft_compRight_of_isHilbertSum`,
  `hasSum_operatorTrace_comp_left_of_isStarProjection`,
  `hasSum_operatorTrace_sandwich_of_isStarProjection`,
  `hasSum_operatorTrace_compress_of_isHilbertSum`,
  `tendsto_operatorTrace_comp_right_of_isSelfAdjoint_tendsto_id`,
  `tendsto_operatorTrace_sandwich_of_isSelfAdjoint_tendsto_id`.
-/

public section

open Filter Finset Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace OperatorIdealFamily

/-! ### Unconditional Schmidt convergence and finite-rank density in `S_p(E, F)` -/

section SchmidtSchatten

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private theorem toContinuousLinearMap_finset_sum {ι : Type*} {p : ℝ} (hp : 1 ≤ p)
    (I : Finset ι) (g : ι → ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    (∑ k ∈ I, g k).toContinuousLinearMap = ∑ k ∈ I, (g k).toContinuousLinearMap := by
  simpa only [OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
    map_sum (OperatorGauge.Carrier.toContinuousLinearMapL _) g I

private theorem smul_schattenRankOne {p : ℝ} (hp : 1 ≤ p) (c : 𝕜) (v : F) (u : E) :
    c • schattenRankOne 𝕜 p hp v u = schattenRankOne 𝕜 p hp (c • v) u := by
  apply OperatorGauge.Carrier.ext
  rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, toContinuousLinearMap_schattenRankOne,
    toContinuousLinearMap_schattenRankOne]
  ext x
  simp only [smul_apply, rankOne_apply]
  exact smul_comm c ⟪u, x⟫_𝕜 v

omit [CompleteSpace E] [CompleteSpace F] in
private theorem hasFiniteRange_sum_rankOne {n : ℕ} (v : Fin n → F) (u : Fin n → E) :
    (∑ k : Fin n, rankOne 𝕜 (v k) (u k)).toLinearMap.HasFiniteRange := by
  have hle : LinearMap.range ((∑ k : Fin n, rankOne 𝕜 (v k) (u k) : E →L[𝕜] F) : E →ₗ[𝕜] F) ≤
      Submodule.span 𝕜 (Set.range v) := by
    rintro _ ⟨x, rfl⟩
    change (∑ k : Fin n, rankOne 𝕜 (v k) (u k)) x ∈ _
    rw [sum_apply]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    simp only [rankOne_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range v)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  exact Module.Finite.iff_fg.mp <|
    FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private theorem exists_eq_sum_schattenRankOne_of_hasFiniteRange {p : ℝ} (hp : 1 ≤ p)
    {A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier}
    (hA : A.toContinuousLinearMap.toLinearMap.HasFiniteRange) :
    ∃ (n : ℕ) (v : Fin n → F) (u : Fin n → E),
      A = ∑ k : Fin n, schattenRankOne 𝕜 p hp (v k) (u k) := by
  obtain ⟨n, v, u, hdecomp⟩ := ContinuousLinearMap.eq_sum_rankOne_of_hasFiniteRange hA
  refine ⟨n, v, u, OperatorGauge.Carrier.ext ?_⟩
  simp only [toContinuousLinearMap_finset_sum, toContinuousLinearMap_schattenRankOne]
  exact hdecomp

/-- **Exact Schatten tail norm of a Schmidt series.** If an operator `A` in `S_p(E, F)` admits a
pointwise Schmidt series with antitone nonnegative weights `s` and pairwise orthogonal families
`e, f` of norms at most `1` and unit norm whenever `0 < s k`, then the `N`-th remainder has
Schatten `p` norm `(∑' n, s (N + n) ^ p) ^ (1 / p)`. -/
theorem norm_schatten_sub_sum_rankOne_eq {p : ℝ} (hp : 1 ≤ p)
    {A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier}
    {s : ℕ → ℝ} {e : ℕ → E} {f : ℕ → F}
    (hs_anti : Antitone s) (hs_nonneg : ∀ k, 0 ≤ s k)
    (he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) (he_norm : ∀ k, ‖e k‖ ≤ 1)
    (he_unit : ∀ k, 0 < s k → ‖e k‖ = 1)
    (hf_orth : Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) (hf_norm : ∀ k, ‖f k‖ ≤ 1)
    (hf_unit : ∀ k, 0 < s k → ‖f k‖ = 1)
    (hpoint : ∀ x : E, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x)
      atTop (𝓝 (A.toContinuousLinearMap x)))
    (N : ℕ) :
    ‖A - ∑ k ∈ Finset.range N, (s k : 𝕜) • schattenRankOne 𝕜 p hp (f k) (e k)‖ =
      (∑' n, s (N + n) ^ p) ^ (1 / p) := by
  rw [norm_schatten_carrier_eq]
  have hcoe :
      (A - ∑ k ∈ Finset.range N,
          (s k : 𝕜) • schattenRankOne 𝕜 p hp (f k) (e k)).toContinuousLinearMap =
        A.toContinuousLinearMap - ∑ k ∈ Finset.range N, (s k : 𝕜) • rankOne 𝕜 (f k) (e k) := by
    simp only [OperatorGauge.Carrier.toContinuousLinearMap_sub, toContinuousLinearMap_finset_sum,
      OperatorGauge.Carrier.toContinuousLinearMap_smul, toContinuousLinearMap_schattenRankOne]
  rw [hcoe]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [ContinuousLinearMap.singularValue_sub_sum_rankOne_of_tendsto_pointwise hs_anti hs_nonneg
    he_orth he_norm he_unit hf_orth hf_norm hf_unit hpoint N n]

/-- **Unconditional Schmidt convergence in `S_p(E, F)`.** If a pointwise Schmidt series with
antitone nonnegative `p`-summable weights converges pointwise to `A`, then it converges
unconditionally to `A` in the Schatten `p` norm. -/
theorem hasSum_schattenRankOne_of_tendsto_pointwise {p : ℝ} (hp : 1 ≤ p)
    {A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier}
    {s : ℕ → ℝ} {e : ℕ → E} {f : ℕ → F}
    (hs_anti : Antitone s) (hs_nonneg : ∀ k, 0 ≤ s k)
    (hs_sum : Summable fun k ↦ s k ^ p)
    (he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) (he_norm : ∀ k, ‖e k‖ ≤ 1)
    (hf_orth : Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) (hf_norm : ∀ k, ‖f k‖ ≤ 1)
    (hpoint : ∀ x : E, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ((s k : 𝕜) • rankOne 𝕜 (f k) (e k)) x)
      atTop (𝓝 (A.toContinuousLinearMap x))) :
    HasSum (fun k ↦ (s k : 𝕜) • schattenRankOne 𝕜 p hp (f k) (e k)) A := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have htail_zero : Tendsto (fun N ↦ ∑' n, s (N + n) ^ p) atTop (𝓝 0) := by
    have hsub := tendsto_const_nhds (x := ∑' k, s k ^ p) |>.sub hs_sum.hasSum.tendsto_sum_nat
    rw [sub_self] at hsub
    refine hsub.congr fun N ↦ ?_
    have hadd := hs_sum.sum_add_tsum_nat_add N
    have hcomm : (∑' n, s (n + N) ^ p) = ∑' n, s (N + n) ^ p :=
      tsum_congr fun n ↦ by rw [Nat.add_comm]
    linarith
  have htail_rpow : Tendsto (fun N ↦ (∑' n, s (N + n) ^ p) ^ (1 / p)) atTop (𝓝 0) := by
    have hcomp :=
      (Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).tendsto 0 |>.comp htail_zero
    rw [Real.zero_rpow (one_div_pos.mpr hp0).ne'] at hcomp
    exact hcomp
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_rpow) ε hε
  refine ⟨Finset.range N, fun I hNI ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  set R : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier :=
    A - ∑ k ∈ I, (s k : 𝕜) • schattenRankOne 𝕜 p hp (f k) (e k)
  have hRcoe : R.toContinuousLinearMap =
      A.toContinuousLinearMap - ∑ k ∈ I, (s k : 𝕜) • rankOne 𝕜 (f k) (e k) := by
    simp only [R, OperatorGauge.Carrier.toContinuousLinearMap_sub, toContinuousLinearMap_finset_sum,
      OperatorGauge.Carrier.toContinuousLinearMap_smul, toContinuousLinearMap_schattenRankOne]
  have hRsum : Summable fun n ↦ (R.toContinuousLinearMap.singularValue n : ℝ) ^ p := by
    simpa only [NNReal.coe_rpow] using
      NNReal.summable_coe.mpr ((mem_finiteSubmodule_schatten_iff p hp _).mp R.mem_finiteSubmodule)
  have hshift_sum : Summable fun n ↦ s (N + n) ^ p := by
    simpa only [add_comm] using (summable_nat_add_iff (f := fun k ↦ s k ^ p) N).mpr hs_sum
  have htsum_le :
      (∑' n, (R.toContinuousLinearMap.singularValue n : ℝ) ^ p) ≤ ∑' n, s (N + n) ^ p := by
    refine hRsum.tsum_le_tsum (fun n ↦ ?_) hshift_sum
    have hsing := ContinuousLinearMap.singularValue_sub_finset_sum_rankOne_le_of_tendsto_pointwise
      hs_anti hs_nonneg he_orth he_norm hf_orth hf_norm hpoint hNI n
    rw [← hRcoe] at hsing
    exact Real.rpow_le_rpow (NNReal.coe_nonneg _) hsing hp0.le
  have hnorm_le : ‖R‖ ≤ (∑' n, s (N + n) ^ p) ^ (1 / p) := by
    rw [norm_schatten_carrier_eq]
    exact Real.rpow_le_rpow
      (tsum_nonneg fun _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) p)
      htsum_le (one_div_nonneg.mpr hp0.le)
  have htail_lt : (∑' n, s (N + n) ^ p) ^ (1 / p) < ε := by
    have h := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg
      (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (hs_nonneg _) p) _)] at h
  exact hnorm_le.trans_lt htail_lt

/-- **Existence of an unconditionally convergent Schmidt series in `S_p(E, F)`.** Every operator
`A` in `S_p(E, F)` admits pairwise orthogonal sequences `e : ℕ → E`, `f : ℕ → F` of norms `≤ 1`
and unit norm on positive singular values whose Schmidt series converges unconditionally to `A`
in the Schatten `p` norm. -/
theorem exists_schmidt_hasSum_schatten {p : ℝ} (hp : 1 ≤ p)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    ∃ (e : ℕ → E) (f : ℕ → F),
      (Pairwise fun i j ↦ ⟪e i, e j⟫_𝕜 = 0) ∧ (∀ k, ‖e k‖ ≤ 1) ∧
      (∀ k, 0 < A.toContinuousLinearMap.singularValue k → ‖e k‖ = 1) ∧
      (Pairwise fun i j ↦ ⟪f i, f j⟫_𝕜 = 0) ∧ (∀ k, ‖f k‖ ≤ 1) ∧
      (∀ k, 0 < A.toContinuousLinearMap.singularValue k → ‖f k‖ = 1) ∧
      HasSum
        (fun k ↦ ((A.toContinuousLinearMap.singularValue k : ℝ) : 𝕜) •
          schattenRankOne 𝕜 p hp (f k) (e k)) A := by
  obtain ⟨e, f, he_orth, he_norm, he_unit, hf_orth, hf_norm, hf_unit, hsum⟩ :=
    (isCompactOperator_of_mem_schatten hp A.mem_finiteSubmodule).exists_schmidt_nat
  have hs_sum : Summable fun k ↦ (A.toContinuousLinearMap.singularValue k : ℝ) ^ p := by
    simpa only [NNReal.coe_rpow] using
      NNReal.summable_coe.mpr ((mem_finiteSubmodule_schatten_iff p hp _).mp A.mem_finiteSubmodule)
  exact ⟨e, f, he_orth, he_norm, he_unit, hf_orth, hf_norm, hf_unit,
    hasSum_schattenRankOne_of_tendsto_pointwise hp
      (fun _ _ h ↦ NNReal.coe_le_coe.mpr (A.toContinuousLinearMap.antitone_singularValue h))
      (fun _ ↦ NNReal.coe_nonneg _) hs_sum he_orth he_norm hf_orth hf_norm
      (fun x ↦ (hsum.mapL (ContinuousLinearMap.apply 𝕜 F x)).tendsto_sum_nat)⟩

/-- **Orthonormal Schmidt series in `S_p(E, F)` on infinite-dimensional spaces.** When `E` and `F`
are infinite-dimensional Hilbert spaces, every `A` in `S_p(E, F)` has an unconditionally
convergent Schmidt series with orthonormal sequences `e : ℕ → E` and `f : ℕ → F`. -/
theorem exists_orthonormal_schmidt_hasSum_schatten {p : ℝ} (hp : 1 ≤ p)
    (hE : ¬ FiniteDimensional 𝕜 E) (hF : ¬ FiniteDimensional 𝕜 F)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    ∃ (e : ℕ → E) (f : ℕ → F), Orthonormal 𝕜 e ∧ Orthonormal 𝕜 f ∧
      HasSum
        (fun k ↦ ((A.toContinuousLinearMap.singularValue k : ℝ) : 𝕜) •
          schattenRankOne 𝕜 p hp (f k) (e k)) A := by
  obtain ⟨e, f, he, hf, hsum⟩ :=
    (isCompactOperator_of_mem_schatten hp A.mem_finiteSubmodule).exists_orthonormal_schmidt_nat
      hE hF
  have hs_sum : Summable fun k ↦ (A.toContinuousLinearMap.singularValue k : ℝ) ^ p := by
    simpa only [NNReal.coe_rpow] using
      NNReal.summable_coe.mpr ((mem_finiteSubmodule_schatten_iff p hp _).mp A.mem_finiteSubmodule)
  exact ⟨e, f, he, hf,
    hasSum_schattenRankOne_of_tendsto_pointwise hp
      (fun _ _ h ↦ NNReal.coe_le_coe.mpr (A.toContinuousLinearMap.antitone_singularValue h))
      (fun _ ↦ NNReal.coe_nonneg _) hs_sum he.2 (fun k ↦ (he.1 k).le) hf.2 (fun k ↦ (hf.1 k).le)
      (fun x ↦ (hsum.mapL (ContinuousLinearMap.apply 𝕜 F x)).tendsto_sum_nat)⟩

/-- **Rank-one approximation in `S_p(E, F)`.** Every operator in `S_p(E, F)` is arbitrarily close
in Schatten `p` norm to a finite sum of rank-one operators. -/
theorem exists_sum_schattenRankOne_norm_sub_lt {p : ℝ} (hp : 1 ≤ p)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (v : Fin N → F) (u : Fin N → E),
      ‖A - ∑ k : Fin N, schattenRankOne 𝕜 p hp (v k) (u k)‖ < ε := by
  obtain ⟨e, f, -, -, -, -, -, -, hsum⟩ := exists_schmidt_hasSum_schatten hp A
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum.tendsto_sum_nat) ε hε
  refine ⟨N, fun k ↦ ((A.toContinuousLinearMap.singularValue k : ℝ) : 𝕜) • f k,
    fun k ↦ e k, ?_⟩
  have hlt := hN N le_rfl
  rw [dist_eq_norm, norm_sub_rev] at hlt
  have hsum_eq :
      ∑ k : Fin N, schattenRankOne 𝕜 p hp
          (((A.toContinuousLinearMap.singularValue k : ℝ) : 𝕜) • f k) (e k) =
        ∑ k ∈ Finset.range N, ((A.toContinuousLinearMap.singularValue k : ℝ) : 𝕜) •
          schattenRankOne 𝕜 p hp (f k) (e k) := by
    rw [Fin.sum_univ_eq_sum_range (f := fun k ↦ schattenRankOne 𝕜 p hp
      (((A.toContinuousLinearMap.singularValue k : ℝ) : 𝕜) • f k) (e k))]
    exact Finset.sum_congr rfl fun k _ ↦ (smul_schattenRankOne hp _ _ _).symm
  rwa [hsum_eq]

/-- **Finite-rank approximation in `S_p(E, F)`.** Every operator in `S_p(E, F)` is arbitrarily
close in Schatten `p` norm to a finite-rank operator in `S_p(E, F)`. -/
theorem exists_hasFiniteRange_norm_sub_lt {p : ℝ} (hp : 1 ≤ p)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier,
      A₀.toContinuousLinearMap.toLinearMap.HasFiniteRange ∧ ‖A - A₀‖ < ε := by
  obtain ⟨N, v, u, hlt⟩ := exists_sum_schattenRankOne_norm_sub_lt hp A hε
  refine ⟨∑ k : Fin N, schattenRankOne 𝕜 p hp (v k) (u k), ?_, hlt⟩
  simp only [toContinuousLinearMap_finset_sum, toContinuousLinearMap_schattenRankOne]
  exact hasFiniteRange_sum_rankOne v u

/-- **Density of finite-rank operators in `S_p(E, F)`.** The set of finite-rank operators is
dense in the Schatten `p` Banach space (`1 ≤ p < ∞`). -/
theorem dense_setOf_hasFiniteRange_schatten {p : ℝ} (hp : 1 ≤ p) :
    Dense {A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier |
      A.toContinuousLinearMap.toLinearMap.HasFiniteRange} := by
  rw [Metric.dense_iff]
  intro A ε hε
  obtain ⟨A₀, hA₀, hlt⟩ := exists_hasFiniteRange_norm_sub_lt hp A hε
  exact ⟨A₀, by rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev], hA₀⟩

/-- **Topological generation of `S_p(E, F)` by rank-one operators.** The closed linear span of
rank-one operators equals the entire Schatten `p` Banach space. -/
theorem topologicalClosure_span_schattenRankOne_eq_top {p : ℝ} (hp : 1 ≤ p) :
    (Submodule.span 𝕜
      {T : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier |
        ∃ (v : F) (u : E), T = schattenRankOne 𝕜 p hp v u}).topologicalClosure = ⊤ := by
  refine eq_top_iff.mpr fun A _ ↦ ?_
  change A ∈ closure
    ((Submodule.span 𝕜 {T : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier |
      ∃ (v : F) (u : E), T = schattenRankOne 𝕜 p hp v u} : Set _))
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, v, u, hlt⟩ := exists_sum_schattenRankOne_norm_sub_lt hp A hε
  refine ⟨∑ k : Fin N, schattenRankOne 𝕜 p hp (v k) (u k), ?_, by rwa [dist_eq_norm]⟩
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨v k, u k, rfl⟩

end SchmidtSchatten

/-! ### Strong-to-Schatten convergence (left, right via adjoints, and two-sided) -/

section StrongToSchatten

universe u v w z₁ z₂

variable {𝕜 : Type u} [RCLike 𝕜]
  {D : Type z₁} [NormedAddCommGroup D] [InnerProductSpace 𝕜 D] [CompleteSpace D]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {G : Type z₂} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- Strong convergence on the left upgrades to Schatten `p` norm convergence on any rank-one
operator without a uniform norm bound. -/
theorem tendsto_schattenCompLeftCLM_rankOne_of_tendsto_apply {ι : Type*} {l : Filter ι}
    {p : ℝ} (hp : 1 ≤ p) {C : ι → F →L[𝕜] G} {C₀ : F →L[𝕜] G} {v : F} {u : E}
    (hC : Tendsto (fun j ↦ C j v) l (𝓝 (C₀ v))) :
    Tendsto (fun j ↦ schattenCompLeftCLM p hp (C j) (schattenRankOne 𝕜 p hp v u)) l
      (𝓝 (schattenCompLeftCLM p hp C₀ (schattenRankOne 𝕜 p hp v u))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm :
      (fun j ↦ ‖schattenCompLeftCLM p hp (C j) (schattenRankOne 𝕜 p hp v u) -
          schattenCompLeftCLM p hp C₀ (schattenRankOne 𝕜 p hp v u)‖) =
        fun j ↦ ‖C j v - C₀ v‖ * ‖u‖ := by
    ext j
    rw [← schattenCompLeftCLM_sub, schattenCompLeftCLM_rankOne, norm_schattenRankOne, sub_apply]
  rw [hnorm]
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hC).mul_const ‖u‖

/-- Strong convergence on the left upgrades to Schatten `p` norm convergence on every finite-rank
operator without a uniform norm bound. -/
theorem tendsto_schattenCompLeftCLM_of_hasFiniteRange {ι : Type*} {l : Filter ι}
    {p : ℝ} (hp : 1 ≤ p) {C : ι → F →L[𝕜] G} {C₀ : F →L[𝕜] G}
    (hC : ∀ y : F, Tendsto (fun j ↦ C j y) l (𝓝 (C₀ y)))
    {A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier}
    (hA : A.toContinuousLinearMap.toLinearMap.HasFiniteRange) :
    Tendsto (fun j ↦ schattenCompLeftCLM p hp (C j) A) l
      (𝓝 (schattenCompLeftCLM p hp C₀ A)) := by
  obtain ⟨n, v, u, rfl⟩ := exists_eq_sum_schattenRankOne_of_hasFiniteRange hp hA
  simp_rw [map_sum]
  exact tendsto_finsetSum _ fun k _ ↦
    tendsto_schattenCompLeftCLM_rankOne_of_tendsto_apply hp (hC (v k))

/-- Strong convergence of adjoints on the right upgrades to Schatten `p` norm convergence on any
rank-one operator without a uniform norm bound. -/
theorem tendsto_schattenCompRightCLM_rankOne_of_tendsto_adjoint_apply {κ : Type*} {m : Filter κ}
    {p : ℝ} (hp : 1 ≤ p) {B : κ → D →L[𝕜] E} {B₀ : D →L[𝕜] E} {v : F} {u : E}
    (hB : Tendsto (fun k ↦ ContinuousLinearMap.adjoint (B k) u) m
      (𝓝 (ContinuousLinearMap.adjoint B₀ u))) :
    Tendsto (fun k ↦ schattenCompRightCLM p hp (B k) (schattenRankOne 𝕜 p hp v u)) m
      (𝓝 (schattenCompRightCLM p hp B₀ (schattenRankOne 𝕜 p hp v u))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm :
      (fun k ↦ ‖schattenCompRightCLM p hp (B k) (schattenRankOne 𝕜 p hp v u) -
          schattenCompRightCLM p hp B₀ (schattenRankOne 𝕜 p hp v u)‖) =
        fun k ↦ ‖v‖ * ‖ContinuousLinearMap.adjoint (B k) u - ContinuousLinearMap.adjoint B₀ u‖ := by
    ext k
    rw [← schattenCompRightCLM_sub, schattenCompRightCLM_rankOne, norm_schattenRankOne,
      map_sub, sub_apply]
  rw [hnorm]
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hB).const_mul ‖v‖

/-- Strong convergence of adjoints on the right upgrades to Schatten `p` norm convergence on every
finite-rank operator without a uniform norm bound. -/
theorem tendsto_schattenCompRightCLM_of_hasFiniteRange {κ : Type*} {m : Filter κ}
    {p : ℝ} (hp : 1 ≤ p) {B : κ → D →L[𝕜] E} {B₀ : D →L[𝕜] E}
    (hB : ∀ u : E, Tendsto (fun k ↦ ContinuousLinearMap.adjoint (B k) u) m
      (𝓝 (ContinuousLinearMap.adjoint B₀ u)))
    {A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier}
    (hA : A.toContinuousLinearMap.toLinearMap.HasFiniteRange) :
    Tendsto (fun k ↦ schattenCompRightCLM p hp (B k) A) m
      (𝓝 (schattenCompRightCLM p hp B₀ A)) := by
  obtain ⟨n, v, u, rfl⟩ := exists_eq_sum_schattenRankOne_of_hasFiniteRange hp hA
  simp_rw [map_sum]
  exact tendsto_finsetSum _ fun k _ ↦
    tendsto_schattenCompRightCLM_rankOne_of_tendsto_adjoint_apply hp (hB (u k))

/-- **Left strong-to-Schatten convergence for uniformly bounded nets.** If `C j → C₀` strongly
along a filter `l` and `‖C j‖ ≤ M` eventually along `l`, then `C j ∘L A → C₀ ∘L A` in the
Schatten `p` norm for every `A` in `S_p(E, F)`. -/
theorem tendsto_schattenCompLeftCLM_of_eventually_norm_le {ι : Type*} {l : Filter ι}
    {p : ℝ} (hp : 1 ≤ p) {C : ι → F →L[𝕜] G} {C₀ : F →L[𝕜] G} {M : ℝ}
    (hC : ∀ y : F, Tendsto (fun j ↦ C j y) l (𝓝 (C₀ y)))
    (hM : ∀ᶠ j in l, ‖C j‖ ≤ M)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    Tendsto (fun j ↦ schattenCompLeftCLM p hp (C j) A) l
      (𝓝 (schattenCompLeftCLM p hp C₀ A)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K : ℝ := max M 0 + ‖C₀‖ + 1
  have hK : 0 < K := by positivity
  obtain ⟨A₀, hA₀_fin, hA₀_lt⟩ :=
    exists_hasFiniteRange_norm_sub_lt hp A (ε := ε / (2 * K)) (by positivity)
  have hfin_lim := Metric.tendsto_nhds.mp
    (tendsto_schattenCompLeftCLM_of_hasFiniteRange hp hC hA₀_fin) (ε / 2) (half_pos hε)
  filter_upwards [hM, hfin_lim] with j hjM hjfin
  rw [dist_eq_norm] at hjfin ⊢
  have hsplit :
      schattenCompLeftCLM p hp (C j) A - schattenCompLeftCLM p hp C₀ A =
        schattenCompLeftCLM p hp (C j - C₀) (A - A₀) +
          (schattenCompLeftCLM p hp (C j) A₀ - schattenCompLeftCLM p hp C₀ A₀) := by
    rw [schattenCompLeftCLM_sub, map_sub, map_sub]; abel
  have hCdiff : ‖C j - C₀‖ ≤ K := by
    linarith [norm_sub_le (C j) C₀, hjM.trans (le_max_left M 0)]
  have htail : ‖schattenCompLeftCLM p hp (C j - C₀) (A - A₀)‖ < ε / 2 :=
    ((norm_schattenCompLeftCLM_apply_le p hp _ _).trans
      (mul_le_mul_of_nonneg_right hCdiff (norm_nonneg _))).trans_lt <| by
      calc K * ‖A - A₀‖ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hA₀_lt hK
        _ = ε / 2 := by field_simp [hK.ne']
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Right strong-to-Schatten convergence for uniformly bounded nets.** If `(B k)† → B₀†`
strongly along a filter `m` and `‖B k‖ ≤ M` eventually along `m`, then `A ∘L B k → A ∘L B₀` in
the Schatten `p` norm for every `A` in `S_p(E, F)`. -/
theorem tendsto_schattenCompRightCLM_of_eventually_norm_le {κ : Type*} {m : Filter κ}
    {p : ℝ} (hp : 1 ≤ p) {B : κ → D →L[𝕜] E} {B₀ : D →L[𝕜] E} {M : ℝ}
    (hB : ∀ u : E, Tendsto (fun k ↦ ContinuousLinearMap.adjoint (B k) u) m
      (𝓝 (ContinuousLinearMap.adjoint B₀ u)))
    (hM : ∀ᶠ k in m, ‖B k‖ ≤ M)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    Tendsto (fun k ↦ schattenCompRightCLM p hp (B k) A) m
      (𝓝 (schattenCompRightCLM p hp B₀ A)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K : ℝ := max M 0 + ‖B₀‖ + 1
  have hK : 0 < K := by positivity
  obtain ⟨A₀, hA₀_fin, hA₀_lt⟩ :=
    exists_hasFiniteRange_norm_sub_lt hp A (ε := ε / (2 * K)) (by positivity)
  have hfin_lim := Metric.tendsto_nhds.mp
    (tendsto_schattenCompRightCLM_of_hasFiniteRange hp hB hA₀_fin) (ε / 2) (half_pos hε)
  filter_upwards [hM, hfin_lim] with k hkM hkfin
  rw [dist_eq_norm] at hkfin ⊢
  have hsplit :
      schattenCompRightCLM p hp (B k) A - schattenCompRightCLM p hp B₀ A =
        schattenCompRightCLM p hp (B k - B₀) (A - A₀) +
          (schattenCompRightCLM p hp (B k) A₀ - schattenCompRightCLM p hp B₀ A₀) := by
    rw [schattenCompRightCLM_sub, map_sub, map_sub]; abel
  have hBdiff : ‖B k - B₀‖ ≤ K := by
    linarith [norm_sub_le (B k) B₀, hkM.trans (le_max_left M 0)]
  have htail : ‖schattenCompRightCLM p hp (B k - B₀) (A - A₀)‖ < ε / 2 :=
    ((norm_schattenCompRightCLM_apply_le p hp _ _).trans
      (mul_le_mul_of_nonneg_left hBdiff (norm_nonneg _))).trans_lt <| by
      calc ‖A - A₀‖ * K < (ε / (2 * K)) * K := mul_lt_mul_of_pos_right hA₀_lt hK
        _ = ε / 2 := by field_simp [hK.ne']
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Joint two-sided strong-to-Schatten convergence for uniformly bounded nets.** If `C j → C₀`
strongly along `l` with eventual norm bound, and `(B k)† → B₀†` strongly along `m` with eventual
norm bound, then `C j ∘L A ∘L B k → C₀ ∘L A ∘L B₀` in `S_p` along `l ×ˢ m`. -/
theorem tendsto_schattenCompLeft_compRight_of_eventually_norm_le
    {ι κ : Type*} {l : Filter ι} {m : Filter κ} {p : ℝ} (hp : 1 ≤ p)
    {C : ι → F →L[𝕜] G} {C₀ : F →L[𝕜] G} {MC : ℝ}
    {B : κ → D →L[𝕜] E} {B₀ : D →L[𝕜] E} {MB : ℝ}
    (hC : ∀ y : F, Tendsto (fun j ↦ C j y) l (𝓝 (C₀ y)))
    (hMC : ∀ᶠ j in l, ‖C j‖ ≤ MC)
    (hB : ∀ u : E, Tendsto (fun k ↦ ContinuousLinearMap.adjoint (B k) u) m
      (𝓝 (ContinuousLinearMap.adjoint B₀ u)))
    (hMB : ∀ᶠ k in m, ‖B k‖ ≤ MB)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    Tendsto
      (fun q : ι × κ ↦ schattenCompLeftCLM p hp (C q.1) (schattenCompRightCLM p hp (B q.2) A))
      (l ×ˢ m) (𝓝 (schattenCompLeftCLM p hp C₀ (schattenCompRightCLM p hp B₀ A))) := by
  have hR := tendsto_schattenCompRightCLM_of_eventually_norm_le hp hB hMB A
  have hL := tendsto_schattenCompLeftCLM_of_eventually_norm_le hp hC hMC
    (schattenCompRightCLM p hp B₀ A)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K : ℝ := max MC 0 + 1
  have hK : 0 < K := by positivity
  have hR_ev : ∀ᶠ q : ι × κ in l ×ˢ m,
      dist (schattenCompRightCLM p hp (B q.2) A) (schattenCompRightCLM p hp B₀ A) < ε / (2 * K) :=
    tendsto_snd.eventually (Metric.tendsto_nhds.mp hR (ε / (2 * K)) (by positivity))
  have hL_ev : ∀ᶠ q : ι × κ in l ×ˢ m,
      dist (schattenCompLeftCLM p hp (C q.1) (schattenCompRightCLM p hp B₀ A))
        (schattenCompLeftCLM p hp C₀ (schattenCompRightCLM p hp B₀ A)) < ε / 2 :=
    tendsto_fst.eventually (Metric.tendsto_nhds.mp hL (ε / 2) (half_pos hε))
  have hMC_ev : ∀ᶠ q : ι × κ in l ×ˢ m, ‖C q.1‖ ≤ MC := tendsto_fst.eventually hMC
  filter_upwards [hMC_ev, hR_ev, hL_ev] with q hqC hqR hqL
  rw [dist_eq_norm] at hqR hqL ⊢
  have hsplit :
      schattenCompLeftCLM p hp (C q.1) (schattenCompRightCLM p hp (B q.2) A) -
          schattenCompLeftCLM p hp C₀ (schattenCompRightCLM p hp B₀ A) =
        schattenCompLeftCLM p hp (C q.1)
          (schattenCompRightCLM p hp (B q.2) A - schattenCompRightCLM p hp B₀ A) +
        (schattenCompLeftCLM p hp (C q.1) (schattenCompRightCLM p hp B₀ A) -
          schattenCompLeftCLM p hp C₀ (schattenCompRightCLM p hp B₀ A)) := by
    rw [map_sub]; abel
  have hCbound : ‖C q.1‖ ≤ K := by linarith [hqC.trans (le_max_left MC 0)]
  have hfirst :
      ‖schattenCompLeftCLM p hp (C q.1)
          (schattenCompRightCLM p hp (B q.2) A - schattenCompRightCLM p hp B₀ A)‖ < ε / 2 :=
    ((norm_schattenCompLeftCLM_apply_le p hp _ _).trans
      (mul_le_mul_of_nonneg_right hCbound (norm_nonneg _))).trans_lt <| by
      calc K * ‖schattenCompRightCLM p hp (B q.2) A - schattenCompRightCLM p hp B₀ A‖
            < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hqR hK
        _ = ε / 2 := by field_simp [hK.ne']
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Diagonal two-sided strong-to-Schatten convergence for uniformly bounded nets.** -/
theorem tendsto_schattenCompLeft_compRight_diag_of_eventually_norm_le
    {ι : Type*} {l : Filter ι} {p : ℝ} (hp : 1 ≤ p)
    {C : ι → F →L[𝕜] G} {C₀ : F →L[𝕜] G} {MC : ℝ}
    {B : ι → D →L[𝕜] E} {B₀ : D →L[𝕜] E} {MB : ℝ}
    (hC : ∀ y : F, Tendsto (fun j ↦ C j y) l (𝓝 (C₀ y)))
    (hMC : ∀ᶠ j in l, ‖C j‖ ≤ MC)
    (hB : ∀ u : E, Tendsto (fun j ↦ ContinuousLinearMap.adjoint (B j) u) l
      (𝓝 (ContinuousLinearMap.adjoint B₀ u)))
    (hMB : ∀ᶠ j in l, ‖B j‖ ≤ MB)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    Tendsto (fun j ↦ schattenCompLeftCLM p hp (C j) (schattenCompRightCLM p hp (B j) A)) l
      (𝓝 (schattenCompLeftCLM p hp C₀ (schattenCompRightCLM p hp B₀ A))) :=
  (tendsto_schattenCompLeft_compRight_of_eventually_norm_le hp hC hMC hB hMB A).comp
    (tendsto_id.prodMk tendsto_id)

/-- **Sequential left strong-to-Schatten convergence.** For any strongly convergent sequence
`C : ℕ → F →L[𝕜] G` with limit `C₀` (no explicit norm bound needed, by Banach–Steinhaus),
`C j ∘L A → C₀ ∘L A` in `S_p`. -/
theorem tendsto_schattenCompLeftCLM_of_tendsto_pointwise {p : ℝ} (hp : 1 ≤ p)
    {C : ℕ → F →L[𝕜] G} {C₀ : F →L[𝕜] G}
    (hC : ∀ y : F, Tendsto (fun j ↦ C j y) atTop (𝓝 (C₀ y)))
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    Tendsto (fun j ↦ schattenCompLeftCLM p hp (C j) A) atTop
      (𝓝 (schattenCompLeftCLM p hp C₀ A)) := by
  obtain ⟨M, hM⟩ := ContinuousLinearMap.exists_norm_le_of_tendsto_pointwise hC
  exact tendsto_schattenCompLeftCLM_of_eventually_norm_le hp hC (Eventually.of_forall hM) A

/-- **Sequential right strong-to-Schatten convergence.** If `(B k)† → B₀†` strongly as a
sequence (no explicit norm bound needed, by Banach–Steinhaus and `‖B k‖ = ‖(B k)†‖`), then
`A ∘L B k → A ∘L B₀` in `S_p`. -/
theorem tendsto_schattenCompRightCLM_of_tendsto_adjoint_pointwise {p : ℝ} (hp : 1 ≤ p)
    {B : ℕ → D →L[𝕜] E} {B₀ : D →L[𝕜] E}
    (hB : ∀ u : E, Tendsto (fun k ↦ ContinuousLinearMap.adjoint (B k) u) atTop
      (𝓝 (ContinuousLinearMap.adjoint B₀ u)))
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    Tendsto (fun k ↦ schattenCompRightCLM p hp (B k) A) atTop
      (𝓝 (schattenCompRightCLM p hp B₀ A)) := by
  obtain ⟨M, hM⟩ := ContinuousLinearMap.exists_norm_le_of_tendsto_pointwise hB
  have hM' : ∀ k, ‖B k‖ ≤ M := fun k ↦ by simpa only [LinearIsometryEquiv.norm_map] using hM k
  exact tendsto_schattenCompRightCLM_of_eventually_norm_le hp hB (Eventually.of_forall hM') A

/-- **Sequential right strong-to-Schatten convergence for self-adjoint operators.** For a
strongly convergent sequence of self-adjoint operators `B k → B₀` on `E`, `A ∘L B k → A ∘L B₀`
in `S_p`. -/
theorem tendsto_schattenCompRightCLM_of_isSelfAdjoint_tendsto_pointwise {p : ℝ} (hp : 1 ≤ p)
    {B : ℕ → E →L[𝕜] E} {B₀ : E →L[𝕜] E}
    (hBsa : ∀ k, IsSelfAdjoint (B k)) (hB₀sa : IsSelfAdjoint B₀)
    (hB : ∀ u : E, Tendsto (fun k ↦ B k u) atTop (𝓝 (B₀ u)))
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    Tendsto (fun k ↦ schattenCompRightCLM p hp (B k) A) atTop
      (𝓝 (schattenCompRightCLM p hp B₀ A)) := by
  refine tendsto_schattenCompRightCLM_of_tendsto_adjoint_pointwise hp (fun u ↦ ?_) A
  rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp hB₀sa]
  simpa only [fun k ↦ ContinuousLinearMap.isSelfAdjoint_iff'.mp (hBsa k)] using hB u

/-- **Sequential joint two-sided strong-to-Schatten convergence.** If `C j → C₀` strongly and
`(B k)† → B₀†` strongly, then `C j ∘L A ∘L B k → C₀ ∘L A ∘L B₀` in `S_p` along
`atTop ×ˢ atTop`. -/
theorem tendsto_schattenCompLeft_compRight_of_tendsto_pointwise {p : ℝ} (hp : 1 ≤ p)
    {C : ℕ → F →L[𝕜] G} {C₀ : F →L[𝕜] G} {B : ℕ → D →L[𝕜] E} {B₀ : D →L[𝕜] E}
    (hC : ∀ y : F, Tendsto (fun j ↦ C j y) atTop (𝓝 (C₀ y)))
    (hB : ∀ u : E, Tendsto (fun k ↦ ContinuousLinearMap.adjoint (B k) u) atTop
      (𝓝 (ContinuousLinearMap.adjoint B₀ u)))
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    Tendsto
      (fun q : ℕ × ℕ ↦ schattenCompLeftCLM p hp (C q.1) (schattenCompRightCLM p hp (B q.2) A))
      (atTop ×ˢ atTop) (𝓝 (schattenCompLeftCLM p hp C₀ (schattenCompRightCLM p hp B₀ A))) := by
  obtain ⟨MC, hMC⟩ := ContinuousLinearMap.exists_norm_le_of_tendsto_pointwise hC
  obtain ⟨MB, hMB⟩ := ContinuousLinearMap.exists_norm_le_of_tendsto_pointwise hB
  have hMB' : ∀ k, ‖B k‖ ≤ MB := fun k ↦ by simpa only [LinearIsometryEquiv.norm_map] using hMB k
  exact tendsto_schattenCompLeft_compRight_of_eventually_norm_le hp hC
    (Eventually.of_forall hMC) hB (Eventually.of_forall hMB') A

/-- **Sequential diagonal two-sided strong-to-Schatten convergence.** If `C n → C₀` strongly and
`(B n)† → B₀†` strongly, then `C n ∘L A ∘L B n → C₀ ∘L A ∘L B₀` in `S_p`. -/
theorem tendsto_schattenCompLeft_compRight_diag_of_tendsto_pointwise {p : ℝ} (hp : 1 ≤ p)
    {C : ℕ → F →L[𝕜] G} {C₀ : F →L[𝕜] G} {B : ℕ → D →L[𝕜] E} {B₀ : D →L[𝕜] E}
    (hC : ∀ y : F, Tendsto (fun n ↦ C n y) atTop (𝓝 (C₀ y)))
    (hB : ∀ u : E, Tendsto (fun n ↦ ContinuousLinearMap.adjoint (B n) u) atTop
      (𝓝 (ContinuousLinearMap.adjoint B₀ u)))
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    Tendsto (fun n ↦ schattenCompLeftCLM p hp (C n) (schattenCompRightCLM p hp (B n) A)) atTop
      (𝓝 (schattenCompLeftCLM p hp C₀ (schattenCompRightCLM p hp B₀ A))) :=
  (tendsto_schattenCompLeft_compRight_of_tendsto_pointwise hp hC hB A).comp
    (tendsto_id.prodMk tendsto_id)

/-- **Sequential two-sided strong-to-Schatten convergence with self-adjoint right factors.** If
`C j → C₀` strongly and self-adjoint `B k → B₀` strongly on `E`, then
`C j ∘L A ∘L B k → C₀ ∘L A ∘L B₀` in `S_p` along `atTop ×ˢ atTop`. -/
theorem tendsto_schattenCompLeft_compRight_of_isSelfAdjoint_tendsto_pointwise {p : ℝ} (hp : 1 ≤ p)
    {C : ℕ → F →L[𝕜] G} {C₀ : F →L[𝕜] G} {B : ℕ → E →L[𝕜] E} {B₀ : E →L[𝕜] E}
    (hC : ∀ y : F, Tendsto (fun j ↦ C j y) atTop (𝓝 (C₀ y)))
    (hBsa : ∀ k, IsSelfAdjoint (B k)) (hB₀sa : IsSelfAdjoint B₀)
    (hB : ∀ u : E, Tendsto (fun k ↦ B k u) atTop (𝓝 (B₀ u)))
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    Tendsto
      (fun q : ℕ × ℕ ↦ schattenCompLeftCLM p hp (C q.1) (schattenCompRightCLM p hp (B q.2) A))
      (atTop ×ˢ atTop) (𝓝 (schattenCompLeftCLM p hp C₀ (schattenCompRightCLM p hp B₀ A))) := by
  refine tendsto_schattenCompLeft_compRight_of_tendsto_pointwise hp hC (fun u ↦ ?_) A
  rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp hB₀sa]
  simpa only [fun k ↦ ContinuousLinearMap.isSelfAdjoint_iff'.mp (hBsa k)] using hB u

/-- **`PointwiseConvergenceCLM` formulation of sequential left strong-to-Schatten convergence.** -/
theorem tendsto_schattenCompLeftCLM_of_tendsto_pointwiseCLM {p : ℝ} (hp : 1 ≤ p)
    {C : ℕ → F →L[𝕜] G} {C₀ : F →L[𝕜] G}
    (hC : Tendsto
      (fun j ↦ ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) F G (C j))
      atTop (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) F G C₀)))
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    Tendsto (fun j ↦ schattenCompLeftCLM p hp (C j) A) atTop
      (𝓝 (schattenCompLeftCLM p hp C₀ A)) :=
  tendsto_schattenCompLeftCLM_of_tendsto_pointwise hp
    (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hC) A

/-- **`PointwiseConvergenceCLM` formulation of sequential two-sided strong-to-Schatten
convergence.** -/
theorem tendsto_schattenCompLeft_compRight_of_tendsto_pointwiseCLM {p : ℝ} (hp : 1 ≤ p)
    {C : ℕ → F →L[𝕜] G} {C₀ : F →L[𝕜] G} {B : ℕ → D →L[𝕜] E} {B₀ : D →L[𝕜] E}
    (hC : Tendsto
      (fun j ↦ ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) F G (C j))
      atTop (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) F G C₀)))
    (hB : Tendsto
      (fun k ↦ ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E D
        (ContinuousLinearMap.adjoint (B k)))
      atTop (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E D
        (ContinuousLinearMap.adjoint B₀))))
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    Tendsto
      (fun q : ℕ × ℕ ↦ schattenCompLeftCLM p hp (C q.1) (schattenCompRightCLM p hp (B q.2) A))
      (atTop ×ˢ atTop) (𝓝 (schattenCompLeftCLM p hp C₀ (schattenCompRightCLM p hp B₀ A))) :=
  tendsto_schattenCompLeft_compRight_of_tendsto_pointwise hp
    (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hC)
    (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hB) A

end StrongToSchatten

/-! ### Orthogonal projection families, Hilbert-sum resolutions, and trace-class continuity -/

section ProjectionsAndTrace

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private theorem schattenCompLeftCLM_finset_sum {ι : Type*} {p : ℝ} (hp : 1 ≤ p)
    (s : Finset ι) (L : ι → F →L[𝕜] F)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    schattenCompLeftCLM p hp (∑ i ∈ s, L i) A = ∑ i ∈ s, schattenCompLeftCLM p hp (L i) A := by
  apply OperatorGauge.Carrier.ext
  rw [toContinuousLinearMap_schattenCompLeftCLM, toContinuousLinearMap_finset_sum]
  ext x
  simp only [ContinuousLinearMap.comp_apply, sum_apply, toContinuousLinearMap_schattenCompLeftCLM]

private theorem schattenCompRightCLM_finset_sum {κ : Type*} {p : ℝ} (hp : 1 ≤ p)
    (t : Finset κ) (R : κ → E →L[𝕜] E)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    schattenCompRightCLM p hp (∑ j ∈ t, R j) A = ∑ j ∈ t, schattenCompRightCLM p hp (R j) A := by
  apply OperatorGauge.Carrier.ext
  rw [toContinuousLinearMap_schattenCompRightCLM, toContinuousLinearMap_finset_sum]
  ext x
  simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum,
    toContinuousLinearMap_schattenCompRightCLM]

omit [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [CompleteSpace F] in
private theorem tendsto_finset_sum_apply_id {ι : Type*} {P : ι → F →L[𝕜] F}
    (hsum : ∀ y : F, HasSum (fun i ↦ P i y) y) (y : F) :
    Tendsto (fun s : Finset ι ↦ (∑ i ∈ s, P i) y) atTop (𝓝 (ContinuousLinearMap.id 𝕜 F y)) := by
  have hy : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, P i y) atTop (𝓝 y) := by
    simpa only [HasSum, SummationFilter.unconditional_filter] using hsum y
  simpa only [sum_apply, ContinuousLinearMap.id_apply] using hy

/-- **Left unconditional projection resolution in `S_p(E, F)`.** If `(P i)` is a pairwise
orthogonal family of star projections on `F` summing strongly to the identity, then
`HasSum (fun i ↦ schattenCompLeftCLM p hp (P i) A) A` in `S_p(E, F)`. -/
theorem hasSum_schattenCompLeftCLM_of_isStarProjection {ι : Type*} {p : ℝ} (hp : 1 ≤ p)
    {P : ι → F →L[𝕜] F} (hP : ∀ i, IsStarProjection (P i))
    (horth : Pairwise fun i j ↦ P i ∘L P j = 0)
    (hsum : ∀ y : F, HasSum (fun i ↦ P i y) y)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    HasSum (fun i ↦ schattenCompLeftCLM p hp (P i) A) A := by
  rw [HasSum, SummationFilter.unconditional_filter]
  have hlim := tendsto_schattenCompLeftCLM_of_eventually_norm_le hp
    (l := (atTop : Filter (Finset ι)))
    (C := fun s : Finset ι ↦ ∑ i ∈ s, P i) (C₀ := ContinuousLinearMap.id 𝕜 F) (M := 1)
    (tendsto_finset_sum_apply_id hsum)
    (Eventually.of_forall fun s ↦
      IsStarProjection.norm_finset_sum_le_one (fun i _ ↦ hP i) (horth.set_pairwise s))
    A
  simpa only [schattenCompLeftCLM_finset_sum, schattenCompLeftCLM_id] using hlim

/-- **Cofinal sequential left projection resolution in `S_p(E, F)`.** -/
theorem tendsto_sum_schattenCompLeftCLM_of_isStarProjection {ι : Type*} {p : ℝ} (hp : 1 ≤ p)
    {P : ι → F →L[𝕜] F} (hP : ∀ i, IsStarProjection (P i))
    (horth : Pairwise fun i j ↦ P i ∘L P j = 0)
    (hsum : ∀ y : F, HasSum (fun i ↦ P i y) y)
    {s : ℕ → Finset ι} (hs : Tendsto s atTop atTop)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    Tendsto (fun k ↦ ∑ i ∈ s k, schattenCompLeftCLM p hp (P i) A) atTop (𝓝 A) := by
  have h := hasSum_schattenCompLeftCLM_of_isStarProjection hp hP horth hsum A
  rw [HasSum, SummationFilter.unconditional_filter] at h
  exact h.comp hs

/-- **Right unconditional projection resolution in `S_p(E, F)`.** If `(Q j)` is a pairwise
orthogonal family of star projections on `E` summing strongly to the identity, then
`HasSum (fun j ↦ schattenCompRightCLM p hp (Q j) A) A` in `S_p(E, F)`. -/
theorem hasSum_schattenCompRightCLM_of_isStarProjection {κ : Type*} {p : ℝ} (hp : 1 ≤ p)
    {Q : κ → E →L[𝕜] E} (hQ : ∀ j, IsStarProjection (Q j))
    (horth : Pairwise fun i j ↦ Q i ∘L Q j = 0)
    (hsum : ∀ x : E, HasSum (fun j ↦ Q j x) x)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    HasSum (fun j ↦ schattenCompRightCLM p hp (Q j) A) A := by
  rw [HasSum, SummationFilter.unconditional_filter]
  have hQadj (t : Finset κ) : ContinuousLinearMap.adjoint (∑ j ∈ t, Q j) = ∑ j ∈ t, Q j :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (IsStarProjection.finset_sum (fun j _ ↦ hQ j) (horth.set_pairwise t)).isSelfAdjoint
  have hlim := tendsto_schattenCompRightCLM_of_eventually_norm_le hp
    (m := (atTop : Filter (Finset κ)))
    (B := fun t : Finset κ ↦ ∑ j ∈ t, Q j) (B₀ := ContinuousLinearMap.id 𝕜 E) (M := 1)
    (fun x ↦ by
      simpa only [hQadj, ContinuousLinearMap.adjoint_id] using
        tendsto_finset_sum_apply_id hsum x)
    (Eventually.of_forall fun t ↦
      IsStarProjection.norm_finset_sum_le_one (fun j _ ↦ hQ j) (horth.set_pairwise t))
    A
  simpa only [schattenCompRightCLM_finset_sum, schattenCompRightCLM_id] using hlim

/-- **Cofinal sequential right projection resolution in `S_p(E, F)`.** -/
theorem tendsto_sum_schattenCompRightCLM_of_isStarProjection {κ : Type*} {p : ℝ} (hp : 1 ≤ p)
    {Q : κ → E →L[𝕜] E} (hQ : ∀ j, IsStarProjection (Q j))
    (horth : Pairwise fun i j ↦ Q i ∘L Q j = 0)
    (hsum : ∀ x : E, HasSum (fun j ↦ Q j x) x)
    {s : ℕ → Finset κ} (hs : Tendsto s atTop atTop)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    Tendsto (fun k ↦ ∑ j ∈ s k, schattenCompRightCLM p hp (Q j) A) atTop (𝓝 A) := by
  have h := hasSum_schattenCompRightCLM_of_isStarProjection hp hQ horth hsum A
  rw [HasSum, SummationFilter.unconditional_filter] at h
  exact h.comp hs

/-- **Rectangular two-sided projection resolution in `S_p(E, F)`.** For pairwise orthogonal star
projection resolutions `(P i)` on `F` and `(Q j)` on `E`, `(∑ i ∈ s, P i) ∘L A ∘L (∑ j ∈ t, Q j)`
converges to `A` in `S_p(E, F)` along `atTop ×ˢ atTop`. -/
theorem tendsto_finset_sum_schattenCompLeft_compRight_of_isStarProjection
    {ι κ : Type*} {p : ℝ} (hp : 1 ≤ p)
    {P : ι → F →L[𝕜] F} (hP : ∀ i, IsStarProjection (P i))
    (hPorth : Pairwise fun i j ↦ P i ∘L P j = 0)
    (hPsum : ∀ y : F, HasSum (fun i ↦ P i y) y)
    {Q : κ → E →L[𝕜] E} (hQ : ∀ j, IsStarProjection (Q j))
    (hQorth : Pairwise fun i j ↦ Q i ∘L Q j = 0)
    (hQsum : ∀ x : E, HasSum (fun j ↦ Q j x) x)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    Tendsto
      (fun q : Finset ι × Finset κ ↦
        schattenCompLeftCLM p hp (∑ i ∈ q.1, P i) (schattenCompRightCLM p hp (∑ j ∈ q.2, Q j) A))
      ((atTop : Filter (Finset ι)) ×ˢ (atTop : Filter (Finset κ))) (𝓝 A) := by
  have hQadj (t : Finset κ) : ContinuousLinearMap.adjoint (∑ j ∈ t, Q j) = ∑ j ∈ t, Q j :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (IsStarProjection.finset_sum (fun j _ ↦ hQ j) (hQorth.set_pairwise t)).isSelfAdjoint
  have hlim := tendsto_schattenCompLeft_compRight_of_eventually_norm_le hp
    (l := (atTop : Filter (Finset ι))) (m := (atTop : Filter (Finset κ)))
    (C := fun s : Finset ι ↦ ∑ i ∈ s, P i) (C₀ := ContinuousLinearMap.id 𝕜 F) (MC := 1)
    (B := fun t : Finset κ ↦ ∑ j ∈ t, Q j) (B₀ := ContinuousLinearMap.id 𝕜 E) (MB := 1)
    (tendsto_finset_sum_apply_id hPsum)
    (Eventually.of_forall fun s ↦
      IsStarProjection.norm_finset_sum_le_one (fun i _ ↦ hP i) (hPorth.set_pairwise s))
    (fun x ↦ by
      simpa only [hQadj, ContinuousLinearMap.adjoint_id] using
        tendsto_finset_sum_apply_id hQsum x)
    (Eventually.of_forall fun t ↦
      IsStarProjection.norm_finset_sum_le_one (fun j _ ↦ hQ j) (hQorth.set_pairwise t))
    A
  simpa only [schattenCompRightCLM_id, schattenCompLeftCLM_id] using hlim

/-- **Left Hilbert-sum resolution in `S_p(E, F)`.** The summand projections `V i ∘L (V i)†` of a
Hilbert sum on `F` resolve every operator `A` in `S_p(E, F)` unconditionally in Schatten `p`
norm. -/
theorem hasSum_schattenCompLeftCLM_of_isHilbertSum {ι : Type*} {p : ℝ} (hp : 1 ≤ p)
    {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace 𝕜 (G i)]
    [∀ i, CompleteSpace (G i)] {V : ∀ i, G i →ₗᵢ[𝕜] F} (hV : IsHilbertSum 𝕜 G V)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    HasSum
      (fun i ↦ schattenCompLeftCLM p hp
        ((V i).toContinuousLinearMap ∘L (V i).toContinuousLinearMap.adjoint) A) A :=
  hasSum_schattenCompLeftCLM_of_isStarProjection hp
    (fun i ↦ (V i).isStarProjection_comp_adjoint)
    hV.pairwise_comp_adjoint_eq_zero hV.hasSum_comp_adjoint_apply A

/-- **Right Hilbert-sum resolution in `S_p(E, F)`.** The summand projections `W j ∘L (W j)†` of a
Hilbert sum on `E` resolve every operator `A` in `S_p(E, F)` unconditionally in Schatten `p`
norm. -/
theorem hasSum_schattenCompRightCLM_of_isHilbertSum {κ : Type*} {p : ℝ} (hp : 1 ≤ p)
    {G : κ → Type*} [∀ j, NormedAddCommGroup (G j)] [∀ j, InnerProductSpace 𝕜 (G j)]
    [∀ j, CompleteSpace (G j)] {W : ∀ j, G j →ₗᵢ[𝕜] E} (hW : IsHilbertSum 𝕜 G W)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    HasSum
      (fun j ↦ schattenCompRightCLM p hp
        ((W j).toContinuousLinearMap ∘L (W j).toContinuousLinearMap.adjoint) A) A :=
  hasSum_schattenCompRightCLM_of_isStarProjection hp
    (fun j ↦ (W j).isStarProjection_comp_adjoint)
    hW.pairwise_comp_adjoint_eq_zero hW.hasSum_comp_adjoint_apply A

/-- **Rectangular two-sided Hilbert-sum resolution in `S_p(E, F)`.** -/
theorem tendsto_finset_sum_schattenCompLeft_compRight_of_isHilbertSum
    {ι κ : Type*} {p : ℝ} (hp : 1 ≤ p)
    {GF : ι → Type*} [∀ i, NormedAddCommGroup (GF i)] [∀ i, InnerProductSpace 𝕜 (GF i)]
    [∀ i, CompleteSpace (GF i)] {V : ∀ i, GF i →ₗᵢ[𝕜] F} (hV : IsHilbertSum 𝕜 GF V)
    {GE : κ → Type*} [∀ j, NormedAddCommGroup (GE j)] [∀ j, InnerProductSpace 𝕜 (GE j)]
    [∀ j, CompleteSpace (GE j)] {W : ∀ j, GE j →ₗᵢ[𝕜] E} (hW : IsHilbertSum 𝕜 GE W)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    Tendsto
      (fun q : Finset ι × Finset κ ↦
        schattenCompLeftCLM p hp
          (∑ i ∈ q.1, (V i).toContinuousLinearMap ∘L (V i).toContinuousLinearMap.adjoint)
          (schattenCompRightCLM p hp
            (∑ j ∈ q.2, (W j).toContinuousLinearMap ∘L (W j).toContinuousLinearMap.adjoint) A))
      ((atTop : Filter (Finset ι)) ×ˢ (atTop : Filter (Finset κ))) (𝓝 A) :=
  tendsto_finset_sum_schattenCompLeft_compRight_of_isStarProjection hp
    (fun i ↦ (V i).isStarProjection_comp_adjoint)
    hV.pairwise_comp_adjoint_eq_zero hV.hasSum_comp_adjoint_apply
    (fun j ↦ (W j).isStarProjection_comp_adjoint)
    hW.pairwise_comp_adjoint_eq_zero hW.hasSum_comp_adjoint_apply A

end ProjectionsAndTrace

section TraceApplications

universe u v

variable {𝕜 : Type u} [RCLike 𝕜]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private noncomputable def schattenOneTraceCLM :
    ((schatten.{u, v, v} 𝕜 1 le_rfl).operatorGauge H H).Carrier →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun A := A.toContinuousLinearMap.operatorTrace
      map_add' A B := ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
        (by simpa only [schatten_one] using A.mem_finiteSubmodule)
        (by simpa only [schatten_one] using B.mem_finiteSubmodule)
      map_smul' c A := by simp }
    1 fun A ↦ by
      have hT : A.toContinuousLinearMap ∈
          ((traceClass.{u, v, v} 𝕜).operatorGauge H H).finiteSubmodule := by
        simpa only [schatten_one] using A.mem_finiteSubmodule
      have hgauge : A.toContinuousLinearMap.nuclearENorm =
          (schatten.{u, v, v} 𝕜 1 le_rfl).gauge A.toContinuousLinearMap := by
        have h := congrArg (fun F : OperatorIdealFamily 𝕜 ↦ F.gauge A.toContinuousLinearMap)
          (schatten_one (𝕜 := 𝕜))
        simpa only [gauge_traceClass] using h.symm
      rw [one_mul, OperatorGauge.Carrier.norm_def, operatorGauge_apply, ← hgauge]
      exact ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm hT

private theorem schattenOneTraceCLM_apply
    (A : ((schatten.{u, v, v} 𝕜 1 le_rfl).operatorGauge H H).Carrier) :
    schattenOneTraceCLM A = A.toContinuousLinearMap.operatorTrace := (rfl)

/-- **Trace additivity over a left orthogonal projection resolution.** For any pairwise orthogonal
star projection resolution `(P i)` on `H` and any trace-class endomorphism `T`,
`HasSum (fun i ↦ (P i ∘L T).operatorTrace) T.operatorTrace`. -/
theorem hasSum_operatorTrace_comp_left_of_isStarProjection {ι : Type*}
    {P : ι → H →L[𝕜] H} (hP : ∀ i, IsStarProjection (P i))
    (horth : Pairwise fun i j ↦ P i ∘L P j = 0)
    (hsum : ∀ x : H, HasSum (fun i ↦ P i x) x)
    {T : H →L[𝕜] H}
    (hT : T ∈ ((traceClass.{u, v, v} 𝕜).operatorGauge H H).finiteSubmodule) :
    HasSum (fun i ↦ (P i ∘L T).operatorTrace) T.operatorTrace := by
  let A : ((schatten.{u, v, v} 𝕜 1 le_rfl).operatorGauge H H).Carrier :=
    ⟨T, by simpa only [schatten_one] using hT⟩
  simpa only [schattenOneTraceCLM_apply, toContinuousLinearMap_schattenCompLeftCLM] using
    (hasSum_schattenCompLeftCLM_of_isStarProjection le_rfl hP horth hsum A).mapL
      schattenOneTraceCLM

/-- **Trace additivity over orthogonal projection compressions.** For any pairwise orthogonal star
projection resolution `(P i)` on `H` and any trace-class endomorphism `T`,
`HasSum (fun i ↦ (P i ∘L T ∘L P i).operatorTrace) T.operatorTrace`. -/
theorem hasSum_operatorTrace_sandwich_of_isStarProjection {ι : Type*}
    {P : ι → H →L[𝕜] H} (hP : ∀ i, IsStarProjection (P i))
    (horth : Pairwise fun i j ↦ P i ∘L P j = 0)
    (hsum : ∀ x : H, HasSum (fun i ↦ P i x) x)
    {T : H →L[𝕜] H}
    (hT : T ∈ ((traceClass.{u, v, v} 𝕜).operatorGauge H H).finiteSubmodule) :
    HasSum (fun i ↦ (P i ∘L T ∘L P i).operatorTrace) T.operatorTrace := by
  refine (hasSum_operatorTrace_comp_left_of_isStarProjection hP horth hsum hT).congr_fun fun i ↦ ?_
  have hPT : P i ∘L T ∈ ((traceClass.{u, v, v} 𝕜).operatorGauge H H).finiteSubmodule := by
    rw [← schatten_one] at hT ⊢
    exact comp_left_mem_schatten le_rfl (P i) hT
  have hPid : P i ∘L P i = P i := (hP i).isIdempotentElem.eq
  calc
    (P i ∘L T ∘L P i).operatorTrace
        = ((P i ∘L T) ∘L P i).operatorTrace := by rw [ContinuousLinearMap.comp_assoc]
    _ = (P i ∘L (P i ∘L T)).operatorTrace :=
      (ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hPT (P i)).symm
    _ = ((P i ∘L P i) ∘L T).operatorTrace := by rw [ContinuousLinearMap.comp_assoc]
    _ = (P i ∘L T).operatorTrace := by rw [hPid]

/-- **Block-diagonal trace formula for Hilbert sums.** For any Hilbert-sum decomposition
`hV : IsHilbertSum 𝕜 G V` of `H` and any trace-class endomorphism `T : H →L[𝕜] H`, the
canonical trace of `T` equals the unconditional sum of the traces of its summand compressions
`(V i)† ∘L T ∘L V i`. -/
theorem hasSum_operatorTrace_compress_of_isHilbertSum {ι : Type*}
    {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace 𝕜 (G i)]
    [∀ i, CompleteSpace (G i)] {V : ∀ i, G i →ₗᵢ[𝕜] H} (hV : IsHilbertSum 𝕜 G V)
    {T : H →L[𝕜] H}
    (hT : T ∈ ((traceClass.{u, v, v} 𝕜).operatorGauge H H).finiteSubmodule) :
    HasSum
      (fun i ↦ ((V i).toContinuousLinearMap.adjoint ∘L T ∘L
        (V i).toContinuousLinearMap).operatorTrace)
      T.operatorTrace := by
  refine (hasSum_operatorTrace_comp_left_of_isStarProjection
    (fun i ↦ (V i).isStarProjection_comp_adjoint)
    hV.pairwise_comp_adjoint_eq_zero hV.hasSum_comp_adjoint_apply hT).congr_fun fun i ↦ ?_
  have hVT : (V i).toContinuousLinearMap.adjoint ∘L T ∈
      ((traceClass 𝕜).operatorGauge H (G i)).finiteSubmodule := by
    rw [← schatten_one] at hT ⊢
    exact comp_left_mem_schatten le_rfl (V i).toContinuousLinearMap.adjoint hT
  calc
    ((V i).toContinuousLinearMap.adjoint ∘L T ∘L (V i).toContinuousLinearMap).operatorTrace
        = (((V i).toContinuousLinearMap.adjoint ∘L T) ∘L
            (V i).toContinuousLinearMap).operatorTrace := by
      rw [ContinuousLinearMap.comp_assoc]
    _ = ((V i).toContinuousLinearMap ∘L
          ((V i).toContinuousLinearMap.adjoint ∘L T)).operatorTrace :=
      (ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hVT
        (V i).toContinuousLinearMap).symm
    _ = (((V i).toContinuousLinearMap ∘L (V i).toContinuousLinearMap.adjoint) ∘L T).operatorTrace :=
      by rw [ContinuousLinearMap.comp_assoc]

/-- **Trace continuity under right strong convergence to the identity.** For any sequence of
self-adjoint operators `B k → id` strongly on `H` and any trace-class endomorphism `T`,
`(T ∘L B k).operatorTrace → T.operatorTrace`. -/
theorem tendsto_operatorTrace_comp_right_of_isSelfAdjoint_tendsto_id
    {B : ℕ → H →L[𝕜] H} (hBsa : ∀ k, IsSelfAdjoint (B k))
    (hB : ∀ x : H, Tendsto (fun k ↦ B k x) atTop (𝓝 x))
    {T : H →L[𝕜] H}
    (hT : T ∈ ((traceClass.{u, v, v} 𝕜).operatorGauge H H).finiteSubmodule) :
    Tendsto (fun k ↦ (T ∘L B k).operatorTrace) atTop (𝓝 T.operatorTrace) := by
  let A : ((schatten.{u, v, v} 𝕜 1 le_rfl).operatorGauge H H).Carrier :=
    ⟨T, by simpa only [schatten_one] using hT⟩
  have hid_sa : IsSelfAdjoint (ContinuousLinearMap.id 𝕜 H) :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mpr ContinuousLinearMap.adjoint_id
  have hlim := tendsto_schattenCompRightCLM_of_isSelfAdjoint_tendsto_pointwise le_rfl hBsa hid_sa
    (B₀ := ContinuousLinearMap.id 𝕜 H) (fun x ↦ hB x) A
  rw [schattenCompRightCLM_id] at hlim
  simpa only [Function.comp_def, schattenOneTraceCLM_apply,
    toContinuousLinearMap_schattenCompRightCLM] using
    (schattenOneTraceCLM.continuous.tendsto A).comp hlim

/-- **Trace continuity under two-sided self-adjoint strong convergence to the identity.** For any
sequence of self-adjoint operators `B k → id` strongly on `H` and any trace-class endomorphism `T`,
`(B k ∘L T ∘L B k).operatorTrace → T.operatorTrace`. -/
theorem tendsto_operatorTrace_sandwich_of_isSelfAdjoint_tendsto_id
    {B : ℕ → H →L[𝕜] H} (hBsa : ∀ k, IsSelfAdjoint (B k))
    (hB : ∀ x : H, Tendsto (fun k ↦ B k x) atTop (𝓝 x))
    {T : H →L[𝕜] H}
    (hT : T ∈ ((traceClass.{u, v, v} 𝕜).operatorGauge H H).finiteSubmodule) :
    Tendsto (fun k ↦ (B k ∘L T ∘L B k).operatorTrace) atTop (𝓝 T.operatorTrace) := by
  let A : ((schatten.{u, v, v} 𝕜 1 le_rfl).operatorGauge H H).Carrier :=
    ⟨T, by simpa only [schatten_one] using hT⟩
  have hid_sa : IsSelfAdjoint (ContinuousLinearMap.id 𝕜 H) :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mpr ContinuousLinearMap.adjoint_id
  have hlim := (tendsto_schattenCompLeft_compRight_of_isSelfAdjoint_tendsto_pointwise le_rfl
    (C := B) (C₀ := ContinuousLinearMap.id 𝕜 H) (fun x ↦ hB x) hBsa hid_sa
    (B₀ := ContinuousLinearMap.id 𝕜 H) (fun x ↦ hB x) A).comp (tendsto_id.prodMk tendsto_id)
  rw [schattenCompRightCLM_id, schattenCompLeftCLM_id] at hlim
  simpa only [Function.comp_def, id_eq, schattenOneTraceCLM_apply,
    toContinuousLinearMap_schattenCompLeftCLM, toContinuousLinearMap_schattenCompRightCLM] using
    (schattenOneTraceCLM.continuous.tendsto A).comp hlim

end TraceApplications

end OperatorIdealFamily

end TauCeti
