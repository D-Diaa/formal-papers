/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.CompositionOperator
public import PaperLib.Analysis.SymmetricFock.Weyl
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
public import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Compact Composition Operators on Segal–Bargmann Spaces

Compactness of second quantization $\Gamma(K)$ for compact strict contractions $\|K\| < 1$,
Trieu Le's compactness characterization for bounded composition operators
$C_\varphi : \mathcal{H}(H_2) \to_L \mathcal{H}(H_1)$ ($\varphi(z) = A z + b$ with $A$ compact
and $\|A\| < 1$), and its finite-dimensional specialization.

## Main declarations

* `SymmetricFock.isCompactOperator_secondQuantContraction₂`
* `SymmetricFock.SegalBargmann.isCompactOperator_compOp_iff`
* `SymmetricFock.SegalBargmann.isCompactOperator_compOp_iff_finiteDimensional`
* `SymmetricFock.SegalBargmann.isCompactOperator_compOp_zero_complex`
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Submodule Topology
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal lp

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u u₁ u₂

/-! ### 1. Compactness of Second Quantization for Compact Strict Contractions -/

section SecondQuantCompact

private lemma isCompactOperator_symMap₂_of_hasFiniteRange {H₁ : Type u₁} {H₂ : Type u₂}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (n : ℕ) {F : H₁ →L[ℂ] H₂} (hF : F.toLinearMap.HasFiniteRange) :
    IsCompactOperator (symMap₂ n F) := by
  let R : Submodule ℂ H₂ := LinearMap.range F.toLinearMap
  have hR_fg : R.FG := LinearMap.hasFiniteRange_iff_range.mp hF
  have : FiniteDimensional ℂ R := Module.Finite.iff_fg.mpr hR_fg
  let F_cod : H₁ →L[ℂ] R := F.codRestrict R fun x ↦ ⟨x, rfl⟩
  have hcomp : R.subtypeL.comp F_cod = F := by
    ext x; rfl
  rw [← hcomp, symMap₂_comp]
  exact (isCompactOperator_of_locallyCompactSpace_rng (symMap₂ n R.subtypeL)).comp_clm
    (symMap₂ n F_cod)

private noncomputable def finsetHilbertProj {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} (b : HilbertBasis ι ℂ H)
    (s : Finset ι) : H →L[ℂ] H :=
  ∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton ℂ (b i)).comp (innerSL ℂ (b i))

private lemma finsetHilbertProj_apply {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} (b : HilbertBasis ι ℂ H)
    (s : Finset ι) (y : H) :
    finsetHilbertProj b s y = ∑ i ∈ s, ⟪b i, y⟫_ℂ • b i := by
  simp [finsetHilbertProj]

private lemma hasFiniteRange_finsetHilbertProj {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} (b : HilbertBasis ι ℂ H)
    (s : Finset ι) :
    (finsetHilbertProj b s).toLinearMap.HasFiniteRange := by
  rw [LinearMap.hasFiniteRange_iff_range]
  have hle : LinearMap.range (finsetHilbertProj b s).toLinearMap ≤
      Submodule.span ℂ (b '' (s : Set ι)) := by
    rintro _ ⟨y, rfl⟩
    rw [ContinuousLinearMap.coe_coe, finsetHilbertProj_apply]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
  have : FiniteDimensional ℂ (Submodule.span ℂ (b '' (s : Set ι))) :=
    FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image b)
  have : FiniteDimensional ℂ (LinearMap.range (finsetHilbertProj b s).toLinearMap) :=
    Submodule.finiteDimensional_of_le hle
  exact Module.Finite.iff_fg.mp inferInstance

private lemma norm_finsetHilbertProj_sq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*}
    (b : HilbertBasis ι ℂ H) (s : Finset ι) (y : H) :
    ‖finsetHilbertProj b s y‖ ^ 2 = ∑ i ∈ s, ‖b.repr y i‖ ^ 2 := by
  classical
  rw [finsetHilbertProj_apply]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq (𝕜 := ℂ)]
    have horth : ⟪⟪b a, y⟫_ℂ • b a, ∑ i ∈ s, ⟪b i, y⟫_ℂ • b i⟫_ℂ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hai, mul_zero, mul_zero]
    rw [horth]
    simp [ih, norm_smul, b.orthonormal.1 a, b.repr_apply_apply]

private lemma norm_finsetHilbertProj_le_one {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} (b : HilbertBasis ι ℂ H)
    (s : Finset ι) :
    ‖finsetHilbertProj b s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul]
  have hsq : ‖finsetHilbertProj b s y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [norm_finsetHilbertProj_sq]
    have hnorm_repr := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b.repr y)
    have hmem_repr := (lp.memℓp (b.repr y)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hnorm_repr
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hmem_repr
    rw [hnorm_repr]
    exact hmem_repr.sum_le_tsum s fun _ _ ↦ sq_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma tendsto_finsetHilbertProj {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} (b : HilbertBasis ι ℂ H)
    (y : H) :
    Tendsto (fun s : Finset ι ↦ finsetHilbertProj b s y) atTop (𝓝 y) := by
  have hs := b.hasSum_repr y
  have heq : (fun s : Finset ι ↦ finsetHilbertProj b s y) =
      fun s : Finset ι ↦ ∑ i ∈ s, b.repr y i • b i := by
    ext s
    rw [finsetHilbertProj_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [b.repr_apply_apply]
  rw [heq]
  exact hs

private lemma tendsto_proj_comp_of_isCompactOperator {H₁ : Type u₁} {H₂ : Type u₂}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {ι : Type*}
    (P : Finset ι → H₂ →L[ℂ] H₂) (hP_norm : ∀ s, ‖P s‖ ≤ 1)
    (hP_tend : ∀ y : H₂, Tendsto (fun s ↦ P s y) atTop (𝓝 y))
    {K : H₁ →L[ℂ] H₂} (hK : IsCompactOperator K) :
    Tendsto (fun s ↦ (P s).comp K) atTop (𝓝 K) := by
  classical
  rcases hK with ⟨C, hC_comp, hC_nhds⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hC_nhds
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hsub_C : K '' Metric.closedBall (0 : H₁) r ⊆ C := by
    rintro _ ⟨u, hu, rfl⟩
    refine hδ_sub ?_
    rw [mem_closedBall_zero_iff] at hu
    dsimp [r] at hu
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  have hε4 : 0 < ε * r / 4 := by positivity
  obtain ⟨t_set, ht_fin, ht_sub⟩ :=
    Metric.totallyBounded_iff.mp (hC_comp.totallyBounded.subset hsub_C) (ε * r / 4) hε4
  let t : Finset H₂ := ht_fin.toFinset
  have ht_mem : ∀ y ∈ t, ∃ s₀ : Finset ι, ∀ s ≥ s₀, ‖P s y - y‖ < ε * r / 4 := by
    intro y _
    have hy_ev : ∀ᶠ s in atTop, dist (P s y) y < ε * r / 4 :=
      (Metric.nhds_basis_ball.tendsto_right_iff.mp (hP_tend y)) (ε * r / 4) hε4
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp hy_ev
    exact ⟨s₀, fun s hs ↦ by simpa only [dist_eq_norm] using hs₀ s hs⟩
  choose s₀ hs₀ using ht_mem
  let S₀ : Finset ι := t.attach.biUnion fun p ↦ s₀ p.1 p.2
  rw [Filter.eventually_atTop]
  refine ⟨S₀, fun s hs ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  have hop : ‖(P s).comp K - K‖ ≤ (3 * ε) / 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : H₁ := (r / ‖x‖) • x
      have hu_ball : u ∈ Metric.closedBall (0 : H₁) r := by
        rw [mem_closedBall_zero_iff]
        dsimp [u]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx_pos.ne']
      have hKu_mem : K u ∈ ⋃ y ∈ t_set, Metric.ball y (ε * r / 4) := ht_sub ⟨u, hu_ball, rfl⟩
      rw [Set.mem_iUnion₂] at hKu_mem
      obtain ⟨y, hy_set, hy_ball⟩ := hKu_mem
      have hyt : y ∈ t := ht_fin.mem_toFinset.mpr hy_set
      rw [Metric.mem_ball, dist_eq_norm] at hy_ball
      have hs_ge : s₀ y hyt ≤ s :=
        (Finset.subset_biUnion_of_mem (fun p : {y // y ∈ t} ↦ s₀ p.1 p.2)
          (Finset.mem_attach t ⟨y, hyt⟩)).trans hs
      have hPu : ‖P s (K u) - K u‖ ≤ 3 * (ε * r / 4) := by
        have h1 : ‖P s (K u) - P s y‖ ≤ ‖K u - y‖ := by
          rw [← map_sub]
          exact ((P s).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hP_norm s))
        have h2 := hs₀ y hyt s hs_ge
        have htri : ‖P s (K u) - K u‖ ≤
            ‖P s (K u) - P s y‖ + ‖P s y - y‖ + ‖y - K u‖ := by
          have h12 : ‖P s (K u) - y‖ = ‖(P s (K u) - P s y) + (P s y - y)‖ := by
            congr 1; abel
          have h12' := norm_add_le (P s (K u) - P s y) (P s y - y)
          have hrev : ‖P s (K u) - K u‖ ≤ ‖P s (K u) - y‖ + ‖y - K u‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          linarith
        rw [norm_sub_rev y (K u)] at htri
        linarith
      have hx_eq : x = (((‖x‖ / r : ℝ) : ℂ)) • u := by
        dsimp [u]
        rw [← IsScalarTower.algebraMap_smul ℂ (r / ‖x‖) x]
        change x = (((‖x‖ / r : ℝ) : ℂ)) • (((r / ‖x‖ : ℝ) : ℂ)) • x
        rw [← mul_smul, ← Complex.ofReal_mul, div_mul_div_cancel₀ hr_pos.ne',
          div_self hx_pos.ne', Complex.ofReal_one, one_smul]
      calc ‖((P s).comp K - K) x‖
          = (‖x‖ / r) * ‖P s (K u) - K u‖ := by
            conv_lhs => rw [hx_eq]
            rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            rfl
        _ ≤ (‖x‖ / r) * (3 * (ε * r / 4)) := mul_le_mul_of_nonneg_left hPu (by positivity)
        _ = (3 * ε) / 4 * ‖x‖ := by field_simp [hr_pos.ne']
  linarith

private lemma isCompactOperator_symMap₂ {H₁ : Type u₁} {H₂ : Type u₂}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (n : ℕ) {K : H₁ →L[ℂ] H₂} (hK : IsCompactOperator K) :
    IsCompactOperator (symMap₂ n K) := by
  classical
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H₂
  have hK_tend := tendsto_proj_comp_of_isCompactOperator (finsetHilbertProj b)
    (norm_finsetHilbertProj_le_one b) (tendsto_finsetHilbertProj b) hK
  have hsym_tend : Tendsto (fun s ↦ symMap₂ n ((finsetHilbertProj b s).comp K))
      atTop (𝓝 (symMap₂ n K)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun s ↦ (n : ℝ) * (‖K‖ + 1) ^ (n - 1) * ‖(finsetHilbertProj b s).comp K - K‖)
      (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) ?_
    · have hS : ‖(finsetHilbertProj b s).comp K‖ ≤ ‖K‖ + 1 :=
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg K) (norm_finsetHilbertProj_le_one b s))).trans
          (by linarith)
      exact norm_symMap₂_sub_le n _ K (by positivity) hS (by linarith)
    · have h0 : Tendsto (fun s ↦ ‖(finsetHilbertProj b s).comp K - K‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hK_tend
      simpa using tendsto_const_nhds.mul h0
  refine isCompactOperator_of_tendsto (l := atTop) hsym_tend (Eventually.of_forall fun s ↦ ?_)
  refine isCompactOperator_symMap₂_of_hasFiniteRange n ?_
  have hfr : (finsetHilbertProj b s).toLinearMap.HasFiniteRange :=
    hasFiniteRange_finsetHilbertProj b s
  rw [LinearMap.hasFiniteRange_iff_range] at hfr ⊢
  have hle : LinearMap.range ((finsetHilbertProj b s).comp K).toLinearMap ≤
      LinearMap.range (finsetHilbertProj b s).toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact ⟨K x, rfl⟩
  have : FiniteDimensional ℂ (LinearMap.range (finsetHilbertProj b s).toLinearMap) :=
    Module.Finite.iff_fg.mpr hfr
  have : FiniteDimensional ℂ (LinearMap.range ((finsetHilbertProj b s).comp K).toLinearMap) :=
    Submodule.finiteDimensional_of_le hle
  exact Module.Finite.iff_fg.mp inferInstance

private noncomputable def sectorProj {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (n : ℕ) : SymFock H →L[ℂ] SymSector H n :=
  LinearMap.mkContinuous
    { toFun := fun Ψ ↦ Ψ n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun Ψ ↦ by
      rw [one_mul]
      exact lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) Ψ n

/-- **Compactness of Second Quantization**: for any compact strict contraction
`K : H₁ →L[ℂ] H₂` (`‖K‖ < 1`), the second quantization `secondQuantContraction₂ K hK_lt.le`
is a compact operator from `SymFock H₁` to `SymFock H₂`. -/
theorem isCompactOperator_secondQuantContraction₂ {H₁ : Type u₁} {H₂ : Type u₂}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℂ] H₂} (hK_lt : ‖K‖ < 1) (hK_comp : IsCompactOperator K) :
    IsCompactOperator (secondQuantContraction₂ K hK_lt.le) := by
  let T_N : ℕ → SymFock H₁ →L[ℂ] SymFock H₂ := fun N ↦
    ∑ n ∈ Finset.range N,
      (sectorIncl n).toContinuousLinearMap.comp ((symMap₂ n K).comp (sectorProj n))
  have hT_comp : ∀ N : ℕ, IsCompactOperator (T_N N) := by
    intro N
    induction N with
    | zero =>
      simp only [T_N, Finset.range_zero, Finset.sum_empty]
      exact isCompactOperator_zero
    | succ m ih =>
      simp only [T_N, Finset.sum_range_succ]
      refine ih.add ?_
      exact ((isCompactOperator_symMap₂ m hK_comp).comp_clm (sectorProj m)).clm_comp
        (sectorIncl m).toContinuousLinearMap
  have hT_tend : Tendsto T_N atTop (𝓝 (secondQuantContraction₂ K hK_lt.le)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg K) hK_lt)
    rw [norm_sub_rev]
    refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (norm_nonneg K) N) fun Ψ ↦ ?_
    have hsq : ‖(secondQuantContraction₂ K hK_lt.le - T_N N) Ψ‖ ^ 2 ≤ (‖K‖ ^ N * ‖Ψ‖) ^ 2 := by
      have hnorm_Ψ := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) Ψ
      have hnorm_diff := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        ((secondQuantContraction₂ K hK_lt.le - T_N N) Ψ)
      have hmem_Ψ := (lp.memℓp Ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      have hmem_diff := (lp.memℓp ((secondQuantContraction₂ K hK_lt.le - T_N N) Ψ)).summable
        (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm_Ψ hnorm_diff hmem_Ψ hmem_diff
      rw [hnorm_diff, mul_pow, hnorm_Ψ, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hmem_diff (hmem_Ψ.mul_left _)
      have hcoord : ((secondQuantContraction₂ K hK_lt.le - T_N N) Ψ) n =
          if n < N then 0 else symMap₂ n K (Ψ n) := by
        rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, secondQuantContraction₂_apply]
        dsimp [T_N]
        rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
        simp_rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
        split_ifs with hn
        · rw [Finset.sum_eq_single n]
          · change symMap₂ n K (Ψ n) - (sectorIncl n (symMap₂ n K (Ψ n))) n = 0
            rw [sectorIncl_apply_same, sub_self]
          · intro k _ hkn
            change (sectorIncl k (symMap₂ k K (Ψ k))) n = 0
            exact sectorIncl_apply_of_ne (Ne.symm hkn) _
          · intro hnot
            exact absurd (Finset.mem_range.mpr hn) hnot
        · rw [Finset.sum_eq_zero, sub_zero]
          intro k hk
          have hkn : k ≠ n := fun h ↦ hn (h ▸ Finset.mem_range.mp hk)
          change (sectorIncl k (symMap₂ k K (Ψ k))) n = 0
          exact sectorIncl_apply_of_ne (Ne.symm hkn) _
      rw [hcoord]
      split_ifs with hn
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · push Not at hn
        have hle1 : ‖symMap₂ n K (Ψ n)‖ ≤ ‖K‖ ^ n * ‖Ψ n‖ :=
          ((symMap₂ n K).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (norm_symMap₂_le n K) (norm_nonneg _))
        have hle2 : ‖K‖ ^ n * ‖Ψ n‖ ≤ ‖K‖ ^ N * ‖Ψ n‖ :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (norm_nonneg K) hK_lt.le hn) (norm_nonneg _)
        have hle3 : ‖symMap₂ n K (Ψ n)‖ ≤ ‖K‖ ^ N * ‖Ψ n‖ := hle1.trans hle2
        have hsq' := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle3
        linarith [show (‖K‖ ^ N * ‖Ψ n‖) ^ 2 = (‖K‖ ^ N) ^ 2 * ‖Ψ n‖ ^ 2 by ring]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  exact isCompactOperator_of_tendsto (l := atTop) hT_tend (Eventually.of_forall hT_comp)

end SecondQuantCompact

/-! ### 2. Trieu Le's Compactness Characterization for Composition Operators -/

namespace SegalBargmann

section CompactCompOp

private lemma particleOneIncl_aux {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : ConjHilbert H) (z : H) :
    toSymFockLIE.symm (PaperLib.SymmetricFock.sectorIncl 1 (symPow 1 x)) z = ⟪x.toRaw, z⟫_ℂ := by
  rw [apply_eq_inner_expVec, LinearIsometryEquiv.apply_symm_apply, inner_sectorIncl_right,
    expVec_apply, inner_smul_left, inner_symPow, pow_one, ConjHilbert.inner_def]
  simp

private noncomputable def particleOneIncl (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : ConjHilbert H →ₗᵢ[ℂ] SegalBargmann H where
  toFun x := toSymFockLIE.symm (PaperLib.SymmetricFock.sectorIncl 1 (symPow 1 x))
  map_add' x y := RKHS.ext fun z ↦ by
    rw [RKHS.coe_add, Pi.add_apply, particleOneIncl_aux, particleOneIncl_aux, particleOneIncl_aux,
      ConjHilbert.toRaw_add, inner_add_left]
  map_smul' c x := RKHS.ext fun z ↦ by
    rw [RingHom.id_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, particleOneIncl_aux,
      particleOneIncl_aux, ConjHilbert.toRaw_smul, inner_smul_left, starRingEnd_self_apply]
  norm_map' x := by
    dsimp
    rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map, norm_symPow, pow_one]

private lemma particleOneIncl_apply {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : ConjHilbert H) (z : H) :
    particleOneIncl H x z = ⟪x.toRaw, z⟫_ℂ :=
  particleOneIncl_aux x z

private lemma particleOneIncl_adjoint_self {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (x : ConjHilbert H) :
    ((particleOneIncl H).toContinuousLinearMap†) (particleOneIncl H x) = x := by
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    (particleOneIncl H).inner_map_map]

private lemma isCompactOperator_conjCLM_iff {H₁ : Type u₁} {H₂ : Type u₂}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) :
    IsCompactOperator (conjCLM T) ↔ IsCompactOperator T := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨K, hK, hKf⟩
    refine ⟨(toConj (H := H₂)).toHomeomorph.symm '' K,
      hK.image (toConj (H := H₂)).toHomeomorph.symm.continuous, ?_⟩
    have hc := (toConj (H := H₁)).toHomeomorph.continuous.tendsto (0 : H₁)
    have h0 : (toConj (H := H₁)).toHomeomorph (0 : H₁) = (0 : ConjHilbert H₁) := rfl
    rw [h0] at hc
    filter_upwards [hc hKf] with x hx
    exact ⟨conjCLM T (toConj x), hx, rfl⟩
  · rcases h with ⟨K, hK, hKf⟩
    refine ⟨(toConj (H := H₂)).toHomeomorph '' K,
      hK.image (toConj (H := H₂)).toHomeomorph.continuous, ?_⟩
    have hc := (toConj (H := H₁)).toHomeomorph.symm.continuous.tendsto (0 : ConjHilbert H₁)
    have h0 : (toConj (H := H₁)).toHomeomorph.symm (0 : ConjHilbert H₁) = (0 : H₁) := rfl
    rw [h0] at hc
    filter_upwards [hc hKf] with x hx
    exact ⟨T (toConj.symm x), hx, rfl⟩

/-- **Trieu Le's Compactness Characterization**: for a bounded composition symbol
`φ : H₁ → H₂` (`IsBoundedCompSymbol φ`), `compOp φ : SegalBargmann H₂ →L[ℂ] SegalBargmann H₁`
is a compact operator if and only if there exist a compact operator `A : H₁ →L[ℂ] H₂` with
`‖A‖ < 1` and a vector `b : H₂` such that `φ z = A z + b` for all `z : H₁`. -/
theorem isCompactOperator_compOp_iff {H₁ : Type u₁} {H₂ : Type u₂}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {φ : H₁ → H₂} (hφ : IsBoundedCompSymbol φ) :
    IsCompactOperator (compOp φ) ↔
      ∃ (A : H₁ →L[ℂ] H₂) (b : H₂),
        IsCompactOperator A ∧ ‖A‖ < 1 ∧ ∀ z : H₁, φ z = A z + b := by
  refine ⟨fun hcomp ↦ ?_, fun ⟨A, b, hA_comp, hA_lt, hφ_eq⟩ ↦ ?_⟩
  · obtain ⟨A, b, hA_le, hrange, hφ_eq⟩ := (isBoundedCompSymbol_iff φ).mp hφ
    obtain ⟨v, hv⟩ := existsUnique_isMinNormPreimage hrange
    have hA_lt : ‖A‖ < 1 := by
      refine lt_of_le_of_ne hA_le fun hA1 ↦ ?_
      have hess1 := essentialNorm_compOp_eq_opNorm_of_opNorm_eq_one hφ_eq hA1 hφ
      have hess0 : (compOp φ).essentialNorm = 0 :=
        ContinuousLinearMap.essentialNorm_eq_zero_iff.mpr hcomp
      rw [hess0, norm_compOp_eq_of_isMinNormPreimage hφ_eq hA_le hv.1] at hess1
      exact (Real.exp_pos _).ne' hess1.symm
    let ι₁ := (particleOneIncl H₁).toContinuousLinearMap
    let ι₂ := (particleOneIncl H₂).toContinuousLinearMap
    let R₁ : ConjHilbert H₂ →L[ℂ] SegalBargmann H₁ :=
      (ContinuousLinearMap.toSpanSingleton ℂ (RKHS.scalarKer (SegalBargmann H₁) 0)).comp
        ((innerSL ℂ (toConj b)).comp (conjCLM (ContinuousLinearMap.id ℂ H₂)))
    have hR₁_apply : ∀ x : ConjHilbert H₂,
        R₁ x = ⟪x.toRaw, b⟫_ℂ • RKHS.scalarKer (SegalBargmann H₁) 0 := fun x ↦ by
      simp only [R₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        innerSL_apply_apply, ConjHilbert.inner_def]
      rfl
    have h_op : (compOp φ).comp ι₂ = ι₁.comp (conjCLM (A†)) + R₁ := by
      refine ContinuousLinearMap.ext fun x ↦ RKHS.ext fun z ↦ ?_
      rw [add_apply, RKHS.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
        compOp_apply hφ, ContinuousLinearMap.comp_apply, hR₁_apply, RKHS.coe_smul, Pi.smul_apply,
        smul_eq_mul, scalarKer_zero_apply, mul_one]
      change particleOneIncl H₂ x (φ z) =
        particleOneIncl H₁ (conjCLM (A†) x) z + ⟪x.toRaw, b⟫_ℂ
      rw [particleOneIncl_apply, particleOneIncl_apply, hφ_eq z, inner_add_right]
      have hadj : ((conjCLM (A†)) x).toRaw = (A†) x.toRaw := rfl
      rw [hadj, ContinuousLinearMap.adjoint_inner_left]
    have hconj_adj_eq : conjCLM (A†) = (ι₁†).comp ((compOp φ).comp ι₂) - (ι₁†).comp R₁ := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have h_opx : compOp φ (ι₂ x) = ι₁ (conjCLM (A†) x) + R₁ x :=
        DFunLike.congr_fun h_op x
      simp only [sub_apply, ContinuousLinearMap.comp_apply, h_opx, map_add, add_sub_cancel_right]
      exact (particleOneIncl_adjoint_self (conjCLM (A†) x)).symm
    have hR₁_fr : R₁.toLinearMap.HasFiniteRange := by
      rw [LinearMap.hasFiniteRange_iff_range]
      have hle : LinearMap.range R₁.toLinearMap ≤
          Submodule.span ℂ {RKHS.scalarKer (SegalBargmann H₁) 0} := by
        rintro _ ⟨x, rfl⟩
        rw [ContinuousLinearMap.coe_coe, hR₁_apply]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have : FiniteDimensional ℂ (Submodule.span ℂ {RKHS.scalarKer (SegalBargmann H₁) 0}) :=
        FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
      have : FiniteDimensional ℂ (LinearMap.range R₁.toLinearMap) :=
        Submodule.finiteDimensional_of_le hle
      exact Module.Finite.iff_fg.mp inferInstance
    have hconj_adj_comp : IsCompactOperator (conjCLM (A†)) := by
      rw [hconj_adj_eq]
      exact ((hcomp.comp_clm ι₂).clm_comp (ι₁†)).sub (hR₁_fr.isCompactOperator.clm_comp (ι₁†))
    have hadj_comp : IsCompactOperator (A†) :=
      (isCompactOperator_conjCLM_iff (A†)).mp hconj_adj_comp
    have hA_comp : IsCompactOperator A :=
      ContinuousLinearMap.isCompactOperator_adjoint_iff.mp hadj_comp
    exact ⟨A, b, hA_comp, hA_lt, hφ_eq⟩
  · have hA_le : ‖A‖ ≤ 1 := hA_lt.le
    have hAA_norm : ‖A† ∘L A‖ < 1 := by
      have hle : ‖A† ∘L A‖ ≤ ‖A‖ * ‖A‖ := by
        simpa [ContinuousLinearMap.adjoint.norm_map] using ContinuousLinearMap.opNorm_comp_le (A†) A
      nlinarith [norm_nonneg A]
    obtain ⟨u_inv, hu_inv⟩ := isUnit_one_sub_of_norm_lt_one hAA_norm
    let w₀ : H₁ := (u_inv.inv : H₁ →L[ℂ] H₁) ((A†) b)
    have hw₀ : (1 - A† ∘L A) w₀ = (A†) b := by
      rw [← hu_inv]
      change (u_inv.val * u_inv.inv) ((A†) b) = (A†) b
      rw [u_inv.val_inv, one_apply_eq_self]
    have hrange : (A†) b ∈ LinearMap.range (defectOp A).toLinearMap := by
      refine ⟨defectOp A w₀, ?_⟩
      change (defectOp A ∘L defectOp A) w₀ = (A†) b
      rw [defectOp_comp_self hA_le, hw₀]
    have hφ_bdd : IsBoundedCompSymbol φ :=
      (isBoundedCompSymbol_iff φ).mpr ⟨A, b, hA_le, hrange, hφ_eq⟩
    have hA_conj_lt : ‖conjCLM A‖ < 1 := by
      rw [norm_conjCLM]; exact hA_lt
    have hA_conj_comp : IsCompactOperator (conjCLM A) :=
      (isCompactOperator_conjCLM_iff A).mpr hA_comp
    let y₁ : ConjHilbert H₁ := toConj (-w₀)
    let y₂ : ConjHilbert H₂ := toConj (b + A w₀)
    let c : ℂ := Complex.exp
      (((‖w₀‖ ^ 2 + ‖b + A w₀‖ ^ 2 : ℝ) : ℂ) / 2 + ⟪y₂, toConj (-(A w₀))⟫_ℂ)
    let T_cand : SegalBargmann H₁ →L[ℂ] SegalBargmann H₂ :=
      c • (toSymFockLIE.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((weylOp y₂).toLinearIsometry.toContinuousLinearMap.comp
          ((secondQuantContraction₂ (conjCLM A) hA_conj_lt.le).comp
            ((weylOp y₁).toLinearIsometry.toContinuousLinearMap.comp
              toSymFockLIE.toLinearIsometry.toContinuousLinearMap))))
    have hadj_eq : (compOp φ)† = T_cand := by
      refine hom_ext_scalarKer fun w ↦ ?_
      rw [compOp_adjoint_scalarKer hφ_bdd w, scalarKer_eq (φ w)]
      dsimp [T_cand]
      rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      change toSymFockLIE.symm (expVec (toConj (φ w))) =
        c • toSymFockLIE.symm
          (weylOp y₂ (secondQuantContraction₂ (conjCLM A) hA_conj_lt.le
            (weylOp y₁ (toSymFockLIE (RKHS.scalarKer (SegalBargmann H₁) w)))))
      rw [toSymFockLIE_scalarKer, weylOp_expVec, map_smul, secondQuantContraction₂_expVec,
        map_smul, weylOp_expVec, smul_smul, map_smul, smul_smul]
      have hvec : toConj w + y₁ = toConj (w - w₀) := by
        ext; simp [y₁, sub_eq_add_neg]
      have hvec2 : conjCLM A (toConj (w - w₀)) + y₂ = toConj (φ w) := by
        ext
        change A (w - w₀) + (b + A w₀) = φ w
        rw [map_sub, hφ_eq w]
        abel
      rw [hvec, hvec2]
      conv_lhs => rw [← one_smul ℂ (toSymFockLIE.symm (expVec (toConj (φ w))))]
      congr 1
      dsimp [c, y₁, y₂]
      rw [norm_toConj, norm_neg, norm_toConj, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_zero]
      congr 1
      have h2 : ⟪A (w - w₀), b + A w₀⟫_ℂ =
          ⟪-(A w₀), b + A w₀⟫_ℂ + ⟪w, w₀⟫_ℂ := by
        rw [map_sub, inner_sub_left, sub_eq_neg_add, inner_neg_left]
        congr 1
        calc ⟪A w, b + A w₀⟫_ℂ = ⟪w, (A†) (b + A w₀)⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right A w _).symm
          _ = ⟪w, (A†) b + (A† ∘L A) w₀⟫_ℂ := by rw [map_add]; rfl
          _ = ⟪w, w₀⟫_ℂ := by
              have hw₀' : (A†) b + (A† ∘L A) w₀ = w₀ := by
                have := congrArg (fun x ↦ x + (A† ∘L A) w₀) hw₀
                simpa [add_comm] using this.symm
              rw [hw₀']
      have h3 : ⟪w, -w₀⟫_ℂ = -⟪w, w₀⟫_ℂ := inner_neg_right w w₀
      rw [h2, h3]
      push_cast
      ring
    have hT_comp : IsCompactOperator T_cand := by
      dsimp [T_cand]
      have hsq_comp := isCompactOperator_secondQuantContraction₂ hA_conj_lt hA_conj_comp
      exact ((((hsq_comp.comp_clm (weylOp y₁).toLinearIsometry.toContinuousLinearMap).comp_clm
        toSymFockLIE.toLinearIsometry.toContinuousLinearMap).clm_comp
        (weylOp y₂).toLinearIsometry.toContinuousLinearMap).clm_comp
        toSymFockLIE.symm.toLinearIsometry.toContinuousLinearMap).smul c
    have hadj_comp : IsCompactOperator ((compOp φ)†) := by
      rw [hadj_eq]
      exact hT_comp
    exact ContinuousLinearMap.isCompactOperator_adjoint_iff.mp hadj_comp

/-- **Carswell–MacCluer–Schuster Compactness Characterization**: when `H₁` is
finite-dimensional over `ℂ` and `IsBoundedCompSymbol φ`, `compOp φ` is compact if and only if
`φ z = A z + b` with `‖A‖ < 1`. -/
theorem isCompactOperator_compOp_iff_finiteDimensional {H₁ : Type u₁} {H₂ : Type u₂}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {φ : H₁ → H₂} (hφ : IsBoundedCompSymbol φ) :
    IsCompactOperator (compOp φ) ↔
      ∃ (A : H₁ →L[ℂ] H₂) (b : H₂), ‖A‖ < 1 ∧ ∀ z : H₁, φ z = A z + b := by
  have : CompleteSpace H₁ := FiniteDimensional.completeSpace ℂ H₁
  rw [isCompactOperator_compOp_iff hφ]
  exact ⟨fun ⟨A, b, _, hA_lt, hφ_eq⟩ ↦ ⟨A, b, hA_lt, hφ_eq⟩,
    fun ⟨A, b, hA_lt, hφ_eq⟩ ↦ ⟨A, b, isCompactOperator_of_locallyCompactSpace_rng A, hA_lt, hφ_eq⟩⟩

/-- Concrete non-vacuity check on `H₁ = H₂ = ℂ`: the zero symbol `φ z = 0` induces a compact
composition operator on `SegalBargmann ℂ`. -/
theorem isCompactOperator_compOp_zero_complex :
    IsCompactOperator (compOp (fun _ : ℂ ↦ (0 : ℂ))) := by
  have hφ_bdd : IsBoundedCompSymbol (fun _ : ℂ ↦ (0 : ℂ)) :=
    (isBoundedCompSymbol_iff _).mpr ⟨0, 0, by simp, ⟨0, by simp⟩, fun _ ↦ by simp⟩
  exact (isCompactOperator_compOp_iff hφ_bdd).mpr
    ⟨0, 0, isCompactOperator_zero, by simp, fun _ ↦ by simp⟩

end CompactCompOp

end SegalBargmann

end SymmetricFock
end
