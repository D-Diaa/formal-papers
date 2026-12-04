/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.KreinRutman.InvariantAlgebra
public import PaperLib.Analysis.Spectral.CollectivelyCompact

import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence

/-!
# The Schwartz–Frobenius Decomposition on `Lᵖ(μ)`

This module develops measurable-partition multiplicity additivity, the atom characterization on
`invariantSigmaAlgebra`, and the Schwartz (1961) Frobenius decomposition for compact positive
operators on real `Lᵖ(μ)` spaces (`1 ≤ p < ∞`, `[SigmaFinite μ]`):

1. **Measurable-partition multiplicity additivity**: Boolean-algebra `ν`-approximation with
   Anselone collective compactness extends multiplicity and spectral-radius splitting to arbitrary
   finite measurable partitions in `invariantSigmaAlgebra T`.
2. **Atoms of `invariantSigmaAlgebra T`**: `MeasureTheory.Lp.IsSigmaAtom T B` characterizes
   `μ`-atoms inside `invariantSigmaAlgebra T`, proves `B =ᵐ[μ] U₊ \ U₋` for `T`-invariant
   `U₋ ⊆ U₊`, and deduces that `restrictCompressOp T B _` is ideal-irreducible on
   `Lp ℝ p (μ.restrict B)`.
3. **Schwartz (1961) Frobenius decomposition**:
   `MeasureTheory.Lp.exists_frobeniusDecomposition` and `MeasureTheory.Lp.FrobeniusDecomposition`
   construct an at most countable pairwise disjoint collection `(Ω_i)_{i ∈ I}` of
   `IsSigmaAtom T` blocks with `0 < gelfandRadius (compressOp T (Ω_i) _)`, quasinilpotent
   complement `Ω₀ = (⋃ i, Ω_i)ᶜ`, finite-support algebraic multiplicity additivity for all
   nonnegative `η : Lp ℝ ∞ μ`, spectral-radius supremum formula, and top-eigenvalue
   multiplicity equality
   `{i : I | gelfandRadius (compressOp T (Ω_i) _) = gelfandRadius T}.ncard = finrank ...`.

## Main declarations

* `MeasureTheory.Lp.finrank_maxGenEigenspace_eq_sum_of_partition`,
  `MeasureTheory.Lp.gelfandRadius_eq_sup_of_partition`
* `MeasureTheory.Lp.IsSigmaAtom`, `MeasureTheory.Lp.isSigmaAtom_def`,
  `MeasureTheory.Lp.isIdealIrreducible_restrictCompressOp_of_isSigmaAtom`
* `MeasureTheory.Lp.exists_frobeniusDecomposition`,
  `MeasureTheory.Lp.FrobeniusDecomposition`,
  `MeasureTheory.Lp.nonempty_frobeniusDecomposition`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal BigOperators

namespace MeasureTheory.Lp

section PartitionMultiplicity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma exists_partition_approx_ae [SigmaFinite μ]
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {m : ℕ} (hm : 0 < m)
    {E : Fin m → Set Ω} (hE : ∀ j, MeasurableSet[invariantSigmaAlgebra T] (E j))
    (hdisj : Pairwise (Function.onFun Disjoint E)) (hcov : (⋃ j, E j) = Set.univ) :
    ∃ B : ℕ → Fin m → Set Ω, (∀ n j, IsBooleanAtomUnion T (B n j)) ∧
      (∀ n, Pairwise (Function.onFun Disjoint (B n))) ∧ (∀ n, (⋃ j, B n j) = Set.univ) ∧
      (∀ j, ∀ᵐ x ∂μ, Tendsto (fun n ↦ (B n j).indicator (fun _ ↦ (1 : ℝ)) x) atTop
        (𝓝 ((E j).indicator (fun _ ↦ (1 : ℝ)) x))) := by
  classical
  rcases exists_isFiniteMeasure_absolutelyContinuous μ with ⟨ν, hν_fin, hμν, -⟩
  have hA_ex : ∀ n : ℕ, ∀ j : Fin m, ∃ A : Set Ω, IsBooleanAtomUnion T A ∧
      ν (symmDiff (E j) A) < (2 : ℝ≥0∞)⁻¹ ^ n := fun n j ↦
    exists_booleanAtomUnion_symmDiff_lt (hE j) _ (ENNReal.pow_pos (by simp) n)
  choose A hA_bool hA_lt using hA_ex
  let D : ℕ → Fin m → Set Ω := fun n j ↦
    A n j \ ⋃ k ∈ Finset.univ.filter (fun k : Fin m ↦ k < j), A n k
  let B : ℕ → Fin m → Set Ω := fun n j ↦
    if j.val = 0 then D n j ∪ (⋃ k : Fin m, A n k)ᶜ else D n j
  have hD_bool (n : ℕ) (j : Fin m) : IsBooleanAtomUnion T (D n j) :=
    (hA_bool n j).diff (isBooleanAtomUnion_finset_biUnion _ fun k _ ↦ hA_bool n k)
  have hU_bool (n : ℕ) : IsBooleanAtomUnion T (⋃ k : Fin m, A n k) := by
    rw [show (⋃ k : Fin m, A n k) = ⋃ k ∈ Finset.univ, A n k by ext x; simp]
    exact isBooleanAtomUnion_finset_biUnion _ fun k _ ↦ hA_bool n k
  have hB_bool (n : ℕ) (j : Fin m) : IsBooleanAtomUnion T (B n j) := by
    dsimp only [B]; split_ifs
    · exact (hD_bool n j).union (isBooleanAtomUnion_compl (hU_bool n))
    · exact hD_bool n j
  have hB_disj (n : ℕ) : Pairwise (Function.onFun Disjoint (B n)) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hxj hxi (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hj0 : j.val ≠ 0 := by omega
    have hxjD : x ∈ D n j := by simpa [B, hj0] using hxj
    have hxi_not : x ∉ A n i := fun hmem ↦
      hxjD.2 (Set.mem_iUnion₂.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hmem⟩)
    dsimp only [B] at hxi; split_ifs at hxi
    · rcases hxi with hxiD | hxiC
      · exact hxi_not hxiD.1
      · exact hxiC (Set.mem_iUnion.mpr ⟨j, hxjD.1⟩)
    · exact hxi_not hxi.1
  have hB_cov (n : ℕ) : (⋃ j, B n j) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hex : ∃ j : Fin m, x ∈ A n j
    · obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image
        (Finset.univ.filter fun j : Fin m ↦ x ∈ A n j) id
        (let ⟨j, hj⟩ := hex; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
      refine ⟨j₀, ?_⟩
      have hxD : x ∈ D n j₀ := ⟨(Finset.mem_filter.mp hj₀).2, fun hmem ↦ by
        obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hmem
        exact absurd (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk⟩))
          (not_le_of_gt (Finset.mem_filter.mp hk).2)⟩
      dsimp only [B]; split_ifs <;> simp [hxD]
    · exact ⟨⟨0, hm⟩, by simp only [B, ↓reduceIte, Set.mem_union, Set.mem_compl_iff,
        Set.mem_iUnion]; exact Or.inr hex⟩
  have hsymm_bound (n : ℕ) (j : Fin m) :
      ν (symmDiff (E j) (B n j)) ≤ ∑ k : Fin m, ν (symmDiff (E k) (A n k)) := by
    have hsub : symmDiff (E j) (B n j) ⊆ ⋃ k : Fin m, symmDiff (E k) (A n k) := by
      intro x hx; by_contra hnone
      simp only [Set.mem_iUnion, Set.mem_symmDiff, not_exists, not_or, not_and, not_not] at hnone
      have heq_mem : ∀ k : Fin m, x ∈ E k ↔ x ∈ A n k :=
        fun k ↦ ⟨fun h1 ↦ (hnone k).1 h1, fun h2 ↦ (hnone k).2 h2⟩
      obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x : x ∈ ⋃ k, E k)
      have hxU : x ∈ ⋃ k : Fin m, A n k :=
        Set.mem_iUnion.mpr ⟨k₀, (heq_mem k₀).mp hk₀⟩
      have hsame : x ∈ B n j ↔ x ∈ E j := by
        have hBD : x ∈ B n j ↔ x ∈ D n j := by
          dsimp only [B]; split_ifs
          · exact ⟨fun h ↦ h.elim id fun hC ↦ False.elim (hC hxU), Or.inl⟩
          · exact Iff.rfl
        rw [hBD]
        refine ⟨fun ⟨hx1, _⟩ ↦ (heq_mem j).mpr hx1,
          fun hxE ↦ ⟨(heq_mem j).mp hxE, fun hmem ↦ ?_⟩⟩
        obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hmem
        exact Set.disjoint_left.mp (hdisj (Fin.ne_of_lt (Finset.mem_filter.mp hk).2))
          ((heq_mem k).mpr hxk) hxE
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        [exact h2 (hsame.mpr h1); exact h2 (hsame.mp h1)]
    exact (measure_mono hsub).trans ((measure_iUnion_le _).trans_eq (tsum_fintype _))
  refine ⟨B, hB_bool, hB_disj, hB_cov, fun j ↦ ae_tendsto_of_tsum_symmDiff_lt_top ?_ hμν⟩
  have hle : (∑' n : ℕ, ν (symmDiff (E j) (B n j))) ≤
      ∑' n : ℕ, ∑ _k : Fin m, ((2 : ℝ≥0∞)⁻¹ ^ n) :=
    tsum_le_tsum fun n ↦ (hsymm_bound n j).trans (Finset.sum_le_sum fun k _ ↦ (hA_lt n k).le)
  refine hle.trans_lt ?_
  have hconst : (∑' n : ℕ, ∑ _k : Fin m, ((2 : ℝ≥0∞)⁻¹ ^ n)) =
      (m : ℝ≥0∞) * ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n := by
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.tsum_mul_left]
  rw [hconst, ENNReal.tsum_geometric,
    show (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = 2 by rw [ENNReal.sub_eq_of_eq_add (by simp)
      (by simpa [one_div] using (ENNReal.add_halves 1).symm), inv_inv]]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) ENNReal.ofNat_lt_top

private lemma isCollectivelyCompact_comp_of_strong_tendsto {E_sp : Type*} [NormedAddCommGroup E_sp]
    [NormedSpace ℝ E_sp] {A S : ℕ → E_sp →L[ℝ] E_sp} {S₀ : E_sp →L[ℝ] E_sp}
    (hA : IsCollectivelyCompact (Set.range A)) (hS_norm : ∀ n, ‖S n‖ ≤ 1)
    (hS_lim : ∀ y, Tendsto (fun n ↦ S n y) atTop (𝓝 (S₀ y))) :
    IsCollectivelyCompact (Set.range fun n ↦ S n ∘L A n) := by
  classical
  rw [isCollectivelyCompact_iff] at hA ⊢; rw [Metric.totallyBounded_iff]; intro ε hε
  obtain ⟨t, htfin, ht⟩ := Metric.totallyBounded_iff.mp hA (ε / 4) (by linarith)
  have hN : ∀ y ∈ t, ∃ N : ℕ, ∀ n ≥ N, ‖S n y - S₀ y‖ < ε / 4 := fun y _ ↦
    Metric.tendsto_atTop.mp (tendsto_iff_norm_sub_tendsto_zero.mp (hS_lim y)) (ε / 4) (by linarith)
      |>.imp fun _ h n hn ↦ by simpa [Real.norm_eq_abs] using h n hn
  choose N_of hN_of using hN
  let N₀ : ℕ := htfin.toFinset.sup fun y ↦ if hy : y ∈ t then N_of y hy else 0
  let u : Set E_sp := (S₀ '' t) ∪ ⋃ n ∈ Finset.range N₀, (S n '' t)
  refine ⟨u,
    (htfin.image S₀).union ((Finset.finite_toSet _).biUnion fun n _ ↦ htfin.image (S n)),
    fun z hz ↦ ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, x, hx, rfl⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨y, hyt, hdy⟩ :=
    Set.mem_iUnion₂.mp (ht (Set.mem_biUnion (Set.mem_range_self n) ⟨x, hx, rfl⟩))
  rw [mem_ball_iff_norm] at hdy
  have hSn : ‖S n (A n x) - S n y‖ < ε / 4 := by
    calc ‖S n (A n x) - S n y‖ = ‖S n (A n x - y)‖ := by rw [← map_sub]
      _ ≤ ‖S n‖ * ‖A n x - y‖ := (S n).le_opNorm _
      _ ≤ 1 * ‖A n x - y‖ := mul_le_mul_of_nonneg_right (hS_norm n) (norm_nonneg _)
      _ < ε / 4 := by simpa using hdy
  by_cases hn : n < N₀
  · refine Set.mem_iUnion₂.mpr ⟨S n y, Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hn)
      ⟨y, hyt, rfl⟩), ?_⟩
    rw [mem_ball_iff_norm]; exact hSn.trans (by linarith)
  · have hle : N_of y hyt ≤ N₀ := by
      simpa [hyt] using Finset.le_sup (f := fun z ↦ if hz : z ∈ t then N_of z hz else 0)
        (htfin.mem_toFinset.mpr hyt)
    have hny : ‖S n y - S₀ y‖ < ε / 4 := hN_of y hyt n (hle.trans (not_lt.mp hn))
    refine Set.mem_iUnion₂.mpr ⟨S₀ y, Or.inl ⟨y, hyt, rfl⟩, ?_⟩
    rw [mem_ball_iff_norm]
    exact ((congrArg norm (by abel : S n (A n x) - S₀ y =
      (S n (A n x) - S n y) + (S n y - S₀ y))).trans_le (norm_add_le _ _)).trans_lt
      (by linarith)

private lemma isCollectivelyCompact_compressOp_of_ae (hp : p ≠ ∞)
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT : IsCompactOperator T) {E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) {E₀ : Set Ω} (hE₀ : MeasurableSet E₀)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ (E n).indicator (fun _ ↦ (1 : ℝ)) x) atTop
      (𝓝 (E₀.indicator (fun _ ↦ (1 : ℝ)) x))) :
    IsCollectivelyCompact (Set.range fun n ↦ compressOp T (E n) (hE n)) := by
  have hR : IsCollectivelyCompact
      (Set.range fun n ↦ T ∘L mInd (μ := μ) (p := p) (E n) (hE n)) := by
    refine (((isCollectivelyCompact_singleton_iff T).mpr hT).comp_bounded_right
      (𝒢 := Set.range fun n ↦ mInd (μ := μ) (p := p) (E n) (hE n))
      ⟨1, by rintro _ ⟨n, rfl⟩; exact norm_mInd_le (hE n)⟩).mono ?_
    rintro _ ⟨n, rfl⟩; exact ⟨T, rfl, _, ⟨n, rfl⟩, rfl⟩
  exact isCollectivelyCompact_comp_of_strong_tendsto hR (fun n ↦ norm_mInd_le (hE n))
    (tendsto_mulOp_linftyIndicator_of_ae hp hE hE₀ hae)

private lemma tendsto_compressOp_of_ae (hp : p ≠ ∞) (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) {E₀ : Set Ω}
    (hE₀ : MeasurableSet E₀)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ (E n).indicator (fun _ ↦ (1 : ℝ)) x) atTop
      (𝓝 (E₀.indicator (fun _ ↦ (1 : ℝ)) x))) (f : Lp ℝ p μ) :
    Tendsto (fun n ↦ compressOp T (E n) (hE n) f) atTop (𝓝 (compressOp T E₀ hE₀ f)) := by
  have hTf := (T.continuous.tendsto _).comp (tendsto_mulOp_linftyIndicator_of_ae hp hE hE₀ hae f)
  have hm := tendsto_mulOp_linftyIndicator_of_ae hp hE hE₀ hae (T (mInd E₀ hE₀ f))
  have hdiff : Tendsto (fun n ↦ mInd (μ := μ) (p := p) (E n) (hE n)
      (T (mInd (E n) (hE n) f) - T (mInd E₀ hE₀ f))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_mInd_apply_le (hE n) _)
      (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hTf))
  simpa only [compressOp_def, comp_apply, map_sub, sub_add_cancel, zero_add] using (hdiff.add hm)

private lemma tendsto_compressOp_complexify (hp : p ≠ ∞) (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) {E₀ : Set Ω}
    (hE₀ : MeasurableSet E₀)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ (E n).indicator (fun _ ↦ (1 : ℝ)) x) atTop
      (𝓝 (E₀.indicator (fun _ ↦ (1 : ℝ)) x)))
    (z : TauCeti.Complexification (Lp ℝ p μ)) :
    Tendsto (fun n ↦ (compressOp T (E n) (hE n)).complexify z) atTop
      (𝓝 ((compressOp T E₀ hE₀).complexify z)) := by
  rw [show (fun n ↦ (compressOp T (E n) (hE n)).complexify z) = fun n ↦
      (TauCeti.Complexification.equivProd _).symm
        (compressOp T (E n) (hE n) z.re, compressOp T (E n) (hE n) z.im) from
      funext fun n ↦ TauCeti.Complexification.ext (by simp) (by simp),
    show (compressOp T E₀ hE₀).complexify z =
      (TauCeti.Complexification.equivProd _).symm
        (compressOp T E₀ hE₀ z.re, compressOp T E₀ hE₀ z.im) from
      TauCeti.Complexification.ext (by simp) (by simp)]
  exact ((TauCeti.Complexification.equivProd _).symm.continuous.tendsto _).comp
    ((tendsto_compressOp_of_ae hp T hE hE₀ hae z.re).prodMk_nhds
      (tendsto_compressOp_of_ae hp T hE hE₀ hae z.im))

/-- Measurable-partition algebraic multiplicity additivity for `invariantSigmaAlgebra T`. -/
theorem finrank_maxGenEigenspace_eq_sum_of_partition [SigmaFinite μ] (hp : p ≠ ∞)
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT : IsCompactOperator T) {m : ℕ} (hm : 0 < m)
    (E : Fin m → Set Ω) (hE : ∀ j, MeasurableSet[invariantSigmaAlgebra T] (E j))
    (hdisj : Pairwise (Function.onFun Disjoint E)) (hcov : (⋃ j, E j) = Set.univ)
    {ν : ℂ} (hν : ν ≠ 0) :
    Module.finrank ℂ (Module.End.maxGenEigenspace T.complexify.toLinearMap ν) =
      ∑ j : Fin m, Module.finrank ℂ (Module.End.maxGenEigenspace
        (compressOp T (E j) (invariantSigmaAlgebra_le _ (hE j))).complexify.toLinearMap ν) := by
  classical
  obtain ⟨B, hB_bool, hB_disj, hB_cov, hB_ae⟩ := exists_partition_approx_ae hm hE hdisj hcov
  have hpiece : ∀ j : Fin m, ∀ᶠ n in atTop,
      Module.finrank ℂ (Module.End.maxGenEigenspace
        (compressOp T (B n j) (hB_bool n j).measurableSet).complexify.toLinearMap ν) =
      Module.finrank ℂ (Module.End.maxGenEigenspace
        (compressOp T (E j) (invariantSigmaAlgebra_le _ (hE j))).complexify.toLinearMap ν) := by
    intro j
    let A : ℕ → _ →L[ℂ] _ :=
      fun n ↦ (compressOp T (B n j) (hB_bool n j).measurableSet).complexify
    let A₀ : _ →L[ℂ] _ := (compressOp T (E j) (invariantSigmaAlgebra_le _ (hE j))).complexify
    have hA_cc : IsCollectivelyCompact (Set.range A) := by
      have hreal := isCollectivelyCompact_compressOp_of_ae hp hT
        (fun n ↦ (hB_bool n j).measurableSet) (invariantSigmaAlgebra_le _ (hE j)) (hB_ae j)
      exact (show Set.range A = ContinuousLinearMap.complexify ''
        Set.range (fun n ↦ compressOp T (B n j) (hB_bool n j).measurableSet) by
          ext; simp [A]) ▸ hreal.complexify
    have hA₀_c : IsCompactOperator A₀ :=
      (compressOp_isCompactOperator hT (invariantSigmaAlgebra_le _ (hE j))).complexify
    have hlim := tendsto_compressOp_complexify hp T (fun n ↦ (hB_bool n j).measurableSet)
      (invariantSigmaAlgebra_le _ (hE j)) (hB_ae j)
    by_cases hνs : ν ∈ spectrum ℂ A₀
    · have hS_fin : ((spectrum ℂ T.complexify ∪ spectrum ℂ A₀) ∩
          {z : ℂ | ‖ν‖ / 2 ≤ ‖z‖}).Finite :=
        ((_root_.IsCompactOperator.finite_spectrum_norm_ge hT.complexify
            (half_pos (norm_pos_iff.mpr hν))).union
          (_root_.IsCompactOperator.finite_spectrum_norm_ge hA₀_c
            (half_pos (norm_pos_iff.mpr hν)))).subset
          fun z ⟨hz, hzn⟩ ↦ hz.imp (fun h ↦ ⟨h, hzn⟩) (fun h ↦ ⟨h, hzn⟩)
      let S_off : Finset ℂ := (hS_fin.toFinset).erase ν
      let r : ℝ := min (‖ν‖ / 3) (if hS : S_off.Nonempty then
        (S_off.image fun z ↦ dist ν z).min' (hS.image _) / 2 else 1)
      have hr0 : 0 < r := by
        refine lt_min (by positivity) ?_; split_ifs with hS
        · obtain ⟨z₀, hz₀, hdz₀⟩ :=
            Finset.mem_image.mp (Finset.min'_mem (S_off.image fun z ↦ dist ν z) (hS.image _))
          exact half_pos (hdz₀ ▸ dist_pos.mpr (Ne.symm (Finset.ne_of_mem_erase hz₀)))
        · exact one_pos
      have hr_half : r < ‖ν‖ / 2 :=
        (min_le_left _ _).trans_lt (by linarith [norm_pos_iff.mpr hν])
      have hball_not : ∀ z ∈ Metric.closedBall ν r,
          z ∈ spectrum ℂ T.complexify ∪ spectrum ℂ A₀ → z = ν := fun z hzb hzs ↦ by
        by_contra hne
        have hzn : ‖ν‖ / 2 ≤ ‖z‖ := by
          rw [Metric.mem_closedBall, _root_.dist_eq_norm] at hzb
          have := norm_sub_norm_le ν z; linarith [norm_sub_rev z ν]
        have hzS : z ∈ S_off :=
          Finset.mem_erase.mpr ⟨hne, hS_fin.mem_toFinset.mpr ⟨hzs, hzn⟩⟩
        have hle := Finset.min'_le _ _ (Finset.mem_image_of_mem (fun w ↦ dist ν w) hzS)
        have hdr : r ≤ dist ν z / 2 :=
          (min_le_right _ _).trans (by
            have hne' : S_off.Nonempty := ⟨z, hzS⟩
            simp only [hne', ↓reduceDIte]; linarith)
        have hdz : dist ν z ≤ r := dist_comm ν z ▸ Metric.mem_closedBall.mp hzb
        linarith [dist_pos.mpr (Ne.symm hne)]
      have hiso : Metric.closedBall ν r ∩ spectrum ℂ A₀ = {ν} := by
        ext z; exact ⟨fun ⟨hzb, hzs⟩ ↦ hball_not z hzb (Or.inr hzs),
          fun hz ↦ by subst hz; exact ⟨Metric.mem_closedBall_self hr0.le, hνs⟩⟩
      obtain ⟨α₀, hα₀⟩ := exists_hasAscent_of_isCompactOperator hA₀_c hν
      filter_upwards [eventually_sum_algebraicMultiplicity_ball_eq hA_cc hA₀_c hlim hν
          hνs hr0 hiso hα₀] with n ⟨W, hW, hWne, hWsum⟩
      have hAn_sub :
          spectrum ℂ (A n) \ {0} ⊆ spectrum ℂ T.complexify \ {0} :=
        fun μ ⟨hμs, hμ0⟩ ↦ by
        refine ⟨(mem_spectrum_iff_finrank_maxGenEigenspace_ne_zero hT.complexify hμ0).mpr
          ?_, hμ0⟩
        rw [finrank_maxGenEigenspace_eq_sum_of_isBooleanAtomUnion_partition hT (B n)
          (hB_bool n) (hB_disj n) (hB_cov n) hμ0]
        have hpos : 0 < Module.finrank ℂ (Module.End.maxGenEigenspace (A n).toLinearMap μ) :=
          Nat.pos_of_ne_zero <| (mem_spectrum_iff_finrank_maxGenEigenspace_ne_zero
            (hA_cc.isCompactOperator (Set.mem_range_self n)) hμ0).mp hμs
        exact Nat.ne_of_gt <| lt_of_lt_of_le hpos <| Finset.single_le_sum (f := fun k ↦
          Module.finrank ℂ (Module.End.maxGenEigenspace
            (compressOp T (B n k) (hB_bool n k).measurableSet).complexify.toLinearMap μ))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have hW_eq : W = {ν} := by
        refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hWne, fun μ hμ ↦ ?_⟩
        have hμ_mem : μ ∈ spectrum ℂ (A n) ∩ Metric.ball ν r := hW ▸ hμ
        have hμ0 : μ ≠ 0 := fun h0 ↦ by
          have := Metric.mem_ball.mp hμ_mem.2
          rw [h0, dist_zero_left] at this; linarith
        exact hball_not μ (Metric.ball_subset_closedBall hμ_mem.2)
          (Or.inl (hAn_sub ⟨hμ_mem.1, hμ0⟩).1)
      have hAn_c := hA_cc.isCompactOperator (Set.mem_range_self n)
      obtain ⟨αn, hαn⟩ := exists_hasAscent_of_isCompactOperator hAn_c hν
      have hsum := hWsum (fun _ ↦ αn) fun μ' hμ' ↦ by
        have hμ'_eq : μ' = ν := Finset.mem_singleton.mp (hW_eq ▸ hμ')
        subst hμ'_eq; exact hαn
      rw [hW_eq, Finset.sum_singleton, ← hαn.finrank_maxGenEigenspace_eq_algebraicMultiplicity,
        ← hα₀.finrank_maxGenEigenspace_eq_algebraicMultiplicity] at hsum
      exact hsum
    · filter_upwards [eventually_spectrum_subset_of_isOpen hA_cc hA₀_c hlim
          isOpen_compl_singleton (Set.subset_compl_singleton_iff.mpr hνs)] with n hn
      have hAn_c := hA_cc.isCompactOperator (Set.mem_range_self n)
      have h1 : Module.finrank ℂ (Module.End.maxGenEigenspace (A n).toLinearMap ν) = 0 :=
        not_ne_iff.mp <| (mem_spectrum_iff_finrank_maxGenEigenspace_ne_zero hAn_c hν).not.mp
          (fun h ↦ hn h rfl)
      have h2 : Module.finrank ℂ (Module.End.maxGenEigenspace A₀.toLinearMap ν) = 0 :=
        not_ne_iff.mp <| (mem_spectrum_iff_finrank_maxGenEigenspace_ne_zero hA₀_c hν).not.mp hνs
      exact h1.trans h2.symm
  obtain ⟨n, hn⟩ := (eventually_all.mpr hpiece).exists
  rw [finrank_maxGenEigenspace_eq_sum_of_isBooleanAtomUnion_partition hT (B n) (hB_bool n)
    (hB_disj n) (hB_cov n) hν]
  exact Finset.sum_congr rfl fun j _ ↦ hn j

private lemma exists_delta_norm_mulOp_comp_lt (hp : p ≠ ∞)
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT : IsCompactOperator T) (ν : Measure Ω)
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Set Ω, ∀ hB : MeasurableSet B, ν.real B < δ →
      ‖mInd (μ := μ) (p := p) B hB ∘L T‖ < ε := by
  by_contra hnot; push Not at hnot
  choose B hB hB_lt hB_norm using fun n : ℕ ↦ hnot ((2⁻¹ : ℝ) ^ n) (by positivity)
  have hsum : (∑' n : ℕ, ν (symmDiff ∅ (B n))) < ∞ := by
    have hle :
        (∑' n : ℕ, ν (symmDiff ∅ (B n))) ≤ ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n :=
      tsum_le_tsum fun n ↦ by
        have hlt : ν.real (B n) ≤ (2⁻¹ : ℝ) ^ n := (hB_lt n).le
        have hle' : ENNReal.ofReal (ν.real (B n)) ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ n) :=
          ENNReal.ofReal_le_ofReal hlt
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν (B n)),
          ENNReal.ofReal_pow (by positivity)] at hle'
        simpa [Set.symmDiff_def] using hle'.trans_eq (by simp)
    refine hle.trans_lt ?_
    rw [ENNReal.tsum_geometric,
      show (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = 2 by rw [ENNReal.sub_eq_of_eq_add (by simp)
        (by simpa [one_div] using (ENNReal.add_halves 1).symm), inv_inv]]
    exact ENNReal.ofNat_lt_top
  have hae := ae_tendsto_of_tsum_symmDiff_lt_top hsum hμν
  have hlim0 : ∀ f : Lp ℝ p μ,
      Tendsto (fun n ↦ mInd (μ := μ) (p := p) (B n) (hB n) f) atTop (𝓝 0) := fun f ↦ by
    have h0 := tendsto_mulOp_linftyIndicator_of_ae hp hB MeasurableSet.empty hae f
    rw [mInd_empty, zero_apply] at h0; exact h0
  have hnorm0 := tendsto_comp_zero_of_isCompactOperator (fun n ↦ norm_mInd_le (hB n)) hlim0 T hT
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm0 ε hε
  have hN0 := hN N le_rfl
  rw [dist_zero_right] at hN0
  exact absurd (hB_norm N) (not_le_of_gt hN0)

/-- Measurable-partition spectral-radius supremum formula for `invariantSigmaAlgebra T`. -/
theorem gelfandRadius_eq_sup_of_partition [SigmaFinite μ] (hp : p ≠ ∞)
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT : IsCompactOperator T) {m : ℕ} (hm : 0 < m)
    (E : Fin m → Set Ω) (hE : ∀ j, MeasurableSet[invariantSigmaAlgebra T] (E j))
    (hdisj : Pairwise (Function.onFun Disjoint E)) (hcov : (⋃ j, E j) = Set.univ) :
    gelfandRadius T = Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun j : Fin m ↦
      gelfandRadius (compressOp T (E j) (invariantSigmaAlgebra_le _ (hE j))) := by
  classical
  obtain ⟨B, hB_bool, _, hB_cov, hB_ae⟩ := exists_partition_approx_ae hm hE hdisj hcov
  have hlim (j : Fin m) : Tendsto (fun n ↦
      gelfandRadius (compressOp T (B n j) (hB_bool n j).measurableSet)) atTop
      (𝓝 (gelfandRadius (compressOp T (E j) (invariantSigmaAlgebra_le _ (hE j))))) :=
    tendsto_gelfandRadius_real_of_isCollectivelyCompact
      (isCollectivelyCompact_compressOp_of_ae hp hT (fun n ↦ (hB_bool n j).measurableSet)
        (invariantSigmaAlgebra_le _ (hE j)) (hB_ae j))
      (compressOp_isCompactOperator hT (invariantSigmaAlgebra_le _ (hE j)))
      (tendsto_compressOp_of_ae hp T (fun n ↦ (hB_bool n j).measurableSet)
        (invariantSigmaAlgebra_le _ (hE j)) (hB_ae j))
  have hconst : Tendsto (fun _ : ℕ ↦ gelfandRadius T) atTop
      (𝓝 (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun j : Fin m ↦
        gelfandRadius (compressOp T (E j) (invariantSigmaAlgebra_le _ (hE j))))) := by
    have hsup : Tendsto
        (fun n ↦ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun j : Fin m ↦
          gelfandRadius (compressOp T (B n j) (hB_bool n j).measurableSet)) atTop
        (𝓝 (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun j : Fin m ↦
          gelfandRadius (compressOp T (E j) (invariantSigmaAlgebra_le _ (hE j))))) := by
      have hmax : ∀ (s : Finset (Fin m)) (hs : s.Nonempty) (f : Fin m → ℕ → ℝ)
          (g : Fin m → ℝ), (∀ j ∈ s, Tendsto (f j) atTop (𝓝 (g j))) →
          Tendsto (fun n ↦ s.sup' hs fun j ↦ f j n) atTop (𝓝 (s.sup' hs g)) := by
        intro s hs f g hf
        induction hs using Finset.Nonempty.cons_induction with
        | singleton a => simpa using hf a (Finset.mem_singleton_self a)
        | cons a s ha hs' ih =>
          rw [Finset.sup'_cons hs']
          exact ((hf a (Finset.mem_cons_self a s)).max
            (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))).congr fun n ↦
              (Finset.sup'_cons hs' _).symm
      exact hmax Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩ _ _ fun j _ ↦ hlim j
    exact hsup.congr fun n ↦
      (gelfandRadius_eq_sup_of_isBooleanAtomUnion_partition hT hm (B n) (hB_bool n)
        (hB_cov n)).symm
  exact tendsto_nhds_unique tendsto_const_nhds hconst

end PartitionMultiplicity

/-! ### Part 3: `invariantSigmaAlgebra` atoms and Schwartz (1961) Frobenius decomposition -/

section FrobeniusDecomposition

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A measurable set `A : Set Ω` is a *`T`-invariant atom* (`IsSigmaAtom T A`) if `A` is
measurable with respect to `invariantSigmaAlgebra T`, has positive measure `0 < μ A`, and cannot
be split in `invariantSigmaAlgebra T` into two subsets of positive measure. -/
@[expose]
def IsSigmaAtom (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (A : Set Ω) : Prop :=
  MeasurableSet[invariantSigmaAlgebra T] A ∧ 0 < μ A ∧
    ∀ E : Set Ω, MeasurableSet[invariantSigmaAlgebra T] E → μ (A ∩ E) = 0 ∨ μ (A \ E) = 0

theorem isSigmaAtom_def (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (A : Set Ω) :
    IsSigmaAtom T A = (MeasurableSet[invariantSigmaAlgebra T] A ∧ 0 < μ A ∧
      ∀ E : Set Ω, MeasurableSet[invariantSigmaAlgebra T] E →
        μ (A ∩ E) = 0 ∨ μ (A \ E) = 0) := rfl

private lemma exists_invariant_sandwich_of_isSigmaAtom (hp : p ≠ ∞)
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {A : Set Ω} (hA : IsSigmaAtom T A)
    (ν : Measure Ω) [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    ∃ Atop Abot : Set Ω, IsTInvariantSet T Atop ∧ IsTInvariantSet T Abot ∧
      ν (A \ Atop) = 0 ∧ ν (A ∩ Abot) = 0 ∧ (Atop \ Abot) =ᵐ[μ] A := by
  have hnull (S : Set Ω) : μ S = 0 ↔ ν S = 0 := ⟨fun h ↦ hνμ h, fun h ↦ hμν h⟩
  have hνA_pos : 0 < ν A := pos_iff_ne_zero.mpr (mt (hnull A).mpr hA.2.1.ne')
  let ℱ₁ : Set (Set Ω) := {B | IsTInvariantSet T B ∧ ν (A \ B) = 0}
  let m₁ : ℝ := sInf (ν.real '' ℱ₁)
  have hne₁ : (ν.real '' ℱ₁).Nonempty :=
    ⟨ν.real Set.univ, Set.univ, ⟨isTInvariantSet_univ T, by simp⟩, rfl⟩
  have hB_ex : ∀ n : ℕ, ∃ B ∈ ℱ₁, ν.real B < m₁ + (n + 1 : ℝ)⁻¹ := fun n ↦ by
    obtain ⟨_, ⟨B, hB, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne₁
      (lt_add_of_pos_right m₁ (inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)))
    exact ⟨B, hB, hlt⟩
  choose B hB_mem hB_lt using hB_ex
  let Atop : Set Ω := ⋂ n, B n
  have hAtop_inv : IsTInvariantSet T Atop := IsTInvariantSet.iInter hp fun n ↦ (hB_mem n).1
  have hAtop_diff : ν (A \ Atop) = 0 := by
    rw [show A \ Atop = ⋃ n, (A \ B n) by ext x; simp [Atop]]
    exact measure_iUnion_null fun n ↦ (hB_mem n).2
  have hAtop_min (C : Set Ω) (hC : IsTInvariantSet T C) (hAC : ν (A \ C) = 0) :
      ν (Atop \ C) = 0 := by
    have hAC_mem : Atop ∩ C ∈ ℱ₁ := ⟨hAtop_inv.inter hC, by
      rw [show A \ (Atop ∩ C) = (A \ Atop) ∪ (A \ C) by ext x; simp; tauto]
      exact measure_union_null hAtop_diff hAC⟩
    have hm_le : m₁ ≤ ν.real (Atop ∩ C) :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩ ⟨Atop ∩ C, hAC_mem, rfl⟩
    have hlim_top : Tendsto (fun n : ℕ ↦ m₁ + (n + 1 : ℝ)⁻¹) atTop (𝓝 m₁) := by
      simpa using (tendsto_const_nhds (x := m₁)).add
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
    have hAtop_le : ν.real Atop ≤ m₁ := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_top
      (Eventually.of_forall fun n ↦ (measureReal_mono (Set.iInter_subset B n)).trans (hB_lt n).le)
    have hsplit : ν.real (Atop ∩ C) + ν.real (Atop \ C) = ν.real Atop := by
      have h := congrArg ENNReal.toReal (measure_inter_add_sdiff Atop hC.1 (μ := ν))
      rwa [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at h
    have h0 : ν.real (Atop \ C) = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
    rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top ν _)] at h0
  let ℱ₂ : Set (Set Ω) := {C | IsTInvariantSet T C ∧ ν (A ∩ C) = 0}
  let m₂ : ℝ := sSup (ν.real '' ℱ₂)
  have hne₂ : (ν.real '' ℱ₂).Nonempty :=
    ⟨ν.real ∅, ∅, ⟨isTInvariantSet_empty T, by simp⟩, rfl⟩
  have hC_ex : ∀ n : ℕ, ∃ C ∈ ℱ₂, m₂ - (n + 1 : ℝ)⁻¹ < ν.real C := fun n ↦ by
    obtain ⟨_, ⟨C, hC, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne₂
      (sub_lt_self m₂ (inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)))
    exact ⟨C, hC, hlt⟩
  choose C hC_mem hC_lt using hC_ex
  let Abot : Set Ω := ⋃ n, C n
  have hAbot_inv : IsTInvariantSet T Abot := IsTInvariantSet.iUnion hp fun n ↦ (hC_mem n).1
  have hAbot_inter : ν (A ∩ Abot) = 0 := by
    rw [show A ∩ Abot = ⋃ n, (A ∩ C n) by ext x; simp [Abot]]
    exact measure_iUnion_null fun n ↦ (hC_mem n).2
  have hAbot_max (B : Set Ω) (hB : IsTInvariantSet T B) (hAB : ν (A ∩ B) = 0) :
      ν (B \ Abot) = 0 := by
    have hAB_mem : Abot ∪ B ∈ ℱ₂ := ⟨hAbot_inv.union hB, by
      rw [show A ∩ (Abot ∪ B) = (A ∩ Abot) ∪ (A ∩ B) by ext x; simp; tauto]
      exact measure_union_null hAbot_inter hAB⟩
    have hle_m : ν.real (Abot ∪ B) ≤ m₂ := le_csSup
      ⟨ν.real Set.univ, by
        rintro _ ⟨C, _, rfl⟩; exact measureReal_mono (Set.subset_univ C)⟩
      ⟨Abot ∪ B, hAB_mem, rfl⟩
    have hlim_bot : Tendsto (fun n : ℕ ↦ m₂ - (n + 1 : ℝ)⁻¹) atTop (𝓝 m₂) := by
      simpa using (tendsto_const_nhds (x := m₂)).sub
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
    have hm_le : m₂ ≤ ν.real Abot := le_of_tendsto_of_tendsto hlim_bot tendsto_const_nhds
      (Eventually.of_forall fun n ↦ (hC_lt n).le.trans (measureReal_mono (Set.subset_iUnion C n)))
    have hsplit : ν.real Abot + ν.real (B \ Abot) = ν.real (Abot ∪ B) := by
      rw [← Set.union_sdiff_self, measureReal_union disjoint_sdiff_self_right
        (hB.1.diff hAbot_inv.1)]
    have h0 : ν.real (B \ Abot) = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
    rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top ν _)] at h0
  let D : Set Ω := Atop \ Abot
  have hD_dich : ∀ S : Set Ω, MeasurableSet[invariantSigmaAlgebra T] S →
      ν (D ∩ S) = 0 ∨ ν (D \ S) = 0 := fun S hS ↦ by
    rw [invariantSigmaAlgebra_def] at hS
    refine MeasurableSpace.generateFrom_induction {B : Set Ω | IsTInvariantSet T B}
      (fun S _ ↦ ν (D ∩ S) = 0 ∨ ν (D \ S) = 0) ?_ ?_ ?_ ?_ S hS
    · intro B (hB : IsTInvariantSet T B) _
      rcases hA.2.2 B (measurableSet_invariantSigmaAlgebra_of_isTInvariantSet hB) with h1 | h2
      · have hsub : D ∩ B ⊆ B \ Abot := fun _ hx ↦ ⟨hx.2, hx.1.2⟩
        exact Or.inl (measure_mono_null hsub (hAbot_max B hB ((hnull _).mp h1)))
      · have hsub : D \ B ⊆ Atop \ B := fun _ hx ↦ ⟨hx.1.1, hx.2⟩
        exact Or.inr (measure_mono_null hsub (hAtop_min B hB ((hnull _).mp h2)))
    · exact Or.inl (by simp)
    · intro S _ hS_dich; rwa [← Set.sdiff_eq, Set.sdiff_compl, or_comm]
    · intro f _ hf
      by_cases hall : ∀ n, ν (D ∩ f n) = 0
      · exact Or.inl (by rw [Set.inter_iUnion]; exact measure_iUnion_null hall)
      · push Not at hall; obtain ⟨n, hn⟩ := hall
        have hsub : D \ ⋃ k, f k ⊆ D \ f n :=
          fun _ hx ↦ ⟨hx.1, fun hu ↦ hx.2 (Set.mem_iUnion.mpr ⟨n, hu⟩)⟩
        exact Or.inr (measure_mono_null hsub ((hf n).resolve_left hn))
  have hA_sub_D : ν (A \ D) = 0 := measure_mono_null (fun x ⟨hxA, hxD⟩ ↦ by
      by_cases hx1 : x ∈ Atop
      · by_cases hx2 : x ∈ Abot
        · exact Or.inr ⟨hxA, hx2⟩
        · exact False.elim (hxD ⟨hx1, hx2⟩)
      · exact Or.inl ⟨hxA, hx1⟩) (measure_union_null hAtop_diff hAbot_inter)
  have hD_sub_A : ν (D \ A) = 0 := (hD_dich A hA.1).resolve_left fun h0 ↦ by
    have hle : ν A ≤ ν (A ∩ D) + ν (A \ D) :=
      (measure_mono (fun x hx ↦ by
        by_cases h : x ∈ D <;> simp [hx])).trans (measure_union_le _ _)
    rw [Set.inter_comm, h0, hA_sub_D, zero_add] at hle; exact hνA_pos.not_ge hle
  exact ⟨Atop, Abot, hAtop_inv, hAbot_inv, hAtop_diff, hAbot_inter,
    ae_eq_set.mpr ⟨(hnull _).mpr hD_sub_A, (hnull _).mpr hA_sub_D⟩⟩

private lemma mulOp_sdiff_comp_mulOp_inter_eq_zero
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {A E : Set Ω} (hAm : MeasurableSet A) (hE : MeasurableSet E)
    (hcomp : mInd (μ := μ.restrict A) (p := p) Eᶜ hE.compl ∘L restrictCompressOp T A hAm ∘L
      mInd (μ := μ.restrict A) (p := p) E hE = 0) :
    mInd (μ := μ) (p := p) (A \ E) (hAm.diff hE) ∘L T ∘L
      mInd (μ := μ) (p := p) (A ∩ E) (hAm.inter hE) = 0 := by
  let ι := extendByZeroB (p := p) (μ := μ) A hAm
  let R := MeasureTheory.LpToLpRestrictCLM Ω ℝ ℝ μ p A
  have h0 : ι ∘L (mInd (μ := μ.restrict A) (p := p) Eᶜ hE.compl ∘L restrictCompressOp T A hAm ∘L
      mInd (μ := μ.restrict A) (p := p) E hE) ∘L R = 0 := by
    rw [hcomp, zero_comp, comp_zero]
  rw [restrictCompressOp_def] at h0
  simp only [ι, R, comp_assoc] at h0
  have hL1 : mInd (μ := μ) (p := p) (A \ E) (hAm.diff hE) =
      ι ∘L mInd (μ := μ.restrict A) (p := p) Eᶜ hE.compl ∘L R := by
    rw [extendByZeroB_comp_mulOp_comp_restrict hAm hE.compl]
    exact mInd_eq_of_eq _ _ (by ext x; simp [Set.sdiff_eq])
  rw [hL1, ← extendByZeroB_comp_mulOp_comp_restrict (p := p) (μ := μ) hAm hE]
  simp only [ι, R, comp_assoc]
  exact h0

private lemma mInd_comp_comp_mInd_eq_zero_of_isTInvariantSet
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {C X Y : Set Ω} (hC : IsTInvariantSet T C)
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (hXC : X ⊆ Cᶜ) (hYC : Y ⊆ C) :
    mInd (μ := μ) (p := p) X hX ∘L T ∘L mInd Y hY = 0 := by
  have h1 := mInd_sub_eq (μ := μ) (p := p) hX hC.1.compl hXC
  have h2 : mInd (μ := μ) (p := p) C hC.1 ∘L mInd Y hY = mInd Y hY := by
    rw [mInd_comm]; exact mInd_sub_eq hY hC.1 hYC
  calc mInd (μ := μ) (p := p) X hX ∘L T ∘L mInd Y hY
      = (mInd X hX ∘L mInd Cᶜ hC.1.compl) ∘L T ∘L (mInd C hC.1 ∘L mInd Y hY) := by rw [h1, h2]
    _ = mInd X hX ∘L (mInd Cᶜ hC.1.compl ∘L T ∘L mInd C hC.1) ∘L mInd Y hY := by
        simp only [comp_assoc]
    _ = 0 := by rw [hC.2, zero_comp, comp_zero]

private lemma isTInvariantSet_inter_union_of_sandwich
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {A E Atop Abot : Set Ω}
    (hAm : MeasurableSet A) (hE : MeasurableSet E)
    (hAtop_inv : IsTInvariantSet T Atop) (hAbot_inv : IsTInvariantSet T Abot)
    (hDA_ae : (Atop \ Abot) =ᵐ[μ] A)
    (hcomp_lift : mInd (μ := μ) (p := p) (A \ E) (hAm.diff hE) ∘L T ∘L
      mInd (μ := μ) (p := p) (A ∩ E) (hAm.inter hE) = 0) :
    IsTInvariantSet T ((A ∩ E) ∪ Abot) := by
  let S : Set Ω := (A ∩ E) ∪ Abot
  have hS_meas : MeasurableSet S := (hAm.inter hE).union hAbot_inv.1
  rw [isTInvariantSet_iff hS_meas]
  change mInd (μ := μ) (p := p) Sᶜ hS_meas.compl ∘L T ∘L mInd S hS_meas = 0
  rw [mInd_union_eq (hAm.inter hE) hAbot_inv.1, comp_add, comp_add]
  have t2 : mInd (μ := μ) (p := p) Sᶜ hS_meas.compl ∘L T ∘L
      mInd (Abot \ (A ∩ E)) (hAbot_inv.1.diff (hAm.inter hE)) = 0 :=
    mInd_comp_comp_mInd_eq_zero_of_isTInvariantSet hAbot_inv hS_meas.compl _
      (Set.compl_subset_compl.mpr Set.subset_union_right) Set.sdiff_subset
  have hm1 := hS_meas.compl.inter hAtop_inv.1.compl
  have hm2 := hS_meas.compl.inter hAtop_inv.1
  have hSc_split : mInd (μ := μ) (p := p) Sᶜ hS_meas.compl =
      mInd (Sᶜ ∩ Atopᶜ) hm1 + mInd (Sᶜ ∩ Atop) hm2 := by
    have heq1 : Sᶜ = (Sᶜ ∩ Atopᶜ) ∪ (Sᶜ ∩ Atop) := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      by_cases h : x ∈ Atop <;> simp [h]
    have heq2 : (Sᶜ ∩ Atop) \ (Sᶜ ∩ Atopᶜ) = Sᶜ ∩ Atop := by
      ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h' ↦ h'.2 h.2⟩⟩
    rw [mInd_eq_of_eq hS_meas.compl (hm1.union hm2) heq1, mInd_union_eq hm1 hm2,
      mInd_eq_of_eq (hm2.diff hm1) hm2 heq2]
  have t1a : mInd (μ := μ) (p := p) (Sᶜ ∩ Atopᶜ) hm1 ∘L T ∘L
      mInd (A ∩ E) (hAm.inter hE) = 0 := by
    have hAE_ind : mInd (μ := μ) (p := p) (A ∩ E) (hAm.inter hE) =
        mInd ((Atop \ Abot) ∩ E) ((hAtop_inv.1.diff hAbot_inv.1).inter hE) :=
      congrArg (Lp.mulOp (E := ℝ) (p := p))
        (linftyIndicator_congr_ae (hAm.inter hE) _ (hDA_ae.symm.inter .rfl))
    rw [hAE_ind]
    exact mInd_comp_comp_mInd_eq_zero_of_isTInvariantSet hAtop_inv hm1 _
      Set.inter_subset_right (Set.inter_subset_left.trans Set.sdiff_subset)
  have t1b : mInd (μ := μ) (p := p) (Sᶜ ∩ Atop) hm2 ∘L T ∘L
      mInd (A ∩ E) (hAm.inter hE) = 0 := by
    have hScA : Sᶜ ∩ Atop =ᵐ[μ] A \ E := hDA_ae.mono fun x hx ↦ by
      simp only [S, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff] at hx ⊢
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hx.mp ⟨h2, fun hb ↦ h1 (Or.inr hb)⟩,
          fun hE' ↦ h1 (Or.inl ⟨hx.mp ⟨h2, fun hb ↦ h1 (Or.inr hb)⟩, hE'⟩)⟩,
        fun ⟨hA', hE'⟩ ↦ ⟨fun hS ↦ hS.elim (fun h ↦ hE' h.2) (hx.mpr hA').2, (hx.mpr hA').1⟩⟩
    rw [show mInd (μ := μ) (p := p) (Sᶜ ∩ Atop) hm2 = mInd (A \ E) (hAm.diff hE) from
      congrArg (Lp.mulOp (E := ℝ) (p := p)) (linftyIndicator_congr_ae hm2 (hAm.diff hE) hScA)]
    exact hcomp_lift
  rw [t2, add_zero, hSc_split, add_comp, t1a, t1b, add_zero]

/-- **Irreducibility on `invariantSigmaAlgebra` atoms**: if `A` is a `T`-invariant atom
(`IsSigmaAtom T A`) for a positive operator `T` on `Lp ℝ p μ` (`1 ≤ p < ∞`,
`[SigmaFinite μ]`), then `restrictCompressOp T A _` is ideal-irreducible on
`Lp ℝ p (μ.restrict A)`. -/
theorem isIdealIrreducible_restrictCompressOp_of_isSigmaAtom [SigmaFinite μ] (hp : p ≠ ∞)
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT : IsPositiveLinearMap T) {A : Set Ω}
    (hA : IsSigmaAtom T A) :
    IsIdealIrreducible (restrictCompressOp T A (invariantSigmaAlgebra_le _ hA.1)) := by
  have hAm : MeasurableSet A := invariantSigmaAlgebra_le _ hA.1
  rw [isIdealIrreducible_iff_forall_indicator hp]
  refine ⟨isPositiveLinearMap_restrictCompressOp hT hAm, fun E hE hμE hμEc hcomp ↦ ?_⟩
  rcases exists_isFiniteMeasure_absolutelyContinuous μ with ⟨ν, hν_fin, hμν, hνμ⟩
  obtain ⟨Atop, Abot, hAtop_inv, hAbot_inv, _, hAbot_inter, hDA_ae⟩ :=
    exists_invariant_sandwich_of_isSigmaAtom hp hA ν hμν hνμ
  have hE_pos : 0 < μ (A ∩ E) := by rwa [Measure.restrict_apply hE, Set.inter_comm] at hμE
  have hEc_pos : 0 < μ (A \ E) := by
    rwa [Measure.restrict_apply hE.compl, Set.inter_comm, ← Set.sdiff_eq] at hμEc
  have hS_inv := isTInvariantSet_inter_union_of_sandwich hAm hE hAtop_inv hAbot_inv hDA_ae
    (mulOp_sdiff_comp_mulOp_inter_eq_zero hAm hE hcomp)
  rcases hA.2.2 ((A ∩ E) ∪ Abot)
      (measurableSet_invariantSigmaAlgebra_of_isTInvariantSet hS_inv) with h0 | h0
  · refine hE_pos.ne' (le_antisymm ?_ bot_le)
    exact h0 ▸ measure_mono fun x hx ↦ ⟨hx.1, Or.inl hx⟩
  · have h_sub : μ (A \ E) ≤ μ (A \ ((A ∩ E) ∪ Abot)) + μ (A ∩ Abot) := by
      refine (measure_mono (fun x hx ↦ ?_)).trans (measure_union_le _ _)
      by_cases hx2 : x ∈ Abot
      · exact Or.inr ⟨hx.1, hx2⟩
      · exact Or.inl ⟨hx.1, fun hS ↦ hS.elim (fun h ↦ hx.2 h.2) hx2⟩
    rw [h0, hμν hAbot_inter, add_zero] at h_sub
    exact hEc_pos.ne' (le_antisymm h_sub bot_le)

private lemma exists_subset_nuReal_lt_of_no_atom {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (ν : Measure Ω) [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hνμ : ν ≪ μ)
    {Ω_na : Set Ω} (h_no_atom : ∀ B ⊆ Ω_na, ¬ IsSigmaAtom T B) :
    ∀ {R : Set Ω}, R ⊆ Ω_na → MeasurableSet[invariantSigmaAlgebra T] R → 0 < ν.real R →
      ∀ δ : ℝ, 0 < δ → ∃ E ⊆ R,
        MeasurableSet[invariantSigmaAlgebra T] E ∧ 0 < ν.real E ∧ ν.real E < δ := by
  suffices hhalf :
      ∀ R, R ⊆ Ω_na → MeasurableSet[invariantSigmaAlgebra T] R → 0 < ν.real R →
      ∃ E ⊆ R, MeasurableSet[invariantSigmaAlgebra T] E ∧
        0 < ν.real E ∧ ν.real E ≤ ν.real R / 2 by
    intro R hR hRm hRpos δ hδ
    have hlim : Tendsto (fun k : ℕ ↦ ν.real R / (2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
    suffices ∀ m : ℕ, ∀ S, S ⊆ Ω_na → MeasurableSet[invariantSigmaAlgebra T] S →
        0 < ν.real S → ∃ E ⊆ S, MeasurableSet[invariantSigmaAlgebra T] E ∧
          0 < ν.real E ∧ ν.real E ≤ ν.real S / 2 ^ m by
      obtain ⟨E, hES, hEm, hEpos, hEle⟩ := this k R hR hRm hRpos
      exact ⟨E, hES, hEm, hEpos, hEle.trans_lt hk⟩
    intro m; induction m with
    | zero => intro S _ hSm hSpos; exact ⟨S, Subset.rfl, hSm, hSpos, by simp⟩
    | succ m ih =>
      intro S hS hSm hSpos
      obtain ⟨E₁, hE₁S, hE₁m, hE₁pos, hE₁le⟩ := hhalf S hS hSm hSpos
      obtain ⟨E₂, hE₂E₁, hE₂m, hE₂pos, hE₂le⟩ :=
        ih E₁ (hE₁S.trans hS) hE₁m hE₁pos
      refine ⟨E₂, hE₂E₁.trans hE₁S, hE₂m, hE₂pos, hE₂le.trans ?_⟩
      rw [pow_succ', ← div_div]; exact div_le_div_of_nonneg_right hE₁le (by positivity)
  intro R hR hRm hRpos
  have hμR : 0 < μ R := pos_iff_ne_zero.mpr fun h0 ↦
    hRpos.ne' (by rw [measureReal_def, hνμ h0]; simp)
  have hnot : ¬ IsSigmaAtom T R := h_no_atom R hR
  simp only [IsSigmaAtom, hRm, hμR, true_and, not_forall, not_or] at hnot
  obtain ⟨F, hFm, h1, h2⟩ := hnot
  have hν1 : 0 < ν.real (R ∩ F) :=
    ENNReal.toReal_pos (fun h0 ↦ h1 (hμν h0)) (measure_ne_top ν _)
  have hν2 : 0 < ν.real (R \ F) :=
    ENNReal.toReal_pos (fun h0 ↦ h2 (hμν h0)) (measure_ne_top ν _)
  have hadd : ν.real (R ∩ F) + ν.real (R \ F) = ν.real R := by
    have h := congrArg ENNReal.toReal
      (measure_inter_add_sdiff R (invariantSigmaAlgebra_le _ hFm) (μ := ν))
    rwa [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at h
  by_cases hle : ν.real (R ∩ F) ≤ ν.real (R \ F)
  · exact ⟨R ∩ F, Set.inter_subset_left, hRm.inter hFm, hν1, by linarith⟩
  · exact ⟨R \ F, Set.sdiff_subset, hRm.diff hFm, hν2, by linarith⟩

private lemma exists_partition_atomless_lt {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (ν : Measure Ω) [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hνμ : ν ≪ μ)
    {Ω_na : Set Ω} (hΩ_na : MeasurableSet[invariantSigmaAlgebra T] Ω_na)
    (h_no_atom : ∀ B ⊆ Ω_na, ¬ IsSigmaAtom T B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (P : Fin k → Set Ω),
      (∀ j, MeasurableSet[invariantSigmaAlgebra T] (P j)) ∧
      Pairwise (Function.onFun Disjoint P) ∧
      (⋃ j, P j) = Ω_na ∧ (∀ j, ν.real (P j) < δ) := by
  classical
  let sOf : Set Ω → ℝ := fun R ↦ sSup {x : ℝ | ∃ E ⊆ R,
    MeasurableSet[invariantSigmaAlgebra T] E ∧ ν.real E < δ ∧ x = ν.real E}
  have hsOf_bdd (R : Set Ω) : BddAbove {x : ℝ | ∃ E ⊆ R,
      MeasurableSet[invariantSigmaAlgebra T] E ∧ ν.real E < δ ∧ x = ν.real E} :=
    ⟨δ, by rintro _ ⟨_, _, _, hlt, rfl⟩; exact hlt.le⟩
  have hsOf_ne (R : Set Ω) : {x : ℝ | ∃ E ⊆ R,
      MeasurableSet[invariantSigmaAlgebra T] E ∧ ν.real E < δ ∧ x = ν.real E}.Nonempty :=
    ⟨0, ∅, Set.empty_subset R, @MeasurableSet.empty _ (invariantSigmaAlgebra T),
      by simpa using hδ, by simp⟩
  have hstep (R : Set Ω) : ∃ P : Set Ω, P ⊆ R ∧
      (MeasurableSet[invariantSigmaAlgebra T] R → MeasurableSet[invariantSigmaAlgebra T] P) ∧
      ν.real P < δ ∧ (0 < sOf R → sOf R / 2 < ν.real P) := by
    by_cases hs : 0 < sOf R
    · obtain ⟨_, ⟨E, hER, hEm, hElt, rfl⟩, hhalf⟩ :=
        exists_lt_of_lt_csSup (hsOf_ne R) (half_lt_self hs)
      exact ⟨E, hER, fun _ ↦ hEm, hElt, fun _ ↦ hhalf⟩
    · exact ⟨∅, Set.empty_subset R, fun _ ↦ @MeasurableSet.empty _ (invariantSigmaAlgebra T),
        by simpa using hδ, fun h ↦ False.elim (hs h)⟩
  choose pick hpick_sub hpick_meas hpick_lt hpick_half using hstep
  let seq : ℕ → Set Ω × Set Ω := Nat.rec (pick Ω_na, Ω_na \ pick Ω_na)
    fun _ p ↦ (pick p.2, p.2 \ pick p.2)
  let P_seq : ℕ → Set Ω := fun n ↦ (seq n).1
  let R_seq : ℕ → Set Ω := fun n ↦ if n = 0 then Ω_na else (seq (n - 1)).2
  have hR_succ (n : ℕ) : R_seq (n + 1) = R_seq n \ P_seq n := by
    cases n <;> simp [R_seq, P_seq, seq]
  have hP_sub (n : ℕ) : P_seq n ⊆ R_seq n := by
    cases n <;> [exact hpick_sub Ω_na; exact hpick_sub _]
  have hR_meas (n : ℕ) : MeasurableSet[invariantSigmaAlgebra T] (R_seq n) := by
    induction n with
    | zero => simpa [R_seq] using hΩ_na
    | succ n ih =>
      rw [hR_succ]; cases n <;> [exact ih.diff (hpick_meas Ω_na hΩ_na);
        exact ih.diff (hpick_meas _ (by simpa [R_seq] using ih))]
  have hP_meas (n : ℕ) : MeasurableSet[invariantSigmaAlgebra T] (P_seq n) := by
    cases n with
    | zero => exact hpick_meas Ω_na hΩ_na
    | succ n => exact hpick_meas _ (by simpa [R_seq] using hR_meas (n + 1))
  have hP_lt (n : ℕ) : ν.real (P_seq n) < δ := by
    cases n <;> [exact hpick_lt Ω_na; exact hpick_lt _]
  have hR_sub (n : ℕ) : R_seq n ⊆ Ω_na := by
    induction n with
    | zero => simp [R_seq]
    | succ n ih => rw [hR_succ]; exact Set.sdiff_subset.trans ih
  have hR_anti : Antitone R_seq := antitone_nat_of_succ_le fun n ↦ by
    rw [hR_succ]; exact Set.sdiff_subset
  have hP_disj : Pairwise (Function.onFun Disjoint P_seq) := fun i j hij ↦ by
    wlog hlt : i < j generalizing i j
    · exact (this j i (Ne.symm hij) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij))).symm
    rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    exact (hR_succ i ▸ hR_anti (Nat.succ_le_of_lt hlt) (hP_sub j hxj)).2 hxi
  have hstop : ∃ N : ℕ, ν.real (R_seq N) < δ := by
    by_contra hnot; push Not at hnot
    let R_inf : Set Ω := ⋂ n, R_seq n
    have hR_inf_meas : MeasurableSet[invariantSigmaAlgebra T] R_inf := MeasurableSet.iInter hR_meas
    have hlim_R : Tendsto (fun n ↦ ν.real (R_seq n)) atTop (𝓝 (ν.real R_inf)) :=
      (ENNReal.continuousAt_toReal (measure_ne_top ν R_inf)).tendsto.comp
        (tendsto_measure_iInter_atTop (μ := ν)
          (fun n ↦ (invariantSigmaAlgebra_le _ (hR_meas n)).nullMeasurableSet)
          hR_anti ⟨0, measure_ne_top ν _⟩)
    obtain ⟨E, hER, hEm, hEpos, hElt⟩ :=
      exists_subset_nuReal_lt_of_no_atom ν hμν hνμ h_no_atom
        ((Set.iInter_subset R_seq 0).trans (hR_sub 0)) hR_inf_meas
        (hδ.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds hlim_R
          (Eventually.of_forall hnot)))
        δ hδ
    have hP_ge (n : ℕ) : ν.real E / 2 < ν.real (P_seq n) := by
      have hEle : ν.real E ≤ sOf (R_seq n) :=
        le_csSup (hsOf_bdd (R_seq n)) ⟨E, hER.trans (Set.iInter_subset R_seq n), hEm, hElt, rfl⟩
      have hpick_gt := hpick_half (R_seq n) (hEpos.trans_le hEle)
      have hEq : pick (R_seq n) = P_seq n := by cases n <;> simp [P_seq, R_seq, seq]
      rw [hEq] at hpick_gt; linarith
    have hsum_P (N : ℕ) : ∑ n ∈ Finset.range N, ν.real (P_seq n) ≤ ν.real Set.univ := by
      rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ hP_disj hij)
        (fun n _ ↦ invariantSigmaAlgebra_le _ (hP_meas n))]
      exact measureReal_mono (Set.subset_univ _)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (ν.real Set.univ / (ν.real E / 2))
    have hN_mul : ν.real Set.univ < (N : ℝ) * (ν.real E / 2) :=
      (div_lt_iff₀ (by positivity : 0 < ν.real E / 2)).mp hN_gt
    have hsum_gt : (N : ℝ) * (ν.real E / 2) ≤ ∑ n ∈ Finset.range N, ν.real (P_seq n) := by
      simpa using Finset.sum_le_sum (s := Finset.range N) fun n _ ↦ (hP_ge n).le
    linarith [hsum_P N, hN_mul, hsum_gt]
  obtain ⟨N, hN_lt⟩ := hstop
  let P : Fin (N + 1) → Set Ω := fun j ↦ if j.val < N then P_seq j.val else R_seq N
  refine ⟨N + 1, P, fun j ↦ ?_, fun i j hij ↦ ?_, ?_, fun j ↦ ?_⟩
  · dsimp only [P]; split_ifs <;> [exact hP_meas j.val; exact hR_meas N]
  · wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    have hj_le : i.val < N := lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.isLt)
    by_cases hjN : j.val < N
    · simpa [P, hj_le, hjN, Function.onFun] using
        hP_disj (Fin.val_strictMono.lt_iff_lt.mpr hlt).ne
    · simp only [P, hj_le, hjN, Function.onFun, Set.disjoint_left]; intro x hxi hxR
      exact (hR_succ i.val ▸ hR_anti (Nat.succ_le_of_lt hj_le) hxR).2 hxi
  · ext x; constructor
    · intro hx; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      dsimp only [P] at hj; split_ifs at hj <;> [exact hR_sub j.val (hP_sub j.val hj);
        exact hR_sub N hj]
    · intro hx
      by_cases hxR : x ∈ R_seq N
      · exact Set.mem_iUnion.mpr ⟨Fin.last N, by simp [P, hxR]⟩
      · have hex : ∃ n < N, x ∈ P_seq n := by
          by_contra hall; push Not at hall
          have hmem : ∀ n ≤ N, x ∈ R_seq n := fun n hn ↦ by
            induction n with
            | zero => simpa [R_seq] using hx
            | succ n ih => rw [hR_succ]; exact ⟨ih (Nat.le_of_succ_le hn), hall n hn⟩
          exact hxR (hmem N le_rfl)
        obtain ⟨n, hn, hxn⟩ := hex
        exact Set.mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_of_lt hn⟩, by simp [P, hn, hxn]⟩
  · dsimp only [P]; split_ifs <;> [exact hP_lt j.val; exact hN_lt]

private lemma exists_maximal_disjoint_isSigmaAtom {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (ν : Measure Ω) [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    ∃ ℱ₀ : Set (Set Ω), (∀ B ∈ ℱ₀, IsSigmaAtom T B) ∧
      ℱ₀.PairwiseDisjoint id ∧ ℱ₀.Countable ∧
      MeasurableSet[invariantSigmaAlgebra T] (⋃ B ∈ ℱ₀, B)ᶜ ∧
      (∀ B ⊆ (⋃ C ∈ ℱ₀, C)ᶜ, ¬ IsSigmaAtom T B) := by
  let famP : Set (Set (Set Ω)) :=
    {ℱ | (∀ B ∈ ℱ, IsSigmaAtom T B) ∧ ℱ.PairwiseDisjoint id}
  obtain ⟨ℱ₀, ⟨hℱ₀_atom, hℱ₀_disj⟩, hℱ₀_max⟩ :=
    zorn_subset famP fun c hcP hc_chain ↦ ⟨⋃₀ c,
      ⟨fun B ⟨ℱ, hℱc, hBℱ⟩ ↦ (hcP hℱc).1 B hBℱ, fun A hA B hB hne ↦ by
        obtain ⟨ℱ₁, hℱ₁c, hA₁⟩ := hA; obtain ⟨ℱ₂, hℱ₂c, hB₂⟩ := hB
        rcases hc_chain.total hℱ₁c hℱ₂c with h12 | h21
        · exact (hcP hℱ₂c).2 (h12 hA₁) hB₂ hne
        · exact (hcP hℱ₁c).2 hA₁ (h21 hB₂) hne⟩,
      fun ℱ hℱ ↦ Set.subset_sUnion_of_mem hℱ⟩
  have hℱ₀_count : ℱ₀.Countable := by
    have hsub :
        ℱ₀ ⊆ ⋃ n : ℕ, {B ∈ ℱ₀ | (n + 1 : ℝ)⁻¹ ≤ ν.real B} := fun B hB ↦ by
      have hBpos : 0 < ν.real B := ENNReal.toReal_pos
        (fun h0 ↦ (hℱ₀_atom B hB).2.1.ne' (hμν h0)) (measure_ne_top ν _)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hBpos
      exact Set.mem_iUnion.mpr ⟨n, hB, by simpa [one_div] using hn.le⟩
    refine (Set.countable_iUnion fun n : ℕ ↦ ?_).mono hsub
    by_contra hinf
    have hinf' : {B ∈ ℱ₀ | (n + 1 : ℝ)⁻¹ ≤ ν.real B}.Infinite :=
      fun hf ↦ hinf hf.countable
    obtain ⟨s, hs_sub, hs_card⟩ :=
      hinf'.exists_subset_card_eq (Nat.floor (ν.real Set.univ * (n + 1)) + 1)
    have hsum_le : ∑ B ∈ s, ν.real B ≤ ν.real Set.univ := by
      have heq := measureReal_biUnion_finset (μ := ν) (f := id)
        (fun A hA B hB hne ↦ hℱ₀_disj (hs_sub hA).1 (hs_sub hB).1 hne)
        (fun B hB ↦ invariantSigmaAlgebra_le _ (hℱ₀_atom B (hs_sub hB).1).1)
      simp only [id_eq] at heq; rw [← heq]; exact measureReal_mono (Set.subset_univ _)
    have hsum_ge : (s.card : ℝ) * (n + 1 : ℝ)⁻¹ ≤ ∑ B ∈ s, ν.real B := by
      simpa using Finset.sum_le_sum (s := s) fun B hB ↦ (hs_sub hB).2
    have hfloor : ν.real Set.univ * (n + 1) < (s.card : ℝ) := by
      rw [hs_card]; push_cast; exact Nat.lt_floor_add_one _
    have h1 : ν.real Set.univ < (s.card : ℝ) * (n + 1 : ℝ)⁻¹ := by
      rwa [← lt_div_iff₀ (by positivity : (0 : ℝ) < n + 1), div_eq_mul_inv] at hfloor
    linarith
  refine ⟨ℱ₀, hℱ₀_atom, hℱ₀_disj, hℱ₀_count,
    (MeasurableSet.biUnion hℱ₀_count fun B hB ↦ (hℱ₀_atom B hB).1).compl,
    fun B hBΩ hBa ↦ ?_⟩
  have hB_notin : B ∉ ℱ₀ := fun hBℱ ↦ by
    have hBe : B = ∅ :=
      Set.eq_empty_of_subset_empty fun x hx ↦ hBΩ hx (Set.mem_biUnion hBℱ hx)
    simpa [hBe] using hBa.2.1
  have hins : insert B ℱ₀ ∈ famP := ⟨fun A hA ↦ hA.elim (· ▸ hBa) (hℱ₀_atom A),
    hℱ₀_disj.insert fun A hA _ ↦ Set.disjoint_left.mpr fun x hxB hxA ↦
      hBΩ hxB (Set.mem_biUnion hA hxA)⟩
  exact hB_notin ((hℱ₀_max hins (Set.subset_insert B ℱ₀)) (Set.mem_insert B ℱ₀))

private lemma exists_finset_exhaust_nuReal {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (ν : Measure Ω) [IsFiniteMeasure ν] {J : Type*} [Countable J] (G : J → Set Ω)
    (hGm : ∀ j, MeasurableSet[invariantSigmaAlgebra T] (G j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset J, ν.real ((⋃ j, G j) \ ⋃ j ∈ F, G j) < δ := by
  classical
  by_cases hJ : IsEmpty J
  · exact ⟨∅, by simp [hδ]⟩
  rw [not_isEmpty_iff] at hJ; obtain ⟨e, he_surj⟩ := exists_surjective_nat J
  let U : ℕ → Set Ω := fun N ↦ ⋃ j ∈ (Finset.range N).image e, G j
  have hU_eq : (⋃ N, U N) = ⋃ j, G j := by
    ext x; simp only [U, Set.mem_iUnion, Finset.mem_image, Finset.mem_range, exists_prop]
    refine ⟨fun ⟨_, j, ⟨_, _, _⟩, hx⟩ ↦ ⟨j, hx⟩, fun ⟨j, hx⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := he_surj j; exact ⟨n + 1, j, ⟨n, Nat.lt_succ_self n, hn⟩, hx⟩
  have hmono : Monotone U := fun a b hab x hx ↦ by
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
    exact Set.mem_iUnion₂.mpr ⟨e n, Finset.mem_image_of_mem e
      (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hn) hab)), hxj⟩
  have hlim : Tendsto (fun N ↦ ν.real (⋃ j, G j) - ν.real (U N)) atTop (𝓝 0) := by
    have ht_real : Tendsto (fun N ↦ ν.real (U N)) atTop (𝓝 (ν.real (⋃ j, G j))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp
        (hU_eq ▸ tendsto_measure_iUnion_atTop hmono)
    simpa using (tendsto_const_nhds (x := ν.real (⋃ j, G j))).sub ht_real
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  refine ⟨(Finset.range N).image e, ?_⟩
  have hsub : U N ⊆ ⋃ j, G j := Set.iUnion₂_subset fun j _ ↦ Set.subset_iUnion G j
  have hmU : MeasurableSet (U N) :=
    MeasurableSet.biUnion (Finset.countable_toSet ((Finset.range N).image e)) fun j _ ↦
      invariantSigmaAlgebra_le _ (hGm j)
  rw [measureReal_def, measure_sdiff hsub hmU.nullMeasurableSet (measure_ne_top ν _),
    ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top ν _)]
  exact hN

private def frobeniusPart {Ω : Type*} {I ℱ_zero : Type*} (A : I → Set Ω)
    (F : Finset I) (F_z : Finset ℱ_zero) (valZ : ℱ_zero → Set Ω)
    {k_na : ℕ} (P_na : Fin k_na → Set Ω) :
    F ⊕ F_z ⊕ Fin k_na ⊕ Bool → Set Ω
  | Sum.inl i => A i.1
  | Sum.inr (Sum.inl B) => valZ B.1
  | Sum.inr (Sum.inr (Sum.inl b)) => P_na b
  | Sum.inr (Sum.inr (Sum.inr true)) => (⋃ i, A i) \ ⋃ i ∈ F, A i
  | Sum.inr (Sum.inr (Sum.inr false)) => (⋃ B, valZ B) \ ⋃ B ∈ F_z, valZ B

private lemma exists_frobenius_exhaust_partition {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (ν_m : Measure Ω) [IsFiniteMeasure ν_m] (hμν : μ ≪ ν_m) (hνμ : ν_m ≪ μ)
    {I ℱ_zero : Type*} [Countable I] [Countable ℱ_zero]
    (A : I → Set Ω) (hA_meas : ∀ i, MeasurableSet[invariantSigmaAlgebra T] (A i))
    (hA_disj : Pairwise (Function.onFun Disjoint A))
    (valZ : ℱ_zero → Set Ω) (hZ_meas : ∀ B, MeasurableSet[invariantSigmaAlgebra T] (valZ B))
    (hZ_disj : Pairwise (Function.onFun Disjoint valZ))
    {Ω_na : Set Ω} (hΩ_na_meas : MeasurableSet[invariantSigmaAlgebra T] Ω_na)
    (hΩ_na_no_atom : ∀ B ⊆ Ω_na, ¬ IsSigmaAtom T B)
    (h_reg12 : Disjoint (⋃ i, A i) (⋃ B, valZ B)) (h_reg13 : Disjoint (⋃ i, A i) Ω_na)
    (h_reg23 : Disjoint (⋃ B, valZ B) Ω_na)
    (hcov_univ : (⋃ i, A i) ∪ (⋃ B, valZ B) ∪ Ω_na = Set.univ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Finset I) (F_z : Finset ℱ_zero) (k_na : ℕ) (P_na : Fin k_na → Set Ω),
      (∀ b, MeasurableSet[invariantSigmaAlgebra T] (P_na b)) ∧
      (∀ b, ν_m.real (P_na b) < δ) ∧
      ν_m.real ((⋃ i, A i) \ ⋃ i ∈ F, A i) < δ ∧
      ν_m.real ((⋃ B, valZ B) \ ⋃ B ∈ F_z, valZ B) < δ ∧
      (∀ x, MeasurableSet[invariantSigmaAlgebra T] (frobeniusPart A F F_z valZ P_na x)) ∧
      Pairwise (Function.onFun Disjoint (frobeniusPart A F F_z valZ P_na)) ∧
      (⋃ x, frobeniusPart A F F_z valZ P_na x) = Set.univ ∧
      (⋃ b, P_na b) = Ω_na := by
  obtain ⟨F, hF⟩ := exists_finset_exhaust_nuReal (T := T) ν_m A hA_meas hδ
  obtain ⟨F_z, hFz⟩ := exists_finset_exhaust_nuReal (T := T) ν_m valZ hZ_meas hδ
  obtain ⟨k_na, P_na, hPm, hPd, hPc, hPlt⟩ :=
    exists_partition_atomless_lt ν_m hμν hνμ hΩ_na_meas hΩ_na_no_atom hδ
  have hP_sub : ∀ b, P_na b ⊆ Ω_na := fun b ↦ hPc ▸ Set.subset_iUnion P_na b
  refine ⟨F, F_z, k_na, P_na, hPm, hPlt, hF, hFz, ?_, ?_, ?_, hPc⟩
  · rintro (i | B | b | ⟨_ | _⟩)
    · exact hA_meas _
    · exact hZ_meas _
    · exact hPm _
    · exact (MeasurableSet.iUnion hZ_meas).diff
        (MeasurableSet.biUnion (Finset.countable_toSet F_z) fun B _ ↦ hZ_meas B)
    · exact (MeasurableSet.iUnion hA_meas).diff
        (MeasurableSet.biUnion (Finset.countable_toSet F) fun i _ ↦ hA_meas i)
  · intro x₁ x₂ hne
    rcases x₁ with i₁ | B₁ | b₁ | (_ | _) <;>
      rcases x₂ with i₂ | B₂ | b₂ | (_ | _) <;>
      dsimp only [Function.onFun, frobeniusPart] <;> try exact absurd rfl hne
    · exact hA_disj fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))
    · exact h_reg12.mono (Set.subset_iUnion A _) (Set.subset_iUnion valZ _)
    · exact h_reg13.mono (Set.subset_iUnion A _) (hP_sub _)
    · exact h_reg12.mono (Set.subset_iUnion A _) Set.sdiff_subset
    · exact Set.disjoint_left.mpr fun _ ha hb ↦ hb.2 (Set.mem_biUnion i₁.2 ha)
    · exact h_reg12.symm.mono (Set.subset_iUnion valZ _) (Set.subset_iUnion A _)
    · exact hZ_disj fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h))
    · exact h_reg23.mono (Set.subset_iUnion valZ _) (hP_sub _)
    · exact Set.disjoint_left.mpr fun _ ha hb ↦ hb.2 (Set.mem_biUnion B₁.2 ha)
    · exact h_reg12.symm.mono (Set.subset_iUnion valZ _) Set.sdiff_subset
    · exact h_reg13.symm.mono (hP_sub _) (Set.subset_iUnion A _)
    · exact h_reg23.symm.mono (hP_sub _) (Set.subset_iUnion valZ _)
    · exact hPd fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) h)
    · exact h_reg23.symm.mono (hP_sub _) Set.sdiff_subset
    · exact h_reg13.symm.mono (hP_sub _) Set.sdiff_subset
    · exact h_reg12.symm.mono Set.sdiff_subset (Set.subset_iUnion A _)
    · exact Set.disjoint_left.mpr fun _ ha hb ↦ ha.2 (Set.mem_biUnion B₂.2 hb)
    · exact h_reg23.mono Set.sdiff_subset (hP_sub _)
    · exact h_reg12.symm.mono Set.sdiff_subset Set.sdiff_subset
    · exact Set.disjoint_left.mpr fun _ ha hb ↦ ha.2 (Set.mem_biUnion i₂.2 hb)
    · exact h_reg12.mono Set.sdiff_subset (Set.subset_iUnion valZ _)
    · exact h_reg13.mono Set.sdiff_subset (hP_sub _)
    · exact h_reg12.mono Set.sdiff_subset Set.sdiff_subset
  · ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hz : z ∈ (⋃ i, A i) ∪ (⋃ B, valZ B) ∪ Ω_na := hcov_univ ▸ Set.mem_univ z
    rcases hz with (hxA | hxZ) | hzna
    · by_cases hxF : z ∈ ⋃ i ∈ F, A i
      · obtain ⟨i, hiF, hzi⟩ := Set.mem_iUnion₂.mp hxF; exact ⟨Sum.inl ⟨i, hiF⟩, hzi⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inr true)), ⟨hxA, hxF⟩⟩
    · by_cases hxFz : z ∈ ⋃ B ∈ F_z, valZ B
      · obtain ⟨B, hBFz, hzB⟩ := Set.mem_iUnion₂.mp hxFz
        exact ⟨Sum.inr (Sum.inl ⟨B, hBFz⟩), hzB⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inr false)), ⟨hxZ, hxFz⟩⟩
    · rw [← hPc] at hzna; obtain ⟨b, hzb⟩ := Set.mem_iUnion.mp hzna
      exact ⟨Sum.inr (Sum.inr (Sum.inl b)), hzb⟩

private lemma frobenius_complement_gelfandRadius_eq_zero [SigmaFinite μ] (hp : p ≠ ∞)
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT_comp : IsCompactOperator T)
    (ν_m : Measure Ω) [IsFiniteMeasure ν_m] (hμν : μ ≪ ν_m) (hνμ : ν_m ≪ μ)
    {I ℱ_zero : Type*} [Countable I] [Countable ℱ_zero]
    (A : I → Set Ω) (hA_meas : ∀ i, MeasurableSet[invariantSigmaAlgebra T] (A i))
    (hA_disj : Pairwise (Function.onFun Disjoint A))
    (valZ : ℱ_zero → Set Ω) (hZ_meas : ∀ B, MeasurableSet[invariantSigmaAlgebra T] (valZ B))
    (hZ_disj : Pairwise (Function.onFun Disjoint valZ))
    (hZ_zero : ∀ B, compressOp T (valZ B) (invariantSigmaAlgebra_le _ (hZ_meas B)) = 0)
    {Ω_na : Set Ω} (hΩ_na_meas : MeasurableSet[invariantSigmaAlgebra T] Ω_na)
    (hΩ_na_no_atom : ∀ B ⊆ Ω_na, ¬ IsSigmaAtom T B)
    (h_reg12 : Disjoint (⋃ i, A i) (⋃ B, valZ B)) (h_reg13 : Disjoint (⋃ i, A i) Ω_na)
    (h_reg23 : Disjoint (⋃ B, valZ B) Ω_na)
    (hΩ₀_meas : MeasurableSet[invariantSigmaAlgebra T] (⋃ i, A i)ᶜ)
    (hΩ₀_eq : (⋃ i, A i)ᶜ = (⋃ B, valZ B) ∪ Ω_na) :
    gelfandRadius (compressOp T (⋃ i, A i)ᶜ (invariantSigmaAlgebra_le _ hΩ₀_meas)) = 0 := by
  classical
  let Ω₀ := (⋃ i, A i)ᶜ
  let T₀ := compressOp T Ω₀ (invariantSigmaAlgebra_le _ hΩ₀_meas)
  have hT₀_comp : IsCompactOperator T₀ := compressOp_isCompactOperator hT_comp _
  have hinv_le : invariantSigmaAlgebra T ≤ invariantSigmaAlgebra T₀ :=
    MeasurableSpace.generateFrom_le fun B (hB : IsTInvariantSet T B) ↦
      measurableSet_invariantSigmaAlgebra_of_isTInvariantSet (isTInvariantSet_compressOp hB _)
  have hcov_univ : (⋃ i, A i) ∪ (⋃ B, valZ B) ∪ Ω_na = Set.univ := by
    rw [Set.union_assoc, ← hΩ₀_eq, Set.union_compl_self]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (gelfandRadius_nonneg T₀)
  rw [zero_add]
  obtain ⟨δ, hδ, hδ_bound⟩ := exists_delta_norm_mulOp_comp_lt hp hT_comp ν_m hμν hε
  obtain ⟨F, F_z, k_na, P_na, hPm, hPlt, _, hFz_tail, hEm, hEd, hEc, hPc⟩ :=
    exists_frobenius_exhaust_partition ν_m hμν hνμ A hA_meas hA_disj valZ hZ_meas hZ_disj
      hΩ_na_meas hΩ_na_no_atom h_reg12 h_reg13 h_reg23 hcov_univ hδ
  let ι := F ⊕ F_z ⊕ Fin k_na ⊕ Bool; let e := Fintype.equivFin ι
  have hm_pos : 0 < Fintype.card ι :=
    Fintype.card_pos_iff.mpr ⟨Sum.inr (Sum.inr (Sum.inr true))⟩
  rw [gelfandRadius_eq_sup_of_partition hp hT₀_comp hm_pos
    (frobeniusPart A F F_z valZ P_na ∘ e.symm)
    (fun j ↦ hinv_le _ (hEm _)) (fun i j hij ↦ hEd (e.symm.injective.ne hij))
    (by simpa [e.symm.surjective.iUnion_comp] using hEc)]
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  have hsub_le (B : Set Ω) (hB : MeasurableSet B) (hBΩ : B ⊆ Ω₀) (hBlt : ν_m.real B < δ) :
      gelfandRadius (compressOp T₀ B hB) ≤ ε := by
    rw [compressOp_compressOp_eq_of_subset hB (invariantSigmaAlgebra_le _ hΩ₀_meas) hBΩ]
    calc gelfandRadius (compressOp T B hB) ≤ ‖compressOp T B hB‖ := gelfandRadius_le_norm _
      _ = ‖(mInd B hB ∘L T) ∘L mInd B hB‖ := by rw [compressOp_def]; simp only [comp_assoc]
      _ ≤ ‖mInd B hB ∘L T‖ * ‖mInd B hB‖ := opNorm_comp_le _ _
      _ ≤ ‖mInd B hB ∘L T‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_mInd_le hB) (norm_nonneg _)
      _ ≤ ε := by simpa using (hδ_bound B hB hBlt).le
  have h_piece (x : ι) : gelfandRadius (compressOp T₀ (frobeniusPart A F F_z valZ P_na x)
      (invariantSigmaAlgebra_le _ (hinv_le _ (hEm x)))) ≤ ε := by
    rcases x with i | B | b | (_ | _)
    · rw [compressOp_eq_of_eq T₀
          (invariantSigmaAlgebra_le _ (hinv_le _ (hEm (Sum.inl i))))
          (invariantSigmaAlgebra_le _ (hA_meas i.1)) rfl,
        compressOp_compressOp_eq_zero_of_disjoint _ _
        (Set.disjoint_compl_right_iff_subset.mpr (Set.subset_iUnion A _)), gelfandRadius_zero]
      exact hε.le
    · rw [compressOp_eq_of_eq T₀
          (invariantSigmaAlgebra_le _ (hinv_le _ (hEm (Sum.inr (Sum.inl B)))))
          (invariantSigmaAlgebra_le _ (hZ_meas B.1)) rfl,
        compressOp_compressOp_eq_of_subset _ _ ((Set.subset_iUnion valZ B.1).trans
          (Set.subset_union_left.trans hΩ₀_eq.symm.subset)), hZ_zero B.1, gelfandRadius_zero]
      exact hε.le
    · rw [compressOp_eq_of_eq T₀
          (invariantSigmaAlgebra_le _ (hinv_le _ (hEm (Sum.inr (Sum.inr (Sum.inl b))))))
          (invariantSigmaAlgebra_le _ (hPm b)) rfl]
      exact hsub_le _ _ ((hPc ▸ Set.subset_iUnion P_na b).trans
        (Set.subset_union_right.trans hΩ₀_eq.symm.subset)) (hPlt b)
    · have hm_z : MeasurableSet ((⋃ B, valZ B) \ ⋃ B ∈ F_z, valZ B) :=
        invariantSigmaAlgebra_le _ (hEm (Sum.inr (Sum.inr (Sum.inr false))))
      rw [compressOp_eq_of_eq T₀
          (invariantSigmaAlgebra_le _ (hinv_le _ (hEm (Sum.inr (Sum.inr (Sum.inr false))))))
          hm_z rfl]
      exact hsub_le _ _ (Set.sdiff_subset.trans
        (Set.subset_union_left.trans hΩ₀_eq.symm.subset)) hFz_tail
    · have hm_tail : MeasurableSet ((⋃ i, A i) \ ⋃ i ∈ F, A i) :=
        invariantSigmaAlgebra_le _ (hEm (Sum.inr (Sum.inr (Sum.inr true))))
      rw [compressOp_eq_of_eq T₀
          (invariantSigmaAlgebra_le _ (hinv_le _ (hEm (Sum.inr (Sum.inr (Sum.inr true))))))
          hm_tail rfl,
        compressOp_compressOp_eq_zero_of_disjoint _ _
        (Set.disjoint_compl_right_iff_subset.mpr Set.sdiff_subset), gelfandRadius_zero]
      exact hε.le
  exact h_piece (e.symm j)

private lemma frobenius_mulOp_finrank_eq_tsum [SigmaFinite μ] (hp : p ≠ ∞)
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT_comp : IsCompactOperator T)
    (ν_m : Measure Ω) [IsFiniteMeasure ν_m] (hμν : μ ≪ ν_m) (hνμ : ν_m ≪ μ)
    {I ℱ_zero : Type*} [Countable I] [Countable ℱ_zero]
    (A : I → Set Ω) (hA_meas : ∀ i, MeasurableSet[invariantSigmaAlgebra T] (A i))
    (hA_disj : Pairwise (Function.onFun Disjoint A))
    (valZ : ℱ_zero → Set Ω) (hZ_meas : ∀ B, MeasurableSet[invariantSigmaAlgebra T] (valZ B))
    (hZ_disj : Pairwise (Function.onFun Disjoint valZ))
    (hZ_zero : ∀ B, compressOp T (valZ B) (invariantSigmaAlgebra_le _ (hZ_meas B)) = 0)
    {Ω_na : Set Ω} (hΩ_na_meas : MeasurableSet[invariantSigmaAlgebra T] Ω_na)
    (hΩ_na_no_atom : ∀ B ⊆ Ω_na, ¬ IsSigmaAtom T B)
    (h_reg12 : Disjoint (⋃ i, A i) (⋃ B, valZ B))
    (h_reg13 : Disjoint (⋃ i, A i) Ω_na) (h_reg23 : Disjoint (⋃ B, valZ B) Ω_na)
    (hcov_univ : (⋃ i, A i) ∪ (⋃ B, valZ B) ∪ Ω_na = Set.univ)
    (η : Lp ℝ ∞ μ) {ν : ℂ} (hν : ν ≠ 0) :
    Set.Finite {i : I | Module.finrank ℂ (Module.End.maxGenEigenspace
      (compressOp T (A i) (invariantSigmaAlgebra_le _ (hA_meas i)) ∘L
        Lp.mulOp (E := ℝ) (p := p) η).complexify.toLinearMap ν) ≠ 0} ∧
    Module.finrank ℂ (Module.End.maxGenEigenspace
      (T ∘L Lp.mulOp (E := ℝ) (p := p) η).complexify.toLinearMap ν) =
      ∑' i : I, Module.finrank ℂ (Module.End.maxGenEigenspace
        (compressOp T (A i) (invariantSigmaAlgebra_le _ (hA_meas i)) ∘L
          Lp.mulOp (E := ℝ) (p := p) η).complexify.toLinearMap ν) := by classical
  let Mη := Lp.mulOp (E := ℝ) (p := p) η
  let S := T ∘L Mη
  let rk (R : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) : ℕ :=
    Module.finrank ℂ (Module.End.maxGenEigenspace R.complexify.toLinearMap ν)
  have hS_comp : IsCompactOperator S := hT_comp.comp_clm _
  have hS_inv_le : invariantSigmaAlgebra T ≤ invariantSigmaAlgebra S :=
    MeasurableSpace.generateFrom_le fun B (hB : IsTInvariantSet T B) ↦
      measurableSet_invariantSigmaAlgebra_of_isTInvariantSet (isTInvariantSet_comp_mulOp hB η)
  let ε : ℝ := ‖ν‖ / (‖Mη‖ + 1)
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr hν) (by positivity)
  obtain ⟨δ, hδ, hδ_bound⟩ := exists_delta_norm_mulOp_comp_lt hp hT_comp ν_m hμν hε
  have hS_small_zero (B : Set Ω) (hB : MeasurableSet B) (hBlt : ν_m.real B < δ) :
      rk (compressOp S B hB) = 0 := by
    refine finrank_maxGenEigenspace_zero_of_norm_lt (compressOp_isCompactOperator hS_comp hB) ?_
    have hnorm_le :
        ‖compressOp S B hB‖ ≤ ‖mInd (μ := μ) (p := p) B hB ∘L T‖ * ‖Mη‖ := by
      rw [compressOp_comp_mulOp_comm hB η, compressOp_def]
      calc ‖(mInd (μ := μ) (p := p) B hB ∘L T ∘L mInd (μ := μ) (p := p) B hB) ∘L Mη‖
          ≤ ‖mInd (μ := μ) (p := p) B hB ∘L T‖ *
              ‖mInd (μ := μ) (p := p) B hB ∘L Mη‖ := by
            simpa only [comp_assoc] using opNorm_comp_le (mInd (μ := μ) (p := p) B hB ∘L T)
              (mInd (μ := μ) (p := p) B hB ∘L Mη)
        _ ≤ ‖mInd (μ := μ) (p := p) B hB ∘L T‖ * ‖Mη‖ :=
            mul_le_mul_of_nonneg_left ((opNorm_comp_le (mInd (μ := μ) (p := p) B hB) Mη).trans
              (by simpa only [one_mul] using
                mul_le_mul_of_nonneg_right (norm_mInd_le hB) (norm_nonneg Mη)))
              (norm_nonneg _)
    calc ‖compressOp S B hB‖ ≤ ‖mInd B hB ∘L T‖ * ‖Mη‖ := hnorm_le
      _ ≤ ε * ‖Mη‖ := mul_le_mul_of_nonneg_right (hδ_bound B hB hBlt).le (norm_nonneg _)
      _ < ε * (‖Mη‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hε
      _ = ‖ν‖ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨F, F_z, k_na, P_na, hPm, hPlt, hF_tail, hFz_tail, hEm, hEd, hEc, _⟩ :=
    exists_frobenius_exhaust_partition ν_m hμν hνμ A hA_meas hA_disj valZ hZ_meas hZ_disj
      hΩ_na_meas hΩ_na_no_atom h_reg12 h_reg13 h_reg23 hcov_univ hδ
  have h_out (i : I) (hi : i ∉ F) :
      rk (compressOp T (A i) (invariantSigmaAlgebra_le _ (hA_meas i)) ∘L Mη) = 0 := by
    rw [← compressOp_comp_mulOp_comm _ η]
    refine hS_small_zero (A i) _ ((measureReal_mono ?_).trans_lt hF_tail)
    intro x hx; refine ⟨Set.mem_iUnion.mpr ⟨i, hx⟩, fun hxF ↦ ?_⟩
    obtain ⟨k, hkF, hxk⟩ := Set.mem_iUnion₂.mp hxF
    exact Set.disjoint_left.mp (hA_disj fun heq ↦ hi (by subst heq; exact hkF)) hx hxk
  refine ⟨F.finite_toSet.subset fun i hi ↦ by_contra fun hni ↦ hi (h_out i hni), ?_⟩
  let ι := F ⊕ F_z ⊕ Fin k_na ⊕ Bool; let e := Fintype.equivFin ι
  have hm_pos : 0 < Fintype.card ι :=
    Fintype.card_pos_iff.mpr ⟨Sum.inr (Sum.inr (Sum.inr true))⟩
  rw [finrank_maxGenEigenspace_eq_sum_of_partition hp hS_comp hm_pos
    (frobeniusPart A F F_z valZ P_na ∘ e.symm)
    (fun j ↦ hS_inv_le _ (hEm _)) (fun i j hij ↦ hEd (e.symm.injective.ne hij))
    (by simpa [e.symm.surjective.iUnion_comp] using hEc) hν]
  let g : ι → ℕ := fun x ↦ rk (compressOp S (frobeniusPart A F F_z valZ P_na x)
    (invariantSigmaAlgebra_le _ (hEm x)))
  change ∑ j, g (e.symm j) = _
  rw [Fintype.sum_equiv e.symm (fun j ↦ g (e.symm j)) g fun _ ↦ rfl]
  have hsum_split : ∑ x : ι, g x = (∑ i : F, g (Sum.inl i)) +
      (∑ B : F_z, g (Sum.inr (Sum.inl B))) +
      (∑ b : Fin k_na, g (Sum.inr (Sum.inr (Sum.inl b)))) +
      (g (Sum.inr (Sum.inr (Sum.inr true))) + g (Sum.inr (Sum.inr (Sum.inr false)))) := by
    dsimp only [ι]; simp only [Fintype.sum_sum_type, Fintype.sum_bool, add_assoc]
  have hz1 : ∑ B : F_z, g (Sum.inr (Sum.inl B)) = 0 := Finset.sum_eq_zero fun B _ ↦ by
    rw [show g (Sum.inr (Sum.inl B)) =
        rk (compressOp S (valZ B.1) (invariantSigmaAlgebra_le _ (hZ_meas B.1)))
        from finrank_compressOp_eq_of_eq S _ (invariantSigmaAlgebra_le _ (hZ_meas B.1)) rfl ν,
      compressOp_comp_mulOp_comm _ η, hZ_zero B.1, zero_comp]
    exact finrank_maxGenEigenspace_zero_of_eq_zero rfl hν
  have hz2 : ∑ b : Fin k_na, g (Sum.inr (Sum.inr (Sum.inl b))) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by
      rw [show g (Sum.inr (Sum.inr (Sum.inl b))) =
          rk (compressOp S (P_na b) (invariantSigmaAlgebra_le _ (hPm b)))
          from finrank_compressOp_eq_of_eq S _ (invariantSigmaAlgebra_le _ (hPm b)) rfl ν]
      exact hS_small_zero _ _ (hPlt b)
  have hz3 : g (Sum.inr (Sum.inr (Sum.inr true))) = 0 := by
    have hm : MeasurableSet ((⋃ i, A i) \ ⋃ i ∈ F, A i) :=
      invariantSigmaAlgebra_le _ (hEm (Sum.inr (Sum.inr (Sum.inr true))))
    rw [show g (Sum.inr (Sum.inr (Sum.inr true))) = rk (compressOp S _ hm) from
      finrank_compressOp_eq_of_eq S _ hm rfl ν]
    exact hS_small_zero _ _ hF_tail
  have hz4 : g (Sum.inr (Sum.inr (Sum.inr false))) = 0 := by
    have hm : MeasurableSet ((⋃ B, valZ B) \ ⋃ B ∈ F_z, valZ B) :=
      invariantSigmaAlgebra_le _ (hEm (Sum.inr (Sum.inr (Sum.inr false))))
    rw [show g (Sum.inr (Sum.inr (Sum.inr false))) = rk (compressOp S _ hm) from
      finrank_compressOp_eq_of_eq S _ hm rfl ν]
    exact hS_small_zero _ _ hFz_tail
  rw [hsum_split, hz1, hz2, hz3, hz4, add_zero, add_zero, add_zero, add_zero]
  have hsum_F : ∑ i : F, g (Sum.inl i) =
      ∑ i ∈ F, rk (compressOp T (A i) (invariantSigmaAlgebra_le _ (hA_meas i)) ∘L Mη) := by
    rw [← Finset.sum_coe_sort F]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change rk (compressOp S (A i.1) (invariantSigmaAlgebra_le _ (hS_inv_le _ (hA_meas i.1)))) = _
    dsimp only [rk]
    rw [finrank_compressOp_eq_of_eq S _ (invariantSigmaAlgebra_le _ (hA_meas i.1)) rfl ν,
      compressOp_comp_mulOp_comm _ η]
  rw [hsum_F, tsum_eq_sum (s := F) fun i hi ↦ h_out i hi]

/-- **Schwartz (1961) Frobenius decomposition**: every compact positive
operator `T` on `Lp ℝ p μ` (`1 ≤ p < ∞`, `[SigmaFinite μ]`) admits an at most countable
pairwise disjoint collection `(Ω_i)_{i ∈ I}` of `invariantSigmaAlgebra T`-atoms such that:
1. each `restrictCompressOp T (Ω_i) _` is ideal-irreducible with strictly positive Gelfand
   spectral radius `0 < gelfandRadius (compressOp T (Ω_i) _)`;
2. the complement `Ω₀ = (⋃ i, Ω_i)ᶜ` is `invariantSigmaAlgebra T`-measurable and
   quasinilpotent, `gelfandRadius (compressOp T Ω₀ _) = 0`;
3. for every `η : Lp ℝ ∞ μ` with `0 ≤ η` and every nonzero `ν : ℂ`, algebraic
   multiplicity at `ν` splits additively across `(Ω_i)_{i ∈ I}` with finitely many terms;
4. when `0 < gelfandRadius T`, the algebraic multiplicity of `(gelfandRadius T : ℂ)` for `T`
   equals `{i : I | gelfandRadius (compressOp T (Ω_i) _) = gelfandRadius T}.ncard`. -/
theorem exists_frobeniusDecomposition [SigmaFinite μ] (hp : p ≠ ∞)
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT_comp : IsCompactOperator T)
    (hT_pos : IsPositiveLinearMap T) :
    ∃ (I : Type) (_ : Countable I) (A : I → Set Ω)
      (hA : ∀ i, MeasurableSet[invariantSigmaAlgebra T] (A i)),
      Pairwise (Function.onFun Disjoint A) ∧
      (∀ i, IsSigmaAtom T (A i) ∧
        IsIdealIrreducible (restrictCompressOp T (A i) (invariantSigmaAlgebra_le _ (hA i))) ∧
        0 < gelfandRadius (compressOp T (A i) (invariantSigmaAlgebra_le _ (hA i)))) ∧
      (let Ω₀ : Set Ω := (⋃ i, A i)ᶜ
       ∃ hΩ₀ : MeasurableSet[invariantSigmaAlgebra T] Ω₀,
         gelfandRadius (compressOp T Ω₀ (invariantSigmaAlgebra_le _ hΩ₀)) = 0) ∧
      (∀ (η : Lp ℝ ∞ μ), 0 ≤ η → ∀ (ν : ℂ), ν ≠ 0 →
        Set.Finite {i : I | Module.finrank ℂ (Module.End.maxGenEigenspace
          (compressOp T (A i) (invariantSigmaAlgebra_le _ (hA i)) ∘L
            Lp.mulOp (E := ℝ) (p := p) η).complexify.toLinearMap ν) ≠ 0} ∧
        Module.finrank ℂ (Module.End.maxGenEigenspace
          (T ∘L Lp.mulOp (E := ℝ) (p := p) η).complexify.toLinearMap ν) =
          ∑' i : I, Module.finrank ℂ (Module.End.maxGenEigenspace
            (compressOp T (A i) (invariantSigmaAlgebra_le _ (hA i)) ∘L
              Lp.mulOp (E := ℝ) (p := p) η).complexify.toLinearMap ν)) ∧
      (0 < gelfandRadius T →
        {i : I | gelfandRadius (compressOp T (A i) (invariantSigmaAlgebra_le _ (hA i))) =
          gelfandRadius T}.Finite ∧
        Module.finrank ℂ (Module.End.maxGenEigenspace T.complexify.toLinearMap
          (gelfandRadius T : ℂ)) =
          {i : I | gelfandRadius (compressOp T (A i) (invariantSigmaAlgebra_le _ (hA i))) =
            gelfandRadius T}.ncard) := by classical
  rcases exists_isFiniteMeasure_absolutelyContinuous μ with ⟨ν_m, hν_fin, hμν, hνμ⟩
  obtain ⟨ℱ₀, hℱ₀_atom, hℱ₀_disj, hℱ₀_count, hΩ_na_meas, hΩ_na_no_atom⟩ :=
    exists_maximal_disjoint_isSigmaAtom (T := T) ν_m hμν
  let Ω_na : Set Ω := (⋃ B ∈ ℱ₀, B)ᶜ
  let ℱ_pos : Set (Set Ω) := {B ∈ ℱ₀ | ∃ hB : B ∈ ℱ₀,
    0 < gelfandRadius (compressOp T B (invariantSigmaAlgebra_le _ (hℱ₀_atom B hB).1))}
  let ℱ_zero : Set (Set Ω) := ℱ₀ \ ℱ_pos
  have hℱ_zero_eq : ∀ B, ∀ hB : B ∈ ℱ_zero,
      compressOp T B (invariantSigmaAlgebra_le _ (hℱ₀_atom B hB.1).1) = 0 := fun B hB ↦ by
    have hB_atom := hℱ₀_atom B hB.1; have hBm := invariantSigmaAlgebra_le _ hB_atom.1
    have hirr := isIdealIrreducible_restrictCompressOp_of_isSigmaAtom hp hT_pos hB_atom
    have hrad0 : gelfandRadius (restrictCompressOp T B hBm) = 0 := by
      rw [← (restrictCompressOp_spec_props (T := T) hBm).1]; by_contra hne
      exact hB.2 ⟨hB.1, hB.1, lt_of_le_of_ne (gelfandRadius_nonneg _) (Ne.symm hne)⟩
    rcases gelfandRadius_pos_or_atom_and_eq_zero (restrictCompressOp_isCompactOperator hT_comp hBm)
        hirr with hpos | ⟨_, hR0⟩
    · exact absurd hpos hrad0.not_gt
    · rw [compressOp_eq_extendByZeroB_comp_restrictCompressOp T hBm, hR0, zero_comp, comp_zero]
  have hℱ_pos_count : ℱ_pos.Countable := hℱ₀_count.mono fun _ h ↦ h.1
  have hℱ_zero_count : ℱ_zero.Countable := hℱ₀_count.mono Set.sdiff_subset
  have : Countable ℱ_pos := hℱ_pos_count.to_subtype
  obtain ⟨f_pos_inj, hf_pos_inj⟩ := Countable.exists_injective_nat ℱ_pos
  let I : Type := Set.range f_pos_inj
  let decode : I → ℱ_pos := fun i ↦ Classical.choose i.2
  have hdecode_spec (i : I) : f_pos_inj (decode i) = i.1 := Classical.choose_spec i.2
  have hdecode_inj : Function.Injective decode := fun i j hij ↦
    Subtype.ext ((hdecode_spec i).symm.trans ((congrArg f_pos_inj hij).trans (hdecode_spec j)))
  let A : I → Set Ω := fun i ↦ (decode i).1
  have hA_mem (i : I) : A i ∈ ℱ₀ := (decode i).2.1
  have hA_meas (i : I) : MeasurableSet[invariantSigmaAlgebra T] (A i) :=
    (hℱ₀_atom (A i) (hA_mem i)).1
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun i j hij ↦
    hℱ₀_disj (hA_mem i) (hA_mem j) fun heq ↦ hij (hdecode_inj (Subtype.ext heq))
  have hA_eq_union : (⋃ i, A i) = ⋃ B ∈ ℱ_pos, B := by
    ext x; simp only [Set.mem_iUnion, A]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨(decode i).1, (decode i).2, hi⟩,
      fun ⟨B, hB, hx⟩ ↦ ?_⟩
    exact ⟨⟨f_pos_inj ⟨B, hB⟩, Set.mem_range_self _⟩, (congrArg Subtype.val
      (hf_pos_inj (hdecode_spec ⟨f_pos_inj ⟨B, hB⟩, Set.mem_range_self _⟩))) ▸ hx⟩
  let Ω₀ : Set Ω := (⋃ i, A i)ᶜ
  have hΩ₀_meas : MeasurableSet[invariantSigmaAlgebra T] Ω₀ :=
    (MeasurableSet.iUnion hA_meas).compl
  have : Countable ℱ_zero := hℱ_zero_count.to_subtype
  let valZ : ℱ_zero → Set Ω := fun B ↦ B.1
  have hZ_meas (B : ℱ_zero) : MeasurableSet[invariantSigmaAlgebra T] (valZ B) :=
    (hℱ₀_atom B.1 B.2.1).1
  have hZ_disj : Pairwise (Function.onFun Disjoint valZ) := fun B₁ B₂ hne ↦
    hℱ₀_disj B₁.2.1 B₂.2.1 (fun heq ↦ hne (Subtype.ext heq))
  have hZ_union : (⋃ B : ℱ_zero, valZ B) = ⋃ B ∈ ℱ_zero, B := by ext x; simp [valZ]
  have hΩ₀_eq : Ω₀ = (⋃ B : ℱ_zero, valZ B) ∪ Ω_na := by
    rw [hZ_union]; ext x
    simp only [Ω₀, hA_eq_union, Ω_na, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_union,
      exists_prop, not_exists, not_and]
    refine ⟨fun h ↦ (em (∃ B ∈ ℱ₀, x ∈ B)).elim
      (fun ⟨B, hB, hxB⟩ ↦ Or.inl ⟨B, ⟨hB, fun hp' ↦ h B hp' hxB⟩, hxB⟩)
      (fun hno ↦ Or.inr (by push Not at hno; exact hno)), fun h C hC hxC ↦ ?_⟩
    rcases h with ⟨B, hB, hxB⟩ | hno
    · exact hB.2 (by rw [show B = C from by_contra fun hne ↦
        Set.disjoint_left.mp (hℱ₀_disj hB.1 hC.1 hne) hxB hxC]; exact hC)
    · exact hno C hC.1 hxC
  have h_reg12 : Disjoint (⋃ i, A i) (⋃ B, valZ B) := by
    rw [hA_eq_union, hZ_union, Set.disjoint_iUnion₂_left]; intro B hB
    rw [Set.disjoint_iUnion₂_right]; intro C hC
    exact hℱ₀_disj hB.1 hC.1 fun heq ↦ hC.2 (heq ▸ hB)
  have h_reg13 : Disjoint (⋃ i, A i) Ω_na := by
    rw [hA_eq_union, Set.disjoint_left]; intro x hx1 hx2
    obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp hx1; exact hx2 (Set.mem_biUnion hB.1 hxB)
  have h_reg23 : Disjoint (⋃ B, valZ B) Ω_na := by
    rw [hZ_union, Set.disjoint_left]; intro x hx1 hx2
    obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp hx1; exact hx2 (Set.mem_biUnion hB.1 hxB)
  have hcov_univ : (⋃ i, A i) ∪ (⋃ B, valZ B) ∪ Ω_na = Set.univ := by
    rw [Set.union_assoc, ← hΩ₀_eq, Set.union_compl_self]
  have hΩ₀_rad :
      gelfandRadius (compressOp T Ω₀ (invariantSigmaAlgebra_le _ hΩ₀_meas)) = 0 :=
    frobenius_complement_gelfandRadius_eq_zero hp hT_comp ν_m hμν hνμ A hA_meas hA_disj
      valZ hZ_meas hZ_disj (fun B ↦ hℱ_zero_eq B.1 B.2) hΩ_na_meas hΩ_na_no_atom
      h_reg12 h_reg13 h_reg23 hΩ₀_meas hΩ₀_eq
  have hmult (η : Lp ℝ ∞ μ) (_ : 0 ≤ η) (ν : ℂ) (hν : ν ≠ 0) :=
    frobenius_mulOp_finrank_eq_tsum hp hT_comp ν_m hμν hνμ A hA_meas hA_disj valZ hZ_meas
      hZ_disj (fun B ↦ hℱ_zero_eq B.1 B.2) hΩ_na_meas hΩ_na_no_atom h_reg12 h_reg13 h_reg23
      hcov_univ η hν
  have hone_nonneg : (0 : Lp ℝ ∞ μ) ≤ 1 := by
    rw [← Lp.coeFn_nonneg]; filter_upwards [Lp.coeFn_one (E := ℝ) (μ := μ)] with x h1
    change (0 : ℝ) ≤ (1 : Lp ℝ ∞ μ) x; rw [h1]; norm_num
  let M1 := Lp.mulOp (E := ℝ) (p := p) (μ := μ) (1 : Lp ℝ ∞ μ)
  let cA (i : I) := compressOp T (A i) (invariantSigmaAlgebra_le _ (hA_meas i))
  let rB (i : I) : ℝ := gelfandRadius (cA i)
  have hT1 : T ∘L M1 = T := by dsimp only [M1]; rw [Lp.mulOp_one]; rfl
  have hci (i : I) : cA i ∘L M1 = cA i := by dsimp only [M1]; rw [Lp.mulOp_one]; rfl
  have hT1_fin (ν : ℂ) :
      Module.finrank ℂ (Module.End.maxGenEigenspace T.complexify.toLinearMap ν) =
        Module.finrank ℂ (Module.End.maxGenEigenspace (T ∘L M1).complexify.toLinearMap ν) :=
    congrArg (fun S : Lp ℝ p μ →L[ℝ] Lp ℝ p μ ↦
      Module.finrank ℂ (Module.End.maxGenEigenspace S.complexify.toLinearMap ν)) hT1.symm
  have htop : 0 < gelfandRadius T → {i : I | rB i = gelfandRadius T}.Finite ∧
      Module.finrank ℂ (Module.End.maxGenEigenspace T.complexify.toLinearMap
        (gelfandRadius T : ℂ)) = {i : I | rB i = gelfandRadius T}.ncard := by
    intro hr
    have hblock_one (i : I) : Module.finrank ℂ
        (Module.End.maxGenEigenspace (cA i).complexify.toLinearMap (rB i : ℂ)) = 1 := by
      have hr_i : 0 < gelfandRadius
          (restrictCompressOp T (A i) (invariantSigmaAlgebra_le _ (hA_meas i))) := by
        rw [← (restrictCompressOp_spec_props (T := T) _).1]; exact (decode i).2.2.2
      rw [show rB i = gelfandRadius (restrictCompressOp T (A i) _) from
          (restrictCompressOp_spec_props (T := T) _).1,
        (restrictCompressOp_spec_props (T := T) _).2 _ (Complex.ofReal_ne_zero.mpr hr_i.ne')]
      exact finrank_maxGenEigenspace_gelfandRadius_eq_one_of_isIdealIrreducible hp
        (restrictCompressOp_isCompactOperator hT_comp (invariantSigmaAlgebra_le _ (hA_meas i)))
        (isIdealIrreducible_restrictCompressOp_of_isSigmaAtom hp hT_pos (hℱ₀_atom _ (hA_mem i)))
        hr_i
    have hri_le (i : I) : rB i ≤ gelfandRadius T := by
      have hr_pos : 0 < rB i := (decode i).2.2.2
      obtain ⟨hfin, hsum⟩ :=
        hmult 1 hone_nonneg (rB i : ℂ) (Complex.ofReal_ne_zero.mpr hr_pos.ne')
      have hT_pos_rank : 0 < Module.finrank ℂ
          (Module.End.maxGenEigenspace T.complexify.toLinearMap (rB i : ℂ)) := by
        rw [hT1_fin (rB i : ℂ)]
        change 0 < Module.finrank ℂ (Module.End.maxGenEigenspace
          (T ∘L Lp.mulOp (E := ℝ) (p := p) 1).complexify.toLinearMap (rB i : ℂ))
        rw [hsum]
        have hpos1 : 0 < Module.finrank ℂ
            (Module.End.maxGenEigenspace (cA i ∘L M1).complexify.toLinearMap (rB i : ℂ)) := by
          rw [hci i, hblock_one i]; norm_num
        have hi_mem : i ∈ hfin.toFinset := by
          rw [Set.Finite.mem_toFinset]; change _ ≠ 0; rw [hci i, hblock_one i]; norm_num
        rw [tsum_eq_sum (s := hfin.toFinset) fun j hj ↦
          not_not.mp fun hne ↦ hj (hfin.mem_toFinset.mpr hne)]
        exact hpos1.trans_le (Finset.single_le_sum (f := fun j : I ↦ Module.finrank ℂ
          (Module.End.maxGenEigenspace (cA j ∘L M1).complexify.toLinearMap (rB i : ℂ)))
          (fun _ _ ↦ Nat.zero_le _) hi_mem)
      have hspec := (mem_spectrum_iff_finrank_maxGenEigenspace_ne_zero hT_comp.complexify
        (Complex.ofReal_ne_zero.mpr hr_pos.ne')).mpr hT_pos_rank.ne'
      obtain ⟨z, hz⟩ := (hasEigenvalue_complexify_of_mem_spectrum_ne_zero hT_comp
        (Complex.ofReal_ne_zero.mpr hr_pos.ne') hspec).exists_hasEigenvector
      simpa [abs_of_pos hr_pos] using
        norm_le_gelfandRadius_of_eigenvalue_complexify hz.2 hz.apply_eq_smul
    obtain ⟨hfin, hsum⟩ :=
      hmult 1 hone_nonneg (gelfandRadius T : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')
    have hterm (i : I) : Module.finrank ℂ (Module.End.maxGenEigenspace
        (cA i ∘L M1).complexify.toLinearMap (gelfandRadius T : ℂ)) =
        if rB i = gelfandRadius T then 1 else 0 := by
      rw [hci i]; split_ifs with heq
      · rw [← heq]; exact hblock_one i
      · have hlt : rB i < gelfandRadius T := lt_of_le_of_ne (hri_le i) heq
        by_contra hne
        have hcmp := compressOp_isCompactOperator hT_comp (invariantSigmaAlgebra_le _ (hA_meas i))
        have hspec := (mem_spectrum_iff_finrank_maxGenEigenspace_ne_zero hcmp.complexify
          (Complex.ofReal_ne_zero.mpr hr.ne')).mpr hne
        obtain ⟨z, hz⟩ := (hasEigenvalue_complexify_of_mem_spectrum_ne_zero hcmp
          (Complex.ofReal_ne_zero.mpr hr.ne') hspec).exists_hasEigenvector
        have hle := norm_le_gelfandRadius_of_eigenvalue_complexify hz.2 hz.apply_eq_smul
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hle; linarith
    have hset_eq : {i : I | rB i = gelfandRadius T} = {i : I | Module.finrank ℂ
        (Module.End.maxGenEigenspace (cA i ∘L M1).complexify.toLinearMap
          (gelfandRadius T : ℂ)) ≠ 0} := by
      ext i; simp [hterm i]
    have hSfin : {i : I | rB i = gelfandRadius T}.Finite := hset_eq ▸ hfin
    refine ⟨hSfin, ?_⟩
    rw [hT1_fin (gelfandRadius T : ℂ)]
    change Module.finrank ℂ
      (Module.End.maxGenEigenspace (T ∘L Lp.mulOp (E := ℝ) (p := p) 1).complexify.toLinearMap
        (gelfandRadius T : ℂ)) = _
    rw [hsum]
    change ∑' i : I, Module.finrank ℂ (Module.End.maxGenEigenspace
      (cA i ∘L M1).complexify.toLinearMap (gelfandRadius T : ℂ)) = _
    simp_rw [hterm]
    rw [tsum_eq_sum (s := hSfin.toFinset) fun i hi ↦ by simp at hi; simp [hi],
      Finset.sum_congr rfl (g := fun _ ↦ (1 : ℕ)) fun i hi ↦ by
        split_ifs with hne
        · rfl
        · exact False.elim (hne (hSfin.mem_toFinset.mp hi)),
      Finset.sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ hSfin]
  exact ⟨I, inferInstance, A, hA_meas, hA_disj, fun i ↦ ⟨hℱ₀_atom (A i) (hA_mem i),
    isIdealIrreducible_restrictCompressOp_of_isSigmaAtom hp hT_pos (hℱ₀_atom (A i) (hA_mem i)),
    (decode i).2.2.2⟩, ⟨hΩ₀_meas, hΩ₀_rad⟩, hmult, htop⟩

/-- A Frobenius atomic decomposition of a compact positive operator `T` on `Lp ℝ p μ`
(`1 ≤ p < ∞`, `[SigmaFinite μ]`). -/
structure FrobeniusDecomposition (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) where
  /-- Index set of nonzero `T`-invariant atoms. -/
  I : Type
  /-- At most countable index type. -/
  [countable : Countable I]
  /-- Pairwise disjoint nonzero `T`-invariant atoms. -/
  A : I → Set Ω
  /-- Measurability of each atom in `invariantSigmaAlgebra T`. -/
  hA : ∀ i, MeasurableSet[invariantSigmaAlgebra T] (A i)
  /-- Pairwise disjointness of the atoms. -/
  disjoint : Pairwise (Function.onFun Disjoint A)
  /-- Each `A i` is an `invariantSigmaAlgebra T`-atom. -/
  isSigmaAtom : ∀ i, IsSigmaAtom T (A i)
  /-- Restriction of `T` to each `A i` is ideal-irreducible. -/
  isIdealIrreducible : ∀ i,
    IsIdealIrreducible (restrictCompressOp T (A i) (invariantSigmaAlgebra_le _ (hA i)))
  /-- Each atomic block has strictly positive spectral radius. -/
  gelfandRadius_pos : ∀ i,
    0 < gelfandRadius (compressOp T (A i) (invariantSigmaAlgebra_le _ (hA i)))
  /-- Measurability of the complement `Ω₀ = (⋃ i, A i)ᶜ` in `invariantSigmaAlgebra T`. -/
  hΩ₀ : MeasurableSet[invariantSigmaAlgebra T] (⋃ i, A i)ᶜ
  /-- Quasinilpotence of `T` compressed to `Ω₀`. -/
  gelfandRadius_compl :
    gelfandRadius (compressOp T (⋃ i, A i)ᶜ (invariantSigmaAlgebra_le _ hΩ₀)) = 0

attribute [instance] FrobeniusDecomposition.countable

/-- Every compact positive operator on `Lp ℝ p μ` (`1 ≤ p < ∞`, `[SigmaFinite μ]`) admits a
`FrobeniusDecomposition`. -/
theorem nonempty_frobeniusDecomposition [SigmaFinite μ] (hp : p ≠ ∞)
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT_comp : IsCompactOperator T)
    (hT_pos : IsPositiveLinearMap T) : Nonempty (FrobeniusDecomposition T) := by
  obtain ⟨I, _, A, hA, hdisj, hAtom, ⟨hΩ₀, hΩ₀_rad⟩, -, -⟩ :=
    exists_frobeniusDecomposition hp hT_comp hT_pos
  exact ⟨⟨I, A, hA, hdisj, fun i ↦ (hAtom i).1, fun i ↦ (hAtom i).2.1,
    fun i ↦ (hAtom i).2.2, hΩ₀, hΩ₀_rad⟩⟩

end FrobeniusDecomposition

end MeasureTheory.Lp
