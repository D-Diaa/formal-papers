/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import PaperLib.Analysis.IntegralEquation.Compact
public import PaperLib.Analysis.Interpolation.KrasnoselskiiCompact.AveragingProjection
public import PaperLib.Analysis.Interpolation.KrasnoselskiiCompact.Interpolation

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Data.ENNReal.InterpolatedExponent

/-!
# Positive and Endpoint-Sharpness Witnesses for Krasnosel'skii's Interpolation Theorem

This module provides concrete witnesses complementing
`PaperLib.Analysis.Interpolation.KrasnoselskiiCompact.Interpolation`:
* on $[0, 1]$ with Lebesgue measure (`unitIccMeasure`), $L^p([0, 1]; \mathbb{K})$ is
  infinite-dimensional (so the identity operator is bounded on $L^1$, $L^2$, and $L^\infty$ yet
  not compact on $L^p$ for any $p \in [1, \infty]$), while the constant-kernel integral operator
  $K \equiv 1$ induces a nonzero compact operator on $L^p([0, 1]; \mathbb{K})$ for every
  $p \in (1, \infty)$;
* on $(\mathbb{N}, \mu_{\mathrm{count}})$, the block-dyadic kernel `dyadicBlockKernel` defines a
  contraction on $\ell^1(\mathbb{N}; \mathbb{K})$ and a Hilbert--Schmidt compact operator on
  $\ell^2(\mathbb{N}; \mathbb{K})$ which interpolate to a nonzero, non-finite-rank compact operator
  on $\ell^p(\mathbb{N}; \mathbb{K})$ for every $p \in (1, 2)$, even though the $\ell^1$ endpoint
  operator is not compact.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Interpolation.dyadicBlockKernel`: the block-dyadic Hilbert--Schmidt kernel on
  $\mathbb{N} \times \mathbb{N}$ witnessing sharpness at the $p_0 = 1$ endpoint.
* `PaperLib.Interpolation.dyadicBlockOpL1`: the induced contraction on
  $\ell^1(\mathbb{N}; \mathbb{K})$.

## Main results

* `PaperLib.Interpolation.not_finiteDimensional_Lp_unitIccMeasure`: infinite-dimensionality of
  $L^p([0, 1]; \mathbb{K})$ for all $p \in [1, \infty]$.
* `PaperLib.Interpolation.not_isCompactOperator_id_Lp_unitIccMeasure`: non-compactness of the
  identity on $L^p([0, 1]; \mathbb{K})$ for all $p \in [1, \infty]$.
* `PaperLib.Interpolation.exists_nonzero_compact_integral_and_not_compact_id_unitIcc`: nonzero
  compact constant-kernel integral operator alongside the non-compact identity on $L^p([0, 1])$.
* `PaperLib.Interpolation.exists_nonfiniteRank_compact_Lp_and_not_compact_L1`: endpoint sharpness at
  $p_0 = 1$ on $\ell^p(\mathbb{N})$.

## References

* M. A. Krasnosel'skii, P. P. Zabreiko, E. I. Pustyl'nik, and P. E. Sobolevskii, *Integral
  Operators in Spaces of Summable Functions*, Noordhoff, Leiden, 1976, Theorem 3.10,
  `doi:10.1007/978-94-010-1542-4`.
* J. Bergh and J. Löfström, *Interpolation Spaces*, Springer, Berlin–Heidelberg, 1976,
  `doi:10.1007/978-3-642-66451-9`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace PaperLib.Interpolation

section UnitIntervalExamples

private lemma simpleFunc_finset_sum_apply {α 𝕜 ι : Type*} [MeasurableSpace α] [RCLike 𝕜]
    (t : Finset ι) (g : ι → SimpleFunc α 𝕜) (x : α) :
    (∑ i ∈ t, g i : SimpleFunc α 𝕜) x = ∑ i ∈ t, g i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

private def indicatorFinMeas {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
    (s : Set α) (hs : MeasurableSet s) (hfin : μ s < ∞) : finMeasSimpleFunc α 𝕜 μ :=
  ⟨SimpleFunc.piecewise s hs (SimpleFunc.const α (1 : 𝕜)) (SimpleFunc.const α 0), by
    rw [mem_finMeasSimpleFunc_iff]
    refine (measure_mono fun x hx ↦ ?_).trans_lt hfin
    by_contra hx0
    simp [SimpleFunc.piecewise_apply, hx0] at hx⟩

private lemma indicatorFinMeas_apply {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {s : Set α} (hs : MeasurableSet s) (hfin : μ s < ∞) (x : α) :
    ((indicatorFinMeas (𝕜 := 𝕜) (μ := μ) s hs hfin).1 : α → 𝕜) x =
      by classical exact if x ∈ s then 1 else 0 := by
  classical
  simp [indicatorFinMeas, SimpleFunc.piecewise_apply]

private lemma linearIndependent_finMeas_of_disjoint {α 𝕜 : Type*} [MeasurableSpace α]
    {μ : Measure α} [RCLike 𝕜] {F : ℕ → Set α} (hFm : ∀ n, MeasurableSet (F n))
    (hFpos : ∀ n, 0 < μ (F n)) (hFfin : ∀ n, μ (F n) < ∞)
    (hdisj : Pairwise fun m n ↦ Disjoint (F m) (F n)) (p : ℝ≥0∞) :
    LinearIndependent 𝕜 fun n ↦
      finMeasSimpleFuncToLp α 𝕜 μ p (indicatorFinMeas (F n) (hFm n) (hFfin n)) := by
  rw [linearIndependent_iff']
  intro t c hsum m hm
  have hl :
      finMeasSimpleFuncToLp α 𝕜 μ p
          (∑ n ∈ t, c n • indicatorFinMeas (F n) (hFm n) (hFfin n)) = 0 := by
    simpa only [map_sum, map_smul] using hsum
  have hae :
      ((∑ n ∈ t, c n • (indicatorFinMeas (𝕜 := 𝕜) (μ := μ) (F n) (hFm n) (hFfin n)).1 :
          SimpleFunc α 𝕜) : α → 𝕜) =ᵐ[μ] 0 := by
    have hcoe :
        ((∑ n ∈ t, c n • indicatorFinMeas (𝕜 := 𝕜) (μ := μ) (F n) (hFm n) (hFfin n)).1 :
          SimpleFunc α 𝕜) =
          ∑ n ∈ t, c n • (indicatorFinMeas (𝕜 := 𝕜) (μ := μ) (F n) (hFm n) (hFfin n)).1 := by
      simp only [Submodule.coe_sum, SetLike.val_smul]
    have h0 : (finMeasSimpleFuncToLp α 𝕜 μ p
        (∑ n ∈ t, c n • indicatorFinMeas (F n) (hFm n) (hFfin n)) : α → 𝕜) =ᵐ[μ] 0 := by
      rw [hl]
      exact Lp.coeFn_zero 𝕜 p μ
    filter_upwards [coeFn_finMeasSimpleFuncToLp μ p
        (∑ n ∈ t, c n • indicatorFinMeas (𝕜 := 𝕜) (μ := μ) (F n) (hFm n) (hFfin n)), h0]
        with x hx₁ hx₂
    rw [← hcoe]
    exact hx₁.symm.trans hx₂
  change ∀ᵐ x ∂μ, _ at hae
  rw [ae_iff] at hae
  have hnot_sub :
      ¬ F m ⊆ {x | ((∑ n ∈ t, c n •
        (indicatorFinMeas (𝕜 := 𝕜) (μ := μ) (F n) (hFm n) (hFfin n)).1 : SimpleFunc α 𝕜) :
          α → 𝕜) x ≠ 0} := by
    intro hsub
    exact (hFpos m).ne' (nonpos_iff_eq_zero.1 ((measure_mono hsub).trans hae.le))
  obtain ⟨x, hxF, hx0⟩ := Set.not_subset.1 hnot_sub
  simp only [Set.mem_ofPred_eq, not_not] at hx0
  have hsum_x :
      ((∑ n ∈ t, c n • (indicatorFinMeas (𝕜 := 𝕜) (μ := μ) (F n) (hFm n) (hFfin n)).1 :
          SimpleFunc α 𝕜) : α → 𝕜) x = c m := by
    rw [simpleFunc_finset_sum_apply]
    refine (Finset.sum_eq_single m ?_ ?_).trans ?_
    · intro n _ hnm
      have hnx : x ∉ F n := (hdisj hnm).notMem_of_mem_right hxF
      simp [indicatorFinMeas_apply, hnx]
    · intro habs; exact absurd hm habs
    · simp [indicatorFinMeas_apply, hxF]
  rw [hsum_x] at hx0
  exact hx0

private lemma unitIccMeasure_univ : unitIccMeasure Set.univ = 1 := by
  change (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 1
  simp [Real.volume_Icc]

private lemma unitIccMeasure_real_univ : unitIccMeasure.real Set.univ = 1 := by
  change (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1
  simp [Measure.real, Real.volume_Icc]

/-- $L^p([0, 1], dx; \mathbb{K})$ is infinite-dimensional over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$ for every $p \in [0, \infty]$ (in particular, every $p \in [1, \infty]$). -/
theorem not_finiteDimensional_Lp_unitIccMeasure (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) :
    ¬ FiniteDimensional 𝕜 (Lp 𝕜 p unitIccMeasure) := by
  intro hfin
  let J : ℕ → Set ℝ := fun n ↦ Set.Ioc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n)
  have hJm : ∀ n, MeasurableSet (J n) := fun _ ↦ measurableSet_Ioc
  have hJsub : ∀ n, J n ⊆ Set.Icc (0 : ℝ) 1 := fun n x hx ↦
    ⟨le_trans (by positivity) hx.1.le, hx.2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have hJval : ∀ n, unitIccMeasure (J n) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n - (2 : ℝ)⁻¹ ^ (n + 1)) := fun n ↦ by
    change (volume.restrict (Set.Icc (0 : ℝ) 1)) (J n) = _
    rw [Measure.restrict_apply (hJm n), Set.inter_eq_left.2 (hJsub n), Real.volume_Ioc]
  have hJpos : ∀ n, 0 < unitIccMeasure (J n) := fun n ↦ by
    rw [hJval n, ENNReal.ofReal_pos, sub_pos]
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self n)
  have hJfin : ∀ n, unitIccMeasure (J n) < ∞ := fun n ↦ by
    rw [hJval n]; exact ENNReal.ofReal_lt_top
  have hdisj : Pairwise fun m n ↦ Disjoint (J m) (J n) := by
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · refine Set.disjoint_left.2 fun x hxm hxn ↦ ?_
      have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
      linarith [hxm.1, hxn.2]
    · refine Set.disjoint_left.2 fun x hxm hxn ↦ ?_
      have hpow : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ (n + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
      linarith [hxm.2, hxn.1]
  have hli := linearIndependent_finMeas_of_disjoint (𝕜 := 𝕜) hJm hJpos hJfin hdisj p
  let N := Module.finrank 𝕜 (Lp 𝕜 p unitIccMeasure) + 1
  have hle := (hli.comp (Fin.val : Fin N → ℕ) Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- The identity operator on $L^p([0, 1], dx; \mathbb{K})$ is not compact for any
$p \in [1, \infty]$. -/
theorem not_isCompactOperator_id_Lp_unitIccMeasure (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    ¬ IsCompactOperator (ContinuousLinearMap.id 𝕜 (Lp 𝕜 p unitIccMeasure)) := fun h ↦
  not_finiteDimensional_Lp_unitIccMeasure 𝕜 p (FiniteDimensional.of_isCompactOperator_id h)

/-- **Positive and negative compactness witnesses on $L^p([0, 1], dx; \mathbb{K})$**: for every
$p \in (1, \infty)$, the integral operator with constant kernel $K \equiv 1$ induces a nonzero
compact operator on $L^p([0, 1], dx; \mathbb{K})$, whereas the identity operator on
$L^p([0, 1], dx; \mathbb{K})$ is not compact. -/
theorem exists_nonzero_compact_integral_and_not_compact_id_unitIcc (𝕜 : Type*) [RCLike 𝕜]
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    let _ : Fact (1 ≤ p) := ⟨hp1.le⟩
    let K : Lp 𝕜 2 (unitIccMeasure.prod unitIccMeasure) :=
      Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : 𝕜)
    ∃ T_p : Lp 𝕜 p unitIccMeasure →L[𝕜] Lp 𝕜 p unitIccMeasure,
      (∀ (f : ℝ → 𝕜) (hf₂ : MemLp f 2 unitIccMeasure) (hfp : MemLp f p unitIccMeasure),
        (T_p (hfp.toLp f) : ℝ → 𝕜) =ᵐ[unitIccMeasure]
          (hilbertSchmidtIntegralCLM K (hf₂.toLp f) : ℝ → 𝕜)) ∧
      IsCompactOperator T_p ∧
      T_p ≠ 0 ∧
      ¬ IsCompactOperator (ContinuousLinearMap.id 𝕜 (Lp 𝕜 p unitIccMeasure)) := by
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hprob : IsProbabilityMeasure unitIccMeasure := ⟨unitIccMeasure_univ⟩
  let K : Lp 𝕜 2 (unitIccMeasure.prod unitIccMeasure) :=
    Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : 𝕜)
  have hbound : ∀ (p₀ : ℝ≥0∞) (_hp₀ : 1 ≤ p₀) (s : finMeasSimpleFunc ℝ 𝕜 unitIccMeasure),
      MemLp (hilbertSchmidtIntegralCLM K (finMeasSimpleFuncToLp ℝ 𝕜 unitIccMeasure 2 s) :
        ℝ → 𝕜) p₀ unitIccMeasure ∧
      eLpNorm (hilbertSchmidtIntegralCLM K (finMeasSimpleFuncToLp ℝ 𝕜 unitIccMeasure 2 s) :
        ℝ → 𝕜) p₀ unitIccMeasure ≤ ↑(1 : ℝ≥0) * eLpNorm (s.1 : ℝ → 𝕜) p₀ unitIccMeasure := by
    intro p₀ hp₀ s
    let c : 𝕜 := ∫ y, s.1 y ∂unitIccMeasure
    have hae_const :
        (hilbertSchmidtIntegralCLM K (finMeasSimpleFuncToLp ℝ 𝕜 unitIccMeasure 2 s) :
          ℝ → 𝕜) =ᵐ[unitIccMeasure] fun _ ↦ c := by
      filter_upwards [coeFn_hilbertSchmidtIntegralCLM K
          (finMeasSimpleFuncToLp ℝ 𝕜 unitIccMeasure 2 s),
        Measure.ae_ae_of_ae_prod (Lp.coeFn_const 2 (unitIccMeasure.prod unitIccMeasure) (1 : 𝕜))]
        with x hxK hK_slice
      rw [hxK]
      refine integral_congr_ae ?_
      filter_upwards [hK_slice, coeFn_finMeasSimpleFuncToLp unitIccMeasure 2 s] with y hyK hys
      change ((Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : 𝕜) : ℝ × ℝ → 𝕜) (x, y)) =
        Function.const (ℝ × ℝ) 1 (x, y) at hyK
      rw [hyK, Function.const_apply, one_mul, hys]
    have hmem :
        MemLp (hilbertSchmidtIntegralCLM K (finMeasSimpleFuncToLp ℝ 𝕜 unitIccMeasure 2 s) :
          ℝ → 𝕜) p₀ unitIccMeasure := (memLp_const c).ae_eq hae_const.symm
    refine ⟨hmem, ?_⟩
    rw [eLpNorm_congr_ae hae_const, ENNReal.coe_one, one_mul]
    have h1 : eLpNorm (fun _ : ℝ ↦ c) p₀ unitIccMeasure ≤ ENNReal.ofReal ‖c‖ := by
      refine (eLpNorm_le_of_ae_bound aestronglyMeasurable_const
        (Eventually.of_forall fun _ ↦ le_rfl)).trans_eq ?_
      simp
    have h2 : ENNReal.ofReal ‖c‖ ≤ eLpNorm (s.1 : ℝ → 𝕜) 1 unitIccMeasure := by
      have hs_int : Integrable (s.1 : ℝ → 𝕜) unitIccMeasure :=
        memLp_one_iff_integrable.1 (memLp_of_mem_finMeasSimpleFunc s.2 1)
      calc
        ENNReal.ofReal ‖c‖
            ≤ ENNReal.ofReal (∫ y, ‖s.1 y‖ ∂unitIccMeasure) :=
              ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
        _ = eLpNorm (s.1 : ℝ → 𝕜) 1 unitIccMeasure := by
              rw [eLpNorm_one_eq_lintegral_eNorm hs_int.aestronglyMeasurable,
                ← ofReal_integral_norm_eq_lintegral_eNorm hs_int]
    exact h1.trans (h2.trans (eLpNorm_le_eLpNorm_of_exponent_le hp₀))
  have hne_zero_of_agree :
      ∀ T_p : Lp 𝕜 p unitIccMeasure →L[𝕜] Lp 𝕜 p unitIccMeasure,
        (∀ (f : ℝ → 𝕜) (hf₂ : MemLp f 2 unitIccMeasure) (hfp : MemLp f p unitIccMeasure),
          (T_p (hfp.toLp f) : ℝ → 𝕜) =ᵐ[unitIccMeasure]
            (hilbertSchmidtIntegralCLM K (hf₂.toLp f) : ℝ → 𝕜)) →
        T_p ≠ 0 := by
    intro T_p h_agree h0
    have hf₂ : MemLp (fun _ : ℝ ↦ (1 : 𝕜)) 2 unitIccMeasure := memLp_const 1
    have hfp : MemLp (fun _ : ℝ ↦ (1 : 𝕜)) p unitIccMeasure := memLp_const 1
    have h_const_ae :
        (hilbertSchmidtIntegralCLM K (hf₂.toLp (fun _ ↦ 1)) : ℝ → 𝕜) =ᵐ[unitIccMeasure]
          fun _ ↦ (1 : 𝕜) := by
      filter_upwards [coeFn_hilbertSchmidtIntegralCLM K (hf₂.toLp (fun _ ↦ 1)),
        Measure.ae_ae_of_ae_prod (Lp.coeFn_const 2 (unitIccMeasure.prod unitIccMeasure) (1 : 𝕜))]
        with x hxK hK_slice
      rw [hxK]
      have hint : ∫ y, K (x, y) * hf₂.toLp (fun _ ↦ 1) y ∂unitIccMeasure =
          ∫ _ : ℝ, (1 : 𝕜) ∂unitIccMeasure :=
        integral_congr_ae ((hK_slice.and hf₂.coeFn_toLp).mono fun y ⟨hyK, hyu⟩ ↦ by
          change (Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : 𝕜) : ℝ × ℝ → 𝕜) (x, y) =
            Function.const (ℝ × ℝ) 1 (x, y) at hyK
          change (K : ℝ × ℝ → 𝕜) (x, y) * hf₂.toLp (fun _ ↦ 1) y = 1
          rw [show (K : ℝ × ℝ → 𝕜) (x, y) = 1 from hyK, hyu, mul_one])
      rw [hint, integral_const, unitIccMeasure_real_univ, one_smul]
    have h_tp_zero : (T_p (hfp.toLp (fun _ ↦ 1)) : ℝ → 𝕜) =ᵐ[unitIccMeasure] 0 := by
      rw [h0, zero_apply]
      exact Lp.coeFn_zero 𝕜 p unitIccMeasure
    have hzero_ae : (0 : ℝ → 𝕜) =ᵐ[unitIccMeasure] fun _ ↦ (1 : 𝕜) := by
      filter_upwards [h_agree (fun _ ↦ 1) hf₂ hfp, h_const_ae, h_tp_zero] with x h1 h2 h3
      exact h3.symm.trans (h1.trans h2)
    have hint0 : ∫ _ : ℝ, (0 : 𝕜) ∂unitIccMeasure = ∫ _ : ℝ, (1 : 𝕜) ∂unitIccMeasure :=
      integral_congr_ae hzero_ae
    simp only [integral_zero, integral_const, unitIccMeasure_real_univ, one_smul] at hint0
    exact zero_ne_one hint0
  have hnot_id := not_isCompactOperator_id_Lp_unitIccMeasure 𝕜 p
  rcases lt_trichotomy p 2 with hp_lt | rfl | hp_gt
  · obtain ⟨T_p, h_agree, _, hcomp⟩ :=
      existsUnique_compactOperator_hilbertSchmidt_Lp K (le_refl 1) (hbound 1 (le_refl 1)) hp1
        hp_top (Or.inl ⟨hp1, hp_lt⟩)
    exact ⟨T_p, h_agree, hcomp, hne_zero_of_agree T_p h_agree, hnot_id⟩
  · refine ⟨hilbertSchmidtIntegralCLM K, fun f hf₂ hfp ↦ ?_,
      isCompactOperator_hilbertSchmidtIntegralCLM K,
      hilbertSchmidtIntegralCLM_unitIcc_const_one_ne_zero 𝕜, hnot_id⟩
    have heq : hf₂.toLp f = hfp.toLp f := Lp.ext (hf₂.coeFn_toLp.trans hfp.coeFn_toLp.symm)
    rw [heq]
  · obtain ⟨T_p, h_agree, _, hcomp⟩ :=
      existsUnique_compactOperator_hilbertSchmidt_Lp K le_top (hbound ∞ le_top) hp1 hp_top
        (Or.inr ⟨hp_gt, hp_top.lt_top⟩)
    exact ⟨T_p, h_agree, hcomp, hne_zero_of_agree T_p h_agree, hnot_id⟩

end UnitIntervalExamples

section DyadicEndpointExamples

/-- The block-dyadic kernel on $\mathbb{N} \times \mathbb{N}$ defined by $K(k, n) = 2^{-n}$ for
$2^n \le k < 2^{n+1}$ and $0$ otherwise, witnessing endpoint sharpness at $p_0 = 1$. -/
def dyadicBlockKernel (𝕜 : Type*) [RCLike 𝕜] (p : ℕ × ℕ) : 𝕜 :=
  if 2 ^ p.2 ≤ p.1 ∧ p.1 < 2 ^ (p.2 + 1) then (2 : 𝕜)⁻¹ ^ p.2 else 0

private def dyadicBlockFinset (n : ℕ) : Finset ℕ := Finset.Ico (2 ^ n) (2 ^ (n + 1))

private lemma mem_dyadicBlockFinset {k n : ℕ} :
    k ∈ dyadicBlockFinset n ↔ 2 ^ n ≤ k ∧ k < 2 ^ (n + 1) := Finset.mem_Ico

private lemma card_dyadicBlockFinset (n : ℕ) : (dyadicBlockFinset n).card = 2 ^ n := by
  rw [dyadicBlockFinset, Nat.card_Ico]
  have h : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  exact Nat.sub_eq_of_eq_add h

private lemma disjoint_dyadicBlockFinset :
    Pairwise fun m n ↦ Disjoint (dyadicBlockFinset m) (dyadicBlockFinset n) := by
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · refine Finset.disjoint_left.2 fun k hkm hkn ↦ ?_
    rw [mem_dyadicBlockFinset] at hkm hkn
    have hpow : 2 ^ (m + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hlt
    omega
  · refine Finset.disjoint_left.2 fun k hkm hkn ↦ ?_
    rw [mem_dyadicBlockFinset] at hkm hkn
    have hpow : 2 ^ (n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hgt
    omega

private lemma enorm_dyadicBlockKernel_of_mem {𝕜 : Type*} [RCLike 𝕜] {k n : ℕ}
    (hk : k ∈ dyadicBlockFinset n) :
    ‖dyadicBlockKernel 𝕜 (k, n)‖ₑ = (2 : ℝ≥0∞)⁻¹ ^ n := by
  have hk' := mem_dyadicBlockFinset.1 hk
  simp only [dyadicBlockKernel, hk', and_self, ↓reduceIte, eNorm_pow]
  have h2 : ‖(2 : 𝕜)⁻¹‖ₑ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ofReal_norm, norm_inv, show ‖(2 : 𝕜)‖ = 2 by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [h2]

private lemma dyadicBlockKernel_eq_zero_of_notMem {𝕜 : Type*} [RCLike 𝕜] {k n : ℕ}
    (hk : k ∉ dyadicBlockFinset n) :
    dyadicBlockKernel 𝕜 (k, n) = 0 := by
  rw [mem_dyadicBlockFinset] at hk
  simp [dyadicBlockKernel, hk]

private lemma dyadicBlockKernel_col_lintegral (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ∫⁻ k, ‖dyadicBlockKernel 𝕜 (k, n)‖ₑ ∂Measure.count = 1 := by
  rw [MeasureTheory.lintegral_count]
  rw [tsum_eq_sum (s := dyadicBlockFinset n) (fun k hk ↦ by
    simp [dyadicBlockKernel_eq_zero_of_notMem hk])]
  calc
    ∑ k ∈ dyadicBlockFinset n, ‖dyadicBlockKernel 𝕜 (k, n)‖ₑ
        = ∑ _ ∈ dyadicBlockFinset n, (2 : ℝ≥0∞)⁻¹ ^ n :=
          Finset.sum_congr rfl fun k hk ↦ enorm_dyadicBlockKernel_of_mem hk
    _ = ((2 ^ n : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n := by
          rw [Finset.sum_const, card_dyadicBlockFinset, nsmul_eq_mul]
    _ = (2 * (2 : ℝ≥0∞)⁻¹) ^ n := by
          rw [Nat.cast_pow, Nat.cast_ofNat, mul_pow]
    _ = 1 := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

private lemma dyadicBlockKernel_col_lintegral_sq (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ∫⁻ k, ‖dyadicBlockKernel 𝕜 (k, n)‖ₑ ^ 2 ∂Measure.count = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [MeasureTheory.lintegral_count]
  rw [tsum_eq_sum (s := dyadicBlockFinset n) (fun k hk ↦ by
    simp [dyadicBlockKernel_eq_zero_of_notMem hk])]
  calc
    ∑ k ∈ dyadicBlockFinset n, ‖dyadicBlockKernel 𝕜 (k, n)‖ₑ ^ 2
        = ∑ _ ∈ dyadicBlockFinset n, ((2 : ℝ≥0∞)⁻¹ ^ n) ^ 2 :=
          Finset.sum_congr rfl fun k hk ↦ by rw [enorm_dyadicBlockKernel_of_mem hk]
    _ = ((2 ^ n : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ n * (2 : ℝ≥0∞)⁻¹ ^ n) := by
          rw [Finset.sum_const, card_dyadicBlockFinset, nsmul_eq_mul, sq]
    _ = (((2 ^ n : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n) * (2 : ℝ≥0∞)⁻¹ ^ n := by ring
    _ = (2 : ℝ≥0∞)⁻¹ ^ n := by
          have h1 : ((2 ^ n : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n = 1 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
              ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
          rw [h1, one_mul]

private lemma eLpNorm_dyadicBlockKernel_sq (𝕜 : Type*) [RCLike 𝕜] :
    eLpNorm (dyadicBlockKernel 𝕜) 2 (Measure.count.prod Measure.count) ^ 2 = 2 := by
  have hmeas : Measurable (fun p : ℕ × ℕ ↦ ‖dyadicBlockKernel 𝕜 p‖ₑ ^ 2) :=
    Measurable.of_discrete
  have h2_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2_ne_zero h2_ne_top
    Measurable.of_discrete.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  calc
    ∫⁻ p, ‖dyadicBlockKernel 𝕜 p‖ₑ ^ (2 : ℝ) ∂(Measure.count.prod Measure.count)
        = ∫⁻ p, ‖dyadicBlockKernel 𝕜 p‖ₑ ^ 2 ∂(Measure.count.prod Measure.count) := by
          congr 1; ext p; exact ENNReal.rpow_two _
    _ = ∫⁻ n, ∫⁻ k, ‖dyadicBlockKernel 𝕜 (k, n)‖ₑ ^ 2 ∂Measure.count ∂Measure.count :=
          MeasureTheory.lintegral_prod_symm _ hmeas.aemeasurable
    _ = ∫⁻ n, (2 : ℝ≥0∞)⁻¹ ^ n ∂Measure.count := by
          congr 1; ext n; exact dyadicBlockKernel_col_lintegral_sq 𝕜 n
    _ = ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n := MeasureTheory.lintegral_count _
    _ = (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ := ENNReal.tsum_geometric (2 : ℝ≥0∞)⁻¹
    _ = 2 := by
          have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
            have h2 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
              rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
            rw [← h2]
            exact ENNReal.add_sub_cancel_right (by norm_num)
          rw [hsub, inv_inv]

/-- The block-dyadic kernel belongs to $\ell^2(\mathbb{N} \times \mathbb{N}; \mathbb{K})$. -/
theorem memLp_two_dyadicBlockKernel (𝕜 : Type*) [RCLike 𝕜] :
    MemLp (dyadicBlockKernel 𝕜) 2 (Measure.count.prod Measure.count) := by
  change eLpNorm (dyadicBlockKernel 𝕜) 2 (Measure.count.prod Measure.count) < ∞
  by_contra hnot
  rw [not_lt, top_le_iff] at hnot
  have hsq := eLpNorm_dyadicBlockKernel_sq 𝕜
  rw [hnot] at hsq
  simp at hsq

/-- The squared $\ell^2$-norm of the block-dyadic kernel equals $2$. -/
theorem norm_dyadicBlockKernel_sq (𝕜 : Type*) [RCLike 𝕜] :
    ‖(memLp_two_dyadicBlockKernel 𝕜).toLp (dyadicBlockKernel 𝕜)‖ ^ 2 = 2 := by
  rw [Lp.norm_toLp, ← ENNReal.toReal_pow, eLpNorm_dyadicBlockKernel_sq]
  norm_num

private def dyadicBlockOpL1Fun (𝕜 : Type*) [RCLike 𝕜] (u : ℕ → 𝕜) (k : ℕ) : 𝕜 :=
  ∑' n, dyadicBlockKernel 𝕜 (k, n) * u n

private lemma dyadicBlockOpL1Fun_summable {𝕜 : Type*} [RCLike 𝕜] (u : ℕ → 𝕜) (k : ℕ) :
    Summable fun n ↦ dyadicBlockKernel 𝕜 (k, n) * u n := by
  by_cases hex : ∃ n₀ : ℕ, k ∈ dyadicBlockFinset n₀
  · obtain ⟨n₀, hn₀⟩ := hex
    refine summable_of_ne_finset_zero (s := {n₀}) fun n hn ↦ ?_
    have hne : n ≠ n₀ := by simpa using hn
    have hkn : k ∉ dyadicBlockFinset n :=
      Finset.disjoint_right.1 (disjoint_dyadicBlockFinset hne) hn₀
    rw [dyadicBlockKernel_eq_zero_of_notMem hkn, zero_mul]
  · push Not at hex
    refine summable_of_ne_finset_zero (s := ∅) fun n _ ↦ ?_
    rw [dyadicBlockKernel_eq_zero_of_notMem (hex n), zero_mul]

private lemma integrable_mul_dyadicBlockKernel {𝕜 : Type*} [RCLike 𝕜] (u : ℕ → 𝕜) (k : ℕ) :
    Integrable (fun n ↦ dyadicBlockKernel 𝕜 (k, n) * u n) Measure.count := by
  rw [← memLp_one_iff_integrable]
  change eLpNorm (fun n ↦ dyadicBlockKernel 𝕜 (k, n) * u n) 1 Measure.count < ∞
  rw [eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable,
    MeasureTheory.lintegral_count]
  by_cases hex : ∃ n₀ : ℕ, k ∈ dyadicBlockFinset n₀
  · obtain ⟨n₀, hn₀⟩ := hex
    rw [tsum_eq_single n₀]
    · exact eNorm_lt_top
    · intro n hne
      have hkn : k ∉ dyadicBlockFinset n :=
        Finset.disjoint_right.1 (disjoint_dyadicBlockFinset hne) hn₀
      simp [dyadicBlockKernel_eq_zero_of_notMem hkn]
  · push Not at hex
    have hzero : ∀ n, ‖dyadicBlockKernel 𝕜 (k, n) * u n‖ₑ = 0 := fun n ↦ by
      simp [dyadicBlockKernel_eq_zero_of_notMem (hex n)]
    simp only [hzero, tsum_zero, ENNReal.zero_lt_top]

private lemma eLpNorm_dyadicBlockOpL1Fun_le {𝕜 : Type*} [RCLike 𝕜] (u : ℕ → 𝕜) :
    eLpNorm (dyadicBlockOpL1Fun 𝕜 u) 1 Measure.count ≤ eLpNorm u 1 Measure.count := by
  rw [eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable,
    MeasureTheory.lintegral_count, MeasureTheory.lintegral_count]
  have hpt : ∀ k : ℕ,
      ‖dyadicBlockOpL1Fun 𝕜 u k‖ₑ ≤ ∑' n, ‖dyadicBlockKernel 𝕜 (k, n)‖ₑ * ‖u n‖ₑ := by
    intro k
    dsimp only [dyadicBlockOpL1Fun]
    by_cases hex : ∃ n₀ : ℕ, k ∈ dyadicBlockFinset n₀
    · obtain ⟨n₀, hn₀⟩ := hex
      rw [tsum_eq_single n₀]
      · rw [eNorm_mul]
        exact le_tsum (fun n ↦ ‖dyadicBlockKernel 𝕜 (k, n)‖ₑ * ‖u n‖ₑ) n₀
      · intro n hne
        have hkn : k ∉ dyadicBlockFinset n :=
          Finset.disjoint_right.1 (disjoint_dyadicBlockFinset hne) hn₀
        rw [dyadicBlockKernel_eq_zero_of_notMem hkn, zero_mul]
    · push Not at hex
      have hzero : ∀ n, dyadicBlockKernel 𝕜 (k, n) * u n = 0 := fun n ↦ by
        rw [dyadicBlockKernel_eq_zero_of_notMem (hex n), zero_mul]
      simp only [hzero, tsum_zero, eNorm_zero, zero_le]
  calc
    ∑' k, ‖dyadicBlockOpL1Fun 𝕜 u k‖ₑ
        ≤ ∑' k, ∑' n, ‖dyadicBlockKernel 𝕜 (k, n)‖ₑ * ‖u n‖ₑ := tsum_le_tsum hpt
    _ = ∑' n, ∑' k, ‖dyadicBlockKernel 𝕜 (k, n)‖ₑ * ‖u n‖ₑ := tsum_comm
    _ = ∑' n, (∑' k, ‖dyadicBlockKernel 𝕜 (k, n)‖ₑ) * ‖u n‖ₑ := by
          congr 1; ext n; rw [ENNReal.tsum_mul_right]
    _ = ∑' n, ‖u n‖ₑ := by
          congr 1; ext n
          have hcol : ∑' k, ‖dyadicBlockKernel 𝕜 (k, n)‖ₑ = 1 := by
            rw [← MeasureTheory.lintegral_count]; exact dyadicBlockKernel_col_lintegral 𝕜 n
          rw [hcol, one_mul]

private lemma memLp_dyadicBlockOpL1Fun {𝕜 : Type*} [RCLike 𝕜]
    (u : Lp 𝕜 1 (Measure.count : Measure ℕ)) :
    MemLp (dyadicBlockOpL1Fun 𝕜 u) 1 Measure.count :=
  (eLpNorm_dyadicBlockOpL1Fun_le (u : ℕ → 𝕜)).trans_lt (Lp.memLp u).eLpNorm_lt_top

private lemma dyadicBlockOpL1Fun_add {𝕜 : Type*} [RCLike 𝕜] (u₁ u₂ : ℕ → 𝕜) (k : ℕ) :
    dyadicBlockOpL1Fun 𝕜 (fun n ↦ u₁ n + u₂ n) k =
      dyadicBlockOpL1Fun 𝕜 u₁ k + dyadicBlockOpL1Fun 𝕜 u₂ k := by
  dsimp only [dyadicBlockOpL1Fun]
  have hsum_add : (fun n ↦ dyadicBlockKernel 𝕜 (k, n) * (u₁ n + u₂ n)) =
      fun n ↦ dyadicBlockKernel 𝕜 (k, n) * u₁ n + dyadicBlockKernel 𝕜 (k, n) * u₂ n := by
    ext n; ring
  rw [hsum_add]
  exact (dyadicBlockOpL1Fun_summable u₁ k).tsum_add (dyadicBlockOpL1Fun_summable u₂ k)

private lemma dyadicBlockOpL1Fun_congr {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (h : ∀ n, u n = v n) (k : ℕ) :
    dyadicBlockOpL1Fun 𝕜 u k = dyadicBlockOpL1Fun 𝕜 v k := by
  simp only [dyadicBlockOpL1Fun, h]

/-- The block-dyadic operator $T_1 \colon \ell^1(\mathbb{N}; \mathbb{K}) \to
\ell^1(\mathbb{N}; \mathbb{K})$ given by $(T_1 u)(k) = \sum_{n=0}^{\infty} K(k, n) u(n)$. -/
def dyadicBlockOpL1 (𝕜 : Type*) [RCLike 𝕜] :
    Lp 𝕜 1 (Measure.count : Measure ℕ) →L[𝕜] Lp 𝕜 1 (Measure.count : Measure ℕ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_dyadicBlockOpL1Fun u).toLp (dyadicBlockOpL1Fun 𝕜 u)
      map_add' := fun u₁ u₂ ↦ by
        refine Lp.ext ?_
        have h1 := (memLp_dyadicBlockOpL1Fun (u₁ + u₂)).coeFn_toLp
        have h2 := (memLp_dyadicBlockOpL1Fun u₁).coeFn_toLp
        have h3 := (memLp_dyadicBlockOpL1Fun u₂).coeFn_toLp
        have hadd := Lp.coeFn_add u₁ u₂
        have hadd_out := Lp.coeFn_add
          ((memLp_dyadicBlockOpL1Fun u₁).toLp (dyadicBlockOpL1Fun 𝕜 u₁))
          ((memLp_dyadicBlockOpL1Fun u₂).toLp (dyadicBlockOpL1Fun 𝕜 u₂))
        change ∀ᵐ k ∂Measure.count, _ at h1 h2 h3 hadd hadd_out
        change ∀ᵐ k ∂Measure.count, _
        rw [Measure.ae_count_iff] at h1 h2 h3 hadd hadd_out ⊢
        intro k
        rw [h1, hadd_out, Pi.add_apply, h2, h3]
        rw [dyadicBlockOpL1Fun_congr (fun n ↦ (hadd n).trans (Pi.add_apply _ _ n)) k]
        exact dyadicBlockOpL1Fun_add (u₁ : ℕ → 𝕜) (u₂ : ℕ → 𝕜) k
      map_smul' := fun c u ↦ by
        refine Lp.ext ?_
        have h1 := (memLp_dyadicBlockOpL1Fun (c • u)).coeFn_toLp
        have h2 := (memLp_dyadicBlockOpL1Fun u).coeFn_toLp
        have hsmul := Lp.coeFn_smul c u
        have hsmul_out := Lp.coeFn_smul c
          ((memLp_dyadicBlockOpL1Fun u).toLp (dyadicBlockOpL1Fun 𝕜 u))
        change ∀ᵐ k ∂Measure.count, _ at h1 h2 hsmul hsmul_out
        change ∀ᵐ k ∂Measure.count, _
        rw [Measure.ae_count_iff] at h1 h2 hsmul hsmul_out ⊢
        intro k
        rw [RingHom.id_apply, h1, hsmul_out, Pi.smul_apply, h2]
        dsimp only [dyadicBlockOpL1Fun]
        have hpt :
            (fun n ↦
              dyadicBlockKernel 𝕜 (k, n) * ((c • u : Lp 𝕜 1 Measure.count) : ℕ → 𝕜) n) =
            fun n ↦ c * (dyadicBlockKernel 𝕜 (k, n) * u n) := by
          ext n; rw [hsmul, Pi.smul_apply, smul_eq_mul]; ring
        rw [hpt, tsum_mul_left, smul_eq_mul] }
    1 fun u ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Lp.norm_def]
      refine (ENNReal.toReal_le_toReal (Lp.memLp _).eLpNorm_ne_top
        (Lp.memLp u).eLpNorm_ne_top).2 ?_
      have hcoe := (memLp_dyadicBlockOpL1Fun u).coeFn_toLp
      rw [eLpNorm_congr_ae hcoe]
      exact eLpNorm_dyadicBlockOpL1Fun_le (u : ℕ → 𝕜)

/-- The block-dyadic operator $T_1$ is a contraction on $\ell^1(\mathbb{N}; \mathbb{K})$. -/
theorem norm_dyadicBlockOpL1_le_one (𝕜 : Type*) [RCLike 𝕜] :
    ‖dyadicBlockOpL1 𝕜‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise series formula $(T_1 u)(k) = \sum_{n=0}^{\infty} K(k, n) u(n)$ for every
$u \in \ell^1(\mathbb{N}; \mathbb{K})$ and $k \in \mathbb{N}$. -/
theorem dyadicBlockOpL1_apply (𝕜 : Type*) [RCLike 𝕜]
    (u : Lp 𝕜 1 (Measure.count : Measure ℕ)) (k : ℕ) :
    (dyadicBlockOpL1 𝕜 u : ℕ → 𝕜) k = ∑' n, dyadicBlockKernel 𝕜 (k, n) * u n := by
  have h := (memLp_dyadicBlockOpL1Fun u).coeFn_toLp
  change ∀ᵐ m ∂Measure.count, _ at h
  rw [Measure.ae_count_iff] at h
  exact h k

/-- **Sharpness at the bounded endpoint $p_0 = 1$**: on $(\mathbb{N}, \mu_{\mathrm{count}})$ with
counting measure, the block-dyadic kernel $K = \mathtt{dyadicBlockKernel}\;\mathbb{K}$ satisfies:
\begin{enumerate}[label=(\roman*)]
  \item $K \in \ell^2(\mathbb{N} \times \mathbb{N}; \mathbb{K})$ with
  $\lVert K \rVert_{\ell^2}^2 = 2$ and compact integral operator $T_2 := \mathcal{T}_K$ on
  $\ell^2(\mathbb{N}; \mathbb{K})$;
  \item $T_1 = \mathtt{dyadicBlockOpL1}\;\mathbb{K}$ has $\lVert T_1 \rVert \le 1$ and agrees
  with $T_2$ on $\mathrm{Simp}_{\mathrm{fin}}(\mathbb{N}, \mu_{\mathrm{count}}; \mathbb{K})$;
  \item for every $p \in (1, 2)$, $T_1$ and $T_2$ induce a nonzero, non-finite-rank, compact
  operator $T_p$ on $\ell^p(\mathbb{N}; \mathbb{K})$;
  \item however, $T_1$ is not compact on $\ell^1(\mathbb{N}; \mathbb{K})$.
\end{enumerate} -/
theorem exists_nonfiniteRank_compact_Lp_and_not_compact_L1 (𝕜 : Type*) [RCLike 𝕜] :
    let K₂ := (memLp_two_dyadicBlockKernel 𝕜).toLp (dyadicBlockKernel 𝕜)
    let T₂ := hilbertSchmidtIntegralCLM K₂
    let T₁ := dyadicBlockOpL1 𝕜
    (‖K₂‖ ^ 2 = 2 ∧ IsCompactOperator T₂) ∧
    (‖T₁‖ ≤ 1 ∧ ∀ s : finMeasSimpleFunc ℕ 𝕜 Measure.count,
      (T₁ (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 1 s) : ℕ → 𝕜) =
        (T₂ (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 2 s) : ℕ → 𝕜)) ∧
    (∀ (p : ℝ≥0∞) (hp1 : 1 < p), p < 2 →
      let _ : Fact (1 ≤ p) := ⟨hp1.le⟩
      ∃ T_p : Lp 𝕜 p Measure.count →L[𝕜] Lp 𝕜 p Measure.count,
        (∀ (f : ℕ → 𝕜) (hf₁ : MemLp f 1 Measure.count) (hfp : MemLp f p Measure.count),
          (T_p (hfp.toLp f) : ℕ → 𝕜) = (T₁ (hf₁.toLp f) : ℕ → 𝕜)) ∧
        (∀ (f : ℕ → 𝕜) (hf₂ : MemLp f 2 Measure.count) (hfp : MemLp f p Measure.count),
          (T_p (hfp.toLp f) : ℕ → 𝕜) = (T₂ (hf₂.toLp f) : ℕ → 𝕜)) ∧
        IsCompactOperator T_p ∧
        T_p ≠ 0 ∧
        ¬ FiniteDimensional 𝕜 (LinearMap.range T_p.toLinearMap)) ∧
    ¬ IsCompactOperator T₁ := by
  intro K₂ T₂ T₁
  have hK_sq : ‖K₂‖ ^ 2 = 2 := norm_dyadicBlockKernel_sq 𝕜
  have hT₂_comp : IsCompactOperator T₂ := isCompactOperator_hilbertSchmidtIntegralCLM K₂
  have hT₁_norm : ‖T₁‖ ≤ 1 := norm_dyadicBlockOpL1_le_one 𝕜
  have hK₂_ae : ∀ p : ℕ × ℕ, K₂ p = dyadicBlockKernel 𝕜 p := by
    intro p
    have h := (memLp_two_dyadicBlockKernel 𝕜).coeFn_toLp
    by_contra hne
    have h1 : (Measure.count.prod Measure.count) {p} = 0 :=
      nonpos_iff_eq_zero.1 ((measure_mono (Set.singleton_subset_iff.2 hne)).trans (ae_iff.1 h).le)
    have h2 : (Measure.count.prod Measure.count) {p} = 1 := by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod, Measure.count_singleton,
        Measure.count_singleton, one_mul]
    exact one_ne_zero (h2.symm.trans h1)
  have h_agree_simp : ∀ s : finMeasSimpleFunc ℕ 𝕜 Measure.count,
      (T₁ (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 1 s) : ℕ → 𝕜) =
        (T₂ (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 2 s) : ℕ → 𝕜) := by
    intro s
    have hs₁ := coeFn_finMeasSimpleFuncToLp (Measure.count : Measure ℕ) 1 s
    have hs₂ := coeFn_finMeasSimpleFuncToLp (Measure.count : Measure ℕ) 2 s
    have hT₂_ae := coeFn_hilbertSchmidtIntegralCLM K₂ (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 2 s)
    change ∀ᵐ k ∂Measure.count, _ at hs₁ hs₂ hT₂_ae
    rw [Measure.ae_count_iff] at hs₁ hs₂ hT₂_ae
    ext k
    rw [dyadicBlockOpL1_apply, hT₂_ae k]
    dsimp only
    have hfun :
        (fun n ↦ K₂ (k, n) * (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 2 s : ℕ → 𝕜) n) =
          fun n ↦ dyadicBlockKernel 𝕜 (k, n) * s.1 n := by
      ext n; rw [hK₂_ae (k, n), hs₂ n]
    have hint : ∫ n, K₂ (k, n) * (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 2 s : ℕ → 𝕜) n
        ∂Measure.count = ∑' n, dyadicBlockKernel 𝕜 (k, n) * s.1 n := by
      rw [hfun, MeasureTheory.integral_countable (integrable_mul_dyadicBlockKernel s.1 k)]
      congr 1; ext n; rw [MeasureTheory.count_real_singleton, one_smul]
    rw [hint]
    congr 1; ext n; rw [hs₁ n]
  let e : ℕ → finMeasSimpleFunc ℕ 𝕜 Measure.count := fun n ↦
    indicatorFinMeas {n} (measurableSet_singleton n) (by simp)
  have he_apply : ∀ n m : ℕ, (e n).1 m = if m = n then (1 : 𝕜) else 0 := fun n m ↦ by
    simp [e, indicatorFinMeas_apply]
  have hT₁_e : ∀ n k : ℕ,
      (T₁ (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 1 (e n)) : ℕ → 𝕜) k =
        dyadicBlockKernel 𝕜 (k, n) := by
    intro n k
    rw [dyadicBlockOpL1_apply]
    have hs₁ := coeFn_finMeasSimpleFuncToLp (Measure.count : Measure ℕ) 1 (e n)
    change ∀ᵐ m ∂Measure.count, _ at hs₁
    rw [Measure.ae_count_iff] at hs₁
    rw [tsum_eq_single n]
    · simp [hs₁, he_apply]
    · intro m hm
      simp [hs₁, he_apply, hm]
  refine ⟨⟨hK_sq, hT₂_comp⟩, ⟨hT₁_norm, h_agree_simp⟩, ?_, ?_⟩
  · intro p hp1 hp2
    have : Fact (1 ≤ p) := ⟨hp1.le⟩
    have hp_top : p ≠ ∞ := (hp2.trans (by norm_num)).ne
    have ⟨θ, hθ, hp_eq⟩ : ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        p⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ :=
      TauCeti.exists_inv_eq_of_mem_Ioo (by norm_num) ⟨hp1, hp2⟩
    have hcompat : ∀ s : finMeasSimpleFunc ℕ 𝕜 Measure.count,
        (T₁ (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 1 s) : ℕ → 𝕜) =ᵐ[Measure.count]
          (T₂ (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 2 s) : ℕ → 𝕜) := fun s ↦ by
      change ∀ᵐ k ∂Measure.count, _
      rw [Measure.ae_count_iff]
      exact fun k ↦ congr_fun (h_agree_simp s) k
    have hM₀ : ∀ s : finMeasSimpleFunc ℕ 𝕜 Measure.count,
        MemLp (T₂ (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 2 s) : ℕ → 𝕜) 1 Measure.count ∧
          eLpNorm (T₂ (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 2 s) : ℕ → 𝕜) 1 Measure.count ≤
            ↑(1 : ℝ≥0) * eLpNorm (s.1 : ℕ → 𝕜) 1 Measure.count := fun s ↦ by
      have hmem :
          MemLp (T₂ (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 2 s) : ℕ → 𝕜) 1 Measure.count :=
        (Lp.memLp (T₁ (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 1 s))).ae_eq (hcompat s)
      refine ⟨hmem, ?_⟩
      have hnorm_T1 :
          eLpNorm (T₁ (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 1 s) : ℕ → 𝕜) 1 Measure.count =
            ENNReal.ofReal ‖T₁ (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 1 s)‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      rw [← eLpNorm_congr_ae (hcompat s), hnorm_T1, ENNReal.coe_one, one_mul]
      calc
        ENNReal.ofReal ‖T₁ (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 1 s)‖
            ≤ ENNReal.ofReal (1 * ‖finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 1 s‖) :=
              ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm T₁ _).trans
                (mul_le_mul_of_nonneg_right hT₁_norm (norm_nonneg _)))
        _ = eLpNorm (s.1 : ℕ → 𝕜) 1 Measure.count := by
              rw [one_mul, norm_finMeasSimpleFuncToLp_eq_eLpNorm,
                ENNReal.ofReal_toReal (memLp_of_mem_finMeasSimpleFunc s.2 1).eLpNorm_ne_top]
    obtain ⟨T_p, hcompat_Tp, _, _, hcomp, h_agree2, h_agree1⟩ :=
      existsUnique_compactOperator_krasnoselskii (le_refl 1) (le_refl 1) hθ hp_eq hp_eq hp_top
        (by norm_num) T₂ hT₂_comp hM₀
    refine ⟨T_p, ?_, ?_, hcomp, ?_⟩
    · intro f hf₁ hfp
      have h_ae := h_agree1 (by norm_num) T₁ hcompat f hf₁ hfp
      change ∀ᵐ k ∂Measure.count, _ at h_ae
      rw [Measure.ae_count_iff] at h_ae
      exact funext h_ae
    · intro f hf₂ hfp
      have h_ae := h_agree2 (by norm_num) f hf₂ hfp
      change ∀ᵐ k ∂Measure.count, _ at h_ae
      rw [Measure.ae_count_iff] at h_ae
      exact funext h_ae
    let b : ℕ → finMeasSimpleFunc ℕ 𝕜 Measure.count := fun n ↦
      indicatorFinMeas (dyadicBlockFinset n : Set ℕ) (Finset.measurableSet _) (by simp)
    have hJm : ∀ n, MeasurableSet (dyadicBlockFinset n : Set ℕ) := fun _ ↦ Finset.measurableSet _
    have hJpos : ∀ n, 0 < (Measure.count : Measure ℕ) (dyadicBlockFinset n : Set ℕ) := fun n ↦ by
      rw [Measure.count_apply_finset, card_dyadicBlockFinset]
      exact Nat.cast_pos.2 (pow_pos (by norm_num) n)
    have hJfin : ∀ n, (Measure.count : Measure ℕ) (dyadicBlockFinset n : Set ℕ) < ∞ := fun _ ↦ by
      simp
    have hJdisj : Pairwise fun m n ↦
        Disjoint (dyadicBlockFinset m : Set ℕ) (dyadicBlockFinset n : Set ℕ) :=
      fun _ _ hmn ↦ Finset.disjoint_coe.2 (disjoint_dyadicBlockFinset hmn)
    have hli_b := linearIndependent_finMeas_of_disjoint (𝕜 := 𝕜) hJm hJpos hJfin hJdisj p
    let u_unit : ℕ → 𝕜ˣ := fun n ↦
      Units.mk0 ((2 : 𝕜)⁻¹ ^ n) (pow_ne_zero n (inv_ne_zero (by norm_num)))
    have hli_scaled := hli_b.units_smul u_unit
    have hv_eq : ∀ n, T_p (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count p (e n)) =
        (u_unit n : 𝕜) • finMeasSimpleFuncToLp ℕ 𝕜 Measure.count p (b n) := by
      intro n
      refine Lp.ext ?_
      have h_tp := hcompat_Tp (e n)
      have h_smul := Lp.coeFn_smul (u_unit n : 𝕜)
        (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count p (b n))
      have hb := coeFn_finMeasSimpleFuncToLp (Measure.count : Measure ℕ) p (b n)
      have hc := hcompat (e n)
      change ∀ᵐ k ∂Measure.count, _ at h_tp h_smul hb hc
      change ∀ᵐ k ∂Measure.count, _
      rw [Measure.ae_count_iff] at h_tp h_smul hb hc ⊢
      intro k
      rw [h_tp k, ← hc k, hT₁_e n k, h_smul, Pi.smul_apply, hb k, smul_eq_mul]
      simp only [u_unit, Units.val_mk0, b, indicatorFinMeas_apply, Finset.mem_coe,
        mem_dyadicBlockFinset, dyadicBlockKernel]
      split_ifs <;> simp
    have hli_v : LinearIndependent 𝕜 fun n ↦
        T_p (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count p (e n)) := by
      have hfun_eq : (fun n ↦ T_p (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count p (e n))) =
          fun n ↦ (u_unit n : 𝕜) • finMeasSimpleFuncToLp ℕ 𝕜 Measure.count p (b n) :=
        funext hv_eq
      rw [hfun_eq]
      exact hli_scaled
    refine ⟨fun h0 ↦ hli_v.ne_zero 0 (by simp [h0]), fun hfin ↦ ?_⟩
    let w : ℕ → LinearMap.range T_p.toLinearMap := fun n ↦
      ⟨T_p (finMeasSimpleFuncToLp ℕ 𝕜 Measure.count p (e n)), ⟨_, rfl⟩⟩
    have hli_w : LinearIndependent 𝕜 w :=
      hli_v.of_comp (LinearMap.range T_p.toLinearMap).subtype
    let N := Module.finrank 𝕜 (LinearMap.range T_p.toLinearMap) + 1
    have hle := (hli_w.comp (Fin.val : Fin N → ℕ) Fin.val_injective).fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    omega
  · intro hcomp
    let u : ℕ → Lp 𝕜 1 (Measure.count : Measure ℕ) :=
      fun n ↦ finMeasSimpleFuncToLp ℕ 𝕜 Measure.count 1 (e n)
    have hu_norm : ∀ n, ‖u n‖ ≤ 1 := fun n ↦ by
      rw [norm_finMeasSimpleFuncToLp_eq_eLpNorm,
        eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable,
        MeasureTheory.lintegral_count, tsum_eq_single n]
      · simp [he_apply]
      · intro m hm; simp [he_apply n m, hm]
    obtain ⟨m, n, hmn, hdist⟩ := hcomp.exists_dist_lt_of_norm_le hu_norm one_pos
    have h_sub_fun : ∀ k,
        ((T₁ (u m) - T₁ (u n) : Lp 𝕜 1 Measure.count) : ℕ → 𝕜) k =
          (T₁ (u m) : ℕ → 𝕜) k - (T₁ (u n) : ℕ → 𝕜) k := by
      have hsub := Lp.coeFn_sub (T₁ (u m)) (T₁ (u n))
      change ∀ᵐ k ∂Measure.count, _ at hsub
      rw [Measure.ae_count_iff] at hsub
      exact hsub
    have hdiff_enorm : ∀ k : ℕ,
        ‖((T₁ (u m) - T₁ (u n) : Lp 𝕜 1 Measure.count) : ℕ → 𝕜) k‖ₑ =
          ‖dyadicBlockKernel 𝕜 (k, m)‖ₑ + ‖dyadicBlockKernel 𝕜 (k, n)‖ₑ := by
      intro k
      rw [h_sub_fun k, hT₁_e m k, hT₁_e n k]
      by_cases hkm : k ∈ dyadicBlockFinset m
      · have hkn : k ∉ dyadicBlockFinset n :=
          Finset.disjoint_left.1 (disjoint_dyadicBlockFinset hmn.ne) hkm
        rw [dyadicBlockKernel_eq_zero_of_notMem hkn, sub_zero, eNorm_zero, add_zero]
      · rw [dyadicBlockKernel_eq_zero_of_notMem hkm, zero_sub, eNorm_neg, eNorm_zero, zero_add]
    have hnorm_two : dist (T₁ (u m)) (T₁ (u n)) = 2 := by
      rw [dist_eq_norm, Lp.norm_def]
      have hel :
          eLpNorm ((T₁ (u m) - T₁ (u n) : Lp 𝕜 1 Measure.count) : ℕ → 𝕜) 1 Measure.count = 2 := by
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
          MeasureTheory.lintegral_count]
        simp_rw [hdiff_enorm]
        rw [tsum_add, ← MeasureTheory.lintegral_count, ← MeasureTheory.lintegral_count,
          dyadicBlockKernel_col_lintegral, dyadicBlockKernel_col_lintegral]
        norm_num
      rw [hel, ENNReal.toReal_ofNat]
    change dist (T₁ (u m)) (T₁ (u n)) < 1 at hdist
    linarith

end DyadicEndpointExamples

end PaperLib.Interpolation
