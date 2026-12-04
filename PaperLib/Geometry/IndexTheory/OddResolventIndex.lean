/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticOperator

import PaperLib.Geometry.IndexTheory.ParametrixTrace
import TauCeti.Analysis.Pseudodifferential.OffDiagonalKernel

/-!
# Odd-Dimensional Resolvent Trace Asymptotic and Index Vanishing

Completes the proof of the Atiyah–Singer Elliptic Fredholm & Odd-Dimension Index Vanishing Theorem
by combining the global parametrix trace expansion (`ParametrixTrace`) with error kernel estimates
and the McKean–Singer resolvent supertrace identity (`EllipticResolvent`).

## Main declarations

- `TauCeti.chartErrKernel`, `TauCeti.chartErrLocal_eq_integral_kernel`,
  `TauCeti.exists_uniform_bound_chartErrKernel`: `O(μ^{-(2dN+2)})` remainder and off-diagonal
  commutator kernel bounds.
- `TauCeti.exists_globalErrSec_hs_bound`: `O(μ^{-(2dN+2)})` Hilbert–Schmidt norm bound for the
  global parametrix error via finite-sum duality.
- `TauCeti.exists_resolvent_trace_asymptotic`: single-operator resolvent trace asymptotic with
  vanishing odd-index coefficients.
- `TauCeti.odd_index_complexify_eq_zero`,
  `TauCeti.elliptic_isFredholm_and_odd_index_eq_zero_proof`: main theorem proof.
-/

open scoped Manifold ContDiff RealInnerProductSpace FourierTransform SchwartzMap
open MeasureTheory Filter Topology Real Bundle

noncomputable section

namespace TauCeti

open PaperLib

/-! ### 1. Error kernel bound, Hilbert–Schmidt norm bound, and resolvent comparison -/

private theorem isSymmetric_clm_pow {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {T : H' →L[ℂ] H'} (hT : T.toLinearMap.IsSymmetric) (M : ℕ) :
    ((T ^ M).toLinearMap).IsSymmetric := by
  induction M with
  | zero => intro x y; rfl
  | succ M ih =>
    intro x y
    simp only [ContinuousLinearMap.coe_coe]
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    have h1 : inner ℂ (T ((T ^ M) x)) y = inner ℂ ((T ^ M) x) (T y) := hT ((T ^ M) x) y
    have h2 : inner ℂ ((T ^ M) x) (T y) = inner ℂ x ((T ^ M) (T y)) := ih x (T y)
    have hcomm : T ((T ^ M) y) = (T ^ M) (T y) :=
      congrArg (fun L : H' →L[ℂ] H' ↦ L y) (Commute.pow_right (Commute.refl T) M)
    rw [h1, h2, ← hcomm]

section ErrorBoundAndResolventComparison

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {n : ℕ} {A : BallAtlas I M n}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] {rV : ℕ}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I] {rW : ℕ}

/-- Integral kernel of `chartErrLocal FrmV FrmW hD i N K hμ`. -/
def chartErrKernel (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (y z : CoordinateSpace n) : EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV) :=
  quantizationKernel (paramRemSymbol FrmV FrmW hD i N K hμ).coefficient y z +
    (Metric.ball (0 : CoordinateSpace n) (31 / 10))ᶜ.indicator
      (fun w ↦ Symbol.offDiagonalKernel (paramCommSymbol FrmV FrmW hD i N K hμ) w z) y

@[simp]
theorem chartErrKernel_of_mem_ball (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    {y : CoordinateSpace n} (hy : y ∈ Metric.ball (0 : CoordinateSpace n) (31 / 10))
    (z : CoordinateSpace n) :
    chartErrKernel FrmV FrmW hD i N K hμ y z =
      quantizationKernel (paramRemSymbol FrmV FrmW hD i N K hμ).coefficient y z := by
  have hy' : y ∉ (Metric.ball (0 : CoordinateSpace n) (31 / 10))ᶜ := not_not.2 hy
  rw [chartErrKernel, Set.indicator_of_notMem hy', add_zero]

/-- Integral kernel representation of the local parametrix error `chartErrLocal`. -/
theorem chartErrLocal_eq_integral_kernel (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) (hK : n < K + 1)
    {μ : ℝ} (hμ : 1 ≤ μ) (s : ComplexSection I F V) (y : CoordinateSpace n) :
    chartErrLocal FrmV FrmW hD i N K hμ s y =
      ∫ z, chartErrKernel FrmV FrmW hD i N K hμ y z (chartInput FrmV i s z) := by
  set u := chartInputSchwartz FrmV i s
  have hord : -((K + 1 : ℕ) : ℝ) < -(n : ℝ) := by
    have : (n : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hK
    linarith
  have hrem : quantizeSchwartzValue (paramRemSymbol FrmV FrmW hD i N K hμ).coefficient u y =
      ∫ z, quantizationKernel (paramRemSymbol FrmV FrmW hD i N K hμ).coefficient y z
        (chartInput FrmV i s z) := by
    rw [quantizeSchwartzValue_eq_integral_quantizationKernel
      ((paramRemSymbol FrmV FrmW hD i N K hμ).integrable_coefficient hord y)]
    simp only [u, chartInputSchwartz_apply]
  have hint_rem : Integrable (fun z ↦
      quantizationKernel (paramRemSymbol FrmV FrmW hD i N K hμ).coefficient y z
        (chartInput FrmV i s z)) := by
    have hcont : Continuous (fun z ↦
        quantizationKernel (paramRemSymbol FrmV FrmW hD i N K hμ).coefficient y z
          (chartInput FrmV i s z)) :=
      (continuous_quantizationKernel_right
        ((paramRemSymbol FrmV FrmW hD i N K hμ).integrable_coefficient hord y)).clm_apply
        (contDiff_chartInput FrmV i s).continuous
    have hcs : HasCompactSupport (fun z ↦
        quantizationKernel (paramRemSymbol FrmV FrmW hD i N K hμ).coefficient y z
          (chartInput FrmV i s z)) :=
      (hasCompactSupport_chartInput FrmV i s).mono (fun z hz h0 ↦
        hz (by dsimp only; rw [h0, map_zero]))
    exact hcont.integrable_of_hasCompactSupport hcs
  by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) (31 / 10)
  · have hcomm0 :
        quantizeSchwartzValue (paramCommSymbol FrmV FrmW hD i N K hμ).coefficient u y = 0 := by
      simp only [quantizeSchwartzValue_def,
        paramCommSymbol_eq_zero_of_notMem_annulus FrmV FrmW hD i N K hμ (Or.inl hy),
        zero_apply, smul_zero, integral_zero]
    rw [chartErrLocal_def, hrem, hcomm0, add_zero]
    refine integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only
      rw [chartErrKernel_of_mem_ball FrmV FrmW hD i N K hμ hy z])
  · have hy_not : y ∉ tsupport (u : CoordinateSpace n → EuclideanSpace ℂ (Fin rV)) := by
      intro hmem
      have hts : tsupport (u : CoordinateSpace n → EuclideanSpace ℂ (Fin rV)) ⊆
          Metric.closedBall 0 2 := by
        have heq : (u : CoordinateSpace n → EuclideanSpace ℂ (Fin rV)) = chartInput FrmV i s :=
          funext (chartInputSchwartz_apply FrmV i s)
        rw [heq]; exact tsupport_chartInput_subset FrmV i s
      exact hy (Metric.closedBall_subset_ball (by norm_num) (hts hmem))
    have hcs_u : HasCompactSupport (u : CoordinateSpace n → EuclideanSpace ℂ (Fin rV)) := by
      have heq : (u : CoordinateSpace n → EuclideanSpace ℂ (Fin rV)) = chartInput FrmV i s :=
        funext (chartInputSchwartz_apply FrmV i s)
      rw [heq]; exact hasCompactSupport_chartInput FrmV i s
    have hcomm : quantizeSchwartzValue (paramCommSymbol FrmV FrmW hD i N K hμ).coefficient u y =
        ∫ z, Symbol.offDiagonalKernel (paramCommSymbol FrmV FrmW hD i N K hμ) y z
          (chartInput FrmV i s z) := by
      rw [Symbol.quantizeSchwartzValue_eq_integral_offDiagonalKernel _ hcs_u hy_not]
      simp only [u, chartInputSchwartz_apply]
    have hint_comm : Integrable (fun z ↦
        Symbol.offDiagonalKernel (paramCommSymbol FrmV FrmW hD i N K hμ) y z
          (chartInput FrmV i s z)) := by
      have hcont : Continuous (fun z ↦
          Symbol.offDiagonalKernel (paramCommSymbol FrmV FrmW hD i N K hμ) y z
            (chartInput FrmV i s z)) := by
        refine continuous_iff_continuousAt.2 fun z ↦ ?_
        by_cases hz : z ∈ Metric.ball (0 : CoordinateSpace n) (25 / 10)
        · have hne : y ≠ z := fun h ↦ by
            subst h; exact hy (Metric.ball_subset_ball (by norm_num) hz)
          have hK_cont : ContinuousAt (fun z ↦
              Symbol.offDiagonalKernel (paramCommSymbol FrmV FrmW hD i N K hμ) y z) z :=
            ContinuousAt.comp
              (g := Function.uncurry
                (Symbol.offDiagonalKernel (paramCommSymbol FrmV FrmW hD i N K hμ)))
              ((Symbol.continuousOn_offDiagonalKernel _).continuousAt
                ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne))
              (continuousAt_const.prodMk continuousAt_id)
          exact hK_cont.clm_apply (contDiff_chartInput FrmV i s).continuous.continuousAt
        · refine (continuousAt_const (y := (0 : EuclideanSpace ℂ (Fin rV)))).congr ?_
          have hnot : z ∉ tsupport (chartInput FrmV i s) := fun h ↦
            hz (Metric.closedBall_subset_ball (by norm_num) (tsupport_chartInput_subset FrmV i s h))
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with w hw
          rw [hw, Pi.zero_apply, map_zero]
      have hcs : HasCompactSupport (fun z ↦
          Symbol.offDiagonalKernel (paramCommSymbol FrmV FrmW hD i N K hμ) y z
            (chartInput FrmV i s z)) :=
        (hasCompactSupport_chartInput FrmV i s).mono (fun z hz h0 ↦
          hz (by dsimp only; rw [h0, map_zero]))
      exact hcont.integrable_of_hasCompactSupport hcs
    rw [chartErrLocal_def, hrem, hcomm, ← integral_add hint_rem hint_comm]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have hyc : y ∈ (Metric.ball (0 : CoordinateSpace n) (31 / 10))ᶜ := hy
    rw [chartErrKernel, Set.indicator_of_mem hyc, add_apply]

/-- Uniform `O(μ^{-(2dN+2)})` bound on `chartErrKernel` for `K = (d+d)*N + n + 1`. -/
theorem exists_uniform_bound_chartErrKernel (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : ℝ} (hμ : 1 ≤ μ) (y z : CoordinateSpace n),
      z ∈ Metric.closedBall 0 2 →
        ‖chartErrKernel FrmV FrmW hD i N ((d + d) * N + n + 1) hμ y z‖ ≤
          C * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) := by
  set K : ℕ := (d + d) * N + n + 1
  set Mcomm : ℕ := (d + d) * N + n + 2
  obtain ⟨Crem, hCrem0, hCrem⟩ := exists_uniform_bound_paramRemSymbol FrmV FrmW hD i N K
  obtain ⟨Ccomm, hCcomm0, hCcomm⟩ :=
    exists_uniform_bound_frequencyLaplacianPow_paramCommSymbol FrmV FrmW hD i N K Mcomm
  set Irem : ℝ := ∫ η : CoordinateSpace n, (‖η‖ + 1) ^ (-((K + 1 : ℕ) : ℤ))
  set Icomm : ℝ := ∫ η : CoordinateSpace n, (‖η‖ + 1) ^ (-((1 + 2 * Mcomm : ℕ) : ℤ))
  have hIrem_nn : 0 ≤ Irem := integral_nonneg fun _ ↦ by positivity
  have hIcomm_nn : 0 ≤ Icomm := integral_nonneg fun _ ↦ by positivity
  set C1 : ℝ := ((2 * π) ^ n)⁻¹ * (Crem * Irem)
  set C2 : ℝ := ((2 * π) ^ n)⁻¹ * (Ccomm * Icomm)
  refine ⟨C1 + C2, add_nonneg (mul_nonneg (by positivity) (mul_nonneg hCrem0 hIrem_nn))
    (mul_nonneg (by positivity) (mul_nonneg hCcomm0 hIcomm_nn)), fun {μ} hμ y z hz ↦ ?_⟩
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  have hrem_le : ‖quantizationKernel (paramRemSymbol FrmV FrmW hD i N K hμ).coefficient y z‖ ≤
      C1 * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) := by
    have hk := norm_quantizationKernel_le (paramRemSymbol FrmV FrmW hD i N K hμ).coefficient y z
    rw [finrank_euclideanSpace_fin] at hk
    have hint : ∫ ξ : CoordinateSpace n,
          ‖(paramRemSymbol FrmV FrmW hD i N K hμ).coefficient (y, ξ)‖ ≤
        Crem * ∫ ξ : CoordinateSpace n, (‖ξ‖ + μ) ^ (-((K + 1 : ℕ) : ℤ)) := by
      rw [← integral_const_mul]
      have hord : -((K + 1 : ℕ) : ℝ) < -(n : ℝ) := by
        have : (n : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (show n < K + 1 by omega)
        linarith
      exact integral_mono
        ((paramRemSymbol FrmV FrmW hD i N K hμ).integrable_coefficient hord y).norm
        ((integrable_norm_add_zpow (n := n) (p := K + 1) (by omega) hμ_pos).const_mul Crem)
        (hCrem hμ y)
    rw [integral_norm_add_zpow_eq hμ_pos] at hint
    have hexp : (n : ℤ) - ((K + 1 : ℕ) : ℤ) = -(((d + d) * N + 2 : ℕ) : ℤ) := by omega
    rw [hexp] at hint
    calc ‖quantizationKernel (paramRemSymbol FrmV FrmW hD i N K hμ).coefficient y z‖
        ≤ ((2 * π) ^ n)⁻¹ * (Crem * (μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) * Irem)) :=
          hk.trans (mul_le_mul_of_nonneg_left hint (by positivity))
      _ = C1 * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) := by simp only [C1]; ring
  have hcomm_le : ‖(Metric.ball (0 : CoordinateSpace n) (31 / 10))ᶜ.indicator
        (fun w ↦ Symbol.offDiagonalKernel (paramCommSymbol FrmV FrmW hD i N K hμ) w z) y‖ ≤
      C2 * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) := by
    by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) (31 / 10)
    · have hy' : y ∉ (Metric.ball (0 : CoordinateSpace n) (31 / 10))ᶜ := not_not.2 hy
      rw [Set.indicator_of_notMem hy', norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hCcomm0 hIcomm_nn)) (by positivity)
    · have hyc : y ∈ (Metric.ball (0 : CoordinateSpace n) (31 / 10))ᶜ := hy
      rw [Set.indicator_of_mem hyc]
      have hy_ge : (31 / 10 : ℝ) ≤ ‖y‖ := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hy; exact hy
      have hz_le : ‖z‖ ≤ 2 := by rw [Metric.mem_closedBall, dist_zero_right] at hz; exact hz
      have hdist_ge : (1 : ℝ) ≤ ‖y - z‖ := by
        have htri : ‖y‖ - ‖z‖ ≤ ‖y - z‖ := by
          have := norm_add_le (y - z) z; rw [sub_add_cancel] at this; linarith
        linarith
      have hne : y ≠ z := fun h ↦ by subst h; simp at hdist_ge; linarith
      have hM_ord : (-1 : ℝ) - 2 * (Mcomm : ℝ) < -(n : ℝ) := by
        have : (n : ℝ) ≤ (Mcomm : ℝ) := by exact_mod_cast (show n ≤ Mcomm by omega)
        linarith
      rw [Symbol.offDiagonalKernel_eq _ hM_ord hne, norm_smul, norm_div, norm_pow, norm_neg,
        norm_one, one_pow, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      have hdiv_le : 1 / ‖y - z‖ ^ (2 * Mcomm) ≤ 1 := by
        rw [div_le_one (pow_pos (by linarith) _)]; exact one_le_pow₀ hdist_ge
      have hk := norm_quantizationKernel_le
        (Symbol.frequencyLaplacianPow Mcomm (paramCommSymbol FrmV FrmW hD i N K hμ)).coefficient y z
      rw [finrank_euclideanSpace_fin] at hk
      have hint : ∫ ξ : CoordinateSpace n,
            ‖(Symbol.frequencyLaplacianPow Mcomm
              (paramCommSymbol FrmV FrmW hD i N K hμ)).coefficient (y, ξ)‖ ≤
          Ccomm * ∫ ξ : CoordinateSpace n, (‖ξ‖ + μ) ^ (-((1 + 2 * Mcomm : ℕ) : ℤ)) := by
        rw [← integral_const_mul]
        refine integral_mono
          ((Symbol.frequencyLaplacianPow Mcomm _).integrable_coefficient hM_ord y).norm
          ((integrable_norm_add_zpow (n := n) (p := 1 + 2 * Mcomm) (by omega) hμ_pos).const_mul
            Ccomm)
          fun ξ ↦ ?_
        have h1 := hCcomm hμ y ξ
        have hexp : (-1 : ℤ) - (2 * Mcomm : ℤ) = -((1 + 2 * Mcomm : ℕ) : ℤ) := by omega
        rwa [hexp] at h1
      rw [integral_norm_add_zpow_eq hμ_pos] at hint
      have hpow_le : μ ^ ((n : ℤ) - ((1 + 2 * Mcomm : ℕ) : ℤ)) ≤
          μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) :=
        zpow_le_zpow_right₀ hμ (by omega)
      calc (1 / ‖y - z‖ ^ (2 * Mcomm)) *
            ‖quantizationKernel (Symbol.frequencyLaplacianPow Mcomm
              (paramCommSymbol FrmV FrmW hD i N K hμ)).coefficient y z‖
          ≤ 1 * (((2 * π) ^ n)⁻¹ * (Ccomm *
              (μ ^ ((n : ℤ) - ((1 + 2 * Mcomm : ℕ) : ℤ)) * Icomm))) :=
            mul_le_mul hdiv_le (hk.trans (mul_le_mul_of_nonneg_left hint (by positivity)))
              (norm_nonneg _) zero_le_one
        _ ≤ 1 * (((2 * π) ^ n)⁻¹ * (Ccomm *
              (μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) * Icomm))) := by
            gcongr
        _ = C2 * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) := by simp only [C2]; ring
  calc ‖chartErrKernel FrmV FrmW hD i N K hμ y z‖
      ≤ ‖quantizationKernel (paramRemSymbol FrmV FrmW hD i N K hμ).coefficient y z‖ +
          ‖(Metric.ball (0 : CoordinateSpace n) (31 / 10))ᶜ.indicator
            (fun w ↦ Symbol.offDiagonalKernel (paramCommSymbol FrmV FrmW hD i N K hμ) w z) y‖ :=
        norm_add_le _ _
    _ ≤ C1 * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) + C2 * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) :=
        add_le_add hrem_le hcomm_le
    _ = (C1 + C2) * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) := (add_mul _ _ _).symm

/-- Pointwise `L²` operator norm bound `‖chartErrLocal i s y‖ ≤ C * μ^{-(2dN+2)} * ‖s‖_{L²}`. -/
private theorem exists_pointwise_bound_chartErrLocal (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : ℝ} (hμ : 1 ≤ μ) (s : ComplexSection I F V) (y : CoordinateSpace n),
      ‖chartErrLocal FrmV FrmW hD i N ((d + d) * N + n + 1) hμ s y‖ ≤
        C * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) * ‖toBundleL2 FrmV s‖ := by
  set K : ℕ := (d + d) * N + n + 1
  obtain ⟨Cker, hCker0, hCker⟩ := exists_uniform_bound_chartErrKernel FrmV FrmW hD i N
  set B2 : Set (CoordinateSpace n) := Metric.closedBall 0 2
  have hB2_fin : volume B2 < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  have hK2 : IsCompact B2 := isCompact_closedBall _ _
  obtain ⟨Mth, hMth⟩ := hK2.exists_bound_of_continuousOn
    ((A.contDiff_thetaLoc i).continuous.norm.continuousOn)
  set Cpt : ℝ := Cker * max Mth 0 * Real.sqrt (volume B2).toReal
  refine ⟨Cpt, mul_nonneg (mul_nonneg hCker0 (le_max_right _ _)) (Real.sqrt_nonneg _),
    fun {μ} hμ s y ↦ ?_⟩
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  rw [chartErrLocal_eq_integral_kernel FrmV FrmW hD i N K (by omega) hμ s y]
  have hset : ∫ z, chartErrKernel FrmV FrmW hD i N K hμ y z (chartInput FrmV i s z) =
      ∫ z in B2, chartErrKernel FrmV FrmW hD i N K hμ y z (chartInput FrmV i s z) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      have h0 : chartInput FrmV i s z = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hz (tsupport_chartInput_subset FrmV i s h)
      rw [h0, map_zero]).symm
  rw [hset]
  have hint_l : IntegrableOn (fun z ↦ ‖chartErrKernel FrmV FrmW hD i N K hμ y z
      (chartInput FrmV i s z)‖) B2 := by
    have hcont_rem : ContinuousOn (fun z ↦
        quantizationKernel (paramRemSymbol FrmV FrmW hD i N K hμ).coefficient y z
          (chartInput FrmV i s z)) B2 :=
      ((continuous_quantizationKernel_right
        ((paramRemSymbol FrmV FrmW hD i N K hμ).integrable_coefficient (by
          have : (n : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (show n < K + 1 by omega)
          linarith) y)).clm_apply (contDiff_chartInput FrmV i s).continuous).continuousOn
    have hcont_comm : ContinuousOn (fun z ↦
        ((Metric.ball (0 : CoordinateSpace n) (31 / 10))ᶜ.indicator
          (fun w ↦ Symbol.offDiagonalKernel (paramCommSymbol FrmV FrmW hD i N K hμ) w z) y)
          (chartInput FrmV i s z)) B2 := by
      by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) (31 / 10)
      · have hy' : y ∉ (Metric.ball (0 : CoordinateSpace n) (31 / 10))ᶜ := not_not.2 hy
        simp_rw [Set.indicator_of_notMem hy', zero_apply]
        exact continuousOn_const
      · have hyc : y ∈ (Metric.ball (0 : CoordinateSpace n) (31 / 10))ᶜ := hy
        simp_rw [Set.indicator_of_mem hyc]
        have hsub : ∀ z ∈ B2, (y, z) ∈ {p : CoordinateSpace n × CoordinateSpace n | p.1 ≠ p.2} :=
          fun z hz (hEq : y = z) ↦ hy (hEq ▸ Metric.closedBall_subset_ball (by norm_num) hz)
        have hK : ContinuousOn (fun z ↦
            Symbol.offDiagonalKernel (paramCommSymbol FrmV FrmW hD i N K hμ) y z) B2 :=
          (Symbol.continuousOn_offDiagonalKernel _).comp
            (continuousOn_const.prodMk continuousOn_id) hsub
        exact hK.clm_apply (contDiff_chartInput FrmV i s).continuous.continuousOn
    exact ((hcont_rem.add hcont_comm).norm).integrableOn_compact hK2
  have hint_w1 : IntegrableOn (fun z ↦ ‖FrmV.weightedComplex s i z‖) B2 :=
    (FrmV.contDiff_weightedComplex s i).continuous.norm.continuousOn.integrableOn_compact hK2
  have hint_w2 : IntegrableOn (fun z ↦ ‖FrmV.weightedComplex s i z‖ ^ 2) B2 :=
    ((FrmV.contDiff_weightedComplex s i).continuous.norm.pow 2).continuousOn.integrableOn_compact
      hK2
  set I1 : ℝ := ∫ z in B2, ‖FrmV.weightedComplex s i z‖
  set I2 : ℝ := ∫ z in B2, ‖FrmV.weightedComplex s i z‖ ^ 2
  have hI1_nn : 0 ≤ I1 := setIntegral_nonneg Metric.isClosed_closedBall.measurableSet
    fun _ _ ↦ norm_nonneg _
  have hcs_B2 : I1 ≤ Real.sqrt (volume B2).toReal * Real.sqrt I2 := by
    have hquad : ∀ t : ℝ, 0 ≤ (volume B2).toReal * t ^ 2 - 2 * t * I1 + I2 := fun t ↦ by
      have hnn : 0 ≤ ∫ z in B2, (t - ‖FrmV.weightedComplex s i z‖) ^ 2 :=
        setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun _ _ ↦ sq_nonneg _
      have hexp : ∫ z in B2, (t - ‖FrmV.weightedComplex s i z‖) ^ 2 =
          (volume B2).toReal * t ^ 2 - 2 * t * I1 + I2 := by
        have h1 : ∀ z, (t - ‖FrmV.weightedComplex s i z‖) ^ 2 =
            (t ^ 2 - 2 * t * ‖FrmV.weightedComplex s i z‖) + ‖FrmV.weightedComplex s i z‖ ^ 2 :=
          fun _ ↦ by ring
        simp_rw [h1]
        have hint_c : Integrable (fun _ : CoordinateSpace n ↦ t ^ 2) (volume.restrict B2) :=
          integrableOn_const hB2_fin.ne
        have hint_m : Integrable (fun z ↦ 2 * t * ‖FrmV.weightedComplex s i z‖)
            (volume.restrict B2) := hint_w1.const_mul (2 * t)
        have hint_cm : Integrable (fun z ↦ t ^ 2 - 2 * t * ‖FrmV.weightedComplex s i z‖)
            (volume.restrict B2) := hint_c.sub hint_m
        rw [integral_add hint_cm hint_w2, integral_sub hint_c hint_m,
          integral_const_mul, setIntegral_const]
        simp only [Measure.real, smul_eq_mul]; ring
      linarith
    have hsq : I1 ^ 2 ≤ (volume B2).toReal * I2 := by
      by_cases hV0 : (volume B2).toReal = 0
      · have hlin : ∀ t : ℝ, 0 ≤ -2 * t * I1 + I2 := fun t ↦ by
          have := hquad t; rw [hV0, zero_mul] at this; linarith
        have hI10 : I1 = 0 := by
          by_contra hne
          have hpos : 0 < I1 := lt_of_le_of_ne hI1_nn (Ne.symm hne)
          have := hlin ((I2 + 1) / (2 * I1))
          have hcalc : -2 * ((I2 + 1) / (2 * I1)) * I1 + I2 = -1 := by field_simp; ring
          linarith
        rw [hI10, hV0]; simp
      · have hVpos : 0 < (volume B2).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hV0)
        have hmin := hquad (I1 / (volume B2).toReal)
        have hcalc : (volume B2).toReal * (I1 / (volume B2).toReal) ^ 2 -
            2 * (I1 / (volume B2).toReal) * I1 + I2 =
            (I2 * (volume B2).toReal - I1 ^ 2) / (volume B2).toReal := by field_simp; ring
        rw [hcalc, div_nonneg_iff] at hmin
        rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hI1_nn, Real.sqrt_mul ENNReal.toReal_nonneg] at h
  have hI2_le : I2 ≤ ‖toBundleL2 FrmV s‖ ^ 2 := by
    have htot : ‖toBundleL2 FrmV s‖ ^ 2 = ∑ j : Fin A.card,
        ∫ z in B2, ‖FrmV.weightedComplex s j z‖ ^ 2 := by
      have h1 : ‖toBundleL2 FrmV s‖ ^ 2 = (FrmV.complexInner s s).re := by
        rw [← inner_toBundleL2_eq_complexInner]
        exact (inner_self_eq_norm_sq (𝕜 := ℂ) (toBundleL2 FrmV s)).symm
      rw [h1, FrmV.complexInner_eq, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
        (FrmV.integrable_complexInner_term s s j)]
      have hpt_eq : (fun z ↦ Complex.reCLM
            (inner ℂ (FrmV.weightedComplex s j z) (FrmV.weightedComplex s j z))) =
          fun z ↦ ‖FrmV.weightedComplex s j z‖ ^ 2 :=
        funext fun z ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (FrmV.weightedComplex s j z)
      rw [hpt_eq]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        have h0 : FrmV.weightedComplex s j z = 0 :=
          image_eq_zero_of_notMem_tsupport fun ht ↦ hz (FrmV.tsupport_weightedComplex_subset _ _ ht)
        simp [h0]).symm
    rw [htot]
    refine Finset.single_le_sum (f := fun j ↦ ∫ z in B2, ‖FrmV.weightedComplex s j z‖ ^ 2)
      (fun j _ ↦ setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  have hsqrtI2 : Real.sqrt I2 ≤ ‖toBundleL2 FrmV s‖ := by
    have := Real.sqrt_le_sqrt hI2_le
    rwa [Real.sqrt_sq (norm_nonneg _)] at this
  calc ‖∫ z in B2, chartErrKernel FrmV FrmW hD i N K hμ y z (chartInput FrmV i s z)‖
      ≤ ∫ z in B2, ‖chartErrKernel FrmV FrmW hD i N K hμ y z (chartInput FrmV i s z)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z in B2, (Cker * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) * max Mth 0) *
          ‖FrmV.weightedComplex s i z‖ := by
        refine setIntegral_mono_on hint_l (hint_w1.const_mul _)
          Metric.isClosed_closedBall.measurableSet fun z hz ↦ ?_
        have hth : ‖A.thetaLoc i z‖ ≤ max Mth 0 := by
          have := hMth z hz; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
          exact this.trans (le_max_left _ _)
        calc ‖chartErrKernel FrmV FrmW hD i N K hμ y z (chartInput FrmV i s z)‖
            ≤ ‖chartErrKernel FrmV FrmW hD i N K hμ y z‖ * ‖chartInput FrmV i s z‖ :=
              (chartErrKernel FrmV FrmW hD i N K hμ y z).le_opNorm _
          _ = ‖chartErrKernel FrmV FrmW hD i N K hμ y z‖ *
                (‖A.thetaLoc i z‖ * ‖FrmV.weightedComplex s i z‖) := by
              rw [chartInput_apply, norm_smul]
          _ ≤ (Cker * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) *
                (max Mth 0 * ‖FrmV.weightedComplex s i z‖) :=
              mul_le_mul (hCker hμ y z hz)
                (mul_le_mul_of_nonneg_right hth (norm_nonneg _))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hCker0 (by positivity))
          _ = _ := by ring
    _ = (Cker * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) * max Mth 0) * I1 := integral_const_mul _ _
    _ ≤ (Cker * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) * max Mth 0) *
          (Real.sqrt (volume B2).toReal * ‖toBundleL2 FrmV s‖) :=
        mul_le_mul_of_nonneg_left
          (hcs_B2.trans (mul_le_mul_of_nonneg_left hsqrtI2 (Real.sqrt_nonneg _)))
          (mul_nonneg (mul_nonneg hCker0 (by positivity)) (le_max_right _ _))
    _ = Cpt * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) * ‖toBundleL2 FrmV s‖ := by simp only [Cpt]; ring

/-- **Hilbert–Schmidt norm bound for the global parametrix error `globalErrSec`**:
`∑' k, ‖globalErrSec (e k)‖_{L²}^2 ≤ (C_err * μ^{-(2dN+2)})^2`. -/
theorem exists_globalErrSec_hs_bound (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (N : ℕ)
    {κ : Type*} (b : HilbertBasis κ ℂ (BundleL2 FrmV))
    (e : κ → ComplexSection I F V) (he : ∀ k, toBundleL2 FrmV (e k) = b k) :
    ∃ Cerr : ℝ, 0 ≤ Cerr ∧ ∀ {μ : ℝ} (hμ : 1 ≤ μ),
      Summable (fun k : κ ↦
        ‖toBundleL2 FrmV (globalErrSec FrmV FrmW hD N ((d + d) * N + n + 1) hμ (e k))‖ ^ 2) ∧
      ∑' k : κ,
        ‖toBundleL2 FrmV (globalErrSec FrmV FrmW hD N ((d + d) * N + n + 1) hμ (e k))‖ ^ 2 ≤
          (Cerr * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) ^ 2 := by
  set K : ℕ := (d + d) * N + n + 1
  set B35 : Set (CoordinateSpace n) := Metric.closedBall 0 (35 / 10)
  have hB35_fin : volume B35 < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  have hchart : ∀ i : Fin A.card, ∃ Ci : ℝ, 0 ≤ Ci ∧ ∀ {μ : ℝ} (hμ : 1 ≤ μ) (S : Finset κ),
      ∑ k ∈ S, ‖toBundleL2 FrmV (chartErrSec FrmV FrmW hD i N K hμ (e k))‖ ^ 2 ≤
        Ci * (μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) ^ 2 := fun i ↦ by
    obtain ⟨Cpt, hCpt0, hCpt⟩ := exists_pointwise_bound_chartErrLocal FrmV FrmW hD i N
    obtain ⟨CL2, hCL2_nn, hCL2⟩ := norm_toBundleL2_complexSectionOfLocal_le FrmV i
    refine ⟨CL2 * (volume B35).toReal * ((rV : ℝ) * Cpt ^ 2), by positivity, fun {μ} hμ S ↦ ?_⟩
    have herr_lin : ∀ (c : κ → ℂ) (y : CoordinateSpace n),
        chartErrLocal FrmV FrmW hD i N K hμ (∑ k ∈ S, c k • e k) y =
          ∑ k ∈ S, c k • chartErrLocal FrmV FrmW hD i N K hμ (e k) y := fun c y ↦ by
      have hsch : chartInputSchwartz FrmV i (∑ k ∈ S, c k • e k) =
          ∑ k ∈ S, c k • chartInputSchwartz FrmV i (e k) := by
        rw [chartInputSchwartz_sum]; exact Finset.sum_congr rfl fun k _ ↦ chartInputSchwartz_smul ..
      have hq_sum : ∀ {m : ℝ} (sym : Symbol n (EuclideanSpace ℂ (Fin rV))
          (EuclideanSpace ℂ (Fin rV)) m),
          quantizeSchwartzValue sym.coefficient (∑ k ∈ S, c k • chartInputSchwartz FrmV i (e k)) y =
            ∑ k ∈ S, c k • quantizeSchwartzValue sym.coefficient
              (chartInputSchwartz FrmV i (e k)) y := fun sym ↦ by
        rw [sym.quantizeSchwartzValue_sum_right]
        exact Finset.sum_congr rfl fun k _ ↦ quantizeSchwartzValue_smul_right ..
      simp only [chartErrLocal_def, hsch, hq_sum, smul_add, Finset.sum_add_distrib]
    have hpt_a : ∀ (y : CoordinateSpace n) (a : Fin rV),
        ∑ k ∈ S, ‖(chartErrLocal FrmV FrmW hD i N K hμ (e k) y).ofLp a‖ ^ 2 ≤
          (Cpt * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) ^ 2 := fun y a ↦ by
      let v : κ → ℂ := fun k ↦ (chartErrLocal FrmV FrmW hD i N K hμ (e k) y).ofLp a
      let c : κ → ℂ := fun k ↦ star (v k)
      set secS : ComplexSection I F V := ∑ k ∈ S, c k • e k
      set X : ℝ := ∑ k ∈ S, ‖v k‖ ^ 2
      have hX_nn : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hnorm_secS : ‖toBundleL2 FrmV secS‖ ^ 2 = X := by
        have h1 : toBundleL2 FrmV secS = ∑ k ∈ S, c k • b k := by
          simp only [secS, map_sum, map_smul, he]
        rw [h1]
        have horth : ∀ k ∈ S, ∀ j ∈ S, k ≠ j → inner ℂ (c k • b k) (c j • b j) = 0 :=
          fun k _ j _ hkj ↦ by
            rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hkj, mul_zero, mul_zero]
        have hsq : ‖∑ k ∈ S, c k • b k‖ ^ 2 = ∑ k ∈ S, ‖c k • b k‖ ^ 2 := by
          simp_rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
          rw [sum_inner, map_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [inner_sum, Finset.sum_eq_single k
            (fun j hj hjk ↦ horth k hk j hj hjk.symm) (fun h ↦ (h hk).elim)]
        rw [hsq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, b.orthonormal.1 k, mul_one, norm_star]
      have hval : (chartErrLocal FrmV FrmW hD i N K hμ secS y).ofLp a = (X : ℂ) := by
        rw [herr_lin c y, WithLp.ofLp_sum, Finset.sum_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [PiLp.smul_apply, smul_eq_mul, c, v, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow]
      have hbound : X ≤ Cpt * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) * Real.sqrt X := by
        have h1 : X = ‖(chartErrLocal FrmV FrmW hD i N K hμ secS y).ofLp a‖ := by
          rw [hval, Complex.norm_real, Real.norm_of_nonneg hX_nn]
        have h2 : ‖(chartErrLocal FrmV FrmW hD i N K hμ secS y).ofLp a‖ ≤
            ‖chartErrLocal FrmV FrmW hD i N K hμ secS y‖ := PiLp.norm_apply_le _ a
        have h3 := hCpt hμ secS y
        have h4 : ‖toBundleL2 FrmV secS‖ = Real.sqrt X := by
          rw [← hnorm_secS, Real.sqrt_sq (norm_nonneg _)]
        calc X ≤ ‖chartErrLocal FrmV FrmW hD i N K hμ secS y‖ := h1.le.trans h2
          _ ≤ Cpt * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) * Real.sqrt X := by rwa [h4] at h3
      have hsq : X ^ 2 ≤ (Cpt * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) ^ 2 * X := by
        have h := pow_le_pow_left₀ hX_nn hbound 2
        rwa [mul_pow, Real.sq_sqrt hX_nn] at h
      by_cases hX0 : X = 0
      · rw [hX0]; positivity
      · have hXpos : 0 < X := lt_of_le_of_ne hX_nn (Ne.symm hX0)
        nlinarith
    have hpt_y : ∀ y : CoordinateSpace n,
        ∑ k ∈ S, ‖chartErrLocal FrmV FrmW hD i N K hμ (e k) y‖ ^ 2 ≤
          (rV : ℝ) * (Cpt * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) ^ 2 := fun y ↦ by
      have hre : ∑ k ∈ S, ‖chartErrLocal FrmV FrmW hD i N K hμ (e k) y‖ ^ 2 =
          ∑ a : Fin rV, ∑ k ∈ S, ‖(chartErrLocal FrmV FrmW hD i N K hμ (e k) y).ofLp a‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin rV ↦ ℂ) _
      rw [hre]
      calc ∑ a : Fin rV, ∑ k ∈ S, ‖(chartErrLocal FrmV FrmW hD i N K hμ (e k) y).ofLp a‖ ^ 2
          ≤ ∑ _a : Fin rV, (Cpt * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) ^ 2 :=
            Finset.sum_le_sum fun a _ ↦ hpt_a y a
        _ = (rV : ℝ) * (Cpt * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) ^ 2 := by simp
    have hint_k : ∀ k ∈ S, IntegrableOn
        (fun y ↦ ‖chartErrLocal FrmV FrmW hD i N K hμ (e k) y‖ ^ 2) B35 := fun k _ ↦
      ((contDiff_chartErrLocal FrmV FrmW hD i N K hμ (e k)).continuous.norm.pow 2).continuousOn
        |>.integrableOn_compact (isCompact_closedBall _ _)
    calc ∑ k ∈ S, ‖toBundleL2 FrmV (chartErrSec FrmV FrmW hD i N K hμ (e k))‖ ^ 2
        ≤ ∑ k ∈ S, CL2 * ∫ y in B35, ‖chartErrLocal FrmV FrmW hD i N K hμ (e k) y‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [chartErrSec_def]
            exact hCL2 _ (contDiff_chartErrLocal ..)
              (hasCompactSupport_chartErrLocal ..) (tsupport_chartErrLocal_subset ..)
      _ = CL2 * ∫ y in B35, ∑ k ∈ S, ‖chartErrLocal FrmV FrmW hD i N K hμ (e k) y‖ ^ 2 := by
          rw [← Finset.mul_sum, integral_finsetSum _ hint_k]
      _ ≤ CL2 * ∫ _y in B35, ((rV : ℝ) * (Cpt * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on (integrable_finsetSum _ hint_k)
              (integrableOn_const hB35_fin.ne) Metric.isClosed_closedBall.measurableSet
              fun y _ ↦ hpt_y y)
            hCL2_nn
      _ = CL2 * (volume B35).toReal * ((rV : ℝ) * Cpt ^ 2) *
            (μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) ^ 2 := by
          simp only [setIntegral_const, Measure.real, smul_eq_mul, mul_pow]; ring
  choose Ci hCi0 hCi using hchart
  set Ctot : ℝ := Real.sqrt ((A.card : ℝ) * ∑ i : Fin A.card, Ci i)
  refine ⟨Ctot, Real.sqrt_nonneg _, fun {μ} hμ ↦ ?_⟩
  have hfin : ∀ S : Finset κ,
      ∑ k ∈ S, ‖toBundleL2 FrmV (globalErrSec FrmV FrmW hD N K hμ (e k))‖ ^ 2 ≤
        (Ctot * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) ^ 2 := fun S ↦ by
    have hnorm_sum_sq : ∀ k : κ,
        ‖toBundleL2 FrmV (globalErrSec FrmV FrmW hD N K hμ (e k))‖ ^ 2 ≤
          (A.card : ℝ) * ∑ i : Fin A.card,
            ‖toBundleL2 FrmV (chartErrSec FrmV FrmW hD i N K hμ (e k))‖ ^ 2 := fun k ↦ by
      rw [globalErrSec_def, map_sum]
      have h1 : ‖∑ i : Fin A.card, toBundleL2 FrmV (chartErrSec FrmV FrmW hD i N K hμ (e k))‖ ≤
          ∑ i : Fin A.card, ‖toBundleL2 FrmV (chartErrSec FrmV FrmW hD i N K hμ (e k))‖ :=
        norm_sum_le _ _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin A.card))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖toBundleL2 FrmV (chartErrSec FrmV FrmW hD i N K hμ (e k))‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
    calc ∑ k ∈ S, ‖toBundleL2 FrmV (globalErrSec FrmV FrmW hD N K hμ (e k))‖ ^ 2
        ≤ ∑ k ∈ S, (A.card : ℝ) * ∑ i : Fin A.card,
            ‖toBundleL2 FrmV (chartErrSec FrmV FrmW hD i N K hμ (e k))‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hnorm_sum_sq k
      _ = (A.card : ℝ) * ∑ i : Fin A.card,
            ∑ k ∈ S, ‖toBundleL2 FrmV (chartErrSec FrmV FrmW hD i N K hμ (e k))‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (A.card : ℝ) * ∑ i : Fin A.card,
            (Ci i * (μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) ^ 2) := by
          gcongr with i _; exact hCi i hμ S
      _ = (Ctot * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) ^ 2 := by
          rw [← Finset.sum_mul, ← mul_assoc, mul_pow,
            Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ hCi0 i))]
  have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

private theorem laplacianResolvent_pow_laplacianPosAdd_pow (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) {lam : ℝ} (hlam : 0 < lam)
    (M : ℕ) (s : ComplexSection I F V) :
    ((laplacianResolvent FrmV FrmW hd hD hlam) ^ M)
      (toBundleL2 FrmV (((complexifyLinearMap (laplacianPosAdd FrmV FrmW D lam).1) ^ M) s)) =
      toBundleL2 FrmV s := by
  induction M generalizing s with
  | zero => simp
  | succ M ih =>
    rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih,
      laplacianResolvent_toBundleL2_laplacianPosAdd FrmV FrmW hd hD hlam]

/-- **Single-operator resolvent trace asymptotic**:
for `N = 2(n + 1)` and `μ ≥ 1`, `μ^{2dN} Tr((Δ₁ + μ^{2d})^{-N}) = ∑_{l=0}^n μ^{n-l} a_l + O(μ⁻¹)`
with `a_l = 0` for all odd `l`. -/
theorem exists_resolvent_trace_asymptotic (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D)
    {κ : Type*} (b : HilbertBasis κ ℂ (BundleL2 FrmV))
    (e : κ → ComplexSection I F V) (ν : κ → ℝ)
    (he : ∀ k, toBundleL2 FrmV (e k) = b k) (hν : ∀ k, 0 ≤ ν k)
    (hres : ∀ {lam : ℝ} (hlam : 0 < lam) (k : κ),
      laplacianResolvent FrmV FrmW hd hD hlam (b k) = (((ν k + lam : ℝ) : ℂ)⁻¹) • b k)
    (hsum : ∀ {lam : ℝ}, 0 < lam →
      Summable (fun k : κ ↦ ((ν k + lam)⁻¹ : ℝ) ^ (2 * (n + 1))))
    (hE1 : ((laplacianResolvent FrmV FrmW hd hD zero_lt_one) ^ (n + 1)).hilbertSchmidtEnergy b
      < ⊤) :
    ∃ (a : Fin (n + 1) → ℂ) (C : ℝ),
      (∀ l : Fin (n + 1), Odd l.1 → a l = 0) ∧
      ∀ μ : ℝ, 1 ≤ μ →
        ‖(((μ ^ (d + d)) ^ (2 * (n + 1)) : ℝ) : ℂ) *
            (∑' k : κ, (((ν k + μ ^ (d + d) : ℝ) : ℂ) ^ (2 * (n + 1)))⁻¹) -
          ∑ l : Fin (n + 1), (((μ ^ (n - l.1) : ℝ) : ℂ) * a l)‖ ≤ C * μ⁻¹ := by
  have hcount : Countable κ := by
    have hsupp := (hsum zero_lt_one).countable_support
    have huniv : Function.support (fun k : κ ↦ ((ν k + 1)⁻¹ : ℝ) ^ (2 * (n + 1))) = Set.univ := by
      ext k
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact pow_ne_zero _ (inv_ne_zero (by linarith [hν k]))
    rw [huniv] at hsupp
    exact Set.countable_univ_iff.1 hsupp
  let _ : Countable κ := hcount
  set N : ℕ := 2 * (n + 1)
  set K : ℕ := (d + d) * N + n + 1
  have hN_gt : n < (d + d) * N := by dsimp only [N]; nlinarith
  obtain ⟨a, Cpar, _, ha_odd, hpar⟩ :=
    exists_globalParamSec_trace_asymptotic FrmV FrmW hD N K hN_gt (by omega) b e he
  obtain ⟨Cerr, hCerr0, herr⟩ := exists_globalErrSec_hs_bound FrmV FrmW hD N b e he
  set CHS : ℝ := ((laplacianResolvent FrmV FrmW hd hD zero_lt_one) ^ (n + 1)).hilbertSchmidtNorm
  have hCHS_nn : 0 ≤ CHS := ContinuousLinearMap.hilbertSchmidtNorm_nonneg _
  refine ⟨a, Cpar + CHS * Cerr, ha_odd, fun μ hμ ↦ ?_⟩
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  set lam : ℝ := μ ^ (d + d)
  have hlam1 : 1 ≤ lam := one_le_pow₀ hμ
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  set R := laplacianResolvent FrmV FrmW hd hD hlam_pos
  have hpow_eig : ∀ k : κ, (R ^ N) (b k) = ((((ν k + lam)⁻¹ : ℝ) ^ N : ℝ) : ℂ) • b k := fun k ↦ by
    clear hpar herr
    induction N with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hres hlam_pos k, smul_smul,
        pow_succ, Complex.ofReal_mul, Complex.ofReal_inv]
  have hRN_inner : ∀ k : κ, inner ℂ (b k) ((R ^ N) (b k)) =
      (((ν k + lam : ℝ) : ℂ) ^ N)⁻¹ := fun k ↦ by
    rw [hpow_eig k, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
    simp [Complex.ofReal_inv, inv_pow]
  have hdiff_k : ∀ k : κ,
      (((ν k + lam : ℝ) : ℂ) ^ N)⁻¹ -
          inner ℂ (b k) (toBundleL2 FrmV (globalParamSec FrmV FrmW hD N K hμ (e k))) =
        -inner ℂ ((R ^ N) (b k))
          (toBundleL2 FrmV (globalErrSec FrmV FrmW hD N K hμ (e k))) := fun k ↦ by
    have hid := congrArg (fun u ↦ (R ^ N) (toBundleL2 FrmV u))
      (laplacianPosAdd_pow_globalParamSec FrmV FrmW hD N K hμ (e k))
    rw [laplacianResolvent_pow_laplacianPosAdd_pow FrmV FrmW hd hD hlam_pos N,
      map_add, map_add, he k] at hid
    rw [← hRN_inner k, hid, inner_add_right, sub_add_cancel_left]
    have hsym := isSymmetric_clm_pow (isSymmetric_laplacianResolvent FrmV FrmW hd hD hlam_pos) N
    exact congrArg Neg.neg (hsym (b k) _).symm
  obtain ⟨hEN_lt, hRN_le⟩ := hilbertSchmidtNorm_laplacianResolvent_pow_le FrmV FrmW hd hD b ν hν
    hres hE1 hlam1 (show n + 1 ≤ N by omega)
  have hsum_RN_sq : Summable (fun k : κ ↦ ‖(R ^ N) (b k)‖ ^ 2) ∧
      ∑' k : κ, ‖(R ^ N) (b k)‖ ^ 2 ≤ CHS ^ 2 := by
    have hfin : ∀ S : Finset κ,
        ∑ k ∈ S, ‖(R ^ N) (b k)‖ ^ 2 ≤ ((R ^ N).hilbertSchmidtEnergy b).toReal := fun S ↦ by
      have hle : ∑ k ∈ S, ENNReal.ofReal (‖(R ^ N) (b k)‖ ^ 2) ≤
          (R ^ N).hilbertSchmidtEnergy b := by
        rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
        refine (sum_le_tsum S).trans (le_of_eq ?_)
        refine tsum_congr fun k ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hle
      exact (ENNReal.ofReal_le_iff_le_toReal hEN_lt.ne).1 hle
    have hsum_e := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
    have htsum_eq : ∑' k : κ, ‖(R ^ N) (b k)‖ ^ 2 = ((R ^ N).hilbertSchmidtNorm) ^ 2 := by
      rw [(R ^ N).sq_hilbertSchmidtNorm b, ContinuousLinearMap.hilbertSchmidtEnergy_def]
      have hof : ENNReal.ofReal (∑' k : κ, ‖(R ^ N) (b k)‖ ^ 2) =
          ∑' k : κ, ‖(R ^ N) (b k)‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_e]
        refine tsum_congr fun k ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [← hof, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]
    exact ⟨hsum_e, by
      rw [htsum_eq]
      exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hRN_le 2⟩
  have hsum_resC : Summable (fun k : κ ↦ (((ν k + lam : ℝ) : ℂ) ^ N)⁻¹) := by
    refine Summable.of_norm ?_
    refine (hsum hlam_pos).congr fun k ↦ ?_
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith [hν k]), inv_pow]
  obtain ⟨hsum_par, hpar_bd⟩ := hpar hμ
  obtain ⟨hsum_err, herr_bd⟩ := herr hμ
  have hdiff_norm :
      ‖(∑' k : κ, (((ν k + lam : ℝ) : ℂ) ^ N)⁻¹) -
          (∑' k : κ, inner ℂ (b k)
            (toBundleL2 FrmV (globalParamSec FrmV FrmW hD N K hμ (e k))))‖ ≤
        CHS * Cerr * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) := by
    rw [← hsum_resC.tsum_sub hsum_par, tsum_congr hdiff_k]
    have hcs_fin : ∀ S : Finset κ,
        ∑ k ∈ S, ‖-inner ℂ ((R ^ N) (b k))
            (toBundleL2 FrmV (globalErrSec FrmV FrmW hD N K hμ (e k)))‖ ≤
          CHS * (Cerr * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) := fun S ↦ by
      have h1 : ∑ k ∈ S, ‖-inner ℂ ((R ^ N) (b k))
            (toBundleL2 FrmV (globalErrSec FrmV FrmW hD N K hμ (e k)))‖ ≤
          ∑ k ∈ S, ‖(R ^ N) (b k)‖ *
            ‖toBundleL2 FrmV (globalErrSec FrmV FrmW hD N K hμ (e k))‖ :=
        Finset.sum_le_sum fun k _ ↦ by rw [norm_neg]; exact norm_inner_le_norm _ _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun k ↦ ‖(R ^ N) (b k)‖)
        (fun k ↦ ‖toBundleL2 FrmV (globalErrSec FrmV FrmW hD N K hμ (e k))‖)
      have hs1 : ∑ k ∈ S, ‖(R ^ N) (b k)‖ ^ 2 ≤ CHS ^ 2 :=
        (hsum_RN_sq.1.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)).trans hsum_RN_sq.2
      have hs2 : ∑ k ∈ S, ‖toBundleL2 FrmV (globalErrSec FrmV FrmW hD N K hμ (e k))‖ ^ 2 ≤
          (Cerr * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) ^ 2 :=
        (hsum_err.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)).trans herr_bd
      have hsq : (∑ k ∈ S, ‖(R ^ N) (b k)‖ *
            ‖toBundleL2 FrmV (globalErrSec FrmV FrmW hD N K hμ (e k))‖) ^ 2 ≤
          (CHS * (Cerr * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)))) ^ 2 := by
        calc _ ≤ (∑ k ∈ S, ‖(R ^ N) (b k)‖ ^ 2) *
              (∑ k ∈ S, ‖toBundleL2 FrmV (globalErrSec FrmV FrmW hD N K hμ (e k))‖ ^ 2) := hcs
          _ ≤ CHS ^ 2 * (Cerr * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) ^ 2 :=
              mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
          _ = _ := (mul_pow _ _ 2).symm
      have hnn1 : 0 ≤ ∑ k ∈ S, ‖(R ^ N) (b k)‖ *
          ‖toBundleL2 FrmV (globalErrSec FrmV FrmW hD N K hμ (e k))‖ :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hnn2 : 0 ≤ CHS * (Cerr * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) :=
        mul_nonneg hCHS_nn (mul_nonneg hCerr0 (by positivity))
      exact h1.trans (by nlinarith)
    have hnorm_sum := summable_of_sum_le (fun _ ↦ norm_nonneg _) hcs_fin
    calc ‖∑' k : κ, -inner ℂ ((R ^ N) (b k))
            (toBundleL2 FrmV (globalErrSec FrmV FrmW hD N K hμ (e k)))‖
        ≤ ∑' k : κ, ‖-inner ℂ ((R ^ N) (b k))
            (toBundleL2 FrmV (globalErrSec FrmV FrmW hD N K hμ (e k)))‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ CHS * (Cerr * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) := hnorm_sum.tsum_le_of_sum_le hcs_fin
      _ = CHS * Cerr * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ)) := by ring
  have hpow_eq : lam ^ N = μ ^ ((d + d) * N) := (pow_mul μ (d + d) N).symm
  rw [hpow_eq]
  have hsplit : (((μ ^ ((d + d) * N) : ℝ) : ℂ) *
        (∑' k : κ, (((ν k + lam : ℝ) : ℂ) ^ N)⁻¹)) -
        ∑ l : Fin (n + 1), (((μ ^ (n - l.1) : ℝ) : ℂ) * a l) =
      (((μ ^ ((d + d) * N) : ℝ) : ℂ) *
        ((∑' k : κ, (((ν k + lam : ℝ) : ℂ) ^ N)⁻¹) -
          (∑' k : κ, inner ℂ (b k)
            (toBundleL2 FrmV (globalParamSec FrmV FrmW hD N K hμ (e k)))))) +
      ((((μ ^ ((d + d) * N) : ℝ) : ℂ) *
        (∑' k : κ, inner ℂ (b k)
          (toBundleL2 FrmV (globalParamSec FrmV FrmW hD N K hμ (e k))))) -
        ∑ l : Fin (n + 1), (((μ ^ (n - l.1) : ℝ) : ℂ) * a l)) := by ring
  rw [hsplit]
  have h1 : ‖(((μ ^ ((d + d) * N) : ℝ) : ℂ) *
        ((∑' k : κ, (((ν k + lam : ℝ) : ℂ) ^ N)⁻¹) -
          (∑' k : κ, inner ℂ (b k)
            (toBundleL2 FrmV (globalParamSec FrmV FrmW hD N K hμ (e k))))))‖ ≤
      CHS * Cerr * μ⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hμ_pos.le _)]
    have hmul := mul_le_mul_of_nonneg_left hdiff_norm (pow_nonneg hμ_pos.le ((d + d) * N))
    have hsimp : μ ^ ((d + d) * N) * (CHS * Cerr * μ ^ (-(((d + d) * N + 2 : ℕ) : ℤ))) =
        CHS * Cerr * μ ^ (-2 : ℤ) := by
      rw [mul_left_comm, ← zpow_natCast μ ((d + d) * N), ← zpow_add₀ hμ_pos.ne']
      congr 2; push_cast; ring
    rw [hsimp] at hmul
    have hle : μ ^ (-2 : ℤ) ≤ μ⁻¹ := by
      rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ hμ (by omega)
    exact hmul.trans (mul_le_mul_of_nonneg_left hle (mul_nonneg hCHS_nn hCerr0))
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ CHS * Cerr * μ⁻¹ + Cpar * μ⁻¹ := add_le_add h1 hpar_bd
    _ = (Cpar + CHS * Cerr) * μ⁻¹ := by ring

end ErrorBoundAndResolventComparison

/-! ### 2. Odd-dimensional index vanishing and complete proof of the megatheorem -/

section MainProof

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {n : ℕ} {A : BallAtlas I M n}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] {rV : ℕ}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I] {rW : ℕ}

/-- **Odd-dimensional complexified index vanishing**: on a closed smooth odd-dimensional manifold,
every positive-order elliptic differential operator has vanishing complexified analytical index. -/
theorem odd_index_complexify_eq_zero (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (hodd : Odd n) :
    LinearMap.index (complexifyLinearMap D.1) = 0 := by
  have hDadj : IsEllipticDifferentialOperator (formalAdjoint FrmV FrmW D) :=
    isElliptic_formalAdjoint FrmV FrmW hD
  obtain ⟨κ₁, b₁, e₁, ν₁, he₁, hν₁, heig₁, hres₁, hsum₁, hE₁⟩ :=
    exists_smooth_eigenbasis_laplacianPos FrmV FrmW hd hD
  obtain ⟨κ₂, b₂, e₂, ν₂, he₂, hν₂, heig₂, hres₂, hsum₂, hE₂⟩ :=
    exists_smooth_eigenbasis_laplacianPos FrmW FrmV hd hDadj
  obtain ⟨a₁, C₁, ha₁_odd, hC₁⟩ := exists_resolvent_trace_asymptotic FrmV FrmW hd hD
    b₁ e₁ ν₁ he₁ hν₁ hres₁ hsum₁ (hE₁ zero_lt_one)
  obtain ⟨a₂, C₂, ha₂_odd, hC₂⟩ := exists_resolvent_trace_asymptotic FrmW FrmV hd hDadj
    b₂ e₂ ν₂ he₂ hν₂ hres₂ hsum₂ (hE₂ zero_lt_one)
  have hzeroC : ((LinearMap.index (complexifyLinearMap D.1) : ℤ) : ℂ) = 0 := by
    refine eq_zero_of_odd_poly_asymptotic hodd (fun l ↦ a₁ l - a₂ l)
      (fun l hl ↦ by simp [ha₁_odd l hl, ha₂_odd l hl]) ⟨C₁ + C₂, fun μ hμ ↦ ?_⟩
    have hlam_pos : 0 < μ ^ (d + d) := pow_pos (lt_of_lt_of_le zero_lt_one hμ) _
    rw [index_complexify_eq_resolvent_supertrace FrmV FrmW hd hD
      b₁ e₁ ν₁ he₁ hν₁ heig₁ hsum₁ b₂ e₂ ν₂ he₂ hν₂ heig₂ hsum₂ hlam_pos]
    have hrew : ((((μ ^ (d + d)) ^ (2 * (n + 1)) : ℝ) : ℂ) *
          ((∑' k₁ : κ₁, (((ν₁ k₁ + μ ^ (d + d) : ℝ) : ℂ) ^ (2 * (n + 1)))⁻¹) -
            (∑' k₂ : κ₂, (((ν₂ k₂ + μ ^ (d + d) : ℝ) : ℂ) ^ (2 * (n + 1)))⁻¹))) -
          ∑ l : Fin (n + 1), (((μ ^ (n - l.1) : ℝ) : ℂ) * (a₁ l - a₂ l)) =
        ((((μ ^ (d + d)) ^ (2 * (n + 1)) : ℝ) : ℂ) *
            (∑' k₁ : κ₁, (((ν₁ k₁ + μ ^ (d + d) : ℝ) : ℂ) ^ (2 * (n + 1)))⁻¹) -
          ∑ l : Fin (n + 1), (((μ ^ (n - l.1) : ℝ) : ℂ) * a₁ l)) -
        ((((μ ^ (d + d)) ^ (2 * (n + 1)) : ℝ) : ℂ) *
            (∑' k₂ : κ₂, (((ν₂ k₂ + μ ^ (d + d) : ℝ) : ℂ) ^ (2 * (n + 1)))⁻¹) -
          ∑ l : Fin (n + 1), (((μ ^ (n - l.1) : ℝ) : ℂ) * a₂ l)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hrew]
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ C₁ * μ⁻¹ + C₂ * μ⁻¹ := add_le_add (hC₁ μ hμ) (hC₂ μ hμ)
      _ = (C₁ + C₂) * μ⁻¹ := (add_mul _ _ _).symm
  exact Int.cast_eq_zero.1 hzeroC

end MainProof

private theorem elliptic_isFredholm_and_odd_index_eq_zero_aux
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
    [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
    {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    FiniteDimensional ℝ (LinearMap.ker D.1) ∧
      FiniteDimensional ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) ∧
      (Odd (Module.finrank ℝ E) → LinearMap.index D.1 = 0) := by
  rcases isEmpty_or_nonempty M with _ | _
  · have : Subsingleton Cₛ^∞⟮I; F, V⟯ := subsingleton_sections_of_isEmpty
    have : Subsingleton Cₛ^∞⟮I; G, W⟯ := subsingleton_sections_of_isEmpty
    refine ⟨inferInstance, inferInstance, fun _ ↦
      LinearMap.index_of_bijective
        ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩⟩
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hdim | hdim
  · have : FiniteDimensional ℝ Cₛ^∞⟮I; F, V⟯ := finiteDimensional_sections_of_finrank_zero hdim
    have : FiniteDimensional ℝ Cₛ^∞⟮I; G, W⟯ := finiteDimensional_sections_of_finrank_zero hdim
    exact ⟨inferInstance, inferInstance, fun hodd ↦ absurd (hdim ▸ hodd) Nat.not_odd_zero⟩
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ F) with hF | _
  · have : Subsingleton Cₛ^∞⟮I; F, V⟯ := subsingleton_sections_of_finrank_fiber_zero hF
    have : Subsingleton Cₛ^∞⟮I; G, W⟯ :=
      subsingleton_codomain_sections_of_isElliptic_fiber_zero hdim hF hD
    refine ⟨inferInstance, inferInstance, fun _ ↦
      LinearMap.index_of_bijective
        ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hbij := bijective_of_isElliptic_order_zero hdim hD
    refine ⟨by rw [LinearMap.ker_eq_bot.2 hbij.1]; infer_instance,
      by rw [LinearMap.range_eq_top.2 hbij.2]; infer_instance,
      fun _ ↦ LinearMap.index_of_bijective hbij⟩
  obtain ⟨A, ⟨FrmV⟩, ⟨FrmW⟩⟩ :=
    exists_bundleFraming_pair (I := I) (M := M) (F := F) (V := V) (G := G) (W := W)
  have hker := finiteDimensional_ker_complexify FrmV FrmW hd hD
  have hcoker := finiteDimensional_coker_complexify FrmV FrmW hd hD
  exact ⟨finiteDimensional_ker_of_complexify D.1 hker,
    finiteDimensional_coker_of_complexify D.1 hcoker, fun hodd ↦
    (index_eq_index_complexify D.1 hker hcoker).trans
      (odd_index_complexify_eq_zero FrmV FrmW hd hD hodd)⟩

section Export

attribute [-instance] smoothFunctionsAlgebra smooth_functions_tower in
/-- Complete proof of `TauCeti.elliptic_isFredholm_and_odd_index_eq_zero`: on a closed smooth
manifold `M`, every elliptic differential operator between smooth finite-rank real vector bundles
is Fredholm (finite-dimensional kernel and cokernel), and has index zero whenever `dim M` is odd. -/
public theorem elliptic_isFredholm_and_odd_index_eq_zero_proof
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
    [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
    {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    FiniteDimensional ℝ (LinearMap.ker D.1) ∧
      FiniteDimensional ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) ∧
      (Odd (Module.finrank ℝ E) → LinearMap.index D.1 = 0) :=
  elliptic_isFredholm_and_odd_index_eq_zero_aux hD

end Export

end TauCeti
