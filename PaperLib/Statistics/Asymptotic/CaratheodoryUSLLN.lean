/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.IdentDistrib

import PaperLib.Probability.EmpiricalProcess.UniformStrongLaw

/-!
# Vector-Valued Dominated Carathéodory Uniform Strong Law of Large Numbers

This module extends the scalar dominated Carathéodory uniform strong law of large numbers
(`PaperLib.Probability.EmpiricalProcess.UniformStrongLaw`,
`PaperLib.ProbabilityTheory.uniform_strong_law_ae_compact`) to pushforward-law limits and
finite-dimensional real normed vector spaces on compact subsets of pseudometric parameter spaces,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Real-valued pushforward-law form**: rewrites the almost-sure uniform limit on a compact subset
   `K` of a pseudometric space as `θ ↦ ∫ x, F θ x ∂(μ.map (X 0))`.
2. **Euclidean vector-valued U-SLLN**: coordinatewise extension of
   `PaperLib.ProbabilityTheory.uniform_strong_law_ae_compact` to `EuclideanSpace ℝ (Fin d)`.
3. **Finite-dimensional vector-valued U-SLLN**: extension to arbitrary finite-dimensional real
   normed spaces `E` via a finite basis continuous linear equivalence, together with its
   pushforward-law variant.

## Main results

* `PaperLib.ProbabilityTheory.ae_tendstoUniformlyOn_sampleAvg_map_of_continuousOn`: real-valued
  dominated Carathéodory uniform strong law of large numbers with pushforward-law limit.
* `PaperLib.ProbabilityTheory.ae_tendstoUniformlyOn_sampleAvg_euclidean_of_continuousOn`: Euclidean
  vector-valued dominated Carathéodory U-SLLN.
* `PaperLib.ProbabilityTheory.ae_tendstoUniformlyOn_sampleAvg_of_continuousOn_finiteDimensional`
  and
  `PaperLib.ProbabilityTheory.ae_tendstoUniformlyOn_sampleAvg_map_of_continuousOn_finiteDimensional`
  (general finite-dimensional vector-valued dominated Carathéodory U-SLLN and pushforward-law form).

## References

* R. I. Jennrich, *Asymptotic Properties of Non-Linear Least Squares Estimators*, The Annals of
  Mathematical Statistics (1969), `doi:10.1214/aoms/1177697731`.
* W. K. Newey and D. McFadden, *Large sample estimation and hypothesis testing*, in *Handbook of
  Econometrics*, Vol. 4, Ch. 36, Elsevier, 1994, `doi:10.1016/s1573-4412(05)80005-4`.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, Cambridge, 1998,
  ISBN 978-0-521-78450-4, `doi:10.1017/cbo9780511802256`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  ISBN 978-3-030-61871-1, `doi:10.1007/978-3-030-61871-1`.

## Tags

Carathéodory integrand, uniform strong law of large numbers, Bochner integral,
finite-dimensional normed space
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Real-Valued Pushforward-Law Form -/

section RealPushforward

/-- **Real-Valued Dominated Carathéodory Uniform SLLN (pushforward-law form)**:
for pairwise independent identically distributed samples `X : ℕ → Ω → α` under a probability
measure `μ`, and a Carathéodory family `F : Θ → α → ℝ` continuous on a compact subset `K` of a
pseudometric space `Θ`, measurable in `x` for each `θ ∈ K`, and dominated by `g` integrable along
`X 0`, the sample averages converge uniformly on `K` almost surely to
`θ ↦ ∫ x, F θ x ∂(μ.map (X 0))`. -/
theorem ae_tendstoUniformlyOn_sampleAvg_map_of_continuousOn {Ω α Θ : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace α] {X : ℕ → Ω → α}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    [PseudoMetricSpace Θ] {K : Set Θ} (hK : IsCompact K)
    {F : Θ → α → ℝ}
    (hF_cont : ∀ x, ContinuousOn (fun θ ↦ F θ x) K)
    (hF_meas : ∀ θ ∈ K, Measurable (fun x ↦ F θ x))
    {g : α → ℝ} (hg_int : Integrable (fun ω ↦ g (X 0 ω)) μ)
    (hF_bound : ∀ θ ∈ K, ∀ x, |F θ x| ≤ g x) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn
      (fun (N : ℕ) θ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, F θ (X i ω))
      (fun θ ↦ ∫ x, F θ x ∂(μ.map (X 0))) atTop K := by
  have hv : IsCaratheodoryOn K (fun x θ ↦ F θ x) := isCaratheodoryOn_iff.mpr ⟨hF_meas, hF_cont⟩
  have hΔ : ∃ Δ : α → ℝ, Integrable (fun ω ↦ Δ (X 0 ω)) μ ∧ ∀ x, ∀ θ ∈ K, |F θ x| ≤ Δ x :=
    ⟨g, hg_int, fun x θ hθ ↦ hF_bound θ hθ x⟩
  have hae := uniform_strong_law_ae_compact (fun i ↦ (hX_meas i).aemeasurable)
    hX_indep hX_ident hK hv hΔ
  filter_upwards [hae] with ω hω
  refine hω.congr_right fun θ hθ ↦ ?_
  exact (integral_map (hX_meas 0).aemeasurable (hF_meas θ hθ).aestronglyMeasurable).symm

end RealPushforward

/-! ### 2. Finite-Dimensional Vector-Valued Dominated Carathéodory Uniform SLLN -/

section FiniteDimensionalCaratheodoryUSLLN

/-- **Euclidean Dominated Carathéodory Uniform Strong Law of Large Numbers**:
for pairwise independent identically distributed samples `X : ℕ → Ω → α` under a probability
measure `μ` and a family `F : Θ → α → EuclideanSpace ℝ (Fin d)` continuous on a compact subset `K`
of a pseudometric space `Θ`, measurable in `x` for each `θ ∈ K`, and dominated in norm by `g`
integrable along `X 0`, the vector-valued sample averages converge uniformly on `K` almost surely
to `θ ↦ ∫ ω', F θ (X 0 ω') ∂μ`. -/
theorem ae_tendstoUniformlyOn_sampleAvg_euclidean_of_continuousOn {Ω α Θ : Type*} {d : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace α] {X : ℕ → Ω → α}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    [PseudoMetricSpace Θ] {K : Set Θ} (hK : IsCompact K)
    {F : Θ → α → EuclideanSpace ℝ (Fin d)}
    (hF_cont : ∀ x, ContinuousOn (fun θ ↦ F θ x) K)
    (hF_meas : ∀ θ ∈ K, Measurable (fun x ↦ F θ x))
    {g : α → ℝ} (hg_int : Integrable (fun ω ↦ g (X 0 ω)) μ)
    (hF_bound : ∀ θ ∈ K, ∀ x, ‖F θ x‖ ≤ g x) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn
      (fun (N : ℕ) θ ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, F θ (X i ω))
      (fun θ ↦ ∫ ω', F θ (X 0 ω') ∂μ) atTop K := by
  let proj : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun j ↦ PiLp.proj 2 (fun _ : Fin d ↦ ℝ) j
  -- Step 1: Verify Bochner integrability of `ω' ↦ F θ (X 0 ω')` and coordinatewise U-SLLN.
  have hF_int : ∀ θ ∈ K, Integrable (fun ω' ↦ F θ (X 0 ω')) μ := fun θ hθ ↦
    hg_int.mono' ((hF_meas θ hθ).comp (hX_meas 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω' ↦ hF_bound θ hθ (X 0 ω'))
  have hcoord : ∀ᵐ ω ∂μ, ∀ j : Fin d, TendstoUniformlyOn
      (fun (N : ℕ) θ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (F θ (X i ω)).ofLp j)
      (fun θ ↦ ∫ ω', (F θ (X 0 ω')).ofLp j ∂μ) atTop K := by
    rw [ae_all_iff]
    intro j
    have hv_j : IsCaratheodoryOn K (fun x θ ↦ (F θ x).ofLp j) :=
      isCaratheodoryOn_iff.mpr
        ⟨fun θ hθ ↦ (proj j).continuous.measurable.comp (hF_meas θ hθ),
         fun x ↦ (proj j).continuous.comp_continuousOn (hF_cont x)⟩
    have hΔ_j : ∃ Δ : α → ℝ, Integrable (fun ω ↦ Δ (X 0 ω)) μ ∧
        ∀ x, ∀ θ ∈ K, |(F θ x).ofLp j| ≤ Δ x :=
      ⟨g, hg_int, fun x θ hθ ↦ by
        have hcoord_le : ‖(F θ x).ofLp j‖ ≤ ‖F θ x‖ := PiLp.norm_apply_le (F θ x) j
        rw [Real.norm_eq_abs] at hcoord_le
        exact hcoord_le.trans (hF_bound θ hθ x)⟩
    exact uniform_strong_law_ae_compact (fun i ↦ (hX_meas i).aemeasurable)
      hX_indep hX_ident hK hv_j hΔ_j
  -- Step 2: Upgrade coordinatewise uniform convergence to Euclidean norm convergence on `K`.
  filter_upwards [hcoord] with ω hω
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · refine Filter.Eventually.of_forall fun N θ _ ↦ ?_
    have hzero : ∫ ω', F θ (X 0 ω') ∂μ = (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, F θ (X i ω) :=
      Subsingleton.elim _ _
    rw [hzero, dist_self]
    exact hε
  have hδ_pos : 0 < ε / Real.sqrt (d : ℝ) :=
    div_pos hε (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos))
  have hfin : ∀ᶠ N : ℕ in atTop, ∀ j : Fin d, ∀ θ ∈ K,
      dist (∫ ω', (F θ (X 0 ω')).ofLp j ∂μ)
        ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (F θ (X i ω)).ofLp j) < ε / Real.sqrt (d : ℝ) := by
    rw [Filter.eventually_all]
    intro j
    exact (Metric.tendstoUniformlyOn_iff.mp (hω j)) (ε / Real.sqrt (d : ℝ)) hδ_pos
  filter_upwards [hfin] with N hN θ hθK
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hterm : ∀ j : Fin d,
      ‖((∫ ω', F θ (X 0 ω') ∂μ) - (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, F θ (X i ω)).ofLp j‖ ^ 2 <
      (ε / Real.sqrt (d : ℝ)) ^ 2 := fun j ↦ by
    have hint_j : proj j (∫ ω', F θ (X 0 ω') ∂μ) = ∫ ω', (F θ (X 0 ω')).ofLp j ∂μ :=
      ((proj j).integral_comp_comm (hF_int θ hθK)).symm
    have hcoord_eq :
        ((∫ ω', F θ (X 0 ω') ∂μ) - (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, F θ (X i ω)).ofLp j =
        (∫ ω', (F θ (X 0 ω')).ofLp j ∂μ) -
          (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (F θ (X i ω)).ofLp j := by
      change proj j ((∫ ω', F θ (X 0 ω') ∂μ) - (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, F θ (X i ω)) = _
      rw [map_sub, hint_j, map_smul, map_sum, smul_eq_mul]
      rfl
    rw [hcoord_eq, Real.norm_eq_abs]
    have hlt := hN j θ hθK
    rw [Real.dist_eq] at hlt
    exact sq_lt_sq' (by linarith [abs_nonneg ((∫ ω', (F θ (X 0 ω')).ofLp j ∂μ) -
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (F θ (X i ω)).ofLp j)]) hlt
  have hsum_lt : ∑ j : Fin d,
      ‖((∫ ω', F θ (X 0 ω') ∂μ) - (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, F θ (X i ω)).ofLp j‖ ^ 2 <
      ∑ _j : Fin d, (ε / Real.sqrt (d : ℝ)) ^ 2 :=
    Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd_pos))
      (fun j _ ↦ hterm j)
  have hrhs : ∑ _j : Fin d, (ε / Real.sqrt (d : ℝ)) ^ 2 = ε ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
      Real.sq_sqrt (Nat.cast_nonneg d)]
    field_simp [(Nat.cast_pos.mpr hd_pos).ne']
  exact (Real.sqrt_lt' hε).mpr (hrhs ▸ hsum_lt)

/-- **Finite-Dimensional Vector-Valued Dominated Carathéodory Uniform SLLN**:
for any finite-dimensional real normed vector space `E`, pairwise independent identically
distributed samples `X : ℕ → Ω → α` under a probability measure `μ`, and a family `F : Θ → α → E`
continuous on a compact subset `K` of a pseudometric space `Θ`, measurable in `x` for each `θ ∈ K`,
and dominated in norm by `g` integrable along `X 0`, the sample averages converge uniformly on `K`
almost surely to `θ ↦ ∫ ω', F θ (X 0 ω') ∂μ`. -/
theorem ae_tendstoUniformlyOn_sampleAvg_of_continuousOn_finiteDimensional {Ω α Θ E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace α] {X : ℕ → Ω → α}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    [PseudoMetricSpace Θ] {K : Set Θ} (hK : IsCompact K)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : Θ → α → E}
    (hF_cont : ∀ x, ContinuousOn (fun θ ↦ F θ x) K)
    (hF_meas : ∀ θ ∈ K, Measurable (fun x ↦ F θ x))
    {g : α → ℝ} (hg_int : Integrable (fun ω ↦ g (X 0 ω)) μ)
    (hF_bound : ∀ θ ∈ K, ∀ x, ‖F θ x‖ ≤ g x) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn
      (fun (N : ℕ) θ ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, F θ (X i ω))
      (fun θ ↦ ∫ ω', F θ (X 0 ω') ∂μ) atTop K := by
  -- Step 1: Transport `F` along a continuous linear equivalence `e : E ≃L[ℝ] ℝ^d`.
  let b := Module.finBasis ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    b.equivFunL.trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) ↦ ℝ)).symm
  let C : ℝ := ‖(e : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖
  have hF_e_cont : ∀ x, ContinuousOn (fun θ ↦ e (F θ x)) K := fun x ↦
    e.continuous.comp_continuousOn (hF_cont x)
  have hF_e_meas : ∀ θ ∈ K, Measurable (fun x ↦ e (F θ x)) := fun θ hθ ↦
    e.continuous.measurable.comp (hF_meas θ hθ)
  have hg_e_int : Integrable (fun ω ↦ C * g (X 0 ω)) μ := hg_int.const_mul C
  have hF_e_bound : ∀ θ ∈ K, ∀ x, ‖e (F θ x)‖ ≤ C * g x := fun θ hθ x ↦
    ((e : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))).le_opNorm (F θ x)).trans
      (mul_le_mul_of_nonneg_left (hF_bound θ hθ x) (norm_nonneg _))
  -- Step 2: Apply the Euclidean U-SLLN and transfer back via uniform continuity of `e.symm`.
  have hae_e := ae_tendstoUniformlyOn_sampleAvg_euclidean_of_continuousOn
    hX_meas hX_indep hX_ident hK hF_e_cont hF_e_meas hg_e_int hF_e_bound
  filter_upwards [hae_e] with ω hω
  refine ((e.symm.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn hω).congr
    (Filter.Eventually.of_forall fun N θ _ ↦ ?_)).congr_right fun θ _ ↦ ?_
  · change e.symm ((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, e (F θ (X i ω))) = _
    rw [← map_sum, ← map_smul, e.symm_apply_apply]
  · change e.symm (∫ ω', e (F θ (X 0 ω')) ∂μ) = _
    rw [e.integral_comp_comm, e.symm_apply_apply]

/-- **Finite-Dimensional Vector-Valued Dominated Carathéodory Uniform SLLN (pushforward-law form)**:
same as `ae_tendstoUniformlyOn_sampleAvg_of_continuousOn_finiteDimensional`, with the uniform limit
expressed as `θ ↦ ∫ x, F θ x ∂(μ.map (X 0))`. -/
theorem ae_tendstoUniformlyOn_sampleAvg_map_of_continuousOn_finiteDimensional {Ω α Θ E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace α] {X : ℕ → Ω → α}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    [PseudoMetricSpace Θ] {K : Set Θ} (hK : IsCompact K)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : Θ → α → E}
    (hF_cont : ∀ x, ContinuousOn (fun θ ↦ F θ x) K)
    (hF_meas : ∀ θ ∈ K, Measurable (fun x ↦ F θ x))
    {g : α → ℝ} (hg_int : Integrable (fun ω ↦ g (X 0 ω)) μ)
    (hF_bound : ∀ θ ∈ K, ∀ x, ‖F θ x‖ ≤ g x) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn
      (fun (N : ℕ) θ ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, F θ (X i ω))
      (fun θ ↦ ∫ x, F θ x ∂(μ.map (X 0))) atTop K := by
  have hae := ae_tendstoUniformlyOn_sampleAvg_of_continuousOn_finiteDimensional
    hX_meas hX_indep hX_ident hK hF_cont hF_meas hg_int hF_bound
  filter_upwards [hae] with ω hω
  refine hω.congr_right fun θ hθ ↦ ?_
  exact (integral_map (hX_meas 0).aemeasurable (hF_meas θ hθ).aestronglyMeasurable).symm

end FiniteDimensionalCaratheodoryUSLLN

end PaperLib.ProbabilityTheory
