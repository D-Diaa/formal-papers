module

public import PaperLib.Dynamics.Semigroup.SqueezingDimension
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Analysis.PrimitiveEquations.IntegralGronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hausdorff Dimension Bounds, Hilbert-Space Orthogonal Squeezing, and Uniform Grönwall

This module extends `PaperLib.Dynamics.Semigroup.SqueezingDimension` with three classical
ingredients for infinite-dimensional dissipative dynamical systems on Hilbert spaces:
1. Comparison between Hausdorff dimension (`Metric.dimH`) and extended upper box-counting
   dimension (`Metric.eUpperBoxDim`) on totally bounded subsets of metric spaces
   (`Metric.dimH_le_eUpperBoxDim_of_totallyBounded`, `Metric.HasFiniteUpperBoxDim.dimH_lt_top`).
2. Ladyzhenskaya's finite-dimensional orthogonal-projection squeezing theorem on real inner
   product spaces (`Dynamics.Semigroup.hasFiniteUpperBoxDim_of_orthogonalProjection_squeezing`,
   `Dynamics.Semigroup.dimH_lt_top_of_orthogonalProjection_squeezing`,
   `Dynamics.Semigroup.upperBoxDim_le_of_orthogonalProjection_squeezing`).
3. The Foias–Prodi–Temam uniform Grönwall inequality for differential inequalities
   $y'(s) \le g(s) y(s) + h(s)$ on $[t_0, \infty)$ with uniform sliding-window integral bounds
   (`Dynamics.Semigroup.uniform_gronwall`).

## Main declarations

* `Metric.dimH_le_eUpperBoxDim_of_totallyBounded`, `Metric.HasFiniteUpperBoxDim.dimH_lt_top`:
  Hausdorff dimension bounded above by extended upper box-counting dimension on totally bounded
  sets and finiteness under `Metric.HasFiniteUpperBoxDim`.
* `Dynamics.Semigroup.hasFiniteUpperBoxDim_of_orthogonalProjection_squeezing`,
  `Dynamics.Semigroup.dimH_lt_top_of_orthogonalProjection_squeezing`,
  `Dynamics.Semigroup.upperBoxDim_le_of_orthogonalProjection_squeezing`: finite upper
  box-counting and Hausdorff dimensions under orthogonal complement contraction
  $\|Q_N(S a_1 - S a_2)\| \le \delta \|a_1 - a_2\|$ on a compact invariant subset.
* `Dynamics.Semigroup.uniform_gronwall`: Foias–Prodi–Temam uniform Grönwall inequality.
* `Dynamics.Semigroup.dimH_Icc_zero_one_lt_top_of_orthogonalProjection`,
  `Dynamics.Semigroup.uniform_gronwall_const_witness`: concrete positive-dimensional and
  non-tautology witnesses.
-/

@[expose] public section

/-! ### Hausdorff dimension versus upper box-counting dimension -/

namespace Metric

open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

section DimHBoxDim

private lemma hausdorffMeasure_eq_zero_of_eUpperBoxDim_lt
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : TotallyBounded K) {d : ℝ≥0} (hd : eUpperBoxDim K < (d : EReal)) :
    hausdorffMeasure (d : ℝ) K = 0 := by
  obtain ⟨s_er, hs_gt, hs_lt⟩ := exists_between hd
  lift s_er to ℝ using ⟨ne_top_of_lt hs_lt, ne_bot_of_le_ne_bot EReal.zero_ne_bot
    ((eUpperBoxDim_nonneg K).trans_lt hs_gt).le⟩
  have hsd : s_er < (d : ℝ) := EReal.coe_lt_coe_iff.mp hs_lt
  have h_ev_lt : ∀ᶠ r in 𝓝[>] (0 : ℝ), boxDimScaleRatio (diamCoveringNumber · K) r < s_er :=
    eventually_lt_of_limsup_lt hs_gt
  have h_cov_rpow : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (diamCoveringNumber r K : ℝ) ≤ r ^ (-s_er) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, h_ev_lt] with r hr h_ratio
    have hnlog_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr.1 hr.2)
    rw [boxDimScaleRatio_apply, EReal.coe_lt_coe_iff, div_lt_iff₀ hnlog_pos] at h_ratio
    rcases (diamCoveringNumber r K).eq_zero_or_pos with h0 | hpos
    · rw [h0, Nat.cast_zero]
      exact Real.rpow_nonneg hr.1.le _
    · have hlog_le : Real.log (diamCoveringNumber r K) ≤ Real.log (r ^ (-s_er)) := by
        rw [Real.log_rpow hr.1]
        linarith
      exact (Real.log_le_log_iff (Nat.cast_pos.mpr hpos) (Real.rpow_pos_of_pos hr.1 _)).mp hlog_le
  let seq : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun _ ↦ by positivity
  have hseq_tendsto : Tendsto seq atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hseq_nhdsGT : Tendsto seq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hseq_tendsto, Eventually.of_forall hseq_pos⟩
  let cover : ∀ n : ℕ, Fin (diamCoveringNumber (seq n) K) → Set E := fun n ↦
    (hasDiamCover_diamCoveringNumber_of_totallyBounded hK (hseq_pos n)).choose
  have hcover_spec : ∀ n : ℕ,
      (K ⊆ ⋃ i, cover n i) ∧ ∀ i, ediam (cover n i) ≤ ENNReal.ofReal (seq n) := by
    intro n
    obtain ⟨hsub, hdiam⟩ :=
      (hasDiamCover_diamCoveringNumber_of_totallyBounded hK (hseq_pos n)).choose_spec
    refine ⟨hsub, fun i ↦ ?_⟩
    refine Metric.ediam_le_iff.mpr fun x hx y hy ↦ ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal ((dist_le_diam_of_mem (hdiam i).1 hx hy).trans (hdiam i).2)
  have h_sum_tendsto :
      Tendsto (fun n : ℕ ↦ ∑ i : Fin (diamCoveringNumber (seq n) K), ediam (cover n i) ^ (d : ℝ))
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ ↦ (0 : ℝ≥0∞))
      (h := fun n : ℕ ↦ ENNReal.ofReal (seq n ^ ((d : ℝ) - s_er)))
      tendsto_const_nhds ?_ ?_ ?_
    · have h_rpow : Tendsto (fun n : ℕ ↦ seq n ^ ((d : ℝ) - s_er)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun x : ℝ ↦ x ^ ((d : ℝ) - s_er)) (𝓝 0) (𝓝 0) := by
          simpa [Real.zero_rpow (sub_ne_zero.mpr hsd.ne')] using
            (continuous_id.rpow_const (fun _ ↦ Or.inr (sub_pos.mpr hsd).le)).tendsto 0
        exact h0.comp hseq_tendsto
      simpa using ENNReal.tendsto_ofReal h_rpow
    · exact Eventually.of_forall fun _ ↦ bot_le
    · filter_upwards [hseq_nhdsGT.eventually h_cov_rpow] with n hN
      have h1 : (∑ i : Fin (diamCoveringNumber (seq n) K), ediam (cover n i) ^ (d : ℝ)) ≤
          (diamCoveringNumber (seq n) K : ℝ≥0∞) * ENNReal.ofReal (seq n) ^ (d : ℝ) := by
        calc (∑ i : Fin (diamCoveringNumber (seq n) K), ediam (cover n i) ^ (d : ℝ))
          _ ≤ ∑ _i : Fin (diamCoveringNumber (seq n) K), ENNReal.ofReal (seq n) ^ (d : ℝ) :=
              Finset.sum_le_sum fun i _ ↦
                ENNReal.rpow_le_rpow ((hcover_spec n).2 i) (NNReal.coe_nonneg d)
          _ = (diamCoveringNumber (seq n) K : ℝ≥0∞) * ENNReal.ofReal (seq n) ^ (d : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      refine h1.trans ?_
      have hrpow : ENNReal.ofReal (seq n ^ (d : ℝ)) = ENNReal.ofReal (seq n) ^ (d : ℝ) :=
        (ENNReal.ofReal_rpow_of_pos (hseq_pos n)).symm
      rw [← ENNReal.ofReal_natCast, ← hrpow, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (diamCoveringNumber (seq n) K : ℝ) * seq n ^ (d : ℝ)
        _ ≤ seq n ^ (-s_er) * seq n ^ (d : ℝ) :=
            mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg (hseq_pos n).le _)
        _ = seq n ^ ((d : ℝ) - s_er) := by
            rw [← Real.rpow_add (hseq_pos n), neg_add_eq_sub]
  have h_le_liminf := hausdorffMeasure_le_liminf_sum (d : ℝ) K
    (fun n : ℕ ↦ ENNReal.ofReal (seq n))
    (by simpa using ENNReal.tendsto_ofReal hseq_tendsto)
    cover
    (Eventually.of_forall fun n ↦ (hcover_spec n).2)
    (Eventually.of_forall fun n ↦ (hcover_spec n).1)
  rw [h_sum_tendsto.liminf_eq] at h_le_liminf
  exact le_antisymm h_le_liminf bot_le

/-- On any totally bounded subset `K` of a metric space, the Hausdorff dimension `Metric.dimH K`
is bounded above by the extended upper box-counting dimension `Metric.eUpperBoxDim K`. -/
theorem dimH_le_eUpperBoxDim_of_totallyBounded {E : Type*} [MetricSpace E]
    {K : Set E} (hK : TotallyBounded K) :
    (dimH K : EReal) ≤ eUpperBoxDim K := by
  borelize E
  by_contra! h_lt
  rcases exists_between h_lt with ⟨x, hx_gt, hx_lt⟩
  lift x to ℝ using ⟨ne_top_of_lt hx_lt, ne_bot_of_le_ne_bot EReal.zero_ne_bot
    ((eUpperBoxDim_nonneg K).trans_lt hx_gt).le⟩
  have hx0 : 0 ≤ x := EReal.coe_nonneg.mp ((eUpperBoxDim_nonneg K).trans_lt hx_gt).le
  let d : ℝ≥0 := ⟨x, hx0⟩
  have h0 : hausdorffMeasure (d : ℝ) K = 0 :=
    hausdorffMeasure_eq_zero_of_eUpperBoxDim_lt hK hx_gt
  have hle : dimH K ≤ d := dimH_le_of_hausdorffMeasure_ne_top (by simp [h0])
  exact not_lt_of_ge (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle) hx_lt

/-- Any subset `K` of a metric space with finite upper box-counting dimension
(`Metric.HasFiniteUpperBoxDim K`) has finite Hausdorff dimension (`Metric.dimH K < ⊤`). -/
theorem HasFiniteUpperBoxDim.dimH_lt_top {E : Type*} [MetricSpace E]
    {K : Set E} (hK : HasFiniteUpperBoxDim K) :
    dimH K < ⊤ := by
  have h1 : (dimH K : EReal) ≤ eUpperBoxDim K :=
    dimH_le_eUpperBoxDim_of_totallyBounded hK.totallyBounded
  have h2 : (dimH K : EReal) < ⊤ := h1.trans_lt hK.eUpperBoxDim_lt_top
  rw [← EReal.coe_ennreal_top, EReal.coe_ennreal_lt_coe_ennreal_iff] at h2
  exact h2

end DimHBoxDim

end Metric

/-! ### Ladyzhenskaya orthogonal-projection squeezing and uniform Grönwall -/

namespace Dynamics.Semigroup

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal

section HilbertOrthogonalSqueezing

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Ladyzhenskaya's orthogonal-projection squeezing theorem for finite upper box-counting dimension:
if `K ⊆ S '' K` is compact in a real inner product space `X`, `S` is `c`-Lipschitz on `K` (`c ≥ 0`),
and the orthogonal complement projection `Q_N = Uᗮ.starProjection` of a finite-dimensional
orthocomplemented subspace `U ≤ X` satisfies `‖Q_N (S a₁ - S a₂)‖ ≤ δ * ‖a₁ - a₂‖` on `K` with
`δ ∈ [0, 1)`, then `K` has finite upper box-counting dimension (`Metric.HasFiniteUpperBoxDim K`). -/
theorem hasFiniteUpperBoxDim_of_orthogonalProjection_squeezing
    {K : Set X} (hK : IsCompact K) {S : X → X} (hK_sub : K ⊆ S '' K)
    {U : Submodule ℝ X} [U.HasOrthogonalProjection] [FiniteDimensional ℝ U]
    {c δ : ℝ} (hc : 0 ≤ c) (hδ : δ ∈ Ico (0 : ℝ) 1)
    (h_lip : ∀ a₁ ∈ K, ∀ a₂ ∈ K, ‖S a₁ - S a₂‖ ≤ c * ‖a₁ - a₂‖)
    (h_sqz : ∀ a₁ ∈ K, ∀ a₂ ∈ K, ‖Uᗮ.starProjection (S a₁ - S a₂)‖ ≤ δ * ‖a₁ - a₂‖) :
    HasFiniteUpperBoxDim K := by
  let Ψ : X → U := fun a ↦ U.orthogonalProjectionOnto (S a)
  refine hasFiniteUpperBoxDim_of_squeezing (F := U) (Ψ := Ψ) hK hK_sub hc hδ ?_ ?_
  · intro a₁ ha₁ a₂ ha₂
    change ‖((Ψ a₁ - Ψ a₂ : U) : X)‖ ≤ c * dist a₁ a₂
    dsimp [Ψ]
    rw [← map_sub U.starProjection, dist_eq_norm]
    calc ‖U.starProjection (S a₁ - S a₂)‖
      _ ≤ ‖S a₁ - S a₂‖ := U.norm_starProjection_apply_le _
      _ ≤ c * ‖a₁ - a₂‖ := h_lip a₁ ha₁ a₂ ha₂
  · intro a₁ ha₁ a₂ ha₂
    change dist (S a₁) (S a₂) ≤ δ * dist a₁ a₂ + ‖((Ψ a₁ - Ψ a₂ : U) : X)‖
    dsimp [Ψ]
    rw [dist_eq_norm, dist_eq_norm, ← map_sub U.starProjection]
    have hsplit : S a₁ - S a₂ =
        Uᗮ.starProjection (S a₁ - S a₂) + U.starProjection (S a₁ - S a₂) := by
      rw [Submodule.starProjection_orthogonal_val, sub_add_cancel]
    calc ‖S a₁ - S a₂‖
      _ ≤ ‖Uᗮ.starProjection (S a₁ - S a₂)‖ + ‖U.starProjection (S a₁ - S a₂)‖ := by
          conv_lhs => rw [hsplit]
          exact norm_add_le _ _
      _ ≤ δ * ‖a₁ - a₂‖ + ‖U.starProjection (S a₁ - S a₂)‖ := by
          gcongr
          exact h_sqz a₁ ha₁ a₂ ha₂

/-- Under Ladyzhenskaya's orthogonal-projection squeezing hypotheses on a compact set
`K ⊆ S '' K`, the Hausdorff dimension `Metric.dimH K` is finite (`Metric.dimH K < ⊤`). -/
theorem dimH_lt_top_of_orthogonalProjection_squeezing
    {K : Set X} (hK : IsCompact K) {S : X → X} (hK_sub : K ⊆ S '' K)
    {U : Submodule ℝ X} [U.HasOrthogonalProjection] [FiniteDimensional ℝ U]
    {c δ : ℝ} (hc : 0 ≤ c) (hδ : δ ∈ Ico (0 : ℝ) 1)
    (h_lip : ∀ a₁ ∈ K, ∀ a₂ ∈ K, ‖S a₁ - S a₂‖ ≤ c * ‖a₁ - a₂‖)
    (h_sqz : ∀ a₁ ∈ K, ∀ a₂ ∈ K, ‖Uᗮ.starProjection (S a₁ - S a₂)‖ ≤ δ * ‖a₁ - a₂‖) :
    dimH K < ⊤ :=
  Metric.HasFiniteUpperBoxDim.dimH_lt_top
    (hasFiniteUpperBoxDim_of_orthogonalProjection_squeezing hK hK_sub hc hδ h_lip h_sqz)

/-- Explicit upper bound `Dynamics.Semigroup.squeezingDimBound (Module.finrank ℝ U) δ c` on the real
upper box-counting dimension `Metric.realUpperBoxDim K` under orthogonal-projection squeezing. -/
theorem upperBoxDim_le_of_orthogonalProjection_squeezing
    {K : Set X} (hK : IsCompact K) {S : X → X} (hK_sub : K ⊆ S '' K)
    {U : Submodule ℝ X} [U.HasOrthogonalProjection] [FiniteDimensional ℝ U]
    {c δ : ℝ} (hc : 0 ≤ c) (hδ : δ ∈ Ico (0 : ℝ) 1)
    (h_lip : ∀ a₁ ∈ K, ∀ a₂ ∈ K, ‖S a₁ - S a₂‖ ≤ c * ‖a₁ - a₂‖)
    (h_sqz : ∀ a₁ ∈ K, ∀ a₂ ∈ K, ‖Uᗮ.starProjection (S a₁ - S a₂)‖ ≤ δ * ‖a₁ - a₂‖) :
    realUpperBoxDim K ≤ squeezingDimBound (Module.finrank ℝ U) δ c := by
  let Ψ : X → U := fun a ↦ U.orthogonalProjectionOnto (S a)
  refine upperBoxDim_le_squeezingDimBound (F := U) (Ψ := Ψ) hK hK_sub hc hδ ?_ ?_
  · intro a₁ ha₁ a₂ ha₂
    change ‖((Ψ a₁ - Ψ a₂ : U) : X)‖ ≤ c * dist a₁ a₂
    dsimp [Ψ]
    rw [← map_sub U.starProjection, dist_eq_norm]
    calc ‖U.starProjection (S a₁ - S a₂)‖
      _ ≤ ‖S a₁ - S a₂‖ := U.norm_starProjection_apply_le _
      _ ≤ c * ‖a₁ - a₂‖ := h_lip a₁ ha₁ a₂ ha₂
  · intro a₁ ha₁ a₂ ha₂
    change dist (S a₁) (S a₂) ≤ δ * dist a₁ a₂ + ‖((Ψ a₁ - Ψ a₂ : U) : X)‖
    dsimp [Ψ]
    rw [dist_eq_norm, dist_eq_norm, ← map_sub U.starProjection]
    have hsplit : S a₁ - S a₂ =
        Uᗮ.starProjection (S a₁ - S a₂) + U.starProjection (S a₁ - S a₂) := by
      rw [Submodule.starProjection_orthogonal_val, sub_add_cancel]
    calc ‖S a₁ - S a₂‖
      _ ≤ ‖Uᗮ.starProjection (S a₁ - S a₂)‖ + ‖U.starProjection (S a₁ - S a₂)‖ := by
          conv_lhs => rw [hsplit]
          exact norm_add_le _ _
      _ ≤ δ * ‖a₁ - a₂‖ + ‖U.starProjection (S a₁ - S a₂)‖ := by
          gcongr
          exact h_sqz a₁ ha₁ a₂ ha₂

end HilbertOrthogonalSqueezing

/-! ### Foias–Prodi–Temam uniform Grönwall inequality -/

section UniformGronwall

open intervalIntegral

private lemma integrableOn_shift_Icc {φ : ℝ → ℝ} {τ T : ℝ}
    (hφ : IntegrableOn φ (Icc τ (τ + T)) volume) :
    IntegrableOn (fun s ↦ φ (τ + s)) (Icc 0 T) volume := by
  have hmp := measurePreserving_add_left volume τ
  have hemb := measurableEmbedding_addLeft τ
  have hcomp : IntegrableOn (fun s ↦ φ (τ + s)) ((fun s ↦ τ + s) ⁻¹' Icc τ (τ + T)) volume :=
    (hmp.integrableOn_comp_preimage hemb).mpr hφ
  have hpre : (fun s : ℝ ↦ τ + s) ⁻¹' Icc τ (τ + T) = Icc 0 T := by
    ext s
    simp [mem_Icc]
  rwa [hpre] at hcomp

private lemma setIntegral_Ioo_shift_eq_interval {φ : ℝ → ℝ} {τ T : ℝ} (hT : 0 ≤ T) :
    (∫ s in Ioo 0 T, φ (τ + s)) = ∫ u in τ..(τ + T), φ u := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_add_left]
  simp

/-- Foias–Prodi–Temam uniform Grönwall inequality: if `f, g, h : ℝ → ℝ` are nonnegative on
`[t₀, ∞)`, `f` is continuous on `[t₀, ∞)` and satisfies the integral differential inequality
`f t₂ - f t₁ ≤ ∫ s in t₁..t₂, (g s * f s + h s)` for all `t₀ ≤ t₁ ≤ t₂`, and
`∫ s in t..(t + r), f s ≤ a₁`, `∫ s in t..(t + r), g s ≤ a₂`, `∫ s in t..(t + r), h s ≤ a₃`
for all `t ≥ t₀` (`r > 0`), then `f (t + r) ≤ (a₁ / r + a₃) * Real.exp a₂` for all `t ≥ t₀`. -/
theorem uniform_gronwall {f g h : ℝ → ℝ} {t₀ r a₁ a₂ a₃ : ℝ}
    (hr : 0 < r)
    (hf_nn : ∀ t ≥ t₀, 0 ≤ f t) (hg_nn : ∀ t ≥ t₀, 0 ≤ g t) (hh_nn : ∀ t ≥ t₀, 0 ≤ h t)
    (hf_cont : ContinuousOn f (Ici t₀))
    (hg_int : ∀ t ≥ t₀, IntegrableOn g (Icc t (t + r)) volume)
    (hh_int : ∀ t ≥ t₀, IntegrableOn h (Icc t (t + r)) volume)
    (h_diff : ∀ t₁ ≥ t₀, ∀ t₂ ≥ t₁, f t₂ - f t₁ ≤ ∫ s in t₁..t₂, (g s * f s + h s))
    (ha₁ : ∀ t ≥ t₀, (∫ s in t..(t + r), f s) ≤ a₁)
    (ha₂ : ∀ t ≥ t₀, (∫ s in t..(t + r), g s) ≤ a₂)
    (ha₃ : ∀ t ≥ t₀, (∫ s in t..(t + r), h s) ≤ a₃) :
    ∀ t ≥ t₀, f (t + r) ≤ (a₁ / r + a₃) * Real.exp a₂ := by
  intro t ht₀
  have hpoint : ∀ τ ∈ Icc t (t + r), f (t + r) ≤ (f τ + a₃) * Real.exp a₂ := by
    intro τ hτ
    let T : ℝ := (t + r) - τ
    have hT0 : 0 ≤ T := sub_nonneg.mpr hτ.2
    have hτ_eq : τ + T = t + r := add_sub_cancel τ (t + r)
    have hτ_ge : t₀ ≤ τ := ht₀.trans hτ.1
    let y : ℝ → ℝ := fun s ↦ f (τ + s)
    let a : ℝ → ℝ := fun s ↦ g (τ + s)
    let b : ℝ → ℝ := fun s ↦ h (τ + s)
    have hy_cont : ContinuousOn y (Icc 0 T) :=
      hf_cont.comp (continuous_const.add continuous_id).continuousOn
        fun s hs ↦ show t₀ ≤ τ + s by linarith [hs.1]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
    have ha_int_T : IntegrableOn a (Icc 0 T) volume :=
      integrableOn_shift_Icc ((hg_int t ht₀).mono_set
        (hτ_eq ▸ Icc_subset_Icc_left hτ.1))
    have hb_int_T : IntegrableOn b (Icc 0 T) volume :=
      integrableOn_shift_Icc ((hh_int t ht₀).mono_set
        (hτ_eq ▸ Icc_subset_Icc_left hτ.1))
    have hay_int_T : IntegrableOn (fun s ↦ a s * y s) (Icc 0 T) volume :=
      ha_int_T.mul_continuousOn hy_cont isCompact_Icc
    have hgron := TauCeti.PDE.gronwall_integral_with_dissipation (y := y) (d := fun _ ↦ 0)
      (a := a) (b := b) (T := T) (M := M)
      (fun s hs ↦ (le_abs_self _).trans (hM s hs))
      (fun _ _ ↦ le_rfl)
      (fun s hs ↦ hg_nn (τ + s) (by linarith [hs.1]))
      (fun s hs ↦ hh_nn (τ + s) (by linarith [hs.1]))
      ha_int_T hb_int_T hay_int_T
      (fun s hs ↦ by
        simp only [MeasureTheory.integral_zero, add_zero]
        have hs0 : 0 ≤ s := hs.1
        have hτs : τ ≤ τ + s := le_add_of_nonneg_right hs0
        have hd_s := h_diff τ hτ_ge (τ + s) hτs
        have ha_s : IntegrableOn g (Icc τ (τ + s)) volume :=
          (hg_int t ht₀).mono_set (Icc_subset_Icc hτ.1 (by linarith [hs.2, hτ_eq]))
        have hb_s : IntegrableOn h (Icc τ (τ + s)) volume :=
          (hh_int t ht₀).mono_set (Icc_subset_Icc hτ.1 (by linarith [hs.2, hτ_eq]))
        have hy_s : ContinuousOn f (Icc τ (τ + s)) :=
          hf_cont.mono fun u (hu : u ∈ Icc τ (τ + s)) ↦ hτ_ge.trans hu.1
        have hgy_s : IntegrableOn (fun u ↦ g u * f u) (Icc τ (τ + s)) volume :=
          ha_s.mul_continuousOn hy_s isCompact_Icc
        have hgy_ii : IntervalIntegrable (fun u ↦ g u * f u) volume τ (τ + s) :=
          IntegrableOn.intervalIntegrable (by rwa [uIcc_of_le hτs])
        have hb_ii : IntervalIntegrable h volume τ (τ + s) :=
          IntegrableOn.intervalIntegrable (by rwa [uIcc_of_le hτs])
        rw [intervalIntegral.integral_add hgy_ii hb_ii,
          intervalIntegral.integral_of_le hτs, intervalIntegral.integral_of_le hτs,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hd_s
        have hshift_gy : (∫ u in Ioo τ (τ + s), g u * f u) = ∫ u in Ioo 0 s, a u * y u := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτs,
            ← setIntegral_Ioo_shift_eq_interval hs0]
        have hshift_h : (∫ u in Ioo τ (τ + s), h u) = ∫ u in Ioo 0 s, b u := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτs,
            ← setIntegral_Ioo_shift_eq_interval hs0]
        dsimp [y]
        rw [add_zero]
        linarith)
      T ⟨hT0, le_rfl⟩
    simp only [MeasureTheory.integral_zero, add_zero] at hgron
    have hb_le : (∫ s in Ioo 0 T, b s) ≤ a₃ := by
      rw [setIntegral_Ioo_shift_eq_interval hT0, hτ_eq]
      have h_nonneg_h : 0 ≤ᵐ[volume.restrict (Ioc t (t + r))] h := by
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        refine Filter.Eventually.of_forall fun u hu ↦ hh_nn u (ht₀.trans hu.1.le)
      have hh_ui : IntervalIntegrable h volume t (t + r) :=
        IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by linarith)]; exact hh_int t ht₀)
      exact (intervalIntegral.integral_mono_interval hτ.1 hτ.2 le_rfl h_nonneg_h hh_ui).trans
        (ha₃ t ht₀)
    have ha_le : (∫ s in Ioo 0 T, a s) ≤ a₂ := by
      rw [setIntegral_Ioo_shift_eq_interval hT0, hτ_eq]
      have h_nonneg_g : 0 ≤ᵐ[volume.restrict (Ioc t (t + r))] g := by
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        refine Filter.Eventually.of_forall fun u hu ↦ hg_nn u (ht₀.trans hu.1.le)
      have hg_ui : IntervalIntegrable g volume t (t + r) :=
        IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by linarith)]; exact hg_int t ht₀)
      exact (intervalIntegral.integral_mono_interval hτ.1 hτ.2 le_rfl h_nonneg_g hg_ui).trans
        (ha₂ t ht₀)
    have hyT : y T = f (t + r) := by dsimp [y]; rw [hτ_eq]
    rw [hyT] at hgron
    have hy0 : y 0 = f τ := by dsimp [y]; rw [add_zero]
    rw [hy0] at hgron
    have hexp_nn : 0 ≤ Real.exp (∫ s in Ioo 0 T, a s) := Real.exp_nonneg _
    have h_mul1 : (f τ + ∫ s in Ioo 0 T, b s) * Real.exp (∫ s in Ioo 0 T, a s) ≤
        (f τ + a₃) * Real.exp a₂ :=
      mul_le_mul (add_le_add_right hb_le _) (Real.exp_le_exp.mpr ha_le) hexp_nn
        (add_nonneg (hf_nn τ hτ_ge) (le_trans (setIntegral_nonneg measurableSet_Ioo
          fun s hs ↦ hh_nn (τ + s) (by linarith [hs.1])) hb_le))
    exact hgron.trans h_mul1
  have h_int_avg :
      (∫ _τ in t..(t + r), f (t + r)) ≤ ∫ τ in t..(t + r), (f τ + a₃) * Real.exp a₂ := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ?_ hpoint
    have hf_int_t : IntervalIntegrable f volume t (t + r) :=
      (hf_cont.mono fun u (hu : u ∈ Icc t (t + r)) ↦ ht₀.trans hu.1).intervalIntegrable_of_Icc
        (by linarith)
    exact (hf_int_t.add intervalIntegrable_const).mul_const _
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add
      ((hf_cont.mono fun u (hu : u ∈ Icc t (t + r)) ↦ ht₀.trans hu.1).intervalIntegrable_of_Icc
        (by linarith))
      intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h_int_avg
  have h_rhs_le : ((∫ τ in t..(t + r), f τ) + r * a₃) * Real.exp a₂ ≤
      (a₁ + r * a₃) * Real.exp a₂ :=
    mul_le_mul_of_nonneg_right (add_le_add_left (ha₁ t ht₀) _) (Real.exp_nonneg _)
  have h_le : r * f (t + r) ≤ (a₁ + r * a₃) * Real.exp a₂ := h_int_avg.trans h_rhs_le
  calc f (t + r) = (r * f (t + r)) / r := (mul_div_cancel_left₀ _ hr.ne').symm
    _ ≤ ((a₁ + r * a₃) * Real.exp a₂) / r := div_le_div_of_nonneg_right h_le hr.le
    _ = (a₁ / r + a₃) * Real.exp a₂ := by
        rw [mul_div_right_comm, add_div, mul_div_cancel_left₀ _ hr.ne']

end UniformGronwall

/-! ### Concrete witnesses -/

section Witnesses

/-- Concrete positive-dimensional witness on `X = ℝ` with `U = ⊤`: `dimH (Icc (0 : ℝ) 1) < ⊤`. -/
theorem dimH_Icc_zero_one_lt_top_of_orthogonalProjection :
    dimH (Icc (0 : ℝ) 1) < ⊤ :=
  dimH_lt_top_of_orthogonalProjection_squeezing (X := ℝ) (U := ⊤) (S := id) isCompact_Icc
    (by simp) zero_le_one (mem_Ico.mpr ⟨le_rfl, zero_lt_one⟩)
    (fun a₁ _ a₂ _ ↦ by simp)
    (fun a₁ _ a₂ _ ↦ by simp)

/-- Concrete witness for `Dynamics.Semigroup.uniform_gronwall` with constant `f = 1`, `g = 0`,
`h = 0` on `[0, ∞)` and window `r = 1`. -/
theorem uniform_gronwall_const_witness :
    ∀ t ≥ (0 : ℝ), (1 : ℝ) ≤ (1 / 1 + 0) * Real.exp 0 :=
  uniform_gronwall (f := fun _ ↦ 1) (g := fun _ ↦ 0) (h := fun _ ↦ 0) (t₀ := 0) (r := 1)
    (a₁ := 1) (a₂ := 0) (a₃ := 0) zero_lt_one
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    continuousOn_const
    (fun _ _ ↦ integrableOn_const (by simp))
    (fun _ _ ↦ integrableOn_const (by simp))
    (fun _ _ _ _ ↦ by simp)
    (fun t _ ↦ by simp)
    (fun t _ ↦ by simp)
    (fun t _ ↦ by simp)

end Witnesses

end Dynamics.Semigroup
