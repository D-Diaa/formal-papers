module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Distributions.Stable.Cdf

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Integral.Gamma

/-!
# Stable Block-Frequency Zero-Density and Scale Estimation

This module develops block-frequency zero-density and reciprocal scale estimators for centered
`α`-normalized block sums in the domain of attraction of a symmetric scalar `α`-stable law:

1. **Block-sum, zero-density, and scale estimators**:
   `PaperLib.ProbabilityTheory.stableBlockSum`, `PaperLib.ProbabilityTheory.blockDensityEst`, and
   `PaperLib.ProbabilityTheory.stableScaleEst`, with `_def`, `@[simp, grind =]` `_apply`, and
   `@[fun_prop]` measurability APIs.
2. **Exact origin density of symmetric stable laws**:
   `PaperLib.ProbabilityTheory.stablePDFReal_zero_skew_zero_eq` and
   `PaperLib.ProbabilityTheory.stablePDFReal_zero_skew_zero_pos`, proving
   `stablePDFReal α 0 s 0 0 = Real.Gamma (1 / α) / (Real.pi * α * s)` for `0 < α ≤ 2` and `0 < s`.
3. **Consistency and Pólya bandwidth existence**:
   `PaperLib.ProbabilityTheory.tendsto_prob_blockDensityEst_zero`,
   `PaperLib.ProbabilityTheory.tendstoInMeasure_blockDensityEst_zero`,
   `PaperLib.ProbabilityTheory.tendsto_prob_stableScaleEst`,
   `PaperLib.ProbabilityTheory.tendstoInMeasure_stableScaleEst`, and
   `PaperLib.ProbabilityTheory.exists_eps_tendsto_prob_stableScaleEst`.
4. **Critical bandwidth sharpness**:
   `PaperLib.ProbabilityTheory.exists_nat_two_mul_blockDensityEst_of_inv_blocks` and
   `PaperLib.ProbabilityTheory.not_tendsto_prob_blockDensityEst_of_inv_blocks`, showing that when
   `n m = (m + 1) ^ 2`, `k m = m + 1`, and `ε m = 1 / (m + 1)` (so `(n m / k m) * ε m = 1` stays
   bounded while `n m / k m → ∞` and `ε m → 0`), `blockDensityEst` fails to converge in probability
   even for exact i.i.d. `stableMeasure (3 / 2) 0 1 0` observations.

## Main definitions

* `PaperLib.ProbabilityTheory.stableBlockSum`, `PaperLib.ProbabilityTheory.blockDensityEst`,
  `PaperLib.ProbabilityTheory.stableScaleEst`:
  centered normalized block sums, block-frequency zero-density estimator, and reciprocal stable
  scale estimator.

## Main results

* `PaperLib.ProbabilityTheory.stablePDFReal_zero_skew_zero_eq`,
  `PaperLib.ProbabilityTheory.stablePDFReal_zero_skew_zero_pos`:
  exact positive origin value `Real.Gamma (1 / α) / (Real.pi * α * s)` of `stablePDFReal α 0 s 0 0`.
* `PaperLib.ProbabilityTheory.tendsto_prob_blockDensityEst_zero`,
  `PaperLib.ProbabilityTheory.tendstoInMeasure_blockDensityEst_zero`,
  `PaperLib.ProbabilityTheory.tendsto_prob_stableScaleEst`,
  `PaperLib.ProbabilityTheory.tendstoInMeasure_stableScaleEst`:
  consistency in probability when `((n m / k m) : ℝ) * ε m → ∞` and normalized single-block
  probabilities around `0` match `stablePDFReal α 0 σ 0 0`.
* `PaperLib.ProbabilityTheory.exists_eps_tendsto_prob_stableScaleEst`:
  existence of vanishing positive bandwidths `ε m ↓ 0` along which `stableScaleEst` converges in
  probability to `σ` under distributional convergence of `stableBlockSum` to
  `stableMeasure α 0 σ 0`.
* `PaperLib.ProbabilityTheory.exists_nat_two_mul_blockDensityEst_of_inv_blocks`,
  `PaperLib.ProbabilityTheory.not_tendsto_prob_blockDensityEst_of_inv_blocks`:
  integrality obstruction and sharpness counterexample on `X_j ~ stableMeasure (3 / 2) 0 1 0`.

## References

* B. M. Hill, *A Simple General Approach to Inference About the Tail of a Distribution*,
  Ann. Statist. **3** (1975), 1163--1174, `doi:10.1214/aos/1176343247`.
* D. M. Mason, *Laws of Large Numbers for Sums of Extreme Values*,
  Ann. Probab. **10** (1982), 754--764, `doi:10.1214/aop/1176993783`.
* S. I. Resnick, *Heavy-Tail Phenomena*, Springer, 2007, `doi:10.1007/978-0-387-45024-7`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Block-Frequency Zero-Density and Stable Scale Estimators -/

section StableBlockEstimators

/-- Centered `α`-normalized block sum of length `k` starting at index `j * k`:
`Y_j = (k : ℝ) ^ (-(1 / α)) * ∑ i ∈ Finset.range k, (X (j * k + i) ω - μX)`. -/
noncomputable def stableBlockSum {Ω : Type*} (X : ℕ → Ω → ℝ) (α μX : ℝ) (k j : ℕ) (ω : Ω) : ℝ :=
  (k : ℝ) ^ (-(1 / α)) * ∑ i ∈ Finset.range k, (X (j * k + i) ω - μX)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.stableBlockSum`. -/
theorem stableBlockSum_def {Ω : Type*} (X : ℕ → Ω → ℝ) (α μX : ℝ) (k j : ℕ) :
    stableBlockSum X α μX k j =
      fun ω ↦ (k : ℝ) ^ (-(1 / α)) * ∑ i ∈ Finset.range k, (X (j * k + i) ω - μX) :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.stableBlockSum`. -/
@[simp, grind =]
theorem stableBlockSum_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (α μX : ℝ) (k j : ℕ) (ω : Ω) :
    stableBlockSum X α μX k j ω =
      (k : ℝ) ^ (-(1 / α)) * ∑ i ∈ Finset.range k, (X (j * k + i) ω - μX) :=
  (rfl)

/-- Measurability of `stableBlockSum X α μX k j` when every coordinate `X m` is measurable. -/
@[fun_prop]
theorem measurable_stableBlockSum {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ m, Measurable (X m)) (α μX : ℝ) (k j : ℕ) :
    Measurable (stableBlockSum X α μX k j) :=
  measurable_const.mul
    (Finset.measurable_sum (Finset.range k) fun i _ ↦ (hX (j * k + i)).sub measurable_const)

/-- Block-frequency zero-density estimator over `r = n / k` disjoint blocks of length `k`:
`(2 * ε)⁻¹ * ((n / k : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n / k), if |Y_j| ≤ ε then 1 else 0`, where
`Y_j = (k : ℝ) ^ (-(1 / α)) * ∑ i ∈ Finset.range k, (X (j * k + i) ω - μX)`. -/
noncomputable def blockDensityEst {Ω : Type*} (X : ℕ → Ω → ℝ) (α μX : ℝ) (n k : ℕ) (ε : ℝ)
    (ω : Ω) : ℝ :=
  (2 * ε)⁻¹ * ((n / k : ℕ) : ℝ)⁻¹ *
    ∑ j : Fin (n / k),
      if |(k : ℝ) ^ (-(1 / α)) * ∑ i ∈ Finset.range k, (X ((j : ℕ) * k + i) ω - μX)| ≤ ε then
        1
      else 0

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.blockDensityEst`. -/
theorem blockDensityEst_def {Ω : Type*} (X : ℕ → Ω → ℝ) (α μX : ℝ) (n k : ℕ) (ε : ℝ) :
    blockDensityEst X α μX n k ε = fun ω ↦
      (2 * ε)⁻¹ * ((n / k : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin (n / k),
          if |(k : ℝ) ^ (-(1 / α)) * ∑ i ∈ Finset.range k, (X ((j : ℕ) * k + i) ω - μX)| ≤ ε then
            1
          else 0 :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.blockDensityEst`. -/
@[simp, grind =]
theorem blockDensityEst_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (α μX : ℝ) (n k : ℕ) (ε : ℝ)
    (ω : Ω) :
    blockDensityEst X α μX n k ε ω =
      (2 * ε)⁻¹ * ((n / k : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin (n / k),
          if |(k : ℝ) ^ (-(1 / α)) * ∑ i ∈ Finset.range k, (X ((j : ℕ) * k + i) ω - μX)| ≤ ε then
            1
          else 0 :=
  (rfl)

/-- Rewriting `blockDensityEst` in terms of `stableBlockSum`. -/
theorem blockDensityEst_eq_sum_stableBlockSum {Ω : Type*} (X : ℕ → Ω → ℝ) (α μX : ℝ) (n k : ℕ)
    (ε : ℝ) (ω : Ω) :
    blockDensityEst X α μX n k ε ω =
      (2 * ε)⁻¹ * ((n / k : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin (n / k), if |stableBlockSum X α μX k (j : ℕ) ω| ≤ ε then 1 else 0 :=
  (rfl)

/-- Measurability of `blockDensityEst X α μX n k ε` when every coordinate `X m` is measurable. -/
@[fun_prop]
theorem measurable_blockDensityEst {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ m, Measurable (X m)) (α μX : ℝ) (n k : ℕ) (ε : ℝ) :
    Measurable (blockDensityEst X α μX n k ε) := by
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  exact Measurable.ite
    (measurableSet_le (continuous_abs.measurable.comp (measurable_stableBlockSum hX α μX k j))
      measurable_const)
    measurable_const measurable_const

/-- Block-frequency estimator of the symmetric `α`-stable scale parameter `σ`:
`(Real.Gamma (1 / α) / (Real.pi * α)) * (blockDensityEst X α μX n k ε ω)⁻¹`. -/
noncomputable def stableScaleEst {Ω : Type*} (X : ℕ → Ω → ℝ) (α μX : ℝ) (n k : ℕ) (ε : ℝ)
    (ω : Ω) : ℝ :=
  (Real.Gamma (1 / α) / (Real.pi * α)) * (blockDensityEst X α μX n k ε ω)⁻¹

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.stableScaleEst`. -/
theorem stableScaleEst_def {Ω : Type*} (X : ℕ → Ω → ℝ) (α μX : ℝ) (n k : ℕ) (ε : ℝ) :
    stableScaleEst X α μX n k ε = fun ω ↦
      (Real.Gamma (1 / α) / (Real.pi * α)) * (blockDensityEst X α μX n k ε ω)⁻¹ :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.stableScaleEst`. -/
@[simp, grind =]
theorem stableScaleEst_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (α μX : ℝ) (n k : ℕ) (ε : ℝ)
    (ω : Ω) :
    stableScaleEst X α μX n k ε ω =
      (Real.Gamma (1 / α) / (Real.pi * α)) * (blockDensityEst X α μX n k ε ω)⁻¹ :=
  (rfl)

/-- Measurability of `stableScaleEst X α μX n k ε` when every coordinate `X m` is measurable. -/
@[fun_prop]
theorem measurable_stableScaleEst {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ m, Measurable (X m)) (α μX : ℝ) (n k : ℕ) (ε : ℝ) :
    Measurable (stableScaleEst X α μX n k ε) :=
  measurable_const.mul (measurable_blockDensityEst hX α μX n k ε).inv

end StableBlockEstimators

/-! ### 2. Origin Density of Symmetric Stable Laws and Estimator Consistency -/

section StableDensityAndConsistency

/-- **Exact value of the centered symmetric stable density at the origin**: for `0 < α ≤ 2`
(in particular `1 < α ≤ 2`) and positive scale `0 < s`,
`stablePDFReal α 0 s 0 0 = Real.Gamma (1 / α) / (Real.pi * α * (s : ℝ))`. -/
theorem stablePDFReal_zero_skew_zero_eq {α : ℝ} (hα : α ∈ Set.Ioc 0 2) {s : ℝ≥0} (hs : 0 < s) :
    stablePDFReal α 0 s 0 0 = Real.Gamma (1 / α) / (Real.pi * α * (s : ℝ)) := by
  have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  have hint_cf := integrable_charFun_stableMeasure α 0 hs 0
  rw [stablePDFReal_def, Measure.charFunDensity_def]
  have hint_eq : (∫ t : ℝ, Complex.exp (-(↑t * ↑(0 : ℝ) * Complex.I)) *
      charFun (stableMeasure α 0 s 0) t) = ∫ t : ℝ, charFun (stableMeasure α 0 s 0) t := by
    congr 1; funext t; simp
  rw [hint_eq, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_cf]
  have hre (t : ℝ) : Complex.reCLM (charFun (stableMeasure α 0 s 0) t) =
      Real.exp (-|(s : ℝ) * t| ^ α) :=
    charFun_stableMeasure_zero_skew_zero_location_re hα s t
  simp_rw [hre]
  have hg := TauCeti.integral_abs_rpow_mul_exp_neg_abs_rpow hα.1 (q := 0) (by norm_num)
  simp only [Real.rpow_zero, one_mul, zero_add] at hg
  rw [Measure.integral_comp_mul_left (fun u : ℝ ↦ Real.exp (-|u| ^ α)) (s : ℝ), hg,
    abs_inv, abs_of_pos hs_pos, smul_eq_mul]
  field_simp [Real.pi_pos.ne', hα.1.ne', hs_pos.ne']

/-- Strictly positive origin density of a centered symmetric stable law with `0 < α ≤ 2` and
`0 < s`. -/
theorem stablePDFReal_zero_skew_zero_pos {α : ℝ} (hα : α ∈ Set.Ioc 0 2) {s : ℝ≥0} (hs : 0 < s) :
    0 < stablePDFReal α 0 s 0 0 := by
  rw [stablePDFReal_zero_skew_zero_eq hα hs]
  have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  exact div_pos (Real.Gamma_pos_of_pos (one_div_pos.mpr hα.1))
    (mul_pos (mul_pos Real.pi_pos hα.1) hs_pos)

private lemma indepFun_stableBlockSum_of_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hmeas : ∀ j, Measurable (X j))
    (α μX : ℝ) {k j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    IndepFun (stableBlockSum X α μX k j₁) (stableBlockSum X α μX k j₂) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  by_cases hk0 : k = 0
  · subst hk0
    have hconst (j : ℕ) : stableBlockSum X α μX 0 j = fun _ ↦ 0 := by
      funext ω; simp [stableBlockSum_apply]
    rw [hconst j₁, hconst j₂]
    exact indepFun_const_left (0 : ℝ) (fun _ : Ω ↦ (0 : ℝ))
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    let S₁ : Finset ℕ := (Finset.range k).image (fun i ↦ j₁ * k + i)
    let S₂ : Finset ℕ := (Finset.range k).image (fun i ↦ j₂ * k + i)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro idx h₁ h₂
      obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_image.mp h₂
      rw [Finset.mem_range] at hi₁ hi₂
      have hj_eq : j₁ = j₂ := by
        have hq₁ : (j₁ * k + i₁) / k = j₁ := by
          rw [mul_comm j₁ k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hi₁, add_zero]
        have hq₂ : (j₂ * k + i₂) / k = j₂ := by
          rw [mul_comm j₂ k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hi₂, add_zero]
        rw [← hq₁, ← hq₂, ← heq]
      exact hne hj_eq
    have hind_sets := hindep.indepFun_finset S₁ S₂ hdisj hmeas
    let φ₁ : (S₁ → ℝ) → ℝ := fun u ↦ (k : ℝ) ^ (-(1 / α)) * ∑ x : S₁, (u x - μX)
    let φ₂ : (S₂ → ℝ) → ℝ := fun u ↦ (k : ℝ) ^ (-(1 / α)) * ∑ x : S₂, (u x - μX)
    have hφ₁_m : Measurable φ₁ :=
      measurable_const.mul
        (Finset.measurable_sum Finset.univ fun x _ ↦ (measurable_pi_apply x).sub measurable_const)
    have hφ₂_m : Measurable φ₂ :=
      measurable_const.mul
        (Finset.measurable_sum Finset.univ fun x _ ↦ (measurable_pi_apply x).sub measurable_const)
    have hcomp := hind_sets.comp hφ₁_m hφ₂_m
    have heq₁ : φ₁ ∘ (fun ω (x : S₁) ↦ X (x : ℕ) ω) = stableBlockSum X α μX k j₁ := by
      funext ω
      simp only [Function.comp_apply, φ₁, stableBlockSum_apply]
      congr 1
      rw [Finset.sum_coe_sort S₁ (fun idx ↦ X idx ω - μX),
        Finset.sum_image (fun a _ b _ h ↦ Nat.add_left_cancel h)]
    have heq₂ : φ₂ ∘ (fun ω (x : S₂) ↦ X (x : ℕ) ω) = stableBlockSum X α μX k j₂ := by
      funext ω
      simp only [Function.comp_apply, φ₂, stableBlockSum_apply]
      congr 1
      rw [Finset.sum_coe_sort S₂ (fun idx ↦ X idx ω - μX),
        Finset.sum_image (fun a _ b _ h ↦ Nat.add_left_cancel h)]
    rwa [heq₁, heq₂] at hcomp

private lemma identDistrib_stableBlockSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (α μX : ℝ) (k j : ℕ) :
    IdentDistrib (stableBlockSum X α μX k j) (stableBlockSum X α μX k 0) P P := by
  let tup (b : ℕ) : Ω → (Fin k → ℝ) := fun ω i ↦ X (b * k + (i : ℕ)) ω
  have htup_map (b : ℕ) : P.map (tup b) = Measure.pi (fun _ : Fin k ↦ P.map (X 0)) := by
    have hinj : Function.Injective (fun i : Fin k ↦ b * k + (i : ℕ)) :=
      fun i₁ i₂ h ↦ Fin.ext (Nat.add_left_cancel h)
    have hind_b : iIndepFun (fun i : Fin k ↦ X (b * k + (i : ℕ))) P := hindep.precomp hinj
    rw [hind_b.map_fun_eq_pi_map (fun i ↦ (hmeas _).aemeasurable)]
    congr 1; funext i
    exact (hident (b * k + (i : ℕ))).map_eq
  let ψ : (Fin k → ℝ) → ℝ := fun u ↦ (k : ℝ) ^ (-(1 / α)) * ∑ i : Fin k, (u i - μX)
  have hψ_m : Measurable ψ :=
    measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).sub measurable_const)
  have htup_m (b : ℕ) : Measurable (tup b) :=
    measurable_pi_iff.mpr fun i ↦ hmeas (b * k + (i : ℕ))
  have hblock_eq (b : ℕ) : stableBlockSum X α μX k b = ψ ∘ tup b := by
    funext ω
    simp only [stableBlockSum_apply, Function.comp_apply, ψ, tup]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ X (b * k + i) ω - μX) k]
  refine ⟨(measurable_stableBlockSum hmeas α μX k j).aemeasurable,
    (measurable_stableBlockSum hmeas α μX k 0).aemeasurable, ?_⟩
  rw [hblock_eq j, hblock_eq 0, ← Measure.map_map hψ_m (htup_m j),
    ← Measure.map_map hψ_m (htup_m 0), htup_map j, htup_map 0]

/-- **Weak consistency of the block-frequency zero-density estimator (`Measure.real` form)**:
for i.i.d. measurable real random variables `X`, if `((n m / k m) : ℝ) * ε m → ∞` with
`0 < ε m` eventually, and `(2 * ε m)⁻¹ * P.real {|stableBlockSum X α μX (k m) 0| ≤ ε m}` converges
to `stablePDFReal α 0 σ 0 0`, then `blockDensityEst X α μX (n m) (k m) (ε m)` converges in
probability to `stablePDFReal α 0 σ 0 0`. -/
theorem tendsto_prob_blockDensityEst_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (α μX : ℝ) (σ : ℝ≥0) {n k : ℕ → ℕ} {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ m in atTop, 0 < ε m)
    (hr_eps_top : Tendsto (fun m ↦ ((n m / k m : ℕ) : ℝ) * ε m) atTop atTop)
    (hp_conv : Tendsto
      (fun m ↦ (2 * ε m)⁻¹ * P.real {ω | |stableBlockSum X α μX (k m) 0 ω| ≤ ε m})
      atTop (𝓝 (stablePDFReal α 0 σ 0 0))) :
    ∀ δ > 0, Tendsto
      (fun m ↦ P.real {ω | δ ≤
        |blockDensityEst X α μX (n m) (k m) (ε m) ω - stablePDFReal α 0 σ 0 0|})
      atTop (𝓝 0) := by
  intro δ hδ
  set L : ℝ := stablePDFReal α 0 σ 0 0
  let μ_m : ℕ → ℝ := fun m ↦ (2 * ε m)⁻¹ * P.real {ω | |stableBlockSum X α μX (k m) 0 ω| ≤ ε m}
  have hvar_bd : Tendsto (fun m ↦
      μ_m m / (2 * (δ / 2) ^ 2 * (((n m / k m : ℕ) : ℝ) * ε m))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m ↦ 1 / (2 * (δ / 2) ^ 2 * (((n m / k m : ℕ) : ℝ) * ε m)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hr_eps_top.const_mul_atTop (by positivity))
    have hmul := hp_conv.mul hinv
    rw [mul_zero] at hmul
    exact hmul.congr fun m ↦ by dsimp [μ_m]; ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hvar_bd
  filter_upwards [hε_pos,
    hr_eps_top.eventually_gt_atTop 0,
    hp_conv.eventually (Metric.ball_mem_nhds L (half_pos hδ))] with m hεm hrm_eps hμ_close
  set r : ℕ := n m / k m
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    by_contra hle
    have hr0 : (r : ℝ) ≤ 0 := not_lt.mp hle
    exact not_le_of_gt hrm_eps (mul_nonpos_of_nonpos_of_nonneg hr0 hεm.le)
  let I_blk : Fin r → Ω → ℝ := fun j ω ↦
    if |stableBlockSum X α μX (k m) (j : ℕ) ω| ≤ ε m then 1 else 0
  have hI_meas (j : Fin r) : Measurable (I_blk j) :=
    Measurable.ite
      (measurableSet_le
        (continuous_abs.measurable.comp (measurable_stableBlockSum hmeas α μX (k m) (j : ℕ)))
        measurable_const)
      measurable_const measurable_const
  have hI_lp (j : Fin r) : MemLp (I_blk j) 2 P :=
    MemLp.of_bound (hI_meas j).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by dsimp [I_blk]; split_ifs <;> simp)
  have hI_pair : Pairwise fun j₁ j₂ : Fin r ↦ IndepFun (I_blk j₁) (I_blk j₂) P := by
    intro j₁ j₂ hne
    have hval_ne : (j₁ : ℕ) ≠ (j₂ : ℕ) := fun h ↦ hne (Fin.ext h)
    have hind_y := indepFun_stableBlockSum_of_ne hindep hmeas α μX (k := k m) hval_ne
    let g_ind : ℝ → ℝ := fun y ↦ if |y| ≤ ε m then 1 else 0
    have hg_m : Measurable g_ind :=
      Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_const measurable_const
    exact hind_y.comp hg_m hg_m
  let p₀ : ℝ := P.real {ω | |stableBlockSum X α μX (k m) 0 ω| ≤ ε m}
  have hI_mean (j : Fin r) : ∫ ω, I_blk j ω ∂P = p₀ := by
    let g_ind : ℝ → ℝ := fun y ↦ if |y| ≤ ε m then 1 else 0
    have hg_m : Measurable g_ind :=
      Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_const measurable_const
    have hid_j := (identDistrib_stableBlockSum hindep hident hmeas α μX (k m) (j : ℕ)).comp hg_m
    have h0_eq : ∫ ω, g_ind (stableBlockSum X α μX (k m) 0 ω) ∂P = p₀ := by
      have hind : (fun ω ↦ g_ind (stableBlockSum X α μX (k m) 0 ω)) =
          {ω | |stableBlockSum X α μX (k m) 0 ω| ≤ ε m}.indicator 1 := by
        funext ω; simp [g_ind, Set.indicator]
      have hset_m : MeasurableSet {ω | |stableBlockSum X α μX (k m) 0 ω| ≤ ε m} :=
        measurableSet_le (continuous_abs.measurable.comp
          (measurable_stableBlockSum hmeas α μX (k m) 0)) measurable_const
      change ∫ ω, g_ind (stableBlockSum X α μX (k m) 0 ω) ∂P =
        P.real {ω | |stableBlockSum X α μX (k m) 0 ω| ≤ ε m}
      rw [congrArg (fun f ↦ ∫ ω, f ω ∂P) hind, integral_indicator_one hset_m]
    exact hid_j.integral_eq.trans h0_eq
  have hI_sq (j : Fin r) : ∫ ω, (I_blk j ω) ^ 2 ∂P = p₀ := by
    have hsq : (fun ω ↦ (I_blk j ω) ^ 2) = I_blk j := by
      funext ω; dsimp [I_blk]; split_ifs <;> norm_num
    rw [hsq, hI_mean j]
  have hsum_lp : MemLp (fun ω ↦ ∑ j : Fin r, I_blk j ω) 2 P :=
    (memLp_congr_ae (Eventually.of_forall fun ω ↦ Finset.sum_apply ω Finset.univ I_blk)).mp
      (memLp_finsetSum' Finset.univ fun j _ ↦ hI_lp j)
  have hsum_mean : P[fun ω ↦ ∑ j : Fin r, I_blk j ω] = (r : ℝ) * p₀ := by
    change ∫ ω, (∑ j : Fin r, I_blk j ω) ∂P = (r : ℝ) * p₀
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hI_lp j).integrable one_le_two]
    have hcongr : ∑ j : Fin r, ∫ ω, I_blk j ω ∂P = ∑ _ : Fin r, p₀ :=
      Finset.sum_congr rfl fun j _ ↦ hI_mean j
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_var : Var[fun ω ↦ ∑ j : Fin r, I_blk j ω; P] ≤ (r : ℝ) * p₀ := by
    have heq : (fun ω ↦ ∑ j : Fin r, I_blk j ω) = ∑ j : Fin r, I_blk j := by
      funext ω; simp only [Finset.sum_apply]
    rw [heq, IndepFun.variance_sum (fun j _ ↦ hI_lp j) (fun j₁ _ j₂ _ hne ↦ hI_pair hne)]
    calc
      ∑ j : Fin r, Var[I_blk j; P] ≤ ∑ j : Fin r, ∫ ω, (I_blk j ω) ^ 2 ∂P := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [variance_eq_sub (hI_lp j)]
        simp only [Pi.pow_apply]
        linarith [sq_nonneg (∫ ω, I_blk j ω ∂P)]
      _ = (r : ℝ) * p₀ := by
        have hc : ∑ j : Fin r, ∫ ω, (I_blk j ω) ^ 2 ∂P = ∑ _ : Fin r, p₀ :=
          Finset.sum_congr rfl fun j _ ↦ hI_sq j
        rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let η_m : ℝ := (δ / 2) * (2 * ε m * (r : ℝ))
  have hη_pos : 0 < η_m := by positivity
  have hsub : {ω | δ ≤ |blockDensityEst X α μX (n m) (k m) (ε m) ω - L|} ⊆
      {ω | η_m ≤ |(∑ j : Fin r, I_blk j ω) - (r : ℝ) * p₀|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Real.dist_eq] at hμ_close
    have hrew : blockDensityEst X α μX (n m) (k m) (ε m) ω - L =
        (2 * ε m * (r : ℝ))⁻¹ * ((∑ j : Fin r, I_blk j ω) - (r : ℝ) * p₀) + (μ_m m - L) := by
      rw [blockDensityEst_eq_sum_stableBlockSum]
      change (2 * ε m)⁻¹ * (r : ℝ)⁻¹ * (∑ j : Fin r, I_blk j ω) - L =
        (2 * ε m * (r : ℝ))⁻¹ * ((∑ j : Fin r, I_blk j ω) - (r : ℝ) * p₀) +
          ((2 * ε m)⁻¹ * p₀ - L)
      field_simp [hεm.ne', hr_pos.ne']
      ring
    have htri : |blockDensityEst X α μX (n m) (k m) (ε m) ω - L| ≤
        (2 * ε m * (r : ℝ))⁻¹ * |(∑ j : Fin r, I_blk j ω) - (r : ℝ) * p₀| + |μ_m m - L| := by
      rw [hrew]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
    have hge : δ / 2 ≤ (2 * ε m * (r : ℝ))⁻¹ * |(∑ j : Fin r, I_blk j ω) - (r : ℝ) * p₀| := by
      linarith
    calc
      η_m = (δ / 2) * (2 * ε m * (r : ℝ)) := rfl
      _ ≤ ((2 * ε m * (r : ℝ))⁻¹ * |(∑ j : Fin r, I_blk j ω) - (r : ℝ) * p₀|) *
            (2 * ε m * (r : ℝ)) :=
        mul_le_mul_of_nonneg_right hge (by positivity)
      _ = |(∑ j : Fin r, I_blk j ω) - (r : ℝ) * p₀| := by field_simp [hεm.ne', hr_pos.ne']
  have hcheb := meas_ge_le_variance_div_sq hsum_lp hη_pos
  rw [hsum_mean] at hcheb
  refine (measureReal_mono hsub).trans ?_
  rw [measureReal_def]
  have htoReal : (P {ω | η_m ≤ |(∑ j : Fin r, I_blk j ω) - (r : ℝ) * p₀|}).toReal ≤
      Var[fun ω ↦ ∑ j : Fin r, I_blk j ω; P] / η_m ^ 2 := by
    have hnn : 0 ≤ Var[fun ω ↦ ∑ j : Fin r, I_blk j ω; P] / η_m ^ 2 :=
      div_nonneg (variance_nonneg _ _) (sq_nonneg η_m)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq (ENNReal.toReal_ofReal hnn)
  refine (htoReal.trans (div_le_div_of_nonneg_right hsum_var (sq_nonneg η_m))).trans_eq ?_
  change (r : ℝ) * p₀ / ((δ / 2) * (2 * ε m * (r : ℝ))) ^ 2 =
    (2 * ε m)⁻¹ * p₀ / (2 * (δ / 2) ^ 2 * ((r : ℝ) * ε m))
  field_simp [hεm.ne', hr_pos.ne', hδ.ne']

/-- **`TendstoInMeasure` form of `tendsto_prob_blockDensityEst_zero`**. -/
theorem tendstoInMeasure_blockDensityEst_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (α μX : ℝ) (σ : ℝ≥0) {n k : ℕ → ℕ} {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ m in atTop, 0 < ε m)
    (hr_eps_top : Tendsto (fun m ↦ ((n m / k m : ℕ) : ℝ) * ε m) atTop atTop)
    (hp_conv : Tendsto
      (fun m ↦ (2 * ε m)⁻¹ * P.real {ω | |stableBlockSum X α μX (k m) 0 ω| ≤ ε m})
      atTop (𝓝 (stablePDFReal α 0 σ 0 0))) :
    TendstoInMeasure P (fun m ω ↦ blockDensityEst X α μX (n m) (k m) (ε m) ω)
      atTop (fun _ ↦ stablePDFReal α 0 σ 0 0) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro δ hδ
  simpa only [Real.dist_eq] using
    tendsto_prob_blockDensityEst_zero hindep hident hmeas α μX σ hε_pos hr_eps_top hp_conv δ hδ

/-- **Weak consistency of the block-frequency stable scale estimator (`Measure.real` form)**:
for `0 < α ≤ 2` (in particular `1 < α ≤ 2`) and positive scale `0 < σ`, under the hypotheses of
`PaperLib.ProbabilityTheory.tendsto_prob_blockDensityEst_zero`,
`stableScaleEst X α μX (n m) (k m) (ε m)` converges in probability to `(σ : ℝ)`. -/
theorem tendsto_prob_stableScaleEst
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α : ℝ} (hα : α ∈ Set.Ioc 0 2) (μX : ℝ) {σ : ℝ≥0} (hσ : 0 < σ)
    {n k : ℕ → ℕ} {ε : ℕ → ℝ} (hε_pos : ∀ᶠ m in atTop, 0 < ε m)
    (hr_eps_top : Tendsto (fun m ↦ ((n m / k m : ℕ) : ℝ) * ε m) atTop atTop)
    (hp_conv : Tendsto
      (fun m ↦ (2 * ε m)⁻¹ * P.real {ω | |stableBlockSum X α μX (k m) 0 ω| ≤ ε m})
      atTop (𝓝 (stablePDFReal α 0 σ 0 0))) :
    ∀ δ > 0, Tendsto
      (fun m ↦ P.real {ω | δ ≤ |stableScaleEst X α μX (n m) (k m) (ε m) ω - (σ : ℝ)|})
      atTop (𝓝 0) := by
  intro δ hδ
  set L : ℝ := stablePDFReal α 0 σ 0 0
  have hL_pos : 0 < L := stablePDFReal_zero_skew_zero_pos hα hσ
  have hσ_pos : 0 < (σ : ℝ) := NNReal.coe_pos.mpr hσ
  let C_α : ℝ := Real.Gamma (1 / α) / (Real.pi * α)
  have hC_pos : 0 < C_α :=
    div_pos (Real.Gamma_pos_of_pos (one_div_pos.mpr hα.1)) (mul_pos Real.pi_pos hα.1)
  have hC_eq : C_α / L = (σ : ℝ) := by
    dsimp [L, C_α]
    rw [stablePDFReal_zero_skew_zero_eq hα hσ]
    have hG_ne : Real.Gamma (1 / α) ≠ 0 :=
      (Real.Gamma_pos_of_pos (one_div_pos.mpr hα.1)).ne'
    field_simp [Real.pi_pos.ne', hα.1.ne', hσ_pos.ne', hG_ne]
  let η : ℝ := min (L / 2) (δ * L ^ 2 / (2 * C_α))
  have hη_pos : 0 < η := lt_min (half_pos hL_pos) (by positivity)
  have hd_conv := tendsto_prob_blockDensityEst_zero hindep hident hmeas α μX σ hε_pos hr_eps_top
    hp_conv η hη_pos
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hd_conv
  refine Eventually.of_forall fun m ↦ measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  have hlt1 : |blockDensityEst X α μX (n m) (k m) (ε m) ω - L| < L / 2 :=
    hlt.trans_le (min_le_left _ _)
  have hlt2 : |blockDensityEst X α μX (n m) (k m) (ε m) ω - L| < δ * L ^ 2 / (2 * C_α) :=
    hlt.trans_le (min_le_right _ _)
  set B : ℝ := blockDensityEst X α μX (n m) (k m) (ε m) ω
  have hB_ge : L / 2 < B := by have := (abs_lt.mp hlt1).1; linarith
  have hB_pos : 0 < B := lt_trans (half_pos hL_pos) hB_ge
  have hdiff_eq : stableScaleEst X α μX (n m) (k m) (ε m) ω - (σ : ℝ) =
      C_α * (L - B) / (B * L) := by
    rw [stableScaleEst_apply, ← hC_eq]
    change C_α * B⁻¹ - C_α / L = C_α * (L - B) / (B * L)
    field_simp [hB_pos.ne', hL_pos.ne']
  have habs_lt : |stableScaleEst X α μX (n m) (k m) (ε m) ω - (σ : ℝ)| < δ := by
    rw [hdiff_eq, abs_div, abs_mul, abs_of_pos hC_pos, abs_of_pos (mul_pos hB_pos hL_pos),
      abs_sub_comm]
    have hdenom : L ^ 2 / 2 < B * L := by nlinarith
    calc
      C_α * |B - L| / (B * L) ≤ C_α * |B - L| / (L ^ 2 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom.le
      _ < C_α * (δ * L ^ 2 / (2 * C_α)) / (L ^ 2 / 2) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt2 hC_pos) (by positivity)
      _ = δ := by field_simp [hC_pos.ne', hL_pos.ne']
  exact not_lt_of_ge hω habs_lt

/-- **`TendstoInMeasure` form of `tendsto_prob_stableScaleEst`**. -/
theorem tendstoInMeasure_stableScaleEst
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α : ℝ} (hα : α ∈ Set.Ioc 0 2) (μX : ℝ) {σ : ℝ≥0} (hσ : 0 < σ)
    {n k : ℕ → ℕ} {ε : ℕ → ℝ} (hε_pos : ∀ᶠ m in atTop, 0 < ε m)
    (hr_eps_top : Tendsto (fun m ↦ ((n m / k m : ℕ) : ℝ) * ε m) atTop atTop)
    (hp_conv : Tendsto
      (fun m ↦ (2 * ε m)⁻¹ * P.real {ω | |stableBlockSum X α μX (k m) 0 ω| ≤ ε m})
      atTop (𝓝 (stablePDFReal α 0 σ 0 0))) :
    TendstoInMeasure P (fun m ω ↦ stableScaleEst X α μX (n m) (k m) (ε m) ω)
      atTop (fun _ ↦ (σ : ℝ)) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro δ hδ
  simpa only [Real.dist_eq] using
    tendsto_prob_stableScaleEst hindep hident hmeas hα μX hσ hε_pos hr_eps_top hp_conv δ hδ

private lemma measureReal_Icc_eq_cdf_sub_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {a b : ℝ} (hab : a ≤ b) :
    μ.real (Set.Icc a b) = cdf μ b - cdf μ a := by
  have hunion : Set.Icc a b = {a} ∪ Set.Ioc a b := by
    ext x
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    refine ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.imp Eq.symm (fun hlt ↦ ⟨hlt, h2⟩), ?_⟩
    rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨le_rfl, hab⟩
    · exact ⟨h1.le, h2⟩
  rw [hunion, measureReal_union (by simp) measurableSet_Ioc, measureReal_def,
    measure_singleton a, ENNReal.toReal_zero, zero_add, μ.measureReal_Ioc_eq_cdf_sub hab]

private lemma tendsto_inv_two_mul_stableMeasure_Icc_zero
    {α : ℝ} (hα : α ∈ Set.Ioc 0 2) {σ : ℝ≥0} (hσ : 0 < σ) :
    Tendsto (fun ε : ℝ ↦ (2 * ε)⁻¹ * (stableMeasure α 0 σ 0).real (Set.Icc (-ε) ε))
      (𝓝[>] 0) (𝓝 (stablePDFReal α 0 σ 0 0)) := by
  set μ : Measure ℝ := stableMeasure α 0 σ 0
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_stableMeasure hα (by simp) σ 0
  let _ : NullSingletonClass μ := ⟨stableMeasure_singleton hσ⟩
  have hderiv : HasDerivAt (cdf μ) (stablePDFReal α 0 σ 0 0) 0 :=
    hasDerivAt_cdf_stableMeasure (m := 0) (β := 0) hα (by simp) hσ 0
  have hleft : Tendsto (fun ε : ℝ ↦ (cdf μ ε - cdf μ 0) / ε) (𝓝[>] 0)
      (𝓝 (stablePDFReal α 0 σ 0 0)) := by
    refine hderiv.tendsto_slope_zero_right.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp only [zero_add, smul_eq_mul, inv_mul_eq_div]
  have hright : Tendsto (fun ε : ℝ ↦ (cdf μ 0 - cdf μ (-ε)) / ε) (𝓝[>] 0)
      (𝓝 (stablePDFReal α 0 σ 0 0)) := by
    have hneg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] 0) (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,
        eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ neg_lt_zero.mpr hε⟩
      simpa only [neg_zero] using
        (continuous_neg.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
    have hsl := hderiv.tendsto_slope_zero_left.comp hneg
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Function.comp_apply, zero_add, smul_eq_mul]
    field_simp [hε.ne']
    ring
  have havg : Tendsto
      (fun ε : ℝ ↦ ((cdf μ ε - cdf μ 0) / ε + (cdf μ 0 - cdf μ (-ε)) / ε) / 2)
      (𝓝[>] 0) (𝓝 (stablePDFReal α 0 σ 0 0)) := by
    have h := (hleft.add hright).div_const 2
    rwa [add_self_div_two] at h
  refine havg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [measureReal_Icc_eq_cdf_sub_of_noAtoms μ (by linarith)]
  field_simp [hε.ne']
  ring

/-- **Existence of consistent vanishing bandwidths via Pólya uniform CDF convergence**:
if `n m / k m → ∞` and the single-block normalized sums `stableBlockSum X α μX (k m) 0` converge
in distribution to `stableMeasure α 0 σ 0` (`0 < α ≤ 2`, `0 < σ`), then there exists a sequence of
strictly positive bandwidths `ε : ℕ → ℝ` converging to `0` along which
`stableScaleEst X α μX (n m) (k m) (ε m)` converges in probability to `(σ : ℝ)`. -/
theorem exists_eps_tendsto_prob_stableScaleEst
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α : ℝ} (hα : α ∈ Set.Ioc 0 2) (μX : ℝ) {σ : ℝ≥0} (hσ : 0 < σ)
    {n k : ℕ → ℕ} (hr_top : Tendsto (fun m ↦ n m / k m) atTop atTop)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (stableMeasure α 0 σ 0) P')
    (hblock_clt : TendstoInDistribution
      (fun m ω ↦ stableBlockSum X α μX (k m) 0 ω) atTop Z (fun _ ↦ P) P') :
    ∃ ε : ℕ → ℝ, (∀ m, 0 < ε m) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ δ > 0, Tendsto
        (fun m ↦ P.real {ω | δ ≤ |stableScaleEst X α μX (n m) (k m) (ε m) ω - (σ : ℝ)|})
        atTop (𝓝 0) := by
  let μ : Measure ℝ := stableMeasure α 0 σ 0
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_stableMeasure hα (by simp) σ 0
  let _ : NullSingletonClass μ := ⟨stableMeasure_singleton hσ⟩
  have hmapZ : P'.map Z = μ := hZ.map_eq
  let _ : NullSingletonClass (P'.map Z) := hmapZ.symm ▸ ⟨stableMeasure_singleton hσ⟩
  let Δ : ℕ → ℝ := fun m ↦
    kolmogorovCdfDist (cdf (P.map (stableBlockSum X α μX (k m) 0))) (cdf (P'.map Z))
  have hΔ_zero : Tendsto Δ atTop (𝓝 0) :=
    (tendstoInDistribution_iff_tendsto_kolmogorovCdfDist
      (fun m ↦ (measurable_stableBlockSum hmeas α μX (k m) 0).aemeasurable) hZ.aemeasurable).mp
      hblock_clt
  have hΔ_nn (m : ℕ) : 0 ≤ Δ m := by
    have h0 := abs_sub_le_kolmogorovCdfDist
      (bddAbove_range_abs_cdf_sub (P.map (stableBlockSum X α μX (k m) 0)) (P'.map Z)) 0
    exact (abs_nonneg _).trans h0
  let r_seq : ℕ → ℝ := fun m ↦ ((n m / k m : ℕ) : ℝ)
  have hr_real_top : Tendsto r_seq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hr_top
  let ε : ℕ → ℝ := fun m ↦ max (√(Δ m)) (1 / √(max 1 (r_seq m)))
  have hε_pos (m : ℕ) : 0 < ε m :=
    lt_of_lt_of_le (one_div_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos (le_max_left _ _))))
      (le_max_right _ _)
  have hsqrt_Δ_zero : Tendsto (fun m ↦ √(Δ m)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hΔ_zero
    rwa [Real.sqrt_zero] at h
  have hε_zero : Tendsto ε atTop (𝓝 0) := by
    have h2 : Tendsto (fun m ↦ 1 / √(max 1 (r_seq m))) atTop (𝓝 0) := by
      have hmax_top : Tendsto (fun m ↦ max (1 : ℝ) (r_seq m)) atTop atTop :=
        tendsto_atTop_mono (fun m ↦ le_max_right 1 (r_seq m)) hr_real_top
      exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hmax_top)
    simpa only [max_self] using hsqrt_Δ_zero.max h2
  have hr_eps_top : Tendsto (fun m ↦ r_seq m * ε m) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_sqrt_atTop.comp hr_real_top)
    filter_upwards [hr_real_top.eventually_ge_atTop 1] with m hrm1
    dsimp [Function.comp_def]
    have hsq_pos : 0 < √(r_seq m) := Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos hrm1)
    have hge : 1 / √(r_seq m) ≤ ε m := by
      dsimp [ε]; rw [max_eq_right hrm1]; exact le_max_right _ _
    calc
      √(r_seq m) = r_seq m * (1 / √(r_seq m)) := by
        have hsq : √(r_seq m) ^ 2 = r_seq m := Real.sq_sqrt (by linarith)
        field_simp [hsq_pos.ne']
        exact hsq
      _ ≤ r_seq m * ε m := mul_le_mul_of_nonneg_left hge (by linarith)
  have hp_conv : Tendsto
      (fun m ↦ (2 * ε m)⁻¹ * P.real {ω | |stableBlockSum X α μX (k m) 0 ω| ≤ ε m})
      atTop (𝓝 (stablePDFReal α 0 σ 0 0)) := by
    have hlim_ideal : Tendsto
        (fun m ↦ (2 * ε m)⁻¹ * μ.real (Set.Icc (-(ε m)) (ε m)))
        atTop (𝓝 (stablePDFReal α 0 σ 0 0)) :=
      (tendsto_inv_two_mul_stableMeasure_Icc_zero hα hσ).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_zero
          (Eventually.of_forall hε_pos))
    have herr_zero : Tendsto
        (fun m ↦ (2 * ε m)⁻¹ * P.real {ω | |stableBlockSum X α μX (k m) 0 ω| ≤ ε m} -
          (2 * ε m)⁻¹ * μ.real (Set.Icc (-(ε m)) (ε m)))
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsqrt_Δ_zero
      let F_m := cdf (P.map (stableBlockSum X α μX (k m) 0))
      let G := cdf μ
      have hY_m : AEMeasurable (stableBlockSum X α μX (k m) 0) P :=
        (measurable_stableBlockSum hmeas α μX (k m) 0).aemeasurable
      let μY := P.map (stableBlockSum X α μX (k m) 0)
      let _ : IsProbabilityMeasure μY :=
        (Measure.isProbabilityMeasure_map_iff hY_m).mpr inferInstance
      have hprob_eq : P.real {ω | |stableBlockSum X α μX (k m) 0 ω| ≤ ε m} =
          μY.real (Set.Icc (-(ε m)) (ε m)) := by
        have hpre : {ω | |stableBlockSum X α μX (k m) 0 ω| ≤ ε m} =
            (stableBlockSum X α μX (k m) 0) ⁻¹' Set.Icc (-(ε m)) (ε m) := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
        rw [hpre, ← map_measureReal_apply (measurable_stableBlockSum hmeas α μX (k m) 0)
          measurableSet_Icc]
      have hbdd : BddAbove (Set.range fun x : ℝ ↦ |F_m x - G x|) :=
        bddAbove_range_abs_cdf_sub μY μ
      have hΔ_eq (x : ℝ) : |F_m x - G x| ≤ Δ m := by
        dsimp [F_m, G, Δ]
        rw [hmapZ]
        exact abs_sub_le_kolmogorovCdfDist hbdd x
      have hdiff_le : |μY.real (Set.Icc (-(ε m)) (ε m)) - μ.real (Set.Icc (-(ε m)) (ε m))| ≤
          2 * Δ m := by
        refine le_of_forall_pos_lt_add fun η hη ↦ ?_
        have hG_cont : Continuous G := continuous_cdf_stableMeasure hα (by simp) hσ
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
          Metric.continuousAt_iff.mp (hG_cont.continuousAt (x := -(ε m))) η hη
        let δ' : ℝ := δ₁ / 2
        have hδ'_pos : 0 < δ' := half_pos hδ₁_pos
        have hG_osc : G (-(ε m)) - G (-(ε m) - δ') < η := by
          have hd : dist (-(ε m) - δ') (-(ε m)) < δ₁ := by
            rw [Real.dist_eq, show -(ε m) - δ' - -(ε m) = -δ' by ring, abs_neg,
              abs_of_pos hδ'_pos]
            exact half_lt_self hδ₁_pos
          have hlt := hδ₁ hd
          rw [Real.dist_eq, abs_sub_comm] at hlt
          exact (le_abs_self _).trans_lt hlt
        have hμ_Icc : μ.real (Set.Icc (-(ε m)) (ε m)) = G (ε m) - G (-(ε m)) :=
          measureReal_Icc_eq_cdf_sub_of_noAtoms μ (by linarith [hε_pos m])
        have h_up : μY.real (Set.Icc (-(ε m)) (ε m)) <
            μ.real (Set.Icc (-(ε m)) (ε m)) + 2 * Δ m + η := by
          have hsub : Set.Icc (-(ε m)) (ε m) ⊆ Set.Ioc (-(ε m) - δ') (ε m) :=
            fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
          have h1 : μY.real (Set.Icc (-(ε m)) (ε m)) ≤ F_m (ε m) - F_m (-(ε m) - δ') :=
            (measureReal_mono hsub).trans_eq
              (μY.measureReal_Ioc_eq_cdf_sub (by linarith [hε_pos m]))
          have h2 := (abs_le.mp (hΔ_eq (ε m))).2
          have h3 := (abs_le.mp (hΔ_eq (-(ε m) - δ'))).1
          rw [hμ_Icc]
          linarith
        have h_lo : μ.real (Set.Icc (-(ε m)) (ε m)) - 2 * Δ m ≤
            μY.real (Set.Icc (-(ε m)) (ε m)) := by
          have hsub : Set.Ioc (-(ε m)) (ε m) ⊆ Set.Icc (-(ε m)) (ε m) := Set.Ioc_subset_Icc_self
          have h1 : F_m (ε m) - F_m (-(ε m)) ≤ μY.real (Set.Icc (-(ε m)) (ε m)) :=
            (μY.measureReal_Ioc_eq_cdf_sub (by linarith [hε_pos m])).symm.trans_le
              (measureReal_mono hsub)
          have h2 := (abs_le.mp (hΔ_eq (ε m))).1
          have h3 := (abs_le.mp (hΔ_eq (-(ε m)))).2
          rw [hμ_Icc]
          linarith
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs, hprob_eq, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr (mul_pos two_pos (hε_pos m)))]
      have hmul_le : (2 * ε m)⁻¹ * |μY.real (Set.Icc (-(ε m)) (ε m)) -
          μ.real (Set.Icc (-(ε m)) (ε m))| ≤ (2 * ε m)⁻¹ * (2 * Δ m) :=
        mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr (by linarith [hε_pos m]))
      refine hmul_le.trans ?_
      have hε_ge : √(Δ m) ≤ ε m := le_max_left _ _
      by_cases hΔ0 : Δ m = 0
      · simp [hΔ0]
      · have hΔ_pos : 0 < Δ m := lt_of_le_of_ne (hΔ_nn m) (Ne.symm hΔ0)
        have hsq_pos : 0 < √(Δ m) := Real.sqrt_pos.mpr hΔ_pos
        calc
          (2 * ε m)⁻¹ * (2 * Δ m) = Δ m / ε m := by field_simp [(hε_pos m).ne']
          _ ≤ Δ m / √(Δ m) := div_le_div_of_nonneg_left hΔ_pos.le hsq_pos hε_ge
          _ = √(Δ m) := by
            have hsq : √(Δ m) ^ 2 = Δ m := Real.sq_sqrt hΔ_pos.le
            field_simp [hsq_pos.ne']
            exact hsq.symm
    have hsum := hlim_ideal.add herr_zero
    rw [add_zero] at hsum
    exact hsum.congr fun m ↦ add_sub_cancel _ _
  exact ⟨ε, hε_pos, hε_zero, tendsto_prob_stableScaleEst hindep hident hmeas hα μX hσ
    (Eventually.of_forall hε_pos) hr_eps_top hp_conv⟩

end StableDensityAndConsistency

/-! ### 3. Bandwidth Sharpness Counterexample at Critical Inverse Block Count -/

section BandwidthSharpness

/-- **Integrality obstruction at the critical inverse block-count bandwidth**:
when `n = (m + 1) ^ 2`, `k = m + 1`, and `ε = 1 / (m + 1)`, so `(n / k) * ε = 1`, the scaled
zero-density estimator `2 * blockDensityEst X α μX ((m + 1) ^ 2) (m + 1) (1 / (m + 1)) ω` is
always a natural-number integer count `{0, 1, ..., m + 1}`. -/
theorem exists_nat_two_mul_blockDensityEst_of_inv_blocks
    {Ω : Type*} (X : ℕ → Ω → ℝ) (α μX : ℝ) (m : ℕ) (ω : Ω) :
    ∃ j : ℕ,
      2 * blockDensityEst X α μX ((m + 1) ^ 2) (m + 1) ((1 : ℝ) / ((m : ℝ) + 1)) ω = (j : ℝ) := by
  classical
  have hm_pos : 0 < m + 1 := Nat.succ_pos m
  have hdiv : (m + 1) ^ 2 / (m + 1) = m + 1 := by
    rw [sq, Nat.mul_div_cancel _ hm_pos]
  let S : Finset (Fin ((m + 1) ^ 2 / (m + 1))) :=
    Finset.univ.filter fun j ↦
      |stableBlockSum X α μX (m + 1) (j : ℕ) ω| ≤ (1 : ℝ) / ((m : ℝ) + 1)
  set c : ℕ := S.card
  refine ⟨c, ?_⟩
  rw [blockDensityEst_eq_sum_stableBlockSum]
  have hsum_card : (∑ j : Fin ((m + 1) ^ 2 / (m + 1)),
      if |stableBlockSum X α μX (m + 1) (j : ℕ) ω| ≤ (1 : ℝ) / ((m : ℝ) + 1) then (1 : ℝ)
      else 0) = (c : ℝ) := by
    dsimp [c]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_card]
  have hcast_div : (((m + 1) ^ 2 / (m + 1) : ℕ) : ℝ) = (m : ℝ) + 1 := by
    rw [hdiv, Nat.cast_add, Nat.cast_one]
  rw [hcast_div]
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm_ne]

private lemma two_mul_stablePDFReal_three_halves_mem_Ioo :
    2 * stablePDFReal (3 / 2) 0 1 0 0 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hα : (3 / 2 : ℝ) ∈ Set.Ioc 0 2 := ⟨by norm_num, by norm_num⟩
  have hpos : 0 < 2 * stablePDFReal (3 / 2) 0 1 0 0 :=
    mul_pos two_pos (stablePDFReal_zero_skew_zero_pos hα one_pos)
  refine ⟨hpos, ?_⟩
  rw [stablePDFReal_zero_skew_zero_eq hα one_pos, NNReal.coe_one, mul_one]
  have h1 : (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 := by norm_num
  rw [h1]
  have hconv := Real.convexOn_Gamma
  have h53_mem : (5 / 3 : ℝ) = (1 / 3 : ℝ) • (1 : ℝ) + (2 / 3 : ℝ) • (2 : ℝ) := by
    simp [smul_eq_mul]; ring
  have h53_le : Real.Gamma (5 / 3) ≤ 1 := by
    have hc := hconv.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
    rw [← h53_mem] at hc
    simpa only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two, mul_one,
      show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num] using hc
  have hrec : Real.Gamma (5 / 3) = (2 / 3 : ℝ) * Real.Gamma (2 / 3) := by
    simpa only [show (2 / 3 : ℝ) + 1 = 5 / 3 by norm_num] using
      Real.Gamma_add_one (by norm_num : (2 / 3 : ℝ) ≠ 0)
  have hG23 : Real.Gamma (2 / 3) ≤ 3 / 2 := by linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hden_pos : 0 < Real.pi * (3 / 2) := by positivity
  rw [mul_div_assoc', div_lt_one hden_pos]
  nlinarith [hG23, hpi3]

/-- **Sharpness of `(n / k) * ε → ∞` for block-frequency density estimation**:
there exist a probability space `(Ω, P)` and i.i.d. random variables `X : ℕ → Ω → ℝ` with exact
symmetric `(3 / 2)`-stable law `stableMeasure (3 / 2) 0 1 0` (hence exact centered block-sum laws
`stableBlockSum X (3 / 2) 0 (m + 1) 0 ~ stableMeasure (3 / 2) 0 1 0` for every `m`) such that for
`n m = (m + 1) ^ 2`, `k m = m + 1`, and `ε m = 1 / (m + 1)` — satisfying `n m / k m = m + 1 → ∞`
and `ε m → 0` while `(n m / k m) * ε m = 1` stays bounded — `blockDensityEst` fails to converge in
probability to `stablePDFReal (3 / 2) 0 1 0 0`. -/
theorem not_tendsto_prob_blockDensityEst_of_inv_blocks :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      iIndepFun X P ∧
      (∀ j, HasLaw (X j) (stableMeasure (3 / 2) 0 1 0) P) ∧
      (∀ j, Measurable (X j)) ∧
      ¬ ∀ δ > 0, Tendsto
        (fun m ↦ P.real {ω | δ ≤
          |blockDensityEst X (3 / 2) 0 ((m + 1) ^ 2) (m + 1) ((1 : ℝ) / ((m : ℝ) + 1)) ω -
            stablePDFReal (3 / 2) 0 1 0 0|})
        atTop (𝓝 0) := by
  have hα : (3 / 2 : ℝ) ∈ Set.Ioc 0 2 := ⟨by norm_num, by norm_num⟩
  let μ₀ : Measure ℝ := stableMeasure (3 / 2) 0 1 0
  let _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_stableMeasure hα (by simp) 1 0
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hlaw (j : ℕ) : HasLaw (X j) μ₀ P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) j).hasLaw
  have hmeas (j : ℕ) : Measurable (X j) := measurable_pi_apply j
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, hindep, hlaw, hmeas, ?_⟩
  intro hconv
  set L : ℝ := stablePDFReal (3 / 2) 0 1 0 0
  have h2L := two_mul_stablePDFReal_three_halves_mem_Ioo
  let δ : ℝ := min L ((1 - 2 * L) / 2) / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have hL_pos : 0 < L := by linarith [h2L.1]
    have h1m2L : 0 < (1 - 2 * L) / 2 := by linarith [h2L.2]
    exact half_pos (lt_min hL_pos h1m2L)
  have huniv (m : ℕ) : {ω : ℕ → ℝ | δ ≤
      |blockDensityEst X (3 / 2) 0 ((m + 1) ^ 2) (m + 1) ((1 : ℝ) / ((m : ℝ) + 1)) ω - L|} =
      Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨j, hj⟩ := exists_nat_two_mul_blockDensityEst_of_inv_blocks X (3 / 2) 0 m ω
    set B : ℝ := blockDensityEst X (3 / 2) 0 ((m + 1) ^ 2) (m + 1) ((1 : ℝ) / ((m : ℝ) + 1)) ω
    have h2B : 2 * B = (j : ℝ) := hj
    rcases eq_or_ne j 0 with rfl | hj_pos
    · have hB0 : B = 0 := by simpa using h2B
      rw [hB0, zero_sub, abs_neg, abs_of_pos (by linarith [h2L.1] : 0 < L)]
      have hle : δ ≤ L / 2 := by
        dsimp [δ]; exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      linarith [h2L.1]
    · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj_pos
      have hB_ge : (1 : ℝ) / 2 ≤ B := by linarith [h2B, hj1]
      have hdiff : (1 - 2 * L) / 2 ≤ B - L := by linarith [hB_ge]
      have hle : δ ≤ (1 - 2 * L) / 4 := by
        dsimp [δ]; linarith [min_le_right L ((1 - 2 * L) / 2)]
      refine (le_abs_self _).trans' ?_
      linarith [h2L.2, hdiff, hle]
  have ht := hconv δ hδ_pos
  simp only [huniv, probReal_univ] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

end BandwidthSharpness

end PaperLib.ProbabilityTheory
