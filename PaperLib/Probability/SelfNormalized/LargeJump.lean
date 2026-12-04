module

public import PaperLib.Probability.SelfNormalized.CoarseMaximal
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.InfinitePi

/-!
# Large-Jump Maximal and Zero-Atom Bounds for Self-Normalized Sums

Gaussian tail upper bounds for large-jump self-normalized prefix maxima and the zero atom of the
self-normalizing scale:

1. **Large-jump self-normalized maximal bound**
   (`ProbabilityTheory.exists_largeJump_selfNorm_walkPrefixMax_le`):
   for every `H : ℝ`,
   `P.real {ω | t * selfNormScale X n ω ≤ walkPrefixMax X n ω ∧ ∃ j ∈ Finset.range n, H < |X j ω|}`
   is at most `C * n * P.real {ω | H < |X 0 ω|} * gaussianQ t`.
2. **Zero-atom bound** (`ProbabilityTheory.exists_zeroAtom_selfNormScale_le`):
   whenever `0 ≤ t` and `selfNormTruncScale P (X 0) n t ≤ 1 / 16`,
   `P.real {ω | selfNormScale X n ω = 0} ≤ C * selfNormTruncScale P (X 0) n t * gaussianQ t`.
3. **Nontrivial Rademacher witness** (`ProbabilityTheory.coarse_selfNorm_rademacher_witness`).

## Main declarations

- `ProbabilityTheory.exists_largeJump_selfNorm_walkPrefixMax_le`
- `ProbabilityTheory.exists_zeroAtom_selfNormScale_le`
- `ProbabilityTheory.coarse_selfNorm_rademacher_witness`
-/

@[expose] public section

open Finset Filter MeasureTheory PaperLib.Probability Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 2. Large-jump self-normalized maximal bound (`eq:badlarge`) -/

section LargeJump

/-- Monotonicity of the comparison regime under deleting one observation: if `2 ≤ t` satisfies the
comparison condition at sample size `n`, then `2 ≤ n` and `y = √(t^2 - 1)` satisfies the
comparison condition at sample size `n - 1`. -/
private lemma comparison_step_down {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {n : ℕ} {t : ℝ}
    (hn : 1 ≤ n) (ht2 : 2 ≤ t)
    (hmeas : AEMeasurable X P)
    (hX2 : Integrable (fun ω ↦ (X ω) ^ 2) P)
    (hvar : 0 < ∫ ω, (X ω) ^ 2 ∂P)
    (hcomp : selfNormTruncScale P X n t ≤ 1 / 16 ∨
      (∃ p ∈ Set.Ioc (2 : ℝ) 3, Integrable (fun ω ↦ |X ω| ^ p) P ∧
        t ≤ (lyapunovRatio P X n p) ^ (-(1 / p)))) :
    2 ≤ n ∧
      (selfNormTruncScale P X (n - 1) (Real.sqrt (t ^ 2 - 1)) ≤ 1 / 16 ∨
        (∃ p ∈ Set.Ioc (2 : ℝ) 3, Integrable (fun ω ↦ |X ω| ^ p) P ∧
          Real.sqrt (t ^ 2 - 1) ≤ (lyapunovRatio P X (n - 1) p) ^ (-(1 / p)))) := by
  have ht_pos : 0 < t := by linarith
  obtain ⟨_, ht6⟩ := comparison_implies_truncKernel_and_sampleSize hn ht_pos hmeas hX2 hvar hcomp
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by
      have h26 : (2 : ℝ) ^ 6 ≤ t ^ 6 := pow_le_pow_left₀ (by norm_num) ht2 6
      linarith only [h26, ht6]
    exact_mod_cast this
  refine ⟨hn2, ?_⟩
  set y : ℝ := Real.sqrt (t ^ 2 - 1)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by nlinarith)
  have hy_sq : y ^ 2 = t ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn]; push_cast; rfl
  rcases hcomp with hR | ⟨p, ⟨hp2, hp3⟩, hXp, ht_le⟩
  · left
    -- Show `(1 + y) / √(n - 1) ≤ (1 + t) / √n`, hence `R_{n-1}(y) ≤ ((n-1)/n) R_n(t) ≤ 1/16`
    have hlow := selfNormTruncScale_sampleSize_lower hmeas hX2 hvar hn ht_pos.le
      (by norm_num : (0 : ℝ) < 1 / 16) (le_refl (1 / 16 : ℝ)) hR
    have hn_ge_sq : (1 + t) ^ 2 ≤ (n : ℝ) := by
      have h1 : (1 + t) ^ 2 ≤ (1 + t) ^ 6 :=
        pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + t) (by norm_num)
      exact h1.trans hlow.2.le
    have hy_le_t : y ≤ t := by rw [Real.sqrt_le_left ht_pos.le]; linarith
    have hsq_diff : (1 + t) ^ 2 - (1 + y) ^ 2 ≥ 1 := by
      have : (1 + t) ^ 2 - (1 + y) ^ 2 = (t ^ 2 - y ^ 2) + 2 * (t - y) := by ring
      rw [this, hy_sq]; linarith
    have hratio : (1 + y) / Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ (1 + t) / Real.sqrt n := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn1_pos) (Real.sqrt_pos.mpr hn_pos)]
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + y), ← Real.sqrt_sq (by linarith : 0 ≤ 1 + t),
        ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (sq_nonneg _)]
      apply Real.sqrt_le_sqrt
      rw [hn1_cast]
      nlinarith
    set σ := Real.sqrt (∫ ω, (X ω) ^ 2 ∂P)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
    have hF_int : ∀ a : ℝ, Integrable (fun ω ↦ selfNormTruncKernel (a * X ω)) P := fun a ↦ by
      refine Integrable.mono' (hX2.const_mul (a ^ 2))
        (continuous_selfNormTruncKernel.measurable.comp_aemeasurable
          (hmeas.const_mul a)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (selfNormTruncKernel_nonneg _)]
      calc selfNormTruncKernel (a * X ω) ≤ (a * X ω) ^ 2 := selfNormTruncKernel_le_sq _
        _ = a ^ 2 * (X ω) ^ 2 := by ring
    have hint_le : ∫ ω, selfNormTruncKernel ((1 + y) * X ω / (σ * Real.sqrt (n - 1 : ℕ))) ∂P ≤
        ∫ ω, selfNormTruncKernel ((1 + t) * X ω / (σ * Real.sqrt n)) ∂P := by
      have h1 : (fun ω ↦ selfNormTruncKernel ((1 + y) * X ω / (σ * Real.sqrt (n - 1 : ℕ)))) =
          fun ω ↦ selfNormTruncKernel (((1 + y) / (σ * Real.sqrt (n - 1 : ℕ))) * X ω) := by
        ext ω; congr 1; ring
      have h2 : (fun ω ↦ selfNormTruncKernel ((1 + t) * X ω / (σ * Real.sqrt n))) =
          fun ω ↦ selfNormTruncKernel (((1 + t) / (σ * Real.sqrt n)) * X ω) := by
        ext ω; congr 1; ring
      rw [h1, h2]
      refine integral_mono (hF_int _) (hF_int _) fun ω ↦ ?_
      have hc1 : 0 < (1 + y) / (σ * Real.sqrt (n - 1 : ℕ)) := by positivity
      have hc2 : 0 < (1 + t) / (σ * Real.sqrt n) := by positivity
      rw [← selfNormTruncKernel_abs (_ * X ω), ← selfNormTruncKernel_abs (_ * X ω),
        abs_mul ((1 + y) / (σ * Real.sqrt (n - 1 : ℕ))) (X ω),
        abs_mul ((1 + t) / (σ * Real.sqrt n)) (X ω),
        abs_of_pos hc1, abs_of_pos hc2]
      refine selfNormTruncKernel_mono_nonneg (by positivity)
        (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      have hdiv : (1 + y) / (σ * Real.sqrt (n - 1 : ℕ)) =
          ((1 + y) / Real.sqrt (n - 1 : ℕ)) / σ := by ring
      have hdiv' : (1 + t) / (σ * Real.sqrt n) = ((1 + t) / Real.sqrt n) / σ := by ring
      rw [hdiv, hdiv']
      exact div_le_div_of_nonneg_right hratio hσ_pos.le
    rw [selfNormTruncScale_def]
    have hn1_le_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by linarith
    calc ((n - 1 : ℕ) : ℝ) *
          ∫ ω, selfNormTruncKernel ((1 + y) * X ω / (σ * Real.sqrt (n - 1 : ℕ))) ∂P
        ≤ (n : ℝ) * ∫ ω, selfNormTruncKernel ((1 + t) * X ω / (σ * Real.sqrt n)) ∂P :=
          mul_le_mul hn1_le_n hint_le
            (integral_nonneg fun ω ↦ selfNormTruncKernel_nonneg _) hn_pos.le
      _ = selfNormTruncScale P X n t := (selfNormTruncScale_def P X n t).symm
      _ ≤ 1 / 16 := hR
  · right
    refine ⟨p, ⟨hp2, hp3⟩, hXp, ?_⟩
    -- Show `β_{n,p}^{-2/p} - β_{n-1,p}^{-2/p} ≤ 1`, hence `y^2 = t^2 - 1 ≤ β_{n-1,p}^{-2/p}`
    set σ := Real.sqrt (∫ ω, (X ω) ^ 2 ∂P)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
    have hlyap : (∫ ω, (X ω) ^ 2 ∂P) ^ (p / 2) ≤ ∫ ω, |X ω| ^ p ∂P :=
      rpow_integral_sq_le_integral_abs_rpow hp2 hX2 hXp
    have hσp : σ ^ p = (∫ ω, (X ω) ^ 2 ∂P) ^ (p / 2) := by
      dsimp only [σ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hvar.le]; congr 1; ring
    have hμp_pos : 0 < ∫ ω, |X ω| ^ p ∂P := lt_of_lt_of_le (Real.rpow_pos_of_pos hvar _) hlyap
    have hc_le1 : (σ ^ p / ∫ ω, |X ω| ^ p ∂P) ^ (2 / p) ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ (by positivity)
      rw [div_le_one hμp_pos, hσp]; exact hlyap
    -- Apply MVT to `m ↦ m ^ ((p - 2) / p)` on `[n - 1, n]`: derivative `((p - 2)/p) m^{-2/p} ≤ 1`
    have hmvt : (n : ℝ) ^ ((p - 2) / p) - ((n - 1 : ℕ) : ℝ) ^ ((p - 2) / p) ≤ 1 := by
      set α : ℝ := (p - 2) / p
      have hα_pos : 0 < α := by dsimp only [α]; positivity
      have hα_le1 : α ≤ 1 := by dsimp only [α]; rw [div_le_one (by linarith)]; linarith
      have hdiff : ∀ x ∈ Set.Ioo ((n - 1 : ℕ) : ℝ) (n : ℝ),
          HasDerivAt (fun m : ℝ ↦ m ^ α) (α * x ^ (α - 1)) x := fun x hx ↦
        Real.hasDerivAt_rpow_const (Or.inl (hn1_pos.trans hx.1).ne')
      have hcont : ContinuousOn (fun m : ℝ ↦ m ^ α) (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) :=
        fun x hx ↦ (Real.continuousAt_rpow_const x α
          (Or.inl (hn1_pos.trans_le hx.1).ne')).continuousWithinAt
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun m : ℝ ↦ m ^ α)
        (fun x ↦ α * x ^ (α - 1)) (by linarith : ((n - 1 : ℕ) : ℝ) < (n : ℝ)) hcont hdiff
      have hc_ge1 : (1 : ℝ) ≤ c := by
        have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
        exact this.trans hc.1.le
      have hderiv_le1 : α * c ^ (α - 1) ≤ 1 := by
        have hcp : c ^ (α - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc_ge1 (by linarith)
        nlinarith
      rw [hn1_cast, show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, div_one] at hceq
      rw [hn1_cast]
      linarith
    have hβ_formula : ∀ (m : ℕ), 1 ≤ m →
        (lyapunovRatio P X m p) ^ (-(2 / p)) =
          (σ ^ p / ∫ ω, |X ω| ^ p ∂P) ^ (2 / p) * (m : ℝ) ^ ((p - 2) / p) := fun m hm ↦ by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hβm_nn : 0 ≤ (∫ ω, |X ω| ^ p ∂P) / ((m : ℝ) ^ ((p - 2) / 2) * σ ^ p) := by positivity
      rw [lyapunovRatio_def, Real.rpow_neg hβm_nn, ← Real.inv_rpow hβm_nn,
        inv_div, show ((m : ℝ) ^ ((p - 2) / 2) * σ ^ p) / ∫ ω, |X ω| ^ p ∂P =
          (σ ^ p / ∫ ω, |X ω| ^ p ∂P) * (m : ℝ) ^ ((p - 2) / 2) by ring,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hm_pos.le _),
        ← Real.rpow_mul hm_pos.le]
      congr 2; field_simp [(by linarith : p ≠ 0)]
    have hdiff_β : (lyapunovRatio P X n p) ^ (-(2 / p)) -
        (lyapunovRatio P X (n - 1) p) ^ (-(2 / p)) ≤ 1 := by
      rw [hβ_formula n hn, hβ_formula (n - 1) (by omega), ← mul_sub]
      have hsub_nn : 0 ≤ (n : ℝ) ^ ((p - 2) / p) - ((n - 1 : ℕ) : ℝ) ^ ((p - 2) / p) := by
        have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by linarith
        exact sub_nonneg.mpr (Real.rpow_le_rpow hn1_pos.le this (by positivity))
      calc (σ ^ p / ∫ ω, |X ω| ^ p ∂P) ^ (2 / p) *
            ((n : ℝ) ^ ((p - 2) / p) - ((n - 1 : ℕ) : ℝ) ^ ((p - 2) / p))
          ≤ 1 * 1 := mul_le_mul hc_le1 hmvt hsub_nn zero_le_one
        _ = 1 := one_mul 1
    have ht2_le : t ^ 2 ≤ (lyapunovRatio P X n p) ^ (-(2 / p)) := by
      have hβ_pos : 0 < lyapunovRatio P X n p := by
        rw [lyapunovRatio_def]
        exact div_pos hμp_pos
          (mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hσ_pos _))
      calc t ^ 2 ≤ ((lyapunovRatio P X n p) ^ (-(1 / p))) ^ 2 :=
            pow_le_pow_left₀ ht_pos.le ht_le 2
        _ = (lyapunovRatio P X n p) ^ (-(2 / p)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]
            congr 1; ring
    have hy2_le : y ^ 2 ≤ (lyapunovRatio P X (n - 1) p) ^ (-(2 / p)) := by
      rw [hy_sq]; linarith
    have hβ1_pos : 0 < lyapunovRatio P X (n - 1) p := by
      rw [lyapunovRatio_def]
      exact div_pos hμp_pos
        (mul_pos (Real.rpow_pos_of_pos hn1_pos _) (Real.rpow_pos_of_pos hσ_pos _))
    have hsq_eq : ((lyapunovRatio P X (n - 1) p) ^ (-(1 / p))) ^ 2 =
        (lyapunovRatio P X (n - 1) p) ^ (-(2 / p)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hβ1_pos.le]; congr 1; ring
    rw [← hsq_eq] at hy2_le
    nlinarith [Real.rpow_nonneg hβ1_pos.le (-(1 / p)), hy_pos]

/-- **Large-jump self-normalized maximal bound** (`eq:badlarge`).

There exists an absolute constant `C > 0` such that under the hypotheses of
`exists_coarse_selfNorm_walkPrefixMax_le` and any `H : ℝ`,
`P.real {ω | t * selfNormScale X n ω ≤ walkPrefixMax X n ω ∧ ∃ j ∈ Finset.range n, H < |X j ω|}`
is at most `C * n * P.real {ω | H < |X 0 ω|} * gaussianQ t`. -/
theorem exists_largeJump_selfNorm_walkPrefixMax_le :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → ℝ} {n : ℕ} {t H : ℝ},
      1 ≤ n →
      0 < t →
      (∀ i, Measurable (X i)) →
      iIndepFun X P →
      (∀ i, IdentDistrib (X i) (X 0) P P) →
      Integrable (fun ω ↦ (X 0 ω) ^ 2) P →
      ∫ ω, X 0 ω ∂P = 0 →
      0 < ∫ ω, (X 0 ω) ^ 2 ∂P →
      (selfNormTruncScale P (X 0) n t ≤ 1 / 16 ∨
        (∃ p ∈ Set.Ioc (2 : ℝ) 3, Integrable (fun ω ↦ |X 0 ω| ^ p) P ∧
          t ≤ (lyapunovRatio P (X 0) n p) ^ (-(1 / p)))) →
      P.real {ω | t * selfNormScale X n ω ≤ walkPrefixMax X n ω ∧
        ∃ j ∈ Finset.range n, H < |X j ω|} ≤
        C * (n : ℝ) * P.real {ω | H < |X 0 ω|} * gaussianQ t := by
  obtain ⟨C0, hC0_pos, hC0⟩ := exists_coarse_selfNorm_walkPrefixMax_le
  let C : ℝ := max (gaussianQ 2)⁻¹ (C0 * 24 * Real.exp (1 / 2))
  have hQ2_pos : 0 < gaussianQ 2 := gaussianQ_pos 2
  have hC_pos : 0 < C := lt_of_lt_of_le (inv_pos.mpr hQ2_pos) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro Ω _ P _ X n t H hn ht hmeas hind hident hX2 hmean0 hvar hcomp
  have hprob_eq : ∀ j : ℕ, P.real {ω | H < |X j ω|} = P.real {ω | H < |X 0 ω|} := fun j ↦ by
    have hset : MeasurableSet {u : ℝ | H < |u|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    change P.real (X j ⁻¹' {u : ℝ | H < |u|}) = P.real (X 0 ⁻¹' {u : ℝ | H < |u|})
    rw [← map_measureReal_apply (hmeas j) hset,
      ← map_measureReal_apply (hmeas 0) hset, (hident j).map_eq]
  -- Case 1: `0 < t < 2`
  by_cases ht2 : t < 2
  · have hsub : {ω | t * selfNormScale X n ω ≤ walkPrefixMax X n ω ∧
        ∃ j ∈ Finset.range n, H < |X j ω|} ⊆ ⋃ j ∈ Finset.range n, {ω | H < |X j ω|} := by
      intro ω ⟨_, j, hj, hHj⟩
      exact Set.mem_iUnion₂.mpr ⟨j, hj, hHj⟩
    have h1 : P.real {ω | t * selfNormScale X n ω ≤ walkPrefixMax X n ω ∧
        ∃ j ∈ Finset.range n, H < |X j ω|} ≤ (n : ℝ) * P.real {ω | H < |X 0 ω|} :=
      (measureReal_mono hsub (measure_ne_top P _)).trans <|
        (measureReal_biUnion_finset_le (Finset.range n) _).trans_eq (by
          simp [hprob_eq, Finset.sum_const, nsmul_eq_mul])
    have h2 : (1 : ℝ) ≤ (gaussianQ 2)⁻¹ * gaussianQ t := by
      rw [inv_mul_eq_div, one_le_div hQ2_pos]
      exact antitone_gaussianQ ht2.le
    calc P.real {ω | t * selfNormScale X n ω ≤ walkPrefixMax X n ω ∧
          ∃ j ∈ Finset.range n, H < |X j ω|}
        ≤ (n : ℝ) * P.real {ω | H < |X 0 ω|} * 1 := by linarith
      _ ≤ (n : ℝ) * P.real {ω | H < |X 0 ω|} * ((gaussianQ 2)⁻¹ * gaussianQ t) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg)
      _ = (gaussianQ 2)⁻¹ * (n : ℝ) * P.real {ω | H < |X 0 ω|} * gaussianQ t := by ring
      _ ≤ C * (n : ℝ) * P.real {ω | H < |X 0 ω|} * gaussianQ t := by
          have := gaussianQ_nonneg t
          gcongr
          exact le_max_left _ _
  -- Case 2: `2 ≤ t`
  push Not at ht2
  obtain ⟨hn2, hcomp1⟩ := comparison_step_down hn ht2 (hmeas 0).aemeasurable hX2 hvar hcomp
  set y : ℝ := Real.sqrt (t ^ 2 - 1)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by nlinarith)
  have hy_sq : y ^ 2 = t ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hy_ge_half : t / 2 ≤ y := by
    rw [Real.le_sqrt (by positivity) (by nlinarith)]; nlinarith
  have hQy_le : gaussianQ y ≤ 24 * Real.exp (1 / 2) * gaussianQ t := by
    have hrat := gaussianQ_le_ratio_mul_gaussianQ hy_pos.le ht.le
    have hdiff : (t ^ 2 - y ^ 2) / 2 = 1 / 2 := by rw [hy_sq]; ring
    have hfac : (1 + t) / (1 + y) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [hdiff] at hrat
    calc gaussianQ y ≤ 12 * ((1 + t) / (1 + y)) * Real.exp (1 / 2) * gaussianQ t := hrat
      _ ≤ 12 * 2 * Real.exp (1 / 2) * gaussianQ t := by
          have := gaussianQ_nonneg t; gcongr
      _ = 24 * Real.exp (1 / 2) * gaussianQ t := by ring
  -- Union bound over `j ∈ Finset.range n`
  have hsub : {ω | t * selfNormScale X n ω ≤ walkPrefixMax X n ω ∧
      ∃ j ∈ Finset.range n, H < |X j ω|} ⊆
      ⋃ j ∈ Finset.range n,
        {ω | t * selfNormScale X n ω ≤ walkPrefixMax X n ω ∧ H < |X j ω|} := by
    intro ω ⟨h1, j, hj, h2⟩
    exact Set.mem_iUnion₂.mpr ⟨j, hj, h1, h2⟩
  refine (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_biUnion_finset_le (Finset.range n) _).trans ?_)
  have hterm : ∀ j ∈ Finset.range n,
      P.real {ω | t * selfNormScale X n ω ≤ walkPrefixMax X n ω ∧ H < |X j ω|} ≤
        C0 * 24 * Real.exp (1 / 2) * P.real {ω | H < |X 0 ω|} * gaussianQ t := by
    intro j hj
    have hj_lt : j < n := Finset.mem_range.mp hj
    -- Define the shifted sequence `X' r = X (if r < j then r else r + 1)` omitting index `j`
    let idx : ℕ → ℕ := fun r ↦ if r < j then r else r + 1
    have hidx_inj : Function.Injective idx := by
      intro r1 r2 h
      dsimp only [idx] at h
      split_ifs at h with h1 h2 h2 <;> omega
    have hidx_ne : ∀ r, idx r ≠ j := fun r ↦ by dsimp only [idx]; split_ifs <;> omega
    let X' : ℕ → Ω → ℝ := fun r ω ↦ X (idx r) ω
    have hX'_meas : ∀ r, Measurable (X' r) := fun r ↦ hmeas (idx r)
    have hX'_ind : iIndepFun X' P := hind.precomp hidx_inj
    have hX'_ident : ∀ r, IdentDistrib (X' r) (X' 0) P P := fun r ↦
      (hident (idx r)).trans (hident (idx 0)).symm
    have hX'0_ident : IdentDistrib (X' 0) (X 0) P P := hident (idx 0)
    -- Apply `finPartialSumMax_delete_le` with `I = {⟨j, hj_lt⟩}`
    have hdel_sub : {ω | t * selfNormScale X n ω ≤ walkPrefixMax X n ω ∧ H < |X j ω|} ⊆
        {ω | H < |X j ω|} ∩ {ω | y * selfNormScale X' (n - 1) ω ≤ walkPrefixMax X' (n - 1) ω} := by
      intro ω ⟨hcross, hHj⟩
      refine ⟨hHj, ?_⟩
      let x : Fin n → ℝ := fun i ↦ X i.val ω
      let I : Finset (Fin n) := {⟨j, hj_lt⟩}
      have hI_card : I.card = 1 := Finset.card_singleton _
      have hI_lt : I.card < n := by rw [hI_card]; omega
      have hI_le : (I.card : ℝ) ≤ t ^ 2 := calc
        (I.card : ℝ) = 1 := by rw [hI_card]; norm_num
        _ ≤ t ^ 2 := by nlinarith only [ht2]
      have hcross_fin : t * finSelfNormScale x ≤ finPartialSumMax x := by
        rw [finSelfNormScale_def]
        have hVeq : ∑ i : Fin n, (x i) ^ 2 = selfNormSqSum X n ω := by
          rw [selfNormSqSum_def]; exact Fin.sum_univ_eq_sum_range (fun i ↦ (X i ω) ^ 2) n
        rw [hVeq, ← selfNormScale_def, le_finPartialSumMax_iff hn]
        obtain ⟨r, hr, hsum_ge⟩ := (le_walkPrefixMax_iff X hn ω _).mp hcross
        refine ⟨r, hr, ?_⟩
        have hS : ∑ i : Fin n with i.val < r, x i = walkSum X r ω := by
          rw [walkSum_def]
          have hr_le : r ≤ n := (Finset.mem_Icc.mp hr).2
          let emb : Fin r ↪ Fin n := Fin.castLEEmb hr_le
          have himg : Finset.univ.map emb = Finset.univ.filter (fun i : Fin n ↦ i.val < r) := by
            ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter,
              emb, Fin.castLEEmb_apply]
            exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩⟩
          rw [← himg, Finset.sum_map]
          exact Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) r
        rwa [hS]
      have hdel := finPartialSumMax_delete_le x ht.le hI_lt hI_le hcross_fin
      -- Identify `(Finset.univ \ I).orderEmbOfFin` with `r ↦ ⟨idx r, _⟩`
      let hcard : (Finset.univ \ I).card = n - I.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      let e : Fin (n - I.card) ↪o Fin n := (Finset.univ \ I).orderEmbOfFin hcard
      have hcard1 : n - I.card = n - 1 := by rw [hI_card]
      have he_eq : ∀ r : Fin (n - I.card), (e r).val = idx r.val := by
        let f : Fin (n - I.card) ↪o Fin n :=
          OrderEmbedding.ofStrictMono
            (fun r ↦ ⟨idx r.val, by
              have hr : r.val < n - 1 := by rw [← hcard1]; exact r.isLt
              dsimp only [idx]; split_ifs <;> omega⟩)
            (fun r1 r2 hr ↦ by
              change idx r1.val < idx r2.val
              dsimp only [idx]; split_ifs <;> omega)
        have hrange : Set.range f = ↑(Finset.univ \ I) := by
          ext i
          simp only [Set.mem_range, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
            I, Finset.mem_singleton]
          constructor
          · rintro ⟨r, rfl⟩ heq
            exact hidx_ne r.val (congrArg Fin.val heq)
          · intro hne
            have hval_ne : i.val ≠ j := fun hv ↦ hne (Fin.ext hv)
            have hi_lt : i.val < n := i.isLt
            by_cases hlt : i.val < j
            · have hr_lt : i.val < n - I.card := by rw [hcard1]; omega
              refine ⟨⟨i.val, hr_lt⟩, Fin.ext ?_⟩
              change idx i.val = i.val
              dsimp only [idx]; split_ifs; rfl
            · have hr_lt : i.val - 1 < n - I.card := by rw [hcard1]; omega
              refine ⟨⟨i.val - 1, hr_lt⟩, Fin.ext ?_⟩
              change idx (i.val - 1) = i.val
              dsimp only [idx]; split_ifs <;> omega
        have hfe : f = e :=
          OrderEmbedding.eq_of_range_eq (hrange.trans (Finset.range_orderEmbOfFin _ hcard).symm)
        intro r
        exact congrArg (fun g : Fin (n - I.card) ↪o Fin n ↦ (g r).val) hfe.symm
      have hV_eq : selfNormScale X' (n - 1) ω = finSelfNormScale (x ∘ e) := by
        rw [selfNormScale_def, finSelfNormScale_def, selfNormSqSum_def]
        congr 1
        rw [← hcard1, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ ↦ by
          dsimp only [X', Function.comp, x]
          rw [he_eq r]
      have hM_eq : walkPrefixMax X' (n - 1) ω = finPartialSumMax (x ∘ e) := by
        have h1 : 1 ≤ n - 1 := by omega
        refine le_antisymm ?_ ?_
        · rw [walkPrefixMax_le_iff X' h1]
          intro m hm
          rw [le_finPartialSumMax_iff (by omega)]
          refine ⟨m, by rw [hcard1]; exact hm, ?_⟩
          rw [walkSum_def]
          have hm_le : m ≤ n - I.card := by have := (Finset.mem_Icc.mp hm).2; omega
          let emb : Fin m ↪ Fin (n - I.card) := Fin.castLEEmb hm_le
          have himg : Finset.univ.map emb =
              Finset.univ.filter (fun r : Fin (n - I.card) ↦ r.val < m) := by
            ext r; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter,
              emb, Fin.castLEEmb_apply]
            exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hr ↦ ⟨⟨r.val, hr⟩, rfl⟩⟩
          rw [← himg, Finset.sum_map, ← Fin.sum_univ_eq_sum_range]
          exact le_of_eq (Finset.sum_congr rfl fun r _ ↦ by
            dsimp only [X', Function.comp, x]
            rw [he_eq (emb r)]
            rfl)
        · rw [le_walkPrefixMax_iff X' h1]
          obtain ⟨m, hm, hge⟩ := (le_finPartialSumMax_iff (by omega) (x ∘ e) _).mp le_rfl
          refine ⟨m, by rw [← hcard1]; exact hm, ?_⟩
          rw [walkSum_def]
          have hm_le : m ≤ n - I.card := (Finset.mem_Icc.mp hm).2
          let emb : Fin m ↪ Fin (n - I.card) := Fin.castLEEmb hm_le
          have himg : Finset.univ.map emb =
              Finset.univ.filter (fun r : Fin (n - I.card) ↦ r.val < m) := by
            ext r; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter,
              emb, Fin.castLEEmb_apply]
            exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hr ↦ ⟨⟨r.val, hr⟩, rfl⟩⟩
          have heq : ∑ r ∈ Finset.range m, X' r ω =
              ∑ r : Fin (n - I.card) with r.val < m, (x ∘ e) r := by
            rw [← himg, Finset.sum_map, ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun r _ ↦ by
              dsimp only [X', Function.comp, x]
              rw [he_eq (emb r)]
              rfl
          rw [heq]; exact hge
      change y * selfNormScale X' (n - 1) ω ≤ walkPrefixMax X' (n - 1) ω
      rw [hV_eq, hM_eq]
      have hy_eq : Real.sqrt (t ^ 2 - (I.card : ℝ)) = y := by
        rw [hI_card]; norm_num; rfl
      rwa [hy_eq] at hdel
    -- Independence between `X j` and the `(n - 1)` coordinates `(X' r)_{r < n - 1}`
    have hind_j : IndepFun (X j) (fun ω (r : Fin (n - 1)) ↦ X' r.val ω) P := by
      let S_rem : Finset ℕ := (Finset.range (n - 1)).image idx
      have hdisj : Disjoint ({j} : Finset ℕ) S_rem := by
        rw [Finset.disjoint_singleton_left]
        intro hmem
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
        exact hidx_ne r hr
      have h1 := hind.indepFun_finset ({j} : Finset ℕ) S_rem hdisj hmeas
      let g1 : (↥({j} : Finset ℕ) → ℝ) → ℝ := fun v ↦ v ⟨j, Finset.mem_singleton_self j⟩
      let g2 : (↥S_rem → ℝ) → (Fin (n - 1) → ℝ) := fun v r ↦
        v ⟨idx r.val, Finset.mem_image.mpr ⟨r.val, Finset.mem_range.mpr r.isLt, rfl⟩⟩
      have hg1 : Measurable g1 := measurable_pi_apply _
      have hg2 : Measurable g2 := Measurable.of_eval fun r ↦ measurable_pi_apply _
      exact h1.comp hg1 hg2
    -- Express the retained event as a preimage of `(fun ω (r : Fin (n - 1)) ↦ X' r.val ω)`
    let B_rem : Set (Fin (n - 1) → ℝ) := {w | y * finSelfNormScale w ≤ finPartialSumMax w}
    have hB_rem_meas : MeasurableSet B_rem := by
      have hV_m : Measurable (finSelfNormScale (n := n - 1)) := by
        have : finSelfNormScale (n := n - 1) =
            fun w ↦ Real.sqrt (∑ r : Fin (n - 1), (w r) ^ 2) := by
          ext w; exact finSelfNormScale_def w
        rw [this]
        exact Real.continuous_sqrt.measurable.comp
          (Finset.measurable_sum _ fun r _ ↦ (measurable_pi_apply r).pow_const 2)
      have hM_m : Measurable (finPartialSumMax (n := n - 1)) :=
        measurable_finPartialSumMax (by omega)
      exact measurableSet_le (measurable_const.mul hV_m) hM_m
    have hpre_rem : {ω | y * selfNormScale X' (n - 1) ω ≤ walkPrefixMax X' (n - 1) ω} =
        (fun ω (r : Fin (n - 1)) ↦ X' r.val ω) ⁻¹' B_rem := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, B_rem]
      have hVeq : finSelfNormScale (fun r : Fin (n - 1) ↦ X' r.val ω) =
          selfNormScale X' (n - 1) ω := by
        rw [finSelfNormScale_def, selfNormScale_def, selfNormSqSum_def]
        congr 1; exact Fin.sum_univ_eq_sum_range (fun r ↦ (X' r ω) ^ 2) (n - 1)
      rw [hVeq, le_finPartialSumMax_iff (by omega), le_walkPrefixMax_iff X' (by omega)]
      refine exists_congr fun m ↦ and_congr_right fun hm ↦ ?_
      have hS : ∑ r : Fin (n - 1) with r.val < m, X' r.val ω = walkSum X' m ω := by
        rw [walkSum_def]
        have hm_le : m ≤ n - 1 := (Finset.mem_Icc.mp hm).2
        let emb : Fin m ↪ Fin (n - 1) := Fin.castLEEmb hm_le
        have himg : Finset.univ.map emb = Finset.univ.filter (fun r : Fin (n - 1) ↦ r.val < m) := by
          ext r; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter,
            emb, Fin.castLEEmb_apply]
          exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hr ↦ ⟨⟨r.val, hr⟩, rfl⟩⟩
        rw [← himg, Finset.sum_map]
        exact Fin.sum_univ_eq_sum_range (fun r ↦ X' r ω) m
      rw [hS]
    have hAj_meas : MeasurableSet {u : ℝ | H < |u|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hind_mul : P.real ({ω | H < |X j ω|} ∩
        {ω | y * selfNormScale X' (n - 1) ω ≤ walkPrefixMax X' (n - 1) ω}) =
        P.real {ω | H < |X j ω|} *
          P.real {ω | y * selfNormScale X' (n - 1) ω ≤ walkPrefixMax X' (n - 1) ω} := by
      rw [hpre_rem]
      change P.real (X j ⁻¹' {u : ℝ | H < |u|} ∩
          (fun ω (r : Fin (n - 1)) ↦ X' r.val ω) ⁻¹' B_rem) =
        P.real (X j ⁻¹' {u : ℝ | H < |u|}) *
          P.real ((fun ω (r : Fin (n - 1)) ↦ X' r.val ω) ⁻¹' B_rem)
      rw [Measure.real, Measure.real, Measure.real,
        hind_j.measure_inter_preimage_eq_mul _ _ hAj_meas hB_rem_meas, ENNReal.toReal_mul]
    -- Transfer `hX2`, `hmean0`, `hvar`, `hcomp1` from `X 0` to `X' 0` via `IdentDistrib`
    have hX'2 : Integrable (fun ω ↦ (X' 0 ω) ^ 2) P :=
      (hX'0_ident.comp (continuous_pow 2).measurable).integrable_iff.mpr hX2
    have hX'mean0 : ∫ ω, X' 0 ω ∂P = 0 := by rw [hX'0_ident.integral_eq, hmean0]
    have hX'var_eq : ∫ ω, (X' 0 ω) ^ 2 ∂P = ∫ ω, (X 0 ω) ^ 2 ∂P :=
      (hX'0_ident.comp (continuous_pow 2).measurable).integral_eq
    have hX'var : 0 < ∫ ω, (X' 0 ω) ^ 2 ∂P := by rw [hX'var_eq]; exact hvar
    have hX'comp : selfNormTruncScale P (X' 0) (n - 1) y ≤ 1 / 16 ∨
        (∃ p ∈ Set.Ioc (2 : ℝ) 3, Integrable (fun ω ↦ |X' 0 ω| ^ p) P ∧
          y ≤ (lyapunovRatio P (X' 0) (n - 1) p) ^ (-(1 / p))) := by
      rcases hcomp1 with hR1 | ⟨p, hp, hXp, hy_le⟩
      · left
        have hReq :
            selfNormTruncScale P (X' 0) (n - 1) y = selfNormTruncScale P (X 0) (n - 1) y := by
          rw [selfNormTruncScale_def, selfNormTruncScale_def, hX'var_eq]
          congr 1
          let c : ℝ := (1 + y) /
            (Real.sqrt (∫ ω', (X 0 ω') ^ 2 ∂P) * Real.sqrt ((n - 1 : ℕ) : ℝ))
          let g : ℝ → ℝ := fun u ↦ selfNormTruncKernel (c * u)
          have hg_meas : Measurable g :=
            continuous_selfNormTruncKernel.measurable.comp (measurable_const.mul measurable_id)
          have h1 : (fun ω ↦ selfNormTruncKernel ((1 + y) * X' 0 ω /
              (Real.sqrt (∫ ω', (X 0 ω') ^ 2 ∂P) * Real.sqrt ((n - 1 : ℕ) : ℝ)))) = g ∘ X' 0 := by
            ext ω; dsimp only [g, c, Function.comp_apply]; congr 1; ring
          have h2 : (fun ω ↦ selfNormTruncKernel ((1 + y) * X 0 ω /
              (Real.sqrt (∫ ω', (X 0 ω') ^ 2 ∂P) * Real.sqrt ((n - 1 : ℕ) : ℝ)))) = g ∘ X 0 := by
            ext ω; dsimp only [g, c, Function.comp_apply]; congr 1; ring
          rw [h1, h2]
          exact (hX'0_ident.comp hg_meas).integral_eq
        rwa [hReq]
      · right
        refine ⟨p, hp, ?_, ?_⟩
        · exact (hX'0_ident.comp (continuous_abs.measurable.pow_const p)).integrable_iff.mpr hXp
        · have hX'p_eq : ∫ ω, |X' 0 ω| ^ p ∂P = ∫ ω, |X 0 ω| ^ p ∂P :=
            (hX'0_ident.comp (continuous_abs.measurable.pow_const p)).integral_eq
          have hβeq : lyapunovRatio P (X' 0) (n - 1) p = lyapunovRatio P (X 0) (n - 1) p := by
            rw [lyapunovRatio_def, lyapunovRatio_def, hX'var_eq, hX'p_eq]
          rwa [hβeq]
    have hcoarse' := hC0 (by omega : 1 ≤ n - 1) hy_pos hX'_meas hX'_ind hX'_ident
      hX'2 hX'mean0 hX'var hX'comp
    calc P.real {ω | t * selfNormScale X n ω ≤ walkPrefixMax X n ω ∧ H < |X j ω|}
        ≤ P.real ({ω | H < |X j ω|} ∩
            {ω | y * selfNormScale X' (n - 1) ω ≤ walkPrefixMax X' (n - 1) ω}) :=
          measureReal_mono hdel_sub
      _ = P.real {ω | H < |X 0 ω|} *
            P.real {ω | y * selfNormScale X' (n - 1) ω ≤ walkPrefixMax X' (n - 1) ω} := by
          rw [hind_mul, hprob_eq j]
      _ ≤ P.real {ω | H < |X 0 ω|} * (C0 * gaussianQ y) :=
          mul_le_mul_of_nonneg_left hcoarse' measureReal_nonneg
      _ ≤ P.real {ω | H < |X 0 ω|} * (C0 * (24 * Real.exp (1 / 2) * gaussianQ t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQy_le hC0_pos.le) measureReal_nonneg
      _ = C0 * 24 * Real.exp (1 / 2) * P.real {ω | H < |X 0 ω|} * gaussianQ t := by ring
  calc ∑ j ∈ Finset.range n,
        P.real {ω | t * selfNormScale X n ω ≤ walkPrefixMax X n ω ∧ H < |X j ω|}
      ≤ ∑ _j ∈ Finset.range n,
          C0 * 24 * Real.exp (1 / 2) * P.real {ω | H < |X 0 ω|} * gaussianQ t :=
        Finset.sum_le_sum hterm
    _ = (C0 * 24 * Real.exp (1 / 2)) * (n : ℝ) * P.real {ω | H < |X 0 ω|} * gaussianQ t := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ C * (n : ℝ) * P.real {ω | H < |X 0 ω|} * gaussianQ t := by
        have := gaussianQ_nonneg t
        gcongr
        exact le_max_right _ _

end LargeJump

/-! ### 3. Zero-atom bound (`eq:zeroatom`) -/

section ZeroAtom

/-- **Zero-atom bound for the self-normalizing scale** (`eq:zeroatom`).

There exists an absolute constant `C > 0` such that for any probability space `(Ω, P)`, i.i.d.
real random variables `X` with `0 < ∫ X 0 ^ 2`, `1 ≤ n`, and `0 ≤ t` with
`selfNormTruncScale P (X 0) n t ≤ 1 / 16`,
`P.real {ω | selfNormScale X n ω = 0} ≤ C * selfNormTruncScale P (X 0) n t * gaussianQ t`. -/
theorem exists_zeroAtom_selfNormScale_le :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → ℝ} {n : ℕ} {t : ℝ},
      1 ≤ n →
      0 ≤ t →
      (∀ i, Measurable (X i)) →
      iIndepFun X P →
      (∀ i, IdentDistrib (X i) (X 0) P P) →
      Integrable (fun ω ↦ (X 0 ω) ^ 2) P →
      0 < ∫ ω, (X 0 ω) ^ 2 ∂P →
      selfNormTruncScale P (X 0) n t ≤ 1 / 16 →
      P.real {ω | selfNormScale X n ω = 0} ≤
        C * selfNormTruncScale P (X 0) n t * gaussianQ t := by
  refine ⟨24, by norm_num, ?_⟩
  intro Ω _ P _ X n t hn ht hmeas hind hident hX2 hvar hR
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set σ : ℝ := Real.sqrt (∫ ω, (X 0 ω) ^ 2 ∂P)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  set d : ℝ := σ * Real.sqrt n
  have hd_pos : 0 < d := mul_pos hσ_pos (Real.sqrt_pos.mpr hn_pos)
  set r : ℝ := selfNormTruncScale P (X 0) n t
  have hr_pos : 0 < r := selfNormTruncScale_pos (hmeas 0).aemeasurable hX2 hvar hn ht
  set a : ℝ := 1 + t
  have ha_ge1 : 1 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  -- Express `{selfNormScale X n = 0}` as `⋂ j ∈ Finset.range n, {X j = 0}`
  set q0 : ℝ := P.real {ω | X 0 ω ≠ 0}
  have hzero_eq : {ω | selfNormScale X n ω = 0} =
      ⋂ i : Fin n, {ω | X i.val ω = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [selfNormScale_def, selfNormSqSum_def, Real.sqrt_eq_zero']
    constructor
    · intro hle i
      have hge := Finset.sum_nonneg (s := Finset.range n) fun j _ ↦ sq_nonneg (X j ω)
      have hsum0 : ∑ j ∈ Finset.range n, (X j ω) ^ 2 = 0 := le_antisymm hle hge
      have hsq0 : (X i.val ω) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (X j ω)).mp hsum0 i.val
          (Finset.mem_range.mpr i.isLt)
      exact sq_eq_zero_iff.mp hsq0
    · intro hall
      have : ∑ j ∈ Finset.range n, (X j ω) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hall ⟨j, Finset.mem_range.mp hj⟩]; ring
      linarith only [this]
  have hprob_zero : P.real {ω | selfNormScale X n ω = 0} = (1 - q0) ^ n := by
    rw [hzero_eq]
    have hind_fin : iIndepFun (fun (i : Fin n) ω ↦ X i.val ω) P :=
      hind.precomp Fin.val_injective
    have hsets : ∀ i ∈ (Finset.univ : Finset (Fin n)), MeasurableSet ({0} : Set ℝ) :=
      fun _ _ ↦ measurableSet_singleton 0
    have hprod := hind_fin.measure_inter_preimage_eq_mul Finset.univ hsets
    have hpre_eq : (⋂ i ∈ (Finset.univ : Finset (Fin n)), (fun ω ↦ X i.val ω) ⁻¹' ({0} : Set ℝ)) =
        ⋂ i : Fin n, {ω | X i.val ω = 0} := by ext ω; simp
    have hmeas_zero : MeasurableSet {ω | X 0 ω = 0} :=
      (measurableSet_singleton 0).preimage (hmeas 0)
    have hsingle : ∀ i : Fin n,
        P.real ((fun ω ↦ X i.val ω) ⁻¹' ({0} : Set ℝ)) = 1 - q0 := fun i ↦ by
      have h1 : P.real ((fun ω ↦ X i.val ω) ⁻¹' ({0} : Set ℝ)) = P.real {ω | X 0 ω = 0} := by
        rw [← map_measureReal_apply (hmeas i.val) (measurableSet_singleton 0),
          (hident i.val).map_eq,
          map_measureReal_apply (hmeas 0) (measurableSet_singleton 0)]
        rfl
      rw [h1]
      have hcompl : {ω | X 0 ω = 0} = {ω | X 0 ω ≠ 0}ᶜ := by ext ω; simp
      rw [hcompl, probReal_compl_eq_one_sub (by
        have : {ω | X 0 ω ≠ 0} = {ω | X 0 ω = 0}ᶜ := by ext ω; simp
        rw [this]; exact hmeas_zero.compl)]
    have hsingle' : ∀ i : Fin n,
        (P ((fun ω ↦ X i.val ω) ⁻¹' ({0} : Set ℝ))).toReal = 1 - q0 := hsingle
    rw [← hpre_eq, Measure.real, hprod, ENNReal.toReal_prod]
    simp_rw [hsingle', Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprob_exp : P.real {ω | selfNormScale X n ω = 0} ≤ Real.exp (-(n : ℝ) * q0) := by
    rw [hprob_zero]
    have h1 : 1 - q0 ≤ Real.exp (-q0) := by linarith [Real.add_one_le_exp (-q0)]
    have hnn : 0 ≤ 1 - q0 := sub_nonneg.mpr measureReal_le_one
    calc (1 - q0) ^ n ≤ (Real.exp (-q0)) ^ n := pow_le_pow_left₀ hnn h1 n
      _ = Real.exp (-(n : ℝ) * q0) := by rw [← Real.exp_nat_mul]; congr 1; ring
  -- Lower bound `n * q0 ≥ (15/16)^3 * a^6 / r^2 ≥ a^6 / (2 * r^2)` via Young's inequality on `D`
  set thresh : ℝ := d / a
  have hthresh_pos : 0 < thresh := div_pos hd_pos ha_pos
  set D : Set Ω := {ω | |X 0 ω| ≤ thresh}
  have hD_meas : MeasurableSet D :=
    measurableSet_le (continuous_abs.measurable.comp (hmeas 0)) measurable_const
  set I2 : ℝ := ∫ ω in D, (X 0 ω) ^ 2 ∂P
  set I3 : ℝ := ∫ ω in D, |X 0 ω| ^ 3 ∂P
  have hdecomp : r = (a ^ 2 / σ ^ 2) *
      ((∫ ω in {ω | thresh < |X 0 ω|}, (X 0 ω) ^ 2 ∂P) + thresh⁻¹ * I3) := by
    have hd := selfNormTruncScale_eq_truncated_moments (hmeas 0).aemeasurable hX2 hvar hn ht
    dsimp only at hd
    exact hd
  have hI2_ge : (15 / 16 : ℝ) * σ ^ 2 ≤ I2 := by
    have hD_compl : Dᶜ = {ω | thresh < |X 0 ω|} := by ext ω; simp [D]
    have htail_le : ∫ ω in Dᶜ, (X 0 ω) ^ 2 ∂P ≤ r * σ ^ 2 / a ^ 2 := by
      have h1 : (a ^ 2 / σ ^ 2) * ∫ ω in {ω | thresh < |X 0 ω|}, (X 0 ω) ^ 2 ∂P ≤ r := by
        have h3_nn : 0 ≤ thresh⁻¹ * I3 :=
          mul_nonneg (inv_nonneg.mpr hthresh_pos.le) (integral_nonneg fun ω ↦ by positivity)
        have hmul_le : (a ^ 2 / σ ^ 2) * ∫ ω in {ω | thresh < |X 0 ω|}, (X 0 ω) ^ 2 ∂P ≤
            (a ^ 2 / σ ^ 2) * ((∫ ω in {ω | thresh < |X 0 ω|}, (X 0 ω) ^ 2 ∂P) + thresh⁻¹ * I3) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h3_nn) (by positivity)
        exact hmul_le.trans_eq hdecomp.symm
      rw [hD_compl, le_div_iff₀ (sq_pos_of_pos ha_pos)]
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hσ_pos)] at h1
      linarith only [h1]
    have hsplit : I2 + ∫ ω in Dᶜ, (X 0 ω) ^ 2 ∂P = σ ^ 2 := by
      have h1 := integral_add_compl hD_meas hX2
      have hσ2 : ∫ ω, (X 0 ω) ^ 2 ∂P = σ ^ 2 := (Real.sq_sqrt hvar.le).symm
      linarith only [h1, hσ2]
    have hr_div : r * σ ^ 2 / a ^ 2 ≤ (1 / 16 : ℝ) * σ ^ 2 := by
      have ha2 : 1 ≤ a ^ 2 := by nlinarith only [ha_ge1]
      calc r * σ ^ 2 / a ^ 2 ≤ r * σ ^ 2 / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one ha2
        _ = r * σ ^ 2 := div_one _
        _ ≤ (1 / 16 : ℝ) * σ ^ 2 := mul_le_mul_of_nonneg_right hR (sq_nonneg σ)
    linarith only [htail_le, hsplit, hr_div]
  have hI3_le : I3 ≤ r * σ ^ 3 * Real.sqrt n / a ^ 3 := by
    have h1 : (a ^ 2 / σ ^ 2) * (thresh⁻¹ * I3) ≤ r := by
      have h2_nn : 0 ≤ ∫ ω in {ω | thresh < |X 0 ω|}, (X 0 ω) ^ 2 ∂P :=
        integral_nonneg fun ω ↦ sq_nonneg _
      have hmul_le : (a ^ 2 / σ ^ 2) * (thresh⁻¹ * I3) ≤
          (a ^ 2 / σ ^ 2) * ((∫ ω in {ω | thresh < |X 0 ω|}, (X 0 ω) ^ 2 ∂P) + thresh⁻¹ * I3) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h2_nn) (by positivity)
      exact hmul_le.trans_eq hdecomp.symm
    have hcoeff : (a ^ 2 / σ ^ 2) * thresh⁻¹ = a ^ 3 / (σ ^ 3 * Real.sqrt n) := by
      dsimp only [thresh, d]
      field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne', ha_pos.ne']
    rw [← mul_assoc, hcoeff, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ (by positivity)]
    linarith only [h1]
  -- Hölder / Young inequality: `I2 ^ 3 ≤ q0 * I3 ^ 2` (since `(X 0 ω)^2 = 0` when `X 0 ω = 0`!)
  have hI2_pos : 0 < I2 := lt_of_lt_of_le (by positivity) hI2_ge
  have hI3_pos : 0 < I3 := by
    have hI3_int : Integrable (D.indicator fun ω ↦ |X 0 ω| ^ 3) P := by
      refine Integrable.of_bound
        (((continuous_abs.pow 3).measurable.comp (hmeas 0)).indicator hD_meas).aestronglyMeasurable
        (thresh ^ 3) (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ D
      · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 3
      · rw [Set.indicator_of_notMem hω, norm_zero]; positivity
    by_contra hle
    push Not at hle
    have hI3_zero : I3 = 0 := le_antisymm hle (integral_nonneg fun ω ↦ by positivity)
    have hzero_ae : ∀ᵐ ω ∂P, D.indicator (fun ω ↦ |X 0 ω| ^ 3) ω = 0 := by
      change ∫ ω in D, |X 0 ω| ^ 3 ∂P = 0 at hI3_zero
      rw [← integral_indicator hD_meas] at hI3_zero
      exact (integral_eq_zero_iff_of_nonneg (fun ω ↦ by
        by_cases h : ω ∈ D <;> simp [h]) hI3_int).mp hI3_zero
    have hI2_zero : I2 = 0 := by
      change ∫ ω in D, (X 0 ω) ^ 2 ∂P = 0
      rw [← integral_indicator hD_meas]
      refine integral_eq_zero_of_ae (hzero_ae.mono fun ω hω ↦ ?_)
      by_cases h : ω ∈ D
      · rw [Set.indicator_of_mem h] at hω ⊢
        have habs0 : |X 0 ω| = 0 := eq_zero_of_pow_eq_zero hω
        rw [abs_eq_zero.mp habs0, sq, zero_mul]
        rfl
      · simp [h]
    linarith only [hI2_pos, hI2_zero]
  have hholder : I2 ^ 3 ≤ q0 * I3 ^ 2 := by
    set c : ℝ := I3 / I2
    have hc_pos : 0 < c := div_pos hI3_pos hI2_pos
    have hnz_meas : MeasurableSet {ω | X 0 ω ≠ 0} := by
      have : {ω | X 0 ω ≠ 0} = ((X 0) ⁻¹' ({0} : Set ℝ))ᶜ := by ext ω; simp
      rw [this]
      exact ((measurableSet_singleton 0).preimage (hmeas 0)).compl
    have hyoung : ∀ ω, D.indicator (fun ω ↦ (X 0 ω) ^ 2) ω ≤
        (2 / 3 : ℝ) * c⁻¹ * D.indicator (fun ω ↦ |X 0 ω| ^ 3) ω +
          (1 / 3 : ℝ) * c ^ 2 * ({ω | X 0 ω ≠ 0}).indicator (fun _ ↦ (1 : ℝ)) ω := by
      intro ω
      by_cases hω0 : X 0 ω = 0
      · have h1 : D.indicator (fun ω ↦ (X 0 ω) ^ 2) ω = 0 := by
          by_cases hD : ω ∈ D <;> simp [hD, hω0]
        rw [h1]
        have h2 : 0 ≤ D.indicator (fun ω ↦ |X 0 ω| ^ 3) ω := by
          by_cases hD : ω ∈ D
          · simp [hD]
          · simp [hD]
        have h3 : 0 ≤ ({ω | X 0 ω ≠ 0}).indicator (fun _ ↦ (1 : ℝ)) ω := by
          by_cases hN : X 0 ω ≠ 0 <;> simp [hN]
        positivity
      · have hnz_ind : ({ω | X 0 ω ≠ 0}).indicator (fun _ ↦ (1 : ℝ)) ω = 1 :=
          Set.indicator_of_mem (Set.mem_ofPred.mpr hω0) (fun _ ↦ (1 : ℝ))
        rw [hnz_ind, mul_one]
        by_cases hD : ω ∈ D
        · rw [Set.indicator_of_mem hD, Set.indicator_of_mem hD]
          have h1 : 0 ≤ (|X 0 ω| - c) ^ 2 * (2 * |X 0 ω| + c) := by
            have := abs_nonneg (X 0 ω); positivity
          have h2 : 3 * c * (X 0 ω) ^ 2 ≤ 2 * |X 0 ω| ^ 3 + c ^ 3 := by
            rw [← sq_abs (X 0 ω)]; nlinarith
          have h3 := div_le_div_of_nonneg_right h2 (show (0 : ℝ) ≤ 3 * c by positivity)
          have hlhs : 3 * c * (X 0 ω) ^ 2 / (3 * c) = (X 0 ω) ^ 2 := by
            field_simp [hc_pos.ne']
          have hrhs : (2 * |X 0 ω| ^ 3 + c ^ 3) / (3 * c) =
              (2 / 3 : ℝ) * c⁻¹ * |X 0 ω| ^ 3 + (1 / 3 : ℝ) * c ^ 2 := by
            field_simp [hc_pos.ne']
          linarith only [h3, hlhs, hrhs]
        · rw [Set.indicator_of_notMem hD, Set.indicator_of_notMem hD]; positivity
    have hI3_int : Integrable (D.indicator fun ω ↦ |X 0 ω| ^ 3) P := by
      refine Integrable.of_bound
        (((continuous_abs.pow 3).measurable.comp (hmeas 0)).indicator hD_meas).aestronglyMeasurable
        (thresh ^ 3) (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ D
      · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 3
      · rw [Set.indicator_of_notMem hω, norm_zero]; positivity
    have hnz_int : Integrable (({ω | X 0 ω ≠ 0}).indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator hnz_meas
    have hlhs_eq : ∫ ω, D.indicator (fun ω ↦ (X 0 ω) ^ 2) ω ∂P = I2 :=
      integral_indicator hD_meas
    have hrhs_eq : ∫ ω, ((2 / 3 : ℝ) * c⁻¹ * D.indicator (fun ω ↦ |X 0 ω| ^ 3) ω +
        (1 / 3 : ℝ) * c ^ 2 * ({ω | X 0 ω ≠ 0}).indicator (fun _ ↦ (1 : ℝ)) ω) ∂P =
        (2 / 3 : ℝ) * c⁻¹ * I3 + (1 / 3 : ℝ) * c ^ 2 * q0 := by
      rw [integral_add (hI3_int.const_mul _) (hnz_int.const_mul _),
        integral_const_mul, integral_indicator hD_meas,
        integral_const_mul, integral_indicator_const _ hnz_meas, smul_eq_mul, mul_one]
    have hint : I2 ≤ (2 / 3 : ℝ) * c⁻¹ * I3 + (1 / 3 : ℝ) * c ^ 2 * q0 := by
      rw [← hlhs_eq, ← hrhs_eq]
      exact integral_mono (hX2.indicator hD_meas)
        ((hI3_int.const_mul _).add (hnz_int.const_mul _)) hyoung
    have hc1 : (2 / 3 : ℝ) * c⁻¹ * I3 = (2 / 3 : ℝ) * I2 := by
      dsimp only [c]; field_simp [hI2_pos.ne', hI3_pos.ne']
    have hc2 : (1 / 3 : ℝ) * c ^ 2 * q0 = (1 / 3 : ℝ) * (q0 * I3 ^ 2 / I2 ^ 2) := by
      dsimp only [c]; field_simp [hI2_pos.ne']
    rw [hc1, hc2] at hint
    have hdiv : I2 ≤ q0 * I3 ^ 2 / I2 ^ 2 := by linarith only [hint]
    have hmul := (le_div_iff₀ (sq_pos_of_pos hI2_pos)).mp hdiv
    linarith only [hmul, show I2 * I2 ^ 2 = I2 ^ 3 by ring]
  -- From `I2 ^ 3 ≤ q0 * I3 ^ 2`, derive `n * q0 ≥ a ^ 6 / (2 * r ^ 2)`
  have hnq0_ge : a ^ 6 / (2 * r ^ 2) ≤ (n : ℝ) * q0 := by
    have hnum : (15 / 16 : ℝ) ^ 3 * σ ^ 6 ≤ I2 ^ 3 := by
      calc (15 / 16 : ℝ) ^ 3 * σ ^ 6 = ((15 / 16 : ℝ) * σ ^ 2) ^ 3 := by ring
        _ ≤ I2 ^ 3 := pow_le_pow_left₀ (by positivity) hI2_ge 3
    have hden : I3 ^ 2 ≤ r ^ 2 * σ ^ 6 * (n : ℝ) / a ^ 6 := by
      have hpow2 : I3 ^ 2 ≤ (r * σ ^ 3 * Real.sqrt n / a ^ 3) ^ 2 :=
        pow_le_pow_left₀ hI3_pos.le hI3_le 2
      have hsq_eq : (r * σ ^ 3 * Real.sqrt n / a ^ 3) ^ 2 =
          r ^ 2 * σ ^ 6 * (Real.sqrt n) ^ 2 / a ^ 6 := by
        rw [div_pow]; congr 1 <;> ring
      calc I3 ^ 2 ≤ (r * σ ^ 3 * Real.sqrt n / a ^ 3) ^ 2 := hpow2
        _ = r ^ 2 * σ ^ 6 * (Real.sqrt n) ^ 2 / a ^ 6 := hsq_eq
        _ = r ^ 2 * σ ^ 6 * (n : ℝ) / a ^ 6 := by rw [Real.sq_sqrt hn_pos.le]
    have h1 : (15 / 16 : ℝ) ^ 3 * σ ^ 6 ≤ q0 * (r ^ 2 * σ ^ 6 * (n : ℝ) / a ^ 6) :=
      hnum.trans (hholder.trans (mul_le_mul_of_nonneg_left hden measureReal_nonneg))
    have h2 : (15 / 16 : ℝ) ^ 3 * a ^ 6 / r ^ 2 ≤ (n : ℝ) * q0 := by
      rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
      have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ a ^ 6 / σ ^ 6)
      have hl : (15 / 16 : ℝ) ^ 3 * σ ^ 6 * (a ^ 6 / σ ^ 6) = (15 / 16 : ℝ) ^ 3 * a ^ 6 := by
        field_simp [hσ_pos.ne']
      have hr : q0 * (r ^ 2 * σ ^ 6 * (n : ℝ) / a ^ 6) * (a ^ 6 / σ ^ 6) =
          (n : ℝ) * q0 * r ^ 2 := by
        field_simp [hσ_pos.ne', ha_pos.ne']
      linarith only [h3, hl, hr]
    have hconst : (1 / 2 : ℝ) ≤ (15 / 16 : ℝ) ^ 3 := by norm_num
    calc a ^ 6 / (2 * r ^ 2) = (1 / 2 : ℝ) * (a ^ 6 / r ^ 2) := by ring
      _ ≤ (15 / 16 : ℝ) ^ 3 * (a ^ 6 / r ^ 2) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = (15 / 16 : ℝ) ^ 3 * a ^ 6 / r ^ 2 := by ring
      _ ≤ (n : ℝ) * q0 := h2
  -- Split `exp (-a^6 / (2 r^2)) ≤ exp (-1 / (4 r^2)) * exp (-64 * a^2) ≤ 24 * r * gaussianQ t`
  have hsplit_exp : Real.exp (-(a ^ 6 / (2 * r ^ 2))) ≤
      Real.exp (-(1 / (4 * r ^ 2))) * Real.exp (-64 * a ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ha6_ge1 : 1 ≤ a ^ 6 := one_le_pow₀ ha_ge1
    have ha6_ge_a2 : a ^ 2 ≤ a ^ 6 := pow_le_pow_right₀ ha_ge1 (by norm_num)
    have hr2_le : r ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ hr_pos.le hR 2
    have h1 : 1 / (4 * r ^ 2) ≤ a ^ 6 / (4 * r ^ 2) :=
      div_le_div_of_nonneg_right ha6_ge1 (by positivity)
    have h2 : 64 * a ^ 2 ≤ a ^ 6 / (4 * r ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc 64 * a ^ 2 * (4 * r ^ 2) = 256 * r ^ 2 * a ^ 2 := by ring
        _ ≤ 256 * (1 / 16 : ℝ) ^ 2 * a ^ 2 := by gcongr
        _ = a ^ 2 := by ring
        _ ≤ a ^ 6 := ha6_ge_a2
    linarith only [h1, h2,
      show a ^ 6 / (2 * r ^ 2) = a ^ 6 / (4 * r ^ 2) + a ^ 6 / (4 * r ^ 2) by ring]
  have hpart1 : Real.exp (-(1 / (4 * r ^ 2))) ≤ 4 * r := by
    have h1 : 1 / (4 * r ^ 2) ≤ Real.exp (1 / (4 * r ^ 2)) := by
      linarith [Real.add_one_le_exp (1 / (4 * r ^ 2))]
    have hinv : (4 * r)⁻¹ ≤ 1 / (4 * r ^ 2) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hr_pos, hR]
    rw [Real.exp_neg]
    calc (Real.exp (1 / (4 * r ^ 2)))⁻¹ ≤ (1 / (4 * r ^ 2))⁻¹ :=
          inv_anti₀ (by positivity) h1
      _ ≤ ((4 * r)⁻¹)⁻¹ := inv_anti₀ (by positivity) hinv
      _ = 4 * r := inv_inv _
  have hpart2 : Real.exp (-64 * a ^ 2) ≤ 6 * gaussianQ t := by
    have h1 : -64 * a ^ 2 ≤ -t ^ 2 / 2 - a := by dsimp only [a]; nlinarith
    have ha_exp : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    calc Real.exp (-64 * a ^ 2) ≤ Real.exp (-t ^ 2 / 2 - a) := Real.exp_le_exp.mpr h1
      _ = Real.exp (-t ^ 2 / 2) / Real.exp a := Real.exp_sub _ _
      _ ≤ Real.exp (-t ^ 2 / 2) / a := div_le_div_of_nonneg_left (Real.exp_nonneg _) ha_pos ha_exp
      _ ≤ 6 * gaussianQ t := exp_neg_sq_div_two_div_le_gaussianQ ht
  calc P.real {ω | selfNormScale X n ω = 0}
      ≤ Real.exp (-(n : ℝ) * q0) := hprob_exp
    _ ≤ Real.exp (-(a ^ 6 / (2 * r ^ 2))) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ Real.exp (-(1 / (4 * r ^ 2))) * Real.exp (-64 * a ^ 2) := hsplit_exp
    _ ≤ (4 * r) * (6 * gaussianQ t) :=
        mul_le_mul hpart1 hpart2 (Real.exp_nonneg _) (by positivity)
    _ = 24 * r * gaussianQ t := by ring

end ZeroAtom

/-! ### 4. Nontrivial Rademacher witness -/

section RademacherWitness

/-- Explicit i.i.d. Rademacher witness confirming that the hypotheses of
`exists_coarse_selfNorm_walkPrefixMax_le`, `exists_largeJump_selfNorm_walkPrefixMax_le`, and
`exists_zeroAtom_selfNormScale_le` are jointly satisfiable on an infinite product probability
space (`n = 256`, `t = 0` or `t = 1`). -/
theorem coarse_selfNorm_rademacher_witness :
    let ν := TauCeti.Probability.rademacherMeasure
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i)) ∧
      iIndepFun X P ∧
      (∀ i, IdentDistrib (X i) (X 0) P P) ∧
      Integrable (fun ω ↦ (X 0 ω) ^ 2) P ∧
      ∫ ω, X 0 ω ∂P = 0 ∧
      0 < ∫ ω, (X 0 ω) ^ 2 ∂P ∧
      selfNormTruncScale P (X 0) 256 0 ≤ 1 / 16 := by
  intro ν P X
  have hmp : ∀ i, MeasurePreserving (X i) P ν := fun i ↦
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i
  have hmeas : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ u ↦ u) (fun _ ↦ measurable_id)
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    { aemeasurable_fst := (hmeas i).aemeasurable
      aemeasurable_snd := (hmeas 0).aemeasurable
      map_eq := by rw [(hmp i).map_eq, (hmp 0).map_eq] }
  have hX2 : Integrable (fun ω ↦ (X 0 ω) ^ 2) P :=
    (hmp 0).integrable_comp_of_integrable
      (TauCeti.Probability.integrable_rademacherMeasure (fun u : ℝ ↦ u ^ 2))
  have hmean0 : ∫ ω, X 0 ω ∂P = 0 := by
    have hmap := integral_map (μ := P) (φ := X 0) (f := id)
      (hmeas 0).aemeasurable measurable_id.aestronglyMeasurable
    rw [(hmp 0).map_eq] at hmap
    exact hmap.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hvar1 : ∫ ω, (X 0 ω) ^ 2 ∂P = 1 := by
    rw [← integral_map (hmeas 0).aemeasurable (continuous_pow 2).aestronglyMeasurable,
      (hmp 0).map_eq, TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  refine ⟨inferInstance, hmeas, hind, hident, hX2, hmean0, by linarith, ?_⟩
  rw [selfNormTruncScale_def, hvar1]
  have hint : ∫ ω, selfNormTruncKernel ((1 + 0) * X 0 ω / (Real.sqrt 1 * Real.sqrt (256 : ℕ))) ∂P =
      ∫ u, selfNormTruncKernel (u / 16) ∂ν := by
    have hsq : Real.sqrt ((256 : ℕ) : ℝ) = 16 := by
      rw [show ((256 : ℕ) : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hfun : (fun ω : ℕ → ℝ ↦
        selfNormTruncKernel ((1 + 0) * X 0 ω / (Real.sqrt 1 * Real.sqrt ((256 : ℕ) : ℝ)))) =
        (fun u : ℝ ↦ selfNormTruncKernel (u / 16)) ∘ X 0 := by
      ext ω
      dsimp only [Function.comp_apply]
      rw [add_zero, one_mul, Real.sqrt_one, one_mul, hsq]
    change ∫ ω, selfNormTruncKernel ((1 + 0) * X 0 ω /
        (Real.sqrt 1 * Real.sqrt ((256 : ℕ) : ℝ))) ∂P =
      ∫ u, selfNormTruncKernel (u / 16) ∂ν
    rw [hfun]
    have hg : Measurable (fun u : ℝ ↦ selfNormTruncKernel (u / 16)) :=
      continuous_selfNormTruncKernel.measurable.comp (measurable_id.div_const 16)
    have hmap := integral_map (μ := P) (φ := X 0) (f := fun u : ℝ ↦ selfNormTruncKernel (u / 16))
      (hmeas 0).aemeasurable hg.aestronglyMeasurable
    rw [(hmp 0).map_eq] at hmap
    exact hmap.symm
  rw [hint, TauCeti.Probability.integral_rademacherMeasure]
  simp only [selfNormTruncKernel_def]
  norm_num

end RademacherWitness

end ProbabilityTheory
