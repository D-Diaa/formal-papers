module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Chi.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Distributions.ChiSquaredLimit
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Asymptotic Normality of the Shifted Chi Distribution

This module establishes the asymptotic normality of shifted chi distributions
`TauCeti.Probability.chiMeasure k s` as the degrees of freedom `k` tend to infinity (the
Dumitriu–Edelman normal approximation for shifted chi laws):

1. **Square-root chi-squared concentration**:
   - `ProbabilityTheory.isProbabilityMeasure_chiMeasure_sub_sqrt`: for `k ≥ 0` and `s > 0`, the
     shifted law `(chiMeasure k s).map (fun x ↦ x - s * √k)` is a probability measure.
   - `ProbabilityTheory.measureReal_chiSquaredMeasure_abs_sqrt_div_sub_one_ge_le`: Cramér–Chernoff
     upper bound on `(chiSquaredMeasure k).real {y | ε ≤ |√(y / k) - 1|}` for `k > 0` and
     `0 < ε < 1`, derived from `measureReal_chiSquaredMeasure_Ici_le_exp` and
     `measureReal_chiSquaredMeasure_Iic_le_exp`.
2. **Shifted chi central limit theorems**:
   - `ProbabilityTheory.tendsto_chiMeasure_sub_sqrt`: for `k : ℕ → ℝ` with `0 < k n` and
     `Tendsto k atTop atTop`, and any scale `s > 0`, the shifted chi laws
     `(chiMeasure (k n) s).map (fun x ↦ x - s * √(k n))` converge weakly in `ProbabilityMeasure ℝ`
     to `gaussianReal 0 ⟨s ^ 2 / 2, _⟩`.
   - `ProbabilityTheory.tendsto_chiMeasure_one_sub_sqrt`: unit-scale specialization (`s = 1`)
     converging weakly to `gaussianReal 0 (1 / 2)`.
   - `ProbabilityTheory.tendstoInDistribution_chiMeasure_sub_sqrt` and
     `ProbabilityTheory.tendstoInDistribution_chiMeasure_one_sub_sqrt`: `TendstoInDistribution`
     forms across arbitrary sequences of probability spaces `Ω n` and target space `Ω'`.
3. **Non-vacuity witness and hypothesis sharpness**:
   - `ProbabilityTheory.exists_nontrivial_chiMeasure_sub_sqrt_witness`: concrete `s = 1`,
     `k n = n + 1` witness on the nontrivial space `ℝ`.
   - `ProbabilityTheory.not_tendsto_chiMeasure_sub_sqrt_const`: for any constant `k > 0` and
     `s > 0`, the constant sequence fails to converge weakly to `gaussianReal 0 ⟨s ^ 2 / 2, _⟩`
     because the shifted chi law vanishes on `(-∞, -s * √k - 1]` while the Gaussian CDF is
     strictly positive everywhere.

## Main declarations

* `ProbabilityTheory.isProbabilityMeasure_chiMeasure_sub_sqrt`
* `ProbabilityTheory.measureReal_chiSquaredMeasure_abs_sqrt_div_sub_one_ge_le`
* `ProbabilityTheory.tendsto_chiMeasure_sub_sqrt`
* `ProbabilityTheory.tendsto_chiMeasure_one_sub_sqrt`
* `ProbabilityTheory.tendstoInDistribution_chiMeasure_sub_sqrt`
* `ProbabilityTheory.tendstoInDistribution_chiMeasure_one_sub_sqrt`
* `ProbabilityTheory.exists_nontrivial_chiMeasure_sub_sqrt_witness`
* `ProbabilityTheory.not_tendsto_chiMeasure_sub_sqrt_const`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Shifted chi laws and square-root chi-squared concentration -/

section Concentration

/-- The shifted chi distribution `(chiMeasure k s).map (fun x : ℝ ↦ x - s * √k)` is a
probability measure for every `k ≥ 0` and `s > 0`. -/
theorem isProbabilityMeasure_chiMeasure_sub_sqrt {k s : ℝ} (hk : 0 ≤ k) (hs : 0 < s) :
    IsProbabilityMeasure ((chiMeasure k s).map (fun x : ℝ ↦ x - s * √k)) := by
  let _ := isProbabilityMeasure_chiMeasure hk hs
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- **Cramér–Chernoff concentration of `√(χ²_k / k)` around `1`.** For every `k > 0` and
`0 < ε < 1`,
`(chiSquaredMeasure k).real {y | ε ≤ |√(y / k) - 1|} ≤ exp (-k * (ε - log (1 + ε)) / 2) +
exp (-k * (-ε - log (1 - ε)) / 2)`. -/
theorem measureReal_chiSquaredMeasure_abs_sqrt_div_sub_one_ge_le {k ε : ℝ}
    (hk : 0 < k) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    (chiSquaredMeasure k).real {y : ℝ | ε ≤ |√(y / k) - 1|} ≤
      Real.exp (-k * (ε - Real.log (1 + ε)) / 2) +
        Real.exp (-k * (-ε - Real.log (1 - ε)) / 2) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure k) :=
    isProbabilityMeasure_chiSquaredMeasure hk.le
  have hsub : {y : ℝ | ε ≤ |√(y / k) - 1|} ⊆ Ici ((1 + ε) * k) ∪ Iic ((1 - ε) * k) := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    by_cases hy0 : y < 0
    · right
      rw [Set.mem_Iic]
      have hpos : 0 < (1 - ε) * k := mul_pos (sub_pos.mpr hε₁) hk
      linarith
    · push Not at hy0
      have hu0 : 0 ≤ y / k := div_nonneg hy0 hk.le
      have hsqrt_le : |√(y / k) - 1| ≤ |y / k - 1| := by
        have hmul : |√(y / k) - 1| * (√(y / k) + 1) = |y / k - 1| := by
          have hnonneg : 0 ≤ √(y / k) + 1 := by positivity
          rw [← abs_of_nonneg hnonneg, ← abs_mul]
          congr 1
          calc (√(y / k) - 1) * (√(y / k) + 1) = (√(y / k)) ^ 2 - 1 := by ring
            _ = y / k - 1 := by rw [Real.sq_sqrt hu0]
        have hge1 : 1 ≤ √(y / k) + 1 := by linarith [Real.sqrt_nonneg (y / k)]
        calc |√(y / k) - 1| ≤ |√(y / k) - 1| * (√(y / k) + 1) :=
              le_mul_of_one_le_right (abs_nonneg _) hge1
          _ = |y / k - 1| := hmul
      have hy_abs : ε ≤ |y / k - 1| := hy.trans hsqrt_le
      rcases le_abs.mp hy_abs with hupper | hlower
      · left
        rw [Set.mem_Ici]
        have : 1 + ε ≤ y / k := by linarith
        exact (le_div_iff₀ hk).mp this
      · right
        rw [Set.mem_Iic]
        have : y / k ≤ 1 - ε := by linarith
        exact (div_le_iff₀ hk).mp this
  calc (chiSquaredMeasure k).real {y : ℝ | ε ≤ |√(y / k) - 1|}
      ≤ (chiSquaredMeasure k).real (Ici ((1 + ε) * k) ∪ Iic ((1 - ε) * k)) :=
        measureReal_mono hsub
    _ ≤ (chiSquaredMeasure k).real (Ici ((1 + ε) * k)) +
          (chiSquaredMeasure k).real (Iic ((1 - ε) * k)) :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-k * (ε - Real.log (1 + ε)) / 2) +
          Real.exp (-k * (-ε - Real.log (1 - ε)) / 2) :=
        add_le_add (measureReal_chiSquaredMeasure_Ici_le_exp hk hε₀)
          (measureReal_chiSquaredMeasure_Iic_le_exp hk hε₀ hε₁)

private lemma tendsto_measureReal_chiSquaredMeasure_denom_sub_sqrt_two
    {k : ℕ → ℝ} (hk_pos : ∀ n, 0 < k n) (hk_top : Tendsto k atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n ↦ (chiSquaredMeasure (k n)).real {y : ℝ | ε ≤ |(√(y / k n) + 1) / √2 - √2|})
      atTop (𝓝 0) := by
  let δ : ℝ := min ε (1 / 2)
  have hδ₀ : 0 < δ := lt_min hε (by norm_num)
  have hδ₁ : δ < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
  have hδε : δ ≤ ε := min_le_left ε (1 / 2)
  have hupper_rate : 0 < δ - Real.log (1 + δ) := by
    have hlt := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + δ) (by linarith : 1 + δ ≠ 1)
    linarith
  have hlower_rate : 0 < -δ - Real.log (1 - δ) := by
    have hlt := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 - δ) (by linarith : 1 - δ ≠ 1)
    linarith
  have htend_exp (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n ↦ Real.exp (-k n * c / 2)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n ↦ -k n * c / 2) atTop atBot := by
      refine (tendsto_neg_atTop_atBot.comp
        (hk_top.atTop_mul_const (half_pos hc))).congr fun n ↦ ?_
      simp only [Function.comp_apply]
      ring
    exact Real.tendsto_exp_atBot.comp hneg
  have hsum_tend :
      Tendsto (fun n ↦ Real.exp (-k n * (δ - Real.log (1 + δ)) / 2) +
          Real.exp (-k n * (-δ - Real.log (1 - δ)) / 2)) atTop (𝓝 0) := by
    simpa only [add_zero] using (htend_exp _ hupper_rate).add (htend_exp _ hlower_rate)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_tend
  have hsub : {y : ℝ | ε ≤ |(√(y / k n) + 1) / √2 - √2|} ⊆
      {y : ℝ | δ ≤ |√(y / k n) - 1|} := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    have hsqrt2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hdiff : (√(y / k n) + 1) / √2 - √2 = (√(y / k n) - 1) / √2 := by
      have hsq : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt two_pos.le
      field_simp [hsqrt2]
      linarith
    have hle : |(√(y / k n) + 1) / √2 - √2| ≤ |√(y / k n) - 1| := by
      rw [hdiff, abs_div, abs_of_pos (Real.sqrt_pos.mpr two_pos)]
      have h1 : (1 : ℝ) ≤ √2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact div_le_self (abs_nonneg _) h1
    exact hδε.trans (hy.trans hle)
  let _ : IsProbabilityMeasure (chiSquaredMeasure (k n)) :=
    isProbabilityMeasure_chiSquaredMeasure (hk_pos n).le
  exact (measureReal_mono hsub).trans
    (measureReal_chiSquaredMeasure_abs_sqrt_div_sub_one_ge_le (hk_pos n) hδ₀ hδ₁)

end Concentration

/-! ### 2. Asymptotic normality of shifted chi distributions -/

section CentralLimitTheorem

private lemma chiMeasure_sub_sqrt_eq_map_chiSquared {k s : ℝ} (hs : 0 < s) :
    (chiMeasure k s).map (fun x : ℝ ↦ x - s * √k) =
      (chiSquaredMeasure k).map (fun y : ℝ ↦ s * √y - s * √k) := by
  rw [chiMeasure_of_scale_pos hs, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma gaussianReal_map_mul_div_sqrt_two (s : ℝ) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ s * (z / √2)) =
      gaussianReal 0 (NNReal.mk (s ^ 2 / 2) (by positivity)) := by
  have hfn : (fun z : ℝ ↦ s * (z / √2)) = fun z : ℝ ↦ (s / √2) * z := by
    funext z; ring
  rw [hfn, gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp only [mul_one, NNReal.coe_mk, div_pow, Real.sq_sqrt two_pos.le]

private lemma tendstoInDistribution_chiSquared_shifted_sqrt
    {k : ℕ → ℝ} {s : ℝ} (hk_pos : ∀ n, 0 < k n) (hk_top : Tendsto k atTop atTop)
    [∀ n, IsProbabilityMeasure (chiSquaredMeasure (k n))] :
    TendstoInDistribution (Ω := fun _ ↦ ℝ) (Ω' := ℝ)
      (fun n y ↦ s * √y - s * √(k n)) atTop (fun z ↦ s * (z / √2))
      (fun n ↦ chiSquaredMeasure (k n)) (gaussianReal 0 1) := by
  have hstd : TendstoInDistribution (Ω := fun _ ↦ ℝ) (Ω' := ℝ)
      (fun n (y : ℝ) ↦ (y - k n) / √(2 * k n)) atTop (id : ℝ → ℝ)
      (fun n ↦ chiSquaredMeasure (k n)) (gaussianReal 0 1) :=
    tendstoInDistribution_chiSquared_standardized hk_pos hk_top
      (fun _ ↦ HasLaw.id) HasLaw.id
  have hdiv : TendstoInDistribution (Ω := fun _ ↦ ℝ) (Ω' := ℝ)
      (fun n (y : ℝ) ↦ ((y - k n) / √(2 * k n)) / ((√(y / k n) + 1) / √2)) atTop
      (fun z : ℝ ↦ z / √2) (fun n ↦ chiSquaredMeasure (k n)) (gaussianReal 0 1) := by
    refine hstd.div_of_tendsto_measure_abs_sub_ge (Real.sqrt_pos.mpr two_pos).ne'
      (fun _ ↦ by fun_prop) (fun ε hε ↦ ?_)
    exact tendsto_measureReal_chiSquaredMeasure_denom_sub_sqrt_two hk_pos hk_top hε
  have hmul : TendstoInDistribution (Ω := fun _ ↦ ℝ) (Ω' := ℝ)
      (fun n (y : ℝ) ↦ s * (((y - k n) / √(2 * k n)) / ((√(y / k n) + 1) / √2))) atTop
      (fun z : ℝ ↦ s * (z / √2)) (fun n ↦ chiSquaredMeasure (k n)) (gaussianReal 0 1) :=
    hdiv.continuous_comp (continuous_const.mul continuous_id)
  refine hmul.congr (fun n ↦ ?_) EventuallyEq.rfl
  filter_upwards [ae_pos_chiSquaredMeasure (hk_pos n)] with y hy
  have hk_n_pos : 0 < k n := hk_pos n
  have hsqrt2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsqrt_2k : √(2 * k n) = √2 * √(k n) := Real.sqrt_mul two_pos.le (k n)
  have hsqrt_div : √(y / k n) = √y / √(k n) := Real.sqrt_div hy.le (k n)
  have hsum_pos : 0 < √y + √(k n) := by positivity
  have hsq_diff : y - k n = (√y - √(k n)) * (√y + √(k n)) := by
    calc y - k n = (√y) ^ 2 - (√(k n)) ^ 2 := by
          rw [Real.sq_sqrt hy.le, Real.sq_sqrt hk_n_pos.le]
      _ = (√y - √(k n)) * (√y + √(k n)) := by ring
  rw [hsqrt_2k, hsqrt_div]
  have hsqrt_k_pos : 0 < √(k n) := Real.sqrt_pos.mpr hk_n_pos
  have hinner : ((y - k n) / (√2 * √(k n))) / ((√y / √(k n) + 1) / √2) =
      √y - √(k n) := by
    rw [hsq_diff]
    field_simp [hsqrt2, hsqrt_k_pos.ne', hsum_pos.ne']
  rw [hinner]
  ring

/-- **Asymptotic normality of shifted chi laws (`ProbabilityMeasure` form).** For any sequence
`k : ℕ → ℝ` with `0 < k n` and `Tendsto k atTop atTop`, and any scale `s > 0`, the shifted chi
laws `(chiMeasure (k n) s).map (fun x ↦ x - s * √(k n))` converge weakly in `ProbabilityMeasure ℝ`
to `gaussianReal 0 (NNReal.mk (s ^ 2 / 2) _)`. -/
theorem tendsto_chiMeasure_sub_sqrt {k : ℕ → ℝ} {s : ℝ}
    (hk_pos : ∀ n, 0 < k n) (hk_top : Tendsto k atTop atTop) (hs : 0 < s) :
    Tendsto
      (fun n ↦ @Measure.toProbabilityMeasure ℝ _
        ((chiMeasure (k n) s).map (fun x : ℝ ↦ x - s * √(k n)))
        (isProbabilityMeasure_chiMeasure_sub_sqrt (hk_pos n).le hs))
      atTop
        (𝓝 (gaussianReal 0 (NNReal.mk (s ^ 2 / 2) (by positivity))).toProbabilityMeasure) := by
  let _ : ∀ n, IsProbabilityMeasure (chiSquaredMeasure (k n)) :=
    fun n ↦ isProbabilityMeasure_chiSquaredMeasure (hk_pos n).le
  have htend := (tendstoInDistribution_chiSquared_shifted_sqrt (s := s) hk_pos hk_top).tendsto
  have hseq :
      (fun n ↦ (⟨(chiSquaredMeasure (k n)).map (fun y : ℝ ↦ s * √y - s * √(k n)),
          inferInstance⟩ : ProbabilityMeasure ℝ)) =
        fun n ↦ @Measure.toProbabilityMeasure ℝ _
          ((chiMeasure (k n) s).map (fun x : ℝ ↦ x - s * √(k n)))
          (isProbabilityMeasure_chiMeasure_sub_sqrt (hk_pos n).le hs) := by
    funext n
    ext1
    exact (chiMeasure_sub_sqrt_eq_map_chiSquared hs).symm
  have hlim :
      (⟨(gaussianReal 0 1).map (fun z : ℝ ↦ s * (z / √2)),
          inferInstance⟩ : ProbabilityMeasure ℝ) =
        (gaussianReal 0 (NNReal.mk (s ^ 2 / 2) (by positivity))).toProbabilityMeasure := by
    ext1
    exact gaussianReal_map_mul_div_sqrt_two s
  rwa [hseq, hlim] at htend

/-- **Unit-scale asymptotic normality of shifted chi laws (`ProbabilityMeasure` form).** For any
`k : ℕ → ℝ` with `0 < k n` and `Tendsto k atTop atTop`, the shifted unit-scale chi laws
`(chiMeasure (k n) 1).map (fun x ↦ x - √(k n))` converge weakly in `ProbabilityMeasure ℝ` to
`gaussianReal 0 (1 / 2)`. -/
theorem tendsto_chiMeasure_one_sub_sqrt {k : ℕ → ℝ}
    (hk_pos : ∀ n, 0 < k n) (hk_top : Tendsto k atTop atTop) :
    Tendsto
      (fun n ↦ @Measure.toProbabilityMeasure ℝ _
        ((chiMeasure (k n) 1).map (fun x : ℝ ↦ x - √(k n)))
        (by simpa only [one_mul] using
          isProbabilityMeasure_chiMeasure_sub_sqrt (hk_pos n).le one_pos))
      atTop (𝓝 (gaussianReal 0 (1 / 2)).toProbabilityMeasure) := by
  have htend := tendsto_chiMeasure_sub_sqrt hk_pos hk_top one_pos
  have hvar : NNReal.mk ((1 : ℝ) ^ 2 / 2) (by positivity) = 1 / 2 := by
    ext
    simp only [NNReal.coe_mk, one_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  simpa only [one_mul, hvar] using htend

/-- **Asymptotic normality of shifted chi random variables (`TendstoInDistribution` form).** Let
`k : ℕ → ℝ` satisfy `0 < k n` and `Tendsto k atTop atTop`, and let `s > 0`. If `X n : Ω n → ℝ` has
law `chiMeasure (k n) s` under `P n` for every `n`, and `Z : Ω' → ℝ` has law
`gaussianReal 0 ⟨s ^ 2 / 2, _⟩` under `P'`, then `n ↦ X n - s * √(k n)` converges in distribution
to `Z`. -/
theorem tendstoInDistribution_chiMeasure_sub_sqrt
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ} {k : ℕ → ℝ} {s : ℝ}
    (hk_pos : ∀ n, 0 < k n) (hk_top : Tendsto k atTop atTop) (hs : 0 < s)
    (hX : ∀ n, HasLaw (X n) (chiMeasure (k n) s) (P n))
    (hZ : HasLaw Z (gaussianReal 0 ⟨s ^ 2 / 2, by positivity⟩) P') :
    TendstoInDistribution (fun n ω ↦ X n ω - s * √(k n)) atTop Z P P' where
  forall_aemeasurable n := (hX n).aemeasurable.sub_const (s * √(k n))
  aemeasurable_limit := hZ.aemeasurable
  tendsto := by
    have htend := tendsto_chiMeasure_sub_sqrt hk_pos hk_top hs
    have hseq (n : ℕ) :
        (⟨(P n).map (fun ω ↦ X n ω - s * √(k n)), inferInstance⟩ : ProbabilityMeasure ℝ) =
          @Measure.toProbabilityMeasure ℝ _
            ((chiMeasure (k n) s).map (fun x : ℝ ↦ x - s * √(k n)))
            (isProbabilityMeasure_chiMeasure_sub_sqrt (hk_pos n).le hs) := by
      ext1
      change (P n).map ((fun x : ℝ ↦ x - s * √(k n)) ∘ X n) = _
      rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX n).aemeasurable, (hX n).map_eq]
      rfl
    have hlim :
        (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) =
          (gaussianReal 0 (NNReal.mk (s ^ 2 / 2) (by positivity))).toProbabilityMeasure := by
      ext1
      exact hZ.map_eq
    simpa only [hseq, hlim] using htend

/-- **Unit-scale asymptotic normality of shifted chi random variables.** Let `k : ℕ → ℝ` satisfy
`0 < k n` and `Tendsto k atTop atTop`. If `X n : Ω n → ℝ` has law `chiMeasure (k n) 1` under
`P n` for every `n`, and `Z : Ω' → ℝ` has law `gaussianReal 0 (1 / 2)` under `P'`, then
`n ↦ X n - √(k n)` converges in distribution to `Z`. -/
theorem tendstoInDistribution_chiMeasure_one_sub_sqrt
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ} {k : ℕ → ℝ}
    (hk_pos : ∀ n, 0 < k n) (hk_top : Tendsto k atTop atTop)
    (hX : ∀ n, HasLaw (X n) (chiMeasure (k n) 1) (P n))
    (hZ : HasLaw Z (gaussianReal 0 (1 / 2)) P') :
    TendstoInDistribution (fun n ω ↦ X n ω - √(k n)) atTop Z P P' := by
  have hvar : NNReal.mk ((1 : ℝ) ^ 2 / 2) (by positivity) = 1 / 2 := by
    ext
    simp only [NNReal.coe_mk, one_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have hZ' : HasLaw Z (gaussianReal 0 (NNReal.mk ((1 : ℝ) ^ 2 / 2) (by positivity))) P' := by
    rwa [hvar]
  simpa only [one_mul] using
    tendstoInDistribution_chiMeasure_sub_sqrt hk_pos hk_top one_pos hX hZ'

end CentralLimitTheorem

/-! ### 3. Non-vacuity witness and hypothesis sharpness -/

section Witnesses

/-- **Nontrivial witness on `ℝ`.** Along `k n = n + 1` at scale `s = 1`, the shifted chi laws on
the nontrivial space `ℝ` converge weakly and in distribution to `gaussianReal 0 (1 / 2)`. -/
theorem exists_nontrivial_chiMeasure_sub_sqrt_witness :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (P n)) (X : ∀ n, Ω n → ℝ) (Z : ℝ → ℝ),
      Nontrivial ℝ ∧
      (∀ n, HasLaw (X n) (chiMeasure ((n : ℝ) + 1) 1) (P n)) ∧
      HasLaw Z (gaussianReal 0 (1 / 2)) (gaussianReal 0 (1 / 2)) ∧
      TendstoInDistribution (fun n ω ↦ X n ω - √((n : ℝ) + 1)) atTop Z P
        (gaussianReal 0 (1 / 2)) ∧
      Tendsto
        (fun n : ℕ ↦ @Measure.toProbabilityMeasure ℝ _
          ((chiMeasure ((n : ℝ) + 1) 1).map (fun x : ℝ ↦ x - √((n : ℝ) + 1)))
          (by simpa only [one_mul] using
            isProbabilityMeasure_chiMeasure_sub_sqrt (by positivity) one_pos))
        atTop (𝓝 (gaussianReal 0 (1 / 2)).toProbabilityMeasure) := by
  let k : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hk_pos : ∀ n, 0 < k n := fun n ↦ by dsimp only [k]; positivity
  have hk_top : Tendsto k atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  let _ : ∀ n, IsProbabilityMeasure (chiMeasure (k n) 1) :=
    fun n ↦ isProbabilityMeasure_chiMeasure (hk_pos n).le one_pos
  refine ⟨fun _ ↦ ℝ, fun _ ↦ inferInstance, fun n ↦ chiMeasure (k n) 1, inferInstance,
    fun _ ↦ id, id, inferInstance, fun _ ↦ HasLaw.id, HasLaw.id, ?_,
    tendsto_chiMeasure_one_sub_sqrt hk_pos hk_top⟩
  exact tendstoInDistribution_chiMeasure_one_sub_sqrt hk_pos hk_top
    (fun _ ↦ HasLaw.id) HasLaw.id

/-- **Sharpness of `Tendsto k atTop atTop` in the shifted chi CLT.** For any constant degree
`k > 0` and scale `s > 0`, the shifted chi law `(chiMeasure k s).map (fun x ↦ x - s * √k)` does
*not* converge weakly to `gaussianReal 0 (NNReal.mk (s ^ 2 / 2) _)`, because the shifted chi law
is supported on `[-s * √k, ∞)` so its CDF vanishes at `-s * √k - 1`, whereas the Gaussian CDF is
strictly positive everywhere. -/
theorem not_tendsto_chiMeasure_sub_sqrt_const {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    let μ : ProbabilityMeasure ℝ := @Measure.toProbabilityMeasure ℝ _
      ((chiMeasure k s).map (fun x : ℝ ↦ x - s * √k))
      (isProbabilityMeasure_chiMeasure_sub_sqrt hk.le hs)
    ¬ Tendsto (fun _ : ℕ ↦ μ) atTop
      (𝓝 (gaussianReal 0 (NNReal.mk (s ^ 2 / 2) (by positivity))).toProbabilityMeasure) := by
  intro μ htend
  have h_eq : μ = (gaussianReal 0 (NNReal.mk (s ^ 2 / 2) (by positivity))).toProbabilityMeasure :=
    tendsto_nhds_unique tendsto_const_nhds htend
  have h_meas_eq : (μ : Measure ℝ) = gaussianReal 0 (NNReal.mk (s ^ 2 / 2) (by positivity)) :=
    congrArg Subtype.val h_eq
  let x₀ : ℝ := -s * √k - 1
  have hv_ne : NNReal.mk (s ^ 2 / 2) (by positivity) ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mk]
    positivity
  have hgauss_pos : 0 < cdf (gaussianReal 0 (NNReal.mk (s ^ 2 / 2) (by positivity))) x₀ :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 hv_ne x₀
  have hchi_zero : cdf ((chiMeasure k s).map (fun x : ℝ ↦ x - s * √k)) x₀ = 0 := by
    let _ : IsProbabilityMeasure (chiMeasure k s) := isProbabilityMeasure_chiMeasure hk.le hs
    rw [Measure.cdf_map _ _ (by fun_prop)]
    have hpre : (fun x : ℝ ↦ x - s * √k) ⁻¹' Iic x₀ = Iic (-1) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, x₀]
      constructor <;> intro hx <;> linarith
    rw [hpre, ← cdf_eq_real, cdf_chiMeasure_eq hk hs (-1)]
    simp [show (-1 : ℝ) < 0 by norm_num]
  have hcdf_eq : cdf ((chiMeasure k s).map (fun x : ℝ ↦ x - s * √k)) x₀ =
      cdf (gaussianReal 0 (NNReal.mk (s ^ 2 / 2) (by positivity))) x₀ :=
    congrArg (fun ν ↦ cdf ν x₀) h_meas_eq
  linarith

end Witnesses

end ProbabilityTheory

end
