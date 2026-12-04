module

public import PaperLib.Probability.SpinGlassConformalKPZ.MixedPSpin
public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiContinuity

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Finite-Mode Weight Truncation and Parisi Functional Stability

Defines `βTrunc K β` and `βTail K β` (via `βTrunc_def`, `βTail_def`), proves admissibility
and covariance-series additivity, and establishes uniform `K → ∞` stability of `parisiInit`,
`parisiFunctional`, and `parisiVariationalInf` as well as the degenerate `ξ(1) = 0` evaluation.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section TruncWeights

/-- Finite-mode truncation of interaction weights retaining degrees `p < K + 2` (i.e., `k < K`). -/
def βTrunc (K : ℕ) (β : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p < K + 2 then β p else 0

/-- Tail interaction weights retaining degrees `p ≥ K + 2` (i.e., `k ≥ K`). -/
def βTail (K : ℕ) (β : ℕ → ℝ) (p : ℕ) : ℝ :=
  if K + 2 ≤ p then β p else 0

lemma βTrunc_def (K : ℕ) (β : ℕ → ℝ) (p : ℕ) :
    βTrunc K β p = if p < K + 2 then β p else 0 := rfl

lemma βTail_def (K : ℕ) (β : ℕ → ℝ) (p : ℕ) :
    βTail K β p = if K + 2 ≤ p then β p else 0 := rfl

lemma βTrunc_add_βTail (K : ℕ) (β : ℕ → ℝ) (p : ℕ) :
    βTrunc K β p + βTail K β p = β p := by
  by_cases hp : p < K + 2
  · simp [βTrunc_def, βTail_def, hp, not_le.mpr hp]
  · simp [βTrunc_def, βTail_def, hp, le_of_not_gt hp]

lemma βTrunc_sq_add_βTail_sq (K : ℕ) (β : ℕ → ℝ) (p : ℕ) :
    (βTrunc K β p) ^ 2 + (βTail K β p) ^ 2 = (β p) ^ 2 := by
  by_cases hp : p < K + 2
  · simp [βTrunc_def, βTail_def, hp, not_le.mpr hp]
  · simp [βTrunc_def, βTail_def, hp, le_of_not_gt hp]

theorem IsAdmissiblePSpinWeights.βTrunc {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (K : ℕ) : IsAdmissiblePSpinWeights (βTrunc K β) := by
  rw [isAdmissiblePSpinWeights_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hβ
  by_cases hk : k + 2 < K + 2
  · simp only [βTrunc_def, hk, ↓reduceIte, le_rfl]
  · simp only [βTrunc_def, hk, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]; positivity

theorem IsAdmissiblePSpinWeights.βTail {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (K : ℕ) : IsAdmissiblePSpinWeights (βTail K β) := by
  rw [isAdmissiblePSpinWeights_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hβ
  by_cases hk : K + 2 ≤ k + 2
  · simp only [βTail_def, hk, ↓reduceIte, le_rfl]
  · simp only [βTail_def, hk, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]; positivity

lemma pSpinCovSeries_βTrunc_add_βTail {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (K : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    pSpinCovSeries (βTrunc K β) s + pSpinCovSeries (βTail K β) s = pSpinCovSeries β s := by
  rw [pSpinCovSeries_def, pSpinCovSeries_def, pSpinCovSeries_def,
    ← ((hβ.βTrunc K).summable_covSeries hs).tsum_add ((hβ.βTail K).summable_covSeries hs)]
  refine tsum_congr fun k ↦ ?_
  rw [← add_mul, βTrunc_sq_add_βTail_sq]

lemma pSpinCovDeriv_βTrunc_add_βTail {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (K : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    pSpinCovDeriv (βTrunc K β) s + pSpinCovDeriv (βTail K β) s = pSpinCovDeriv β s := by
  rw [pSpinCovDeriv_def, pSpinCovDeriv_def, pSpinCovDeriv_def,
    ← ((hβ.βTrunc K).summable_covDeriv hs).tsum_add ((hβ.βTail K).summable_covDeriv hs)]
  refine tsum_congr fun k ↦ ?_
  have heq := congr_arg (fun t ↦ ((k + 2 : ℕ) : ℝ) * t * s ^ (k + 1))
    (βTrunc_sq_add_βTail_sq K β (k + 2))
  linarith

lemma pSpinCovSecondDeriv_βTrunc_add_βTail {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (K : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    pSpinCovSecondDeriv (βTrunc K β) s + pSpinCovSecondDeriv (βTail K β) s =
      pSpinCovSecondDeriv β s := by
  rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def,
    ← ((hβ.βTrunc K).summable_covSecondDeriv hs).tsum_add
      ((hβ.βTail K).summable_covSecondDeriv hs)]
  refine tsum_congr fun k ↦ ?_
  have heq := congr_arg
    (fun t ↦ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * t * s ^ k)
    (βTrunc_sq_add_βTail_sq K β (k + 2))
  linarith

lemma pSpinCovTheta_βTrunc_add_βTail {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (K : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    pSpinCovTheta (βTrunc K β) s + pSpinCovTheta (βTail K β) s = pSpinCovTheta β s := by
  rw [pSpinCovTheta_def, pSpinCovTheta_def, pSpinCovTheta_def]
  have h1 := pSpinCovSeries_βTrunc_add_βTail hβ K hs
  have h2 := pSpinCovDeriv_βTrunc_add_βTail hβ K hs
  calc s * pSpinCovDeriv (βTrunc K β) s - pSpinCovSeries (βTrunc K β) s +
        (s * pSpinCovDeriv (βTail K β) s - pSpinCovSeries (βTail K β) s)
      = s * (pSpinCovDeriv (βTrunc K β) s + pSpinCovDeriv (βTail K β) s) -
          (pSpinCovSeries (βTrunc K β) s + pSpinCovSeries (βTail K β) s) := by ring
    _ = s * pSpinCovDeriv β s - pSpinCovSeries β s := by rw [h1, h2]

private lemma tendsto_tsum_tail_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun K : ℕ ↦ ∑' k : ℕ, if K ≤ k then f k else 0) atTop (𝓝 0) := by
  have heq : ∀ K : ℕ, (∑' k : ℕ, if K ≤ k then f k else 0) =
      (∑' k : ℕ, f k) - ∑ k ∈ Finset.range K, f k := fun K ↦ by
    have hsplit := hf.sum_add_tsum_nat_add K
    have htail : (∑' k : ℕ, if K ≤ k then f k else 0) = ∑' k : ℕ, f (k + K) := by
      have hsum' : Summable fun k : ℕ ↦ if K ≤ k then f k else 0 :=
        Summable.of_norm_bounded hf.norm fun k ↦ by by_cases hk : K ≤ k <;> simp [hk]
      have h0 : ∑ k ∈ Finset.range K, (if K ≤ k then f k else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [not_le.mpr (Finset.mem_range.mp hk)]
      have hs := hsum'.sum_add_tsum_nat_add K
      rw [h0, zero_add] at hs
      rw [← hs]
      refine tsum_congr fun k ↦ ?_
      simp
    linarith
  simp_rw [heq]
  have ht := (tendsto_const_nhds (x := ∑' k : ℕ, f k)).sub hf.hasSum.tendsto_sum_nat
  simpa [sub_self] using ht

theorem tendsto_pSpinCovSeries_βTail_one {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) :
    Tendsto (fun K : ℕ ↦ pSpinCovSeries (βTail K β) 1) atTop (𝓝 0) := by
  have heq : (fun K : ℕ ↦ pSpinCovSeries (βTail K β) 1) =
      fun K : ℕ ↦ ∑' k : ℕ, if K ≤ k then (β (k + 2)) ^ 2 else 0 := by
    ext K; rw [pSpinCovSeries_one]; refine tsum_congr fun k ↦ ?_
    by_cases hk : K ≤ k <;> simp [βTail_def, hk, (by omega : K + 2 ≤ k + 2 ↔ K ≤ k)]
  rw [heq]
  exact tendsto_tsum_tail_zero hβ.summable_sq

theorem tendsto_pSpinCovDeriv_βTail_one {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) :
    Tendsto (fun K : ℕ ↦ pSpinCovDeriv (βTail K β) 1) atTop (𝓝 0) := by
  have heq : (fun K : ℕ ↦ pSpinCovDeriv (βTail K β) 1) =
      fun K : ℕ ↦ ∑' k : ℕ,
        if K ≤ k then ((k + 2 : ℕ) : ℝ) * (β (k + 2)) ^ 2 else 0 := by
    ext K; rw [pSpinCovDeriv_def]; refine tsum_congr fun k ↦ ?_
    by_cases hk : K ≤ k <;> simp [βTail_def, hk, (by omega : K + 2 ≤ k + 2 ↔ K ≤ k)]
  rw [heq]
  have hs := hβ.summable_covDeriv (by norm_num : |(1 : ℝ)| ≤ 1)
  exact tendsto_tsum_tail_zero (by simpa using hs)

theorem tendsto_pSpinCovSecondDeriv_βTail_one {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) :
    Tendsto (fun K : ℕ ↦ pSpinCovSecondDeriv (βTail K β) 1) atTop (𝓝 0) := by
  have heq : (fun K : ℕ ↦ pSpinCovSecondDeriv (βTail K β) 1) =
      fun K : ℕ ↦ ∑' k : ℕ, if K ≤ k then
        ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (β (k + 2)) ^ 2 else 0 := by
    ext K; rw [pSpinCovSecondDeriv_def]; refine tsum_congr fun k ↦ ?_
    by_cases hk : K ≤ k <;> simp [βTail_def, hk, (by omega : K + 2 ≤ k + 2 ↔ K ≤ k)]
  rw [heq]
  have hs := hβ.summable_covSecondDeriv (by norm_num : |(1 : ℝ)| ≤ 1)
  exact tendsto_tsum_tail_zero (by simpa using hs)

lemma pSpinCovSeries_βTail_one_nonneg (K : ℕ) (β : ℕ → ℝ) :
    0 ≤ pSpinCovSeries (βTail K β) 1 :=
  pSpinCovSeries_one_nonneg _

lemma pSpinCovDeriv_βTail_one_nonneg (K : ℕ) (β : ℕ → ℝ) :
    0 ≤ pSpinCovDeriv (βTail K β) 1 := by
  rw [pSpinCovDeriv_def]
  exact tsum_nonneg fun k ↦ by positivity

theorem parisiFunctional_const_of_cov_zero {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (h0 : pSpinCovSeries β 1 = 0) (h : ℝ) (ζ : ParisiMeasure) :
    parisiFunctional β h ζ = Real.log (2 * Real.cosh h) := by
  have hzero : ∀ k : ℕ, β (k + 2) = 0 := fun k ↦ by
    have hs := hβ.summable_sq
    have hle : (β (k + 2)) ^ 2 ≤ ∑' j : ℕ, (β (j + 2)) ^ 2 :=
      hs.le_tsum k fun _ _ ↦ sq_nonneg _
    rw [← pSpinCovSeries_one, h0] at hle
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  have hd_zero : ∀ s : ℝ, pSpinCovDeriv β s = 0 := fun s ↦ by
    rw [pSpinCovDeriv_def]
    simp [hzero]
  have hdd_zero : ∀ s : ℝ, pSpinCovSecondDeriv β s = 0 := fun s ↦ by
    rw [pSpinCovSecondDeriv_def]
    simp [hzero]
  have hdy : ∀ n m x, parisiDyadicBackward β ζ n m x = parisiTerminal x := by
    intro n m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      by_cases hm : m < 2 ^ n
      · simp only [parisiDyadicBackward_succ, hm, ↓reduceIte, hd_zero, sub_self]
        rw [parisiStepOp_zero_var]
        exact ih x
      · simp only [parisiDyadicBackward_succ, hm, ↓reduceIte]
        exact ih x
  have hinit : parisiInit β ζ h = Real.log (2 * Real.cosh h) := by
    have hconst : (fun n : ℕ ↦ parisiDyadicInit β ζ n h) = fun _ ↦ parisiTerminal h := by
      ext n; rw [parisiDyadicInit_def, hdy n (2 ^ n) h]
    rw [parisiInit_def, hconst, tendsto_const_nhds.limUnder_eq, parisiTerminal_def]
  rw [parisiFunctional_def, hinit]
  simp only [hdd_zero, mul_zero, zero_mul, integral_zero, sub_zero]

theorem parisiVariationalInf_const_of_cov_zero {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (h0 : pSpinCovSeries β 1 = 0) (h : ℝ) :
    parisiVariationalInf β h = Real.log (2 * Real.cosh h) := by
  have heq : parisiFunctional β h = fun _ ↦ Real.log (2 * Real.cosh h) :=
    funext (parisiFunctional_const_of_cov_zero hβ h0 h)
  rw [parisiVariationalInf_def, heq, Set.range_const, csInf_singleton]

end TruncWeights

section ParisiStabilityTrunc

private lemma lin_lower_of_deriv2_pos {g : ℝ → ℝ} (hd1 : Differentiable ℝ g)
    (hd2 : Differentiable ℝ (deriv g)) (hpos : ∀ x : ℝ, 0 < deriv (deriv g) x) (x u : ℝ) :
    g x + deriv g x * u ≤ g (x + u) := by
  let φ : ℝ → ℝ := fun t ↦ g (x + t) - g x - deriv g x * t
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφd (t : ℝ) : HasDerivAt φ (deriv g (x + t) - deriv g x) t := by
    have hg : HasDerivAt (fun s ↦ g (x + s)) (deriv g (x + t)) t := by
      have hd := (hd1 (x + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x)
      simpa [Function.comp_def] using hd
    have hlin : HasDerivAt (fun s : ℝ ↦ deriv g x * s) (deriv g x) t := by
      simpa using (hasDerivAt_id t).const_mul (deriv g x)
    exact ((hg.sub (hasDerivAt_const t (g x))).sub hlin).congr_deriv (by ring)
  have hd'_mono : Monotone (fun t : ℝ ↦ deriv g (x + t) - deriv g x) := by
    refine monotone_of_deriv_nonneg ?_ fun t ↦ ?_
    · exact (hd2.comp (differentiable_id.const_add x)).sub (differentiable_const _)
    · have h1 : HasDerivAt (fun s ↦ deriv g (x + s) - deriv g x)
          (deriv (deriv g) (x + t)) t := by
        have hd := (hd2 (x + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x)
        exact (hd.sub (hasDerivAt_const t _)).congr_deriv (by simp)
      rw [h1.deriv]; exact (hpos (x + t)).le
  have hzero : deriv g (x + 0) - deriv g x = 0 := by simp
  have hnonneg : 0 ≤ φ u := by
    rcases le_total 0 u with hu | hu
    · have hmono : MonotoneOn φ (Set.Icc 0 u) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
          (fun t _ ↦ (hφd t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hφd t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
            rw [(hφd t).deriv, ← hzero]
            exact hd'_mono (interior_subset ht).1
      simpa [hφ0] using hmono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
    · have hanti : AntitoneOn φ (Set.Icc u 0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc u 0)
          (fun t _ ↦ (hφd t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hφd t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
            rw [(hφd t).deriv, ← hzero]
            exact hd'_mono (interior_subset ht).2
      simpa [hφ0] using hanti (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  dsimp only [φ] at hnonneg; linarith

private lemma quad_upper_of_deriv2_le_one {g : ℝ → ℝ} (hd1 : Differentiable ℝ g)
    (hd2 : Differentiable ℝ (deriv g)) (hle : ∀ x : ℝ, deriv (deriv g) x ≤ 1) (x u : ℝ) :
    g (x + u) ≤ g x + deriv g x * u + (1 / 2 : ℝ) * u ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ g (x + t) - g x - deriv g x * t - (1 / 2 : ℝ) * t ^ 2
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφd (t : ℝ) : HasDerivAt φ (deriv g (x + t) - deriv g x - t) t := by
    have hg : HasDerivAt (fun s ↦ g (x + s)) (deriv g (x + t)) t := by
      have hd := (hd1 (x + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x)
      simpa [Function.comp_def] using hd
    have hlin : HasDerivAt (fun s : ℝ ↦ deriv g x * s) (deriv g x) t := by
      simpa using (hasDerivAt_id t).const_mul (deriv g x)
    have hq : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
      have hs := ((hasDerivAt_id t).pow 2).const_mul (1 / 2 : ℝ)
      exact hs.congr_deriv (by simp)
    exact (((hg.sub (hasDerivAt_const t (g x))).sub hlin).sub hq).congr_deriv (by ring)
  have hd'_anti : Antitone (fun t : ℝ ↦ deriv g (x + t) - deriv g x - t) := by
    refine antitone_of_deriv_nonpos ?_ fun t ↦ ?_
    · exact ((hd2.comp (differentiable_id.const_add x)).sub (differentiable_const _)).sub
        differentiable_id
    · have h1 : HasDerivAt (fun s ↦ deriv g (x + s) - deriv g x - s)
          (deriv (deriv g) (x + t) - 1) t := by
        have hd := (hd2 (x + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x)
        exact ((hd.sub (hasDerivAt_const t _)).sub (hasDerivAt_id t)).congr_deriv (by simp)
      rw [h1.deriv]; linarith [hle (x + t)]
  have hzero : deriv g (x + 0) - deriv g x - 0 = 0 := by simp
  have hnonpos : φ u ≤ 0 := by
    rcases le_total 0 u with hu | hu
    · have hanti : AntitoneOn φ (Set.Icc 0 u) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
          (fun t _ ↦ (hφd t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hφd t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
            rw [(hφd t).deriv, ← hzero]
            exact hd'_anti (interior_subset ht).1
      simpa [hφ0] using hanti (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
    · have hmono : MonotoneOn φ (Set.Icc u 0) :=
        monotoneOn_of_deriv_nonneg (convex_Icc u 0)
          (fun t _ ↦ (hφd t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hφd t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
            rw [(hφd t).deriv, ← hzero]
            exact hd'_anti (interior_subset ht).2
      simpa [hφ0] using hmono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  dsimp only [φ] at hnonpos; linarith

private lemma gaussianPDFReal_exp_linear_quad_eq {a b : ℝ} (hb1 : b < 1 / 2) (z : ℝ) :
    gaussianPDFReal 0 1 z * Real.exp (a * z + b * z ^ 2) =
      ((Real.sqrt (1 - 2 * b))⁻¹ * Real.exp (a ^ 2 / (2 * (1 - 2 * b)))) *
        gaussianPDFReal (a / (1 - 2 * b)) (Real.toNNReal (1 - 2 * b)⁻¹) z := by
  have hc_pos : 0 < 1 - 2 * b := by linarith
  let v' : ℝ≥0 := Real.toNNReal (1 - 2 * b)⁻¹
  let μ' : ℝ := a / (1 - 2 * b)
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [NNReal.coe_one, sub_zero, mul_one,
    Real.coe_toNNReal _ (inv_nonneg.mpr hc_pos.le)]
  have h1 : (Real.sqrt (2 * Real.pi * (1 - 2 * b)⁻¹))⁻¹ =
      Real.sqrt (1 - 2 * b) * (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, mul_inv, inv_inv, mul_comm]
  have hexp : -(z ^ 2 / 2) + (a * z + b * z ^ 2) =
      a ^ 2 / (2 * (1 - 2 * b)) + -((z - μ') ^ 2 / (2 * (1 - 2 * b)⁻¹)) := by
    dsimp only [μ']
    rw [div_eq_mul_inv ((z - a / (1 - 2 * b)) ^ 2), mul_inv, inv_inv]
    field_simp [hc_pos.ne']
    ring
  have hsqrt_sq : Real.sqrt (1 - 2 * b) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
  rw [mul_assoc, ← Real.exp_add]
  have hmul_z : -z ^ 2 / 2 + (a * z + b * z ^ 2) =
      -(z ^ 2 / 2) + (a * z + b * z ^ 2) := by ring
  rw [hmul_z, hexp, h1, Real.exp_add]
  have hinv_eq : (Real.sqrt (1 - 2 * b))⁻¹ * Real.sqrt (1 - 2 * b) = 1 :=
    inv_mul_cancel₀ hsqrt_sq
  have hz_mu : -(z - a / (1 - 2 * b)) ^ 2 / (2 * (1 - 2 * b)⁻¹) =
      -((z - μ') ^ 2 / (2 * (1 - 2 * b)⁻¹)) := by
    dsimp only [μ']; ring
  rw [hz_mu]
  calc (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (a ^ 2 / (2 * (1 - 2 * b))) *
          Real.exp (-((z - μ') ^ 2 / (2 * (1 - 2 * b)⁻¹))))
      = 1 * Real.exp (a ^ 2 / (2 * (1 - 2 * b))) *
          ((Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-((z - μ') ^ 2 / (2 * (1 - 2 * b)⁻¹)))) := by ring
    _ = ((Real.sqrt (1 - 2 * b))⁻¹ * Real.sqrt (1 - 2 * b)) *
          Real.exp (a ^ 2 / (2 * (1 - 2 * b))) *
          ((Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-((z - μ') ^ 2 / (2 * (1 - 2 * b)⁻¹)))) := by rw [hinv_eq]
    _ = _ := by ring

private lemma integrable_exp_linear_plus_quad_gaussianReal {a b : ℝ} (hb1 : b < 1 / 2) :
    Integrable (fun z : ℝ ↦ Real.exp (a * z + b * z ^ 2)) (gaussianReal 0 1) := by
  let v' : ℝ≥0 := Real.toNNReal (1 - 2 * b)⁻¹
  let μ' : ℝ := a / (1 - 2 * b)
  let c : ℝ := (Real.sqrt (1 - 2 * b))⁻¹ * Real.exp (a ^ 2 / (2 * (1 - 2 * b)))
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  have hmeas : AEStronglyMeasurable
      (fun z ↦ Real.exp (a * z + b * z ^ 2) * (gaussianPDF 0 1 z).toReal) volume := by
    have heq : (fun z ↦ Real.exp (a * z + b * z ^ 2) * (gaussianPDF 0 1 z).toReal) =
        fun z ↦ c * gaussianPDFReal μ' v' z := funext fun z ↦ by
      rw [toReal_gaussianPDF, mul_comm, gaussianPDFReal_exp_linear_quad_eq hb1 z]
    rw [heq]
    exact ((measurable_gaussianPDFReal μ' v').const_mul c).aestronglyMeasurable
  refine ((integrable_gaussianPDFReal μ' v').const_mul c).congr' hmeas
    (ae_of_all _ fun z ↦ ?_)
  rw [toReal_gaussianPDF, mul_comm (Real.exp _), gaussianPDFReal_exp_linear_quad_eq hb1 z,
    mul_comm c]

private lemma integral_exp_linear_plus_quad_gaussianReal {a b : ℝ} (hb1 : b < 1 / 2) :
    (∫ z : ℝ, Real.exp (a * z + b * z ^ 2) ∂gaussianReal 0 1) =
      (Real.sqrt (1 - 2 * b))⁻¹ * Real.exp (a ^ 2 / (2 * (1 - 2 * b))) := by
  have hc_pos : 0 < 1 - 2 * b := by linarith
  let v' : ℝ≥0 := Real.toNNReal (1 - 2 * b)⁻¹
  have hv'_ne : v' ≠ 0 := by
    intro h
    have : (v' : ℝ) = 0 := congr_arg NNReal.toReal h
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc_pos.le)] at this
    exact absurd this (inv_ne_zero hc_pos.ne')
  let μ' : ℝ := a / (1 - 2 * b)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hrew : (fun z ↦ gaussianPDFReal 0 1 z • Real.exp (a * z + b * z ^ 2)) =
      fun z ↦ ((Real.sqrt (1 - 2 * b))⁻¹ * Real.exp (a ^ 2 / (2 * (1 - 2 * b)))) *
        gaussianPDFReal μ' v' z := funext fun z ↦ by
    rw [smul_eq_mul, gaussianPDFReal_exp_linear_quad_eq hb1 z]
  rw [hrew, integral_const_mul, integral_gaussianPDFReal_eq_one μ' hv'_ne, mul_one]

private lemma parisiStepOp_delta_sub_self_le {α δ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) {g : ℝ → ℝ} (hg : ParisiStepReg 0 g) (x : ℝ) :
    0 ≤ parisiStepOp α δ g x - g x ∧ parisiStepOp α δ g x - g x ≤ 2 * δ := by
  have hint_id : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable one_le_two
  have hlo : g x ≤ parisiStepOp α δ g x := by
    have hmono := parisiStepOp_mono_alpha (v := δ) hα0 hg.lip x
    rw [parisiStepOp_zero_left] at hmono
    have hlin : ∀ z : ℝ, g x + deriv g x * (z * Real.sqrt δ) ≤ g (x + z * Real.sqrt δ) :=
      fun z ↦ lin_lower_of_deriv2_pos hg.differentiable hg.differentiable_deriv hg.deriv2_pos
        x (z * Real.sqrt δ)
    have hintL : Integrable (fun z : ℝ ↦ g x + deriv g x * (z * Real.sqrt δ))
        (gaussianReal 0 1) :=
      (integrable_const _).add ((hint_id.mul_const _).const_mul _)
    have hint_eq :
        ∫ z : ℝ, (g x + deriv g x * (z * Real.sqrt δ)) ∂gaussianReal 0 1 = g x := by
      have hsum := integral_add (integrable_const (g x))
        (((hint_id.mul_const (Real.sqrt δ)).const_mul (deriv g x) :
          Integrable (fun z : ℝ ↦ deriv g x * (z * Real.sqrt δ)) (gaussianReal 0 1)))
      simp only [integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_mul_const, integral_id_gaussianReal, zero_mul, mul_zero, add_zero] at hsum
      exact hsum
    exact (hint_eq ▸ integral_mono hintL (integrable_stepOp_fn hg.lip δ x) hlin).trans hmono
  have hhi : parisiStepOp α δ g x ≤ g x + 2 * δ := by
    by_cases hpos : 0 < α
    · simp only [parisiStepOp_def, hpos, ↓reduceIte, parisiLogMoment_def]
      have hquad (z : ℝ) : Real.exp (α * g (x + z * Real.sqrt δ)) ≤
          Real.exp (α * g x) *
            Real.exp ((α * deriv g x * Real.sqrt δ) * z + (α * δ / 2) * z ^ 2) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hq := quad_upper_of_deriv2_le_one hg.differentiable hg.differentiable_deriv
          (fun y ↦ hg.deriv2_le_one le_rfl y) x (z * Real.sqrt δ)
        have hsq : (z * Real.sqrt δ) ^ 2 = δ * z ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hδ0]; ring
        rw [hsq] at hq
        nlinarith [mul_le_mul_of_nonneg_left hq hα0]
      have hb1 : α * δ / 2 < 1 / 2 := by nlinarith
      have hc_pos : 0 < 1 - 2 * (α * δ / 2) := by linarith
      have hintR : Integrable (fun z : ℝ ↦ Real.exp (α * g x) *
          Real.exp ((α * deriv g x * Real.sqrt δ) * z + (α * δ / 2) * z ^ 2))
          (gaussianReal 0 1) :=
        (integrable_exp_linear_plus_quad_gaussianReal hb1).const_mul _
      have hmono := integral_mono (integrable_exp_stepOp_fn hg.lip α δ x) hintR hquad
      rw [integral_const_mul, integral_exp_linear_plus_quad_gaussianReal hb1] at hmono
      have hZpos : 0 < ∫ z : ℝ, Real.exp (α * g (x + z * Real.sqrt δ)) ∂gaussianReal 0 1 :=
        integral_exp_pos_of_integrable (integrable_exp_stepOp_fn hg.lip α δ x)
      have hlog := Real.log_le_log hZpos hmono
      have hrhsPos : 0 < (Real.sqrt (1 - 2 * (α * δ / 2)))⁻¹ *
          Real.exp ((α * deriv g x * Real.sqrt δ) ^ 2 / (2 * (1 - 2 * (α * δ / 2)))) := by
        positivity
      rw [Real.log_mul (Real.exp_ne_zero _) hrhsPos.ne', Real.log_exp,
        Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr hc_pos).ne') (Real.exp_ne_zero _),
        Real.log_inv, Real.log_sqrt hc_pos.le, Real.log_exp] at hlog
      have h1_eq : 1 - 2 * (α * δ / 2) = 1 - α * δ := by ring
      rw [h1_eq] at hlog
      have hαδ : α * δ ≤ 1 / 2 := by nlinarith
      have hlog_inv : -(Real.log (1 - α * δ) / 2) ≤ α * δ := by
        have hpos1 : 0 < 1 - α * δ := by linarith
        have hl : -Real.log (1 - α * δ) ≤ 2 * (α * δ) := by
          rw [← Real.log_inv]
          refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos1)).trans ?_
          have hdiv : (1 - α * δ)⁻¹ - 1 = (α * δ) / (1 - α * δ) := by
            field_simp [hpos1.ne']; ring
          rw [hdiv, div_le_iff₀ hpos1]
          nlinarith [mul_nonneg hα0 hδ0, hαδ]
        linarith
      have hquad_bd : (α * deriv g x * Real.sqrt δ) ^ 2 / (2 * (1 - α * δ)) ≤ α * δ := by
        have hder_sq : deriv g x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (hg.abs_deriv_le x)
        have hnum : (α * deriv g x * Real.sqrt δ) ^ 2 = α ^ 2 * deriv g x ^ 2 * δ := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hδ0]
        rw [hnum, div_le_iff₀ (by linarith)]
        have h1 : α ^ 2 * deriv g x ^ 2 * δ ≤ α * δ := by
          have ha : α ^ 2 ≤ α := by nlinarith
          have had : α ^ 2 * deriv g x ^ 2 ≤ α := by nlinarith [sq_nonneg α]
          exact (mul_le_mul_of_nonneg_right had hδ0).trans_eq (by ring)
        nlinarith [mul_nonneg hα0 hδ0, hαδ]
      have hsum : α * g x + (-(Real.log (1 - α * δ) / 2) +
          (α * deriv g x * Real.sqrt δ) ^ 2 / (2 * (1 - α * δ))) ≤ α * (g x + 2 * δ) := by
        linarith
      have hmul := (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hα0)).trans
        (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hα0))
      rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
    · have hα0' : α = 0 := le_antisymm (not_lt.mp hpos) hα0
      subst hα0'
      rw [parisiStepOp_zero_left]
      have hquad (z : ℝ) : g (x + z * Real.sqrt δ) ≤ g x + deriv g x * (z * Real.sqrt δ) +
          (1 / 2 : ℝ) * (δ * z ^ 2) := by
        have hq := quad_upper_of_deriv2_le_one hg.differentiable hg.differentiable_deriv
          (fun y ↦ hg.deriv2_le_one le_rfl y) x (z * Real.sqrt δ)
        rwa [mul_pow, Real.sq_sqrt hδ0, mul_comm (z ^ 2) δ] at hq
      have hintR : Integrable (fun z : ℝ ↦ g x + deriv g x * (z * Real.sqrt δ) +
          (1 / 2 : ℝ) * (δ * z ^ 2)) (gaussianReal 0 1) :=
        ((integrable_const _).add ((hint_id.mul_const _).const_mul _)).add
          (((memLp_id_gaussianReal 2).integrable_sq.const_mul _).const_mul _)
      have hmono := integral_mono (integrable_stepOp_fn hg.lip δ x) hintR hquad
      have hint_sq : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
        have hv := variance_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_integral measurable_id.aemeasurable] at hv
        simpa using hv
      have hint_eq : ∫ z : ℝ, (g x + deriv g x * (z * Real.sqrt δ) +
          (1 / 2 : ℝ) * (δ * z ^ 2)) ∂gaussianReal 0 1 = g x + δ / 2 := by
        have hi1 : Integrable (fun _ : ℝ ↦ g x) (gaussianReal 0 1) := integrable_const _
        have hi2 : Integrable (fun z : ℝ ↦ deriv g x * (z * Real.sqrt δ))
            (gaussianReal 0 1) := (hint_id.mul_const _).const_mul _
        have hi3 : Integrable (fun z : ℝ ↦ (1 / 2 : ℝ) * (δ * z ^ 2))
            (gaussianReal 0 1) :=
          ((memLp_id_gaussianReal 2).integrable_sq.const_mul δ).const_mul (1 / 2)
        have hsum1 : ∫ z : ℝ, (g x + deriv g x * (z * Real.sqrt δ) +
            (1 / 2 : ℝ) * (δ * z ^ 2)) ∂gaussianReal 0 1 =
            (∫ z : ℝ, (g x + deriv g x * (z * Real.sqrt δ)) ∂gaussianReal 0 1) +
              ∫ z : ℝ, ((1 / 2 : ℝ) * (δ * z ^ 2)) ∂gaussianReal 0 1 :=
          integral_add (hi1.add hi2) hi3
        have hsum2 : ∫ z : ℝ, (g x + deriv g x * (z * Real.sqrt δ)) ∂gaussianReal 0 1 =
            (∫ _ : ℝ, g x ∂gaussianReal 0 1) +
              ∫ z : ℝ, deriv g x * (z * Real.sqrt δ) ∂gaussianReal 0 1 :=
          integral_add hi1 hi2
        rw [hsum1, hsum2]
        simp only [integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_mul_const, integral_id_gaussianReal, zero_mul, mul_zero, add_zero, hint_sq]
        ring
      rw [hint_eq] at hmono
      linarith
  exact ⟨by linarith, by linarith⟩

private lemma abs_parisiStepOp_add_le {α v δ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hv : 0 ≤ v) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) {f : ℝ → ℝ}
    (hf : ParisiStepReg α f) (x : ℝ) :
    |parisiStepOp α (v + δ) f x - parisiStepOp α v f x| ≤ 2 * δ := by
  rw [add_comm v δ, ← parisiStepOp_semigroup hδ0 hv hf.lip]
  have hreg : ParisiStepReg 0 (parisiStepOp α v f) :=
    (parisiStepReg_parisiStepOp hα0 v hf).mono_alpha hα0
  have hb := parisiStepOp_delta_sub_self_le hα0 hα1 hδ0 hδ1 hreg x
  rw [abs_of_nonneg hb.1]
  exact hb.2

private lemma parisiStepReg_parisiDyadicBackward_top' {β : ℕ → ℝ}
    (_hβ : IsAdmissiblePSpinWeights β) (ζ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n) :
    ParisiStepReg (parisiCDF ζ (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n))
      (parisiDyadicBackward β ζ n m) := by
  induction m with
  | zero =>
    have hq1 : (((2 ^ n - 0 : ℕ) : ℝ) / (2 : ℝ) ^ n) = 1 := by simp
    rw [hq1, parisiDyadicBackward_zero]
    exact parisiStepReg_parisiTerminal (parisiCDF_le_one ζ 1)
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
    simp only [parisiDyadicBackward_succ, hlt, ↓reduceIte]
    set r : ℕ := 2 ^ n - 1 - m
    have hr_le : r ≤ 2 ^ n - m := by omega
    have hq_le : (r : ℝ) / (2 : ℝ) ^ n ≤ ((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      gcongr
    have hα_le : parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n) ≤
        parisiCDF ζ (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) := parisiCDF_mono ζ hq_le
    have hf_reg := (ih (Nat.le_of_lt hlt)).mono_alpha hα_le
    have hreg_step := parisiStepReg_parisiStepOp (parisiCDF_nonneg ζ _)
      (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) hf_reg
    simpa [show 2 ^ n - (m + 1) = r by omega] using hreg_step

private lemma parisiStepReg_parisiDyadicBackward' {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (ζ : ParisiMeasure) (n m : ℕ) :
    ParisiStepReg 0 (parisiDyadicBackward β ζ n m) := by
  induction m with
  | zero => exact parisiStepReg_parisiTerminal zero_le_one
  | succ m ih =>
    by_cases hm : m < 2 ^ n
    · exact (parisiStepReg_parisiDyadicBackward_top' hβ ζ n (m + 1) hm).mono_alpha
        (parisiCDF_nonneg _ _)
    · simp only [parisiDyadicBackward_succ, hm, ↓reduceIte]; exact ih

private lemma abs_parisiDyadicBackward_βTrunc_sub_le {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (ζ : ParisiMeasure) (K n m : ℕ) (hm : m ≤ 2 ^ n)
    (hsmall : pSpinCovDeriv (βTail K β) 1 ≤ 1 / 2) (x : ℝ) :
    |parisiDyadicBackward β ζ n m x - parisiDyadicBackward (βTrunc K β) ζ n m x| ≤
      2 * (pSpinCovDeriv (βTail K β) 1 -
        pSpinCovDeriv (βTail K β) (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
    simp only [parisiDyadicBackward_succ, hlt, ↓reduceIte]
    set r : ℕ := 2 ^ n - 1 - m
    set qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    set qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    have hq_nn : 0 ≤ qR := by positivity
    have hqR_next : qR ≤ qNext := by
      dsimp only [qR, qNext]; gcongr; exact_mod_cast Nat.le_succ r
    have hqNext_le : qNext ≤ 1 := by
      dsimp only [qNext]; rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
    have hqNext_m : (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) = qNext := by
      dsimp only [qNext]; congr 1; norm_cast; omega
    have hqR_m1 : (((2 ^ n - (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) = qR := by
      dsimp only [qR]; congr 1; norm_cast; omega
    have hmemR : qR ∈ Set.Icc (0 : ℝ) 1 := ⟨hq_nn, hqR_next.trans hqNext_le⟩
    have hmemN : qNext ∈ Set.Icc (0 : ℝ) 1 := ⟨hq_nn.trans hqR_next, hqNext_le⟩
    have hv_trunc : 0 ≤ pSpinCovDeriv (βTrunc K β) qNext - pSpinCovDeriv (βTrunc K β) qR :=
      sub_nonneg.mpr (monotoneOn_pSpinCovDeriv (hβ.βTrunc K) hmemR hmemN hqR_next)
    have hδ_nn : 0 ≤ pSpinCovDeriv (βTail K β) qNext - pSpinCovDeriv (βTail K β) qR :=
      sub_nonneg.mpr (monotoneOn_pSpinCovDeriv (hβ.βTail K) hmemR hmemN hqR_next)
    have hv_add : pSpinCovDeriv β qNext - pSpinCovDeriv β qR =
        (pSpinCovDeriv (βTrunc K β) qNext - pSpinCovDeriv (βTrunc K β) qR) +
          (pSpinCovDeriv (βTail K β) qNext - pSpinCovDeriv (βTail K β) qR) := by
      have h1 := pSpinCovDeriv_βTrunc_add_βTail hβ K
        (abs_le.mpr ⟨by linarith [hmemR.1], hmemR.2⟩)
      have h2 := pSpinCovDeriv_βTrunc_add_βTail hβ K
        (abs_le.mpr ⟨by linarith [hmemN.1], hmemN.2⟩)
      linarith
    have hδ_le : pSpinCovDeriv (βTail K β) qNext - pSpinCovDeriv (βTail K β) qR ≤ 1 / 2 := by
      have h1 := monotoneOn_pSpinCovDeriv (hβ.βTail K) hmemN ⟨zero_le_one, le_rfl⟩ hqNext_le
      have h0 : 0 ≤ pSpinCovDeriv (βTail K β) qR := by
        rw [← pSpinCovDeriv_zero_right (βTail K β)]
        exact monotoneOn_pSpinCovDeriv (hβ.βTail K) ⟨le_rfl, zero_le_one⟩ hmemR hq_nn
      linarith
    have hreg1 := parisiStepReg_parisiDyadicBackward' hβ ζ n m
    have hreg2 : ParisiStepReg (parisiCDF ζ qR) (parisiDyadicBackward (βTrunc K β) ζ n m) :=
      (parisiStepReg_parisiDyadicBackward_top' (hβ.βTrunc K) ζ n m hlt.le).mono_alpha
        (by rw [hqNext_m]; exact parisiCDF_mono ζ hqR_next)
    have htri := abs_sub_le
      (parisiStepOp (parisiCDF ζ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR)
        (parisiDyadicBackward β ζ n m) x)
      (parisiStepOp (parisiCDF ζ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR)
        (parisiDyadicBackward (βTrunc K β) ζ n m) x)
      (parisiStepOp (parisiCDF ζ qR)
        (pSpinCovDeriv (βTrunc K β) qNext - pSpinCovDeriv (βTrunc K β) qR)
        (parisiDyadicBackward (βTrunc K β) ζ n m) x)
    have ha := abs_parisiStepOp_sub_le (α := parisiCDF ζ qR)
      (v := pSpinCovDeriv β qNext - pSpinCovDeriv β qR) hreg1.lip hreg2.lip
      (fun y ↦ ih (Nat.le_of_lt hlt) y) x
    rw [hqNext_m] at ha
    have hb : |parisiStepOp (parisiCDF ζ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR)
          (parisiDyadicBackward (βTrunc K β) ζ n m) x -
        parisiStepOp (parisiCDF ζ qR)
          (pSpinCovDeriv (βTrunc K β) qNext - pSpinCovDeriv (βTrunc K β) qR)
          (parisiDyadicBackward (βTrunc K β) ζ n m) x| ≤
        2 * (pSpinCovDeriv (βTail K β) qNext - pSpinCovDeriv (βTail K β) qR) := by
      rw [hv_add]
      exact abs_parisiStepOp_add_le (parisiCDF_nonneg ζ qR) (parisiCDF_le_one ζ qR)
        hv_trunc hδ_nn hδ_le hreg2 x
    rw [hqR_m1]
    linarith

lemma abs_parisiInit_βTrunc_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (K : ℕ) (hsmall : pSpinCovDeriv (βTail K β) 1 ≤ 1 / 2) (x : ℝ) :
    |parisiInit β ζ x - parisiInit (βTrunc K β) ζ x| ≤
      2 * pSpinCovDeriv (βTail K β) 1 := by
  have ht :
      Tendsto (fun n ↦ |parisiDyadicInit β ζ n x - parisiDyadicInit (βTrunc K β) ζ n x|)
        atTop (𝓝 |parisiInit β ζ x - parisiInit (βTrunc K β) ζ x|) :=
    ((tendsto_parisiDyadicInit hβ ζ x).sub (tendsto_parisiDyadicInit (hβ.βTrunc K) ζ x)).abs
  refine le_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
  have hbd := abs_parisiDyadicBackward_βTrunc_sub_le hβ ζ K n (2 ^ n) le_rfl hsmall x
  have h0 : (((2 ^ n - 2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n) = 0 := by simp
  rw [h0, pSpinCovDeriv_zero_right, sub_zero] at hbd
  simpa [parisiDyadicInit_def] using hbd

private lemma pSpinCovSecondDeriv_le_one_loc {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pSpinCovSecondDeriv β t ≤ pSpinCovSecondDeriv β 1 := by
  rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def]
  refine (hβ.summable_covSecondDeriv (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).tsum_le_tsum
    (fun k ↦ ?_) (hβ.summable_covSecondDeriv (by norm_num))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 k) (by positivity)

lemma abs_parisiFunctional_βTrunc_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (h : ℝ) (ζ : ParisiMeasure) (K : ℕ) (hsmall : pSpinCovDeriv (βTail K β) 1 ≤ 1 / 2) :
    |parisiFunctional β h ζ - parisiFunctional (βTrunc K β) h ζ| ≤
      2 * pSpinCovDeriv (βTail K β) 1 + (1 / 2) * pSpinCovTheta (βTail K β) 1 := by
  rw [parisiFunctional_def, parisiFunctional_def]
  have hint_t {γ : ℕ → ℝ} (hγ : IsAdmissiblePSpinWeights γ) : IntegrableOn
      (fun t : ℝ ↦ t * pSpinCovSecondDeriv γ t * parisiCDF ζ t) (Set.Icc 0 1) volume := by
    have hm : Measurable (parisiCDF ζ) := Monotone.measurable fun _ _ h ↦ parisiCDF_mono ζ h
    have hcont : ContinuousOn (fun t ↦ t * pSpinCovSecondDeriv γ t) (Set.Icc 0 1) :=
      continuousOn_id.mul ((continuousOn_pSpinCovSecondDeriv hγ).mono
        (Set.Icc_subset_Icc (by norm_num) le_rfl))
    refine (integrableOn_const (C := pSpinCovSecondDeriv γ 1)
      (hs := measure_Icc_lt_top.ne)).mono'
      ((hcont.aestronglyMeasurable measurableSet_Icc).mul hm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht.1,
      abs_of_nonneg (pSpinCovSecondDeriv_nonneg ht.1), abs_of_nonneg (parisiCDF_nonneg ζ t)]
    calc t * pSpinCovSecondDeriv γ t * parisiCDF ζ t
        ≤ 1 * pSpinCovSecondDeriv γ 1 * 1 :=
          mul_le_mul (mul_le_mul ht.2 (pSpinCovSecondDeriv_le_one_loc hγ ht)
            (pSpinCovSecondDeriv_nonneg ht.1) zero_le_one)
            (parisiCDF_le_one ζ t) (parisiCDF_nonneg ζ t)
            (mul_nonneg zero_le_one (pSpinCovSecondDeriv_nonneg (β := γ) zero_le_one))
      _ = pSpinCovSecondDeriv γ 1 := by ring
  have hint_tail : IntegrableOn
      (fun t : ℝ ↦ t * pSpinCovSecondDeriv (βTail K β) t) (Set.Icc 0 1) volume := by
    have hcont : ContinuousOn (fun t ↦ t * pSpinCovSecondDeriv (βTail K β) t) (Set.Icc 0 1) :=
      continuousOn_id.mul ((continuousOn_pSpinCovSecondDeriv (hβ.βTail K)).mono
        (Set.Icc_subset_Icc (by norm_num) le_rfl))
    exact hcont.integrableOn_Icc
  have hsub_eq :
      (∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ t) -
        (∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv (βTrunc K β) t * parisiCDF ζ t) =
      ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv (βTail K β) t * parisiCDF ζ t := by
    rw [← integral_sub (hint_t hβ) (hint_t (hβ.βTrunc K))]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have hsplit := pSpinCovSecondDeriv_βTrunc_add_βTail hβ K
      (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
    linear_combination parisiCDF ζ t * t * hsplit.symm
  have hint_nonneg : 0 ≤ ∫ t in Set.Icc (0 : ℝ) 1,
      t * pSpinCovSecondDeriv (βTail K β) t * parisiCDF ζ t :=
    setIntegral_nonneg measurableSet_Icc fun t ht ↦
      mul_nonneg (mul_nonneg ht.1 (pSpinCovSecondDeriv_nonneg ht.1)) (parisiCDF_nonneg ζ t)
  have hint_le : (∫ t in Set.Icc (0 : ℝ) 1,
      t * pSpinCovSecondDeriv (βTail K β) t * parisiCDF ζ t) ≤
        pSpinCovTheta (βTail K β) 1 := by
    refine (setIntegral_mono_on (hint_t (hβ.βTail K)) hint_tail measurableSet_Icc
      fun t ht ↦ ?_).trans_eq ?_
    · exact mul_le_of_le_one_right (mul_nonneg ht.1 (pSpinCovSecondDeriv_nonneg ht.1))
        (parisiCDF_le_one ζ t)
    · rw [integral_mul_pSpinCovSecondDeriv_Icc (hβ.βTail K), pSpinCovTheta_def]; ring
  have hinit := abs_parisiInit_βTrunc_sub_le hβ ζ K hsmall h
  have hdiff_int :
      |(1 / 2 : ℝ) *
          (∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ t) -
        (1 / 2 : ℝ) * (∫ t in Set.Icc (0 : ℝ) 1,
          t * pSpinCovSecondDeriv (βTrunc K β) t * parisiCDF ζ t)| ≤
        (1 / 2) * pSpinCovTheta (βTail K β) 1 := by
    rw [← mul_sub, hsub_eq, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hint_nonneg]
    exact mul_le_mul_of_nonneg_left hint_le (by positivity)
  have htri : |(parisiInit β ζ h - (1 / 2) * ∫ t in Set.Icc (0 : ℝ) 1,
        t * pSpinCovSecondDeriv β t * parisiCDF ζ t) -
      (parisiInit (βTrunc K β) ζ h - (1 / 2) * ∫ t in Set.Icc (0 : ℝ) 1,
        t * pSpinCovSecondDeriv (βTrunc K β) t * parisiCDF ζ t)| ≤
      |parisiInit β ζ h - parisiInit (βTrunc K β) ζ h| +
        |(1 / 2 : ℝ) *
            (∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ t) -
          (1 / 2 : ℝ) * (∫ t in Set.Icc (0 : ℝ) 1,
            t * pSpinCovSecondDeriv (βTrunc K β) t * parisiCDF ζ t)| := by
    have heq : (parisiInit β ζ h - (1 / 2) * ∫ t in Set.Icc (0 : ℝ) 1,
          t * pSpinCovSecondDeriv β t * parisiCDF ζ t) -
        (parisiInit (βTrunc K β) ζ h - (1 / 2) * ∫ t in Set.Icc (0 : ℝ) 1,
          t * pSpinCovSecondDeriv (βTrunc K β) t * parisiCDF ζ t) =
        (parisiInit β ζ h - parisiInit (βTrunc K β) ζ h) -
          ((1 / 2 : ℝ) * (∫ t in Set.Icc (0 : ℝ) 1,
              t * pSpinCovSecondDeriv β t * parisiCDF ζ t) -
            (1 / 2 : ℝ) * (∫ t in Set.Icc (0 : ℝ) 1,
              t * pSpinCovSecondDeriv (βTrunc K β) t * parisiCDF ζ t)) := by ring
    rw [heq]; exact abs_sub _ _
  linarith

lemma bddBelow_range_parisiFunctional {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (h : ℝ) : BddBelow (Set.range (parisiFunctional β h)) := by
  rw [← Set.image_univ]
  exact (isCompact_univ.image (continuous_parisiFunctional hβ h)).bddBelow

lemma abs_parisiVariationalInf_βTrunc_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (h : ℝ) (K : ℕ) (hsmall : pSpinCovDeriv (βTail K β) 1 ≤ 1 / 2) :
    |parisiVariationalInf β h - parisiVariationalInf (βTrunc K β) h| ≤
      2 * pSpinCovDeriv (βTail K β) 1 + (1 / 2) * pSpinCovTheta (βTail K β) 1 := by
  let C : ℝ := 2 * pSpinCovDeriv (βTail K β) 1 + (1 / 2) * pSpinCovTheta (βTail K β) 1
  have hbd : ∀ ζ : ParisiMeasure,
      |parisiFunctional β h ζ - parisiFunctional (βTrunc K β) h ζ| ≤ C :=
    fun ζ ↦ abs_parisiFunctional_βTrunc_sub_le hβ h ζ K hsmall
  have hne : (Set.range (parisiFunctional β h)).Nonempty := ⟨_, ⟨parisiDiracZero, rfl⟩⟩
  have hneK : (Set.range (parisiFunctional (βTrunc K β) h)).Nonempty :=
    ⟨_, ⟨parisiDiracZero, rfl⟩⟩
  have hbb := bddBelow_range_parisiFunctional hβ h
  have hbbK := bddBelow_range_parisiFunctional (hβ.βTrunc K) h
  rw [parisiVariationalInf_def, parisiVariationalInf_def, abs_le]
  change -C ≤ sInf (Set.range (parisiFunctional β h)) -
      sInf (Set.range (parisiFunctional (βTrunc K β) h)) ∧
    sInf (Set.range (parisiFunctional β h)) -
      sInf (Set.range (parisiFunctional (βTrunc K β) h)) ≤ C
  constructor
  · have hle : sInf (Set.range (parisiFunctional (βTrunc K β) h)) - C ≤
        sInf (Set.range (parisiFunctional β h)) := by
      refine le_csInf hne ?_
      rintro _ ⟨ζ, rfl⟩
      have h1 := csInf_le hbbK ⟨ζ, rfl⟩
      have h2 := (abs_le.mp (hbd ζ)).1
      linarith
    linarith
  · have hle : sInf (Set.range (parisiFunctional β h)) - C ≤
        sInf (Set.range (parisiFunctional (βTrunc K β) h)) := by
      refine le_csInf hneK ?_
      rintro _ ⟨ζ, rfl⟩
      have h1 := csInf_le hbb ⟨ζ, rfl⟩
      have h2 := (abs_le.mp (hbd ζ)).2
      linarith
    linarith

theorem tendsto_parisiVariationalInf_βTrunc {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (h : ℝ) :
    Tendsto (fun K : ℕ ↦ parisiVariationalInf (βTrunc K β) h) atTop
      (𝓝 (parisiVariationalInf β h)) := by
  have hsmall_ev : ∀ᶠ K in atTop, pSpinCovDeriv (βTail K β) 1 ≤ 1 / 2 :=
    (tendsto_pSpinCovDeriv_βTail_one hβ).eventually (ge_mem_nhds (by norm_num))
  have htheta : Tendsto (fun K : ℕ ↦ pSpinCovTheta (βTail K β) 1) atTop (𝓝 0) := by
    have heq : (fun K : ℕ ↦ pSpinCovTheta (βTail K β) 1) =
        fun K ↦ pSpinCovDeriv (βTail K β) 1 - pSpinCovSeries (βTail K β) 1 := by
      ext K; simp [pSpinCovTheta_def]
    rw [heq]
    simpa [sub_self] using (tendsto_pSpinCovDeriv_βTail_one hβ).sub
      (tendsto_pSpinCovSeries_βTail_one hβ)
  have hC : Tendsto
      (fun K : ℕ ↦ 2 * pSpinCovDeriv (βTail K β) 1 + (1 / 2) * pSpinCovTheta (βTail K β) 1)
      atTop (𝓝 0) := by
    have hC0 := ((tendsto_pSpinCovDeriv_βTail_one hβ).const_mul 2).add (htheta.const_mul (1 / 2))
    rwa [mul_zero, mul_zero, add_zero] at hC0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hsmall_ev
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hC) ε hε
  refine ⟨max K₁ K₂, fun K hK ↦ ?_⟩
  have hle :=
    abs_parisiVariationalInf_βTrunc_sub_le hβ h K (hK₁ K (le_trans (le_max_left _ _) hK))
  have hCε := hK₂ K (le_trans (le_max_right _ _) hK)
  rw [Real.dist_eq, sub_zero] at hCε
  rw [Real.dist_eq, abs_sub_comm]
  have hC_nn : 0 ≤ 2 * pSpinCovDeriv (βTail K β) 1 + (1 / 2) * pSpinCovTheta (βTail K β) 1 :=
    le_trans (abs_nonneg _) hle
  rw [abs_of_nonneg hC_nn] at hCε
  exact hle.trans_lt hCε

end ParisiStabilityTrunc

end ProbabilityTheory
