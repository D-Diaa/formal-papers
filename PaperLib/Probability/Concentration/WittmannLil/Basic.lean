module

public import PaperLib.Probability.Independence.KolmogorovMaximal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.KatzPetrov

/-!
# Wittmann's Iterated-Logarithm Scale, Variance Subsequences, and Truncation Bounds

Foundational definitions and analytic-probabilistic estimates for Wittmann's general law of the
iterated logarithm:

1. **Wittmann iterated-logarithm scale**: `ProbabilityTheory.wittmannScale` defining
   `√(2 * sSq n * log (log (sSq n)))`, together with iterated-logarithm positivity and monotonicity
   above `exp (exp 1)`.
2. **Cumulative-variance ratio limit and geometric subsequences**: convergence
   `sSq (n + 1) / sSq n → 1` from `limsup (√(sSq (n + 1)) / √(sSq n)) ≤ 1`, and construction of
   geometric index subsequences `nSeq k` satisfying `ρ ^ (2 * k) ≤ sSq (nSeq k)` and eventually
   `sSq (nSeq k) ≤ ρ ^ (2 * k + 1)` and `nSeq k < nSeq (k + 1)`.
3. **Centered closed-ball truncation and block-prefix summability**:
   `ProbabilityTheory.truncClosedBallCentered` centering `MeasureTheory.truncClosedBall` by
   its expectation,
   tail/shift/second-moment/`(2 + α)` moment bounds, summability of block-prefix `(2 + α)` ratios
   via finite double-sum swapping, and pointwise subsequence scale-ratio comparison.

## Main declarations

- `ProbabilityTheory.one_lt_log_log_of_exp_exp_one_lt`,
  `ProbabilityTheory.log_log_mono_of_exp_exp_one_lt`,
  `ProbabilityTheory.wittmannScale`, `ProbabilityTheory.wittmannScale_def`,
  `ProbabilityTheory.wittmannScale_zero`, `ProbabilityTheory.wittmannScale_nonneg`,
  `ProbabilityTheory.wittmannScale_pos_of_exp_exp_one_lt`,
  `ProbabilityTheory.sq_wittmannScale_of_exp_exp_one_lt`,
  `ProbabilityTheory.wittmannScale_mono_of_exp_exp_one_lt`,
  `ProbabilityTheory.monotone_wittmannScale_of_exp_exp_one_lt`.
- `ProbabilityTheory.tendsto_div_succ_of_limsup_sqrt_div_le_one`,
  `ProbabilityTheory.exists_geometric_subseq_of_tendsto_div_succ`,
  `ProbabilityTheory.exists_geometric_subseq_of_limsup_sqrt_div_le_one`.
- `ProbabilityTheory.integrable_of_ae_abs_le`,
  `ProbabilityTheory.truncClosedBallCentered`, `ProbabilityTheory.truncClosedBallCentered_def`,
  `ProbabilityTheory.truncClosedBallCentered_apply`,
  `ProbabilityTheory.measurable_truncClosedBallCentered`,
  `ProbabilityTheory.iIndepFun.truncClosedBallCentered_comp`,
  `ProbabilityTheory.truncClosedBallCentered_bounds`,
  `ProbabilityTheory.summable_wittmann_block_prefix_rpow`,
  `ProbabilityTheory.wittmannScale_subseq_ratio_le`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### 1. Wittmann iterated-logarithm scale -/

section WittmannScale

/-- Whenever `Real.exp (Real.exp 1) < x`, the iterated logarithm satisfies
`1 < Real.log (Real.log x)`. -/
theorem one_lt_log_log_of_exp_exp_one_lt {x : ℝ} (hx : Real.exp (Real.exp 1) < x) :
    1 < Real.log (Real.log x) := by
  have hlog : Real.exp 1 < Real.log x :=
    (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hx)).mpr hx
  exact (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos 1) hlog)).mpr hlog

/-- Monotonicity of `x ↦ Real.log (Real.log x)` on `(Real.exp (Real.exp 1), ∞)`. -/
theorem log_log_mono_of_exp_exp_one_lt {x y : ℝ} (hx : Real.exp (Real.exp 1) < x)
    (hxy : x ≤ y) : Real.log (Real.log x) ≤ Real.log (Real.log y) := by
  have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx
  have hlog_x : Real.exp 1 < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr hx
  exact Real.log_le_log (lt_trans (Real.exp_pos 1) hlog_x) (Real.log_le_log hx_pos hxy)

/-- Wittmann's iterated-logarithm normalizing scale
`√(2 * sSq n * log (log (sSq n)))` associated with a cumulative variance sequence `sSq : ℕ → ℝ`. -/
noncomputable def wittmannScale (sSq : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 * sSq n * Real.log (Real.log (sSq n)))

/-- Definitional unfolding of `ProbabilityTheory.wittmannScale`. -/
theorem wittmannScale_def (sSq : ℕ → ℝ) (n : ℕ) :
    wittmannScale sSq n = Real.sqrt (2 * sSq n * Real.log (Real.log (sSq n))) := by rfl

/-- `ProbabilityTheory.wittmannScale` vanishes on the identically zero variance sequence. -/
@[simp, grind =]
theorem wittmannScale_zero (n : ℕ) : wittmannScale 0 n = 0 := by simp [wittmannScale_def]

/-- `ProbabilityTheory.wittmannScale` is everywhere nonnegative. -/
theorem wittmannScale_nonneg (sSq : ℕ → ℝ) (n : ℕ) : 0 ≤ wittmannScale sSq n :=
  Real.sqrt_nonneg _

/-- Whenever `Real.exp (Real.exp 1) < sSq n`, `ProbabilityTheory.wittmannScale sSq n` is strictly
positive. -/
theorem wittmannScale_pos_of_exp_exp_one_lt {sSq : ℕ → ℝ} {n : ℕ}
    (h : Real.exp (Real.exp 1) < sSq n) : 0 < wittmannScale sSq n := by
  rw [wittmannScale_def]
  have hs_pos : 0 < sSq n := lt_trans (Real.exp_pos _) h
  have hll_pos : 0 < Real.log (Real.log (sSq n)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_exp_exp_one_lt h)
  exact Real.sqrt_pos.mpr (by positivity)

/-- Whenever `Real.exp (Real.exp 1) < sSq n`, squaring `wittmannScale sSq n` recovers
`2 * sSq n * Real.log (Real.log (sSq n))`. -/
theorem sq_wittmannScale_of_exp_exp_one_lt {sSq : ℕ → ℝ} {n : ℕ}
    (h : Real.exp (Real.exp 1) < sSq n) :
    wittmannScale sSq n ^ 2 = 2 * sSq n * Real.log (Real.log (sSq n)) := by
  rw [wittmannScale_def]
  have hs_pos : 0 < sSq n := lt_trans (Real.exp_pos _) h
  have hll_pos : 0 < Real.log (Real.log (sSq n)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_exp_exp_one_lt h)
  exact Real.sq_sqrt (by positivity)

/-- Pointwise monotonicity of `ProbabilityTheory.wittmannScale` above `Real.exp (Real.exp 1)`. -/
theorem wittmannScale_mono_of_exp_exp_one_lt {sSq : ℕ → ℝ} {m n : ℕ}
    (hm : Real.exp (Real.exp 1) < sSq m) (hmn : sSq m ≤ sSq n) :
    wittmannScale sSq m ≤ wittmannScale sSq n := by
  rw [wittmannScale_def, wittmannScale_def]
  have hll_pos : 0 < Real.log (Real.log (sSq m)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_exp_exp_one_lt hm)
  have hsm_pos : 0 < sSq m := lt_trans (Real.exp_pos _) hm
  exact Real.sqrt_le_sqrt
    (mul_le_mul (by linarith) (log_log_mono_of_exp_exp_one_lt hm hmn) hll_pos.le (by linarith))

/-- Global monotonicity of `ProbabilityTheory.wittmannScale` when `sSq` is monotone and starts
above `Real.exp (Real.exp 1)`. -/
theorem monotone_wittmannScale_of_exp_exp_one_lt {sSq : ℕ → ℝ} (hmono : Monotone sSq)
    (h0 : Real.exp (Real.exp 1) < sSq 0) : Monotone (wittmannScale sSq) :=
  fun m _ hmn ↦ wittmannScale_mono_of_exp_exp_one_lt
    (h0.trans_le (hmono (Nat.zero_le m))) (hmono hmn)

end WittmannScale

/-! ### 2. Cumulative-variance ratio limit and geometric subsequences -/

section VarianceSubsequences

/-- If `sSq : ℕ → ℝ` is monotone, tends to `+∞`, and has bounded step square-root ratios with
`limsup (√(sSq (n + 1)) / √(sSq n)) ≤ 1`, then `sSq (n + 1) / sSq n → 1` as `n → ∞`. -/
theorem tendsto_div_succ_of_limsup_sqrt_div_le_one {sSq : ℕ → ℝ}
    (hmono : Monotone sSq) (htop : Tendsto sSq atTop atTop)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ Real.sqrt (sSq (n + 1)) / Real.sqrt (sSq n)))
    (hratio : Filter.limsup
      (fun n ↦ Real.sqrt (sSq (n + 1)) / Real.sqrt (sSq n)) atTop ≤ 1) :
    Tendsto (fun n ↦ sSq (n + 1) / sSq n) atTop (𝓝 1) := by
  let u : ℕ → ℝ := fun n ↦ Real.sqrt (sSq (n + 1)) / Real.sqrt (sSq n)
  have hu_ge : ∀ᶠ n in atTop, 1 ≤ u n :=
    (htop.eventually_gt_atTop 0).mono fun n hn ↦
      (one_le_div (Real.sqrt_pos.mpr hn)).mpr (Real.sqrt_le_sqrt (hmono (Nat.le_succ n)))
  have hu : Tendsto u atTop (𝓝 1) := tendsto_order.mpr
    ⟨fun _ ha ↦ hu_ge.mono fun _ hn ↦ ha.trans_le hn,
      fun _ hb ↦ eventually_lt_of_limsup_lt (hratio.trans_lt hb) hbdd⟩
  have hsq : Tendsto (fun n ↦ u n ^ 2) atTop (𝓝 1) := by simpa using hu.pow 2
  refine hsq.congr' ((htop.eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  dsimp only [u]
  rw [div_pow, Real.sq_sqrt (hn.le.trans (hmono (Nat.le_succ n))), Real.sq_sqrt hn.le]

/-- Given a monotone sequence `sSq : ℕ → ℝ` with `sSq n → +∞`, `sSq (n + 1) / sSq n → 1`, and
`1 < ρ`, there exists a monotone subsequence `nSeq : ℕ → ℕ` tending to `+∞` such that
`ρ ^ (2 * k) ≤ sSq (nSeq k)` for all `k` and eventually
`sSq (nSeq k) ≤ ρ ^ (2 * k + 1)` and `nSeq k < nSeq (k + 1)`. -/
theorem exists_geometric_subseq_of_tendsto_div_succ {sSq : ℕ → ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hmono : Monotone sSq) (htop : Tendsto sSq atTop atTop)
    (hdiv : Tendsto (fun n ↦ sSq (n + 1) / sSq n) atTop (𝓝 1)) :
    ∃ nSeq : ℕ → ℕ, Monotone nSeq ∧ Tendsto nSeq atTop atTop ∧
      (∀ k, ρ ^ (2 * k) ≤ sSq (nSeq k)) ∧
      (∀ᶠ k in atTop, sSq (nSeq k) ≤ ρ ^ (2 * k + 1) ∧ nSeq k < nSeq (k + 1)) := by
  classical
  have hex (k : ℕ) : ∃ n : ℕ, ρ ^ (2 * k) ≤ sSq n :=
    (htop.eventually_ge_atTop (ρ ^ (2 * k))).exists
  let nSeq : ℕ → ℕ := fun k ↦ Nat.find (hex k)
  have hspec (k : ℕ) : ρ ^ (2 * k) ≤ sSq (nSeq k) := Nat.find_spec (hex k)
  have hn_mono : Monotone nSeq := fun k₁ k₂ hk ↦ Nat.find_min' (hex k₁)
    ((pow_le_pow_right₀ hρ.le (Nat.mul_le_mul_left 2 hk)).trans (hspec k₂))
  have hpow_top : Tendsto (fun k : ℕ ↦ ρ ^ (2 * k)) atTop atTop := by
    simpa only [pow_mul] using tendsto_pow_atTop_atTop_of_one_lt (by nlinarith : 1 < ρ ^ 2)
  have hn_top : Tendsto nSeq atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨K, hK⟩ := (hpow_top.eventually_gt_atTop (sSq M)).exists
    refine ⟨K, fun k hk ↦ ?_⟩
    by_contra hlt
    have hpow_le := pow_le_pow_right₀ hρ.le (show 2 * K ≤ 2 * k by omega)
    linarith [hspec k, hmono (Nat.le_of_not_ge hlt)]
  refine ⟨nSeq, hn_mono, hn_top, hspec, ?_⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((htop.eventually_gt_atTop 0).and (hdiv.eventually (Iio_mem_nhds hρ)))
  filter_upwards [hn_top.eventually_ge_atTop (N₁ + 1)] with k hk
  have h_min : sSq (nSeq k - 1) < ρ ^ (2 * k) :=
    lt_of_not_ge (Nat.find_min (hex k) (by omega : nSeq k - 1 < nSeq k))
  obtain ⟨hm_pos, hm_lt⟩ := hN₁ (nSeq k - 1) (by omega)
  have h_upper : sSq (nSeq k) ≤ ρ ^ (2 * k + 1) := by
    have h_mul : sSq (nSeq k - 1 + 1) ≤ ρ * sSq (nSeq k - 1) := (div_le_iff₀ hm_pos).mp hm_lt.le
    rw [show nSeq k = nSeq k - 1 + 1 by omega, pow_succ']
    exact h_mul.trans (mul_le_mul_of_nonneg_left h_min.le (by linarith))
  refine ⟨h_upper, ?_⟩
  by_contra hge
  have hlt_pow := pow_lt_pow_right₀ hρ (show 2 * k + 1 < 2 * (k + 1) by omega)
  linarith [hspec (k + 1), hmono (not_lt.mp hge)]

/-- Geometric subsequence existence directly under `limsup (√(sSq (n + 1)) / √(sSq n)) ≤ 1`. -/
theorem exists_geometric_subseq_of_limsup_sqrt_div_le_one {sSq : ℕ → ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hmono : Monotone sSq) (htop : Tendsto sSq atTop atTop)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ Real.sqrt (sSq (n + 1)) / Real.sqrt (sSq n)))
    (hratio : Filter.limsup
      (fun n ↦ Real.sqrt (sSq (n + 1)) / Real.sqrt (sSq n)) atTop ≤ 1) :
    ∃ nSeq : ℕ → ℕ, Monotone nSeq ∧ Tendsto nSeq atTop atTop ∧
      (∀ k, ρ ^ (2 * k) ≤ sSq (nSeq k)) ∧
      (∀ᶠ k in atTop, sSq (nSeq k) ≤ ρ ^ (2 * k + 1) ∧ nSeq k < nSeq (k + 1)) :=
  exists_geometric_subseq_of_tendsto_div_succ hρ hmono htop
    (tendsto_div_succ_of_limsup_sqrt_div_le_one hmono htop hbdd hratio)

end VarianceSubsequences

/-! ### 3. Centered closed-ball truncation and block-prefix summability -/

section TruncationHelpers

/-- Bochner integrability of a measurable real function bounded almost everywhere in absolute value
on a finite measure space. -/
theorem integrable_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {C : ℝ} (hf : Measurable f) (h : ∀ᵐ x ∂μ, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (h.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])

/-- Closed-ball truncation centered by its expectation:
`truncClosedBall M (X ω) - ∫ ω', truncClosedBall M (X ω') ∂μ`. -/
noncomputable def truncClosedBallCentered {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : ℝ) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  truncClosedBall M (X ω) - ∫ ω', truncClosedBall M (X ω') ∂μ

/-- Definitional unfolding of `ProbabilityTheory.truncClosedBallCentered`. -/
theorem truncClosedBallCentered_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : ℝ) (X : Ω → ℝ) :
    truncClosedBallCentered μ M X =
      fun ω ↦ truncClosedBall M (X ω) - ∫ ω', truncClosedBall M (X ω') ∂μ := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.truncClosedBallCentered`. -/
@[simp, grind =]
theorem truncClosedBallCentered_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : ℝ) (X : Ω → ℝ) (ω : Ω) :
    truncClosedBallCentered μ M X ω =
      truncClosedBall M (X ω) - ∫ ω', truncClosedBall M (X ω') ∂μ := by
  rfl

/-- Measurability of `ProbabilityTheory.truncClosedBallCentered` when `X` is measurable. -/
theorem measurable_truncClosedBallCentered {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (M : ℝ)
    {X : Ω → ℝ} (hX : Measurable X) : Measurable (truncClosedBallCentered μ M X) :=
  ((measurable_truncClosedBall M).comp hX).sub measurable_const

/-- Mutual independence is preserved by coordinatewise
`ProbabilityTheory.truncClosedBallCentered`. -/
theorem iIndepFun.truncClosedBallCentered_comp {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (hind : iIndepFun X μ) (M : ℝ) :
    iIndepFun (fun i ↦ truncClosedBallCentered μ M (X i)) μ :=
  hind.comp (fun i u ↦ truncClosedBall M u - ∫ ω', truncClosedBall M (X i ω') ∂μ)
    fun _ ↦ (measurable_truncClosedBall M).sub measurable_const

private lemma abs_truncClosedBall_le_abs (M x : ℝ) : |truncClosedBall M x| ≤ |x| := by
  rw [truncClosedBall_apply]; split_ifs
  · exact le_rfl
  · exact abs_zero.le.trans (abs_nonneg x)

private lemma abs_sub_rpow_le_four_mul_add_wittmann {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (x y : ℝ) : |x - y| ^ (2 + α) ≤ 4 * (|x| ^ (2 + α) + |y| ^ (2 + α)) := by
  have h1 := Real.rpow_le_rpow (abs_nonneg _) (abs_sub x y) (by linarith : 0 ≤ 2 + α)
  have hconv := (convexOn_rpow (by linarith : 1 ≤ 2 + α)).2
    (Set.mem_Ici.mpr (abs_nonneg x)) (Set.mem_Ici.mpr (abs_nonneg y))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have h2pow : (2 : ℝ) ^ (2 + α) ≤ 8 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 2 + α ≤ 3)).trans_eq
      (by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
  calc |x - y| ^ (2 + α) ≤ (2 : ℝ) ^ (2 + α) * (1 / 2 * |x| + 1 / 2 * |y|) ^ (2 + α) :=
        h1.trans_eq (by rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring)
    _ ≤ 8 * (1 / 2 * |x| ^ (2 + α) + 1 / 2 * |y| ^ (2 + α)) :=
        mul_le_mul h2pow hconv (by positivity) (by norm_num)
    _ = 4 * (|x| ^ (2 + α) + |y| ^ (2 + α)) := by ring

/-- Tail probability, expectation shift, uniform bound, centering, second-moment comparison,
variance loss, and `(2 + α)`-moment bound for `ProbabilityTheory.truncClosedBallCentered` at
level `M > 0`
when `X` is measurable and centered with `Integrable (fun ω ↦ |X ω| ^ (2 + α)) μ` (`α ∈ (0, 1]`). -/
theorem truncClosedBallCentered_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {M α : ℝ}
    (hX : Measurable X) (hmean : ∫ ω, X ω ∂μ = 0)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hint : Integrable (fun ω ↦ |X ω| ^ (2 + α)) μ) (hM : 0 < M) :
    μ.real {ω | M < |X ω|} ≤ M ^ (-(2 + α)) * ∫ ω, |X ω| ^ (2 + α) ∂μ ∧
      |∫ ω, truncClosedBall M (X ω) ∂μ| ≤ M ^ (-(1 + α)) * ∫ ω, |X ω| ^ (2 + α) ∂μ ∧
      (∀ ω, |truncClosedBallCentered μ M X ω| ≤ 2 * M) ∧
      ∫ ω, truncClosedBallCentered μ M X ω ∂μ = 0 ∧
      ∫ ω, truncClosedBallCentered μ M X ω ^ 2 ∂μ ≤ ∫ ω, X ω ^ 2 ∂μ ∧
      ∫ ω, X ω ^ 2 ∂μ - ∫ ω, truncClosedBallCentered μ M X ω ^ 2 ∂μ ≤
        2 * M ^ (-α) * ∫ ω, |X ω| ^ (2 + α) ∂μ ∧
      ∫ ω, |truncClosedBallCentered μ M X ω| ^ (2 + α) ∂μ ≤ 8 * ∫ ω, |X ω| ^ (2 + α) ∂μ := by
  let Y : Ω → ℝ := fun ω ↦ truncClosedBall M (X ω)
  let mY : ℝ := ∫ ω, Y ω ∂μ
  have hX1 : Integrable X μ := by
    simpa only [pow_one] using integrable_pow_of_integrable_abs_rpow (k := 1)
      (by push_cast; linarith) hX.aestronglyMeasurable hint
  have hX2 := integrable_pow_of_integrable_abs_rpow (k := 2) (by push_cast; linarith)
    hX.aestronglyMeasurable hint
  have hY_meas : Measurable Y := (measurable_truncClosedBall M).comp hX
  have hY_le (ω : Ω) : |Y ω| ≤ M := by
    simpa only [Y, Real.norm_eq_abs] using norm_truncClosedBall_le hM.le (X ω)
  have hY1 : Integrable Y μ := integrable_truncClosedBall_comp hX.aemeasurable M
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ :=
    (memLp_truncClosedBall_comp hX.aemeasurable M 2).integrable_sq
  have hout : μ.real {ω | M < |X ω|} ≤ M ^ (-(2 + α)) * ∫ ω, |X ω| ^ (2 + α) ∂μ := by
    let E_M := {ω | M < |X ω|}
    have hmeas : MeasurableSet E_M :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hX)
    have hm := integral_mono ((integrable_const (1 : ℝ)).indicator hmeas)
      (hint.const_mul (M ^ (-(2 + α)))) fun ω ↦ by
        by_cases hω : ω ∈ E_M
        · simp only [Set.indicator_of_mem hω]
          rw [Real.rpow_neg hM.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hM _)]
          exact Real.rpow_le_rpow hM.le (le_of_lt hω) (by linarith)
        · simp only [Set.indicator_of_notMem hω]
          exact mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg (abs_nonneg _) _)
    rwa [integral_indicator_const _ hmeas, smul_eq_mul, mul_one, integral_const_mul] at hm
  have hshift_pt (ω : Ω) : |Y ω - X ω| ≤ M ^ (-(1 + α)) * |X ω| ^ (2 + α) := by
    dsimp only [Y]; rw [truncClosedBall_apply]; split_ifs with hle
    · rw [sub_self, abs_zero]
      exact mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [zero_sub, abs_neg]
      have hgt : M < |X ω| := lt_of_not_ge (by simpa [Real.norm_eq_abs] using hle)
      calc |X ω| = |X ω| ^ (1 : ℝ) * 1 := by rw [Real.rpow_one, mul_one]
        _ ≤ |X ω| ^ (1 : ℝ) * (|X ω| / M) ^ (1 + α) := mul_le_mul_of_nonneg_left
            (Real.one_le_rpow ((one_le_div hM).mpr hgt.le) (by linarith))
            (Real.rpow_nonneg (abs_nonneg _) _)
        _ = M ^ (-(1 + α)) * |X ω| ^ (2 + α) := by
            rw [Real.div_rpow (abs_nonneg _) hM.le, div_eq_mul_inv, ← Real.rpow_neg hM.le,
              ← mul_assoc, ← Real.rpow_add (lt_trans hM hgt),
              show (1 : ℝ) + (1 + α) = 2 + α by ring, mul_comm]
  have hshift : |mY| ≤ M ^ (-(1 + α)) * ∫ ω, |X ω| ^ (2 + α) ∂μ := by
    rw [show mY = ∫ ω, (Y ω - X ω) ∂μ by dsimp [mY]; rw [integral_sub hY1 hX1, hmean, sub_zero]]
    exact abs_integral_le_integral_abs.trans
      ((integral_mono (hY1.sub hX1).abs (hint.const_mul _) hshift_pt).trans_eq
        (integral_const_mul _ _))
  have hEY_le : |mY| ≤ M := abs_integral_le_integral_abs.trans
    ((integral_mono hY1.abs (integrable_const M) hY_le).trans_eq (by simp))
  have hZ_le (ω : Ω) : |truncClosedBallCentered μ M X ω| ≤ 2 * M :=
    (abs_sub _ _).trans (by linarith [hY_le ω])
  have hZ_mean : ∫ ω, truncClosedBallCentered μ M X ω ∂μ = 0 := by
    dsimp [truncClosedBallCentered]
    rw [integral_sub hY1 (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hZ2_eq : ∫ ω, truncClosedBallCentered μ M X ω ^ 2 ∂μ = ∫ ω, Y ω ^ 2 ∂μ - mY ^ 2 := by
    have hexp : (fun ω ↦ truncClosedBallCentered μ M X ω ^ 2) =
        fun ω ↦ (Y ω ^ 2 - 2 * mY * Y ω) + mY ^ 2 := by
      ext ω; dsimp [truncClosedBallCentered, Y, mY]; ring
    have hi1 : Integrable (fun ω ↦ Y ω ^ 2 - 2 * mY * Y ω) μ := hY2.sub (hY1.const_mul _)
    rw [hexp, integral_add hi1 (integrable_const _),
      integral_sub hY2 (hY1.const_mul _), integral_const_mul, integral_const, probReal_univ,
      one_smul]
    change ∫ ω, Y ω ^ 2 ∂μ - 2 * mY * mY + mY ^ 2 = _; ring
  have hYX2_le : ∫ ω, Y ω ^ 2 ∂μ ≤ ∫ ω, X ω ^ 2 ∂μ := integral_mono hY2 hX2 fun ω ↦ by
    rw [← sq_abs (Y ω), ← sq_abs (X ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncClosedBall_le_abs M (X ω)) 2
  have hdiff_sq_pt (ω : Ω) : X ω ^ 2 - Y ω ^ 2 ≤ M ^ (-α) * |X ω| ^ (2 + α) := by
    dsimp only [Y]; rw [truncClosedBall_apply]; split_ifs with hle
    · rw [sub_self]
      exact mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [zero_pow two_ne_zero, sub_zero]
      have hgt : M < |X ω| := lt_of_not_ge (by simpa [Real.norm_eq_abs] using hle)
      calc X ω ^ 2 = |X ω| ^ (2 : ℝ) * 1 := by rw [Real.rpow_two, sq_abs, mul_one]
        _ ≤ |X ω| ^ (2 : ℝ) * (|X ω| / M) ^ α := mul_le_mul_of_nonneg_left
            (Real.one_le_rpow ((one_le_div hM).mpr hgt.le) hα0.le) (by positivity)
        _ = M ^ (-α) * |X ω| ^ (2 + α) := by
            rw [Real.div_rpow (abs_nonneg _) hM.le, div_eq_mul_inv, ← Real.rpow_neg hM.le,
              ← mul_assoc, ← Real.rpow_add (lt_trans hM hgt), mul_comm]
  have hX2_sub_Y2 :
      ∫ ω, X ω ^ 2 ∂μ - ∫ ω, Y ω ^ 2 ∂μ ≤ M ^ (-α) * ∫ ω, |X ω| ^ (2 + α) ∂μ := by
    rw [← integral_sub hX2 hY2]
    exact (integral_mono (hX2.sub hY2) (hint.const_mul _) hdiff_sq_pt).trans_eq
      (integral_const_mul _ _)
  have hmY_sq : mY ^ 2 ≤ M ^ (-α) * ∫ ω, |X ω| ^ (2 + α) ∂μ := by
    calc mY ^ 2 = |mY| * |mY| := by rw [← sq_abs, sq]
      _ ≤ M * (M ^ (-(1 + α)) * ∫ ω, |X ω| ^ (2 + α) ∂μ) :=
        mul_le_mul hEY_le hshift (abs_nonneg _) hM.le
      _ = M ^ (-α) * ∫ ω, |X ω| ^ (2 + α) ∂μ := by
        rw [← mul_assoc, ← Real.rpow_one_add' hM.le (by linarith),
          show (1 : ℝ) + -(1 + α) = -α by ring]
  have hmY_rpow : |mY| ^ (2 + α) ≤ ∫ ω, |X ω| ^ (2 + α) ∂μ := by
    rcases eq_or_lt_of_le (abs_nonneg mY) with hm0 | hm_pos
    · rw [← hm0, Real.zero_rpow (by linarith)]
      exact integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    · calc |mY| ^ (2 + α) = |mY| ^ (1 + α) * |mY| := by
            rw [← Real.rpow_add_one hm_pos.ne']; congr 1; ring
        _ ≤ M ^ (1 + α) * (M ^ (-(1 + α)) * ∫ ω, |X ω| ^ (2 + α) ∂μ) :=
            mul_le_mul (Real.rpow_le_rpow hm_pos.le hEY_le (by linarith)) hshift hm_pos.le
              (Real.rpow_nonneg hM.le _)
        _ = ∫ ω, |X ω| ^ (2 + α) ∂μ := by
            rw [← mul_assoc, ← Real.rpow_add hM, add_neg_cancel, Real.rpow_zero, one_mul]
  have hZa_le :
      ∫ ω, |truncClosedBallCentered μ M X ω| ^ (2 + α) ∂μ ≤ 8 * ∫ ω, |X ω| ^ (2 + α) ∂μ := by
    have hpt_Z (ω : Ω) : |truncClosedBallCentered μ M X ω| ^ (2 + α) ≤
        4 * (|X ω| ^ (2 + α) + |mY| ^ (2 + α)) := by
      have hYX := Real.rpow_le_rpow (abs_nonneg _) (abs_truncClosedBall_le_abs M (X ω))
        (by linarith : 0 ≤ 2 + α)
      dsimp only [truncClosedBallCentered, Y, mY] at hYX ⊢
      linarith [abs_sub_rpow_le_four_mul_add_wittmann hα0.le hα1 (truncClosedBall M (X ω))
        (∫ ω', truncClosedBall M (X ω') ∂μ)]
    have hdom : Integrable (fun ω ↦ 4 * (|X ω| ^ (2 + α) + |mY| ^ (2 + α))) μ :=
      (hint.add (integrable_const _)).const_mul 4
    have hZ_int_rpow : Integrable (fun ω ↦ |truncClosedBallCentered μ M X ω| ^ (2 + α)) μ :=
      integrable_of_ae_abs_le
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable.comp
          (hY_meas.sub measurable_const))
        (ae_of_all _ fun ω ↦ by
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact Real.rpow_le_rpow (abs_nonneg _) (hZ_le ω) (by linarith))
    have hm := integral_mono hZ_int_rpow hdom hpt_Z
    rw [integral_const_mul, integral_add hint (integrable_const _), integral_const, probReal_univ,
      one_smul] at hm
    linarith
  exact ⟨hout, hshift, hZ_le, hZ_mean, by rw [hZ2_eq]; linarith [sq_nonneg mY],
    by rw [hZ2_eq]; linarith, hZa_le⟩

/-- Summability of block-prefix `(2 + α)` ratios along a geometric cumulative-variance subsequence
under Wittmann's `(2, α)` summability condition. -/
theorem summable_wittmann_block_prefix_rpow {sSq d : ℕ → ℝ} {nSeq : ℕ → ℕ} {ρ α : ℝ}
    {N₀ K₀ : ℕ} (hρ : 1 < ρ) (hα0 : 0 < α) (hs_mono : Monotone sSq)
    (hd_nn : ∀ i, 0 ≤ d i) (hn_mono : Monotone nSeq)
    (hN₀_exp : Real.exp (Real.exp 1) < sSq N₀) (hN₀_le : N₀ ≤ nSeq K₀)
    (hlow : ∀ k, ρ ^ (2 * k) ≤ sSq (nSeq k))
    (hhigh : ∀ k ≥ K₀, sSq (nSeq k) ≤ ρ ^ (2 * k + 1))
    (hsumm : Summable (fun j : ℕ ↦ wittmannScale sSq (j + N₀) ^ (-(2 + α)) * d (j + N₀))) :
    Summable (fun k : ℕ ↦ wittmannScale sSq (nSeq (k + K₀)) ^ (-(2 + α)) *
      ∑ i ∈ Finset.range (nSeq (k + K₀)), d i) := by
  classical
  let θ := wittmannScale sSq
  have hρ0 : 0 < ρ := by linarith
  have hsplit (k : ℕ) :
      wittmannScale sSq (nSeq (k + K₀)) ^ (-(2 + α)) * ∑ i ∈ Finset.range (nSeq (k + K₀)), d i =
        θ (nSeq (k + K₀)) ^ (-(2 + α)) * ∑ i ∈ Finset.range N₀, d i +
          θ (nSeq (k + K₀)) ^ (-(2 + α)) * ∑ i ∈ Finset.Ico N₀ (nSeq (k + K₀)), d i := by
    dsimp only [θ]
    rw [← Finset.sum_range_add_sum_Ico d (hN₀_le.trans (hn_mono (Nat.le_add_left K₀ k))), mul_add]
  refine (Summable.add ?_ ?_).congr fun k ↦ (hsplit k).symm
  · have hr_lt : ρ ^ (-(2 + α)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hρ (by linarith)
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (wittmannScale_nonneg _ _) _)
        (Finset.sum_nonneg fun i _ ↦ hd_nn i)) (fun k ↦ ?_)
      (((summable_geometric_of_lt_one (Real.rpow_nonneg hρ0.le _) hr_lt).comp_injective
        (add_left_injective K₀)).mul_right (∑ i ∈ Finset.range N₀, d i))
    have hs_exp := hN₀_exp.trans_le (hs_mono (hN₀_le.trans (hn_mono (Nat.le_add_left K₀ k))))
    have hθ_ge : ρ ^ (k + K₀) ≤ θ (nSeq (k + K₀)) := by
      refine le_of_sq_le_sq ?_ (wittmannScale_nonneg _ _)
      rw [sq_wittmannScale_of_exp_exp_one_lt hs_exp, ← pow_mul, mul_comm _ 2]
      nlinarith [hlow (k + K₀), one_lt_log_log_of_exp_exp_one_lt hs_exp,
        pow_pos hρ0 (2 * (k + K₀))]
    have hrpow_le : θ (nSeq (k + K₀)) ^ (-(2 + α)) ≤ (ρ ^ (-(2 + α))) ^ (k + K₀) :=
      (Real.rpow_le_rpow_of_nonpos (pow_pos hρ0 _) hθ_ge (by linarith)).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, mul_comm,
          Real.rpow_mul hρ0.le, Real.rpow_natCast])
    exact mul_le_mul_of_nonneg_right hrpow_le (Finset.sum_nonneg fun i _ ↦ hd_nn i)
  · let q : ℝ := ρ ^ (-(2 + α) / 2)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos hρ0 _
    have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hρ (by linarith)
    let C_q : ℝ := (1 - q)⁻¹
    have hC_q_pos : 0 < C_q := inv_pos.mpr (by linarith)
    refine summable_of_sum_range_le
      (c := C_q * ∑' j : ℕ, θ (j + N₀) ^ (-(2 + α)) * d (j + N₀))
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (wittmannScale_nonneg _ _) _)
        (Finset.sum_nonneg fun i _ ↦ hd_nn i)) fun M ↦ ?_
    have h_swap :
        (∑ k ∈ Finset.range M, θ (nSeq (k + K₀)) ^ (-(2 + α)) *
          ∑ i ∈ Finset.Ico N₀ (nSeq (k + K₀)), d i) =
        ∑ i ∈ Finset.Ico N₀ (nSeq (M + K₀)), d i * ∑ k ∈ Finset.range M,
          if i < nSeq (k + K₀) then θ (nSeq (k + K₀)) ^ (-(2 + α)) else 0 := by
      have hterm (k : ℕ) (hk : k ∈ Finset.range M) :
          θ (nSeq (k + K₀)) ^ (-(2 + α)) * ∑ i ∈ Finset.Ico N₀ (nSeq (k + K₀)), d i =
            ∑ i ∈ Finset.Ico N₀ (nSeq (M + K₀)),
              d i * if i < nSeq (k + K₀) then θ (nSeq (k + K₀)) ^ (-(2 + α)) else 0 := by
        have hkM := hn_mono (Nat.add_le_add_right (Finset.mem_range.mp hk).le K₀)
        have hfilt : (Finset.Ico N₀ (nSeq (M + K₀))).filter (fun i ↦ i < nSeq (k + K₀)) =
            Finset.Ico N₀ (nSeq (k + K₀)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        simp_rw [mul_ite, mul_zero, ← Finset.sum_filter, hfilt, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [h_swap]
    have h_inner (i : ℕ) (hi : i ∈ Finset.Ico N₀ (nSeq (M + K₀))) :
        (∑ k ∈ Finset.range M,
          if i < nSeq (k + K₀) then θ (nSeq (k + K₀)) ^ (-(2 + α)) else 0) ≤
          C_q * θ i ^ (-(2 + α)) := by
      have hsi_exp := hN₀_exp.trans_le (hs_mono (Finset.mem_Ico.mp hi).1)
      have hθi_pos : 0 < θ i := wittmannScale_pos_of_exp_exp_one_lt hsi_exp
      let S_i := (Finset.range M).filter (fun k ↦ i < nSeq (k + K₀))
      rw [← Finset.sum_filter]
      change (∑ k ∈ S_i, θ (nSeq (k + K₀)) ^ (-(2 + α))) ≤ C_q * θ i ^ (-(2 + α))
      rcases S_i.eq_empty_or_nonempty with h_emp | h_ne
      · rw [h_emp, Finset.sum_empty]; positivity
      · let k₁ : ℕ := S_i.min' h_ne
        have hi_lt_k₁ : i < nSeq (k₁ + K₀) := (Finset.mem_filter.mp (Finset.min'_mem S_i h_ne)).2
        have h_term_le (k : ℕ) (hk : k ∈ S_i) :
            θ (nSeq (k + K₀)) ^ (-(2 + α)) ≤ q ^ (k - k₁) * θ i ^ (-(2 + α)) := by
          have hk₁_le : k₁ ≤ k := Finset.min'_le S_i k hk
          let m : ℕ := k - k₁
          have h_θ_ge : Real.sqrt ρ ^ m * θ i ≤ θ (nSeq (k + K₀)) := by
            rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
            · rw [hm0, pow_zero, one_mul, show k = k₁ by omega]
              exact wittmannScale_mono_of_exp_exp_one_lt hsi_exp (hs_mono hi_lt_k₁.le)
            · have hs_i_le :=
                (hs_mono hi_lt_k₁.le).trans (hhigh (k₁ + K₀) (Nat.le_add_left K₀ k₁))
              have hs_k_ge : ρ ^ m * sSq i ≤ sSq (nSeq (k + K₀)) :=
                (mul_le_mul_of_nonneg_left hs_i_le (by positivity)).trans
                  ((pow_add ρ m _).symm.le.trans
                    ((pow_le_pow_right₀ hρ.le (by omega)).trans (hlow (k + K₀))))
              have hs_k_ge_i : sSq i ≤ sSq (nSeq (k + K₀)) :=
                (le_mul_of_one_le_left (lt_trans (Real.exp_pos _) hsi_exp).le
                  (one_le_pow₀ hρ.le)).trans hs_k_ge
              have hll_le := log_log_mono_of_exp_exp_one_lt hsi_exp hs_k_ge_i
              have hll_pos := lt_trans zero_lt_one (one_lt_log_log_of_exp_exp_one_lt hsi_exp)
              refine le_of_sq_le_sq ?_ (wittmannScale_nonneg _ _)
              rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt hρ0.le,
                sq_wittmannScale_of_exp_exp_one_lt hsi_exp,
                sq_wittmannScale_of_exp_exp_one_lt (hsi_exp.trans_le hs_k_ge_i)]
              have := mul_le_mul hs_k_ge hll_le hll_pos.le
                (lt_trans (Real.exp_pos _) (hsi_exp.trans_le hs_k_ge_i)).le
              linarith
          refine (Real.rpow_le_rpow_of_nonpos
            (mul_pos (pow_pos (Real.sqrt_pos.mpr hρ0) m) hθi_pos) h_θ_ge
              (by linarith)).trans_eq ?_
          rw [Real.mul_rpow (pow_nonneg (Real.sqrt_nonneg _) m) hθi_pos.le]
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (ρ ^ (1 / 2 : ℝ)) m,
            ← Real.rpow_mul hρ0.le, ← Real.rpow_mul hρ0.le, ← Real.rpow_natCast q m,
            ← Real.rpow_mul hρ0.le]
          dsimp only [q, m]; congr 1; ring
        have h_inj : ∑ k ∈ S_i, q ^ (k - k₁) ≤ ∑ m ∈ Finset.range M, q ^ m := by
          rw [← Finset.sum_image (f := fun m ↦ q ^ m) (g := fun k ↦ k - k₁)]
          · exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
              exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le k k₁)
                (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)))
              fun _ _ _ ↦ pow_nonneg hq_pos.le _
          · intro a ha b hb hab
            dsimp only at hab
            have := Finset.min'_le S_i a ha; have := Finset.min'_le S_i b hb; omega
        have h_geom : ∑ m ∈ Finset.range M, q ^ m ≤ C_q :=
          ((summable_geometric_of_lt_one hq_pos.le hq_lt).sum_le_tsum (Finset.range M)
            fun m _ ↦ pow_nonneg hq_pos.le m).trans_eq (tsum_geometric_of_lt_one hq_pos.le hq_lt)
        calc ∑ k ∈ S_i, θ (nSeq (k + K₀)) ^ (-(2 + α))
            ≤ (∑ k ∈ S_i, q ^ (k - k₁)) * θ i ^ (-(2 + α)) := by
              rw [Finset.sum_mul]; exact Finset.sum_le_sum h_term_le
          _ ≤ C_q * θ i ^ (-(2 + α)) :=
            mul_le_mul_of_nonneg_right (h_inj.trans h_geom) (Real.rpow_nonneg hθi_pos.le _)
    calc (∑ i ∈ Finset.Ico N₀ (nSeq (M + K₀)), d i *
            ∑ k ∈ Finset.range M,
              if i < nSeq (k + K₀) then θ (nSeq (k + K₀)) ^ (-(2 + α)) else 0)
        ≤ C_q * ∑ i ∈ Finset.Ico N₀ (nSeq (M + K₀)), θ i ^ (-(2 + α)) * d i := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          linarith [mul_le_mul_of_nonneg_left (h_inner i hi) (hd_nn i)]
      _ ≤ C_q * ∑' j : ℕ, θ (j + N₀) ^ (-(2 + α)) * d (j + N₀) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_q_pos.le
          have h_eq : (∑ i ∈ Finset.Ico N₀ (nSeq (M + K₀)), θ i ^ (-(2 + α)) * d i) =
              ∑ j ∈ (Finset.Ico N₀ (nSeq (M + K₀))).image (fun i ↦ i - N₀),
                θ (j + N₀) ^ (-(2 + α)) * d (j + N₀) := by
            rw [Finset.sum_image]
            · exact Finset.sum_congr rfl fun i hi ↦ by
                rw [Nat.sub_add_cancel (Finset.mem_Ico.mp hi).1]
            · intro a ha b hb hab
              dsimp only at hab
              have := (Finset.mem_Ico.mp ha).1; have := (Finset.mem_Ico.mp hb).1; omega
          rw [h_eq]
          exact hsumm.sum_le_tsum _
            fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (wittmannScale_nonneg _ _) _) (hd_nn _)

/-- Subsequence-to-index scale comparison: for `nSeq (k - 1) < n ≤ nSeq k` (`k ≥ 3`) along a
`(1 + δ)`-geometric subsequence of `sSq`, `wittmannScale sSq (nSeq k) ≤ ρ ^ 2 * wittmannScale sSq n`
once `Real.log 2 / δ ≤ Real.log (Real.log (sSq (nSeq (k - 1))))`. -/
theorem wittmannScale_subseq_ratio_le {sSq : ℕ → ℝ} {nSeq : ℕ → ℕ} {ρ δ : ℝ} {k n : ℕ}
    (hs_mono : Monotone sSq) (hδ : 0 < δ) (hρ_eq : ρ = 1 + δ) (hk3 : 3 ≤ k)
    (hs_prev_exp : Real.exp (Real.exp 1) < sSq (nSeq (k - 1)))
    (hlow_prev : ρ ^ (2 * (k - 1)) ≤ sSq (nSeq (k - 1)))
    (hhigh_k : sSq (nSeq k) ≤ ρ ^ (2 * k + 1))
    (hll_log2 : Real.log 2 / δ ≤ Real.log (Real.log (sSq (nSeq (k - 1)))))
    (hpred_lt : nSeq (k - 1) < n) (hn_le : n ≤ nSeq k) :
    wittmannScale sSq (nSeq k) ≤ ρ ^ 2 * wittmannScale sSq n := by
  have hρ : 1 < ρ := by linarith
  have hs_n_exp : Real.exp (Real.exp 1) < sSq n := hs_prev_exp.trans_le (hs_mono hpred_lt.le)
  have hs_k_exp : Real.exp (Real.exp 1) < sSq (nSeq k) := hs_n_exp.trans_le (hs_mono hn_le)
  have hs_n_ge : ρ ^ (2 * (k - 1)) ≤ sSq n := hlow_prev.trans (hs_mono hpred_lt.le)
  have hs_rel : sSq (nSeq k) ≤ ρ ^ 3 * sSq n :=
    hhigh_k.trans ((show ρ ^ (2 * k + 1) = ρ ^ 3 * ρ ^ (2 * (k - 1)) by
      rw [← pow_add]; congr 1; omega).le.trans (mul_le_mul_of_nonneg_left hs_n_ge (by positivity)))
  have hlog_rel : Real.log (sSq (nSeq k)) ≤ 2 * Real.log (sSq n) := by
    have hk_lin : (2 * k + 1 : ℝ) ≤ 2 * (2 * ((k - 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith
    calc Real.log (sSq (nSeq k)) ≤ (2 * k + 1 : ℝ) * Real.log ρ :=
          (Real.log_le_log (lt_trans (Real.exp_pos _) hs_k_exp) hhigh_k).trans_eq
            (by rw [Real.log_pow]; push_cast; ring)
      _ ≤ 2 * (2 * ((k - 1 : ℕ) : ℝ)) * Real.log ρ :=
          mul_le_mul_of_nonneg_right hk_lin (Real.log_pos hρ).le
      _ ≤ 2 * Real.log (sSq n) := by
          rw [show 2 * (2 * ((k - 1 : ℕ) : ℝ)) * Real.log ρ = 2 * Real.log (ρ ^ (2 * (k - 1))) by
            rw [Real.log_pow]; push_cast; ring]
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (pow_pos (by linarith) _) hs_n_ge) (by norm_num)
  have hll_rel : Real.log (Real.log (sSq (nSeq k))) ≤ ρ * Real.log (Real.log (sSq n)) := by
    have hlog_n_pos : 0 < Real.log (sSq n) := lt_trans (Real.exp_pos 1)
      ((Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hs_n_exp)).mpr hs_n_exp)
    have hll_prev_le := log_log_mono_of_exp_exp_one_lt hs_prev_exp (hs_mono hpred_lt.le)
    have hlog2 : Real.log 2 ≤ δ * Real.log (Real.log (sSq n)) := by
      have h1 := mul_le_mul_of_nonneg_left (hll_log2.trans hll_prev_le) hδ.le
      rwa [mul_div_cancel₀ _ hδ.ne'] at h1
    calc Real.log (Real.log (sSq (nSeq k))) ≤ Real.log (2 * Real.log (sSq n)) :=
          Real.log_le_log (lt_trans (Real.exp_pos 1)
            ((Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hs_k_exp)).mpr hs_k_exp)) hlog_rel
      _ = Real.log 2 + Real.log (Real.log (sSq n)) := Real.log_mul (by norm_num) hlog_n_pos.ne'
      _ ≤ ρ * Real.log (Real.log (sSq n)) := by rw [hρ_eq]; linarith
  refine le_of_sq_le_sq ?_ (mul_nonneg (sq_nonneg ρ) (wittmannScale_nonneg _ _))
  rw [sq_wittmannScale_of_exp_exp_one_lt hs_k_exp, mul_pow,
    sq_wittmannScale_of_exp_exp_one_lt hs_n_exp]
  have hmul := mul_le_mul hs_rel hll_rel
    (lt_trans zero_lt_one (one_lt_log_log_of_exp_exp_one_lt hs_k_exp)).le
    (mul_nonneg (by positivity) (lt_trans (Real.exp_pos _) hs_n_exp).le)
  calc 2 * sSq (nSeq k) * Real.log (Real.log (sSq (nSeq k)))
      ≤ 2 * (ρ ^ 3 * sSq n) * (ρ * Real.log (Real.log (sSq n))) := by linarith
    _ = (ρ ^ 2) ^ 2 * (2 * sSq n * Real.log (Real.log (sSq n))) := by ring

end TruncationHelpers

end ProbabilityTheory
