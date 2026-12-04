module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import PaperLib.Probability.Martingale.VanRyzin
import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import PaperLib.Statistics.Bayesian.MeanSquareError
import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Chow's $L^q$ Strong Law of Large Numbers for Martingale Difference Sequences

This module establishes Chow's $L^q$ martingale convergence and strong law of large numbers (Chow
1965; Hall and Heyde 1980) under standard Lean axioms for discrete-time real-valued martingale
difference sequences on finite measure spaces across the full exponent range $q \in [1, 2]$:

1. **Weighted $L^q$ martingale series convergence and Kronecker strong laws**
   (`MeasureTheory.IsMartingaleDifference.ae_exists_tendsto_sum_div_of_summable_rpow`,
   `MeasureTheory.IsMartingaleDifference.ae_tendsto_inv_mul_sum_range_succ_zero_of_summable_rpow`,
   `MeasureTheory.IsMartingaleDifference.ae_tendsto_inv_mul_sum_range_zero_of_summable_rpow`,
   and
   `MeasureTheory.IsMartingaleDifference.ae_tendsto_inv_succ_mul_sum_range_succ_zero_of_bdd_rpow`
   ): for `q ∈ [1, 2]` and positive weights `b n > 0` with summable normalized `q`-th moments
   `∑' n, (∫ ω, |d n ω| ^ q ∂P) / b n ^ q < ∞`, truncating `d n` at level `b n` decomposes `d n`
   into an upper tail controlled via Borel–Cantelli, a predictable drift controlled in `L^1` via
   `1 ≤ q`, and a bounded centered martingale difference controlled in `L^2` via `q ≤ 2`, yielding
   almost-everywhere convergence of `∑ k ∈ Finset.range n, d k ω / b k` and, when `b` is monotone
   and diverges to `+∞`, `(b n)⁻¹ * ∑ k ∈ Finset.range (n + 1), d k ω → 0` almost everywhere.
2. **One-indexed `Finset.Icc 1 n` Cesàro and weighted strong laws**
   (`ProbabilityTheory.summable_rpow_div_succ_iff_ite`,
   `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_zero_of_martingale_diff_rpow_weight`,
   `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_zero_of_martingale_diff_rpow`,
   `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_zero_of_martingale_diff_rpow_ite`,
   `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_zero_of_bdd_rpow`): `1`-indexed formulations
   inferring `L^1` integrability automatically from `q`-th moment integrability on finite measure
   spaces, together with the uniformly bounded `q`-th moment strong law for `q ∈ (1, 2]`.
3. **Non-vacuity and sharpness witnesses** on the infinite Rademacher product probability space
   `ℕ → ℝ` (`ProbabilityTheory.exists_nontrivial_chowStrongLaw_rademacher_witness`,
   `ProbabilityTheory.exists_martingale_diff_not_summable_rpow_cesaro_diverge`,
   `ProbabilityTheory.exists_adapted_summable_rpow_not_martingale_diff_cesaro_diverge`).

## Main declarations

* `MeasureTheory.IsMartingaleDifference.ae_exists_tendsto_sum_div_of_summable_rpow`,
  `MeasureTheory.IsMartingaleDifference.ae_tendsto_inv_mul_sum_range_succ_zero_of_summable_rpow`,
  `MeasureTheory.IsMartingaleDifference.ae_tendsto_inv_mul_sum_range_zero_of_summable_rpow`,
  `MeasureTheory.IsMartingaleDifference.ae_tendsto_inv_succ_mul_sum_range_succ_zero_of_bdd_rpow`
* `ProbabilityTheory.summable_rpow_div_succ_iff_ite`,
  `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_zero_of_martingale_diff_rpow_weight`,
  `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_zero_of_martingale_diff_rpow`,
  `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_zero_of_martingale_diff_rpow_ite`,
  `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_zero_of_bdd_rpow`
* `ProbabilityTheory.exists_nontrivial_chowStrongLaw_rademacher_witness`,
  `ProbabilityTheory.exists_martingale_diff_not_summable_rpow_cesaro_diverge`,
  `ProbabilityTheory.exists_adapted_summable_rpow_not_martingale_diff_cesaro_diverge`
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Private Truncation, Moment, and Conditional-Expectation Helpers -/

section Helpers

private lemma abs_le_abs_rpow_add_one (x : ℝ) {q : ℝ} (hq₁ : 1 ≤ q) :
    |x| ≤ |x| ^ q + 1 := by
  have hnn : 0 ≤ |x| ^ q := Real.rpow_nonneg (abs_nonneg x) q
  by_cases hx : |x| ≤ 1
  · linarith
  · push Not at hx
    have hge : |x| ≤ |x| ^ q := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le hq₁
    linarith

private lemma integrable_of_integrable_abs_rpow {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] {f : Ω → ℝ} {q : ℝ} (hq₁ : 1 ≤ q)
    (hf_meas : AEStronglyMeasurable f P) (hf_q : Integrable (fun ω ↦ |f ω| ^ q) P) :
    Integrable f P :=
  (hf_q.add (integrable_const 1)).mono' hf_meas <|
    Filter.Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs, Pi.add_apply] using abs_le_abs_rpow_add_one (f ω) hq₁

private lemma one_le_abs_rpow_div_of_lt {x b q : ℝ} (hb : 0 < b) (hq : 0 ≤ q) (hlt : b < |x|) :
    1 ≤ |x| ^ q / b ^ q := by
  have hdiv : 1 ≤ |x| / b := (one_le_div hb).mpr hlt.le
  simpa only [Real.div_rpow (abs_nonneg x) hb.le q] using Real.one_le_rpow hdiv hq

private lemma abs_tail_div_le_rpow_div (x : ℝ) {b q : ℝ} (hb : 0 < b) (hq₁ : 1 ≤ q) :
    |(if |x| ≤ b then (0 : ℝ) else x)| / b ≤ |x| ^ q / b ^ q := by
  split_ifs with hle
  · simp only [abs_zero, zero_div]
    positivity
  · push Not at hle
    have hdiv : 1 ≤ |x| / b := (one_le_div hb).mpr hle.le
    calc
      |x| / b = (|x| / b) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (|x| / b) ^ q := Real.rpow_le_rpow_of_exponent_le hdiv hq₁
      _ = |x| ^ q / b ^ q := Real.div_rpow (abs_nonneg x) hb.le q

private lemma sq_trunc_div_le_rpow_div (x : ℝ) {b q : ℝ} (hb : 0 < b) (hq₂ : q ≤ 2) :
    (if |x| ≤ b then x else 0) ^ 2 / b ^ 2 ≤ |x| ^ q / b ^ q := by
  by_cases hx0 : x = 0
  · subst hx0
    simp only [abs_zero, hb.le, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div]
    positivity
  · split_ifs with hle
    · have hpos : 0 < |x| / b := div_pos (abs_pos.mpr hx0) hb
      have hle1 : |x| / b ≤ 1 := (div_le_one hb).mpr hle
      have hrpow := Real.rpow_le_rpow_of_exponent_ge hpos hle1 hq₂
      rw [Real.rpow_two, div_pow, sq_abs, Real.div_rpow (abs_nonneg x) hb.le q] at hrpow
      exact hrpow
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      positivity

private lemma sum_Icc_one_eq_sum_range_succ_nat (f : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, f t = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma tendsto_div_zero_of_tendsto_cesaro_zero {D : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, D t) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ D (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  let A : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, D t
  have hA1 : Tendsto (fun n : ℕ ↦ A (n + 1)) atTop (𝓝 0) := h.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
    rw [sub_zero] at hinv
    refine hinv.congr fun n ↦ ?_
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hn1]
    ring
  have hcomb : Tendsto (fun n : ℕ ↦ A (n + 1) - ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * A n)
      atTop (𝓝 (0 - 1 * 0)) := hA1.sub (hratio.mul h)
  simp only [mul_zero, sub_self] at hcomb
  refine hcomb.congr fun n ↦ ?_
  dsimp only [A]
  rw [Finset.sum_Icc_succ_top (by omega)]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hn0' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    field_simp [hn1, hn0']
    ring

end Helpers

/-! ### Zero-Indexed Weighted $L^q$ Martingale Convergence and Strong Laws -/

namespace MeasureTheory

/-- **Chow's weighted $L^q$ martingale series convergence theorem**: on a finite measure space, if
`d` is a real-valued martingale-difference sequence, `q ∈ [1, 2]`, `b : ℕ → ℝ` satisfies
`0 < b n`, each `|d n| ^ q` is integrable, and `∑' n, (∫ ω, |d n ω| ^ q ∂P) / b n ^ q < ∞`, then
for `P`-almost every `ω` the weighted partial sums `∑ k ∈ Finset.range n, d k ω / b k` converge in
`ℝ`. -/
theorem IsMartingaleDifference.ae_exists_tendsto_sum_div_of_summable_rpow
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m₀} {d : ℕ → Ω → ℝ} (hd : IsMartingaleDifference d ℱ P)
    {q : ℝ} (hq₁ : 1 ≤ q) (hq₂ : q ≤ 2) {b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n)
    (hd_q : ∀ n : ℕ, Integrable (fun ω ↦ |d n ω| ^ q) P)
    (hsum : Summable (fun n : ℕ ↦ (∫ ω, |d n ω| ^ q ∂P) / b n ^ q)) :
    ∀ᵐ ω ∂P, ∃ L : ℝ, Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, d k ω / b k) atTop (𝓝 L) := by
  let y : ℕ → Ω → ℝ := fun n ω ↦ {ω' | |d n ω'| ≤ b n}.indicator (d n) ω
  let z : ℕ → Ω → ℝ := fun n ω ↦ if |d n ω| ≤ b n then 0 else d n ω
  let mY : ℕ → Ω → ℝ := fun n ↦ P[y n | ℱ n]
  let dTilde : ℕ → Ω → ℝ := fun n ω ↦ y n ω - mY n ω
  have hy_eq : ∀ n ω, y n ω = if |d n ω| ≤ b n then d n ω else 0 :=
    fun n ω ↦ Set.indicator_apply _ _ _
  have hyz : ∀ n ω, y n ω + z n ω = d n ω := fun n ω ↦ by
    rw [hy_eq]; dsimp only [z]; split_ifs <;> simp
  have hy_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (y n) := fun n ↦
    (hd.stronglyMeasurable_succ n).indicator
      ((hd.stronglyMeasurable_succ n).norm.measurableSet_le stronglyMeasurable_const)
  have hy_L2 : ∀ n, MemLp (y n) 2 P := fun n ↦
    (memLp_top_of_bound ((hy_meas n).mono (ℱ.le (n + 1))).aestronglyMeasurable (b n)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, hy_eq]
        split_ifs with hle
        · exact hle
        · simpa using (hb_pos n).le)).mono_exponent le_top
  have hy_int : ∀ n, Integrable (y n) P := fun n ↦ (hy_L2 n).integrable one_le_two
  have hz_int : ∀ n, Integrable (z n) P := fun n ↦ by
    refine ((hd.integrable n).sub (hy_int n)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.sub_apply]
    linarith [hyz n ω]
  -- Piece 1: upper-tail piece `z n` vanishes eventually a.s. via Borel–Cantelli
  have hz_ev_zero : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, z n ω = 0 := by
    have hprob_le : ∀ n : ℕ,
        P {ω | z n ω ≠ 0} ≤ ENNReal.ofReal ((∫ ω, |d n ω| ^ q ∂P) / b n ^ q) := fun n ↦ by
      let A : Set Ω := {ω | b n < |d n ω|}
      have hA_meas : MeasurableSet A :=
        measurableSet_lt measurable_const
          ((hd.stronglyMeasurable_succ n).mono (ℱ.le (n + 1))).norm.measurable
      have hsub : {ω | z n ω ≠ 0} ⊆ A := fun ω hω ↦ by
        by_contra hnot
        dsimp only [A, Set.mem_ofPred_eq] at hnot
        exact hω (ite_eq_left_iff.mpr fun h ↦ absurd (not_lt.mp hnot) h)
      have hpt : ∀ ω, A.indicator (1 : Ω → ℝ≥0∞) ω ≤
          ENNReal.ofReal (|d n ω| ^ q / b n ^ q) := fun ω ↦ by
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω, Pi.one_apply, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (one_le_abs_rpow_div_of_lt (hb_pos n) (by linarith) hω)
        · simp [hω]
      calc
        P {ω | z n ω ≠ 0} ≤ P A := measure_mono hsub
        _ = ∫⁻ ω, A.indicator (1 : Ω → ℝ≥0∞) ω ∂P := (lintegral_indicator_one hA_meas).symm
        _ ≤ ∫⁻ ω, ENNReal.ofReal (|d n ω| ^ q / b n ^ q) ∂P := lintegral_mono hpt
        _ = ENNReal.ofReal (∫ ω, |d n ω| ^ q / b n ^ q ∂P) :=
            (ofReal_integral_eq_lintegral_ofReal ((hd_q n).div_const _)
              (Filter.Eventually.of_forall fun _ ↦
                div_nonneg (Real.rpow_nonneg (abs_nonneg _) q)
                  (Real.rpow_nonneg (hb_pos n).le q))).symm
        _ = ENNReal.ofReal ((∫ ω, |d n ω| ^ q ∂P) / b n ^ q) := by rw [integral_div]
    have htsum_ne_top : (∑' n : ℕ, P {ω | z n ω ≠ 0}) ≠ ⊤ :=
      ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (tsum_le_tsum hprob_le)
    filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
    exact hω.mono fun n hn ↦ not_not.mp hn
  -- Piece 2: predictable drift piece `mY n / b n` is absolutely summable a.s.
  have hmY_sum : ∀ᵐ ω ∂P, Summable (fun n : ℕ ↦ mY n ω / b n) := by
    have hmY_eq_neg_z : ∀ n, mY n =ᵐ[P] -P[z n | ℱ n] := fun n ↦ by
      have hd_eq : d n = y n + z n := funext fun ω ↦ (hyz n ω).symm
      have hadd := condExp_add (hy_int n) (hz_int n) (ℱ n)
      rw [← hd_eq] at hadd
      filter_upwards [hd.condExp_ae_eq_zero n, hadd] with ω h0 ha
      simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply] at h0 ha ⊢
      dsimp only [mY]
      linarith
    have hmY_int_le : ∀ n : ℕ,
        ∫ ω, |mY n ω| / b n ∂P ≤ (∫ ω, |d n ω| ^ q ∂P) / b n ^ q := fun n ↦ by
      have habs_eq : ∫ ω, |mY n ω| ∂P = ∫ ω, |(P[z n | ℱ n]) ω| ∂P :=
        integral_congr_ae ((hmY_eq_neg_z n).mono fun ω hω ↦ by simp [hω])
      have hz_le : ∫ ω, |z n ω| / b n ∂P ≤ (∫ ω, |d n ω| ^ q ∂P) / b n ^ q := by
        refine (integral_mono ((hz_int n).abs.div_const _) ((hd_q n).div_const _) fun ω ↦
          abs_tail_div_le_rpow_div (d n ω) (hb_pos n) hq₁).trans_eq (integral_div _ _)
      calc
        ∫ ω, |mY n ω| / b n ∂P = (∫ ω, |mY n ω| ∂P) / b n := integral_div _ _
        _ = (∫ ω, |(P[z n | ℱ n]) ω| ∂P) / b n := by rw [habs_eq]
        _ ≤ (∫ ω, |z n ω| ∂P) / b n :=
            div_le_div_of_nonneg_right (integral_abs_condExp_le (z n)) (hb_pos n).le
        _ = ∫ ω, |z n ω| / b n ∂P := (integral_div _ _).symm
        _ ≤ (∫ ω, |d n ω| ^ q ∂P) / b n ^ q := hz_le
    have h_abs_sum := ProbabilityTheory.ae_summable_of_summable_integral
      (fun n ↦ integrable_condExp.abs.div_const (b n))
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ div_nonneg (abs_nonneg _) (hb_pos n).le)
      (Summable.of_nonneg_of_le
        (fun n ↦ integral_nonneg fun ω ↦ div_nonneg (abs_nonneg _) (hb_pos n).le)
        hmY_int_le hsum)
    refine h_abs_sum.mono fun ω hω ↦ Summable.of_norm (hω.congr fun n ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hb_pos n)]
  -- Piece 3: bounded centered martingale-difference piece `dTilde n / b n` converges a.s.
  have hdTilde_L2 : ∀ n, MemLp (dTilde n) 2 P :=
    fun n ↦ ProbabilityTheory.memLp_sub_condExp one_le_two (hy_L2 n)
  have hdTilde_mds : IsMartingaleDifference dTilde ℱ P := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun n ↦ (hy_meas n).sub
        ((stronglyMeasurable_condExp (m := ℱ n) (μ := P) (f := y n)).mono
          (ℱ.mono (Nat.le_succ n))),
      fun n ↦ (hdTilde_L2 n).integrable one_le_two, fun n ↦ ?_⟩
    have hself : P[mY n | ℱ n] = mY n :=
      condExp_of_stronglyMeasurable (ℱ.le n) stronglyMeasurable_condExp integrable_condExp
    filter_upwards [condExp_sub (hy_int n) integrable_condExp (ℱ n)] with ω hsub
    have hself_ω : (P[mY n | ℱ n]) ω = mY n ω := congr_fun hself ω
    change (P[y n - mY n | ℱ n]) ω = 0
    rw [Pi.sub_apply] at hsub
    linarith
  let w : ℕ → Ω → ℝ := fun n _ ↦ (b n)⁻¹
  have hw_L2 : ∀ n, MemLp (fun ω ↦ w n ω • dTilde n ω) 2 P :=
    fun n ↦ (hdTilde_L2 n).const_smul (b n)⁻¹
  have hsum_dTilde : Summable (fun n ↦ ∫ ω, w n ω ^ 2 * ‖dTilde n ω‖ ^ 2 ∂P) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun n ↦ ?_) hsum
    have horth : ∫ ω, dTilde n ω ^ 2 ∂P ≤ ∫ ω, y n ω ^ 2 ∂P := by
      simpa only [dTilde, mY, Pi.zero_apply, sub_zero] using
        ProbabilityTheory.integral_sub_condExp_sq_le (ℱ.le n) (hy_L2 n) (Z := 0)
          aestronglyMeasurable_const (MemLp.zero (p := 2))
    have hy_sq_le : ∫ ω, y n ω ^ 2 / b n ^ 2 ∂P ≤ (∫ ω, |d n ω| ^ q ∂P) / b n ^ q := by
      refine (integral_mono ((hy_L2 n).integrable_sq.div_const _) ((hd_q n).div_const _) fun ω ↦
        ?_).trans_eq (integral_div _ _)
      rw [hy_eq]
      exact sq_trunc_div_le_rpow_div (d n ω) (hb_pos n) hq₂
    calc
      ∫ ω, w n ω ^ 2 * ‖dTilde n ω‖ ^ 2 ∂P
        = (b n)⁻¹ ^ 2 * ∫ ω, dTilde n ω ^ 2 ∂P := by
            simp_rw [w, Real.norm_eq_abs, sq_abs]
            exact integral_const_mul _ _
      _ ≤ (b n)⁻¹ ^ 2 * ∫ ω, y n ω ^ 2 ∂P :=
            mul_le_mul_of_nonneg_left horth (sq_nonneg _)
      _ = ∫ ω, y n ω ^ 2 / b n ^ 2 ∂P := by
            rw [inv_pow, inv_mul_eq_div, ← integral_div]
      _ ≤ (∫ ω, |d n ω| ^ q ∂P) / b n ^ q := hy_sq_le
  obtain ⟨S_lim, _, _, hdTilde_ae⟩ :=
    hdTilde_mds.exists_memLp_two_and_ae_tendsto_weightedNoiseSum (w := w)
      (fun _ ↦ stronglyMeasurable_const) hw_L2 hsum_dTilde
  filter_upwards [hz_ev_zero, hmY_sum, hdTilde_ae] with ω hzω hmYω hdTω
  obtain ⟨N, hN⟩ := eventually_atTop.mp hzω
  have hz_sum : Summable (fun k : ℕ ↦ z k ω / b k) :=
    summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ by
      rw [hN k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk)), zero_div]
  refine ⟨(∑' k, z k ω / b k) + (∑' k, mY k ω / b k) + S_lim ω, ?_⟩
  refine ((hz_sum.hasSum.tendsto_sum_nat.add hmYω.hasSum.tendsto_sum_nat).add hdTω).congr
    fun n ↦ ?_
  rw [weightedNoiseSum_def, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdecomp : d k ω = z k ω + mY k ω + dTilde k ω := by
    dsimp only [dTilde]
    linarith [hyz k ω]
  dsimp only [w]
  rw [smul_eq_mul, inv_mul_eq_div, hdecomp]
  ring

/-- **Chow's $L^q$ strong law of large numbers** (`0`-indexed `Finset.range (n + 1)` Kronecker
form): on a finite measure space, if `d` is a real-valued martingale-difference sequence,
`q ∈ [1, 2]`, `b : ℕ → ℝ` is positive, monotone, and diverges to `+∞`, each `|d n| ^ q` is
integrable, and `∑' n, (∫ ω, |d n ω| ^ q ∂P) / b n ^ q < ∞`, then
`(b n)⁻¹ * ∑ k ∈ Finset.range (n + 1), d k ω → 0` almost everywhere. -/
theorem IsMartingaleDifference.ae_tendsto_inv_mul_sum_range_succ_zero_of_summable_rpow
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m₀} {d : ℕ → Ω → ℝ} (hd : IsMartingaleDifference d ℱ P)
    {q : ℝ} (hq₁ : 1 ≤ q) (hq₂ : q ≤ 2) {b : ℕ → ℝ}
    (hb_pos : ∀ n : ℕ, 0 < b n) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hd_q : ∀ n : ℕ, Integrable (fun ω ↦ |d n ω| ^ q) P)
    (hsum : Summable (fun n : ℕ ↦ (∫ ω, |d n ω| ^ q ∂P) / b n ^ q)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (b n)⁻¹ * ∑ k ∈ Finset.range (n + 1), d k ω) atTop (𝓝 0) := by
  filter_upwards [hd.ae_exists_tendsto_sum_div_of_summable_rpow hq₁ hq₂ hb_pos hd_q hsum]
    with ω ⟨L, hL⟩
  exact Real.tendsto_inv_mul_sum_range_succ_zero_of_tendsto_sum_div (hb_pos 0) hb_mono hb_top hL

/-- **Chow's $L^q$ strong law of large numbers** (`0`-indexed `Finset.range n` Kronecker form):
under the hypotheses of
`MeasureTheory.IsMartingaleDifference.ae_tendsto_inv_mul_sum_range_succ_zero_of_summable_rpow`,
`(b n)⁻¹ * ∑ k ∈ Finset.range n, d k ω → 0` almost everywhere. -/
theorem IsMartingaleDifference.ae_tendsto_inv_mul_sum_range_zero_of_summable_rpow
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m₀} {d : ℕ → Ω → ℝ} (hd : IsMartingaleDifference d ℱ P)
    {q : ℝ} (hq₁ : 1 ≤ q) (hq₂ : q ≤ 2) {b : ℕ → ℝ}
    (hb_pos : ∀ n : ℕ, 0 < b n) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hd_q : ∀ n : ℕ, Integrable (fun ω ↦ |d n ω| ^ q) P)
    (hsum : Summable (fun n : ℕ ↦ (∫ ω, |d n ω| ^ q ∂P) / b n ^ q)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (b n)⁻¹ * ∑ k ∈ Finset.range n, d k ω) atTop (𝓝 0) := by
  filter_upwards [hd.ae_exists_tendsto_sum_div_of_summable_rpow hq₁ hq₂ hb_pos hd_q hsum]
    with ω ⟨L, hL⟩
  exact Real.tendsto_inv_mul_sum_range_zero_of_tendsto_sum_div (hb_pos 0) hb_mono hb_top hL

/-- Uniformly bounded `q`-th moment corollary (`0`-indexed `Finset.range (n + 1)` form) for
`q ∈ (1, 2]`: if `∃ C, ∀ n, ∫ ω, |d n ω| ^ q ∂P ≤ C`, then
`((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), d k ω → 0` almost everywhere. -/
theorem IsMartingaleDifference.ae_tendsto_inv_succ_mul_sum_range_succ_zero_of_bdd_rpow
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m₀} {d : ℕ → Ω → ℝ} (hd : IsMartingaleDifference d ℱ P)
    {q : ℝ} (hq₁ : 1 < q) (hq₂ : q ≤ 2)
    (hd_q : ∀ n : ℕ, Integrable (fun ω ↦ |d n ω| ^ q) P)
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, ∫ ω, |d n ω| ^ q ∂P ≤ C) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), d k ω)
        atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbdd
  have hp_sum : Summable (fun n : ℕ ↦ C / ((n + 1 : ℕ) : ℝ) ^ q) :=
    (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hq₁)).mul_left C).congr
      fun n ↦ by rw [mul_one_div]
  have hsum : Summable (fun n : ℕ ↦ (∫ ω, |d n ω| ^ q ∂P) / ((n + 1 : ℕ) : ℝ) ^ q) :=
    Summable.of_nonneg_of_le
      (fun n ↦ div_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
        (by positivity))
      (fun n ↦ div_le_div_of_nonneg_right (hC n) (by positivity)) hp_sum
  exact hd.ae_tendsto_inv_mul_sum_range_succ_zero_of_summable_rpow hq₁.le hq₂
    (fun n ↦ by positivity) (fun i j hij ↦ by exact_mod_cast Nat.add_le_add_right hij 1)
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) hd_q hsum

end MeasureTheory

/-! ### One-Indexed `Finset.Icc 1 n` Cesàro and Weighted Strong Laws -/

namespace ProbabilityTheory

/-- Reindexing equivalence between the shifted summability condition
`Summable (fun t : ℕ ↦ a (t + 1) / ((t + 1 : ℕ) : ℝ) ^ q)` and the `0`-masked `1`-indexed series
`Summable (fun t : ℕ ↦ if t = 0 then 0 else a t / (t : ℝ) ^ q)`. -/
theorem summable_rpow_div_succ_iff_ite (a : ℕ → ℝ) (q : ℝ) :
    Summable (fun t : ℕ ↦ a (t + 1) / ((t + 1 : ℕ) : ℝ) ^ q) ↔
      Summable (fun t : ℕ ↦ if t = 0 then 0 else a t / (t : ℝ) ^ q) := by
  rw [← summable_nat_add_iff 1 (f := fun t : ℕ ↦ if t = 0 then 0 else a t / (t : ℝ) ^ q)]
  simp

/-- **Chow's $L^q$ strong law of large numbers** (`1`-indexed `Finset.Icc 1 n` general Kronecker
weight form): on a finite measure space, if `(D t)_{t ≥ 1}` is adapted to `ℱ` with
`P[D t | ℱ (t - 1)] =ᵐ[P] 0` and integrable `|D t| ^ q` for `q ∈ [1, 2]`, `b : ℕ → ℝ` is monotone
on `Set.Ici 1` with `0 < b 1` and `b n → +∞`, and
`∑' t, (∫ ω, |D (t + 1) ω| ^ q ∂P) / b (t + 1) ^ q < ∞`, then
`(b n)⁻¹ * ∑ t ∈ Finset.Icc 1 n, D t ω → 0` almost everywhere (with `Integrable (D t) P` inferred
automatically from `1 ≤ q`). -/
theorem ae_tendsto_inv_mul_sum_Icc_zero_of_martingale_diff_rpow_weight
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m₀} {D : ℕ → Ω → ℝ} {q : ℝ} (hq₁ : 1 ≤ q) (hq₂ : q ≤ 2)
    (hD_meas : ∀ t : ℕ, 1 ≤ t → StronglyMeasurable[ℱ t] (D t))
    (hD_mart : ∀ t : ℕ, 1 ≤ t → P[D t | ℱ (t - 1)] =ᵐ[P] 0)
    (hD_q : ∀ t : ℕ, 1 ≤ t → Integrable (fun ω ↦ |D t ω| ^ q) P)
    {b : ℕ → ℝ} (hb1 : 0 < b 1) (hb_mono : MonotoneOn b (Set.Ici 1))
    (hb_top : Tendsto b atTop atTop)
    (hsum : Summable (fun t : ℕ ↦ (∫ ω, |D (t + 1) ω| ^ q ∂P) / b (t + 1) ^ q)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (b n)⁻¹ * ∑ t ∈ Finset.Icc 1 n, D t ω) atTop (𝓝 0) := by
  let d : ℕ → Ω → ℝ := fun k ↦ D (k + 1)
  let b' : ℕ → ℝ := fun k ↦ b (k + 1)
  have hd : IsMartingaleDifference d ℱ P := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun k ↦ hD_meas (k + 1) (by omega), fun k ↦ ?_,
      fun k ↦ by simpa [d] using hD_mart (k + 1) (by omega)⟩
    exact integrable_of_integrable_abs_rpow hq₁
      ((hD_meas (k + 1) (by omega)).mono (ℱ.le (k + 1))).aestronglyMeasurable
      (hD_q (k + 1) (by omega))
  have hb'_pos : ∀ k : ℕ, 0 < b' k :=
    fun k ↦ hb1.trans_le (hb_mono (by simp) (by simp) (by omega))
  have hb'_mono : Monotone b' :=
    fun i j hij ↦ hb_mono (by simp) (by simp) (Nat.add_le_add_right hij 1)
  have hb'_top : Tendsto b' atTop atTop := hb_top.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hd.ae_tendsto_inv_mul_sum_range_succ_zero_of_summable_rpow hq₁ hq₂ hb'_pos
    hb'_mono hb'_top (fun k ↦ hD_q (k + 1) (by omega)) hsum] with ω hω
  refine (tendsto_add_atTop_iff_nat 1).mp (hω.congr fun m ↦ ?_)
  rw [sum_Icc_one_eq_sum_range_succ_nat (fun t ↦ D t ω) (m + 1)]

/-- **Chow's $L^q$ strong law of large numbers** (`1`-indexed Cesàro `Finset.Icc 1 n` form): on a
finite measure space, if `(D t)_{t ≥ 1}` is adapted to `ℱ` with `P[D t | ℱ (t - 1)] =ᵐ[P] 0` and
integrable `|D t| ^ q` for `q ∈ [1, 2]`, and
`∑' t, (∫ ω, |D (t + 1) ω| ^ q ∂P) / ((t + 1 : ℕ) : ℝ) ^ q < ∞`, then
`(n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, D t ω → 0` almost everywhere. -/
theorem ae_tendsto_inv_mul_sum_Icc_zero_of_martingale_diff_rpow
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m₀} {D : ℕ → Ω → ℝ} {q : ℝ} (hq₁ : 1 ≤ q) (hq₂ : q ≤ 2)
    (hD_meas : ∀ t : ℕ, 1 ≤ t → StronglyMeasurable[ℱ t] (D t))
    (hD_mart : ∀ t : ℕ, 1 ≤ t → P[D t | ℱ (t - 1)] =ᵐ[P] 0)
    (hD_q : ∀ t : ℕ, 1 ≤ t → Integrable (fun ω ↦ |D t ω| ^ q) P)
    (hsum : Summable (fun t : ℕ ↦ (∫ ω, |D (t + 1) ω| ^ q ∂P) / ((t + 1 : ℕ) : ℝ) ^ q)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, D t ω) atTop (𝓝 0) :=
  ae_tendsto_inv_mul_sum_Icc_zero_of_martingale_diff_rpow_weight hq₁ hq₂ hD_meas hD_mart hD_q
    (b := fun n : ℕ ↦ (n : ℝ)) (by norm_num) (fun _ _ _ _ hij ↦ Nat.cast_le.mpr hij)
    tendsto_natCast_atTop_atTop hsum

/-- `0`-masked `1`-indexed summability variant of
`ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_zero_of_martingale_diff_rpow`. -/
theorem ae_tendsto_inv_mul_sum_Icc_zero_of_martingale_diff_rpow_ite
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m₀} {D : ℕ → Ω → ℝ} {q : ℝ} (hq₁ : 1 ≤ q) (hq₂ : q ≤ 2)
    (hD_meas : ∀ t : ℕ, 1 ≤ t → StronglyMeasurable[ℱ t] (D t))
    (hD_mart : ∀ t : ℕ, 1 ≤ t → P[D t | ℱ (t - 1)] =ᵐ[P] 0)
    (hD_q : ∀ t : ℕ, 1 ≤ t → Integrable (fun ω ↦ |D t ω| ^ q) P)
    (hsum : Summable (fun t : ℕ ↦ if t = 0 then 0 else (∫ ω, |D t ω| ^ q ∂P) / (t : ℝ) ^ q)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, D t ω) atTop (𝓝 0) :=
  ae_tendsto_inv_mul_sum_Icc_zero_of_martingale_diff_rpow hq₁ hq₂ hD_meas hD_mart hD_q
    ((summable_rpow_div_succ_iff_ite (fun t ↦ ∫ ω, |D t ω| ^ q ∂P) q).mpr hsum)

/-- **Uniformly bounded $q$-th moment martingale strong law** (`1`-indexed `Finset.Icc 1 n` form):
on a finite measure space, if `1 < q ≤ 2` and `(D t)_{t ≥ 1}` is adapted to `ℱ` with
`P[D t | ℱ (t - 1)] =ᵐ[P] 0`, `|D t| ^ q` integrable, and uniformly bounded `q`-th moments
`∃ C, ∀ t ≥ 1, ∫ ω, |D t ω| ^ q ∂P ≤ C`, then
`(n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, D t ω → 0` almost everywhere. -/
theorem ae_tendsto_inv_mul_sum_Icc_zero_of_bdd_rpow
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m₀} {D : ℕ → Ω → ℝ} {q : ℝ} (hq₁ : 1 < q) (hq₂ : q ≤ 2)
    (hD_meas : ∀ t : ℕ, 1 ≤ t → StronglyMeasurable[ℱ t] (D t))
    (hD_mart : ∀ t : ℕ, 1 ≤ t → P[D t | ℱ (t - 1)] =ᵐ[P] 0)
    (hD_q : ∀ t : ℕ, 1 ≤ t → Integrable (fun ω ↦ |D t ω| ^ q) P)
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t → ∫ ω, |D t ω| ^ q ∂P ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, D t ω) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbdd
  have hp_sum : Summable (fun t : ℕ ↦ C / ((t + 1 : ℕ) : ℝ) ^ q) :=
    (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hq₁)).mul_left C).congr
      fun t ↦ by rw [mul_one_div]
  have hsum : Summable (fun t : ℕ ↦ (∫ ω, |D (t + 1) ω| ^ q ∂P) / ((t + 1 : ℕ) : ℝ) ^ q) :=
    Summable.of_nonneg_of_le
      (fun t ↦ div_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
        (by positivity))
      (fun t ↦ div_le_div_of_nonneg_right (hC (t + 1) (by omega)) (by positivity)) hp_sum
  exact ae_tendsto_inv_mul_sum_Icc_zero_of_martingale_diff_rpow hq₁.le hq₂ hD_meas hD_mart hD_q
    hsum

/-! ### Non-Vacuity and Sharpness Witnesses on the Infinite Rademacher Space -/

section Witnesses

private noncomputable abbrev radSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure

private lemma radSeq_eval_map (t : ℕ) :
    radSeqMeasure.map (fun ω : ℕ → ℝ ↦ ω t) = TauCeti.Probability.rademacherMeasure :=
  Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) t

private lemma radSeq_ae_abs_eq_one (t : ℕ) :
    ∀ᵐ ω ∂radSeqMeasure, |ω t| = 1 := by
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (radSeq_eval_map t)] with ω hω
  rcases hω with h1 | h1 <;> simp [h1]

private lemma radSeq_integral_eval_zero (t : ℕ) :
    ∫ ω, ω t ∂radSeqMeasure = 0 := by
  have hm : AEMeasurable (fun ω : ℕ → ℝ ↦ ω t) radSeqMeasure :=
    (measurable_pi_apply t).aemeasurable
  have hmap := integral_map hm (f := fun x : ℝ ↦ x) stronglyMeasurable_id.aestronglyMeasurable
  rw [radSeq_eval_map t, TauCeti.Probability.integral_id_rademacherMeasure] at hmap
  exact hmap.symm

private lemma radSeq_stronglyMeasurable_eval (i : ℕ) :
    StronglyMeasurable (fun ω : ℕ → ℝ ↦ ω i) :=
  (measurable_pi_apply i).stronglyMeasurable

private noncomputable def radNatFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  Filtration.natural (fun i (ω : ℕ → ℝ) ↦ ω i) radSeq_stronglyMeasurable_eval

private lemma radSeq_condExp_eval_zero {t : ℕ} (ht : 1 ≤ t) :
    radSeqMeasure[fun ω : ℕ → ℝ ↦ ω t | radNatFiltration (t - 1)] =ᵐ[radSeqMeasure] 0 := by
  have h_indep : iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) radSeqMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  refine (h_indep.condExp_natural_ae_eq_of_lt radSeq_stronglyMeasurable_eval
    (by omega : t - 1 < t)).trans ?_
  exact Filter.Eventually.of_forall fun _ ↦ radSeq_integral_eval_zero t

/-- **Non-vacuity witness** on the infinite Rademacher product space `ℕ → ℝ`: exhibits a
probability measure `P`, its natural filtration `ℱ`, and an infinite-horizon martingale-difference
sequence `D` with strictly positive constant `q`-th moments `∫ ω, |D t ω| ^ q ∂P = 1` at every
step `t ≥ 1` for all `q ∈ (1, 2]`, whose Cesàro averages converge to `0` almost everywhere. -/
theorem exists_nontrivial_chowStrongLaw_rademacher_witness :
    ∃ (P : Measure (ℕ → ℝ)) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
      (D : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      (∀ t : ℕ, 1 ≤ t → StronglyMeasurable[ℱ t] (D t)) ∧
      (∀ t : ℕ, 1 ≤ t → P[D t | ℱ (t - 1)] =ᵐ[P] 0) ∧
      (∀ (q : ℝ) (t : ℕ), 1 ≤ t → Integrable (fun ω ↦ |D t ω| ^ q) P) ∧
      (∀ (q : ℝ) (t : ℕ), 1 ≤ t → ∫ ω, |D t ω| ^ q ∂P = 1) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, D t ω) atTop (𝓝 0) := by
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have h_meas : ∀ t : ℕ, 1 ≤ t → StronglyMeasurable[radNatFiltration t] (X t) :=
    fun t _ ↦ Filtration.stronglyAdapted_natural radSeq_stronglyMeasurable_eval t
  have h_mart : ∀ t : ℕ, 1 ≤ t →
      radSeqMeasure[X t | radNatFiltration (t - 1)] =ᵐ[radSeqMeasure] 0 :=
    fun _ ht ↦ radSeq_condExp_eval_zero ht
  have h_abs_one : ∀ (q : ℝ) (t : ℕ),
      (fun ω : ℕ → ℝ ↦ |X t ω| ^ q) =ᵐ[radSeqMeasure] fun _ ↦ (1 : ℝ) := fun q t ↦
    (radSeq_ae_abs_eq_one t).mono fun ω hω ↦ by dsimp only [X]; rw [hω, Real.one_rpow]
  have h_int : ∀ (q : ℝ) (t : ℕ), 1 ≤ t → Integrable (fun ω ↦ |X t ω| ^ q) radSeqMeasure :=
    fun q t _ ↦ (integrable_const (1 : ℝ)).congr (h_abs_one q t).symm
  have h_mom : ∀ (q : ℝ) (t : ℕ), 1 ≤ t → ∫ ω, |X t ω| ^ q ∂radSeqMeasure = 1 := fun q t _ ↦ by
    rw [integral_congr_ae (h_abs_one q t), integral_const, probReal_univ, one_smul]
  refine ⟨radSeqMeasure, radNatFiltration, X, inferInstance, h_meas, h_mart, h_int, h_mom, ?_⟩
  exact ae_tendsto_inv_mul_sum_Icc_zero_of_bdd_rpow (q := 3 / 2) (by norm_num) (by norm_num)
    h_meas h_mart (h_int (3 / 2)) ⟨1, fun t ht ↦ (h_mom (3 / 2) t ht).le⟩

/-- **Sharpness of moment-series summability**: exhibits a genuine martingale-difference sequence
`D t ω = t * ω t` on the infinite Rademacher product space with finite `q`-th moments at every
step for all `q ∈ [1, 2]`, but non-summable series `∑ (∫ |D (t + 1)| ^ q) / (t + 1) ^ q = ∞`,
for which `(n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, D t ω` fails to converge to `0` almost everywhere. -/
theorem exists_martingale_diff_not_summable_rpow_cesaro_diverge :
    ∃ (P : Measure (ℕ → ℝ)) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
      (D : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      (∀ t : ℕ, 1 ≤ t → StronglyMeasurable[ℱ t] (D t)) ∧
      (∀ t : ℕ, 1 ≤ t → P[D t | ℱ (t - 1)] =ᵐ[P] 0) ∧
      (∀ (q : ℝ) (t : ℕ), 1 ≤ t → Integrable (fun ω ↦ |D t ω| ^ q) P) ∧
      (∀ q : ℝ, ¬ Summable (fun t : ℕ ↦
        (∫ ω, |D (t + 1) ω| ^ q ∂P) / ((t + 1 : ℕ) : ℝ) ^ q)) ∧
      ∀ᵐ ω ∂P, ¬ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, D t ω) atTop (𝓝 0) := by
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  let D : ℕ → (ℕ → ℝ) → ℝ := fun t ω ↦ (t : ℝ) * ω t
  have h_meas : ∀ t : ℕ, 1 ≤ t → StronglyMeasurable[radNatFiltration t] (D t) := fun t _ ↦
    stronglyMeasurable_const.mul
      (Filtration.stronglyAdapted_natural radSeq_stronglyMeasurable_eval t)
  have h_mart : ∀ t : ℕ, 1 ≤ t →
      radSeqMeasure[D t | radNatFiltration (t - 1)] =ᵐ[radSeqMeasure] 0 := fun t ht ↦ by
    change radSeqMeasure[(t : ℝ) • X t | radNatFiltration (t - 1)] =ᵐ[radSeqMeasure] 0
    filter_upwards [condExp_smul (t : ℝ) (X t) (radNatFiltration (t - 1)),
      radSeq_condExp_eval_zero ht] with ω h1 h2
    simp only [Pi.smul_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, smul_zero]
  have h_abs_D : ∀ (q : ℝ) (t : ℕ),
      (fun ω : ℕ → ℝ ↦ |D t ω| ^ q) =ᵐ[radSeqMeasure] fun _ ↦ (t : ℝ) ^ q := fun q t ↦
    (radSeq_ae_abs_eq_one t).mono fun ω hω ↦ by
      dsimp only [D]
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg t : (0 : ℝ) ≤ (t : ℝ)), hω, mul_one]
  have h_int : ∀ (q : ℝ) (t : ℕ), 1 ≤ t → Integrable (fun ω ↦ |D t ω| ^ q) radSeqMeasure :=
    fun q t _ ↦ (integrable_const ((t : ℝ) ^ q)).congr (h_abs_D q t).symm
  have h_not_sum : ∀ q : ℝ, ¬ Summable (fun t : ℕ ↦
      (∫ ω, |D (t + 1) ω| ^ q ∂radSeqMeasure) / ((t + 1 : ℕ) : ℝ) ^ q) := fun q hsum ↦ by
    have hterm :
        (fun t : ℕ ↦ (∫ ω, |D (t + 1) ω| ^ q ∂radSeqMeasure) / ((t + 1 : ℕ) : ℝ) ^ q) =
        fun _ ↦ (1 : ℝ) := by
      ext t
      rw [integral_congr_ae (h_abs_D q (t + 1)), integral_const, probReal_univ, one_smul,
        div_self (by positivity)]
    rw [hterm] at hsum
    exact absurd hsum.tendsto_atTop_zero (by simp)
  refine ⟨radSeqMeasure, radNatFiltration, D, inferInstance, h_meas, h_mart, h_int, h_not_sum, ?_⟩
  filter_upwards [ae_all_iff.mpr radSeq_ae_abs_eq_one] with ω hω hconv
  have hdiv := (tendsto_div_zero_of_tendsto_cesaro_zero hconv).abs
  rw [abs_zero] at hdiv
  have h1 : (fun n : ℕ ↦ |D (n + 1) ω / ((n + 1 : ℕ) : ℝ)|) = fun _ ↦ (1 : ℝ) := by
    ext n
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [D]
    rw [mul_div_cancel_left₀ _ hn1, hω (n + 1)]
  rw [h1] at hdiv
  exact absurd (tendsto_nhds_unique hdiv tendsto_const_nhds) zero_ne_one

/-- **Sharpness of martingale conditional centering**: exhibits an adapted constant-drift sequence
`D t ω = 1` satisfying `q`-th moment integrability and normalized series summability for every
`q ∈ (1, 2]`, but violating `P[D t | ℱ (t - 1)] =ᵐ[P] 0`, whose Cesàro averages converge to `1`
rather than `0` everywhere. -/
theorem exists_adapted_summable_rpow_not_martingale_diff_cesaro_diverge :
    ∃ (P : Measure (ℕ → ℝ)) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
      (D : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      (∀ t : ℕ, 1 ≤ t → StronglyMeasurable[ℱ t] (D t)) ∧
      (∀ (q : ℝ) (t : ℕ), 1 ≤ t → Integrable (fun ω ↦ |D t ω| ^ q) P) ∧
      (∀ q : ℝ, 1 < q → Summable (fun t : ℕ ↦
        (∫ ω, |D (t + 1) ω| ^ q ∂P) / ((t + 1 : ℕ) : ℝ) ^ q)) ∧
      ¬ (∀ t : ℕ, 1 ≤ t → P[D t | ℱ (t - 1)] =ᵐ[P] 0) ∧
      ∀ ω : ℕ → ℝ,
        ¬ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, D t ω) atTop (𝓝 0) := by
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
    Filtration.const ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) le_rfl
  let D : ℕ → (ℕ → ℝ) → ℝ := fun _ _ ↦ 1
  have h_int : ∀ (q : ℝ) (t : ℕ), 1 ≤ t → Integrable (fun ω ↦ |D t ω| ^ q) radSeqMeasure :=
    fun _ _ _ ↦ by simp [D]
  have h_sum : ∀ q : ℝ, 1 < q → Summable (fun t : ℕ ↦
      (∫ ω, |D (t + 1) ω| ^ q ∂radSeqMeasure) / ((t + 1 : ℕ) : ℝ) ^ q) := fun q hq ↦
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hq)).congr fun t ↦ by
      simp [D, one_div]
  have h_not_mart : ¬ (∀ t : ℕ, 1 ≤ t → radSeqMeasure[D t | ℱ (t - 1)] =ᵐ[radSeqMeasure] 0) :=
      fun hm ↦ by
    have h1 := hm 1 le_rfl
    have h0 : (1 : ℝ) = 0 := by
      calc
        (1 : ℝ) = ∫ ω, D 1 ω ∂radSeqMeasure := by simp [D]
        _ = ∫ ω, (radSeqMeasure[D 1 | ℱ 0]) ω ∂radSeqMeasure := (integral_condExp (ℱ.le 0)).symm
        _ = 0 := (integral_congr_ae h1).trans (by simp)
    exact one_ne_zero h0
  refine ⟨radSeqMeasure, ℱ, D, inferInstance, fun _ _ ↦ stronglyMeasurable_const, h_int,
    h_sum, h_not_mart, fun ω h0 ↦ ?_⟩
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, D t ω) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [D, Nat.card_Icc, hn0]
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

end Witnesses

end ProbabilityTheory
