module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBesselHolographic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Small-Argument Logarithmic Asymptotics of Macdonald's Modified Bessel Functions

Small-argument derivative, strict monotonicity, quantitative logarithmic remainder estimates, and
asymptotic equivalences near `0⁺` for Macdonald's modified Bessel function `Real.besselK`:

1. **Derivatives and strict monotonicity on `(0, ∞)`**: `Real.hasDerivAt_besselK_one`,
   `Real.hasDerivAt_besselK_zero_add_log`, strict anti-monotonicity of `z ↦ z * K_1(z)` (using
   `Real.hasDerivAt_mul_besselK_one` from `ModifiedBesselHolographic`), the global bound
   `z * K_1(z) < 1` (`K_1(z) < z⁻¹`) for all `z > 0`, and strict monotonicity and strict positivity
   of `z ↦ K_0(z) + log(z / 2) + γ` on `(0, ∞)`.
2. **Quantitative order-`0` and order-`1` logarithmic remainders**: sharp bounds on `(0, 1 / 2]`
   and `𝓝[>] 0` Big-O asymptotics
   `K_0(z) + log(z / 2) + γ = O(z^2 log z)` and `K_1(z) - (z⁻¹ + (1 / 2) z log z) = O(z)`,
   together with the leading equivalences `K_0(z) ~ -log z` and `K_1(z) ~ z⁻¹` as `z → 0⁺`.
3. **General non-zero real order asymptotics**: two-term `O(z^{ν + 2})` expansion for
   `-1 < ν < 0` and leading power equivalences `K_ν(z) ~ (1 / 2) Γ(|ν|) (z / 2)^{-|ν|}` for every
   `ν ≠ 0`.
4. **Concrete witnesses**: positivity and upper bound at `z = 1 / 2` and half-integer
   specializations at `ν = ±1 / 2`.

## Main declarations

* `Real.hasDerivAt_besselK_one`, `Real.hasDerivAt_besselK_zero_add_log`,
  `Real.strictAntiOn_mul_besselK_one`, `Real.mul_besselK_one_lt_one`,
  `Real.one_sub_mul_besselK_one_pos`, `Real.besselK_one_lt_inv`,
  `Real.strictMonoOn_besselK_zero_add_log`, `Real.besselK_zero_add_log_pos`: derivatives,
  strict monotonicity, and sharp positivity bounds on `(0, ∞)`.
* `Real.exists_abs_besselK_zero_add_log_le`, `Real.isBigO_besselK_zero_add_log`,
  `Real.isEquivalent_besselK_zero_neg_log`: quantitative `O(z^2 |log z|)` error bound and
  leading `-log z` equivalence for `K_0`.
* `Real.exists_abs_besselK_one_sub_le`,
  `Real.isBigO_besselK_one_sub_inv_sub_half_mul_log`,
  `Real.isEquivalent_besselK_one_inv`: quantitative `O(z)` two-term expansion and `z⁻¹` equivalence
  for `K_1`.
* `Real.besselK_sub_eq_of_neg_one_lt_zero`, `Real.isEquivalent_besselK_nhdsGT_zero_of_pos`,
  `Real.isEquivalent_besselK_nhdsGT_zero_of_neg`: two-term `O(z^{ν + 2})` expansion on
  `(-1, 0)` and leading `𝓝[>] 0` equivalences for all `ν ≠ 0`.
* `Real.besselK_zero_add_log_pos_half`, `Real.besselK_one_half_sub_witness`,
  `Real.besselK_neg_one_half_sub_witness`: concrete evaluations at `z = 1 / 2` and `ν = ±1 / 2`.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Topology Real

namespace Real

/-! ### Derivatives, strict monotonicity, and global sign bounds on `(0, ∞)` -/

/-- For `0 < z`, `Real.besselK 1` has derivative `-besselK 0 z - besselK 1 z / z` at `z`. -/
theorem hasDerivAt_besselK_one {z : ℝ} (hz : 0 < z) :
    HasDerivAt (besselK 1) (-besselK 0 z - besselK 1 z / z) z := by
  refine (hasDerivAt_besselK 1 hz).congr_deriv ?_
  have hrec := besselK_add_one_sub_besselK_sub_one 1 hz
  rw [show (1 : ℝ) - 1 = 0 by norm_num] at hrec ⊢
  rw [show (2 : ℝ) * 1 / z * besselK 1 z = 2 * (besselK 1 z / z) by ring] at hrec
  linarith

/-- For `0 < z`, `t ↦ besselK 0 t + log (t / 2) + eulerMascheroniConstant` has derivative
`(1 - z * besselK 1 z) / z` at `z`. -/
theorem hasDerivAt_besselK_zero_add_log {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ besselK 0 t + Real.log (t / 2) + eulerMascheroniConstant)
      ((1 - z * besselK 1 z) / z) z := by
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t / 2)) z⁻¹ z := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) z := by
      simpa using (hasDerivAt_id z).div_const 2
    refine ((hasDerivAt_log (half_pos hz).ne').comp z hdiv).congr_deriv ?_
    field_simp [hz.ne']
  have htot := ((hasDerivAt_besselK_zero hz).add hlog).add_const eulerMascheroniConstant
  refine htot.congr_deriv ?_
  field_simp [hz.ne']
  ring

/-- The function `z ↦ z * besselK 1 z` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_mul_besselK_one : StrictAntiOn (fun z : ℝ ↦ z * besselK 1 z) (Ioi 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0) (f' := fun x ↦ -x * besselK 0 x)
    ?_ ?_ ?_
  · intro x (hx : 0 < x)
    exact (hasDerivAt_mul_besselK_one hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro x (hx : 0 < x)
    exact (hasDerivAt_mul_besselK_one hx).hasDerivWithinAt
  · rw [interior_Ioi]
    intro x (hx : 0 < x)
    have hb : 0 < besselK 0 x := besselK_pos 0 hx
    nlinarith

/-- For every `z > 0`, `z * besselK 1 z < 1`. -/
theorem mul_besselK_one_lt_one {z : ℝ} (hz : 0 < z) : z * besselK 1 z < 1 := by
  have hlim : Tendsto (fun x : ℝ ↦ x * besselK 1 x) (𝓝[>] 0) (𝓝 1) := by
    have h1 := tendsto_rpow_mul_besselK_nhdsGT_zero one_pos
    rw [sub_self, rpow_zero, one_mul, Gamma_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [rpow_one]
  have hz2 : 0 < z / 2 := half_pos hz
  have hle : (z / 2) * besselK 1 (z / 2) ≤ 1 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hz2] with x hx
    exact strictAntiOn_mul_besselK_one.antitoneOn hx.1 hz2 hx.2.le
  have hlt : z * besselK 1 z < (z / 2) * besselK 1 (z / 2) :=
    strictAntiOn_mul_besselK_one hz2 hz (half_lt_self hz)
  exact hlt.trans_le hle

/-- For every `z > 0`, `0 < 1 - z * besselK 1 z`. -/
theorem one_sub_mul_besselK_one_pos {z : ℝ} (hz : 0 < z) : 0 < 1 - z * besselK 1 z :=
  sub_pos.mpr (mul_besselK_one_lt_one hz)

/-- For every `z > 0`, `besselK 1 z < z⁻¹`. -/
theorem besselK_one_lt_inv {z : ℝ} (hz : 0 < z) : besselK 1 z < z⁻¹ := by
  have hlt := mul_besselK_one_lt_one hz
  calc besselK 1 z = (z * besselK 1 z) / z := by field_simp [hz.ne']
    _ < 1 / z := div_lt_div_of_pos_right hlt hz
    _ = z⁻¹ := one_div z

/-- The regularized order-`0` Macdonald function `z ↦ besselK 0 z + log (z / 2) + γ` is
strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_besselK_zero_add_log :
    StrictMonoOn (fun z : ℝ ↦ besselK 0 z + Real.log (z / 2) + eulerMascheroniConstant)
      (Ioi 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
    (f' := fun x ↦ (1 - x * besselK 1 x) / x) ?_ ?_ ?_
  · intro x (hx : 0 < x)
    exact (hasDerivAt_besselK_zero_add_log hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro x (hx : 0 < x)
    exact (hasDerivAt_besselK_zero_add_log hx).hasDerivWithinAt
  · rw [interior_Ioi]
    intro x (hx : 0 < x)
    exact div_pos (one_sub_mul_besselK_one_pos hx) hx

/-- For every `z > 0`, `0 < besselK 0 z + Real.log (z / 2) + eulerMascheroniConstant`. -/
theorem besselK_zero_add_log_pos {z : ℝ} (hz : 0 < z) :
    0 < besselK 0 z + Real.log (z / 2) + eulerMascheroniConstant := by
  have hlim : Tendsto (fun x : ℝ ↦ besselK 0 x + Real.log (x / 2) + eulerMascheroniConstant)
      (𝓝[>] 0) (𝓝 0) := by
    simpa [add_neg_cancel] using PaperLib.Real.tendsto_besselK_zero_add_log_nhdsGT_zero.add_const
      eulerMascheroniConstant
  have hz2 : 0 < z / 2 := half_pos hz
  have hle : 0 ≤ besselK 0 (z / 2) + Real.log (z / 2 / 2) + eulerMascheroniConstant := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hz2] with x hx
    exact strictMonoOn_besselK_zero_add_log.monotoneOn hx.1 hz2 hx.2.le
  have hlt : besselK 0 (z / 2) + Real.log (z / 2 / 2) + eulerMascheroniConstant <
      besselK 0 z + Real.log (z / 2) + eulerMascheroniConstant :=
    strictMonoOn_besselK_zero_add_log hz2 hz (half_lt_self hz)
  exact hle.trans_lt hlt

/-! ### Order-`0` quantitative logarithmic asymptotics -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← exp_nat_mul]; norm_num
    nlinarith [exp_one_lt_d9, exp_pos (1 / 2 : ℝ)]
  exact (le_log_iff_exp_le two_pos).mpr hexp_half

private lemma log_two_le_abs_log {z : ℝ} (hz0 : 0 < z) (hz_le : z ≤ 1 / 2) :
    Real.log 2 ≤ |Real.log z| := by
  have hlog_neg : Real.log z < 0 := log_neg hz0 (by linarith)
  rw [abs_of_neg hlog_neg, ← log_inv]
  exact log_le_log two_pos (by rw [le_inv_comm₀ zero_lt_two hz0, ← one_div]; exact hz_le)

private lemma hasDerivAt_neg_sq_mul_log {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ -(u ^ 2 * Real.log u) + u ^ 2 / 2 + u ^ 3 / 3)
      (-2 * (t * Real.log t) + t ^ 2) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 * Real.log u) (2 * t * Real.log t + t) t := by
    refine (((hasDerivAt_pow 2 t).mul (hasDerivAt_log ht))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [ht]
  have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
    refine ((hasDerivAt_pow 2 t).div_const 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (t ^ 2) t := by
    refine ((hasDerivAt_pow 3 t).div_const 3).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
    ring
  refine ((h1.neg.add h2).add h3).congr_deriv ?_
  ring

/-- Quantitative near-origin logarithmic remainder bound for `Real.besselK 0`:
there exists `C > 0` such that for all `z ∈ (0, 1 / 2]`,
`|besselK 0 z + log (z / 2) + γ| ≤ C * (z ^ 2 * |log z|)`. -/
theorem exists_abs_besselK_zero_add_log_le :
    ∃ C > 0, ∀ z ∈ Set.Ioc (0 : ℝ) (1 / 2),
      |besselK 0 z + Real.log (z / 2) + eulerMascheroniConstant| ≤ C * (z ^ 2 * |Real.log z|) := by
  refine ⟨3, by norm_num, fun z hz ↦ ?_⟩
  rcases hz with ⟨hz0, hz_le⟩
  let g : ℝ → ℝ := fun t ↦ besselK 0 t + Real.log (t / 2) + eulerMascheroniConstant
  let H : ℝ → ℝ := fun t ↦ -(t ^ 2 * Real.log t) + t ^ 2 / 2 + t ^ 3 / 3
  have hg_pos : 0 < g z := besselK_zero_add_log_pos hz0
  have hbound : g z ≤ H z := by
    have hlim_g : Tendsto (fun ε : ℝ ↦ g z - g ε) (𝓝[>] 0) (𝓝 (g z)) := by
      have hg0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
        simpa [g, add_neg_cancel] using
          PaperLib.Real.tendsto_besselK_zero_add_log_nhdsGT_zero.add_const
            eulerMascheroniConstant
      simpa using (tendsto_const_nhds (x := g z)).sub hg0
    have hlim_H : Tendsto (fun ε : ℝ ↦ H z - H ε) (𝓝[>] 0) (𝓝 (H z)) := by
      have hH0 : Tendsto H (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun ε : ℝ ↦ Real.log ε * ε ^ (2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
          tendsto_log_mul_rpow_nhdsGT_zero zero_lt_two
        have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
          continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hsq : Tendsto (fun ε : ℝ ↦ -(ε ^ 2 * Real.log ε)) (𝓝[>] 0) (𝓝 0) := by
          have h1' : Tendsto (fun ε : ℝ ↦ ε ^ 2 * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
            refine h1.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            rw [rpow_two, mul_comm]
          simpa using h1'.neg
        have hp2 : Tendsto (fun ε : ℝ ↦ ε ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
          simpa using (hid.pow 2).div_const 2
        have hp3 : Tendsto (fun ε : ℝ ↦ ε ^ 3 / 3) (𝓝[>] 0) (𝓝 0) := by
          simpa using (hid.pow 3).div_const 3
        simpa [H] using (hsq.add hp2).add hp3
      simpa using (tendsto_const_nhds (x := H z)).sub hH0
    refine le_of_tendsto_of_tendsto hlim_g hlim_H ?_
    filter_upwards [Ioo_mem_nhdsGT hz0] with ε ⟨hε0, hεz⟩
    have hg_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t * besselK 1 t) / t) volume ε z := by
      refine ContinuousOn.intervalIntegrable_of_Icc hεz.le ?_
      have hb1 : ContinuousOn (besselK 1) (Icc ε z) :=
        (contDiffOn_besselK_Ioi 1).continuousOn.mono fun _ ht ↦ hε0.trans_le ht.1
      exact (continuousOn_const.sub (continuousOn_id.mul hb1)).div continuousOn_id
        fun _ ht ↦ (hε0.trans_le ht.1).ne'
    have hH_int : IntervalIntegrable (fun t : ℝ ↦ -2 * (t * Real.log t) + t ^ 2) volume ε z :=
      ((continuous_mul_log.const_mul (-2)).add (continuous_pow 2)).intervalIntegrable ε z
    have hftc_g : ∫ t in ε..z, (1 - t * besselK 1 t) / t = g z - g ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_besselK_zero_add_log
          (hε0.trans_le ((uIcc_of_le hεz.le).subset ht).1)) hg_int
    have hftc_H : ∫ t in ε..z, (-2 * (t * Real.log t) + t ^ 2) = H z - H ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_neg_sq_mul_log
          (hε0.trans_le ((uIcc_of_le hεz.le).subset ht).1).ne') hH_int
    rw [← hftc_g, ← hftc_H]
    refine intervalIntegral.integral_mono_on hεz.le hg_int hH_int fun t ht ↦ ?_
    have ht0 : 0 < t := hε0.trans_le ht.1
    have ht_le : t ≤ 1 / 2 := ht.2.trans hz_le
    have hb := (PaperLib.Real.one_sub_mul_besselK_one_bounds ht0 ht_le).2
    calc (1 - t * besselK 1 t) / t
        ≤ (2 * t ^ 2 * Real.log (1 / t) + t ^ 3) / t := div_le_div_of_nonneg_right hb ht0.le
      _ = -2 * (t * Real.log t) + t ^ 2 := by
          rw [one_div, log_inv]
          field_simp [ht0.ne']
  have hlog_neg : Real.log z < 0 := log_neg hz0 (by linarith)
  have hlog_abs : -Real.log z = |Real.log z| := (abs_of_neg hlog_neg).symm
  have hhalf_abs : (1 / 2 : ℝ) ≤ |Real.log z| :=
    half_le_log_two.trans (log_two_le_abs_log hz0 hz_le)
  have hz2_le : z ^ 2 ≤ 2 * (z ^ 2 * |Real.log z|) := by nlinarith [sq_nonneg z]
  have hz3_le : z ^ 3 ≤ (1 / 2) * z ^ 2 := by nlinarith [sq_nonneg z]
  rw [abs_of_pos hg_pos]
  calc g z ≤ H z := hbound
    _ = z ^ 2 * |Real.log z| + z ^ 2 / 2 + z ^ 3 / 3 := by dsimp [H]; rw [← hlog_abs]; ring
    _ ≤ z ^ 2 * |Real.log z| + (2 / 3 : ℝ) * z ^ 2 := by linarith
    _ ≤ z ^ 2 * |Real.log z| + (4 / 3 : ℝ) * (z ^ 2 * |Real.log z|) := by linarith
    _ ≤ 3 * (z ^ 2 * |Real.log z|) := by
        have hnn : 0 ≤ z ^ 2 * |Real.log z| := by positivity
        linarith

/-- Near-origin Big-O remainder estimate for `Real.besselK 0`:
`besselK 0 z + log (z / 2) + γ = O(z^2 log z)` as `z → 0⁺`. -/
theorem isBigO_besselK_zero_add_log :
    (fun z : ℝ ↦ besselK 0 z + Real.log (z / 2) + eulerMascheroniConstant) =O[𝓝[>] 0]
      (fun z : ℝ ↦ z ^ 2 * Real.log z) := by
  obtain ⟨C, _, hbound⟩ := exists_abs_besselK_zero_add_log_le
  refine IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
  have hle := hbound z ⟨hz.1, hz.2.le⟩
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz.1] using hle

/-- Leading small-argument asymptotic equivalence `Real.besselK 0 z ~ -Real.log z`
as `z → 0⁺`. -/
theorem isEquivalent_besselK_zero_neg_log : besselK 0 ~[𝓝[>] 0] fun z : ℝ ↦ -Real.log z := by
  refine isEquivalent_of_tendsto_one ?_
  have hinv : Tendsto (fun z : ℝ ↦ (-Real.log z)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_neg_atTop_iff.mpr tendsto_log_nhdsGT_zero)
  have h1 : Tendsto (fun z : ℝ ↦ (besselK 0 z + Real.log (z / 2)) * (-Real.log z)⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using PaperLib.Real.tendsto_besselK_zero_add_log_nhdsGT_zero.mul hinv
  have h2 : Tendsto (fun z : ℝ ↦ Real.log 2 * (-Real.log z)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa using hinv.const_mul (Real.log 2)
  have hsum := (h1.add h2).add_const 1
  rw [zero_add, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
  have hlog_ne : Real.log z ≠ 0 := (log_neg hz.1 (by linarith [hz.2])).ne
  rw [Pi.div_apply, log_div hz.1.ne' two_ne_zero]
  field_simp [hlog_ne]
  ring

/-! ### Order-`1` quantitative logarithmic asymptotics -/

private lemma hasDerivAt_half_sq_mul_log_sub {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2 * Real.log u - u ^ 2 / 4)
      (t * Real.log t) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2 * Real.log u)
      (t * Real.log t + t / 2) t := by
    refine ((((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul (hasDerivAt_log ht))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [ht]
  have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 4) (t / 2) t := by
    refine ((hasDerivAt_pow 2 t).div_const 4).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  refine (h1.sub h2).congr_deriv ?_
  ring

/-- Quantitative near-origin logarithmic remainder bound for `Real.besselK 1`:
there exists `C > 0` such that for all `z ∈ (0, 1 / 2]`,
`|besselK 1 z - (z⁻¹ + (1 / 2) * z * log z)| ≤ C * z`. -/
theorem exists_abs_besselK_one_sub_le :
    ∃ C > 0, ∀ z ∈ Set.Ioc (0 : ℝ) (1 / 2),
      |besselK 1 z - (z⁻¹ + (1 / 2) * z * Real.log z)| ≤ C * z := by
  obtain ⟨C₀, hC₀, hR₀_bound⟩ := exists_abs_besselK_zero_add_log_le
  let R₀ : ℝ → ℝ := fun t ↦ besselK 0 t + Real.log (t / 2) + eulerMascheroniConstant
  let c₀ : ℝ := Real.log (1 / 2) + eulerMascheroniConstant
  let M : ℝ := |c₀| + C₀ / 2 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hres_bound : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), |c₀ - R₀ t| ≤ M := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have hlog_abs : |Real.log t| ≤ t⁻¹ := by
      rw [abs_of_neg (log_neg ht0 (by linarith [ht.2])), ← log_inv]
      exact (log_le_sub_one_of_pos (inv_pos.mpr ht0)).trans (by linarith)
    have ht_sq_log : t ^ 2 * |Real.log t| ≤ 1 / 2 := by
      calc t ^ 2 * |Real.log t| ≤ t ^ 2 * t⁻¹ :=
            mul_le_mul_of_nonneg_left hlog_abs (sq_nonneg t)
        _ = t := by field_simp [ht0.ne']
        _ ≤ 1 / 2 := ht.2
    have hR : |R₀ t| ≤ C₀ / 2 := by
      calc |R₀ t| ≤ C₀ * (t ^ 2 * |Real.log t|) := hR₀_bound t ht
        _ ≤ C₀ * (1 / 2) := mul_le_mul_of_nonneg_left ht_sq_log hC₀.le
        _ = C₀ / 2 := by ring
    calc |c₀ - R₀ t| ≤ |c₀| + |R₀ t| := abs_sub c₀ (R₀ t)
      _ ≤ |c₀| + C₀ / 2 := by linarith
      _ ≤ M := by dsimp [M]; linarith
  refine ⟨1 / 4 + M / 2, by positivity, fun z hz ↦ ?_⟩
  rcases hz with ⟨hz0, hz_le⟩
  let P : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2 * Real.log t - t ^ 2 / 4
  have hP_lim : Tendsto P (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.log t * t ^ (2 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_two).const_mul (1 / 2 : ℝ)
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ ↦ t ^ 2 / 4) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hid.pow 2).div_const 4
    have hsub := h1.sub h2
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp [P]
    rw [rpow_two]
    ring
  have hK1_lim : Tendsto (fun ε : ℝ ↦ ε * besselK 1 ε) (𝓝[>] 0) (𝓝 1) := by
    have h1 := tendsto_rpow_mul_besselK_nhdsGT_zero one_pos
    rw [sub_self, rpow_zero, one_mul, Gamma_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [rpow_one]
  have hPz_bound : |z * besselK 1 z - 1 - P z| ≤ (M / 2) * z ^ 2 := by
    have hlim_lhs : Tendsto (fun ε : ℝ ↦ |z * besselK 1 z - ε * besselK 1 ε - (P z - P ε)|)
        (𝓝[>] 0) (𝓝 |z * besselK 1 z - 1 - P z|) := by
      have hdiff :=
        ((tendsto_const_nhds (x := z * besselK 1 z)).sub hK1_lim).sub
          ((tendsto_const_nhds (x := P z)).sub hP_lim)
      simpa [sub_zero] using hdiff.abs
    refine le_of_tendsto hlim_lhs ?_
    filter_upwards [Ioo_mem_nhdsGT hz0] with ε ⟨hε0, hεz⟩
    have hK0_int : IntervalIntegrable (fun t : ℝ ↦ -t * besselK 0 t) volume ε z := by
      refine ContinuousOn.intervalIntegrable_of_Icc hεz.le ?_
      exact continuousOn_id.neg.mul ((contDiffOn_besselK_Ioi 0).continuousOn.mono
        fun _ ht ↦ hε0.trans_le ht.1)
    have hP_int : IntervalIntegrable (fun t : ℝ ↦ t * Real.log t) volume ε z :=
      continuous_mul_log.intervalIntegrable ε z
    have hftc1 : ∫ t in ε..z, (-t * besselK 0 t) = z * besselK 1 z - ε * besselK 1 ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_mul_besselK_one
          (hε0.trans_le ((uIcc_of_le hεz.le).subset ht).1)) hK0_int
    have hftc2 : ∫ t in ε..z, (t * Real.log t) = P z - P ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_half_sq_mul_log_sub
          (hε0.trans_le ((uIcc_of_le hεz.le).subset ht).1).ne') hP_int
    have hsub_int : z * besselK 1 z - ε * besselK 1 ε - (P z - P ε) =
        ∫ t in ε..z, (-t * besselK 0 t - t * Real.log t) := by
      rw [← hftc1, ← hftc2, intervalIntegral.integral_sub hK0_int hP_int]
    have hM_int : IntervalIntegrable (fun t : ℝ ↦ M * t) volume ε z :=
      (continuous_const.mul continuous_id).intervalIntegrable ε z
    have hnorm_le : |∫ t in ε..z, (-t * besselK 0 t - t * Real.log t)| ≤ ∫ t in ε..z, M * t := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hεz.le
        (Eventually.of_forall fun t ht ↦ ?_) hM_int
      have ht0 : 0 < t := hε0.trans ht.1
      have htid : -t * besselK 0 t - t * Real.log t = t * (c₀ - R₀ t) := by
        dsimp [c₀, R₀]
        rw [one_div, log_div ht0.ne' two_ne_zero, log_inv]
        ring
      rw [htid, Real.norm_eq_abs, abs_mul, abs_of_pos ht0, mul_comm M t]
      exact mul_le_mul_of_nonneg_left (hres_bound t ⟨ht0, ht.2.trans hz_le⟩) ht0.le
    have hM_val : ∫ t in ε..z, M * t = (M / 2) * (z ^ 2 - ε ^ 2) := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    rw [hsub_int]
    refine hnorm_le.trans (hM_val.trans_le ?_)
    nlinarith [sq_nonneg ε]
  have hmain : |z * besselK 1 z - (1 + (1 / 2 : ℝ) * z ^ 2 * Real.log z)| ≤
      (1 / 4 + M / 2) * z ^ 2 := by
    have htri : |z * besselK 1 z - (1 + (1 / 2 : ℝ) * z ^ 2 * Real.log z)| ≤
        |z * besselK 1 z - 1 - P z| + |z ^ 2 / 4| := by
      have heq : z * besselK 1 z - (1 + (1 / 2 : ℝ) * z ^ 2 * Real.log z) =
          (z * besselK 1 z - 1 - P z) - z ^ 2 / 4 := by
        dsimp [P]; ring
      rw [heq]
      exact abs_sub _ _
    have hq : |z ^ 2 / 4| = (1 / 4 : ℝ) * z ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      ring
    linarith
  have hdiv := div_le_div_of_nonneg_right hmain hz0.le
  have hlhs : |z * besselK 1 z - (1 + (1 / 2 : ℝ) * z ^ 2 * Real.log z)| / z =
      |besselK 1 z - (z⁻¹ + (1 / 2) * z * Real.log z)| := by
    rw [← abs_of_pos hz0, ← abs_div, abs_of_pos hz0]
    congr 1
    field_simp [hz0.ne']
  have hrhs : (1 / 4 + M / 2) * z ^ 2 / z = (1 / 4 + M / 2) * z := by
    field_simp [hz0.ne']
  linarith

/-- Near-origin Big-O two-term remainder estimate for `Real.besselK 1`:
`besselK 1 z - (z⁻¹ + (1 / 2) * z * log z) = O(z)` as `z → 0⁺`. -/
theorem isBigO_besselK_one_sub_inv_sub_half_mul_log :
    (fun z : ℝ ↦ besselK 1 z - (z⁻¹ + (1 / 2) * z * Real.log z)) =O[𝓝[>] 0] id := by
  obtain ⟨C, _, hbound⟩ := exists_abs_besselK_one_sub_le
  refine IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
  simpa only [Real.norm_eq_abs, id_eq, abs_of_pos hz.1] using hbound z ⟨hz.1, hz.2.le⟩

/-- Leading small-argument asymptotic equivalence `Real.besselK 1 z ~ z⁻¹` as `z → 0⁺`. -/
theorem isEquivalent_besselK_one_inv : besselK 1 ~[𝓝[>] 0] fun z : ℝ ↦ z⁻¹ := by
  refine isEquivalent_of_tendsto_one ?_
  have h1 := tendsto_rpow_mul_besselK_nhdsGT_zero one_pos
  rw [sub_self, rpow_zero, one_mul, Gamma_one] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  rw [Pi.div_apply, rpow_one, div_inv_eq_mul, mul_comm]

/-! ### General real-order small-argument asymptotics -/

/-- Two-term small-argument Big-O expansion of `Real.besselK ν` for `-1 < ν < 0`:
`besselK ν z - ((1 / 2) * Γ(-ν) * (z / 2)^ν + Γ(ν + 1) / (2 * ν) * (z / 2)^(-ν)) = O(z^(ν + 2))`
as `z → 0⁺`. -/
theorem besselK_sub_eq_of_neg_one_lt_zero {ν : ℝ} (hν0 : -1 < ν) (hν1 : ν < 0) :
    (fun z : ℝ ↦ besselK ν z - ((1 / 2) * Gamma (-ν) * (z / 2) ^ ν +
      Gamma (ν + 1) / (2 * ν) * (z / 2) ^ (-ν))) =O[𝓝[>] 0] (fun z : ℝ ↦ z ^ (ν + 2)) := by
  have hbig := isBigO_besselKRemainder_nhdsGT_zero (neg_pos.mpr hν1) (by linarith)
  refine hbig.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z _
    have hΓ : Gamma (ν + 1) = ν * Gamma ν := Gamma_add_one hν1.ne
    rw [besselKRemainder_def, besselK_neg_left, besselKLeadNeg_def, besselKLeadPos_def, neg_neg, hΓ]
    field_simp [hν1.ne]
  · filter_upwards [self_mem_nhdsWithin] with z _
    rw [show 2 - -ν = ν + 2 by ring]

/-- Leading small-argument asymptotic equivalence for `Real.besselK ν` at positive order `ν > 0`:
`besselK ν z ~ (1 / 2) * Γ(ν) * (z / 2)^(-ν)` as `z → 0⁺`. -/
theorem isEquivalent_besselK_nhdsGT_zero_of_pos {ν : ℝ} (hν : 0 < ν) :
    besselK ν ~[𝓝[>] 0] (fun z : ℝ ↦ (1 / 2) * Gamma ν * (z / 2) ^ (-ν)) := by
  refine isEquivalent_of_tendsto_one ?_
  have hΓ : Gamma ν ≠ 0 := (Gamma_pos_of_pos hν).ne'
  have hc : (2 : ℝ) ^ (ν - 1) * Gamma ν ≠ 0 :=
    mul_ne_zero (rpow_pos_of_pos two_pos _).ne' hΓ
  have hlim := (tendsto_rpow_mul_besselK_nhdsGT_zero hν).div_const ((2 : ℝ) ^ (ν - 1) * Gamma ν)
  rw [div_self hc] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  have h2pow : (2 : ℝ) ^ (ν - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ ν := by
    rw [rpow_sub two_pos, rpow_one]
    ring
  have hzdiv : (z / 2) ^ (-ν) = z ^ (-ν) / (2 : ℝ) ^ (-ν) :=
    div_rpow hz.le two_pos.le (-ν)
  have hzneg : z ^ (-ν) = (z ^ ν)⁻¹ := rpow_neg hz.le ν
  have h2neg : (2 : ℝ) ^ (-ν) = ((2 : ℝ) ^ ν)⁻¹ := rpow_neg two_pos.le ν
  rw [Pi.div_apply, hzdiv, hzneg, h2neg, h2pow]
  field_simp [hΓ, (rpow_pos_of_pos hz ν).ne', (rpow_pos_of_pos two_pos ν).ne']

/-- Leading small-argument asymptotic equivalence for `Real.besselK ν` at negative order `ν < 0`:
`besselK ν z ~ (1 / 2) * Γ(-ν) * (z / 2)^ν` as `z → 0⁺`. -/
theorem isEquivalent_besselK_nhdsGT_zero_of_neg {ν : ℝ} (hν : ν < 0) :
    besselK ν ~[𝓝[>] 0] (fun z : ℝ ↦ (1 / 2) * Gamma (-ν) * (z / 2) ^ ν) := by
  have heq := isEquivalent_besselK_nhdsGT_zero_of_pos (neg_pos.mpr hν)
  refine (heq.congr_left (Eventually.of_forall fun z ↦ besselK_neg_left ν z)).congr_right
    (Eventually.of_forall fun z ↦ ?_)
  rw [neg_neg]

/-! ### Concrete witnesses and half-integer checks -/

/-- Concrete evaluation at `z = 1 / 2`: `0 < besselK 0 (1 / 2) + log (1 / 4) + γ` and
`besselK 1 (1 / 2) < 2`. -/
theorem besselK_zero_add_log_pos_half :
    0 < besselK 0 (1 / 2) + Real.log (1 / 4) + eulerMascheroniConstant ∧
      besselK 1 (1 / 2) < 2 := by
  refine ⟨?_, ?_⟩
  · have hpos := besselK_zero_add_log_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rwa [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hpos
  · have hlt := besselK_one_lt_inv (by norm_num : (0 : ℝ) < 1 / 2)
    rwa [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hlt

/-- Half-integer leading equivalence check at `ν = 1 / 2`:
`besselK (1 / 2) z ~ sqrt (π / (2 * z))` as `z → 0⁺`. -/
theorem besselK_one_half_sub_witness :
    besselK (1 / 2) ~[𝓝[>] 0] fun z : ℝ ↦ Real.sqrt (π / (2 * z)) := by
  refine (isEquivalent_besselK_nhdsGT_zero_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).congr_right ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  have h1 : (z / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt (2 / z) := by
    rw [rpow_neg (by positivity), ← sqrt_eq_rpow, ← sqrt_inv, inv_div]
  have hsz : 0 < Real.sqrt z := sqrt_pos.mpr hz
  have hs2 : 0 < Real.sqrt 2 := sqrt_pos.mpr two_pos
  rw [Gamma_one_half_eq, h1, sqrt_div (by positivity), sqrt_div pi_pos.le,
    sqrt_mul two_pos.le z,
    show (1 / 2 : ℝ) = (Real.sqrt 2 * Real.sqrt 2)⁻¹ by rw [mul_self_sqrt two_pos.le, one_div]]
  field_simp [hsz.ne', hs2.ne']

/-- Concrete half-integer witness at `ν = -1 / 2` for `Real.besselK_sub_eq_of_neg_one_lt_zero`:
`besselK (-1 / 2) z - ((1 / 2) * Γ(1 / 2) * (z / 2)^(-1 / 2) + Γ(1 / 2) / (-1) * (z / 2)^(1 / 2))`
is `O(z^(3 / 2))` as `z → 0⁺`. -/
theorem besselK_neg_one_half_sub_witness :
    (fun z : ℝ ↦ besselK (-1 / 2) z - ((1 / 2) * Gamma (1 / 2) * (z / 2) ^ (-1 / 2 : ℝ) +
      Gamma (1 / 2) / (-1 : ℝ) * (z / 2) ^ (1 / 2 : ℝ))) =O[𝓝[>] 0]
      (fun z : ℝ ↦ z ^ (3 / 2 : ℝ)) := by
  have h := besselK_sub_eq_of_neg_one_lt_zero (ν := -1 / 2) (by norm_num) (by norm_num)
  simpa only [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    show 2 * (-1 / 2 : ℝ) = -1 by norm_num,
    show (-1 / 2 : ℝ) + 2 = 3 / 2 by norm_num] using h

end Real
