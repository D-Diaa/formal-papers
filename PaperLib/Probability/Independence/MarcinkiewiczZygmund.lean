module

public import PaperLib.Analysis.Asymptotics.DeBruijnConjugate.Representative
public import PaperLib.Probability.Independence.Kronecker
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.StrongLaw

/-!
# The Generalized De Bruijn and Classical Marcinkiewicz–Zygmund Strong Laws

This module establishes (under standard Lean axioms):

1. **Potter Quasi-Monotonicity and De Bruijn Scaling Estimates**: asymptotic inversion scaling
   `(g(t^{1/α}))^α L(g(t^{1/α}))^α / t → 1` for `g = Asymptotics.deBruijnRep Ltilde` and uniform
   Potter quasi-monotonicity bounds for `x ↦ x^α L(x)^α`, together with truncated-moment series
   summability along regularly varying normalizers of index `1 / α`.
2. **Generalized De Bruijn Marcinkiewicz–Zygmund Strong Law**: for an i.i.d. sequence
   `(X_k)_{k ∈ ℕ}`, index `α ∈ (0, 1) ∪ (1, 2)` (mean zero when `α > 1`), nonnegative Borel
   measurable slowly varying weight `L`, and measurable De Bruijn conjugate `Ltilde`, finite
   generalized moment `𝔼[|X_0|^α L(|X_0|)^α] < ∞` implies almost-sure convergence to `0` of
   partial sums and running maxima normalized by `n^{1/α} Ltilde(n^{1/α})`, specializing to
   `Asymptotics.deBruijnConjugate L`.
3. **Classical `n^{1/α}` Marcinkiewicz–Zygmund Strong Law**: specializing to `L = Ltilde = 1`
   (and combining with Kolmogorov's strong law at `α = 1`) yields almost-sure convergence to `0`
   of partial sums, running maxima, and arbitrary-mean centered partial sums normalized by
   `n^{1/α}` for `1 ≤ α < 2` and `0 < α < 1`.

## Main declarations

* `Asymptotics.IsDeBruijnConjugate.tendsto_rpow_deBruijnRep_mul_div`,
  `Asymptotics.IsSlowlyVarying.exists_rpow_mul_potter_bounds`: De Bruijn asymptotic scaling and
  Potter quasi-monotonicity bounds for `x ↦ x^α L(x)^α`.
* `ProbabilityTheory.iIndepFun.ae_tendsto_sum_range_div_of_isDeBruijnConjugate`,
  `ProbabilityTheory.iIndepFun.ae_tendsto_max_abs_sum_range_div_of_isDeBruijnConjugate`,
  `ProbabilityTheory.iIndepFun.ae_tendsto_sum_range_div_of_isDeBruijnConjugate_of_lt_one`,
  `ProbabilityTheory.iIndepFun.ae_tendsto_max_abs_sum_range_div_of_isDeBruijnConjugate_of_lt_one`,
  `ProbabilityTheory.iIndepFun.ae_tendsto_sum_range_div_deBruijn_atTop`,
  `ProbabilityTheory.iIndepFun.ae_tendsto_max_abs_sum_range_div_deBruijn_atTop`,
  `ProbabilityTheory.iIndepFun.ae_tendsto_sum_range_div_deBruijn_atTop_of_lt_one`,
  `ProbabilityTheory.iIndepFun.ae_tendsto_max_abs_sum_range_div_deBruijn_atTop_of_lt_one`:
  generalized De Bruijn Marcinkiewicz–Zygmund strong laws.
* `ProbabilityTheory.iIndepFun.ae_tendsto_sum_range_div_rpow_atTop`,
  `ProbabilityTheory.iIndepFun.ae_tendsto_max_abs_sum_range_div_rpow_atTop`,
  `ProbabilityTheory.iIndepFun.ae_tendsto_sum_range_div_rpow_atTop_of_lt_one`,
  `ProbabilityTheory.iIndepFun.ae_tendsto_max_abs_sum_range_div_rpow_atTop_of_lt_one`,
  `ProbabilityTheory.iIndepFun.ae_tendsto_sum_range_sub_div_rpow_atTop`: classical `n^{1/α}`
  Marcinkiewicz–Zygmund strong laws.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal Asymptotics

/-! ### 1. Potter Quasi-Monotonicity and De Bruijn Scaling Bounds -/

namespace Asymptotics

/-- For any measurable De Bruijn conjugate pair `(L, Ltilde)` and `α > 0`, the continuous strictly
increasing representative `g = deBruijnRep Ltilde` satisfies
`(g (t ^ (1 / α))) ^ α * (L (g (t ^ (1 / α)))) ^ α / t → 1` as `t → ∞`. -/
theorem IsDeBruijnConjugate.tendsto_rpow_deBruijnRep_mul_div {L Ltilde : ℝ → ℝ}
    (hconj : IsDeBruijnConjugate L Ltilde) (hL_meas : Measurable L)
    (hLt_meas : Measurable Ltilde) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦
      (deBruijnRep Ltilde (t ^ (1 / α))) ^ α *
        (L (deBruijnRep Ltilde (t ^ (1 / α)))) ^ α / t)
      atTop (𝓝 1) := by
  let g := deBruijnRep Ltilde
  have hLt_sv := hconj.isSlowlyVarying_right
  have hxL_rv : IsRegularlyVarying (fun x ↦ x * L x) 1 := by
    simpa only [Real.rpow_one] using hconj.isSlowlyVarying_left.rpow_mul 1
  have hcomp_id : (fun y ↦ g y * L (g y)) ~[atTop] id :=
    (hxL_rv.comp_isEquivalent (measurable_id.mul hL_meas)
      (hLt_sv.isEquivalent_deBruijnRep hLt_meas)
      (by simpa only [Real.rpow_one] using
        hLt_sv.tendsto_rpow_mul_atTop hLt_meas zero_lt_one)).trans
      (hconj.isAsymptoticInverseAtTop hLt_meas).2
  have hrat_y : Tendsto (fun y ↦ g y * L (g y) / y) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ h.ne')).mp hcomp_id
  have h1a : 0 < 1 / α := div_pos one_pos hα
  have hpow := (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp
    (hrat_y.comp (tendsto_rpow_atTop h1a))
  rw [Function.comp_def, Real.one_rpow] at hpow
  have hb_top : Tendsto (fun t : ℝ ↦ g (t ^ (1 / α))) atTop atTop :=
    (tendsto_deBruijnRep_atTop Ltilde).comp (tendsto_rpow_atTop h1a)
  refine hpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hb_top.eventually hconj.isSlowlyVarying_left.eventually_pos] with t ht hLpos
  have hg_pos : 0 < g (t ^ (1 / α)) :=
    deBruijnRep_pos Ltilde (Real.rpow_pos_of_pos ht _)
  dsimp only [Function.comp_apply]
  rw [Real.div_rpow (mul_nonneg hg_pos.le hLpos.le) (Real.rpow_pos_of_pos ht _).le,
    Real.mul_rpow hg_pos.le hLpos.le,
    ← Real.rpow_mul ht.le, one_div_mul_cancel hα.ne', Real.rpow_one]

/-- Potter quasi-monotonicity bounds for `x ↦ x ^ α * (L x) ^ α` when `L` is Borel measurable
and slowly varying at `+∞` and `α > 0`: there exists `T₀ > 0` such that on `[T₀, ∞)`, `L > 0`,
`x ^ α * (L x) ^ α ≤ 2 ^ α * (y ^ α * (L y) ^ α)` for `x ≤ y`, and when `1 < α`,
`(y / x) * (x ^ α * (L x) ^ α) ≤ 2 ^ α * (y ^ α * (L y) ^ α)` for `x ≤ y`. -/
theorem IsSlowlyVarying.exists_rpow_mul_potter_bounds {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hL_meas : Measurable L) {α : ℝ} (hα : 0 < α) :
    ∃ T₀ > 0, (∀ x ≥ T₀, 0 < L x) ∧
      (∀ x ≥ T₀, ∀ y ≥ x, x ^ α * (L x) ^ α ≤ 2 ^ α * (y ^ α * (L y) ^ α)) ∧
      (1 < α → ∀ x ≥ T₀, ∀ y ≥ x,
        (y / x) * (x ^ α * (L x) ^ α) ≤ 2 ^ α * (y ^ α * (L y) ^ α)) := by
  let δ : ℝ := if 1 < α then min (1 / 2) ((α - 1) / (2 * α)) else 1 / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with h
    exacts [lt_min (by norm_num) (div_pos (sub_pos.mpr h) (by positivity)), by norm_num]
  have hδ_le : δ ≤ 1 / 2 := by dsimp only [δ]; split_ifs; exacts [min_le_left _ _, le_rfl]
  obtain ⟨T₀, hT₀_pos, hL_pos, hpot⟩ := hL.exists_potter_bound hL_meas one_lt_two hδ_pos
  refine ⟨T₀, hT₀_pos, hL_pos, ?_, ?_⟩
  · intro x hx y hxy
    have hx_pos : 0 < x := hT₀_pos.trans_le hx
    have hy_pos : 0 < y := hx_pos.trans_le hxy
    have hpot_xy := hpot y (hx.trans hxy) x hx
    rw [max_rpow_eq_of_le_one (div_pos hx_pos hy_pos)
      ((div_le_one hy_pos).mpr hxy) hδ_pos] at hpot_xy
    have hpow_le : (x / y) ^ (-δ) ≤ y / x := by
      rw [Real.rpow_neg (div_pos hx_pos hy_pos).le, ← Real.inv_rpow (div_pos hx_pos hy_pos).le,
        inv_div]
      exact (Real.rpow_le_rpow_of_exponent_le ((one_le_div hx_pos).mpr hxy)
        (hδ_le.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))).trans_eq (Real.rpow_one _)
    have h1 : L x ≤ 2 * (y / x) * L y := (div_le_iff₀ (hL_pos y (hx.trans hxy))).mp
      (hpot_xy.trans (mul_le_mul_of_nonneg_left hpow_le two_pos.le))
    have hmul_le : x * L x ≤ 2 * (y * L y) :=
      (mul_le_mul_of_nonneg_left h1 hx_pos.le).trans_eq (by field_simp [hx_pos.ne'])
    have hr := Real.rpow_le_rpow (mul_nonneg hx_pos.le (hL_pos x hx).le) hmul_le hα.le
    rwa [Real.mul_rpow hx_pos.le (hL_pos x hx).le,
      Real.mul_rpow two_pos.le (mul_nonneg hy_pos.le (hL_pos y (hx.trans hxy)).le),
      Real.mul_rpow hy_pos.le (hL_pos y (hx.trans hxy)).le] at hr
  · intro hα1 x hx y hxy
    have hx_pos : 0 < x := hT₀_pos.trans_le hx
    have hy_pos : 0 < y := hx_pos.trans_le hxy
    have hδ_val : δ ≤ (α - 1) / (2 * α) := by
      dsimp only [δ]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hα1 h)]; exact min_le_right _ _
    have hpot_xy := hpot y (hx.trans hxy) x hx
    rw [max_rpow_eq_of_le_one (div_pos hx_pos hy_pos)
      ((div_le_one hy_pos).mpr hxy) hδ_pos] at hpot_xy
    have hpow_exp : δ + 1 / α ≤ 1 := by
      have h_eq : (α - 1) / (2 * α) + 1 / α = (1 + 1 / α) / 2 := by field_simp [hα.ne']; ring
      linarith [(div_lt_one hα).mpr hα1]
    have hpow_le : (x / y) ^ (-δ) * (y / x) ^ (1 / α) ≤ y / x := by
      rw [Real.rpow_neg (div_pos hx_pos hy_pos).le, ← Real.inv_rpow (div_pos hx_pos hy_pos).le,
        inv_div, ← Real.rpow_add (div_pos hy_pos hx_pos)]
      exact (Real.rpow_le_rpow_of_exponent_le ((one_le_div hx_pos).mpr hxy) hpow_exp).trans_eq
        (Real.rpow_one _)
    have hdiv_le : L x / L y * (y / x) ^ (1 / α) ≤ 2 * (y / x) :=
      (mul_le_mul_of_nonneg_right hpot_xy (Real.rpow_nonneg (div_pos hy_pos hx_pos).le _)).trans
        (by linarith [mul_le_mul_of_nonneg_left hpow_le two_pos.le])
    have hL_le : (y / x) ^ (1 / α) * L x ≤ 2 * (y / x) * L y := by
      rw [mul_comm (L x / L y) _] at hdiv_le
      rwa [← mul_div_assoc, div_le_iff₀ (hL_pos y (hx.trans hxy))] at hdiv_le
    have h1 : (y / x) ^ (1 / α) * (x * L x) ≤ 2 * (y * L y) := by
      calc (y / x) ^ (1 / α) * (x * L x) = x * ((y / x) ^ (1 / α) * L x) := by ring
        _ ≤ x * (2 * (y / x) * L y) := mul_le_mul_of_nonneg_left hL_le hx_pos.le
        _ = 2 * (y * L y) := by field_simp [hx_pos.ne']
    have hr := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (div_pos hy_pos hx_pos).le _)
        (mul_nonneg hx_pos.le (hL_pos x hx).le)) h1 hα.le
    rwa [Real.mul_rpow (Real.rpow_nonneg (div_pos hy_pos hx_pos).le _)
        (mul_nonneg hx_pos.le (hL_pos x hx).le),
      ← Real.rpow_mul (div_pos hy_pos hx_pos).le, one_div_mul_cancel hα.ne', Real.rpow_one,
      Real.mul_rpow hx_pos.le (hL_pos x hx).le,
      Real.mul_rpow two_pos.le (mul_nonneg hy_pos.le (hL_pos y (hx.trans hxy)).le),
      Real.mul_rpow hy_pos.le (hL_pos y (hx.trans hxy)).le] at hr

end Asymptotics

namespace ProbabilityTheory

/-! ### 2. Truncated-Moment Summability Helpers -/

section MomentAndPotterHelpers

private lemma tendsto_div_atTop_of_isEquivalent {f b b' : ℕ → ℝ}
    (hb : b ~[atTop] b') (hb_ne : ∀ᶠ n in atTop, b n ≠ 0)
    (hb'_pos : ∀ᶠ n in atTop, 0 < b' n)
    (hf : Tendsto (fun n ↦ f n / b' n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ f n / b n) atTop (𝓝 0) := by
  have hrat : Tendsto (fun n ↦ b' n / b n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hb_ne).mp hb.symm
  have hmul : Tendsto (fun n ↦ f n / b' n * (b' n / b n)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hf.mul hrat
  refine hmul.congr' (hb'_pos.mono fun n hn ↦ ?_)
  dsimp only; rw [div_mul_div_cancel₀ hn.ne']

private lemma rpow_add_le_two_rpow_mul {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) :
    (a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r) := by
  have h2 := Real.rpow_le_rpow (add_nonneg ha hb)
    (by linarith [le_max_left a b, le_max_right a b] : a + b ≤ 2 * max a b) hr.le
  rw [Real.mul_rpow two_pos.le (le_max_of_le_left ha)] at h2
  have hmax : (max a b) ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha r]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb r]
  exact h2.trans (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg two_pos.le r))

private lemma summable_measureReal_ge_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ_meas : AEMeasurable Z μ)
    (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_int : Integrable Z μ) :
    Summable (fun k : ℕ ↦ μ.real {ω | (k : ℝ) ≤ Z ω}) := by
  let f : ℕ → Ω → ℝ≥0∞ := fun k ↦ {ω | (k : ℝ) ≤ Z ω}.indicator 1
  have hf_meas (k : ℕ) : AEMeasurable (f k) μ :=
    (aemeasurable_indicator_iff₀ (hZ_meas.nullMeasurable measurableSet_Ici)).mpr aemeasurable_const
  have hpt : ∀ ω, (∑' k : ℕ, f k ω) ≤ ENNReal.ofReal (Z ω + 1) := fun ω ↦ by
    rw [tsum_eq_sum fun k hk ↦ by_contra fun hne ↦ hk (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_floor (show (k : ℝ) ≤ Z ω by
        by_contra hnot
        exact hne (Set.indicator_of_notMem hnot _)))))]
    calc ∑ k ∈ Finset.range (⌊Z ω⌋₊ + 1), f k ω
      _ ≤ ∑ _k ∈ Finset.range (⌊Z ω⌋₊ + 1), (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun k _ ↦ Set.indicator_le (fun _ _ ↦ le_rfl) _
      _ = ENNReal.ofReal ((⌊Z ω⌋₊ : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast,
            Nat.cast_add, Nat.cast_one]
      _ ≤ ENNReal.ofReal (Z ω + 1) :=
          ENNReal.ofReal_le_ofReal (by linarith [Nat.floor_le (hZ_nn ω)])
  have htsum_lt : (∑' k : ℕ, μ {ω | (k : ℝ) ≤ Z ω}) < ∞ := by
    calc ∑' k : ℕ, μ {ω | (k : ℝ) ≤ Z ω}
      _ = ∫⁻ ω, ∑' k : ℕ, f k ω ∂μ := by
          rw [lintegral_tsum hf_meas]
          exact tsum_congr fun k ↦
            (lintegral_indicator_one₀ (hZ_meas.nullMeasurable measurableSet_Ici)).symm
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Z ω + 1) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (∫ ω, (Z ω + 1) ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal (hZ_int.add (integrable_const 1))
            (Eventually.of_forall fun ω ↦ add_nonneg (hZ_nn ω) zero_le_one)).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  exact ENNReal.summable_toReal htsum_lt.ne

private lemma summable_integral_of_forall_sum_range_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℝ} (hf_meas : ∀ k, AEMeasurable (f k) μ)
    (hf_nn : ∀ k ω, 0 ≤ f k ω) {M : Ω → ℝ} (hM_int : Integrable M μ)
    (hbound : ∀ N ω, ∑ k ∈ Finset.range N, f k ω ≤ M ω) :
    Summable (fun k : ℕ ↦ ∫ ω, f k ω ∂μ) := by
  have hpt : ∀ ω, (∑' k : ℕ, ENNReal.ofReal (f k ω)) ≤ ENNReal.ofReal (M ω) := fun ω ↦ by
    rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hf_nn k ω)]
    exact ENNReal.ofReal_le_ofReal (hbound N ω)
  have hl_lt : (∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (f k ω) ∂μ) < ∞ := by
    calc ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (f k ω) ∂μ
      _ = ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal (f k ω) ∂μ :=
          (lintegral_tsum fun k ↦
            ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hf_meas k)).symm
      _ ≤ ∫⁻ ω, ENNReal.ofReal (M ω) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (∫ ω, M ω ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hM_int
            (Eventually.of_forall fun ω ↦ by simpa using hbound 0 ω)).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  have hf_int (k : ℕ) : Integrable (f k) μ :=
    ⟨(hf_meas k).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_norm]
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hf_nn k _)] using
        (le_tsum (fun j ↦ ∫⁻ ω, ENNReal.ofReal (f j ω) ∂μ) k).trans_lt hl_lt⟩
  have h_ofReal : (∑' k : ℕ, ENNReal.ofReal (∫ ω, f k ω ∂μ)) ≠ ⊤ := by
    rw [show (fun k ↦ ENNReal.ofReal (∫ ω, f k ω ∂μ)) =
        fun k ↦ ∫⁻ ω, ENNReal.ofReal (f k ω) ∂μ from
      funext fun k ↦ ofReal_integral_eq_lintegral_ofReal (hf_int k)
        (Eventually.of_forall (hf_nn k))]
    exact hl_lt.ne
  exact (ENNReal.summable_toReal h_ofReal).congr fun k ↦
    ENNReal.toReal_ofReal (integral_nonneg (hf_nn k))

private lemma integrable_of_rpow_mul_slowlyVarying_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX_meas : AEMeasurable X μ)
    {α : ℝ} (hα : 1 < α) {L : ℝ → ℝ} (hL : Asymptotics.IsSlowlyVarying L)
    (hL_meas : Measurable L) (hL_nonneg : ∀ u ≥ 0, 0 ≤ L u)
    (hmom : Integrable (fun ω ↦ |X ω| ^ α * (L |X ω|) ^ α) μ) :
    Integrable X μ := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (((hL.rpow_const α).tendsto_rpow_mul_atTop (hL_meas.pow_const α)
      (sub_pos.mpr hα)).eventually_ge_atTop (1 : ℝ))
  let T₀ := max T 1
  have hT₀_nn : 0 ≤ T₀ := zero_le_one.trans (le_max_right T 1)
  refine ((integrable_const T₀).add hmom).mono' hX_meas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  by_cases hxt : |X ω| < T₀
  · linarith [mul_nonneg (Real.rpow_nonneg (abs_nonneg (X ω)) α)
      (Real.rpow_nonneg (hL_nonneg |X ω| (abs_nonneg (X ω))) α)]
  · have hx_ge : T₀ ≤ |X ω| := not_lt.mp hxt
    have hx_pos : 0 < |X ω| := (lt_of_lt_of_le zero_lt_one (le_max_right T 1)).trans_le hx_ge
    have h2 : |X ω| ≤ |X ω| * (|X ω| ^ (α - 1) * (L |X ω|) ^ α) :=
      le_mul_of_one_le_right hx_pos.le (hT |X ω| ((le_max_left T 1).trans hx_ge))
    have heq : |X ω| * (|X ω| ^ (α - 1) * (L |X ω|) ^ α) = |X ω| ^ α * (L |X ω|) ^ α := by
      rw [← mul_assoc]; congr 1
      calc |X ω| * |X ω| ^ (α - 1) = |X ω| ^ (1 : ℝ) * |X ω| ^ (α - 1) := by rw [Real.rpow_one]
        _ = |X ω| ^ (1 + (α - 1)) := (Real.rpow_add hx_pos _ _).symm
        _ = |X ω| ^ α := by ring_nf
    linarith [hT₀_nn, h2, heq]

private lemma isRegularlyVarying_deBruijnRep_comp_rpow {Ltilde : ℝ → ℝ}
    (hLt_sv : Asymptotics.IsSlowlyVarying Ltilde) (hLt_meas : Measurable Ltilde)
    {α : ℝ} (hα : 0 < α) :
    Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ Asymptotics.deBruijnRep Ltilde (t ^ (1 / α)))
      (1 / α) := by
  refine ⟨(eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
    Asymptotics.deBruijnRep_pos Ltilde (Real.rpow_pos_of_pos ht _), fun c hc ↦ ?_⟩
  have hlim := ((hLt_sv.isRegularlyVarying_deBruijnRep hLt_meas).tendsto_div
    (Real.rpow_pos_of_pos hc (1 / α))).comp (tendsto_rpow_atTop (div_pos one_pos hα))
  rw [Real.rpow_one] at hlim
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only [Function.comp_apply]; rw [Real.mul_rpow hc.le ht.le]

private lemma sum_Ico_rpow_neg_le_integral {q : ℝ} (hq : 0 < q) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, ((k : ℝ) + 1) ^ (-q) ≤ ∫ t in (a : ℝ)..(b : ℝ), t ^ (-q) := by
  calc ∑ k ∈ Finset.Ico a b, ((k : ℝ) + 1) ^ (-q)
    _ ≤ ∑ k ∈ Finset.Ico a b, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ (-q) :=
        Finset.sum_le_sum fun k hk ↦ by
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (ha.trans (Finset.mem_Ico.mp hk).1)
          have hkk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
          have hle := intervalIntegral.integral_mono_on hkk1
            (intervalIntegrable_const (c := ((k : ℝ) + 1) ^ (-q)) (μ := MeasureTheory.volume))
            ((ContinuousOn.rpow_const continuousOn_id fun t (ht : t ∈ Icc (k : ℝ) _) ↦
              Or.inl (hk_pos.trans_le ht.1).ne').intervalIntegrable_of_Icc hkk1) fun t ht ↦
              Real.rpow_le_rpow_of_nonpos (hk_pos.trans_le ht.1)
                (by simpa [Nat.cast_add, Nat.cast_one] using ht.2) (by linarith)
          simpa [Nat.cast_add, Nat.cast_one] using hle
    _ = ∫ t in ((a : ℕ) : ℝ)..((b : ℕ) : ℝ), t ^ (-q) :=
        intervalIntegral.sum_integral_adjacent_intervals_Ico hab fun k hk ↦ by
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (ha.trans hk.1)
          have hkk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
          exact (ContinuousOn.rpow_const continuousOn_id fun t (ht : t ∈ Icc (k : ℝ) _) ↦
            Or.inl (hk_pos.trans_le ht.1).ne').intervalIntegrable_of_Icc hkk1

private lemma sum_Ico_rpow_neg_le_of_one_lt {q : ℝ} (hq : 1 < q) {k₀ M : ℕ}
    (hk₀ : 2 ≤ k₀) (hkm : k₀ ≤ M) :
    ∑ j ∈ Finset.Ico k₀ M, (j : ℝ) ^ (-q) ≤ 2 ^ (q - 1) / (q - 1) * (k₀ : ℝ) ^ (1 - q) := by
  have hIco : Finset.Ico k₀ M = (Finset.Ico (k₀ - 1) (M - 1)).image (· + 1) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_image]; constructor
    · intro ⟨hj1, hj2⟩; exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩; omega
  have hshift : ∑ j ∈ Finset.Ico k₀ M, (j : ℝ) ^ (-q) ≤
      ∑ k ∈ Finset.Ico (k₀ - 1) M, ((k : ℝ) + 1) ^ (-q) := by
    rw [hIco, Finset.sum_image (fun a _ b _ h ↦ by omega)]; push_cast
    exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-q))
      (Finset.Ico_subset_Ico_right (Nat.sub_le M 1)) fun k _ _ ↦ Real.rpow_nonneg (by positivity) _
  have hzero : (0 : ℝ) ∉ Set.uIcc ((k₀ - 1 : ℕ) : ℝ) (M : ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast (by omega : k₀ - 1 ≤ M))]; intro hmem
    have h1 : (1 : ℝ) ≤ ((k₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₀ - 1)
    linarith [hmem.1]
  have hint_eval : ∫ t in ((k₀ - 1 : ℕ) : ℝ)..(M : ℝ), t ^ (-q) =
      (((k₀ - 1 : ℕ) : ℝ) ^ (1 - q) - (M : ℝ) ^ (1 - q)) / (q - 1) := by
    rw [integral_rpow (Or.inr ⟨by linarith, hzero⟩), show (-q + 1 : ℝ) = 1 - q by ring]
    field_simp [(by linarith : q - 1 ≠ 0), (by linarith : 1 - q ≠ 0)]; ring
  have hk_cast : (k₀ : ℝ) ≤ 2 * ((k₀ - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hk2 : (2 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀
    linarith
  have hpow_le : ((k₀ - 1 : ℕ) : ℝ) ^ (1 - q) ≤ 2 ^ (q - 1) * (k₀ : ℝ) ^ (1 - q) := by
    have h1 : (k₀ : ℝ) ^ (1 - q) ≥ (2 * ((k₀ - 1 : ℕ) : ℝ)) ^ (1 - q) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < k₀)) hk_cast (by linarith)
    rw [Real.mul_rpow two_pos.le (Nat.cast_nonneg _)] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg two_pos.le (q - 1))
    rwa [← mul_assoc, ← Real.rpow_add two_pos, show (q - 1) + (1 - q) = 0 by ring,
      Real.rpow_zero, one_mul] at hmul
  calc ∑ j ∈ Finset.Ico k₀ M, (j : ℝ) ^ (-q)
    _ ≤ ∫ t in ((k₀ - 1 : ℕ) : ℝ)..(M : ℝ), t ^ (-q) :=
        hshift.trans (sum_Ico_rpow_neg_le_integral (by linarith) (by omega) (by omega))
    _ = (((k₀ - 1 : ℕ) : ℝ) ^ (1 - q) - (M : ℝ) ^ (1 - q)) / (q - 1) := hint_eval
    _ ≤ (2 ^ (q - 1) * (k₀ : ℝ) ^ (1 - q)) / (q - 1) := by
        gcongr; linarith [Real.rpow_nonneg (Nat.cast_nonneg M) (1 - q)]
    _ = 2 ^ (q - 1) / (q - 1) * (k₀ : ℝ) ^ (1 - q) := by ring

private lemma sum_Icc_rpow_neg_le_of_lt_one {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {k₁ : ℕ}
    (hk₁ : 1 ≤ k₁) :
    ∑ j ∈ Finset.Icc 1 k₁, (j : ℝ) ^ (-q) ≤ (1 + 1 / (1 - q)) * (k₁ : ℝ) ^ (1 - q) := by
  have hk₁_ge : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁
  have h1_le : (1 : ℝ) ^ (-q) ≤ (k₁ : ℝ) ^ (1 - q) := by
    rw [Real.one_rpow]; exact Real.one_le_rpow hk₁_ge (sub_nonneg.mpr hq₁.le)
  have hzero : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (k₁ : ℝ) := by
    rw [Set.uIcc_of_le hk₁_ge]; intro hmem; linarith [hmem.1]
  have hint_eval : ∫ t in (1 : ℝ)..(k₁ : ℝ), t ^ (-q) =
      ((k₁ : ℝ) ^ (1 - q) - 1) / (1 - q) := by
    rw [integral_rpow (Or.inr ⟨by linarith, hzero⟩), show (-q + 1 : ℝ) = 1 - q by ring,
      Real.one_rpow]
  have hIcc : Finset.Icc 1 k₁ = insert 1 ((Finset.Ico 1 k₁).image (· + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, Finset.mem_Ico]
    constructor
    · intro ⟨hj1, hjk⟩
      rcases eq_or_lt_of_le hj1 with rfl | hj2
      exacts [Or.inl rfl, Or.inr ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩]
    · rintro (rfl | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
  have htail :
      ∑ k ∈ Finset.Ico 1 k₁, ((k : ℝ) + 1) ^ (-q) ≤ ∫ t in (1 : ℝ)..(k₁ : ℝ), t ^ (-q) := by
    simpa using sum_Ico_rpow_neg_le_integral hq₀ le_rfl hk₁
  calc ∑ j ∈ Finset.Icc 1 k₁, (j : ℝ) ^ (-q)
    _ = (1 : ℝ) ^ (-q) + ∑ k ∈ Finset.Ico 1 k₁, ((k : ℝ) + 1) ^ (-q) := by
        rw [hIcc, Finset.sum_insert (by simp), Finset.sum_image (fun a _ b _ h ↦ by omega)]; simp
    _ ≤ (k₁ : ℝ) ^ (1 - q) + (k₁ : ℝ) ^ (1 - q) / (1 - q) := by
        linarith [htail, hint_eval, h1_le,
          div_le_div_of_nonneg_right (sub_le_self ((k₁ : ℝ) ^ (1 - q)) zero_le_one)
            (sub_pos.mpr hq₁).le]
    _ = (1 + 1 / (1 - q)) * (k₁ : ℝ) ^ (1 - q) := by ring

private lemma bStar_inv_rpow_le_of_potter {bStarR : ℝ → ℝ} {α δ A T : ℝ} {K k : ℕ}
    (hδ : 0 < δ) (hK_ge1 : 1 ≤ K) (hK_le : K ≤ k)
    (hbK_pos : 0 < bStarR K) (hKT : T ≤ (K : ℝ)) (hkT : T ≤ (k : ℝ))
    (hpot : ∀ x ≥ T, ∀ y ≥ T,
      bStarR y / bStarR x ≤ A * (y / x) ^ (1 / α) * max ((y / x) ^ δ) ((y / x) ^ (-δ))) :
    (bStarR k)⁻¹ ≤ A / bStarR K * (K : ℝ) ^ (1 / α - δ) * (k : ℝ) ^ (-(1 / α - δ)) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hpot_k := hpot (k : ℝ) hkT (K : ℝ) hKT
  rw [Asymptotics.max_rpow_eq_of_le_one (div_pos hK_pos hk_pos)
    ((div_le_one hk_pos).mpr (by exact_mod_cast hK_le)) hδ,
    Real.rpow_neg (div_pos hK_pos hk_pos).le, ← Real.inv_rpow (div_pos hK_pos hk_pos).le,
    inv_div] at hpot_k
  have h1 : bStarR K / bStarR k ≤ A * ((K : ℝ) ^ (1 / α - δ) * (k : ℝ) ^ (-(1 / α - δ))) :=
    hpot_k.trans_eq (by
      rw [Real.div_rpow hK_pos.le hk_pos.le, Real.div_rpow hk_pos.le hK_pos.le,
        Real.rpow_sub hK_pos, Real.rpow_neg hk_pos.le, Real.rpow_sub hk_pos]
      field_simp [(Real.rpow_pos_of_pos hK_pos δ).ne', (Real.rpow_pos_of_pos hk_pos δ).ne'])
  rw [show (bStarR k)⁻¹ = (bStarR K)⁻¹ * (bStarR K / bStarR k) by field_simp [hbK_pos.ne']]
  exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hbK_pos.le)).trans_eq (by ring)

private lemma summable_rpow_trunc_of_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X0 : Ω → ℝ} (hX0_meas : AEMeasurable X0 μ) {α p : ℝ} (hα₀ : 0 < α)
    (hp_pos : 0 < p) (hp_gt_α : α < p) {L : ℝ → ℝ} (hL_nonneg : ∀ u ≥ 0, 0 ≤ L u)
    {bStarR : ℝ → ℝ} (hbStar_pos : ∀ {n : ℕ}, 1 ≤ n → 0 < bStarR n)
    (hbStarR_rv : Asymptotics.IsRegularlyVarying bStarR (1 / α))
    (hbStarR_meas : Measurable bStarR) {T₀ : ℝ} (hL_pos : ∀ x ≥ T₀, 0 < L x)
    (hpsi_mono : ∀ x ≥ T₀, ∀ y ≥ x, x ^ α * (L x) ^ α ≤ 2 ^ α * (y ^ α * (L y) ^ α))
    {K₀ : ℕ} (hK₀_ge2 : 2 ≤ K₀) (hK₀_T₀ : ∀ k ≥ K₀, T₀ ≤ bStarR k)
    (hK₀_psi : ∀ k ≥ K₀, (k : ℝ) / 2 ≤ (bStarR k) ^ α * (L (bStarR k)) ^ α)
    (hmom : Integrable (fun ω ↦ |X0 ω| ^ α * (L |X0 ω|) ^ α) μ) :
    ∃ K₁ ≥ K₀, Summable (fun k : ℕ ↦
      ∫ ω, ((bStarR (k + K₁))⁻¹ * (if |X0 ω| < bStarR (k + K₁) then |X0 ω| else 0)) ^ p ∂μ) := by
  let bStar : ℕ → ℝ := fun n ↦ bStarR n
  let Z : Ω → ℝ := fun ω ↦ |X0 ω| ^ α * (L |X0 ω|) ^ α
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hL_nonneg _ (abs_nonneg _)) _)
  let δ : ℝ := (1 / α - 1 / p) / 2
  have hδ_pos : 0 < δ := by
    have := one_div_lt_one_div_of_lt hα₀ hp_gt_α; dsimp only [δ]; linarith
  obtain ⟨A, hA_pos, T₁, _, _, hpot⟩ := hbStarR_rv.hasPotterBound hbStarR_meas δ hδ_pos
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop K₀).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop T₁))
  have hK₁_ge : K₀ ≤ K₁ := (hK₁ K₁ le_rfl).1
  have hK₁_ge1 : 1 ≤ K₁ := by omega
  have hbK1_pos : 0 < bStar K₁ := hbStar_pos hK₁_ge1
  have hK₁_T₁ : ∀ k ≥ K₁, T₁ ≤ (k : ℝ) := fun k hk ↦ (hK₁ k hk).2
  refine ⟨K₁, hK₁_ge, ?_⟩
  let q := p * (1 / α - δ)
  have hq_gt1 : 1 < q := by
    have := one_div_lt_one_div_of_lt hα₀ hp_gt_α
    have h1 : 1 / p < 1 / α - δ := by dsimp only [δ]; linarith
    calc (1 : ℝ) = p * (1 / p) := (mul_one_div_cancel hp_pos.ne').symm
      _ < p * (1 / α - δ) := mul_lt_mul_of_pos_left h1 hp_pos
  have hbStar_p_sum : Summable (fun k : ℕ ↦ (bStar (k + K₁))⁻¹ ^ p) := by
    have h_low : ∀ k : ℕ, (bStar (k + K₁))⁻¹ ^ p ≤
        (A / bStar K₁ * (K₁ : ℝ) ^ (1 / α - δ)) ^ p * ((k + K₁ : ℕ) : ℝ) ^ (-q) := fun k ↦ by
      have hk_ge : K₁ ≤ k + K₁ := Nat.le_add_left K₁ k
      have hk_pos : (0 : ℝ) < ((k + K₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hinv := bStar_inv_rpow_le_of_potter hδ_pos hK₁_ge1 hk_ge
        hbK1_pos (hK₁_T₁ K₁ le_rfl) (hK₁_T₁ _ hk_ge) hpot
      exact (Real.rpow_le_rpow (inv_nonneg.mpr (hbStar_pos (by omega)).le) hinv hp_pos.le).trans_eq
        (by rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hk_pos.le _),
          ← Real.rpow_mul hk_pos.le]; congr 2; dsimp only [q]; ring)
    have hp_sum : Summable (fun k : ℕ ↦ ((k + K₁ : ℕ) : ℝ) ^ (-q)) :=
      ((Real.summable_nat_rpow_inv.mpr hq_gt1).comp_injective (add_left_injective K₁)).congr
        fun k ↦ by dsimp only [Function.comp_apply]; rw [Real.rpow_neg (Nat.cast_nonneg _)]
    exact Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (inv_nonneg.mpr
      (hbStar_pos (by omega)).le) _) h_low (hp_sum.mul_left _)
  let f_low : ℕ → ℝ := fun k ↦ (bStar (k + K₁))⁻¹ ^ p * (bStar K₁) ^ p
  let f_high : ℕ → Ω → ℝ := fun k ω ↦
    if bStar K₁ ≤ |X0 ω| ∧ |X0 ω| < bStar (k + K₁) then
      (bStar (k + K₁))⁻¹ ^ p * |X0 ω| ^ p
    else 0
  have hf_high_meas (k : ℕ) : AEMeasurable (f_high k) μ :=
    ((measurable_const.mul (continuous_abs.measurable.pow_const p)).ite
      ((measurableSet_le measurable_const continuous_abs.measurable).inter
        (isOpen_lt continuous_abs continuous_const).measurableSet)
      measurable_const).comp_aemeasurable hX0_meas
  have hf_high_nn (k : ℕ) (ω : Ω) : 0 ≤ f_high k ω := by
    dsimp only [f_high]; split_ifs
    exacts [mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (hbStar_pos (by omega)).le) _)
      (Real.rpow_nonneg (abs_nonneg _) _), le_rfl]
  have hpsi_K1_pos : 0 < (bStar K₁) ^ α * (L (bStar K₁)) ^ α :=
    mul_pos (Real.rpow_pos_of_pos hbK1_pos _)
      (Real.rpow_pos_of_pos (hL_pos _ (hK₀_T₀ K₁ hK₁_ge)) _)
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq_gt1
  let C : ℝ := A ^ p * (2 ^ (q - 1) / (q - 1)) * 2 ^ (α + 1) +
      A ^ p * (2 ^ (q - 1) / (q - 1)) * (K₁ : ℝ) *
        (2 ^ α / ((bStar K₁) ^ α * (L (bStar K₁)) ^ α))
  have hf_high_bound : ∀ N ω, ∑ k ∈ Finset.range N, f_high k ω ≤ C * Z ω := fun N ω ↦ by
    by_cases hx : bStar K₁ ≤ |X0 ω|
    · let S := (Finset.range N).filter (fun k ↦ |X0 ω| < bStar (k + K₁))
      have hsum_eq : ∑ k ∈ Finset.range N, f_high k ω =
          |X0 ω| ^ p * ∑ k ∈ S, (bStar (k + K₁))⁻¹ ^ p := by
        have hS_eq : (Finset.range N).filter
            (fun k ↦ bStar K₁ ≤ |X0 ω| ∧ |X0 ω| < bStar (k + K₁)) = S := by ext k; simp [S, hx]
        dsimp only [f_high]; rw [← Finset.sum_filter, hS_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hsum_eq]
      rcases S.eq_empty_or_nonempty with hS | hS
      · rw [hS, Finset.sum_empty, mul_zero]
        exact mul_nonneg (by dsimp only [C]; positivity) (hZ_nn ω)
      · have hex : ∃ j : ℕ, K₁ ≤ j ∧ |X0 ω| < bStar j := by
          obtain ⟨k, hk⟩ := hS
          exact ⟨k + K₁, Nat.le_add_left K₁ k, (Finset.mem_filter.mp hk).2⟩
        classical
        let k₀ := Nat.find hex
        have hk₀_spec : K₁ ≤ k₀ ∧ |X0 ω| < bStar k₀ := Nat.find_spec hex
        have hk₀_ge2 : 2 ≤ k₀ := (hK₀_ge2.trans hK₁_ge).trans hk₀_spec.1
        have hsub_Ico : ∀ k ∈ S, k + K₁ ∈ Finset.Ico k₀ (K₁ + N) := fun k hk ↦ by
          have hk_lt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          exact Finset.mem_Ico.mpr ⟨Nat.find_min' hex ⟨Nat.le_add_left K₁ k,
            (Finset.mem_filter.mp hk).2⟩, by omega⟩
        have hsum_Ico : ∑ k ∈ S, (bStar (k + K₁))⁻¹ ^ p ≤
            ∑ j ∈ Finset.Ico k₀ (K₁ + N), (bStar j)⁻¹ ^ p := by
          rw [(Finset.sum_image (f := fun j ↦ (bStar j)⁻¹ ^ p) fun a _ b _ h ↦ by omega).symm]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
            (fun j hj _ ↦ Real.rpow_nonneg (inv_nonneg.mpr
              (hbStar_pos (by have := (Finset.mem_Ico.mp hj).1; omega)).le) _)
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj; exact hsub_Ico k hk
        have hk₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr (by omega)
        have hbk₀_pos : 0 < bStar k₀ := hbStar_pos (by omega)
        have hterm_le : ∀ j ∈ Finset.Ico k₀ (K₁ + N),
            (bStar j)⁻¹ ^ p ≤
              A ^ p * (bStar k₀)⁻¹ ^ p * (k₀ : ℝ) ^ q * (j : ℝ) ^ (-q) := fun j hj ↦ by
          have hjk₀ := (Finset.mem_Ico.mp hj).1
          have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
          have hinv := bStar_inv_rpow_le_of_potter hδ_pos (by omega) hjk₀ hbk₀_pos
            (hK₁_T₁ k₀ hk₀_spec.1) (hK₁_T₁ j (hk₀_spec.1.trans hjk₀)) hpot
          exact (Real.rpow_le_rpow (inv_nonneg.mpr (hbStar_pos (by omega)).le) hinv
            hp_pos.le).trans_eq (by
              rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hj_pos.le _),
                div_eq_mul_inv, Real.mul_rpow (by positivity) (Real.rpow_nonneg hk₀_pos.le _),
                Real.mul_rpow hA_pos.le (inv_nonneg.mpr hbk₀_pos.le),
                ← Real.rpow_mul hk₀_pos.le, ← Real.rpow_mul hj_pos.le]; dsimp only [q]; ring_nf)
        have hk₀_le_KN : k₀ ≤ K₁ + N := by
          obtain ⟨k, hk⟩ := hS; have := hsub_Ico k hk
          exact (Finset.mem_Ico.mp this).1.trans (Finset.mem_Ico.mp this).2.le
        have h_Ico_bound : ∑ j ∈ Finset.Ico k₀ (K₁ + N), (bStar j)⁻¹ ^ p ≤
            A ^ p * (2 ^ (q - 1) / (q - 1)) * (bStar k₀)⁻¹ ^ p * (k₀ : ℝ) := by
          have h_sum1 : ∑ j ∈ Finset.Ico k₀ (K₁ + N), (bStar j)⁻¹ ^ p ≤
              A ^ p * (bStar k₀)⁻¹ ^ p * (k₀ : ℝ) ^ q *
                ∑ j ∈ Finset.Ico k₀ (K₁ + N), (j : ℝ) ^ (-q) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
          have h_sum2 := sum_Ico_rpow_neg_le_of_one_lt hq_gt1 hk₀_ge2 hk₀_le_KN
          calc ∑ j ∈ Finset.Ico k₀ (K₁ + N), (bStar j)⁻¹ ^ p
            _ ≤ A ^ p * (bStar k₀)⁻¹ ^ p * (k₀ : ℝ) ^ q *
                  (2 ^ (q - 1) / (q - 1) * (k₀ : ℝ) ^ (1 - q)) :=
                h_sum1.trans (mul_le_mul_of_nonneg_left h_sum2 (by positivity))
            _ = A ^ p * (2 ^ (q - 1) / (q - 1)) * (bStar k₀)⁻¹ ^ p *
                  ((k₀ : ℝ) ^ q * (k₀ : ℝ) ^ (1 - q)) := by ring
            _ = A ^ p * (2 ^ (q - 1) / (q - 1)) * (bStar k₀)⁻¹ ^ p * (k₀ : ℝ) := by
                rw [← Real.rpow_add hk₀_pos, add_sub_cancel, Real.rpow_one]
        have hx_p_le : |X0 ω| ^ p * (bStar k₀)⁻¹ ^ p ≤ 1 := by
          rw [← Real.mul_rpow (abs_nonneg _) (inv_nonneg.mpr hbk₀_pos.le)]
          exact Real.rpow_le_one (by positivity)
            (by rw [← div_eq_mul_inv, div_le_one hbk₀_pos]; exact hk₀_spec.2.le) hp_pos.le
        have hZ_ge : 1 ≤ (2 ^ α / ((bStar K₁) ^ α * (L (bStar K₁)) ^ α)) * Z ω := by
          rw [div_mul_eq_mul_div, one_le_div hpsi_K1_pos]
          exact hpsi_mono (bStar K₁) (hK₀_T₀ K₁ hK₁_ge) |X0 ω| hx
        have hK1_le : (K₁ : ℝ) ≤ (K₁ : ℝ) *
            ((2 ^ α / ((bStar K₁) ^ α * (L (bStar K₁)) ^ α)) * Z ω) :=
          le_mul_of_one_le_right (Nat.cast_nonneg K₁) hZ_ge
        have hk₀_le_Z : (k₀ : ℝ) ≤ 2 ^ (α + 1) * Z ω +
            (K₁ : ℝ) * (2 ^ α / ((bStar K₁) ^ α * (L (bStar K₁)) ^ α)) * Z ω := by
          by_cases hk₀_eq : k₀ = K₁
          · rw [hk₀_eq]; linarith [mul_nonneg (Real.rpow_nonneg two_pos.le (α + 1)) (hZ_nn ω)]
          · have hk₀_gt : K₁ < k₀ := lt_of_le_of_ne hk₀_spec.1 (Ne.symm hk₀_eq)
            have hpred_ge : K₁ ≤ k₀ - 1 := by omega
            have hpred_le : bStar (k₀ - 1) ≤ |X0 ω| := by
              by_contra hnot
              exact Nat.find_min hex (show k₀ - 1 < k₀ by omega) ⟨hpred_ge, not_le.mp hnot⟩
            have h1 := (hK₀_psi (k₀ - 1) (hK₁_ge.trans hpred_ge)).trans
              (hpsi_mono (bStar (k₀ - 1)) (hK₀_T₀ (k₀ - 1) (hK₁_ge.trans hpred_ge))
                |X0 ω| hpred_le)
            have hpred_cast : ((k₀ - 1 : ℕ) : ℝ) = (k₀ : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            have hK1_ge1 : (1 : ℝ) ≤ K₁ := by exact_mod_cast hK₁_ge1
            have h_1_le : 1 ≤ (K₁ : ℝ) *
                (2 ^ α / ((bStar K₁) ^ α * (L (bStar K₁)) ^ α)) * Z ω := by
              calc (1 : ℝ) ≤ K₁ := hK1_ge1
                _ ≤ (K₁ : ℝ) * ((2 ^ α / ((bStar K₁) ^ α * (L (bStar K₁)) ^ α)) * Z ω) := hK1_le
                _ = _ := by ring
            have hpow_eq : 2 * (2 ^ α * Z ω) = 2 ^ (α + 1) * Z ω := by
              rw [Real.rpow_add two_pos, Real.rpow_one]; ring
            linarith
        have hc_nn : 0 ≤ A ^ p * (2 ^ (q - 1) / (q - 1)) := by positivity
        calc |X0 ω| ^ p * ∑ k ∈ S, (bStar (k + K₁))⁻¹ ^ p
          _ ≤ |X0 ω| ^ p *
                (A ^ p * (2 ^ (q - 1) / (q - 1)) * (bStar k₀)⁻¹ ^ p * (k₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left (hsum_Ico.trans h_Ico_bound)
                (Real.rpow_nonneg (abs_nonneg _) _)
          _ = (A ^ p * (2 ^ (q - 1) / (q - 1))) *
                (|X0 ω| ^ p * (bStar k₀)⁻¹ ^ p) * (k₀ : ℝ) := by ring
          _ ≤ (A ^ p * (2 ^ (q - 1) / (q - 1))) * 1 * (k₀ : ℝ) := by gcongr
          _ ≤ (A ^ p * (2 ^ (q - 1) / (q - 1))) *
                (2 ^ (α + 1) * Z ω +
                  (K₁ : ℝ) * (2 ^ α / ((bStar K₁) ^ α * (L (bStar K₁)) ^ α)) * Z ω) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hk₀_le_Z hc_nn
          _ = C * Z ω := by dsimp only [C]; ring
    · rw [Finset.sum_eq_zero fun k _ ↦ by
        dsimp only [f_high]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hx]
      exact mul_nonneg (by dsimp only [C]; positivity) (hZ_nn ω)
  have hf_high_sum : Summable (fun k : ℕ ↦ ∫ ω, f_high k ω ∂μ) :=
    summable_integral_of_forall_sum_range_le hf_high_meas hf_high_nn
      (hmom.const_mul C) hf_high_bound
  refine Summable.of_nonneg_of_le
    (fun k ↦ integral_nonneg fun ω ↦ Real.rpow_nonneg (mul_nonneg
      (inv_nonneg.mpr (by exact_mod_cast (hbStar_pos (by omega : 1 ≤ k + K₁)).le))
      (by split_ifs <;> positivity)) _)
    (fun k ↦ ?_) ((hbStar_p_sum.mul_right ((bStar K₁) ^ p)).add hf_high_sum)
  have hbk_pos : 0 < bStar (k + K₁) := hbStar_pos (by omega)
  have hpt_le : ∀ ω, ((bStar (k + K₁))⁻¹ * (if |X0 ω| < bStar (k + K₁) then |X0 ω| else 0)) ^ p ≤
      f_low k + f_high k ω := fun ω ↦ by
    by_cases hlt : |X0 ω| < bStar (k + K₁)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
        Real.mul_rpow (inv_nonneg.mpr hbk_pos.le) (abs_nonneg _)]
      by_cases hlow : |X0 ω| < bStar K₁
      · have h2 : (bStar (k + K₁))⁻¹ ^ p * |X0 ω| ^ p ≤ f_low k :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hlow.le hp_pos.le)
            (Real.rpow_nonneg (inv_nonneg.mpr hbk_pos.le) _)
        linarith [hf_high_nn k ω]
      · have h2 : (bStar (k + K₁))⁻¹ ^ p * |X0 ω| ^ p = f_high k ω := by
          dsimp only [f_high]
          exact (ite_eq_left_iff.mpr (fun h ↦ absurd ⟨not_lt.mp hlow, hlt⟩ h)).symm
        have hlow_nn : 0 ≤ f_low k := by dsimp only [f_low]; positivity
        linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), mul_zero, Real.zero_rpow hp_pos.ne']
      exact add_nonneg (by dsimp only [f_low]; positivity) (hf_high_nn k ω)
  have hint_lhs : Integrable (fun ω ↦
      ((bStar (k + K₁))⁻¹ * (if |X0 ω| < bStar (k + K₁) then |X0 ω| else 0)) ^ p) μ := by
    refine Integrable.of_bound
      (((measurable_const.mul (continuous_abs.measurable.ite
        (isOpen_lt continuous_abs continuous_const).measurableSet
        measurable_const)).pow_const p).comp_aemeasurable hX0_meas).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hbk_pos.le)
      (by by_cases h : |X0 ω| < bStar (k + K₁) <;> simp [h, abs_nonneg])) _)]
    by_cases hlt : |X0 ω| < bStar (k + K₁)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
      exact Real.rpow_le_one (by positivity)
        (by rw [inv_mul_eq_div, div_le_one hbk_pos]; exact hlt.le) hp_pos.le
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), mul_zero, Real.zero_rpow hp_pos.ne']
      exact zero_le_one
  have hint_high : Integrable (f_high k) μ := by
    refine ⟨(hf_high_meas k).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
    have hZ_fin : (∫⁻ ω, ENNReal.ofReal (C * Z ω) ∂μ) < ∞ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hmom.const_mul C)
        (Eventually.of_forall fun ω ↦ mul_nonneg hC_nn (hZ_nn ω))]
      exact ENNReal.ofReal_lt_top
    exact (lintegral_mono fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_high_nn k ω)]
      exact ENNReal.ofReal_le_ofReal (by
        simpa using (hf_high_bound (k + 1) ω).trans'
          (Finset.single_le_sum (fun j _ ↦ hf_high_nn j ω)
            (Finset.mem_range.mpr (Nat.lt_succ_self k))))).trans_lt hZ_fin
  have hint_rhs : Integrable (fun ω ↦ f_low k + f_high k ω) μ := (integrable_const _).add hint_high
  dsimp only [bStar] at hint_lhs hpt_le
  push_cast at hint_lhs hpt_le
  exact (integral_mono hint_lhs hint_rhs hpt_le).trans_eq (by
    rw [integral_add (integrable_const _) hint_high, integral_const, probReal_univ,
      smul_eq_mul, one_mul])

private lemma series2_gt_one_summable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X0 : Ω → ℝ} (hX0_meas : AEMeasurable X0 μ)
    (hX0_int : Integrable X0 μ) (hmean0 : ∫ ω, X0 ω ∂μ = 0)
    {α : ℝ} (hα₁ : 1 < α) {L : ℝ → ℝ} (hL_nonneg : ∀ u ≥ 0, 0 ≤ L u) {bStarR : ℝ → ℝ}
    (hbStar_pos : ∀ {n : ℕ}, 1 ≤ n → 0 < bStarR n)
    (hbStarR_rv : Asymptotics.IsRegularlyVarying bStarR (1 / α))
    (hbStarR_meas : Measurable bStarR) {T₀ : ℝ}
    (hpsi_ratio : 1 < α → ∀ x ≥ T₀, ∀ y ≥ x,
      (y / x) * (x ^ α * (L x) ^ α) ≤ 2 ^ α * (y ^ α * (L y) ^ α))
    {K₀ : ℕ} (hK₀_ge2 : 2 ≤ K₀) (hK₀_T₀ : ∀ k ≥ K₀, T₀ ≤ bStarR k)
    (hK₀_psi : ∀ k ≥ K₀, (k : ℝ) / 2 ≤ (bStarR k) ^ α * (L (bStarR k)) ^ α)
    (hmom : Integrable (fun ω ↦ |X0 ω| ^ α * (L |X0 ω|) ^ α) μ) :
    ∃ K₁ ≥ K₀, Summable (fun k : ℕ ↦
      ‖(bStarR ((k + K₁ : ℕ) : ℝ))⁻¹ *
        ∫ ω, (if |X0 ω| < bStarR ((k + K₁ : ℕ) : ℝ) then X0 ω else 0) ∂μ‖) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα₁
  let bStar : ℕ → ℝ := fun n ↦ bStarR n
  let Z : Ω → ℝ := fun ω ↦ |X0 ω| ^ α * (L |X0 ω|) ^ α
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hL_nonneg _ (abs_nonneg _)) _)
  let δ₁ : ℝ := (1 - 1 / α) / 2
  have hδ₁_pos : 0 < δ₁ := by have := (div_lt_one hα₀).mpr hα₁; dsimp only [δ₁]; linarith
  obtain ⟨A₁, _, T₁, _, _, hpot₁⟩ := hbStarR_rv.hasPotterBound hbStarR_meas δ₁ hδ₁_pos
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop K₀).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop T₁))
  have hK₁_ge : K₀ ≤ K₁ := (hK₁ K₁ le_rfl).1
  have hK₁_ge1 : 1 ≤ K₁ := by omega
  have hK₁_T₁ : ∀ k ≥ K₁, T₁ ≤ (k : ℝ) := fun k hk ↦ (hK₁ k hk).2
  refine ⟨K₁, hK₁_ge, ?_⟩
  let f₂ : ℕ → Ω → ℝ := fun k ω ↦
    if bStar (k + K₁) ≤ |X0 ω| then (bStar (k + K₁))⁻¹ * |X0 ω| else 0
  have hf₂_meas (k : ℕ) : AEMeasurable (f₂ k) μ :=
    (((continuous_const.mul continuous_abs).measurable).ite
      (measurableSet_le measurable_const continuous_abs.measurable)
      measurable_const).comp_aemeasurable hX0_meas
  have hf₂_nn (k : ℕ) (ω : Ω) : 0 ≤ f₂ k ω := by
    dsimp only [f₂]; split_ifs
    exacts [mul_nonneg (inv_nonneg.mpr (hbStar_pos (by omega)).le) (abs_nonneg _), le_rfl]
  let q₁ := 1 / α + δ₁
  have hq₁_pos : 0 < q₁ := by dsimp only [q₁]; positivity
  have hq₁_lt1 : q₁ < 1 := by have := (div_lt_one hα₀).mpr hα₁; dsimp only [q₁, δ₁]; linarith
  have h1q : 0 < 1 - q₁ := sub_pos.mpr hq₁_lt1
  let C₂ := A₁ * (1 + 1 / (1 - q₁)) * 2 ^ (α + 1)
  have hf₂_bound : ∀ N ω, ∑ k ∈ Finset.range N, f₂ k ω ≤ C₂ * Z ω := fun N ω ↦ by
    let S := (Finset.range N).filter (fun k ↦ bStar (k + K₁) ≤ |X0 ω|)
    have hsum_eq : ∑ k ∈ Finset.range N, f₂ k ω = |X0 ω| * ∑ k ∈ S, (bStar (k + K₁))⁻¹ := by
      dsimp only [f₂]; rw [← Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsum_eq]
    rcases S.eq_empty_or_nonempty with hS | hS
    · rw [hS, Finset.sum_empty, mul_zero]
      exact mul_nonneg (by dsimp only [C₂]; positivity) (hZ_nn ω)
    · obtain ⟨k_max, hk_max_mem, _⟩ := Finset.exists_mem_eq_sup' hS (fun k ↦ k + K₁)
      let k₁ : ℕ := k_max + K₁
      have hk₁_ge : K₁ ≤ k₁ := by omega
      have hbk₁_le : bStar k₁ ≤ |X0 ω| := (Finset.mem_filter.mp hk_max_mem).2
      have hsum_Icc : ∑ k ∈ S, (bStar (k + K₁))⁻¹ ≤ ∑ j ∈ Finset.Icc K₁ k₁, (bStar j)⁻¹ := by
        rw [(Finset.sum_image (f := fun j ↦ (bStar j)⁻¹) fun a _ b _ h ↦ by omega).symm]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
          (fun j hj _ ↦ inv_nonneg.mpr
            (hbStar_pos (by have := (Finset.mem_Icc.mp hj).1; omega)).le)
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        have hle := Finset.le_sup' (fun k ↦ k + K₁) hk
        exact Finset.mem_Icc.mpr ⟨Nat.le_add_left K₁ k, by omega⟩
      have hk₁_pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr (by omega)
      have hbk₁_pos : 0 < bStar k₁ := hbStar_pos (by omega)
      have hterm_le : ∀ j ∈ Finset.Icc K₁ k₁,
          (bStar j)⁻¹ ≤ A₁ * (bStar k₁)⁻¹ * (k₁ : ℝ) ^ q₁ * (j : ℝ) ^ (-q₁) := fun j hj ↦ by
        have hj_ge := (Finset.mem_Icc.mp hj).1
        have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
        have hpot := hpot₁ (j : ℝ) (hK₁_T₁ j hj_ge) (k₁ : ℝ) (hK₁_T₁ k₁ hk₁_ge)
        rw [Asymptotics.max_rpow_eq_of_one_le
          ((one_le_div hj_pos).mpr (by exact_mod_cast (Finset.mem_Icc.mp hj).2)) hδ₁_pos]
          at hpot
        have h1 : bStar k₁ / bStar j ≤ A₁ * ((k₁ : ℝ) / (j : ℝ)) ^ q₁ :=
          hpot.trans_eq (by rw [mul_assoc, ← Real.rpow_add (div_pos hk₁_pos hj_pos)])
        rw [show (bStar j)⁻¹ = (bStar k₁)⁻¹ * (bStar k₁ / bStar j) by field_simp [hbk₁_pos.ne']]
        exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hbk₁_pos.le)).trans_eq
          (by rw [Real.div_rpow hk₁_pos.le hj_pos.le, Real.rpow_neg hj_pos.le]; ring)
      have h_Icc_bound : ∑ j ∈ Finset.Icc K₁ k₁, (bStar j)⁻¹ ≤
          A₁ * (1 + 1 / (1 - q₁)) * (k₁ : ℝ) / bStar k₁ := by
        have h_sum1 : ∑ j ∈ Finset.Icc K₁ k₁, (bStar j)⁻¹ ≤
            A₁ * (bStar k₁)⁻¹ * (k₁ : ℝ) ^ q₁ * ∑ j ∈ Finset.Icc 1 k₁, (j : ℝ) ^ (-q₁) := by
          calc ∑ j ∈ Finset.Icc K₁ k₁, (bStar j)⁻¹
            _ ≤ ∑ j ∈ Finset.Icc K₁ k₁,
                  A₁ * (bStar k₁)⁻¹ * (k₁ : ℝ) ^ q₁ * (j : ℝ) ^ (-q₁) :=
                Finset.sum_le_sum hterm_le
            _ = A₁ * (bStar k₁)⁻¹ * (k₁ : ℝ) ^ q₁ *
                  ∑ j ∈ Finset.Icc K₁ k₁, (j : ℝ) ^ (-q₁) := (Finset.mul_sum _ _ _).symm
            _ ≤ A₁ * (bStar k₁)⁻¹ * (k₁ : ℝ) ^ q₁ *
                  ∑ j ∈ Finset.Icc 1 k₁, (j : ℝ) ^ (-q₁) := by gcongr
        have h_sum2 := sum_Icc_rpow_neg_le_of_lt_one hq₁_pos hq₁_lt1 (by omega : 1 ≤ k₁)
        calc ∑ j ∈ Finset.Icc K₁ k₁, (bStar j)⁻¹
          _ ≤ A₁ * (bStar k₁)⁻¹ * (k₁ : ℝ) ^ q₁ *
                ((1 + 1 / (1 - q₁)) * (k₁ : ℝ) ^ (1 - q₁)) :=
              h_sum1.trans (mul_le_mul_of_nonneg_left h_sum2 (by positivity))
          _ = A₁ * (1 + 1 / (1 - q₁)) *
                ((k₁ : ℝ) ^ q₁ * (k₁ : ℝ) ^ (1 - q₁)) / bStar k₁ := by ring
          _ = A₁ * (1 + 1 / (1 - q₁)) * (k₁ : ℝ) / bStar k₁ := by
              rw [← Real.rpow_add hk₁_pos, add_sub_cancel, Real.rpow_one]
      have h_ratio := hpsi_ratio hα₁ (bStar k₁) (hK₀_T₀ k₁ (hK₁_ge.trans hk₁_ge)) |X0 ω| hbk₁_le
      have hk₁_psi := hK₀_psi k₁ (hK₁_ge.trans hk₁_ge)
      have hxk_le : |X0 ω| / bStar k₁ * (k₁ : ℝ) ≤ 2 ^ (α + 1) * Z ω := by
        calc |X0 ω| / bStar k₁ * (k₁ : ℝ)
          _ ≤ |X0 ω| / bStar k₁ * (2 * ((bStar k₁) ^ α * (L (bStar k₁)) ^ α)) :=
              mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (abs_nonneg _) hbk₁_pos.le)
          _ = 2 * (|X0 ω| / bStar k₁ * ((bStar k₁) ^ α * (L (bStar k₁)) ^ α)) := by ring
          _ ≤ 2 * (2 ^ α * Z ω) := mul_le_mul_of_nonneg_left h_ratio two_pos.le
          _ = 2 ^ (α + 1) * Z ω := by rw [Real.rpow_add two_pos, Real.rpow_one]; ring
      calc |X0 ω| * ∑ k ∈ S, (bStar (k + K₁))⁻¹
        _ ≤ |X0 ω| * (A₁ * (1 + 1 / (1 - q₁)) * (k₁ : ℝ) / bStar k₁) :=
            mul_le_mul_of_nonneg_left (hsum_Icc.trans h_Icc_bound) (abs_nonneg _)
        _ = A₁ * (1 + 1 / (1 - q₁)) * (|X0 ω| / bStar k₁ * (k₁ : ℝ)) := by ring
        _ ≤ A₁ * (1 + 1 / (1 - q₁)) * (2 ^ (α + 1) * Z ω) :=
            mul_le_mul_of_nonneg_left hxk_le (by positivity)
        _ = C₂ * Z ω := by dsimp only [C₂]; ring
  have hf₂_sum : Summable (fun k : ℕ ↦ ∫ ω, f₂ k ω ∂μ) :=
    summable_integral_of_forall_sum_range_le hf₂_meas hf₂_nn (hmom.const_mul C₂) hf₂_bound
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hf₂_sum
  have hbk_pos : 0 < bStar (k + K₁) := hbStar_pos (by omega)
  have h_center_eq : ∫ ω, (if |X0 ω| < bStar (k + K₁) then X0 ω else 0) ∂μ =
      -∫ ω, (if bStar (k + K₁) ≤ |X0 ω| then X0 ω else 0) ∂μ := by
    have hint_lt : Integrable (fun ω ↦ if |X0 ω| < bStar (k + K₁) then X0 ω else 0) μ :=
      hX0_int.mono (((measurable_id.ite (isOpen_lt continuous_abs continuous_const).measurableSet
        measurable_const).comp_aemeasurable hX0_meas).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          by_cases h : |X0 ω| < bStar (k + K₁) <;> simp [h])
    have hint_ge : Integrable (fun ω ↦ if bStar (k + K₁) ≤ |X0 ω| then X0 ω else 0) μ :=
      hX0_int.mono (((measurable_id.ite
        (measurableSet_le measurable_const continuous_abs.measurable)
        measurable_const).comp_aemeasurable hX0_meas).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          by_cases h : bStar (k + K₁) ≤ |X0 ω| <;> simp [h])
    have hadd : (fun ω ↦ (if |X0 ω| < bStar (k + K₁) then X0 ω else 0) +
        (if bStar (k + K₁) ≤ |X0 ω| then X0 ω else 0)) = X0 := by
      ext ω; by_cases h : |X0 ω| < bStar (k + K₁)
      exacts [by simp [h, not_le.mpr h], by simp [h, not_lt.mp h]]
    have hint0 := integral_add hint_lt hint_ge
    rw [hadd, hmean0] at hint0; linarith
  change ‖(bStar (k + K₁))⁻¹ * ∫ ω, (if |X0 ω| < bStar (k + K₁) then X0 ω else 0) ∂μ‖ ≤ _
  rw [h_center_eq, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hbk_pos)]
  have h_abs_int : |∫ ω, (if bStar (k + K₁) ≤ |X0 ω| then X0 ω else 0) ∂μ| ≤
      ∫ ω, (if bStar (k + K₁) ≤ |X0 ω| then |X0 ω| else 0) ∂μ :=
    (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _ (μ := μ)).trans_eq
      (integral_congr_ae (Eventually.of_forall fun ω ↦ by
        by_cases h : bStar (k + K₁) ≤ |X0 ω| <;> simp [h]))
  calc (bStar (k + K₁))⁻¹ * |∫ ω, (if bStar (k + K₁) ≤ |X0 ω| then X0 ω else 0) ∂μ|
    _ ≤ (bStar (k + K₁))⁻¹ * ∫ ω, (if bStar (k + K₁) ≤ |X0 ω| then |X0 ω| else 0) ∂μ :=
        mul_le_mul_of_nonneg_left h_abs_int (inv_nonneg.mpr hbk_pos.le)
    _ = ∫ ω, f₂ k ω ∂μ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
          dsimp only [f₂]; by_cases h : bStar (k + K₁) ≤ |X0 ω| <;> simp [h])

end MomentAndPotterHelpers

/-! ### 3. Generalized and Classical Marcinkiewicz–Zygmund Strong Laws -/

section GeneralizedMarcinkiewiczZygmund

private lemma ae_tendsto_sum_range_div_bStar_core {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) {L Ltilde : ℝ → ℝ}
    (hconj : Asymptotics.IsDeBruijnConjugate L Ltilde)
    (hL_meas : Measurable L) (hLt_meas : Measurable Ltilde)
    (hL_nonneg : ∀ u ≥ 0, 0 ≤ L u)
    (hmean_or_lt : α < 1 ∨ (1 < α ∧ ∫ ω, X 0 ω ∂μ = 0))
    (hmom : Integrable (fun ω ↦ |X 0 ω| ^ α * (L |X 0 ω|) ^ α) μ) :
    let bStar : ℕ → ℝ := fun n ↦ Asymptotics.deBruijnRep Ltilde ((n : ℝ) ^ (1 / α))
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / bStar n) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦
        ((Finset.Icc 1 n).sup (fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊)).toReal / bStar n)
      atTop (𝓝 0)) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let g := Asymptotics.deBruijnRep Ltilde
  let bStarR : ℝ → ℝ := fun t ↦ g (t ^ (1 / α))
  let bStar : ℕ → ℝ := fun n ↦ bStarR (n : ℝ)
  have hbStar_mono : Monotone bStar := fun m n hmn ↦
    Asymptotics.monotone_deBruijnRep Ltilde
      (Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) (div_nonneg one_pos.le hα₀.le))
  have hbStar_pos : ∀ {n : ℕ}, 1 ≤ n → 0 < bStar n := fun hn ↦
    Asymptotics.deBruijnRep_pos Ltilde (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  have hbStar_top : Tendsto bStar atTop atTop :=
    ((Asymptotics.tendsto_deBruijnRep_atTop Ltilde).comp
      (tendsto_rpow_atTop (div_pos one_pos hα₀))).comp tendsto_natCast_atTop_atTop
  have hbStarR_rv :=
    isRegularlyVarying_deBruijnRep_comp_rpow hconj.isSlowlyVarying_right hLt_meas hα₀
  have hbStarR_meas : Measurable bStarR :=
    (Asymptotics.measurable_deBruijnRep Ltilde).comp (measurable_id.pow_const (1 / α))
  obtain ⟨T₀, _, hL_pos, hpsi_mono, hpsi_ratio⟩ :=
    hconj.isSlowlyVarying_left.exists_rpow_mul_potter_bounds hL_meas hα₀
  have hpsi_lim := hconj.tendsto_rpow_deBruijnRep_mul_div hL_meas hLt_meas hα₀
  have h_ev : ∃ K₀ : ℕ, 2 ≤ K₀ ∧ (∀ k ≥ K₀, T₀ ≤ bStar k) ∧
      (∀ k ≥ K₀, (k : ℝ) / 2 ≤ (bStar k) ^ α * (L (bStar k)) ^ α) := by
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and
      ((hbStar_top.eventually_ge_atTop T₀).and
        ((hpsi_lim.comp tendsto_natCast_atTop_atTop).eventually
          (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))))
    refine ⟨K₀, (hK₀ K₀ le_rfl).1, fun k hk ↦ (hK₀ k hk).2.1, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by have := (hK₀ k hk).1; omega)
    have h2 := (hK₀ k hk).2.2
    dsimp only [Function.comp_apply] at h2
    exact (le_div_iff₀ hk_pos).mp h2 |>.trans_eq' (by ring)
  obtain ⟨K₀, hK₀_ge2, hK₀_T₀, hK₀_psi⟩ := h_ev
  have hX0_meas : AEMeasurable (X 0) μ := (hident 0).aemeasurable_snd
  let Z : Ω → ℝ := fun ω ↦ |X 0 ω| ^ α * (L |X 0 ω|) ^ α
  have hZ_meas : AEMeasurable Z μ :=
    ((continuous_abs.measurable.pow_const α).mul
      ((hL_meas.comp continuous_abs.measurable).pow_const α)).comp_aemeasurable hX0_meas
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hL_nonneg _ (abs_nonneg _)) _)
  let Y : ℕ → Ω → ℝ := fun k ω ↦ if k < K₀ then 0 else X k ω / bStar k
  have hY_meas (k : ℕ) : AEMeasurable (Y k) μ := by
    by_cases hk : k < K₀
    · simp [Y, hk]
    · simp only [Y, hk, ↓reduceIte]; exact (hident k).aemeasurable_fst.div_const _
  have hindY : iIndepFun Y μ := hind.comp (fun k x ↦ if k < K₀ then 0 else x / bStar k) fun k ↦ by
    by_cases hk : k < K₀
    · simp [hk]
    · simp only [hk, ↓reduceIte]; exact measurable_id.div_const _
  have h_series1 : Summable (fun k ↦ μ.real {ω | 1 ≤ |Y k ω|}) := by
    have hW_sum := summable_measureReal_ge_of_integrable (hZ_meas.const_mul (2 ^ (α + 1)))
      (fun ω ↦ mul_nonneg (Real.rpow_nonneg two_pos.le _) (hZ_nn ω)) (hmom.const_mul (2 ^ (α + 1)))
    refine (summable_nat_add_iff K₀).mp (Summable.of_nonneg_of_le
      (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) ((summable_nat_add_iff K₀).mpr hW_sum))
    have hk_ge : K₀ ≤ k + K₀ := Nat.le_add_left K₀ k
    have hbk_pos : 0 < bStar (k + K₀) := hbStar_pos (by omega)
    have hset_Y : {ω | 1 ≤ |Y (k + K₀) ω|} = {ω | bStar (k + K₀) ≤ |X (k + K₀) ω|} := by
      ext ω; simp only [Y, not_lt.mpr hk_ge, ↓reduceIte, mem_ofPred_eq, abs_div,
        abs_of_pos hbk_pos, one_le_div hbk_pos]
    have h_ident_eq : μ.real {ω | bStar (k + K₀) ≤ |X (k + K₀) ω|} =
        μ.real {ω | bStar (k + K₀) ≤ |X 0 ω|} := by
      simpa only [measureReal_def, Set.preimage_ofPred_eq] using congrArg ENNReal.toReal
        ((hident (k + K₀)).measure_mem_eq
          (measurableSet_le measurable_const continuous_abs.measurable))
    rw [hset_Y, h_ident_eq]
    refine measureReal_mono fun ω hω ↦ ?_
    have hmul := (hK₀_psi (k + K₀) hk_ge).trans
      (hpsi_mono (bStar (k + K₀)) (hK₀_T₀ (k + K₀) hk_ge) |X 0 ω| hω)
    change ((k + K₀ : ℕ) : ℝ) / 2 ≤ 2 ^ α * Z ω at hmul
    have hpow : 2 * (2 ^ α * Z ω) = 2 ^ (α + 1) * Z ω := by
      rw [Real.rpow_add two_pos, Real.rpow_one]; ring
    change ((k + K₀ : ℕ) : ℝ) ≤ 2 ^ (α + 1) * Z ω
    linarith
  have htrunc_Y_id (k : ℕ) (hk : K₀ ≤ k) :
      IdentDistrib (fun ω ↦ if |Y k ω| < 1 then Y k ω else 0)
        (fun ω ↦ (bStar k)⁻¹ * (if |X 0 ω| < bStar k then X 0 ω else 0)) μ μ := by
    have hbk_pos : 0 < bStar k := hbStar_pos (by omega)
    let φ : ℝ → ℝ := fun x ↦ (bStar k)⁻¹ * (if |x| < bStar k then x else 0)
    have h_eq : (fun ω ↦ if |Y k ω| < 1 then Y k ω else 0) = φ ∘ X k := by
      ext ω; simp only [Y, not_lt.mpr hk, ↓reduceIte, Function.comp_apply, φ, abs_div,
        abs_of_pos hbk_pos, div_lt_one hbk_pos]
      split_ifs <;> simp [div_eq_inv_mul]
    rw [h_eq]
    exact (hident k).comp (measurable_const.mul (measurable_id.ite
      (isOpen_lt continuous_abs continuous_const).measurableSet measurable_const))
  have h_series3 : Summable (fun k ↦ ∫ ω,
      ((if |Y k ω| < 1 then Y k ω else 0) -
        ∫ ω', (if |Y k ω'| < 1 then Y k ω' else 0) ∂μ) ^ 2 ∂μ) := by
    have hvar_le (k : ℕ) : ∫ ω, ((if |Y k ω| < 1 then Y k ω else 0) -
        ∫ ω', (if |Y k ω'| < 1 then Y k ω' else 0) ∂μ) ^ 2 ∂μ ≤
        ∫ ω, (if |Y k ω| < 1 then Y k ω else 0) ^ 2 ∂μ := by
      let W := fun ω ↦ if |Y k ω| < 1 then Y k ω else 0
      have hW_meas : AEStronglyMeasurable W μ :=
        ((measurable_id.ite (isOpen_lt continuous_abs continuous_const).measurableSet
          measurable_const).comp_aemeasurable (hY_meas k)).aestronglyMeasurable
      have hW_bdd : ∀ ω, ‖W ω‖ ≤ 1 := fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [W]; split_ifs with h; exacts [h.le, by simp]
      have hW_int : Integrable W μ := Integrable.of_bound hW_meas 1 (Eventually.of_forall hW_bdd)
      have hW2_int : Integrable (fun ω ↦ W ω ^ 2) μ :=
        (MemLp.of_bound hW_meas 1 (Eventually.of_forall hW_bdd)).integrable_sq
      set m := ∫ ω', W ω' ∂μ
      have h_exp : (fun ω ↦ (W ω - m) ^ 2) = fun ω ↦ (W ω ^ 2 - 2 * m * W ω) + m ^ 2 := by
        ext ω; ring
      have hW_diff_int : Integrable (fun ω ↦ W ω ^ 2 - 2 * m * W ω) μ :=
        hW2_int.sub (hW_int.const_mul (2 * m))
      rw [h_exp, integral_add hW_diff_int (integrable_const (m ^ 2)),
        integral_sub hW2_int (hW_int.const_mul (2 * m)), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith [sq_nonneg m]
    obtain ⟨K₃, hK₃_ge, hsum3⟩ := summable_rpow_trunc_of_lt hX0_meas hα₀ two_pos hα₂
      hL_nonneg hbStar_pos hbStarR_rv hbStarR_meas hL_pos hpsi_mono hK₀_ge2 hK₀_T₀ hK₀_psi hmom
    refine (summable_nat_add_iff K₃).mp (Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hsum3)
    refine (hvar_le (k + K₃)).trans ?_
    rw [(htrunc_Y_id (k + K₃) (hK₃_ge.trans (Nat.le_add_left K₃ k))).pow.integral_eq]
    refine le_of_eq (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_))
    simp only [bStar, bStarR, g, Nat.cast_add, Real.rpow_two]
    split_ifs
    · rw [mul_pow, mul_pow, sq_abs]
    · rfl
  have h_series2 : ∃ m : ℝ, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ∫ ω, (if |Y k ω| < 1 then Y k ω else 0) ∂μ)
      atTop (𝓝 m) := by
    suffices hsum2 : Summable (fun k : ℕ ↦ ‖∫ ω, (if |Y k ω| < 1 then Y k ω else 0) ∂μ‖) by
      exact ⟨_, hsum2.of_norm.hasSum.tendsto_sum_nat⟩
    rcases hmean_or_lt with hα_lt1 | ⟨hα_gt1, hmean0⟩
    · obtain ⟨K₂, hK₂_ge, hsum2⟩ := summable_rpow_trunc_of_lt hX0_meas hα₀ one_pos hα_lt1
        hL_nonneg hbStar_pos hbStarR_rv hbStarR_meas hL_pos hpsi_mono hK₀_ge2 hK₀_T₀ hK₀_psi hmom
      refine (summable_nat_add_iff K₂).mp
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum2)
      have hbk_pos' : 0 < Asymptotics.deBruijnRep Ltilde (((k : ℝ) + (K₂ : ℝ)) ^ (1 / α)) :=
        Asymptotics.deBruijnRep_pos Ltilde (Real.rpow_pos_of_pos
          (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (Nat.cast_pos.mpr (by omega))) _)
      rw [(htrunc_Y_id (k + K₂) (hK₂_ge.trans (Nat.le_add_left K₂ k))).integral_eq,
        Real.norm_eq_abs]
      refine abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae
        (Eventually.of_forall fun ω ↦ ?_)))
      simp only [bStar, bStarR, g, Nat.cast_add, Real.rpow_one, abs_mul, abs_inv,
        abs_of_pos hbk_pos']
      split_ifs
      · rfl
      · rw [abs_zero, mul_zero]
    · obtain ⟨K₁, hK₁_ge, hsum2⟩ := series2_gt_one_summable hX0_meas
        (integrable_of_rpow_mul_slowlyVarying_integrable hX0_meas hα_gt1
          hconj.isSlowlyVarying_left hL_meas hL_nonneg hmom)
        hmean0 hα_gt1 hL_nonneg hbStar_pos hbStarR_rv hbStarR_meas hpsi_ratio
        hK₀_ge2 hK₀_T₀ hK₀_psi hmom
      refine (summable_nat_add_iff K₁).mp
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum2)
      rw [(htrunc_Y_id (k + K₁) (hK₁_ge.trans (Nat.le_add_left K₁ k))).integral_eq,
        integral_const_mul]
  have hae_sum : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / bStar n)
      atTop (𝓝 0) := by
    filter_upwards [ae_exists_tendsto_sum_range_of_threeSeries_real hY_meas hindY h_series1
      h_series2 h_series3] with ω ⟨S, hS⟩
    have hsum_X : ∃ S' : ℝ,
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N, X k ω / bStar k) atTop (𝓝 S') := by
      let c := ∑ k ∈ Finset.range K₀, X k ω / bStar k
      refine ⟨S + c, (hS.add_const c).congr' ((eventually_ge_atTop K₀).mono fun N hN ↦ ?_)⟩
      have h1 : ∑ k ∈ Finset.range N, Y k ω = ∑ k ∈ Finset.Ico K₀ N, X k ω / bStar k := by
        rw [← Finset.sum_range_add_sum_Ico (fun k ↦ Y k ω) hN,
          Finset.sum_eq_zero (fun k hk ↦ by simp [Y, Finset.mem_range.mp hk]), zero_add]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [Y, not_lt.mpr (Finset.mem_Ico.mp hk).1]
      dsimp only [c]; rw [h1, add_comm, Finset.sum_range_add_sum_Ico (fun k ↦ X k ω / bStar k) hN]
    exact tendsto_sum_range_div_atTop_of_summable_real hbStar_mono hbStar_top hsum_X
  refine ⟨hae_sum, hae_sum.mono fun _ hω ↦
    tendsto_max_abs_sum_range_div_atTop_of_tendsto_zero hbStar_mono hbStar_top hω⟩

private lemma ae_tendsto_div_deBruijn_of_bStar {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {α : ℝ} (hα₀ : 0 < α) {Ltilde : ℝ → ℝ}
    (hLt_sv : Asymptotics.IsSlowlyVarying Ltilde) (hLt_meas : Measurable Ltilde)
    (hcore : ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ f n ω / Asymptotics.deBruijnRep Ltilde ((n : ℝ) ^ (1 / α))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ f n ω / ((n : ℝ) ^ (1 / α) * Ltilde ((n : ℝ) ^ (1 / α)))) atTop (𝓝 0) := by
  have h1a : 0 < 1 / α := div_pos one_pos hα₀
  have hb_eq : (fun n : ℕ ↦ Asymptotics.deBruijnRep Ltilde ((n : ℝ) ^ (1 / α))) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / α) * Ltilde ((n : ℝ) ^ (1 / α))) :=
    (hLt_sv.isEquivalent_deBruijnRep hLt_meas).comp_tendsto
      ((tendsto_rpow_atTop h1a).comp tendsto_natCast_atTop_atTop)
  have hb_pos : ∀ᶠ n : ℕ in atTop, 0 < Asymptotics.deBruijnRep Ltilde ((n : ℝ) ^ (1 / α)) :=
    (eventually_ge_atTop 1).mono fun n hn ↦
      Asymptotics.deBruijnRep_pos Ltilde (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  have hb_rhs_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ (1 / α) * Ltilde ((n : ℝ) ^ (1 / α)) := by
    have hLt_pos := ((tendsto_rpow_atTop h1a).comp tendsto_natCast_atTop_atTop).eventually
      hLt_sv.eventually_pos
    filter_upwards [eventually_ge_atTop 1, hLt_pos] with n hn hLtn
    exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) hLtn
  filter_upwards [hcore] with ω hω
  exact tendsto_div_atTop_of_isEquivalent hb_eq.symm (hb_rhs_pos.mono fun _ h ↦ h.ne') hb_pos hω

namespace iIndepFun

/-- **Generalized Marcinkiewicz–Zygmund SLLN** for `α ∈ (1, 2)` and any measurable De Bruijn
conjugate pair `(L, Ltilde)`: if `(X_k)` are i.i.d. with mean zero and
`𝔼[|X_0|^α L(|X_0|)^α] < ∞`, then `(∑_{i < n} X_i) / (n^{1/α} Ltilde(n^{1/α})) → 0`
almost surely. -/
theorem ae_tendsto_sum_range_div_of_isDeBruijnConjugate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {L Ltilde : ℝ → ℝ}
    (hconj : Asymptotics.IsDeBruijnConjugate L Ltilde)
    (hL_meas : Measurable L) (hLt_meas : Measurable Ltilde)
    (hL_nonneg : ∀ u ≥ 0, 0 ≤ L u) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    (hmom : Integrable (fun ω ↦ |X 0 ω| ^ α * (L |X 0 ω|) ^ α) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) /
      ((n : ℝ) ^ (1 / α) * Ltilde ((n : ℝ) ^ (1 / α)))) atTop (𝓝 0) :=
  ae_tendsto_div_deBruijn_of_bStar (zero_lt_one.trans hα₁) hconj.isSlowlyVarying_right hLt_meas
    (ae_tendsto_sum_range_div_bStar_core hind hident (zero_lt_one.trans hα₁) hα₂
      hconj hL_meas hLt_meas hL_nonneg (Or.inr ⟨hα₁, hmean⟩) hmom).1

/-- Maximal partial-sum form of the **generalized Marcinkiewicz–Zygmund SLLN** for `α ∈ (1, 2)`
and any measurable De Bruijn conjugate pair `(L, Ltilde)`. -/
theorem ae_tendsto_max_abs_sum_range_div_of_isDeBruijnConjugate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {L Ltilde : ℝ → ℝ}
    (hconj : Asymptotics.IsDeBruijnConjugate L Ltilde)
    (hL_meas : Measurable L) (hLt_meas : Measurable Ltilde)
    (hL_nonneg : ∀ u ≥ 0, 0 ≤ L u) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    (hmom : Integrable (fun ω ↦ |X 0 ω| ^ α * (L |X 0 ω|) ^ α) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      ((Finset.Icc 1 n).sup (fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊)).toReal /
        ((n : ℝ) ^ (1 / α) * Ltilde ((n : ℝ) ^ (1 / α)))) atTop (𝓝 0) :=
  ae_tendsto_div_deBruijn_of_bStar (zero_lt_one.trans hα₁) hconj.isSlowlyVarying_right hLt_meas
    (ae_tendsto_sum_range_div_bStar_core hind hident (zero_lt_one.trans hα₁) hα₂
      hconj hL_meas hLt_meas hL_nonneg (Or.inr ⟨hα₁, hmean⟩) hmom).2

/-- Sub-integrable (`0 < α < 1`, no centering required) **generalized Marcinkiewicz–Zygmund
SLLN** for any measurable De Bruijn conjugate pair `(L, Ltilde)`. -/
theorem ae_tendsto_sum_range_div_of_isDeBruijnConjugate_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {L Ltilde : ℝ → ℝ}
    (hconj : Asymptotics.IsDeBruijnConjugate L Ltilde)
    (hL_meas : Measurable L) (hLt_meas : Measurable Ltilde)
    (hL_nonneg : ∀ u ≥ 0, 0 ≤ L u)
    (hmom : Integrable (fun ω ↦ |X 0 ω| ^ α * (L |X 0 ω|) ^ α) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) /
      ((n : ℝ) ^ (1 / α) * Ltilde ((n : ℝ) ^ (1 / α)))) atTop (𝓝 0) :=
  ae_tendsto_div_deBruijn_of_bStar hα₀ hconj.isSlowlyVarying_right hLt_meas
    (ae_tendsto_sum_range_div_bStar_core hind hident hα₀ (hα₁.trans one_lt_two)
      hconj hL_meas hLt_meas hL_nonneg (Or.inl hα₁) hmom).1

/-- Maximal partial-sum form of the sub-integrable (`0 < α < 1`) **generalized
Marcinkiewicz–Zygmund SLLN** for any measurable De Bruijn conjugate pair `(L, Ltilde)`. -/
theorem ae_tendsto_max_abs_sum_range_div_of_isDeBruijnConjugate_of_lt_one {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {L Ltilde : ℝ → ℝ}
    (hconj : Asymptotics.IsDeBruijnConjugate L Ltilde)
    (hL_meas : Measurable L) (hLt_meas : Measurable Ltilde)
    (hL_nonneg : ∀ u ≥ 0, 0 ≤ L u)
    (hmom : Integrable (fun ω ↦ |X 0 ω| ^ α * (L |X 0 ω|) ^ α) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      ((Finset.Icc 1 n).sup (fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊)).toReal /
        ((n : ℝ) ^ (1 / α) * Ltilde ((n : ℝ) ^ (1 / α)))) atTop (𝓝 0) :=
  ae_tendsto_div_deBruijn_of_bStar hα₀ hconj.isSlowlyVarying_right hLt_meas
    (ae_tendsto_sum_range_div_bStar_core hind hident hα₀ (hα₁.trans one_lt_two)
      hconj hL_meas hLt_meas hL_nonneg (Or.inl hα₁) hmom).2

/-- Canonical `Asymptotics.deBruijnConjugate L` form of the **generalized Marcinkiewicz–Zygmund
SLLN** for `α ∈ (1, 2)`. -/
theorem ae_tendsto_sum_range_div_deBruijn_atTop {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {L : ℝ → ℝ}
    (hL : Asymptotics.IsSlowlyVarying L) (hL_meas : Measurable L)
    (hL_nonneg : ∀ u ≥ 0, 0 ≤ L u) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    (hmom : Integrable (fun ω ↦ |X 0 ω| ^ α * (L |X 0 ω|) ^ α) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) /
      ((n : ℝ) ^ (1 / α) * Asymptotics.deBruijnConjugate L ((n : ℝ) ^ (1 / α))))
      atTop (𝓝 0) :=
  hind.ae_tendsto_sum_range_div_of_isDeBruijnConjugate hident hα₁ hα₂
    (hL.isDeBruijnConjugate_deBruijnConjugate hL_meas) hL_meas
    (Asymptotics.measurable_deBruijnConjugate L) hL_nonneg hmean hmom

/-- Canonical `Asymptotics.deBruijnConjugate L` maximal partial-sum form of the **generalized
Marcinkiewicz–Zygmund SLLN** for `α ∈ (1, 2)`. -/
theorem ae_tendsto_max_abs_sum_range_div_deBruijn_atTop {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {L : ℝ → ℝ}
    (hL : Asymptotics.IsSlowlyVarying L) (hL_meas : Measurable L)
    (hL_nonneg : ∀ u ≥ 0, 0 ≤ L u) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    (hmom : Integrable (fun ω ↦ |X 0 ω| ^ α * (L |X 0 ω|) ^ α) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      ((Finset.Icc 1 n).sup (fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊)).toReal /
        ((n : ℝ) ^ (1 / α) * Asymptotics.deBruijnConjugate L ((n : ℝ) ^ (1 / α))))
      atTop (𝓝 0) :=
  hind.ae_tendsto_max_abs_sum_range_div_of_isDeBruijnConjugate hident hα₁ hα₂
    (hL.isDeBruijnConjugate_deBruijnConjugate hL_meas) hL_meas
    (Asymptotics.measurable_deBruijnConjugate L) hL_nonneg hmean hmom

/-- Canonical `Asymptotics.deBruijnConjugate L` form of the sub-integrable (`0 < α < 1`)
**generalized Marcinkiewicz–Zygmund SLLN**. -/
theorem ae_tendsto_sum_range_div_deBruijn_atTop_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {L : ℝ → ℝ}
    (hL : Asymptotics.IsSlowlyVarying L) (hL_meas : Measurable L)
    (hL_nonneg : ∀ u ≥ 0, 0 ≤ L u)
    (hmom : Integrable (fun ω ↦ |X 0 ω| ^ α * (L |X 0 ω|) ^ α) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) /
      ((n : ℝ) ^ (1 / α) * Asymptotics.deBruijnConjugate L ((n : ℝ) ^ (1 / α))))
      atTop (𝓝 0) :=
  hind.ae_tendsto_sum_range_div_of_isDeBruijnConjugate_of_lt_one hident hα₀ hα₁
    (hL.isDeBruijnConjugate_deBruijnConjugate hL_meas) hL_meas
    (Asymptotics.measurable_deBruijnConjugate L) hL_nonneg hmom

/-- Canonical `Asymptotics.deBruijnConjugate L` maximal partial-sum form of the sub-integrable
(`0 < α < 1`) **generalized Marcinkiewicz–Zygmund SLLN**. -/
theorem ae_tendsto_max_abs_sum_range_div_deBruijn_atTop_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {L : ℝ → ℝ}
    (hL : Asymptotics.IsSlowlyVarying L) (hL_meas : Measurable L)
    (hL_nonneg : ∀ u ≥ 0, 0 ≤ L u)
    (hmom : Integrable (fun ω ↦ |X 0 ω| ^ α * (L |X 0 ω|) ^ α) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      ((Finset.Icc 1 n).sup (fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊)).toReal /
        ((n : ℝ) ^ (1 / α) * Asymptotics.deBruijnConjugate L ((n : ℝ) ^ (1 / α))))
      atTop (𝓝 0) :=
  hind.ae_tendsto_max_abs_sum_range_div_of_isDeBruijnConjugate_of_lt_one hident hα₀ hα₁
    (hL.isDeBruijnConjugate_deBruijnConjugate hL_meas) hL_meas
    (Asymptotics.measurable_deBruijnConjugate L) hL_nonneg hmom

/-- **Classical Marcinkiewicz–Zygmund SLLN** (`1 ≤ α < 2`): if `(X_k)` are i.i.d. with mean
zero and `𝔼[|X_0|^α] < ∞`, then `(∑_{i < n} X_i) / n^{1/α} → 0` almost surely. -/
theorem ae_tendsto_sum_range_div_rpow_atTop {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α < 2) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    (hmom : Integrable (fun ω ↦ |X 0 ω| ^ α) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ^ (1 / α))
      atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hα₁ with rfl | hα_gt1
  · have hX0_int : Integrable (X 0) μ :=
      (hmom.congr (Eventually.of_forall fun ω ↦ Real.rpow_one |X 0 ω|)).mono'
        (hident 0).aemeasurable_snd.aestronglyMeasurable (Eventually.of_forall fun _ ↦ le_rfl)
    have hlaw := strong_law_ae X hX0_int (fun _ _ h ↦ hind.indepFun h) hident
    rw [hmean] at hlaw
    filter_upwards [hlaw] with ω hω
    simpa [div_one, Real.rpow_one, smul_eq_mul, inv_mul_eq_div] using hω
  · simpa only [inv_one, mul_one] using hind.ae_tendsto_sum_range_div_of_isDeBruijnConjugate
      hident hα_gt1 hα₂ (Asymptotics.isDeBruijnConjugate_const one_pos) measurable_const
      measurable_const (fun _ _ ↦ zero_le_one) hmean (by simpa [Real.one_rpow, mul_one] using hmom)

/-- Maximal partial-sum form of the **classical Marcinkiewicz–Zygmund SLLN** (`1 ≤ α < 2`). -/
theorem ae_tendsto_max_abs_sum_range_div_rpow_atTop {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α < 2) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    (hmom : Integrable (fun ω ↦ |X 0 ω| ^ α) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      ((Finset.Icc 1 n).sup (fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊)).toReal /
        (n : ℝ) ^ (1 / α)) atTop (𝓝 0) := by
  filter_upwards [hind.ae_tendsto_sum_range_div_rpow_atTop hident hα₁ hα₂ hmean hmom] with ω hω
  exact tendsto_max_abs_sum_range_div_atTop_of_tendsto_zero
    (fun _ _ hmn ↦ Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hmn)
      (div_nonneg one_pos.le (zero_lt_one.trans_le hα₁).le))
    ((tendsto_rpow_atTop (div_pos one_pos (zero_lt_one.trans_le hα₁))).comp
      tendsto_natCast_atTop_atTop) hω

/-- Sub-integrable (`0 < α < 1`) **classical Marcinkiewicz–Zygmund SLLN** (no mean
assumption). -/
theorem ae_tendsto_sum_range_div_rpow_atTop_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hmom : Integrable (fun ω ↦ |X 0 ω| ^ α) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ^ (1 / α))
      atTop (𝓝 0) := by
  simpa only [inv_one, mul_one] using
    hind.ae_tendsto_sum_range_div_of_isDeBruijnConjugate_of_lt_one hident hα₀ hα₁
      (Asymptotics.isDeBruijnConjugate_const one_pos) measurable_const measurable_const
      (fun _ _ ↦ zero_le_one) (by simpa [Real.one_rpow, mul_one] using hmom)

/-- Maximal partial-sum form of the sub-integrable (`0 < α < 1`) **classical
Marcinkiewicz–Zygmund SLLN**. -/
theorem ae_tendsto_max_abs_sum_range_div_rpow_atTop_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hmom : Integrable (fun ω ↦ |X 0 ω| ^ α) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      ((Finset.Icc 1 n).sup (fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊)).toReal /
        (n : ℝ) ^ (1 / α)) atTop (𝓝 0) := by
  filter_upwards [hind.ae_tendsto_sum_range_div_rpow_atTop_of_lt_one hident hα₀ hα₁ hmom]
    with ω hω
  exact tendsto_max_abs_sum_range_div_atTop_of_tendsto_zero
    (fun _ _ hmn ↦ Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hmn)
      (div_nonneg one_pos.le hα₀.le))
    ((tendsto_rpow_atTop (div_pos one_pos hα₀)).comp tendsto_natCast_atTop_atTop) hω

/-- Arbitrary-mean centered form of the **classical Marcinkiewicz–Zygmund SLLN**
(`1 ≤ α < 2`): if `(X_k)` are i.i.d. with `𝔼[|X_0|^α] < ∞`, then
`(∑_{i < n} (X_i(ω) - 𝔼[X_0])) / n^{1/α} → 0` almost surely. -/
theorem ae_tendsto_sum_range_sub_div_rpow_atTop {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α < 2) (hmom : Integrable (fun ω ↦ |X 0 ω| ^ α) μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) / (n : ℝ) ^ (1 / α))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let m := ∫ ω', X 0 ω' ∂μ
  let Y : ℕ → Ω → ℝ := fun k ω ↦ X k ω - m
  have hindY : iIndepFun Y μ :=
    hind.comp (fun _ x ↦ x - m) fun _ ↦ measurable_id.sub measurable_const
  have hidentY (k : ℕ) : IdentDistrib (Y k) (Y 0) μ μ :=
    (hident k).comp (measurable_id.sub measurable_const)
  have hX0_int : Integrable (X 0) μ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hmom)
      (hident 0).aemeasurable_snd.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    by_cases h1 : |X 0 ω| ≤ 1
    · linarith [Real.rpow_nonneg (abs_nonneg (X 0 ω)) α]
    · have hle : |X 0 ω| ≤ |X 0 ω| ^ α := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (not_le.mp h1).le hα₁
      linarith
  have hmeanY : ∫ ω, Y 0 ω ∂μ = 0 := by simp [Y, m, integral_sub hX0_int (integrable_const m)]
  have hmomY : Integrable (fun ω ↦ |Y 0 ω| ^ α) μ :=
    ((hmom.add (integrable_const (|m| ^ α))).const_mul ((2 : ℝ) ^ α)).mono'
      (((continuous_abs.measurable.pow_const α).comp_aemeasurable
        ((hidentY 0).aemeasurable_snd)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) (zero_lt_one.trans_le hα₁).le).trans
          (rpow_add_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) (zero_lt_one.trans_le hα₁)))
  exact hindY.ae_tendsto_sum_range_div_rpow_atTop hidentY hα₁ hα₂ hmeanY hmomY

end iIndepFun

end GeneralizedMarcinkiewiczZygmund

end ProbabilityTheory
