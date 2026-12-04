/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.ZeroFree
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Higher logarithmic derivatives of Dedekind zeta functions

Termwise higher differentiation of Gauss' digamma series, the archimedean gamma factor, and the
Hadamard partial-fraction expansion of `ξ'/ξ(s, 1)`, together with the rotated higher-derivative
positivity inequality for `-ζ_K'/ζ_K`:

* `iteratedDeriv_digamma_eq_tsum` and `norm_iteratedDeriv_logDeriv_heckeGammaFactor_le`:
  termwise differentiation and uniform norm bounds for the archimedean gamma factor.
* `summable_heckeZeroMult_div_sub_pow` and `iteratedDeriv_logDeriv_entireHeckeL_one`:
  termwise differentiation of the Hadamard partial-fraction expansion on `Re s > 1`.
* `higherVonMangoldtSum`, `higherGammaZeroError`, `rotated_higherVonMangoldtSum_nonneg`,
  `higherVonMangoldtSum_eq`, and `norm_higherGammaZeroError_le`.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain Metric NumberField NumberField.InfinitePlace Set Topology
open scoped ComplexConjugate nonZeroDivisors NumberField

namespace TauCeti.LFunctions

/-! ### 1. Elementary higher-derivative identities -/

/-- `iteratedDeriv k (fun w ↦ (w - a)⁻¹) z = (-1)^k * k! / (z - a)^(k + 1)` for `z ≠ a`. -/
private theorem iteratedDeriv_inv_sub (k : ℕ) {z a : ℂ} (h : z ≠ a) :
    iteratedDeriv k (fun w : ℂ ↦ (w - a)⁻¹) z =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) / (z - a) ^ (k + 1) := by
  induction k generalizing z with
  | zero => simp [div_eq_mul_inv]
  | succ k ih =>
    have hev : iteratedDeriv k (fun w : ℂ ↦ (w - a)⁻¹) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (-1 : ℂ) ^ k * (k.factorial : ℂ) * ((w - a) ^ (k + 1))⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds h] with w hw
      rw [ih hw, div_eq_mul_inv]
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hpow : HasDerivAt (fun w : ℂ ↦ (w - a) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (z - a) ^ k) z := by
      have h1 := ((hasDerivAt_id z).sub_const a).fun_pow (k + 1)
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have hne : (z - a) ^ (k + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
    have hinv : HasDerivAt (fun w : ℂ ↦ ((w - a) ^ (k + 1))⁻¹)
        (-(((k + 1 : ℕ) : ℂ) * (z - a) ^ k) / ((z - a) ^ (k + 1)) ^ 2) z := hpow.fun_inv hne
    have hmul := hinv.const_mul ((-1 : ℂ) ^ k * (k.factorial : ℂ))
    rw [hmul.deriv]
    have hza : z - a ≠ 0 := sub_ne_zero.mpr h
    have hfact : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfact, pow_succ, pow_succ]
    field_simp [hza]
    ring

/-- Higher derivative under scaling by `1/2`: `iteratedDeriv k (w ↦ f (w / 2)) z`. -/
private theorem iteratedDeriv_comp_div_two (f : ℂ → ℂ) (k : ℕ) (z : ℂ)
    (hf : DifferentiableOn ℂ f {w : ℂ | 0 < w.re}) (hz : 0 < z.re) :
    iteratedDeriv k (fun w : ℂ ↦ f (w / 2)) z = (2 : ℂ)⁻¹ ^ k * iteratedDeriv k f (z / 2) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : iteratedDeriv k (fun w : ℂ ↦ f (w / 2)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (2 : ℂ)⁻¹ ^ k * iteratedDeriv k f (w / 2) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact ih w hw
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hz2 : 0 < (z / 2).re := by simp [hz]
    have hdiff_k : DifferentiableAt ℂ (iteratedDeriv k f) (z / 2) := by
      have hcd := (hf.analyticOnNhd hopen).contDiffOn (n := (k + 1 : ℕ)) hopen.uniqueDiffOn
      have h1 := (hcd.differentiableOn_iteratedDerivWithin (m := k)
        (Nat.cast_lt.mpr k.lt_succ_self) hopen.uniqueDiffOn (z / 2) hz2).differentiableAt
        (hopen.mem_nhds hz2)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hz2] with w hw
      exact (iteratedDerivWithin_of_isOpen hopen hw).symm
    have hcomp : HasDerivAt (fun w : ℂ ↦ iteratedDeriv k f (w / 2))
        (deriv (iteratedDeriv k f) (z / 2) * (2 : ℂ)⁻¹) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ w / 2) (2 : ℂ)⁻¹ z := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const (2 : ℂ)⁻¹
      exact hdiff_k.hasDerivAt.comp z h1
    rw [(hcomp.const_mul ((2 : ℂ)⁻¹ ^ k)).deriv, iteratedDeriv_succ, pow_succ]
    ring

/-- Higher derivative under translation `w ↦ f (w + c)`. -/
private theorem iteratedDeriv_comp_add_const (f : ℂ → ℂ) (c : ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w : ℂ ↦ f (w + c)) z = iteratedDeriv k f (z + c) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun w : ℂ ↦ f (w + c)) =
      fun w ↦ iteratedDeriv k f (w + c) from funext ih,
      deriv_comp_add_const, iteratedDeriv_succ]

/-- Telescoping upper bound `∑' n : ℕ, ((n : ℝ) + 1)⁻¹ ^ 2 ≤ 2`. -/
private theorem tsum_inv_nat_add_one_sq_le_two :
    ∑' n : ℕ, (((n : ℝ) + 1)⁻¹) ^ 2 ≤ 2 := by
  have hsum_all : Summable (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ 2) := by
    have h1 := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))
    rw [← summable_nat_add_iff 1] at h1
    exact h1.congr fun n ↦ by push_cast; rw [one_div, inv_pow]
  rw [hsum_all.tsum_eq_zero_add]
  have h0 : (((0 : ℕ) : ℝ) + 1)⁻¹ ^ 2 = 1 := by norm_num
  rw [h0]
  have htele_has : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ,
          ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
            1 - 1 / ((N : ℝ) + 1) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
      simp_rw [hpart]
      have ht0 : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub ht0
    · intro n
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
      have := one_div_le_one_div_of_le h1 h2
      linarith
  have hle : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) + 1)⁻¹ ^ 2 ≤
      1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := fun n ↦ by
    push_cast
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have heq : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) =
        1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      field_simp [h1.ne', h2.ne']
      ring
    rw [heq, inv_pow, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  have hsum_shift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + 1)⁻¹ ^ 2) :=
    (summable_nat_add_iff 1).mpr hsum_all
  have hbound : ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1)⁻¹ ^ 2 ≤ 1 :=
    (hsum_shift.tsum_le_tsum hle htele_has.summable).trans_eq htele_has.tsum_eq
  linarith

/-! ### 2. Higher derivatives of `digamma` and `logDeriv (heckeGammaFactor 1)` -/

/-- Termwise higher derivative of `Complex.digamma` on `Re s > 0` for `k ≥ 1`. -/
theorem iteratedDeriv_digamma_eq_tsum {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 0 < s.re) :
    iteratedDeriv k Complex.digamma s =
      (-1 : ℂ) ^ (k + 1) * (k.factorial : ℂ) * ∑' n : ℕ, ((s + (n : ℂ)) ^ (k + 1))⁻¹ := by
  set U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hne : ∀ (n : ℕ) {w : ℂ}, w ∈ U → w + (n : ℂ) ≠ 0 := fun n w hw h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [show 0 < w.re from hw, Nat.cast_nonneg (α := ℝ) n]
  have heqOn : EqOn Complex.digamma
      (fun w : ℂ ↦ (-Real.eulerMascheroniConstant : ℂ) +
        ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + (n : ℂ)))) U := by
    intro w hw
    refine Complex.digamma_eq_gaussSeries fun m hm ↦ ?_
    exact hne m hw (by linear_combination hm)
  have hterm_deriv : ∀ (n j : ℕ) {w : ℂ}, 1 ≤ j → w ∈ U →
      iteratedDerivWithin j (fun z : ℂ ↦ 1 / ((n : ℂ) + 1) - 1 / (z + (n : ℂ))) U w =
        (-1 : ℂ) ^ (j + 1) * (j.factorial : ℂ) / (w + (n : ℂ)) ^ (j + 1) := by
    intro n j w hj hw
    rw [iteratedDerivWithin_of_isOpen hU hw]
    have h1 : (fun z : ℂ ↦ 1 / ((n : ℂ) + 1) - 1 / (z + (n : ℂ))) =
        fun z : ℂ ↦ 1 / ((n : ℂ) + 1) + -(z - -(n : ℂ))⁻¹ := by
      funext z; simp [one_div, sub_eq_add_neg]
    rw [h1, iteratedDeriv_const_add hj, iteratedDeriv_fun_neg,
      iteratedDeriv_inv_sub j (fun h ↦ hne n hw (by linear_combination h))]
    rw [sub_neg_eq_add, pow_succ]
    ring
  have hloc : ∀ j, 1 ≤ j → j ≤ k →
      SummableLocallyUniformlyOn
        (fun n : ℕ ↦ iteratedDerivWithin j
          (fun z : ℂ ↦ 1 / ((n : ℂ) + 1) - 1 / (z + (n : ℂ))) U) U := by
    intro j hj _
    refine SummableLocallyUniformlyOn.of_locally_bounded_eventually hU fun C hCU hC ↦ ?_
    refine ⟨fun n : ℕ ↦ (j.factorial : ℝ) / (n : ℝ) ^ 2, ?_, ?_⟩
    · exact ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left
        (j.factorial : ℝ)).congr fun n ↦ by rw [one_div, div_eq_mul_inv]
    · rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn w hw
      rw [hterm_deriv n j hj (hCU hw), norm_div, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, Complex.norm_natCast, norm_pow]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hw_norm : (n : ℝ) ≤ ‖w + (n : ℂ)‖ := by
        have h := Complex.re_le_norm (w + (n : ℂ))
        simp only [Complex.add_re, Complex.natCast_re] at h
        linarith [show 0 < w.re from hCU hw]
      have hpow_ge : (n : ℝ) ^ 2 ≤ ‖w + (n : ℂ)‖ ^ (j + 1) := by
        calc (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (j + 1) := pow_le_pow_right₀ hn1 (by omega)
          _ ≤ ‖w + (n : ℂ)‖ ^ (j + 1) := pow_le_pow_left₀ hn_pos.le hw_norm _
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow_ge
  have hdiff_terms : ∀ (n j : ℕ) (w : ℂ), j ≤ k → w ∈ U →
      DifferentiableAt ℂ
        (iteratedDerivWithin j (fun z : ℂ ↦ 1 / ((n : ℂ) + 1) - 1 / (z + (n : ℂ))) U) w := by
    intro n j w _ hw
    have hf_diff : DifferentiableOn ℂ
        (fun z : ℂ ↦ 1 / ((n : ℂ) + 1) - 1 / (z + (n : ℂ))) U := fun z hz ↦
      ((differentiableAt_const _).fun_sub ((differentiableAt_const _).fun_div
        (differentiableAt_id.add_const (n : ℂ)) (hne n hz))).differentiableWithinAt
    have hcd := (hf_diff.analyticOnNhd hU).contDiffOn (n := (j + 1 : ℕ)) hU.uniqueDiffOn
    exact (hcd.differentiableOn_iteratedDerivWithin (m := j)
      (Nat.cast_lt.mpr j.lt_succ_self) hU.uniqueDiffOn w hw).differentiableAt (hU.mem_nhds hw)
  have h1 : iteratedDeriv k Complex.digamma s =
      iteratedDerivWithin k (fun w : ℂ ↦ (-Real.eulerMascheroniConstant : ℂ) +
        ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + (n : ℂ)))) U s := by
    rw [← iteratedDerivWithin_of_isOpen hU hs]
    exact iteratedDerivWithin_congr heqOn hs
  rw [h1, iteratedDerivWithin_of_isOpen hU hs, iteratedDeriv_const_add hk,
    ← iteratedDerivWithin_of_isOpen hU hs,
    iteratedDerivWithin_tsum k hU hs (fun t _ ↦ Complex.summable_gaussSeries t) hloc hdiff_terms]
  have hrew : (fun n : ℕ ↦
        iteratedDerivWithin k (fun z : ℂ ↦ 1 / ((n : ℂ) + 1) - 1 / (z + (n : ℂ))) U s) =
      fun n : ℕ ↦ (-1 : ℂ) ^ (k + 1) * (k.factorial : ℂ) * ((s + (n : ℂ)) ^ (k + 1))⁻¹ := by
    funext n
    rw [hterm_deriv n k hk hs, div_eq_mul_inv]
  rw [hrew, tsum_mul_left]

/-- Uniform bound on `r^m / (m - 1)! * ‖iteratedDeriv (m - 1) (logDeriv (heckeGammaFactor 1)) s‖`
for `m ≥ 2`, `0 < r ≤ 1`, and `s = (1 + r) + i u`. -/
theorem norm_iteratedDeriv_logDeriv_heckeGammaFactor_le {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (u : ℝ) :
    (r ^ m / ((m - 1).factorial : ℝ)) *
        ‖iteratedDeriv (m - 1) (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter K)))
          (((1 + r : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤
      8 * (Module.finrank ℚ K : ℝ) * r ^ 2 * (1 / 2 : ℝ) ^ m := by
  set k : ℕ := m - 1
  have hk1 : 1 ≤ k := by omega
  have hkm : k + 1 = m := by omega
  set s : ℂ := ((1 + r : ℝ) : ℂ) + (u : ℂ) * I
  have hs_re : s.re = 1 + r := by simp [s]
  set U : Set ℂ := {w : ℂ | 1 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s ∈ U := by change 1 < s.re; linarith
  have hU_nat : ∀ w ∈ U, ∀ n : ℕ, w ≠ -(n : ℂ) := fun w hw n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [show 1 < w.re from hw, Nat.cast_nonneg (α := ℝ) n]
  have hdig_diff : DifferentiableOn ℂ Complex.digamma {w : ℂ | 0 < w.re} := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (-Real.eulerMascheroniConstant : ℂ) +
        ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + (n : ℂ)))) w := by
      have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hloc : SummableLocallyUniformlyOn
          (fun n : ℕ ↦ derivWithin (fun z : ℂ ↦ 1 / ((n : ℂ) + 1) - 1 / (z + (n : ℂ)))
            {z : ℂ | 0 < z.re}) {z : ℂ | 0 < z.re} := by
        refine SummableLocallyUniformlyOn.of_locally_bounded_eventually hopen fun C hCU _ ↦ ?_
        refine ⟨fun n : ℕ ↦ 1 / (n : ℝ) ^ 2,
          Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)), ?_⟩
        rw [Nat.cofinite_eq_atTop]
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn z hz
        have hzn : z + (n : ℂ) ≠ 0 := fun h0 ↦ by
          have := congrArg Complex.re h0
          simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
          linarith [show 0 < z.re from hCU hz, Nat.cast_nonneg (α := ℝ) n]
        have hd : derivWithin (fun y : ℂ ↦ 1 / ((n : ℂ) + 1) - 1 / (y + (n : ℂ)))
            {z : ℂ | 0 < z.re} z = ((z + (n : ℂ)) ^ 2)⁻¹ := by
          rw [derivWithin_of_isOpen hopen (hCU hz)]
          have h2 : HasDerivAt (fun y : ℂ ↦ 1 / ((n : ℂ) + 1) - 1 / (y + (n : ℂ)))
              (0 - -(1 : ℂ) / (z + (n : ℂ)) ^ 2) z := by
            refine (hasDerivAt_const z _).sub ?_
            simpa [one_div] using ((hasDerivAt_id z).add_const (n : ℂ)).fun_inv hzn
          rw [h2.deriv]; ring
        rw [hd, norm_inv, norm_pow, one_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hz_norm : (n : ℝ) ≤ ‖z + (n : ℂ)‖ := by
          have := Complex.re_le_norm (z + (n : ℂ))
          simp only [Complex.add_re, Complex.natCast_re] at this
          linarith [show 0 < z.re from hCU hz]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hn_pos.le hz_norm 2)
      have hne_U : ∀ (n : ℕ) (z : ℂ), z ∈ {z : ℂ | 0 < z.re} → z + (n : ℂ) ≠ 0 :=
        fun n z hz h0 ↦ by
          have := congrArg Complex.re h0
          simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
          linarith [show 0 < z.re from hz, Nat.cast_nonneg (α := ℝ) n]
      have hderiv : HasDerivAt
          (fun z : ℂ ↦ ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + (n : ℂ))))
          (∑' n : ℕ, derivWithin (fun z : ℂ ↦ 1 / ((n : ℂ) + 1) - 1 / (z + (n : ℂ)))
            {z : ℂ | 0 < z.re} w) w := by
        obtain ⟨g, hg⟩ := hloc
        have htd : TendstoLocallyUniformlyOn
            (fun F : Finset ℕ ↦ fun z : ℂ ↦
              ∑ n ∈ F, derivWithin (fun y : ℂ ↦ 1 / ((n : ℂ) + 1) - 1 / (y + (n : ℂ)))
                {z : ℂ | 0 < z.re} z)
            (fun z : ℂ ↦ ∑' n : ℕ,
              derivWithin (fun y : ℂ ↦ 1 / ((n : ℂ) + 1) - 1 / (y + (n : ℂ)))
                {z : ℂ | 0 < z.re} z)
            atTop {z : ℂ | 0 < z.re} := by
          exact (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hg).congr_right
            fun _ hb ↦ (hg.tsum_eqOn hb).symm
        exact hasDerivAt_of_tendstoLocallyUniformlyOn hopen htd
          (Filter.Eventually.of_forall fun F z hz ↦ HasDerivAt.fun_sum fun n _ ↦ by
            have hd : DifferentiableAt ℂ
                (fun y : ℂ ↦ 1 / ((n : ℂ) + 1) - 1 / (y + (n : ℂ))) z :=
              (differentiableAt_const _).fun_sub ((differentiableAt_const _).fun_div
                (differentiableAt_id.add_const (n : ℂ)) (hne_U n z hz))
            exact (hd.differentiableWithinAt.hasDerivWithinAt.hasDerivAt (hopen.mem_nhds hz)))
          (fun z _ ↦ (Complex.summable_gaussSeries z).hasSum) hw
      exact (differentiableAt_const _).add hderiv.differentiableAt
    have hev : Complex.digamma =ᶠ[𝓝 w] fun z : ℂ ↦ (-Real.eulerMascheroniConstant : ℂ) +
        ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + (n : ℂ))) := by
      have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds hw] with z hz
      refine Complex.digamma_eq_gaussSeries fun n hn ↦ ?_
      have := congrArg Complex.re hn
      simp only [Complex.neg_re, Complex.natCast_re] at this
      linarith [show 0 < z.re from hz, Nat.cast_nonneg (α := ℝ) n]
    exact (h1.congr_of_eventuallyEq hev).differentiableWithinAt
  -- Common summable bound: for any `w` with `1 + r ≤ w.re`,
  -- `r^m * ‖∑' n, ((w + n)^m)⁻¹‖ ≤ 8 * r^2 * (1/2)^m`.
  have htsum_bd : ∀ (c : ℝ) (w : ℂ), (1 : ℝ) ≤ c → 1 + r ≤ w.re →
      r ^ m * ‖∑' n : ℕ, ((w + (c * (n : ℝ) : ℂ)) ^ m)⁻¹‖ ≤ 8 * r ^ 2 * (1 / 2 : ℝ) ^ m := by
    intro c w hc hw_re
    have hpt : ∀ n : ℕ, r ^ m * ‖((w + (c * (n : ℝ) : ℂ)) ^ m)⁻¹‖ ≤
        4 * r ^ 2 * (1 / 2 : ℝ) ^ m * (((n : ℝ) + 1)⁻¹) ^ 2 := by
      intro n
      rw [norm_inv, norm_pow]
      have hwn : 1 + r + (n : ℝ) ≤ ‖w + (c * (n : ℝ) : ℂ)‖ := by
        have h1 := Complex.re_le_norm (w + (c * (n : ℝ) : ℂ))
        have h2 : (w + (c * (n : ℝ) : ℂ)).re = w.re + c * (n : ℝ) := by simp
        rw [h2] at h1
        have hcn : (n : ℝ) ≤ c * (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      have hpos1 : (0 : ℝ) < 1 + r + (n : ℝ) := by positivity
      have hhalf : r / (1 + r + (n : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hpos1 (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hinv_le : (1 + r + (n : ℝ))⁻¹ ≤ ((n : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      have hrat_le : r / ‖w + (c * (n : ℝ) : ℂ)‖ ≤ r / (1 + r + (n : ℝ)) :=
        div_le_div_of_nonneg_left hr0.le hpos1 hwn
      have hrat_nn : 0 ≤ r / ‖w + (c * (n : ℝ) : ℂ)‖ := by positivity
      have hpow_split : (r / (1 + r + (n : ℝ))) ^ m =
          (r / (1 + r + (n : ℝ))) ^ (m - 2) * (r / (1 + r + (n : ℝ))) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hm]
      have hhalf_pow : (1 / 2 : ℝ) ^ (m - 2) = 4 * (1 / 2 : ℝ) ^ m := by
        have hm2 : m = (m - 2) + 2 := (Nat.sub_add_cancel hm).symm
        conv_rhs => rw [hm2, pow_add]
        norm_num
        ring
      calc r ^ m * (‖w + (c * (n : ℝ) : ℂ)‖ ^ m)⁻¹
          = (r / ‖w + (c * (n : ℝ) : ℂ)‖) ^ m := by rw [div_pow, div_eq_mul_inv]
        _ ≤ (r / (1 + r + (n : ℝ))) ^ m := pow_le_pow_left₀ hrat_nn hrat_le m
        _ = (r / (1 + r + (n : ℝ))) ^ (m - 2) * (r / (1 + r + (n : ℝ))) ^ 2 := hpow_split
        _ ≤ (1 / 2 : ℝ) ^ (m - 2) * (r * ((n : ℝ) + 1)⁻¹) ^ 2 := by
            refine mul_le_mul (pow_le_pow_left₀ (by positivity) hhalf _) ?_ (by positivity)
              (by positivity)
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left hinv_le hr0.le
        _ = 4 * r ^ 2 * (1 / 2 : ℝ) ^ m * (((n : ℝ) + 1)⁻¹) ^ 2 := by
            rw [hhalf_pow, mul_pow]; ring
    have hdom : Summable (fun n : ℕ ↦ 4 * r ^ 2 * (1 / 2 : ℝ) ^ m * (((n : ℝ) + 1)⁻¹) ^ 2) := by
      have h1 := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))
      rw [← summable_nat_add_iff 1] at h1
      exact (h1.mul_left _).congr fun n ↦ by push_cast; rw [one_div, inv_pow]
    have hsum_norm : Summable (fun n : ℕ ↦ r ^ m * ‖((w + (c * (n : ℝ) : ℂ)) ^ m)⁻¹‖) :=
      hdom.of_nonneg_of_le (fun _ ↦ by positivity) hpt
    have hsum_raw : Summable (fun n : ℕ ↦ ‖((w + (c * (n : ℝ) : ℂ)) ^ m)⁻¹‖) := by
      simpa [inv_mul_cancel_left₀ (pow_ne_zero m hr0.ne')] using hsum_norm.mul_left (r ^ m)⁻¹
    calc r ^ m * ‖∑' n : ℕ, ((w + (c * (n : ℝ) : ℂ)) ^ m)⁻¹‖
        ≤ r ^ m * ∑' n : ℕ, ‖((w + (c * (n : ℝ) : ℂ)) ^ m)⁻¹‖ := by
          gcongr; exact norm_tsum_le_tsum_norm hsum_raw
      _ = ∑' n : ℕ, r ^ m * ‖((w + (c * (n : ℝ) : ℂ)) ^ m)⁻¹‖ := tsum_mul_left.symm
      _ ≤ ∑' n : ℕ, 4 * r ^ 2 * (1 / 2 : ℝ) ^ m * (((n : ℝ) + 1)⁻¹) ^ 2 :=
          hsum_norm.tsum_le_tsum hpt hdom
      _ = 4 * r ^ 2 * (1 / 2 : ℝ) ^ m * ∑' n : ℕ, (((n : ℝ) + 1)⁻¹) ^ 2 := tsum_mul_left
      _ ≤ 4 * r ^ 2 * (1 / 2 : ℝ) ^ m * 2 := by
          gcongr; exact tsum_inv_nat_add_one_sq_le_two
      _ = 8 * r ^ 2 * (1 / 2 : ℝ) ^ m := by ring
  -- Bound each of the three gamma factors `logDeriv Gammaℝ`, `logDeriv Gammaℝ (· + 1)`,
  -- and `logDeriv Gammaℂ`.
  have hbd_R1 : (r ^ m / (k.factorial : ℝ)) * ‖iteratedDeriv k (logDeriv Gammaℝ) s‖ ≤
      8 * r ^ 2 * (1 / 2 : ℝ) ^ m := by
    have hev : logDeriv Gammaℝ =ᶠ[𝓝 s] fun w : ℂ ↦
        Complex.digamma (w / 2) / 2 - (Real.log Real.pi : ℂ) / 2 := by
      filter_upwards [hU.mem_nhds hsU] with w hw
      exact Complex.logDeriv_Gammaℝ fun n h ↦ hU_nat w hw (2 * n) (by push_cast; exact h)
    have hdiff : iteratedDeriv k (logDeriv Gammaℝ) s =
        iteratedDeriv k (fun w : ℂ ↦ -(Real.log Real.pi : ℂ) / 2 +
          (2 : ℂ)⁻¹ * Complex.digamma (w / 2)) s := by
      have hev' : logDeriv Gammaℝ =ᶠ[𝓝 s] fun w : ℂ ↦
          -(Real.log Real.pi : ℂ) / 2 + (2 : ℂ)⁻¹ * Complex.digamma (w / 2) := by
        filter_upwards [hev] with w hw; rw [hw]; ring
      exact hev'.iteratedDeriv_eq k
    rw [hdiff, iteratedDeriv_const_add hk1, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_div_two _ k s hdig_diff (by linarith),
      iteratedDeriv_digamma_eq_tsum hk1 (by simp [hs_re]; linarith)]
    have hpull : (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ ^ k *
        ((-1 : ℂ) ^ (k + 1) * (k.factorial : ℂ) * ∑' n : ℕ, ((s / 2 + (n : ℂ)) ^ (k + 1))⁻¹)) =
        (-1 : ℂ) ^ (k + 1) * (k.factorial : ℂ) *
          ∑' n : ℕ, ((s + ((2 : ℝ) * (n : ℝ) : ℂ)) ^ m)⁻¹ := by
      have h2k : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ k = (2 : ℂ)⁻¹ ^ m := by rw [← pow_succ', hkm]
      rw [← mul_assoc, ← mul_assoc, h2k, mul_assoc _ _ (tsum _),
        show (2 : ℂ)⁻¹ ^ m * ((-1 : ℂ) ^ (k + 1) * (k.factorial : ℂ) *
          ∑' n : ℕ, ((s / 2 + (n : ℂ)) ^ (k + 1))⁻¹) =
          (-1 : ℂ) ^ (k + 1) * (k.factorial : ℂ) *
            ((2 : ℂ)⁻¹ ^ m * ∑' n : ℕ, ((s / 2 + (n : ℂ)) ^ m)⁻¹) by rw [hkm]; ring,
        ← tsum_mul_left]
      congr 1
      refine tsum_congr fun n ↦ ?_
      rw [← inv_pow, ← inv_pow, ← mul_pow]
      congr 1
      rw [← mul_inv]
      congr 1
      push_cast
      ring
    rw [hpull, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    have hcancel : (r ^ m / (k.factorial : ℝ)) *
        ((k.factorial : ℝ) * ‖∑' n : ℕ, ((s + ((2 : ℝ) * (n : ℝ) : ℂ)) ^ m)⁻¹‖) =
        r ^ m * ‖∑' n : ℕ, ((s + ((2 : ℝ) * (n : ℝ) : ℂ)) ^ m)⁻¹‖ := by
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    rw [hcancel]
    exact htsum_bd 2 s (by norm_num) (by linarith)
  have hbd_R2 : (r ^ m / (k.factorial : ℝ)) *
      ‖iteratedDeriv k (fun w : ℂ ↦ logDeriv Gammaℝ (w + 1)) s‖ ≤
      8 * r ^ 2 * (1 / 2 : ℝ) ^ m := by
    rw [iteratedDeriv_comp_add_const]
    have hs1U : s + 1 ∈ U := by change 1 < (s + 1).re; simp [hs_re]; linarith
    have hev : logDeriv Gammaℝ =ᶠ[𝓝 (s + 1)] fun w : ℂ ↦
        -(Real.log Real.pi : ℂ) / 2 + (2 : ℂ)⁻¹ * Complex.digamma (w / 2) := by
      filter_upwards [hU.mem_nhds hs1U] with w hw
      rw [Complex.logDeriv_Gammaℝ fun n h ↦ hU_nat w hw (2 * n) (by push_cast; exact h)]
      ring
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_add hk1, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_div_two _ k (s + 1) hdig_diff (by simp [hs_re]; linarith),
      iteratedDeriv_digamma_eq_tsum hk1 (by simp [hs_re]; linarith)]
    have hpull : (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ ^ k *
        ((-1 : ℂ) ^ (k + 1) * (k.factorial : ℂ) *
          ∑' n : ℕ, (((s + 1) / 2 + (n : ℂ)) ^ (k + 1))⁻¹)) =
        (-1 : ℂ) ^ (k + 1) * (k.factorial : ℂ) *
          ∑' n : ℕ, (((s + 1) + ((2 : ℝ) * (n : ℝ) : ℂ)) ^ m)⁻¹ := by
      have h2k : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ k = (2 : ℂ)⁻¹ ^ m := by rw [← pow_succ', hkm]
      rw [← mul_assoc, ← mul_assoc, h2k,
        show (2 : ℂ)⁻¹ ^ m * ((-1 : ℂ) ^ (k + 1) * (k.factorial : ℂ)) *
          ∑' n : ℕ, (((s + 1) / 2 + (n : ℂ)) ^ (k + 1))⁻¹ =
          (-1 : ℂ) ^ (k + 1) * (k.factorial : ℂ) *
            ((2 : ℂ)⁻¹ ^ m * ∑' n : ℕ, (((s + 1) / 2 + (n : ℂ)) ^ m)⁻¹) by rw [hkm]; ring,
        ← tsum_mul_left]
      congr 1
      refine tsum_congr fun n ↦ ?_
      rw [← inv_pow, ← inv_pow, ← mul_pow]
      congr 1
      rw [← mul_inv]
      congr 1
      push_cast
      ring
    rw [hpull, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    have hcancel : (r ^ m / (k.factorial : ℝ)) *
        ((k.factorial : ℝ) * ‖∑' n : ℕ, (((s + 1) + ((2 : ℝ) * (n : ℝ) : ℂ)) ^ m)⁻¹‖) =
        r ^ m * ‖∑' n : ℕ, (((s + 1) + ((2 : ℝ) * (n : ℝ) : ℂ)) ^ m)⁻¹‖ := by
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    rw [hcancel]
    exact htsum_bd 2 (s + 1) (by norm_num) (by simp [hs_re])
  have hbd_C : (r ^ m / (k.factorial : ℝ)) * ‖iteratedDeriv k (logDeriv Gammaℂ) s‖ ≤
      8 * r ^ 2 * (1 / 2 : ℝ) ^ m := by
    have hev : logDeriv Gammaℂ =ᶠ[𝓝 s] fun w : ℂ ↦
        -(Real.log (2 * Real.pi) : ℂ) + Complex.digamma w := by
      filter_upwards [hU.mem_nhds hsU] with w hw
      rw [Complex.logDeriv_Gammaℂ (hU_nat w hw)]
      ring
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_add hk1,
      iteratedDeriv_digamma_eq_tsum hk1 (by linarith), norm_mul, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul, Complex.norm_natCast]
    have hcancel : (r ^ m / (k.factorial : ℝ)) *
        ((k.factorial : ℝ) * ‖∑' n : ℕ, ((s + (n : ℂ)) ^ (k + 1))⁻¹‖) =
        r ^ m * ‖∑' n : ℕ, ((s + ((1 : ℝ) * (n : ℝ) : ℂ)) ^ m)⁻¹‖ := by
      rw [hkm]
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_natCast]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    rw [hcancel]
    exact htsum_bd 1 s le_rfl (by linarith)
  -- Combine via `logDeriv_heckeGammaFactor`.
  set a := nrRealPlaces K - (1 : PrimitiveRayClassCharacter K).conductor.infinitePart.card
  set b := (1 : PrimitiveRayClassCharacter K).conductor.infinitePart.card
  set c := nrComplexPlaces K
  have hev_Γ : logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter K)) =ᶠ[𝓝 s]
      fun w : ℂ ↦ (a : ℂ) * logDeriv Gammaℝ w + (b : ℂ) * logDeriv Gammaℝ (w + 1) +
        (c : ℂ) * logDeriv Gammaℂ w := by
    filter_upwards [hU.mem_nhds hsU] with w hw
    exact logDeriv_heckeGammaFactor (1 : PrimitiveRayClassCharacter K) (hU_nat w hw)
  have hcd_R1 : ContDiffAt ℂ k (logDeriv Gammaℝ) s := by
    have hdiff : DifferentiableOn ℂ (logDeriv Gammaℝ) U := fun w hw ↦ by
      have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ -(Real.log Real.pi : ℂ) / 2 +
          (2 : ℂ)⁻¹ * Complex.digamma (z / 2)) w :=
        (differentiableAt_const _).add ((differentiableAt_const _).mul
          (((hdig_diff (w / 2) (by simp; linarith [show 1 < w.re from hw])).differentiableAt
            ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
              (by simp; linarith [show 1 < w.re from hw]))).comp w
              (differentiableAt_id.div_const 2)))
      have hev : logDeriv Gammaℝ =ᶠ[𝓝 w] fun z : ℂ ↦ -(Real.log Real.pi : ℂ) / 2 +
          (2 : ℂ)⁻¹ * Complex.digamma (z / 2) := by
        filter_upwards [hU.mem_nhds hw] with z hz
        rw [Complex.logDeriv_Gammaℝ fun n h ↦ hU_nat z hz (2 * n) (by push_cast; exact h)]; ring
      exact (h1.congr_of_eventuallyEq hev).differentiableWithinAt
    exact ((hdiff.analyticOnNhd hU) s hsU).contDiffAt.of_le le_top
  have hcd_R2 : ContDiffAt ℂ k (fun w : ℂ ↦ logDeriv Gammaℝ (w + 1)) s := by
    have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ logDeriv Gammaℝ (w + 1)) U := fun w hw ↦ by
      have hw1 : w + 1 ∈ U := by change 1 < (w + 1).re; simp; linarith [show 1 < w.re from hw]
      have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ -(Real.log Real.pi : ℂ) / 2 +
          (2 : ℂ)⁻¹ * Complex.digamma ((z + 1) / 2)) w :=
        (differentiableAt_const _).add ((differentiableAt_const _).mul
          (((hdig_diff ((w + 1) / 2) (by simp; linarith [show 1 < w.re from hw])).differentiableAt
            ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
              (by simp; linarith [show 1 < w.re from hw]))).comp w
              ((differentiableAt_id.add_const 1).div_const 2)))
      have hev : (fun z : ℂ ↦ logDeriv Gammaℝ (z + 1)) =ᶠ[𝓝 w] fun z : ℂ ↦
          -(Real.log Real.pi : ℂ) / 2 + (2 : ℂ)⁻¹ * Complex.digamma ((z + 1) / 2) := by
        filter_upwards [hU.mem_nhds hw] with z hz
        have hz1 : z + 1 ∈ U := by change 1 < (z + 1).re; simp; linarith [show 1 < z.re from hz]
        rw [Complex.logDeriv_Gammaℝ fun n h ↦ hU_nat (z + 1) hz1 (2 * n) (by push_cast; exact h)]
        ring
      exact (h1.congr_of_eventuallyEq hev).differentiableWithinAt
    exact ((hdiff.analyticOnNhd hU) s hsU).contDiffAt.of_le le_top
  have hcd_C : ContDiffAt ℂ k (logDeriv Gammaℂ) s := by
    have hdiff : DifferentiableOn ℂ (logDeriv Gammaℂ) U := fun w hw ↦ by
      have hw0 : 0 < w.re := by linarith [show 1 < w.re from hw]
      have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ -(Real.log (2 * Real.pi) : ℂ) +
          Complex.digamma z) w :=
        (differentiableAt_const _).add
          ((hdig_diff w hw0).differentiableAt
            ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw0))
      have hev : logDeriv Gammaℂ =ᶠ[𝓝 w] fun z : ℂ ↦ -(Real.log (2 * Real.pi) : ℂ) +
          Complex.digamma z := by
        filter_upwards [hU.mem_nhds hw] with z hz
        rw [Complex.logDeriv_Gammaℂ (hU_nat z hz)]; ring
      exact (h1.congr_of_eventuallyEq hev).differentiableWithinAt
    exact ((hdiff.analyticOnNhd hU) s hsU).contDiffAt.of_le le_top
  rw [hev_Γ.iteratedDeriv_eq k,
    iteratedDeriv_fun_add ((contDiffAt_const.mul hcd_R1).add (contDiffAt_const.mul hcd_R2))
      (contDiffAt_const.mul hcd_C),
    iteratedDeriv_fun_add (contDiffAt_const.mul hcd_R1) (contDiffAt_const.mul hcd_R2),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  have hS_le : b ≤ nrRealPlaces K := by
    classical
    convert Finset.card_le_univ (1 : PrimitiveRayClassCharacter K).conductor.infinitePart
  have hdeg : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have habc_le : (a : ℝ) + (b : ℝ) + (c : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    have : a + b + c ≤ Module.finrank ℚ K := by omega
    exact_mod_cast this
  have htri : ‖(a : ℂ) * iteratedDeriv k (logDeriv Gammaℝ) s +
        (b : ℂ) * iteratedDeriv k (fun w ↦ logDeriv Gammaℝ (w + 1)) s +
        (c : ℂ) * iteratedDeriv k (logDeriv Gammaℂ) s‖ ≤
      (a : ℝ) * ‖iteratedDeriv k (logDeriv Gammaℝ) s‖ +
        (b : ℝ) * ‖iteratedDeriv k (fun w ↦ logDeriv Gammaℝ (w + 1)) s‖ +
        (c : ℝ) * ‖iteratedDeriv k (logDeriv Gammaℂ) s‖ := by
    refine (norm_add_le _ _).trans ?_
    gcongr
    · refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_natCast, le_refl]
    · simp only [norm_mul, Complex.norm_natCast, le_refl]
  calc (r ^ m / (k.factorial : ℝ)) *
        ‖(a : ℂ) * iteratedDeriv k (logDeriv Gammaℝ) s +
          (b : ℂ) * iteratedDeriv k (fun w ↦ logDeriv Gammaℝ (w + 1)) s +
          (c : ℂ) * iteratedDeriv k (logDeriv Gammaℂ) s‖
      ≤ (a : ℝ) * ((r ^ m / (k.factorial : ℝ)) * ‖iteratedDeriv k (logDeriv Gammaℝ) s‖) +
        (b : ℝ) * ((r ^ m / (k.factorial : ℝ)) *
          ‖iteratedDeriv k (fun w ↦ logDeriv Gammaℝ (w + 1)) s‖) +
        (c : ℝ) * ((r ^ m / (k.factorial : ℝ)) * ‖iteratedDeriv k (logDeriv Gammaℂ) s‖) := by
        have hfac_nn : 0 ≤ r ^ m / (k.factorial : ℝ) := by positivity
        have h1 := mul_le_mul_of_nonneg_left htri hfac_nn
        linarith
    _ ≤ (a : ℝ) * (8 * r ^ 2 * (1 / 2 : ℝ) ^ m) +
        (b : ℝ) * (8 * r ^ 2 * (1 / 2 : ℝ) ^ m) +
        (c : ℝ) * (8 * r ^ 2 * (1 / 2 : ℝ) ^ m) := by gcongr
    _ = ((a : ℝ) + (b : ℝ) + (c : ℝ)) * (8 * r ^ 2 * (1 / 2 : ℝ) ^ m) := by ring
    _ ≤ (Module.finrank ℚ K : ℝ) * (8 * r ^ 2 * (1 / 2 : ℝ) ^ m) := by gcongr
    _ = 8 * (Module.finrank ℚ K : ℝ) * r ^ 2 * (1 / 2 : ℝ) ^ m := by ring

/-! ### 3. Higher derivatives of `logDeriv (entireHeckeL 1)` and `-logDeriv (heckeL 1)` -/

variable {K : Type*} [Field K] [NumberField K]

/-- Summability of `ρ ↦ m_1(ρ) / (s - ρ)^(k + 1)` on `Re s > 1` for `k ≥ 1`. -/
theorem summable_heckeZeroMult_div_sub_pow {k : ℕ} (hk : 1 ≤ k) (s : ℂ) :
    Summable (fun ρ : ℂ ↦
      (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) / (s - ρ) ^ (k + 1)) := by
  set R : ℝ := max (2 * ‖s‖) 1
  have hfin : {ρ : ℂ | heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ ≠ 0 ∧ ‖ρ‖ ≤ R}.Finite :=
    finite_heckeZeroMult_ne_zero_norm_le _ R
  have hdom : Summable (fun ρ : ℂ ↦
      2 ^ (k + 1) * ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) / ‖ρ‖ ^ 2)) :=
    (summable_heckeZeroMult_div_norm_sq _).mul_left (2 ^ (k + 1))
  refine Summable.of_norm_bounded_eventually hdom ?_
  rw [Filter.eventually_cofinite]
  refine hfin.subset fun ρ hρ ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hρ ⊢
  by_contra hnot
  push Not at hnot
  by_cases hm : heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ = 0
  · rw [hm] at hρ; simp at hρ
  · have hgt : R < ‖ρ‖ := hnot hm
    have h1 : 1 ≤ ‖ρ‖ := (le_max_right _ _).trans hgt.le
    have h2 : 2 * ‖s‖ ≤ ‖ρ‖ := (le_max_left _ _).trans hgt.le
    have hdiff : ‖ρ‖ / 2 ≤ ‖s - ρ‖ := by
      have hsub := norm_sub_norm_le ρ s
      rw [norm_sub_rev] at hsub
      linarith
    have hpow : (‖ρ‖ / 2) ^ (k + 1) ≤ ‖s - ρ‖ ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) hdiff _
    have hsq : ‖ρ‖ ^ 2 ≤ ‖ρ‖ ^ (k + 1) := pow_le_pow_right₀ h1 (by omega)
    have hle : ‖(heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) / (s - ρ) ^ (k + 1)‖ ≤
        2 ^ (k + 1) * ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) / ‖ρ‖ ^ 2) := by
      rw [norm_div, Complex.norm_natCast, norm_pow]
      have hpos : (0 : ℝ) < (‖ρ‖ / 2) ^ (k + 1) := by positivity
      calc (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) / ‖s - ρ‖ ^ (k + 1)
          ≤ (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) / (‖ρ‖ / 2) ^ (k + 1) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hpow
        _ = 2 ^ (k + 1) * ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) /
              ‖ρ‖ ^ (k + 1)) := by
            rw [div_pow]; field_simp [show (‖ρ‖ : ℝ) ≠ 0 by positivity]
        _ ≤ 2 ^ (k + 1) * ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) /
              ‖ρ‖ ^ 2) := by
            gcongr
    exact not_lt_of_ge hle hρ

/-- Termwise higher derivative of `logDeriv (entireHeckeL 1)` on `Re s > 1` for `k ≥ 1`. -/
theorem iteratedDeriv_logDeriv_entireHeckeL_one {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    iteratedDeriv k (logDeriv (entireHeckeL (1 : PrimitiveRayClassCharacter K))) s =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) *
        ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) / (s - ρ) ^ (k + 1) := by
  set U : Set ℂ := {w : ℂ | 1 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have heqOn : EqOn (logDeriv (entireHeckeL (1 : PrimitiveRayClassCharacter K)))
      (fun w : ℂ ↦ logDeriv (entireHeckeL (1 : PrimitiveRayClassCharacter K)) 0 +
        ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) *
          ((w - ρ)⁻¹ + ρ⁻¹)) U := fun w hw ↦
    logDeriv_entireHeckeL_eq_hadamard _ (entireHeckeL_ne_zero_of_one_le_re _ (le_of_lt hw))
  have hterm_deriv : ∀ (ρ : ℂ) (j : ℕ) {w : ℂ}, 1 ≤ j → w ∈ U →
      iteratedDerivWithin j (fun z : ℂ ↦
        (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)) U w =
        (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) *
          ((-1 : ℂ) ^ j * (j.factorial : ℂ) / (w - ρ) ^ (j + 1)) := by
    intro ρ j w hj hw
    rw [iteratedDerivWithin_of_isOpen hU hw, iteratedDeriv_const_mul_field]
    by_cases hm : heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ = 0
    · rw [hm]; simp
    · have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hm
      have hne : w ≠ ρ := fun h ↦ by
        have := congrArg Complex.re h
        linarith [show 1 < w.re from hw]
      have hcomm : (fun z : ℂ ↦ (z - ρ)⁻¹ + ρ⁻¹) = fun z : ℂ ↦ ρ⁻¹ + (z - ρ)⁻¹ := by
        funext z; ring
      rw [hcomm, iteratedDeriv_const_add hj, iteratedDeriv_inv_sub j hne]
  have hloc : ∀ j, 1 ≤ j → j ≤ k →
      SummableLocallyUniformlyOn
        (fun ρ ↦ iteratedDerivWithin j (fun z : ℂ ↦
          (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)) U) U := by
    intro j hj _
    refine SummableLocallyUniformlyOn.of_locally_bounded_eventually hU fun C hCU hC ↦ ?_
    obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn continuous_id.continuousOn
    set R : ℝ := max (2 * max B 0) 1
    refine ⟨fun ρ : ℂ ↦
      ((j.factorial : ℝ) * 2 ^ (j + 1)) *
        ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) / ‖ρ‖ ^ 2),
      (summable_heckeZeroMult_div_norm_sq (1 : PrimitiveRayClassCharacter K)).mul_left _, ?_⟩
    rw [Filter.eventually_cofinite]
    refine (finite_heckeZeroMult_ne_zero_norm_le (1 : PrimitiveRayClassCharacter K) R).subset
      fun ρ hρ ↦ ?_
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hρ ⊢
    obtain ⟨w, hwC, hlt⟩ := hρ
    by_cases hm : heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ = 0
    · rw [hterm_deriv ρ j hj (hCU hwC), hm] at hlt
      simp only [Nat.cast_zero, zero_mul, norm_zero, zero_div, mul_zero] at hlt
      exact absurd hlt (lt_irrefl 0)
    · refine ⟨hm, ?_⟩
      by_contra hgt
      push Not at hgt
      have h1 : 1 ≤ ‖ρ‖ := (le_max_right _ _).trans hgt.le
      have hwB : ‖w‖ ≤ max B 0 := (hB w hwC).trans (le_max_left _ _)
      have h2w : 2 * ‖w‖ ≤ ‖ρ‖ := by
        have := (le_max_left (2 * max B 0) 1).trans hgt.le
        linarith
      have hdiff : ‖ρ‖ / 2 ≤ ‖w - ρ‖ := by
        have hsub := norm_sub_norm_le ρ w
        rw [norm_sub_rev] at hsub
        linarith
      have hpow : (‖ρ‖ / 2) ^ (j + 1) ≤ ‖w - ρ‖ ^ (j + 1) :=
        pow_le_pow_left₀ (by positivity) hdiff _
      have hsq : ‖ρ‖ ^ 2 ≤ ‖ρ‖ ^ (j + 1) := pow_le_pow_right₀ h1 (by omega)
      have hbd : ‖iteratedDerivWithin j (fun z : ℂ ↦
            (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)) U w‖ ≤
          ((j.factorial : ℝ) * 2 ^ (j + 1)) *
            ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) / ‖ρ‖ ^ 2) := by
        rw [hterm_deriv ρ j hj (hCU hwC), norm_mul, Complex.norm_natCast, norm_div, norm_mul,
          norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast, norm_pow]
        have hpos : (0 : ℝ) < (‖ρ‖ / 2) ^ (j + 1) := by positivity
        calc (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) *
              ((j.factorial : ℝ) / ‖w - ρ‖ ^ (j + 1))
            ≤ (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) *
              ((j.factorial : ℝ) / (‖ρ‖ / 2) ^ (j + 1)) := by
              gcongr
          _ = ((j.factorial : ℝ) * 2 ^ (j + 1)) *
                ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) / ‖ρ‖ ^ (j + 1)) := by
              rw [div_pow]; field_simp [show (‖ρ‖ : ℝ) ≠ 0 by positivity]
          _ ≤ ((j.factorial : ℝ) * 2 ^ (j + 1)) *
                ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) / ‖ρ‖ ^ 2) := by
              gcongr
      exact not_lt_of_ge hbd hlt
  have hdiff_terms : ∀ (ρ : ℂ) (j : ℕ) (w : ℂ), j ≤ k → w ∈ U →
      DifferentiableAt ℂ (iteratedDerivWithin j (fun z : ℂ ↦
        (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)) U) w := by
    intro ρ j w _ hw
    by_cases hm : heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ = 0
    · have h0 : iteratedDerivWithin j (fun z : ℂ ↦
          (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)) U =
          0 := by
        simp only [hm, Nat.cast_zero, zero_mul]
        funext z
        exact iteratedDerivWithin_const_zero
      rw [h0]; exact differentiableAt_const 0
    · have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hm
      have hf_diff : DifferentiableOn ℂ (fun z : ℂ ↦
          (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)) U :=
        fun z hz ↦ ((differentiableAt_const _).mul
          (((differentiableAt_id.sub_const ρ).inv fun h0 ↦ by
            have := congrArg Complex.re h0
            simp only [id_eq, Complex.sub_re, Complex.zero_re] at this
            linarith [show 1 < z.re from hz]).add_const _)).differentiableWithinAt
      have hcd := (hf_diff.analyticOnNhd hU).contDiffOn (n := (j + 1 : ℕ)) hU.uniqueDiffOn
      exact (hcd.differentiableOn_iteratedDerivWithin (m := j)
        (Nat.cast_lt.mpr j.lt_succ_self) hU.uniqueDiffOn w hw).differentiableAt (hU.mem_nhds hw)
  have h1 : iteratedDeriv k (logDeriv (entireHeckeL (1 : PrimitiveRayClassCharacter K))) s =
      iteratedDerivWithin k (fun w : ℂ ↦
        logDeriv (entireHeckeL (1 : PrimitiveRayClassCharacter K)) 0 +
          ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) *
            ((w - ρ)⁻¹ + ρ⁻¹)) U s := by
    rw [← iteratedDerivWithin_of_isOpen hU hs]
    exact iteratedDerivWithin_congr heqOn hs
  rw [h1, iteratedDerivWithin_of_isOpen hU hs, iteratedDeriv_const_add hk,
    ← iteratedDerivWithin_of_isOpen hU hs,
    iteratedDerivWithin_tsum k hU hs
      (fun t ht ↦ summable_heckeZeroMult_hadamard_term _
        (entireHeckeL_ne_zero_of_one_le_re _ (le_of_lt ht))) hloc hdiff_terms]
  have hrew : (fun ρ : ℂ ↦
        iteratedDerivWithin k (fun z : ℂ ↦
          (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)) U s) =
      fun ρ : ℂ ↦ (-1 : ℂ) ^ k * (k.factorial : ℂ) *
        ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) / (s - ρ) ^ (k + 1)) := by
    funext ρ
    rw [hterm_deriv ρ k hk hs]
    ring
  rw [hrew, tsum_mul_left]

/-! ### 4. Normalized higher von Mangoldt sum, rotated positivity, and Hadamard identity -/

section
variable (K)

/-- The normalized higher derivative of `-ζ_K'/ζ_K` at `s = (1 + r) + i u`:
`S_m(r, u) = (r^m / (m - 1)!) * (-1)^(m - 1) * d^{m - 1}/ds^{m - 1} (-ζ_K'/ζ_K)(1 + r + i u)`. -/
def higherVonMangoldtSum (m : ℕ) (r u : ℝ) : ℂ :=
  ((r : ℂ) ^ m / ((m - 1).factorial : ℂ)) * (-1 : ℂ) ^ (m - 1) *
    iteratedDeriv (m - 1) (fun z : ℂ ↦ -logDeriv (heckeL (1 : PrimitiveRayClassCharacter K)) z)
      (((1 + r : ℝ) : ℂ) + (u : ℂ) * I)

/-- The archimedean + `s = 0` error term in `higherVonMangoldtSum`. -/
def higherGammaZeroError (m : ℕ) (r u : ℝ) : ℂ :=
  let s : ℂ := ((1 + r : ℝ) : ℂ) + (u : ℂ) * I
  ((r : ℂ) / s) ^ m +
    ((r : ℂ) ^ m / ((m - 1).factorial : ℂ)) * (-1 : ℂ) ^ (m - 1) *
      iteratedDeriv (m - 1) (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter K))) s

theorem higherVonMangoldtSum_def (m : ℕ) (r u : ℝ) :
    higherVonMangoldtSum K m r u =
      ((r : ℂ) ^ m / ((m - 1).factorial : ℂ)) * (-1 : ℂ) ^ (m - 1) *
        iteratedDeriv (m - 1) (fun z : ℂ ↦ -logDeriv (heckeL (1 : PrimitiveRayClassCharacter K)) z)
          (((1 + r : ℝ) : ℂ) + (u : ℂ) * I) := by rfl

theorem higherGammaZeroError_def (m : ℕ) (r u : ℝ) :
    higherGammaZeroError K m r u =
      ((r : ℂ) / (((1 + r : ℝ) : ℂ) + (u : ℂ) * I)) ^ m +
        ((r : ℂ) ^ m / ((m - 1).factorial : ℂ)) * (-1 : ℂ) ^ (m - 1) *
          iteratedDeriv (m - 1) (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter K)))
            (((1 + r : ℝ) : ℂ) + (u : ℂ) * I) := by rfl

end

/-- `LSeries.logMul^[k]` applied to a real-valued sequence multiplies term `n` by
`(Real.log n)^k`. -/
private theorem logMul_iterate_ofReal (c : ℕ → ℝ) (k n : ℕ) :
    LSeries.logMul^[k] (fun j ↦ (c j : ℂ)) n = ((c n * (Real.log n) ^ k : ℝ) : ℂ) := by
  induction k with
  | zero => rw [Function.iterate_zero, id_eq, pow_zero, mul_one]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change Complex.log (n : ℂ) * LSeries.logMul^[k] (fun j ↦ (c j : ℂ)) n = _
    rw [ih]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
    push_cast
    ring

/-- **Rotated higher-derivative positivity**: for all `m : ℕ`, `r > 0`, and `u, φ : ℝ`,
`0 ≤ Re(S_m(r, 0)) + Re(e^{i φ} S_m(r, u))`. -/
theorem rotated_higherVonMangoldtSum_nonneg (m : ℕ) {r : ℝ} (hr : 0 < r) (u φ : ℝ) :
    0 ≤ (higherVonMangoldtSum K m r 0).re +
      (Complex.exp ((φ : ℂ) * I) * higherVonMangoldtSum K m r u).re := by
  set a : ℕ → ℂ := fun n ↦ (primeVonMangoldtCoeff K Set.univ n : ℂ)
  have habs_le : LSeries.abscissaOfAbsConv a ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
    exact (LSeriesHasSum_primeVonMangoldtCoeff_univ (K := K) (s := (y : ℂ))
      (by simpa using hy)).LSeriesSummable
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hS_eq : ∀ v : ℝ, higherVonMangoldtSum K m r v =
      (((r ^ m / ((m - 1).factorial : ℝ)) : ℝ) : ℂ) *
        LSeries (LSeries.logMul^[m - 1] a) (((1 + r : ℝ) : ℂ) + (v : ℂ) * I) := by
    intro v
    set s : ℂ := ((1 + r : ℝ) : ℂ) + (v : ℂ) * I
    have hs : 1 < s.re := by simp [s]; linarith
    have hev : (fun z : ℂ ↦ -logDeriv (heckeL (1 : PrimitiveRayClassCharacter K)) z) =ᶠ[𝓝 s]
        LSeries a := by
      filter_upwards [hopen.mem_nhds hs] with z hz
      exact (LSeriesHasSum.LSeries_eq (hasSum_neg_logDeriv_heckeL_one (K := K) hz)).symm
    have hlt : LSeries.abscissaOfAbsConv a < (s.re : EReal) :=
      lt_of_le_of_lt habs_le (by exact_mod_cast hs)
    rw [higherVonMangoldtSum, hev.iteratedDeriv_eq (m - 1), LSeries_iteratedDeriv (m - 1) hlt]
    have hsign : (-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ (m - 1) = 1 := by
      rw [← mul_pow]; norm_num
    calc ((r : ℂ) ^ m / ((m - 1).factorial : ℂ)) * (-1 : ℂ) ^ (m - 1) *
          ((-1 : ℂ) ^ (m - 1) * LSeries (LSeries.logMul^[m - 1] a) s)
        = ((r : ℂ) ^ m / ((m - 1).factorial : ℂ)) *
            ((-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ (m - 1)) *
            LSeries (LSeries.logMul^[m - 1] a) s := by ring
      _ = (((r ^ m / ((m - 1).factorial : ℝ)) : ℝ) : ℂ) *
            LSeries (LSeries.logMul^[m - 1] a) s := by
          rw [hsign, mul_one]; push_cast; rfl
  set fac : ℝ := r ^ m / ((m - 1).factorial : ℝ)
  have hfac_nn : 0 ≤ fac := by positivity
  rw [hS_eq 0, hS_eq u]
  set s0 : ℂ := ((1 + r : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I
  set su : ℂ := ((1 + r : ℝ) : ℂ) + (u : ℂ) * I
  have hsum0 : LSeriesSummable (LSeries.logMul^[m - 1] a) s0 := by
    refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
    rw [LSeries.abscissaOfAbsConv_logPowMul]
    exact lt_of_le_of_lt habs_le (by exact_mod_cast (show 1 < s0.re by simp [s0]; linarith))
  have hsumu : LSeriesSummable (LSeries.logMul^[m - 1] a) su := by
    refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
    rw [LSeries.abscissaOfAbsConv_logPowMul]
    exact lt_of_le_of_lt habs_le (by exact_mod_cast (show 1 < su.re by simp [su]; linarith))
  have hHas0 := Complex.reCLM.hasSum (hsum0.hasSum.mul_left (fac : ℂ))
  have hHasu := Complex.reCLM.hasSum (hsumu.hasSum.mul_left (Complex.exp ((φ : ℂ) * I) * (fac : ℂ)))
  have hHas := hHas0.add hHasu
  simp only [Complex.reCLM_apply] at hHas
  have hlhs_eq : ((fac : ℂ) * LSeries (LSeries.logMul^[m - 1] a) s0).re +
      (Complex.exp ((φ : ℂ) * I) * ((fac : ℂ) * LSeries (LSeries.logMul^[m - 1] a) su)).re =
      ∑' n : ℕ, (((fac : ℂ) * LSeries.term (LSeries.logMul^[m - 1] a) s0 n).re +
        (Complex.exp ((φ : ℂ) * I) * (fac : ℂ) *
          LSeries.term (LSeries.logMul^[m - 1] a) su n).re) := by
    rw [LSeries, LSeries, ← mul_assoc]
    exact hHas.tsum_eq.symm
  rw [hlhs_eq]
  refine tsum_nonneg fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    set b : ℝ := primeVonMangoldtCoeff K Set.univ n * (Real.log n) ^ (m - 1)
    have hb_nn : 0 ≤ b := mul_nonneg (primeVonMangoldtCoeff_nonneg _ n)
      (pow_nonneg (Real.log_natCast_nonneg n) _)
    have hcoeff : LSeries.logMul^[m - 1] a n = (b : ℂ) := logMul_iterate_ofReal _ (m - 1) n
    have hpow_u : ((n : ℂ) ^ su)⁻¹ =
        (((n : ℝ) ^ (-(1 + r)) : ℝ) : ℂ) *
          Complex.exp (((-(u * Real.log n) : ℝ) : ℂ) * I) := by
      rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le,
        Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; dsimp only [su]; push_cast; ring
    have hpow_0 : ((n : ℂ) ^ s0)⁻¹ = (((n : ℝ) ^ (-(1 + r)) : ℝ) : ℂ) := by
      have := hpow_u
      rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le,
        Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp]
      congr 1; dsimp only [s0]; push_cast; ring
    have ht0 : ((fac : ℂ) * LSeries.term (LSeries.logMul^[m - 1] a) s0 n).re =
        fac * b * (n : ℝ) ^ (-(1 + r)) := by
      rw [LSeries.term_of_ne_zero hn, hcoeff, div_eq_mul_inv, hpow_0,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    have htu : (Complex.exp ((φ : ℂ) * I) * (fac : ℂ) *
        LSeries.term (LSeries.logMul^[m - 1] a) su n).re =
        fac * b * (n : ℝ) ^ (-(1 + r)) * Real.cos (φ - u * Real.log n) := by
      rw [LSeries.term_of_ne_zero hn, hcoeff, div_eq_mul_inv, hpow_u]
      have hrearr : Complex.exp ((φ : ℂ) * I) * (fac : ℂ) *
          ((b : ℂ) * ((((n : ℝ) ^ (-(1 + r)) : ℝ) : ℂ) *
            Complex.exp (((-(u * Real.log n) : ℝ) : ℂ) * I))) =
          ((fac * b * (n : ℝ) ^ (-(1 + r)) : ℝ) : ℂ) *
            Complex.exp (((φ - u * Real.log n : ℝ) : ℂ) * I) := by
        rw [show ((fac * b * (n : ℝ) ^ (-(1 + r)) : ℝ) : ℂ) =
          (fac : ℂ) * (b : ℂ) * (((n : ℝ) ^ (-(1 + r)) : ℝ) : ℂ) by push_cast; rfl]
        have hexp : Complex.exp ((φ : ℂ) * I) *
            Complex.exp (((-(u * Real.log n) : ℝ) : ℂ) * I) =
            Complex.exp (((φ - u * Real.log n : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [← hexp]; ring
      rw [hrearr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    rw [ht0, htu]
    have hcos : 0 ≤ 1 + Real.cos (φ - u * Real.log n) := by
      linarith [Real.neg_one_le_cos (φ - u * Real.log n)]
    have hrpow : 0 ≤ (n : ℝ) ^ (-(1 + r)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hfac_eq : fac * b * (n : ℝ) ^ (-(1 + r)) +
        fac * b * (n : ℝ) ^ (-(1 + r)) * Real.cos (φ - u * Real.log n) =
        fac * b * (n : ℝ) ^ (-(1 + r)) * (1 + Real.cos (φ - u * Real.log n)) := by ring
    rw [hfac_eq]
    positivity

/-- **Exact Hadamard identity for `higherVonMangoldtSum`**: for `m ≥ 2`, `r > 0`, and `u : ℝ`. -/
theorem higherVonMangoldtSum_eq {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 < r) (u : ℝ) :
    let s : ℂ := ((1 + r : ℝ) : ℂ) + (u : ℂ) * I
    higherVonMangoldtSum K m r u =
      ((r : ℂ) / (s - 1)) ^ m -
        ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) *
          ((r : ℂ) / (s - ρ)) ^ m +
        higherGammaZeroError K m r u := by
  intro s
  set k : ℕ := m - 1
  have hk1 : 1 ≤ k := by omega
  have hkm : k + 1 = m := by omega
  set U : Set ℂ := {w : ℂ | 1 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s ∈ U := by change 1 < s.re; simp [s]; linarith
  have hU_nat : ∀ w ∈ U, ∀ n : ℕ, w ≠ -(n : ℂ) := fun w hw n h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at this
    linarith [show 1 < w.re from hw, Nat.cast_nonneg (α := ℝ) n]
  have hU_ne1 : ∀ w ∈ U, w ≠ 1 := fun w hw h ↦ by
    have := congrArg Complex.re h; simp only [Complex.one_re] at this
    linarith [show 1 < w.re from hw]
  have hU_ne0 : ∀ w ∈ U, w ≠ 0 := fun w hw ↦ by simpa using hU_nat w hw 0
  have hev : (fun z : ℂ ↦ -logDeriv (heckeL (1 : PrimitiveRayClassCharacter K)) z) =ᶠ[𝓝 s]
      fun z : ℂ ↦ (z - 1)⁻¹ + z⁻¹ + (Real.log (analyticConductor (1 : PrimitiveRayClassCharacter K))
        : ℂ) / 2 + logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter K)) z -
        logDeriv (entireHeckeL (1 : PrimitiveRayClassCharacter K)) z := by
    filter_upwards [hU.mem_nhds hsU] with z hz
    have hrel := logDeriv_entireHeckeL_eq_logDeriv_heckeL (1 : PrimitiveRayClassCharacter K)
      (entireHeckeL_ne_zero_of_one_le_re _ (le_of_lt hz)) (hU_nat z hz) (Or.inr (hU_ne1 z hz))
    simp only [↓reduceIte] at hrel
    linear_combination hrel
  have hcd_inv1 : ContDiffAt ℂ k (fun z : ℂ ↦ (z - 1)⁻¹) s := by
    have hd : DifferentiableOn ℂ (fun z : ℂ ↦ (z - 1)⁻¹) U := fun z hz ↦
      ((differentiableAt_id.fun_sub (differentiableAt_const (1 : ℂ))).inv
        (sub_ne_zero.mpr (hU_ne1 z hz))).differentiableWithinAt
    exact ((hd.analyticOnNhd hU) s hsU).contDiffAt.of_le le_top
  have hcd_inv0 : ContDiffAt ℂ k (fun z : ℂ ↦ z⁻¹) s := by
    have hd : DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) U := fun z hz ↦
      (differentiableAt_id.inv (hU_ne0 z hz)).differentiableWithinAt
    exact ((hd.analyticOnNhd hU) s hsU).contDiffAt.of_le le_top
  have hcd_ξ : ContDiffAt ℂ k (logDeriv (entireHeckeL (1 : PrimitiveRayClassCharacter K))) s := by
    have hd : DifferentiableOn ℂ (logDeriv (entireHeckeL (1 : PrimitiveRayClassCharacter K))) U :=
      fun z hz ↦ by
        have hξ := differentiable_entireHeckeL (1 : PrimitiveRayClassCharacter K)
        have hne := entireHeckeL_ne_zero_of_one_le_re
          (1 : PrimitiveRayClassCharacter K) (le_of_lt hz)
        have h1 : DifferentiableAt ℂ
            (fun w ↦ deriv (entireHeckeL (1 : PrimitiveRayClassCharacter K)) w /
              entireHeckeL (1 : PrimitiveRayClassCharacter K) w) z :=
          ((hξ.analyticAt z).deriv.differentiableAt).div (hξ z) hne
        exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦
          logDeriv_apply _ w)).differentiableWithinAt
    exact ((hd.analyticOnNhd hU) s hsU).contDiffAt.of_le le_top
  have hcd_Γ :
      ContDiffAt ℂ k (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter K))) s := by
    have hd : DifferentiableOn ℂ
        (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter K))) U := fun z hz ↦ by
      have hΓ_ne : heckeGammaFactor (1 : PrimitiveRayClassCharacter K) z ≠ 0 :=
        heckeGammaFactor_ne_zero_of_ne_neg_nat _ (hU_nat z hz)
      have hΓ_diff : DifferentiableOn ℂ (heckeGammaFactor (1 : PrimitiveRayClassCharacter K)) U :=
        fun w hw ↦ by
          have hinv :=
            (differentiable_inv_heckeGammaFactor (1 : PrimitiveRayClassCharacter K) w).inv
              (inv_ne_zero (heckeGammaFactor_ne_zero_of_ne_neg_nat _ (hU_nat w hw)))
          rw [show (fun y ↦ (heckeGammaFactor (1 : PrimitiveRayClassCharacter K) y)⁻¹)⁻¹ =
            heckeGammaFactor 1 from funext fun y ↦ inv_inv _] at hinv
          exact hinv.differentiableWithinAt
      have h1 : DifferentiableAt ℂ
          (fun w ↦ deriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter K)) w /
            heckeGammaFactor (1 : PrimitiveRayClassCharacter K) w) z :=
        (((hΓ_diff.analyticOnNhd hU) z hz).deriv.differentiableAt).div
          ((hΓ_diff z hz).differentiableAt (hU.mem_nhds hz)) hΓ_ne
      exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦
        logDeriv_apply _ w)).differentiableWithinAt
    exact ((hd.analyticOnNhd hU) s hsU).contDiffAt.of_le le_top
  have hiter : iteratedDeriv k (fun z : ℂ ↦ -logDeriv (heckeL (1 : PrimitiveRayClassCharacter K)) z)
        s =
      iteratedDeriv k (fun z : ℂ ↦ (z - 1)⁻¹) s + iteratedDeriv k (fun z : ℂ ↦ z⁻¹) s +
        iteratedDeriv k (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter K))) s -
        iteratedDeriv k (logDeriv (entireHeckeL (1 : PrimitiveRayClassCharacter K))) s := by
    rw [hev.iteratedDeriv_eq k,
      iteratedDeriv_fun_sub (((hcd_inv1.add hcd_inv0).add contDiffAt_const).add hcd_Γ) hcd_ξ,
      iteratedDeriv_fun_add ((hcd_inv1.add hcd_inv0).add contDiffAt_const) hcd_Γ,
      iteratedDeriv_fun_add (hcd_inv1.add hcd_inv0) contDiffAt_const,
      iteratedDeriv_fun_add hcd_inv1 hcd_inv0, iteratedDeriv_const]
    simp only [show k ≠ 0 by omega, ↓reduceIte, add_zero]
  rw [higherVonMangoldtSum, higherGammaZeroError]
  rw [show ((1 + r : ℝ) : ℂ) + (u : ℂ) * I = s from rfl, hiter]
  have h1 := iteratedDeriv_inv_sub k (z := s) (a := 1) (hU_ne1 s hsU)
  have h0 : iteratedDeriv k (fun z : ℂ ↦ z⁻¹) s = (-1 : ℂ) ^ k * (k.factorial : ℂ) / s ^ m := by
    simpa [hkm] using iteratedDeriv_inv_sub k (z := s) (a := 0) (hU_ne0 s hsU)
  have hξ := iteratedDeriv_logDeriv_entireHeckeL_one (K := K) hk1 hsU
  rw [h1, h0, hξ, hkm]
  have hfact_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hpull_sum :
      ((r : ℂ) ^ m / (k.factorial : ℂ)) * (-1 : ℂ) ^ k *
        ((-1 : ℂ) ^ k * (k.factorial : ℂ) *
          ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) / (s - ρ) ^ m) =
      ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) *
        ((r : ℂ) / (s - ρ)) ^ m := by
    have hcoeff : ((r : ℂ) ^ m / (k.factorial : ℂ)) * (-1 : ℂ) ^ k *
        ((-1 : ℂ) ^ k * (k.factorial : ℂ)) = (r : ℂ) ^ m := by
      calc ((r : ℂ) ^ m / (k.factorial : ℂ)) * (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * (k.factorial : ℂ))
          = ((r : ℂ) ^ m / (k.factorial : ℂ)) * (k.factorial : ℂ) *
              ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by ring
        _ = (r : ℂ) ^ m := by rw [hsign, mul_one, div_mul_cancel₀ _ hfact_ne]
    rw [← mul_assoc, hcoeff, ← tsum_mul_left]
    refine tsum_congr fun ρ ↦ ?_
    rw [div_pow]; ring
  have hpull_1 :
      ((r : ℂ) ^ m / (k.factorial : ℂ)) * (-1 : ℂ) ^ k *
        ((-1 : ℂ) ^ k * (k.factorial : ℂ) / (s - 1) ^ m) =
      ((r : ℂ) / (s - 1)) ^ m := by
    rw [div_pow]
    calc ((r : ℂ) ^ m / (k.factorial : ℂ)) * (-1 : ℂ) ^ k *
          ((-1 : ℂ) ^ k * (k.factorial : ℂ) / (s - 1) ^ m)
        = (((r : ℂ) ^ m / (k.factorial : ℂ)) * (k.factorial : ℂ)) *
            ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) / (s - 1) ^ m := by ring
      _ = (r : ℂ) ^ m / (s - 1) ^ m := by rw [hsign, mul_one, div_mul_cancel₀ _ hfact_ne]
  have hpull_0 :
      ((r : ℂ) ^ m / (k.factorial : ℂ)) * (-1 : ℂ) ^ k *
        ((-1 : ℂ) ^ k * (k.factorial : ℂ) / s ^ m) =
      ((r : ℂ) / s) ^ m := by
    rw [div_pow]
    calc ((r : ℂ) ^ m / (k.factorial : ℂ)) * (-1 : ℂ) ^ k *
          ((-1 : ℂ) ^ k * (k.factorial : ℂ) / s ^ m)
        = (((r : ℂ) ^ m / (k.factorial : ℂ)) * (k.factorial : ℂ)) *
            ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) / s ^ m := by ring
      _ = (r : ℂ) ^ m / s ^ m := by rw [hsign, mul_one, div_mul_cancel₀ _ hfact_ne]
  calc ((r : ℂ) ^ m / (k.factorial : ℂ)) * (-1 : ℂ) ^ k *
        ((-1 : ℂ) ^ k * (k.factorial : ℂ) / (s - 1) ^ m +
          (-1 : ℂ) ^ k * (k.factorial : ℂ) / s ^ m +
          iteratedDeriv k (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter K))) s -
          (-1 : ℂ) ^ k * (k.factorial : ℂ) *
            ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) / (s - ρ) ^ m)
      = ((r : ℂ) ^ m / (k.factorial : ℂ)) * (-1 : ℂ) ^ k *
          ((-1 : ℂ) ^ k * (k.factorial : ℂ) / (s - 1) ^ m) +
        ((r : ℂ) ^ m / (k.factorial : ℂ)) * (-1 : ℂ) ^ k *
          ((-1 : ℂ) ^ k * (k.factorial : ℂ) / s ^ m) +
        ((r : ℂ) ^ m / (k.factorial : ℂ)) * (-1 : ℂ) ^ k *
          iteratedDeriv k (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter K))) s -
        ((r : ℂ) ^ m / (k.factorial : ℂ)) * (-1 : ℂ) ^ k *
          ((-1 : ℂ) ^ k * (k.factorial : ℂ) *
            ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) / (s - ρ) ^ m) := by
        ring
    _ = _ := by rw [hpull_1, hpull_0, hpull_sum]; ring

/-- Uniform bound `‖higherGammaZeroError K m r u‖ ≤ 12 * [K : ℚ] * r^2 * (1/2)^m` for `m ≥ 2`
and `0 < r ≤ 1`. -/
theorem norm_higherGammaZeroError_le {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (u : ℝ) :
    ‖higherGammaZeroError K m r u‖ ≤ 12 * (Module.finrank ℚ K : ℝ) * r ^ 2 * (1 / 2 : ℝ) ^ m := by
  set s : ℂ := ((1 + r : ℝ) : ℂ) + (u : ℂ) * I
  have hs_norm : 1 + r ≤ ‖s‖ := by
    have : s.re = 1 + r := by simp [s]
    exact this ▸ Complex.re_le_norm s
  have h1 : ‖((r : ℂ) / s) ^ m‖ ≤ 4 * r ^ 2 * (1 / 2 : ℝ) ^ m := by
    rw [norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    have hrat : r / ‖s‖ ≤ r / (1 + r) := div_le_div_of_nonneg_left hr0.le (by linarith) hs_norm
    have hhalf : r / (1 + r) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hinv : r / (1 + r) ≤ r := div_le_self hr0.le (by linarith)
    have hpow_split : (r / (1 + r)) ^ m = (r / (1 + r)) ^ (m - 2) * (r / (1 + r)) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    have h4 : (1 / 2 : ℝ) ^ (m - 2) = 4 * (1 / 2 : ℝ) ^ m := by
      have hm2 : m = (m - 2) + 2 := (Nat.sub_add_cancel hm).symm
      conv_rhs => rw [hm2, pow_add]
      norm_num; ring
    calc (r / ‖s‖) ^ m ≤ (r / (1 + r)) ^ m := pow_le_pow_left₀ (by positivity) hrat m
      _ = (r / (1 + r)) ^ (m - 2) * (r / (1 + r)) ^ 2 := hpow_split
      _ ≤ (1 / 2 : ℝ) ^ (m - 2) * r ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hhalf _)
            (pow_le_pow_left₀ (by positivity) hinv 2) (by positivity) (by positivity)
      _ = 4 * r ^ 2 * (1 / 2 : ℝ) ^ m := by rw [h4]; ring
  have h2 : ‖((r : ℂ) ^ m / ((m - 1).factorial : ℂ)) * (-1 : ℂ) ^ (m - 1) *
      iteratedDeriv (m - 1) (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter K))) s‖ ≤
      8 * (Module.finrank ℚ K : ℝ) * r ^ 2 * (1 / 2 : ℝ) ^ m := by
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0, Complex.norm_natCast, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    exact norm_iteratedDeriv_logDeriv_heckeGammaFactor_le hm hr0 hr1 u
  have hn1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := K))
  have htri : ‖higherGammaZeroError K m r u‖ ≤
      ‖((r : ℂ) / s) ^ m‖ +
        ‖((r : ℂ) ^ m / ((m - 1).factorial : ℂ)) * (-1 : ℂ) ^ (m - 1) *
          iteratedDeriv (m - 1) (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter K)))
            s‖ :=
    norm_add_le _ _
  have h4n : 4 * r ^ 2 * (1 / 2 : ℝ) ^ m ≤
      4 * (Module.finrank ℚ K : ℝ) * r ^ 2 * (1 / 2 : ℝ) ^ m := by
    have : 0 ≤ 4 * r ^ 2 * (1 / 2 : ℝ) ^ m := by positivity
    nlinarith
  linarith


end TauCeti.LFunctions

end
