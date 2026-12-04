module

public import Mathlib.Analysis.Complex.Liouville

import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.Nevanlinna.CartanThreeTerm
import PaperLib.Analysis.Nevanlinna.DefectRelation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Entire Fermat Equations and Three-Term Entire Unit Theorems

This module applies Nevanlinna's Second Main Theorem and Cartan's three-term truncated-counting
inequality (`PaperLib.Analysis.Nevanlinna.CartanThreeTerm`) to entire Fermat-type and unit
equations on `ℂ`:

1. **Power-constancy and growth tools**: an entire function whose `n`-th power (`n ≥ 1`) is
   constant is itself constant (`exists_const_of_pow_eq_const`).
2. **Entire Fermat equations**: if `f, g : ℂ → ℂ` are entire, `c₁, c₂ ≠ 0`, `3 ≤ n`, and
   `c₁ * f z ^ n + c₂ * g z ^ n = 1` for all `z : ℂ`, then `f` and `g` are both constant
   (`eq_const_of_pow_add_pow_eq_one`).
3. **Two-term entire unit theorem**: if `f₁, f₂, g₁ : ℂ → ℂ` are entire with `c₁ ≠ 0`, `2 ≤ n`,
   `f₁ = c₁ * g₁^n`, `f₂` nowhere zero, and `f₁ + f₂ = 1`, then `f₁` and `f₂` are constant
   (`two_term_entire_unit_of_pow`).
4. **Three-term entire unit theorem**: if `f₁, f₂, f₃, g₁, g₂ : ℂ → ℂ` are entire with
   `c₁, c₂ ≠ 0`, `5 ≤ n`, `f₁ = c₁ * g₁^n`, `f₂ = c₂ * g₂^n`, `f₃` nowhere zero,
   `f₁ + f₂ + f₃ = 1`, and at least one of `f₁, f₂, f₃` is nonconstant, then one of `f₁, f₂, f₃`
   is identically `1` (`threeTerm_entire_unit_of_pow`,
   `threeTerm_entire_unit_of_pow_of_not_const_third`).
5. **Quadratic counterexamples**: nonconstant entire solutions exist for `n = 2` in both the
   two-term Fermat equation (`exists_nonconst_twoTerm_sq_eq_one`, showing the `3 ≤ n` bound is
   sharp) and the three-term unit equation (`exists_nonconst_threeTerm_sq_eq_one`).

## Main declarations

* `ValueDistribution.exists_const_of_pow_eq_const`
* `ValueDistribution.eq_const_of_pow_add_pow_eq_one`
* `ValueDistribution.two_term_entire_unit_of_pow`
* `ValueDistribution.threeTerm_entire_unit_of_pow`,
  `ValueDistribution.threeTerm_entire_unit_of_pow_of_not_const_third`
* `ValueDistribution.exists_nonconst_twoTerm_sq_eq_one`,
  `ValueDistribution.exists_nonconst_threeTerm_sq_eq_one`
-/

public section

open Asymptotics Filter Function MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ENNReal

namespace ValueDistribution

/-! ### Section 1: Power Constancy, Counting Bounds, and Entire Fermat Equations -/

private lemma meromorphic_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Meromorphic f := fun z ↦ (hf.analyticAt z).meromorphicAt

private lemma not_eventuallyEq_codiscrete_const_of_not_const {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : ¬ ∃ a, ∀ z, f z = a) :
    ¬ ∃ a : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ a := by
  rintro ⟨a, ha⟩
  refine hne ⟨a, fun z ↦ ?_⟩
  have hz : f =ᶠ[𝓝[≠] z] fun _ ↦ a := mem_codiscrete_iff_forall_mem_nhdsNE.mp ha z
  have hcont : ContinuousAt f z := hf.continuous.continuousAt
  have : NeBot (𝓝[≠] z) := inferInstance
  exact tendsto_nhds_unique hcont.continuousWithinAt.tendsto (tendsto_const_nhds.congr' hz.symm)

private lemma exists_const_of_differentiable_ne_zero_of_isBigO_log {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf_ne : ∀ z, f z ≠ 0)
    (hO : characteristic f ⊤ =O[atTop] Real.log) :
    ∃ c : ℂ, ∀ z, f z = c := by
  obtain ⟨P, hP⟩ := exists_polynomial_of_isBigO_characteristic_log hf hO
  have hno_root : ∀ z : ℂ, ¬ P.IsRoot z := fun z hz ↦ hf_ne z (by rw [hP z, hz])
  have hdeg0 : P.natDegree = 0 := by
    by_contra hne0
    have hdeg_pos : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp
      (Nat.pos_of_ne_zero hne0)
    obtain ⟨z, hz⟩ := Complex.exists_root hdeg_pos
    exact hno_root z hz
  refine ⟨P.eval 0, fun z ↦ ?_⟩
  have hPC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  rw [hP z, hPC, Polynomial.eval_C, Polynomial.eval_C]

/-- If `g : ℂ → ℂ` is entire, `1 ≤ n`, and `g z ^ n = w` for all `z : ℂ`, then `g` is
constant. -/
theorem exists_const_of_pow_eq_const {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {n : ℕ} (hn : 1 ≤ n) {w : ℂ} (heq : ∀ z, g z ^ n = w) :
    ∃ b : ℂ, ∀ z, g z = b := by
  have hbnd : Bornology.IsBounded (Set.range g) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max 1 ‖w‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases h1 : ‖g z‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · have hgt : 1 < ‖g z‖ := lt_of_not_ge h1
      have hpow : ‖g z‖ ≤ ‖g z‖ ^ n :=
        le_self_pow₀ hgt.le (Nat.one_le_iff_ne_zero.mp hn)
      rw [← norm_pow, heq z] at hpow
      exact hpow.trans (le_max_right _ _)
  exact hg.exists_const_forall_eq_of_bounded hbnd

private lemma truncatedLogCounting_top_eq_zero_of_differentiable {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) : truncatedLogCounting f ⊤ = 0 := by
  ext r
  have hf_nn : 0 ≤ divisor f univ :=
    (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  have hneg0 : (divisor f univ)⁻ = 0 := by
    ext z
    rw [Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.coe_zero,
      Pi.zero_apply, negPart_def]
    exact sup_eq_right.mpr (neg_nonpos.mpr (hf_nn z))
  simp [truncatedLogCounting_top, hneg0]

private lemma truncatedLogCounting_pow_mul_zero_le {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) {c : ℂ} (hc : c ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hfg : ∀ z, f z = c * g z ^ n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃r : ℝ⦄, 1 ≤ r →
      ((divisor f univ)⁺.truncate k (by omega)).logCounting r ≤
        ((k : ℝ) / (n : ℝ)) * characteristic f ⊤ r + K := by
  have hf_mero : Meromorphic f := meromorphic_of_differentiable hf
  have hg_mero : Meromorphic g := meromorphic_of_differentiable hg
  have hdiv_eq : divisor f univ = n • divisor g univ := by
    have hsmul : f = c • (g ^ n) := by ext z; simp [hfg z]
    rw [hsmul, divisor_const_smul hc, divisor_pow hg_mero.meromorphicOn n]
  have hg_nn : 0 ≤ divisor g univ :=
    (hg.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  have hpt : n • ((divisor f univ)⁺.truncate k (by omega)) ≤ k • (divisor f univ)⁺ := fun z ↦ by
    rw [Function.locallyFinsuppWithin.coe_nsmul, Function.locallyFinsuppWithin.coe_nsmul,
      Pi.smul_apply, Pi.smul_apply, Function.locallyFinsuppWithin.truncate_apply,
      Function.locallyFinsuppWithin.posPart_apply, nsmul_eq_mul, nsmul_eq_mul]
    have hgz : 0 ≤ divisor g univ z := hg_nn z
    have hfz : divisor f univ z = n * divisor g univ z := by
      rw [hdiv_eq, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul]
    rw [hfz, posPart_def, sup_eq_left.mpr (mul_nonneg (Int.natCast_nonneg n) hgz)]
    rcases eq_or_lt_of_le hgz with hz0 | hz_pos
    · simp [← hz0]
    · have h1_le : 1 ≤ divisor g univ z := hz_pos
      calc (n : ℤ) * min ((n : ℤ) * divisor g univ z) k
          ≤ (n : ℤ) * (k : ℤ) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (Int.natCast_nonneg n)
        _ ≤ (n : ℤ) * (k : ℤ) * divisor g univ z :=
            le_mul_of_one_le_right
              (mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg k)) h1_le
        _ = (k : ℤ) * ((n : ℤ) * divisor g univ z) := by ring
  let K₀ : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hK₀_nn : 0 ≤ K₀ := le_trans (abs_nonneg _) (le_max_left _ _)
  refine ⟨((k : ℝ) / (n : ℝ)) * K₀,
    mul_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)) hK₀_nn, fun r hr1 ↦ ?_⟩
  have hlog := Function.locallyFinsuppWithin.logCounting_le hpt hr1
  simp only [map_nsmul, Pi.smul_apply, nsmul_eq_mul, ← logCounting_zero] at hlog
  have hN0_le : logCounting f 0 r ≤ characteristic f ⊤ r + K₀ := by
    have hprox_nn : 0 ≤ proximity f 0 r := proximity_nonneg r
    have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le hf_mero (R := r))).1
    have hT0 : characteristic f⁻¹ ⊤ r = proximity f 0 r + logCounting f 0 r := by
      simp only [characteristic, Pi.add_apply, proximity_inv, logCounting_inv]
    dsimp only [K₀]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul_le : (n : ℝ) * ((divisor f univ)⁺.truncate k (by omega)).logCounting r ≤
      (k : ℝ) * (characteristic f ⊤ r + K₀) :=
    hlog.trans (mul_le_mul_of_nonneg_left hN0_le (Nat.cast_nonneg k))
  have hdiv_le : ((divisor f univ)⁺.truncate k (by omega)).logCounting r ≤
      ((k : ℝ) / (n : ℝ)) * (characteristic f ⊤ r + K₀) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
    linarith
  exact hdiv_le.trans_eq (by ring)

private lemma isBigO_characteristic_log_one_sub {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_O : characteristic f ⊤ =O[atTop] Real.log) :
    characteristic (fun z ↦ 1 - f z) ⊤ =O[atTop] Real.log := by
  have hneg_char : ∀ r, characteristic (fun z ↦ 1 - f z) ⊤ r =
      characteristic (fun z ↦ f z - 1) ⊤ r := fun r ↦ by
    have hneg_fn : (fun z ↦ 1 - f z) = (-1 : ℂ) • (fun z ↦ f z - 1) := by ext z; simp
    have hneg1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    rw [hneg_fn]
    simp only [characteristic, Pi.add_apply, proximity_top, Pi.smul_apply, smul_eq_mul,
      norm_mul, norm_neg, norm_one, one_mul, logCounting_top, divisor_const_smul hneg1]
  let K_c : ℝ := Real.posLog ‖(1 : ℂ)‖ + Real.log 2
  have hKc_nn : 0 ≤ K_c := add_nonneg Real.posLog_nonneg (Real.log_nonneg one_le_two)
  have h1_O : (fun _ : ℝ ↦ K_c) =O[atTop] Real.log := by
    refine IsBigO.of_bound K_c ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with r hr
    have hlog1 : 1 ≤ Real.log r := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hr
    rw [Real.norm_of_nonneg hKc_nn, Real.norm_of_nonneg (zero_le_one.trans hlog1)]
    exact le_mul_of_one_le_right hKc_nn hlog1
  refine IsBigO.trans (IsBigO.of_norm_eventuallyLE ?_) (hf_O.add h1_O)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hle := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := (1 : ℂ))
    (r := r) hf)).1
  rw [hneg_char r, Real.norm_of_nonneg (characteristic_nonneg hr1)]
  dsimp only [K_c]
  linarith

private lemma isBigO_characteristic_log_of_pow_mul_isBigO_log {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {c : ℂ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hO : characteristic (fun z ↦ c * g z ^ n) ⊤ =O[atTop] Real.log) :
    characteristic g ⊤ =O[atTop] Real.log := by
  have hg_mero : Meromorphic g := meromorphic_of_differentiable hg
  have hcm_mero : Meromorphic (fun _ : ℂ ↦ c⁻¹) := Meromorphic.const c⁻¹
  have hh_mero : Meromorphic (fun z ↦ c * g z ^ n) :=
    (Meromorphic.const c).mul (hg_mero.pow (n := n))
  have heq : (g ^ n) = (fun _ : ℂ ↦ c⁻¹) * (fun z ↦ c * g z ^ n) := by
    ext z; simp only [Pi.pow_apply, Pi.mul_apply]; field_simp [hc]
  have h1_O : (fun _ : ℝ ↦ Real.posLog ‖c⁻¹‖) =O[atTop] Real.log := by
    refine IsBigO.of_bound (Real.posLog ‖c⁻¹‖) ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with r hr
    have hlog1 : 1 ≤ Real.log r := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hr
    rw [Real.norm_of_nonneg Real.posLog_nonneg, Real.norm_of_nonneg (zero_le_one.trans hlog1)]
    exact le_mul_of_one_le_right Real.posLog_nonneg hlog1
  have hgn_O : characteristic (g ^ n) ⊤ =O[atTop] Real.log := by
    refine IsBigO.trans (IsBigO.of_norm_eventuallyLE ?_) (h1_O.add hO)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    rw [Real.norm_of_nonneg (characteristic_nonneg hr1), heq]
    simpa [characteristic_const] using characteristic_mul_top_le_add hcm_mero hh_mero hr1
  have h_eq : characteristic g ⊤ = fun r ↦ (n : ℝ)⁻¹ * characteristic (g ^ n) ⊤ r := by
    ext r
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [characteristic_pow_top hg_mero, Pi.smul_apply, nsmul_eq_mul]
    field_simp [hn0]
  rw [h_eq]
  exact hgn_O.const_mul_left ((n : ℝ)⁻¹)

/-- **Two-term entire Fermat theorem**: if `f, g : ℂ → ℂ` are entire, `c₁, c₂ ≠ 0`, `3 ≤ n`,
and `c₁ * f z ^ n + c₂ * g z ^ n = 1` for all `z : ℂ`, then both `f` and `g` are constant. -/
theorem eq_const_of_pow_add_pow_eq_one {f g : ℂ → ℂ} {c₁ c₂ : ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hn : 3 ≤ n)
    (heq : ∀ z, c₁ * f z ^ n + c₂ * g z ^ n = 1) :
    (∃ a, ∀ z, f z = a) ∧ (∃ b, ∀ z, g z = b) := by
  by_cases hf_c : ∃ a, ∀ z, f z = a
  · obtain ⟨a, ha⟩ := hf_c
    refine ⟨⟨a, ha⟩, exists_const_of_pow_eq_const hg (n := n) (by omega)
      (w := (1 - c₁ * a ^ n) / c₂) fun z ↦ ?_⟩
    have hz := heq z; rw [ha z] at hz; field_simp [hc₂]; linear_combination hz
  · let h : ℂ → ℂ := fun z ↦ c₁ * f z ^ n
    let h₂ : ℂ → ℂ := fun z ↦ (-c₂) * g z ^ n
    have hh_diff : Differentiable ℂ h := (hf.pow n).const_mul c₁
    have hh₂_diff : Differentiable ℂ h₂ := (hg.pow n).const_mul (-c₂)
    have hh_mero : Meromorphic h := meromorphic_of_differentiable hh_diff
    have hh_nc : ¬ ∃ w, h =ᶠ[codiscrete ℂ] fun _ ↦ w := by
      refine not_eventuallyEq_codiscrete_const_of_not_const hh_diff ?_
      rintro ⟨w, hw⟩
      exact hf_c (exists_const_of_pow_eq_const hf (n := n) (by omega) (w := w / c₁) fun z ↦ by
        have hzw := hw z; dsimp only [h] at hzw; field_simp [hc₁]; linear_combination hzw)
    obtain ⟨E, _, _, hE_vol, C, _, hsmt⟩ :=
      second_main_theorem hh_mero hh_nc ({0, 1} : Finset ℂ)
    obtain ⟨K₁, hK₁_nn, hbd₁⟩ :=
      truncatedLogCounting_pow_mul_zero_le hh_diff hf hc₁ (by omega) (k := 1) fun _ ↦ rfl
    obtain ⟨K₂, hK₂_nn, hbd₂⟩ :=
      truncatedLogCounting_pow_mul_zero_le hh₂_diff hg (neg_ne_zero.mpr hc₂)
        (by omega) (k := 1) fun _ ↦ rfl
    have hh₂_eq : (fun z ↦ h z - 1) = h₂ := by
      ext z; dsimp only [h, h₂]; linear_combination heq z
    have hshift : ∀ r, characteristic h₂ ⊤ r ≤
        characteristic h ⊤ r + (Real.posLog ‖(1 : ℂ)‖ + Real.log 2) := fun r ↦ by
      have hsh := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le
        (a₀ := (1 : ℂ)) hh_mero (r := r))).1
      rw [← hh₂_eq]
      linarith
    let K₂' : ℝ := (1 / (n : ℝ)) * (Real.posLog ‖(1 : ℂ)‖ + Real.log 2) + K₂
    have hK₂'_nn : 0 ≤ K₂' := add_nonneg (mul_nonneg (by positivity)
      (add_nonneg Real.posLog_nonneg (Real.log_nonneg one_le_two))) hK₂_nn
    have hh_bigO : characteristic h ⊤ =O[atTop] Real.log := by
      refine isBigO_characteristic_log_of_eventually_notMem_volume_lt_top hh_mero hE_vol
        (C := 3 * (C + K₁ + K₂')) fun r hr1 hrE ↦ ?_
      have hsmt_r := hsmt hr1 hrE
      have hcard : (({0, 1} : Finset ℂ).card : ℝ) - 1 = 1 := by
        rw [Finset.card_pair zero_ne_one]; norm_num
      have hsum_t : ∑ a ∈ ({0, 1} : Finset ℂ), truncatedLogCounting h a r =
          truncatedLogCounting h 0 r + truncatedLogCounting h 1 r :=
        Finset.sum_pair zero_ne_one
      rw [hcard, one_mul, hsum_t, truncatedLogCounting_top_eq_zero_of_differentiable hh_diff,
        Pi.zero_apply, add_zero] at hsmt_r
      have hb1 : truncatedLogCounting h 0 r ≤ (1 / (n : ℝ)) * characteristic h ⊤ r + K₁ := by
        simpa [truncatedLogCounting_zero] using hbd₁ hr1
      have hb2 : truncatedLogCounting h 1 r ≤ (1 / (n : ℝ)) * characteristic h ⊤ r + K₂' := by
        change truncatedLogCounting h ((1 : ℂ) : WithTop ℂ) r ≤ _
        rw [truncatedLogCounting_coe, hh₂_eq, ← truncatedLogCounting_zero]
        have h2 := hbd₂ hr1
        simp only [Nat.cast_one, ← truncatedLogCounting_zero] at h2
        have hsh_r := mul_le_mul_of_nonneg_left (hshift r) (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
        dsimp only [K₂']
        linarith
      have h3n : (2 : ℝ) / (n : ℝ) ≤ 2 / 3 :=
        div_le_div_of_nonneg_left zero_le_two (by norm_num) (Nat.ofNat_le_cast.mpr hn)
      have hmul_le : ((2 : ℝ) / (n : ℝ)) * characteristic h ⊤ r ≤
          (2 / 3 : ℝ) * characteristic h ⊤ r :=
        mul_le_mul_of_nonneg_right h3n (characteristic_nonneg hr1)
      have hL_ge1 : 1 ≤ Real.posLog (characteristic h ⊤ r) + Real.log r + 1 := by
        linarith [Real.posLog_nonneg (x := characteristic h ⊤ r), Real.log_nonneg hr1]
      have hK_le : K₁ + K₂' ≤ (K₁ + K₂') *
          (Real.posLog (characteristic h ⊤ r) + Real.log r + 1) :=
        le_mul_of_one_le_right (add_nonneg hK₁_nn hK₂'_nn) hL_ge1
      have heq_mul : (1 / (n : ℝ)) * characteristic h ⊤ r +
          (1 / (n : ℝ)) * characteristic h ⊤ r = ((2 : ℝ) / (n : ℝ)) * characteristic h ⊤ r := by
        ring
      linarith
    have hf_O : characteristic f ⊤ =O[atTop] Real.log :=
      isBigO_characteristic_log_of_pow_mul_isBigO_log hf hc₁ (by omega) hh_bigO
    have hg_O : characteristic g ⊤ =O[atTop] Real.log := by
      have hc2_eq : (fun z ↦ 1 - h z) = fun z ↦ c₂ * g z ^ n := by
        ext z; dsimp only [h]; linear_combination -heq z
      have hh₂_O : characteristic (fun z ↦ c₂ * g z ^ n) ⊤ =O[atTop] Real.log := by
        rw [← hc2_eq]; exact isBigO_characteristic_log_one_sub hh_mero hh_bigO
      exact isBigO_characteristic_log_of_pow_mul_isBigO_log hg hc₂ (by omega) hh₂_O
    obtain ⟨F, hF⟩ := exists_polynomial_of_isBigO_characteristic_log hf hf_O
    obtain ⟨G, hG⟩ := exists_polynomial_of_isBigO_characteristic_log hg hg_O
    have hpoly_eq : Polynomial.C c₁ * F ^ n + Polynomial.C c₂ * G ^ n = 1 := by
      refine Polynomial.funext fun z ↦ ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_one, ← hF z, ← hG z]
      exact heq z
    have hF_deg : 1 ≤ F.natDegree := by
      by_contra! h0
      have hFC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : F.natDegree = 0)
      exact hf_c ⟨F.eval 0, fun z ↦ by rw [hF z, hFC, Polynomial.eval_C, Polynomial.eval_C]⟩
    have hG_deg : G.natDegree = F.natDegree := by
      have hG_eq : Polynomial.C c₂ * G ^ n = 1 - Polynomial.C c₁ * F ^ n := by
        linear_combination hpoly_eq
      have h_lhs : (Polynomial.C c₂ * G ^ n).natDegree = n * G.natDegree := by
        rw [Polynomial.natDegree_C_mul hc₂, Polynomial.natDegree_pow]
      have hCF_deg : (Polynomial.C c₁ * F ^ n).natDegree = n * F.natDegree := by
        rw [Polynomial.natDegree_C_mul hc₁, Polynomial.natDegree_pow]
      have h_lt : (1 : Polynomial ℂ).natDegree < (Polynomial.C c₁ * F ^ n).natDegree := by
        rw [Polynomial.natDegree_one, hCF_deg]; nlinarith
      have h_rhs : (1 - Polynomial.C c₁ * F ^ n).natDegree = n * F.natDegree := by
        rw [sub_eq_add_neg,
          Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa using h_lt),
          Polynomial.natDegree_neg, hCF_deg]
      have heq_deg := congrArg Polynomial.natDegree hG_eq
      rw [h_lhs, h_rhs] at heq_deg
      exact Nat.eq_of_mul_eq_mul_left (by omega) heq_deg
    have hcop_pow : IsCoprime (F ^ n) (G ^ n) := ⟨Polynomial.C c₁, Polynomial.C c₂, hpoly_eq⟩
    have hcop : IsCoprime F G := (IsCoprime.pow_iff (by omega) (by omega)).mp hcop_pow
    have hderiv_eq : Polynomial.C (c₁ * (n : ℂ)) * F ^ (n - 1) * F.derivative =
        -(Polynomial.C (c₂ * (n : ℂ)) * G ^ (n - 1) * G.derivative) := by
      have hd := congrArg Polynomial.derivative hpoly_eq
      simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
        Polynomial.derivative_pow, Polynomial.derivative_one] at hd
      simp only [Polynomial.C_mul]
      linear_combination hd
    have hcop_nm1 : IsCoprime (F ^ (n - 1)) (G ^ (n - 1)) := hcop.pow
    have hF_dvd_G' : F ^ (n - 1) ∣ G.derivative := by
      have h1 : F ^ (n - 1) ∣ G ^ (n - 1) * (Polynomial.C (c₂ * (n : ℂ)) * G.derivative) :=
        ⟨-(Polynomial.C (c₁ * (n : ℂ)) * F.derivative), by linear_combination hderiv_eq⟩
      have hunit : IsUnit (Polynomial.C (c₂ * (n : ℂ))) :=
        Polynomial.isUnit_C.mpr (mul_ne_zero hc₂ (Nat.cast_ne_zero.mpr (by omega))).isUnit
      exact hunit.dvd_mul_left.mp (hcop_nm1.dvd_of_dvd_mul_left h1)
    have hG_dvd_F' : G ^ (n - 1) ∣ F.derivative := by
      have h1 : G ^ (n - 1) ∣ F ^ (n - 1) * (Polynomial.C (c₁ * (n : ℂ)) * F.derivative) :=
        ⟨-(Polynomial.C (c₂ * (n : ℂ)) * G.derivative), by linear_combination hderiv_eq⟩
      have hunit : IsUnit (Polynomial.C (c₁ * (n : ℂ))) :=
        Polynomial.isUnit_C.mpr (mul_ne_zero hc₁ (Nat.cast_ne_zero.mpr (by omega))).isUnit
      exact hunit.dvd_mul_left.mp (hcop_nm1.symm.dvd_of_dvd_mul_left h1)
    have hF'_ne0 : F.derivative ≠ 0 := fun h0 ↦ by
      have := Polynomial.derivative_eq_zero.mp h0; omega
    have hG'_ne0 : G.derivative ≠ 0 := fun h0 ↦ by
      have := Polynomial.derivative_eq_zero.mp h0; omega
    have hdvd1 := Polynomial.natDegree_le_of_dvd hF_dvd_G' hG'_ne0
    have hdvd2 := Polynomial.natDegree_le_of_dvd hG_dvd_F' hF'_ne0
    rw [Polynomial.natDegree_pow] at hdvd1 hdvd2
    have hlt1 := Polynomial.natDegree_derivative_lt (p := G) (by omega)
    have hlt2 := Polynomial.natDegree_derivative_lt (p := F) (by omega)
    have hn2 : 2 ≤ n - 1 := by omega
    have hmul_le : 2 * F.natDegree ≤ (n - 1) * F.natDegree := Nat.mul_le_mul_right _ hn2
    omega

/-! ### Section 2: Two-Term and Three-Term Entire Unit Theorems -/

/-- **Two-term entire unit theorem**: if `f₁, f₂, g₁ : ℂ → ℂ` are entire with `c₁ ≠ 0`, `2 ≤ n`,
`f₁ z = c₁ * g₁ z ^ n`, `f₂ z ≠ 0`, and `f₁ z + f₂ z = 1` for all `z : ℂ`, then both `f₁` and
`f₂` are constant. -/
theorem two_term_entire_unit_of_pow {f₁ f₂ g₁ : ℂ → ℂ} {c₁ : ℂ} {n : ℕ}
    (hf₁ : Differentiable ℂ f₁) (hf₂ : Differentiable ℂ f₂) (hg₁ : Differentiable ℂ g₁)
    (hc₁ : c₁ ≠ 0) (hn : 2 ≤ n)
    (hf₁_eq : ∀ z, f₁ z = c₁ * g₁ z ^ n) (hf₂_ne : ∀ z, f₂ z ≠ 0)
    (hsum : ∀ z, f₁ z + f₂ z = 1) :
    (∃ a, ∀ z, f₁ z = a) ∧ (∃ b, ∀ z, f₂ z = b) := by
  by_cases hf₁_c : ∃ a, ∀ z, f₁ z = a
  · obtain ⟨a, ha⟩ := hf₁_c
    exact ⟨⟨a, ha⟩, 1 - a, fun z ↦ by linear_combination hsum z - ha z⟩
  · have hf₁_mero : Meromorphic f₁ := meromorphic_of_differentiable hf₁
    have hf₁_nc : ¬ ∃ w, f₁ =ᶠ[codiscrete ℂ] fun _ ↦ w :=
      not_eventuallyEq_codiscrete_const_of_not_const hf₁ hf₁_c
    obtain ⟨E, _, _, hE_vol, C, _, hsmt⟩ :=
      second_main_theorem hf₁_mero hf₁_nc ({0, 1} : Finset ℂ)
    have hdiv_one : truncatedLogCounting f₁ 1 = 0 := by
      ext r
      have hsub_eq : (fun w ↦ f₁ w - 1) = fun w ↦ -f₂ w := by
        ext w; linear_combination hsum w
      have hsub_div : divisor (fun w ↦ f₁ w - 1) univ = 0 := by
        ext z
        rw [hsub_eq, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
        have hm_neg : Meromorphic (fun w ↦ -f₂ w) := meromorphic_of_differentiable hf₂.neg
        have han : AnalyticAt ℂ (fun w ↦ -f₂ w) z := hf₂.neg.analyticAt z
        rw [divisor_apply hm_neg.meromorphicOn (mem_univ z), han.meromorphicOrderAt_eq,
          han.analyticOrderAt_eq_zero.mpr (neg_ne_zero.mpr (hf₂_ne z))]
        simp
      change truncatedLogCounting f₁ ((1 : ℂ) : WithTop ℂ) r = 0
      rw [truncatedLogCounting_coe, hsub_div]
      simp
    obtain ⟨K₀, hK₀_nn, hbd₀⟩ :=
      truncatedLogCounting_pow_mul_zero_le hf₁ hg₁ hc₁ (n := n) (by omega) (k := 1) hf₁_eq
    have hf₁_O : characteristic f₁ ⊤ =O[atTop] Real.log := by
      refine isBigO_characteristic_log_of_eventually_notMem_volume_lt_top hf₁_mero hE_vol
        (C := 2 * (C + K₀)) fun r hr1 hrE ↦ ?_
      have hsmt_r := hsmt hr1 hrE
      have hcard : (({0, 1} : Finset ℂ).card : ℝ) - 1 = 1 := by
        rw [Finset.card_pair zero_ne_one]; norm_num
      have hsum_t : ∑ a ∈ ({0, 1} : Finset ℂ), truncatedLogCounting f₁ a r =
          truncatedLogCounting f₁ 0 r + truncatedLogCounting f₁ 1 r :=
        Finset.sum_pair zero_ne_one
      rw [hcard, one_mul, hsum_t, truncatedLogCounting_top_eq_zero_of_differentiable hf₁,
        hdiv_one, Pi.zero_apply, add_zero, add_zero] at hsmt_r
      have hb0 : truncatedLogCounting f₁ 0 r ≤ (1 / (n : ℝ)) * characteristic f₁ ⊤ r + K₀ := by
        simpa [truncatedLogCounting_zero] using hbd₀ hr1
      have h1n : (1 : ℝ) / (n : ℝ) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (Nat.ofNat_le_cast.mpr hn)
      have hmul_le : (1 / (n : ℝ)) * characteristic f₁ ⊤ r ≤
          (1 / 2 : ℝ) * characteristic f₁ ⊤ r :=
        mul_le_mul_of_nonneg_right h1n (characteristic_nonneg hr1)
      have hL_ge1 : 1 ≤ Real.posLog (characteristic f₁ ⊤ r) + Real.log r + 1 := by
        linarith [Real.posLog_nonneg (x := characteristic f₁ ⊤ r), Real.log_nonneg hr1]
      have hK_le : K₀ ≤ K₀ * (Real.posLog (characteristic f₁ ⊤ r) + Real.log r + 1) :=
        le_mul_of_one_le_right hK₀_nn hL_ge1
      linarith
    have hf₂_O : characteristic f₂ ⊤ =O[atTop] Real.log := by
      have hf₂_eq : f₂ = fun z ↦ 1 - f₁ z := by ext z; linear_combination hsum z
      rw [hf₂_eq]
      exact isBigO_characteristic_log_one_sub hf₁_mero hf₁_O
    obtain ⟨b, hb⟩ := exists_const_of_differentiable_ne_zero_of_isBigO_log hf₂ hf₂_ne hf₂_O
    exact ⟨⟨1 - b, fun z ↦ by linear_combination hsum z - hb z⟩, ⟨b, hb⟩⟩

private lemma const_of_add_add_eq_one_of_const_first {f₁ f₂ f₃ g : ℂ → ℂ} {c a : ℂ} {n : ℕ}
    (hf₂ : Differentiable ℂ f₂) (hf₃ : Differentiable ℂ f₃) (hg : Differentiable ℂ g)
    (hc : c ≠ 0) (hn : 2 ≤ n) (hf₂_eq : ∀ z, f₂ z = c * g z ^ n)
    (hf₃_ne : ∀ z, f₃ z ≠ 0) (hsum : ∀ z, f₁ z + f₂ z + f₃ z = 1)
    (ha : ∀ z, f₁ z = a) (ha1 : a ≠ 1) :
    (∃ b, ∀ z, f₂ z = b) ∧ (∃ d, ∀ z, f₃ z = d) := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
  obtain ⟨⟨b, hb⟩, ⟨d, hd⟩⟩ := two_term_entire_unit_of_pow (hf₂.div_const (1 - a))
    (hf₃.div_const (1 - a)) hg (div_ne_zero hc h1a) (n := n) hn
    (fun z ↦ by rw [hf₂_eq z]; ring) (fun z ↦ div_ne_zero (hf₃_ne z) h1a)
    (fun z ↦ by have hz := hsum z; rw [ha z] at hz; field_simp [h1a]; linear_combination hz)
  exact ⟨⟨b * (1 - a), fun z ↦ by
    have := hb z; field_simp [h1a] at this; linear_combination this⟩,
    ⟨d * (1 - a), fun z ↦ by
    have := hd z; field_simp [h1a] at this; linear_combination this⟩⟩

/-- **Three-term entire unit theorem**: if `f₁, f₂, f₃, g₁, g₂ : ℂ → ℂ` are entire with
`c₁, c₂ ≠ 0`, `5 ≤ n`, `f₁ = c₁ * g₁^n`, `f₂ = c₂ * g₂^n`, `f₃` nowhere zero,
`f₁ + f₂ + f₃ = 1`, and at least one of `f₁, f₂, f₃` is nonconstant, then one of `f₁, f₂, f₃` is
identically `1`. -/
theorem threeTerm_entire_unit_of_pow {f₁ f₂ f₃ g₁ g₂ : ℂ → ℂ} {c₁ c₂ : ℂ} {n : ℕ}
    (hf₁ : Differentiable ℂ f₁) (hf₂ : Differentiable ℂ f₂) (hf₃ : Differentiable ℂ f₃)
    (hg₁ : Differentiable ℂ g₁) (hg₂ : Differentiable ℂ g₂)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hn : 5 ≤ n)
    (hf₁_eq : ∀ z, f₁ z = c₁ * g₁ z ^ n) (hf₂_eq : ∀ z, f₂ z = c₂ * g₂ z ^ n)
    (hf₃_ne : ∀ z, f₃ z ≠ 0) (hsum : ∀ z, f₁ z + f₂ z + f₃ z = 1)
    (hnc : (¬ ∃ a, ∀ z, f₁ z = a) ∨ (¬ ∃ a, ∀ z, f₂ z = a) ∨ (¬ ∃ a, ∀ z, f₃ z = a)) :
    (∀ z, f₁ z = 1) ∨ (∀ z, f₂ z = 1) ∨ (∀ z, f₃ z = 1) := by
  by_cases hf₁_c : ∃ a, ∀ z, f₁ z = a
  · obtain ⟨a, ha⟩ := hf₁_c
    by_cases ha1 : a = 1
    · exact Or.inl fun z ↦ (ha z).trans ha1
    · exfalso
      obtain ⟨hf₂_c, hf₃_c⟩ := const_of_add_add_eq_one_of_const_first hf₂ hf₃ hg₂ hc₂
        (by omega) hf₂_eq hf₃_ne hsum ha ha1
      rcases hnc with h | h | h
      · exact h ⟨a, ha⟩
      · exact h hf₂_c
      · exact h hf₃_c
  by_cases hf₂_c : ∃ b, ∀ z, f₂ z = b
  · obtain ⟨b, hb⟩ := hf₂_c
    by_cases hb1 : b = 1
    · exact Or.inr (Or.inl fun z ↦ (hb z).trans hb1)
    · exfalso
      obtain ⟨hf₁_c', hf₃_c⟩ := const_of_add_add_eq_one_of_const_first hf₁ hf₃ hg₁ hc₁
        (by omega) hf₁_eq hf₃_ne (fun z ↦ by linear_combination hsum z) hb hb1
      rcases hnc with h | h | h
      · exact h hf₁_c'
      · exact h ⟨b, hb⟩
      · exact h hf₃_c
  by_cases hf₃_c : ∃ c, ∀ z, f₃ z = c
  · obtain ⟨c, hc⟩ := hf₃_c
    by_cases hc1 : c = 1
    · exact Or.inr (Or.inr fun z ↦ (hc z).trans hc1)
    · exfalso
      have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
      obtain ⟨⟨a, ha⟩, _⟩ := eq_const_of_pow_add_pow_eq_one hg₁ hg₂
        (div_ne_zero hc₁ h1c) (div_ne_zero hc₂ h1c) (n := n) (by omega)
        (fun z ↦ by
          have hz := hsum z; rw [hc z, hf₁_eq z, hf₂_eq z] at hz
          field_simp [h1c]; linear_combination hz)
      exact hf₁_c ⟨c₁ * a ^ n, fun z ↦ by rw [hf₁_eq z, ha z]⟩
  exfalso
  have hf₁_mero := meromorphic_of_differentiable hf₁
  have hf₂_mero := meromorphic_of_differentiable hf₂
  have hf₃_mero := meromorphic_of_differentiable hf₃
  have hf₁_ne0 : ¬ (f₁ =ᶠ[codiscrete ℂ] 0) := fun h0 ↦
    not_eventuallyEq_codiscrete_const_of_not_const hf₁ hf₁_c ⟨0, h0⟩
  have hf₂_ne0 : ¬ (f₂ =ᶠ[codiscrete ℂ] 0) := fun h0 ↦
    not_eventuallyEq_codiscrete_const_of_not_const hf₂ hf₂_c ⟨0, h0⟩
  have hf₃_ne0 : ¬ (f₃ =ᶠ[codiscrete ℂ] 0) := fun h0 ↦
    not_eventuallyEq_codiscrete_const_of_not_const hf₃ hf₃_c ⟨0, h0⟩
  by_cases hW : wronskianTwo (deriv f₁) (deriv f₂) =ᶠ[codiscrete ℂ] 0
  · have hdf₁_ne0 : ¬ (deriv f₁ =ᶠ[codiscrete ℂ] 0) := fun hd0 ↦
      not_eventuallyEq_codiscrete_const_of_not_const hf₁ hf₁_c
        (exists_const_eventuallyEq_codiscrete_of_deriv_eventuallyEq_zero hf₁_mero hd0)
    obtain ⟨c, hc⟩ := exists_const_eventuallyEq_codiscrete_of_wronskianTwo_eq_zero
      hf₁_mero.deriv hf₂_mero.deriv hdf₁_ne0 hW
    have hderiv_eq : ∀ z, deriv f₂ z = c * deriv f₁ z := fun z ↦ by
      have hnhds : deriv f₂ =ᶠ[𝓝[≠] z] fun w ↦ c * deriv f₁ w :=
        mem_codiscrete_iff_forall_mem_nhdsNE.mp hc z
      have hcont₁ : ContinuousAt (deriv f₂) z := (hf₂.analyticAt z).deriv.continuousAt
      have hcont₂ : ContinuousAt (fun w ↦ c * deriv f₁ w) z :=
        (continuousAt_const.mul (hf₁.analyticAt z).deriv.continuousAt)
      have : NeBot (𝓝[≠] z) := inferInstance
      exact tendsto_nhds_unique hcont₁.continuousWithinAt.tendsto
        (hcont₂.continuousWithinAt.tendsto.congr' hnhds.symm)
    have hdiff_sub : Differentiable ℂ (fun z ↦ f₂ z - c * f₁ z) := hf₂.sub (hf₁.const_mul c)
    have hderiv_sub : ∀ z, deriv (fun w ↦ f₂ w - c * f₁ w) z = 0 := fun z ↦ by
      have hd := (hf₂ z).hasDerivAt.sub ((hf₁ z).hasDerivAt.const_mul c)
      rw [show (fun w ↦ f₂ w - c * f₁ w) = f₂ - fun y ↦ c * f₁ y from rfl, hd.deriv,
        hderiv_eq z, sub_self]
    let d : ℂ := f₂ 0 - c * f₁ 0
    have hf₂_lin : ∀ z, f₂ z = c * f₁ z + d := fun z ↦ by
      have heq0 := is_const_of_deriv_eq_zero hdiff_sub hderiv_sub z 0
      dsimp only [d]; linear_combination heq0
    have hc_ne0 : c ≠ 0 := fun hc0 ↦
      hf₂_c ⟨d, fun z ↦ by rw [hf₂_lin z, hc0, zero_mul, zero_add]⟩
    by_cases hc1 : 1 + c = 0
    · exact hf₃_c ⟨1 - d, fun z ↦ by
        have hz := hsum z; rw [hf₂_lin z] at hz; linear_combination hz - f₁ z * hc1⟩
    · by_cases hd1 : 1 - d = 0
      · have h13 : ∀ z, f₃ z = -(1 + c) * f₁ z := fun z ↦ by
          have hz := hsum z; rw [hf₂_lin z] at hz; linear_combination hz + hd1
        have hf₁_nz : ∀ z, f₁ z ≠ 0 := fun z h0 ↦ hf₃_ne z (by rw [h13 z, h0, mul_zero])
        obtain ⟨⟨b, hb⟩, _⟩ := two_term_entire_unit_of_pow hf₂ (hf₁.const_mul (-c)) hg₂
          hc₂ (n := n) (by omega) hf₂_eq
          (fun z ↦ mul_ne_zero (neg_ne_zero.mpr hc_ne0) (hf₁_nz z))
          (fun z ↦ by rw [hf₂_lin z]; linear_combination -hd1)
        exact hf₂_c ⟨b, hb⟩
      · obtain ⟨⟨a, ha⟩, _⟩ := two_term_entire_unit_of_pow
          (hf₁.const_mul ((1 + c) / (1 - d))) (hf₃.const_mul (1 / (1 - d))) hg₁
          (mul_ne_zero (div_ne_zero hc1 hd1) hc₁) (n := n) (by omega)
          (fun z ↦ by rw [hf₁_eq z]; ring)
          (fun z ↦ mul_ne_zero (one_div_ne_zero hd1) (hf₃_ne z))
          (fun z ↦ by
            have hz := hsum z; rw [hf₂_lin z] at hz
            field_simp [hd1]; linear_combination hz)
        exact hf₁_c ⟨a * ((1 - d) / (1 + c)), fun z ↦ by
          have := ha z; field_simp [hc1, hd1] at this ⊢; linear_combination this⟩
  · have hsum_231 : ∀ z, f₂ z + f₃ z + f₁ z = 1 := fun z ↦ by linear_combination hsum z
    have hsum_312 : ∀ z, f₃ z + f₁ z + f₂ z = 1 := fun z ↦ by linear_combination hsum z
    have hW_23 := wronskianTwo_deriv_cyclic hf₁_mero hf₂_mero hf₃_mero hsum
    have hW_31 := hW_23.trans (wronskianTwo_deriv_cyclic hf₂_mero hf₃_mero hf₁_mero hsum_231)
    have hW23 : ¬ (wronskianTwo (deriv f₂) (deriv f₃) =ᶠ[codiscrete ℂ] 0) :=
      fun h0 ↦ hW (hW_23.trans h0)
    have hW31 : ¬ (wronskianTwo (deriv f₃) (deriv f₁) =ᶠ[codiscrete ℂ] 0) :=
      fun h0 ↦ hW (hW_31.trans h0)
    obtain ⟨E₁, _, hE₁_v, C₁, _, hbd₁⟩ :=
      characteristic_le_sum_truncatedLogCounting_two_of_add_add_eq_one
        hf₁_mero hf₂_mero hf₃_mero hsum hf₁_ne0 hf₂_ne0 hf₃_ne0 hW
    obtain ⟨E₂, _, hE₂_v, C₂, _, hbd₂⟩ :=
      characteristic_le_sum_truncatedLogCounting_two_of_add_add_eq_one
        hf₂_mero hf₃_mero hf₁_mero hsum_231 hf₂_ne0 hf₃_ne0 hf₁_ne0 hW23
    obtain ⟨E₃, _, hE₃_v, C₃, _, hbd₃⟩ :=
      characteristic_le_sum_truncatedLogCounting_two_of_add_add_eq_one
        hf₃_mero hf₁_mero hf₂_mero hsum_312 hf₃_ne0 hf₁_ne0 hf₂_ne0 hW31
    have hdiv_3_zero : ((divisor f₃ univ)⁺.truncate 2 (by norm_num)).logCounting = 0 := by
      ext r
      have hdiv3 : divisor f₃ univ = 0 := by
        ext z
        have han : AnalyticAt ℂ f₃ z := hf₃.analyticAt z
        rw [divisor_apply hf₃_mero.meromorphicOn (mem_univ z), han.meromorphicOrderAt_eq,
          han.analyticOrderAt_eq_zero.mpr (hf₃_ne z)]
        simp
      simp [hdiv3]
    obtain ⟨K₁, hK₁_nn, hN2_1⟩ :=
      truncatedLogCounting_pow_mul_zero_le hf₁ hg₁ hc₁ (n := n) (by omega) (k := 2) hf₁_eq
    obtain ⟨K₂, hK₂_nn, hN2_2⟩ :=
      truncatedLogCounting_pow_mul_zero_le hf₂ hg₂ hc₂ (n := n) (by omega) (k := 2) hf₂_eq
    let E : Set ℝ := E₁ ∪ E₂ ∪ E₃
    have hE_vol : volume E < ⊤ := measure_union_lt_top (measure_union_lt_top hE₁_v hE₂_v) hE₃_v
    let M_char : ℝ → ℝ := fun r ↦
      max (characteristic f₁ ⊤ r) (max (characteristic f₂ ⊤ r) (characteristic f₃ ⊤ r))
    have hM_mono : MonotoneOn M_char (Ici 1) := fun x hx y hy hxy ↦
      max_le_max
        (characteristic_monotoneOn hf₁_mero (zero_lt_one.trans_le hx)
          (zero_lt_one.trans_le hy) hxy)
        (max_le_max
          (characteristic_monotoneOn hf₂_mero (zero_lt_one.trans_le hx)
            (zero_lt_one.trans_le hy) hxy)
          (characteristic_monotoneOn hf₃_mero (zero_lt_one.trans_le hx)
            (zero_lt_one.trans_le hy) hxy))
    have hM_nn : ∀ ⦃r : ℝ⦄, 1 ≤ r → 0 ≤ M_char r := fun r hr1 ↦
      (characteristic_nonneg hr1).trans (le_max_left _ _)
    let C_tot : ℝ := 5 * (max C₁ (max C₂ C₃) + K₁ + K₂)
    have hM_O : M_char =O[atTop] Real.log := by
      refine isBigO_log_of_monotoneOn_eventually_notMem_volume_lt_top hM_mono hM_nn hE_vol
        (C := C_tot) fun r hr1 hrE ↦ ?_
      obtain ⟨hrE₁, hrE₂, hrE₃⟩ : r ∉ E₁ ∧ r ∉ E₂ ∧ r ∉ E₃ := by
        simpa [E, not_or, and_assoc] using hrE
      have hb1 := hbd₁ hr1 hrE₁
      have hb2 := hbd₂ hr1 hrE₂
      have hb3 := hbd₃ hr1 hrE₃
      rw [truncatedLogCounting_top_eq_zero_of_differentiable hf₁,
        truncatedLogCounting_top_eq_zero_of_differentiable hf₂,
        truncatedLogCounting_top_eq_zero_of_differentiable hf₃, hdiv_3_zero] at hb1 hb2 hb3
      simp only [Pi.zero_apply, add_zero, mul_zero] at hb1 hb2 hb3
      have h2n : (2 : ℝ) / (n : ℝ) ≤ 2 / 5 :=
        div_le_div_of_nonneg_left zero_le_two (by norm_num) (Nat.ofNat_le_cast.mpr hn)
      have hN2_sum : ((divisor f₁ univ)⁺.truncate 2 (by norm_num)).logCounting r +
          ((divisor f₂ univ)⁺.truncate 2 (by norm_num)).logCounting r ≤
          (4 / 5 : ℝ) * M_char r + K₁ + K₂ := by
        have h1_n := hN2_1 hr1
        have h2_n := hN2_2 hr1
        simp only [Nat.cast_ofNat] at h1_n h2_n
        have h1 : ((divisor f₁ univ)⁺.truncate 2 (by norm_num)).logCounting r ≤
            (2 / 5 : ℝ) * M_char r + K₁ :=
          h1_n.trans (add_le_add
            (mul_le_mul h2n (le_max_left _ _) (characteristic_nonneg hr1) (by norm_num)) le_rfl)
        have h2 : ((divisor f₂ univ)⁺.truncate 2 (by norm_num)).logCounting r ≤
            (2 / 5 : ℝ) * M_char r + K₂ :=
          h2_n.trans (add_le_add (mul_le_mul h2n
            ((le_max_left _ _).trans (le_max_right _ _))
            (characteristic_nonneg hr1) (by norm_num)) le_rfl)
        linarith
      have hmax_perm1 : max (characteristic f₂ ⊤ r)
          (max (characteristic f₃ ⊤ r) (characteristic f₁ ⊤ r)) = M_char r := by
        dsimp only [M_char]; rw [max_comm (characteristic f₃ ⊤ r), max_left_comm]
      have hmax_perm2 : max (characteristic f₃ ⊤ r)
          (max (characteristic f₁ ⊤ r) (characteristic f₂ ⊤ r)) = M_char r := by
        dsimp only [M_char]; rw [max_left_comm, max_comm (characteristic f₃ ⊤ r)]
      rw [hmax_perm1] at hb2
      rw [hmax_perm2] at hb3
      let C_max : ℝ := max C₁ (max C₂ C₃)
      have hL_ge1 : 1 ≤ Real.posLog (M_char r) + Real.log r + 1 := by
        linarith [Real.posLog_nonneg (x := M_char r), Real.log_nonneg hr1]
      have hL_nn : 0 ≤ Real.posLog (M_char r) + Real.log r + 1 := zero_le_one.trans hL_ge1
      have hb_max (i : ℝ) (hi : i ≤ C_max) :
          i * (Real.posLog (M_char r) + Real.log r + 1) ≤
            C_max * (Real.posLog (M_char r) + Real.log r + 1) :=
        mul_le_mul_of_nonneg_right hi hL_nn
      have hK_le : K₁ + K₂ ≤ (K₁ + K₂) * (Real.posLog (M_char r) + Real.log r + 1) :=
        le_mul_of_one_le_right (add_nonneg hK₁_nn hK₂_nn) hL_ge1
      have hT1 : characteristic f₁ ⊤ r ≤ (4 / 5 : ℝ) * M_char r +
          (C_max + K₁ + K₂) * (Real.posLog (M_char r) + Real.log r + 1) := by
        have := hb_max C₁ (le_max_left _ _); linarith
      have hT2 : characteristic f₂ ⊤ r ≤ (4 / 5 : ℝ) * M_char r +
          (C_max + K₁ + K₂) * (Real.posLog (M_char r) + Real.log r + 1) := by
        have := hb_max C₂ ((le_max_left _ _).trans (le_max_right _ _)); linarith
      have hT3 : characteristic f₃ ⊤ r ≤ (4 / 5 : ℝ) * M_char r +
          (C_max + K₁ + K₂) * (Real.posLog (M_char r) + Real.log r + 1) := by
        have := hb_max C₃ ((le_max_right _ _).trans (le_max_right _ _)); linarith
      have h_each : M_char r ≤ (4 / 5 : ℝ) * M_char r +
          (C_max + K₁ + K₂) * (Real.posLog (M_char r) + Real.log r + 1) :=
        max_le hT1 (max_le hT2 hT3)
      dsimp only [C_tot, C_max] at h_each ⊢
      linarith
    have hf₃_O : characteristic f₃ ⊤ =O[atTop] Real.log := by
      refine IsBigO.trans (IsBigO.of_norm_eventuallyLE ?_) hM_O
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      rw [Real.norm_of_nonneg (characteristic_nonneg hr1)]
      exact (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨c, hc⟩ := exists_const_of_differentiable_ne_zero_of_isBigO_log hf₃ hf₃_ne hf₃_O
    exact hf₃_c ⟨c, hc⟩

/-- Corollary of `threeTerm_entire_unit_of_pow`: if the nowhere-vanishing third term `f₃` is
nonconstant, then either `f₁ ≡ 1` or `f₂ ≡ 1`. -/
theorem threeTerm_entire_unit_of_pow_of_not_const_third
    {f₁ f₂ f₃ g₁ g₂ : ℂ → ℂ} {c₁ c₂ : ℂ} {n : ℕ}
    (hf₁ : Differentiable ℂ f₁) (hf₂ : Differentiable ℂ f₂) (hf₃ : Differentiable ℂ f₃)
    (hg₁ : Differentiable ℂ g₁) (hg₂ : Differentiable ℂ g₂)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hn : 5 ≤ n)
    (hf₁_eq : ∀ z, f₁ z = c₁ * g₁ z ^ n) (hf₂_eq : ∀ z, f₂ z = c₂ * g₂ z ^ n)
    (hf₃_ne : ∀ z, f₃ z ≠ 0) (hsum : ∀ z, f₁ z + f₂ z + f₃ z = 1)
    (hf₃_nc : ¬ ∃ a, ∀ z, f₃ z = a) :
    (∀ z, f₁ z = 1) ∨ (∀ z, f₂ z = 1) := by
  rcases threeTerm_entire_unit_of_pow hf₁ hf₂ hf₃ hg₁ hg₂ hc₁ hc₂ hn hf₁_eq hf₂_eq hf₃_ne hsum
      (Or.inr (Or.inr hf₃_nc)) with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd ⟨1, h3⟩ hf₃_nc

/-! ### Section 3: Quadratic Counterexamples -/

/-- Quadratic sharpness witness for the two-term Fermat equation: `cos z ^ 2 + sin z ^ 2 = 1` with
nonconstant entire functions `cos` and `sin`. -/
theorem exists_nonconst_twoTerm_sq_eq_one :
    ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧
      (¬ ∃ a, ∀ z, f z = a) ∧ (¬ ∃ b, ∀ z, g z = b) ∧ ∀ z, f z ^ 2 + g z ^ 2 = 1 := by
  refine ⟨Complex.cos, Complex.sin, Complex.differentiable_cos, Complex.differentiable_sin,
    ?_, ?_, Complex.cos_sq_add_sin_sq⟩
  · rintro ⟨a, ha⟩
    have h0 := ha 0
    have hpi := ha (Real.pi : ℂ)
    rw [Complex.cos_zero] at h0
    rw [← Complex.ofReal_cos, Real.cos_pi, Complex.ofReal_neg, Complex.ofReal_one] at hpi
    norm_num [← h0] at hpi
  · rintro ⟨b, hb⟩
    have h0 := hb 0
    have hpi2 := hb ((Real.pi / 2 : ℝ) : ℂ)
    rw [Complex.sin_zero] at h0
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one] at hpi2
    norm_num [← h0] at hpi2

/-- Quadratic counterexample for the three-term entire unit equation:
`(exp z - 1) ^ 2 - (exp z) ^ 2 + 2 * exp z = 1` with `2 * exp z ≠ 0` everywhere and all three
summands nonconstant. -/
theorem exists_nonconst_threeTerm_sq_eq_one :
    ∃ f₁ f₂ f₃ g₁ g₂ : ℂ → ℂ, ∃ c₁ c₂ : ℂ,
      Differentiable ℂ f₁ ∧ Differentiable ℂ f₂ ∧ Differentiable ℂ f₃ ∧
      Differentiable ℂ g₁ ∧ Differentiable ℂ g₂ ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
      (∀ z, f₁ z = c₁ * g₁ z ^ 2) ∧ (∀ z, f₂ z = c₂ * g₂ z ^ 2) ∧
      (∀ z, f₃ z ≠ 0) ∧ (∀ z, f₁ z + f₂ z + f₃ z = 1) ∧
      (¬ ∃ a, ∀ z, f₁ z = a) ∧ (¬ ∃ a, ∀ z, f₂ z = a) ∧ (¬ ∃ a, ∀ z, f₃ z = a) := by
  let g₁ : ℂ → ℂ := fun z ↦ Complex.exp z - 1
  let g₂ : ℂ → ℂ := Complex.exp
  let f₁ : ℂ → ℂ := fun z ↦ g₁ z ^ 2
  let f₂ : ℂ → ℂ := fun z ↦ -g₂ z ^ 2
  let f₃ : ℂ → ℂ := fun z ↦ 2 * Complex.exp z
  have hg₁_d : Differentiable ℂ g₁ := Complex.differentiable_exp.sub (differentiable_const 1)
  have hg₂_d : Differentiable ℂ g₂ := Complex.differentiable_exp
  have hf₁_d : Differentiable ℂ f₁ := hg₁_d.pow 2
  have hf₂_d : Differentiable ℂ f₂ := (hg₂_d.pow 2).neg
  have hf₃_d : Differentiable ℂ f₃ := Complex.differentiable_exp.const_mul 2
  have hexp1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  refine ⟨f₁, f₂, f₃, g₁, g₂, 1, -1, hf₁_d, hf₂_d, hf₃_d, hg₁_d, hg₂_d, one_ne_zero,
    by norm_num, fun z ↦ by simp [f₁], fun z ↦ by simp [f₂],
    fun z ↦ mul_ne_zero two_ne_zero (Complex.exp_ne_zero z),
    fun z ↦ by dsimp only [f₁, f₂, f₃, g₁, g₂]; ring, ?_, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    have h0 := ha 0
    have h1 := ha 1
    simp only [f₁, g₁, Complex.exp_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h0
    dsimp only [f₁, g₁] at h1
    rw [← h0, show (1 : ℂ) = ((1 : ℝ) : ℂ) from Complex.ofReal_one.symm,
      ← Complex.ofReal_exp] at h1
    have h1r : (Real.exp 1 - 1) ^ 2 = 0 := by exact_mod_cast h1
    nlinarith
  · rintro ⟨a, ha⟩
    have h0 := ha 0
    have h1 := ha 1
    simp only [f₂, g₂, Complex.exp_zero, one_pow] at h0
    dsimp only [f₂, g₂] at h1
    rw [← h0, show (1 : ℂ) = ((1 : ℝ) : ℂ) from Complex.ofReal_one.symm,
      ← Complex.ofReal_exp] at h1
    have h1r : (Real.exp 1) ^ 2 = 1 := by exact_mod_cast neg_inj.mp h1
    nlinarith
  · rintro ⟨a, ha⟩
    have h0 := ha 0
    have h1 := ha 1
    simp only [f₃, Complex.exp_zero, mul_one] at h0
    dsimp only [f₃] at h1
    rw [← h0, show (1 : ℂ) = ((1 : ℝ) : ℂ) from by simp, ← Complex.ofReal_exp] at h1
    have h1r : (2 : ℂ) * Real.exp 1 = 2 := by simpa using h1.symm
    have h1r' : 2 * Real.exp 1 = 2 := by exact_mod_cast h1r
    linarith

end ValueDistribution
