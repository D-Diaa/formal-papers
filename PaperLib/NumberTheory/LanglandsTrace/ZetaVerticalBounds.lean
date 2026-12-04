module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.PSeriesComplex
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Vertical-Line Logarithmic Derivative Bounds for the Riemann Zeta Function

This module establishes the Euler–Maclaurin continuation of `riemannZeta` on
$\{\mathrm{Re}(s) > 0\}$, uniform $O(\log |t|)$ and Cauchy $O((\log |t|)^2)$ bounds near
$\mathrm{Re}(s) = 1$, and via the 3-4-1 inequality and mean value theorem the explicit bound
$\|\zeta' / \zeta(1 + i t)\| \le C (\log |t|)^9$ for $|t| \ge 8$.

## Main declarations

- `AutomorphicForm.exists_norm_logDeriv_riemannZeta_one_add_mul_I_le`
-/

@[expose] public section

namespace AutomorphicForm

section RiemannZetaBounds

open Asymptotics Complex ComplexConjugate Filter MeasureTheory Metric Set
open scoped Interval Real Topology

/-- Real-variable derivative of $u \mapsto u^{-s}$ for $u > 0$. -/
private lemma hasDerivAt_ofReal_cpow_neg (s : ℂ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (-s)) (-s * (u : ℂ) ^ (-(s + 1))) u := by
  have hc := (Complex.hasStrictDerivAt_cpow_const (c := -s) (x := (u : ℂ))
    (Or.inl (by simpa using hu))).hasDerivAt.comp_ofReal
  refine hc.congr_deriv ?_
  have heq : -s - 1 = -(s + 1) := by ring
  rw [heq]

/-- Real-variable derivative of $u \mapsto u^{1 - s} / (1 - s)$ for $u > 0$ and $s \ne 1$. -/
private lemma hasDerivAt_ofReal_cpow_one_sub {s : ℂ} (hs1 : s ≠ 1) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (1 - s) / (1 - s)) ((u : ℂ) ^ (-s)) u := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hc := ((Complex.hasStrictDerivAt_cpow_const (c := 1 - s) (x := (u : ℂ))
    (Or.inl (by simpa using hu))).hasDerivAt.comp_ofReal).div_const (1 - s)
  refine hc.congr_deriv ?_
  have hexp : 1 - s - 1 = -s := by ring
  rw [hexp, mul_div_cancel_left₀ _ h1s]

/-- Integrability of $u \mapsto \mathrm{fract}(u)\, u^{-(s + 1)}$ on $(a, \infty)$ for $a > 0$ and
$\mathrm{Re}(s) > 0$. -/
private lemma integrableOn_fract_mul_cpow_Ioi {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))) (Ioi a) := by
  have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (-(s.re + 1))) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ha
  refine hdom.mono' ?_ ?_
  · have hm1 : Measurable (fun u : ℝ ↦ ((Int.fract u : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp measurable_fract
    have hm2 : Measurable (fun u : ℝ ↦ (u : ℂ) ^ (-(s + 1))) :=
      (Complex.continuous_ofReal.measurable.pow_const (-(s + 1)))
    exact (hm1.mul hm2).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := ha.trans hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg u),
      Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    simp only [neg_re, add_re, one_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hu0.le _) (Int.fract_lt_one u).le

/-- Finite Abel-summation Euler–Maclaurin identity on `(n, m]` for $1 \le n \le m$ and $s \ne 1$. -/
private lemma sum_Ioc_natCast_cpow_neg {s : ℂ} (hs1 : s ≠ 1) {n m : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) :
    ∑ k ∈ Finset.Ioc n m, (k : ℂ) ^ (-s) =
      ((m : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) -
        s * ∫ u in Ioc (n : ℝ) m, ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm_r : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
  let f : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (-s)
  let c : ℕ → ℂ := fun k ↦ if k = 0 then 0 else 1
  have hf_diff : ∀ u ∈ Icc (n : ℝ) m, HasDerivAt f (-s * (u : ℂ) ^ (-(s + 1))) u :=
    fun u hu ↦ hasDerivAt_ofReal_cpow_neg s (hn_pos.trans_le hu.1)
  have hcont_d : ContinuousOn (fun u : ℝ ↦ -s * (u : ℂ) ^ (-(s + 1))) (Icc (n : ℝ) m) :=
    continuousOn_const.mul (ContinuousOn.cpow_const (continuous_ofReal.continuousOn)
      fun u hu ↦ Or.inl (by simpa using hn_pos.trans_le hu.1))
  have hf_int : IntegrableOn (deriv f) (Icc (n : ℝ) m) :=
    hcont_d.integrableOn_Icc.congr_fun (fun u hu ↦ (hf_diff u hu).deriv.symm) measurableSet_Icc
  have hA := sum_mul_eq_sub_sub_integral_mul' c hnm
    (fun u hu ↦ (hf_diff u hu).differentiableAt) hf_int
  have hsum_c (k : ℕ) : ∑ j ∈ Finset.Icc 0 k, c j = (k : ℂ) := by
    have hsplit : Finset.Icc 0 k = insert 0 (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 : ∑ j ∈ Finset.Icc 1 k, c j = ∑ _j ∈ Finset.Icc 1 k, (1 : ℂ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
        simp [c, hj0]
    rw [h1]; simp [c]
  have hlhs : ∑ k ∈ Finset.Ioc n m, f k * c k = ∑ k ∈ Finset.Ioc n m, (k : ℂ) ^ (-s) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ioc.mp hk).1; omega
    simp [f, c, hk0]
  have hpow_mul (k : ℕ) (hk : 1 ≤ k) : (k : ℂ) ^ (-s) * (k : ℂ) = (k : ℂ) ^ (1 - s) := by
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (1 : ℂ) - s = -s + 1 by ring, Complex.cpow_add _ _ hkC, Complex.cpow_one]
  have hint_eq : ∫ u in Ioc (n : ℝ) m, deriv f u * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k =
      -s * (∫ u in Ioc (n : ℝ) m, (u : ℂ) ^ (-s)) +
        s * ∫ u in Ioc (n : ℝ) m, ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) := by
    have hint1 : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-s)) (Ioc (n : ℝ) m) :=
      (ContinuousOn.cpow_const continuous_ofReal.continuousOn
        fun u hu ↦ Or.inl (by simpa using hn_pos.trans_le hu.1)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun u : ℝ ↦ ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)))
        (Ioc (n : ℝ) m) := by
      have hdom : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-(s + 1))) (Ioc (n : ℝ) m) :=
        (ContinuousOn.cpow_const continuous_ofReal.continuousOn
          fun u hu ↦ Or.inl (by simpa using hn_pos.trans_le hu.1)).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      refine hdom.bdd_mul (c := (1 : ℝ)) ?_ ?_
      · exact (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable
      · exact Eventually.of_forall fun u ↦ by
          simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg u)] using
            (Int.fract_lt_one u).le
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add (hint1.const_mul (-s)) (hint2.const_mul s)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hu0 : 0 < u := hn_pos.trans hu.1
    rw [(hf_diff u (Ioc_subset_Icc_self hu)).deriv, hsum_c]
    have hfloor : (⌊u⌋₊ : ℂ) = (u : ℂ) - ((Int.fract u : ℝ) : ℂ) := by
      have hr : (⌊u⌋₊ : ℝ) = u - Int.fract u := by
        rw [natCast_floor_eq_intCast_floor hu0.le]; linarith [Int.floor_add_fract u]
      exact_mod_cast hr
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have hupow : (u : ℂ) ^ (-(s + 1)) * (u : ℂ) = (u : ℂ) ^ (-s) := by
      rw [show -(s + 1) = -s - 1 by ring, Complex.cpow_sub _ _ huC, Complex.cpow_one,
        div_mul_cancel₀ _ huC]
    rw [hfloor]; linear_combination -s * hupow
  have hint_main : ∫ u in Ioc (n : ℝ) m, (u : ℂ) ^ (-s) =
      ((m : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) := by
    rw [← intervalIntegral.integral_of_le hnm_r]
    have hcont : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (-s)) (Icc (n : ℝ) m) :=
      ContinuousOn.cpow_const continuous_ofReal.continuousOn
        fun u hu ↦ Or.inl (by simpa using hn_pos.trans_le hu.1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
        rw [uIcc_of_le hnm_r] at hu
        exact hasDerivAt_ofReal_cpow_one_sub hs1 (hn_pos.trans_le hu.1))
      (hcont.intervalIntegrable_of_Icc hnm_r)]
    simp [sub_div]
  rw [hlhs, hsum_c, hsum_c, hint_eq, hint_main] at hA
  dsimp [f] at hA
  rw [hpow_mul m (hn.trans hnm), hpow_mul n hn] at hA
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  rw [hA]; field_simp [h1s]; ring

/-- Euler–Maclaurin representation of `riemannZeta s` with cutoff $1$ for $\mathrm{Re}(s) > 0$,
$s \ne 1$. -/
private lemma riemannZeta_eq_eulerMaclaurin_one {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 + 1 / (s - 1) -
      s * ∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) := by
  let G : ℂ → ℂ := fun z ↦
    1 - z * ∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(z + 1))
  have hG_re_gt_one (z : ℂ) (hz : 1 < z.re) : riemannZeta₀ z = G z := by
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hsum : HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) ^ z)) (riemannZeta z) := by
      have hts := zeta_eq_tsum_one_div_nat_cpow hz
      have hsumm : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) ^ z)) :=
        Complex.summable_one_div_nat_cpow.mpr hz
      rw [hts]; exact hsumm.hasSum
    have htend_lhs : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Ioc 1 m, (k : ℂ) ^ (-z))
        atTop (𝓝 (riemannZeta z - 1)) := by
      have h1 := hsum.tendsto_sum_nat
      have hsub : ∀ᶠ m : ℕ in atTop,
          ∑ k ∈ Finset.Ioc 1 m, (k : ℂ) ^ (-z) =
            (∑ k ∈ Finset.range (m + 1), 1 / ((k : ℂ) ^ z)) - 1 := by
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hrange : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Ioc 1 m)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
        rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz; linarith
        simp only [Nat.cast_zero, Complex.zero_cpow hz0, div_zero, zero_add, Nat.cast_one,
          Complex.one_cpow, div_one, add_sub_cancel_left]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [one_div, Complex.cpow_neg]
      exact ((h1.comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds).congr'
        (hsub.mono fun _ h ↦ h.symm)
    have htend_pow : Tendsto (fun m : ℕ ↦ (m : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hr : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (1 - z.re)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - z.re))).comp tendsto_natCast_atTop_atTop
          |>.congr fun m ↦ by simp
      refine hr.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      rw [← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (by omega))]
      simp
    have htend_int : Tendsto
        (fun m : ℕ ↦ ∫ u in Ioc (1 : ℝ) (m : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(z + 1)))
        atTop (𝓝 (∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(z + 1)))) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ))
        (integrableOn_fract_mul_cpow_Ioi (zero_lt_one.trans hz) zero_lt_one)
        tendsto_natCast_atTop_atTop |>.congr' (by
          filter_upwards [eventually_ge_atTop 1] with m hm
          exact intervalIntegral.integral_of_le (by exact_mod_cast hm))
    have htend_rhs : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Ioc 1 m, (k : ℂ) ^ (-z))
        atTop (𝓝 (1 / (z - 1) -
          z * ∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(z + 1)))) := by
      have hlim := ((htend_pow.sub (tendsto_const_nhds (x := (1 : ℂ) ^ (1 - z)))).div_const
        (1 - z)).sub ((tendsto_const_nhds (x := z)).mul htend_int)
      have hval : (0 - (1 : ℂ) ^ (1 - z)) / (1 - z) = 1 / (z - 1) := by
        rw [Complex.one_cpow, zero_sub, ← neg_div_neg_eq]; ring
      rw [hval] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      simpa using (sum_Ioc_natCast_cpow_neg hz1 le_rfl hm).symm
    have heq := tendsto_nhds_unique htend_lhs htend_rhs
    rw [riemannZeta_eq_inv_sub_add hz1] at heq
    dsimp [G]; linear_combination heq
  let φ : ℝ → ℂ := Set.indicator (Ioi (1 : ℝ)) (fun u ↦ ((Int.fract u : ℝ) : ℂ))
  have hmellin_eq (z : ℂ) :
      ∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(z + 1)) = mellin φ (-z) := by
    rw [mellin]
    have hinter : Ioi (0 : ℝ) ∩ Ioi (1 : ℝ) = Ioi (1 : ℝ) :=
      Set.inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)
    rw [← hinter, ← MeasureTheory.setIntegral_indicator measurableSet_Ioi]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    by_cases hu : u ∈ Ioi (1 : ℝ)
    · simp only [φ, Set.indicator_of_mem hu, smul_eq_mul, mul_comm]
      congr 2; ring
    · simp [φ, Set.indicator_of_notMem hu]
  have hdiff_int : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(z + 1)))
      {z : ℂ | 0 < z.re} := by
    intro z hz
    simp_rw [hmellin_eq]
    have hloc : LocallyIntegrableOn φ (Ioi 0) := by
      intro x hx
      have hx0 : 0 < x := hx
      refine ⟨Ioo (x / 2) (x + 1),
        nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
      have hmeas : AEStronglyMeasurable φ (volume.restrict (Icc (x / 2) (x + 1))) :=
        ((Complex.continuous_ofReal.measurable.comp measurable_fract).indicator
          measurableSet_Ioi).aestronglyMeasurable
      refine IntegrableOn.mono_set (t := Icc (x / 2) (x + 1)) ?_ Ioo_subset_Icc_self
      exact (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).mono' hmeas
        (Eventually.of_forall fun u ↦ by
          by_cases hu : u ∈ Ioi (1 : ℝ)
          · dsimp only [φ]
            rw [Set.indicator_of_mem hu, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Int.fract_nonneg u)]
            exact (Int.fract_lt_one u).le
          · simp [φ, Set.indicator_of_notMem hu])
    have htop : φ =O[atTop] (· ^ (-(0 : ℝ))) :=
      IsBigO.of_bound 1 (by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
        have hu' : u ∈ Ioi (1 : ℝ) := hu
        dsimp only [φ]
        rw [Set.indicator_of_mem hu', Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Int.fract_nonneg u), neg_zero, Real.rpow_zero, norm_one, mul_one]
        exact (Int.fract_lt_one u).le)
    have hbot : φ =O[𝓝[>] 0] (· ^ (-(-z.re - 1))) :=
      IsBigO.of_bound 1 (by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with u hu
        have hnot : u ∉ Ioi (1 : ℝ) := not_lt.mpr hu.2.le
        simp [φ, Set.indicator_of_notMem hnot])
    exact ((mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -z.re - 1) hloc htop
      (by simpa using hz) hbot (by simp)).comp z differentiableAt_id.neg).differentiableWithinAt
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hAn1 : AnalyticOnNhd ℂ riemannZeta₀ {z : ℂ | 0 < z.re} :=
    differentiable_riemannZeta₀.differentiableOn.analyticOnNhd hopen
  have hAn2 : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} :=
    (differentiableOn_const 1 |>.sub (differentiableOn_id.mul hdiff_int)).analyticOnNhd hopen
  have hev : riemannZeta₀ =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    exact hG_re_gt_one z hz
  have hEq := hAn1.eqOn_of_preconnected_of_eventuallyEq hAn2
    (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hev hs
  rw [riemannZeta_eq_inv_sub_add hs1, hEq]
  dsimp [G]; ring

/-- Euler–Maclaurin representation of `riemannZeta s` with arbitrary integer cutoff $N \ge 1$. -/
private lemma riemannZeta_eq_eulerMaclaurin {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    {N : ℕ} (hN : 1 ≤ N) :
    riemannZeta s = (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
      s * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) := by
  have h1 := riemannZeta_eq_eulerMaclaurin_one hs hs1
  have hab := sum_Ioc_natCast_cpow_neg hs1 le_rfl hN
  simp only [Nat.cast_one, Complex.one_cpow] at hab
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hint_full := integrableOn_fract_mul_cpow_Ioi hs zero_lt_one
  have hsplit : ∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) =
      (∫ u in Ioc (1 : ℝ) (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))) +
        ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) := by
    rw [← MeasureTheory.setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_full.mono_set Ioc_subset_Ioi_self)
      (hint_full.mono_set (Ioi_subset_Ioi hN_ge)), Ioc_union_Ioi_eq_Ioi hN_ge]
  have hsum_split : ∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s) =
      1 + ∑ k ∈ Finset.Ioc 1 N, (k : ℂ) ^ (-s) := by
    have hset : Finset.Icc 1 N = insert 1 (Finset.Ioc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hset, Finset.sum_insert (by simp), Nat.cast_one, Complex.one_cpow]
  rw [h1, hsplit, hsum_split, hab]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [h1s, hs1']; ring

/-- Elementary harmonic-sum bound $\sum_{k=1}^N k^{-1} \le 1 + \log N$ for $N \ge 1$. -/
private lemma sum_inv_Icc_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹) ≤ 1 + Real.log N := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hstep : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
        have hsub : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(((m : ℝ) + 1)⁻¹) := by
          field_simp [hm1_pos.ne']; ring
        rw [hsub] at hlog
        push_cast; linarith
      linarith [ih hm1]

/-- Bound $\log t > 4 / 3$ for $t \ge 4$. -/
private lemma four_div_three_lt_log_of_four_le {t : ℝ} (ht : 4 ≤ t) :
    (4 / 3 : ℝ) < Real.log t := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hle : Real.log 4 ≤ Real.log t := Real.log_le_log (by norm_num) ht
  linarith

/-- Uniform logarithmic upper bound $\|\zeta(s)\| \le 60 \log |\mathrm{Im}(s)|$ on
$1 - 1 / \log |\mathrm{Im}(s)| \le \mathrm{Re}(s) \le 3$, $|\mathrm{Im}(s)| \ge 4$. -/
private lemma norm_riemannZeta_le_of_near_one {s : ℂ} (ht : 4 ≤ |s.im|)
    (hre1 : 1 - 1 / Real.log |s.im| ≤ s.re) (hre2 : s.re ≤ 3) :
    ‖riemannZeta s‖ ≤ 60 * Real.log |s.im| := by
  have hlog_gt : (4 / 3 : ℝ) < Real.log |s.im| := four_div_three_lt_log_of_four_le ht
  have hlog_pos : 0 < Real.log |s.im| := by linarith
  have hre_ge_quarter : (1 / 4 : ℝ) ≤ s.re := by
    have hinv : 1 / Real.log |s.im| ≤ 3 / 4 := by
      rw [div_le_div_iff₀ hlog_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    linarith
  have hs_re : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := fun h ↦ by subst h; simp at ht; linarith
  let N : ℕ := ⌊|s.im|⌋₊
  have hN4 : 4 ≤ N := Nat.le_floor (by exact_mod_cast ht)
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_le : (N : ℝ) ≤ |s.im| := Nat.floor_le (abs_nonneg _)
  have hN_ge_half : |s.im| / 2 ≤ (N : ℝ) := by
    have hlt : |s.im| < (N : ℝ) + 1 := Nat.lt_floor_add_one |s.im|
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    linarith
  have he_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hpow_le3 {x : ℝ} (hx1 : 1 ≤ x) (hxle : x ≤ |s.im|) : x ^ (1 - s.re) ≤ 3 := by
    have hx_pos : 0 < x := by linarith
    rw [Real.rpow_def_of_pos hx_pos]
    have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlogx_le : Real.log x ≤ Real.log |s.im| := Real.log_le_log hx_pos hxle
    have hexp_le : Real.log x * (1 - s.re) ≤ 1 := by
      have h1 : Real.log x * (1 - s.re) ≤ Real.log x * (1 / Real.log |s.im|) :=
        mul_le_mul_of_nonneg_left (by linarith) hlogx_nonneg
      have h2 : Real.log x * (1 / Real.log |s.im|) ≤ Real.log |s.im| * (1 / Real.log |s.im|) :=
        mul_le_mul_of_nonneg_right hlogx_le (by positivity)
      rw [mul_one_div_cancel hlog_pos.ne'] at h2
      exact h1.trans h2
    exact (Real.exp_le_exp.mpr hexp_le).trans he_le3
  have hsum_bd : ‖∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)‖ ≤ 6 * Real.log |s.im| := by
    calc ‖∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)‖
        ≤ ∑ k ∈ Finset.Icc 1 N, ‖(k : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N, 3 * (k : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos, neg_re]
          have hsplit : (k : ℝ) ^ (-s.re) = (k : ℝ) ^ (1 - s.re) * (k : ℝ)⁻¹ := by
            rw [show -s.re = (1 - s.re) + (-1) by ring, Real.rpow_add hk_pos, Real.rpow_neg_one]
          rw [hsplit]
          exact mul_le_mul_of_nonneg_right
            (hpow_le3 (Nat.one_le_cast.mpr hk1) ((Nat.cast_le.mpr hkN).trans hN_le))
            (inv_nonneg.mpr hk_pos.le)
      _ = 3 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ 3 * (1 + Real.log N) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log hN1) (by norm_num)
      _ ≤ 3 * (1 + Real.log |s.im|) := by
          gcongr
      _ ≤ 6 * Real.log |s.im| := by linarith
  have hmid_bd : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ Real.log |s.im| := by
    rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos,
      sub_re, one_re]
    have hden : |s.im| ≤ ‖s - 1‖ := by
      simpa using Complex.abs_im_le_norm (s - 1)
    have hnum : (N : ℝ) ^ (1 - s.re) ≤ 3 := hpow_le3 (Nat.one_le_cast.mpr hN1) hN_le
    have hdiv : (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ ≤ 3 / 4 := by
      calc (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ ≤ 3 / |s.im| :=
            div_le_div₀ (by norm_num) hnum (by linarith) hden
        _ ≤ 3 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
    linarith
  have htail_bd : ‖s * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ ≤
      48 * Real.log |s.im| := by
    rw [norm_mul]
    have hint_le : ‖∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ ≤
        (N : ℝ) ^ (-s.re) / s.re := by
      calc ‖∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖
          ≤ ∫ u in Ioi (N : ℝ), u ^ (-(s.re + 1)) := by
            refine norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            have hu0 : 0 < u := hN_pos.trans hu
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg u),
              Complex.norm_cpow_eq_rpow_re_of_pos hu0]
            simp only [neg_re, add_re, one_re]
            exact mul_le_of_le_one_left (Real.rpow_nonneg hu0.le _) (Int.fract_lt_one u).le
        _ = (N : ℝ) ^ (-s.re) / s.re := by
            rw [integral_Ioi_rpow_of_lt (by linarith) hN_pos]
            have hexp : -(s.re + 1) + 1 = -s.re := by ring
            rw [hexp]; field_simp [hs_re.ne']
    have hnorm_s : ‖s‖ ≤ 2 * |s.im| := by
      have h1 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_pos hs_re] at h1; linarith
    have hNpow : (N : ℝ) ^ (-s.re) ≤ 6 / |s.im| := by
      have hsplit : (N : ℝ) ^ (-s.re) = (N : ℝ) ^ (1 - s.re) / (N : ℝ) := by
        rw [div_eq_mul_inv, show -s.re = (1 - s.re) + (-1) by ring,
          Real.rpow_add hN_pos, Real.rpow_neg_one]
      rw [hsplit]
      calc (N : ℝ) ^ (1 - s.re) / (N : ℝ)
          ≤ 3 / (|s.im| / 2) :=
            div_le_div₀ (by norm_num) (hpow_le3 (Nat.one_le_cast.mpr hN1) hN_le)
              (by linarith) hN_ge_half
        _ = 6 / |s.im| := by field_simp; ring
    have hprod_le : ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) ≤ 48 := by
      calc ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re)
          ≤ (2 * |s.im|) * ((6 / |s.im|) / (1 / 4)) := by
            gcongr
        _ = 48 := by field_simp [show |s.im| ≠ 0 by linarith]; ring
    calc ‖s‖ * ‖∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖
        ≤ ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := mul_le_mul_of_nonneg_left hint_le (norm_nonneg s)
      _ ≤ 48 := hprod_le
      _ ≤ 48 * Real.log |s.im| := by nlinarith
  rw [riemannZeta_eq_eulerMaclaurin hs_re hs1 hN1]
  calc ‖(∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
          s * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖
      ≤ ‖(∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1)‖ +
          ‖s * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ :=
        norm_sub_le _ _
    _ ≤ ‖∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)‖ + ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ +
          ‖s * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ 60 * Real.log |s.im| := by linarith

/-- Cauchy derivative estimate $\|\zeta'(s)\| \le 480 (\log |\mathrm{Im}(s)|)^2$ for
$1 \le \mathrm{Re}(s) \le 2$ and $|\mathrm{Im}(s)| \ge 8$. -/
private lemma norm_deriv_riemannZeta_le {s : ℂ} (ht : 8 ≤ |s.im|)
    (hre1 : 1 ≤ s.re) (hre2 : s.re ≤ 2) :
    ‖deriv riemannZeta s‖ ≤ 480 * (Real.log |s.im|) ^ 2 := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog8 : 2 < Real.log |s.im| := by
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hle : Real.log 8 ≤ Real.log |s.im| := Real.log_le_log (by norm_num) ht
    linarith
  let r : ℝ := 1 / (2 * Real.log |s.im|)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 / 4 := by
    dsimp [r]; rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; linarith
  have hball_im : ∀ w ∈ ball s r, 4 ≤ |w.im| ∧ |w.im| ≤ |s.im| ^ 2 := by
    intro w hw
    have hdist : ‖w - s‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have him : |w.im - s.im| < r := (Complex.abs_im_le_norm (w - s)).trans_lt hdist
    have hlo : |s.im| - r < |w.im| := by
      have := abs_sub_abs_le_abs_sub s.im w.im
      rw [abs_sub_comm] at this; linarith
    have hhi : |w.im| < |s.im| + r := by
      have := abs_sub_abs_le_abs_sub w.im s.im; linarith
    exact ⟨by linarith, by nlinarith⟩
  have hdiff : DifferentiableOn ℂ riemannZeta (ball s r) := by
    intro w hw
    have hw1 : w ≠ 1 := by
      rintro rfl
      have := (hball_im 1 hw).1; simp at this; linarith
    exact (differentiableAt_riemannZeta hw1).differentiableWithinAt
  have hbd : ∀ w ∈ ball s r, ‖riemannZeta w‖ ≤ 120 * Real.log |s.im| := by
    intro w hw
    obtain ⟨hw4, hwsq⟩ := hball_im w hw
    have hdist : ‖w - s‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hre_diff : |w.re - s.re| < r := (Complex.abs_re_le_norm (w - s)).trans_lt hdist
    have hw_log_le : Real.log |w.im| ≤ 2 * Real.log |s.im| := by
      have h1 : Real.log |w.im| ≤ Real.log (|s.im| ^ 2) :=
        Real.log_le_log (by linarith) hwsq
      rw [Real.log_pow] at h1; simpa using h1
    have hw_log_pos : 0 < Real.log |w.im| := by linarith [four_div_three_lt_log_of_four_le hw4]
    have hr_le_inv : r ≤ 1 / Real.log |w.im| :=
      one_div_le_one_div_of_le hw_log_pos hw_log_le
    have hw_re1 : 1 - 1 / Real.log |w.im| ≤ w.re := by
      linarith [(abs_sub_le_iff.mp hre_diff.le).2]
    have hw_re2 : w.re ≤ 3 := by
      linarith [(abs_sub_le_iff.mp hre_diff.le).1]
    exact (norm_riemannZeta_le_of_near_one hw4 hw_re1 hw_re2).trans (by linarith)
  have hfderiv := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hdiff hr_pos hbd
  have hderiv_le : ‖deriv riemannZeta s‖ ≤ ‖fderiv ℂ riemannZeta s‖ := by
    have h1 : fderiv ℂ riemannZeta s 1 = deriv riemannZeta s := rfl
    rw [← h1]
    simpa using ContinuousLinearMap.le_opNorm (fderiv ℂ riemannZeta s) (1 : ℂ)
  calc ‖deriv riemannZeta s‖ ≤ 2 * (120 * Real.log |s.im|) / r := hderiv_le.trans hfderiv
    _ = 480 * (Real.log |s.im|) ^ 2 := by
        dsimp [r]; field_simp [show Real.log |s.im| ≠ 0 by linarith]; ring

/-- Elementary pole upper bound $\|\zeta(1 + x)\| \le 4 / x$ for $0 < x \le 1$. -/
private lemma norm_riemannZeta_real_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ‖riemannZeta (1 + (x : ℂ))‖ ≤ 4 / x := by
  have hs_re : 0 < (1 + (x : ℂ)).re := by simp; linarith
  have hs1 : (1 + (x : ℂ)) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [riemannZeta_eq_eulerMaclaurin_one hs_re hs1]
  have h1 : (1 + (x : ℂ)) - 1 = (x : ℂ) := by ring
  rw [h1]
  have hint_le : ‖∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) *
      (u : ℂ) ^ (-((1 + (x : ℂ)) + 1))‖ ≤ 1 := by
    calc ‖∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-((1 + (x : ℂ)) + 1))‖
        ≤ ∫ u in Ioi (1 : ℝ), u ^ (-(2 : ℝ)) := by
          refine norm_integral_le_of_norm_le
            (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu0 : 0 < u := zero_lt_one.trans hu
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg u),
            Complex.norm_cpow_eq_rpow_re_of_pos hu0]
          have hre_eq : (-((1 + (x : ℂ)) + 1)).re = -(2 + x) := by simp; ring
          rw [hre_eq]
          exact (mul_le_of_le_one_left (Real.rpow_nonneg hu0.le _) (Int.fract_lt_one u).le).trans
            (Real.rpow_le_rpow_of_exponent_le hu.le (by linarith))
      _ = 1 := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num
  have hnorm_s : ‖1 + (x : ℂ)‖ ≤ 2 := by
    have heq : 1 + (x : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hnorm_inv : ‖1 / (x : ℂ)‖ = 1 / x := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  calc ‖1 + 1 / (x : ℂ) - (1 + (x : ℂ)) * ∫ u in Ioi (1 : ℝ),
          ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-((1 + (x : ℂ)) + 1))‖
      ≤ ‖(1 : ℂ) + 1 / (x : ℂ)‖ +
          ‖(1 + (x : ℂ)) * ∫ u in Ioi (1 : ℝ),
            ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-((1 + (x : ℂ)) + 1))‖ := norm_sub_le _ _
    _ ≤ 1 + 1 / x + 2 * 1 := by
        have hadd : ‖(1 : ℂ) + 1 / (x : ℂ)‖ ≤ 1 + 1 / x := by
          calc ‖(1 : ℂ) + 1 / (x : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖1 / (x : ℂ)‖ := norm_add_le _ _
            _ = 1 + 1 / x := by rw [norm_one, hnorm_inv]
        have hmul : ‖(1 + (x : ℂ)) * ∫ u in Ioi (1 : ℝ),
            ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-((1 + (x : ℂ)) + 1))‖ ≤ 2 * 1 := by
          rw [norm_mul]
          exact mul_le_mul hnorm_s hint_le (norm_nonneg _) (by norm_num)
        linarith
    _ ≤ 4 / x := by
        have h3 : (3 : ℝ) ≤ 3 / x := le_div_iff₀ hx0 |>.mpr (by nlinarith)
        linarith [show 4 / x = 3 / x + 1 / x by ring]

/-- Explicit $O((\log |t|)^9)$ bound on $\|\zeta' / \zeta (1 + i t)\|$ for $|t| \ge 8$,
proved via 3-4-1 and the mean value theorem. -/
theorem exists_norm_logDeriv_riemannZeta_one_add_mul_I_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 8 ≤ |t| →
      ‖logDeriv riemannZeta (1 + (t : ℂ) * I)‖ ≤ C * (Real.log |t|) ^ 9 := by
  let K : ℝ := 16 * 7680 * 480 ^ 4
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun t ht ↦ ?_⟩
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_gt1 : 1 < Real.log |t| := by
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_le_log (by norm_num) ht]
  have hlog_pos : 0 < Real.log |t| := by linarith
  let δ : ℝ := 1 / (K * (Real.log |t|) ^ 9)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_one (by positivity)]
    have h1 : 1 ≤ (Real.log |t|) ^ 9 := one_le_pow₀ hlog_gt1.le
    have hK1 : 1 ≤ K := by dsimp [K]; norm_num
    nlinarith
  -- 3-4-1 product inequality at `1 + δ + i t`.
  have h341 : (1 : ℝ) ≤ ‖riemannZeta (1 + (δ : ℂ))‖ ^ 3 *
      ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 *
      ‖riemannZeta (1 + (δ : ℂ) + 2 * (t : ℂ) * I)‖ := by
    have hL := DirichletCharacter.norm_LFunction_product_ge_one
      (χ := (1 : DirichletCharacter ℂ 1)) hδ_pos t
    have htriv : DirichletCharacter.LFunctionTrivChar 1 = riemannZeta := by
      ext z; rw [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    have h1sq : ((1 : DirichletCharacter ℂ 1) ^ 2) = 1 := one_pow 2
    rw [htriv, h1sq, DirichletCharacter.LFunction_modOne_eq, norm_mul, norm_mul, norm_pow,
      norm_pow] at hL
    have heq1 : (1 : ℂ) + (δ : ℂ) + I * (t : ℂ) = 1 + (δ : ℂ) + (t : ℂ) * I := by ring
    have heq2 : (1 : ℂ) + (δ : ℂ) + 2 * I * (t : ℂ) = 1 + (δ : ℂ) + 2 * (t : ℂ) * I := by ring
    rwa [heq1, heq2] at hL
  have hbd1 : ‖riemannZeta (1 + (δ : ℂ))‖ ≤ 4 / δ := norm_riemannZeta_real_le hδ_pos hδ_le1
  have hbd2 : ‖riemannZeta (1 + (δ : ℂ) + 2 * (t : ℂ) * I)‖ ≤ 120 * Real.log |t| := by
    have him : (1 + (δ : ℂ) + 2 * (t : ℂ) * I).im = 2 * t := by simp
    have hre : (1 + (δ : ℂ) + 2 * (t : ℂ) * I).re = 1 + δ := by simp
    have h2t : 4 ≤ |(1 + (δ : ℂ) + 2 * (t : ℂ) * I).im| := by
      rw [him, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hlog_pos2 : 0 < Real.log |(1 + (δ : ℂ) + 2 * (t : ℂ) * I).im| :=
      by linarith [four_div_three_lt_log_of_four_le h2t]
    have hbase := norm_riemannZeta_le_of_near_one h2t
      (by rw [hre]; linarith [div_pos zero_lt_one hlog_pos2]) (by rw [hre]; linarith)
    have hlog2t : Real.log (2 * |t|) ≤ 2 * Real.log |t| := by
      have h1 : Real.log (2 * |t|) ≤ Real.log (|t| ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
      rw [Real.log_pow] at h1; simpa using h1
    rw [him, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbase
    linarith
  have hpow4_ge : δ ^ 3 / (7680 * Real.log |t|) ≤
      ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 := by
    have hprod_le : ‖riemannZeta (1 + (δ : ℂ))‖ ^ 3 *
        ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 *
        ‖riemannZeta (1 + (δ : ℂ) + 2 * (t : ℂ) * I)‖ ≤
        (4 / δ) ^ 3 * ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 * (120 * Real.log |t|) := by
      gcongr
    have hstep : 1 ≤ (7680 * Real.log |t| / δ ^ 3) *
        ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 := by
      calc (1 : ℝ) ≤ (4 / δ) ^ 3 * ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 *
            (120 * Real.log |t|) := h341.trans hprod_le
        _ = (7680 * Real.log |t| / δ ^ 3) * ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 := by
            field_simp [hδ_pos.ne']; ring
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ δ ^ 3)
    have hsimp : δ ^ 3 * ((7680 * Real.log |t| / δ ^ 3) *
        ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4) =
        ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 * (7680 * Real.log |t|) := by
      field_simp [hδ_pos.ne']
    linarith
  -- Deduce `2 * M * δ ≤ ‖ζ(1 + δ + i t)‖` with `M = 480 * (log |t|)^2`.
  let M : ℝ := 480 * (Real.log |t|) ^ 2
  have hM_pos : 0 < M := by positivity
  have hshift_ge : 2 * (M * δ) ≤ ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ := by
    have h4 : (2 * (M * δ)) ^ 4 ≤ ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 := by
      have hid : (2 * (M * δ)) ^ 4 = δ ^ 3 / (7680 * Real.log |t|) := by
        dsimp [M, δ, K]
        field_simp [hlog_pos.ne']; ring
      rw [hid]; exact hpow4_ge
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num : 4 ≠ 0)).mp h4
  -- Mean value theorem along the horizontal segment from `1 + i t` to `1 + δ + i t`.
  let S : Set ℂ := {z : ℂ | 1 ≤ z.re ∧ z.re ≤ 2 ∧ z.im = t}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      nlinarith [hx.1, hy.1]
    · simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      nlinarith [hx.2.1, hy.2.1]
    · simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      rw [hx.2.2, hy.2.2, ← add_mul, hab, one_mul]
  have hmvt : ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I) - riemannZeta (1 + (t : ℂ) * I)‖ ≤
      M * δ := by
    have hdiff : ∀ z ∈ S, DifferentiableAt ℂ riemannZeta z := fun z hz ↦
      differentiableAt_riemannZeta fun h ↦ by
        subst h
        have ht0 : t = 0 := by simpa using hz.2.2.symm
        norm_num [ht0] at ht
    have hderiv : ∀ z ∈ S, ‖deriv riemannZeta z‖ ≤ M := fun z hz ↦ by
      have := norm_deriv_riemannZeta_le (s := z) (by rw [hz.2.2]; exact ht) hz.1 hz.2.1
      rwa [hz.2.2] at this
    have h := hS_conv.norm_image_sub_le_of_norm_deriv_le hdiff hderiv
      (show (1 : ℂ) + (t : ℂ) * I ∈ S by simp [S])
      (show (1 : ℂ) + (δ : ℂ) + (t : ℂ) * I ∈ S by
        exact ⟨by simp; linarith, by simp; linarith, by simp⟩)
    have hnorm_diff : ‖(1 : ℂ) + (δ : ℂ) + (t : ℂ) * I - (1 + (t : ℂ) * I)‖ = δ := by
      have hsub : (1 : ℂ) + (δ : ℂ) + (t : ℂ) * I - (1 + (t : ℂ) * I) = (δ : ℂ) := by ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
    rwa [hnorm_diff] at h
  have hlow : M * δ ≤ ‖riemannZeta (1 + (t : ℂ) * I)‖ := by
    have htri := norm_sub_norm_le (riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I))
      (riemannZeta (1 + (t : ℂ) * I))
    linarith
  have htop : ‖deriv riemannZeta (1 + (t : ℂ) * I)‖ ≤ M := by
    have := norm_deriv_riemannZeta_le (s := 1 + (t : ℂ) * I) (by simpa using ht)
      (by simp) (by simp)
    simpa [M] using this
  rw [logDeriv_apply, norm_div]
  calc ‖deriv riemannZeta (1 + (t : ℂ) * I)‖ / ‖riemannZeta (1 + (t : ℂ) * I)‖
      ≤ M / (M * δ) := div_le_div₀ hM_pos.le htop (by positivity) hlow
    _ = K * (Real.log |t|) ^ 9 := by
        dsimp [δ]; field_simp [hM_pos.ne', hK_pos.ne', hlog_pos.ne']

end RiemannZetaBounds

end AutomorphicForm
