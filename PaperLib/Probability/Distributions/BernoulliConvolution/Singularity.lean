/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.BernoulliConvolution.Basic
public import TauCeti.NumberTheory.Pisot.Basic

import PaperLib.Algebra.Polynomial.SkewReciprocal
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Singularity Regimes and Erdős's Pisot Non-Vanishing Theorem for Bernoulli Convolutions

This module establishes the measure-theoretic singularity and Fourier non-decay regimes for
infinite symmetric Bernoulli convolutions `ProbabilityTheory.bernoulliConvMeasure`:

1. **Kershner–Wintner singularity for `2 < lam`**: covering `(bernoulliConvMeasure lam).support`
   by `2 ^ N` closed cylinder intervals of radius `(lam ^ N)⁻¹ / (lam - 1)` shows that the
   topological support has Lebesgue measure zero (`volume_support_bernoulliConvMeasure_eq_zero`),
   yielding mutual singularity `bernoulliConvMeasure lam ⟂ₘ volume`, failure of absolute
   continuity with respect to Lebesgue measure, and singular dyadic-power laws at `lam = 2 ^ k`
   (`2 ≤ k`).
2. **Kershner Fourier non-vanishing for integer bases `2 < b` and logarithmic decay for
   non-integer rationals `q / p > 1`**: for every natural number `2 < b`,
   `charFun (bernoulliConvMeasure b) Real.pi ≠ 0` and
   `‖charFun (bernoulliConvMeasure b) (Real.pi * b ^ m)‖ = ‖charFun (bernoulliConvMeasure b) π‖`
   for all `m : ℕ`, whereas for coprime integers `1 < p < q` (Kershner 1936),
   `charFun (bernoulliConvMeasure ((q : ℝ) / p)) =O[atTop] fun t ↦ (Real.log |t|) ^ (-γ)` with
   explicit exponent `γ = kershnerDecayExp p q > 0` (and likewise along `Filter.cocompact ℝ`).
3. **Riemann–Lebesgue Fourier decay and Erdős's (1939) Pisot theorem**: every finite Borel measure
   `μ ≪ volume` on `ℝ` satisfies `Tendsto (charFun μ) (Filter.cocompact ℝ) (𝓝 0)` (and hence
   along `Filter.atTop`), whereas for every Pisot number `lam ≠ 2` (`TauCeti.IsPisot lam`),
   Galois-conjugate irrationality of positive powers `lam ^ k` and integer Newton power sums of
   `minpoly ℤ lam` yield a uniform positive lower bound on
   `‖charFun (bernoulliConvMeasure lam) (Real.pi * lam ^ m)‖`, ruling out Fourier decay at
   infinity and absolute continuity of `bernoulliConvMeasure lam` with respect to `volume`
   (illustrated concretely at `Real.goldenRatio ∈ (1, 2)` and `1 + Real.sqrt 2 > 2`, alongside
   dyadic boundary sharpness at `lam = 2`).

## Main declarations

* `ProbabilityTheory.volume_support_bernoulliConvMeasure_eq_zero`,
  `ProbabilityTheory.mutuallySingular_bernoulliConvMeasure_volume`,
  `ProbabilityTheory.not_absolutelyContinuous_bernoulliConvMeasure_of_two_lt`,
  `ProbabilityTheory.mutuallySingular_bernoulliConvMeasure_two_pow_volume`.
* `ProbabilityTheory.charFun_bernoulliConvMeasure_natCast_pi_ne_zero`,
  `ProbabilityTheory.norm_charFun_bernoulliConvMeasure_natCast_pi_pos`,
  `ProbabilityTheory.norm_charFun_bernoulliConvMeasure_natCast_pi_mul_pow`,
  `ProbabilityTheory.not_tendsto_norm_charFun_bernoulliConvMeasure_natCast_atTop`,
  `ProbabilityTheory.not_tendsto_charFun_bernoulliConvMeasure_natCast_atTop`,
  `ProbabilityTheory.not_tendsto_charFun_bernoulliConvMeasure_natCast_cocompact`.
* `ProbabilityTheory.kershnerDecayExp`, `ProbabilityTheory.kershnerDecayExp_pos`,
  `ProbabilityTheory.isBigO_charFun_bernoulliConvMeasure_rat_atTop`,
  `ProbabilityTheory.exists_pos_isBigO_charFun_bernoulliConvMeasure_rat_atTop`,
  `ProbabilityTheory.isBigO_charFun_bernoulliConvMeasure_rat_cocompact`,
  `ProbabilityTheory.tendsto_charFun_bernoulliConvMeasure_rat_cocompact`,
  `ProbabilityTheory.tendsto_charFun_bernoulliConvMeasure_rat_atTop`.
* `ProbabilityTheory.tendsto_charFun_cocompact_of_absolutelyContinuous`,
  `ProbabilityTheory.tendsto_charFun_atTop_of_absolutelyContinuous`.
* `ProbabilityTheory.charFun_bernoulliConvMeasure_pi_ne_zero_of_isPisot`,
  `ProbabilityTheory.exists_pos_eventually_le_norm_charFun_bernoulliConvMeasure_of_isPisot`,
  `ProbabilityTheory.not_tendsto_norm_charFun_bernoulliConvMeasure_atTop_of_isPisot`,
  `ProbabilityTheory.not_tendsto_charFun_bernoulliConvMeasure_atTop_of_isPisot`,
  `ProbabilityTheory.not_tendsto_charFun_bernoulliConvMeasure_cocompact_of_isPisot`,
  `ProbabilityTheory.not_absolutelyContinuous_bernoulliConvMeasure_of_isPisot`.
* `ProbabilityTheory.not_tendsto_norm_charFun_bernoulliConvMeasure_goldenRatio_atTop`,
  `ProbabilityTheory.not_absolutelyContinuous_bernoulliConvMeasure_goldenRatio`,
  `ProbabilityTheory.not_tendsto_norm_charFun_bernoulliConvMeasure_one_add_sqrt_two_atTop`,
  `ProbabilityTheory.not_absolutelyContinuous_bernoulliConvMeasure_one_add_sqrt_two`,
  `ProbabilityTheory.mutuallySingular_bernoulliConvMeasure_one_add_sqrt_two_volume`,
  `ProbabilityTheory.charFun_bernoulliConvMeasure_two_pi_mul_pow_eq_zero`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Polynomial Topology

namespace ProbabilityTheory

/-! ### Kershner–Wintner Singularity for `2 < lam` -/

section KershnerWintner

private def cylinderCenter (lam : ℝ) (N : ℕ) (σ : Fin N → Bool) : ℝ :=
  ∑ n : Fin N, (if σ n then (1 : ℝ) else -1) / lam ^ (n.1 + 1)

private def cylinderInterval (lam : ℝ) (N : ℕ) (σ : Fin N → Bool) : Set ℝ :=
  Set.Icc (cylinderCenter lam N σ - (lam ^ N)⁻¹ / (lam - 1))
    (cylinderCenter lam N σ + (lam ^ N)⁻¹ / (lam - 1))

private lemma support_bernoulliConvMeasure_subset_iUnion_cylinderInterval {lam : ℝ}
    (h1 : 1 < lam) (N : ℕ) :
    (bernoulliConvMeasure lam).support ⊆ ⋃ σ : Fin N → Bool, cylinderInterval lam N σ := by
  have hpos : 0 < lam := zero_lt_one.trans h1
  have hclosed : IsClosed (⋃ σ : Fin N → Bool, cylinderInterval lam N σ) :=
    isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc
  refine Measure.support_subset_of_isClosed hclosed ?_
  have hlaw := hasLaw_tsum_div_pow_bernoulliConvMeasure isIIDRademacherSeq_rademacherSeq h1
  rw [← hlaw.map_eq]
  refine (ae_map_iff hlaw.aemeasurable hclosed.measurableSet).mpr ?_
  filter_upwards [isIIDRademacherSeq_rademacherSeq.ae_forall_abs_eq_one,
    ae_summable_div_pow_of_isIIDRademacherSeq isIIDRademacherSeq_rademacherSeq h1]
    with ω hω_abs hω_sum
  let σ : Fin N → Bool := fun n ↦ decide (0 ≤ ω n.1)
  refine Set.mem_iUnion.mpr ⟨σ, ?_⟩
  have hsplit := hω_sum.sum_add_tsum_nat_add N
  have hhead : ∑ n ∈ Finset.range N, ω n / lam ^ (n + 1) = cylinderCenter lam N σ := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    rcases abs_eq (zero_le_one' ℝ) |>.mp (hω_abs n.1) with h1' | h1'
    · simp [σ, h1']
    · have hnot : ¬ (0 : ℝ) ≤ -1 := by norm_num
      simp [σ, h1', hnot]
  have htail_sum : Summable fun m : ℕ ↦ ω (m + N) / lam ^ (m + N + 1) :=
    (summable_nat_add_iff N).mpr hω_sum
  have htail_le : |∑' m : ℕ, ω (m + N) / lam ^ (m + N + 1)| ≤ (lam ^ N)⁻¹ / (lam - 1) := by
    calc |∑' m : ℕ, ω (m + N) / lam ^ (m + N + 1)|
        ≤ ∑' m : ℕ, ‖ω (m + N) / lam ^ (m + N + 1)‖ := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htail_sum.norm
      _ = ∑' m : ℕ, (lam ^ N)⁻¹ * bernoulliConvWeight lam m := tsum_congr fun m ↦ by
          rw [Real.norm_eq_abs, abs_div, hω_abs (m + N),
            abs_of_pos (pow_pos hpos (m + N + 1)), bernoulliConvWeight_apply,
            show m + N + 1 = N + (m + 1) by omega, pow_add, one_div, mul_inv]
      _ = (lam ^ N)⁻¹ * ∑' m : ℕ, bernoulliConvWeight lam m := tsum_mul_left
      _ = (lam ^ N)⁻¹ * (1 / (lam - 1)) := by rw [tsum_bernoulliConvWeight h1]
      _ = (lam ^ N)⁻¹ / (lam - 1) := by ring
  rw [cylinderInterval, Set.mem_Icc]
  rw [← hsplit, hhead]
  obtain ⟨hl, hu⟩ := abs_le.mp htail_le
  exact ⟨by linarith, by linarith⟩

/-- **Kershner–Wintner support theorem**: for every `lam : ℝ` with `2 < lam`, the topological
support of `bernoulliConvMeasure lam` has Lebesgue measure zero. -/
theorem volume_support_bernoulliConvMeasure_eq_zero {lam : ℝ} (h : 2 < lam) :
    volume (bernoulliConvMeasure lam).support = 0 := by
  have h1 : 1 < lam := one_lt_two.trans h
  have hpos : 0 < lam := zero_lt_two.trans h
  have hsub_pos : 0 < lam - 1 := sub_pos.mpr h1
  have hbound : ∀ N : ℕ, volume (bernoulliConvMeasure lam).support ≤
      ENNReal.ofReal ((2 / (lam - 1)) * (2 / lam) ^ N) := fun N ↦ by
    calc volume (bernoulliConvMeasure lam).support
        ≤ volume (⋃ σ : Fin N → Bool, cylinderInterval lam N σ) :=
          measure_mono (support_bernoulliConvMeasure_subset_iUnion_cylinderInterval h1 N)
      _ ≤ ∑ σ : Fin N → Bool, volume (cylinderInterval lam N σ) :=
          measure_iUnion_fintype_le volume _
      _ = ∑ _ : Fin N → Bool, ENNReal.ofReal (2 * ((lam ^ N)⁻¹ / (lam - 1))) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [cylinderInterval, Real.volume_Icc]
          congr 1; ring
      _ = (2 : ℝ≥0∞) ^ N * ENNReal.ofReal (2 * ((lam ^ N)⁻¹ / (lam - 1))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = ENNReal.ofReal ((2 : ℝ) ^ N) * ENNReal.ofReal (2 * ((lam ^ N)⁻¹ / (lam - 1))) := by
          rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal ((2 / (lam - 1)) * (2 / lam) ^ N) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg zero_le_two N)]
          congr 1
          rw [div_pow, div_eq_mul_inv (2 ^ N) (lam ^ N)]
          ring
  have hlim_real : Tendsto (fun N : ℕ ↦ (2 / (lam - 1)) * (2 / lam) ^ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one hpos).mpr h)).const_mul (2 / (lam - 1))
  have hlim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((2 / (lam - 1)) * (2 / lam) ^ N))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hlim_real
  exact nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound)

/-- **Kershner–Wintner singularity theorem**: for every `lam : ℝ` with `2 < lam`,
`bernoulliConvMeasure lam` and Lebesgue measure `volume` on `ℝ` are mutually singular. -/
theorem mutuallySingular_bernoulliConvMeasure_volume {lam : ℝ} (h : 2 < lam) :
    bernoulliConvMeasure lam ⟂ₘ volume :=
  Measure.MutuallySingular.symm ⟨(bernoulliConvMeasure lam).support,
    Measure.isClosed_support.measurableSet,
    volume_support_bernoulliConvMeasure_eq_zero h,
    Measure.measure_compl_support⟩

/-- For every `lam : ℝ` with `2 < lam`, `bernoulliConvMeasure lam` is not absolutely continuous
with respect to Lebesgue measure `volume`. -/
theorem not_absolutelyContinuous_bernoulliConvMeasure_of_two_lt {lam : ℝ} (h : 2 < lam) :
    ¬ bernoulliConvMeasure lam ≪ volume := by
  intro hac
  have hprob : IsProbabilityMeasure (bernoulliConvMeasure lam) :=
    isProbabilityMeasure_bernoulliConvMeasure (one_lt_two.trans h)
  have hzero : bernoulliConvMeasure lam = 0 :=
    Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac
      (mutuallySingular_bernoulliConvMeasure_volume h)
  exact IsProbabilityMeasure.ne_zero (bernoulliConvMeasure lam) hzero

/-- For every integer `k ≥ 2`, `bernoulliConvMeasure (2 ^ k)` and Lebesgue measure `volume` are
mutually singular. -/
theorem mutuallySingular_bernoulliConvMeasure_two_pow_volume {k : ℕ} (hk : 2 ≤ k) :
    bernoulliConvMeasure ((2 : ℝ) ^ k) ⟂ₘ volume := by
  refine mutuallySingular_bernoulliConvMeasure_volume ?_
  calc (2 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
    _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hk

end KershnerWintner

/-! ### Kershner Fourier Non-Vanishing at Infinity for Integer `2 < b` -/

section KershnerNonvanishing

private lemma summable_norm_cos_div_pow_sub_one {lam : ℝ} (h : 1 < lam) (t : ℝ) :
    Summable fun n : ℕ ↦ ‖Real.cos (t / lam ^ (n + 1)) - 1‖ := by
  refine ((summable_sq_bernoulliConvWeight h).mul_left (t ^ 2 / 2)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _)),
    bernoulliConvWeight_apply, div_eq_mul_inv t]
  linarith [Real.one_sub_sq_div_two_le_cos (x := t * (lam ^ (n + 1))⁻¹),
    mul_pow t (lam ^ (n + 1))⁻¹ 2]

private lemma not_tendsto_norm_charFun_atTop_of_eventually_le {lam : ℝ} (h1 : 1 < lam)
    (hex : ∃ ε > 0, ∀ᶠ m : ℕ in atTop,
      ε ≤ ‖charFun (bernoulliConvMeasure lam) (Real.pi * lam ^ m)‖) :
    ¬ Tendsto (fun t ↦ ‖charFun (bernoulliConvMeasure lam) t‖) atTop (𝓝 0) := by
  obtain ⟨ε, hε, hev⟩ := hex
  intro hlim
  have hseq : Tendsto (fun m : ℕ ↦ Real.pi * lam ^ m) atTop atTop :=
    Filter.Tendsto.const_mul_atTop Real.pi_pos (tendsto_pow_atTop_atTop_of_one_lt h1)
  have hlt : ∀ᶠ m : ℕ in atTop,
      ‖charFun (bernoulliConvMeasure lam) (Real.pi * lam ^ m)‖ < ε :=
    (tendsto_order.mp (hlim.comp hseq)).2 ε hε
  obtain ⟨m, hm1, hm2⟩ := (hev.and hlt).exists
  exact (not_lt_of_ge hm1) hm2

private lemma not_tendsto_charFun_atTop_of_not_tendsto_norm {lam : ℝ}
    (h : ¬ Tendsto (fun t ↦ ‖charFun (bernoulliConvMeasure lam) t‖) atTop (𝓝 0)) :
    ¬ Tendsto (charFun (bernoulliConvMeasure lam)) atTop (𝓝 0) :=
  fun hlim ↦ h (by simpa only [norm_zero] using hlim.norm)

private lemma not_tendsto_charFun_cocompact_of_not_tendsto_atTop {lam : ℝ}
    (h : ¬ Tendsto (charFun (bernoulliConvMeasure lam)) atTop (𝓝 0)) :
    ¬ Tendsto (charFun (bernoulliConvMeasure lam)) (Filter.cocompact ℝ) (𝓝 0) := by
  intro hlim
  refine h (hlim.mono_left ?_)
  rw [cocompact_eq_atBot_atTop]
  exact le_sup_right

/-- For every integer `b : ℕ` with `2 < b`, the characteristic function of `bernoulliConvMeasure b`
is nonzero at `Real.pi`. -/
theorem charFun_bernoulliConvMeasure_natCast_pi_ne_zero {b : ℕ} (hb : 2 < b) :
    charFun (bernoulliConvMeasure b) Real.pi ≠ 0 := by
  have h1 : 1 < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  rw [charFun_bernoulliConvMeasure_eq_ofReal h1 Real.pi, ne_eq, Complex.ofReal_eq_zero]
  have hterm : (fun n : ℕ ↦ Real.cos (Real.pi / (b : ℝ) ^ (n + 1))) =
      fun n : ℕ ↦ 1 + (Real.cos (Real.pi / (b : ℝ) ^ (n + 1)) - 1) := by
    ext n; ring
  rw [hterm]
  refine tprod_one_add_ne_zero_of_summable (fun n ↦ ?_) (summable_norm_cos_div_pow_sub_one h1 _)
  rw [add_sub_cancel]
  refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
  · have hb_pos : 0 < (b : ℝ) ^ (n + 1) := pow_pos (zero_lt_one.trans h1) (n + 1)
    linarith [Real.pi_pos, div_pos Real.pi_pos hb_pos]
  · have hb3 : (3 : ℝ) ≤ (b : ℝ) ^ (n + 1) := by
      calc (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 3 ≤ b)
        _ = (b : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (b : ℝ) ^ (n + 1) := pow_le_pow_right₀ h1.le (by omega)
    calc Real.pi / (b : ℝ) ^ (n + 1)
        ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hb3
      _ < Real.pi / 2 := by linarith [Real.pi_pos]

/-- For every integer `b : ℕ` with `2 < b`, `0 < ‖charFun (bernoulliConvMeasure b) Real.pi‖`. -/
theorem norm_charFun_bernoulliConvMeasure_natCast_pi_pos {b : ℕ} (hb : 2 < b) :
    0 < ‖charFun (bernoulliConvMeasure b) Real.pi‖ :=
  norm_pos_iff.mpr (charFun_bernoulliConvMeasure_natCast_pi_ne_zero hb)

/-- **Kershner's constant-modulus identity**: for every integer `b : ℕ` with `2 < b` and `m : ℕ`,
`‖charFun (bernoulliConvMeasure b) (Real.pi * (b : ℝ) ^ m)‖ =
  ‖charFun (bernoulliConvMeasure b) Real.pi‖`. -/
theorem norm_charFun_bernoulliConvMeasure_natCast_pi_mul_pow {b : ℕ} (hb : 2 < b) (m : ℕ) :
    ‖charFun (bernoulliConvMeasure b) (Real.pi * (b : ℝ) ^ m)‖ =
      ‖charFun (bernoulliConvMeasure b) Real.pi‖ := by
  have h1 : 1 < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  rw [mul_comm Real.pi, charFun_bernoulliConvMeasure_mul_pow h1 m Real.pi, norm_mul, norm_prod]
  have hprod : (∏ j ∈ Finset.range m, ‖(Real.cos ((b : ℝ) ^ j * Real.pi) : ℂ)‖) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs,
      show ((b : ℝ) ^ j) = (((b ^ j : ℕ) : ℤ) : ℝ) by norm_cast]
    exact Real.abs_cos_int_mul_pi (b ^ j : ℕ)
  rw [hprod, mul_one]

/-- For every integer `b : ℕ` with `2 < b`, `‖charFun (bernoulliConvMeasure b) t‖` does not
converge to `0` as `t → ∞`. -/
theorem not_tendsto_norm_charFun_bernoulliConvMeasure_natCast_atTop {b : ℕ} (hb : 2 < b) :
    ¬ Tendsto (fun t ↦ ‖charFun (bernoulliConvMeasure b) t‖) atTop (𝓝 0) :=
  not_tendsto_norm_charFun_atTop_of_eventually_le (by exact_mod_cast (by omega : 1 < b))
    ⟨‖charFun (bernoulliConvMeasure b) Real.pi‖,
      norm_charFun_bernoulliConvMeasure_natCast_pi_pos hb,
      Filter.Eventually.of_forall fun m ↦
        (norm_charFun_bernoulliConvMeasure_natCast_pi_mul_pow hb m).symm.le⟩

/-- For every integer `b : ℕ` with `2 < b`, `charFun (bernoulliConvMeasure b)` does not converge
to `0` along `Filter.atTop`. -/
theorem not_tendsto_charFun_bernoulliConvMeasure_natCast_atTop {b : ℕ} (hb : 2 < b) :
    ¬ Tendsto (charFun (bernoulliConvMeasure b)) atTop (𝓝 0) :=
  not_tendsto_charFun_atTop_of_not_tendsto_norm
    (not_tendsto_norm_charFun_bernoulliConvMeasure_natCast_atTop hb)

/-- For every integer `b : ℕ` with `2 < b`, `charFun (bernoulliConvMeasure b)` does not converge
to `0` along `Filter.cocompact ℝ`. -/
theorem not_tendsto_charFun_bernoulliConvMeasure_natCast_cocompact {b : ℕ} (hb : 2 < b) :
    ¬ Tendsto (charFun (bernoulliConvMeasure b)) (Filter.cocompact ℝ) (𝓝 0) :=
  not_tendsto_charFun_cocompact_of_not_tendsto_atTop
    (not_tendsto_charFun_bernoulliConvMeasure_natCast_atTop hb)

end KershnerNonvanishing

/-! ### Kershner (1936) Logarithmic Fourier Decay for Non-Integer Rationals `q / p > 1` -/

section KershnerRationalDecay

private def nearestInt (u : ℝ) : ℤ := ⌊u + 1 / 2⌋

private def nearestDist (u : ℝ) : ℝ := u - nearestInt u

private lemma abs_nearestDist_le_half (u : ℝ) : |nearestDist u| ≤ 1 / 2 := by
  rw [nearestDist, nearestInt, abs_le]
  have h1 := Int.floor_le (u + 1 / 2)
  have h2 := Int.lt_floor_add_one (u + 1 / 2)
  constructor <;> linarith

private lemma abs_cos_pi_mul_le_of_nearestDist_ge {q : ℕ} (hq : 1 ≤ q) {u : ℝ}
    (hu : 1 / (2 * (q : ℝ)) ≤ |nearestDist u|) :
    |Real.cos (Real.pi * u)| ≤ Real.cos (Real.pi / (2 * (q : ℝ))) := by
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have harg : Real.pi * u = Real.pi * nearestDist u + (nearestInt u : ℝ) * Real.pi := by
    rw [nearestDist]; ring
  rw [harg, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
    ← Real.cos_abs (Real.pi * nearestDist u), abs_mul, abs_of_pos Real.pi_pos]
  have hnn : 0 ≤ Real.pi * |nearestDist u| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
  have hlo : Real.pi / (2 * (q : ℝ)) ≤ Real.pi * |nearestDist u| := by
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left hu Real.pi_pos.le
  have hhi : Real.pi * |nearestDist u| ≤ Real.pi / 2 := by
    have hhalf := abs_nearestDist_le_half u
    linarith [mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le]
  have hcos_nn : 0 ≤ Real.cos (Real.pi * |nearestDist u|) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhi⟩
  rw [abs_of_nonneg hcos_nn]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨by positivity, by linarith [Real.pi_pos, hlo.trans hhi]⟩
    ⟨hnn, by linarith [Real.pi_pos]⟩ hlo

private lemma mul_nearestInt_eq_of_nearestDist_lt {p q : ℕ} (hpq : p < q) {u : ℝ}
    (hu1 : |nearestDist u| < 1 / (2 * (q : ℝ)))
    (hu2 : |nearestDist (u * (p : ℝ) / q)| < 1 / (2 * (q : ℝ))) :
    (p : ℤ) * nearestInt u = (q : ℤ) * nearestInt (u * (p : ℝ) / q) := by
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hp_lt_q : (p : ℝ) < q := by exact_mod_cast hpq
  let u' : ℝ := u * (p : ℝ) / q
  have hqu' : (q : ℝ) * u' = (p : ℝ) * u := by
    dsimp only [u']; field_simp [hq_pos.ne']
  have hlin : (((p : ℤ) * nearestInt u - (q : ℤ) * nearestInt u' : ℤ) : ℝ) =
      (q : ℝ) * nearestDist u' - (p : ℝ) * nearestDist u := by
    push_cast; rw [nearestDist, nearestDist]; linear_combination -hqu'
  have habs_lt : |(((p : ℤ) * nearestInt u - (q : ℤ) * nearestInt u' : ℤ) : ℝ)| < 1 := by
    rw [hlin]
    have htri : |(q : ℝ) * nearestDist u' - (p : ℝ) * nearestDist u| ≤
        (q : ℝ) * |nearestDist u'| + (p : ℝ) * |nearestDist u| := by
      calc |(q : ℝ) * nearestDist u' - (p : ℝ) * nearestDist u|
          ≤ |(q : ℝ) * nearestDist u'| + |(p : ℝ) * nearestDist u| := abs_sub _ _
        _ = (q : ℝ) * |nearestDist u'| + (p : ℝ) * |nearestDist u| := by
            rw [abs_mul, abs_mul, abs_of_pos hq_pos,
              abs_of_nonneg (a := (p : ℝ)) (Nat.cast_nonneg p)]
    have hq_part : (q : ℝ) * |nearestDist u'| < 1 / 2 := by
      have := mul_lt_mul_of_pos_left hu2 hq_pos
      have hsimp : (q : ℝ) * (1 / (2 * (q : ℝ))) = 1 / 2 := by field_simp [hq_pos.ne']
      linarith
    have hp_part : (p : ℝ) * |nearestDist u| < 1 / 2 := by
      calc (p : ℝ) * |nearestDist u|
          ≤ (q : ℝ) * |nearestDist u| :=
            mul_le_mul_of_nonneg_right hp_lt_q.le (abs_nonneg _)
        _ < (q : ℝ) * (1 / (2 * (q : ℝ))) := mul_lt_mul_of_pos_left hu1 hq_pos
        _ = 1 / 2 := by field_simp [hq_pos.ne']
    linarith
  have hz_zero : (p : ℤ) * nearestInt u - (q : ℤ) * nearestInt u' = 0 := by
    rw [← Int.cast_abs] at habs_lt
    have hlt1 : |(p : ℤ) * nearestInt u - (q : ℤ) * nearestInt u'| < 1 := by
      exact_mod_cast habs_lt
    have hnn := abs_nonneg ((p : ℤ) * nearestInt u - (q : ℤ) * nearestInt u')
    have habs0 : |(p : ℤ) * nearestInt u - (q : ℤ) * nearestInt u'| = 0 := by omega
    exact abs_eq_zero.mp habs0
  linarith

private def kershnerUSeq (p q : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  (t / Real.pi) * ((p : ℝ) / q) ^ (j + 1)

private lemma exists_good_index_of_kershnerUSeq {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hcop : Nat.Coprime p q) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht_lo : (q : ℝ) ^ 2 ≤ t) (ht_hi : t ≤ (q : ℝ) ^ (m - 1)) :
    ∃ j ∈ Finset.range m, 1 / (2 * (q : ℝ)) ≤ |nearestDist (kershnerUSeq p q t j)| := by
  by_contra! hbad
  have hq3 : 3 ≤ q := by omega
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have ht_pos : 0 < t := lt_of_lt_of_le (pow_pos hq_pos 2) ht_lo
  have hstep : ∀ j, j + 1 < m →
      (p : ℤ) * nearestInt (kershnerUSeq p q t j) =
        (q : ℤ) * nearestInt (kershnerUSeq p q t (j + 1)) := fun j hj ↦ by
    have hrec : kershnerUSeq p q t (j + 1) = kershnerUSeq p q t j * (p : ℝ) / q := by
      rw [kershnerUSeq, kershnerUSeq, pow_succ]; ring
    rw [hrec]
    exact mul_nearestInt_eq_of_nearestDist_lt hpq
      (hbad j (Finset.mem_range.mpr (by omega)))
      (hrec ▸ hbad (j + 1) (Finset.mem_range.mpr hj))
  have hpow_rel : ∀ j < m,
      (p : ℤ) ^ j * nearestInt (kershnerUSeq p q t 0) =
        (q : ℤ) ^ j * nearestInt (kershnerUSeq p q t j) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      calc (p : ℤ) ^ (j + 1) * nearestInt (kershnerUSeq p q t 0)
          = (p : ℤ) * ((p : ℤ) ^ j * nearestInt (kershnerUSeq p q t 0)) := by ring
        _ = (p : ℤ) * ((q : ℤ) ^ j * nearestInt (kershnerUSeq p q t j)) := by rw [ih (by omega)]
        _ = (q : ℤ) ^ j * ((p : ℤ) * nearestInt (kershnerUSeq p q t j)) := by ring
        _ = (q : ℤ) ^ j * ((q : ℤ) * nearestInt (kershnerUSeq p q t (j + 1))) := by
            rw [hstep j hj]
        _ = (q : ℤ) ^ (j + 1) * nearestInt (kershnerUSeq p q t (j + 1)) := by ring
  have hu0_ge : 1 ≤ kershnerUSeq p q t 0 := by
    rw [kershnerUSeq, pow_one]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    have hq3r : (3 : ℝ) ≤ q := by exact_mod_cast hq3
    have ht_div : (q : ℝ) ^ 2 / 4 ≤ t / Real.pi := by
      calc (q : ℝ) ^ 2 / 4 ≤ t / 4 := div_le_div_of_nonneg_right ht_lo (by norm_num)
        _ ≤ t / Real.pi := div_le_div_of_nonneg_left ht_pos.le Real.pi_pos hpi4.le
    calc (1 : ℝ) ≤ (q : ℝ) / 2 := by linarith
      _ = ((q : ℝ) ^ 2 / 4) * (2 / (q : ℝ)) := by field_simp [hq_pos.ne']; ring
      _ ≤ (t / Real.pi) * ((p : ℝ) / q) :=
          mul_le_mul ht_div (div_le_div_of_nonneg_right hp2 hq_pos.le) (by positivity)
            (div_nonneg ht_pos.le Real.pi_pos.le)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, 1 ≤ k₀ ∧ nearestInt (kershnerUSeq p q t 0) = (k₀ : ℤ) := by
    have hd := (abs_le.mp (abs_nearestDist_le_half (kershnerUSeq p q t 0))).2
    rw [nearestDist] at hd
    have hgt : (1 / 2 : ℝ) ≤ (nearestInt (kershnerUSeq p q t 0) : ℝ) := by linarith
    have hgt0 : 1 ≤ nearestInt (kershnerUSeq p q t 0) := by
      by_contra! hle
      have : (nearestInt (kershnerUSeq p q t 0) : ℝ) ≤ 0 := by
        exact_mod_cast (by omega : nearestInt (kershnerUSeq p q t 0) ≤ 0)
      linarith
    exact ⟨(nearestInt (kershnerUSeq p q t 0)).toNat, by omega, by omega⟩
  have hrel_end := hpow_rel (m - 1) (by omega)
  rw [hk₀.2] at hrel_end
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, nearestInt (kershnerUSeq p q t (m - 1)) = (k₁ : ℤ) := by
    have hnn : 0 ≤ nearestInt (kershnerUSeq p q t (m - 1)) := by
      by_contra! hneg
      have hneg_rhs : (q : ℤ) ^ (m - 1) * nearestInt (kershnerUSeq p q t (m - 1)) < 0 :=
        mul_neg_of_pos_of_neg (pow_pos (by omega : (0 : ℤ) < q) _) hneg
      have hpos_lhs : 0 < (p : ℤ) ^ (m - 1) * (k₀ : ℤ) :=
        mul_pos (pow_pos (by omega : (0 : ℤ) < p) _) (by exact_mod_cast hk₀.1)
      linarith
    exact ⟨(nearestInt (kershnerUSeq p q t (m - 1))).toNat, by omega⟩
  rw [hk₁] at hrel_end
  have hnat_eq : p ^ (m - 1) * k₀ = q ^ (m - 1) * k₁ := by exact_mod_cast hrel_end
  have hdvd_k0 : q ^ (m - 1) ∣ k₀ :=
    (hcop.symm.pow (m - 1) (m - 1)).dvd_of_dvd_mul_left ⟨k₁, hnat_eq⟩
  have hq_le_k0_real : ((q : ℝ) ^ (m - 1)) ≤ (k₀ : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (by omega) hdvd_k0
  have hk0_lt_t : (k₀ : ℝ) < t := by
    have hd := (abs_le.mp (abs_nearestDist_le_half (kershnerUSeq p q t 0))).1
    rw [nearestDist, hk₀.2, Int.cast_natCast] at hd
    have hk0_le : (k₀ : ℝ) ≤ kershnerUSeq p q t 0 + 1 / 2 := by linarith
    have hu0_lt : kershnerUSeq p q t 0 < t / 3 := by
      rw [kershnerUSeq, pow_one]
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      have hpq_r : (p : ℝ) / q < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast hpq)
      calc (t / Real.pi) * ((p : ℝ) / q)
          < (t / Real.pi) * 1 := mul_lt_mul_of_pos_left hpq_r (div_pos ht_pos Real.pi_pos)
        _ = t / Real.pi := mul_one _
        _ < t / 3 := div_lt_div_of_pos_left ht_pos (by norm_num) hpi3
    have ht9 : (9 : ℝ) ≤ t := by
      calc (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
        _ ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq3) 2
        _ ≤ t := ht_lo
    linarith
  linarith

private lemma norm_charFun_rat_block_le {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hcop : Nat.Coprime p q) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht_lo : (q : ℝ) ^ 2 ≤ t) (ht_hi : t ≤ (q : ℝ) ^ (m - 1)) :
    ‖charFun (bernoulliConvMeasure ((q : ℝ) / p)) t‖ ≤
      Real.cos (Real.pi / (2 * (q : ℝ))) *
        ‖charFun (bernoulliConvMeasure ((q : ℝ) / p)) (t / ((q : ℝ) / p) ^ m)‖ := by
  let lam : ℝ := (q : ℝ) / p
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have h1 : 1 < lam := (one_lt_div hp_pos).mpr (by exact_mod_cast hpq)
  have hlam_pos : 0 < lam := zero_lt_one.trans h1
  obtain ⟨j₀, hj₀_mem, hj₀_dist⟩ :=
    exists_good_index_of_kershnerUSeq hp hpq hcop hm ht_lo ht_hi
  have hj₀_lt : j₀ < m := Finset.mem_range.mp hj₀_mem
  let l₀ : ℕ := m - 1 - j₀
  have hl₀_mem : l₀ ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hsplit : t = lam ^ m * (t / lam ^ m) := by
    field_simp [(pow_pos hlam_pos m).ne']
  conv_lhs => rw [hsplit]
  rw [charFun_bernoulliConvMeasure_mul_pow h1 m (t / lam ^ m), norm_mul, norm_prod]
  let θ : ℝ := Real.cos (Real.pi / (2 * (q : ℝ)))
  have hprod_le : (∏ l ∈ Finset.range m, ‖(Real.cos (lam ^ l * (t / lam ^ m)) : ℂ)‖) ≤ θ := by
    calc (∏ l ∈ Finset.range m, ‖(Real.cos (lam ^ l * (t / lam ^ m)) : ℂ)‖)
        ≤ ∏ l ∈ Finset.range m, (if l = l₀ then θ else 1) := by
          gcongr with l
          rw [Complex.norm_real, Real.norm_eq_abs]
          split_ifs with hl
          · subst hl
            have harg : lam ^ l₀ * (t / lam ^ m) = Real.pi * kershnerUSeq p q t j₀ := by
              have hexp : m = l₀ + (j₀ + 1) := by omega
              rw [kershnerUSeq, hexp, pow_add]
              dsimp only [lam]
              rw [div_pow, div_pow, div_pow]
              field_simp [hp_pos.ne', hq_pos.ne', Real.pi_ne_zero]
            rw [harg]
            exact abs_cos_pi_mul_le_of_nearestDist_ge (by omega) hj₀_dist
          · exact abs_cos_le_one _
      _ = θ := by simp [hl₀_mem]
  calc ‖charFun (bernoulliConvMeasure lam) (t / lam ^ m)‖ *
        ∏ l ∈ Finset.range m, ‖(Real.cos (lam ^ l * (t / lam ^ m)) : ℂ)‖
      ≤ ‖charFun (bernoulliConvMeasure lam) (t / lam ^ m)‖ * θ :=
        mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
    _ = θ * ‖charFun (bernoulliConvMeasure lam) (t / lam ^ m)‖ := mul_comm _ _

private lemma norm_charFun_rat_pow_le {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hcop : Nat.Coprime p q) :
    ∀ (r : ℕ) {t : ℝ}, 0 < t →
      max (2 * Real.log (q : ℝ))
          (4 * Real.log ((q : ℝ) / p) * Real.log (q : ℝ) / Real.log (p : ℝ)) *
        (2 * Real.log (q : ℝ) / Real.log (p : ℝ)) ^ r ≤ Real.log t →
      ‖charFun (bernoulliConvMeasure ((q : ℝ) / p)) t‖ ≤
        Real.cos (Real.pi / (2 * (q : ℝ))) ^ r := by
  let lam : ℝ := (q : ℝ) / p
  let L₀ : ℝ := max (2 * Real.log (q : ℝ))
    (4 * Real.log lam * Real.log (q : ℝ) / Real.log (p : ℝ))
  let K : ℝ := 2 * Real.log (q : ℝ) / Real.log (p : ℝ)
  let θ : ℝ := Real.cos (Real.pi / (2 * (q : ℝ)))
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp_pos : 0 < (p : ℝ) := by linarith
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : 0 < (q : ℝ) := by linarith
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
  have h1 : 1 < lam := (one_lt_div hp_pos).mpr (by exact_mod_cast hpq)
  have hlam_pos : 0 < lam := zero_lt_one.trans h1
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hlog_lt : Real.log (p : ℝ) < Real.log (q : ℝ) :=
    Real.log_lt_log hp_pos (by exact_mod_cast hpq)
  have hK_gt_one : 1 < K := (one_lt_div hlogp_pos).mpr (by linarith)
  have hK_pos : 0 < K := zero_lt_one.trans hK_gt_one
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have harg_pos : 0 < Real.pi / (2 * (q : ℝ)) := by positivity
  have hθ_pos : 0 < θ := by
    refine Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ?_⟩
    exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  intro r
  induction r with
  | zero =>
    intro t _ _
    have hprob : IsProbabilityMeasure (bernoulliConvMeasure lam) :=
      isProbabilityMeasure_bernoulliConvMeasure h1
    simpa only [pow_zero] using norm_charFun_le_one t
  | succ r ih =>
    intro t ht_pos hlogt
    have hL₀_le : L₀ ≤ Real.log t := by
      have h1pow : 1 ≤ K ^ (r + 1) := one_le_pow₀ hK_gt_one.le
      calc L₀ = L₀ * 1 := (mul_one L₀).symm
        _ ≤ L₀ * K ^ (r + 1) := mul_le_mul_of_nonneg_left h1pow hL₀_pos.le
        _ ≤ Real.log t := hlogt
    have h2logq : 2 * Real.log (q : ℝ) ≤ Real.log t := (le_max_left _ _).trans hL₀_le
    have h4bound : 4 * Real.log lam * Real.log (q : ℝ) / Real.log (p : ℝ) ≤ Real.log t :=
      (le_max_right _ _).trans hL₀_le
    let d : ℕ := ⌊Real.log t / Real.log (q : ℝ)⌋₊
    have hd_le : (d : ℝ) ≤ Real.log t / Real.log (q : ℝ) :=
      Nat.floor_le (div_nonneg (by linarith) hlogq_pos.le)
    have hd_gt : Real.log t / Real.log (q : ℝ) < (d : ℝ) + 1 := Nat.lt_floor_add_one _
    let m : ℕ := d + 2
    have ht_lo : (q : ℝ) ^ 2 ≤ t := by
      rw [← Real.exp_log ht_pos, ← Real.exp_log hq_pos, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by push_cast; exact h2logq)
    have ht_hi : t ≤ (q : ℝ) ^ (m - 1) := by
      have hm1 : m - 1 = d + 1 := by omega
      rw [hm1, ← Real.exp_log ht_pos, ← Real.exp_log hq_pos, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hlt : Real.log t < ((d : ℝ) + 1) * Real.log (q : ℝ) :=
        (div_lt_iff₀ hlogq_pos).mp hd_gt
      push_cast
      linarith
    have hblock := norm_charFun_rat_block_le hp hpq hcop (by omega : 1 ≤ m) ht_lo ht_hi
    let t' : ℝ := t / lam ^ m
    have ht'_pos : 0 < t' := div_pos ht_pos (pow_pos hlam_pos m)
    have hlog_lam : Real.log lam = Real.log (q : ℝ) - Real.log (p : ℝ) :=
      Real.log_div hq_pos.ne' hp_pos.ne'
    have hlog_lam_pos : 0 < Real.log lam := Real.log_pos h1
    have hlogt'_ge : L₀ * K ^ r ≤ Real.log t' := by
      have hlog_div : Real.log t' = Real.log t - (m : ℝ) * Real.log lam := by
        rw [Real.log_div ht_pos.ne' (pow_pos hlam_pos m).ne', Real.log_pow]
      have hm_mul : (m : ℝ) * Real.log lam ≤
          (Real.log t / Real.log (q : ℝ)) * Real.log lam + 2 * Real.log lam := by
        have hm_cast : (m : ℝ) = (d : ℝ) + 2 := by exact_mod_cast rfl
        have hd_mul := mul_le_mul_of_nonneg_right hd_le hlog_lam_pos.le
        rw [hm_cast, add_mul]
        linarith
      have hstep1 : 2 * (Real.log t / K) - 2 * Real.log lam ≤ Real.log t' := by
        have hid : Real.log t - (Real.log t / Real.log (q : ℝ)) * Real.log lam =
            2 * (Real.log t / K) := by
          dsimp only [K]
          rw [hlog_lam]
          field_simp [hlogp_pos.ne', hlogq_pos.ne']
          ring
        linarith
      have hstep2 : 2 * Real.log lam ≤ Real.log t / K := by
        have hmul := (div_le_iff₀ hlogp_pos).mp h4bound
        have hK_eq : Real.log t / K =
            (Real.log t * Real.log (p : ℝ)) / (2 * Real.log (q : ℝ)) := by
          dsimp only [K]
          field_simp [hlogp_pos.ne', hlogq_pos.ne']
        rw [hK_eq, le_div_iff₀ (by positivity : 0 < 2 * Real.log (q : ℝ))]
        linarith
      have hstep4 : L₀ * K ^ r ≤ Real.log t / K := by
        rw [le_div_iff₀ hK_pos, mul_assoc, ← pow_succ]
        exact hlogt
      linarith
    calc ‖charFun (bernoulliConvMeasure lam) t‖
        ≤ θ * ‖charFun (bernoulliConvMeasure lam) t'‖ := hblock
      _ ≤ θ * θ ^ r := mul_le_mul_of_nonneg_left (ih ht'_pos hlogt'_ge) hθ_pos.le
      _ = θ ^ (r + 1) := (pow_succ' θ r).symm

/-- Explicit logarithmic Fourier-decay exponent `γ(p, q)` in Kershner's (1936) theorem for
non-integer rational Bernoulli convolution parameters `q / p`:
`-log (cos (π / (2 * q))) / log (2 * log q / log p)`. -/
def kershnerDecayExp (p q : ℕ) : ℝ :=
  -Real.log (Real.cos (Real.pi / (2 * (q : ℝ)))) /
    Real.log (2 * Real.log (q : ℝ) / Real.log (p : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.kershnerDecayExp`. -/
theorem kershnerDecayExp_def (p q : ℕ) :
    kershnerDecayExp p q =
      -Real.log (Real.cos (Real.pi / (2 * (q : ℝ)))) /
        Real.log (2 * Real.log (q : ℝ) / Real.log (p : ℝ)) := rfl

/-- For integers `1 < p < q`, the Kershner logarithmic decay exponent `kershnerDecayExp p q` is
strictly positive. -/
theorem kershnerDecayExp_pos {p q : ℕ} (hp : 1 < p) (hpq : p < q) :
    0 < kershnerDecayExp p q := by
  rw [kershnerDecayExp]
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp_lt_q : (p : ℝ) < q := by exact_mod_cast hpq
  have harg_pos : 0 < Real.pi / (2 * (q : ℝ)) := by positivity
  have harg_lt : Real.pi / (2 * (q : ℝ)) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (q : ℝ))) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_lt⟩
  have hcos_lt : Real.cos (Real.pi / (2 * (q : ℝ))) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨by norm_num, Real.pi_pos.le⟩
      ⟨harg_pos.le, by linarith [Real.pi_pos]⟩ harg_pos
  have hnum_pos : 0 < -Real.log (Real.cos (Real.pi / (2 * (q : ℝ)))) :=
    neg_pos.mpr (Real.log_neg hcos_pos hcos_lt)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlog_lt : Real.log (p : ℝ) < Real.log (q : ℝ) :=
    Real.log_lt_log (by linarith) hp_lt_q
  have hratio_gt : 1 < 2 * Real.log (q : ℝ) / Real.log (p : ℝ) :=
    (one_lt_div hlogp_pos).mpr (by linarith)
  exact div_pos hnum_pos (Real.log_pos hratio_gt)

/-- **Kershner's (1936) rational logarithmic Fourier-decay theorem**: for coprime integers
`1 < p < q`, `charFun (bernoulliConvMeasure ((q : ℝ) / p)) =O[atTop]
  fun t ↦ (Real.log |t|) ^ (-kershnerDecayExp p q)`. -/
theorem isBigO_charFun_bernoulliConvMeasure_rat_atTop {p q : ℕ} (hp : 1 < p)
    (hpq : p < q) (hcop : Nat.Coprime p q) :
    charFun (bernoulliConvMeasure ((q : ℝ) / p)) =O[atTop]
      fun t : ℝ ↦ (Real.log |t|) ^ (-kershnerDecayExp p q) := by
  let lam : ℝ := (q : ℝ) / p
  let L₀ : ℝ := max (2 * Real.log (q : ℝ))
    (4 * Real.log lam * Real.log (q : ℝ) / Real.log (p : ℝ))
  let K : ℝ := 2 * Real.log (q : ℝ) / Real.log (p : ℝ)
  let θ : ℝ := Real.cos (Real.pi / (2 * (q : ℝ)))
  let γ : ℝ := kershnerDecayExp p q
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp_pos : 0 < (p : ℝ) := by linarith
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlog_lt : Real.log (p : ℝ) < Real.log (q : ℝ) :=
    Real.log_lt_log hp_pos (by exact_mod_cast hpq)
  have hK_gt_one : 1 < K := (one_lt_div hlogp_pos).mpr (by linarith)
  have hlogK_pos : 0 < Real.log K := Real.log_pos hK_gt_one
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have harg_pos : 0 < Real.pi / (2 * (q : ℝ)) := by positivity
  have harg_lt : Real.pi / (2 * (q : ℝ)) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hθ_pos : 0 < θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_lt⟩
  have hθ_lt : θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨by norm_num, Real.pi_pos.le⟩
      ⟨harg_pos.le, by linarith [Real.pi_pos]⟩ harg_pos
  have hlogθ_neg : Real.log θ < 0 := Real.log_neg hθ_pos hθ_lt
  refine Asymptotics.IsBigO.of_bound (θ⁻¹ * L₀ ^ γ) ?_
  filter_upwards [eventually_ge_atTop (Real.exp L₀)] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos L₀) ht
  have habs_t : |t| = t := abs_of_pos ht_pos
  have hL₀_le_log : L₀ ≤ Real.log t := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos L₀) ht
  have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hL₀_pos hL₀_le_log
  have hratio_ge1 : 1 ≤ Real.log t / L₀ := (one_le_div hL₀_pos).mpr hL₀_le_log
  let x : ℝ := Real.log (Real.log t / L₀) / Real.log K
  have hx_nonneg : 0 ≤ x := div_nonneg (Real.log_nonneg hratio_ge1) hlogK_pos.le
  let r : ℕ := ⌊x⌋₊
  have hr_le : (r : ℝ) ≤ x := Nat.floor_le hx_nonneg
  have hx_lt : x < (r : ℝ) + 1 := Nat.lt_floor_add_one x
  have hKr_le : L₀ * K ^ r ≤ Real.log t := by
    have h1 : (r : ℝ) * Real.log K ≤ Real.log (Real.log t / L₀) :=
      (le_div_iff₀ hlogK_pos).mp hr_le
    have h2 : K ^ r ≤ Real.log t / L₀ := by
      rw [← Real.exp_log (zero_lt_one.trans hK_gt_one), ← Real.exp_nat_mul,
        ← Real.exp_log (div_pos hlogt_pos hL₀_pos)]
      exact Real.exp_le_exp.mpr h1
    exact (le_div_iff₀' hL₀_pos).mp h2
  have hchar_le : ‖charFun (bernoulliConvMeasure lam) t‖ ≤ θ ^ r :=
    norm_charFun_rat_pow_le hp hpq hcop r ht_pos hKr_le
  have hθ_r1 : θ ^ (r + 1) ≤ (Real.log t / L₀) ^ (-γ) := by
    rw [← Real.exp_log hθ_pos, ← Real.exp_nat_mul,
      Real.rpow_def_of_pos (div_pos hlogt_pos hL₀_pos)]
    refine Real.exp_le_exp.mpr ?_
    have hmul : ((r : ℝ) + 1) * Real.log θ ≤ x * Real.log θ :=
      mul_le_mul_of_nonpos_right hx_lt.le hlogθ_neg.le
    have hx_eq : x * Real.log θ = Real.log (Real.log t / L₀) * (-γ) := by
      dsimp only [x, γ, kershnerDecayExp, θ, K]
      field_simp [hlogK_pos.ne']
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hdiv_rpow : (Real.log t / L₀) ^ (-γ) = L₀ ^ γ * (Real.log t) ^ (-γ) := by
    rw [Real.div_rpow hlogt_pos.le hL₀_pos.le, div_eq_mul_inv, ← Real.rpow_neg hL₀_pos.le,
      neg_neg, mul_comm]
  have hrpow_pos : 0 < (Real.log |t|) ^ (-γ) := by
    rw [habs_t]; exact Real.rpow_pos_of_pos hlogt_pos _
  rw [Real.norm_of_nonneg hrpow_pos.le, habs_t]
  calc ‖charFun (bernoulliConvMeasure lam) t‖
      ≤ θ ^ r := hchar_le
    _ = θ⁻¹ * θ ^ (r + 1) := by rw [pow_succ', inv_mul_cancel_left₀ hθ_pos.ne']
    _ ≤ θ⁻¹ * (Real.log t / L₀) ^ (-γ) :=
        mul_le_mul_of_nonneg_left hθ_r1 (inv_nonneg.mpr hθ_pos.le)
    _ = (θ⁻¹ * L₀ ^ γ) * (Real.log t) ^ (-γ) := by rw [hdiv_rpow, mul_assoc]

/-- Existential form of Kershner's (1936) rational logarithmic Fourier-decay theorem: for coprime
integers `1 < p < q`, there exists `γ > 0` such that
`charFun (bernoulliConvMeasure ((q : ℝ) / p)) =O[atTop] fun t ↦ (Real.log |t|) ^ (-γ)`. -/
theorem exists_pos_isBigO_charFun_bernoulliConvMeasure_rat_atTop {p q : ℕ} (hp : 1 < p)
    (hpq : p < q) (hcop : Nat.Coprime p q) :
    ∃ γ : ℝ, 0 < γ ∧
      charFun (bernoulliConvMeasure ((q : ℝ) / p)) =O[atTop]
        fun t : ℝ ↦ (Real.log |t|) ^ (-γ) :=
  ⟨kershnerDecayExp p q, kershnerDecayExp_pos hp hpq,
    isBigO_charFun_bernoulliConvMeasure_rat_atTop hp hpq hcop⟩

/-- Two-sided (`Filter.cocompact ℝ`) Kershner logarithmic Fourier-decay bound for coprime integers
`1 < p < q`. -/
theorem isBigO_charFun_bernoulliConvMeasure_rat_cocompact {p q : ℕ} (hp : 1 < p)
    (hpq : p < q) (hcop : Nat.Coprime p q) :
    charFun (bernoulliConvMeasure ((q : ℝ) / p)) =O[Filter.cocompact ℝ]
      fun t : ℝ ↦ (Real.log |t|) ^ (-kershnerDecayExp p q) := by
  have hatTop := isBigO_charFun_bernoulliConvMeasure_rat_atTop hp hpq hcop
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h1 : 1 < (q : ℝ) / p := (one_lt_div hp_pos).mpr (by exact_mod_cast hpq)
  have hneg_char : ∀ t : ℝ,
      charFun (bernoulliConvMeasure ((q : ℝ) / p)) (-t) =
        charFun (bernoulliConvMeasure ((q : ℝ) / p)) t := fun t ↦ by
    rw [charFun_bernoulliConvMeasure h1 (-t), charFun_bernoulliConvMeasure h1 t]
    exact tprod_congr fun n ↦ by rw [neg_div, Real.cos_neg]
  have hatBot : charFun (bernoulliConvMeasure ((q : ℝ) / p)) =O[atBot]
      fun t : ℝ ↦ (Real.log |t|) ^ (-kershnerDecayExp p q) := by
    simpa only [Function.comp_def, hneg_char, abs_neg] using
      hatTop.comp_tendsto Filter.tendsto_neg_atBot_atTop
  rw [cocompact_eq_atBot_atTop]
  exact hatBot.sup hatTop

/-- For coprime integers `1 < p < q`, `charFun (bernoulliConvMeasure ((q : ℝ) / p))` converges to
`0` along `Filter.cocompact ℝ`. -/
theorem tendsto_charFun_bernoulliConvMeasure_rat_cocompact {p q : ℕ} (hp : 1 < p)
    (hpq : p < q) (hcop : Nat.Coprime p q) :
    Tendsto (charFun (bernoulliConvMeasure ((q : ℝ) / p))) (Filter.cocompact ℝ) (𝓝 0) := by
  refine (isBigO_charFun_bernoulliConvMeasure_rat_cocompact hp hpq hcop).trans_tendsto ?_
  have hnorm : Tendsto (fun t : ℝ ↦ |t|) (Filter.cocompact ℝ) atTop := by
    have hfun : (fun t : ℝ ↦ |t|) = fun t : ℝ ↦ ‖t‖ := funext fun t ↦ (Real.norm_eq_abs t).symm
    rw [hfun]
    exact tendsto_norm_cocompact_atTop (E := ℝ)
  exact (tendsto_rpow_neg_atTop (kershnerDecayExp_pos hp hpq)).comp
    (Real.tendsto_log_atTop.comp hnorm)

/-- For coprime integers `1 < p < q`, `charFun (bernoulliConvMeasure ((q : ℝ) / p)) t → 0` as
`t → ∞`. -/
theorem tendsto_charFun_bernoulliConvMeasure_rat_atTop {p q : ℕ} (hp : 1 < p)
    (hpq : p < q) (hcop : Nat.Coprime p q) :
    Tendsto (charFun (bernoulliConvMeasure ((q : ℝ) / p))) atTop (𝓝 0) := by
  refine (tendsto_charFun_bernoulliConvMeasure_rat_cocompact hp hpq hcop).mono_left ?_
  rw [cocompact_eq_atBot_atTop]
  exact le_sup_right

end KershnerRationalDecay

/-! ### Riemann–Lebesgue Decay for Finite Measures & Erdős's (1939) Pisot Theorem -/

section ErdosPisot

/-- **Riemann–Lebesgue lemma for absolutely continuous finite measures**: if `μ` is a finite Borel
measure on `ℝ` with `μ ≪ volume`, then `charFun μ` converges to `0` along `Filter.cocompact ℝ`. -/
theorem tendsto_charFun_cocompact_of_absolutelyContinuous {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) :
    Tendsto (charFun μ) (Filter.cocompact ℝ) (𝓝 0) := by
  let g : ℝ → ℂ := fun x ↦ ((μ.rnDeriv volume x).toReal : ℂ)
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (-(2 * Real.pi)⁻¹)
    (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)))
  have hchar : charFun μ = (fun w : ℝ ↦ ∫ x : ℝ, Real.fourierChar (-(x * w)) • g x) ∘ e := by
    ext t
    rw [Function.comp_apply, charFun_apply_real, ← integral_rnDeriv_smul hμ]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [g]
    have het : e t = -(2 * Real.pi)⁻¹ * t := rfl
    have hexp : 2 * Real.pi * -(x * (-(2 * Real.pi)⁻¹ * t)) = t * x := by
      field_simp [Real.pi_ne_zero]
    rw [Circle.smul_def, Real.fourierChar_apply, het, hexp, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_mul]
    ring
  rw [hchar]
  exact (Real.tendsto_integral_exp_smul_cocompact g).comp e.toCocompactMap.cocompact_tendsto'

/-- If `μ` is a finite Borel measure on `ℝ` with `μ ≪ volume`, then `charFun μ t → 0` as
`t → ∞`. -/
theorem tendsto_charFun_atTop_of_absolutelyContinuous {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) :
    Tendsto (charFun μ) atTop (𝓝 0) := by
  refine (tendsto_charFun_cocompact_of_absolutelyContinuous hμ).mono_left ?_
  rw [cocompact_eq_atBot_atTop]
  exact le_sup_right

private lemma exists_nat_gt_two_of_isPisot_of_mem_range {lam : ℝ} (hP : TauCeti.IsPisot lam)
    (hne : lam ≠ 2) (hint : lam ∈ (algebraMap ℤ ℝ).range) :
    ∃ b : ℕ, 2 < b ∧ lam = b := by
  obtain ⟨n, hn⟩ := hint
  rw [eq_intCast] at hn
  have hn2 : 2 ≤ n := TauCeti.isPisot_intCast_iff.mp (hn.symm ▸ hP)
  lift n to ℕ using (by omega)
  refine ⟨n, ?_, by exact_mod_cast hn.symm⟩
  have hne_nat : n ≠ 2 := fun h2 ↦ hne (by rw [← hn, h2]; norm_num)
  omega

private lemma mem_roots_map_minpoly_int_of_isIntegral {lam : ℝ} (hlam : IsIntegral ℤ lam) :
    (lam : ℂ) ∈ ((minpoly ℤ lam).map (Int.castRingHom ℂ)).roots := by
  have hQm : ((minpoly ℤ lam).map (Int.castRingHom ℂ)).Monic :=
    (minpoly.monic hlam).map (Int.castRingHom ℂ)
  rw [mem_roots hQm.ne_zero, IsRoot.def,
    show Int.castRingHom ℂ = algebraMap ℤ ℂ from rfl, eval_map_algebraMap]
  have haev : aeval (lam : ℂ) (minpoly ℤ lam) =
      Algebra.ofId ℝ ℂ (aeval lam (minpoly ℤ lam)) :=
    aeval_algHom_apply ((Algebra.ofId ℝ ℂ).restrictScalars ℤ) lam (minpoly ℤ lam)
  rw [haev, minpoly.aeval ℤ lam, map_zero]

private lemma nodup_roots_map_minpoly_int_of_isIntegral {lam : ℝ} (hlam : IsIntegral ℤ lam) :
    ((minpoly ℤ lam).map (Int.castRingHom ℂ)).roots.Nodup := by
  have hint_rat : IsIntegral ℚ lam := hlam.tower_top
  have hmin_eq : minpoly ℚ lam = (minpoly ℤ lam).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hlam
  have hQ_eq_rat : (minpoly ℤ lam).map (Int.castRingHom ℂ) =
      (minpoly ℚ lam).map (algebraMap ℚ ℂ) := by
    rw [hmin_eq, Polynomial.map_map]; congr 1
  rw [hQ_eq_rat]
  exact nodup_roots ((separable_map (algebraMap ℚ ℂ)).mpr (minpoly.irreducible hint_rat).separable)

private lemma irrational_pow_of_isPisot_of_not_mem_range {lam : ℝ} (hP : TauCeti.IsPisot lam)
    (hnot_int : lam ∉ (algebraMap ℤ ℝ).range) {k : ℕ} (hk : 1 ≤ k) :
    Irrational (lam ^ k) := by
  rintro ⟨q, hq⟩
  have hd2 : 2 ≤ (minpoly ℤ lam).natDegree :=
    (minpoly.two_le_natDegree_iff hP.isIntegral).mpr hnot_int
  have hmin_eq : minpoly ℚ lam = (minpoly ℤ lam).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hP.isIntegral
  set Q : ℂ[X] := (minpoly ℤ lam).map (Int.castRingHom ℂ)
  have hQ_eq_rat : Q = (minpoly ℚ lam).map (algebraMap ℚ ℂ) := by
    rw [hmin_eq, Polynomial.map_map]; congr 1
  have hQm : Q.Monic := (minpoly.monic hP.isIntegral).map (Int.castRingHom ℂ)
  have hQdeg : Q.natDegree = (minpoly ℤ lam).natDegree :=
    (minpoly.monic hP.isIntegral).natDegree_map (Int.castRingHom ℂ)
  have hQ_nodup : Q.roots.Nodup := nodup_roots_map_minpoly_int_of_isIntegral hP.isIntegral
  have hQ_card : Q.roots.toFinset.card = (minpoly ℤ lam).natDegree := by
    rw [Multiset.toFinset_card_of_nodup hQ_nodup,
      ← (IsAlgClosed.splits Q).natDegree_eq_card_roots, hQdeg]
  have hlam_mem : (lam : ℂ) ∈ Q.roots.toFinset :=
    Multiset.mem_toFinset.mpr (mem_roots_map_minpoly_int_of_isIntegral hP.isIntegral)
  have hcard_erase : (Q.roots.toFinset.erase (lam : ℂ)).card = (minpoly ℤ lam).natDegree - 1 := by
    rw [Finset.card_erase_of_mem hlam_mem, hQ_card]
  obtain ⟨γ, hγ_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Q.roots.toFinset.erase (lam : ℂ)).card)
  have hγ_ne : γ ≠ (lam : ℂ) := (Finset.mem_erase.mp hγ_mem).1
  have hγ_aroot : γ ∈ (minpoly ℤ lam).aroots ℂ := by
    have hmem : γ ∈ Q.roots := Multiset.mem_toFinset.mp (Finset.mem_erase.mp hγ_mem).2
    rwa [aroots_def]
  have hγ_lt : ‖γ‖ < 1 := hP.norm_lt_one hγ_aroot hγ_ne
  have hdvd : minpoly ℚ lam ∣ X ^ k - C q := by
    refine minpoly.dvd ℚ lam ?_
    simp only [map_sub, map_pow, aeval_X, aeval_C, eq_ratCast, ← hq, sub_self]
  have hγ_min : aeval γ (minpoly ℚ lam) = 0 := by
    have hmem : γ ∈ Q.roots := Multiset.mem_toFinset.mp (Finset.mem_erase.mp hγ_mem).2
    rw [mem_roots hQm.ne_zero, IsRoot.def, hQ_eq_rat, eval_map_algebraMap] at hmem
    exact hmem
  have hγ_pow : γ ^ k = ((lam ^ k : ℝ) : ℂ) := by
    have h0 : aeval γ (X ^ k - C q : ℚ[X]) = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hγ_min
    simp only [map_sub, map_pow, aeval_X, aeval_C, eq_ratCast, sub_eq_zero] at h0
    rw [h0, ← hq]; norm_cast
  have hnorm_eq : ‖γ‖ ^ k = lam ^ k := by
    have h1 := congrArg norm hγ_pow
    rwa [norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pow_pos (zero_lt_one.trans hP.one_lt) k)] at h1
  have hlt1 : ‖γ‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg γ) hγ_lt (by omega)
  have hgt1 : 1 < lam ^ k := one_lt_pow₀ hP.one_lt (by omega)
  linarith

private lemma cos_pi_mul_ne_zero_of_irrational {u : ℝ} (hu : Irrational u) :
    Real.cos (Real.pi * u) ≠ 0 := by
  intro h0
  obtain ⟨j, hj⟩ := Real.cos_eq_zero_iff.mp h0
  have hpi := Real.pi_ne_zero
  have hu_eq : u = (((2 * j + 1 : ℤ) : ℚ) / 2 : ℚ) := by
    push_cast
    apply mul_left_cancel₀ hpi
    linarith
  exact hu ⟨((2 * j + 1 : ℤ) : ℚ) / 2, hu_eq.symm⟩

/-- For every Pisot number `lam` with `lam ≠ 2`, `charFun (bernoulliConvMeasure lam) Real.pi ≠ 0`.
-/
theorem charFun_bernoulliConvMeasure_pi_ne_zero_of_isPisot {lam : ℝ} (hP : TauCeti.IsPisot lam)
    (hne : lam ≠ 2) :
    charFun (bernoulliConvMeasure lam) Real.pi ≠ 0 := by
  by_cases hint : lam ∈ (algebraMap ℤ ℝ).range
  · obtain ⟨b, hb2, rfl⟩ := exists_nat_gt_two_of_isPisot_of_mem_range hP hne hint
    exact charFun_bernoulliConvMeasure_natCast_pi_ne_zero hb2
  · rw [charFun_bernoulliConvMeasure_eq_ofReal hP.one_lt Real.pi, ne_eq, Complex.ofReal_eq_zero]
    have hterm : (fun n : ℕ ↦ Real.cos (Real.pi / lam ^ (n + 1))) =
        fun n : ℕ ↦ 1 + (Real.cos (Real.pi / lam ^ (n + 1)) - 1) := by ext n; ring
    rw [hterm]
    refine tprod_one_add_ne_zero_of_summable (fun n ↦ ?_)
      (summable_norm_cos_div_pow_sub_one hP.one_lt Real.pi)
    rw [add_sub_cancel, div_eq_mul_inv]
    exact cos_pi_mul_ne_zero_of_irrational
      (irrational_pow_of_isPisot_of_not_mem_range hP hint (k := n + 1) (by omega)).inv

private lemma exists_conjugate_powerSum_bound_of_isPisot {lam : ℝ} (hP : TauCeti.IsPisot lam)
    (hnot_int : lam ∉ (algebraMap ℤ ℝ).range) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ k : ℕ,
      |lam ^ k - ((minpoly ℤ lam).intPowerSum k : ℝ)| ≤
        (((minpoly ℤ lam).natDegree - 1 : ℕ) : ℝ) * ρ ^ k := by
  set P : ℤ[X] := minpoly ℤ lam
  have hd2 : 2 ≤ P.natDegree := (minpoly.two_le_natDegree_iff hP.isIntegral).mpr hnot_int
  set Q : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hQdeg : Q.natDegree = P.natDegree :=
    (minpoly.monic hP.isIntegral).natDegree_map (Int.castRingHom ℂ)
  have hQ_nodup : Q.roots.Nodup := nodup_roots_map_minpoly_int_of_isIntegral hP.isIntegral
  have hlam_root : (lam : ℂ) ∈ Q.roots := mem_roots_map_minpoly_int_of_isIntegral hP.isIntegral
  set S : Finset ℂ := Q.roots.toFinset.erase (lam : ℂ)
  have hroots_eq : Q.roots = (lam : ℂ) ::ₘ S.val := by
    have hval : Q.roots.toFinset.val = Q.roots := Multiset.dedup_eq_self.mpr hQ_nodup
    rw [Finset.erase_val, hval, Multiset.cons_erase hlam_root]
  have hS_card : S.card = P.natDegree - 1 := by
    rw [Finset.card_erase_of_mem (Multiset.mem_toFinset.mpr hlam_root),
      Multiset.toFinset_card_of_nodup hQ_nodup,
      ← (IsAlgClosed.splits Q).natDegree_eq_card_roots, hQdeg]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let ρ : ℝ := S.sup' hS_ne fun γ ↦ ‖γ‖
  have hρ_nonneg : 0 ≤ ρ := by
    obtain ⟨γ₀, hγ₀⟩ := hS_ne
    exact (norm_nonneg γ₀).trans (Finset.le_sup' (fun γ : ℂ ↦ ‖γ‖) hγ₀)
  have hρ_lt_one : ρ < 1 := by
    refine (Finset.sup'_lt_iff hS_ne).mpr fun γ hγ ↦ ?_
    have hγ_ne : γ ≠ (lam : ℂ) := (Finset.mem_erase.mp hγ).1
    have hγ_aroot : γ ∈ P.aroots ℂ := by
      rw [aroots_def]
      exact Multiset.mem_toFinset.mp (Finset.mem_erase.mp hγ).2
    exact hP.norm_lt_one hγ_aroot hγ_ne
  refine ⟨ρ, ⟨hρ_nonneg, hρ_lt_one⟩, fun k ↦ ?_⟩
  have hpsum : ((P.intPowerSum k : ℤ) : ℂ) = (lam : ℂ) ^ k + ∑ γ ∈ S, γ ^ k := by
    rw [← Polynomial.rootPowerSum_map_intCast (minpoly.monic hP.isIntegral) k,
      Polynomial.rootPowerSum_def, hroots_eq, Multiset.map_cons, Multiset.sum_cons]
    rfl
  have hdiff : ((lam ^ k - (P.intPowerSum k : ℝ) : ℝ) : ℂ) = -(∑ γ ∈ S, γ ^ k) := by
    push_cast; rw [hpsum]; ring
  calc |lam ^ k - (P.intPowerSum k : ℝ)|
      = ‖((lam ^ k - (P.intPowerSum k : ℝ) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑ γ ∈ S, γ ^ k‖ := by rw [hdiff, norm_neg]
    _ ≤ ∑ γ ∈ S, ‖γ ^ k‖ := norm_sum_le S _
    _ ≤ ∑ _ ∈ S, ρ ^ k := Finset.sum_le_sum fun γ hγ ↦ by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg γ) (Finset.le_sup' (fun z : ℂ ↦ ‖z‖) hγ) k
    _ = ((P.natDegree - 1 : ℕ) : ℝ) * ρ ^ k := by
        rw [Finset.sum_const, hS_card, nsmul_eq_mul]

/-- **Erdős's (1939) Pisot non-vanishing lower bound**: for every Pisot number `lam` with
`lam ≠ 2`, there exists `ε > 0` such that `ε ≤ ‖charFun (bernoulliConvMeasure lam) (π * lam ^ m)‖`
for all sufficiently large `m : ℕ`. -/
theorem exists_pos_eventually_le_norm_charFun_bernoulliConvMeasure_of_isPisot {lam : ℝ}
    (hP : TauCeti.IsPisot lam) (hne : lam ≠ 2) :
    ∃ ε > 0, ∀ᶠ m : ℕ in atTop,
      ε ≤ ‖charFun (bernoulliConvMeasure lam) (Real.pi * lam ^ m)‖ := by
  by_cases hint : lam ∈ (algebraMap ℤ ℝ).range
  · obtain ⟨b, hb2, rfl⟩ := exists_nat_gt_two_of_isPisot_of_mem_range hP hne hint
    exact ⟨‖charFun (bernoulliConvMeasure b) Real.pi‖,
      norm_charFun_bernoulliConvMeasure_natCast_pi_pos hb2,
      Filter.Eventually.of_forall fun m ↦
        (norm_charFun_bernoulliConvMeasure_natCast_pi_mul_pow hb2 m).symm.le⟩
  · obtain ⟨ρ, ⟨hρ0, hρ1⟩, hpow_bd⟩ := exists_conjugate_powerSum_bound_of_isPisot hP hint
    let P : ℤ[X] := minpoly ℤ lam
    let C : ℝ := ((P.natDegree - 1 : ℕ) : ℝ)
    have hcos_ne : ∀ k : ℕ, |Real.cos (Real.pi * lam ^ k)| ≠ 0 := fun k ↦ by
      rw [abs_ne_zero]
      rcases k with _ | k
      · simp [Real.cos_pi]
      · exact cos_pi_mul_ne_zero_of_irrational
          (irrational_pow_of_isPisot_of_not_mem_range hP hint (by omega))
    have hsum_cos : Summable fun k : ℕ ↦ ‖|Real.cos (Real.pi * lam ^ k)| - 1‖ := by
      have hgeom : Summable fun k : ℕ ↦ (Real.pi ^ 2 * C ^ 2 / 2) * (ρ ^ 2) ^ k :=
        (summable_geometric_of_lt_one (sq_nonneg ρ)
          (pow_lt_one₀ hρ0 hρ1 two_ne_zero)).mul_left _
      refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      let N : ℤ := P.intPowerSum k
      let δ : ℝ := lam ^ k - (N : ℝ)
      have habs_cos : |Real.cos (Real.pi * lam ^ k)| = |Real.cos (Real.pi * δ)| := by
        have harg : Real.pi * lam ^ k = Real.pi * δ + (N : ℝ) * Real.pi := by
          dsimp only [δ]; ring
        rw [harg, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      have h1_le : ‖|Real.cos (Real.pi * lam ^ k)| - 1‖ ≤ 1 - Real.cos (Real.pi * δ) := by
        rw [habs_cos, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (abs_cos_le_one _))]
        linarith [le_abs_self (Real.cos (Real.pi * δ))]
      have h2_le : 1 - Real.cos (Real.pi * δ) ≤ (Real.pi * δ) ^ 2 / 2 := by
        linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi * δ)]
      have hδ_sq : δ ^ 2 ≤ C ^ 2 * (ρ ^ 2) ^ k := by
        have hδ_abs : |δ| ≤ C * ρ ^ k := hpow_bd k
        have hsq := pow_le_pow_left₀ (abs_nonneg δ) hδ_abs 2
        rw [sq_abs] at hsq
        calc δ ^ 2 ≤ (C * ρ ^ k) ^ 2 := hsq
          _ = C ^ 2 * (ρ ^ 2) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
      calc ‖|Real.cos (Real.pi * lam ^ k)| - 1‖
          ≤ (Real.pi * δ) ^ 2 / 2 := h1_le.trans h2_le
        _ = (Real.pi ^ 2 / 2) * δ ^ 2 := by ring
        _ ≤ (Real.pi ^ 2 / 2) * (C ^ 2 * (ρ ^ 2) ^ k) :=
            mul_le_mul_of_nonneg_left hδ_sq (by positivity)
        _ = (Real.pi ^ 2 * C ^ 2 / 2) * (ρ ^ 2) ^ k := by ring
    have hmul_cos : Multipliable fun k : ℕ ↦ |Real.cos (Real.pi * lam ^ k)| := by
      simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum_cos
    have htprod_ne : (∏' k : ℕ, |Real.cos (Real.pi * lam ^ k)|) ≠ 0 := by
      have hterm : (fun k : ℕ ↦ |Real.cos (Real.pi * lam ^ k)|) =
          fun k : ℕ ↦ 1 + (|Real.cos (Real.pi * lam ^ k)| - 1) := by ext k; ring
      rw [hterm]
      exact tprod_one_add_ne_zero_of_summable (fun k ↦ by rw [add_sub_cancel]; exact hcos_ne k)
        hsum_cos
    let c₀ : ℝ := ∏' k : ℕ, |Real.cos (Real.pi * lam ^ k)|
    have hc₀_pos : 0 < c₀ :=
      lt_of_le_of_ne (tprod_nonneg fun k ↦ abs_nonneg _) htprod_ne.symm
    have hpi_pos : 0 < ‖charFun (bernoulliConvMeasure lam) Real.pi‖ :=
      norm_pos_iff.mpr (charFun_bernoulliConvMeasure_pi_ne_zero_of_isPisot hP hne)
    have htend : Tendsto (fun m : ℕ ↦ ∏ k ∈ Finset.range m, |Real.cos (Real.pi * lam ^ k)|)
        atTop (𝓝 c₀) :=
      hmul_cos.hasProd_iff_tendsto_nat.mp hmul_cos.hasProd
    have hanti : Antitone fun m : ℕ ↦ ∏ k ∈ Finset.range m, |Real.cos (Real.pi * lam ^ k)| :=
      antitone_nat_of_succ_le fun m ↦ by
        rw [Finset.prod_range_succ]
        exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
          (abs_cos_le_one _)
    refine ⟨‖charFun (bernoulliConvMeasure lam) Real.pi‖ * c₀, mul_pos hpi_pos hc₀_pos,
      Filter.Eventually.of_forall fun m ↦ ?_⟩
    rw [mul_comm Real.pi, charFun_bernoulliConvMeasure_mul_pow hP.one_lt m Real.pi, norm_mul,
      norm_prod]
    have hprod_eq : (∏ j ∈ Finset.range m, ‖(Real.cos (lam ^ j * Real.pi) : ℂ)‖) =
        ∏ j ∈ Finset.range m, |Real.cos (Real.pi * lam ^ j)| := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs, mul_comm]
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_left (hanti.le_of_tendsto htend m) hpi_pos.le

/-- **Erdős's (1939) Pisot Fourier non-decay theorem**: for every Pisot number `lam` with
`lam ≠ 2`, `‖charFun (bernoulliConvMeasure lam) t‖` does not converge to `0` as `t → ∞`. -/
theorem not_tendsto_norm_charFun_bernoulliConvMeasure_atTop_of_isPisot {lam : ℝ}
    (hP : TauCeti.IsPisot lam) (hne : lam ≠ 2) :
    ¬ Tendsto (fun t ↦ ‖charFun (bernoulliConvMeasure lam) t‖) atTop (𝓝 0) :=
  not_tendsto_norm_charFun_atTop_of_eventually_le hP.one_lt
    (exists_pos_eventually_le_norm_charFun_bernoulliConvMeasure_of_isPisot hP hne)

/-- For every Pisot number `lam` with `lam ≠ 2`, `charFun (bernoulliConvMeasure lam)` does not
converge to `0` along `Filter.atTop`. -/
theorem not_tendsto_charFun_bernoulliConvMeasure_atTop_of_isPisot {lam : ℝ}
    (hP : TauCeti.IsPisot lam) (hne : lam ≠ 2) :
    ¬ Tendsto (charFun (bernoulliConvMeasure lam)) atTop (𝓝 0) :=
  not_tendsto_charFun_atTop_of_not_tendsto_norm
    (not_tendsto_norm_charFun_bernoulliConvMeasure_atTop_of_isPisot hP hne)

/-- For every Pisot number `lam` with `lam ≠ 2`, `charFun (bernoulliConvMeasure lam)` does not
converge to `0` along `Filter.cocompact ℝ`. -/
theorem not_tendsto_charFun_bernoulliConvMeasure_cocompact_of_isPisot {lam : ℝ}
    (hP : TauCeti.IsPisot lam) (hne : lam ≠ 2) :
    ¬ Tendsto (charFun (bernoulliConvMeasure lam)) (Filter.cocompact ℝ) (𝓝 0) :=
  not_tendsto_charFun_cocompact_of_not_tendsto_atTop
    (not_tendsto_charFun_bernoulliConvMeasure_atTop_of_isPisot hP hne)

/-- **Erdős's (1939) non-absolute-continuity theorem for Pisot parameters**: for every Pisot number
`lam` with `lam ≠ 2`, `bernoulliConvMeasure lam` is not absolutely continuous with respect to
Lebesgue measure `volume`. -/
theorem not_absolutelyContinuous_bernoulliConvMeasure_of_isPisot {lam : ℝ}
    (hP : TauCeti.IsPisot lam) (hne : lam ≠ 2) :
    ¬ bernoulliConvMeasure lam ≪ volume :=
  fun hac ↦ not_tendsto_charFun_bernoulliConvMeasure_cocompact_of_isPisot hP hne
    (tendsto_charFun_cocompact_of_absolutelyContinuous hac)

end ErdosPisot

/-! ### Concrete Quadratic Pisot Witnesses and Dyadic Boundary Sharpness -/

section ConcreteWitnesses

/-- At the golden ratio `Real.goldenRatio = (1 + √5) / 2 ∈ (1, 2)`,
`‖charFun (bernoulliConvMeasure Real.goldenRatio) t‖` does not converge to `0` as `t → ∞`. -/
theorem not_tendsto_norm_charFun_bernoulliConvMeasure_goldenRatio_atTop :
    ¬ Tendsto (fun t ↦ ‖charFun (bernoulliConvMeasure Real.goldenRatio) t‖) atTop (𝓝 0) :=
  not_tendsto_norm_charFun_bernoulliConvMeasure_atTop_of_isPisot TauCeti.isPisot_goldenRatio
    Real.goldenRatio_lt_two.ne

/-- **Erdős (1939)**: at the golden ratio `Real.goldenRatio = (1 + √5) / 2 ∈ (1, 2)`,
`bernoulliConvMeasure Real.goldenRatio` is not absolutely continuous with respect to Lebesgue
measure `volume`. -/
theorem not_absolutelyContinuous_bernoulliConvMeasure_goldenRatio :
    ¬ bernoulliConvMeasure Real.goldenRatio ≪ volume :=
  not_absolutelyContinuous_bernoulliConvMeasure_of_isPisot TauCeti.isPisot_goldenRatio
    Real.goldenRatio_lt_two.ne

/-- At the quadratic Pisot unit `1 + Real.sqrt 2 > 2`,
`‖charFun (bernoulliConvMeasure (1 + Real.sqrt 2)) t‖` does not converge to `0` as `t → ∞`. -/
theorem not_tendsto_norm_charFun_bernoulliConvMeasure_one_add_sqrt_two_atTop :
    ¬ Tendsto (fun t ↦ ‖charFun (bernoulliConvMeasure (1 + Real.sqrt 2)) t‖) atTop (𝓝 0) :=
  not_tendsto_norm_charFun_bernoulliConvMeasure_atTop_of_isPisot TauCeti.isPisot_one_add_sqrt_two
    (by linarith [Real.one_lt_sqrt_two])

/-- At the quadratic Pisot unit `1 + Real.sqrt 2 > 2`, `bernoulliConvMeasure (1 + Real.sqrt 2)` is
not absolutely continuous with respect to Lebesgue measure `volume`. -/
theorem not_absolutelyContinuous_bernoulliConvMeasure_one_add_sqrt_two :
    ¬ bernoulliConvMeasure (1 + Real.sqrt 2) ≪ volume :=
  not_absolutelyContinuous_bernoulliConvMeasure_of_isPisot TauCeti.isPisot_one_add_sqrt_two
    (by linarith [Real.one_lt_sqrt_two])

/-- At the quadratic Pisot unit `1 + Real.sqrt 2 > 2`, `bernoulliConvMeasure (1 + Real.sqrt 2)` and
Lebesgue measure `volume` are mutually singular. -/
theorem mutuallySingular_bernoulliConvMeasure_one_add_sqrt_two_volume :
    bernoulliConvMeasure (1 + Real.sqrt 2) ⟂ₘ volume :=
  mutuallySingular_bernoulliConvMeasure_volume (by linarith [Real.one_lt_sqrt_two])

/-- Boundary sharpness of `lam ≠ 2` in Erdős's Pisot theorem: although `2` is a Pisot number
(`TauCeti.IsPisot 2`), `charFun (bernoulliConvMeasure 2) (Real.pi * 2 ^ m) = 0` for every
`m : ℕ`. -/
theorem charFun_bernoulliConvMeasure_two_pi_mul_pow_eq_zero (m : ℕ) :
    charFun (bernoulliConvMeasure 2) (Real.pi * (2 : ℝ) ^ m) = 0 := by
  have harg : Real.pi * (2 : ℝ) ^ m = (2 : ℝ) ^ (m + 1) * (Real.pi / 2) := by
    rw [pow_succ']; ring
  rw [harg, charFun_bernoulliConvMeasure_mul_pow one_lt_two (m + 1) (Real.pi / 2),
    Finset.prod_range_succ' (fun j ↦ (Real.cos ((2 : ℝ) ^ j * (Real.pi / 2)) : ℂ)) m]
  simp [Real.cos_pi_div_two]

end ConcreteWitnesses

end ProbabilityTheory
