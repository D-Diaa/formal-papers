module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

import Mathlib.Analysis.PSeries

/-!
# Partial-Fraction Expansion and Horizontal Bounds for `(1 - exp (2πiz))⁻¹`

This module develops the Mittag-Leffler partial-fraction expansion of
`(1 - Complex.exp (2 * Real.pi * Complex.I * z))⁻¹` and `Real.pi * Complex.cot (Real.pi * z)`,
its locally uniform convergence on `ℂ \ ℤ`, its connection with `Complex.digamma`, and uniform
bounds along horizontal lines `Im z = a ≠ 0`.

## Main declarations

* `Complex.cotangentPartialFractionTerm`: the `m`-th paired summand `1 / (z - m) + 1 / m`
  (set to `0` at `m = 0`), with API lemmas `cotangentPartialFractionTerm_def`,
  `cotangentPartialFractionTerm_zero`, `cotangentPartialFractionTerm_of_ne_zero`,
  `cotangentPartialFractionTerm_eq_div`, and `cotangentPartialFractionTerm_add_neg`.
* `Complex.norm_cotangentPartialFractionTerm_le`,
  `Complex.summable_norm_cotangentPartialFractionTerm`,
  `Complex.summable_cotangentPartialFractionTerm`: tail decay `O(1 / m^2)` and absolute
  convergence on `ℂ \ ℤ`.
* `Complex.hasSumUniformlyOn_cotangentPartialFractionTerm_tsum`,
  `Complex.hasSumUniformlyOn_cotangentPartialFractionTerm`,
  `Complex.hasSumLocallyUniformlyOn_cotangentPartialFractionTerm`,
  `Complex.summableLocallyUniformlyOn_cotangentPartialFractionTerm`: uniform convergence on compact
  subsets of `ℂ \ ℤ` and locally uniform convergence on `Complex.integerComplement`.
* `Complex.one_sub_exp_two_pi_I_ne_zero`, `Complex.inv_one_sub_exp_two_pi_I_eq_cot`,
  `Complex.pi_mul_cot_pi_eq_tsum_cotangentPartialFractionTerm`,
  `Complex.inv_one_sub_exp_two_pi_I_eq_tsum`,
  `Complex.tsum_subtype_cotangentPartialFractionTerm_eq`,
  `Complex.digamma_one_sub_sub_digamma_eq_tsum`: partial-fraction and digamma reflection
  identities on `ℂ \ ℤ`.
* `Complex.exists_norm_tsum_cotangentPartialFractionTerm_le`,
  `Complex.exists_tsum_norm_cotangentPartialFractionTerm_le`: uniform horizontal-line bounds on
  `Im z = a ≠ 0`.
* `Complex.inv_one_sub_exp_two_pi_I_half`, `Complex.tsum_cotangentPartialFractionTerm_half`,
  `Complex.inv_one_sub_exp_two_pi_I_I_ne_zero`: concrete evaluations and non-vacuity checks at
  `z = 1 / 2` and `z = Complex.I`.
-/

@[expose] public section

open Filter Real Set Topology

namespace Complex

/-! ### Partial-fraction summand and basic API -/

/-- The `m`-th partial-fraction summand `1 / (z - m) + 1 / m` (normalized to `0` at `m = 0`)
in the Mittag-Leffler series for `π * cot (π * z) - 1 / z`. -/
noncomputable def cotangentPartialFractionTerm (z : ℂ) (m : ℤ) : ℂ :=
  if m = 0 then 0 else 1 / (z - m) + 1 / (m : ℂ)

/-- Unfolding identity for `Complex.cotangentPartialFractionTerm`. -/
lemma cotangentPartialFractionTerm_def (z : ℂ) (m : ℤ) :
    cotangentPartialFractionTerm z m =
      if m = 0 then 0 else 1 / (z - m) + 1 / (m : ℂ) :=
  rfl

@[simp, grind =]
lemma cotangentPartialFractionTerm_zero (z : ℂ) :
    cotangentPartialFractionTerm z 0 = 0 := by
  simp [cotangentPartialFractionTerm_def]

@[simp, grind =]
lemma cotangentPartialFractionTerm_of_ne_zero (z : ℂ) {m : ℤ} (hm : m ≠ 0) :
    cotangentPartialFractionTerm z m = (z - m)⁻¹ + (m : ℂ)⁻¹ := by
  simp [cotangentPartialFractionTerm_def, hm]

/-- Combined fraction representation `z / ((z - m) * m)` for `m ≠ 0` and `z ≠ m`. -/
lemma cotangentPartialFractionTerm_eq_div {z : ℂ} {m : ℤ} (hm : m ≠ 0) (hz : z ≠ m) :
    cotangentPartialFractionTerm z m = z / ((z - m) * m) := by
  rw [cotangentPartialFractionTerm_of_ne_zero z hm]
  have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hzm : z - m ≠ 0 := sub_ne_zero.mpr hz
  field_simp
  ring

/-- Pairing opposite nonzero integers `m` and `-m` cancels the `1 / m` term away from poles. -/
lemma cotangentPartialFractionTerm_add_neg (z : ℂ) {m : ℤ} (hm : m ≠ 0)
    (hz₁ : z ≠ m) (hz₂ : z ≠ -m) :
    cotangentPartialFractionTerm z m + cotangentPartialFractionTerm z (-m) =
      1 / (z - m) + 1 / (z + m) := by
  rw [cotangentPartialFractionTerm_of_ne_zero z hm,
    cotangentPartialFractionTerm_of_ne_zero z (neg_ne_zero.mpr hm)]
  have hzm₁ : z - m ≠ 0 := sub_ne_zero.mpr hz₁
  have hzm₂ : z + m ≠ 0 := fun h ↦ hz₂ (eq_neg_of_add_eq_zero_left h)
  have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  push_cast
  rw [sub_neg_eq_add]
  field_simp [hzm₁, hzm₂, hm']
  ring

/-! ### Tail estimates, absolute convergence, and uniform convergence -/

/-- Tail estimate: if `0 < A`, `‖z‖ ≤ A`, and `2 * A ≤ |(m : ℝ)|`, then
`‖cotangentPartialFractionTerm z m‖ ≤ 2 * A / (m : ℝ) ^ 2`. -/
theorem norm_cotangentPartialFractionTerm_le {z : ℂ} {m : ℤ} {A : ℝ}
    (hA : 0 < A) (hz : ‖z‖ ≤ A) (hm : 2 * A ≤ |(m : ℝ)|) :
    ‖cotangentPartialFractionTerm z m‖ ≤ 2 * A / (m : ℝ) ^ 2 := by
  have hm_pos : 0 < |(m : ℝ)| := by linarith
  have hm0 : m ≠ 0 := Int.cast_ne_zero.mp (abs_pos.mp hm_pos)
  have hrev : |(m : ℝ)| - ‖z‖ ≤ ‖z - m‖ := by
    simpa only [Complex.norm_intCast, norm_sub_rev] using norm_sub_norm_le (m : ℂ) z
  have hlow : |(m : ℝ)| / 2 ≤ ‖z - m‖ := by linarith
  have hzm : z ≠ m := by
    intro heq
    rw [heq, sub_self, norm_zero] at hlow
    linarith
  rw [cotangentPartialFractionTerm_eq_div hm0 hzm, norm_div, norm_mul, Complex.norm_intCast]
  have hden_pos : 0 < ‖z - m‖ * |(m : ℝ)| := mul_pos (by linarith) hm_pos
  have hsq_pos : 0 < (m : ℝ) ^ 2 := sq_pos_iff.mpr (Int.cast_ne_zero.mpr hm0)
  rw [div_le_div_iff₀ hden_pos hsq_pos]
  have hprod : (m : ℝ) ^ 2 / 2 ≤ ‖z - m‖ * |(m : ℝ)| := by
    have := mul_le_mul_of_nonneg_right hlow (abs_nonneg (m : ℝ))
    nlinarith [sq_abs (m : ℝ)]
  have h1 : ‖z‖ * (m : ℝ) ^ 2 ≤ A * (m : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hz hsq_pos.le
  have h2 : (2 * A) * ((m : ℝ) ^ 2 / 2) ≤ (2 * A) * (‖z - m‖ * |(m : ℝ)|) :=
    mul_le_mul_of_nonneg_left hprod (by linarith)
  linarith

private lemma eventually_abs_int_ge_cofinite (C : ℝ) :
    ∀ᶠ m : ℤ in cofinite, C ≤ |(m : ℝ)| := by
  rw [Filter.eventually_cofinite]
  refine ((Finset.Icc (-⌈C⌉) ⌈C⌉).finite_toSet).subset fun m hm ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hm
  simp only [Finset.mem_coe, Finset.mem_Icc]
  have h1 : |(m : ℝ)| < ⌈C⌉ := hm.trans_le (Int.le_ceil C)
  have h2 : (-⌈C⌉ : ℝ) ≤ m ∧ (m : ℝ) ≤ ⌈C⌉ := abs_lt.mp h1 |>.imp le_of_lt le_of_lt
  exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩

private lemma summable_one_div_norm_sub_int_sq (z : ℂ) :
    Summable fun m : ℤ ↦ 1 / ‖z - m‖ ^ 2 := by
  have hu : Summable fun m : ℤ ↦ 4 / (m : ℝ) ^ 2 := by
    simpa [div_eq_mul_inv] using
      (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left (4 : ℝ)
  refine hu.of_norm_bounded_eventually ?_
  filter_upwards [eventually_abs_int_ge_cofinite (2 * ‖z‖ + 1)] with m hm
  have hm_pos : 0 < |(m : ℝ)| := by linarith [norm_nonneg z]
  have hrev : |(m : ℝ)| - ‖z‖ ≤ ‖z - m‖ := by
    simpa only [Complex.norm_intCast, norm_sub_rev] using norm_sub_norm_le (m : ℂ) z
  have hlow : |(m : ℝ)| / 2 ≤ ‖z - m‖ := by linarith [norm_nonneg z]
  rw [Real.norm_of_nonneg (by positivity)]
  have hden_pos : 0 < ‖z - m‖ ^ 2 := sq_pos_of_pos (by linarith)
  have hm0 : (m : ℝ) ≠ 0 := abs_pos.mp hm_pos
  have hsq_pos : 0 < (m : ℝ) ^ 2 := sq_pos_iff.mpr hm0
  rw [div_le_div_iff₀ hden_pos hsq_pos]
  have hsq : (m : ℝ) ^ 2 / 4 ≤ ‖z - m‖ ^ 2 := by
    nlinarith [sq_abs (m : ℝ)]
  linarith

private lemma norm_cotangentPartialFractionTerm_le_amgm {z : ℂ} {m : ℤ}
    (hm : m ≠ 0) (hz : z ≠ m) :
    ‖cotangentPartialFractionTerm z m‖ ≤
      (‖z‖ / 2) * (1 / ‖z - m‖ ^ 2 + 1 / (m : ℝ) ^ 2) := by
  rw [cotangentPartialFractionTerm_eq_div hm hz, norm_div, norm_mul, Complex.norm_intCast]
  have h1 : 0 < ‖z - m‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have h2 : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
  have hamgm : 2 * (‖z - m‖ * |(m : ℝ)|) ≤ ‖z - m‖ ^ 2 + (m : ℝ) ^ 2 := by
    have := sq_nonneg (‖z - m‖ - |(m : ℝ)|)
    nlinarith [sq_abs (m : ℝ)]
  have h2_sq : 0 < (m : ℝ) ^ 2 := sq_pos_iff.mpr (Int.cast_ne_zero.mpr hm)
  have hinv : 1 / (‖z - m‖ * |(m : ℝ)|) ≤ (1 / 2) * (1 / ‖z - m‖ ^ 2 + 1 / (m : ℝ) ^ 2) := by
    rw [one_div_add_one_div (pow_ne_zero 2 h1.ne') h2_sq.ne']
    have hden1 : 0 < ‖z - m‖ * |(m : ℝ)| := mul_pos h1 h2
    have hden2 : 0 < ‖z - m‖ ^ 2 * (m : ℝ) ^ 2 := mul_pos (sq_pos_of_pos h1) h2_sq
    rw [div_mul_div_comm, one_mul, div_le_div_iff₀ hden1 (by positivity)]
    have hsq : ‖z - m‖ ^ 2 * (m : ℝ) ^ 2 = (‖z - m‖ * |(m : ℝ)|) ^ 2 := by
      rw [mul_pow, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hamgm hden1.le]
  calc
    ‖z‖ / (‖z - m‖ * |(m : ℝ)|) = ‖z‖ * (1 / (‖z - m‖ * |(m : ℝ)|)) := div_eq_mul_one_div _ _
    _ ≤ ‖z‖ * ((1 / 2) * (1 / ‖z - m‖ ^ 2 + 1 / (m : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hinv (norm_nonneg z)
    _ = (‖z‖ / 2) * (1 / ‖z - m‖ ^ 2 + 1 / (m : ℝ) ^ 2) := by ring

/-- Absolute convergence of `∑' m : ℤ, cotangentPartialFractionTerm z m` for `z ∉ ℤ`. -/
theorem summable_norm_cotangentPartialFractionTerm {z : ℂ} (hz : ∀ m : ℤ, z ≠ m) :
    Summable fun m : ℤ ↦ ‖cotangentPartialFractionTerm z m‖ := by
  have h1 : Summable fun m : ℤ ↦ 1 / ‖z - m‖ ^ 2 := summable_one_div_norm_sub_int_sq z
  have h2 : Summable fun m : ℤ ↦ 1 / (m : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.mpr one_lt_two
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((h1.add h2).mul_left (‖z‖ / 2))
  by_cases hm : m = 0
  · subst hm
    simp only [cotangentPartialFractionTerm_zero, norm_zero]
    positivity
  · exact norm_cotangentPartialFractionTerm_le_amgm hm (hz m)

/-- Summability of `cotangentPartialFractionTerm z` over `ℤ` for `z ∉ ℤ`. -/
theorem summable_cotangentPartialFractionTerm {z : ℂ} (hz : ∀ m : ℤ, z ≠ m) :
    Summable (cotangentPartialFractionTerm z) :=
  (summable_norm_cotangentPartialFractionTerm hz).of_norm

/-- Uniform convergence of `∑' m : ℤ, cotangentPartialFractionTerm z m` to its pointwise sum on
any compact subset `K ⊆ ℂ \ ℤ`. -/
theorem hasSumUniformlyOn_cotangentPartialFractionTerm_tsum {K : Set ℂ}
    (hK : IsCompact K) (hKz : ∀ z ∈ K, ∀ m : ℤ, z ≠ m) :
    HasSumUniformlyOn (fun m z ↦ cotangentPartialFractionTerm z m)
      (fun z ↦ ∑' m : ℤ, cotangentPartialFractionTerm z m) K := by
  have _ := hKz
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let A : ℝ := max R 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hu : Summable fun m : ℤ ↦ 2 * A / (m : ℝ) ^ 2 := by
    simpa [div_eq_mul_inv] using (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left (2 * A)
  refine HasSumUniformlyOn.of_norm_le_summable_eventually hu ?_
  filter_upwards [eventually_abs_int_ge_cofinite (2 * A)] with m hm z hz
  exact norm_cotangentPartialFractionTerm_le hA ((hR z hz).trans (le_max_left _ _)) hm

/-! ### Partial-fraction identities and digamma connection -/

/-- For `z ∉ ℤ`, `1 - Complex.exp (2 * Real.pi * Complex.I * z) ≠ 0`. -/
theorem one_sub_exp_two_pi_I_ne_zero {z : ℂ} (hz : ∀ m : ℤ, z ≠ m) :
    1 - exp (2 * Real.pi * I * z) ≠ 0 := by
  rw [sub_ne_zero, ne_comm]
  intro h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have hmul : 2 * Real.pi * I * z = 2 * Real.pi * I * m := by
    linear_combination hm
  exact hz m (mul_left_cancel₀ h2pi hmul)

/-- Cotangent form of `(1 - Complex.exp (2 * Real.pi * Complex.I * z))⁻¹` on `ℂ \ ℤ`. -/
theorem inv_one_sub_exp_two_pi_I_eq_cot {z : ℂ} (hz : ∀ m : ℤ, z ≠ m) :
    (1 - exp (2 * Real.pi * I * z))⁻¹ = 1 / 2 - 1 / (2 * I) * cot (Real.pi * z) := by
  have hne : 1 - exp (2 * Real.pi * I * z) ≠ 0 := one_sub_exp_two_pi_I_ne_zero hz
  rw [cot_pi_eq_exp_ratio z]
  set w := exp (2 * Real.pi * I * z)
  have hdiv : (1 - w) / (I * (1 - w)) = 1 / I := by
    rw [← div_div, div_right_comm, div_self hne]
  have hprod : 1 / I * ((w + 1) / (2 * I)) = -(w + 1) / 2 := by
    rw [div_mul_div_comm, one_mul, show I * (2 * I) = 2 * I ^ 2 by ring, I_sq]
    ring
  have hmul : (1 - w) * (1 / 2 - 1 / (2 * I) * ((w + 1) / (I * (1 - w)))) = 1 := by
    calc
      (1 - w) * (1 / 2 - 1 / (2 * I) * ((w + 1) / (I * (1 - w))))
          = (1 - w) / 2 - ((1 - w) / (I * (1 - w))) * ((w + 1) / (2 * I)) := by ring
      _ = (1 - w) / 2 - -(w + 1) / 2 := by rw [hdiv, hprod]
      _ = 1 := by ring
  exact inv_eq_of_mul_eq_one_right hmul

/-- Mittag-Leffler partial-fraction identity for `Real.pi * Complex.cot (Real.pi * z)` in terms
of `cotangentPartialFractionTerm z m`. -/
theorem pi_mul_cot_pi_eq_tsum_cotangentPartialFractionTerm {z : ℂ} (hz : ∀ m : ℤ, z ≠ m) :
    Real.pi * cot (Real.pi * z) = 1 / z + ∑' m : ℤ, cotangentPartialFractionTerm z m := by
  have hzC : z ∈ integerComplement := fun ⟨m, hm⟩ ↦ hz m hm.symm
  have hs := summable_cotangentPartialFractionTerm hz
  have hpair := tsum_int_eq_zero_add_tsum_pnat hs
  have hs_pnat_pos : Summable fun n : ℕ+ ↦ cotangentPartialFractionTerm z (n : ℤ) :=
    hs.comp_injective fun a b h ↦ PNat.coe_inj.mp (Int.ofNat.inj h)
  have hs_pnat_neg : Summable fun n : ℕ+ ↦ cotangentPartialFractionTerm z (-(n : ℤ)) :=
    hs.comp_injective fun a b h ↦ PNat.coe_inj.mp (Int.ofNat.inj (neg_inj.mp h))
  have hsum_eq : ∑' m : ℤ, cotangentPartialFractionTerm z m =
      ∑' n : ℕ, (1 / (z - ((n : ℂ) + 1)) + 1 / (z + ((n : ℂ) + 1))) := by
    rw [hpair, cotangentPartialFractionTerm_zero, zero_add]
    have hadd : (∑' n : ℕ+, cotangentPartialFractionTerm z (n : ℤ)) +
        (∑' n : ℕ+, cotangentPartialFractionTerm z (-(n : ℤ))) =
        ∑' n : ℕ+, (cotangentPartialFractionTerm z (n : ℤ) +
          cotangentPartialFractionTerm z (-(n : ℤ))) :=
      (hs_pnat_pos.tsum_add hs_pnat_neg).symm
    rw [hadd, tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦
      cotangentPartialFractionTerm z (k : ℤ) + cotangentPartialFractionTerm z (-(k : ℤ)))]
    refine tsum_congr fun n ↦ ?_
    have hterm := cotangentPartialFractionTerm_add_neg z (m := ((n + 1 : ℕ) : ℤ)) (by positivity)
      (hz _) (by simpa using hz (-((n + 1 : ℕ) : ℤ)))
    push_cast at hterm
    exact hterm
  rw [hsum_eq, ← cot_series_rep' hzC]
  ring

/-- Uniform convergence of `∑' m : ℤ, cotangentPartialFractionTerm z m` to
`π * cot (π * z) - 1 / z` on any compact subset `K ⊆ ℂ \ ℤ`. -/
theorem hasSumUniformlyOn_cotangentPartialFractionTerm {K : Set ℂ}
    (hK : IsCompact K) (hKz : ∀ z ∈ K, ∀ m : ℤ, z ≠ m) :
    HasSumUniformlyOn (fun m z ↦ cotangentPartialFractionTerm z m)
      (fun z ↦ (Real.pi : ℂ) * cot (Real.pi * z) - 1 / z) K := by
  refine (hasSumUniformlyOn_cotangentPartialFractionTerm_tsum hK hKz).congr_right fun z hz ↦ ?_
  rw [pi_mul_cot_pi_eq_tsum_cotangentPartialFractionTerm (hKz z hz)]
  ring

/-- Locally uniform convergence of `∑' m : ℤ, cotangentPartialFractionTerm z m` to
`π * cot (π * z) - 1 / z` on `Complex.integerComplement`. -/
theorem hasSumLocallyUniformlyOn_cotangentPartialFractionTerm :
    HasSumLocallyUniformlyOn (fun m z ↦ cotangentPartialFractionTerm z m)
      (fun z ↦ (Real.pi : ℂ) * cot (Real.pi * z) - 1 / z) integerComplement := by
  refine hasSumLocallyUniformlyOn_of_forall_compact isOpen_compl_range_intCast fun K hKsub hK ↦ ?_
  exact hasSumUniformlyOn_cotangentPartialFractionTerm hK fun z hz m hzm ↦
    hKsub hz ⟨m, hzm.symm⟩

/-- Locally uniform summability of `cotangentPartialFractionTerm` on `Complex.integerComplement`. -/
theorem summableLocallyUniformlyOn_cotangentPartialFractionTerm :
    SummableLocallyUniformlyOn (fun m z ↦ cotangentPartialFractionTerm z m) integerComplement :=
  hasSumLocallyUniformlyOn_cotangentPartialFractionTerm.summableLocallyUniformlyOn

/-- Partial-fraction expansion of `(1 - Complex.exp (2 * Real.pi * Complex.I * z))⁻¹` on
`ℂ \ ℤ`. -/
theorem inv_one_sub_exp_two_pi_I_eq_tsum {z : ℂ} (hz : ∀ m : ℤ, z ≠ m) :
    (1 - exp (2 * Real.pi * I * z))⁻¹ =
      1 / 2 - 1 / (2 * Real.pi * I * z) -
        1 / (2 * Real.pi * I) * ∑' m : ℤ, cotangentPartialFractionTerm z m := by
  rw [inv_one_sub_exp_two_pi_I_eq_cot hz]
  have hcot := pi_mul_cot_pi_eq_tsum_cotangentPartialFractionTerm hz
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiv : (1 : ℂ) / (2 * I) = Real.pi / (2 * Real.pi * I) := by
    rw [show (2 : ℂ) * Real.pi * I = Real.pi * (2 * I) by ring,
      ← mul_div_mul_left (1 : ℂ) (2 * I) hpi, mul_one]
  calc
    1 / 2 - 1 / (2 * I) * cot (Real.pi * z)
        = 1 / 2 - 1 / (2 * Real.pi * I) * (Real.pi * cot (Real.pi * z)) := by
          rw [hdiv]
          ring
    _ = 1 / 2 - 1 / (2 * Real.pi * I) *
          (1 / z + ∑' m : ℤ, cotangentPartialFractionTerm z m) := by
          rw [hcot]
    _ = 1 / 2 - 1 / (2 * Real.pi * I * z) -
          1 / (2 * Real.pi * I) * ∑' m : ℤ, cotangentPartialFractionTerm z m := by
          ring

/-- Equivalence between the `ℤ`-indexed sum of `cotangentPartialFractionTerm z m` and the
subtype sum over `{m : ℤ // m ≠ 0}` for `z ∉ ℤ`. -/
theorem tsum_subtype_cotangentPartialFractionTerm_eq {z : ℂ} (hz : ∀ m : ℤ, z ≠ m) :
    ∑' m : {m : ℤ // m ≠ 0}, (1 / (z - m.1) + 1 / (m.1 : ℂ)) =
      ∑' m : ℤ, cotangentPartialFractionTerm z m := by
  have _ := hz
  rw [← tsum_subtype_eq_of_support_subset (s := {m : ℤ | m ≠ 0})
    (f := cotangentPartialFractionTerm z) (fun m hm h0 ↦ hm (by simp [h0]))]
  exact tsum_congr fun m ↦ by simp [cotangentPartialFractionTerm_of_ne_zero z m.2, one_div]

/-- Partial-fraction expansion of the digamma reflection difference `digamma (1 - z) - digamma z`
on `ℂ \ ℤ`. -/
theorem digamma_one_sub_sub_digamma_eq_tsum {z : ℂ} (hz : ∀ m : ℤ, z ≠ m) :
    digamma (1 - z) - digamma z =
      1 / z + ∑' m : ℤ, cotangentPartialFractionTerm z m := by
  rw [digamma_one_sub hz, add_sub_cancel_left,
    pi_mul_cot_pi_eq_tsum_cotangentPartialFractionTerm hz]

/-! ### Horizontal-line uniform bounds -/

private lemma ne_intCast_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : ∀ m : ℤ, z ≠ m := by
  intro m hm
  apply hz
  simp [hm]

/-- Uniform bound for `‖∑' m : ℤ, cotangentPartialFractionTerm z m‖` along any horizontal line
`Im z = a` with `a ≠ 0`. -/
theorem exists_norm_tsum_cotangentPartialFractionTerm_le {a : ℝ} (ha : a ≠ 0) :
    ∃ C > 0, ∀ z : ℂ, z.im = a → ‖∑' m : ℤ, cotangentPartialFractionTerm z m‖ ≤ C := by
  let r : ℝ := Real.exp (-2 * Real.pi * a)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_ne : r ≠ 1 := by
    intro h
    dsimp [r] at h
    rw [Real.exp_eq_one_iff] at h
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ha h
  have h1r_pos : 0 < |1 - r| := abs_pos.mpr (sub_ne_zero.mpr hr_ne.symm)
  let C : ℝ := Real.pi * ((r + 1) / |1 - r|) + 1 / |a|
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have hnz : ∀ m : ℤ, z ≠ m := ne_intCast_of_im_ne_zero (hz ▸ ha)
  have hsum := pi_mul_cot_pi_eq_tsum_cotangentPartialFractionTerm hnz
  have htsum : ∑' m : ℤ, cotangentPartialFractionTerm z m = Real.pi * cot (Real.pi * z) - 1 / z :=
    eq_sub_of_add_eq' hsum.symm
  have hw_norm : ‖exp (2 * Real.pi * I * z)‖ = r := by
    rw [Complex.norm_exp]
    dsimp [r]
    congr 1
    simp [hz]
  have hcot_le : ‖cot (Real.pi * z)‖ ≤ (r + 1) / |1 - r| := by
    rw [cot_pi_eq_exp_ratio z, norm_div, norm_mul, norm_I, one_mul]
    have hnum : ‖exp (2 * Real.pi * I * z) + 1‖ ≤ r + 1 := by
      calc
        ‖exp (2 * Real.pi * I * z) + 1‖ ≤ ‖exp (2 * Real.pi * I * z)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = r + 1 := by rw [hw_norm, norm_one]
    have hden : |1 - r| ≤ ‖1 - exp (2 * Real.pi * I * z)‖ := by
      simpa only [norm_one, hw_norm] using abs_norm_sub_norm_le (1 : ℂ) (exp (2 * Real.pi * I * z))
    exact div_le_div₀ (by positivity) hnum h1r_pos hden
  have hz_im : |a| ≤ ‖z‖ := by
    rw [← hz]
    exact Complex.abs_im_le_norm z
  have hinv_le : 1 / ‖z‖ ≤ 1 / |a| :=
    one_div_le_one_div_of_le (abs_pos.mpr ha) hz_im
  rw [htsum]
  calc
    ‖(Real.pi : ℂ) * cot (Real.pi * z) - 1 / z‖
        ≤ ‖(Real.pi : ℂ) * cot (Real.pi * z)‖ + ‖1 / z‖ := norm_sub_le _ _
    _ = Real.pi * ‖cot (Real.pi * z)‖ + 1 / ‖z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_div, norm_one]
    _ ≤ Real.pi * ((r + 1) / |1 - r|) + 1 / |a| := by
          gcongr

private lemma tsum_one_div_norm_sub_int_sq_le {z : ℂ} {a : ℝ} (ha : a ≠ 0) (hz : z.im = a) :
    ∑' m : ℤ, 1 / ‖z - m‖ ^ 2 ≤ 2 / a ^ 2 + 4 * ∑' n : ℤ, 1 / (n : ℝ) ^ 2 := by
  let k : ℤ := ⌊z.re⌋
  let δ : ℝ := z.re - k
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr (Int.floor_le z.re)
  have hδ1 : δ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one z.re)
  let bound : ℤ → ℝ := fun n ↦ (if n = 0 ∨ n = 1 then 1 / a ^ 2 else 0) + 4 / (n : ℝ) ^ 2
  have hfin : Summable fun n : ℤ ↦ if n = 0 ∨ n = 1 then 1 / a ^ 2 else 0 := by
    refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ ?_
    simp_all
  have hp : Summable fun n : ℤ ↦ 4 / (n : ℝ) ^ 2 := by
    simpa [div_eq_mul_inv] using (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left (4 : ℝ)
  have hbound_sum : Summable bound := hfin.add hp
  have hshift_eq (n : ℤ) : ‖z - ((k + n : ℤ) : ℂ)‖ ^ 2 = (δ - n) ^ 2 + a ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Int.cast_add, sub_re, add_re, intCast_re, sub_im, add_im, intCast_im, hz,
      add_zero, sub_zero, δ, k]
    ring
  have hle (n : ℤ) : 1 / ‖z - ((k + n : ℤ) : ℂ)‖ ^ 2 ≤ bound n := by
    rw [hshift_eq]
    have hden_pos : 0 < (δ - n) ^ 2 + a ^ 2 := by positivity
    dsimp [bound]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have h_abs : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
      have h_sub : (n : ℝ) ^ 2 / 4 ≤ (δ - n) ^ 2 := by nlinarith
      have h1 : 1 / ((δ - n) ^ 2 + a ^ 2) ≤ 4 / (n : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ hden_pos (by nlinarith)]
        linarith [sq_nonneg a]
      have h0 : 0 ≤ (if n = 0 ∨ n = 1 then 1 / a ^ 2 else 0) := by positivity
      linarith
    · simp only [Int.cast_zero, sub_zero, true_or, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, div_zero, add_zero]
      exact one_div_le_one_div_of_le (sq_pos_of_ne_zero ha) (by linarith [sq_nonneg δ])
    · rcases eq_or_lt_of_le (Int.add_one_le_of_lt hn) with hn1 | hn2
      · have hn1' : n = 1 := by omega
        subst hn1'
        simp only [Int.cast_one, or_true, ↓reduceIte, one_pow, div_one]
        have h1 : 1 / ((δ - 1) ^ 2 + a ^ 2) ≤ 1 / a ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_ne_zero ha) (by linarith [sq_nonneg (δ - 1)])
        linarith
      · have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        have h_sub : (n : ℝ) ^ 2 / 4 ≤ (δ - n) ^ 2 := by nlinarith
        have h1 : 1 / ((δ - n) ^ 2 + a ^ 2) ≤ 4 / (n : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ hden_pos (by nlinarith)]
          linarith [sq_nonneg a]
        have h0 : 0 ≤ (if n = 0 ∨ n = 1 then 1 / a ^ 2 else 0) := by positivity
        linarith
  have hsum_shift : Summable fun n : ℤ ↦ 1 / ‖z - ((k + n : ℤ) : ℂ)‖ ^ 2 :=
    (summable_one_div_norm_sub_int_sq z).comp_injective (add_right_injective k)
  have hfin_tsum : (∑' n : ℤ, if n = 0 ∨ n = 1 then 1 / a ^ 2 else 0) = 2 / a ^ 2 := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ)) fun n hn ↦ by simp_all]
    simp only [Finset.mem_singleton, zero_ne_one, not_false_eq_true, Finset.sum_insert,
      true_or, ↓reduceIte, Finset.sum_singleton, or_true]
    ring
  have hp_tsum : ∑' n : ℤ, 4 / (n : ℝ) ^ 2 = 4 * ∑' n : ℤ, 1 / (n : ℝ) ^ 2 := by
    simp only [div_eq_mul_inv, one_mul, tsum_mul_left]
  calc
    ∑' m : ℤ, 1 / ‖z - m‖ ^ 2 = ∑' n : ℤ, 1 / ‖z - ((k + n : ℤ) : ℂ)‖ ^ 2 :=
      ((Equiv.addLeft k).tsum_eq fun m : ℤ ↦ 1 / ‖z - m‖ ^ 2).symm
    _ ≤ ∑' n : ℤ, bound n := hsum_shift.tsum_le_tsum hle hbound_sum
    _ = (∑' n : ℤ, if n = 0 ∨ n = 1 then 1 / a ^ 2 else 0) + ∑' n : ℤ, 4 / (n : ℝ) ^ 2 :=
      hfin.tsum_add hp
    _ = 2 / a ^ 2 + 4 * ∑' n : ℤ, 1 / (n : ℝ) ^ 2 := by rw [hfin_tsum, hp_tsum]

/-- Uniform linear-in-`‖z‖` bound for the absolute sum
`∑' m : ℤ, ‖cotangentPartialFractionTerm z m‖` along any horizontal line `Im z = a` with
`a ≠ 0`. -/
theorem exists_tsum_norm_cotangentPartialFractionTerm_le {a : ℝ} (ha : a ≠ 0) :
    ∃ C > 0, ∀ z : ℂ, z.im = a → ∑' m : ℤ, ‖cotangentPartialFractionTerm z m‖ ≤ C * ‖z‖ := by
  let S : ℝ := ∑' m : ℤ, 1 / (m : ℝ) ^ 2
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  let C : ℝ := 1 / a ^ 2 + (5 / 2) * S
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have hnz : ∀ m : ℤ, z ≠ m := ne_intCast_of_im_ne_zero (hz ▸ ha)
  have h1 : Summable fun m : ℤ ↦ 1 / ‖z - m‖ ^ 2 := summable_one_div_norm_sub_int_sq z
  have h2 : Summable fun m : ℤ ↦ 1 / (m : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.mpr one_lt_two
  have hle (m : ℤ) : ‖cotangentPartialFractionTerm z m‖ ≤
      (‖z‖ / 2) * (1 / ‖z - m‖ ^ 2 + 1 / (m : ℝ) ^ 2) := by
    by_cases hm : m = 0
    · subst hm
      simp only [cotangentPartialFractionTerm_zero, norm_zero]
      positivity
    · exact norm_cotangentPartialFractionTerm_le_amgm hm (hnz m)
  calc
    ∑' m : ℤ, ‖cotangentPartialFractionTerm z m‖
        ≤ ∑' m : ℤ, (‖z‖ / 2) * (1 / ‖z - m‖ ^ 2 + 1 / (m : ℝ) ^ 2) :=
          (summable_norm_cotangentPartialFractionTerm hnz).tsum_le_tsum hle
            ((h1.add h2).mul_left (‖z‖ / 2))
    _ = (‖z‖ / 2) * (∑' m : ℤ, 1 / ‖z - m‖ ^ 2 + S) := by
          rw [tsum_mul_left, h1.tsum_add h2]
    _ ≤ (‖z‖ / 2) * ((2 / a ^ 2 + 4 * S) + S) := by
          gcongr
          exact tsum_one_div_norm_sub_int_sq_le ha hz
    _ = C * ‖z‖ := by
          dsimp [C]
          ring

/-! ### Non-vacuity sanity checks -/

/-- Concrete evaluation at `z = 1 / 2`: `(1 - exp (2πi · (1 / 2)))⁻¹ = 1 / 2`. -/
theorem inv_one_sub_exp_two_pi_I_half :
    (1 - exp (2 * Real.pi * I * (1 / 2 : ℂ)))⁻¹ = 1 / 2 := by
  rw [show 2 * (Real.pi : ℂ) * I * (1 / 2 : ℂ) = Real.pi * I by ring, exp_pi_mul_I]
  norm_num

/-- Concrete evaluation at `z = 1 / 2`: `∑' m : ℤ, cotangentPartialFractionTerm (1 / 2) m = -2`. -/
theorem tsum_cotangentPartialFractionTerm_half :
    ∑' m : ℤ, cotangentPartialFractionTerm (1 / 2 : ℂ) m = -2 := by
  have hnz : ∀ m : ℤ, (1 / 2 : ℂ) ≠ m := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp only [one_div, inv_re, re_ofNat, normSq_ofNat, intCast_re] at hre
    have h2 : (1 : ℝ) = 2 * (m : ℝ) := by linarith
    have h2Z : (1 : ℤ) = 2 * m := by exact_mod_cast h2
    omega
  have hcot : cot (Real.pi * (1 / 2 : ℂ)) = 0 := by
    rw [cot_pi_eq_exp_ratio (1 / 2 : ℂ),
      show 2 * (Real.pi : ℂ) * I * (1 / 2 : ℂ) = Real.pi * I by ring, exp_pi_mul_I]
    simp
  have hsum := pi_mul_cot_pi_eq_tsum_cotangentPartialFractionTerm hnz
  rw [hcot, mul_zero] at hsum
  linear_combination -hsum

/-- Non-vacuity witness at `z = Complex.I` (`z.im = 1 ≠ 0`), showing
`(1 - exp (2πi · i))⁻¹ ≠ 0`. -/
theorem inv_one_sub_exp_two_pi_I_I_ne_zero :
    (1 - exp (2 * Real.pi * I * I))⁻¹ ≠ 0 := by
  have hnz : ∀ m : ℤ, I ≠ m := ne_intCast_of_im_ne_zero (by simp)
  exact inv_ne_zero (one_sub_exp_two_pi_I_ne_zero hnz)

end Complex
