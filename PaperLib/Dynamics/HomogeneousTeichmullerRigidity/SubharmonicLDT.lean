module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ErgodicLogKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Exponential Large Deviation Theorem for Analytic $\mathrm{SL}(2, \mathbb{C})$ Cocycles

This module proves the Bourgain–Goldstein–Schlag / Avila exponential Large Deviation Theorem
for analytic $1$-periodic $\mathrm{SL}(2, \mathbb{C})$ cocycles along rational approximations
$|\beta - p/q| \le 2/q^2$ (`cocycle_exponential_ldt`), using the Abel-smoothed Green–Riesz
representation from `SubharmonicGreen.lean`, the logarithmic kernel ergodic bounds from
`ErgodicLogKernel.lean`, and an elementary mass-safe Jensen inequality.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real ENNReal Interval Matrix Matrix.Norms.L2Operator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ

namespace Dynamics

/-! ### 3. Singular Sine Integrals and Mass-Safe Jensen Inequality -/

section SineIntegralsAndJensen

private lemma abs_sin_pi_periodic : Function.Periodic (fun u : ℝ ↦ |Real.sin (π * u)|) 1 := by
  intro u
  dsimp only
  rw [show π * (u + 1) = π * u + π by ring, Real.sin_add_pi, abs_neg]

private lemma integrable_abs_sin_rpow_unit {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    IntervalIntegrable (fun u : ℝ ↦ |Real.sin (π * u)| ^ (-p)) volume 0 1 ∧
      (∫ u in (0 : ℝ)..1, |Real.sin (π * u)| ^ (-p)) ≤ 4 := by
  have hneg1 : (-1 : ℝ) < -p := by linarith
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ |Real.sin (π * u)| ^ (-p))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have hcont : Continuous (fun u : ℝ ↦ |Real.sin (π * u)|) := by fun_prop
    exact (hcont.measurable.pow_const (-p)).aestronglyMeasurable
  have hdom_half1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-p)) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' hneg1
  have hdom_half2 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-p)) volume (1 / 2) 1 := by
    have h := hdom_half1.comp_sub_left 1
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [sub_zero, h12] at h
    exact h.symm
  have hle_half1 : ∀ u ∈ Ioc (0 : ℝ) (1 / 2),
      |Real.sin (π * u)| ^ (-p) ≤ u ^ (-p) := fun u hu ↦ by
    have hsin : 2 * u ≤ Real.sin (π * u) := by
      have h1 := Real.mul_le_sin (by nlinarith [Real.pi_pos, hu.1] : 0 ≤ π * u)
        (by nlinarith [Real.pi_pos, hu.2])
      have h2 : 2 / π * (π * u) = 2 * u := by field_simp [Real.pi_ne_zero]
      linarith
    have hge : u ≤ |Real.sin (π * u)| := by
      rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.1]
    exact Real.rpow_le_rpow_of_nonpos hu.1 hge (by linarith)
  have hle_half2 : ∀ u ∈ Ioo (1 / 2 : ℝ) 1,
      |Real.sin (π * u)| ^ (-p) ≤ (1 - u) ^ (-p) := fun u hu ↦ by
    have hsin : 2 * (1 - u) ≤ Real.sin (π * u) := by
      have h1 := Real.mul_le_sin (by nlinarith [Real.pi_pos, hu.2] : 0 ≤ π * (1 - u))
        (by nlinarith [Real.pi_pos, hu.1])
      have h2 : 2 / π * (π * (1 - u)) = 2 * (1 - u) := by field_simp [Real.pi_ne_zero]
      have h3 : Real.sin (π * (1 - u)) = Real.sin (π * u) := by
        rw [show π * (1 - u) = π - π * u by ring, Real.sin_pi_sub]
      linarith
    have hge : 1 - u ≤ |Real.sin (π * u)| := by
      rw [abs_of_pos (by linarith [hu.2])]; linarith [hu.2]
    exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hu.2) hge (by linarith)
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ |Real.sin (π * u)| ^ (-p))
      volume 0 (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine Integrable.mono'
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hdom_half1)
      (hmeas.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right (by norm_num)) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hle_half1 u hu
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ |Real.sin (π * u)| ^ (-p))
      volume (1 / 2) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    refine Integrable.mono'
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hdom_half2)
      (hmeas.mono_measure (Measure.restrict_mono
        (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_left (by norm_num))) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hle_half2 u hu
  refine ⟨hint1.trans hint2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hI1 : (∫ u in (0 : ℝ)..(1 / 2), |Real.sin (π * u)| ^ (-p)) ≤ 2 := by
    have hle : (∫ u in (0 : ℝ)..(1 / 2), |Real.sin (π * u)| ^ (-p)) ≤
        ∫ u in (0 : ℝ)..(1 / 2), u ^ (-p) := by
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint1)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hdom_half1) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hle_half1 u hu
    rw [integral_rpow (Or.inl hneg1), Real.zero_rpow (by linarith), sub_zero] at hle
    have hpow1 : (1 / 2 : ℝ) ^ (-p + 1) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
    have hden : (1 / 2 : ℝ) ≤ -p + 1 := by linarith
    calc (∫ u in (0 : ℝ)..(1 / 2), |Real.sin (π * u)| ^ (-p))
        ≤ (1 / 2 : ℝ) ^ (-p + 1) / (-p + 1) := hle
      _ ≤ 1 / (1 / 2 : ℝ) := div_le_div₀ zero_le_one hpow1 (by norm_num) hden
      _ = 2 := by norm_num
  have hI2 : (∫ u in (1 / 2 : ℝ)..1, |Real.sin (π * u)| ^ (-p)) ≤ 2 := by
    have hle : (∫ u in (1 / 2 : ℝ)..1, |Real.sin (π * u)| ^ (-p)) ≤
        ∫ u in (1 / 2 : ℝ)..1, (1 - u) ^ (-p) := by
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hint2)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hdom_half2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact hle_half2 u hu
    have hsub : (∫ u in (1 / 2 : ℝ)..1, (1 - u) ^ (-p)) =
        ∫ v in (0 : ℝ)..(1 / 2), v ^ (-p) := by
      rw [intervalIntegral.integral_comp_sub_left (fun v ↦ v ^ (-p)) (1 : ℝ)]
      norm_num
    rw [hsub, integral_rpow (Or.inl hneg1), Real.zero_rpow (by linarith), sub_zero] at hle
    have hpow1 : (1 / 2 : ℝ) ^ (-p + 1) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
    have hden : (1 / 2 : ℝ) ≤ -p + 1 := by linarith
    calc (∫ u in (1 / 2 : ℝ)..1, |Real.sin (π * u)| ^ (-p))
        ≤ (1 / 2 : ℝ) ^ (-p + 1) / (-p + 1) := hle
      _ ≤ 1 / (1 / 2 : ℝ) := div_le_div₀ zero_le_one hpow1 (by norm_num) hden
      _ = 2 := by norm_num
  linarith

private lemma integral_abs_sin_rpow_shift_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (a : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |Real.sin (π * (x + a))| ^ (-p)) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, |Real.sin (π * (x + a))| ^ (-p)) ≤ 4 := by
  obtain ⟨hint0, hle0⟩ := integrable_abs_sin_rpow_unit hp0 hp1
  have hper : Function.Periodic (fun u : ℝ ↦ |Real.sin (π * u)| ^ (-p)) 1 := fun u ↦ by
    dsimp only; congr 1; exact abs_sin_pi_periodic u
  have hint_all := hper.intervalIntegrable₀ one_ne_zero hint0
  refine ⟨by simpa using (hint_all (0 + a) (1 + a)).comp_add_right a, ?_⟩
  rw [intervalIntegral.integral_comp_add_right (fun u ↦ |Real.sin (π * u)| ^ (-p)) a, zero_add,
    add_comm (1 : ℝ) a, hper.intervalIntegral_add_eq a 0, zero_add]
  exact hle0

private lemma integral_abs_sin_rpow_nat_mul_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    {q : ℕ} (hq : 0 < q) (a : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |Real.sin (π * (q : ℝ) * (x + a))| ^ (-p)) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, |Real.sin (π * (q : ℝ) * (x + a))| ^ (-p)) ≤ 4 := by
  obtain ⟨hint0, hle0⟩ := integrable_abs_sin_rpow_unit hp0 hp1
  have hper : Function.Periodic (fun u : ℝ ↦ |Real.sin (π * u)| ^ (-p)) 1 := fun u ↦ by
    dsimp only; congr 1; exact abs_sin_pi_periodic u
  have hint_all := hper.intervalIntegrable₀ one_ne_zero hint0
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hrew : (fun x : ℝ ↦ |Real.sin (π * (q : ℝ) * (x + a))| ^ (-p)) =
      fun x : ℝ ↦ (fun u : ℝ ↦ |Real.sin (π * u)| ^ (-p))
        ((q : ℝ) * x + (q : ℝ) * a) := by
    ext x; congr 3; ring
  rw [hrew]
  have hint_mul : IntervalIntegrable
      (fun x : ℝ ↦ (fun u : ℝ ↦ |Real.sin (π * u)| ^ (-p)) ((q : ℝ) * x + (q : ℝ) * a))
      volume 0 1 := by
    have h1 :=
      (hint_all ((q : ℝ) * 0 + (q : ℝ) * a) ((q : ℝ) * 1 + (q : ℝ) * a)).comp_add_right
      ((q : ℝ) * a)
    have h2 := h1.comp_mul_left (c := (q : ℝ))
    simpa [mul_zero, mul_one, zero_add, hq_pos.ne'] using h2
  refine ⟨hint_mul, ?_⟩
  rw [intervalIntegral.integral_comp_mul_add (fun u ↦ |Real.sin (π * u)| ^ (-p)) hq_pos.ne'
    ((q : ℝ) * a), mul_zero, zero_add, mul_one, add_comm (q : ℝ),
    show ((q : ℝ) * a + (q : ℝ)) = (q : ℝ) * a + (q : ℤ) • (1 : ℝ) by simp,
    hper.intervalIntegral_add_zsmul_eq (q : ℤ) ((q : ℝ) * a) hint_all,
    hper.intervalIntegral_add_eq ((q : ℝ) * a) 0, zero_add, zsmul_eq_mul, smul_eq_mul]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
  exact hle0

private lemma ae_sin_pi_mul_ne_zero (c a : ℝ) (hc : c ≠ 0) :
    ∀ᵐ x ∂volume, Real.sin (π * c * (x + a)) ≠ 0 := by
  have hset : {x : ℝ | Real.sin (π * c * (x + a)) = 0} =
      Set.range (fun k : ℤ ↦ (k : ℝ) / c - a) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range, Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 : c * (x + a) = (k : ℝ) := by
        apply mul_left_cancel₀ Real.pi_ne_zero
        linear_combination -hk
      field_simp [hc]; linarith
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      field_simp [hc]; ring
  rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
  have hcompl : {x : ℝ | Real.sin (π * c * (x + a)) ≠ 0}ᶜ =
      {x : ℝ | Real.sin (π * c * (x + a)) = 0} := by ext x; simp
  rw [hcompl, hset]
  exact Set.Countable.measure_zero (Set.countable_range _) volume

/-- Integrated exponential moment bound for the smoothed logarithmic kernel average over
$x \in [0, 1]$: for $q \ge 60$, $|\beta - p/q| \le 2/q^2$, $s \in (0, 1)$, and $t \in \mathbb{R}$,
$\int_0^1 \exp\bigl(-\frac{1}{104} \sum_{j<q} \log |1 - s e^{2\pi i (x - t + j\beta)}|\bigr)\,dx
\le 4 e q^2$. -/
theorem integral_exp_neg_log_prod_le {p : ℤ} {q : ℕ} (hq60 : 60 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) {β : ℝ}
    (hβ : |β - (p : ℝ) / (q : ℝ)| ≤ 2 / ((q : ℝ) ^ 2))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (t : ℝ) :
    (∫ x in (0 : ℝ)..1, Real.exp (-(104 : ℝ)⁻¹ * ∑ j ∈ Finset.range q,
        Real.log ‖(1 : ℂ) - (s : ℂ) *
          Complex.exp (2 * π * I * ((x - t + (j : ℝ) * β : ℝ) : ℂ))‖)) ≤
      4 * Real.exp 1 * (q : ℝ) ^ 2 := by
  have hq : 0 < q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let L : ℝ → ℝ := fun x ↦ Real.exp (-(104 : ℝ)⁻¹ * ∑ j ∈ Finset.range q,
    Real.log ‖(1 : ℂ) - (s : ℂ) *
      Complex.exp (2 * π * I * ((x - t + (j : ℝ) * β : ℝ) : ℂ))‖)
  let Rhs : ℝ → ℝ := fun x ↦ Real.exp 1 * (q : ℝ) *
    (((q : ℝ) / 2) * |Real.sin (π * (q : ℝ) * (x + (-t)))| ^ (-(52 : ℝ)⁻¹) +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range q,
        |Real.sin (π * (x + (-t + (j : ℝ) * β)))| ^ (-(2 : ℝ)⁻¹))
  have hL_cont : Continuous L := by
    dsimp only [L]
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ ?_))
    refine Continuous.log (by fun_prop) fun x ↦ ?_
    have hsq := norm_one_sub_cexp_sq s (x - t + (j : ℝ) * β)
    have hpos : 0 < (1 - s) ^ 2 + 4 * s * (Real.sin (π * (x - t + (j : ℝ) * β))) ^ 2 := by
      have : 0 < (1 - s) ^ 2 := sq_pos_of_pos (sub_pos.mpr hs1)
      nlinarith [sq_nonneg (Real.sin (π * (x - t + (j : ℝ) * β)))]
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq; linarith
  obtain ⟨hint_q, hle_q⟩ := integral_abs_sin_rpow_nat_mul_le (p := (52 : ℝ)⁻¹)
    (by norm_num) (by norm_num) hq (-t)
  have hint_j : ∀ j ∈ Finset.range q,
      IntervalIntegrable (fun x : ℝ ↦
        |Real.sin (π * (x + (-t + (j : ℝ) * β)))| ^ (-(2 : ℝ)⁻¹)) volume 0 1 := fun j _ ↦
    (integral_abs_sin_rpow_shift_le (p := (2 : ℝ)⁻¹) (by norm_num) (by norm_num) _).1
  have hle_j : ∀ j ∈ Finset.range q,
      (∫ x in (0 : ℝ)..1,
        |Real.sin (π * (x + (-t + (j : ℝ) * β)))| ^ (-(2 : ℝ)⁻¹)) ≤ 4 :=
    fun j _ ↦
      (integral_abs_sin_rpow_shift_le (p := (2 : ℝ)⁻¹) (by norm_num) (by norm_num) _).2
  have hint_sum : IntervalIntegrable (fun x : ℝ ↦ ∑ j ∈ Finset.range q,
      |Real.sin (π * (x + (-t + (j : ℝ) * β)))| ^ (-(2 : ℝ)⁻¹)) volume 0 1 :=
    (IntervalIntegrable.sum (Finset.range q) hint_j).congr fun x _ ↦ Finset.sum_apply x _ _
  have hRhs_int : IntervalIntegrable Rhs volume 0 1 :=
    ((hint_q.const_mul ((q : ℝ) / 2)).add (hint_sum.const_mul (1 / 2 : ℝ))).const_mul _
  have hae : ∀ᵐ x ∂volume, L x ≤ Rhs x := by
    have hae_q := ae_sin_pi_mul_ne_zero (q : ℝ) (-t) hq_pos.ne'
    have hae_all : ∀ᵐ x ∂volume, ∀ j ∈ Finset.range q,
        Real.sin (π * 1 * (x + (-t + (j : ℝ) * β))) ≠ 0 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦
        ae_sin_pi_mul_ne_zero 1 (-t + (j : ℝ) * β) one_ne_zero
    filter_upwards [hae_q, hae_all] with x hxq hxj
    have h1 := exp_neg_log_prod_ergodic_le hq60 hcop hβ hs0 hs1 (θ := x - t)
      (by simpa [sub_eq_add_neg] using hxq)
      (fun j hj ↦ by
        have h := hxj j (Finset.mem_range.mpr hj)
        simpa [mul_one, sub_eq_add_neg, add_assoc] using h)
    simpa only [L, Rhs, sub_eq_add_neg, add_assoc] using h1
  have hint_le : (∫ x in (0 : ℝ)..1, L x) ≤ ∫ x in (0 : ℝ)..1, Rhs x := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (hL_cont.intervalIntegrable 0 1))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hRhs_int)
      (ae_restrict_of_ae hae)
  have hRhs_le : (∫ x in (0 : ℝ)..1, Rhs x) ≤ 4 * Real.exp 1 * (q : ℝ) ^ 2 := by
    dsimp only [Rhs]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint_q.const_mul _) (hint_sum.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum hint_j]
    have hsum_le : (∑ j ∈ Finset.range q,
        ∫ x in (0 : ℝ)..1,
          |Real.sin (π * (x + (-t + (j : ℝ) * β)))| ^ (-(2 : ℝ)⁻¹)) ≤
        4 * (q : ℝ) := by
      calc (∑ j ∈ Finset.range q, _) ≤ ∑ _ ∈ Finset.range q, (4 : ℝ) :=
            Finset.sum_le_sum hle_j
        _ = 4 * (q : ℝ) := by simp [mul_comm]
    have hinner : ((q : ℝ) / 2) * (∫ x in (0 : ℝ)..1,
          |Real.sin (π * (q : ℝ) * (x + (-t)))| ^ (-(52 : ℝ)⁻¹)) +
        (1 / 2 : ℝ) * (∑ j ∈ Finset.range q,
          ∫ x in (0 : ℝ)..1,
            |Real.sin (π * (x + (-t + (j : ℝ) * β)))| ^ (-(2 : ℝ)⁻¹)) ≤
        4 * (q : ℝ) := by
      nlinarith [hle_q, hsum_le]
    calc Real.exp 1 * (q : ℝ) * _ ≤ Real.exp 1 * (q : ℝ) * (4 * (q : ℝ)) := by gcongr
      _ = 4 * Real.exp 1 * (q : ℝ) ^ 2 := by ring
  exact hint_le.trans hRhs_le

/-- Elementary mass-safe Jensen inequality on $[-R, R] \times [0, 1]$ with nonnegative weight $\rho$
of total mass $\le K_0$ (valid even if $\rho \equiv 0$). -/
theorem exp_integral_le_of_mass_le {R K₀ : ℝ} (hR : 0 < R) (hK₀ : 0 < K₀)
    {ρ f : ℝ → ℝ → ℝ}
    (hρ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ρ p.1 p.2) (Icc 0 1 ×ˢ Icc (-R) R))
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc 0 1 ×ˢ Icc (-R) R))
    (hρ_nn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-R) R, 0 ≤ ρ t y)
    (hmass : (∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, ρ t y) ≤ K₀) :
    Real.exp (K₀⁻¹ * ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, f t y * ρ t y) ≤
      1 + K₀⁻¹ * ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, Real.exp (f t y) * ρ t y := by
  set M : ℝ := ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, ρ t y
  set a : ℝ := K₀⁻¹ * ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, f t y * ρ t y
  have hM_nn : 0 ≤ M := intervalIntegral.integral_nonneg (by linarith) fun y hy ↦
    intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ hρ_nn t ht y hy
  set θ : ℝ := M / K₀
  have hθ0 : 0 ≤ θ := div_nonneg hM_nn hK₀.le
  have hθ1 : θ ≤ 1 := (div_le_one hK₀).mpr hmass
  -- Tangent line inequality: exp(a) * (1 + u - a) ≤ exp(u)
  have htan : ∀ u : ℝ, Real.exp a * (1 + u - a) ≤ Real.exp u := fun u ↦ by
    have h := Real.add_one_le_exp (u - a)
    calc Real.exp a * (1 + u - a) = Real.exp a * (u - a + 1) := by ring
      _ ≤ Real.exp a * Real.exp (u - a) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
  have htan0 : Real.exp a * (1 - a) ≤ 1 := by
    simpa [Real.exp_zero] using htan 0
  have hcont_t_ρ : ∀ y ∈ Icc (-R) R, IntervalIntegrable (fun t ↦ ρ t y) volume 0 1 :=
    fun y hy ↦
    ((hρ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨ht, hy⟩).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hcont_t_fρ : ∀ y ∈ Icc (-R) R,
      IntervalIntegrable (fun t ↦ f t y * ρ t y) volume 0 1 :=
    fun y hy ↦
      (((hf_cont.mul hρ_cont).comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, hy⟩).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hcont_t_efρ : ∀ y ∈ Icc (-R) R,
      IntervalIntegrable (fun t ↦ Real.exp (f t y) * ρ t y) volume 0 1 := fun y hy ↦
    ((((Real.continuous_exp.comp_continuousOn hf_cont).mul hρ_cont).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨ht, hy⟩).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hcont_y_ρ : IntervalIntegrable (fun y ↦ ∫ t in (0 : ℝ)..1, ρ t y) volume (-R) R := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ ρ p.2 p.1) (Icc (-R) R ×ˢ uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hρ_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun p hp ↦ ⟨hp.2, hp.1⟩
    exact ((continuousOn_intervalIntegral_param h1).mono
      (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
  have hcont_y_fρ :
      IntervalIntegrable (fun y ↦ ∫ t in (0 : ℝ)..1, f t y * ρ t y) volume (-R) R := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ f p.2 p.1 * ρ p.2 p.1)
        (Icc (-R) R ×ˢ uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (hf_cont.mul hρ_cont).comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun p hp ↦ ⟨hp.2, hp.1⟩
    exact ((continuousOn_intervalIntegral_param h1).mono
      (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
  have hcont_y_efρ : IntervalIntegrable
      (fun y ↦ ∫ t in (0 : ℝ)..1, Real.exp (f t y) * ρ t y) volume (-R) R := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (f p.2 p.1) * ρ p.2 p.1)
        (Icc (-R) R ×ˢ uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact ((Real.continuous_exp.comp_continuousOn hf_cont).mul hρ_cont).comp
        (continuous_snd.prodMk continuous_fst).continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
    exact ((continuousOn_intervalIntegral_param h1).mono
      (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
  have hinner : ∀ y ∈ Icc (-R) R,
      Real.exp a *
        ((1 - a) * (∫ t in (0 : ℝ)..1, ρ t y) + ∫ t in (0 : ℝ)..1, f t y * ρ t y) ≤
        ∫ t in (0 : ℝ)..1, Real.exp (f t y) * ρ t y := fun y hy ↦ by
    have hrew : Real.exp a * ((1 - a) * (∫ t in (0 : ℝ)..1, ρ t y) +
          ∫ t in (0 : ℝ)..1, f t y * ρ t y) =
        ∫ t in (0 : ℝ)..1, Real.exp a * (1 + f t y - a) * ρ t y := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        ((hcont_t_ρ y hy).const_mul (1 - a)) (hcont_t_fρ y hy),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hrew]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((((hcont_t_ρ y hy).const_mul (1 - a)).add (hcont_t_fρ y hy)).const_mul
        (Real.exp a) |>.congr
        fun t _ ↦ by ring)
      (hcont_t_efρ y hy) fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_right (htan (f t y)) (hρ_nn t ht y hy)
  have houter :
      Real.exp a * ((1 - a) * M + ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, f t y * ρ t y) ≤
      ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, Real.exp (f t y) * ρ t y := by
    have hrew :
        Real.exp a * ((1 - a) * M + ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, f t y * ρ t y) =
        ∫ y in (-R)..R, Real.exp a * ((1 - a) * (∫ t in (0 : ℝ)..1, ρ t y) +
          ∫ t in (0 : ℝ)..1, f t y * ρ t y) := by
      dsimp only [M]
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hcont_y_ρ.const_mul (1 - a)) hcont_y_fρ,
        ← intervalIntegral.integral_const_mul]
    rw [hrew]
    exact intervalIntegral.integral_mono_on (by linarith)
      (((hcont_y_ρ.const_mul (1 - a)).add hcont_y_fρ).const_mul (Real.exp a))
      hcont_y_efρ hinner
  have hscaled := mul_le_mul_of_nonneg_left houter (inv_nonneg.mpr hK₀.le)
  have hstep1 : Real.exp a * ((1 - a) * θ + a) ≤
      K₀⁻¹ * ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, Real.exp (f t y) * ρ t y := by
    have heq : K₀⁻¹ * (Real.exp a * ((1 - a) * M +
        ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, f t y * ρ t y)) =
        Real.exp a * ((1 - a) * θ + a) := by
      dsimp only [θ, a]; field_simp [hK₀.ne']
    linarith
  have hstep2 : Real.exp a * ((1 - a) * (1 - θ)) ≤ 1 - θ := by
    calc Real.exp a * ((1 - a) * (1 - θ)) = (Real.exp a * (1 - a)) * (1 - θ) := by ring
      _ ≤ 1 * (1 - θ) := mul_le_mul_of_nonneg_right htan0 (sub_nonneg.mpr hθ1)
      _ = 1 - θ := one_mul _
  have hcomb :
      Real.exp a * ((1 - a) * θ + a) + Real.exp a * ((1 - a) * (1 - θ)) = Real.exp a := by
    ring
  linarith

end SineIntegralsAndJensen

/-! ### 4. Main Exponential Large Deviation Theorem -/

section ExponentialLDT

private lemma cocycle_norm_le_exp {R M : ℝ} {A : ℂ → SL2ℂ}
    (hbound : ∀ z ∈ TransferCocycle.horizontalStrip (2 * R),
      ‖(A z : Mat2ℂ)‖ ≤ Real.exp M)
    (hR : 0 < R) (β : ℝ) (j : ℕ) (x : ℝ) :
    ‖(TransferCocycle.complexIterate β A j (x : ℂ) : Mat2ℂ)‖ ≤
      Real.exp ((j : ℝ) * M) := by
  induction j with
  | zero =>
    simp only [TransferCocycle.complexIterate_zero, Matrix.SpecialLinearGroup.coe_one,
      Nat.cast_zero, zero_mul, Real.exp_zero]
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    have h1 : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (1 : Mat2ℂ) =
        ContinuousLinearMap.id ℂ _ := by
      ext v i; simp
    rw [h1]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [TransferCocycle.complexIterate_succ, Matrix.SpecialLinearGroup.coe_mul]
    have hx_mem :
        (x : ℂ) + (k : ℂ) * (β : ℂ) ∈ TransferCocycle.horizontalStrip (2 * R) := by
      rw [TransferCocycle.mem_horizontalStrip]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.natCast_re,
        Complex.natCast_im, Complex.ofReal_re, mul_zero, zero_mul, add_zero, abs_zero]
      positivity
    calc ‖(A ((x : ℂ) + (k : ℂ) * (β : ℂ)) : Mat2ℂ) *
            (TransferCocycle.complexIterate β A k (x : ℂ) : Mat2ℂ)‖
        ≤ ‖(A ((x : ℂ) + (k : ℂ) * (β : ℂ)) : Mat2ℂ)‖ *
            ‖(TransferCocycle.complexIterate β A k (x : ℂ) : Mat2ℂ)‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ Real.exp M * Real.exp ((k : ℝ) * M) :=
          mul_le_mul (hbound _ hx_mem) ih (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * M) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

private lemma cocycle_log_norm_shift_le {R M : ℝ} {A : ℂ → SL2ℂ}
    (hR : 0 < R)
    (hbound : ∀ z ∈ TransferCocycle.horizontalStrip (2 * R),
      ‖(A z : Mat2ℂ)‖ ≤ Real.exp M)
    (β : ℝ) {n : ℕ} (hn : 0 < n) (j : ℕ) (x : ℝ) :
    (n : ℝ)⁻¹ *
      Real.log ‖(TransferCocycle.complexIterate β A n ((x + (j : ℝ) * β : ℝ) : ℂ) :
        Mat2ℂ)‖ ≤
      (n : ℝ)⁻¹ * Real.log ‖(TransferCocycle.complexIterate β A n (x : ℂ) : Mat2ℂ)‖ +
        2 * (j : ℝ) * M / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcoc1 := TransferCocycle.complexIterate_add β A n j (x : ℂ)
  have hcoc2 := TransferCocycle.complexIterate_add β A j n (x : ℂ)
  rw [Nat.add_comm] at hcoc2
  have hrel : TransferCocycle.complexIterate β A n ((x + (j : ℝ) * β : ℝ) : ℂ) =
      TransferCocycle.complexIterate β A j ((x + (n : ℝ) * β : ℝ) : ℂ) *
        TransferCocycle.complexIterate β A n (x : ℂ) *
        (TransferCocycle.complexIterate β A j (x : ℂ))⁻¹ := by
    have h1 : ((x + (j : ℝ) * β : ℝ) : ℂ) = (x : ℂ) + (j : ℂ) * (β : ℂ) := by
      push_cast; ring
    have h2 : ((x + (n : ℝ) * β : ℝ) : ℂ) = (x : ℂ) + (n : ℂ) * (β : ℂ) := by
      push_cast; ring
    rw [h1, h2]
    have hprod : TransferCocycle.complexIterate β A n ((x : ℂ) + (j : ℂ) * (β : ℂ)) *
          TransferCocycle.complexIterate β A j (x : ℂ) =
        TransferCocycle.complexIterate β A j ((x : ℂ) + (n : ℂ) * (β : ℂ)) *
          TransferCocycle.complexIterate β A n (x : ℂ) := by
      rw [← hcoc1, ← hcoc2]
    exact eq_mul_inv_of_mul_eq hprod
  have hnorm_le :
      ‖(TransferCocycle.complexIterate β A n ((x + (j : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖ ≤
      Real.exp (2 * (j : ℝ) * M) *
        ‖(TransferCocycle.complexIterate β A n (x : ℂ) : Mat2ℂ)‖ := by
    rw [hrel, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    have hinv := Matrix.SpecialLinearGroup.l2_opNorm_coe_inv
      (TransferCocycle.complexIterate β A j (x : ℂ))
    have hb1 := cocycle_norm_le_exp hbound hR β j (x + (n : ℝ) * β)
    have hb2 := cocycle_norm_le_exp hbound hR β j x
    calc ‖((TransferCocycle.complexIterate β A j ((x + (n : ℝ) * β : ℝ) : ℂ) : Mat2ℂ) *
              (TransferCocycle.complexIterate β A n (x : ℂ) : Mat2ℂ)) *
            (((TransferCocycle.complexIterate β A j (x : ℂ))⁻¹ : SL2ℂ) : Mat2ℂ)‖
        ≤ ‖(TransferCocycle.complexIterate β A j
              ((x + (n : ℝ) * β : ℝ) : ℂ) : Mat2ℂ) *
              (TransferCocycle.complexIterate β A n (x : ℂ) : Mat2ℂ)‖ *
            ‖(((TransferCocycle.complexIterate β A j (x : ℂ))⁻¹ : SL2ℂ) : Mat2ℂ)‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(TransferCocycle.complexIterate β A j
              ((x + (n : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖ *
              ‖(TransferCocycle.complexIterate β A n (x : ℂ) : Mat2ℂ)‖) *
            ‖(TransferCocycle.complexIterate β A j (x : ℂ) : Mat2ℂ)‖ := by
          rw [hinv]
          exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (Real.exp ((j : ℝ) * M) *
              ‖(TransferCocycle.complexIterate β A n (x : ℂ) : Mat2ℂ)‖) *
            Real.exp ((j : ℝ) * M) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)) hb2
            (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      _ = Real.exp (2 * (j : ℝ) * M) *
            ‖(TransferCocycle.complexIterate β A n (x : ℂ) : Mat2ℂ)‖ := by
          rw [show (Real.exp ((j : ℝ) * M) *
              ‖(TransferCocycle.complexIterate β A n (x : ℂ) : Mat2ℂ)‖) *
              Real.exp ((j : ℝ) * M) =
            (Real.exp ((j : ℝ) * M) * Real.exp ((j : ℝ) * M)) *
              ‖(TransferCocycle.complexIterate β A n (x : ℂ) : Mat2ℂ)‖ by ring,
            ← Real.exp_add]
          congr 2; ring
  have hpos_lhs : 0 < ‖(TransferCocycle.complexIterate β A n ((x + (j : ℝ) * β : ℝ) : ℂ) :
      Mat2ℂ)‖ :=
    lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
  have hpos_rhs : 0 < ‖(TransferCocycle.complexIterate β A n (x : ℂ) : Mat2ℂ)‖ :=
    lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
  have hlog := Real.log_le_log hpos_lhs hnorm_le
  rw [Real.log_mul (Real.exp_pos _).ne' hpos_rhs.ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
  linarith [show (n : ℝ)⁻¹ * (2 * (j : ℝ) * M +
      Real.log ‖(TransferCocycle.complexIterate β A n (x : ℂ) : Mat2ℂ)‖) =
      (n : ℝ)⁻¹ * Real.log ‖(TransferCocycle.complexIterate β A n (x : ℂ) : Mat2ℂ)‖ +
        2 * (j : ℝ) * M / (n : ℝ) by ring]

private lemma norm_one_sub_cexp_ne_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (θ : ℝ) :
    ‖(1 : ℂ) - (s : ℂ) * Complex.exp (2 * π * I * (θ : ℂ))‖ ≠ 0 := by
  have hsq := norm_one_sub_cexp_sq s θ
  have hpos : 0 < (1 - s) ^ 2 + 4 * s * (Real.sin (π * θ)) ^ 2 := by
    have : 0 < (1 - s) ^ 2 := sq_pos_of_pos (sub_pos.mpr hs1)
    nlinarith [sq_nonneg (Real.sin (π * θ))]
  intro h0
  rw [h0, zero_pow two_ne_zero] at hsq
  linarith

private lemma continuousOn_intervalIntegral_prod {R : ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ F p.1.1 p.1.2 p.2)
      ((Icc 0 1 ×ˢ Icc (-R) R) ×ˢ Icc 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, F p.1 p.2 t)
      (Icc 0 1 ×ˢ Icc (-R) R) := by
  have hcomp : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hunif := hcomp.uniformContinuousOn_of_continuous hF
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (by linarith)
  refine ⟨δ, hδ_pos, fun p' hp' hdist ↦ ?_⟩
  have hi1 : IntervalIntegrable (fun t ↦ F p'.1 p'.2 t) volume 0 1 :=
    ((hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨hp', ht⟩).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t ↦ F p.1 p.2 t) volume 0 1 :=
    ((hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨hp, ht⟩).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hi1 hi2]
  have hle : ‖∫ t in (0 : ℝ)..1, (F p'.1 p'.2 t - F p.1 p.2 t)‖ ≤
      (ε / 2) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have hpd : dist (p', t) (p, t) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
    have := hδ (p', t) ⟨hp', htI⟩ (p, t) ⟨hp, htI⟩ hpd
    rw [dist_eq_norm] at this; exact this.le
  simp only [sub_zero, abs_one, mul_one] at hle; linarith

private lemma abelProfile_ergodic_avg_eq {R M₁ : ℝ} (D : PeriodicSubharmonicStrip R M₁)
    {r : ℝ} (hr_mem : r ∈ Ioo (1 / 2 : ℝ) 1) {a : ℤ → ℂ}
    (hrepr : ∀ x : ℝ, abelProfile D r x =
      (∑' k : ℤ, a k * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ))).re +
        (2 * π)⁻¹ * ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1,
          Real.log ‖(1 : ℂ) - ((r * Real.exp (-2 * π * |y|) : ℝ) : ℂ) *
            Complex.exp (2 * π * I * ((x - t : ℝ) : ℂ))‖ * D.rho t y)
    (β : ℝ) (q : ℕ) (x : ℝ) :
    (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, abelProfile D r (x + (j : ℝ) * β) =
      ((q : ℝ)⁻¹ * ∑ j ∈ Finset.range q,
        (∑' k : ℤ, a k *
          Complex.exp (2 * π * I * (k : ℂ) * ((x + (j : ℝ) * β : ℝ) : ℂ))).re) +
      (2 * π)⁻¹ * ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1,
        ((q : ℝ)⁻¹ * ∑ j ∈ Finset.range q,
          Real.log ‖(1 : ℂ) - ((r * Real.exp (-2 * π * |y|) : ℝ) : ℂ) *
            Complex.exp (2 * π * I * ((x - t + (j : ℝ) * β : ℝ) : ℂ))‖) * D.rho t y := by
  have hR : 0 < R := D.hR
  have hr0 : 0 < r := by linarith [hr_mem.1]
  have hr1 : r < 1 := hr_mem.2
  have hsubR : Icc (-R) R ⊆ Ioo (-(2 * R)) (2 * R) := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hs_lt1 : ∀ y : ℝ, r * Real.exp (-2 * π * |y|) < 1 := fun y ↦
    lt_of_le_of_lt (mul_le_of_le_one_right hr0.le
      (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg y]))) hr1
  simp_rw [hrepr]
  rw [Finset.sum_add_distrib, mul_add]
  congr 1
  have hcont_t : ∀ j : ℕ, ∀ y ∈ Icc (-R) R,
      IntervalIntegrable (fun t : ℝ ↦
        Real.log ‖(1 : ℂ) - ((r * Real.exp (-2 * π * |y|) : ℝ) : ℂ) *
          Complex.exp (2 * π * I * ((x + (j : ℝ) * β - t : ℝ) : ℂ))‖ * D.rho t y)
        volume 0 1 := fun j y hy ↦ by
    have hc1 : Continuous fun t : ℝ ↦
        Real.log ‖(1 : ℂ) - ((r * Real.exp (-2 * π * |y|) : ℝ) : ℂ) *
          Complex.exp (2 * π * I * ((x + (j : ℝ) * β - t : ℝ) : ℂ))‖ :=
      Continuous.log (by fun_prop) fun t ↦
        norm_one_sub_cexp_ne_zero (by positivity) (hs_lt1 y) _
    have hc2 : ContinuousOn (fun t : ℝ ↦ D.rho t y) (Icc 0 1) :=
      D.hcont_rho.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t _ ↦ ⟨trivial, hsubR hy⟩
    exact ((hc1.continuousOn.mul hc2).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hcont_y : ∀ j : ℕ, IntervalIntegrable (fun y : ℝ ↦
      ∫ t in (0 : ℝ)..1,
        Real.log ‖(1 : ℂ) - ((r * Real.exp (-2 * π * |y|) : ℝ) : ℂ) *
          Complex.exp (2 * π * I * ((x + (j : ℝ) * β - t : ℝ) : ℂ))‖ * D.rho t y)
      volume (-R) R := fun j ↦ by
    have hc1 : Continuous fun p : ℝ × ℝ ↦
        Real.log ‖(1 : ℂ) - ((r * Real.exp (-2 * π * |p.1|) : ℝ) : ℂ) *
          Complex.exp (2 * π * I * ((x + (j : ℝ) * β - p.2 : ℝ) : ℂ))‖ :=
      Continuous.log (by fun_prop) fun p ↦
        norm_one_sub_cexp_ne_zero (by positivity) (hs_lt1 p.1) _
    have hc2 : ContinuousOn (fun p : ℝ × ℝ ↦ D.rho p.2 p.1)
        (Icc (-R) R ×ˢ uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact D.hcont_rho.comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun p hp ↦ ⟨trivial, hsubR hp.1⟩
    exact ((continuousOn_intervalIntegral_param (hc1.continuousOn.mul hc2)).mono
      (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (q : ℝ)⁻¹ (2 * π)⁻¹, mul_assoc,
    ← intervalIntegral.integral_finsetSum (fun j _ ↦ hcont_y j),
    ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le (by linarith)] at hy
  rw [← intervalIntegral.integral_finsetSum (fun j _ ↦ hcont_t j y hy),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show x + (j : ℝ) * β - t = x - t + (j : ℝ) * β by ring]

private lemma ldt_exp_integral_bound {R M₁ K₀ : ℝ} (D : PeriodicSubharmonicStrip R M₁)
    (hK₀_pos : 0 < K₀) (hK₀_mass : 35 * M₁ / R ≤ K₀)
    {q : ℕ} (hq : 0 < q) (W : ℝ → ℝ → ℝ)
    (hW_cont : Continuous (fun p : ℝ × ℝ ↦ W p.1 p.2))
    (hW_int : ∀ y ∈ Icc (-R) R, ∀ t : ℝ,
      (∫ x in (0 : ℝ)..1, Real.exp (-(q : ℝ) / 104 * W y (x - t))) ≤
        4 * Real.exp 1 * (q : ℝ) ^ 2) :
    let Lr : ℝ → ℝ := fun x ↦
      (2 * π)⁻¹ * ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, W y (x - t) * D.rho t y
    ContinuousOn Lr (Icc 0 1) ∧
      (∫ x in (0 : ℝ)..1, Real.exp (-(π / (52 * K₀)) * (q : ℝ) * Lr x)) ≤
        (1 + 4 * Real.exp 1) * (q : ℝ) ^ 2 := by
  intro Lr
  have hR : 0 < R := D.hR
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsubR : Icc (-R) R ⊆ Ioo (-(2 * R)) (2 * R) := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hrho_cont_rect :
      ContinuousOn (fun p : ℝ × ℝ ↦ D.rho p.1 p.2) (Icc 0 1 ×ˢ Icc (-R) R) :=
    D.hcont_rho.mono (Set.prod_mono (subset_univ _) hsubR)
  have hLr_cont : ContinuousOn Lr (Icc 0 1) := by
    dsimp only [Lr]
    refine continuousOn_const.mul ?_
    have hjoint : ContinuousOn
        (fun q : (ℝ × ℝ) × ℝ ↦ W q.1.2 (q.1.1 - q.2) * D.rho q.2 q.1.2)
        ((Icc 0 1 ×ˢ Icc (-R) R) ×ˢ Icc 0 1) :=
      (hW_cont.comp ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_fst).sub continuous_snd))).continuousOn.mul <|
        D.hcont_rho.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn
          fun q hq ↦ ⟨trivial, hsubR hq.1.2⟩
    have hinner := continuousOn_intervalIntegral_prod
      (F := fun x y t ↦ W y (x - t) * D.rho t y) hjoint
    have hsub : ContinuousOn
        (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, W p.2 (p.1 - t) * D.rho t p.2)
        (Icc 0 1 ×ˢ uIcc (-R) R) := by rwa [uIcc_of_le (by linarith)]
    exact continuousOn_intervalIntegral_param hsub
  refine ⟨hLr_cont, ?_⟩
  let G : ℝ → ℝ → ℝ → ℝ := fun x y t ↦
    Real.exp (-(q : ℝ) / 104 * W y (x - t)) * D.rho t y
  have hjensen_x : ∀ x : ℝ, Real.exp (-(π / (52 * K₀)) * (q : ℝ) * Lr x) ≤
      1 + K₀⁻¹ * ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, G x y t := fun x ↦ by
    have hexp_eq : -(π / (52 * K₀)) * (q : ℝ) * Lr x =
        K₀⁻¹ * ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1,
          (-(q : ℝ) / 104 * W y (x - t)) * D.rho t y := by
      dsimp only [Lr]
      have hfac :
          -(π / (52 * K₀)) * (q : ℝ) * (2 * π)⁻¹ = K₀⁻¹ * (-(q : ℝ) / 104) := by
        field_simp [Real.pi_ne_zero, hK₀_pos.ne']; ring
      rw [← mul_assoc, hfac, mul_assoc, ← intervalIntegral.integral_const_mul]
      congr 1; refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hexp_eq]
    have hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ -(q : ℝ) / 104 * W p.2 (x - p.1))
        (Icc 0 1 ×ˢ Icc (-R) R) :=
      (continuous_const.mul
        (hW_cont.comp (continuous_snd.prodMk (continuous_const.sub continuous_fst)))).continuousOn
    exact exp_integral_le_of_mass_le (ρ := D.rho)
      (f := fun t y ↦ -(q : ℝ) / 104 * W y (x - t)) hR hK₀_pos hrho_cont_rect hf_cont
      (fun t _ y hy ↦ D.rho_nonneg t (hsubR hy)) ((riesz_mass_le D).trans hK₀_mass)
  have hG_joint : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ G p.1.1 p.1.2 p.2)
      ((Icc 0 1 ×ˢ Icc (-R) R) ×ˢ Icc 0 1) := by
    dsimp only [G]
    exact (Real.continuous_exp.comp (continuous_const.mul (hW_cont.comp
      ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_fst).sub continuous_snd))))).continuousOn.mul <|
      D.hcont_rho.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn
        fun p hp ↦ ⟨trivial, hsubR hp.1.2⟩
  have hG_y_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, G p.1 p.2 t)
      (Icc 0 1 ×ˢ Icc (-R) R) := continuousOn_intervalIntegral_prod (F := G) hG_joint
  have hinner_cont : ContinuousOn
      (fun x : ℝ ↦ ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, G x y t) (Icc 0 1) := by
    have hsub : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, G p.1 p.2 t)
        (Icc 0 1 ×ˢ uIcc (-R) R) := by rwa [uIcc_of_le (by linarith)]
    exact continuousOn_intervalIntegral_param hsub
  have hstep1 : (∫ x in (0 : ℝ)..1, Real.exp (-(π / (52 * K₀)) * (q : ℝ) * Lr x)) ≤
      1 + K₀⁻¹ * ∫ y in (-R)..R, ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G x y t := by
    have h1 : (∫ x in (0 : ℝ)..1, Real.exp (-(π / (52 * K₀)) * (q : ℝ) * Lr x)) ≤
        ∫ x in (0 : ℝ)..1, (1 + K₀⁻¹ * ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, G x y t) :=
      intervalIntegral.integral_mono_on zero_le_one
        (((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hLr_cont)).mono
          (by rw [uIcc_of_le zero_le_one])).intervalIntegrable)
        (((continuousOn_const.add (continuousOn_const.mul hinner_cont)).mono
          (by rw [uIcc_of_le zero_le_one])).intervalIntegrable)
        fun x _ ↦ hjensen_x x
    have hinner_int : IntervalIntegrable
        (fun x : ℝ ↦ ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, G x y t) volume 0 1 :=
      (hinner_cont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    rw [intervalIntegral.integral_add intervalIntegrable_const (hinner_int.const_mul K₀⁻¹),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      intervalIntegral.integral_const_mul,
      ← integral_integral_swap_rect zero_le_one (by linarith : -R ≤ R) hG_y_cont] at h1
    exact h1
  have hswap_inner : ∀ y ∈ Icc (-R) R,
      (∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G x y t) ≤
        (4 * Real.exp 1 * (q : ℝ) ^ 2) * ∫ t in (0 : ℝ)..1, D.rho t y := fun y hy ↦ by
    have hGy_rect : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 y p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
      hG_joint.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
        fun p hp ↦ ⟨⟨hp.1, hy⟩, hp.2⟩
    rw [← integral_integral_swap_rect zero_le_one zero_le_one hGy_rect,
      ← intervalIntegral.integral_const_mul]
    have hG_t_cont : ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..1, G x y t) (Icc 0 1) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ G p.2 y p.1) (Icc 0 1 ×ˢ uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact hGy_rect.comp (continuous_snd.prodMk continuous_fst).continuousOn
          fun p hp ↦ ⟨hp.2, hp.1⟩
      exact continuousOn_intervalIntegral_param h1
    have hrho_t_cont : ContinuousOn (fun t ↦ D.rho t y) (Icc 0 1) :=
      D.hcont_rho.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t _ ↦ ⟨trivial, hsubR hy⟩
    refine intervalIntegral.integral_mono_on zero_le_one
      (hG_t_cont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      ((hrho_t_cont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable.const_mul _)
      fun t _ ↦ ?_
    dsimp only [G]
    rw [intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hW_int y hy t) (D.rho_nonneg t (hsubR hy))
  have hcont_lhs_y :
      ContinuousOn (fun y ↦ ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G x y t)
        (Icc (-R) R) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, G p.2 p.1 t)
        (Icc (-R) R ×ˢ uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hG_y_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun p hp ↦ ⟨hp.2, hp.1⟩
    exact continuousOn_intervalIntegral_param h1
  have hcont_rho_y : ContinuousOn (fun y ↦ ∫ t in (0 : ℝ)..1, D.rho t y) (Icc (-R) R) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ D.rho p.2 p.1) (Icc (-R) R ×ˢ uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact D.hcont_rho.comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun p hp ↦ ⟨trivial, hsubR hp.1⟩
    exact continuousOn_intervalIntegral_param h1
  have houter_le : (∫ y in (-R)..R, ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G x y t) ≤
      (4 * Real.exp 1 * (q : ℝ) ^ 2) * ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, D.rho t y := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith)
      (hcont_lhs_y.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
      ((hcont_rho_y.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable.const_mul _)
      hswap_inner
  have hmass_le : (∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, D.rho t y) ≤ K₀ :=
    (riesz_mass_le D).trans hK₀_mass
  have h2 :
      K₀⁻¹ * (∫ y in (-R)..R, ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G x y t) ≤
      4 * Real.exp 1 * (q : ℝ) ^ 2 := by
    calc K₀⁻¹ * (∫ y in (-R)..R, ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G x y t)
        ≤ K₀⁻¹ * ((4 * Real.exp 1 * (q : ℝ) ^ 2) * K₀) :=
          mul_le_mul_of_nonneg_left
            (houter_le.trans (mul_le_mul_of_nonneg_left hmass_le (by positivity)))
            (inv_nonneg.mpr hK₀_pos.le)
      _ = 4 * Real.exp 1 * (q : ℝ) ^ 2 := by field_simp [hK₀_pos.ne']
  have hq2_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  linarith

/-- **Exponential Large Deviation Theorem** for analytic $1$-periodic $\mathrm{SL}(2, \mathbb{C})$
cocycles: there exist explicit constants $C_1, c_1 > 0$ depending only on $(R, M)$ such that for
every rotation $\beta$ with $|\beta - p/q| \le 2/q^2$ ($\gcd(|p|, q) = 1$), every scale $n > 0$,
and every deviation $\sigma > 0$ with $16 M q / n \le \sigma$,
$$\mathrm{vol}\bigl\{x \in [0, 1] \;\big|\; \frac{1}{n}\log \|A_n(\beta, x)\|
  < L_n(\beta) - \sigma\bigr\} \le C_1 q^2 e^{-c_1 \sigma q}.$$ -/
theorem cocycle_exponential_ldt {R M : ℝ} {A : ℂ → SL2ℂ}
    (hR : 0 < R) (hM : 1 ≤ M) (hA : TransferCocycle.IsAnalyticCocycle (2 * R) A)
    (hbound : ∀ z ∈ TransferCocycle.horizontalStrip (2 * R),
      ‖(A z : Mat2ℂ)‖ ≤ Real.exp M) :
    ∃ C₁ > 0, ∃ c₁ > 0, ∀ (β : ℝ) (n : ℕ), 0 < n →
      ∀ (p : ℤ) (q : ℕ), 0 < q → Nat.Coprime p.natAbs q →
        |β - (p : ℝ) / (q : ℝ)| ≤ 2 / ((q : ℝ) ^ 2) →
        ∀ σ > 0, 16 * M * (q : ℝ) / (n : ℝ) ≤ σ →
          volume.real {x ∈ Icc (0 : ℝ) 1 |
            (n : ℝ)⁻¹ *
              Real.log ‖(TransferCocycle.complexIterate β A n (x : ℂ) : Mat2ℂ)‖ <
              (∫ t in (0 : ℝ)..1,
                (n : ℝ)⁻¹ *
                  Real.log ‖(TransferCocycle.complexIterate β A n (t : ℂ) : Mat2ℂ)‖) -
                σ} ≤
            C₁ * (q : ℝ) ^ 2 * Real.exp (-c₁ * σ * (q : ℝ)) := by
  have hM_pos : 0 < M := by linarith
  set K₀ : ℝ := max 1 (35 * (M + 1) / R)
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK₀_mass : 35 * (M + 1) / R ≤ K₀ := le_max_right _ _
  set lam : ℝ := π / (52 * K₀)
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  set c₁ : ℝ := lam / 2
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  set A₀ : ℝ := 2 * (M + 1) + 6 * (M + 1) / R
  have hA₀_pos : 0 < A₀ := by dsimp only [A₀]; positivity
  set C₁ : ℝ := (1 + 4 * Real.exp 1) * Real.exp (c₁ * (24 * A₀ / R ^ 2 + 60 * M))
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  refine ⟨C₁, hC₁_pos, c₁, hc₁_pos, fun β n hn p q hq hcop hβ σ hσ hqn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let v : ℝ → ℝ := fun x ↦
    (n : ℝ)⁻¹ * Real.log ‖(TransferCocycle.complexIterate β A n (x : ℂ) : Mat2ℂ)‖
  set Lₙ : ℝ := ∫ t in (0 : ℝ)..1, v t
  let E : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | v x < Lₙ - σ}
  have hv_cont : Continuous v := by
    dsimp only [v]
    refine continuous_const.mul (Continuous.log ?_ fun x ↦ ?_)
    · have hd := (TransferCocycle.differentiableOn_complexIterate (α := β) hA n).continuousOn
      exact (hd.comp_continuous Complex.continuous_ofReal fun x ↦ by
        rw [TransferCocycle.mem_horizontalStrip]
        simp only [Complex.ofReal_im, abs_zero]
        positivity).norm
    · exact (lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)).ne'
  have hE_meas : MeasurableSet E :=
    measurableSet_Icc.inter (measurableSet_lt hv_cont.measurable measurable_const)
  have hE_vol_le1 : volume.real E ≤ 1 := by
    have hsub : E ⊆ Icc (0 : ℝ) 1 := fun _ hx ↦ hx.1
    have h1 := measureReal_mono hsub (by simp : volume (Icc (0 : ℝ) 1) ≠ ⊤)
    simpa [Measure.real_def, Real.volume_Icc] using h1
  -- Case 1: σ > M (the bad set is empty)
  by_cases hσM : M < σ
  · have hLn_le : Lₙ ≤ M := by
      have hconst : (∫ _ in (0 : ℝ)..1, M) = M := by simp
      rw [← hconst]
      refine intervalIntegral.integral_mono_on zero_le_one (hv_cont.intervalIntegrable 0 1)
        intervalIntegrable_const fun t _ ↦ ?_
      dsimp only [v]
      have h1 : Real.log ‖(TransferCocycle.complexIterate β A n (t : ℂ) : Mat2ℂ)‖ ≤
          (n : ℝ) * M := by
        have hle := Real.log_le_log
          (lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))
          (cocycle_norm_le_exp hbound hR β n t)
        rwa [Real.log_exp] at hle
      calc (n : ℝ)⁻¹ *
            Real.log ‖(TransferCocycle.complexIterate β A n (t : ℂ) : Mat2ℂ)‖
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * M) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn_pos.le)
        _ = M := by field_simp [hn_pos.ne']
    have hE_empty : E = ∅ := by
      ext x
      simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      have hv_nn : 0 ≤ v x := mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (Real.log_nonneg (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))
      linarith
    change volume.real E ≤ _
    rw [hE_empty, measureReal_empty]; positivity
  push Not at hσM
  -- Case 2: q < 60 or σ * q < 24 * A₀ / R² (absorbed into C₁)
  by_cases hsmall : q < 60 ∨ σ * (q : ℝ) < 24 * A₀ / R ^ 2
  · have hσq_le : σ * (q : ℝ) ≤ 24 * A₀ / R ^ 2 + 60 * M := by
      rcases hsmall with hqlt | hprod
      · have hq60R : (q : ℝ) ≤ 60 := by exact_mod_cast hqlt.le
        have : σ * (q : ℝ) ≤ 60 * M := by nlinarith
        linarith [show 0 ≤ 24 * A₀ / R ^ 2 by positivity]
      · linarith [show 0 ≤ 60 * M by positivity]
    have h1_le : 1 ≤ C₁ * (q : ℝ) ^ 2 * Real.exp (-c₁ * σ * (q : ℝ)) := by
      have hexp_ge : 1 ≤ Real.exp (c₁ * (24 * A₀ / R ^ 2 + 60 * M)) *
          Real.exp (-c₁ * σ * (q : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have hfac : (1 : ℝ) ≤ 1 + 4 * Real.exp 1 := by linarith [Real.exp_pos 1]
      have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      dsimp only [C₁]
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ (1 + 4 * Real.exp 1) * (q : ℝ) ^ 2 *
            (Real.exp (c₁ * (24 * A₀ / R ^ 2 + 60 * M)) *
              Real.exp (-c₁ * σ * (q : ℝ))) := by
            gcongr
        _ = (1 + 4 * Real.exp 1) * Real.exp (c₁ * (24 * A₀ / R ^ 2 + 60 * M)) *
            (q : ℝ) ^ 2 * Real.exp (-c₁ * σ * (q : ℝ)) := by ring
    exact hE_vol_le1.trans h1_le
  push Not at hsmall
  obtain ⟨hq60, hσq_ge⟩ := hsmall
  -- Main case: 60 ≤ q and 24 * A₀ / R² ≤ σ * q
  let D := cocycleSubharmonicData hR hM_pos hA hbound β hn
  set uHat0 : ℝ := ∫ t in (0 : ℝ)..1, D.u t 0
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp zero_lt_two]; linarith [Real.add_one_le_exp (1 : ℝ)]
  have hu_bounds : ∀ t : ℝ, v t ≤ D.u t 0 ∧ D.u t 0 ≤ v t + 1 / (n : ℝ) := fun t ↦ by
    have hb := cocycleSubharmonicData_u_diff_bounds hR hM_pos hA hbound β hn t
    refine ⟨hb.1, hb.2.trans ?_⟩
    gcongr
  have hLn_le_u0 : Lₙ ≤ uHat0 := by
    have hcont_u0 : ContinuousOn (fun t ↦ D.u t 0) (Icc 0 1) :=
      D.hcont_u.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t _ ↦ ⟨trivial, ⟨by linarith, by linarith⟩⟩
    exact intervalIntegral.integral_mono_on zero_le_one (hv_cont.intervalIntegrable 0 1)
      (hcont_u0.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      fun t _ ↦ (hu_bounds t).1
  obtain ⟨r, hr_mem, hr_approx⟩ := exists_abel_approx D (by linarith : 0 < σ / 8)
  have hr0 : 0 < r := by linarith [hr_mem.1]
  have hr1 : r < 1 := hr_mem.2
  have hs_lt1 : ∀ y : ℝ, r * Real.exp (-2 * π * |y|) < 1 := fun y ↦
    lt_of_le_of_lt (mul_le_of_le_one_right hr0.le
      (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg y]))) hr1
  obtain ⟨a, ha0, ha_bound, hrepr⟩ := abelProfile_repr D hr_mem
  let W : ℝ → ℝ → ℝ := fun y θ ↦
    (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q,
      Real.log ‖(1 : ℂ) - ((r * Real.exp (-2 * π * |y|) : ℝ) : ℂ) *
        Complex.exp (2 * π * I * ((θ + (j : ℝ) * β : ℝ) : ℂ))‖
  let Lr : ℝ → ℝ := fun x ↦
    (2 * π)⁻¹ * ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, W y (x - t) * D.rho t y
  let Hq : ℝ → ℝ := fun x ↦
    (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q,
      (∑' k : ℤ, a k *
        Complex.exp (2 * π * I * (k : ℂ) * ((x + (j : ℝ) * β : ℝ) : ℂ))).re
  have havg_abel : ∀ x : ℝ,
      (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, abelProfile D r (x + (j : ℝ) * β) =
        Hq x + Lr x :=
    fun x ↦ abelProfile_ergodic_avg_eq D hr_mem hrepr β q x
  have hLr_lt : ∀ x ∈ E, Lr x < -σ / 2 := fun x hx ↦ by
    have hvx : v x < Lₙ - σ := hx.2
    have habel_diff :
        |(q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, (D.u (x + (j : ℝ) * β) 0 - uHat0) -
          (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q,
            abelProfile D r (x + (j : ℝ) * β)| ≤ σ / 8 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hq_pos.le)]
      calc (q : ℝ)⁻¹ * |∑ j ∈ Finset.range q,
            ((D.u (x + (j : ℝ) * β) 0 - uHat0) - abelProfile D r (x + (j : ℝ) * β))|
          ≤ (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q,
              |(D.u (x + (j : ℝ) * β) 0 - uHat0) - abelProfile D r (x + (j : ℝ) * β)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hq_pos.le)
        _ ≤ (q : ℝ)⁻¹ * ∑ _ ∈ Finset.range q, (σ / 8) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hr_approx _)
              (inv_nonneg.mpr hq_pos.le)
        _ = σ / 8 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hq_pos.ne', one_mul]
    have hHq_le : |Hq x| ≤ σ / 8 := by
      have h1 := ergodic_avg_exp_decay_fourier hR hA₀_pos.le ha0 ha_bound hq hcop hβ x
      have h2 : 3 * A₀ / (R ^ 2 * (q : ℝ)) ≤ σ / 8 := by
        have h3 : 24 * A₀ ≤ σ * (q : ℝ) * R ^ 2 := (div_le_iff₀ (pow_pos hR 2)).mp hσq_ge
        have h4 : 3 * A₀ ≤ (σ / 8) * (R ^ 2 * (q : ℝ)) := by linarith
        exact (div_le_iff₀ (by positivity)).mpr h4
      exact h1.trans h2
    have h4M : 4 * M * (q : ℝ) / (n : ℝ) ≤ σ / 4 := by
      have : 4 * M * (q : ℝ) / (n : ℝ) = (16 * M * (q : ℝ) / (n : ℝ)) / 4 := by ring
      linarith
    have hsplit := havg_abel x
    have habel_le := (abs_le.mp habel_diff).1
    have hHq_ge := (abs_le.mp hHq_le).1
    have hstrict : (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, (D.u (x + (j : ℝ) * β) 0 - uHat0) <
        -σ + 4 * M * (q : ℝ) / (n : ℝ) := by
      have h0 : D.u (x + (0 : ℕ) * β) 0 - uHat0 < -σ + 4 * M * (q : ℝ) / (n : ℝ) := by
        simp only [Nat.cast_zero, zero_mul, add_zero]
        have h1 := (hu_bounds x).2
        have h2 : 1 / (n : ℝ) ≤ 4 * M * (q : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff_of_pos_right hn_pos]; nlinarith
        linarith
      have hall : ∀ j ∈ Finset.range q,
          D.u (x + (j : ℝ) * β) 0 - uHat0 ≤ -σ + 4 * M * (q : ℝ) / (n : ℝ) :=
        fun j hj ↦ by
        have hj_lt : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
        have h1 := (hu_bounds (x + (j : ℝ) * β)).2
        have h2 := cocycle_log_norm_shift_le hR hbound β hn j x
        have h3 :
            2 * (j : ℝ) * M / (n : ℝ) + 1 / (n : ℝ) ≤ 4 * M * (q : ℝ) / (n : ℝ) := by
          rw [← add_div, div_le_div_iff_of_pos_right hn_pos]; nlinarith
        dsimp only [v] at hvx h1 h2; linarith
      have hsum_lt : (∑ j ∈ Finset.range q, (D.u (x + (j : ℝ) * β) 0 - uHat0)) <
          ∑ _ ∈ Finset.range q, (-σ + 4 * M * (q : ℝ) / (n : ℝ)) :=
        Finset.sum_lt_sum hall ⟨0, Finset.mem_range.mpr hq, h0⟩
      calc (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, (D.u (x + (j : ℝ) * β) 0 - uHat0)
          < (q : ℝ)⁻¹ * ∑ _ ∈ Finset.range q, (-σ + 4 * M * (q : ℝ) / (n : ℝ)) :=
            mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hq_pos)
        _ = -σ + 4 * M * (q : ℝ) / (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hq_pos.ne', one_mul]
    linarith
  have hW_cont : Continuous (fun p : ℝ × ℝ ↦ W p.1 p.2) := by
    dsimp only [W]
    refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦ ?_)
    exact Continuous.log (by fun_prop) fun p ↦
      norm_one_sub_cexp_ne_zero (by positivity) (hs_lt1 p.1) _
  have hW_int : ∀ y ∈ Icc (-R) R, ∀ t : ℝ,
      (∫ x in (0 : ℝ)..1, Real.exp (-(q : ℝ) / 104 * W y (x - t))) ≤
        4 * Real.exp 1 * (q : ℝ) ^ 2 := fun y _ t ↦ by
    have hW_eq : ∀ x : ℝ, -(q : ℝ) / 104 * W y (x - t) =
        -(104 : ℝ)⁻¹ * ∑ j ∈ Finset.range q,
          Real.log ‖(1 : ℂ) - ((r * Real.exp (-2 * π * |y|) : ℝ) : ℂ) *
            Complex.exp (2 * π * I * ((x - t + (j : ℝ) * β : ℝ) : ℂ))‖ := fun x ↦ by
      dsimp only [W]
      rw [← mul_assoc]
      congr 1
      field_simp [hq_pos.ne']
    simp_rw [hW_eq]
    exact integral_exp_neg_log_prod_le hq60 hcop hβ (by positivity) (hs_lt1 y) t
  obtain ⟨hLr_cont, hint_exp_le⟩ :=
    ldt_exp_integral_bound D hK₀_pos hK₀_mass hq W hW_cont hW_int
  -- Markov's inequality on E ⊆ Icc 0 1
  have hmarkov : Real.exp (c₁ * σ * (q : ℝ)) * volume.real E ≤
      ∫ x in (0 : ℝ)..1, Real.exp (-(π / (52 * K₀)) * (q : ℝ) * Lr x) := by
    have hF_int : IntegrableOn
        (fun x ↦ Real.exp (-(π / (52 * K₀)) * (q : ℝ) * Lr x)) (Icc (0 : ℝ) 1) volume :=
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hLr_cont)).integrableOn_compact
        isCompact_Icc
    have hE_fin : volume E ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc (0 : ℝ) 1) ≠ ⊤)
        (measure_mono fun _ hx ↦ hx.1)
    have h1 : Real.exp (c₁ * σ * (q : ℝ)) * volume.real E =
        ∫ _ in E, Real.exp (c₁ * σ * (q : ℝ)) ∂volume := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : (∫ _ in E, Real.exp (c₁ * σ * (q : ℝ)) ∂volume) ≤
        ∫ x in E, Real.exp (-(π / (52 * K₀)) * (q : ℝ) * Lr x) ∂volume := by
      refine setIntegral_mono_on (integrableOn_const (hs := hE_fin))
        (hF_int.mono_set fun _ hx ↦ hx.1) hE_meas fun x hx ↦ ?_
      apply Real.exp_le_exp.mpr
      have hlt := hLr_lt x hx
      have hmul : (π / (52 * K₀)) * (q : ℝ) * (σ / 2) ≤
          (π / (52 * K₀)) * (q : ℝ) * (-Lr x) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_pos hlam_pos hq_pos).le
      dsimp only [c₁, lam]
      linarith
    have h3 : (∫ x in E, Real.exp (-(π / (52 * K₀)) * (q : ℝ) * Lr x) ∂volume) ≤
        ∫ x in Icc (0 : ℝ) 1, Real.exp (-(π / (52 * K₀)) * (q : ℝ) * Lr x) ∂volume :=
      setIntegral_mono_set hF_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (Eventually.of_forall fun _ hx ↦ hx.1)
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    linarith
  have hC₁_ge : 1 + 4 * Real.exp 1 ≤ C₁ := by
    dsimp only [C₁]
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (c₁ * (24 * A₀ / R ^ 2 + 60 * M)) :=
      Real.one_le_exp (by positivity)
    exact le_mul_of_one_le_right (by positivity) hexp_ge1
  have hfinal : Real.exp (c₁ * σ * (q : ℝ)) * volume.real E ≤ C₁ * (q : ℝ) ^ 2 :=
    hmarkov.trans (hint_exp_le.trans (mul_le_mul_of_nonneg_right hC₁_ge (sq_nonneg _)))
  have hpos_e : 0 < Real.exp (c₁ * σ * (q : ℝ)) := Real.exp_pos _
  have hdiv : volume.real E ≤ C₁ * (q : ℝ) ^ 2 / Real.exp (c₁ * σ * (q : ℝ)) := by
    rw [le_div_iff₀ hpos_e]; linarith
  calc volume.real E ≤ C₁ * (q : ℝ) ^ 2 / Real.exp (c₁ * σ * (q : ℝ)) := hdiv
    _ = C₁ * (q : ℝ) ^ 2 * Real.exp (-c₁ * σ * (q : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring

end ExponentialLDT

end Dynamics
