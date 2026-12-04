/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Sós–Turán Power-Sum Lower Bounds via Hermite–Cauchy Separation

1. **Modulus-Avoidance Radius on `(1 / 2, 1)`**: for any finite family `β : ι → ℝ` in `[0, 1]`,
   there exists `R ∈ (1 / 2, 1)` avoiding `{β i : i ∈ s}` with
   `∏ i ∈ s, |R - β i| ≥ (1 / 11) ^ |s|`, together with its specialization to `β i = min ‖z i‖ 1`
   for complex families `z : ι → ℂ`.
2. **Sós–Turán Power-Sum Lower Bound**: for any finite family `z : ι → ℂ`, distinguished index
   `i₀ ∈ s`, and integer `K ≥ |s|`, there exists `k ∈ [K, 2K]` such that
   `‖∑ i ∈ s, z i ^ k‖ ≥ (‖z i₀‖ / 50) ^ k`.
3. **Base Case and Cardinality Necessity**: the singleton lower bound at `k = K` for `s = {i₀}`
   and `K ≥ 1`, and a cube-root counterexample at `K = 1`,
   `s = Finset.univ : Finset (Fin 3)` showing that a cardinality upper bound cannot be omitted.

## Main declarations

- `TauCeti.LFunctions.exists_radius_avoiding_prod_ge`: existence of `R ∈ (1 / 2, 1)` avoiding
  `{β i : i ∈ s}` with `∏ i ∈ s, |R - β i| ≥ (1 / 11) ^ s.card`.
- `TauCeti.LFunctions.exists_radius_avoiding_norm_prod_ge`: specialization of modulus avoidance to
  `β i = min ‖z i‖ 1` for `z : ι → ℂ`.
- `TauCeti.LFunctions.sos_turan_power_sum`: Sós–Turán power-sum lower bound
  `(‖z i₀‖ / 50) ^ k ≤ ‖∑ i ∈ s, z i ^ k‖` for some `k ∈ Finset.Icc K (2 * K)` when `s.card ≤ K`.
- `TauCeti.LFunctions.sos_turan_singleton`: singleton base case
  `(‖z i₀‖ / 50) ^ K ≤ ‖∑ i ∈ {i₀}, z i ^ K‖`.
- `TauCeti.LFunctions.not_sos_turan_of_card_gt`: cube-root counterexample at `K = 1` on `Fin 3`
  showing that a cardinality upper bound cannot be omitted.
-/

public noncomputable section

open Complex Metric Polynomial MeasureTheory
open scoped BigOperators Real

namespace TauCeti.LFunctions

/-! ### Section 1: Modulus-Avoidance Radius on `(1 / 2, 1)` -/

private theorem integral_log_abs_sub_eq (β : ℝ) :
    ∫ x in (1 / 2 : ℝ)..1, Real.log |x - β| =
      (1 - β) * Real.log (1 - β) - (1 / 2 - β) * Real.log (1 / 2 - β) - 1 / 2 := by
  simp only [Real.log_abs]
  rw [intervalIntegral.integral_comp_sub_right (fun u ↦ Real.log u) β, integral_log]
  ring

private theorem neg_half_log_eleven_lt_integral_log_abs_sub {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    -(1 / 2 : ℝ) * Real.log 11 < ∫ x in (1 / 2 : ℝ)..1, Real.log |x - β| := by
  rw [integral_log_abs_sub_eq]
  have h4e_lt : 4 * Real.exp 1 < 11 := by linarith [Real.exp_one_lt_d9]
  have hlog_lt : Real.log (4 * Real.exp 1) < Real.log 11 :=
    Real.log_lt_log (by positivity) h4e_lt
  rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at hlog_lt
  have hconst : -(1 / 2 : ℝ) * Real.log 11 < (1 / 2 : ℝ) * Real.log (1 / 4) - 1 / 2 := by
    have hlog14 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by rw [one_div, Real.log_inv]
    linarith
  refine lt_of_lt_of_le hconst ?_
  have hconv := Real.convexOn_mul_log
  by_cases hβ_half : β ≤ 1 / 2
  · let u : ℝ := 1 / 2 - β
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 1 - β = u + 1 / 2 := by dsimp only [u]; ring
    rw [hu1]
    have h1 := hconv.secant_mono (a := 0) (x := 1 / 2) (y := u + 1 / 2)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith))
      (Set.mem_Ici.mpr (by linarith)) (by norm_num) (by linarith) (by linarith)
    have h2 := hconv.secant_mono (a := u + 1 / 2) (x := 0) (y := u)
      (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu0)
      (by linarith) (by linarith) hu0
    simp only [zero_mul, Real.log_zero, sub_zero, zero_sub] at h1 h2
    have hu_half_pos : (0 : ℝ) < u + 1 / 2 := by linarith
    have h2_lhs : -((u + 1 / 2) * Real.log (u + 1 / 2)) / -(u + 1 / 2) =
        (u + 1 / 2) * Real.log (u + 1 / 2) / (u + 1 / 2) := by
      field_simp [hu_half_pos.ne']
    have h2_rhs : (u * Real.log u - (u + 1 / 2) * Real.log (u + 1 / 2)) / (u - (u + 1 / 2)) =
        ((u + 1 / 2) * Real.log (u + 1 / 2) - u * Real.log u) / (1 / 2 : ℝ) := by
      field_simp; ring
    rw [h2_lhs, h2_rhs] at h2
    have hslope := h1.trans h2
    have hval : (1 / 2 : ℝ) * Real.log (1 / 2) ≤
        (u + 1 / 2) * Real.log (u + 1 / 2) - u * Real.log u := by linarith
    have hlog14 : Real.log (1 / 4) ≤ Real.log (1 / 2) := Real.log_le_log (by norm_num) (by norm_num)
    change (1 / 2 : ℝ) * Real.log (1 / 4) - 1 / 2 ≤
      (u + 1 / 2) * Real.log (u + 1 / 2) - u * Real.log u - 1 / 2
    linarith
  · push Not at hβ_half
    let a : ℝ := β - 1 / 2
    let b : ℝ := 1 - β
    have ha0 : 0 < a := by dsimp only [a]; linarith
    have hb0 : 0 ≤ b := by dsimp only [b]; linarith [hβ.2]
    have hlog_neg : -(1 / 2 - β) * Real.log (1 / 2 - β) = a * Real.log a := by
      rw [show (1 / 2 : ℝ) - β = -a by dsimp only [a]; ring, Real.log_neg_eq_log]; ring
    have hrew : (1 - β) * Real.log (1 - β) - (1 / 2 - β) * Real.log (1 / 2 - β) - 1 / 2 =
        b * Real.log b + a * Real.log a - 1 / 2 := by
      dsimp only [b]; linarith [hlog_neg]
    rw [hrew]
    have hj := hconv.2 (Set.mem_Ici.mpr ha0.le) (Set.mem_Ici.mpr hb0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hj
    have hab : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = 1 / 4 := by dsimp only [a, b]; ring
    rw [hab] at hj
    linarith

/-- **Modulus-avoidance radius on `(1 / 2, 1)`**: for any finite index set `s` and real parameters
`β : ι → ℝ` with `β i ∈ [0, 1]` for all `i ∈ s`, there exists `R ∈ (1 / 2, 1)` such that
`R ≠ β i` for every `i ∈ s` and `(1 / 11) ^ s.card ≤ ∏ i ∈ s, |R - β i|`. -/
theorem exists_radius_avoiding_prod_ge {ι : Type*} (s : Finset ι) (β : ι → ℝ)
    (hβ : ∀ i ∈ s, β i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ R ∈ Set.Ioo (1 / 2 : ℝ) 1,
      (∀ i ∈ s, R ≠ β i) ∧ (1 / 11 : ℝ) ^ s.card ≤ ∏ i ∈ s, |R - β i| := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨3 / 4, by norm_num, by simp, by simp⟩
  let f : ℝ → ℝ := fun x ↦ ∑ i ∈ s, Real.log |x - β i|
  have hint_i (i : ι) : IntervalIntegrable (fun x ↦ Real.log |x - β i|) volume (1 / 2 : ℝ) 1 := by
    simp only [Real.log_abs]
    simpa using (intervalIntegral.intervalIntegrable_log'
      (a := 1 / 2 - β i) (b := 1 - β i)).comp_sub_right (β i)
  have hint_f : IntervalIntegrable f volume (1 / 2 : ℝ) 1 :=
    (IntervalIntegrable.sum s fun i _ ↦ hint_i i).congr fun x _ ↦ by simp [f]
  have hsum_int :
      ∑ _i ∈ s, (-(1 / 2 : ℝ) * Real.log 11) < ∫ x in (1 / 2 : ℝ)..1, f x := by
    have hlin : ∫ x in (1 / 2 : ℝ)..1, ∑ i ∈ s, Real.log |x - β i| =
        ∑ i ∈ s, ∫ x in (1 / 2 : ℝ)..1, Real.log |x - β i| := by
      clear hβ hs f hint_f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hint_t : IntervalIntegrable (fun x ↦ ∑ i ∈ t, Real.log |x - β i|)
            volume (1 / 2 : ℝ) 1 :=
          (IntervalIntegrable.sum t fun i _ ↦ hint_i i).congr fun x _ ↦ by simp
        rw [intervalIntegral.integral_add (hint_i a) hint_t, ih]
    dsimp only [f]
    rw [hlin]
    exact Finset.sum_lt_sum_of_nonempty hs fun i hi ↦
      neg_half_log_eleven_lt_integral_log_abs_sub (hβ i hi)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_int
  have hlog11_pos : 0 < Real.log 11 := Real.log_pos (by norm_num)
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  by_contra hcontra
  push Not at hcontra
  let E : Finset ℝ := insert (1 : ℝ) (s.image β)
  have hae : ∀ᵐ x ∂volume.restrict (Set.Ioc (1 / 2 : ℝ) 1),
      f x ≤ (s.card : ℝ) * (-Real.log 11) := by
    have hcompl : {x : ℝ | x ∈ (E : Set ℝ)}ᶜ ∈ ae (volume.restrict (Set.Ioc (1 / 2 : ℝ) 1)) := by
      rw [mem_ae_iff, compl_compl]
      exact le_antisymm
        ((Measure.restrict_apply_le _ _).trans_eq (E.finite_toSet.measure_zero volume))
        (by positivity)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hcompl] with x hx hnx
    have hx1 : x ≠ 1 := fun h1 ↦
      hnx (Finset.mem_coe.mpr (h1 ▸ Finset.mem_insert_self 1 (s.image β)))
    have hx_oo : x ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
    have hx_avoid : ∀ i ∈ s, x ≠ β i := fun i hi heq ↦
      hnx (Finset.mem_coe.mpr
        (heq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem β hi)))
    have hprod_lt : ∏ i ∈ s, |x - β i| < (1 / 11 : ℝ) ^ s.card := hcontra x hx_oo hx_avoid
    have hprod_pos : 0 < ∏ i ∈ s, |x - β i| :=
      Finset.prod_pos fun i hi ↦ abs_pos.mpr (sub_ne_zero.mpr (hx_avoid i hi))
    have hlog_sum : f x = Real.log (∏ i ∈ s, |x - β i|) := by
      dsimp only [f]
      rw [Real.log_prod fun i hi ↦ abs_ne_zero.mpr (sub_ne_zero.mpr (hx_avoid i hi))]
    rw [hlog_sum]
    have hlog_lt := Real.log_lt_log hprod_pos hprod_lt
    rw [Real.log_pow, one_div, Real.log_inv] at hlog_lt
    exact hlog_lt.le
  have hint_le : ∫ x in (1 / 2 : ℝ)..1, f x ≤
      ∫ _x in (1 / 2 : ℝ)..1, (s.card : ℝ) * (-Real.log 11) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    exact integral_mono_ae hint_f.1 (intervalIntegrable_const).1 hae
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  linarith

/-- **Modulus-avoidance radius for complex norms on `(1 / 2, 1)`**: for any finite family
`z : ι → ℂ`, there exists `R ∈ (1 / 2, 1)` avoiding `{‖z i‖ : i ∈ s}` such that
`(1 / 11) ^ s.card ≤ ∏ i ∈ s, |R - min ‖z i‖ 1|`. -/
theorem exists_radius_avoiding_norm_prod_ge {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ∃ R ∈ Set.Ioo (1 / 2 : ℝ) 1,
      (∀ i ∈ s, R ≠ ‖z i‖) ∧ (1 / 11 : ℝ) ^ s.card ≤ ∏ i ∈ s, |R - min ‖z i‖ 1| := by
  obtain ⟨R, hR, havoid, hprod⟩ := exists_radius_avoiding_prod_ge s (fun i ↦ min ‖z i‖ 1)
    fun i _ ↦ ⟨le_min (norm_nonneg _) zero_le_one, min_le_right _ _⟩
  refine ⟨R, hR, fun i hi heq ↦ ?_, hprod⟩
  have hmin : min ‖z i‖ 1 = ‖z i‖ := min_eq_left (heq ▸ hR.2.le)
  exact havoid i hi (by rw [hmin]; exact heq)

/-! ### Section 2: Sós–Turán Power-Sum Lower Bound -/

private def polyWeightedNorm (M : ℕ) (r : ℝ) (f : ℂ[X]) : ℝ :=
  ∑ d ∈ Finset.range (M + 1), ‖f.coeff d‖ * r ^ d

private theorem polyWeightedNorm_nonneg (M : ℕ) {r : ℝ} (hr : 0 ≤ r) (f : ℂ[X]) :
    0 ≤ polyWeightedNorm M r f :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private theorem polyWeightedNorm_C_mul (M : ℕ) (r : ℝ) (c : ℂ) (f : ℂ[X]) :
    polyWeightedNorm M r (C c * f) = ‖c‖ * polyWeightedNorm M r f := by
  simp only [polyWeightedNorm, Polynomial.coeff_C_mul, norm_mul, Finset.mul_sum, mul_assoc]

private theorem polyWeightedNorm_sum_le (M : ℕ) {r : ℝ} (hr : 0 ≤ r) {κ : Type*} (t : Finset κ)
    (g : κ → ℂ[X]) :
    polyWeightedNorm M r (∑ j ∈ t, g j) ≤ ∑ j ∈ t, polyWeightedNorm M r (g j) := by
  simp only [polyWeightedNorm]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hcoeff : (∑ j ∈ t, g j).coeff d = ∑ j ∈ t, (g j).coeff d := by
    change (Polynomial.lcoeff ℂ d) (∑ j ∈ t, g j) = _
    exact map_sum _ _ _
  rw [hcoeff, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (norm_sum_le t fun j ↦ (g j).coeff d) (by positivity)

private theorem polyWeightedNorm_mul_le (f g : ℂ[X]) {a b : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b) :
    polyWeightedNorm (a + b) r (f * g) ≤ polyWeightedNorm a r f * polyWeightedNorm b r g := by
  simp only [polyWeightedNorm]
  rw [Finset.sum_mul_sum]
  have hstep (d : ℕ) : ‖(f * g).coeff d‖ * r ^ d ≤
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        if i + j = d then (‖f.coeff i‖ * r ^ i) * (‖g.coeff j‖ * r ^ j) else 0 := by
    rw [Polynomial.coeff_mul]
    calc ‖∑ x ∈ Finset.antidiagonal d, f.coeff x.1 * g.coeff x.2‖ * r ^ d
        ≤ (∑ x ∈ Finset.antidiagonal d, ‖f.coeff x.1‖ * ‖g.coeff x.2‖) * r ^ d := by
          gcongr
          exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
      _ = ∑ x ∈ Finset.antidiagonal d, (‖f.coeff x.1‖ * r ^ x.1) * (‖g.coeff x.2‖ * r ^ x.2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [← (Finset.mem_antidiagonal.mp hx), pow_add]
          ring
      _ = ∑ x ∈ (Finset.antidiagonal d).filter
            (fun x ↦ x.1 ∈ Finset.range (a + 1) ∧ x.2 ∈ Finset.range (b + 1)),
            (‖f.coeff x.1‖ * r ^ x.1) * (‖g.coeff x.2‖ * r ^ x.2) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs with hx
          · rfl
          · rw [not_and_or, Finset.mem_range, Finset.mem_range, not_lt, not_lt] at hx
            rcases hx with h1 | h2
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < x.1),
                norm_zero, zero_mul, zero_mul]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < x.2),
                norm_zero, zero_mul, mul_zero]
      _ = ∑ x ∈ (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter (fun x ↦ x.1 + x.2 = d),
            (‖f.coeff x.1‖ * r ^ x.1) * (‖g.coeff x.2‖ * r ^ x.2) := by
          congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_product]
          tauto
      _ = _ := by rw [Finset.sum_filter, Finset.sum_product]
  calc ∑ d ∈ Finset.range (a + b + 1), ‖(f * g).coeff d‖ * r ^ d
      ≤ ∑ d ∈ Finset.range (a + b + 1), ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
          if i + j = d then (‖f.coeff i‖ * r ^ i) * (‖g.coeff j‖ * r ^ j) else 0 :=
        Finset.sum_le_sum fun d _ ↦ hstep d
    _ = ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
          ∑ d ∈ Finset.range (a + b + 1),
            if i + j = d then (‖f.coeff i‖ * r ^ i) * (‖g.coeff j‖ * r ^ j) else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        rw [Finset.sum_ite_eq]; split_ifs
        · exact le_rfl
        · positivity

private theorem polyWeightedNorm_prod_sub_le {ι : Type*} (t : Finset ι) (w : ι → ℂ)
    {r : ℝ} (hr : 0 ≤ r) :
    polyWeightedNorm t.card r (∏ i ∈ t, (X - C (w i))) ≤ ∏ i ∈ t, (‖w i‖ + r) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [polyWeightedNorm]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      add_comm s.card 1]
    have hdeg1 : (X - C (w a)).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hdegS : (∏ i ∈ s, (X - C (w i))).natDegree ≤ s.card :=
      (Polynomial.natDegree_prod_le _ _).trans (by simp)
    have hw1 : polyWeightedNorm 1 r (X - C (w a)) ≤ ‖w a‖ + r := by
      simp [polyWeightedNorm, Finset.sum_range_succ, add_comm]
    exact (polyWeightedNorm_mul_le _ _ hr hdeg1 hdegS).trans
      (mul_le_mul hw1 ih (polyWeightedNorm_nonneg _ hr _) (by positivity))

private theorem polyWeightedNorm_prod_one_sub_le {κ : Type*} (t : Finset κ) (c : κ → ℂ)
    {r : ℝ} (hr : 0 ≤ r) :
    polyWeightedNorm t.card r (∏ i ∈ t, (1 - C (c i) * X)) ≤ ∏ i ∈ t, (1 + ‖c i‖ * r) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [polyWeightedNorm]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      add_comm s.card 1]
    have hdeg1 : (1 - C (c a) * X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le (c a) X).trans_eq Polynomial.natDegree_X))
    have hdegS : (∏ i ∈ s, (1 - C (c i) * X)).natDegree ≤ s.card :=
      (Polynomial.natDegree_prod_le _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ (Polynomial.natDegree_sub_le _ _).trans
          (max_le (by simp)
            ((Polynomial.natDegree_C_mul_le (c i) X).trans_eq Polynomial.natDegree_X))).trans
          (by simp)
    have hw1 : polyWeightedNorm 1 r (1 - C (c a) * X) ≤ 1 + ‖c a‖ * r := by
      simp [polyWeightedNorm, Finset.sum_range_succ, Polynomial.coeff_one]
    exact (polyWeightedNorm_mul_le _ _ hr hdeg1 hdegS).trans
      (mul_le_mul hw1 ih (polyWeightedNorm_nonneg _ hr _) (by positivity))

private theorem polyWeightedNorm_eq_of_natDegree_le {M N : ℕ} (hMN : M ≤ N) (r : ℝ)
    {f : ℂ[X]} (hf : f.natDegree ≤ M) :
    polyWeightedNorm N r f = polyWeightedNorm M r f := by
  simp only [polyWeightedNorm]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hMN)) fun d _ hd ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hd
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < d), norm_zero, zero_mul]

private theorem telescoping_prod_one_sub {r : ℕ} (ξ : Fin r → ℂ) (hξ : ∀ t, ξ t ≠ 0)
    (w z : ℂ) :
    (∏ t : Fin r, (1 - z / ξ t)) - (∏ t : Fin r, (1 - w / ξ t)) =
      (w - z) * ∑ t : Fin r,
        ((ξ t)⁻¹ * ∏ j ∈ Finset.Ioi t, (1 - w / ξ j)) *
          (∏ j ∈ Finset.Iio t, (1 - z / ξ j)) := by
  let a : ℕ → ℂ := fun k ↦
    (∏ j ∈ (Finset.univ : Finset (Fin r)).filter (fun j ↦ j.1 < k), (1 - z / ξ j)) *
      (∏ j ∈ (Finset.univ : Finset (Fin r)).filter (fun j ↦ k ≤ j.1), (1 - w / ξ j))
  have ha0 : a 0 = ∏ t : Fin r, (1 - w / ξ t) := by
    simp [a]
  have har : a r = ∏ t : Fin r, (1 - z / ξ t) := by
    have hge : (Finset.univ : Finset (Fin r)).filter (fun j ↦ r ≤ j.1) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; exact j.2
    simp [a, hge]
  have htel : ∑ k ∈ Finset.range r, (a (k + 1) - a k) = a r - a 0 :=
    Finset.sum_range_sub a r
  let term : ℕ → ℂ := fun k ↦
    if hk : k < r then
      ((ξ ⟨k, hk⟩)⁻¹ * ∏ j ∈ Finset.Ioi (⟨k, hk⟩ : Fin r), (1 - w / ξ j)) *
        (∏ j ∈ Finset.Iio (⟨k, hk⟩ : Fin r), (1 - z / ξ j))
    else 0
  have hsum_fin : ∑ t : Fin r,
      ((ξ t)⁻¹ * ∏ j ∈ Finset.Ioi t, (1 - w / ξ j)) *
        (∏ j ∈ Finset.Iio t, (1 - z / ξ j)) = ∑ k ∈ Finset.range r, term k := by
    rw [← Fin.sum_univ_eq_sum_range term r]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [term]
  rw [← ha0, ← har, ← htel, hsum_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k < r := Finset.mem_range.mp hk
  simp only [term, hkr, ↓reduceDIte]
  let t : Fin r := ⟨k, hkr⟩
  have hsplit_le : (Finset.univ : Finset (Fin r)).filter (fun j ↦ k ≤ j.1) =
      insert t (Finset.Ioi t) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_Ioi, Fin.ext_iff, Fin.lt_def, t]; omega
  have hsplit_lt : (Finset.univ : Finset (Fin r)).filter (fun j ↦ j.1 < k + 1) =
      insert t (Finset.Iio t) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_Iio, Fin.ext_iff, Fin.lt_def, t]; omega
  have hlt_eq : (Finset.univ : Finset (Fin r)).filter (fun j ↦ j.1 < k) = Finset.Iio t := by
    ext j; simp [Fin.lt_def, t]
  have hge_eq : (Finset.univ : Finset (Fin r)).filter (fun j ↦ k + 1 ≤ j.1) = Finset.Ioi t := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def, t]
    omega
  have hnot_ioi : t ∉ Finset.Ioi t := by simp
  have hnot_iio : t ∉ Finset.Iio t := by simp
  have hdiff : (1 - z / ξ t) - (1 - w / ξ t) = (w - z) * (ξ t)⁻¹ := by
    field_simp [hξ t]; ring
  dsimp only [a]
  rw [hlt_eq, hsplit_le, hsplit_lt, hge_eq, Finset.prod_insert hnot_ioi,
    Finset.prod_insert hnot_iio]
  calc ((1 - z / ξ t) * ∏ j ∈ Finset.Iio t, (1 - z / ξ j)) * (∏ j ∈ Finset.Ioi t, (1 - w / ξ j)) -
        (∏ j ∈ Finset.Iio t, (1 - z / ξ j)) * ((1 - w / ξ t) * ∏ j ∈ Finset.Ioi t, (1 - w / ξ j))
      = ((1 - z / ξ t) - (1 - w / ξ t)) *
          ((∏ j ∈ Finset.Ioi t, (1 - w / ξ j)) * (∏ j ∈ Finset.Iio t, (1 - z / ξ j))) := by ring
    _ = (w - z) * (((ξ t)⁻¹ * ∏ j ∈ Finset.Ioi t, (1 - w / ξ j)) *
          (∏ j ∈ Finset.Iio t, (1 - z / ξ j))) := by rw [hdiff]; ring

private theorem circleIntegral_inv_change {R : ℝ} (hR : 0 < R) (g : ℂ → ℂ) :
    (∮ ζ in C(0, R), g ζ) = ∮ u in C(0, R⁻¹), u⁻¹ ^ 2 * g u⁻¹ := by
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun θ ↦ circleMap 0 R θ * I * g (circleMap 0 R θ)) (2 * π) (a := 0) (b := 2 * π)
  simp only [sub_zero, sub_self] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hmap : circleMap 0 R (2 * π - θ) = (circleMap 0 R⁻¹ θ)⁻¹ := by
    simp only [circleMap, zero_add, Complex.ofReal_inv, mul_inv, inv_inv, ← Complex.exp_neg]
    congr 1
    rw [show ((2 * π - θ : ℝ) : ℂ) * I = -(↑θ * I) + 2 * π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hmap]
  field_simp [circleMap_ne_center (inv_ne_zero hR.ne')]

private theorem exterior_cauchy_eval {ι : Type*} (sIn : Finset ι) (w : ι → ℂ) (K : ℕ) (hK : 1 ≤ K)
    {R : ℝ} (hR : 0 < R) (hIn : ∀ j ∈ sIn, ‖w j‖ < R) {ξ₀ : ℂ} (hξ₀ : R < ‖ξ₀‖) :
    -((2 * π * I : ℂ)⁻¹ •
      ∮ ζ in C(0, R), ((ζ - ξ₀) * (ζ ^ K * ∏ j ∈ sIn, (ζ - w j)))⁻¹) =
      (ξ₀ ^ K * ∏ j ∈ sIn, (ξ₀ - w j))⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hξ₀_ne : ξ₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ₀; linarith
  rw [circleIntegral_inv_change hR]
  let h : ℂ → ℂ := fun u ↦ (-ξ₀⁻¹) * (u ^ (m + sIn.card) / ∏ j ∈ sIn, (1 - w j * u))
  have hden_ne : ∀ u ∈ Metric.closedBall (0 : ℂ) R⁻¹, (∏ j ∈ sIn, (1 - w j * u)) ≠ 0 := by
    intro u hu
    rw [Finset.prod_ne_zero_iff]
    intro j hj h0
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hlt : ‖w j * u‖ < 1 := by
      rw [norm_mul]
      calc ‖w j‖ * ‖u‖ ≤ ‖w j‖ * R⁻¹ := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
        _ < R * R⁻¹ := mul_lt_mul_of_pos_right (hIn j hj) (inv_pos.mpr hR)
        _ = 1 := mul_inv_cancel₀ hR.ne'
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hdiff : DifferentiableOn ℂ h (Metric.closedBall (0 : ℂ) R⁻¹) := fun u hu ↦ by
    have hp : DifferentiableAt ℂ (fun u ↦ ∏ j ∈ sIn, (1 - w j * u)) u := by fun_prop
    exact ((differentiableAt_const (-ξ₀⁻¹)).mul
      ((differentiableAt_id.pow (m + sIn.card)).div hp (hden_ne u hu))).differentiableWithinAt
  have hcongr : Set.EqOn
      (fun u ↦ u⁻¹ ^ 2 * ((u⁻¹ - ξ₀) * (u⁻¹ ^ (m + 1) * ∏ j ∈ sIn, (u⁻¹ - w j)))⁻¹)
      (fun u ↦ (u - ξ₀⁻¹)⁻¹ • h u) (Metric.sphere (0 : ℂ) R⁻¹) := fun u hu ↦ by
    have hu_cl := Metric.sphere_subset_closedBall hu
    rw [Metric.mem_sphere, dist_zero_right] at hu
    have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; exact (inv_pos.mpr hR).ne' hu.symm
    have hprod_eq : ∏ j ∈ sIn, (u⁻¹ - w j) = u⁻¹ ^ sIn.card * ∏ j ∈ sIn, (1 - w j * u) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by field_simp [hu0]
    have hsub_ne : u - ξ₀⁻¹ ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero.mp h0, norm_inv] at hu
      linarith [inv_strictAnti₀ hR hξ₀]
    simp only [smul_eq_mul, h]
    rw [hprod_eq, pow_add u m sIn.card,
      show u⁻¹ - ξ₀ = (-ξ₀) * u⁻¹ * (u - ξ₀⁻¹) by field_simp [hu0, hξ₀_ne]; ring]
    simp only [inv_pow]
    rw [pow_succ u m]
    field_simp [hu0, hξ₀_ne, hden_ne u hu_cl, hsub_ne]
  rw [circleIntegral.integral_congr (inv_nonneg.mpr hR.le) hcongr]
  have hmem : ξ₀⁻¹ ∈ Metric.ball (0 : ℂ) R⁻¹ := by
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    exact inv_strictAnti₀ hR hξ₀
  have hcl := (hdiff.mono closure_ball_subset_closedBall).diffContOnCl
  rw [hcl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hmem]
  dsimp only [h]
  have hprod_w : ∏ j ∈ sIn, (1 - w j * ξ₀⁻¹) = ξ₀⁻¹ ^ sIn.card * ∏ j ∈ sIn, (ξ₀ - w j) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by field_simp [hξ₀_ne]
  have hden_w : (∏ j ∈ sIn, (ξ₀ - w j)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact fun j hj h0 ↦ by linarith [sub_eq_zero.mp h0 ▸ hIn j hj]
  rw [hprod_w, pow_add]
  simp only [inv_pow]
  rw [pow_succ ξ₀ m]
  field_simp [hξ₀_ne, hden_w]

private theorem sos_turan_normalized {ι : Type*} (s : Finset ι) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (w : ι → ℂ) (hw₀ : w i₀ = 1) (K : ℕ) (hK : s.card ≤ K) :
    ∃ k ∈ Finset.Icc K (2 * K), (1 / 50 : ℝ) ^ k ≤ ‖∑ i ∈ s, w i ^ k‖ := by
  classical
  let n : ℕ := s.card
  have hn1 : 1 ≤ n := Finset.card_pos.mpr ⟨i₀, hi₀⟩
  have hK1 : 1 ≤ K := hn1.trans hK
  obtain ⟨R, hR_mem, hR_ne, hR_prod⟩ := exists_radius_avoiding_norm_prod_ge s w
  obtain ⟨hR_gt, hR_lt⟩ := hR_mem
  have hR0 : 0 < R := by linarith
  let sOut : Finset ι := s.filter (fun i ↦ R < ‖w i‖)
  let sIn : Finset ι := s.filter (fun i ↦ ¬ R < ‖w i‖)
  let r : ℕ := sOut.card
  have hr_pos : 0 < r := Finset.card_pos.mpr
    ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, by rw [hw₀, norm_one]; exact hR_lt⟩⟩
  have hcard_split : r + sIn.card = n :=
    Finset.card_filter_add_card_filter_not (s := s) (p := fun i ↦ R < ‖w i‖)
  have hIn_lt : ∀ j ∈ sIn, ‖w j‖ < R := fun j hj ↦ by
    rcases Finset.mem_filter.mp hj with ⟨hjs, hnot⟩
    exact lt_of_le_of_ne (not_lt.mp hnot) (hR_ne j hjs).symm
  let eOut : sOut ≃ Fin r := sOut.equivFin
  let ξ : Fin r → ℂ := fun t ↦ w (eOut.symm t).1
  have hξ_gt (t : Fin r) : R < ‖ξ t‖ := (Finset.mem_filter.mp (eOut.symm t).2).2
  have hξ_ne (t : Fin r) : ξ t ≠ 0 := fun h0 ↦ by
    have hgt := hξ_gt t; rw [h0, norm_zero] at hgt; linarith
  let B : ℂ[X] := ∏ j ∈ sIn, (X - C (w j))
  let Fpoly : ℂ[X] := ∏ t : Fin r, (1 - C ((ξ t)⁻¹) * X)
  let Pt : Fin r → ℂ[X] := fun t ↦ ∏ j ∈ Finset.Iio t, (1 - C ((ξ j)⁻¹) * X)
  let ct : Fin r → ℂ → ℂ := fun t ζ ↦ (ξ t)⁻¹ * ∏ j ∈ Finset.Ioi t, (1 - ζ / ξ j)
  have hFpoly_eval (ζ : ℂ) : Fpoly.eval ζ = ∏ t : Fin r, (1 - ζ / ξ t) := by
    simp only [Fpoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, div_eq_inv_mul]
  have hPt_eval (t : Fin r) (ζ : ℂ) : (Pt t).eval ζ = ∏ j ∈ Finset.Iio t, (1 - ζ / ξ j) := by
    simp only [Pt, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, div_eq_inv_mul]
  have hFpoly_split (t : Fin r) (ζ : ℂ) :
      Fpoly.eval ζ =
        (1 - ζ / ξ t) * (∏ j ∈ Finset.Iio t, (1 - ζ / ξ j)) *
          (∏ j ∈ Finset.Ioi t, (1 - ζ / ξ j)) := by
    rw [hFpoly_eval]
    have huniv : (Finset.univ : Finset (Fin r)) = insert t (Finset.Iio t ∪ Finset.Ioi t) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio,
        Finset.mem_Ioi, true_iff]
      rcases lt_trichotomy j t with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hnot_mem : t ∉ Finset.Iio t ∪ Finset.Ioi t := by simp
    have hdisj : Disjoint (Finset.Iio t) (Finset.Ioi t) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
    rw [huniv, Finset.prod_insert hnot_mem, Finset.prod_union hdisj]
    ring
  have hFpoly_ne_on_sphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, Fpoly.eval ζ ≠ 0 := by
    intro ζ hζ
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    rw [hFpoly_eval, Finset.prod_ne_zero_iff]
    intro t _ h0
    have h1 : ‖ζ / ξ t‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_div, hζ, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (hξ_ne t))] at h1
    linarith [hξ_gt t]
  have hB_ne_on_sphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, B.eval ζ ≠ 0 := by
    intro ζ hζ
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    simp only [B, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Finset.prod_ne_zero_iff]
    intro j hj h0
    have h1 : ‖ζ‖ = ‖w j‖ := congr_arg norm (sub_eq_zero.mp h0)
    rw [hζ] at h1
    linarith [hIn_lt j hj]
  have hden_ne_on_sphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
      ζ ^ K * B.eval ζ * Fpoly.eval ζ ≠ 0 := fun ζ hζ ↦
    mul_ne_zero (mul_ne_zero (pow_ne_zero K (fun h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hζ; linarith))
      (hB_ne_on_sphere ζ hζ)) (hFpoly_ne_on_sphere ζ hζ)
  let α : Fin r → ℂ := fun t ↦
    (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, R), ct t ζ / (ζ ^ K * B.eval ζ * Fpoly.eval ζ)
  let Q : ℂ[X] := ∑ t : Fin r, C (α t) * Pt t
  let P : ℂ[X] := X ^ K * (B * Q)
  have hcont_poly (G : ℂ[X]) : Continuous (fun ζ ↦ G.eval ζ) := by
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  have hcont_t (t : Fin r) : ContinuousOn
      (fun ζ ↦ ct t ζ / (ζ ^ K * B.eval ζ * Fpoly.eval ζ)) (Metric.sphere (0 : ℂ) R) := by
    refine ContinuousOn.div (by fun_prop)
      ((((continuous_id.pow K).mul (hcont_poly B)).mul (hcont_poly Fpoly)).continuousOn)
      fun ζ hζ ↦ hden_ne_on_sphere ζ hζ
  have hP_sIn (j : ι) (hj : j ∈ sIn) : P.eval (w j) = 0 := by
    have hBj : B.eval (w j) = 0 := by
      simp only [B, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero hj (sub_self (w j))
    simp [P, hBj]
  have hP_sOut (i : ι) (hi : i ∈ sOut) : P.eval (w i) = 1 := by
    let t₀ : Fin r := eOut ⟨i, hi⟩
    have hξt₀ : ξ t₀ = w i := by
      dsimp only [ξ, t₀]
      rw [Equiv.symm_apply_apply]
    have hF_zero : Fpoly.eval (w i) = 0 := by
      rw [hFpoly_eval]
      exact Finset.prod_eq_zero (Finset.mem_univ t₀)
        (by rw [hξt₀, div_self (hξt₀ ▸ hξ_ne t₀), sub_self])
    have hint_t : ∀ t ∈ (Finset.univ : Finset (Fin r)),
        CircleIntegrable
          (fun ζ ↦ (ct t ζ / (ζ ^ K * B.eval ζ * Fpoly.eval ζ)) * (Pt t).eval (w i)) 0 R :=
      fun t _ ↦ ContinuousOn.circleIntegrable hR0.le ((hcont_t t).mul continuousOn_const)
    have hQ_eval : Q.eval (w i) =
        -((2 * π * I : ℂ)⁻¹ •
          ∮ ζ in C(0, R), ((ζ - w i) * (ζ ^ K * ∏ j ∈ sIn, (ζ - w j)))⁻¹) := by
      have hevQ : Q.eval (w i) = ∑ t : Fin r, α t * (Pt t).eval (w i) := by
        change (Polynomial.evalRingHom (w i)) Q = _
        simp only [Q, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      rw [hevQ, show ∑ t : Fin r, α t * (Pt t).eval (w i) =
          (2 * π * I : ℂ)⁻¹ •
            ∮ ζ in C(0, R),
              ∑ t : Fin r, (ct t ζ / (ζ ^ K * B.eval ζ * Fpoly.eval ζ)) * (Pt t).eval (w i) by
          rw [circleIntegral.integral_fun_sum hint_t, Finset.smul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hmc :
              (∮ ζ in C(0, R),
                (ct t ζ / (ζ ^ K * B.eval ζ * Fpoly.eval ζ)) * (Pt t).eval (w i)) =
              (∮ ζ in C(0, R),
                ct t ζ / (ζ ^ K * B.eval ζ * Fpoly.eval ζ)) * (Pt t).eval (w i) := by
            rw [show (fun ζ ↦ (ct t ζ / (ζ ^ K * B.eval ζ * Fpoly.eval ζ)) * (Pt t).eval (w i)) =
                (fun ζ ↦ (ct t ζ / (ζ ^ K * B.eval ζ * Fpoly.eval ζ)) • (Pt t).eval (w i)) by
                  funext ζ; rw [smul_eq_mul],
              circleIntegral.integral_smul_const, smul_eq_mul]
          simp only [α, hmc, smul_eq_mul]; ring]
      rw [← smul_neg]
      congr 1
      dsimp only [circleIntegral]
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      let ζ : ℂ := circleMap 0 R θ
      have hζ : ζ ∈ Metric.sphere (0 : ℂ) R := circleMap_mem_sphere 0 hR0.le θ
      have hζ_ne : ζ - w i ≠ 0 := fun h0 ↦ by
        rw [Metric.mem_sphere, dist_zero_right, sub_eq_zero.mp h0] at hζ
        linarith [(Finset.mem_filter.mp hi).2]
      have htel := telescoping_prod_one_sub ξ hξ_ne ζ (w i)
      rw [← hFpoly_eval ζ, ← hFpoly_eval (w i), hF_zero, zero_sub] at htel
      have hsum_eq : ∑ t : Fin r, ct t ζ * (Pt t).eval (w i) = (-Fpoly.eval ζ) / (ζ - w i) := by
        rw [eq_div_iff hζ_ne, mul_comm]
        simpa only [hPt_eval] using htel.symm
      have hBev : B.eval ζ = ∏ j ∈ sIn, (ζ - w j) := by
        simp only [B, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
      have hval :
          ∑ t : Fin r, (ct t ζ / (ζ ^ K * B.eval ζ * Fpoly.eval ζ)) * (Pt t).eval (w i) =
            -((ζ - w i) * (ζ ^ K * ∏ j ∈ sIn, (ζ - w j)))⁻¹ := by
        calc ∑ t : Fin r, (ct t ζ / (ζ ^ K * B.eval ζ * Fpoly.eval ζ)) * (Pt t).eval (w i)
            = (∑ t : Fin r, ct t ζ * (Pt t).eval (w i)) / (ζ ^ K * B.eval ζ * Fpoly.eval ζ) := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl fun t _ ↦ by ring
          _ = ((-Fpoly.eval ζ) / (ζ - w i)) / (ζ ^ K * B.eval ζ * Fpoly.eval ζ) := by rw [hsum_eq]
          _ = -((ζ - w i) * (ζ ^ K * ∏ j ∈ sIn, (ζ - w j)))⁻¹ := by
                rw [hBev]
                have hF0 := hFpoly_ne_on_sphere ζ hζ
                have hB0 : (∏ j ∈ sIn, (ζ - w j)) ≠ 0 := hBev ▸ hB_ne_on_sphere ζ hζ
                have hζ0 : ζ ^ K ≠ 0 := pow_ne_zero K fun h0 ↦ by
                  rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hζ; linarith
                field_simp [hζ_ne, hF0, hB0, hζ0]
      change deriv (circleMap 0 R) θ •
          ∑ t : Fin r, (ct t ζ / (ζ ^ K * B.eval ζ * Fpoly.eval ζ)) * (Pt t).eval (w i) =
        -(deriv (circleMap 0 R) θ • ((ζ - w i) * (ζ ^ K * ∏ j ∈ sIn, (ζ - w j)))⁻¹)
      rw [hval, smul_neg]
    have hBev_wi : B.eval (w i) = ∏ j ∈ sIn, (w i - w j) := by
      simp only [B, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hwi_gt : R < ‖w i‖ := (Finset.mem_filter.mp hi).2
    have hCauchy := exterior_cauchy_eval sIn w K hK1 hR0 hIn_lt hwi_gt
    simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hQ_eval, hCauchy,
      hBev_wi]
    rw [← mul_assoc]
    refine mul_inv_cancel₀ ?_
    refine mul_ne_zero (pow_ne_zero K fun h0 ↦ by rw [h0, norm_zero] at hwi_gt; linarith) ?_
    rw [Finset.prod_ne_zero_iff]
    exact fun j hj h0 ↦ by linarith [sub_eq_zero.mp h0 ▸ hIn_lt j hj]
  have hdegB : B.natDegree ≤ sIn.card := (Polynomial.natDegree_prod_le _ _).trans (by simp)
  have hdegPt_card (t : Fin r) : (Pt t).natDegree ≤ (Finset.Iio t).card :=
    (Polynomial.natDegree_prod_le _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp)
          ((Polynomial.natDegree_C_mul_le (ξ j)⁻¹ X).trans_eq Polynomial.natDegree_X))).trans <| by
        simp only [Finset.sum_const, smul_eq_mul, mul_one, le_rfl]
  have hdegPt (t : Fin r) : (Pt t).natDegree ≤ r - 1 :=
    (hdegPt_card t).trans (by rw [Fin.card_Iio]; omega)
  have hdegQ : Q.natDegree ≤ r - 1 := (Polynomial.natDegree_sum_le _ _).trans <| by
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun t _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans (hdegPt t)⟩
  have hdegBQ : (B * Q).natDegree ≤ n - 1 := Polynomial.natDegree_mul_le.trans (by omega)
  have hP_eval_sum (x : ℂ) : P.eval x = ∑ k ∈ Finset.Icc K (2 * K), P.coeff k * x ^ k := by
    rw [show P = X ^ K * (B * Q) by rfl, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_eq_sum_range' (show (B * Q).natDegree < n by omega),
      Finset.mul_sum]
    have hsplit : Finset.Icc K (2 * K) =
        Finset.Icc K (K + n - 1) ∪ Finset.Icc (K + n) (2 * K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc K (K + n - 1)) (Finset.Icc (K + n) (2 * K)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ k ∈ Finset.Icc (K + n) (2 * K), (X ^ K * (B * Q)).coeff k * x ^ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show K ≤ k by omega)
        rw [add_comm K d, Polynomial.coeff_X_pow_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (B * Q).natDegree < d),
          zero_mul]
    rw [hzero, add_zero]
    exact Finset.sum_bij (fun d _ ↦ d + K)
      (fun d hd ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hd; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - K, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
        by rw [Finset.mem_Icc] at hk; omega⟩)
      (fun d _ ↦ by rw [Polynomial.coeff_X_pow_mul, pow_add]; ring)
  have hsum_id : ∑ k ∈ Finset.Icc K (2 * K), P.coeff k * (∑ i ∈ s, w i ^ k) = (r : ℂ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ (hP_eval_sum (w i)).symm,
      ← Finset.sum_filter_add_sum_filter_not s (fun i ↦ R < ‖w i‖) (fun i ↦ P.eval (w i))]
    change (∑ i ∈ sOut, P.eval (w i)) + (∑ j ∈ sIn, P.eval (w j)) = (r : ℂ)
    rw [Finset.sum_congr rfl fun i hi ↦ hP_sOut i hi, Finset.sum_eq_zero hP_sIn]
    simp [r]
  let r₀ : ℝ := 1 / 50
  have hr₀ : 0 ≤ r₀ := by norm_num
  have hB_l1 : polyWeightedNorm sIn.card r₀ B ≤ ∏ j ∈ sIn, (‖w j‖ + r₀) :=
    polyWeightedNorm_prod_sub_le sIn w hr₀
  let Cprod : ℝ := (∏ j ∈ sIn, (R - ‖w j‖)⁻¹) * (∏ j : Fin r, (‖ξ j‖ + r₀) / (‖ξ j‖ - R))
  have hQ_l1 : polyWeightedNorm (r - 1) r₀ Q ≤ (r : ℝ) * (R⁻¹ ^ K * Cprod) := by
    calc polyWeightedNorm (r - 1) r₀ Q
        ≤ ∑ t : Fin r, polyWeightedNorm (r - 1) r₀ (C (α t) * Pt t) :=
          polyWeightedNorm_sum_le (r - 1) hr₀ Finset.univ _
      _ = ∑ t : Fin r, ‖α t‖ * polyWeightedNorm (r - 1) r₀ (Pt t) :=
          Finset.sum_congr rfl fun t _ ↦ polyWeightedNorm_C_mul (r - 1) r₀ _ _
      _ ≤ ∑ _t : Fin r, R⁻¹ ^ K * Cprod := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hPt_l1 : polyWeightedNorm (r - 1) r₀ (Pt t) ≤
              ∏ j ∈ Finset.Iio t, (1 + ‖(ξ j)⁻¹‖ * r₀) := by
            have hle_card : (Finset.Iio t).card ≤ r - 1 := by
              rw [Fin.card_Iio]; omega
            rw [polyWeightedNorm_eq_of_natDegree_le hle_card r₀ (hdegPt_card t)]
            exact polyWeightedNorm_prod_one_sub_le (Finset.Iio t) (fun j ↦ (ξ j)⁻¹) hr₀
          let den_t : ℝ :=
            R ^ K * (∏ j ∈ sIn, (R - ‖w j‖)) *
              ((1 - R / ‖ξ t‖) * ∏ j ∈ Finset.Iio t, (1 - R / ‖ξ j‖))
          have hden_t_pos : 0 < den_t := by
            have h1 : 0 < ∏ j ∈ sIn, (R - ‖w j‖) :=
              Finset.prod_pos fun j hj ↦ sub_pos.mpr (hIn_lt j hj)
            have h2 : 0 < 1 - R / ‖ξ t‖ := by
              rw [sub_pos, div_lt_one (lt_trans hR0 (hξ_gt t))]; exact hξ_gt t
            have h3 : 0 < ∏ j ∈ Finset.Iio t, (1 - R / ‖ξ j‖) :=
              Finset.prod_pos fun j _ ↦ by
                rw [sub_pos, div_lt_one (lt_trans hR0 (hξ_gt j))]; exact hξ_gt j
            positivity
          have hnorm_on : ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
              ‖ct t ζ / (ζ ^ K * B.eval ζ * Fpoly.eval ζ)‖ ≤ ‖ξ t‖⁻¹ / den_t := by
            intro ζ hζ
            have hζ_norm : ‖ζ‖ = R := by rwa [Metric.mem_sphere, dist_zero_right] at hζ
            have hF_split := hFpoly_split t ζ
            have hioi_ne : (∏ j ∈ Finset.Ioi t, (1 - ζ / ξ j)) ≠ 0 := by
              rw [Finset.prod_ne_zero_iff]
              intro j _ h0
              have h1 : ‖ζ / ξ j‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
              rw [norm_div, hζ_norm, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (hξ_ne j))] at h1
              linarith [hξ_gt j]
            have hcancel :
                ct t ζ / (ζ ^ K * B.eval ζ * Fpoly.eval ζ) =
                  (ξ t)⁻¹ / (ζ ^ K * B.eval ζ *
                    ((1 - ζ / ξ t) * ∏ j ∈ Finset.Iio t, (1 - ζ / ξ j))) := by
              dsimp only [ct]
              rw [hF_split]
              have hden0 := hden_ne_on_sphere ζ hζ
              rw [hF_split] at hden0
              field_simp [hioi_ne, hden0]
            rw [hcancel, norm_div, norm_inv]
            refine div_le_div_of_nonneg_left (by positivity) hden_t_pos ?_
            rw [norm_mul, norm_mul, norm_pow, hζ_norm]
            have hB_ge : ∏ j ∈ sIn, (R - ‖w j‖) ≤ ‖B.eval ζ‖ := by
              simp only [B, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C, norm_prod]
              refine Finset.prod_le_prod₀ (fun j hj ↦ sub_nonneg.mpr (hIn_lt j hj).le) fun j _ ↦ ?_
              calc R - ‖w j‖ = ‖ζ‖ - ‖w j‖ := by rw [hζ_norm]
                _ ≤ ‖ζ - w j‖ := norm_sub_norm_le ζ (w j)
            have ht_ge : 1 - R / ‖ξ t‖ ≤ ‖1 - ζ / ξ t‖ := by
              calc 1 - R / ‖ξ t‖ = ‖(1 : ℂ)‖ - ‖ζ / ξ t‖ := by rw [norm_one, norm_div, hζ_norm]
                _ ≤ ‖1 - ζ / ξ t‖ := norm_sub_norm_le 1 (ζ / ξ t)
            have hiio_ge :
                ∏ j ∈ Finset.Iio t, (1 - R / ‖ξ j‖) ≤ ‖∏ j ∈ Finset.Iio t, (1 - ζ / ξ j)‖ := by
              rw [norm_prod]
              refine Finset.prod_le_prod₀ (fun j _ ↦ by
                rw [sub_nonneg, div_le_one (lt_trans hR0 (hξ_gt j))]
                exact (hξ_gt j).le) fun j _ ↦ ?_
              calc 1 - R / ‖ξ j‖ = ‖(1 : ℂ)‖ - ‖ζ / ξ j‖ := by rw [norm_one, norm_div, hζ_norm]
                _ ≤ ‖1 - ζ / ξ j‖ := norm_sub_norm_le 1 (ζ / ξ j)
            have hB_nonneg : 0 ≤ ∏ j ∈ sIn, (R - ‖w j‖) :=
              Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hIn_lt j hj).le
            have ht_nonneg : 0 ≤ 1 - R / ‖ξ t‖ := by
              rw [sub_nonneg, div_le_one (lt_trans hR0 (hξ_gt t))]; exact (hξ_gt t).le
            have hiio_nonneg : 0 ≤ ∏ j ∈ Finset.Iio t, (1 - R / ‖ξ j‖) :=
              Finset.prod_nonneg fun j _ ↦ by
                rw [sub_nonneg, div_le_one (lt_trans hR0 (hξ_gt j))]; exact (hξ_gt j).le
            rw [norm_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hB_ge (by positivity))
              (mul_le_mul ht_ge hiio_ge hiio_nonneg (norm_nonneg _))
              (mul_nonneg ht_nonneg hiio_nonneg) (by positivity)
          have hα_le : ‖α t‖ ≤ R * (‖ξ t‖⁻¹ / den_t) :=
            circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR0.le hnorm_on
          have ht_term :
              R * ‖ξ t‖⁻¹ / (1 - R / ‖ξ t‖) ≤ (‖ξ t‖ + r₀) / (‖ξ t‖ - R) := by
            have hξpos : 0 < ‖ξ t‖ := lt_trans hR0 (hξ_gt t)
            have hdiff_pos : 0 < ‖ξ t‖ - R := sub_pos.mpr (hξ_gt t)
            have h1_pos : 0 < 1 - R / ‖ξ t‖ := by
              rw [sub_pos, div_lt_one hξpos]; exact hξ_gt t
            rw [div_le_div_iff₀ h1_pos hdiff_pos]
            have h1 : 1 - R / ‖ξ t‖ = (‖ξ t‖ - R) / ‖ξ t‖ := by field_simp [hξpos.ne']
            rw [h1]
            have h2 : R * ‖ξ t‖⁻¹ * (‖ξ t‖ - R) = (‖ξ t‖ - R) * (R / ‖ξ t‖) := by ring
            have h3 : (‖ξ t‖ + r₀) * ((‖ξ t‖ - R) / ‖ξ t‖) =
                (‖ξ t‖ - R) * ((‖ξ t‖ + r₀) / ‖ξ t‖) := by ring
            rw [h2, h3]
            refine mul_le_mul_of_nonneg_left ?_ hdiff_pos.le
            rw [div_le_div_iff₀ hξpos hξpos]
            nlinarith [hξ_gt t]
          have hiio_prod_le :
              (∏ j ∈ Finset.Iio t, (1 + ‖(ξ j)⁻¹‖ * r₀)) /
                (∏ j ∈ Finset.Iio t, (1 - R / ‖ξ j‖)) =
              ∏ j ∈ Finset.Iio t, (‖ξ j‖ + r₀) / (‖ξ j‖ - R) := by
            rw [← Finset.prod_div_distrib]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hξpos : 0 < ‖ξ j‖ := lt_trans hR0 (hξ_gt j)
            have hdiff_ne : ‖ξ j‖ - R ≠ 0 := (sub_pos.mpr (hξ_gt j)).ne'
            rw [norm_inv]
            field_simp [hξpos.ne', hdiff_ne]
          have hioi_prod_ge :
              1 ≤ ∏ j ∈ Finset.Ioi t, (‖ξ j‖ + r₀) / (‖ξ j‖ - R) := by
            refine Finset.prod_induction _ (fun x ↦ 1 ≤ x)
              (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun j _ ↦ ?_
            have hdiff_pos : 0 < ‖ξ j‖ - R := sub_pos.mpr (hξ_gt j)
            rw [← div_self hdiff_pos.ne', div_le_div_iff₀ hdiff_pos hdiff_pos]
            nlinarith
          have hfull_ξ :
              ((‖ξ t‖ + r₀) / (‖ξ t‖ - R)) *
                (∏ j ∈ Finset.Iio t, (‖ξ j‖ + r₀) / (‖ξ j‖ - R)) ≤
              ∏ j : Fin r, (‖ξ j‖ + r₀) / (‖ξ j‖ - R) := by
            have huniv :
                (Finset.univ : Finset (Fin r)) = insert t (Finset.Iio t ∪ Finset.Ioi t) := by
              ext j
              simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio,
                Finset.mem_Ioi, true_iff]
              rcases lt_trichotomy j t with hlt | rfl | hgt
              · exact Or.inr (Or.inl hlt)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hgt)
            have hnot_mem : t ∉ Finset.Iio t ∪ Finset.Ioi t := by simp
            have hdisj : Disjoint (Finset.Iio t) (Finset.Ioi t) :=
              Finset.disjoint_left.mpr fun _ h1 h2 ↦
                lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
            rw [huniv, Finset.prod_insert hnot_mem, Finset.prod_union hdisj]
            have hnonneg : 0 ≤ ((‖ξ t‖ + r₀) / (‖ξ t‖ - R)) *
                ∏ j ∈ Finset.Iio t, (‖ξ j‖ + r₀) / (‖ξ j‖ - R) := by
              refine mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr (hξ_gt t).le)) ?_
              exact Finset.prod_nonneg fun j _ ↦
                div_nonneg (by positivity) (sub_nonneg.mpr (hξ_gt j).le)
            calc ((‖ξ t‖ + r₀) / (‖ξ t‖ - R)) *
                  ∏ j ∈ Finset.Iio t, (‖ξ j‖ + r₀) / (‖ξ j‖ - R)
                = (((‖ξ t‖ + r₀) / (‖ξ t‖ - R)) *
                    ∏ j ∈ Finset.Iio t, (‖ξ j‖ + r₀) / (‖ξ j‖ - R)) * 1 := (mul_one _).symm
              _ ≤ (((‖ξ t‖ + r₀) / (‖ξ t‖ - R)) *
                    ∏ j ∈ Finset.Iio t, (‖ξ j‖ + r₀) / (‖ξ j‖ - R)) *
                    ∏ j ∈ Finset.Ioi t, (‖ξ j‖ + r₀) / (‖ξ j‖ - R) :=
                  mul_le_mul_of_nonneg_left hioi_prod_ge hnonneg
              _ = _ := by ring
          calc ‖α t‖ * polyWeightedNorm (r - 1) r₀ (Pt t)
              ≤ (R * (‖ξ t‖⁻¹ / den_t)) * ∏ j ∈ Finset.Iio t, (1 + ‖(ξ j)⁻¹‖ * r₀) :=
                mul_le_mul hα_le hPt_l1 (polyWeightedNorm_nonneg _ hr₀ _) (by positivity)
            _ = R⁻¹ ^ K * (∏ j ∈ sIn, (R - ‖w j‖)⁻¹) *
                  ((R * ‖ξ t‖⁻¹ / (1 - R / ‖ξ t‖)) *
                    ((∏ j ∈ Finset.Iio t, (1 + ‖(ξ j)⁻¹‖ * r₀)) /
                      (∏ j ∈ Finset.Iio t, (1 - R / ‖ξ j‖)))) := by
                simp only [den_t, div_eq_mul_inv, mul_inv, inv_pow, Finset.prod_inv_distrib]
                ring
            _ ≤ R⁻¹ ^ K * Cprod := by
                dsimp only [Cprod]
                rw [hiio_prod_le, mul_assoc (R⁻¹ ^ K)]
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
                  (Finset.prod_nonneg fun j hj ↦ inv_nonneg.mpr (sub_nonneg.mpr (hIn_lt j hj).le)))
                  (by positivity)
                exact (mul_le_mul_of_nonneg_right ht_term
                  (Finset.prod_nonneg fun j _ ↦
                    div_nonneg (by positivity) (sub_nonneg.mpr (hξ_gt j).le))).trans hfull_ξ
      _ = (r : ℝ) * (R⁻¹ ^ K * Cprod) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hξ_prod_eq :
      ∏ j : Fin r, (‖ξ j‖ + r₀) / (‖ξ j‖ - R) = ∏ i ∈ sOut, (‖w i‖ + r₀) / (‖w i‖ - R) := by
    exact Finset.prod_bij (fun (j : Fin r) _ ↦ (eOut.symm j).1)
      (fun j _ ↦ (eOut.symm j).2)
      (fun j₁ _ j₂ _ h ↦ eOut.symm.injective (Subtype.ext h))
      (fun i hi ↦ ⟨eOut ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ ↦ rfl)
  have hP_l1 : ∑ k ∈ Finset.Icc K (2 * K), ‖P.coeff k‖ * r₀ ^ k < (r : ℝ) := by
    have hshift : ∑ k ∈ Finset.Icc K (2 * K), ‖P.coeff k‖ * r₀ ^ k =
        r₀ ^ K * polyWeightedNorm (n - 1) r₀ (B * Q) := by
      have hsplit : Finset.Icc K (2 * K) =
          Finset.Icc K (K + n - 1) ∪ Finset.Icc (K + n) (2 * K) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc K (K + n - 1)) (Finset.Icc (K + n) (2 * K)) :=
        Finset.disjoint_left.mpr fun k h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : ∑ k ∈ Finset.Icc (K + n) (2 * K), ‖P.coeff k‖ * r₀ ^ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show K ≤ k by omega)
          rw [show P = X ^ K * (B * Q) by rfl, add_comm K d, Polynomial.coeff_X_pow_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (B * Q).natDegree < d),
            norm_zero, zero_mul]
      rw [hzero, add_zero, polyWeightedNorm, show n - 1 + 1 = n by omega, Finset.mul_sum]
      exact (Finset.sum_bij (fun d _ ↦ d + K)
        (fun d hd ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hd; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - K, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
          by rw [Finset.mem_Icc] at hk; omega⟩)
        (fun d _ ↦ by
          rw [show P = X ^ K * (B * Q) by rfl, Polynomial.coeff_X_pow_mul, pow_add]; ring)).symm
    have hBQ_l1 : polyWeightedNorm (n - 1) r₀ (B * Q) ≤
        polyWeightedNorm sIn.card r₀ B * polyWeightedNorm (r - 1) r₀ Q := by
      rw [show n - 1 = sIn.card + (r - 1) by omega]
      exact polyWeightedNorm_mul_le B Q hr₀ hdegB hdegQ
    have hfac_in : ∀ j ∈ sIn, (‖w j‖ + r₀) * (R - ‖w j‖)⁻¹ ≤ (51 / 25 : ℝ) / |R - min ‖w j‖ 1| := by
      intro j hj
      have hj_lt : ‖w j‖ < R := hIn_lt j hj
      have hmin : min ‖w j‖ 1 = ‖w j‖ := min_eq_left (hj_lt.trans hR_lt).le
      rw [hmin, abs_of_pos (sub_pos.mpr hj_lt), div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (sub_pos.mpr hj_lt).le)
      dsimp only [r₀]; linarith
    have hfac_out : ∀ i ∈ sOut, (‖w i‖ + r₀) / (‖w i‖ - R) ≤ (51 / 25 : ℝ) / |R - min ‖w i‖ 1| := by
      intro i hi
      have hi_gt : R < ‖w i‖ := (Finset.mem_filter.mp hi).2
      have hdiff_pos : 0 < ‖w i‖ - R := sub_pos.mpr hi_gt
      by_cases hle1 : ‖w i‖ ≤ 1
      · have hmin : min ‖w i‖ 1 = ‖w i‖ := min_eq_left hle1
        rw [hmin, abs_of_neg (sub_neg.mpr hi_gt), neg_sub]
        refine div_le_div_of_nonneg_right ?_ hdiff_pos.le
        dsimp only [r₀]; linarith
      · push Not at hle1
        have hmin : min ‖w i‖ 1 = 1 := min_eq_right hle1.le
        rw [hmin, abs_of_neg (sub_neg.mpr hR_lt), neg_sub,
          div_le_div_iff₀ hdiff_pos (sub_pos.mpr hR_lt)]
        dsimp only [r₀]; nlinarith
    have hprod_all :
        (∏ j ∈ sIn, (‖w j‖ + r₀)) * Cprod ≤ (561 / 25 : ℝ) ^ n := by
      dsimp only [Cprod]
      rw [hξ_prod_eq, ← mul_assoc, ← Finset.prod_mul_distrib]
      have hprod_s :
          (∏ j ∈ sIn, (‖w j‖ + r₀) * (R - ‖w j‖)⁻¹) * (∏ i ∈ sOut, (‖w i‖ + r₀) / (‖w i‖ - R)) ≤
          (∏ j ∈ sIn, (51 / 25 : ℝ) / |R - min ‖w j‖ 1|) *
            (∏ i ∈ sOut, (51 / 25 : ℝ) / |R - min ‖w i‖ 1|) :=
        mul_le_mul
          (Finset.prod_le_prod₀ (fun j hj ↦ mul_nonneg (by positivity)
            (inv_nonneg.mpr (sub_nonneg.mpr (hIn_lt j hj).le))) hfac_in)
          (Finset.prod_le_prod₀ (fun i hi ↦ div_nonneg (by positivity)
            (sub_nonneg.mpr ((Finset.mem_filter.mp hi).2).le)) hfac_out)
          (Finset.prod_nonneg fun i hi ↦ div_nonneg (by positivity)
            (sub_nonneg.mpr ((Finset.mem_filter.mp hi).2).le))
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
      have hmerge :
          (∏ j ∈ sIn, (51 / 25 : ℝ) / |R - min ‖w j‖ 1|) *
            (∏ i ∈ sOut, (51 / 25 : ℝ) / |R - min ‖w i‖ 1|) =
          ∏ i ∈ s, (51 / 25 : ℝ) / |R - min ‖w i‖ 1| := by
        rw [mul_comm]
        exact Finset.prod_filter_mul_prod_filter_not s (fun i ↦ R < ‖w i‖) _
      rw [hmerge] at hprod_s
      refine hprod_s.trans ?_
      rw [Finset.prod_div_distrib, Finset.prod_const]
      have hden_pos : 0 < ∏ i ∈ s, |R - min ‖w i‖ 1| := lt_of_lt_of_le (by positivity) hR_prod
      rw [div_le_iff₀ hden_pos]
      calc (51 / 25 : ℝ) ^ n = (561 / 25 : ℝ) ^ n * (1 / 11 : ℝ) ^ n := by rw [← mul_pow]; norm_num
        _ ≤ (561 / 25 : ℝ) ^ n * ∏ i ∈ s, |R - min ‖w i‖ 1| :=
            mul_le_mul_of_nonneg_left hR_prod (by positivity)
    have hpow_K : (r₀ * R⁻¹) ^ K ≤ (1 / 25 : ℝ) ^ n := by
      have hle25 : r₀ * R⁻¹ ≤ 1 / 25 := by
        dsimp only [r₀]
        rw [one_div, one_div, ← mul_inv, inv_le_inv₀ (by positivity) (by norm_num)]
        linarith
      exact (pow_le_pow_left₀ (by positivity) hle25 K).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hK)
    calc ∑ k ∈ Finset.Icc K (2 * K), ‖P.coeff k‖ * r₀ ^ k
        = r₀ ^ K * polyWeightedNorm (n - 1) r₀ (B * Q) := hshift
      _ ≤ r₀ ^ K * (polyWeightedNorm sIn.card r₀ B * polyWeightedNorm (r - 1) r₀ Q) :=
          mul_le_mul_of_nonneg_left hBQ_l1 (by positivity)
      _ ≤ r₀ ^ K * ((∏ j ∈ sIn, (‖w j‖ + r₀)) * ((r : ℝ) * (R⁻¹ ^ K * Cprod))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hB_l1 hQ_l1
            (polyWeightedNorm_nonneg _ hr₀ _) (by positivity)) (by positivity)
      _ = (r : ℝ) * ((r₀ * R⁻¹) ^ K * ((∏ j ∈ sIn, (‖w j‖ + r₀)) * Cprod)) := by
          rw [mul_pow]; ring
      _ ≤ (r : ℝ) * ((1 / 25 : ℝ) ^ n * (561 / 25 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpow_K hprod_all
              (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
                (mul_nonneg
                  (Finset.prod_nonneg fun j hj ↦ inv_nonneg.mpr (sub_nonneg.mpr (hIn_lt j hj).le))
                  (Finset.prod_nonneg fun j _ ↦
                    div_nonneg (by positivity) (sub_nonneg.mpr (hξ_gt j).le))))
              (by positivity)) (by positivity)
      _ = (r : ℝ) * (561 / 625 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      _ < (r : ℝ) * 1 :=
          mul_lt_mul_of_pos_left (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
            (Nat.cast_pos.mpr hr_pos)
      _ = (r : ℝ) := mul_one _
  by_contra hcontra
  push Not at hcontra
  have hr_eq : (r : ℝ) = ‖∑ k ∈ Finset.Icc K (2 * K), P.coeff k * (∑ i ∈ s, w i ^ k)‖ := by
    rw [hsum_id, Complex.norm_natCast]
  obtain ⟨k₀, hk₀, hk₀_pos⟩ : ∃ k ∈ Finset.Icc K (2 * K), 0 < ‖P.coeff k‖ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ k ∈ Finset.Icc K (2 * K), P.coeff k * (∑ i ∈ s, w i ^ k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [norm_eq_zero.mp (le_antisymm (hall k hk) (norm_nonneg _)), zero_mul]
    rw [h0, norm_zero] at hr_eq
    linarith [show (0 : ℝ) < (r : ℝ) from Nat.cast_pos.mpr hr_pos]
  exact lt_irrefl (r : ℝ) <| calc
    (r : ℝ) = ‖∑ k ∈ Finset.Icc K (2 * K), P.coeff k * (∑ i ∈ s, w i ^ k)‖ := hr_eq
    _ ≤ ∑ k ∈ Finset.Icc K (2 * K), ‖P.coeff k‖ * ‖∑ i ∈ s, w i ^ k‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
    _ < ∑ k ∈ Finset.Icc K (2 * K), ‖P.coeff k‖ * r₀ ^ k :=
        Finset.sum_lt_sum
          (fun k hk ↦ mul_le_mul_of_nonneg_left (hcontra k hk).le (norm_nonneg _))
          ⟨k₀, hk₀, mul_lt_mul_of_pos_left (hcontra k₀ hk₀) hk₀_pos⟩
    _ < (r : ℝ) := hP_l1

/-- **Sós–Turán power-sum lower bound**: for any finite index set `s`, distinguished element
`i₀ ∈ s`, family `z : ι → ℂ`, and integer `K ≥ s.card`, there exists `k ∈ Finset.Icc K (2 * K)`
such that `(‖z i₀‖ / 50) ^ k ≤ ‖∑ i ∈ s, z i ^ k‖`. -/
theorem sos_turan_power_sum {ι : Type*} (s : Finset ι) {i₀ : ι} (hi₀ : i₀ ∈ s) (z : ι → ℂ)
    {K : ℕ} (hK : s.card ≤ K) :
    ∃ k ∈ Finset.Icc K (2 * K), (‖z i₀‖ / 50) ^ k ≤ ‖∑ i ∈ s, z i ^ k‖ := by
  have hn1 : 1 ≤ s.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
  by_cases hz₀ : z i₀ = 0
  · refine ⟨K, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    rw [hz₀, norm_zero, zero_div, zero_pow (by omega : K ≠ 0)]
    exact norm_nonneg _
  · let w : ι → ℂ := fun i ↦ z i / z i₀
    obtain ⟨k, hk, hle⟩ := sos_turan_normalized s hi₀ w (div_self hz₀) K hK
    refine ⟨k, hk, ?_⟩
    have hsum_w : ‖∑ i ∈ s, w i ^ k‖ = ‖∑ i ∈ s, z i ^ k‖ / ‖z i₀‖ ^ k := by
      rw [show (∑ i ∈ s, w i ^ k) = (∑ i ∈ s, z i ^ k) / z i₀ ^ k by
          simp only [w, div_pow, Finset.sum_div],
        norm_div, norm_pow]
    rw [hsum_w, le_div_iff₀ (pow_pos (norm_pos_iff.mpr hz₀) k), div_pow] at hle
    rw [div_pow]
    convert hle using 1
    ring

/-! ### Section 3: Base Case and Cardinality Sharpness -/

/-- **Singleton base case of the Sós–Turán power-sum bound**: for a singleton `s = {i₀}` and any
`K ≥ 1`, `(‖z i₀‖ / 50) ^ K ≤ ‖∑ i ∈ ({i₀} : Finset ι), z i ^ K‖`. -/
theorem sos_turan_singleton {ι : Type*} (i₀ : ι) (z : ι → ℂ) {K : ℕ} (hK : 1 ≤ K) :
    (‖z i₀‖ / 50) ^ K ≤ ‖∑ i ∈ ({i₀} : Finset ι), z i ^ K‖ := by
  cases K with
  | zero => omega
  | succ m =>
    simp only [Finset.sum_singleton, norm_pow]
    gcongr
    linarith [norm_nonneg (z i₀)]

/-- **Hypothesis-sharpness counterexample (`|s| > K`)**: at `K = 1` and `s = Finset.univ` on
`Fin 3` (`|s| = 3 > 1`) with the primitive cube-root configuration `z j = exp(2π i j / 3)`,
we have `‖z 0‖ = 1` whereas `‖∑ j ∈ s, z j ^ k‖ < (‖z 0‖ / 50) ^ k` for every `k ∈ [1, 2]`. -/
theorem not_sos_turan_of_card_gt :
    let s : Finset (Fin 3) := Finset.univ
    let z : Fin 3 → ℂ := fun j ↦ Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / 3)
    1 < s.card ∧
      ‖z 0‖ = 1 ∧
      ∀ k ∈ Finset.Icc 1 2, ‖∑ j ∈ s, z j ^ k‖ < (‖z 0‖ / 50) ^ k := by
  dsimp only
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have harg : (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [harg]
    exact Complex.exp_two_pi_mul_I
  have hω_ne1 : ω ≠ 1 := by
    intro h1
    have him := congr_arg Complex.im h1
    dsimp only [ω] at him
    rw [show 2 * (Real.pi : ℂ) * I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hsum_ω : 1 + ω + ω ^ 2 = 0 := by
    have hfac : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination hω3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne1)
  have hz0_norm : ‖Complex.exp (2 * Real.pi * Complex.I * ((0 : Fin 3) : ℂ) / 3)‖ = 1 := by
    simp
  refine ⟨by decide, hz0_norm, fun k hk ↦ ?_⟩
  rw [hz0_norm, Fin.sum_univ_three]
  have hz0 : Complex.exp (2 * Real.pi * Complex.I * ((0 : Fin 3) : ℂ) / 3) = 1 := by simp
  have hz1 : Complex.exp (2 * Real.pi * Complex.I * ((1 : Fin 3) : ℂ) / 3) = ω := by
    dsimp only [ω]; congr 1; simp
  have hz2 : Complex.exp (2 * Real.pi * Complex.I * ((2 : Fin 3) : ℂ) / 3) = ω ^ 2 := by
    dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; simp; ring
  rw [hz0, hz1, hz2]
  rcases show k = 1 ∨ k = 2 by rw [Finset.mem_Icc] at hk; omega with rfl | rfl
  · simp only [pow_one, hsum_ω, norm_zero]
    norm_num
  · have hsum2 : (1 : ℂ) ^ 2 + ω ^ 2 + (ω ^ 2) ^ 2 = 0 := by
      linear_combination ω * hω3 + hsum_ω
    rw [hsum2, norm_zero]
    norm_num

end TauCeti.LFunctions
