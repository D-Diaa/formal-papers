module

public import TauCeti.Probability.Distributions.Wishart.Nonsingular

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.InverseGamma.Basic
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Inverse-Wishart Trace Moments and Frobenius Tail Bounds

Under standard Lean axioms, inverse-trace expectation, $(p/2)$-th moment bound, and Markov
Frobenius tail bound for
standard real nonsingular Wishart matrices
(`TauCeti.Probability.nonsingularWishartMeasure (k + p) 1`).

## Main declarations

* `TauCeti.Probability.integral_trace_inv_nonsingularWishartMeasure_one`: exact expected inverse
  trace $\mathbb{E}[\mathrm{tr}(W^{-1})] = k / (p - 1)$ for $p \ge 2$.
* `TauCeti.Probability.lintegral_trace_inv_rpow_nonsingularWishartMeasure_le`: $(p/2)$-th moment
  upper bound on $\mathrm{tr}(W^{-1})$ for $k \ge 1$, $p \ge 4$.
* `TauCeti.Probability.measureReal_sqrt_trace_inv_gt_nonsingularWishartMeasure`: $p$-th moment
  inverse-Frobenius tail bound for $k \ge 1$, $p \ge 4$, $t > 0$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti.Probability

private abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

private abbrev Sym (k : ℕ) := selfAdjoint.submodule ℝ (Mat k)

section InverseTraceTail

/-- Step ratio bound `((q + 3) / (q + 1)) ^ ((q + 2) / 2) ≤ 3` for every `q ≥ 4`. -/
private lemma rpow_step_le_three {q : ℕ} (hq : 4 ≤ q) :
    (((q : ℝ) + 3) / ((q : ℝ) + 1)) ^ (((q : ℝ) + 2) / 2) ≤ 3 := by
  rcases eq_or_lt_of_le hq with rfl | hq5
  · rw [show (((4 : ℕ) : ℝ) + 2) / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hqR : (5 : ℝ) ≤ q := by exact_mod_cast hq5
  have hpos : 0 < ((q : ℝ) + 3) / ((q : ℝ) + 1) := by positivity
  set x : ℝ := 1 / ((q : ℝ) + 2)
  have hx7 : x ≤ 1 / 7 := by rw [one_div_le_one_div (by linarith) (by norm_num)]; linarith
  have hx0 : 0 < x := by positivity
  have h1x : 0 < 1 - x := by linarith
  have hq2 : (q : ℝ) + 2 ≠ 0 := by linarith
  have hratio : ((q : ℝ) + 3) / ((q : ℝ) + 1) = (1 + x) * (1 - x)⁻¹ := by
    have h1 : 1 - x = ((q : ℝ) + 1) / ((q : ℝ) + 2) := by simp only [x]; field_simp [hq2]; ring
    have h2 : 1 + x = ((q : ℝ) + 3) / ((q : ℝ) + 2) := by simp only [x]; field_simp [hq2]; ring
    rw [h1, h2, ← div_eq_mul_inv, div_div_div_cancel_right₀ hq2]
  have hlog : Real.log (((q : ℝ) + 3) / ((q : ℝ) + 1)) ≤ x + ((1 - x)⁻¹ - 1) := by
    rw [hratio, Real.log_mul (by linarith) (inv_pos.mpr h1x).ne']
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x by linarith),
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)]
  have hmul : (((q : ℝ) + 2) / 2) * Real.log (((q : ℝ) + 3) / ((q : ℝ) + 1)) ≤ 1 + 1 / 12 := by
    have h1 : (((q : ℝ) + 2) / 2) * (x + ((1 - x)⁻¹ - 1)) = 1 / 2 + 1 / (2 * (1 - x)) := by
      have hsub : x + ((1 - x)⁻¹ - 1) = x * (1 + (1 - x)⁻¹) := by field_simp [h1x.ne']; ring
      rw [hsub, ← mul_assoc, div_mul_eq_mul_div, mul_one_div_cancel hq2]; field_simp [h1x.ne']
    calc _ ≤ (((q : ℝ) + 2) / 2) * (x + ((1 - x)⁻¹ - 1)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 1 / 2 + 1 / (2 * (1 - x)) := h1
      _ ≤ 1 / 2 + 1 / (2 * (1 - 1 / 7 : ℝ)) := by gcongr
      _ = 1 + 1 / 12 := by norm_num
  have he12 : Real.exp (1 / 12 : ℝ) ≤ 12 / 11 := by
    have h0 : (11 / 12 : ℝ) ≤ (Real.exp (1 / 12 : ℝ))⁻¹ := by
      have h := Real.add_one_le_exp (-(1 / 12 : ℝ)); rw [Real.exp_neg] at h; linarith
    simpa using inv_anti₀ (show (0 : ℝ) < 11 / 12 by norm_num) h0
  rw [Real.rpow_def_of_pos hpos, mul_comm]
  calc Real.exp ((((q : ℝ) + 2) / 2) * Real.log (((q : ℝ) + 3) / ((q : ℝ) + 1)))
      ≤ Real.exp (1 + 1 / 12) := Real.exp_le_exp.mpr hmul
    _ = Real.exp 1 * Real.exp (1 / 12) := Real.exp_add 1 (1 / 12)
    _ ≤ (272 / 100) * (12 / 11) := by gcongr; exact Real.exp_one_lt_d9.le.trans (by norm_num)
    _ ≤ 3 := by norm_num

/-- Elementary Gamma moment inequality for inverse-Wishart diagonal entries:
`√π / (2 ^ (p / 2) * Γ ((p + 1) / 2)) ≤ (3 / (p + 1)) ^ (p / 2)` for every `p ≥ 4`. -/
private lemma sqrt_pi_div_two_rpow_mul_Gamma_le {p : ℕ} (hp : 4 ≤ p) :
    Real.sqrt π / ((2 : ℝ) ^ ((p : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2)) ≤
      (3 / ((p : ℝ) + 1)) ^ ((p : ℝ) / 2) := by
  have hmain : ∀ n : ℕ, Real.sqrt π / ((2 : ℝ) ^ (((n + 4 : ℕ) : ℝ) / 2) *
        Real.Gamma ((((n + 4 : ℕ) : ℝ) + 1) / 2)) ≤
      (3 / (((n + 4 : ℕ) : ℝ) + 1)) ^ (((n + 4 : ℕ) : ℝ) / 2) := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 =>
        have hG : Real.Gamma (((4 : ℝ) + 1) / 2) = (3 / 4 : ℝ) * Real.sqrt π := by
          rw [show ((4 : ℝ) + 1) / 2 = (3 / 2 : ℝ) + 1 by norm_num,
            Real.Gamma_add_one (by norm_num), show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
            Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
        have h2 : (2 : ℝ) ^ ((4 : ℝ) / 2) = 4 := by
          rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
        have h3 : (3 / ((4 : ℝ) + 1)) ^ ((4 : ℝ) / 2) = 9 / 25 := by
          rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
        push_cast; rw [hG, h2, h3, show Real.sqrt π / (4 * ((3 / 4 : ℝ) * Real.sqrt π)) = 1 / 3 by
          field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']]; norm_num
      | 1 =>
        have hG : Real.Gamma (((5 : ℝ) + 1) / 2) = 2 := by
          rw [show ((5 : ℝ) + 1) / 2 = ((2 : ℕ) : ℝ) + 1 by norm_num,
            Real.Gamma_nat_eq_factorial]; norm_num
        have h2 : (2 : ℝ) ^ ((5 : ℝ) / 2) = 4 * Real.sqrt 2 := by
          rw [show (5 : ℝ) / 2 = (2 : ℝ) + 1 / 2 by norm_num, Real.rpow_add two_pos,
            ← Real.sqrt_eq_rpow, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
        have h3 : (3 / ((5 : ℝ) + 1)) ^ ((5 : ℝ) / 2) = 1 / (4 * Real.sqrt 2) := by
          rw [show (3 : ℝ) / ((5 : ℝ) + 1) = (2 : ℝ)⁻¹ by norm_num,
            Real.inv_rpow two_pos.le, h2, one_div]
        push_cast; rw [hG, h2, h3]
        have hpi : Real.sqrt π ≤ 2 :=
          (Real.sqrt_le_sqrt (by linarith [Real.pi_le_four] : π ≤ 2 ^ 2)).trans_eq
            (Real.sqrt_sq zero_le_two)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.sqrt_pos.mpr two_pos]
      | m + 2 =>
        have hih := ih m (by omega); set q : ℕ := m + 4
        have hq : 4 ≤ q := by omega
        have hqR : (4 : ℝ) ≤ q := by exact_mod_cast hq
        have hcast : ((m + 2 + 4 : ℕ) : ℝ) = (q : ℝ) + 2 := by simp only [q]; push_cast; ring
        have hG : Real.Gamma ((((q : ℝ) + 2) + 1) / 2) =
            (((q : ℝ) + 1) / 2) * Real.Gamma (((q : ℝ) + 1) / 2) := by
          rw [show (((q : ℝ) + 2) + 1) / 2 = ((q : ℝ) + 1) / 2 + 1 by ring,
            Real.Gamma_add_one (by positivity)]
        have hpow2 : (2 : ℝ) ^ (((q : ℝ) + 2) / 2) = (2 : ℝ) ^ ((q : ℝ) / 2) * 2 := by
          rw [show ((q : ℝ) + 2) / 2 = (q : ℝ) / 2 + 1 by ring, Real.rpow_add two_pos,
            Real.rpow_one]
        have hstep_lhs : Real.sqrt π / ((2 : ℝ) ^ (((q : ℝ) + 2) / 2) *
              Real.Gamma ((((q : ℝ) + 2) + 1) / 2)) =
            (Real.sqrt π / ((2 : ℝ) ^ ((q : ℝ) / 2) * Real.Gamma (((q : ℝ) + 1) / 2))) /
              ((q : ℝ) + 1) := by
          rw [hpow2, hG]
          have hGpos : (0 : ℝ) < Real.Gamma (((q : ℝ) + 1) / 2) :=
            Real.Gamma_pos_of_pos (by positivity)
          field_simp [(Real.rpow_pos_of_pos two_pos _).ne', hGpos.ne',
            show (q : ℝ) + 1 ≠ 0 by linarith]
        have hstep_rhs : (3 / ((q : ℝ) + 1)) ^ ((q : ℝ) / 2) / ((q : ℝ) + 1) ≤
            (3 / (((q : ℝ) + 2) + 1)) ^ (((q : ℝ) + 2) / 2) := by
          have hq1 : 0 < (q : ℝ) + 1 := by linarith
          have hq3 : 0 < (q : ℝ) + 3 := by linarith
          have hrhs_eq : (3 / (((q : ℝ) + 2) + 1)) ^ (((q : ℝ) + 2) / 2) =
              (3 / ((q : ℝ) + 1)) ^ ((q : ℝ) / 2) / ((q : ℝ) + 1) *
                (3 / ((((q : ℝ) + 3) / ((q : ℝ) + 1)) ^ (((q : ℝ) + 2) / 2))) := by
            rw [show ((q : ℝ) + 2) + 1 = (q : ℝ) + 3 by ring,
              show (3 : ℝ) / ((q : ℝ) + 3) = (3 / ((q : ℝ) + 1)) /
                (((q : ℝ) + 3) / ((q : ℝ) + 1)) by field_simp [hq1.ne', hq3.ne'],
              Real.div_rpow (by positivity) (by positivity),
              show ((q : ℝ) + 2) / 2 = (q : ℝ) / 2 + 1 by ring,
              Real.rpow_add (by positivity), Real.rpow_one]
            field_simp [hq1.ne',
              (Real.rpow_pos_of_pos (div_pos hq3 hq1) (((q : ℝ) + 2) / 2)).ne']
          rw [hrhs_eq]
          exact le_mul_of_one_le_right (by positivity)
            ((one_le_div (Real.rpow_pos_of_pos (div_pos hq3 hq1) _)).mpr (rpow_step_le_three hq))
        rw [hcast, hstep_lhs]
        exact (div_le_div_of_nonneg_right hih (by positivity)).trans hstep_rhs
  simpa [Nat.sub_add_cancel hp] using hmain (p - 4)

/-- **Exact inverse-trace expectation of a standard Wishart matrix.** For `k : ℕ` and `p ≥ 2`,
the inverse trace of `W ~ nonsingularWishartMeasure (k + p) 1` has expectation `k / (p - 1)`. -/
theorem integral_trace_inv_nonsingularWishartMeasure_one (k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ),
        (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace
        ∂nonsingularWishartMeasure ((k : ℝ) + p) 1 = (k : ℝ) / ((p : ℝ) - 1) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hn : (k : ℝ) + 1 < (k : ℝ) + p := by linarith
  let trL : Sym k →L[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin k) ℝ ℝ ∘ₗ (Sym k).subtype).toContinuousLinearMap
  have htr_map : ∫ B, trL B ∂inverseWishartMeasure ((k : ℝ) + p) 1 =
      ∫ W : Sym k, (W : Mat k)⁻¹.trace ∂nonsingularWishartMeasure ((k : ℝ) + p) 1 := by
    rw [inverseWishartMeasure_def, inv_one,
      integral_map measurable_symmetricInv.aemeasurable trL.continuous.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun W ↦ by simp [trL, coe_symmetricInv])
  rw [← htr_map, trL.integral_comp_comm (integrable_id_inverseWishartMeasure Matrix.PosDef.one hn),
    integral_id_inverseWishartMeasure Matrix.PosDef.one hn]
  simp only [trL, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    Submodule.subtype_apply, Submodule.coe_smul, Matrix.traceLinearMap_apply,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [show (k : ℝ) + (p : ℝ) - (k : ℝ) - 1 = (p : ℝ) - 1 by ring, inv_mul_eq_div]

/-- **Inverse-Frobenius $p$-th moment bound for a standard Wishart matrix.** For `k ≥ 1` and
`p ≥ 4`, the $(p/2)$-th moment of $\mathrm{tr}(W^{-1})$ under `nonsingularWishartMeasure (k + p) 1`
is bounded by $(3 k / (p + 1))^{p / 2}$. -/
theorem lintegral_trace_inv_rpow_nonsingularWishartMeasure_le {k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p) :
    ∫⁻ W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ),
        ENNReal.ofReal (((W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace) ^ ((p : ℝ) / 2))
        ∂nonsingularWishartMeasure ((k : ℝ) + p) 1 ≤
      ENNReal.ofReal ((3 * (k : ℝ) / ((p : ℝ) + 1)) ^ ((p : ℝ) / 2)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hpR : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hn : (k : ℝ) - 1 < (k : ℝ) + p := by linarith
  have hmeas_tr : Measurable fun B : Sym k ↦ ENNReal.ofReal (((B : Mat k).trace) ^ ((p : ℝ) / 2)) :=
    ((Finset.measurable_sum _ fun i _ ↦
      selfAdjoint.measurable_coe_apply i i).pow_const _).ennreal_ofReal
  have hpush : ∫⁻ W : Sym k, ENNReal.ofReal (((W : Mat k)⁻¹.trace) ^ ((p : ℝ) / 2))
        ∂nonsingularWishartMeasure ((k : ℝ) + p) 1 =
      ∫⁻ B : Sym k, ENNReal.ofReal (((B : Mat k).trace) ^ ((p : ℝ) / 2))
        ∂inverseWishartMeasure ((k : ℝ) + p) 1 := by
    rw [inverseWishartMeasure_def, inv_one, lintegral_map hmeas_tr measurable_symmetricInv]
    exact lintegral_congr fun W ↦ by simp [coe_symmetricInv]
  rw [hpush]
  have hjensen : ∀ᵐ B : Sym k ∂inverseWishartMeasure ((k : ℝ) + p) 1,
      ENNReal.ofReal (((B : Mat k).trace) ^ ((p : ℝ) / 2)) ≤
        ENNReal.ofReal ((k : ℝ) ^ ((p : ℝ) / 2 - 1)) *
          ∑ i : Fin k, ENNReal.ofReal (((B : Mat k) i i) ^ ((p : ℝ) / 2)) := by
    filter_upwards [ae_posDef_inverseWishartMeasure ((k : ℝ) + p) (1 : Mat k)] with B hB
    have hdiag : ∀ i : Fin k, 0 ≤ (B : Mat k) i i := fun i ↦ hB.posSemidef.diag_nonneg
    have hJ := (convexOn_rpow (by linarith : (1 : ℝ) ≤ (p : ℝ) / 2)).map_sum_le (t := Finset.univ)
      (w := fun _ : Fin k ↦ (k : ℝ)⁻¹) (p := fun i : Fin k ↦ (B : Mat k) i i)
      (fun _ _ ↦ by positivity) (by simp [hkpos.ne']) (fun i _ ↦ hdiag i)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
    have hsum_nn : 0 ≤ ∑ i : Fin k, (B : Mat k) i i := Finset.sum_nonneg fun i _ ↦ hdiag i
    have hineq : ((B : Mat k).trace) ^ ((p : ℝ) / 2) ≤
        (k : ℝ) ^ ((p : ℝ) / 2 - 1) * ∑ i : Fin k, ((B : Mat k) i i) ^ ((p : ℝ) / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg hkpos.le ((p : ℝ) / 2))
      rw [Real.mul_rpow (by positivity) hsum_nn, ← mul_assoc, Real.inv_rpow hkpos.le,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hkpos _).ne', one_mul,
        show (k : ℝ) ^ ((p : ℝ) / 2) *
            ((k : ℝ)⁻¹ * ∑ i : Fin k, ((B : Mat k) i i) ^ ((p : ℝ) / 2)) =
          (k : ℝ) ^ ((p : ℝ) / 2 - 1) * ∑ i : Fin k, ((B : Mat k) i i) ^ ((p : ℝ) / 2) by
          rw [Real.rpow_sub hkpos, Real.rpow_one]; ring] at hmul
      exact hmul
    exact (ENNReal.ofReal_le_ofReal hineq).trans_eq (by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hkpos.le _),
        ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (hdiag i) _])
  have hdiag_int : ∀ i : Fin k,
      ∫⁻ B : Sym k, ENNReal.ofReal (((B : Mat k) i i) ^ ((p : ℝ) / 2))
        ∂inverseWishartMeasure ((k : ℝ) + p) 1 =
      ENNReal.ofReal (Real.sqrt π /
        ((2 : ℝ) ^ ((p : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2))) := fun i ↦ by
    have hmap := map_coe_apply_inverseWishartMeasure_one (p := k) (n := (k : ℝ) + p) hn i
    rw [show ((k : ℝ) + p - k + 1) / 2 = ((p : ℝ) + 1) / 2 by ring] at hmap
    have hml : ∫⁻ B : Sym k, ENNReal.ofReal (((B : Mat k) i i) ^ ((p : ℝ) / 2))
          ∂inverseWishartMeasure ((k : ℝ) + p) 1 =
        ∫⁻ x : ℝ, ENNReal.ofReal (x ^ ((p : ℝ) / 2))
          ∂inverseGammaMeasure (((p : ℝ) + 1) / 2) (1 / 2) := by
      have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal (x ^ ((p : ℝ) / 2)) :=
        (measurable_id.pow_const _).ennreal_ofReal
      rw [← hmap, lintegral_map hm (selfAdjoint.measurable_coe_apply i i)]
    rw [hml]
    have hint : Integrable (fun x : ℝ ↦ x ^ ((p : ℝ) / 2))
        (inverseGammaMeasure (((p : ℝ) + 1) / 2) (1 / 2)) :=
      (integrable_rpow_inverseGammaMeasure_iff (by positivity) (by norm_num) _).2 (by linarith)
    have hnn : 0 ≤ᵐ[inverseGammaMeasure (((p : ℝ) + 1) / 2) (1 / 2)]
        fun x : ℝ ↦ x ^ ((p : ℝ) / 2) :=
      (ae_pos_inverseGammaMeasure _ _).mono fun x hx ↦ Real.rpow_nonneg hx.le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_rpow_inverseGammaMeasure (by positivity) (by norm_num) (by linarith)]
    congr 1; rw [show ((p : ℝ) + 1) / 2 - (p : ℝ) / 2 = 1 / 2 by ring, Real.Gamma_one_half_eq,
      one_div, Real.inv_rpow two_pos.le]; ring
  calc ∫⁻ B : Sym k, ENNReal.ofReal (((B : Mat k).trace) ^ ((p : ℝ) / 2))
        ∂inverseWishartMeasure ((k : ℝ) + p) 1
      ≤ ∫⁻ B : Sym k, ENNReal.ofReal ((k : ℝ) ^ ((p : ℝ) / 2 - 1)) *
          ∑ i : Fin k, ENNReal.ofReal (((B : Mat k) i i) ^ ((p : ℝ) / 2))
        ∂inverseWishartMeasure ((k : ℝ) + p) 1 := lintegral_mono_ae hjensen
    _ = ENNReal.ofReal ((k : ℝ) ^ ((p : ℝ) / 2 - 1)) *
          ∑ i : Fin k, ∫⁻ B : Sym k, ENNReal.ofReal (((B : Mat k) i i) ^ ((p : ℝ) / 2))
            ∂inverseWishartMeasure ((k : ℝ) + p) 1 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun i _ ↦
          ((selfAdjoint.measurable_coe_apply i i).pow_const _).ennreal_ofReal]
    _ = ENNReal.ofReal ((k : ℝ) ^ ((p : ℝ) / 2) *
          (Real.sqrt π / ((2 : ℝ) ^ ((p : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2)))) := by
        simp_rw [hdiag_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hkpos.le _),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [Real.rpow_sub hkpos, Real.rpow_one, div_mul_cancel₀ _ hkpos.ne']
    _ ≤ ENNReal.ofReal ((3 * (k : ℝ) / ((p : ℝ) + 1)) ^ ((p : ℝ) / 2)) := by
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
          (sqrt_pi_div_two_rpow_mul_Gamma_le hp) (Real.rpow_nonneg hkpos.le _)).trans_eq ?_)
        rw [← Real.mul_rpow hkpos.le (by positivity)]; congr 1; ring

/-- **Inverse-Frobenius tail bound for a standard Wishart matrix** (Halko–Martinsson–Tropp
Lemma A.4). For `k ≥ 1`, `p ≥ 4`, and `t > 0`,
`P(√(tr(W⁻¹)) > t * √(3 k / (p + 1))) ≤ t ^ (-p)`. -/
theorem measureReal_sqrt_trace_inv_gt_nonsingularWishartMeasure {k p : ℕ}
    (hk : 1 ≤ k) (hp : 4 ≤ p) {t : ℝ} (ht : 0 < t) :
    (nonsingularWishartMeasure ((k : ℝ) + p) (1 : Matrix (Fin k) (Fin k) ℝ)).real
        {W | t * Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1)) <
          Real.sqrt ((W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace)} ≤
      t ^ (-(p : ℝ)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hpR : (4 : ℝ) ≤ p := by exact_mod_cast hp
  set μ := nonsingularWishartMeasure ((k : ℝ) + p) (1 : Mat k)
  set c : ℝ := 3 * (k : ℝ) / ((p : ℝ) + 1); have hc : 0 < c := by positivity
  set f : Sym k → ℝ≥0∞ := fun W ↦ ENNReal.ofReal (((W : Mat k)⁻¹.trace) ^ ((p : ℝ) / 2))
  have hf_meas : Measurable f := by
    have h1 : Measurable fun B : Sym k ↦ (B : Mat k).trace :=
      Finset.measurable_sum _ fun i _ ↦ selfAdjoint.measurable_coe_apply i i
    have htr : Measurable fun W : Sym k ↦ (W : Mat k)⁻¹.trace := by
      simpa [Function.comp_def, coe_symmetricInv] using h1.comp measurable_symmetricInv
    exact (htr.pow_const _).ennreal_ofReal
  set ε : ℝ≥0∞ := ENNReal.ofReal ((t ^ 2 * c) ^ ((p : ℝ) / 2))
  have hsub : {W : Sym k | t * Real.sqrt c < Real.sqrt ((W : Mat k)⁻¹.trace)} ⊆ {W | ε ≤ f W} := by
    intro W hW; simp only [Set.mem_ofPred_eq, ε, f] at hW ⊢
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
    have htr_pos : 0 < (W : Mat k)⁻¹.trace := by
      by_contra hle; push Not at hle; rw [Real.sqrt_eq_zero_of_nonpos hle] at hW
      linarith [mul_pos ht (Real.sqrt_pos.mpr hc)]
    have hsq := mul_self_lt_mul_self (by positivity) hW
    rw [show (t * Real.sqrt c) * (t * Real.sqrt c) = t ^ 2 * c by
        rw [show (t * Real.sqrt c) * (t * Real.sqrt c) = (t * t) * (Real.sqrt c * Real.sqrt c) by
          ring, Real.mul_self_sqrt hc.le, sq], Real.mul_self_sqrt htr_pos.le] at hsq
    exact hsq.le
  have hbound : μ {W | t * Real.sqrt c < Real.sqrt ((W : Mat k)⁻¹.trace)} ≤
      ENNReal.ofReal (t ^ (-(p : ℝ))) := by
    calc _ ≤ μ {W | ε ≤ f W} := measure_mono hsub
      _ ≤ (∫⁻ W, f W ∂μ) / ε := meas_ge_le_lintegral_div hf_meas.aemeasurable
            (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (c ^ ((p : ℝ) / 2)) / ε :=
            ENNReal.div_le_div_right (lintegral_trace_inv_rpow_nonsingularWishartMeasure_le hk hp) ε
      _ = ENNReal.ofReal (t ^ (-(p : ℝ))) := by
            rw [← ENNReal.ofReal_div_of_pos (by positivity : 0 < (t ^ 2 * c) ^ ((p : ℝ) / 2))]
            congr 1
            have ht2p : (t ^ 2) ^ ((p : ℝ) / 2) = t ^ (p : ℝ) := by
              rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]; congr 1; ring
            rw [Real.mul_rpow (sq_nonneg t) hc.le, ht2p, mul_comm (t ^ (p : ℝ)), div_mul_eq_div_div,
              div_self (Real.rpow_pos_of_pos hc _).ne', one_div, Real.rpow_neg ht.le]
  exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
    ENNReal.ofReal_ne_top).mpr hbound).trans_eq (ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _))

end InverseTraceTail

end TauCeti.Probability
