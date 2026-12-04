module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.BoundedLil
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.Integration

/-!
# Bounded Lower Law of the Iterated Logarithm via Exponential Tilting

This module proves the sharp lower half of the law of the iterated logarithm for independent
identically distributed centered bounded real-valued random variables, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Exponentially tilted block lower tail**: using elementary Taylor bounds for `exp`, product
   exponential tilting `w_h(ω) = ∏_{j ∈ s} (exp(h U_j(ω)) / ψ(h))`, weighted Chebyshev's
   inequality, and untilting to obtain an explicit lower bound on
   `μ.real {ω | (1 - η) √(2 v |s| log log |s|) ≤ ∑ j ∈ s, U j ω}` of order
   `(1/2) (log |s|)^{-(1 - η/2)}`.
2. **Geometric-block second Borel–Cantelli argument**: applying the tilted tail bound along
   disjoint geometric blocks `[R^k, R^{k+1})`, using the second Borel–Cantelli lemma for pairwise
   independent events, and controlling the prefix sum `∑_{i < R^k} U_i` via the bounded upper LIL
   (`PaperLib.Probability.Concentration.BoundedLil`).

## Main declarations

- `ProbabilityTheory.iIndepFun.ae_frequently_ge_sum_range_of_abs_le`:
  sharp frequent lower LIL bound for i.i.d. centered bounded real-valued random variables.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### 1. Elementary exponential bounds and tilted block lower tail -/

section ExponentialTilting

private lemma exp_sub_one_add_abs_le {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - (1 + t)| ≤ 2 * t ^ 2 := by
  have h := Complex.exp_bound (x := (t : ℂ)) (by simpa using ht) (n := 2) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, (t : ℂ) ^ m / (m.factorial : ℂ)) = ((1 + t : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ]
  rw [hsum, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs] at h
  norm_num [Nat.factorial] at h
  nlinarith [sq_nonneg t]

private lemma exp_sub_quad_abs_le {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - (1 + t + t ^ 2 / 2)| ≤ |t| ^ 3 := by
  have h := Complex.exp_bound (x := (t : ℂ)) (by simpa using ht) (n := 3) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 3, (t : ℂ) ^ m / (m.factorial : ℂ)) =
      ((1 + t + t ^ 2 / 2 : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs] at h
  norm_num [Nat.factorial] at h
  have hnn : 0 ≤ |t| ^ 3 := by positivity
  linarith

private lemma log_one_add_ge_sub_sq {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 2 ≤ Real.log (1 + y) := by
  have h1 : Real.log ((1 + y)⁻¹) ≤ (1 + y)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
  rw [Real.log_inv] at h1
  have h2 : y / (1 + y) ≤ Real.log (1 + y) := by
    have heq : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp [(by linarith : 1 + y ≠ 0)]; ring
    linarith
  have h3 : y - y ^ 2 ≤ y / (1 + y) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 + y)]
    nlinarith [sq_nonneg y]
  exact h3.trans h2

private lemma integral_finset_prod_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : ℕ → Ω → ℝ} (hind : iIndepFun U μ) (hU : ∀ i, Measurable (U i))
    (s : Finset ℕ) (g : ℕ → ℝ → ℝ) (hg : ∀ i, Measurable (g i)) :
    ∫ ω, (∏ j ∈ s, g j (U j ω)) ∂μ = ∏ j ∈ s, ∫ ω, g j (U j ω) ∂μ := by
  let Y : s → Ω → ℝ := fun j ω ↦ g j.1 (U j.1 ω)
  have hindY : iIndepFun Y μ :=
    (hind.precomp Subtype.val_injective).comp (fun (j : s) x ↦ g j.1 x) (fun j ↦ hg j.1)
  have hY_meas : ∀ j : s, AEStronglyMeasurable (Y j) μ := fun j ↦
    ((hg j.1).comp (hU j.1)).aestronglyMeasurable
  have h1 : (fun ω ↦ ∏ j ∈ s, g j (U j ω)) = fun ω ↦ ∏ j : s, Y j ω := by
    ext ω; exact (Finset.prod_coe_sort s fun j ↦ g j (U j ω)).symm
  rw [h1, hindY.integral_fun_prod_eq_prod_integral hY_meas]
  exact Finset.prod_coe_sort s fun j ↦ ∫ ω, g j (U j ω) ∂μ

private lemma measureReal_sum_ge_exp_tilting_lower {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {U : ℕ → Ω → ℝ} (hind : iIndepFun U μ)
    (hident : ∀ i, IdentDistrib (U i) (U 0) μ μ)
    (hU_meas : ∀ i, Measurable (U i)) (hmean : ∫ ω, U 0 ω ∂μ = 0)
    {M : ℝ} (hM : 0 < M) (hbd : ∀ i ω, |U i ω| ≤ M)
    (hv_pos : 0 < ∫ ω, U 0 ω ^ 2 ∂μ)
    (s : Finset ℕ) (hs : s.Nonempty) {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ 1 / (4 * M)) :
    let v := ∫ ω, U 0 ω ^ 2 ∂μ
    let m := (s.card : ℝ)
    (1 / 2 : ℝ) * Real.exp
      (-(m * (v * h ^ 2 / 2 + 3 * M * v * h ^ 3 + v ^ 2 * h ^ 4) +
        2 * h * Real.sqrt (m * v))) ≤
      μ.real {ω | m * (v * h - 2 * M * v * h ^ 2 - v ^ 2 * h ^ 3) - 2 * Real.sqrt (m * v) ≤
        ∑ j ∈ s, U j ω} := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  intro v m
  have hm_pos : 0 < m := Nat.cast_pos.mpr hs.card_pos
  have hM_ge : h * M ≤ 1 / 4 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 4 * M)).mp hh_le
    linarith
  have hhU_le : ∀ i ω, |h * U i ω| ≤ 1 / 4 := fun i ω ↦ by
    rw [abs_mul, abs_of_pos hh_pos]
    exact (mul_le_mul_of_nonneg_left (hbd i ω) hh_pos.le).trans hM_ge
  have hexp_le_two : ∀ i ω, Real.exp (h * U i ω) ≤ 2 := fun i ω ↦ by
    have hab : |h * U i ω| ≤ 1 := (hhU_le i ω).trans (by norm_num)
    have h1 := exp_sub_one_add_abs_le hab
    have h2 : Real.exp (h * U i ω) ≤ 1 + h * U i ω + 2 * (h * U i ω) ^ 2 := by
      linarith [(le_abs_self _).trans h1]
    have h3 : h * U i ω ≤ 1 / 4 := (le_abs_self _).trans (hhU_le i ω)
    have h4 : (h * U i ω) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hhU_le i ω) 2
    linarith
  have hU_int : Integrable (U 0) μ :=
    Integrable.of_bound (hU_meas 0).aestronglyMeasurable M (ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs] using hbd 0 ω)
  have hU2_int : Integrable (fun ω ↦ U 0 ω ^ 2) μ :=
    Integrable.of_bound ((hU_meas 0).pow_const 2).aestronglyMeasurable (M ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd 0 ω) 2)
  have hexp_int : Integrable (fun ω ↦ Real.exp (h * U 0 ω)) μ :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp ((hU_meas 0).const_mul h)).aestronglyMeasurable
      2 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hexp_le_two 0 ω)
  have hUexp_int : Integrable (fun ω ↦ U 0 ω * Real.exp (h * U 0 ω)) μ :=
    Integrable.of_bound ((hU_meas 0).mul
      (Real.continuous_exp.measurable.comp ((hU_meas 0).const_mul h))).aestronglyMeasurable
      (M * 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hbd 0 ω) (hexp_le_two 0 ω) (Real.exp_pos _).le hM.le)
  have hU2exp_int : Integrable (fun ω ↦ U 0 ω ^ 2 * Real.exp (h * U 0 ω)) μ :=
    Integrable.of_bound (((hU_meas 0).pow_const 2).mul
      (Real.continuous_exp.measurable.comp ((hU_meas 0).const_mul h))).aestronglyMeasurable
      (M ^ 2 * 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        exact mul_le_mul (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd 0 ω) 2)
          (hexp_le_two 0 ω) (Real.exp_pos _).le (sq_nonneg M))
  let ψ : ℝ := ∫ ω, Real.exp (h * U 0 ω) ∂μ
  let φ1 : ℝ := ∫ ω, U 0 ω * Real.exp (h * U 0 ω) ∂μ
  let φ2 : ℝ := ∫ ω, U 0 ω ^ 2 * Real.exp (h * U 0 ω) ∂μ
  let mh : ℝ := φ1 / ψ
  have hψ_ge_one : 1 ≤ ψ := by
    have h1 : ∫ ω, (1 + h * U 0 ω) ∂μ ≤ ψ :=
      integral_mono ((integrable_const (1 : ℝ)).add (hU_int.const_mul h)) hexp_int fun ω ↦ by
        linarith [Real.add_one_le_exp (h * U 0 ω)]
    rw [integral_add (integrable_const 1) (hU_int.const_mul h), integral_const, integral_const_mul,
      hmean] at h1
    simpa using h1
  have hψ_pos : 0 < ψ := lt_of_lt_of_le zero_lt_one hψ_ge_one
  have hψ_err : |ψ - (1 + v * h ^ 2 / 2)| ≤ M * v * h ^ 3 := by
    have h_int_quad : Integrable (fun ω ↦ 1 + h * U 0 ω + (h * U 0 ω) ^ 2 / 2) μ := by
      have h_eq : (fun ω ↦ 1 + h * U 0 ω + (h * U 0 ω) ^ 2 / 2) =
          fun ω ↦ (1 + h * U 0 ω) + (h ^ 2 / 2) * U 0 ω ^ 2 := by ext ω; ring
      rw [h_eq]
      exact ((integrable_const (1 : ℝ)).add (hU_int.const_mul h)).add (hU2_int.const_mul _)
    have h_quad_eq : ∫ ω, (1 + h * U 0 ω + (h * U 0 ω) ^ 2 / 2) ∂μ = 1 + v * h ^ 2 / 2 := by
      have h1 : (fun ω ↦ 1 + h * U 0 ω + (h * U 0 ω) ^ 2 / 2) =
          fun ω ↦ (1 + h * U 0 ω) + (h ^ 2 / 2) * U 0 ω ^ 2 := by ext ω; ring
      have h_lin : Integrable (fun ω ↦ 1 + h * U 0 ω) μ :=
        (integrable_const (1 : ℝ)).add (hU_int.const_mul h)
      rw [h1, integral_add h_lin (hU2_int.const_mul (h ^ 2 / 2)),
        integral_add (integrable_const 1) (hU_int.const_mul h), integral_const, integral_const_mul,
        integral_const_mul, hmean]
      simp only [smul_eq_mul, probReal_univ, one_mul, mul_zero, add_zero]
      dsimp only [v]; ring
    calc
      |ψ - (1 + v * h ^ 2 / 2)|
        = |∫ ω, (Real.exp (h * U 0 ω) - (1 + h * U 0 ω + (h * U 0 ω) ^ 2 / 2)) ∂μ| := by
            rw [integral_sub hexp_int h_int_quad, h_quad_eq]
      _ ≤ ∫ ω, |Real.exp (h * U 0 ω) - (1 + h * U 0 ω + (h * U 0 ω) ^ 2 / 2)| ∂μ :=
            abs_integral_le_integral_abs
      _ ≤ ∫ ω, (M * h ^ 3) * U 0 ω ^ 2 ∂μ := by
            refine integral_mono (hexp_int.sub h_int_quad).abs (hU2_int.const_mul _) fun ω ↦ ?_
            have h1 := exp_sub_quad_abs_le ((hhU_le 0 ω).trans (by norm_num))
            refine h1.trans ?_
            rw [abs_mul, abs_of_pos hh_pos, mul_pow]
            have hcube : |U 0 ω| ^ 3 ≤ M * U 0 ω ^ 2 := by
              have hsq : |U 0 ω| ^ 2 = U 0 ω ^ 2 := sq_abs _
              calc
                |U 0 ω| ^ 3 = |U 0 ω| * |U 0 ω| ^ 2 := by ring
                _ ≤ M * U 0 ω ^ 2 := by
                    rw [hsq]; exact mul_le_mul_of_nonneg_right (hbd 0 ω) (sq_nonneg _)
            nlinarith [pow_nonneg hh_pos.le 3]
      _ = M * v * h ^ 3 := by rw [integral_const_mul]; dsimp only [v]; ring
  have hψ_le : ψ ≤ 1 + v * h ^ 2 := by
    have h1 : ψ - (1 + v * h ^ 2 / 2) ≤ M * v * h ^ 3 := (le_abs_self _).trans hψ_err
    have h2 : M * v * h ^ 3 ≤ v * h ^ 2 / 2 := by
      nlinarith [mul_pos hv_pos (sq_pos_of_pos hh_pos)]
    linarith
  have hlogψ_ge : v * h ^ 2 / 2 - M * v * h ^ 3 - v ^ 2 * h ^ 4 ≤ Real.log ψ := by
    have hy : 0 ≤ ψ - 1 := by linarith
    have h1 := log_one_add_ge_sub_sq hy
    rw [add_sub_cancel] at h1
    have h2 : v * h ^ 2 / 2 - M * v * h ^ 3 ≤ ψ - 1 := by
      have := (neg_le_abs _).trans hψ_err; linarith
    have h3 : (ψ - 1) ^ 2 ≤ (v * h ^ 2) ^ 2 := pow_le_pow_left₀ hy (by linarith) 2
    nlinarith
  have hφ1_err : |φ1 - v * h| ≤ 2 * M * v * h ^ 2 := by
    have h_lin_int : Integrable (fun ω ↦ U 0 ω + h * U 0 ω ^ 2) μ :=
      hU_int.add (hU2_int.const_mul h)
    have h_lin_eq : ∫ ω, (U 0 ω + h * U 0 ω ^ 2) ∂μ = v * h := by
      rw [integral_add hU_int (hU2_int.const_mul h), hmean, integral_const_mul]
      dsimp only [v]; ring
    calc
      |φ1 - v * h|
        = |∫ ω, (U 0 ω * Real.exp (h * U 0 ω) - (U 0 ω + h * U 0 ω ^ 2)) ∂μ| := by
            rw [integral_sub hUexp_int h_lin_int, h_lin_eq]
      _ ≤ ∫ ω, |U 0 ω * Real.exp (h * U 0 ω) - (U 0 ω + h * U 0 ω ^ 2)| ∂μ :=
            abs_integral_le_integral_abs
      _ ≤ ∫ ω, (2 * M * h ^ 2) * U 0 ω ^ 2 ∂μ := by
            refine integral_mono (hUexp_int.sub h_lin_int).abs (hU2_int.const_mul _) fun ω ↦ ?_
            have hfac : U 0 ω * Real.exp (h * U 0 ω) - (U 0 ω + h * U 0 ω ^ 2) =
                U 0 ω * (Real.exp (h * U 0 ω) - (1 + h * U 0 ω)) := by ring
            rw [hfac, abs_mul]
            have h1 := exp_sub_one_add_abs_le ((hhU_le 0 ω).trans (by norm_num))
            calc
              |U 0 ω| * |Real.exp (h * U 0 ω) - (1 + h * U 0 ω)|
                ≤ M * (2 * (h * U 0 ω) ^ 2) :=
                  mul_le_mul (hbd 0 ω) h1 (abs_nonneg _) hM.le
              _ = (2 * M * h ^ 2) * U 0 ω ^ 2 := by ring
      _ = 2 * M * v * h ^ 2 := by rw [integral_const_mul]; dsimp only [v]; ring
  have hφ1_pos : 0 ≤ φ1 := by
    have h1 : v * h - 2 * M * v * h ^ 2 ≤ φ1 := by
      have := (neg_le_abs _).trans hφ1_err; linarith
    nlinarith [mul_pos hv_pos hh_pos]
  have hmh_le : mh ≤ v * h + 2 * M * v * h ^ 2 := by
    have h1 : φ1 ≤ v * h + 2 * M * v * h ^ 2 := by linarith [(le_abs_self _).trans hφ1_err]
    exact (div_le_self hφ1_pos hψ_ge_one).trans h1
  have hmh_ge : v * h - 2 * M * v * h ^ 2 - v ^ 2 * h ^ 3 ≤ mh := by
    have h1 : v * h - 2 * M * v * h ^ 2 ≤ φ1 := by
      have := (neg_le_abs _).trans hφ1_err; linarith
    have h_a_nn : 0 ≤ v * h - 2 * M * v * h ^ 2 := by nlinarith [mul_pos hv_pos hh_pos]
    have h_inv : 1 - v * h ^ 2 ≤ ψ⁻¹ := by
      have hden : 0 < 1 + v * h ^ 2 := by positivity
      calc
        1 - v * h ^ 2 ≤ (1 + v * h ^ 2)⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ hden]
          nlinarith [sq_nonneg (v * h ^ 2)]
        _ ≤ ψ⁻¹ := inv_anti₀ hψ_pos hψ_le
    calc
      v * h - 2 * M * v * h ^ 2 - v ^ 2 * h ^ 3
        ≤ (v * h - 2 * M * v * h ^ 2) * (1 - v * h ^ 2) := by
            nlinarith [mul_nonneg (show 0 ≤ 2 * M * v * h ^ 2 by positivity)
              (show 0 ≤ v * h ^ 2 by positivity)]
      _ ≤ φ1 * ψ⁻¹ := by
            rcases le_or_gt 0 (1 - v * h ^ 2) with hnn | hneg
            · exact mul_le_mul h1 h_inv hnn hφ1_pos
            · exact (mul_nonpos_of_nonneg_of_nonpos h_a_nn hneg.le).trans
                (mul_nonneg hφ1_pos (inv_nonneg.mpr hψ_pos.le))
      _ = mh := (div_eq_mul_inv φ1 ψ).symm
  have hφ2_le : φ2 ≤ 2 * v := by
    calc
      φ2 ≤ ∫ ω, 2 * U 0 ω ^ 2 ∂μ :=
        integral_mono hU2exp_int (hU2_int.const_mul 2) fun ω ↦ by
          nlinarith [hexp_le_two 0 ω, sq_nonneg (U 0 ω)]
      _ = 2 * v := integral_const_mul 2 _
  let w0 : ℝ → ℝ := fun x ↦ Real.exp (h * x) / ψ
  let w : Ω → ℝ := fun ω ↦ ∏ j ∈ s, w0 (U j ω)
  have hw0_meas : Measurable w0 :=
    (Real.continuous_exp.measurable.comp (measurable_id.const_mul h)).div_const ψ
  have hw_nn : ∀ ω, 0 ≤ w ω := fun ω ↦ Finset.prod_nonneg fun j _ ↦
    div_nonneg (Real.exp_pos _).le hψ_pos.le
  have hw_eq : ∀ ω, w ω = Real.exp (h * ∑ j ∈ s, U j ω) / ψ ^ s.card := fun ω ↦ by
    dsimp only [w, w0]
    rw [Finset.prod_div_distrib, Finset.prod_const, ← Real.exp_sum, Finset.mul_sum]
  have hw_bd : ∀ ω, w ω ≤ 2 ^ s.card := fun ω ↦ by
    dsimp only [w, w0]
    suffices ∀ t : Finset ℕ, ∏ j ∈ t, Real.exp (h * U j ω) / ψ ≤ 2 ^ t.card from this s
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      have h1 : Real.exp (h * U a ω) / ψ ≤ 2 :=
        (div_le_self (Real.exp_pos _).le hψ_ge_one).trans (hexp_le_two a ω)
      have h2 : 0 ≤ ∏ j ∈ t, Real.exp (h * U j ω) / ψ :=
        Finset.prod_nonneg fun j _ ↦ div_nonneg (Real.exp_pos _).le hψ_pos.le
      exact mul_le_mul h1 ih h2 (by norm_num)
  have hw_meas : Measurable w := Finset.measurable_prod s fun j _ ↦ hw0_meas.comp (hU_meas j)
  have hw_int : Integrable w μ :=
    Integrable.of_bound hw_meas.aestronglyMeasurable (2 ^ s.card) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn ω)]; exact hw_bd ω)
  have hint_w0 : ∀ j, ∫ ω, w0 (U j ω) ∂μ = 1 := fun j ↦ by
    have hid := ((hident j).comp hw0_meas).integral_eq
    simp only [Function.comp_apply] at hid
    rw [hid]
    dsimp only [w0]; rw [integral_div, div_self hψ_pos.ne']
  have hint_w : ∫ ω, w ω ∂μ = 1 := by
    dsimp only [w]
    rw [integral_finset_prod_indep hind hU_meas s (fun _ ↦ w0) (fun _ ↦ hw0_meas)]
    simp [hint_w0]
  have hint_centered_w0 : ∀ j, ∫ ω, (U j ω - mh) * w0 (U j ω) ∂μ = 0 := fun j ↦ by
    have hm : Measurable (fun x : ℝ ↦ (x - mh) * w0 x) :=
      (measurable_id.sub measurable_const).mul hw0_meas
    have hid := ((hident j).comp hm).integral_eq
    simp only [Function.comp_apply] at hid
    rw [hid]
    have h_eq : (fun ω ↦ (U 0 ω - mh) * w0 (U 0 ω)) =
        fun ω ↦ (U 0 ω * Real.exp (h * U 0 ω)) / ψ - mh * (Real.exp (h * U 0 ω) / ψ) := by
      ext ω; dsimp only [w0]; ring
    rw [h_eq, integral_sub (hUexp_int.div_const ψ) ((hexp_int.div_const ψ).const_mul mh),
      integral_div, integral_const_mul, integral_div, div_self hψ_pos.ne', mul_one]
    dsimp only [mh, φ1, ψ]; ring
  have hint_sq_w0 : ∀ j, ∫ ω, (U j ω - mh) ^ 2 * w0 (U j ω) ∂μ ≤ 2 * v := fun j ↦ by
    have hm : Measurable (fun x : ℝ ↦ (x - mh) ^ 2 * w0 x) :=
      ((measurable_id.sub measurable_const).pow_const 2).mul hw0_meas
    have hid := ((hident j).comp hm).integral_eq
    simp only [Function.comp_apply] at hid
    rw [hid]
    have h_sub_int : Integrable (fun ω ↦ (U 0 ω ^ 2 * Real.exp (h * U 0 ω)) / ψ -
        (2 * mh) * ((U 0 ω * Real.exp (h * U 0 ω)) / ψ)) μ :=
      (hU2exp_int.div_const ψ).sub ((hUexp_int.div_const ψ).const_mul (2 * mh))
    have h_eq : (fun ω ↦ (U 0 ω - mh) ^ 2 * w0 (U 0 ω)) =
        fun ω ↦ ((U 0 ω ^ 2 * Real.exp (h * U 0 ω)) / ψ -
          (2 * mh) * ((U 0 ω * Real.exp (h * U 0 ω)) / ψ)) +
          mh ^ 2 * (Real.exp (h * U 0 ω) / ψ) := by
      ext ω; dsimp only [w0]; ring
    rw [h_eq, integral_add h_sub_int ((hexp_int.div_const ψ).const_mul (mh ^ 2)),
      integral_sub (hU2exp_int.div_const ψ) ((hUexp_int.div_const ψ).const_mul (2 * mh)),
      integral_div, integral_const_mul, integral_div, integral_const_mul, integral_div,
      div_self hψ_pos.ne', mul_one]
    have h1 : φ2 / ψ - 2 * mh * (φ1 / ψ) + mh ^ 2 = φ2 / ψ - mh ^ 2 := by dsimp only [mh]; ring
    rw [show ∫ ω, U 0 ω ^ 2 * Real.exp (h * U 0 ω) ∂μ = φ2 from rfl,
      show ∫ ω, U 0 ω * Real.exp (h * U 0 ω) ∂μ = φ1 from rfl, h1]
    have h2 : φ2 / ψ ≤ 2 * v :=
      (div_le_self (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        hψ_ge_one).trans hφ2_le
    nlinarith [sq_nonneg mh]
  let B : Ω → ℝ := fun ω ↦ ∑ j ∈ s, U j ω
  have hB_meas : Measurable B := Finset.measurable_sum s fun j _ ↦ hU_meas j
  have h_wvar_int : ∀ j ∈ s, ∀ k ∈ s,
      Integrable (fun ω ↦ (U j ω - mh) * (U k ω - mh) * w ω) μ := fun j _ k _ ↦
    Integrable.of_bound ((((hU_meas j).sub measurable_const).mul
      ((hU_meas k).sub measurable_const)).mul hw_meas).aestronglyMeasurable
      ((M + |mh|) * (M + |mh|) * 2 ^ s.card) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw_nn ω)]
        have hj : |U j ω - mh| ≤ M + |mh| := (abs_sub _ _).trans (add_le_add_left (hbd j ω) _)
        have hk : |U k ω - mh| ≤ M + |mh| := (abs_sub _ _).trans (add_le_add_left (hbd k ω) _)
        exact mul_le_mul (mul_le_mul hj hk (abs_nonneg _) (by positivity))
          (hw_bd ω) (hw_nn ω) (by positivity))
  have h_wvar : ∫ ω, (B ω - m * mh) ^ 2 * w ω ∂μ ≤ 2 * m * v := by
    have h_exp : (fun ω ↦ (B ω - m * mh) ^ 2 * w ω) =
        fun ω ↦ ∑ j ∈ s, ∑ k ∈ s, (U j ω - mh) * (U k ω - mh) * w ω := by
      ext ω
      have hsub : B ω - m * mh = ∑ j ∈ s, (U j ω - mh) := by
        dsimp only [B, m]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hsub, sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
    rw [h_exp,
      integral_finsetSum s fun j hj ↦ integrable_finsetSum s fun k hk ↦ h_wvar_int j hj k hk]
    calc
      ∑ j ∈ s, ∫ ω, (∑ k ∈ s, (U j ω - mh) * (U k ω - mh) * w ω) ∂μ
        = ∑ j ∈ s, ∑ k ∈ s, ∫ ω, (U j ω - mh) * (U k ω - mh) * w ω ∂μ :=
          Finset.sum_congr rfl fun j hj ↦ integral_finsetSum s fun k hk ↦ h_wvar_int j hj k hk
      _ ≤ ∑ _j ∈ s, (2 * v) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.sum_eq_single j]
          · classical
            let g : ℕ → ℝ → ℝ := fun l x ↦ if l = j then (x - mh) ^ 2 * w0 x else w0 x
            have hg_meas : ∀ l, Measurable (g l) := fun l ↦ by
              dsimp only [g]; split_ifs
              · exact ((measurable_id.sub measurable_const).pow_const 2).mul hw0_meas
              · exact hw0_meas
            have hprod_eq : (fun ω ↦ (U j ω - mh) * (U j ω - mh) * w ω) =
                fun ω ↦ ∏ l ∈ s, g l (U l ω) := by
              ext ω; dsimp only [w]
              rw [← Finset.mul_prod_erase s (fun l ↦ w0 (U l ω)) hj,
                ← Finset.mul_prod_erase s (fun l ↦ g l (U l ω)) hj]
              have h1 : g j (U j ω) = (U j ω - mh) ^ 2 * w0 (U j ω) := by simp [g]
              have h2 : ∏ l ∈ s.erase j, g l (U l ω) = ∏ l ∈ s.erase j, w0 (U l ω) :=
                Finset.prod_congr rfl fun l hl ↦ by
                  have hne : l ≠ j := Finset.ne_of_mem_erase hl
                  simp [g, hne]
              rw [h1, h2]; ring
            rw [hprod_eq, integral_finset_prod_indep hind hU_meas s g hg_meas,
              ← Finset.mul_prod_erase s _ hj]
            have h2 : ∏ l ∈ s.erase j, ∫ ω, g l (U l ω) ∂μ = 1 :=
              Finset.prod_eq_one fun l hl ↦ by
                have hne : l ≠ j := Finset.ne_of_mem_erase hl
                simpa [g, hne] using hint_w0 l
            rw [h2, mul_one]
            simpa [g] using hint_sq_w0 j
          · intro k hk hkj
            classical
            let g : ℕ → ℝ → ℝ := fun l x ↦
              if l = j then (x - mh) * w0 x else if l = k then (x - mh) * w0 x else w0 x
            have hg_meas : ∀ l, Measurable (g l) := fun l ↦ by
              dsimp only [g]; split_ifs
              · exact (measurable_id.sub measurable_const).mul hw0_meas
              · exact (measurable_id.sub measurable_const).mul hw0_meas
              · exact hw0_meas
            have hprod_eq : (fun ω ↦ (U j ω - mh) * (U k ω - mh) * w ω) =
                fun ω ↦ ∏ l ∈ s, g l (U l ω) := by
              ext ω; dsimp only [w]
              have hk' : k ∈ s.erase j := Finset.mem_erase.mpr ⟨hkj, hk⟩
              rw [← Finset.mul_prod_erase s (fun l ↦ w0 (U l ω)) hj,
                ← Finset.mul_prod_erase (s.erase j) (fun l ↦ w0 (U l ω)) hk',
                ← Finset.mul_prod_erase s (fun l ↦ g l (U l ω)) hj,
                ← Finset.mul_prod_erase (s.erase j) (fun l ↦ g l (U l ω)) hk']
              have h1 : g j (U j ω) = (U j ω - mh) * w0 (U j ω) := by simp [g]
              have h2 : g k (U k ω) = (U k ω - mh) * w0 (U k ω) := by simp [g, hkj]
              have h3 : ∏ l ∈ (s.erase j).erase k, g l (U l ω) =
                  ∏ l ∈ (s.erase j).erase k, w0 (U l ω) :=
                Finset.prod_congr rfl fun l hl ↦ by
                  have hlk : l ≠ k := Finset.ne_of_mem_erase hl
                  have hlj : l ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
                  simp [g, hlj, hlk]
              rw [h1, h2, h3]; ring
            rw [hprod_eq, integral_finset_prod_indep hind hU_meas s g hg_meas,
              ← Finset.mul_prod_erase s _ hj]
            have hzero : ∫ ω, g j (U j ω) ∂μ = 0 := by simpa [g] using hint_centered_w0 j
            rw [hzero, zero_mul]
          · intro hj'; exact absurd hj hj'
      _ = 2 * m * v := by simp [m]; ring
  let A : Set Ω := {ω | |B ω - m * mh| ≤ 2 * Real.sqrt (m * v)}
  have hA_meas : MeasurableSet A :=
    measurableSet_le (continuous_abs.measurable.comp (hB_meas.sub measurable_const))
      measurable_const
  have h_wvar_int' : Integrable (fun ω ↦ (B ω - m * mh) ^ 2 * w ω) μ := by
    have h_exp : (fun ω ↦ (B ω - m * mh) ^ 2 * w ω) =
        fun ω ↦ ∑ j ∈ s, ∑ k ∈ s, (U j ω - mh) * (U k ω - mh) * w ω := by
      ext ω
      have hsub : B ω - m * mh = ∑ j ∈ s, (U j ω - mh) := by
        dsimp only [B, m]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hsub, sq, Finset.sum_mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
    rw [h_exp]
    exact integrable_finsetSum s fun j hj ↦ integrable_finsetSum s fun k hk ↦ h_wvar_int j hj k hk
  have h_Ac_le : ∫ ω in Aᶜ, w ω ∂μ ≤ 1 / 2 := by
    have h_mul : 4 * m * v * ∫ ω in Aᶜ, w ω ∂μ ≤ 2 * m * v := by
      calc
        4 * m * v * ∫ ω in Aᶜ, w ω ∂μ
          = ∫ ω in Aᶜ, (4 * m * v) * w ω ∂μ := (integral_const_mul _ _).symm
        _ ≤ ∫ ω in Aᶜ, (B ω - m * mh) ^ 2 * w ω ∂μ := by
            refine setIntegral_mono_on ((hw_int.const_mul _).integrableOn)
              h_wvar_int'.integrableOn hA_meas.compl fun ω hω ↦ ?_
            have hlt : 2 * Real.sqrt (m * v) < |B ω - m * mh| := not_le.mp hω
            have hsq : 4 * m * v ≤ (B ω - m * mh) ^ 2 := by
              have h1 := pow_le_pow_left₀ (by positivity) hlt.le 2
              rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs] at h1
              linarith
            exact mul_le_mul_of_nonneg_right hsq (hw_nn ω)
        _ ≤ ∫ ω, (B ω - m * mh) ^ 2 * w ω ∂μ :=
            setIntegral_le_integral h_wvar_int' (ae_of_all _ fun ω ↦
              mul_nonneg (sq_nonneg _) (hw_nn ω))
        _ ≤ 2 * m * v := h_wvar
    have hmv : 0 < m * v := mul_pos hm_pos hv_pos
    nlinarith
  have h_A_ge : 1 / 2 ≤ ∫ ω in A, w ω ∂μ := by
    have hadd := integral_add_compl hA_meas hw_int
    linarith
  let U_top : ℝ := Real.exp (h * (m * mh + 2 * Real.sqrt (m * v))) / ψ ^ s.card
  have h_intA_le : ∫ ω in A, w ω ∂μ ≤ U_top * μ.real A := by
    calc
      ∫ ω in A, w ω ∂μ
        ≤ ∫ _ω in A, U_top ∂μ := by
          refine setIntegral_mono_on hw_int.integrableOn (integrable_const _).integrableOn hA_meas
            fun ω hω ↦ ?_
          rw [hw_eq ω]
          refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_nonneg hψ_pos.le _)
          have hBle : B ω ≤ m * mh + 2 * Real.sqrt (m * v) := by
            have := (le_abs_self (B ω - m * mh)).trans hω; linarith
          exact mul_le_mul_of_nonneg_left hBle hh_pos.le
      _ = U_top * μ.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hA_sub : A ⊆ {ω | m * (v * h - 2 * M * v * h ^ 2 - v ^ 2 * h ^ 3) -
      2 * Real.sqrt (m * v) ≤ B ω} := fun ω hω ↦ by
    simp only [A, Set.mem_ofPred_eq] at hω ⊢
    have hBge : m * mh - 2 * Real.sqrt (m * v) ≤ B ω := by
      have := (abs_le.mp hω).1; linarith
    have hm_mul := mul_le_mul_of_nonneg_left hmh_ge hm_pos.le
    linarith
  have hU_top_pos : 0 < U_top := div_pos (Real.exp_pos _) (pow_pos hψ_pos _)
  have h_prob_A : (1 / 2 : ℝ) * U_top⁻¹ ≤ μ.real A := by
    rw [mul_inv_le_iff₀ hU_top_pos]; linarith
  have h_inv_eq : U_top⁻¹ = Real.exp (m * Real.log ψ - h * m * mh - 2 * h * Real.sqrt (m * v)) := by
    dsimp only [U_top, m]
    rw [inv_div, ← Real.exp_log (pow_pos hψ_pos s.card), Real.log_pow, ← Real.exp_sub]
    congr 1; ring
  have h_exp_ge : -(m * (v * h ^ 2 / 2 + 3 * M * v * h ^ 3 + v ^ 2 * h ^ 4) +
      2 * h * Real.sqrt (m * v)) ≤
      m * Real.log ψ - h * m * mh - 2 * h * Real.sqrt (m * v) := by
    have h1 : -(v * h ^ 2 / 2 + 3 * M * v * h ^ 3 + v ^ 2 * h ^ 4) ≤ Real.log ψ - h * mh := by
      have hmh_mul := mul_le_mul_of_nonneg_left hmh_le hh_pos.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hm_pos.le
    linarith
  calc
    (1 / 2 : ℝ) * Real.exp (-(m * (v * h ^ 2 / 2 + 3 * M * v * h ^ 3 + v ^ 2 * h ^ 4) +
        2 * h * Real.sqrt (m * v)))
      ≤ (1 / 2 : ℝ) * Real.exp (m * Real.log ψ - h * m * mh - 2 * h * Real.sqrt (m * v)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_exp_ge) (by norm_num)
    _ = (1 / 2 : ℝ) * U_top⁻¹ := by rw [h_inv_eq]
    _ ≤ μ.real A := h_prob_A
    _ ≤ μ.real {ω | m * (v * h - 2 * M * v * h ^ 2 - v ^ 2 * h ^ 3) -
          2 * Real.sqrt (m * v) ≤ ∑ j ∈ s, U j ω} := measureReal_mono hA_sub

private lemma tilting_params_bounds {M v η m L : ℝ} (hM : 0 < M) (hv : 0 < v)
    (hη0 : 0 < η) (hη1 : η < 1) (hm : 0 < m) (hL : 0 < L)
    (hh_c₁ : (1 - η / 2) * Real.sqrt (2 * L / (m * v)) ≤
      min 1 (min (1 / (4 * M))
        (min (((1 - η / 2) - (1 - η / 2) ^ 2) / (4 * (3 * M + v))) ((η / 4) / (2 * M + v)))))
    (hL_c₂ : (Real.sqrt L)⁻¹ ≤
      min (((1 - η / 2) - (1 - η / 2) ^ 2) / (4 * Real.sqrt 2)) ((η / 4) * Real.sqrt 2 / 2)) :
    let θ := 1 - η / 2
    let h := θ * Real.sqrt (2 * L / (m * v))
    0 < h ∧ h ≤ 1 / (4 * M) ∧
    (1 - η) * Real.sqrt (2 * v * m * L) ≤
      m * (v * h - 2 * M * v * h ^ 2 - v ^ 2 * h ^ 3) - 2 * Real.sqrt (m * v) ∧
    -θ * L ≤ -(m * (v * h ^ 2 / 2 + 3 * M * v * h ^ 3 + v ^ 2 * h ^ 4) +
      2 * h * Real.sqrt (m * v)) := by
  intro θ h
  have hθ0 : 0 < θ := by dsimp only [θ]; linarith
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hh_le_one : h ≤ 1 := hh_c₁.trans (min_le_left _ _)
  have hh_le_M : h ≤ 1 / (4 * M) := hh_c₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_le_exp : h ≤ (θ - θ ^ 2) / (4 * (3 * M + v)) :=
    hh_c₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh_le_thr : h ≤ (η / 4) / (2 * M + v) :=
    hh_c₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hmv_pos : 0 < m * v := mul_pos hm hv
  have hh_sq : h ^ 2 = θ ^ 2 * (2 * L / (m * v)) := by
    dsimp only [h]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h_mv_h2 : m * (v * h ^ 2 / 2) = θ ^ 2 * L := by
    rw [hh_sq]; field_simp [hm.ne', hv.ne']
  have h_mvh : m * (v * h) = θ * Real.sqrt (2 * v * m * L) := by
    have hsq : Real.sqrt (m * v) * Real.sqrt (2 * L) = Real.sqrt (2 * v * m * L) := by
      rw [← Real.sqrt_mul hmv_pos.le]; congr 1; ring
    have h1 : m * v * Real.sqrt (2 * L / (m * v)) = Real.sqrt (2 * v * m * L) := by
      calc
        m * v * Real.sqrt (2 * L / (m * v))
          = (Real.sqrt (m * v) * Real.sqrt (m * v)) *
              (Real.sqrt (2 * L) / Real.sqrt (m * v)) := by
            rw [Real.mul_self_sqrt hmv_pos.le, Real.sqrt_div (by positivity)]
        _ = Real.sqrt (m * v) * Real.sqrt (2 * L) := by
            field_simp [(Real.sqrt_pos.mpr hmv_pos).ne']
        _ = Real.sqrt (2 * v * m * L) := hsq
    calc
      m * (v * h) = θ * (m * v * Real.sqrt (2 * L / (m * v))) := by dsimp only [h]; ring
      _ = θ * Real.sqrt (2 * v * m * L) := by rw [h1]
  have h_exp_err1 : m * (3 * M * v * h ^ 3 + v ^ 2 * h ^ 4) ≤ ((θ - θ ^ 2) / 2) * L := by
    have h_h3 : 3 * M * v * h ^ 3 + v ^ 2 * h ^ 4 ≤ (3 * M + v) * (v * h ^ 2) * h := by
      have h4 : h ^ 4 ≤ h ^ 3 := by
        have := mul_le_mul_of_nonneg_left hh_le_one (pow_nonneg hh_pos.le 3); linarith
      nlinarith [mul_pos hv (pow_pos hh_pos 3), sq_nonneg v]
    have h_mvh2 : m * (v * h ^ 2) = 2 * θ ^ 2 * L := by linarith
    have h_prod : (3 * M + v) * h ≤ (θ - θ ^ 2) / 4 := by
      have := (le_div_iff₀ (by positivity : 0 < 4 * (3 * M + v))).mp hh_le_exp; linarith
    have hθ2_le : θ ^ 2 ≤ 1 := by nlinarith
    have hθ_sub_nn : 0 ≤ θ - θ ^ 2 := by nlinarith
    calc
      m * (3 * M * v * h ^ 3 + v ^ 2 * h ^ 4)
        ≤ m * ((3 * M + v) * (v * h ^ 2) * h) := mul_le_mul_of_nonneg_left h_h3 hm.le
      _ = ((3 * M + v) * h) * (m * (v * h ^ 2)) := by ring
      _ ≤ ((θ - θ ^ 2) / 4) * (2 * θ ^ 2 * L) := by
          rw [h_mvh2]; exact mul_le_mul_of_nonneg_right h_prod (by positivity)
      _ ≤ ((θ - θ ^ 2) / 2) * L := by
          have : 0 ≤ (θ - θ ^ 2) * L := mul_nonneg hθ_sub_nn hL.le
          nlinarith
  have h_exp_err2 : 2 * h * Real.sqrt (m * v) ≤ ((θ - θ ^ 2) / 2) * L := by
    have h1 : 2 * h * Real.sqrt (m * v) = 2 * θ * Real.sqrt 2 * Real.sqrt L := by
      calc
        2 * h * Real.sqrt (m * v)
          = 2 * θ * (Real.sqrt (2 * L) / Real.sqrt (m * v)) * Real.sqrt (m * v) := by
            dsimp only [h]; rw [Real.sqrt_div (by positivity)]; ring
        _ = 2 * θ * Real.sqrt (2 * L) := by field_simp [(Real.sqrt_pos.mpr hmv_pos).ne']
        _ = 2 * θ * Real.sqrt 2 * Real.sqrt L := by rw [Real.sqrt_mul (by norm_num)]; ring
    have h2 : (Real.sqrt L)⁻¹ ≤ (θ - θ ^ 2) / (4 * Real.sqrt 2) := hL_c₂.trans (min_le_left _ _)
    have h3 : Real.sqrt L ≤ ((θ - θ ^ 2) / (4 * Real.sqrt 2)) * L := by
      have h4 := mul_le_mul_of_nonneg_right h2 hL.le
      have heq : (Real.sqrt L)⁻¹ * L = Real.sqrt L := by
        field_simp [(Real.sqrt_pos.mpr hL).ne']
        exact (Real.sq_sqrt hL.le).symm
      rwa [heq] at h4
    rw [h1]
    have h_lhs_le : 2 * θ * Real.sqrt 2 ≤ 2 * 1 * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ1.le (by norm_num))
        (Real.sqrt_nonneg 2)
    have h4 := mul_le_mul h_lhs_le h3 (Real.sqrt_nonneg L) (by positivity)
    have h5 : 2 * 1 * Real.sqrt 2 * (((θ - θ ^ 2) / (4 * Real.sqrt 2)) * L) =
        ((θ - θ ^ 2) / 2) * L := by
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; ring
    exact h4.trans_eq h5
  have h_thr_err1 : m * (2 * M * v * h ^ 2 + v ^ 2 * h ^ 3) ≤
      (η / 4) * Real.sqrt (2 * v * m * L) := by
    have h_h2 : 2 * M * v * h ^ 2 + v ^ 2 * h ^ 3 ≤ (2 * M + v) * (v * h) * h := by
      have h3 : h ^ 3 ≤ h ^ 2 := by
        have := mul_le_mul_of_nonneg_left hh_le_one (sq_nonneg h); linarith
      calc
        2 * M * v * h ^ 2 + v ^ 2 * h ^ 3
          ≤ 2 * M * v * h ^ 2 + v ^ 2 * h ^ 2 :=
            add_le_add_right (mul_le_mul_of_nonneg_left h3 (sq_nonneg v)) _
        _ = (2 * M + v) * (v * h) * h := by ring
    have h_prod : (2 * M + v) * h ≤ η / 4 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * M + v)).mp hh_le_thr; linarith
    calc
      m * (2 * M * v * h ^ 2 + v ^ 2 * h ^ 3)
        ≤ m * ((2 * M + v) * (v * h) * h) := mul_le_mul_of_nonneg_left h_h2 hm.le
      _ = ((2 * M + v) * h) * (m * (v * h)) := by ring
      _ ≤ (η / 4) * (θ * Real.sqrt (2 * v * m * L)) := by
          rw [h_mvh]; exact mul_le_mul_of_nonneg_right h_prod (by positivity)
      _ ≤ (η / 4) * Real.sqrt (2 * v * m * L) :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.sqrt_nonneg _) hθ1.le)
            (by positivity)
  have h_thr_err2 : 2 * Real.sqrt (m * v) ≤ (η / 4) * Real.sqrt (2 * v * m * L) := by
    have h1 : (Real.sqrt L)⁻¹ ≤ (η / 4) * Real.sqrt 2 / 2 := hL_c₂.trans (min_le_right _ _)
    have h2 : 2 ≤ (η / 4) * Real.sqrt 2 * Real.sqrt L := by
      have h3 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_pos.mpr hL).le
      rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hL).ne'] at h3
      linarith
    have hsq : Real.sqrt (2 * v * m * L) = Real.sqrt 2 * Real.sqrt L * Real.sqrt (m * v) := by
      have heq : 2 * v * m * L = (2 * L) * (m * v) := by ring
      rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    rw [hsq]
    calc
      2 * Real.sqrt (m * v)
        ≤ ((η / 4) * Real.sqrt 2 * Real.sqrt L) * Real.sqrt (m * v) :=
          mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      _ = (η / 4) * (Real.sqrt 2 * Real.sqrt L * Real.sqrt (m * v)) := by ring
  refine ⟨hh_pos, hh_le_M, ?_, ?_⟩
  · have h_eq : m * (v * h - 2 * M * v * h ^ 2 - v ^ 2 * h ^ 3) =
        m * (v * h) - m * (2 * M * v * h ^ 2 + v ^ 2 * h ^ 3) := by ring
    rw [h_eq, h_mvh]
    dsimp only [θ]
    linarith
  · have h_eq : m * (v * h ^ 2 / 2 + 3 * M * v * h ^ 3 + v ^ 2 * h ^ 4) =
        m * (v * h ^ 2 / 2) + m * (3 * M * v * h ^ 3 + v ^ 2 * h ^ 4) := by ring
    rw [h_eq, h_mv_h2]
    linarith

private lemma eventually_measureReal_block_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {U : ℕ → Ω → ℝ} (hind : iIndepFun U μ)
    (hident : ∀ i, IdentDistrib (U i) (U 0) μ μ)
    (hU_meas : ∀ i, Measurable (U i)) (hmean : ∫ ω, U 0 ω ∂μ = 0)
    {M η : ℝ} (hM : 0 < M) (hbd : ∀ i ω, |U i ω| ≤ M)
    (hv_pos : 0 < ∫ ω, U 0 ω ^ 2 ∂μ) (hη0 : 0 < η) (hη1 : η < 1) :
    let v := ∫ ω, U 0 ω ^ 2 ∂μ
    ∃ m₀ : ℕ, ∀ (s : Finset ℕ), m₀ ≤ s.card →
      (1 / 2 : ℝ) * (Real.log (s.card : ℝ)) ^ (-(1 - η / 2)) ≤
        μ.real {ω | (1 - η) * Real.sqrt (2 * v * (s.card : ℝ) *
          Real.log (Real.log (s.card : ℝ))) ≤ ∑ j ∈ s, U j ω} := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  intro v
  let θ : ℝ := 1 - η / 2
  have hθ0 : 0 < θ := by dsimp only [θ]; linarith
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith
  have h_ll_top : Tendsto (fun m : ℕ ↦ Real.log (Real.log (m : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h_ll_div : Tendsto (fun m : ℕ ↦ Real.log (Real.log (m : ℝ)) / (m : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_log_log_div_rpow_atTop 1 zero_lt_one
  have h_h_tendsto : Tendsto (fun m : ℕ ↦
      θ * Real.sqrt (2 * Real.log (Real.log (m : ℝ)) / ((m : ℝ) * v))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (2 / v) * (Real.log (Real.log (m : ℝ)) / (m : ℝ)))
        atTop (𝓝 0) := by simpa only [mul_zero] using h_ll_div.const_mul (2 / v)
    have h2 : Tendsto (fun m : ℕ ↦
        θ * Real.sqrt ((2 / v) * (Real.log (Real.log (m : ℝ)) / (m : ℝ))))
        atTop (𝓝 (θ * Real.sqrt 0)) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp h1).const_mul θ
    rw [Real.sqrt_zero, mul_zero] at h2
    exact h2.congr fun m ↦ by congr 2; ring
  have h_inv_sqrt_ll : Tendsto (fun m : ℕ ↦
      (Real.sqrt (Real.log (Real.log (m : ℝ))))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h_ll_top)
  let c₁ : ℝ := min 1 (min (1 / (4 * M))
    (min ((θ - θ ^ 2) / (4 * (3 * M + v))) ((η / 4) / (2 * M + v))))
  have hc₁_pos : 0 < c₁ := by
    have : 0 < θ - θ ^ 2 := by nlinarith
    exact lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  let c₂ : ℝ := min ((θ - θ ^ 2) / (4 * Real.sqrt 2)) ((η / 4) * Real.sqrt 2 / 2)
  have hc₂_pos : 0 < c₂ := by
    have : 0 < θ - θ ^ 2 := by nlinarith
    exact lt_min (by positivity) (by positivity)
  have h_ev : ∀ᶠ m : ℕ in atTop,
      16 ≤ m ∧
      θ * Real.sqrt (2 * Real.log (Real.log (m : ℝ)) / ((m : ℝ) * v)) ≤ c₁ ∧
      (Real.sqrt (Real.log (Real.log (m : ℝ))))⁻¹ ≤ c₂ := by
    refine (eventually_ge_atTop 16).and <|
      (h_h_tendsto.eventually (Iic_mem_nhds hc₁_pos)).and
      (h_inv_sqrt_ll.eventually (Iic_mem_nhds hc₂_pos))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp h_ev
  refine ⟨m₀, fun s hs ↦ ?_⟩
  obtain ⟨hm16, hh_c₁, hll_c₂⟩ := hm₀ s.card hs
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  let m : ℝ := (s.card : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
  have hll_pos : 0 < Real.log (Real.log m) :=
    lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hm16)
  have hlog_pos : 0 < Real.log m := by
    have h3 : (3 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (by omega : 3 ≤ s.card)
    exact lt_trans zero_lt_one ((Real.lt_log_iff_exp_lt (by linarith)).mpr
      ((lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le h3))
  obtain ⟨hh_pos, hh_le_M, h_low, h_exp_le⟩ :=
    tilting_params_bounds hM hv_pos hη0 hη1 hm_pos hll_pos hh_c₁ hll_c₂
  let h : ℝ := θ * Real.sqrt (2 * Real.log (Real.log m) / (m * v))
  have h_tilt := measureReal_sum_ge_exp_tilting_lower hind hident hU_meas hmean hM hbd hv_pos s
    hs_ne hh_pos hh_le_M
  have h_sub : {ω | m * (v * h - 2 * M * v * h ^ 2 - v ^ 2 * h ^ 3) - 2 * Real.sqrt (m * v) ≤
      ∑ j ∈ s, U j ω} ⊆
      {ω | (1 - η) * Real.sqrt (2 * v * m * Real.log (Real.log m)) ≤ ∑ j ∈ s, U j ω} :=
    fun _ hω ↦ h_low.trans hω
  have h_exp_rpow : (Real.log m) ^ (-θ) = Real.exp (-θ * Real.log (Real.log m)) := by
    rw [Real.rpow_def_of_pos hlog_pos]; congr 1; ring
  calc
    (1 / 2 : ℝ) * (Real.log m) ^ (-θ)
      = (1 / 2 : ℝ) * Real.exp (-θ * Real.log (Real.log m)) := by rw [h_exp_rpow]
    _ ≤ (1 / 2 : ℝ) * Real.exp (-(m * (v * h ^ 2 / 2 + 3 * M * v * h ^ 3 + v ^ 2 * h ^ 4) +
          2 * h * Real.sqrt (m * v))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_exp_le) (by norm_num)
    _ ≤ μ.real {ω | m * (v * h - 2 * M * v * h ^ 2 - v ^ 2 * h ^ 3) - 2 * Real.sqrt (m * v) ≤
          ∑ j ∈ s, U j ω} := h_tilt
    _ ≤ μ.real {ω | (1 - η) * Real.sqrt (2 * v * m * Real.log (Real.log m)) ≤
          ∑ j ∈ s, U j ω} := measureReal_mono h_sub

end ExponentialTilting

/-! ### 2. Lower LIL for bounded i.i.d. sequences -/

section BoundedLowerLIL

namespace iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Bounded lower law of the iterated logarithm**: for i.i.d. centered bounded real-valued
random variables `(U i)` with `|U i ω| ≤ M`, for every `ε > 0`, almost surely frequently
`(1 - ε) * √(E[U_0^2]) * √(2 * n * log (log n)) ≤ ∑ i ∈ Finset.range n, U i ω`. -/
theorem ae_frequently_ge_sum_range_of_abs_le
    {U : ℕ → Ω → ℝ} (hind : iIndepFun U μ)
    (hident : ∀ i, IdentDistrib (U i) (U 0) μ μ)
    (hU_meas : ∀ i, Measurable (U i)) (hmean : ∫ ω, U 0 ω ∂μ = 0)
    {M ε : ℝ} (hM : 0 < M) (hbd : ∀ i ω, |U i ω| ≤ M) (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop,
      (1 - ε) * Real.sqrt (∫ ω', U 0 ω' ^ 2 ∂μ) *
        Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
          ∑ i ∈ Finset.range n, U i ω := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let v : ℝ := ∫ ω', U 0 ω' ^ 2 ∂μ
  have hv_nn : 0 ≤ v := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · have hU2_int : ∀ i, Integrable (fun ω ↦ U i ω ^ 2) μ := fun i ↦
      Integrable.of_bound ((hU_meas i).pow_const 2).aestronglyMeasurable (M ^ 2)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbd i ω) 2)
    have h0 : ∀ i, ∀ᵐ ω ∂μ, U i ω = 0 := fun i ↦ by
      have hid := ((hident i).comp (measurable_id.pow_const 2)).integral_eq
      simp only [Function.comp_apply, id_eq] at hid
      have hsq : ∫ ω, U i ω ^ 2 ∂μ = 0 := hid.trans hv0.symm
      have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (hU2_int i)).1 hsq
      filter_upwards [hae] with ω hω
      simpa using hω
    filter_upwards [ae_all_iff.mpr h0] with ω hω
    exact Filter.Frequently.of_forall fun n ↦ by
      rw [show ∫ ω', U 0 ω' ^ 2 ∂μ = 0 from hv0.symm, Real.sqrt_zero, mul_zero, zero_mul,
        Finset.sum_eq_zero fun i _ ↦ hω i]
  let η : ℝ := min (ε / 8) (1 / 4)
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let R : ℕ := max 2 (Nat.ceil (16 / η ^ 2))
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_gt_one : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 1 < R)
  have hR_ge : 16 / η ^ 2 ≤ (R : ℝ) := by
    have h1 : (Nat.ceil (16 / η ^ 2) : ℝ) ≤ (R : ℝ) :=
      Nat.cast_le.mpr (le_max_right 2 (Nat.ceil (16 / η ^ 2)))
    exact (Nat.le_ceil (16 / η ^ 2)).trans h1
  let s : ℕ → Finset ℕ := fun k ↦ Finset.Ico (R ^ k) (R ^ (k + 1))
  have hs_card : ∀ k, (s k).card = R ^ k * (R - 1) := fun k ↦ by
    dsimp only [s]; rw [Nat.card_Ico, pow_succ, Nat.mul_sub_left_distrib, mul_one]
  have hs_disj : Pairwise (fun k l ↦ Disjoint (s k) (s l)) := by
    intro k l hkl
    rw [Finset.disjoint_left]
    intro x hxk hxl
    simp only [s, Finset.mem_Ico] at hxk hxl
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · have : R ^ (k + 1) ≤ R ^ l := Nat.pow_le_pow_right (by omega) hlt
      omega
    · have : R ^ (l + 1) ≤ R ^ k := Nat.pow_le_pow_right (by omega) hgt
      omega
  let B : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ s k, U j ω
  have hB_meas : ∀ k, Measurable (B k) := fun k ↦ Finset.measurable_sum (s k) fun j _ ↦ hU_meas j
  let E : ℕ → Set Ω := fun k ↦
    {ω | (1 - η) * Real.sqrt (2 * v * ((s k).card : ℝ) *
      Real.log (Real.log ((s k).card : ℝ))) ≤ B k ω}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
    measurableSet_le measurable_const (hB_meas k)
  have hE_indep : Pairwise (fun k l ↦ IndepSet (E k) (E l) μ) := by
    intro k l hkl
    have hind_kl : IndepFun (B k) (B l) μ := by
      have h1 := hind.indepFun_finset (s k) (s l) (hs_disj hkl) hU_meas
      have hm1 : Measurable (fun f : s k → ℝ ↦ ∑ j : s k, f j) :=
        Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
      have hm2 : Measurable (fun f : s l → ℝ ↦ ∑ j : s l, f j) :=
        Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
      have hcomp := h1.comp hm1 hm2
      have hBk : (fun f : s k → ℝ ↦ ∑ j : s k, f j) ∘ (fun ω (j : s k) ↦ U j.1 ω) = B k := by
        ext ω; exact Finset.sum_coe_sort (s k) fun j ↦ U j ω
      have hBl : (fun f : s l → ℝ ↦ ∑ j : s l, f j) ∘ (fun ω (j : s l) ↦ U j.1 ω) = B l := by
        ext ω; exact Finset.sum_coe_sort (s l) fun j ↦ U j ω
      rwa [hBk, hBl] at hcomp
    rw [indepSet_iff_measure_inter_eq_mul (hE_meas k) (hE_meas l) μ]
    exact hind_kl.measure_inter_preimage_eq_mul _ _ measurableSet_Ici measurableSet_Ici
  -- Divergence of ∑ μ.real (E k)
  obtain ⟨m₀, hm₀⟩ := eventually_measureReal_block_ge hind hident hU_meas hmean hM hbd hv_pos
    hη0 hη1
  have hpow_top : Tendsto (fun k : ℕ ↦ R ^ k) atTop atTop :=
    tendsto_natCast_atTop_iff.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hR_gt_one).congr fun k ↦ by rw [Nat.cast_pow])
  have hm_top : Tendsto (fun k : ℕ ↦ (s k).card) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) hpow_top
    rw [hs_card k]
    exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hm_top.eventually_ge_atTop (max m₀ 16))
  have hE_div : ¬ Summable (fun k : ℕ ↦ μ.real (E k)) := by
    intro hsum
    have hsum_shift : Summable (fun k : ℕ ↦ μ.real (E (k + K₀))) :=
      (summable_nat_add_iff K₀).mpr hsum
    let θ : ℝ := 1 - η / 2
    have hθ0 : 0 < θ := by dsimp only [θ]; linarith
    have hθ1 : θ < 1 := by dsimp only [θ]; linarith
    have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos hR_gt_one
    have h_le : ∀ k : ℕ,
        (1 / 2 : ℝ) * (Real.log (R : ℝ)) ^ (-θ) * (((k + K₀ + 1 : ℕ) : ℝ)) ^ (-θ) ≤
          μ.real (E (k + K₀)) := fun k ↦ by
      have hm_ge : max m₀ 16 ≤ (s (k + K₀)).card := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
      have h1 := hm₀ (s (k + K₀)) ((le_max_left m₀ 16).trans hm_ge)
      have hcard_pos : (0 : ℝ) < ((s (k + K₀)).card : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcard_le : ((s (k + K₀)).card : ℝ) ≤ (R : ℝ) ^ (k + K₀ + 1) := by
        rw [hs_card]; exact_mod_cast (by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega))
      have hlog_pos : 0 < Real.log ((s (k + K₀)).card : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < (s (k + K₀)).card))
      have hlog_le : Real.log ((s (k + K₀)).card : ℝ) ≤
          ((k + K₀ + 1 : ℕ) : ℝ) * Real.log (R : ℝ) := by
        calc
          Real.log ((s (k + K₀)).card : ℝ) ≤ Real.log ((R : ℝ) ^ (k + K₀ + 1)) :=
            Real.log_le_log hcard_pos hcard_le
          _ = ((k + K₀ + 1 : ℕ) : ℝ) * Real.log (R : ℝ) := Real.log_pow _ _
      have hrpow_le : (((k + K₀ + 1 : ℕ) : ℝ) * Real.log (R : ℝ)) ^ (-θ) ≤
          (Real.log ((s (k + K₀)).card : ℝ)) ^ (-θ) :=
        Real.rpow_le_rpow_of_nonpos hlog_pos hlog_le (by linarith)
      rw [Real.mul_rpow (Nat.cast_nonneg _) hlogR_pos.le, mul_comm ((_ : ℝ) ^ (-θ))] at hrpow_le
      calc
        (1 / 2 : ℝ) * (Real.log (R : ℝ)) ^ (-θ) * (((k + K₀ + 1 : ℕ) : ℝ)) ^ (-θ)
          = (1 / 2 : ℝ) * ((Real.log (R : ℝ)) ^ (-θ) * (((k + K₀ + 1 : ℕ) : ℝ)) ^ (-θ)) := by ring
        _ ≤ (1 / 2 : ℝ) * (Real.log ((s (k + K₀)).card : ℝ)) ^ (-θ) :=
            mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
        _ ≤ μ.real (E (k + K₀)) := h1
    have h_p_sum : Summable (fun k : ℕ ↦ (((k + (K₀ + 1) : ℕ) : ℝ)) ^ (-θ)) := by
      have h_mul : Summable (fun k : ℕ ↦
          (1 / 2 : ℝ) * (Real.log (R : ℝ)) ^ (-θ) * (((k + (K₀ + 1) : ℕ) : ℝ)) ^ (-θ)) :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (fun k ↦ by simpa only [add_assoc] using h_le k) hsum_shift
      have hconst_pos : 0 < (1 / 2 : ℝ) * (Real.log (R : ℝ)) ^ (-θ) := by positivity
      simpa only [inv_mul_cancel_left₀ hconst_pos.ne'] using h_mul.mul_left
        (((1 / 2 : ℝ) * (Real.log (R : ℝ)) ^ (-θ))⁻¹)
    have h_p_all : Summable (fun n : ℕ ↦ ((n : ℝ) ^ θ)⁻¹) := by
      refine (summable_nat_add_iff (K₀ + 1)).mp (h_p_sum.congr fun k ↦ ?_)
      rw [Real.rpow_neg (Nat.cast_nonneg _)]
    have h1_lt : 1 < θ := Real.summable_nat_rpow_inv.mp h_p_all
    linarith
  -- Second Borel-Cantelli gives infinitely many k with ω ∈ E k a.s.
  have h_ae_freq : ∀ᵐ ω ∂μ, ∃ᶠ k : ℕ in atTop, ω ∈ E k := by
    have h1 := measure_limsup_eq_one_of_pairwise_indepSet_of_not_summable hE_meas hE_indep hE_div
    have hls_meas : MeasurableSet (limsup E atTop) := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun i ↦
        MeasurableSet.iUnion fun _ ↦ hE_meas i
    have h2 : μ (limsup E atTop)ᶜ = 0 := by
      rw [measure_compl hls_meas (measure_ne_top _ _), h1, measure_univ, tsub_self]
    have h3 : ∀ᵐ ω ∂μ, ω ∈ limsup E atTop := mem_ae_iff.mpr h2
    filter_upwards [h3] with ω hω
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
    simpa only [iInf_eq_iInter, iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, exists_prop,
      Filter.frequently_atTop] using hω
  -- Bounded upper LIL on prefix S_{R^k}
  have hmean_all : ∀ i, ∫ ω, U i ω ∂μ = 0 := fun i ↦ (hident i).integral_eq.trans hmean
  have hvar_all : ∀ i, ∫ ω, U i ω ^ 2 ∂μ ≤ (Real.sqrt v) ^ 2 := fun i ↦ by
    have hid := ((hident i).comp (measurable_id.pow_const 2)).integral_eq
    simp only [Function.comp_apply, id_eq] at hid
    rw [Real.sq_sqrt hv_pos.le, hid]
  have h_upper := hind.ae_eventually_abs_sum_range_le_of_abs_le (fun i ↦ (hU_meas i).aemeasurable)
    hmean_all (fun i ↦ ae_of_all _ (hbd i)) hvar_all (Real.sqrt_nonneg v) zero_lt_one
  -- Asymptotic comparison of log log (m_k) vs log log (R^{k+1})
  have h_ratio_ll : ∀ᶠ k : ℕ in atTop,
      16 ≤ R ^ k ∧ 16 ≤ (s k).card ∧
      (1 - η) * Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ)) ≤
        Real.log (Real.log ((s k).card : ℝ)) := by
    have hll_top : Tendsto (fun k : ℕ ↦ Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))) atTop atTop :=
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
        (tendsto_natCast_atTop_atTop.comp (hpow_top.comp (tendsto_add_atTop_nat 1)))
    filter_upwards [eventually_ge_atTop 2, hpow_top.eventually_ge_atTop 16,
      hm_top.eventually_ge_atTop 16, hll_top.eventually_ge_atTop (Real.log 2 / η)] with
      k hk2 hRk16 hmk16 hll_big
    refine ⟨hRk16, hmk16, ?_⟩
    have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos hR_gt_one
    have h_mk_ge : (R ^ k : ℝ) ≤ ((s k).card : ℝ) := by
      rw [hs_card]; exact_mod_cast Nat.le_mul_of_pos_right _ (by omega)
    have h_log_le : Real.log ((R ^ (k + 1) : ℕ) : ℝ) ≤ 2 * Real.log ((R ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
      have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      push_cast; nlinarith
    have h_log_Rk_pos : 0 < Real.log ((R ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; positivity
    have h_ll_le : Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ)) ≤
        Real.log 2 + Real.log (Real.log ((s k).card : ℝ)) := by
      calc
        Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))
          ≤ Real.log (2 * Real.log ((R ^ k : ℕ) : ℝ)) :=
            Real.log_le_log (by rw [Nat.cast_pow, Real.log_pow]; positivity) h_log_le
        _ = Real.log 2 + Real.log (Real.log ((R ^ k : ℕ) : ℝ)) :=
            Real.log_mul (by norm_num) h_log_Rk_pos.ne'
        _ ≤ Real.log 2 + Real.log (Real.log ((s k).card : ℝ)) :=
            add_le_add_right (Real.log_le_log h_log_Rk_pos
              (Real.log_le_log (by positivity) (by simpa [Nat.cast_pow] using h_mk_ge))) _
    have h_log2 : Real.log 2 ≤ η * Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hll_big hη0.le
      rwa [mul_div_cancel₀ _ hη0.ne'] at h1
    linarith
  filter_upwards [h_ae_freq, h_upper] with ω hω_freq hω_upper
  have h_upper_k : ∀ᶠ k : ℕ in atTop,
      |∑ i ∈ Finset.range (R ^ k), U i ω| ≤
        Real.sqrt 2 * Real.sqrt v * (1 + 1) *
          Real.sqrt ((R ^ k : ℝ) * Real.log (Real.log (R ^ k : ℝ))) := by
    filter_upwards [hpow_top.eventually hω_upper] with k hk
    simpa only [Nat.cast_pow] using hk
  have h_freq_comb : ∃ᶠ k : ℕ in atTop,
      (1 - ε) * Real.sqrt v *
        Real.sqrt (2 * ((R ^ (k + 1) : ℕ) : ℝ) * Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))) ≤
          ∑ i ∈ Finset.range (R ^ (k + 1)), U i ω := by
    refine (hω_freq.and_eventually (h_upper_k.and h_ratio_ll)).mono fun k hk ↦ ?_
    obtain ⟨hBk, hSk, hRk16, hmk16, hll_cmp⟩ := hk
    have h_split : ∑ i ∈ Finset.range (R ^ (k + 1)), U i ω =
        (∑ i ∈ Finset.range (R ^ k), U i ω) + B k ω := by
      have h1 := Finset.sum_Ico_consecutive (fun i ↦ U i ω) (Nat.zero_le (R ^ k))
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
      simpa only [Finset.range_eq_Ico, B, s] using h1.symm
    have hll_k1_pos : 0 < Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ)) :=
      lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le
        (hRk16.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))))
    have hll_mono : Real.log (Real.log (R ^ k : ℝ)) ≤
        Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ)) := by
      have hRk_ge3 : (3 : ℝ) ≤ (R ^ k : ℝ) := by exact_mod_cast (by omega : 3 ≤ R ^ k)
      have hle : (R ^ k : ℝ) ≤ ((R ^ (k + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_pow]; exact pow_le_pow_right₀ hR_gt_one.le (Nat.le_succ k)
      have hlog_pos : 0 < Real.log (R ^ k : ℝ) := Real.log_pos (by linarith)
      exact Real.log_le_log hlog_pos (Real.log_le_log (by linarith) hle)
    have h_Sk_le : |∑ i ∈ Finset.range (R ^ k), U i ω| ≤
        (η / 2) * Real.sqrt v *
          Real.sqrt (2 * ((R ^ (k + 1) : ℕ) : ℝ) *
            Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))) := by
      have h2_div : 2 / Real.sqrt (R : ℝ) ≤ η / 2 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hR_pos)]
        have hsq : (2 : ℝ) ^ 2 ≤ ((η / 2) * Real.sqrt (R : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hR_pos.le]
          have := mul_le_mul_of_nonneg_left hR_ge (sq_nonneg η)
          rw [mul_div_cancel₀ _ (sq_pos_of_pos hη0).ne'] at this
          linarith
        exact le_of_sq_le_sq hsq (by positivity)
      have hRk_eq : (R ^ k : ℝ) = ((R ^ (k + 1) : ℕ) : ℝ) / (R : ℝ) := by
        rw [Nat.cast_pow, pow_succ, mul_div_cancel_right₀ _ hR_pos.ne']
      have h_sqrt_Sk : Real.sqrt 2 * Real.sqrt v * (1 + 1) *
            Real.sqrt ((R ^ k : ℝ) * Real.log (Real.log (R ^ k : ℝ))) ≤
          (2 / Real.sqrt (R : ℝ)) * Real.sqrt v *
            Real.sqrt (2 * ((R ^ (k + 1) : ℕ) : ℝ) *
              Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))) := by
        have h_prod : (R ^ k : ℝ) * Real.log (Real.log (R ^ k : ℝ)) ≤
            (((R ^ (k + 1) : ℕ) : ℝ) *
              Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))) / (R : ℝ) := by
          calc
            (R ^ k : ℝ) * Real.log (Real.log (R ^ k : ℝ))
              ≤ (R ^ k : ℝ) * Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hll_mono (by positivity)
            _ = (((R ^ (k + 1) : ℕ) : ℝ) *
                  Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))) / (R : ℝ) := by
                rw [hRk_eq, div_mul_eq_mul_div]
        have h1 : Real.sqrt ((R ^ k : ℝ) * Real.log (Real.log (R ^ k : ℝ))) ≤
            Real.sqrt (((R ^ (k + 1) : ℕ) : ℝ) *
              Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))) / Real.sqrt (R : ℝ) := by
          rw [← Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) hll_k1_pos.le)]
          exact Real.sqrt_le_sqrt h_prod
        have h2 : Real.sqrt (2 * ((R ^ (k + 1) : ℕ) : ℝ) *
              Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))) =
            Real.sqrt 2 * Real.sqrt (((R ^ (k + 1) : ℕ) : ℝ) *
              Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))) := by
          rw [mul_assoc, Real.sqrt_mul (by norm_num)]
        rw [h2]
        have hnn : 0 ≤ Real.sqrt 2 * Real.sqrt v * 2 := by positivity
        calc
          Real.sqrt 2 * Real.sqrt v * (1 + 1) *
              Real.sqrt ((R ^ k : ℝ) * Real.log (Real.log (R ^ k : ℝ)))
            = (Real.sqrt 2 * Real.sqrt v * 2) *
                Real.sqrt ((R ^ k : ℝ) * Real.log (Real.log (R ^ k : ℝ))) := by ring
          _ ≤ (Real.sqrt 2 * Real.sqrt v * 2) *
                (Real.sqrt (((R ^ (k + 1) : ℕ) : ℝ) *
                  Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))) / Real.sqrt (R : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 hnn
          _ = (2 / Real.sqrt (R : ℝ)) * Real.sqrt v *
                (Real.sqrt 2 * Real.sqrt (((R ^ (k + 1) : ℕ) : ℝ) *
                  Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ)))) := by ring
      exact hSk.trans (h_sqrt_Sk.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2_div (Real.sqrt_nonneg v)) (Real.sqrt_nonneg _)))
    have h_Bk_ge : (1 - η) ^ 2 * Real.sqrt v *
        Real.sqrt (2 * ((R ^ (k + 1) : ℕ) : ℝ) * Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))) ≤
        B k ω := by
      have h_card_ge : (1 - η) * ((R ^ (k + 1) : ℕ) : ℝ) ≤ ((s k).card : ℝ) := by
        have h_1R : 1 - η ≤ 1 - 1 / (R : ℝ) := by
          have h1 : 1 / (R : ℝ) ≤ η ^ 2 / 16 := by
            rw [div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 16)]
            have := mul_le_mul_of_nonneg_left hR_ge (sq_nonneg η)
            rw [mul_div_cancel₀ _ (sq_pos_of_pos hη0).ne'] at this
            linarith
          nlinarith
        have h_eq : ((s k).card : ℝ) = (1 - 1 / (R : ℝ)) * ((R ^ (k + 1) : ℕ) : ℝ) := by
          rw [hs_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one,
            Nat.cast_pow, pow_succ]
          field_simp [hR_pos.ne']
        rw [h_eq]
        exact mul_le_mul_of_nonneg_right h_1R (Nat.cast_nonneg _)
      have h_inner : (1 - η) ^ 2 * (2 * v * ((R ^ (k + 1) : ℕ) : ℝ) *
            Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))) ≤
          2 * v * ((s k).card : ℝ) * Real.log (Real.log ((s k).card : ℝ)) := by
        have hprod := mul_le_mul h_card_ge hll_cmp (by positivity) (Nat.cast_nonneg _)
        have h2v : 0 ≤ 2 * v := by positivity
        nlinarith
      have h_sqrt_ge : (1 - η) * Real.sqrt v *
            Real.sqrt (2 * ((R ^ (k + 1) : ℕ) : ℝ) *
              Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))) ≤
          Real.sqrt (2 * v * ((s k).card : ℝ) * Real.log (Real.log ((s k).card : ℝ))) := by
        calc
          (1 - η) * Real.sqrt v *
              Real.sqrt (2 * ((R ^ (k + 1) : ℕ) : ℝ) *
                Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ)))
            = (1 - η) * Real.sqrt (2 * v * ((R ^ (k + 1) : ℕ) : ℝ) *
                Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))) := by
                have heq : 2 * v * ((R ^ (k + 1) : ℕ) : ℝ) *
                    Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ)) =
                    v * (2 * ((R ^ (k + 1) : ℕ) : ℝ) *
                      Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))) := by ring
                rw [heq, Real.sqrt_mul hv_pos.le]; ring
          _ = Real.sqrt ((1 - η) ^ 2 * (2 * v * ((R ^ (k + 1) : ℕ) : ℝ) *
                Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ)))) := by
                rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
          _ ≤ Real.sqrt (2 * v * ((s k).card : ℝ) * Real.log (Real.log ((s k).card : ℝ))) :=
                Real.sqrt_le_sqrt h_inner
      calc
        (1 - η) ^ 2 * Real.sqrt v *
            Real.sqrt (2 * ((R ^ (k + 1) : ℕ) : ℝ) *
              Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ)))
          = (1 - η) * ((1 - η) * Real.sqrt v *
              Real.sqrt (2 * ((R ^ (k + 1) : ℕ) : ℝ) *
                Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ)))) := by ring
        _ ≤ (1 - η) * Real.sqrt (2 * v * ((s k).card : ℝ) *
              Real.log (Real.log ((s k).card : ℝ))) :=
            mul_le_mul_of_nonneg_left h_sqrt_ge (by linarith)
        _ ≤ B k ω := hBk
    have h_coef : 1 - ε ≤ (1 - η) ^ 2 - η / 2 := by
      have : η ≤ ε / 8 := min_le_left _ _
      nlinarith
    have h_neg : -|∑ i ∈ Finset.range (R ^ k), U i ω| ≤ ∑ i ∈ Finset.range (R ^ k), U i ω :=
      neg_abs_le _
    rw [h_split]
    have h_nonneg : 0 ≤ Real.sqrt v * Real.sqrt (2 * ((R ^ (k + 1) : ℕ) : ℝ) *
        Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))) := by positivity
    nlinarith
  rw [Filter.frequently_atTop] at h_freq_comb ⊢
  intro N
  obtain ⟨K_N, hK_N⟩ := eventually_atTop.mp
    ((hpow_top.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop N)
  obtain ⟨k, hk_ge, hk_prop⟩ := h_freq_comb K_N
  exact ⟨R ^ (k + 1), hK_N k hk_ge, hk_prop⟩

end iIndepFun

end BoundedLowerLIL

end ProbabilityTheory
