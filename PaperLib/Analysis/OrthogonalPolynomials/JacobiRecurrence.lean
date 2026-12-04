module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Jacobi Weight Measure, Orthonormal Jacobi Polynomials, Recurrences, and Asymptotics

Builds the Jacobi weight measure `Polynomial.jacobiMeasure`, the orthonormal classical Jacobi
polynomials `Polynomial.orthonormalJacobiPoly`, Rodrigues' differentiation formula on `(-1, 1)`,
the symmetric three-term recurrence with explicit Szegő coefficients `orthonormalJacobiRecA` and
`orthonormalJacobiRecB`, the derivative three-term relation for `(1 - X ^ 2) * p_n'` with
coefficients `orthonormalJacobiDerivA`, `orthonormalJacobiDerivB`, and `orthonormalJacobiDerivC`,
and their exact large-degree asymptotics for all `-1 < α` and `-1 < β` (including the pole case
`α + β + 1 = 0`).

## Main declarations

* `Polynomial.jacobiMeasure`, `Polynomial.jacobiMeasure_def`,
  `Polynomial.isFiniteMeasure_jacobiMeasure`, `Polynomial.jacobiMeasure_compl_Icc`,
  `Polynomial.ae_mem_Icc_jacobiMeasure`, `Polynomial.integral_jacobiMeasure_eq_intervalIntegral`,
  `Polynomial.integrable_of_continuousOn_jacobiMeasure`, `Polynomial.integrable_pow_jacobiMeasure`,
  `Polynomial.integrable_eval_jacobiMeasure`, `Polynomial.memLp_two_eval_jacobiMeasure`.
* `Polynomial.orthonormalJacobiPoly`, `Polynomial.orthonormalJacobiPoly_def`,
  `Polynomial.orthonormalJacobiPoly_zero`, `Polynomial.natDegree_orthonormalJacobiPoly`,
  `Polynomial.orthonormalJacobiPoly_ne_zero`, `Polynomial.leadingCoeff_orthonormalJacobiPoly_eq`,
  `Polynomial.leadingCoeff_orthonormalJacobiPoly_pos`, `Polynomial.orthonormalJacobiPoly_ode`,
  `Polynomial.integral_orthonormalJacobiPoly_mul_intervalIntegral`,
  `Polynomial.integral_orthonormalJacobiPoly_mul_jacobiMeasure`,
  `Polynomial.integral_jacobiMeasure_eval_mul_orthonormalJacobiPoly_eq_zero`,
  `Polynomial.poly_eq_sum_orthonormalJacobiPoly`.
* `Polynomial.jacobiWeight_mul_jacobiPoly_eq_iteratedDeriv`.
* `Polynomial.orthonormalJacobiRecA`, `Polynomial.orthonormalJacobiRecA_def`,
  `Polynomial.orthonormalJacobiRecA_zero`, `Polynomial.orthonormalJacobiRecB`,
  `Polynomial.orthonormalJacobiRecB_def`, `Polynomial.X_mul_orthonormalJacobiPoly`,
  `Polynomial.orthonormalJacobiRecA_eq_leadingCoeff_div`, `Polynomial.orthonormalJacobiRecA_pos`,
  `Polynomial.orthonormalJacobiRecA_one`, `Polynomial.orthonormalJacobiRecA_eq`,
  `Polynomial.orthonormalJacobiRecB_zero`, `Polynomial.orthonormalJacobiRecB_eq`,
  `Polynomial.jacobiNormSq_pred_div_eq`, `Polynomial.tendsto_jacobiNormSq_pred_div`,
  `Polynomial.tendsto_orthonormalJacobiRecA`, `Polynomial.tendsto_orthonormalJacobiRecB`.
* `Polynomial.orthonormalJacobiDerivA`, `Polynomial.orthonormalJacobiDerivA_def`,
  `Polynomial.orthonormalJacobiDerivA_zero`, `Polynomial.orthonormalJacobiDerivB`,
  `Polynomial.orthonormalJacobiDerivB_def`, `Polynomial.orthonormalJacobiDerivB_zero`,
  `Polynomial.orthonormalJacobiDerivB_eq`, `Polynomial.orthonormalJacobiDerivC`,
  `Polynomial.orthonormalJacobiDerivC_def`, `Polynomial.orthonormalJacobiDerivC_zero`,
  `Polynomial.one_sub_X_sq_mul_derivative_orthonormalJacobiPoly`,
  `Polynomial.tendsto_orthonormalJacobiDerivA_div`, `Polynomial.tendsto_orthonormalJacobiDerivB`,
  `Polynomial.tendsto_orthonormalJacobiDerivC_div`.
* `Polynomial.orthonormalJacobiRecA_legendre_one`,
  `Polynomial.orthonormalJacobiRecA_chebyshev_one`,
  `Polynomial.orthonormalJacobiDeriv_legendre_one`,
  `Polynomial.orthonormalJacobiDerivB_one_zero_one`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Nat Topology

namespace Polynomial

section Helpers

private lemma factorial_mul_ringChoose (r : ℝ) (n : ℕ) :
    (n ! : ℝ) * Ring.choose (r + n - 1) n = (ascPochhammer ℝ n).eval r := by
  have h1 : (n ! : ℝ) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ascPochhammer_eval_pos_of_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma coeff_jacobiPoly_self_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < (jacobiPoly ℝ α β n).coeff n := by
  rw [coeff_jacobiPoly_self]
  refine div_pos ?_ (pow_pos two_pos n)
  cases n with
  | zero => simp
  | succ m =>
    have hmul := factorial_mul_ringChoose ((m + 1 : ℝ) + α + β + 1) (m + 1)
    rw [show ((m + 1 : ℝ) + α + β + 1) + ((m + 1 : ℕ) : ℝ) - 1 =
      α + β + 2 * ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hmul
    have hpos : 0 < (ascPochhammer ℝ (m + 1)).eval ((m + 1 : ℝ) + α + β + 1) :=
      ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m]) (m + 1)
    exact pos_of_mul_pos_right (hmul.symm ▸ hpos) (Nat.cast_pos.mpr (Nat.factorial_pos _)).le

private lemma measurable_jacobiWeight (α β : ℝ) : Measurable (jacobiWeight α β) := by
  have hfun : jacobiWeight α β = fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ β := by
    ext x; exact jacobiWeight_def α β x
  rw [hfun]
  exact ((continuous_const.sub continuous_id).measurable.pow_const α).mul
    ((continuous_const.add continuous_id).measurable.pow_const β)

private lemma ringChoose_mul_succ (r : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * Ring.choose r (m + 1) = r * Ring.choose (r - 1) m := by
  have h := Ring.choose_smul_choose r (show 1 ≤ m + 1 by omega)
  rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.add_sub_cancel] at h
  exact_mod_cast h

private lemma ringChoose_step_two (r : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * (r + 1 - m) * Ring.choose (r + 2) (m + 1) =
      (r + 2) * (r + 1) * Ring.choose r m := by
  have h1 := ringChoose_mul_succ (r + 2) m
  rw [show r + 2 - 1 = r + 1 by ring] at h1
  have h2 := Ring.choose_smul_choose (r + 1) (show m ≤ m + 1 by omega)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
    Ring.choose_one_right] at h2
  have h3 := ringChoose_mul_succ (r + 1) m
  rw [add_sub_cancel_right] at h3
  have h2' : ((m : ℝ) + 1) * Ring.choose (r + 1) (m + 1) =
      Ring.choose (r + 1) m * (r + 1 - m) := by exact_mod_cast h2
  calc ((m : ℝ) + 1) * (r + 1 - m) * Ring.choose (r + 2) (m + 1)
      = (r + 1 - m) * (((m : ℝ) + 1) * Ring.choose (r + 2) (m + 1)) := by ring
    _ = (r + 2) * (Ring.choose (r + 1) m * (r + 1 - m)) := by rw [h1]; ring
    _ = (r + 2) * (((m : ℝ) + 1) * Ring.choose (r + 1) (m + 1)) := by rw [h2']
    _ = (r + 2) * (r + 1) * Ring.choose r m := by rw [h3]; ring

private lemma coeff_X_sub_one_pow_pred (m : ℕ) :
    ((X - 1 : ℝ[X]) ^ (m + 1)).coeff m = -((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub, coeff_mul_X, ih]
    have hlead : ((X - 1 : ℝ[X]) ^ (m + 1)).coeff (m + 1) = 1 := by
      have hnd : ((X - C (1 : ℝ)) ^ (m + 1)).natDegree = m + 1 := by
        rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      rw [← map_one C]; nth_rw 2 [← hnd]
      exact ((monic_X_sub_C (1 : ℝ)).pow (m + 1)).coeff_natDegree
    rw [hlead]; push_cast; ring

private lemma coeff_jacobiPoly_pred_eq (α β : ℝ) (m : ℕ)
    (hden : 2 * ((m : ℝ) + 1) + α + β ≠ 0) :
    (jacobiPoly ℝ α β (m + 1)).coeff m =
      ((m : ℝ) + 1) * (α - β) / (2 * ((m : ℝ) + 1) + α + β) *
        (jacobiPoly ℝ α β (m + 1)).coeff (m + 1) := by
  have hdeg : ∀ j : ℕ,
      ((C (2 : ℝ)⁻¹ * (X - 1)) ^ j).degree ≤ (j : WithBot ℕ) := fun j ↦ by
    have h1 : (C (2 : ℝ)⁻¹ * (X - (1 : ℝ[X]))).degree ≤ 1 := by
      rw [← map_one C]
      refine (degree_mul_le _ _).trans ?_
      exact (add_le_add degree_C_le (degree_X_sub_C_le 1)).trans (by simp)
    simpa using (degree_pow_le _ j).trans (nsmul_le_nsmul_right h1 j)
  nth_rw 1 [jacobiPoly_eq_sum_sub_one]
  rw [finsetSum_coeff, sum_range_succ, sum_range_succ]
  have hlt : ∑ j ∈ range m,
      (C (Ring.choose (α + ((m + 1 : ℕ) : ℝ)) (m + 1 - j) *
        Ring.choose (((m + 1 : ℕ) : ℝ) + α + β + (j : ℝ)) j) *
        (C (2 : ℝ)⁻¹ * (X - 1)) ^ j).coeff m = 0 := by
    refine sum_eq_zero fun j hj ↦ coeff_eq_zero_of_degree_lt ?_
    refine lt_of_le_of_lt (degree_mul_le_of_le degree_C_le (hdeg j)) ?_
    simpa using WithBot.coe_lt_coe.mpr (mem_range.mp hj)
  have hlead_m : ((X - 1 : ℝ[X]) ^ m).coeff m = 1 := by
    have hnd : ((X - C (1 : ℝ)) ^ m).natDegree = m := by
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    rw [← map_one C]; nth_rw 2 [← hnd]
    exact ((monic_X_sub_C (1 : ℝ)).pow m).coeff_natDegree
  rw [hlt, zero_add, show m + 1 - m = 1 by omega, Nat.sub_self, Ring.choose_one_right,
    Ring.choose_zero_right, one_mul, mul_pow, mul_pow, ← map_pow, ← map_pow,
    coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul, hlead_m, mul_one,
    coeff_X_sub_one_pow_pred m, coeff_jacobiPoly_self]
  have harg1 : ((m + 1 : ℕ) : ℝ) + α + β + (m : ℝ) =
      α + β + 2 * ((m : ℝ) + 1) - 1 := by push_cast; ring
  have harg2 : ((m + 1 : ℕ) : ℝ) + α + β + ((m + 1 : ℕ) : ℝ) =
      α + β + 2 * ((m : ℝ) + 1) := by push_cast; ring
  rw [harg1, harg2]
  have hstep := ringChoose_mul_succ (α + β + 2 * ((m : ℝ) + 1)) m
  have hden' : α + β + 2 * ((m : ℝ) + 1) ≠ 0 := fun h ↦ hden (by linarith)
  have hch : Ring.choose (α + β + 2 * ((m : ℝ) + 1) - 1) m =
      ((m : ℝ) + 1) / (α + β + 2 * ((m : ℝ) + 1)) *
        Ring.choose (α + β + 2 * ((m : ℝ) + 1)) (m + 1) := by
    field_simp [hden']; linear_combination -hstep
  rw [hch]
  have hchoose_self :
      Ring.choose (α + β + 2 * ((m + 1 : ℕ) : ℝ)) (m + 1) =
        Ring.choose (α + β + 2 * ((m : ℝ) + 1)) (m + 1) := by
    push_cast; rfl
  rw [hchoose_self, inv_pow, inv_pow, pow_succ]
  have hc_fact :
      (α + ((m + 1 : ℕ) : ℝ)) * (((m : ℝ) + 1) / (α + β + 2 * ((m : ℝ) + 1)) *
          Ring.choose (α + β + 2 * ((m : ℝ) + 1)) (m + 1)) * (2 ^ m)⁻¹ +
        Ring.choose (α + β + 2 * ((m : ℝ) + 1)) (m + 1) *
          ((2 ^ m * 2)⁻¹ * -((m : ℝ) + 1)) =
      Ring.choose (α + β + 2 * ((m : ℝ) + 1)) (m + 1) * (2 ^ m)⁻¹ *
        ((α + ((m : ℝ) + 1)) * ((m : ℝ) + 1) / (α + β + 2 * ((m : ℝ) + 1)) -
          ((m : ℝ) + 1) / 2) := by
    push_cast; rw [mul_inv]; ring
  rw [hc_fact]
  have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  field_simp [hden, hden', h2m]
  ring

private lemma iteratedDeriv_rpow_of_pos (p : ℝ) :
    ∀ (k : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv k (fun t : ℝ ↦ t ^ p) x = (k ! : ℝ) * Ring.choose p k * x ^ (p - k) := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have hch : ((k + 1)! : ℝ) * Ring.choose p (k + 1) =
        (k ! : ℝ) * Ring.choose p k * (p - k) := by
      have h1 := factorial_mul_ringChoose (p - k) (k + 1)
      have h2 := factorial_mul_ringChoose (p - k + 1) k
      rw [show p - k + ((k + 1 : ℕ) : ℝ) - 1 = p by push_cast; ring] at h1
      rw [show p - k + 1 + k - 1 = p by ring] at h2
      rw [h1, ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
        ← h2]
      ring
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (eventually_gt_nhds hx) fun _ ht ↦ ih ht),
      ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _).deriv,
      show p - ((k + 1 : ℕ) : ℝ) = p - k - 1 by push_cast; ring, hch]
    ring

private lemma tendsto_linear_div_nat (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ (a * (n : ℝ) + b) / (n : ℝ)) atTop (𝓝 a) := by
  have h0 : Tendsto (fun n : ℕ ↦ b / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat b
  have h1 : Tendsto (fun n : ℕ ↦ a + b / (n : ℝ)) atTop (𝓝 (a + 0)) :=
    tendsto_const_nhds.add h0
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

end Helpers

section JacobiMeasure

/-- The Jacobi weight measure `w_{α, β}(x) dx` supported on `(-1, 1]`. -/
def jacobiMeasure (α β : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (-1 : ℝ) 1)).withDensity fun x ↦ ENNReal.ofReal (jacobiWeight α β x)

/-- Definitional expansion of `jacobiMeasure`. -/
theorem jacobiMeasure_def (α β : ℝ) :
    jacobiMeasure α β =
      (volume.restrict (Ioc (-1 : ℝ) 1)).withDensity
        fun x ↦ ENNReal.ofReal (jacobiWeight α β x) :=
  (rfl)

/-- For `-1 < α` and `-1 < β`, `jacobiMeasure α β` is a finite measure on `ℝ`. -/
theorem isFiniteMeasure_jacobiMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IsFiniteMeasure (jacobiMeasure α β) := by
  rw [jacobiMeasure_def]
  have hint : IntegrableOn (jacobiWeight α β) (Ioc (-1 : ℝ) 1) volume := by
    have h0 :=
      intervalIntegrable_jacobiWeight_mul hα hβ (f := fun _ ↦ (1 : ℝ)) continuousOn_const
    have h1 : (fun x ↦ (1 - x) ^ α * (1 + x) ^ β * (1 : ℝ)) = jacobiWeight α β := by
      ext x; rw [jacobiWeight_def, mul_one]
    rw [h1] at h0
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp h0
  exact isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral

/-- The Jacobi weight measure assigns zero mass to the complement of `[-1, 1]`. -/
@[simp, grind =]
theorem jacobiMeasure_compl_Icc (α β : ℝ) :
    jacobiMeasure α β (Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [jacobiMeasure_def, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_measure_zero _ _ ?_
  rw [Measure.restrict_apply measurableSet_Icc.compl]
  have hsub : (Icc (-1 : ℝ) 1)ᶜ ∩ Ioc (-1 : ℝ) 1 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_Icc, Set.mem_Ioc, mem_empty_iff_false,
      iff_false]
    rintro ⟨hnot, hlo, hhi⟩
    exact hnot ⟨hlo.le, hhi⟩
  rw [hsub, measure_empty]

/-- Almost every point with respect to `jacobiMeasure α β` lies in `[-1, 1]`. -/
theorem ae_mem_Icc_jacobiMeasure (α β : ℝ) :
    ∀ᵐ x ∂(jacobiMeasure α β), x ∈ Icc (-1 : ℝ) 1 := by
  rw [ae_iff]
  exact jacobiMeasure_compl_Icc α β

/-- Bochner integration against `jacobiMeasure α β` coincides with the weighted interval integral
on `[-1, 1]` for every function `f : ℝ → ℝ`. -/
theorem integral_jacobiMeasure_eq_intervalIntegral (α β : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(jacobiMeasure α β) = ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * f x := by
  rw [jacobiMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_jacobiWeight α β).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (jacobiWeight_nonneg α β (Ioc_subset_Icc_self hx))]

/-- Every function continuous on `[-1, 1]` is integrable with respect to `jacobiMeasure α β` for
`-1 < α` and `-1 < β`. -/
theorem integrable_of_continuousOn_jacobiMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    Integrable f (jacobiMeasure α β) := by
  have : IsFiniteMeasure (jacobiMeasure α β) := isFiniteMeasure_jacobiMeasure hα hβ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have haesm : AEStronglyMeasurable f (jacobiMeasure α β) := by
    refine AEStronglyMeasurable.congr (f := indicator (Icc (-1 : ℝ) 1) f) ?_ ?_
    · exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
        (hf.aestronglyMeasurable measurableSet_Icc)
    · filter_upwards [ae_mem_Icc_jacobiMeasure α β] with x hx
      simp [hx]
  refine Integrable.of_bound haesm C ?_
  filter_upwards [ae_mem_Icc_jacobiMeasure α β] with x hx
  exact hC x hx

/-- Monomials `x ↦ x ^ k` are integrable with respect to `jacobiMeasure α β` for `-1 < α`,
`-1 < β`. -/
theorem integrable_pow_jacobiMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (jacobiMeasure α β) :=
  integrable_of_continuousOn_jacobiMeasure hα hβ (continuous_pow k).continuousOn

/-- Every polynomial evaluation `x ↦ p.eval x` is integrable with respect to `jacobiMeasure α β`
for `-1 < α`, `-1 < β`. -/
theorem integrable_eval_jacobiMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ p.eval x) (jacobiMeasure α β) :=
  integrable_of_continuousOn_jacobiMeasure hα hβ p.continuous.continuousOn

/-- Every polynomial evaluation `x ↦ p.eval x` belongs to `L²(jacobiMeasure α β)` for
`-1 < α` and `-1 < β`. -/
theorem memLp_two_eval_jacobiMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (p : ℝ[X]) :
    MemLp (fun x : ℝ ↦ p.eval x) 2 (jacobiMeasure α β) := by
  have : IsFiniteMeasure (jacobiMeasure α β) := isFiniteMeasure_jacobiMeasure hα hβ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn p.continuous.continuousOn
  refine MemLp.of_bound p.continuous.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Icc_jacobiMeasure α β] with x hx
  exact hC x hx

end JacobiMeasure

section OrthonormalJacobi

/-- The `n`-th orthonormal classical Jacobi polynomial
`p_n^{(α, β)}(X) = (jacobiNormSq α β n) ^ (-1/2) * P_n^{(α, β)}(X)`. -/
def orthonormalJacobiPoly (α β : ℝ) (n : ℕ) : ℝ[X] :=
  C (Real.sqrt (jacobiNormSq α β n))⁻¹ * jacobiPoly ℝ α β n

/-- Definitional expansion of `orthonormalJacobiPoly`. -/
theorem orthonormalJacobiPoly_def (α β : ℝ) (n : ℕ) :
    orthonormalJacobiPoly α β n =
      C (Real.sqrt (jacobiNormSq α β n))⁻¹ * jacobiPoly ℝ α β n :=
  (rfl)

/-- Degree-zero orthonormal Jacobi polynomial is constant `(Real.sqrt (jacobiNormSq α β 0))⁻¹`.
-/
@[simp, grind =]
theorem orthonormalJacobiPoly_zero (α β : ℝ) :
    orthonormalJacobiPoly α β 0 = C (Real.sqrt (jacobiNormSq α β 0))⁻¹ := by
  rw [orthonormalJacobiPoly_def, jacobiPoly_zero, mul_one]

/-- Exact degree `natDegree (orthonormalJacobiPoly α β n) = n` for `-1 < α`, `-1 < β`. -/
theorem natDegree_orthonormalJacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (orthonormalJacobiPoly α β n).natDegree = n := by
  rw [orthonormalJacobiPoly_def, natDegree_C_mul
    (inv_ne_zero (Real.sqrt_pos.mpr (jacobiNormSq_pos hα hβ n)).ne'),
    natDegree_jacobiPoly_of_gt_neg_one hα hβ n]

/-- Nonvanishing of `orthonormalJacobiPoly α β n` for `-1 < α`, `-1 < β`. -/
theorem orthonormalJacobiPoly_ne_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    orthonormalJacobiPoly α β n ≠ 0 := by
  rw [orthonormalJacobiPoly_def]
  refine mul_ne_zero (C_ne_zero.mpr (inv_ne_zero ?_)) (jacobiPoly_ne_zero_of_gt_neg_one hα β n)
  exact (Real.sqrt_pos.mpr (jacobiNormSq_pos hα hβ n)).ne'

/-- Explicit leading coefficient of `orthonormalJacobiPoly α β n` for `-1 < α`, `-1 < β`. -/
theorem leadingCoeff_orthonormalJacobiPoly_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    (orthonormalJacobiPoly α β n).leadingCoeff =
      (Real.sqrt (jacobiNormSq α β n))⁻¹ * (jacobiPoly ℝ α β n).coeff n := by
  rw [leadingCoeff, natDegree_orthonormalJacobiPoly hα hβ n, orthonormalJacobiPoly_def,
    coeff_C_mul]

/-- Positivity of the leading coefficient of `orthonormalJacobiPoly α β n` for `-1 < α`,
`-1 < β`. -/
theorem leadingCoeff_orthonormalJacobiPoly_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    0 < (orthonormalJacobiPoly α β n).leadingCoeff := by
  rw [leadingCoeff_orthonormalJacobiPoly_eq hα hβ n]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (jacobiNormSq_pos hα hβ n)))
    (coeff_jacobiPoly_self_pos hα hβ n)

/-- **Jacobi differential equation** for `orthonormalJacobiPoly α β n`. -/
theorem orthonormalJacobiPoly_ode (α β : ℝ) (n : ℕ) :
    (1 - X ^ 2) * (orthonormalJacobiPoly α β n).derivative.derivative +
      (C (β - α) - C (α + β + 2) * X) * (orthonormalJacobiPoly α β n).derivative +
      C ((n : ℝ) * ((n : ℝ) + α + β + 1)) * orthonormalJacobiPoly α β n = 0 := by
  have h := congrArg (C (Real.sqrt (jacobiNormSq α β n))⁻¹ * ·) (jacobiPoly_ode ℝ α β n)
  simp only [mul_zero] at h
  rw [orthonormalJacobiPoly_def, derivative_C_mul, derivative_C_mul]
  linear_combination h

/-- Interval-integral orthonormality of `orthonormalJacobiPoly` on `[-1, 1]` against
`jacobiWeight α β` for `-1 < α`, `-1 < β`. -/
theorem integral_orthonormalJacobiPoly_mul_intervalIntegral {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, jacobiWeight α β x *
        (orthonormalJacobiPoly α β m).eval x * (orthonormalJacobiPoly α β n).eval x =
      if m = n then 1 else 0 := by
  have hfun : (fun x : ℝ ↦ jacobiWeight α β x *
        (orthonormalJacobiPoly α β m).eval x * (orthonormalJacobiPoly α β n).eval x) =
      fun x : ℝ ↦
        ((Real.sqrt (jacobiNormSq α β m))⁻¹ * (Real.sqrt (jacobiNormSq α β n))⁻¹) *
          ((1 - x) ^ α * (1 + x) ^ β * (jacobiPoly ℝ α β m).eval x *
            (jacobiPoly ℝ α β n).eval x) := by
    ext x
    simp only [orthonormalJacobiPoly_def, jacobiWeight_def, eval_mul, eval_C]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]
  split_ifs with hmn
  · subst hmn
    have hsq : ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β *
          (jacobiPoly ℝ α β m).eval x * (jacobiPoly ℝ α β m).eval x =
        jacobiNormSq α β m := by
      rw [jacobiNormSq_def]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [jacobiWeight_def, sq]; ring
    rw [hsq, ← mul_inv, Real.mul_self_sqrt (jacobiNormSq_pos hα hβ m).le,
      inv_mul_cancel₀ (jacobiNormSq_ne_zero hα hβ m)]
  · rw [integral_jacobiPoly_mul_eq_zero hα hβ hmn, mul_zero]

/-- Orthonormality of `orthonormalJacobiPoly` with respect to `jacobiMeasure α β` for `-1 < α`
and `-1 < β`. -/
theorem integral_orthonormalJacobiPoly_mul_jacobiMeasure {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (m n : ℕ) :
    ∫ x, (orthonormalJacobiPoly α β m).eval x * (orthonormalJacobiPoly α β n).eval x
      ∂(jacobiMeasure α β) = if m = n then 1 else 0 := by
  rw [integral_jacobiMeasure_eq_intervalIntegral]
  have hfun : (fun x : ℝ ↦ jacobiWeight α β x *
      ((orthonormalJacobiPoly α β m).eval x * (orthonormalJacobiPoly α β n).eval x)) =
      fun x : ℝ ↦ jacobiWeight α β x *
        (orthonormalJacobiPoly α β m).eval x * (orthonormalJacobiPoly α β n).eval x := by
    ext x; ring
  rw [hfun, integral_orthonormalJacobiPoly_mul_intervalIntegral hα hβ m n]

/-- Orthogonality of `orthonormalJacobiPoly α β n` against any polynomial of degree `< n` with
respect to `jacobiMeasure α β`. -/
theorem integral_jacobiMeasure_eval_mul_orthonormalJacobiPoly_eq_zero {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (n : ℕ) {q : ℝ[X]} (hq : q.degree < (n : WithBot ℕ)) :
    ∫ x, q.eval x * (orthonormalJacobiPoly α β n).eval x ∂(jacobiMeasure α β) = 0 := by
  rw [integral_jacobiMeasure_eq_intervalIntegral]
  have hfun : (fun x : ℝ ↦
        jacobiWeight α β x * (q.eval x * (orthonormalJacobiPoly α β n).eval x)) =
      fun x : ℝ ↦ (Real.sqrt (jacobiNormSq α β n))⁻¹ *
        ((1 - x) ^ α * (1 + x) ^ β * q.eval x * (jacobiPoly ℝ α β n).eval x) := by
    ext x
    simp only [orthonormalJacobiPoly_def, jacobiWeight_def, eval_mul, eval_C]
    ring
  rw [hfun, intervalIntegral.integral_const_mul,
    integral_jacobiWeight_mul_poly_eq_zero hα hβ n hq, mul_zero]

/-- Fourier–Jacobi expansion of any polynomial `p : ℝ[X]` of degree `< n` in the orthonormal
basis `orthonormalJacobiPoly α β k` (`k ∈ range n`). -/
theorem poly_eq_sum_orthonormalJacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    {p : ℝ[X]} (hp : p.degree < (n : ℕ)) :
    p = ∑ k ∈ range n,
      C (∫ x, p.eval x * (orthonormalJacobiPoly α β k).eval x ∂(jacobiMeasure α β)) *
        orthonormalJacobiPoly α β k := by
  conv_lhs => rw [poly_eq_sum_jacobiPoly hα hβ n hp]
  rw [Fin.sum_univ_eq_sum_range (f := fun k : ℕ ↦
    C ((jacobiNormSq α β k)⁻¹ *
      ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * p.eval x * (jacobiPoly ℝ α β k).eval x) *
      jacobiPoly ℝ α β k)]
  refine sum_congr rfl fun k _ ↦ ?_
  have hpos : 0 < jacobiNormSq α β k := jacobiNormSq_pos hα hβ k
  have hsq : Real.sqrt (jacobiNormSq α β k) * Real.sqrt (jacobiNormSq α β k) =
      jacobiNormSq α β k := Real.mul_self_sqrt hpos.le
  rw [integral_jacobiMeasure_eq_intervalIntegral]
  have hfun : (fun x : ℝ ↦
        jacobiWeight α β x * (p.eval x * (orthonormalJacobiPoly α β k).eval x)) =
      fun x : ℝ ↦ (Real.sqrt (jacobiNormSq α β k))⁻¹ *
        (jacobiWeight α β x * p.eval x * (jacobiPoly ℝ α β k).eval x) := by
    ext x
    simp only [orthonormalJacobiPoly_def, eval_mul, eval_C]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, orthonormalJacobiPoly_def, ← mul_assoc,
    ← C_mul]
  congr 1
  congr 1
  rw [mul_right_comm, ← mul_inv, hsq]

private lemma integral_jacobiMeasure_eval_mul_orthonormalJacobiPoly_of_natDegree_le
    {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ n) :
    ∫ x, q.eval x * (orthonormalJacobiPoly α β n).eval x ∂(jacobiMeasure α β) =
      q.coeff n / (orthonormalJacobiPoly α β n).leadingCoeff := by
  let P := orthonormalJacobiPoly α β n
  have hPnd : P.natDegree = n := natDegree_orthonormalJacobiPoly hα hβ n
  have hPlc : P.leadingCoeff ≠ 0 := (leadingCoeff_orthonormalJacobiPoly_pos hα hβ n).ne'
  let c : ℝ := q.coeff n / P.leadingCoeff
  let r : ℝ[X] := q - C c * P
  have hr_deg : r.degree < (n : WithBot ℕ) := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hr_le : r.natDegree ≤ n :=
        (natDegree_sub_le q (C c * P)).trans (max_le hq ((natDegree_C_mul_le c P).trans hPnd.le))
      have hr_coeff : r.coeff n = 0 := by
        dsimp only [r, c]
        rw [coeff_sub, coeff_C_mul, ← hPnd, ← leadingCoeff, div_mul_cancel₀ _ hPlc, sub_self]
      have hr_lt : r.natDegree < n := lt_of_le_of_ne hr_le fun heq ↦
        leadingCoeff_ne_zero.mpr hr0 (by rw [leadingCoeff, heq]; exact hr_coeff)
      rw [degree_eq_natDegree hr0]
      exact WithBot.coe_lt_coe.mpr hr_lt
  have hsplit : (fun x : ℝ ↦ q.eval x * P.eval x) =
      fun x : ℝ ↦ r.eval x * P.eval x + c * (P.eval x * P.eval x) := by
    ext x
    simp only [r, eval_sub, eval_mul, eval_C]
    ring
  rw [hsplit, integral_add
    (integrable_eval_jacobiMeasure hα hβ (r * P) |>.congr (ae_of_all _ fun _ ↦ eval_mul))
    ((integrable_eval_jacobiMeasure hα hβ (P * P) |>.congr
      (ae_of_all _ fun _ ↦ eval_mul)).const_mul c),
    integral_jacobiMeasure_eval_mul_orthonormalJacobiPoly_eq_zero hα hβ n hr_deg, zero_add,
    integral_const_mul, integral_orthonormalJacobiPoly_mul_jacobiMeasure hα hβ n n,
    ite_eq_left rfl, mul_one]

end OrthonormalJacobi

section Rodrigues

/-- **Rodrigues' differentiation formula** for classical Jacobi polynomials on `(-1, 1)`, valid
for all real parameters `α β : ℝ`:
`w_{α, β}(x) * P_n^{(α, β)}(x) = ((-1)^n / (2^n * n!)) * d^n/dx^n [(1-x)^(α+n) (1+x)^(β+n)]`.
-/
theorem jacobiWeight_mul_jacobiPoly_eq_iteratedDeriv (α β : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    jacobiWeight α β x * (jacobiPoly ℝ α β n).eval x =
      (-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (n ! : ℝ)) *
        iteratedDeriv n (fun t : ℝ ↦ (1 - t) ^ (α + n) * (1 + t) ^ (β + n)) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hf : ContDiffAt ℝ n (fun t : ℝ ↦ (1 - t) ^ (α + n)) x :=
    ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne h1x.ne').of_le le_top
  have hg : ContDiffAt ℝ n (fun t : ℝ ↦ (1 + t) ^ (β + n)) x :=
    ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne hx1.ne').of_le le_top
  have hiter : iteratedDeriv n (fun t : ℝ ↦ (1 - t) ^ (α + n) * (1 + t) ^ (β + n)) x =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ n * (n ! : ℝ) * jacobiWeight α β x *
        (jacobiPoly ℝ α β n).eval x := by
    rw [show (fun t : ℝ ↦ (1 - t) ^ (α + n) * (1 + t) ^ (β + n)) =
        (fun t : ℝ ↦ (1 - t) ^ (α + n)) * (fun t : ℝ ↦ (1 + t) ^ (β + n)) by rfl,
      iteratedDeriv_mul hf hg, jacobiPoly_def, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hdf : iteratedDeriv k (fun t : ℝ ↦ (1 - t) ^ (α + n)) x =
        (-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose (α + n) k *
          (1 - x) ^ α * (1 - x) ^ (n - k) := by
      rw [congrFun (iteratedDeriv_comp_const_sub (n := k) (f := fun u : ℝ ↦ u ^ (α + n)) 1) x,
        iteratedDeriv_rpow_of_pos (α + n) k h1x,
        show (1 - x) ^ (α + (n : ℝ) - k) = (1 - x) ^ α * (1 - x) ^ (n - k) by
          rw [← Real.rpow_natCast (1 - x) (n - k), ← Real.rpow_add h1x]
          congr 1; rw [Nat.cast_sub hkn]; ring]
      ring
    have hdg : iteratedDeriv (n - k) (fun t : ℝ ↦ (1 + t) ^ (β + n)) x =
        ((n - k)! : ℝ) * Ring.choose (β + n) (n - k) * (1 + x) ^ β * (1 + x) ^ k := by
      have hadd : (fun t : ℝ ↦ (1 + t) ^ (β + n)) = fun t : ℝ ↦ (t + 1) ^ (β + n) := by
        ext t; rw [add_comm]
      rw [hadd, congrFun (iteratedDeriv_comp_add_const (n := n - k)
          (f := fun u : ℝ ↦ u ^ (β + n)) 1) x,
        add_comm x 1, iteratedDeriv_rpow_of_pos (β + n) (n - k) hx1,
        show (1 + x) ^ (β + (n : ℝ) - ((n - k : ℕ) : ℝ)) = (1 + x) ^ β * (1 + x) ^ k by
          rw [← Real.rpow_natCast (1 + x) k, ← Real.rpow_add hx1]
          congr 1; rw [Nat.cast_sub hkn]; ring]
      ring
    have hchoose : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hpow2 : (2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ (n - k) * (2 : ℝ)⁻¹ ^ k) = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hkn, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    have hsign : (1 - x) ^ (n - k) = (-1 : ℝ) ^ (n - k) * (x - 1) ^ (n - k) := by
      rw [← mul_pow]; congr 1; ring
    have hneg : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [hdf, hdg, jacobiWeight_def, hsign]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one,
      mul_pow, add_comm x 1]
    set P_k := (1 - x) ^ α * (1 + x) ^ β *
      (Ring.choose (α + n) k * Ring.choose (β + n) (n - k) * ((x - 1) ^ (n - k) * (1 + x) ^ k))
    calc (n.choose k : ℝ) * ((-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose (α + n) k *
            (1 - x) ^ α * ((-1 : ℝ) ^ (n - k) * (x - 1) ^ (n - k))) *
          (((n - k)! : ℝ) * Ring.choose (β + n) (n - k) * (1 + x) ^ β * (1 + x) ^ k)
        = (((-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - k)) *
            ((n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ))) * P_k := by dsimp [P_k]; ring
      _ = ((-1 : ℝ) ^ n * (n ! : ℝ)) * P_k *
            ((2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ (n - k) * (2 : ℝ)⁻¹ ^ k)) := by
          rw [hneg, hchoose, hpow2, mul_one]
      _ = _ := by dsimp [P_k]; ring
  rw [hiter]
  have hsign2 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hfne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [h2ne, hfne]
  linear_combination -(jacobiWeight α β x * (jacobiPoly ℝ α β n).eval x) * hsign2

end Rodrigues

section ThreeTermRecurrence

/-- Off-diagonal symmetric three-term recurrence coefficient `a_n` of `orthonormalJacobiPoly`,
defined as `0` at `n = 0` and `∫ x * p_n(x) * p_{n-1}(x) dμ_{α, β}` for `n ≥ 1`. -/
def orthonormalJacobiRecA (α β : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else ∫ x, x * (orthonormalJacobiPoly α β n).eval x *
    (orthonormalJacobiPoly α β (n - 1)).eval x ∂(jacobiMeasure α β)

/-- Definitional expansion of `orthonormalJacobiRecA`. -/
theorem orthonormalJacobiRecA_def (α β : ℝ) (n : ℕ) :
    orthonormalJacobiRecA α β n =
      if n = 0 then 0
      else ∫ x, x * (orthonormalJacobiPoly α β n).eval x *
        (orthonormalJacobiPoly α β (n - 1)).eval x ∂(jacobiMeasure α β) :=
  (rfl)

/-- Vanishing boundary value `orthonormalJacobiRecA α β 0 = 0`. -/
@[simp, grind =]
theorem orthonormalJacobiRecA_zero (α β : ℝ) : orthonormalJacobiRecA α β 0 = 0 := by
  simp [orthonormalJacobiRecA_def]

/-- Diagonal three-term recurrence coefficient `b_n = ∫ x * p_n(x)^2 dμ_{α, β}` of
`orthonormalJacobiPoly`. -/
def orthonormalJacobiRecB (α β : ℝ) (n : ℕ) : ℝ :=
  ∫ x, x * ((orthonormalJacobiPoly α β n).eval x) ^ 2 ∂(jacobiMeasure α β)

/-- Definitional expansion of `orthonormalJacobiRecB`. -/
theorem orthonormalJacobiRecB_def (α β : ℝ) (n : ℕ) :
    orthonormalJacobiRecB α β n =
      ∫ x, x * ((orthonormalJacobiPoly α β n).eval x) ^ 2 ∂(jacobiMeasure α β) :=
  (rfl)

/-- **Classical symmetric three-term recurrence** for orthonormal Jacobi polynomials for `-1 < α`
and `-1 < β`:
`X * p_n = a_{n + 1} * p_{n + 1} + b_n * p_n + (if n = 0 then 0 else a_n * p_{n - 1})`. -/
theorem X_mul_orthonormalJacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    X * orthonormalJacobiPoly α β n =
      C (orthonormalJacobiRecA α β (n + 1)) * orthonormalJacobiPoly α β (n + 1) +
        C (orthonormalJacobiRecB α β n) * orthonormalJacobiPoly α β n +
        (if n = 0 then 0 else
          C (orthonormalJacobiRecA α β n) * orthonormalJacobiPoly α β (n - 1)) := by
  have hdeg : (X * orthonormalJacobiPoly α β n).degree < ((n + 2 : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_X, degree_eq_natDegree (orthonormalJacobiPoly_ne_zero hα hβ n),
      natDegree_orthonormalJacobiPoly hα hβ n]
    exact_mod_cast (by omega : 1 + n < n + 2)
  rw [poly_eq_sum_orthonormalJacobiPoly hα hβ (n + 2) hdeg, sum_range_succ, sum_range_succ]
  have htop : ∫ x, (X * orthonormalJacobiPoly α β n).eval x *
      (orthonormalJacobiPoly α β (n + 1)).eval x ∂(jacobiMeasure α β) =
      orthonormalJacobiRecA α β (n + 1) := by
    rw [orthonormalJacobiRecA_def, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [eval_mul, eval_X]; ring
  have hmid : ∫ x, (X * orthonormalJacobiPoly α β n).eval x *
      (orthonormalJacobiPoly α β n).eval x ∂(jacobiMeasure α β) =
      orthonormalJacobiRecB α β n := by
    rw [orthonormalJacobiRecB_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [eval_mul, eval_X, sq]; ring
  rw [htop, hmid]
  cases n with
  | zero => simp; ring
  | succ m =>
    rw [sum_range_succ]
    have hlow : ∑ k ∈ range m,
        C (∫ x, (X * orthonormalJacobiPoly α β (m + 1)).eval x *
          (orthonormalJacobiPoly α β k).eval x ∂(jacobiMeasure α β)) *
          orthonormalJacobiPoly α β k = 0 := by
      refine sum_eq_zero fun k hk ↦ ?_
      have hkm : k < m := mem_range.mp hk
      have hqdeg : (X * orthonormalJacobiPoly α β k).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
        rw [degree_mul, degree_X, degree_eq_natDegree (orthonormalJacobiPoly_ne_zero hα hβ k),
          natDegree_orthonormalJacobiPoly hα hβ k]
        exact_mod_cast (by omega : 1 + k < m + 1)
      have hz : ∫ x, (X * orthonormalJacobiPoly α β (m + 1)).eval x *
          (orthonormalJacobiPoly α β k).eval x ∂(jacobiMeasure α β) = 0 := by
        have hcongr : (fun x : ℝ ↦ (X * orthonormalJacobiPoly α β (m + 1)).eval x *
            (orthonormalJacobiPoly α β k).eval x) =
            fun x : ℝ ↦ (X * orthonormalJacobiPoly α β k).eval x *
              (orthonormalJacobiPoly α β (m + 1)).eval x := by
          ext x; simp only [eval_mul, eval_X]; ring
        rw [hcongr]
        exact integral_jacobiMeasure_eval_mul_orthonormalJacobiPoly_eq_zero hα hβ (m + 1) hqdeg
      rw [hz, map_zero, zero_mul]
    have hsub : ∫ x, (X * orthonormalJacobiPoly α β (m + 1)).eval x *
        (orthonormalJacobiPoly α β m).eval x ∂(jacobiMeasure α β) =
        orthonormalJacobiRecA α β (m + 1) := by
      rw [orthonormalJacobiRecA_def, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [eval_mul, eval_X, mul_comm]
    rw [hlow, zero_add, hsub, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    ring

/-- Leading-coefficient ratio `a_n = κ_{n - 1} / κ_n` for `1 ≤ n`, `-1 < α`, `-1 < β`. -/
theorem orthonormalJacobiRecA_eq_leadingCoeff_div {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 1 ≤ n) :
    orthonormalJacobiRecA α β n =
      (orthonormalJacobiPoly α β (n - 1)).leadingCoeff /
        (orthonormalJacobiPoly α β n).leadingCoeff := by
  have hn0 : n ≠ 0 := by omega
  rw [orthonormalJacobiRecA_def, ite_eq_right hn0]
  have hcongr : (fun x : ℝ ↦ x * (orthonormalJacobiPoly α β n).eval x *
        (orthonormalJacobiPoly α β (n - 1)).eval x) =
      fun x : ℝ ↦ (X * orthonormalJacobiPoly α β (n - 1)).eval x *
        (orthonormalJacobiPoly α β n).eval x := by
    ext x; simp only [eval_mul, eval_X]; ring
  have hdeg : (X * orthonormalJacobiPoly α β (n - 1)).natDegree ≤ n := by
    rw [natDegree_X_mul (orthonormalJacobiPoly_ne_zero hα hβ (n - 1)),
      natDegree_orthonormalJacobiPoly hα hβ (n - 1)]
    omega
  rw [hcongr, integral_jacobiMeasure_eval_mul_orthonormalJacobiPoly_of_natDegree_le hα hβ hdeg]
  cases n with
  | zero => exact absurd rfl hn0
  | succ m =>
    rw [Nat.add_sub_cancel, coeff_X_mul]
    simp only [leadingCoeff, natDegree_orthonormalJacobiPoly hα hβ]

/-- Strict positivity `0 < orthonormalJacobiRecA α β n` for `1 ≤ n`, `-1 < α`, `-1 < β`. -/
theorem orthonormalJacobiRecA_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < orthonormalJacobiRecA α β n := by
  rw [orthonormalJacobiRecA_eq_leadingCoeff_div hα hβ hn]
  exact div_pos (leadingCoeff_orthonormalJacobiPoly_pos hα hβ (n - 1))
    (leadingCoeff_orthonormalJacobiPoly_pos hα hβ n)

/-- Exact closed form of `orthonormalJacobiRecA α β 1`, valid unconditionally for `-1 < α`,
`-1 < β` (including at `α + β + 1 = 0`). -/
theorem orthonormalJacobiRecA_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    orthonormalJacobiRecA α β 1 =
      2 / (α + β + 2) * Real.sqrt ((α + 1) * (β + 1) / (α + β + 3)) := by
  rw [orthonormalJacobiRecA_eq_leadingCoeff_div hα hβ le_rfl, Nat.sub_self,
    leadingCoeff_orthonormalJacobiPoly_eq hα hβ 0,
    leadingCoeff_orthonormalJacobiPoly_eq hα hβ 1,
    jacobiPoly_zero, AddMonoidAlgebra.coeff_one_zero, jacobiPoly_one]
  have hc1 : (C ((α + β + 2) / 2) * X + C ((α - β) / 2)).coeff 1 = (α + β + 2) / 2 := by simp
  rw [hc1]
  have h0 : 0 < jacobiNormSq α β 0 := jacobiNormSq_pos hα hβ 0
  have h1 : 0 < jacobiNormSq α β 1 := jacobiNormSq_pos hα hβ 1
  have hratio : jacobiNormSq α β 1 / jacobiNormSq α β 0 =
      (α + 1) * (β + 1) / (α + β + 3) := by
    rw [jacobiNormSq_eq hα hβ 1 (Or.inl one_ne_zero), jacobiNormSq_zero_eq hα hβ,
      ProbabilityTheory.beta]
    have hΓα : Real.Gamma ((1 : ℝ) + α + 1) = (α + 1) * Real.Gamma (α + 1) := by
      rw [show (1 : ℝ) + α + 1 = (α + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
    have hΓβ : Real.Gamma ((1 : ℝ) + β + 1) = (β + 1) * Real.Gamma (β + 1) := by
      rw [show (1 : ℝ) + β + 1 = (β + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
    have hΓαβ : Real.Gamma ((1 : ℝ) + α + β + 1) = Real.Gamma (α + 1 + (β + 1)) := by
      congr 1; ring
    have h2pos : (0 : ℝ) < 2 ^ (α + β + 1) := Real.rpow_pos_of_pos two_pos _
    have hΓ1 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓ2 : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓ3 : Real.Gamma (α + 1 + (β + 1)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    simp only [Nat.cast_one, Nat.factorial_one, mul_one]
    have hden2 : (2 : ℝ) + α + β + 1 = α + β + 3 := by ring
    rw [hΓα, hΓβ, hΓαβ, hden2]
    field_simp [h2pos.ne', hΓ1, hΓ2, hΓ3, (by linarith : α + β + 3 ≠ 0)]
  rw [← hratio, Real.sqrt_div h1.le]
  have hs0 : Real.sqrt (jacobiNormSq α β 0) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
  have hs1 : Real.sqrt (jacobiNormSq α β 1) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hd : α + β + 2 ≠ 0 := by linarith
  field_simp [hs0, hs1, hd]

/-- Exact norm-square ratio `h_{n - 1} / h_n` for `2 ≤ n`, `-1 < α`, `-1 < β`. -/
theorem jacobiNormSq_pred_div_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 2 ≤ n) :
    jacobiNormSq α β (n - 1) / jacobiNormSq α β n =
      (2 * (n : ℝ) + α + β + 1) * ((n : ℝ) + α + β) * (n : ℝ) /
        ((2 * (n : ℝ) + α + β - 1) * ((n : ℝ) + α) * ((n : ℝ) + β)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hm_ne : m ≠ 0 := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  rw [Nat.add_sub_cancel, jacobiNormSq_eq hα hβ m (Or.inl hm_ne),
    jacobiNormSq_eq hα hβ (m + 1) (Or.inl (Nat.succ_ne_zero m))]
  have hΓα : Real.Gamma (((m + 1 : ℕ) : ℝ) + α + 1) =
      ((m : ℝ) + α + 1) * Real.Gamma ((m : ℝ) + α + 1) := by
    rw [show ((m + 1 : ℕ) : ℝ) + α + 1 = ((m : ℝ) + α + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one (by linarith)]
  have hΓβ : Real.Gamma (((m + 1 : ℕ) : ℝ) + β + 1) =
      ((m : ℝ) + β + 1) * Real.Gamma ((m : ℝ) + β + 1) := by
    rw [show ((m + 1 : ℕ) : ℝ) + β + 1 = ((m : ℝ) + β + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one (by linarith)]
  have hΓαβ : Real.Gamma (((m + 1 : ℕ) : ℝ) + α + β + 1) =
      ((m : ℝ) + α + β + 1) * Real.Gamma ((m : ℝ) + α + β + 1) := by
    rw [show ((m + 1 : ℕ) : ℝ) + α + β + 1 = ((m : ℝ) + α + β + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one (by linarith)]
  have hfac : (((m + 1)! : ℕ) : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h2ne : (2 : ℝ) ^ (α + β + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hΓ1 : Real.Gamma ((m : ℝ) + α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ2 : Real.Gamma ((m : ℝ) + β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ3 : Real.Gamma ((m : ℝ) + α + β + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [hΓα, hΓβ, hΓαβ, hfac]
  push_cast
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by linarith
  have hma_ne : (m : ℝ) + α + 1 ≠ 0 := by linarith
  have hmb_ne : (m : ℝ) + β + 1 ≠ 0 := by linarith
  have hmab_ne : (m : ℝ) + α + β + 1 ≠ 0 := by linarith
  have hd1 : 2 * (m : ℝ) + α + β + 1 ≠ 0 := by linarith
  have hd2 : 2 * ((m : ℝ) + 1) + α + β + 1 ≠ 0 := by linarith
  rw [show 2 * ((m : ℝ) + 1) + α + β + 1 = 2 * (m : ℝ) + α + β + 3 by ring] at hd2 ⊢
  rw [show 2 * ((m : ℝ) + 1) + α + β - 1 = 2 * (m : ℝ) + α + β + 1 by ring,
    show ((m : ℝ) + 1 + α + β) = (m : ℝ) + α + β + 1 by ring,
    show ((m : ℝ) + 1 + α) = (m : ℝ) + α + 1 by ring,
    show ((m : ℝ) + 1 + β) = (m : ℝ) + β + 1 by ring]
  field_simp [h2ne, hΓ1, hΓ2, hΓ3, hmf, hm1_ne, hma_ne, hmb_ne, hmab_ne, hd1, hd2]

/-- Exact closed form of `orthonormalJacobiRecA α β n` for `-1 < α`, `-1 < β`, `1 ≤ n`, and
`2 ≤ n ∨ α + β + 1 ≠ 0`. -/
theorem orthonormalJacobiRecA_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (hn : 1 ≤ n) (hreg : 2 ≤ n ∨ α + β + 1 ≠ 0) :
    orthonormalJacobiRecA α β n =
      2 / (2 * (n : ℝ) + α + β) *
        Real.sqrt ((n : ℝ) * ((n : ℝ) + α) * ((n : ℝ) + β) * ((n : ℝ) + α + β) /
          ((2 * (n : ℝ) + α + β - 1) * (2 * (n : ℝ) + α + β + 1))) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hne : α + β + 1 ≠ 0 := hreg.resolve_left (by omega)
    rw [orthonormalJacobiRecA_one hα hβ]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast
      rw [show (1 : ℝ) + α + β = α + β + 1 by ring,
        show 2 * (1 : ℝ) + α + β - 1 = α + β + 1 by ring,
        show 2 * (1 : ℝ) + α + β + 1 = α + β + 3 by ring]
      field_simp [hne, (by linarith : α + β + 3 ≠ 0)]
      ring
  · have hn_ge2 : 2 ≤ n := hn2
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hcoeff_ratio :
        (jacobiPoly ℝ α β m).coeff m / (jacobiPoly ℝ α β (m + 1)).coeff (m + 1) =
          2 * ((m : ℝ) + 1) * ((m : ℝ) + α + β + 1) /
            ((2 * (m : ℝ) + α + β + 2) * (2 * (m : ℝ) + α + β + 1)) := by
      rw [coeff_jacobiPoly_self, coeff_jacobiPoly_self]
      have hstep := ringChoose_step_two (α + β + 2 * (m : ℝ)) m
      have hcne : Ring.choose (α + β + 2 * ((m + 1 : ℕ) : ℝ)) (m + 1) ≠ 0 := by
        have hpos := coeff_jacobiPoly_self_pos hα hβ (m + 1)
        rw [coeff_jacobiPoly_self] at hpos
        exact (div_pos_iff.mp hpos).elim (fun h ↦ h.1.ne') (fun h ↦ h.1.ne)
      have harg : α + β + 2 * (m : ℝ) + 2 = α + β + 2 * ((m : ℝ) + 1) := by ring
      rw [show α + β + 2 * (m : ℝ) + 1 - m = (m : ℝ) + α + β + 1 by ring] at hstep
      push_cast at hcne hstep ⊢
      rw [harg] at hstep
      have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
      have hd2 : 2 * (m : ℝ) + α + β + 2 ≠ 0 := by linarith
      have hd1 : 2 * (m : ℝ) + α + β + 1 ≠ 0 := by linarith
      have hstep' : ((m : ℝ) + 1) * ((m : ℝ) + α + β + 1) *
            Ring.choose (α + β + 2 * ((m : ℝ) + 1)) (m + 1) =
          (2 * (m : ℝ) + α + β + 2) * (2 * (m : ℝ) + α + β + 1) *
            Ring.choose (α + β + 2 * (m : ℝ)) m := by convert hstep using 2; ring
      rw [pow_succ]; field_simp [hcne, h2m, hd2, hd1]; linear_combination -hstep'
    have hinv : jacobiNormSq α β (m + 1) / jacobiNormSq α β m =
        ((2 * ((m + 1 : ℕ) : ℝ) + α + β - 1) *
            (((m + 1 : ℕ) : ℝ) + α) * (((m + 1 : ℕ) : ℝ) + β)) /
          ((2 * ((m + 1 : ℕ) : ℝ) + α + β + 1) * (((m + 1 : ℕ) : ℝ) + α + β) *
            ((m + 1 : ℕ) : ℝ)) := by
      have hr := jacobiNormSq_pred_div_eq hα hβ hn_ge2
      rw [Nat.add_sub_cancel] at hr
      rw [← inv_div, hr, inv_div]
    rw [orthonormalJacobiRecA_eq_leadingCoeff_div hα hβ (by omega), Nat.add_sub_cancel,
      leadingCoeff_orthonormalJacobiPoly_eq hα hβ m,
      leadingCoeff_orthonormalJacobiPoly_eq hα hβ (m + 1)]
    have hsm : 0 < Real.sqrt (jacobiNormSq α β m) :=
      Real.sqrt_pos.mpr (jacobiNormSq_pos hα hβ m)
    have hsm1 : 0 < Real.sqrt (jacobiNormSq α β (m + 1)) :=
      Real.sqrt_pos.mpr (jacobiNormSq_pos hα hβ (m + 1))
    have hmul_eq : (Real.sqrt (jacobiNormSq α β m))⁻¹ * (jacobiPoly ℝ α β m).coeff m /
        ((Real.sqrt (jacobiNormSq α β (m + 1)))⁻¹ *
          (jacobiPoly ℝ α β (m + 1)).coeff (m + 1)) =
        Real.sqrt (jacobiNormSq α β (m + 1) / jacobiNormSq α β m) *
          ((jacobiPoly ℝ α β m).coeff m / (jacobiPoly ℝ α β (m + 1)).coeff (m + 1)) := by
      rw [Real.sqrt_div (jacobiNormSq_pos hα hβ (m + 1)).le]; field_simp [hsm.ne', hsm1.ne']
    rw [hmul_eq, hinv, hcoeff_ratio]
    have hposA : 0 < (m : ℝ) + 1 := by linarith
    have hposB : 0 < (m : ℝ) + α + β + 1 := by linarith
    have hposC : 0 < 2 * (m : ℝ) + α + β + 1 := by linarith
    have hposD : 0 < 2 * (m : ℝ) + α + β + 2 := by linarith
    have hfac_eq : 2 * ((m : ℝ) + 1) * ((m : ℝ) + α + β + 1) /
          ((2 * (m : ℝ) + α + β + 2) * (2 * (m : ℝ) + α + β + 1)) =
        2 / (2 * ((m + 1 : ℕ) : ℝ) + α + β) * Real.sqrt ((((m : ℝ) + 1) *
          ((m : ℝ) + α + β + 1) / (2 * (m : ℝ) + α + β + 1)) ^ 2) := by
      rw [Real.sqrt_sq (div_nonneg (mul_nonneg hposA.le hposB.le) hposC.le)]
      push_cast
      field_simp [hposC.ne', hposD.ne', (by linarith : 2 * ((m : ℝ) + 1) + α + β ≠ 0)]; ring
    rw [hfac_eq, mul_left_comm, ← Real.sqrt_mul (by
      refine div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) (mul_nonneg (mul_nonneg ?_ ?_) ?_) <;>
        (push_cast; linarith))]
    congr 2; push_cast
    field_simp [hposA.ne', hposB.ne', hposC.ne',
      (by linarith : 2 * ((m : ℝ) + 1) + α + β - 1 ≠ 0),
      (by linarith : 2 * ((m : ℝ) + 1) + α + β + 1 ≠ 0),
      (by linarith : (m : ℝ) + 1 + α + β ≠ 0)]
    ring

/-- Explicit diagonal recurrence coefficient `b_0 = (β - α) / (α + β + 2)` at `n = 0`. -/
theorem orthonormalJacobiRecB_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    orthonormalJacobiRecB α β 0 = (β - α) / (α + β + 2) := by
  have hrec := congrArg (fun p : ℝ[X] ↦ p.coeff 0) (X_mul_orthonormalJacobiPoly hα hβ 0)
  simp only [↓reduceIte, add_zero, coeff_X_mul_zero, coeff_add, coeff_C_mul] at hrec
  rw [orthonormalJacobiRecA_eq_leadingCoeff_div hα hβ le_rfl, Nat.sub_self,
    leadingCoeff_orthonormalJacobiPoly_eq hα hβ 0,
    leadingCoeff_orthonormalJacobiPoly_eq hα hβ 1,
    orthonormalJacobiPoly_def, orthonormalJacobiPoly_def,
    jacobiPoly_zero, AddMonoidAlgebra.coeff_one_zero, jacobiPoly_one] at hrec
  have hc0 : (C (Real.sqrt (jacobiNormSq α β 0))⁻¹ * (1 : ℝ[X])).coeff 0 =
      (Real.sqrt (jacobiNormSq α β 0))⁻¹ := by simp
  have hc1_0 : (C (Real.sqrt (jacobiNormSq α β 1))⁻¹ *
      (C ((α + β + 2) / 2) * X + C ((α - β) / 2))).coeff 0 =
      (Real.sqrt (jacobiNormSq α β 1))⁻¹ * ((α - β) / 2) := by simp
  have hc1_1 :
      (C ((α + β + 2) / 2) * X + C ((α - β) / 2)).coeff 1 = (α + β + 2) / 2 := by simp
  rw [hc0, hc1_0, hc1_1] at hrec
  have hs0 : Real.sqrt (jacobiNormSq α β 0) ≠ 0 :=
    (Real.sqrt_pos.mpr (jacobiNormSq_pos hα hβ 0)).ne'
  have hs1 : Real.sqrt (jacobiNormSq α β 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (jacobiNormSq_pos hα hβ 1)).ne'
  field_simp [hs0, hs1, (by linarith : α + β + 2 ≠ 0)] at hrec ⊢; linarith

/-- Explicit diagonal recurrence coefficient
`b_n = (β^2 - α^2) / ((2n + α + β)(2n + α + β + 2))` for `1 ≤ n`, `-1 < α`, `-1 < β`. -/
theorem orthonormalJacobiRecB_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (hn : 1 ≤ n) :
    orthonormalJacobiRecB α β n =
      (β ^ 2 - α ^ 2) / ((2 * (n : ℝ) + α + β) * (2 * (n : ℝ) + α + β + 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hrec := congrArg (fun p : ℝ[X] ↦ p.coeff (m + 1))
    (X_mul_orthonormalJacobiPoly hα hβ (m + 1))
  rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel,
    coeff_X_mul, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul] at hrec
  have hdeg_prev : (orthonormalJacobiPoly α β m).coeff (m + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_orthonormalJacobiPoly hα hβ m]; omega)
  rw [hdeg_prev, mul_zero, add_zero, orthonormalJacobiRecA_eq_leadingCoeff_div hα hβ
    (by omega : 1 ≤ m + 2), show m + 2 - 1 = m + 1 by omega,
    leadingCoeff_orthonormalJacobiPoly_eq hα hβ (m + 1),
    leadingCoeff_orthonormalJacobiPoly_eq hα hβ (m + 2)] at hrec
  have hs1 : Real.sqrt (jacobiNormSq α β (m + 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (jacobiNormSq_pos hα hβ (m + 1))).ne'
  have hs2 : Real.sqrt (jacobiNormSq α β (m + 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (jacobiNormSq_pos hα hβ (m + 2))).ne'
  have hc1 : (jacobiPoly ℝ α β (m + 1)).coeff (m + 1) ≠ 0 :=
    (coeff_jacobiPoly_self_pos hα hβ (m + 1)).ne'
  have hc2 : (jacobiPoly ℝ α β (m + 2)).coeff (m + 2) ≠ 0 :=
    (coeff_jacobiPoly_self_pos hα hβ (m + 2)).ne'
  have hd1 : 2 * ((m : ℝ) + 1) + α + β ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd2 : 2 * (((m + 1 : ℕ) : ℝ) + 1) + α + β ≠ 0 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hp1 := coeff_jacobiPoly_pred_eq α β m hd1
  have hp2 := coeff_jacobiPoly_pred_eq α β (m + 1) hd2
  simp only [orthonormalJacobiPoly_def, coeff_C_mul] at hrec
  rw [hp1, hp2] at hrec
  have hd1' : 2 * ((m : ℝ) + 1) + α + β + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  push_cast at hrec hd2 ⊢
  field_simp [hs1, hs2, hc1, hc2, hd1, hd2] at hrec
  have hrec' : ((m : ℝ) + 1) * (α - β) * (2 * ((m : ℝ) + 1 + 1) + α + β) =
      ((α - β) * ((m : ℝ) + 1 + 1) +
        (2 * ((m : ℝ) + 1 + 1) + α + β) * orthonormalJacobiRecB α β (m + 1)) *
        (2 * ((m : ℝ) + 1) + α + β) := by
    have hmul := congrArg (· * (2 * ((m : ℝ) + 1) + α + β)) hrec
    rw [show ((m : ℝ) + 1) * 2 + α + β = 2 * ((m : ℝ) + 1) + α + β by ring] at hmul
    rw [div_mul_cancel₀ _ hd1] at hmul; exact hmul
  field_simp [hd1, hd1']; linear_combination -hrec'

/-- Large-degree limit `jacobiNormSq α β (n - 1) / jacobiNormSq α β n → 1` for `-1 < α` and
`-1 < β`. -/
theorem tendsto_jacobiNormSq_pred_div {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    Tendsto (fun n : ℕ ↦ jacobiNormSq α β (n - 1) / jacobiNormSq α β n) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ ↦
      ((2 * (n : ℝ) + (α + β + 1)) / (n : ℝ)) * ((1 * (n : ℝ) + (α + β)) / (n : ℝ)) /
        (((2 * (n : ℝ) + (α + β - 1)) / (n : ℝ)) * ((1 * (n : ℝ) + α) / (n : ℝ)) *
          ((1 * (n : ℝ) + β) / (n : ℝ)))) atTop (𝓝 (2 * 1 / (2 * 1 * 1))) :=
    ((tendsto_linear_div_nat 2 (α + β + 1)).mul (tendsto_linear_div_nat 1 (α + β))).div
      (((tendsto_linear_div_nat 2 (α + β - 1)).mul (tendsto_linear_div_nat 1 α)).mul
        (tendsto_linear_div_nat 1 β)) (by norm_num)
  rw [show (2 : ℝ) * 1 / (2 * 1 * 1) = 1 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  rw [jacobiNormSq_pred_div_eq hα hβ hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [show 2 * (n : ℝ) + (α + β + 1) = 2 * (n : ℝ) + α + β + 1 by ring,
    show 1 * (n : ℝ) + (α + β) = (n : ℝ) + α + β by ring,
    show 2 * (n : ℝ) + (α + β - 1) = 2 * (n : ℝ) + α + β - 1 by ring,
    show 1 * (n : ℝ) + α = (n : ℝ) + α by ring,
    show 1 * (n : ℝ) + β = (n : ℝ) + β by ring]
  field_simp [hn0, (by linarith : 2 * (n : ℝ) + α + β - 1 ≠ 0),
    (by linarith : (n : ℝ) + α ≠ 0), (by linarith : (n : ℝ) + β ≠ 0)]

/-- Large-degree limit `orthonormalJacobiRecA α β n → 1 / 2` for `-1 < α`, `-1 < β`. -/
theorem tendsto_orthonormalJacobiRecA {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    Tendsto (fun n : ℕ ↦ orthonormalJacobiRecA α β n) atTop (𝓝 (1 / 2)) := by
  have hinner : Tendsto (fun n : ℕ ↦
      ((1 * (n : ℝ) + α) / (n : ℝ)) * ((1 * (n : ℝ) + β) / (n : ℝ)) *
        ((1 * (n : ℝ) + (α + β)) / (n : ℝ)) /
        (((2 * (n : ℝ) + (α + β - 1)) / (n : ℝ)) *
          ((2 * (n : ℝ) + (α + β + 1)) / (n : ℝ)))) atTop (𝓝 (1 * 1 * 1 / (2 * 2))) :=
    (((tendsto_linear_div_nat 1 α).mul (tendsto_linear_div_nat 1 β)).mul
      (tendsto_linear_div_nat 1 (α + β))).div ((tendsto_linear_div_nat 2 (α + β - 1)).mul
        (tendsto_linear_div_nat 2 (α + β + 1))) (by norm_num)
  have houter : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((2 * (n : ℝ) + (α + β)) / (n : ℝ)))
      atTop (𝓝 (2 / 2)) :=
    tendsto_const_nhds.div (tendsto_linear_div_nat 2 (α + β)) (by norm_num)
  have hlim : Tendsto (fun n : ℕ ↦
      (2 / ((2 * (n : ℝ) + (α + β)) / (n : ℝ))) *
        Real.sqrt (((1 * (n : ℝ) + α) / (n : ℝ)) * ((1 * (n : ℝ) + β) / (n : ℝ)) *
          ((1 * (n : ℝ) + (α + β)) / (n : ℝ)) /
          (((2 * (n : ℝ) + (α + β - 1)) / (n : ℝ)) *
            ((2 * (n : ℝ) + (α + β + 1)) / (n : ℝ)))))
      atTop (𝓝 ((2 / 2) * Real.sqrt (1 * 1 * 1 / (2 * 2)))) :=
    houter.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hinner)
  rw [show (2 / 2 : ℝ) * Real.sqrt (1 * 1 * 1 / (2 * 2)) = 1 / 2 by
    rw [div_self two_ne_zero, one_mul, show (1 : ℝ) * 1 * 1 / (2 * 2) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  rw [orthonormalJacobiRecA_eq hα hβ (by omega) (Or.inl hn)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnonneg :
      0 ≤ (n : ℝ) * ((n : ℝ) + α) * ((n : ℝ) + β) * ((n : ℝ) + α + β) /
        ((2 * (n : ℝ) + α + β - 1) * (2 * (n : ℝ) + α + β + 1)) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn_pos.le (by linarith)) (by linarith))
      (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hrad : ((1 * (n : ℝ) + α) / (n : ℝ)) * ((1 * (n : ℝ) + β) / (n : ℝ)) *
      ((1 * (n : ℝ) + (α + β)) / (n : ℝ)) /
      (((2 * (n : ℝ) + (α + β - 1)) / (n : ℝ)) *
        ((2 * (n : ℝ) + (α + β + 1)) / (n : ℝ))) =
      ((n : ℝ) * ((n : ℝ) + α) * ((n : ℝ) + β) * ((n : ℝ) + α + β) /
        ((2 * (n : ℝ) + α + β - 1) * (2 * (n : ℝ) + α + β + 1))) / (n : ℝ) ^ 2 := by
    field_simp [hn_pos.ne', (by linarith : 2 * (n : ℝ) + α + β - 1 ≠ 0),
      (by linarith : 2 * (n : ℝ) + α + β + 1 ≠ 0)]; ring
  rw [hrad, Real.sqrt_div hnonneg, Real.sqrt_sq hn_pos.le,
    show 2 * (n : ℝ) + (α + β) = 2 * (n : ℝ) + α + β by ring]
  field_simp [hn_pos.ne', (by linarith : 2 * (n : ℝ) + α + β ≠ 0)]

/-- Large-degree limit `orthonormalJacobiRecB α β n → 0` for `-1 < α`, `-1 < β`. -/
theorem tendsto_orthonormalJacobiRecB {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    Tendsto (fun n : ℕ ↦ orthonormalJacobiRecB α β n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦
      (((β ^ 2 - α ^ 2) / (n : ℝ)) * (1 / (n : ℝ))) /
        (((2 * (n : ℝ) + (α + β)) / (n : ℝ)) * ((2 * (n : ℝ) + (α + β + 2)) / (n : ℝ))))
      atTop (𝓝 ((0 * 0) / (2 * 2))) :=
    ((tendsto_const_div_atTop_nhds_zero_nat _).mul (tendsto_const_div_atTop_nhds_zero_nat 1)).div
      ((tendsto_linear_div_nat 2 (α + β)).mul (tendsto_linear_div_nat 2 (α + β + 2)))
      (by norm_num)
  rw [show (0 * 0 : ℝ) / (2 * 2) = 0 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [orthonormalJacobiRecB_eq hα hβ hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  field_simp [hn0, (by linarith : 2 * (n : ℝ) + α + β ≠ 0),
    (by linarith : 2 * (n : ℝ) + α + β + 2 ≠ 0)]; ring

end ThreeTermRecurrence

section DerivativeRecurrence

/-- Upper coefficient `A_n = -n * a_{n + 1}` in
`(1 - X^2) p_n' = A_n p_{n+1} + B_n p_n + C_n p_{n-1}`. -/
def orthonormalJacobiDerivA (α β : ℝ) (n : ℕ) : ℝ :=
  -(n : ℝ) * orthonormalJacobiRecA α β (n + 1)

/-- Definitional expansion of `orthonormalJacobiDerivA`. -/
theorem orthonormalJacobiDerivA_def (α β : ℝ) (n : ℕ) :
    orthonormalJacobiDerivA α β n = -(n : ℝ) * orthonormalJacobiRecA α β (n + 1) :=
  (rfl)

/-- Vanishing boundary value `orthonormalJacobiDerivA α β 0 = 0`. -/
@[simp, grind =]
theorem orthonormalJacobiDerivA_zero (α β : ℝ) : orthonormalJacobiDerivA α β 0 = 0 := by
  simp [orthonormalJacobiDerivA_def]

/-- Diagonal coefficient `B_n = ((α - β) + (α + β + 2) * b_n) / 2` in
`(1 - X^2) p_n' = A_n p_{n+1} + B_n p_n + C_n p_{n-1}`. -/
def orthonormalJacobiDerivB (α β : ℝ) (n : ℕ) : ℝ :=
  ((α - β) + (α + β + 2) * orthonormalJacobiRecB α β n) / 2

/-- Definitional expansion of `orthonormalJacobiDerivB`. -/
theorem orthonormalJacobiDerivB_def (α β : ℝ) (n : ℕ) :
    orthonormalJacobiDerivB α β n =
      ((α - β) + (α + β + 2) * orthonormalJacobiRecB α β n) / 2 :=
  (rfl)

/-- Vanishing boundary value `orthonormalJacobiDerivB α β 0 = 0` for `-1 < α`, `-1 < β`. -/
theorem orthonormalJacobiDerivB_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    orthonormalJacobiDerivB α β 0 = 0 := by
  rw [orthonormalJacobiDerivB_def, orthonormalJacobiRecB_zero hα hβ]
  have hd : α + β + 2 ≠ 0 := by linarith
  field_simp [hd]
  ring

/-- Explicit rational closed form for `orthonormalJacobiDerivB α β n` for `1 ≤ n`, `-1 < α`,
and `-1 < β`. -/
theorem orthonormalJacobiDerivB_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 1 ≤ n) :
    orthonormalJacobiDerivB α β n =
      2 * (n : ℝ) * ((n : ℝ) + α + β + 1) * (α - β) /
        ((2 * (n : ℝ) + α + β) * (2 * (n : ℝ) + α + β + 2)) := by
  rw [orthonormalJacobiDerivB_def, orthonormalJacobiRecB_eq hα hβ hn]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  field_simp [(by linarith : 2 * (n : ℝ) + α + β ≠ 0),
    (by linarith : 2 * (n : ℝ) + α + β + 2 ≠ 0)]
  ring

/-- Lower coefficient `C_n = (n + α + β + 1) * a_n` in
`(1 - X^2) p_n' = A_n p_{n+1} + B_n p_n + C_n p_{n-1}`. -/
def orthonormalJacobiDerivC (α β : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + α + β + 1) * orthonormalJacobiRecA α β n

/-- Definitional expansion of `orthonormalJacobiDerivC`. -/
theorem orthonormalJacobiDerivC_def (α β : ℝ) (n : ℕ) :
    orthonormalJacobiDerivC α β n = ((n : ℝ) + α + β + 1) * orthonormalJacobiRecA α β n :=
  (rfl)

/-- Vanishing boundary value `orthonormalJacobiDerivC α β 0 = 0`. -/
@[simp, grind =]
theorem orthonormalJacobiDerivC_zero (α β : ℝ) : orthonormalJacobiDerivC α β 0 = 0 := by
  simp [orthonormalJacobiDerivC_def]

private lemma integral_jacobiMeasure_one_sub_sq_deriv_mul {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (P Q : ℝ[X]) :
    ∫ x, ((1 - X ^ 2) * P.derivative).eval x * Q.eval x ∂(jacobiMeasure α β) =
      - ∫ x, P.eval x *
          (((C (β - α) - C (α + β + 2) * X) * Q + (1 - X ^ 2) * Q.derivative).eval x)
        ∂(jacobiMeasure α β) := by
  rw [integral_jacobiMeasure_eq_intervalIntegral, integral_jacobiMeasure_eq_intervalIntegral]
  let F : ℝ → ℝ := fun x ↦
    (1 - x) ^ (α + 1) * (1 + x) ^ (β + 1) * P.eval x * Q.eval x
  have hcont : ContinuousOn F (Icc (-1 : ℝ) 1) := by
    have h1 : Continuous fun x : ℝ ↦ (1 - x) ^ (α + 1) :=
      Continuous.rpow_const (continuous_const.sub continuous_id) (fun _ ↦ Or.inr (by linarith))
    have h2 : Continuous fun x : ℝ ↦ (1 + x) ^ (β + 1) :=
      Continuous.rpow_const (continuous_const.add continuous_id) (fun _ ↦ Or.inr (by linarith))
    exact (((h1.mul h2).mul P.continuous).mul Q.continuous).continuousOn
  have hderiv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt F
      (jacobiWeight α β x * (((1 - X ^ 2) * P.derivative).eval x * Q.eval x) +
        jacobiWeight α β x * (P.eval x *
          ((C (β - α) - C (α + β + 2) * X) * Q + (1 - X ^ 2) * Q.derivative).eval x)) x := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hd1 : HasDerivAt (fun t ↦ (1 - t) ^ (α + 1)) (-(α + 1) * (1 - x) ^ α) x :=
      ((Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl h1x.ne')).comp x
        ((hasDerivAt_id x).const_sub 1)).congr_deriv (by rw [add_sub_cancel_right]; ring)
    have hd2 : HasDerivAt (fun t ↦ (1 + t) ^ (β + 1)) ((β + 1) * (1 + x) ^ β) x :=
      ((Real.hasDerivAt_rpow_const (p := β + 1) (Or.inl hx1.ne')).comp x
        ((hasDerivAt_id x).const_add 1)).congr_deriv (by rw [add_sub_cancel_right]; ring)
    refine (((hd1.mul hd2).mul (P.hasDerivAt x)).mul (Q.hasDerivAt x)).congr_deriv ?_
    have hr1 : (1 - x) ^ (α + 1) = (1 - x) * (1 - x) ^ α := by
      rw [Real.rpow_add h1x, Real.rpow_one, mul_comm]
    have hr2 : (1 + x) ^ (β + 1) = (1 + x) * (1 + x) ^ β := by
      rw [Real.rpow_add hx1, Real.rpow_one, mul_comm]
    simp only [jacobiWeight_def, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one,
      Pi.mul_apply]
    rw [hr1, hr2]
    ring
  have hint_mul_fn : ∀ A B : ℝ[X],
      IntervalIntegrable (fun x ↦ jacobiWeight α β x * (A.eval x * B.eval x)) volume (-1) 1 :=
    fun A B ↦ by
      have hc : (fun x : ℝ ↦ jacobiWeight α β x * (A.eval x * B.eval x)) =
          fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ β * (A.eval x * B.eval x) := by
        ext x; rw [jacobiWeight_def]
      rw [hc]
      exact intervalIntegrable_jacobiWeight_mul hα hβ
        (A.continuous.mul B.continuous).continuousOn
  have hint1 := hint_mul_fn ((1 - X ^ 2) * P.derivative) Q
  have hint2 := hint_mul_fn P ((C (β - α) - C (α + β + 2) * X) * Q + (1 - X ^ 2) * Q.derivative)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv
    (hint1.add hint2)
  have hF1 : F 1 = 0 := by simp [F, Real.zero_rpow (by linarith : α + 1 ≠ 0)]
  have hFm1 : F (-1) = 0 := by simp [F, Real.zero_rpow (by linarith : β + 1 ≠ 0)]
  rw [hF1, hFm1, sub_self, intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

private lemma natDegree_one_sub_X_sq_mul_deriv_le (p : ℝ[X]) :
    ((1 - X ^ 2) * p.derivative).natDegree ≤ p.natDegree + 1 := by
  rcases eq_or_ne p.natDegree 0 with hd | hd
  · rw [eq_C_of_natDegree_eq_zero hd, derivative_C, mul_zero]; simp
  · have h1 : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have h2 := natDegree_derivative_le p
    have h3 := natDegree_mul_le (p := (1 - X ^ 2 : ℝ[X])) (q := p.derivative)
    omega

private lemma coeff_one_sub_X_sq_mul_deriv_succ (p : ℝ[X]) (n : ℕ) (hp : p.natDegree = n) :
    ((1 - X ^ 2) * p.derivative).coeff (n + 1) = -(n : ℝ) * p.coeff n := by
  rw [sub_mul, one_mul, coeff_sub]
  have h0 : p.derivative.coeff (n + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by
      have := natDegree_derivative_le p; omega)
  rw [h0, zero_sub]
  cases n with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero hp, derivative_C, mul_zero]; simp
  | succ m =>
    rw [show m + 1 + 1 = m + 2 by omega, coeff_X_pow_mul', show m + 2 - 2 = m by omega,
      ite_eq_left (by omega : 2 ≤ m + 2), coeff_derivative]
    push_cast; ring

/-- **Derivative three-term relation** for orthonormal classical Jacobi polynomials (`-1 < α`,
`-1 < β`):
`(1 - X^2) * p_n' = A_n * p_{n + 1} + B_n * p_n + (if n = 0 then 0 else C_n * p_{n - 1})`. -/
theorem one_sub_X_sq_mul_derivative_orthonormalJacobiPoly {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (n : ℕ) :
    (1 - X ^ 2) * (orthonormalJacobiPoly α β n).derivative =
      C (orthonormalJacobiDerivA α β n) * orthonormalJacobiPoly α β (n + 1) +
        C (orthonormalJacobiDerivB α β n) * orthonormalJacobiPoly α β n +
        (if n = 0 then 0 else
          C (orthonormalJacobiDerivC α β n) * orthonormalJacobiPoly α β (n - 1)) := by
  let P := orthonormalJacobiPoly α β
  have hnd : (P n).natDegree = n := natDegree_orthonormalJacobiPoly hα hβ n
  have hR_le : ((1 - X ^ 2) * (P n).derivative).natDegree ≤ n + 1 := by
    have := natDegree_one_sub_X_sq_mul_deriv_le (P n); omega
  have hR_deg : ((1 - X ^ 2) * (P n).derivative).degree < ((n + 2 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (by omega :
      ((1 - X ^ 2) * (P n).derivative).natDegree < n + 2))
  rw [poly_eq_sum_orthonormalJacobiPoly hα hβ (n + 2) hR_deg, sum_range_succ, sum_range_succ]
  have hA : ∫ x, ((1 - X ^ 2) * (P n).derivative).eval x * (P (n + 1)).eval x
      ∂(jacobiMeasure α β) = orthonormalJacobiDerivA α β n := by
    rw [integral_jacobiMeasure_eval_mul_orthonormalJacobiPoly_of_natDegree_le hα hβ hR_le,
      coeff_one_sub_X_sq_mul_deriv_succ (P n) n hnd,
      orthonormalJacobiDerivA_def, orthonormalJacobiRecA_eq_leadingCoeff_div hα hβ
        (by omega : 1 ≤ n + 1), Nat.add_sub_cancel]
    have hlc : (P n).coeff n = (P n).leadingCoeff := by rw [leadingCoeff, hnd]
    rw [hlc]; ring
  have hB : ∫ x, ((1 - X ^ 2) * (P n).derivative).eval x * (P n).eval x
      ∂(jacobiMeasure α β) = orthonormalJacobiDerivB α β n := by
    have hibp := integral_jacobiMeasure_one_sub_sq_deriv_mul hα hβ (P n) (P n)
    have hsplit : (fun x : ℝ ↦ (P n).eval x *
          (((C (β - α) - C (α + β + 2) * X) * P n + (1 - X ^ 2) * (P n).derivative).eval x)) =
        fun x : ℝ ↦ ((β - α) * ((P n).eval x * (P n).eval x) -
          (α + β + 2) * (x * ((P n).eval x) ^ 2)) +
          ((1 - X ^ 2) * (P n).derivative).eval x * (P n).eval x := by
      ext x
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, sq]
      ring
    have hint_pp : Integrable (fun x : ℝ ↦ (P n).eval x * (P n).eval x) (jacobiMeasure α β) :=
      (integrable_eval_jacobiMeasure hα hβ (P n * P n)).congr (ae_of_all _ fun _ ↦ eval_mul)
    have hint_xpp : Integrable (fun x : ℝ ↦ x * ((P n).eval x) ^ 2) (jacobiMeasure α β) :=
      (integrable_eval_jacobiMeasure hα hβ (X * (P n) ^ 2)).congr
        (ae_of_all _ fun x ↦ by simp [eval_mul, eval_pow, eval_X])
    have hint_dp : Integrable
        (fun x : ℝ ↦ ((1 - X ^ 2) * (P n).derivative).eval x * (P n).eval x)
        (jacobiMeasure α β) :=
      (integrable_eval_jacobiMeasure hα hβ (((1 - X ^ 2) * (P n).derivative) * P n)).congr
        (ae_of_all _ fun _ ↦ eval_mul)
    have hadd_eq : ∫ x : ℝ, ((β - α) * ((P n).eval x * (P n).eval x) -
          (α + β + 2) * (x * ((P n).eval x) ^ 2)) +
          ((1 - X ^ 2) * (P n).derivative).eval x * (P n).eval x ∂(jacobiMeasure α β) =
        (β - α) * ∫ x : ℝ, (P n).eval x * (P n).eval x ∂(jacobiMeasure α β) -
          (α + β + 2) * ∫ x : ℝ, x * ((P n).eval x) ^ 2 ∂(jacobiMeasure α β) +
          ∫ x : ℝ, ((1 - X ^ 2) * (P n).derivative).eval x * (P n).eval x
            ∂(jacobiMeasure α β) := by
      let f1 : ℝ → ℝ := fun x ↦ (β - α) * ((P n).eval x * (P n).eval x)
      let f2 : ℝ → ℝ := fun x ↦ (α + β + 2) * (x * ((P n).eval x) ^ 2)
      let f3 : ℝ → ℝ := fun x ↦ ((1 - X ^ 2) * (P n).derivative).eval x * (P n).eval x
      have hf1 : Integrable f1 (jacobiMeasure α β) := hint_pp.const_mul (β - α)
      have hf2 : Integrable f2 (jacobiMeasure α β) := hint_xpp.const_mul (α + β + 2)
      calc ∫ x : ℝ, (f1 x - f2 x) + f3 x ∂(jacobiMeasure α β)
          = ∫ x : ℝ, (f1 x - f2 x) ∂(jacobiMeasure α β) +
              ∫ x : ℝ, f3 x ∂(jacobiMeasure α β) :=
            integral_add (hf1.sub hf2) hint_dp
        _ = (∫ x : ℝ, f1 x ∂(jacobiMeasure α β) -
              ∫ x : ℝ, f2 x ∂(jacobiMeasure α β)) +
              ∫ x : ℝ, f3 x ∂(jacobiMeasure α β) := by rw [integral_sub hf1 hf2]
        _ = _ := by
            simp only [f1, f2, f3, integral_const_mul]
    rw [hsplit, hadd_eq,
      integral_orthonormalJacobiPoly_mul_jacobiMeasure hα hβ n n,
      ite_eq_left rfl, mul_one, ← orthonormalJacobiRecB_def] at hibp
    rw [orthonormalJacobiDerivB_def]
    linarith
  rw [hA, hB]
  cases n with
  | zero => simp
  | succ m =>
    rw [sum_range_succ]
    have hlow : ∑ k ∈ range m,
        C (∫ x, ((1 - X ^ 2) * (P (m + 1)).derivative).eval x * (P k).eval x
          ∂(jacobiMeasure α β)) * P k = 0 := by
      refine sum_eq_zero fun k hk ↦ ?_
      have hkm : k < m := mem_range.mp hk
      let S : ℝ[X] := (C (β - α) - C (α + β + 2) * X) * P k + (1 - X ^ 2) * (P k).derivative
      have hS_nd : S.natDegree ≤ k + 1 := by
        have hpk : (P k).natDegree = k := natDegree_orthonormalJacobiPoly hα hβ k
        have h1 : (C (β - α) - C (α + β + 2) * X).natDegree ≤ 1 :=
          (natDegree_sub_le _ _).trans (max_le (by simp)
            ((natDegree_C_mul_le _ _).trans (by simp)))
        have h2 : ((C (β - α) - C (α + β + 2) * X) * P k).natDegree ≤ k + 1 :=
          (natDegree_mul_le).trans (by omega)
        have h3 : ((1 - X ^ 2) * (P k).derivative).natDegree ≤ k + 1 := by
          have := natDegree_one_sub_X_sq_mul_deriv_le (P k); omega
        exact (natDegree_add_le _ _).trans (max_le h2 h3)
      have hS_deg : S.degree < ((m + 1 : ℕ) : WithBot ℕ) :=
        lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (by omega : S.natDegree < m + 1))
      have hz : ∫ x, ((1 - X ^ 2) * (P (m + 1)).derivative).eval x * (P k).eval x
          ∂(jacobiMeasure α β) = 0 := by
        rw [integral_jacobiMeasure_one_sub_sq_deriv_mul hα hβ (P (m + 1)) (P k)]
        have hswap : (fun x : ℝ ↦ (P (m + 1)).eval x * S.eval x) =
            fun x : ℝ ↦ S.eval x * (P (m + 1)).eval x := by ext x; ring
        rw [show ∫ x, (P (m + 1)).eval x * S.eval x ∂(jacobiMeasure α β) =
            ∫ x, S.eval x * (P (m + 1)).eval x ∂(jacobiMeasure α β) by rw [hswap],
          integral_jacobiMeasure_eval_mul_orthonormalJacobiPoly_eq_zero hα hβ (m + 1) hS_deg,
          neg_zero]
      rw [hz, map_zero, zero_mul]
    have hC : ∫ x, ((1 - X ^ 2) * (P (m + 1)).derivative).eval x * (P m).eval x
        ∂(jacobiMeasure α β) = orthonormalJacobiDerivC α β (m + 1) := by
      let S : ℝ[X] := (C (β - α) - C (α + β + 2) * X) * P m + (1 - X ^ 2) * (P m).derivative
      have hpm : (P m).natDegree = m := natDegree_orthonormalJacobiPoly hα hβ m
      have hS_nd : S.natDegree ≤ m + 1 := by
        have h1 : (C (β - α) - C (α + β + 2) * X).natDegree ≤ 1 :=
          (natDegree_sub_le _ _).trans (max_le (by simp)
            ((natDegree_C_mul_le _ _).trans (by simp)))
        have h2 : ((C (β - α) - C (α + β + 2) * X) * P m).natDegree ≤ m + 1 :=
          (natDegree_mul_le).trans (by omega)
        have h3 : ((1 - X ^ 2) * (P m).derivative).natDegree ≤ m + 1 := by
          have := natDegree_one_sub_X_sq_mul_deriv_le (P m); omega
        exact (natDegree_add_le _ _).trans (max_le h2 h3)
      have hS_coeff : S.coeff (m + 1) =
          -(((m + 1 : ℕ) : ℝ) + α + β + 1) * (P m).leadingCoeff := by
        have hzero : (P m).coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        dsimp only [S]
        rw [coeff_add, sub_mul, coeff_sub, coeff_C_mul, hzero, mul_zero, zero_sub, mul_assoc,
          coeff_C_mul, coeff_X_mul, coeff_one_sub_X_sq_mul_deriv_succ (P m) m hpm,
          leadingCoeff, hpm]
        push_cast; ring
      rw [integral_jacobiMeasure_one_sub_sq_deriv_mul hα hβ (P (m + 1)) (P m)]
      have hswap : (fun x : ℝ ↦ (P (m + 1)).eval x * S.eval x) =
          fun x : ℝ ↦ S.eval x * (P (m + 1)).eval x := by ext x; ring
      rw [show ∫ x, (P (m + 1)).eval x * S.eval x ∂(jacobiMeasure α β) =
          ∫ x, S.eval x * (P (m + 1)).eval x ∂(jacobiMeasure α β) by rw [hswap],
        integral_jacobiMeasure_eval_mul_orthonormalJacobiPoly_of_natDegree_le hα hβ hS_nd,
        hS_coeff, orthonormalJacobiDerivC_def,
        orthonormalJacobiRecA_eq_leadingCoeff_div hα hβ (by omega : 1 ≤ m + 1),
        Nat.add_sub_cancel]
      ring
    rw [hlow, zero_add, hC, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    ring

/-- Large-degree limit `orthonormalJacobiDerivA α β n / n → -(1 / 2)` for `-1 < α`,
`-1 < β`. -/
theorem tendsto_orthonormalJacobiDerivA_div {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    Tendsto (fun n : ℕ ↦ orthonormalJacobiDerivA α β n / (n : ℝ))
      atTop (𝓝 (-(1 / 2))) := by
  have hshift :
      Tendsto (fun n : ℕ ↦ -orthonormalJacobiRecA α β (n + 1)) atTop (𝓝 (-(1 / 2))) :=
    ((tendsto_orthonormalJacobiRecA hα hβ).comp (tendsto_add_atTop_nat 1)).neg
  refine hshift.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [orthonormalJacobiDerivA_def]
  field_simp [hn0]

/-- Large-degree limit `orthonormalJacobiDerivB α β n → (α - β) / 2` for `-1 < α`,
`-1 < β`. -/
theorem tendsto_orthonormalJacobiDerivB {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    Tendsto (fun n : ℕ ↦ orthonormalJacobiDerivB α β n) atTop (𝓝 ((α - β) / 2)) := by
  have hlim :
      Tendsto (fun n : ℕ ↦ ((α - β) + (α + β + 2) * orthonormalJacobiRecB α β n) / 2)
        atTop (𝓝 (((α - β) + (α + β + 2) * 0) / 2)) :=
    (tendsto_const_nhds.add ((tendsto_orthonormalJacobiRecB hα hβ).const_mul _)).div_const 2
  simpa [orthonormalJacobiDerivB_def] using hlim

/-- Large-degree limit `orthonormalJacobiDerivC α β n / n → 1 / 2` for `-1 < α`, `-1 < β`. -/
theorem tendsto_orthonormalJacobiDerivC_div {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    Tendsto (fun n : ℕ ↦ orthonormalJacobiDerivC α β n / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hlin :
      Tendsto (fun n : ℕ ↦ (1 * (n : ℝ) + (α + β + 1)) / (n : ℝ)) atTop (𝓝 1) :=
    tendsto_linear_div_nat 1 (α + β + 1)
  have hlim := hlin.mul (tendsto_orthonormalJacobiRecA hα hβ)
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [orthonormalJacobiDerivC_def]
  field_simp [hn0]
  ring

end DerivativeRecurrence

section Witnesses

/-- Concrete Legendre witness: `orthonormalJacobiRecA 0 0 1 = Real.sqrt (1 / 3)`. -/
theorem orthonormalJacobiRecA_legendre_one :
    orthonormalJacobiRecA 0 0 1 = Real.sqrt (1 / 3) := by
  rw [orthonormalJacobiRecA_one (by norm_num) (by norm_num)]
  norm_num

/-- Concrete Chebyshev witness (`α + β + 1 = 0` pole edge case):
`orthonormalJacobiRecA (-(1 / 2)) (-(1 / 2)) 1 = Real.sqrt (1 / 2)`. -/
theorem orthonormalJacobiRecA_chebyshev_one :
    orthonormalJacobiRecA (-(1 / 2)) (-(1 / 2)) 1 = Real.sqrt (1 / 2) := by
  rw [orthonormalJacobiRecA_one (by norm_num) (by norm_num)]
  have h : (2 : ℝ) / (-(1 / 2) + -(1 / 2) + 2) *
      Real.sqrt ((-(1 / 2) + 1) * (-(1 / 2) + 1) / (-(1 / 2) + -(1 / 2) + 3)) =
      2 * Real.sqrt (1 / 8) := by norm_num
  have h4 : (2 : ℝ) = Real.sqrt 4 := by
    symm
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h]; nth_rw 1 [h4]; rw [← Real.sqrt_mul (by norm_num)]
  norm_num

/-- Concrete Legendre derivative-recurrence sign witness:
`orthonormalJacobiDerivA 0 0 1 < 0` and `0 < orthonormalJacobiDerivC 0 0 1`. -/
theorem orthonormalJacobiDeriv_legendre_one :
    orthonormalJacobiDerivA 0 0 1 < 0 ∧ 0 < orthonormalJacobiDerivC 0 0 1 := by
  refine ⟨?_, ?_⟩
  · rw [orthonormalJacobiDerivA_def]
    have hpos := orthonormalJacobiRecA_pos (α := 0) (β := 0) (by norm_num) (by norm_num)
      (by omega : 1 ≤ 2)
    push_cast
    linarith
  · rw [orthonormalJacobiDerivC_def]
    have hpos := orthonormalJacobiRecA_pos (α := 0) (β := 0) (by norm_num) (by norm_num)
      (by omega : 1 ≤ 1)
    push_cast
    linarith

/-- Concrete asymmetric witness: `orthonormalJacobiDerivB 1 0 1 = 2 / 5`. -/
theorem orthonormalJacobiDerivB_one_zero_one :
    orthonormalJacobiDerivB 1 0 1 = 2 / 5 := by
  rw [orthonormalJacobiDerivB_eq (by norm_num) (by norm_num) le_rfl]
  norm_num

end Witnesses

end Polynomial

