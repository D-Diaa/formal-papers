module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial

/-!
# Bergman–Fubini–Study $L^2$-to-Sup Comparison on $\mathbb{P}^1(\mathbb{C})$

This module develops the exact Bergman–Fubini–Study $L^2$-to-sup comparison for global holomorphic
sections $H^0(\mathbb{P}^1(\mathbb{C}), \mathcal{O}(m))$ (represented in the affine chart by
univariate complex polynomials `p : Polynomial ℂ` with `p.natDegree ≤ m`) together with the
two-chart holomorphic transition calculus of the Fubini–Study Kähler potential on
$\mathbb{P}^1(\mathbb{C})$ (Zhang 1995; Yuan 2008).

## Main declarations

- `AlgebraicGeometry.Arakelov.FubiniStudySup.fubiniStudyPotential`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.abs_fubiniStudyPotential_sub_le`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.lipschitzWith_fubiniStudyPotential`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.fubiniStudyPotential_inv`.
- `AlgebraicGeometry.Arakelov.FubiniStudySup.fubiniStudyNormSq`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.fubiniStudyReciprocal`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.fubiniStudySupSq`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.fubiniStudySupSq_eq_max_closedBall`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.exists_mem_closedBall_eq_fubiniStudySupSq`.
- `AlgebraicGeometry.Arakelov.FubiniStudySup.beta_integral_Icc`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.radial_fubiniStudy_integral`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.integral_exp_int_mul_two_pi`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.integral_norm_eval_circle`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.fubiniStudyL2Sq`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.fubiniStudyL2Sq_eq_sum`.
- `AlgebraicGeometry.Arakelov.FubiniStudySup.fubiniStudyNormSq_le_mul_fubiniStudyL2Sq`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.fubiniStudySupSq_le_mul_fubiniStudyL2Sq`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.fubiniStudyL2Sq_le_fubiniStudySupSq`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.bergmanSection`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.fubiniStudySupSq_bergmanSection_eq_mul_L2Sq`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.fubiniStudySupSq_one_eq_mul_fubiniStudyL2Sq`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.fubiniStudySupSq_X_pow_eq_mul_fubiniStudyL2Sq`.
- `AlgebraicGeometry.Arakelov.FubiniStudySup.not_forall_fubiniStudySupSq_le_of_lt`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.not_exists_uniform_fubiniStudySupSq_le`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.log_fubiniStudySupSq_sub_log_L2Sq_le`,
  `AlgebraicGeometry.Arakelov.FubiniStudySup.tendsto_log_add_one_div_atTop`.
-/

@[expose] public section

open scoped NNReal

namespace AlgebraicGeometry.Arakelov.FubiniStudySup

/-! ### Part 1: Fubini–Study Kähler Potential, Lipschitz Continuity, and Chart Transition -/

/-- Local Fubini–Study Kähler potential `(1 / 2) * log (1 + ‖z‖ ^ 2)` on `ℂ ↪ ℙ¹(ℂ)`. -/
noncomputable def fubiniStudyPotential (z : ℂ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + ‖z‖ ^ 2)

@[simp]
theorem fubiniStudyPotential_apply (z : ℂ) :
    fubiniStudyPotential z = (1 / 2 : ℝ) * Real.log (1 + ‖z‖ ^ 2) := rfl

theorem fubiniStudyPotential_zero : fubiniStudyPotential 0 = 0 := by simp [fubiniStudyPotential]

theorem fubiniStudyPotential_nonneg (z : ℂ) : 0 ≤ fubiniStudyPotential z :=
  mul_nonneg (by norm_num) (Real.log_nonneg (by nlinarith [sq_nonneg ‖z‖]))

theorem fubiniStudyPotential_eq_zero_iff (z : ℂ) : fubiniStudyPotential z = 0 ↔ z = 0 := by
  rw [fubiniStudyPotential_apply, mul_eq_zero]
  refine ⟨?_, fun h => by simp [h]⟩
  rintro (hhalf | hlog)
  · norm_num at hhalf
  · have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
    rcases Real.log_eq_zero.mp hlog with h0 | h1 | hm1
    · linarith
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    · linarith

theorem fubiniStudyPotential_pos_iff (z : ℂ) : 0 < fubiniStudyPotential z ↔ z ≠ 0 := by
  refine ⟨fun h hz => by simp [hz] at h, fun hz => ?_⟩
  exact lt_of_le_of_ne (fubiniStudyPotential_nonneg z)
    (Ne.symm (mt (fubiniStudyPotential_eq_zero_iff z).mp hz))

theorem fubiniStudyPotential_neg (z : ℂ) :
    fubiniStudyPotential (-z) = fubiniStudyPotential z := by simp [fubiniStudyPotential]

theorem fubiniStudyPotential_conj (z : ℂ) :
    fubiniStudyPotential (starRingEnd ℂ z) = fubiniStudyPotential z := by
  simp [fubiniStudyPotential]

theorem exp_neg_two_mul_fubiniStudyPotential (m : ℕ) (z : ℂ) :
    Real.exp (-2 * (m : ℝ) * fubiniStudyPotential z) = ((1 + ‖z‖ ^ 2) ^ m)⁻¹ := by
  have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hlin : -2 * (m : ℝ) * fubiniStudyPotential z = -(Real.log ((1 + ‖z‖ ^ 2) ^ m)) := by
    rw [fubiniStudyPotential_apply, Real.log_pow]
    ring
  rw [hlin, Real.exp_neg, Real.exp_log (pow_pos hpos m)]

private lemma hasDerivAt_radialPotential (t : ℝ) :
    HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * Real.log (1 + s ^ 2)) (t / (1 + t ^ 2)) t := by
  have hquad : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
    convert (hasDerivAt_pow 2 t).const_add 1 using 1
    ring
  convert (hquad.log (by positivity)).const_mul (1 / 2 : ℝ) using 1
  ring

private lemma abs_radialPotential_deriv_le (t : ℝ) : |t / (1 + t ^ 2)| ≤ (1 / 2 : ℝ) := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  nlinarith [sq_nonneg (|t| - 1), sq_abs t]

private lemma radialPotential_sub_le_of_lt {a b : ℝ} (hab : a < b) :
    |(1 / 2 : ℝ) * Real.log (1 + a ^ 2) - (1 / 2 : ℝ) * Real.log (1 + b ^ 2)| ≤
      (1 / 2 : ℝ) * |a - b| := by
  let g : ℝ → ℝ := fun s => (1 / 2 : ℝ) * Real.log (1 + s ^ 2)
  have hcont : ContinuousOn g (Set.Icc a b) :=
    fun s _ => (hasDerivAt_radialPotential s).continuousAt.continuousWithinAt
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun s => s / (1 + s ^ 2)) hab hcont
    (fun s _ => hasDerivAt_radialPotential s)
  have hgb_ga : g b - g a = (c / (1 + c ^ 2)) * (b - a) :=
    ((eq_div_iff (sub_pos.mpr hab).ne').mp hc).symm
  calc
    |g a - g b| = |g b - g a| := abs_sub_comm (g a) (g b)
    _ = |c / (1 + c ^ 2)| * |b - a| := by rw [hgb_ga, abs_mul]
    _ ≤ (1 / 2 : ℝ) * |b - a| :=
      mul_le_mul_of_nonneg_right (abs_radialPotential_deriv_le c) (abs_nonneg _)
    _ = (1 / 2 : ℝ) * |a - b| := by rw [abs_sub_comm]

theorem abs_fubiniStudyPotential_sub_le (z w : ℂ) :
    |fubiniStudyPotential z - fubiniStudyPotential w| ≤ (1 / 2 : ℝ) * dist z w := by
  have hrad : |fubiniStudyPotential z - fubiniStudyPotential w| ≤ (1 / 2 : ℝ) * |‖z‖ - ‖w‖| := by
    rcases lt_trichotomy ‖z‖ ‖w‖ with hlt | heq | hgt
    · exact radialPotential_sub_le_of_lt hlt
    · simp [fubiniStudyPotential, heq]
    · rw [abs_sub_comm (fubiniStudyPotential z), abs_sub_comm ‖z‖]
      exact radialPotential_sub_le_of_lt hgt
  refine le_trans hrad ?_
  rw [dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z w) (by norm_num)

theorem lipschitzWith_fubiniStudyPotential : LipschitzWith (1 / 2) fubiniStudyPotential := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  rw [Real.dist_eq]
  simpa using abs_fubiniStudyPotential_sub_le z w

theorem continuous_fubiniStudyPotential : Continuous fubiniStudyPotential :=
  lipschitzWith_fubiniStudyPotential.continuous

theorem fubiniStudyPotential_inv {z : ℂ} (hz : z ≠ 0) :
    fubiniStudyPotential z⁻¹ = fubiniStudyPotential z - Real.log ‖z‖ := by
  have hsq : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [fubiniStudyPotential_apply, fubiniStudyPotential_apply, norm_inv, inv_pow]
  have hfrac : 1 + (‖z‖ ^ 2)⁻¹ = (1 + ‖z‖ ^ 2) / ‖z‖ ^ 2 := by
    field_simp [hsq.ne']
    ring
  rw [hfrac, Real.log_div hpos.ne' hsq.ne', Real.log_pow]
  ring

/-! ### Part 2: Pointwise Fubini–Study Section Norm, Reciprocal Chart, and Sup-Norm -/

/-- Pointwise squared Fubini–Study norm `‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ m`. -/
noncomputable def fubiniStudyNormSq (m : ℕ) (p : Polynomial ℂ) (z : ℂ) : ℝ :=
  ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ m

@[simp]
theorem fubiniStudyNormSq_apply (m : ℕ) (p : Polynomial ℂ) (z : ℂ) :
    fubiniStudyNormSq m p z = ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ m := rfl

theorem fubiniStudyNormSq_eq_mul_exp (m : ℕ) (p : Polynomial ℂ) (z : ℂ) :
    fubiniStudyNormSq m p z =
      ‖p.eval z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * fubiniStudyPotential z) := by
  rw [fubiniStudyNormSq_apply, exp_neg_two_mul_fubiniStudyPotential, div_eq_mul_inv]

theorem fubiniStudyNormSq_nonneg (m : ℕ) (p : Polynomial ℂ) (z : ℂ) :
    0 ≤ fubiniStudyNormSq m p z := by
  rw [fubiniStudyNormSq_apply]
  positivity

theorem fubiniStudyNormSq_zero_poly (m : ℕ) (z : ℂ) : fubiniStudyNormSq m 0 z = 0 := by
  simp [fubiniStudyNormSq]

theorem fubiniStudyNormSq_eval_zero (m : ℕ) (p : Polynomial ℂ) :
    fubiniStudyNormSq m p 0 = ‖p.coeff 0‖ ^ 2 := by
  rw [fubiniStudyNormSq_apply, ← Polynomial.coeff_zero_eq_eval_zero]
  simp

theorem continuous_fubiniStudyNormSq (m : ℕ) (p : Polynomial ℂ) :
    Continuous (fubiniStudyNormSq m p) :=
  Continuous.div (p.continuous.norm.pow 2) ((continuous_const.add (continuous_norm.pow 2)).pow m)
    fun _ => by positivity

private lemma coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℂ k) f s

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z :=
  map_sum (Polynomial.evalRingHom z) f s

/-- Degree-`m` reciprocal polynomial representing `p` in the infinity chart `w = z⁻¹`. -/
noncomputable def fubiniStudyReciprocal (m : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (m + 1), Polynomial.C (p.coeff (m - k)) * Polynomial.X ^ k

@[simp]
theorem fubiniStudyReciprocal_def (m : ℕ) (p : Polynomial ℂ) :
    fubiniStudyReciprocal m p =
      ∑ k ∈ Finset.range (m + 1), Polynomial.C (p.coeff (m - k)) * Polynomial.X ^ k := rfl

theorem coeff_fubiniStudyReciprocal (m : ℕ) (p : Polynomial ℂ) (k : ℕ) :
    (fubiniStudyReciprocal m p).coeff k = if k ≤ m then p.coeff (m - k) else 0 := by
  rw [fubiniStudyReciprocal_def, coeff_finset_sum_poly]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (m + 1)) k (fun j => p.coeff (m - j))]
  by_cases hkm : k ≤ m
  · have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)
    simp only [hmem, hkm, ↓reduceIte]
  · have hmem : k ∉ Finset.range (m + 1) := by
      rw [Finset.mem_range]
      omega
    simp only [hmem, hkm, ↓reduceIte]

theorem natDegree_fubiniStudyReciprocal_le (m : ℕ) (p : Polynomial ℂ) :
    (fubiniStudyReciprocal m p).natDegree ≤ m := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_fubiniStudyReciprocal]
  split_ifs with hkm
  · omega
  · rfl

theorem fubiniStudyReciprocal_involutive {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m) :
    fubiniStudyReciprocal m (fubiniStudyReciprocal m p) = p := by
  ext k
  rw [coeff_fubiniStudyReciprocal]
  split_ifs with hkm
  · rw [coeff_fubiniStudyReciprocal]
    have hsub_le : m - k ≤ m := Nat.sub_le m k
    simp only [hsub_le, ↓reduceIte, Nat.sub_sub_self hkm]
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem eval_zero_fubiniStudyReciprocal (m : ℕ) (p : Polynomial ℂ) :
    (fubiniStudyReciprocal m p).eval 0 = p.coeff m := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_fubiniStudyReciprocal]
  simp

theorem fubiniStudyNormSq_fubiniStudyReciprocal_zero (m : ℕ) (p : Polynomial ℂ) :
    fubiniStudyNormSq m (fubiniStudyReciprocal m p) 0 = ‖p.coeff m‖ ^ 2 := by
  rw [fubiniStudyNormSq_eval_zero, coeff_fubiniStudyReciprocal]
  simp

theorem eval_fubiniStudyReciprocal_inv {m : ℕ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ m) {z : ℂ} (hz : z ≠ 0) :
    (fubiniStudyReciprocal m p).eval z⁻¹ = p.eval z / z ^ m := by
  rw [eq_div_iff (pow_ne_zero m hz), fubiniStudyReciprocal_def, eval_finset_sum_poly,
    Finset.sum_mul]
  have hsum :
      ∑ k ∈ Finset.range (m + 1),
          (Polynomial.C (p.coeff (m - k)) * Polynomial.X ^ k).eval z⁻¹ * z ^ m =
        ∑ k ∈ Finset.range (m + 1), p.coeff (m - k) * z ^ (m - k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hsplit : z ^ m = z ^ k * z ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
    rw [hsplit, inv_pow, mul_assoc (p.coeff (m - k)), ← mul_assoc ((z ^ k)⁻¹),
      inv_mul_cancel₀ (pow_ne_zero k hz), one_mul]
  have hrefl := Finset.sum_range_reflect (fun j => p.coeff j * z ^ j) (m + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  rw [hsum, hrefl, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp) z]

theorem fubiniStudyNormSq_fubiniStudyReciprocal_inv {m : ℕ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ m) {z : ℂ} (hz : z ≠ 0) :
    fubiniStudyNormSq m (fubiniStudyReciprocal m p) z⁻¹ = fubiniStudyNormSq m p z := by
  have hsq : ‖z‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hz)).ne'
  rw [fubiniStudyNormSq_apply, fubiniStudyNormSq_apply, eval_fubiniStudyReciprocal_inv hp hz,
    norm_div, norm_pow, div_pow, ← pow_mul, mul_comm m 2, pow_mul, norm_inv, inv_pow]
  have h1 : 1 + (‖z‖ ^ 2)⁻¹ = (1 + ‖z‖ ^ 2) / ‖z‖ ^ 2 := by
    field_simp [hsq]
    ring
  rw [h1, div_pow, div_div_div_cancel_right₀ (pow_ne_zero m hsq)]

theorem tendsto_fubiniStudyNormSq_cobounded {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m) :
    Filter.Tendsto (fubiniStudyNormSq m p) (Bornology.cobounded ℂ) (nhds (‖p.coeff m‖ ^ 2)) := by
  have ht0 :=
    ((continuous_fubiniStudyNormSq m (fubiniStudyReciprocal m p)).continuousAt (x := 0)).tendsto
  rw [fubiniStudyNormSq_fubiniStudyReciprocal_zero] at ht0
  have hev_inv : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z⁻¹ ∈ ({0}ᶜ : Set ℂ) :=
    Filter.tendsto_inv₀_cobounded'.eventually self_mem_nhdsWithin
  refine (ht0.comp Filter.tendsto_inv₀_cobounded).congr' ?_
  filter_upwards [hev_inv] with z hz
  exact fubiniStudyNormSq_fubiniStudyReciprocal_inv hp (fun h0 => hz (by simp [h0]))

theorem univ_eq_closedBall_union_inv_closedBall :
    (Set.univ : Set ℂ) = {z : ℂ | ‖z‖ ≤ 1} ∪ {z : ℂ | ‖z⁻¹‖ ≤ 1} := by
  ext z
  simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred, true_iff]
  rcases le_or_gt ‖z‖ 1 with hle | hgt
  · exact Or.inl hle
  · right
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt hgt)

/-- Global projective squared Fubini–Study sup-norm on `ℙ¹(ℂ) = ℂ ∪ {∞}`. -/
noncomputable def fubiniStudySupSq (m : ℕ) (p : Polynomial ℂ) : ℝ :=
  sSup (insert (‖p.coeff m‖ ^ 2) (Set.range (fubiniStudyNormSq m p)))

@[simp]
theorem fubiniStudySupSq_def (m : ℕ) (p : Polynomial ℂ) :
    fubiniStudySupSq m p =
      sSup (insert (‖p.coeff m‖ ^ 2) (Set.range (fubiniStudyNormSq m p))) := rfl

theorem insert_range_fubiniStudyNormSq_eq_union_closedBall {m : ℕ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ m) :
    insert (‖p.coeff m‖ ^ 2) (Set.range (fubiniStudyNormSq m p)) =
      fubiniStudyNormSq m p '' Metric.closedBall 0 1 ∪
        fubiniStudyNormSq m (fubiniStudyReciprocal m p) '' Metric.closedBall 0 1 := by
  ext y
  simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_union, Set.mem_image,
    Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro (rfl | ⟨z, rfl⟩)
    · exact Or.inr ⟨0, by simp, fubiniStudyNormSq_fubiniStudyReciprocal_zero m p⟩
    · rcases le_or_gt ‖z‖ 1 with hle | hgt
      · exact Or.inl ⟨z, hle, rfl⟩
      · right
        have hzne : z ≠ 0 := by
          rintro rfl
          norm_num at hgt
        refine ⟨z⁻¹, ?_, fubiniStudyNormSq_fubiniStudyReciprocal_inv hp hzne⟩
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (le_of_lt hgt)
  · rintro (⟨z, _, rfl⟩ | ⟨w, _, rfl⟩)
    · exact Or.inr ⟨z, rfl⟩
    · by_cases hw : w = 0
      · subst hw
        exact Or.inl (fubiniStudyNormSq_fubiniStudyReciprocal_zero m p)
      · right
        refine ⟨w⁻¹, ?_⟩
        conv_rhs => rw [← inv_inv w]
        exact (fubiniStudyNormSq_fubiniStudyReciprocal_inv hp (inv_ne_zero hw)).symm

private lemma isCompact_union_closedBall_images (m : ℕ) (p : Polynomial ℂ) :
    IsCompact
      (fubiniStudyNormSq m p '' Metric.closedBall 0 1 ∪
        fubiniStudyNormSq m (fubiniStudyReciprocal m p) '' Metric.closedBall 0 1) :=
  ((isCompact_closedBall (0 : ℂ) 1).image (continuous_fubiniStudyNormSq m p)).union
    ((isCompact_closedBall (0 : ℂ) 1).image
      (continuous_fubiniStudyNormSq m (fubiniStudyReciprocal m p)))

theorem bddAbove_insert_range_fubiniStudyNormSq {m : ℕ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ m) :
    BddAbove (insert (‖p.coeff m‖ ^ 2) (Set.range (fubiniStudyNormSq m p))) := by
  rw [insert_range_fubiniStudyNormSq_eq_union_closedBall hp]
  exact (isCompact_union_closedBall_images m p).bddAbove

theorem fubiniStudySupSq_eq_max_closedBall {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m) :
    fubiniStudySupSq m p =
      max (sSup (fubiniStudyNormSq m p '' Metric.closedBall 0 1))
        (sSup (fubiniStudyNormSq m (fubiniStudyReciprocal m p) '' Metric.closedBall 0 1)) := by
  rw [fubiniStudySupSq_def, insert_range_fubiniStudyNormSq_eq_union_closedBall hp]
  have hne : (Metric.closedBall (0 : ℂ) 1).Nonempty := ⟨0, by simp⟩
  exact csSup_union
    (((isCompact_closedBall (0 : ℂ) 1).image (continuous_fubiniStudyNormSq m p)).bddAbove)
    (hne.image _)
    (((isCompact_closedBall (0 : ℂ) 1).image
      (continuous_fubiniStudyNormSq m (fubiniStudyReciprocal m p))).bddAbove)
    (hne.image _)

theorem exists_mem_closedBall_eq_fubiniStudySupSq {m : ℕ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ m) :
    ∃ z ∈ Metric.closedBall (0 : ℂ) 1,
      fubiniStudyNormSq m p z = fubiniStudySupSq m p ∨
        fubiniStudyNormSq m (fubiniStudyReciprocal m p) z = fubiniStudySupSq m p := by
  have hmem :
      fubiniStudySupSq m p ∈
        fubiniStudyNormSq m p '' Metric.closedBall 0 1 ∪
          fubiniStudyNormSq m (fubiniStudyReciprocal m p) '' Metric.closedBall 0 1 := by
    rw [fubiniStudySupSq_def, insert_range_fubiniStudyNormSq_eq_union_closedBall hp]
    exact (isCompact_union_closedBall_images m p).sSup_mem
      (Set.Nonempty.inl ⟨fubiniStudyNormSq m p 0, 0, by simp, rfl⟩)
  rcases hmem with ⟨z, hz, hzeq⟩ | ⟨z, hz, hzeq⟩
  · exact ⟨z, hz, Or.inl hzeq⟩
  · exact ⟨z, hz, Or.inr hzeq⟩

theorem eq_coeff_sq_or_exists_eq_fubiniStudySupSq {m : ℕ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ m) :
    fubiniStudySupSq m p = ‖p.coeff m‖ ^ 2 ∨
      ∃ z : ℂ, fubiniStudyNormSq m p z = fubiniStudySupSq m p := by
  have hmem :
      fubiniStudySupSq m p ∈ insert (‖p.coeff m‖ ^ 2) (Set.range (fubiniStudyNormSq m p)) := by
    rw [fubiniStudySupSq_def, insert_range_fubiniStudyNormSq_eq_union_closedBall hp]
    exact (isCompact_union_closedBall_images m p).sSup_mem
      (Set.Nonempty.inl ⟨fubiniStudyNormSq m p 0, 0, by simp, rfl⟩)
  exact hmem.imp id fun ⟨z, hz⟩ => ⟨z, hz⟩

theorem fubiniStudyNormSq_le_fubiniStudySupSq {m : ℕ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ m) (z : ℂ) :
    fubiniStudyNormSq m p z ≤ fubiniStudySupSq m p :=
  le_csSup (bddAbove_insert_range_fubiniStudyNormSq hp) (Set.mem_insert_of_mem _ ⟨z, rfl⟩)

theorem norm_coeff_sq_le_fubiniStudySupSq {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m) :
    ‖p.coeff m‖ ^ 2 ≤ fubiniStudySupSq m p :=
  le_csSup (bddAbove_insert_range_fubiniStudyNormSq hp) (Set.mem_insert _ _)

theorem fubiniStudySupSq_eq_sSup_range {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m) :
    fubiniStudySupSq m p = sSup (Set.range (fubiniStudyNormSq m p)) := by
  have hbdd_ins := bddAbove_insert_range_fubiniStudyNormSq hp
  have hbdd_rng : BddAbove (Set.range (fubiniStudyNormSq m p)) :=
    hbdd_ins.mono (Set.subset_insert _ _)
  apply le_antisymm
  · rw [fubiniStudySupSq_def]
    apply csSup_le (Set.insert_nonempty _ _)
    rintro y (rfl | ⟨z, rfl⟩)
    · have ht0 :=
        ((continuous_fubiniStudyNormSq m (fubiniStudyReciprocal m p)).continuousAt
          (x := 0)).tendsto
      rw [fubiniStudyNormSq_fubiniStudyReciprocal_zero] at ht0
      have hreal0 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
      have hc0 := (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp hreal0
      rw [Complex.ofReal_zero] at hc0
      have hinv_zero : Filter.Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) Filter.atTop (nhds 0) := by
        refine hc0.congr fun n => ?_
        dsimp only [Function.comp_apply]
        push_cast
        rfl
      have hseq :
          Filter.Tendsto (fun n : ℕ => fubiniStudyNormSq m p ((n : ℂ) + 1)) Filter.atTop
            (nhds (‖p.coeff m‖ ^ 2)) := by
        refine (ht0.comp hinv_zero).congr fun n => ?_
        have hne : (n : ℂ) + 1 ≠ 0 := by
          exact_mod_cast (Nat.succ_ne_zero n)
        exact fubiniStudyNormSq_fubiniStudyReciprocal_inv hp hne
      exact le_of_tendsto hseq
        (Filter.Eventually.of_forall fun n => le_csSup hbdd_rng ⟨(n : ℂ) + 1, rfl⟩)
    · exact le_csSup hbdd_rng ⟨z, rfl⟩
  · exact csSup_le_csSup hbdd_ins (Set.range_nonempty _) (Set.subset_insert _ _)

theorem fubiniStudySupSq_nonneg {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m) :
    0 ≤ fubiniStudySupSq m p :=
  le_trans (fubiniStudyNormSq_nonneg m p 0) (fubiniStudyNormSq_le_fubiniStudySupSq hp 0)

theorem fubiniStudySupSq_zero_poly (m : ℕ) : fubiniStudySupSq m 0 = 0 := by
  refine le_antisymm (csSup_le (Set.insert_nonempty _ _) ?_)
    (fubiniStudySupSq_nonneg (by simp : (0 : Polynomial ℂ).natDegree ≤ m))
  rintro y (rfl | ⟨z, rfl⟩)
  · simp
  · simp

theorem fubiniStudySupSq_fubiniStudyReciprocal {m : ℕ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ m) :
    fubiniStudySupSq m (fubiniStudyReciprocal m p) = fubiniStudySupSq m p := by
  rw [fubiniStudySupSq_eq_max_closedBall (natDegree_fubiniStudyReciprocal_le m p),
    fubiniStudySupSq_eq_max_closedBall hp, fubiniStudyReciprocal_involutive hp, max_comm]

/-! ### Part 3: Beta Integral, Circle Orthogonality, and Parseval–Bergman $L^2$-Norm -/

private lemma norm_eval_sq_le_sum_div_choose_mul {m : ℕ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ m) (z : ℂ) :
    ‖p.eval z‖ ^ 2 ≤
      (∑ k ∈ Finset.range (m + 1), ‖p.coeff k‖ ^ 2 / (Nat.choose m k : ℝ)) *
        (1 + ‖z‖ ^ 2) ^ m := by
  have hnorm_sum : ‖p.eval z‖ ≤ ∑ k ∈ Finset.range (m + 1), ‖p.coeff k‖ * ‖z‖ ^ k := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp) z]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_pow]
  let u : ℕ → ℝ := fun k => ‖p.coeff k‖ / Real.sqrt (Nat.choose m k : ℝ)
  let v : ℕ → ℝ := fun k => Real.sqrt (Nat.choose m k : ℝ) * ‖z‖ ^ k
  have huv_eq :
      ∑ k ∈ Finset.range (m + 1), ‖p.coeff k‖ * ‖z‖ ^ k =
        ∑ k ∈ Finset.range (m + 1), u k * v k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsqrt_ne : Real.sqrt (Nat.choose m k : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hkm))).ne'
    dsimp [u, v]
    field_simp [hsqrt_ne]
  have hu_sq :
      ∑ k ∈ Finset.range (m + 1), u k ^ 2 =
        ∑ k ∈ Finset.range (m + 1), ‖p.coeff k‖ ^ 2 / (Nat.choose m k : ℝ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [u]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hv_sq : ∑ k ∈ Finset.range (m + 1), v k ^ 2 = (1 + ‖z‖ ^ 2) ^ m := by
    have h1 :
        ∑ k ∈ Finset.range (m + 1), v k ^ 2 =
          ∑ k ∈ Finset.range (m + 1), (‖z‖ ^ 2) ^ k * (1 : ℝ) ^ (m - k) * (Nat.choose m k : ℝ) :=
      by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [v]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm k 2, pow_mul, one_pow,
        mul_one, mul_comm]
    rw [h1, ← add_pow, add_comm]
  calc
    ‖p.eval z‖ ^ 2 ≤ (∑ k ∈ Finset.range (m + 1), u k * v k) ^ 2 := by
      rw [← huv_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
    _ ≤ (∑ k ∈ Finset.range (m + 1), u k ^ 2) * ∑ k ∈ Finset.range (m + 1), v k ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (m + 1)) u v
    _ = (∑ k ∈ Finset.range (m + 1), ‖p.coeff k‖ ^ 2 / (Nat.choose m k : ℝ)) *
          (1 + ‖z‖ ^ 2) ^ m := by rw [hu_sq, hv_sq]

private lemma intervalIntegral_pow_mul_one_sub_pow (n : ℕ) :
    ∀ k : ℕ,
      ∫ t in (0 : ℝ)..1, t ^ k * (1 - t) ^ n =
        (((k + n + 1 : ℕ) : ℝ) * (Nat.choose (k + n) k : ℝ))⁻¹ := by
  induction n with
  | zero =>
    intro k
    simp only [pow_zero, mul_one, add_zero, Nat.choose_self, Nat.cast_one, Nat.cast_add]
    rw [integral_pow]
    simp
  | succ n ih =>
    intro k
    let F : ℝ → ℝ := fun t => (t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (1 - t) ^ (n + 1)
    let f' : ℝ → ℝ := fun t =>
      t ^ k * (1 - t) ^ (n + 1) -
        (((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (t ^ (k + 1) * (1 - t) ^ n)
    have hkp1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f' t) t := by
      intro t _
      have hu : HasDerivAt (fun s : ℝ => s ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (t ^ k) t := by
        convert (hasDerivAt_pow (k + 1) t).div_const ((k + 1 : ℕ) : ℝ) using 1
        simp only [Nat.add_sub_cancel]
        field_simp [hkp1]
      have hv : HasDerivAt (fun s : ℝ => (1 - s) ^ (n + 1))
          (-(((n + 1 : ℕ) : ℝ) * (1 - t) ^ n)) t := by
        have hcomp : HasDerivAt (fun s : ℝ => (1 - s) ^ (n + 1)) _ t :=
          (hasDerivAt_pow (n + 1) (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)
        convert hcomp using 1
        simp only [Nat.add_sub_cancel]
        ring
      convert hu.mul hv using 1
      dsimp [f']
      ring
    have hint1 : IntervalIntegrable (fun t : ℝ => t ^ k * (1 - t) ^ (n + 1))
        MeasureTheory.volume 0 1 :=
      ((continuous_pow k).mul ((continuous_const.sub continuous_id).pow (n + 1))).intervalIntegrable
        0 1
    have hint2 : IntervalIntegrable
        (fun t : ℝ => (((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (t ^ (k + 1) * (1 - t) ^ n))
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul
        ((continuous_pow (k + 1)).mul
          ((continuous_const.sub continuous_id).pow n))).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
    have hF01 : F 1 - F 0 = 0 := by
      simp [F, zero_pow (Nat.succ_ne_zero k), zero_pow (Nat.succ_ne_zero n)]
    rw [hF01] at hftc
    have hsub :
        ∫ t in (0 : ℝ)..1, t ^ k * (1 - t) ^ (n + 1) =
          (((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
            ∫ t in (0 : ℝ)..1, t ^ (k + 1) * (1 - t) ^ n := by
      have hsplit := intervalIntegral.integral_sub hint1 hint2
      dsimp [f'] at hftc
      rw [hsplit, intervalIntegral.integral_const_mul] at hftc
      linarith
    rw [hsub, ih (k + 1)]
    have hadd1 : k + 1 + n = k + n + 1 := by omega
    have hadd2 : k + (n + 1) = k + n + 1 := by omega
    rw [hadd1, hadd2]
    have hbinom_nat :
        (k + 1) * Nat.choose (k + n + 1) (k + 1) = (n + 1) * Nat.choose (k + n + 1) k := by
      have h1 := Nat.add_one_mul_choose_eq (k + n) k
      have hsym := Nat.add_one_mul_choose_eq (k + n) n
      have hc1 : Nat.choose (k + n) n = Nat.choose (k + n) k := by
        simpa [Nat.add_sub_cancel_left] using Nat.choose_symm (by omega : k ≤ k + n)
      have hc2 : Nat.choose (k + n + 1) (n + 1) = Nat.choose (k + n + 1) k := by
        have hsub2 : k + n + 1 - k = n + 1 := by omega
        rw [← hsub2]
        exact Nat.choose_symm (by omega : k ≤ k + n + 1)
      rw [hc1, hc2] at hsym
      linarith
    have hbinom_real :
        ((k + 1 : ℕ) : ℝ) * (Nat.choose (k + n + 1) (k + 1) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (Nat.choose (k + n + 1) k : ℝ) := by exact_mod_cast hbinom_nat
    have hnp1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hkn2 : ((k + n + 1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hch1 : (Nat.choose (k + n + 1) (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hch0 : (Nat.choose (k + n + 1) k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    field_simp [hkp1, hnp1, hkn2, hch1, hch0]
    nlinarith [hbinom_real]

theorem beta_integral_Icc {m k : ℕ} (hk : k ≤ m) :
    ∫ t in Set.Icc (0 : ℝ) 1, t ^ k * (1 - t) ^ (m - k) =
      (((m : ℝ) + 1) * (Nat.choose m k : ℝ))⁻¹ := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral_pow_mul_one_sub_pow (m - k) k, Nat.add_sub_of_le hk]
  push_cast
  rfl

private lemma integrableOn_two_mul_div_one_add_sq_sq :
    MeasureTheory.IntegrableOn (fun r : ℝ => 2 * r / (1 + r ^ 2) ^ 2) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun r => -(1 + r ^ 2)⁻¹
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt g (2 * r / (1 + r ^ 2) ^ 2) r := by
    intro r _
    have hq : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * r) r := by
      convert (hasDerivAt_pow 2 r).const_add 1 using 1
      ring
    convert (hq.inv (by positivity)).neg using 1
    ring
  have hnonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ 2 * r / (1 + r ^ 2) ^ 2 := fun r hr => by
    have hr0 : 0 ≤ r := le_of_lt hr
    positivity
  have h1 : Filter.Tendsto (fun r : ℝ => 1 + r ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ 1 (Filter.tendsto_pow_atTop (by norm_num))
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg
    (by simpa [g] using (tendsto_inv_atTop_zero.comp h1).neg)

private lemma integrableOn_radial_fubiniStudy {m k : ℕ} (hk : k ≤ m) :
    MeasureTheory.IntegrableOn
      (fun r : ℝ => 2 * r * (r ^ 2) ^ k / (1 + r ^ 2) ^ (m + 2)) (Set.Ioi 0) := by
  have hcont : Continuous (fun r : ℝ => 2 * r * (r ^ 2) ^ k / (1 + r ^ 2) ^ (m + 2)) :=
    Continuous.div ((continuous_const.mul continuous_id).mul ((continuous_pow 2).pow k))
      ((continuous_const.add (continuous_pow 2)).pow (m + 2)) fun _ => by positivity
  refine integrableOn_two_mul_div_one_add_sq_sq.mono' hcont.aestronglyMeasurable ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with r hr
  have hr0 : 0 ≤ r := le_of_lt hr
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow_le : (r ^ 2) ^ k ≤ (1 + r ^ 2) ^ m :=
    le_trans (pow_le_pow_left₀ (sq_nonneg r) (by linarith) k)
      (pow_le_pow_right₀ (by nlinarith [sq_nonneg r]) hk)
  have hden_pos : 0 < (1 + r ^ 2) ^ m := by positivity
  have hden2_pos : 0 < (1 + r ^ 2) ^ 2 := by positivity
  rw [pow_add _ m 2, div_le_iff₀ (mul_pos hden_pos hden2_pos)]
  calc
    2 * r * (r ^ 2) ^ k ≤ 2 * r * (1 + r ^ 2) ^ m :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = 2 * r / (1 + r ^ 2) ^ 2 * ((1 + r ^ 2) ^ m * (1 + r ^ 2) ^ 2) := by
      field_simp [hden2_pos.ne']

theorem radial_fubiniStudy_integral {m k : ℕ} (hk : k ≤ m) :
    ∫ r in Set.Ioi (0 : ℝ), 2 * r * (r ^ 2) ^ k / (1 + r ^ 2) ^ (m + 2) =
      (((m : ℝ) + 1) * (Nat.choose m k : ℝ))⁻¹ := by
  let ψ : ℝ → ℝ := fun r => r ^ 2 / (1 + r ^ 2)
  let ψ' : ℝ → ℝ := fun r => 2 * r / (1 + r ^ 2) ^ 2
  let g : ℝ → ℝ := fun t => t ^ k * (1 - t) ^ (m - k)
  have hψ_deriv : ∀ r : ℝ, HasDerivAt ψ (ψ' r) r := by
    intro r
    have hnum : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      convert hasDerivAt_pow 2 r using 1
      ring
    convert hnum.div (hnum.const_add 1) (by positivity) using 1
    dsimp [ψ']
    ring
  have hψ'_cont : Continuous ψ' :=
    Continuous.div (continuous_const.mul continuous_id)
      ((continuous_const.add (continuous_pow 2)).pow 2) fun _ => by positivity
  have hg_cont : Continuous g :=
    (continuous_pow k).mul ((continuous_const.sub continuous_id).pow (m - k))
  have hcomp_eq :
      ∀ r : ℝ, (g ∘ ψ) r * ψ' r = 2 * r * (r ^ 2) ^ k / (1 + r ^ 2) ^ (m + 2) := by
    intro r
    have hpos : 1 + r ^ 2 ≠ 0 := by positivity
    have h1sub : 1 - r ^ 2 / (1 + r ^ 2) = 1 / (1 + r ^ 2) := by
      field_simp [hpos]
      ring
    dsimp [g, ψ, ψ']
    rw [h1sub, div_pow, one_div, inv_pow]
    have hexp : k + (m - k) + 2 = m + 2 := by omega
    calc
      (r ^ 2) ^ k / (1 + r ^ 2) ^ k * ((1 + r ^ 2) ^ (m - k))⁻¹ * (2 * r / (1 + r ^ 2) ^ 2) =
          2 * r * (r ^ 2) ^ k / ((1 + r ^ 2) ^ k * (1 + r ^ 2) ^ (m - k) * (1 + r ^ 2) ^ 2) := by
        field_simp [hpos]
      _ = 2 * r * (r ^ 2) ^ k / (1 + r ^ 2) ^ (m + 2) := by rw [← pow_add, ← pow_add, hexp]
  have hinterval_eq :
      ∀ R : ℝ,
        ∫ r in (0 : ℝ)..R, 2 * r * (r ^ 2) ^ k / (1 + r ^ 2) ^ (m + 2) =
          ∫ t in (0 : ℝ)..ψ R, g t := by
    intro R
    have hsub :=
      intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := R)
        (fun r _ => hψ_deriv r) hψ'_cont.continuousOn hg_cont
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    rw [hψ0] at hsub
    simp_rw [← hcomp_eq]
    exact hsub
  have htend_lhs :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_radial_fubiniStudy hk)
      Filter.tendsto_id
  have hψ_tendsto : Filter.Tendsto ψ Filter.atTop (nhds 1) := by
    have heq : ψ = fun r : ℝ => 1 - (1 + r ^ 2)⁻¹ := by
      ext r
      have hpos : 1 + r ^ 2 ≠ 0 := by positivity
      dsimp [ψ]
      field_simp [hpos]
      ring
    rw [heq]
    have h1 : Filter.Tendsto (fun r : ℝ => 1 + r ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ 1 (Filter.tendsto_pow_atTop (by norm_num))
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp h1)
  have hprim_cont : Continuous (fun x : ℝ => ∫ t in (0 : ℝ)..x, g t) :=
    intervalIntegral.continuous_primitive (fun a b => hg_cont.intervalIntegrable a b) 0
  have htend_comp :
      Filter.Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..ψ R, g t) Filter.atTop
        (nhds (∫ t in (0 : ℝ)..1, g t)) :=
    (hprim_cont.continuousAt.tendsto).comp hψ_tendsto
  have htend_rhs :
      Filter.Tendsto
        (fun R : ℝ => ∫ r in (0 : ℝ)..R, 2 * r * (r ^ 2) ^ k / (1 + r ^ 2) ^ (m + 2))
        Filter.atTop (nhds (∫ t in (0 : ℝ)..1, g t)) :=
    htend_comp.congr fun R => (hinterval_eq R).symm
  rw [tendsto_nhds_unique htend_lhs htend_rhs, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact beta_integral_Icc hk

private lemma hasDerivAt_exp_int_mul (n : ℤ) (hc_ne : (n : ℂ) * Complex.I ≠ 0) (θ : ℝ) :
    HasDerivAt
      (fun s : ℝ => Complex.exp ((n : ℂ) * (s : ℂ) * Complex.I) / ((n : ℂ) * Complex.I))
      (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) θ := by
  have hlin : HasDerivAt (fun s : ℝ => (n : ℂ) * (s : ℂ) * Complex.I) ((n : ℂ) * Complex.I) θ := by
    have h0 := ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (n : ℂ)).mul_const Complex.I
    simpa using h0
  convert (hlin.cexp).div_const ((n : ℂ) * Complex.I) using 1
  rw [mul_comm, mul_div_cancel_right₀ _ hc_ne]

theorem integral_exp_int_mul_two_pi (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hn
  · subst hn
    simp
  · have hc_ne : (n : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
    have hint :
        IntervalIntegrable (fun θ : ℝ => Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I))
          MeasureTheory.volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const)).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hasDerivAt_exp_int_mul n hc_ne θ) hint]
    have harg : (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast
      ring
    have hexp2pi : Complex.exp ((n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    have hexp0 : Complex.exp ((n : ℂ) * ((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
    rw [hexp2pi, hexp0, sub_self]

private lemma integral_exp_int_mul_neg_pi_pi (n : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hn
  · subst hn
    simp
    ring
  · have hc_ne : (n : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
    have hint :
        IntervalIntegrable (fun θ : ℝ => Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I))
          MeasureTheory.volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const)).intervalIntegrable (-Real.pi) Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hasDerivAt_exp_int_mul n hc_ne θ) hint]
    have hdiff :
        (n : ℂ) * (Real.pi : ℂ) * Complex.I =
          (n : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I +
            (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast
      ring
    have hexp_eq :
        Complex.exp ((n : ℂ) * (Real.pi : ℂ) * Complex.I) =
          Complex.exp ((n : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
    rw [hexp_eq, sub_self]

private lemma continuous_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun θ : ℝ => ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ θ in a..b, (∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) MeasureTheory.volume a b :=
      (hf i (Finset.mem_insert_self i s)).intervalIntegrable a b
    have hfs : IntervalIntegrable (fun θ => ∑ j ∈ s, f j θ) MeasureTheory.volume a b :=
      (continuous_finset_sum_complex s f fun j hj =>
        hf j (Finset.mem_insert_of_mem hj)).intervalIntegrable a b
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi hfs, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem integral_norm_eval_circle {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m) (r : ℝ) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ‖p.eval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 =
      2 * Real.pi * ∑ k ∈ Finset.range (m + 1), ‖p.coeff k‖ ^ 2 * (r ^ 2) ^ k := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  let c : ℕ → ℂ := fun k => p.coeff k * (r : ℂ) ^ k
  let diffInt : ℕ → ℕ → ℤ := fun j k => (k : ℤ) - (j : ℤ)
  let term : ℕ → ℕ → ℝ → ℂ := fun j k θ =>
    (starRingEnd ℂ (c j) * c k) * Complex.exp ((diffInt j k : ℂ) * (θ : ℂ) * Complex.I)
  let G : ℝ → ℂ := fun θ => ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), term j k θ
  have hterm_cont : ∀ j k : ℕ, Continuous (term j k) := fun _ _ =>
    continuous_const.mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have hpointwise :
      ∀ θ : ℝ, ‖p.eval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 = (G θ).re := by
    intro θ
    let w : ℂ := p.eval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    have hw_norm : ‖w‖ ^ 2 = (starRingEnd ℂ w * w).re := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hw_sum : w = ∑ k ∈ Finset.range (m + 1), c k * Complex.exp ((θ : ℂ) * Complex.I) ^ k :=
      by
      dsimp [w, c]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, ← mul_assoc]
    have hprod : starRingEnd ℂ w * w = G θ := by
      rw [hw_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul, map_pow]
      have hconj_exp :
          starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) =
            Complex.exp (-((θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_conj]
        simp
      rw [hconj_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have hexp_mul :
          Complex.exp ((j : ℂ) * -((θ : ℂ) * Complex.I)) *
              Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) =
            Complex.exp ((diffInt j k : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        dsimp [diffInt]
        push_cast
        ring
      dsimp [term]
      rw [← hexp_mul]
      ring
    rw [hw_norm, hprod]
  simp_rw [hpointwise]
  have hG_cont : Continuous G :=
    continuous_finset_sum_complex _ _ fun j _ =>
      continuous_finset_sum_complex _ _ fun k _ => hterm_cont j k
  change ∫ θ in (-Real.pi)..Real.pi, Complex.reCLM (G θ) = _
  rw [Complex.reCLM.intervalIntegral_comp_comm (hG_cont.intervalIntegrable (-Real.pi) Real.pi)]
  have hG_int :
      ∫ θ in (-Real.pi)..Real.pi, G θ =
        ∑ j ∈ Finset.range (m + 1), (starRingEnd ℂ (c j) * c j) * (2 * Real.pi : ℂ) := by
    dsimp [G]
    rw [intervalIntegral_finset_sum_complex _ _ _ _ fun j _ =>
      continuous_finset_sum_complex _ _ fun k _ => hterm_cont j k]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [intervalIntegral_finset_sum_complex _ _ _ _ fun k _ => hterm_cont j k]
    have hinner :
        ∑ k ∈ Finset.range (m + 1), ∫ θ in (-Real.pi)..Real.pi, term j k θ =
          ∑ k ∈ Finset.range (m + 1),
            if k = j then (starRingEnd ℂ (c j) * c k) * (2 * Real.pi : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [term]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_neg_pi_pi (diffInt j k)]
      split_ifs with hsub hkj
      · rfl
      · dsimp [diffInt] at hsub
        omega
      · dsimp [diffInt] at hsub
        omega
      · exact mul_zero _
    let diagTerm : ℕ → ℂ := fun k => (starRingEnd ℂ (c j) * c k) * (2 * Real.pi : ℂ)
    rw [hinner, Finset.sum_ite_eq' (Finset.range (m + 1)) j diagTerm]
    simp only [hj, ↓reduceIte, diagTerm]
  change (∫ θ in (-Real.pi)..Real.pi, G θ).re = _
  rw [hG_int, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcc : starRingEnd ℂ (c k) * c k = ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hck_norm : ‖c k‖ ^ 2 = ‖p.coeff k‖ ^ 2 * (r ^ 2) ^ k := by
    dsimp [c]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul,
      mul_comm k 2, pow_mul, sq_abs]
  have h1 :
      ((‖p.coeff k‖ ^ 2 * (r ^ 2) ^ k : ℝ) : ℂ) * (2 * ↑Real.pi) =
        ((2 * Real.pi * (‖p.coeff k‖ ^ 2 * (r ^ 2) ^ k) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcc, hck_norm, h1, Complex.ofReal_re]

/-- Squared Fubini–Study $L^2$-norm `π⁻¹ * ∫ z : ℂ, ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (m + 2)`. -/
noncomputable def fubiniStudyL2Sq (m : ℕ) (p : Polynomial ℂ) : ℝ :=
  (Real.pi)⁻¹ * ∫ z : ℂ, ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (m + 2)

@[simp]
theorem fubiniStudyL2Sq_def (m : ℕ) (p : Polynomial ℂ) :
    fubiniStudyL2Sq m p = (Real.pi)⁻¹ * ∫ z : ℂ, ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (m + 2) := rfl

private lemma polarCoord_symm_eq_mul_exp (q : ℝ × ℝ) :
    Complex.polarCoord.symm q = (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.cos_add_sin_I]

private lemma norm_polarCoord_symm_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖Complex.polarCoord.symm (r, θ)‖ = r := by
  rw [polarCoord_symm_eq_mul_exp, norm_mul, Complex.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma integrableOn_polar_fubiniStudyL2 {m : ℕ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ m) :
    MeasureTheory.IntegrableOn
      (fun q : ℝ × ℝ =>
        q.1 * (‖p.eval (Complex.polarCoord.symm q)‖ ^ 2 /
          (1 + ‖Complex.polarCoord.symm q‖ ^ 2) ^ (m + 2)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
  let S : ℝ := ∑ k ∈ Finset.range (m + 1), ‖p.coeff k‖ ^ 2 / (Nat.choose m k : ℝ)
  have hrad_int := integrableOn_two_mul_div_one_add_sq_sq.const_mul S
  have hvol_ioo : MeasureTheory.volume (Set.Ioo (-Real.pi) Real.pi) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hang_int : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (-Real.pi) Real.pi) :=
    MeasureTheory.integrableOn_const hvol_ioo
  have hprod_int :
      MeasureTheory.IntegrableOn
        (fun q : ℝ × ℝ => (S * (2 * q.1 / (1 + q.1 ^ 2) ^ 2)) * (1 : ℝ))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod ℝ ℝ,
      ← MeasureTheory.Measure.prod_restrict]
    exact hrad_int.mul_prod hang_int
  have hsymm_cont : Continuous Complex.polarCoord.symm := by
    rw [show (Complex.polarCoord.symm : (ℝ × ℝ) → ℂ) =
        fun q => (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I) from
      funext polarCoord_symm_eq_mul_exp]
    exact (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hcont :
      Continuous
        (fun q : ℝ × ℝ =>
          q.1 * (‖p.eval (Complex.polarCoord.symm q)‖ ^ 2 /
            (1 + ‖Complex.polarCoord.symm q‖ ^ 2) ^ (m + 2))) :=
    continuous_fst.mul
      (Continuous.div ((p.continuous.comp hsymm_cont).norm.pow 2)
        ((continuous_const.add (hsymm_cont.norm.pow 2)).pow (m + 2)) fun _ => by positivity)
  refine hprod_int.mono' hcont.aestronglyMeasurable ?_
  rw [MeasureTheory.ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)]
  filter_upwards with q hq
  have hr0 : 0 ≤ q.1 := le_of_lt hq.1
  have hnorm_q : ‖Complex.polarCoord.symm q‖ = q.1 := norm_polarCoord_symm_of_nonneg hr0 q.2
  rw [Real.norm_of_nonneg (by positivity), mul_one, hnorm_q]
  have hcs := norm_eval_sq_le_sum_div_choose_mul hp (Complex.polarCoord.symm q)
  rw [hnorm_q] at hcs
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ => by positivity
  have hden_m : 0 < (1 + q.1 ^ 2) ^ m := by positivity
  have hden_2 : 0 < (1 + q.1 ^ 2) ^ 2 := by positivity
  have hdiv_le :
      ‖p.eval (Complex.polarCoord.symm q)‖ ^ 2 / (1 + q.1 ^ 2) ^ (m + 2) ≤
        S / (1 + q.1 ^ 2) ^ 2 := by
    rw [pow_add _ m 2, div_le_div_iff₀ (mul_pos hden_m hden_2) hden_2]
    calc
      ‖p.eval (Complex.polarCoord.symm q)‖ ^ 2 * (1 + q.1 ^ 2) ^ 2 ≤
          S * (1 + q.1 ^ 2) ^ m * (1 + q.1 ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hcs hden_2.le
      _ = S * ((1 + q.1 ^ 2) ^ m * (1 + q.1 ^ 2) ^ 2) := by ring
  calc
    q.1 * (‖p.eval (Complex.polarCoord.symm q)‖ ^ 2 / (1 + q.1 ^ 2) ^ (m + 2)) ≤
        q.1 * (S / (1 + q.1 ^ 2) ^ 2) := mul_le_mul_of_nonneg_left hdiv_le hr0
    _ = (q.1 * S) / (1 + q.1 ^ 2) ^ 2 := by ring
    _ ≤ (S * (2 * q.1)) / (1 + q.1 ^ 2) ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) hden_2.le
    _ = S * (2 * q.1 / (1 + q.1 ^ 2) ^ 2) := by ring

theorem integrable_fubiniStudyL2_integrand {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m) :
    MeasureTheory.Integrable (fun z : ℂ => ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (m + 2)) := by
  let f : ℂ → ℝ := fun z => ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (m + 2)
  have hf_cont : Continuous f :=
    Continuous.div (p.continuous.norm.pow 2)
      ((continuous_const.add (continuous_norm.pow 2)).pow (m + 2)) fun _ => by positivity
  refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_def]
  have hlin := Complex.lintegral_comp_polarCoord_symm (fun z => ‖f z‖ₑ)
  change (∫⁻ z : ℂ, ‖f z‖ₑ) < ⊤
  rw [← hlin, polarCoord_target]
  have hfin := (integrableOn_polar_fubiniStudyL2 hp).hasFiniteIntegral
  rw [MeasureTheory.hasFiniteIntegral_def] at hfin
  refine lt_of_le_of_lt (MeasureTheory.lintegral_mono_ae ?_) hfin
  rw [MeasureTheory.ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)]
  filter_upwards with q hq
  have hr0 : 0 ≤ q.1 := le_of_lt hq.1
  have hf0 : 0 ≤ f (Complex.polarCoord.symm q) := by
    dsimp [f]
    positivity
  simp only [smul_eq_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hf0]
  rw [← ENNReal.ofReal_mul hr0]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private lemma setIntegral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (A : Set ℝ) (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) A) :
    MeasureTheory.IntegrableOn (fun r => ∑ i ∈ s, f i r) A ∧
      ∫ r in A, (∑ i ∈ s, f i r) = ∑ i ∈ s, ∫ r in A, f i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : MeasureTheory.IntegrableOn (f i) A := hf i (Finset.mem_insert_self i s)
    obtain ⟨hfs, hsum_eq⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hfi.add hfs, by rw [MeasureTheory.integral_add hfi hfs, hsum_eq]⟩

theorem fubiniStudyL2Sq_eq_sum {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m) :
    fubiniStudyL2Sq m p =
      ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1), ‖p.coeff k‖ ^ 2 / (Nat.choose m k : ℝ) := by
  let f : ℂ → ℝ := fun z => ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (m + 2)
  rw [fubiniStudyL2Sq_def]
  have hpolar := Complex.integral_comp_polarCoord_symm f
  simp only [smul_eq_mul] at hpolar
  change (Real.pi)⁻¹ * ∫ z : ℂ, f z = _
  rw [← hpolar, polarCoord_target]
  have hprod_int :
      MeasureTheory.IntegrableOn (fun q : ℝ × ℝ => q.1 * f (Complex.polarCoord.symm q))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi)
        (MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
    exact integrableOn_polar_fubiniStudyL2 hp
  have hfubini :
      ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          q.1 * f (Complex.polarCoord.symm q) =
        ∫ r in Set.Ioi (0 : ℝ),
          ∫ θ in Set.Ioo (-Real.pi) Real.pi, r * f (Complex.polarCoord.symm (r, θ)) := by
    rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
    exact MeasureTheory.setIntegral_prod _ hprod_int
  rw [hfubini]
  have hslice_eq :
      ∫ r in Set.Ioi (0 : ℝ),
          ∫ θ in Set.Ioo (-Real.pi) Real.pi, r * f (Complex.polarCoord.symm (r, θ)) =
        ∫ r in Set.Ioi (0 : ℝ),
          Real.pi * ∑ k ∈ Finset.range (m + 1),
            ‖p.coeff k‖ ^ 2 * (2 * r * (r ^ 2) ^ k / (1 + r ^ 2) ^ (m + 2)) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    have hr0 : 0 ≤ r := le_of_lt hr
    have hinner :
        (fun θ : ℝ => r * f (Complex.polarCoord.symm (r, θ))) =
          fun θ : ℝ =>
            (r / (1 + r ^ 2) ^ (m + 2)) *
              ‖p.eval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
      ext θ
      dsimp [f]
      rw [norm_polarCoord_symm_of_nonneg hr0 θ, polarCoord_symm_eq_mul_exp]
      ring
    rw [hinner, MeasureTheory.integral_const_mul, integral_norm_eval_circle hp r, ← mul_assoc,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hslice_eq, MeasureTheory.integral_const_mul, ← mul_assoc,
    inv_mul_cancel₀ Real.pi_pos.ne', one_mul]
  have hsum_int :=
    (setIntegral_finset_sum_real (Finset.range (m + 1))
      (fun k r => ‖p.coeff k‖ ^ 2 * (2 * r * (r ^ 2) ^ k / (1 + r ^ 2) ^ (m + 2)))
      (Set.Ioi 0) fun k hk =>
        (integrableOn_radial_fubiniStudy
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_mul _).2
  rw [hsum_int, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hch_ne : (Nat.choose m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
  rw [MeasureTheory.integral_const_mul, radial_fubiniStudy_integral hkm]
  field_simp [hm_ne, hch_ne]

theorem fubiniStudyL2Sq_nonneg (m : ℕ) (p : Polynomial ℂ) : 0 ≤ fubiniStudyL2Sq m p :=
  mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (MeasureTheory.integral_nonneg fun _ => by positivity)

theorem fubiniStudyL2Sq_zero_poly (m : ℕ) : fubiniStudyL2Sq m 0 = 0 := by simp [fubiniStudyL2Sq]

theorem fubiniStudyL2Sq_eq_zero_iff {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m) :
    fubiniStudyL2Sq m p = 0 ↔ p = 0 := by
  refine ⟨fun h0 => ?_, fun hp0 => by simp [hp0]⟩
  rw [fubiniStudyL2Sq_eq_sum hp, mul_eq_zero] at h0
  have hsum0 := h0.resolve_left (inv_ne_zero (by positivity : (m : ℝ) + 1 ≠ 0))
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by positivity).mp hsum0
  ext k
  rw [Polynomial.coeff_zero]
  by_cases hkm : k ≤ m
  · have hk0 := hterms k (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))
    have hch_ne : (Nat.choose m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
    rw [div_eq_zero_iff] at hk0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hk0.resolve_right hch_ne))
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem fubiniStudyL2Sq_fubiniStudyReciprocal {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m) :
    fubiniStudyL2Sq m (fubiniStudyReciprocal m p) = fubiniStudyL2Sq m p := by
  rw [fubiniStudyL2Sq_eq_sum (natDegree_fubiniStudyReciprocal_le m p), fubiniStudyL2Sq_eq_sum hp]
  congr 1
  have hrew :
      ∑ k ∈ Finset.range (m + 1),
          ‖(fubiniStudyReciprocal m p).coeff k‖ ^ 2 / (Nat.choose m k : ℝ) =
        ∑ k ∈ Finset.range (m + 1), ‖p.coeff (m - k)‖ ^ 2 / (Nat.choose m (m - k) : ℝ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_fubiniStudyReciprocal, Nat.choose_symm hkm]
    simp only [hkm, ↓reduceIte]
  have hrefl :=
    Finset.sum_range_reflect (fun j => ‖p.coeff j‖ ^ 2 / (Nat.choose m j : ℝ)) (m + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  rw [hrew, hrefl]

/-! ### Part 4: Sharp Bergman–Gromov Inequality and Coherent Section Attainment -/

theorem fubiniStudyNormSq_le_mul_fubiniStudyL2Sq {m : ℕ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ m) (z : ℂ) :
    fubiniStudyNormSq m p z ≤ ((m : ℝ) + 1) * fubiniStudyL2Sq m p := by
  have hden : 0 < (1 + ‖z‖ ^ 2) ^ m := by positivity
  rw [fubiniStudyNormSq_apply, fubiniStudyL2Sq_eq_sum hp, ← mul_assoc,
    mul_inv_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0), one_mul, div_le_iff₀ hden]
  exact norm_eval_sq_le_sum_div_choose_mul hp z

theorem fubiniStudySupSq_le_mul_fubiniStudyL2Sq {m : ℕ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ m) :
    fubiniStudySupSq m p ≤ ((m : ℝ) + 1) * fubiniStudyL2Sq m p := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro y (rfl | ⟨z, rfl⟩)
  · have h0 := fubiniStudyNormSq_le_mul_fubiniStudyL2Sq (natDegree_fubiniStudyReciprocal_le m p) 0
    rwa [fubiniStudyNormSq_fubiniStudyReciprocal_zero, fubiniStudyL2Sq_fubiniStudyReciprocal hp]
      at h0
  · exact fubiniStudyNormSq_le_mul_fubiniStudyL2Sq hp z

theorem fubiniStudyL2Sq_le_fubiniStudySupSq {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m) :
    fubiniStudyL2Sq m p ≤ fubiniStudySupSq m p := by
  have hvol_int :=
    integrable_fubiniStudyL2_integrand (by simp : (1 : Polynomial ℂ).natDegree ≤ 0)
  have hvol_eq : fubiniStudyL2Sq 0 1 = 1 := by
    rw [fubiniStudyL2Sq_eq_sum (by simp : (1 : Polynomial ℂ).natDegree ≤ 0)]
    simp
  have hmono :
      ∫ z : ℂ, ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (m + 2) ≤
        ∫ z : ℂ, fubiniStudySupSq m p *
          (‖(1 : Polynomial ℂ).eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (0 + 2)) := by
    refine MeasureTheory.integral_mono (integrable_fubiniStudyL2_integrand hp)
      (hvol_int.const_mul (fubiniStudySupSq m p)) fun z => ?_
    have hden_m : (1 + ‖z‖ ^ 2) ^ m ≠ 0 := by positivity
    have hden_2 : (1 + ‖z‖ ^ 2) ^ 2 ≠ 0 := by positivity
    calc
      ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (m + 2) =
          fubiniStudyNormSq m p z * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
        rw [fubiniStudyNormSq_apply, pow_add]
        field_simp [hden_m, hden_2]
      _ ≤ fubiniStudySupSq m p * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (fubiniStudyNormSq_le_fubiniStudySupSq hp z) (by positivity)
      _ = fubiniStudySupSq m p *
          (‖(1 : Polynomial ℂ).eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (0 + 2)) := by
        simp [div_eq_mul_inv]
  calc
    fubiniStudyL2Sq m p =
        (Real.pi)⁻¹ * ∫ z : ℂ, ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (m + 2) := rfl
    _ ≤ (Real.pi)⁻¹ * ∫ z : ℂ, fubiniStudySupSq m p *
          (‖(1 : Polynomial ℂ).eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (0 + 2)) :=
      mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.pi_pos.le)
    _ = fubiniStudySupSq m p * fubiniStudyL2Sq 0 1 := by
      rw [MeasureTheory.integral_const_mul, fubiniStudyL2Sq_def]
      ring
    _ = fubiniStudySupSq m p := by rw [hvol_eq, mul_one]

/-- Bergman coherent section `(1 + C (star w) * X) ^ m` centered at `w : ℂ`. -/
noncomputable def bergmanSection (m : ℕ) (w : ℂ) : Polynomial ℂ :=
  (1 + Polynomial.C (starRingEnd ℂ w) * Polynomial.X) ^ m

@[simp]
theorem bergmanSection_def (m : ℕ) (w : ℂ) :
    bergmanSection m w = (1 + Polynomial.C (starRingEnd ℂ w) * Polynomial.X) ^ m := rfl

theorem bergmanSection_zero (m : ℕ) : bergmanSection m 0 = 1 := by simp [bergmanSection]

theorem eval_bergmanSection (m : ℕ) (w z : ℂ) :
    (bergmanSection m w).eval z = (1 + starRingEnd ℂ w * z) ^ m := by simp [bergmanSection]

theorem coeff_bergmanSection (m : ℕ) (w : ℂ) (k : ℕ) :
    (bergmanSection m w).coeff k = (Nat.choose m k : ℂ) * (starRingEnd ℂ w) ^ k := by
  rw [bergmanSection_def, add_comm, add_pow, coeff_finset_sum_poly]
  have hterm :
      ∀ j ∈ Finset.range (m + 1),
        ((Polynomial.C (starRingEnd ℂ w) * Polynomial.X) ^ j * 1 ^ (m - j) *
            (Nat.choose m j : Polynomial ℂ)).coeff k =
          if k = j then (Nat.choose m k : ℂ) * (starRingEnd ℂ w) ^ k else 0 := by
    intro j _
    have hsimp :
        (Polynomial.C (starRingEnd ℂ w) * Polynomial.X) ^ j * 1 ^ (m - j) *
            (Nat.choose m j : Polynomial ℂ) =
          Polynomial.C ((Nat.choose m j : ℂ) * (starRingEnd ℂ w) ^ j) * Polynomial.X ^ j := by
      rw [one_pow, mul_one, mul_pow, ← map_pow, ← map_natCast Polynomial.C (Nat.choose m j),
        mul_right_comm, ← Polynomial.C_mul, mul_comm ((starRingEnd ℂ w) ^ j)]
    rw [hsimp, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hkj
    · subst hkj
      rfl
    · rfl
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_ite_eq (Finset.range (m + 1)) k
      (fun _ => (Nat.choose m k : ℂ) * (starRingEnd ℂ w) ^ k)]
  split_ifs with hmem
  · rfl
  · have hlt : m < k := by
      rw [Finset.mem_range] at hmem
      omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]

theorem natDegree_bergmanSection_le (m : ℕ) (w : ℂ) :
    (bergmanSection m w).natDegree ≤ m := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_bergmanSection, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul]

theorem fubiniStudyL2Sq_bergmanSection (m : ℕ) (w : ℂ) :
    fubiniStudyL2Sq m (bergmanSection m w) = ((m : ℝ) + 1)⁻¹ * (1 + ‖w‖ ^ 2) ^ m := by
  rw [fubiniStudyL2Sq_eq_sum (natDegree_bergmanSection_le m w)]
  congr 1
  have hsum :
      ∑ k ∈ Finset.range (m + 1),
          ‖(bergmanSection m w).coeff k‖ ^ 2 / (Nat.choose m k : ℝ) =
        ∑ k ∈ Finset.range (m + 1),
          (‖w‖ ^ 2) ^ k * (1 : ℝ) ^ (m - k) * (Nat.choose m k : ℝ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hch_ne : (Nat.choose m k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).ne'
    rw [coeff_bergmanSection, norm_mul, Complex.norm_natCast, norm_pow, RCLike.norm_conj,
      mul_pow, ← pow_mul, mul_comm k 2, pow_mul, one_pow, mul_one]
    field_simp [hch_ne]
  rw [hsum, ← add_pow, add_comm]

theorem fubiniStudyNormSq_bergmanSection_self (m : ℕ) (w : ℂ) :
    fubiniStudyNormSq m (bergmanSection m w) w = (1 + ‖w‖ ^ 2) ^ m := by
  rw [fubiniStudyNormSq_apply, eval_bergmanSection]
  have hconj : 1 + starRingEnd ℂ w * w = ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm (starRingEnd ℂ w) w, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [hconj, norm_pow, Complex.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖w‖ ^ 2), sq]
  exact mul_div_cancel_right₀ ((1 + ‖w‖ ^ 2) ^ m) (by positivity)

theorem fubiniStudySupSq_bergmanSection (m : ℕ) (w : ℂ) :
    fubiniStudySupSq m (bergmanSection m w) = (1 + ‖w‖ ^ 2) ^ m := by
  have hdeg := natDegree_bergmanSection_le m w
  refine le_antisymm ?_ ?_
  · have hub := fubiniStudySupSq_le_mul_fubiniStudyL2Sq hdeg
    rwa [fubiniStudyL2Sq_bergmanSection, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0), one_mul] at hub
  · rw [← fubiniStudyNormSq_bergmanSection_self m w]
    exact fubiniStudyNormSq_le_fubiniStudySupSq hdeg w

theorem fubiniStudySupSq_bergmanSection_eq_mul_L2Sq (m : ℕ) (w : ℂ) :
    fubiniStudySupSq m (bergmanSection m w) =
      ((m : ℝ) + 1) * fubiniStudyL2Sq m (bergmanSection m w) := by
  rw [fubiniStudySupSq_bergmanSection, fubiniStudyL2Sq_bergmanSection, ← mul_assoc,
    mul_inv_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0), one_mul]

theorem fubiniStudyL2Sq_one (m : ℕ) : fubiniStudyL2Sq m 1 = ((m : ℝ) + 1)⁻¹ := by
  have h := fubiniStudyL2Sq_bergmanSection m 0
  rw [bergmanSection_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, one_pow,
    mul_one] at h
  exact h

theorem fubiniStudySupSq_one (m : ℕ) : fubiniStudySupSq m 1 = 1 := by
  have h := fubiniStudySupSq_bergmanSection m 0
  rw [bergmanSection_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, one_pow] at h
  exact h

theorem fubiniStudySupSq_one_eq_mul_fubiniStudyL2Sq (m : ℕ) :
    fubiniStudySupSq m (1 : Polynomial ℂ) =
      ((m : ℝ) + 1) * fubiniStudyL2Sq m (1 : Polynomial ℂ) := by
  have h := fubiniStudySupSq_bergmanSection_eq_mul_L2Sq m 0
  rwa [bergmanSection_zero] at h

private lemma fubiniStudyReciprocal_one (m : ℕ) :
    fubiniStudyReciprocal m 1 = Polynomial.X ^ m := by
  ext k
  rw [coeff_fubiniStudyReciprocal, Polynomial.coeff_X_pow]
  split_ifs with hkm hkeq
  · subst hkeq
    simp
  · rw [Polynomial.coeff_one]
    split_ifs with hsub
    · omega
    · rfl
  · omega
  · rfl

theorem fubiniStudyL2Sq_X_pow (m : ℕ) :
    fubiniStudyL2Sq m (Polynomial.X ^ m) = ((m : ℝ) + 1)⁻¹ := by
  rw [← fubiniStudyReciprocal_one m,
    fubiniStudyL2Sq_fubiniStudyReciprocal (by simp : (1 : Polynomial ℂ).natDegree ≤ m),
    fubiniStudyL2Sq_one]

theorem fubiniStudySupSq_X_pow (m : ℕ) :
    fubiniStudySupSq m (Polynomial.X ^ m) = 1 := by
  rw [← fubiniStudyReciprocal_one m,
    fubiniStudySupSq_fubiniStudyReciprocal (by simp : (1 : Polynomial ℂ).natDegree ≤ m),
    fubiniStudySupSq_one]

theorem fubiniStudySupSq_X_pow_eq_mul_fubiniStudyL2Sq (m : ℕ) :
    fubiniStudySupSq m (Polynomial.X ^ m) =
      ((m : ℝ) + 1) * fubiniStudyL2Sq m (Polynomial.X ^ m) := by
  rw [fubiniStudySupSq_X_pow, fubiniStudyL2Sq_X_pow,
    mul_inv_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0)]

/-! ### Part 5: Sharpness Disproofs and Subexponential Logarithmic Distortion -/

theorem not_forall_fubiniStudySupSq_le_of_lt (m : ℕ) {c : ℝ} (hc : c < (m : ℝ) + 1) :
    ¬ ∀ p : Polynomial ℂ, p.natDegree ≤ m →
        fubiniStudySupSq m p ≤ c * fubiniStudyL2Sq m p := by
  intro h
  have h1 := h 1 (by simp)
  rw [fubiniStudySupSq_one, fubiniStudyL2Sq_one] at h1
  have hm_pos : 0 < (m : ℝ) + 1 := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hm_pos.le
  rw [one_mul, mul_assoc, inv_mul_cancel₀ hm_pos.ne', mul_one] at h2
  linarith

theorem not_exists_uniform_fubiniStudySupSq_le :
    ¬ ∃ C : ℝ, ∀ m : ℕ, ∀ p : Polynomial ℂ, p.natDegree ≤ m →
        fubiniStudySupSq m p ≤ C * fubiniStudyL2Sq m p := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt C
  exact not_forall_fubiniStudySupSq_le_of_lt m (by linarith) (hC m)

theorem log_fubiniStudySupSq_sub_log_L2Sq_le {m : ℕ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ m) (hp0 : p ≠ 0) :
    Real.log (fubiniStudySupSq m p) - Real.log (fubiniStudyL2Sq m p) ≤
      Real.log ((m : ℝ) + 1) := by
  have hl2_pos : 0 < fubiniStudyL2Sq m p :=
    lt_of_le_of_ne (fubiniStudyL2Sq_nonneg m p)
      (Ne.symm (mt (fubiniStudyL2Sq_eq_zero_iff hp).mp hp0))
  have hsup_pos : 0 < fubiniStudySupSq m p :=
    lt_of_lt_of_le hl2_pos (fubiniStudyL2Sq_le_fubiniStudySupSq hp)
  have hm_pos : 0 < (m : ℝ) + 1 := by positivity
  have hlog_le := Real.log_le_log hsup_pos (fubiniStudySupSq_le_mul_fubiniStudyL2Sq hp)
  rw [Real.log_mul hm_pos.ne' hl2_pos.ne'] at hlog_le
  linarith

theorem tendsto_log_add_one_div_atTop :
    Filter.Tendsto (fun m : ℕ => Real.log ((m : ℝ) + 1) / (m : ℝ)) Filter.atTop (nhds 0) := by
  have hbase := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have hshift : Filter.Tendsto (fun m : ℕ => (m : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
  have hcomp := hbase.comp hshift
  have heq :
      (fun x : ℝ => Real.log x ^ 1 / (1 * x + (-1))) ∘ (fun m : ℕ => (m : ℝ) + 1) =
        fun m : ℕ => Real.log ((m : ℝ) + 1) / (m : ℝ) := by
    ext m
    simp
  rwa [heq] at hcomp

end AlgebraicGeometry.Arakelov.FubiniStudySup
