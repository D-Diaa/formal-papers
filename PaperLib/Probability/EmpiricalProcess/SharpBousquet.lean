module

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.EmpiricalProcess.Bousquet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Basic

/-!
# Bernstein Moment Cumulant Inequalities and Sharp Bousquet Empirical Concentration

This module proves one-sided polynomial-moment Bernstein CGF bounds for sums of independent
square-integrable random variables, establishes Bennett rate quantile inversion via Padé bounds on
$\log(1 + z)$, and derives the sharp quantile Bousquet empirical concentration inequality with
exact linear coefficient $t R / 3$ under standard Lean axioms (Boucheron, Lugosi, and Massart,
*Concentration Inequalities*, Oxford University Press, 2013).

## Main declarations

- `ProbabilityTheory.integrable_exp_mul_sub_integral_of_bernstein_moments`,
  `ProbabilityTheory.integrable_exp_mul_sum_sub_integral_of_bernstein_moments`,
  `ProbabilityTheory.log_mgf_sum_sub_integral_le_bernstein`,
  `ProbabilityTheory.hasSubGammaMGF_sum_sub_integral_of_bernstein`,
  `ProbabilityTheory.integrable_exp_mul_sum_of_ae_le`,
  `ProbabilityTheory.log_mgf_sum_le_bernstein_of_ae_le`: Bernstein CGF and MGF bounds.
- `ProbabilityTheory.le_bennettRate_sqrt_two_mul_add_div_three`: Bennett rate quantile inversion.
- `ProbabilityTheory.measureReal_iSup_sum_ge_add_sqrt_le_bousquet`,
  `ProbabilityTheory.measureReal_iSup_sum_ge_add_sqrt_le_bousquet_of_pos`: sharp Bousquet upper
  tail bounds with exact linear coefficient $t R / 3$.
- `ProbabilityTheory.hasSubGammaMGF_and_sharp_bousquet_rademacher_witness`: Rademacher witness.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Bernstein's One-Sided Moment Cumulant-Generating-Function Inequality -/

section BernsteinMoments

private lemma exp_le_quadratic_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ 1 + t + t ^ 2 / 2 - Real.exp t
  have hg_d : ∀ t : ℝ, HasDerivAt g (1 + t - Real.exp t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    convert (h1.add h2).sub (Real.hasDerivAt_exp t) using 1
  have h0 : g 0 ≤ g u := antitone_of_deriv_nonpos (fun t ↦ (hg_d t).differentiableAt)
    (fun t ↦ by rw [(hg_d t).deriv]; linarith [Real.add_one_le_exp t]) hu
  simp only [g] at h0; norm_num at h0; linarith

private lemma exp_sub_linear_le_sq_add_tsum_pos_part (u : ℝ) :
    Real.exp u - 1 - u ≤
      u ^ 2 / 2 + ∑' k : ℕ, (max u 0) ^ (k + 3) / (Nat.factorial (k + 3) : ℝ) := by
  rcases le_or_gt u 0 with hu | hu
  · simp_rw [show ∀ k : ℕ, (max u 0) ^ (k + 3) / (Nat.factorial (k + 3) : ℝ) = 0 from fun k ↦ by
      rw [max_eq_right hu, zero_pow (by omega), zero_div], tsum_zero, add_zero]
    linarith [exp_le_quadratic_of_nonpos hu]
  · simp only [max_eq_left hu.le]
    have hexp' : HasSum (fun n : ℕ ↦ u ^ n / (Nat.factorial n : ℝ))
        ((Real.exp u - ∑ i ∈ Finset.range 3, u ^ i / (Nat.factorial i : ℝ)) +
          ∑ i ∈ Finset.range 3, u ^ i / (Nat.factorial i : ℝ)) := by
      simpa only [sub_add_cancel, ← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp u
    have hshift := (hasSum_nat_add_iff (f := fun n : ℕ ↦ u ^ n / (Nat.factorial n : ℝ)) 3).mpr hexp'
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      show Nat.factorial 2 = 2 from rfl, Nat.cast_ofNat] at hshift
    linarith [hshift.tsum_eq]

private lemma mul_lt_one_of_lt_inv {R lam : ℝ} (hR : 0 < R) (hlamR : lam < R⁻¹) :
    R * lam < 1 := by simpa [mul_inv_cancel₀ hR.ne'] using mul_lt_mul_of_pos_left hlamR hR

private lemma single_coord_exp_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (h_lp : ∀ i, MemLp (X i) 2 μ)
    {v R : ℝ} (hR : 0 < R)
    (h_mom_int : ∀ q : ℕ, 3 ≤ q → ∀ i, Integrable (fun ω ↦ (max (X i ω) 0) ^ q) μ)
    (h_mom : ∀ q : ℕ, 3 ≤ q →
      ∑ i, ∫ ω, (max (X i ω) 0) ^ q ∂μ ≤ (Nat.factorial q : ℝ) / 2 * v * R ^ (q - 2))
    {lam : ℝ} (hlam : 0 ≤ lam) (hlamR : lam < R⁻¹) (i : ι) :
    Integrable (fun ω ↦ Real.exp (lam * X i ω)) μ ∧
      Summable (fun k : ℕ ↦
        lam ^ (k + 3) / (Nat.factorial (k + 3) : ℝ) * ∫ ω, (max (X i ω) 0) ^ (k + 3) ∂μ) ∧
      ∫ ω, Real.exp (lam * (X i ω - ∫ ω', X i ω' ∂μ)) ∂μ ≤
        Real.exp (lam ^ 2 / 2 * (∫ ω, (X i ω) ^ 2 ∂μ) + ∑' k : ℕ,
          lam ^ (k + 3) / (Nat.factorial (k + 3) : ℝ) * ∫ ω, (max (X i ω) 0) ^ (k + 3) ∂μ) := by
  have hRlam : R * lam < 1 := mul_lt_one_of_lt_inv hR hlamR
  have hXi_int : Integrable (X i) μ := (h_lp i).integrable one_le_two
  have hXi2_int : Integrable (fun ω ↦ (X i ω) ^ 2) μ := (h_lp i).integrable_sq
  let F : ℕ → Ω → ℝ := fun k ω ↦
    lam ^ (k + 3) / (Nat.factorial (k + 3) : ℝ) * (max (X i ω) 0) ^ (k + 3)
  have hF_nn : ∀ k ω, 0 ≤ F k ω := fun k ω ↦ by positivity
  have hF_int : ∀ k, Integrable (F k) μ := fun k ↦ (h_mom_int (k + 3) (by omega) i).const_mul _
  have hmom_i : ∀ k : ℕ, ∫ ω, (max (X i ω) 0) ^ (k + 3) ∂μ ≤
      (Nat.factorial (k + 3) : ℝ) / 2 * v * R ^ (k + 1) := fun k ↦
    (Finset.single_le_sum (f := fun j ↦ ∫ ω, (max (X j ω) 0) ^ (k + 3) ∂μ)
      (fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (le_max_right _ _) _)
      (Finset.mem_univ i)).trans (by simpa using h_mom (k + 3) (by omega))
  have hF_norm_le : ∀ k : ℕ, ∫ ω, ‖F k ω‖ ∂μ ≤ (v * lam ^ 2 / 2) * (R * lam) ^ (k + 1) := fun k ↦ by
    rw [show ∫ ω, ‖F k ω‖ ∂μ = lam ^ (k + 3) / (Nat.factorial (k + 3) : ℝ) *
        ∫ ω, (max (X i ω) 0) ^ (k + 3) ∂μ from
      (integral_congr_ae (ae_of_all _ fun ω ↦ Real.norm_of_nonneg (hF_nn k ω))).trans
        (integral_const_mul _ _)]
    refine (mul_le_mul_of_nonneg_left (hmom_i k) (by positivity)).trans_eq ?_
    have hfac : (Nat.factorial (k + 3) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac]; ring
  have hgeom : Summable (fun k : ℕ ↦ (v * lam ^ 2 / 2) * (R * lam) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (by positivity) hRlam).mul_left
      ((v * lam ^ 2 / 2) * (R * lam))).congr fun k ↦ by rw [pow_succ]; ring
  have hhasSum := hasSum_integral_of_summable_integral_norm hF_int
    (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_le hgeom)
  have htsum_int : Integrable (fun ω ↦ ∑' k, F k ω) μ := by
    by_contra hnot
    have h0 : ∫ ω, (∑' k, F k ω) ∂μ = 0 := integral_undef hnot
    have hF0 : ∀ k, F k =ᵐ[μ] 0 := fun k ↦
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (hF_nn k)) (hF_int k)).mp <| le_antisymm
        (by rw [← h0, ← hhasSum.tsum_eq]
            exact hhasSum.summable.le_tsum k fun m _ ↦ integral_nonneg (hF_nn m))
        (integral_nonneg (hF_nn k))
    refine hnot ((integrable_zero _ _ _).congr ?_)
    filter_upwards [ae_all_iff.mpr hF0] with ω hω; simp [show ∀ k, F k ω = 0 from hω]
  let dom : Ω → ℝ := fun ω ↦ (lam ^ 2 / 2) * (X i ω) ^ 2 + ∑' k, F k ω
  have hdom_int : Integrable dom μ := (hXi2_int.const_mul _).add htsum_int
  let rem : Ω → ℝ := fun ω ↦ Real.exp (lam * X i ω) - 1 - lam * X i ω
  have hrem_le : ∀ ω, rem ω ≤ dom ω := fun ω ↦ by
    have hpt := exp_sub_linear_le_sq_add_tsum_pos_part (lam * X i ω)
    have hmax : max (lam * X i ω) 0 = lam * max (X i ω) 0 := by
      simpa [mul_zero] using (mul_max_of_nonneg (X i ω) 0 hlam).symm
    rw [show (∑' k : ℕ, (max (lam * X i ω) 0) ^ (k + 3) / (Nat.factorial (k + 3) : ℝ)) =
      ∑' k : ℕ, F k ω from tsum_congr fun k ↦ by rw [hmax, mul_pow]; ring] at hpt
    dsimp only [rem, dom]; linarith [show (lam * X i ω) ^ 2 / 2 = lam ^ 2 / 2 * X i ω ^ 2 by ring]
  have hrem_int : Integrable rem μ := hdom_int.mono'
    (((Real.continuous_exp.comp_aestronglyMeasurable
      (hXi_int.aestronglyMeasurable.const_mul lam))).sub aestronglyMeasurable_const |>.sub
      (hXi_int.aestronglyMeasurable.const_mul lam))
    (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg
      (by dsimp only [rem]; linarith [Real.add_one_le_exp (lam * X i ω)])).trans_le (hrem_le ω))
  have hexp_int : Integrable (fun ω ↦ Real.exp (lam * X i ω)) μ :=
    ((integrable_const 1).add (hXi_int.const_mul lam) |>.add hrem_int).congr
      (ae_of_all _ fun ω ↦ by dsimp only [Pi.add_apply, rem]; ring)
  refine ⟨hexp_int, by simpa only [F, integral_const_mul] using hhasSum.summable, ?_⟩
  let m : ℝ := ∫ ω', X i ω' ∂μ
  have hlin : Integrable (fun ω ↦ 1 + lam * X i ω) μ :=
    (integrable_const 1).add (hXi_int.const_mul lam)
  have hint_le : ∫ ω, Real.exp (lam * X i ω) ∂μ ≤ 1 + lam * m +
      (lam ^ 2 / 2 * ∫ ω, (X i ω) ^ 2 ∂μ + ∑' k : ℕ,
        lam ^ (k + 3) / (Nat.factorial (k + 3) : ℝ) * ∫ ω, (max (X i ω) 0) ^ (k + 3) ∂μ) := by
    have h1 : ∫ ω, Real.exp (lam * X i ω) ∂μ ≤ ∫ ω, ((1 + lam * X i ω) + dom ω) ∂μ :=
      integral_mono hexp_int (hlin.add hdom_int) fun ω ↦ by
        have := hrem_le ω; dsimp only [Pi.add_apply, rem] at this ⊢; linarith
    rw [integral_add hlin hdom_int, integral_add (integrable_const 1) (hXi_int.const_mul lam),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_add (hXi2_int.const_mul _) htsum_int, integral_const_mul, ← hhasSum.tsum_eq] at h1
    simpa only [F, integral_const_mul, m] using h1
  rw [show ∫ ω, Real.exp (lam * (X i ω - m)) ∂μ = Real.exp (-(lam * m)) *
      ∫ ω, Real.exp (lam * X i ω) ∂μ by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)]
  have hexp_le : ∫ ω, Real.exp (lam * X i ω) ∂μ ≤ Real.exp (lam * m) *
      Real.exp (lam ^ 2 / 2 * ∫ ω, (X i ω) ^ 2 ∂μ + ∑' k : ℕ,
        lam ^ (k + 3) / (Nat.factorial (k + 3) : ℝ) * ∫ ω, (max (X i ω) 0) ^ (k + 3) ∂μ) := by
    rw [← Real.exp_add]; exact hint_le.trans (by linarith [Real.add_one_le_exp (lam * m +
      (lam ^ 2 / 2 * ∫ ω, (X i ω) ^ 2 ∂μ + ∑' k : ℕ,
        lam ^ (k + 3) / (Nat.factorial (k + 3) : ℝ) * ∫ ω, (max (X i ω) 0) ^ (k + 3) ∂μ))])
  refine (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Under one-sided Bernstein positive-part moment bounds, each centered summand
`ω ↦ exp (lam * (X i ω - ∫ X i ∂μ))` is integrable for all `0 ≤ lam < R⁻¹`. -/
theorem integrable_exp_mul_sub_integral_of_bernstein_moments {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h_lp : ∀ i, MemLp (X i) 2 μ) {v R : ℝ} (hR : 0 < R)
    (h_mom_int : ∀ q : ℕ, 3 ≤ q → ∀ i, Integrable (fun ω ↦ (max (X i ω) 0) ^ q) μ)
    (h_mom : ∀ q : ℕ, 3 ≤ q →
      ∑ i, ∫ ω, (max (X i ω) 0) ^ q ∂μ ≤ (Nat.factorial q : ℝ) / 2 * v * R ^ (q - 2))
    {lam : ℝ} (hlam : 0 ≤ lam) (hlamR : lam < R⁻¹) (i : ι) :
    Integrable (fun ω ↦ Real.exp (lam * (X i ω - ∫ ω', X i ω' ∂μ))) μ :=
  ((single_coord_exp_bound h_lp hR h_mom_int h_mom hlam hlamR i).1.const_mul
    (Real.exp (-(lam * ∫ ω', X i ω' ∂μ)))).congr
    (ae_of_all _ fun ω ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)

/-- Under mutual independence and one-sided Bernstein positive-part moment bounds,
`ω ↦ exp (lam * ∑ i, (X i ω - ∫ X i ∂μ))` is integrable for `0 ≤ lam < R⁻¹`. -/
theorem integrable_exp_mul_sum_sub_integral_of_bernstein_moments {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_lp : ∀ i, MemLp (X i) 2 μ) {v R : ℝ} (hR : 0 < R)
    (h_mom_int : ∀ q : ℕ, 3 ≤ q → ∀ i, Integrable (fun ω ↦ (max (X i ω) 0) ^ q) μ)
    (h_mom : ∀ q : ℕ, 3 ≤ q →
      ∑ i, ∫ ω, (max (X i ω) 0) ^ q ∂μ ≤ (Nat.factorial q : ℝ) / 2 * v * R ^ (q - 2))
    {lam : ℝ} (hlam : 0 ≤ lam) (hlamR : lam < R⁻¹) :
    Integrable (fun ω ↦ Real.exp (lam * ∑ i, (X i ω - ∫ ω', X i ω' ∂μ))) μ :=
  (h_indep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂μ) fun _ ↦ measurable_id.sub measurable_const)
    |>.integrable_exp_mul_sum_of_aemeasurable
    (fun i _ ↦ ((h_lp i).integrable one_le_two).aemeasurable.sub_const _)
    fun i _ ↦ integrable_exp_mul_sub_integral_of_bernstein_moments h_lp hR h_mom_int h_mom hlam
      hlamR i

/-- **Bernstein's one-sided moment CGF inequality**: for mutually independent `X : ι → Ω → ℝ` in
`L²(μ)` with `∑ i, E[X_i^2] ≤ v` and `∑ i, E[(X_i)_+^q] ≤ (q! / 2) * v * R ^ (q - 2)` (`q ≥ 3`),
`log E[exp(lam * ∑ i, (X_i - E[X_i]))] ≤ v * lam^2 / (2 * (1 - R * lam))` for `0 ≤ lam < R⁻¹`. -/
theorem log_mgf_sum_sub_integral_le_bernstein {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_lp : ∀ i, MemLp (X i) 2 μ) {v R : ℝ} (hR : 0 < R) (h_var : ∑ i, ∫ ω, (X i ω) ^ 2 ∂μ ≤ v)
    (h_mom_int : ∀ q : ℕ, 3 ≤ q → ∀ i, Integrable (fun ω ↦ (max (X i ω) 0) ^ q) μ)
    (h_mom : ∀ q : ℕ, 3 ≤ q →
      ∑ i, ∫ ω, (max (X i ω) 0) ^ q ∂μ ≤ (Nat.factorial q : ℝ) / 2 * v * R ^ (q - 2))
    {lam : ℝ} (hlam : 0 ≤ lam) (hlamR : lam < R⁻¹) :
    Real.log (∫ ω, Real.exp (lam * ∑ i, (X i ω - ∫ ω', X i ω' ∂μ)) ∂μ) ≤
      v * lam ^ 2 / (2 * (1 - R * lam)) := by
  have hRlam : R * lam < 1 := mul_lt_one_of_lt_inv hR hlamR
  let Y : ι → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ
  have hprod_eq : ∫ ω, Real.exp (lam * ∑ i, Y i ω) ∂μ = ∏ i, ∫ ω, Real.exp (lam * Y i ω) ∂μ :=
    (h_indep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂μ) fun _ ↦ measurable_id.sub measurable_const)
      |>.mgf_sum_of_aemeasurable fun i _ ↦ ((h_lp i).integrable one_le_two).aemeasurable.sub_const _
  let A : ι → ℝ := fun i ↦ lam ^ 2 / 2 * (∫ ω, (X i ω) ^ 2 ∂μ) +
    ∑' k : ℕ, lam ^ (k + 3) / (Nat.factorial (k + 3) : ℝ) * ∫ ω, (max (X i ω) 0) ^ (k + 3) ∂μ
  have hprod_le : (∏ i, ∫ ω, Real.exp (lam * Y i ω) ∂μ) ≤ Real.exp (∑ i, A i) := by
    rw [Real.exp_sum]; gcongr with i
    exact (single_coord_exp_bound h_lp hR h_mom_int h_mom hlam hlamR i).2.2
  have hgeom : HasSum (fun k : ℕ ↦ (v * lam ^ 2 / 2) * (R * lam) ^ (k + 1))
      ((v * lam ^ 2 / 2) * (R * lam) * (1 - R * lam)⁻¹) :=
    ((hasSum_geometric_of_lt_one (by positivity) hRlam).mul_left
      ((v * lam ^ 2 / 2) * (R * lam))).congr_fun fun k ↦ by rw [pow_succ]; ring
  have hser_le : (∑' k : ℕ, ∑ i,
      lam ^ (k + 3) / (Nat.factorial (k + 3) : ℝ) * ∫ ω, (max (X i ω) 0) ^ (k + 3) ∂μ) ≤
      (v * lam ^ 2 / 2) * (R * lam) * (1 - R * lam)⁻¹ := by
    rw [← hgeom.tsum_eq]; refine Summable.tsum_le_tsum (fun k ↦ ?_) (summable_sum fun i _ ↦
      (single_coord_exp_bound h_lp hR h_mom_int h_mom hlam hlamR i).2.1) hgeom.summable
    rw [← Finset.mul_sum]; refine (mul_le_mul_of_nonneg_left
      (by simpa using h_mom (k + 3) (by omega)) (by positivity)).trans_eq ?_
    have hfac : (Nat.factorial (k + 3) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac]; ring
  have hsum_A : ∑ i, A i ≤ v * lam ^ 2 / (2 * (1 - R * lam)) := by
    have hA_eq : ∑ i, A i = lam ^ 2 / 2 * (∑ i, ∫ ω, (X i ω) ^ 2 ∂μ) + ∑' k : ℕ, ∑ i,
        lam ^ (k + 3) / (Nat.factorial (k + 3) : ℝ) * ∫ ω, (max (X i ω) 0) ^ (k + 3) ∂μ := by
      simp only [A, Finset.sum_add_distrib, ← Finset.mul_sum, (Summable.tsum_finsetSum fun i _ ↦
        (single_coord_exp_bound h_lp hR h_mom_int h_mom hlam hlamR i).2.1).symm]
    have hden : 1 - R * lam ≠ 0 := sub_ne_zero.mpr hRlam.ne'
    have hident : v * lam ^ 2 / 2 + (v * lam ^ 2 / 2) * (R * lam) * (1 - R * lam)⁻¹ =
        v * lam ^ 2 / (2 * (1 - R * lam)) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hden)]
      calc (v * lam ^ 2 / 2 + v * lam ^ 2 / 2 * (R * lam) * (1 - R * lam)⁻¹) * (2 * (1 - R * lam))
          = v * lam ^ 2 * (1 - R * lam) +
              v * lam ^ 2 * (R * lam) * ((1 - R * lam)⁻¹ * (1 - R * lam)) := by ring
        _ = v * lam ^ 2 := by rw [inv_mul_cancel₀ hden]; ring
    linarith [show lam ^ 2 / 2 * (∑ i, ∫ ω, (X i ω) ^ 2 ∂μ) ≤ v * lam ^ 2 / 2 by
      nlinarith [sq_nonneg lam]]
  refine (Real.log_le_iff_le_exp (mgf_pos' (IsProbabilityMeasure.ne_zero μ)
    (integrable_exp_mul_sum_sub_integral_of_bernstein_moments
      h_indep h_lp hR h_mom_int h_mom hlam hlamR))).mpr ?_
  change ∫ ω, Real.exp (lam * ∑ i, Y i ω) ∂μ ≤ Real.exp (v * lam ^ 2 / (2 * (1 - R * lam)))
  rw [hprod_eq]; exact hprod_le.trans (Real.exp_le_exp.mpr hsum_A)

/-- Sub-gamma MGF packaging of Bernstein's one-sided moment inequality via `HasSubGammaMGF`. -/
theorem hasSubGammaMGF_sum_sub_integral_of_bernstein {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_lp : ∀ i, MemLp (X i) 2 μ) {v R : ℝ} (hv : 0 ≤ v) (hR : 0 < R)
    (h_var : ∑ i, ∫ ω, (X i ω) ^ 2 ∂μ ≤ v)
    (h_mom_int : ∀ q : ℕ, 3 ≤ q → ∀ i, Integrable (fun ω ↦ (max (X i ω) 0) ^ q) μ)
    (h_mom : ∀ q : ℕ, 3 ≤ q →
      ∑ i, ∫ ω, (max (X i ω) 0) ^ q ∂μ ≤ (Nat.factorial q : ℝ) / 2 * v * R ^ (q - 2)) :
    HasSubGammaMGF (fun ω ↦ ∑ i, (X i ω - ∫ ω', X i ω' ∂μ))
      (Real.toNNReal v) (Real.toNNReal R) μ := by
  have hlt : ∀ {lam : ℝ}, R * lam < 1 → lam < R⁻¹ := fun hRlam ↦ by
    simpa [← mul_assoc, inv_mul_cancel₀ hR.ne'] using mul_lt_mul_of_pos_left hRlam (inv_pos.mpr hR)
  rw [hasSubGammaMGF_iff]; refine ⟨fun lam hlam hRlam ↦ ?_, fun lam hlam hRlam ↦ ?_⟩
  · rw [Real.coe_toNNReal R hR.le] at hRlam
    exact integrable_exp_mul_sum_sub_integral_of_bernstein_moments
      h_indep h_lp hR h_mom_int h_mom hlam (hlt hRlam)
  · rw [Real.coe_toNNReal R hR.le] at hRlam ⊢; rw [Real.coe_toNNReal v hv]
    exact (Real.log_le_iff_le_exp (mgf_pos' (IsProbabilityMeasure.ne_zero μ)
      (integrable_exp_mul_sum_sub_integral_of_bernstein_moments
        h_indep h_lp hR h_mom_int h_mom hlam (hlt hRlam)))).mp
      (log_mgf_sum_sub_integral_le_bernstein h_indep h_lp hR h_var h_mom_int h_mom hlam (hlt hRlam))

private lemma bernstein_moments_of_ae_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_lp : ∀ i, MemLp (X i) 2 μ) {v R : ℝ} (hv : 0 ≤ v)
    (hR : 0 < R) (h_le : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ R) (h_var : ∑ i, ∫ ω, (X i ω) ^ 2 ∂μ ≤ v) :
    (∀ q : ℕ, 3 ≤ q → ∀ i, Integrable (fun ω ↦ (max (X i ω) 0) ^ q) μ) ∧ ∀ q : ℕ, 3 ≤ q →
      ∑ i, ∫ ω, (max (X i ω) 0) ^ q ∂μ ≤ (Nat.factorial q : ℝ) / 2 * v * R ^ (q - 2) := by
  have hpt : ∀ q : ℕ, 3 ≤ q → ∀ i, ∀ᵐ ω ∂μ,
      (max (X i ω) 0) ^ q ≤ R ^ (q - 2) * (X i ω) ^ 2 := fun q hq i ↦ by
    filter_upwards [h_le i] with ω hω
    have hmax_sq : (max (X i ω) 0) ^ 2 ≤ (X i ω) ^ 2 := by
      rcases le_total (X i ω) 0 with h0 | h0
      · rw [max_eq_right h0, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_left h0]
    rw [show (max (X i ω) 0) ^ q = (max (X i ω) 0) ^ (q - 2) * (max (X i ω) 0) ^ 2 by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    exact mul_le_mul (pow_le_pow_left₀ (le_max_right _ _) (max_le hω hR.le) _) hmax_sq
      (sq_nonneg _) (by positivity)
  have hint : ∀ q : ℕ, 3 ≤ q → ∀ i, Integrable (fun ω ↦ (max (X i ω) 0) ^ q) μ := fun q hq i ↦
    ((h_lp i).integrable_sq.const_mul (R ^ (q - 2))).mono'
      (((h_lp i).aestronglyMeasurable.sup aestronglyMeasurable_const).pow _)
      (by filter_upwards [hpt q hq i] with ω hω
          exact (Real.norm_of_nonneg (by positivity)).trans_le hω)
  refine ⟨hint, fun q hq ↦ ?_⟩
  have hfac_ge : (2 : ℝ) ≤ (Nat.factorial q : ℝ) := by
    exact_mod_cast (show 2 ≤ Nat.factorial 3 by decide).trans (Nat.factorial_le hq)
  calc ∑ i, ∫ ω, (max (X i ω) 0) ^ q ∂μ
      ≤ ∑ i, ∫ ω, R ^ (q - 2) * (X i ω) ^ 2 ∂μ := Finset.sum_le_sum fun i _ ↦
          integral_mono_ae (hint q hq i) ((h_lp i).integrable_sq.const_mul _) (hpt q hq i)
    _ = R ^ (q - 2) * ∑ i, ∫ ω, (X i ω) ^ 2 ∂μ := by simp_rw [integral_const_mul, ← Finset.mul_sum]
    _ ≤ R ^ (q - 2) * v := mul_le_mul_of_nonneg_left h_var (by positivity)
    _ ≤ (Nat.factorial q : ℝ) / 2 * v * R ^ (q - 2) := by
        nlinarith [mul_nonneg hv (pow_nonneg hR.le (q - 2))]

/-- Exponential integrability of `lam * ∑ i, X i` for centered, almost-surely upper-bounded
mutually independent square-integrable summands (`0 ≤ lam < R⁻¹`). -/
theorem integrable_exp_mul_sum_of_ae_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_lp : ∀ i, MemLp (X i) 2 μ) (h_mean : ∀ i, ∫ ω, X i ω ∂μ = 0) {v R : ℝ} (hv : 0 ≤ v)
    (hR : 0 < R) (h_le : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ R) (h_var : ∑ i, ∫ ω, (X i ω) ^ 2 ∂μ ≤ v)
    {lam : ℝ} (hlam : 0 ≤ lam) (hlamR : lam < R⁻¹) :
    Integrable (fun ω ↦ Real.exp (lam * ∑ i, X i ω)) μ := by
  obtain ⟨hm_int, hm⟩ := bernstein_moments_of_ae_le h_lp hv hR h_le h_var
  simpa [h_mean] using integrable_exp_mul_sum_sub_integral_of_bernstein_moments
    h_indep h_lp hR hm_int hm hlam hlamR

/-- Bounded-summand Bernstein CGF specialization for mutually independent centered
square-integrable summands satisfying `X i ≤ᵐ[μ] R` and `∑ i, ∫ (X i)^2 ∂μ ≤ v`. -/
theorem log_mgf_sum_le_bernstein_of_ae_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_lp : ∀ i, MemLp (X i) 2 μ) (h_mean : ∀ i, ∫ ω, X i ω ∂μ = 0) {v R : ℝ} (hv : 0 ≤ v)
    (hR : 0 < R) (h_le : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ R) (h_var : ∑ i, ∫ ω, (X i ω) ^ 2 ∂μ ≤ v)
    {lam : ℝ} (hlam : 0 ≤ lam) (hlamR : lam < R⁻¹) :
    Real.log (∫ ω, Real.exp (lam * ∑ i, X i ω) ∂μ) ≤ v * lam ^ 2 / (2 * (1 - R * lam)) := by
  obtain ⟨hm_int, hm⟩ := bernstein_moments_of_ae_le h_lp hv hR h_le h_var
  simpa [h_mean] using log_mgf_sum_sub_integral_le_bernstein
    h_indep h_lp hR h_var hm_int hm hlam hlamR

end BernsteinMoments

/-! ### 2. Bennett Rate Quantile Inversion and Sharp Bousquet Inequality -/

section SharpBousquet

private lemma le_of_hasDerivAt_nonneg_Ici {f f' : ℝ → ℝ}
    (hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (f' x) x) (hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x)
    {y : ℝ} (hy : 0 ≤ y) : f 0 ≤ f y := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (by rw [interior_Ici] at hx; exact hx.le)).differentiableAt
      |>.differentiableWithinAt)
    (fun x hx ↦ ?_) self_mem_Ici hy hy
  rw [interior_Ici] at hx; rw [(hd x hx.le).deriv]; exact hnn x hx.le

private lemma log_one_add_ge_pade {z : ℝ} (hz : 0 ≤ z) : z / (1 + z / 2) ≤ Real.log (1 + z) := by
  let h : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x / (1 + x / 2)
  have hh_d : ∀ x : ℝ, 0 ≤ x → HasDerivAt h (x ^ 2 / (4 * (1 + x) * (1 + x / 2) ^ 2)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith
    have h2x : 0 < 1 + x / 2 := by linarith
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1x.ne'
    have hrat : HasDerivAt (fun t : ℝ ↦ t / (1 + t / 2)) ((1 + x / 2)⁻¹ ^ 2) x := by
      have hd : HasDerivAt (fun t : ℝ ↦ 1 + t / 2) (1 / 2) x := by
        simpa using ((hasDerivAt_id x).div_const 2).const_add 1
      exact ((hasDerivAt_id x).div hd h2x.ne').congr_deriv (by
        dsimp only [id]; field_simp [h2x.ne']; ring)
    exact (hlog.sub hrat).congr_deriv (by field_simp [h1x.ne', h2x.ne']; ring)
  have h0 := le_of_hasDerivAt_nonneg_Ici hh_d (fun x hx ↦ by positivity) hz
  simp only [h, add_zero, Real.log_one, zero_div, sub_self, sub_nonneg] at h0; exact h0

/-- **Bennett rate quantile inversion**: `y ≤ bennettRate (√(2 * y) + y / 3)` for `y ≥ 0`. -/
theorem le_bennettRate_sqrt_two_mul_add_div_three {y : ℝ} (hy : 0 ≤ y) :
    y ≤ bennettRate (√(2 * y) + y / 3) := by
  let u : ℝ := √(2 * y)
  have hy_eq : y = u ^ 2 / 2 := by dsimp only [u]; rw [Real.sq_sqrt (by positivity)]; ring
  let z : ℝ → ℝ := fun x ↦ x + x ^ 2 / 6
  have hz_pos : ∀ x : ℝ, 0 ≤ x → 0 < 1 + z x := fun x hx ↦ by dsimp only [z]; positivity
  let g1 : ℝ → ℝ := fun x ↦ (1 + x / 3) * Real.log (1 + z x) - x
  let g : ℝ → ℝ := fun x ↦ (1 + z x) * Real.log (1 + z x) - z x - x ^ 2 / 2
  have hz_d : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 1 + z t) (1 + x / 3) x := fun x ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 6) (x / 3) x :=
      ((hasDerivAt_pow 2 x).div_const 6).congr_deriv (by ring)
    exact (((hasDerivAt_id x).add hp).const_add 1).congr_deriv (by ring)
  have hg1_d : ∀ x : ℝ, 0 ≤ x → HasDerivAt g1
      ((1 / 3) * Real.log (1 + z x) + (1 + x / 3) ^ 2 / (1 + z x) - 1) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t / 3) (1 / 3) x := by
      simpa using ((hasDerivAt_id x).div_const 3).const_add 1
    exact ((h1.mul ((hz_d x).log (hz_pos x hx).ne')).sub (hasDerivAt_id x)).congr_deriv (by ring)
  have hg1_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ g1 x := fun x hx ↦ by
    simpa [g1, z] using le_of_hasDerivAt_nonneg_Ici hg1_d (fun t ht ↦ by
      have h1z : 0 < 1 + z t := hz_pos t ht
      have hden2 : 0 < 1 + z t / 2 := by dsimp only [z]; positivity
      have hlog := log_one_add_ge_pade (show 0 ≤ z t by dsimp only [z]; positivity)
      have hnum : 0 ≤ (1 / 3) * z t * (1 + z t) + ((1 + t / 3) ^ 2 - (1 + z t)) * (1 + z t / 2) :=
        by dsimp only [z]; nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
      have hcomb : 0 ≤ (1 / 3) * (z t / (1 + z t / 2)) + ((1 + t / 3) ^ 2 / (1 + z t) - 1) := by
        have hden : 0 < (1 + z t / 2) * (1 + z t) := mul_pos hden2 h1z
        have hid : ((1 / 3) * (z t / (1 + z t / 2)) + ((1 + t / 3) ^ 2 / (1 + z t) - 1)) *
            ((1 + z t / 2) * (1 + z t)) =
          (1 / 3) * z t * (1 + z t) + ((1 + t / 3) ^ 2 - (1 + z t)) * (1 + z t / 2) := by
          calc ((1 / 3) * (z t / (1 + z t / 2)) + ((1 + t / 3) ^ 2 / (1 + z t) - 1)) *
                ((1 + z t / 2) * (1 + z t))
              = (1 / 3) * (z t / (1 + z t / 2) * (1 + z t / 2)) * (1 + z t) +
                  ((1 + t / 3) ^ 2 / (1 + z t) * (1 + z t) - (1 + z t)) * (1 + z t / 2) := by ring
            _ = (1 / 3) * z t * (1 + z t) + ((1 + t / 3) ^ 2 - (1 + z t)) * (1 + z t / 2) := by
                rw [div_mul_cancel₀ _ hden2.ne', div_mul_cancel₀ _ h1z.ne']
        by_contra! hneg; linarith [mul_neg_of_neg_of_pos hneg hden]
      linarith) hx
  have hg_d : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (g1 x) x := fun x hx ↦ by
    have h1z := hz_pos x hx
    have hzd : HasDerivAt z (1 + x / 3) x :=
      (hasDerivAt_id x).add (((hasDerivAt_pow 2 x).div_const 6).congr_deriv (by ring))
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    exact (((hz_d x).mul ((hz_d x).log h1z.ne')).sub hzd).sub hsq |>.congr_deriv (by
      dsimp only [g1]; field_simp [h1z.ne']; ring)
  have hgu := le_of_hasDerivAt_nonneg_Ici hg_d hg1_nn (Real.sqrt_nonneg (2 * y))
  simp only [g, z, add_zero, zero_pow two_ne_zero, zero_div, Real.log_one, mul_zero,
    sub_self] at hgu
  rw [bennettRate_def, show √(2 * y) + y / 3 = u + u ^ 2 / 6 by dsimp only [u]; linarith, hy_eq]
  linarith

private lemma measurable_finset_sup'_apply {S ι : Type*} [MeasurableSpace S] (J : Finset ι)
    (hJ : J.Nonempty) {h : ι → S → ℝ} (hh : ∀ j ∈ J, Measurable (h j)) :
    Measurable (fun x ↦ J.sup' hJ (fun j ↦ h j x)) := by
  convert Finset.measurable_sup' (s := J) hJ (f := h) hh using 1; ext x; simp [Finset.sup'_apply]

private lemma integrable_of_abs_le_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun ω ↦ by
    simpa [Real.norm_eq_abs] using hC ω)

private lemma abs_finset_sup'_le_bound {S ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    {h : ι → S → ℝ} {b : ι → ℝ} (hb : ∀ j ∈ J, ∀ x, |h j x| ≤ b j) (x : S) :
    |J.sup' hJ (fun j ↦ h j x)| ≤ J.sup' hJ b := by
  obtain ⟨j₀, hj₀, h_eq⟩ := Finset.exists_mem_eq_sup' hJ (fun j ↦ h j x)
  rw [h_eq]; exact (hb j₀ hj₀ x).trans (Finset.le_sup' b hj₀)

private lemma one_step_upper_mgf_unit {S ι : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] (J : Finset ι) (hJ : J.Nonempty) {s : ι → ℝ} {f : ι → S → ℝ}
    (hf : ∀ j ∈ J, Measurable (f j)) (hbound : ∀ j ∈ J, ∀ x, |f j x| ≤ 1)
    (hmean : ∀ j ∈ J, ∫ x, f j x ∂μ = 0) {lam : ℝ} (hlam : 0 < lam) :
    let v : ι → ℝ := fun j ↦ ∫ x, (f j x) ^ 2 ∂μ
    let c₁ : ℝ := bennettPhi lam / lam
    let c₂ : ℝ := 1 + 2 * c₁
    Real.log (∫ x, Real.exp (lam * J.sup' hJ (fun j ↦ s j + f j x)) ∂μ) ≤
      lam * ∫ x, J.sup' hJ (fun j ↦ s j + c₁ * v j + c₂ * f j x) ∂μ := by
  classical
  intro v c₁ c₂
  let Y : S → ℝ := fun x ↦ J.sup' hJ (fun j ↦ s j + f j x)
  let W : S → ℝ := fun x ↦ J.sup' hJ (fun j ↦ s j + c₁ * v j + c₂ * f j x)
  obtain ⟨k, hk_mem, hk_meas, hk_eq⟩ := exists_measurable_finset_argmax J hJ
    (h := fun j x ↦ s j + f j x) (fun j hj ↦ measurable_const.add (hf j hj))
  let M : ℝ := J.sup' hJ (fun j ↦ |s j| + 1)
  have hY_meas : Measurable Y :=
    measurable_finset_sup'_apply J hJ fun j hj ↦ measurable_const.add (hf j hj)
  have hY_bdd : ∀ x, |Y x| ≤ M := abs_finset_sup'_le_bound J hJ (b := fun j ↦ |s j| + 1)
    fun j hj x ↦ by linarith [abs_add_le (s j) (f j x), hbound j hj x]
  have hY_int : Integrable Y μ := integrable_of_abs_le_const hY_meas hY_bdd
  have hW_int : Integrable W μ := integrable_of_abs_le_const
    (measurable_finset_sup'_apply J hJ fun j hj ↦
      measurable_const.add (measurable_const.mul (hf j hj)))
    (abs_finset_sup'_le_bound J hJ (b := fun j ↦ |s j + c₁ * v j| + |c₂|) fun j hj x ↦ by
      have h1 := abs_add_le (s j + c₁ * v j) (c₂ * f j x)
      rw [abs_mul c₂] at h1; nlinarith [hbound j hj x, abs_nonneg c₂])
  let c : ℝ := ∫ y, Y y ∂μ
  let D : S → ℝ := fun x ↦ Y x - c
  have hvar : ∫ x, D x ^ 2 ∂μ ≤ ∫ x, (v (k x) + 2 * f (k x) x) ∂μ := by
    have h0 := integral_sq_finset_sup'_sub_le (s := s) J hJ hf hbound hmean hk_mem hk_meas
    rw [show (fun x ↦ J.sup' hJ (fun j ↦ s j + f j x) - (s (k x) + f (k x) x)) = fun _ ↦ 0 from
      funext fun x ↦ by rw [hk_eq x, sub_self], integral_zero, mul_zero, add_zero] at h0
    exact h0
  have hD0 : ∫ x, D x ∂μ = 0 := by
    rw [integral_sub hY_int (integrable_const c), integral_const, probReal_univ, one_smul]
    simp [Y, c]
  have hD_le1 : ∀ x, D x ≤ 1 := fun x ↦ by
    obtain ⟨j₀, hj₀, hY_eq⟩ := Finset.exists_mem_eq_sup' hJ (fun j ↦ s j + f j x)
    have hf_int := integrable_of_abs_le_const (μ := μ) (hf j₀ hj₀) (hbound j₀ hj₀)
    have h1 : ∫ y, (s j₀ + f j₀ y) ∂μ ≤ c := integral_mono ((integrable_const (s j₀)).add hf_int)
      hY_int fun y ↦ Finset.le_sup' (fun j ↦ s j + f j y) hj₀
    rw [integral_add (integrable_const _) hf_int, integral_const, probReal_univ, one_smul,
      hmean j₀ hj₀, add_zero] at h1
    dsimp only [D, Y]; rw [hY_eq]; linarith [(abs_le.mp (hbound j₀ hj₀ x)).2]
  have hlogD : Real.log (∫ x, Real.exp (lam * D x) ∂μ) ≤ bennettPhi lam * ∫ x, D x ^ 2 ∂μ := by
    simpa [D] using log_integral_exp_centered_le_bennettPhi (μ := μ) (D := D)
      (hY_meas.sub measurable_const) (B := M + |c|)
      (fun x ↦ by dsimp only [D]; linarith [abs_sub (Y x) c, hY_bdd x]) hD0 zero_lt_one hlam.le
      hD_le1
  have hlog_le := hlogD.trans (mul_le_mul_of_nonneg_left hvar (bennettPhi_nonneg lam))
  have hlogY := log_integral_exp_sub_const (μ := μ) hY_meas hY_bdd lam c
  have hpiece_meas : ∀ (g : ι → S → ℝ), (∀ j ∈ J, Measurable (g j)) →
      Measurable (fun x ↦ g (k x) x) := fun g hg ↦ by
    rw [show (fun x ↦ g (k x) x) = fun x ↦ ∑ j ∈ J, Set.indicator {y | k y = j} (g j) x by
      ext x; rw [Finset.sum_eq_single (k x)]
      · simp
      · intro j _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
      · intro h; exact absurd (hk_mem x) h]
    exact Finset.measurable_sum J fun j hj ↦ (hg j hj).indicator (hk_meas j hj)
  have hvk_int : Integrable (fun x ↦ v (k x)) μ :=
    integrable_of_abs_le_const (hpiece_meas (fun j _ ↦ v j) fun _ _ ↦ measurable_const) (C := 1)
      fun x ↦ by
        rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        simpa using integral_mono (integrable_of_abs_le_const (μ := μ)
          ((hf _ (hk_mem x)).pow_const 2) (C := 1) fun y ↦ by
            rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [abs_le.mp (hbound _ (hk_mem x) y)])
          (integrable_const (1 : ℝ)) fun y ↦ by nlinarith [abs_le.mp (hbound _ (hk_mem x) y)]
  have hvf_int : Integrable (fun x ↦ v (k x) + 2 * f (k x) x) μ := hvk_int.add
    ((integrable_of_abs_le_const (hpiece_meas f hf) fun x ↦ hbound (k x) (hk_mem x) x).const_mul 2)
  have hYW : ∫ x, (Y x + c₁ * (v (k x) + 2 * f (k x) x)) ∂μ ≤ ∫ x, W x ∂μ :=
    integral_mono (hY_int.add (hvf_int.const_mul c₁)) hW_int fun x ↦ by
      rw [show Y x + c₁ * (v (k x) + 2 * f (k x) x) =
          s (k x) + c₁ * v (k x) + c₂ * f (k x) x by dsimp only [Y, c₂]; rw [← hk_eq x]; ring]
      exact Finset.le_sup' (fun j ↦ s j + c₁ * v j + c₂ * f j x) (hk_mem x)
  rw [integral_add hY_int (hvf_int.const_mul c₁), integral_const_mul] at hYW
  have hstep := mul_le_mul_of_nonneg_left hYW hlam.le
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hlam.ne'] at hstep
  change Real.log (∫ x, Real.exp (lam * Y x) ∂μ) ≤ lam * ∫ x, W x ∂μ
  dsimp only [D, c] at hlog_le hlogY hstep ⊢; linarith

private lemma finset_bousquet_bennettPhi_tail {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → S}
    (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ) (J : Finset ι) (hJ : J.Nonempty)
    {f : ι → S → ℝ} (hf : ∀ j ∈ J, Measurable (f j)) {R : ℝ} (hR : 0 < R)
    (hbound : ∀ j ∈ J, ∀ x, |f j x| ≤ R) (hmean : ∀ j ∈ J, ∀ i, ∫ ω, f j (X i ω) ∂μ = 0)
    {lam : ℝ} (hlam : 0 < lam) (δ : ℝ) :
    let Z : Ω → ℝ := fun ω ↦ J.sup' hJ (fun j ↦ ∑ i, f j (X i ω))
    let σsq : ℝ := J.sup' hJ (fun j ↦ ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ)
    μ.real {ω | ∫ ω', Z ω' ∂μ + δ ≤ Z ω} ≤
      Real.exp (-(lam * (δ / R) - ((σsq + 2 * R * ∫ ω', Z ω' ∂μ) / R ^ 2) * bennettPhi lam)) := by
  intro Z σsq
  let ν : Fin n → Measure S := fun i ↦ μ.map (X i)
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    ⟨by rw [Measure.map_apply (hX i) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let Φ : Ω → (Fin n → S) := fun ω i ↦ X i ω
  have hmp : MeasurePreserving Φ μ (Measure.pi ν) := ⟨measurable_pi_iff.mpr hX,
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable)).mp h_indep⟩
  let g : ι → S → ℝ := fun j x ↦ f j x / R
  have hg_meas : ∀ j ∈ J, Measurable (g j) := fun j hj ↦ (hf j hj).div_const R
  have hg_bound : ∀ j ∈ J, ∀ x, |g j x| ≤ 1 := fun j hj x ↦ by
    dsimp only [g]; rw [abs_div, abs_of_pos hR, div_le_one hR]; exact hbound j hj x
  have hg_mean : ∀ j ∈ J, ∀ i, ∫ x, g j x ∂(ν i) = 0 := fun j hj i ↦ by
    dsimp only [ν, g]; rw [integral_map (hX i).aemeasurable
      ((hf j hj).div_const R).aestronglyMeasurable, integral_div, hmean j hj i, zero_div]
  let P := Measure.pi ν
  let Zg : (Fin n → S) → ℝ := fun x ↦ J.sup' hJ (fun j ↦ ∑ i, g j (x i))
  let σg : ℝ := J.sup' hJ (fun j ↦ ∑ i, ∫ z, (g j z) ^ 2 ∂(ν i))
  have hZg_meas : Measurable Zg := measurable_finset_sup'_apply J hJ fun j hj ↦
    Finset.measurable_sum _ fun i _ ↦ (hg_meas j hj).comp (measurable_pi_apply i)
  have hsum_card : ∀ j ∈ J, ∀ x : Fin n → S, |∑ i, g j (x i)| ≤ n := fun j hj x ↦
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hg_bound j hj (x i)).trans (by simp))
  have hZg_bdd : ∀ x, |Zg x| ≤ n := fun x ↦ by
    simpa [Finset.sup'_const] using abs_finset_sup'_le_bound J hJ (fun j hj y ↦ hsum_card j hj y) x
  have hZg_int : Integrable Zg P := integrable_of_abs_le_const hZg_meas hZg_bdd
  have hmul_sup : ∀ {c : ℝ}, 0 ≤ c → ∀ h : ι → ℝ,
      c * J.sup' hJ h = J.sup' hJ (fun j ↦ c * h j) := fun {c} hc h ↦
    le_antisymm
      (by obtain ⟨j₀, hj₀, heq⟩ := Finset.exists_mem_eq_sup' hJ h
          rw [heq]; exact Finset.le_sup' (fun j ↦ c * h j) hj₀)
      (Finset.sup'_le hJ _ fun j hj ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' h hj) hc)
  have hZ_eq : ∀ ω, Z ω = R * Zg (Φ ω) := fun ω ↦ by
    dsimp only [Z, Zg, Φ, g]; rw [hmul_sup hR.le]; exact Finset.sup'_congr hJ rfl fun j _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (mul_div_cancel₀ _ hR.ne').symm
  have hEZ_eq : ∫ ω', Z ω' ∂μ = R * ∫ y, Zg y ∂P := by
    dsimp only [P]; simp_rw [hZ_eq]; rw [integral_const_mul, ← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable hZg_meas.aestronglyMeasurable]
  have hσ_eq : σsq = R ^ 2 * σg := by
    dsimp only [σsq, σg, g, ν]; rw [hmul_sup (sq_nonneg R)]
    exact Finset.sup'_congr hJ rfl fun j hj ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_map (hX i).aemeasurable
        (((hf j hj).div_const R).pow_const 2).aestronglyMeasurable,
        show (fun ω ↦ (f j (X i ω) / R) ^ 2) = fun ω ↦ (f j (X i ω)) ^ 2 / R ^ 2 from
          funext fun ω ↦ div_pow _ _ 2, integral_div, mul_div_cancel₀ _ (pow_ne_zero 2 hR.ne')]
  let c₁ : ℝ := bennettPhi lam / lam
  let c₂ : ℝ := 1 + 2 * c₁
  have hc₁0 : 0 ≤ c₁ := div_nonneg (bennettPhi_nonneg _) hlam.le
  have hdual := gibbs_dual_mgf_finset_sup'_sum_pi J hJ hg_meas hg_bound ν (γ := lam)
    (α := c₁) (β := c₂) fun i s ↦
      one_step_upper_mgf_unit J hJ hg_meas hg_bound (fun j hj ↦ hg_mean j hj i) hlam
  have h1_int : Integrable
      (fun x ↦ J.sup' hJ (fun j ↦ c₁ * (∑ i, ∫ z, (g j z) ^ 2 ∂(ν i)) + c₂ * ∑ i, g j (x i))) P :=
    integrable_of_abs_le_const
      (measurable_finset_sup'_apply J hJ fun j hj ↦ measurable_const.add (measurable_const.mul
        (Finset.measurable_sum _ fun i _ ↦ (hg_meas j hj).comp (measurable_pi_apply i))))
      (abs_finset_sup'_le_bound J hJ
        (b := fun j ↦ |c₁ * ∑ i, ∫ z, (g j z) ^ 2 ∂(ν i)| + |c₂| * n) fun j hj x ↦ by
          have h1 := abs_add_le (c₁ * ∑ i, ∫ z, (g j z) ^ 2 ∂(ν i)) (c₂ * ∑ i, g j (x i))
          rw [abs_mul c₂] at h1; nlinarith [hsum_card j hj x, abs_nonneg c₂])
  have hrhs_le : ∫ x, J.sup' hJ (fun j ↦ c₁ * (∑ i, ∫ z, (g j z) ^ 2 ∂(ν i)) +
      c₂ * ∑ i, g j (x i)) ∂P ≤ c₁ * σg + c₂ * ∫ y, Zg y ∂P := by
    have h2 : ∫ x, J.sup' hJ (fun j ↦ c₁ * (∑ i, ∫ z, (g j z) ^ 2 ∂(ν i)) +
        c₂ * ∑ i, g j (x i)) ∂P ≤ ∫ x, (c₁ * σg + c₂ * Zg x) ∂P :=
      integral_mono h1_int ((integrable_const (c₁ * σg)).add (hZg_int.const_mul c₂))
        fun x ↦ Finset.sup'_le hJ _ fun j hj ↦ add_le_add
          (mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun k ↦ ∑ i, ∫ z, (g k z) ^ 2 ∂(ν i)) hj) hc₁0)
          (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ ∑ i, g k (x i)) hj) (by linarith))
    rw [integral_add (integrable_const _) (hZg_int.const_mul c₂), integral_const, probReal_univ,
      one_smul, integral_const_mul] at h2
    exact h2
  have hmgf : Real.log (∫ x, Real.exp (lam * (Zg x - ∫ y, Zg y ∂P)) ∂P) ≤
      (σg + 2 * ∫ y, Zg y ∂P) * bennettPhi lam := by
    rw [log_integral_exp_sub_const (μ := P) hZg_meas hZg_bdd lam (∫ y, Zg y ∂P)]
    have hstep := mul_le_mul_of_nonneg_left hrhs_le hlam.le
    have hcalc : lam * (c₁ * σg + c₂ * ∫ y, Zg y ∂P) - lam * ∫ y, Zg y ∂P =
        (σg + 2 * ∫ y, Zg y ∂P) * bennettPhi lam := by
      rw [show lam * (c₁ * σg + c₂ * ∫ y, Zg y ∂P) - lam * ∫ y, Zg y ∂P =
        (lam * c₁) * (σg + 2 * ∫ y, Zg y ∂P) by dsimp only [c₂]; ring,
        mul_div_cancel₀ _ hlam.ne', mul_comm]
    linarith
  have hset_up : {ω | ∫ ω', Z ω' ∂μ + δ ≤ Z ω} = Φ ⁻¹' {x | δ / R ≤ Zg x - ∫ y, Zg y ∂P} := by
    ext ω; change ∫ ω', Z ω' ∂μ + δ ≤ Z ω ↔ δ / R ≤ Zg (Φ ω) - ∫ y, Zg y ∂P
    rw [hZ_eq, hEZ_eq, le_sub_iff_add_le', show R * ∫ y, Zg y ∂P + δ = R * (∫ y, Zg y ∂P + δ / R)
      by rw [mul_add, mul_div_cancel₀ _ hR.ne'], mul_le_mul_iff_right₀ hR]
  have hs_meas : NullMeasurableSet {x | δ / R ≤ Zg x - ∫ y, Zg y ∂P} (Measure.pi ν) :=
    (measurableSet_le measurable_const (hZg_meas.sub measurable_const)).nullMeasurableSet
  rw [hset_up, hmp.measureReal_preimage hs_meas]
  refine (measureReal_ge_le_exp_of_log_mgf (μ := P) (Y := fun x ↦ Zg x - ∫ y, Zg y ∂P)
    (u := δ / R) (B := (n : ℝ) + |∫ y, Zg y ∂P|) (hZg_meas.sub measurable_const)
    (fun x ↦ by linarith [abs_sub (Zg x) (∫ y, Zg y ∂P), hZg_bdd x]) hlam hmgf).trans_eq ?_
  rw [show σg + 2 * ∫ y, Zg y ∂P = (σsq + 2 * R * ∫ ω', Z ω' ∂μ) / R ^ 2 by
    rw [hσ_eq, hEZ_eq]; field_simp [hR.ne']]

/-- **Sharp Bousquet upper-tail concentration inequality with exact linear term `t * R / 3`**:
for mutually independent measurable `X : Fin n → Ω → S`, a countable nonempty class of centered
measurable functions `f : ι → S → ℝ` bounded by `R ≥ 0`, `⨆ j, ∑ i, E[f j (X i)^2] ≤ v_sq`,
`E[⨆ j, ∑ i, f j (X i)] ≤ E`, and `t ≥ 0`,
`μ.real {ω | E + √(2 * t * (v_sq + 2 * R * E)) + t * R / 3 < ⨆ j, ∑ i, f j (X i ω)} ≤ exp (-t)`. -/
theorem measureReal_iSup_sum_ge_add_sqrt_le_bousquet {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → S}
    (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ) [Countable ι] [Nonempty ι]
    {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j)) {R : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ j x, |f j x| ≤ R) (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {v_sq E t : ℝ}
    (hv : (⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) ≤ v_sq)
    (hE : (∫ ω, (⨆ j, ∑ i, f j (X i ω)) ∂μ) ≤ E) (ht : 0 ≤ t) :
    μ.real {ω | E + √(2 * t * (v_sq + 2 * R * E)) + t * R / 3 < ⨆ j, ∑ i, f j (X i ω)} ≤
      Real.exp (-t) := by
  classical
  let Z : Ω → ℝ := fun ω ↦ ⨆ j, ∑ i, f j (X i ω)
  have ⟨hEZ_nn, hσ_nn⟩ := integral_iSup_sum_nonneg_and_var_nonneg hX hf hbound hmean
  have hE_nn : 0 ≤ E := hEZ_nn.trans hE
  have hv_nn : 0 ≤ v_sq := hσ_nn.trans hv
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  rcases hR.eq_or_lt with rfl | hR_pos
  · have hZ0 : ∀ ω, Z ω = 0 := fun ω ↦ by
      have h0 (j : ι) : ∑ i, f j (X i ω) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ abs_nonpos_iff.mp (hbound j (X i ω))
      simp [Z, h0]
    have hempty : {ω | E + √(2 * t * (v_sq + 2 * 0 * E)) + t * 0 / 3 < Z ω} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [hZ0 ω]; positivity
    rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
  · let δ : ℝ := √(2 * t * (v_sq + 2 * R * E)) + t * R / 3
    let V_norm : ℝ := (v_sq + 2 * R * E) / R ^ 2
    have hV_norm_nn : 0 ≤ V_norm := div_nonneg (by positivity) (sq_nonneg R)
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    let J : ℕ → Finset ι := fun k ↦ (Finset.range (k + 1)).image e
    have hJk : ∀ k, (J k).Nonempty := fun k ↦
      ⟨e 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), rfl⟩⟩
    have hJ_mono : Monotone J := fun _ _ h ↦
      Finset.image_subset_image (Finset.range_mono (by omega))
    let Zk : ℕ → Ω → ℝ := fun k ω ↦ (J k).sup' (hJk k) (fun j ↦ ∑ i, f j (X i ω))
    let σk : ℕ → ℝ := fun k ↦ (J k).sup' (hJk k) (fun j ↦ ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ)
    have hsum_bdd : ∀ ω j, |∑ i, f j (X i ω)| ≤ (n : ℝ) * R := fun ω j ↦
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hbound j (X i ω)).trans (by simp))
    have hZ_bddAbove : ∀ ω, BddAbove (range fun j ↦ ∑ i, f j (X i ω)) := fun ω ↦
      ⟨(n : ℝ) * R, by rintro _ ⟨j, rfl⟩; exact (le_abs_self _).trans (hsum_bdd ω j)⟩
    have hσ_bddAbove : BddAbove (range fun j ↦ ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) :=
      ⟨(n : ℝ) * R ^ 2, by
        rintro _ ⟨j, rfl⟩; dsimp only
        refine (Finset.sum_le_sum (g := fun _ ↦ R ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
        refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
          (integrable_const (R ^ 2)) (ae_of_all _ fun ω ↦ ?_)).trans_eq (by simp)
        dsimp only; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound j (X i ω)) 2⟩
    have hZk_int : ∀ k, Integrable (Zk k) μ := fun k ↦ integrable_of_abs_le_const
      (measurable_finset_sup'_apply (J k) (hJk k) fun j _ ↦
        Finset.measurable_sum _ fun i _ ↦ (hf j).comp (hX i))
      fun ω ↦ by
        simpa [Finset.sup'_const] using abs_finset_sup'_le_bound (J k) (hJk k)
          (b := fun _ ↦ (n : ℝ) * R) (fun j _ y ↦ hsum_bdd y j) ω
    have hZ_int : Integrable Z μ := by
      obtain ⟨j₀⟩ := ‹Nonempty ι›
      exact integrable_of_abs_le_const
        (Measurable.iSup fun j ↦ Finset.measurable_sum _ fun i _ ↦ (hf j).comp (hX i))
        (C := (n : ℝ) * R) fun ω ↦ abs_le.mpr
          ⟨((neg_le_abs _).trans (hsum_bdd ω j₀) |> neg_le.mp).trans (le_ciSup (hZ_bddAbove ω) j₀),
            ciSup_le fun j ↦ (le_abs_self _).trans (hsum_bdd ω j)⟩
    have hEZk_le : ∀ k, ∫ ω', Zk k ω' ∂μ ≤ E := fun k ↦ (integral_mono (hZk_int k) hZ_int
      fun ω ↦ Finset.sup'_le _ _ fun j _ ↦ le_ciSup (hZ_bddAbove ω) j).trans hE
    have hσk_le : ∀ k, σk k ≤ v_sq := fun k ↦
      (Finset.sup'_le _ _ fun j _ ↦ le_ciSup hσ_bddAbove j).trans hv
    have htail_lam : ∀ lam > 0,
        μ.real {ω | E + √(2 * t * (v_sq + 2 * R * E)) + t * R / 3 < Z ω} ≤
          Real.exp (-(lam * (δ / R) - V_norm * bennettPhi lam)) := fun lam hlam ↦ by
      let A : ℕ → Set Ω := fun k ↦ {ω | E + δ ≤ Zk k ω}
      have hA_mono : Monotone A := fun k₁ k₂ h ω (hω : E + δ ≤ Zk k₁ ω) ↦
        hω.trans (Finset.sup'_mono _ (hJ_mono h) _)
      have hsub_union : {ω | E + √(2 * t * (v_sq + 2 * R * E)) + t * R / 3 < Z ω} ⊆
          ⋃ k, A k := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω
        obtain ⟨j, hj⟩ := lt_ciSup_iff (hZ_bddAbove ω) |>.mp
          (by dsimp only [δ]; linarith : E + δ < Z ω)
        obtain ⟨k, rfl⟩ := he j
        exact mem_iUnion.mpr ⟨k, hj.le.trans (Finset.le_sup' (fun j ↦ ∑ i, f j (X i ω))
          (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩))⟩
      have hμ_tendsto : Tendsto (fun k ↦ μ.real (A k)) atTop (nhds (μ.real (⋃ k, A k))) :=
        (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hA_mono)
      refine (measureReal_mono hsub_union (measure_ne_top μ _)).trans
        (le_of_tendsto hμ_tendsto (Eventually.of_forall fun k ↦ ?_))
      have hAk_sub : A k ⊆ {ω | ∫ ω', Zk k ω' ∂μ + δ ≤ Zk k ω} := fun ω hω ↦ by
        simp only [A, Set.mem_ofPred_eq] at hω ⊢; linarith [hEZk_le k]
      have hfin := finset_bousquet_bennettPhi_tail hX h_indep (J k) (hJk k)
        (fun j _ ↦ hf j) hR_pos (fun j _ x ↦ hbound j x) (fun j _ i ↦ hmean j i) hlam δ
      dsimp only at hfin
      refine (measureReal_mono hAk_sub (measure_ne_top μ _)).trans
        (hfin.trans (Real.exp_le_exp.mpr ?_))
      have hVk_le : (σk k + 2 * R * ∫ ω', Zk k ω' ∂μ) / R ^ 2 ≤ V_norm :=
        div_le_div_of_nonneg_right (by nlinarith [hσk_le k, hEZk_le k, hR_pos]) (sq_nonneg R)
      dsimp only [Zk, σk] at hVk_le ⊢
      linarith [mul_le_mul_of_nonneg_right hVk_le (bennettPhi_nonneg lam)]
    rcases hV_norm_nn.eq_or_lt with hV0 | hV_pos
    · have hVR0 : v_sq + 2 * R * E = 0 :=
        (div_eq_zero_iff.mp hV0.symm).resolve_right (pow_ne_zero 2 hR_pos.ne')
      refine (htail_lam 3 (by norm_num)).trans_eq ?_
      congr 1; dsimp only [δ]
      rw [← hV0, hVR0, mul_zero, Real.sqrt_zero, zero_add, zero_mul, sub_zero]
      field_simp [hR_pos.ne']
    · let y : ℝ := t / V_norm
      have hy_pos : 0 < y := div_pos ht_pos hV_pos
      let u : ℝ := √(2 * y) + y / 3
      have hu_pos : 0 < u := by dsimp only [u]; positivity
      refine (htail_lam (Real.log (1 + u)) (Real.log_pos (by linarith))).trans
        (Real.exp_le_exp.mpr ?_)
      have hW : 0 < v_sq + 2 * R * E := by
        contrapose! hV_pos; exact div_nonpos_of_nonpos_of_nonneg hV_pos (sq_nonneg R)
      have hδ_eq : δ / R = V_norm * u := by
        dsimp only [δ, u, y, V_norm]
        have hsqrt : √(2 * (t / ((v_sq + 2 * R * E) / R ^ 2))) =
            R * √(2 * t * (v_sq + 2 * R * E)) / (v_sq + 2 * R * E) := by
          rw [show 2 * (t / ((v_sq + 2 * R * E) / R ^ 2)) =
              R ^ 2 * (2 * t * (v_sq + 2 * R * E)) / (v_sq + 2 * R * E) ^ 2 by
                field_simp [hR_pos.ne', hW.ne'],
            Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg R),
            Real.sqrt_sq hR_pos.le, Real.sqrt_sq hW.le]
        rw [hsqrt]; field_simp [hR_pos.ne', hW.ne']
      have hrate : Real.log (1 + u) * (δ / R) - V_norm * bennettPhi (Real.log (1 + u)) =
          V_norm * bennettRate u := by
        rw [hδ_eq, show Real.log (1 + u) * (V_norm * u) - V_norm * bennettPhi (Real.log (1 + u)) =
            V_norm * (Real.log (1 + u) * u - bennettPhi (Real.log (1 + u))) by ring,
          mul_sub_bennettPhi_log_one_add (by linarith : -1 < u)]
      have hinv := mul_le_mul_of_nonneg_left
        (le_bennettRate_sqrt_two_mul_add_div_three hy_pos.le) hV_pos.le
      have hVy : V_norm * y = t := mul_div_cancel₀ t hV_pos.ne'
      rw [hrate]; dsimp only [u]; linarith

/-- Weak-inequality corollary of `measureReal_iSup_sum_ge_add_sqrt_le_bousquet` when `0 < t`
and at least one of `R` or `v_sq + 2 * R * E` is strictly positive. -/
theorem measureReal_iSup_sum_ge_add_sqrt_le_bousquet_of_pos {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → S}
    (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ) [Countable ι] [Nonempty ι]
    {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j)) {R : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ j x, |f j x| ≤ R) (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {v_sq E t : ℝ}
    (hv : (⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) ≤ v_sq)
    (hE : (∫ ω, (⨆ j, ∑ i, f j (X i ω)) ∂μ) ≤ E) (ht : 0 < t)
    (hpos : 0 < R ∨ 0 < v_sq + 2 * R * E) :
    μ.real {ω | E + √(2 * t * (v_sq + 2 * R * E)) + t * R / 3 ≤ ⨆ j, ∑ i, f j (X i ω)} ≤
      Real.exp (-t) := by
  have ⟨hEZ_nn, hσ_nn⟩ := integral_iSup_sum_nonneg_and_var_nonneg hX hf hbound hmean
  have hE_nn : 0 ≤ E := hEZ_nn.trans hE
  have hv_nn : 0 ≤ v_sq := hσ_nn.trans hv
  have hV_nn : 0 ≤ v_sq + 2 * R * E := by positivity
  let tm : ℕ → ℝ := fun m ↦ t * (1 - 1 / ((m : ℝ) + 2))
  have htm_pos : ∀ m, 0 < tm m := fun m ↦ mul_pos ht
    (sub_pos.mpr ((div_lt_one (by positivity : (0 : ℝ) < (m : ℝ) + 2)).mpr (by linarith)))
  have htm_lt : ∀ m, tm m < t := fun m ↦ by
    nlinarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]
  have htm_tendsto : Tendsto tm atTop (nhds t) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [tm] using (tendsto_const_nhds (x := t)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
  refine ge_of_tendsto (Real.continuous_exp.continuousAt.tendsto.comp htm_tendsto.neg)
    (Filter.Eventually.of_forall fun m ↦ ?_)
  have hlt_step : √(2 * tm m * (v_sq + 2 * R * E)) + tm m * R / 3 <
      √(2 * t * (v_sq + 2 * R * E)) + t * R / 3 := by
    rcases hpos with hR_pos | hV_pos
    · linarith [Real.sqrt_le_sqrt (by nlinarith [htm_lt m] :
        2 * tm m * (v_sq + 2 * R * E) ≤ 2 * t * (v_sq + 2 * R * E)),
        show tm m * R / 3 < t * R / 3 by nlinarith [htm_lt m]]
    · linarith [Real.sqrt_lt_sqrt (mul_nonneg (mul_nonneg zero_le_two (htm_pos m).le) hV_nn)
        (by nlinarith [htm_lt m] : 2 * tm m * (v_sq + 2 * R * E) < 2 * t * (v_sq + 2 * R * E)),
        show tm m * R / 3 ≤ t * R / 3 by nlinarith [htm_lt m]]
  exact (measureReal_mono (fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; linarith)
    (measure_ne_top μ _)).trans (measureReal_iSup_sum_ge_add_sqrt_le_bousquet
      hX h_indep hf hR hbound hmean hv hE (htm_pos m).le)

/-- Non-vacuity witness on `(Fin 2 → ℝ, Measure.pi (fun _ ↦ rademacherMeasure))` exercising both
the Bernstein sub-gamma MGF bound and the sharp Bousquet quantile inequality. -/
theorem hasSubGammaMGF_and_sharp_bousquet_rademacher_witness :
    let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ ↦ TauCeti.Probability.rademacherMeasure)
    ∃ (f : Bool → ℝ → ℝ) (E : ℝ), (∀ j, Measurable (f j)) ∧ (∀ j x, |f j x| ≤ 1) ∧
      HasSubGammaMGF (fun ω : Fin 2 → ℝ ↦ ∑ i : Fin 2, f true (ω i)) 2 1 μ ∧
      0 < E ∧ E = ∫ ω, (⨆ j : Bool, ∑ i : Fin 2, f j (ω i)) ∂μ ∧
      μ.real {ω | E + √(2 * (2 + 2 * E)) + 1 / 3 ≤ ⨆ j : Bool, ∑ i : Fin 2, f j (ω i)} ≤
        Real.exp (-1) := by
  intro μ
  let ν : Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  let clip : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
  let f : Bool → ℝ → ℝ := fun b x ↦ if b then clip x else -clip x
  have hclip_meas : Measurable clip := measurable_const.max (measurable_const.min measurable_id)
  have hf_meas : ∀ b, Measurable (f b) := fun b ↦ by
    cases b <;> [exact hclip_meas.neg; exact hclip_meas]
  have hclip_abs : ∀ x, |clip x| ≤ 1 := fun x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hf_abs : ∀ b x, |f b x| ≤ 1 := fun b x ↦ by cases b <;> simpa [f] using hclip_abs x
  have hX : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have h_indep : iIndepFun X μ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmap : ∀ i, μ.map (X i) = TauCeti.Probability.rademacherMeasure := fun i ↦
    (measurePreserving_eval ν i).map_eq
  have hmean : ∀ b i, ∫ ω, f b (X i ω) ∂μ = 0 := fun b i ↦ by
    rw [← integral_map (hX i).aemeasurable (hf_meas b).aestronglyMeasurable, hmap i,
      TauCeti.Probability.integral_rademacherMeasure]; cases b <;> norm_num [f, clip]
  have hvar_each : ∀ b i, ∫ ω, (f b (X i ω)) ^ 2 ∂μ = 1 := fun b i ↦ by
    rw [← integral_map (hX i).aemeasurable ((hf_meas b).pow_const 2).aestronglyMeasurable,
      hmap i, TauCeti.Probability.integral_rademacherMeasure]; cases b <;> norm_num [f, clip]
  have hvar_sum : ∀ b, ∑ i : Fin 2, ∫ ω, (f b (X i ω)) ^ 2 ∂μ = 2 := fun b ↦ by simp [hvar_each]
  let Y : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ f true (X i ω)
  have hY_lp : ∀ i, MemLp (Y i) 2 μ := fun i ↦ MemLp.of_bound
    ((hf_meas true).comp (hX i)).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs, Y] using hf_abs true (X i ω))
  obtain ⟨hm_int, hm⟩ := bernstein_moments_of_ae_le hY_lp (v := 2) (R := 1) zero_le_two zero_lt_one
    (fun i ↦ ae_of_all _ fun ω ↦ (le_abs_self _).trans (hf_abs true (X i ω))) (hvar_sum true).le
  have hsubg : HasSubGammaMGF (fun ω : Fin 2 → ℝ ↦ ∑ i : Fin 2, f true (ω i)) 2 1 μ := by
    simpa [Y, X, hmean true] using hasSubGammaMGF_sum_sub_integral_of_bernstein
      (h_indep.comp (fun _ ↦ f true) (fun _ ↦ hf_meas true)) hY_lp zero_le_two zero_lt_one
      (hvar_sum true).le hm_int hm
  let E : ℝ := ∫ ω, (⨆ j : Bool, ∑ i : Fin 2, f j (X i ω)) ∂μ
  have hE_pos : 0 < E := by
    have hZ_eq : ∀ ω : Fin 2 → ℝ, (⨆ b : Bool, ∑ i, f b (X i ω)) = |clip (ω 0) + clip (ω 1)| :=
      fun ω ↦ by
        rw [show (⨆ b : Bool, ∑ i, f b (X i ω)) = max (∑ i, f false (X i ω)) (∑ i, f true (X i ω))
          from le_antisymm
            (ciSup_le fun b ↦ by cases b <;> [exact le_max_left _ _; exact le_max_right _ _])
            (max_le (le_ciSup (f := fun b ↦ ∑ i, f b (X i ω)) (finite_range _).bddAbove false)
              (le_ciSup (f := fun b ↦ ∑ i, f b (X i ω)) (finite_range _).bddAbove true)),
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [f, X, Bool.false_eq_true, ↓reduceIte, ← neg_add, max_comm, abs_eq_max_neg]
    dsimp only [E]; simp_rw [hZ_eq]
    have hmp := measurePreserving_piFinTwo ν
    have hmeas_abs : Measurable fun p : ℝ × ℝ ↦ |clip p.1 + clip p.2| := continuous_abs.measurable
      |>.comp ((hclip_meas.comp measurable_fst).add (hclip_meas.comp measurable_snd))
    rw [show ∫ ω : Fin 2 → ℝ, |clip (ω 0) + clip (ω 1)| ∂μ =
        ∫ p : ℝ × ℝ, |clip p.1 + clip p.2| ∂((ν 0).prod (ν 1)) by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas_abs.aestronglyMeasurable]
      rfl, integral_prod _ (Integrable.of_bound hmeas_abs.aestronglyMeasurable 2
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          linarith [abs_add_le (clip p.1) (clip p.2), hclip_abs p.1, hclip_abs p.2]))]
    simp only [ν, TauCeti.Probability.integral_rademacherMeasure]; norm_num [clip]
  refine ⟨f, E, hf_meas, hf_abs, hsubg, hE_pos, rfl, ?_⟩
  simpa [X] using measureReal_iSup_sum_ge_add_sqrt_le_bousquet_of_pos hX h_indep hf_meas
    zero_le_one hf_abs hmean (v_sq := 2) (E := E) (t := 1) (by simp [hvar_sum]) le_rfl
    zero_lt_one (Or.inl zero_lt_one)

end SharpBousquet
end ProbabilityTheory
end
