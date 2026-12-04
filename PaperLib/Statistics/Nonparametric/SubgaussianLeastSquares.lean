/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.LeastSquaresRatio

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Independence.Integration

/-!
# Sub-Gaussian Bounded Least-Squares Oracle Inequality and Parametric Events

High-probability sub-Gaussian bounded least-squares oracle inequalities in the
Györfi–Kohler–Krzyżak–Walk framework, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). The module establishes a measurable event on
`(Fin n → α) × (Fin n → ℝ)` controlling every approximate least-squares ERM simultaneously, a
jointly measurable parametric oracle event on `ζ × (Fin n → α) × (Fin n → ℝ)` across indexed
function classes, arbitrary probability-space law pushforwards, and `[Nontrivial]` sharpness and
non-vacuity witnesses on `ℝ`.

## Main definitions

* `ProbabilityTheory.shiftIdRealClass`: the shifted identity class `{x ↦ x - c : c ∈ ℝ}` on `ℝ`.

## Main results

* `ProbabilityTheory.exists_measurableSet_parametric_popSqError_approxERM_le`: jointly measurable
  parametric oracle event on `ζ × (Fin n → α) × (Fin n → ℝ)` with uniform high-probability slice
  guarantees across indexed function-class families.
* `ProbabilityTheory.exists_measurableSet_popSqError_approxERM_le`: measurable high-probability
  event on `(Fin n → α) × (Fin n → ℝ)` controlling every approximate least-squares ERM
  simultaneously without estimator-selection measurability.
* `ProbabilityTheory.measureReal_forall_approxERM_popSqError_le_ge`,
  `ProbabilityTheory.measureReal_popSqError_approxERM_le_ge`,
  `ProbabilityTheory.measureReal_popSqError_approxERM_le_ge_of_le`: sub-Gaussian bounded
  least-squares oracle inequalities on canonical product spaces and arbitrary probability spaces
  (including the `p = 0` boundary case).
* `ProbabilityTheory.hasPseudoDimLe_shiftIdRealClass_one`,
  `ProbabilityTheory.not_hasPseudoDimLe_abs_comp_shiftIdRealClass_one`,
  `ProbabilityTheory.pseudoDim_indexedHeads_bool_constRealClass`,
  `ProbabilityTheory.exists_nontrivial_subgaussianLeastSquares_witness`: `[Nontrivial]` sharpness
  and non-vacuity witnesses on `ℝ`.

## References

* L. Györfi, M. Kohler, A. Krzyżak, and H. Walk, *A Distribution-Free Theory of Nonparametric
  Regression*, Springer Series in Statistics, Springer-Verlag, New York, 2002,
  `doi:10.1007/b97848`.
* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge University
  Press, 2019, `doi:10.1017/9781108627771`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`,
  ISBN `978-0-19-953525-5`.
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Private Conditional Sub-Gaussian and Composition-Product Helpers -/

section Helpers

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma one_le_log_exp_one_mul_div {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    1 ≤ Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) := by
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) <|
    (le_div_iff₀ (Nat.cast_pos.mpr hp)).mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hpn) (Real.exp_pos 1).le)

private lemma exp_neg_mul_log_exp_one_mul_div {p n : ℕ} (hp : 1 ≤ p) (hn : 0 < n) :
    Real.exp (-((p : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)))) =
      ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← mul_neg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity), inv_div]

private lemma measureReal_mean_abs_gt_two_sqrt_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {e : Fin n → Ω → ℝ} (hind : iIndepFun e μ) (hmeas : ∀ i, Measurable (e i))
    {σ_sq : ℝ≥0} (hsubG : ∀ i, HasSubgaussianMGF (e i) σ_sq μ) :
    μ.real {ω | 2 * √(σ_sq : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, |e i ω|} ≤
      ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p := by
  have hn : 0 < n := hp.trans hpn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- Step 1: handle the degenerate zero-variance case `σ_sq = 0`.
  by_cases hσ : σ_sq = 0
  · subst hσ
    have hae : ∀ᵐ ω ∂μ, ∀ i : Fin n, e i ω = 0 :=
      ae_all_iff.mpr fun i ↦ (hsubG i).ae_eq_zero_of_hasSubgaussianMGF_zero
    have hzero : μ {ω | 2 * √((0 : ℝ≥0) : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, |e i ω|} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      intro hall
      simp only [Set.mem_ofPred_eq, NNReal.coe_zero, Real.sqrt_zero, mul_zero] at hω
      simp [hall] at hω
    rw [measureReal_def, hzero, ENNReal.toReal_zero]; positivity
  -- Step 2: bound the MGF of `∑ |e i|` via independence at `lam = 2 / √σ_sq`.
  have hσ_pos : (0 : ℝ) < σ_sq := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ)
  let lam : ℝ := 2 / √(σ_sq : ℝ)
  have hlam_pos : 0 < lam := div_pos zero_lt_two (Real.sqrt_pos.mpr hσ_pos)
  have hfactor : ∀ i : Fin n, Integrable (fun ω ↦ Real.exp (lam * |e i ω|)) μ ∧
      ∫ ω, Real.exp (lam * |e i ω|) ∂μ ≤ 2 * Real.exp (lam ^ 2 * (σ_sq : ℝ) / 2) := fun i ↦ by
    have hdom : ∀ ω,
        Real.exp (lam * |e i ω|) ≤ Real.exp (lam * e i ω) + Real.exp ((-lam) * e i ω) :=
      fun ω ↦ by
        rcases le_total 0 (e i ω) with h | h
        · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-lam) * e i ω)]
        · rw [abs_of_nonpos h, mul_neg, ← neg_mul]; linarith [Real.exp_pos (lam * e i ω)]
    have hint_sum : Integrable (fun ω ↦ Real.exp (lam * e i ω) + Real.exp ((-lam) * e i ω)) μ :=
      ((hsubG i).integrable_exp_mul lam).add ((hsubG i).integrable_exp_mul (-lam))
    have hint_abs := hint_sum.mono'
      ((by fun_prop : Measurable fun ω ↦ Real.exp (lam * |e i ω|)).aestronglyMeasurable)
      (ae_of_all μ fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hdom ω)
    refine ⟨hint_abs, (integral_mono hint_abs hint_sum hdom).trans ?_⟩
    rw [integral_add ((hsubG i).integrable_exp_mul lam) ((hsubG i).integrable_exp_mul (-lam))]
    have h1 : ∫ ω, Real.exp (lam * e i ω) ∂μ ≤ Real.exp (lam ^ 2 * (σ_sq : ℝ) / 2) := by
      simpa [mgf, mul_comm, mul_left_comm, mul_assoc] using (hsubG i).mgf_le lam
    have h2 : ∫ ω, Real.exp ((-lam) * e i ω) ∂μ ≤ Real.exp (lam ^ 2 * (σ_sq : ℝ) / 2) := by
      simpa [mgf, neg_sq, mul_comm, mul_left_comm, mul_assoc] using (hsubG i).mgf_le (-lam)
    linarith
  have heq_prod : (fun ω ↦ Real.exp (lam * ∑ i : Fin n, |e i ω|)) =
      fun ω ↦ ∏ i : Fin n, Real.exp (lam * |e i ω|) := by ext ω; rw [Finset.mul_sum, Real.exp_sum]
  have hcomp : iIndepFun (fun i ω ↦ Real.exp (lam * |e i ω|)) μ :=
    hind.comp (fun _ z ↦ Real.exp (lam * |z|)) (fun _ ↦ by fun_prop)
  have hprod_int : Integrable (fun ω ↦ Real.exp (lam * ∑ i : Fin n, |e i ω|)) μ := by
    rw [heq_prod]
    have haux : ∀ s : Finset (Fin n),
        Integrable (fun ω ↦ ∏ i ∈ s, Real.exp (lam * |e i ω|)) μ := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hind_a := (hcomp.indepFun_finsetProd_of_notMem (fun _ ↦ by fun_prop) ha).symm
        have ih' : Integrable (∏ i ∈ s, fun ω ↦ Real.exp (lam * |e i ω|)) μ := by
          convert ih using 1; ext ω; simp [Finset.prod_apply]
        convert hind_a.integrable_mul (hfactor a).1 ih' using 1
        ext ω; simp [Finset.prod_insert ha, Pi.mul_apply, Finset.prod_apply]
    exact haux Finset.univ
  have hmgf_le : mgf (fun ω ↦ ∑ i : Fin n, |e i ω|) μ lam ≤
      (2 * Real.exp (lam ^ 2 * (σ_sq : ℝ) / 2)) ^ n := by
    rw [mgf, heq_prod, iIndepFun.integral_fun_prod_comp (f := fun _ z ↦ Real.exp (lam * |z|))
      hind (fun i ↦ (hmeas i).aemeasurable)
      (fun _ ↦ (by fun_prop : Measurable fun z : ℝ ↦ Real.exp (lam * |z|)).aestronglyMeasurable)]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (fun i _ ↦ (hfactor i).2)).trans_eq (by simp)
  -- Step 3: apply Chernoff's bound and compare `exp (-n)` with `(p / (e * n)) ^ p`.
  have hsub_set : {ω | 2 * √(σ_sq : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, |e i ω|} ⊆
      {ω | 2 * (n : ℝ) * √(σ_sq : ℝ) ≤ ∑ i : Fin n, |e i ω|} := fun ω hω ↦ by
    have h1 := mul_lt_mul_of_pos_left (show 2 * √(σ_sq : ℝ) < (n : ℝ)⁻¹ * ∑ i, |e i ω| from hω)
      hn_pos
    rw [mul_inv_cancel_left₀ hn_pos.ne'] at h1; change 2 * (n : ℝ) * √(σ_sq : ℝ) ≤ _; linarith
  have hcalc : Real.exp (-(lam * (2 * (n : ℝ) * √(σ_sq : ℝ)))) *
      (2 * Real.exp (lam ^ 2 * (σ_sq : ℝ) / 2)) ^ n ≤ Real.exp (-(n : ℝ)) := by
    have hlam_sq : lam ^ 2 * (σ_sq : ℝ) / 2 = 2 := by
      dsimp [lam]; rw [div_pow, Real.sq_sqrt hσ_pos.le]; field_simp [hσ_pos.ne']
    have hlam_lin : lam * (2 * (n : ℝ) * √(σ_sq : ℝ)) = 4 * (n : ℝ) := by
      dsimp [lam]; field_simp [(Real.sqrt_pos.mpr hσ_pos).ne']; ring
    have hpow : (2 * Real.exp 2) ^ n ≤ Real.exp (3 * (n : ℝ)) :=
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right two_le_exp_one (Real.exp_pos 2).le) n).trans_eq <| by
        rw [← Real.exp_add, show (1 : ℝ) + 2 = 3 by norm_num, ← Real.exp_nat_mul]; ring_nf
    rw [hlam_sq, hlam_lin]
    exact (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  have hexp_le : Real.exp (-(n : ℝ)) ≤ ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p := by
    rw [← exp_neg_mul_log_exp_one_mul_div hp hn]
    exact Real.exp_le_exp.mpr (by linarith [mul_log_exp_one_mul_div_le hp hn])
  refine (measureReal_mono hsub_set).trans <|
    (measure_ge_le_exp_mul_mgf (μ := μ) (X := fun ω ↦ ∑ i : Fin n, |e i ω|)
      (t := lam) (2 * (n : ℝ) * √(σ_sq : ℝ)) hlam_pos.le hprod_int).trans <|
    (mul_le_mul_of_nonneg_left hmgf_le (Real.exp_pos _).le).trans ?_
  simpa [neg_mul] using hcalc.trans hexp_le

private lemma measureReal_conditional_net_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {σ_sq : ℝ≥0} (hσ_pos : (0 : ℝ) < σ_sq) (v : Fin n → ℝ)
    {e : Fin n → Ω → ℝ} (hind : iIndepFun e μ) (hsubG : ∀ i, HasSubgaussianMGF (e i) σ_sq μ) :
    let V : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (v i) ^ 2
    let s : ℝ := 16 * (σ_sq : ℝ) * ((p : ℝ) / (n : ℝ)) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ))
    μ.real {ω | (1 / 8 : ℝ) * V + s ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, e i ω * v i} ≤
      ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (4 * p) := by
  intro V s
  have hn : 0 < n := hp.trans hpn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_pos : 0 < s := by
    have : 0 < Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) := by
      linarith [one_le_log_exp_one_mul_div hp hpn]
    dsimp [s]; positivity
  have hV_nn : 0 ≤ V := mul_nonneg (inv_nonneg.mpr hn_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let coeff : Fin n → ℝ := fun i ↦ (n : ℝ)⁻¹ * v i
  have hsum_subG := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ)
    (hind.comp (fun i z ↦ coeff i * z) (fun _ ↦ by fun_prop))
    (fun i _ ↦ (hsubG i).const_mul (coeff i))
  have hsum_eq : ∀ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, e i ω * v i = ∑ i : Fin n, coeff i * e i ω :=
    fun ω ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [coeff]; ring
  rw [show {ω | (1 / 8 : ℝ) * V + s ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, e i ω * v i} =
      {ω | (1 / 8 : ℝ) * V + s ≤ ∑ i : Fin n, coeff i * e i ω} by ext ω; simp [hsum_eq]]
  let varSum : ℝ≥0 := ∑ i : Fin n, ⟨(coeff i) ^ 2, sq_nonneg _⟩ * σ_sq
  have hvar_eq : (varSum : ℝ) = (σ_sq : ℝ) * V / (n : ℝ) := by
    have hcoe : (varSum : ℝ) = ∑ i : Fin n, (coeff i) ^ 2 * (σ_sq : ℝ) := by
      dsimp [varSum]; push_cast; rfl
    rw [hcoe, ← Finset.sum_mul, show ∑ i : Fin n, (coeff i) ^ 2 =
        ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, (v i) ^ 2 by
      dsimp [coeff]; simp_rw [mul_pow, ← Finset.mul_sum]]
    dsimp [V]; field_simp [hn_pos.ne']
  by_cases hvar0 : varSum = 0
  · have hsum0 : HasSubgaussianMGF (fun ω ↦ ∑ i : Fin n, coeff i * e i ω) 0 μ := by
      have h : HasSubgaussianMGF (fun ω ↦ ∑ i : Fin n, coeff i * e i ω) varSum μ := hsum_subG
      rwa [hvar0] at h
    have hzero : μ {ω | (1 / 8 : ℝ) * V + s ≤ ∑ i : Fin n, coeff i * e i ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_)
        (ae_iff.mp hsum0.ae_eq_zero_of_hasSubgaussianMGF_zero)
      intro (h0 : ∑ i, coeff i * e i ω = 0)
      linarith [show (1 / 8 : ℝ) * V + s ≤ ∑ i, coeff i * e i ω from hω]
    rw [measureReal_def, hzero, ENNReal.toReal_zero]; positivity
  have hvar_pos : (0 : ℝ) < varSum := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvar0)
  have hV_pos : 0 < V := by
    by_contra! hle; rw [le_antisymm hle hV_nn, mul_zero, zero_div] at hvar_eq; linarith
  have hexp_arg : -((1 / 8 : ℝ) * V + s) ^ 2 / (2 * (varSum : ℝ)) ≤
      -(4 * (p : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ))) := by
    rw [hvar_eq]
    have hratio : (1 / 2 : ℝ) * V * s / (2 * ((σ_sq : ℝ) * V / (n : ℝ))) =
        4 * (p : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) := by
      dsimp [s]; field_simp [hσ_pos.ne', hV_pos.ne', hn_pos.ne']; ring
    have hdiv := div_le_div_of_nonneg_right
      (show (1 / 2 : ℝ) * V * s ≤ ((1 / 8 : ℝ) * V + s) ^ 2 by
        nlinarith [sq_nonneg ((1 / 8 : ℝ) * V - s)])
      (by positivity : 0 ≤ 2 * ((σ_sq : ℝ) * V / (n : ℝ)))
    rw [hratio] at hdiv; rw [neg_div]; linarith
  have hexp_eq : Real.exp (-(4 * (p : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)))) =
      ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (4 * p) := by
    rw [show -(4 * (p : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ))) =
        (4 : ℕ) * -((p : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ))) by push_cast; ring,
      Real.exp_nat_mul, exp_neg_mul_log_exp_one_mul_div hp hn, ← pow_mul, mul_comm p 4]
  exact (hsum_subG.measure_ge_le (by linarith)).trans
    ((Real.exp_le_exp.mpr hexp_arg).trans_eq hexp_eq)

private lemma measureReal_conditional_sup_subgaussian_le {α Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {B : ℝ} (hB : 0 < B) {σ_sq : ℝ≥0} {ℱ : Set (α → ℝ)} (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    (hpdim : HasPseudoDimLe ℱ p) (x : Fin n → α) (f_star : α → ℝ)
    {e : Fin n → Ω → ℝ} (hind : iIndepFun e μ) (hmeas : ∀ i, Measurable (e i))
    (hsubG : ∀ i, HasSubgaussianMGF (e i) σ_sq μ) :
    μ.real {ω | ∃ f ∈ ℱ,
      (1 / 2 : ℝ) * sampleSqError x f f_star +
        (64 * (σ_sq : ℝ) + 4 * B * √(σ_sq : ℝ) + 4 * B ^ 2) *
          ((p : ℝ) / (n : ℝ)) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) <
        2 * (n : ℝ)⁻¹ * ∑ i : Fin n, e i ω * (f (x i) - f_star (x i))} ≤
      2 * ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p := by
  classical
  have hn : 0 < n := hp.trans hpn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hlog_ge := one_le_log_exp_one_mul_div hp hpn
  -- Step 1: handle the degenerate zero-variance case `σ_sq = 0`.
  by_cases hσ : σ_sq = 0
  · subst hσ
    have hae : ∀ᵐ ω ∂μ, ∀ i : Fin n, e i ω = 0 :=
      ae_all_iff.mpr fun i ↦ (hsubG i).ae_eq_zero_of_hasSubgaussianMGF_zero
    have hzero : μ {ω | ∃ f ∈ ℱ,
        (1 / 2 : ℝ) * sampleSqError x f f_star +
          (64 * ((0 : ℝ≥0) : ℝ) + 4 * B * √((0 : ℝ≥0) : ℝ) + 4 * B ^ 2) *
            ((p : ℝ) / (n : ℝ)) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) <
          2 * (n : ℝ)⁻¹ * ∑ i : Fin n, e i ω * (f (x i) - f_star (x i))} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      intro (hall : ∀ i, e i ω = 0); obtain ⟨f, _, hgt⟩ := hω
      have hnn1 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sampleSqError_nonneg x f f_star)
      have hnn2 : 0 ≤ 4 * B ^ 2 * ((p : ℝ) / (n : ℝ)) *
          Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) := mul_nonneg (by positivity) (by linarith)
      simp only [hall, zero_mul, Finset.sum_const_zero, mul_zero, NNReal.coe_zero,
        Real.sqrt_zero, zero_add] at hgt
      linarith
    rw [measureReal_def, hzero, ENNReal.toReal_zero]; positivity
  -- Step 2: extract a finite `ℓ∞` covering net `S` at radius `τ = B * p / n`.
  have hσ_pos : (0 : ℝ) < σ_sq := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ)
  let τ : ℝ≥0 := ⟨B * (p : ℝ) / (n : ℝ), by positivity⟩
  have hτ_val : (τ : ℝ) = B * (p : ℝ) / (n : ℝ) := rfl
  have hτ_pos : 0 < (τ : ℝ) := by rw [hτ_val]; positivity
  have hτ_le : (τ : ℝ) ≤ 2 * B := by
    rw [hτ_val, mul_div_assoc]; nlinarith [(div_le_one hn_pos).mpr (Nat.cast_le.mpr hpn)]
  obtain ⟨S, _, hS_cov, hS_card0⟩ := exists_finset_cover_evalSet hbdd hp hpn hτ_pos hτ_le hpdim x
  have hS_card_le : (S.card : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (p : ℝ)) ^ (3 * p) := by
    refine hS_card0.trans ((pow_le_pow_left₀ (by positivity) ?_ p).trans_eq (by rw [← pow_mul]))
    rw [show 2 * Real.exp 1 * (n : ℝ) * B / ((τ : ℝ) * (p : ℝ)) =
        2 * Real.exp 1 * ((n : ℝ) / (p : ℝ)) ^ 2 by
      rw [hτ_val]; field_simp [hB.ne', hp_pos.ne', hn_pos.ne']]
    have h1 : (2 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith [two_le_exp_one, Real.exp_pos 1]
    have he : (2 : ℝ) * Real.exp 1 ≤ Real.exp 1 ^ 3 := by nlinarith [Real.exp_pos 1]
    have h3 : (1 : ℝ) ≤ (n : ℝ) / (p : ℝ) := (one_le_div hp_pos).mpr (Nat.cast_le.mpr hpn)
    have hnp : ((n : ℝ) / (p : ℝ)) ^ 2 ≤ ((n : ℝ) / (p : ℝ)) ^ 3 := by
      nlinarith [sq_nonneg ((n : ℝ) / (p : ℝ))]
    exact (mul_le_mul he hnp (sq_nonneg _) (by positivity)).trans_eq (by ring)
  -- Step 3: reduce the supremum exceedance event to `E_abs ∪ ⋃ u ∈ S, E_net u`.
  let s_val : ℝ := 16 * (σ_sq : ℝ) * ((p : ℝ) / (n : ℝ)) *
    Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ))
  have hs_pos : 0 < s_val := by
    have : 0 < Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) := by linarith
    dsimp [s_val]; positivity
  let E_abs : Set Ω := {ω | 2 * √(σ_sq : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, |e i ω|}
  let E_net : (Fin n → ℝ) → Set Ω := fun u ↦
    {ω | (1 / 8 : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (u i - f_star (x i)) ^ 2) + s_val ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, e i ω * (u i - f_star (x i))}
  have hsub : {ω | ∃ f ∈ ℱ,
      (1 / 2 : ℝ) * sampleSqError x f f_star +
        (64 * (σ_sq : ℝ) + 4 * B * √(σ_sq : ℝ) + 4 * B ^ 2) *
          ((p : ℝ) / (n : ℝ)) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) <
        2 * (n : ℝ)⁻¹ * ∑ i : Fin n, e i ω * (f (x i) - f_star (x i))} ⊆
      E_abs ∪ ⋃ u ∈ S, E_net u := fun ω hω ↦ by
    by_cases habs : ω ∈ E_abs
    · exact Or.inl habs
    refine Or.inr ?_
    have habs_le : (n : ℝ)⁻¹ * ∑ i : Fin n, |e i ω| ≤ 2 * √(σ_sq : ℝ) := not_lt.mp habs
    obtain ⟨f, hf, hgt⟩ := hω
    obtain ⟨u, huS, hu_close⟩ := hS_cov f hf
    have herr_lin : (n : ℝ)⁻¹ * ∑ i : Fin n, e i ω * (f (x i) - u i) ≤
        2 * B * √(σ_sq : ℝ) * ((p : ℝ) / (n : ℝ)) := by
      have hsum_le : ∑ i : Fin n, e i ω * (f (x i) - u i) ≤ (τ : ℝ) * ∑ i : Fin n, |e i ω| := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans <| by
          rw [abs_mul, mul_comm (τ : ℝ)]
          exact mul_le_mul_of_nonneg_left (hu_close i) (abs_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
      have h2 := mul_le_mul_of_nonneg_left habs_le hτ_pos.le
      have h3 : (τ : ℝ) * (2 * √(σ_sq : ℝ)) = 2 * B * √(σ_sq : ℝ) * ((p : ℝ) / (n : ℝ)) := by
        rw [hτ_val]; ring
      linarith
    have hsq_u : (n : ℝ)⁻¹ * ∑ i : Fin n, (u i - f_star (x i)) ^ 2 ≤
        2 * sampleSqError x f f_star + 2 * (τ : ℝ) ^ 2 := by
      rw [sampleSqError_def]
      have hsum : ∑ i : Fin n, (u i - f_star (x i)) ^ 2 ≤
          2 * ∑ i : Fin n, (f (x i) - f_star (x i)) ^ 2 + (n : ℝ) * (2 * (τ : ℝ) ^ 2) := by
        rw [Finset.mul_sum, show (n : ℝ) * (2 * (τ : ℝ) ^ 2) =
            ∑ _i : Fin n, (2 * (τ : ℝ) ^ 2) by simp, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ by
          have hci : (f (x i) - u i) ^ 2 ≤ (τ : ℝ) ^ 2 := by
            have := hu_close i; nlinarith [sq_abs (f (x i) - u i), abs_nonneg (f (x i) - u i)]
          nlinarith [sq_nonneg ((f (x i) - f_star (x i)) + (f (x i) - u i))]
      have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
      rwa [mul_add, ← mul_assoc, mul_comm (n : ℝ)⁻¹ 2, mul_assoc,
        ← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul
    have hτ_sq_le : (τ : ℝ) ^ 2 ≤ B ^ 2 * ((p : ℝ) / (n : ℝ)) := by
      rw [hτ_val, show (B * (p : ℝ) / (n : ℝ)) ^ 2 = B ^ 2 * ((p : ℝ) / (n : ℝ)) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (by
        nlinarith [(div_le_one hn_pos).mpr (Nat.cast_le.mpr hpn), div_nonneg hp_pos.le hn_pos.le])
        (sq_nonneg B)
    have hsplit : ∑ i : Fin n, e i ω * (f (x i) - f_star (x i)) =
        ∑ i : Fin n, e i ω * (u i - f_star (x i)) + ∑ i : Fin n, e i ω * (f (x i) - u i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h1 := le_mul_of_one_le_right (by positivity : 0 ≤ 4 * B * √(σ_sq : ℝ) * ((p : ℝ) / n))
      hlog_ge
    have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ 4 * B ^ 2 * ((p : ℝ) / n)) hlog_ge
    refine mem_biUnion huS ?_
    change (1 / 8 : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (u i - f_star (x i)) ^ 2) + s_val ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, e i ω * (u i - f_star (x i))
    have hgt' : (1 / 2 : ℝ) * sampleSqError x f f_star + 4 * s_val +
        4 * B * √(σ_sq : ℝ) * ((p : ℝ) / (n : ℝ)) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) +
        4 * B ^ 2 * ((p : ℝ) / (n : ℝ)) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) <
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, e i ω * (u i - f_star (x i))) +
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, e i ω * (f (x i) - u i)) := by
      rw [hsplit] at hgt; dsimp [s_val]; linarith
    have hB20 : 0 ≤ B ^ 2 * ((p : ℝ) / (n : ℝ)) := by positivity
    linarith [hs_pos]
  -- Step 4: combine the union bound with the per-point net tail and absolute-mean tail bounds.
  have hcard_mul : (S.card : ℝ) * ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (4 * p) ≤
      ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p :=
    (mul_le_mul_of_nonneg_right hS_card_le (by positivity)).trans_eq <| by
      rw [show 4 * p = 3 * p + p by omega, pow_add, ← mul_assoc, ← mul_pow,
        show (Real.exp 1 * (n : ℝ) / (p : ℝ)) * ((p : ℝ) / (Real.exp 1 * (n : ℝ))) = 1 by
          field_simp [hp_pos.ne', hn_pos.ne', (Real.exp_pos 1).ne'], one_pow, one_mul]
  have hnet : ∑ u ∈ S, μ.real (E_net u) ≤
      (S.card : ℝ) * ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (4 * p) :=
    (Finset.sum_le_sum fun u _ ↦ measureReal_conditional_net_tail_le hp hpn hσ_pos
      (fun i ↦ u i - f_star (x i)) hind hsubG).trans_eq (by simp)
  have h_abs : μ.real E_abs ≤ ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p :=
    measureReal_mean_abs_gt_two_sqrt_le hp hpn hind hmeas hsubG
  have hmono := measureReal_mono (μ := μ) hsub
  have hunion := measureReal_union_le (μ := μ) E_abs (⋃ u ∈ S, E_net u)
  have hbiUnion := measureReal_biUnion_finset_le (μ := μ) S E_net
  linarith

private lemma measureReal_compProd_le_of_slice {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β)
    [IsMarkovKernel κ] {S : Set (α × β)} (hS : MeasurableSet S) {c : ℝ} (hc : 0 ≤ c)
    (hslice : ∀ x : α, (κ x).real (Prod.mk x ⁻¹' S) ≤ c) :
    (μ ⊗ₘ κ).real S ≤ c := by
  have henn : (μ ⊗ₘ κ) S ≤ ENNReal.ofReal c := by
    rw [Measure.compProd_apply hS]
    calc ∫⁻ x, κ x (Prod.mk x ⁻¹' S) ∂μ
        ≤ ∫⁻ _x, ENNReal.ofReal c ∂μ := lintegral_mono fun x ↦
          (ENNReal.ofReal_toReal (measure_ne_top (κ x) _)).symm.trans_le
            (ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hslice x))
      _ = ENNReal.ofReal c := by simp
  simpa [measureReal_def, ENNReal.toReal_ofReal hc] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top henn

private lemma popSqError_approxERM_algebraic_step {α : Type*} [MeasurableSpace α]
    (P : Measure α) {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) {B : ℝ} {σ_sq : ℝ≥0} {δ_opt : ℝ}
    {γ f_star f_hat : α → ℝ} {ℱ : Set (α → ℝ)} {x : Fin n → α} {e : Fin n → ℝ} {opt_inf : ℝ}
    (herm : IsApproxLeastSquaresERM ℱ x (fun i ↦ γ (x i) + e i) δ_opt f_hat)
    (hf_star : f_star ∈ ℱ) :
    let R : ℝ := ((p : ℝ) / (n : ℝ)) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ))
    let C1 : ℝ := 64 * (σ_sq : ℝ) + 4 * B * √(σ_sq : ℝ) + 4 * B ^ 2
    2 * (n : ℝ)⁻¹ * ∑ i : Fin n, e i * (f_hat (x i) - f_star (x i)) ≤
        (1 / 2 : ℝ) * sampleSqError x f_hat f_star + C1 * R →
      sampleSqError x f_star γ ≤ 2 * popSqError P f_star γ + 8 * B ^ 2 * R →
      popSqError P f_hat γ ≤ 2 * sampleSqError x f_hat γ + 2048 * B ^ 2 * R →
      popSqError P f_star γ ≤ opt_inf + B ^ 2 * R / 36 →
      popSqError P f_hat γ ≤
        36 * opt_inf + 4096 * ((σ_sq : ℝ) + B ^ 2) * ((p : ℝ) / (n : ℝ)) *
          Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) + 6 * δ_opt := by
  intro R C1 h1_emp h2_star h3_pop hf_star_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hp.trans hpn)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hR_nn : 0 ≤ R := by
    have : 0 ≤ Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) := by
      linarith [one_le_log_exp_one_mul_div hp hpn]
    dsimp [R]; positivity
  have hbasic := sampleSqError_le_of_isApproxLeastSquaresERM herm hf_star
  have htri : sampleSqError x f_hat f_star ≤
      (4 / 3 : ℝ) * sampleSqError x f_hat γ + 4 * sampleSqError x f_star γ := by
    simp only [sampleSqError_def]
    have hsum : ∑ i : Fin n, (f_hat (x i) - f_star (x i)) ^ 2 ≤
        (4 / 3 : ℝ) * ∑ i : Fin n, (f_hat (x i) - γ (x i)) ^ 2 +
          4 * ∑ i : Fin n, (f_star (x i) - γ (x i)) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        nlinarith [sq_nonneg ((f_hat (x i) - γ (x i)) + 3 * (f_star (x i) - γ (x i)))]
    linarith [mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)]
  have hAMGM : 4 * B * √(σ_sq : ℝ) ≤ 2 * (σ_sq : ℝ) + 2 * B ^ 2 := by
    have := Real.sq_sqrt (NNReal.coe_nonneg σ_sq); nlinarith [sq_nonneg (B - √(σ_sq : ℝ))]
  have hC1_bound : 6 * C1 + 144 * B ^ 2 + 2048 * B ^ 2 + B ^ 2 ≤
      4096 * ((σ_sq : ℝ) + B ^ 2) := by
    dsimp [C1]; linarith [NNReal.coe_nonneg σ_sq, sq_nonneg B]
  have hfinal_const : (6 * C1 + 144 * B ^ 2 + 2048 * B ^ 2 + B ^ 2) * R ≤
      4096 * ((σ_sq : ℝ) + B ^ 2) * ((p : ℝ) / (n : ℝ)) *
        Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) :=
    (mul_le_mul_of_nonneg_right hC1_bound hR_nn).trans_eq (by dsimp [R]; ring)
  linarith

end Helpers

/-! ### 2. Sub-Gaussian Bounded Least-Squares Oracle Inequalities -/

section SubgaussianOracle

/-- Jointly measurable parametric oracle event on `ζ × (Fin n → α) × (Fin n → ℝ)`
simultaneously controlling every approximate least-squares ERM over a family
`ℱ : ζ → Set (α → ℝ)` indexed by jointly measurable approximations `eval : ζ → β → α → ℝ` from a
countable nonempty parameter index `β`, with uniform high-probability slice guarantees for every
`z : ζ`. -/
theorem exists_measurableSet_parametric_popSqError_approxERM_le
    {ζ α β : Type*} [MeasurableSpace ζ] [MeasurableSpace α] [Countable β] [Nonempty β]
    (P : Measure α) [IsProbabilityMeasure P] {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {B : ℝ} (hB : 0 < B) {σ_sq : ℝ≥0} {δ_opt : ℝ} (_hδ : 0 ≤ δ_opt)
    {γ : α → ℝ} (hγ : Measurable γ) (hγB : ∀ a, |γ a| ≤ B)
    (ℱ : ζ → Set (α → ℝ)) (eval : ζ → β → α → ℝ)
    (heval_meas : ∀ b : β, Measurable (fun q : ζ × α ↦ eval q.1 b q.2))
    (hsub : ∀ z b, eval z b ∈ ℱ z)
    (hℱ_meas : ∀ z, ∀ f ∈ ℱ z, Measurable f)
    (hℱ_bdd : ∀ z, ∀ f ∈ ℱ z, ∀ a, |f a| ≤ B)
    (hpdim : ∀ z, HasPseudoDimLe (ℱ z) p)
    (hlim : ∀ z, ∀ f ∈ ℱ z, ∃ u : ℕ → β,
      ∀ a, Tendsto (fun k ↦ eval z (u k) a) atTop (𝓝 (f a)))
    (κ : Kernel (Fin n → α) (Fin n → ℝ)) [IsMarkovKernel κ]
    (hκ_ind : ∀ x, iIndepFun (fun i (e : Fin n → ℝ) ↦ e i) (κ x))
    (hκ_subG : ∀ x i, HasSubgaussianMGF (fun e : Fin n → ℝ ↦ e i) σ_sq (κ x)) :
    ∃ E : Set (ζ × (Fin n → α) × (Fin n → ℝ)),
      MeasurableSet E ∧
      (∀ z : ζ,
        1 - 10 * ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p ≤
          ((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ κ).real {xe | (z, xe) ∈ E}) ∧
      ∀ z : ζ, ∀ xe, (z, xe) ∈ E → ∀ f_hat : α → ℝ,
        IsApproxLeastSquaresERM (ℱ z) xe.1 (fun i ↦ γ (xe.1 i) + xe.2 i) δ_opt f_hat →
        popSqError P f_hat γ ≤
          36 * (⨅ f : ℱ z, popSqError P f.1 γ) +
            4096 * ((σ_sq : ℝ) + B ^ 2) * ((p : ℝ) / (n : ℝ)) *
              Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) + 6 * δ_opt := by
  classical
  -- Step 1: construct a measurable approximate-oracle partition `disjGood` of `ζ`.
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  let μ_joint : Measure ((Fin n → α) × (Fin n → ℝ)) := Pn ⊗ₘ κ
  have hlog_ge := one_le_log_exp_one_mul_div hp hpn
  let R : ℝ := ((p : ℝ) / (n : ℝ)) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ))
  have hR_pos : 0 < R := by
    have : 0 < Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) := by linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hp.trans hpn)
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    dsimp [R]; positivity
  let R_eps : ℝ := B ^ 2 * R / 36
  have hR_eps_pos : 0 < R_eps := by dsimp [R_eps]; positivity
  obtain ⟨e_β, he_β⟩ := exists_surjective_nat β
  have hpop_meas : ∀ b : β, Measurable (fun z : ζ ↦ popSqError P (eval z b) γ) := fun b ↦ by
    simp_rw [popSqError_def]
    exact (((heval_meas b).sub (hγ.comp measurable_snd)).pow_const 2)
      |>.stronglyMeasurable.integral_prod_right'.measurable
  let g : ℕ → ζ → ℝ := fun k z ↦ popSqError P (eval z (e_β k)) γ
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦ hpop_meas (e_β k)
  let good : ℕ → Set ζ := fun k ↦ ⋂ j : ℕ, {z | g k z < g j z + R_eps}
  have hgood_meas : ∀ k : ℕ, MeasurableSet (good k) := fun k ↦ MeasurableSet.iInter fun j ↦
    measurableSet_lt (hg_meas k) ((hg_meas j).add measurable_const)
  have hinf_eq : ∀ z : ζ, (⨅ k : ℕ, g k z) = ⨅ f : ℱ z, popSqError P f.1 γ := fun z ↦ by
    let b₀ : β := Classical.arbitrary β
    have : Nonempty (ℱ z) := ⟨⟨eval z b₀, hsub z b₀⟩⟩
    have hbd_nat : BddBelow (Set.range fun k : ℕ ↦ g k z) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact popSqError_nonneg P _ γ⟩
    have hbd_F : BddBelow (Set.range fun f : ℱ z ↦ popSqError P f.1 γ) :=
      ⟨0, by rintro _ ⟨f, rfl⟩; exact popSqError_nonneg P _ γ⟩
    refine le_antisymm (le_ciInf fun ⟨f, hf⟩ ↦ ?_)
      (le_ciInf fun k ↦ ciInf_le hbd_F ⟨eval z (e_β k), hsub z (e_β k)⟩)
    obtain ⟨u, hu_lim⟩ := hlim z f hf
    have ht := tendsto_popSqError_of_bdd P hγ hγB
      (fun m ↦ hℱ_meas z _ (hsub z (u m))) (fun m ↦ hℱ_bdd z _ (hsub z (u m))) hu_lim
    exact ge_of_tendsto ht <| Eventually.of_forall fun m ↦ by
      obtain ⟨k, hk⟩ := he_β (u m)
      simpa [g, hk] using ciInf_le hbd_nat k
  have hex_good : ∀ z : ζ, ∃ k : ℕ, z ∈ good k := fun z ↦ by
    have hbd_nat : BddBelow (Set.range fun k : ℕ ↦ g k z) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact popSqError_nonneg P _ γ⟩
    obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt
      (show (⨅ j : ℕ, g j z) < (⨅ j : ℕ, g j z) + R_eps by linarith)
    exact ⟨k, mem_iInter.mpr fun j ↦ hk.trans_le (add_le_add_left (ciInf_le hbd_nat j) R_eps)⟩
  let disjGood : ℕ → Set ζ := fun k ↦ good k ∩ ⋂ j < k, (good j)ᶜ
  have hdisj_meas : ∀ k : ℕ, MeasurableSet (disjGood k) := fun k ↦
    (hgood_meas k).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (hgood_meas j).compl)
  have hex_disj : ∀ z : ζ, ∃ k : ℕ, z ∈ disjGood k := fun z ↦
    ⟨Nat.find (hex_good z), Nat.find_spec (hex_good z),
      mem_iInter₂.mpr fun j hj ↦ Nat.find_min (hex_good z) hj⟩
  -- Step 2: define the jointly measurable bad events `B1`, `B2`, `B3` and good event `E`.
  let C1 : ℝ := 64 * (σ_sq : ℝ) + 4 * B * √(σ_sq : ℝ) + 4 * B ^ 2
  let evalCoord (b : β) (i : Fin n) (q : ζ × (Fin n → α) × (Fin n → ℝ)) : ℝ :=
    eval q.1 b (q.2.1 i)
  have hevalCoord_meas : ∀ b i, Measurable (evalCoord b i) := fun b i ↦
    (heval_meas b).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))
  let B1 : ℕ → Set (ζ × (Fin n → α) × (Fin n → ℝ)) := fun k ↦ ⋃ b : β,
    {q | (1 / 2 : ℝ) * sampleSqError q.2.1 (eval q.1 b) (eval q.1 (e_β k)) + C1 * R <
      2 * (n : ℝ)⁻¹ * ∑ i : Fin n, q.2.2 i * (eval q.1 b (q.2.1 i) - eval q.1 (e_β k) (q.2.1 i))}
  let B2 : ℕ → Set (ζ × (Fin n → α) × (Fin n → ℝ)) := fun k ↦
    {q | 2 * g k q.1 + 8 * B ^ 2 * R < sampleSqError q.2.1 (eval q.1 (e_β k)) γ}
  let B3 : Set (ζ × (Fin n → α) × (Fin n → ℝ)) := ⋃ b : β,
    {q | 2 * sampleSqError q.2.1 (eval q.1 b) γ + 2048 * B ^ 2 * R < popSqError P (eval q.1 b) γ}
  have hsq_eval_meas : ∀ b₁ b₂ : β, Measurable
      (fun q : ζ × (Fin n → α) × (Fin n → ℝ) ↦ sampleSqError q.2.1 (eval q.1 b₁) (eval q.1 b₂)) :=
    fun b₁ b₂ ↦ by
      simp_rw [sampleSqError_def]
      exact measurable_const.mul <| Finset.measurable_sum Finset.univ fun i _ ↦
        ((hevalCoord_meas b₁ i).sub (hevalCoord_meas b₂ i)).pow_const 2
  have hsq_gamma_meas : ∀ b : β, Measurable
      (fun q : ζ × (Fin n → α) × (Fin n → ℝ) ↦ sampleSqError q.2.1 (eval q.1 b) γ) := fun b ↦ by
    simp_rw [sampleSqError_def]
    exact measurable_const.mul <| Finset.measurable_sum Finset.univ fun i _ ↦
      ((hevalCoord_meas b i).sub
        (hγ.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))).pow_const 2
  have hB1_meas : ∀ k : ℕ, MeasurableSet (B1 k) := fun k ↦ MeasurableSet.iUnion fun b ↦
    measurableSet_lt (((hsq_eval_meas b (e_β k)).const_mul _).add measurable_const)
      (measurable_const.mul <| Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)).mul
          ((hevalCoord_meas b i).sub (hevalCoord_meas (e_β k) i)))
  have hB2_meas : ∀ k : ℕ, MeasurableSet (B2 k) := fun k ↦
    measurableSet_lt (((hg_meas k).comp measurable_fst).const_mul 2 |>.add measurable_const)
      (hsq_gamma_meas (e_β k))
  have hB3_meas : MeasurableSet B3 := MeasurableSet.iUnion fun b ↦
    measurableSet_lt (((hsq_gamma_meas b).const_mul 2).add measurable_const)
      ((hpop_meas b).comp measurable_fst)
  let E : Set (ζ × (Fin n → α) × (Fin n → ℝ)) :=
    ⋃ k : ℕ, (Prod.fst ⁻¹' disjGood k) ∩ (B1 k ∪ B2 k ∪ B3)ᶜ
  have hE_meas : MeasurableSet E := MeasurableSet.iUnion fun k ↦
    (measurable_fst (hdisj_meas k)).inter
      (((hB1_meas k).union (hB2_meas k)).union hB3_meas).compl
  refine ⟨E, hE_meas, fun z ↦ ?_, fun z xe hxe f_hat herm ↦ ?_⟩
  · -- Step 3: bound each `z`-slice failure probability via sub-Gaussian and ratio bounds.
    obtain ⟨k, hzk⟩ := hex_disj z
    let f_star : α → ℝ := eval z (e_β k)
    let S1 : Set ((Fin n → α) × (Fin n → ℝ)) := (fun xe ↦ (z, xe)) ⁻¹' B1 k
    let S2_x : Set (Fin n → α) :=
      {x | 2 * popSqError P f_star γ + 8 * B ^ 2 * R < sampleSqError x f_star γ}
    let S2 : Set ((Fin n → α) × (Fin n → ℝ)) := Prod.fst ⁻¹' S2_x
    let S3_x : Set (Fin n → α) := ⋃ b : β,
      {x | 2 * sampleSqError x (eval z b) γ + 2048 * B ^ 2 * R < popSqError P (eval z b) γ}
    let S3 : Set ((Fin n → α) × (Fin n → ℝ)) := Prod.fst ⁻¹' S3_x
    have hS1_meas : MeasurableSet S1 := (hB1_meas k).preimage measurable_prodMk_left
    have hS2x_meas : MeasurableSet S2_x :=
      measurableSet_lt measurable_const (measurable_sampleSqError (hℱ_meas z _ (hsub z _)) hγ)
    have hS3x_meas : MeasurableSet S3_x := MeasurableSet.iUnion fun b ↦ measurableSet_lt
      (((measurable_sampleSqError (hℱ_meas z _ (hsub z b)) hγ).const_mul 2).add measurable_const)
      measurable_const
    have hS1_prob : μ_joint.real S1 ≤ 2 * ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p :=
      measureReal_compProd_le_of_slice Pn κ hS1_meas (by positivity) fun x ↦ by
        have hsub1 : Prod.mk x ⁻¹' S1 ⊆ {e : Fin n → ℝ | ∃ f ∈ ℱ z,
            (1 / 2 : ℝ) * sampleSqError x f f_star + C1 * R <
              2 * (n : ℝ)⁻¹ * ∑ i : Fin n, e i * (f (x i) - f_star (x i))} := fun e he ↦ by
          obtain ⟨b, hlt⟩ := mem_iUnion.mp he; exact ⟨eval z b, hsub z b, hlt⟩
        exact (measureReal_mono hsub1).trans <| by
          simpa [C1, R, mul_assoc] using
            measureReal_conditional_sup_subgaussian_le hp hpn hB (hℱ_bdd z) (hpdim z) x f_star
              (hκ_ind x) (fun i ↦ measurable_pi_apply i) (hκ_subG x)
    have hS2_prob : μ_joint.real S2 ≤ ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p := by
      have hEq : μ_joint S2 = Pn S2_x := by
        rw [← Measure.fst_compProd Pn κ, Measure.fst_apply hS2x_meas]
      simpa [measureReal_def, hEq, S2_x, R, mul_assoc] using
        measureReal_sampleSqError_fixed_gt_le P hp hpn hB (hℱ_meas z _ (hsub z (e_β k))) hγ
          (hℱ_bdd z _ (hsub z (e_β k))) hγB
    have hS3_prob : μ_joint.real S3 ≤ 2 * ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p := by
      have hEq : μ_joint S3 = Pn S3_x := by
        rw [← Measure.fst_compProd Pn κ, Measure.fst_apply hS3x_meas]
      have hsep_z : HasCountablePointwiseDense (ℱ z) :=
        ⟨Set.range (eval z), by rintro _ ⟨b, rfl⟩; exact hsub z b, Set.countable_range (eval z),
          fun f hf ↦ let ⟨u, hu⟩ := hlim z f hf; ⟨fun m ↦ eval z (u m), fun m ↦ ⟨u m, rfl⟩, hu⟩⟩
      have hsub3 : S3_x ⊆ {x : Fin n → α | ∃ f ∈ ℱ z,
          2 * sampleSqError x f γ + 2048 * B ^ 2 * R < popSqError P f γ} := fun x hx ↦ by
        obtain ⟨b, hlt⟩ := mem_iUnion.mp hx; exact ⟨eval z b, hsub z b, hlt⟩
      rw [measureReal_def, hEq, ← measureReal_def]
      exact (measureReal_mono hsub3).trans <| by
        simpa [R, mul_assoc] using
          measureReal_popSqError_gt_two_mul_sampleSqError_add_le P hp hpn hB hγ hγB
            (hℱ_meas z) (hℱ_bdd z) (hpdim z) hsep_z
    have hslice_eq : (S1 ∪ S2 ∪ S3)ᶜ ⊆ {xe | (z, xe) ∈ E} := fun xe hxe ↦
      mem_iUnion.mpr ⟨k, hzk, fun hbad ↦ hxe <| by
        rcases hbad with (h1 | h2) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · obtain ⟨b, hb⟩ := mem_iUnion.mp h3
          exact Or.inr (mem_iUnion.mpr ⟨b, hb⟩)⟩
    have hbad : μ_joint.real (S1 ∪ S2 ∪ S3) ≤ 5 * ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p := by
      linarith [measureReal_union_le (μ := μ_joint) (S1 ∪ S2) S3,
        measureReal_union_le (μ := μ_joint) S1 S2]
    have hun : (1 : ℝ) ≤ μ_joint.real (S1 ∪ S2 ∪ S3)ᶜ + μ_joint.real (S1 ∪ S2 ∪ S3) :=
      (probReal_univ (μ := μ_joint)).symm.le.trans <|
        (measureReal_mono fun xe _ ↦ by
          by_cases h : xe ∈ S1 ∪ S2 ∪ S3 <;> [exact Or.inr h; exact Or.inl h]).trans
          (measureReal_union_le _ _)
    have hpow_nn : 0 ≤ ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p := by positivity
    exact (by linarith : 1 - 10 * ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p ≤
      μ_joint.real (S1 ∪ S2 ∪ S3)ᶜ).trans (measureReal_mono hslice_eq)
  · -- Step 4: pass from the countable dense subfamily to any approximate ERM and conclude.
    obtain ⟨k, hzk_mem, hnotbad⟩ := mem_iUnion.mp hxe
    have hnotB1 : (z, xe) ∉ B1 k := fun h ↦ hnotbad (Or.inl (Or.inl h))
    have hnotB2 : (z, xe) ∉ B2 k := fun h ↦ hnotbad (Or.inl (Or.inr h))
    have hnotB3 : (z, xe) ∉ B3 := fun h ↦ hnotbad (Or.inr h)
    let f_star : α → ℝ := eval z (e_β k)
    have hf_star_mem : f_star ∈ ℱ z := hsub z (e_β k)
    have hf_star_le : popSqError P f_star γ ≤
        (⨅ f : ℱ z, popSqError P f.1 γ) + B ^ 2 * R / 36 := by
      rw [← hinf_eq z]
      exact sub_le_iff_le_add.mp (le_ciInf fun j ↦
        sub_le_iff_le_add.mpr (le_of_lt (mem_iInter.mp hzk_mem.1 j)))
    obtain ⟨u, hu_lim⟩ := hlim z f_hat herm.mem
    have h_lim_sq : ∀ g : α → ℝ, Tendsto (fun m ↦ sampleSqError xe.1 (eval z (u m)) g) atTop
        (𝓝 (sampleSqError xe.1 f_hat g)) := fun g ↦ by
      simp_rw [sampleSqError_def]
      exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦
        ((hu_lim (xe.1 i)).sub_const _).pow 2)
    have h1_emp : 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, xe.2 i * (f_hat (xe.1 i) - f_star (xe.1 i)) ≤
        (1 / 2 : ℝ) * sampleSqError xe.1 f_hat f_star + C1 * R :=
      le_of_tendsto_of_tendsto
        (tendsto_const_nhds.mul <| tendsto_finsetSum Finset.univ fun i _ ↦
          tendsto_const_nhds.mul ((hu_lim (xe.1 i)).sub_const _))
        (((h_lim_sq f_star).const_mul _).add_const _)
        (Eventually.of_forall fun m ↦ by
          by_contra! hgt; exact hnotB1 (mem_iUnion.mpr ⟨u m, hgt⟩))
    have h2_star : sampleSqError xe.1 f_star γ ≤ 2 * popSqError P f_star γ + 8 * B ^ 2 * R :=
      not_lt.mp hnotB2
    have h3_pop : popSqError P f_hat γ ≤ 2 * sampleSqError xe.1 f_hat γ + 2048 * B ^ 2 * R :=
      le_of_tendsto_of_tendsto
        (tendsto_popSqError_of_bdd P hγ hγB
          (fun m ↦ hℱ_meas z _ (hsub z (u m))) (fun m ↦ hℱ_bdd z _ (hsub z (u m))) hu_lim)
        (((h_lim_sq γ).const_mul 2).add_const _)
        (Eventually.of_forall fun m ↦ by
          by_contra! hgt; exact hnotB3 (mem_iUnion.mpr ⟨u m, hgt⟩))
    exact popSqError_approxERM_algebraic_step P hp hpn herm hf_star_mem h1_emp h2_star h3_pop
      hf_star_le

/-- Measurable high-probability event on the sample-noise product space
`(Fin n → α) × (Fin n → ℝ)` controlling **every** approximate least-squares ERM simultaneously
without any measurability assumption on the estimator selector. -/
theorem exists_measurableSet_popSqError_approxERM_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {B : ℝ} (hB : 0 < B) {σ_sq : ℝ≥0} {δ_opt : ℝ} (_hδ : 0 ≤ δ_opt)
    {γ : α → ℝ} (hγ : Measurable γ) (hγB : ∀ a, |γ a| ≤ B)
    {ℱ : Set (α → ℝ)} (hℱ_ne : ℱ.Nonempty) (hℱ_meas : ∀ f ∈ ℱ, Measurable f)
    (hℱ_bdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) (hpdim : HasPseudoDimLe ℱ p)
    (hsep : HasCountablePointwiseDense ℱ)
    (κ : Kernel (Fin n → α) (Fin n → ℝ)) [IsMarkovKernel κ]
    (hκ_ind : ∀ x, iIndepFun (fun i (e : Fin n → ℝ) ↦ e i) (κ x))
    (hκ_subG : ∀ x i, HasSubgaussianMGF (fun e : Fin n → ℝ ↦ e i) σ_sq (κ x)) :
    ∃ E : Set ((Fin n → α) × (Fin n → ℝ)),
      MeasurableSet E ∧
      1 - 10 * ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p ≤
        ((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ κ).real E ∧
      ∀ xe ∈ E, ∀ f_hat : α → ℝ,
        IsApproxLeastSquaresERM ℱ xe.1 (fun i ↦ γ (xe.1 i) + xe.2 i) δ_opt f_hat →
        popSqError P f_hat γ ≤
          36 * (⨅ f : ℱ, popSqError P f.1 γ) +
            4096 * ((σ_sq : ℝ) + B ^ 2) * ((p : ℝ) / (n : ℝ)) *
              Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) + 6 * δ_opt := by
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_lim⟩ := hsep
  obtain ⟨f₀, hf₀⟩ := hℱ_ne
  obtain ⟨u₀, hu₀, _⟩ := hℱ₀_lim f₀ hf₀
  have : Countable ℱ₀ := hℱ₀_cnt.to_subtype
  have : Nonempty ℱ₀ := ⟨⟨u₀ 0, hu₀ 0⟩⟩
  obtain ⟨E, hE_meas, hE_prob, hE_imp⟩ :=
    exists_measurableSet_parametric_popSqError_approxERM_le (ζ := Unit) (β := ℱ₀) P hp hpn hB
      _hδ hγ hγB (fun _ ↦ ℱ) (fun _ b ↦ b.1)
      (fun b ↦ (hℱ_meas b.1 (hℱ₀_sub b.2)).comp measurable_snd)
      (fun _ b ↦ hℱ₀_sub b.2) (fun _ ↦ hℱ_meas) (fun _ ↦ hℱ_bdd) (fun _ ↦ hpdim)
      (fun _ f hf ↦ let ⟨u, hu, hlim⟩ := hℱ₀_lim f hf; ⟨fun k ↦ ⟨u k, hu k⟩, hlim⟩)
      κ hκ_ind hκ_subG
  exact ⟨{xe | ((), xe) ∈ E}, hE_meas.preimage measurable_prodMk_left, hE_prob (),
    fun xe hxe f_hat herm ↦ hE_imp () xe hxe f_hat herm⟩

/-- High-probability sub-Gaussian bounded least-squares oracle inequality directly on the
canonical sample-noise product space `(Measure.pi fun _ : Fin n ↦ P) ⊗ₘ κ`, holding simultaneously
for all approximate least-squares ERMs. -/
theorem measureReal_forall_approxERM_popSqError_le_ge {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {B : ℝ} (hB : 0 < B) {σ_sq : ℝ≥0} {δ_opt : ℝ} (hδ : 0 ≤ δ_opt)
    {γ : α → ℝ} (hγ : Measurable γ) (hγB : ∀ a, |γ a| ≤ B)
    {ℱ : Set (α → ℝ)} (hℱ_ne : ℱ.Nonempty) (hℱ_meas : ∀ f ∈ ℱ, Measurable f)
    (hℱ_bdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) (hpdim : HasPseudoDimLe ℱ p)
    (hsep : HasCountablePointwiseDense ℱ)
    (κ : Kernel (Fin n → α) (Fin n → ℝ)) [IsMarkovKernel κ]
    (hκ_ind : ∀ x, iIndepFun (fun i (e : Fin n → ℝ) ↦ e i) (κ x))
    (hκ_subG : ∀ x i, HasSubgaussianMGF (fun e : Fin n → ℝ ↦ e i) σ_sq (κ x)) :
    1 - 10 * ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p ≤
      ((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ κ).real
        {xe : (Fin n → α) × (Fin n → ℝ) | ∀ f_hat : α → ℝ,
          IsApproxLeastSquaresERM ℱ xe.1 (fun i ↦ γ (xe.1 i) + xe.2 i) δ_opt f_hat →
          popSqError P f_hat γ ≤
            36 * (⨅ f : ℱ, popSqError P f.1 γ) +
              4096 * ((σ_sq : ℝ) + B ^ 2) * ((p : ℝ) / (n : ℝ)) *
                Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) + 6 * δ_opt} := by
  obtain ⟨E, _, hE_prob, hE_sub⟩ :=
    exists_measurableSet_popSqError_approxERM_le P hp hpn hB hδ hγ hγB hℱ_ne hℱ_meas hℱ_bdd
      hpdim hsep κ hκ_ind hκ_subG
  exact hE_prob.trans (measureReal_mono hE_sub)

/-- **Sub-Gaussian bounded least-squares oracle inequality** on an arbitrary probability space
`(Ω, μ)` for any random design-noise pair `(X, ε)` with law `(Measure.pi fun _ : Fin n ↦ P) ⊗ₘ κ`
and any estimator `f_hat : Ω → α → ℝ` (no measurability assumption required on `f_hat`) satisfying
`IsApproxLeastSquaresERM` pointwise. -/
theorem measureReal_popSqError_approxERM_le_ge {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (P : Measure α)
    [IsProbabilityMeasure P] {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) {B : ℝ} (hB : 0 < B)
    {σ_sq : ℝ≥0} {δ_opt : ℝ} (hδ : 0 ≤ δ_opt) {γ : α → ℝ} (hγ : Measurable γ)
    (hγB : ∀ a, |γ a| ≤ B) {ℱ : Set (α → ℝ)} (hℱ_ne : ℱ.Nonempty)
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) (hℱ_bdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    (hpdim : HasPseudoDimLe ℱ p) (hsep : HasCountablePointwiseDense ℱ)
    (κ : Kernel (Fin n → α) (Fin n → ℝ)) [IsMarkovKernel κ]
    (hκ_ind : ∀ x, iIndepFun (fun i (e : Fin n → ℝ) ↦ e i) (κ x))
    (hκ_subG : ∀ x i, HasSubgaussianMGF (fun e : Fin n → ℝ ↦ e i) σ_sq (κ x))
    {X : Ω → Fin n → α} {ε : Ω → Fin n → ℝ}
    (hlaw : HasLaw (fun ω ↦ (X ω, ε ω)) ((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ κ) μ)
    {f_hat : Ω → α → ℝ}
    (herm : ∀ ω, IsApproxLeastSquaresERM ℱ (X ω) (fun i ↦ γ (X ω i) + ε ω i) δ_opt (f_hat ω)) :
    1 - 10 * ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p ≤
      μ.real {ω | popSqError P (f_hat ω) γ ≤
        36 * (⨅ f : ℱ, popSqError P f.1 γ) +
          4096 * ((σ_sq : ℝ) + B ^ 2) * ((p : ℝ) / (n : ℝ)) *
            Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) + 6 * δ_opt} := by
  obtain ⟨E, hE_meas, hE_prob, hE_imp⟩ :=
    exists_measurableSet_popSqError_approxERM_le P hp hpn hB hδ hγ hγB hℱ_ne hℱ_meas hℱ_bdd
      hpdim hsep κ hκ_ind hκ_subG
  exact hE_prob.trans <| (hlaw.measureReal_eq hE_meas).symm.trans_le <|
    measureReal_mono fun ω hω ↦ hE_imp (X ω, ε ω) hω (f_hat ω) (herm ω)

/-- Variant of `measureReal_popSqError_approxERM_le_ge` allowing `p = 0` (`p ≤ n`, `1 ≤ n`), where
the `p = 0` case holds trivially since `1 - 10 * 1 ≤ 0 ≤ μ.real _`. -/
theorem measureReal_popSqError_approxERM_le_ge_of_le {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (P : Measure α)
    [IsProbabilityMeasure P] {n p : ℕ} (_hn : 1 ≤ n) (hpn : p ≤ n) {B : ℝ} (hB : 0 < B)
    {σ_sq : ℝ≥0} {δ_opt : ℝ} (hδ : 0 ≤ δ_opt) {γ : α → ℝ} (hγ : Measurable γ)
    (hγB : ∀ a, |γ a| ≤ B) {ℱ : Set (α → ℝ)} (hℱ_ne : ℱ.Nonempty)
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) (hℱ_bdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    (hpdim : HasPseudoDimLe ℱ p) (hsep : HasCountablePointwiseDense ℱ)
    (κ : Kernel (Fin n → α) (Fin n → ℝ)) [IsMarkovKernel κ]
    (hκ_ind : ∀ x, iIndepFun (fun i (e : Fin n → ℝ) ↦ e i) (κ x))
    (hκ_subG : ∀ x i, HasSubgaussianMGF (fun e : Fin n → ℝ ↦ e i) σ_sq (κ x))
    {X : Ω → Fin n → α} {ε : Ω → Fin n → ℝ}
    (hlaw : HasLaw (fun ω ↦ (X ω, ε ω)) ((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ κ) μ)
    {f_hat : Ω → α → ℝ}
    (herm : ∀ ω, IsApproxLeastSquaresERM ℱ (X ω) (fun i ↦ γ (X ω i) + ε ω i) δ_opt (f_hat ω)) :
    1 - 10 * ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p ≤
      μ.real {ω | popSqError P (f_hat ω) γ ≤
        36 * (⨅ f : ℱ, popSqError P f.1 γ) +
          4096 * ((σ_sq : ℝ) + B ^ 2) * ((p : ℝ) / (n : ℝ)) *
            Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) + 6 * δ_opt} := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [Nat.cast_zero, pow_zero, mul_one]; exact le_trans (by norm_num) measureReal_nonneg
  · exact measureReal_popSqError_approxERM_le_ge P hp hpn hB hδ hγ hγB hℱ_ne hℱ_meas hℱ_bdd
      hpdim hsep κ hκ_ind hκ_subG hlaw herm

end SubgaussianOracle

/-! ### 3. `[Nontrivial]` Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Shifted identity class $\{x \mapsto x - c : c \in \mathbb{R}\}$ on $\mathbb{R}$. -/
def shiftIdRealClass : Set (ℝ → ℝ) := Set.range fun c : ℝ ↦ fun x : ℝ ↦ x - c

/-- Definitional expansion of `shiftIdRealClass`. -/
lemma shiftIdRealClass_def :
    shiftIdRealClass = Set.range fun c : ℝ ↦ fun x : ℝ ↦ x - c := by rfl

/-- Membership characterization for `shiftIdRealClass`. -/
@[simp, grind =] theorem mem_shiftIdRealClass_iff {f : ℝ → ℝ} :
    f ∈ shiftIdRealClass ↔ ∃ c : ℝ, (fun x : ℝ ↦ x - c) = f := by exact Iff.rfl

/-- `shiftIdRealClass` has pseudo-dimension at most $1$. -/
theorem hasPseudoDimLe_shiftIdRealClass_one : HasPseudoDimLe shiftIdRealClass 1 := by
  refine hasPseudoDimLe_iff.mpr fun x y hshat ↦ ?_
  have haux {i j : Fin 2} (hij : i ≠ j) (hle : x j - y j ≤ x i - y i) : False := by
    obtain ⟨_, ⟨c, rfl⟩, hiff⟩ := hshat (fun l ↦ decide (l = j))
    have hi : ¬ y i < x i - c := by simpa [hij] using (hiff i).not
    have hj : y j < x j - c := (hiff j).mpr (by simp)
    linarith
  exact (le_total (x 1 - y 1) (x 0 - y 0)).elim (haux (by decide)) (haux (by decide))

/-- Sharpness of monotonicity in `hasPseudoDimLe_comp_mono`: composing `shiftIdRealClass`
(pseudo-dimension $1$) with the non-monotone continuous function `abs` produces a class that
pseudo-shatters two points and thus fails `HasPseudoDimLe _ 1`. -/
theorem not_hasPseudoDimLe_abs_comp_shiftIdRealClass_one :
    ¬ HasPseudoDimLe ((fun f a ↦ |f a|) '' shiftIdRealClass) 1 := by
  intro hpdim
  refine hasPseudoDimLe_iff.mp hpdim (![(0 : ℝ), 2]) (![(1 : ℝ), 1]) fun γ ↦ ?_
  cases h0 : γ 0 <;> cases h1 : γ 1
  · exact ⟨_, ⟨fun a ↦ a - 1, ⟨1, rfl⟩, rfl⟩, fun i ↦ by fin_cases i <;> norm_num [h0, h1]⟩
  · exact ⟨_, ⟨fun a ↦ a - 0, ⟨0, rfl⟩, rfl⟩, fun i ↦ by fin_cases i <;> norm_num [h0, h1]⟩
  · exact ⟨_, ⟨fun a ↦ a - 2, ⟨2, rfl⟩, rfl⟩, fun i ↦ by fin_cases i <;> norm_num [h0, h1]⟩
  · exact ⟨_, ⟨fun a ↦ a - 10, ⟨10, rfl⟩, rfl⟩, fun i ↦ by fin_cases i <;> norm_num [h0, h1]⟩

/-- Sharpness of `hasPseudoDimLe_indexedHeads`: two constant heads indexed by `Bool` have exact
pseudo-dimension $2 = 1 + 1$. -/
theorem pseudoDim_indexedHeads_bool_constRealClass :
    pseudoDim {f : Bool × ℝ → ℝ | ∃ h : Bool → ℝ → ℝ, (∀ k, h k ∈ constRealClass) ∧
      ∀ a, f a = h a.1 a.2} = 2 := by
  let ℋ : Set (Bool × ℝ → ℝ) := {f | ∃ h : Bool → ℝ → ℝ, (∀ k, h k ∈ constRealClass) ∧
    ∀ a, f a = h a.1 a.2}
  have hle : HasPseudoDimLe ℋ 2 := by
    have h := hasPseudoDimLe_indexedHeads (α := Bool × ℝ) Prod.fst Prod.snd
      (fun _ ↦ constRealClass) (fun _ ↦ 1) (fun _ ↦ hasPseudoDimLe_constRealClass_one)
    rwa [show (∑ _k : Bool, (1 : ℕ)) = 2 by decide] at h
  have hshat : PseudoShatters ℋ (![(false, (0 : ℝ)), (true, 0)]) (![(0 : ℝ), 0]) := fun γ ↦ by
    let h : Bool → ℝ → ℝ := fun b _ ↦
      if b = false then (if γ 0 = true then 1 else 0) else (if γ 1 = true then 1 else 0)
    refine ⟨fun a ↦ h a.1 a.2, ⟨h, fun b ↦ by cases b <;> exact ⟨_, rfl⟩, fun _ ↦ rfl⟩,
      fun i ↦ ?_⟩
    fin_cases i
    · cases h0 : γ 0 <;> simp [h, h0]
    · cases h1 : γ 1 <;> simp [h, h1]
  exact le_antisymm (pseudoDim_le_iff_hasPseudoDimLe.mpr hle)
    (le_pseudoDim_of_pseudoShatters hshat)

/-- Non-vacuity and sharpness witness on the `[Nontrivial]` domain `ℝ`: a clipped constant class
satisfies every hypothesis of `measureReal_popSqError_approxERM_le_ge` with a positive
high-probability lower bound `1 - 10 / (e * 10) > 0`, alongside sharpness of monotonicity and
multi-head pseudo-dimension additivity. -/
theorem exists_nontrivial_subgaussianLeastSquares_witness :
    Nontrivial ℝ ∧
    HasPseudoDimLe shiftIdRealClass 1 ∧
    ¬ HasPseudoDimLe ((fun f a ↦ |f a|) '' shiftIdRealClass) 1 ∧
    pseudoDim {f : Bool × ℝ → ℝ | ∃ h : Bool → ℝ → ℝ, (∀ k, h k ∈ constRealClass) ∧
      ∀ a, f a = h a.1 a.2} = 2 ∧
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (ℱ : Set (ℝ → ℝ)) (γ : ℝ → ℝ)
      (κ : Kernel (Fin 10 → ℝ) (Fin 10 → ℝ)) (_ : IsMarkovKernel κ)
      (f_hat : ((Fin 10 → ℝ) × (Fin 10 → ℝ)) → ℝ → ℝ),
      0 < 1 - 10 * ((1 : ℝ) / (Real.exp 1 * (10 : ℝ))) ^ 1 ∧
      1 - 10 * ((1 : ℝ) / (Real.exp 1 * (10 : ℝ))) ^ 1 ≤
        ((Measure.pi fun _ : Fin 10 ↦ P) ⊗ₘ κ).real
          {ω | popSqError P (f_hat ω) γ ≤
            36 * (⨅ f : ℱ, popSqError P f.1 γ) +
              4096 * (((0 : ℝ≥0) : ℝ) + (1 : ℝ) ^ 2) * ((1 : ℝ) / (10 : ℝ)) *
                Real.log (Real.exp 1 * (10 : ℝ) / (1 : ℝ)) + 6 * (0 : ℝ)} := by
  -- Step 1: instantiate `P = δ₀`, the clipped constant class `ℱ`, zero noise `κ`, and clipped mean.
  let P : Measure ℝ := Measure.dirac 0
  let ℱ : Set (ℝ → ℝ) := (fun f a ↦ max (-(1 : ℝ)) (min 1 (f a))) '' constRealClass
  let γ : ℝ → ℝ := fun _ ↦ 0
  let ν : Measure (Fin 10 → ℝ) := Measure.pi fun _ : Fin 10 ↦ Measure.dirac (0 : ℝ)
  let κ : Kernel (Fin 10 → ℝ) (Fin 10 → ℝ) := Kernel.const _ ν
  let f_hat : ((Fin 10 → ℝ) × (Fin 10 → ℝ)) → ℝ → ℝ := fun ω _ ↦
    max (-(1 : ℝ)) (min 1 ((10 : ℝ)⁻¹ * ∑ i : Fin 10, ω.2 i))
  have hℱ_ne : ℱ.Nonempty := ⟨γ, ⟨Function.const ℝ 0, ⟨0, rfl⟩, by ext a; simp [γ]⟩⟩
  have hℱ_meas : ∀ f ∈ ℱ, Measurable f := by rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩; fun_prop
  have hℱ_bdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ 1 := by
    rintro _ ⟨f, _, rfl⟩ a
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hpdim : HasPseudoDimLe ℱ 1 := hasPseudoDimLe_comp_clip hasPseudoDimLe_constRealClass_one 1
  have hsep : HasCountablePointwiseDense ℱ := by
    have hconst_sep : HasCountablePointwiseDense constRealClass := by
      rw [show constRealClass = (fun c _ ↦ c) '' (Set.univ : Set ℝ) by
        ext f; simp [constRealClass_def, Function.const_def]]
      exact hasCountablePointwiseDense_image_of_continuous Set.univ _ (fun _ ↦ continuous_id)
    exact hconst_sep.comp_clip 1
  -- Step 2: verify noise independence, `0`-sub-Gaussianity, and exact ERM optimality of `f_hat`.
  have hκ_ind : ∀ x, iIndepFun (fun i (e : Fin 10 → ℝ) ↦ e i) (κ x) := fun _ ↦
    iIndepFun_pi (μ := fun _ : Fin 10 ↦ Measure.dirac (0 : ℝ)) (fun _ ↦ aemeasurable_id)
  have hκ_subG : ∀ x i, HasSubgaussianMGF (fun e : Fin 10 → ℝ ↦ e i) 0 (κ x) := fun _ i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin 10 ↦ Measure.dirac (0 : ℝ)) i
    have hzero : ∫ e, e i ∂ν = 0 := by
      have h1 := integral_map (μ := ν) (φ := fun e : Fin 10 → ℝ ↦ e i)
        (measurable_pi_apply i).aemeasurable (f := id) measurable_id.aestronglyMeasurable
      rw [hmp.map_eq] at h1; simpa using h1.symm
    simpa [κ] using hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := ν) (a := 0) (b := 0)
      (X := fun e : Fin 10 → ℝ ↦ e i) (measurable_pi_apply i).aemeasurable
      (hmp.quasiMeasurePreserving.ae (by simp)) hzero
  have herm : ∀ ω : (Fin 10 → ℝ) × (Fin 10 → ℝ),
      IsApproxLeastSquaresERM ℱ ω.1 (fun i ↦ γ (ω.1 i) + ω.2 i) 0 (f_hat ω) := fun ω ↦ by
    let m : ℝ := (10 : ℝ)⁻¹ * ∑ i : Fin 10, ω.2 i
    let c₀ : ℝ := max (-(1 : ℝ)) (min 1 m)
    refine isApproxLeastSquaresERM_iff.mpr ⟨⟨Function.const ℝ m, ⟨m, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    let d : ℝ := max (-(1 : ℝ)) (min 1 c)
    have hd_bdd : -1 ≤ d ∧ d ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hc₀_le : (c₀ - m) ^ 2 ≤ (d - m) ^ 2 := by
      dsimp [c₀]
      rcases le_total m (-1) with hm1 | hm1
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; nlinarith [hd_bdd.1]
      · rcases le_total m 1 with hm2 | hm2
        · rw [min_eq_right hm2, max_eq_right hm1]; nlinarith [sq_nonneg (d - m)]
        · rw [min_eq_left hm2, max_eq_right (by norm_num)]; nlinarith [hd_bdd.2]
    have hsum_m : ∑ i : Fin 10, (ω.2 i - m) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp [m]; ring
    have hexp : ∀ r : ℝ, ∑ i : Fin 10, (ω.2 i - r) ^ 2 =
        (∑ i : Fin 10, (ω.2 i - m) ^ 2) + 10 * (r - m) ^ 2 := fun r ↦ by
      simp_rw [show ∀ i : Fin 10, (ω.2 i - r) ^ 2 =
          (ω.2 i - m) ^ 2 - 2 * (r - m) * (ω.2 i - m) + (r - m) ^ 2 from fun _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_m,
        mul_zero, sub_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast; ring
    simp only [empiricalSqLoss_def, γ, zero_add, add_zero, f_hat, Function.const_apply]
    change (10 : ℝ)⁻¹ * ∑ i : Fin 10, (ω.2 i - c₀) ^ 2 ≤
      (10 : ℝ)⁻¹ * ∑ i : Fin 10, (ω.2 i - d) ^ 2
    rw [hexp c₀, hexp d]; nlinarith
  -- Step 3: confirm positivity of the probability lower bound and apply the oracle inequality.
  have hprob_pos : 0 < 1 - 10 * ((1 : ℝ) / (Real.exp 1 * (10 : ℝ))) ^ 1 := by
    rw [show 10 * ((1 : ℝ) / (Real.exp 1 * (10 : ℝ))) ^ 1 = (Real.exp 1)⁻¹ by
      field_simp [(Real.exp_pos 1).ne'], sub_pos, inv_lt_one_iff₀]
    exact Or.inr (by linarith [two_le_exp_one])
  have hbound := measureReal_popSqError_approxERM_le_ge (α := ℝ)
    (Ω := (Fin 10 → ℝ) × (Fin 10 → ℝ)) (μ := (Measure.pi fun _ : Fin 10 ↦ P) ⊗ₘ κ)
    P (n := 10) (p := 1) (by decide) (by decide) (B := 1) zero_lt_one (σ_sq := 0) (δ_opt := 0)
    le_rfl (γ := γ) measurable_const (fun _ ↦ by simp [γ]) hℱ_ne hℱ_meas hℱ_bdd hpdim hsep
    κ hκ_ind hκ_subG (X := Prod.fst) (ε := Prod.snd) HasLaw.id herm
  exact ⟨inferInstance, hasPseudoDimLe_shiftIdRealClass_one,
    not_hasPseudoDimLe_abs_comp_shiftIdRealClass_one,
    pseudoDim_indexedHeads_bool_constRealClass,
    P, inferInstance, ℱ, γ, κ, inferInstance, f_hat, hprob_pos, by simpa using hbound⟩

end Witnesses

end ProbabilityTheory
