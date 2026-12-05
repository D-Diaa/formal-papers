module

public import PaperLib.Probability.Filtering.BoltzmannGibbs
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Bounded-Oscillation Empirical $L^p$ Moments and Exact Error-Function Exponential Moments

Non-asymptotic $L^p$ moment and shifted absolute exponential-moment concentration for independent
bounded-oscillation observables and sub-Gaussian random variables:

- **Definitions & APIs**: `ProbabilityTheory.seqEmpiricalFunctional`, `ProbabilityTheory.seqOscRMS`,
  and `ProbabilityTheory.hoeffdingMomentConst`.
- **Analytic identities**: Gaussian-Gamma moment integral, error-function Gaussian tail, shifted
  Gaussian integral, and exact Gamma power-series identity on $\mathbb{R}$.
- **Sub-Gaussian & empirical bounds**: two-sided tail, zero-scale vanishing, $L^p$ and `eLpNorm`
  bounds ($p > 0$), shifted error-function and $\sqrt{2\pi}$ exponential moment bounds
  ($\varepsilon \ge 0$), `Measure.pi μ` and single-measure $N$-sample corollaries, sum tail splits,
  and symmetric Rademacher non-vacuity and negative-tilt sharpness witnesses on `Bool`.

## Main declarations

- `seqEmpiricalFunctional`, `seqOscRMS`, `hoeffdingMomentConst` (in `ProbabilityTheory`).
- `two_mul_mul_integral_rpow_exp_neg_two_div_sq_Ioi`, `integral_exp_neg_sq_Ioi_eq_erfc`,
  `two_mul_integral_exp_sub_two_mul_sq_Ioi`, `one_add_tsum_hoeffding_gamma_series_eq`,
  `one_add_erf_exp_le_mul_exp`, `erf_exp_bound_le_sqrt_two_pi`.
- `HasSubgaussianMGF.measureReal_abs_ge_le_two_mul_exp`,
  `HasSubgaussianMGF.rpow_integral_abs_rpow_le_hoeffdingMomentConst`,
  `HasSubgaussianMGF.eLpNorm_le_hoeffdingMomentConst`,
  `HasSubgaussianMGF.integral_exp_mul_abs_le_one_add_erf`,
  `HasSubgaussianMGF.integral_exp_mul_abs_le_erf`,
  `HasSubgaussianMGF.integral_exp_mul_abs_le_sqrt_two_pi`.
- `hasSubgaussianMGF_seqEmpiricalFunctional`, `hasSubgaussianMGF_seqEmpiricalFunctional_pi`,
  `rpow_integral_abs_seqEmpiricalFunctional_rpow_le`, `eLpNorm_seqEmpiricalFunctional_le`,
  `integral_exp_mul_abs_seqEmpiricalFunctional_le_erf`,
  `rpow_integral_abs_empiricalAverage_sub_integral_rpow_le`,
  `integral_exp_mul_abs_empiricalAverage_sub_integral_le_erf`,
  `measureReal_add_ge_le_add_half`, `measureReal_abs_add_ge_le_add_half`,
  `exists_nontrivial_seqEmpiricalFunctional_witness`,
  `rademacherHalfObs_exp_neg_one_gt_erf_bound`,
  `rademacherHalfObs_exp_neg_one_gt_sqrt_two_pi_bound`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped NNReal ENNReal BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Sequential Empirical Functional, Oscillation RMS, and Hoeffding Moment Constant -/

section Definitions

section SeqDefs
variable {Ω : Type*} {N : ℕ} {E : Fin N → Type*} [∀ k, MeasurableSpace (E k)]
/-- The $N^{-1/2}$-normalized sequential centered empirical functional
$m_N(\mu, X, h)(\omega) = N^{-1/2} \sum_{k : \mathrm{Fin}\,N}
(h_k(X_k(\omega)) - \int h_k\,d\mu_k)$; returns $0$ for $N = 0$. -/
def seqEmpiricalFunctional (μ : ∀ k, Measure (E k)) (X : ∀ k, Ω → E k)
    (h : ∀ k, E k → ℝ) (ω : Ω) : ℝ :=
  (1 / Real.sqrt N) * ∑ k : Fin N, (h k (X k ω) - ∫ x, h k x ∂(μ k))

/-- Definitional unfolding of `ProbabilityTheory.seqEmpiricalFunctional`. -/
lemma seqEmpiricalFunctional_def (μ : ∀ k, Measure (E k)) (X : ∀ k, Ω → E k) (h : ∀ k, E k → ℝ) :
    seqEmpiricalFunctional μ X h =
      fun ω ↦ (1 / Real.sqrt N) * ∑ k : Fin N, (h k (X k ω) - ∫ x, h k x ∂(μ k)) := rfl

/-- Evaluation of `ProbabilityTheory.seqEmpiricalFunctional` at $\omega$. -/
@[simp, grind =] lemma seqEmpiricalFunctional_apply (μ : ∀ k, Measure (E k)) (X : ∀ k, Ω → E k)
    (h : ∀ k, E k → ℝ) (ω : Ω) : seqEmpiricalFunctional μ X h ω =
      (1 / Real.sqrt N) * ∑ k : Fin N, (h k (X k ω) - ∫ x, h k x ∂(μ k)) := rfl

/-- Expression of `ProbabilityTheory.seqEmpiricalFunctional` via `ProbabilityTheory.measureEval`. -/
lemma seqEmpiricalFunctional_eq_measureEval (μ : ∀ k, Measure (E k)) (X : ∀ k, Ω → E k)
    (h : ∀ k, E k → ℝ) (ω : Ω) : seqEmpiricalFunctional μ X h ω =
      (1 / Real.sqrt N) * ∑ k : Fin N, (h k (X k ω) - measureEval (μ k) (h k)) := rfl
end SeqDefs

/-- When $N = 0$, `ProbabilityTheory.seqEmpiricalFunctional` vanishes identically. -/
lemma seqEmpiricalFunctional_zero {Ω : Type*} {E : Fin 0 → Type*}
    [∀ k, MeasurableSpace (E k)] (μ : ∀ k, Measure (E k)) (X : ∀ k, Ω → E k)
    (h : ∀ k, E k → ℝ) (ω : Ω) : seqEmpiricalFunctional μ X h ω = 0 := by
  simp [seqEmpiricalFunctional_apply]

/-- Relation between the centered empirical average and `ProbabilityTheory.seqEmpiricalFunctional`
for $N \ge 1$ observations in a common measurable space $E$. -/
lemma empiricalAverage_sub_integral_eq_inv_sqrt_mul {Ω E : Type*} [MeasurableSpace E]
    {N : ℕ} (hN : 1 ≤ N) (μ : Measure E) (X : Fin N → Ω → E) (h : E → ℝ) (ω : Ω) :
    (N : ℝ)⁻¹ * ∑ k : Fin N, h (X k ω) - ∫ x, h x ∂μ =
      (Real.sqrt N)⁻¹ * seqEmpiricalFunctional (fun _ ↦ μ) X (fun _ ↦ h) ω := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : (Real.sqrt N)⁻¹ * (1 / Real.sqrt N) = (N : ℝ)⁻¹ := by
    rw [one_div, ← mul_inv, Real.mul_self_sqrt hNpos.le]
  rw [seqEmpiricalFunctional_apply, ← mul_assoc, hsq, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ hNpos.ne', one_mul]

section OscDefs
variable {N : ℕ} {E : Fin N → Type*}
/-- The oscillation root-mean-square scale
$\sigma_N(h) = \sqrt{N^{-1} \sum_{k : \mathrm{Fin}\,N} \mathrm{osc}(h_k)^2}$ ($0$ when $N = 0$). -/
def seqOscRMS (h : ∀ k : Fin N, E k → ℝ) : ℝ :=
  Real.sqrt ((N : ℝ)⁻¹ * ∑ k : Fin N, osc (h k) ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.seqOscRMS`. -/
lemma seqOscRMS_def (h : ∀ k : Fin N, E k → ℝ) :
    seqOscRMS h = Real.sqrt ((N : ℝ)⁻¹ * ∑ k : Fin N, osc (h k) ^ 2) := rfl

/-- Nonnegativity of `ProbabilityTheory.seqOscRMS`. -/
lemma seqOscRMS_nonneg (h : ∀ k : Fin N, E k → ℝ) : 0 ≤ seqOscRMS h := Real.sqrt_nonneg _

/-- Squaring `ProbabilityTheory.seqOscRMS` recovers the mean-square oscillation. -/
lemma seqOscRMS_sq (h : ∀ k : Fin N, E k → ℝ) :
    seqOscRMS h ^ 2 = (N : ℝ)⁻¹ * ∑ k : Fin N, osc (h k) ^ 2 :=
  Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- If every coordinate observable has oscillation at most $C \ge 0$, then `seqOscRMS h ≤ C`. -/
lemma seqOscRMS_le_of_forall_osc_le {h : ∀ k : Fin N, E k → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ k, osc (h k) ≤ C) : seqOscRMS h ≤ C := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa [seqOscRMS_def] using hC
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hC)
    calc (N : ℝ)⁻¹ * ∑ k : Fin N, osc (h k) ^ 2
        ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, C ^ 2 := by gcongr with k; exacts [osc_nonneg (h k), hle k]
      _ = C ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hNne, one_mul]

/-- If every coordinate observable satisfies `ProbabilityTheory.MemOscOne`, `seqOscRMS h ≤ 1`. -/
lemma seqOscRMS_le_one_of_memOscOne [∀ k, MeasurableSpace (E k)] {h : ∀ k : Fin N, E k → ℝ}
    (hh : ∀ k, MemOscOne (h k)) : seqOscRMS h ≤ 1 :=
  seqOscRMS_le_of_forall_osc_le zero_le_one fun k ↦ (hh k).2

/-- For $N \ge 1$, `seqOscRMS h = 0` iff every coordinate observable has vanishing oscillation. -/
lemma seqOscRMS_eq_zero_iff (hN : 1 ≤ N) (h : ∀ k : Fin N, E k → ℝ) :
    seqOscRMS h = 0 ↔ ∀ k, osc (h k) = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [seqOscRMS_def, Real.sqrt_eq_zero (mul_nonneg (inv_nonneg.mpr hNpos.le)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), mul_eq_zero, inv_eq_zero,
    or_iff_right hNpos.ne', Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff]
end OscDefs

/-- When $N = 0$, `ProbabilityTheory.seqOscRMS` equals $0$. -/
@[simp] lemma seqOscRMS_zero {E : Fin 0 → Type*} (h : ∀ k : Fin 0, E k → ℝ) :
    seqOscRMS h = 0 := by simp [seqOscRMS_def]

/-- For $N \ge 1$ copies of a single observable $h_0$, `seqOscRMS` equals `osc h₀`. -/
lemma seqOscRMS_const_obs {N : ℕ} (hN : 1 ≤ N) {E : Type*} (h₀ : E → ℝ) :
    seqOscRMS (fun _ : Fin N ↦ h₀) = osc h₀ := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [seqOscRMS_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hNne, one_mul, Real.sqrt_sq (osc_nonneg h₀)]

/-- The Hoeffding moment constant $c(p)$: $1$ for $p \le 1$ and $2^{-p / 2} p \Gamma(p / 2)$ for
$p > 1$. -/
def hoeffdingMomentConst (p : ℝ) : ℝ :=
  if p ≤ 1 then 1 else 2 ^ (-p / 2) * p * Real.Gamma (p / 2)

/-- Definitional unfolding of `ProbabilityTheory.hoeffdingMomentConst`. -/
lemma hoeffdingMomentConst_def (p : ℝ) :
    hoeffdingMomentConst p = if p ≤ 1 then 1 else 2 ^ (-p / 2) * p * Real.Gamma (p / 2) := rfl

/-- Evaluation of `ProbabilityTheory.hoeffdingMomentConst` for $p \le 1$. -/
lemma hoeffdingMomentConst_of_le_one {p : ℝ} (hp : p ≤ 1) : hoeffdingMomentConst p = 1 := by
  simp only [hoeffdingMomentConst_def, hp, ↓reduceIte]

/-- Evaluation of `ProbabilityTheory.hoeffdingMomentConst` for $p > 1$. -/
lemma hoeffdingMomentConst_of_one_lt {p : ℝ} (hp : 1 < p) :
    hoeffdingMomentConst p = 2 ^ (-p / 2) * p * Real.Gamma (p / 2) := by
  simp only [hoeffdingMomentConst_def, not_le.mpr hp, ↓reduceIte]

/-- At $p = 1$, `hoeffdingMomentConst 1 = 1`. -/
@[simp, grind =] lemma hoeffdingMomentConst_one : hoeffdingMomentConst 1 = 1 :=
  hoeffdingMomentConst_of_le_one le_rfl

/-- At $p = 2$, `hoeffdingMomentConst 2 = 1`. -/
@[simp, grind =] lemma hoeffdingMomentConst_two : hoeffdingMomentConst 2 = 1 := by
  rw [hoeffdingMomentConst_of_one_lt one_lt_two]; norm_num

/-- At $p = 4$, `hoeffdingMomentConst 4 = 1`. -/
@[simp, grind =] lemma hoeffdingMomentConst_four : hoeffdingMomentConst 4 = 1 := by
  rw [hoeffdingMomentConst_of_one_lt (by norm_num : (1 : ℝ) < 4),
    show (4 / 2 : ℝ) = ((1 : ℕ) + 1 : ℝ) by norm_num, Real.Gamma_nat_eq_factorial,
    show (-(4 : ℝ) / 2) = (-(2 : ℕ) : ℝ) by norm_num, Real.rpow_neg two_pos.le, Real.rpow_natCast]
  norm_num

/-- Positivity of `ProbabilityTheory.hoeffdingMomentConst` for every $p \in \mathbb{R}$. -/
lemma hoeffdingMomentConst_pos (p : ℝ) : 0 < hoeffdingMomentConst p := by
  by_cases hp : p ≤ 1
  · rw [hoeffdingMomentConst_of_le_one hp]; exact zero_lt_one
  · push Not at hp; rw [hoeffdingMomentConst_of_one_lt hp]
    have : 0 < Real.Gamma (p / 2) := Real.Gamma_pos_of_pos (half_pos (zero_lt_one.trans hp))
    positivity

/-- Nonnegativity of `ProbabilityTheory.hoeffdingMomentConst` for every $p \in \mathbb{R}$. -/
lemma hoeffdingMomentConst_nonneg (p : ℝ) : 0 ≤ hoeffdingMomentConst p :=
  (hoeffdingMomentConst_pos p).le

/-- Closed form of `hoeffdingMomentConst` at positive even integers: $c(2 m) = m! / 2^{m - 1}$. -/
lemma hoeffdingMomentConst_two_mul_nat {m : ℕ} (hm : 1 ≤ m) :
    hoeffdingMomentConst (2 * (m : ℝ)) = (Nat.factorial m : ℝ) / (2 : ℝ) ^ (m - 1) := by
  have hm1 : (1 : ℝ) < 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
  rw [hoeffdingMomentConst_of_one_lt hm1, show (2 * (m : ℝ)) / 2 = (m : ℝ) by ring,
    show -(2 * (m : ℝ)) / 2 = -(m : ℝ) by ring, Real.rpow_neg two_pos.le, Real.rpow_natCast]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one, Nat.cast_succ, Real.Gamma_nat_eq_factorial, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, pow_succ]; field_simp

/-- For every $p \ge 1$, `hoeffdingMomentConst p ≤ 2 ^ (-p / 2) * p * Real.Gamma (p / 2)`. -/
lemma hoeffdingMomentConst_le_gamma_formula {p : ℝ} (hp : 1 ≤ p) :
    hoeffdingMomentConst p ≤ 2 ^ (-p / 2) * p * Real.Gamma (p / 2) := by
  rcases eq_or_lt_of_le hp with rfl | hlt
  · rw [hoeffdingMomentConst_one, Real.Gamma_one_half_eq, mul_one,
      show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow,
      inv_mul_eq_div, one_le_div (Real.sqrt_pos.mpr two_pos)]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  · exact le_of_eq (hoeffdingMomentConst_of_one_lt hlt)
end Definitions

/-! ### 2. Gaussian Moment Integral, Error-Function Half-Line Integral, and Gamma Series -/

section AnalyticIdentities
private lemma integral_comp_add_right_Ioi (f : ℝ → ℝ) (a d : ℝ) :
    ∫ x in Ioi a, f (x + d) = ∫ x in Ioi (a + d), f x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have hrew : (Ioi a).indicator (fun x ↦ f (x + d)) =
      fun x ↦ (Ioi (a + d)).indicator f (x + d) := by
    ext x; simp only [Set.indicator, mem_Ioi]; split_ifs <;> first | rfl | linarith
  rw [hrew]; exact MeasureTheory.integral_add_right_eq_self _ d

private lemma hasSum_two_mul_exp_series (c r : ℝ) :
    HasSum (fun n : ℕ ↦ 2 * c * ((c * r) ^ n / (Nat.factorial n : ℝ)) * Real.exp (-2 * r ^ 2))
      (2 * c * Real.exp (c * r - 2 * r ^ 2)) := by
  have hexp : HasSum (fun n : ℕ ↦ (c * r) ^ n / (Nat.factorial n : ℝ)) (Real.exp (c * r)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (c * r)
  convert (hexp.mul_left (2 * c)).mul_right (Real.exp (-2 * r ^ 2)) using 1
  rw [show c * r - 2 * r ^ 2 = c * r + (-2 * r ^ 2) by ring, Real.exp_add]; ring

private lemma sqrt_eight_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le]

/-- Gaussian moment integral over $(0, \infty)$: for every $p > 0$ and $\sigma > 0$,
$2 p \int_0^\infty r^{p - 1} \exp(-2 r^2 / \sigma^2)\,dr = 2^{-p/2} p \Gamma(p / 2) \sigma^p$. -/
theorem two_mul_mul_integral_rpow_exp_neg_two_div_sq_Ioi {p σ : ℝ} (hp : 0 < p) (hσ : 0 < σ) :
    2 * p * ∫ r in Ioi (0 : ℝ), r ^ (p - 1) * Real.exp (-2 * r ^ 2 / σ ^ 2) =
      2 ^ (-p / 2) * p * Real.Gamma (p / 2) * σ ^ p := by
  have hrew : (fun r : ℝ ↦ r ^ (p - 1) * Real.exp (-2 * r ^ 2 / σ ^ 2)) =
      fun r : ℝ ↦ r ^ (p - 1) * Real.exp (-(2 / σ ^ 2) * r ^ (2 : ℝ)) := by
    ext r; congr 2; rw [Real.rpow_two]; ring
  rw [hrew, integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith : (-1 : ℝ) < p - 1)
    (by positivity : 0 < 2 / σ ^ 2), sub_add_cancel, Real.div_rpow two_pos.le (sq_nonneg σ),
    ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le,
    show ((2 : ℕ) : ℝ) * (-p / 2) = -p by norm_num; ring, Real.rpow_neg hσ.le, div_inv_eq_mul]
  ring

/-- Tail of the standard Gaussian integral via `TauCeti.Real.erf`: for every $a \in \mathbb{R}$,
$\int_a^\infty e^{-u^2}\,du = \frac{\sqrt{\pi}}{2}(1 - \mathrm{erf}(a))$. -/
theorem integral_exp_neg_sq_Ioi_eq_erfc (a : ℝ) :
    ∫ u in Ioi a, Real.exp (-u ^ 2) = (Real.sqrt Real.pi / 2) * (1 - TauCeti.Real.erf a) := by
  have hint : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hgauss : ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  have herf : ∫ u in (0 : ℝ)..a, Real.exp (-u ^ 2) =
      (Real.sqrt Real.pi / 2) * TauCeti.Real.erf a := by
    have hne : Real.sqrt Real.pi ≠ 0 := by positivity
    rw [TauCeti.Real.erf_def]; field_simp
  have hsplit : ∫ u in Ioi a, Real.exp (-u ^ 2) =
      (∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2)) - ∫ u in (0 : ℝ)..a, Real.exp (-u ^ 2) := by
    rcases le_total a 0 with ha | ha <;>
      rw [(Set.Ioc_union_Ioi_eq_Ioi ha).symm,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          hint.integrableOn hint.integrableOn, ← intervalIntegral.integral_of_le ha]
    · rw [intervalIntegral.integral_symm 0 a]; ring
    · ring
  rw [hsplit, hgauss, herf]; ring

/-- Integrability of $r \mapsto e^{x r - 2 r^2}$ on $(0, \infty)$ for every $x \in \mathbb{R}$. -/
lemma integrableOn_exp_sub_two_mul_sq_Ioi (x : ℝ) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (x * r - 2 * r ^ 2)) (Ioi (0 : ℝ)) volume :=
  (((integrable_exp_neg_mul_sq two_pos).comp_sub_right (x / 4)).const_mul
    (Real.exp (x ^ 2 / 8))).integrableOn.congr_fun
    (fun r _ ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring) measurableSet_Ioi

/-- Exact error-function evaluation of the shifted half-line Gaussian integral ($x \in \mathbb{R}$):
$2 x \int_0^\infty e^{x r - 2 r^2}\,dr = \sqrt{\pi / 2}\, x (1 + \mathrm{erf}(x / \sqrt{8}))
e^{x^2 / 8}$. -/
theorem two_mul_integral_exp_sub_two_mul_sq_Ioi (x : ℝ) :
    2 * x * ∫ r in Ioi (0 : ℝ), Real.exp (x * r - 2 * r ^ 2) =
      Real.sqrt (Real.pi / 2) * x * (1 + TauCeti.Real.erf (x / Real.sqrt 8)) *
        Real.exp (x ^ 2 / 8) := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
  have hcomp : ∀ r : ℝ, Real.exp (x * r - 2 * r ^ 2) =
      Real.exp (x ^ 2 / 8) * Real.exp (-(Real.sqrt 2 * r + -(x / Real.sqrt 8)) ^ 2) := fun r ↦ by
    rw [← Real.exp_add]; congr 1; rw [sqrt_eight_eq]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have h4 : Real.sqrt 2 ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]; norm_num
    field_simp; ring_nf; rw [h2, h4]; ring
  simp_rw [hcomp, integral_const_mul]
  have hmul := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ Real.exp (-(u + -(x / Real.sqrt 8)) ^ 2)) 0 hsqrt2_pos
  rw [mul_zero, smul_eq_mul] at hmul
  rw [hmul, integral_comp_add_right_Ioi (fun u : ℝ ↦ Real.exp (-u ^ 2)) 0 (-(x / Real.sqrt 8)),
    zero_add, integral_exp_neg_sq_Ioi_eq_erfc, TauCeti.Real.erf_neg, sub_neg_eq_add,
    Real.sqrt_div Real.pi_pos.le]; field_simp

private lemma hasSum_hoeffding_gamma_series (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) *
        (2 ^ (-(n + 1 : ℝ) / 2) * ((n + 1 : ℝ)) * Real.Gamma (((n + 1 : ℝ)) / 2)))
      (Real.sqrt (Real.pi / 2) * x * (1 + TauCeti.Real.erf (x / Real.sqrt 8)) *
        Real.exp (x ^ 2 / 8)) := by
  let F : ℕ → ℝ → ℝ := fun n r ↦
    2 * x * ((x * r) ^ n / (Nat.factorial n : ℝ)) * Real.exp (-2 * r ^ 2)
  have htsum_ne_top : ∑' n : ℕ, ∫⁻ r in Ioi (0 : ℝ), ‖F n r‖ₑ ≠ ⊤ := by
    rw [← lintegral_tsum fun n ↦ ((by fun_prop : Continuous (F n)).measurable.eNorm).aemeasurable]
    have hpoint : ∀ r ∈ Ioi (0 : ℝ),
        ∑' n : ℕ, ‖F n r‖ₑ = ENNReal.ofReal (2 * |x| * Real.exp (|x| * r - 2 * r ^ 2)) := by
      intro r hr
      have hFn : ∀ n, ‖F n r‖ =
          2 * |x| * ((|x| * r) ^ n / (Nat.factorial n : ℝ)) * Real.exp (-2 * r ^ 2) := fun n ↦ by
        have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
        simp only [F, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hfac,
          abs_of_pos (Real.exp_pos _), abs_of_pos (two_pos : (0 : ℝ) < 2),
          abs_of_nonneg (le_of_lt hr)]
      simp_rw [← ofReal_norm, hFn]
      have hsum := hasSum_two_mul_exp_series |x| r
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by have := le_of_lt hr; positivity)
        hsum.summable, hsum.tsum_eq]
    rw [setLIntegral_congr_fun measurableSet_Ioi hpoint, setLIntegral_congr_fun measurableSet_Ioi
      fun _ _ ↦ (Real.eNorm_eq_ofReal (by positivity)).symm]
    exact ((integrableOn_exp_sub_two_mul_sq_Ioi |x|).const_mul (2 * |x|)).hasFiniteIntegral.ne
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioi (0 : ℝ)) volume := fun n ↦
    ⟨(by fun_prop : Continuous (F n)).aestronglyMeasurable,
      lt_of_le_of_lt (le_tsum (f := fun m : ℕ ↦ ∫⁻ r in Ioi (0 : ℝ), ‖F m r‖ₑ) n)
        (lt_top_iff_ne_top.mpr htsum_ne_top)⟩
  have hF_sum : Summable fun n : ℕ ↦ ∫ r in Ioi (0 : ℝ), ‖F n r‖ :=
    (ENNReal.summable_toReal htsum_ne_top).congr fun n ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int n),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hhas := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hpoint_sum : ∫ r in Ioi (0 : ℝ), ∑' n : ℕ, F n r =
      Real.sqrt (Real.pi / 2) * x * (1 + TauCeti.Real.erf (x / Real.sqrt 8)) *
        Real.exp (x ^ 2 / 8) := by
    rw [← two_mul_integral_exp_sub_two_mul_sq_Ioi x, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ (hasSum_two_mul_exp_series x r).tsum_eq
  rw [hpoint_sum] at hhas; refine hhas.congr_fun fun n ↦ ?_
  have hG := two_mul_mul_integral_rpow_exp_neg_two_div_sq_Ioi (by positivity : (0 : ℝ) < n + 1)
    one_pos
  simp only [one_pow, div_one, Real.one_rpow, mul_one] at hG
  have hpow : 2 * ((n + 1 : ℝ)) * ∫ r in Ioi (0 : ℝ), r ^ n * Real.exp (-2 * r ^ 2) =
      2 ^ (-(n + 1 : ℝ) / 2) * ((n + 1 : ℝ)) * Real.Gamma (((n + 1 : ℝ)) / 2) := by
    rw [← hG]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
      rw [show ((n + 1 : ℝ) - 1) = (n : ℝ) by ring, Real.rpow_natCast]
  have hpull : F n = fun r : ℝ ↦
      (2 * x ^ (n + 1) / (Nat.factorial n : ℝ)) * (r ^ n * Real.exp (-2 * r ^ 2)) := by
    ext r; simp only [F]; rw [mul_pow, pow_succ]; ring
  rw [hpull, integral_const_mul, ← hpow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- Summability of the Hoeffding Gamma power series for every $x \in \mathbb{R}$. -/
theorem summable_hoeffding_gamma_series (x : ℝ) :
    Summable fun n : ℕ ↦ x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) *
      (2 ^ (-(n + 1 : ℝ) / 2) * ((n + 1 : ℝ)) * Real.Gamma (((n + 1 : ℝ)) / 2)) :=
  (hasSum_hoeffding_gamma_series x).summable

/-- Exact Gamma power-series identity for every $x \in \mathbb{R}$:
$1 + \sum_{n = 0}^\infty \frac{x^{n + 1}}{(n + 1)!} 2^{-(n + 1) / 2} (n + 1)
\Gamma((n + 1) / 2) = 1 + \sqrt{\pi / 2}\, x (1 + \mathrm{erf}(x / \sqrt{8})) e^{x^2 / 8}$. -/
theorem one_add_tsum_hoeffding_gamma_series_eq (x : ℝ) :
    1 + ∑' n : ℕ, x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) *
        (2 ^ (-(n + 1 : ℝ) / 2) * ((n + 1 : ℝ)) * Real.Gamma (((n + 1 : ℝ)) / 2)) =
      1 + Real.sqrt (Real.pi / 2) * x * (1 + TauCeti.Real.erf (x / Real.sqrt 8)) *
        Real.exp (x ^ 2 / 8) := by
  rw [(hasSum_hoeffding_gamma_series x).tsum_eq]

/-- Elementary envelope moving the leading $1$ inside $e^{x^2 / 8}$ for all $x \in \mathbb{R}$. -/
theorem one_add_erf_exp_le_mul_exp (x : ℝ) :
    1 + Real.sqrt (Real.pi / 2) * x * (1 + TauCeti.Real.erf (x / Real.sqrt 8)) *
        Real.exp (x ^ 2 / 8) ≤
      (1 + Real.sqrt (Real.pi / 2) * x * (1 + TauCeti.Real.erf (x / Real.sqrt 8))) *
        Real.exp (x ^ 2 / 8) := by
  linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ x ^ 2 / 8)]

/-- Elementary $\sqrt{2\pi}$ upper envelope for the error-function factor ($x \ge 0$). -/
theorem erf_exp_bound_le_sqrt_two_pi {x : ℝ} (hx : 0 ≤ x) :
    (1 + Real.sqrt (Real.pi / 2) * x * (1 + TauCeti.Real.erf (x / Real.sqrt 8))) *
        Real.exp (x ^ 2 / 8) ≤
      (1 + Real.sqrt (2 * Real.pi) * x) * Real.exp (x ^ 2 / 8) := by
  have herf : 1 + TauCeti.Real.erf (x / Real.sqrt 8) ≤ 2 := by
    linarith [TauCeti.Real.erf_le_one (x / Real.sqrt 8)]
  have hsqrt : Real.sqrt (Real.pi / 2) * 2 = Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul two_pos.le]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; nlinarith [h2]
  have : Real.sqrt (Real.pi / 2) * x * (1 + TauCeti.Real.erf (x / Real.sqrt 8)) ≤
      Real.sqrt (2 * Real.pi) * x :=
    (mul_le_mul_of_nonneg_left herf (by positivity)).trans_eq (by rw [mul_right_comm, hsqrt])
  gcongr
end AnalyticIdentities

/-! ### 3. Sub-Gaussian $L^p$ Moment and Shifted Error-Function Exponential Moment Bounds -/

section SubGaussianMoments
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Two-sided tail bound for any sub-Gaussian random variable:
$P(|Z| \ge r) \le 2 \exp(-r^2 / (2 c))$ for every $r \ge 0$. -/
theorem HasSubgaussianMGF.measureReal_abs_ge_le_two_mul_exp {Z : Ω → ℝ} {c : ℝ≥0}
    (hZ : HasSubgaussianMGF Z c P) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ |Z ω|} ≤ 2 * Real.exp (-r ^ 2 / (2 * (c : ℝ))) := by
  calc P.real {ω | r ≤ |Z ω|}
      ≤ P.real {ω | r ≤ Z ω} + P.real {ω | r ≤ -Z ω} := TauCeti.measureReal_le_abs_le_add
    _ ≤ Real.exp (-r ^ 2 / (2 * (c : ℝ))) + Real.exp (-r ^ 2 / (2 * (c : ℝ))) :=
        add_le_add (hZ.measure_ge_le hr) (hZ.neg.measure_ge_le hr)
    _ = 2 * Real.exp (-r ^ 2 / (2 * (c : ℝ))) := by ring

/-- Two-sided Gaussian tail bound with oscillation scale $\sigma > 0$ (variance proxy $\sigma^2/4$):
$P(|Z| \ge r) \le 2 \exp(-2 r^2 / \sigma^2)$ for every $r \ge 0$. -/
theorem HasSubgaussianMGF.measureReal_abs_ge_le_two_mul_exp_of_scale {Z : Ω → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hZ : HasSubgaussianMGF Z (Real.toNNReal (σ ^ 2 / 4)) P) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ |Z ω|} ≤ 2 * Real.exp (-2 * r ^ 2 / σ ^ 2) := by
  have h := hZ.measureReal_abs_ge_le_two_mul_exp hr
  rw [Real.coe_toNNReal _ (by positivity)] at h
  refine h.trans_eq ?_; congr 2; have hσne : σ ≠ 0 := hσ.ne'; field_simp; ring

private lemma HasSubgaussianMGF.ae_eq_zero_of_scale_zero {Z : Ω → ℝ}
    (hZ : HasSubgaussianMGF Z (Real.toNNReal ((0 : ℝ) ^ 2 / 4)) P) : Z =ᵐ[P] 0 := by
  rw [show Real.toNNReal ((0 : ℝ) ^ 2 / 4) = 0 by simp] at hZ
  exact hZ.ae_eq_zero_of_hasSubgaussianMGF_zero

private lemma HasSubgaussianMGF.measure_abs_ge_le_ofReal [IsProbabilityMeasure P] {Z : Ω → ℝ}
    {σ : ℝ} (hσ : 0 < σ) (hZ : HasSubgaussianMGF Z (Real.toNNReal (σ ^ 2 / 4)) P)
    {r : ℝ} (hr : 0 ≤ r) :
    P {ω | r ≤ |Z ω|} ≤ ENNReal.ofReal (2 * Real.exp (-2 * r ^ 2 / σ ^ 2)) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal (hZ.measureReal_abs_ge_le_two_mul_exp_of_scale hσ hr)

private lemma eLpNorm_ofReal_eq_ofReal_rpow {Z : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hZ : AEStronglyMeasurable Z P) (hint : Integrable (fun ω ↦ |Z ω| ^ p) P) :
    eLpNorm Z (ENNReal.ofReal p) P = ENNReal.ofReal ((∫ ω, |Z ω| ^ p ∂P) ^ (1 / p)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    hZ, ENNReal.toReal_ofReal hp.le]
  have hEq : ∫⁻ ω, ‖Z ω‖ₑ ^ p ∂P = ENNReal.ofReal (∫ ω, |Z ω| ^ p ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all P fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    exact lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [hEq, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (by positivity)]

/-- Raw $L^p$ moment bound for a sub-Gaussian variable with variance proxy $\sigma^2 / 4$:
for $p > 0$ and $\sigma \ge 0$, $|Z|^p \in L^1(P)$ and
$\int |Z|^p\,dP \le 2^{-p/2} p \Gamma(p / 2) \sigma^p$. -/
theorem HasSubgaussianMGF.integrable_abs_rpow_and_integral_le [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hZ : HasSubgaussianMGF Z (Real.toNNReal (σ ^ 2 / 4)) P) {p : ℝ} (hp : 0 < p) :
    Integrable (fun ω ↦ |Z ω| ^ p) P ∧
      ∫ ω, |Z ω| ^ p ∂P ≤ 2 ^ (-p / 2) * p * Real.Gamma (p / 2) * σ ^ p := by
  rcases eq_or_lt_of_le hσ with rfl | hσpos
  · have hae : (fun ω ↦ |Z ω| ^ p) =ᵐ[P] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hZ.ae_eq_zero_of_scale_zero] with ω hω using by
        simp [hω, Real.zero_rpow hp.ne']
    exact ⟨(integrable_zero Ω ℝ P).congr hae.symm, by
      rw [integral_congr_ae hae, integral_zero, Real.zero_rpow hp.ne', mul_zero]⟩
  · have hmeas_abs : AEMeasurable (fun ω ↦ |Z ω|) P :=
      continuous_abs.measurable.comp_aemeasurable hZ.aemeasurable
    have hmeas_pow : AEStronglyMeasurable (fun ω ↦ |Z ω| ^ p) P :=
      (hmeas_abs.pow_const p).aestronglyMeasurable
    have hgamma_eq := two_mul_mul_integral_rpow_exp_neg_two_div_sq_Ioi hp hσpos
    have hGpos : 0 < 2 ^ (-p / 2) * p * Real.Gamma (p / 2) * σ ^ p := by
      have : 0 < Real.Gamma (p / 2) := Real.Gamma_pos_of_pos (half_pos hp); positivity
    have hint_rhs : IntegrableOn (fun r : ℝ ↦ r ^ (p - 1) * Real.exp (-2 * r ^ 2 / σ ^ 2))
        (Ioi (0 : ℝ)) volume := by
      by_contra hnot; rw [integral_undef hnot, mul_zero] at hgamma_eq; linarith
    have hlint_le : ∫⁻ ω, ENNReal.ofReal (|Z ω| ^ p) ∂P ≤
        ENNReal.ofReal (2 ^ (-p / 2) * p * Real.Gamma (p / 2) * σ ^ p) := by
      rw [lintegral_rpow_eq_lintegral_meas_le_mul P (ae_of_all P fun _ ↦ abs_nonneg _) hmeas_abs hp]
      calc ENNReal.ofReal p * ∫⁻ r in Ioi (0 : ℝ), P {ω | r ≤ |Z ω|} * ENNReal.ofReal (r ^ (p - 1))
          ≤ ENNReal.ofReal p * ∫⁻ r in Ioi (0 : ℝ),
              ENNReal.ofReal (2 * (r ^ (p - 1) * Real.exp (-2 * r ^ 2 / σ ^ 2))) := by
            refine mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioi fun r hr ↦
              (mul_le_mul_left (hZ.measure_abs_ge_le_ofReal hσpos (le_of_lt hr)) _).trans_eq ?_)
              zero_le
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ = ENNReal.ofReal (2 ^ (-p / 2) * p * Real.Gamma (p / 2) * σ ^ p) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hint_rhs.const_mul 2)
              (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
                  exact mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _)
                    (Real.exp_nonneg _))), integral_const_mul, ← ENNReal.ofReal_mul hp.le]
            congr 1; linarith [hgamma_eq]
    have hfin : ∫⁻ ω, ‖|Z ω| ^ p‖ₑ ∂P ≤
        ENNReal.ofReal (2 ^ (-p / 2) * p * Real.Gamma (p / 2) * σ ^ p) := by
      simpa [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) p)] using hlint_le
    refine ⟨⟨hmeas_pow, hfin.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      hmeas_pow]
    exact ENNReal.toReal_le_of_le_ofReal hGpos.le hlint_le

/-- Raw $L^p$ moment bound for a sub-Gaussian random variable with variance proxy $\sigma^2 / 4$. -/
theorem HasSubgaussianMGF.integral_abs_rpow_le [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hZ : HasSubgaussianMGF Z (Real.toNNReal (σ ^ 2 / 4)) P) {p : ℝ} (hp : 0 < p) :
    ∫ ω, |Z ω| ^ p ∂P ≤ 2 ^ (-p / 2) * p * Real.Gamma (p / 2) * σ ^ p :=
  (hZ.integrable_abs_rpow_and_integral_le hσ hp).2

/-- Normalized $L^p$ moment bound with `hoeffdingMomentConst` for every $p > 0$ and $\sigma \ge 0$:
$(\int |Z|^p\,dP)^{1 / p} \le c(p)^{1 / p} \sigma$. -/
theorem HasSubgaussianMGF.rpow_integral_abs_rpow_le_hoeffdingMomentConst [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hZ : HasSubgaussianMGF Z (Real.toNNReal (σ ^ 2 / 4)) P) {p : ℝ} (hp : 0 < p) :
    (∫ ω, |Z ω| ^ p ∂P) ^ (1 / p) ≤ hoeffdingMomentConst p ^ (1 / p) * σ := by
  by_cases hp1 : p ≤ 1
  · rw [hoeffdingMomentConst_of_le_one hp1, Real.one_rpow, one_mul]
    have h2 := hZ.integrable_abs_rpow_and_integral_le hσ two_pos
    have h2' : ∫ ω, |Z ω| ^ (2 : ℝ) ∂P ≤ σ ^ 2 := by
      have hG1 : 2 ^ (-(2 : ℝ) / 2) * (2 : ℝ) * Real.Gamma ((2 : ℝ) / 2) = 1 := by norm_num
      have hle := h2.2; rw [hG1, one_mul, Real.rpow_two] at hle; exact hle
    have hle_eLp : eLpNorm Z (ENNReal.ofReal p) P ≤ eLpNorm Z (ENNReal.ofReal 2) P :=
      eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (hp1.trans one_le_two))
    rw [eLpNorm_ofReal_eq_ofReal_rpow hp hZ.aemeasurable.aestronglyMeasurable
        (hZ.integrable_abs_rpow_and_integral_le hσ hp).1,
      eLpNorm_ofReal_eq_ofReal_rpow two_pos hZ.aemeasurable.aestronglyMeasurable h2.1] at hle_eLp
    have h2_le : (∫ ω, |Z ω| ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤ σ := by
      refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) 2)
        h2' (by positivity)).trans_eq ?_
      rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ]; norm_num
    exact ((ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) 2) _)).mp hle_eLp).trans h2_le
  · push Not at hp1; rw [hoeffdingMomentConst_of_one_lt hp1]
    have hGnn : 0 ≤ 2 ^ (-p / 2) * p * Real.Gamma (p / 2) := by
      have : 0 < Real.Gamma (p / 2) := Real.Gamma_pos_of_pos (half_pos hp); positivity
    exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (hZ.integral_abs_rpow_le hσ hp) (by positivity)).trans_eq (by
        rw [Real.mul_rpow hGnn (Real.rpow_nonneg hσ p), ← Real.rpow_mul hσ,
          mul_one_div_cancel hp.ne', Real.rpow_one])

/-- `eLpNorm` bound for a sub-Gaussian random variable with variance proxy $\sigma^2 / 4$. -/
theorem HasSubgaussianMGF.eLpNorm_le_hoeffdingMomentConst [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hZ : HasSubgaussianMGF Z (Real.toNNReal (σ ^ 2 / 4)) P) {p : ℝ} (hp : 0 < p) :
    eLpNorm Z (ENNReal.ofReal p) P ≤ ENNReal.ofReal (hoeffdingMomentConst p ^ (1 / p) * σ) := by
  rw [eLpNorm_ofReal_eq_ofReal_rpow hp hZ.aemeasurable.aestronglyMeasurable
    (hZ.integrable_abs_rpow_and_integral_le hσ hp).1]
  exact ENNReal.ofReal_le_ofReal (hZ.rpow_integral_abs_rpow_le_hoeffdingMomentConst hσ hp)

private lemma HasSubgaussianMGF.integrable_exp_mul_abs {Z : Ω → ℝ} {c : ℝ≥0}
    (hZ : HasSubgaussianMGF Z c P) (ε : ℝ) : Integrable (fun ω ↦ Real.exp (ε * |Z ω|)) P := by
  refine ((hZ.integrable_exp_mul ε).add (hZ.integrable_exp_mul (-ε))).mono'
    ((Real.continuous_exp.measurable.comp
      ((continuous_const.mul continuous_abs).measurable)).comp_aemeasurable
        hZ.aemeasurable).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Pi.add_apply]
  rcases le_total 0 (Z ω) with h | h
  · rw [abs_of_nonneg h]; linarith [Real.exp_nonneg ((-ε) * Z ω)]
  · rw [abs_of_nonpos h, mul_neg, ← neg_mul]; linarith [Real.exp_nonneg (ε * Z ω)]

/-- Sharp shifted error-function exponential moment bound for a sub-Gaussian random variable with
variance proxy $\sigma^2 / 4$ ($\varepsilon \ge 0$, $\sigma \ge 0$). -/
theorem HasSubgaussianMGF.integral_exp_mul_abs_le_one_add_erf [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hZ : HasSubgaussianMGF Z (Real.toNNReal (σ ^ 2 / 4)) P) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ ω, Real.exp (ε * |Z ω|) ∂P ≤
      1 + Real.sqrt (Real.pi / 2) * ε * σ *
        (1 + TauCeti.Real.erf (ε * σ / Real.sqrt 8)) * Real.exp (ε ^ 2 * σ ^ 2 / 8) := by
  rcases eq_or_lt_of_le hε with rfl | hεpos; · simp [probReal_univ]
  rcases eq_or_lt_of_le hσ with rfl | hσpos
  · have hae : (fun ω ↦ Real.exp (ε * |Z ω|)) =ᵐ[P] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hZ.ae_eq_zero_of_scale_zero] with ω hω using by simp [hω]
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]; simp
  have hlayer := lintegral_comp_eq_lintegral_meas_le_mul P (ae_of_all P fun _ ↦ abs_nonneg _)
    (continuous_abs.measurable.comp_aemeasurable hZ.aemeasurable)
    (fun t _ ↦ (by fun_prop : Continuous fun r : ℝ ↦ ε * Real.exp (ε * r)).intervalIntegrable 0 t)
    (ae_of_all _ fun r ↦ by positivity)
  have hftc : ∀ ω : Ω, ∫ r in (0 : ℝ)..|Z ω|, ε * Real.exp (ε * r) =
      Real.exp (ε * |Z ω|) - 1 := fun ω ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ by simpa [mul_comm] using ((hasDerivAt_id r).const_mul ε).exp)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]; simp
  simp_rw [hftc] at hlayer
  have hσne : σ ≠ 0 := hσpos.ne'
  have htail_le :
      ∫⁻ r in Ioi (0 : ℝ), P {ω | r ≤ |Z ω|} * ENNReal.ofReal (ε * Real.exp (ε * r)) ≤
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * ε * Real.exp (ε * r - 2 * r ^ 2 / σ ^ 2)) := by
    refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦
      (mul_le_mul_left (hZ.measure_abs_ge_le_ofReal hσpos (le_of_lt hr)) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [show ε * r - 2 * r ^ 2 / σ ^ 2 = ε * r + (-2 * r ^ 2 / σ ^ 2) by ring, Real.exp_add]; ring
  have hscale : ∫ r in Ioi (0 : ℝ), Real.exp (ε * r - 2 * r ^ 2 / σ ^ 2) =
      σ * ∫ s in Ioi (0 : ℝ), Real.exp ((ε * σ) * s - 2 * s ^ 2) := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun r : ℝ ↦ Real.exp (ε * r - 2 * r ^ 2 / σ ^ 2)) 0 hσpos
    rw [mul_zero, smul_eq_mul,
      show (fun s : ℝ ↦ Real.exp (ε * (σ * s) - 2 * (σ * s) ^ 2 / σ ^ 2)) =
        fun s : ℝ ↦ Real.exp ((ε * σ) * s - 2 * s ^ 2) by ext s; congr 1; field_simp] at hcomp
    rw [← mul_inv_cancel_left₀ hσne (∫ r in Ioi (0 : ℝ), Real.exp (ε * r - 2 * r ^ 2 / σ ^ 2)),
      ← hcomp]
  have hint_scale : IntegrableOn (fun r : ℝ ↦ 2 * ε * Real.exp (ε * r - 2 * r ^ 2 / σ ^ 2))
      (Ioi (0 : ℝ)) volume :=
    ((((integrable_exp_neg_mul_sq (by positivity : 0 < 2 / σ ^ 2)).comp_sub_right
      (ε * σ ^ 2 / 4)).const_mul (Real.exp (ε ^ 2 * σ ^ 2 / 8))).integrableOn.congr_fun
      (fun r _ ↦ by rw [← Real.exp_add]; congr 1; field_simp; ring) measurableSet_Ioi).const_mul _
  have hlint_eval :
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * ε * Real.exp (ε * r - 2 * r ^ 2 / σ ^ 2)) =
        ENNReal.ofReal (Real.sqrt (Real.pi / 2) * ε * σ *
          (1 + TauCeti.Real.erf (ε * σ / Real.sqrt 8)) * Real.exp (ε ^ 2 * σ ^ 2 / 8)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_scale (ae_of_all _ fun _ ↦ by positivity),
      integral_const_mul, hscale]; congr 1
    rw [show 2 * ε * (σ * ∫ s in Ioi (0 : ℝ), Real.exp ((ε * σ) * s - 2 * s ^ 2)) =
        2 * (ε * σ) * ∫ s in Ioi (0 : ℝ), Real.exp ((ε * σ) * s - 2 * s ^ 2) by ring,
      two_mul_integral_exp_sub_two_mul_sq_Ioi (ε * σ),
      show (ε * σ) ^ 2 / 8 = ε ^ 2 * σ ^ 2 / 8 by ring]; ring
  have hsub_le : ∫ ω, (Real.exp (ε * |Z ω|) - 1) ∂P ≤ Real.sqrt (Real.pi / 2) * ε * σ *
      (1 + TauCeti.Real.erf (ε * σ / Real.sqrt 8)) * Real.exp (ε ^ 2 * σ ^ 2 / 8) := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all P fun _ ↦ sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hεpos.le (abs_nonneg _))))
      ((hZ.integrable_exp_mul_abs ε).sub (integrable_const 1)).aestronglyMeasurable, hlayer]
    have : 0 ≤ 1 + TauCeti.Real.erf (ε * σ / Real.sqrt 8) := by
      linarith [TauCeti.Real.neg_one_lt_erf (ε * σ / Real.sqrt 8)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (htail_le.trans_eq hlint_eval)
  rw [integral_sub (hZ.integrable_exp_mul_abs ε) (integrable_const 1), integral_const,
    probReal_univ, smul_eq_mul, mul_one] at hsub_le; linarith

/-- Grouped error-function shifted exponential moment bound ($\varepsilon, \sigma \ge 0$). -/
theorem HasSubgaussianMGF.integral_exp_mul_abs_le_erf [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hZ : HasSubgaussianMGF Z (Real.toNNReal (σ ^ 2 / 4)) P) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ ω, Real.exp (ε * |Z ω|) ∂P ≤
      (1 + Real.sqrt (Real.pi / 2) * ε * σ *
        (1 + TauCeti.Real.erf (ε * σ / Real.sqrt 8))) * Real.exp (ε ^ 2 * σ ^ 2 / 8) := by
  have h1 := hZ.integral_exp_mul_abs_le_one_add_erf hσ hε
  have h2 := one_add_erf_exp_le_mul_exp (ε * σ)
  rw [show (ε * σ) ^ 2 / 8 = ε ^ 2 * σ ^ 2 / 8 by ring] at h2; linarith

/-- Elementary $\sqrt{2\pi}$ shifted exponential moment bound ($\varepsilon, \sigma \ge 0$). -/
theorem HasSubgaussianMGF.integral_exp_mul_abs_le_sqrt_two_pi [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hZ : HasSubgaussianMGF Z (Real.toNNReal (σ ^ 2 / 4)) P) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ ω, Real.exp (ε * |Z ω|) ∂P ≤
      (1 + Real.sqrt (2 * Real.pi) * ε * σ) * Real.exp (ε ^ 2 * σ ^ 2 / 8) := by
  have h1 := hZ.integral_exp_mul_abs_le_erf hσ hε
  have h2 := erf_exp_bound_le_sqrt_two_pi (mul_nonneg hε hσ)
  rw [show (ε * σ) ^ 2 / 8 = ε ^ 2 * σ ^ 2 / 8 by ring] at h2; linarith
end SubGaussianMoments

/-! ### 4. Bounded-Oscillation Sequential Empirical Bounds and Corollaries -/

section SequentialEmpiricalBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma hasSubgaussianMGF_comp_sub_integral_of_isBoundedMeasurable [IsProbabilityMeasure P]
    {E : Type*} [MeasurableSpace E] {μ : Measure E} {X : Ω → E} {h : E → ℝ}
    (hX : AEMeasurable X P) (hlaw : P.map X = μ) (hh : IsBoundedMeasurable h) :
    HasSubgaussianMGF (fun ω ↦ h (X ω) - ∫ x, h x ∂μ) (Real.toNNReal (osc h ^ 2 / 4)) P := by
  have hΩ_ne : Nonempty Ω := by
    by_contra hne; have : IsEmpty Ω := not_nonempty_iff.mp hne
    exact absurd (measure_univ (μ := P)) (by simp [Set.eq_empty_of_isEmpty Set.univ])
  have hE_ne : Nonempty E := ⟨X hΩ_ne.some⟩
  rcases hh.bddAbove_abs with ⟨M, hM⟩
  have habove : BddAbove (Set.range h) :=
    ⟨M, by rintro _ ⟨x, rfl⟩; exact (le_abs_self (h x)).trans (hM (mem_range_self x))⟩
  have hbelow : BddBelow (Set.range h) :=
    ⟨-M, by rintro _ ⟨x, rfl⟩; linarith [hM (mem_range_self x), neg_abs_le (h x)]⟩
  set a : ℝ := sInf (Set.range h); set b : ℝ := sSup (Set.range h)
  have hmem : ∀ᵐ ω ∂P, (h ∘ X) ω ∈ Set.Icc a b := ae_of_all P fun ω ↦
    ⟨csInf_le hbelow (mem_range_self (X ω)), le_csSup habove (mem_range_self (X ω))⟩
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr
    ((csInf_le hbelow (mem_range_self hE_ne.some)).trans
      (le_csSup habove (mem_range_self hE_ne.some)))
  have hba_le : b - a ≤ osc h := by
    rw [sub_le_iff_le_add]; refine csSup_le (Set.range_nonempty h) ?_; rintro _ ⟨x, rfl⟩
    rw [← sub_le_iff_le_add']; refine le_csInf (Set.range_nonempty h) ?_; rintro _ ⟨y, rfl⟩
    linarith [(le_abs_self (h x - h y)).trans (abs_sub_le_osc hh.bddAbove_osc x y)]
  have hint_eq : ∫ ω, h (X ω) ∂P = ∫ x, h x ∂μ := by
    rw [← hlaw, integral_map hX hh.1.aestronglyMeasurable]
  have hparam : (‖b - a‖₊ / 2) ^ 2 ≤ Real.toNNReal (osc h ^ 2 / 4) := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    push_cast; rw [Real.norm_of_nonneg hba_nn]; nlinarith [hba_nn, hba_le]
  rw [← hint_eq]
  exact (hasSubgaussianMGF_of_mem_Icc (μ := P) (hh.1.comp_aemeasurable hX) hmem).mono hparam

section Heterogeneous

variable {N : ℕ} {E : Fin N → Type*} [∀ k, MeasurableSpace (E k)]
  {μ : ∀ k, Measure (E k)} {X : ∀ k, Ω → E k} {h : ∀ k, E k → ℝ}

/-- Hoeffding sub-Gaussian MGF bound for `ProbabilityTheory.seqEmpiricalFunctional` on
heterogeneous measurable spaces with variance proxy $\sigma_N(h)^2 / 4$. -/
theorem hasSubgaussianMGF_seqEmpiricalFunctional [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hX : ∀ k, AEMeasurable (X k) P)
    (hlaw : ∀ k, P.map (X k) = μ k) (hh : ∀ k, IsBoundedMeasurable (h k)) :
    HasSubgaussianMGF (seqEmpiricalFunctional μ X h)
      (Real.toNNReal (seqOscRMS h ^ 2 / 4)) P := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [show seqEmpiricalFunctional μ X h = fun _ ↦ 0 from funext fun ω ↦ by simp,
      show Real.toNNReal (seqOscRMS h ^ 2 / 4) = 0 by simp]
    exact HasSubgaussianMGF.fun_zero
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let g : ∀ k : Fin N, E k → ℝ := fun k x ↦ h k x - ∫ y, h k y ∂(μ k)
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun
      (hindep.comp g fun k ↦ (hh k).1.sub measurable_const)
      (fun k (_ : k ∈ Finset.univ) ↦
        hasSubgaussianMGF_comp_sub_integral_of_isBoundedMeasurable (hX k) (hlaw k) (hh k))
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · simpa [seqEmpiricalFunctional_apply, g, mul_assoc, mul_left_comm] using
        hsum.integrable_exp_mul (t * (1 / Real.sqrt N))
    · have hmgf : mgf (seqEmpiricalFunctional μ X h) P t =
          mgf (fun ω ↦ ∑ k : Fin N, g k (X k ω)) P (t * (1 / Real.sqrt N)) := by
        simp only [mgf, seqEmpiricalFunctional_apply, g]; congr 1; ext ω; ring_nf
      rw [hmgf]; refine (hsum.mgf_le (t * (1 / Real.sqrt N))).trans_eq ?_; congr 1
      rw [NNReal.coe_sum, Real.coe_toNNReal _ (by positivity), seqOscRMS_sq,
        Finset.sum_congr rfl fun k _ ↦ Real.coe_toNNReal (osc (h k) ^ 2 / 4) (by positivity),
        mul_pow, one_div, inv_pow, Real.sq_sqrt hNpos.le, ← Finset.sum_div]; ring

section EmpiricalCorollaries
variable [IsProbabilityMeasure P] (hindep : iIndepFun X P) (hX : ∀ k, AEMeasurable (X k) P)
  (hlaw : ∀ k, P.map (X k) = μ k) (hh : ∀ k, IsBoundedMeasurable (h k))
include hindep hX hlaw hh

/-- Explicit MGF bound for `ProbabilityTheory.seqEmpiricalFunctional` ($t \in \mathbb{R}$). -/
theorem mgf_seqEmpiricalFunctional_le (t : ℝ) :
    mgf (seqEmpiricalFunctional μ X h) P t ≤ Real.exp (t ^ 2 * seqOscRMS h ^ 2 / 8) := by
  have hle := (hasSubgaussianMGF_seqEmpiricalFunctional hindep hX hlaw hh).mgf_le t
  rw [Real.coe_toNNReal _ (by positivity)] at hle; exact hle.trans_eq (by congr 1; ring)

/-- Two-sided Hoeffding tail bound for `seqEmpiricalFunctional` ($\sigma_N(h) > 0$, $r \ge 0$). -/
theorem measureReal_abs_seqEmpiricalFunctional_ge_le (hσ : 0 < seqOscRMS h) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ |seqEmpiricalFunctional μ X h ω|} ≤
      2 * Real.exp (-2 * r ^ 2 / seqOscRMS h ^ 2) :=
  (hasSubgaussianMGF_seqEmpiricalFunctional hindep hX hlaw
    hh).measureReal_abs_ge_le_two_mul_exp_of_scale hσ hr

/-- When `seqOscRMS h = 0`, `ProbabilityTheory.seqEmpiricalFunctional` vanishes a.e. under $P$. -/
theorem seqEmpiricalFunctional_ae_eq_zero_of_seqOscRMS_eq_zero (hσ0 : seqOscRMS h = 0) :
    seqEmpiricalFunctional μ X h =ᵐ[P] 0 := by
  have hsub := hasSubgaussianMGF_seqEmpiricalFunctional hindep hX hlaw hh
  rw [hσ0] at hsub; exact hsub.ae_eq_zero_of_scale_zero

/-- Normalized $L^p$ moment bound for `ProbabilityTheory.seqEmpiricalFunctional` ($p > 0$). -/
theorem rpow_integral_abs_seqEmpiricalFunctional_rpow_le {p : ℝ} (hp : 0 < p) :
    (∫ ω, |seqEmpiricalFunctional μ X h ω| ^ p ∂P) ^ (1 / p) ≤
      hoeffdingMomentConst p ^ (1 / p) * seqOscRMS h :=
  (hasSubgaussianMGF_seqEmpiricalFunctional hindep hX hlaw
    hh).rpow_integral_abs_rpow_le_hoeffdingMomentConst (seqOscRMS_nonneg h) hp

/-- `eLpNorm` bound for `ProbabilityTheory.seqEmpiricalFunctional` ($p > 0$). -/
theorem eLpNorm_seqEmpiricalFunctional_le {p : ℝ} (hp : 0 < p) :
    eLpNorm (seqEmpiricalFunctional μ X h) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (hoeffdingMomentConst p ^ (1 / p) * seqOscRMS h) :=
  (hasSubgaussianMGF_seqEmpiricalFunctional hindep hX hlaw
    hh).eLpNorm_le_hoeffdingMomentConst (seqOscRMS_nonneg h) hp

/-- Sharp error-function shifted exponential moment bound for `seqEmpiricalFunctional`. -/
theorem integral_exp_mul_abs_seqEmpiricalFunctional_le_one_add_erf {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ ω, Real.exp (ε * |seqEmpiricalFunctional μ X h ω|) ∂P ≤
      1 + Real.sqrt (Real.pi / 2) * ε * seqOscRMS h *
        (1 + TauCeti.Real.erf (ε * seqOscRMS h / Real.sqrt 8)) *
          Real.exp (ε ^ 2 * seqOscRMS h ^ 2 / 8) :=
  (hasSubgaussianMGF_seqEmpiricalFunctional hindep hX hlaw
    hh).integral_exp_mul_abs_le_one_add_erf (seqOscRMS_nonneg h) hε

/-- Grouped error-function shifted exponential moment bound for `seqEmpiricalFunctional`. -/
theorem integral_exp_mul_abs_seqEmpiricalFunctional_le_erf {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ ω, Real.exp (ε * |seqEmpiricalFunctional μ X h ω|) ∂P ≤
      (1 + Real.sqrt (Real.pi / 2) * ε * seqOscRMS h *
        (1 + TauCeti.Real.erf (ε * seqOscRMS h / Real.sqrt 8))) *
          Real.exp (ε ^ 2 * seqOscRMS h ^ 2 / 8) :=
  (hasSubgaussianMGF_seqEmpiricalFunctional hindep hX hlaw
    hh).integral_exp_mul_abs_le_erf (seqOscRMS_nonneg h) hε

/-- Elementary $\sqrt{2\pi}$ shifted exponential moment bound for `seqEmpiricalFunctional`. -/
theorem integral_exp_mul_abs_seqEmpiricalFunctional_le_sqrt_two_pi {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ ω, Real.exp (ε * |seqEmpiricalFunctional μ X h ω|) ∂P ≤
      (1 + Real.sqrt (2 * Real.pi) * ε * seqOscRMS h) *
        Real.exp (ε ^ 2 * seqOscRMS h ^ 2 / 8) :=
  (hasSubgaussianMGF_seqEmpiricalFunctional hindep hX hlaw
    hh).integral_exp_mul_abs_le_sqrt_two_pi (seqOscRMS_nonneg h) hε
end EmpiricalCorollaries

/-- Canonical product-measure specialization of `hasSubgaussianMGF_seqEmpiricalFunctional`. -/
theorem hasSubgaussianMGF_seqEmpiricalFunctional_pi (μ : ∀ k, Measure (E k))
    [∀ k, IsProbabilityMeasure (μ k)] (hh : ∀ k, IsBoundedMeasurable (h k)) :
    HasSubgaussianMGF (seqEmpiricalFunctional μ (fun k (ω : ∀ j, E j) ↦ ω k) h)
      (Real.toNNReal (seqOscRMS h ^ 2 / 4)) (Measure.pi μ) :=
  hasSubgaussianMGF_seqEmpiricalFunctional
    (iIndepFun_pi (μ := μ) (X := fun _ ↦ id) fun _ ↦ measurable_id.aemeasurable)
    (fun k ↦ (measurable_pi_apply k).aemeasurable)
    (fun k ↦ (measurePreserving_eval μ k).map_eq) hh

/-- Canonical product-measure $L^p$ moment bound for `seqEmpiricalFunctional` ($p > 0$). -/
theorem rpow_integral_abs_seqEmpiricalFunctional_rpow_pi_le (μ : ∀ k, Measure (E k))
    [∀ k, IsProbabilityMeasure (μ k)] (hh : ∀ k, IsBoundedMeasurable (h k)) {p : ℝ} (hp : 0 < p) :
    (∫ ω, |seqEmpiricalFunctional μ (fun k (ω : ∀ j, E j) ↦ ω k) h ω| ^ p ∂(Measure.pi μ)) ^
        (1 / p) ≤ hoeffdingMomentConst p ^ (1 / p) * seqOscRMS h :=
  (hasSubgaussianMGF_seqEmpiricalFunctional_pi μ
    hh).rpow_integral_abs_rpow_le_hoeffdingMomentConst (seqOscRMS_nonneg h) hp

/-- Canonical product-measure error-function exponential moment bound ($\varepsilon \ge 0$). -/
theorem integral_exp_mul_abs_seqEmpiricalFunctional_pi_le_erf (μ : ∀ k, Measure (E k))
    [∀ k, IsProbabilityMeasure (μ k)] (hh : ∀ k, IsBoundedMeasurable (h k))
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ ω, Real.exp (ε * |seqEmpiricalFunctional μ (fun k (ω : ∀ j, E j) ↦ ω k) h ω|)
        ∂(Measure.pi μ) ≤
      (1 + Real.sqrt (Real.pi / 2) * ε * seqOscRMS h *
        (1 + TauCeti.Real.erf (ε * seqOscRMS h / Real.sqrt 8))) *
          Real.exp (ε ^ 2 * seqOscRMS h ^ 2 / 8) :=
  (hasSubgaussianMGF_seqEmpiricalFunctional_pi μ
    hh).integral_exp_mul_abs_le_erf (seqOscRMS_nonneg h) hε

end Heterogeneous

/-! ### 5. Single-Measure $N$-Sample Empirical Average Corollaries -/

section SingleMeasure
variable {N : ℕ} {E : Type*} [MeasurableSpace E] {μ : Measure E} {X : Fin N → Ω → E} {h : E → ℝ}
  [IsProbabilityMeasure P] (hN : 1 ≤ N) (hindep : iIndepFun X P) (hX : ∀ k, AEMeasurable (X k) P)
  (hlaw : ∀ k, P.map (X k) = μ)
include hN hindep hX hlaw

/-- Single-measure $N$-sample empirical average $L^p$ bound ($N \ge 1$, $p > 0$). -/
theorem rpow_integral_abs_empiricalAverage_sub_integral_rpow_le
    (hh : IsBoundedMeasurable h) {p : ℝ} (hp : 0 < p) :
    (∫ ω, |(N : ℝ)⁻¹ * ∑ k : Fin N, h (X k ω) - ∫ x, h x ∂μ| ^ p ∂P) ^ (1 / p) ≤
      hoeffdingMomentConst p ^ (1 / p) * osc h / Real.sqrt N := by
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hrew : (fun ω ↦ |(N : ℝ)⁻¹ * ∑ k : Fin N, h (X k ω) - ∫ x, h x ∂μ| ^ p) =
      fun ω ↦ (Real.sqrt N)⁻¹ ^ p * |seqEmpiricalFunctional (fun _ ↦ μ) X (fun _ ↦ h) ω| ^ p := by
    ext ω; rw [empiricalAverage_sub_integral_eq_inv_sqrt_mul hN, abs_mul,
      abs_of_pos (inv_pos.mpr hsqrt_pos),
      Real.mul_rpow (inv_nonneg.mpr hsqrt_pos.le) (abs_nonneg _)]
  rw [hrew, integral_const_mul,
    Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr hsqrt_pos.le) p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    ← Real.rpow_mul (inv_nonneg.mpr hsqrt_pos.le), mul_one_div_cancel hp.ne', Real.rpow_one]
  have hmain := rpow_integral_abs_seqEmpiricalFunctional_rpow_le
    (μ := fun _ ↦ μ) (h := fun _ ↦ h) hindep hX hlaw (fun _ ↦ hh) hp
  rw [seqOscRMS_const_obs hN h] at hmain
  exact (mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hsqrt_pos.le)).trans_eq
    (by rw [div_eq_inv_mul]; ring)

/-- Unit-oscillation (`ProbabilityTheory.MemOscOne h`) empirical average $L^p$ bound. -/
theorem rpow_integral_abs_empiricalAverage_sub_integral_rpow_le_of_memOscOne
    (hh : MemOscOne h) {p : ℝ} (hp : 0 < p) :
    (∫ ω, |(N : ℝ)⁻¹ * ∑ k : Fin N, h (X k ω) - ∫ x, h x ∂μ| ^ p ∂P) ^ (1 / p) ≤
      hoeffdingMomentConst p ^ (1 / p) / Real.sqrt N :=
  (rpow_integral_abs_empiricalAverage_sub_integral_rpow_le hN hindep hX hlaw hh.1 hp).trans
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh.2
      (Real.rpow_nonneg (hoeffdingMomentConst_nonneg p) _)) (Real.sqrt_nonneg _)).trans_eq
      (by ring))

/-- Bounded-supremum (`supNorm h ≤ 1`) empirical average $L^p$ bound. -/
theorem rpow_integral_abs_empiricalAverage_sub_integral_rpow_le_of_supNorm_le_one
    (hh : IsBoundedMeasurable h) (hsup : supNorm h ≤ 1) {p : ℝ} (hp : 0 < p) :
    (∫ ω, |(N : ℝ)⁻¹ * ∑ k : Fin N, h (X k ω) - ∫ x, h x ∂μ| ^ p ∂P) ^ (1 / p) ≤
      2 * hoeffdingMomentConst p ^ (1 / p) / Real.sqrt N :=
  (rpow_integral_abs_empiricalAverage_sub_integral_rpow_le hN hindep hX hlaw hh hp).trans
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show osc h ≤ 2 from (osc_le_two_mul_supNorm hh.bddAbove_abs).trans (by linarith))
      (Real.rpow_nonneg (hoeffdingMomentConst_nonneg p) _)) (Real.sqrt_nonneg _)).trans_eq
      (by ring))

/-- Error-function shifted exponential moment bound for the $N$-sample empirical average. -/
theorem integral_exp_mul_abs_empiricalAverage_sub_integral_le_erf
    (hh : IsBoundedMeasurable h) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ ω, Real.exp (ε * |(N : ℝ)⁻¹ * ∑ k : Fin N, h (X k ω) - ∫ x, h x ∂μ|) ∂P ≤
      (1 + Real.sqrt (Real.pi / 2) * ε * (osc h / Real.sqrt N) *
        (1 + TauCeti.Real.erf (ε * (osc h / Real.sqrt N) / Real.sqrt 8))) *
          Real.exp (ε ^ 2 * (osc h / Real.sqrt N) ^ 2 / 8) := by
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hrew : (fun ω ↦ Real.exp (ε * |(N : ℝ)⁻¹ * ∑ k : Fin N, h (X k ω) - ∫ x, h x ∂μ|)) =
      fun ω ↦ Real.exp ((ε / Real.sqrt N) *
        |seqEmpiricalFunctional (fun _ ↦ μ) X (fun _ ↦ h) ω|) := by
    ext ω; rw [empiricalAverage_sub_integral_eq_inv_sqrt_mul hN, abs_mul,
      abs_of_pos (inv_pos.mpr hsqrt_pos)]; congr 1; ring
  rw [hrew]
  have hmain := integral_exp_mul_abs_seqEmpiricalFunctional_le_erf
    (μ := fun _ ↦ μ) (h := fun _ ↦ h) hindep hX hlaw (fun _ ↦ hh) (div_nonneg hε hsqrt_pos.le)
  rw [seqOscRMS_const_obs hN h] at hmain
  refine hmain.trans_eq ?_
  rw [show ε / Real.sqrt N * osc h = ε * (osc h / Real.sqrt N) by ring,
    show (ε / Real.sqrt N) ^ 2 * osc h ^ 2 / 8 = ε ^ 2 * (osc h / Real.sqrt N) ^ 2 / 8 by ring]
  ring

/-- Elementary $\sqrt{2\pi}$ shifted exponential moment bound for the empirical average. -/
theorem integral_exp_mul_abs_empiricalAverage_sub_integral_le_sqrt_two_pi
    (hh : IsBoundedMeasurable h) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ ω, Real.exp (ε * |(N : ℝ)⁻¹ * ∑ k : Fin N, h (X k ω) - ∫ x, h x ∂μ|) ∂P ≤
      (1 + Real.sqrt (2 * Real.pi) * ε * (osc h / Real.sqrt N)) *
        Real.exp (ε ^ 2 * (osc h / Real.sqrt N) ^ 2 / 8) := by
  have h1 := integral_exp_mul_abs_empiricalAverage_sub_integral_le_erf hN hindep hX hlaw hh hε
  have h2 := erf_exp_bound_le_sqrt_two_pi
    (mul_nonneg hε (div_nonneg (osc_nonneg h) (Real.sqrt_nonneg (N : ℝ))))
  rw [show (ε * (osc h / Real.sqrt N)) ^ 2 / 8 = ε ^ 2 * (osc h / Real.sqrt N) ^ 2 / 8 by ring]
    at h2; linarith
end SingleMeasure
end SequentialEmpiricalBounds

/-! ### 6. Union-Bound Sum Tail Split -/

section UnionBoundTailSplit
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Union-bound sum tail split: $P(X + Y \ge \varepsilon) \le P(X \ge \varepsilon/2) +
P(Y \ge \varepsilon/2)$. -/
theorem measureReal_add_ge_le_add_half [IsFiniteMeasure P] (X Y : Ω → ℝ) (ε : ℝ) :
    P.real {ω | ε ≤ X ω + Y ω} ≤ P.real {ω | ε / 2 ≤ X ω} + P.real {ω | ε / 2 ≤ Y ω} := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  rw [Set.mem_ofPred_eq] at hω
  by_cases hX : ε / 2 ≤ X ω
  · exact Or.inl hX
  · push Not at hX; exact Or.inr (by rw [Set.mem_ofPred_eq]; linarith)

/-- Absolute-value sum tail split: $P(|X + Y| \ge \varepsilon) \le P(|X| \ge \varepsilon/2) +
P(|Y| \ge \varepsilon/2)$. -/
theorem measureReal_abs_add_ge_le_add_half [IsFiniteMeasure P] (X Y : Ω → ℝ) (ε : ℝ) :
    P.real {ω | ε ≤ |X ω + Y ω|} ≤ P.real {ω | ε / 2 ≤ |X ω|} + P.real {ω | ε / 2 ≤ |Y ω|} :=
  (measureReal_mono fun ω hω ↦ by
    rw [Set.mem_ofPred_eq] at hω ⊢; exact hω.trans (abs_add_le (X ω) (Y ω))).trans
    (measureReal_add_ge_le_add_half (fun ω ↦ |X ω|) (fun ω ↦ |Y ω|) ε)
end UnionBoundTailSplit

/-! ### 7. Symmetric Rademacher Non-Vacuity and Negative-Tilt Sharpness Witnesses -/

section Witnesses

/-- Symmetric Rademacher probability measure on `Bool`. -/
def rademacherBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

/-- Centered unit-oscillation Rademacher observable on `Bool` ($\pm 1 / 2$). -/
def rademacherHalfObs (b : Bool) : ℝ := if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

/-- `ProbabilityTheory.rademacherBoolMeasure` is a probability measure. -/
lemma isProbabilityMeasure_rademacherBoolMeasure : IsProbabilityMeasure rademacherBoolMeasure := by
  refine ⟨?_⟩
  simp only [rademacherBoolMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

/-- Bochner integral against `ProbabilityTheory.rademacherBoolMeasure`. -/
lemma integral_rademacherBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂rademacherBoolMeasure = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  rw [rademacherBoolMeasure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul,
    smul_eq_mul, show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num]

/-- `ProbabilityTheory.rademacherHalfObs` is bounded and measurable. -/
lemma isBoundedMeasurable_rademacherHalfObs : IsBoundedMeasurable rademacherHalfObs :=
  ⟨measurable_of_countable _, 1 / 2, fun b ↦ by cases b <;> norm_num [rademacherHalfObs]⟩

/-- The oscillation of `ProbabilityTheory.rademacherHalfObs` equals $1$. -/
lemma osc_rademacherHalfObs : osc rademacherHalfObs = 1 :=
  le_antisymm (osc_le_of_forall_abs_sub_le zero_le_one fun x y ↦ by
      cases x <;> cases y <;> norm_num [rademacherHalfObs])
    (by have h := abs_sub_le_osc isBoundedMeasurable_rademacherHalfObs.bddAbove_osc true false
        norm_num [rademacherHalfObs] at h; exact h)

/-- `ProbabilityTheory.rademacherHalfObs` belongs to `ProbabilityTheory.MemOscOne`. -/
lemma memOscOne_rademacherHalfObs : MemOscOne rademacherHalfObs :=
  ⟨isBoundedMeasurable_rademacherHalfObs, osc_rademacherHalfObs.le⟩

/-- `ProbabilityTheory.rademacherHalfObs` has mean zero under `rademacherBoolMeasure`. -/
lemma integral_rademacherHalfObs : ∫ b, rademacherHalfObs b ∂rademacherBoolMeasure = 0 := by
  rw [integral_rademacherBoolMeasure]; norm_num [rademacherHalfObs]

private lemma integral_exp_neg_one_abs_rademacherHalfObs :
    ∫ b, Real.exp ((-1) * |rademacherHalfObs b -
      ∫ y, rademacherHalfObs y ∂rademacherBoolMeasure|) ∂rademacherBoolMeasure =
      Real.exp (-1 / 2) := by
  rw [integral_rademacherHalfObs, integral_rademacherBoolMeasure]
  norm_num [rademacherHalfObs]; ring

/-- Non-vacuity witness on `Bool`: all hypotheses of `hasSubgaussianMGF_seqEmpiricalFunctional`
hold for $N = 1$ with `0 < seqOscRMS h`. -/
theorem exists_nontrivial_seqEmpiricalFunctional_witness :
    ∃ (μ : Fin 1 → Measure Bool) (X : Fin 1 → Bool → Bool) (h : Fin 1 → Bool → ℝ),
      IsProbabilityMeasure rademacherBoolMeasure ∧ iIndepFun X rademacherBoolMeasure ∧
      (∀ k, AEMeasurable (X k) rademacherBoolMeasure) ∧
      (∀ k, rademacherBoolMeasure.map (X k) = μ k) ∧
      (∀ k, MemOscOne (h k)) ∧ 0 < seqOscRMS h := by
  have : IsProbabilityMeasure rademacherBoolMeasure := isProbabilityMeasure_rademacherBoolMeasure
  refine ⟨fun _ ↦ rademacherBoolMeasure, fun _ b ↦ b, fun _ ↦ rademacherHalfObs,
    this, iIndepFun.of_subsingleton, fun _ ↦ measurable_id.aemeasurable, fun _ ↦ Measure.map_id,
    fun _ ↦ memOscOne_rademacherHalfObs, ?_⟩
  rw [seqOscRMS_const_obs le_rfl rademacherHalfObs, osc_rademacherHalfObs]; exact zero_lt_one

/-- Sharpness witness for $0 \le \varepsilon$ in the error-function exponential moment bound at
$\varepsilon = -1 < 0$ and $\sigma = 1$. -/
theorem rademacherHalfObs_exp_neg_one_gt_erf_bound :
    (1 + Real.sqrt (Real.pi / 2) * (-1) * 1 *
        (1 + TauCeti.Real.erf ((-1) * 1 / Real.sqrt 8))) *
        Real.exp ((-1 : ℝ) ^ 2 * 1 ^ 2 / 8) <
      ∫ b, Real.exp ((-1) * |rademacherHalfObs b -
        ∫ y, rademacherHalfObs y ∂rademacherBoolMeasure|) ∂rademacherBoolMeasure := by
  rw [integral_exp_neg_one_abs_rademacherHalfObs]
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  have hπne : Real.sqrt Real.pi ≠ 0 := by positivity
  have herf_upper : TauCeti.Real.erf (1 / Real.sqrt 8) ≤ 1 / Real.sqrt (2 * Real.pi) := by
    rw [TauCeti.Real.erf_def]
    have hint_le : ∫ t in (0 : ℝ)..(1 / Real.sqrt 8), Real.exp (-t ^ 2) ≤
        ∫ _t in (0 : ℝ)..(1 / Real.sqrt 8), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by positivity)
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable _ _)
        intervalIntegrable_const fun t _ ↦ Real.exp_le_one_iff.mpr (by nlinarith)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hint_le
    refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
    rw [sqrt_eight_eq, Real.sqrt_mul two_pos.le]; field_simp
  have hsqrt_gt : (6 / 5 : ℝ) < Real.sqrt (Real.pi / 2) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 / 5)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_gt_three])
  have hcancel : Real.sqrt (Real.pi / 2) * (1 / Real.sqrt (2 * Real.pi)) = 1 / 2 := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul two_pos.le]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
    field_simp; nlinarith [h2]
  have hfac_lt : 1 + Real.sqrt (Real.pi / 2) * (-1) * 1 *
      (1 + TauCeti.Real.erf ((-1) * 1 / Real.sqrt 8)) < Real.exp (-5 / 8) := by
    rw [show (-1 : ℝ) * 1 / Real.sqrt 8 = -(1 / Real.sqrt 8) by ring, TauCeti.Real.erf_neg]
    linarith [mul_le_mul_of_nonneg_left herf_upper (Real.sqrt_nonneg (Real.pi / 2)),
      hcancel, hsqrt_gt, Real.add_one_le_exp (-5 / 8 : ℝ)]
  exact (mul_lt_mul_of_pos_right hfac_lt (Real.exp_pos _)).trans_eq
    (by rw [← Real.exp_add]; congr 1; norm_num)

/-- Sharpness witness for $0 \le \varepsilon$ in the $\sqrt{2\pi}$ exponential moment bound at
$\varepsilon = -1 < 0$ and $\sigma = 1$. -/
theorem rademacherHalfObs_exp_neg_one_gt_sqrt_two_pi_bound :
    (1 + Real.sqrt (2 * Real.pi) * (-1) * 1) * Real.exp ((-1 : ℝ) ^ 2 * 1 ^ 2 / 8) <
      ∫ b, Real.exp ((-1) * |rademacherHalfObs b -
        ∫ y, rademacherHalfObs y ∂rademacherBoolMeasure|) ∂rademacherBoolMeasure := by
  rw [integral_exp_neg_one_abs_rademacherHalfObs]
  have hsqrt_gt : (1 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
  exact (mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)).trans (Real.exp_pos _)

end Witnesses

end ProbabilityTheory
