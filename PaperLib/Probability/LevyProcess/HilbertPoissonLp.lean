module

public import PaperLib.Probability.Moments.HilbertRosenthal
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Distributions.Poisson.Sum
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Hilbert-Valued Compensated Poisson Integrals and Marinelli–Prévôt–Röckner `L^p` Inequalities

This module constructs the compensated Poisson stochastic integral taking values in an arbitrary
real Hilbert space `H` for square-integrable integrands `f ∈ L²(L, ℓ; H)` against any
$\sigma$-finite intensity measure `ℓ`, both on the canonical Poisson configuration law
`ℓ.poissonLaw` (`ProbabilityTheory.hilbertPoissonIntegral`) and on any probability space carrying a
Poisson random measure `IsPoissonRandomMeasure P N ℓ`
(`ProbabilityTheory.hilbertPoissonIntegralPRM`),
and establishes the zero-mean property, exact `L²` isometry, commutation with bounded linear
operators, and explicit `L^p` (`p ≥ 2`) Marinelli–Prévôt–Röckner moment inequalities.

## Main declarations

- `ProbabilityTheory.poissonMomentUnitConst`, `ProbabilityTheory.hilbertPoissonLpConst`:
  explicit constants for centered Poisson `L^p` (`p ≥ 2`) moments and the Marinelli–Prévôt–Röckner
  inequality.
- `ProbabilityTheory.hilbertPoissonIntegral`:
  compensated Poisson integral `Lp H 2 ℓ →ₗᵢ[ℝ] Lp H 2 ℓ.poissonLaw`.
- `ProbabilityTheory.integral_hilbertPoissonIntegral_eq_zero`,
  `ProbabilityTheory.norm_hilbertPoissonIntegral`,
  `ProbabilityTheory.integral_norm_sq_hilbertPoissonIntegral`,
  `ProbabilityTheory.hilbertPoissonIntegral_indicatorConstLp`,
  `ProbabilityTheory.hilbertPoissonIntegral_compLpL`:
  zero mean, `L²` isometry, indicator evaluation, and bounded-operator commutation.
- `ProbabilityTheory.memLp_hilbertPoissonIntegral`,
  `ProbabilityTheory.integral_norm_rpow_hilbertPoissonIntegral_le`:
  Marinelli–Prévôt–Röckner `L^p` (`p ≥ 2`) integrability and moment inequality.
- `ProbabilityTheory.hilbertPoissonIntegralPRM` and its corresponding `PRM` theorems:
  transfer to an arbitrary `IsPoissonRandomMeasure P N ℓ`.
- `ProbabilityTheory.exists_hilbertPoissonIntegral_witness`:
  concrete non-degenerate 2D Hilbert-space witness on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Explicit constants -/

section

/-- Explicit unit-rate Poisson moment factor
`1 + Real.exp 1 * ∫ n : ℕ, (n : ℝ) ^ p ∂poissonMeasure 1`. -/
def poissonMomentUnitConst (p : ℝ) : ℝ :=
  1 + Real.exp 1 * ∫ n : ℕ, (n : ℝ) ^ p ∂poissonMeasure 1

/-- Definitional unfolding of `poissonMomentUnitConst`. -/
theorem poissonMomentUnitConst_def (p : ℝ) :
    poissonMomentUnitConst p = 1 + Real.exp 1 * ∫ n : ℕ, (n : ℝ) ^ p ∂poissonMeasure 1 := by
  rfl

/-- `poissonMomentUnitConst p` is at least `1` for every `p : ℝ`. -/
theorem one_le_poissonMomentUnitConst (p : ℝ) : 1 ≤ poissonMomentUnitConst p := by
  rw [poissonMomentUnitConst_def]
  have hint : 0 ≤ ∫ n : ℕ, (n : ℝ) ^ p ∂poissonMeasure 1 :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p
  linarith [mul_nonneg (Real.exp_pos 1).le hint]

/-- `poissonMomentUnitConst p` is strictly positive for every `p : ℝ`. -/
theorem poissonMomentUnitConst_pos (p : ℝ) : 0 < poissonMomentUnitConst p :=
  lt_of_lt_of_le one_pos (one_le_poissonMomentUnitConst p)

/-- Explicit constant in the Marinelli–Prévôt–Röckner `L^p` (`p ≥ 2`) moment inequality for
Hilbert-valued compensated Poisson stochastic integrals. -/
def hilbertPoissonLpConst (p : ℝ) : ℝ :=
  (hilbertRosenthalConst p ^ p + hilbertRosenthalConst p ^ (p + 2)) +
    hilbertRosenthalConst p ^ 4 * poissonMomentUnitConst p

/-- Definitional unfolding of `hilbertPoissonLpConst`. -/
theorem hilbertPoissonLpConst_def (p : ℝ) :
    hilbertPoissonLpConst p =
      (hilbertRosenthalConst p ^ p + hilbertRosenthalConst p ^ (p + 2)) +
        hilbertRosenthalConst p ^ 4 * poissonMomentUnitConst p := by
  rfl

/-- `hilbertPoissonLpConst p` is strictly positive for every `p ≥ 2`. -/
theorem hilbertPoissonLpConst_pos {p : ℝ} (hp : 2 ≤ p) : 0 < hilbertPoissonLpConst p := by
  rw [hilbertPoissonLpConst_def]
  have hR := hilbertRosenthalConst_pos hp
  have hM := poissonMomentUnitConst_pos p
  positivity

/-- `hilbertPoissonLpConst p` is nonnegative for every `p ≥ 2`. -/
theorem hilbertPoissonLpConst_nonneg {p : ℝ} (hp : 2 ≤ p) : 0 ≤ hilbertPoissonLpConst p :=
  (hilbertPoissonLpConst_pos hp).le

end

/-! ### Elementary `L^p` limit and scalar centered Poisson moment bounds -/

section

private lemma rpow_add_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) :=
  mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hp

private lemma sum_rpow_le_rpow_sum {ι : Type*} {s : Finset ι} {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {q : ℝ} (hq : 1 ≤ q) :
    ∑ i ∈ s, a i ^ q ≤ (∑ i ∈ s, a i) ^ q := by
  classical
  have hq0 : q ≠ 0 := by linarith
  induction s using Finset.induction with
  | empty => simp [Real.zero_rpow hq0]
  | insert i t hi ih =>
    have hai := ha i (Finset.mem_insert_self i t)
    have hat : ∀ j ∈ t, 0 ≤ a j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hsum_nn : 0 ≤ ∑ j ∈ t, a j := Finset.sum_nonneg hat
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add le_rfl (ih hat)).trans (Real.add_rpow_le_rpow_add hai hsum_nn hq)

private lemma eLpNorm_rpow_eq_ofReal_integral_norm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ) ^ p = ENNReal.ofReal (∫ x, ‖f x‖ ^ p ∂μ) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have hint : Integrable (fun x ↦ ‖f x‖ ^ p) μ := by
    simpa [ENNReal.toReal_ofReal hp.le] using hf.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

private lemma norm_sq_Lp_eq_integral {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (g : Lp E 2 μ) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have hg2 : MemLp (g : α → E) (ENNReal.ofReal 2) μ := by simpa using Lp.memLp g
  have h := eLpNorm_rpow_eq_ofReal_integral_norm (p := 2) zero_lt_two hg2
  have hp : (eLpNorm (g : α → E) 2 μ) ^ (2 : ℕ) = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    rw [← ENNReal.rpow_natCast]; convert h using 2 <;> simp
  rw [Lp.norm_def, ← ENNReal.toReal_pow, hp,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma memLp_and_integral_rpow_le_of_tendsto_L2 {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {u : ℕ → α → E} {g : Lp E 2 μ} {p C : ℝ}
    (hp : 2 ≤ p) (hC : 0 ≤ C) (hu : ∀ n, MemLp (u n) (ENNReal.ofReal p) μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (u n - ⇑g) 2 μ) atTop (𝓝 0))
    (hbd : ∀ n, ∫ x, ‖u n x‖ ^ p ∂μ ≤ C) :
    MemLp g (ENNReal.ofReal p) μ ∧ ∫ x, ‖g x‖ ^ p ∂μ ≤ C := by
  have hp_pos : 0 < p := by linarith
  have h_im : TendstoInMeasure μ u atTop ⇑g :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hlim
  have heLp_each (n : ℕ) : eLpNorm (u n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C ^ (1 / p)) := by
    have hrp : (eLpNorm (u n) (ENNReal.ofReal p) μ) ^ p ≤ ENNReal.ofReal C := by
      rw [eLpNorm_rpow_eq_ofReal_integral_norm hp_pos (hu n)]
      exact ENNReal.ofReal_le_ofReal (hbd n)
    have h1 := ENNReal.rpow_le_rpow hrp (one_div_nonneg.mpr hp_pos.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hC (one_div_nonneg.mpr hp_pos.le)] at h1
  have hg_eLp : eLpNorm g (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C ^ (1 / p)) :=
    eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall heLp_each) h_im
      (fun n ↦ (hu n).aestronglyMeasurable)
  have hg_mem : MemLp g (ENNReal.ofReal p) μ :=
    memLp_iff.mpr (hg_eLp.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hg_mem, ?_⟩
  have hrp := ENNReal.rpow_le_rpow hg_eLp hp_pos.le
  rw [eLpNorm_rpow_eq_ofReal_integral_norm hp_pos hg_mem,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC _) hp_pos.le,
    ← Real.rpow_mul hC, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hrp
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hrp

private lemma integrable_sub_natCast_rpow_poissonMeasure (r : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun n : ℕ ↦ |(n : ℝ) - (r : ℝ)| ^ p) (poissonMeasure r) := by
  have hint_n := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (by linarith : 0 ≤ p)
  refine ((hint_n.add (integrable_const ((r : ℝ) ^ p))).const_mul ((2 : ℝ) ^ (p - 1))).mono'
    Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  calc |(n : ℝ) - (r : ℝ)| ^ p
      ≤ (|(n : ℝ)| + |(r : ℝ)|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) (by linarith)
    _ ≤ (2 : ℝ) ^ (p - 1) * (|(n : ℝ)| ^ p + |(r : ℝ)| ^ p) :=
        rpow_add_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) hp
    _ = (2 : ℝ) ^ (p - 1) * ((n : ℝ) ^ p + (r : ℝ) ^ p) := by
        rw [abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (NNReal.coe_nonneg r)]

private lemma integral_sub_poissonMeasure_le_of_le_one {r : ℝ≥0} (hr : r ≤ 1) {p : ℝ} (hp : 1 ≤ p) :
    ∫ n : ℕ, |(n : ℝ) - (r : ℝ)| ^ p ∂poissonMeasure r ≤ poissonMomentUnitConst p * (r : ℝ) := by
  have hp_pos : 0 < p := by linarith
  have hhr : (r : ℝ) ≤ 1 := hr
  have h1_int := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure 1 hp_pos.le
  have h1_sum :
      Summable fun n : ℕ ↦ Real.exp (-1) * (1 : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ) ^ p := by
    have h := (integrable_poissonMeasure_iff (r := (1 : ℝ≥0))
      (f := fun n : ℕ ↦ (n : ℝ) ^ p)).mp h1_int
    refine h.congr fun n ↦ ?_
    simp [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) p)]
  have hr_sum : Summable fun n : ℕ ↦
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) * |(n : ℝ) - (r : ℝ)| ^ p := by
    have h := (integrable_poissonMeasure_iff (r := r)
      (f := fun n : ℕ ↦ |(n : ℝ) - (r : ℝ)| ^ p)).mp
      (integrable_sub_natCast_rpow_poissonMeasure r hp)
    refine h.congr fun n ↦ ?_
    simp [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  have hterm0 :
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ) *
          |((0 : ℕ) : ℝ) - (r : ℝ)| ^ p ≤ (r : ℝ) := by
    simp only [Nat.cast_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      zero_sub, abs_neg, abs_of_nonneg (NNReal.coe_nonneg r)]
    have hexp : Real.exp (-(r : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr r.2)
    have hrp : (r : ℝ) ^ p ≤ (r : ℝ) := by
      rcases eq_or_lt_of_le (NNReal.coe_nonneg r) with hr0 | hrpos
      · rw [← hr0, Real.zero_rpow hp_pos.ne']
      · calc (r : ℝ) ^ p ≤ (r : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hrpos hhr hp
          _ = r := Real.rpow_one _
    calc Real.exp (-(r : ℝ)) * (r : ℝ) ^ p ≤ 1 * (r : ℝ) ^ p :=
          mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg r.2 p)
      _ ≤ r := by linarith
  have hterm_succ (k : ℕ) :
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) *
          |((k + 1 : ℕ) : ℝ) - (r : ℝ)| ^ p ≤
        (r : ℝ) * Real.exp 1 *
          (Real.exp (-1) * (1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) *
            ((k + 1 : ℕ) : ℝ) ^ p) := by
    have hexp : Real.exp (-(r : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr r.2)
    have hrpow : (r : ℝ) ^ (k + 1) ≤ (r : ℝ) := by
      rw [pow_succ']
      exact mul_le_of_le_one_right r.2 (pow_le_one₀ r.2 hhr)
    have hdiff_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) - (r : ℝ) := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
    have hdiff_le : |((k + 1 : ℕ) : ℝ) - (r : ℝ)| ^ p ≤ ((k + 1 : ℕ) : ℝ) ^ p := by
      rw [abs_of_nonneg hdiff_nn]
      exact Real.rpow_le_rpow hdiff_nn (sub_le_self _ r.2) hp_pos.le
    have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
    have hcoeff : Real.exp (-(r : ℝ)) * (r : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤
        (r : ℝ) * Real.exp 1 *
          (Real.exp (-1) * (1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      have h1 : Real.exp 1 * Real.exp (-1) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hmul : Real.exp (-(r : ℝ)) * (r : ℝ) ^ (k + 1) ≤ (r : ℝ) := by
        simpa using mul_le_mul hexp hrpow (pow_nonneg r.2 _) zero_le_one
      calc Real.exp (-(r : ℝ)) * (r : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)
          ≤ (r : ℝ) / ((k + 1).factorial : ℝ) :=
            div_le_div_of_nonneg_right hmul hfac_pos.le
        _ = (r : ℝ) * (Real.exp 1 * Real.exp (-1)) * (1 : ℝ) ^ (k + 1) /
              ((k + 1).factorial : ℝ) := by
            rw [h1, one_pow, mul_one, mul_one]
        _ = (r : ℝ) * Real.exp 1 *
              (Real.exp (-1) * (1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
            ring
    calc Real.exp (-(r : ℝ)) * (r : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) *
          |((k + 1 : ℕ) : ℝ) - (r : ℝ)| ^ p
        ≤ ((r : ℝ) * Real.exp 1 *
            (Real.exp (-1) * (1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ))) *
            ((k + 1 : ℕ) : ℝ) ^ p :=
          mul_le_mul hcoeff hdiff_le (Real.rpow_nonneg (abs_nonneg _) p) (by positivity)
      _ = (r : ℝ) * Real.exp 1 *
            (Real.exp (-1) * (1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) *
              ((k + 1 : ℕ) : ℝ) ^ p) := by
          ring
  have htail_sum :
      Summable fun k : ℕ ↦ Real.exp (-1) * (1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) *
        ((k + 1 : ℕ) : ℝ) ^ p := (summable_nat_add_iff 1).mpr h1_sum
  have htail_le :
      (∑' k : ℕ, Real.exp (-(r : ℝ)) * (r : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) *
          |((k + 1 : ℕ) : ℝ) - (r : ℝ)| ^ p) ≤
        (r : ℝ) * Real.exp 1 * ∫ n : ℕ, (n : ℝ) ^ p ∂poissonMeasure 1 := by
    have hts := ((summable_nat_add_iff 1).mpr hr_sum).tsum_le_tsum hterm_succ
      (htail_sum.mul_left ((r : ℝ) * Real.exp 1))
    rw [tsum_mul_left] at hts
    have h1eq : (∑' k : ℕ, Real.exp (-1) * (1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) *
        ((k + 1 : ℕ) : ℝ) ^ p) = ∫ n : ℕ, (n : ℝ) ^ p ∂poissonMeasure 1 := by
      have hsplit := h1_sum.tsum_eq_zero_add
      have h0 : Real.exp (-1) * (1 : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ) * ((0 : ℕ) : ℝ) ^ p = 0 := by
        simp [Real.zero_rpow hp_pos.ne']
      rw [h0, zero_add] at hsplit
      rw [← hsplit, integral_poissonMeasure 1 (fun n : ℕ ↦ (n : ℝ) ^ p)]
      refine tsum_congr fun n ↦ by simp [smul_eq_mul]
    exact hts.trans_eq (congrArg _ h1eq)
  rw [integral_poissonMeasure r (fun n : ℕ ↦ |(n : ℝ) - (r : ℝ)| ^ p)]
  simp only [smul_eq_mul]
  rw [hr_sum.tsum_eq_zero_add]
  calc Real.exp (-(r : ℝ)) * (r : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ) *
          |((0 : ℕ) : ℝ) - (r : ℝ)| ^ p +
        ∑' k : ℕ, Real.exp (-(r : ℝ)) * (r : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) *
          |((k + 1 : ℕ) : ℝ) - (r : ℝ)| ^ p
      ≤ (r : ℝ) + (r : ℝ) * Real.exp 1 * ∫ n : ℕ, (n : ℝ) ^ p ∂poissonMeasure 1 :=
        add_le_add hterm0 htail_le
    _ = poissonMomentUnitConst p * (r : ℝ) := by
        rw [poissonMomentUnitConst_def]; ring

private lemma integral_sub_poissonMeasure_le (r : ℝ≥0) {p : ℝ} (hp : 2 ≤ p) :
    ∫ n : ℕ, |(n : ℝ) - (r : ℝ)| ^ p ∂poissonMeasure r ≤
      hilbertRosenthalConst p ^ p * (r : ℝ) ^ (p / 2) +
        hilbertRosenthalConst p ^ 2 * poissonMomentUnitConst p * (r : ℝ) := by
  have hR_one := one_le_hilbertRosenthalConst hp
  have hR_sq : 1 ≤ hilbertRosenthalConst p ^ 2 := by nlinarith
  rcases le_or_gt r 1 with hr | hr
  · have h1 := integral_sub_poissonMeasure_le_of_le_one hr (one_le_two.trans hp)
    have h2 : poissonMomentUnitConst p * (r : ℝ) ≤
        hilbertRosenthalConst p ^ 2 * poissonMomentUnitConst p * (r : ℝ) := by
      have : 0 ≤ poissonMomentUnitConst p * (r : ℝ) :=
        mul_nonneg (poissonMomentUnitConst_pos p).le r.2
      nlinarith
    have h3 : 0 ≤ hilbertRosenthalConst p ^ p * (r : ℝ) ^ (p / 2) :=
      mul_nonneg (Real.rpow_nonneg (hilbertRosenthalConst_nonneg p) p)
        (Real.rpow_nonneg r.2 (p / 2))
    linarith
  · let m : ℕ := ⌈(r : ℝ)⌉₊
    have hm_pos : 0 < m := Nat.ceil_pos.mpr (lt_trans zero_lt_one hr)
    let q : ℝ≥0 := r / m
    have hq_le : q ≤ 1 := by
      rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_one]
      exact (div_le_one (Nat.cast_pos.mpr hm_pos)).mpr (Nat.le_ceil (r : ℝ))
    have hmq : (m : ℝ≥0) * q = r := mul_div_cancel₀ r (Nat.cast_ne_zero.mpr hm_pos.ne')
    have hmq_r : (m : ℝ) * (q : ℝ) = (r : ℝ) := by exact_mod_cast hmq
    let P := Measure.pi (fun _ : Fin m ↦ poissonMeasure q)
    let K : Fin m → (Fin m → ℕ) → ℝ := fun j x ↦ (x j : ℝ) - (q : ℝ)
    have hK_ind : iIndepFun K P :=
      (iIndepFun_pi (μ := fun _ : Fin m ↦ poissonMeasure q) (X := fun _ (n : ℕ) ↦ (n : ℝ) - q)
        fun _ ↦ Measurable.of_discrete.aemeasurable)
    have hmp (j : Fin m) : MeasurePreserving (fun x : Fin m → ℕ ↦ x j) P (poissonMeasure q) :=
      measurePreserving_eval (fun _ : Fin m ↦ poissonMeasure q) j
    have hK_mean (j : Fin m) : ∫ x, K j x ∂P = 0 := by
      change ∫ x, (fun n : ℕ ↦ (n : ℝ) - (q : ℝ)) (x j) ∂P = 0
      rw [← integral_map (hmp j).aemeasurable
          (f := fun n : ℕ ↦ (n : ℝ) - (q : ℝ)) Measurable.of_discrete.aestronglyMeasurable,
        (hmp j).map_eq, integral_sub ((integrable_natCast_rpow_poissonMeasure q zero_le_one).congr
          (Eventually.of_forall fun n ↦ by simp)) (integrable_const _),
        integral_natCast_poissonMeasure, integral_const, probReal_univ, one_smul, sub_self]
    have hK_Lp (j : Fin m) : MemLp (K j) (ENNReal.ofReal p) P := by
      have hp0 : ENNReal.ofReal p ≠ 0 := by simp [show 0 < p by linarith]
      have hm_q :
          MemLp (fun n : ℕ ↦ (n : ℝ) - (q : ℝ)) (ENNReal.ofReal p) (poissonMeasure q) := by
        rw [← integrable_norm_rpow_iff Measurable.of_discrete.aestronglyMeasurable hp0
          ENNReal.ofReal_ne_top]
        simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (show 0 ≤ p by linarith)] using
          integrable_sub_natCast_rpow_poissonMeasure q (one_le_two.trans hp)
      exact hm_q.comp_measurePreserving (hmp j)
    have hK_L2 (j : Fin m) : ∫ x, ‖K j x‖ ^ 2 ∂P = (q : ℝ) := by
      change ∫ x, (fun n : ℕ ↦ ‖(n : ℝ) - (q : ℝ)‖ ^ 2) (x j) ∂P = (q : ℝ)
      rw [← integral_map (hmp j).aemeasurable
          (f := fun n : ℕ ↦ ‖(n : ℝ) - (q : ℝ)‖ ^ 2) Measurable.of_discrete.aestronglyMeasurable,
        (hmp j).map_eq]
      have hvar := variance_natCast_poissonMeasure q
      rw [variance_eq_integral Measurable.of_discrete.aemeasurable,
        integral_natCast_poissonMeasure] at hvar
      simpa [Real.norm_eq_abs, sq_abs] using hvar
    have hK_Lp_bd (j : Fin m) : ∫ x, ‖K j x‖ ^ p ∂P ≤ poissonMomentUnitConst p * (q : ℝ) := by
      change ∫ x, (fun n : ℕ ↦ ‖(n : ℝ) - (q : ℝ)‖ ^ p) (x j) ∂P ≤ _
      rw [← integral_map (hmp j).aemeasurable
          (f := fun n : ℕ ↦ ‖(n : ℝ) - (q : ℝ)‖ ^ p) Measurable.of_discrete.aestronglyMeasurable,
        (hmp j).map_eq]
      simpa [Real.norm_eq_abs] using
        integral_sub_poissonMeasure_le_of_le_one hq_le (one_le_two.trans hp)
    have hros := integral_norm_pow_sum_le_hilbert_rosenthal (H := ℝ) (s := Finset.univ)
      hp hK_ind (fun j _ ↦ hK_mean j) (fun j _ ↦ hK_Lp j)
    rw [← hilbertRosenthalConst_rpow hp, ← hilbertRosenthalConst_sq hp] at hros
    have hmap_sum : P.map (fun x : Fin m → ℕ ↦ ∑ j : Fin m, x j) = poissonMeasure r := by
      convert TauCeti.Probability.map_sum_pi_poissonMeasure (fun _ : Fin m ↦ q)
      simp [hmq]
    have hlhs :
        ∫ x, ‖∑ j : Fin m, K j x‖ ^ p ∂P = ∫ n : ℕ, |(n : ℝ) - (r : ℝ)| ^ p ∂poissonMeasure r := by
      have hsum_eq : (fun x : Fin m → ℕ ↦ ‖∑ j : Fin m, K j x‖ ^ p) =
          fun x ↦ (fun n : ℕ ↦ |(n : ℝ) - (r : ℝ)| ^ p) (∑ j : Fin m, x j) := by
        ext x
        simp only [K, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hmq_r, Real.norm_eq_abs]
        push_cast; rfl
      rw [hsum_eq, ← integral_map (φ := fun x : Fin m → ℕ ↦ ∑ j : Fin m, x j)
        (f := fun n : ℕ ↦ |(n : ℝ) - (r : ℝ)| ^ p)
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable, hmap_sum]
    rw [hlhs] at hros
    have h1_sum : ∑ j : Fin m, ∫ x, ‖K j x‖ ^ 2 ∂P = (r : ℝ) := by
      simp_rw [hK_L2]
      simp [Finset.sum_const, nsmul_eq_mul, hmq_r]
    have h2_sum : ∑ j : Fin m, ∫ x, ‖K j x‖ ^ p ∂P ≤ poissonMomentUnitConst p * (r : ℝ) := by
      calc ∑ j : Fin m, ∫ x, ‖K j x‖ ^ p ∂P
          ≤ ∑ _j : Fin m, poissonMomentUnitConst p * (q : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ hK_Lp_bd j
        _ = poissonMomentUnitConst p * (r : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [mul_left_comm, hmq_r]
    rw [h1_sum] at hros
    refine hros.trans ?_
    rw [mul_assoc (hilbertRosenthalConst p ^ 2)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h2_sum (sq_nonneg _))

end

/-! ### Elementary `SimpleFunc` integral on `ℓ.poissonLaw` and `L²` extension -/

section

variable {L H : Type*} [MeasurableSpace L] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]

private lemma isPoissonRandomMeasure_poissonLaw (ℓ : Measure L) [SigmaFinite ℓ] :
    IsPoissonRandomMeasure ℓ.poissonLaw id ℓ :=
  isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
    Measure.laplaceFunctional_poissonLaw ℓ hf

private lemma map_eq_poissonLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure L} {ℓ : Measure L} [SigmaFinite ℓ] (h : IsPoissonRandomMeasure P N ℓ) :
    P.map N = ℓ.poissonLaw := by
  simpa only [Measure.map_id] using (h.identDistrib (isPoissonRandomMeasure_poissonLaw ℓ)).map_eq

private lemma prm_ae_eq_zero_of_measure_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure L} {ℓ : Measure L} (h : IsPoissonRandomMeasure P N ℓ)
    {A : Set L} (hAm : MeasurableSet A) (hA0 : ℓ A = 0) :
    ∀ᵐ ω ∂P, N ω A = 0 := by
  have hlaw := h.hasLaw hAm (by simp [hA0])
  rw [hA0, ENNReal.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero,
    Measure.map_dirac] at hlaw
  rw [ae_iff]
  have hmeas : MeasurableSet ({x : ℝ≥0∞ | x ≠ 0}) := (measurableSet_singleton (0 : ℝ≥0∞)).compl
  have hme : Measurable fun ω ↦ N ω A := (Measure.measurable_coe hAm).comp h.measurable
  have h1 : P {ω | N ω A ≠ 0} = (P.map fun ω ↦ N ω A) {x | x ≠ 0} := by
    rw [Measure.map_apply hme hmeas]; rfl
  rw [h1, hlaw.map_eq, Measure.dirac_apply' _ hmeas]
  simp

private def simplePoissonInt (ℓ : Measure L) (s : SimpleFunc L H) (θ : Measure L) : H :=
  let _ : DecidableEq H := Classical.decEq H
  ∑ v ∈ s.range.erase 0, ((θ (s ⁻¹' {v})).toReal - (ℓ (s ⁻¹' {v})).toReal) • v

private lemma ae_count_eq_natCast {ℓ : Measure L} [SigmaFinite ℓ] {A : Set L}
    (hAm : MeasurableSet A) (hAℓ : ℓ A < ⊤) :
    (fun θ : Measure L ↦ ((θ A).toReal - (ℓ A).toReal)) =ᵐ[ℓ.poissonLaw]
      fun θ : Measure L ↦ ((⌊(θ A).toNNReal⌋₊ : ℝ) - ((ℓ A).toNNReal : ℝ)) := by
  have hprm := isPoissonRandomMeasure_poissonLaw ℓ
  filter_upwards [hprm.ae_natCast_natFloor_eq hAm hAℓ, hprm.ae_lt_top hAm hAℓ] with θ hfl hlt
  have htoR : (θ A).toReal = (⌊(θ A).toNNReal⌋₊ : ℝ) := by
    have := congrArg ENNReal.toReal hfl.symm
    simpa [ENNReal.toReal_natCast] using this
  rw [htoR]
  rfl

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] in
private lemma integral_norm_rpow_simpleFunc (ℓ : Measure L) [DecidableEq H] (s : SimpleFunc L H)
    {q : ℝ} (hq : 0 < q) (hs : MemLp s (ENNReal.ofReal q) ℓ) :
    ∫ x, ‖s x‖ ^ q ∂ℓ = ∑ v ∈ s.range.erase 0, (ℓ (s ⁻¹' {v})).toReal * ‖v‖ ^ q := by
  have hpt (x : L) :
      ‖s x‖ ^ q = ∑ v ∈ s.range.erase 0, (s ⁻¹' {v}).indicator (fun _ ↦ ‖v‖ ^ q) x := by
    by_cases hsx : s x = 0
    · simp only [hsx, norm_zero, Real.zero_rpow hq.ne']
      symm; refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [Set.indicator_of_notMem]
      intro hmem; exact (Finset.mem_erase.mp hv).1 (hsx ▸ hmem.symm)
    · have hmem : s x ∈ s.range.erase 0 := Finset.mem_erase.mpr ⟨hsx, s.mem_range_self x⟩
      symm; rw [Finset.sum_eq_single (s x)]
      · rw [Set.indicator_of_mem rfl]
      · intro v _ hvne
        rw [Set.indicator_of_notMem]
        intro hx; exact hvne hx.symm
      · intro hnot; exact absurd hmem hnot
  have hfin (v : H) (hv : v ∈ s.range.erase 0) : ℓ (s ⁻¹' {v}) < ⊤ :=
    SimpleFunc.measure_preimage_lt_top_of_memLp (by simp [hq]) ENNReal.ofReal_ne_top s hs
      v (Finset.mem_erase.mp hv).1
  have hint (v : H) (hv : v ∈ s.range.erase 0) :
      Integrable ((s ⁻¹' {v}).indicator fun _ ↦ ‖v‖ ^ q) ℓ :=
    (integrableOn_const (hfin v hv).ne).integrable_indicator (s.measurableSet_fiber v)
  simp_rw [hpt]
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [integral_indicator (s.measurableSet_fiber v), integral_const,
    measureReal_restrict_apply_univ, Measure.real, smul_eq_mul]

private lemma simplePoissonInt_memLp_and_moments {ℓ : Measure L} [SigmaFinite ℓ]
    {s : SimpleFunc L H} (hs2 : MemLp s 2 ℓ) {p : ℝ} (hp : 2 ≤ p)
    (hsp : MemLp s (ENNReal.ofReal p) ℓ) :
    MemLp (simplePoissonInt ℓ s) (ENNReal.ofReal p) ℓ.poissonLaw ∧
      ∫ θ, simplePoissonInt ℓ s θ ∂ℓ.poissonLaw = 0 ∧
      ∫ θ, ‖simplePoissonInt ℓ s θ‖ ^ 2 ∂ℓ.poissonLaw = ∫ x, ‖s x‖ ^ 2 ∂ℓ ∧
      ∫ θ, ‖simplePoissonInt ℓ s θ‖ ^ p ∂ℓ.poissonLaw ≤
        hilbertPoissonLpConst p *
          (∫ x, ‖s x‖ ^ p ∂ℓ + (∫ x, ‖s x‖ ^ 2 ∂ℓ) ^ (p / 2)) := by
  classical
  have hprm := isPoissonRandomMeasure_poissonLaw ℓ
  have := hprm.isProbabilityMeasure
  let J := s.range.erase 0
  let A : J → Set L := fun v ↦ s ⁻¹' {v.1}
  have hAm (v : J) : MeasurableSet (A v) := s.measurableSet_fiber v.1
  have hAℓ (v : J) : ℓ (A v) < ⊤ :=
    SimpleFunc.measure_preimage_lt_top_of_memLp two_ne_zero ENNReal.ofNat_ne_top s hs2
      v.1 (Finset.mem_erase.mp v.2).1
  have hA_disj : Pairwise (Disjoint on A) := fun u v huv ↦
    Set.disjoint_left.mpr fun x h1 h2 ↦ huv (Subtype.ext (by
      have hu : s x = u.1 := h1
      have hv : s x = v.1 := h2
      exact hu.symm.trans hv))
  let X : J → Measure L → H := fun v θ ↦ ((θ (A v)).toReal - (ℓ (A v)).toReal) • v.1
  have hX_ind : iIndepFun X ℓ.poissonLaw := by
    have hind := hprm.iIndepFun_eval hAm hA_disj
    refine hind.comp (fun v (x : ℝ≥0∞) ↦ (x.toReal - (ℓ (A v)).toReal) • v.1) fun v ↦ ?_
    exact (continuous_id.smul continuous_const).measurable.comp
      (ENNReal.measurable_toReal.sub measurable_const)
  have hX_law (v : J) :
      HasLaw (fun θ : Measure L ↦ ⌊(θ (A v)).toNNReal⌋₊) (poissonMeasure (ℓ (A v)).toNNReal)
        ℓ.poissonLaw :=
    hprm.hasLaw_natFloor (hAm v) (hAℓ v)
  have hm_fl (v : J) : Measurable (fun θ : Measure L ↦ ⌊(θ (A v)).toNNReal⌋₊) :=
    Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe (hAm v)))
  have hX_ae (v : J) :
      X v =ᵐ[ℓ.poissonLaw]
        fun θ ↦ ((⌊(θ (A v)).toNNReal⌋₊ : ℝ) - ((ℓ (A v)).toNNReal : ℝ)) • v.1 :=
    (ae_count_eq_natCast (hAm v) (hAℓ v)).mono fun θ hθ ↦ by
      dsimp only [X]; dsimp only at hθ; rw [hθ]
  have hX_memLp (v : J) {q : ℝ} (hq : 1 ≤ q) : MemLp (X v) (ENNReal.ofReal q) ℓ.poissonLaw := by
    have hq_pos : 0 < q := by linarith
    have hq0 : ENNReal.ofReal q ≠ 0 := by simp [hq_pos]
    let r : ℝ≥0 := (ℓ (A v)).toNNReal
    let ψ : ℕ → H := fun n ↦ ((n : ℝ) - (r : ℝ)) • v.1
    have hψ_sm : StronglyMeasurable ψ :=
      (continuous_id.smul continuous_const).stronglyMeasurable.comp_measurable
        Measurable.of_discrete
    have hψ_int : Integrable (fun n : ℕ ↦ ‖ψ n‖ ^ q) (poissonMeasure r) := by
      have hnorm : (fun n : ℕ ↦ ‖ψ n‖ ^ q) = fun n : ℕ ↦ |(n : ℝ) - (r : ℝ)| ^ q * ‖v.1‖ ^ q := by
        ext n; simp [ψ, norm_smul, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
      rw [hnorm]
      exact (integrable_sub_natCast_rpow_poissonMeasure r hq).mul_const _
    have hψ_Lp : MemLp ψ (ENNReal.ofReal q) (poissonMeasure r) := by
      rw [← integrable_norm_rpow_iff hψ_sm.aestronglyMeasurable hq0 ENNReal.ofReal_ne_top]
      simpa [ENNReal.toReal_ofReal hq_pos.le] using hψ_int
    exact (hψ_Lp.comp_measurePreserving ((hX_law v).measurePreserving (hm_fl v))).ae_eq
      (hX_ae v).symm
  have hX_mean (v : J) : ∫ θ, X v θ ∂ℓ.poissonLaw = 0 := by
    let r : ℝ≥0 := (ℓ (A v)).toNNReal
    rw [integral_congr_ae (hX_ae v)]
    change ∫ θ, (fun n : ℕ ↦ ((n : ℝ) - (r : ℝ)) • v.1)
      (⌊(θ (A v)).toNNReal⌋₊) ∂ℓ.poissonLaw = 0
    rw [← integral_map (hm_fl v).aemeasurable
        (f := fun n : ℕ ↦ ((n : ℝ) - (r : ℝ)) • v.1)
        ((continuous_id.smul continuous_const).stronglyMeasurable.comp_measurable
          Measurable.of_discrete).aestronglyMeasurable,
      (hX_law v).map_eq, integral_smul_const,
      integral_sub ((TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one).congr
        (Eventually.of_forall fun n ↦ by simp)) (integrable_const _),
      integral_natCast_poissonMeasure, integral_const, probReal_univ, one_smul, sub_self, zero_smul]
  have hX_L2 (v : J) : ∫ θ, ‖X v θ‖ ^ 2 ∂ℓ.poissonLaw = (ℓ (A v)).toReal * ‖v.1‖ ^ 2 := by
    let r : ℝ≥0 := (ℓ (A v)).toNNReal
    have hsq_ae : (fun θ ↦ ‖X v θ‖ ^ 2) =ᵐ[ℓ.poissonLaw]
        fun θ ↦ ‖((⌊(θ (A v)).toNNReal⌋₊ : ℝ) - (r : ℝ)) • v.1‖ ^ 2 :=
      (hX_ae v).mono fun θ hθ ↦ by dsimp only; rw [hθ]
    rw [integral_congr_ae hsq_ae]
    change ∫ θ, (fun n : ℕ ↦ ‖((n : ℝ) - (r : ℝ)) • v.1‖ ^ 2)
      (⌊(θ (A v)).toNNReal⌋₊) ∂ℓ.poissonLaw = _
    rw [← integral_map (hm_fl v).aemeasurable
        (f := fun n : ℕ ↦ ‖((n : ℝ) - (r : ℝ)) • v.1‖ ^ 2)
        Measurable.of_discrete.aestronglyMeasurable,
      (hX_law v).map_eq]
    have hnorm : (fun n : ℕ ↦ ‖((n : ℝ) - (r : ℝ)) • v.1‖ ^ 2) =
        fun n : ℕ ↦ ((n : ℝ) - (r : ℝ)) ^ 2 * ‖v.1‖ ^ 2 := by
      ext n; simp [norm_smul, mul_pow]
    have hvar := variance_natCast_poissonMeasure r
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable,
      integral_natCast_poissonMeasure] at hvar
    rw [hnorm, integral_mul_const, hvar]
    simp only [r]
    rfl
  have hX_Lp_bd (v : J) :
      ∫ θ, ‖X v θ‖ ^ p ∂ℓ.poissonLaw ≤
        (hilbertRosenthalConst p ^ p * (ℓ (A v)).toReal ^ (p / 2) +
          hilbertRosenthalConst p ^ 2 * poissonMomentUnitConst p * (ℓ (A v)).toReal) *
            ‖v.1‖ ^ p := by
    let r : ℝ≥0 := (ℓ (A v)).toNNReal
    have hp_ae : (fun θ ↦ ‖X v θ‖ ^ p) =ᵐ[ℓ.poissonLaw]
        fun θ ↦ ‖((⌊(θ (A v)).toNNReal⌋₊ : ℝ) - (r : ℝ)) • v.1‖ ^ p :=
      (hX_ae v).mono fun θ hθ ↦ by dsimp only; rw [hθ]
    rw [integral_congr_ae hp_ae]
    change ∫ θ, (fun n : ℕ ↦ ‖((n : ℝ) - (r : ℝ)) • v.1‖ ^ p)
      (⌊(θ (A v)).toNNReal⌋₊) ∂ℓ.poissonLaw ≤ _
    rw [← integral_map (hm_fl v).aemeasurable
        (f := fun n : ℕ ↦ ‖((n : ℝ) - (r : ℝ)) • v.1‖ ^ p)
        Measurable.of_discrete.aestronglyMeasurable,
      (hX_law v).map_eq]
    have hnorm : (fun n : ℕ ↦ ‖((n : ℝ) - (r : ℝ)) • v.1‖ ^ p) =
        fun n : ℕ ↦ |(n : ℝ) - (r : ℝ)| ^ p * ‖v.1‖ ^ p := by
      ext n; simp [norm_smul, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
    rw [hnorm, integral_mul_const]
    have hr_eq : (r : ℝ) = (ℓ (A v)).toReal := rfl
    exact mul_le_mul_of_nonneg_right
      ((integral_sub_poissonMeasure_le r hp).trans_eq (by rw [hr_eq]))
      (Real.rpow_nonneg (norm_nonneg _) p)
  have hsum_eq : simplePoissonInt ℓ s = fun θ ↦ ∑ v : J, X v θ := by
    ext θ; exact (Finset.sum_coe_sort J (fun v ↦ ((θ (s ⁻¹' {v})).toReal -
      (ℓ (s ⁻¹' {v})).toReal) • v)).symm
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hmem : MemLp (simplePoissonInt ℓ s) (ENNReal.ofReal p) ℓ.poissonLaw := by
    rw [hsum_eq]; exact memLp_finsetSum Finset.univ fun v _ ↦ hX_memLp v hp1
  have hmean : ∫ θ, simplePoissonInt ℓ s θ ∂ℓ.poissonLaw = 0 := by
    rw [hsum_eq, integral_finsetSum Finset.univ fun v _ ↦ (hX_memLp v hp1).integrable
      (by simpa using ENNReal.ofReal_le_ofReal hp1)]
    exact Finset.sum_eq_zero fun v _ ↦ hX_mean v
  have hL2 : ∫ θ, ‖simplePoissonInt ℓ s θ‖ ^ 2 ∂ℓ.poissonLaw = ∫ x, ‖s x‖ ^ 2 ∂ℓ := by
    have hX2 (v : J) : MemLp (X v) 2 ℓ.poissonLaw := by simpa using hX_memLp v one_le_two
    rw [hsum_eq, hX_ind.integral_norm_sum_sq_eq_hilbert (fun v _ ↦ hX_mean v) (fun v _ ↦ hX2 v)]
    simp_rw [hX_L2]
    rw [Finset.sum_coe_sort J (fun v ↦ (ℓ (s ⁻¹' {v})).toReal * ‖v‖ ^ 2)]
    have hs2' : MemLp s (ENNReal.ofReal 2) ℓ := by simpa using hs2
    simpa [Real.rpow_two] using (integral_norm_rpow_simpleFunc ℓ s zero_lt_two hs2').symm
  refine ⟨hmem, hmean, hL2, ?_⟩
  have hros := integral_norm_pow_sum_le_hilbert_rosenthal (H := H) (s := Finset.univ)
    hp hX_ind (fun v _ ↦ hX_mean v) (fun v _ ↦ hX_memLp v hp1)
  have hsum_apply (θ : Measure L) : ∑ v : J, X v θ = simplePoissonInt ℓ s θ :=
    congrFun hsum_eq.symm θ
  simp_rw [hsum_apply] at hros
  rw [← hilbertRosenthalConst_rpow hp, ← hilbertRosenthalConst_sq hp] at hros
  let R := hilbertRosenthalConst p
  have hp_pos : 0 < p := by linarith
  have hsum2 : ∑ v : J, ∫ θ, ‖X v θ‖ ^ 2 ∂ℓ.poissonLaw = ∫ x, ‖s x‖ ^ 2 ∂ℓ := by
    simp_rw [hX_L2]
    rw [Finset.sum_coe_sort J (fun v ↦ (ℓ (s ⁻¹' {v})).toReal * ‖v‖ ^ 2)]
    have hs2' : MemLp s (ENNReal.ofReal 2) ℓ := by simpa using hs2
    simpa [Real.rpow_two] using (integral_norm_rpow_simpleFunc ℓ s zero_lt_two hs2').symm
  have hsump : ∑ v : J, (ℓ (A v)).toReal * ‖v.1‖ ^ p = ∫ x, ‖s x‖ ^ p ∂ℓ := by
    rw [Finset.sum_coe_sort J (fun v ↦ (ℓ (s ⁻¹' {v})).toReal * ‖v‖ ^ p)]
    exact (integral_norm_rpow_simpleFunc ℓ s hp_pos hsp).symm
  have hsuper : ∑ v : J, (ℓ (A v)).toReal ^ (p / 2) * ‖v.1‖ ^ p ≤
      (∫ x, ‖s x‖ ^ 2 ∂ℓ) ^ (p / 2) := by
    have hpt (v : J) :
        (ℓ (A v)).toReal ^ (p / 2) * ‖v.1‖ ^ p = ((ℓ (A v)).toReal * ‖v.1‖ ^ 2) ^ (p / 2) := by
      rw [Real.mul_rpow ENNReal.toReal_nonneg (sq_nonneg _), ← Real.rpow_natCast ‖v.1‖ 2,
        ← Real.rpow_mul (norm_nonneg _)]
      congr 2; ring
    simp_rw [hpt]
    refine (sum_rpow_le_rpow_sum (fun _ _ ↦ by positivity) (by linarith : 1 ≤ p / 2)).trans_eq ?_
    congr 1; simpa [hX_L2] using hsum2
  have hR_pos := hilbertRosenthalConst_pos hp
  have hRp_nn : 0 ≤ R ^ p := Real.rpow_nonneg hR_pos.le p
  have htail : ∑ v : J, ∫ θ, ‖X v θ‖ ^ p ∂ℓ.poissonLaw ≤
      R ^ p * (∫ x, ‖s x‖ ^ 2 ∂ℓ) ^ (p / 2) +
        R ^ 2 * poissonMomentUnitConst p * ∫ x, ‖s x‖ ^ p ∂ℓ := by
    calc ∑ v : J, ∫ θ, ‖X v θ‖ ^ p ∂ℓ.poissonLaw
        ≤ ∑ v : J, (R ^ p * (ℓ (A v)).toReal ^ (p / 2) +
            R ^ 2 * poissonMomentUnitConst p * (ℓ (A v)).toReal) * ‖v.1‖ ^ p :=
          Finset.sum_le_sum fun v _ ↦ hX_Lp_bd v
      _ = R ^ p * (∑ v : J, (ℓ (A v)).toReal ^ (p / 2) * ‖v.1‖ ^ p) +
            R ^ 2 * poissonMomentUnitConst p * (∑ v : J, (ℓ (A v)).toReal * ‖v.1‖ ^ p) := by
          simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ ≤ R ^ p * (∫ x, ‖s x‖ ^ 2 ∂ℓ) ^ (p / 2) +
            R ^ 2 * poissonMomentUnitConst p * ∫ x, ‖s x‖ ^ p ∂ℓ := by
          rw [hsump]
          gcongr
  have hRp2 : R ^ 2 * R ^ p = R ^ (p + 2) := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR_pos]; congr 1; ring
  have hC1 : R ^ p + R ^ (p + 2) ≤ hilbertPoissonLpConst p := by
    rw [hilbertPoissonLpConst_def]
    linarith [mul_nonneg (pow_nonneg hR_pos.le 4) (poissonMomentUnitConst_pos p).le]
  have hC2 : R ^ 4 * poissonMomentUnitConst p ≤ hilbertPoissonLpConst p := by
    rw [hilbertPoissonLpConst_def]
    linarith [Real.rpow_nonneg hR_pos.le p, Real.rpow_nonneg hR_pos.le (p + 2)]
  calc ∫ θ, ‖simplePoissonInt ℓ s θ‖ ^ p ∂ℓ.poissonLaw
      ≤ R ^ p * (∫ x, ‖s x‖ ^ 2 ∂ℓ) ^ (p / 2) +
          R ^ 2 * (R ^ p * (∫ x, ‖s x‖ ^ 2 ∂ℓ) ^ (p / 2) +
            R ^ 2 * poissonMomentUnitConst p * ∫ x, ‖s x‖ ^ p ∂ℓ) := by
        rw [hsum2] at hros
        exact hros.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (sq_nonneg R)))
    _ = (R ^ p + R ^ (p + 2)) * (∫ x, ‖s x‖ ^ 2 ∂ℓ) ^ (p / 2) +
          (R ^ 4 * poissonMomentUnitConst p) * ∫ x, ‖s x‖ ^ p ∂ℓ := by
        rw [mul_add]; simp only [← mul_assoc]; rw [hRp2]; ring
    _ ≤ hilbertPoissonLpConst p * (∫ x, ‖s x‖ ^ 2 ∂ℓ) ^ (p / 2) +
          hilbertPoissonLpConst p * ∫ x, ‖s x‖ ^ p ∂ℓ := by
        have hI2 : 0 ≤ (∫ x, ‖s x‖ ^ 2 ∂ℓ) ^ (p / 2) :=
          Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _
        have hIp : 0 ≤ ∫ x, ‖s x‖ ^ p ∂ℓ :=
          integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
        exact add_le_add (mul_le_mul_of_nonneg_right hC1 hI2) (mul_le_mul_of_nonneg_right hC2 hIp)
    _ = hilbertPoissonLpConst p * (∫ x, ‖s x‖ ^ p ∂ℓ + (∫ x, ‖s x‖ ^ 2 ∂ℓ) ^ (p / 2)) := by
        ring

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] in
private lemma simplePoissonInt_ae_lincomb {ℓ : Measure L} [SigmaFinite ℓ]
    {f g h : SimpleFunc L H} (hf : MemLp f 2 ℓ) (hg : MemLp g 2 ℓ) (hh : MemLp h 2 ℓ)
    (a b : ℝ) (hae : (fun x ↦ a • f x + b • g x) =ᵐ[ℓ] h) :
    (fun θ ↦ a • simplePoissonInt ℓ f θ + b • simplePoissonInt ℓ g θ) =ᵐ[ℓ.poissonLaw]
      simplePoissonInt ℓ h := by
  classical
  have hprm := isPoissonRandomMeasure_poissonLaw ℓ
  let S : Finset (H × H × H) := (f.range ×ˢ (g.range ×ˢ h.range)).erase (0, 0, 0)
  let C : H × H × H → Set L := fun t ↦ f ⁻¹' {t.1} ∩ (g ⁻¹' {t.2.1} ∩ h ⁻¹' {t.2.2})
  have hCm (t : H × H × H) : MeasurableSet (C t) :=
    (f.measurableSet_fiber t.1).inter
      ((g.measurableSet_fiber t.2.1).inter (h.measurableSet_fiber t.2.2))
  have hCℓ (t : H × H × H) (ht : t ∈ S) : ℓ (C t) < ⊤ := by
    have hne := (Finset.mem_erase.mp ht).1
    rcases ne_or_eq t.1 0 with h1 | h1
    · exact (measure_mono Set.inter_subset_left).trans_lt
        (SimpleFunc.measure_preimage_lt_top_of_memLp two_ne_zero ENNReal.ofNat_ne_top f hf t.1 h1)
    · rcases ne_or_eq t.2.1 0 with h2 | h2
      · exact (measure_mono (Set.inter_subset_right.trans Set.inter_subset_left)).trans_lt
          (SimpleFunc.measure_preimage_lt_top_of_memLp two_ne_zero ENNReal.ofNat_ne_top g hg
            t.2.1 h2)
      · have h3 : t.2.2 ≠ 0 := fun h3 ↦ hne (Prod.ext h1 (Prod.ext h2 h3))
        exact (measure_mono (Set.inter_subset_right.trans Set.inter_subset_right)).trans_lt
          (SimpleFunc.measure_preimage_lt_top_of_memLp two_ne_zero ENNReal.ofNat_ne_top h hh
            t.2.2 h3)
  have hC_disj : Pairwise (Disjoint on C) := fun t₁ t₂ hne ↦
    Set.disjoint_left.mpr fun x h1 h2 ↦ hne (Prod.ext (h1.1.symm.trans h2.1)
      (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2)))
  have hexpand {u : SimpleFunc L H} (hu : MemLp u 2 ℓ) (proj : H × H × H → H)
      (hsub : ∀ t ∈ S, proj t ∈ u.range)
      (hfib : ∀ (v : H), v ∈ u.range.erase 0 →
        u ⁻¹' {v} = ⋃ t ∈ S.filter (fun t ↦ proj t = v), C t) :
      simplePoissonInt ℓ u =ᵐ[ℓ.poissonLaw]
        fun θ : Measure L ↦ ∑ t ∈ S, ((θ (C t)).toReal - (ℓ (C t)).toReal) • proj t := by
    have hfin_u : ∀ v ∈ u.range.erase 0, ∀ᵐ θ ∂ℓ.poissonLaw, θ (u ⁻¹' {v}) < ⊤ := fun v hv ↦
      hprm.ae_lt_top (u.measurableSet_fiber v)
        (SimpleFunc.measure_preimage_lt_top_of_memLp two_ne_zero ENNReal.ofNat_ne_top u hu
          v (Finset.mem_erase.mp hv).1)
    have hfin_C : ∀ t ∈ S, ∀ᵐ θ ∂ℓ.poissonLaw, θ (C t) < ⊤ := fun t ht ↦
      hprm.ae_lt_top (hCm t) (hCℓ t ht)
    filter_upwards [(eventually_all_finset (u.range.erase 0)).mpr hfin_u,
      (eventually_all_finset S).mpr hfin_C] with θ hθu hθC
    have hterm (v : H) (hv : v ∈ u.range.erase 0) :
        ((θ (u ⁻¹' {v})).toReal - (ℓ (u ⁻¹' {v})).toReal) • v =
          ∑ t ∈ S.filter (fun t ↦ proj t = v), ((θ (C t)).toReal - (ℓ (C t)).toReal) • proj t := by
      have hdisj : PairwiseDisjoint (↑(S.filter (fun t ↦ proj t = v)) : Set (H × H × H)) C :=
        fun _ _ _ _ hne ↦ hC_disj hne
      have hθm : θ (u ⁻¹' {v}) = ∑ t ∈ S.filter (fun t ↦ proj t = v), θ (C t) := by
        rw [hfib v hv, measure_biUnion_finset hdisj fun t _ ↦ hCm t]
      have hℓm : ℓ (u ⁻¹' {v}) = ∑ t ∈ S.filter (fun t ↦ proj t = v), ℓ (C t) := by
        rw [hfib v hv, measure_biUnion_finset hdisj fun t _ ↦ hCm t]
      rw [hθm, hℓm, ENNReal.toReal_sum (fun t ht ↦ (hθC t (Finset.mem_filter.mp ht).1).ne),
        ENNReal.toReal_sum (fun t ht ↦ (hCℓ t (Finset.mem_filter.mp ht).1).ne),
        ← Finset.sum_sub_distrib, Finset.sum_smul]
      exact Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
    dsimp only [simplePoissonInt]
    rw [Finset.sum_congr rfl hterm]
    let S' := S.filter (fun t ↦ proj t ≠ 0)
    have hfib_eq :
        ∑ v ∈ u.range.erase 0,
            ∑ t ∈ S.filter (fun t ↦ proj t = v),
              ((θ (C t)).toReal - (ℓ (C t)).toReal) • proj t =
          ∑ v ∈ u.range.erase 0,
            ∑ t ∈ S'.filter (fun t ↦ proj t = v),
              ((θ (C t)).toReal - (ℓ (C t)).toReal) • proj t := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      congr 1; ext t; simp only [Finset.mem_filter, S']
      exact ⟨fun ⟨ht, htv⟩ ↦ ⟨⟨ht, htv ▸ (Finset.mem_erase.mp hv).1⟩, htv⟩,
        fun ⟨⟨ht, _⟩, htv⟩ ↦ ⟨ht, htv⟩⟩
    rw [hfib_eq, Finset.sum_fiberwise_of_maps_to (fun t ht ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ht).2,
        hsub t (Finset.mem_filter.mp ht).1⟩)]
    refine Finset.sum_subset (Finset.filter_subset _ S) fun t ht hnot ↦ ?_
    have hp0 : proj t = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨ht, hne⟩)
    simp [hp0]
  have hfib1 : ∀ v ∈ f.range.erase 0,
      f ⁻¹' {v} = ⋃ t ∈ S.filter (fun t ↦ t.1 = v), C t := fun v hv ↦ by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, C, Set.mem_inter_iff,
      Finset.mem_filter, S, Finset.mem_erase, Finset.mem_product]
    refine ⟨fun hx ↦ ⟨(f x, g x, h x),
      ⟨⟨fun h0 ↦ (Finset.mem_erase.mp hv).1 (hx ▸ congrArg Prod.fst h0), f.mem_range_self x,
        g.mem_range_self x, h.mem_range_self x⟩, hx⟩, rfl, rfl, rfl⟩,
      fun ⟨_, ⟨_, h1⟩, hx, _⟩ ↦ hx.trans h1⟩
  have hfib2 : ∀ v ∈ g.range.erase 0,
      g ⁻¹' {v} = ⋃ t ∈ S.filter (fun t ↦ t.2.1 = v), C t := fun v hv ↦ by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, C, Set.mem_inter_iff,
      Finset.mem_filter, S, Finset.mem_erase, Finset.mem_product]
    refine ⟨fun hx ↦ ⟨(f x, g x, h x),
      ⟨⟨fun h0 ↦ (Finset.mem_erase.mp hv).1 (hx ▸ congrArg (fun p ↦ p.2.1) h0),
        f.mem_range_self x, g.mem_range_self x, h.mem_range_self x⟩, hx⟩, rfl, rfl, rfl⟩,
      fun ⟨_, ⟨_, h1⟩, _, hx, _⟩ ↦ hx.trans h1⟩
  have hfib3 : ∀ v ∈ h.range.erase 0,
      h ⁻¹' {v} = ⋃ t ∈ S.filter (fun t ↦ t.2.2 = v), C t := fun v hv ↦ by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, C, Set.mem_inter_iff,
      Finset.mem_filter, S, Finset.mem_erase, Finset.mem_product]
    refine ⟨fun hx ↦ ⟨(f x, g x, h x),
      ⟨⟨fun h0 ↦ (Finset.mem_erase.mp hv).1 (hx ▸ congrArg (fun p ↦ p.2.2) h0),
        f.mem_range_self x, g.mem_range_self x, h.mem_range_self x⟩, hx⟩, rfl, rfl, rfl⟩,
      fun ⟨_, ⟨_, h1⟩, _, _, hx⟩ ↦ hx.trans h1⟩
  have he1 := hexpand hf Prod.fst (fun t ht ↦
    (Finset.mem_product.mp (Finset.mem_erase.mp ht).2).1) hfib1
  have he2 := hexpand hg (fun t ↦ t.2.1) (fun t ht ↦
    (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_erase.mp ht).2).2).1) hfib2
  have he3 := hexpand hh (fun t ↦ t.2.2) (fun t ht ↦
    (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_erase.mp ht).2).2).2) hfib3
  have hnull : ∀ t ∈ S, ∀ᵐ θ ∂ℓ.poissonLaw,
      ((θ (C t)).toReal - (ℓ (C t)).toReal) • (a • t.1 + b • t.2.1 - t.2.2) = 0 := fun t _ ↦ by
    by_cases h0 : a • t.1 + b • t.2.1 = t.2.2
    · exact Eventually.of_forall fun _ ↦ by simp [h0]
    · have hC0 : ℓ (C t) = 0 := by
        refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae)
        simp only [Set.mem_ofPred_eq]
        intro heq
        exact h0 (by rw [← hx.1, ← hx.2.1, ← hx.2.2]; exact heq)
      filter_upwards [prm_ae_eq_zero_of_measure_eq_zero hprm (hCm t) hC0] with θ hθ0
      dsimp only [id] at hθ0
      simp [hθ0, hC0]
  filter_upwards [he1, he2, he3, (eventually_all_finset S).mpr hnull] with θ hfθ hgθ hhθ hnullθ
  rw [hfθ, hgθ, hhθ, Finset.smul_sum, Finset.smul_sum]
  rw [← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have hvec : a • (((θ (C t)).toReal - (ℓ (C t)).toReal) • t.1) +
      b • (((θ (C t)).toReal - (ℓ (C t)).toReal) • t.2.1) -
      ((θ (C t)).toReal - (ℓ (C t)).toReal) • t.2.2 =
      ((θ (C t)).toReal - (ℓ (C t)).toReal) • (a • t.1 + b • t.2.1 - t.2.2) := by
    rw [smul_comm a, smul_comm b, smul_sub, smul_add]
  rw [hvec]
  exact hnullθ t ht

private lemma simplePoissonInt_memLp_two (ℓ : Measure L) [SigmaFinite ℓ]
    (f : Lp.simpleFunc H 2 ℓ) :
    MemLp (simplePoissonInt ℓ (Lp.simpleFunc.toSimpleFunc f)) 2 ℓ.poissonLaw := by
  have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  simpa only [h2] using (simplePoissonInt_memLp_and_moments (Lp.simpleFunc.memLp f) le_rfl
    (by simpa only [h2] using Lp.simpleFunc.memLp f)).1

private noncomputable def simplePoissonFun (ℓ : Measure L) [SigmaFinite ℓ]
    (f : Lp.simpleFunc H 2 ℓ) : Lp H 2 ℓ.poissonLaw :=
  (simplePoissonInt_memLp_two ℓ f).toLp (simplePoissonInt ℓ (Lp.simpleFunc.toSimpleFunc f))

private lemma simplePoissonFun_ae_eq (ℓ : Measure L) [SigmaFinite ℓ]
    (f : Lp.simpleFunc H 2 ℓ) :
    ⇑(simplePoissonFun ℓ f) =ᵐ[ℓ.poissonLaw]
      simplePoissonInt ℓ (Lp.simpleFunc.toSimpleFunc f) :=
  (simplePoissonInt_memLp_two ℓ f).coeFn_toLp

private lemma simplePoissonFun_add (ℓ : Measure L) [SigmaFinite ℓ]
    (f g : Lp.simpleFunc H 2 ℓ) :
    simplePoissonFun ℓ (f + g) = simplePoissonFun ℓ f + simplePoissonFun ℓ g := by
  apply Lp.ext
  filter_upwards [simplePoissonFun_ae_eq ℓ (f + g), simplePoissonFun_ae_eq ℓ f,
    simplePoissonFun_ae_eq ℓ g, Lp.coeFn_add (simplePoissonFun ℓ f) (simplePoissonFun ℓ g),
    simplePoissonInt_ae_lincomb (Lp.simpleFunc.memLp f) (Lp.simpleFunc.memLp g)
      (Lp.simpleFunc.memLp (f + g)) 1 1 (by
        filter_upwards [Lp.simpleFunc.add_toSimpleFunc f g] with x hx
        simp [hx])] with θ h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3]
  simpa [one_smul] using h5.symm

private lemma simplePoissonFun_smul_eq (ℓ : Measure L) [SigmaFinite ℓ]
    (c : ℝ) {f g : Lp.simpleFunc H 2 ℓ}
    (hfg : (g : Lp H 2 ℓ) = c • (f : Lp H 2 ℓ)) :
    simplePoissonFun ℓ g = c • simplePoissonFun ℓ f := by
  apply Lp.ext
  have hae : (fun x ↦ c • (Lp.simpleFunc.toSimpleFunc f) x) =ᵐ[ℓ]
      Lp.simpleFunc.toSimpleFunc g := by
    filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun g,
      Lp.simpleFunc.toSimpleFunc_eq_toFun f, Lp.coeFn_smul c (f : Lp H 2 ℓ)] with x hgx hfx hcf
    have hcoe : (g : Lp H 2 ℓ) x = (c • (f : Lp H 2 ℓ)) x := by rw [hfg]
    change c • (Lp.simpleFunc.toSimpleFunc f) x = (Lp.simpleFunc.toSimpleFunc g) x
    simp only [Pi.smul_apply] at hcf
    rw [hfx, ← hcf, ← hcoe, hgx]
  filter_upwards [simplePoissonFun_ae_eq ℓ g, simplePoissonFun_ae_eq ℓ f,
    Lp.coeFn_smul c (simplePoissonFun ℓ f),
    simplePoissonInt_ae_lincomb (Lp.simpleFunc.memLp f)
      (Lp.simpleFunc.memLp (0 : Lp.simpleFunc H 2 ℓ)) (Lp.simpleFunc.memLp g) c 0
      (hae.mono fun x hx ↦ by simp [hx])] with θ h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2]
  simpa using h4.symm

private lemma norm_simplePoissonFun (ℓ : Measure L) [SigmaFinite ℓ] (f : Lp.simpleFunc H 2 ℓ) :
    ‖simplePoissonFun ℓ f‖ = ‖(Lp.simpleFunc.coeToLp L H ℝ (p := 2) (μ := ℓ)) f‖ := by
  have hsq : ‖simplePoissonFun ℓ f‖ ^ 2 =
      ‖(Lp.simpleFunc.coeToLp L H ℝ (p := 2) (μ := ℓ)) f‖ ^ 2 := by
    have hL2 := (simplePoissonInt_memLp_and_moments (Lp.simpleFunc.memLp f) le_rfl
      (by simpa using Lp.simpleFunc.memLp f)).2.2.1
    rw [norm_sq_Lp_eq_integral, norm_sq_Lp_eq_integral]
    have h1 : ∫ θ, ‖(simplePoissonFun ℓ f) θ‖ ^ 2 ∂ℓ.poissonLaw =
        ∫ θ, ‖simplePoissonInt ℓ (Lp.simpleFunc.toSimpleFunc f) θ‖ ^ 2 ∂ℓ.poissonLaw :=
      integral_congr_ae ((simplePoissonFun_ae_eq ℓ f).mono fun θ hθ ↦ by dsimp only; rw [hθ])
    have h2 : ∫ x, ‖((Lp.simpleFunc.coeToLp L H ℝ (p := 2) (μ := ℓ)) f) x‖ ^ 2 ∂ℓ =
        ∫ x, ‖(Lp.simpleFunc.toSimpleFunc f) x‖ ^ 2 ∂ℓ := by
      change ∫ x, ‖(f : Lp H 2 ℓ) x‖ ^ 2 ∂ℓ = _
      exact integral_congr_ae ((Lp.simpleFunc.toSimpleFunc_eq_toFun f).symm.mono fun x hx ↦ by
        dsimp only; rw [hx])
    rw [h1, h2, hL2]
  nlinarith [norm_nonneg (simplePoissonFun ℓ f),
    norm_nonneg ((Lp.simpleFunc.coeToLp L H ℝ (p := 2) (μ := ℓ)) f)]

private noncomputable def simplePoissonLinearMap (ℓ : Measure L) [SigmaFinite ℓ] :
    @LinearMap ℝ ℝ _ _ (RingHom.id ℝ) ↥(Lp.simpleFunc H 2 ℓ) (Lp H 2 ℓ.poissonLaw)
      _ _ Lp.simpleFunc.module _ :=
  let _ : SMul ℝ ↥(Lp.simpleFunc H 2 ℓ) := Lp.simpleFunc.smul
  let _ : Module ℝ ↥(Lp.simpleFunc H 2 ℓ) := Lp.simpleFunc.module
  { toFun := simplePoissonFun ℓ
    map_add' := simplePoissonFun_add ℓ
    map_smul' := fun c _ ↦ simplePoissonFun_smul_eq ℓ c rfl }

/-- **Hilbert-valued compensated Poisson stochastic integral** on the canonical Poisson
configuration law `ℓ.poissonLaw`: the unique linear isometry
`Lp H 2 ℓ →ₗᵢ[ℝ] Lp H 2 ℓ.poissonLaw` sending `1_A • v` (`ℓ A < ⊤`) to
`θ ↦ ((θ A).toReal - (ℓ A).toReal) • v`. -/
def hilbertPoissonIntegral (ℓ : Measure L) [SigmaFinite ℓ] :
    Lp H 2 ℓ →ₗᵢ[ℝ] Lp H 2 ℓ.poissonLaw :=
  let _ : Module ℝ ↥(Lp.simpleFunc H 2 ℓ) := Lp.simpleFunc.module
  (simplePoissonLinearMap ℓ).extendOfIsometry
    (e := (Lp.simpleFunc.coeToLp L H ℝ (p := 2) (μ := ℓ)).toLinearMap)
    (Lp.simpleFunc.denseRange (E := H) (p := 2) (μ := ℓ) ENNReal.ofNat_ne_top)
    (norm_simplePoissonFun ℓ)

private lemma hilbertPoissonIntegral_coeToLp (ℓ : Measure L) [SigmaFinite ℓ]
    (f : Lp.simpleFunc H 2 ℓ) :
    hilbertPoissonIntegral ℓ ((Lp.simpleFunc.coeToLp L H ℝ (p := 2) (μ := ℓ)) f) =
      simplePoissonFun ℓ f := by
  let _ : Module ℝ ↥(Lp.simpleFunc H 2 ℓ) := Lp.simpleFunc.module
  dsimp only [hilbertPoissonIntegral]
  exact LinearMap.extendOfIsometry_eq
    (f := simplePoissonLinearMap ℓ)
    (e := (Lp.simpleFunc.coeToLp L H ℝ (p := 2) (μ := ℓ)).toLinearMap)
    (Lp.simpleFunc.denseRange (E := H) (p := 2) (μ := ℓ) ENNReal.ofNat_ne_top)
    (norm_simplePoissonFun ℓ) f

/-- `L²` isometry of `hilbertPoissonIntegral`: `‖hilbertPoissonIntegral ℓ f‖ = ‖f‖`. -/
theorem norm_hilbertPoissonIntegral (ℓ : Measure L) [SigmaFinite ℓ] (f : Lp H 2 ℓ) :
    ‖hilbertPoissonIntegral ℓ f‖ = ‖f‖ :=
  (hilbertPoissonIntegral ℓ).norm_map f

/-- `L²` second-moment isometry of `hilbertPoissonIntegral`:
`∫ θ, ‖hilbertPoissonIntegral ℓ f θ‖ ^ 2 ∂ℓ.poissonLaw = ∫ x, ‖f x‖ ^ 2 ∂ℓ`. -/
theorem integral_norm_sq_hilbertPoissonIntegral (ℓ : Measure L) [SigmaFinite ℓ] (f : Lp H 2 ℓ) :
    ∫ θ, ‖hilbertPoissonIntegral ℓ f θ‖ ^ 2 ∂ℓ.poissonLaw = ∫ x, ‖f x‖ ^ 2 ∂ℓ := by
  rw [← norm_sq_Lp_eq_integral, ← norm_sq_Lp_eq_integral, norm_hilbertPoissonIntegral]

/-- Every compensated Poisson integral `hilbertPoissonIntegral ℓ f` has zero expectation under
`ℓ.poissonLaw`. -/
@[simp, grind =]
theorem integral_hilbertPoissonIntegral_eq_zero (ℓ : Measure L) [SigmaFinite ℓ]
    (f : Lp H 2 ℓ) :
    ∫ θ, hilbertPoissonIntegral ℓ f θ ∂ℓ.poissonLaw = 0 := by
  have := (isPoissonRandomMeasure_poissonLaw ℓ).isProbabilityMeasure
  let Φ : Lp H 2 ℓ → H := fun g ↦ ∫ θ, hilbertPoissonIntegral ℓ g θ ∂ℓ.poissonLaw
  have hΦ_cont : Continuous Φ := by
    refine Metric.continuous_iff.mpr fun g ε hε ↦ ⟨ε, hε, fun g' hg' ↦ ?_⟩
    have hdiff :
        Φ g' - Φ g = ∫ θ, (hilbertPoissonIntegral ℓ g' - hilbertPoissonIntegral ℓ g) θ
          ∂ℓ.poissonLaw := by
      rw [← integral_sub ((Lp.memLp _).integrable one_le_two)
        ((Lp.memLp _).integrable one_le_two)]
      exact integral_congr_ae
        ((Lp.coeFn_sub (hilbertPoissonIntegral ℓ g') (hilbertPoissonIntegral ℓ g)).symm.mono
          fun _ hθ ↦ hθ)
    rw [dist_eq_norm, hdiff]
    have hL1 : ∫ θ, ‖(hilbertPoissonIntegral ℓ g' - hilbertPoissonIntegral ℓ g) θ‖ ∂ℓ.poissonLaw ≤
        ‖hilbertPoissonIntegral ℓ g' - hilbertPoissonIntegral ℓ g‖ := by
      have hmem := Lp.memLp (hilbertPoissonIntegral ℓ g' - hilbertPoissonIntegral ℓ g)
      have h12 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
        (μ := ℓ.poissonLaw) (by norm_num) hmem.aestronglyMeasurable
      simp only [measure_univ, ENNReal.one_rpow, mul_one] at h12
      have htoReal := ENNReal.toReal_mono hmem.eLpNorm_lt_top.ne h12
      have hL1_eq : (eLpNorm (⇑(hilbertPoissonIntegral ℓ g' - hilbertPoissonIntegral ℓ g)) 1
          ℓ.poissonLaw).toReal =
          ∫ θ, ‖(hilbertPoissonIntegral ℓ g' - hilbertPoissonIntegral ℓ g) θ‖ ∂ℓ.poissonLaw := by
        rw [eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm (hmem.integrable one_le_two),
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      rwa [hL1_eq, ← Lp.norm_def] at htoReal
    calc ‖∫ θ, (hilbertPoissonIntegral ℓ g' - hilbertPoissonIntegral ℓ g) θ ∂ℓ.poissonLaw‖
        ≤ ∫ θ, ‖(hilbertPoissonIntegral ℓ g' - hilbertPoissonIntegral ℓ g) θ‖ ∂ℓ.poissonLaw :=
          norm_integral_le_integral_norm _
      _ ≤ ‖hilbertPoissonIntegral ℓ g' - hilbertPoissonIntegral ℓ g‖ := hL1
      _ = ‖g' - g‖ := by
          rw [← (hilbertPoissonIntegral ℓ).map_sub, norm_hilbertPoissonIntegral]
      _ < ε := by simpa [dist_eq_norm] using hg'
  change Φ f = 0
  refine (Lp.simpleFunc.denseRange (E := H) (p := 2) (μ := ℓ) ENNReal.ofNat_ne_top).induction
    ?_ (isClosed_eq hΦ_cont continuous_const) f
  rintro _ ⟨s, rfl⟩
  dsimp only [Φ]
  change ∫ θ, (hilbertPoissonIntegral ℓ ((Lp.simpleFunc.coeToLp L H ℝ (p := 2) (μ := ℓ)) s)) θ
    ∂ℓ.poissonLaw = 0
  rw [hilbertPoissonIntegral_coeToLp]
  rw [integral_congr_ae (simplePoissonFun_ae_eq ℓ s)]
  exact (simplePoissonInt_memLp_and_moments (Lp.simpleFunc.memLp s) le_rfl
    (by simpa using Lp.simpleFunc.memLp s)).2.1

/-- Evaluation of `hilbertPoissonIntegral` on an indicator element `indicatorConstLp 2 hA hℓA v`:
`(hilbertPoissonIntegral ℓ (indicatorConstLp 2 hA hℓA v)) θ = ((θ A).toReal - (ℓ A).toReal) • v`
for `ℓ.poissonLaw`-almost every `θ`. -/
theorem hilbertPoissonIntegral_indicatorConstLp (ℓ : Measure L) [SigmaFinite ℓ]
    {A : Set L} (hA : MeasurableSet A) (hℓA : ℓ A ≠ ⊤) (v : H) :
    ⇑(hilbertPoissonIntegral ℓ (indicatorConstLp (μ := ℓ) 2 hA hℓA v)) =ᵐ[ℓ.poissonLaw]
      fun θ ↦ ((θ A).toReal - (ℓ A).toReal) • v := by
  classical
  let sLp : Lp.simpleFunc H 2 ℓ := Lp.simpleFunc.indicatorConst 2 hA hℓA v
  have hs_coe : (Lp.simpleFunc.coeToLp L H ℝ (p := 2) (μ := ℓ)) sLp =
      indicatorConstLp (μ := ℓ) 2 hA hℓA v := rfl
  rw [← hs_coe, hilbertPoissonIntegral_coeToLp]
  have hae_s : Lp.simpleFunc.toSimpleFunc sLp =ᵐ[ℓ] SimpleFunc.piecewise A hA
      (SimpleFunc.const L v) 0 := Lp.simpleFunc.toSimpleFunc_indicatorConst hA hℓA v
  let sp : SimpleFunc L H := SimpleFunc.piecewise A hA (SimpleFunc.const L v) 0
  have hsp2 : MemLp sp 2 ℓ :=
    (Lp.simpleFunc.memLp sLp).ae_eq hae_s
  have hae_int : simplePoissonInt ℓ (Lp.simpleFunc.toSimpleFunc sLp) =ᵐ[ℓ.poissonLaw]
      simplePoissonInt ℓ sp := by
    have h1 := simplePoissonInt_ae_lincomb (Lp.simpleFunc.memLp sLp)
      (Lp.simpleFunc.memLp (0 : Lp.simpleFunc H 2 ℓ)) hsp2 1 0
      (hae_s.mono fun x hx ↦ by dsimp only; rw [one_smul, zero_smul, add_zero, hx])
    filter_upwards [h1] with θ hθ
    simpa [one_smul] using hθ
  have hsp_eq : simplePoissonInt ℓ sp =ᵐ[ℓ.poissonLaw]
      fun θ ↦ ((θ A).toReal - (ℓ A).toReal) • v := by
    by_cases hv : v = 0
    · exact Eventually.of_forall fun θ ↦ by
        dsimp only [simplePoissonInt]
        rw [hv, smul_zero]
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        exfalso
        obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp (Finset.mem_erase.mp hw).2
        exact (Finset.mem_erase.mp hw).1 (hx ▸ by simp [sp, hv])
    · by_cases hA_empty : A = ∅
      · subst hA_empty
        exact Eventually.of_forall fun θ ↦ by
          dsimp only [simplePoissonInt]
          simp only [measure_empty, ENNReal.toReal_zero, sub_self, zero_smul]
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          exfalso
          obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp (Finset.mem_erase.mp hw).2
          exact (Finset.mem_erase.mp hw).1 (hx ▸ by simp [sp])
      · have hA_ne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hA_empty
        have hrange : sp.range.erase 0 = {v} := by
          ext w; simp only [Finset.mem_erase, Finset.mem_singleton, SimpleFunc.mem_range]
          refine ⟨?_, ?_⟩
          · rintro ⟨hw0, ⟨x, rfl⟩⟩
            dsimp only [sp, SimpleFunc.piecewise_apply] at hw0 ⊢
            by_cases hx : x ∈ A
            · simp [hx]
            · simp [hx] at hw0
          · rintro rfl
            obtain ⟨x₀, hx₀⟩ := hA_ne
            exact ⟨hv, ⟨x₀, by simp [sp, hx₀]⟩⟩
        have hpre : sp ⁻¹' {v} = A := by
          ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, sp,
            SimpleFunc.piecewise_apply, SimpleFunc.coe_const, FunLike.coe_zero]
          by_cases hx : x ∈ A <;> simp [hx, Ne.symm hv]
        exact Eventually.of_forall fun θ ↦ by
          simp only [simplePoissonInt, hrange, Finset.sum_singleton, hpre]
  filter_upwards [simplePoissonFun_ae_eq ℓ sLp, hae_int, hsp_eq] with θ h1 h2 h3
  exact (h1.trans h2).trans h3

/-- Bounded linear operators commute with `hilbertPoissonIntegral`:
`T.compLpL 2 ℓ.poissonLaw (hilbertPoissonIntegral ℓ f) =`
`hilbertPoissonIntegral ℓ (T.compLpL 2 ℓ f)`. -/
theorem hilbertPoissonIntegral_compLpL {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] [CompleteSpace H'] [MeasurableSpace H'] [BorelSpace H']
    (ℓ : Measure L) [SigmaFinite ℓ] (T : H →L[ℝ] H') (f : Lp H 2 ℓ) :
    T.compLpL 2 ℓ.poissonLaw (hilbertPoissonIntegral ℓ f) =
      hilbertPoissonIntegral ℓ (T.compLpL 2 ℓ f) := by
  classical
  let L₁ : Lp H 2 ℓ →L[ℝ] Lp H' 2 ℓ.poissonLaw :=
    (T.compLpL 2 ℓ.poissonLaw).comp (hilbertPoissonIntegral ℓ).toContinuousLinearMap
  let L₂ : Lp H 2 ℓ →L[ℝ] Lp H' 2 ℓ.poissonLaw :=
    (hilbertPoissonIntegral ℓ).toContinuousLinearMap.comp (T.compLpL 2 ℓ)
  change L₁ f = L₂ f
  refine (Lp.simpleFunc.denseRange (E := H) (p := 2) (μ := ℓ) ENNReal.ofNat_ne_top).induction
    ?_ (isClosed_eq L₁.continuous L₂.continuous) f
  rintro _ ⟨s, rfl⟩
  let sf := Lp.simpleFunc.toSimpleFunc s
  let sfT : SimpleFunc L H' := sf.map T
  have hsfT2 : MemLp sfT 2 ℓ := T.comp_memLp' (Lp.simpleFunc.memLp s)
  let sT : Lp.simpleFunc H' 2 ℓ := SimpleFunc.toLp sfT hsfT2
  have hs_map : T.compLpL 2 ℓ ((Lp.simpleFunc.coeToLp L H ℝ (p := 2) (μ := ℓ)) s) =
      (Lp.simpleFunc.coeToLp L H' ℝ (p := 2) (μ := ℓ)) sT := by
    apply Lp.ext
    filter_upwards [T.coeFn_compLpL ((Lp.simpleFunc.coeToLp L H ℝ (p := 2) (μ := ℓ)) s),
      Lp.simpleFunc.toSimpleFunc_eq_toFun s,
      Lp.simpleFunc.toSimpleFunc_eq_toFun sT, Lp.simpleFunc.toSimpleFunc_toLp sfT hsfT2]
      with x h1 h2 h3 h4
    rw [h1]
    change T (⇑(s : Lp H 2 ℓ) x) = ⇑(sT : Lp H' 2 ℓ) x
    rw [← h2, ← h3, h4]
    rfl
  dsimp only [L₁, L₂, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  change T.compLpL 2 ℓ.poissonLaw
      (hilbertPoissonIntegral ℓ ((Lp.simpleFunc.coeToLp L H ℝ (p := 2) (μ := ℓ)) s)) =
    hilbertPoissonIntegral ℓ
      (T.compLpL 2 ℓ ((Lp.simpleFunc.coeToLp L H ℝ (p := 2) (μ := ℓ)) s))
  rw [hs_map, hilbertPoissonIntegral_coeToLp, hilbertPoissonIntegral_coeToLp]
  have hprm := isPoissonRandomMeasure_poissonLaw ℓ
  have hfin_sf : ∀ v ∈ sf.range.erase 0, ∀ᵐ θ ∂ℓ.poissonLaw, θ (sf ⁻¹' {v}) < ⊤ := fun v hv ↦
    hprm.ae_lt_top (sf.measurableSet_fiber v)
      (SimpleFunc.measure_preimage_lt_top_of_memLp two_ne_zero ENNReal.ofNat_ne_top sf
        (Lp.simpleFunc.memLp s) v (Finset.mem_erase.mp hv).1)
  have hfin_sfT : ∀ w ∈ sfT.range.erase 0, ∀ᵐ θ ∂ℓ.poissonLaw, θ (sfT ⁻¹' {w}) < ⊤ := fun w hw ↦
    hprm.ae_lt_top (sfT.measurableSet_fiber w)
      (SimpleFunc.measure_preimage_lt_top_of_memLp two_ne_zero ENNReal.ofNat_ne_top sfT
        hsfT2 w (Finset.mem_erase.mp hw).1)
  have hT_simple : (fun θ ↦ T (simplePoissonInt ℓ sf θ)) =ᵐ[ℓ.poissonLaw]
      simplePoissonInt ℓ sfT := by
    filter_upwards [(eventually_all_finset (sf.range.erase 0)).mpr hfin_sf,
      (eventually_all_finset (sfT.range.erase 0)).mpr hfin_sfT] with θ hθ1 hθ2
    have hsf_disj : Pairwise (Disjoint on fun v : H ↦ sf ⁻¹' {v}) := fun v₁ v₂ hne ↦
      Set.disjoint_left.mpr fun x h1 h2 ↦ hne (h1.symm.trans h2)
    have hterm (w : H') (hw : w ∈ sfT.range.erase 0) :
        ((θ (sfT ⁻¹' {w})).toReal - (ℓ (sfT ⁻¹' {w})).toReal) • w =
          ∑ v ∈ (sf.range.erase 0).filter (fun v ↦ T v = w),
            ((θ (sf ⁻¹' {v})).toReal - (ℓ (sf ⁻¹' {v})).toReal) • T v := by
      have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
      have hfib : sfT ⁻¹' {w} = ⋃ v ∈ (sf.range.erase 0).filter (fun v ↦ T v = w), sf ⁻¹' {v} := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
          Finset.mem_filter, Finset.mem_erase, sfT, SimpleFunc.coe_map, Function.comp_apply]
        refine ⟨fun hx ↦ ⟨sf x, ⟨⟨fun h0 ↦ hw0 (hx ▸ h0 ▸ T.map_zero),
            sf.mem_range_self x⟩, hx⟩, rfl⟩,
          fun ⟨v, ⟨_, hv⟩, hxv⟩ ↦ (congrArg T hxv).trans hv⟩
      have hdisj : PairwiseDisjoint (↑((sf.range.erase 0).filter (fun v ↦ T v = w)) : Set H)
          (fun v ↦ sf ⁻¹' {v}) := fun _ _ _ _ hne ↦ hsf_disj hne
      have hθm : θ (sfT ⁻¹' {w}) =
          ∑ v ∈ (sf.range.erase 0).filter (fun v ↦ T v = w), θ (sf ⁻¹' {v}) := by
        rw [hfib, measure_biUnion_finset hdisj fun v _ ↦ sf.measurableSet_fiber v]
      have hℓm : ℓ (sfT ⁻¹' {w}) =
          ∑ v ∈ (sf.range.erase 0).filter (fun v ↦ T v = w), ℓ (sf ⁻¹' {v}) := by
        rw [hfib, measure_biUnion_finset hdisj fun v _ ↦ sf.measurableSet_fiber v]
      rw [hθm, hℓm,
        ENNReal.toReal_sum (fun v hv ↦ (hθ1 v (Finset.mem_filter.mp hv).1).ne),
        ENNReal.toReal_sum (fun v hv ↦ (SimpleFunc.measure_preimage_lt_top_of_memLp two_ne_zero
          ENNReal.ofNat_ne_top sf (Lp.simpleFunc.memLp s)
          v (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1).ne),
        ← Finset.sum_sub_distrib, Finset.sum_smul]
      exact Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
    change T (∑ v ∈ sf.range.erase 0, ((θ (sf ⁻¹' {v})).toReal - (ℓ (sf ⁻¹' {v})).toReal) • v) =
      ∑ w ∈ sfT.range.erase 0, ((θ (sfT ⁻¹' {w})).toReal - (ℓ (sfT ⁻¹' {w})).toReal) • w
    rw [Finset.sum_congr rfl hterm]
    let S' := (sf.range.erase 0).filter (fun v ↦ T v ≠ 0)
    have hfib_eq :
        ∑ w ∈ sfT.range.erase 0,
            ∑ v ∈ (sf.range.erase 0).filter (fun v ↦ T v = w),
              ((θ (sf ⁻¹' {v})).toReal - (ℓ (sf ⁻¹' {v})).toReal) • T v =
          ∑ w ∈ sfT.range.erase 0,
            ∑ v ∈ S'.filter (fun v ↦ T v = w),
              ((θ (sf ⁻¹' {v})).toReal - (ℓ (sf ⁻¹' {v})).toReal) • T v := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      congr 1; ext v; simp only [Finset.mem_filter, S']
      exact ⟨fun ⟨hv, hvw⟩ ↦ ⟨⟨hv, hvw ▸ (Finset.mem_erase.mp hw).1⟩, hvw⟩,
        fun ⟨⟨hv, _⟩, hvw⟩ ↦ ⟨hv, hvw⟩⟩
    have hfw := Finset.sum_fiberwise_of_maps_to (s := S') (t := sfT.range.erase 0) (g := T)
      (f := fun v ↦ ((θ (sf ⁻¹' {v})).toReal - (ℓ (sf ⁻¹' {v})).toReal) • T v) fun v hv ↦ by
        have hv' := Finset.mem_filter.mp hv
        refine Finset.mem_erase.mpr ⟨hv'.2, ?_⟩
        obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp (Finset.mem_erase.mp hv'.1).2
        exact SimpleFunc.mem_range.mpr ⟨x, by simp [sfT, ← hx]⟩
    rw [hfib_eq, hfw, map_sum]
    have hsub_eq :
        ∑ v ∈ S', ((θ (sf ⁻¹' {v})).toReal - (ℓ (sf ⁻¹' {v})).toReal) • T v =
          ∑ v ∈ sf.range.erase 0,
            ((θ (sf ⁻¹' {v})).toReal - (ℓ (sf ⁻¹' {v})).toReal) • T v := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot ↦ ?_
      have hTv : T v = 0 := by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hv, hne⟩)
      simp [hTv]
    rw [hsub_eq]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [map_smul]
  have hsT_ae := simplePoissonInt_ae_lincomb hsfT2 (Lp.simpleFunc.memLp (0 : Lp.simpleFunc H' 2 ℓ))
    (Lp.simpleFunc.memLp sT) 1 0 (by
      filter_upwards [Lp.simpleFunc.toSimpleFunc_toLp sfT hsfT2] with x hx
      dsimp only [sT]; simpa [one_smul] using hx.symm)
  apply Lp.ext
  filter_upwards [T.coeFn_compLpL (simplePoissonFun ℓ s),
    simplePoissonFun_ae_eq ℓ s,
    simplePoissonFun_ae_eq ℓ sT, hT_simple, hsT_ae] with θ h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4]
  simpa [one_smul] using h5

end

/-! ### Marinelli–Prévôt–Röckner `L^p` (`p ≥ 2`) moment inequality -/

section

variable {L H : Type*} [MeasurableSpace L] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]

private lemma hilbertPoissonIntegral_memLp_and_bound (ℓ : Measure L) [SigmaFinite ℓ]
    {p : ℝ} (hp : 2 ≤ p) {f : Lp H 2 ℓ} (hf : MemLp f (ENNReal.ofReal p) ℓ) :
    MemLp (hilbertPoissonIntegral ℓ f) (ENNReal.ofReal p) ℓ.poissonLaw ∧
      ∫ θ, ‖hilbertPoissonIntegral ℓ f θ‖ ^ p ∂ℓ.poissonLaw ≤
        hilbertPoissonLpConst p *
          (∫ x, ‖f x‖ ^ p ∂ℓ + (∫ x, ‖f x‖ ^ 2 ∂ℓ) ^ (p / 2)) := by
  have hp_pos : 0 < p := by linarith
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  have hf_sm : StronglyMeasurable (f : L → H) := Lp.stronglyMeasurable f
  have hf_meas : Measurable (f : L → H) := hf_sm.measurable
  have hf_2 : MemLp (f : L → H) 2 ℓ := Lp.memLp f
  have : TopologicalSpace.SeparableSpace (Set.range (f : L → H) ∪ {0} : Set H) :=
    hf_sm.separableSpace_range_union_singleton
  let sn : ℕ → SimpleFunc L H := fun n ↦
    SimpleFunc.approxOn (f : L → H) hf_meas (Set.range (f : L → H) ∪ {0}) 0 (by simp) n
  have hsn2 (n : ℕ) : MemLp (sn n) 2 ℓ := SimpleFunc.memLp_approxOn_range hf_meas hf_2 n
  have hsnp (n : ℕ) : MemLp (sn n) (ENNReal.ofReal p) ℓ :=
    SimpleFunc.memLp_approxOn_range hf_meas hf n
  let fn_Lp : ℕ → Lp.simpleFunc H 2 ℓ := fun n ↦ SimpleFunc.toLp (sn n) (hsn2 n)
  have hfn_tend : Tendsto (fun n ↦ (Lp.simpleFunc.coeToLp L H ℝ (p := 2) (μ := ℓ)) (fn_Lp n))
      atTop (𝓝 f) := by
    have h1 : Tendsto (fun n ↦ eLpNorm ((sn n : L → H) - (f : L → H)) 2 ℓ) atTop (𝓝 0) :=
      SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm ENNReal.ofNat_ne_top hf_meas hf_2.eLpNorm_lt_top
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine h1.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun (fn_Lp n),
      Lp.simpleFunc.toSimpleFunc_toLp (sn n) (hsn2 n)] with x hx1 hx2
    dsimp only [Pi.sub_apply]
    change sn n x - ⇑f x = ⇑(fn_Lp n : Lp H 2 ℓ) x - ⇑f x
    rw [← hx2, hx1]
  have hun_tend : Tendsto (fun n ↦ eLpNorm (⇑(hilbertPoissonIntegral ℓ
      ((Lp.simpleFunc.coeToLp L H ℝ (p := 2) (μ := ℓ)) (fn_Lp n))) -
      ⇑(hilbertPoissonIntegral ℓ f)) 2 ℓ.poissonLaw) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
      (((hilbertPoissonIntegral ℓ).continuous.tendsto f).comp hfn_tend)
  have hun_ae (n : ℕ) :
      ⇑(hilbertPoissonIntegral ℓ ((Lp.simpleFunc.coeToLp L H ℝ (p := 2) (μ := ℓ)) (fn_Lp n))) =ᵐ[
        ℓ.poissonLaw] simplePoissonInt ℓ (sn n) := by
    rw [hilbertPoissonIntegral_coeToLp]
    have hae2 := simplePoissonInt_ae_lincomb (Lp.simpleFunc.memLp (fn_Lp n))
      (Lp.simpleFunc.memLp (0 : Lp.simpleFunc H 2 ℓ)) (hsn2 n) 1 0
      ((Lp.simpleFunc.toSimpleFunc_toLp (sn n) (hsn2 n)).mono fun x hx ↦ by
        dsimp only [fn_Lp]; simpa [one_smul] using hx)
    filter_upwards [simplePoissonFun_ae_eq ℓ (fn_Lp n), hae2] with θ h1 h2
    rw [h1, ← h2]
    simp
  have hun_mem (n : ℕ) : MemLp (⇑(hilbertPoissonIntegral ℓ
      ((Lp.simpleFunc.coeToLp L H ℝ (p := 2) (μ := ℓ)) (fn_Lp n))))
      (ENNReal.ofReal p) ℓ.poissonLaw :=
    (simplePoissonInt_memLp_and_moments (hsn2 n) hp (hsnp n)).1.ae_eq (hun_ae n).symm
  have hsn_pt (x : L) : Tendsto (fun n ↦ sn n x) atTop (𝓝 (f x)) :=
    SimpleFunc.tendsto_approxOn hf_meas (by simp) (subset_closure (by simp))
  have hf_p_int : Integrable (fun x ↦ ‖f x‖ ^ p) ℓ := by
    simpa [ENNReal.toReal_ofReal hp_pos.le] using hf.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hf_2_int : Integrable (fun x ↦ ‖f x‖ ^ 2) ℓ := by
    simpa using hf_2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have htend_p : Tendsto (fun n ↦ ∫ x, ‖sn n x‖ ^ p ∂ℓ) atTop (𝓝 (∫ x, ‖f x‖ ^ p ∂ℓ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 : ℝ) ^ p * ‖f x‖ ^ p)
      (fun n ↦ ((sn n).measurable.norm.pow_const p).aestronglyMeasurable)
      (hf_p_int.const_mul _) (fun n ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦
        ((Real.continuous_rpow_const hp_pos.le).comp continuous_norm).continuousAt.tendsto.comp
          (hsn_pt x))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p),
      ← Real.mul_rpow zero_le_two (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      ((SimpleFunc.norm_approxOn_zero_le hf_meas (by simp) x n).trans_eq (by ring)) hp_pos.le
  have htend_2 : Tendsto (fun n ↦ ∫ x, ‖sn n x‖ ^ 2 ∂ℓ) atTop (𝓝 (∫ x, ‖f x‖ ^ 2 ∂ℓ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (4 : ℝ) * ‖f x‖ ^ 2)
      (fun n ↦ (((sn n).measurable.norm).pow_const 2).aestronglyMeasurable)
      (hf_2_int.const_mul _) (fun n ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ (continuous_norm.pow 2).continuousAt.tendsto.comp
        (hsn_pt x))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hbd : ‖sn n x‖ ≤ 2 * ‖f x‖ := by
      have h0 : (0 : H) ∈ Set.range (f : L → H) ∪ {0} := by simp
      exact (SimpleFunc.norm_approxOn_zero_le hf_meas h0 x n).trans_eq (by ring)
    nlinarith [norm_nonneg (sn n x), norm_nonneg (f x)]
  let C0 : ℝ := hilbertPoissonLpConst p * (∫ x, ‖f x‖ ^ p ∂ℓ + (∫ x, ‖f x‖ ^ 2 ∂ℓ) ^ (p / 2))
  have hC0_nn : 0 ≤ C0 := mul_nonneg (hilbertPoissonLpConst_nonneg hp)
    (add_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))
  have htend_C : Tendsto (fun n ↦ hilbertPoissonLpConst p *
      (∫ x, ‖sn n x‖ ^ p ∂ℓ + (∫ x, ‖sn n x‖ ^ 2 ∂ℓ) ^ (p / 2))) atTop (𝓝 C0) :=
    tendsto_const_nhds.mul (htend_p.add
      ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ p / 2)).tendsto _ |>.comp htend_2))
  have hbound_eps : ∀ ε > 0,
      MemLp (hilbertPoissonIntegral ℓ f) (ENNReal.ofReal p) ℓ.poissonLaw ∧
        ∫ θ, ‖hilbertPoissonIntegral ℓ f θ‖ ^ p ∂ℓ.poissonLaw ≤ C0 + ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (htend_C.eventually (Iio_mem_nhds (lt_add_of_pos_right C0 hε)))
    let u : ℕ → Measure L → H := fun k ↦ ⇑(hilbertPoissonIntegral ℓ
      ((Lp.simpleFunc.coeToLp L H ℝ (p := 2) (μ := ℓ)) (fn_Lp (k + N))))
    have hu_lim : Tendsto (fun k ↦ eLpNorm (u k - ⇑(hilbertPoissonIntegral ℓ f)) 2 ℓ.poissonLaw)
        atTop (𝓝 0) := hun_tend.comp (tendsto_add_atTop_nat N)
    have hu_bd (k : ℕ) : ∫ θ, ‖u k θ‖ ^ p ∂ℓ.poissonLaw ≤ C0 + ε := by
      have heq : ∫ θ, ‖u k θ‖ ^ p ∂ℓ.poissonLaw =
          ∫ θ, ‖simplePoissonInt ℓ (sn (k + N)) θ‖ ^ p ∂ℓ.poissonLaw :=
        integral_congr_ae ((hun_ae (k + N)).mono fun θ hθ ↦ by dsimp only [u]; rw [hθ])
      rw [heq]
      exact (simplePoissonInt_memLp_and_moments (hsn2 (k + N)) hp (hsnp (k + N))).2.2.2.trans
        (hN (k + N) (Nat.le_add_left N k)).le
    exact memLp_and_integral_rpow_le_of_tendsto_L2 hp (by linarith) (fun k ↦ hun_mem (k + N))
      hu_lim hu_bd
  refine ⟨(hbound_eps 1 zero_lt_one).1, ?_⟩
  exact le_of_forall_pos_le_add fun ε hε ↦ (hbound_eps ε hε).2

/-- **Marinelli–Prévôt–Röckner `L^p` integrability (`p ≥ 2`)**: if `f ∈ L^2(L, ℓ; H) ∩ L^p(L, ℓ; H)`
with `p ≥ 2`, then `hilbertPoissonIntegral ℓ f ∈ L^p(ℓ.poissonLaw; H)`. -/
theorem memLp_hilbertPoissonIntegral (ℓ : Measure L) [SigmaFinite ℓ] {p : ℝ} (hp : 2 ≤ p)
    {f : Lp H 2 ℓ} (hf : MemLp f (ENNReal.ofReal p) ℓ) :
    MemLp (hilbertPoissonIntegral ℓ f) (ENNReal.ofReal p) ℓ.poissonLaw :=
  (hilbertPoissonIntegral_memLp_and_bound ℓ hp hf).1

/-- **Marinelli–Prévôt–Röckner `L^p` moment inequality (`p ≥ 2`)**:
`∫ θ, ‖hilbertPoissonIntegral ℓ f θ‖ ^ p ∂ℓ.poissonLaw ≤ hilbertPoissonLpConst p *
(∫ x, ‖f x‖ ^ p ∂ℓ + (∫ x, ‖f x‖ ^ 2 ∂ℓ) ^ (p / 2))`. -/
theorem integral_norm_rpow_hilbertPoissonIntegral_le (ℓ : Measure L) [SigmaFinite ℓ]
    {p : ℝ} (hp : 2 ≤ p) {f : Lp H 2 ℓ} (hf : MemLp f (ENNReal.ofReal p) ℓ) :
    ∫ θ, ‖hilbertPoissonIntegral ℓ f θ‖ ^ p ∂ℓ.poissonLaw ≤
      hilbertPoissonLpConst p *
        (∫ x, ‖f x‖ ^ p ∂ℓ + (∫ x, ‖f x‖ ^ 2 ∂ℓ) ^ (p / 2)) :=
  (hilbertPoissonIntegral_memLp_and_bound ℓ hp hf).2

end

/-! ### Transfer to an arbitrary Poisson random measure -/

section

variable {Ω L H : Type*} [MeasurableSpace Ω] [MeasurableSpace L] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]

/-- **Hilbert-valued compensated Poisson stochastic integral** against an arbitrary Poisson random
measure `IsPoissonRandomMeasure P N ℓ`: constructed by pulling back `hilbertPoissonIntegral ℓ` along
the measure-preserving map `N : Ω → Measure L`. -/
def hilbertPoissonIntegralPRM {P : Measure Ω} {N : Ω → Measure L} {ℓ : Measure L} [SigmaFinite ℓ]
    (hN : IsPoissonRandomMeasure P N ℓ) :
    Lp H 2 ℓ →ₗᵢ[ℝ] Lp H 2 P :=
  (Lp.compMeasurePreservingₗᵢ (E := H) (p := 2) (μ := P) (μb := ℓ.poissonLaw) ℝ N
    ⟨hN.measurable, map_eq_poissonLaw hN⟩).comp (hilbertPoissonIntegral ℓ)

/-- `a.e.` representation of `hilbertPoissonIntegralPRM` via composition with `N`. -/
theorem hilbertPoissonIntegralPRM_ae_eq {P : Measure Ω} {N : Ω → Measure L} {ℓ : Measure L}
    [SigmaFinite ℓ] (hN : IsPoissonRandomMeasure P N ℓ) (f : Lp H 2 ℓ) :
    ⇑(hilbertPoissonIntegralPRM hN f) =ᵐ[P] fun ω ↦ hilbertPoissonIntegral ℓ f (N ω) :=
  Lp.coeFn_compMeasurePreserving (hilbertPoissonIntegral ℓ f) ⟨hN.measurable, map_eq_poissonLaw hN⟩

/-- `L²` isometry of `hilbertPoissonIntegralPRM`: `‖hilbertPoissonIntegralPRM hN f‖ = ‖f‖`. -/
theorem norm_hilbertPoissonIntegralPRM {P : Measure Ω} {N : Ω → Measure L} {ℓ : Measure L}
    [SigmaFinite ℓ] (hN : IsPoissonRandomMeasure P N ℓ) (f : Lp H 2 ℓ) :
    ‖hilbertPoissonIntegralPRM hN f‖ = ‖f‖ :=
  (hilbertPoissonIntegralPRM hN).norm_map f

/-- `L²` second-moment isometry of `hilbertPoissonIntegralPRM`. -/
theorem integral_norm_sq_hilbertPoissonIntegralPRM {P : Measure Ω} {N : Ω → Measure L}
    {ℓ : Measure L} [SigmaFinite ℓ] (hN : IsPoissonRandomMeasure P N ℓ) (f : Lp H 2 ℓ) :
    ∫ ω, ‖hilbertPoissonIntegralPRM hN f ω‖ ^ 2 ∂P = ∫ x, ‖f x‖ ^ 2 ∂ℓ := by
  rw [← norm_sq_Lp_eq_integral, ← norm_sq_Lp_eq_integral, norm_hilbertPoissonIntegralPRM]

/-- Zero expectation of `hilbertPoissonIntegralPRM`. -/
@[simp, grind =]
theorem integral_hilbertPoissonIntegralPRM_eq_zero {P : Measure Ω} {N : Ω → Measure L}
    {ℓ : Measure L} [SigmaFinite ℓ] (hN : IsPoissonRandomMeasure P N ℓ) (f : Lp H 2 ℓ) :
    ∫ ω, hilbertPoissonIntegralPRM hN f ω ∂P = 0 := by
  have hmp : MeasurePreserving N P ℓ.poissonLaw := ⟨hN.measurable, map_eq_poissonLaw hN⟩
  have hm : AEStronglyMeasurable (⇑(hilbertPoissonIntegral ℓ f)) (P.map N) := by
    rw [hmp.map_eq]; exact Lp.aestronglyMeasurable _
  rw [integral_congr_ae (hilbertPoissonIntegralPRM_ae_eq hN f)]
  change ∫ ω, ⇑(hilbertPoissonIntegral ℓ f) (N ω) ∂P = 0
  rw [← integral_map hmp.aemeasurable hm, hmp.map_eq, integral_hilbertPoissonIntegral_eq_zero]

/-- Indicator evaluation for `hilbertPoissonIntegralPRM`. -/
theorem hilbertPoissonIntegralPRM_indicatorConstLp {P : Measure Ω} {N : Ω → Measure L}
    {ℓ : Measure L} [SigmaFinite ℓ] (hN : IsPoissonRandomMeasure P N ℓ)
    {A : Set L} (hA : MeasurableSet A) (hℓA : ℓ A ≠ ⊤) (v : H) :
    ⇑(hilbertPoissonIntegralPRM hN (indicatorConstLp (μ := ℓ) 2 hA hℓA v)) =ᵐ[P]
      fun ω ↦ ((N ω A).toReal - (ℓ A).toReal) • v := by
  have hmp : MeasurePreserving N P ℓ.poissonLaw := ⟨hN.measurable, map_eq_poissonLaw hN⟩
  have h1 := hmp.quasiMeasurePreserving.ae (hilbertPoissonIntegral_indicatorConstLp ℓ hA hℓA v)
  filter_upwards [hilbertPoissonIntegralPRM_ae_eq hN (indicatorConstLp (μ := ℓ) 2 hA hℓA v),
    h1] with ω hae1 hae2
  exact hae1.trans hae2

/-- Bounded linear operators commute with `hilbertPoissonIntegralPRM`. -/
theorem hilbertPoissonIntegralPRM_compLpL {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] [CompleteSpace H'] [MeasurableSpace H'] [BorelSpace H']
    {P : Measure Ω} {N : Ω → Measure L} {ℓ : Measure L} [SigmaFinite ℓ]
    (hN : IsPoissonRandomMeasure P N ℓ) (T : H →L[ℝ] H') (f : Lp H 2 ℓ) :
    T.compLpL 2 P (hilbertPoissonIntegralPRM hN f) =
      hilbertPoissonIntegralPRM hN (T.compLpL 2 ℓ f) := by
  have hmp : MeasurePreserving N P ℓ.poissonLaw := ⟨hN.measurable, map_eq_poissonLaw hN⟩
  have hcom := hilbertPoissonIntegral_compLpL ℓ T f
  have h1 := hmp.quasiMeasurePreserving.ae (T.coeFn_compLpL (hilbertPoissonIntegral ℓ f))
  apply Lp.ext
  filter_upwards [T.coeFn_compLpL (hilbertPoissonIntegralPRM hN f),
    hilbertPoissonIntegralPRM_ae_eq hN f, hilbertPoissonIntegralPRM_ae_eq hN (T.compLpL 2 ℓ f),
    hmp.quasiMeasurePreserving.ae (Lp.ext_iff.mp hcom), h1] with ω ha hb hc hd he
  rw [ha, hb, ← he]
  exact hd.trans hc.symm

/-- Marinelli–Prévôt–Röckner `L^p` (`p ≥ 2`) integrability for `hilbertPoissonIntegralPRM`. -/
theorem memLp_hilbertPoissonIntegralPRM {P : Measure Ω} {N : Ω → Measure L} {ℓ : Measure L}
    [SigmaFinite ℓ] (hN : IsPoissonRandomMeasure P N ℓ) {p : ℝ} (hp : 2 ≤ p)
    {f : Lp H 2 ℓ} (hf : MemLp f (ENNReal.ofReal p) ℓ) :
    MemLp (hilbertPoissonIntegralPRM hN f) (ENNReal.ofReal p) P :=
  ((memLp_hilbertPoissonIntegral ℓ hp hf).comp_measurePreserving
    ⟨hN.measurable, map_eq_poissonLaw hN⟩).ae_eq (hilbertPoissonIntegralPRM_ae_eq hN f).symm

/-- Marinelli–Prévôt–Röckner `L^p` (`p ≥ 2`) moment inequality for `hilbertPoissonIntegralPRM`. -/
theorem integral_norm_rpow_hilbertPoissonIntegralPRM_le {P : Measure Ω} {N : Ω → Measure L}
    {ℓ : Measure L} [SigmaFinite ℓ] (hN : IsPoissonRandomMeasure P N ℓ) {p : ℝ} (hp : 2 ≤ p)
    {f : Lp H 2 ℓ} (hf : MemLp f (ENNReal.ofReal p) ℓ) :
    ∫ ω, ‖hilbertPoissonIntegralPRM hN f ω‖ ^ p ∂P ≤
      hilbertPoissonLpConst p * (∫ x, ‖f x‖ ^ p ∂ℓ + (∫ x, ‖f x‖ ^ 2 ∂ℓ) ^ (p / 2)) := by
  have hmp : MeasurePreserving N P ℓ.poissonLaw := ⟨hN.measurable, map_eq_poissonLaw hN⟩
  have hae_p : (fun ω ↦ ‖hilbertPoissonIntegralPRM hN f ω‖ ^ p) =ᵐ[P]
      fun ω ↦ ‖hilbertPoissonIntegral ℓ f (N ω)‖ ^ p :=
    (hilbertPoissonIntegralPRM_ae_eq hN f).mono fun ω hω ↦ by dsimp only; rw [hω]
  have hm : AEStronglyMeasurable (fun θ ↦ ‖hilbertPoissonIntegral ℓ f θ‖ ^ p) (P.map N) := by
    rw [hmp.map_eq]
    exact (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _).norm
  rw [integral_congr_ae hae_p]
  change ∫ ω, (fun θ ↦ ‖hilbertPoissonIntegral ℓ f θ‖ ^ p) (N ω) ∂P ≤ _
  rw [← integral_map hmp.aemeasurable hm, hmp.map_eq]
  exact integral_norm_rpow_hilbertPoissonIntegral_le ℓ hp hf

end

/-! ### Non-degenerate 2D Hilbert-space witness -/

section

/-- Concrete non-degenerate 2D witness of `hilbertPoissonIntegral` on `EuclideanSpace ℝ (Fin 2)`
over `L = Fin 2` with counting intensity `Measure.count`: for
`f i = EuclideanSpace.single i (1 : ℝ)`, the compensated Poisson integral satisfies
`‖hilbertPoissonIntegral Measure.count f‖ ^ 2 = 2`,
`∫ θ, hilbertPoissonIntegral Measure.count f θ = 0`, and finite `L⁴` bound
`6 * hilbertPoissonLpConst 4`. -/
theorem exists_hilbertPoissonIntegral_witness :
    let ℓ : Measure (Fin 2) := Measure.count
    ∃ f : Lp (EuclideanSpace ℝ (Fin 2)) 2 ℓ,
      f ≠ 0 ∧
      ∫ θ, hilbertPoissonIntegral ℓ f θ ∂ℓ.poissonLaw = 0 ∧
      ∫ θ, ‖hilbertPoissonIntegral ℓ f θ‖ ^ 2 ∂ℓ.poissonLaw = 2 ∧
      MemLp (hilbertPoissonIntegral ℓ f) 4 ℓ.poissonLaw ∧
      ∫ θ, ‖hilbertPoissonIntegral ℓ f θ‖ ^ (4 : ℝ) ∂ℓ.poissonLaw ≤
        6 * hilbertPoissonLpConst 4 := by
  let ℓ : Measure (Fin 2) := Measure.count
  let f₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hf₀_norm (i : Fin 2) : ‖f₀ i‖ = 1 := by simp [f₀]
  have hf₀_m : AEStronglyMeasurable f₀ ℓ := Measurable.of_discrete.aestronglyMeasurable
  have hf₀_mem2 : MemLp f₀ 2 ℓ :=
    MemLp.of_bound hf₀_m 1 (Eventually.of_forall fun i ↦ (hf₀_norm i).le)
  have hf₀_mem4 : MemLp f₀ (ENNReal.ofReal 4) ℓ :=
    MemLp.of_bound hf₀_m 1 (Eventually.of_forall fun i ↦ (hf₀_norm i).le)
  let f : Lp (EuclideanSpace ℝ (Fin 2)) 2 ℓ := hf₀_mem2.toLp f₀
  have hf_ae : (f : Fin 2 → EuclideanSpace ℝ (Fin 2)) =ᵐ[ℓ] f₀ := hf₀_mem2.coeFn_toLp
  have hf_mem4 : MemLp (f : Fin 2 → EuclideanSpace ℝ (Fin 2)) (ENNReal.ofReal 4) ℓ :=
    hf₀_mem4.ae_eq hf_ae.symm
  have hint2 : ∫ i, ‖f i‖ ^ 2 ∂ℓ = 2 := by
    have h2_ae : (fun i ↦ ‖f i‖ ^ 2) =ᵐ[ℓ] fun _ ↦ (1 : ℝ) :=
      hf_ae.mono fun i hi ↦ by dsimp only; rw [hi, hf₀_norm i, one_pow]
    rw [integral_congr_ae h2_ae]; simp [ℓ]
  have hint4 : ∫ i, ‖f i‖ ^ (4 : ℝ) ∂ℓ = 2 := by
    have h4_ae : (fun i ↦ ‖f i‖ ^ (4 : ℝ)) =ᵐ[ℓ] fun _ ↦ (1 : ℝ) :=
      hf_ae.mono fun i hi ↦ by dsimp only; rw [hi, hf₀_norm i, Real.one_rpow]
    rw [integral_congr_ae h4_ae]; simp [ℓ]
  have hf_ne0 : f ≠ 0 := fun h0 ↦ by
    have hsq : ‖f‖ ^ 2 = 0 := by rw [congrArg norm h0]; simp
    rw [norm_sq_Lp_eq_integral, hint2] at hsq
    norm_num at hsq
  have hbd := integral_norm_rpow_hilbertPoissonIntegral_le ℓ (by norm_num : (2 : ℝ) ≤ 4) hf_mem4
  rw [hint2, hint4] at hbd
  have h4eq : (ENNReal.ofReal 4 : ℝ≥0∞) = 4 := by norm_num
  refine ⟨f, hf_ne0, integral_hilbertPoissonIntegral_eq_zero ℓ f,
    (integral_norm_sq_hilbertPoissonIntegral ℓ f).trans hint2,
    by simpa only [h4eq] using memLp_hilbertPoissonIntegral ℓ (by norm_num : (2 : ℝ) ≤ 4) hf_mem4,
    hbd.trans_eq (by norm_num; ring)⟩

end

end ProbabilityTheory
