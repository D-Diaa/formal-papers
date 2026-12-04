module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Vector-Valued Von Bahr–Esseen $L^p$ Inequality in Inner Product Spaces ($1 \le p \le 2$)

This module extends the scalar von Bahr–Esseen $L^p$ inequality to arbitrary real inner product
spaces for all exponents $1 \le p \le 2$ with constant $2$, together with conditional and
unconditional $L^p$ moment bounds for discrete-time Hilbert-space martingale-difference sequences,
weighted noise sums with adapted or deterministic multipliers, and non-vacuity and sharpness
witnesses over `Bool` and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `InnerProductSpace.norm_add_rpow_le_two_mul`: elementary inner-product inequality for
  $1 \le p \le 2$:
  $\|a + b\|^p \le \|a\|^p + p \|a\|^{p-2} \langle a, b \rangle + 2\|b\|^p$.
* `MeasureTheory.IsMartingaleDifference.condExp_norm_martingaleSum_rpow_le_two_mul`:
  conditional von Bahr–Esseen inequality for `MeasureTheory.martingaleSum` given
  $m_0 \le \mathcal{F}_0$.
* `MeasureTheory.IsMartingaleDifference.integral_norm_martingaleSum_rpow_le_of_one_le`:
  unconditional von Bahr–Esseen $L^p$ moment bound for `MeasureTheory.martingaleSum` on a
  $\sigma$-finite filtration.
* `MeasureTheory.IsMartingaleDifference.integral_norm_weightedNoiseSum_rpow_le_two_mul`,
  `MeasureTheory.IsMartingaleDifference.integral_norm_weightedNoiseSum_deterministic_rpow_le`:
  weighted-sum specializations for `MeasureTheory.weightedNoiseSum` with strongly adapted or
  deterministic real weights.
* `InnerProductSpace.exists_norm_add_rpow_gt_two_mul_of_two_lt`,
  `InnerProductSpace.exists_norm_add_rpow_gt_mul_of_lt_two_at_one`,
  `MeasureTheory.exists_nontrivial_vectorVonBahrEsseen_bool`,
  `MeasureTheory.exists_not_isMartingaleDifference_vectorVonBahrEsseen_fails_bool`:
  non-vacuity and sharpness witnesses for $1 \le p \le 2$, constant $2$, and the
  martingale-difference hypothesis.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory InnerProductSpace

/-! ### Elementary Hilbert-space $L^p$ inequality ($1 \le p \le 2$) -/

namespace InnerProductSpace

private lemma rpow_le_tangent_of_pos {q x₀ x : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hx₀ : 0 < x₀) (hx : 0 ≤ x) :
    x ^ q ≤ x₀ ^ q + q * x₀ ^ (q - 1) * (x - x₀) := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted hq₀ (sub_nonneg.mpr hq₁)
    (div_nonneg hx hx₀.le) zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm (Real.rpow_nonneg hx₀.le q)
  rw [← Real.mul_rpow hx₀.le (div_nonneg hx hx₀.le), mul_div_cancel₀ _ hx₀.ne'] at hmul
  have hcoef : x₀ ^ q * (q * (x / x₀) + (1 - q)) = x₀ ^ q + q * x₀ ^ (q - 1) * (x - x₀) := by
    rw [Real.rpow_sub hx₀, Real.rpow_one]; field_simp [hx₀.ne']; ring
  exact hmul.trans_eq hcoef

private lemma unit_inner_rpow_le {p r u : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (hr : 0 ≤ r) (hu₁ : -r ≤ u) (hu₂ : u ≤ r) :
    (1 + 2 * u + r ^ 2) ^ (p / 2) ≤ 1 + p * u + 2 * r ^ p := by
  have hx : 0 ≤ 1 + 2 * u + r ^ 2 := by nlinarith [sq_nonneg (1 - r)]
  rcases le_or_gt r 1 with hr1 | hr1
  · have htan := rpow_le_tangent_of_pos (q := p / 2) (by linarith) (by linarith) one_pos hx
    simp only [Real.one_rpow, mul_one] at htan
    have hr_pow : r ^ 2 ≤ r ^ p := by
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp [Real.rpow_nonneg hr p]
      · exact (Real.rpow_two r).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_ge hr_pos hr1 hp₂)
    nlinarith [sq_nonneg r, Real.rpow_nonneg hr p]
  · have hr_pos : 0 < r := zero_lt_one.trans hr1
    have htan := rpow_le_tangent_of_pos (q := p / 2) (by linarith) (by linarith)
      (by positivity : 0 < r ^ 2) hx
    have hr2p : (r ^ 2) ^ (p / 2) = r ^ p := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr]; ring_nf
    have hr2p1 : (r ^ 2) ^ (p / 2 - 1) = r ^ (p - 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr]; ring_nf
    rw [hr2p, hr2p1] at htan
    have hr_sub2 : r ^ (p - 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr1.le (by linarith)
    have hcoeff : (p / 2) * r ^ (p - 2) ≤ 1 := by nlinarith [Real.rpow_nonneg hr (p - 2)]
    have hu_term : p * (r ^ (p - 2) - 1) * u ≤ p * r - p * r ^ (p - 1) := by
      have hmul := mul_le_mul_of_nonneg_left (by linarith : -u ≤ r)
        (mul_nonneg (by linarith : 0 ≤ p) (sub_nonneg.mpr hr_sub2))
      have hpow : r ^ (p - 2) * r = r ^ (p - 1) := by
        rw [← Real.rpow_add_one hr_pos.ne']; ring_nf
      rw [show p * (1 - r ^ (p - 2)) * -u = p * (r ^ (p - 2) - 1) * u by ring,
        show p * (1 - r ^ (p - 2)) * r = p * r - p * (r ^ (p - 2) * r) by ring, hpow] at hmul
      exact hmul
    have hbern := rpow_le_tangent_of_pos (by linarith : 0 ≤ 2 - p)
      (by linarith : 2 - p ≤ 1) one_pos hr
    simp only [Real.one_rpow, mul_one] at hbern
    have hbern_mul : p * r ^ (2 - p) ≤ r + p := by
      have h1 : p * r ^ (2 - p) ≤ p * ((p - 1) + (2 - p) * r) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith [sq_nonneg (p - 1)]
    have hbern_scaled := mul_le_mul_of_nonneg_right (by linarith : p * r ^ (2 - p) - p ≤ r)
      (Real.rpow_nonneg hr (p - 1))
    have hpow1 : r ^ (2 - p) * r ^ (p - 1) = r := by
      rw [← Real.rpow_add hr_pos]; ring_nf; exact Real.rpow_one r
    have hpow2 : r * r ^ (p - 1) = r ^ p := by
      rw [← Real.rpow_one_add' hr (by linarith : 1 + (p - 1) ≠ 0)]; ring_nf
    rw [show (p * r ^ (2 - p) - p) * r ^ (p - 1) =
        p * (r ^ (2 - p) * r ^ (p - 1)) - p * r ^ (p - 1) by ring, hpow1, hpow2] at hbern_scaled
    linarith

/-- Elementary Hilbert-space von Bahr–Esseen inequality for exponents `1 ≤ p ≤ 2`:
for all vectors `a b : E` in a real inner product space,
`‖a + b‖ ^ p ≤ ‖a‖ ^ p + p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ + 2 * ‖b‖ ^ p`. -/
theorem norm_add_rpow_le_two_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    ‖a + b‖ ^ p ≤ ‖a‖ ^ p + p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ + 2 * ‖b‖ ^ p := by
  by_cases ha : a = 0
  · simp only [ha, zero_add, norm_zero, Real.zero_rpow (by linarith : p ≠ 0), inner_zero_left,
      mul_zero, add_zero]
    linarith [Real.rpow_nonneg (norm_nonneg b) p]
  · have hA : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let r : ℝ := ‖b‖ / ‖a‖; let u : ℝ := ⟪a, b⟫_ℝ / ‖a‖ ^ 2
    have hr : 0 ≤ r := div_nonneg (norm_nonneg b) hA.le
    have hu_abs : |u| ≤ r := by
      dsimp only [u, r]; rw [abs_div, abs_of_pos (sq_pos_of_pos hA)]
      exact (div_le_div_of_nonneg_right (abs_real_inner_le_norm a b) (sq_nonneg _)).trans_eq
        (by field_simp [hA.ne'])
    have hmul := mul_le_mul_of_nonneg_left
      (unit_inner_rpow_le hp₁ hp₂ hr (neg_le_of_abs_le hu_abs) (le_of_abs_le hu_abs))
      (Real.rpow_pos_of_pos hA p).le
    have hx_nn : 0 ≤ 1 + 2 * u + r ^ 2 := by nlinarith [sq_nonneg (1 - r), abs_le.mp hu_abs]
    have hlhs : ‖a‖ ^ p * (1 + 2 * u + r ^ 2) ^ (p / 2) = ‖a + b‖ ^ p := by
      rw [show ‖a‖ ^ p = (‖a‖ ^ 2) ^ (p / 2) by
            rw [← Real.rpow_two, ← Real.rpow_mul hA.le]; ring_nf,
        ← Real.mul_rpow (sq_nonneg ‖a‖) hx_nn,
        show ‖a‖ ^ 2 * (1 + 2 * u + r ^ 2) = ‖a + b‖ ^ 2 by
          dsimp only [u, r]; rw [norm_add_sq_real]; field_simp [hA.ne'],
        ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg (a + b))]; ring_nf
    have hterm1 : ‖a‖ ^ p * (p * u) = p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ := by
      dsimp only [u]; rw [Real.rpow_sub hA, Real.rpow_two]; field_simp [hA.ne']
    have hterm2 : ‖a‖ ^ p * r ^ p = ‖b‖ ^ p := by
      dsimp only [r]; rw [← Real.mul_rpow hA.le hr, mul_div_cancel₀ _ hA.ne']
    rw [hlhs] at hmul
    linarith [hterm1, hterm2]

end InnerProductSpace

/-! ### Martingale-difference and weighted-sum inequalities -/

namespace MeasureTheory

section VectorVonBahrHelpers

private lemma norm_add_rpow_le_two_rpow_mul {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp₁ : 1 ≤ p) (a b : E) :
    ‖a + b‖ ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖a‖ ^ p + ‖b‖ ^ p) := by
  have hconv := (convexOn_rpow hp₁).2 (mem_Ici.mpr (norm_nonneg a))
    (mem_Ici.mpr (norm_nonneg b)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
  rw [show (1 / 2 : ℝ) * ‖a‖ + 1 / 2 * ‖b‖ = (‖a‖ + ‖b‖) / 2 by ring,
    Real.div_rpow (add_nonneg (norm_nonneg a) (norm_nonneg b)) zero_le_two] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv h2pos.le
  rw [mul_div_cancel₀ _ h2pos.ne',
    show (2 : ℝ) ^ p * (1 / 2 * ‖a‖ ^ p + 1 / 2 * ‖b‖ ^ p) =
      (2 : ℝ) ^ (p - 1) * (‖a‖ ^ p + ‖b‖ ^ p) by
      rw [Real.rpow_sub two_pos, Real.rpow_one]; ring] at hmul
  exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le a b) (by linarith)).trans hmul

private lemma mul_rpow_sub_one_le_young {p u v : ℝ} (hp₁ : 1 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    p * u ^ (p - 1) * v ≤ (p - 1) * u ^ p + v ^ p := by
  have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg hu (p - 1)) hv
    (Real.HolderConjugate.conjExponent hp₁).symm
  rw [Real.conjExponent, ← Real.rpow_mul hu, mul_div_cancel₀ _ (by linarith)] at hy
  have hmul := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ p)
  rw [mul_add, show p * (u ^ p / (p / (p - 1))) = (p - 1) * u ^ p by
      field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith],
    show p * (v ^ p / p) = v ^ p by field_simp [show p ≠ 0 by linarith]] at hmul
  linarith

private lemma stronglyMeasurable_martingaleSum {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} (hd : IsMartingaleDifference d ℱ μ) (T : ℕ) :
    StronglyMeasurable[ℱ T] (martingaleSum d T) := by
  rw [show martingaleSum d T = ∑ k ∈ Finset.range T, d k by
    ext ω; simp only [martingaleSum_def, Finset.sum_apply]]
  exact Finset.stronglyMeasurable_sum _ fun k hk ↦
    (hd.stronglyMeasurable_succ k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))

private lemma integrable_norm_martingaleSum_rpow {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} (hd : IsMartingaleDifference d ℱ μ)
    {p : ℝ} (hp₁ : 1 ≤ p) {T : ℕ} (hint : ∀ k < T, Integrable (fun ω ↦ ‖d k ω‖ ^ p) μ) :
    Integrable (fun ω ↦ ‖martingaleSum d T ω‖ ^ p) μ := by
  induction T with
  | zero =>
    refine (integrable_zero Ω ℝ μ).congr (.of_forall fun ω ↦ ?_)
    simp [martingaleSum_zero, Real.zero_rpow (by linarith : p ≠ 0)]
  | succ k ih =>
    have haesm : AEStronglyMeasurable (fun ω ↦ ‖martingaleSum d (k + 1) ω‖ ^ p) μ :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_stronglyMeasurable
        ((stronglyMeasurable_martingaleSum hd (k + 1)).mono
          (ℱ.le (k + 1))).norm).aestronglyMeasurable
    refine (((ih fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)).add
      (hint k (Nat.lt_succ_self k))).const_mul ((2 : ℝ) ^ (p - 1))).mono' haesm
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p), martingaleSum_succ]
    exact norm_add_rpow_le_two_rpow_mul hp₁ (martingaleSum d k ω) (d k ω)

private noncomputable def gradNormPow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ) (x : E) : E := (p * ‖x‖ ^ (p - 2)) • x

private lemma inner_gradNormPow_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (a b : E) : ⟪gradNormPow p a, b⟫_ℝ = p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ := by
  simp only [gradNormPow, real_inner_smul_left, mul_assoc]

private lemma stronglyMeasurable_gradNormPow {Ω E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω → E} (hf : StronglyMeasurable[m] f) (p : ℝ) :
    StronglyMeasurable[m] (fun ω ↦ gradNormPow p (f ω)) :=
  ((measurable_const.mul (hf.norm.measurable.pow_const (p - 2))).stronglyMeasurable).smul hf

private lemma norm_gradNormPow_one_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) : ‖gradNormPow 1 a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [gradNormPow, ha]
  · rw [gradNormPow, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg a) _)), one_mul,
      show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]

private lemma norm_gradNormPow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 0 ≤ p) (a : E) : ‖gradNormPow p a‖ ≤ p * ‖a‖ ^ (p - 1) := by
  by_cases ha : a = 0
  · simp only [gradNormPow, ha, norm_zero, smul_zero]
    exact mul_nonneg hp (Real.rpow_nonneg le_rfl _)
  · rw [gradNormPow, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hp (Real.rpow_nonneg (norm_nonneg a) _)), mul_assoc,
      ← Real.rpow_add_one (norm_ne_zero_iff.mpr ha)]; ring_nf; rfl

private lemma integrable_inner_gradNormPow {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} (hd : IsMartingaleDifference d ℱ μ)
    {p : ℝ} (hp₁ : 1 ≤ p) {T : ℕ} (hint : ∀ k < T + 1, Integrable (fun ω ↦ ‖d k ω‖ ^ p) μ) :
    Integrable (fun ω ↦ ⟪gradNormPow p (martingaleSum d T ω), d T ω⟫_ℝ) μ := by
  have haesm : AEStronglyMeasurable
      (fun ω ↦ ⟪gradNormPow p (martingaleSum d T ω), d T ω⟫_ℝ) μ :=
    (continuous_inner.comp_stronglyMeasurable
      (((stronglyMeasurable_gradNormPow (stronglyMeasurable_martingaleSum hd T) p).mono
        (ℱ.le T)).prodMk
        ((hd.stronglyMeasurable_succ T).mono (ℱ.le (T + 1))))).aestronglyMeasurable
  have hS_int :=
    integrable_norm_martingaleSum_rpow hd hp₁ fun k hk ↦ hint k (Nat.lt_succ_of_lt hk)
  have hdT_int := hint T (Nat.lt_succ_self T)
  rcases eq_or_lt_of_le hp₁ with rfl | hp_lt
  · refine hdT_int.mono' haesm (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |⟪gradNormPow 1 (martingaleSum d T ω), d T ω⟫_ℝ|
        ≤ ‖gradNormPow 1 (martingaleSum d T ω)‖ * ‖d T ω‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖d T ω‖ ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          exact (mul_le_mul_of_nonneg_right (norm_gradNormPow_one_le _) (norm_nonneg _)).trans_eq
            (one_mul _)
  · refine ((hS_int.const_mul (p - 1)).add hdT_int).mono' haesm (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |⟪gradNormPow p (martingaleSum d T ω), d T ω⟫_ℝ|
        ≤ ‖gradNormPow p (martingaleSum d T ω)‖ * ‖d T ω‖ := abs_real_inner_le_norm _ _
      _ ≤ p * ‖martingaleSum d T ω‖ ^ (p - 1) * ‖d T ω‖ :=
          mul_le_mul_of_nonneg_right (norm_gradNormPow_le (by linarith) _) (norm_nonneg _)
      _ ≤ (p - 1) * ‖martingaleSum d T ω‖ ^ p + ‖d T ω‖ ^ p :=
          mul_rpow_sub_one_le_young hp_lt (norm_nonneg _) (norm_nonneg _)

private lemma condExp_inner_gradNormPow_ae_eq_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} (hd : IsMartingaleDifference d ℱ μ)
    {p : ℝ} (hp₁ : 1 ≤ p) {T : ℕ} (hint : ∀ k < T + 1, Integrable (fun ω ↦ ‖d k ω‖ ^ p) μ) :
    μ[fun ω ↦ ⟪gradNormPow p (martingaleSum d T ω), d T ω⟫_ℝ | ℱ T] =ᵐ[μ] 0 := by
  let φ : Ω → E := fun ω ↦ gradNormPow p (martingaleSum d T ω)
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
    (stronglyMeasurable_gradNormPow (stronglyMeasurable_martingaleSum hd T) p)
    (integrable_inner_gradNormPow hd hp₁ hint) (hd.integrable T)
  filter_upwards [hpull, hd.condExp_ae_eq_zero T] with ω hp hz
  change μ[fun ω' ↦ ⟪φ ω', d T ω'⟫_ℝ | ℱ T] ω = 0
  rw [show (fun ω' ↦ ⟪φ ω', d T ω'⟫_ℝ) = fun ω' ↦ (innerSL ℝ) (φ ω') (d T ω') from rfl,
    hp, hz, Pi.zero_apply, map_zero]

private lemma condExp_norm_martingaleSum_succ_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} (hd : IsMartingaleDifference d ℱ μ)
    {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {k : ℕ}
    (hint : ∀ j < k + 1, Integrable (fun ω ↦ ‖d j ω‖ ^ p) μ) :
    μ[fun ω ↦ ‖martingaleSum d (k + 1) ω‖ ^ p | ℱ k] ≤ᵐ[μ]
      μ[fun ω ↦ ‖martingaleSum d k ω‖ ^ p | ℱ k] +
        (2 : ℝ) • μ[fun ω ↦ ‖d k ω‖ ^ p | ℱ k] := by
  have hS_int :=
    integrable_norm_martingaleSum_rpow hd hp₁ fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)
  have hcross_int := integrable_inner_gradNormPow hd hp₁ hint
  have hk_int := hint k (Nat.lt_succ_self k)
  have hpt : ∀ ω, ‖martingaleSum d (k + 1) ω‖ ^ p ≤
      ‖martingaleSum d k ω‖ ^ p + ⟪gradNormPow p (martingaleSum d k ω), d k ω⟫_ℝ +
        2 * ‖d k ω‖ ^ p := fun ω ↦ by
    rw [martingaleSum_succ, inner_gradNormPow_eq]
    exact InnerProductSpace.norm_add_rpow_le_two_mul (martingaleSum d k ω) (d k ω) hp₁ hp₂
  have hm1 := condExp_mono (m := ℱ k) (integrable_norm_martingaleSum_rpow hd hp₁ hint)
    ((hS_int.add hcross_int).add (hk_int.smul (2 : ℝ))) (ae_of_all _ hpt)
  filter_upwards [hm1, condExp_add (hS_int.add hcross_int) (hk_int.smul (2 : ℝ)) (ℱ k),
    condExp_add hS_int hcross_int (ℱ k),
    condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ ‖d k ω‖ ^ p) (ℱ k),
    condExp_inner_gradNormPow_ae_eq_zero hd hp₁ hint] with ω h1 h2 h3 h4 h5
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 h3 h4 h5 ⊢
  linarith

end VectorVonBahrHelpers

section VectorVonBahrTheorems

/-- Conditional Hilbert-space von Bahr–Esseen $L^p$ inequality ($1 \le p \le 2$) for discrete-time
martingale-difference sequences: for every sub-$\sigma$-algebra $m_0 \le \mathcal{F}_0$ on a
finite measure space,
$\mathbb{E}_\mu[\|M_T\|^p \mid m_0] \le 2 \sum_{k=0}^{T-1} \mathbb{E}_\mu[\|d_k\|^p \mid m_0]$
almost surely. -/
theorem IsMartingaleDifference.condExp_norm_martingaleSum_rpow_le_two_mul
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} (hd : IsMartingaleDifference d ℱ μ)
    {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖d k ω‖ ^ p) μ)
    {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ ℱ 0) :
    μ[fun ω ↦ ‖martingaleSum d T ω‖ ^ p | m₀] ≤ᵐ[μ]
      fun ω ↦ 2 * ∑ k ∈ Finset.range T, μ[fun ω' ↦ ‖d k ω'‖ ^ p | m₀] ω := by
  induction T with
  | zero =>
    simp only [martingaleSum_zero, norm_zero, Real.zero_rpow (by linarith : p ≠ 0),
      Finset.range_zero, Finset.sum_empty, mul_zero]
    rw [show (fun _ : Ω ↦ (0 : ℝ)) = (0 : Ω → ℝ) from rfl, condExp_zero]
  | succ k ih =>
    have ih' := ih fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)
    have hce_k := condExp_norm_martingaleSum_succ_le hd hp₁ hp₂ hint
    have hm₀_k : m₀ ≤ ℱ k := hm₀.trans (ℱ.mono (Nat.zero_le k))
    have hm := condExp_mono integrable_condExp
      (integrable_condExp.add (integrable_condExp.smul (2 : ℝ))) hce_k (m := m₀)
    have htower_lhs := condExp_condExp_of_le (μ := μ) hm₀_k (ℱ.le k)
      (f := fun ω ↦ ‖martingaleSum d (k + 1) ω‖ ^ p)
    have htower_S := condExp_condExp_of_le (μ := μ) hm₀_k (ℱ.le k)
      (f := fun ω ↦ ‖martingaleSum d k ω‖ ^ p)
    have htower_d := condExp_condExp_of_le (μ := μ) hm₀_k (ℱ.le k)
      (f := fun ω ↦ ‖d k ω‖ ^ p)
    have hadd := condExp_add
      (integrable_condExp (m := ℱ k) (μ := μ) (f := fun ω ↦ ‖martingaleSum d k ω‖ ^ p))
      ((integrable_condExp (m := ℱ k) (μ := μ) (f := fun ω ↦ ‖d k ω‖ ^ p)).smul (2 : ℝ)) m₀
    have hsm := condExp_smul (μ := μ) (2 : ℝ) (μ[fun ω ↦ ‖d k ω‖ ^ p | ℱ k]) m₀
    filter_upwards [hm, htower_lhs, htower_S, htower_d, hadd, hsm, ih'] with
        ω h1 h2 h3 h4 h5 h6 hih
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5 h6 hih ⊢
    rw [h2] at h1; rw [h5, h3, h6, h4] at h1; rw [Finset.sum_range_succ, mul_add]; linarith

/-- Unconditional Hilbert-space von Bahr–Esseen $L^p$ inequality ($1 \le p \le 2$) for
discrete-time martingale-difference sequences on a $\sigma$-finite filtration:
`∫ ω, ‖martingaleSum d T ω‖ ^ p ∂μ ≤ 2 * ∑ k ∈ Finset.range T, ∫ ω, ‖d k ω‖ ^ p ∂μ`. -/
theorem IsMartingaleDifference.integral_norm_martingaleSum_rpow_le_of_one_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    (hd : IsMartingaleDifference d ℱ μ) {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖d k ω‖ ^ p) μ) :
    ∫ ω, ‖martingaleSum d T ω‖ ^ p ∂μ ≤
      2 * ∑ k ∈ Finset.range T, ∫ ω, ‖d k ω‖ ^ p ∂μ := by
  induction T with
  | zero => simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | succ k ih =>
    have ih' := ih fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)
    have hint_le : ∫ ω, μ[fun ω' ↦ ‖martingaleSum d (k + 1) ω'‖ ^ p | ℱ k] ω ∂μ ≤
        ∫ ω, (μ[fun ω' ↦ ‖martingaleSum d k ω'‖ ^ p | ℱ k] ω +
          (2 : ℝ) * μ[fun ω' ↦ ‖d k ω'‖ ^ p | ℱ k] ω) ∂μ :=
      integral_mono_ae integrable_condExp
        (integrable_condExp.add (integrable_condExp.const_mul (2 : ℝ)))
        (condExp_norm_martingaleSum_succ_le hd hp₁ hp₂ hint)
    rw [integral_condExp (ℱ.le k),
      integral_add integrable_condExp (integrable_condExp.const_mul (2 : ℝ)),
      integral_condExp (ℱ.le k), integral_const_mul, integral_condExp (ℱ.le k)] at hint_le
    rw [Finset.sum_range_succ, mul_add]; linarith

/-- Hilbert-space von Bahr–Esseen $L^p$ inequality ($1 \le p \le 2$) for
`MeasureTheory.weightedNoiseSum` with a strongly adapted real weight process `w` on a
$\sigma$-finite filtration:
$\int_\Omega \|S_T^{w, d}\|^p \, d\mu \le
2 \sum_{k=0}^{T-1} \int_\Omega |w_k|^p \|d_k\|^p \, d\mu$. -/
theorem IsMartingaleDifference.integral_norm_weightedNoiseSum_rpow_le_two_mul
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    (hd : IsMartingaleDifference d ℱ μ) {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w)
    {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint_prod : ∀ k < T, Integrable (fun ω ↦ w k ω • d k ω) μ)
    (hint_p : ∀ k < T, Integrable (fun ω ↦ ‖w k ω • d k ω‖ ^ p) μ) :
    ∫ ω, ‖weightedNoiseSum w d T ω‖ ^ p ∂μ ≤
      2 * ∑ k ∈ Finset.range T, ∫ ω, |w k ω| ^ p * ‖d k ω‖ ^ p ∂μ := by
  let w' : ℕ → Ω → ℝ := fun k ↦ if k < T then w k else 0
  have hw' : StronglyAdapted ℱ w' := fun k ↦ by
    by_cases hk : k < T
    · simpa only [w', hk, ↓reduceIte] using hw k
    · simpa only [w', hk, ↓reduceIte] using stronglyMeasurable_zero
  have hint_prod' : ∀ k, Integrable (fun ω ↦ w' k ω • d k ω) μ := fun k ↦ by
    by_cases hk : k < T
    · simpa only [w', hk, ↓reduceIte] using hint_prod k hk
    · simp only [w', hk, ↓reduceIte, Pi.zero_apply, zero_smul]
      exact (integrable_zero Ω E μ).congr (.of_forall fun _ ↦ rfl)
  have hint_p' : ∀ k < T, Integrable (fun ω ↦ ‖w' k ω • d k ω‖ ^ p) μ := fun k hk ↦ by
    simpa only [w', hk, ↓reduceIte] using hint_p k hk
  have hle :=
    (hd.smul_adapted hw' hint_prod').integral_norm_martingaleSum_rpow_le_of_one_le hp₁ hp₂ hint_p'
  have hsum : (fun ω ↦ ‖martingaleSum (fun k ω ↦ w' k ω • d k ω) T ω‖ ^ p) =
      fun ω ↦ ‖weightedNoiseSum w d T ω‖ ^ p := by
    ext ω; congr 2; simp only [martingaleSum_def, weightedNoiseSum_def]
    exact Finset.sum_congr rfl fun k hk ↦ by simp only [w', Finset.mem_range.mp hk, ↓reduceIte]
  have hrhs : ∑ k ∈ Finset.range T, ∫ ω, ‖w' k ω • d k ω‖ ^ p ∂μ =
      ∑ k ∈ Finset.range T, ∫ ω, |w k ω| ^ p * ‖d k ω‖ ^ p ∂μ :=
    Finset.sum_congr rfl fun k hk ↦ integral_congr_ae (.of_forall fun ω ↦ by
      simp only [w', Finset.mem_range.mp hk, ↓reduceIte, norm_smul, Real.norm_eq_abs,
        Real.mul_rpow (abs_nonneg _) (norm_nonneg _)])
  rw [hsum, hrhs] at hle; exact hle

/-- Hilbert-space von Bahr–Esseen $L^p$ inequality ($1 \le p \le 2$) for deterministic real
weights `w : ℕ → ℝ`, requiring only `∀ k < T, Integrable (fun ω ↦ ‖d k ω‖ ^ p) μ`. -/
theorem IsMartingaleDifference.integral_norm_weightedNoiseSum_deterministic_rpow_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    (hd : IsMartingaleDifference d ℱ μ) (w : ℕ → ℝ)
    {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖d k ω‖ ^ p) μ) :
    ∫ ω, ‖weightedNoiseSum (fun k _ ↦ w k) d T ω‖ ^ p ∂μ ≤
      2 * ∑ k ∈ Finset.range T, |w k| ^ p * ∫ ω, ‖d k ω‖ ^ p ∂μ := by
  have hint_p : ∀ k < T, Integrable (fun ω ↦ ‖w k • d k ω‖ ^ p) μ := fun k hk ↦ by
    have hpt : (fun ω ↦ ‖w k • d k ω‖ ^ p) = fun ω ↦ |w k| ^ p * ‖d k ω‖ ^ p := by
      ext ω; rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
    rw [hpt]; exact (hint k hk).const_mul (|w k| ^ p)
  have hle :=
    (hd.smul_deterministic w).integral_norm_martingaleSum_rpow_le_of_one_le hp₁ hp₂ hint_p
  have hsum : (fun ω ↦ ‖martingaleSum (fun k ω ↦ w k • d k ω) T ω‖ ^ p) =
      fun ω ↦ ‖weightedNoiseSum (fun k _ ↦ w k) d T ω‖ ^ p := by
    ext ω; simp only [martingaleSum_def, weightedNoiseSum_def]
  have hrhs : ∑ k ∈ Finset.range T, ∫ ω, ‖w k • d k ω‖ ^ p ∂μ =
      ∑ k ∈ Finset.range T, |w k| ^ p * ∫ ω, ‖d k ω‖ ^ p ∂μ :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp_rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _),
        integral_const_mul]
  rw [hsum, hrhs] at hle; exact hle

end VectorVonBahrTheorems

end MeasureTheory

/-! ### Non-vacuity and sharpness witnesses -/

namespace InnerProductSpace

private lemma exists_unit_vector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma monotoneOn_Ici_nonneg {f f' : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt f (f' s) s) (hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ f' s)
    (hf0 : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hf
    · rw [interior_Ici]; exact fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; exact fun s hs ↦ by rw [(hd s hs).deriv]; exact hnn s hs
  exact hf0 ▸ hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

private lemma one_add_mul_le_rpow_of_one_lt {r t : ℝ} (hr : 1 < r) (ht : 0 ≤ t) :
    1 + r * t ≤ (1 + t) ^ r := by
  have hf_nn := monotoneOn_Ici_nonneg
    (f := fun s ↦ (1 + s) ^ r - (1 + r * s)) (f' := fun s ↦ r * ((1 + s) ^ (r - 1) - 1))
    (((continuous_const.add continuous_id).continuousOn.rpow_const fun s hs ↦
      Or.inl (by rw [Pi.add_apply, id_eq]; linarith [Set.mem_Ici.mp hs])).sub
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn)
    (fun s hs ↦ by
      have hs0 : 1 + s ≠ 0 := by linarith [mem_Ioi.mp hs]
      have hd1 : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ r) (r * (1 + s) ^ (r - 1)) s := by
        simpa only [Function.comp_def, mul_one] using
          (Real.hasDerivAt_rpow_const (Or.inl hs0)).comp s ((hasDerivAt_id' s).const_add (1 : ℝ))
      have hd2 : HasDerivAt (fun y : ℝ ↦ 1 + r * y) r s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul r).const_add (1 : ℝ)
      convert hd1.fun_sub hd2 using 1; ring)
    (fun s hs ↦ mul_nonneg (by linarith)
      (sub_nonneg.mpr (Real.one_le_rpow (by linarith [mem_Ioi.mp hs]) (by linarith))))
    (by simp) ht
  linarith

private lemma quadratic_lower_bound_rpow {p t : ℝ} (hp : 2 < p) (ht : 0 ≤ t) :
    1 + p * t + (p * (p - 1) / 2) * t ^ 2 ≤ (1 + t) ^ p := by
  have hg_nn := monotoneOn_Ici_nonneg
    (f := fun s ↦ (1 + s) ^ p - (1 + p * s + (p * (p - 1) / 2) * s ^ 2))
    (f' := fun s ↦ p * ((1 + s) ^ (p - 1) - (1 + (p - 1) * s)))
    (((continuous_const.add continuous_id).continuousOn.rpow_const fun s hs ↦
      Or.inl (by rw [Pi.add_apply, id_eq]; linarith [Set.mem_Ici.mp hs])).sub
      ((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_id.pow 2))).continuousOn)
    (fun s hs ↦ by
      have hs0 : 1 + s ≠ 0 := by linarith [mem_Ioi.mp hs]
      have hd1 : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ p) (p * (1 + s) ^ (p - 1)) s := by
        simpa only [Function.comp_def, mul_one] using
          (Real.hasDerivAt_rpow_const (Or.inl hs0)).comp s ((hasDerivAt_id' s).const_add (1 : ℝ))
      have hd2 : HasDerivAt (fun y : ℝ ↦ 1 + p * y) p s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul p).const_add (1 : ℝ)
      have hd3 := ((hasDerivAt_id' s).fun_mul (hasDerivAt_id' s)).const_mul (p * (p - 1) / 2)
      simp_rw [← sq] at hd3
      convert hd1.fun_sub (hd2.fun_add hd3) using 1; ring)
    (fun s hs ↦ mul_nonneg (by linarith)
      (sub_nonneg.mpr (one_add_mul_le_rpow_of_one_lt (by linarith : 1 < p - 1)
        (mem_Ioi.mp hs).le)))
    (by simp) ht
  linarith

/-- Sharpness witness for the exponent upper bound `p ≤ 2` in
`InnerProductSpace.norm_add_rpow_le_two_mul`: in every nontrivial real inner product space and for
every `p > 2`, there exist vectors `a, b : E` violating the inequality. -/
theorem exists_norm_add_rpow_gt_two_mul_of_two_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {p : ℝ} (hp : 2 < p) :
    ∃ a b : E, ‖a‖ ^ p + p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ + 2 * ‖b‖ ^ p < ‖a + b‖ ^ p := by
  obtain ⟨e, he⟩ := exists_unit_vector (E := E)
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  let c : ℝ := p * (p - 1) / 8
  have hc : 0 < c := by dsimp only [c]; nlinarith
  let t : ℝ := c ^ (1 / (p - 2))
  have ht : 0 < t := Real.rpow_pos_of_pos hc _
  refine ⟨e, t • e, ?_⟩
  rw [show e + t • e = (1 + t) • e by rw [add_smul, one_smul]]
  simp only [he, Real.one_rpow, mul_one, real_inner_smul_right, hee, norm_smul,
    Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + t)]
  have hc_pow : t ^ (p - 2) = c := by
    dsimp only [t]
    rw [← Real.rpow_mul hc.le, one_div_mul_cancel (by linarith : p - 2 ≠ 0), Real.rpow_one]
  have hpow : t ^ p = t ^ 2 * c := by
    rw [show t ^ p = t ^ (2 + (p - 2)) by ring_nf, Real.rpow_add ht, Real.rpow_two, hc_pow]
  have hstrict : 2 * t ^ p < (p * (p - 1) / 2) * t ^ 2 := by
    rw [show 2 * t ^ p = (p * (p - 1) / 4) * t ^ 2 by rw [hpow]; dsimp only [c]; ring]
    exact mul_lt_mul_of_pos_right (by nlinarith) (sq_pos_of_pos ht)
  linarith [quadratic_lower_bound_rpow hp ht.le]

/-- Sharpness witness for the constant `2` at `p = 1` in
`InnerProductSpace.norm_add_rpow_le_two_mul`: in every nontrivial real inner product space, no
constant `c < 2` suffices uniformly with the linear gradient term present. -/
theorem exists_norm_add_rpow_gt_mul_of_lt_two_at_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {c : ℝ} (hc : c < 2) :
    ∃ a b : E, ‖a‖ + 1 * ‖a‖ ^ ((1 : ℝ) - 2) * ⟪a, b⟫_ℝ + c * ‖b‖ < ‖a + b‖ := by
  obtain ⟨e, he⟩ := exists_unit_vector (E := E)
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  let r : ℝ := max 2 (2 / (2 - c) + 1)
  have hr1 : 1 < r := by linarith [le_max_left 2 (2 / (2 - c) + 1)]
  have hr_bd : 2 / (2 - c) < r := by linarith [le_max_right 2 (2 / (2 - c) + 1)]
  refine ⟨e, (-r) • e, ?_⟩
  rw [show e + (-r) • e = (1 - r) • e by rw [sub_smul, one_smul, neg_smul, sub_eq_add_neg]]
  simp only [he, Real.one_rpow, one_mul, mul_one, real_inner_smul_right, hee, norm_smul,
    Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith : 0 < r),
    abs_of_neg (by linarith : 1 - r < 0)]
  have hmul : 2 < (2 - c) * r := (div_lt_iff₀' (by linarith : 0 < 2 - c)).mp hr_bd
  linarith

end InnerProductSpace

namespace MeasureTheory

private noncomputable def vecVbeFairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def vecVbeFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma vecVbeFairCoin_prob : IsProbabilityMeasure vecVbeFairCoinMeasure where
  measure_univ := by
    simp only [vecVbeFairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]

private lemma integral_vecVbeFairCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂vecVbeFairCoinMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  rw [vecVbeFairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private noncomputable def vecVbeUnitVec : EuclideanSpace ℝ (Fin 2) :=
  (3 / 5 : ℝ) • EuclideanSpace.single 0 1 + (4 / 5 : ℝ) • EuclideanSpace.single 1 1

private lemma norm_vecVbeUnitVec : ‖vecVbeUnitVec‖ = 1 := by
  have hsq : ‖vecVbeUnitVec‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]; dsimp only [vecVbeUnitVec]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    simp only [EuclideanSpace.inner_single_left, PiLp.single_apply]; norm_num
  nlinarith [norm_nonneg vecVbeUnitVec]

private noncomputable def vecVbeRademacherDiff : ℕ → Bool → EuclideanSpace ℝ (Fin 2)
  | 0, false => -vecVbeUnitVec | 0, true => vecVbeUnitVec | _ + 1, _ => 0

private lemma isMartingaleDifference_vecVbeRademacherDiff :
    IsMartingaleDifference vecVbeRademacherDiff vecVbeFairCoinFiltration
      vecVbeFairCoinMeasure := by
  let : IsProbabilityMeasure vecVbeFairCoinMeasure := vecVbeFairCoin_prob
  rw [isMartingaleDifference_iff]
  refine ⟨fun n ↦ ?_, fun _ ↦ Integrable.of_finite, fun n ↦ ?_⟩
  · cases n with
    | zero =>
      rw [show vecVbeRademacherDiff 0 =
          fun b : Bool ↦ if b = true then vecVbeUnitVec else -vecVbeUnitVec by
        ext b; cases b <;> rfl]
      let _ : MeasurableSpace Bool := ⊤
      exact StronglyMeasurable.ite trivial stronglyMeasurable_const stronglyMeasurable_const
    | succ k =>
      exact (show vecVbeRademacherDiff (k + 1) = 0 by ext; rfl) ▸ stronglyMeasurable_zero
  · cases n with
    | zero =>
      change vecVbeFairCoinMeasure[vecVbeRademacherDiff 0 | ⊥] =ᵐ[vecVbeFairCoinMeasure] 0
      rw [condExp_bot]; exact ae_of_all _ fun _ ↦ by
        rw [integral_vecVbeFairCoinMeasure]
        simp only [vecVbeRademacherDiff, Pi.zero_apply, smul_neg, add_neg_cancel]
    | succ k => rw [show vecVbeRademacherDiff (k + 1) = 0 by ext; rfl, condExp_zero]

private lemma not_isMartingaleDifference_vecVbeConst :
    ¬ IsMartingaleDifference (fun _ _ ↦ vecVbeUnitVec) vecVbeFairCoinFiltration
      vecVbeFairCoinMeasure := by
  let : IsProbabilityMeasure vecVbeFairCoinMeasure := vecVbeFairCoin_prob
  intro hmd; have h0 := hmd.condExp_ae_eq_zero 0
  rw [condExp_const (vecVbeFairCoinFiltration.le 0) vecVbeUnitVec] at h0
  have hint1 : ∫ _b, vecVbeUnitVec ∂vecVbeFairCoinMeasure = 0 := by
    simpa only [Pi.zero_apply, integral_zero] using integral_congr_ae h0
  rw [integral_vecVbeFairCoinMeasure, ← add_smul,
    show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, one_smul] at hint1
  have hn := norm_vecVbeUnitVec; rw [hint1, norm_zero] at hn; norm_num at hn

/-- Non-vacuity witness on the fair-coin probability space over `Bool` taking values in
`EuclideanSpace ℝ (Fin 2)`: the 2D Rademacher martingale-difference sequence
`d_0(true) = (3/5, 4/5)`, `d_0(false) = -(3/5, 4/5)`, `d_{n+1} = 0` is nontrivial, satisfies
`IsMartingaleDifference`, satisfies `integral_norm_martingaleSum_rpow_le_of_one_le`
strictly for every `T ≥ 1` and `1 ≤ p ≤ 2`, and satisfies the $p = 1$ triangle-inequality
equality. -/
theorem exists_nontrivial_vectorVonBahrEsseen_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (d : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ IsMartingaleDifference d ℱ μ ∧ d ≠ 0 ∧
      (∀ T ≥ 1, ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
        ∫ ω, ‖martingaleSum d T ω‖ ^ p ∂μ = 1 ∧
        ∫ ω, ‖martingaleSum d T ω‖ ^ p ∂μ <
          2 * ∑ k ∈ Finset.range T, ∫ ω, ‖d k ω‖ ^ p ∂μ) ∧
      ∀ T ≥ 1,
        ∫ ω, ‖martingaleSum d T ω‖ ^ (1 : ℝ) ∂μ =
          ∑ k ∈ Finset.range T, ∫ ω, ‖d k ω‖ ^ (1 : ℝ) ∂μ := by
  let : IsProbabilityMeasure vecVbeFairCoinMeasure := vecVbeFairCoin_prob
  have hne : vecVbeRademacherDiff ≠ 0 := fun h0 ↦ by
    have h1 : vecVbeRademacherDiff 0 true = 0 := by rw [h0]; rfl
    have hn := norm_vecVbeUnitVec
    simp only [vecVbeRademacherDiff] at h1; rw [h1, norm_zero] at hn; norm_num at hn
  have hsum_val : ∀ T ≥ 1, ∀ b : Bool, martingaleSum vecVbeRademacherDiff T b =
      if b then vecVbeUnitVec else -vecVbeUnitVec := fun T hT b ↦ by
    rw [martingaleSum_def, Finset.sum_eq_single 0 (fun k _ hk0 ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0; rfl)
      (fun h0 ↦ absurd (Finset.mem_range.mpr hT) h0)]
    cases b <;> rfl
  have hint_sum : ∀ T ≥ 1, ∀ p : ℝ,
      ∫ ω, ‖martingaleSum vecVbeRademacherDiff T ω‖ ^ p ∂vecVbeFairCoinMeasure = 1 :=
    fun T hT p ↦ by
      have hpt : ∀ b : Bool, ‖martingaleSum vecVbeRademacherDiff T b‖ ^ p = 1 := fun b ↦ by
        rw [hsum_val T hT b]; cases b <;> simp [norm_neg, norm_vecVbeUnitVec]
      simp_rw [hpt]; rw [integral_vecVbeFairCoinMeasure]; norm_num
  have hint_range : ∀ T ≥ 1, ∀ p : ℝ, 1 ≤ p →
      ∑ k ∈ Finset.range T, ∫ ω, ‖vecVbeRademacherDiff k ω‖ ^ p ∂vecVbeFairCoinMeasure = 1 :=
    fun T hT p hp₁ ↦ by
      rw [Finset.sum_eq_single 0 (fun k _ hk0 ↦ by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          simp [vecVbeRademacherDiff, Real.zero_rpow (by linarith : p ≠ 0)])
        (fun h0 ↦ absurd (Finset.mem_range.mpr hT) h0)]
      have h0 : ∀ b : Bool, ‖vecVbeRademacherDiff 0 b‖ ^ p = 1 := fun b ↦ by
        cases b <;> simp [vecVbeRademacherDiff, norm_neg, norm_vecVbeUnitVec]
      simp_rw [h0]; rw [integral_vecVbeFairCoinMeasure]; norm_num
  refine ⟨vecVbeFairCoinMeasure, vecVbeFairCoinFiltration, vecVbeRademacherDiff, inferInstance,
    vecVbeFairCoin_prob, isMartingaleDifference_vecVbeRademacherDiff, hne,
    fun T hT p hp₁ _ ↦ ?_, fun T hT ↦ ?_⟩
  · rw [hint_sum T hT p, hint_range T hT p hp₁]; norm_num
  · rw [hint_sum T hT 1, hint_range T hT 1 le_rfl]

/-- Sharpness witness on `Bool` with values in `EuclideanSpace ℝ (Fin 2)` for the
martingale-difference condition: the adapted integrable constant sequence `d _ _ = (3/5, 4/5)`
violates `IsMartingaleDifference`, and for every `1 < p ≤ 2` there exists a horizon `T : ℕ` where
`∫ ω, ‖martingaleSum d T ω‖ ^ p ∂μ` strictly exceeds
`2 * ∑ k ∈ Finset.range T, ∫ ω, ‖d k ω‖ ^ p ∂μ`. -/
theorem exists_not_isMartingaleDifference_vectorVonBahrEsseen_fails_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (d : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ StronglyAdapted ℱ d ∧
      (∀ (k : ℕ) (p : ℝ), Integrable (fun ω ↦ ‖d k ω‖ ^ p) μ) ∧
      ¬ IsMartingaleDifference d ℱ μ ∧
      ∀ p : ℝ, 1 < p → p ≤ 2 →
        ∃ T : ℕ, 2 * ∑ k ∈ Finset.range T, ∫ ω, ‖d k ω‖ ^ p ∂μ <
          ∫ ω, ‖martingaleSum d T ω‖ ^ p ∂μ := by
  let : IsProbabilityMeasure vecVbeFairCoinMeasure := vecVbeFairCoin_prob
  let d : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ vecVbeUnitVec
  refine ⟨vecVbeFairCoinMeasure, vecVbeFairCoinFiltration, d, inferInstance,
    vecVbeFairCoin_prob, fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ Integrable.of_finite,
    not_isMartingaleDifference_vecVbeConst, fun p hp₁ _ ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (p - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < p - 1)).comp tendsto_natCast_atTop_atTop
  obtain ⟨T, hT1, hT⟩ := (htend.eventually (eventually_gt_atTop (2 : ℝ))).and
    (Filter.eventually_ge_atTop (1 : ℕ)) |>.exists
  refine ⟨T, ?_⟩
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hlhs : ∑ k ∈ Finset.range T, ∫ ω, ‖d k ω‖ ^ p ∂vecVbeFairCoinMeasure = (T : ℝ) := by
    simp only [d, norm_vecVbeUnitVec, Real.one_rpow, integral_const, probReal_univ, smul_eq_mul,
      mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrhs : ∫ ω, ‖martingaleSum d T ω‖ ^ p ∂vecVbeFairCoinMeasure = (T : ℝ) ^ p := by
    have hsum : ∀ ω : Bool, ‖martingaleSum d T ω‖ ^ p = (T : ℝ) ^ p := fun ω ↦ by
      simp only [martingaleSum_def, d, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast, norm_vecVbeUnitVec, mul_one]
    simp_rw [hsum, integral_vecVbeFairCoinMeasure, smul_eq_mul]; ring
  rw [hlhs, hrhs]
  have hmul : 2 * (T : ℝ) < (T : ℝ) ^ (p - 1) * (T : ℝ) := mul_lt_mul_of_pos_right hT1 hTpos
  rwa [← Real.rpow_add_one hTpos.ne', sub_add_cancel] at hmul

end MeasureTheory
