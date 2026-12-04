module

public import PaperLib.NumberTheory.Probabilistic.SumOfDigits.Correlation
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.NumberTheory.Probabilistic.SumOfDigits.CharFun
import PaperLib.NumberTheory.Probabilistic.SumOfDigits.TransferMatrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Data.List.Destutter
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Tight

/-!
# Central Limit Theorem and Slutsky Deconvolution for Sum-of-Digits Correlations

This module develops the binary one-block counting function `PaperLib.Nat.binaryOneBlockCount`,
the standardized sum-of-digits correlation measure `PaperLib.Nat.standardizedSumOfDigitsMeasure`,
a general Slutsky deconvolution transfer principle
`PaperLib.MeasureTheory.ProbabilityMeasure.tendsto_scale_right_of_conv_tendsto`, explicit examples
and counterexamples along alternating-bit and dyadic sequences, and the central limit theorem
`PaperLib.Nat.hostenJanvresseDeLaRue_sumOfDigits_clt` (Spiegelhofer & Wallner 2023; Hosten,
Janvresse & de la Rue 2024).

## Main declarations

* `PaperLib.Nat.binaryOneBlockCount`, `PaperLib.Nat.binaryOneBlockCount_def`,
  `PaperLib.Nat.binaryOneBlockCount_zero`, `PaperLib.Nat.binaryOneBlockCount_one`,
  `PaperLib.Nat.binaryOneBlockCount_two_mul`, `PaperLib.Nat.binaryOneBlockCount_two_pow`,
  `PaperLib.Nat.binaryOneBlockCount_two_pow_mul`, `PaperLib.Nat.binaryOneBlockCount_pos_iff`:
  number of maximal contiguous blocks of `1`s in the base-`2` expansion of `t : ℕ`, its
  dyadic-scaling invariance, and its positivity characterization.
* `PaperLib.Nat.altBinarySum`, `PaperLib.Nat.altBinarySum_def`, `PaperLib.Nat.altBinarySum_zero`,
  `PaperLib.Nat.altBinarySum_succ`, `PaperLib.Nat.binaryOneBlockCount_altBinarySum`,
  `PaperLib.Nat.tendsto_binaryOneBlockCount_altBinarySum`: the alternating-bits sequence
  $t_k = \sum_{j=0}^k 4^j$, which has $k + 1$ maximal blocks of `1`s and therefore diverging
  binary one-block count.
* `PaperLib.Nat.standardizedSumOfDigitsMeasure`,
  `PaperLib.Nat.standardizedSumOfDigitsMeasure_coe`,
  `PaperLib.Nat.standardizedSumOfDigitsMeasure_two_mul`,
  `PaperLib.Nat.standardizedSumOfDigitsMeasure_two_pow`,
  `PaperLib.Nat.not_tendsto_standardizedSumOfDigitsMeasure_two_pow`: standardized correlation
  probability measures on $\mathbb{R}$, their dyadic-scaling invariance, and the failure of weak
  convergence to the standard Gaussian law $N(0, 1)$ along $t_k = 2^k$ (whose block count is
  identically $1$).
* `PaperLib.MeasureTheory.ProbabilityMeasure.tendsto_scale_right_of_conv_tendsto`: general
  Slutsky deconvolution transfer showing that weak convergence of rescaled convolutions
  $(\mu_0 * \nu_n) / \sigma_n \to \gamma$ with $s_n \to \infty$ and $\sigma_n / s_n \to 1$ implies
  weak convergence of the right factor $\nu_n / s_n \to \gamma$.
* `PaperLib.Nat.hostenJanvresseDeLaRue_sumOfDigits_clt`,
  `PaperLib.Nat.tendsto_standardizedSumOfDigitsMeasure_altBinarySum`: central limit theorem for
  `PaperLib.Nat.standardizedSumOfDigitsMeasure` when the binary one-block count diverges, proved
  via analytic transfer-matrix cumulant bounds and Lévy continuity, and its corollary on the
  alternating-bits sequence.

## References

* J. Bésineau, *Indépendance statistique d'ensembles liés à la fonction "somme des chiffres"*,
  Acta Arith. 20 (1972), 401–416, `doi:10.4064/aa-20-4-401-416`.
* M. Drmota and R. F. Tichy, *Sequences, Discrepancies and Applications*, Springer, 1997,
  `doi:10.1007/bfb0093404`.
* J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  `doi:10.1017/cbo9780511546563`.
* M. Drmota, M. Kauers, and L. Spiegelhofer, *On a Conjecture of Cusick Concerning the Sum of
  Digits of $n$ and $n + t$*, SIAM J. Discrete Math. (2016), `doi:10.1137/15m1041857`.
* L. Spiegelhofer and M. Wallner, *The binary digits of $n + t$*, Ann. Sc. Norm. Super. Pisa
  Cl. Sci. (5) 24 (2023), 1–31, `doi:10.2422/2036-2145.202105_069`.
* Y. Hosten, É. Janvresse, and T. de la Rue, *A central limit theorem for the variation of the
  sum of digits*, Ann. Inst. H. Poincaré Probab. Statist. 60 (2024), no. 2, 1125–1149,
  `doi:10.1214/22-aihp1346`.
-/

public section

open Filter MeasureTheory Nat
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.Nat

/-! ### 1. Binary One-Block Count and Alternating-Bits Sequence -/

/-- The number of maximal contiguous blocks of `1`s in the base-`2` representation of `t : ℕ`,
defined as the multiplicity of `1` after collapsing adjacent equal binary digits. -/
def binaryOneBlockCount (t : ℕ) : ℕ :=
  ((Nat.digits 2 t).destutter (· ≠ ·)).count 1

/-- Definitional equality for `PaperLib.Nat.binaryOneBlockCount`. -/
lemma binaryOneBlockCount_def (t : ℕ) :
    binaryOneBlockCount t = ((Nat.digits 2 t).destutter (· ≠ ·)).count 1 := by
  rw [binaryOneBlockCount]

private lemma count_one_destutter_cons_zero (l : List ℕ) :
    ((0 :: l).destutter (· ≠ ·)).count 1 = (l.destutter (· ≠ ·)).count 1 := by
  cases l with
  | nil => simp
  | cons a l' =>
    rw [List.destutter_cons_cons, List.destutter_cons']
    by_cases ha : (0 : ℕ) ≠ a
    · simp [ha]
    · simp only [ha, ↓reduceIte]
      have ha0 : a = 0 := by omega
      subst ha0
      rfl

private lemma count_one_destutter_cons_one_zero (l : List ℕ) :
    ((1 :: 0 :: l).destutter (· ≠ ·)).count 1 = (l.destutter (· ≠ ·)).count 1 + 1 := by
  rw [List.destutter_cons_cons]
  have hne : (1 : ℕ) ≠ 0 := by decide
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hne h), ← List.destutter_cons', List.count_cons_self,
    count_one_destutter_cons_zero]

private lemma mem_destutter_ne_of_mem {α : Type*} [DecidableEq α] {x : α} {l : List α}
    (hx : x ∈ l) : x ∈ l.destutter (· ≠ ·) := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    cases l with
    | nil => simpa using hx
    | cons b l' =>
      rw [List.destutter_cons_cons]
      by_cases hab : a ≠ b
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab h), ← List.destutter_cons', List.mem_cons]
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (ih hx')
      · have hba : a = b := not_ne_iff.mp hab
        subst hba
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd rfl h), ← List.destutter_cons']
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ih List.mem_cons_self
        · exact ih hx'

/-- At $t = 0$, the binary one-block count is $0$. -/
@[simp]
theorem binaryOneBlockCount_zero : binaryOneBlockCount 0 = 0 := by
  rw [binaryOneBlockCount_def]
  simp

/-- At $t = 1$, the binary one-block count is $1$. -/
@[simp]
theorem binaryOneBlockCount_one : binaryOneBlockCount 1 = 1 := by
  rw [binaryOneBlockCount_def]
  simp

/-- Even-shift invariance of `PaperLib.Nat.binaryOneBlockCount`: multiplying by `2` appends a
leading `0` digit in base `2` and preserves the number of maximal blocks of `1`s. -/
theorem binaryOneBlockCount_two_mul (t : ℕ) :
    binaryOneBlockCount (2 * t) = binaryOneBlockCount t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [binaryOneBlockCount_def, binaryOneBlockCount_def,
      Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < 2 * t)]
    have hmod : (2 * t) % 2 = 0 := by omega
    have hdiv : (2 * t) / 2 = t := by omega
    rw [hmod, hdiv, count_one_destutter_cons_zero]

/-- Dyadic-scaling invariance of `PaperLib.Nat.binaryOneBlockCount`: multiplying by `2 ^ k`
preserves the number of maximal blocks of `1`s. -/
theorem binaryOneBlockCount_two_pow_mul (k t : ℕ) :
    binaryOneBlockCount (2 ^ k * t) = binaryOneBlockCount t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, binaryOneBlockCount_two_mul, ih]

/-- Every power of two `2 ^ k` has exactly one maximal block of `1`s in base `2`. -/
theorem binaryOneBlockCount_two_pow (k : ℕ) : binaryOneBlockCount (2 ^ k) = 1 := by
  rw [show (2 ^ k : ℕ) = 2 ^ k * 1 from (mul_one _).symm, binaryOneBlockCount_two_pow_mul,
    binaryOneBlockCount_one]

/-- Positivity characterization of `PaperLib.Nat.binaryOneBlockCount`: a natural number has at
least one block of `1`s in base `2` if and only if it is positive. -/
theorem binaryOneBlockCount_pos_iff {t : ℕ} : 0 < binaryOneBlockCount t ↔ 0 < t := by
  constructor
  · intro hpos
    by_contra ht
    have ht0 : t = 0 := by omega
    subst ht0
    simp at hpos
  · intro ht
    rw [binaryOneBlockCount_def, List.count_pos_iff]
    refine mem_destutter_ne_of_mem ?_
    have hne : Nat.digits 2 t ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    have hlast_ne : (Nat.digits 2 t).getLast hne ≠ 0 :=
      Nat.getLast_digit_ne_zero 2 (by omega)
    have hlast_lt : (Nat.digits 2 t).getLast hne < 2 :=
      Nat.digits_lt_base (by decide : 1 < 2) (List.getLast_mem hne)
    have hlast_eq : (Nat.digits 2 t).getLast hne = 1 := by omega
    rw [← hlast_eq]
    exact List.getLast_mem hne

/-- The alternating-bits sequence $t_k = \sum_{j = 0}^k 4^j$, whose base-`2` expansion alternates
between `1` and `0` with exactly $k + 1$ isolated `1`s. -/
def altBinarySum (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), 4 ^ j

/-- Definitional equality for `PaperLib.Nat.altBinarySum`. -/
lemma altBinarySum_def (k : ℕ) : altBinarySum k = ∑ j ∈ Finset.range (k + 1), 4 ^ j := by
  rw [altBinarySum]

/-- Base evaluation of `PaperLib.Nat.altBinarySum` at $k = 0$: `altBinarySum 0 = 1`. -/
@[simp]
theorem altBinarySum_zero : altBinarySum 0 = 1 := by
  rw [altBinarySum_def]
  simp

/-- Recurrence for `PaperLib.Nat.altBinarySum`: `altBinarySum (k + 1) = 4 * altBinarySum k + 1`. -/
theorem altBinarySum_succ (k : ℕ) : altBinarySum (k + 1) = 4 * altBinarySum k + 1 := by
  rw [altBinarySum_def, altBinarySum_def, Finset.sum_range_succ']
  simp only [pow_zero, pow_succ', ← Finset.mul_sum]

private lemma altBinarySum_pos (k : ℕ) : 0 < altBinarySum k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [altBinarySum_succ]
    omega

/-- Exact binary one-block count on the alternating-bits sequence:
`binaryOneBlockCount (altBinarySum k) = k + 1`. -/
theorem binaryOneBlockCount_altBinarySum (k : ℕ) :
    binaryOneBlockCount (altBinarySum k) = k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < altBinarySum k := altBinarySum_pos k
    rw [altBinarySum_succ, binaryOneBlockCount_def,
      Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < 4 * altBinarySum k + 1)]
    have hmod1 : (4 * altBinarySum k + 1) % 2 = 1 := by omega
    have hdiv1 : (4 * altBinarySum k + 1) / 2 = 2 * altBinarySum k := by omega
    rw [hmod1, hdiv1, Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < 2 * altBinarySum k)]
    have hmod2 : (2 * altBinarySum k) % 2 = 0 := by omega
    have hdiv2 : (2 * altBinarySum k) / 2 = altBinarySum k := by omega
    rw [hmod2, hdiv2, count_one_destutter_cons_one_zero, ← binaryOneBlockCount_def, ih]

/-- The binary one-block count of the alternating-bits sequence `PaperLib.Nat.altBinarySum`
diverges to `+∞`. -/
theorem tendsto_binaryOneBlockCount_altBinarySum :
    Tendsto (fun k ↦ binaryOneBlockCount (altBinarySum k)) atTop atTop := by
  simp_rw [binaryOneBlockCount_altBinarySum]
  exact tendsto_add_atTop_nat 1

/-! ### 2. Standardized Correlation Measures and Dyadic Behavior -/

/-- The standardized sum-of-digits correlation probability measure on $\mathbb{R}$, obtained by
pushing `PaperLib.Nat.sumOfDigitsMeasure t` forward along
$d \mapsto d / \sqrt{\mathrm{Var}(\mu_t)}$. For `t > 0`, the variance is strictly positive and
this standardization is non-degenerate; for `t = 0`, the variance vanishes and the convention
`x / 0 = 0` yields the Dirac mass at `0`. -/
noncomputable def standardizedSumOfDigitsMeasure (t : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(sumOfDigitsMeasure t).toMeasure.map
      (fun d : ℤ ↦
        (d : ℝ) / Real.sqrt (ProbabilityTheory.variance (fun d : ℤ ↦ (d : ℝ))
          (sumOfDigitsMeasure t).toMeasure)),
    inferInstance⟩

/-- Underlying measure coercion for `PaperLib.Nat.standardizedSumOfDigitsMeasure`. -/
@[simp]
lemma standardizedSumOfDigitsMeasure_coe (t : ℕ) :
    (standardizedSumOfDigitsMeasure t : Measure ℝ) =
      (sumOfDigitsMeasure t).toMeasure.map
        (fun d : ℤ ↦
          (d : ℝ) / Real.sqrt (ProbabilityTheory.variance (fun d : ℤ ↦ (d : ℝ))
            (sumOfDigitsMeasure t).toMeasure)) := by
  rw [standardizedSumOfDigitsMeasure]
  rfl

/-- Even-shift invariance of `PaperLib.Nat.standardizedSumOfDigitsMeasure`. -/
theorem standardizedSumOfDigitsMeasure_two_mul (t : ℕ) :
    standardizedSumOfDigitsMeasure (2 * t) = standardizedSumOfDigitsMeasure t := by
  apply Subtype.ext
  simp only [ProbabilityMeasure.val_eq_to_measure, standardizedSumOfDigitsMeasure_coe,
    sumOfDigitsMeasure_two_mul]

/-- Every power of two `2 ^ k` has the same standardized correlation measure as `1`. -/
theorem standardizedSumOfDigitsMeasure_two_pow (k : ℕ) :
    standardizedSumOfDigitsMeasure (2 ^ k) = standardizedSumOfDigitsMeasure 1 := by
  apply Subtype.ext
  simp only [ProbabilityMeasure.val_eq_to_measure, standardizedSumOfDigitsMeasure_coe]
  rw [show (2 ^ k : ℕ) = 2 ^ k * 1 from (mul_one _).symm, sumOfDigitsMeasure_two_pow_mul]

/-- Along the dyadic sequence $t_k = 2^k$ (which has constant binary one-block count $1$), the
standardized sum-of-digits correlation measures do not converge weakly to the standard Gaussian
measure $N(0, 1)$. -/
theorem not_tendsto_standardizedSumOfDigitsMeasure_two_pow :
    ¬ Tendsto (fun k ↦ standardizedSumOfDigitsMeasure (2 ^ k)) atTop
        (𝓝 ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩) := by
  intro htend
  have hconst : Tendsto (fun _ : ℕ ↦ standardizedSumOfDigitsMeasure 1) atTop
      (𝓝 ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩) := by
    simpa only [standardizedSumOfDigitsMeasure_two_pow] using htend
  have heq : standardizedSumOfDigitsMeasure 1 =
      ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ :=
    tendsto_nhds_unique tendsto_const_nhds hconst
  have hmeas : (standardizedSumOfDigitsMeasure 1 : Measure ℝ) (Set.Ioi 1) =
      ProbabilityTheory.gaussianReal 0 1 (Set.Ioi 1) := by
    simpa only [ProbabilityMeasure.coe_mk] using
      congrArg (fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ) (Set.Ioi (1 : ℝ))) heq
  have hlhs : (standardizedSumOfDigitsMeasure 1 : Measure ℝ) (Set.Ioi 1) = 0 := by
    rw [standardizedSumOfDigitsMeasure_coe, variance_intCast_sumOfDigitsMeasure_one,
      Measure.map_apply measurable_from_top measurableSet_Ioi,
      PMF.toMeasure_apply_eq_zero_iff _ (measurableSet_Ioi.preimage measurable_from_top),
      Set.disjoint_left]
    intro d hsupp hd
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hd_gt : (1 : ℝ) < (d : ℝ) := by
      have h1 : Real.sqrt 2 < (d : ℝ) := by
        simpa [Set.mem_preimage, Set.mem_Ioi, lt_div_iff₀ hsqrt_pos] using hd
      linarith
    have hd_int : (1 : ℤ) < d := by exact_mod_cast hd_gt
    rw [PMF.mem_support_iff, sumOfDigitsMeasure_one] at hsupp
    simp only [show ¬ d ≤ 1 by omega, ↓reduceIte, ne_eq, not_true_eq_false] at hsupp
  have hrhs : 0 < ProbabilityTheory.gaussianReal 0 1 (Set.Ioi 1) := by
    rw [ProbabilityTheory.gaussianReal_apply 0 one_ne_zero,
      lintegral_pos_iff_support (ProbabilityTheory.measurable_gaussianPDF 0 1)]
    have hsupp : Function.support (ProbabilityTheory.gaussianPDF 0 1) = Set.univ := by
      ext x
      simp
    rw [hsupp, Measure.restrict_apply_univ, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  rw [hlhs] at hmeas
  exact hrhs.ne' hmeas.symm

end PaperLib.Nat

/-! ### 3. General Slutsky Deconvolution Transfer -/

namespace PaperLib.MeasureTheory.ProbabilityMeasure

private lemma norm_exp_ofReal_mul_I_sub_one_le (a : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - 1‖ ≤ |a| := by
  have hsq : ‖Complex.exp ((a : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (a / 2)) ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, Complex.one_im, mul_zero, mul_one, sub_zero,
      add_zero]
    have hcos : Real.cos a = 1 - 2 * Real.sin (a / 2) ^ 2 := by
      have h := Real.cos_two_mul' (a / 2)
      rw [show 2 * (a / 2) = a by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq (a / 2)]
    have hsin : Real.sin a = 2 * Real.sin (a / 2) * Real.cos (a / 2) := by
      have h := Real.sin_two_mul (a / 2)
      rwa [show 2 * (a / 2) = a by ring] at h
    rw [hcos, hsin]
    nlinarith [Real.sin_sq_add_cos_sq (a / 2)]
  have habs_le : ‖Complex.exp ((a : ℂ) * Complex.I) - 1‖ ≤ |2 * Real.sin (a / 2)| := by
    nlinarith [sq_abs (2 * Real.sin (a / 2)), norm_nonneg (Complex.exp ((a : ℂ) * Complex.I) - 1),
      abs_nonneg (2 * Real.sin (a / 2))]
  calc ‖Complex.exp ((a : ℂ) * Complex.I) - 1‖
      ≤ |2 * Real.sin (a / 2)| := habs_le
    _ = 2 * |Real.sin (a / 2)| := by rw [abs_mul, abs_of_nonneg (by norm_num)]
    _ ≤ 2 * |a / 2| := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := a / 2)) (by norm_num)
    _ = |a| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private lemma charFun_map_div_eq (μ : Measure ℝ) (c t : ℝ) :
    charFun (μ.map (fun x : ℝ ↦ x / c)) t = charFun μ (t / c) := by
  have hfun : (fun x : ℝ ↦ x / c) = (fun x : ℝ ↦ c⁻¹ * x) := by
    ext x
    rw [div_eq_inv_mul]
  rw [hfun, charFun_map_mul, div_eq_inv_mul]

private lemma norm_exp_ofReal_mul_ofReal_mul_I (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * (b : ℂ) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

private lemma charFun_prod_add_div (μ₀ ν : ProbabilityMeasure ℝ) (c u : ℝ) :
    charFun (((μ₀.prod ν) : ProbabilityMeasure (ℝ × ℝ)).map
        (fun p : ℝ × ℝ ↦ (p.1 + p.2) / c) : Measure ℝ) u =
      charFun (μ₀ : Measure ℝ) (u / c) * charFun (ν : Measure ℝ) (u / c) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (p.1 + p.2) / c) :=
    ((continuous_fst.add continuous_snd).div_const c).measurable
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)) := by fun_prop
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod, charFun_apply_real,
    integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]
  have hint : Integrable
      (fun p : ℝ × ℝ ↦ Complex.exp ((u : ℂ) * (((p.1 + p.2) / c : ℝ) : ℂ) * Complex.I))
      ((μ₀ : Measure ℝ).prod (ν : Measure ℝ)) := by
    refine Integrable.of_bound
      ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp ((u : ℂ) * (((p.1 + p.2) / c : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable) 1 ?_
    exact Eventually.of_forall fun p ↦ by rw [norm_exp_ofReal_mul_ofReal_mul_I]
  rw [integral_prod _ hint]
  simp_rw [show ∀ x y : ℝ,
      Complex.exp ((u : ℂ) * (((x + y) / c : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((u / c : ℝ) : ℂ) * (x : ℂ) * Complex.I) *
          Complex.exp (((u / c : ℝ) : ℂ) * (y : ℂ) * Complex.I) from fun x y ↦ by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring]
  simp_rw [integral_const_mul, integral_mul_const]
  rw [← charFun_apply_real, ← charFun_apply_real]

private lemma tendsto_charFun_scale_of_tendsto_charFun
    {ρ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ρ n)]
    {γ : ProbabilityMeasure ℝ} {r : ℕ → ℝ}
    (hρ : ∀ u : ℝ, Tendsto (fun n ↦ charFun (ρ n) u) atTop (𝓝 (charFun (γ : Measure ℝ) u)))
    (hr : Tendsto r atTop (𝓝 1)) (t : ℝ) :
    Tendsto (fun n ↦ charFun (ρ n) (r n * t)) atTop (𝓝 (charFun (γ : Measure ℝ) t)) := by
  have htight : IsTightMeasureSet (Set.range ρ) :=
    isTightMeasureSet_of_tendsto_charFun continuous_charFun.continuousAt hρ
  have hdiff : Tendsto (fun n ↦ charFun (ρ n) (r n * t) - charFun (ρ n) t) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε4 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by linarith)
    obtain ⟨K, hK_comp, hK_le⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight _ hε4
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ)
    set M : ℝ := max R 0
    have hK_bound : ∀ y ∈ K, |y| ≤ M := fun y hy ↦ by
      have hmem := hR hy
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      exact le_trans hmem (le_max_left R 0)
    have hsmall : ∀ᶠ n in atTop, M * |t| * |r n - 1| < ε / 2 := by
      have h0 : Tendsto (fun n ↦ M * |t| * |r n - 1|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ |r n - 1|) atTop (𝓝 0) := by
          simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hr
        simpa only [mul_zero] using h1.const_mul (M * |t|)
      exact h0.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hsmall] with n hn
    rw [dist_zero_right]
    have hint1 : Integrable (fun y : ℝ ↦ Complex.exp (((r n * t : ℝ) : ℂ) * (y : ℂ) * Complex.I))
        (ρ n) :=
      Integrable.of_bound
        ((by fun_prop : Continuous fun y : ℝ ↦
          Complex.exp (((r n * t : ℝ) : ℂ) * (y : ℂ) * Complex.I)).aestronglyMeasurable) 1
        (Eventually.of_forall fun y ↦ by rw [norm_exp_ofReal_mul_ofReal_mul_I])
    have hint2 : Integrable (fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) (ρ n) :=
      Integrable.of_bound
        ((by fun_prop : Continuous fun y : ℝ ↦
          Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)).aestronglyMeasurable) 1
        (Eventually.of_forall fun y ↦ by rw [norm_exp_ofReal_mul_ofReal_mul_I])
    have hsub : charFun (ρ n) (r n * t) - charFun (ρ n) t =
        ∫ y : ℝ, (Complex.exp (((r n * t : ℝ) : ℂ) * (y : ℂ) * Complex.I) -
          Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) ∂ρ n := by
      rw [charFun_apply_real, charFun_apply_real, ← integral_sub hint1 hint2]
    rw [hsub]
    have hdom_int : Integrable (fun y : ℝ ↦ M * |t| * |r n - 1| +
        Kᶜ.indicator (fun _ ↦ (2 : ℝ)) y) (ρ n) :=
      (integrable_const _).add
        ((integrable_const (2 : ℝ)).indicator hK_comp.isClosed.measurableSet.compl)
    have hnorm_le : ∀ y : ℝ,
        ‖Complex.exp (((r n * t : ℝ) : ℂ) * (y : ℂ) * Complex.I) -
          Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)‖ ≤
          M * |t| * |r n - 1| + Kᶜ.indicator (fun _ ↦ (2 : ℝ)) y := by
      intro y
      by_cases hy : y ∈ K
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy), add_zero]
        have hfac : Complex.exp (((r n * t : ℝ) : ℂ) * (y : ℂ) * Complex.I) -
            Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) =
            Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) *
              (Complex.exp ((((r n - 1) * t * y : ℝ) : ℂ) * Complex.I) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        rw [hfac, norm_mul, norm_exp_ofReal_mul_ofReal_mul_I, one_mul]
        calc ‖Complex.exp ((((r n - 1) * t * y : ℝ) : ℂ) * Complex.I) - 1‖
            ≤ |(r n - 1) * t * y| := norm_exp_ofReal_mul_I_sub_one_le _
          _ = |y| * |t| * |r n - 1| := by rw [abs_mul, abs_mul]; ring
          _ ≤ M * |t| * |r n - 1| := by
              gcongr
              exact hK_bound y hy
      · rw [Set.indicator_of_mem (Set.mem_compl hy)]
        have htri : ‖Complex.exp (((r n * t : ℝ) : ℂ) * (y : ℂ) * Complex.I) -
            Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)‖ ≤ 2 := by
          calc ‖Complex.exp (((r n * t : ℝ) : ℂ) * (y : ℂ) * Complex.I) -
                Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)‖
              ≤ ‖Complex.exp (((r n * t : ℝ) : ℂ) * (y : ℂ) * Complex.I)‖ +
                ‖Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)‖ := norm_sub_le _ _
            _ = 2 := by
                rw [norm_exp_ofReal_mul_ofReal_mul_I, norm_exp_ofReal_mul_ofReal_mul_I]
                norm_num
        have hnn : 0 ≤ M * |t| * |r n - 1| := by positivity
        linarith
    have hint_le : ‖∫ y : ℝ, (Complex.exp (((r n * t : ℝ) : ℂ) * (y : ℂ) * Complex.I) -
        Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) ∂ρ n‖ ≤
        M * |t| * |r n - 1| + 2 * (ρ n).real Kᶜ := by
      calc ‖∫ y : ℝ, (Complex.exp (((r n * t : ℝ) : ℂ) * (y : ℂ) * Complex.I) -
              Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) ∂ρ n‖
          ≤ ∫ y : ℝ, ‖Complex.exp (((r n * t : ℝ) : ℂ) * (y : ℂ) * Complex.I) -
              Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)‖ ∂ρ n :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y : ℝ, (M * |t| * |r n - 1| + Kᶜ.indicator (fun _ ↦ (2 : ℝ)) y) ∂ρ n := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              hdom_int (Eventually.of_forall hnorm_le)
        _ = M * |t| * |r n - 1| + 2 * (ρ n).real Kᶜ := by
            rw [integral_add (integrable_const _)
                ((integrable_const (2 : ℝ)).indicator hK_comp.isClosed.measurableSet.compl),
              integral_const, probReal_univ, one_smul,
              integral_indicator_const _ hK_comp.isClosed.measurableSet.compl, smul_eq_mul]
            ring
    have hKc : (ρ n).real Kᶜ ≤ ε / 4 := by
      rw [Measure.real]
      have hle := hK_le (ρ n) ⟨n, rfl⟩
      calc ((ρ n) Kᶜ).toReal ≤ (ENNReal.ofReal (ε / 4)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = ε / 4 := ENNReal.toReal_ofReal (by linarith)
    linarith
  have hadd := hdiff.add (hρ t)
  simpa only [sub_add_cancel, zero_add] using hadd

/-- **Slutsky deconvolution transfer**: if a fixed probability measure `μ₀` convolved with `ν n`
and rescaled by `σ n` converges weakly to `γ`, while `s n → +∞` and `σ n / s n → 1`, then `ν n`
rescaled by `s n` also converges weakly to `γ`. -/
theorem tendsto_scale_right_of_conv_tendsto
    (μ₀ : ProbabilityMeasure ℝ) (ν : ℕ → ProbabilityMeasure ℝ)
    (σ s : ℕ → ℝ) (γ : ProbabilityMeasure ℝ)
    (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n ↦ σ n / s n) atTop (𝓝 1))
    (hconv : Tendsto
      (fun n ↦ (μ₀.prod (ν n)).map (fun p : ℝ × ℝ ↦ (p.1 + p.2) / σ n))
      atTop (𝓝 γ)) :
    Tendsto (fun n ↦ (ν n).map (fun x : ℝ ↦ x / s n)) atTop (𝓝 γ) := by
  have hσ_atTop : Tendsto σ atTop atTop := by
    have hmul : Tendsto (fun n ↦ (σ n / s n) * s n) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop zero_lt_one hratio hs
    refine hmul.congr' ?_
    filter_upwards [hs.eventually (eventually_gt_atTop (0 : ℝ))] with n hsn
    exact div_mul_cancel₀ _ hsn.ne'
  let ρ : ℕ → Measure ℝ := fun n ↦ ((ν n).map (fun x : ℝ ↦ x / σ n) : Measure ℝ)
  have hρ_char : ∀ u : ℝ,
      Tendsto (fun n ↦ charFun (ρ n) u) atTop (𝓝 (charFun (γ : Measure ℝ) u)) := by
    intro u
    have hconv_u : Tendsto
        (fun n ↦ charFun (μ₀ : Measure ℝ) (u / σ n) * charFun (ν n : Measure ℝ) (u / σ n))
        atTop (𝓝 (charFun (γ : Measure ℝ) u)) := by
      have h1 := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hconv) u
      simpa only [charFun_prod_add_div] using h1
    have hdiv_zero : Tendsto (fun n ↦ u / σ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hσ_atTop
    have hμ₀_one : Tendsto (fun n ↦ charFun (μ₀ : Measure ℝ) (u / σ n)) atTop (𝓝 1) := by
      have h0 : charFun (μ₀ : Measure ℝ) 0 = 1 := by
        rw [charFun_zero, probReal_univ, Complex.ofReal_one]
      rw [← h0]
      exact (continuous_charFun.continuousAt.tendsto).comp hdiv_zero
    have hquot : Tendsto
        (fun n ↦ (charFun (μ₀ : Measure ℝ) (u / σ n) * charFun (ν n : Measure ℝ) (u / σ n)) /
          charFun (μ₀ : Measure ℝ) (u / σ n))
        atTop (𝓝 (charFun (γ : Measure ℝ) u / 1)) :=
      hconv_u.div hμ₀_one one_ne_zero
    rw [div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [hμ₀_one.eventually_ne one_ne_zero] with n hne
    dsimp only [ρ]
    rw [mul_div_cancel_left₀ _ hne, ProbabilityMeasure.toMeasure_map, ← charFun_map_div_eq]
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  have hscaled := tendsto_charFun_scale_of_tendsto_charFun hρ_char hratio t
  refine hscaled.congr' ?_
  filter_upwards [hσ_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hσn
  dsimp only [ρ]
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, charFun_map_div_eq,
    charFun_map_div_eq]
  congr 1
  field_simp [hσn.ne']

end PaperLib.MeasureTheory.ProbabilityMeasure

/-! ### 4. Central Limit Theorem for Sum-of-Digits Correlation Measures -/

namespace PaperLib.Nat

private lemma binaryOneBlockCount_le_sumOfDigitsVariance (t : ℕ) :
    (binaryOneBlockCount t : ℝ) ≤ sumOfDigitsVariance t := by
  rw [binaryOneBlockCount_def]
  exact binaryOneBlockCount_le_of_variance_recurrence
    sumOfDigitsVariance_zero sumOfDigitsVariance_one
    sumOfDigitsVariance_two_mul sumOfDigitsVariance_two_mul_add_one t

private lemma deriv_and_iteratedDeriv_two_of_exp_eq
    {H g : ℂ → ℂ} {ρ : ℝ} {c : ℂ} (hρ : 0 < ρ)
    (hH : DifferentiableOn ℂ H (Metric.closedBall 0 ρ))
    (hH0 : H 0 = 0)
    (heq : ∀ z ∈ Metric.closedBall 0 ρ, Complex.exp (H z) = g z)
    (hg1 : deriv g 0 = 0)
    (hg2 : iteratedDeriv 2 g 0 = c) :
    deriv H 0 = 0 ∧ iteratedDeriv 2 H 0 = c := by
  have hH_ball : DifferentiableOn ℂ H (Metric.ball 0 ρ) :=
    hH.mono Metric.ball_subset_closedBall
  have hball_mem : Metric.ball (0 : ℂ) ρ ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hρ
  have hcb_mem : Metric.closedBall (0 : ℂ) ρ ∈ 𝓝 (0 : ℂ) := Metric.closedBall_mem_nhds 0 hρ
  have hH_at : ∀ z ∈ Metric.ball (0 : ℂ) ρ, DifferentiableAt ℂ H z := fun z hz ↦
    hH_ball.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hexp_ev : (fun z ↦ Complex.exp (H z)) =ᶠ[𝓝 (0 : ℂ)] g :=
    Filter.eventually_of_mem hcb_mem heq
  have hderiv_exp : ∀ z ∈ Metric.ball (0 : ℂ) ρ,
      HasDerivAt (fun w ↦ Complex.exp (H w)) (Complex.exp (H z) * deriv H z) z := by
    intro z hz
    have h1 := (hH_at z hz).hasDerivAt.cexp
    simpa [mul_comm] using h1
  have hderiv_ev : deriv g =ᶠ[𝓝 (0 : ℂ)] fun z ↦ Complex.exp (H z) * deriv H z := by
    filter_upwards [hexp_ev.deriv, hball_mem] with z hz_eq hz_ball
    rw [← hz_eq, (hderiv_exp z hz_ball).deriv]
  have hH1 : deriv H 0 = 0 := by
    have h0 := hderiv_ev.self_of_nhds
    dsimp only at h0
    rw [hg1, hH0, Complex.exp_zero, one_mul] at h0
    exact h0.symm
  have hdH_diff : DifferentiableAt ℂ (deriv H) 0 :=
    (hH_ball.deriv Metric.isOpen_ball).differentiableAt hball_mem
  have hprod : HasDerivAt (fun z ↦ Complex.exp (H z) * deriv H z)
      ((Complex.exp (H 0) * deriv H 0) * deriv H 0 +
        Complex.exp (H 0) * deriv (deriv H) 0) 0 :=
    (hderiv_exp 0 (Metric.mem_ball_self hρ)).mul hdH_diff.hasDerivAt
  have hH2 : iteratedDeriv 2 H 0 = c := by
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hg2 ⊢
    rw [hderiv_ev.deriv_eq, hprod.deriv, hH0, hH1, Complex.exp_zero] at hg2
    simpa using hg2
  exact ⟨hH1, hH2⟩

private lemma exists_log_charFun_quadratic_bound {t : ℕ} (ht : 0 < t)
    {θ : ℝ} (hθ : |θ| ≤ 1 / 8000) :
    ∃ w : ℂ, sumOfDigitsCharFun t (θ : ℂ) = Complex.exp w ∧
      ‖w + ((sumOfDigitsVariance t : ℂ) / 2) * (θ : ℂ) ^ 2‖ ≤
        2 * (binaryOneBlockCount t : ℝ) * (|θ| / (1 / 4000 : ℝ)) ^ 3 := by
  obtain ⟨r₀, bs, hbs, hlen, ht_eq⟩ := exists_sumOfDigitsBlockNat ht
  set ρ : ℝ := 1 / 4000
  have hρ : 0 < ρ := by norm_num [ρ]
  let H : ℂ → ℂ := sumOfDigitsBlockLogSum bs
  have hH_diff : DifferentiableOn ℂ H (Metric.closedBall 0 ρ) :=
    differentiableOn_sumOfDigitsBlockLogSum hbs
  have hH_zero : H 0 = 0 := sumOfDigitsBlockLogSum_zero hbs
  have hH_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ‖H z‖ ≤ (bs.length : ℝ) :=
    fun z hz ↦ norm_sumOfDigitsBlockLogSum_le hbs hz
  have hH_exp : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ,
      Complex.exp (H z) = sumOfDigitsCharFun t z := by
    intro z hz
    have hz_norm : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hz_lt : ‖z‖ < 1 / 2 := lt_of_le_of_lt hz_norm (by norm_num [ρ])
    have hneg_lt : ‖-z‖ < 1 / 2 := by simpa [norm_neg] using hz_lt
    have hzq : 2 - Complex.exp (-z * Complex.I) ≠ 0 := two_sub_exp_neg_mul_I_ne_zero hz_lt
    have hzp : 2 - Complex.exp (z * Complex.I) ≠ 0 := by
      have h := two_sub_exp_neg_mul_I_ne_zero hneg_lt
      simpa only [neg_neg] using h
    rw [exp_sumOfDigitsBlockLogSum_eq hbs hz,
      sumOfDigitsBlockVec_eq_pair hzp hzq (sumOfDigitsCharFun_zero z) (sumOfDigitsCharFun_one z)
        (fun u ↦ sumOfDigitsCharFun_two_mul u z)
        (fun u ↦ sumOfDigitsCharFun_two_mul_add_one hzq u) bs,
      ht_eq, sumOfDigitsCharFun_two_pow_mul]
  obtain ⟨hH1, hH2⟩ := deriv_and_iteratedDeriv_two_of_exp_eq hρ hH_diff hH_zero hH_exp
    (deriv_sumOfDigitsCharFun_zero t) (iteratedDeriv_two_sumOfDigitsCharFun_zero t)
  have hθ_norm : ‖(θ : ℂ)‖ ≤ ρ / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hθ_mem : (θ : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans hθ_norm (half_le_self hρ.le)
  have hrem := PaperLib.Complex.norm_sub_quadratic_le_of_differentiableOn_closedBall hρ
    (Nat.cast_nonneg bs.length) hH_diff hH_bound hθ_norm
  rw [hH_zero, hH1, hH2, Complex.norm_real, Real.norm_eq_abs] at hrem
  refine ⟨H (θ : ℂ), (hH_exp (θ : ℂ) hθ_mem).symm, ?_⟩
  have hrew : H (θ : ℂ) -
      (0 + 0 * (θ : ℂ) + (2 : ℂ)⁻¹ * -(sumOfDigitsVariance t : ℂ) * (θ : ℂ) ^ 2) =
      H (θ : ℂ) + ((sumOfDigitsVariance t : ℂ) / 2) * (θ : ℂ) ^ 2 := by
    ring
  rw [hrew] at hrem
  have hbc : (bs.length : ℝ) = (binaryOneBlockCount t : ℝ) := by
    rw [binaryOneBlockCount_def, hlen]
  simpa only [hbc, ρ] using hrem

private lemma tendsto_charFun_standardizedSumOfDigitsMeasure
    {t : ℕ → ℕ} (hblocks : Tendsto (fun k ↦ binaryOneBlockCount (t k)) atTop atTop) (x : ℝ) :
    Tendsto (fun k ↦ MeasureTheory.charFun (standardizedSumOfDigitsMeasure (t k) : Measure ℝ) x)
      atTop (𝓝 (MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 1) x)) := by
  have hgauss : MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 1) x =
      Complex.exp (-(x : ℂ) ^ 2 / 2) := by
    rw [ProbabilityTheory.charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub]
    congr 1
    ring
  rw [hgauss]
  have hb_real : Tendsto (fun k ↦ (binaryOneBlockCount (t k) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hblocks
  have hsqrt_b : Tendsto (fun k ↦ Real.sqrt (binaryOneBlockCount (t k) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hb_real
  have hinv_sqrt : Tendsto (fun k ↦ (Real.sqrt (binaryOneBlockCount (t k) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_b
  have herr_tendsto :
      Tendsto (fun k ↦ 2 * (4000 : ℝ) ^ 3 * |x| ^ 3 *
        (Real.sqrt (binaryOneBlockCount (t k) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hinv_sqrt.const_mul (2 * (4000 : ℝ) ^ 3 * |x| ^ 3)
  have hθ_tendsto :
      Tendsto (fun k ↦ |x| * (Real.sqrt (binaryOneBlockCount (t k) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hinv_sqrt.const_mul |x|
  have hbound_ev : ∀ᶠ k in atTop,
      ∃ w : ℂ,
        MeasureTheory.charFun (standardizedSumOfDigitsMeasure (t k) : Measure ℝ) x =
          Complex.exp w ∧
        ‖w - (-(x : ℂ) ^ 2 / 2)‖ ≤
          2 * (4000 : ℝ) ^ 3 * |x| ^ 3 * (Real.sqrt (binaryOneBlockCount (t k) : ℝ))⁻¹ := by
    filter_upwards [hblocks.eventually (eventually_ge_atTop 1),
      hθ_tendsto.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8000))] with k hbk hθk
    have htk : 0 < t k := binaryOneBlockCount_pos_iff.mp (by omega)
    have hb_pos : (0 : ℝ) < (binaryOneBlockCount (t k) : ℝ) := by exact_mod_cast (by omega : 0 < _)
    have hb_le_v : (binaryOneBlockCount (t k) : ℝ) ≤ sumOfDigitsVariance (t k) :=
      binaryOneBlockCount_le_sumOfDigitsVariance (t k)
    have hv_pos : 0 < sumOfDigitsVariance (t k) := lt_of_lt_of_le hb_pos hb_le_v
    have hsb_pos : 0 < Real.sqrt (binaryOneBlockCount (t k) : ℝ) := Real.sqrt_pos.mpr hb_pos
    have hsv_pos : 0 < Real.sqrt (sumOfDigitsVariance (t k)) := Real.sqrt_pos.mpr hv_pos
    have hsb_le_sv : Real.sqrt (binaryOneBlockCount (t k) : ℝ) ≤
        Real.sqrt (sumOfDigitsVariance (t k)) := Real.sqrt_le_sqrt hb_le_v
    set θ : ℝ := x / Real.sqrt (sumOfDigitsVariance (t k))
    have hθ_abs : |θ| ≤ |x| * (Real.sqrt (binaryOneBlockCount (t k) : ℝ))⁻¹ := by
      rw [abs_div, abs_of_pos hsv_pos, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hsb_pos hsb_le_sv) (abs_nonneg x)
    have hθ_small : |θ| ≤ 1 / 8000 := le_trans hθ_abs hθk
    obtain ⟨w, hw_eq, hw_bound⟩ := exists_log_charFun_quadratic_bound htk hθ_small
    refine ⟨w, ?_, ?_⟩
    · rw [standardizedSumOfDigitsMeasure_coe, ← sumOfDigitsVariance_def,
        charFun_map_intCast_div_sumOfDigitsMeasure, hw_eq]
    · have hsq_eq : ((sumOfDigitsVariance (t k) : ℂ) / 2) * (θ : ℂ) ^ 2 = (x : ℂ) ^ 2 / 2 := by
        have hreal : sumOfDigitsVariance (t k) / 2 * θ ^ 2 = x ^ 2 / 2 := by
          dsimp only [θ]
          rw [div_pow, Real.sq_sqrt hv_pos.le]
          field_simp [hv_pos.ne']
        exact_mod_cast hreal
      have hsub : w - (-(x : ℂ) ^ 2 / 2) =
          w + ((sumOfDigitsVariance (t k) : ℂ) / 2) * (θ : ℂ) ^ 2 := by
        rw [hsq_eq]
        ring
      rw [hsub]
      refine le_trans hw_bound ?_
      have hdiv_4000 : |θ| / (1 / 4000 : ℝ) = 4000 * |θ| := by ring
      rw [hdiv_4000, mul_pow]
      have hcube : (binaryOneBlockCount (t k) : ℝ) * |θ| ^ 3 ≤
          |x| ^ 3 * (Real.sqrt (binaryOneBlockCount (t k) : ℝ))⁻¹ := by
        have hsqrt3 : Real.sqrt (sumOfDigitsVariance (t k)) ^ 3 =
            sumOfDigitsVariance (t k) * Real.sqrt (sumOfDigitsVariance (t k)) := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Real.sq_sqrt hv_pos.le]
        have h1 : |θ| ^ 3 = |x| ^ 3 / (sumOfDigitsVariance (t k) *
            Real.sqrt (sumOfDigitsVariance (t k))) := by
          dsimp only [θ]
          rw [abs_div, abs_of_pos hsv_pos, div_pow, hsqrt3]
        rw [h1, div_eq_mul_inv, ← mul_assoc, mul_comm (binaryOneBlockCount (t k) : ℝ) (|x| ^ 3),
          mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg x) 3)
        have hden_le : (binaryOneBlockCount (t k) : ℝ) *
            Real.sqrt (binaryOneBlockCount (t k) : ℝ) ≤
            sumOfDigitsVariance (t k) * Real.sqrt (sumOfDigitsVariance (t k)) :=
          mul_le_mul hb_le_v hsb_le_sv hsb_pos.le hv_pos.le
        have hden_pos : 0 < (binaryOneBlockCount (t k) : ℝ) *
            Real.sqrt (binaryOneBlockCount (t k) : ℝ) := mul_pos hb_pos hsb_pos
        calc (binaryOneBlockCount (t k) : ℝ) *
              (sumOfDigitsVariance (t k) * Real.sqrt (sumOfDigitsVariance (t k)))⁻¹
            ≤ (binaryOneBlockCount (t k) : ℝ) *
              ((binaryOneBlockCount (t k) : ℝ) * Real.sqrt (binaryOneBlockCount (t k) : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ hden_pos hden_le) hb_pos.le
          _ = (Real.sqrt (binaryOneBlockCount (t k) : ℝ))⁻¹ := by
              field_simp [hb_pos.ne', hsb_pos.ne']
      calc 2 * (binaryOneBlockCount (t k) : ℝ) * ((4000 : ℝ) ^ 3 * |θ| ^ 3)
          = 2 * (4000 : ℝ) ^ 3 * ((binaryOneBlockCount (t k) : ℝ) * |θ| ^ 3) := by ring
        _ ≤ 2 * (4000 : ℝ) ^ 3 * (|x| ^ 3 * (Real.sqrt (binaryOneBlockCount (t k) : ℝ))⁻¹) :=
            mul_le_mul_of_nonneg_left hcube (by positivity)
        _ = 2 * (4000 : ℝ) ^ 3 * |x| ^ 3 * (Real.sqrt (binaryOneBlockCount (t k) : ℝ))⁻¹ := by ring
  classical
  let wseq : ℕ → ℂ := fun k ↦
    if h : ∃ w : ℂ,
        MeasureTheory.charFun (standardizedSumOfDigitsMeasure (t k) : Measure ℝ) x =
          Complex.exp w ∧
        ‖w - (-(x : ℂ) ^ 2 / 2)‖ ≤
          2 * (4000 : ℝ) ^ 3 * |x| ^ 3 * (Real.sqrt (binaryOneBlockCount (t k) : ℝ))⁻¹
    then h.choose
    else -(x : ℂ) ^ 2 / 2
  have hw_tendsto : Tendsto wseq atTop (𝓝 (-(x : ℂ) ^ 2 / 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr_tendsto
    filter_upwards [hbound_ev] with k hk
    simp only [wseq, hk, ↓reduceDIte]
    exact hk.choose_spec.2
  have hexp_tendsto : Tendsto (fun k ↦ Complex.exp (wseq k)) atTop
      (𝓝 (Complex.exp (-(x : ℂ) ^ 2 / 2))) :=
    (Complex.continuous_exp.continuousAt.tendsto).comp hw_tendsto
  refine hexp_tendsto.congr' ?_
  filter_upwards [hbound_ev] with k hk
  simp only [wseq, hk, ↓reduceDIte]
  exact hk.choose_spec.1.symm

/-- **Central limit theorem for sum-of-digits correlation measures**
(Spiegelhofer & Wallner, *Ann. Sc. Norm. Super. Pisa Cl. Sci.* (5) 24 (2023), 1–31, Thm. 1.1;
Hosten, Janvresse & de la Rue, *Ann. Inst. H. Poincaré Probab. Statist.* 60 (2024), no. 2,
1125–1149, Thm. 1.1): if the number of maximal blocks of `1`s in the binary expansion of `t k`
tends to `+∞`, then the standardized correlation measures `standardizedSumOfDigitsMeasure (t k)`
converge weakly to the standard Gaussian measure `N(0, 1)`. -/
theorem hostenJanvresseDeLaRue_sumOfDigits_clt
    {t : ℕ → ℕ}
    (hblocks : Tendsto (fun k ↦ binaryOneBlockCount (t k)) atTop atTop) :
    Tendsto (fun k ↦ standardizedSumOfDigitsMeasure (t k)) atTop
      (𝓝 ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩) :=
  MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun
    (tendsto_charFun_standardizedSumOfDigitsMeasure hblocks)

/-- Instantiation of `PaperLib.Nat.hostenJanvresseDeLaRue_sumOfDigits_clt` on the alternating-bits
sequence `PaperLib.Nat.altBinarySum`: the standardized correlation measures at
$t_k = \sum_{j=0}^k 4^j$ converge weakly to the standard Gaussian law $N(0, 1)$. -/
theorem tendsto_standardizedSumOfDigitsMeasure_altBinarySum :
    Tendsto (fun k ↦ standardizedSumOfDigitsMeasure (altBinarySum k)) atTop
      (𝓝 ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩) :=
  hostenJanvresseDeLaRue_sumOfDigits_clt tendsto_binaryOneBlockCount_altBinarySum

end PaperLib.Nat
