module

public import PaperLib.Probability.Concentration.WittmannLil.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.SampleMean

/-!
# Truncated Fuk–Nagaev Concentration and Wittmann's Upper Law of the Iterated Logarithm

Truncated `(2 + α)` Fuk–Nagaev tail inequalities and Wittmann's general upper law of the iterated
logarithm:

1. **Truncated `(2 + α)` Fuk–Nagaev concentration**: one-sided and two-sided exponential-polynomial
   tail bounds `ProbabilityTheory.measureReal_sum_ge_le_fukNagaev` and
   `ProbabilityTheory.measureReal_abs_sum_ge_le_fukNagaev` for finite sums of mutually independent,
   centered real random variables uniformly bounded by `b > 0`.
2. **Wittmann's upper law of the iterated logarithm**: combining closed-ball truncation at level
   `(1 / 8) * wittmannScale sSq (nSeq k)`, Ottaviani's maximal inequality, the two-sided Fuk–Nagaev
   bound, geometric subsequence scale-ratio control, and the first Borel–Cantelli lemma yields
   almost-sure eventual prefix bounds `|∑ i < n, X i ω| ≤ (1 + ε) * wittmannScale sSq n` and
   `limsup (|∑ i < n, X i ω| / wittmannScale sSq n) ≤ 1`.

## Main declarations

- `ProbabilityTheory.measureReal_sum_ge_le_fukNagaev`,
  `ProbabilityTheory.measureReal_abs_sum_ge_le_fukNagaev`.
- `ProbabilityTheory.iIndepFun.ae_eventually_abs_sum_range_le_wittmannScale`,
  `ProbabilityTheory.iIndepFun.ae_limsup_abs_sum_div_wittmannScale_le_one`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### 1. Truncated `(2 + α)` Fuk–Nagaev concentration -/

section FukNagaev

private lemma monotone_exp_sub_quadratic :
    Monotone (fun x : ℝ ↦ Real.exp x - 1 - x - x ^ 2 / 2) := by
  refine monotone_of_deriv_nonneg (by fun_prop) fun x ↦ ?_
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
  have hd : HasDerivAt (fun y : ℝ ↦ Real.exp y - 1 - y - y ^ 2 / 2) (Real.exp x - 1 - x) x :=
    (((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)).sub h1
  rw [hd.deriv]; linarith [Real.add_one_le_exp x]

private lemma exp_sub_quadratic_nonpos_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    Real.exp u - 1 - u - u ^ 2 / 2 ≤ 0 := by
  simpa using monotone_exp_sub_quadratic hu

private lemma exp_sub_quadratic_le_exp_mul_cube_div_six {u M : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M) :
    Real.exp u - 1 - u - u ^ 2 / 2 ≤ Real.exp M / 6 * u ^ 3 := by
  let f2 : ℝ → ℝ := fun x ↦ Real.exp M * x - (Real.exp x - 1)
  have hf2 : MonotoneOn f2 (Icc 0 M) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 M) (by fun_prop) (by fun_prop) fun x hx ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ Real.exp M * y) (Real.exp M) x := by
        simpa using (hasDerivAt_id x).const_mul (Real.exp M)
      have hd : HasDerivAt f2 (Real.exp M - Real.exp x) x :=
        hlin.sub ((Real.hasDerivAt_exp x).sub_const 1)
      rw [hd.deriv]; exact sub_nonneg.mpr (Real.exp_le_exp.mpr (interior_subset hx).2)
  let f1 : ℝ → ℝ := fun x ↦ Real.exp M / 2 * x ^ 2 - (Real.exp x - 1 - x)
  have hf1 : MonotoneOn f1 (Icc 0 M) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 M) (by fun_prop) (by fun_prop) fun x hx ↦ by
      have hx' : x ∈ Icc 0 M := interior_subset hx
      have hq : HasDerivAt (fun y : ℝ ↦ Real.exp M / 2 * y ^ 2) (Real.exp M * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (Real.exp M / 2) using 1; ring
      have hd : HasDerivAt f1 (f2 x) x :=
        hq.sub (((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x))
      rw [hd.deriv]; simpa [f2] using hf2 ⟨le_rfl, hu0.trans huM⟩ hx' hx'.1
  let f0 : ℝ → ℝ := fun x ↦ Real.exp M / 6 * x ^ 3 - (Real.exp x - 1 - x - x ^ 2 / 2)
  have hf0 : MonotoneOn f0 (Icc 0 M) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 M) (by fun_prop) (by fun_prop) fun x hx ↦ by
      have hx' : x ∈ Icc 0 M := interior_subset hx
      have hc : HasDerivAt (fun y : ℝ ↦ Real.exp M / 6 * y ^ 3) (Real.exp M / 2 * x ^ 2) x := by
        convert (hasDerivAt_pow 3 x).const_mul (Real.exp M / 6) using 1; ring
      have hq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
      have hd : HasDerivAt f0 (f1 x) x :=
        hc.sub ((((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)).sub hq)
      rw [hd.deriv]; simpa [f1] using hf1 ⟨le_rfl, hu0.trans huM⟩ hx' hx'.1
  have hle := hf0 ⟨le_rfl, hu0.trans huM⟩ ⟨hu0, huM⟩ hu0
  dsimp only [f0] at hle; norm_num at hle; linarith

private lemma exp_sub_quadratic_le_exp_two_mul_rpow {α M u : ℝ} (hα1 : α ≤ 1)
    (hM : 0 < M) (hu : u ≤ M) :
    Real.exp u - 1 - u - u ^ 2 / 2 ≤ Real.exp (2 * M) * (|u| / M) ^ (2 + α) := by
  rcases le_or_gt u 0 with hu0 | hu_pos
  · exact (exp_sub_quadratic_nonpos_of_nonpos hu0).trans
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (div_nonneg (abs_nonneg u) hM.le) _))
  · rw [abs_of_pos hu_pos]
    have hfac : M ^ 3 / 6 ≤ Real.exp M := by
      simpa [Nat.factorial] using Real.pow_div_factorial_le_exp M hM.le 3
    have hcube : Real.exp M / 6 * u ^ 3 ≤ Real.exp (2 * M) * (u / M) ^ 3 := by
      calc Real.exp M / 6 * u ^ 3 = Real.exp M * (M ^ 3 / 6) * (u / M) ^ 3 := by
            field_simp [hM.ne']
        _ ≤ Real.exp M * Real.exp M * (u / M) ^ 3 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le) (by positivity)
        _ = Real.exp (2 * M) * (u / M) ^ 3 := by rw [← Real.exp_add, two_mul]
    have hrpow : (u / M) ^ 3 ≤ (u / M) ^ (2 + α) := by
      rw [← Real.rpow_natCast (u / M) 3]
      exact Real.rpow_le_rpow_of_exponent_ge (div_pos hu_pos hM) ((div_le_one hM).mpr hu)
        (by push_cast; linarith)
    exact (exp_sub_quadratic_le_exp_mul_cube_div_six hu_pos.le hu).trans
      (hcube.trans (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le))

/-- **One-sided truncated `(2 + α)` Fuk–Nagaev inequality**: for mutually independent, centered,
measurable real random variables `Z : ℕ → Ω → ℝ` uniformly bounded by `b > 0` (`|Z i ω| ≤ b`), if
`α ∈ [0, 1]`, `∑ i ∈ s, ∫ (Z i)^2 ∂μ ≤ B` (`B > 0`), and `∑ i ∈ s, ∫ |Z i|^(2 + α) ∂μ ≤ A` with
`0 < A ≤ b ^ (2 + α)`, then every `x > 0` satisfies
`μ.real {ω | x ≤ ∑ i ∈ s, Z i ω} ≤ e * (exp (-x^2 / (2 * B)) + (A / b^(2 + α)) ^ (x / (4 * b)))`.
-/
theorem measureReal_sum_ge_le_fukNagaev {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ} {α b B A x : ℝ}
    (hind : iIndepFun Z μ) (hZ : ∀ i, Measurable (Z i))
    (hmean : ∀ i, ∫ ω, Z i ω ∂μ = 0) (hb_le : ∀ i ω, |Z i ω| ≤ b)
    (hα1 : α ≤ 1) (hb : 0 < b) (hB : 0 < B) (hA : 0 < A)
    (hA_le_b : A ≤ b ^ (2 + α)) (s : Finset ℕ)
    (hvar : ∑ i ∈ s, ∫ ω, Z i ω ^ 2 ∂μ ≤ B)
    (hmom : ∑ i ∈ s, ∫ ω, |Z i ω| ^ (2 + α) ∂μ ≤ A) (hx : 0 < x) (hα0 : 0 ≤ α) :
    μ.real {ω | x ≤ ∑ i ∈ s, Z i ω} ≤
      Real.exp 1 * (Real.exp (-x ^ 2 / (2 * B)) + (A / b ^ (2 + α)) ^ (x / (4 * b))) := by
  let t₂ : ℝ := 1 / (2 * b) * Real.log (b ^ (2 + α) / A)
  have hb_rpow_pos : 0 < b ^ (2 + α) := Real.rpow_pos_of_pos hb _
  have h_ratio_ge_one : 1 ≤ b ^ (2 + α) / A := (one_le_div hA).mpr hA_le_b
  have ht₂_nn : 0 ≤ t₂ := mul_nonneg (by positivity) (Real.log_nonneg h_ratio_ge_one)
  rcases eq_or_lt_of_le ht₂_nn with ht₂0 | ht₂_pos
  · have hlog0 : Real.log (b ^ (2 + α) / A) = 0 := by
      have : 0 < 1 / (2 * b) := by positivity
      nlinarith
    have h_eq1 : b ^ (2 + α) / A = 1 := by
      by_contra hne
      exact (Real.log_pos (lt_of_le_of_ne h_ratio_ge_one (Ne.symm hne))).ne' hlog0
    rw [(div_eq_one_iff_eq hb_rpow_pos.ne').mpr ((div_eq_one_iff_eq hA.ne').mp h_eq1).symm,
      Real.one_rpow]
    nlinarith [Real.add_one_le_exp (1 : ℝ),
      measureReal_le_one (μ := μ) (s := {ω | x ≤ ∑ i ∈ s, Z i ω}),
      (Real.exp_pos (-x ^ 2 / (2 * B))).le]
  · let t : ℝ := min (x / B) t₂
    have ht_pos : 0 < t := lt_min (div_pos hx hB) ht₂_pos
    have hZ_int (i : ℕ) : Integrable (Z i) μ :=
      integrable_of_ae_abs_le (hZ i) (ae_of_all _ (hb_le i))
    have hZ2_int (i : ℕ) : Integrable (fun ω ↦ Z i ω ^ 2) μ :=
      integrable_of_ae_abs_le ((hZ i).pow_const 2) (ae_of_all _ fun ω ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb_le i ω) 2)
    have hZa_int (i : ℕ) : Integrable (fun ω ↦ |Z i ω| ^ (2 + α)) μ :=
      integrable_of_ae_abs_le
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable.comp (hZ i))
        (ae_of_all _ fun ω ↦ by
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact Real.rpow_le_rpow (abs_nonneg _) (hb_le i ω) (by linarith))
    have hexp_int (i : ℕ) : Integrable (fun ω ↦ Real.exp (t * Z i ω)) μ :=
      integrable_of_ae_abs_le (by fun_prop) (ae_of_all _ fun ω ↦ by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb_le i ω)) ht_pos.le))
    have hmgf_single (i : ℕ) : mgf (Z i) μ t ≤ Real.exp (t ^ 2 / 2 * ∫ ω, Z i ω ^ 2 ∂μ +
        Real.exp (2 * b * t) / b ^ (2 + α) * ∫ ω, |Z i ω| ^ (2 + α) ∂μ) := by
      let c_r := Real.exp (2 * b * t) / b ^ (2 + α)
      have hpt (ω : Ω) : Real.exp (t * Z i ω) ≤
          (1 + t * Z i ω) + (t ^ 2 / 2 * Z i ω ^ 2 + c_r * |Z i ω| ^ (2 + α)) := by
        have hfn := exp_sub_quadratic_le_exp_two_mul_rpow hα1 (mul_pos hb ht_pos)
          (by nlinarith [le_abs_self (Z i ω), hb_le i ω] : t * Z i ω ≤ b * t)
        have hdiv : |t * Z i ω| / (b * t) = |Z i ω| / b := by
          rw [abs_mul, abs_of_pos ht_pos]; field_simp [ht_pos.ne', hb.ne']
        rw [hdiv, Real.div_rpow (abs_nonneg _) hb.le, show 2 * (b * t) = 2 * b * t by ring] at hfn
        dsimp only [c_r]; linarith [show (t * Z i ω) ^ 2 / 2 = t ^ 2 / 2 * Z i ω ^ 2 by ring,
          show Real.exp (2 * b * t) * (|Z i ω| ^ (2 + α) / b ^ (2 + α)) =
            Real.exp (2 * b * t) / b ^ (2 + α) * |Z i ω| ^ (2 + α) by ring]
      have hint1 : Integrable (fun ω ↦ 1 + t * Z i ω) μ :=
        (integrable_const 1).add ((hZ_int i).const_mul t)
      have hint2 : Integrable (fun ω ↦ t ^ 2 / 2 * Z i ω ^ 2 + c_r * |Z i ω| ^ (2 + α)) μ :=
        ((hZ2_int i).const_mul (t ^ 2 / 2)).add ((hZa_int i).const_mul c_r)
      have hint12 : Integrable
          (fun ω ↦ (1 + t * Z i ω) + (t ^ 2 / 2 * Z i ω ^ 2 + c_r * |Z i ω| ^ (2 + α))) μ :=
        hint1.add hint2
      have hm := integral_mono (hexp_int i) hint12 hpt
      rw [integral_add hint1 hint2, integral_add (integrable_const 1) ((hZ_int i).const_mul t),
        integral_add ((hZ2_int i).const_mul _) ((hZa_int i).const_mul _), integral_const,
        probReal_univ, one_smul, integral_const_mul, hmean i, mul_zero, add_zero,
        integral_const_mul, integral_const_mul] at hm
      rw [mgf]; linarith [Real.add_one_le_exp
        (t ^ 2 / 2 * ∫ ω, Z i ω ^ 2 ∂μ + c_r * ∫ ω, |Z i ω| ^ (2 + α) ∂μ)]
    have hmgf_sum : mgf (fun ω ↦ ∑ i ∈ s, Z i ω) μ t ≤ Real.exp (t ^ 2 / 2 * B + 1) := by
      rw [hind.mgf_sum_of_aemeasurable (fun i _ ↦ (hZ i).aemeasurable)]
      have hprod := Finset.prod_le_prod₀ (s := s) (fun i _ ↦ mgf_nonneg) fun i _ ↦ hmgf_single i
      rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hprod
      refine hprod.trans (Real.exp_le_exp.mpr ?_)
      have h2bt : 2 * b * t ≤ Real.log (b ^ (2 + α) / A) := by
        have := mul_le_mul_of_nonneg_left (min_le_right (x / B) t₂) (by positivity : 0 ≤ 2 * b)
        dsimp only [t₂] at this
        rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * b ≠ 0), one_mul] at this
      have hexp_2bt := (Real.exp_le_exp.mpr h2bt).trans_eq (Real.exp_log (div_pos hb_rpow_pos hA))
      have h2 : Real.exp (2 * b * t) / b ^ (2 + α) * ∑ i ∈ s, ∫ ω, |Z i ω| ^ (2 + α) ∂μ ≤ 1 :=
        (mul_le_mul (div_le_div_of_nonneg_right hexp_2bt hb_rpow_pos.le) hmom
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (by positivity)).trans_eq (by field_simp [hb_rpow_pos.ne', hA.ne'])
      linarith [mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ t ^ 2 / 2)]
    have hchernoff : μ.real {ω | x ≤ ∑ i ∈ s, Z i ω} ≤
        Real.exp (-t * x) * mgf (fun ω ↦ ∑ i ∈ s, Z i ω) μ t := by
      let E_x := {ω | x ≤ ∑ i ∈ s, Z i ω}
      have hmeas : MeasurableSet E_x :=
        measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦ hZ i)
      have hm := integral_mono ((integrable_const (1 : ℝ)).indicator hmeas)
        ((hind.integrable_exp_mul_sum_of_aemeasurable (fun i _ ↦ (hZ i).aemeasurable)
          fun i _ ↦ hexp_int i).const_mul (Real.exp (-t * x))) fun ω ↦ by
          by_cases hω : ω ∈ E_x
          · simp only [Set.indicator_of_mem hω, ← Real.exp_add]
            exact Real.one_le_exp (by have : x ≤ _ := hω; nlinarith)
          · simp only [Set.indicator_of_notMem hω]; positivity
      rwa [integral_indicator_const _ hmeas, smul_eq_mul, mul_one, integral_const_mul, ← mgf] at hm
    have h_bound : μ.real {ω | x ≤ ∑ i ∈ s, Z i ω} ≤
        Real.exp 1 * Real.exp (-t * x + t ^ 2 / 2 * B) :=
      (hchernoff.trans (mul_le_mul_of_nonneg_left hmgf_sum (Real.exp_pos _).le)).trans_eq
        (by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
    rcases le_total (x / B) t₂ with hcase | hcase
    · rw [show -t * x + t ^ 2 / 2 * B = -x ^ 2 / (2 * B) by
        dsimp only [t]; rw [min_eq_left hcase]; field_simp [hB.ne']; ring] at h_bound
      nlinarith [Real.rpow_nonneg (div_nonneg hA.le hb_rpow_pos.le) (x / (4 * b)), Real.exp_pos 1]
    · have ht_eq : t = t₂ := min_eq_right hcase
      have hquad : -t * x + t ^ 2 / 2 * B ≤ -t₂ * x / 2 := by
        have htB : t * B ≤ x := (le_div_iff₀ hB).mp (min_le_left (x / B) t₂)
        have h1 : t * (t * B) ≤ t * x := mul_le_mul_of_nonneg_left htB ht_pos.le
        rw [ht_eq] at h1 ⊢; linarith
      have hrpow_eq : Real.exp (-t₂ * x / 2) = (A / b ^ (2 + α)) ^ (x / (4 * b)) := by
        rw [Real.rpow_def_of_pos (div_pos hA hb_rpow_pos),
          show Real.log (A / b ^ (2 + α)) = -Real.log (b ^ (2 + α) / A) by
            rw [← Real.log_inv, inv_div]]
        congr 1; dsimp only [t₂]; ring
      have hexp_le := (Real.exp_le_exp.mpr hquad).trans_eq hrpow_eq
      nlinarith [(Real.exp_pos (-x ^ 2 / (2 * B))).le, Real.exp_pos 1]

/-- **Two-sided truncated `(2 + α)` Fuk–Nagaev inequality**: symmetric absolute-value counterpart
of `ProbabilityTheory.measureReal_sum_ge_le_fukNagaev`. -/
theorem measureReal_abs_sum_ge_le_fukNagaev {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ} {α b B A x : ℝ}
    (hind : iIndepFun Z μ) (hZ : ∀ i, Measurable (Z i))
    (hmean : ∀ i, ∫ ω, Z i ω ∂μ = 0) (hb_le : ∀ i ω, |Z i ω| ≤ b)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hb : 0 < b) (hB : 0 < B) (hA : 0 < A)
    (hA_le_b : A ≤ b ^ (2 + α)) (s : Finset ℕ)
    (hvar : ∑ i ∈ s, ∫ ω, Z i ω ^ 2 ∂μ ≤ B)
    (hmom : ∑ i ∈ s, ∫ ω, |Z i ω| ^ (2 + α) ∂μ ≤ A) (hx : 0 < x) :
    μ.real {ω | x ≤ |∑ i ∈ s, Z i ω|} ≤
      2 * Real.exp 1 * (Real.exp (-x ^ 2 / (2 * B)) + (A / b ^ (2 + α)) ^ (x / (4 * b))) := by
  let Zneg : ℕ → Ω → ℝ := fun i ↦ Neg.neg ∘ Z i
  have hpos := measureReal_sum_ge_le_fukNagaev hind hZ hmean hb_le hα1 hb hB hA
    hA_le_b s hvar hmom hx hα0
  have hneg := measureReal_sum_ge_le_fukNagaev
    (hind.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg) (fun i ↦ (hZ i).neg)
    (fun i ↦ by dsimp only [Zneg, Function.comp_apply]; rw [integral_neg, hmean i, neg_zero])
    (fun i ω ↦ by simpa [Zneg] using hb_le i ω)
    hα1 hb hB hA hA_le_b s (by simpa [Zneg] using hvar) (by simpa [Zneg] using hmom) hx hα0
  have hsub : {ω | x ≤ |∑ i ∈ s, Z i ω|} ⊆
      {ω | x ≤ ∑ i ∈ s, Z i ω} ∪ {ω | x ≤ ∑ i ∈ s, Zneg i ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, Zneg, Function.comp_apply,
      Finset.sum_neg_distrib] at hω ⊢
    exact le_abs.mp hω
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (by change _ ≤ 2 * Real.exp 1 * _; linarith [hpos, hneg]))

private lemma upper_block_bad_prob_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X' : ℕ → Ω → ℝ} {sSq : ℕ → ℝ} {N : ℕ} {α δ ρ : ℝ} {k : ℕ}
    (hind' : iIndepFun X' μ) (hX'_meas : ∀ i, Measurable (X' i))
    (hmean' : ∀ i, ∫ ω, X' i ω ∂μ = 0) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hint' : ∀ i, Integrable (fun ω ↦ |X' i ω| ^ (2 + α)) μ)
    (hs_N : ∑ i ∈ Finset.range N, ∫ ω, X' i ω ^ 2 ∂μ ≤ sSq N)
    (hδ_pos : 0 < δ) (hρ : 1 < ρ) (hk_pos : 1 ≤ k)
    (hs_exp : Real.exp (Real.exp 1) < sSq N) (hlow : ρ ^ (2 * k) ≤ sSq N)
    (hS_mom_half :
      8 * (4 : ℝ) ^ (2 + α) *
        (wittmannScale sSq N ^ (-(2 + α)) * ∑ i ∈ Finset.range N, ∫ ω, |X' i ω| ^ (2 + α) ∂μ) ≤
        1 / 2) :
    let θN := wittmannScale sSq N
    let yN := (1 / 8 : ℝ) * θN
    let S_blk := θN ^ (-(2 + α)) * ∑ i ∈ Finset.range N, ∫ ω, |X' i ω| ^ (2 + α) ∂μ
    μ.real ({ω | ∃ i < N, yN < |X' i ω|} ∪
        {ω | ∃ m ≤ N, 2 * Real.sqrt (sSq N) + (1 + δ) * θN ≤
          |∑ i ∈ Finset.range m, truncClosedBallCentered μ yN (X' i) ω|}) ≤
      (8 : ℝ) ^ (2 + α) * S_blk +
        (8 / 3 : ℝ) * Real.exp 1 *
          (2 * (2 * Real.log ρ) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) +
            8 * (4 : ℝ) ^ (2 + α) * S_blk) := by
  intro θN yN S_blk
  have hs_pos : 0 < sSq N := lt_trans (Real.exp_pos _) hs_exp
  have hll_pos : 0 < Real.log (Real.log (sSq N)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_exp_exp_one_lt hs_exp)
  have hθ_pos : 0 < θN := wittmannScale_pos_of_exp_exp_one_lt hs_exp
  have hy_pos : 0 < yN := by dsimp only [yN]; positivity
  let Z : ℕ → Ω → ℝ := fun i ↦ truncClosedBallCentered μ yN (X' i)
  have hZ_meas (i : ℕ) : Measurable (Z i) := measurable_truncClosedBallCentered μ yN (hX'_meas i)
  have hindZ : iIndepFun Z μ := hind'.truncClosedBallCentered_comp yN
  have hbounds (i : ℕ) :=
    truncClosedBallCentered_bounds (hX'_meas i) (hmean' i) hα0 hα1 (hint' i) hy_pos
  have hOut_le : μ.real {ω | ∃ i < N, yN < |X' i ω|} ≤ (8 : ℝ) ^ (2 + α) * S_blk := by
    rw [show {ω | ∃ i < N, yN < |X' i ω|} = ⋃ i ∈ Finset.range N, {ω | yN < |X' i ω|} by
      ext ω; simp]
    calc μ.real (⋃ i ∈ Finset.range N, {ω | yN < |X' i ω|})
        ≤ ∑ i ∈ Finset.range N, yN ^ (-(2 + α)) * ∫ ω, |X' i ω| ^ (2 + α) ∂μ :=
          (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (hbounds i).1)
      _ = (8 : ℝ) ^ (2 + α) * S_blk := by
          rw [← Finset.mul_sum]; dsimp only [yN, S_blk]
          rw [Real.mul_rpow (by norm_num) hθ_pos.le,
            show (1 / 8 : ℝ) ^ (-(2 + α)) = (8 : ℝ) ^ (2 + α) by
              rw [show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by ring, Real.inv_rpow (by norm_num),
                Real.rpow_neg (by norm_num), inv_inv], mul_assoc]
  let α_ott : ℝ := 2 * Real.sqrt (sSq N)
  let β_ott : ℝ := (1 + δ) * θN
  have htail_ott : ∀ j ≤ N, μ.real {ω | α_ott ≤ ‖∑ i ∈ Finset.Ico j N, Z i ω‖} ≤ 1 / 4 := by
    intro j _hj
    let s_ico := Finset.Ico j N
    have hmemZ (i : ℕ) : MemLp (Z i) 2 μ := MemLp.of_bound (hZ_meas i).aestronglyMeasurable
      (2 * yN) (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact (hbounds i).2.2.1 ω)
    have hsum_sq_int : Integrable (fun ω ↦ ‖∑ i ∈ s_ico, Z i ω‖ ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_finsetSum s_ico fun i _ ↦ hmemZ i).integrable_sq
    have hortho := TauCeti.integral_norm_sum_sq_of_pairwise_indepFun
      (s := s_ico) (X := Z) (fun i _ ↦ hmemZ i) (fun i _ ↦ (hbounds i).2.2.2.1)
      (fun i _ m _ him ↦ hindZ.indepFun him)
    have hvar_ico : ∫ ω, ‖∑ i ∈ s_ico, Z i ω‖ ^ 2 ∂μ ≤ sSq N := by
      rw [hortho]
      calc ∑ i ∈ s_ico, ∫ ω, ‖Z i ω‖ ^ 2 ∂μ
          = ∑ i ∈ s_ico, ∫ ω, Z i ω ^ 2 ∂μ := by simp only [Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ i ∈ s_ico, ∫ ω, X' i ω ^ 2 ∂μ := Finset.sum_le_sum fun i _ ↦ (hbounds i).2.2.2.2.1
        _ ≤ sSq N := (Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
            fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).trans hs_N
    have hα_pos : 0 < α_ott := by dsimp only [α_ott]; positivity
    have hreal : μ.real {ω | α_ott ≤ ‖∑ i ∈ s_ico, Z i ω‖} ≤
        (∫ ω, ‖∑ i ∈ s_ico, Z i ω‖ ^ 2 ∂μ) / α_ott ^ 2 := by
      simpa only [measureReal_def, ENNReal.toReal_ofReal
        (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_pos_of_pos hα_pos).le)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (TauCeti.meas_ge_le_integral_norm_sq_div_sq hsum_sq_int hα_pos)
    have hα_sq : α_ott ^ 2 = 4 * sSq N := by
      dsimp only [α_ott]; rw [mul_pow, Real.sq_sqrt hs_pos.le]; ring
    have hdiv : (∫ ω, ‖∑ i ∈ s_ico, Z i ω‖ ^ 2 ∂μ) / α_ott ^ 2 ≤ 1 / 4 := by
      rw [hα_sq]
      exact (div_le_div_of_nonneg_right hvar_ico (by positivity)).trans_eq
        (by field_simp [hs_pos.ne'])
    exact hreal.trans hdiv
  have h_ott : (1 - (1 / 4 : ℝ)) *
      μ.real {ω | ∃ m ≤ N, α_ott + β_ott ≤ |∑ i ∈ Finset.range m, Z i ω|} ≤
      μ.real {ω | β_ott ≤ |∑ i ∈ Finset.range N, Z i ω|} := by
    simpa only [Real.norm_eq_abs] using measureReal_exists_add_le_norm_sum_range_le_of_tail_le
      (fun i ↦ (hZ_meas i).aemeasurable) hindZ N htail_ott
  let b_k : ℝ := 2 * yN
  have hb_eq : b_k = θN / 4 := by dsimp only [b_k, yN]; ring
  have hb_pos : 0 < b_k := by rw [hb_eq]; positivity
  let L_k : ℝ := Real.log (Real.log (sSq N))
  let A_raw : ℝ := 8 * ∑ i ∈ Finset.range N, ∫ ω, |X' i ω| ^ (2 + α) ∂μ
  let A_k : ℝ := A_raw + b_k ^ (2 + α) * Real.exp (-(1 + δ) * L_k)
  have hA_pos : 0 < A_k := add_pos_of_nonneg_of_pos
    (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    (mul_pos (Real.rpow_pos_of_pos hb_pos _) (Real.exp_pos _))
  have hA_div :
      A_k / b_k ^ (2 + α) = 8 * (4 : ℝ) ^ (2 + α) * S_blk + Real.exp (-(1 + δ) * L_k) := by
    dsimp only [A_k, A_raw, S_blk]
    rw [add_div, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hb_pos _).ne', hb_eq,
      Real.div_rpow hθ_pos.le (by norm_num), Real.rpow_neg hθ_pos.le]
    have h4_ne : ((4 : ℝ) ^ (2 + α)) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _).ne'
    field_simp [(Real.rpow_pos_of_pos hθ_pos _).ne', h4_ne]
  have hexp_Lk_half : Real.exp (-(1 + δ) * L_k) ≤ 1 / 2 := by
    have h1 : Real.exp (-(1 + δ) * L_k) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by dsimp only [L_k]; nlinarith [one_lt_log_log_of_exp_exp_one_lt hs_exp])
    exact h1.trans Real.exp_neg_one_lt_half.le
  have hA_le_b : A_k ≤ b_k ^ (2 + α) :=
    (div_le_one (Real.rpow_pos_of_pos hb_pos _)).mp (by rw [hA_div]; linarith)
  have hvar_Z := (Finset.sum_le_sum fun i _ ↦ (hbounds i).2.2.2.2.1).trans hs_N
  have hmom_Z : ∑ i ∈ Finset.range N, ∫ ω, |Z i ω| ^ (2 + α) ∂μ ≤ A_k := by
    have h1 : ∑ i ∈ Finset.range N, ∫ ω, |Z i ω| ^ (2 + α) ∂μ ≤ A_raw := by
      dsimp only [A_raw]; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ (hbounds i).2.2.2.2.2.2
    have h2 : 0 < b_k ^ (2 + α) * Real.exp (-(1 + δ) * L_k) :=
      mul_pos (Real.rpow_pos_of_pos hb_pos (2 + α)) (Real.exp_pos (-(1 + δ) * L_k))
    dsimp only [A_k]; linarith
  have hβ_pos : 0 < β_ott := by dsimp only [β_ott]; positivity
  have hfn := measureReal_abs_sum_ge_le_fukNagaev hindZ hZ_meas
    (fun i ↦ (hbounds i).2.2.2.1) (fun i ω ↦ (hbounds i).2.2.1 ω) hα0.le hα1 hb_pos hs_pos
    hA_pos hA_le_b (Finset.range N) hvar_Z hmom_Z hβ_pos
  have h_quad : Real.exp (-β_ott ^ 2 / (2 * sSq N)) ≤ Real.exp (-(1 + δ) * L_k) := by
    refine Real.exp_le_exp.mpr ?_
    rw [show β_ott ^ 2 = (1 + δ) ^ 2 * (2 * sSq N * L_k) by
      dsimp only [β_ott, θN]; rw [mul_pow, sq_wittmannScale_of_exp_exp_one_lt hs_exp],
      show -((1 + δ) ^ 2 * (2 * sSq N * L_k)) / (2 * sSq N) = -(1 + δ) ^ 2 * L_k by
        field_simp [hs_pos.ne']]
    have hsq_ge : 1 + δ ≤ (1 + δ) ^ 2 := by nlinarith
    dsimp only [L_k]; nlinarith [hll_pos, hsq_ge]
  have hrpow_self : (A_k / b_k ^ (2 + α)) ^ (β_ott / (4 * b_k)) ≤ A_k / b_k ^ (2 + α) := by
    rw [show β_ott / (4 * b_k) = 1 + δ by dsimp only [β_ott]; rw [hb_eq]; field_simp [hθ_pos.ne']]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (div_pos hA_pos (Real.rpow_pos_of_pos hb_pos _))
      ((div_le_one (Real.rpow_pos_of_pos hb_pos _)).mpr hA_le_b) (by linarith : (1 : ℝ) ≤ 1 + δ)
  have hexp_Lk_k : Real.exp (-(1 + δ) * L_k) ≤
      (2 * Real.log ρ) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) := by
    have hk_pos' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hlog_eq : (k : ℝ) * (2 * Real.log ρ) = Real.log (ρ ^ (2 * k)) := by
      rw [Real.log_pow]; push_cast; ring
    have hlog_ge : (k : ℝ) * (2 * Real.log ρ) ≤ Real.log (sSq N) :=
      hlog_eq.le.trans (Real.log_le_log (pow_pos (by linarith) _) hlow)
    have hlog_pos := Real.log_pos hρ
    have hlog_s_pos : 0 < Real.log (sSq N) := lt_of_lt_of_le (by positivity) hlog_ge
    calc Real.exp (-(1 + δ) * L_k) = (Real.log (sSq N)) ^ (-(1 + δ)) := by
          dsimp only [L_k]; rw [Real.rpow_def_of_pos hlog_s_pos]; congr 1; ring
      _ ≤ ((k : ℝ) * (2 * Real.log ρ)) ^ (-(1 + δ)) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hk_pos' (by positivity)) hlog_ge (by linarith)
      _ = (2 * Real.log ρ) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) := by
          rw [Real.mul_rpow hk_pos'.le (by positivity), mul_comm]
  have hfn_comb : μ.real {ω | β_ott ≤ |∑ i ∈ Finset.range N, Z i ω|} ≤
      2 * Real.exp 1 *
        (2 * (2 * Real.log ρ) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) +
          8 * (4 : ℝ) ^ (2 + α) * S_blk) :=
    hfn.trans (mul_le_mul_of_nonneg_left (by linarith [h_quad, hrpow_self, hA_div, hexp_Lk_k])
      (by positivity))
  have h1 : μ.real {ω | ∃ m ≤ N, α_ott + β_ott ≤ |∑ i ∈ Finset.range m, Z i ω|} ≤
      (4 / 3 : ℝ) * μ.real {ω | β_ott ≤ |∑ i ∈ Finset.range N, Z i ω|} := by linarith
  exact (measureReal_union_le _ _).trans (add_le_add hOut_le
    ((h1.trans (mul_le_mul_of_nonneg_left hfn_comb (by norm_num))).trans_eq (by ring)))

end FukNagaev

/-! ### 2. Wittmann's upper law of the iterated logarithm -/

namespace iIndepFun

section WittmannUpperLil

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {α : ℝ}
  (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
  (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hα0 : 0 < α) (hα1 : α ≤ 1)
  (hint : ∀ i, Integrable (fun ω ↦ |X i ω| ^ (2 + α)) μ)
  (hs_top : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) atTop atTop)
  (hs_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop
    (fun n ↦ Real.sqrt (∑ i ∈ Finset.range (n + 1), ∫ ω, X i ω ^ 2 ∂μ) /
      Real.sqrt (∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ)))
  (hs_ratio : Filter.limsup
    (fun n ↦ Real.sqrt (∑ i ∈ Finset.range (n + 1), ∫ ω, X i ω ^ 2 ∂μ) /
      Real.sqrt (∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ)) atTop ≤ 1)
  (hs_summ : ∃ N : ℕ, Real.exp (Real.exp 1) < (∑ i ∈ Finset.range N, ∫ ω, X i ω ^ 2 ∂μ) ∧
    Summable (fun k : ℕ ↦
      (wittmannScale (fun n ↦ ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) (k + N)) ^ (-(2 + α)) *
        ∫ ω, |X (k + N) ω| ^ (2 + α) ∂μ))

include hind hX hmean hα0 hα1 hint hs_top hs_bdd hs_ratio hs_summ

/-- **Upper Wittmann law of the iterated logarithm (eventual form)**: under Wittmann's hypotheses
with bounded step square-root ratios satisfying `limsup (√(sSq (n + 1)) / √(sSq n)) ≤ 1`, for every
`ε > 0`, almost surely eventually `|∑ i < n, X i ω| ≤ (1 + ε) * wittmannScale sSq n`. -/
theorem ae_eventually_abs_sum_range_le_wittmannScale {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤
        (1 + ε) * wittmannScale (fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ) n := by
  let sSq : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ
  have hs_mono : Monotone sSq := fun m n hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hs_div : Tendsto (fun n ↦ sSq (n + 1) / sSq n) atTop (𝓝 1) :=
    tendsto_div_succ_of_limsup_sqrt_div_le_one hs_mono hs_top hs_bdd hs_ratio
  let X' : ℕ → Ω → ℝ := fun i ↦ (hX i).mk (X i)
  have hX'_meas (i : ℕ) : Measurable (X' i) := (hX i).measurable_mk
  have hX'_ae (i : ℕ) : X' i =ᵐ[μ] X i := (hX i).ae_eq_mk.symm
  have hind' : iIndepFun X' μ := hind.congr fun i ↦ (hX i).ae_eq_mk
  have hmean' (i : ℕ) : ∫ ω, X' i ω ∂μ = 0 := (integral_congr_ae (hX'_ae i)).trans (hmean i)
  have hsq_eq (i : ℕ) : ∫ ω, X' i ω ^ 2 ∂μ = ∫ ω, X i ω ^ 2 ∂μ :=
    integral_congr_ae ((hX'_ae i).mono fun _ h ↦ by dsimp only; rw [h])
  have hrpow_eq (i : ℕ) : ∫ ω, |X' i ω| ^ (2 + α) ∂μ = ∫ ω, |X i ω| ^ (2 + α) ∂μ :=
    integral_congr_ae ((hX'_ae i).mono fun _ h ↦ by dsimp only; rw [h])
  have hint' (i : ℕ) : Integrable (fun ω ↦ |X' i ω| ^ (2 + α)) μ :=
    (hint i).congr ((hX'_ae i).symm.mono fun _ h ↦ by dsimp only; rw [h])
  let θ : ℕ → ℝ := wittmannScale sSq
  let d : ℕ → ℝ := fun i ↦ ∫ ω, |X' i ω| ^ (2 + α) ∂μ
  have hd_nn (i : ℕ) : 0 ≤ d i := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let δ : ℝ := min (ε / 10) (1 / 10)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_tenth : δ ≤ 1 / 10 := min_le_right _ _
  have hδ_eps : δ ≤ ε / 10 := min_le_left _ _
  let ρ : ℝ := 1 + δ
  have hρ : 1 < ρ := by linarith
  obtain ⟨N₀, hN₀_exp, hN₀_summ⟩ := hs_summ
  have hN₀_summ' : Summable (fun j : ℕ ↦ θ (j + N₀) ^ (-(2 + α)) * d (j + N₀)) :=
    hN₀_summ.congr fun j ↦ by dsimp only [θ, sSq, d]; rw [hrpow_eq]
  obtain ⟨nSeq, hn_mono, hn_top, hlow, hev_seq⟩ :=
    exists_geometric_subseq_of_tendsto_div_succ hρ hs_mono hs_top hs_div
  have hs_nk_top : Tendsto (fun k ↦ sSq (nSeq k)) atTop atTop := hs_top.comp hn_top
  have hll_nk_top : Tendsto (fun k ↦ Real.log (Real.log (sSq (nSeq k)))) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hs_nk_top
  obtain ⟨K_seq, hK_seq⟩ := eventually_atTop.mp ((hn_top.eventually_ge_atTop N₀).and hev_seq)
  let S_blk : ℕ → ℝ := fun k ↦ θ (nSeq k) ^ (-(2 + α)) * ∑ i ∈ Finset.range (nSeq k), d i
  have hS_blk_summ : Summable (fun k : ℕ ↦ S_blk (k + K_seq)) :=
    summable_wittmann_block_prefix_rpow hρ hα0 hs_mono hd_nn hn_mono hN₀_exp
      (hK_seq K_seq le_rfl).1 hlow (fun k hk ↦ (hK_seq k hk).2.1) hN₀_summ'
  have hS_blk_zero : Tendsto S_blk atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat K_seq).mp hS_blk_summ.tendsto_atTop_zero
  let C_shift : ℝ := (8 : ℝ) ^ (1 + α)
  let C_mom : ℝ := 8 * (4 : ℝ) ^ (2 + α)
  have hC_shift_zero : Tendsto (fun k ↦ C_shift * S_blk k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hS_blk_zero.const_mul C_shift
  have hC_mom_zero : Tendsto (fun k ↦ C_mom * S_blk k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hS_blk_zero.const_mul C_mom
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop (K_seq + 3)).and <|
    ((hs_nk_top.comp (tendsto_sub_atTop_nat 1)).eventually_gt_atTop (Real.exp (Real.exp 1))).and <|
    ((hll_nk_top.comp (tendsto_sub_atTop_nat 1)).eventually_ge_atTop (Real.log 2 / δ)).and <|
    (hll_nk_top.eventually_ge_atTop (8 / δ ^ 2)).and <|
    (hC_shift_zero.eventually (Iic_mem_nhds (half_pos hδ_pos))).and
    (hC_mom_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let y : ℕ → ℝ := fun k ↦ (1 / 8 : ℝ) * θ (nSeq k)
  let Bad : ℕ → Set Ω := fun k ↦
    {ω | ∃ i < nSeq k, y k < |X' i ω|} ∪
      {ω | ∃ m ≤ nSeq k, 2 * Real.sqrt (sSq (nSeq k)) + (1 + δ) * θ (nSeq k) ≤
        |∑ i ∈ Finset.range m, truncClosedBallCentered μ (y k) (X' i) ω|}
  let g_dom : ℕ → ℝ := fun k ↦ (8 : ℝ) ^ (2 + α) * S_blk k +
    (8 / 3 : ℝ) * Real.exp 1 *
      (2 * (2 * Real.log ρ) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) + C_mom * S_blk k)
  have h_prob_le (k : ℕ) (hk : K₀ ≤ k) : μ.real (Bad k) ≤ g_dom k := by
    obtain ⟨hk_ge, hs_prev_exp, _, _, _, hS_mom_half⟩ := hK₀ k hk
    dsimp only [Function.comp_apply] at hs_prev_exp
    have hs_k_exp : Real.exp (Real.exp 1) < sSq (nSeq k) :=
      hs_prev_exp.trans_le (hs_mono (hn_mono (by omega : k - 1 ≤ k)))
    have hs_N_eq : ∑ i ∈ Finset.range (nSeq k), ∫ ω, X' i ω ^ 2 ∂μ ≤ sSq (nSeq k) :=
      le_of_eq (Finset.sum_congr rfl fun i _ ↦ hsq_eq i)
    exact upper_block_bad_prob_le hind' hX'_meas hmean' hα0 hα1 hint' hs_N_eq hδ_pos hρ
      (by omega) hs_k_exp (hlow k) hS_mom_half
  have h_sum_bad : Summable (fun k : ℕ ↦ μ.real (Bad k)) := by
    let M₀ : ℕ := max K₀ K_seq
    have h_S_M₀ : Summable (fun k : ℕ ↦ S_blk (k + M₀)) :=
      ((summable_nat_add_iff (M₀ - K_seq)).mpr hS_blk_summ).congr fun k ↦ by congr 1; omega
    have h_p_M₀ : Summable (fun k : ℕ ↦ ((k + M₀ : ℕ) : ℝ) ^ (-(1 + δ))) :=
      ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + δ)).comp_injective
        (add_left_injective M₀)).congr fun k ↦ by
          simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _)]
    have hg_M₀ : Summable (fun k : ℕ ↦ g_dom (k + M₀)) :=
      (h_S_M₀.mul_left _).add (((h_p_M₀.mul_left _).add (h_S_M₀.mul_left _)).mul_left _)
    exact (summable_nat_add_iff M₀).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ h_prob_le (k + M₀) ((le_max_left K₀ K_seq).trans (Nat.le_add_left M₀ k))) hg_M₀)
  have h_ae_good : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ Bad k := by
    have h_eq : (fun k ↦ ENNReal.ofReal (μ.real (Bad k))) = fun k ↦ μ (Bad k) :=
      funext fun _ ↦ ofReal_measureReal
    exact ae_eventually_notMem (by simpa only [h_eq] using h_sum_bad.tsum_ofReal_ne_top)
  filter_upwards [ae_all_iff.mpr hX'_ae, h_ae_good] with ω hω_eq hω_good
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hω_good
  let K : ℕ := max K₀ K₁
  rw [eventually_atTop]
  refine ⟨nSeq K + 1, fun n hn ↦ ?_⟩
  classical
  have hex_k : ∃ k : ℕ, n ≤ nSeq k := (hn_top.eventually_ge_atTop n).exists
  let k : ℕ := Nat.find hex_k
  have hk_spec : n ≤ nSeq k := Nat.find_spec hex_k
  have hk_gt : K < k := by
    by_contra hle; have := hk_spec.trans (hn_mono (not_lt.mp hle)); omega
  have hk_K₀ : K₀ ≤ k := (le_max_left K₀ K₁).trans hk_gt.le
  have hk_pred_lt : nSeq (k - 1) < n := lt_of_not_ge (Nat.find_min hex_k (by omega))
  obtain ⟨hk_ge, hs_prev_exp, hll_log2, hll_δ, hS_shift, _⟩ := hK₀ k hk_K₀
  dsimp only [Function.comp_apply] at hs_prev_exp hll_log2
  have hs_k_exp : Real.exp (Real.exp 1) < sSq (nSeq k) :=
    hs_prev_exp.trans_le (hs_mono (hk_pred_lt.le.trans hk_spec))
  have hθk_pos : 0 < θ (nSeq k) := wittmannScale_pos_of_exp_exp_one_lt hs_k_exp
  have hy_pos : 0 < y k := by dsimp only [y]; positivity
  have hnot_bad := hK₁ k ((le_max_right K₀ K₁).trans hk_gt.le)
  have hnot_out : ∀ i < nSeq k, |X' i ω| ≤ y k := by
    intro i hi; by_contra hgt; exact hnot_bad (Or.inl ⟨i, hi, lt_of_not_ge hgt⟩)
  have hnot_exc : |∑ i ∈ Finset.range n, truncClosedBallCentered μ (y k) (X' i) ω| <
      2 * Real.sqrt (sSq (nSeq k)) + (1 + δ) * θ (nSeq k) := by
    by_contra hge; exact hnot_bad (Or.inr ⟨n, hk_spec, not_lt.mp hge⟩)
  have hsum_eq_Y : ∑ i ∈ Finset.range n, X i ω =
      ∑ i ∈ Finset.range n, truncClosedBall (y k) (X' i ω) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [← hω_eq i, truncClosedBall_of_le
        (by simpa [Real.norm_eq_abs] using hnot_out i ((Finset.mem_range.mp hi).trans_le hk_spec))]
  have hshift_n : |∑ i ∈ Finset.range n, ∫ ω', truncClosedBall (y k) (X' i ω') ∂μ| ≤
      (δ / 2) * θ (nSeq k) := by
    calc |∑ i ∈ Finset.range n, ∫ ω', truncClosedBall (y k) (X' i ω') ∂μ|
        ≤ ∑ i ∈ Finset.range (nSeq k), (y k) ^ (-(1 + α)) * d i :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_spec)
              fun _ _ _ ↦ abs_nonneg _).trans
              (Finset.sum_le_sum fun i _ ↦
                (truncClosedBallCentered_bounds (hX'_meas i) (hmean' i) hα0 hα1 (hint' i)
                  hy_pos).2.1))
      _ = (C_shift * S_blk k) * θ (nSeq k) := by
          rw [← Finset.mul_sum]; dsimp only [y, C_shift, S_blk]
          have hy_rpow : ((1 / 8 : ℝ) * θ (nSeq k)) ^ (-(1 + α)) =
              (8 : ℝ) ^ (1 + α) * (θ (nSeq k) ^ (-(2 + α)) * θ (nSeq k)) := by
            rw [Real.mul_rpow (by norm_num) hθk_pos.le]
            have h8 : (1 / 8 : ℝ) ^ (-(1 + α)) = (8 : ℝ) ^ (1 + α) := by
              rw [show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by ring, Real.inv_rpow (by norm_num),
                Real.rpow_neg (by norm_num), inv_inv]
            have hθp : θ (nSeq k) ^ (-(1 + α)) = θ (nSeq k) ^ (-(2 + α)) * θ (nSeq k) := by
              rw [← Real.rpow_add_one hθk_pos.ne']; congr 1; ring
            rw [h8, hθp]
          rw [hy_rpow]; ring
      _ ≤ (δ / 2) * θ (nSeq k) := mul_le_mul_of_nonneg_right hS_shift hθk_pos.le
  have hα_le : 2 * Real.sqrt (sSq (nSeq k)) ≤ (δ / 2) * θ (nSeq k) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hs_nn : 0 ≤ sSq (nSeq k) := (lt_trans (Real.exp_pos _) hs_k_exp).le
    rw [mul_pow, Real.sq_sqrt hs_nn, mul_pow, sq_wittmannScale_of_exp_exp_one_lt hs_k_exp]
    have h8 : 8 ≤ δ ^ 2 * Real.log (Real.log (sSq (nSeq k))) := by
      have h1 := mul_le_mul_of_nonneg_left hll_δ (sq_nonneg δ)
      rwa [mul_div_cancel₀ _ (sq_pos_of_pos hδ_pos).ne'] at h1
    nlinarith [mul_le_mul_of_nonneg_left h8 hs_nn]
  have h_sum_n_le : |∑ i ∈ Finset.range n, X i ω| ≤ (1 + 2 * δ) * θ (nSeq k) := by
    rw [hsum_eq_Y, show (∑ i ∈ Finset.range n, truncClosedBall (y k) (X' i ω)) =
      (∑ i ∈ Finset.range n, truncClosedBallCentered μ (y k) (X' i) ω) +
        ∑ i ∈ Finset.range n, ∫ ω', truncClosedBall (y k) (X' i ω') ∂μ by
      simp only [truncClosedBallCentered_apply, Finset.sum_sub_distrib, sub_add_cancel]]
    linarith [abs_add_le (∑ i ∈ Finset.range n, truncClosedBallCentered μ (y k) (X' i) ω)
      (∑ i ∈ Finset.range n, ∫ ω', truncClosedBall (y k) (X' i ω') ∂μ)]
  have hθ_ratio : θ (nSeq k) ≤ ρ ^ 2 * θ n :=
    wittmannScale_subseq_ratio_le hs_mono hδ_pos rfl (by omega) hs_prev_exp (hlow (k - 1))
      (hK_seq k (by omega)).2.1 hll_log2 hk_pred_lt hk_spec
  have hfactor : (1 + 2 * δ) * ρ ^ 2 ≤ 1 + ε := by dsimp only [ρ]; nlinarith
  calc |∑ i ∈ Finset.range n, X i ω|
      ≤ (1 + 2 * δ) * (ρ ^ 2 * θ n) :=
        h_sum_n_le.trans (mul_le_mul_of_nonneg_left hθ_ratio (by positivity))
    _ = ((1 + 2 * δ) * ρ ^ 2) * θ n := by ring
    _ ≤ (1 + ε) * θ n := mul_le_mul_of_nonneg_right hfactor (wittmannScale_nonneg _ _)

/-- **Upper Wittmann law of the iterated logarithm (`limsup` form)**: almost surely
`|∑ i < n, X i ω| / wittmannScale sSq n` is bounded above along `atTop` and has `limsup ≤ 1`. -/
theorem ae_limsup_abs_sum_div_wittmannScale_le_one :
    ∀ᵐ ω ∂μ,
      Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ |∑ i ∈ Finset.range n, X i ω| /
          wittmannScale (fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ) n) ∧
      Filter.limsup
        (fun n ↦ |∑ i ∈ Finset.range n, X i ω| /
          wittmannScale (fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ) n) atTop ≤ 1 := by
  let sSq : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ
  let θ : ℕ → ℝ := wittmannScale sSq
  have hae_all : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤ (1 + 1 / ((k : ℝ) + 1)) * θ n :=
    ae_all_iff.mpr fun k ↦ hind.ae_eventually_abs_sum_range_le_wittmannScale hX hmean hα0 hα1 hint
      hs_top hs_bdd hs_ratio hs_summ (by positivity)
  have hθ_pos_ev : ∀ᶠ n in atTop, 0 < θ n :=
    (hs_top.eventually_gt_atTop (Real.exp (Real.exp 1))).mono fun _ hn ↦
      wittmannScale_pos_of_exp_exp_one_lt hn
  filter_upwards [hae_all] with ω hω
  let q : ℕ → ℝ := fun n ↦ |∑ i ∈ Finset.range n, X i ω| / θ n
  have hq_le (k : ℕ) : ∀ᶠ n in atTop, q n ≤ 1 + 1 / ((k : ℝ) + 1) := by
    filter_upwards [hω k, hθ_pos_ev] with n hn hθ using (div_le_iff₀ hθ).mpr hn
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop q :=
    ⟨2, (hq_le 0).mono fun _ h ↦ by norm_num at h; exact h⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop q :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) (wittmannScale_nonneg _ _))
  refine ⟨hbdd, ?_⟩
  have hlim_le (k : ℕ) : Filter.limsup q atTop ≤ 1 + 1 / ((k : ℝ) + 1) :=
    Filter.limsup_le_of_le hcobdd (hq_le k)
  have htend : Tendsto (fun k : ℕ ↦ 1 + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Eventually.of_forall hlim_le)

end WittmannUpperLil

end iIndepFun

end ProbabilityTheory
