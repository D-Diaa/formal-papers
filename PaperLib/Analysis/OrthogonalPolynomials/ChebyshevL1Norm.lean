module

public import PaperLib.Analysis.OrthogonalPolynomials.AveragedChebyshev
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `ℓ¹` Chebyshev Coefficient Bounds and Rudin–Shapiro Tightness

This module establishes sharp `ℓ¹` coefficient-norm bounds for de la Vallée Poussin (averaged
Chebyshev) truncations on `[-1, 1]`:
* Bessel's inequality and the `O(B √d)` Cauchy–Schwarz bound for bounded functions;
* Rudin–Shapiro cosine polynomials proving `Ω(√d)` tightness even for smooth polynomials with
  `|f| ≤ 1`;
* `O(B + V log d)` bounds for `C¹` functions of bounded variation `V`, and `O(B + M)` bounds for
  `C²` functions with `|(f ∘ cos)''| ≤ M`.

## Main definitions

* `PaperLib.Chebyshev.rudinShapiroPair`, `PaperLib.Chebyshev.rudinShapiroP`,
  `PaperLib.Chebyshev.rudinShapiroQ`, `PaperLib.Chebyshev.rudinShapiroCos`:
  Rudin–Shapiro polynomials and normalized `C^∞` cosine polynomials on `[-1, 1]`.

## Main results

* `PaperLib.Chebyshev.chebyshev_bessel`: Bessel's inequality for Chebyshev coefficients.
* `PaperLib.Chebyshev.dvpL1Norm_le_sqrt`: `O(B √d)` bound for bounded continuous functions.
* `PaperLib.Chebyshev.abs_rudinShapiroCos_le_one`, `PaperLib.Chebyshev.rudinShapiroCos_l1_eq`:
  exact `Ω(√d)` tightness via Rudin–Shapiro cosine polynomials.
* `PaperLib.Chebyshev.abs_coeff_le_of_c1`, `PaperLib.Chebyshev.dvpL1Norm_le_of_c1`: `C¹` bounds.
* `PaperLib.Chebyshev.abs_coeff_le_of_c2`, `PaperLib.Chebyshev.dvpL1Norm_le_of_c2`: `C²` bounds.

## References

* T. J. Rivlin, *The Chebyshev Polynomials*, Wiley-Interscience, 1974.
* H. S. Shapiro, *Extremal Problems for Polynomials and Power Series*, MIT S.M. thesis, 1951.
* W. Rudin, *Some theorems on Fourier coefficients*, Proc. Amer. Math. Soc. 10 (1959), 855–859.
-/

public section

namespace PaperLib.Chebyshev

open Real Polynomial Polynomial.Chebyshev Finset MeasureTheory

private theorem eval_finset_sum {α : Type*} (s : Finset α) (f : α → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private theorem continuous_eval (P : Polynomial ℝ) : Continuous fun x : ℝ => P.eval x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp_rw [Polynomial.eval_add]; exact hp.add hq
  | monomial n a =>
    simp_rw [Polynomial.eval_monomial]; exact continuous_const.mul (continuous_pow n)

private theorem intervalIntegrable_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Rudin–Shapiro polynomials and `Ω(√d)` tightness -/

/-- **Rudin–Shapiro polynomial pair** `(P_n, Q_n)` defined by `P_0 = Q_0 = 1`,
`P_{n+1}(z) = P_n(z) + z^{2^n} Q_n(z)`, `Q_{n+1}(z) = P_n(z) - z^{2^n} Q_n(z)`. -/
@[expose] noncomputable def rudinShapiroPair : ℕ → Polynomial ℤ × Polynomial ℤ
  | 0 => (1, 1)
  | n + 1 =>
    ((rudinShapiroPair n).1 + X ^ (2 ^ n) * (rudinShapiroPair n).2,
      (rudinShapiroPair n).1 - X ^ (2 ^ n) * (rudinShapiroPair n).2)

/-- First Rudin–Shapiro polynomial `P_n`. -/
@[expose] noncomputable def rudinShapiroP (n : ℕ) : Polynomial ℤ := (rudinShapiroPair n).1

/-- Second Rudin–Shapiro polynomial `Q_n`. -/
@[expose] noncomputable def rudinShapiroQ (n : ℕ) : Polynomial ℤ := (rudinShapiroPair n).2

/-- Base case `P_0 = 1` of the first Rudin–Shapiro polynomial. -/
@[simp] theorem rudinShapiroP_zero : rudinShapiroP 0 = 1 := rfl

/-- Base case `Q_0 = 1` of the second Rudin–Shapiro polynomial. -/
@[simp] theorem rudinShapiroQ_zero : rudinShapiroQ 0 = 1 := rfl

/-- **Rudin–Shapiro parallelogram identity**: `‖P_n(z)‖² + ‖Q_n(z)‖² = 2^{n+1}` for `‖z‖ = 1`. -/
theorem rudinShapiro_norm_sq_add (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖Polynomial.aeval z (rudinShapiroP n)‖ ^ 2 +
      ‖Polynomial.aeval z (rudinShapiroQ n)‖ ^ 2 = (2 : ℝ) ^ (n + 1) := by
  induction n with
  | zero =>
    simp [rudinShapiroP, rudinShapiroQ, rudinShapiroPair]
    norm_num
  | succ n ih =>
    simp only [rudinShapiroP, rudinShapiroQ, rudinShapiroPair] at ih ⊢
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X]
    have hnorm : ‖z ^ 2 ^ n‖ = 1 := by rw [norm_pow, hz, one_pow]
    have hpar := parallelogram_law_with_norm (𝕜 := ℂ)
      (Polynomial.aeval z (rudinShapiroPair n).1)
      (z ^ 2 ^ n * Polynomial.aeval z (rudinShapiroPair n).2)
    rw [norm_mul, hnorm, one_mul] at hpar
    have hpow : (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) := by ring
    change _ = (2 : ℝ) ^ (n + 2)
    rw [hpow, ← ih]
    linarith

/-- Every coefficient `k < 2^n` of `rudinShapiroP n` and `rudinShapiroQ n` lies in `{-1, 1}`,
and coefficients for `k ≥ 2^n` vanish. -/
theorem rudinShapiro_coeff (n : ℕ) :
    (∀ k < 2 ^ n, |(rudinShapiroP n).coeff k| = 1 ∧ |(rudinShapiroQ n).coeff k| = 1) ∧
    (∀ k ≥ 2 ^ n, (rudinShapiroP n).coeff k = 0 ∧ (rudinShapiroQ n).coeff k = 0) := by
  induction n with
  | zero =>
    constructor
    · intro k hk; have hk0 : k = 0 := by omega
      subst hk0; simp [rudinShapiroP, rudinShapiroQ, rudinShapiroPair]
    · intro k hk
      simp [rudinShapiroP, rudinShapiroQ, rudinShapiroPair,
        Polynomial.coeff_one, show k ≠ 0 by omega]
  | succ n ih =>
    obtain ⟨hlo, hhi⟩ := ih
    simp only [rudinShapiroP, rudinShapiroQ] at hlo hhi
    have hcoeff_add (p q : Polynomial ℤ) (k : ℕ) :
        (p + X ^ 2 ^ n * q).coeff k =
          p.coeff k + if 2 ^ n ≤ k then q.coeff (k - 2 ^ n) else 0 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
    have hcoeff_sub (p q : Polynomial ℤ) (k : ℕ) :
        (p - X ^ 2 ^ n * q).coeff k =
          p.coeff k - if 2 ^ n ≤ k then q.coeff (k - 2 ^ n) else 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
    constructor
    · intro k hk
      simp only [rudinShapiroP, rudinShapiroQ, rudinShapiroPair, hcoeff_add, hcoeff_sub]
      by_cases hkn : k < 2 ^ n
      · have hnot : ¬ 2 ^ n ≤ k := by omega
        simp only [hnot, ite_false, add_zero, sub_zero]
        exact ⟨(hlo k hkn).1, (hlo k hkn).1⟩
      · have hge : 2 ^ n ≤ k := by omega
        have hsub_lt : k - 2 ^ n < 2 ^ n := by
          have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
          omega
        simp only [hge, ite_true, (hhi k hge).1, zero_add, zero_sub, abs_neg]
        exact ⟨(hlo _ hsub_lt).2, (hlo _ hsub_lt).2⟩
    · intro k hk
      simp only [rudinShapiroP, rudinShapiroQ, rudinShapiroPair, hcoeff_add, hcoeff_sub]
      have hge : 2 ^ n ≤ k := by
        have : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hsub_ge : 2 ^ n ≤ k - 2 ^ n := by
        have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega
      simp [(hhi k hge).1, hge, (hhi _ hsub_ge).2]

/-- The **normalized Rudin–Shapiro cosine polynomial** of degree `2^n`:
`f_n(x) = (1 / √(2^{n+1})) ∑_{k=1}^{2^n} ε_{k-1} T_k(x)`. -/
@[expose] noncomputable def rudinShapiroCos (n : ℕ) : Polynomial ℝ :=
  C ((Real.sqrt ((2 : ℝ) ^ (n + 1)))⁻¹) *
    ∑ k ∈ range (2 ^ n), C (((rudinShapiroP n).coeff k : ℝ)) * T ℝ ((k + 1 : ℕ) : ℤ)

/-- `rudinShapiroCos n` has degree at most `2^n`. -/
theorem natDegree_rudinShapiroCos_le (n : ℕ) : (rudinShapiroCos n).natDegree ≤ 2 ^ n := by
  unfold rudinShapiroCos
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k hk => ?_⟩
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add, natDegree_T, Int.natAbs_natCast]
  exact Nat.succ_le_of_lt (Finset.mem_range.mp hk)

/-- `|rudinShapiroCos n| ≤ 1` everywhere on `[-1, 1]`. -/
theorem abs_rudinShapiroCos_le_one (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(rudinShapiroCos n).eval x| ≤ 1 := by
  let θ := arccos x
  have hcos : cos θ = x := cos_arccos hx.1 hx.2
  rw [← hcos]
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
  have heval : (rudinShapiroCos n).eval (cos θ) =
      (Real.sqrt ((2 : ℝ) ^ (n + 1)))⁻¹ * (z * Polynomial.aeval z (rudinShapiroP n)).re := by
    unfold rudinShapiroCos
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_finset_sum]
    congr 1
    have hP_eq : Polynomial.aeval z (rudinShapiroP n) =
        ∑ k ∈ range (2 ^ n), (((rudinShapiroP n).coeff k : ℤ) : ℂ) * z ^ k := by
      have hdeg : (rudinShapiroP n).natDegree < 2 ^ n := by
        by_cases h0 : rudinShapiroP n = 0
        · rw [h0, natDegree_zero]; positivity
        · by_contra hge
          push Not at hge
          have hlead := (rudinShapiro_coeff n).2 _ hge
          exact Polynomial.leadingCoeff_ne_zero.mpr h0 hlead.1
      rw [Polynomial.aeval_eq_sum_range' hdeg]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    rw [hP_eq, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, T_real_cos]
    have hzk : (z * ((((rudinShapiroP n).coeff k : ℤ) : ℂ) * z ^ k)).re =
        ((rudinShapiroP n).coeff k : ℝ) * cos (((k + 1 : ℕ) : ℝ) * θ) := by
      have hpow : z * z ^ k = Complex.exp (Complex.I * (((k + 1 : ℕ) : ℝ) : ℂ) * (θ : ℂ)) := by
        dsimp only [z]
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc (z * ((((rudinShapiroP n).coeff k : ℤ) : ℂ) * z ^ k)).re
          = ((((rudinShapiroP n).coeff k : ℝ) : ℂ) * (z * z ^ k)).re := by
            congr 1; push_cast; ring
        _ = ((rudinShapiroP n).coeff k : ℝ) * (z * z ^ k).re := by
            rw [Complex.re_ofReal_mul]
        _ = ((rudinShapiroP n).coeff k : ℝ) * cos (((k + 1 : ℕ) : ℝ) * θ) := by
            rw [hpow]
            have he : Complex.I * (((k + 1 : ℕ) : ℝ) : ℂ) * (θ : ℂ) =
                ((((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
              Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im]
            ring
    rw [hzk]
    norm_cast
  rw [heval, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hre_le : |(z * Polynomial.aeval z (rudinShapiroP n)).re| ≤
      Real.sqrt ((2 : ℝ) ^ (n + 1)) := by
    calc |(z * Polynomial.aeval z (rudinShapiroP n)).re|
        ≤ ‖z * Polynomial.aeval z (rudinShapiroP n)‖ := Complex.abs_re_le_norm _
      _ = ‖Polynomial.aeval z (rudinShapiroP n)‖ := by rw [norm_mul, hz, one_mul]
      _ ≤ Real.sqrt ((2 : ℝ) ^ (n + 1)) := by
          rw [← Real.sqrt_sq (norm_nonneg _)]
          refine Real.sqrt_le_sqrt ?_
          linarith [rudinShapiro_norm_sq_add n hz, sq_nonneg ‖Polynomial.aeval z (rudinShapiroQ n)‖]
  have hsqrt_pos : 0 < Real.sqrt ((2 : ℝ) ^ (n + 1)) := Real.sqrt_pos.mpr (by positivity)
  rw [inv_mul_le_iff₀ hsqrt_pos, mul_one]
  exact hre_le

/-- **Rudin–Shapiro `ℓ¹` Chebyshev norm lower bound**:
`dvpL1Norm (rudinShapiroCos n).eval (2 ^ n) = √(2^n) / √2`, proving that `O(B √d)` is sharp
even for `C^∞` functions bounded by `1`. -/
theorem rudinShapiroCos_l1_eq (n : ℕ) :
    dvpL1Norm (fun x => (rudinShapiroCos n).eval x) (2 ^ n) =
      Real.sqrt ((2 : ℝ) ^ n) / Real.sqrt 2 := by
  have hcoeff (k : ℕ) :
      coeff (fun x => (rudinShapiroCos n).eval x) k =
        if 1 ≤ k ∧ k ≤ 2 ^ n then
          (Real.sqrt ((2 : ℝ) ^ (n + 1)))⁻¹ * ((rudinShapiroP n).coeff (k - 1) : ℝ)
        else 0 := by
    unfold rudinShapiroCos
    have hlin : ∀ (s : Finset ℕ) (a : ℕ → ℝ) (c : ℝ),
        coeff (fun x => (C c * ∑ j ∈ s, C (a j) * T ℝ ((j + 1 : ℕ) : ℤ)).eval x) k =
          c * ∑ j ∈ s, a j * coeff (fun x => (T ℝ ((j + 1 : ℕ) : ℤ)).eval x) k := by
      intro s a c
      induction s using Finset.cons_induction with
      | empty => simp [coeff]
      | cons j s hjs ihs =>
        have hfn : (fun x => (C c * ∑ i ∈ Finset.cons j s hjs, C (a i) * T ℝ ((i +
          1 : ℕ) : ℤ)).eval x) =
            fun x => (c * a j) * (T ℝ ((j + 1 : ℕ) : ℤ)).eval x +
              1 * (C c * ∑ i ∈ s, C (a i) * T ℝ ((i + 1 : ℕ) : ℤ)).eval x := by
          ext x
          rw [Polynomial.eval_mul, Polynomial.eval_C, eval_finset_sum, Finset.sum_cons,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
            eval_finset_sum]
          ring
        rw [hfn, coeff_linear (continuous_eval _).continuousOn (continuous_eval _).continuousOn,
          one_mul, ihs, Finset.sum_cons]
        ring
    rw [hlin]
    simp_rw [coeff_T]
    by_cases hk : 1 ≤ k ∧ k ≤ 2 ^ n
    · have hmem : k - 1 ∈ range (2 ^ n) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (k - 1)
        (fun j _ hjk => by simp [show k ≠ j + 1 by omega])
        (fun h => absurd hmem h)]
      simp [hk, show k - 1 + 1 = k by omega, show k ≠ 0 by omega]
    · have hzero : ∑ j ∈ range (2 ^ n), ((rudinShapiroP n).coeff j : ℝ) *
          (if k = j + 1 then if k = 0 then (2 : ℝ) else 1 else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hjlt := Finset.mem_range.mp hj
          simp [show k ≠ j + 1 by omega]
      rw [hzero, mul_zero]; simp [hk]
  rw [dvpL1Norm_split_zero _ (Nat.one_le_pow _ _ (by norm_num))]
  have hc0 : coeff (fun x => (rudinShapiroCos n).eval x) 0 = 0 := by
    simp [hcoeff 0]
  rw [hc0, abs_zero, zero_add]
  have hdvp (k : ℕ) (hk : k ∈ Icc 1 (2 * 2 ^ n - 1)) :
      |dvpCoeff (fun x => (rudinShapiroCos n).eval x) (2 ^ n) k| =
        if k ≤ 2 ^ n then (Real.sqrt ((2 : ℝ) ^ (n + 1)))⁻¹ else 0 := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hkd : k ≤ 2 ^ n
    · rw [dvpCoeff_of_le _ hkd]
      simp only [hkd, ite_true, hcoeff k, hk1, and_self, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have h1 : |((rudinShapiroP n).coeff (k - 1) : ℝ)| = 1 := by
        exact_mod_cast ((rudinShapiro_coeff n).1 (k - 1) (by omega)).1
      rw [h1, mul_one]
    · have hc_zero : coeff (fun x => (rudinShapiroCos n).eval x) k = 0 := by
        simp [hcoeff k, hkd]
      rw [dvpCoeff_eq_zero_of_coeff_eq_zero _ hc_zero, abs_zero]
      simp [hkd]
  rw [Finset.sum_congr rfl hdvp, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Icc 1 (2 * 2 ^ n - 1)).filter (fun k => k ≤ 2 ^ n)).card = 2 ^ n := by
    have hpow_pos : 0 < 2 ^ n := by positivity
    have heq : (Icc 1 (2 * 2 ^ n - 1)).filter (fun k => k ≤ 2 ^ n) = Icc 1 (2 ^ n) := by
      ext k; simp only [mem_filter, mem_Icc]; omega
    rw [heq, Nat.card_Icc]; omega
  rw [hcard]
  have hsq : Real.sqrt ((2 : ℝ) ^ (n + 1)) = Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt 2 := by
    rw [pow_succ, Real.sqrt_mul (by positivity)]
  have hs0 : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  push_cast
  have hms : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ n :=
    Real.mul_self_sqrt (by positivity)
  have h1 : ((2 : ℝ) ^ n) * (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt 2)⁻¹ =
      (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n)) *
        (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt 2)⁻¹ := by
    rw [hms]
  rw [hsq, h1]
  field_simp [hs0, hs2]

/-! ### Upper bounds on `dvpL1Norm`: Parseval (`O(B √d)`), `C¹` (`O(B + V log d)`), `C²` (`O(B +
  M)`) -/

/-- **Parseval / Bessel inequality** for Chebyshev coefficients: for continuous `f` with `|f| ≤ B`
on `[-1, 1]`, `(c_0² / 2) + ∑_{k=1}^N c_k² ≤ 2 B²`. -/
theorem chebyshev_bessel {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ B) (N : ℕ) :
    (coeff f 0) ^ 2 / 2 + ∑ k ∈ Icc 1 N, (coeff f k) ^ 2 ≤ 2 * B ^ 2 := by
  -- Nonnegativity of `∫_0^π (f(cos θ) - S_N(f)(cos θ))² dθ`!
  have hcont_f : ContinuousOn (fun θ => f (cos θ)) (Set.Icc 0 π) :=
    hf.comp continuous_cos.continuousOn fun θ _ => ⟨neg_one_le_cos θ, cos_le_one θ⟩
  have hcont_S : ContinuousOn (fun θ => (truncation f N).eval (cos θ)) (Set.Icc 0 π) :=
    (continuous_eval _).continuousOn.comp continuous_cos.continuousOn
      fun _ _ => Set.mem_univ _
  have hdiff_nn : 0 ≤ ∫ θ in (0 : ℝ)..π, (f (cos θ) - (truncation f N).eval (cos θ)) ^ 2 :=
    intervalIntegral.integral_nonneg pi_nonneg fun θ _ => sq_nonneg _
  have hS_eval (θ : ℝ) : (truncation f N).eval (cos θ) =
      coeff f 0 / 2 + ∑ k ∈ Icc 1 N, coeff f k * cos ((k : ℝ) * θ) := by
    rw [truncation_eval]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [T_real_cos, Int.cast_natCast]
  have hcross : ∫ θ in (0 : ℝ)..π, f (cos θ) * (truncation f N).eval (cos θ) =
      (π / 2) * ((coeff f 0) ^ 2 / 2 + ∑ k ∈ Icc 1 N, (coeff f k) ^ 2) := by
    simp_rw [hS_eval, mul_add, Finset.mul_sum]
    have hi0 : IntervalIntegrable (fun θ => f (cos θ) * (coeff f 0 / 2)) volume 0 π :=
      (hcont_f.mul continuousOn_const).intervalIntegrable_of_Icc pi_nonneg
    have hik (k : ℕ) : IntervalIntegrable (fun θ => f (cos θ) * (coeff f k * cos ((k : ℝ) * θ)))
        volume 0 π :=
      (hcont_f.mul (continuousOn_const.mul
        (continuous_cos.comp (continuous_const.mul
          continuous_id)).continuousOn)).intervalIntegrable_of_Icc pi_nonneg
    rw [intervalIntegral.integral_add hi0 (intervalIntegrable_finset_sum _ _ fun k _ => hik k),
      intervalIntegral.integral_finsetSum (fun k _ => hik k)]
    have h0 : ∫ θ in (0 : ℝ)..π, f (cos θ) * (coeff f 0 / 2) =
        (π / 2) * ((coeff f 0) ^ 2 / 2) := by
      have hc0 : coeff f 0 = (2 / π) * ∫ θ in (0 : ℝ)..π, f (cos θ) := by
        simp [coeff]
      have hint : ∫ θ in (0 : ℝ)..π, f (cos θ) = (π / 2) * coeff f 0 := by
        rw [hc0]; field_simp [pi_ne_zero]
      rw [intervalIntegral.integral_mul_const, hint]; ring
    have hk (k : ℕ) : ∫ θ in (0 : ℝ)..π, f (cos θ) * (coeff f k * cos ((k : ℝ) * θ)) =
        (π / 2) * (coeff f k) ^ 2 := by
      have hrw : (fun θ => f (cos θ) * (coeff f k * cos ((k : ℝ) * θ))) =
          fun θ => coeff f k * (cos ((k : ℝ) * θ) * f (cos θ)) := by ext θ; ring
      have hint : ∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * f (cos θ) = (π / 2) * coeff f k := by
        unfold coeff; field_simp [pi_ne_zero]
      rw [hrw, intervalIntegral.integral_const_mul, hint]; ring
    rw [h0, Finset.sum_congr rfl (fun k _ => hk k), ← Finset.mul_sum, ← mul_add]
  have hS_sq : ∫ θ in (0 : ℝ)..π, ((truncation f N).eval (cos θ)) ^ 2 =
      (π / 2) * ((coeff f 0) ^ 2 / 2 + ∑ k ∈ Icc 1 N, (coeff f k) ^ 2) := by
    have hsq : ∀ θ, ((truncation f N).eval (cos θ)) ^ 2 =
        (coeff f 0 / 2) * (coeff f 0 / 2 + ∑ k ∈ Icc 1 N, coeff f k * cos ((k : ℝ) * θ)) +
        ∑ j ∈ Icc 1 N, (coeff f j * cos ((j : ℝ) * θ)) *
          (coeff f 0 / 2 + ∑ k ∈ Icc 1 N, coeff f k * cos ((k : ℝ) * θ)) := by
      intro θ; rw [hS_eval, sq, add_mul, Finset.sum_mul]
    have hi_term (c : ℝ) (j : ℕ) :
        IntervalIntegrable (fun θ => (c * cos ((j : ℝ) * θ)) * (truncation f N).eval (cos θ))
          volume 0 π :=
      (((continuousOn_const.mul
        (continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).mul
          hcont_S)).intervalIntegrable_of_Icc pi_nonneg
    have h1 : ∀ θ, ((truncation f N).eval (cos θ)) ^ 2 =
        ((coeff f 0 / 2) * cos (((0 : ℕ) : ℝ) * θ)) * (truncation f N).eval (cos θ) +
        ∑ j ∈ Icc 1 N, (coeff f j * cos ((j : ℝ) * θ)) * (truncation f N).eval (cos θ) := by
      intro θ
      simp only [Nat.cast_zero, zero_mul, cos_zero, mul_one]
      rw [hsq θ]
      simp_rw [← hS_eval θ]
    simp_rw [h1]
    rw [intervalIntegral.integral_add (hi_term _ 0)
      (intervalIntegrable_finset_sum _ _ fun j _ => hi_term _ j),
      intervalIntegral.integral_finsetSum (fun j _ => hi_term _ j)]
    have h_ortho (j : ℕ) (hj : j ≤ N) :
        ∫ θ in (0 : ℝ)..π, cos ((j : ℝ) * θ) * (truncation f N).eval (cos θ) =
          (π / 2) * coeff f j := by
      simp_rw [hS_eval, mul_add, Finset.mul_sum]
      have hc0 : IntervalIntegrable (fun θ => cos ((j : ℝ) * θ) * (coeff f 0 / 2)) volume 0 π :=
        ((continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul
          continuousOn_const).intervalIntegrable_of_Icc pi_nonneg
      have hck (k : ℕ) : IntervalIntegrable
          (fun θ => cos ((j : ℝ) * θ) * (coeff f k * cos ((k : ℝ) * θ))) volume 0 π :=
        ((continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (continuousOn_const.mul
            (continuous_cos.comp (continuous_const.mul
              continuous_id)).continuousOn)).intervalIntegrable_of_Icc pi_nonneg
      rw [intervalIntegral.integral_add hc0 (intervalIntegrable_finset_sum _ _ fun k _ => hck k),
        intervalIntegral.integral_finsetSum (fun k _ => hck k)]
      have ht0 : ∫ θ in (0 : ℝ)..π, cos ((j : ℝ) * θ) * (coeff f 0 / 2) =
          (if j = 0 then π else 0) * (coeff f 0 / 2) := by
        rw [intervalIntegral.integral_mul_const]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · have h := integral_cos_mul_cos_of_ne hj0
          simp only [Nat.cast_zero, zero_mul, cos_zero, mul_one] at h
          rw [h]; simp [hj0]
      have htk (k : ℕ) : ∫ θ in (0 : ℝ)..π, cos ((j : ℝ) * θ) * (coeff f k * cos ((k : ℝ) * θ)) =
          coeff f k * (if j = k then if j = 0 then π else π / 2 else 0) := by
        have hrw : (fun θ => cos ((j : ℝ) * θ) * (coeff f k * cos ((k : ℝ) * θ))) =
            fun θ => coeff f k * (cos ((j : ℝ) * θ) * cos ((k : ℝ) * θ)) := by ext θ; ring
        rw [hrw, intervalIntegral.integral_const_mul]
        by_cases hjk : j = k
        · subst hjk
          by_cases hj0 : j = 0
          · subst hj0; simp
          · rw [integral_cos_mul_cos_self hj0]; simp [hj0]
        · rw [integral_cos_mul_cos_of_ne hjk]; simp [hjk]
      rw [ht0, Finset.sum_congr rfl (fun k _ => htk k)]
      by_cases hj0 : j = 0
      · subst hj0
        have hs0 : ∑ k ∈ Icc 1 N, coeff f k * (if (0 : ℕ) = k then π else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have := (Finset.mem_Icc.mp hk).1; simp [show (0 : ℕ) ≠ k by omega]
        simp only [ite_true] at hs0 ⊢
        rw [hs0]; ring
      · have hjmem : j ∈ Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj0, hj⟩
        rw [Finset.sum_eq_single j (fun k _ hkj => by simp [Ne.symm hkj]) (fun h => absurd hjmem h)]
        simp [hj0]; ring
    have hterm_val (c : ℝ) (j : ℕ) (hj : j ≤ N) :
        ∫ θ in (0 : ℝ)..π, (c * cos ((j : ℝ) * θ)) * (truncation f N).eval (cos θ) =
          c * ((π / 2) * coeff f j) := by
      have hrw : (fun θ => (c * cos ((j : ℝ) * θ)) * (truncation f N).eval (cos θ)) =
          fun θ => c * (cos ((j : ℝ) * θ) * (truncation f N).eval (cos θ)) := by ext θ; ring
      rw [hrw, intervalIntegral.integral_const_mul, h_ortho j hj]
    rw [hterm_val (coeff f 0 / 2) 0 (Nat.zero_le _),
      Finset.sum_congr rfl (fun j hj => hterm_val (coeff f j) j (Finset.mem_Icc.mp hj).2)]
    have hsum_simp : ∑ j ∈ Icc 1 N, coeff f j * (π / 2 * coeff f j) =
        (π / 2) * ∑ j ∈ Icc 1 N, (coeff f j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_simp]; ring
  have hf_sq : ∫ θ in (0 : ℝ)..π, (f (cos θ)) ^ 2 ≤ π * B ^ 2 := by
    have hle : ∫ θ in (0 : ℝ)..π, (f (cos θ)) ^ 2 ≤ ∫ _θ in (0 : ℝ)..π, B ^ 2 := by
      refine intervalIntegral.integral_mono_on pi_nonneg
        ((hcont_f.pow 2).intervalIntegrable_of_Icc pi_nonneg) intervalIntegrable_const fun θ _ => ?_
      have h := hB (cos θ) ⟨neg_one_le_cos θ, cos_le_one θ⟩
      nlinarith [abs_nonneg (f (cos θ)), sq_abs (f (cos θ))]
    simpa [intervalIntegral.integral_const] using hle
  have hexpand : ∫ θ in (0 : ℝ)..π, (f (cos θ) - (truncation f N).eval (cos θ)) ^ 2 =
      (∫ θ in (0 : ℝ)..π, (f (cos θ)) ^ 2) -
        2 * (∫ θ in (0 : ℝ)..π, f (cos θ) * (truncation f N).eval (cos θ)) +
        (∫ θ in (0 : ℝ)..π, ((truncation f N).eval (cos θ)) ^ 2) := by
    have hfn : ∀ θ, (f (cos θ) - (truncation f N).eval (cos θ)) ^ 2 =
        (f (cos θ)) ^ 2 - 2 * (f (cos θ) * (truncation f N).eval (cos θ)) +
          ((truncation f N).eval (cos θ)) ^ 2 := fun θ => by ring
    simp_rw [hfn]
    have hi1 : IntervalIntegrable (fun θ => (f (cos θ)) ^ 2) volume 0 π :=
      (hcont_f.pow 2).intervalIntegrable_of_Icc pi_nonneg
    have hi2 : IntervalIntegrable (fun θ => f (cos θ) * (truncation f N).eval (cos θ))
        volume 0 π :=
      (hcont_f.mul hcont_S).intervalIntegrable_of_Icc pi_nonneg
    have hi3 : IntervalIntegrable (fun θ => ((truncation f N).eval (cos θ)) ^ 2) volume 0 π :=
      (hcont_S.pow 2).intervalIntegrable_of_Icc pi_nonneg
    rw [intervalIntegral.integral_add (hi1.sub (hi2.const_mul 2)) hi3,
      intervalIntegral.integral_sub hi1 (hi2.const_mul 2),
      intervalIntegral.integral_const_mul]
  rw [hexpand, hcross, hS_sq] at hdiff_nn
  have hpi : 0 < π := pi_pos
  nlinarith

private theorem abs_coeff_zero_le_two_mul {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    {B : ℝ} (hB : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ B) :
    |coeff f 0| ≤ 2 * B := by
  rw [coeff_zero, abs_mul, abs_of_nonneg (by positivity)]
  have h1 : |∫ θ in (0 : ℝ)..π, f (cos θ)| ≤ π * B := by
    calc |∫ θ in (0 : ℝ)..π, f (cos θ)|
        ≤ ∫ θ in (0 : ℝ)..π, |f (cos θ)| := intervalIntegral.abs_integral_le_integral_abs pi_nonneg
      _ ≤ ∫ _θ in (0 : ℝ)..π, B := by
          refine intervalIntegral.integral_mono_on pi_nonneg ?_ intervalIntegrable_const fun θ _ =>
            hB (cos θ) ⟨neg_one_le_cos θ, cos_le_one θ⟩
          exact (hf.comp continuous_cos.continuousOn fun θ _ =>
            ⟨neg_one_le_cos θ, cos_le_one θ⟩).abs.intervalIntegrable_of_Icc pi_nonneg
      _ = π * B := by simp [intervalIntegral.integral_const]
  calc (2 / π) * |∫ θ in (0 : ℝ)..π, f (cos θ)|
      ≤ (2 / π) * (π * B) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * B := by field_simp [pi_ne_zero]

/-- **Optimal `O(B √d)` `ℓ¹` coefficient bound** for any continuous `f` with `|f| ≤ B` on
`[-1, 1]`: `dvpL1Norm f d ≤ 2 B + √(2 (2d - 1)) B ≤ 2 √2 B √d` (for `d ≥ 1`). -/
theorem dvpL1Norm_le_sqrt {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ B)
    {d : ℕ} (hd : 1 ≤ d) :
    dvpL1Norm f d ≤ 2 * B + Real.sqrt (2 * (2 * d - 1 : ℝ)) * B := by
  have h0 : |coeff f 0| ≤ 2 * B := abs_coeff_zero_le_two_mul hf hB
  -- Cauchy–Schwarz on `k ∈ Icc 1 (2d - 1)`.
  have hcs : ∑ k ∈ Icc 1 (2 * d - 1), |coeff f k| ≤ Real.sqrt (2 * (2 * d - 1 : ℝ)) * B := by
    have hsum_sq : ∑ k ∈ Icc 1 (2 * d - 1), (coeff f k) ^ 2 ≤ 2 * B ^ 2 := by
      have hb := chebyshev_bessel hf hB_nn hB (2 * d - 1)
      have h0sq : 0 ≤ (coeff f 0) ^ 2 / 2 := by positivity
      linarith
    have hsq_le : (∑ k ∈ Icc 1 (2 * d - 1), |coeff f k|) ^ 2 ≤
        ((Icc 1 (2 * d - 1)).card : ℝ) * (∑ k ∈ Icc 1 (2 * d - 1), (coeff f k) ^ 2) := by
      have h := sq_sum_le_card_mul_sum_sq (s := Icc 1 (2 * d - 1)) (f := fun k => |coeff f k|)
      simpa [sq_abs] using h
    have hcard : ((Icc 1 (2 * d - 1)).card : ℝ) = (2 * d - 1 : ℝ) := by
      rw [Nat.card_Icc]; have : 2 * d - 1 + 1 - 1 = 2 * d - 1 := by omega
      rw [this, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcard] at hsq_le
    have hprod : (∑ k ∈ Icc 1 (2 * d - 1), |coeff f k|) ^ 2 ≤
        (Real.sqrt (2 * (2 * d - 1 : ℝ)) * B) ^ 2 := by
      have hnn : 0 ≤ (2 * d - 1 : ℝ) := by
        have : (1 : ℝ) ≤ (2 * d : ℝ) := by exact_mod_cast (show 1 ≤ 2 * d by omega)
        linarith
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc (∑ k ∈ Icc 1 (2 * d - 1), |coeff f k|) ^ 2
          ≤ (2 * d - 1 : ℝ) * ∑ k ∈ Icc 1 (2 * d - 1), (coeff f k) ^ 2 := hsq_le
        _ ≤ (2 * d - 1 : ℝ) * (2 * B ^ 2) := mul_le_mul_of_nonneg_left hsum_sq hnn
        _ = 2 * (2 * d - 1 : ℝ) * B ^ 2 := by ring
    exact le_of_sq_le_sq hprod (by positivity)
  rw [dvpL1Norm_split_zero f hd]
  calc |coeff f 0| + ∑ k ∈ Icc 1 (2 * d - 1), |dvpCoeff f d k|
      ≤ |coeff f 0| + ∑ k ∈ Icc 1 (2 * d - 1), |coeff f k| :=
        add_le_add le_rfl (Finset.sum_le_sum fun k _ => abs_dvpCoeff_le_abs_coeff f d k)
    _ ≤ 2 * B + Real.sqrt (2 * (2 * d - 1 : ℝ)) * B := add_le_add h0 hcs

/-- **Integration-by-parts decay for `C¹` functions**: if `g(θ) = f(cos θ)` is `C¹` on `[0, π]`,
then `|c_k(f)| ≤ (2 / (π k)) ∫_0^π |g'(θ)| dθ` for `k ≥ 1`. -/
theorem abs_coeff_le_of_c1 {f g' : ℝ → ℝ}
    (hg' : ContinuousOn g' (Set.Icc 0 π))
    (hderiv : ∀ θ ∈ Set.Icc 0 π, HasDerivAt (fun t => f (cos t)) (g' θ) θ)
    {k : ℕ} (hk : 1 ≤ k) :
    |coeff f k| ≤ (2 / (π * (k : ℝ))) * ∫ θ in (0 : ℝ)..π, |g' θ| := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hibp : ∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * f (cos θ) =
      -(1 / (k : ℝ)) * ∫ θ in (0 : ℝ)..π, sin ((k : ℝ) * θ) * g' θ := by
    have h1 : ∀ θ ∈ Set.uIcc (0 : ℝ) π,
        HasDerivAt (fun t => sin ((k : ℝ) * t) / (k : ℝ)) (cos ((k : ℝ) * θ)) θ := by
      intro θ _
      have hd := (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (k : ℝ))
      have hd' : HasDerivAt (fun t => sin ((k : ℝ) * t) / (k : ℝ))
          (cos ((k : ℝ) * θ) * ((k : ℝ) * 1) / (k : ℝ)) θ := hd.div_const (k : ℝ)
      exact hd'.congr_deriv (by field_simp [hk_pos.ne'])
    have h2 : ∀ θ ∈ Set.uIcc (0 : ℝ) π, HasDerivAt (fun t => f (cos t)) (g' θ) θ := by
      intro θ hθ; rw [Set.uIcc_of_le pi_nonneg] at hθ; exact hderiv θ hθ
    have hcont1 : ContinuousOn (fun θ => cos ((k : ℝ) * θ)) (Set.Icc 0 π) :=
      (continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
    have hcont2 : ContinuousOn g' (Set.Icc 0 π) := hg'
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t => f (cos t)) (u' := g')
      (v := fun t => sin ((k : ℝ) * t) / (k : ℝ)) (v' := fun t => cos ((k : ℝ) * t))
      h2 h1 (hcont2.intervalIntegrable_of_Icc pi_nonneg)
      (hcont1.intervalIntegrable_of_Icc pi_nonneg)
    have hsin_pi : sin ((k : ℝ) * π) = 0 := Real.sin_nat_mul_pi k
    have hrw : (∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * f (cos θ)) =
        ∫ θ in (0 : ℝ)..π, f (cos θ) * cos ((k : ℝ) * θ) :=
      intervalIntegral.integral_congr fun _ _ => mul_comm _ _
    rw [hrw, hparts, hsin_pi, mul_zero, zero_div, mul_zero, sin_zero, zero_div, mul_zero,
      sub_self, zero_sub]
    have hsub : (∫ θ in (0 : ℝ)..π, g' θ * (sin ((k : ℝ) * θ) / (k : ℝ))) =
        (1 / (k : ℝ)) * ∫ θ in (0 : ℝ)..π, sin ((k : ℝ) * θ) * g' θ := by
      have : ∀ θ, g' θ * (sin ((k : ℝ) * θ) / (k : ℝ)) =
        (1 / (k : ℝ)) * (sin ((k : ℝ) * θ) * g' θ) :=
        fun θ => by ring
      simp_rw [this]
      rw [intervalIntegral.integral_const_mul]
    rw [hsub]; ring
  unfold coeff
  rw [hibp, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / π),
    abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ))]
  have hle : |∫ θ in (0 : ℝ)..π, sin ((k : ℝ) * θ) * g' θ| ≤ ∫ θ in (0 : ℝ)..π, |g' θ| := by
    calc |∫ θ in (0 : ℝ)..π, sin ((k : ℝ) * θ) * g' θ|
        ≤ ∫ θ in (0 : ℝ)..π, |sin ((k : ℝ) * θ) * g' θ| :=
          intervalIntegral.abs_integral_le_integral_abs pi_nonneg
      _ ≤ ∫ θ in (0 : ℝ)..π, |g' θ| := by
          refine intervalIntegral.integral_mono_on pi_nonneg ?_
            (hg'.abs.intervalIntegrable_of_Icc pi_nonneg) fun θ _ => ?_
          · exact ((continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.mul
              hg').abs.intervalIntegrable_of_Icc pi_nonneg
          · rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  calc 2 / π * (1 / (k : ℝ) * |∫ θ in (0 : ℝ)..π, sin ((k : ℝ) * θ) * g' θ|)
      ≤ 2 / π * (1 / (k : ℝ) * ∫ θ in (0 : ℝ)..π, |g' θ|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)
    _ = 2 / (π * (k : ℝ)) * ∫ θ in (0 : ℝ)..π, |g' θ| := by ring

/-- **Second-order decay for `C²` functions**: if `g(θ) = f(cos θ)` is `C²` on `[0, π]` with
`g'(0) = g'(π) = 0` (automatic whenever `f` is `C¹` on `[-1, 1]`) and `|g''(θ)| ≤ M`, then
`|c_k(f)| ≤ 2 M / k²` for `k ≥ 1`, hence `dvpL1Norm f d ≤ 2 B + 4 M` (using `∑ 1/k² ≤ 2`). -/
theorem abs_coeff_le_of_c2 {f g' g'' : ℝ → ℝ}
    (hg' : ContinuousOn g' (Set.Icc 0 π))
    (hg'' : ContinuousOn g'' (Set.Icc 0 π))
    (hderiv1 : ∀ θ ∈ Set.Icc 0 π, HasDerivAt (fun t => f (cos t)) (g' θ) θ)
    (hderiv2 : ∀ θ ∈ Set.Icc 0 π, HasDerivAt g' (g'' θ) θ)
    (hg'0 : g' 0 = 0) (hg'pi : g' π = 0)
    {M : ℝ} (hM : ∀ θ ∈ Set.Icc 0 π, |g'' θ| ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    |coeff f k| ≤ 2 * M / (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hibp1 : ∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * f (cos θ) =
      -(1 / (k : ℝ)) * ∫ θ in (0 : ℝ)..π, sin ((k : ℝ) * θ) * g' θ := by
    have h1 : ∀ θ ∈ Set.uIcc (0 : ℝ) π,
        HasDerivAt (fun t => sin ((k : ℝ) * t) / (k : ℝ)) (cos ((k : ℝ) * θ)) θ := by
      intro θ _
      have hd := (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (k : ℝ))
      have hd' : HasDerivAt (fun t => sin ((k : ℝ) * t) / (k : ℝ))
          (cos ((k : ℝ) * θ) * ((k : ℝ) * 1) / (k : ℝ)) θ := hd.div_const (k : ℝ)
      exact hd'.congr_deriv (by field_simp [hk_pos.ne'])
    have h2 : ∀ θ ∈ Set.uIcc (0 : ℝ) π, HasDerivAt (fun t => f (cos t)) (g' θ) θ := by
      intro θ hθ; rw [Set.uIcc_of_le pi_nonneg] at hθ; exact hderiv1 θ hθ
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      h2 h1 (hg'.intervalIntegrable_of_Icc pi_nonneg)
      ((continuous_cos.comp (continuous_const.mul
        continuous_id)).continuousOn.intervalIntegrable_of_Icc pi_nonneg)
    have hsin_pi : sin ((k : ℝ) * π) = 0 := Real.sin_nat_mul_pi k
    have hrw : (∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * f (cos θ)) =
        ∫ θ in (0 : ℝ)..π, f (cos θ) * cos ((k : ℝ) * θ) :=
      intervalIntegral.integral_congr fun _ _ => mul_comm _ _
    rw [hrw, hparts, hsin_pi, mul_zero, zero_div, mul_zero, sin_zero, zero_div, mul_zero,
      sub_self, zero_sub]
    have hsub : (∫ θ in (0 : ℝ)..π, g' θ * (sin ((k : ℝ) * θ) / (k : ℝ))) =
        (1 / (k : ℝ)) * ∫ θ in (0 : ℝ)..π, sin ((k : ℝ) * θ) * g' θ := by
      have : ∀ θ, g' θ * (sin ((k : ℝ) * θ) / (k : ℝ)) =
        (1 / (k : ℝ)) * (sin ((k : ℝ) * θ) * g' θ) :=
        fun θ => by ring
      simp_rw [this]; rw [intervalIntegral.integral_const_mul]
    rw [hsub]; ring
  have hibp2 : ∫ θ in (0 : ℝ)..π, sin ((k : ℝ) * θ) * g' θ =
      (1 / (k : ℝ)) * ∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * g'' θ := by
    have h1 : ∀ θ ∈ Set.uIcc (0 : ℝ) π,
        HasDerivAt (fun t => -(cos ((k : ℝ) * t) / (k : ℝ))) (sin ((k : ℝ) * θ)) θ := by
      intro θ _
      have hd := (Real.hasDerivAt_cos ((k : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (k : ℝ))
      have hd' : HasDerivAt (fun t => -(cos ((k : ℝ) * t) / (k : ℝ)))
          (-(-sin ((k : ℝ) * θ) * ((k : ℝ) * 1) / (k : ℝ))) θ := (hd.div_const (k : ℝ)).neg
      exact hd'.congr_deriv (by field_simp [hk_pos.ne'])
    have h2 : ∀ θ ∈ Set.uIcc (0 : ℝ) π, HasDerivAt g' (g'' θ) θ := by
      intro θ hθ; rw [Set.uIcc_of_le pi_nonneg] at hθ; exact hderiv2 θ hθ
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      h2 h1 (hg''.intervalIntegrable_of_Icc pi_nonneg)
      ((continuous_sin.comp (continuous_const.mul
        continuous_id)).continuousOn.intervalIntegrable_of_Icc pi_nonneg)
    have hrw : (∫ θ in (0 : ℝ)..π, sin ((k : ℝ) * θ) * g' θ) =
        ∫ θ in (0 : ℝ)..π, g' θ * sin ((k : ℝ) * θ) :=
      intervalIntegral.integral_congr fun _ _ => mul_comm _ _
    rw [hrw, hparts, hg'0, hg'pi, zero_mul, zero_mul, sub_zero, zero_sub]
    have hsub : (∫ θ in (0 : ℝ)..π, g'' θ * -(cos ((k : ℝ) * θ) / (k : ℝ))) =
        -(1 / (k : ℝ)) * ∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * g'' θ := by
      have : ∀ θ, g'' θ * -(cos ((k : ℝ) * θ) / (k : ℝ)) =
          -(1 / (k : ℝ)) * (cos ((k : ℝ) * θ) * g'' θ) := fun θ => by ring
      simp_rw [this]; rw [intervalIntegral.integral_const_mul]
    rw [hsub]; ring
  unfold coeff
  rw [hibp1, hibp2]
  have hM_nn : 0 ≤ M := (abs_nonneg (g'' 0)).trans (hM 0 ⟨le_rfl, pi_nonneg⟩)
  have hle : |∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * g'' θ| ≤ π * M := by
    calc |∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * g'' θ|
        ≤ ∫ θ in (0 : ℝ)..π, |cos ((k : ℝ) * θ) * g'' θ| :=
          intervalIntegral.abs_integral_le_integral_abs pi_nonneg
      _ ≤ ∫ _θ in (0 : ℝ)..π, M := by
          refine intervalIntegral.integral_mono_on pi_nonneg ?_ intervalIntegrable_const
            fun θ hθ => ?_
          · exact ((continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul
              hg'').abs.intervalIntegrable_of_Icc pi_nonneg
          · rw [abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hM θ hθ)
      _ = π * M := by simp [intervalIntegral.integral_const]
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / π),
    abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ))]
  calc 2 / π * (1 / (k : ℝ) * (1 / (k : ℝ) * |∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * g'' θ|))
      ≤ 2 / π * (1 / (k : ℝ) * (1 / (k : ℝ) * (π * M))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity))
            (by positivity))
          (by positivity)
    _ = 2 * M / (k : ℝ) ^ 2 := by field_simp [pi_ne_zero, hk_pos.ne']

/-- **Corollary: `C¹` / monotone `dvpL1Norm` bound** (`O(B + V log d)`):
if `g(θ) = f(cos θ)` is `C¹` on `[0, π]` with `|f| ≤ B` and `∫_0^π |g'(θ)| dθ ≤ V`, then
`dvpL1Norm f d ≤ 2 B + (2 / π) V (1 + log(2 d - 1))`. -/
theorem dvpL1Norm_le_of_c1 {f g' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hg' : ContinuousOn g' (Set.Icc 0 π))
    (hderiv : ∀ θ ∈ Set.Icc 0 π, HasDerivAt (fun t => f (cos t)) (g' θ) θ)
    {B V : ℝ} (hB : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ B)
    (hV : ∫ θ in (0 : ℝ)..π, |g' θ| ≤ V) {d : ℕ} (hd : 1 ≤ d) :
    dvpL1Norm f d ≤ 2 * B + (2 / π) * V * (1 + Real.log (2 * d - 1 : ℕ)) := by
  have h0 : |coeff f 0| ≤ 2 * B := abs_coeff_zero_le_two_mul hf hB
  have hV_nn : 0 ≤ V :=
    (intervalIntegral.integral_nonneg pi_nonneg fun _ _ => abs_nonneg _).trans hV
  have hharm : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log (m + 1 : ℕ) - Real.log m := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
          have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have hdiv : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) = 1 - 1 / ((m + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [hm1_pos.ne']; ring
          have h := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
          rw [Real.log_div hm_pos.ne' hm1_pos.ne', hdiv] at h; linarith
        linarith [ih hm1]
  rw [dvpL1Norm_split_zero f hd]
  have hrest : ∑ k ∈ Icc 1 (2 * d - 1), |dvpCoeff f d k| ≤
      (2 / π) * V * (1 + Real.log (2 * d - 1 : ℕ)) := by
    calc ∑ k ∈ Icc 1 (2 * d - 1), |dvpCoeff f d k|
        ≤ ∑ k ∈ Icc 1 (2 * d - 1), |coeff f k| :=
            Finset.sum_le_sum fun k _ => abs_dvpCoeff_le_abs_coeff f d k
      _ ≤ ∑ k ∈ Icc 1 (2 * d - 1), (2 / (π * (k : ℝ))) * V := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 := (Finset.mem_Icc.mp hk).1
          exact (abs_coeff_le_of_c1 hg' hderiv hk1).trans
            (mul_le_mul_of_nonneg_left hV (by positivity))
      _ = (2 / π) * V * ∑ k ∈ Icc 1 (2 * d - 1), (1 : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (2 / π) * V * (1 + Real.log (2 * d - 1 : ℕ)) :=
          mul_le_mul_of_nonneg_left (hharm (2 * d - 1) (by omega)) (by positivity)
  linarith [h0, hrest]

/-- **Corollary: `C²` `dvpL1Norm` bound** (`O(B + M)`):
if `g(θ) = f(cos θ)` is `C²` on `[0, π]` with `g'(0) = g'(π) = 0`, `|f| ≤ B`, and `|g''| ≤ M`,
then `dvpL1Norm f d ≤ 2 B + 4 M` for every `d ≥ 1`. -/
theorem dvpL1Norm_le_of_c2 {f g' g'' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hg' : ContinuousOn g' (Set.Icc 0 π))
    (hg'' : ContinuousOn g'' (Set.Icc 0 π))
    (hderiv1 : ∀ θ ∈ Set.Icc 0 π, HasDerivAt (fun t => f (cos t)) (g' θ) θ)
    (hderiv2 : ∀ θ ∈ Set.Icc 0 π, HasDerivAt g' (g'' θ) θ)
    (hg'0 : g' 0 = 0) (hg'pi : g' π = 0)
    {B M : ℝ} (hB : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ B)
    (hM : ∀ θ ∈ Set.Icc 0 π, |g'' θ| ≤ M) {d : ℕ} (hd : 1 ≤ d) :
    dvpL1Norm f d ≤ 2 * B + 4 * M := by
  have h0 : |coeff f 0| ≤ 2 * B := abs_coeff_zero_le_two_mul hf hB
  have hM_nn : 0 ≤ M := (abs_nonneg (g'' 0)).trans (hM 0 ⟨le_rfl, pi_nonneg⟩)
  have hsq_sum : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp; norm_num
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
          have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          rw [div_le_iff₀ (sq_pos_of_pos hm1_pos)]
          have : (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ 2 =
              ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
            push_cast; field_simp [hm_pos.ne', hm1_pos.ne']; ring
          have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) :=
            (one_le_div hm_pos).mpr (by exact_mod_cast Nat.le_succ m)
          linarith
        linarith [ih hm1]
  rw [dvpL1Norm_split_zero f hd]
  have hrest : ∑ k ∈ Icc 1 (2 * d - 1), |dvpCoeff f d k| ≤ 4 * M := by
    calc ∑ k ∈ Icc 1 (2 * d - 1), |dvpCoeff f d k|
        ≤ ∑ k ∈ Icc 1 (2 * d - 1), |coeff f k| :=
            Finset.sum_le_sum fun k _ => abs_dvpCoeff_le_abs_coeff f d k
      _ ≤ ∑ k ∈ Icc 1 (2 * d - 1), 2 * M / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum fun k hk => abs_coeff_le_of_c2 hg' hg'' hderiv1 hderiv2 hg'0 hg'pi hM
            (Finset.mem_Icc.mp hk).1
      _ = (2 * M) * ∑ k ∈ Icc 1 (2 * d - 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (2 * M) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := hsq_sum (2 * d - 1) (by omega)
          have hnn : (0 : ℝ) ≤ 1 / ((2 * d - 1 : ℕ) : ℝ) := by positivity
          linarith
      _ = 4 * M := by ring
  linarith [h0, hrest]


end PaperLib.Chebyshev
