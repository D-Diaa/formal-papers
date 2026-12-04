module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.Tactic
public import PaperLib.NumberTheory.DiophantineApproximation.LinearForms.MultiplicityEstimate
public import PaperLib.NumberTheory.DiophantineApproximation.LinearForms.MultiplicityEstimateCore1
public import PaperLib.NumberTheory.DiophantineApproximation.LinearForms.WeilHeightSiegel

/-!
# Baker's Auxiliary Function, Analytic Extrapolation, and Kummer Descent

This module formalizes the three core mechanisms of Baker's method for linear forms in
logarithms of algebraic numbers:

1. **Construction of the auxiliary polynomial via Siegel's lemma**: given degree bounds
   `(D₀, D)`, vanishing parameters `(S, T)`, and algebraic/integer data `(w, α)`, construct
   a nonzero polynomial `P ∈ GroupPoly n R` vanishing to order `T` at `s = 0, …, S - 1`
   along the tangent direction `(1, w)` with explicit height bounds, together with its
   associated entire auxiliary function `bakerAuxFunc`.
2. **Analytic extrapolation via Schwarz's lemma and Cauchy estimates**: prove a multiple-zero
   Schwarz lemma on disks, Cauchy's estimate for iterated derivatives, and combine them with
   Liouville's inequality to enlarge the vanishing set `(S, T) ↦ (S', T')` of the auxiliary
   polynomial even under small perturbations from a linear form in logarithms, connecting
   directly to multiplicity estimates.
3. **Kummer-theoretic prime-division descent**: formalize `p`-th power independence, prove
   that adjoining a `p`-th root of a non-`p`-th-power forces `p ∣ [L : K]`, and establish
   strict prime-division descent on exponent vectors of linear forms in logarithms.
-/

@[expose] public section

namespace PaperLib.NumberTheory.DiophantineApproximation.LinearForms.BakerExtrapolation

open scoped BigOperators
open NumberField
open PaperLib.NumberTheory.DiophantineApproximation.LinearForms.WeilHeightSiegel
open PaperLib.NumberTheory.DiophantineApproximation.LinearForms.MultiplicityEstimate

/-!
## Part I: Baker's Auxiliary Function and Siegel Construction
-/

/-- The linear form `Λ = ∑ i, b_i * logα_i` associated to integer exponents `b`
and complex logarithms `logα`. -/
def linearForm {n : ℕ} (b : Fin n → ℤ) (logα : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, (b i : ℂ) * logα i

/-- Baker's entire auxiliary function associated to a group polynomial `P : GroupPoly n ℂ`
supported in `degreeBox D` and complex logarithms `logα : Fin n → ℂ`:
`F(z) = ∑ e ∈ degreeBox D, P_e(z) * exp (z * ∑ i, logα i * e i)`. -/
noncomputable def bakerAuxFunc {n : ℕ} (D : Fin n → ℕ) (P : GroupPoly n ℂ)
    (logα : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∑ e ∈ degreeBox D,
    (coeffPoly P e).eval z * Complex.exp (z * ∑ i : Fin n, logα i * (e i : ℂ))

/-- Baker's auxiliary function is entire on `ℂ`. -/
lemma differentiable_bakerAuxFunc {n : ℕ} (D : Fin n → ℕ) (P : GroupPoly n ℂ)
    (logα : Fin n → ℂ) : Differentiable ℂ (bakerAuxFunc D P logα) := by
  unfold bakerAuxFunc
  refine Differentiable.fun_sum fun e _ => ?_
  exact (coeffPoly P e).differentiable.mul
    (Complex.differentiable_exp.comp (differentiable_id.mul_const _))

/-- The first complex derivative of `bakerAuxFunc D P logα` is the auxiliary function of
`tangentDeriv 1 logα P`. -/
lemma deriv_bakerAuxFunc {n : ℕ} (D : Fin n → ℕ) (P : GroupPoly n ℂ)
    (logα : Fin n → ℂ) :
    deriv (bakerAuxFunc D P logα) = bakerAuxFunc D (tangentDeriv 1 logα P) logα := by
  funext z
  have h : HasDerivAt (bakerAuxFunc D P logα)
      (bakerAuxFunc D (tangentDeriv 1 logα P) logα z) z := by
    unfold bakerAuxFunc
    refine HasDerivAt.fun_sum fun e _ => ?_
    have h1 : HasDerivAt (fun w => (coeffPoly P e).eval w)
        ((coeffPoly P e).derivative.eval z) z := (coeffPoly P e).hasDerivAt z
    have h2 : HasDerivAt (fun w => Complex.exp (w * ∑ i : Fin n, logα i * (e i : ℂ)))
        (Complex.exp (z * ∑ i : Fin n, logα i * (e i : ℂ)) *
          (1 * ∑ i : Fin n, logα i * (e i : ℂ))) z :=
      ((hasDerivAt_id z).mul_const (∑ i : Fin n, logα i * (e i : ℂ))).cexp
    convert h1.mul h2 using 1
    rw [coeffPoly_tangentDeriv]
    simp [shiftDeriv, -map_sum]
    ring
  exact h.deriv

/-- The `k`-th complex derivative of `bakerAuxFunc D P logα` is the auxiliary function of
`(tangentDeriv 1 logα)^[k] P`. -/
lemma iteratedDeriv_bakerAuxFunc {n : ℕ} (D : Fin n → ℕ) (P : GroupPoly n ℂ)
    (logα : Fin n → ℂ) (k : ℕ) :
    iteratedDeriv k (bakerAuxFunc D P logα) =
      bakerAuxFunc D ((tangentDeriv 1 logα)^[k] P) logα := by
  induction k with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, deriv_bakerAuxFunc, Function.iterate_succ_apply']

/-- When `∀ i, P.degreeOf (some i) ≤ D i`, `bakerAuxFunc D P logα z` equals `evalPoint`
at `(z, fun i => exp (z * logα i))`. -/
lemma bakerAuxFunc_eq_evalPoint {n : ℕ} (D : Fin n → ℕ) (P : GroupPoly n ℂ)
    (hD : ∀ i : Fin n, P.degreeOf (some i) ≤ D i) (logα : Fin n → ℂ) (z : ℂ) :
    bakerAuxFunc D P logα z = evalPoint z (fun i => Complex.exp (z * logα i)) P := by
  unfold bakerAuxFunc
  have hexp : ∀ e : Fin n → ℕ,
      Complex.exp (z * ∑ i : Fin n, logα i * (e i : ℂ)) =
        ∏ i : Fin n, (Complex.exp (z * logα i)) ^ (e i) := by
    intro e
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hexp]
  exact (evalPoint_eq_sum_coeffPoly hD z (fun i => Complex.exp (z * logα i))).symm

/-- At a natural number point `s : ℕ`, if `Complex.exp (logα i) = α i` for all `i`, then
the `k`-th derivative of `bakerAuxFunc` at `s` equals the algebraic evaluation of
`(tangentDeriv 1 logα)^[k] P` at `(s, α^s)`. -/
lemma iteratedDeriv_bakerAuxFunc_nat {n : ℕ} (D : Fin n → ℕ) (P : GroupPoly n ℂ)
    (hD : ∀ i : Fin n, P.degreeOf (some i) ≤ D i)
    (logα α : Fin n → ℂ) (hexp : ∀ i, Complex.exp (logα i) = α i) (k s : ℕ) :
    iteratedDeriv k (bakerAuxFunc D P logα) (s : ℂ) =
      evalPoint (s : ℂ) (fun i => (α i) ^ s) ((tangentDeriv 1 logα)^[k] P) := by
  have hDk : ∀ m (i : Fin n), ((tangentDeriv 1 logα)^[m] P).degreeOf (some i) ≤ D i := by
    intro m
    induction m with
    | zero => exact hD
    | succ m ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact (degreeOf_tangentDeriv_le ..).trans (ih i)
  rw [iteratedDeriv_bakerAuxFunc, bakerAuxFunc_eq_evalPoint D _ (hDk k)]
  simp only [Complex.exp_nat_mul, hexp]

/-- Uniform upper bound for `‖bakerAuxFunc D P logα z‖` on the closed disk `‖z‖ ≤ R`,
in terms of the degree bounds `(D₀, D)`, a coefficient height bound `H`, and `‖logα i‖`. -/
lemma norm_bakerAuxFunc_le {n : ℕ} (D₀ : ℕ) (D : Fin n → ℕ) (P : GroupPoly n ℂ)
    (hD₀ : P.degreeOf none ≤ D₀) (_hD : ∀ i : Fin n, P.degreeOf (some i) ≤ D i)
    (logα : Fin n → ℂ) (H R : ℝ) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hcoeff : ∀ m, ‖P.coeff m‖ ≤ H) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖bakerAuxFunc D P logα z‖ ≤
      ((D₀ + 1 : ℕ) : ℝ) * ((degreeBox D).card : ℝ) * H *
        (max 1 R) ^ D₀ * Real.exp (R * ∑ i : Fin n, ‖logα i‖ * (D i : ℝ)) := by
  unfold bakerAuxFunc
  calc
    ‖∑ e ∈ degreeBox D,
        (coeffPoly P e).eval z * Complex.exp (z * ∑ i : Fin n, logα i * (e i : ℂ))‖
      ≤ ∑ e ∈ degreeBox D,
          ‖(coeffPoly P e).eval z * Complex.exp (z * ∑ i : Fin n, logα i * (e i : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _e ∈ degreeBox D,
          ((D₀ + 1 : ℕ) : ℝ) * H * (max 1 R) ^ D₀ *
            Real.exp (R * ∑ i : Fin n, ‖logα i‖ * (D i : ℝ)) := by
        apply Finset.sum_le_sum
        intro e he
        rw [norm_mul]
        have h_eval : ‖(coeffPoly P e).eval z‖ ≤ ((D₀ + 1 : ℕ) : ℝ) * H * (max 1 R) ^ D₀ := by
          have hdeg : (coeffPoly P e).natDegree < D₀ + 1 :=
            Nat.lt_succ_of_le ((natDegree_coeffPoly_le P e).trans hD₀)
          rw [Polynomial.eval_eq_sum_range' hdeg]
          calc
            ‖∑ k ∈ Finset.range (D₀ + 1), (coeffPoly P e).coeff k * z ^ k‖
              ≤ ∑ k ∈ Finset.range (D₀ + 1), ‖(coeffPoly P e).coeff k * z ^ k‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _k ∈ Finset.range (D₀ + 1), H * (max 1 R) ^ D₀ := by
                apply Finset.sum_le_sum
                intro k hk
                rw [Finset.mem_range] at hk
                rw [norm_mul, norm_pow]
                have hc : ‖(coeffPoly P e).coeff k‖ ≤ H := by
                  rw [coeff_coeffPoly]
                  exact hcoeff _
                have hzpow : ‖z‖ ^ k ≤ (max 1 R) ^ D₀ := by
                  calc
                    ‖z‖ ^ k ≤ (max 1 R) ^ k :=
                      pow_le_pow_left₀ (norm_nonneg z) (hz.trans (le_max_right 1 R)) k
                    _ ≤ (max 1 R) ^ D₀ :=
                      pow_le_pow_right₀ (le_max_left 1 R) (Nat.lt_succ_iff.mp hk)
                exact mul_le_mul hc hzpow (pow_nonneg (norm_nonneg z) k) hH
            _ = ((D₀ + 1 : ℕ) : ℝ) * H * (max 1 R) ^ D₀ := by
                simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
        have h_exp : ‖Complex.exp (z * ∑ i : Fin n, logα i * (e i : ℂ))‖ ≤
            Real.exp (R * ∑ i : Fin n, ‖logα i‖ * (D i : ℝ)) := by
          rw [Complex.norm_exp]
          apply Real.exp_le_exp.mpr
          calc
            (z * ∑ i : Fin n, logα i * (e i : ℂ)).re
              ≤ ‖z * ∑ i : Fin n, logα i * (e i : ℂ)‖ := Complex.re_le_norm _
            _ = ‖z‖ * ‖∑ i : Fin n, logα i * (e i : ℂ)‖ := norm_mul _ _
            _ ≤ R * ∑ i : Fin n, ‖logα i * (e i : ℂ)‖ :=
                mul_le_mul hz (norm_sum_le _ _) (norm_nonneg _) hR
            _ ≤ R * ∑ i : Fin n, ‖logα i‖ * (D i : ℝ) := by
                apply mul_le_mul_of_nonneg_left _ hR
                apply Finset.sum_le_sum
                intro i _
                rw [norm_mul, Complex.norm_natCast]
                have hei : e i ≤ D i := by
                  simp only [degreeBox, Fintype.mem_piFinset, Finset.mem_range,
                    Order.lt_add_one_iff] at he
                  have := he i
                  omega
                exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hei) (norm_nonneg _)
        exact mul_le_mul h_eval h_exp (norm_nonneg _) (by positivity)
    _ = ((D₀ + 1 : ℕ) : ℝ) * ((degreeBox D).card : ℝ) * H *
          (max 1 R) ^ D₀ * Real.exp (R * ∑ i : Fin n, ‖logα i‖ * (D i : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Bound on the `ℓ¹`-norm of `(shiftDeriv 1 lam)^[t] (X ^ k)` over `ℤ`. -/
lemma sum_abs_coeff_iterate_shiftDeriv_X_pow (D₀ k t : ℕ) (hk : k ≤ D₀) (lam : ℤ) :
    ∑ j ∈ Finset.range (D₀ + 1),
      |(((shiftDeriv (1 : ℤ) lam)^[t] (Polynomial.X ^ k)).coeff j : ℝ)| ≤
      (1 + (D₀ : ℝ) + |(lam : ℝ)|) ^ t := by
  have hcoeff : ∀ (Q : Polynomial ℤ) (j : ℕ),
      (shiftDeriv (1 : ℤ) lam Q).coeff j = Q.coeff (j + 1) * (j + 1 : ℤ) + lam * Q.coeff j := by
    intro Q j
    simp [shiftDeriv, Polynomial.coeff_derivative]
  suffices h : (∀ j > D₀, ((shiftDeriv (1 : ℤ) lam)^[t] (Polynomial.X ^ k)).coeff j = 0) ∧
      ∑ j ∈ Finset.range (D₀ + 1),
        |(((shiftDeriv (1 : ℤ) lam)^[t] (Polynomial.X ^ k)).coeff j : ℝ)| ≤
        (1 + (D₀ : ℝ) + |(lam : ℝ)|) ^ t from h.2
  induction t with
  | zero =>
    constructor
    · intro j hj
      simp only [Function.iterate_zero, id_eq, Polynomial.coeff_X_pow]
      rw [ite_eq_right (by omega)]
    · simp only [Function.iterate_zero, id_eq, pow_zero]
      rw [Finset.sum_eq_single k]
      · simp [Polynomial.coeff_X_pow]
      · intro j _ hjk
        simp [Polynomial.coeff_X_pow, hjk]
      · intro hk'
        exact absurd (Finset.mem_range.mpr (by omega)) hk'
  | succ t ih =>
    set Q := (shiftDeriv (1 : ℤ) lam)^[t] (Polynomial.X ^ k)
    have hQ : (shiftDeriv (1 : ℤ) lam)^[t + 1] (Polynomial.X ^ k) = shiftDeriv (1 : ℤ) lam Q :=
      Function.iterate_succ_apply' _ t _
    rw [hQ]
    constructor
    · intro j hj
      rw [hcoeff, ih.1 (j + 1) (by omega), ih.1 j hj]
      ring
    · calc
        ∑ j ∈ Finset.range (D₀ + 1), |((shiftDeriv (1 : ℤ) lam Q).coeff j : ℝ)|
            ≤ ∑ j ∈ Finset.range (D₀ + 1),
                (|(Q.coeff (j + 1) : ℝ)| * ((j + 1 : ℕ) : ℝ) + |(lam : ℝ)| * |(Q.coeff j : ℝ)|)
                    := by
              apply Finset.sum_le_sum
              intro j _
              rw [hcoeff]
              push_cast
              calc
                |(Q.coeff (j + 1) : ℝ) * ((j : ℝ) + 1) + (lam : ℝ) * (Q.coeff j : ℝ)|
                    ≤ |(Q.coeff (j + 1) : ℝ) * ((j : ℝ) + 1)| + |(lam : ℝ) * (Q.coeff j : ℝ)| :=
                      abs_add_le _ _
                _ = |(Q.coeff (j + 1) : ℝ)| * ((j : ℝ) + 1) + |(lam : ℝ)| * |(Q.coeff j : ℝ)| := by
                      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
        _ = (∑ j ∈ Finset.range (D₀ + 1), |(Q.coeff (j + 1) : ℝ)| * ((j + 1 : ℕ) : ℝ)) +
              |(lam : ℝ)| * ∑ j ∈ Finset.range (D₀ + 1), |(Q.coeff j : ℝ)| := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (D₀ : ℝ) * (∑ j ∈ Finset.range (D₀ + 1), |(Q.coeff j : ℝ)|) +
              |(lam : ℝ)| * ∑ j ∈ Finset.range (D₀ + 1), |(Q.coeff j : ℝ)| := by
              gcongr
              rw [Finset.sum_range_succ, ih.1 (D₀ + 1) (by omega)]
              simp only [Int.cast_zero, abs_zero, zero_mul, add_zero]
              calc
                ∑ j ∈ Finset.range D₀, |(Q.coeff (j + 1) : ℝ)| * ((j + 1 : ℕ) : ℝ)
                    ≤ ∑ j ∈ Finset.range D₀, |(Q.coeff (j + 1) : ℝ)| * (D₀ : ℝ) := by
                      apply Finset.sum_le_sum
                      intro j hj
                      have hj' : j < D₀ := Finset.mem_range.mp hj
                      gcongr
                      exact_mod_cast (by omega : j + 1 ≤ D₀)
                _ = (D₀ : ℝ) * ∑ j ∈ Finset.range D₀, |(Q.coeff (j + 1) : ℝ)| := by
                      rw [← Finset.sum_mul, mul_comm]
                _ ≤ (D₀ : ℝ) * ∑ j ∈ Finset.range (D₀ + 1), |(Q.coeff j : ℝ)| := by
                      gcongr
                      rw [Finset.sum_range_succ']
                      linarith [abs_nonneg (Q.coeff 0 : ℝ)]
        _ ≤ (1 + (D₀ : ℝ) + |(lam : ℝ)|) * ∑ j ∈ Finset.range (D₀ + 1), |(Q.coeff j : ℝ)| := by
              have hS : 0 ≤ ∑ j ∈ Finset.range (D₀ + 1), |(Q.coeff j : ℝ)| :=
                Finset.sum_nonneg (fun _ _ => abs_nonneg _)
              nlinarith
        _ ≤ (1 + (D₀ : ℝ) + |(lam : ℝ)|) * (1 + (D₀ : ℝ) + |(lam : ℝ)|) ^ t := by
              have hbase : 0 ≤ 1 + (D₀ : ℝ) + |(lam : ℝ)| := by positivity
              exact mul_le_mul_of_nonneg_left ih.2 hbase
        _ = (1 + (D₀ : ℝ) + |(lam : ℝ)|) ^ (t + 1) := by
              rw [pow_succ']

/-- Bound on the evaluation of `(tangentDeriv 1 w)^[t]` on a single monomial
`monomial (mkExp k e) 1` at `(s, α^s)` over `ℤ`. -/
lemma abs_evalPoint_iterate_tangentDeriv_monomial_int {n : ℕ} (D₀ S T k s t : ℕ)
    (D : Fin n → ℕ) (e : Fin n → ℕ) (hk : k ≤ D₀) (he : e ∈ degreeBox D)
    (hs : s < S) (ht : t < T) (w α : Fin n → ℤ) :
    |((evalPoint (s : ℤ) (fun i => (α i) ^ s)
        ((tangentDeriv (1 : ℤ) w)^[t] (MvPolynomial.monomial (mkExp k e) (1 : ℤ))) : ℤ) : ℝ)| ≤
      (1 + (D₀ : ℝ) + ∑ i : Fin n, |(w i : ℝ)| * (D i : ℝ)) ^ T *
        (S : ℝ) ^ D₀ * ∏ i : Fin n, (max 1 |(α i : ℝ)|) ^ (S * D i) := by
  let P : GroupPoly n ℤ := MvPolynomial.monomial (mkExp k e) (1 : ℤ)
  have he_le : ∀ i : Fin n, e i ≤ D i := by
    intro i
    simp only [degreeBox, Fintype.mem_piFinset, Finset.mem_range] at he
    exact Nat.lt_succ_iff.mp (he i)
  have hD : ∀ i : Fin n, P.degreeOf (some i) ≤ D i := by
    intro i
    rw [MvPolynomial.degreeOf_monomial_eq (mkExp k e) (some i) (one_ne_zero : (1 : ℤ) ≠ 0)]
    simpa [mkExp] using he_le i
  have hcoeff_ne : ∀ e' : Fin n → ℕ, e' ≠ e → coeffPoly P e' = 0 := by
    intro e' hne
    ext j
    simp only [P, coeff_coeffPoly, MvPolynomial.coeff_monomial, Polynomial.coeff_zero]
    rw [ite_eq_right]
    intro h
    apply hne
    funext i
    have hi := congr_arg (fun f => f (some i)) h
    simpa [mkExp] using hi.symm
  have hcoeff_eq : coeffPoly P e = Polynomial.X ^ k := by
    ext j
    simp only [P, coeff_coeffPoly, MvPolynomial.coeff_monomial, Polynomial.coeff_X_pow]
    by_cases hkj : k = j
    · subst hkj; simp
    · rw [ite_eq_right, ite_eq_right (Ne.symm hkj)]
      intro h
      have hk' := congr_arg (fun f => f none) h
      simp only [mkExp, Finsupp.equivFunOnFinite_symm_apply_apply] at hk'
      exact hkj hk'
  have hshift_zero : ∀ lam : ℤ, ∀ m : ℕ, (shiftDeriv (1 : ℤ) lam)^[m] (0 : Polynomial ℤ) = 0 := by
    intro lam m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [shiftDeriv]
  rw [evalPoint_iterate_tangentDeriv hD]
  rw [Finset.sum_eq_single e]
  · rw [hcoeff_eq]
    set lam : ℤ := ∑ i : Fin n, w i * (e i : ℤ)
    set q : Polynomial ℤ := (shiftDeriv (1 : ℤ) lam)^[t] (Polynomial.X ^ k)
    have hdeg : ∀ m (f : Polynomial ℤ),
        ((shiftDeriv (1 : ℤ) lam)^[m] f).natDegree ≤ f.natDegree := by
      intro m
      induction m with
      | zero => intro f; simp
      | succ m ih =>
        intro f
        rw [Function.iterate_succ_apply']
        refine le_trans ?_ (ih f)
        generalize ((shiftDeriv (1 : ℤ) lam)^[m] f) = g
        simp only [shiftDeriv, map_one, one_mul]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · exact le_trans (Polynomial.natDegree_derivative_le g) (Nat.sub_le _ _)
        · exact Polynomial.natDegree_C_mul_le _ _
    have hq_deg : q.natDegree ≤ D₀ :=
      le_trans (hdeg t (Polynomial.X ^ k)) (le_trans (Polynomial.natDegree_X_pow_le k) hk)
    have hq_eval : |((q.eval (s : ℤ) : ℤ) : ℝ)| ≤
        (1 + (D₀ : ℝ) + ∑ i : Fin n, |(w i : ℝ)| * (D i : ℝ)) ^ T * (S : ℝ) ^ D₀ := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq_deg)]
      push_cast
      calc |∑ j ∈ Finset.range (D₀ + 1), (q.coeff j : ℝ) * (s : ℝ) ^ j|
          ≤ ∑ j ∈ Finset.range (D₀ + 1), |(q.coeff j : ℝ) * (s : ℝ) ^ j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (D₀ + 1), |(q.coeff j : ℝ)| * (S : ℝ) ^ D₀ := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
            rw [abs_mul, abs_pow, abs_of_nonneg hs0]
            have hj_le : j ≤ D₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
            have hsS : (s : ℝ) ≤ (S : ℝ) := by exact_mod_cast le_of_lt hs
            gcongr
            exact le_trans (pow_le_pow_left₀ hs0 hsS j) (pow_le_pow_right₀ hS1 hj_le)
        _ = (∑ j ∈ Finset.range (D₀ + 1), |(q.coeff j : ℝ)|) * (S : ℝ) ^ D₀ := by
            rw [Finset.sum_mul]
        _ ≤ (1 + (D₀ : ℝ) + |(lam : ℝ)|) ^ t * (S : ℝ) ^ D₀ := by
            gcongr
            exact sum_abs_coeff_iterate_shiftDeriv_X_pow D₀ k t hk lam
        _ ≤ (1 + (D₀ : ℝ) + ∑ i : Fin n, |(w i : ℝ)| * (D i : ℝ)) ^ T * (S : ℝ) ^ D₀ := by
            gcongr
            have hlam : |(lam : ℝ)| ≤ ∑ i : Fin n, |(w i : ℝ)| * (D i : ℝ) := by
              simp only [lam, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
              have hei0 : (0 : ℝ) ≤ (e i : ℝ) := Nat.cast_nonneg (e i)
              rw [abs_mul, abs_of_nonneg hei0]
              gcongr
              exact_mod_cast he_le i
            have hbase1 : (1 : ℝ) ≤ 1 + (D₀ : ℝ) + ∑ i : Fin n, |(w i : ℝ)| * (D i : ℝ) := by
              have hsum : 0 ≤ ∑ i : Fin n, |(w i : ℝ)| * (D i : ℝ) :=
                Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
              linarith [Nat.cast_nonneg (α := ℝ) D₀]
            calc (1 + (D₀ : ℝ) + |(lam : ℝ)|) ^ t
                ≤ (1 + (D₀ : ℝ) + ∑ i : Fin n, |(w i : ℝ)| * (D i : ℝ)) ^ t := by gcongr
              _ ≤ (1 + (D₀ : ℝ) + ∑ i : Fin n, |(w i : ℝ)| * (D i : ℝ)) ^ T :=
                  pow_le_pow_right₀ hbase1 (le_of_lt ht)
    have hprod : |((∏ i : Fin n, ((α i) ^ s) ^ (e i) : ℤ) : ℝ)| ≤
        ∏ i : Fin n, (max 1 |(α i : ℝ)|) ^ (S * D i) := by
      rw [Int.cast_prod, Finset.abs_prod]
      gcongr with i _
      push_cast
      rw [← pow_mul, abs_pow]
      have hbase : |(α i : ℝ)| ≤ max 1 |(α i : ℝ)| := le_max_right _ _
      have hbase1 : (1 : ℝ) ≤ max 1 |(α i : ℝ)| := le_max_left _ _
      have hexp : s * e i ≤ S * D i := Nat.mul_le_mul (le_of_lt hs) (he_le i)
      exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hbase _) (pow_le_pow_right₀ hbase1 hexp)
    rw [Int.cast_mul, abs_mul]
    exact mul_le_mul hq_eval hprod (abs_nonneg _) (by positivity)
  · intro b _ hne
    rw [hcoeff_ne b hne, hshift_zero, Polynomial.eval_zero, zero_mul]
  · intro hnot
    exact absurd he hnot

/-- Bound on the complex embedding of the evaluation of `(tangentDeriv 1 w)^[t]` on a single
monomial `monomial (mkExp k e) 1` at `(s, α^s)` over the ring of integers `𝓞 K`. -/
lemma norm_evalPoint_iterate_tangentDeriv_monomial_ringOfIntegers {K : Type*} [Field K]
    [NumberField K] {n : ℕ} (D₀ S T k s t : ℕ) (D : Fin n → ℕ) (e : Fin n → ℕ)
    (hk : k ≤ D₀) (he : e ∈ degreeBox D) (hs : s < S) (ht : t < T)
    (w α : Fin n → 𝓞 K) (W A : ℝ) (hW : 0 ≤ W) (hA : 1 ≤ A)
    (hw : ∀ i (σ : K →+* ℂ), ‖σ ((w i : 𝓞 K) : K)‖ ≤ W)
    (hα : ∀ i (σ : K →+* ℂ), ‖σ ((α i : 𝓞 K) : K)‖ ≤ A) (σ : K →+* ℂ) :
    ‖σ (algebraMap (𝓞 K) K
        (evalPoint (s : 𝓞 K) (fun i => (α i) ^ s)
          ((tangentDeriv (1 : 𝓞 K) w)^[t]
            (MvPolynomial.monomial (mkExp k e) (1 : 𝓞 K)))))‖ ≤
      (1 + (D₀ : ℝ) + W * ∑ i : Fin n, (D i : ℝ)) ^ T *
        (S : ℝ) ^ D₀ * A ^ (S * ∑ i : Fin n, D i) := by
  let φ : 𝓞 K →+* ℂ := σ.comp (algebraMap (𝓞 K) K)
  have hφ_w : ∀ i : Fin n, ‖φ (w i)‖ ≤ W := fun i => hw i σ
  have hφ_α : ∀ i : Fin n, ‖φ (α i)‖ ≤ A := fun i => hα i σ
  have he_le : ∀ i : Fin n, e i ≤ D i := fun i => by
    have hi := (Fintype.mem_piFinset.mp he) i
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hP_deg : ∀ i : Fin n,
      (MvPolynomial.monomial (mkExp k e) (1 : 𝓞 K)).degreeOf (some i) ≤ D i := by
    intro i
    rw [MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero]
    simpa [mkExp] using he_le i
  have hmkExp_eq : ∀ j e', mkExp k e = mkExp j e' ↔ k = j ∧ e = e' := by
    intro j e'
    constructor
    · intro h
      have h0 : mkExp k e none = mkExp j e' none := congrArg (fun f => f none) h
      have h1 : ∀ i, mkExp k e (some i) = mkExp j e' (some i) := fun i =>
        congrArg (fun f => f (some i)) h
      exact ⟨by simpa [mkExp] using h0, funext fun i => by simpa [mkExp] using h1 i⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hcoeffPoly : ∀ e' : Fin n → ℕ,
      coeffPoly (MvPolynomial.monomial (mkExp k e) (1 : 𝓞 K)) e' =
        if e' = e then Polynomial.X ^ k else 0 := by
    intro e'
    ext j
    rw [coeff_coeffPoly, MvPolynomial.coeff_monomial]
    by_cases h : e' = e
    · subst h
      simp [hmkExp_eq, Polynomial.coeff_X_pow, eq_comm]
    · simp [hmkExp_eq, Ne.symm h, h]
  have hshift_zero : ∀ (lam : 𝓞 K) (m : ℕ), (shiftDeriv (1 : 𝓞 K) lam)^[m] 0 = 0 := by
    intro lam m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, map_zero]
  have heval := evalPoint_iterate_tangentDeriv hP_deg (1 : 𝓞 K) w (s : 𝓞 K)
    (fun i => (α i) ^ s) t
  let lam : 𝓞 K := ∑ i : Fin n, w i * (e i : 𝓞 K)
  have heval_single :
      evalPoint (s : 𝓞 K) (fun i => (α i) ^ s)
        ((tangentDeriv (1 : 𝓞 K) w)^[t] (MvPolynomial.monomial (mkExp k e) (1 : 𝓞 K))) =
      ((shiftDeriv (1 : 𝓞 K) lam)^[t] (Polynomial.X ^ k)).eval (s : 𝓞 K) *
        ∏ i : Fin n, ((α i) ^ s) ^ (e i) := by
    rw [heval, Finset.sum_eq_single e]
    · simp [hcoeffPoly, lam]
    · intro e' _ he'
      simp [hcoeffPoly, he', hshift_zero]
    · intro hnot
      exact absurd he hnot
  change ‖φ (evalPoint (s : 𝓞 K) (fun i => (α i) ^ s)
    ((tangentDeriv (1 : 𝓞 K) w)^[t] (MvPolynomial.monomial (mkExp k e) (1 : 𝓞 K))))‖ ≤ _
  rw [heval_single, map_mul, norm_mul]
  -- Bound the α-product factor
  have hprod : ‖φ (∏ i : Fin n, ((α i) ^ s) ^ (e i))‖ ≤ A ^ (S * ∑ i : Fin n, D i) := by
    rw [map_prod, norm_prod]
    calc
      ∏ i : Fin n, ‖φ (((α i) ^ s) ^ (e i))‖
          = ∏ i : Fin n, ‖φ (α i)‖ ^ (s * e i) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [map_pow, map_pow, norm_pow, norm_pow, ← pow_mul]
      _ ≤ ∏ i : Fin n, A ^ (s * e i) := by
            gcongr with i _
            exact hφ_α i
      _ = A ^ (∑ i : Fin n, s * e i) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ A ^ (S * ∑ i : Fin n, D i) := by
            apply pow_le_pow_right₀ hA
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul (le_of_lt hs) (he_le i)
  -- Bound ‖φ lam‖
  have hlam : ‖φ lam‖ ≤ W * ∑ i : Fin n, (D i : ℝ) := by
    calc
      ‖φ lam‖ = ‖∑ i : Fin n, φ (w i) * (e i : ℂ)‖ := by
        simp [lam, map_sum, map_mul]
      _ ≤ ∑ i : Fin n, ‖φ (w i) * (e i : ℂ)‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, ‖φ (w i)‖ * (e i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_natCast]
      _ ≤ ∑ i : Fin n, W * (D i : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul (hφ_w i) (Nat.cast_le.mpr (he_le i)) (Nat.cast_nonneg _) hW
      _ = W * ∑ i : Fin n, (D i : ℝ) := by rw [Finset.mul_sum]
  -- Bound the degree and ℓ¹ norm of (shiftDeriv 1 lam)^[m] (X ^ k) by induction on m
  have hshift_bound : ∀ m : ℕ,
      (∀ j, D₀ < j → ((shiftDeriv (1 : 𝓞 K) lam)^[m] (Polynomial.X ^ k)).coeff j = 0) ∧
      ∑ j ∈ Finset.range (D₀ + 1),
        ‖φ (((shiftDeriv (1 : 𝓞 K) lam)^[m] (Polynomial.X ^ k)).coeff j)‖ ≤
        (1 + (D₀ : ℝ) + ‖φ lam‖) ^ m := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [Function.iterate_zero_apply, Polynomial.coeff_X_pow]
        exact ite_eq_right (by omega)
      · rw [Function.iterate_zero_apply, pow_zero]
        rw [Finset.sum_eq_single k]
        · simp [Polynomial.coeff_X_pow]
        · intro j _ hjk
          simp [Polynomial.coeff_X_pow, hjk]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
    | succ m ih =>
      rcases ih with ⟨ih_deg, ih_sum⟩
      set p := (shiftDeriv (1 : 𝓞 K) lam)^[m] (Polynomial.X ^ k)
      have hcoeff_step : ∀ j : ℕ,
          (shiftDeriv (1 : 𝓞 K) lam p).coeff j =
            p.coeff (j + 1) * ((j + 1 : ℕ) : 𝓞 K) + lam * p.coeff j := by
        intro j
        simp [shiftDeriv, Polynomial.coeff_derivative]
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hcoeff_step]
        rw [ih_deg (j + 1) (by omega), ih_deg j hj]
        simp
      · rw [Function.iterate_succ_apply', pow_succ]
        have hstep_le :
            ∑ j ∈ Finset.range (D₀ + 1), ‖φ ((shiftDeriv (1 : 𝓞 K) lam p).coeff j)‖ ≤
              (D₀ : ℝ) * (∑ j ∈ Finset.range (D₀ + 1), ‖φ (p.coeff j)‖) +
                ‖φ lam‖ * (∑ j ∈ Finset.range (D₀ + 1), ‖φ (p.coeff j)‖) := by
          calc
            ∑ j ∈ Finset.range (D₀ + 1), ‖φ ((shiftDeriv (1 : 𝓞 K) lam p).coeff j)‖
                ≤ ∑ j ∈ Finset.range (D₀ + 1),
                    (‖φ (p.coeff (j + 1))‖ * ((j + 1 : ℕ) : ℝ) +
                      ‖φ lam‖ * ‖φ (p.coeff j)‖) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [hcoeff_step, map_add, map_mul, map_mul]
                  refine (norm_add_le _ _).trans ?_
                  rw [norm_mul, norm_mul, map_natCast, Complex.norm_natCast]
            _ = (∑ j ∈ Finset.range (D₀ + 1), ‖φ (p.coeff (j + 1))‖ * ((j + 1 : ℕ) : ℝ)) +
                  ‖φ lam‖ * (∑ j ∈ Finset.range (D₀ + 1), ‖φ (p.coeff j)‖) := by
                  rw [Finset.sum_add_distrib, Finset.mul_sum]
            _ ≤ (D₀ : ℝ) * (∑ j ∈ Finset.range (D₀ + 1), ‖φ (p.coeff j)‖) +
                  ‖φ lam‖ * (∑ j ∈ Finset.range (D₀ + 1), ‖φ (p.coeff j)‖) := by
                  gcongr
                  rw [Finset.sum_range_succ, ih_deg (D₀ + 1) (by omega), map_zero, norm_zero,
                    zero_mul, add_zero]
                  calc
                    ∑ j ∈ Finset.range D₀, ‖φ (p.coeff (j + 1))‖ * ((j + 1 : ℕ) : ℝ)
                        ≤ ∑ j ∈ Finset.range D₀, ‖φ (p.coeff (j + 1))‖ * (D₀ : ℝ) := by
                          refine Finset.sum_le_sum fun j hj => ?_
                          gcongr
                          exact Nat.cast_le.mpr (Finset.mem_range.mp hj)
                    _ = (D₀ : ℝ) * ∑ j ∈ Finset.range D₀, ‖φ (p.coeff (j + 1))‖ := by
                          rw [← Finset.sum_mul, mul_comm]
                    _ ≤ (D₀ : ℝ) * ∑ j ∈ Finset.range (D₀ + 1), ‖φ (p.coeff j)‖ := by
                          gcongr
                          rw [Finset.sum_range_succ']
                          linarith [norm_nonneg (φ (p.coeff 0))]
        calc
          ∑ j ∈ Finset.range (D₀ + 1), ‖φ ((shiftDeriv (1 : 𝓞 K) lam p).coeff j)‖
              ≤ ((D₀ : ℝ) + ‖φ lam‖) * ∑ j ∈ Finset.range (D₀ + 1), ‖φ (p.coeff j)‖ := by
                linarith
          _ ≤ (1 + (D₀ : ℝ) + ‖φ lam‖) * (1 + (D₀ : ℝ) + ‖φ lam‖) ^ m := by
                refine mul_le_mul (by linarith) ih_sum
                  (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
          _ = (1 + (D₀ : ℝ) + ‖φ lam‖) ^ m * (1 + (D₀ : ℝ) + ‖φ lam‖) := mul_comm _ _
  -- Bound the polynomial evaluation factor
  rcases hshift_bound t with ⟨hq_deg, hq_sum⟩
  set q := (shiftDeriv (1 : 𝓞 K) lam)^[t] (Polynomial.X ^ k)
  have hS_ge_one : (1 : ℝ) ≤ (S : ℝ)
      := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by omega))
  have hq_eval : ‖φ (q.eval (s : 𝓞 K))‖ ≤
      (1 + (D₀ : ℝ) + W * ∑ i : Fin n, (D i : ℝ)) ^ T * (S : ℝ) ^ D₀ := by
    have hnatDeg : q.natDegree < D₀ + 1 := by
      rw [Nat.lt_succ_iff, Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact hq_deg
    have heval_sum : q.eval (s : 𝓞 K) =
        ∑ j ∈ Finset.range (D₀ + 1), q.coeff j * (s : 𝓞 K) ^ j :=
      Polynomial.eval_eq_sum_range' hnatDeg (s : 𝓞 K)
    rw [heval_sum, map_sum]
    calc
      ‖∑ j ∈ Finset.range (D₀ + 1), φ (q.coeff j * (s : 𝓞 K) ^ j)‖
          ≤ ∑ j ∈ Finset.range (D₀ + 1), ‖φ (q.coeff j * (s : 𝓞 K) ^ j)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (D₀ + 1), ‖φ (q.coeff j)‖ * (s : ℝ) ^ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
      _ ≤ ∑ j ∈ Finset.range (D₀ + 1), ‖φ (q.coeff j)‖ * (S : ℝ) ^ D₀ := by
          refine Finset.sum_le_sum fun j hj => ?_
          gcongr
          calc
            (s : ℝ) ^ j ≤ (S : ℝ) ^ j :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (le_of_lt hs)) j
            _ ≤ (S : ℝ) ^ D₀ :=
              pow_le_pow_right₀ hS_ge_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = (∑ j ∈ Finset.range (D₀ + 1), ‖φ (q.coeff j)‖) * (S : ℝ) ^ D₀ := by
          rw [← Finset.sum_mul]
      _ ≤ (1 + (D₀ : ℝ) + W * ∑ i : Fin n, (D i : ℝ)) ^ T * (S : ℝ) ^ D₀ := by
          gcongr
          calc
            ∑ j ∈ Finset.range (D₀ + 1), ‖φ (q.coeff j)‖
                ≤ (1 + (D₀ : ℝ) + ‖φ lam‖) ^ t := hq_sum
            _ ≤ (1 + (D₀ : ℝ) + W * ∑ i : Fin n, (D i : ℝ)) ^ t := by
                gcongr
            _ ≤ (1 + (D₀ : ℝ) + W * ∑ i : Fin n, (D i : ℝ)) ^ T := by
                apply pow_le_pow_right₀ _ (le_of_lt ht)
                have hsum_nonneg : 0 ≤ W * ∑ i : Fin n, (D i : ℝ) :=
                  mul_nonneg hW (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
                linarith [Nat.cast_nonneg (α := ℝ) D₀]
  calc
    ‖φ (q.eval (s : 𝓞 K))‖ * ‖φ (∏ i : Fin n, ((α i) ^ s) ^ (e i))‖
        ≤ ((1 + (D₀ : ℝ) + W * ∑ i : Fin n, (D i : ℝ)) ^ T * (S : ℝ) ^ D₀) *
            A ^ (S * ∑ i : Fin n, D i) :=
          mul_le_mul hq_eval hprod (norm_nonneg _) (by positivity)
    _ = (1 + (D₀ : ℝ) + W * ∑ i : Fin n, (D i : ℝ)) ^ T *
          (S : ℝ) ^ D₀ * A ^ (S * ∑ i : Fin n, D i) := rfl

/-- **Baker's Auxiliary Polynomial Construction (Integer Case)**:
Using Siegel's lemma over `ℤ`, when the number of vanishing conditions `S * T` is strictly
smaller than the number of monomials `N = (D₀ + 1) * ∏ i, (D i + 1)`, there exists a
nonzero `P : GroupPoly n ℤ` of degrees `≤ (D₀, D)` vanishing to order `T` at every
`s ∈ {0, …, S - 1}` along `(1, w)` with explicit Siegel coefficient bound. -/
theorem exists_baker_auxPoly_int {n : ℕ} (D₀ : ℕ) (D : Fin n → ℕ) (S T : ℕ)
    (hS : 0 < S) (hT : 0 < T)
    (hdim : S * T < (D₀ + 1) * ∏ i : Fin n, (D i + 1))
    (w α : Fin n → ℤ) :
    ∃ P : GroupPoly n ℤ,
      P ≠ 0 ∧
      P.degreeOf none ≤ D₀ ∧
      (∀ i : Fin n, P.degreeOf (some i) ≤ D i) ∧
      (∀ s < S, ∀ t < T,
        evalPoint (s : ℤ) (fun i => (α i) ^ s) ((tangentDeriv (1 : ℤ) w)^[t] P) = 0) ∧
      (∀ m, |(P.coeff m : ℝ)| ≤
        ((((D₀ + 1) * ∏ i : Fin n, (D i + 1) : ℕ) : ℝ) *
          ((1 + (D₀ : ℝ) + ∑ i : Fin n, |(w i : ℝ)| * (D i : ℝ)) ^ T *
            (S : ℝ) ^ D₀ * ∏ i : Fin n, (max 1 |(α i : ℝ)|) ^ (S * D i))) ^
          (((S * T : ℕ) : ℝ) /
            ((((D₀ + 1) * ∏ i : Fin n, (D i + 1)) - S * T : ℕ) : ℝ))) := by
  let N : ℕ := (D₀ + 1) * ∏ i : Fin n, (D i + 1)
  have hcard_box : (degreeBox D).card = ∏ i : Fin n, (D i + 1) := card_degreeBox D
  have hcard_col :
      Fintype.card (Fin (D₀ + 1) × {e : Fin n → ℕ // e ∈ degreeBox D}) = N := by
    simp [N, Fintype.card_prod, hcard_box]
  let eRow : Fin (S * T) ≃ Fin S × Fin T := finProdFinEquiv.symm
  let eCol : Fin N ≃ Fin (D₀ + 1) × {e : Fin n → ℕ // e ∈ degreeBox D} :=
    Fintype.equivOfCardEq (by simp [hcard_col])
  let A : Matrix (Fin (S * T)) (Fin N) ℤ :=
    fun r c =>
      let st := eRow r
      let ke := eCol c
      evalPoint (st.1.1 : ℤ) (fun i => (α i) ^ st.1.1)
        ((tangentDeriv (1 : ℤ) w)^[st.2.1]
          (MvPolynomial.monomial (mkExp ke.1.1 ke.2.1) (1 : ℤ)))
  let B : ℝ :=
    (1 + (D₀ : ℝ) + ∑ i : Fin n, |(w i : ℝ)| * (D i : ℝ)) ^ T *
      (S : ℝ) ^ D₀ * ∏ i : Fin n, (max 1 |(α i : ℝ)|) ^ (S * D i)
  have hB1 : 1 ≤ B := by
    dsimp only [B]
    have h1 : (1 : ℝ) ≤ (1 + (D₀ : ℝ) + ∑ i : Fin n, |(w i : ℝ)| * (D i : ℝ)) ^ T := by
      refine one_le_pow₀ ?_
      have hsum : 0 ≤ ∑ i : Fin n, |(w i : ℝ)| * (D i : ℝ) :=
        Finset.sum_nonneg (fun i _ => by positivity)
      have hD0 : (0 : ℝ) ≤ (D₀ : ℝ) := Nat.cast_nonneg D₀
      linarith
    have h2 : (1 : ℝ) ≤ (S : ℝ) ^ D₀ := by
      refine one_le_pow₀ ?_
      exact_mod_cast hS
    have h3 : (1 : ℝ) ≤ ∏ i : Fin n, (max 1 |(α i : ℝ)|) ^ (S * D i) := by
      suffices ∀ s : Finset (Fin n),
          (1 : ℝ) ≤ ∏ i ∈ s, (max 1 |(α i : ℝ)|) ^ (S * D i) from this _
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons]
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_left 1 _)) ih
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hA : ∀ r c, |(A r c : ℝ)| ≤ B := by
    intro r c
    exact abs_evalPoint_iterate_tangentDeriv_monomial_int D₀ S T
      (eCol c).1.1 (eRow r).1.1 (eRow r).2.1 D (eCol c).2.1
      (Nat.lt_succ_iff.mp (eCol c).1.2) (eCol c).2.2 (eRow r).1.2 (eRow r).2.2 w α
  obtain ⟨x, hx_ne, hx_zero, hx_bound⟩ :=
    siegel_lemma_int (Nat.mul_pos hS hT) hdim A hB1 hA
  let P : GroupPoly n ℤ :=
    ∑ c : Fin N, MvPolynomial.monomial (mkExp (eCol c).1.1 (eCol c).2.1) (x c)
  have hmkExp_inj : ∀ c₁ c₂ : Fin N,
      mkExp (eCol c₁).1.1 (eCol c₁).2.1 = mkExp (eCol c₂).1.1 (eCol c₂).2.1 → c₁ = c₂ := by
    intro c₁ c₂ h
    apply eCol.injective
    apply Prod.ext
    · ext
      have h0 := congr_arg (fun f => f none) h
      simpa [mkExp] using h0
    · ext i
      have hi := congr_arg (fun f => f (some i)) h
      simpa [mkExp] using hi
  have hcoeff : ∀ c : Fin N, P.coeff (mkExp (eCol c).1.1 (eCol c).2.1) = x c := by
    intro c
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'
      rw [ite_eq_right]
      intro h
      exact hc' (hmkExp_inj c' c h)
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  have htd_zero : ∀ t, (tangentDeriv (1 : ℤ) w)^[t] (0 : GroupPoly n ℤ) = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have htd_add : ∀ t (Q₁ Q₂ : GroupPoly n ℤ),
      (tangentDeriv (1 : ℤ) w)^[t] (Q₁ + Q₂) =
        (tangentDeriv (1 : ℤ) w)^[t] Q₁ + (tangentDeriv (1 : ℤ) w)^[t] Q₂ := by
    intro t Q₁ Q₂
    induction t with
    | zero => rfl
    | succ t ih => simp only [Function.iterate_succ_apply', ih, map_add]
  have htd_smul : ∀ t (a : ℤ) (Q : GroupPoly n ℤ),
      (tangentDeriv (1 : ℤ) w)^[t] (a • Q) = a • (tangentDeriv (1 : ℤ) w)^[t] Q := by
    intro t a Q
    induction t with
    | zero => rfl
    | succ t ih => simp only [Function.iterate_succ_apply', ih, map_zsmul]
  have htd_sum : ∀ (s : Finset (Fin N)) (f : Fin N → GroupPoly n ℤ) (t : ℕ),
      (tangentDeriv (1 : ℤ) w)^[t] (∑ i ∈ s, f i) =
        ∑ i ∈ s, (tangentDeriv (1 : ℤ) w)^[t] (f i) := by
    intro s f t
    induction s using Finset.cons_induction with
    | empty => simp [htd_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, htd_add, ih]
  have heval_sum : ∀ (s : Finset (Fin N)) (p₀ : ℤ) (β : Fin n → ℤ)
      (f : Fin N → GroupPoly n ℤ),
      evalPoint p₀ β (∑ i ∈ s, f i) = ∑ i ∈ s, evalPoint p₀ β (f i) := by
    intro s p₀ β f
    simp [evalPoint, map_sum]
  have heval_smul : ∀ (p₀ : ℤ) (β : Fin n → ℤ) (a : ℤ) (Q : GroupPoly n ℤ),
      evalPoint p₀ β (a • Q) = a * evalPoint p₀ β Q := by
    intro p₀ β a Q
    simp [evalPoint, Algebra.smul_def, map_mul]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro hP
    apply hx_ne
    funext c
    have := hcoeff c
    rw [hP, AddMonoidAlgebra.coeff_zero] at this
    exact this.symm
  · rw [MvPolynomial.degreeOf_le_iff]
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hm
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    split_ifs at hc with h
    · rw [← h]
      simpa [mkExp] using Nat.lt_succ_iff.mp (eCol c).1.2
    · exact absurd rfl hc
  · intro i
    rw [MvPolynomial.degreeOf_le_iff]
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hm
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    split_ifs at hc with h
    · rw [← h]
      have he := (eCol c).2.2
      simp only [degreeBox, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff] at he
      simp only [mkExp, Finsupp.equivFunOnFinite_symm_apply_apply, ge_iff_le]
      exact he i
    · exact absurd rfl hc
  · intro s hs t ht
    let r : Fin (S * T) := eRow.symm (⟨s, hs⟩, ⟨t, ht⟩)
    have hr : eRow r = (⟨s, hs⟩, ⟨t, ht⟩) := eRow.apply_symm_apply _
    have hP_smul : P = ∑ c : Fin N,
        x c • MvPolynomial.monomial (mkExp (eCol c).1.1 (eCol c).2.1) (1 : ℤ) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hP_smul, htd_sum, heval_sum]
    simp_rw [htd_smul, heval_smul]
    have hrow : (A.mulVec x) r = 0 := congr_fun hx_zero r
    simpa [Matrix.mulVec, dotProduct, A, hr, mul_comm] using hrow
  · intro m
    by_cases hm : ∃ c : Fin N, mkExp (eCol c).1.1 (eCol c).2.1 = m
    · obtain ⟨c, rfl⟩ := hm
      rw [hcoeff c]
      exact hx_bound c
    · have hzero : P.coeff m = 0 := by
        simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [ite_eq_right]
        intro hc
        exact hm ⟨c, hc⟩
      rw [hzero, Int.cast_zero, abs_zero]
      exact Real.rpow_nonneg (by positivity) _

/-- **Baker's Auxiliary Polynomial Construction (Number Field Case)**:
Using Siegel's lemma over a number field `K`, when `S * T < (D₀ + 1) * ∏ i, (D i + 1)`,
there exists a nonzero `P : GroupPoly n K` of degrees `≤ (D₀, D)` vanishing to order `T`
at every `s ∈ {0, …, S - 1}` along `(1, w)` with Weil height of every coefficient bounded
in terms of `S, T, D₀, D` and the archimedean sizes of `w, α`. -/
theorem exists_baker_auxPoly_numberField (K : Type*) [Field K] [NumberField K] :
    ∃ C_K : ℝ, 1 ≤ C_K ∧
      ∀ {n : ℕ} (D₀ : ℕ) (D : Fin n → ℕ) (S T : ℕ)
        (_hS : 0 < S) (_hT : 0 < T)
        (_hdim : S * T < (D₀ + 1) * ∏ i : Fin n, (D i + 1))
        (w α : Fin n → 𝓞 K) {W A : ℝ} (_hW : 0 ≤ W) (_hA : 1 ≤ A)
        (_hw : ∀ i (σ : K →+* ℂ), ‖σ ((w i : 𝓞 K) : K)‖ ≤ W)
        (_hα : ∀ i (σ : K →+* ℂ), ‖σ ((α i : 𝓞 K) : K)‖ ≤ A),
        ∃ P : GroupPoly n K,
          P ≠ 0 ∧
          P.degreeOf none ≤ D₀ ∧
          (∀ i : Fin n, P.degreeOf (some i) ≤ D i) ∧
          (∀ s < S, VanishesToOrder (1 : K) (fun i => algebraMap (𝓞 K) K (w i)) (s : K)
            (fun i => (algebraMap (𝓞 K) K (α i)) ^ s) T P) ∧
          (∀ m, weilHeight (P.coeff m) ≤
            C_K * ((((S * T : ℕ) : ℝ) /
              ((((D₀ + 1) * ∏ i : Fin n, (D i + 1)) - S * T : ℕ) : ℝ)) *
              Real.log (max 2 ((((D₀ + 1) * ∏ i : Fin n, (D i + 1) : ℕ) : ℝ) *
                ((1 + (D₀ : ℝ) + W * ∑ i : Fin n, (D i : ℝ)) ^ T *
                  (S : ℝ) ^ D₀ * A ^ (S * ∑ i : Fin n, D i)))) + 1)) := by
  obtain ⟨C_K, hCK, hsiegel⟩ := siegel_lemma_numberField (K := K)
  let C' : ℝ := 1 + Real.log C_K + Real.log C_K / Real.log 2
  have hlogCK : 0 ≤ Real.log C_K := Real.log_nonneg hCK
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC' : 1 ≤ C' := by
    dsimp only [C']
    have : 0 ≤ Real.log C_K / Real.log 2 := div_nonneg hlogCK (le_of_lt hlog2)
    linarith
  refine ⟨C', hC', ?_⟩
  intro n D₀ D S T hS hT hdim w α W A hW hA hw hα
  let N : ℕ := (D₀ + 1) * ∏ i : Fin n, (D i + 1)
  have hcard_box : (degreeBox D).card = ∏ i : Fin n, (D i + 1) := card_degreeBox D
  have hcard_col :
      Fintype.card (Fin (D₀ + 1) × {e : Fin n → ℕ // e ∈ degreeBox D}) = N := by
    simp [N, Fintype.card_prod, hcard_box]
  let eRow : Fin (S * T) ≃ Fin S × Fin T := finProdFinEquiv.symm
  let eCol : Fin N ≃ Fin (D₀ + 1) × {e : Fin n → ℕ // e ∈ degreeBox D} :=
    Fintype.equivOfCardEq (by simp [hcard_col])
  let M : Matrix (Fin (S * T)) (Fin N) (𝓞 K) :=
    fun r c =>
      let st := eRow r
      let ke := eCol c
      evalPoint (st.1.1 : 𝓞 K) (fun i => (α i) ^ st.1.1)
        ((tangentDeriv (1 : 𝓞 K) w)^[st.2.1]
          (MvPolynomial.monomial (mkExp ke.1.1 ke.2.1) (1 : 𝓞 K)))
  let B : ℝ :=
    (1 + (D₀ : ℝ) + W * ∑ i : Fin n, (D i : ℝ)) ^ T *
      (S : ℝ) ^ D₀ * A ^ (S * ∑ i : Fin n, D i)
  have hB1 : 1 ≤ B := by
    dsimp only [B]
    have h1 : (1 : ℝ) ≤ (1 + (D₀ : ℝ) + W * ∑ i : Fin n, (D i : ℝ)) ^ T := by
      refine one_le_pow₀ ?_
      have hsum : 0 ≤ W * ∑ i : Fin n, (D i : ℝ) :=
        mul_nonneg hW (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      have hD0 : (0 : ℝ) ≤ (D₀ : ℝ) := Nat.cast_nonneg D₀
      linarith
    have h2 : (1 : ℝ) ≤ (S : ℝ) ^ D₀ := by
      refine one_le_pow₀ ?_
      exact_mod_cast hS
    have h3 : (1 : ℝ) ≤ A ^ (S * ∑ i : Fin n, D i) := one_le_pow₀ hA
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hM : ∀ r c (σ : K →+* ℂ), ‖σ ((M r c : 𝓞 K) : K)‖ ≤ B := by
    intro r c σ
    apply norm_evalPoint_iterate_tangentDeriv_monomial_ringOfIntegers
    all_goals first
      | exact Nat.lt_succ_iff.mp (eCol c).1.2
      | exact (eCol c).2.2
      | exact (eRow r).1.2
      | exact (eRow r).2.2
      | exact hW
      | exact hA
      | exact hw
      | exact hα
  obtain ⟨x, hx_ne, hx_zero, hx_bound⟩ :=
    hsiegel (Nat.mul_pos hS hT) hdim M hB1 hM
  let f : 𝓞 K →+* K := algebraMap (𝓞 K) K
  let P : GroupPoly n K :=
    ∑ c : Fin N, MvPolynomial.monomial (mkExp (eCol c).1.1 (eCol c).2.1) (x c)
  have hmkExp_inj : ∀ c₁ c₂ : Fin N,
      mkExp (eCol c₁).1.1 (eCol c₁).2.1 = mkExp (eCol c₂).1.1 (eCol c₂).2.1 → c₁ = c₂ := by
    intro c₁ c₂ h
    apply eCol.injective
    apply Prod.ext
    · ext
      have h0 := congr_arg (fun g => g none) h
      simpa [mkExp] using h0
    · ext i
      have hi := congr_arg (fun g => g (some i)) h
      simpa [mkExp] using hi
  have hcoeff : ∀ c : Fin N, P.coeff (mkExp (eCol c).1.1 (eCol c).2.1) = x c := by
    intro c
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'
      rw [ite_eq_right]
      intro h
      exact hc' (hmkExp_inj c' c h)
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  have hmap_eval : ∀ (p₀ : 𝓞 K) (β : Fin n → 𝓞 K) (Q : GroupPoly n (𝓞 K)),
      f (evalPoint p₀ β Q) = evalPoint (f p₀) (fun i => f (β i)) (MvPolynomial.map f Q) := by
    intro p₀ β Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [evalPoint_C]
    | add p q hp hq =>
      simp only [evalPoint, map_add] at hp hq ⊢
      rw [hp, hq]
    | mul_X p i hp =>
      simp only [evalPoint, map_mul, MvPolynomial.map_X] at hp ⊢
      rw [hp]
      cases i <;> simp
  have hderiv_sum_O : ∀ (s : Finset (Fin n))
      (g : Fin n → Derivation (𝓞 K) (GroupPoly n (𝓞 K)) (GroupPoly n (𝓞 K)))
      (Q : GroupPoly n (𝓞 K)),
      (∑ i ∈ s, g i) Q = ∑ i ∈ s, g i Q := by
    intro s g Q
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp
  have hderiv_sum_K : ∀ (s : Finset (Fin n))
      (g : Fin n → Derivation K (GroupPoly n K) (GroupPoly n K))
      (Q : GroupPoly n K),
      (∑ i ∈ s, g i) Q = ∑ i ∈ s, g i Q := by
    intro s g Q
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp
  have hmap_td : ∀ (Q : GroupPoly n (𝓞 K)),
      MvPolynomial.map f (tangentDeriv (1 : 𝓞 K) w Q) =
        tangentDeriv (1 : K) (fun i => f (w i)) (MvPolynomial.map f Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on' with
    | monomial e a =>
      simp only [tangentDeriv, FunLike.coe_add, Pi.add_apply, MvPolynomial.map_monomial,
        addDeriv_monomial, map_one, one_smul, map_add]
      congr 1
      · split_ifs <;> simp [MvPolynomial.map_monomial]
      · rw [hderiv_sum_O, hderiv_sum_K, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [eulerDeriv_monomial, smul_eq_mul, MvPolynomial.C_mul_monomial,
          MvPolynomial.map_monomial]
    | add p q hp hq =>
      simp only [map_add, hp, hq]
  have hmap_td_iter : ∀ (t : ℕ) (Q : GroupPoly n (𝓞 K)),
      MvPolynomial.map f ((tangentDeriv (1 : 𝓞 K) w)^[t] Q) =
        (tangentDeriv (1 : K) (fun i => f (w i)))^[t] (MvPolynomial.map f Q) := by
    intro t Q
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hmap_td, ih]
  have htd_zero : ∀ t, (tangentDeriv (1 : K) (fun i => f (w i)))^[t] (0 : GroupPoly n K) = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have htd_add : ∀ t (Q₁ Q₂ : GroupPoly n K),
      (tangentDeriv (1 : K) (fun i => f (w i)))^[t] (Q₁ + Q₂) =
        (tangentDeriv (1 : K) (fun i => f (w i)))^[t] Q₁ +
          (tangentDeriv (1 : K) (fun i => f (w i)))^[t] Q₂ := by
    intro t Q₁ Q₂
    induction t with
    | zero => rfl
    | succ t ih => simp only [Function.iterate_succ_apply', ih, map_add]
  have htd_smul : ∀ t (a : K) (Q : GroupPoly n K),
      (tangentDeriv (1 : K) (fun i => f (w i)))^[t] (a • Q) =
        a • (tangentDeriv (1 : K) (fun i => f (w i)))^[t] Q := by
    intro t a Q
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Derivation.map_smul]
  have htd_sum : ∀ (s : Finset (Fin N)) (g : Fin N → GroupPoly n K) (t : ℕ),
      (tangentDeriv (1 : K) (fun i => f (w i)))^[t] (∑ i ∈ s, g i) =
        ∑ i ∈ s, (tangentDeriv (1 : K) (fun i => f (w i)))^[t] (g i) := by
    intro s g t
    induction s using Finset.cons_induction with
    | empty => simp [htd_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, htd_add, ih]
  have heval_sum : ∀ (s : Finset (Fin N)) (p₀ : K) (β : Fin n → K)
      (g : Fin N → GroupPoly n K),
      evalPoint p₀ β (∑ i ∈ s, g i) = ∑ i ∈ s, evalPoint p₀ β (g i) := by
    intro s p₀ β g
    simp [evalPoint, map_sum]
  have heval_smul : ∀ (p₀ : K) (β : Fin n → K) (a : K) (Q : GroupPoly n K),
      evalPoint p₀ β (a • Q) = a * evalPoint p₀ β Q := by
    intro p₀ β a Q
    simp [evalPoint, Algebra.smul_def, map_mul]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro hP
    apply hx_ne
    funext c
    have := hcoeff c
    rw [hP, AddMonoidAlgebra.coeff_zero] at this
    exact this.symm
  · rw [MvPolynomial.degreeOf_le_iff]
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hm
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    split_ifs at hc with h
    · rw [← h]
      simpa [mkExp] using Nat.lt_succ_iff.mp (eCol c).1.2
    · exact absurd rfl hc
  · intro i
    rw [MvPolynomial.degreeOf_le_iff]
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hm
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    split_ifs at hc with h
    · rw [← h]
      have he := (eCol c).2.2
      simp only [degreeBox, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff] at he
      simp only [mkExp, Finsupp.equivFunOnFinite_symm_apply_apply, ge_iff_le]
      exact he i
    · exact absurd rfl hc
  · intro s hs t ht
    let r : Fin (S * T) := eRow.symm (⟨s, hs⟩, ⟨t, ht⟩)
    have hr : eRow r = (⟨s, hs⟩, ⟨t, ht⟩) := eRow.apply_symm_apply _
    have hP_smul : P = ∑ c : Fin N,
        x c • MvPolynomial.monomial (mkExp (eCol c).1.1 (eCol c).2.1) (1 : K) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hP_smul, htd_sum, heval_sum]
    simp_rw [htd_smul, heval_smul]
    have hrow : ((M.map f).mulVec x) r = 0 := congr_fun hx_zero r
    have hMc : ∀ c : Fin N,
        f (M r c) = evalPoint (s : K) (fun i => f (α i) ^ s)
          ((tangentDeriv (1 : K) (fun i => f (w i)))^[t]
            (MvPolynomial.monomial (mkExp (eCol c).1.1 (eCol c).2.1) (1 : K))) := by
      intro c
      dsimp only [M]
      rw [hr, hmap_eval, hmap_td_iter, MvPolynomial.map_monomial, map_one]
      simp only [map_natCast, map_pow]
    simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, hMc, mul_comm] using hrow
  · intro m
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := lt_trans (Nat.mul_pos hS hT) hdim
      exact_mod_cast this
    have hNB_pos : 0 < (N : ℝ) * B := mul_pos hN_pos (lt_of_lt_of_le zero_lt_one hB1)
    have hratio_nonneg : 0 ≤ ((S * T : ℕ) : ℝ) / ((N - S * T : ℕ) : ℝ) := by positivity
    have hmax2 : (2 : ℝ) ≤ max 2 ((N : ℝ) * B) := le_max_left 2 _
    have hlog_max2 : Real.log 2 ≤ Real.log (max 2 ((N : ℝ) * B)) :=
      Real.log_le_log (by norm_num) hmax2
    have hlog_max2_nonneg : 0 ≤ Real.log (max 2 ((N : ℝ) * B)) :=
      le_trans (le_of_lt hlog2) hlog_max2
    by_cases hm : ∃ c : Fin N, mkExp (eCol c).1.1 (eCol c).2.1 = m
    · obtain ⟨c, rfl⟩ := hm
      rw [hcoeff c]
      have hxc := hx_bound c
      have hlog_prod :
          Real.log (C_K * (N : ℝ) * B) = Real.log C_K + Real.log ((N : ℝ) * B) := by
        rw [mul_assoc, Real.log_mul (ne_of_gt (lt_of_lt_of_le zero_lt_one hCK)) (ne_of_gt hNB_pos)]
      have hlog_NB : Real.log ((N : ℝ) * B) ≤ Real.log (max 2 ((N : ℝ) * B)) :=
        Real.log_le_log hNB_pos (le_max_right 2 _)
      have hlog_CK_bound :
          Real.log C_K ≤ (Real.log C_K / Real.log 2) * Real.log (max 2 ((N : ℝ) * B)) := by
        calc
          Real.log C_K = (Real.log C_K / Real.log 2) * Real.log 2 := by
            rw [div_mul_cancel₀ _ (ne_of_gt hlog2)]
          _ ≤ (Real.log C_K / Real.log 2) * Real.log (max 2 ((N : ℝ) * B)) := by
            gcongr
      have hlog_tot :
          Real.log (C_K * (N : ℝ) * B) ≤ C' * Real.log (max 2 ((N : ℝ) * B)) := by
        rw [hlog_prod]
        calc
          Real.log C_K + Real.log ((N : ℝ) * B)
              ≤ (Real.log C_K / Real.log 2) * Real.log (max 2 ((N : ℝ) * B)) +
                1 * Real.log (max 2 ((N : ℝ) * B)) := by linarith
          _ = (1 + Real.log C_K / Real.log 2) * Real.log (max 2 ((N : ℝ) * B)) := by ring
          _ ≤ C' * Real.log (max 2 ((N : ℝ) * B)) := by
              gcongr
              dsimp only [C']
              linarith
      have hCK_le_C' : Real.log C_K ≤ C' := by
        dsimp only [C']
        have : 0 ≤ Real.log C_K / Real.log 2 := div_nonneg hlogCK (le_of_lt hlog2)
        linarith
      calc
        weilHeight (x c)
            ≤ Real.log C_K + ((S * T : ℕ) : ℝ) / ((N - S * T : ℕ) : ℝ) *
                Real.log (C_K * (N : ℝ) * B) := hxc
        _ ≤ C' + ((S * T : ℕ) : ℝ) / ((N - S * T : ℕ) : ℝ) *
              (C' * Real.log (max 2 ((N : ℝ) * B))) := by
            gcongr
        _ = C' * (((S * T : ℕ) : ℝ) / ((N - S * T : ℕ) : ℝ) *
              Real.log (max 2 ((N : ℝ) * B)) + 1) := by ring
    · have hzero : P.coeff m = 0 := by
        simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [ite_eq_right]
        intro hc
        exact hm ⟨c, hc⟩
      rw [hzero, weilHeight_zero]
      have hC'_nonneg : 0 ≤ C' := le_trans zero_le_one hC'
      positivity

/-!
## Part II: Schwarz's Lemma, Cauchy Derivative Bounds, and Analytic Extrapolation
-/

/-- The polynomial vanishing factor `∏ a ∈ Z, (z - a) ^ T` with roots of order `T` at
every point of a finite set `Z ⊆ ℂ`. -/
def vanishingFactor (Z : Finset ℂ) (T : ℕ) (z : ℂ) : ℂ :=
  ∏ a ∈ Z, (z - a) ^ T

/-- Single-zero factorization of an entire function: if `f` is entire and `f a = 0`, then
`f z = (z - a) * g z` for an entire function `g`. -/
lemma exists_holomorphic_quotient_sub (f : ℂ → ℂ) (hf : Differentiable ℂ f) (a : ℂ)
    (ha : f a = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = (z - a) * g z := by
  refine ⟨dslope f a, ?_, fun z => ?_⟩
  · rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem,
      differentiableOn_univ]
    exact hf
  · have h := sub_smul_dslope f a z
    rw [smul_eq_mul, ha, sub_zero] at h
    exact h.symm

/-- If `f z = (z - a) * g z` for entire `g` and `f` vanishes to order `T + 1` at `a`, then
`g` vanishes to order `T` at `a`. -/
lemma iteratedDeriv_eq_zero_of_mul_sub (f g : ℂ → ℂ) (hg : Differentiable ℂ g) (a : ℂ)
    (hfg : ∀ z, f z = (z - a) * g z) (T : ℕ)
    (hvan : ∀ k < T + 1, iteratedDeriv k f a = 0) :
    ∀ k < T, iteratedDeriv k g a = 0 := by
  intro k hk
  have hf_eq : f = (fun z : ℂ => z - a) * g := funext hfg
  have h0 : iteratedDeriv (k + 1) f a = 0 := hvan (k + 1) (by omega)
  have hlin_diff : ContDiffAt ℂ (k + 1) (fun z : ℂ => z - a) a :=
    (contDiff_id.sub contDiff_const).contDiffAt
  have hg_diff : ContDiffAt ℂ (k + 1) g a := hg.contDiff.contDiffAt
  have hmul : iteratedDeriv (k + 1) f a =
      ∑ i ∈ Finset.range (k + 2),
        ((k + 1).choose i : ℂ) * iteratedDeriv i (fun z : ℂ => z - a) a *
          iteratedDeriv (k + 1 - i) g a := by
    rw [hf_eq]
    exact iteratedDeriv_mul hlin_diff hg_diff
  have hlin_deriv : ∀ i : ℕ, i ≠ 1 → iteratedDeriv i (fun z : ℂ => z - a) a = 0 := by
    intro i hi
    match i with
    | 0 => simp [iteratedDeriv_zero]
    | 1 => exact absurd rfl hi
    | m + 2 =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hd1 : deriv (fun z : ℂ => z - a) = fun _ => (1 : ℂ) := by
        funext z
        simp
      rw [hd1]
      have hd2 : deriv (fun _ : ℂ => (1 : ℂ)) = fun _ => (0 : ℂ) := by
        funext z
        simp
      rw [hd2]
      simp
  rw [Finset.sum_eq_single 1] at hmul
  · have hd1 : iteratedDeriv 1 (fun z : ℂ => z - a) a = 1 := by
      simp [iteratedDeriv_one]
    rw [hd1, Nat.choose_one_right, Nat.add_sub_cancel, h0] at hmul
    have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hprod : ((k + 1 : ℕ) : ℂ) * iteratedDeriv k g a = 0 := by
      simpa using hmul.symm
    exact (mul_eq_zero.mp hprod).resolve_left hne
  · intro i _ hi
    rw [hlin_deriv i hi, mul_zero, zero_mul]
  · intro h1
    exact absurd (Finset.mem_range.mpr (by omega)) h1

/-- Multiple-zero factorization at a single point: if `f` is entire and vanishes to order
`T` at `a`, then `f z = (z - a) ^ T * g z` for an entire function `g`. -/
lemma exists_holomorphic_quotient_sub_pow (f : ℂ → ℂ) (hf : Differentiable ℂ f) (a : ℂ)
    (T : ℕ) (hvan : ∀ k < T, iteratedDeriv k f a = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = (z - a) ^ T * g z := by
  induction T generalizing f with
  | zero =>
    exact ⟨f, hf, fun z => by simp⟩
  | succ T ih =>
    have ha : f a = 0 := by
      simpa [iteratedDeriv_zero] using hvan 0 (Nat.zero_lt_succ T)
    obtain ⟨g₁, hg₁, hfg₁⟩ := exists_holomorphic_quotient_sub f hf a ha
    have hvan₁ : ∀ k < T, iteratedDeriv k g₁ a = 0 :=
      iteratedDeriv_eq_zero_of_mul_sub f g₁ hg₁ a hfg₁ T hvan
    obtain ⟨g, hg, hgg₁⟩ := ih g₁ hg₁ hvan₁
    refine ⟨g, hg, fun z => ?_⟩
    rw [hfg₁ z, hgg₁ z]
    ring

/-- If `f z = h z * g z` for entire `h, g` with `h a ≠ 0`, and `f` vanishes to order `T`
at `a`, then `g` also vanishes to order `T` at `a`. -/
lemma iteratedDeriv_eq_zero_of_mul_ne_zero (f g h : ℂ → ℂ)
    (hh : Differentiable ℂ h) (hg : Differentiable ℂ g) (a : ℂ) (ha : h a ≠ 0)
    (hfg : ∀ z, f z = h z * g z) (T : ℕ)
    (hvan : ∀ k < T, iteratedDeriv k f a = 0) :
    ∀ k < T, iteratedDeriv k g a = 0 := by
  have hf_eq : f = h * g := funext hfg
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have h0 : iteratedDeriv k f a = 0 := hvan k hk
    rw [hf_eq, iteratedDeriv_mul hh.contDiff.contDiffAt hg.contDiff.contDiffAt] at h0
    rw [Finset.sum_eq_single 0] at h0
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
        Nat.sub_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left ha
    · intro i hi_mem hi
      rw [Finset.mem_range] at hi_mem
      have hlt : k - i < k := by omega
      rw [ih (k - i) hlt (hlt.trans hk), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hmem

/-- Global factorization of an entire function vanishing to order `T` on a finite set `Z`:
`f z = vanishingFactor Z T z * g z` for an entire function `g`. -/
lemma exists_holomorphic_quotient_finset (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (Z : Finset ℂ) (T : ℕ) (hvan : ∀ a ∈ Z, ∀ k < T, iteratedDeriv k f a = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = vanishingFactor Z T z * g z := by
  have hvf_diff : ∀ S : Finset ℂ, Differentiable ℂ (vanishingFactor S T) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      have hempty : vanishingFactor ∅ T = fun _ => (1 : ℂ) := by
        ext z
        simp [vanishingFactor]
      rw [hempty]
      exact differentiable_const (1 : ℂ)
    | insert b s hb ihs =>
      have hmul : vanishingFactor (insert b s) T =
          fun z => (z - b) ^ T * vanishingFactor s T z := by
        ext z
        simp only [vanishingFactor, Finset.prod_insert hb]
      rw [hmul]
      exact ((differentiable_id.sub (differentiable_const b)).pow T).mul ihs
  induction Z using Finset.induction with
  | empty =>
    refine ⟨f, hf, fun z => ?_⟩
    simp [vanishingFactor]
  | insert a Z' ha ih =>
    have hvan' : ∀ b ∈ Z', ∀ k < T, iteratedDeriv k f b = 0 :=
      fun b hb => hvan b (Finset.mem_insert_of_mem hb)
    obtain ⟨g₁, hg₁, hfg₁⟩ := ih hvan'
    have hvf_ne : vanishingFactor Z' T a ≠ 0 := by
      unfold vanishingFactor
      rw [Finset.prod_ne_zero_iff]
      intro b hb
      exact pow_ne_zero T (sub_ne_zero.mpr (fun h => ha (h ▸ hb)))
    have hg₁_van : ∀ k < T, iteratedDeriv k g₁ a = 0 :=
      iteratedDeriv_eq_zero_of_mul_ne_zero f g₁ (vanishingFactor Z' T)
        (hvf_diff Z') hg₁ a hvf_ne hfg₁ T (hvan a (Finset.mem_insert_self a Z'))
    obtain ⟨g₂, hg₂, hg₁g₂⟩ := exists_holomorphic_quotient_sub_pow g₁ hg₁ a T hg₁_van
    refine ⟨g₂, hg₂, fun z => ?_⟩
    rw [hfg₁ z, hg₁g₂ z]
    simp only [vanishingFactor, Finset.prod_insert ha]
    ring

end PaperLib.NumberTheory.DiophantineApproximation.LinearForms.BakerExtrapolation
