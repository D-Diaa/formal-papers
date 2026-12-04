module

public import PaperLib.Probability.Cdf.LevyDistance
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Tactic.Positivity

/-!
# Orthogonal Polynomials, Jacobi Coefficients, Uniqueness, and Sharp Bounds

This module constructs the monic orthogonal polynomial sequence and Stieltjes–Chebyshev Jacobi
coefficients `(α, ω)` of a Borel probability measure `μ` on `ℝ` having finite moments of all
orders, proves the three-term recurrence, orthogonality, finite- vs. infinite-support termination
dichotomy, uniqueness for both monic and orthonormal families, sharp compact-support bounds, and
concrete evaluations on Dirac and symmetric Bernoulli laws.

## Main declarations

* `ProbabilityTheory.measureOrthogPolyPair`, `ProbabilityTheory.measureOrthogPoly`,
  `ProbabilityTheory.orthogSqNorm`, `ProbabilityTheory.jacobiAlpha`,
  `ProbabilityTheory.jacobiOmega`, `ProbabilityTheory.measureOrthonormPoly`:
  structural Gram–Schmidt recursion generating the monic orthogonal polynomials `P_m`, squared
  `L²(μ)` norms `‖P_m‖²`, 0-indexed Jacobi coefficients `α_{m+1}` (`jacobiAlpha μ m`) and
  `ω_{m+1}` (`jacobiOmega μ m`), and orthonormal polynomials `p_m`.
* `ProbabilityTheory.monic_measureOrthogPoly`, `ProbabilityTheory.natDegree_measureOrthogPoly`,
  `ProbabilityTheory.orthogSqNorm_nonneg`, `ProbabilityTheory.orthogSqNorm_zero`,
  `ProbabilityTheory.jacobiOmega_nonneg`: degree, monicity, and nonnegativity properties.
* `ProbabilityTheory.X_mul_measureOrthogPoly_zero`,
  `ProbabilityTheory.measureOrthogPoly_add_two`,
  `ProbabilityTheory.X_mul_measureOrthogPoly_succ`,
  `ProbabilityTheory.X_mul_measureOrthonormPoly_zero`,
  `ProbabilityTheory.X_mul_measureOrthonormPoly_succ`,
  `ProbabilityTheory.X_mul_measureOrthonormPoly_of_pos`,
  `ProbabilityTheory.eval_X_mul_measureOrthonormPoly_of_mem_support`:
  three-term recurrences in monic and orthonormal forms.
* `ProbabilityTheory.integral_measureOrthogPoly_mul_lt`,
  `ProbabilityTheory.integral_measureOrthogPoly_mul_of_ne`,
  `ProbabilityTheory.orthogSqNorm_zero_mono`,
  `ProbabilityTheory.integral_measureOrthonormPoly_sq`,
  `ProbabilityTheory.integral_measureOrthonormPoly_mul_of_ne`:
  pairwise `L²(μ)` orthogonality and downward closure of vanishing norms.
* `ProbabilityTheory.one_le_ncard_support`,
  `ProbabilityTheory.orthogSqNorm_pos_of_lt_ncard_support`,
  `ProbabilityTheory.orthogSqNorm_eq_zero_of_ncard_support_le`,
  `ProbabilityTheory.eval_measureOrthogPoly_eq_zero_of_ncard_support_le`,
  `ProbabilityTheory.jacobiAlpha_eq_zero_of_ncard_support_le`,
  `ProbabilityTheory.jacobiOmega_pos_of_lt_ncard_support_sub_one`,
  `ProbabilityTheory.jacobiOmega_eq_zero_of_ncard_support_sub_one_le`,
  `ProbabilityTheory.orthogSqNorm_pos_of_infinite_support`,
  `ProbabilityTheory.jacobiOmega_pos_of_infinite_support`:
  finite- and infinite-support threshold dichotomy.
* `ProbabilityTheory.eq_measureOrthogPoly_of_recurrence`,
  `ProbabilityTheory.jacobi_unique_of_infinite_support`,
  `ProbabilityTheory.eq_measureOrthonormPoly_of_recurrence`,
  `ProbabilityTheory.jacobi_orthonorm_unique_of_infinite_support`:
  uniqueness of `(α, ω)` from monic and orthonormal three-term recurrences.
* `ProbabilityTheory.abs_jacobiAlpha_le`, `ProbabilityTheory.jacobiOmega_le_sq`,
  `ProbabilityTheory.sqrt_jacobiOmega_le`,
  `ProbabilityTheory.abs_jacobiAlpha_add_sqrt_jacobiOmega_le`,
  `ProbabilityTheory.abs_jacobiAlpha_add_jacobiOmega_le`:
  sharp coefficient bounds on `[-R, R]`.
* Concrete witnesses for `Measure.dirac a` and `ProbabilityTheory.symBernoulli`.
-/

public section

noncomputable section

open MeasureTheory Polynomial Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Gram–Schmidt orthogonal polynomial recursion and Jacobi coefficients -/

/-- Structural recursion generating consecutive pairs `(P_m, P_{m+1})` of monic orthogonal
polynomials for `μ : Measure ℝ`, with guarded division when `‖P_m‖² = 0`. -/
def measureOrthogPolyPair (μ : Measure ℝ) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, X - C (∫ x : ℝ, x ∂μ))
  | k + 1 =>
    let pair := measureOrthogPolyPair μ k
    let qPrev := pair.1
    let qCurr := pair.2
    let nPrev := ∫ x : ℝ, (qPrev.eval x) ^ 2 ∂μ
    let nCurr := ∫ x : ℝ, (qCurr.eval x) ^ 2 ∂μ
    let α := if nCurr = 0 then 0 else (∫ x : ℝ, x * (qCurr.eval x) ^ 2 ∂μ) / nCurr
    let ω := if nPrev = 0 then 0 else nCurr / nPrev
    (qCurr, (X - C α) * qCurr - C ω * qPrev)

/-- Definitional unfolding of `ProbabilityTheory.measureOrthogPolyPair`. -/
theorem measureOrthogPolyPair_def (μ : Measure ℝ) (m : ℕ) :
    measureOrthogPolyPair μ m = Nat.rec (1, X - C (∫ x : ℝ, x ∂μ)) (fun _ pair ↦
      let qPrev := pair.1
      let qCurr := pair.2
      let nPrev := ∫ x : ℝ, (qPrev.eval x) ^ 2 ∂μ
      let nCurr := ∫ x : ℝ, (qCurr.eval x) ^ 2 ∂μ
      let α := if nCurr = 0 then 0 else (∫ x : ℝ, x * (qCurr.eval x) ^ 2 ∂μ) / nCurr
      let ω := if nPrev = 0 then 0 else nCurr / nPrev
      (qCurr, (X - C α) * qCurr - C ω * qPrev)) m := by
  induction m with
  | zero => rfl
  | succ k ih => rw [measureOrthogPolyPair, ih]

/-- Base step of `ProbabilityTheory.measureOrthogPolyPair`. -/
@[simp, grind =]
theorem measureOrthogPolyPair_zero (μ : Measure ℝ) :
    measureOrthogPolyPair μ 0 = (1, X - C (∫ x : ℝ, x ∂μ)) := by
  rw [measureOrthogPolyPair]

/-- The `m`-th monic orthogonal polynomial `P_m` associated to `μ : Measure ℝ`. -/
def measureOrthogPoly (μ : Measure ℝ) (m : ℕ) : ℝ[X] :=
  (measureOrthogPolyPair μ m).1

/-- Definitional unfolding of `ProbabilityTheory.measureOrthogPoly`. -/
theorem measureOrthogPoly_def (μ : Measure ℝ) (m : ℕ) :
    measureOrthogPoly μ m = (measureOrthogPolyPair μ m).1 := by
  rw [measureOrthogPoly]

/-- The `m`-th squared `L²(μ)` norm `∫ (P_m(x))² dμ`. -/
def orthogSqNorm (μ : Measure ℝ) (m : ℕ) : ℝ :=
  ∫ x : ℝ, ((measureOrthogPoly μ m).eval x) ^ 2 ∂μ

/-- Definitional unfolding of `ProbabilityTheory.orthogSqNorm`. -/
theorem orthogSqNorm_def (μ : Measure ℝ) (m : ℕ) :
    orthogSqNorm μ m = ∫ x : ℝ, ((measureOrthogPoly μ m).eval x) ^ 2 ∂μ := by
  rw [orthogSqNorm]

/-- The 0-indexed diagonal Jacobi coefficient `α_{m+1}` of `μ : Measure ℝ`, guarded to `0` when
`orthogSqNorm μ m = 0`. -/
def jacobiAlpha (μ : Measure ℝ) (m : ℕ) : ℝ :=
  let n := orthogSqNorm μ m
  if n = 0 then 0 else (∫ x : ℝ, x * ((measureOrthogPoly μ m).eval x) ^ 2 ∂μ) / n

/-- Definitional unfolding of `ProbabilityTheory.jacobiAlpha`. -/
theorem jacobiAlpha_def (μ : Measure ℝ) (m : ℕ) :
    jacobiAlpha μ m = if orthogSqNorm μ m = 0 then 0
      else (∫ x : ℝ, x * ((measureOrthogPoly μ m).eval x) ^ 2 ∂μ) / orthogSqNorm μ m := by
  rw [jacobiAlpha]

/-- The 0-indexed off-diagonal Jacobi coefficient `ω_{m+1} = ‖P_{m+1}‖² / ‖P_m‖²` of
`μ : Measure ℝ`, guarded to `0` when `orthogSqNorm μ m = 0`. -/
def jacobiOmega (μ : Measure ℝ) (m : ℕ) : ℝ :=
  let nPrev := orthogSqNorm μ m
  if nPrev = 0 then 0 else orthogSqNorm μ (m + 1) / nPrev

/-- Definitional unfolding of `ProbabilityTheory.jacobiOmega`. -/
theorem jacobiOmega_def (μ : Measure ℝ) (m : ℕ) :
    jacobiOmega μ m = if orthogSqNorm μ m = 0 then 0
      else orthogSqNorm μ (m + 1) / orthogSqNorm μ m := by
  rw [jacobiOmega]

/-- The `m`-th normalized orthogonal polynomial `‖P_m‖⁻¹ • P_m`, guarded to `0` when
`orthogSqNorm μ m = 0`. -/
def measureOrthonormPoly (μ : Measure ℝ) (m : ℕ) : ℝ[X] :=
  C (Real.sqrt (orthogSqNorm μ m))⁻¹ * measureOrthogPoly μ m

/-- Definitional unfolding of `ProbabilityTheory.measureOrthonormPoly`. -/
theorem measureOrthonormPoly_def (μ : Measure ℝ) (m : ℕ) :
    measureOrthonormPoly μ m = C (Real.sqrt (orthogSqNorm μ m))⁻¹ * measureOrthogPoly μ m := by
  rw [measureOrthonormPoly]

private lemma measureOrthogPolyPair_snd (μ : Measure ℝ) (m : ℕ) :
    (measureOrthogPolyPair μ m).2 = measureOrthogPoly μ (m + 1) := by
  rw [measureOrthogPoly_def, measureOrthogPolyPair]

/-! ### Basic properties: monicity, degrees, nonnegativity, and three-term recurrence -/

/-- `measureOrthogPoly μ 0 = 1`. -/
@[simp, grind =]
theorem measureOrthogPoly_zero (μ : Measure ℝ) : measureOrthogPoly μ 0 = 1 := by
  rw [measureOrthogPoly_def, measureOrthogPolyPair_zero]

/-- `measureOrthogPoly μ 1 = X - C (∫ x, x ∂μ)`. -/
theorem measureOrthogPoly_one (μ : Measure ℝ) :
    measureOrthogPoly μ 1 = X - C (∫ x : ℝ, x ∂μ) := by
  rw [← measureOrthogPolyPair_snd μ 0, measureOrthogPolyPair_zero]

/-- For every measure `μ`, `orthogSqNorm μ m ≥ 0`. -/
theorem orthogSqNorm_nonneg (μ : Measure ℝ) (m : ℕ) : 0 ≤ orthogSqNorm μ m := by
  rw [orthogSqNorm_def]
  exact integral_nonneg fun x ↦ sq_nonneg _

/-- For every probability measure `μ`, `orthogSqNorm μ 0 = 1`. -/
@[simp, grind =]
theorem orthogSqNorm_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    orthogSqNorm μ 0 = 1 := by
  rw [orthogSqNorm_def]
  simp [measureOrthogPoly_zero]

/-- For every probability measure `μ`, `measureOrthonormPoly μ 0 = 1`. -/
@[simp, grind =]
theorem measureOrthonormPoly_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    measureOrthonormPoly μ 0 = 1 := by
  rw [measureOrthonormPoly_def, orthogSqNorm_zero, measureOrthogPoly_zero]
  simp

/-- For every measure `μ`, `jacobiOmega μ m ≥ 0`. -/
theorem jacobiOmega_nonneg (μ : Measure ℝ) (m : ℕ) : 0 ≤ jacobiOmega μ m := by
  rw [jacobiOmega_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (orthogSqNorm_nonneg μ (m + 1)) (orthogSqNorm_nonneg μ m)

/-- For every probability measure `μ`, `jacobiAlpha μ 0 = ∫ x, x ∂μ`. -/
theorem jacobiAlpha_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    jacobiAlpha μ 0 = ∫ x : ℝ, x ∂μ := by
  rw [jacobiAlpha_def, orthogSqNorm_zero, ite_eq_right one_ne_zero, div_one]
  simp [measureOrthogPoly_zero]

/-- Monic three-term recurrence step `P_{m+2} = (X - α_{m+2}) P_{m+1} - ω_{m+1} P_m`. -/
theorem measureOrthogPoly_add_two (μ : Measure ℝ) (m : ℕ) :
    measureOrthogPoly μ (m + 2) =
      (X - C (jacobiAlpha μ (m + 1))) * measureOrthogPoly μ (m + 1) -
        C (jacobiOmega μ m) * measureOrthogPoly μ m := by
  rw [← measureOrthogPolyPair_snd μ (m + 1), measureOrthogPolyPair]
  dsimp only
  rw [measureOrthogPolyPair_snd, ← measureOrthogPoly_def, ← orthogSqNorm_def,
    ← orthogSqNorm_def, ← jacobiAlpha_def, ← jacobiOmega_def]

/-- Monic base-step recurrence `X * P_0 = P_1 + α_1 * P_0`. -/
theorem X_mul_measureOrthogPoly_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    X * measureOrthogPoly μ 0 =
      measureOrthogPoly μ 1 + C (jacobiAlpha μ 0) * measureOrthogPoly μ 0 := by
  rw [measureOrthogPoly_zero, measureOrthogPoly_one, jacobiAlpha_zero]
  ring

/-- Monic three-term recurrence:
`X * P_{m+1} = P_{m+2} + α_{m+2} * P_{m+1} + ω_{m+1} * P_m`. -/
theorem X_mul_measureOrthogPoly_succ (μ : Measure ℝ) (m : ℕ) :
    X * measureOrthogPoly μ (m + 1) =
      measureOrthogPoly μ (m + 2) +
        C (jacobiAlpha μ (m + 1)) * measureOrthogPoly μ (m + 1) +
        C (jacobiOmega μ m) * measureOrthogPoly μ m := by
  rw [measureOrthogPoly_add_two]
  ring

private lemma monic_and_natDegree_pair (μ : Measure ℝ) (k : ℕ) :
    (measureOrthogPoly μ k).Monic ∧ (measureOrthogPoly μ k).natDegree = k ∧
      (measureOrthogPoly μ (k + 1)).Monic ∧ (measureOrthogPoly μ (k + 1)).natDegree = k + 1 := by
  induction k with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [measureOrthogPoly_zero]; exact monic_one
      · rw [measureOrthogPoly_zero]; exact natDegree_one
      · rw [measureOrthogPoly_one]; exact monic_X_sub_C _
      · rw [measureOrthogPoly_one]; exact natDegree_X_sub_C _
  | succ k ih =>
      rcases ih with ⟨_, hk_deg, hk1_mon, hk1_deg⟩
      have hL_mon : ((X - C (jacobiAlpha μ (k + 1))) * measureOrthogPoly μ (k + 1)).Monic :=
        (monic_X_sub_C _).mul hk1_mon
      have hL_deg :
          ((X - C (jacobiAlpha μ (k + 1))) * measureOrthogPoly μ (k + 1)).natDegree = k + 2 := by
        rw [(monic_X_sub_C _).natDegree_mul' hk1_mon.ne_zero, natDegree_X_sub_C, hk1_deg]; omega
      have hR_deg : (C (jacobiOmega μ k) * measureOrthogPoly μ k).natDegree < k + 2 := by
        have h1 := natDegree_mul_le (p := C (jacobiOmega μ k)) (q := measureOrthogPoly μ k)
        rw [natDegree_C, zero_add, hk_deg] at h1; omega
      refine ⟨hk1_mon, hk1_deg, ?_, ?_⟩
      · rw [measureOrthogPoly_add_two]
        refine hL_mon.sub_of_left ?_
        rw [Polynomial.degree_eq_natDegree hL_mon.ne_zero, hL_deg]
        exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hR_deg)
      · rw [measureOrthogPoly_add_two,
          natDegree_sub_eq_left_of_natDegree_lt (hL_deg.symm ▸ hR_deg), hL_deg]

/-- Every `measureOrthogPoly μ m` is a monic polynomial. -/
theorem monic_measureOrthogPoly (μ : Measure ℝ) (m : ℕ) : (measureOrthogPoly μ m).Monic :=
  (monic_and_natDegree_pair μ m).1

/-- Every `measureOrthogPoly μ m` has `natDegree = m`. -/
theorem natDegree_measureOrthogPoly (μ : Measure ℝ) (m : ℕ) :
    (measureOrthogPoly μ m).natDegree = m :=
  (monic_and_natDegree_pair μ m).2.1

/-- Every `measureOrthogPoly μ m` is nonzero. -/
theorem measureOrthogPoly_ne_zero (μ : Measure ℝ) (m : ℕ) : measureOrthogPoly μ m ≠ 0 :=
  (monic_measureOrthogPoly μ m).ne_zero

/-! ### Moment integrability, downward closure, and orthogonality -/

private lemma integrable_eval_of_forall_integrable_pow {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (P : ℝ[X]) :
    Integrable (fun x : ℝ ↦ P.eval x) μ := by
  have hsum : (fun x : ℝ ↦ P.eval x) =
      fun x : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i := by
    ext x; exact P.eval_eq_sum_range x
  rw [hsum]
  exact integrable_finsetSum _ fun i _ ↦ (hmom i).const_mul _

private lemma integrable_eval_mul {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (P Q : ℝ[X]) :
    Integrable (fun x : ℝ ↦ P.eval x * Q.eval x) μ := by
  have hfn : (fun x : ℝ ↦ P.eval x * Q.eval x) = fun x : ℝ ↦ (P * Q).eval x := by
    ext x; simp
  rw [hfn]
  exact integrable_eval_of_forall_integrable_pow hmom (P * Q)

private lemma integrable_X_mul_eval_mul {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (P Q : ℝ[X]) :
    Integrable (fun x : ℝ ↦ (x * P.eval x) * Q.eval x) μ := by
  have hfn : (fun x : ℝ ↦ (x * P.eval x) * Q.eval x) = fun x : ℝ ↦ (X * P * Q).eval x := by
    ext x; simp
  rw [hfn]
  exact integrable_eval_of_forall_integrable_pow hmom (X * P * Q)

private lemma integrable_eval_sq {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (P : ℝ[X]) :
    Integrable (fun x : ℝ ↦ (P.eval x) ^ 2) μ := by
  simpa only [sq] using integrable_eval_mul hmom P P

private lemma natDegree_sub_lt_of_monic_eq {p q : ℝ[X]} {d : ℕ} (hd : 0 < d)
    (hp : p.Monic) (hq : q.Monic) (hp_deg : p.natDegree = d) (hq_deg : q.natDegree = d) :
    (p - q).natDegree < d := by
  by_cases h0 : p - q = 0
  · simp [h0, hd]
  have hle : (p - q).natDegree ≤ d := (natDegree_sub_le p q).trans (max_le hp_deg.le hq_deg.le)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h1 : p.coeff d = 1 := by rw [← hp_deg]; exact hp.leadingCoeff
  have h2 : q.coeff d = 1 := by rw [← hq_deg]; exact hq.leadingCoeff
  exact leadingCoeff_ne_zero.mpr h0 (by rw [leadingCoeff, heq, coeff_sub, h1, h2, sub_self])

private lemma integral_sub_sub_mul_of_rec {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (A B P Q : ℝ[X]) (α ω : ℝ)
    (hrec : Q = (X - C α) * B - C ω * A) :
    ∫ x : ℝ, P.eval x * Q.eval x ∂μ =
      (∫ x : ℝ, (x * P.eval x) * B.eval x ∂μ) -
        α * (∫ x : ℝ, P.eval x * B.eval x ∂μ) -
        ω * (∫ x : ℝ, P.eval x * A.eval x ∂μ) := by
  have hsplit : (fun x : ℝ ↦ P.eval x * Q.eval x) =
      fun x : ℝ ↦ ((x * P.eval x) * B.eval x - α * (P.eval x * B.eval x)) -
        ω * (P.eval x * A.eval x) := by
    ext x; rw [hrec]; simp only [eval_sub, eval_mul, eval_X, eval_C]; ring
  have hI1 := integrable_X_mul_eval_mul hmom P B
  have hI2 := (integrable_eval_mul hmom P B).const_mul α
  have hI3 := (integrable_eval_mul hmom P A).const_mul ω
  have hsub1 : ∫ x : ℝ, ((x * P.eval x) * B.eval x - α * (P.eval x * B.eval x) -
      ω * (P.eval x * A.eval x)) ∂μ =
      (∫ x : ℝ, ((x * P.eval x) * B.eval x - α * (P.eval x * B.eval x)) ∂μ) -
        ∫ x : ℝ, ω * (P.eval x * A.eval x) ∂μ :=
    integral_sub (hI1.sub hI2) hI3
  have hsub2 : ∫ x : ℝ, ((x * P.eval x) * B.eval x - α * (P.eval x * B.eval x)) ∂μ =
      (∫ x : ℝ, (x * P.eval x) * B.eval x ∂μ) - ∫ x : ℝ, α * (P.eval x * B.eval x) ∂μ :=
    integral_sub hI1 hI2
  rw [hsplit, hsub1, hsub2, integral_const_mul, integral_const_mul]

/-- Downward closure of vanishing `L²(μ)` norms: if `orthogSqNorm μ k = 0`, then
`orthogSqNorm μ (k + 1) = 0`. -/
theorem orthogSqNorm_zero_mono {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {k : ℕ}
    (hk : orthogSqNorm μ k = 0) : orthogSqNorm μ (k + 1) = 0 := by
  cases k with
  | zero =>
      rw [orthogSqNorm_zero] at hk
      exact absurd hk one_ne_zero
  | succ n =>
      have hae_sq : ∀ᵐ x ∂μ, ((measureOrthogPoly μ (n + 1)).eval x) ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
          (integrable_eval_sq hmom _)).mp hk
      have hae : ∀ᵐ x ∂μ, (measureOrthogPoly μ (n + 1)).eval x = 0 :=
        hae_sq.mono fun _ hx ↦ sq_eq_zero_iff.mp hx
      have hα : jacobiAlpha μ (n + 1) = 0 := by rw [jacobiAlpha_def, ite_eq_left hk]
      have hω : jacobiOmega μ n = 0 := by
        rw [jacobiOmega_def, hk, zero_div]; split_ifs <;> rfl
      have hpoly : measureOrthogPoly μ (n + 2) = X * measureOrthogPoly μ (n + 1) := by
        rw [measureOrthogPoly_add_two, hα, hω, map_zero, sub_zero, zero_mul, sub_zero]
      rw [orthogSqNorm_def]
      refine integral_eq_zero_of_ae (hae.mono fun x hx ↦ ?_)
      simp [hpoly, hx]

/-- Monotonicity of vanishing `L²(μ)` norms: if `k ≤ m` and `orthogSqNorm μ k = 0`, then
`orthogSqNorm μ m = 0`. -/
theorem orthogSqNorm_eq_zero_of_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {k m : ℕ} (hkm : k ≤ m)
    (hk : orthogSqNorm μ k = 0) : orthogSqNorm μ m = 0 := by
  induction m, hkm using Nat.le_induction with
  | base => exact hk
  | succ _ _ ih => exact orthogSqNorm_zero_mono hmom ih

private lemma orthogSqNorm_pos_of_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {k m : ℕ} (hkm : k ≤ m)
    (hm : 0 < orthogSqNorm μ m) : 0 < orthogSqNorm μ k := by
  by_contra hle
  exact hm.ne' (orthogSqNorm_eq_zero_of_le hmom hkm
    (le_antisymm (not_lt.mp hle) (orthogSqNorm_nonneg μ k)))

private lemma integral_eval_mul_eq_zero_of_lt_bound {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {m : ℕ} (Q : ℝ[X])
    (hQ : ∀ j < m, ∫ x : ℝ, (measureOrthogPoly μ j).eval x * Q.eval x ∂μ = 0) :
    ∀ R : ℝ[X], (0 < m ∧ R.natDegree < m) → ∫ x : ℝ, R.eval x * Q.eval x ∂μ = 0 := by
  intro R ⟨_, hR⟩
  suffices h : ∀ d < m, ∀ S : ℝ[X], S.natDegree ≤ d →
      ∫ x : ℝ, S.eval x * Q.eval x ∂μ = 0 from
    h R.natDegree hR R le_rfl
  intro d hd
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro S hSd
      by_cases hS0 : S = 0
      · simp [hS0]
      by_cases hdeg : S.natDegree < d
      · exact ih S.natDegree hdeg (hdeg.trans hd) S le_rfl
      have hS_eq : S.natDegree = d := le_antisymm hSd (not_lt.mp hdeg)
      let c := S.leadingCoeff
      let S' := S - C c * measureOrthogPoly μ d
      have hS'_lt : S'.natDegree < d ∨ S' = 0 := by
        by_cases hS'0 : S' = 0
        · exact Or.inr hS'0
        refine Or.inl (lt_of_le_of_ne ?_ fun heq ↦ ?_)
        · refine (natDegree_sub_le _ _).trans (max_le hS_eq.le ?_)
          have h1 := natDegree_mul_le (p := C c) (q := measureOrthogPoly μ d)
          rwa [natDegree_C, zero_add, natDegree_measureOrthogPoly] at h1
        · have h1 : (measureOrthogPoly μ d).coeff d = 1 := by
            conv_lhs => arg 2; rw [← natDegree_measureOrthogPoly μ d]
            exact (monic_measureOrthogPoly μ d).leadingCoeff
          have h2 : S.coeff d = c := by dsimp only [c]; rw [← hS_eq]; rfl
          have hlc : S'.coeff d = 0 := by
            dsimp only [S']; rw [coeff_sub, coeff_C_mul, h1, h2, mul_one, sub_self]
          exact leadingCoeff_ne_zero.mpr hS'0 (by rw [leadingCoeff, heq, hlc])
      have hS'_int : ∫ x : ℝ, S'.eval x * Q.eval x ∂μ = 0 := by
        rcases hS'_lt with hlt | h0
        · exact ih S'.natDegree hlt (hlt.trans hd) S' le_rfl
        · simp [h0]
      have hsplit : (fun x : ℝ ↦ S.eval x * Q.eval x) =
          fun x : ℝ ↦ S'.eval x * Q.eval x + c * ((measureOrthogPoly μ d).eval x * Q.eval x) := by
        ext x; dsimp only [S']; simp only [eval_sub, eval_mul, eval_C]; ring
      rw [hsplit, integral_add (integrable_eval_mul hmom S' Q)
        ((integrable_eval_mul hmom (measureOrthogPoly μ d) Q).const_mul c),
        hS'_int, zero_add, integral_const_mul, hQ d hd, mul_zero]

private lemma integral_X_mul_measureOrthogPoly_mul_succ_of {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (k : ℕ)
    (h_orth : ∀ R : ℝ[X], R.natDegree < k + 1 →
      ∫ x : ℝ, R.eval x * (measureOrthogPoly μ (k + 1)).eval x ∂μ = 0) :
    ∫ x : ℝ, (x * (measureOrthogPoly μ k).eval x) *
      (measureOrthogPoly μ (k + 1)).eval x ∂μ = orthogSqNorm μ (k + 1) := by
  have hdiff_deg : (X * measureOrthogPoly μ k - measureOrthogPoly μ (k + 1)).natDegree < k + 1 :=
    natDegree_sub_lt_of_monic_eq (Nat.succ_pos k)
      (monic_X.mul (monic_measureOrthogPoly μ k)) (monic_measureOrthogPoly μ (k + 1))
      (by rw [monic_X.natDegree_mul' (measureOrthogPoly_ne_zero μ k), natDegree_X,
            natDegree_measureOrthogPoly, add_comm])
      (natDegree_measureOrthogPoly μ (k + 1))
  have hdiff_int := h_orth (X * measureOrthogPoly μ k - measureOrthogPoly μ (k + 1)) hdiff_deg
  have hexp : (fun x : ℝ ↦
      (X * measureOrthogPoly μ k - measureOrthogPoly μ (k + 1)).eval x *
        (measureOrthogPoly μ (k + 1)).eval x) =
      fun x : ℝ ↦ (x * (measureOrthogPoly μ k).eval x) *
        (measureOrthogPoly μ (k + 1)).eval x -
        ((measureOrthogPoly μ (k + 1)).eval x) ^ 2 := by
    ext x; simp only [eval_sub, eval_mul, eval_X]; ring
  have hi1 := integrable_X_mul_eval_mul hmom (measureOrthogPoly μ k) (measureOrthogPoly μ (k + 1))
  have hi2 := integrable_eval_sq hmom (measureOrthogPoly μ (k + 1))
  have hsub : ∫ x : ℝ, ((x * (measureOrthogPoly μ k).eval x) *
      (measureOrthogPoly μ (k + 1)).eval x - ((measureOrthogPoly μ (k + 1)).eval x) ^ 2) ∂μ =
      (∫ x : ℝ, (x * (measureOrthogPoly μ k).eval x) *
        (measureOrthogPoly μ (k + 1)).eval x ∂μ) - orthogSqNorm μ (k + 1) := by
    rw [integral_sub hi1 hi2, ← orthogSqNorm_def]
  rw [hexp, hsub] at hdiff_int
  linarith

private lemma integral_measureOrthogPoly_mul_aux {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) :
    ∀ m : ℕ, ∀ j < m,
      ∫ x : ℝ, (measureOrthogPoly μ j).eval x * (measureOrthogPoly μ m).eval x ∂μ = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro j hj
      rcases m with _ | _ | k
      · omega
      · have hj0 : j = 0 := by omega
        subst hj0
        have hint_x : Integrable (fun x : ℝ ↦ x) μ := by simpa using hmom 1
        have hfn : (fun x : ℝ ↦
            (measureOrthogPoly μ 0).eval x * (measureOrthogPoly μ 1).eval x) =
            fun x : ℝ ↦ x - ∫ t : ℝ, t ∂μ := by
          ext x; simp [measureOrthogPoly_zero, measureOrthogPoly_one]
        rw [hfn, integral_sub hint_x (integrable_const _), integral_const, probReal_univ,
          one_smul, sub_self]
      · by_cases hn : orthogSqNorm μ (k + 1) = 0
        · have hn2 : orthogSqNorm μ (k + 2) = 0 := orthogSqNorm_zero_mono hmom hn
          have hae : ∀ᵐ x ∂μ, (measureOrthogPoly μ (k + 2)).eval x = 0 :=
            ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
              (integrable_eval_sq hmom _)).mp hn2).mono fun _ hx ↦ sq_eq_zero_iff.mp hx
          exact integral_eq_zero_of_ae (hae.mono fun x hx ↦ by simp [hx])
        · have hn_pos : 0 < orthogSqNorm μ (k + 1) :=
            lt_of_le_of_ne (orthogSqNorm_nonneg μ (k + 1)) (Ne.symm hn)
          have hk_pos : 0 < orthogSqNorm μ k := orthogSqNorm_pos_of_le hmom (Nat.le_succ k) hn_pos
          rw [integral_sub_sub_mul_of_rec hmom _ _ _ _ _ _ (measureOrthogPoly_add_two μ k)]
          have hlt_k1 : ∀ R : ℝ[X], R.natDegree < k + 1 →
              ∫ x : ℝ, R.eval x * (measureOrthogPoly μ (k + 1)).eval x ∂μ = 0 :=
            fun R hR ↦ integral_eval_mul_eq_zero_of_lt_bound hmom (measureOrthogPoly μ (k + 1))
              (ih (k + 1) (by omega)) R ⟨Nat.succ_pos k, hR⟩
          have hjk1 : j ≤ k + 1 := by omega
          rcases eq_or_lt_of_le hjk1 with rfl | hlt1
          · have hα_eq : jacobiAlpha μ (k + 1) * orthogSqNorm μ (k + 1) =
                ∫ x : ℝ, x * ((measureOrthogPoly μ (k + 1)).eval x) ^ 2 ∂μ := by
              rw [jacobiAlpha_def, ite_eq_right hn_pos.ne', div_mul_cancel₀ _ hn_pos.ne']
            have hmid : ∫ x : ℝ,
                (measureOrthogPoly μ (k + 1)).eval x * (measureOrthogPoly μ (k + 1)).eval x ∂μ =
                orthogSqNorm μ (k + 1) := by simp only [orthogSqNorm_def, sq]
            have hlast : ∫ x : ℝ,
                (measureOrthogPoly μ (k + 1)).eval x * (measureOrthogPoly μ k).eval x ∂μ = 0 := by
              simpa only [mul_comm] using ih (k + 1) (by omega) k (Nat.lt_succ_self k)
            have hfirst : ∫ x : ℝ,
                (x * (measureOrthogPoly μ (k + 1)).eval x) *
                  (measureOrthogPoly μ (k + 1)).eval x ∂μ =
                ∫ x : ℝ, x * ((measureOrthogPoly μ (k + 1)).eval x) ^ 2 ∂μ := by
              congr 1; ext x; ring
            rw [hfirst, hmid, hα_eq, hlast, mul_zero, sub_self, zero_sub, neg_zero]
          · have hjk : j ≤ k := by omega
            rcases eq_or_lt_of_le hjk with hjk_eq | hlt0
            · subst j
              have hfirst := integral_X_mul_measureOrthogPoly_mul_succ_of hmom k hlt_k1
              have hmid : ∫ x : ℝ,
                  (measureOrthogPoly μ k).eval x * (measureOrthogPoly μ (k + 1)).eval x ∂μ = 0 :=
                ih (k + 1) (by omega) k (Nat.lt_succ_self k)
              have hlast : ∫ x : ℝ,
                  (measureOrthogPoly μ k).eval x * (measureOrthogPoly μ k).eval x ∂μ =
                  orthogSqNorm μ k := by simp only [orthogSqNorm_def, sq]
              have hω_eq : jacobiOmega μ k * orthogSqNorm μ k = orthogSqNorm μ (k + 1) := by
                rw [jacobiOmega_def, ite_eq_right hk_pos.ne', div_mul_cancel₀ _ hk_pos.ne']
              rw [hfirst, hmid, mul_zero, sub_zero, hlast, hω_eq, sub_self]
            · have hX_deg : (X * measureOrthogPoly μ j).natDegree < k + 1 := by
                rw [monic_X.natDegree_mul' (measureOrthogPoly_ne_zero μ j), natDegree_X,
                  natDegree_measureOrthogPoly]
                omega
              have hfirst : ∫ x : ℝ,
                  (x * (measureOrthogPoly μ j).eval x) *
                    (measureOrthogPoly μ (k + 1)).eval x ∂μ = 0 := by
                simpa only [eval_mul, eval_X] using hlt_k1 (X * measureOrthogPoly μ j) hX_deg
              have hmid := ih (k + 1) (by omega) j hlt1
              have hlast := ih k (by omega) j hlt0
              rw [hfirst, hmid, hlast, mul_zero, mul_zero, sub_zero, sub_zero]

/-- **Orthogonality (`j < m`)**: `∫ P_j(x) * P_m(x) dμ = 0` whenever `j < m`. -/
theorem integral_measureOrthogPoly_mul_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {j m : ℕ} (hjm : j < m) :
    ∫ x : ℝ, (measureOrthogPoly μ j).eval x * (measureOrthogPoly μ m).eval x ∂μ = 0 :=
  integral_measureOrthogPoly_mul_aux hmom m j hjm

/-- **Orthogonality (`i ≠ j`)**: `∫ P_i(x) * P_j(x) dμ = 0` whenever `i ≠ j`. -/
theorem integral_measureOrthogPoly_mul_of_ne {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {i j : ℕ} (hij : i ≠ j) :
    ∫ x : ℝ, (measureOrthogPoly μ i).eval x * (measureOrthogPoly μ j).eval x ∂μ = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact integral_measureOrthogPoly_mul_lt hmom h
  · simpa only [mul_comm] using integral_measureOrthogPoly_mul_lt hmom h

/-- Every polynomial of degree strictly less than `m` (`0 < m`) is orthogonal to `P_m`. -/
theorem integral_eval_mul_measureOrthogPoly_of_natDegree_lt {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    {m : ℕ} (hm : 0 < m) {R : ℝ[X]} (hR : R.natDegree < m) :
    ∫ x : ℝ, R.eval x * (measureOrthogPoly μ m).eval x ∂μ = 0 :=
  integral_eval_mul_eq_zero_of_lt_bound hmom (measureOrthogPoly μ m)
    (fun _ hj ↦ integral_measureOrthogPoly_mul_lt hmom hj) R ⟨hm, hR⟩

private lemma integral_X_mul_measureOrthogPoly_mul_succ {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (k : ℕ) :
    ∫ x : ℝ, (x * (measureOrthogPoly μ k).eval x) *
      (measureOrthogPoly μ (k + 1)).eval x ∂μ = orthogSqNorm μ (k + 1) :=
  integral_X_mul_measureOrthogPoly_mul_succ_of hmom k fun _ hR ↦
    integral_eval_mul_measureOrthogPoly_of_natDegree_lt hmom (Nat.succ_pos k) hR

/-- Normalization of `measureOrthonormPoly μ m` whenever `0 < orthogSqNorm μ m`. -/
theorem integral_measureOrthonormPoly_sq {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {m : ℕ} (hm : 0 < orthogSqNorm μ m) :
    ∫ x : ℝ, ((measureOrthonormPoly μ m).eval x) ^ 2 ∂μ = 1 := by
  have hfn : (fun x : ℝ ↦ ((measureOrthonormPoly μ m).eval x) ^ 2) =
      fun x : ℝ ↦ (orthogSqNorm μ m)⁻¹ * ((measureOrthogPoly μ m).eval x) ^ 2 := by
    ext x
    rw [measureOrthonormPoly_def, eval_mul, eval_C, mul_pow, inv_pow,
      Real.sq_sqrt (orthogSqNorm_nonneg μ m)]
  have hint := integrable_eval_sq hmom (measureOrthogPoly μ m)
  rw [hfn, integral_const_mul, ← orthogSqNorm_def, inv_mul_cancel₀ hm.ne']

/-- Pairwise orthogonality of the orthonormal polynomials `measureOrthonormPoly`. -/
theorem integral_measureOrthonormPoly_mul_of_ne {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {i j : ℕ} (hij : i ≠ j) :
    ∫ x : ℝ, (measureOrthonormPoly μ i).eval x * (measureOrthonormPoly μ j).eval x ∂μ = 0 := by
  have hfn : (fun x : ℝ ↦ (measureOrthonormPoly μ i).eval x * (measureOrthonormPoly μ j).eval x) =
      fun x : ℝ ↦
        ((Real.sqrt (orthogSqNorm μ i))⁻¹ * (Real.sqrt (orthogSqNorm μ j))⁻¹) *
          ((measureOrthogPoly μ i).eval x * (measureOrthogPoly μ j).eval x) := by
    ext x
    rw [measureOrthonormPoly_def, measureOrthonormPoly_def, eval_mul, eval_C, eval_mul, eval_C]
    ring
  rw [hfn, integral_const_mul, integral_measureOrthogPoly_mul_of_ne hmom hij, mul_zero]

private lemma inv_sqrt_mul_jacobiOmega {μ : Measure ℝ} (m : ℕ)
    (hm0 : 0 < orthogSqNorm μ m) (hm1 : 0 < orthogSqNorm μ (m + 1)) :
    (Real.sqrt (orthogSqNorm μ (m + 1)))⁻¹ * jacobiOmega μ m =
      Real.sqrt (jacobiOmega μ m) * (Real.sqrt (orthogSqNorm μ m))⁻¹ := by
  have hs0 : Real.sqrt (orthogSqNorm μ m) ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
  have hs1 : Real.sqrt (orthogSqNorm μ (m + 1)) ≠ 0 := (Real.sqrt_pos.mpr hm1).ne'
  have hω0 : Real.sqrt (jacobiOmega μ m) =
      Real.sqrt (orthogSqNorm μ (m + 1)) / Real.sqrt (orthogSqNorm μ m) := by
    rw [jacobiOmega_def, ite_eq_right hm0.ne', Real.sqrt_div hm1.le]
  have hsq1 : Real.sqrt (orthogSqNorm μ (m + 1)) ^ 2 = orthogSqNorm μ (m + 1) :=
    Real.sq_sqrt hm1.le
  have hsq0 : Real.sqrt (orthogSqNorm μ m) ^ 2 = orthogSqNorm μ m := Real.sq_sqrt hm0.le
  calc (Real.sqrt (orthogSqNorm μ (m + 1)))⁻¹ * jacobiOmega μ m
      = (Real.sqrt (orthogSqNorm μ (m + 1)))⁻¹ *
          ((Real.sqrt (orthogSqNorm μ (m + 1)) ^ 2) / (Real.sqrt (orthogSqNorm μ m) ^ 2)) := by
          rw [jacobiOmega_def, ite_eq_right hm0.ne', hsq1, hsq0]
    _ = (Real.sqrt (orthogSqNorm μ (m + 1)) / Real.sqrt (orthogSqNorm μ m)) *
          (Real.sqrt (orthogSqNorm μ m))⁻¹ := by field_simp [hs0, hs1]
    _ = Real.sqrt (jacobiOmega μ m) * (Real.sqrt (orthogSqNorm μ m))⁻¹ := by rw [hω0]

/-- Orthonormal base-step recurrence `X * p_0 = √ω_1 * p_1 + α_1 * p_0` when `‖P_1‖² > 0`. -/
theorem X_mul_measureOrthonormPoly_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : 0 < orthogSqNorm μ 1) :
    X * measureOrthonormPoly μ 0 =
      C (Real.sqrt (jacobiOmega μ 0)) * measureOrthonormPoly μ 1 +
        C (jacobiAlpha μ 0) * measureOrthonormPoly μ 0 := by
  have hs1 : Real.sqrt (orthogSqNorm μ 1) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hω0 : jacobiOmega μ 0 = orthogSqNorm μ 1 := by
    rw [jacobiOmega_def, orthogSqNorm_zero, ite_eq_right one_ne_zero, div_one]
  have h0 := X_mul_measureOrthogPoly_zero μ
  simp only [measureOrthogPoly_zero, mul_one] at h0
  rw [measureOrthonormPoly_zero, mul_one, mul_one, hω0, measureOrthonormPoly_def, ← mul_assoc,
    ← C.map_mul, mul_inv_cancel₀ hs1, C_1, one_mul, ← h0]

/-- Orthonormal three-term recurrence at index `m + 1` when `0 < orthogSqNorm μ (m + 2)`. -/
theorem X_mul_measureOrthonormPoly_succ {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (m : ℕ)
    (hm2 : 0 < orthogSqNorm μ (m + 2)) :
    X * measureOrthonormPoly μ (m + 1) =
      C (Real.sqrt (jacobiOmega μ (m + 1))) * measureOrthonormPoly μ (m + 2) +
        C (jacobiAlpha μ (m + 1)) * measureOrthonormPoly μ (m + 1) +
        C (Real.sqrt (jacobiOmega μ m)) * measureOrthonormPoly μ m := by
  have hm1 : 0 < orthogSqNorm μ (m + 1) := orthogSqNorm_pos_of_le hmom (Nat.le_succ _) hm2
  have hm0 : 0 < orthogSqNorm μ m := orthogSqNorm_pos_of_le hmom (Nat.le_succ _) hm1
  have hs1 : Real.sqrt (orthogSqNorm μ (m + 1)) ≠ 0 := (Real.sqrt_pos.mpr hm1).ne'
  have hs2 : Real.sqrt (orthogSqNorm μ (m + 2)) ≠ 0 := (Real.sqrt_pos.mpr hm2).ne'
  have hω1 : Real.sqrt (jacobiOmega μ (m + 1)) =
      Real.sqrt (orthogSqNorm μ (m + 2)) / Real.sqrt (orthogSqNorm μ (m + 1)) := by
    rw [jacobiOmega_def, ite_eq_right hm1.ne', Real.sqrt_div hm2.le]
  have hrec := congrArg (C (Real.sqrt (orthogSqNorm μ (m + 1)))⁻¹ * ·)
    (X_mul_measureOrthogPoly_succ μ m)
  rw [mul_left_comm, ← measureOrthonormPoly_def] at hrec
  rw [hrec, measureOrthonormPoly_def, measureOrthonormPoly_def, measureOrthonormPoly_def, hω1]
  have hc1 : (Real.sqrt (orthogSqNorm μ (m + 1)))⁻¹ =
      (Real.sqrt (orthogSqNorm μ (m + 2)) / Real.sqrt (orthogSqNorm μ (m + 1))) *
        (Real.sqrt (orthogSqNorm μ (m + 2)))⁻¹ := by
    field_simp [hs1, hs2]
  have hc0 := inv_sqrt_mul_jacobiOmega m hm0 hm1
  simp only [mul_add, ← mul_assoc, ← C.map_mul]
  have ha : (Real.sqrt (orthogSqNorm μ (m + 1)))⁻¹ * jacobiAlpha μ (m + 1) =
      jacobiAlpha μ (m + 1) * (Real.sqrt (orthogSqNorm μ (m + 1)))⁻¹ := mul_comm _ _
  rw [ha, hc0]
  congr 1; congr 1; rw [hc1]

/-- Orthonormal three-term recurrence for `1 ≤ m` whenever `0 < orthogSqNorm μ (m + 1)`. -/
theorem X_mul_measureOrthonormPoly_of_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {m : ℕ} (hm : 1 ≤ m)
    (hm1 : 0 < orthogSqNorm μ (m + 1)) :
    X * measureOrthonormPoly μ m =
      C (Real.sqrt (jacobiOmega μ m)) * measureOrthonormPoly μ (m + 1) +
        C (jacobiAlpha μ m) * measureOrthonormPoly μ m +
        C (Real.sqrt (jacobiOmega μ (m - 1))) * measureOrthonormPoly μ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa using X_mul_measureOrthonormPoly_succ hmom k hm1

/-! ### Finite- vs. infinite-support threshold dichotomy -/

/-- For a finite-moment finite measure, `orthogSqNorm μ m = 0` iff `P_m` vanishes identically
on `μ.support`. -/
theorem orthogSqNorm_eq_zero_iff_eval_support {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (m : ℕ) :
    orthogSqNorm μ m = 0 ↔ ∀ x ∈ μ.support, (measureOrthogPoly μ m).eval x = 0 := by
  constructor
  · intro hm0 x hx
    have hae : ∀ᵐ y ∂μ, ((measureOrthogPoly μ m).eval y) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (integrable_eval_sq hmom _)).mp hm0
    have hnull : μ {y : ℝ | (measureOrthogPoly μ m).eval y ≠ 0} = 0 := by
      rw [ae_iff] at hae; convert hae using 2; ext y; simp
    have hcont : Continuous (fun y : ℝ ↦ (measureOrthogPoly μ m).eval y) := by
      simp only [eval_eq_sum_range]; fun_prop
    have hopen : IsOpen {y : ℝ | (measureOrthogPoly μ m).eval y ≠ 0} :=
      (isClosed_eq hcont continuous_const).isOpen_compl
    by_contra hne
    exact Measure.subset_compl_support_of_isOpen hopen hnull hne hx
  · intro hzero
    rw [orthogSqNorm_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    simp [hzero x hx]

/-- Every probability measure with finite support satisfies `1 ≤ μ.support.ncard`. -/
theorem one_le_ncard_support (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hfin : μ.support.Finite) : 1 ≤ μ.support.ncard :=
  Set.ncard_pos hfin |>.mpr (Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ))

/-- Below the support cardinality `m₀ = μ.support.ncard`, every `orthogSqNorm μ m` is strictly
positive. -/
theorem orthogSqNorm_pos_of_lt_ncard_support {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hfin : μ.support.Finite)
    {m : ℕ} (hm : m < μ.support.ncard) : 0 < orthogSqNorm μ m := by
  refine lt_of_le_of_ne (orthogSqNorm_nonneg μ m) ?_
  intro h0
  have hvan := (orthogSqNorm_eq_zero_iff_eval_support hmom m).mp h0.symm
  have hsub : hfin.toFinset ⊆ (measureOrthogPoly μ m).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots (measureOrthogPoly_ne_zero μ m), IsRoot]
    exact hvan x (hfin.mem_toFinset.mp hx)
  have hcard : μ.support.ncard ≤ m := by
    calc μ.support.ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ hfin
      _ ≤ (measureOrthogPoly μ m).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (measureOrthogPoly μ m).roots.card := Multiset.toFinset_card_le _
      _ ≤ (measureOrthogPoly μ m).natDegree := card_roots' _
      _ = m := natDegree_measureOrthogPoly μ m
  omega

/-- At and above `m₀ = μ.support.ncard`, `orthogSqNorm μ m = 0`. -/
theorem orthogSqNorm_eq_zero_of_ncard_support_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hfin : μ.support.Finite)
    {m : ℕ} (hm : μ.support.ncard ≤ m) : orthogSqNorm μ m = 0 := by
  refine orthogSqNorm_eq_zero_of_le hmom hm ?_
  set m₀ := μ.support.ncard
  have hm₀ : 0 < m₀ := one_le_ncard_support μ hfin
  let M : ℝ[X] := ∏ a ∈ hfin.toFinset, (X - C a)
  have hM_mon : M.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hM_deg : M.natDegree = m₀ := by
    dsimp only [M, m₀]
    rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _),
      Set.ncard_eq_toFinset_card _ hfin]
    simp
  let R : ℝ[X] := M - measureOrthogPoly μ m₀
  have hR_deg : R.natDegree < m₀ :=
    natDegree_sub_lt_of_monic_eq hm₀ hM_mon (monic_measureOrthogPoly μ m₀)
      hM_deg (natDegree_measureOrthogPoly μ m₀)
  have hR_int := integral_eval_mul_measureOrthogPoly_of_natDegree_lt hmom hm₀ hR_deg
  have hM_int : ∫ x : ℝ, M.eval x * (measureOrthogPoly μ m₀).eval x ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    have hxM : M.eval x = 0 := by
      dsimp only [M]; rw [eval_prod]
      exact Finset.prod_eq_zero (hfin.mem_toFinset.mpr hx) (by simp)
    simp [hxM]
  have hsq_eq : (fun x : ℝ ↦ ((measureOrthogPoly μ m₀).eval x) ^ 2) =
      fun x : ℝ ↦ M.eval x * (measureOrthogPoly μ m₀).eval x -
        R.eval x * (measureOrthogPoly μ m₀).eval x := by
    ext x; dsimp only [R]; simp only [eval_sub]; ring
  rw [orthogSqNorm_def, hsq_eq, integral_sub
    (integrable_eval_mul hmom M (measureOrthogPoly μ m₀))
    (integrable_eval_mul hmom R (measureOrthogPoly μ m₀)), hM_int, hR_int, sub_zero]

/-- For `m ≥ μ.support.ncard`, `P_m` vanishes identically on `μ.support`. -/
theorem eval_measureOrthogPoly_eq_zero_of_ncard_support_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hfin : μ.support.Finite) {m : ℕ} (hm : μ.support.ncard ≤ m) :
    ∀ x ∈ μ.support, (measureOrthogPoly μ m).eval x = 0 :=
  (orthogSqNorm_eq_zero_iff_eval_support hmom m).mp
    (orthogSqNorm_eq_zero_of_ncard_support_le hmom hfin hm)

/-- Orthonormal three-term evaluation on `μ.support` whenever `0 < orthogSqNorm μ (m + 1)`, even at
the finite-support boundary `orthogSqNorm μ (m + 2) = 0`. -/
theorem eval_X_mul_measureOrthonormPoly_of_mem_support {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (m : ℕ)
    (hm1 : 0 < orthogSqNorm μ (m + 1)) {x : ℝ} (hx : x ∈ μ.support) :
    (X * measureOrthonormPoly μ (m + 1)).eval x =
      (C (Real.sqrt (jacobiOmega μ (m + 1))) * measureOrthonormPoly μ (m + 2) +
        C (jacobiAlpha μ (m + 1)) * measureOrthonormPoly μ (m + 1) +
        C (Real.sqrt (jacobiOmega μ m)) * measureOrthonormPoly μ m).eval x := by
  by_cases hm2 : 0 < orthogSqNorm μ (m + 2)
  · rw [X_mul_measureOrthonormPoly_succ hmom m hm2]
  have hn2 : orthogSqNorm μ (m + 2) = 0 :=
    le_antisymm (not_lt.mp hm2) (orthogSqNorm_nonneg μ (m + 2))
  have hm0 : 0 < orthogSqNorm μ m := orthogSqNorm_pos_of_le hmom (Nat.le_succ _) hm1
  have hP2 : (measureOrthogPoly μ (m + 2)).eval x = 0 :=
    (orthogSqNorm_eq_zero_iff_eval_support hmom (m + 2)).mp hn2 x hx
  have hq2 : (measureOrthonormPoly μ (m + 2)).eval x = 0 := by
    rw [measureOrthonormPoly_def, eval_mul, hP2, mul_zero]
  have hrec := congrArg (eval x) (X_mul_measureOrthogPoly_succ μ m)
  simp only [eval_mul, eval_add, eval_C, eval_X, hP2, zero_add] at hrec
  rw [eval_mul, eval_add, eval_add, eval_mul, eval_mul, eval_mul, eval_C, eval_C, eval_C,
    hq2, mul_zero, zero_add]
  simp only [measureOrthonormPoly_def, eval_mul, eval_C, eval_X]
  rw [← mul_assoc x, mul_comm x, mul_assoc _ x, hrec, mul_add, ← mul_assoc, ← mul_assoc,
    inv_sqrt_mul_jacobiOmega m hm0 hm1]
  ring

/-- For `m ≥ μ.support.ncard`, `jacobiAlpha μ m = 0`. -/
theorem jacobiAlpha_eq_zero_of_ncard_support_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hfin : μ.support.Finite)
    {m : ℕ} (hm : μ.support.ncard ≤ m) : jacobiAlpha μ m = 0 := by
  rw [jacobiAlpha_def, ite_eq_left (orthogSqNorm_eq_zero_of_ncard_support_le hmom hfin hm)]

/-- For `m < μ.support.ncard - 1`, `jacobiOmega μ m > 0`. -/
theorem jacobiOmega_pos_of_lt_ncard_support_sub_one {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hfin : μ.support.Finite)
    {m : ℕ} (hm : m < μ.support.ncard - 1) : 0 < jacobiOmega μ m := by
  have hm0 := orthogSqNorm_pos_of_lt_ncard_support hmom hfin (m := m) (by omega)
  have hm1 := orthogSqNorm_pos_of_lt_ncard_support hmom hfin (m := m + 1) (by omega)
  rw [jacobiOmega_def, ite_eq_right hm0.ne']
  exact div_pos hm1 hm0

/-- For `m ≥ μ.support.ncard - 1`, `jacobiOmega μ m = 0`. -/
theorem jacobiOmega_eq_zero_of_ncard_support_sub_one_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hfin : μ.support.Finite)
    {m : ℕ} (hm : μ.support.ncard - 1 ≤ m) : jacobiOmega μ m = 0 := by
  have h1 := one_le_ncard_support μ hfin
  have hm1 := orthogSqNorm_eq_zero_of_ncard_support_le hmom hfin (m := m + 1) (by omega)
  rw [jacobiOmega_def, hm1, zero_div]; split_ifs <;> rfl

/-- When `μ.support` is infinite, every `orthogSqNorm μ m` is strictly positive. -/
theorem orthogSqNorm_pos_of_infinite_support {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hinf : μ.support.Infinite)
    (m : ℕ) : 0 < orthogSqNorm μ m := by
  refine lt_of_le_of_ne (orthogSqNorm_nonneg μ m) ?_
  intro h0
  have hvan := (orthogSqNorm_eq_zero_iff_eval_support hmom m).mp h0.symm
  have hsub : μ.support ⊆ ((measureOrthogPoly μ m).roots.toFinset : Set ℝ) := fun x hx ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (measureOrthogPoly_ne_zero μ m), IsRoot]
    exact hvan x hx
  exact hinf ((measureOrthogPoly μ m).roots.toFinset.finite_toSet.subset hsub)

/-- When `μ.support` is infinite, every Jacobi coefficient `jacobiOmega μ m` is strictly
positive. -/
theorem jacobiOmega_pos_of_infinite_support {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hinf : μ.support.Infinite)
    (m : ℕ) : 0 < jacobiOmega μ m := by
  have hm0 := orthogSqNorm_pos_of_infinite_support hmom hinf m
  have hm1 := orthogSqNorm_pos_of_infinite_support hmom hinf (m + 1)
  rw [jacobiOmega_def, ite_eq_right hm0.ne']
  exact div_pos hm1 hm0

/-! ### Uniqueness of `(α, ω)` from monic and orthonormal recurrences -/

private lemma eq_measureOrthogPoly_of_recurrence_bounded {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    {N : ℕ} {P : ℕ → ℝ[X]} {α ω : ℕ → ℝ}
    (hP0 : P 0 = 1) (hP1 : P 1 = X - C (α 0))
    (hrec : ∀ m < N, X * P (m + 1) = P (m + 2) + C (α (m + 1)) * P (m + 1) + C (ω m) * P m)
    (horth : ∀ i j : ℕ, i < j → j ≤ N + 1 → ∫ x : ℝ, (P i).eval x * (P j).eval x ∂μ = 0) :
    (∀ m ≤ N, 0 < orthogSqNorm μ m →
      P m = measureOrthogPoly μ m ∧ P (m + 1) = measureOrthogPoly μ (m + 1) ∧
        α m = jacobiAlpha μ m) ∧
    (∀ m < N, 0 < orthogSqNorm μ m → ω m = jacobiOmega μ m) := by
  have hbase : P 0 = measureOrthogPoly μ 0 ∧ P 1 = measureOrthogPoly μ 1 ∧
      α 0 = jacobiAlpha μ 0 := by
    have h01 := horth 0 1 Nat.zero_lt_one (Nat.le_add_left 1 N)
    simp only [hP0, eval_one, one_mul, hP1, eval_sub, eval_X, eval_C] at h01
    have hint_x : Integrable (fun x : ℝ ↦ x) μ := by simpa using hmom 1
    rw [integral_sub hint_x (integrable_const _), integral_const, probReal_univ, one_smul] at h01
    have hα0 : α 0 = jacobiAlpha μ 0 := by rw [jacobiAlpha_zero]; linarith
    refine ⟨by rw [hP0, measureOrthogPoly_zero],
      by rw [hP1, hα0, jacobiAlpha_zero, measureOrthogPoly_one], hα0⟩
  have hstep : ∀ k < N, 0 < orthogSqNorm μ (k + 1) →
      P k = measureOrthogPoly μ k → P (k + 1) = measureOrthogPoly μ (k + 1) →
      ω k = jacobiOmega μ k ∧ α (k + 1) = jacobiAlpha μ (k + 1) ∧
        P (k + 2) = measureOrthogPoly μ (k + 2) := by
    intro k hkN hk1 hPk hPk1
    have hk0 := orthogSqNorm_pos_of_le hmom (Nat.le_succ k) hk1
    have hP2_eq : P (k + 2) = (X - C (α (k + 1))) * P (k + 1) - C (ω k) * P k := by
      have hr := hrec k hkN; linear_combination -hr
    have hω_eq : ω k = jacobiOmega μ k := by
      have hk2 := horth k (k + 2) (by omega) (by omega)
      rw [integral_sub_sub_mul_of_rec hmom _ _ _ _ _ _ hP2_eq, hPk, hPk1] at hk2
      have hfirst := integral_X_mul_measureOrthogPoly_mul_succ hmom k
      have hmid := integral_measureOrthogPoly_mul_lt hmom (Nat.lt_succ_self k)
      have hlast : ∫ x : ℝ, (measureOrthogPoly μ k).eval x *
          (measureOrthogPoly μ k).eval x ∂μ = orthogSqNorm μ k := by
        simp only [orthogSqNorm_def, sq]
      rw [hfirst, hmid, hlast, mul_zero, sub_zero] at hk2
      rw [jacobiOmega_def, ite_eq_right hk0.ne']
      exact (eq_div_iff hk0.ne').mpr (by linarith)
    have hα_eq : α (k + 1) = jacobiAlpha μ (k + 1) := by
      have hk12 := horth (k + 1) (k + 2) (by omega) (by omega)
      rw [integral_sub_sub_mul_of_rec hmom _ _ _ _ _ _ hP2_eq, hPk, hPk1] at hk12
      have hmid : ∫ x : ℝ, (measureOrthogPoly μ (k + 1)).eval x *
          (measureOrthogPoly μ (k + 1)).eval x ∂μ = orthogSqNorm μ (k + 1) := by
        simp only [orthogSqNorm_def, sq]
      have hlast := integral_measureOrthogPoly_mul_of_ne hmom (by omega : k + 1 ≠ k)
      have hfirst : ∫ x : ℝ, (x * (measureOrthogPoly μ (k + 1)).eval x) *
          (measureOrthogPoly μ (k + 1)).eval x ∂μ =
          ∫ x : ℝ, x * ((measureOrthogPoly μ (k + 1)).eval x) ^ 2 ∂μ := by
        congr 1; ext x; ring
      rw [hfirst, hmid, hlast, mul_zero, sub_zero] at hk12
      rw [jacobiAlpha_def, ite_eq_right hk1.ne']
      exact (eq_div_iff hk1.ne').mpr (by linarith)
    exact ⟨hω_eq, hα_eq, by rw [hP2_eq, hPk, hPk1, hα_eq, hω_eq, measureOrthogPoly_add_two]⟩
  have hmain : ∀ m ≤ N, 0 < orthogSqNorm μ m →
      P m = measureOrthogPoly μ m ∧ P (m + 1) = measureOrthogPoly μ (m + 1) ∧
        α m = jacobiAlpha μ m := by
    intro m
    induction m with
    | zero => intro _ _; exact hbase
    | succ k ih =>
        intro hk1 hpos1
        obtain ⟨hPk, hPk1, _⟩ := ih (Nat.le_of_succ_le hk1)
          (orthogSqNorm_pos_of_le hmom (Nat.le_succ k) hpos1)
        obtain ⟨_, hα, hP2⟩ := hstep k hk1 hpos1 hPk hPk1
        exact ⟨hPk1, hP2, hα⟩
  refine ⟨hmain, fun m hmN hmpos ↦ ?_⟩
  by_cases hm1 : 0 < orthogSqNorm μ (m + 1)
  · obtain ⟨hPm, hPm1, _⟩ := hmain m hmN.le hmpos
    exact (hstep m hmN hm1 hPm hPm1).1
  · have hn1 := le_antisymm (not_lt.mp hm1) (orthogSqNorm_nonneg μ (m + 1))
    obtain ⟨hPm, hPm1, _⟩ := hmain m hmN.le hmpos
    have hP2_eq : P (m + 2) = (X - C (α (m + 1))) * P (m + 1) - C (ω m) * P m := by
      have hr := hrec m hmN; linear_combination -hr
    have hm2 := horth m (m + 2) (by omega) (by omega)
    have hae1 : ∀ᵐ x ∂μ, (measureOrthogPoly μ (m + 1)).eval x = 0 :=
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (integrable_eval_sq hmom _)).mp hn1).mono fun _ hx ↦ sq_eq_zero_iff.mp hx
    have hsub : (fun x : ℝ ↦ (P m).eval x * (P (m + 2)).eval x) =ᵐ[μ]
        fun x : ℝ ↦ -ω m * ((measureOrthogPoly μ m).eval x) ^ 2 := by
      filter_upwards [hae1] with x hx
      rw [hP2_eq, hPm, hPm1]; simp only [eval_sub, eval_mul, eval_C, hx, mul_zero, zero_sub, sq]
      ring
    rw [integral_congr_ae hsub, integral_const_mul, ← orthogSqNorm_def] at hm2
    have hω0 : ω m = 0 := by
      rcases mul_eq_zero.mp hm2 with hneg | hnorm
      · linarith
      · exact absurd hnorm hmpos.ne'
    rw [hω0, jacobiOmega_def, hn1, zero_div]; split_ifs <;> rfl

/-- **Uniqueness of monic orthogonal polynomials and Jacobi coefficients**: any monic orthogonal
family `(P, α, ω)` satisfying the three-term recurrence agrees with `measureOrthogPoly μ`,
`jacobiAlpha μ`, and `jacobiOmega μ` at every index `m` where `0 < orthogSqNorm μ m`. -/
theorem eq_measureOrthogPoly_of_recurrence {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    {P : ℕ → ℝ[X]} {α ω : ℕ → ℝ}
    (hP0 : P 0 = 1) (hP1 : P 1 = X - C (α 0))
    (hrec : ∀ m : ℕ, X * P (m + 1) = P (m + 2) + C (α (m + 1)) * P (m + 1) + C (ω m) * P m)
    (horth : ∀ i j : ℕ, i < j → ∫ x : ℝ, (P i).eval x * (P j).eval x ∂μ = 0)
    {m : ℕ} (hm : 0 < orthogSqNorm μ m) :
    P m = measureOrthogPoly μ m ∧ P (m + 1) = measureOrthogPoly μ (m + 1) ∧
      α m = jacobiAlpha μ m ∧ ω m = jacobiOmega μ m := by
  have h := eq_measureOrthogPoly_of_recurrence_bounded hmom (N := m + 1) hP0 hP1
    (fun k _ ↦ hrec k) (fun i j hij _ ↦ horth i j hij)
  obtain ⟨hPm, hPm1, hα⟩ := h.1 m (Nat.le_succ m) hm
  exact ⟨hPm, hPm1, hα, h.2 m (Nat.lt_succ_self m) hm⟩

/-- **Global uniqueness for infinite support**: when `μ.support` is infinite, `P`, `α`, and `ω`
agree identically with `measureOrthogPoly μ`, `jacobiAlpha μ`, and `jacobiOmega μ`. -/
theorem jacobi_unique_of_infinite_support {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hinf : μ.support.Infinite)
    {P : ℕ → ℝ[X]} {α ω : ℕ → ℝ}
    (hP0 : P 0 = 1) (hP1 : P 1 = X - C (α 0))
    (hrec : ∀ m : ℕ, X * P (m + 1) = P (m + 2) + C (α (m + 1)) * P (m + 1) + C (ω m) * P m)
    (horth : ∀ i j : ℕ, i < j → ∫ x : ℝ, (P i).eval x * (P j).eval x ∂μ = 0) :
    P = measureOrthogPoly μ ∧ α = jacobiAlpha μ ∧ ω = jacobiOmega μ := by
  have hall := fun m ↦ eq_measureOrthogPoly_of_recurrence hmom hP0 hP1 hrec horth
    (orthogSqNorm_pos_of_infinite_support hmom hinf m)
  exact ⟨funext fun m ↦ (hall m).1, funext fun m ↦ (hall m).2.2.1,
    funext fun m ↦ (hall m).2.2.2⟩

private lemma orthonorm_omega_pos_and_natDegree {N : ℕ} {q : ℕ → ℝ[X]} {α ω : ℕ → ℝ}
    (hq0 : q 0 = 1)
    (hrec0 : X * q 0 = C (Real.sqrt (ω 0)) * q 1 + C (α 0) * q 0)
    (hrec : ∀ m < N, X * q (m + 1) =
      C (Real.sqrt (ω (m + 1))) * q (m + 2) + C (α (m + 1)) * q (m + 1) +
        C (Real.sqrt (ω m)) * q m) :
    ∀ m ≤ N, 0 < ω m ∧ (q m).natDegree = m ∧ (q (m + 1)).natDegree = m + 1 := by
  intro m
  induction m with
  | zero =>
      intro _
      have hs0 : Real.sqrt (ω 0) ≠ 0 := by
        intro hz
        have heq := hrec0
        rw [hq0, hz, map_zero, zero_mul, zero_add, mul_one] at heq
        have hd := congrArg natDegree heq
        simp at hd
      have hω0 : 0 < ω 0 := by by_contra hle; exact hs0 (Real.sqrt_eq_zero'.mpr (not_lt.mp hle))
      have hq1 : q 1 = C (Real.sqrt (ω 0))⁻¹ * (X - C (α 0)) := by
        have heq := congrArg (C (Real.sqrt (ω 0))⁻¹ * ·) hrec0
        rw [hq0, mul_one, mul_add, ← mul_assoc, ← C.map_mul, inv_mul_cancel₀ hs0, C_1,
          one_mul] at heq
        linear_combination -heq
      exact ⟨hω0, by rw [hq0, natDegree_one],
        by rw [hq1, natDegree_C_mul (inv_ne_zero hs0), natDegree_X_sub_C]⟩
  | succ k ih =>
      intro hk1
      obtain ⟨_, hdeg_k, hdeg_k1⟩ := ih (Nat.le_of_succ_le hk1)
      have hr := hrec k hk1
      have hqk1_ne : q (k + 1) ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_k1
      have hLHS_deg : (X * q (k + 1)).natDegree = k + 2 := by
        rw [monic_X.natDegree_mul' hqk1_ne, natDegree_X, hdeg_k1, add_comm]
      have htail_deg : (C (α (k + 1)) * q (k + 1) + C (Real.sqrt (ω k)) * q k).natDegree ≤
          k + 1 :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hdeg_k1.le)
          ((natDegree_C_mul_le _ _).trans (hdeg_k.le.trans (Nat.le_succ k))))
      have hhead_ne : C (Real.sqrt (ω (k + 1))) * q (k + 2) ≠ 0 := by
        intro h0; rw [h0, zero_add] at hr; have hd := congrArg natDegree hr; omega
      have hs1 : Real.sqrt (ω (k + 1)) ≠ 0 := fun h0 ↦ hhead_ne (by rw [h0, map_zero, zero_mul])
      have hωk1 : 0 < ω (k + 1) := by
        by_contra hle; exact hs1 (Real.sqrt_eq_zero'.mpr (not_lt.mp hle))
      have hhead_deg : (C (Real.sqrt (ω (k + 1))) * q (k + 2)).natDegree = k + 2 := by
        have hr' : C (Real.sqrt (ω (k + 1))) * q (k + 2) =
            X * q (k + 1) - (C (α (k + 1)) * q (k + 1) + C (Real.sqrt (ω k)) * q k) := by
          linear_combination -hr
        rw [hr', natDegree_sub_eq_left_of_natDegree_lt (by omega), hLHS_deg]
      rw [natDegree_C_mul hs1] at hhead_deg
      exact ⟨hωk1, hdeg_k1, hhead_deg⟩

/-- **Uniqueness from orthonormal three-term recurrences (finite horizon)**: any orthonormal
family `q` satisfying the symmetric three-term recurrence with Jacobi parameters `(α, ω)` up to
horizon `N` uniquely recovers `α m = jacobiAlpha μ m`, `ω m = jacobiOmega μ m`, and
`q m = measureOrthonormPoly μ m`. -/
theorem eq_measureOrthonormPoly_of_recurrence {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {N : ℕ}
    {q : ℕ → ℝ[X]} {α ω : ℕ → ℝ}
    (hq0 : q 0 = 1)
    (hrec0 : X * q 0 = C (Real.sqrt (ω 0)) * q 1 + C (α 0) * q 0)
    (hrec : ∀ m < N, X * q (m + 1) =
      C (Real.sqrt (ω (m + 1))) * q (m + 2) + C (α (m + 1)) * q (m + 1) +
        C (Real.sqrt (ω m)) * q m)
    (horth : ∀ i ≤ N + 1, ∀ j ≤ N + 1,
      ∫ x : ℝ, (q i).eval x * (q j).eval x ∂μ = if i = j then 1 else 0) :
    (∀ m ≤ N, α m = jacobiAlpha μ m ∧ ω m = jacobiOmega μ m ∧ 0 < ω m) ∧
      (∀ m ≤ N + 1, q m = measureOrthonormPoly μ m ∧ 0 < orthogSqNorm μ m) := by
  have hω_deg := orthonorm_omega_pos_and_natDegree hq0 hrec0 hrec
  let c : ℕ → ℝ := fun m ↦ ∏ i ∈ Finset.range m, Real.sqrt (ω i)
  let P : ℕ → ℝ[X] := fun m ↦ C (c m) * q m
  have hc_pos : ∀ m ≤ N + 1, 0 < c m := fun m hm ↦
    Finset.prod_pos fun i hi ↦
      Real.sqrt_pos.mpr (hω_deg i (by have := Finset.mem_range.mp hi; omega)).1
  have hc_succ : ∀ k, c (k + 1) = c k * Real.sqrt (ω k) := fun k ↦ by
    dsimp only [c]; rw [Finset.prod_range_succ]
  have hP0 : P 0 = 1 := by simp [P, c, hq0]
  have hP1 : P 1 = X - C (α 0) := by
    have hr0 := hrec0
    rw [hq0, mul_one] at hr0
    have hc1 : c 1 = Real.sqrt (ω 0) := by simp [c]
    dsimp only [P]; rw [hc1]
    linear_combination -hr0
  have hP_rec : ∀ m < N,
      X * P (m + 1) = P (m + 2) + C (α (m + 1)) * P (m + 1) + C (ω m) * P m := by
    intro m hmN
    have hω_sq : Real.sqrt (ω m) * Real.sqrt (ω m) = ω m :=
      Real.mul_self_sqrt (hω_deg m hmN.le).1.le
    calc X * P (m + 1) = C (c (m + 1)) * (X * q (m + 1)) := by dsimp only [P]; ring
      _ = C (c (m + 1)) * (C (Real.sqrt (ω (m + 1))) * q (m + 2) +
            C (α (m + 1)) * q (m + 1) + C (Real.sqrt (ω m)) * q m) := by rw [hrec m hmN]
      _ = C (c (m + 2)) * q (m + 2) + C (α (m + 1)) * (C (c (m + 1)) * q (m + 1)) +
            C (ω m) * (C (c m) * q m) := by
          simp only [mul_add, ← mul_assoc]
          congr 1
          · congr 1
            · rw [← C.map_mul, ← hc_succ (m + 1)]
            · rw [← C.map_mul, ← C.map_mul, mul_comm (c (m + 1))]
          · rw [hc_succ m, C.map_mul, mul_assoc (C (c m)), ← C.map_mul (Real.sqrt (ω m)),
              hω_sq]
            ring
      _ = P (m + 2) + C (α (m + 1)) * P (m + 1) + C (ω m) * P m := rfl
  have hP_orth : ∀ i j : ℕ, i < j → j ≤ N + 1 →
      ∫ x : ℝ, (P i).eval x * (P j).eval x ∂μ = 0 := by
    intro i j hij hj
    have hfn : (fun x : ℝ ↦ (P i).eval x * (P j).eval x) =
        fun x : ℝ ↦ (c i * c j) * ((q i).eval x * (q j).eval x) := by
      ext x; simp [P]; ring
    rw [hfn, integral_const_mul, horth i (hij.le.trans hj) j hj, ite_eq_right hij.ne, mul_zero]
  have hP_sq : ∀ m ≤ N + 1, ∫ x : ℝ, ((P m).eval x) ^ 2 ∂μ = c m ^ 2 := by
    intro m hm
    have hfn : (fun x : ℝ ↦ ((P m).eval x) ^ 2) =
        fun x : ℝ ↦ c m ^ 2 * ((q m).eval x * (q m).eval x) := by
      ext x; simp [P, sq]; ring
    rw [hfn, integral_const_mul, horth m hm m hm, ite_eq_left rfl, mul_one]
  have hbound := eq_measureOrthogPoly_of_recurrence_bounded hmom hP0 hP1 hP_rec hP_orth
  have hmem : ∀ m ≤ N, 0 < orthogSqNorm μ m ∧ P m = measureOrthogPoly μ m ∧
      P (m + 1) = measureOrthogPoly μ (m + 1) ∧ α m = jacobiAlpha μ m := by
    intro m
    induction m with
    | zero =>
        intro hm
        exact ⟨by rw [orthogSqNorm_zero]; exact one_pos,
          hbound.1 0 hm (by rw [orthogSqNorm_zero]; exact one_pos)⟩
    | succ k ih =>
        intro hk1
        obtain ⟨_, _, hPk1, _⟩ := ih (Nat.le_of_succ_le hk1)
        have hpos1 : 0 < orthogSqNorm μ (k + 1) := by
          rw [orthogSqNorm_def, ← hPk1, hP_sq (k + 1) (by omega)]
          exact sq_pos_of_pos (hc_pos (k + 1) (by omega))
        exact ⟨hpos1, hbound.1 (k + 1) hk1 hpos1⟩
  have hnorm_eq : ∀ m ≤ N + 1, P m = measureOrthogPoly μ m ∧ orthogSqNorm μ m = c m ^ 2 ∧
      0 < orthogSqNorm μ m := by
    intro m hm
    have hPm : P m = measureOrthogPoly μ m := by
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · exact (hmem N le_rfl).2.2.1
      · exact (hmem m (Nat.lt_succ_iff.mp hlt)).2.1
    refine ⟨hPm, by rw [orthogSqNorm_def, ← hPm, hP_sq m hm],
      by rw [orthogSqNorm_def, ← hPm, hP_sq m hm]; exact sq_pos_of_pos (hc_pos m hm)⟩
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · refine ⟨(hmem m hm).2.2.2, ?_, (hω_deg m hm).1⟩
    have hm0 := (hnorm_eq m (Nat.le_succ_of_le hm)).2
    have hm1 := (hnorm_eq (m + 1) (Nat.succ_le_succ hm)).2
    rw [jacobiOmega_def, ite_eq_right hm0.2.ne', hm0.1, hm1.1, hc_succ m, mul_pow,
      Real.sq_sqrt (hω_deg m hm).1.le, mul_div_cancel_left₀ _
        (sq_pos_of_pos (hc_pos m (Nat.le_succ_of_le hm))).ne']
  · obtain ⟨hPm, hsq, hpos⟩ := hnorm_eq m hm
    have hc_eq : Real.sqrt (orthogSqNorm μ m) = c m := by
      rw [hsq, Real.sqrt_sq (hc_pos m hm).le]
    refine ⟨?_, hpos⟩
    rw [measureOrthonormPoly_def, hc_eq, ← hPm]
    dsimp only [P]
    rw [← mul_assoc, ← C.map_mul, inv_mul_cancel₀ (hc_pos m hm).ne', C_1, one_mul]

/-- **Global uniqueness for orthonormal three-term recurrences under infinite support**. -/
theorem jacobi_orthonorm_unique_of_infinite_support {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    {q : ℕ → ℝ[X]} {α ω : ℕ → ℝ}
    (hq0 : q 0 = 1)
    (hrec0 : X * q 0 = C (Real.sqrt (ω 0)) * q 1 + C (α 0) * q 0)
    (hrec : ∀ m : ℕ, X * q (m + 1) =
      C (Real.sqrt (ω (m + 1))) * q (m + 2) + C (α (m + 1)) * q (m + 1) +
        C (Real.sqrt (ω m)) * q m)
    (horth : ∀ i j : ℕ, ∫ x : ℝ, (q i).eval x * (q j).eval x ∂μ = if i = j then 1 else 0) :
    q = measureOrthonormPoly μ ∧ α = jacobiAlpha μ ∧ ω = jacobiOmega μ := by
  have hN (N : ℕ) := eq_measureOrthonormPoly_of_recurrence hmom (N := N) hq0 hrec0
    (fun m _ ↦ hrec m) (fun i _ j _ ↦ horth i j)
  refine ⟨funext fun m ↦ ((hN m).2 m (Nat.le_succ m)).1,
    funext fun m ↦ ((hN m).1 m le_rfl).1,
    funext fun m ↦ ((hN m).1 m le_rfl).2.1⟩

/-! ### Sharp compact-support coefficient bounds -/

private lemma integrable_pow_of_subset_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) μ := by
  have hae : ∀ᵐ x ∂μ, |x| ≤ R := by
    filter_upwards [ae_iff.mpr hsupp] with x hx
    exact abs_le.mpr hx
  refine (integrable_const (R ^ k)).mono' (continuous_id.pow k).aestronglyMeasurable
    (hae.mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg x) hx k

/-- Sharp diagonal Jacobi bound on `[-R, R]`: `|jacobiAlpha μ m| ≤ R`. -/
theorem abs_jacobiAlpha_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (m : ℕ) :
    |jacobiAlpha μ m| ≤ R := by
  rw [jacobiAlpha_def]
  split_ifs with hn
  · simpa using hR
  · have hmom := integrable_pow_of_subset_Icc hsupp
    have hn_pos := lt_of_le_of_ne (orthogSqNorm_nonneg μ m) (Ne.symm hn)
    have hae : ∀ᵐ x ∂μ, ‖x * ((measureOrthogPoly μ m).eval x) ^ 2‖ ≤
        R * ((measureOrthogPoly μ m).eval x) ^ 2 := by
      filter_upwards [ae_iff.mpr hsupp] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_sq]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr hx) (sq_nonneg _)
    have hint1 : Integrable (fun x : ℝ ↦ x * ((measureOrthogPoly μ m).eval x) ^ 2) μ := by
      simpa only [sq, mul_assoc] using
        integrable_X_mul_eval_mul hmom (measureOrthogPoly μ m) (measureOrthogPoly μ m)
    have hint2 : Integrable (fun x : ℝ ↦ R * ((measureOrthogPoly μ m).eval x) ^ 2) μ :=
      (integrable_eval_sq hmom _).const_mul R
    have hnum : |∫ x : ℝ, x * ((measureOrthogPoly μ m).eval x) ^ 2 ∂μ| ≤
        R * orthogSqNorm μ m := by
      have h1 : |∫ x : ℝ, x * ((measureOrthogPoly μ m).eval x) ^ 2 ∂μ| ≤
          ∫ x : ℝ, ‖x * ((measureOrthogPoly μ m).eval x) ^ 2‖ ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun x : ℝ ↦ x * ((measureOrthogPoly μ m).eval x) ^ 2)
      calc |∫ x : ℝ, x * ((measureOrthogPoly μ m).eval x) ^ 2 ∂μ|
          ≤ ∫ x : ℝ, ‖x * ((measureOrthogPoly μ m).eval x) ^ 2‖ ∂μ := h1
        _ ≤ ∫ x : ℝ, R * ((measureOrthogPoly μ m).eval x) ^ 2 ∂μ :=
            integral_mono_ae hint1.norm hint2 hae
        _ = R * orthogSqNorm μ m := by rw [integral_const_mul, ← orthogSqNorm_def]
    rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    exact hnum

/-- Sharp off-diagonal Jacobi bound on `[-R, R]`: `jacobiOmega μ m ≤ R ^ 2`. -/
theorem jacobiOmega_le_sq {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (m : ℕ) :
    jacobiOmega μ m ≤ R ^ 2 := by
  rw [jacobiOmega_def]
  split_ifs with hn
  · exact pow_nonneg hR 2
  · have hmom := integrable_pow_of_subset_Icc hsupp
    have hn_pos := lt_of_le_of_ne (orthogSqNorm_nonneg μ m) (Ne.symm hn)
    have hcross := integral_X_mul_measureOrthogPoly_mul_succ hmom m
    let diff : ℝ[X] := X * measureOrthogPoly μ m - measureOrthogPoly μ (m + 1)
    have hpyth : 0 ≤ ∫ x : ℝ, (diff.eval x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hdiff_exp : (fun x : ℝ ↦ (diff.eval x) ^ 2) =
        fun x : ℝ ↦ (x ^ 2 * ((measureOrthogPoly μ m).eval x) ^ 2 -
          2 * ((x * (measureOrthogPoly μ m).eval x) * (measureOrthogPoly μ (m + 1)).eval x)) +
          ((measureOrthogPoly μ (m + 1)).eval x) ^ 2 := by
      ext x; dsimp only [diff]; simp only [eval_sub, eval_mul, eval_X]; ring
    have hI1 : Integrable (fun x : ℝ ↦ x ^ 2 * ((measureOrthogPoly μ m).eval x) ^ 2) μ := by
      have hfn : (fun x : ℝ ↦ x ^ 2 * ((measureOrthogPoly μ m).eval x) ^ 2) =
          fun x : ℝ ↦ (X ^ 2 * measureOrthogPoly μ m ^ 2).eval x := by
        ext x; simp
      rw [hfn]
      exact integrable_eval_of_forall_integrable_pow hmom _
    have hI2 := (integrable_X_mul_eval_mul hmom (measureOrthogPoly μ m)
      (measureOrthogPoly μ (m + 1))).const_mul 2
    have hI3 := integrable_eval_sq hmom (measureOrthogPoly μ (m + 1))
    have h_add : ∫ x : ℝ, ((x ^ 2 * ((measureOrthogPoly μ m).eval x) ^ 2 -
        2 * ((x * (measureOrthogPoly μ m).eval x) *
          (measureOrthogPoly μ (m + 1)).eval x)) +
        ((measureOrthogPoly μ (m + 1)).eval x) ^ 2) ∂μ =
        (∫ x : ℝ, (x ^ 2 * ((measureOrthogPoly μ m).eval x) ^ 2 -
          2 * ((x * (measureOrthogPoly μ m).eval x) *
            (measureOrthogPoly μ (m + 1)).eval x)) ∂μ) +
          ∫ x : ℝ, ((measureOrthogPoly μ (m + 1)).eval x) ^ 2 ∂μ :=
      integral_add (hI1.sub hI2) hI3
    have h_sub : ∫ x : ℝ, (x ^ 2 * ((measureOrthogPoly μ m).eval x) ^ 2 -
        2 * ((x * (measureOrthogPoly μ m).eval x) *
          (measureOrthogPoly μ (m + 1)).eval x)) ∂μ =
        (∫ x : ℝ, x ^ 2 * ((measureOrthogPoly μ m).eval x) ^ 2 ∂μ) -
          ∫ x : ℝ, 2 * ((x * (measureOrthogPoly μ m).eval x) *
            (measureOrthogPoly μ (m + 1)).eval x) ∂μ :=
      integral_sub hI1 hI2
    rw [hdiff_exp, h_add, h_sub, integral_const_mul, hcross, ← orthogSqNorm_def] at hpyth
    have hle_x2 : orthogSqNorm μ (m + 1) ≤
        ∫ x : ℝ, x ^ 2 * ((measureOrthogPoly μ m).eval x) ^ 2 ∂μ := by linarith
    have hae : ∀ᵐ x ∂μ, x ^ 2 * ((measureOrthogPoly μ m).eval x) ^ 2 ≤
        R ^ 2 * ((measureOrthogPoly μ m).eval x) ^ 2 := by
      filter_upwards [ae_iff.mpr hsupp] with x hx
      have hx2 : x ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) 2
      exact mul_le_mul_of_nonneg_right hx2 (sq_nonneg _)
    have hbd : ∫ x : ℝ, x ^ 2 * ((measureOrthogPoly μ m).eval x) ^ 2 ∂μ ≤
        R ^ 2 * orthogSqNorm μ m := by
      calc ∫ x : ℝ, x ^ 2 * ((measureOrthogPoly μ m).eval x) ^ 2 ∂μ
          ≤ ∫ x : ℝ, R ^ 2 * ((measureOrthogPoly μ m).eval x) ^ 2 ∂μ :=
              integral_mono_ae hI1 ((integrable_eval_sq hmom _).const_mul (R ^ 2)) hae
        _ = R ^ 2 * orthogSqNorm μ m := by rw [integral_const_mul, ← orthogSqNorm_def]
    rw [div_le_iff₀ hn_pos]
    exact hle_x2.trans hbd

/-- Sharp square-root off-diagonal Jacobi bound on `[-R, R]`: `√(jacobiOmega μ m) ≤ R`. -/
theorem sqrt_jacobiOmega_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (m : ℕ) :
    Real.sqrt (jacobiOmega μ m) ≤ R := by
  calc Real.sqrt (jacobiOmega μ m) ≤ Real.sqrt (R ^ 2) :=
        Real.sqrt_le_sqrt (jacobiOmega_le_sq hR hsupp m)
    _ = R := Real.sqrt_sq hR

/-- Combined Jacobi bound on `[-R, R]`: `|α_{m+1}| + √ω_{m+1} ≤ 2 R`. -/
theorem abs_jacobiAlpha_add_sqrt_jacobiOmega_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (m : ℕ) :
    |jacobiAlpha μ m| + Real.sqrt (jacobiOmega μ m) ≤ 2 * R := by
  linarith [abs_jacobiAlpha_le hR hsupp m, sqrt_jacobiOmega_le hR hsupp m]

/-- Combined Jacobi bound on `[-R, R]`: `|α_{m+1}| + ω_{m+1} ≤ R + R ^ 2`. -/
theorem abs_jacobiAlpha_add_jacobiOmega_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (m : ℕ) :
    |jacobiAlpha μ m| + jacobiOmega μ m ≤ R + R ^ 2 :=
  add_le_add (abs_jacobiAlpha_le hR hsupp m) (jacobiOmega_le_sq hR hsupp m)

/-! ### Concrete witnesses: Dirac mass and symmetric Bernoulli law -/

/-- For a Dirac point mass `δ_a`, `measureOrthogPoly (Measure.dirac a) 1 = X - C a`. -/
@[simp, grind =]
theorem measureOrthogPoly_dirac_one (a : ℝ) :
    measureOrthogPoly (Measure.dirac a) 1 = X - C a := by
  rw [measureOrthogPoly_one, integral_dirac]

/-- For a Dirac point mass `δ_a`, `orthogSqNorm (Measure.dirac a) 0 = 1`. -/
@[grind =]
theorem orthogSqNorm_dirac_zero (a : ℝ) : orthogSqNorm (Measure.dirac a) 0 = 1 :=
  orthogSqNorm_zero (Measure.dirac a)

/-- For a Dirac point mass `δ_a`, `orthogSqNorm (Measure.dirac a) (m + 1) = 0` for all `m`. -/
@[simp, grind =]
theorem orthogSqNorm_dirac_succ (a : ℝ) (m : ℕ) :
    orthogSqNorm (Measure.dirac a) (m + 1) = 0 := by
  have hae : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (Measure.dirac a) :=
    fun _ ↦ integrable_dirac (by simp)
  refine orthogSqNorm_eq_zero_of_le hae (Nat.le_add_left 1 m) ?_
  rw [orthogSqNorm_def, integral_dirac]
  simp

/-- For a Dirac point mass `δ_a`, `jacobiAlpha (Measure.dirac a) 0 = a`. -/
@[simp, grind =]
theorem jacobiAlpha_dirac_zero (a : ℝ) : jacobiAlpha (Measure.dirac a) 0 = a := by
  rw [jacobiAlpha_zero, integral_dirac]

/-- For a Dirac point mass `δ_a`, `jacobiAlpha (Measure.dirac a) (m + 1) = 0`. -/
@[simp, grind =]
theorem jacobiAlpha_dirac_succ (a : ℝ) (m : ℕ) : jacobiAlpha (Measure.dirac a) (m + 1) = 0 := by
  rw [jacobiAlpha_def, ite_eq_left (orthogSqNorm_dirac_succ a m)]

/-- For a Dirac point mass `δ_a`, `jacobiOmega (Measure.dirac a) m = 0` for all `m`. -/
@[simp, grind =]
theorem jacobiOmega_dirac (a : ℝ) (m : ℕ) : jacobiOmega (Measure.dirac a) m = 0 := by
  rw [jacobiOmega_def, orthogSqNorm_dirac_succ, zero_div]; split_ifs <;> rfl

/-- Form of `symBernoulli` as `(1 / 2) • (δ_{-1} + δ_1)`. -/
theorem symBernoulli_eq_half_smul_dirac_add :
    symBernoulli = (1 / 2 : ℝ≥0∞) • (Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ)) := by
  rw [symBernoulli_def, smul_add]

/-- The support of `symBernoulli` is `{-1, 1}`. -/
theorem support_symBernoulli : symBernoulli.support = ({-1, 1} : Set ℝ) := by
  apply Subset.antisymm
  · refine Measure.support_subset_of_isClosed (isClosed_singleton.union isClosed_singleton) ?_
    rw [mem_ae_iff, symBernoulli_def]
    simp
  · intro x hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    rw [symBernoulli_def]
    rcases hx with rfl | rfl
    · have hd : Measure.dirac (-1 : ℝ) U = 1 :=
        Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)
      have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) U := by
        rw [hd, smul_eq_mul, mul_one]; norm_num
      exact hpos.trans_le le_self_add
    · have hd : Measure.dirac (1 : ℝ) U = 1 :=
        Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)
      have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) U := by
        rw [hd, smul_eq_mul, mul_one]; norm_num
      exact hpos.trans_le le_add_self

private lemma integrable_pow_symBernoulli (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) symBernoulli := by
  have hne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  rw [symBernoulli_def]
  exact ((integrable_dirac (by simp)).smul_measure hne).add_measure
    ((integrable_dirac (by simp)).smul_measure hne)

private lemma finite_and_ncard_support_symBernoulli :
    symBernoulli.support.Finite ∧ symBernoulli.support.ncard = 2 := by
  have hfin : symBernoulli.support.Finite := by
    rw [support_symBernoulli]
    exact (finite_singleton (1 : ℝ)).insert (-1)
  have hcard : symBernoulli.support.ncard = 2 := by
    rw [support_symBernoulli, Set.ncard_pair (by norm_num)]
  exact ⟨hfin, hcard⟩

/-- `measureOrthogPoly symBernoulli 1 = X`. -/
@[simp, grind =]
theorem measureOrthogPoly_symBernoulli_one :
    measureOrthogPoly symBernoulli 1 = X := by
  rw [measureOrthogPoly_one, integral_symBernoulli (f := fun x : ℝ ↦ x)]
  norm_num

/-- `orthogSqNorm symBernoulli 1 = 1`. -/
@[simp, grind =]
theorem orthogSqNorm_symBernoulli_one :
    orthogSqNorm symBernoulli 1 = 1 := by
  rw [orthogSqNorm_def,
    integral_symBernoulli (f := fun x : ℝ ↦ ((measureOrthogPoly symBernoulli 1).eval x) ^ 2)]
  simp only [measureOrthogPoly_symBernoulli_one, eval_X, smul_eq_mul]
  norm_num

/-- `jacobiAlpha symBernoulli m = 0` for all `m : ℕ`. -/
@[simp, grind =]
theorem jacobiAlpha_symBernoulli (m : ℕ) : jacobiAlpha symBernoulli m = 0 := by
  rcases m with _ | _ | k
  · rw [jacobiAlpha_zero, integral_symBernoulli (f := fun x : ℝ ↦ x)]
    norm_num
  · rw [jacobiAlpha_def, orthogSqNorm_symBernoulli_one, ite_eq_right one_ne_zero, div_one,
      integral_symBernoulli (f := fun x : ℝ ↦ x * ((measureOrthogPoly symBernoulli 1).eval x) ^ 2)]
    simp only [measureOrthogPoly_symBernoulli_one, eval_X, smul_eq_mul]
    norm_num
  · obtain ⟨hfin, hcard⟩ := finite_and_ncard_support_symBernoulli
    exact jacobiAlpha_eq_zero_of_ncard_support_le integrable_pow_symBernoulli hfin (by omega)

/-- `jacobiOmega symBernoulli 0 = 1`. -/
@[simp, grind =]
theorem jacobiOmega_symBernoulli_zero : jacobiOmega symBernoulli 0 = 1 := by
  rw [jacobiOmega_def, orthogSqNorm_zero, orthogSqNorm_symBernoulli_one, ite_eq_right one_ne_zero,
    div_one]

/-- `measureOrthogPoly symBernoulli 2 = X ^ 2 - 1`. -/
@[simp, grind =]
theorem measureOrthogPoly_symBernoulli_two :
    measureOrthogPoly symBernoulli 2 = X ^ 2 - 1 := by
  rw [measureOrthogPoly_add_two, jacobiAlpha_symBernoulli, jacobiOmega_symBernoulli_zero,
    measureOrthogPoly_symBernoulli_one, measureOrthogPoly_zero, map_zero, map_one]
  ring

/-- `orthogSqNorm symBernoulli (m + 2) = 0` for all `m : ℕ`. -/
@[simp, grind =]
theorem orthogSqNorm_symBernoulli_add_two (m : ℕ) :
    orthogSqNorm symBernoulli (m + 2) = 0 := by
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_support_symBernoulli
  exact orthogSqNorm_eq_zero_of_ncard_support_le integrable_pow_symBernoulli hfin (by omega)

/-- `jacobiOmega symBernoulli (m + 1) = 0` for all `m : ℕ`. -/
@[simp, grind =]
theorem jacobiOmega_symBernoulli_succ (m : ℕ) : jacobiOmega symBernoulli (m + 1) = 0 := by
  rw [jacobiOmega_def, orthogSqNorm_symBernoulli_add_two, zero_div]; split_ifs <;> rfl

end ProbabilityTheory

end
