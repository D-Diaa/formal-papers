module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.Probability.Gaussian.KibbleSlepian.HermiteIdentities
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.Polynomial.Hermite.Derivative
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction
import TauCeti.RingTheory.Polynomial.Hermite.Real

/-!
# Univariate Gaussian Hermite Product Moments and Generating Function

Expectation formulas for finite products of probabilists' Hermite polynomials
$\mathrm{He}_{k_i}(Z)$ evaluated at a single standard Gaussian variable $Z \sim \mathcal{N}(0, 1)$,
together with their multivariate exponential generating function, parity and degree-dominance
vanishing criteria, closed-form low-arity evaluations through arity $4$, the diagonal OEIS
sequences A002893 and A087457, and concrete low-degree evaluations.

## Main definitions

* `PaperLib.ProbabilityTheory.hermiteProdMoment`: standard Gaussian Hermite product moments
  $r_{k_1, \dots, k_n} = \mathbb{E}[\prod_{i} \mathrm{He}_{k_i}(Z)]$.

## Main results

* `PaperLib.ProbabilityTheory.hermiteProdMoment_apply`,
  `PaperLib.ProbabilityTheory.hermiteProdMoment_comp_equiv`,
  `PaperLib.ProbabilityTheory.hermiteProdMoment_zero_fun`,
  `PaperLib.ProbabilityTheory.hermiteProdMoment_unique`: evaluation, equivalence invariance,
  zero-index value, and singleton specialization.
* `PaperLib.ProbabilityTheory.hasSum_hermiteProdMoment`: unconditional multivariate exponential
  generating function
  $\sum_{k : \iota \to \mathbb{N}} r_k \prod_{i \in \iota} \frac{t_i^{k_i}}{k_i!} =
  \exp\bigl(\frac{1}{2}(\sum_i t_i)^2 - \frac{1}{2}\sum_i t_i^2\bigr)$.
* `PaperLib.ProbabilityTheory.hermiteProdMoment_eq_zero_of_odd`,
  `PaperLib.ProbabilityTheory.hermiteProdMoment_eq_zero_of_lt`: vanishing when the total degree
  $\sum_i k_i$ is odd or when one index strictly exceeds the sum of the remaining indices.
* `PaperLib.ProbabilityTheory.hermiteProdMoment_fin1`,
  `PaperLib.ProbabilityTheory.hermiteProdMoment_fin2`,
  `PaperLib.ProbabilityTheory.hermiteProdMoment_fin3`,
  `PaperLib.ProbabilityTheory.hermiteProdMoment_fin4_of_le`,
  `PaperLib.ProbabilityTheory.hermiteProdMoment_four_diag_div_factorial_sq`,
  `PaperLib.ProbabilityTheory.hermiteProdMoment_four_step_diag_div_factorial`: closed-form
  low-arity evaluations in arities $1, 2, 3, 4$ and the diagonal OEIS sequences A002893 and A087457.
* `PaperLib.ProbabilityTheory.hermiteProdMoment_two_two_two`,
  `PaperLib.ProbabilityTheory.hermiteProdMoment_two_two_two_two`,
  `PaperLib.ProbabilityTheory.hermiteProdMoment_two_two_two_two_div_four`,
  `PaperLib.ProbabilityTheory.hermiteProdMoment_three_three_two_two_div`,
  `PaperLib.ProbabilityTheory.hermiteProdMoment_one_one_one`,
  `PaperLib.ProbabilityTheory.hermiteProdMoment_four_one_one`: concrete low-degree evaluations.

## References

* W. F. Kibble, *An extension of a theorem of Mehler's on Hermite polynomials*,
  Math. Proc. Cambridge Philos. Soc. 41 (1945), 12–15, DOI: 10.1017/S0305004100022313.
* D. Slepian, *On the Symmetrized Kronecker Power of a Matrix and Extensions of Mehler's Formula
  for Hermite Polynomials*, SIAM J. Math. Anal. 3 (1972), 606–616, DOI: 10.1137/0503060.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021),
  DOI: 10.1007/978-3-030-61871-1.
-/

public section

open Filter MeasureTheory Polynomial ProbabilityTheory
open scoped Nat NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Univariate Gaussian Hermite product moments -/

section DefinitionAndBasic

/-- The **univariate Gaussian Hermite product moment**
`r_k = ∫ z, ∏ i, He_{k i}(z) ∂(gaussianReal 0 1)` for a finite index family `k : ι → ℕ`. -/
noncomputable def hermiteProdMoment {ι : Type*} [Fintype ι] (k : ι → ℕ) : ℝ :=
  ∫ z : ℝ, ∏ i : ι, Polynomial.aeval z (Polynomial.hermite (k i)) ∂(gaussianReal 0 1)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.hermiteProdMoment`. -/
theorem hermiteProdMoment_def {ι : Type*} [Fintype ι] :
    (hermiteProdMoment (ι := ι)) =
      fun k : ι → ℕ ↦
        ∫ z : ℝ, ∏ i : ι, Polynomial.aeval z (Polynomial.hermite (k i)) ∂(gaussianReal 0 1) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.hermiteProdMoment`. -/
theorem hermiteProdMoment_apply {ι : Type*} [Fintype ι] (k : ι → ℕ) :
    hermiteProdMoment k =
      ∫ z : ℝ, ∏ i : ι, Polynomial.aeval z (Polynomial.hermite (k i)) ∂(gaussianReal 0 1) := by
  rfl

/-- Reindexing invariance of `PaperLib.ProbabilityTheory.hermiteProdMoment` along an index
equivalence `e : ι' ≃ ι`. -/
theorem hermiteProdMoment_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (k : ι → ℕ) :
    hermiteProdMoment (k ∘ e) = hermiteProdMoment k := by
  simp only [hermiteProdMoment_apply]
  congr 1 with z
  exact Fintype.prod_equiv e (fun i ↦ Polynomial.aeval z (Polynomial.hermite (k (e i))))
    (fun j ↦ Polynomial.aeval z (Polynomial.hermite (k j))) fun _ ↦ rfl

/-- The all-zero product moment equals `1`. -/
theorem hermiteProdMoment_zero_fun {ι : Type*} [Fintype ι] :
    hermiteProdMoment (0 : ι → ℕ) = 1 := by
  simp [hermiteProdMoment_apply]

/-- On a `Unique` index type, `PaperLib.ProbabilityTheory.hermiteProdMoment k` equals `1` if
`k default = 0` and `0` otherwise. -/
theorem hermiteProdMoment_unique {ι : Type*} [Fintype ι] [Unique ι] (k : ι → ℕ) :
    hermiteProdMoment k = if k default = 0 then 1 else 0 := by
  rw [hermiteProdMoment_apply]
  simp only [Fintype.prod_unique]
  by_cases hk : k default = 0
  · simp [hk]
  · simp only [ite_eq_right hk]
    have h := TauCeti.integral_hermite_mul_hermite_gaussianReal 0 (k default)
    simpa [Ne.symm hk] using h

end DefinitionAndBasic

/-! ### 2. Exponential generating function -/

section GeneratingFunction

private noncomputable def absHermite : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => Polynomial.X * absHermite n + Polynomial.derivative (absHermite n)

private lemma coeff_absHermite_nonneg (n k : ℕ) : 0 ≤ (absHermite n).coeff k := by
  induction n generalizing k with
  | zero =>
    change 0 ≤ (1 : Polynomial ℤ).coeff k
    rw [Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [absHermite, Polynomial.coeff_add, Polynomial.coeff_derivative]
    cases k with
    | zero => simpa using ih 1
    | succ k =>
      rw [Polynomial.coeff_X_mul]
      nlinarith [ih k, ih (k + 2), (by positivity : (0 : ℤ) ≤ ((k + 1 + 1 : ℕ) : ℤ))]

private lemma abs_coeff_hermite_le (n k : ℕ) :
    |(Polynomial.hermite n).coeff k| ≤ (absHermite n).coeff k := by
  induction n generalizing k with
  | zero =>
    change |(1 : Polynomial ℤ).coeff k| ≤ (1 : Polynomial ℤ).coeff k
    rw [Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [Polynomial.hermite_succ, absHermite, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_derivative, Polynomial.coeff_derivative]
    cases k with
    | zero => simpa using ih 1
    | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
      set m : ℤ := ((k + 1 : ℕ) : ℤ) + 1
      have hm : 0 ≤ m := by positivity
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hm]
      exact add_le_add (ih k) (mul_le_mul_of_nonneg_right (ih (k + 1 + 1)) hm)

private lemma aeval_absHermite_nonneg (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ Polynomial.aeval y (absHermite n) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  simpa [zsmul_eq_mul] using
    mul_nonneg (by exact_mod_cast coeff_absHermite_nonneg n k) (pow_nonneg hy k)

private lemma abs_aeval_hermite_le (n : ℕ) (x : ℝ) :
    |Polynomial.aeval x (Polynomial.hermite n)| ≤ Polynomial.aeval |x| (absHermite n) := by
  let D : ℕ := max (Polynomial.hermite n).natDegree (absHermite n).natDegree
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left _ _ : _ ≤ D)),
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right _ _ : _ ≤ D))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [zsmul_eq_mul, zsmul_eq_mul, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast abs_coeff_hermite_le n k)
    (pow_nonneg (abs_nonneg x) k)

private lemma iteratedDeriv_cexp_pos_quadratic (y : ℂ) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ Complex.exp (y * w + w ^ 2 / 2)) z =
      Polynomial.aeval (y + z) (absHermite n) * Complex.exp (y * z + z ^ 2 / 2) := by
  induction n generalizing z with
  | zero => simp [absHermite]
  | succ n ih =>
    have hP := ((absHermite n).hasDerivAt_aeval (y + z)).comp z ((hasDerivAt_id' z).const_add y)
    have hE : HasDerivAt (fun w : ℂ ↦ Complex.exp (y * w + w ^ 2 / 2))
        (Complex.exp (y * z + z ^ 2 / 2) * (y + z)) z :=
      (((hasDerivAt_id' z).const_mul y).add ((hasDerivAt_pow 2 z).div_const 2)).cexp.congr_deriv
        (by norm_num)
    rw [iteratedDeriv_succ, funext ih]
    exact (hP.mul hE).deriv.trans (by simp [absHermite, Polynomial.aeval_X]; ring)

private lemma hasSum_absHermite_generating_function (y r : ℝ) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval y (absHermite n) * r ^ n / (n.factorial : ℝ))
      (Real.exp (y * r + r ^ 2 / 2)) := by
  refine Complex.hasSum_ofReal.mp ?_
  have hf : Differentiable ℂ (fun z : ℂ ↦ Complex.exp ((y : ℂ) * z + z ^ 2 / 2)) := by fun_prop
  convert Complex.hasSum_taylorSeries_of_entire hf 0 (r : ℂ) using 1
  · ext n
    simp only [sub_zero, iteratedDeriv_cexp_pos_quadratic, add_zero, mul_zero, zero_pow two_ne_zero,
      zero_div, Complex.exp_zero, mul_one, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_natCast, smul_eq_mul]
    rw [show (Polynomial.aeval y (absHermite n) : ℂ) = Polynomial.aeval (y : ℂ) (absHermite n) by
      simpa using (Polynomial.aeval_algHom_apply
        (Complex.ofRealAm.restrictScalars ℤ) y (absHermite n)).symm]; ring
  · push_cast; rfl

private lemma hasSum_hermite_generating_function_real (x t : ℝ) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval x (Polynomial.hermite n) * t ^ n / (n.factorial : ℝ))
      (Real.exp (x * t - t ^ 2 / 2)) := by
  refine Complex.hasSum_ofReal.mp ?_
  convert Polynomial.hasSum_hermite_generating_function (x : ℂ) (t : ℂ) using 1
  · ext n; push_cast; congr 2
    exact (Polynomial.aeval_algHom_apply (Complex.ofRealAm.restrictScalars ℤ) x
      (Polynomial.hermite n)).symm
  · push_cast; rfl

private lemma hasSum_and_summable_norm_prod_fin {k : ℕ} {f : Fin k → ℕ → ℝ} {S : Fin k → ℝ}
    (hf : ∀ i, HasSum (f i) (S i)) (habs : ∀ i, Summable fun n ↦ ‖f i n‖) :
    HasSum (fun α : Fin k → ℕ ↦ ∏ i, f i (α i)) (∏ i, S i) ∧
      Summable (fun α : Fin k → ℕ ↦ ‖∏ i, f i (α i)‖) := by
  induction k with
  | zero =>
    refine ⟨?_, (hasSum_fintype _).summable⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact hasSum_unique _
  | succ k ih =>
    obtain ⟨hS, hN⟩ := ih (fun j ↦ hf j.succ) (fun j ↦ habs j.succ)
    let eqv : ℕ × (Fin k → ℕ) ≃ (Fin (k + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun α ↦ (α 0, fun j ↦ α j.succ)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun α ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i }
    let g : (Fin k → ℕ) → ℝ := fun β ↦ ∏ j : Fin k, f j.succ (β j)
    have hmul := HasSum.mul (hf 0) hS
      (summable_mul_of_summable_norm (f := f 0) (g := g) (habs 0) hN)
    have hnorm := Summable.mul_norm (f := f 0) (g := g) (habs 0) hN
    refine ⟨Fin.prod_univ_succ S ▸ eqv.hasSum_iff.mp (hmul.congr_fun fun p ↦ by
        simp [Function.comp_apply, Fin.prod_univ_succ, eqv]),
      eqv.summable_iff.mp (hnorm.congr fun p ↦ by
        simp [Function.comp_apply, Fin.prod_univ_succ, eqv, g])⟩

private lemma hasSum_and_summable_norm_prod_fintype {ι : Type*} [Fintype ι] {f : ι → ℕ → ℝ}
    {S : ι → ℝ} (hf : ∀ i, HasSum (f i) (S i)) (habs : ∀ i, Summable fun n ↦ ‖f i n‖) :
    HasSum (fun α : ι → ℕ ↦ ∏ i, f i (α i)) (∏ i, S i) ∧
      Summable (fun α : ι → ℕ ↦ ‖∏ i, f i (α i)‖) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨hS, hN⟩ := hasSum_and_summable_norm_prod_fin (f := fun j ↦ f (e.symm j))
    (S := fun j ↦ S (e.symm j)) (fun j ↦ hf (e.symm j)) (fun j ↦ habs (e.symm j))
  let eqv : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) := Equiv.piCongrLeft' (fun _ ↦ ℕ) e.symm
  have hprod : ∀ β : Fin (Fintype.card ι) → ℕ,
      ∏ i : ι, f i (eqv β i) = ∏ j : Fin (Fintype.card ι), f (e.symm j) (β j) := fun β ↦
    (Fintype.prod_equiv e.symm _ _ fun _ ↦ by simp [eqv, Equiv.piCongrLeft']).symm
  refine ⟨?_, eqv.summable_iff.mp (hN.congr fun β ↦ congrArg norm (hprod β).symm)⟩
  rw [← Fintype.prod_equiv e.symm (fun j ↦ S (e.symm j)) S (fun _ ↦ rfl)]
  exact eqv.hasSum_iff.mp (hS.congr_fun hprod)

private lemma continuous_aeval_int_poly (q : Polynomial ℤ) :
    Continuous (fun y : ℝ ↦ Polynomial.aeval y q) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
    (q.map (algebraMap ℤ ℝ)).continuous

/-- **Exponential generating function for univariate Gaussian Hermite product moments**:
for any finite index type `ι` and real parameters `t : ι → ℝ`,
`∑_{k : ι → ℕ} hermiteProdMoment k * ∏ i, (t i) ^ (k i) / (k i)! =
exp ((∑ i, t i) ^ 2 / 2 - (∑ i, (t i) ^ 2) / 2)`. -/
theorem hasSum_hermiteProdMoment {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    HasSum
      (fun k : ι → ℕ ↦ hermiteProdMoment k * ∏ i : ι, (t i) ^ (k i) / ((k i).factorial : ℝ))
      (Real.exp ((∑ i : ι, t i) ^ 2 / 2 - (∑ i : ι, (t i) ^ 2) / 2)) := by
  let F : (ι → ℕ) → ℝ → ℝ := fun k z ↦
    ∏ i : ι, (Polynomial.aeval z (Polynomial.hermite (k i)) *
      (t i) ^ (k i) / ((k i).factorial : ℝ))
  let G : (ι → ℕ) → ℝ → ℝ := fun k z ↦
    ∏ i : ι, (Polynomial.aeval |z| (absHermite (k i)) *
      |t i| ^ (k i) / ((k i).factorial : ℝ))
  have hG_hasSum : ∀ z : ℝ, HasSum (fun k ↦ G k z)
      (∏ i : ι, Real.exp (|t i| * |z| + (t i) ^ 2 / 2)) := fun z ↦
    (hasSum_and_summable_norm_prod_fintype
      (f := fun i n ↦ Polynomial.aeval |z| (absHermite n) * |t i| ^ n / (n.factorial : ℝ))
      (fun i ↦ by
        simpa [mul_comm |t i| |z|, sq_abs] using hasSum_absHermite_generating_function |z| |t i|)
      (fun i ↦ (hasSum_absHermite_generating_function |z| |t i|).summable.congr fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
          (mul_nonneg (aeval_absHermite_nonneg n (abs_nonneg _)) (by positivity))
          (Nat.cast_nonneg _))])).1
  have hF_hasSum : ∀ z : ℝ, HasSum (fun k ↦ F k z)
      (∏ i : ι, Real.exp (t i * z - (t i) ^ 2 / 2)) := fun z ↦
    (hasSum_and_summable_norm_prod_fintype
      (f := fun i n ↦ Polynomial.aeval z (Polynomial.hermite n) * (t i) ^ n / (n.factorial : ℝ))
      (fun i ↦ by
        simpa [mul_comm (t i) z] using hasSum_hermite_generating_function_real z (t i))
      (fun i ↦ (hasSum_absHermite_generating_function |z| |t i|).summable.of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun n ↦ by
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
          gcongr; exact abs_aeval_hermite_le n z)).1
  have hF_le_G : ∀ k z, ‖F k z‖ ≤ G k z := fun k z ↦ by
    rw [Real.norm_eq_abs, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    gcongr; exact abs_aeval_hermite_le (k i) z
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) (gaussianReal 0 1) := fun k ↦
    (continuous_finsetProd Finset.univ fun i _ ↦
      (((continuous_aeval_int_poly _).mul_const _).div_const _)).aestronglyMeasurable
  have hG_int : Integrable (fun z : ℝ ↦ ∑' k, G k z) (gaussianReal 0 1) := by
    have hsum_eq : (fun z : ℝ ↦ ∑' k, G k z) = fun z : ℝ ↦
        Real.exp (∑ i : ι, (t i) ^ 2 / 2) * Real.exp ((∑ i : ι, |t i|) * |z|) := by
      ext z; rw [(hG_hasSum z).tsum_eq, ← Real.exp_sum, ← Real.exp_add]
      congr 1; simp only [Finset.sum_add_distrib, Finset.sum_mul]; ring
    have hexp_abs : Integrable (fun z : ℝ ↦ Real.exp ((∑ i : ι, |t i|) * |z|))
        (gaussianReal 0 1) :=
      integrable_exp_mul_abs (X := fun z : ℝ ↦ z) (t := ∑ i : ι, |t i|)
        (integrable_exp_mul_gaussianReal _) (integrable_exp_mul_gaussianReal _)
    rw [hsum_eq]; exact hexp_abs.const_mul _
  have hdom := hasSum_integral_of_dominated_convergence G hF_meas
    (fun k ↦ Filter.Eventually.of_forall (hF_le_G k))
    (Filter.Eventually.of_forall fun z ↦ (hG_hasSum z).summable)
    hG_int (Filter.Eventually.of_forall hF_hasSum)
  have hLHS : ∀ k : ι → ℕ, ∫ z : ℝ, F k z ∂(gaussianReal 0 1) =
      hermiteProdMoment k * ∏ i : ι, (t i) ^ (k i) / ((k i).factorial : ℝ) := fun k ↦ by
    have hsplit : F k = fun z : ℝ ↦
        (∏ i : ι, (t i) ^ (k i) / ((k i).factorial : ℝ)) *
          ∏ i : ι, Polynomial.aeval z (Polynomial.hermite (k i)) := by
      ext z; simp only [F, Finset.prod_div_distrib, Finset.prod_mul_distrib]; ring
    rw [hsplit, integral_const_mul, hermiteProdMoment_apply, mul_comm]
  have hRHS : ∫ z : ℝ, (∏ i : ι, Real.exp (t i * z - (t i) ^ 2 / 2)) ∂(gaussianReal 0 1) =
      Real.exp ((∑ i : ι, t i) ^ 2 / 2 - (∑ i : ι, (t i) ^ 2) / 2) := by
    have hprod_eq : (fun z : ℝ ↦ ∏ i : ι, Real.exp (t i * z - (t i) ^ 2 / 2)) =
        fun z : ℝ ↦ Real.exp (-(∑ i : ι, (t i) ^ 2 / 2)) *
          Real.exp ((∑ i : ι, t i) * z) := by
      ext z; rw [← Real.exp_sum, ← Real.exp_add]; congr 1
      simp only [Finset.sum_sub_distrib, Finset.sum_mul]; ring
    have hmgf : ∫ z : ℝ, Real.exp ((∑ i : ι, t i) * z) ∂(gaussianReal 0 1) =
        Real.exp ((∑ i : ι, t i) ^ 2 / 2) := by
      simpa only [mgf, zero_mul, NNReal.coe_one, one_mul, zero_add] using
        mgf_gaussianReal (μ := (0 : ℝ)) (v := 1) (X := fun z : ℝ ↦ z)
          (p := gaussianReal 0 1) (by simp) (∑ i : ι, t i)
    rw [hprod_eq, integral_const_mul, hmgf, ← Real.exp_add, ← Finset.sum_div]
    congr 1; ring
  rw [hRHS] at hdom
  exact hdom.congr_fun fun k ↦ (hLHS k).symm

end GeneratingFunction

/-! ### 3. Vanishing criteria -/

section VanishingCriteria

private lemma memLp_two_aeval_hermite (n : ℕ) :
    MemLp (fun z : ℝ ↦ Polynomial.aeval z (Polynomial.hermite n)) 2 (gaussianReal 0 1) := by
  simpa only [TauCeti.eval_hermiteℝ] using
    TauCeti.memLp_two_eval_gaussianReal 0 1 (TauCeti.hermiteℝ n)

private lemma integrable_aeval_hermite_mul (n m : ℕ) :
    Integrable (fun z : ℝ ↦ Polynomial.aeval z (Polynomial.hermite n) *
      Polynomial.aeval z (Polynomial.hermite m)) (gaussianReal 0 1) :=
  (memLp_two_aeval_hermite n).integrable_mul (memLp_two_aeval_hermite m)

private lemma integral_pow_mul_hermite_gaussianReal_of_lt {r m : ℕ} (hr : r < m) :
    ∫ z : ℝ, z ^ r * Polynomial.aeval z (Polynomial.hermite m) ∂(gaussianReal 0 1) = 0 := by
  have hexp : (fun z : ℝ ↦ z ^ r * Polynomial.aeval z (Polynomial.hermite m)) =
      fun z : ℝ ↦ ∑ s ∈ Finset.range (r / 2 + 1),
        ((r.choose (2 * s) * (2 * s - 1)‼ : ℝ)) *
          (Polynomial.aeval z (Polynomial.hermite (r - 2 * s)) *
            Polynomial.aeval z (Polynomial.hermite m)) := by
    ext z; rw [PaperLib.Polynomial.pow_eq_sum_aeval_hermite r z, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun s _ ↦ (integrable_aeval_hermite_mul (r - 2 * s) m).const_mul _]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [integral_const_mul, TauCeti.integral_hermite_mul_hermite_gaussianReal,
    ite_eq_right (by omega : r - 2 * s ≠ m), mul_zero]

private lemma integral_aeval_mul_hermite_gaussianReal_of_natDegree_lt
    (P : Polynomial ℤ) {m : ℕ} (hP : P.natDegree < m) :
    ∫ z : ℝ, Polynomial.aeval z P * Polynomial.aeval z (Polynomial.hermite m)
      ∂(gaussianReal 0 1) = 0 := by
  have hexp : (fun z : ℝ ↦ Polynomial.aeval z P * Polynomial.aeval z (Polynomial.hermite m)) =
      fun z : ℝ ↦ ∑ r ∈ Finset.range m,
        ((P.coeff r : ℝ)) * (z ^ r * Polynomial.aeval z (Polynomial.hermite m)) := by
    ext z; rw [Polynomial.aeval_eq_sum_range' hP, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [zsmul_eq_mul]; ring
  have hmem_pow : ∀ r : ℕ, MemLp (fun z : ℝ ↦ z ^ r) 2 (gaussianReal 0 1) := fun r ↦ by
    simpa using TauCeti.memLp_two_eval_gaussianReal 0 1 (Polynomial.X ^ r)
  have hint_r : ∀ r : ℕ,
      Integrable
        (fun z : ℝ ↦ (P.coeff r : ℝ) * (z ^ r * Polynomial.aeval z (Polynomial.hermite m)))
        (gaussianReal 0 1) := fun r ↦
    (((hmem_pow r).integrable_mul (memLp_two_aeval_hermite m)).const_mul _).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hexp, integral_finsetSum _ fun r _ ↦ hint_r r]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  rw [integral_const_mul, integral_pow_mul_hermite_gaussianReal_of_lt hr, mul_zero]

/-- **Parity vanishing criterion**: whenever the total degree `∑ i, k i` is odd,
`PaperLib.ProbabilityTheory.hermiteProdMoment k = 0`. -/
theorem hermiteProdMoment_eq_zero_of_odd {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (hk : Odd (∑ i : ι, k i)) : hermiteProdMoment k = 0 := by
  let f : ℝ → ℝ := fun z ↦ ∏ i : ι, Polynomial.aeval z (Polynomial.hermite (k i))
  have hodd : ∀ z : ℝ, f (-z) = -f z := fun z ↦ by
    simp only [f, Polynomial.hermite_aeval_neg, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hk.neg_one_pow, neg_one_mul]
  have hcont : Continuous f :=
    continuous_finsetProd Finset.univ fun i _ ↦
      continuous_aeval_int_poly (Polynomial.hermite (k i))
  have hmap : (gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  have hint : ∫ z : ℝ, f z ∂(gaussianReal 0 1) = -∫ z : ℝ, f z ∂(gaussianReal 0 1) := by
    calc ∫ z : ℝ, f z ∂(gaussianReal 0 1)
      _ = ∫ z : ℝ, f z ∂((gaussianReal 0 1).map (fun z : ℝ ↦ -z)) := by rw [hmap]
      _ = ∫ z : ℝ, f (-z) ∂(gaussianReal 0 1) :=
          integral_map (by fun_prop) hcont.aestronglyMeasurable
      _ = ∫ z : ℝ, -f z ∂(gaussianReal 0 1) := by simp_rw [hodd]
      _ = -∫ z : ℝ, f z ∂(gaussianReal 0 1) := integral_neg f
  rw [hermiteProdMoment_apply]; change ∫ z : ℝ, f z ∂(gaussianReal 0 1) = 0; linarith

/-- **Degree-dominance vanishing criterion**: if some index `i` satisfies
`∑ j ∈ Finset.univ.erase i, k j < k i`, then
`PaperLib.ProbabilityTheory.hermiteProdMoment k = 0`. -/
theorem hermiteProdMoment_eq_zero_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ι → ℕ} (h : ∃ i : ι, ∑ j ∈ Finset.univ.erase i, k j < k i) :
    hermiteProdMoment k = 0 := by
  obtain ⟨i, hi⟩ := h
  let P : Polynomial ℤ := ∏ j ∈ Finset.univ.erase i, Polynomial.hermite (k j)
  have hdeg : P.natDegree < k i := by
    calc P.natDegree
      _ ≤ ∑ j ∈ Finset.univ.erase i, (Polynomial.hermite (k j)).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ = ∑ j ∈ Finset.univ.erase i, k j := by simp [Polynomial.natDegree_hermite]
      _ < k i := hi
  have hprod : (fun z : ℝ ↦ ∏ j : ι, Polynomial.aeval z (Polynomial.hermite (k j))) =
      fun z : ℝ ↦ Polynomial.aeval z P * Polynomial.aeval z (Polynomial.hermite (k i)) := by
    ext z; rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i), map_prod]
  rw [hermiteProdMoment_apply, hprod]
  exact integral_aeval_mul_hermite_gaussianReal_of_natDegree_lt P hdeg

end VanishingCriteria

/-! ### 4. Closed-form low-arity formulas and OEIS A002893 / A087457 sequences -/

section LowArityAndOEIS

/-- **Arity-1 evaluation**: `hermiteProdMoment k` equals `1` if `k 0 = 0` and `0` otherwise. -/
theorem hermiteProdMoment_fin1 (k : Fin 1 → ℕ) :
    hermiteProdMoment k = if k 0 = 0 then 1 else 0 :=
  hermiteProdMoment_unique k

/-- **Arity-2 evaluation**: `hermiteProdMoment k` equals `(k 0)!` if `k 0 = k 1` and `0`
otherwise. -/
theorem hermiteProdMoment_fin2 (k : Fin 2 → ℕ) :
    hermiteProdMoment k = if k 0 = k 1 then ((k 0).factorial : ℝ) else 0 := by
  rw [hermiteProdMoment_apply]
  simp only [Fin.prod_univ_two]
  rw [TauCeti.integral_hermite_mul_hermite_gaussianReal]
  split_ifs with h <;> simp [h]

/-- **Arity-3 closed-form evaluation**: for `n, m, k : ℕ` with `s = (n + m + k) / 2`,
`hermiteProdMoment ![n, m, k]` equals `(n! m! k!) / ((s - n)! (s - m)! (s - k)!)` when
`n + m + k` is even and `n, m, k` satisfy the triangle inequalities, and `0` otherwise. -/
theorem hermiteProdMoment_fin3 (n m k : ℕ) :
    let s := (n + m + k) / 2
    hermiteProdMoment ![n, m, k] =
      if Even (n + m + k) ∧ n ≤ m + k ∧ m ≤ n + k ∧ k ≤ n + m then
        ((n ! * m ! * k ! : ℕ) : ℝ) / (((s - n)! * (s - m)! * (s - k)! : ℕ) : ℝ)
      else 0 := by
  intro s
  have hprod : (fun z : ℝ ↦ ∏ i : Fin 3, Polynomial.aeval z (Polynomial.hermite (![n, m, k] i))) =
      fun z : ℝ ↦ ∑ j ∈ Finset.range (min n m + 1),
        ((n.choose j * m.choose j * j ! : ℝ)) *
          (Polynomial.aeval z (Polynomial.hermite (n + m - 2 * j)) *
            Polynomial.aeval z (Polynomial.hermite k)) := by
    ext z
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [PaperLib.Polynomial.aeval_hermite_mul_hermite n m z, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hermiteProdMoment_apply, hprod, integral_finsetSum _ fun j _ ↦
    (integrable_aeval_hermite_mul (n + m - 2 * j) k).const_mul _]
  simp_rw [integral_const_mul, TauCeti.integral_hermite_mul_hermite_gaussianReal]
  by_cases hcond : Even (n + m + k) ∧ n ≤ m + k ∧ m ≤ n + k ∧ k ≤ n + m
  · rw [ite_eq_left hcond]
    obtain ⟨heven, h1, h2, h3⟩ := hcond
    have h2s : 2 * s = n + m + k := by obtain ⟨t, ht⟩ := heven; dsimp only [s]; omega
    have hsk_mem : s - k ∈ Finset.range (min n m + 1) := by rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (s - k)
      (fun j hj hne ↦ by
        rw [Finset.mem_range] at hj
        rw [ite_eq_right (by omega : n + m - 2 * j ≠ k), mul_zero])
      (fun h ↦ absurd hsk_mem h)]
    have hmatch : n + m - 2 * (s - k) = k := by omega
    rw [ite_eq_left hmatch]
    have hcn : n.choose (s - k) * (s - k)! * (s - m)! = n ! := by
      have hc := Nat.choose_mul_factorial_mul_factorial (by omega : s - k ≤ n)
      rwa [show n - (s - k) = s - m by omega] at hc
    have hcm : m.choose (s - k) * (s - k)! * (s - n)! = m ! := by
      have hc := Nat.choose_mul_factorial_mul_factorial (by omega : s - k ≤ m)
      rwa [show m - (s - k) = s - n by omega] at hc
    have hden_ne : (((s - n)! * (s - m)! * (s - k)! : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        (Nat.factorial_pos _)).ne'
    rw [eq_div_iff hden_ne]
    exact_mod_cast calc
      n.choose (s - k) * m.choose (s - k) * (s - k)! * k ! *
          ((s - n)! * (s - m)! * (s - k)!)
        = (n.choose (s - k) * (s - k)! * (s - m)!) *
            (m.choose (s - k) * (s - k)! * (s - n)!) * k ! := by ring
      _ = n ! * m ! * k ! := by rw [hcn, hcm]
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hne : n + m - 2 * j ≠ k := by
      intro heq
      have heven : Even (n + m + k) := ⟨n + m - j, by omega⟩
      exact hcond ⟨heven, by omega, by omega, by omega⟩
    rw [ite_eq_right hne, mul_zero]

/-- **Arity-4 ordered closed-form evaluation**: for `j ≤ k ≤ m ≤ n`,
`hermiteProdMoment ![n, m, k, j]` vanishes when `n + m + k + j` is odd and otherwise equals the
Feldheim convolution sum over `s ∈ Finset.range (j + 1)`. -/
theorem hermiteProdMoment_fin4_of_le {n m k j : ℕ} (hjk : j ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    hermiteProdMoment ![n, m, k, j] =
      if Even (n + m + k + j) then
        ∑ s ∈ Finset.range (j + 1),
          (n.choose (s + (n + m - j - k) / 2) : ℝ) *
            (m.choose (s + (n + m - j - k) / 2) : ℝ) *
            (k.choose s : ℝ) * (j.choose s : ℝ) * (s ! : ℝ) *
            (((s + (n + m - j - k) / 2)! : ℕ) : ℝ) *
            (((k + j - 2 * s)! : ℕ) : ℝ)
      else 0 := by
  have hprod : (fun z : ℝ ↦
      ∏ i : Fin 4, Polynomial.aeval z (Polynomial.hermite (![n, m, k, j] i))) =
      fun z : ℝ ↦ ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (j + 1),
        ((n.choose r * m.choose r * r ! : ℝ)) * ((k.choose s * j.choose s * s ! : ℝ)) *
          (Polynomial.aeval z (Polynomial.hermite (n + m - 2 * r)) *
            Polynomial.aeval z (Polynomial.hermite (k + j - 2 * s))) := by
    ext z
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show Polynomial.aeval z (Polynomial.hermite n) * Polynomial.aeval z (Polynomial.hermite m) *
        Polynomial.aeval z (Polynomial.hermite k) * Polynomial.aeval z (Polynomial.hermite j) =
      (Polynomial.aeval z (Polynomial.hermite n) * Polynomial.aeval z (Polynomial.hermite m)) *
        (Polynomial.aeval z (Polynomial.hermite k) * Polynomial.aeval z (Polynomial.hermite j)) by
      ring, PaperLib.Polynomial.aeval_hermite_mul_hermite n m z,
      PaperLib.Polynomial.aeval_hermite_mul_hermite k j z,
      min_eq_right hmn, min_eq_right hjk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hermiteProdMoment_apply, hprod, integral_finsetSum _ fun r _ ↦
    integrable_finsetSum _ fun s _ ↦
      (integrable_aeval_hermite_mul (n + m - 2 * r) (k + j - 2 * s)).const_mul _]
  simp_rw [integral_finsetSum _ fun s _ ↦
    (integrable_aeval_hermite_mul _ (k + j - 2 * s)).const_mul _, integral_const_mul,
    TauCeti.integral_hermite_mul_hermite_gaussianReal]
  rw [Finset.sum_comm]
  by_cases heven : Even (n + m + k + j)
  · rw [ite_eq_left heven]
    let d : ℕ := (n + m - j - k) / 2
    have h2d : 2 * d = n + m - j - k := by obtain ⟨t, ht⟩ := heven; dsimp only [d]; omega
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    by_cases hle : s + d ≤ m
    · have hmem : s + d ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (s + d)
        (fun r hr hne ↦ by
          rw [Finset.mem_range] at hr
          rw [ite_eq_right (by omega : n + m - 2 * r ≠ k + j - 2 * s), mul_zero])
        (fun h ↦ absurd hmem h)]
      rw [ite_eq_left (by omega : n + m - 2 * (s + d) = k + j - 2 * s)]
      dsimp only [d]; ring
    · have hzero : ∑ r ∈ Finset.range (m + 1),
          (n.choose r : ℝ) * (m.choose r : ℝ) * (r ! : ℝ) *
            ((k.choose s : ℝ) * (j.choose s : ℝ) * (s ! : ℝ)) *
            (if n + m - 2 * r = k + j - 2 * s then ((k + j - 2 * s)! : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          rw [Finset.mem_range] at hr
          rw [ite_eq_right (by omega : n + m - 2 * r ≠ k + j - 2 * s), mul_zero]
      rw [hzero, Nat.choose_eq_zero_of_lt (by omega : m < s + d), Nat.cast_zero, mul_zero,
        zero_mul, zero_mul, zero_mul, zero_mul, zero_mul]
  · rw [ite_eq_right heven]
    refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_range] at hs hr
    have hne : n + m - 2 * r ≠ k + j - 2 * s := by
      intro heq
      exact heven ⟨r + k + j - s, by omega⟩
    rw [ite_eq_right hne, mul_zero]

/-- **OEIS A002893 diagonal fourth-moment sequence**:
`hermiteProdMoment ![n, n, n, n] / (n!)^2 = ∑ j = 0..n, C(n, j)^2 * C(2j, j)`. -/
theorem hermiteProdMoment_four_diag_div_factorial_sq (n : ℕ) :
    hermiteProdMoment ![n, n, n, n] / ((n ! : ℝ) ^ 2) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2 * ((2 * j).choose j : ℝ) := by
  have hev : Even (n + n + n + n) := ⟨n + n, by omega⟩
  rw [hermiteProdMoment_fin4_of_le le_rfl le_rfl le_rfl, ite_eq_left hev,
    show (n + n - n - n) / 2 = 0 by omega, Finset.sum_div]
  conv_rhs => rw [← Finset.sum_range_reflect _ (n + 1)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_range] at hs
  have hle : s ≤ n := by omega
  have hns : n + 1 - 1 - s = n - s := by omega
  have hchoose_n : (n.choose s : ℝ) * (s ! : ℝ) * ((n - s)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hchoose_2 : ((2 * (n - s)).choose (n - s) : ℝ) * ((n - s)! : ℝ) * ((n - s)! : ℝ) =
      ((2 * (n - s))! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n - s ≤ 2 * (n - s))
    rw [show 2 * (n - s) - (n - s) = n - s by omega] at h
    exact_mod_cast h
  have hsymm : (n.choose (n - s) : ℝ) = (n.choose s : ℝ) := by exact_mod_cast Nat.choose_symm hle
  have hfac_n : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [Nat.add_zero, hns, hsymm, show n + n - 2 * s = 2 * (n - s) by omega]
  rw [div_eq_iff (pow_ne_zero 2 hfac_n)]
  calc (n.choose s : ℝ) * (n.choose s : ℝ) * (n.choose s : ℝ) * (n.choose s : ℝ) *
        (s ! : ℝ) * (s ! : ℝ) * ((2 * (n - s))! : ℝ)
    _ = (n.choose s : ℝ) ^ 2 * ((n.choose s : ℝ) * (s ! : ℝ)) ^ 2 *
          (((2 * (n - s)).choose (n - s) : ℝ) * ((n - s)! : ℝ) * ((n - s)! : ℝ)) := by
          rw [hchoose_2]; ring
    _ = (n.choose s : ℝ) ^ 2 * ((n.choose s : ℝ) * (s ! : ℝ) * ((n - s)! : ℝ)) ^ 2 *
          ((2 * (n - s)).choose (n - s) : ℝ) := by ring
    _ = (n.choose s : ℝ) ^ 2 * ((2 * (n - s)).choose (n - s) : ℝ) * (n ! : ℝ) ^ 2 := by
          rw [hchoose_n]; ring

/-- **OEIS A087457 step-diagonal fourth-moment sequence**:
`hermiteProdMoment ![n + 1, n + 1, n, n] / ((n + 1)! * n!) =
∑ j = 0..n, C(n + 1, j) * C(n, j) * C(2j, j)`. -/
theorem hermiteProdMoment_four_step_diag_div_factorial (n : ℕ) :
    hermiteProdMoment ![n + 1, n + 1, n, n] / (((n + 1)! : ℝ) * (n ! : ℝ)) =
      ∑ j ∈ Finset.range (n + 1),
        ((n + 1).choose j : ℝ) * (n.choose j : ℝ) * ((2 * j).choose j : ℝ) := by
  have hev : Even ((n + 1) + (n + 1) + n + n) := ⟨2 * n + 1, by omega⟩
  rw [hermiteProdMoment_fin4_of_le le_rfl (Nat.le_succ n) le_rfl, ite_eq_left hev,
    show (n + 1 + (n + 1) - n - n) / 2 = 1 by omega, Finset.sum_div]
  conv_rhs => rw [← Finset.sum_range_reflect _ (n + 1)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_range] at hs
  have hle : s ≤ n := by omega
  have hns : n + 1 - 1 - s = n - s := by omega
  have hchoose_n1 : ((n + 1).choose (s + 1) : ℝ) * ((s + 1)! : ℝ) * ((n - s)! : ℝ) =
      ((n + 1)! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : s + 1 ≤ n + 1)
    rw [show n + 1 - (s + 1) = n - s by omega] at h
    exact_mod_cast h
  have hchoose_n : (n.choose s : ℝ) * (s ! : ℝ) * ((n - s)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hchoose_2 : ((2 * (n - s)).choose (n - s) : ℝ) * ((n - s)! : ℝ) * ((n - s)! : ℝ) =
      ((2 * (n - s))! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n - s ≤ 2 * (n - s))
    rw [show 2 * (n - s) - (n - s) = n - s by omega] at h
    exact_mod_cast h
  have hsymm1 : ((n + 1).choose (n - s) : ℝ) = ((n + 1).choose (s + 1) : ℝ) := by
    have h := Nat.choose_symm (by omega : s + 1 ≤ n + 1)
    rw [show n + 1 - (s + 1) = n - s by omega] at h
    exact_mod_cast h
  have hsymm2 : (n.choose (n - s) : ℝ) = (n.choose s : ℝ) := by exact_mod_cast Nat.choose_symm hle
  have hden_ne : ((n + 1)! : ℝ) * (n ! : ℝ) ≠ 0 := by positivity
  simp only [hns, hsymm1, hsymm2, show n + n - 2 * s = 2 * (n - s) by omega]
  rw [div_eq_iff hden_ne]
  calc ((n + 1).choose (s + 1) : ℝ) * ((n + 1).choose (s + 1) : ℝ) *
        (n.choose s : ℝ) * (n.choose s : ℝ) * (s ! : ℝ) * ((s + 1)! : ℝ) *
        ((2 * (n - s))! : ℝ)
    _ = ((n + 1).choose (s + 1) : ℝ) * (n.choose s : ℝ) *
          (((n + 1).choose (s + 1) : ℝ) * ((s + 1)! : ℝ)) *
          ((n.choose s : ℝ) * (s ! : ℝ)) *
          (((2 * (n - s)).choose (n - s) : ℝ) * ((n - s)! : ℝ) * ((n - s)! : ℝ)) := by
          rw [hchoose_2]; ring
    _ = ((n + 1).choose (s + 1) : ℝ) * (n.choose s : ℝ) *
          (((n + 1).choose (s + 1) : ℝ) * ((s + 1)! : ℝ) * ((n - s)! : ℝ)) *
          ((n.choose s : ℝ) * (s ! : ℝ) * ((n - s)! : ℝ)) *
          ((2 * (n - s)).choose (n - s) : ℝ) := by ring
    _ = ((n + 1).choose (s + 1) : ℝ) * (n.choose s : ℝ) *
          ((2 * (n - s)).choose (n - s) : ℝ) * (((n + 1)! : ℝ) * (n ! : ℝ)) := by
          rw [hchoose_n1, hchoose_n]; ring

end LowArityAndOEIS

/-! ### 5. Concrete low-degree evaluations -/

section ConcreteEvaluations

/-- Concrete evaluation: `hermiteProdMoment ![2, 2, 2] = 8`. -/
theorem hermiteProdMoment_two_two_two : hermiteProdMoment ![2, 2, 2] = 8 := by
  rw [hermiteProdMoment_fin3]
  have hcond : Even (2 + 2 + 2) ∧ 2 ≤ 2 + 2 ∧ 2 ≤ 2 + 2 ∧ 2 ≤ 2 + 2 := ⟨⟨3, rfl⟩, by decide⟩
  rw [ite_eq_left hcond]
  norm_num [Nat.factorial]

/-- Concrete evaluation for OEIS A002893 at `n = 2`:
`hermiteProdMoment ![2, 2, 2, 2] / 4 = 15`. -/
theorem hermiteProdMoment_two_two_two_two_div_four :
    hermiteProdMoment ![2, 2, 2, 2] / 4 = 15 := by
  have h := hermiteProdMoment_four_diag_div_factorial_sq 2
  rw [show ((2 ! : ℝ) ^ 2) = 4 by norm_num [Nat.factorial]] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.choose]

/-- Concrete evaluation: `hermiteProdMoment ![2, 2, 2, 2] = 60`. -/
theorem hermiteProdMoment_two_two_two_two :
    hermiteProdMoment ![2, 2, 2, 2] = 60 := by
  linarith [hermiteProdMoment_two_two_two_two_div_four]

/-- Concrete evaluation for OEIS A087457 at `n = 2`:
`hermiteProdMoment ![3, 3, 2, 2] / 12 = 31`. -/
theorem hermiteProdMoment_three_three_two_two_div :
    hermiteProdMoment ![3, 3, 2, 2] / 12 = 31 := by
  have h := hermiteProdMoment_four_step_diag_div_factorial 2
  rw [show ((3 ! : ℝ) * (2 ! : ℝ)) = 12 by norm_num [Nat.factorial]] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.choose]

/-- Concrete odd-degree vanishing evaluation: `hermiteProdMoment ![1, 1, 1] = 0`. -/
theorem hermiteProdMoment_one_one_one : hermiteProdMoment ![1, 1, 1] = 0 :=
  hermiteProdMoment_eq_zero_of_odd
    (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; decide)

/-- Concrete degree-dominance vanishing evaluation: `hermiteProdMoment ![4, 1, 1] = 0`. -/
theorem hermiteProdMoment_four_one_one : hermiteProdMoment ![4, 1, 1] = 0 :=
  hermiteProdMoment_eq_zero_of_lt ⟨0, by decide⟩

end ConcreteEvaluations

end PaperLib.ProbabilityTheory
