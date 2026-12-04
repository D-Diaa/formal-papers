module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import PaperLib.Analysis.Polynomial.Markov
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Multivariate Markov Inequality on the Unit Cube, Coefficient Bounds, and Faà di Bruno Estimates

This module establishes three analytical tools for real polynomials and smooth compositions on
cubes and intervals:

1. **Multivariate Markov inequality on $[0, 1]^n$**: formal iterated partial derivatives
   `MvPolynomial.iteratedPDeriv`, the partial-derivative Markov bound
   `MvPolynomial.abs_eval_iteratedPDeriv_le`, identification of `iteratedFDeriv ℝ j` with a finite
   sum of `iteratedPDeriv` evaluations (`MvPolynomial.iteratedFDeriv_eval_euclidean_apply`), the
   multilinear operator-norm Markov bound `MvPolynomial.norm_iteratedFDeriv_eval_le` on
   $[0, 1]^n$, and vanishing above the total degree
   (`MvPolynomial.iteratedFDeriv_eval_eq_zero_of_totalDegree_lt`).
2. **Univariate and multivariate coefficient bounds on $[0, 1]$ and $[0, 1]^N$**: an elementary
   Chebyshev-expansion bound on $[-1, 1]$ and $[0, 1]$ yielding
   $|p_k| \le (8 e)^d \|p\|_{[0, 1]}$ (`Polynomial.abs_coeff_le_eight_mul_exp_one_pow_mul`),
   iterated coordinate-by-coordinate to
   $|P_e| \le (8 e)^{d N} \|P\|_{[0, 1]^N}$ (`MvPolynomial.abs_coeff_le_eight_mul_exp_one_pow_mul`).
3. **Faà di Bruno combinatorial identity and norm inequality**: the exact factorial identity
   $\sum_{c \in \mathrm{OrderedFinpartition}(k)} |c|! \prod_i (\mathrm{partSize}_c(i))! =
   k! \cdot 2^{k - 1}$ (`OrderedFinpartition.sum_length_factorial_mul_prod_partSize_factorial`,
   and its real divided form
   `OrderedFinpartition.sum_length_factorial_mul_prod_partSize_factorial_div`), together with the
   one-dimensional domain Faà di Bruno norm inequality `norm_iteratedDerivWithin_vcomp_le` and
   scalar specialization `abs_iteratedDerivWithin_vcomp_le`.

## Main declarations

* `MvPolynomial.iteratedPDeriv`, `MvPolynomial.iteratedPDeriv_zero`,
  `MvPolynomial.iteratedPDeriv_succ`, `MvPolynomial.totalDegree_iteratedPDeriv_le`,
  `MvPolynomial.iteratedPDeriv_eq_zero_of_totalDegree_lt`,
  `MvPolynomial.abs_eval_iteratedPDeriv_le`, `MvPolynomial.iteratedFDeriv_eval_euclidean_apply`,
  `MvPolynomial.norm_iteratedFDeriv_eval_le`,
  `MvPolynomial.iteratedFDeriv_eval_eq_zero_of_totalDegree_lt`.
* `Polynomial.abs_coeff_le_eight_mul_exp_one_pow_mul`,
  `MvPolynomial.abs_coeff_le_eight_mul_exp_one_pow_mul`.
* `OrderedFinpartition.sum_length_factorial_mul_prod_partSize_factorial`,
  `OrderedFinpartition.sum_length_factorial_mul_prod_partSize_factorial_div`,
  `norm_iteratedDerivWithin_vcomp_le`, `abs_iteratedDerivWithin_vcomp_le`.
-/

@[expose] public section

open scoped Polynomial

/-! ### Section 1: Iterated Partial Derivatives and Multivariate Markov Inequality on $[0, 1]^n$ -/

namespace MvPolynomial

section IteratedPDeriv

variable {σ R : Type*} [CommSemiring R]

/-- Iterated formal partial derivative of a multivariate polynomial `p` along a finite tuple of
variable indices `idx : Fin j → σ`, differentiating sequentially by `idx 0, …, idx (j - 1)`. -/
noncomputable def iteratedPDeriv : ∀ {j : ℕ}, (Fin j → σ) → MvPolynomial σ R → MvPolynomial σ R
  | 0, _, p => p
  | _ + 1, idx, p => pderiv (idx 0) (iteratedPDeriv (Fin.tail idx) p)

/-- Definitional equation for `iteratedPDeriv` at order `0`. -/
@[simp, grind =]
theorem iteratedPDeriv_zero (idx : Fin 0 → σ) (p : MvPolynomial σ R) :
    iteratedPDeriv idx p = p := rfl

/-- Definitional recursion for `iteratedPDeriv` at order `j + 1`. -/
@[simp, grind =]
theorem iteratedPDeriv_succ {j : ℕ} (idx : Fin (j + 1) → σ) (p : MvPolynomial σ R) :
    iteratedPDeriv idx p = pderiv (idx 0) (iteratedPDeriv (Fin.tail idx) p) := rfl

@[simp]
theorem iteratedPDeriv_zero_poly {j : ℕ} (idx : Fin j → σ) :
    iteratedPDeriv idx (0 : MvPolynomial σ R) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [ih]

@[simp]
theorem iteratedPDeriv_add {j : ℕ} (idx : Fin j → σ) (p q : MvPolynomial σ R) :
    iteratedPDeriv idx (p + q) = iteratedPDeriv idx p + iteratedPDeriv idx q := by
  induction j with
  | zero => rfl
  | succ j ih => simp [ih]

private lemma totalDegree_pderiv_le_sub_one (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  refine Finset.sup_le fun s hs ↦ ?_
  rw [mem_support_iff, coeff_pderiv] at hs
  have hmem : s + Finsupp.single i 1 ∈ p.support :=
    mem_support_iff.mpr fun h0 ↦ hs (by simp [h0])
  have hle := le_totalDegree hmem
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl] at hle
  omega

/-- Taking `j` formal partial derivatives reduces the total degree by at least `j` (clamped at `0`).
-/
theorem totalDegree_iteratedPDeriv_le {j : ℕ} (idx : Fin j → σ) (p : MvPolynomial σ R) :
    (iteratedPDeriv idx p).totalDegree ≤ p.totalDegree - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc (iteratedPDeriv idx p).totalDegree
        ≤ (iteratedPDeriv (Fin.tail idx) p).totalDegree - 1 := totalDegree_pderiv_le_sub_one _ _
      _ ≤ (p.totalDegree - j) - 1 := Nat.sub_le_sub_right (ih (Fin.tail idx)) 1
      _ = p.totalDegree - (j + 1) := Nat.sub_sub p.totalDegree j 1

private lemma pderiv_eq_zero_of_totalDegree_eq_zero (i : σ) {p : MvPolynomial σ R}
    (hp : p.totalDegree = 0) : pderiv i p = 0 := by
  classical
  ext s
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hmem : s + Finsupp.single i 1 ∈ p.support
  · have hle := le_totalDegree hmem
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl] at hle
    omega
  · rw [notMem_support_iff.mp hmem, zero_mul]

/-- Any formal iterated partial derivative of order strictly exceeding `p.totalDegree` vanishes. -/
theorem iteratedPDeriv_eq_zero_of_totalDegree_lt {j : ℕ} (idx : Fin j → σ)
    {p : MvPolynomial σ R} (hdeg : p.totalDegree < j) :
    iteratedPDeriv idx p = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [iteratedPDeriv_succ]
    by_cases hlt : p.totalDegree < j
    · rw [ih (Fin.tail idx) hlt, map_zero]
    · exact pderiv_eq_zero_of_totalDegree_eq_zero (idx 0)
        (by have := totalDegree_iteratedPDeriv_le (Fin.tail idx) p; omega)

end IteratedPDeriv

section CubeMarkov

private lemma eval_coordinateSlice {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (i : Fin n) (t : ℝ) :
    (aeval (Function.update (fun k ↦ Polynomial.C (x k)) i Polynomial.X) p).eval t =
      eval (Function.update x i t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => by_cases hki : k = i <;> [ (subst hki; simp [hp]); simp [hp, hki] ]

private lemma derivative_coordinateSlice {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (i : Fin n) :
    (aeval (Function.update (fun k ↦ Polynomial.C (x k)) i Polynomial.X) p).derivative =
      aeval (Function.update (fun k ↦ Polynomial.C (x k)) i Polynomial.X) (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    by_cases hki : k = i
    · subst hki; simp [hp]; ring
    · simp [hki, hp]; ring

private lemma natDegree_coordinateSlice_le {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (i : Fin n) :
    (aeval (Function.update (fun k ↦ Polynomial.C (x k)) i Polynomial.X) p).natDegree ≤
      p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ k ∈ s.support,
          (Function.update (fun k ↦ Polynomial.C (x k)) i Polynomial.X k ^ s k).natDegree
      ≤ ∑ k ∈ s.support, s k := Finset.sum_le_sum fun k _ ↦ Polynomial.natDegree_pow_le.trans
        (by by_cases hki : k = i <;> [ (subst hki; simp); simp [hki] ])
    _ ≤ p.totalDegree := le_totalDegree hs

private lemma abs_eval_pderiv_le_cube {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hdeg : p.totalDegree ≤ d) {M : ℝ}
    (hbnd : ∀ y : Fin n → ℝ, (∀ k, y k ∈ Set.Icc (0 : ℝ) 1) → |eval y p| ≤ M)
    (i : Fin n) {x : Fin n → ℝ} (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) :
    |eval x (pderiv i p)| ≤ 2 * (d : ℝ) ^ 2 * M := by
  let q : ℝ[X] := aeval (Function.update (fun k ↦ Polynomial.C (x k)) i Polynomial.X) p
  have hq_deg : ∀ k > d, q.coeff k = 0 := fun k hk ↦ Polynomial.coeff_eq_zero_of_natDegree_lt
    (((natDegree_coordinateSlice_le p x i).trans hdeg).trans_lt hk)
  have hq_bnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |q.eval t| ≤ M := fun t ht ↦ by
    rw [eval_coordinateSlice]
    exact hbnd _ fun k ↦ by
      by_cases hki : k = i <;> [ (subst hki; simpa using ht); simpa [hki] using hx k ]
  have hmk := Polynomial.abs_eval_derivative_le_two_mul_sq_div_sub_mul hq_deg
    (zero_lt_one : (0 : ℝ) < 1) hq_bnd (hx i)
  rw [sub_zero, div_one, derivative_coordinateSlice, eval_coordinateSlice, Function.update_eq_self]
    at hmk
  exact hmk

/-- **Multivariate partial-derivative Markov inequality on $[0, 1]^n$**: if `p` has total degree at
most `d` and $|p(y)| \le M$ on $[0, 1]^n$, then every `j`-th iterated partial derivative of `p`
satisfies $|(\partial^{\mathrm{idx}} p)(x)| \le (2 d^2)^j M$ for all $x \in [0, 1]^n$. -/
theorem abs_eval_iteratedPDeriv_le {n d j : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hdeg : p.totalDegree ≤ d) {M : ℝ}
    (hbnd : ∀ y : Fin n → ℝ, (∀ k, y k ∈ Set.Icc (0 : ℝ) 1) → |eval y p| ≤ M)
    (idx : Fin j → Fin n) {x : Fin n → ℝ} (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) :
    |eval x (iteratedPDeriv idx p)| ≤ (2 * (d : ℝ) ^ 2) ^ j * M := by
  induction j generalizing x with
  | zero => simpa using hbnd x hx
  | succ j ih =>
    rw [iteratedPDeriv_succ]
    have hdeg_tail : (iteratedPDeriv (Fin.tail idx) p).totalDegree ≤ d :=
      (totalDegree_iteratedPDeriv_le (Fin.tail idx) p).trans ((Nat.sub_le _ _).trans hdeg)
    have hstep := abs_eval_pderiv_le_cube hdeg_tail
      (fun y hy ↦ ih (Fin.tail idx) hy) (idx 0) hx
    calc |eval x (pderiv (idx 0) (iteratedPDeriv (Fin.tail idx) p))|
        ≤ 2 * (d : ℝ) ^ 2 * ((2 * (d : ℝ) ^ 2) ^ j * M) := hstep
      _ = (2 * (d : ℝ) ^ 2) ^ (j + 1) * M := by rw [pow_succ']; ring

private lemma differentiable_eval_euclidean {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ eval y p) := fun x ↦
  ((p.hasFDerivAt_eval (EuclideanSpace.equiv (Fin n) ℝ x)).comp x
    (EuclideanSpace.equiv (Fin n) ℝ).hasFDerivAt).differentiableAt

private lemma contDiff_eval_euclidean {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin n) ↦ eval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const (c := a)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hproj : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) :=
      ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).contDiff
    simpa only [eval_mul, eval_X] using hp.mul hproj

/-- Explicit multilinear expansion of the `j`-th iterated Fréchet derivative of a multivariate
polynomial on `EuclideanSpace ℝ (Fin n)` in terms of its formal iterated partial derivatives. -/
theorem iteratedFDeriv_eval_euclidean_apply {n : ℕ} (j : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (v : Fin j → EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ (Fin n) ↦ eval y p) x v =
      ∑ idx : Fin j → Fin n, eval x (iteratedPDeriv idx p) * ∏ r : Fin j, v r (idx r) := by
  induction j generalizing x with
  | zero =>
    rw [iteratedFDeriv_zero_apply]
    simp
  | succ j ih =>
    have hdiff : DifferentiableAt ℝ
        (iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ (Fin n) ↦ eval y p)) x :=
      ((contDiff_eval_euclidean p).differentiable_iteratedFDeriv (by simp)) x
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦
          iteratedFDeriv ℝ j (fun z : EuclideanSpace ℝ (Fin n) ↦ eval z p) y (Fin.tail v)) =
        fun y : EuclideanSpace ℝ (Fin n) ↦
          ∑ idx : Fin j → Fin n,
            (∏ r : Fin j, v (Fin.succ r) (idx r)) * eval y (iteratedPDeriv idx p) := by
      funext y
      rw [ih y (Fin.tail v)]
      refine Finset.sum_congr rfl fun idx _ ↦ by simp [Fin.tail, mul_comm]
    rw [hfun,
      fderiv_fun_sum (fun idx _ ↦ ((differentiable_eval_euclidean _).const_mul _).differentiableAt),
      sum_apply]
    have hterm : ∀ idx : Fin j → Fin n,
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
          (∏ r : Fin j, v (Fin.succ r) (idx r)) * eval y (iteratedPDeriv idx p)) x (v 0) =
        ∑ i : Fin n,
          eval x (pderiv i (iteratedPDeriv idx p)) *
            (v 0 i * ∏ r : Fin j, v (Fin.succ r) (idx r)) := fun idx ↦ by
      rw [fderiv_const_mul ((differentiable_eval_euclidean _).differentiableAt),
        smul_apply, smul_eq_mul, fderiv_eval_euclidean_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (j + 1) ↦ Fin n) _ _ fun p0 ↦ ?_
    rcases p0 with ⟨i, idx⟩
    simp only [Fin.consEquiv_apply, iteratedPDeriv_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.tail_cons, Fin.prod_univ_succ]

/-- The `j`-th iterated Fréchet derivative of a multivariate polynomial `p` vanishes whenever
`p.totalDegree < j`. -/
theorem iteratedFDeriv_eval_eq_zero_of_totalDegree_lt {n j : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hdeg : p.totalDegree < j) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ (Fin n) ↦ eval y p) x = 0 := by
  ext v
  rw [iteratedFDeriv_eval_euclidean_apply, zero_apply]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  rw [iteratedPDeriv_eq_zero_of_totalDegree_lt idx hdeg, map_zero, zero_mul]

/-- **Multivariate Markov operator-norm inequality on $[0, 1]^n$**: for `p` of total degree at most
`d` satisfying $|p(y)| \le M$ on $[0, 1]^n$, the `j`-th iterated Fréchet derivative at every
$x \in [0, 1]^n$ satisfies $\|d^j p(x)\| \le (2 n d^2)^j M$. -/
theorem norm_iteratedFDeriv_eval_le {n d j : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hdeg : p.totalDegree ≤ d) {M : ℝ}
    (hbnd : ∀ y : Fin n → ℝ, (∀ k, y k ∈ Set.Icc (0 : ℝ) 1) → |eval y p| ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) :
    ‖iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ (Fin n) ↦ eval y p) x‖ ≤
      (2 * (n : ℝ) * (d : ℝ) ^ 2) ^ j * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbnd x hx)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [Real.norm_eq_abs, iteratedFDeriv_eval_euclidean_apply]
  calc |∑ idx : Fin j → Fin n, eval x (iteratedPDeriv idx p) * ∏ r : Fin j, v r (idx r)|
      ≤ ∑ idx : Fin j → Fin n, |eval x (iteratedPDeriv idx p) * ∏ r : Fin j, v r (idx r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _idx : Fin j → Fin n, ((2 * (d : ℝ) ^ 2) ^ j * M * ∏ r : Fin j, ‖v r‖) := by
        refine Finset.sum_le_sum fun idx _ ↦ ?_
        rw [abs_mul, Finset.abs_prod]
        have hpd := abs_eval_iteratedPDeriv_le hdeg hbnd idx hx
        have hprod : ∏ r : Fin j, |v r (idx r)| ≤ ∏ r : Fin j, ‖v r‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v r) (idx r)
        exact mul_le_mul hpd hprod (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    _ = (n : ℝ) ^ j * ((2 * (d : ℝ) ^ 2) ^ j * M * ∏ r : Fin j, ‖v r‖) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; rfl
    _ = (2 * (n : ℝ) * (d : ℝ) ^ 2) ^ j * M * ∏ r : Fin j, ‖v r‖ := by
        rw [← mul_assoc, ← mul_assoc, ← mul_pow]; congr 2; ring

end CubeMarkov

end MvPolynomial

/-! ### Section 2: Univariate and Multivariate Polynomial Coefficient Bounds on $[0, 1]^N$ -/

namespace Polynomial

section UnitIntervalCoeffBound

private lemma integral_cos_int_mul_eq_zero (a : ℤ) (ha : (a : ℝ) ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((a : ℝ) * θ) = 0 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t ↦ Real.sin ((a : ℝ) * t) / (a : ℝ)) (Real.cos ((a : ℝ) * θ)) θ :=
    fun θ _ ↦ by
      have h1 : HasDerivAt (fun t ↦ (a : ℝ) * t) (a : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (a : ℝ)
      simpa [mul_div_cancel_right₀ _ ha] using ((Real.hasDerivAt_sin _).comp θ h1).div_const (a : ℝ)
  have hcont : Continuous (fun t : ℝ ↦ Real.cos ((a : ℝ) * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 Real.pi)]
  simp [Real.sin_int_mul_pi]

private lemma integral_cos_mul_cos_eq_zero {m k : ℕ} (hmk : m ≠ k) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * θ) * Real.cos ((k : ℝ) * θ) = 0 := by
  have hprod : ∀ θ : ℝ, Real.cos ((m : ℝ) * θ) * Real.cos ((k : ℝ) * θ) =
      (1 / 2 : ℝ) * (Real.cos ((((m : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ) +
        Real.cos ((((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ)) := fun θ ↦ by
    have h1 := Real.cos_add ((m : ℝ) * θ) ((k : ℝ) * θ)
    have h2 := Real.cos_sub ((m : ℝ) * θ) ((k : ℝ) * θ)
    push_cast
    rw [show ((m : ℝ) + (k : ℝ)) * θ = (m : ℝ) * θ + (k : ℝ) * θ by ring,
      show ((m : ℝ) - (k : ℝ)) * θ = (m : ℝ) * θ - (k : ℝ) * θ by ring]
    linarith
  have hmk_sub : (((m : ℤ) - (k : ℤ) : ℤ) : ℝ) ≠ 0 := by
    push_cast; exact sub_ne_zero.mpr (by exact_mod_cast hmk)
  have hmk_add : (((m : ℤ) + (k : ℤ) : ℤ) : ℝ) ≠ 0 := by
    have : 0 < m + k := by omega
    push_cast; exact_mod_cast this.ne'
  have hc : ∀ c : ℝ, IntervalIntegrable (fun θ : ℝ ↦ Real.cos (c * θ)) MeasureTheory.volume
      0 Real.pi := fun c ↦
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_congr fun θ _ ↦ hprod θ, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc _) (hc _),
    integral_cos_int_mul_eq_zero _ hmk_add, integral_cos_int_mul_eq_zero _ hmk_sub]
  ring

private lemma integral_cos_sq_eq (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) * Real.cos ((k : ℝ) * θ) =
      if k = 0 then Real.pi else Real.pi / 2 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have h2k : (((2 * (k : ℤ) : ℤ) : ℝ)) ≠ 0 := by
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      push_cast; positivity
    have hsq : ∀ θ : ℝ, Real.cos ((k : ℝ) * θ) * Real.cos ((k : ℝ) * θ) =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (((2 * (k : ℤ) : ℤ) : ℝ) * θ) := fun θ ↦ by
      have h := Real.cos_two_mul ((k : ℝ) * θ)
      push_cast
      rw [show 2 * (k : ℝ) * θ = 2 * ((k : ℝ) * θ) by ring, h]; ring
    have hc : Continuous (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (((2 * (k : ℤ) : ℤ) : ℝ) * θ)) :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_congr fun θ _ ↦ hsq θ,
      intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable 0 Real.pi),
      intervalIntegral.integral_const_mul, integral_cos_int_mul_eq_zero (2 * (k : ℤ)) h2k]
    simp; ring

private lemma abs_chebyshevReprCoeff_le {d : ℕ} {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLE ℝ d)
    {M : ℝ} (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |q.eval u| ≤ M) (k : Fin (d + 1)) :
    |Chebyshev.chebyshevReprCoeff d q hq k| ≤ if k.val = 0 then M else 2 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbnd 0 (by norm_num))
  have hint_eq : ∫ θ in (0 : ℝ)..Real.pi, q.eval (Real.cos θ) * Real.cos ((k.val : ℝ) * θ) =
      Chebyshev.chebyshevReprCoeff d q hq k * (if k.val = 0 then Real.pi else Real.pi / 2) := by
    have hfun : ∀ θ : ℝ, q.eval (Real.cos θ) * Real.cos ((k.val : ℝ) * θ) =
        ∑ i : Fin (d + 1), Chebyshev.chebyshevReprCoeff d q hq i *
          (Real.cos ((i.val : ℝ) * θ) * Real.cos ((k.val : ℝ) * θ)) := fun θ ↦ by
      rw [Chebyshev.eval_eq_sum_chebyshevReprCoeff_mul_eval_T hq (Real.cos θ), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by
        rw [Chebyshev.T_real_cos]; simp only [Int.cast_natCast, mul_assoc]
    rw [intervalIntegral.integral_congr fun θ _ ↦ hfun θ]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ ?_]
    · simp_rw [intervalIntegral.integral_const_mul]
      rw [Finset.sum_eq_single k (fun i _ hik ↦ by
        rw [integral_cos_mul_cos_eq_zero (Fin.val_ne_of_ne hik), mul_zero])
        (fun hk_not ↦ (hk_not (Finset.mem_univ k)).elim), integral_cos_sq_eq]
    · exact (continuous_const.mul
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable
        0 Real.pi
  have hnorm_le : |∫ θ in (0 : ℝ)..Real.pi, q.eval (Real.cos θ) * Real.cos ((k.val : ℝ) * θ)| ≤
      M * Real.pi := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi)
      (C := M) (f := fun θ ↦ q.eval (Real.cos θ) * Real.cos ((k.val : ℝ) * θ)) fun θ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hbnd _ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
          (Real.abs_cos_le_one _) (abs_nonneg _) hM0).trans_eq (mul_one M)
    simpa [Real.norm_eq_abs, abs_of_pos Real.pi_pos] using h1
  rw [hint_eq, abs_mul] at hnorm_le
  have hpi : 0 < Real.pi := Real.pi_pos
  split_ifs with hk0
  · simp only [hk0, ↓reduceIte, abs_of_pos hpi] at hnorm_le; nlinarith
  · simp only [hk0, ↓reduceIte, abs_of_pos (half_pos hpi)] at hnorm_le; nlinarith

private lemma sum_abs_coeff_add_le (p q : ℝ[X]) :
    ∑ k ∈ (p + q).support, |(p + q).coeff k| ≤
      (∑ i ∈ p.support, |p.coeff i|) + (∑ j ∈ q.support, |q.coeff j|) := by
  classical
  calc ∑ k ∈ (p + q).support, |(p + q).coeff k|
      ≤ ∑ k ∈ p.support ∪ q.support, |(p + q).coeff k| :=
        Finset.sum_le_sum_of_subset_of_nonneg Polynomial.support_add fun _ _ _ ↦ abs_nonneg _
    _ ≤ ∑ k ∈ p.support ∪ q.support, (|p.coeff k| + |q.coeff k|) :=
        Finset.sum_le_sum fun k _ ↦ by rw [Polynomial.coeff_add]; exact abs_add_le _ _
    _ = (∑ i ∈ p.support, |p.coeff i|) + (∑ j ∈ q.support, |q.coeff j|) := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
            simp [Polynomial.notMem_support_iff.mp hi]).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ by
            simp [Polynomial.notMem_support_iff.mp hj]).symm

private lemma sum_abs_coeff_sub_le (p q : ℝ[X]) :
    ∑ k ∈ (p - q).support, |(p - q).coeff k| ≤
      (∑ i ∈ p.support, |p.coeff i|) + (∑ j ∈ q.support, |q.coeff j|) := by
  rw [sub_eq_add_neg]
  refine (sum_abs_coeff_add_le p (-q)).trans_eq ?_
  congr 1; rw [Polynomial.support_neg]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma sum_abs_coeff_C_mul_le (a : ℝ) (p : ℝ[X]) :
    ∑ k ∈ (C a * p).support, |(C a * p).coeff k| ≤ |a| * ∑ i ∈ p.support, |p.coeff i| := by
  have hsub : (C a * p).support ⊆ p.support := fun k hk ↦ by
    rw [Polynomial.mem_support_iff] at hk ⊢
    intro h0; exact hk (by rw [Polynomial.coeff_C_mul, h0, mul_zero])
  rw [Finset.mul_sum]
  calc ∑ k ∈ (C a * p).support, |(C a * p).coeff k|
      ≤ ∑ k ∈ p.support, |(C a * p).coeff k| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
    _ = ∑ k ∈ p.support, |a| * |p.coeff k| :=
        Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.coeff_C_mul, abs_mul]

private lemma sum_abs_coeff_X_mul (p : ℝ[X]) :
    ∑ k ∈ (X * p).support, |(X * p).coeff k| = ∑ i ∈ p.support, |p.coeff i| := by
  classical
  have hsub : (X * p).support ⊆ p.support.image Nat.succ := fun k hk ↦ by
    rcases k with _ | k
    · exfalso; exact Polynomial.mem_support_iff.mp hk (by simp)
    · refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
      rw [Polynomial.mem_support_iff] at hk ⊢
      rwa [Polynomial.coeff_X_mul] at hk
  rw [Finset.sum_subset hsub fun k _ hk ↦ by simp [Polynomial.notMem_support_iff.mp hk],
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.coeff_X_mul]

private lemma sum_abs_coeff_C (a : ℝ) : ∑ i ∈ (C a).support, |(C a).coeff i| = |a| := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Polynomial.support_C ha]; simp

private lemma sum_abs_coeff_shifted_T_le (k : ℕ) :
    ∑ j ∈ ((Chebyshev.T ℝ k).comp (2 * X - 1)).support,
        |((Chebyshev.T ℝ k).comp (2 * X - 1)).coeff j| ≤ (7 : ℝ) ^ k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [Nat.cast_zero, Chebyshev.T_zero, Polynomial.one_comp, pow_zero, ← Polynomial.C_1,
      sum_abs_coeff_C]; norm_num
  | one =>
    have hpoly : (Chebyshev.T ℝ (1 : ℕ)).comp (2 * X - 1) = C (-1 : ℝ) + C (2 : ℝ) * (X * 1) := by
      rw [Nat.cast_one, Chebyshev.T_one, Polynomial.X_comp, show (2 : ℝ[X]) = C 2 from rfl,
        map_neg, map_one]; ring
    rw [hpoly]
    have h2 : ∑ i ∈ (C (2 : ℝ) * (X * 1)).support, |(C (2 : ℝ) * (X * 1)).coeff i| ≤ 2 := by
      refine (sum_abs_coeff_C_mul_le 2 (X * 1)).trans ?_
      rw [sum_abs_coeff_X_mul, ← Polynomial.C_1, sum_abs_coeff_C]; norm_num
    have h1 := sum_abs_coeff_add_le (C (-1 : ℝ)) (C (2 : ℝ) * (X * 1))
    rw [sum_abs_coeff_C] at h1
    norm_num at h1 ⊢; linarith
  | more k ih0 ih1 =>
    have hrec : Chebyshev.T ℝ (k + 2 : ℕ) =
        2 * X * Chebyshev.T ℝ (k + 1 : ℕ) - Chebyshev.T ℝ (k : ℕ) := by
      have h := Chebyshev.T_add_two ℝ (k : ℕ); norm_cast at h ⊢
    let P1 := (Chebyshev.T ℝ (k + 1 : ℕ)).comp (2 * X - 1)
    let P0 := (Chebyshev.T ℝ (k : ℕ)).comp (2 * X - 1)
    have hcomp : (Chebyshev.T ℝ (k + 2 : ℕ)).comp (2 * X - 1) =
        (C (-2 : ℝ) * P1 + C (4 : ℝ) * (X * P1)) - P0 := by
      dsimp only [P1, P0]
      rw [hrec, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp,
        Polynomial.ofNat_comp, Polynomial.X_comp]
      have hm2 : (C (-2 : ℝ) : ℝ[X]) = -2 := by rw [map_neg, map_ofNat]
      have h4 : (C (4 : ℝ) : ℝ[X]) = 4 := map_ofNat C 4
      rw [hm2, h4]; ring
    rw [hcomp]
    have h1 := sum_abs_coeff_sub_le (C (-2 : ℝ) * P1 + C (4 : ℝ) * (X * P1)) P0
    have h2 := sum_abs_coeff_add_le (C (-2 : ℝ) * P1) (C (4 : ℝ) * (X * P1))
    have h3 : ∑ i ∈ (C (-2 : ℝ) * P1).support, |(C (-2 : ℝ) * P1).coeff i| ≤
        2 * ∑ i ∈ P1.support, |P1.coeff i| := by
      simpa using sum_abs_coeff_C_mul_le (-2) P1
    have h4 : ∑ i ∈ (C (4 : ℝ) * (X * P1)).support, |(C (4 : ℝ) * (X * P1)).coeff i| ≤
        4 * ∑ i ∈ P1.support, |P1.coeff i| := by
      refine (sum_abs_coeff_C_mul_le 4 (X * P1)).trans_eq ?_
      rw [sum_abs_coeff_X_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hpow : 6 * (7 : ℝ) ^ (k + 1) + (7 : ℝ) ^ k ≤ (7 : ℝ) ^ (k + 2) := by
      have : (7 : ℝ) ^ (k + 2) - (6 * (7 : ℝ) ^ (k + 1) + (7 : ℝ) ^ k) = 6 * (7 : ℝ) ^ k := by ring
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 7) k]
    linarith

/-- **Univariate polynomial coefficient bound on $[0, 1]$**: if $p \in \mathbb{R}[X]$ has degree
at most $d$ and $|p(t)| \le M$ for all $t \in [0, 1]$, then every monomial coefficient of $p$
satisfies $|p_k| \le (8 e)^d M$. -/
theorem abs_coeff_le_eight_mul_exp_one_pow_mul {p : ℝ[X]} {d : ℕ} (hdeg : p.natDegree ≤ d)
    {M : ℝ} (hbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |p.eval t| ≤ M) (k : ℕ) :
    |p.coeff k| ≤ (8 * Real.exp 1) ^ d * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbnd 0 (by norm_num))
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hp0 : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)
    rw [pow_zero, one_mul]
    rcases k with _ | k
    · have h0 := hbnd 0 (by norm_num); rwa [hp0, Polynomial.eval_C] at h0
    · rw [hp0, Polynomial.coeff_C_succ, abs_zero]; exact hM0
  · let q : ℝ[X] := p.comp (C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * X)
    have hq_deg : q.natDegree ≤ d := by
      have hlin : (C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
      exact Polynomial.natDegree_comp.trans_le (by nlinarith)
    have hq_mem : q ∈ Polynomial.degreeLE ℝ d :=
      Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hq_deg)
    have hq_bnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |q.eval u| ≤ M := fun u hu ↦ by
      simp only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X]
      exact hbnd _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hp_eq : p = q.comp (2 * X - 1) := by
      dsimp only [q]; rw [Polynomial.comp_assoc]
      have hid : (C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * X).comp (2 * X - 1) = X := by
        rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.X_comp]
        have hhalf : C (1 / 2 : ℝ) * (2 : ℝ[X]) = 1 := by
          rw [← map_ofNat C 2, ← map_mul]; norm_num
        linear_combination X * hhalf
      rw [hid, Polynomial.comp_X]
    have hp_sum : p = ∑ i : Fin (d + 1),
        C (Chebyshev.chebyshevReprCoeff d q hq_mem i) * (Chebyshev.T ℝ i).comp (2 * X - 1) := by
      conv_lhs => rw [hp_eq, Chebyshev.eq_sum_chebyshevReprCoeff_mul_T hq_mem]
      rw [Polynomial.sum_comp]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.mul_comp, Polynomial.C_comp]
    have hcoeff_le : |p.coeff k| ≤ ∑ i : Fin (d + 1),
        |Chebyshev.chebyshevReprCoeff d q hq_mem i| *
          |((Chebyshev.T ℝ i).comp (2 * X - 1)).coeff k| := by
      conv_lhs => rw [hp_sum]
      rw [Polynomial.finsetSum_coeff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.coeff_C_mul, abs_mul]
    have hterm_le : ∀ i : Fin (d + 1),
        |((Chebyshev.T ℝ i).comp (2 * X - 1)).coeff k| ≤ (7 : ℝ) ^ i.val := fun i ↦ by
      by_cases hk : k ∈ ((Chebyshev.T ℝ i).comp (2 * X - 1)).support
      · exact (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hk).trans
          (sum_abs_coeff_shifted_T_le i.val)
      · rw [Polynomial.notMem_support_iff.mp hk, abs_zero]; positivity
    have hgeom : ∑ i : Fin (d + 1), (if i.val = 0 then M else 2 * M) * (7 : ℝ) ^ i.val ≤
        3 * (7 : ℝ) ^ d * M := by
      have hsplit : ∑ i : Fin (d + 1), (if i.val = 0 then M else 2 * M) * (7 : ℝ) ^ i.val ≤
          2 * M * ∑ j ∈ Finset.range (d + 1), (7 : ℝ) ^ j := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ (if j = 0 then M else 2 * M) * (7 : ℝ) ^ j),
          Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs <;> nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 7) j]
      have hsum7 : ∑ j ∈ Finset.range (d + 1), (7 : ℝ) ^ j = ((7 : ℝ) ^ (d + 1) - 1) / 6 := by
        have h := geom_sum_eq (by norm_num : (7 : ℝ) ≠ 1) (d + 1); linarith
      rw [hsum7, pow_succ'] at hsplit
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 7) d]
    have hconst : 3 * (7 : ℝ) ^ d ≤ (8 * Real.exp 1) ^ d := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      have h21 : (21 : ℝ) ≤ 8 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (7 : ℝ) ^ m ≤ (8 * Real.exp 1) ^ m :=
        pow_le_pow_left₀ (by norm_num) (by linarith) m
      rw [pow_succ', pow_succ']
      calc 3 * (7 * (7 : ℝ) ^ m) = 21 * (7 : ℝ) ^ m := by ring
        _ ≤ (8 * Real.exp 1) * (8 * Real.exp 1) ^ m :=
            mul_le_mul h21 hpow (by positivity) (by positivity)
    calc |p.coeff k|
        ≤ ∑ i : Fin (d + 1), (if i.val = 0 then M else 2 * M) * (7 : ℝ) ^ i.val :=
          hcoeff_le.trans (Finset.sum_le_sum fun i _ ↦
            mul_le_mul (abs_chebyshevReprCoeff_le hq_mem hq_bnd i) (hterm_le i) (abs_nonneg _)
              (by split_ifs <;> linarith))
      _ ≤ 3 * (7 : ℝ) ^ d * M := hgeom
      _ ≤ (8 * Real.exp 1) ^ d * M := mul_le_mul_of_nonneg_right hconst hM0

end UnitIntervalCoeffBound

end Polynomial

namespace MvPolynomial

section UnitCubeCoeffBound

private lemma coeff_finSuccEquiv_degreeOf_le {N : ℕ} (P : MvPolynomial (Fin (N + 1)) ℝ)
    (k : ℕ) (j : Fin N) :
    ((finSuccEquiv ℝ N P).coeff k).degreeOf j ≤ P.degreeOf j.succ := by
  classical
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  refine Finset.sup_le fun s hs ↦ ?_
  have hmem : Finsupp.cons k s ∈ P.support := by
    rw [mem_support_iff] at hs ⊢; rwa [← finSuccEquiv_coeff_coeff]
  exact le_trans (by simp) (Finset.le_sup (f := fun m : Fin (N + 1) →₀ ℕ ↦ m j.succ) hmem)

/-- **Multivariate polynomial coefficient bound on $[0, 1]^N$**: if $P \in \mathbb{R}[X_0, \dots,
X_{N-1}]$ has coordinate degree at most $d$ in every variable and $|P(y)| \le M$ on $[0, 1]^N$,
then every monomial coefficient satisfies $|P_e| \le (8 e)^{d N} M$. -/
theorem abs_coeff_le_eight_mul_exp_one_pow_mul {N d : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hdeg : ∀ i : Fin N, P.degreeOf i ≤ d) {M : ℝ}
    (hbnd : ∀ y : Fin N → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) → |eval y P| ≤ M)
    (e : Fin N →₀ ℕ) :
    |P.coeff e| ≤ (8 * Real.exp 1) ^ (d * N) * M := by
  induction N generalizing M with
  | zero =>
    obtain rfl : e = 0 := Subsingleton.elim e 0
    have hP : P = C (P.coeff 0) := by
      ext s; obtain rfl : s = 0 := Subsingleton.elim s 0; rw [coeff_C, ite_eq_left rfl]
    rw [mul_zero, pow_zero, one_mul]
    have h0 := hbnd Fin.elim0 fun i ↦ Fin.elim0 i
    rwa [hP, eval_C] at h0
  | succ N ih =>
    let Q : Polynomial (MvPolynomial (Fin N) ℝ) := finSuccEquiv ℝ N P
    have hcoeff_eq : P.coeff e = (Q.coeff (e 0)).coeff (Finsupp.tail e) := by
      conv_lhs => rw [← Finsupp.cons_tail e]
      rw [finSuccEquiv_coeff_coeff]
    have hQ_bnd : ∀ z : Fin N → ℝ, (∀ j, z j ∈ Set.Icc (0 : ℝ) 1) →
        |eval z (Q.coeff (e 0))| ≤ (8 * Real.exp 1) ^ d * M := fun z hz ↦ by
      let qz : ℝ[X] := Q.map (eval z)
      have hqz_deg : qz.natDegree ≤ d :=
        (Polynomial.natDegree_map_le (f := (eval z : MvPolynomial (Fin N) ℝ →+* ℝ))
          (p := Q)).trans ((natDegree_finSuccEquiv P).le.trans (hdeg 0))
      have hqz_bnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |qz.eval t| ≤ M := fun t ht ↦ by
        rw [show qz.eval t = eval (Fin.cons t z) P by
          rw [eval_eq_eval_mv_eval' z t P, Polynomial.eval_map]]
        exact hbnd (Fin.cons t z) (Fin.cases ht hz)
      simpa [qz, Polynomial.coeff_map] using
        Polynomial.abs_coeff_le_eight_mul_exp_one_pow_mul hqz_deg hqz_bnd (e 0)
    rw [hcoeff_eq]
    calc |(Q.coeff (e 0)).coeff (Finsupp.tail e)|
        ≤ (8 * Real.exp 1) ^ (d * N) * ((8 * Real.exp 1) ^ d * M) :=
          ih (fun j ↦ (coeff_finSuccEquiv_degreeOf_le P (e 0) j).trans (hdeg j.succ)) hQ_bnd _
      _ = (8 * Real.exp 1) ^ (d * (N + 1)) * M := by rw [mul_add, mul_one, pow_add, mul_assoc]

end UnitCubeCoeffBound

end MvPolynomial

/-! ### Section 3: Faà di Bruno Combinatorial Identity and 1D-Domain Composition Bound -/

namespace OrderedFinpartition

private lemma sum_partSize_eq {n : ℕ} (c : OrderedFinpartition n) :
    ∑ i : Fin c.length, c.partSize i = n := by
  simpa [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr c.equivSigma

private lemma extendLeft_weight {k : ℕ} (c : OrderedFinpartition k) :
    c.extendLeft.length.factorial *
        ∏ i : Fin c.extendLeft.length, (c.extendLeft.partSize i).factorial =
      (c.length + 1) * (c.length.factorial * ∏ i : Fin c.length, (c.partSize i).factorial) := by
  have hprod : ∏ i : Fin c.extendLeft.length, (c.extendLeft.partSize i).factorial =
      ∏ i : Fin c.length, (c.partSize i).factorial := by
    change ∏ i : Fin (c.length + 1), Nat.factorial (Fin.cons (α := fun _ ↦ ℕ) 1 c.partSize i) = _
    rw [Fin.prod_univ_succ]; simp
  rw [hprod, extendLeft_length, Nat.factorial_succ, mul_assoc]

private lemma extendMiddle_weight {k : ℕ} (c : OrderedFinpartition k) (m : Fin c.length) :
    (c.extendMiddle m).length.factorial *
        ∏ i : Fin (c.extendMiddle m).length, ((c.extendMiddle m).partSize i).factorial =
      (c.partSize m + 1) * (c.length.factorial * ∏ i : Fin c.length, (c.partSize i).factorial) := by
  have hprod : ∏ i : Fin (c.extendMiddle m).length, ((c.extendMiddle m).partSize i).factorial =
      (c.partSize m + 1) * ∏ i : Fin c.length, (c.partSize i).factorial := by
    change ∏ i : Fin c.length, (Function.update c.partSize m (c.partSize m + 1) i).factorial = _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ (c.partSize i).factorial) (Finset.mem_univ m),
      Function.update_self, Nat.factorial_succ, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hprod, extendMiddle_length]; ring

private lemma sum_length_factorial_mul_prod_filter (k j : ℕ) :
    ∑ c ∈ (Finset.univ : Finset (OrderedFinpartition k)).filter (fun c ↦ c.length = j),
        c.length.factorial * ∏ i : Fin c.length, (c.partSize i).factorial =
      if k = 0 then (if j = 0 then 1 else 0)
      else if 1 ≤ j ∧ j ≤ k then k.factorial * (k - 1).choose (j - 1) else 0 := by
  let w : ∀ {m : ℕ}, OrderedFinpartition m → ℕ :=
    fun c ↦ c.length.factorial * ∏ i : Fin c.length, (c.partSize i).factorial
  change ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition k ↦ c.length = j), w c = _
  induction k generalizing j with
  | zero =>
    rw [Finset.sum_filter, Fintype.sum_unique]
    simp only [w, OrderedFinpartition.default_eq, OrderedFinpartition.atomic_length,
      Nat.factorial_zero, ↓reduceIte]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  | succ k ih =>
    have hsplit : ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) ↦ c.length = j),
          w c =
        ∑ c : OrderedFinpartition k,
          ((if c.length + 1 = j then (c.length + 1) * w c else 0) +
           (if c.length = j then (k + c.length) * w c else 0)) := by
      rw [Finset.sum_filter, ← (OrderedFinpartition.extendEquiv k).sum_comp, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Fintype.sum_option]
      congr 1
      · change (if c.extendLeft.length = j then w c.extendLeft else 0) = _
        rw [show w c.extendLeft = (c.length + 1) * w c from extendLeft_weight c, extendLeft_length]
      · have hmid : ∀ m : Fin c.length,
            (if (c.extendMiddle m).length = j then w (c.extendMiddle m) else 0) =
            if c.length = j then (c.partSize m + 1) * w c else 0 := fun m ↦ by
          rw [show w (c.extendMiddle m) = (c.partSize m + 1) * w c from extendMiddle_weight c m,
            extendMiddle_length]
        change (∑ m : Fin c.length,
            if (c.extendMiddle m).length = j then w (c.extendMiddle m) else 0) = _
        simp_rw [hmid]
        by_cases hcj : c.length = j
        · simp only [hcj, ↓reduceIte, ← Finset.sum_mul, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          rw [← hcj, sum_partSize_eq]
        · simp [hcj]
    have hterm1 : ∑ c : OrderedFinpartition k,
          (if c.length + 1 = j then (c.length + 1) * w c else 0) =
        if j = 0 then 0 else j *
          ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition k ↦ c.length = j - 1), w c := by
      rcases j with _ | j
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          Nat.add_right_cancel_iff, Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun c _ ↦ by split_ifs with h <;> [ (congr 1; omega); simp ]
    have hterm2 : ∑ c : OrderedFinpartition k,
          (if c.length = j then (k + c.length) * w c else 0) =
        (k + j) * ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition k ↦ c.length = j), w c := by
      rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun c _ ↦ by split_ifs with h <;> [ (congr 1; omega); simp ]
    rw [hsplit, Finset.sum_add_distrib, hterm1, hterm2, ih j]
    rcases k with _ | k
    · rcases j with _ | j
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [ih j]; rcases j with _ | j <;> simp
    · rcases j with _ | j
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [ih j]
        by_cases hj1 : j = 0
        · subst hj1; simp [Nat.factorial_succ]
        · by_cases hjle : j ≤ k + 1
          · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              show 1 ≤ j ∧ j ≤ k + 1 by omega, show 1 ≤ j + 1 ∧ j + 1 ≤ k + 2 by omega]
            by_cases hjlt : j < k + 1
            · simp only [show 1 ≤ j + 1 ∧ j + 1 ≤ k + 1 by omega]
              have hchoose_id : (j + 1) * k.choose (j - 1) + (k + 1 + (j + 1)) * k.choose j =
                  (k + 2) * (k + 1).choose j := by
                rcases j with _ | m
                · omega
                · rw [Nat.add_sub_cancel]
                  have hpascal := Nat.choose_succ_succ k m
                  have h1 := Nat.add_one_mul_choose_eq k m
                  have h2 : k.choose (m + 1) * (k + 1) = (k + 1).choose (m + 1) * (k - m) := by
                    simpa [Nat.succ_sub_succ_eq_sub] using Nat.choose_mul_succ_eq k (m + 1)
                  zify [show m ≤ k by omega] at h1 h2 hpascal ⊢; nlinarith
              rw [Nat.factorial_succ (k + 1)]
              have habs : (j + 1) * ((k + 1).factorial * k.choose (j - 1)) +
                  (k + 1 + (j + 1)) * ((k + 1).factorial * k.choose j) =
                  (k + 2) * (k + 1).factorial * (k + 1).choose j := by
                calc _ = (k + 1).factorial *
                        ((j + 1) * k.choose (j - 1) + (k + 1 + (j + 1)) * k.choose j) := by ring
                  _ = (k + 1).factorial * ((k + 2) * (k + 1).choose j) := by rw [hchoose_id]
                  _ = _ := by ring
              simpa [Nat.add_assoc] using habs
            · obtain rfl : j = k + 1 := by omega
              simp [Nat.factorial_succ]
          · simp [hjle, show ¬(j ≤ k) by omega]

/-- **Faà di Bruno combinatorial identity on `OrderedFinpartition`**: for every $k \ge 1$,
$\sum_{c \in \mathrm{OrderedFinpartition}(k)} |c|! \prod_{i=1}^{|c|} (\mathrm{partSize}_c(i))!
= k! \cdot 2^{k - 1}$. -/
theorem sum_length_factorial_mul_prod_partSize_factorial {k : ℕ} (hk : 1 ≤ k) :
    ∑ c : OrderedFinpartition k,
        c.length.factorial * ∏ i : Fin c.length, (c.partSize i).factorial =
      k.factorial * 2 ^ (k - 1) := by
  have hk0 : k ≠ 0 := by omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun c : OrderedFinpartition k ↦ c.length)
    (fun c _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le c.length_le))]
  simp_rw [sum_length_factorial_mul_prod_filter]
  simp only [hk0, ↓reduceIte]
  rw [Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel, show ¬(1 ≤ 0 ∧ 0 ≤ k) by omega, ↓reduceIte, add_zero]
  have hterms : ∀ j ∈ Finset.range k,
      (if 1 ≤ j + 1 ∧ j + 1 ≤ k then k.factorial * (k - 1).choose j else 0) =
        k.factorial * (k - 1).choose j := fun j hj ↦ by
    have := Finset.mem_range.mp hj; simp [show 1 ≤ j + 1 ∧ j + 1 ≤ k by omega]
  rw [Finset.sum_congr rfl hterms, ← Finset.mul_sum]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  simp [Nat.sum_range_choose]

/-- Real divided form of the Faà di Bruno combinatorial identity on `OrderedFinpartition`:
for every $k \ge 1$,
$\sum_{c \in \mathrm{OrderedFinpartition}(k)}
\frac{|c|! \prod_i (\mathrm{partSize}_c(i))!}{k!} = 2^{k - 1}$. -/
theorem sum_length_factorial_mul_prod_partSize_factorial_div {k : ℕ} (hk : 1 ≤ k) :
    ∑ c : OrderedFinpartition k,
        ((c.length.factorial : ℝ) * ∏ i : Fin c.length, ((c.partSize i).factorial : ℝ)) /
          (k.factorial : ℝ) =
      (2 : ℝ) ^ (k - 1) := by
  rw [← Finset.sum_div, div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  have hnat : ((∑ c : OrderedFinpartition k,
      c.length.factorial * ∏ i : Fin c.length, (c.partSize i).factorial : ℕ) : ℝ) =
      ((k.factorial * 2 ^ (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast sum_length_factorial_mul_prod_partSize_factorial hk
  push_cast at hnat
  linarith

end OrderedFinpartition

section FaaDiBrunoNorm

/-- **One-dimensional domain Faà di Bruno norm inequality**: if `f : ℝ → F` is $C^k$ on a set `s`
with unique derivatives (`UniqueDiffOn ℝ s`), `x ∈ s`, and `g : F → G` is $C^k$ at `f x`, then
$\|(g \circ f)^{(k)}_s(x)\| \le \sum_{c \in \mathrm{OrderedFinpartition}(k)}
\|d^{|c|} g(f(x))\| \prod_i \|f^{(\mathrm{partSize}_c(i))}_s(x)\|$. -/
theorem norm_iteratedDerivWithin_vcomp_le {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : ℝ → F} {s : Set ℝ} {x : ℝ} {k : ℕ}
    (hg : ContDiffAt ℝ k g (f x)) (hf : ContDiffWithinAt ℝ k f s x)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    ‖iteratedDerivWithin k (g ∘ f) s x‖ ≤
      ∑ c : OrderedFinpartition k,
        ‖iteratedFDeriv ℝ c.length g (f x)‖ *
          ∏ i : Fin c.length, ‖iteratedDerivWithin (c.partSize i) f s x‖ := by
  have hform := iteratedDerivWithin_vcomp_eq_sum_orderedFinpartition
    (t := Set.univ) (n := (k : ℕ∞)) hg.contDiffWithinAt hf uniqueDiffOn_univ hs hx
    (Set.mapsTo_univ f s) le_rfl
  simp only [iteratedFDerivWithin_univ] at hform
  rw [hform]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ ContinuousMultilinearMap.le_opNorm _ _)

/-- **Scalar one-dimensional domain Faà di Bruno norm inequality** (`g : F → ℝ`). -/
theorem abs_iteratedDerivWithin_vcomp_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} {f : ℝ → F} {s : Set ℝ} {x : ℝ} {k : ℕ}
    (hg : ContDiffAt ℝ k g (f x)) (hf : ContDiffWithinAt ℝ k f s x)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    |iteratedDerivWithin k (g ∘ f) s x| ≤
      ∑ c : OrderedFinpartition k,
        ‖iteratedFDeriv ℝ c.length g (f x)‖ *
          ∏ i : Fin c.length, ‖iteratedDerivWithin (c.partSize i) f s x‖ := by
  simpa [Real.norm_eq_abs] using norm_iteratedDerivWithin_vcomp_le hg hf hs hx

end FaaDiBrunoNorm
