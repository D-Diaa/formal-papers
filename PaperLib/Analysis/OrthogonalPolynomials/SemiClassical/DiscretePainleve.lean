module

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Discrete Painlevé I Hierarchy and Positive Orthogonal Polynomial Recurrences

This module develops the existence, unconditional uniqueness, positivity sharpness, and higher-order
hierarchy predicates for positive solutions of the discrete Painlevé I string equations associated
with symmetric Freud weights on the real line:

* **Discrete Painlevé $\mathrm{I}$ ($\mathrm{dP}_{\mathrm{I}}$)**: for every real parameter
  $K \in \mathbb{R}$, the second-order nonlinear recurrence
  $$b_n (b_{n+1} + b_n + b_{n-1} + K) = n \qquad (n \ge 1), \qquad b_0 = 0,$$
  admits a unique strictly positive solution $b_n > 0$ ($n \ge 1$), realized by the off-diagonal
  three-term recurrence coefficients of the monic orthogonal polynomials for the quartic Freud
  weight $w_K(x) = \exp(-(x^4 / 4 + K x^2 / 2))$ on $\mathbb{R}$ (Lew and Quarles, *J. Approx.
  Theory* 38, 1983, 357--362; Bonan and Nevai, *J. Approx. Theory* 40, 1984, 134--147; Fokas, Its,
  and Kitaev, *Commun. Math. Phys.* 142, 1991, 313--344).
* **Sharpness of positivity**: the sign-reflection symmetry $(K, b_n) \mapsto (-K, -b_n)$ produces,
  for every $K \in \mathbb{R}$, a strictly negative solution with $b_0 = 0$, demonstrating that
  positivity $b_n > 0$ is indispensable for uniqueness.
* **Discrete Painlevé $\mathrm{I}^{(2)}$ ($\mathrm{dP}_{\mathrm{I}}^{(2)}$)**: the fourth-order
  string equation of the discrete Painlevé I hierarchy (Cresswell and Joshi, *Nonlinearity* 12,
  1999, 597--613) and the canonical open conjecture asserting uniqueness of its positive solution
  with $b_k = 0$ for $k \le 0$ (Clarkson, Jordaan, and Loureiro, *Nonlinearity*, 2026).

All declarations are proved under standard Lean axioms.

## Main declarations

* `Polynomial.IsPosDiscretePainleveI`: positive solution predicate for discrete Painlevé I.
* `Polynomial.quarticFreudWeight`, `Polynomial.quarticFreudRecBeta`,
  `Polynomial.isMonicOrthogonalOn_quarticFreudWeight`: quartic Freud weight carrier and canonical
  Gram--Schmidt recurrence sequence.
* `Polynomial.isPosDiscretePainleveI_quarticFreudRecBeta`: existence of a positive discrete
  Painlevé I solution for every $K \in \mathbb{R}$.
* `Polynomial.eq_quarticFreudRecBeta_of_isPosDiscretePainleveI`,
  `Polynomial.isPosDiscretePainleveI_unique`, `Polynomial.existsUnique_isPosDiscretePainleveI`:
  unconditional uniqueness of the positive discrete Painlevé I solution for all $K \in \mathbb{R}$.
* `Polynomial.IsPosDiscretePainleveI.two_eq`,
  `Polynomial.IsPosDiscretePainleveI.one_sq_add_mul_lt_one`,
  `Polynomial.discretePainleveI_eq_of_eq_one`,
  `Polynomial.exists_neg_discretePainleveI`: initial-value determination, explicit $b_1$ bound, and
  strictly negative counterexample showing positivity is essential.
* `Polynomial.IsPosDiscretePainleveI2`, `Polynomial.DiscretePainleveI2UniquePosConjecture`:
  fourth-order discrete Painlevé $\mathrm{I}^{(2)}$ positive-solution predicate and open uniqueness
  conjecture.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Polynomial Topology

namespace Polynomial

/-! ### Discrete Painlevé I positive-solution predicate and initial-value properties -/

/-- A sequence `b : ℕ → ℝ` is a positive solution of the discrete Painlevé I equation with
parameter `K : ℝ` if `b 0 = 0`, `b n > 0` for all `n ≥ 1`, and
`b n * (b (n + 1) + b n + b (n - 1) + K) = n` for all `n ≥ 1`. -/
def IsPosDiscretePainleveI (K : ℝ) (b : ℕ → ℝ) : Prop :=
  b 0 = 0 ∧ (∀ n : ℕ, 1 ≤ n → 0 < b n) ∧
    ∀ n : ℕ, 1 ≤ n → b n * (b (n + 1) + b n + b (n - 1) + K) = (n : ℝ)

theorem isPosDiscretePainleveI_def (K : ℝ) (b : ℕ → ℝ) :
    IsPosDiscretePainleveI K b =
      (b 0 = 0 ∧ (∀ n : ℕ, 1 ≤ n → 0 < b n) ∧
        ∀ n : ℕ, 1 ≤ n → b n * (b (n + 1) + b n + b (n - 1) + K) = (n : ℝ)) := by rfl

@[simp, grind =]
theorem isPosDiscretePainleveI_iff {K : ℝ} {b : ℕ → ℝ} :
    IsPosDiscretePainleveI K b ↔
      b 0 = 0 ∧ (∀ n : ℕ, 1 ≤ n → 0 < b n) ∧
        ∀ n : ℕ, 1 ≤ n → b n * (b (n + 1) + b n + b (n - 1) + K) = (n : ℝ) := by rfl

/-- For any positive solution `b` of discrete Painlevé I, `b 0 = 0`. -/
theorem IsPosDiscretePainleveI.zero_eq {K : ℝ} {b : ℕ → ℝ} (hb : IsPosDiscretePainleveI K b) :
    b 0 = 0 := hb.1

/-- For any positive solution `b` of discrete Painlevé I, `0 < b n` for all `n ≥ 1`. -/
theorem IsPosDiscretePainleveI.pos {K : ℝ} {b : ℕ → ℝ} (hb : IsPosDiscretePainleveI K b)
    {n : ℕ} (hn : 1 ≤ n) : 0 < b n := hb.2.1 n hn

/-- Recurrence relation `b n * (b (n + 1) + b n + b (n - 1) + K) = n` for `n ≥ 1`. -/
theorem IsPosDiscretePainleveI.recurrence {K : ℝ} {b : ℕ → ℝ} (hb : IsPosDiscretePainleveI K b)
    {n : ℕ} (hn : 1 ≤ n) : b n * (b (n + 1) + b n + b (n - 1) + K) = (n : ℝ) := hb.2.2 n hn

/-- Expressing `b 2` in terms of `b 1` for a positive solution of discrete Painlevé I:
`b 2 = 1 / b 1 - b 1 - K`. -/
theorem IsPosDiscretePainleveI.two_eq {K : ℝ} {b : ℕ → ℝ} (hb : IsPosDiscretePainleveI K b) :
    b 2 = 1 / b 1 - b 1 - K := by
  have h1 := hb.recurrence le_rfl
  have hb1 : b 1 ≠ 0 := (hb.pos le_rfl).ne'
  rw [Nat.sub_self, hb.zero_eq, Nat.cast_one] at h1
  field_simp [hb1]; linarith

/-- Strict upper bound `(b 1)^2 + K * b 1 < 1` forced by positivity `0 < b 2`. -/
theorem IsPosDiscretePainleveI.one_sq_add_mul_lt_one {K : ℝ} {b : ℕ → ℝ}
    (hb : IsPosDiscretePainleveI K b) : (b 1) ^ 2 + K * b 1 < 1 := by
  have hb1 : 0 < b 1 := hb.pos le_rfl
  have hb2 : 0 < b 2 := hb.pos (by decide)
  rw [hb.two_eq] at hb2
  have hmul : 0 < b 1 * (1 / b 1 - b 1 - K) := mul_pos hb1 hb2
  have hid : b 1 * (1 / b 1 - b 1 - K) = 1 - (b 1) ^ 2 - K * b 1 := by field_simp [hb1.ne']
  linarith

/-- Initial-value determination for the discrete Painlevé I recurrence: any two sequences with
`b 0 = 0` satisfying the recurrence with `b₁ n ≠ 0` for all `n ≥ 1` and `b₁ 1 = b₂ 1` are equal. -/
theorem discretePainleveI_eq_of_eq_one {K : ℝ} {b₁ b₂ : ℕ → ℝ}
    (h₁0 : b₁ 0 = 0) (h₂0 : b₂ 0 = 0) (h₁nz : ∀ n : ℕ, 1 ≤ n → b₁ n ≠ 0)
    (h₁rec : ∀ n : ℕ, 1 ≤ n → b₁ n * (b₁ (n + 1) + b₁ n + b₁ (n - 1) + K) = (n : ℝ))
    (h₂rec : ∀ n : ℕ, 1 ≤ n → b₂ n * (b₂ (n + 1) + b₂ n + b₂ (n - 1) + K) = (n : ℝ))
    (h1 : b₁ 1 = b₂ 1) : b₁ = b₂ := by
  suffices h : ∀ n : ℕ, b₁ n = b₂ n ∧ b₁ (n + 1) = b₂ (n + 1) from _root_.funext fun n ↦ (h n).1
  intro n
  induction n with
  | zero => exact ⟨h₁0.trans h₂0.symm, h1⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hr1 := h₁rec (m + 1) (by omega)
    have hr2 := h₂rec (m + 1) (by omega)
    rw [Nat.add_sub_cancel] at hr1 hr2
    rw [← ih.2, ← ih.1] at hr2
    have hdiff : b₁ (m + 1) * (b₁ (m + 2) - b₂ (m + 2)) = 0 := by linear_combination hr1 - hr2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (h₁nz (m + 1) (by omega)))

/-! ### Quartic Freud weight and Gram--Schmidt existence for discrete Painlevé I -/

/-- The symmetric quartic Freud weight `w_K(x) = exp(-(x^4 / 4 + K x^2 / 2))` on `ℝ`. -/
noncomputable def quarticFreudWeight (K x : ℝ) : ℝ :=
  Real.exp (-(x ^ 4 / 4 + K * x ^ 2 / 2))

theorem quarticFreudWeight_def (K : ℝ) :
    quarticFreudWeight K = fun x ↦ Real.exp (-(x ^ 4 / 4 + K * x ^ 2 / 2)) := by rfl

@[simp, grind =]
theorem quarticFreudWeight_apply (K x : ℝ) :
    quarticFreudWeight K x = Real.exp (-(x ^ 4 / 4 + K * x ^ 2 / 2)) := by rfl

/-- At `x = 0`, the quartic Freud weight evaluates to `1`. -/
@[grind =]
theorem quarticFreudWeight_zero (K : ℝ) : quarticFreudWeight K 0 = 1 := by
  simp [quarticFreudWeight_apply]

/-- The quartic Freud weight is strictly positive everywhere on `ℝ`. -/
theorem quarticFreudWeight_pos (K x : ℝ) : 0 < quarticFreudWeight K x :=
  Real.exp_pos _

/-- Even symmetry `w_K(-x) = w_K(x)` of the quartic Freud weight. -/
theorem quarticFreudWeight_neg (K x : ℝ) :
    quarticFreudWeight K (-x) = quarticFreudWeight K x := by
  simp only [quarticFreudWeight_apply]; congr 1; ring

private lemma quarticFreudWeight_le_gaussian (K x : ℝ) :
    quarticFreudWeight K x ≤ Real.exp ((K - 2) ^ 2 / 4) * Real.exp (-(x ^ 2)) := by
  rw [quarticFreudWeight_apply, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x ^ 2 + (K - 2))])

private lemma integrable_abs_pow_mul_exp_neg_sq (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (-(x ^ 2))) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hbase : Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-(x ^ 2))) := by
    simpa [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) one_pos hk
  refine hbase.norm.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]

/-- Every monomial moment `x ↦ x ^ k * quarticFreudWeight K x` is Lebesgue integrable on `ℝ`. -/
theorem integrable_pow_mul_quarticFreudWeight (K : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * quarticFreudWeight K x) := by
  have hdom : Integrable
      (fun x : ℝ ↦ Real.exp ((K - 2) ^ 2 / 4) * (|x| ^ k * Real.exp (-(x ^ 2)))) :=
    (integrable_abs_pow_mul_exp_neg_sq k).const_mul _
  have hcont : Continuous (fun x : ℝ ↦ x ^ k * quarticFreudWeight K x) := by
    rw [quarticFreudWeight_def]; fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (quarticFreudWeight_pos K x)]
  nlinarith [quarticFreudWeight_le_gaussian K x, pow_nonneg (abs_nonneg x) k]

private lemma integrable_eval_mul_quarticFreudWeight (K : ℝ) (Q : ℝ[X]) :
    Integrable (fun x : ℝ ↦ Q.eval x * quarticFreudWeight K x) := by
  have hfun : (fun x : ℝ ↦ Q.eval x * quarticFreudWeight K x) =
      fun x ↦ ∑ k ∈ Finset.range (Q.natDegree + 1),
        Q.coeff k * (x ^ k * quarticFreudWeight K x) := by
    ext x; rw [Q.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]
  exact integrable_finsetSum _ fun k _ ↦
    (integrable_pow_mul_quarticFreudWeight K k).const_mul (Q.coeff k)

private lemma integral_sq_eval_mul_quarticFreudWeight_pos (K : ℝ) {Q : ℝ[X]} (hQ : Q ≠ 0) :
    0 < ∫ x in Set.univ, (Q.eval x) ^ 2 * quarticFreudWeight K x := by
  obtain ⟨x₀, hx₀_mem, hx₀_not_root⟩ :=
    ((Set.Ioo_infinite zero_lt_one).sdiff Q.roots.toFinset.finite_toSet).nonempty
  have hx₀_ne : Q.eval x₀ ≠ 0 := fun heval ↦
    hx₀_not_root (by simp [Multiset.mem_toFinset, mem_roots hQ, heval])
  set f : ℝ → ℝ := fun x ↦ (Q.eval x) ^ 2 * quarticFreudWeight K x
  have hf_cont : Continuous f := by
    dsimp only [f]; rw [quarticFreudWeight_def]; exact (Q.continuous.pow 2).mul (by fun_prop)
  have hint_Ioc : 0 < ∫ x in Set.Ioc (0 : ℝ) 1, f x := by
    have hpos := intervalIntegral.integral_pos zero_lt_one hf_cont.continuousOn
      (fun x _ ↦ mul_nonneg (sq_nonneg _) (quarticFreudWeight_pos K x).le)
      ⟨x₀, Set.Ioo_subset_Icc_self hx₀_mem,
        mul_pos (sq_pos_of_ne_zero hx₀_ne) (quarticFreudWeight_pos K x₀)⟩
    rwa [intervalIntegral.integral_of_le zero_le_one] at hpos
  have hf_int : IntegrableOn f Set.univ := by
    convert (integrable_eval_mul_quarticFreudWeight K (Q ^ 2)).integrableOn using 1
    ext x; simp [f, eval_pow]
  exact lt_of_lt_of_le hint_Ioc (setIntegral_mono_set hf_int
    (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (quarticFreudWeight_pos K x).le)
    (Eventually.of_forall fun x _ ↦ Set.mem_univ x))

/-- The Gram--Schmidt polynomials and squared norms for `quarticFreudWeight K` form a monic
orthogonal polynomial system on `Set.univ`. -/
theorem isMonicOrthogonalOn_quarticFreudWeight (K : ℝ) :
    IsMonicOrthogonalOn Set.univ (quarticFreudWeight K)
      (gramSchmidtMonicPoly Set.univ (quarticFreudWeight K))
      (gramSchmidtNormSq Set.univ (quarticFreudWeight K)) :=
  isMonicOrthogonalOn_gramSchmidt Set.univ (quarticFreudWeight K)
    (fun k ↦ (integrable_pow_mul_quarticFreudWeight K k).integrableOn)
    (fun _ hQ ↦ integral_sq_eval_mul_quarticFreudWeight_pos K hQ)

/-- Canonical off-diagonal three-term recurrence sequence `b_n(K)` of the monic orthogonal
polynomials for `quarticFreudWeight K`. -/
noncomputable def quarticFreudRecBeta (K : ℝ) (n : ℕ) : ℝ :=
  monicRecBeta (gramSchmidtNormSq Set.univ (quarticFreudWeight K)) n

theorem quarticFreudRecBeta_def (K : ℝ) :
    quarticFreudRecBeta K = monicRecBeta (gramSchmidtNormSq Set.univ (quarticFreudWeight K)) := by
  rfl

@[simp, grind =]
theorem quarticFreudRecBeta_apply (K : ℝ) (n : ℕ) :
    quarticFreudRecBeta K n =
      monicRecBeta (gramSchmidtNormSq Set.univ (quarticFreudWeight K)) n := by rfl

@[grind =]
theorem quarticFreudRecBeta_zero (K : ℝ) : quarticFreudRecBeta K 0 = 0 := by
  simp [quarticFreudRecBeta_apply]

/-- Strict positivity `0 < quarticFreudRecBeta K n` for all `n ≥ 1`. -/
theorem quarticFreudRecBeta_pos (K : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    0 < quarticFreudRecBeta K n :=
  monicRecBeta_pos (isMonicOrthogonalOn_quarticFreudWeight K).normSq_pos (by omega)

/-! ### Private algebraic and analytic helpers for existence and Favard uniqueness -/

private lemma integral_comp_neg_real {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ x : ℝ, f (-x)) = ∫ x : ℝ, f x := by
  have hfn : Integrable (fun x ↦ f (-x)) := hf.comp_neg
  rw [← MeasureTheory.setIntegral_univ, ← MeasureTheory.setIntegral_univ (f := f),
    ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hfn.integrableOn hfn.integrableOn,
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn hf.integrableOn,
    integral_comp_neg_Iic, integral_comp_neg_Ioi, neg_zero, add_comm]

private lemma integral_odd_mul_quarticFreudWeight (K : ℝ) (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k + 1) * quarticFreudWeight K x = 0 := by
  set f : ℝ → ℝ := fun x ↦ x ^ (2 * k + 1) * quarticFreudWeight K x
  have h1 := integral_comp_neg_real (integrable_pow_mul_quarticFreudWeight K (2 * k + 1))
  have h2 : (∫ x : ℝ, f (-x)) = -(∫ x : ℝ, f x) := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [f]; rw [Odd.neg_pow ⟨k, rfl⟩, quarticFreudWeight_neg]; ring)
  linarith

private lemma monicRecAlpha_quarticFreudWeight_eq_zero (K : ℝ) (n : ℕ) :
    monicRecAlpha Set.univ (quarticFreudWeight K)
      (gramSchmidtMonicPoly Set.univ (quarticFreudWeight K))
      (gramSchmidtNormSq Set.univ (quarticFreudWeight K)) n = 0 := by
  set P := gramSchmidtMonicPoly Set.univ (quarticFreudWeight K)
  set h := gramSchmidtNormSq Set.univ (quarticFreudWeight K)
  have hO := isMonicOrthogonalOn_quarticFreudWeight K
  set Q : ℕ → ℝ[X] := fun k ↦ C ((-1 : ℝ) ^ k) * (P k).comp (-X)
  have hQ_eval : ∀ k y, (Q k).eval y = (-1 : ℝ) ^ k * (P k).eval (-y) := fun k y ↦ by
    simp [Q, eval_comp]
  have hQ_ortho : IsMonicOrthogonalOn Set.univ (quarticFreudWeight K) Q h := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_,
      fun m k ↦ hO.integrableOn_eval_mul_eval_mul_weight (Q m) (Q k),
      fun m k ↦ (hO.integrableOn_eval_mul_eval_mul_weight (X * Q m) (Q k)).congr_fun
        (fun y _ ↦ by simp) MeasurableSet.univ, hO.normSq_pos, fun m k ↦ ?_⟩
    · rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by simp),
        (hO.monic k).leadingCoeff, show (-X : ℝ[X]).leadingCoeff = -1 by simp, hO.natDegree k,
        one_mul, ← mul_pow]; norm_num
    · rw [natDegree_C_mul (pow_ne_zero k (by norm_num)), natDegree_comp, hO.natDegree k,
        show (-X : ℝ[X]).natDegree = 1 by simp, mul_one]
    · simp only [MeasureTheory.setIntegral_univ]
      have hc : (∫ y : ℝ, (Q m).eval y * (Q k).eval y * quarticFreudWeight K y) =
          ((-1 : ℝ) ^ m * (-1 : ℝ) ^ k) *
            ∫ y : ℝ, (P m).eval (-y) * (P k).eval (-y) * quarticFreudWeight K (-y) := by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [hQ_eval, hQ_eval, quarticFreudWeight_neg]; ring
      rw [hc, integral_comp_neg_real (MeasureTheory.integrableOn_univ.mp (hO.integrable m k))]
      have ho := hO.ortho m k; simp only [MeasureTheory.setIntegral_univ] at ho; rw [ho]
      split_ifs with hmk
      · subst hmk; rw [← mul_pow]; norm_num; rfl
      · ring
  have hP_neg : ∀ x, (P n).eval (-x) = (-1 : ℝ) ^ n * (P n).eval x := fun x ↦ by
    have hx := congrArg (fun R : ℕ → ℝ[X] ↦ (R n).eval (-x))
      (hO.eq_of_isMonicOrthogonalOn hQ_ortho).1
    change (P n).eval (-x) = (Q n).eval (-x) at hx; rwa [hQ_eval n (-x), neg_neg] at hx
  rw [monicRecAlpha_def, MeasureTheory.setIntegral_univ]
  set f : ℝ → ℝ := fun x ↦ x * ((P n).eval x) ^ 2 * quarticFreudWeight K x
  have hf : Integrable f := (MeasureTheory.integrableOn_univ.mp
    (hO.integrableOn_eval_mul_eval_mul_weight (X * P n) (P n))).congr
    (Eventually.of_forall fun x ↦ by simp only [f, eval_mul, eval_X]; ring)
  have hneg : (∫ x : ℝ, f (-x)) = -(∫ x : ℝ, f x) := by
    rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [f]; rw [hP_neg, quarticFreudWeight_neg]
    have h1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; simp
    linear_combination -x * ((P n).eval x) ^ 2 * quarticFreudWeight K x * h1
  change (∫ x : ℝ, f x) / h n = 0
  rw [show ∫ x : ℝ, f x = 0 by linarith [integral_comp_neg_real hf], zero_div]

private lemma integral_deriv_mul_quarticFreudWeight (K : ℝ) (Q : ℝ[X]) :
    ∫ x : ℝ, (Polynomial.derivative Q).eval x * quarticFreudWeight K x =
      ∫ x : ℝ, Q.eval x * (x ^ 3 + K * x) * quarticFreudWeight K x := by
  have hw_deriv : ∀ x : ℝ, HasDerivAt (quarticFreudWeight K)
      (-(x ^ 3 + K * x) * quarticFreudWeight K x) x := fun x ↦ by
    have hp : HasDerivAt (fun y : ℝ ↦ -(y ^ 4 / 4 + K * y ^ 2 / 2)) (-(x ^ 3 + K * x)) x :=
      (((hasDerivAt_pow 4 x).div_const 4).fun_add
        (((hasDerivAt_pow 2 x).const_mul K).div_const 2)).fun_neg.congr_deriv (by ring)
    rw [quarticFreudWeight_def]
    exact hp.exp.congr_deriv (by dsimp only [quarticFreudWeight_apply]; ring)
  set f' : ℝ → ℝ := fun x ↦
    (Polynomial.derivative Q).eval x * quarticFreudWeight K x -
      Q.eval x * (x ^ 3 + K * x) * quarticFreudWeight K x
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y ↦ Q.eval y * quarticFreudWeight K y) (f' x) x :=
    fun x ↦ ((Q.hasDerivAt x).fun_mul (hw_deriv x)).congr_deriv (by dsimp only [f']; ring)
  have hdQ : Integrable (fun x ↦ (Polynomial.derivative Q).eval x * quarticFreudWeight K x) :=
    integrable_eval_mul_quarticFreudWeight K (Polynomial.derivative Q)
  have hv : Integrable (fun x ↦ Q.eval x * (x ^ 3 + K * x) * quarticFreudWeight K x) := by
    convert integrable_eval_mul_quarticFreudWeight K (Q * (X ^ 3 + C K * X)) using 1
    ext x; simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X]
  have hzero : ∫ x : ℝ, f' x = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hdQ.sub hv)
      (integrable_eval_mul_quarticFreudWeight K Q)
  rw [integral_sub hdQ hv] at hzero; linarith

private lemma X_cube_mul_poly_rec {P : ℕ → ℝ[X]} {b : ℕ → ℝ} (hb0 : b 0 = 0)
    (hrec : ∀ k, X * P k = P (k + 1) + C (b k) * P (k - 1)) (k : ℕ) :
    X ^ 3 * P k =
      P (k + 3) + C (b (k + 2) + b (k + 1) + b k) * P (k + 1) +
        C (b k * (b (k + 1) + b k + b (k - 1))) * P (k - 1) +
        C (b k * b (k - 1) * b (k - 2)) * P (k - 3) := by
  have hlow1 : ∀ m, X * (C (b m) * P (m - 1)) =
      C (b m) * P m + C (b m * b (m - 1)) * P (m - 2) := fun m ↦ by
    rcases m with _ | j
    · simp [hb0]
    · simp only [Nat.add_sub_cancel, show j + 1 - 2 = j - 1 by omega]
      rw [← mul_assoc, mul_comm X, mul_assoc, hrec j, mul_add, ← mul_assoc, ← C_mul]
  have hsq : ∀ m, X ^ 2 * P m =
      P (m + 2) + C (b (m + 1) + b m) * P m + C (b m * b (m - 1)) * P (m - 2) := fun m ↦ by
    have h1 := congrArg (X * ·) (hrec m)
    rw [← mul_assoc, ← sq, mul_add, hrec (m + 1), Nat.add_sub_cancel, hlow1 m] at h1
    simp only [map_add] at h1 ⊢; linear_combination h1
  have hlow2 : X * (C (b k * b (k - 1)) * P (k - 2)) =
      C (b k * b (k - 1)) * P (k - 1) + C (b k * b (k - 1) * b (k - 2)) * P (k - 3) := by
    rcases k with _ | _ | j
    · simp [hb0]
    · simp [hb0]
    · simp only [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega,
        show j + 2 - 3 = j - 1 by omega]
      rw [← mul_assoc, mul_comm X, mul_assoc, hrec j, mul_add, ← mul_assoc, ← C_mul]
  have h3 := congrArg (X * ·) (hsq k)
  rw [show X * (X ^ 2 * P k) = X ^ 3 * P k by ring, mul_add, mul_add, hrec (k + 2),
    show k + 2 - 1 = k + 1 by omega, ← mul_assoc, mul_comm X (C (b (k + 1) + b k)), mul_assoc,
    hrec k, hlow2] at h3
  simp only [map_add, map_mul] at h3 ⊢; linear_combination h3

private lemma derivative_monic_sub_eq_zero_or_lt {Q : ℝ[X]} {m : ℕ}
    (hmon : Q.Monic) (hdeg : Q.natDegree = m + 1) :
    Polynomial.derivative Q - C ((m + 1 : ℕ) : ℝ) * X ^ m = 0 ∨
      (Polynomial.derivative Q - C ((m + 1 : ℕ) : ℝ) * X ^ m).natDegree < m := by
  set R : ℝ[X] := Q - X ^ (m + 1)
  have hR : R.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    simp only [R, coeff_sub, coeff_X_pow]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hlt
    · have h1 := hmon.coeff_natDegree; rw [hdeg] at h1; simp [h1]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp [Nat.ne_of_gt hlt]
  rw [show Polynomial.derivative Q - C ((m + 1 : ℕ) : ℝ) * X ^ m = Polynomial.derivative R by
    simp only [R, derivative_sub, derivative_X_pow, Nat.add_sub_cancel]]
  rcases Nat.eq_zero_or_pos R.natDegree with hd0 | hpos
  · left; rw [eq_C_of_natDegree_eq_zero hd0, derivative_C]
  · right; have hle := natDegree_derivative_le R; omega

/-- **Existence for discrete Painlevé I**: for every `K : ℝ`, `quarticFreudRecBeta K` is a positive
solution of the discrete Painlevé I equation `IsPosDiscretePainleveI K`. -/
theorem isPosDiscretePainleveI_quarticFreudRecBeta (K : ℝ) :
    IsPosDiscretePainleveI K (quarticFreudRecBeta K) := by
  refine ⟨quarticFreudRecBeta_zero K, fun n hn ↦ quarticFreudRecBeta_pos K hn, fun n hn ↦ ?_⟩
  set P := gramSchmidtMonicPoly Set.univ (quarticFreudWeight K)
  set h := gramSchmidtNormSq Set.univ (quarticFreudWeight K)
  set b := quarticFreudRecBeta K
  have hO := isMonicOrthogonalOn_quarticFreudWeight K
  have hrec : ∀ k, X * P k = P (k + 1) + C (b k) * P (k - 1) := fun k ↦ by
    have hr := hO.three_term_recurrence k
    rwa [monicRecAlpha_quarticFreudWeight_eq_zero K k, C_0, zero_mul, add_zero] at hr
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  have hibp := integral_deriv_mul_quarticFreudWeight K (P (m + 1) * P m)
  have hlhs : ∫ x : ℝ, (Polynomial.derivative (P (m + 1) * P m)).eval x * quarticFreudWeight K x =
      ((m + 1 : ℕ) : ℝ) * h m := by
    have hd1 := derivative_monic_sub_eq_zero_or_lt (hO.monic (m + 1)) (hO.natDegree (m + 1))
    set D₁ := Polynomial.derivative (P (m + 1)) - C ((m + 1 : ℕ) : ℝ) * X ^ m
    have hint_D1 : ∫ x : ℝ, D₁.eval x * (P m).eval x * quarticFreudWeight K x = 0 := by
      rw [← MeasureTheory.setIntegral_univ]
      exact hO.integral_eval_mul_eq_zero_of_natDegree_lt hd1
    have hint_P1 : ∫ x : ℝ, (P (m + 1)).eval x * (Polynomial.derivative (P m)).eval x *
        quarticFreudWeight K x = 0 := by
      rw [show (fun x ↦ (P (m + 1)).eval x * (Polynomial.derivative (P m)).eval x *
          quarticFreudWeight K x) = fun x ↦ (Polynomial.derivative (P m)).eval x *
            (P (m + 1)).eval x * quarticFreudWeight K x by ext x; ring,
        ← MeasureTheory.setIntegral_univ]
      refine hO.integral_eval_mul_eq_zero_of_natDegree_lt (Or.inr ?_)
      have hle := natDegree_derivative_le (P m); rw [hO.natDegree m] at hle; omega
    have hsplit : (fun x ↦ (Polynomial.derivative (P (m + 1) * P m)).eval x *
        quarticFreudWeight K x) = fun x ↦
          (D₁.eval x * (P m).eval x * quarticFreudWeight K x +
            ((m + 1 : ℕ) : ℝ) * (x ^ m * (P m).eval x * quarticFreudWeight K x)) +
          (P (m + 1)).eval x * (Polynomial.derivative (P m)).eval x * quarticFreudWeight K x := by
      ext x; simp only [D₁, derivative_mul, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
      ring
    have hi1 : Integrable (fun x ↦ D₁.eval x * (P m).eval x * quarticFreudWeight K x) :=
      MeasureTheory.integrableOn_univ.mp (hO.integrableOn_eval_mul_eval_mul_weight D₁ (P m))
    have hi2 : Integrable
        (fun x ↦ ((m + 1 : ℕ) : ℝ) * (x ^ m * (P m).eval x * quarticFreudWeight K x)) :=
      ((MeasureTheory.integrableOn_univ.mp
        (hO.integrableOn_eval_mul_eval_mul_weight (X ^ m) (P m))).congr
        (Eventually.of_forall fun x ↦ by simp)).const_mul _
    have hi3 : Integrable (fun x ↦ (P (m + 1)).eval x * (Polynomial.derivative (P m)).eval x *
        quarticFreudWeight K x) :=
      MeasureTheory.integrableOn_univ.mp
        (hO.integrableOn_eval_mul_eval_mul_weight (P (m + 1)) (Polynomial.derivative (P m)))
    have hi12 : Integrable (fun x ↦ D₁.eval x * (P m).eval x * quarticFreudWeight K x +
        ((m + 1 : ℕ) : ℝ) * (x ^ m * (P m).eval x * quarticFreudWeight K x)) := hi1.add hi2
    rw [hsplit, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
      hint_D1, hint_P1, ← MeasureTheory.setIntegral_univ, hO.integral_pow_mul_eq_normSq m]
    ring
  have hrhs : ∫ x : ℝ, (P (m + 1) * P m).eval x * (x ^ 3 + K * x) * quarticFreudWeight K x =
      (b (m + 2) + b (m + 1) + b m + K) * h (m + 1) := by
    set Rlow : ℝ[X] := C (b m * (b (m + 1) + b m + b (m - 1) + K)) * P (m - 1) +
      C (b m * b (m - 1) * b (m - 2)) * P (m - 3)
    have hpoly : (X ^ 3 + C K * X) * P m =
        P (m + 3) + C (b (m + 2) + b (m + 1) + b m + K) * P (m + 1) + Rlow := by
      dsimp only [b]
      rw [add_mul, X_cube_mul_poly_rec (quarticFreudRecBeta_zero K) hrec m,
        mul_assoc (C K) X (P m), hrec m]
      simp only [Rlow, b, map_add, map_mul]; ring
    have hRlow_deg : Rlow = 0 ∨ Rlow.natDegree < m + 1 := Or.inr <| Nat.lt_succ_of_le <| by
      dsimp only [Rlow]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_) <;>
        exact (natDegree_C_mul_le _ _).trans (by rw [hO.natDegree]; omega)
    have hfun : (fun x ↦ (P (m + 1) * P m).eval x * (x ^ 3 + K * x) * quarticFreudWeight K x) =
        fun x ↦ ((P (m + 3)).eval x * (P (m + 1)).eval x * quarticFreudWeight K x +
          (b (m + 2) + b (m + 1) + b m + K) *
            (((P (m + 1)).eval x) ^ 2 * quarticFreudWeight K x)) +
          Rlow.eval x * (P (m + 1)).eval x * quarticFreudWeight K x := by
      ext x; have hev := congrArg (Polynomial.eval x) hpoly
      simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X] at hev ⊢
      linear_combination (P (m + 1)).eval x * quarticFreudWeight K x * hev
    have hi1 : Integrable
        (fun x ↦ (P (m + 3)).eval x * (P (m + 1)).eval x * quarticFreudWeight K x) :=
      MeasureTheory.integrableOn_univ.mp (hO.integrable (m + 3) (m + 1))
    have hi2 : Integrable (fun x ↦ (b (m + 2) + b (m + 1) + b m + K) *
        (((P (m + 1)).eval x) ^ 2 * quarticFreudWeight K x)) :=
      ((MeasureTheory.integrableOn_univ.mp (hO.integrable (m + 1) (m + 1))).const_mul
        (b (m + 2) + b (m + 1) + b m + K)).congr
        (Eventually.of_forall fun x ↦ by dsimp only; ring)
    have hi3 : Integrable (fun x ↦ Rlow.eval x * (P (m + 1)).eval x * quarticFreudWeight K x) :=
      MeasureTheory.integrableOn_univ.mp (hO.integrableOn_eval_mul_eval_mul_weight Rlow (P (m + 1)))
    have hi12 : Integrable (fun x ↦ (P (m + 3)).eval x * (P (m + 1)).eval x *
        quarticFreudWeight K x + (b (m + 2) + b (m + 1) + b m + K) *
          (((P (m + 1)).eval x) ^ 2 * quarticFreudWeight K x)) := hi1.add hi2
    rw [hfun, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
      ← MeasureTheory.setIntegral_univ, hO.integral_mul_eq_zero (by omega),
      ← MeasureTheory.setIntegral_univ, hO.integral_sq_eq (m + 1),
      ← MeasureTheory.setIntegral_univ, hO.integral_eval_mul_eq_zero_of_natDegree_lt hRlow_deg]
    ring
  rw [hlhs, hrhs] at hibp
  have hb_succ : h (m + 1) = b (m + 1) * h m := by
    dsimp only [b]; rw [quarticFreudRecBeta_apply, monicRecBeta_succ,
      div_mul_cancel₀ _ (hO.normSq_ne_zero m)]
  rw [hb_succ] at hibp
  have hcancel : (b (m + 1) * (b (m + 2) + b (m + 1) + b m + K) - ((m + 1 : ℕ) : ℝ)) * h m = 0 :=
    by linear_combination hibp.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_right (hO.normSq_ne_zero m))

/-- **Sharpness of positivity for discrete Painlevé I**: for every `K : ℝ`, the reflected sequence
`n ↦ -quarticFreudRecBeta (-K) n` satisfies `b 0 = 0`, `b n < 0` for all `n ≥ 1`, and the discrete
Painlevé I recurrence `b n * (b (n + 1) + b n + b (n - 1) + K) = n` for all `n ≥ 1`, proving that
the positivity condition in `IsPosDiscretePainleveI` cannot be omitted. -/
theorem exists_neg_discretePainleveI (K : ℝ) :
    ∃ b : ℕ → ℝ, b 0 = 0 ∧ (∀ n : ℕ, 1 ≤ n → b n < 0) ∧
      (∀ n : ℕ, 1 ≤ n → b n * (b (n + 1) + b n + b (n - 1) + K) = (n : ℝ)) ∧
      b ≠ quarticFreudRecBeta K := by
  have hc := isPosDiscretePainleveI_quarticFreudRecBeta (-K)
  refine ⟨fun n ↦ -quarticFreudRecBeta (-K) n, by simp, fun n hn ↦ neg_neg_of_pos (hc.pos hn),
    fun n hn ↦ ?_, fun heq ↦ ?_⟩
  · linear_combination hc.recurrence hn
  · have h1 : -quarticFreudRecBeta (-K) 1 = quarticFreudRecBeta K 1 := congrFun heq 1
    linarith [hc.pos le_rfl, quarticFreudRecBeta_pos K le_rfl]

/-! ### Unconditional uniqueness via Favard moment analysis (Lew--Quarles / Bonan--Nevai) -/

private noncomputable def favardPoly (b : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * favardPoly b (n + 1) - C (b (n + 1)) * favardPoly b n

private noncomputable def favardNormSq (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => b (n + 1) * favardNormSq b n

private lemma favardPoly_three_term {b : ℕ → ℝ} (hb0 : b 0 = 0) (k : ℕ) :
    X * favardPoly b k = favardPoly b (k + 1) + C (b k) * favardPoly b (k - 1) := by
  rcases k with _ | m
  · simp [favardPoly, hb0]
  · simp [favardPoly]

private lemma favardPoly_monic_and_natDegree (b : ℕ → ℝ) :
    ∀ n : ℕ, (favardPoly b n).Monic ∧ (favardPoly b n).natDegree = n
  | 0 => ⟨monic_one, natDegree_one⟩
  | 1 => ⟨monic_X, natDegree_X⟩
  | n + 2 => by
    obtain ⟨hm1, hd1⟩ := favardPoly_monic_and_natDegree b (n + 1)
    obtain ⟨_, hd0⟩ := favardPoly_monic_and_natDegree b n
    have hX_mon : (X * favardPoly b (n + 1)).Monic := monic_X.mul hm1
    have hX_deg : (X * favardPoly b (n + 1)).natDegree = n + 2 := by
      rw [natDegree_X_mul hm1.ne_zero, hd1]
    have hnlt : (C (b (n + 1)) * favardPoly b n).natDegree <
        (X * favardPoly b (n + 1)).natDegree := (natDegree_C_mul_le _ _).trans_lt (by omega)
    have hlt : (C (b (n + 1)) * favardPoly b n).degree < (X * favardPoly b (n + 1)).degree := by
      rw [Polynomial.degree_eq_natDegree hX_mon.ne_zero]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hnlt)
    simp only [favardPoly]
    exact ⟨hX_mon.sub_of_left hlt, (natDegree_sub_eq_left_of_natDegree_lt hnlt).trans hX_deg⟩

private lemma favardPoly_coeff_parity (b : ℕ → ℝ) :
    ∀ n k : ℕ, (Even n → (favardPoly b n).coeff (2 * k + 1) = 0) ∧
      (Odd n → (favardPoly b n).coeff (2 * k) = 0)
  | 0, k => ⟨fun _ ↦ by simp [favardPoly, Polynomial.coeff_one], fun ⟨m, hm⟩ ↦ by omega⟩
  | 1, k => ⟨fun ⟨m, hm⟩ ↦ by omega, fun _ ↦ by
      simp [favardPoly, coeff_X, show (1 : ℕ) ≠ 2 * k by omega]⟩
  | n + 2, k => by
    obtain ⟨he1, ho1⟩ := favardPoly_coeff_parity b (n + 1) k
    obtain ⟨he0, ho0⟩ := favardPoly_coeff_parity b n k
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
    · simp only [favardPoly, coeff_sub, mul_comm X, coeff_mul_X, coeff_C_mul,
        ho1 ⟨m - 1, by omega⟩, he0 ⟨m - 1, by omega⟩, mul_zero, sub_zero]
    · simp only [favardPoly, coeff_sub, coeff_C_mul, ho0 ⟨m - 1, by omega⟩, mul_zero, sub_zero,
        mul_comm X]
      rcases k with _ | j
      · exact coeff_mul_X_zero _
      · rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, coeff_mul_X]
        exact (favardPoly_coeff_parity b (n + 1) j).1 ⟨m, by omega⟩

private lemma favardNormSq_pos {b : ℕ → ℝ} (hb : ∀ n, 1 ≤ n → 0 < b n) :
    ∀ n : ℕ, 0 < favardNormSq b n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (hb (n + 1) (by omega)) (favardNormSq_pos hb n)

private noncomputable def favardMoment (b : ℕ → ℝ) : ℕ → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec ↦
    if n = 0 then 1
    else -∑ j ∈ (Finset.range n).attach,
      (favardPoly b n).coeff j.1 * rec j.1 (Finset.mem_range.mp j.2)

private lemma favardMoment_eq (b : ℕ → ℝ) (n : ℕ) :
    favardMoment b n = if n = 0 then 1
      else -∑ j ∈ Finset.range n, (favardPoly b n).coeff j * favardMoment b j := by
  conv_lhs => rw [favardMoment, WellFounded.fix_eq]
  split_ifs with h0
  · rfl
  · exact congrArg Neg.neg ((Finset.range n).sum_attach fun j ↦
      (favardPoly b n).coeff j * favardMoment b j)

private noncomputable def favardFunc (b : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun Q := Q.sum fun j a ↦ a * favardMoment b j
  map_add' P Q := Polynomial.sum_add_index P Q _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  map_smul' c Q := by
    rw [Polynomial.sum_smul_index' Q c (fun j a ↦ a * favardMoment b j) (fun _ ↦ zero_mul _)]
    simp only [RingHom.id_apply, smul_eq_mul, Polynomial.sum_def, mul_assoc, ← Finset.mul_sum]

private lemma favardFunc_monomial (b : ℕ → ℝ) (k : ℕ) (c : ℝ) :
    favardFunc b (monomial k c) = c * favardMoment b k :=
  Polynomial.sum_monomial_index c (fun j a ↦ a * favardMoment b j) (zero_mul _)

private lemma favardFunc_X_pow (b : ℕ → ℝ) (k : ℕ) :
    favardFunc b (X ^ k) = favardMoment b k := by
  rw [← monomial_one_right_eq_X_pow, favardFunc_monomial, one_mul]

private lemma favardFunc_one (b : ℕ → ℝ) : favardFunc b 1 = 1 := by
  have h := favardFunc_X_pow b 0; rw [pow_zero, favardMoment_eq] at h; simpa using h

private lemma favardFunc_sum_range (b : ℕ → ℝ) (Q : ℝ[X]) {d : ℕ} (hd : Q.natDegree < d) :
    favardFunc b Q = ∑ j ∈ Finset.range d, Q.coeff j * favardMoment b j :=
  Q.sum_over_range' (f := fun j a ↦ a * favardMoment b j) (fun _ ↦ zero_mul _) d hd

private lemma favardFunc_poly_of_pos (b : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    favardFunc b (favardPoly b n) = 0 := by
  obtain ⟨hmon, hdeg⟩ := favardPoly_monic_and_natDegree b n
  rw [favardFunc_sum_range b _ (by omega : (favardPoly b n).natDegree < n + 1),
    Finset.sum_range_succ]
  have hc1 : (favardPoly b n).coeff n = 1 := by have h := hmon.coeff_natDegree; rwa [hdeg] at h
  rw [hc1, one_mul, favardMoment_eq b n, ite_eq_right_iff.mpr (by omega)]; ring

private lemma favardFunc_pow_mul_poly {b : ℕ → ℝ} (hb0 : b 0 = 0) :
    ∀ j k : ℕ, (j < k → favardFunc b (X ^ j * favardPoly b k) = 0) ∧
      (j = k → favardFunc b (X ^ j * favardPoly b k) = favardNormSq b k)
  | 0, k => ⟨fun hk ↦ by simp [favardFunc_poly_of_pos b hk],
      fun hk ↦ by subst hk; simp [favardPoly, favardNormSq, favardFunc_one]⟩
  | j + 1, k => by
    have hstep : favardFunc b (X ^ (j + 1) * favardPoly b k) =
        favardFunc b (X ^ j * favardPoly b (k + 1)) +
          b k * favardFunc b (X ^ j * favardPoly b (k - 1)) := by
      have hmul : X ^ (j + 1) * favardPoly b k =
          X ^ j * favardPoly b (k + 1) + b k • (X ^ j * favardPoly b (k - 1)) := by
        rw [smul_eq_C_mul, pow_succ, mul_assoc, favardPoly_three_term hb0 k]; ring
      rw [hmul, map_add, map_smul, smul_eq_mul]
    refine ⟨fun hjk ↦ ?_, fun hjk ↦ ?_⟩
    · rw [hstep, (favardFunc_pow_mul_poly hb0 j (k + 1)).1 (by omega),
        (favardFunc_pow_mul_poly hb0 j (k - 1)).1 (by omega), mul_zero, add_zero]
    · subst hjk
      rw [hstep, (favardFunc_pow_mul_poly hb0 j (j + 2)).1 (by omega), Nat.add_sub_cancel,
        (favardFunc_pow_mul_poly hb0 j j).2 rfl, zero_add, favardNormSq]

private lemma favardFunc_mul_poly_eq_zero_of_lt {b : ℕ → ℝ} (hb0 : b 0 = 0) {Q : ℝ[X]} {k : ℕ}
    (hQ : Q = 0 ∨ Q.natDegree < k) : favardFunc b (Q * favardPoly b k) = 0 := by
  rcases hQ with rfl | hlt
  · simp
  · rw [Q.as_sum_range' k hlt, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul,
      (favardFunc_pow_mul_poly hb0 j k).1 (Finset.mem_range.mp hj), mul_zero]

private lemma favardFunc_poly_mul_poly {b : ℕ → ℝ} (hb0 : b 0 = 0) (m n : ℕ) :
    favardFunc b (favardPoly b m * favardPoly b n) =
      if m = n then favardNormSq b n else 0 := by
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · rw [ite_eq_right_iff.mpr (by omega)]
    exact favardFunc_mul_poly_eq_zero_of_lt hb0
      (Or.inr (by rw [(favardPoly_monic_and_natDegree b m).2]; exact hmn))
  · simp only [↓reduceIte]
    rcases m with _ | d
    · simp [favardPoly, favardNormSq, favardFunc_one]
    · obtain ⟨hmon, hdeg⟩ := favardPoly_monic_and_natDegree b (d + 1)
      set R := favardPoly b (d + 1) - X ^ (d + 1)
      have hR : R.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        simp only [R, coeff_sub, coeff_X_pow]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hlt
        · have h1 := hmon.coeff_natDegree; rw [hdeg] at h1; simp [h1]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp [Nat.ne_of_gt hlt]
      rw [show favardPoly b (d + 1) * favardPoly b (d + 1) =
          R * favardPoly b (d + 1) + X ^ (d + 1) * favardPoly b (d + 1) by dsimp only [R]; ring,
        map_add, favardFunc_mul_poly_eq_zero_of_lt hb0 (Or.inr (Nat.lt_succ_of_le hR)),
        (favardFunc_pow_mul_poly hb0 (d + 1) (d + 1)).2 rfl, zero_add]
  · rw [ite_eq_right_iff.mpr (by omega), mul_comm]
    exact favardFunc_mul_poly_eq_zero_of_lt hb0
      (Or.inr (by rw [(favardPoly_monic_and_natDegree b n).2]; exact hnm))

private lemma favardPoly_span_repr (b : ℕ → ℝ) (Q : ℝ[X]) (d : ℕ) (hd : Q.natDegree ≤ d) :
    ∃ c : ℕ → ℝ, Q = ∑ j ∈ Finset.range (d + 1), C (c j) * favardPoly b j := by
  induction d generalizing Q with
  | zero =>
    refine ⟨fun _ ↦ Q.coeff 0, ?_⟩
    rw [Finset.sum_range_one]; simp only [favardPoly, mul_one]
    exact eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hd)
  | succ d ih =>
    let a := Q.coeff (d + 1)
    let R := Q - C a * favardPoly b (d + 1)
    have hR : R.natDegree ≤ d := by
      obtain ⟨hm, hdg⟩ := favardPoly_monic_and_natDegree b (d + 1)
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk; simp only [R, coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hlt
      · have h1 := hm.coeff_natDegree; rw [hdg] at h1; simp [a, h1]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega),
          coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    obtain ⟨c', hc'⟩ := ih R hR
    refine ⟨fun j ↦ if j = d + 1 then a else c' j, ?_⟩
    rw [Finset.sum_range_succ]; simp only [↓reduceIte]
    have hsum : ∑ j ∈ Finset.range (d + 1),
        C (if j = d + 1 then a else c' j) * favardPoly b j = R := by
      rw [hc']
      exact Finset.sum_congr rfl fun j hj ↦ by simp [Nat.ne_of_lt (Finset.mem_range.mp hj)]
    rw [hsum]; simp [R]

private lemma favardFunc_sq_nonneg {b : ℕ → ℝ} (hb0 : b 0 = 0)
    (hb_pos : ∀ n, 1 ≤ n → 0 < b n) (Q : ℝ[X]) : 0 ≤ favardFunc b (Q ^ 2) := by
  obtain ⟨c, hc⟩ := favardPoly_span_repr b Q Q.natDegree le_rfl
  set d := Q.natDegree
  have hQ2 : Q ^ 2 = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
      (c i * c j) • (favardPoly b i * favardPoly b j) := by
    conv_lhs => rw [sq, hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_C_mul, map_mul]; ring
  rw [hQ2, map_sum]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, smul_eq_mul, favardFunc_poly_mul_poly hb0 i i]; simp only [↓reduceIte]
    exact mul_nonneg (mul_self_nonneg (c i)) (favardNormSq_pos hb_pos i).le
  · intro j _ hji
    rw [map_smul, smul_eq_mul, favardFunc_poly_mul_poly hb0 i j,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, mul_zero]
  · intro hi'; exact absurd hi hi'

private lemma favardMoment_odd_eq_zero (b : ℕ → ℝ) (k : ℕ) :
    favardMoment b (2 * k + 1) = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [favardMoment_eq b (2 * k + 1), ite_eq_right_iff.mpr (by omega), neg_eq_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [(favardPoly_coeff_parity b (2 * k + 1) j).2 ⟨k, rfl⟩, zero_mul]
    · rw [ih j (by have := Finset.mem_range.mp hm; omega), mul_zero]

private lemma favardMoment_even_recurrence {K : ℝ} {b : ℕ → ℝ} (hb : IsPosDiscretePainleveI K b)
    (m : ℕ) : favardMoment b (2 * m + 4) + K * favardMoment b (2 * m + 2) =
      ((2 * m + 1 : ℕ) : ℝ) * favardMoment b (2 * m) := by
  set L := favardFunc b
  set P := favardPoly b
  set D : ℝ[X] →ₗ[ℝ] ℝ := L.comp (LinearMap.mulLeft ℝ (X ^ 3 + C K * X) - Polynomial.derivative)
  have hD_apply : ∀ R : ℝ[X],
      D R = L ((X ^ 3 + C K * X) * R - Polynomial.derivative R) := fun _ ↦ rfl
  have hL_odd : ∀ j : ℕ, L (X ^ (2 * j + 1)) = 0 := fun j ↦ by
    dsimp only [L]; rw [favardFunc_X_pow, favardMoment_odd_eq_zero]
  have hD_even : ∀ k : ℕ, D (X ^ (2 * k)) = 0 := fun k ↦ by
    rw [hD_apply]
    rcases k with _ | j
    · rw [show (X ^ 3 + C K * X) * (X ^ 0 : ℝ[X]) - Polynomial.derivative (X ^ 0) =
        X ^ (2 * 1 + 1) + K • X ^ (2 * 0 + 1) by rw [smul_eq_C_mul]; simp,
        map_add, map_smul, smul_eq_mul, hL_odd 1, hL_odd 0]; ring
    · rw [show (X ^ 3 + C K * X) * X ^ (2 * (j + 1)) - Polynomial.derivative (X ^ (2 * (j + 1))) =
        X ^ (2 * (j + 2) + 1) + K • X ^ (2 * (j + 1) + 1) -
          ((2 * (j + 1) : ℕ) : ℝ) • X ^ (2 * j + 1) by
          rw [smul_eq_C_mul, smul_eq_C_mul, derivative_X_pow]
          simp only [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]; ring,
        map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hL_odd (j + 2), hL_odd (j + 1), hL_odd j]; ring
  have hD_prod : ∀ k : ℕ, D (P (k + 1) * P k) = 0 := fun k ↦ by
    rw [hD_apply, map_sub]
    have hrec := favardPoly_three_term hb.zero_eq
    set Rlow : ℝ[X] := C (b k * (b (k + 1) + b k + b (k - 1) + K)) * P (k - 1) +
      C (b k * b (k - 1) * b (k - 2)) * P (k - 3)
    have hpoly : (X ^ 3 + C K * X) * P k =
        P (k + 3) + C (b (k + 2) + b (k + 1) + b k + K) * P (k + 1) + Rlow := by
      dsimp only [P]
      rw [add_mul, X_cube_mul_poly_rec hb.zero_eq hrec k, mul_assoc (C K) X, hrec k]
      simp only [Rlow, P, map_add, map_mul]; ring
    have hRlow_deg : Rlow = 0 ∨ Rlow.natDegree < k + 1 := Or.inr <| Nat.lt_succ_of_le <| by
      dsimp only [Rlow, P]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_) <;>
        exact (natDegree_C_mul_le _ _).trans
          (by rw [(favardPoly_monic_and_natDegree b _).2]; omega)
    have hlhs : L ((X ^ 3 + C K * X) * (P (k + 1) * P k)) =
        ((k + 1 : ℕ) : ℝ) * favardNormSq b k := by
      have hm : (X ^ 3 + C K * X) * (P (k + 1) * P k) = P (k + 3) * P (k + 1) +
          (b (k + 2) + b (k + 1) + b k + K) • (P (k + 1) * P (k + 1)) + Rlow * P (k + 1) := by
        rw [smul_eq_C_mul, ← mul_assoc, mul_comm (X ^ 3 + C K * X), mul_assoc,
          mul_comm (P (k + 1)), ← mul_assoc, hpoly]; ring
      dsimp only [L, P] at hm ⊢
      rw [hm, map_add, map_add, map_smul, smul_eq_mul,
        favardFunc_poly_mul_poly hb.zero_eq (k + 3) (k + 1), ite_eq_right_iff.mpr (by omega),
        favardFunc_poly_mul_poly hb.zero_eq (k + 1) (k + 1),
        favardFunc_mul_poly_eq_zero_of_lt hb.zero_eq hRlow_deg]
      simp only [↓reduceIte, favardNormSq]
      have hrec' := hb.recurrence (n := k + 1) (by omega)
      rw [Nat.add_sub_cancel] at hrec'
      linear_combination hrec' * favardNormSq b k
    have hrhs : L (Polynomial.derivative (P (k + 1) * P k)) =
        ((k + 1 : ℕ) : ℝ) * favardNormSq b k := by
      obtain ⟨hmon1, hdeg1⟩ := favardPoly_monic_and_natDegree b (k + 1)
      have hd1 := derivative_monic_sub_eq_zero_or_lt hmon1 hdeg1
      set D₁ := Polynomial.derivative (P (k + 1)) - C ((k + 1 : ℕ) : ℝ) * X ^ k
      have hdm : Polynomial.derivative (P (k + 1) * P k) =
          D₁ * P k + ((k + 1 : ℕ) : ℝ) • (X ^ k * P k) +
            Polynomial.derivative (P k) * P (k + 1) := by
        rw [smul_eq_C_mul, derivative_mul]; dsimp only [D₁]; ring
      have hd0_lt : Polynomial.derivative (P k) = 0 ∨
          (Polynomial.derivative (P k)).natDegree < k + 1 := Or.inr (by
        have hle := natDegree_derivative_le (P k)
        rw [(favardPoly_monic_and_natDegree b k).2] at hle; omega)
      dsimp only [L, P] at hdm ⊢
      rw [hdm, map_add, map_add, map_smul, smul_eq_mul,
        favardFunc_mul_poly_eq_zero_of_lt hb.zero_eq hd1,
        (favardFunc_pow_mul_poly hb.zero_eq k k).2 rfl,
        favardFunc_mul_poly_eq_zero_of_lt hb.zero_eq hd0_lt]; ring
    rw [hlhs, hrhs, sub_self]
  have hD_zero : ∀ (d : ℕ) (Q : ℝ[X]), Q.natDegree ≤ d → D Q = 0 := by
    intro d
    induction d with
    | zero =>
      intro Q hQ; rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hQ)]
      rw [show (C (Q.coeff 0) : ℝ[X]) = Q.coeff 0 • X ^ (2 * 0) by rw [smul_eq_C_mul]; simp,
        map_smul, hD_even 0, smul_zero]
    | succ d ih =>
      intro Q hQ
      obtain ⟨B, hB_mon, hB_deg, hDB⟩ :
          ∃ B : ℝ[X], B.Monic ∧ B.natDegree = d + 1 ∧ D B = 0 := by
        rcases Nat.even_or_odd' (d + 1) with ⟨k, hk | hk⟩
        · exact ⟨X ^ (2 * k), monic_X_pow _, (natDegree_X_pow _).trans hk.symm, hD_even k⟩
        · obtain ⟨hm1, hd1⟩ := favardPoly_monic_and_natDegree b (k + 1)
          obtain ⟨hm0, hd0⟩ := favardPoly_monic_and_natDegree b k
          refine ⟨P (k + 1) * P k, hm1.mul hm0, ?_, hD_prod k⟩
          dsimp only [P]; rw [natDegree_mul hm1.ne_zero hm0.ne_zero, hd1, hd0]; omega
      set a := Q.coeff (d + 1)
      have hsub_deg : (Q - a • B).natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
        rw [smul_eq_C_mul, coeff_sub, coeff_C_mul]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hlt
        · have h1 := hB_mon.coeff_natDegree; rw [hB_deg] at h1; simp [a, h1]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega),
            coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      have h0 := ih (Q - a • B) hsub_deg
      rwa [map_sub, map_smul, hDB, smul_zero, sub_zero] at h0
  have hodd_eval := hD_zero (2 * m + 1) (X ^ (2 * m + 1)) (natDegree_X_pow _).le
  rw [hD_apply, show (X ^ 3 + C K * X) * X ^ (2 * m + 1) - Polynomial.derivative (X ^ (2 * m + 1)) =
      X ^ (2 * m + 4) + K • X ^ (2 * m + 2) - ((2 * m + 1 : ℕ) : ℝ) • X ^ (2 * m) by
    rw [smul_eq_C_mul, smul_eq_C_mul, derivative_X_pow, Nat.add_sub_cancel]; ring] at hodd_eval
  dsimp only [L] at hodd_eval
  rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    favardFunc_X_pow, favardFunc_X_pow, favardFunc_X_pow] at hodd_eval
  linarith

private noncomputable def taylorRemExpNeg (M : ℕ) (z : ℝ) : ℝ :=
  (-1 : ℝ) ^ M * (Real.exp (-z) - ∑ k ∈ Finset.range M, (-z) ^ k / (k.factorial : ℝ))

private lemma taylorRemExpNeg_succ (M : ℕ) (z : ℝ) :
    taylorRemExpNeg (M + 1) z = z ^ M / (M.factorial : ℝ) - taylorRemExpNeg M z := by
  simp only [taylorRemExpNeg, Finset.sum_range_succ, pow_succ]
  have hsign : (-1 : ℝ) ^ M * (-z) ^ M = z ^ M := by rw [← mul_pow]; ring_nf
  linear_combination hsign / (M.factorial : ℝ)

private lemma hasDerivAt_taylorRemExpNeg_succ (M : ℕ) (z : ℝ) :
    HasDerivAt (taylorRemExpNeg (M + 1)) (taylorRemExpNeg M z) z := by
  induction M generalizing z with
  | zero =>
    have heq : taylorRemExpNeg 1 = fun y ↦ 1 - Real.exp (-y) :=
      _root_.funext fun y ↦ by rw [taylorRemExpNeg_succ 0 y]; simp [taylorRemExpNeg]
    rw [heq]
    exact ((hasDerivAt_const z (1 : ℝ)).fun_sub
      ((hasDerivAt_id' z).fun_neg.exp)).congr_deriv (by simp [taylorRemExpNeg])
  | succ M ih =>
    rw [_root_.funext (taylorRemExpNeg_succ (M + 1))]
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ (M + 1) / ((M + 1).factorial : ℝ))
        (z ^ M / (M.factorial : ℝ)) z := by
      refine ((hasDerivAt_pow (M + 1) z).div_const ((M + 1).factorial : ℝ)).congr_deriv ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm1]
    exact (hp.fun_sub (ih z)).congr_deriv (taylorRemExpNeg_succ M z).symm

private lemma taylorRemExpNeg_nonneg : ∀ (M : ℕ) {z : ℝ}, 0 ≤ z → 0 ≤ taylorRemExpNeg M z
  | 0, z, _ => by
    simp only [taylorRemExpNeg, pow_zero, Finset.range_zero, Finset.sum_empty, sub_zero, one_mul]
    exact (Real.exp_pos _).le
  | M + 1, z, hz => by
    have h0 : taylorRemExpNeg (M + 1) 0 = 0 := by
      simp only [taylorRemExpNeg, neg_zero, Real.exp_zero]
      rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [zero_pow hk]) (by simp)]; simp
    have hdiff : Differentiable ℝ (taylorRemExpNeg (M + 1)) :=
      fun x ↦ (hasDerivAt_taylorRemExpNeg_succ M x).differentiableAt
    have hmono : MonotoneOn (taylorRemExpNeg (M + 1)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun y hy ↦ by
          rw [(hasDerivAt_taylorRemExpNeg_succ M y).deriv]
          exact taylorRemExpNeg_nonneg M (interior_subset hy)
    exact h0 ▸ hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hz hz

private lemma taylorEvenPoly_sq_bound (A x : ℝ) (hA : 0 ≤ A) (n : ℕ) :
    (∑ k ∈ Finset.range (2 * n), (-A) ^ k / (k.factorial : ℝ) * (x ^ 2) ^ k) ^ 2 ≤
      2 + 2 * (((8 * A ^ 2) ^ (2 * n) / ((2 * n).factorial : ℝ)) * Real.exp (x ^ 4 / 8)) := by
  set z : ℝ := A * x ^ 2
  have hz : 0 ≤ z := mul_nonneg hA (sq_nonneg x)
  have hsum_eq : (∑ k ∈ Finset.range (2 * n), (-A) ^ k / (k.factorial : ℝ) * (x ^ 2) ^ k) =
      ∑ k ∈ Finset.range (2 * n), (-z) ^ k / (k.factorial : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ by dsimp only [z]; rw [neg_mul_eq_neg_mul, mul_pow]; ring
  rw [hsum_eq]
  set S : ℝ := ∑ k ∈ Finset.range (2 * n), (-z) ^ k / (k.factorial : ℝ)
  have hr1 : 0 ≤ Real.exp (-z) - S := by
    have h := taylorRemExpNeg_nonneg (2 * n) hz
    simp only [taylorRemExpNeg, pow_mul (-1 : ℝ) 2 n, neg_one_sq, one_pow, one_mul] at h
    exact h
  have hr2 : Real.exp (-z) - S ≤ z ^ (2 * n) / ((2 * n).factorial : ℝ) := by
    have h := taylorRemExpNeg_nonneg (2 * n + 1) hz
    rw [taylorRemExpNeg_succ (2 * n) z, taylorRemExpNeg, pow_mul (-1 : ℝ) 2 n] at h
    norm_num at h; linarith
  have habs : |S| ≤ 1 + z ^ (2 * n) / ((2 * n).factorial : ℝ) := by
    rw [abs_le]
    have hexp1 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    constructor <;> linarith [(Real.exp_pos (-z)).le,
      show 0 ≤ z ^ (2 * n) / ((2 * n).factorial : ℝ) by positivity]
  have hsq1 : S ^ 2 ≤ 2 + 2 * (z ^ (2 * n) / ((2 * n).factorial : ℝ)) ^ 2 := by
    have h1 : S ^ 2 ≤ (1 + z ^ (2 * n) / ((2 * n).factorial : ℝ)) ^ 2 := by
      rw [← sq_abs S]; exact pow_le_pow_left₀ (abs_nonneg S) habs 2
    nlinarith [sq_nonneg (1 - z ^ (2 * n) / ((2 * n).factorial : ℝ))]
  have hexp_term : (x ^ 4 / 8) ^ (2 * n) / ((2 * n).factorial : ℝ) ≤ Real.exp (x ^ 4 / 8) :=
    Real.pow_div_factorial_le_exp (x ^ 4 / 8) (by positivity) (2 * n)
  have hrew : (z ^ (2 * n) / ((2 * n).factorial : ℝ)) ^ 2 =
      ((8 * A ^ 2) ^ (2 * n) / ((2 * n).factorial : ℝ)) *
        ((x ^ 4 / 8) ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
    have hnum : (z ^ (2 * n)) ^ 2 = (8 * A ^ 2) ^ (2 * n) * (x ^ 4 / 8) ^ (2 * n) := by
      dsimp only [z]; rw [← pow_mul, mul_comm (2 * n) 2, pow_mul, ← mul_pow]; congr 1; ring
    rw [div_pow, hnum, sq ((2 * n).factorial : ℝ), ← mul_div_mul_comm]
  have hcoeff_nn : 0 ≤ (8 * A ^ 2) ^ (2 * n) / ((2 * n).factorial : ℝ) := by positivity
  linarith [mul_le_mul_of_nonneg_left hexp_term hcoeff_nn]

private lemma exp_eighth_mul_quarticFreudWeight_le (K x : ℝ) :
    Real.exp (x ^ 4 / 8) * quarticFreudWeight K x ≤
      Real.exp ((K - 2) ^ 2 / 2) * Real.exp (-(x ^ 2)) := by
  rw [quarticFreudWeight_apply, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hid : x ^ 4 / 8 + -(x ^ 4 / 4 + K * x ^ 2 / 2) =
      (K - 2) ^ 2 / 2 + -(x ^ 2) - (x ^ 2 + 2 * (K - 2)) ^ 2 / 8 := by ring
  linarith [sq_nonneg (x ^ 2 + 2 * (K - 2))]

/-- **Lew--Quarles / Bonan--Nevai uniqueness**: for every `K : ℝ`, any positive solution `b` of
`IsPosDiscretePainleveI K` coincides with `quarticFreudRecBeta K`. -/
theorem eq_quarticFreudRecBeta_of_isPosDiscretePainleveI {K : ℝ} {b : ℕ → ℝ}
    (hb : IsPosDiscretePainleveI K b) :
    b = quarticFreudRecBeta K := by
  set L := favardFunc b
  set f : ℝ → ℕ → ℝ := fun c m ↦ ∫ x : ℝ, x ^ (2 * m) * quarticFreudWeight c x
  have hf_pos : ∀ (c : ℝ) (m : ℕ), 0 < f c m := fun c m ↦ by
    dsimp only [f]; rw [← MeasureTheory.setIntegral_univ]
    convert integral_sq_eval_mul_quarticFreudWeight_pos c (pow_ne_zero m X_ne_zero) using 1
    exact setIntegral_congr_fun MeasurableSet.univ fun x _ ↦ by
      simp only [eval_pow, eval_X, ← pow_mul, mul_comm m 2]
  have hf_rec : ∀ (c : ℝ) (m : ℕ),
      f c (m + 2) + c * f c (m + 1) = ((2 * m + 1 : ℕ) : ℝ) * f c m := fun c m ↦ by
    have hibp := integral_deriv_mul_quarticFreudWeight c (X ^ (2 * m + 1))
    have hlhs : ∫ x : ℝ, (Polynomial.derivative (X ^ (2 * m + 1) : ℝ[X])).eval x *
        quarticFreudWeight c x = ((2 * m + 1 : ℕ) : ℝ) * f c m := by
      rw [derivative_X_pow, Nat.add_sub_cancel]; dsimp only [f]; rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_assoc])
    have hrhs : ∫ x : ℝ, (X ^ (2 * m + 1) : ℝ[X]).eval x * (x ^ 3 + c * x) *
        quarticFreudWeight c x = f c (m + 2) + c * f c (m + 1) := by
      have hi1 := integrable_pow_mul_quarticFreudWeight c (2 * (m + 2))
      have hi2 := (integrable_pow_mul_quarticFreudWeight c (2 * (m + 1))).const_mul c
      have hfun : (fun x : ℝ ↦ (X ^ (2 * m + 1) : ℝ[X]).eval x * (x ^ 3 + c * x) *
          quarticFreudWeight c x) = fun x ↦ x ^ (2 * (m + 2)) * quarticFreudWeight c x +
            c * (x ^ (2 * (m + 1)) * quarticFreudWeight c x) := by
        ext x; simp only [eval_pow, eval_X]; ring
      rw [hfun, integral_add hi1 hi2, integral_const_mul]
    linarith
  set g : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ m * f (-K) m
  have hg_rec : ∀ m : ℕ, g (m + 2) + K * g (m + 1) = ((2 * m + 1 : ℕ) : ℝ) * g m := fun m ↦ by
    dsimp only [g]; linear_combination (-1 : ℝ) ^ m * hf_rec (-K) m
  set det : ℝ := f K 0 * g 1 - f K 1 * g 0
  have hdet_neg : det < 0 := by
    have hdet_eq : det = -(f K 0 * f (-K) 1 + f K 1 * f (-K) 0) := by dsimp only [det, g]; ring
    linarith [hdet_eq, mul_pos (hf_pos K 0) (hf_pos (-K) 1), mul_pos (hf_pos K 1) (hf_pos (-K) 0)]
  set α : ℝ := (favardMoment b 0 * g 1 - favardMoment b 2 * g 0) / det
  set β : ℝ := (f K 0 * favardMoment b 2 - f K 1 * favardMoment b 0) / det
  have hmom_lin : ∀ m : ℕ, favardMoment b (2 * m) = α * f K m + β * g m := by
    suffices h : ∀ m : ℕ, favardMoment b (2 * m) = α * f K m + β * g m ∧
        favardMoment b (2 * (m + 1)) = α * f K (m + 1) + β * g (m + 1) from fun m ↦ (h m).1
    intro m
    induction m with
    | zero =>
      have hd0 : f K 0 * g 1 - f K 1 * g 0 ≠ 0 := hdet_neg.ne
      have hd0' : g 1 * f K 0 - g 0 * f K 1 ≠ 0 := fun h ↦ hd0 (by linear_combination h)
      dsimp only [α, β, det]; constructor <;> { field_simp [hd0, hd0']; ring }
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [show 2 * (m + 2) = 2 * m + 4 by ring]
      linear_combination favardMoment_even_recurrence hb m - α * hf_rec K m - β * hg_rec m +
        ((2 * m + 1 : ℕ) : ℝ) * ih.1 - K * ih.2
  have hL_comp_sq : ∀ R : ℝ[X], L (R.comp (X ^ 2)) =
      α * (∫ x : ℝ, R.eval (x ^ 2) * quarticFreudWeight K x) +
        β * (∫ t : ℝ, R.eval (-(t ^ 2)) * quarticFreudWeight (-K) t) := fun R ↦ by
    set d := R.natDegree + 1
    have hR : R = ∑ m ∈ Finset.range d, C (R.coeff m) * X ^ m := by
      conv_lhs => rw [R.as_sum_range' d (Nat.lt_succ_self _)]
      exact Finset.sum_congr rfl fun m _ ↦ C_mul_X_pow_eq_monomial.symm
    have hcomp : R.comp (X ^ 2) = ∑ m ∈ Finset.range d, R.coeff m • X ^ (2 * m) := by
      conv_lhs => rw [hR]
      rw [sum_comp]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [smul_eq_C_mul, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul]
    rw [hcomp, map_sum]
    have hlhs : (∑ m ∈ Finset.range d, L (R.coeff m • X ^ (2 * m))) =
        α * (∑ m ∈ Finset.range d, R.coeff m * f K m) +
          β * (∑ m ∈ Finset.range d, R.coeff m * g m) := by
      dsimp only [L]
      simp_rw [map_smul, smul_eq_mul, favardFunc_X_pow, hmom_lin]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hi1 : ∫ x : ℝ, R.eval (x ^ 2) * quarticFreudWeight K x =
        ∑ m ∈ Finset.range d, R.coeff m * f K m := by
      have hfun : (fun x : ℝ ↦ R.eval (x ^ 2) * quarticFreudWeight K x) =
          fun x ↦ ∑ m ∈ Finset.range d, R.coeff m * (x ^ (2 * m) * quarticFreudWeight K x) := by
        ext x; rw [R.eval_eq_sum_range, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [← pow_mul]; ring
      rw [hfun, integral_finsetSum _ fun m _ ↦
        (integrable_pow_mul_quarticFreudWeight K (2 * m)).const_mul _]
      exact Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
    have hi2 : ∫ t : ℝ, R.eval (-(t ^ 2)) * quarticFreudWeight (-K) t =
        ∑ m ∈ Finset.range d, R.coeff m * g m := by
      have hfun : (fun t : ℝ ↦ R.eval (-(t ^ 2)) * quarticFreudWeight (-K) t) = fun t ↦
          ∑ m ∈ Finset.range d,
            (R.coeff m * (-1 : ℝ) ^ m) * (t ^ (2 * m) * quarticFreudWeight (-K) t) := by
        ext t; rw [R.eval_eq_sum_range, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [neg_eq_neg_one_mul (t ^ 2), mul_pow, ← pow_mul]; ring
      rw [hfun, integral_finsetSum _ fun m _ ↦
        (integrable_pow_mul_quarticFreudWeight (-K) (2 * m)).const_mul _]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [integral_const_mul]; dsimp only [g, f]; ring
    rw [hlhs, hi1, hi2]
  have hβ_zero : β = 0 := by
    by_contra hβ_ne
    set cIcc : ℝ := ∫ t in Set.Icc (1 : ℝ) 2, quarticFreudWeight (-K) t
    have hc_pos : 0 < cIcc := by
      have hcont : Continuous (quarticFreudWeight (-K)) := by
        rw [quarticFreudWeight_def]; fun_prop
      have hp := intervalIntegral.integral_pos (by norm_num : (1 : ℝ) < 2) hcont.continuousOn
        (fun t _ ↦ (quarticFreudWeight_pos (-K) t).le)
        ⟨1, Set.left_mem_Icc.mpr (by norm_num), quarticFreudWeight_pos (-K) 1⟩
      rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hp
      exact lt_of_lt_of_le hp (setIntegral_mono_set
        ((integrable_pow_mul_quarticFreudWeight (-K) 0).congr
          (Eventually.of_forall fun t ↦ by simp)).integrableOn
        (Eventually.of_forall fun t ↦ (quarticFreudWeight_pos (-K) t).le)
        (Eventually.of_forall fun _ ht ↦ Set.Ioc_subset_Icc_self ht))
    set C₁ : ℝ := ∫ x : ℝ, (1 + x ^ 2) * quarticFreudWeight K x
    set wDom : ℝ → ℝ := fun x ↦
      (1 + x ^ 2) * (Real.exp ((K - 2) ^ 2 / 2) * Real.exp (-(x ^ 2)))
    have hwDom_int : Integrable wDom := by
      have h0 : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2))) := by
        simpa using integrable_abs_pow_mul_exp_neg_sq 0
      have h2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(x ^ 2))) := by
        simpa [sq_abs] using integrable_abs_pow_mul_exp_neg_sq 2
      exact ((h0.add h2).const_mul (Real.exp ((K - 2) ^ 2 / 2))).congr
        (Eventually.of_forall fun x ↦ by dsimp only [wDom, Pi.add_apply]; ring)
    set C₂ : ℝ := ∫ x : ℝ, wDom x
    have hC₁_nn : 0 ≤ C₁ := integral_nonneg fun x ↦
      mul_nonneg (by positivity) (quarticFreudWeight_pos K x).le
    have hC₂_nn : 0 ≤ C₂ := integral_nonneg fun x ↦ by dsimp only [wDom]; positivity
    set A : ℝ := max 1 ((4 * |α| * C₁ + 2) / (|β| * cIcc))
    have hA1 : 1 ≤ A := le_max_left _ _
    have hA_nn : 0 ≤ A := by linarith
    have hβ_abs_pos : 0 < |β| * cIcc := mul_pos (abs_pos.mpr hβ_ne) hc_pos
    have hA_big : 4 * |α| * C₁ + 2 ≤ |β| * cIcc * A ^ 2 :=
      ((div_le_iff₀' hβ_abs_pos).mp (le_max_right _ _)).trans
        ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hA_nn hA1) hβ_abs_pos.le).trans_eq
          (by ring))
    set S : ℕ → ℝ[X] := fun n ↦
      ∑ k ∈ Finset.range (2 * n), C ((-A) ^ k / (k.factorial : ℝ)) * X ^ k
    have hlim0 : Tendsto (fun n : ℕ ↦ (8 * A ^ 2) ^ (2 * n) / ((2 * n).factorial : ℝ))
        atTop (𝓝 0) :=
      (Real.summable_pow_div_factorial (8 * A ^ 2)).tendsto_atTop_zero.comp
        (tendsto_id.const_mul_atTop' (by decide : 0 < 2))
    have hlim_err : Tendsto
        (fun n : ℕ ↦ 2 * |α| * C₂ * ((8 * A ^ 2) ^ (2 * n) / ((2 * n).factorial : ℝ)))
        atTop (𝓝 0) := by simpa using hlim0.const_mul (2 * |α| * C₂)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_err.eventually (Iio_mem_nhds zero_lt_one))
    set n : ℕ := max N 1
    have hn1 : 1 ≤ n := le_max_right N 1
    set ε : ℝ := (8 * A ^ 2) ^ (2 * n) / ((2 * n).factorial : ℝ)
    have herr_lt : 2 * |α| * C₂ * ε < 1 := hN n (le_max_left N 1)
    have hJ_ub : ∀ p : ℕ, p ≤ 1 →
        |∫ x : ℝ, (x ^ 2) ^ p * ((S n).eval (x ^ 2)) ^ 2 * quarticFreudWeight K x| ≤
          2 * C₁ + 2 * C₂ * ε := fun p hp ↦ by
      rw [abs_of_nonneg (integral_nonneg fun x ↦ mul_nonneg
        (mul_nonneg (pow_nonneg (sq_nonneg x) p) (sq_nonneg _)) (quarticFreudWeight_pos K x).le)]
      have hlhs_int : Integrable (fun x : ℝ ↦
          (x ^ 2) ^ p * ((S n).eval (x ^ 2)) ^ 2 * quarticFreudWeight K x) := by
        convert integrable_eval_mul_quarticFreudWeight K
          ((X ^ 2) ^ p * ((S n).comp (X ^ 2)) ^ 2) using 1
        ext x; simp [eval_pow, eval_comp]
      have hC₁_int : Integrable (fun x : ℝ ↦ 2 * ((1 + x ^ 2) * quarticFreudWeight K x)) :=
        (((integrable_pow_mul_quarticFreudWeight K 0).add
          (integrable_pow_mul_quarticFreudWeight K 2)).congr
          (Eventually.of_forall fun x ↦ by simp [Pi.add_apply]; ring)).const_mul 2
      have hle_pt : ∀ x : ℝ,
          (x ^ 2) ^ p * ((S n).eval (x ^ 2)) ^ 2 * quarticFreudWeight K x ≤
            2 * ((1 + x ^ 2) * quarticFreudWeight K x) + (2 * ε) * wDom x := fun x ↦ by
        have hp_le : (x ^ 2) ^ p ≤ 1 + x ^ 2 := by interval_cases p <;> simp [sq_nonneg x]
        have hSev : (S n).eval (x ^ 2) =
            ∑ k ∈ Finset.range (2 * n), (-A) ^ k / (k.factorial : ℝ) * (x ^ 2) ^ k := by
          simp [S, eval_finsetSum]
        have htb := taylorEvenPoly_sq_bound A x hA_nn n
        rw [← hSev] at htb
        have hexp_w := exp_eighth_mul_quarticFreudWeight_le K x
        have hw_pos := (quarticFreudWeight_pos K x).le
        have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
        calc (x ^ 2) ^ p * ((S n).eval (x ^ 2)) ^ 2 * quarticFreudWeight K x
            ≤ (1 + x ^ 2) * (2 + 2 * (ε * Real.exp (x ^ 4 / 8))) * quarticFreudWeight K x := by
              gcongr
          _ = 2 * ((1 + x ^ 2) * quarticFreudWeight K x) +
                (2 * ε) * ((1 + x ^ 2) * (Real.exp (x ^ 4 / 8) * quarticFreudWeight K x)) := by ring
          _ ≤ 2 * ((1 + x ^ 2) * quarticFreudWeight K x) + (2 * ε) * wDom x := by
              dsimp only [wDom]; gcongr
      have hrhs_int : Integrable (fun x : ℝ ↦
          2 * ((1 + x ^ 2) * quarticFreudWeight K x) + (2 * ε) * wDom x) :=
        hC₁_int.add (hwDom_int.const_mul (2 * ε))
      refine (integral_mono hlhs_int hrhs_int hle_pt).trans_eq ?_
      rw [integral_add hC₁_int (hwDom_int.const_mul _), integral_const_mul, integral_const_mul]
      dsimp only [C₁, C₂]; ring
    have hI_lb : ∀ p : ℕ, p ≤ 1 → A ^ 2 * cIcc ≤
        ∫ t : ℝ, (t ^ 2) ^ p * ((S n).eval (-(t ^ 2))) ^ 2 * quarticFreudWeight (-K) t :=
      fun p hp ↦ by
        have hint : Integrable (fun t : ℝ ↦
            (t ^ 2) ^ p * ((S n).eval (-(t ^ 2))) ^ 2 * quarticFreudWeight (-K) t) := by
          convert integrable_eval_mul_quarticFreudWeight (-K)
            ((X ^ 2) ^ p * ((S n).comp (-(X ^ 2))) ^ 2) using 1
          ext t; simp [eval_pow, eval_comp]
        have hset_le : ∫ t in Set.Icc (1 : ℝ) 2,
              (t ^ 2) ^ p * ((S n).eval (-(t ^ 2))) ^ 2 * quarticFreudWeight (-K) t ≤
            ∫ t : ℝ, (t ^ 2) ^ p * ((S n).eval (-(t ^ 2))) ^ 2 * quarticFreudWeight (-K) t := by
          conv_rhs => rw [← MeasureTheory.setIntegral_univ]
          exact setIntegral_mono_set hint.integrableOn
            (Eventually.of_forall fun t ↦ mul_nonneg
              (mul_nonneg (pow_nonneg (sq_nonneg t) p) (sq_nonneg _))
              (quarticFreudWeight_pos (-K) t).le)
            (Eventually.of_forall fun t _ ↦ Set.mem_univ t)
        have hc_int : IntegrableOn (fun t : ℝ ↦ A ^ 2 * quarticFreudWeight (-K) t) (Set.Icc 1 2) :=
          (((integrable_pow_mul_quarticFreudWeight (-K) 0).const_mul (A ^ 2)).congr
            (Eventually.of_forall fun t ↦ by simp)).integrableOn
        have hpt_Icc : ∀ t ∈ Set.Icc (1 : ℝ) 2, A ^ 2 * quarticFreudWeight (-K) t ≤
            (t ^ 2) ^ p * ((S n).eval (-(t ^ 2))) ^ 2 * quarticFreudWeight (-K) t := fun t ht ↦ by
          have ht1 : 1 ≤ t ^ 2 := by nlinarith [ht.1]
          have hp1 : 1 ≤ (t ^ 2) ^ p := one_le_pow₀ ht1
          have hS_ge : A ≤ (S n).eval (-(t ^ 2)) := by
            have hSev : (S n).eval (-(t ^ 2)) =
                ∑ k ∈ Finset.range (2 * n), (A * t ^ 2) ^ k / (k.factorial : ℝ) := by
              simp only [S, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [div_mul_eq_mul_div, ← mul_pow]; congr 2; ring
            rw [hSev]
            have h2 := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega : 2 ≤ 2 * n)) fun k _ _ ↦
                show 0 ≤ (A * t ^ 2) ^ k / (k.factorial : ℝ) by positivity
            rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
            simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
              Nat.factorial_one] at h2
            linarith [le_mul_of_one_le_right hA_nn ht1]
          have hA2 : A ^ 2 ≤ (t ^ 2) ^ p * ((S n).eval (-(t ^ 2))) ^ 2 := by
            simpa only [one_mul] using mul_le_mul hp1 (pow_le_pow_left₀ hA_nn hS_ge 2)
              (sq_nonneg A) (by positivity)
          exact mul_le_mul_of_nonneg_right hA2 (quarticFreudWeight_pos (-K) t).le
        refine (?_ : A ^ 2 * cIcc ≤ _).trans hset_le
        rw [show A ^ 2 * cIcc = ∫ t in Set.Icc (1 : ℝ) 2, A ^ 2 * quarticFreudWeight (-K) t by
          dsimp only [cIcc]; rw [integral_const_mul]]
        exact setIntegral_mono_on hc_int hint.integrableOn measurableSet_Icc hpt_Icc
    rcases lt_or_gt_of_ne hβ_ne with hβ_neg | hβ_pos
    · have hnn := favardFunc_sq_nonneg hb.zero_eq (fun m hm ↦ hb.pos hm) ((S n).comp (X ^ 2))
      rw [← pow_comp, hL_comp_sq ((S n) ^ 2)] at hnn; simp only [eval_pow] at hnn
      have hJ0 := hJ_ub 0 (by decide); simp only [pow_zero, one_mul] at hJ0
      have hI0 := hI_lb 0 (by decide); simp only [pow_zero, one_mul] at hI0
      have hαJ : α * (∫ x : ℝ, ((S n).eval (x ^ 2)) ^ 2 * quarticFreudWeight K x) ≤
          2 * |α| * C₁ + 2 * |α| * C₂ * ε := by
        refine ((le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left hJ0 (abs_nonneg α)))).trans_eq (by ring)
      have hβI : β * (∫ t : ℝ, ((S n).eval (-(t ^ 2))) ^ 2 * quarticFreudWeight (-K) t) ≤
          -|β| * cIcc * A ^ 2 := by rw [abs_of_neg hβ_neg, neg_neg]; nlinarith
      linarith [mul_nonneg (abs_nonneg α) hC₁_nn]
    · have hnn := favardFunc_sq_nonneg hb.zero_eq (fun m hm ↦ hb.pos hm) (X * (S n).comp (X ^ 2))
      have hcomp_id : (X * (S n).comp (X ^ 2)) ^ 2 = (X * (S n) ^ 2).comp (X ^ 2) := by
        simp [mul_pow, pow_comp, mul_comp]
      rw [hcomp_id, hL_comp_sq (X * (S n) ^ 2)] at hnn
      simp only [eval_mul, eval_X, eval_pow] at hnn
      have hneg_int : (∫ t : ℝ, -(t ^ 2) * ((S n).eval (-(t ^ 2))) ^ 2 *
          quarticFreudWeight (-K) t) =
          -(∫ t : ℝ, t ^ 2 * ((S n).eval (-(t ^ 2))) ^ 2 * quarticFreudWeight (-K) t) := by
        rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
      rw [hneg_int] at hnn
      have hJ1 := hJ_ub 1 le_rfl; simp only [pow_one] at hJ1
      have hI1 := hI_lb 1 le_rfl; simp only [pow_one] at hI1
      have hαJ : α * (∫ x : ℝ, x ^ 2 * ((S n).eval (x ^ 2)) ^ 2 * quarticFreudWeight K x) ≤
          2 * |α| * C₁ + 2 * |α| * C₂ * ε := by
        refine ((le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left hJ1 (abs_nonneg α)))).trans_eq (by ring)
      have hβI : β * -(∫ t : ℝ, t ^ 2 * ((S n).eval (-(t ^ 2))) ^ 2 *
          quarticFreudWeight (-K) t) ≤ -|β| * cIcc * A ^ 2 := by rw [abs_of_pos hβ_pos]; nlinarith
      linarith [mul_nonneg (abs_nonneg α) hC₁_nn]
  have h1_eq : 1 = α * f K 0 := by
    have h0 := hmom_lin 0
    simp only [Nat.mul_zero, favardMoment_eq b 0, ↓reduceIte, hβ_zero, zero_mul, add_zero] at h0
    exact h0
  have hα_pos : 0 < α := pos_of_mul_pos_left (h1_eq ▸ zero_lt_one) (hf_pos K 0).le
  have hL_eq_int : ∀ Q : ℝ[X],
      L Q = α * ∫ x in Set.univ, Q.eval x * quarticFreudWeight K x := fun Q ↦ by
    set d := Q.natDegree + 1
    rw [MeasureTheory.setIntegral_univ, favardFunc_sum_range b Q (Nat.lt_succ_self _)]
    have hfun : (fun x : ℝ ↦ Q.eval x * quarticFreudWeight K x) =
        fun x ↦ ∑ j ∈ Finset.range d, Q.coeff j * (x ^ j * quarticFreudWeight K x) := by
      ext x; rw [Q.eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun, integral_finsetSum _ fun j _ ↦
      (integrable_pow_mul_quarticFreudWeight K j).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · rw [hmom_lin m, hβ_zero, zero_mul, add_zero]; dsimp only [f]; ring
    · rw [favardMoment_odd_eq_zero b m, integral_odd_mul_quarticFreudWeight K m]; ring
  have hfav_ortho : IsMonicOrthogonalOn Set.univ (quarticFreudWeight K) (favardPoly b)
      (fun n ↦ favardNormSq b n / α) := by
    refine ⟨fun n ↦ (favardPoly_monic_and_natDegree b n).1,
      fun n ↦ (favardPoly_monic_and_natDegree b n).2,
      fun m n ↦ (integrable_eval_mul_quarticFreudWeight K
        (favardPoly b m * favardPoly b n)).integrableOn.congr_fun
        (fun x _ ↦ by simp) MeasurableSet.univ,
      fun m n ↦ (integrable_eval_mul_quarticFreudWeight K
        (X * favardPoly b m * favardPoly b n)).integrableOn.congr_fun
        (fun x _ ↦ by simp) MeasurableSet.univ,
      fun n ↦ div_pos (favardNormSq_pos hb.2.1 n) hα_pos, fun m n ↦ ?_⟩
    have hl := hL_eq_int (favardPoly b m * favardPoly b n)
    rw [favardFunc_poly_mul_poly hb.zero_eq m n] at hl
    rw [show (∫ x in Set.univ, (favardPoly b m).eval x * (favardPoly b n).eval x *
        quarticFreudWeight K x) = ∫ x in Set.univ,
          (favardPoly b m * favardPoly b n).eval x * quarticFreudWeight K x from
      setIntegral_congr_fun MeasurableSet.univ fun x _ ↦ by simp]
    have hdiv := congrArg (· / α) hl.symm
    rw [mul_div_cancel_left₀ _ hα_pos.ne'] at hdiv; rw [hdiv]; split_ifs <;> simp
  have hh_eq : gramSchmidtNormSq Set.univ (quarticFreudWeight K) =
      fun n ↦ favardNormSq b n / α :=
    ((isMonicOrthogonalOn_quarticFreudWeight K).eq_of_isMonicOrthogonalOn hfav_ortho).2
  ext n
  rcases n with _ | m
  · rw [hb.zero_eq, quarticFreudRecBeta_zero]
  · rw [quarticFreudRecBeta_apply, monicRecBeta_succ, hh_eq]
    dsimp only [favardNormSq]
    have hfn : favardNormSq b m ≠ 0 := (favardNormSq_pos hb.2.1 m).ne'
    field_simp [hα_pos.ne', hfn]

/-- Uniqueness of positive solutions to the discrete Painlevé I equation for any `K : ℝ`. -/
theorem isPosDiscretePainleveI_unique {K : ℝ} {b₁ b₂ : ℕ → ℝ}
    (hb₁ : IsPosDiscretePainleveI K b₁) (hb₂ : IsPosDiscretePainleveI K b₂) :
    b₁ = b₂ :=
  (eq_quarticFreudRecBeta_of_isPosDiscretePainleveI hb₁).trans
    (eq_quarticFreudRecBeta_of_isPosDiscretePainleveI hb₂).symm

/-- **Unconditional existence and uniqueness for discrete Painlevé I**: for every `K : ℝ`, there
exists a unique positive solution `b : ℕ → ℝ` satisfying `IsPosDiscretePainleveI K b`. -/
theorem existsUnique_isPosDiscretePainleveI (K : ℝ) :
    ∃! b : ℕ → ℝ, IsPosDiscretePainleveI K b :=
  ⟨quarticFreudRecBeta K, isPosDiscretePainleveI_quarticFreudRecBeta K,
    fun _ hb ↦ eq_quarticFreudRecBeta_of_isPosDiscretePainleveI hb⟩

/-! ### Discrete Painlevé $\mathrm{I}^{(2)}$ and the open positive-uniqueness conjecture -/

/-- A lattice sequence `b : ℤ → ℝ` is a positive solution of the fourth-order discrete Painlevé
$\mathrm{I}^{(2)}$ string equation with parameters `τ, t : ℝ` if `b k = 0` for all `k ≤ 0`,
`b n > 0` for all `n ≥ 1`, and for every `n ≥ 1`,
`6 b_n (b_{n+2} b_{n+1} + b_{n+1}^2 + 2 b_{n+1} b_n + b_{n+1} b_{n-1} + b_n^2 + 2 b_n b_{n-1} +
  b_{n-1}^2 + b_{n-1} b_{n-2}) - 4 τ b_n (b_{n+1} + b_n + b_{n-1}) - 2 t b_n = n`. -/
def IsPosDiscretePainleveI2 (τ t : ℝ) (b : ℤ → ℝ) : Prop :=
  (∀ k : ℤ, k ≤ 0 → b k = 0) ∧
    (∀ n : ℕ, 1 ≤ n → 0 < b (n : ℤ)) ∧
    ∀ n : ℕ, 1 ≤ n →
      6 * b (n : ℤ) *
          (b ((n : ℤ) + 2) * b ((n : ℤ) + 1) + (b ((n : ℤ) + 1)) ^ 2 +
            2 * b ((n : ℤ) + 1) * b (n : ℤ) + b ((n : ℤ) + 1) * b ((n : ℤ) - 1) +
            (b (n : ℤ)) ^ 2 + 2 * b (n : ℤ) * b ((n : ℤ) - 1) + (b ((n : ℤ) - 1)) ^ 2 +
            b ((n : ℤ) - 1) * b ((n : ℤ) - 2)) -
        4 * τ * b (n : ℤ) * (b ((n : ℤ) + 1) + b (n : ℤ) + b ((n : ℤ) - 1)) -
        2 * t * b (n : ℤ) = (n : ℝ)

theorem isPosDiscretePainleveI2_def (τ t : ℝ) (b : ℤ → ℝ) :
    IsPosDiscretePainleveI2 τ t b =
      ((∀ k : ℤ, k ≤ 0 → b k = 0) ∧ (∀ n : ℕ, 1 ≤ n → 0 < b (n : ℤ)) ∧
        ∀ n : ℕ, 1 ≤ n →
          6 * b (n : ℤ) * (b ((n : ℤ) + 2) * b ((n : ℤ) + 1) + (b ((n : ℤ) + 1)) ^ 2 +
            2 * b ((n : ℤ) + 1) * b (n : ℤ) + b ((n : ℤ) + 1) * b ((n : ℤ) - 1) +
            (b (n : ℤ)) ^ 2 + 2 * b (n : ℤ) * b ((n : ℤ) - 1) + (b ((n : ℤ) - 1)) ^ 2 +
            b ((n : ℤ) - 1) * b ((n : ℤ) - 2)) -
            4 * τ * b (n : ℤ) * (b ((n : ℤ) + 1) + b (n : ℤ) + b ((n : ℤ) - 1)) -
            2 * t * b (n : ℤ) = (n : ℝ)) := by rfl

@[simp, grind =]
theorem isPosDiscretePainleveI2_iff {τ t : ℝ} {b : ℤ → ℝ} :
    IsPosDiscretePainleveI2 τ t b ↔
      (∀ k : ℤ, k ≤ 0 → b k = 0) ∧ (∀ n : ℕ, 1 ≤ n → 0 < b (n : ℤ)) ∧
        ∀ n : ℕ, 1 ≤ n →
          6 * b (n : ℤ) * (b ((n : ℤ) + 2) * b ((n : ℤ) + 1) + (b ((n : ℤ) + 1)) ^ 2 +
            2 * b ((n : ℤ) + 1) * b (n : ℤ) + b ((n : ℤ) + 1) * b ((n : ℤ) - 1) +
            (b (n : ℤ)) ^ 2 + 2 * b (n : ℤ) * b ((n : ℤ) - 1) + (b ((n : ℤ) - 1)) ^ 2 +
            b ((n : ℤ) - 1) * b ((n : ℤ) - 2)) -
            4 * τ * b (n : ℤ) * (b ((n : ℤ) + 1) + b (n : ℤ) + b ((n : ℤ) - 1)) -
            2 * t * b (n : ℤ) = (n : ℝ) := by rfl

/-- **Uniqueness conjecture for positive solutions of discrete Painlevé $\mathrm{I}^{(2)}$**
(Clarkson, Jordaan, and Loureiro, *Nonlinearity*, 2026): for all `τ, κ : ℝ`, there exists a unique
positive solution `b : ℤ → ℝ` of `IsPosDiscretePainleveI2 τ (-κ * τ ^ 2) b`. -/
def DiscretePainleveI2UniquePosConjecture : Prop :=
  ∀ τ κ : ℝ, ∃! b : ℤ → ℝ, IsPosDiscretePainleveI2 τ (-κ * τ ^ 2) b

theorem discretePainleveI2UniquePosConjecture_def :
    DiscretePainleveI2UniquePosConjecture =
      ∀ τ κ : ℝ, ∃! b : ℤ → ℝ, IsPosDiscretePainleveI2 τ (-κ * τ ^ 2) b := by rfl

@[simp, grind =]
theorem discretePainleveI2UniquePosConjecture_iff :
    DiscretePainleveI2UniquePosConjecture ↔
      ∀ τ κ : ℝ, ∃! b : ℤ → ℝ, IsPosDiscretePainleveI2 τ (-κ * τ ^ 2) b := by rfl

end Polynomial

end

