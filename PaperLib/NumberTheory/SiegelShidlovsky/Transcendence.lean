module

public import PaperLib.NumberTheory.SiegelShidlovsky.Basic
public import PaperLib.NumberTheory.SiegelShidlovsky.ExponentialIntegral
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Transcendence and Irrationality of Exponential-Integral Values via Siegel–Shidlovsky

This module combines the Siegel–Shidlovsky theorem
(`SiegelShidlovsky.IsSiegelShidlovskySolution.algebraicIndependent_eval`) with the unconditional
$E$-function, inhomogeneous differential-system, and functional algebraic independence theorems for
`![Complex.exp, complexExpIntegralSeries]` from
`PaperLib.NumberTheory.SiegelShidlovsky.ExponentialIntegral`.

We package `![Complex.exp, complexExpIntegralSeries]` as an admissible Siegel–Shidlovsky solution
family for `(Polynomial.X, expIntegralSystemMatrix, expIntegralSystemInhom)`, record the sharpness
under standard Lean axioms witness at the singular origin $\alpha = 0$ where $T(0) = 0$, and
deduce unconditional
consequences: algebraic independence of $\exp(\alpha)$ and $E(\alpha)$
over $\mathbb{Q}$ and over `integralClosure ℚ ℂ` at every nonzero complex algebraic point
$\alpha \in \overline{\mathbb{Q}}^\times$, real algebraic independence of $\exp(x)$ and
`Real.expIntegralSeries x` at every nonzero real algebraic argument $x \in \mathbb{R} \setminus
\{0\}$, transcendence and irrationality of `Real.expIntegralSeries x`, transcendence of nontrivial
algebraic linear combinations $a \exp(x) + b S(x)$ and ratios $S(x) / \exp(x)$, and specializations
to the factorial series constant $\beta = S(1) = \sum_{n=1}^{\infty} \frac{1}{n \cdot n!}$.

## Main declarations

* `SiegelShidlovsky.isSiegelShidlovskySolution_exp_and_complexExpIntegralSeries`,
  `SiegelShidlovsky.not_algebraicIndependent_exp_complexExpIntegral_zero`: proved in Lean with
  standard axioms, admissibility
  of `![Complex.exp, complexExpIntegralSeries]` for $T(z) = z$ and sharpness witness at the
  singular origin $\alpha = 0$.
* `SiegelShidlovsky.algebraicIndependent_exp_complexExpIntegral`,
  `SiegelShidlovsky.algebraicIndependent_exp_complexExpIntegral_integralClosure`,
  `SiegelShidlovsky.transcendental_complexExpIntegralSeries`: algebraic independence of
  $(\exp(\alpha), E(\alpha))$ over $\mathbb{Q}$ and `integralClosure ℚ ℂ`, and transcendence of
  $E(\alpha)$ at nonzero complex algebraic points $\alpha \in \overline{\mathbb{Q}}^\times$.
* `SiegelShidlovsky.algebraicIndependent_real_exp_expIntegral`,
  `SiegelShidlovsky.transcendental_expIntegralSeries`,
  `SiegelShidlovsky.irrational_expIntegralSeries`,
  `SiegelShidlovsky.transcendental_mul_exp_add_mul_expIntegral`,
  `SiegelShidlovsky.transcendental_expIntegralSeries_div_exp`: real algebraic independence of
  $(\exp(x), S(x))$, transcendence and irrationality of `Real.expIntegralSeries x`, and
  transcendence of nontrivial algebraic linear combinations $a \exp(x) + b S(x)$ and ratios
  $S(x) / \exp(x)$ at nonzero real algebraic points $x \neq 0$.
* `SiegelShidlovsky.algebraicIndependent_real_exp_expIntegral_one`,
  `SiegelShidlovsky.transcendental_expIntegralSeries_one`,
  `SiegelShidlovsky.irrational_expIntegralSeries_one`,
  `SiegelShidlovsky.transcendental_exp_one_add_expIntegralSeries_one`,
  `SiegelShidlovsky.transcendental_expIntegralSeries_one_div_exp_one`: algebraic independence of
  $(e, S(1))$, transcendence and irrationality of $\beta = S(1) = \sum_{n=1}^{\infty}
  \frac{1}{n \cdot n!}$, and transcendence of $e + S(1)$ and $S(1) / e$.
-/

@[expose] public section

open Polynomial

namespace SiegelShidlovsky

/-- Unconditionally, the rank-$2$ pair `![Complex.exp, complexExpIntegralSeries]` is an admissible
Siegel–Shidlovsky solution family for `(Polynomial.X, expIntegralSystemMatrix,
expIntegralSystemInhom)`. -/
theorem isSiegelShidlovskySolution_exp_and_complexExpIntegralSeries :
    IsSiegelShidlovskySolution X expIntegralSystemMatrix expIntegralSystemInhom
      ![Complex.exp, complexExpIntegralSeries] :=
  (isSiegelShidlovskySolution_iff X expIntegralSystemMatrix expIntegralSystemInhom
    ![Complex.exp, complexExpIntegralSeries]).mpr
    ⟨X_ne_zero,
      isSiegelEFunction_exp_and_complexExpIntegralSeries,
      satisfiesClearedLinearDiffEq_exp_and_complexExpIntegralSeries,
      isAlgIndepOverRatFunc_exp_and_complexExpIntegralSeries⟩

/-- Sharpness (under standard Lean axioms) witness at the singular origin $\alpha = 0$ (where the
clearing polynomial
$T(z) = z$ vanishes): $(\exp(0), E(0)) = (1, 0)$ fails algebraic independence over $\mathbb{Q}$. -/
theorem not_algebraicIndependent_exp_complexExpIntegral_zero :
    ¬ AlgebraicIndependent ℚ ![Complex.exp 0, complexExpIntegralSeries 0] :=
  fun h ↦ h.transcendental 0 (by simpa using isAlgebraic_one)

/-- For every nonzero complex algebraic number $\alpha \in \overline{\mathbb{Q}}^\times$, the
values $\exp(\alpha)$ and `SiegelShidlovsky.complexExpIntegralSeries α` are algebraically
independent over $\mathbb{Q}$. -/
theorem algebraicIndependent_exp_complexExpIntegral
    {α : ℂ} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) :
    AlgebraicIndependent ℚ ![Complex.exp α, complexExpIntegralSeries α] := by
  have hpt : IsNonsingularAlgebraicPoint X α :=
    (isNonsingularAlgebraicPoint_iff X α).mpr ⟨hα, hα0, by simpa using hα0⟩
  have h := isSiegelShidlovskySolution_exp_and_complexExpIntegralSeries.algebraicIndependent_eval
    hpt
  convert h using 1
  ext i
  fin_cases i <;> rfl

/-- For every nonzero complex algebraic number $\alpha \in \overline{\mathbb{Q}}^\times$, the
values $\exp(\alpha)$ and `SiegelShidlovsky.complexExpIntegralSeries α` are algebraically
independent over $\overline{\mathbb{Q}} = \mathrm{integralClosure}(\mathbb{Q}, \mathbb{C})$. -/
theorem algebraicIndependent_exp_complexExpIntegral_integralClosure
    {α : ℂ} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) :
    AlgebraicIndependent (integralClosure ℚ ℂ) ![Complex.exp α, complexExpIntegralSeries α] :=
  (algebraicIndependent_exp_complexExpIntegral hα hα0).integralClosure

/-- For every nonzero complex algebraic number $\alpha \in \overline{\mathbb{Q}}^\times$,
`SiegelShidlovsky.complexExpIntegralSeries α` is transcendental over $\mathbb{Q}$. -/
theorem transcendental_complexExpIntegralSeries
    {α : ℂ} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) :
    Transcendental ℚ (complexExpIntegralSeries α) := by
  simpa using (algebraicIndependent_exp_complexExpIntegral hα hα0).transcendental 1

/-- For every nonzero real algebraic number $x \in \mathbb{R} \setminus \{0\}$, the real numbers
$\exp(x)$ and `Real.expIntegralSeries x` are algebraically independent over $\mathbb{Q}$. -/
theorem algebraicIndependent_real_exp_expIntegral
    {x : ℝ} (hx : IsAlgebraic ℚ x) (hx0 : x ≠ 0) :
    AlgebraicIndependent ℚ ![Real.exp x, Real.expIntegralSeries x] := by
  refine AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ) ?_
  have hC := algebraicIndependent_exp_complexExpIntegral
    (hx.algebraMap (A := ℂ)) (Complex.ofReal_ne_zero.mpr hx0)
  convert hC using 1
  ext i
  fin_cases i
  · exact Complex.ofReal_exp x
  · exact (complexExpIntegralSeries_ofReal x).symm

/-- For every nonzero real algebraic number $x \in \mathbb{R} \setminus \{0\}$,
`Real.expIntegralSeries x` is transcendental over $\mathbb{Q}$. -/
theorem transcendental_expIntegralSeries
    {x : ℝ} (hx : IsAlgebraic ℚ x) (hx0 : x ≠ 0) :
    Transcendental ℚ (Real.expIntegralSeries x) := by
  simpa using (algebraicIndependent_real_exp_expIntegral hx hx0).transcendental 1

/-- For every nonzero real algebraic number $x \in \mathbb{R} \setminus \{0\}$,
`Real.expIntegralSeries x` is irrational. -/
theorem irrational_expIntegralSeries
    {x : ℝ} (hx : IsAlgebraic ℚ x) (hx0 : x ≠ 0) :
    Irrational (Real.expIntegralSeries x) :=
  (transcendental_expIntegralSeries hx hx0).irrational

/-- For every nonzero real algebraic number $x \in \mathbb{R} \setminus \{0\}$ and real algebraic
coefficients $a, b \in \mathbb{R}$ not both zero, $a \exp(x) + b S(x)$ is transcendental over
$\mathbb{Q}$. -/
theorem transcendental_mul_exp_add_mul_expIntegral {a b x : ℝ}
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (hab : a ≠ 0 ∨ b ≠ 0)
    (hx : IsAlgebraic ℚ x) (hx0 : x ≠ 0) :
    Transcendental ℚ (a * Real.exp x + b * Real.expIntegralSeries x) := by
  intro hc
  let A : integralClosure ℚ ℝ := ⟨a, ha.isIntegral⟩
  let B : integralClosure ℚ ℝ := ⟨b, hb.isIntegral⟩
  let C₀ : integralClosure ℚ ℝ := ⟨a * Real.exp x + b * Real.expIntegralSeries x, hc.isIntegral⟩
  let P : MvPolynomial (Fin 2) (integralClosure ℚ ℝ) :=
    MvPolynomial.C A * MvPolynomial.X 0 + MvPolynomial.C B * MvPolynomial.X 1 - MvPolynomial.C C₀
  have hP : P = 0 := by
    refine algebraicIndependent_iff.mp
      (algebraicIndependent_real_exp_expIntegral hx hx0).integralClosure P ?_
    simp [P, A, B, C₀]
  have hC0 : C₀ = 0 := by
    have h0 := congr_arg (MvPolynomial.eval (0 : Fin 2 → integralClosure ℚ ℝ)) hP
    simpa [P] using h0
  rcases hab with ha0 | hb0
  · have h1 := congr_arg (MvPolynomial.eval (![1, 0] : Fin 2 → integralClosure ℚ ℝ)) hP
    simp only [P, hC0, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
      add_zero, sub_zero, map_zero] at h1
    exact ha0 (congr_arg Subtype.val h1)
  · have h2 := congr_arg (MvPolynomial.eval (![0, 1] : Fin 2 → integralClosure ℚ ℝ)) hP
    simp only [P, hC0, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one,
      zero_add, sub_zero, map_zero] at h2
    exact hb0 (congr_arg Subtype.val h2)

/-- For every nonzero real algebraic number $x \in \mathbb{R} \setminus \{0\}$, the ratio
`Real.expIntegralSeries x / Real.exp x` is transcendental over $\mathbb{Q}$. -/
theorem transcendental_expIntegralSeries_div_exp
    {x : ℝ} (hx : IsAlgebraic ℚ x) (hx0 : x ≠ 0) :
    Transcendental ℚ (Real.expIntegralSeries x / Real.exp x) := by
  intro hr
  let R : integralClosure ℚ ℝ := ⟨Real.expIntegralSeries x / Real.exp x, hr.isIntegral⟩
  let P : MvPolynomial (Fin 2) (integralClosure ℚ ℝ) :=
    MvPolynomial.X 1 - MvPolynomial.C R * MvPolynomial.X 0
  have hP : P = 0 := by
    refine algebraicIndependent_iff.mp
      (algebraicIndependent_real_exp_expIntegral hx hx0).integralClosure P ?_
    simp [P, R, div_mul_cancel₀ _ (Real.exp_ne_zero x)]
  have h1 := congr_arg (MvPolynomial.eval (![0, 1] : Fin 2 → integralClosure ℚ ℝ)) hP
  simp [P] at h1

/-- The real numbers $e = \exp(1)$ and $\beta = \sum_{n=1}^{\infty} \frac{1}{n \cdot n!}$
(`Real.expIntegralSeries 1`) are algebraically independent over $\mathbb{Q}$. -/
theorem algebraicIndependent_real_exp_expIntegral_one :
    AlgebraicIndependent ℚ ![Real.exp 1, Real.expIntegralSeries 1] :=
  algebraicIndependent_real_exp_expIntegral isAlgebraic_one one_ne_zero

/-- The factorial series constant $\beta = \sum_{n=1}^{\infty} \frac{1}{n \cdot n!}$
(`Real.expIntegralSeries 1`) is transcendental over $\mathbb{Q}$. -/
theorem transcendental_expIntegralSeries_one :
    Transcendental ℚ (Real.expIntegralSeries 1) :=
  transcendental_expIntegralSeries isAlgebraic_one one_ne_zero

/-- The factorial series constant $\beta = \sum_{n=1}^{\infty} \frac{1}{n \cdot n!}$
(`Real.expIntegralSeries 1`) is irrational. -/
theorem irrational_expIntegralSeries_one :
    Irrational (Real.expIntegralSeries 1) :=
  irrational_expIntegralSeries isAlgebraic_one one_ne_zero

/-- The sum $e + \beta = \exp(1) + \sum_{n=1}^{\infty} \frac{1}{n \cdot n!}$ is transcendental over
$\mathbb{Q}$. -/
theorem transcendental_exp_one_add_expIntegralSeries_one :
    Transcendental ℚ (Real.exp 1 + Real.expIntegralSeries 1) := by
  simpa using transcendental_mul_exp_add_mul_expIntegral
    isAlgebraic_one isAlgebraic_one (Or.inl one_ne_zero) isAlgebraic_one one_ne_zero

/-- The ratio $\beta / e = \bigl(\sum_{n=1}^{\infty} \frac{1}{n \cdot n!}\bigr) / \exp(1)$ is
transcendental over $\mathbb{Q}$. -/
theorem transcendental_expIntegralSeries_one_div_exp_one :
    Transcendental ℚ (Real.expIntegralSeries 1 / Real.exp 1) :=
  transcendental_expIntegralSeries_div_exp isAlgebraic_one one_ne_zero

end SiegelShidlovsky
