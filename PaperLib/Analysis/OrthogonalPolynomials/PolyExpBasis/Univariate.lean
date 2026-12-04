module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Univariate Polynomial-Exponential Orthonormal Basis and Klibanov's Derivative Gram Matrix

Constructs and analyzes Klibanov's univariate polynomial-exponential orthonormal basis
$\{\Psi_n\}_{n \in \mathbb{N}}$ of $L^2(-R, R)$ ($R > 0$), obtained by Gram–Schmidt
orthonormalization of the polynomial-exponential monomials $\phi_n(x) = x^n e^x$, together with
its $L^2(-R, R)$ Hilbert-basis completeness, non-vanishing iterated derivatives of all orders,
and unit-determinant lower-triangular derivative Gram matrix
$M_N = (\langle \Psi_n, \Psi_m' \rangle_{L^2(-R, R)})_{0 \le m, n < N}$.

## Main declarations

- **Polynomial-exponential evaluation and shift-derivative calculus**:
  `PaperLib.PolyExpBasis.polyExpEval`, `PaperLib.PolyExpBasis.polyExpEval_def`,
  `PaperLib.PolyExpBasis.polyExpShiftDeriv`, `PaperLib.PolyExpBasis.polyExpShiftDeriv_def`,
  `PaperLib.PolyExpBasis.contDiff_polyExpEval`, `PaperLib.PolyExpBasis.differentiable_polyExpEval`,
  `PaperLib.PolyExpBasis.hasDerivAt_polyExpEval`, `PaperLib.PolyExpBasis.deriv_polyExpEval`,
  `PaperLib.PolyExpBasis.iteratedDeriv_polyExpEval`,
  `PaperLib.PolyExpBasis.degree_polyExpShiftDeriv`,
  `PaperLib.PolyExpBasis.natDegree_polyExpShiftDeriv`,
  `PaperLib.PolyExpBasis.leadingCoeff_polyExpShiftDeriv`,
  `PaperLib.PolyExpBasis.natDegree_iterate_polyExpShiftDeriv`,
  `PaperLib.PolyExpBasis.leadingCoeff_iterate_polyExpShiftDeriv`,
  `PaperLib.PolyExpBasis.polyExpShiftDeriv_injective`,
  `PaperLib.PolyExpBasis.iterate_polyExpShiftDeriv_injective`,
  `PaperLib.PolyExpBasis.eqOn_polyExpEval_Ioo_iff`,
  `PaperLib.PolyExpBasis.integral_polyExpEval_sq_pos_iff`.
- **Monomials and $L^2(-R, R)$ embedding**: `PaperLib.PolyExpBasis.polyExpMonomial`,
  `PaperLib.PolyExpBasis.polyExpMonomial_def`, `PaperLib.PolyExpBasis.memLp_polyExpEval`,
  `PaperLib.PolyExpBasis.polyExpToLp`, `PaperLib.PolyExpBasis.coeFn_polyExpToLp`,
  `PaperLib.PolyExpBasis.polyExpToLp_injective`, `PaperLib.PolyExpBasis.polyExpMonomialLp`,
  `PaperLib.PolyExpBasis.linearIndependent_polyExpMonomialLp`.
- **Polynomial Gram–Schmidt orthonormalization and finite-degree spans**:
  `PaperLib.PolyExpBasis.polyExpGramSchmidtPoly`, `PaperLib.PolyExpBasis.polyExpOrthoPoly`,
  `PaperLib.PolyExpBasis.polyExpBasisFun`, `PaperLib.PolyExpBasis.polyExpBasisFun_def`,
  `PaperLib.PolyExpBasis.polyExpToLp_polyExpOrthoPoly`,
  `PaperLib.PolyExpBasis.natDegree_polyExpOrthoPoly`,
  `PaperLib.PolyExpBasis.leadingCoeff_polyExpOrthoPoly_pos`,
  `PaperLib.PolyExpBasis.polyExpOrthoPoly_ne_zero`, `PaperLib.PolyExpBasis.polyExpOrthoPoly_zero`,
  `PaperLib.PolyExpBasis.polyExpBasisFun_zero`, `PaperLib.PolyExpBasis.contDiff_polyExpBasisFun`,
  `PaperLib.PolyExpBasis.memLp_polyExpBasisFun`,
  `PaperLib.PolyExpBasis.toLp_polyExpBasisFun_eq_gramSchmidtNormed`,
  `PaperLib.PolyExpBasis.integral_polyExpBasisFun_mul`,
  `PaperLib.PolyExpBasis.integral_polyExpBasisFun_sq`,
  `PaperLib.PolyExpBasis.exists_eq_sum_range_polyExpOrthoPoly_iff`,
  `PaperLib.PolyExpBasis.eq_sum_range_polyExpOrthoPoly`,
  `PaperLib.PolyExpBasis.polyExpEval_eq_sum_range_polyExpBasisFun`.
- **Hilbert-basis completeness and Parseval's identity**:
  `PaperLib.PolyExpBasis.topologicalClosure_span_gramSchmidtNormed_polyExpMonomialLp`,
  `PaperLib.PolyExpBasis.polyExpHilbertBasis`, `PaperLib.PolyExpBasis.coe_polyExpHilbertBasis`,
  `PaperLib.PolyExpBasis.polyExpCoeff`, `PaperLib.PolyExpBasis.polyExpCoeff_def`,
  `PaperLib.PolyExpBasis.repr_polyExpHilbertBasis_toLp`,
  `PaperLib.PolyExpBasis.hasSum_polyExpHilbertBasis`,
  `PaperLib.PolyExpBasis.summable_polyExpCoeff_sq`, `PaperLib.PolyExpBasis.tsum_polyExpCoeff_sq`,
  `PaperLib.PolyExpBasis.ae_eq_zero_of_forall_polyExpCoeff_eq_zero`.
- **Non-vanishing derivatives and Klibanov's derivative Gram matrix**:
  `PaperLib.PolyExpBasis.integral_iteratedDeriv_polyExpBasisFun_sq_pos`,
  `PaperLib.PolyExpBasis.exists_iteratedDeriv_polyExpBasisFun_ne_zero`,
  `PaperLib.PolyExpBasis.integral_deriv_polyExpBasisFun_sq_pos`,
  `PaperLib.PolyExpBasis.exists_deriv_polyExpBasisFun_ne_zero`,
  `PaperLib.PolyExpBasis.integral_iteratedDeriv_two_polyExpBasisFun_sq_pos`,
  `PaperLib.PolyExpBasis.exists_iteratedDeriv_two_polyExpBasisFun_ne_zero`,
  `PaperLib.PolyExpBasis.derivGramMatrix`, `PaperLib.PolyExpBasis.derivGramMatrix_def`,
  `PaperLib.PolyExpBasis.derivGramMatrix_diag`,
  `PaperLib.PolyExpBasis.derivGramMatrix_eq_zero_of_lt`,
  `PaperLib.PolyExpBasis.det_derivGramMatrix`, `PaperLib.PolyExpBasis.isUnit_derivGramMatrix`,
  `PaperLib.PolyExpBasis.isUnit_transpose_derivGramMatrix`,
  `PaperLib.PolyExpBasis.det_derivGram_eq_zero_of_eqOn_const`,
  `PaperLib.PolyExpBasis.det_derivGram_normalized_const_eq_zero`.
-/

public section

noncomputable section

open MeasureTheory Polynomial Set
open scoped ENNReal Topology

namespace PaperLib.PolyExpBasis

/-! ### 1. Polynomial-Exponential Evaluation and Shift-Derivative Operator -/

section PolyExpEval

/-- Polynomial-exponential evaluation $E_p(x) = p(x) e^x$ for $p \in \mathbb{R}[x]$ and
$x \in \mathbb{R}$. -/
def polyExpEval (p : Polynomial ℝ) (x : ℝ) : ℝ :=
  p.eval x * Real.exp x

/-- Unfolding identity for `PaperLib.PolyExpBasis.polyExpEval`. -/
theorem polyExpEval_def (p : Polynomial ℝ) (x : ℝ) :
    polyExpEval p x = p.eval x * Real.exp x := by rfl

@[simp, grind =]
theorem polyExpEval_zero (x : ℝ) : polyExpEval 0 x = 0 := by
  simp [polyExpEval_def]

@[simp, grind =]
theorem polyExpEval_one (x : ℝ) : polyExpEval 1 x = Real.exp x := by
  simp [polyExpEval_def]

@[simp, grind =]
theorem polyExpEval_C (c x : ℝ) : polyExpEval (Polynomial.C c) x = c * Real.exp x := by
  simp [polyExpEval_def]

@[simp, grind =]
theorem polyExpEval_X (x : ℝ) : polyExpEval Polynomial.X x = x * Real.exp x := by
  simp [polyExpEval_def]

@[simp, grind =]
theorem polyExpEval_X_pow (n : ℕ) (x : ℝ) :
    polyExpEval (Polynomial.X ^ n) x = x ^ n * Real.exp x := by
  simp [polyExpEval_def]

@[simp, grind =]
theorem polyExpEval_add (p q : Polynomial ℝ) (x : ℝ) :
    polyExpEval (p + q) x = polyExpEval p x + polyExpEval q x := by
  simp [polyExpEval_def, add_mul]

@[simp, grind =]
theorem polyExpEval_neg (p : Polynomial ℝ) (x : ℝ) :
    polyExpEval (-p) x = -polyExpEval p x := by
  simp [polyExpEval_def]

@[simp, grind =]
theorem polyExpEval_sub (p q : Polynomial ℝ) (x : ℝ) :
    polyExpEval (p - q) x = polyExpEval p x - polyExpEval q x := by
  simp [polyExpEval_def, sub_mul]

@[simp, grind =]
theorem polyExpEval_smul (c : ℝ) (p : Polynomial ℝ) (x : ℝ) :
    polyExpEval (c • p) x = c * polyExpEval p x := by
  simp [polyExpEval_def, mul_assoc]

@[simp, grind =]
theorem polyExpEval_C_mul (c : ℝ) (p : Polynomial ℝ) (x : ℝ) :
    polyExpEval (Polynomial.C c * p) x = c * polyExpEval p x := by
  simp [polyExpEval_def, mul_assoc]

@[simp, grind =]
theorem polyExpEval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    polyExpEval (∑ i ∈ s, f i) x = ∑ i ∈ s, polyExpEval (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The $\mathbb{R}$-linear shift-derivative operator $(D + I)p = p' + p$ on $\mathbb{R}[x]$
governing differentiation of $E_p(x) = p(x) e^x$. -/
def polyExpShiftDeriv : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ :=
  Polynomial.derivative + LinearMap.id

/-- Unfolding identity for `PaperLib.PolyExpBasis.polyExpShiftDeriv`. -/
theorem polyExpShiftDeriv_def :
    polyExpShiftDeriv = Polynomial.derivative + LinearMap.id := by rfl

@[simp, grind =]
theorem polyExpShiftDeriv_apply (p : Polynomial ℝ) :
    polyExpShiftDeriv p = Polynomial.derivative p + p := by rfl

/-- Every polynomial-exponential function $E_p$ is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_polyExpEval (p : Polynomial ℝ) : ContDiff ℝ ⊤ (polyExpEval p) := by
  have hp : ContDiff ℝ ⊤ (fun x : ℝ ↦ p.eval x) := by
    have heq : (fun x : ℝ ↦ p.eval x) =
        fun x ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i := by
      ext x; exact p.eval_eq_sum_range x
    rw [heq]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
  exact hp.mul Real.contDiff_exp

/-- Every polynomial-exponential function $E_p$ is continuous on $\mathbb{R}$. -/
theorem continuous_polyExpEval (p : Polynomial ℝ) : Continuous (polyExpEval p) :=
  (contDiff_polyExpEval p).continuous

/-- Every polynomial-exponential function $E_p$ is differentiable on $\mathbb{R}$. -/
theorem differentiable_polyExpEval (p : Polynomial ℝ) : Differentiable ℝ (polyExpEval p) :=
  (contDiff_polyExpEval p).differentiable (by simp)

/-- Pointwise derivative of $E_p$ via the shift-derivative operator $D + I$. -/
theorem hasDerivAt_polyExpEval (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (polyExpEval p) (polyExpEval (polyExpShiftDeriv p) x) x := by
  have h : HasDerivAt (polyExpEval p)
      (p.derivative.eval x * Real.exp x + p.eval x * Real.exp x) x :=
    (p.hasDerivAt x).mul (Real.hasDerivAt_exp x)
  have hval : polyExpEval (polyExpShiftDeriv p) x =
      p.derivative.eval x * Real.exp x + p.eval x * Real.exp x := by
    rw [polyExpEval_def, polyExpShiftDeriv_apply, Polynomial.eval_add, add_mul]
  rwa [hval]

/-- First derivative formula $(E_p)'(x) = E_{(D + I)p}(x)$. -/
@[simp, grind =]
theorem deriv_polyExpEval (p : Polynomial ℝ) (x : ℝ) :
    deriv (polyExpEval p) x = polyExpEval (polyExpShiftDeriv p) x :=
  (hasDerivAt_polyExpEval p x).deriv

/-- Function-level derivative identity $\mathrm{deriv}(E_p) = E_{(D + I)p}$. -/
theorem deriv_polyExpEval_fun (p : Polynomial ℝ) :
    deriv (polyExpEval p) = polyExpEval (polyExpShiftDeriv p) := by
  ext x; exact deriv_polyExpEval p x

/-- Iterated derivative formula $E_p^{(k)}(x) = E_{(D + I)^k p}(x)$ for all $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem iteratedDeriv_polyExpEval (p : Polynomial ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (polyExpEval p) x = polyExpEval (polyExpShiftDeriv^[k] p) x := by
  induction k generalizing p x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', deriv_polyExpEval_fun, Function.iterate_succ_apply]
    exact ih (polyExpShiftDeriv p) x

/-- Function-level iterated derivative identity $E_p^{(k)} = E_{(D + I)^k p}$. -/
theorem iteratedDeriv_polyExpEval_fun (p : Polynomial ℝ) (k : ℕ) :
    iteratedDeriv k (polyExpEval p) = polyExpEval (polyExpShiftDeriv^[k] p) := by
  ext x; exact iteratedDeriv_polyExpEval p k x

/-- The shift-derivative operator $D + I$ preserves `Polynomial.degree` in `WithBot ℕ`. -/
@[grind =]
theorem degree_polyExpShiftDeriv (p : Polynomial ℝ) :
    (polyExpShiftDeriv p).degree = p.degree := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [polyExpShiftDeriv_apply]
    exact Polynomial.degree_add_eq_right_of_degree_lt (Polynomial.degree_derivative_lt hp)

/-- Iterated application of $D + I$ preserves `Polynomial.degree` in `WithBot ℕ`. -/
@[simp, grind =]
theorem degree_iterate_polyExpShiftDeriv (k : ℕ) (p : Polynomial ℝ) :
    (polyExpShiftDeriv^[k] p).degree = p.degree := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, degree_polyExpShiftDeriv]

/-- The shift-derivative operator $D + I$ preserves `Polynomial.natDegree`. -/
@[grind =]
theorem natDegree_polyExpShiftDeriv (p : Polynomial ℝ) :
    (polyExpShiftDeriv p).natDegree = p.natDegree := by
  rw [Polynomial.natDegree, Polynomial.natDegree, degree_polyExpShiftDeriv]

/-- Iterated application of $D + I$ preserves `Polynomial.natDegree`. -/
@[simp, grind =]
theorem natDegree_iterate_polyExpShiftDeriv (k : ℕ) (p : Polynomial ℝ) :
    (polyExpShiftDeriv^[k] p).natDegree = p.natDegree := by
  rw [Polynomial.natDegree, Polynomial.natDegree, degree_iterate_polyExpShiftDeriv]

/-- The shift-derivative operator $D + I$ preserves the leading coefficient of every polynomial
$p \in \mathbb{R}[x]$. -/
@[grind =]
theorem leadingCoeff_polyExpShiftDeriv (p : Polynomial ℝ) :
    (polyExpShiftDeriv p).leadingCoeff = p.leadingCoeff := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [polyExpShiftDeriv_apply, add_comm]
    exact Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_derivative_lt hp)

/-- Iterated application of $D + I$ preserves the leading coefficient of every polynomial
$p \in \mathbb{R}[x]$. -/
@[simp, grind =]
theorem leadingCoeff_iterate_polyExpShiftDeriv (k : ℕ) (p : Polynomial ℝ) :
    (polyExpShiftDeriv^[k] p).leadingCoeff = p.leadingCoeff := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, leadingCoeff_polyExpShiftDeriv]

/-- The shift-derivative operator $D + I$ is injective on $\mathbb{R}[x]$. -/
theorem polyExpShiftDeriv_injective : Function.Injective polyExpShiftDeriv := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro p hp
  rw [LinearMap.mem_ker] at hp
  apply Polynomial.degree_eq_bot.mp
  rw [← degree_polyExpShiftDeriv p, hp, Polynomial.degree_zero]

/-- Every iterate $(D + I)^k$ is injective on $\mathbb{R}[x]$. -/
theorem iterate_polyExpShiftDeriv_injective (k : ℕ) :
    Function.Injective (polyExpShiftDeriv^[k]) :=
  polyExpShiftDeriv_injective.iterate k

/-- If $p \neq 0$, then $(D + I)p \neq 0$. -/
theorem polyExpShiftDeriv_ne_zero {p : Polynomial ℝ} (hp : p ≠ 0) :
    polyExpShiftDeriv p ≠ 0 := fun h ↦
  hp (polyExpShiftDeriv_injective (h.trans (map_zero polyExpShiftDeriv).symm))

/-- If $p \neq 0$, then $(D + I)^k p \neq 0$ for every $k \in \mathbb{N}$. -/
theorem iterate_polyExpShiftDeriv_ne_zero (k : ℕ) {p : Polynomial ℝ} (hp : p ≠ 0) :
    polyExpShiftDeriv^[k] p ≠ 0 := fun h ↦
  hp (iterate_polyExpShiftDeriv_injective k
    (h.trans (by simp : (polyExpShiftDeriv^[k] 0) = 0).symm))

/-- On any nonempty symmetric open interval $(-R, R)$ ($R > 0$), two polynomial-exponential
functions $E_p$ and $E_q$ agree on $(-R, R)$ if and only if $p = q$. -/
theorem eqOn_polyExpEval_Ioo_iff {R : ℝ} (hR : 0 < R) {p q : Polynomial ℝ} :
    Set.EqOn (polyExpEval p) (polyExpEval q) (Set.Ioo (-R) R) ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Set.eqOn_refl _ _⟩
  suffices hsub : p - q = 0 from sub_eq_zero.mp hsub
  refine Polynomial.eq_zero_of_infinite_isRoot (p - q) ?_
  refine (Set.Ioo_infinite (by linarith : -R < R)).mono fun x hx ↦ ?_
  have hex : p.eval x * Real.exp x = q.eval x * Real.exp x := h hx
  have heval : p.eval x = q.eval x := mul_right_cancel₀ (Real.exp_pos x).ne' hex
  simp [Polynomial.IsRoot, heval]

/-- Every product of polynomial-exponential functions is integrable on $(-R, R)$ for all
$R \in \mathbb{R}$. -/
theorem integrableOn_polyExpEval_mul (R : ℝ) (p q : Polynomial ℝ) :
    IntegrableOn (fun x ↦ polyExpEval p x * polyExpEval q x) (Set.Ioo (-R) R) volume :=
  ((continuous_polyExpEval p).mul (continuous_polyExpEval q)).continuousOn.integrableOn_compact
    isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self

/-- For $R > 0$, the $L^2(-R, R)$ squared integral $\int_{-R}^R E_p(x)^2\,dx$ is strictly positive
if and only if $p \neq 0$. -/
theorem integral_polyExpEval_sq_pos_iff {R : ℝ} (hR : 0 < R) {p : Polynomial ℝ} :
    (0 < ∫ x in Set.Ioo (-R) R, (polyExpEval p x) ^ 2) ↔ p ≠ 0 := by
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro hpos rfl
    simp at hpos
  · have hnot : ¬ Set.EqOn (polyExpEval p) (polyExpEval 0) (Set.Ioo (-R) R) := by
      rwa [eqOn_polyExpEval_Ioo_iff hR]
    rw [Set.EqOn] at hnot
    push Not at hnot
    obtain ⟨x₀, hx₀, hne⟩ := hnot
    simp only [polyExpEval_zero] at hne
    have hint : IntegrableOn (fun x ↦ (polyExpEval p x) ^ 2) (Set.Ioo (-R) R) volume := by
      simpa only [sq] using integrableOn_polyExpEval_mul R p p
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ sq_nonneg (polyExpEval p x)) hint]
    have hopen : IsOpen (Function.support (fun x ↦ (polyExpEval p x) ^ 2) ∩ Set.Ioo (-R) R) :=
      (((continuous_polyExpEval p).pow 2).isOpen_support).inter isOpen_Ioo
    exact hopen.measure_pos volume ⟨x₀, pow_ne_zero 2 hne, hx₀⟩

end PolyExpEval

/-! ### 2. Polynomial-Exponential Monomials and $L^2(-R, R)$ Embedding -/

section MonomialAndLp

/-- The $n$-th polynomial-exponential monomial $\phi_n(x) = x^n e^x$. -/
def polyExpMonomial (n : ℕ) (x : ℝ) : ℝ :=
  x ^ n * Real.exp x

/-- Unfolding identity for `PaperLib.PolyExpBasis.polyExpMonomial`. -/
theorem polyExpMonomial_def (n : ℕ) (x : ℝ) :
    polyExpMonomial n x = x ^ n * Real.exp x := by rfl

@[simp, grind =]
theorem polyExpMonomial_zero (x : ℝ) : polyExpMonomial 0 x = Real.exp x := by
  simp [polyExpMonomial_def]

/-- Agreement of $\phi_n$ with polynomial-exponential evaluation at $X^n$. -/
theorem polyExpMonomial_eq_polyExpEval (n : ℕ) :
    polyExpMonomial n = polyExpEval (Polynomial.X ^ n) := by
  ext x; simp [polyExpMonomial_def, polyExpEval_def]

/-- Every polynomial-exponential monomial $\phi_n$ is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_polyExpMonomial (n : ℕ) : ContDiff ℝ ⊤ (polyExpMonomial n) := by
  rw [polyExpMonomial_eq_polyExpEval]
  exact contDiff_polyExpEval (Polynomial.X ^ n)

/-- Every polynomial-exponential function $E_p$ belongs to $L^2(-R, R)$ for every $R \in \mathbb{R}$
(including $R \le 0$, where $(-R, R) = \emptyset$). -/
theorem memLp_polyExpEval (R : ℝ) (p : Polynomial ℝ) :
    MemLp (polyExpEval p) 2 (volume.restrict (Set.Ioo (-R) R)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-R) R)) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_polyExpEval p).continuousOn
  refine MemLp.of_bound (continuous_polyExpEval p).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Set.Ioo_subset_Icc_self hx)

/-- The $\mathbb{R}$-linear embedding $p \mapsto [E_p]$ from $\mathbb{R}[x]$ into $L^2(-R, R)$. -/
def polyExpToLp (R : ℝ) :
    Polynomial ℝ →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo (-R) R)) where
  toFun p := (memLp_polyExpEval R p).toLp (polyExpEval p)
  map_add' p q := by
    apply Lp.ext
    filter_upwards [(memLp_polyExpEval R (p + q)).coeFn_toLp,
      Lp.coeFn_add ((memLp_polyExpEval R p).toLp _) ((memLp_polyExpEval R q).toLp _),
      (memLp_polyExpEval R p).coeFn_toLp, (memLp_polyExpEval R q).coeFn_toLp] with x h1 h2 hp hq
    rw [h1, h2, Pi.add_apply, hp, hq, polyExpEval_add]
  map_smul' c p := by
    rw [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [(memLp_polyExpEval R (c • p)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_polyExpEval R p).toLp _),
      (memLp_polyExpEval R p).coeFn_toLp] with x h1 h2 hp
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, hp, polyExpEval_smul]

/-- Unfolding identity for `PaperLib.PolyExpBasis.polyExpToLp`. -/
theorem polyExpToLp_apply (R : ℝ) (p : Polynomial ℝ) :
    polyExpToLp R p = (memLp_polyExpEval R p).toLp (polyExpEval p) := by rfl

/-- Almost-everywhere representative of `polyExpToLp R p` on $(-R, R)$. -/
theorem coeFn_polyExpToLp (R : ℝ) (p : Polynomial ℝ) :
    ⇑(polyExpToLp R p) =ᵐ[volume.restrict (Set.Ioo (-R) R)] polyExpEval p :=
  (memLp_polyExpEval R p).coeFn_toLp

/-- Real $L^2(-R, R)$ inner product of two embedded polynomial-exponential functions. -/
theorem inner_polyExpToLp (R : ℝ) (p q : Polynomial ℝ) :
    inner ℝ (polyExpToLp R p) (polyExpToLp R q) =
      ∫ x in Set.Ioo (-R) R, polyExpEval p x * polyExpEval q x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_polyExpToLp R p, coeFn_polyExpToLp R q] with x hp hq
  rw [hp, hq, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Squared $L^2(-R, R)$ norm of `polyExpToLp R p`. -/
theorem norm_sq_polyExpToLp (R : ℝ) (p : Polynomial ℝ) :
    ‖polyExpToLp R p‖ ^ 2 = ∫ x in Set.Ioo (-R) R, (polyExpEval p x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_polyExpToLp]
  exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ (sq (polyExpEval p x)).symm

/-- For $R > 0$, the $L^2(-R, R)$ embedding `polyExpToLp R` is injective. -/
theorem polyExpToLp_injective {R : ℝ} (hR : 0 < R) :
    Function.Injective (polyExpToLp R) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro p hp
  rw [LinearMap.mem_ker] at hp
  by_contra hp0
  have hpos : 0 < ∫ x in Set.Ioo (-R) R, (polyExpEval p x) ^ 2 :=
    (integral_polyExpEval_sq_pos_iff hR).mpr hp0
  rw [← norm_sq_polyExpToLp, hp, norm_zero, sq, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- The $L^2(-R, R)$ equivalence class of the $n$-th polynomial-exponential monomial $\phi_n$. -/
def polyExpMonomialLp (R : ℝ) (n : ℕ) : Lp ℝ 2 (volume.restrict (Set.Ioo (-R) R)) :=
  polyExpToLp R (Polynomial.X ^ n)

/-- Unfolding identity for `PaperLib.PolyExpBasis.polyExpMonomialLp`. -/
theorem polyExpMonomialLp_def (R : ℝ) (n : ℕ) :
    polyExpMonomialLp R n = polyExpToLp R (Polynomial.X ^ n) := by rfl

/-- Almost-everywhere representative of `polyExpMonomialLp R n` on $(-R, R)$. -/
theorem coeFn_polyExpMonomialLp (R : ℝ) (n : ℕ) :
    ⇑(polyExpMonomialLp R n) =ᵐ[volume.restrict (Set.Ioo (-R) R)] polyExpMonomial n := by
  rw [polyExpMonomial_eq_polyExpEval]
  exact coeFn_polyExpToLp R (Polynomial.X ^ n)

/-- For $R > 0$, the sequence $\{[\phi_n]\}_{n \in \mathbb{N}}$ is linearly independent over
$\mathbb{R}$ in $L^2(-R, R)$. -/
theorem linearIndependent_polyExpMonomialLp {R : ℝ} (hR : 0 < R) :
    LinearIndependent ℝ (polyExpMonomialLp R) := by
  have hmon : LinearIndependent ℝ (fun n : ℕ ↦ (Polynomial.X : Polynomial ℝ) ^ n) := by
    rw [linearIndependent_iff']
    intro s g hsum n hn
    have hc := congrArg (Polynomial.lcoeff ℝ n) hsum
    rw [map_sum, map_zero] at hc
    have hterm : ∀ i ∈ s, (Polynomial.lcoeff ℝ n) (g i • Polynomial.X ^ i) =
        if n = i then g i else 0 := fun i _ ↦ by
      rw [LinearMap.map_smul, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s n] at hc
    simpa [hn] using hc
  have hcomp : polyExpMonomialLp R =
      (polyExpToLp R) ∘ (fun n : ℕ ↦ (Polynomial.X : Polynomial ℝ) ^ n) := by rfl
  rw [hcomp]
  exact LinearMap.linearIndependent_iff (polyExpToLp R)
    (LinearMap.ker_eq_bot.mpr (polyExpToLp_injective hR)) |>.mpr hmon

end MonomialAndLp

/-! ### 3. Polynomial Gram–Schmidt Orthonormalization and Exact Finite-Degree Spans -/

section GramSchmidt

/-- Unnormalized monic Gram–Schmidt polynomials $\widetilde{q}_{R, n} \in \mathbb{R}[x]$ on
$(-R, R)$ associated with the polynomial-exponential weight $e^{2x}$. -/
def polyExpGramSchmidtPoly (R : ℝ) (n : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ n -
    ∑ j ∈ (Finset.range n).attach,
      ((∫ x in Set.Ioo (-R) R,
          polyExpEval (polyExpGramSchmidtPoly R j.1) x *
            polyExpEval (Polynomial.X ^ n) x) /
        (∫ x in Set.Ioo (-R) R,
          (polyExpEval (polyExpGramSchmidtPoly R j.1) x) ^ 2)) •
        polyExpGramSchmidtPoly R j.1
termination_by n
decreasing_by all_goals exact Finset.mem_range.mp j.2

/-- Recursive unfolding formula for `PaperLib.PolyExpBasis.polyExpGramSchmidtPoly`. -/
theorem polyExpGramSchmidtPoly_def (R : ℝ) (n : ℕ) :
    polyExpGramSchmidtPoly R n =
      Polynomial.X ^ n -
        ∑ j ∈ Finset.range n,
          ((∫ x in Set.Ioo (-R) R,
              polyExpEval (polyExpGramSchmidtPoly R j) x *
                polyExpEval (Polynomial.X ^ n) x) /
            (∫ x in Set.Ioo (-R) R,
              (polyExpEval (polyExpGramSchmidtPoly R j) x) ^ 2)) •
            polyExpGramSchmidtPoly R j := by
  conv_lhs => rw [polyExpGramSchmidtPoly]
  rw [Finset.sum_attach (Finset.range n) (fun j ↦
    ((∫ x in Set.Ioo (-R) R,
        polyExpEval (polyExpGramSchmidtPoly R j) x *
          polyExpEval (Polynomial.X ^ n) x) /
      (∫ x in Set.Ioo (-R) R,
        (polyExpEval (polyExpGramSchmidtPoly R j) x) ^ 2)) •
      polyExpGramSchmidtPoly R j)]

private theorem monic_and_natDegree_polyExpGramSchmidtPoly (R : ℝ) (n : ℕ) :
    (polyExpGramSchmidtPoly R n).Monic ∧ (polyExpGramSchmidtPoly R n).natDegree = n := by
  refine Nat.strong_induction_on n fun k ih ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | _hk
  · rw [polyExpGramSchmidtPoly_def, Finset.range_zero, Finset.sum_empty, pow_zero, sub_zero]
    exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
  · have hsum_lt :
        (∑ j ∈ Finset.range k,
          ((∫ x in Set.Ioo (-R) R,
              polyExpEval (polyExpGramSchmidtPoly R j) x *
                polyExpEval (Polynomial.X ^ k) x) /
            (∫ x in Set.Ioo (-R) R,
              (polyExpEval (polyExpGramSchmidtPoly R j) x) ^ 2)) •
            polyExpGramSchmidtPoly R j).degree <
          (Polynomial.X ^ k : Polynomial ℝ).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le (Finset.range k) _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun j hj ↦ ?_
      have hjlt : j < k := Finset.mem_range.mp hj
      refine (Polynomial.degree_smul_le _ _).trans_lt ?_
      have hjm := ih j hjlt
      rw [Polynomial.degree_eq_natDegree hjm.1.ne_zero, hjm.2]
      exact WithBot.coe_lt_coe.mpr hjlt
    have hmon : (polyExpGramSchmidtPoly R k).Monic := by
      rw [polyExpGramSchmidtPoly_def]
      exact (Polynomial.monic_X_pow k).sub_of_left hsum_lt
    refine ⟨hmon, ?_⟩
    have hdeg : (polyExpGramSchmidtPoly R k).degree = (k : WithBot ℕ) := by
      rw [polyExpGramSchmidtPoly_def, Polynomial.degree_sub_eq_left_of_degree_lt hsum_lt,
        Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

private theorem polyExpToLp_polyExpGramSchmidtPoly (R : ℝ) (n : ℕ) :
    polyExpToLp R (polyExpGramSchmidtPoly R n) =
      InnerProductSpace.gramSchmidt ℝ (polyExpMonomialLp R) n := by
  refine Nat.strong_induction_on n fun k ih ↦ ?_
  rw [polyExpGramSchmidtPoly_def, map_sub, map_sum, InnerProductSpace.gramSchmidt_def,
    Nat.Iio_eq_range, polyExpMonomialLp_def]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  rw [Submodule.starProjection_singleton, map_smul, ih j hjlt, ← polyExpMonomialLp_def]
  congr 1
  rw [← ih j hjlt, polyExpMonomialLp_def, inner_polyExpToLp, norm_sq_polyExpToLp]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- The $n$-th normalized polynomial factor $q_{R, n} \in \mathbb{R}[x]$ of Klibanov's
polynomial-exponential orthonormal basis on $(-R, R)$. -/
def polyExpOrthoPoly (R : ℝ) (n : ℕ) : Polynomial ℝ :=
  (Real.sqrt (∫ x in Set.Ioo (-R) R, (polyExpEval (polyExpGramSchmidtPoly R n) x) ^ 2))⁻¹ •
    polyExpGramSchmidtPoly R n

/-- Unfolding identity for `PaperLib.PolyExpBasis.polyExpOrthoPoly`. -/
theorem polyExpOrthoPoly_def (R : ℝ) (n : ℕ) :
    polyExpOrthoPoly R n =
      (Real.sqrt (∫ x in Set.Ioo (-R) R, (polyExpEval (polyExpGramSchmidtPoly R n) x) ^ 2))⁻¹ •
        polyExpGramSchmidtPoly R n := by rfl

/-- The $n$-th univariate polynomial-exponential basis function
$\Psi_n(x) = q_{R, n}(x) e^x$ on $(-R, R)$. -/
def polyExpBasisFun (R : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  polyExpEval (polyExpOrthoPoly R n) x

/-- Unfolding identity for `PaperLib.PolyExpBasis.polyExpBasisFun`. -/
theorem polyExpBasisFun_def (R : ℝ) (n : ℕ) (x : ℝ) :
    polyExpBasisFun R n x = polyExpEval (polyExpOrthoPoly R n) x := by rfl

/-- For $R > 0$, the $L^2(-R, R)$ embedding of `polyExpOrthoPoly R n` coincides with the $n$-th
normalized Gram–Schmidt vector `InnerProductSpace.gramSchmidtNormed ℝ (polyExpMonomialLp R) n`. -/
theorem polyExpToLp_polyExpOrthoPoly {R : ℝ} (hR : 0 < R) (n : ℕ) :
    polyExpToLp R (polyExpOrthoPoly R n) =
      InnerProductSpace.gramSchmidtNormed ℝ (polyExpMonomialLp R) n := by
  have hpos : 0 < ‖InnerProductSpace.gramSchmidt ℝ (polyExpMonomialLp R) n‖ :=
    norm_pos_iff.mpr
      (InnerProductSpace.gramSchmidt_ne_zero n (linearIndependent_polyExpMonomialLp hR))
  rw [polyExpOrthoPoly_def, map_smul, polyExpToLp_polyExpGramSchmidtPoly R n,
    InnerProductSpace.gramSchmidtNormed]
  congr 2
  rw [← norm_sq_polyExpToLp, polyExpToLp_polyExpGramSchmidtPoly R n, Real.sqrt_sq hpos.le]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- Uniqueness of the polynomial representative $q_{R, n}$: for $R > 0$, if $E_p$ represents the
$n$-th normalized Gram–Schmidt mode in $L^2(-R, R)$, then $p = q_{R, n}$. -/
theorem eq_polyExpOrthoPoly_of_polyExpToLp_eq {R : ℝ} (hR : 0 < R) {n : ℕ} {p : Polynomial ℝ}
    (hp : polyExpToLp R p = InnerProductSpace.gramSchmidtNormed ℝ (polyExpMonomialLp R) n) :
    p = polyExpOrthoPoly R n :=
  polyExpToLp_injective hR (hp.trans (polyExpToLp_polyExpOrthoPoly hR n).symm)

/-- For $R > 0$, the leading coefficient of `polyExpOrthoPoly R n` is strictly positive. -/
theorem leadingCoeff_polyExpOrthoPoly_pos {R : ℝ} (hR : 0 < R) (n : ℕ) :
    0 < (polyExpOrthoPoly R n).leadingCoeff := by
  obtain ⟨hmon, _⟩ := monic_and_natDegree_polyExpGramSchmidtPoly R n
  have hpos_int :
      0 < ∫ x in Set.Ioo (-R) R, (polyExpEval (polyExpGramSchmidtPoly R n) x) ^ 2 :=
    (integral_polyExpEval_sq_pos_iff hR).mpr hmon.ne_zero
  have hpos_inv :
      0 < (Real.sqrt
        (∫ x in Set.Ioo (-R) R, (polyExpEval (polyExpGramSchmidtPoly R n) x) ^ 2))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr hpos_int)
  rw [polyExpOrthoPoly_def, Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]
  exact hpos_inv

/-- For $R > 0$, `polyExpOrthoPoly R n` is nonzero for every $n \in \mathbb{N}$. -/
theorem polyExpOrthoPoly_ne_zero {R : ℝ} (hR : 0 < R) (n : ℕ) :
    polyExpOrthoPoly R n ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mp (leadingCoeff_polyExpOrthoPoly_pos hR n).ne'

/-- For $R > 0$, `polyExpOrthoPoly R n` has exact degree $n$. -/
theorem natDegree_polyExpOrthoPoly {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (polyExpOrthoPoly R n).natDegree = n := by
  obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_polyExpGramSchmidtPoly R n
  have hpos_int :
      0 < ∫ x in Set.Ioo (-R) R, (polyExpEval (polyExpGramSchmidtPoly R n) x) ^ 2 :=
    (integral_polyExpEval_sq_pos_iff hR).mpr hmon.ne_zero
  have hne : (Real.sqrt
      (∫ x in Set.Ioo (-R) R, (polyExpEval (polyExpGramSchmidtPoly R n) x) ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr hpos_int).ne'
  rw [polyExpOrthoPoly_def, Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hne, hdeg]

/-- Exact `Polynomial.degree` of `polyExpOrthoPoly R n` in `WithBot ℕ` for $R > 0$. -/
theorem degree_polyExpOrthoPoly {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (polyExpOrthoPoly R n).degree = (n : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (polyExpOrthoPoly_ne_zero hR n),
    natDegree_polyExpOrthoPoly hR n]

private lemma integral_exp_two_mul_Ioo {R : ℝ} (hR : 0 < R) :
    (∫ x in Set.Ioo (-R) R, Real.exp (2 * x)) = Real.sinh (2 * R) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hderiv : ∀ x ∈ Set.uIcc (-R) R,
      HasDerivAt (fun t ↦ Real.exp (2 * t) / 2) (Real.exp (2 * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    convert h1.exp.div_const 2 using 1
    ring
  have hint : IntervalIntegrable (fun x ↦ Real.exp (2 * x)) volume (-R) R :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable (-R) R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.sinh_eq]
  ring_nf

/-- Closed-form initial orthogonal polynomial $q_{R, 0} = (\sinh(2R))^{-1/2}$ for $R > 0$. -/
theorem polyExpOrthoPoly_zero {R : ℝ} (hR : 0 < R) :
    polyExpOrthoPoly R 0 = Polynomial.C (Real.sqrt (Real.sinh (2 * R)))⁻¹ := by
  have hgs0 : polyExpGramSchmidtPoly R 0 = 1 := by
    rw [polyExpGramSchmidtPoly_def, Finset.range_zero, Finset.sum_empty, pow_zero, sub_zero]
  have hsq : (∫ x in Set.Ioo (-R) R, (polyExpEval (polyExpGramSchmidtPoly R 0) x) ^ 2) =
      Real.sinh (2 * R) := by
    rw [hgs0, ← integral_exp_two_mul_Ioo hR]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [polyExpEval_one, sq, ← Real.exp_add, two_mul]
  rw [polyExpOrthoPoly_def, hsq, hgs0, Polynomial.smul_eq_C_mul, mul_one]

/-- Closed-form initial polynomial-exponential basis mode
$\Psi_0(x) = (\sinh(2R))^{-1/2} e^x$ for $R > 0$. -/
theorem polyExpBasisFun_zero {R : ℝ} (hR : 0 < R) (x : ℝ) :
    polyExpBasisFun R 0 x = Real.exp x / Real.sqrt (Real.sinh (2 * R)) := by
  rw [polyExpBasisFun_def, polyExpOrthoPoly_zero hR, polyExpEval_C, inv_mul_eq_div]

/-- Every polynomial-exponential basis mode $\Psi_n$ is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_polyExpBasisFun (R : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (polyExpBasisFun R n) :=
  contDiff_polyExpEval (polyExpOrthoPoly R n)

/-- Every polynomial-exponential basis mode $\Psi_n$ is continuous on $\mathbb{R}$. -/
theorem continuous_polyExpBasisFun (R : ℝ) (n : ℕ) :
    Continuous (polyExpBasisFun R n) :=
  (contDiff_polyExpBasisFun R n).continuous

/-- Every polynomial-exponential basis mode $\Psi_n$ is differentiable on $\mathbb{R}$. -/
theorem differentiable_polyExpBasisFun (R : ℝ) (n : ℕ) :
    Differentiable ℝ (polyExpBasisFun R n) :=
  (contDiff_polyExpBasisFun R n).differentiable (by simp)

/-- Every polynomial-exponential basis mode $\Psi_n$ belongs to $L^2(-R, R)$ for all
$R \in \mathbb{R}$. -/
theorem memLp_polyExpBasisFun (R : ℝ) (n : ℕ) :
    MemLp (polyExpBasisFun R n) 2 (volume.restrict (Set.Ioo (-R) R)) :=
  memLp_polyExpEval R (polyExpOrthoPoly R n)

/-- Every polynomial-exponential basis mode $\Psi_n$ is Lebesgue integrable on $(-R, R)$. -/
theorem integrableOn_polyExpBasisFun (R : ℝ) (n : ℕ) :
    IntegrableOn (polyExpBasisFun R n) (Set.Ioo (-R) R) volume :=
  (continuous_polyExpBasisFun R n).continuousOn.integrableOn_compact isCompact_Icc
    |>.mono_set Set.Ioo_subset_Icc_self

/-- Pairwise products $\Psi_m \Psi_n$ are Lebesgue integrable on $(-R, R)$ for all
$R \in \mathbb{R}$. -/
theorem integrableOn_polyExpBasisFun_mul (R : ℝ) (m n : ℕ) :
    IntegrableOn (fun x ↦ polyExpBasisFun R m x * polyExpBasisFun R n x)
      (Set.Ioo (-R) R) volume :=
  integrableOn_polyExpEval_mul R (polyExpOrthoPoly R m) (polyExpOrthoPoly R n)

/-- The $L^2(-R, R)$ class of `polyExpBasisFun R n` equals
`InnerProductSpace.gramSchmidtNormed ℝ (polyExpMonomialLp R) n` ($R > 0$). -/
theorem toLp_polyExpBasisFun_eq_gramSchmidtNormed {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (memLp_polyExpBasisFun R n).toLp (polyExpBasisFun R n) =
      InnerProductSpace.gramSchmidtNormed ℝ (polyExpMonomialLp R) n :=
  (polyExpToLp_apply R (polyExpOrthoPoly R n)).symm.trans (polyExpToLp_polyExpOrthoPoly hR n)

/-- Orthonormality of `InnerProductSpace.gramSchmidtNormed ℝ (polyExpMonomialLp R)` in
$L^2(-R, R)$ for $R > 0$. -/
theorem orthonormal_gramSchmidtNormed_polyExpMonomialLp {R : ℝ} (hR : 0 < R) :
    Orthonormal ℝ (InnerProductSpace.gramSchmidtNormed ℝ (polyExpMonomialLp R)) :=
  InnerProductSpace.gramSchmidtNormed_orthonormal (linearIndependent_polyExpMonomialLp hR)

/-- Exact $L^2(-R, R)$ orthonormality $\int_{-R}^R \Psi_m(x)\Psi_n(x)\,dx = \delta_{mn}$
for $R > 0$. -/
theorem integral_polyExpBasisFun_mul {R : ℝ} (hR : 0 < R) (m n : ℕ) :
    (∫ x in Set.Ioo (-R) R, polyExpBasisFun R m x * polyExpBasisFun R n x) =
      if m = n then 1 else 0 := by
  simp_rw [polyExpBasisFun_def]
  rw [← inner_polyExpToLp, polyExpToLp_polyExpOrthoPoly hR m,
    polyExpToLp_polyExpOrthoPoly hR n]
  exact orthonormal_iff_ite.mp (orthonormal_gramSchmidtNormed_polyExpMonomialLp hR) m n

/-- Unit $L^2(-R, R)$ squared norm $\int_{-R}^R \Psi_n(x)^2\,dx = 1$ for $R > 0$. -/
theorem integral_polyExpBasisFun_sq {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (∫ x in Set.Ioo (-R) R, (polyExpBasisFun R n x) ^ 2) = 1 := by
  simpa only [sq, ↓reduceIte] using integral_polyExpBasisFun_mul hR n n

/-- Any finite linear combination $\sum_{n < N} c_n q_{R, n}$ has vanishing coefficients at all
indices $k \ge N$. -/
theorem coeff_sum_range_polyExpOrthoPoly_eq_zero {R : ℝ} (hR : 0 < R) {N k : ℕ}
    (hk : N ≤ k) (c : ℕ → ℝ) :
    (∑ n ∈ Finset.range N, c n • polyExpOrthoPoly R n).coeff k = 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  have hlt : (polyExpOrthoPoly R n).natDegree < k := by
    rw [natDegree_polyExpOrthoPoly hR n]
    exact lt_of_lt_of_le (Finset.mem_range.mp hn) hk
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

/-- **Finite-degree span identity ($R > 0$)**: a polynomial $p \in \mathbb{R}[x]$ is a linear
combination $\sum_{n < N} c_n q_{R, n}$ if and only if $p$ has vanishing $k$-th coefficient for
every $k \ge N$. -/
theorem exists_eq_sum_range_polyExpOrthoPoly_iff {R : ℝ} (hR : 0 < R) (N : ℕ)
    (p : Polynomial ℝ) :
    (∃ c : ℕ → ℝ, p = ∑ n ∈ Finset.range N, c n • polyExpOrthoPoly R n) ↔
      ∀ k ≥ N, p.coeff k = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩ k hk
    exact coeff_sum_range_polyExpOrthoPoly_eq_zero hR hk c
  · induction N generalizing p with
    | zero =>
      intro hp
      refine ⟨fun _ ↦ 0, ?_⟩
      ext k
      simp [hp k (Nat.zero_le k)]
    | succ N ih =>
      intro hp
      let a : ℝ := p.coeff N / (polyExpOrthoPoly R N).leadingCoeff
      let r : Polynomial ℝ := p - a • polyExpOrthoPoly R N
      have hr : ∀ k ≥ N, r.coeff k = 0 := by
        intro k hk
        rcases eq_or_lt_of_le hk with hkN | hgt
        · subst hkN
          have hlead : (polyExpOrthoPoly R N).coeff N = (polyExpOrthoPoly R N).leadingCoeff := by
            rw [Polynomial.leadingCoeff, natDegree_polyExpOrthoPoly hR N]
          simp only [r, a, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
            hlead]
          rw [div_mul_cancel₀ _ (leadingCoeff_polyExpOrthoPoly_pos hR N).ne', sub_self]
        · have hlt : (polyExpOrthoPoly R N).natDegree < k := by
            rw [natDegree_polyExpOrthoPoly hR N]; exact hgt
          simp [r, hp k (Nat.succ_le_of_lt hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      obtain ⟨c₀, hc₀⟩ := ih r hr
      refine ⟨fun n ↦ if n = N then a else c₀ n, ?_⟩
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte]
      have hsum : ∑ x ∈ Finset.range N, (if x = N then a else c₀ x) • polyExpOrthoPoly R x =
          ∑ x ∈ Finset.range N, c₀ x • polyExpOrthoPoly R x :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hxne : x ≠ N := (Finset.mem_range.mp hx).ne
          simp [hxne]
      rw [hsum, ← hc₀]
      simp [r]

/-- Submodule formulation of the finite-degree polynomial span for $R > 0$. -/
theorem span_polyExpOrthoPoly_range {R : ℝ} (hR : 0 < R) (N : ℕ) :
    Submodule.span ℝ (polyExpOrthoPoly R '' (Finset.range N : Set ℕ)) =
      { toAddSubmonoid :=
          { carrier := {p : Polynomial ℝ | ∀ k ≥ N, p.coeff k = 0}
            zero_mem' := fun _ _ ↦ Polynomial.coeff_zero _
            add_mem' := fun ha hb k hk ↦ by simp [ha k hk, hb k hk] }
        smul_mem' := fun c _ hp k hk ↦ by simp [hp k hk] } := by
  ext p
  rw [Finset.coe_range, Submodule.mem_span_image_iff_exists_fun]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, c, rfl⟩ k hk
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hnlt : (n : ℕ) < N := Set.mem_Iio.mp (ht n.2)
    have hdeg : (polyExpOrthoPoly R n).natDegree < k := by
      rw [natDegree_polyExpOrthoPoly hR n]; exact lt_of_lt_of_le hnlt hk
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
  · intro hp
    obtain ⟨c, hc⟩ := (exists_eq_sum_range_polyExpOrthoPoly_iff hR N p).mpr hp
    refine ⟨Finset.range N, by simp [Set.Iio], fun n ↦ c n.1, ?_⟩
    rw [Finset.sum_coe_sort (Finset.range N) (fun m ↦ c m • polyExpOrthoPoly R m), hc]

/-- For $R > 0$, the orthogonal polynomials $\{q_{R, n}\}_{n \in \mathbb{N}}$ span all of
$\mathbb{R}[x]$. -/
theorem span_range_polyExpOrthoPoly {R : ℝ} (hR : 0 < R) :
    Submodule.span ℝ (Set.range (polyExpOrthoPoly R)) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  have hp : ∀ k ≥ p.natDegree + 1, p.coeff k = 0 := fun k hk ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨c, hc⟩ := (exists_eq_sum_range_polyExpOrthoPoly_iff hR (p.natDegree + 1) p).mpr hp
  rw [hc]
  exact Submodule.sum_mem _ fun n _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

/-- Explicit orthogonal expansion of any polynomial $p \in \mathbb{R}[x]$ whose coefficients of
index $k \ge N$ vanish ($R > 0$). -/
theorem eq_sum_range_polyExpOrthoPoly {R : ℝ} (hR : 0 < R) {N : ℕ} {p : Polynomial ℝ}
    (hp : ∀ k ≥ N, p.coeff k = 0) :
    p = ∑ n ∈ Finset.range N,
      (∫ x in Set.Ioo (-R) R, polyExpEval p x * polyExpBasisFun R n x) •
        polyExpOrthoPoly R n := by
  obtain ⟨c, hc⟩ := (exists_eq_sum_range_polyExpOrthoPoly_iff hR N p).mpr hp
  suffices hcoeff : ∀ n ∈ Finset.range N,
      c n = ∫ x in Set.Ioo (-R) R, polyExpEval p x * polyExpBasisFun R n x by
    conv_lhs => rw [hc]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [hcoeff n hn]
  intro n hn
  have hfun : (fun x ↦ polyExpEval p x * polyExpBasisFun R n x) =
      fun x ↦ ∑ m ∈ Finset.range N, c m * (polyExpBasisFun R m x * polyExpBasisFun R n x) := by
    ext x
    conv_lhs => rw [hc]
    rw [polyExpEval_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [polyExpEval_smul, ← polyExpBasisFun_def, mul_assoc]
  rw [hfun, integral_finsetSum _ fun m _ ↦
    (integrableOn_polyExpBasisFun_mul R m n).const_mul (c m)]
  have hterm : ∀ m ∈ Finset.range N,
      (∫ x in Set.Ioo (-R) R, c m * (polyExpBasisFun R m x * polyExpBasisFun R n x)) =
        if m = n then c m else 0 := fun m _ ↦ by
    rw [integral_const_mul, integral_polyExpBasisFun_mul hR m n]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range N) n]
  simp [hn]

/-- Pointwise exact Galerkin reproduction of $E_p$ by the first $N$ modes $\{\Psi_0, \dots,
\Psi_{N - 1}\}$ whenever all coefficients of $p$ of index $k \ge N$ vanish ($R > 0$). -/
theorem polyExpEval_eq_sum_range_polyExpBasisFun {R : ℝ} (hR : 0 < R) {N : ℕ}
    {p : Polynomial ℝ} (hp : ∀ k ≥ N, p.coeff k = 0) (x : ℝ) :
    polyExpEval p x = ∑ n ∈ Finset.range N,
      (∫ t in Set.Ioo (-R) R, polyExpEval p t * polyExpBasisFun R n t) *
        polyExpBasisFun R n x := by
  conv_lhs => rw [eq_sum_range_polyExpOrthoPoly hR hp]
  rw [polyExpEval_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [polyExpEval_smul, ← polyExpBasisFun_def]

end GramSchmidt

/-! ### 4. Hilbert-Basis Completeness and Parseval's Identity -/

section Completeness

private lemma span_gramSchmidtNormed_eq_range_polyExpToLp {R : ℝ} (hR : 0 < R) :
    Submodule.span ℝ
        (Set.range (InnerProductSpace.gramSchmidtNormed ℝ (polyExpMonomialLp R))) =
      LinearMap.range (polyExpToLp R) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact ⟨polyExpOrthoPoly R n, polyExpToLp_polyExpOrthoPoly hR n⟩
  · rintro _ ⟨p, rfl⟩
    have hp : p ∈ Submodule.span ℝ (Set.range (polyExpOrthoPoly R)) := by
      rw [span_range_polyExpOrthoPoly hR]; trivial
    have hmap := Submodule.mem_map_of_mem (f := polyExpToLp R) hp
    have hfun : (polyExpToLp R) ∘ (polyExpOrthoPoly R) =
        InnerProductSpace.gramSchmidtNormed ℝ (polyExpMonomialLp R) := by
      funext n
      exact polyExpToLp_polyExpOrthoPoly hR n
    rwa [Submodule.map_span, ← Set.range_comp, hfun] at hmap

/-- **Weierstrass completeness in $L^2(-R, R)$ ($R > 0$)**: the linear span of
`InnerProductSpace.gramSchmidtNormed ℝ (polyExpMonomialLp R)` is dense in $L^2(-R, R)$. -/
theorem topologicalClosure_span_gramSchmidtNormed_polyExpMonomialLp {R : ℝ} (hR : 0 < R) :
    (Submodule.span ℝ
      (Set.range
        (InnerProductSpace.gramSchmidtNormed ℝ (polyExpMonomialLp R)))).topologicalClosure =
      ⊤ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (-R) R)
  have hμ_lt : volume (Set.Ioo (-R) R) < ⊤ := by simp [Real.volume_Ioo]
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  have : μ.WeaklyRegular :=
    MeasureTheory.Measure.WeaklyRegular.restrict_of_measure_ne_top hμ_lt.ne
  rw [eq_top_iff]
  rintro F -
  rw [span_gramSchmidtNormed_eq_range_polyExpToLp hR, ← SetLike.mem_coe,
    Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨g, hg_dist, hg_mem⟩ :=
    (Lp.memLp F).exists_boundedContinuous_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hε2.ne'
  let G : Lp ℝ 2 μ := hg_mem.toLp g
  have hFG : dist F G < ε / 2 := by
    have hed : edist F G ≤ ENNReal.ofReal (ε / 4) := by
      rw [← Lp.toLp_coeFn F (Lp.memLp F), Lp.edist_toLp_toLp]
      exact hg_dist
    rw [dist_edist]
    have hle : (edist F G).toReal ≤ ε / 4 := by
      rw [← ENNReal.toReal_ofReal (by linarith : 0 ≤ ε / 4)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    linarith
  let C : ℝ := Real.exp R * Real.sqrt (2 * R) + 1
  have hC : 0 < C := by positivity
  let δ : ℝ := (ε / 2) / C
  have hδ : 0 < δ := div_pos (by linarith) hC
  have hcont : ContinuousOn (fun x : ℝ ↦ g x * Real.exp (-x)) (Set.Icc (-R) R) :=
    (g.continuous.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R
    (fun x ↦ g x * Real.exp (-x)) hcont δ hδ
  refine ⟨polyExpToLp R p, ⟨p, rfl⟩, ?_⟩
  have hGp : dist G (polyExpToLp R p) < ε / 2 := by
    rw [dist_eq_norm]
    have hae : ∀ᵐ x ∂μ, ‖(G - polyExpToLp R p) x‖ ≤ δ * Real.exp R := by
      filter_upwards [Lp.coeFn_sub G (polyExpToLp R p), hg_mem.coeFn_toLp,
        coeFn_polyExpToLp R p, ae_restrict_mem measurableSet_Ioo] with x hsub hg hp_ae hx
      rw [hsub, Pi.sub_apply, hg, hp_ae, Real.norm_eq_abs, abs_sub_comm]
      have hxIcc : x ∈ Set.Icc (-R) R := Set.Ioo_subset_Icc_self hx
      have hid : polyExpEval p x - g x = (p.eval x - g x * Real.exp (-x)) * Real.exp x := by
        rw [polyExpEval_def, sub_mul, mul_assoc, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, mul_one]
      rw [hid, abs_mul, abs_of_pos (Real.exp_pos x)]
      exact mul_le_mul (hp x hxIcc).le (Real.exp_le_exp.mpr hx.2.le)
        (Real.exp_pos x).le hδ.le
    have hnorm := Lp.norm_le_of_ae_bound (f := G - polyExpToLp R p)
      (mul_nonneg hδ.le (Real.exp_pos R).le) hae
    have hmeas : (measureUnivNNReal μ : ℝ) = 2 * R := by
      change ((μ Set.univ).toNNReal : ℝ) = 2 * R
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
      exact Real.coe_toNNReal (2 * R) (by linarith)
    simp only [ENNReal.toReal_ofNat, hmeas, ← one_div, ← Real.sqrt_eq_rpow] at hnorm
    have hstrict : Real.sqrt (2 * R) * (δ * Real.exp R) < ε / 2 := by
      have h1 : Real.exp R * Real.sqrt (2 * R) < C := by simp [C]
      calc Real.sqrt (2 * R) * (δ * Real.exp R)
          = δ * (Real.exp R * Real.sqrt (2 * R)) := by ring
        _ < δ * C := mul_lt_mul_of_pos_left h1 hδ
        _ = ε / 2 := div_mul_cancel₀ (ε / 2) hC.ne'
    exact lt_of_le_of_lt hnorm hstrict
  exact (dist_triangle F G (polyExpToLp R p)).trans_lt (add_lt_add hFG hGp |>.trans_eq (by ring))

/-- Klibanov's polynomial-exponential orthonormal Hilbert basis of $L^2(-R, R)$ for $R > 0$. -/
def polyExpHilbertBasis {R : ℝ} (hR : 0 < R) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo (-R) R))) :=
  HilbertBasis.mk (orthonormal_gramSchmidtNormed_polyExpMonomialLp hR)
    (topologicalClosure_span_gramSchmidtNormed_polyExpMonomialLp hR).ge

@[simp]
theorem coe_polyExpHilbertBasis {R : ℝ} (hR : 0 < R) :
    ⇑(polyExpHilbertBasis hR) =
      InnerProductSpace.gramSchmidtNormed ℝ (polyExpMonomialLp R) :=
  HilbertBasis.coe_mk _ _

/-- Identification of the $n$-th `polyExpHilbertBasis` vector with
`polyExpToLp R (polyExpOrthoPoly R n)`. -/
theorem polyExpHilbertBasis_apply_eq_polyExpToLp {R : ℝ} (hR : 0 < R) (n : ℕ) :
    polyExpHilbertBasis hR n = polyExpToLp R (polyExpOrthoPoly R n) := by
  rw [coe_polyExpHilbertBasis, polyExpToLp_polyExpOrthoPoly hR n]

/-- Almost-everywhere representative of `polyExpHilbertBasis hR n` on $(-R, R)$. -/
theorem coeFn_polyExpHilbertBasis {R : ℝ} (hR : 0 < R) (n : ℕ) :
    ⇑(polyExpHilbertBasis hR n) =ᵐ[volume.restrict (Set.Ioo (-R) R)] polyExpBasisFun R n := by
  rw [polyExpHilbertBasis_apply_eq_polyExpToLp]
  exact coeFn_polyExpToLp R (polyExpOrthoPoly R n)

/-- The $n$-th polynomial-exponential Fourier–Galerkin coefficient
$c_n(f) = \int_{-R}^R f(x)\Psi_n(x)\,dx$. -/
def polyExpCoeff (R : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in Set.Ioo (-R) R, f x * polyExpBasisFun R n x

/-- Unfolding identity for `PaperLib.PolyExpBasis.polyExpCoeff`. -/
theorem polyExpCoeff_def (R : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    polyExpCoeff R f n = ∫ x in Set.Ioo (-R) R, f x * polyExpBasisFun R n x := by rfl

@[simp, grind =]
theorem polyExpCoeff_zero (R : ℝ) (n : ℕ) : polyExpCoeff R 0 n = 0 := by
  simp [polyExpCoeff_def]

@[simp, grind =]
theorem polyExpCoeff_smul (R c : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    polyExpCoeff R (c • f) n = c * polyExpCoeff R f n := by
  simp only [polyExpCoeff_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- Additivity of `polyExpCoeff` on $L^2(-R, R)$ functions. -/
theorem polyExpCoeff_add {R : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (-R) R)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-R) R))) (n : ℕ) :
    polyExpCoeff R (f + g) n = polyExpCoeff R f n + polyExpCoeff R g n := by
  simp only [polyExpCoeff_def, Pi.add_apply, add_mul]
  exact integral_add (hf.integrable_mul (memLp_polyExpBasisFun R n))
    (hg.integrable_mul (memLp_polyExpBasisFun R n))

/-- Subtractivity of `polyExpCoeff` on $L^2(-R, R)$ functions. -/
theorem polyExpCoeff_sub {R : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (-R) R)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-R) R))) (n : ℕ) :
    polyExpCoeff R (f - g) n = polyExpCoeff R f n - polyExpCoeff R g n := by
  simp only [polyExpCoeff_def, Pi.sub_apply, sub_mul]
  exact integral_sub (hf.integrable_mul (memLp_polyExpBasisFun R n))
    (hg.integrable_mul (memLp_polyExpBasisFun R n))

/-- Kronecker-delta action of `polyExpCoeff` on the basis functions $\Psi_m$ ($R > 0$). -/
@[simp, grind =]
theorem polyExpCoeff_polyExpBasisFun {R : ℝ} (hR : 0 < R) (m n : ℕ) :
    polyExpCoeff R (polyExpBasisFun R m) n = if m = n then 1 else 0 :=
  integral_polyExpBasisFun_mul hR m n

/-- Coordinates of any $L^2(-R, R)$ class `F` in `polyExpHilbertBasis` equal
`polyExpCoeff R F n`. -/
theorem repr_polyExpHilbertBasis_apply {R : ℝ} (hR : 0 < R)
    (F : Lp ℝ 2 (volume.restrict (Set.Ioo (-R) R))) (n : ℕ) :
    (polyExpHilbertBasis hR).repr F n = polyExpCoeff R (⇑F) n := by
  rw [(polyExpHilbertBasis hR).repr_apply_apply, MeasureTheory.L2.inner_def, polyExpCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_polyExpHilbertBasis hR n] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial]

/-- Coordinates of `hf.toLp f` in `polyExpHilbertBasis` equal `polyExpCoeff R f n`. -/
@[simp, grind =]
theorem repr_polyExpHilbertBasis_toLp {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (-R) R))) (n : ℕ) :
    (polyExpHilbertBasis hR).repr (hf.toLp f) n = polyExpCoeff R f n := by
  rw [repr_polyExpHilbertBasis_apply, polyExpCoeff_def, polyExpCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- Unconditional $L^2(-R, R)$ Fourier–Galerkin series expansion
$[f] = \sum_{n = 0}^\infty c_n(f) [\Psi_n]$ for $R > 0$. -/
theorem hasSum_polyExpHilbertBasis {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (-R) R))) :
    HasSum (fun n ↦ polyExpCoeff R f n • polyExpHilbertBasis hR n) (hf.toLp f) := by
  simpa only [repr_polyExpHilbertBasis_toLp hR hf] using
    (polyExpHilbertBasis hR).hasSum_repr (hf.toLp f)

/-- Parseval `HasSum` identity $\sum_{n = 0}^\infty c_n(f)^2 = \int_{-R}^R f(x)^2\,dx$
for $f \in L^2(-R, R)$ ($R > 0$). -/
theorem hasSum_polyExpCoeff_sq {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (-R) R))) :
    HasSum (fun n ↦ (polyExpCoeff R f n) ^ 2) (∫ x in Set.Ioo (-R) R, (f x) ^ 2) := by
  have h := (polyExpHilbertBasis hR).hasSum_inner_mul_inner (hf.toLp f) (hf.toLp f)
  have hterm : (fun n ↦ inner ℝ (hf.toLp f) (polyExpHilbertBasis hR n) *
      inner ℝ (polyExpHilbertBasis hR n) (hf.toLp f)) =
      fun n ↦ (polyExpCoeff R f n) ^ 2 := by
    ext n
    rw [real_inner_comm (polyExpHilbertBasis hR n) (hf.toLp f), ← sq,
      ← (polyExpHilbertBasis hR).repr_apply_apply, repr_polyExpHilbertBasis_toLp hR hf]
  have hrhs : inner ℝ (hf.toLp f) (hf.toLp f) = ∫ x in Set.Ioo (-R) R, (f x) ^ 2 := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, ← sq]
  rwa [hterm, hrhs] at h

/-- Square-summability $\sum_{n = 0}^\infty c_n(f)^2 < \infty$ of polynomial-exponential Fourier
coefficients for $f \in L^2(-R, R)$ ($R > 0$). -/
theorem summable_polyExpCoeff_sq {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (-R) R))) :
    Summable (fun n ↦ (polyExpCoeff R f n) ^ 2) :=
  (hasSum_polyExpCoeff_sq hR hf).summable

/-- **Parseval's identity ($R > 0$)**: for every $f \in L^2(-R, R)$,
$\sum_{n = 0}^\infty c_n(f)^2 = \int_{-R}^R f(x)^2\,dx$. -/
theorem tsum_polyExpCoeff_sq {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (-R) R))) :
    (∑' n : ℕ, (polyExpCoeff R f n) ^ 2) = ∫ x in Set.Ioo (-R) R, (f x) ^ 2 :=
  (hasSum_polyExpCoeff_sq hR hf).tsum_eq

/-- If $f \in L^2(-R, R)$ ($R > 0$) has vanishing polynomial-exponential Fourier coefficients
$c_n(f) = 0$ for all $n \in \mathbb{N}$, then $f = 0$ almost everywhere on $(-R, R)$. -/
theorem ae_eq_zero_of_forall_polyExpCoeff_eq_zero {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (-R) R)))
    (hzero : ∀ n : ℕ, polyExpCoeff R f n = 0) :
    f =ᵐ[volume.restrict (Set.Ioo (-R) R)] 0 := by
  have hrepr : (polyExpHilbertBasis hR).repr (hf.toLp f) = 0 := by
    apply lp.ext
    ext n
    simp [repr_polyExpHilbertBasis_toLp hR hf n, hzero n]
  have hF0 : hf.toLp f = 0 :=
    (polyExpHilbertBasis hR).repr.injective (hrepr.trans (map_zero _).symm)
  exact hf.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hF0)

end Completeness

/-! ### 5. Non-Vanishing Derivatives and Klibanov's Derivative Gram Matrix -/

section DerivGramMatrix

/-- First derivative formula $\Psi_n'(x) = E_{(D + I) q_{R, n}}(x)$. -/
theorem deriv_polyExpBasisFun (R : ℝ) (n : ℕ) (x : ℝ) :
    deriv (polyExpBasisFun R n) x = polyExpEval (polyExpShiftDeriv (polyExpOrthoPoly R n)) x :=
  deriv_polyExpEval (polyExpOrthoPoly R n) x

/-- Decomposition $\Psi_n'(x) = E_{q_{R, n}'}(x) + \Psi_n(x)$ into a lower-degree
polynomial-exponential term plus $\Psi_n(x)$. -/
theorem deriv_polyExpBasisFun_eq_add (R : ℝ) (n : ℕ) (x : ℝ) :
    deriv (polyExpBasisFun R n) x =
      polyExpEval (polyExpOrthoPoly R n).derivative x + polyExpBasisFun R n x := by
  rw [deriv_polyExpBasisFun, polyExpShiftDeriv_apply, polyExpEval_add, polyExpBasisFun_def]

/-- Iterated derivative formula $\Psi_n^{(k)}(x) = E_{(D + I)^k q_{R, n}}(x)$. -/
theorem iteratedDeriv_polyExpBasisFun (R : ℝ) (n k : ℕ) (x : ℝ) :
    iteratedDeriv k (polyExpBasisFun R n) x =
      polyExpEval (polyExpShiftDeriv^[k] (polyExpOrthoPoly R n)) x :=
  iteratedDeriv_polyExpEval (polyExpOrthoPoly R n) k x

/-- Every iterated derivative $\Psi_n^{(k)}$ belongs to $L^2(-R, R)$ for all $R \in \mathbb{R}$. -/
theorem memLp_iteratedDeriv_polyExpBasisFun (R : ℝ) (n k : ℕ) :
    MemLp (iteratedDeriv k (polyExpBasisFun R n)) 2 (volume.restrict (Set.Ioo (-R) R)) := by
  have hfun : iteratedDeriv k (polyExpBasisFun R n) =
      polyExpEval (polyExpShiftDeriv^[k] (polyExpOrthoPoly R n)) :=
    iteratedDeriv_polyExpEval_fun (polyExpOrthoPoly R n) k
  rw [hfun]
  exact memLp_polyExpEval R _

/-- The first derivative $\Psi_n'$ belongs to $L^2(-R, R)$ for all $R \in \mathbb{R}$. -/
theorem memLp_deriv_polyExpBasisFun (R : ℝ) (n : ℕ) :
    MemLp (deriv (polyExpBasisFun R n)) 2 (volume.restrict (Set.Ioo (-R) R)) := by
  simpa only [iteratedDeriv_one] using memLp_iteratedDeriv_polyExpBasisFun R n 1

/-- Every pairing $\Psi_n \Psi_m'$ is integrable on $(-R, R)$ for all $R \in \mathbb{R}$. -/
theorem integrableOn_polyExpBasisFun_mul_deriv (R : ℝ) (n m : ℕ) :
    IntegrableOn (fun x ↦ polyExpBasisFun R n x * deriv (polyExpBasisFun R m) x)
      (Set.Ioo (-R) R) volume :=
  (memLp_polyExpBasisFun R n).integrable_mul (memLp_deriv_polyExpBasisFun R m)

/-- **Strict $L^2(-R, R)$ positivity of all iterated derivatives ($R > 0$)**:
for every mode $n \in \mathbb{N}$ and derivative order $k \in \mathbb{N}$,
$\int_{-R}^R (\Psi_n^{(k)}(x))^2\,dx > 0$. -/
theorem integral_iteratedDeriv_polyExpBasisFun_sq_pos {R : ℝ} (hR : 0 < R) (n k : ℕ) :
    0 < ∫ x in Set.Ioo (-R) R, (iteratedDeriv k (polyExpBasisFun R n) x) ^ 2 := by
  simp_rw [iteratedDeriv_polyExpBasisFun]
  exact (integral_polyExpEval_sq_pos_iff hR).mpr
    (iterate_polyExpShiftDeriv_ne_zero k (polyExpOrthoPoly_ne_zero hR n))

/-- **Pointwise non-vanishing of all iterated derivatives ($R > 0$)**:
for every $n, k \in \mathbb{N}$, there exists $x \in (-R, R)$ with $\Psi_n^{(k)}(x) \neq 0$. -/
theorem exists_iteratedDeriv_polyExpBasisFun_ne_zero {R : ℝ} (hR : 0 < R) (n k : ℕ) :
    ∃ x ∈ Set.Ioo (-R) R, iteratedDeriv k (polyExpBasisFun R n) x ≠ 0 := by
  by_contra h
  push Not at h
  have hpos := integral_iteratedDeriv_polyExpBasisFun_sq_pos hR n k
  have hzero : (∫ x in Set.Ioo (-R) R, (iteratedDeriv k (polyExpBasisFun R n) x) ^ 2) = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [h x hx]
  exact lt_irrefl 0 (hzero ▸ hpos)

/-- Strict $L^2(-R, R)$ positivity of $\Psi_n'$ for every $n \in \mathbb{N}$ ($R > 0$). -/
theorem integral_deriv_polyExpBasisFun_sq_pos {R : ℝ} (hR : 0 < R) (n : ℕ) :
    0 < ∫ x in Set.Ioo (-R) R, (deriv (polyExpBasisFun R n) x) ^ 2 := by
  simpa only [iteratedDeriv_one] using integral_iteratedDeriv_polyExpBasisFun_sq_pos hR n 1

/-- For every $n \in \mathbb{N}$ and $R > 0$, $\Psi_n'$ does not vanish identically on $(-R, R)$. -/
theorem exists_deriv_polyExpBasisFun_ne_zero {R : ℝ} (hR : 0 < R) (n : ℕ) :
    ∃ x ∈ Set.Ioo (-R) R, deriv (polyExpBasisFun R n) x ≠ 0 := by
  simpa only [iteratedDeriv_one] using exists_iteratedDeriv_polyExpBasisFun_ne_zero hR n 1

/-- Strict $L^2(-R, R)$ positivity of $\Psi_n''$ for every $n \in \mathbb{N}$ ($R > 0$). -/
theorem integral_iteratedDeriv_two_polyExpBasisFun_sq_pos {R : ℝ} (hR : 0 < R) (n : ℕ) :
    0 < ∫ x in Set.Ioo (-R) R, (iteratedDeriv 2 (polyExpBasisFun R n) x) ^ 2 :=
  integral_iteratedDeriv_polyExpBasisFun_sq_pos hR n 2

/-- For every $n \in \mathbb{N}$ and $R > 0$, $\Psi_n''$ does not vanish identically on
$(-R, R)$. -/
theorem exists_iteratedDeriv_two_polyExpBasisFun_ne_zero {R : ℝ} (hR : 0 < R) (n : ℕ) :
    ∃ x ∈ Set.Ioo (-R) R, iteratedDeriv 2 (polyExpBasisFun R n) x ≠ 0 :=
  exists_iteratedDeriv_polyExpBasisFun_ne_zero hR n 2

/-- **Klibanov's $N \times N$ derivative Gram matrix** on $(-R, R)$, with $(m, n)$-entry
$\langle \Psi_n, \Psi_m' \rangle_{L^2(-R, R)} = \int_{-R}^R \Psi_n(x)\Psi_m'(x)\,dx$. -/
def derivGramMatrix (R : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m n : Fin N ↦
    ∫ x in Set.Ioo (-R) R, polyExpBasisFun R n x * deriv (polyExpBasisFun R m) x

/-- Unfolding identity for `PaperLib.PolyExpBasis.derivGramMatrix`. -/
theorem derivGramMatrix_def (R : ℝ) (N : ℕ) :
    derivGramMatrix R N =
      Matrix.of fun m n : Fin N ↦
        ∫ x in Set.Ioo (-R) R, polyExpBasisFun R n x * deriv (polyExpBasisFun R m) x := by rfl

@[simp, grind =]
theorem derivGramMatrix_apply (R : ℝ) {N : ℕ} (m n : Fin N) :
    derivGramMatrix R N m n =
      ∫ x in Set.Ioo (-R) R, polyExpBasisFun R n x * deriv (polyExpBasisFun R m) x := by rfl

/-- Core upper-half pairing law ($R > 0$): whenever $m \le n$, the derivative pairing
$\int_{-R}^R \Psi_n(x)\Psi_m'(x)\,dx$ equals $\delta_{mn}$. -/
theorem integral_polyExpBasisFun_mul_deriv_of_le {R : ℝ} (hR : 0 < R) {m n : ℕ}
    (hmn : m ≤ n) :
    (∫ x in Set.Ioo (-R) R, polyExpBasisFun R n x * deriv (polyExpBasisFun R m) x) =
      if m = n then 1 else 0 := by
  let q : Polynomial ℝ := (polyExpOrthoPoly R m).derivative
  have hq : ∀ k ≥ m, q.coeff k = 0 := by
    intro k hk
    rw [Polynomial.coeff_derivative]
    have hlt : (polyExpOrthoPoly R m).natDegree < k + 1 := by
      rw [natDegree_polyExpOrthoPoly hR m]; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
  have hsplit : ∀ x, polyExpBasisFun R n x * deriv (polyExpBasisFun R m) x =
      polyExpBasisFun R n x * polyExpEval q x +
        polyExpBasisFun R n x * polyExpBasisFun R m x := fun x ↦ by
    rw [deriv_polyExpBasisFun_eq_add, mul_add]
  simp_rw [hsplit]
  have hint1 : IntegrableOn (fun x ↦ polyExpBasisFun R n x * polyExpEval q x)
      (Set.Ioo (-R) R) volume :=
    (memLp_polyExpBasisFun R n).integrable_mul (memLp_polyExpEval R q)
  rw [integral_add hint1 (integrableOn_polyExpBasisFun_mul R n m)]
  have horth : (∫ x in Set.Ioo (-R) R, polyExpBasisFun R n x * polyExpEval q x) = 0 := by
    have hexp : ∀ x, polyExpBasisFun R n x * polyExpEval q x =
        ∑ j ∈ Finset.range m,
          (∫ t in Set.Ioo (-R) R, polyExpEval q t * polyExpBasisFun R j t) *
            (polyExpBasisFun R n x * polyExpBasisFun R j x) := fun x ↦ by
      rw [polyExpEval_eq_sum_range_polyExpBasisFun hR hq x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun j _ ↦
      (integrableOn_polyExpBasisFun_mul R n j).const_mul _]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjne : n ≠ j := (lt_of_lt_of_le (Finset.mem_range.mp hj) hmn).ne'
    rw [integral_const_mul, integral_polyExpBasisFun_mul hR n j]
    simp [hjne]
  rw [horth, zero_add, integral_polyExpBasisFun_mul hR n m]
  by_cases h : m = n <;> simp [h, eq_comm]

/-- Unit diagonal $(M_N)_{i, i} = 1$ of Klibanov's derivative Gram matrix for $R > 0$. -/
@[grind =]
theorem derivGramMatrix_diag {R : ℝ} {N : ℕ} (hR : 0 < R) (i : Fin N) :
    derivGramMatrix R N i i = 1 := by
  rw [derivGramMatrix_apply, integral_polyExpBasisFun_mul_deriv_of_le hR le_rfl]
  simp

/-- Superdiagonal entries of Klibanov's derivative Gram matrix vanish: $(M_N)_{m, n} = 0$
whenever $m < n$ ($R > 0$). -/
theorem derivGramMatrix_eq_zero_of_lt {R : ℝ} {N : ℕ} (hR : 0 < R) {m n : Fin N}
    (hmn : m < n) :
    derivGramMatrix R N m n = 0 := by
  rw [derivGramMatrix_apply, integral_polyExpBasisFun_mul_deriv_of_le hR hmn.le]
  have hne : (m : ℕ) ≠ (n : ℕ) := Fin.val_ne_of_ne hmn.ne
  simp [hne]

/-- For $R > 0$, Klibanov's derivative Gram matrix $M_N$ is lower-triangular. -/
theorem isLowerTriangular_derivGramMatrix {R : ℝ} (hR : 0 < R) (N : ℕ) :
    (derivGramMatrix R N).IsLowerTriangular :=
  fun _ _ hmn ↦ derivGramMatrix_eq_zero_of_lt hR hmn

/-- For $R > 0$, the transpose $M_N^{\mathsf{T}}$ of Klibanov's derivative Gram matrix is
upper-triangular. -/
theorem isUpperTriangular_transpose_derivGramMatrix {R : ℝ} (hR : 0 < R) (N : ℕ) :
    (derivGramMatrix R N).transpose.IsUpperTriangular :=
  (isLowerTriangular_derivGramMatrix hR N).transpose

/-- **Unit determinant theorem** ($\det M_N = 1$) for Klibanov's derivative Gram matrix
($R > 0$). -/
@[simp, grind =]
theorem det_derivGramMatrix {R : ℝ} (hR : 0 < R) (N : ℕ) :
    (derivGramMatrix R N).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (derivGramMatrix R N)
    (isLowerTriangular_derivGramMatrix hR N)]
  exact Finset.prod_eq_one fun i _ ↦ derivGramMatrix_diag hR i

/-- The transpose $M_N^{\mathsf{T}}$ also has determinant $1$ for $R > 0$. -/
@[grind =]
theorem det_transpose_derivGramMatrix {R : ℝ} (hR : 0 < R) (N : ℕ) :
    (derivGramMatrix R N).transpose.det = 1 := by
  rw [Matrix.det_transpose, det_derivGramMatrix hR N]

/-- Klibanov's derivative Gram matrix $M_N$ is invertible (a unit in `Matrix (Fin N) (Fin N) ℝ`)
for every $R > 0$ and $N \in \mathbb{N}$. -/
theorem isUnit_derivGramMatrix {R : ℝ} (hR : 0 < R) (N : ℕ) :
    IsUnit (derivGramMatrix R N) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_derivGramMatrix hR N]
  exact isUnit_one

/-- The transpose $M_N^{\mathsf{T}}$ of Klibanov's derivative Gram matrix is invertible for every
$R > 0$ and $N \in \mathbb{N}$. -/
theorem isUnit_transpose_derivGramMatrix {R : ℝ} (hR : 0 < R) (N : ℕ) :
    IsUnit (derivGramMatrix R N).transpose := by
  rw [Matrix.isUnit_iff_isUnit_det, det_transpose_derivGramMatrix hR N]
  exact isUnit_one

/-- Trivial-kernel consequence for $M_N^{\mathsf{T}}$ ($R > 0$): if $M_N^{\mathsf{T}} v = 0$,
then $v = 0$. -/
theorem eq_zero_of_mulVec_transpose_derivGramMatrix_eq_zero {R : ℝ} {N : ℕ} (hR : 0 < R)
    {v : Fin N → ℝ} (hv : (derivGramMatrix R N).transpose.mulVec v = 0) :
    v = 0 :=
  Matrix.eq_zero_of_mulVec_eq_zero (by rw [det_transpose_derivGramMatrix hR N]; exact one_ne_zero)
    hv

/-- **Sharpness contrast against constant-initial-mode families**: for any $R, c \in \mathbb{R}$,
any $N \in \mathbb{N}$, and any family $\Phi \colon \mathbb{N} \to \mathbb{R} \to \mathbb{R}$
whose initial mode $\Phi_0$ equals a constant $c$ on $(-R, R)$, the $(N + 1) \times (N + 1)$
derivative Gram matrix $(\int_{-R}^R \Phi_n(x)\Phi_m'(x)\,dx)_{0 \le m, n \le N}$ has determinant
$0$. -/
theorem det_derivGram_eq_zero_of_eqOn_const {R c : ℝ} (N : ℕ) {Φ : ℕ → ℝ → ℝ}
    (hΦ : Set.EqOn (Φ 0) (fun _ ↦ c) (Set.Ioo (-R) R)) :
    (Matrix.of fun m n : Fin (N + 1) ↦
      ∫ x in Set.Ioo (-R) R, Φ n x * deriv (Φ m) x).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (N + 1)) fun n ↦ ?_
  simp only [Matrix.of_apply, Fin.val_zero]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  have hev : Φ 0 =ᶠ[nhds x] fun _ ↦ c :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hΦ
  rw [hev.deriv_eq, deriv_const, mul_zero]

/-- Concrete instantiation of the constant-mode singularity on any family starting with the
normalized constant mode $\Phi_0(x) = 1 / \sqrt{2R}$ on $(-R, R)$ (such as classical Legendre or
cosine bases). -/
theorem det_derivGram_normalized_const_eq_zero (R : ℝ) (N : ℕ) (Φ : ℕ → ℝ → ℝ) :
    (Matrix.of fun m n : Fin (N + 1) ↦
      ∫ x in Set.Ioo (-R) R,
        (Function.update Φ 0 (fun _ ↦ 1 / Real.sqrt (2 * R))) n x *
          deriv ((Function.update Φ 0 (fun _ ↦ 1 / Real.sqrt (2 * R))) m) x).det = 0 :=
  det_derivGram_eq_zero_of_eqOn_const (c := 1 / Real.sqrt (2 * R)) N (fun _ _ ↦ rfl)

end DerivGramMatrix

end PaperLib.PolyExpBasis
