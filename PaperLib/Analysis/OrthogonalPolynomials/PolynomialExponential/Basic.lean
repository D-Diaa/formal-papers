module

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import TauCeti.MeasureTheory.Function.BoundedSupportExponential

/-!
# One-Dimensional Polynomial-Exponential Hilbert Bases

This module develops the one-dimensional polynomial-exponential orthonormal basis
$\{\Psi_n^{(a,b)}\}_{n \in \mathbb{N}}$ of $L^2((a, b))$ introduced by Klibanov (2017) for
partial differential equations and coefficient inverse problems on bounded intervals $(a, b)$,
covering the centered envelope $e^{(a,b)}(s) = \exp(s - (a + b) / 2)$ and weight
$w^{(a,b)}(s) = \exp(2 s - (a + b))$, the monic $w^{(a,b)}$-orthogonal polynomials $p_n^{(a,b)}$
with squared norms $h_n^{(a,b)}$, the exact `Lp` Gram--Schmidt bridge from the generators
$\phi_n^{(a,b)}(s) = s^n e^{(a,b)}(s)$, `HilbertBasis` completeness via exponential moment
determinacy, shift-derivative formulas for $\frac{\mathrm{d}^k}{\mathrm{d}s^k} \Psi_n^{(a,b)}$,
closed-form ground and first-excited derivative couplings, universal non-vanishing derivatives,
and degenerate-interval sharpness for $b \le a$.

## Main declarations

* `PaperLib.MeasureTheory.polyExpEnvelope`, `PaperLib.MeasureTheory.polyExpWeight`,
  `PaperLib.MeasureTheory.polyExpGenerator`, `PaperLib.MeasureTheory.polyExpEnvelope_sq`,
  `PaperLib.MeasureTheory.sqrt_polyExpWeight`, `PaperLib.MeasureTheory.deriv_polyExpEnvelope`,
  `PaperLib.MeasureTheory.iteratedDeriv_polyExpEnvelope`.
* `PaperLib.MeasureTheory.polyExpMonicPoly`, `PaperLib.MeasureTheory.polyExpNormSq`,
  `PaperLib.MeasureTheory.isMonicOrthogonalOn_polyExpMonicPoly`,
  `PaperLib.MeasureTheory.monic_polyExpMonicPoly`,
  `PaperLib.MeasureTheory.natDegree_polyExpMonicPoly`,
  `PaperLib.MeasureTheory.degree_polyExpMonicPoly`, `PaperLib.MeasureTheory.polyExpNormSq_pos`,
  `PaperLib.MeasureTheory.polyExpMonicPoly_zero`, `PaperLib.MeasureTheory.polyExpNormSq_zero`,
  `PaperLib.MeasureTheory.polyExpMonicPoly_one_derivative`.
* `PaperLib.MeasureTheory.polyExpOrthogonalFun`, `PaperLib.MeasureTheory.polyExpBasisFun`,
  `PaperLib.MeasureTheory.polyExpGeneratorLp`, `PaperLib.MeasureTheory.polyExpOrthogonalLp`,
  `PaperLib.MeasureTheory.polyExpBasisLp`,
  `PaperLib.MeasureTheory.integral_Ioo_polyExpBasisFun_mul`.
* `PaperLib.MeasureTheory.polyExpOrthogonalLp_eq_gramSchmidt`,
  `PaperLib.MeasureTheory.polyExpBasisLp_eq_gramSchmidtNormed`,
  `PaperLib.MeasureTheory.linearIndependent_polyExpGeneratorLp`,
  `PaperLib.MeasureTheory.polyExpHilbertBasis`,
  `PaperLib.MeasureTheory.polyExpHilbertBasis_apply`,
  `PaperLib.MeasureTheory.coeFn_polyExpHilbertBasis`,
  `PaperLib.MeasureTheory.dense_span_polyExpGeneratorLp`.
* `PaperLib.MeasureTheory.polyExpShiftDerivPoly`, `PaperLib.MeasureTheory.polyExpIterDerivPoly`,
  `PaperLib.MeasureTheory.iteratedDeriv_polyExpBasisFun`,
  `PaperLib.MeasureTheory.deriv_polyExpBasisFun`,
  `PaperLib.MeasureTheory.iteratedDeriv_two_polyExpBasisFun`,
  `PaperLib.MeasureTheory.degree_polyExpIterDerivPoly`,
  `PaperLib.MeasureTheory.leadingCoeff_polyExpIterDerivPoly`,
  `PaperLib.MeasureTheory.deriv_polyExpBasisFun_zero`,
  `PaperLib.MeasureTheory.iteratedDeriv_two_polyExpBasisFun_zero`,
  `PaperLib.MeasureTheory.integral_Ioo_deriv_polyExpBasisFun_zero_mul`,
  `PaperLib.MeasureTheory.integral_Ioo_deriv_polyExpBasisFun_one_mul_zero`,
  `PaperLib.MeasureTheory.integral_Ioo_deriv_polyExpBasisFun_one_mul_zero_pos`,
  `PaperLib.MeasureTheory.exists_mem_Ioo_iteratedDeriv_polyExpBasisFun_ne_zero`,
  `PaperLib.MeasureTheory.exists_mem_Ioo_deriv_polyExpBasisFun_ne_zero`,
  `PaperLib.MeasureTheory.exists_mem_Ioo_iteratedDeriv_two_polyExpBasisFun_ne_zero`,
  `PaperLib.MeasureTheory.integral_Ioo_iteratedDeriv_polyExpBasisFun_sq_pos`,
  `PaperLib.MeasureTheory.polyExpNormSq_of_le`, `PaperLib.MeasureTheory.polyExpBasisFun_of_le`.
-/

public section

open Finset MeasureTheory Polynomial Set
open scoped ENNReal Topology

namespace PaperLib.MeasureTheory

noncomputable section

/-! ### Private analytic and algebraic helpers -/

private lemma exists_mem_Ioo_eval_ne_zero {a b : ℝ} (hab : a < b) {Q : Polynomial ℝ}
    (hQ : Q ≠ 0) : ∃ s ∈ Set.Ioo a b, Q.eval s ≠ 0 := by
  by_contra h
  push Not at h
  refine hQ (Polynomial.eq_zero_of_infinite_isRoot Q ?_)
  exact (Set.Ioo_infinite hab).mono fun s hs ↦ h s hs

private lemma setIntegral_Ioo_pos_of_continuous_nonneg_ne_zero {a b : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hf : Continuous f) (hnonneg : ∀ s, 0 ≤ f s) (hx : x ∈ Set.Ioo a b) (hfx : f x ≠ 0) :
    0 < ∫ s in Set.Ioo a b, f s := by
  have hint : IntegrableOn f (Set.Ioo a b) :=
    hf.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [integral_pos_iff_support_of_nonneg hnonneg hint,
    Measure.restrict_apply hf.isOpen_support.measurableSet]
  exact (hf.isOpen_support.inter isOpen_Ioo).measure_pos volume ⟨x, hfx, hx⟩

private lemma memLp_two_Ioo_of_continuous (a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Set.Ioo a b)) := by
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioo a b)) := hf.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  exact (hf.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma coeFn_sum_smul_Lp {μ : Measure ℝ} {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (v : ι → Lp ℝ 2 μ) (f : ι → ℝ → ℝ) (hf : ∀ i, ⇑(v i) =ᵐ[μ] f i) :
    ⇑(∑ i ∈ S, c i • v i) =ᵐ[μ] fun s ↦ ∑ i ∈ S, c i * f i s := by
  have h1 := Lp.coeFn_finsetSum S fun i ↦ c i • v i
  have h2 : ∀ i ∈ S, ⇑(c i • v i) =ᵐ[μ] fun s ↦ c i * f i s := fun i _ ↦ by
    filter_upwards [Lp.coeFn_smul (c i) (v i), hf i] with s hsm hfi
    rw [hsm, Pi.smul_apply, hfi, smul_eq_mul]
  filter_upwards [h1, eventuallyEq_sum h2] with s hs1 hs2
  simpa using hs1.trans hs2

/-! ### 1. Centered exponential envelope, weight, and generators -/

/-- Centered exponential envelope $e^{(a,b)}(s) = \exp(s - (a + b) / 2)$ on $\mathbb{R}$. -/
def polyExpEnvelope (a b s : ℝ) : ℝ := Real.exp (s - (a + b) / 2)

theorem polyExpEnvelope_def (a b : ℝ) :
    polyExpEnvelope a b = fun s ↦ Real.exp (s - (a + b) / 2) := by rfl

@[simp, grind =] theorem polyExpEnvelope_apply (a b s : ℝ) :
    polyExpEnvelope a b s = Real.exp (s - (a + b) / 2) := by rfl

/-- Centered exponential weight $w^{(a,b)}(s) = \exp(2 s - (a + b))$ on $\mathbb{R}$. -/
def polyExpWeight (a b s : ℝ) : ℝ := Real.exp (2 * s - (a + b))

theorem polyExpWeight_def (a b : ℝ) :
    polyExpWeight a b = fun s ↦ Real.exp (2 * s - (a + b)) := by rfl

@[simp, grind =] theorem polyExpWeight_apply (a b s : ℝ) :
    polyExpWeight a b s = Real.exp (2 * s - (a + b)) := by rfl

/-- The $n$-th polynomial-exponential generator $\phi_n^{(a,b)}(s) = s^n e^{(a,b)}(s)$. -/
def polyExpGenerator (a b : ℝ) (n : ℕ) (s : ℝ) : ℝ := s ^ n * polyExpEnvelope a b s

theorem polyExpGenerator_def (a b : ℝ) (n : ℕ) :
    polyExpGenerator a b n = fun s ↦ s ^ n * polyExpEnvelope a b s := by rfl

@[simp, grind =] theorem polyExpGenerator_apply (a b : ℝ) (n : ℕ) (s : ℝ) :
    polyExpGenerator a b n s = s ^ n * polyExpEnvelope a b s := by rfl

/-- The centered exponential envelope $e^{(a,b)}(s)$ is strictly positive everywhere. -/
theorem polyExpEnvelope_pos (a b s : ℝ) : 0 < polyExpEnvelope a b s := Real.exp_pos _

/-- The centered exponential envelope $e^{(a,b)}(s)$ never vanishes. -/
theorem polyExpEnvelope_ne_zero (a b s : ℝ) : polyExpEnvelope a b s ≠ 0 :=
  (polyExpEnvelope_pos a b s).ne'

/-- The exponential weight $w^{(a,b)}(s)$ is strictly positive everywhere. -/
theorem polyExpWeight_pos (a b s : ℝ) : 0 < polyExpWeight a b s := Real.exp_pos _

/-- The exponential weight $w^{(a,b)}(s)$ is nonnegative everywhere. -/
theorem polyExpWeight_nonneg (a b s : ℝ) : 0 ≤ polyExpWeight a b s :=
  (polyExpWeight_pos a b s).le

/-- Squaring the centered exponential envelope gives $(e^{(a,b)}(s))^2 = w^{(a,b)}(s)$. -/
theorem polyExpEnvelope_sq (a b s : ℝ) :
    (polyExpEnvelope a b s) ^ 2 = polyExpWeight a b s := by
  rw [polyExpEnvelope_apply, polyExpWeight_apply, sq, ← Real.exp_add]; congr 1; ring

/-- The square root of the exponential weight satisfies $\sqrt{w^{(a,b)}(s)} = e^{(a,b)}(s)$. -/
theorem sqrt_polyExpWeight (a b s : ℝ) :
    Real.sqrt (polyExpWeight a b s) = polyExpEnvelope a b s := by
  rw [← polyExpEnvelope_sq, Real.sqrt_sq (polyExpEnvelope_pos a b s).le]

/-- Smoothness ($C^\infty$) of `polyExpEnvelope a b` on $\mathbb{R}$. -/
theorem contDiff_polyExpEnvelope (a b : ℝ) : ContDiff ℝ ⊤ (polyExpEnvelope a b) := by
  rw [polyExpEnvelope_def]; exact (contDiff_id.sub contDiff_const).exp

/-- Continuity of `polyExpEnvelope a b` on $\mathbb{R}$. -/
theorem continuous_polyExpEnvelope (a b : ℝ) : Continuous (polyExpEnvelope a b) :=
  (contDiff_polyExpEnvelope a b).continuous

/-- Smoothness ($C^\infty$) of `polyExpWeight a b` on $\mathbb{R}$. -/
theorem contDiff_polyExpWeight (a b : ℝ) : ContDiff ℝ ⊤ (polyExpWeight a b) := by
  rw [polyExpWeight_def]; exact ((contDiff_const.mul contDiff_id).sub contDiff_const).exp

/-- Continuity of `polyExpWeight a b` on $\mathbb{R}$. -/
theorem continuous_polyExpWeight (a b : ℝ) : Continuous (polyExpWeight a b) :=
  (contDiff_polyExpWeight a b).continuous

/-- Smoothness ($C^\infty$) of `polyExpGenerator a b n` on $\mathbb{R}$. -/
theorem contDiff_polyExpGenerator (a b : ℝ) (n : ℕ) : ContDiff ℝ ⊤ (polyExpGenerator a b n) := by
  rw [polyExpGenerator_def]; exact (contDiff_id.pow n).mul (contDiff_polyExpEnvelope a b)

/-- Continuity of `polyExpGenerator a b n` on $\mathbb{R}$. -/
theorem continuous_polyExpGenerator (a b : ℝ) (n : ℕ) : Continuous (polyExpGenerator a b n) :=
  (contDiff_polyExpGenerator a b n).continuous

private lemma hasDerivAt_polyExpEnvelope (a b s : ℝ) :
    HasDerivAt (polyExpEnvelope a b) (polyExpEnvelope a b s) s := by
  rw [polyExpEnvelope_def]
  simpa [polyExpEnvelope_apply] using ((hasDerivAt_id s).sub_const ((a + b) / 2)).exp

/-- The centered exponential envelope is equal to its own first derivative:
$(e^{(a,b)})'(s) = e^{(a,b)}(s)$. -/
theorem deriv_polyExpEnvelope (a b s : ℝ) :
    deriv (polyExpEnvelope a b) s = polyExpEnvelope a b s :=
  (hasDerivAt_polyExpEnvelope a b s).deriv

/-- Every iterated derivative of `polyExpEnvelope a b` equals `polyExpEnvelope a b`:
$\frac{\mathrm{d}^k}{\mathrm{d}s^k} e^{(a,b)}(s) = e^{(a,b)}(s)$. -/
theorem iteratedDeriv_polyExpEnvelope (a b : ℝ) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (polyExpEnvelope a b) s = polyExpEnvelope a b s := by
  have hfn : iteratedDeriv k (polyExpEnvelope a b) = polyExpEnvelope a b := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext (deriv_polyExpEnvelope a b)
  exact congrFun hfn s

/-- The exponential weight $w^{(a,b)}$ satisfies the constant-coefficient Pearson differential
equation $(1 \cdot w^{(a,b)})' = 2 w^{(a,b)}$ on every subset $S \subseteq \mathbb{R}$. -/
theorem satisfiesPearsonEquation_polyExpWeight (a b : ℝ) (S : Set ℝ) :
    Polynomial.SatisfiesPearsonEquation S (polyExpWeight a b) (fun _ ↦ 1) (fun _ ↦ 2) := by
  rw [Polynomial.satisfiesPearsonEquation_iff]
  intro s _
  have h : (fun y ↦ (1 : ℝ) * polyExpWeight a b y) = fun y ↦ Real.exp (2 * y - (a + b)) := by
    ext y; simp
  rw [h]
  have hd : HasDerivAt (fun y : ℝ ↦ 2 * y - (a + b)) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).sub_const (a + b)
  exact hd.exp.congr_deriv (by simp [mul_comm])

/-! ### 2. Monic orthogonal polynomials and squared norms on `(a, b)` -/

/-- The $n$-th monic orthogonal polynomial $p_n^{(a,b)} \in \mathbb{R}[X]$ on $(a, b)$ with respect
to $w^{(a,b)}$, constructed via Gram--Schmidt orthogonalization of $\{X^n\}_{n \ge 0}$. -/
def polyExpMonicPoly (a b : ℝ) (n : ℕ) : Polynomial ℝ :=
  Polynomial.gramSchmidtMonicPoly (Set.Ioo a b) (polyExpWeight a b) n

theorem polyExpMonicPoly_def (a b : ℝ) (n : ℕ) :
    polyExpMonicPoly a b n =
      Polynomial.gramSchmidtMonicPoly (Set.Ioo a b) (polyExpWeight a b) n := by rfl

/-- The $n$-th weighted squared norm
$h_n^{(a,b)} = \int_{(a,b)} (p_n^{(a,b)}(s))^2 w^{(a,b)}(s)\,\mathrm{d}s$. -/
def polyExpNormSq (a b : ℝ) (n : ℕ) : ℝ :=
  Polynomial.gramSchmidtNormSq (Set.Ioo a b) (polyExpWeight a b) n

theorem polyExpNormSq_def (a b : ℝ) (n : ℕ) :
    polyExpNormSq a b n =
      Polynomial.gramSchmidtNormSq (Set.Ioo a b) (polyExpWeight a b) n := by rfl

/-- Every polynomial `polyExpMonicPoly a b n` is monic. -/
theorem monic_polyExpMonicPoly (a b : ℝ) (n : ℕ) : (polyExpMonicPoly a b n).Monic :=
  Polynomial.gramSchmidtMonicPoly_monic (Set.Ioo a b) (polyExpWeight a b) n

/-- Every polynomial `polyExpMonicPoly a b n` has `natDegree` equal to `n`. -/
@[simp, grind =] theorem natDegree_polyExpMonicPoly (a b : ℝ) (n : ℕ) :
    (polyExpMonicPoly a b n).natDegree = n :=
  Polynomial.gramSchmidtMonicPoly_natDegree (Set.Ioo a b) (polyExpWeight a b) n

/-- Every polynomial `polyExpMonicPoly a b n` has exact degree `(n : WithBot ℕ)`. -/
@[simp, grind =] theorem degree_polyExpMonicPoly (a b : ℝ) (n : ℕ) :
    (polyExpMonicPoly a b n).degree = (n : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (monic_polyExpMonicPoly a b n).ne_zero,
    natDegree_polyExpMonicPoly]

/-- The ground monic polynomial is $p_0^{(a,b)} = 1$. -/
@[simp, grind =] theorem polyExpMonicPoly_zero (a b : ℝ) : polyExpMonicPoly a b 0 = 1 :=
  Polynomial.gramSchmidtMonicPoly_zero (Set.Ioo a b) (polyExpWeight a b)

/-- Because $p_1^{(a,b)}$ is monic of degree $1$, its formal derivative is identically $1$. -/
@[simp, grind =] theorem polyExpMonicPoly_one_derivative (a b : ℝ) :
    (polyExpMonicPoly a b 1).derivative = 1 := by
  have hdeg : (polyExpMonicPoly a b 1).derivative.natDegree = 0 := by
    have hle := Polynomial.natDegree_derivative_le (polyExpMonicPoly a b 1)
    rw [natDegree_polyExpMonicPoly] at hle; omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.coeff_derivative, zero_add,
    show (polyExpMonicPoly a b 1).coeff 1 = 1 by
      have hm := (monic_polyExpMonicPoly a b 1).coeff_natDegree
      rwa [natDegree_polyExpMonicPoly] at hm]
  simp

private lemma integral_Ioo_eval_sq_mul_polyExpWeight_pos {a b : ℝ} (hab : a < b)
    {Q : Polynomial ℝ} (hQ : Q ≠ 0) :
    0 < ∫ s in Set.Ioo a b, (Q.eval s) ^ 2 * polyExpWeight a b s := by
  obtain ⟨s₀, hs₀, hQs₀⟩ := exists_mem_Ioo_eval_ne_zero hab hQ
  refine setIntegral_Ioo_pos_of_continuous_nonneg_ne_zero
    ((Q.continuous.pow 2).mul (continuous_polyExpWeight a b))
    (fun s ↦ mul_nonneg (sq_nonneg _) (polyExpWeight_nonneg a b s)) hs₀ ?_
  exact mul_ne_zero (pow_ne_zero 2 hQs₀) (polyExpWeight_pos a b s₀).ne'

/-- For $a < b$, `(polyExpMonicPoly a b, polyExpNormSq a b)` forms the unique monic orthogonal
polynomial system on $(a, b)$ with respect to `polyExpWeight a b`. -/
theorem isMonicOrthogonalOn_polyExpMonicPoly {a b : ℝ} (hab : a < b) :
    Polynomial.IsMonicOrthogonalOn (Set.Ioo a b) (polyExpWeight a b)
      (polyExpMonicPoly a b) (polyExpNormSq a b) := by
  refine Polynomial.isMonicOrthogonalOn_gramSchmidt (Set.Ioo a b) (polyExpWeight a b) ?_ ?_
  · intro k
    exact ((continuous_pow k).mul
      (continuous_polyExpWeight a b)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  · intro Q hQ
    exact integral_Ioo_eval_sq_mul_polyExpWeight_pos hab hQ

/-- For $a < b$, every squared weighted norm $h_n^{(a,b)}$ is strictly positive. -/
theorem polyExpNormSq_pos {a b : ℝ} (hab : a < b) (n : ℕ) :
    0 < polyExpNormSq a b n :=
  (isMonicOrthogonalOn_polyExpMonicPoly hab).normSq_pos n

/-- Closed-form ground-mode squared norm for $a < b$:
$h_0^{(a,b)} = (e^{b - a} - e^{a - b}) / 2$. -/
theorem polyExpNormSq_zero {a b : ℝ} (hab : a < b) :
    polyExpNormSq a b 0 = (Real.exp (b - a) - Real.exp (a - b)) / 2 := by
  rw [polyExpNormSq_def, Polynomial.gramSchmidtNormSq_eq, Polynomial.gramSchmidtMonicPoly_zero]
  simp only [Polynomial.eval_one, one_pow, one_mul, polyExpWeight_apply]
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hab.le]
  let F : ℝ → ℝ := fun s ↦ Real.exp (2 * s - (a + b)) / 2
  have hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt F (Real.exp (2 * s - (a + b))) s := by
    intro s _
    have hd : HasDerivAt (fun y : ℝ ↦ 2 * y - (a + b)) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).sub_const (a + b)
    exact (hd.exp.div_const 2).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun s ↦ Real.exp (2 * s - (a + b))) volume a b :=
    (continuous_polyExpWeight a b).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hb : 2 * b - (a + b) = b - a := by ring
  have ha : 2 * a - (a + b) = a - b := by ring
  rw [hb, ha]
  ring

/-! ### 3. Orthogonal and normalized polynomial-exponential modes and `Lp` wrappers -/

/-- The $n$-th unnormalized orthogonal polynomial-exponential function
$g_n^{(a,b)}(s) = p_n^{(a,b)}(s) e^{(a,b)}(s)$. -/
def polyExpOrthogonalFun (a b : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (polyExpMonicPoly a b n).eval s * polyExpEnvelope a b s

theorem polyExpOrthogonalFun_def (a b : ℝ) (n : ℕ) :
    polyExpOrthogonalFun a b n =
      fun s ↦ (polyExpMonicPoly a b n).eval s * polyExpEnvelope a b s := by rfl

@[simp, grind =] theorem polyExpOrthogonalFun_apply (a b : ℝ) (n : ℕ) (s : ℝ) :
    polyExpOrthogonalFun a b n s =
      (polyExpMonicPoly a b n).eval s * polyExpEnvelope a b s := by rfl

/-- The $n$-th normalized polynomial-exponential basis function
$\Psi_n^{(a,b)}(s) = (h_n^{(a,b)})^{-1/2} p_n^{(a,b)}(s) e^{(a,b)}(s)$. -/
def polyExpBasisFun (a b : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (Real.sqrt (polyExpNormSq a b n))⁻¹ * polyExpOrthogonalFun a b n s

theorem polyExpBasisFun_def (a b : ℝ) (n : ℕ) :
    polyExpBasisFun a b n =
      fun s ↦ (Real.sqrt (polyExpNormSq a b n))⁻¹ * polyExpOrthogonalFun a b n s := by rfl

@[simp, grind =] theorem polyExpBasisFun_apply (a b : ℝ) (n : ℕ) (s : ℝ) :
    polyExpBasisFun a b n s =
      (Real.sqrt (polyExpNormSq a b n))⁻¹ * polyExpOrthogonalFun a b n s := by rfl

/-- Smoothness ($C^\infty$) of `polyExpOrthogonalFun a b n` on $\mathbb{R}$. -/
theorem contDiff_polyExpOrthogonalFun (a b : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (polyExpOrthogonalFun a b n) := by
  have hp : ContDiff ℝ ⊤ (fun s : ℝ ↦ (polyExpMonicPoly a b n).eval s) := by
    simpa using (polyExpMonicPoly a b n).contDiff_aeval (𝕜 := ℝ) ⊤
  rw [polyExpOrthogonalFun_def]
  exact hp.mul (contDiff_polyExpEnvelope a b)

/-- Continuity of `polyExpOrthogonalFun a b n` on $\mathbb{R}$. -/
theorem continuous_polyExpOrthogonalFun (a b : ℝ) (n : ℕ) :
    Continuous (polyExpOrthogonalFun a b n) :=
  (contDiff_polyExpOrthogonalFun a b n).continuous

/-- Smoothness ($C^\infty$) of `polyExpBasisFun a b n` on $\mathbb{R}$. -/
theorem contDiff_polyExpBasisFun (a b : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (polyExpBasisFun a b n) := by
  rw [polyExpBasisFun_def]
  exact contDiff_const.mul (contDiff_polyExpOrthogonalFun a b n)

/-- Continuity of `polyExpBasisFun a b n` on $\mathbb{R}$. -/
theorem continuous_polyExpBasisFun (a b : ℝ) (n : ℕ) :
    Continuous (polyExpBasisFun a b n) :=
  (contDiff_polyExpBasisFun a b n).continuous

/-- Every generator `polyExpGenerator a b n` belongs to $L^2((a, b))$. -/
theorem memLp_polyExpGenerator (a b : ℝ) (n : ℕ) :
    MemLp (polyExpGenerator a b n) 2 (volume.restrict (Set.Ioo a b)) :=
  memLp_two_Ioo_of_continuous a b (continuous_polyExpGenerator a b n)

/-- Every orthogonal function `polyExpOrthogonalFun a b n` belongs to $L^2((a, b))$. -/
theorem memLp_polyExpOrthogonalFun (a b : ℝ) (n : ℕ) :
    MemLp (polyExpOrthogonalFun a b n) 2 (volume.restrict (Set.Ioo a b)) :=
  memLp_two_Ioo_of_continuous a b (continuous_polyExpOrthogonalFun a b n)

/-- Every normalized basis function `polyExpBasisFun a b n` belongs to $L^2((a, b))$. -/
theorem memLp_polyExpBasisFun (a b : ℝ) (n : ℕ) :
    MemLp (polyExpBasisFun a b n) 2 (volume.restrict (Set.Ioo a b)) :=
  memLp_two_Ioo_of_continuous a b (continuous_polyExpBasisFun a b n)

/-- The $n$-th generator $\phi_n^{(a,b)}$ as a vector in
`Lp ℝ 2 (volume.restrict (Set.Ioo a b))`. -/
def polyExpGeneratorLp (a b : ℝ) (n : ℕ) : Lp ℝ 2 (volume.restrict (Set.Ioo a b)) :=
  (memLp_polyExpGenerator a b n).toLp (polyExpGenerator a b n)

theorem polyExpGeneratorLp_def (a b : ℝ) (n : ℕ) :
    polyExpGeneratorLp a b n =
      (memLp_polyExpGenerator a b n).toLp (polyExpGenerator a b n) := by rfl

/-- Almost-everywhere representative of `polyExpGeneratorLp a b n` on $(a, b)$. -/
theorem coeFn_polyExpGeneratorLp (a b : ℝ) (n : ℕ) :
    ⇑(polyExpGeneratorLp a b n) =ᵐ[volume.restrict (Set.Ioo a b)] polyExpGenerator a b n :=
  MemLp.coeFn_toLp _

/-- The $n$-th orthogonal function $g_n^{(a,b)}$ as a vector in
`Lp ℝ 2 (volume.restrict (Set.Ioo a b))`. -/
def polyExpOrthogonalLp (a b : ℝ) (n : ℕ) : Lp ℝ 2 (volume.restrict (Set.Ioo a b)) :=
  (memLp_polyExpOrthogonalFun a b n).toLp (polyExpOrthogonalFun a b n)

theorem polyExpOrthogonalLp_def (a b : ℝ) (n : ℕ) :
    polyExpOrthogonalLp a b n =
      (memLp_polyExpOrthogonalFun a b n).toLp (polyExpOrthogonalFun a b n) := by rfl

/-- Almost-everywhere representative of `polyExpOrthogonalLp a b n` on $(a, b)$. -/
theorem coeFn_polyExpOrthogonalLp (a b : ℝ) (n : ℕ) :
    ⇑(polyExpOrthogonalLp a b n) =ᵐ[volume.restrict (Set.Ioo a b)] polyExpOrthogonalFun a b n :=
  MemLp.coeFn_toLp _

/-- The $n$-th normalized basis function $\Psi_n^{(a,b)}$ as a vector in
`Lp ℝ 2 (volume.restrict (Set.Ioo a b))`. -/
def polyExpBasisLp (a b : ℝ) (n : ℕ) : Lp ℝ 2 (volume.restrict (Set.Ioo a b)) :=
  (memLp_polyExpBasisFun a b n).toLp (polyExpBasisFun a b n)

theorem polyExpBasisLp_def (a b : ℝ) (n : ℕ) :
    polyExpBasisLp a b n = (memLp_polyExpBasisFun a b n).toLp (polyExpBasisFun a b n) := by rfl

/-- Almost-everywhere representative of `polyExpBasisLp a b n` on $(a, b)$. -/
theorem coeFn_polyExpBasisLp (a b : ℝ) (n : ℕ) :
    ⇑(polyExpBasisLp a b n) =ᵐ[volume.restrict (Set.Ioo a b)] polyExpBasisFun a b n :=
  MemLp.coeFn_toLp _

/-- For $a < b$, the normalized polynomial-exponential modes are orthonormal on $(a, b)$:
$\int_{(a,b)} \Psi_m^{(a,b)}(s) \Psi_n^{(a,b)}(s)\,\mathrm{d}s = \delta_{m,n}$. -/
theorem integral_Ioo_polyExpBasisFun_mul {a b : ℝ} (hab : a < b) (m n : ℕ) :
    ∫ s in Set.Ioo a b, polyExpBasisFun a b m s * polyExpBasisFun a b n s =
      if m = n then 1 else 0 := by
  have hO := isMonicOrthogonalOn_polyExpMonicPoly hab
  have hpt : (fun s ↦ polyExpBasisFun a b m s * polyExpBasisFun a b n s) =
      fun s ↦ ((Real.sqrt (polyExpNormSq a b m))⁻¹ * (Real.sqrt (polyExpNormSq a b n))⁻¹) *
        ((polyExpMonicPoly a b m).eval s * (polyExpMonicPoly a b n).eval s *
          polyExpWeight a b s) := by
    ext s
    rw [polyExpBasisFun_apply, polyExpBasisFun_apply, polyExpOrthogonalFun_apply,
      polyExpOrthogonalFun_apply, ← polyExpEnvelope_sq]
    ring
  rw [hpt, integral_const_mul, hO.ortho m n]
  by_cases hmn : m = n
  · subst hmn
    have hpos : 0 < polyExpNormSq a b m := polyExpNormSq_pos hab m
    rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_inv, Real.mul_self_sqrt hpos.le,
      inv_mul_cancel₀ hpos.ne']
  · simp [hmn]

/-! ### 4. Exact Gram--Schmidt bridge in `Lp ℝ 2 (volume.restrict (Set.Ioo a b))` -/

private lemma inner_polyExpOrthogonalLp_polyExpGeneratorLp (a b : ℝ) (j n : ℕ) :
    inner ℝ (polyExpOrthogonalLp a b j) (polyExpGeneratorLp a b n) =
      ∫ s in Set.Ioo a b, s ^ n * (polyExpMonicPoly a b j).eval s * polyExpWeight a b s := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_polyExpOrthogonalLp a b j, coeFn_polyExpGeneratorLp a b n] with s hsj hsn
  rw [hsj, hsn, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
  simp only [polyExpGenerator_apply, polyExpOrthogonalFun_apply, ← polyExpEnvelope_sq]
  ring

private lemma norm_sq_polyExpOrthogonalLp (a b : ℝ) (j : ℕ) :
    ‖polyExpOrthogonalLp a b j‖ ^ 2 = polyExpNormSq a b j := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, polyExpNormSq_def,
    Polynomial.gramSchmidtNormSq_eq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_polyExpOrthogonalLp a b j] with s hs
  rw [hs, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
  simp only [polyExpOrthogonalFun_apply, ← polyExpMonicPoly_def, ← polyExpEnvelope_sq]
  ring

/-- Exact mode-by-mode equality between `polyExpOrthogonalLp a b n` and the Hilbert-space
Gram--Schmidt orthogonalization of `polyExpGeneratorLp a b` in
`Lp ℝ 2 (volume.restrict (Set.Ioo a b))`. -/
theorem polyExpOrthogonalLp_eq_gramSchmidt (a b : ℝ) (n : ℕ) :
    polyExpOrthogonalLp a b n = InnerProductSpace.gramSchmidt ℝ (polyExpGeneratorLp a b) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hgs : InnerProductSpace.gramSchmidt ℝ (polyExpGeneratorLp a b) n =
        polyExpGeneratorLp a b n - ∑ j ∈ Finset.range n,
          (inner ℝ (polyExpOrthogonalLp a b j) (polyExpGeneratorLp a b n) /
            ‖polyExpOrthogonalLp a b j‖ ^ 2) • polyExpOrthogonalLp a b j := by
      have hsub : InnerProductSpace.gramSchmidt ℝ (polyExpGeneratorLp a b) n =
          polyExpGeneratorLp a b n - ∑ j ∈ Finset.Iio n,
            (inner ℝ (InnerProductSpace.gramSchmidt ℝ (polyExpGeneratorLp a b) j)
              (polyExpGeneratorLp a b n) /
              (‖InnerProductSpace.gramSchmidt ℝ (polyExpGeneratorLp a b) j‖ : ℝ) ^ 2) •
            InnerProductSpace.gramSchmidt ℝ (polyExpGeneratorLp a b) j :=
        eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℝ (polyExpGeneratorLp a b) n).symm
      rw [hsub, Nat.Iio_eq_range]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← ih j (Finset.mem_range.mp hj)]
    rw [hgs]
    refine Lp.ext ?_
    let c : ℕ → ℝ := fun j ↦
      inner ℝ (polyExpOrthogonalLp a b j) (polyExpGeneratorLp a b n) /
        ‖polyExpOrthogonalLp a b j‖ ^ 2
    have hsum_ae := coeFn_sum_smul_Lp (Finset.range n) c (polyExpOrthogonalLp a b)
      (polyExpOrthogonalFun a b) (coeFn_polyExpOrthogonalLp a b)
    filter_upwards [coeFn_polyExpOrthogonalLp a b n,
      Lp.coeFn_sub (polyExpGeneratorLp a b n)
        (∑ j ∈ Finset.range n, c j • polyExpOrthogonalLp a b j),
      coeFn_polyExpGeneratorLp a b n, hsum_ae] with s hln hsub hgen hsum
    rw [hln, hsub, Pi.sub_apply, hgen, hsum]
    rw [polyExpOrthogonalFun_apply, polyExpMonicPoly_def, Polynomial.gramSchmidtMonicPoly_eq]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      ← polyExpMonicPoly_def, sub_mul, Finset.sum_mul, polyExpGenerator_apply,
      polyExpOrthogonalFun_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [c, inner_polyExpOrthogonalLp_polyExpGeneratorLp, norm_sq_polyExpOrthogonalLp,
      polyExpNormSq_def, Polynomial.gramSchmidtNormSq_eq, polyExpMonicPoly_def]
    ring

/-- Exact mode-by-mode equality between `polyExpBasisLp a b n` and the normalized Hilbert-space
Gram--Schmidt sequence `InnerProductSpace.gramSchmidtNormed ℝ (polyExpGeneratorLp a b) n`. -/
theorem polyExpBasisLp_eq_gramSchmidtNormed (a b : ℝ) (n : ℕ) :
    polyExpBasisLp a b n = InnerProductSpace.gramSchmidtNormed ℝ (polyExpGeneratorLp a b) n := by
  have hnorm : ‖InnerProductSpace.gramSchmidt ℝ (polyExpGeneratorLp a b) n‖ =
      Real.sqrt (polyExpNormSq a b n) := by
    rw [← polyExpOrthogonalLp_eq_gramSchmidt, ← norm_sq_polyExpOrthogonalLp,
      Real.sqrt_sq (norm_nonneg _)]
  rw [InnerProductSpace.gramSchmidtNormed, RCLike.ofReal_real_eq_id, id_eq, hnorm,
    ← polyExpOrthogonalLp_eq_gramSchmidt]
  refine Lp.ext ?_
  filter_upwards [coeFn_polyExpBasisLp a b n,
    Lp.coeFn_smul (Real.sqrt (polyExpNormSq a b n))⁻¹ (polyExpOrthogonalLp a b n),
    coeFn_polyExpOrthogonalLp a b n] with s hb hsmul ho
  rw [hb, hsmul, Pi.smul_apply, ho, smul_eq_mul, polyExpBasisFun_apply]

/-- For $a < b$, the polynomial-exponential generator sequence $\{\phi_n^{(a,b)}\}_{n \ge 0}$ is
linearly independent over $\mathbb{R}$ in `Lp ℝ 2 (volume.restrict (Set.Ioo a b))`. -/
theorem linearIndependent_polyExpGeneratorLp {a b : ℝ} (hab : a < b) :
    LinearIndependent ℝ (polyExpGeneratorLp a b) := by
  rw [linearIndependent_iff']
  intro S g hsum k hk
  let Q : Polynomial ℝ := ∑ i ∈ S, Polynomial.C (g i) * Polynomial.X ^ i
  have hQ_ae : ⇑(∑ i ∈ S, g i • polyExpGeneratorLp a b i)
      =ᵐ[volume.restrict (Set.Ioo a b)] fun s ↦ Q.eval s * polyExpEnvelope a b s := by
    filter_upwards [coeFn_sum_smul_Lp S g (polyExpGeneratorLp a b) (polyExpGenerator a b)
      (coeFn_polyExpGeneratorLp a b)] with s hs
    rw [hs]
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, polyExpGenerator_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hzero_ae : (fun s ↦ Q.eval s * polyExpEnvelope a b s)
      =ᵐ[volume.restrict (Set.Ioo a b)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hQ_ae.symm, hsum ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo a b))]
      with s hs1 hs0
    exact hs1.trans hs0
  have hint0 : ∫ s in Set.Ioo a b, (Q.eval s) ^ 2 * polyExpWeight a b s = 0 := by
    have hsq_ae : (fun s ↦ (Q.eval s) ^ 2 * polyExpWeight a b s)
        =ᵐ[volume.restrict (Set.Ioo a b)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hzero_ae] with s hs
      have hrew : (Q.eval s) ^ 2 * polyExpWeight a b s =
          (Q.eval s * polyExpEnvelope a b s) ^ 2 := by
        rw [mul_pow, polyExpEnvelope_sq]
      rw [hrew, hs, zero_pow two_ne_zero]
    rw [integral_congr_ae hsq_ae, integral_const, smul_zero]
  have hQ0 : Q = 0 := by
    by_contra hQne
    exact (integral_Ioo_eval_sq_mul_polyExpWeight_pos hab hQne).ne' hint0
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff k) hQ0
  simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hk]
    using hcoeff

/-! ### 5. Complete `HilbertBasis` of `Lp ℝ 2 (volume.restrict (Set.Ioo a b))` -/

private lemma integrable_exp_mul_abs_polyExpWeight (a b r : ℝ) :
    Integrable (fun s : ℝ ↦ Real.exp (r * |s|))
      ((volume.restrict (Set.Ioo a b)).withDensity
        fun s ↦ ENNReal.ofReal (polyExpWeight a b s)) := by
  rw [integrable_withDensity_iff_integrable_smul'
    (continuous_polyExpWeight a b).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hw : Integrable (polyExpWeight a b) (volume.restrict (Set.Ioo a b)) :=
    (continuous_polyExpWeight a b).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hbdd : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), |s| ≤ max |a| |b| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [hs.1, neg_abs_le a, le_max_left |a| |b|]
    · linarith [hs.2, le_abs_self b, le_max_right |a| |b|]
  have hexp := hw.exp_abs_smul_of_ae_abs_le (𝕜 := ℝ) r (max |a| |b|) hbdd
  refine hexp.congr (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (polyExpWeight_nonneg a b s), smul_eq_mul, smul_eq_mul,
    RCLike.ofReal_real_eq_id, id_eq, mul_comm]

private lemma exp_moment_polyExpWeight (a b : ℝ) :
    ∃ r : ℝ, 0 < r ∧ Integrable (fun s : ℝ ↦ Real.exp (r * |s|))
      ((volume.restrict (Set.Ioo a b)).withDensity
        fun s ↦ ENNReal.ofReal (polyExpWeight a b s)) :=
  ⟨1, one_pos, integrable_exp_mul_abs_polyExpWeight a b 1⟩

private lemma memLp_bareNormalized_polyExpMonicPoly (a b : ℝ) (n : ℕ) :
    MemLp (fun s : ℝ ↦ (algebraMap ℝ ℝ)
        ((polyExpMonicPoly a b n).eval s / Real.sqrt (polyExpNormSq a b n))) 2
      ((volume.restrict (Set.Ioo a b)).withDensity
        fun s ↦ ENNReal.ofReal (polyExpWeight a b s)) :=
  TauCeti.memLp_two_bareNormalized (𝕜 := ℝ) (exp_moment_polyExpWeight a b)
    (polyExpMonicPoly a b) (polyExpNormSq a b) n

/-- For $a < b$, the normalized polynomial-exponential modes $\{\Psi_n^{(a,b)}\}_{n \in \mathbb{N}}$
form a complete orthonormal `HilbertBasis` of `Lp ℝ 2 (volume.restrict (Set.Ioo a b))`. -/
def polyExpHilbertBasis {a b : ℝ} (hab : a < b) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo a b))) :=
  TauCeti.hilbertBasisOfOrthogonalSystem (𝕜 := ℝ)
    (fun n s ↦ (polyExpMonicPoly a b n).eval s) (polyExpWeight a b) (polyExpNormSq a b)
    (Filter.Eventually.of_forall (polyExpWeight_pos a b))
    (continuous_polyExpWeight a b).measurable.aemeasurable (polyExpNormSq_pos hab)
    (isMonicOrthogonalOn_polyExpMonicPoly hab).ortho (memLp_bareNormalized_polyExpMonicPoly a b)
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℝ)
      (polyExpMonicPoly a b) (polyExpWeight a b) (polyExpNormSq a b)
      (degree_polyExpMonicPoly a b) (polyExpNormSq_pos hab) (exp_moment_polyExpWeight a b)
      (memLp_bareNormalized_polyExpMonicPoly a b))

/-- Almost-everywhere representative of the $n$-th `polyExpHilbertBasis` vector on $(a, b)$. -/
theorem coeFn_polyExpHilbertBasis {a b : ℝ} (hab : a < b) (n : ℕ) :
    ⇑(polyExpHilbertBasis hab n) =ᵐ[volume.restrict (Set.Ioo a b)] polyExpBasisFun a b n := by
  rw [polyExpHilbertBasis]
  filter_upwards [TauCeti.coeFn_hilbertBasisOfOrthogonalSystem (𝕜 := ℝ) _ _ _ _ _ _ _ _ _ n]
    with s hs
  rw [hs, Algebra.algebraMap_self, RingHom.id_apply, sqrt_polyExpWeight, polyExpBasisFun_apply,
    polyExpOrthogonalFun_apply]
  ring

/-- The $n$-th vector of `polyExpHilbertBasis hab` equals `polyExpBasisLp a b n`. -/
@[simp, grind =]
theorem polyExpHilbertBasis_apply {a b : ℝ} (hab : a < b) (n : ℕ) :
    polyExpHilbertBasis hab n = polyExpBasisLp a b n :=
  Lp.ext ((coeFn_polyExpHilbertBasis hab n).trans (coeFn_polyExpBasisLp a b n).symm)

/-- Characterization of `polyExpHilbertBasis` as a family of `Lp` vectors. -/
theorem polyExpHilbertBasis_def {a b : ℝ} (hab : a < b) :
    ⇑(polyExpHilbertBasis hab) = polyExpBasisLp a b :=
  funext (polyExpHilbertBasis_apply hab)

/-- For $a < b$, the $\mathbb{R}$-linear span of the polynomial-exponential generators
$\{\phi_n^{(a,b)}\}_{n \in \mathbb{N}}$ is norm-dense in
`Lp ℝ 2 (volume.restrict (Set.Ioo a b))`. -/
theorem dense_span_polyExpGeneratorLp {a b : ℝ} (hab : a < b) :
    Dense (Submodule.span ℝ (Set.range (polyExpGeneratorLp a b)) :
      Set (Lp ℝ 2 (volume.restrict (Set.Ioo a b)))) := by
  have hbasis_eq : (polyExpHilbertBasis hab : ℕ → Lp ℝ 2 (volume.restrict (Set.Ioo a b))) =
      InnerProductSpace.gramSchmidtNormed ℝ (polyExpGeneratorLp a b) := by
    ext n
    rw [polyExpHilbertBasis_apply, polyExpBasisLp_eq_gramSchmidtNormed]
  have hspan : Submodule.span ℝ (Set.range (polyExpGeneratorLp a b)) =
      Submodule.span ℝ (Set.range (polyExpHilbertBasis hab)) := by
    rw [hbasis_eq, InnerProductSpace.span_gramSchmidtNormed_range,
      InnerProductSpace.span_gramSchmidt]
  rw [hspan, Submodule.dense_iff_topologicalClosure_eq_top]
  exact (polyExpHilbertBasis hab).dense_span

/-! ### 6. Iterated derivatives, mode couplings, non-vanishing, and endpoint sharpness -/

/-- Recursive shift-derivative polynomial sequence
$D_{\mathrm{sh}}^k p = (I + \frac{\mathrm{d}}{\mathrm{d}X})^k p$ on $\mathbb{R}[X]$. -/
def polyExpShiftDerivPoly (p : Polynomial ℝ) : ℕ → Polynomial ℝ
  | 0 => p
  | k + 1 => polyExpShiftDerivPoly p k + (polyExpShiftDerivPoly p k).derivative

@[simp, grind =] theorem polyExpShiftDerivPoly_zero (p : Polynomial ℝ) :
    polyExpShiftDerivPoly p 0 = p := by rfl

@[simp, grind =] theorem polyExpShiftDerivPoly_succ (p : Polynomial ℝ) (k : ℕ) :
    polyExpShiftDerivPoly p (k + 1) =
      polyExpShiftDerivPoly p k + (polyExpShiftDerivPoly p k).derivative := by rfl

/-- First step of `polyExpShiftDerivPoly`: $D_{\mathrm{sh}}^1 p = p + p'$. -/
theorem polyExpShiftDerivPoly_one (p : Polynomial ℝ) :
    polyExpShiftDerivPoly p 1 = p + p.derivative := by rfl

private lemma polyExpShiftDerivPoly_C_mul (c : ℝ) (p : Polynomial ℝ) (k : ℕ) :
    polyExpShiftDerivPoly (Polynomial.C c * p) k =
      Polynomial.C c * polyExpShiftDerivPoly p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [polyExpShiftDerivPoly_succ, polyExpShiftDerivPoly_succ, ih,
      Polynomial.derivative_C_mul, mul_add]

@[simp, grind =] private lemma polyExpShiftDerivPoly_one_poly (k : ℕ) :
    polyExpShiftDerivPoly 1 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [polyExpShiftDerivPoly_succ, ih]

/-- Applying `polyExpShiftDerivPoly` preserves polynomial `degree`. -/
@[simp, grind =] theorem degree_polyExpShiftDerivPoly (p : Polynomial ℝ) (k : ℕ) :
    (polyExpShiftDerivPoly p k).degree = p.degree := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [polyExpShiftDerivPoly_succ]
    by_cases h0 : polyExpShiftDerivPoly p k = 0
    · simp [h0, ← ih]
    · rw [Polynomial.degree_add_eq_left_of_degree_lt (Polynomial.degree_derivative_lt h0), ih]

/-- Applying `polyExpShiftDerivPoly` preserves `natDegree`. -/
@[simp, grind =] theorem natDegree_polyExpShiftDerivPoly (p : Polynomial ℝ) (k : ℕ) :
    (polyExpShiftDerivPoly p k).natDegree = p.natDegree :=
  Polynomial.natDegree_eq_natDegree (degree_polyExpShiftDerivPoly p k)

/-- Applying `polyExpShiftDerivPoly` preserves `leadingCoeff`. -/
@[simp, grind =] theorem leadingCoeff_polyExpShiftDerivPoly (p : Polynomial ℝ) (k : ℕ) :
    (polyExpShiftDerivPoly p k).leadingCoeff = p.leadingCoeff := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [polyExpShiftDerivPoly_succ]
    by_cases h0 : polyExpShiftDerivPoly p k = 0
    · simp [h0, ← ih]
    · rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_derivative_lt h0), ih]

/-- If `p` is monic, then `polyExpShiftDerivPoly p k` is monic for every `k : ℕ`. -/
theorem monic_polyExpShiftDerivPoly {p : Polynomial ℝ} (hp : p.Monic) (k : ℕ) :
    (polyExpShiftDerivPoly p k).Monic := by
  rw [Polynomial.Monic, leadingCoeff_polyExpShiftDerivPoly]; exact hp

/-- The $(n, k)$-th normalized derivative polynomial
$q_{n,k}^{(a,b)} = (h_n^{(a,b)})^{-1/2} (I + \frac{\mathrm{d}}{\mathrm{d}X})^k p_n^{(a,b)}$. -/
def polyExpIterDerivPoly (a b : ℝ) (n k : ℕ) : Polynomial ℝ :=
  Polynomial.C (Real.sqrt (polyExpNormSq a b n))⁻¹ *
    polyExpShiftDerivPoly (polyExpMonicPoly a b n) k

theorem polyExpIterDerivPoly_def (a b : ℝ) (n k : ℕ) :
    polyExpIterDerivPoly a b n k =
      Polynomial.C (Real.sqrt (polyExpNormSq a b n))⁻¹ *
        polyExpShiftDerivPoly (polyExpMonicPoly a b n) k := by rfl

@[simp, grind =] theorem polyExpIterDerivPoly_zero (a b : ℝ) (n : ℕ) :
    polyExpIterDerivPoly a b n 0 =
      Polynomial.C (Real.sqrt (polyExpNormSq a b n))⁻¹ * polyExpMonicPoly a b n := by
  rw [polyExpIterDerivPoly_def, polyExpShiftDerivPoly_zero]

private lemma deriv_eval_mul_polyExpEnvelope (a b : ℝ) (p : Polynomial ℝ) (s : ℝ) :
    deriv (fun t ↦ p.eval t * polyExpEnvelope a b t) s =
      (p + p.derivative).eval s * polyExpEnvelope a b s := by
  have hd := (p.hasDerivAt s).fun_mul (hasDerivAt_polyExpEnvelope a b s)
  rw [hd.deriv, Polynomial.eval_add]
  ring

private lemma iteratedDeriv_eval_mul_polyExpEnvelope (a b : ℝ) (p : Polynomial ℝ) (k : ℕ)
    (s : ℝ) :
    iteratedDeriv k (fun t ↦ p.eval t * polyExpEnvelope a b t) s =
      (polyExpShiftDerivPoly p k).eval s * polyExpEnvelope a b s := by
  have hfn : iteratedDeriv k (fun t ↦ p.eval t * polyExpEnvelope a b t) =
      fun t ↦ (polyExpShiftDerivPoly p k).eval t * polyExpEnvelope a b t := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]; ext t
      rw [deriv_eval_mul_polyExpEnvelope, polyExpShiftDerivPoly_succ]
  exact congrFun hfn s

/-- Exact formula for the $k$-th derivative $\frac{\mathrm{d}^k}{\mathrm{d}s^k} \Psi_n^{(a,b)}(s) =
q_{n,k}^{(a,b)}(s) e^{(a,b)}(s)$. -/
theorem iteratedDeriv_polyExpBasisFun (a b : ℝ) (n k : ℕ) (s : ℝ) :
    iteratedDeriv k (polyExpBasisFun a b n) s =
      (polyExpIterDerivPoly a b n k).eval s * polyExpEnvelope a b s := by
  have hfun : polyExpBasisFun a b n = fun t ↦ (Polynomial.C (Real.sqrt (polyExpNormSq a b n))⁻¹ *
      polyExpMonicPoly a b n).eval t * polyExpEnvelope a b t := by ext t; simp [mul_assoc]
  rw [hfun, iteratedDeriv_eval_mul_polyExpEnvelope, polyExpShiftDerivPoly_C_mul,
    ← polyExpIterDerivPoly_def]

/-- First derivative formula $(\Psi_n^{(a,b)})'(s) = q_{n,1}^{(a,b)}(s) e^{(a,b)}(s)$. -/
theorem deriv_polyExpBasisFun (a b : ℝ) (n : ℕ) (s : ℝ) :
    deriv (polyExpBasisFun a b n) s =
      (polyExpIterDerivPoly a b n 1).eval s * polyExpEnvelope a b s := by
  rw [← iteratedDeriv_one, iteratedDeriv_polyExpBasisFun]

/-- Second derivative formula $(\Psi_n^{(a,b)})''(s) = q_{n,2}^{(a,b)}(s) e^{(a,b)}(s)$. -/
theorem iteratedDeriv_two_polyExpBasisFun (a b : ℝ) (n : ℕ) (s : ℝ) :
    iteratedDeriv 2 (polyExpBasisFun a b n) s =
      (polyExpIterDerivPoly a b n 2).eval s * polyExpEnvelope a b s :=
  iteratedDeriv_polyExpBasisFun a b n 2 s

/-- For $a < b$, `polyExpIterDerivPoly a b n k` has exact degree `(n : WithBot ℕ)`. -/
theorem degree_polyExpIterDerivPoly {a b : ℝ} (hab : a < b) (n k : ℕ) :
    (polyExpIterDerivPoly a b n k).degree = (n : WithBot ℕ) := by
  have hc : (Real.sqrt (polyExpNormSq a b n))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (polyExpNormSq_pos hab n))
  rw [polyExpIterDerivPoly_def, Polynomial.degree_C_mul hc, degree_polyExpShiftDerivPoly,
    degree_polyExpMonicPoly]

/-- For $a < b$, `polyExpIterDerivPoly a b n k` has `natDegree` equal to `n`. -/
theorem natDegree_polyExpIterDerivPoly {a b : ℝ} (hab : a < b) (n k : ℕ) :
    (polyExpIterDerivPoly a b n k).natDegree = n :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_polyExpIterDerivPoly hab n k)

/-- For $a < b$, the leading coefficient of `polyExpIterDerivPoly a b n k` equals
`(Real.sqrt (polyExpNormSq a b n))⁻¹`. -/
theorem leadingCoeff_polyExpIterDerivPoly {a b : ℝ} (hab : a < b) (n k : ℕ) :
    (polyExpIterDerivPoly a b n k).leadingCoeff = (Real.sqrt (polyExpNormSq a b n))⁻¹ := by
  rw [Polynomial.leadingCoeff, natDegree_polyExpIterDerivPoly hab n k, polyExpIterDerivPoly_def,
    Polynomial.coeff_C_mul]
  have htop : (polyExpShiftDerivPoly (polyExpMonicPoly a b n) k).coeff n = 1 := by
    have hm := (monic_polyExpShiftDerivPoly (monic_polyExpMonicPoly a b n) k).coeff_natDegree
    rwa [natDegree_polyExpShiftDerivPoly, natDegree_polyExpMonicPoly] at hm
  rw [htop, mul_one]

/-- For $a < b$, the leading coefficient of `polyExpIterDerivPoly a b n k` is strictly positive. -/
theorem leadingCoeff_polyExpIterDerivPoly_pos {a b : ℝ} (hab : a < b) (n k : ℕ) :
    0 < (polyExpIterDerivPoly a b n k).leadingCoeff := by
  rw [leadingCoeff_polyExpIterDerivPoly hab n k]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (polyExpNormSq_pos hab n))

/-- Ground-mode first-derivative invariance: $(\Psi_0^{(a,b)})'(s) = \Psi_0^{(a,b)}(s)$. -/
theorem deriv_polyExpBasisFun_zero (a b s : ℝ) :
    deriv (polyExpBasisFun a b 0) s = polyExpBasisFun a b 0 s := by
  rw [deriv_polyExpBasisFun, polyExpIterDerivPoly_def]; simp

/-- Ground-mode second-derivative invariance: $(\Psi_0^{(a,b)})''(s) = \Psi_0^{(a,b)}(s)$. -/
theorem iteratedDeriv_two_polyExpBasisFun_zero (a b s : ℝ) :
    iteratedDeriv 2 (polyExpBasisFun a b 0) s = polyExpBasisFun a b 0 s := by
  rw [iteratedDeriv_two_polyExpBasisFun, polyExpIterDerivPoly_def]; simp

/-- Ground-mode derivative inner products on $(a, b)$ for $a < b$:
$\int_{(a,b)} (\Psi_0^{(a,b)})'(s) \Psi_m^{(a,b)}(s)\,\mathrm{d}s = \delta_{0,m}$. -/
theorem integral_Ioo_deriv_polyExpBasisFun_zero_mul {a b : ℝ} (hab : a < b) (m : ℕ) :
    ∫ s in Set.Ioo a b, deriv (polyExpBasisFun a b 0) s * polyExpBasisFun a b m s =
      if m = 0 then 1 else 0 := by
  simp_rw [deriv_polyExpBasisFun_zero, integral_Ioo_polyExpBasisFun_mul hab 0 m, eq_comm]

/-- First-excited derivative coupling against the ground mode on $(a, b)$ for $a < b$:
$\int_{(a,b)} (\Psi_1^{(a,b)})'(s) \Psi_0^{(a,b)}(s)\,\mathrm{d}s =
\sqrt{h_0^{(a,b)}} / \sqrt{h_1^{(a,b)}}$. -/
theorem integral_Ioo_deriv_polyExpBasisFun_one_mul_zero {a b : ℝ} (hab : a < b) :
    ∫ s in Set.Ioo a b, deriv (polyExpBasisFun a b 1) s * polyExpBasisFun a b 0 s =
      Real.sqrt (polyExpNormSq a b 0) / Real.sqrt (polyExpNormSq a b 1) := by
  have h0_ne : Real.sqrt (polyExpNormSq a b 0) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (polyExpNormSq_pos hab 0)
  have hdecomp : ∀ s : ℝ, deriv (polyExpBasisFun a b 1) s * polyExpBasisFun a b 0 s =
      polyExpBasisFun a b 1 s * polyExpBasisFun a b 0 s +
        (Real.sqrt (polyExpNormSq a b 0) / Real.sqrt (polyExpNormSq a b 1)) *
          (polyExpBasisFun a b 0 s * polyExpBasisFun a b 0 s) := fun s ↦ by
    rw [deriv_polyExpBasisFun, polyExpIterDerivPoly_def, polyExpShiftDerivPoly_one,
      polyExpMonicPoly_one_derivative]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
      polyExpBasisFun_apply, polyExpOrthogonalFun_apply, polyExpMonicPoly_zero]
    field_simp [h0_ne]
  simp_rw [hdecomp]
  have hint (m : ℕ) : IntegrableOn (fun s ↦ polyExpBasisFun a b m s * polyExpBasisFun a b 0 s)
      (Set.Ioo a b) := ((continuous_polyExpBasisFun a b m).mul
      (continuous_polyExpBasisFun a b 0)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  rw [integral_add (hint 1) ((hint 0).const_mul _), integral_const_mul,
    integral_Ioo_polyExpBasisFun_mul hab 1 0, integral_Ioo_polyExpBasisFun_mul hab 0 0]; simp

/-- Strict positivity of the first-excited derivative coupling on $(a, b)$ for $a < b$. -/
theorem integral_Ioo_deriv_polyExpBasisFun_one_mul_zero_pos {a b : ℝ} (hab : a < b) :
    0 < ∫ s in Set.Ioo a b, deriv (polyExpBasisFun a b 1) s * polyExpBasisFun a b 0 s := by
  rw [integral_Ioo_deriv_polyExpBasisFun_one_mul_zero hab]
  exact div_pos (Real.sqrt_pos.mpr (polyExpNormSq_pos hab 0))
    (Real.sqrt_pos.mpr (polyExpNormSq_pos hab 1))

/-- For $a < b$ and every $n, k \in \mathbb{N}$, `iteratedDeriv k (polyExpBasisFun a b n)` does not
vanish identically on $(a, b)$. -/
theorem exists_mem_Ioo_iteratedDeriv_polyExpBasisFun_ne_zero {a b : ℝ} (hab : a < b)
    (n k : ℕ) : ∃ s ∈ Set.Ioo a b, iteratedDeriv k (polyExpBasisFun a b n) s ≠ 0 := by
  have hne : polyExpIterDerivPoly a b n k ≠ 0 := fun h0 ↦ by
    have hd := degree_polyExpIterDerivPoly hab n k
    rw [h0, Polynomial.degree_zero] at hd; exact WithBot.bot_ne_coe hd
  obtain ⟨s, hs, hval⟩ := exists_mem_Ioo_eval_ne_zero hab hne
  refine ⟨s, hs, ?_⟩
  rw [iteratedDeriv_polyExpBasisFun]
  exact mul_ne_zero hval (polyExpEnvelope_ne_zero a b s)

/-- For $a < b$ and every $n \in \mathbb{N}$, `deriv (polyExpBasisFun a b n)` does not vanish
identically on $(a, b)$. -/
theorem exists_mem_Ioo_deriv_polyExpBasisFun_ne_zero {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∃ s ∈ Set.Ioo a b, deriv (polyExpBasisFun a b n) s ≠ 0 := by
  simpa only [iteratedDeriv_one] using
    exists_mem_Ioo_iteratedDeriv_polyExpBasisFun_ne_zero hab n 1

/-- For $a < b$ and every $n \in \mathbb{N}$, `iteratedDeriv 2 (polyExpBasisFun a b n)` does not
vanish identically on $(a, b)$. -/
theorem exists_mem_Ioo_iteratedDeriv_two_polyExpBasisFun_ne_zero {a b : ℝ} (hab : a < b)
    (n : ℕ) : ∃ s ∈ Set.Ioo a b, iteratedDeriv 2 (polyExpBasisFun a b n) s ≠ 0 :=
  exists_mem_Ioo_iteratedDeriv_polyExpBasisFun_ne_zero hab n 2

/-- For $a < b$ and every $n, k \in \mathbb{N}$, the $k$-th derivative of $\Psi_n^{(a,b)}$ has
strictly positive squared $L^2((a, b))$ norm. -/
theorem integral_Ioo_iteratedDeriv_polyExpBasisFun_sq_pos {a b : ℝ} (hab : a < b)
    (n k : ℕ) : 0 < ∫ s in Set.Ioo a b, (iteratedDeriv k (polyExpBasisFun a b n) s) ^ 2 := by
  obtain ⟨s₀, hs₀, hne⟩ := exists_mem_Ioo_iteratedDeriv_polyExpBasisFun_ne_zero hab n k
  have hcont : Continuous (iteratedDeriv k (polyExpBasisFun a b n)) :=
    (contDiff_polyExpBasisFun a b n).continuous_iteratedDeriv k (by simp)
  exact setIntegral_Ioo_pos_of_continuous_nonneg_ne_zero (hcont.pow 2)
    (fun _ ↦ sq_nonneg _) hs₀ (pow_ne_zero 2 hne)

/-- Sharpness of $a < b$: when $b \le a$, the open interval $(a, b)$ is empty and every squared
norm $h_n^{(a,b)}$ vanishes. -/
theorem polyExpNormSq_of_le {a b : ℝ} (hba : b ≤ a) (n : ℕ) :
    polyExpNormSq a b n = 0 := by
  rw [polyExpNormSq_def, Polynomial.gramSchmidtNormSq_eq, Set.Ioo_eq_empty_of_le hba,
    setIntegral_empty]

/-- Sharpness of $a < b$: when $b \le a$, every normalized mode $\Psi_n^{(a,b)}$ vanishes
identically on $\mathbb{R}$. -/
theorem polyExpBasisFun_of_le {a b : ℝ} (hba : b ≤ a) (n : ℕ) (s : ℝ) :
    polyExpBasisFun a b n s = 0 := by
  rw [polyExpBasisFun_apply, polyExpNormSq_of_le hba n, Real.sqrt_zero, inv_zero, zero_mul]

end

end PaperLib.MeasureTheory
