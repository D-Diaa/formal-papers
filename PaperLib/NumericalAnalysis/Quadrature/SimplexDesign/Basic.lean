module

public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import Mathlib.Algebra.MvPolynomial.Degrees
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import TauCeti.Probability.Distributions.Dirichlet.MixedMoments

/-!
# Standard Probability Simplex, Flat Dirichlet Moments, and Simplex $t$-Designs

Foundational definitions and Beta-moment infrastructure for weighted and equal-weight
quadrature on the standard $(d - 1)$-dimensional probability simplex
$\Delta^{d-1} \subset \mathbb{R}^d = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$:

1. **Flat simplex measure on the canonical probability simplex**:
   `PaperLib.Quadrature.simplexProbMeasure` defined via
   `TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))`, with almost-everywhere
   support on `Convex.probSimplex (Fin d)` and `Convex.simplexHyperplane (Fin d)`.
2. **Polynomial evaluation and Dirichlet–Beta moments**:
   `PaperLib.Quadrature.simplexEval` with continuity, measurability, and integrability; the
   multivariate Beta function `PaperLib.Quadrature.multiBeta`; and closed-form monomial, factorial,
   and univariate-power moments against `PaperLib.Quadrature.simplexProbMeasure`.
3. **Simplex $t$-pseudodesigns and $t$-designs**:
   `PaperLib.Quadrature.IsSimplexPseudodesign` (nodes on `Convex.simplexHyperplane (Fin d)`) and
   `PaperLib.Quadrature.IsSimplexDesign` (nodes on `Convex.probSimplex (Fin d)`), with monotonicity,
   degree-`0` characterization, monomial and `multiBeta` characterizations, and `Finset`/`Fin N`
   equivalences.
4. **Barycenter base case, sharpness witness, and minimal-size scaling conjecture**:
   proving that the singleton `{Convex.simplexBarycenter (Fin d)}` is a $1$-point simplex
   $1$-design for $d \ge 1$ and fails to be a simplex $2$-pseudodesign for $d \ge 2$, together with
   `PaperLib.Quadrature.SimplexPseudodesignSizeConjecture` asserting the existence of unweighted
   simplex $t$-pseudodesigns of cardinality $d! / (d - t + 1)!$ for $1 \le t \le d$.

## Main declarations

* `PaperLib.Quadrature.simplexProbMeasure`,
  `PaperLib.Quadrature.instIsProbabilityMeasureSimplexProbMeasure`,
  `PaperLib.Quadrature.ae_mem_probSimplex_simplexProbMeasure`,
  `PaperLib.Quadrature.ae_mem_simplexHyperplane_simplexProbMeasure`.
* `PaperLib.Quadrature.simplexEval`, `PaperLib.Quadrature.integrable_simplexEval`,
  `PaperLib.Quadrature.multiBeta`, `PaperLib.Quadrature.multiBeta_natCast_add_one`,
  `PaperLib.Quadrature.integral_simplexEval_prod_pow`,
  `PaperLib.Quadrature.integral_simplexEval_monomial`,
  `PaperLib.Quadrature.integral_simplexEval_X_pow`.
* `PaperLib.Quadrature.IsSimplexPseudodesign`, `PaperLib.Quadrature.IsSimplexDesign`,
  `PaperLib.Quadrature.isSimplexPseudodesign_iff_forall_multiBeta`,
  `PaperLib.Quadrature.isSimplexDesign_iff_forall_multiBeta`,
  `PaperLib.Quadrature.isSimplexDesign_finset_iff`.
* `PaperLib.Quadrature.isSimplexDesign_singleton_simplexBarycenter_one`,
  `PaperLib.Quadrature.not_isSimplexPseudodesign_singleton_simplexBarycenter_two`,
  `PaperLib.Quadrature.SimplexPseudodesignSizeConjecture`.

## References

* C. F. Dunkl and Y. Xu, *Orthogonal Polynomials of Several Variables*, 2nd ed.,
  Cambridge University Press (2014), doi:10.1017/cbo9781107786134.
* P. D. Seymour and T. Zaslavsky, *Averaging sets: a generalization of mean values and
  spherical designs*, Adv. Math. **52** (1984), no. 3, 213–240,
  doi:10.1016/0001-8708(84)90022-7.
* P. Delsarte, J. M. Goethals, and J. J. Seidel, *Spherical codes and designs*,
  Geom. Dedicata **6** (1977), no. 3, 363–388, doi:10.1007/bf03187604.
* J. Czartowski, *Comment and correction for "On Explicit Construction of Simplex t-designs"
  by M. S. Baladram*, arXiv:2505.05894 (2025).
-/

public section

noncomputable section

open Convex Convexity Finset MeasureTheory MvPolynomial Set TauCeti TauCeti.Probability
open scoped Topology

namespace PaperLib.Quadrature

/-! ### 1. Flat Simplex Measure on the Canonical Probability Simplex -/

/-- Normalized flat probability measure on the standard $(d - 1)$-simplex, realized as the
uniform Dirichlet distribution $\mathrm{Dir}(1, \dots, 1)$ on `EuclideanSpace ℝ (Fin d)`
(and totalized to the zero measure when $d = 0$). -/
def simplexProbMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))

/-- Definitional unfolding of `PaperLib.Quadrature.simplexProbMeasure`. -/
theorem simplexProbMeasure_def (d : ℕ) :
    simplexProbMeasure d = dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ)) := by
  exact (rfl)

/-- For `NeZero d`, `simplexProbMeasure d` is a probability measure. -/
instance instIsProbabilityMeasureSimplexProbMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (simplexProbMeasure d) := by
  rw [simplexProbMeasure_def]
  exact isProbabilityMeasure_dirichletMeasure fun _ ↦ zero_lt_one

/-- For $1 \le d$, `simplexProbMeasure d` is a probability measure. -/
theorem isProbabilityMeasure_simplexProbMeasure_of_pos {d : ℕ} (hd : 1 ≤ d) :
    IsProbabilityMeasure (simplexProbMeasure d) := by
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [simplexProbMeasure_def]
  exact isProbabilityMeasure_dirichletMeasure fun _ ↦ zero_lt_one

/-- In ambient dimension $d = 0$, the totalized `simplexProbMeasure 0` is the zero measure. -/
@[simp]
theorem simplexProbMeasure_zero : simplexProbMeasure 0 = 0 := by
  rw [simplexProbMeasure_def]
  exact dirichletMeasure_eq_zero_of_invalid fun ⟨hne, _⟩ ↦ IsEmpty.false hne.some

/-- A sample from `simplexProbMeasure d` lies in `Convex.probSimplex (Fin d)` almost everywhere
(vacuously when $d = 0$). -/
theorem ae_mem_probSimplex_simplexProbMeasure (d : ℕ) :
    ∀ᵐ x ∂(simplexProbMeasure d), x ∈ Convex.probSimplex (Fin d) := by
  rw [simplexProbMeasure_def]
  filter_upwards [ae_mem_stdSimplex_dirichletMeasure (a := fun _ : Fin d ↦ (1 : ℝ))]
    with x hx
  exact (Convex.mem_probSimplex_iff_mem_range_stdSimplex).mpr hx

/-- A sample from `simplexProbMeasure d` lies on `Convex.simplexHyperplane (Fin d)` almost
everywhere (vacuously when $d = 0$). -/
theorem ae_mem_simplexHyperplane_simplexProbMeasure (d : ℕ) :
    ∀ᵐ x ∂(simplexProbMeasure d), x ∈ Convex.simplexHyperplane (Fin d) := by
  exact ((ae_mem_probSimplex_simplexProbMeasure d).mono fun _ hx ↦
    Convex.probSimplex_subset_simplexHyperplane (Fin d) hx)

/-- Every coordinate of a sample from `simplexProbMeasure d` is strictly positive almost
everywhere (vacuously when $d = 0$). -/
theorem ae_pos_simplexProbMeasure (d : ℕ) :
    ∀ᵐ x ∂(simplexProbMeasure d), ∀ i, 0 < x i := by
  rw [simplexProbMeasure_def]
  exact ae_pos_dirichletMeasure

/-! ### 2. Polynomial Evaluation, Multivariate Beta Function, and Dirichlet Moments -/

/-- Pointwise evaluation of a real multivariate polynomial `P : MvPolynomial (Fin d) ℝ` at a
point `x : EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def simplexEval {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval (fun i ↦ x i) P

/-- Definitional unfolding of `PaperLib.Quadrature.simplexEval`. -/
theorem simplexEval_def {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval P x = MvPolynomial.eval (fun i ↦ x i) P := by
  exact (rfl)

/-- Evaluation formula for `PaperLib.Quadrature.simplexEval`. -/
@[simp, grind =]
theorem simplexEval_apply {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval P x = MvPolynomial.eval (fun i ↦ x i) P := by
  exact (rfl)

/-- Evaluation of the zero polynomial vanishes identically. -/
theorem simplexEval_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (0 : MvPolynomial (Fin d) ℝ) x = 0 := by
  simp

/-- Evaluation of the constant polynomial `1` equals `1`. -/
theorem simplexEval_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (1 : MvPolynomial (Fin d) ℝ) x = 1 := by
  simp

/-- Evaluation of a constant polynomial `C c` equals `c`. -/
theorem simplexEval_C {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (C c : MvPolynomial (Fin d) ℝ) x = c := by
  simp

/-- Evaluation of the coordinate indeterminate `X i` equals `x i`. -/
theorem simplexEval_X {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (X i : MvPolynomial (Fin d) ℝ) x = x i := by
  simp

/-- Additivity of `PaperLib.Quadrature.simplexEval`. -/
theorem simplexEval_add {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (P + Q) x = simplexEval P x + simplexEval Q x := by
  simp

/-- Subtractivity of `PaperLib.Quadrature.simplexEval`. -/
theorem simplexEval_sub {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (P - Q) x = simplexEval P x - simplexEval Q x := by
  simp

/-- Negation compatibility of `PaperLib.Quadrature.simplexEval`. -/
theorem simplexEval_neg {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (-P) x = -simplexEval P x := by
  simp

/-- Multiplicativity of `PaperLib.Quadrature.simplexEval`. -/
theorem simplexEval_mul {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (P * Q) x = simplexEval P x * simplexEval Q x := by
  simp

/-- Scalar multiplication compatibility of `PaperLib.Quadrature.simplexEval`. -/
theorem simplexEval_smul {d : ℕ} (c : ℝ) (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (c • P) x = c * simplexEval P x := by
  simp [Algebra.smul_def]

/-- Power compatibility of `PaperLib.Quadrature.simplexEval`. -/
theorem simplexEval_pow {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (P ^ n) x = simplexEval P x ^ n := by
  simp

/-- Monomial evaluation formula for `PaperLib.Quadrature.simplexEval`. -/
theorem simplexEval_monomial {d : ℕ} (k : Fin d →₀ ℕ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (monomial k c) x = c * ∏ i, x i ^ k i := by
  rw [simplexEval_apply, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

/-- Finite-sum compatibility of `PaperLib.Quadrature.simplexEval`. -/
theorem simplexEval_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (∑ j ∈ s, f j) x = ∑ j ∈ s, simplexEval (f j) x := by
  simp

/-- Finite-product compatibility of `PaperLib.Quadrature.simplexEval`. -/
theorem simplexEval_prod {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (∏ j ∈ s, f j) x = ∏ j ∈ s, simplexEval (f j) x := by
  simp

/-- Continuity of polynomial evaluation on `EuclideanSpace ℝ (Fin d)`. -/
@[continuity, fun_prop]
theorem continuous_simplexEval {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    Continuous (simplexEval P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have heq : simplexEval (C a : MvPolynomial (Fin d) ℝ) = fun _ ↦ a := by
      ext x
      exact simplexEval_C a x
    rw [heq]
    exact continuous_const
  | add p q hp hq =>
    have heq : simplexEval (p + q) = fun x ↦ simplexEval p x + simplexEval q x := by
      ext x
      exact simplexEval_add p q x
    rw [heq]
    exact hp.add hq
  | mul_X p i hp =>
    have heq : simplexEval (p * X i) = fun x ↦ simplexEval p x * x i := by
      ext x
      rw [simplexEval_mul, simplexEval_X]
    rw [heq]
    exact hp.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- Borel measurability of polynomial evaluation on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem measurable_simplexEval {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    Measurable (simplexEval P) := by
  exact ((continuous_simplexEval P).measurable)

/-- Every real multivariate polynomial is integrable against `simplexProbMeasure d`. -/
theorem integrable_simplexEval (d : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    Integrable (simplexEval P) (simplexProbMeasure d) := by
  rw [simplexProbMeasure_def]
  have heq : simplexEval P =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        ∑ k ∈ P.support, P.coeff k * ∏ i : Fin d, x i ^ k i := by
    ext x
    conv_lhs => rw [P.as_sum, simplexEval_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact simplexEval_monomial k (P.coeff k) x
  rw [heq]
  refine integrable_finsetSum P.support fun k _ ↦ ?_
  exact (integrable_prod_pow_dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ)) k).const_mul (P.coeff k)

/-- The multivariate Beta function
$B(\alpha) = \frac{\prod_{i=1}^n \Gamma(\alpha_i)}{\Gamma(\sum_{i=1}^n \alpha_i)}$. -/
def multiBeta {n : ℕ} (α : Fin n → ℝ) : ℝ :=
  (∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i)

/-- Definitional unfolding of `PaperLib.Quadrature.multiBeta`. -/
theorem multiBeta_def {n : ℕ} (α : Fin n → ℝ) :
    multiBeta α = (∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i) := by
  exact (rfl)

/-- Strict positivity of `PaperLib.Quadrature.multiBeta` for $n \ge 1$ and strictly positive
parameters $\alpha_i > 0$. -/
theorem multiBeta_pos {n : ℕ} {α : Fin n → ℝ} (hn : 1 ≤ n) (hα : ∀ i, 0 < α i) :
    0 < multiBeta α := by
  rw [multiBeta_def]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact div_pos
    (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hα i))
    (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ hα i) hne))

private lemma multiBeta_natCast_add_one_eq {n : ℕ} (hn : 1 ≤ n) (k : Fin n → ℕ) :
    multiBeta (fun i ↦ (k i : ℝ) + 1) =
      (∏ i, ((k i).factorial : ℝ)) / ((n - 1 + ∑ i, k i).factorial : ℝ) := by
  rw [multiBeta_def]
  have hprod : (∏ i : Fin n, Real.Gamma ((k i : ℝ) + 1)) = ∏ i : Fin n, ((k i).factorial : ℝ) :=
    Finset.prod_congr rfl fun i _ ↦ Real.Gamma_nat_eq_factorial (k i)
  have hsum : (∑ i : Fin n, ((k i : ℝ) + 1)) = ((n - 1 + ∑ i, k i : ℕ) : ℝ) + 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  rw [hprod, hsum, Real.Gamma_nat_eq_factorial]

/-- Factorial evaluation of `(n - 1)! * multiBeta (fun i ↦ (k i : ℝ) + 1)` for $n \ge 1$. -/
theorem multiBeta_natCast_add_one {n : ℕ} (hn : 1 ≤ n) (k : Fin n → ℕ) :
    ((n - 1).factorial : ℝ) * multiBeta (fun i ↦ (k i : ℝ) + 1) =
      ((n - 1).factorial : ℝ) * (∏ i, ((k i).factorial : ℝ)) /
        ((n - 1 + ∑ i, k i).factorial : ℝ) := by
  rw [multiBeta_natCast_add_one_eq hn k, mul_div_assoc']

/-- Exact product-power moment against `simplexProbMeasure d` for $d \ge 1$, expressed in terms
of `PaperLib.Quadrature.multiBeta`. -/
theorem integral_simplexEval_prod_pow {d : ℕ} (hd : 1 ≤ d) (k : Fin d → ℕ) :
    ∫ y, (∏ i, y i ^ k i) ∂(simplexProbMeasure d) =
      ((d - 1).factorial : ℝ) * multiBeta (fun i ↦ (k i : ℝ) + 1) := by
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have ha : ∀ _ : Fin d, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  rw [simplexProbMeasure_def, integral_prod_pow_dirichletMeasure ha k]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Real.Gamma_one, div_one]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hΓm : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
    push_cast
    exact Real.Gamma_nat_eq_factorial m
  have hΓsum : Real.Gamma (((m + 1 : ℕ) : ℝ) + ∑ i : Fin (m + 1), (k i : ℝ)) =
      ((m + ∑ i : Fin (m + 1), k i).factorial : ℝ) := by
    have hcast : (((m + 1 : ℕ) : ℝ) + ∑ i : Fin (m + 1), (k i : ℝ)) =
        ((m + ∑ i : Fin (m + 1), k i : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [hcast, Real.Gamma_nat_eq_factorial]
  have hprodΓ : (∏ i : Fin (m + 1), Real.Gamma (1 + (k i : ℝ))) =
      ∏ i : Fin (m + 1), ((k i).factorial : ℝ) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [add_comm, Real.Gamma_nat_eq_factorial]
  rw [hΓm, hΓsum, hprodΓ, multiBeta_natCast_add_one (Nat.le_add_left 1 m) k]
  simp only [Nat.add_sub_cancel, div_eq_mul_inv, mul_assoc]
  ring

/-- Exact monomial moment against `simplexProbMeasure d` for $d \ge 1$. -/
theorem integral_simplexEval_monomial {d : ℕ} (hd : 1 ≤ d) (k : Fin d →₀ ℕ) (c : ℝ) :
    ∫ y, simplexEval (monomial k c) y ∂(simplexProbMeasure d) =
      c * (((d - 1).factorial : ℝ) * multiBeta (fun i ↦ (k i : ℝ) + 1)) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ simplexEval (monomial k c) y) =
      fun y ↦ c * ∏ i, y i ^ k i := by
    ext y
    exact simplexEval_monomial k c y
  rw [heq, integral_const_mul, integral_simplexEval_prod_pow hd k]

/-- Exact monomial moment against `simplexProbMeasure d` for $d \ge 1$ in factorial form. -/
theorem integral_simplexEval_monomial_eq_factorial {d : ℕ} (hd : 1 ≤ d) (k : Fin d →₀ ℕ)
    (c : ℝ) :
    ∫ y, simplexEval (monomial k c) y ∂(simplexProbMeasure d) =
      c * (((d - 1).factorial : ℝ) * (∏ i, ((k i).factorial : ℝ)) /
        ((d - 1 + ∑ i, k i).factorial : ℝ)) := by
  rw [integral_simplexEval_monomial hd k c, multiBeta_natCast_add_one hd k]

private lemma gamma_add_one_natCast_add_natCast (d' m : ℕ) :
    Real.Gamma ((d' + 1 : ℕ) : ℝ) = (d'.factorial : ℝ) ∧
      Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) ∧
      Real.Gamma (((d' + 1 : ℕ) : ℝ) + (m : ℝ)) = ((d' + m).factorial : ℝ) := by
  refine ⟨?_, Real.Gamma_nat_eq_factorial m, ?_⟩
  · push_cast
    exact Real.Gamma_nat_eq_factorial d'
  · have hcast : (((d' + 1 : ℕ) : ℝ) + (m : ℝ)) = ((d' + m : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [hcast, Real.Gamma_nat_eq_factorial]

/-- Exact univariate power moment $\int_{\Delta^{d-1}} y_i^m\,d\sigma(y)$ for $d \ge 1$ in Gamma
ratio form. -/
theorem integral_simplexEval_X_pow {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (m : ℕ) :
    ∫ y, y i ^ m ∂(simplexProbMeasure d) =
      Real.Gamma d * Real.Gamma (m + 1) / Real.Gamma (d + m) := by
  classical
  let k : Fin d → ℕ := fun j ↦ if j = i then m else 0
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ y i ^ m) =
      fun y ↦ ∏ j : Fin d, y j ^ k j := by
    ext y
    have hprod : (∏ j : Fin d, y j ^ k j) = y i ^ k i *
        ∏ j ∈ Finset.univ.erase i, y j ^ k j :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ y j ^ k j) (Finset.mem_univ i)).symm
    have hrest : ∏ j ∈ Finset.univ.erase i, y j ^ k j = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        simp [k, Finset.ne_of_mem_erase hj]
    rw [hprod, hrest, mul_one]
    simp [k]
  rw [heq, integral_simplexEval_prod_pow hd k, multiBeta_natCast_add_one hd k]
  have hprod_fact : (∏ j : Fin d, ((k j).factorial : ℝ)) = (m.factorial : ℝ) := by
    have h1 : (∏ j : Fin d, ((k j).factorial : ℝ)) = ((k i).factorial : ℝ) *
        ∏ j ∈ Finset.univ.erase i, ((k j).factorial : ℝ) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ ((k j).factorial : ℝ))
        (Finset.mem_univ i)).symm
    have h2 : ∏ j ∈ Finset.univ.erase i, ((k j).factorial : ℝ) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        simp [k, Finset.ne_of_mem_erase hj]
    rw [h1, h2, mul_one]
    simp [k]
  have hsum_k : ∑ j : Fin d, k j = m := by
    simp [k]
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨hΓd, hΓm, hΓdm⟩ := gamma_add_one_natCast_add_natCast d' m
  rw [hprod_fact, hsum_k]
  simp only [Nat.add_sub_cancel]
  rw [hΓd, hΓm, hΓdm]

/-- Exact univariate power moment $\int_{\Delta^{d-1}} y_i^m\,d\sigma(y)$ for $d \ge 1$ as the
reciprocal binomial coefficient $\binom{d + m - 1}{m}^{-1}$. -/
theorem integral_simplexEval_X_pow_eq_inv_choose {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (m : ℕ) :
    ∫ y, y i ^ m ∂(simplexProbMeasure d) = (((d + m - 1).choose m : ℝ))⁻¹ := by
  rw [integral_simplexEval_X_pow hd i m]
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨hΓd, hΓm, hΓdm⟩ := gamma_add_one_natCast_add_natCast d' m
  have hcomb : ((d' + m).choose m : ℝ) * (d'.factorial : ℝ) * (m.factorial : ℝ) =
      ((d' + m).factorial : ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial d' m
  have hsub : d' + 1 + m - 1 = d' + m := by omega
  have hne1 : ((d' + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : ((d' + m).choose m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left m d')).ne'
  rw [hΓd, hΓm, hΓdm, hsub]
  field_simp [hne1, hne2]
  linarith [hcomb]

/-! ### 3. Simplex $t$-Pseudodesigns and Simplex $t$-Designs -/

/-- **Simplex $t$-pseudodesign**: a nonempty finite multiset $X$ of points on the affine
hyperplane `Convex.simplexHyperplane (Fin d)` whose unweighted empirical average reproduces
$\int_{\Delta^{d-1}} P(y)\,d\sigma(y)$ for every polynomial $P$ of total degree at most $t$. -/
def IsSimplexPseudodesign (d t : ℕ) (X : Multiset (EuclideanSpace ℝ (Fin d))) : Prop :=
  X ≠ 0 ∧ (∀ p ∈ X, p ∈ Convex.simplexHyperplane (Fin d)) ∧
    ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ t →
      (X.card : ℝ)⁻¹ * (X.map (simplexEval P)).sum =
        ∫ y, simplexEval P y ∂(simplexProbMeasure d)

/-- Definitional unfolding of `PaperLib.Quadrature.IsSimplexPseudodesign`. -/
theorem isSimplexPseudodesign_def (d t : ℕ) (X : Multiset (EuclideanSpace ℝ (Fin d))) :
    IsSimplexPseudodesign d t X =
      (X ≠ 0 ∧ (∀ p ∈ X, p ∈ Convex.simplexHyperplane (Fin d)) ∧
        ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ t →
          (X.card : ℝ)⁻¹ * (X.map (simplexEval P)).sum =
            ∫ y, simplexEval P y ∂(simplexProbMeasure d)) := by
  exact (rfl)

/-- Equivalence characterization of `PaperLib.Quadrature.IsSimplexPseudodesign`. -/
@[grind =]
theorem isSimplexPseudodesign_iff (d t : ℕ) (X : Multiset (EuclideanSpace ℝ (Fin d))) :
    IsSimplexPseudodesign d t X ↔
      X ≠ 0 ∧ (∀ p ∈ X, p ∈ Convex.simplexHyperplane (Fin d)) ∧
        ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ t →
          (X.card : ℝ)⁻¹ * (X.map (simplexEval P)).sum =
            ∫ y, simplexEval P y ∂(simplexProbMeasure d) := by
  exact (Iff.rfl)

/-- **Simplex $t$-design**: a simplex $t$-pseudodesign whose nodes all lie in the closed
standard probability simplex `Convex.probSimplex (Fin d)`. -/
def IsSimplexDesign (d t : ℕ) (X : Multiset (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsSimplexPseudodesign d t X ∧ ∀ p ∈ X, p ∈ Convex.probSimplex (Fin d)

/-- Definitional unfolding of `PaperLib.Quadrature.IsSimplexDesign`. -/
theorem isSimplexDesign_def (d t : ℕ) (X : Multiset (EuclideanSpace ℝ (Fin d))) :
    IsSimplexDesign d t X =
      (IsSimplexPseudodesign d t X ∧ ∀ p ∈ X, p ∈ Convex.probSimplex (Fin d)) := by
  exact (rfl)

/-- Equivalence characterization of `PaperLib.Quadrature.IsSimplexDesign`. -/
@[grind =]
theorem isSimplexDesign_iff (d t : ℕ) (X : Multiset (EuclideanSpace ℝ (Fin d))) :
    IsSimplexDesign d t X ↔
      IsSimplexPseudodesign d t X ∧ ∀ p ∈ X, p ∈ Convex.probSimplex (Fin d) := by
  exact (Iff.rfl)

/-- Every simplex $t$-design is a simplex $t$-pseudodesign. -/
theorem IsSimplexDesign.toPseudodesign {d t : ℕ}
    {X : Multiset (EuclideanSpace ℝ (Fin d))} (h : IsSimplexDesign d t X) :
    IsSimplexPseudodesign d t X := by
  exact ((isSimplexDesign_iff d t X).mp h |>.1)

/-- Expanded equivalence characterization of `PaperLib.Quadrature.IsSimplexDesign`. -/
theorem isSimplexDesign_iff' (d t : ℕ) (X : Multiset (EuclideanSpace ℝ (Fin d))) :
    IsSimplexDesign d t X ↔
      X ≠ 0 ∧ (∀ p ∈ X, p ∈ Convex.probSimplex (Fin d)) ∧
        ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ t →
          (X.card : ℝ)⁻¹ * (X.map (simplexEval P)).sum =
            ∫ y, simplexEval P y ∂(simplexProbMeasure d) := by
  rw [isSimplexDesign_iff, isSimplexPseudodesign_iff]
  refine ⟨fun ⟨⟨h1, _, h3⟩, h4⟩ ↦ ⟨h1, h4, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  exact ⟨⟨h1, fun p hp ↦ Convex.probSimplex_subset_simplexHyperplane (Fin d) (h2 p hp), h3⟩, h2⟩

/-- Every simplex $t$-pseudodesign is a nonempty multiset. -/
theorem IsSimplexPseudodesign.ne_zero {d t : ℕ}
    {X : Multiset (EuclideanSpace ℝ (Fin d))} (h : IsSimplexPseudodesign d t X) :
    X ≠ 0 := by
  exact (((isSimplexPseudodesign_iff d t X).mp h).1)

/-- Every node of a simplex $t$-pseudodesign lies on `Convex.simplexHyperplane (Fin d)`. -/
theorem IsSimplexPseudodesign.mem_simplexHyperplane {d t : ℕ}
    {X : Multiset (EuclideanSpace ℝ (Fin d))} (h : IsSimplexPseudodesign d t X)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ X) :
    p ∈ Convex.simplexHyperplane (Fin d) := by
  exact (((isSimplexPseudodesign_iff d t X).mp h).2.1 p hp)

/-- Exact quadrature identity for a simplex $t$-pseudodesign on polynomials of total degree at
most $t$. -/
theorem IsSimplexPseudodesign.integral_eq {d t : ℕ}
    {X : Multiset (EuclideanSpace ℝ (Fin d))} (h : IsSimplexPseudodesign d t X)
    {P : MvPolynomial (Fin d) ℝ} (hP : P.totalDegree ≤ t) :
    (X.card : ℝ)⁻¹ * (X.map (simplexEval P)).sum =
      ∫ y, simplexEval P y ∂(simplexProbMeasure d) := by
  exact (((isSimplexPseudodesign_iff d t X).mp h).2.2 P hP)

/-- Every simplex $t$-design is a nonempty multiset. -/
theorem IsSimplexDesign.ne_zero {d t : ℕ}
    {X : Multiset (EuclideanSpace ℝ (Fin d))} (h : IsSimplexDesign d t X) :
    X ≠ 0 := by
  exact (h.toPseudodesign.ne_zero)

/-- Every node of a simplex $t$-design lies in `Convex.probSimplex (Fin d)`. -/
theorem IsSimplexDesign.mem_probSimplex {d t : ℕ}
    {X : Multiset (EuclideanSpace ℝ (Fin d))} (h : IsSimplexDesign d t X)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ X) :
    p ∈ Convex.probSimplex (Fin d) := by
  exact (((isSimplexDesign_iff d t X).mp h).2 p hp)

/-- Exact quadrature identity for a simplex $t$-design on polynomials of total degree at
most $t$. -/
theorem IsSimplexDesign.integral_eq {d t : ℕ}
    {X : Multiset (EuclideanSpace ℝ (Fin d))} (h : IsSimplexDesign d t X)
    {P : MvPolynomial (Fin d) ℝ} (hP : P.totalDegree ≤ t) :
    (X.card : ℝ)⁻¹ * (X.map (simplexEval P)).sum =
      ∫ y, simplexEval P y ∂(simplexProbMeasure d) := by
  exact (h.toPseudodesign.integral_eq hP)

/-- Every simplex $t$-pseudodesign has strictly positive cardinality. -/
theorem IsSimplexPseudodesign.card_pos {d t : ℕ}
    {X : Multiset (EuclideanSpace ℝ (Fin d))} (h : IsSimplexPseudodesign d t X) :
    0 < X.card := by
  exact (Multiset.card_pos.mpr h.ne_zero)

/-- Every simplex $t$-design has strictly positive cardinality. -/
theorem IsSimplexDesign.card_pos {d t : ℕ}
    {X : Multiset (EuclideanSpace ℝ (Fin d))} (h : IsSimplexDesign d t X) :
    0 < X.card := by
  exact (h.toPseudodesign.card_pos)

/-- Degree monotonicity for simplex pseudodesigns: if $t_1 \le t_2$, every simplex
$t_2$-pseudodesign is a simplex $t_1$-pseudodesign. -/
theorem IsSimplexPseudodesign.mono {d t₁ t₂ : ℕ}
    {X : Multiset (EuclideanSpace ℝ (Fin d))} (h : IsSimplexPseudodesign d t₂ X)
    (hle : t₁ ≤ t₂) : IsSimplexPseudodesign d t₁ X := by
  rw [isSimplexPseudodesign_iff] at h ⊢
  exact ⟨h.1, h.2.1, fun P hP ↦ h.2.2 P (hP.trans hle)⟩

/-- Degree monotonicity for simplex designs: if $t_1 \le t_2$, every simplex $t_2$-design is a
simplex $t_1$-design. -/
theorem IsSimplexDesign.mono {d t₁ t₂ : ℕ}
    {X : Multiset (EuclideanSpace ℝ (Fin d))} (h : IsSimplexDesign d t₂ X)
    (hle : t₁ ≤ t₂) : IsSimplexDesign d t₁ X := by
  rw [isSimplexDesign_iff] at h ⊢
  exact ⟨h.1.mono hle, h.2⟩

/-- Any nonempty multiset of points on `Convex.simplexHyperplane (Fin d)` is a simplex
$0$-pseudodesign. -/
theorem isSimplexPseudodesign_zero {d : ℕ} {X : Multiset (EuclideanSpace ℝ (Fin d))}
    (hX : X ≠ 0) (hmem : ∀ p ∈ X, p ∈ Convex.simplexHyperplane (Fin d)) :
    IsSimplexPseudodesign d 0 X := by
  obtain ⟨p₀, hp₀⟩ := Multiset.exists_mem_of_ne_zero hX
  have hd : 1 ≤ d := by
    by_contra hd0
    have hz : d = 0 := by omega
    subst hz
    have hsum := Convex.mem_simplexHyperplane_iff.mp (hmem p₀ hp₀)
    simp at hsum
  have hprob : IsProbabilityMeasure (simplexProbMeasure d) :=
    isProbabilityMeasure_simplexProbMeasure_of_pos hd
  rw [isSimplexPseudodesign_iff]
  refine ⟨hX, hmem, fun P hP ↦ ?_⟩
  have hP_eq : P = C (P.coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP)
  have hcard_ne : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hX).ne'
  rw [hP_eq]
  have hmap : X.map (simplexEval (C (P.coeff 0) : MvPolynomial (Fin d) ℝ)) =
      Multiset.replicate X.card (P.coeff 0) := by
    have hfn : (simplexEval (C (P.coeff 0) : MvPolynomial (Fin d) ℝ)) = fun _ ↦ P.coeff 0 := by
      ext x
      exact simplexEval_C (P.coeff 0) x
    rw [hfn, Multiset.map_const']
  rw [hmap, Multiset.sum_replicate, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
  simp [integral_const]

/-- Any nonempty multiset of points in `Convex.probSimplex (Fin d)` is a simplex $0$-design. -/
theorem isSimplexDesign_zero {d : ℕ} {X : Multiset (EuclideanSpace ℝ (Fin d))}
    (hX : X ≠ 0) (hmem : ∀ p ∈ X, p ∈ Convex.probSimplex (Fin d)) :
    IsSimplexDesign d 0 X := by
  exact ((isSimplexDesign_iff d 0 X).mpr
    ⟨isSimplexPseudodesign_zero hX fun p hp ↦
      Convex.probSimplex_subset_simplexHyperplane (Fin d) (hmem p hp), hmem⟩)

private lemma multiset_sum_map_add {α : Type*} (X : Multiset α) (f g : α → ℝ) :
    (X.map fun x ↦ f x + g x).sum = (X.map f).sum + (X.map g).sum := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a X ih =>
    simp [ih]
    ring

private lemma multiset_sum_map_mul_left {α : Type*} (X : Multiset α) (c : ℝ) (f : α → ℝ) :
    (X.map fun x ↦ c * f x).sum = c * (X.map f).sum := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a X ih =>
    simp [ih]
    ring

private lemma multiset_sum_map_finsetSum {α ι : Type*} (X : Multiset α) (s : Finset ι)
    (f : ι → α → ℝ) :
    (X.map fun x ↦ ∑ k ∈ s, f k x).sum = ∑ k ∈ s, (X.map (f k)).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [multiset_sum_map_add, ih]

/-- Monomial basis characterization of `PaperLib.Quadrature.IsSimplexPseudodesign`. -/
theorem isSimplexPseudodesign_iff_forall_monomial (d t : ℕ)
    (X : Multiset (EuclideanSpace ℝ (Fin d))) :
    IsSimplexPseudodesign d t X ↔
      X ≠ 0 ∧ (∀ p ∈ X, p ∈ Convex.simplexHyperplane (Fin d)) ∧
        ∀ k : Fin d →₀ ℕ, ∑ i, k i ≤ t →
          (X.card : ℝ)⁻¹ * (X.map (simplexEval (monomial k 1))).sum =
            ∫ y, simplexEval (monomial k 1) y ∂(simplexProbMeasure d) := by
  rw [isSimplexPseudodesign_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun k hk ↦ h3 (monomial k 1) ?_⟩, ?_⟩
  · refine (totalDegree_monomial_le k (1 : ℝ)).trans ?_
    rw [Function.id_def, Finsupp.sum_fintype k _ (fun _ ↦ rfl)]
    exact hk
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun P hP ↦ ?_⟩
    have hP_eval : simplexEval P =
        fun x ↦ ∑ k ∈ P.support, P.coeff k * simplexEval (monomial k 1) x := by
      ext x
      conv_lhs => rw [P.as_sum, simplexEval_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [simplexEval_monomial, simplexEval_monomial, one_mul]
    rw [hP_eval, multiset_sum_map_finsetSum, Finset.mul_sum,
      integral_finsetSum P.support fun k _ ↦ (integrable_simplexEval d (monomial k 1)).const_mul _]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_deg : ∑ i : Fin d, k i ≤ t := by
      have hle := (le_totalDegree hk).trans hP
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle
    rw [multiset_sum_map_mul_left, integral_const_mul, ← h3 k hk_deg]
    ring

/-- Multivariate Beta characterization of `PaperLib.Quadrature.IsSimplexPseudodesign` for
$d \ge 1$. -/
theorem isSimplexPseudodesign_iff_forall_multiBeta {d : ℕ} (hd : 1 ≤ d) (t : ℕ)
    (X : Multiset (EuclideanSpace ℝ (Fin d))) :
    IsSimplexPseudodesign d t X ↔
      X ≠ 0 ∧ (∀ p ∈ X, p ∈ Convex.simplexHyperplane (Fin d)) ∧
        ∀ k : Fin d → ℕ, ∑ i, k i ≤ t →
          (X.card : ℝ)⁻¹ * (X.map (fun x ↦ ∏ i, x i ^ k i)).sum =
            ((d - 1).factorial : ℝ) * multiBeta (fun i ↦ (k i : ℝ) + 1) := by
  rw [isSimplexPseudodesign_iff_forall_monomial]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun k hk ↦ ?_⟩
    let kf : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm k
    have hkf : ∀ i, kf i = k i := fun i ↦ rfl
    have hsum : ∑ i, kf i ≤ t := by simpa only [hkf] using hk
    have hmon := h3 kf hsum
    have hmap_eq : simplexEval (monomial kf 1) =
        fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i, x i ^ k i := by
      ext x
      rw [simplexEval_monomial, one_mul]
      simp [hkf]
    rw [hmap_eq] at hmon
    rw [hmon, integral_simplexEval_prod_pow hd k]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun k hk ↦ ?_⟩
    have hmap_eq : simplexEval (monomial k 1) =
        fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i, x i ^ k i := by
      ext x
      rw [simplexEval_monomial, one_mul]
    rw [hmap_eq, h3 (fun i ↦ k i) hk, integral_simplexEval_prod_pow hd (fun i ↦ k i)]

/-- Monomial basis characterization of `PaperLib.Quadrature.IsSimplexDesign`. -/
theorem isSimplexDesign_iff_forall_monomial (d t : ℕ)
    (X : Multiset (EuclideanSpace ℝ (Fin d))) :
    IsSimplexDesign d t X ↔
      X ≠ 0 ∧ (∀ p ∈ X, p ∈ Convex.probSimplex (Fin d)) ∧
        ∀ k : Fin d →₀ ℕ, ∑ i, k i ≤ t →
          (X.card : ℝ)⁻¹ * (X.map (simplexEval (monomial k 1))).sum =
            ∫ y, simplexEval (monomial k 1) y ∂(simplexProbMeasure d) := by
  rw [isSimplexDesign_iff, isSimplexPseudodesign_iff_forall_monomial]
  refine ⟨fun ⟨⟨h1, _, h3⟩, h4⟩ ↦ ⟨h1, h4, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  exact ⟨⟨h1, fun p hp ↦ Convex.probSimplex_subset_simplexHyperplane (Fin d) (h2 p hp), h3⟩, h2⟩

/-- Multivariate Beta characterization of `PaperLib.Quadrature.IsSimplexDesign` for $d \ge 1$. -/
theorem isSimplexDesign_iff_forall_multiBeta {d : ℕ} (hd : 1 ≤ d) (t : ℕ)
    (X : Multiset (EuclideanSpace ℝ (Fin d))) :
    IsSimplexDesign d t X ↔
      X ≠ 0 ∧ (∀ p ∈ X, p ∈ Convex.probSimplex (Fin d)) ∧
        ∀ k : Fin d → ℕ, ∑ i, k i ≤ t →
          (X.card : ℝ)⁻¹ * (X.map (fun x ↦ ∏ i, x i ^ k i)).sum =
            ((d - 1).factorial : ℝ) * multiBeta (fun i ↦ (k i : ℝ) + 1) := by
  rw [isSimplexDesign_iff, isSimplexPseudodesign_iff_forall_multiBeta hd]
  refine ⟨fun ⟨⟨h1, _, h3⟩, h4⟩ ↦ ⟨h1, h4, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  exact ⟨⟨h1, fun p hp ↦ Convex.probSimplex_subset_simplexHyperplane (Fin d) (h2 p hp), h3⟩, h2⟩

/-- Characterization of `PaperLib.Quadrature.IsSimplexPseudodesign` on a `Finset` of nodes. -/
theorem isSimplexPseudodesign_finset_iff (d t : ℕ)
    (s : Finset (EuclideanSpace ℝ (Fin d))) :
    IsSimplexPseudodesign d t s.val ↔
      s.Nonempty ∧ (∀ p ∈ s, p ∈ Convex.simplexHyperplane (Fin d)) ∧
        ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ t →
          (s.card : ℝ)⁻¹ * ∑ p ∈ s, simplexEval P p =
            ∫ y, simplexEval P y ∂(simplexProbMeasure d) := by
  rw [isSimplexPseudodesign_iff, Finset.nonempty_iff_ne_empty, ne_eq, Finset.val_eq_zero]
  rfl

/-- Characterization of `PaperLib.Quadrature.IsSimplexDesign` on a `Finset` of nodes. -/
theorem isSimplexDesign_finset_iff (d t : ℕ)
    (s : Finset (EuclideanSpace ℝ (Fin d))) :
    IsSimplexDesign d t s.val ↔
      s.Nonempty ∧ (∀ p ∈ s, p ∈ Convex.probSimplex (Fin d)) ∧
        ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ t →
          (s.card : ℝ)⁻¹ * ∑ p ∈ s, simplexEval P p =
            ∫ y, simplexEval P y ∂(simplexProbMeasure d) := by
  rw [isSimplexDesign_iff', Finset.nonempty_iff_ne_empty, ne_eq, Finset.val_eq_zero]
  rfl

private lemma fin_multiset_map_ne_zero {α : Type*} {N : ℕ} (x : Fin N → α) :
    Finset.univ.val.map x ≠ 0 ↔ 1 ≤ N := by
  rw [ne_eq, Multiset.map_eq_zero, Finset.val_eq_zero, Finset.univ_eq_empty_iff,
    Fin.isEmpty_iff]
  omega

private lemma fin_multiset_map_forall_mem {α : Type*} {N : ℕ} (x : Fin N → α) (S : Set α) :
    (∀ p ∈ Finset.univ.val.map x, p ∈ S) ↔ ∀ i, x i ∈ S := by
  simp only [Multiset.mem_map]
  exact ⟨fun h i ↦ h (x i) ⟨i, Finset.mem_univ i, rfl⟩, fun h _ ⟨i, _, hi⟩ ↦ hi ▸ h i⟩

/-- Characterization of `PaperLib.Quadrature.IsSimplexPseudodesign` on an indexed `Fin N` node
tuple. -/
theorem isSimplexPseudodesign_fin_iff (d t N : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsSimplexPseudodesign d t (Finset.univ.val.map x) ↔
      1 ≤ N ∧ (∀ i, x i ∈ Convex.simplexHyperplane (Fin d)) ∧
        ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ t →
          (N : ℝ)⁻¹ * ∑ i : Fin N, simplexEval P (x i) =
            ∫ y, simplexEval P y ∂(simplexProbMeasure d) := by
  rw [isSimplexPseudodesign_iff]
  have hcard : (Finset.univ.val.map x).card = N := by simp
  have hsum (P : MvPolynomial (Fin d) ℝ) :
      ((Finset.univ.val.map x).map (simplexEval P)).sum = ∑ i : Fin N, simplexEval P (x i) := by
    rw [Multiset.map_map]
    rfl
  simp only [fin_multiset_map_ne_zero, fin_multiset_map_forall_mem, hcard, hsum]

/-- Characterization of `PaperLib.Quadrature.IsSimplexDesign` on an indexed `Fin N` node tuple. -/
theorem isSimplexDesign_fin_iff (d t N : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsSimplexDesign d t (Finset.univ.val.map x) ↔
      1 ≤ N ∧ (∀ i, x i ∈ Convex.probSimplex (Fin d)) ∧
        ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ t →
          (N : ℝ)⁻¹ * ∑ i : Fin N, simplexEval P (x i) =
            ∫ y, simplexEval P y ∂(simplexProbMeasure d) := by
  rw [isSimplexDesign_iff, isSimplexPseudodesign_fin_iff, fin_multiset_map_forall_mem]
  refine ⟨fun ⟨⟨h1, _, h3⟩, h4⟩ ↦ ⟨h1, h4, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  exact ⟨⟨h1, fun i ↦ Convex.probSimplex_subset_simplexHyperplane (Fin d) (h2 i), h3⟩, h2⟩

/-- Multivariate Beta characterization of `PaperLib.Quadrature.IsSimplexPseudodesign` on a
`Fin N` node tuple for $d \ge 1$. -/
theorem isSimplexPseudodesign_fin_iff_forall_multiBeta {d : ℕ} (hd : 1 ≤ d) (t N : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsSimplexPseudodesign d t (Finset.univ.val.map x) ↔
      1 ≤ N ∧ (∀ i, x i ∈ Convex.simplexHyperplane (Fin d)) ∧
        ∀ k : Fin d → ℕ, ∑ i, k i ≤ t →
          (N : ℝ)⁻¹ * ∑ j : Fin N, ∏ i, x j i ^ k i =
            ((d - 1).factorial : ℝ) * multiBeta (fun i ↦ (k i : ℝ) + 1) := by
  rw [isSimplexPseudodesign_iff_forall_multiBeta hd]
  have hcard : (Finset.univ.val.map x).card = N := by simp
  have hsum (k : Fin d → ℕ) :
      ((Finset.univ.val.map x).map fun y ↦ ∏ i, y i ^ k i).sum =
        ∑ j : Fin N, ∏ i, x j i ^ k i := by
    rw [Multiset.map_map]
    rfl
  simp only [fin_multiset_map_ne_zero, fin_multiset_map_forall_mem, hcard, hsum]

/-- Multivariate Beta characterization of `PaperLib.Quadrature.IsSimplexDesign` on a `Fin N` node
tuple for $d \ge 1$. -/
theorem isSimplexDesign_fin_iff_forall_multiBeta {d : ℕ} (hd : 1 ≤ d) (t N : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsSimplexDesign d t (Finset.univ.val.map x) ↔
      1 ≤ N ∧ (∀ i, x i ∈ Convex.probSimplex (Fin d)) ∧
        ∀ k : Fin d → ℕ, ∑ i, k i ≤ t →
          (N : ℝ)⁻¹ * ∑ j : Fin N, ∏ i, x j i ^ k i =
            ((d - 1).factorial : ℝ) * multiBeta (fun i ↦ (k i : ℝ) + 1) := by
  rw [isSimplexDesign_iff, isSimplexPseudodesign_fin_iff_forall_multiBeta hd,
    fin_multiset_map_forall_mem]
  refine ⟨fun ⟨⟨h1, _, h3⟩, h4⟩ ↦ ⟨h1, h4, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  exact ⟨⟨h1, fun i ↦ Convex.probSimplex_subset_simplexHyperplane (Fin d) (h2 i), h3⟩, h2⟩

/-! ### 4. Barycenter Base Case ($t = 1$) and Sharpness Witness ($t = 2$) -/

/-- Positive base-case witness: for every $d \ge 1$, the singleton multiset at the canonical
barycenter `{Convex.simplexBarycenter (Fin d)}` is a simplex $1$-design. -/
theorem isSimplexDesign_singleton_simplexBarycenter_one {d : ℕ} (hd : 1 ≤ d) :
    IsSimplexDesign d 1 {Convex.simplexBarycenter (Fin d)} := by
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [isSimplexDesign_iff_forall_multiBeta hd]
  refine ⟨Multiset.singleton_ne_zero _, ?_, fun k hk ↦ ?_⟩
  · intro p hp
    rw [Multiset.mem_singleton] at hp
    subst hp
    exact Convex.simplexBarycenter_mem_probSimplex
  · rw [multiBeta_natCast_add_one hd k]
    simp only [Multiset.card_singleton, Nat.cast_one, inv_one, one_mul,
      Multiset.map_singleton, Multiset.sum_singleton]
    have hsum_cases : ∑ i, k i = 0 ∨ ∑ i, k i = 1 := by omega
    rcases hsum_cases with h0 | h1
    · have hk0 : ∀ i, k i = 0 := fun i ↦
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)).trans h0.le)
      simp only [hk0, pow_zero, Finset.prod_const_one, Nat.factorial_zero, Nat.cast_one,
        Finset.sum_const_zero, add_zero, mul_one]
      exact (div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).symm
    · have hne0 : ∃ i₀ : Fin d, k i₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        simp [hall] at h1
      obtain ⟨i₀, hi₀_ne⟩ := hne0
      have hi₀_le : k i₀ ≤ 1 := h1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i₀)
      have hi₀ : k i₀ = 1 := by omega
      have hk_other : ∀ j : Fin d, j ≠ i₀ → k j = 0 := by
        intro j hj
        have hadd : k i₀ + k j ≤ ∑ i, k i := by
          have := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i₀)
          have hj_le : k j ≤ ∑ i ∈ Finset.univ.erase i₀, k i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
          omega
        omega
      have hprod_lhs : (∏ i : Fin d, (Convex.simplexBarycenter (Fin d) i) ^ k i) = (d : ℝ)⁻¹ := by
        have hsplit := (Finset.mul_prod_erase Finset.univ
          (fun i ↦ (Convex.simplexBarycenter (Fin d) i) ^ k i) (Finset.mem_univ i₀)).symm
        have hrest : ∏ j ∈ Finset.univ.erase i₀, (Convex.simplexBarycenter (Fin d) j) ^ k j = 1 :=
          Finset.prod_eq_one fun j hj ↦ by
            rw [hk_other j (Finset.ne_of_mem_erase hj), pow_zero]
        rw [hsplit, hrest, mul_one, hi₀, pow_one, Convex.simplexBarycenter_apply,
          Fintype.card_fin]
      have hprod_fact : (∏ i : Fin d, ((k i).factorial : ℝ)) = 1 := by
        have hsplit := (Finset.mul_prod_erase Finset.univ
          (fun i ↦ ((k i).factorial : ℝ)) (Finset.mem_univ i₀)).symm
        have hrest : ∏ j ∈ Finset.univ.erase i₀, ((k j).factorial : ℝ) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by
            rw [hk_other j (Finset.ne_of_mem_erase hj), Nat.factorial_zero, Nat.cast_one]
        rw [hsplit, hrest, mul_one, hi₀, Nat.factorial_one, Nat.cast_one]
      rw [hprod_lhs, hprod_fact, mul_one, h1]
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have hfac_ne : (d'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hd_ne : ((d' : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hfac_ne, hd_ne]

/-- Sharpness witness: for every $d \ge 2$, the singleton `{Convex.simplexBarycenter (Fin d)}` is
not a simplex $2$-pseudodesign (hence not a simplex $2$-design), showing that the $t = 1$ bound in
`isSimplexDesign_singleton_simplexBarycenter_one` is sharp. -/
theorem not_isSimplexPseudodesign_singleton_simplexBarycenter_two {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsSimplexPseudodesign d 2 {Convex.simplexBarycenter (Fin d)} := by
  intro h
  rw [isSimplexPseudodesign_iff] at h
  let i₀ : Fin d := ⟨0, by omega⟩
  have hdeg : (X i₀ ^ 2 : MvPolynomial (Fin d) ℝ).totalDegree ≤ 2 := by
    rw [totalDegree_X_pow]
  have heq := h.2.2 (X i₀ ^ 2) hdeg
  have heval_lhs :
      (({Convex.simplexBarycenter (Fin d)} : Multiset (EuclideanSpace ℝ (Fin d))).card : ℝ)⁻¹ *
        (({Convex.simplexBarycenter (Fin d)} : Multiset (EuclideanSpace ℝ (Fin d))).map
          (simplexEval (X i₀ ^ 2))).sum = ((d : ℝ)⁻¹) ^ 2 := by
    simp [simplexEval_apply, Convex.simplexBarycenter_apply, Fintype.card_fin]
  have heval_rhs : ∫ y, simplexEval (X i₀ ^ 2) y ∂(simplexProbMeasure d) =
      (((d + 1).choose 2 : ℝ))⁻¹ := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ simplexEval (X i₀ ^ 2) y) =
        fun y ↦ y i₀ ^ 2 := by
      ext y
      simp [simplexEval_apply]
    rw [hfun, integral_simplexEval_X_pow_eq_inv_choose (by omega) i₀ 2]
    congr 2
  rw [heval_lhs, heval_rhs] at heq
  have hmul : ((d + 1).choose 2 : ℝ) = (d : ℝ) ^ 2 := by
    have hinv : (((d + 1).choose 2 : ℝ))⁻¹ = ((d : ℝ) ^ 2)⁻¹ := by
      simpa [inv_pow] using heq.symm
    exact inv_injective hinv
  have hchoose_nat : (d + 1).choose 2 * 2 = (d + 1) * d := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hdiv : 2 ∣ (d + 1) * d := Nat.even_mul_pred_self (d + 1) |>.two_dvd
    exact Nat.div_mul_cancel hdiv
  have hchoose_real : ((d + 1).choose 2 : ℝ) * 2 = ((d : ℝ) + 1) * (d : ℝ) := by
    exact_mod_cast hchoose_nat
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [hmul, hchoose_real, hd2]

/-! ### 5. Simplex Pseudodesign Falling-Factorial Size Conjecture -/

/-- **Simplex pseudodesign falling-factorial size conjecture** (Czartowski, 2025): for every
ambient dimension $d \ge 1$ and every degree $t$ with $1 \le t \le d$, there exists a finite set
$X \subset \widetilde{\Delta}^{d-1}$ of cardinality $d! / (d - t + 1)!$ whose unweighted empirical
measure is a simplex $t$-pseudodesign for `simplexProbMeasure d`. -/
def SimplexPseudodesignSizeConjecture : Prop :=
  ∀ d t : ℕ, 1 ≤ t → t ≤ d →
    ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
      X.card = d.factorial / (d - t + 1).factorial ∧ IsSimplexPseudodesign d t X.val

/-- Definitional unfolding of `PaperLib.Quadrature.SimplexPseudodesignSizeConjecture`. -/
theorem simplexPseudodesignSizeConjecture_def :
    SimplexPseudodesignSizeConjecture =
      (∀ d t : ℕ, 1 ≤ t → t ≤ d →
        ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
          X.card = d.factorial / (d - t + 1).factorial ∧ IsSimplexPseudodesign d t X.val) := by
  exact (rfl)

/-- Equivalence characterization of `PaperLib.Quadrature.SimplexPseudodesignSizeConjecture`. -/
@[grind =]
theorem simplexPseudodesignSizeConjecture_iff :
    SimplexPseudodesignSizeConjecture ↔
      ∀ d t : ℕ, 1 ≤ t → t ≤ d →
        ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
          X.card = d.factorial / (d - t + 1).factorial ∧ IsSimplexPseudodesign d t X.val := by
  exact (Iff.rfl)

/-- Instantiation of `PaperLib.Quadrature.SimplexPseudodesignSizeConjecture` at fixed dimension
$d$ and degree $1 \le t \le d$. -/
theorem SimplexPseudodesignSizeConjecture.exists_finset
    (h : SimplexPseudodesignSizeConjecture) {d t : ℕ} (ht1 : 1 ≤ t) (htd : t ≤ d) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
      X.card = d.factorial / (d - t + 1).factorial ∧ IsSimplexPseudodesign d t X.val := by
  exact (h d t ht1 htd)

end PaperLib.Quadrature

end
