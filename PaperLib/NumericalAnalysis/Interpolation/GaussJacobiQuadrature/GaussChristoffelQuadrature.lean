module

public import PaperLib.Analysis.Polynomial.ChristoffelDarbouxZeros.ChristoffelDarbouxInterlacing
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import TauCeti.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Order.IntermediateValue

/-!
# Gauss–Christoffel Quadrature, Markov Remainder, Stieltjes Bounds, and Szegő Convergence

Gauss–Christoffel quadrature for a positive-definite real moment functional $L \colon \mathbb{R}[X]
\to \mathbb{R}$ and compactly supported finite Borel measures on $\mathbb{R}$, using standard Lean
axioms.

## Main declarations

* `gaussLagrangeBasis`, `gaussWeight`, `gaussQuadrature`, `gaussWeight_eq_christoffelFunction`,
  `gaussQuadrature_positiveWeights_exactDeg`: Gauss nodes, positive weights, Christoffel identity,
  exactness for degree $< 2n$, and sharpness at degree $2n$.
* `gaussHermiteBasisA`, `gaussHermiteBasisB`, `gaussHermiteInterpolant`,
  `exists_iteratedDeriv_eq_zero_Ioo`, `gaussHermiteInterpolant_error`,
  `gaussQuadrature_markov_remainder`: Hermite interpolation, iterated Rolle, and Markov remainder.
* `chebyshevMarkovStieltjes_Iic_le`, `chebyshevMarkovStieltjes_le_Iio`,
  `chebyshevMarkovStieltjes_Icc_le`, `chebyshevMarkovStieltjes_le_Ioo`: Stieltjes mass bounds.
* `tendsto_gaussQuadrature_of_continuousOn`: Szegő–Weierstrass convergence for continuous functions.
* `legendre_gaussQuadrature_twoPoint_witness`: 2-point Gauss–Legendre non-vacuity witness.
-/

public section

namespace Analysis.FavardChristoffelGauss

open Polynomial MeasureTheory Finset
open scoped Topology

/-! ### Section 1: Lagrange Basis, Gauss Weights, Christoffel Identity & Exactness -/

/-- The `j`-th Lagrange basis polynomial at the `n` ordered orthogonal zeros `orthogZero L n`. -/
noncomputable def gaussLagrangeBasis (L : PositiveMomentFunctional) (n : ℕ) (j : Fin n) : ℝ[X] :=
  Lagrange.basis Finset.univ (orthogZero L n) j

/-- Definitional product expansion of `gaussLagrangeBasis`. -/
theorem gaussLagrangeBasis_def (L : PositiveMomentFunctional) (n : ℕ) (j : Fin n) :
    gaussLagrangeBasis L n j = ∏ k ∈ Finset.univ.erase j,
      C (orthogZero L n j - orthogZero L n k)⁻¹ * (X - C (orthogZero L n k)) := by rfl

/-- Every Lagrange basis polynomial at the Gauss nodes is nonzero. -/
theorem gaussLagrangeBasis_ne_zero (L : PositiveMomentFunctional) (n : ℕ) (j : Fin n) :
    gaussLagrangeBasis L n j ≠ 0 :=
  Lagrange.basis_ne_zero (injective_orthogZero L n).injOn (Finset.mem_univ j)

/-- A Gauss Lagrange basis polynomial evaluates to `1` at its own node. -/
@[simp, grind =]
theorem eval_gaussLagrangeBasis_self (L : PositiveMomentFunctional) (n : ℕ) (j : Fin n) :
    (gaussLagrangeBasis L n j).eval (orthogZero L n j) = 1 :=
  Lagrange.eval_basis_self (injective_orthogZero L n).injOn (Finset.mem_univ j)

/-- A Gauss Lagrange basis polynomial evaluates to `0` at every distinct node. -/
theorem eval_gaussLagrangeBasis_of_ne (L : PositiveMomentFunctional) {n : ℕ} {j k : Fin n}
    (hjk : j ≠ k) : (gaussLagrangeBasis L n j).eval (orthogZero L n k) = 0 :=
  Lagrange.eval_basis_of_ne hjk (Finset.mem_univ k)

/-- The natural degree of `gaussLagrangeBasis L n j` is `n - 1`. -/
theorem natDegree_gaussLagrangeBasis (L : PositiveMomentFunctional) (n : ℕ) (j : Fin n) :
    (gaussLagrangeBasis L n j).natDegree = n - 1 := by
  rw [gaussLagrangeBasis]
  simpa using Lagrange.natDegree_basis (injective_orthogZero L n).injOn (Finset.mem_univ j)

/-- Every Gauss Lagrange basis polynomial has degree strictly less than `n`. -/
theorem degree_gaussLagrangeBasis_lt (L : PositiveMomentFunctional) (n : ℕ) (j : Fin n) :
    (gaussLagrangeBasis L n j).degree < (n : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (gaussLagrangeBasis_ne_zero L n j),
    natDegree_gaussLagrangeBasis]
  exact WithBot.coe_lt_coe.mpr (Nat.sub_lt (Fin.pos j) Nat.zero_lt_one)

/-- The Gauss Lagrange basis polynomials form a partition of unity for `n ≥ 1`. -/
theorem sum_gaussLagrangeBasis (L : PositiveMomentFunctional) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j : Fin n, gaussLagrangeBasis L n j = 1 :=
  Lagrange.sum_basis (injective_orthogZero L n).injOn ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- The `j`-th Gauss–Christoffel quadrature weight associated with `L` and `n` nodes. -/
noncomputable def gaussWeight (L : PositiveMomentFunctional) (n : ℕ) (j : Fin n) : ℝ :=
  L (gaussLagrangeBasis L n j)

/-- Definitional expansion of `gaussWeight`. -/
theorem gaussWeight_def (L : PositiveMomentFunctional) (n : ℕ) (j : Fin n) :
    gaussWeight L n j = L (gaussLagrangeBasis L n j) := by rfl

/-- The `n`-point Gauss–Christoffel quadrature functional applied to `f : ℝ → ℝ`. -/
noncomputable def gaussQuadrature (L : PositiveMomentFunctional) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ j : Fin n, gaussWeight L n j * f (orthogZero L n j)

/-- Definitional expansion of `gaussQuadrature`. -/
theorem gaussQuadrature_def (L : PositiveMomentFunctional) (n : ℕ) (f : ℝ → ℝ) :
    gaussQuadrature L n f = ∑ j : Fin n, gaussWeight L n j * f (orthogZero L n j) := by rfl

/-- Additivity of `gaussQuadrature`. -/
theorem gaussQuadrature_add (L : PositiveMomentFunctional) (n : ℕ) (f g : ℝ → ℝ) :
    gaussQuadrature L n (fun x ↦ f x + g x) = gaussQuadrature L n f + gaussQuadrature L n g := by
  simp only [gaussQuadrature_def, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `gaussQuadrature`. -/
theorem gaussQuadrature_sub (L : PositiveMomentFunctional) (n : ℕ) (f g : ℝ → ℝ) :
    gaussQuadrature L n (fun x ↦ f x - g x) = gaussQuadrature L n f - gaussQuadrature L n g := by
  simp only [gaussQuadrature_def, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `gaussQuadrature`. -/
theorem gaussQuadrature_const_mul (L : PositiveMomentFunctional) (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    gaussQuadrature L n (fun x ↦ c * f x) = c * gaussQuadrature L n f := by
  simp only [gaussQuadrature_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma degree_sq_lt_two_mul {p : ℝ[X]} {n : ℕ} (hp : p ≠ 0) (hdeg : p.degree < n) :
    (p ^ 2).degree < ((2 * n : ℕ) : WithBot ℕ) := by
  have hnat : p.natDegree < n := by exact_mod_cast (Polynomial.degree_eq_natDegree hp ▸ hdeg)
  rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 hp), Polynomial.natDegree_pow]
  exact_mod_cast (by omega : 2 * p.natDegree < 2 * n)

/-- Exactness of `gaussQuadrature` on polynomials of degree `< 2 * n`. -/
theorem gaussQuadrature_exact_of_degree_lt (L : PositiveMomentFunctional) (n : ℕ) {p : ℝ[X]}
    (hdeg : p.degree < ((2 * n : ℕ) : WithBot ℕ)) :
    gaussQuadrature L n (fun x ↦ p.eval x) = L p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hp0 : p = 0 := by by_contra hne; simp [Polynomial.degree_eq_natDegree hne] at hdeg
    simp [gaussQuadrature_def, hp0]
  · set P := monicOrthogPoly L n; have hPmon : P.Monic := monicOrthogPoly_monic L n
    set q := p /ₘ P; set r := p %ₘ P
    have hdiv : r + P * q = p := Polynomial.modByMonic_add_div p P
    have hrdeg : r.degree < (n : WithBot ℕ) := by
      have hlt := Polynomial.degree_modByMonic_lt p hPmon
      rwa [Polynomial.degree_eq_natDegree hPmon.ne_zero, natDegree_monicOrthogPoly] at hlt
    have hqdeg : q.degree < (n : WithBot ℕ) := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hPq_deg : (P * q).degree < ((2 * n : ℕ) : WithBot ℕ) := by
          rw [eq_sub_of_add_eq' hdiv]; exact (Polynomial.degree_sub_le _ _).trans_lt
            (max_lt hdeg (hrdeg.trans_le (by exact_mod_cast (by omega : n ≤ 2 * n))))
        rw [mul_comm, hPmon.degree_mul, add_comm, Polynomial.degree_eq_natDegree hPmon.ne_zero,
          natDegree_monicOrthogPoly, Polynomial.degree_eq_natDegree hq0] at hPq_deg
        have hnat_lt : n + q.natDegree < 2 * n := by exact_mod_cast hPq_deg
        rw [Polynomial.degree_eq_natDegree hq0]; exact_mod_cast (by omega : q.natDegree < n)
    have hr_eq : r = Lagrange.interpolate Finset.univ (orthogZero L n)
        (fun j ↦ r.eval (orthogZero L n j)) :=
      Lagrange.eq_interpolate (injective_orthogZero L n).injOn (by simpa using hrdeg)
    have hr_nodes : ∀ j : Fin n, r.eval (orthogZero L n j) = p.eval (orthogZero L n j) := fun j ↦
      by have hde := congrArg (Polynomial.eval (orthogZero L n j)) hdiv
         rwa [Polynomial.eval_add, Polynomial.eval_mul, eval_monicOrthogPoly_orthogZero,
           zero_mul, add_zero] at hde
    have hLr : L r = gaussQuadrature L n (fun x ↦ p.eval x) := by
      conv_lhs => rw [hr_eq, Lagrange.interpolate_apply]
      rw [map_sum]; simp only [gaussQuadrature_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change L (C (r.eval (orthogZero L n j)) * gaussLagrangeBasis L n j) =
        gaussWeight L n j * p.eval (orthogZero L n j)
      rw [← Polynomial.smul_eq_C_mul, L.apply_smul, ← gaussWeight_def, hr_nodes j, mul_comm]
    conv_rhs => rw [← hdiv]
    rw [L.apply_add, apply_monicOrthogPoly_mul_eq_zero_of_degree_lt L hqdeg, add_zero, hLr]

/-- Each Gauss weight equals `L (ℓ_j ^ 2)`. -/
theorem gaussWeight_eq_apply_sq (L : PositiveMomentFunctional) (n : ℕ) (j : Fin n) :
    gaussWeight L n j = L (gaussLagrangeBasis L n j ^ 2) := by
  have hex := (gaussQuadrature_exact_of_degree_lt L n (degree_sq_lt_two_mul
    (gaussLagrangeBasis_ne_zero L n j) (degree_gaussLagrangeBasis_lt L n j))).symm
  rw [gaussQuadrature_def] at hex; rw [hex, Finset.sum_eq_single j]
  · simp [Polynomial.eval_pow]
  · intro k _ hkj; rw [Polynomial.eval_pow, eval_gaussLagrangeBasis_of_ne L hkj.symm]; norm_num
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Every Gauss weight is strictly positive. -/
theorem gaussWeight_pos (L : PositiveMomentFunctional) (n : ℕ) (j : Fin n) :
    0 < gaussWeight L n j := by
  rw [gaussWeight_eq_apply_sq]; exact L.apply_sq_pos (gaussLagrangeBasis_ne_zero L n j)

/-- The sum of the Gauss weights equals `L 1` whenever `n ≥ 1`. -/
theorem sum_gaussWeight (L : PositiveMomentFunctional) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j : Fin n, gaussWeight L n j = L 1 := by
  simp_rw [gaussWeight_def]; rw [← map_sum, sum_gaussLagrangeBasis L hn]

/-- For the moment functional induced by a finite measure `μ`, the Gauss weights sum to
`μ.real Set.univ`. -/
theorem sum_gaussWeight_ofMeasure (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hinf : (Measure.support μ).Infinite)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ j : Fin n, gaussWeight (PositiveMomentFunctional.ofMeasure μ hmom hinf) n j =
      μ.real Set.univ := by
  rw [sum_gaussWeight _ hn, PositiveMomentFunctional.ofMeasure_apply]; simp [smul_eq_mul]

/-- Value of `gaussQuadrature` on a constant function for `n ≥ 1`. -/
theorem gaussQuadrature_const (L : PositiveMomentFunctional) {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    gaussQuadrature L n (fun _ ↦ c) = c * L 1 := by
  simp only [gaussQuadrature_def, ← Finset.sum_mul, sum_gaussWeight L hn]; ring

/-- Monotonicity of `gaussQuadrature` under pointwise inequalities. -/
theorem gaussQuadrature_mono (L : PositiveMomentFunctional) (n : ℕ) {f g : ℝ → ℝ}
    (hfg : ∀ x : ℝ, f x ≤ g x) : gaussQuadrature L n f ≤ gaussQuadrature L n g :=
  Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hfg (orthogZero L n j)) (gaussWeight_pos L n j).le

/-- Each Gauss weight equals the Christoffel function evaluated at the corresponding node. -/
theorem gaussWeight_eq_christoffelFunction (L : PositiveMomentFunctional) (n : ℕ) (j : Fin n) :
    gaussWeight L n j = christoffelFunction L n (orthogZero L n j) := by
  have hn : 1 ≤ n := Fin.pos j
  have hle : christoffelFunction L n (orthogZero L n j) ≤ gaussWeight L n j :=
    (gaussWeight_eq_apply_sq L n j).symm ▸ christoffelFunction_le_apply_sq L hn (orthogZero L n j)
      (degree_gaussLagrangeBasis_lt L n j) (eval_gaussLagrangeBasis_self L n j)
  obtain ⟨P₀, hP₀deg, hP₀eval, hP₀val⟩ := christoffelFunction_attained L hn (orthogZero L n j)
  have hP₀_ne : P₀ ≠ 0 := fun h0 ↦ by simp [h0] at hP₀eval
  have hex : L (P₀ ^ 2) = ∑ k : Fin n, gaussWeight L n k * P₀.eval (orthogZero L n k) ^ 2 := by
    simpa [gaussQuadrature_def, Polynomial.eval_pow] using
      (gaussQuadrature_exact_of_degree_lt L n (degree_sq_lt_two_mul hP₀_ne hP₀deg)).symm
  have hge : gaussWeight L n j ≤ christoffelFunction L n (orthogZero L n j) := by
    rw [← hP₀val, hex]; simpa [hP₀eval] using Finset.single_le_sum (f := fun k : Fin n ↦
      gaussWeight L n k * P₀.eval (orthogZero L n k) ^ 2)
      (fun k _ ↦ mul_nonneg (gaussWeight_pos L n k).le (sq_nonneg _)) (Finset.mem_univ j)
  exact le_antisymm hge hle

/-- Explicit reciprocal-sum formula for each Gauss weight in terms of orthonormal polynomials. -/
theorem gaussWeight_eq_inv_sum_orthonormPoly_sq (L : PositiveMomentFunctional) (n : ℕ)
    (j : Fin n) :
    gaussWeight L n j =
      (∑ k ∈ Finset.range n, (orthonormPoly L k).eval (orthogZero L n j) ^ 2)⁻¹ := by
  rw [gaussWeight_eq_christoffelFunction, christoffelFunction_def, cdKernel_def]; simp_rw [← sq]

/-- `gaussQuadrature L n` vanishes on `(monicOrthogPoly L n) ^ 2`. -/
theorem gaussQuadrature_monicOrthogPoly_sq (L : PositiveMomentFunctional) (n : ℕ) :
    gaussQuadrature L n (fun x ↦ (monicOrthogPoly L n ^ 2).eval x) = 0 := by
  simp only [gaussQuadrature_def, Polynomial.eval_pow, eval_monicOrthogPoly_orthogZero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero]

/-- No `n`-point quadrature rule `(x, w)` can integrate all polynomials of degree `2 * n`
exactly against a positive-definite moment functional `L`. -/
theorem not_exact_quadrature_degree_two_mul (L : PositiveMomentFunctional) (n : ℕ)
    (x w : Fin n → ℝ) :
    ∃ p : ℝ[X], p.natDegree = 2 * n ∧ ∑ j : Fin n, w j * p.eval (x j) ≠ L p := by
  set q : ℝ[X] := ∏ j : Fin n, (X - C (x j))
  have hqmon : q.Monic := Polynomial.monic_prod_X_sub_C x Finset.univ
  have hqdeg : q.natDegree = n := by
    rw [show q = ∏ j : Fin n, (X - C (x j)) from rfl, Polynomial.natDegree_prod_of_monic
      Finset.univ (fun j ↦ X - C (x j)) (fun j _ ↦ Polynomial.monic_X_sub_C (x j))]; simp
  refine ⟨q ^ 2, by rw [Polynomial.natDegree_pow, hqdeg], ?_⟩
  rw [Finset.sum_eq_zero fun j _ ↦ by
    rw [Polynomial.eval_pow, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp)]; norm_num]
  exact ne_of_lt (L.apply_sq_pos hqmon.ne_zero)

/-- Combined Gauss–Christoffel quadrature theorem: strict positivity of weights, Christoffel
function identity, total mass, exactness for degrees `< 2 * n`, and sharpness at degree `2 * n`. -/
theorem gaussQuadrature_positiveWeights_exactDeg (L : PositiveMomentFunctional) {n : ℕ}
    (hn : 1 ≤ n) :
    (∀ j : Fin n, 0 < gaussWeight L n j) ∧
    (∀ j : Fin n, gaussWeight L n j = christoffelFunction L n (orthogZero L n j)) ∧
    (∑ j : Fin n, gaussWeight L n j = L 1) ∧
    (∀ p : ℝ[X], p.degree < ((2 * n : ℕ) : WithBot ℕ) →
      gaussQuadrature L n (fun x ↦ p.eval x) = L p) ∧
    (∃ p : ℝ[X], p.natDegree = 2 * n ∧
      gaussQuadrature L n (fun x ↦ p.eval x) ≠ L p) :=
  ⟨gaussWeight_pos L n, gaussWeight_eq_christoffelFunction L n, sum_gaussWeight L hn,
   fun _ hp ↦ gaussQuadrature_exact_of_degree_lt L n hp,
   not_exact_quadrature_degree_two_mul L n (orthogZero L n) (gaussWeight L n)⟩

/-! ### Section 2: Hermite Interpolation, Iterated Rolle, and Markov's Remainder -/

private noncomputable def lagrangeAt {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : ℝ[X] :=
  Lagrange.basis Finset.univ x j

private noncomputable def hermitePolyA {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : ℝ[X] :=
  (1 - C (2 * (lagrangeAt x j).derivative.eval (x j)) * (X - C (x j))) * lagrangeAt x j ^ 2

private noncomputable def hermitePolyB {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : ℝ[X] :=
  (X - C (x j)) * lagrangeAt x j ^ 2

private noncomputable def hermiteInterpPoly {n : ℕ} (x v dv : Fin n → ℝ) : ℝ[X] :=
  ∑ j : Fin n, (C (v j) * hermitePolyA x j + C (dv j) * hermitePolyB x j)

private lemma lagrangeAt_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (j : Fin n) :
    lagrangeAt x j ≠ 0 := Lagrange.basis_ne_zero hx.injOn (Finset.mem_univ j)

private lemma natDegree_lagrangeAt {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (j : Fin n) : (lagrangeAt x j).natDegree = n - 1 := by
  rw [lagrangeAt]; simpa using Lagrange.natDegree_basis hx.injOn (Finset.mem_univ j)

private lemma eval_lagrangeAt_self {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (j : Fin n) :
    (lagrangeAt x j).eval (x j) = 1 := Lagrange.eval_basis_self hx.injOn (Finset.mem_univ j)

private lemma eval_lagrangeAt_of_ne {n : ℕ} (x : Fin n → ℝ) {j k : Fin n} (hjk : j ≠ k) :
    (lagrangeAt x j).eval (x k) = 0 := Lagrange.eval_basis_of_ne hjk (Finset.mem_univ k)

private lemma degree_lagrangeAt_sq_le {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (j : Fin n) : (lagrangeAt x j ^ 2).degree ≤ ((2 * (n - 1) : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 (lagrangeAt_ne_zero hx j)),
    Polynomial.natDegree_pow, natDegree_lagrangeAt hx j]

private lemma degree_hermitePolyA_lt {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (j : Fin n) : (hermitePolyA x j).degree < ((2 * n : ℕ) : WithBot ℕ) := by
  have h1 := Fin.pos j
  have hlin : (1 - C (2 * (lagrangeAt x j).derivative.eval (x j)) * (X - C (x j))).degree ≤
      (1 : WithBot ℕ) := (Polynomial.degree_sub_le _ _).trans (max_le (by simp)
    ((Polynomial.degree_mul_le _ _).trans ((add_le_add Polynomial.degree_C_le
      (by rw [Polynomial.degree_X_sub_C])).trans_eq (zero_add 1))))
  exact (Polynomial.degree_mul_le _ _).trans_lt ((add_le_add hlin
    (degree_lagrangeAt_sq_le hx j)).trans_lt
      (by exact_mod_cast (by omega : 1 + 2 * (n - 1) < 2 * n)))

private lemma degree_hermitePolyB_lt {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (j : Fin n) : (hermitePolyB x j).degree < ((2 * n : ℕ) : WithBot ℕ) := by
  have h1 := Fin.pos j
  exact (Polynomial.degree_mul_le _ _).trans_lt (by
    rw [Polynomial.degree_X_sub_C]
    exact (add_le_add le_rfl (degree_lagrangeAt_sq_le hx j)).trans_lt
      (by exact_mod_cast (by omega : 1 + 2 * (n - 1) < 2 * n)))

private lemma degree_hermiteInterpPoly_lt {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (v dv : Fin n → ℝ) : (hermiteInterpPoly x v dv).degree < ((2 * n : ℕ) : WithBot ℕ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hermiteInterpPoly]
  · refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * n))).mpr fun j _ ↦
        (Polynomial.degree_add_le _ _).trans_lt (max_lt
          ((Polynomial.degree_mul_le _ _).trans_lt ((add_le_add Polynomial.degree_C_le
            le_rfl).trans_lt (by rw [zero_add]; exact degree_hermitePolyA_lt hx j)))
          ((Polynomial.degree_mul_le _ _).trans_lt ((add_le_add Polynomial.degree_C_le
            le_rfl).trans_lt (by rw [zero_add]; exact degree_hermitePolyB_lt hx j)))))

private lemma eval_hermitePolyA_self {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (j : Fin n) : (hermitePolyA x j).eval (x j) = 1 := by
  simp [hermitePolyA, eval_lagrangeAt_self hx j]

private lemma eval_hermitePolyA_of_ne {n : ℕ} (x : Fin n → ℝ) {j k : Fin n} (hjk : j ≠ k) :
    (hermitePolyA x j).eval (x k) = 0 := by simp [hermitePolyA, eval_lagrangeAt_of_ne x hjk]

private lemma eval_hermitePolyB {n : ℕ} (x : Fin n → ℝ) (j k : Fin n) :
    (hermitePolyB x j).eval (x k) = 0 := by
  by_cases hjk : j = k <;> simp [hermitePolyB, hjk, eval_lagrangeAt_of_ne]

private lemma derivative_hermitePolyB {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    (hermitePolyB x j).derivative = lagrangeAt x j ^ 2 +
      (X - C (x j)) * (C (2 : ℝ) * lagrangeAt x j * (lagrangeAt x j).derivative) := by
  simp only [hermitePolyB, Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
    Polynomial.derivative_pow, Nat.cast_ofNat]; ring

private lemma derivative_eval_hermitePolyA {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (j k : Fin n) : (hermitePolyA x j).derivative.eval (x k) = 0 := by
  set c : ℝ := 2 * (lagrangeAt x j).derivative.eval (x j)
  have hder : (hermitePolyA x j).derivative = (-C c) * lagrangeAt x j ^ 2 +
      (1 - C c * (X - C (x j))) * (C (2 : ℝ) * lagrangeAt x j * (lagrangeAt x j).derivative) := by
    change ((1 - C c * (X - C (x j))) * lagrangeAt x j ^ 2).derivative = _
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_C, zero_mul, Polynomial.derivative_X, sub_zero, mul_one, zero_add,
      Polynomial.derivative_pow, Nat.cast_ofNat]; ring
  rw [hder]; by_cases hjk : j = k
  · subst hjk; simp [c, eval_lagrangeAt_self hx j]
  · simp [eval_lagrangeAt_of_ne x hjk]

private lemma eval_hermiteInterpPoly {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (v dv : Fin n → ℝ) (k : Fin n) : (hermiteInterpPoly x v dv).eval (x k) = v k := by
  simp only [hermiteInterpPoly, ← coe_evalRingHom, map_sum]; rw [Finset.sum_eq_single k]
  · simp [eval_hermitePolyA_self hx k, eval_hermitePolyB]
  · intro j _ hjk; simp [eval_hermitePolyA_of_ne x hjk, eval_hermitePolyB]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma derivative_eval_hermiteInterpPoly {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (v dv : Fin n → ℝ) (k : Fin n) : (hermiteInterpPoly x v dv).derivative.eval (x k) = dv k := by
  simp only [hermiteInterpPoly, ← coe_evalRingHom, map_sum]; rw [Finset.sum_eq_single k]
  · simp [derivative_eval_hermitePolyA hx k k, derivative_hermitePolyB, eval_lagrangeAt_self hx k]
  · intro j _ hjk
    simp [derivative_eval_hermitePolyA hx j k, derivative_hermitePolyB, eval_lagrangeAt_of_ne x hjk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- First-kind Hermite basis polynomial `A_j` at the `n` Gauss nodes `orthogZero L n`. -/
noncomputable def gaussHermiteBasisA (L : PositiveMomentFunctional) (n : ℕ) (j : Fin n) : ℝ[X] :=
  hermitePolyA (orthogZero L n) j

/-- Definitional expansion of `gaussHermiteBasisA`. -/
theorem gaussHermiteBasisA_def (L : PositiveMomentFunctional) (n : ℕ) (j : Fin n) :
    gaussHermiteBasisA L n j =
      (1 - C (2 * (gaussLagrangeBasis L n j).derivative.eval (orthogZero L n j)) *
        (X - C (orthogZero L n j))) * gaussLagrangeBasis L n j ^ 2 := by rfl

/-- Second-kind Hermite basis polynomial `B_j` at the `n` Gauss nodes `orthogZero L n`. -/
noncomputable def gaussHermiteBasisB (L : PositiveMomentFunctional) (n : ℕ) (j : Fin n) : ℝ[X] :=
  hermitePolyB (orthogZero L n) j

/-- Definitional expansion of `gaussHermiteBasisB`. -/
theorem gaussHermiteBasisB_def (L : PositiveMomentFunctional) (n : ℕ) (j : Fin n) :
    gaussHermiteBasisB L n j = (X - C (orthogZero L n j)) * gaussLagrangeBasis L n j ^ 2 := by rfl

/-- Explicit Hermite interpolating polynomial of degree `< 2 * n` matching `f` and `deriv f`
at the `n` Gauss nodes `orthogZero L n`. -/
noncomputable def gaussHermiteInterpolant (L : PositiveMomentFunctional) (n : ℕ)
    (f : ℝ → ℝ) : ℝ[X] :=
  hermiteInterpPoly (orthogZero L n) (fun j ↦ f (orthogZero L n j))
    (fun j ↦ deriv f (orthogZero L n j))

/-- Definitional expansion of `gaussHermiteInterpolant`. -/
theorem gaussHermiteInterpolant_def (L : PositiveMomentFunctional) (n : ℕ) (f : ℝ → ℝ) :
    gaussHermiteInterpolant L n f =
      ∑ j : Fin n, (C (f (orthogZero L n j)) * gaussHermiteBasisA L n j +
        C (deriv f (orthogZero L n j)) * gaussHermiteBasisB L n j) := by rfl

/-- Degree bound for the Gauss–Hermite interpolant. -/
theorem degree_gaussHermiteInterpolant_lt (L : PositiveMomentFunctional) (n : ℕ) (f : ℝ → ℝ) :
    (gaussHermiteInterpolant L n f).degree < ((2 * n : ℕ) : WithBot ℕ) :=
  degree_hermiteInterpPoly_lt (injective_orthogZero L n) _ _

/-- Value interpolation property of `gaussHermiteInterpolant` at the Gauss nodes. -/
@[simp, grind =]
theorem eval_gaussHermiteInterpolant (L : PositiveMomentFunctional) (n : ℕ) (f : ℝ → ℝ)
    (j : Fin n) :
    (gaussHermiteInterpolant L n f).eval (orthogZero L n j) = f (orthogZero L n j) :=
  eval_hermiteInterpPoly (injective_orthogZero L n) _ _ j

/-- Derivative interpolation property of `gaussHermiteInterpolant` at the Gauss nodes. -/
@[simp, grind =]
theorem derivative_eval_gaussHermiteInterpolant (L : PositiveMomentFunctional) (n : ℕ)
    (f : ℝ → ℝ) (j : Fin n) :
    (gaussHermiteInterpolant L n f).derivative.eval (orthogZero L n j) =
      deriv f (orthogZero L n j) :=
  derivative_eval_hermiteInterpPoly (injective_orthogZero L n) _ _ j

private lemma continuousOn_iteratedDeriv_Ioo {g : ℝ → ℝ} {a b : ℝ} {m k : ℕ}
    (hg : ContDiffOn ℝ m g (Set.Ioo a b)) (hkm : k ≤ m) :
    ContinuousOn (iteratedDeriv k g) (Set.Ioo a b) :=
  (hg.continuousOn_iteratedDerivWithin (by exact_mod_cast hkm) isOpen_Ioo.uniqueDiffOn).congr
    fun _ hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm

/-- Iterated Rolle theorem on an open interval `Set.Ioo a b`: if `iteratedDeriv k g` vanishes at
at least `r + 1` points of `Set.Ioo a b` and `g` is `C^{k + r}` on `Set.Ioo a b`, then
`iteratedDeriv (k + r) g` vanishes at some point of `Set.Ioo a b`. -/
theorem exists_iteratedDeriv_eq_zero_Ioo {g : ℝ → ℝ} {a b : ℝ} :
    ∀ {r k : ℕ} (S : Finset ℝ),
      ContDiffOn ℝ ((k + r : ℕ) : WithTop ℕ∞) g (Set.Ioo a b) →
      (S : Set ℝ) ⊆ Set.Ioo a b → r + 1 ≤ S.card → (∀ x ∈ S, iteratedDeriv k g x = 0) →
      ∃ ξ ∈ Set.Ioo a b, iteratedDeriv (k + r) g ξ = 0
  | 0, k, S, _, hS, _, hzero =>
      let ⟨ξ, hξ⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      ⟨ξ, hS hξ, by simpa using hzero ξ hξ⟩
  | r + 1, k, S, hg, hS, hcard, hzero => by
      set m := S.card; set s : Fin m → ℝ := ⇑(S.orderEmbOfFin rfl)
      have hs_mem : ∀ i : Fin m, s i ∈ Set.Ioo a b := fun i ↦ hS (Finset.orderEmbOfFin_mem S rfl i)
      have hcont := continuousOn_iteratedDeriv_Ioo hg (by omega : k ≤ k + (r + 1))
      have hex : ∀ i : Fin (m - 1), ∃ c ∈ Set.Ioo (s ⟨i.1, by omega⟩) (s ⟨i.1 + 1, by omega⟩),
          iteratedDeriv (k + 1) g c = 0 := fun i ↦ by
        obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero
          ((S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
          (hcont.mono fun _ hz ↦ ⟨(hs_mem _).1.trans_le hz.1, hz.2.trans_lt (hs_mem _).2⟩)
          (by rw [hzero _ (Finset.orderEmbOfFin_mem S rfl _),
            hzero _ (Finset.orderEmbOfFin_mem S rfl _)])
        exact ⟨c, hc_mem, by simpa [iteratedDeriv_succ] using hc_deriv⟩
      choose c hc_mem hc_zero using hex
      have hc_mono : StrictMono c := fun i₁ i₂ hi ↦ lt_trans (lt_of_lt_of_le (hc_mem i₁).2
        ((S.orderEmbOfFin rfl).strictMono.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hi))))
        (hc_mem i₂).1
      set S' : Finset ℝ := Finset.univ.image c
      have hS'_sub : (S' : Set ℝ) ⊆ Set.Ioo a b := fun _ hz ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
        exact ⟨(hs_mem _).1.trans (hc_mem i).1, (hc_mem i).2.trans (hs_mem _).2⟩
      obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_iteratedDeriv_eq_zero_Ioo S'
        (by rwa [show (k + 1) + r = k + (r + 1) by omega]) hS'_sub
        (by rw [Finset.card_image_of_injective _ hc_mono.injective, Finset.card_fin]; omega)
        (fun _ hz ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hc_zero i)
      exact ⟨ξ, hξ_mem, by rwa [show k + (r + 1) = (k + 1) + r by omega]⟩

private lemma contDiff_eval_poly (p : ℝ[X]) (m : ℕ) :
    ContDiff ℝ (m : WithTop ℕ∞) (fun x : ℝ ↦ p.eval x) := Polynomial.contDiff_aeval p m

private lemma iteratedDeriv_monic_sq_eval {P : ℝ[X]} (hP : P.Monic) {n : ℕ} (hdeg : P.natDegree = n)
    (ξ : ℝ) : iteratedDeriv (2 * n) (fun x : ℝ ↦ P.eval x ^ 2) ξ = ((2 * n).factorial : ℝ) := by
  have hP2_deg : (P ^ 2).natDegree = 2 * n := by rw [Polynomial.natDegree_pow, hdeg]
  have hdiff_deg : (P ^ 2 - X ^ (2 * n)).degree < ((2 * n : ℕ) : WithBot ℕ) := by
    by_cases h0 : P ^ 2 - X ^ (2 * n) = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hle : (P ^ 2 - X ^ (2 * n)).natDegree ≤ 2 * n := (Polynomial.natDegree_sub_le _ _).trans
        (max_le (le_of_eq hP2_deg) (by rw [Polynomial.natDegree_X_pow]))
      have hlt : (P ^ 2 - X ^ (2 * n)).natDegree < 2 * n := lt_of_le_of_ne hle fun heq ↦ by
        have hne : (P ^ 2 - X ^ (2 * n)).coeff (P ^ 2 - X ^ (2 * n)).natDegree ≠ 0 := by
          rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
        rw [heq, Polynomial.coeff_sub, show (P ^ 2).coeff (2 * n) = 1 by
          simpa [hP2_deg] using (hP.pow 2).coeff_natDegree] at hne
        simp at hne
      rw [Polynomial.degree_eq_natDegree h0]; exact WithBot.coe_lt_coe.mpr hlt
  have hsub0 := Polynomial.iterate_derivative_eq_zero_of_degree_lt hdiff_deg
  rw [Polynomial.iterate_derivative_sub, sub_eq_zero] at hsub0
  rw [show (fun x : ℝ ↦ P.eval x ^ 2) = fun x : ℝ ↦ (P ^ 2).eval x from funext fun _ ↦ by simp,
    Polynomial.iteratedDeriv, hsub0, Polynomial.iterate_derivative_X_pow_eq_C_mul]
  simp [Nat.descFactorial_self]

/-- Pointwise Hermite interpolation error at `t ∈ Set.Icc a b` for `C^{2n}` functions. -/
theorem gaussHermiteInterpolant_error (L : PositiveMomentFunctional) {a b : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hx : ∀ j : Fin n, orthogZero L n j ∈ Set.Ioo a b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ((2 * n : ℕ) : WithTop ℕ∞) f (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Ioo a b,
      f t - (gaussHermiteInterpolant L n f).eval t =
        iteratedDeriv (2 * n) f ξ * (monicOrthogPoly L n).eval t ^ 2 /
          ((2 * n).factorial : ℝ) := by
  classical
  set P := monicOrthogPoly L n; set H := gaussHermiteInterpolant L n f
  by_cases hnode : ∃ j : Fin n, t = orthogZero L n j
  · obtain ⟨j, rfl⟩ := hnode
    exact ⟨orthogZero L n ⟨0, hn⟩, hx ⟨0, hn⟩, by
      simp [H, P, eval_gaussHermiteInterpolant, eval_monicOrthogPoly_orthogZero]⟩
  · push Not at hnode
    have hPt_ne : P.eval t ≠ 0 := fun h0 ↦ by
      obtain ⟨j, hj⟩ := (mem_roots_monicOrthogPoly_iff L n).mp
        ((Polynomial.mem_roots (monicOrthogPoly_ne_zero L n)).mpr h0)
      exact hnode j hj.symm
    set c : ℝ := (f t - H.eval t) / (P.eval t ^ 2)
    set g : ℝ → ℝ := fun x ↦ f x - H.eval x - c * P.eval x ^ 2
    have hg_Icc : ContinuousOn g (Set.Icc a b) :=
      (hf.continuousOn.sub H.continuousOn).sub (continuousOn_const.mul (P.continuousOn.pow 2))
    have hP2_oo : ContDiffOn ℝ ((2 * n : ℕ) : WithTop ℕ∞) (fun x ↦ c * P.eval x ^ 2)
        (Set.Ioo a b) :=
      (show (fun x ↦ c * P.eval x ^ 2) = fun x ↦ (C c * P ^ 2).eval x from funext fun _ ↦
        by simp) ▸ (contDiff_eval_poly (C c * P ^ 2) (2 * n)).contDiffOn
    have hg_Ioo : ContDiffOn ℝ ((2 * n : ℕ) : WithTop ℕ∞) g (Set.Ioo a b) :=
      ((hf.mono Set.Ioo_subset_Icc_self).sub (contDiff_eval_poly H (2 * n)).contDiffOn).sub hP2_oo
    have hderiv_node : ∀ j : Fin n, deriv g (orthogZero L n j) = 0 := fun j ↦ by
      set xj := orthogZero L n j
      have hf_diff : DifferentiableAt ℝ f xj :=
        (((hf.mono Set.Ioo_subset_Icc_self).differentiableOn
          (by exact_mod_cast (by omega : 2 * n ≠ 0))) xj (hx j)).differentiableAt
          (isOpen_Ioo.mem_nhds (hx j))
      have hP2_d : HasDerivAt (fun x ↦ c * P.eval x ^ 2) 0 xj := by
        simpa [P, xj, eval_monicOrthogPoly_orthogZero] using ((P.hasDerivAt xj).pow 2).const_mul c
      exact (((hf_diff.hasDerivAt.sub (H.hasDerivAt xj)).sub hP2_d).deriv).trans
        (by simp [H, xj, derivative_eval_gaussHermiteInterpolant])
    set Xnodes : Finset ℝ := Finset.univ.image (orthogZero L n); set T : Finset ℝ := insert t Xnodes
    have hT_card : T.card = n + 1 := by
      rw [Finset.card_insert_of_notMem (fun h ↦ let ⟨j, _, hj⟩ := Finset.mem_image.mp h
        ; hnode j hj.symm), Finset.card_image_of_injective _ (injective_orthogZero L n),
        Finset.card_fin]
    set u : Fin (n + 1) → ℝ := ⇑(T.orderEmbOfFin hT_card)
    have hu_prop : ∀ i : Fin (n + 1), u i ∈ Set.Icc a b ∧ g (u i) = 0 := fun i ↦ by
      rcases Finset.mem_insert.mp (Finset.orderEmbOfFin_mem T hT_card i) with heq | hmem
      · change u i = t at heq; rw [heq]
        exact ⟨ht, by simp only [g, c]; field_simp [pow_ne_zero 2 hPt_ne]; ring⟩
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        change orthogZero L n j = u i at hj; rw [← hj]
        exact ⟨Set.Ioo_subset_Icc_self (hx j),
          by simp [g, H, P, eval_gaussHermiteInterpolant, eval_monicOrthogPoly_orthogZero]⟩
    have hex_rolle : ∀ i : Fin n, ∃ y ∈ Set.Ioo (u i.castSucc) (u i.succ), deriv g y = 0 :=
      fun i ↦ exists_deriv_eq_zero ((T.orderEmbOfFin hT_card).strictMono Fin.castSucc_lt_succ)
        (hg_Icc.mono fun _ hz ↦ ⟨(hu_prop i.castSucc).1.1.trans hz.1,
          hz.2.trans (hu_prop i.succ).1.2⟩) (by rw [(hu_prop i.castSucc).2, (hu_prop i.succ).2])
    choose y hy_mem hy_deriv using hex_rolle
    have hy_mono : StrictMono y := fun i₁ i₂ hi ↦ lt_trans (lt_of_lt_of_le (hy_mem i₁).2
      ((T.orderEmbOfFin hT_card).strictMono.monotone hi)) (hy_mem i₂).1
    set Ynodes : Finset ℝ := Finset.univ.image y; set S : Finset ℝ := Ynodes ∪ Xnodes
    have hdisj : Disjoint Ynodes Xnodes := Finset.disjoint_left.mpr fun _ hzY hzX ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzY
      obtain ⟨k, hk⟩ : y i ∈ Set.range u := by
        rw [Finset.range_orderEmbOfFin T hT_card]; exact Finset.mem_insert_of_mem hzX
      rcases le_or_gt k i.castSucc with hki | hik
      · linarith [(T.orderEmbOfFin hT_card).strictMono.monotone hki, (hy_mem i).1, hk]
      · linarith [(T.orderEmbOfFin hT_card).strictMono.monotone (show i.succ ≤ k from hik),
          (hy_mem i).2, hk]
    have hS_sub : (S : Set ℝ) ⊆ Set.Ioo a b := fun _ hz ↦ by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hzY | hzX
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzY
        exact ⟨(hu_prop i.castSucc).1.1.trans_lt (hy_mem i).1,
          (hy_mem i).2.trans_le (hu_prop i.succ).1.2⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzX; exact hx j
    have hS_card : (2 * n - 1) + 1 ≤ S.card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hy_mono.injective,
        Finset.card_image_of_injective _ (injective_orthogZero L n), Finset.card_fin]; omega
    have hS_zero : ∀ z ∈ S, iteratedDeriv 1 g z = 0 := fun _ hz ↦ by
      rw [iteratedDeriv_one]; rcases Finset.mem_union.mp hz with hzY | hzX
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzY; exact hy_deriv i
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzX; exact hderiv_node j
    obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_iteratedDeriv_eq_zero_Ioo S
      (by rw [show 1 + (2 * n - 1) = 2 * n by omega]; exact hg_Ioo) hS_sub hS_card hS_zero
    have hξ_2n : iteratedDeriv (2 * n) g ξ = 0 := by
      rwa [show 1 + (2 * n - 1) = 2 * n by omega] at hξ_zero
    have hf_at := (hf.mono Set.Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds hξ_mem)
    have hH_at := (contDiff_eval_poly H (2 * n)).contDiffAt (x := ξ)
    have hP2_at := hP2_oo.contDiffAt (isOpen_Ioo.mem_nhds hξ_mem)
    have hg_expand : iteratedDeriv (2 * n) g ξ = iteratedDeriv (2 * n) f ξ -
        iteratedDeriv (2 * n) (fun x ↦ H.eval x) ξ -
        c * iteratedDeriv (2 * n) (fun x ↦ P.eval x ^ 2) ξ := by
      change iteratedDeriv (2 * n) ((fun x ↦ f x - H.eval x) - (fun x ↦ c * P.eval x ^ 2)) ξ = _
      rw [iteratedDeriv_sub (hf_at.sub hH_at) hP2_at]
      change iteratedDeriv (2 * n) (f - fun x ↦ H.eval x) ξ -
          iteratedDeriv (2 * n) (fun x ↦ c * P.eval x ^ 2) ξ = _
      rw [iteratedDeriv_sub hf_at hH_at, iteratedDeriv_const_mul_field c (fun x ↦ P.eval x ^ 2)]
    have hH_zero : iteratedDeriv (2 * n) (fun x ↦ H.eval x) ξ = 0 := by
      rw [Polynomial.iteratedDeriv, Polynomial.iterate_derivative_eq_zero_of_degree_lt
        (degree_gaussHermiteInterpolant_lt L n f)]; simp
    rw [hg_expand, hH_zero, iteratedDeriv_monic_sq_eval (monicOrthogPoly_monic L n)
      (natDegree_monicOrthogPoly L n), sub_zero, sub_eq_zero] at hξ_2n
    have hc_eq : c = iteratedDeriv (2 * n) f ξ / ((2 * n).factorial : ℝ) := by
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]; linarith [hξ_2n]
    have hfc : f t - H.eval t = c * P.eval t ^ 2 := by
      simp only [c]; field_simp [pow_ne_zero 2 hPt_ne]
    exact ⟨ξ, hξ_mem, by rw [hfc, hc_eq]; ring⟩

private lemma integrable_of_continuousOn_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hsupp : Measure.support μ ⊆ Set.Icc a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    Integrable f μ := by
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc a b := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx; exact hsupp hx
  rw [← Measure.restrict_eq_self_of_ae_mem hae]; exact hf.integrableOn_compact isCompact_Icc

private lemma integrable_eval_of_moments' {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ p.eval x) μ := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
      have hsum : (fun x : ℝ ↦ (p₁ + p₂).eval x) =
          (fun x ↦ p₁.eval x) + (fun x ↦ p₂.eval x) := funext fun _ ↦ Polynomial.eval_add
      rw [hsum]; exact h₁.add h₂
  | monomial k c => simpa [Polynomial.eval_monomial] using (hmom k).const_mul c

private lemma integral_pos_of_continuousOn_support_nonneg {μ : Measure ℝ}
    {a b : ℝ} (hsupp : Measure.support μ ⊆ Set.Icc a b) {h : ℝ → ℝ} (hint : Integrable h μ)
    (hcont : ContinuousOn h (Set.Icc a b)) (hnonneg : ∀ x ∈ Set.Icc a b, 0 ≤ h x)
    {t₀ : ℝ} (ht₀_supp : t₀ ∈ Measure.support μ) (ht₀_pos : 0 < h t₀) : 0 < ∫ x : ℝ, h x ∂μ := by
  have hae_Icc : ∀ᵐ x ∂μ, x ∈ Set.Icc a b := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx; exact hsupp hx
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae (hae_Icc.mono hnonneg) hint]
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.continuousOn_iff.mp hcont t₀ (hsupp ht₀_supp) (h t₀ / 2) (by linarith)
  have hball_pos : 0 < μ (Metric.ball t₀ δ) := by
    rw [Measure.mem_support_iff, Filter.frequently_smallSets] at ht₀_supp
    obtain ⟨V, hVB, hVpos⟩ := ht₀_supp (Metric.ball t₀ δ)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδpos))
    exact hVpos.trans_le (measure_mono hVB)
  have hsub : Metric.ball t₀ δ ∩ Set.Icc a b ⊆ Function.support h := fun _ ⟨hb, hi⟩ ↦ by
    have := hδ _ hi hb; rw [Real.dist_eq, abs_lt] at this; exact ne_of_gt (by linarith)
  have hle : μ (Metric.ball t₀ δ) ≤
      μ (Metric.ball t₀ δ ∩ Set.Icc a b) + μ (Metric.ball t₀ δ ∩ (Set.Icc a b)ᶜ) := by
    calc μ (Metric.ball t₀ δ)
        = μ ((Metric.ball t₀ δ ∩ Set.Icc a b) ∪ (Metric.ball t₀ δ ∩ (Set.Icc a b)ᶜ)) := by
          rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
      _ ≤ _ := measure_union_le _ _
  have hcompl_zero : μ (Set.Icc a b)ᶜ = 0 := MeasureTheory.ae_iff.mp hae_Icc
  rw [measure_mono_null Set.inter_subset_right hcompl_zero, add_zero] at hle
  exact lt_of_lt_of_le (hball_pos.trans_le hle) (measure_mono hsub)

private lemma markov_remainder_not_signed (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hinf : (Measure.support μ).Infinite)
    {a b : ℝ} (hsupp : Measure.support μ ⊆ Set.Icc a b) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ((2 * n : ℕ) : WithTop ℕ∞) f (Set.Icc a b)) (Q : ℝ)
    (hQ_int : (∫ x : ℝ, f x ∂μ) -
      gaussQuadrature (PositiveMomentFunctional.ofMeasure μ hmom hinf) n f =
      Q * (PositiveMomentFunctional.ofMeasure μ hmom hinf)
        (monicOrthogPoly (PositiveMomentFunctional.ofMeasure μ hmom hinf) n ^ 2) /
          ((2 * n).factorial : ℝ))
    (σ : ℝ) (hpos_all : ∀ x ∈ Set.Ioo a b, 0 < σ * (iteratedDeriv (2 * n) f x - Q)) : False := by
  set L := PositiveMomentFunctional.ofMeasure μ hmom hinf
  set P := monicOrthogPoly L n; set H := gaussHermiteInterpolant L n f
  have hx := (orthogPoly_roots_real_simple_in_support μ hmom hinf hsupp n).2.2.2.2.2
  have hint_f : Integrable f μ := integrable_of_continuousOn_Icc hsupp hf.continuousOn
  have hint_H := integrable_eval_of_moments' hmom H
  have hLH : L H = gaussQuadrature L n f := by
    rw [← gaussQuadrature_exact_of_degree_lt L n (degree_gaussHermiteInterpolant_lt L n f)]
    simp only [gaussQuadrature_def, eval_gaussHermiteInterpolant]
  have hfact_pos : (0 : ℝ) < ((2 * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  set c : ℝ := Q / ((2 * n).factorial : ℝ)
  set h : ℝ → ℝ := fun t ↦ f t - H.eval t - c * P.eval t ^ 2
  have hint1 : Integrable (fun x : ℝ ↦ f x - H.eval x) μ := hint_f.sub hint_H
  have hint_P2 := integrable_eval_of_moments' hmom (P ^ 2)
  have hint2 : Integrable (fun x : ℝ ↦ c * P.eval x ^ 2) μ := by
    simpa [Polynomial.eval_pow] using hint_P2.const_mul c
  have hint_h : Integrable h μ := hint1.sub hint2
  have hint_zero : ∫ x : ℝ, h x ∂μ = 0 := by
    have h1 : ∫ x : ℝ, (f x - H.eval x) ∂μ = (∫ x : ℝ, f x ∂μ) - L H := by
      rw [integral_sub hint_f hint_H, PositiveMomentFunctional.ofMeasure_apply]
    have h2 : ∫ x : ℝ, c * P.eval x ^ 2 ∂μ = c * L (P ^ 2) := by
      rw [integral_const_mul, PositiveMomentFunctional.ofMeasure_apply]
      simp_rw [Polynomial.eval_pow]
    dsimp only [h]; rw [integral_sub hint1 hint2, h1, h2, hLH, hQ_int]; simp only [c]; ring
  have hP_roots_fin : ({x : ℝ | P.eval x = 0}).Finite :=
    P.roots.toFinset.finite_toSet.subset fun _ hx0 ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (monicOrthogPoly_ne_zero L n)).mpr hx0)
  obtain ⟨t₀, ht₀_supp, ht₀_ne⟩ := (hinf.sdiff hP_roots_fin).nonempty
  have hh_eq : ∀ t ∈ Set.Icc a b, ∃ ξ ∈ Set.Ioo a b,
      σ * h t = σ * (iteratedDeriv (2 * n) f ξ - Q) * P.eval t ^ 2 / ((2 * n).factorial : ℝ) :=
    fun t ht ↦ let ⟨ξ, hξ, hrem⟩ := gaussHermiteInterpolant_error L hn hx hf ht
      ⟨ξ, hξ, by simp only [h, c]; rw [hrem]; ring⟩
  have hnonneg : ∀ t ∈ Set.Icc a b, 0 ≤ σ * h t := fun t ht ↦ by
    obtain ⟨ξ, hξ, heq⟩ := hh_eq t ht; rw [heq]
    exact div_nonneg (mul_nonneg (hpos_all ξ hξ).le (sq_nonneg _)) hfact_pos.le
  have ht₀_pos : 0 < σ * h t₀ := by
    obtain ⟨ξ₀, hξ₀, heq⟩ := hh_eq t₀ (hsupp ht₀_supp); rw [heq]
    exact div_pos (mul_pos (hpos_all ξ₀ hξ₀) (sq_pos_of_ne_zero ht₀_ne)) hfact_pos
  have hint_pos := integral_pos_of_continuousOn_support_nonneg hsupp (hint_h.const_mul σ)
    (continuousOn_const.mul ((hf.continuousOn.sub H.continuousOn).sub
      (continuousOn_const.mul (P.continuousOn.pow 2)))) hnonneg ht₀_supp ht₀_pos
  rw [integral_const_mul, hint_zero, mul_zero] at hint_pos; exact lt_irrefl 0 hint_pos

private lemma exists_eq_of_not_forall_gt_lt {g : ℝ → ℝ} {a b Q : ℝ}
    (hg : ContinuousOn g (Set.Ioo a b))
    (h1 : ¬ ∀ x ∈ Set.Ioo a b, Q < g x) (h2 : ¬ ∀ x ∈ Set.Ioo a b, g x < Q) :
    ∃ ξ ∈ Set.Ioo a b, g ξ = Q := by
  push Not at h1 h2; obtain ⟨u, hu, hu_le⟩ := h1; obtain ⟨v, hv, hv_ge⟩ := h2
  rcases le_total u v with huv | hvu
  · have hsub : Set.Icc u v ⊆ Set.Ioo a b := fun _ hz ↦ ⟨hu.1.trans_le hz.1, hz.2.trans_lt hv.2⟩
    exact let ⟨ξ, hξ, hξ_eq⟩ := intermediate_value_Icc huv (hg.mono hsub) ⟨hu_le, hv_ge⟩
      ⟨ξ, hsub hξ, hξ_eq⟩
  · have hsub : Set.Icc v u ⊆ Set.Ioo a b := fun _ hz ↦ ⟨hv.1.trans_le hz.1, hz.2.trans_lt hu.2⟩
    exact let ⟨ξ, hξ, hξ_eq⟩ := intermediate_value_Icc' hvu (hg.mono hsub) ⟨hu_le, hv_ge⟩
      ⟨ξ, hsub hξ, hξ_eq⟩

/-- **Markov's Exact Remainder Formula** for Gauss–Christoffel quadrature on `C^{2n}` functions. -/
theorem gaussQuadrature_markov_remainder (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hinf : (Measure.support μ).Infinite)
    {a b : ℝ} (hsupp : Measure.support μ ⊆ Set.Icc a b) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ((2 * n : ℕ) : WithTop ℕ∞) f (Set.Icc a b)) :
    let L := PositiveMomentFunctional.ofMeasure μ hmom hinf
    ∃ ξ ∈ Set.Ioo a b,
      (∫ x : ℝ, f x ∂μ) - gaussQuadrature L n f =
        iteratedDeriv (2 * n) f ξ * L (monicOrthogPoly L n ^ 2) / ((2 * n).factorial : ℝ) := by
  intro L
  have hP2_pos : 0 < L (monicOrthogPoly L n ^ 2) := L.apply_sq_pos (monicOrthogPoly_ne_zero L n)
  have hfact_pos : (0 : ℝ) < ((2 * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  set Q : ℝ := ((∫ x : ℝ, f x ∂μ) - gaussQuadrature L n f) * ((2 * n).factorial : ℝ) /
      L (monicOrthogPoly L n ^ 2)
  have hQ_int : (∫ x : ℝ, f x ∂μ) - gaussQuadrature L n f =
      Q * L (monicOrthogPoly L n ^ 2) / ((2 * n).factorial : ℝ) := by
    simp only [Q]; field_simp [hP2_pos.ne', hfact_pos.ne']
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_eq_of_not_forall_gt_lt
    (continuousOn_iteratedDeriv_Ioo (hf.mono Set.Ioo_subset_Icc_self) le_rfl)
    (fun hgt ↦ markov_remainder_not_signed μ hmom hinf hsupp hn hf Q hQ_int 1
      fun x hx ↦ by linarith [hgt x hx])
    (fun hlt ↦ markov_remainder_not_signed μ hmom hinf hsupp hn hf Q hQ_int (-1)
      fun x hx ↦ by linarith [hlt x hx])
  exact ⟨ξ, hξ_mem, by rw [hξ_eq]; exact hQ_int⟩

/-! ### Section 3: Chebyshev–Markov–Stieltjes Mass Separation Inequalities -/

private lemma mul_sub_nonneg_of_not_Ioo {a b t : ℝ} (hab : a ≤ b) (ht : t ≤ a ∨ b ≤ t) :
    0 ≤ (t - a) * (t - b) :=
  ht.elim (fun h ↦ mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans hab)))
    fun h ↦ mul_nonneg (sub_nonneg.mpr (hab.trans h)) (sub_nonneg.mpr h)

private lemma mul_sub_pos_of_not_Icc {a b t : ℝ} (hab : a ≤ b) (ht : t < a ∨ b < t) :
    0 < (t - a) * (t - b) :=
  ht.elim (fun h ↦ mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (lt_of_lt_of_le h hab)))
    fun h ↦ mul_pos (sub_pos.mpr (lt_of_le_of_lt hab h)) (sub_pos.mpr h)

private lemma mul4_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ a * b * c * d := mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) hd

private lemma mul4_nonpos_of_second {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0) (hc : 0 ≤ c)
    (hd : 0 ≤ d) : a * b * c * d ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos ha hb) hc) hd

private lemma poly_ge_of_deriv_nonneg {p : ℝ[X]} {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (h : ∀ u ∈ Set.Ioo a b, 0 ≤ p.derivative.eval u) : p.eval a ≤ p.eval t :=
  (monotoneOn_of_deriv_nonneg (convex_Icc a b) p.continuousOn p.differentiable.differentiableOn
    fun u hu ↦ by rw [interior_Icc] at hu; rw [(p.hasDerivAt u).deriv]; exact h u hu)
    ⟨le_rfl, hat.trans htb⟩ ⟨hat, htb⟩ hat

private lemma poly_ge_of_deriv_nonpos {p : ℝ[X]} {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (h : ∀ u ∈ Set.Ioo a b, p.derivative.eval u ≤ 0) : p.eval b ≤ p.eval t :=
  (antitoneOn_of_deriv_nonpos (convex_Icc a b) p.continuousOn p.differentiable.differentiableOn
    fun u hu ↦ by rw [interior_Icc] at hu; rw [(p.hasDerivAt u).deriv]; exact h u hu)
    ⟨hat, htb⟩ ⟨hat.trans htb, le_rfl⟩ htb

private lemma poly_ge_of_deriv_nonneg_Ici {p : ℝ[X]} {a t : ℝ} (hat : a ≤ t)
    (h : ∀ u ∈ Set.Ioi a, 0 ≤ p.derivative.eval u) : p.eval a ≤ p.eval t :=
  (monotoneOn_of_deriv_nonneg (convex_Ici a) p.continuousOn p.differentiable.differentiableOn
    fun u hu ↦ by rw [interior_Ici] at hu; rw [(p.hasDerivAt u).deriv]; exact h u hu)
    le_rfl hat hat

private lemma poly_ge_of_deriv_nonpos_Iic {p : ℝ[X]} {b t : ℝ} (htb : t ≤ b)
    (h : ∀ u ∈ Set.Iio b, p.derivative.eval u ≤ 0) : p.eval b ≤ p.eval t :=
  (antitoneOn_of_deriv_nonpos (convex_Iic b) p.continuousOn p.differentiable.differentiableOn
    fun u hu ↦ by rw [interior_Iic] at hu; rw [(p.hasDerivAt u).deriv]; exact h u hu)
    htb le_rfl htb

private lemma poly_ge_on_Icc_of_rolle {p : ℝ[X]} {a m b c t : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (ha : c ≤ p.eval a) (hb : c ≤ p.eval b) (hpos : ∀ u ∈ Set.Ioo a m, 0 ≤ p.derivative.eval u)
    (hneg : ∀ u ∈ Set.Ioo m b, p.derivative.eval u ≤ 0) : c ≤ p.eval t :=
  (le_total t m).elim (fun h ↦ ha.trans (poly_ge_of_deriv_nonneg hat h hpos))
    fun h ↦ hb.trans (poly_ge_of_deriv_nonpos h htb hneg)

private noncomputable def markovPLo {n : ℕ} (x : Fin n → ℝ) (ξ : Fin (n - 1) → ℝ)
    (j : Fin n) (t : ℝ) : ℝ :=
  ∏ m ∈ Finset.univ.filter (fun m : Fin (n - 1) ↦ m.1 < j.1),
    (t - x ⟨m.1, by have := m.2; omega⟩) * (t - ξ m)

private noncomputable def markovPHi {n : ℕ} (x : Fin n → ℝ) (ξ : Fin (n - 1) → ℝ)
    (j : Fin n) (t : ℝ) : ℝ :=
  ∏ m ∈ Finset.univ.filter (fun m : Fin (n - 1) ↦ j.1 < m.1),
    (t - ξ m) * (t - x ⟨m.1 + 1, by have := m.2; omega⟩)

private lemma markovPLo_pos {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) {ξ : Fin (n - 1) → ℝ}
    {j : Fin n} (hξ : ∀ i : Fin (n - 1), i.1 ≠ j.1 →
      ξ i ∈ Set.Ioo (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩))
    {t : ℝ} (ht : x j ≤ t) : 0 < markovPLo x ξ j t :=
  Finset.prod_pos fun m hm ↦ let hξm := hξ m (Finset.mem_filter.mp hm).2.ne
    mul_sub_pos_of_not_Icc hξm.1.le (Or.inr (lt_of_lt_of_le hξm.2
      ((hx.monotone (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hm).2)).trans ht)))

private lemma markovPHi_pos {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) {ξ : Fin (n - 1) → ℝ}
    {j : Fin n} (hj : j.1 + 1 < n) (hξ : ∀ i : Fin (n - 1), i.1 ≠ j.1 →
      ξ i ∈ Set.Ioo (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩))
    {t : ℝ} (ht : t ≤ x ⟨j.1 + 1, hj⟩) : 0 < markovPHi x ξ j t :=
  Finset.prod_pos fun m hm ↦ let hξm := hξ m (Finset.mem_filter.mp hm).2.ne'
    mul_sub_pos_of_not_Icc hξm.2.le (Or.inl (lt_of_le_of_lt ht (lt_of_le_of_lt
      (hx.monotone (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hm).2)) hξm.1)))

private lemma markov_upper_poly_deriv_fac {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (j : Fin n) (hj : j.1 + 1 < n) :
    ∃ (Q : ℝ[X]) (ξ : Fin (n - 1) → ℝ),
      Q.natDegree ≤ 2 * n - 2 ∧ (∀ i : Fin n, Q.eval (x i) = if i ≤ j then 1 else 0) ∧
      (∀ i : Fin (n - 1), i.1 ≠ j.1 →
        ξ i ∈ Set.Ioo (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩)) ∧
      0 < Q.derivative.leadingCoeff ∧ ∀ t : ℝ, Q.derivative.eval t =
        Q.derivative.leadingCoeff * (t - x ⟨j.1 + 1, hj⟩) *
          markovPLo x ξ j t * markovPHi x ξ j t := by
  classical
  have hn2 : 2 ≤ n := by omega
  set v : Fin n → ℝ := fun i ↦ if i ≤ j then 1 else 0
  set H₀ : ℝ[X] := hermiteInterpPoly x v (fun _ ↦ 0); set B : ℝ[X] := hermitePolyB x j
  have hB_ne : B ≠ 0 := mul_ne_zero (Polynomial.X_sub_C_ne_zero (x j))
    (pow_ne_zero 2 (lagrangeAt_ne_zero hx.injective j))
  have hB_nat : B.natDegree = 2 * n - 1 := by
    rw [show B = (X - C (x j)) * lagrangeAt x j ^ 2 from rfl, Polynomial.natDegree_mul
        (Polynomial.X_sub_C_ne_zero _) (pow_ne_zero 2 (lagrangeAt_ne_zero hx.injective j)),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_pow, natDegree_lagrangeAt hx.injective j]
    omega
  have hB_coeff_ne : B.coeff (2 * n - 1) ≠ 0 := hB_nat ▸ Polynomial.leadingCoeff_ne_zero.mpr hB_ne
  set c : ℝ := -H₀.coeff (2 * n - 1) / B.coeff (2 * n - 1); set Q : ℝ[X] := H₀ + C c * B
  have hQ_deg : Q.degree < ((2 * n : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_add_le _ _).trans_lt (max_lt (degree_hermiteInterpPoly_lt hx.injective _ _)
      ((Polynomial.degree_mul_le _ _).trans_lt ((add_le_add Polynomial.degree_C_le le_rfl).trans_lt
        (by rw [zero_add]; exact degree_hermitePolyB_lt hx.injective j))))
  have hQ_nat : Q.natDegree ≤ 2 * n - 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk
    by_cases hk1 : k = 2 * n - 1
    · subst hk1; simp only [Q, c, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      field_simp [hB_coeff_ne]; ring
    · have hQ_lt : Q.natDegree < 2 * n := by
        by_cases hQ0 : Q = 0
        · simp [hQ0]; omega
        · rw [Polynomial.degree_eq_natDegree hQ0] at hQ_deg; exact_mod_cast hQ_deg
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hQ_lt (by omega))
  have hQ_eval : ∀ i : Fin n, Q.eval (x i) = if i ≤ j then 1 else 0 := fun i ↦ by
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    rw [eval_hermiteInterpPoly hx.injective, eval_hermitePolyB]; simp [v]
  have hQ_deriv : ∀ i : Fin n, i ≠ j → Q.derivative.eval (x i) = 0 := fun i hij ↦ by
    simp only [Q, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    rw [derivative_eval_hermiteInterpPoly hx.injective,
      show B.derivative.eval (x i) = 0 by
        change (hermitePolyB x j).derivative.eval (x i) = 0
        rw [derivative_hermitePolyB]; simp [eval_lagrangeAt_of_ne x hij.symm]]; ring
  set Q' := Q.derivative; set j1 : Fin n := ⟨j.1 + 1, hj⟩
  have hQ'_deg : Q'.natDegree ≤ 2 * n - 3 := (Polynomial.natDegree_derivative_le Q).trans (by omega)
  obtain ⟨η, hη_mem, hη_neg⟩ : ∃ η ∈ Set.Ioo (x j) (x j1), Q'.eval η < 0 := by
    have hlt : x j < x j1 := hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    obtain ⟨η, hη, hslope⟩ :=
      exists_deriv_eq_slope Q.eval hlt Q.continuousOn Q.differentiable.differentiableOn
    refine ⟨η, hη, ?_⟩; rw [← (Q.hasDerivAt η).deriv, hslope, hQ_eval j, hQ_eval j1]
    simp only [le_refl, ↓reduceIte, not_le.mpr (Fin.lt_def.mpr (Nat.lt_succ_self _) : j < j1)]
    exact div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hlt)
  have hQ'_ne : Q' ≠ 0 :=
    fun h0 ↦ by rw [h0, Polynomial.eval_zero] at hη_neg; exact lt_irrefl 0 hη_neg
  have hrolle : ∀ i : Fin (n - 1), i.1 ≠ j.1 →
      ∃ ξ ∈ Set.Ioo (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩), Q'.eval ξ = 0 := fun i hij ↦ by
    set i0 : Fin n := ⟨i.1, by omega⟩; set i1 : Fin n := ⟨i.1 + 1, by omega⟩
    have hEq : Q.eval (x i0) = Q.eval (x i1) := by
      rw [hQ_eval i0, hQ_eval i1]
      rcases lt_or_gt_of_ne hij with h1 | h1
      · simp [show i0 ≤ j from h1.le, show i1 ≤ j from h1]
      · simp [show ¬ (i0 ≤ j) by change ¬ (i.1 ≤ j.1); omega,
          show ¬ (i1 ≤ j) by change ¬ (i.1 + 1 ≤ j.1); omega]
    obtain ⟨ξ, hξ_mem, hξ_d⟩ := exists_deriv_eq_zero
      (hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))) Q.continuousOn hEq
    exact ⟨ξ, hξ_mem, by rwa [← (Q.hasDerivAt ξ).deriv]⟩
  set ξ : Fin (n - 1) → ℝ := fun i ↦ if h : i.1 ≠ j.1 then (hrolle i h).choose else 0
  have hξ_spec : ∀ i : Fin (n - 1), i.1 ≠ j.1 →
      ξ i ∈ Set.Ioo (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩) ∧ Q'.eval (ξ i) = 0 :=
    fun i hi ↦ by simp only [ξ]; split_ifs; exact (hrolle i hi).choose_spec
  set I_rolle : Finset (Fin (n - 1)) := Finset.univ.filter (fun i ↦ i.1 ≠ j.1)
  set S_nodes : Finset ℝ := (Finset.univ.erase j).image x; set S_rolle : Finset ℝ := I_rolle.image ξ
  have hI_rolle_card : I_rolle.card = n - 2 := by
    rw [show I_rolle = Finset.univ.erase ⟨j.1, by omega⟩ by ext i; simp [I_rolle, Fin.ext_iff],
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  have hξ_inj : Set.InjOn ξ I_rolle := fun a ha b hb hab ↦ by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · linarith [(hξ_spec a (Finset.mem_filter.mp ha).2).1.2,
        (hξ_spec b (Finset.mem_filter.mp hb).2).1.1, hx.monotone (Fin.mk_le_mk.mpr
          (Nat.succ_le_of_lt hlt) : (⟨a.1 + 1, by omega⟩ : Fin n) ≤ ⟨b.1, by omega⟩), hab]
    · rfl
    · linarith [(hξ_spec a (Finset.mem_filter.mp ha).2).1.1,
        (hξ_spec b (Finset.mem_filter.mp hb).2).1.2, hx.monotone (Fin.mk_le_mk.mpr
          (Nat.succ_le_of_lt hgt) : (⟨b.1 + 1, by omega⟩ : Fin n) ≤ ⟨a.1, by omega⟩), hab]
  have hdisj : Disjoint S_nodes S_rolle := Finset.disjoint_left.mpr fun r hrN hrR ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hrN; obtain ⟨i, hiI, hξk⟩ := Finset.mem_image.mp hrR
    have hi_spec := (hξ_spec i (Finset.mem_filter.mp hiI).2).1
    rcases le_or_gt k.1 i.1 with hki | hik
    · linarith [hx.monotone (Fin.mk_le_mk.mpr hki : k ≤ ⟨i.1, by omega⟩), hi_spec.1, hξk]
    · linarith [hx.monotone (Fin.mk_le_mk.mpr hik : (⟨i.1 + 1, by omega⟩ : Fin n) ≤ k),
        hi_spec.2, hξk]
  set R : Finset ℝ := S_nodes ∪ S_rolle
  have hR_card : R.card = 2 * n - 3 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hx.injective,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin,
      Finset.card_image_of_injOn hξ_inj, hI_rolle_card]; omega
  have hR_sub : R ⊆ Q'.roots.toFinset := fun r hr ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ'_ne).mpr <| by
      rcases Finset.mem_union.mp hr with hrN | hrR
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hrN; exact hQ_deriv k (Finset.mem_erase.mp hk).1
      · obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hrR
        exact (hξ_spec i (Finset.mem_filter.mp hiI).2).2)
  have hc1 := Finset.card_le_card hR_sub; have hc2 := Multiset.toFinset_card_le Q'.roots
  have hc3 := Polynomial.card_roots' Q'
  have hR_eq : R = Q'.roots.toFinset := Finset.eq_of_subset_of_card_le hR_sub (by omega)
  have hQ'_roots_card : Q'.roots.card = Q'.natDegree := by omega
  have hQ'_nodup : Q'.roots.Nodup :=
    (Multiset.toFinset_card_eq_card_iff_nodup).mp (by rw [← hR_eq]; omega)
  have hQ'_fac : Q' = C Q'.leadingCoeff * ∏ r ∈ R, (X - C r) := by
    have hroots_eq : Q'.roots = R.val := by rw [hR_eq, Multiset.toFinset_val, hQ'_nodup.dedup]
    simpa [hroots_eq] using (Polynomial.splits_iff_card_roots.mpr hQ'_roots_card).eq_prod_roots
  set m_lt : Finset (Fin (n - 1)) := Finset.univ.filter (fun m ↦ m.1 < j.1)
  set m_gt : Finset (Fin (n - 1)) := Finset.univ.filter (fun m ↦ j.1 < m.1)
  have hQ'_eval_eq : ∀ t : ℝ,
      Q'.eval t = Q'.leadingCoeff * (t - x j1) * markovPLo x ξ j t * markovPHi x ξ j t := by
    intro t
    have hR_prod : ∏ r ∈ R, (t - r) = (t - x j1) * markovPLo x ξ j t * markovPHi x ξ j t := by
      have hU : ∏ r ∈ R, (t - r) =
          (∏ k ∈ Finset.univ.erase j, (t - x k)) * (∏ m ∈ I_rolle, (t - ξ m)) := by
        rw [Finset.prod_union hdisj, Finset.prod_image (fun a _ b _ h ↦ hx.injective h),
          Finset.prod_image hξ_inj]
      have hN : ∏ k ∈ Finset.univ.erase j, (t - x k) =
          (t - x j1) * (∏ m ∈ m_lt, (t - x ⟨m.1, by have := m.2; omega⟩)) *
            (∏ m ∈ m_gt, (t - x ⟨m.1 + 1, by have := m.2; omega⟩)) := by
        have hsplit := (Finset.prod_filter_mul_prod_filter_not
          (Finset.univ.erase j) (fun k : Fin n ↦ k.1 < j.1) (fun k ↦ t - x k)).symm
        have heq1 : (Finset.univ.erase j).filter (fun k : Fin n ↦ k.1 < j.1) =
            m_lt.image (fun m : Fin (n - 1) ↦ (⟨m.1, by have := m.2; omega⟩ : Fin n)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_image, m_lt, true_and]; constructor
          · rintro ⟨_, hkj⟩; exact ⟨⟨k.1, by omega⟩, hkj, Fin.ext rfl⟩
          · rintro ⟨m, hm, rfl⟩; exact ⟨fun hkj ↦ hm.ne (congrArg Fin.val hkj), hm⟩
        have hj1_mem : j1 ∈ (Finset.univ.erase j).filter (fun k : Fin n ↦ ¬ k.1 < j.1) := by
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨Fin.ne_of_gt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)),
            by change ¬ (j.1 + 1 < j.1); omega⟩
        have heq2 : ((Finset.univ.erase j).filter (fun k : Fin n ↦ ¬ k.1 < j.1)).erase j1 =
            m_gt.image (fun m : Fin (n - 1) ↦ (⟨m.1 + 1, by have := m.2; omega⟩ : Fin n)) := by
          ext k; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true,
            Finset.mem_image, m_gt, true_and]; constructor
          · rintro ⟨hkj1, hkj, hge⟩; have hk2 := k.2
            have hne : k.1 ≠ j.1 + 1 := fun h ↦ hkj1 (Fin.ext h)
            have hnej : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h)
            exact ⟨⟨k.1 - 1, by omega⟩, by change j.1 < k.1 - 1; omega, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨m, hm, rfl⟩
            exact ⟨Fin.ne_of_gt (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hm 1)),
              Fin.ne_of_gt (Fin.mk_lt_mk.mpr (Nat.lt_succ_of_lt hm)),
              by change ¬ (m.1 + 1 < j.1); omega⟩
        rw [hsplit, heq1, ← Finset.mul_prod_erase _ _ hj1_mem, heq2,
          Finset.prod_image (fun _ _ _ _ h ↦ ?_), Finset.prod_image (fun _ _ _ _ h ↦ ?_)]
        · ring
        · exact Fin.ext (by have h' := congrArg Fin.val h; dsimp at h'; omega)
        · exact Fin.ext (by have h' := congrArg Fin.val h; dsimp at h'; omega)
      have hRol : ∏ m ∈ I_rolle, (t - ξ m) =
          (∏ m ∈ m_lt, (t - ξ m)) * (∏ m ∈ m_gt, (t - ξ m)) := by
        rw [show I_rolle = m_lt ∪ m_gt by ext m; simp only [I_rolle, m_lt, m_gt, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_union]; exact ne_iff_lt_or_gt,
          Finset.prod_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
            simp only [m_lt, m_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega)]
      rw [hU, hN, hRol]; simp only [markovPLo, markovPHi, Finset.prod_mul_distrib]; ring
    conv_lhs => rw [hQ'_fac]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hR_prod]; ring
  have hc₀ : 0 < Q'.leadingCoeff := by
    have hpos1 := markovPLo_pos hx (fun i hi ↦ (hξ_spec i hi).1) hη_mem.1.le
    have hpos2 := markovPHi_pos hx hj (fun i hi ↦ (hξ_spec i hi).1) hη_mem.2.le
    have hprod : Q'.leadingCoeff * (η - x j1) * markovPLo x ξ j η * markovPHi x ξ j η < 0 :=
      (hQ'_eval_eq η) ▸ hη_neg
    by_contra! hc0
    linarith [mul_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hc0
      (sub_nonpos.mpr hη_mem.2.le)) hpos1.le) hpos2.le]
  exact ⟨Q, ξ, hQ_nat, hQ_eval, fun i hi ↦ (hξ_spec i hi).1, hc₀, hQ'_eval_eq⟩

private lemma exists_node_interval {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    {lo hi : Fin n} (_hlo : lo.1 < hi.1) {t : ℝ} (ht_lo : x lo ≤ t) (ht_hi : t < x hi) :
    ∃ k : Fin n, lo.1 ≤ k.1 ∧ ∃ hk : k.1 + 1 ≤ hi.1, x k ≤ t ∧
      t ≤ x ⟨k.1 + 1, Nat.lt_of_le_of_lt hk hi.2⟩ := by
  set s := Finset.univ.filter (fun k : Fin n ↦ lo ≤ k ∧ x k ≤ t)
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image s (fun m ↦ m.1)
    ⟨lo, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ht_lo⟩⟩
  have hks := (Finset.mem_filter.mp hk_mem).2
  have hk_lt_hi : k.1 < hi.1 := Classical.byContradiction fun hge ↦ not_lt_of_ge
    (hks.2.trans' (hx.monotone (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hge)))) ht_hi
  have hk1 : k.1 + 1 < n := Nat.lt_of_le_of_lt hk_lt_hi hi.2
  refine ⟨k, hks.1, hk_lt_hi, hks.2, ?_⟩
  by_contra hgt; have := hk_max ⟨k.1 + 1, hk1⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Fin.mk_le_mk.mpr (Nat.le_succ_of_le hks.1), (not_le.mp hgt).le⟩)
  change k.1 + 1 ≤ k.1 at this; omega

private lemma markov_upper_poly_bounds {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (j : Fin n) (hj : j.1 + 1 < n) (Q : ℝ[X]) (ξ : Fin (n - 1) → ℝ)
    (hQ_eval : ∀ i : Fin n, Q.eval (x i) = if i ≤ j then 1 else 0)
    (hξ : ∀ i : Fin (n - 1), i.1 ≠ j.1 →
      ξ i ∈ Set.Ioo (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩))
    (hc₀ : 0 < Q.derivative.leadingCoeff)
    (hQ'_eval_eq : ∀ t : ℝ, Q.derivative.eval t = Q.derivative.leadingCoeff *
      (t - x ⟨j.1 + 1, hj⟩) * markovPLo x ξ j t * markovPHi x ξ j t) :
    (∀ t : ℝ, 0 ≤ Q.eval t) ∧ (∀ t : ℝ, t ≤ x j → 1 ≤ Q.eval t) := by
  have hn2 : 2 ≤ n := by omega
  set j1 : Fin n := ⟨j.1 + 1, hj⟩
  set m_lt : Finset (Fin (n - 1)) := Finset.univ.filter (fun m ↦ m.1 < j.1)
  set m_gt : Finset (Fin (n - 1)) := Finset.univ.filter (fun m ↦ j.1 < m.1)
  have hge1 : ∀ t : ℝ, t ≤ x j → 1 ≤ Q.eval t := fun t ht ↦ by
    have hP_lo : ∀ u, u ≤ x ⟨0, by omega⟩ → 0 ≤ markovPLo x ξ j u := fun u hu ↦
      Finset.prod_nonneg fun m hm ↦ mul_sub_nonneg_of_not_Ioo
        (hξ m (Finset.mem_filter.mp hm).2.ne).1.le (Or.inl (hu.trans (hx.monotone (Nat.zero_le _))))
    by_cases ht0 : t ≤ x ⟨0, by omega⟩
    · have h1 := poly_ge_of_deriv_nonpos_Iic ht0 fun u hu ↦ by
        rw [hQ'_eval_eq]
        exact mul4_nonpos_of_second hc₀.le
          (sub_nonpos.mpr (hu.le.trans (hx.monotone (Nat.zero_le _)))) (hP_lo u hu.le)
          (markovPHi_pos hx hj hξ (hu.le.trans (hx.monotone (Nat.zero_le _)))).le
      rwa [hQ_eval ⟨0, by omega⟩,
        ite_eq_left_iff.mpr fun h ↦ absurd (Fin.mk_le_mk.mpr (Nat.zero_le _)) h] at h1
    · push Not at ht0
      rcases eq_or_lt_of_le ht with rfl | hlt
      · rw [hQ_eval j]; simp
      · have hj0 : (⟨0, by omega⟩ : Fin n).1 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [show (⟨0, by omega⟩ : Fin n) = j from Fin.ext h0.symm] at ht0; exact lt_asymm ht0 hlt
        obtain ⟨k, _, hk_lt, hxk, hxk1⟩ := exists_node_interval hx hj0 ht0.le hlt
        have hkj : k.1 < j.1 := hk_lt
        set i : Fin (n - 1) := ⟨k.1, by omega⟩; set i1 : Fin n := ⟨k.1 + 1, by omega⟩
        have hξi := hξ i hkj.ne
        have h_other : ∀ u ∈ Set.Icc (x k) (x i1),
            0 ≤ ∏ m ∈ m_lt.erase i, ((u - x ⟨m.1, by omega⟩) * (u - ξ m)) := fun u hu ↦
          Finset.prod_nonneg fun m hm ↦ by
            have hξm := hξ m (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2.ne
            refine mul_sub_nonneg_of_not_Ioo hξm.1.le ?_
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.mem_erase.mp hm).1) with h1 | h1
            · exact Or.inr (hξm.2.le.trans ((hx.monotone (Fin.mk_le_mk.mpr h1)).trans hu.1))
            · exact Or.inl (hu.2.trans (hx.monotone (Fin.mk_le_mk.mpr h1)))
        have h_split : ∀ u : ℝ, markovPLo x ξ j u = ((u - x k) * (u - ξ i)) *
            ∏ m ∈ m_lt.erase i, ((u - x ⟨m.1, by omega⟩) * (u - ξ m)) := fun u ↦ by
          dsimp only [markovPLo]
          rw [← Finset.mul_prod_erase m_lt _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hkj⟩)]
        have h_i1_j1 : i1 ≤ j1 := Fin.mk_le_mk.mpr (Nat.add_le_add_right hkj.le 1)
        refine poly_ge_on_Icc_of_rolle (m := ξ i) hxk hxk1
          (by rw [hQ_eval k, ite_eq_left_iff.mpr fun h ↦ absurd (Fin.mk_le_mk.mpr hkj.le) h])
          (by rw [hQ_eval i1, ite_eq_left_iff.mpr fun h ↦ absurd (Fin.mk_le_mk.mpr hkj) h])
          (fun u hu ↦ ?_) (fun u hu ↦ ?_)
        · rw [hQ'_eval_eq, h_split]
          have huI : u ∈ Set.Icc (x k) (x i1) := ⟨hu.1.le, hu.2.le.trans hξi.2.le⟩
          exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc₀.le
            (sub_nonpos.mpr (huI.2.trans (hx.monotone h_i1_j1)))) (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.1.le) (sub_nonpos.mpr hu.2.le))
            (h_other u huI))) (markovPHi_pos hx hj hξ (huI.2.trans (hx.monotone h_i1_j1))).le
        · rw [hQ'_eval_eq, h_split]
          have huI : u ∈ Set.Icc (x k) (x i1) := ⟨hξi.1.le.trans hu.1.le, hu.2.le⟩
          exact mul4_nonpos_of_second hc₀.le (sub_nonpos.mpr (huI.2.trans (hx.monotone h_i1_j1)))
            (mul_nonneg (mul_nonneg (sub_nonneg.mpr huI.1) (sub_nonneg.mpr hu.1.le))
              (h_other u huI)) (markovPHi_pos hx hj hξ (huI.2.trans (hx.monotone h_i1_j1))).le
  refine ⟨fun t ↦ ?_, hge1⟩
  have hP_hi : ∀ u, x ⟨n - 1, by omega⟩ ≤ u → 0 ≤ markovPHi x ξ j u := fun u hu ↦
    Finset.prod_nonneg fun m hm ↦ mul_sub_nonneg_of_not_Ioo (hξ m
      (Finset.mem_filter.mp hm).2.ne').2.le
      (Or.inr ((hx.monotone (Fin.mk_le_mk.mpr (by have := m.2; omega))).trans hu))
  rcases le_or_gt t (x j) with hle | hgt
  · exact zero_le_one.trans (hge1 t hle)
  · by_cases htj1 : t ≤ x j1
    · have h1 := poly_ge_of_deriv_nonpos hgt.le htj1 fun u hu ↦ hQ'_eval_eq u ▸
        mul4_nonpos_of_second hc₀.le (sub_nonpos.mpr hu.2.le)
          (markovPLo_pos hx hξ hu.1.le).le (markovPHi_pos hx hj hξ hu.2.le).le
      rwa [hQ_eval j1, ite_eq_right_iff.mpr fun h ↦
        absurd h (not_le.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))] at h1
    · push Not at htj1; set last : Fin n := ⟨n - 1, by omega⟩
      by_cases htlast : x last ≤ t
      · have h1 := poly_ge_of_deriv_nonneg_Ici htlast fun u hu ↦ hQ'_eval_eq u ▸ mul4_nonneg hc₀.le
          (sub_nonneg.mpr ((hx.monotone (Fin.mk_le_mk.mpr (by omega))).trans hu.le))
          (markovPLo_pos hx hξ ((hx.monotone (Fin.mk_le_mk.mpr (by omega))).trans hu.le)).le
          (hP_hi u hu.le)
        rwa [hQ_eval last, ite_eq_right_iff.mpr fun h ↦
          absurd h (by change ¬ (n - 1 ≤ j.1); omega)] at h1
      · push Not at htlast
        have hj1_lt_last : j1.1 < last.1 := by
          by_contra hle
          linarith [hx.monotone (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hle) : last ≤ j1)]
        obtain ⟨k, hk_ge, hk_lt, hxk, hxk1⟩ := exists_node_interval hx hj1_lt_last htj1.le htlast
        have hj1_le_k : j.1 + 1 ≤ k.1 := hk_ge; have hj_lt_k : j.1 < k.1 := by omega
        set fi : Fin (n - 1) := ⟨k.1, by change k.1 + 1 ≤ n - 1 at hk_lt; omega⟩
        set i1 : Fin n := ⟨k.1 + 1, by omega⟩
        have hξi := hξ fi hj_lt_k.ne'
        have h_other : ∀ u ∈ Set.Icc (x k) (x i1),
            0 ≤ ∏ m ∈ m_gt.erase fi, ((u - ξ m) * (u - x ⟨m.1 + 1, by omega⟩)) := fun u hu ↦
          Finset.prod_nonneg fun m hm ↦ by
            have hξm := hξ m (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2.ne'
            refine mul_sub_nonneg_of_not_Ioo hξm.2.le ?_
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.mem_erase.mp hm).1) with h1 | h1
            · exact Or.inr ((hx.monotone (Fin.mk_le_mk.mpr h1)).trans hu.1)
            · exact Or.inl (hu.2.trans ((hx.monotone (Fin.mk_le_mk.mpr h1)).trans hξm.1.le))
        have h_split : ∀ u : ℝ, markovPHi x ξ j u = ((u - ξ fi) * (u - x i1)) *
            ∏ m ∈ m_gt.erase fi, ((u - ξ m) * (u - x ⟨m.1 + 1, by omega⟩)) := fun u ↦
          (Finset.mul_prod_erase m_gt _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt_k⟩)).symm
        refine poly_ge_on_Icc_of_rolle (m := ξ fi) hxk hxk1
          (by rw [hQ_eval k, ite_eq_right_iff.mpr fun h ↦
            absurd h (by change ¬ (k.1 ≤ j.1); omega)])
          (by rw [hQ_eval i1, ite_eq_right_iff.mpr fun h ↦
            absurd h (by change ¬ (k.1 + 1 ≤ j.1); omega)])
          (fun u hu ↦ ?_) (fun u hu ↦ ?_)
        · rw [hQ'_eval_eq, h_split]
          have huI : u ∈ Set.Icc (x k) (x i1) := ⟨hu.1.le, hu.2.le.trans hξi.2.le⟩
          exact mul4_nonneg hc₀.le
            (sub_nonneg.mpr ((hx.monotone (Fin.mk_le_mk.mpr hj1_le_k)).trans huI.1))
            (markovPLo_pos hx hξ ((hx.monotone (Fin.mk_le_mk.mpr hj_lt_k.le)).trans huI.1)).le
            (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu.2.le)
              (sub_nonpos.mpr huI.2)) (h_other u huI))
        · rw [hQ'_eval_eq, h_split]
          have huI : u ∈ Set.Icc (x k) (x i1) := ⟨hξi.1.le.trans hu.1.le, hu.2.le⟩
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hc₀.le (sub_nonneg.mpr
            ((hx.monotone (Fin.mk_le_mk.mpr hj1_le_k)).trans huI.1)))
            (markovPLo_pos hx hξ ((hx.monotone (Fin.mk_le_mk.mpr hj_lt_k.le)).trans huI.1)).le)
            (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
              (sub_nonneg.mpr hu.1.le) (sub_nonpos.mpr huI.2)) (h_other u huI))

private lemma exists_markov_stieltjes_upper_poly {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (j : Fin n) (hj : j.1 + 1 < n) :
    ∃ Q : ℝ[X], Q.natDegree ≤ 2 * n - 2 ∧ (∀ i : Fin n, Q.eval (x i) = if i ≤ j then 1 else 0) ∧
      (∀ t : ℝ, 0 ≤ Q.eval t) ∧ (∀ t : ℝ, t ≤ x j → 1 ≤ Q.eval t) :=
  let ⟨Q, ξ, hdeg, heval, hξ, hc₀, hfac⟩ := markov_upper_poly_deriv_fac hx j hj
  let hb := markov_upper_poly_bounds hx j hj Q ξ heval hξ hc₀ hfac
  ⟨Q, hdeg, heval, hb.1, hb.2⟩

private lemma measureReal_le_sum_filter_of_upper_poly (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hinf : (Measure.support μ).Infinite)
    {n : ℕ} {s : Set ℝ} (hs : MeasurableSet s) {Q : ℝ[X]}
    (hdeg : Q.degree < ((2 * n : ℕ) : WithBot ℕ)) (hnonneg : ∀ t : ℝ, 0 ≤ Q.eval t)
    (hge1 : ∀ t ∈ s, 1 ≤ Q.eval t) {p : Fin n → Prop} [DecidablePred p]
    (hQ_nodes : ∀ i : Fin n,
      Q.eval (orthogZero (PositiveMomentFunctional.ofMeasure μ hmom hinf) n i) =
      if p i then 1 else 0) :
    μ.real s ≤ ∑ i ∈ Finset.univ.filter p,
        gaussWeight (PositiveMomentFunctional.ofMeasure μ hmom hinf) n i := by
  set L := PositiveMomentFunctional.ofMeasure μ hmom hinf
  have hle_int : μ.real s ≤ L Q := by
    rw [show μ.real s = ∫ t : ℝ, Set.indicator s (fun _ : ℝ ↦ (1 : ℝ)) t ∂μ by
        rw [MeasureTheory.integral_indicator hs, MeasureTheory.setIntegral_const, smul_eq_mul,
          mul_one], PositiveMomentFunctional.ofMeasure_apply]
    exact MeasureTheory.integral_mono ((integrable_const (1 : ℝ)).indicator hs)
      (integrable_eval_of_moments' hmom Q) fun t ↦ by
        by_cases ht : t ∈ s <;> simp [ht, hge1, hnonneg]
  rw [← gaussQuadrature_exact_of_degree_lt L n hdeg, gaussQuadrature_def] at hle_int
  have hsum : (∑ i : Fin n, gaussWeight L n i * Q.eval (orthogZero L n i)) =
      ∑ i ∈ Finset.univ.filter p, gaussWeight L n i := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hQ_nodes i]; split_ifs <;> ring
  rwa [hsum] at hle_int

/-- Chebyshev–Markov–Stieltjes upper bound on the left closed half-line
`Set.Iic (orthogZero L n j)`. -/
theorem chebyshevMarkovStieltjes_Iic_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hinf : (Measure.support μ).Infinite)
    (n : ℕ) (j : Fin n) :
    let L := PositiveMomentFunctional.ofMeasure μ hmom hinf
    μ.real (Set.Iic (orthogZero L n j)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ j), gaussWeight L n i := by
  intro L; by_cases hj : j.1 + 1 < n
  · obtain ⟨Q, hQnat, hQeval, hQnonneg, hQge1⟩ :=
      exists_markov_stieltjes_upper_poly (strictMono_orthogZero L n) j hj
    exact measureReal_le_sum_filter_of_upper_poly μ hmom hinf measurableSet_Iic
      (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : Q.natDegree < 2 * n)))
      hQnonneg hQge1 hQeval
  · rw [Finset.filter_true_of_mem fun i _ ↦ Fin.mk_le_mk.mpr (by have := i.2; omega),
      sum_gaussWeight_ofMeasure μ hmom hinf (Fin.pos j)]
    exact MeasureTheory.measureReal_mono (Set.subset_univ _)

private theorem chebyshevMarkovStieltjes_Ici_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hinf : (Measure.support μ).Infinite)
    (n : ℕ) (j : Fin n) :
    let L := PositiveMomentFunctional.ofMeasure μ hmom hinf
    μ.real (Set.Ici (orthogZero L n j)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j ≤ i), gaussWeight L n i := by
  intro L; by_cases hj0 : j.1 = 0
  · rw [Finset.filter_true_of_mem fun i _ ↦ Fin.mk_le_mk.mpr (by omega),
      sum_gaussWeight_ofMeasure μ hmom hinf (Fin.pos j)]
    exact MeasureTheory.measureReal_mono (Set.subset_univ _)
  · set j' : Fin n := Fin.rev j; set x_rev : Fin n → ℝ := fun k ↦ -orthogZero L n (Fin.rev k)
    have hx_rev : StrictMono x_rev := fun _ _ hk ↦
      neg_lt_neg (strictMono_orthogZero L n (Fin.rev_lt_rev.mpr hk))
    obtain ⟨Q₁, hQ₁nat, hQ₁eval, hQ₁nonneg, hQ₁ge1⟩ := exists_markov_stieltjes_upper_poly hx_rev j'
      (by simp [j', Fin.val_rev]; omega)
    set Q : ℝ[X] := Q₁.comp (-X)
    have hQ_eval_t : ∀ t : ℝ, Q.eval t = Q₁.eval (-t) := fun t ↦ by simp [Q, Polynomial.eval_comp]
    have h1 : Q.natDegree ≤ Q₁.natDegree := by
      simpa [Q] using Polynomial.natDegree_comp_le (p := Q₁) (q := -X)
    exact measureReal_le_sum_filter_of_upper_poly μ hmom hinf measurableSet_Ici
      (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : Q.natDegree < 2 * n)))
      (fun t ↦ by rw [hQ_eval_t]; exact hQ₁nonneg (-t)) (fun t ht ↦ by
        rw [hQ_eval_t]; exact hQ₁ge1 (-t) (by simpa [x_rev, j', Fin.rev_rev] using neg_le_neg ht))
      fun i ↦ by
        rw [hQ_eval_t, show -orthogZero L n i = x_rev (Fin.rev i) by simp [x_rev, Fin.rev_rev],
          hQ₁eval (Fin.rev i)]; simp [j', Fin.rev_le_rev]

/-- Chebyshev–Markov–Stieltjes lower bound on the left open half-line
`Set.Iio (orthogZero L n j)`. -/
theorem chebyshevMarkovStieltjes_le_Iio (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hinf : (Measure.support μ).Infinite)
    (n : ℕ) (j : Fin n) :
    let L := PositiveMomentFunctional.ofMeasure μ hmom hinf
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), gaussWeight L n i ≤
      μ.real (Set.Iio (orthogZero L n j)) := by
  intro L
  have hcomp : μ.real (Set.Iio (orthogZero L n j)) + μ.real (Set.Ici (orthogZero L n j)) =
      μ.real Set.univ := by
    rw [← Set.compl_Iio]; exact MeasureTheory.measureReal_add_measureReal_compl measurableSet_Iio
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun i : Fin n ↦ i < j) (fun i ↦ gaussWeight L n i)
  rw [show (Finset.univ.filter (fun i : Fin n ↦ ¬ (i < j))) =
      Finset.univ.filter (fun i : Fin n ↦ j ≤ i) by ext i; simp [not_lt],
    sum_gaussWeight_ofMeasure μ hmom hinf (Fin.pos j)] at hpart
  linarith [chebyshevMarkovStieltjes_Ici_le μ hmom hinf n j]

private lemma sum_gaussWeight_filter_sub (L : PositiveMomentFunctional) (n : ℕ)
    (p q r : Fin n → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (hpq : ∀ k, q k → p k) (hr : ∀ k, r k ↔ p k ∧ ¬ q k) :
    ∑ k ∈ Finset.univ.filter r, gaussWeight L n k =
      ∑ k ∈ Finset.univ.filter p, gaussWeight L n k -
        ∑ k ∈ Finset.univ.filter q, gaussWeight L n k := by
  have h := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter p) q (gaussWeight L n)
  rw [show (Finset.univ.filter p).filter q = Finset.univ.filter q by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun hk ↦ ⟨hpq k hk, hk⟩⟩,
    show (Finset.univ.filter p).filter (fun k ↦ ¬ q k) = Finset.univ.filter r by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr]] at h
  linarith

/-- Chebyshev–Markov–Stieltjes upper bound on the closed node interval `[x_i, x_j]`. -/
theorem chebyshevMarkovStieltjes_Icc_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hinf : (Measure.support μ).Infinite)
    (n : ℕ) {i j : Fin n} (hij : i ≤ j) :
    let L := PositiveMomentFunctional.ofMeasure μ hmom hinf
    μ.real (Set.Icc (orthogZero L n i) (orthogZero L n j)) ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ k ∧ k ≤ j), gaussWeight L n k := by
  intro L
  have hmeas : μ.real (Set.Icc (orthogZero L n i) (orthogZero L n j)) =
      μ.real (Set.Iic (orthogZero L n j)) - μ.real (Set.Iio (orthogZero L n i)) := by
    rw [show Set.Icc (orthogZero L n i) (orthogZero L n j) =
        Set.Iic (orthogZero L n j) \ Set.Iio (orthogZero L n i) by ext t; simp [Set.mem_Icc]]
    exact MeasureTheory.measureReal_sdiff (fun _ ht ↦
      (lt_of_lt_of_le ht ((strictMono_orthogZero L n).monotone hij)).le) measurableSet_Iio
  have hpart := sum_gaussWeight_filter_sub L n (· ≤ j) (· < i) (fun k ↦ i ≤ k ∧ k ≤ j)
    (fun _ h ↦ h.le.trans hij) (fun _ ↦ by rw [not_lt, and_comm])
  linarith [chebyshevMarkovStieltjes_Iic_le μ hmom hinf n j,
    chebyshevMarkovStieltjes_le_Iio μ hmom hinf n i]

/-- Chebyshev–Markov–Stieltjes lower bound on the open node interval `(x_i, x_j)`. -/
theorem chebyshevMarkovStieltjes_le_Ioo (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hinf : (Measure.support μ).Infinite)
    (n : ℕ) {i j : Fin n} (hij : i ≤ j) :
    let L := PositiveMomentFunctional.ofMeasure μ hmom hinf
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < j), gaussWeight L n k ≤
      μ.real (Set.Ioo (orthogZero L n i) (orthogZero L n j)) := by
  intro L; rcases eq_or_lt_of_le hij with rfl | hij_lt
  · rw [show Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < i) = ∅ by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; exact fun h ↦ lt_asymm h.1 h.2, Finset.sum_empty]
    exact MeasureTheory.measureReal_nonneg
  · have hmeas : μ.real (Set.Ioo (orthogZero L n i) (orthogZero L n j)) =
        μ.real (Set.Iio (orthogZero L n j)) - μ.real (Set.Iic (orthogZero L n i)) := by
      rw [show Set.Ioo (orthogZero L n i) (orthogZero L n j) =
          Set.Iio (orthogZero L n j) \ Set.Iic (orthogZero L n i) by ext t; simp [Set.mem_Ioo]]
      exact MeasureTheory.measureReal_sdiff
        (fun _ ht ↦ lt_of_le_of_lt ht (strictMono_orthogZero L n hij_lt)) measurableSet_Iic
    have hpart := sum_gaussWeight_filter_sub L n (· < j) (· ≤ i) (fun k ↦ i < k ∧ k < j)
      (fun _ h ↦ h.trans_lt hij_lt) (fun _ ↦ by rw [not_le, and_comm])
    linarith [chebyshevMarkovStieltjes_le_Iio μ hmom hinf n j,
      chebyshevMarkovStieltjes_Iic_le μ hmom hinf n i]

/-! ### Section 4: Szegő–Weierstrass Convergence for Continuous Functions -/

/-- **Szegő–Weierstrass convergence**: for any finite Borel measure `μ` with infinite support inside
`[a, b]`, the `n`-point Gauss–Christoffel quadrature converges to `∫ x, f x ∂μ` for every function
`f` continuous on `[a, b]`. -/
theorem tendsto_gaussQuadrature_of_continuousOn (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hinf : (Measure.support μ).Infinite)
    {a b : ℝ} (hsupp : Measure.support μ ⊆ Set.Icc a b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    Filter.Tendsto
      (fun n : ℕ ↦ gaussQuadrature (PositiveMomentFunctional.ofMeasure μ hmom hinf) n f)
      Filter.atTop (𝓝 (∫ x : ℝ, f x ∂μ)) := by
  set L := PositiveMomentFunctional.ofMeasure μ hmom hinf; have hL1_pos : 0 < L 1 := L.apply_one_pos
  have hint_f : Integrable f μ := integrable_of_continuousOn_Icc hsupp hf
  rw [Metric.tendsto_atTop]; intro ε hε; set δ := ε / (3 * L 1)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b f hf δ (by positivity)
  refine ⟨p.natDegree + 1, fun n hn ↦ ?_⟩; have hn1 : 1 ≤ n := by omega
  have hex : gaussQuadrature L n (fun x ↦ p.eval x) = ∫ x : ℝ, p.eval x ∂μ := by
    rw [gaussQuadrature_exact_of_degree_lt L n (Polynomial.degree_le_natDegree.trans_lt
      (by exact_mod_cast (by omega : p.natDegree < 2 * n))),
      PositiveMomentFunctional.ofMeasure_apply]
  have hx : ∀ j : Fin n, orthogZero L n j ∈ Set.Icc a b := fun j ↦ Set.Ioo_subset_Icc_self
    ((orthogPoly_roots_real_simple_in_support μ hmom hinf hsupp n).2.2.2.2.2 j)
  have hquad_err : |gaussQuadrature L n f - gaussQuadrature L n (fun x ↦ p.eval x)| ≤ L 1 * δ := by
    rw [← gaussQuadrature_sub, gaussQuadrature_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, sum_gaussWeight L hn1]))
    rw [abs_mul, abs_of_pos (gaussWeight_pos L n j), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hp _ (hx j)).le (gaussWeight_pos L n j).le
  have hint_err : |∫ x : ℝ, p.eval x ∂μ - ∫ x : ℝ, f x ∂μ| ≤ L 1 * δ := by
    have hint_p := integrable_eval_of_moments' hmom p
    rw [← MeasureTheory.integral_sub hint_p hint_f]
    have hae : ∀ᵐ x ∂μ, ‖p.eval x - f x‖ ≤ δ := by
      filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx_s; exact (hp x (hsupp hx_s)).le
    have hconst : ∫ _ : ℝ, δ ∂μ = L 1 * δ := by
      rw [MeasureTheory.integral_const, smul_eq_mul, PositiveMomentFunctional.ofMeasure_apply]
      simp [smul_eq_mul]
    have hnorm : |∫ x : ℝ, (p.eval x - f x) ∂μ| ≤ ∫ x : ℝ, ‖p.eval x - f x‖ ∂μ := by
      simpa [Real.norm_eq_abs] using
        MeasureTheory.norm_integral_le_integral_norm (fun x ↦ p.eval x - f x)
    exact hnorm.trans (hconst ▸ MeasureTheory.integral_mono_ae (hint_p.sub hint_f).norm
      (integrable_const δ) hae)
  rw [Real.dist_eq]
  have htri := abs_add_le (gaussQuadrature L n f - gaussQuadrature L n (fun x ↦ p.eval x))
    (∫ x : ℝ, p.eval x ∂μ - ∫ x : ℝ, f x ∂μ)
  rw [show (gaussQuadrature L n f - gaussQuadrature L n (fun x ↦ p.eval x)) +
    (∫ x : ℝ, p.eval x ∂μ - ∫ x : ℝ, f x ∂μ) = gaussQuadrature L n f - ∫ x : ℝ, f x ∂μ by
      rw [hex]; ring] at htri
  have : 2 * (L 1 * δ) = 2 / 3 * ε := by simp only [δ]; field_simp [hL1_pos.ne']
  linarith

/-! ### Section 5: Concrete Non-Vacuity & Sharpness Witness (2-Point Gauss–Legendre) -/

/-- Concrete non-vacuity and sharpness witness for 2-point Gauss–Legendre quadrature on `(-1, 1)`:
nodes `± (√3)⁻¹`, weights `w₀ = w₁ = 1`, exact integration on `X ^ 3`, and exact error
`8 / 45` on `X ^ 4` matching Markov's remainder formula. -/
theorem legendre_gaussQuadrature_twoPoint_witness :
    ∃ L : PositiveMomentFunctional,
      (∀ p : ℝ[X], L p = ∫ x in Set.Ioo (-1 : ℝ) 1, p.eval x) ∧
      orthogZero L 2 0 = -(Real.sqrt 3)⁻¹ ∧ orthogZero L 2 1 = (Real.sqrt 3)⁻¹ ∧
      gaussWeight L 2 0 = 1 ∧ gaussWeight L 2 1 = 1 ∧
      gaussQuadrature L 2 (fun x ↦ x ^ 3) = 0 ∧ L (X ^ 3) = 0 ∧
      gaussQuadrature L 2 (fun x ↦ x ^ 4) = 2 / 9 ∧ L (X ^ 4) = 2 / 5 ∧
      L (X ^ 4) - gaussQuadrature L 2 (fun x ↦ x ^ 4) = 8 / 45 := by
  obtain ⟨L, hL, _, hx20, hx21, _, _, _⟩ := legendre_zeros_interlacing_christoffel_witness
  have hpow (k : ℕ) : L (X ^ k) = ((1 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ (k + 1)) / (k + 1 : ℝ) := by
    have hi := integral_pow (a := (-1 : ℝ)) (b := 1) k
    rw [intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at hi
    rw [hL]; simpa using hi
  have ⟨hL1, hLX, hLX3, hLX4⟩ : L 1 = 2 ∧ L X = 0 ∧ L (X ^ 3) = 0 ∧ L (X ^ 4) = 2 / 5 :=
    ⟨by have h := hpow 0; norm_num at h; exact h, by have h := hpow 1; norm_num at h; exact h,
     by have h := hpow 3; norm_num at h; exact h, by have h := hpow 4; norm_num at h; exact h⟩
  have hex1 : gaussWeight L 2 0 + gaussWeight L 2 1 = 2 := by
    simpa [gaussQuadrature_def, Fin.sum_univ_two, hL1] using
      gaussQuadrature_exact_of_degree_lt L 2 (p := 1) (by simp)
  have hexX : gaussWeight L 2 0 * (-(Real.sqrt 3)⁻¹) + gaussWeight L 2 1 * (Real.sqrt 3)⁻¹ = 0 := by
    simpa [gaussQuadrature_def, Fin.sum_univ_two, hx20, hx21, hLX] using
      gaussQuadrature_exact_of_degree_lt L 2 (p := X) (by rw [Polynomial.degree_X]; decide)
  have hw_eq : gaussWeight L 2 0 = gaussWeight L 2 1 := mul_right_cancel₀
    (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne') (by linarith)
  have ⟨hw0, hw1⟩ : gaussWeight L 2 0 = 1 ∧ gaussWeight L 2 1 = 1 := ⟨by linarith, by linarith⟩
  have hq4 : gaussQuadrature L 2 (fun x ↦ x ^ 4) = 2 / 9 := by
    simp only [gaussQuadrature_def, Fin.sum_univ_two, hx20, hx21, hw0, hw1, one_mul, even_two,
      Even.neg_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  exact ⟨L, hL, hx20, hx21, hw0, hw1,
    by simp [gaussQuadrature_def, Fin.sum_univ_two, hx20, hx21, hw0, hw1]; ring,
    hLX3, hq4, hLX4, by rw [hLX4, hq4]; norm_num⟩

end Analysis.FavardChristoffelGauss

end
