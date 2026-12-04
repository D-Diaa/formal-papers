module

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation

/-!
# Gram Polynomials: Definitions and Basic Properties

Symmetric equidistant nodes on `[-1, 1]`, discrete inner products on real polynomials, the
Dahlquist–Björck recurrence coefficients `gramRecAlpha` and `gramGamma`, and the orthonormal Gram
polynomials `gramPoly` (discrete Legendre orthogonal polynomials) with their degree, leading
coefficient, and parity properties, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.Polynomial.equidistantSymmNode`: symmetric equidistant nodes on `[-1, 1]`.
* `PaperLib.Polynomial.discreteInner`: discrete inner product on `ℝ[X]` at an arbitrary finite
  node family.
* `PaperLib.Polynomial.discreteEquidistantInner`: the symmetric equidistant discrete inner product
  on `N + 1` nodes in `[-1, 1]`.
* `PaperLib.Polynomial.gramRecAlpha`, `PaperLib.Polynomial.gramGamma`: Dahlquist–Björck
  three-term recurrence coefficients.
* `PaperLib.Polynomial.gramPoly`, `PaperLib.Polynomial.gramPolyInt`: orthonormal Gram polynomials
  on `N + 1` symmetric equidistant nodes and their integer-indexed extension (`G_{-1} = 0`).

## Main results

* `PaperLib.Polynomial.equidistantSymmNode_eq_equidistantUnitNodes`,
  `PaperLib.Polynomial.equidistantSymmNode_zero`, `PaperLib.Polynomial.equidistantSymmNode_last`,
  `PaperLib.Polynomial.equidistantSymmNode_mem_Icc`,
  `PaperLib.Polynomial.strictMono_equidistantSymmNode`,
  `PaperLib.Polynomial.injective_equidistantSymmNode`,
  `PaperLib.Polynomial.equidistantSymmNode_rev`:
  endpoint evaluations, containment in `[-1, 1]`, strict monotonicity, injectivity, and reflection
  symmetry of the symmetric equidistant nodes.
* `PaperLib.Polynomial.discreteInner_comm`, `PaperLib.Polynomial.discreteInner_mul_X`,
  `PaperLib.Polynomial.discreteInner_self_nonneg`,
  `PaperLib.Polynomial.discreteEquidistantInner_comp_neg_X`,
  `PaperLib.Polynomial.discreteEquidistantInner_X_mul_self_eq_zero_of_parity`:
  bilinearity, self-adjointness of multiplication by `X`, nonnegativity, reflection invariance,
  and parity vanishing of the discrete inner product.
* `PaperLib.Polynomial.gramRecAlpha_pos`, `PaperLib.Polynomial.gramGamma_pos`,
  `PaperLib.Polynomial.gramGamma_two_one`:
  positivity of the recurrence coefficients for `1 ≤ N` and `m < N`, and explicit `N = 2` values.
* `PaperLib.Polynomial.inv_sqrt_add_one_eq_rpow`, `PaperLib.Polynomial.gramPolyInt_succ`,
  `PaperLib.Polynomial.natDegree_gramPoly_le`, `PaperLib.Polynomial.degree_gramPoly_le`,
  `PaperLib.Polynomial.gramPoly_comp_neg_X`, `PaperLib.Polynomial.coeff_gramPoly_self`,
  `PaperLib.Polynomial.leadingCoeff_gramPoly_pos`, `PaperLib.Polynomial.natDegree_gramPoly`,
  `PaperLib.Polynomial.gramPoly_ne_zero`:
  unified three-term recurrence, exact degree `m` (`0 ≤ m ≤ N`), positive leading coefficient,
  parity, and concrete witnesses for `N = 2` and `N = 0`.

## References

* G. Szegő, *Orthogonal Polynomials*, American Mathematical Society Colloquium Publications,
  Vol. 23, 1939, DOI: 10.1090/coll/023.
* Å. Björck, *Numerical Methods for Least Squares Problems*, SIAM, 1996,
  DOI: 10.1137/1.9781611971484.
* A. B. J. Kuijlaars and E. A. Rakhmanov, *Zero distributions for discrete orthogonal polynomials*,
  J. Comput. Appl. Math. **99** (1998), no. 1–2, 255–274, DOI: 10.1016/s0377-0427(98)00161-7.
* M. E. H. Ismail, I. Nikolova, and P. Simeonov, *Difference Equations and Discriminants for
  Discrete Orthogonal Polynomials*, Ramanujan J. **8** (2005), no. 4, 475–502,
  DOI: 10.1007/s11139-005-0276-z.
* A. Ronveaux, S. Belmehdi, E. Godoy, and A. Zarzo, *Recurrence relation approach for connection
  coefficients. Applications to classical discrete orthogonal polynomials*, CRM Proc. Lecture
  Notes **9** (1996), 319–335, DOI: 10.1090/crmp/009/29.
-/

public section

open scoped Polynomial
open Polynomial

namespace PaperLib.Polynomial

/-! ### Symmetric equidistant nodes on `[-1, 1]` -/

/-- Symmetric equidistant nodes on `[-1, 1]`: `i ↦ -1 + 2 * i / N` for `1 ≤ N`, and `0` when
`N = 0`. -/
noncomputable def equidistantSymmNode (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  if N = 0 then 0 else -1 + 2 * (i : ℝ) / (N : ℝ)

theorem equidistantSymmNode_def (N : ℕ) :
    equidistantSymmNode N = fun i : Fin (N + 1) ↦
      if N = 0 then 0 else -1 + 2 * (i : ℝ) / (N : ℝ) := by
  rfl

@[grind =]
theorem equidistantSymmNode_apply (N : ℕ) (i : Fin (N + 1)) :
    equidistantSymmNode N i = if N = 0 then 0 else -1 + 2 * (i : ℝ) / (N : ℝ) := by
  rfl

/-- For `1 ≤ N`, `equidistantSymmNode N i` is the affine image `-1 + 2 * t_i` of
`Quadrature.equidistantUnitNodes N i`. -/
theorem equidistantSymmNode_eq_equidistantUnitNodes {N : ℕ} (hN : 1 ≤ N) (i : Fin (N + 1)) :
    equidistantSymmNode N i = -1 + 2 * Quadrature.equidistantUnitNodes N i := by
  have hN0 : N ≠ 0 := Nat.one_le_iff_ne_zero.mp hN
  simp only [equidistantSymmNode_apply, Quadrature.equidistantUnitNodes_apply, hN0, ↓reduceIte,
    mul_div_assoc']

/-- For `1 ≤ N`, the first symmetric equidistant node is `-1`. -/
theorem equidistantSymmNode_zero {N : ℕ} (hN : 1 ≤ N) : equidistantSymmNode N 0 = -1 := by
  rw [equidistantSymmNode_eq_equidistantUnitNodes hN, Quadrature.equidistantUnitNodes_zero]
  norm_num

/-- For `1 ≤ N`, the last symmetric equidistant node is `1`. -/
theorem equidistantSymmNode_last {N : ℕ} (hN : 1 ≤ N) :
    equidistantSymmNode N (Fin.last N) = 1 := by
  rw [equidistantSymmNode_eq_equidistantUnitNodes hN, Quadrature.equidistantUnitNodes_last hN]
  norm_num

/-- Every symmetric equidistant node lies in `[-1, 1]`. -/
theorem equidistantSymmNode_mem_Icc (N : ℕ) (i : Fin (N + 1)) :
    equidistantSymmNode N i ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hN : N = 0
  · subst hN; simp [equidistantSymmNode_apply]
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
    have hu := Quadrature.equidistantUnitNodes_mem_Icc N i
    rw [equidistantSymmNode_eq_equidistantUnitNodes hN1]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- For `1 ≤ N`, the symmetric equidistant nodes are strictly increasing. -/
theorem strictMono_equidistantSymmNode {N : ℕ} (hN : 1 ≤ N) :
    StrictMono (equidistantSymmNode N) := by
  intro i j hij
  rw [equidistantSymmNode_eq_equidistantUnitNodes hN,
    equidistantSymmNode_eq_equidistantUnitNodes hN]
  linarith [Quadrature.strictMono_equidistantUnitNodes hN hij]

/-- For every `N : ℕ`, the symmetric equidistant nodes are pairwise distinct. -/
theorem injective_equidistantSymmNode (N : ℕ) :
    Function.Injective (equidistantSymmNode N) := by
  cases N with
  | zero => intro i j _; fin_cases i; fin_cases j; rfl
  | succ m => exact (strictMono_equidistantSymmNode (Nat.succ_pos m)).injective

/-- Reflection symmetry of the symmetric equidistant nodes: `x_{N - i} = -x_i`. -/
theorem equidistantSymmNode_rev (N : ℕ) (i : Fin (N + 1)) :
    equidistantSymmNode N i.rev = -equidistantSymmNode N i := by
  by_cases hN : N = 0
  · simp [equidistantSymmNode_apply, hN]
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hi : (i : ℕ) ≤ N := Nat.le_of_lt_succ i.isLt
    have hrev : ((i.rev : ℕ) : ℝ) = (N : ℝ) - (i : ℝ) := by
      rw [Fin.val_rev, Nat.add_sub_add_right, Nat.cast_sub hi]
    simp only [equidistantSymmNode_apply, hN, ↓reduceIte, hrev]
    field_simp [hN_ne]
    ring

/-! ### Discrete inner product on real polynomials -/

/-- The discrete inner product `∑ i ∈ s, p.eval (x i) * q.eval (x i)` on `ℝ[X]` associated
with a finite index set `s` and real nodes `x : ι → ℝ`. -/
def discreteInner {ι : Type*} (s : Finset ι) (x : ι → ℝ) (p q : ℝ[X]) : ℝ :=
  ∑ i ∈ s, p.eval (x i) * q.eval (x i)

theorem discreteInner_def {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    discreteInner s x = fun p q ↦ ∑ i ∈ s, p.eval (x i) * q.eval (x i) := by
  rfl

@[grind =]
theorem discreteInner_apply {ι : Type*} (s : Finset ι) (x : ι → ℝ) (p q : ℝ[X]) :
    discreteInner s x p q = ∑ i ∈ s, p.eval (x i) * q.eval (x i) := by
  rfl

section DiscreteInner

variable {ι : Type*} (s : Finset ι) (x : ι → ℝ)

/-- Symmetry of the discrete inner product. -/
theorem discreteInner_comm (p q : ℝ[X]) :
    discreteInner s x p q = discreteInner s x q p :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Vanishing of `discreteInner` with `0` on the left. -/
theorem discreteInner_zero_left (q : ℝ[X]) : discreteInner s x 0 q = 0 := by
  simp [discreteInner_apply]

/-- Vanishing of `discreteInner` with `0` on the right. -/
theorem discreteInner_zero_right (p : ℝ[X]) : discreteInner s x p 0 = 0 := by
  simp [discreteInner_apply]

/-- Additivity of `discreteInner` in the left argument. -/
theorem discreteInner_add_left (p₁ p₂ q : ℝ[X]) :
    discreteInner s x (p₁ + p₂) q = discreteInner s x p₁ q + discreteInner s x p₂ q := by
  simp [discreteInner_apply, add_mul, Finset.sum_add_distrib]

/-- Additivity of `discreteInner` in the right argument. -/
theorem discreteInner_add_right (p q₁ q₂ : ℝ[X]) :
    discreteInner s x p (q₁ + q₂) = discreteInner s x p q₁ + discreteInner s x p q₂ := by
  simp [discreteInner_apply, mul_add, Finset.sum_add_distrib]

/-- Negation in the left argument of `discreteInner`. -/
theorem discreteInner_neg_left (p q : ℝ[X]) :
    discreteInner s x (-p) q = -discreteInner s x p q := by
  simp [discreteInner_apply, Finset.sum_neg_distrib]

/-- Negation in the right argument of `discreteInner`. -/
theorem discreteInner_neg_right (p q : ℝ[X]) :
    discreteInner s x p (-q) = -discreteInner s x p q := by
  simp [discreteInner_apply, Finset.sum_neg_distrib]

/-- Subtractivity in the left argument of `discreteInner`. -/
theorem discreteInner_sub_left (p₁ p₂ q : ℝ[X]) :
    discreteInner s x (p₁ - p₂) q = discreteInner s x p₁ q - discreteInner s x p₂ q := by
  simp [discreteInner_apply, sub_mul, Finset.sum_sub_distrib]

/-- Subtractivity in the right argument of `discreteInner`. -/
theorem discreteInner_sub_right (p q₁ q₂ : ℝ[X]) :
    discreteInner s x p (q₁ - q₂) = discreteInner s x p q₁ - discreteInner s x p q₂ := by
  simp [discreteInner_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity in the left argument of `discreteInner`. -/
theorem discreteInner_smul_left (c : ℝ) (p q : ℝ[X]) :
    discreteInner s x (c • p) q = c * discreteInner s x p q := by
  simp [discreteInner_apply, Finset.mul_sum, mul_assoc]

/-- Scalar homogeneity in the right argument of `discreteInner`. -/
theorem discreteInner_smul_right (c : ℝ) (p q : ℝ[X]) :
    discreteInner s x p (c • q) = c * discreteInner s x p q := by
  simp [discreteInner_apply, Finset.mul_sum, mul_left_comm]

/-- Constant-polynomial scaling in the left argument of `discreteInner`. -/
theorem discreteInner_C_mul_left (c : ℝ) (p q : ℝ[X]) :
    discreteInner s x (C c * p) q = c * discreteInner s x p q := by
  rw [← smul_eq_C_mul, discreteInner_smul_left]

/-- Constant-polynomial scaling in the right argument of `discreteInner`. -/
theorem discreteInner_C_mul_right (c : ℝ) (p q : ℝ[X]) :
    discreteInner s x p (C c * q) = c * discreteInner s x p q := by
  rw [← smul_eq_C_mul, discreteInner_smul_right]

/-- Self-adjointness of multiplication by `X` with respect to `discreteInner`. -/
theorem discreteInner_mul_X (p q : ℝ[X]) :
    discreteInner s x (X * p) q = discreteInner s x p (X * q) := by
  simp only [discreteInner_apply, eval_mul, eval_X]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of the discrete quadratic form `discreteInner s x p p`. -/
theorem discreteInner_self_nonneg (p : ℝ[X]) : 0 ≤ discreteInner s x p p :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Finite-sum linearity in the left argument of `discreteInner`. -/
theorem discreteInner_sum_left {κ : Type*} (t : Finset κ) (f : κ → ℝ[X]) (q : ℝ[X]) :
    discreteInner s x (∑ k ∈ t, f k) q = ∑ k ∈ t, discreteInner s x (f k) q := by
  simp only [discreteInner_apply, eval_finsetSum, Finset.sum_mul]
  exact Finset.sum_comm

/-- Finite-sum linearity in the right argument of `discreteInner`. -/
theorem discreteInner_sum_right {κ : Type*} (p : ℝ[X]) (t : Finset κ) (f : κ → ℝ[X]) :
    discreteInner s x p (∑ k ∈ t, f k) = ∑ k ∈ t, discreteInner s x p (f k) := by
  simp only [discreteInner_apply, eval_finsetSum, Finset.mul_sum]
  exact Finset.sum_comm

end DiscreteInner

/-- The symmetric equidistant discrete inner product on `N + 1` nodes in `[-1, 1]`. -/
noncomputable def discreteEquidistantInner (N : ℕ) (p q : ℝ[X]) : ℝ :=
  discreteInner Finset.univ (equidistantSymmNode N) p q

theorem discreteEquidistantInner_def (N : ℕ) :
    discreteEquidistantInner N = discreteInner Finset.univ (equidistantSymmNode N) := by
  rfl

@[grind =]
theorem discreteEquidistantInner_apply (N : ℕ) (p q : ℝ[X]) :
    discreteEquidistantInner N p q =
      ∑ i : Fin (N + 1),
        p.eval (equidistantSymmNode N i) * q.eval (equidistantSymmNode N i) := by
  rfl

/-- Reflection invariance of `discreteEquidistantInner` under `X ↦ -X`. -/
theorem discreteEquidistantInner_comp_neg_X (N : ℕ) (p q : ℝ[X]) :
    discreteEquidistantInner N (p.comp (-X)) (q.comp (-X)) = discreteEquidistantInner N p q := by
  simp only [discreteEquidistantInner_apply, eval_comp, eval_neg, eval_X]
  calc ∑ i : Fin (N + 1), p.eval (-equidistantSymmNode N i) * q.eval (-equidistantSymmNode N i)
      = ∑ i : Fin (N + 1),
          p.eval (equidistantSymmNode N (Fin.revPerm i)) *
            q.eval (equidistantSymmNode N (Fin.revPerm i)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Fin.revPerm_apply, equidistantSymmNode_rev]
    _ = ∑ i : Fin (N + 1), p.eval (equidistantSymmNode N i) * q.eval (equidistantSymmNode N i) :=
        Equiv.sum_comp Fin.revPerm fun i ↦
          p.eval (equidistantSymmNode N i) * q.eval (equidistantSymmNode N i)

/-- Parity vanishing: if `p(-X) = s * p(X)` with `s = 1` or `s = -1`, then
`discreteEquidistantInner N (X * p) p = 0`. -/
theorem discreteEquidistantInner_X_mul_self_eq_zero_of_parity (N : ℕ) {p : ℝ[X]} {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hp : p.comp (-X) = C s * p) :
    discreteEquidistantInner N (X * p) p = 0 := by
  have hcomp := discreteEquidistantInner_comp_neg_X N (X * p) p
  rw [mul_comp, X_comp, hp] at hcomp
  have hneg : (-X) * (C s * p) = -(C s * (X * p)) := by ring
  rw [hneg, discreteEquidistantInner_def, discreteInner_neg_left, discreteInner_C_mul_left,
    discreteInner_C_mul_right, ← discreteEquidistantInner_def] at hcomp
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [← mul_assoc, hs2, one_mul] at hcomp
  linarith

/-! ### Dahlquist–Björck recurrence coefficients and Gram polynomials -/

/-- The Dahlquist–Björck recurrence multiplier `α_{m, N}` for orthonormal Gram polynomials on
`N + 1` equidistant nodes in `[-1, 1]`. -/
noncomputable def gramRecAlpha (N m : ℕ) : ℝ :=
  (N : ℝ) / ((m : ℝ) + 1) *
    Real.sqrt ((4 * ((m : ℝ) + 1) ^ 2 - 1) / (((N : ℝ) + 1) ^ 2 - ((m : ℝ) + 1) ^ 2))

theorem gramRecAlpha_def (N m : ℕ) :
    gramRecAlpha N m = (N : ℝ) / ((m : ℝ) + 1) *
      Real.sqrt ((4 * ((m : ℝ) + 1) ^ 2 - 1) / (((N : ℝ) + 1) ^ 2 - ((m : ℝ) + 1) ^ 2)) := by
  rfl

/-- The Dahlquist–Björck three-term shift coefficient `γ_{m, N} = α_{m, N} / α_{m - 1, N}`
with the convention `α_{-1, N} = 1`. -/
noncomputable def gramGamma (N m : ℕ) : ℝ :=
  gramRecAlpha N m / (if m = 0 then 1 else gramRecAlpha N (m - 1))

theorem gramGamma_def (N m : ℕ) :
    gramGamma N m = gramRecAlpha N m / (if m = 0 then 1 else gramRecAlpha N (m - 1)) := by
  rfl

@[simp, grind =]
theorem gramGamma_zero (N : ℕ) : gramGamma N 0 = gramRecAlpha N 0 := by
  simp [gramGamma_def]

@[simp, grind =]
theorem gramGamma_succ (N m : ℕ) :
    gramGamma N (m + 1) = gramRecAlpha N (m + 1) / gramRecAlpha N m := by
  simp [gramGamma_def]

/-- Positivity of `gramRecAlpha N m` for `1 ≤ N` and `m < N`. -/
theorem gramRecAlpha_pos {N m : ℕ} (hN : 1 ≤ N) (hm : m < N) : 0 < gramRecAlpha N m := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hm1_ge : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hnum : (0 : ℝ) < 4 * ((m : ℝ) + 1) ^ 2 - 1 := by nlinarith [hm1_ge]
  have hm1_lt : (m : ℝ) + 1 < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hm
  have hden : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 - ((m : ℝ) + 1) ^ 2 := by nlinarith [hm1_ge, hm1_lt]
  rw [gramRecAlpha_def]
  exact mul_pos (div_pos hN_pos (by positivity)) (Real.sqrt_pos.mpr (div_pos hnum hden))

/-- Nonvanishing of `gramRecAlpha N m` for `1 ≤ N` and `m < N`. -/
theorem gramRecAlpha_ne_zero {N m : ℕ} (hN : 1 ≤ N) (hm : m < N) : gramRecAlpha N m ≠ 0 :=
  (gramRecAlpha_pos hN hm).ne'

/-- Positivity of `gramGamma N m` for `1 ≤ N` and `m < N`. -/
theorem gramGamma_pos {N m : ℕ} (hN : 1 ≤ N) (hm : m < N) : 0 < gramGamma N m := by
  cases m with
  | zero => rw [gramGamma_zero]; exact gramRecAlpha_pos hN hm
  | succ k =>
    rw [gramGamma_succ]
    exact div_pos (gramRecAlpha_pos hN hm) (gramRecAlpha_pos hN (Nat.lt_of_succ_lt hm))

/-- Closed-form evaluation `gramRecAlpha 2 0 = √(3 / 2)`. -/
theorem gramRecAlpha_two_zero : gramRecAlpha 2 0 = Real.sqrt (3 / 2) := by
  rw [gramRecAlpha_def]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

/-- Closed-form evaluation `gramRecAlpha 2 1 = √3`. -/
theorem gramRecAlpha_two_one : gramRecAlpha 2 1 = Real.sqrt 3 := by
  rw [gramRecAlpha_def]
  norm_num

/-- Closed-form evaluation `gramGamma 2 1 = √2`. -/
theorem gramGamma_two_one : gramGamma 2 1 = Real.sqrt 2 := by
  rw [gramGamma_succ, gramRecAlpha_two_one, gramRecAlpha_two_zero]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

/-- The `m`-th orthonormal Gram polynomial `G_m` on `N + 1` equidistant nodes in `[-1, 1]`,
defined by the Dahlquist–Björck three-term recurrence. -/
noncomputable def gramPoly (N : ℕ) : ℕ → ℝ[X]
  | 0 => C ((Real.sqrt ((N : ℝ) + 1))⁻¹)
  | 1 => C (gramRecAlpha N 0) * X * gramPoly N 0
  | m + 2 => C (gramRecAlpha N (m + 1)) * X * gramPoly N (m + 1) -
      C (gramGamma N (m + 1)) * gramPoly N m

/-- Equivalence between `(Real.sqrt ((N : ℝ) + 1))⁻¹` and `((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))`. -/
theorem inv_sqrt_add_one_eq_rpow (N : ℕ) :
    (Real.sqrt ((N : ℝ) + 1))⁻¹ = ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]

@[simp, grind =]
theorem gramPoly_zero (N : ℕ) : gramPoly N 0 = C ((Real.sqrt ((N : ℝ) + 1))⁻¹) := by
  rfl

theorem gramPoly_one (N : ℕ) : gramPoly N 1 = C (gramRecAlpha N 0) * X * gramPoly N 0 := by
  rfl

theorem gramPoly_succ_succ (N m : ℕ) :
    gramPoly N (m + 2) =
      C (gramRecAlpha N (m + 1)) * X * gramPoly N (m + 1) -
        C (gramGamma N (m + 1)) * gramPoly N m := by
  rfl

/-- Integer-indexed extension of `gramPoly N`, vanishing for negative indices (`G_{-1} = 0`). -/
noncomputable def gramPolyInt (N : ℕ) (k : ℤ) : ℝ[X] :=
  if k < 0 then 0 else gramPoly N k.toNat

theorem gramPolyInt_def (N : ℕ) (k : ℤ) :
    gramPolyInt N k = if k < 0 then 0 else gramPoly N k.toNat := by
  rfl

@[simp, grind =]
theorem gramPolyInt_neg_one (N : ℕ) : gramPolyInt N (-1) = 0 := by
  simp [gramPolyInt_def]

@[simp, grind =]
theorem gramPolyInt_ofNat (N m : ℕ) : gramPolyInt N (m : ℤ) = gramPoly N m := by
  simp [gramPolyInt_def]

/-- Unified three-term recurrence for `gramPolyInt` valid for all `m : ℕ` (including `m = 0`). -/
theorem gramPolyInt_succ (N m : ℕ) :
    gramPolyInt N ((m : ℤ) + 1) =
      C (gramRecAlpha N m) * X * gramPolyInt N m -
        C (gramGamma N m) * gramPolyInt N ((m : ℤ) - 1) := by
  cases m with
  | zero =>
    rw [Int.natCast_zero, zero_add, zero_sub, gramPolyInt_neg_one, mul_zero, sub_zero,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, gramPolyInt_ofNat,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, gramPolyInt_ofNat, gramPoly_one]
  | succ k =>
    have h1 : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by omega
    have h2 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [h1, h2, gramPolyInt_ofNat, gramPolyInt_ofNat, gramPolyInt_ofNat, gramPoly_succ_succ]

private theorem two_step_nat_rec {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (hstep : ∀ m, P m → P (m + 1) → P (m + 2)) : ∀ m, P m := by
  intro m
  suffices h : P m ∧ P (m + 1) from h.1
  induction m with
  | zero => exact ⟨h0, h1⟩
  | succ m ih => exact ⟨ih.2, hstep m ih.1 ih.2⟩

/-- Upper bound `natDegree (gramPoly N m) ≤ m` for all `N, m : ℕ`. -/
theorem natDegree_gramPoly_le (N m : ℕ) : (gramPoly N m).natDegree ≤ m := by
  refine two_step_nat_rec (P := fun k ↦ (gramPoly N k).natDegree ≤ k) ?_ ?_ ?_ m
  · simp
  · rw [gramPoly_one, gramPoly_zero]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, add_zero]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  · intro k ih0 ih1
    rw [gramPoly_succ_succ]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have hCX : (C (gramRecAlpha N (k + 1)) * X).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans natDegree_X_le
      linarith
    · exact (natDegree_C_mul_le _ _).trans (Nat.le_trans ih0 (by omega))

/-- Upper bound `degree (gramPoly N m) ≤ m` for all `N, m : ℕ`. -/
theorem degree_gramPoly_le (N m : ℕ) : (gramPoly N m).degree ≤ m :=
  degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (natDegree_gramPoly_le N m))

/-- Parity of Gram polynomials: `G_m(-X) = (-1)^m G_m(X)` for all `N, m : ℕ`. -/
theorem gramPoly_comp_neg_X (N m : ℕ) :
    (gramPoly N m).comp (-X) = C ((-1 : ℝ) ^ m) * gramPoly N m := by
  refine two_step_nat_rec
      (P := fun k ↦ (gramPoly N k).comp (-X) = C ((-1 : ℝ) ^ k) * gramPoly N k) ?_ ?_ ?_ m
  · simp
  · rw [gramPoly_one, mul_comp, mul_comp, C_comp, X_comp, gramPoly_zero, C_comp]
    simp only [pow_one, map_neg, map_one]
    ring
  · intro k ih0 ih1
    rw [gramPoly_succ_succ, sub_comp, mul_comp, mul_comp, mul_comp, C_comp, X_comp, C_comp,
      ih0, ih1]
    simp only [pow_succ, map_mul, map_neg, map_one]
    ring

/-- Closed-form formula for the `X ^ m`-coefficient of `gramPoly N m`. -/
theorem coeff_gramPoly_self (N m : ℕ) :
    (gramPoly N m).coeff m =
      (Real.sqrt ((N : ℝ) + 1))⁻¹ * ∏ k ∈ Finset.range m, gramRecAlpha N k := by
  refine two_step_nat_rec
      (P := fun k ↦ (gramPoly N k).coeff k =
        (Real.sqrt ((N : ℝ) + 1))⁻¹ * ∏ j ∈ Finset.range k, gramRecAlpha N j) ?_ ?_ ?_ m
  · simp
  · rw [gramPoly_one, gramPoly_zero, Finset.range_one, Finset.prod_singleton]
    have hprod : C (gramRecAlpha N 0) * X * C ((Real.sqrt ((N : ℝ) + 1))⁻¹) =
        C ((Real.sqrt ((N : ℝ) + 1))⁻¹ * gramRecAlpha N 0) * X := by
      simp only [map_mul]; ring
    rw [hprod, coeff_C_mul_X]
    simp
  · intro k _ ih1
    rw [gramPoly_succ_succ, coeff_sub]
    have hlow : (C (gramGamma N (k + 1)) * gramPoly N k).coeff (k + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt (by
        have := natDegree_gramPoly_le N k; omega))
    have hmul : C (gramRecAlpha N (k + 1)) * X * gramPoly N (k + 1) =
        C (gramRecAlpha N (k + 1)) * (gramPoly N (k + 1) * X) := by ring
    rw [hlow, sub_zero, hmul, coeff_C_mul, show k + 2 = (k + 1) + 1 from rfl, coeff_mul_X, ih1]
    conv_rhs => rw [Finset.prod_range_succ]
    ring

private theorem coeff_gramPoly_self_pos {N m : ℕ} (hm : m ≤ N) :
    0 < (gramPoly N m).coeff m := by
  rw [coeff_gramPoly_self]
  refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) ?_
  refine Finset.prod_pos fun k hk ↦ ?_
  have hk_lt : k < m := Finset.mem_range.mp hk
  exact gramRecAlpha_pos (by omega) (lt_of_lt_of_le hk_lt hm)

/-- For `m ≤ N` (including `N = m = 0`), `gramPoly N m` has exact `natDegree` equal to `m`. -/
theorem natDegree_gramPoly {N m : ℕ} (hm : m ≤ N) :
    (gramPoly N m).natDegree = m :=
  le_antisymm (natDegree_gramPoly_le N m)
    (le_natDegree_of_ne_zero (coeff_gramPoly_self_pos hm).ne')

/-- For `m ≤ N` (including `N = m = 0`), the leading coefficient of `gramPoly N m` is strictly
positive. -/
theorem leadingCoeff_gramPoly_pos {N m : ℕ} (hm : m ≤ N) :
    0 < (gramPoly N m).leadingCoeff := by
  rw [leadingCoeff, natDegree_gramPoly hm]
  exact coeff_gramPoly_self_pos hm

/-- For `m ≤ N` (including `N = m = 0`), `gramPoly N m` is nonzero. -/
theorem gramPoly_ne_zero {N m : ℕ} (hm : m ≤ N) : gramPoly N m ≠ 0 :=
  leadingCoeff_ne_zero.mp (leadingCoeff_gramPoly_pos hm).ne'

/-! ### Concrete positive and negative witnesses -/

/-- Concrete evaluation of `gramPoly 2 0`. -/
theorem gramPoly_two_zero : gramPoly 2 0 = C ((Real.sqrt 3)⁻¹) := by
  rw [gramPoly_zero]; norm_num

/-- Concrete evaluation of `gramPoly 2 1`. -/
theorem gramPoly_two_one : gramPoly 2 1 = C ((Real.sqrt 2)⁻¹) * X := by
  rw [gramPoly_one, gramPoly_two_zero, gramRecAlpha_two_zero]
  have hc : Real.sqrt (3 / 2) * (Real.sqrt 3)⁻¹ = (Real.sqrt 2)⁻¹ := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    norm_num
  calc C (Real.sqrt (3 / 2)) * X * C ((Real.sqrt 3)⁻¹)
      = C (Real.sqrt (3 / 2) * (Real.sqrt 3)⁻¹) * X := by simp only [map_mul]; ring
    _ = C ((Real.sqrt 2)⁻¹) * X := by rw [hc]

/-- Concrete evaluation of `gramPoly 2 2`. -/
theorem gramPoly_two_two : gramPoly 2 2 = C ((Real.sqrt 6)⁻¹) * (C 3 * X ^ 2 - C 2) := by
  rw [gramPoly_succ_succ, gramPoly_two_one, gramPoly_two_zero, gramGamma_succ,
    gramRecAlpha_two_one, gramRecAlpha_two_zero]
  have h1 : Real.sqrt 3 * (Real.sqrt 2)⁻¹ = (Real.sqrt 6)⁻¹ * 3 := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    norm_num
  have h2 : Real.sqrt 3 / Real.sqrt (3 / 2) * (Real.sqrt 3)⁻¹ = (Real.sqrt 6)⁻¹ * 2 := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, div_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  calc C (Real.sqrt 3) * X * (C ((Real.sqrt 2)⁻¹) * X) -
        C (Real.sqrt 3 / Real.sqrt (3 / 2)) * C ((Real.sqrt 3)⁻¹)
      = C (Real.sqrt 3 * (Real.sqrt 2)⁻¹) * X ^ 2 -
          C (Real.sqrt 3 / Real.sqrt (3 / 2) * (Real.sqrt 3)⁻¹) := by
        simp only [map_mul]; ring
    _ = C ((Real.sqrt 6)⁻¹ * 3) * X ^ 2 - C ((Real.sqrt 6)⁻¹ * 2) := by rw [h1, h2]
    _ = C ((Real.sqrt 6)⁻¹) * (C 3 * X ^ 2 - C 2) := by
        simp only [map_mul, map_ofNat]; ring

/-- Concrete discrete orthonormality check for `N = 2` and `0 ≤ k, l < 3`. -/
theorem discreteEquidistantInner_gramPoly_two {k l : ℕ} (hk : k < 3) (hl : l < 3) :
    discreteEquidistantInner 2 (gramPoly 2 k) (gramPoly 2 l) = if k = l then 1 else 0 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs6_ne : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  interval_cases k <;> interval_cases l <;>
    simp only [discreteEquidistantInner_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      equidistantSymmNode_apply, Fin.val_zero, Fin.val_succ, gramPoly_two_zero, gramPoly_two_one,
      gramPoly_two_two, eval_mul, eval_sub, eval_C, eval_X, eval_pow] <;>
    norm_num <;>
    field_simp [hs3_ne, hs2_ne, hs6_ne] <;>
    nlinarith [hs3, hs2, hs6]

/-- Negative witness at `N = 0`: `gramRecAlpha 0 0 = 0`. -/
theorem gramRecAlpha_zero_zero : gramRecAlpha 0 0 = 0 := by
  simp [gramRecAlpha_def]

/-- Negative witness at `N = 0`: `gramPoly 0 1 = 0`. -/
theorem gramPoly_zero_one : gramPoly 0 1 = 0 := by
  rw [gramPoly_one, gramRecAlpha_zero_zero, map_zero, zero_mul, zero_mul]

end PaperLib.Polynomial
