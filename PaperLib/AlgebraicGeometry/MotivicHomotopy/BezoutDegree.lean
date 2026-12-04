module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Signature

/-!
# The Bezout $\mathbb{A}^1$-Brouwer Degree and Local Derivative Sum Formula

For a pointed rational morphism $\varphi = f / g : \mathbb{P}^1_K \to \mathbb{P}^1_K$
($\infty \mapsto \infty$) attached to coprime $f, g \in K[t]$ with $\deg f = n \ge 1 > \deg g$ over
a field $K$ of characteristic $\neq 2$, Cazanave classified the pointed $\mathbb{A}^1$-homotopy
class of $\varphi$ via the Grothendieck--Witt class of the order-$n$ symmetric Bezout matrix.

Over any commutative ring $R$, this module constructs the symmetric bivariate Bezout polynomial
$B_{f, g}(X, Y) \in R[X][Y]$ and order-$n$ Bezout matrix $B_n(f, g) \in M_n(R)$, proves symmetry
and quotient-algebra basis invertibility $\det B_n(f, g) \in R^\times$ when $f$ has unit degree-$n$
coefficient, $g$ has degree $< n$, and $f R[t] + g R[t] = R[t]$, defines Cazanave's quadratic
$\mathbb{A}^1$-Brouwer degree $\deg^{\mathbb{A}^1}(f / g) \in \mathrm{GW}(K)$ in
`TauCeti.WittGrothendieckRing K` with $K^\times$-scaling invariance, and proves via Vandermonde
congruence the local derivative formula $\sum_r \langle f'(\alpha_r) g(\alpha_r) \rangle =
\sum_r \langle \varphi'(\alpha_r) \rangle$ when $f$ splits into distinct roots, together with
degree-$1$ and $\mathbb{Q}$-degree-$2$ separation witnesses.

## Main declarations

* `TauCeti.lineFormClass`, `Polynomial.diffQuotPoly`, `Polynomial.bezoutPoly`,
  `Polynomial.bezoutMatrix`, `Polynomial.bezoutRegularFormClass`, `Polynomial.bezoutA1Degree`.
* `Polynomial.bezoutMatrix_isSymm`, `Polynomial.isUnit_det_bezoutMatrix`,
  `Polynomial.bezoutA1Degree_smul`,
  `Polynomial.vandermonde_mul_bezoutMatrix_mul_transpose_of_split`,
  `Polynomial.bezoutA1Degree_eq_sum_derivative`, `Polynomial.bezoutA1Degree_linear`,
  `Polynomial.bezoutA1Degree_rat_hyperbolic_ne_anisotropic`.
-/

public section

open Polynomial Matrix TauCeti
open scoped Polynomial.Bivariate Matrix

namespace TauCeti

section LineFormClass

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- The rank-one Grothendieck--Witt class $\langle a \rangle \in \mathrm{GW}(K)$ associated to a
unit $a \in K^\times$, defined via `TauCeti.toWittGrothendieck` on `⟨1, fun _ ↦ a⟩`. -/
noncomputable def lineFormClass (a : Kˣ) : WittGrothendieckRing K :=
  toWittGrothendieck (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩)

/-- Unfolded characterization of `TauCeti.lineFormClass`. -/
theorem lineFormClass_def (a : Kˣ) :
    lineFormClass a = toWittGrothendieck (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩) := by
  rw [lineFormClass]

/-- The unit class $\langle 1 \rangle$ equals $1$ in $\mathrm{GW}(K)$. -/
@[simp, grind =] theorem lineFormClass_one : lineFormClass (1 : Kˣ) = 1 := by
  rw [lineFormClass_def, RegularFormClass.mk_rankOne_one, map_one]

/-- Multiplicativity of rank-one classes:
$\langle a b \rangle = \langle a \rangle \langle b \rangle$ in $\mathrm{GW}(K)$. -/
@[simp, grind =] theorem lineFormClass_mul (a b : Kˣ) :
    lineFormClass (a * b) = lineFormClass a * lineFormClass b := by
  rw [lineFormClass_def, lineFormClass_def, lineFormClass_def, ← map_mul,
    RegularFormClass.mk_rankOne_mul_mk_rankOne]

/-- Every rank-one class is self-inverse: $\langle a \rangle \langle a \rangle = 1$. -/
@[simp, grind =]
theorem lineFormClass_mul_self (a : Kˣ) : lineFormClass a * lineFormClass a = 1 := by
  rw [lineFormClass_def, ← map_mul, RegularFormClass.mk_rankOne_mul_self, map_one]

/-- Every square unit yields the trivial rank-one class: $\langle a^2 \rangle = 1$. -/
@[simp, grind =] theorem lineFormClass_sq (a : Kˣ) : lineFormClass (a ^ 2) = 1 := by
  rw [pow_two, lineFormClass_mul, lineFormClass_mul_self]

/-- Scaling by a square unit leaves $\langle a \rangle \in \mathrm{GW}(K)$ unchanged. -/
@[grind =]
theorem lineFormClass_mul_sq (a c : Kˣ) : lineFormClass (a * c ^ 2) = lineFormClass a := by
  rw [lineFormClass_mul, lineFormClass_sq, mul_one]

/-- Inversion preserves rank-one classes: $\langle a^{-1} \rangle = \langle a \rangle$. -/
@[simp, grind =] theorem lineFormClass_inv (a : Kˣ) : lineFormClass a⁻¹ = lineFormClass a := by
  conv_lhs => rw [show a⁻¹ = a * (a⁻¹) ^ 2 by group]
  exact lineFormClass_mul_sq a a⁻¹

/-- For $a, b \in K^\times$, $\langle a / b \rangle = \langle a b \rangle$ in $\mathrm{GW}(K)$. -/
theorem lineFormClass_div (a b : Kˣ) : lineFormClass (a / b) = lineFormClass (a * b) := by
  rw [div_eq_mul_inv, lineFormClass_mul, lineFormClass_inv, ← lineFormClass_mul]

/-- Every rank-one class $\langle a \rangle \in \mathrm{GW}(K)$ has virtual rank $1$. -/
@[simp, grind =]
theorem rank_lineFormClass (a : Kˣ) : WittGrothendieckRing.rank (lineFormClass a) = 1 := by
  rw [lineFormClass_def, WittGrothendieckRing.rank_toWittGrothendieck, RegularFormClass.rank_mk,
    Nat.cast_one]

/-- Adding $\langle a \rangle$ and $\langle -a \rangle$ yields $[\mathbb{H}] \in \mathrm{GW}(K)$. -/
theorem lineFormClass_add_neg (a : Kˣ) :
    lineFormClass a + lineFormClass (-a) = toWittGrothendieck (hyperbolicClass K) := by
  rw [show (-a : Kˣ) = (-1 : Kˣ) * a by ext; simp, lineFormClass_def, lineFormClass_def,
    ← RegularFormClass.mk_rankOne_mul_mk_rankOne, ← map_add,
    RegularFormClass.mk_rankOne_add_neg_one_mul]

/-- An $n$-ary diagonal presentation $\langle w_0, \dots, w_{n-1} \rangle$ maps in $\mathrm{GW}(K)$
to $\sum_{r=0}^{n-1} \langle w_r \rangle$. -/
theorem toWittGrothendieck_mk_eq_sum_lineFormClass {n : ℕ} (w : Fin n → Kˣ) :
    toWittGrothendieck (Quotient.mk (regularFormSetoid K) ⟨n, w⟩) =
      ∑ r : Fin n, lineFormClass (w r) := by
  induction n with
  | zero =>
    have hw : (⟨0, w⟩ : RegularFormPresentation K) = ⟨0, Fin.elim0⟩ :=
      RegularFormPresentation.ext rfl fun i ↦ i.elim0
    rw [hw, ← RegularFormClass.zero_def, map_zero, Fintype.sum_empty]
  | succ n ih =>
    rw [RegularFormClass.mk_succ_eq_mk_rankOne_add, map_add, Fin.sum_univ_succ, ih,
      lineFormClass_def]

end LineFormClass

section OrderedLineFormClass

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Invertible (2 : K)]

/-- Over an ordered field, $\mathrm{signature}(\langle a \rangle)$ is $+1$ for $a > 0$ and $-1$
for $a < 0$. -/
@[simp, grind =] theorem signature_lineFormClass (a : Kˣ) :
    WittGrothendieckRing.signature (lineFormClass a) = if 0 < (a : K) then 1 else -1 := by
  rw [lineFormClass_def, WittGrothendieckRing.signature_toWittGrothendieck,
    RegularFormClass.signature_mk_rankOne]

end OrderedLineFormClass

end TauCeti

namespace Polynomial

section BivariateBezout

variable {R : Type*} [CommRing R]

/-- The bivariate difference-quotient polynomial $(f(X) - f(Y)) / (X - Y) \in R[X][Y]$ of
$f \in R[X]$, sending each monomial $a_m t^m$ to $a_m \sum_{k=0}^{m-1} X^k Y^{m-1-k}$. -/
noncomputable def diffQuotPoly (f : R[X]) : R[X][Y] :=
  f.sum fun m a ↦ CC a * ∑ k ∈ Finset.range m, C (X ^ k) * Y ^ (m - 1 - k)

/-- Unfolded definition of `Polynomial.diffQuotPoly`. -/
theorem diffQuotPoly_def (f : R[X]) :
    diffQuotPoly f =
      f.sum fun m a ↦ CC a * ∑ k ∈ Finset.range m, C (X ^ k) * Y ^ (m - 1 - k) := by
  rw [diffQuotPoly]

/-- The difference-quotient polynomial of $0$ is $0$. -/
@[simp, grind =]
theorem diffQuotPoly_zero : diffQuotPoly (0 : R[X]) = 0 := by rw [diffQuotPoly_def, sum_zero_index]

/-- The difference-quotient polynomial of a constant polynomial is $0$. -/
@[simp, grind =] theorem diffQuotPoly_C (a : R) : diffQuotPoly (C a) = 0 := by
  rw [(@monomial_zero_left R _ a).symm, diffQuotPoly_def,
    sum_monomial_index a _ (by rw [CC, map_zero, map_zero, zero_mul])]; simp

/-- Additivity of `Polynomial.diffQuotPoly`. -/
@[simp, grind =] theorem diffQuotPoly_add (f g : R[X]) :
    diffQuotPoly (f + g) = diffQuotPoly f + diffQuotPoly g :=
  sum_add_index f g _ (fun _ ↦ by rw [CC, map_zero, map_zero, zero_mul])
    (fun _ _ _ ↦ by rw [CC, map_add, map_add, add_mul])

/-- Fundamental algebraic identity $(X - Y) \cdot \mathrm{diffQuotPoly}(f)(X, Y) = f(X) - f(Y)$ in
$R[X][Y]$. -/
theorem mul_diffQuotPoly (f : R[X]) : (C X - Y) * diffQuotPoly f = C f - f.map C := by
  rw [diffQuotPoly_def, Polynomial.sum_def, Finset.mul_sum]
  have hterm : ∀ m ∈ f.support,
      (C X - Y) * (CC (f.coeff m) * ∑ k ∈ Finset.range m, C (X ^ k) * Y ^ (m - 1 - k)) =
        CC (f.coeff m) * C (X ^ m) - CC (f.coeff m) * Y ^ m := fun m _ ↦ by
    have hg := geom_sum₂_mul (C X : R[X][Y]) Y m
    simp only [C_pow] at hg ⊢; linear_combination CC (f.coeff m) * hg
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  congr 1 <;> conv_rhs => rw [f.as_sum_support_C_mul_X_pow]
  · rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ by simp [CC]
  · rw [Polynomial.map_sum]; exact Finset.sum_congr rfl fun m _ ↦ by simp [CC]

private lemma coeff_coeff_diffQuotPoly (f : R[X]) (i j : ℕ) :
    ((diffQuotPoly f).coeff j).coeff i = f.coeff (i + j + 1) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [diffQuotPoly_add, coeff_add, coeff_add, hp, hq, coeff_add]
  | monomial m a =>
    rw [diffQuotPoly_def, sum_monomial_index a _ (by rw [CC, map_zero, map_zero, zero_mul]),
      Finset.mul_sum, finsetSum_coeff, finsetSum_coeff]
    have hinner : ∀ k ∈ Finset.range m,
        ((CC a * (C (X ^ k) * Y ^ (m - 1 - k))).coeff j).coeff i =
          if k = i ∧ m = i + j + 1 then a else 0 := fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp only [CC, ← mul_assoc, ← C_mul]; rw [coeff_C_mul_X_pow]
      by_cases hj' : j = m - 1 - k
      · rw [ite_eq_left hj', coeff_C_mul_X_pow]
        by_cases hi' : i = k
        · simp [hi', show m = i + j + 1 by omega]
        · simp [hi', Ne.symm hi']
      · simp [hj', show ¬ (k = i ∧ m = i + j + 1) by omega]
    rw [Finset.sum_congr rfl hinner]
    by_cases hm : m = i + j + 1
    · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
        (fun hi' ↦ absurd (Finset.mem_range.mpr (by omega)) hi')]; simp [hm]
    · rw [coeff_monomial, Finsupp.single_apply, ite_eq_right hm]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [hm]

private lemma coeff_diffQuotPoly_eq_sum {f : R[X]} {n : ℕ}
    (hf : ∀ k, n < k → f.coeff k = 0) (j : Fin n) :
    (diffQuotPoly f).coeff j.1 =
      ∑ k : Fin n, C (if k.1 + j.1 < n then f.coeff (k.1 + j.1 + 1) else 0) * X ^ k.1 := by
  ext i; rw [coeff_coeff_diffQuotPoly, finsetSum_coeff]
  rcases lt_or_ge i n with hi | hi
  · rw [Finset.sum_eq_single ⟨i, hi⟩
      (fun k _ hki ↦ by simp [show i ≠ k.1 from fun h ↦ hki (Fin.ext h.symm)]) (by simp)]
    simp only [coeff_C_mul_X_pow, ↓reduceIte]
    by_cases hij : i + j.1 < n
    · rw [ite_eq_left hij]
    · rw [ite_eq_right hij, hf (i + j.1 + 1) (by omega)]
  · rw [hf (i + j.1 + 1) (by omega), eq_comm]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [(lt_of_lt_of_le k.2 hi).ne']

/-- The symmetric bivariate Bezout difference-quotient polynomial
$B_{f, g}(X, Y) = (f(X) g(Y) - f(Y) g(X)) / (X - Y) \in R[X][Y]$ of $(f, g) \in R[X]^2$. -/
noncomputable def bezoutPoly (f g : R[X]) : R[X][Y] :=
  diffQuotPoly f * g.map C - diffQuotPoly g * f.map C

/-- Unfolded definition of `Polynomial.bezoutPoly`. -/
theorem bezoutPoly_def (f g : R[X]) :
    bezoutPoly f g = diffQuotPoly f * g.map C - diffQuotPoly g * f.map C := by rw [bezoutPoly]

/-- Defining polynomial identity $(X - Y) B_{f, g}(X, Y) = f(X) g(Y) - f(Y) g(X)$ in $R[X][Y]$. -/
theorem mul_bezoutPoly (f g : R[X]) :
    (C X - Y) * bezoutPoly f g = C f * g.map C - f.map C * C g := by
  rw [bezoutPoly_def]
  linear_combination g.map C * mul_diffQuotPoly f - f.map C * mul_diffQuotPoly g

/-- Uniqueness characterization of $B_{f, g}(X, Y)$ in $R[X][Y]$ via regularity of $Y - X$. -/
theorem bezoutPoly_unique {f g : R[X]} {P : R[X][Y]}
    (hP : (C X - Y) * P = C f * g.map C - f.map C * C g) : P = bezoutPoly f g := by
  apply (monic_X_sub_C X : (Y - C X : R[X][Y]).Monic).isRegular.left
  linear_combination mul_bezoutPoly f g - hP

/-- The Bezout polynomial $B_{0, g}(X, Y)$ vanishes. -/
@[simp, grind =] theorem bezoutPoly_zero_left (g : R[X]) : bezoutPoly 0 g = 0 := by
  rw [bezoutPoly_def, diffQuotPoly_zero, zero_mul, Polynomial.map_zero, mul_zero, sub_self]

/-- The Bezout polynomial $B_{f, 0}(X, Y)$ vanishes. -/
@[simp, grind =] theorem bezoutPoly_zero_right (f : R[X]) : bezoutPoly f 0 = 0 := by
  rw [bezoutPoly_def, diffQuotPoly_zero, zero_mul, Polynomial.map_zero, mul_zero, sub_self]

/-- The Bezout polynomial $B_{f, f}(X, Y)$ of a polynomial with itself vanishes. -/
@[simp, grind =]
theorem bezoutPoly_self (f : R[X]) : bezoutPoly f f = 0 := by rw [bezoutPoly_def, sub_self]

/-- Antisymmetry in $(f, g)$: $B_{g, f}(X, Y) = -B_{f, g}(X, Y)$. -/
theorem bezoutPoly_comm (f g : R[X]) : bezoutPoly g f = -bezoutPoly f g := by
  rw [bezoutPoly_def, bezoutPoly_def, neg_sub]

/-- Symmetry of $B_{f, g}(X, Y)$ under exchanging $X$ and $Y$. -/
@[simp, grind =]
theorem swap_bezoutPoly (f g : R[X]) : Bivariate.swap (bezoutPoly f g) = bezoutPoly f g := by
  refine bezoutPoly_unique ?_
  have h := congrArg Bivariate.swap (mul_bezoutPoly f g)
  rw [map_mul, map_sub, map_sub, map_mul, map_mul, Bivariate.swap_X, Bivariate.swap_Y,
    Bivariate.swap_C, Bivariate.swap_map_C, Bivariate.swap_map_C, Bivariate.swap_C] at h
  linear_combination -h

/-- Constant-polynomial scaling in the first argument: $B_{c f, g} = c B_{f, g}$. -/
@[simp, grind =] theorem bezoutPoly_C_mul_left (c : R) (f g : R[X]) :
    bezoutPoly (C c * f) g = CC c * bezoutPoly f g := by
  refine (bezoutPoly_unique ?_).symm; rw [map_mul, Polynomial.map_mul, Polynomial.map_C]
  linear_combination CC c * mul_bezoutPoly f g

/-- Constant-polynomial scaling in the second argument: $B_{f, c g} = c B_{f, g}$. -/
@[simp, grind =] theorem bezoutPoly_C_mul_right (c : R) (f g : R[X]) :
    bezoutPoly f (C c * g) = CC c * bezoutPoly f g := by
  refine (bezoutPoly_unique ?_).symm; rw [map_mul, Polynomial.map_mul, Polynomial.map_C]
  linear_combination CC c * mul_bezoutPoly f g

/-- Scalar homogeneity of `Polynomial.bezoutPoly` in the first argument. -/
@[simp, grind =] theorem bezoutPoly_smul_left (c : R) (f g : R[X]) :
    bezoutPoly (c • f) g = c • bezoutPoly f g := by
  rw [smul_eq_C_mul, bezoutPoly_C_mul_left, Algebra.smul_def, coe_algebraMap_eq_CC]

/-- Scalar homogeneity of `Polynomial.bezoutPoly` in the second argument. -/
@[simp, grind =] theorem bezoutPoly_smul_right (c : R) (f g : R[X]) :
    bezoutPoly f (c • g) = c • bezoutPoly f g := by
  rw [smul_eq_C_mul, bezoutPoly_C_mul_right, Algebra.smul_def, coe_algebraMap_eq_CC]

/-- Pointwise identity $(x - y) B_{f, g}(x, y) = f(x) g(y) - f(y) g(x)$ for $(x, y) \in R^2$. -/
theorem evalEval_mul_bezoutPoly (f g : R[X]) (x y : R) :
    (x - y) * (bezoutPoly f g).evalEval x y = f.eval x * g.eval y - f.eval y * g.eval x := by
  simpa [evalEval_C, evalEval_map_C] using congrArg (evalEval x y) (mul_bezoutPoly f g)

/-- Diagonal specialization $B_{f, g}(x, x) = f'(x) g(x) - f(x) g'(x)$ over any commutative ring
$R$, obtained by specializing $Y = x$, differentiating in $X$, and evaluating at $X = x$. -/
theorem evalEval_bezoutPoly_self (f g : R[X]) (x : R) :
    (bezoutPoly f g).evalEval x x =
      f.derivative.eval x * g.eval x - f.eval x * g.derivative.eval x := by
  have hY := congrArg (Polynomial.eval (C x)) (mul_bezoutPoly f g)
  simp only [eval_mul, eval_sub, eval_C, eval_X, eval_map_apply] at hY
  have hd := congrArg Polynomial.derivative hY
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    zero_mul] at hd
  simpa [evalEval] using congrArg (Polynomial.eval x) hd

private lemma coeff_swap_bivariate (P : R[X][Y]) (i j : ℕ) :
    ((Bivariate.swap P).coeff j).coeff i = (P.coeff i).coeff j := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
    | monomial m a =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases h1 : m = j <;> by_cases h2 : n = i <;> simp [coeff_monomial, h1, h2]

/-- The order-$n$ Bezout matrix $B_n(f, g) \in M_n(R)$ whose $(i, j)$-entry is the coefficient of
$X^i Y^j$ in $B_{f, g}(X, Y)$. -/
noncomputable def bezoutMatrix (n : ℕ) (f g : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ ((bezoutPoly f g).coeff j.1).coeff i.1

/-- Unfolded definition of `Polynomial.bezoutMatrix`. -/
theorem bezoutMatrix_def (n : ℕ) (f g : R[X]) :
    bezoutMatrix n f g = Matrix.of fun i j ↦ ((bezoutPoly f g).coeff j.1).coeff i.1 := by
  rw [bezoutMatrix]

/-- The $(i, j)$-entry of $B_n(f, g)$ is the $X^i Y^j$-coefficient of $B_{f, g}(X, Y)$. -/
@[simp, grind =] theorem bezoutMatrix_apply (n : ℕ) (f g : R[X]) (i j : Fin n) :
    bezoutMatrix n f g i j = ((bezoutPoly f g).coeff j.1).coeff i.1 := by
  rw [bezoutMatrix_def, Matrix.of_apply]

/-- Symmetry of the order-$n$ Bezout matrix $B_n(f, g)^T = B_n(f, g)$ over any commutative ring
$R$. -/
theorem bezoutMatrix_isSymm (n : ℕ) (f g : R[X]) : (bezoutMatrix n f g).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, bezoutMatrix_apply, bezoutMatrix_apply,
    ← coeff_swap_bivariate (bezoutPoly f g) j.1 i.1, swap_bezoutPoly]

/-- The order-$n$ Bezout matrix equals its own transpose: $B_n(f, g)^T = B_n(f, g)$. -/
@[simp, grind =]
theorem bezoutMatrix_transpose (n : ℕ) (f g : R[X]) : (bezoutMatrix n f g)ᵀ = bezoutMatrix n f g :=
  (bezoutMatrix_isSymm n f g).eq

/-- The order-$n$ Bezout matrix $B_n(0, g)$ is zero. -/
@[simp, grind =]
theorem bezoutMatrix_zero_left (n : ℕ) (g : R[X]) : bezoutMatrix n 0 g = 0 := by ext i j; simp

/-- The order-$n$ Bezout matrix $B_n(f, 0)$ is zero. -/
@[simp, grind =]
theorem bezoutMatrix_zero_right (n : ℕ) (f : R[X]) : bezoutMatrix n f 0 = 0 := by ext i j; simp

/-- Simultaneous scalar multiplication scales the Bezout matrix quadratically:
$B_n(c f, c g) = c^2 B_n(f, g)$. -/
theorem bezoutMatrix_smul (n : ℕ) (c : R) (f g : R[X]) :
    bezoutMatrix n (c • f) (c • g) = (c * c) • bezoutMatrix n f g := by
  ext i j; rw [bezoutMatrix_apply, Matrix.smul_apply, bezoutMatrix_apply, smul_eq_mul,
    smul_eq_C_mul, smul_eq_C_mul, bezoutPoly_C_mul_left, bezoutPoly_C_mul_right]
  simp only [CC, coeff_C_mul]; ring

/-- Matrix congruence form $B_n(c f, c g) = (c I_n) B_n(f, g) (c I_n)^T$ of scalar scaling. -/
theorem bezoutMatrix_smul_eq_congr (n : ℕ) (c : R) (f g : R[X]) :
    bezoutMatrix n (c • f) (c • g) =
      (c • (1 : Matrix (Fin n) (Fin n) R)) * bezoutMatrix n f g *
        (c • (1 : Matrix (Fin n) (Fin n) R))ᵀ := by
  rw [bezoutMatrix_smul, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]

/-- Degree bound in $Y$ for $B_{f, g}(X, Y)$: when $f$ has no terms above degree $n$ and $g$ has
no terms in degree $\ge n$, $(B_{f, g}(X, Y)).\mathrm{coeff}\,j = 0$ for all $j \ge n$. -/
theorem coeff_bezoutPoly_eq_zero {f g : R[X]} {n : ℕ}
    (hf : ∀ k, n < k → f.coeff k = 0) (hg : ∀ k, n ≤ k → g.coeff k = 0)
    {j : ℕ} (hj : n ≤ j) : (bezoutPoly f g).coeff j = 0 := by
  let P := bezoutPoly f g
  have hrec : ∀ m, n ≤ m → P.coeff m = X * P.coeff (m + 1) := fun m hm ↦ by
    have heq := congrArg (fun Q : R[X][Y] ↦ Q.coeff (m + 1)) (mul_bezoutPoly f g)
    have hrhs : (C f * g.map C - f.map C * C g).coeff (m + 1) = 0 := by
      rw [coeff_sub, coeff_C_mul, coeff_map, hg (m + 1) (by omega), map_zero, mul_zero,
        mul_comm, coeff_C_mul, coeff_map, hf (m + 1) (by omega), map_zero, mul_zero, sub_self]
    have hlhs : ((C X - Y) * P).coeff (m + 1) = X * P.coeff (m + 1) - P.coeff m := by
      rw [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul]
    dsimp only [P] at hlhs ⊢; linear_combination hlhs - heq - hrhs
  have hpow : ∀ t : ℕ, P.coeff j = X ^ t * P.coeff (j + t) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [ih, hrec (j + t) (by omega), pow_succ, mul_assoc, Nat.add_assoc]
  rw [hpow (P.natDegree + 1), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private lemma coeff_bezoutPoly_eq_sum {f g : R[X]} {n : ℕ}
    (hf : ∀ k, n < k → f.coeff k = 0) (hg : ∀ k, n ≤ k → g.coeff k = 0) (j : Fin n) :
    (bezoutPoly f g).coeff j.1 = ∑ i : Fin n, C (bezoutMatrix n f g i j) * X ^ i.1 := by
  ext i; simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rcases lt_or_ge i n with hi | hi
  · rw [Finset.sum_eq_single ⟨i, hi⟩
      (fun a _ hai ↦ by simp [show i ≠ a.1 from fun h ↦ hai (Fin.ext h.symm)]) (by simp)]
    simp [bezoutMatrix_apply]
  · rw [← coeff_swap_bivariate, swap_bezoutPoly, coeff_bezoutPoly_eq_zero hf hg hi,
      coeff_zero, eq_comm]
    exact Finset.sum_eq_zero fun a _ ↦ by simp [(lt_of_lt_of_le a.2 hi).ne']

/-- Expansion $B_{f, g}(X, Y) = \sum_{i, j < n} B_n(f, g)_{i, j} X^i Y^j$ when $f$ has no terms
above degree $n$ and $g$ has no terms in degree $\ge n$. -/
theorem bezoutPoly_eq_sum_bezoutMatrix {f g : R[X]} {n : ℕ}
    (hf : ∀ k, n < k → f.coeff k = 0) (hg : ∀ k, n ≤ k → g.coeff k = 0) :
    bezoutPoly f g =
      ∑ i : Fin n, ∑ j : Fin n, CC (bezoutMatrix n f g i j) * C (X ^ i.1) * Y ^ j.1 := by
  have hterm : ∀ (a b : Fin n) (r k : ℕ),
      ((CC (bezoutMatrix n f g a b) * C (X ^ a.1) * Y ^ b.1).coeff r).coeff k =
        if r = b.1 ∧ k = a.1 then bezoutMatrix n f g a b else 0 := fun a b r k ↦ by
    simp only [CC, ← C_mul]; rw [coeff_C_mul_X_pow]
    by_cases hrb : r = b.1
    · rw [ite_eq_left hrb, coeff_C_mul_X_pow]
      by_cases hka : k = a.1 <;> simp [hrb, hka]
    · simp [hrb]
  ext j i; simp only [finsetSum_coeff, hterm]
  rcases lt_or_ge j n with hj | hj
  · have hcol := congrArg (fun p ↦ p.coeff i) (coeff_bezoutPoly_eq_sum hf hg ⟨j, hj⟩)
    simp only [finsetSum_coeff, coeff_C_mul_X_pow] at hcol; rw [hcol]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single ⟨j, hj⟩
      (fun b _ hbj ↦ by simp [show j ≠ b.1 from fun h ↦ hbj (Fin.ext h.symm)]) (by simp)]
    simp
  · rw [coeff_bezoutPoly_eq_zero hf hg hj, coeff_zero, eq_comm]
    exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
      simp [(lt_of_lt_of_le b.2 hj).ne']

/-- Pointwise evaluation of $B_{f, g}(x, y)$ as a bilinear power sum weighted by $B_n(f, g)$. -/
theorem evalEval_bezoutPoly_eq_sum_bezoutMatrix {f g : R[X]} {n : ℕ}
    (hf : ∀ k, n < k → f.coeff k = 0) (hg : ∀ k, n ≤ k → g.coeff k = 0) (x y : R) :
    (bezoutPoly f g).evalEval x y =
      ∑ i : Fin n, ∑ j : Fin n, bezoutMatrix n f g i j * x ^ i.1 * y ^ j.1 := by
  rw [bezoutPoly_eq_sum_bezoutMatrix hf hg]; simp [evalEval_finsetSum, evalEval_C]

/-- **Bezout Matrix Invertibility over Commutative Rings.** Over any commutative ring $R$, if
$f, g \in R[X]$ satisfy `IsCoprime f g`, $f$ has unit degree-$n$ coefficient and vanishing higher
coefficients, and $g$ has vanishing coefficients in degrees $\ge n$, then
$\det B_n(f, g) \in R^\times$. -/
theorem isUnit_det_bezoutMatrix {n : ℕ} {f g : R[X]}
    (hfn : IsUnit (f.coeff n)) (hf : ∀ k, n < k → f.coeff k = 0)
    (hg : ∀ k, n ≤ k → g.coeff k = 0) (hcop : IsCoprime f g) :
    IsUnit (bezoutMatrix n f g).det := by
  classical
  nontriviality R
  obtain ⟨u, hu⟩ := hfn
  let f₁ : R[X] := C (↑u⁻¹ : R) * f
  have hf₁_coeff_n : f₁.coeff n = 1 := by rw [coeff_C_mul, ← hu, Units.inv_mul]
  have hf₁_gt : ∀ k, n < k → f₁.coeff k = 0 := fun k hk ↦ by rw [coeff_C_mul, hf k hk, mul_zero]
  have hf₁_natDeg : f₁.natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr hf₁_gt)
      (by rw [hf₁_coeff_n]; exact one_ne_zero)
  have hf₁_monic : f₁.Monic := by rw [Monic, leadingCoeff, hf₁_natDeg, hf₁_coeff_n]
  have hmk_f : AdjoinRoot.mk f₁ f = 0 := by
    have hf_eq : f = C (u : R) * f₁ := by simp [f₁, ← mul_assoc, ← C_mul]
    rw [hf_eq, map_mul, AdjoinRoot.mk_self, mul_zero]
  have hcomp : (AdjoinRoot.mk f₁).comp C = algebraMap R (AdjoinRoot f₁) := by ext r; rfl
  have heq_AY : (bezoutPoly f g).map (AdjoinRoot.mk f₁) =
      C (AdjoinRoot.mk f₁ g) * (diffQuotPoly f).map (AdjoinRoot.mk f₁) := by
    have hrel := congrArg (Polynomial.map (AdjoinRoot.mk f₁)) (mul_bezoutPoly f g)
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_mul, map_C, map_X, map_C, map_C, Polynomial.map_map, Polynomial.map_map,
      hcomp, hmk_f, C_0, zero_mul, zero_sub, AdjoinRoot.mk_X] at hrel
    have hrel_u := congrArg (Polynomial.map (AdjoinRoot.mk f₁)) (mul_diffQuotPoly f)
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, map_C, map_X, map_C,
      Polynomial.map_map, hcomp, hmk_f, C_0, zero_sub, AdjoinRoot.mk_X] at hrel_u
    apply (monic_X_sub_C (AdjoinRoot.root f₁)).isRegular.left
    linear_combination C (AdjoinRoot.mk f₁ g) * hrel_u - hrel
  let b : Module.Basis (Fin n) R (AdjoinRoot f₁) :=
    (AdjoinRoot.powerBasis' hf₁_monic).basis.reindex (finCongr hf₁_natDeg)
  have hb : ∀ i : Fin n, b i = (AdjoinRoot.root f₁) ^ i.1 := fun i ↦ by
    rw [Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]; rfl
  have hcol : ∀ j : Fin n,
      ∑ i : Fin n, bezoutMatrix n f g i j • b i = AdjoinRoot.mk f₁ g *
        ∑ k : Fin n, (if k.1 + j.1 < n then f.coeff (k.1 + j.1 + 1) else 0) • b k := fun j ↦ by
    have hj := congrArg (fun Q : (AdjoinRoot f₁)[X] ↦ Q.coeff j.1) heq_AY
    rw [coeff_map, coeff_C_mul, coeff_map, coeff_diffQuotPoly_eq_sum hf j,
      coeff_bezoutPoly_eq_sum hf hg j] at hj; simp_rw [hb]
    simpa only [map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def,
      AdjoinRoot.algebraMap_eq] using hj
  obtain ⟨p, q, hpq⟩ := hcop
  have hg_unit : IsUnit (AdjoinRoot.mk f₁ g) := by
    refine IsUnit.of_mul_eq_one (AdjoinRoot.mk f₁ q) ?_
    have h1 := congrArg (AdjoinRoot.mk f₁) hpq
    rwa [map_add, map_mul, map_mul, hmk_f, mul_zero, zero_add, map_one, mul_comm] at h1
  let uFn : Fin n → Fin n → R := fun k j ↦ if k.1 + j.1 < n then f.coeff (k.1 + j.1 + 1) else 0
  let U : Matrix (Fin n) (Fin n) R := Matrix.of uFn
  let G : Matrix (Fin n) (Fin n) R :=
    LinearMap.toMatrix b b (Algebra.lmul R (AdjoinRoot f₁) (AdjoinRoot.mk f₁ g))
  have hB_eq : bezoutMatrix n f g = G * U := by
    ext i j; have hrepr := congrArg (fun x ↦ b.coord i x) (hcol j)
    have hlhs : b.coord i (∑ r : Fin n, bezoutMatrix n f g r j • b r) = bezoutMatrix n f g i j := by
      rw [map_sum, Finset.sum_eq_single i (fun r _ hri ↦ by
        rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hri), smul_zero])
        (by simp)]; simp
    have hrhs : b.coord i (AdjoinRoot.mk f₁ g * ∑ k : Fin n, uFn k j • b k) = (G * U) i j := by
      change b.coord i ((Algebra.lmul R (AdjoinRoot f₁) (AdjoinRoot.mk f₁ g))
        (∑ k : Fin n, uFn k j • b k)) = _
      rw [map_sum, map_sum, Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul, mul_comm]; congr 1
      rw [b.coord_apply, ← LinearMap.toMatrix_apply]
    exact hlhs.symm.trans (hrepr.trans hrhs)
  have hdetG : IsUnit G.det := by
    obtain ⟨gu, hgu⟩ := hg_unit
    refine Matrix.isUnit_det_of_left_inverse
      (B := LinearMap.toMatrix b b (Algebra.lmul R (AdjoinRoot f₁) (↑gu⁻¹ : AdjoinRoot f₁))) ?_
    have hid : (Algebra.lmul R (AdjoinRoot f₁) (↑gu⁻¹ : AdjoinRoot f₁)).comp
        (Algebra.lmul R (AdjoinRoot f₁) (AdjoinRoot.mk f₁ g)) = LinearMap.id := by
      ext x; simp [← mul_assoc, ← hgu]
    rw [← LinearMap.toMatrix_comp, hid, LinearMap.toMatrix_id]
  let U' : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ uFn i (Fin.rev j)
  have hU'_upper : U'.IsUpperTriangular := fun i j hij ↦ by
    have hij' : j.1 < i.1 := hij; have hj_lt : j.1 < n := j.2
    change uFn i (Fin.rev j) = 0; dsimp only [uFn]; rw [Fin.val_rev, ite_eq_right]; omega
  have hU'_diag : ∀ i : Fin n, U' i i = f.coeff n := fun i ↦ by
    have hi_lt : i.1 < n := i.2; change uFn i (Fin.rev i) = f.coeff n; dsimp only [uFn]
    rw [Fin.val_rev, ite_eq_left (by omega)]; exact congrArg f.coeff (by omega)
  have hdetU' : IsUnit U'.det := by
    rw [Matrix.det_of_isUpperTriangular hU'_upper]
    simp only [hU'_diag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (hu ▸ u.isUnit).pow n
  have hU_eq : U = U'.submatrix id (Fin.revPerm (n := n)) := by
    ext i j; exact (congrArg (uFn i) (Fin.rev_rev j)).symm
  have hdetU : IsUnit U.det := by
    rw [hU_eq, Matrix.det_permute']
    have hsign : IsUnit ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : R) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with hs | hs <;> simp [hs]
    exact hsign.mul hdetU'
  rw [hB_eq, Matrix.det_mul]; exact hdetG.mul hdetU

/-- Degree-form variant of `Polynomial.isUnit_det_bezoutMatrix` when `f.degree = (n : WithBot ℕ)`
with `IsUnit f.leadingCoeff`, `g.degree < (n : WithBot ℕ)`, and `IsCoprime f g`. -/
theorem isUnit_det_bezoutMatrix_of_degree {n : ℕ} {f g : R[X]}
    (hf_deg : f.degree = (n : WithBot ℕ)) (hfn : IsUnit f.leadingCoeff)
    (hg_deg : g.degree < (n : WithBot ℕ)) (hcop : IsCoprime f g) :
    IsUnit (bezoutMatrix n f g).det := by
  have hfn' : IsUnit (f.coeff n) := by
    rwa [leadingCoeff, natDegree_eq_of_degree_eq_some hf_deg] at hfn
  exact isUnit_det_bezoutMatrix hfn'
    (fun k hk ↦ coeff_eq_zero_of_degree_lt (hf_deg ▸ WithBot.coe_lt_coe.mpr hk))
    (fun k hk ↦ coeff_eq_zero_of_degree_lt (hg_deg.trans_le (WithBot.coe_le_coe.mpr hk))) hcop

/-- Entrywise Vandermonde congruence: $(V B_n(f, g) V^T)_{r, s} = B_{f, g}(\alpha_r, \alpha_s)$. -/
theorem vandermonde_mul_bezoutMatrix_mul_transpose_apply {f g : R[X]} {n : ℕ}
    (hf : ∀ k, n < k → f.coeff k = 0) (hg : ∀ k, n ≤ k → g.coeff k = 0)
    (α : Fin n → R) (r s : Fin n) :
    (Matrix.vandermonde α * bezoutMatrix n f g * (Matrix.vandermonde α)ᵀ) r s =
      (bezoutPoly f g).evalEval (α r) (α s) := by
  rw [evalEval_bezoutPoly_eq_sum_bezoutMatrix hf hg]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Vandermonde Diagonalization of the Bezout Matrix.** Over an integral domain $R$, for an
injective tuple $\alpha : \mathrm{Fin}\,n \to R$ of roots of $f$,
$V B_n(f, g) V^T = \mathrm{diag}(f'(\alpha_1) g(\alpha_1), \dots, f'(\alpha_n) g(\alpha_n))$. -/
theorem vandermonde_mul_bezoutMatrix_mul_transpose_of_roots [IsDomain R]
    {f g : R[X]} {n : ℕ} (hf : ∀ k, n < k → f.coeff k = 0) (hg : ∀ k, n ≤ k → g.coeff k = 0)
    {α : Fin n → R} (hα : Function.Injective α) (hroots : ∀ r : Fin n, f.eval (α r) = 0) :
    Matrix.vandermonde α * bezoutMatrix n f g * (Matrix.vandermonde α)ᵀ =
      Matrix.diagonal (fun r ↦ f.derivative.eval (α r) * g.eval (α r)) := by
  ext r s; rw [vandermonde_mul_bezoutMatrix_mul_transpose_apply hf hg]
  by_cases hrs : r = s
  · subst hrs; rw [Matrix.diagonal_apply_eq, evalEval_bezoutPoly_self, hroots r, zero_mul, sub_zero]
  · rw [Matrix.diagonal_apply_ne _ hrs]
    have hmul := evalEval_mul_bezoutPoly f g (α r) (α s)
    rw [hroots r, hroots s, zero_mul, zero_mul, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr fun h ↦ hrs (hα h))

end BivariateBezout

section QuadraticA1Degree

variable {K : Type*} [Field K]

private lemma degree_C_mul_prod_X_sub_C {n : ℕ} (a_n : Kˣ) (α : Fin n → K) :
    (C (a_n : K) * ∏ r : Fin n, (X - C (α r))).degree = (n : WithBot ℕ) := by
  rw [degree_C_mul a_n.ne_zero, degree_prod]; simp [degree_X_sub_C]

private lemma eval_C_mul_prod_X_sub_C_self {n : ℕ} (a_n : Kˣ) (α : Fin n → K) (r : Fin n) :
    (C (a_n : K) * ∏ s : Fin n, (X - C (α s))).eval (α r) = 0 := by
  rw [eval_mul, eval_C, eval_prod, Finset.prod_eq_zero (Finset.mem_univ r) (by simp), mul_zero]

private lemma eval_derivative_C_mul_prod_X_sub_C_ne_zero {n : ℕ} (a_n : Kˣ) {α : Fin n → K}
    (hα : Function.Injective α) (r : Fin n) :
    (C (a_n : K) * ∏ s : Fin n, (X - C (α s))).derivative.eval (α r) ≠ 0 := by
  classical
  have hsplit : (∏ s : Fin n, (X - C (α s))) =
      (X - C (α r)) * ∏ s ∈ Finset.univ.erase r, (X - C (α s)) :=
    (Finset.mul_prod_erase Finset.univ (fun s ↦ X - C (α s)) (Finset.mem_univ r)).symm
  rw [hsplit, ← mul_assoc, mul_comm (C (a_n : K)), mul_assoc, derivative_mul]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]
  refine mul_ne_zero a_n.ne_zero (Finset.prod_ne_zero_iff.mpr fun s hs ↦ ?_)
  rw [Finset.mem_erase] at hs; exact sub_ne_zero.mpr fun h ↦ hs.1 (hα h).symm

/-- For a split polynomial $f(t) = a_n \prod_{r=1}^n (t - \alpha_r)$ over a field $K$, coprimality
`IsCoprime f g` holds if and only if $g(\alpha_r) \neq 0$ for every root $\alpha_r$. -/
theorem isCoprime_C_mul_prod_X_sub_C_iff {n : ℕ} (a_n : Kˣ) (α : Fin n → K) (g : K[X]) :
    IsCoprime (C (a_n : K) * ∏ r : Fin n, (X - C (α r))) g ↔ ∀ r : Fin n, g.eval (α r) ≠ 0 := by
  constructor
  · intro ⟨p, q, hpq⟩ r hgr
    have he := congrArg (evalRingHom (α r)) hpq
    rw [map_add, map_mul (evalRingHom (α r)) p, map_mul (evalRingHom (α r)) q, map_one,
      coe_evalRingHom, eval_C_mul_prod_X_sub_C_self a_n α r, hgr, mul_zero, mul_zero,
      add_zero] at he
    exact zero_ne_one he
  · intro hg0
    have hunit : IsCoprime (C (a_n : K)) g := ⟨C (↑a_n⁻¹ : K), 0, by simp [← C_mul]⟩
    refine hunit.mul_left (IsCoprime.prod_left fun r _ ↦ ?_)
    refine ⟨-(C (g.eval (α r))⁻¹ * (g /ₘ (X - C (α r)))), C (g.eval (α r))⁻¹, ?_⟩
    have hdiv := modByMonic_add_div g (X - C (α r))
    have hd := degree_modByMonic_lt g (monic_X_sub_C (α r)); rw [degree_X_sub_C] at hd
    have hr := eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.mp hd)
    have he := congrArg (Polynomial.eval (α r)) hdiv; rw [hr] at he
    simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X, sub_self, zero_mul, add_zero] at he
    rw [hr, he] at hdiv
    have hinv : C (g.eval (α r))⁻¹ * C (g.eval (α r)) = (1 : K[X]) := by
      rw [← C_mul, inv_mul_cancel₀ (hg0 r), C_1]
    linear_combination -C (g.eval (α r))⁻¹ * hdiv + hinv

/-- Vandermonde congruence for a split degree-$n$ polynomial
$f(t) = a_n \prod_{r=1}^n (t - \alpha_r)$ with pairwise distinct roots $\alpha_r \in K$ and
`g.degree < (n : WithBot ℕ)`. -/
theorem vandermonde_mul_bezoutMatrix_mul_transpose_of_split {n : ℕ} {f g : K[X]}
    (a_n : Kˣ) {α : Fin n → K} (hα : Function.Injective α)
    (hf_split : f = C (a_n : K) * ∏ r : Fin n, (X - C (α r)))
    (hg_deg : g.degree < (n : WithBot ℕ)) :
    Matrix.vandermonde α * bezoutMatrix n f g * (Matrix.vandermonde α)ᵀ =
      Matrix.diagonal (fun r ↦ f.derivative.eval (α r) * g.eval (α r)) := by
  have hf_deg : f.degree = (n : WithBot ℕ) := hf_split ▸ degree_C_mul_prod_X_sub_C a_n α
  exact vandermonde_mul_bezoutMatrix_mul_transpose_of_roots
    (fun k hk ↦ coeff_eq_zero_of_degree_lt (hf_deg ▸ WithBot.coe_lt_coe.mpr hk))
    (fun k hk ↦ coeff_eq_zero_of_degree_lt (hg_deg.trans_le (WithBot.coe_le_coe.mpr hk)))
    hα (fun r ↦ hf_split ▸ eval_C_mul_prod_X_sub_C_self a_n α r)

/-- When $f(t) = a_n \prod_{r=1}^n (t - \alpha_r)$ has pairwise distinct roots $\alpha_r \in K$ and
is coprime to $g$, every diagonal entry $f'(\alpha_r) g(\alpha_r)$ is nonzero in $K$. -/
theorem eval_derivative_mul_eval_ne_zero_of_split {n : ℕ} {f g : K[X]}
    (a_n : Kˣ) {α : Fin n → K} (hα : Function.Injective α)
    (hf_split : f = C (a_n : K) * ∏ r : Fin n, (X - C (α r)))
    (hcop : IsCoprime f g) (r : Fin n) :
    f.derivative.eval (α r) * g.eval (α r) ≠ 0 :=
  mul_ne_zero (hf_split ▸ eval_derivative_C_mul_prod_X_sub_C_ne_zero a_n hα r)
    ((isCoprime_C_mul_prod_X_sub_C_iff a_n α g).mp (hf_split ▸ hcop) r)

/-- When $f(t) = a_n \prod_{r=1}^n (t - \alpha_r)$ has pairwise distinct roots $\alpha_r \in K$ and
is coprime to $g$, every local rational derivative $\varphi'(\alpha_r) = f'(\alpha_r) / g(\alpha_r)$
is nonzero in $K$. -/
theorem eval_derivative_div_eval_ne_zero_of_split {n : ℕ} {f g : K[X]}
    (a_n : Kˣ) {α : Fin n → K} (hα : Function.Injective α)
    (hf_split : f = C (a_n : K) * ∏ r : Fin n, (X - C (α r)))
    (hcop : IsCoprime f g) (r : Fin n) :
    f.derivative.eval (α r) / g.eval (α r) ≠ 0 :=
  div_ne_zero (hf_split ▸ eval_derivative_C_mul_prod_X_sub_C_ne_zero a_n hα r)
    ((isCoprime_C_mul_prod_X_sub_C_iff a_n α g).mp (hf_split ▸ hcop) r)

variable [Invertible (2 : K)]

/-- Over a field $K$ of characteristic $\neq 2$, `(bezoutMatrix n f g).toQuadraticForm'` is
nondegenerate whenever `f.degree = (n : WithBot ℕ)`, `g.degree < (n : WithBot ℕ)`, and
`IsCoprime f g`. -/
theorem nondegenerate_toQuadraticForm'_bezoutMatrix {n : ℕ} {f g : K[X]}
    (hf_deg : f.degree = (n : WithBot ℕ)) (hg_deg : g.degree < (n : WithBot ℕ))
    (hcop : IsCoprime f g) : (bezoutMatrix n f g).toQuadraticForm'.Nondegenerate := by
  have hf0 : f ≠ 0 := degree_ne_bot.mp (by rw [hf_deg]; exact WithBot.coe_ne_bot)
  have hdet := isUnit_det_bezoutMatrix_of_degree hf_deg (leadingCoeff_ne_zero.mpr hf0).isUnit
    hg_deg hcop
  have hB := (Matrix.nondegenerate_toBilin'_iff (M := bezoutMatrix n f g)).mpr
    (Matrix.Nondegenerate.of_det_ne_zero hdet.ne_zero)
  refine hB.toQuadraticMap (LinearMap.BilinForm.toMatrix'.injective ?_)
  ext i j
  simp only [LinearMap.BilinForm.toMatrix'_apply, LinearMap.flip_apply, Matrix.toBilin'_single]
  exact (bezoutMatrix_isSymm n f g).apply i j

/-- The isometry class in `TauCeti.RegularFormClass K` of `(bezoutMatrix n f g).toQuadraticForm'`
on $K^n$ attached to coprime $(f, g)$ with `f.degree = (n : WithBot ℕ)` and
`g.degree < (n : WithBot ℕ)`. -/
noncomputable def bezoutRegularFormClass {n : ℕ} (f g : K[X])
    (hf_deg : f.degree = (n : WithBot ℕ)) (hg_deg : g.degree < (n : WithBot ℕ))
    (hcop : IsCoprime f g) : RegularFormClass K :=
  formClass (bezoutMatrix n f g).toQuadraticForm'
    (nondegenerate_toQuadraticForm'_bezoutMatrix hf_deg hg_deg hcop)

/-- Unfolded characterization of `Polynomial.bezoutRegularFormClass`. -/
theorem bezoutRegularFormClass_def {n : ℕ} (f g : K[X])
    (hf_deg : f.degree = (n : WithBot ℕ)) (hg_deg : g.degree < (n : WithBot ℕ))
    (hcop : IsCoprime f g) :
    bezoutRegularFormClass f g hf_deg hg_deg hcop =
      formClass (bezoutMatrix n f g).toQuadraticForm'
        (nondegenerate_toQuadraticForm'_bezoutMatrix hf_deg hg_deg hcop) := by
  rw [bezoutRegularFormClass]

/-- The rank of the regular Bezout form class of $(f, g)$ equals $n$. -/
@[simp, grind =] theorem rank_bezoutRegularFormClass {n : ℕ} (f g : K[X])
    (hf_deg : f.degree = (n : WithBot ℕ)) (hg_deg : g.degree < (n : WithBot ℕ))
    (hcop : IsCoprime f g) :
    RegularFormClass.rank (bezoutRegularFormClass f g hf_deg hg_deg hcop) = n := by
  rw [bezoutRegularFormClass_def, rank_formClass, Module.finrank_fin_fun]

/-- **Cazanave's Bezout $\mathbb{A}^1$-Brouwer Degree.** Over a field $K$ with $\mathrm{char}(K)
\neq 2$, $\deg^{\mathbb{A}^1}(f / g) \in \mathrm{GW}(K)$ for coprime $(f, g)$ with
`f.degree = (n : WithBot ℕ)` and `g.degree < (n : WithBot ℕ)` is the Grothendieck--Witt class of
`(bezoutMatrix n f g).toQuadraticForm'` in `TauCeti.WittGrothendieckRing K`. -/
noncomputable def bezoutA1Degree {n : ℕ} (f g : K[X])
    (hf_deg : f.degree = (n : WithBot ℕ)) (hg_deg : g.degree < (n : WithBot ℕ))
    (hcop : IsCoprime f g) : WittGrothendieckRing K :=
  toWittGrothendieck (bezoutRegularFormClass f g hf_deg hg_deg hcop)

/-- Unfolded characterization of `Polynomial.bezoutA1Degree`. -/
theorem bezoutA1Degree_def {n : ℕ} (f g : K[X])
    (hf_deg : f.degree = (n : WithBot ℕ)) (hg_deg : g.degree < (n : WithBot ℕ))
    (hcop : IsCoprime f g) :
    bezoutA1Degree f g hf_deg hg_deg hcop =
      toWittGrothendieck (bezoutRegularFormClass f g hf_deg hg_deg hcop) := by rw [bezoutA1Degree]

/-- The virtual rank of $\deg^{\mathbb{A}^1}(f / g)$ in $\mathbb{Z}$ equals $n$. -/
@[simp, grind =] theorem rank_bezoutA1Degree {n : ℕ} (f g : K[X])
    (hf_deg : f.degree = (n : WithBot ℕ)) (hg_deg : g.degree < (n : WithBot ℕ))
    (hcop : IsCoprime f g) :
    WittGrothendieckRing.rank (bezoutA1Degree f g hf_deg hg_deg hcop) = (n : ℤ) := by
  rw [bezoutA1Degree_def, WittGrothendieckRing.rank_toWittGrothendieck,
    rank_bezoutRegularFormClass]

/-- Simultaneous scaling by $c \in K^\times$ preserves `Polynomial.bezoutRegularFormClass`. -/
theorem bezoutRegularFormClass_smul {n : ℕ} (c : Kˣ) (f g : K[X])
    (hf_deg : f.degree = (n : WithBot ℕ)) (hg_deg : g.degree < (n : WithBot ℕ))
    (hcop : IsCoprime f g)
    (hcf_deg : ((c : K) • f).degree = (n : WithBot ℕ) := by
      rw [smul_eq_C_mul, degree_C_mul c.ne_zero, hf_deg])
    (hcg_deg : ((c : K) • g).degree < (n : WithBot ℕ) := (degree_smul_le (c : K) g).trans_lt hg_deg)
    (hccop : IsCoprime ((c : K) • f) ((c : K) • g) := by
      simpa [smul_eq_C_mul] using hcop.mul_left_iff.mpr ⟨(isUnit_C.mpr c.isUnit).isCoprime_left,
        hcop.mul_right_iff.mpr ⟨(isUnit_C.mpr c.isUnit).isCoprime_right, hcop⟩⟩) :
    bezoutRegularFormClass ((c : K) • f) ((c : K) • g) hcf_deg hcg_deg hccop =
      bezoutRegularFormClass f g hf_deg hg_deg hcop := by
  rw [bezoutRegularFormClass_def, bezoutRegularFormClass_def, formClass_eq_iff,
    bezoutMatrix_smul_eq_congr]
  refine ⟨Matrix.isometryEquivCongr ?_ (bezoutMatrix n f g)⟩
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]; exact c.isUnit.pow n

/-- **Scaling Invariance of the Bezout $\mathbb{A}^1$-Brouwer Degree.** For every $c \in K^\times$,
$\deg^{\mathbb{A}^1}((c f) / (c g)) = \deg^{\mathbb{A}^1}(f / g)$ in $\mathrm{GW}(K)$. -/
theorem bezoutA1Degree_smul {n : ℕ} (c : Kˣ) (f g : K[X])
    (hf_deg : f.degree = (n : WithBot ℕ)) (hg_deg : g.degree < (n : WithBot ℕ))
    (hcop : IsCoprime f g)
    (hcf_deg : ((c : K) • f).degree = (n : WithBot ℕ) := by
      rw [smul_eq_C_mul, degree_C_mul c.ne_zero, hf_deg])
    (hcg_deg : ((c : K) • g).degree < (n : WithBot ℕ) := (degree_smul_le (c : K) g).trans_lt hg_deg)
    (hccop : IsCoprime ((c : K) • f) ((c : K) • g) := by
      simpa [smul_eq_C_mul] using hcop.mul_left_iff.mpr ⟨(isUnit_C.mpr c.isUnit).isCoprime_left,
        hcop.mul_right_iff.mpr ⟨(isUnit_C.mpr c.isUnit).isCoprime_right, hcop⟩⟩) :
    bezoutA1Degree ((c : K) • f) ((c : K) • g) hcf_deg hcg_deg hccop =
      bezoutA1Degree f g hf_deg hg_deg hcop := by rw [bezoutA1Degree_def, bezoutA1Degree_def,
    bezoutRegularFormClass_smul c f g hf_deg hg_deg hcop hcf_deg hcg_deg hccop]

/-- Diagonal presentation of `Polynomial.bezoutRegularFormClass` when
$f(t) = a_n \prod_{r=1}^n (t - \alpha_r)$ has $n$ pairwise distinct roots in $K$. -/
theorem bezoutRegularFormClass_eq_mk_of_split {n : ℕ} {f g : K[X]}
    (hf_deg : f.degree = (n : WithBot ℕ)) (hg_deg : g.degree < (n : WithBot ℕ))
    (hcop : IsCoprime f g) (a_n : Kˣ) {α : Fin n → K} (hα : Function.Injective α)
    (hf_split : f = C (a_n : K) * ∏ r : Fin n, (X - C (α r))) :
    bezoutRegularFormClass f g hf_deg hg_deg hcop =
      Quotient.mk (regularFormSetoid K) ⟨n, fun r ↦
        Units.mk0 (f.derivative.eval (α r) * g.eval (α r))
          (eval_derivative_mul_eval_ne_zero_of_split a_n hα hf_split hcop r)⟩ := by
  rw [bezoutRegularFormClass_def]; refine formClass_mk _ _ _ ?_
  have hvand : IsUnit (Matrix.vandermonde α).det :=
    (Matrix.det_vandermonde_ne_zero_iff.mpr hα).isUnit
  let V := Matrix.vandermonde α
  have hcongr : (V * bezoutMatrix n f g * Vᵀ).toQuadraticForm'.Equivalent
      (bezoutMatrix n f g).toQuadraticForm' :=
    ⟨Matrix.isometryEquivCongr hvand (bezoutMatrix n f g)⟩
  rw [vandermonde_mul_bezoutMatrix_mul_transpose_of_split a_n hα hf_split hg_deg,
    Matrix.toQuadraticForm'_diagonal] at hcongr
  rw [presentedForm_eq_weightedSumSquares_coe]; simpa using hcongr.symm

/-- **Local Derivative Product Sum Formula.** When $f(t) = a_n \prod_{r=1}^n (t - \alpha_r)$ has
$n$ pairwise distinct roots $\alpha_r \in K$,
$\deg^{\mathbb{A}^1}(f / g) = \sum_{r=1}^n \langle f'(\alpha_r) g(\alpha_r) \rangle \in
\mathrm{GW}(K)$. -/
theorem bezoutA1Degree_eq_sum_mul_of_split {n : ℕ} {f g : K[X]}
    (hf_deg : f.degree = (n : WithBot ℕ)) (hg_deg : g.degree < (n : WithBot ℕ))
    (hcop : IsCoprime f g) (a_n : Kˣ) {α : Fin n → K} (hα : Function.Injective α)
    (hf_split : f = C (a_n : K) * ∏ r : Fin n, (X - C (α r))) :
    bezoutA1Degree f g hf_deg hg_deg hcop =
      ∑ r : Fin n, lineFormClass (Units.mk0 (f.derivative.eval (α r) * g.eval (α r))
        (eval_derivative_mul_eval_ne_zero_of_split a_n hα hf_split hcop r)) := by
  rw [bezoutA1Degree_def, bezoutRegularFormClass_eq_mk_of_split hf_deg hg_deg hcop a_n hα hf_split,
    toWittGrothendieck_mk_eq_sum_lineFormClass]

/-- **Local Rational Derivative Sum Formula.** Writing $\varphi'(\alpha_r) = f'(\alpha_r) /
g(\alpha_r) \in K^\times$ at each simple root $\alpha_r$ of $f(t) = a_n \prod_{r=1}^n (t -
\alpha_r)$, $\deg^{\mathbb{A}^1}(f / g) = \sum_{r=1}^n \langle \varphi'(\alpha_r) \rangle \in
\mathrm{GW}(K)$. -/
theorem bezoutA1Degree_eq_sum_div_of_split {n : ℕ} {f g : K[X]}
    (hf_deg : f.degree = (n : WithBot ℕ)) (hg_deg : g.degree < (n : WithBot ℕ))
    (hcop : IsCoprime f g) (a_n : Kˣ) {α : Fin n → K} (hα : Function.Injective α)
    (hf_split : f = C (a_n : K) * ∏ r : Fin n, (X - C (α r))) :
    bezoutA1Degree f g hf_deg hg_deg hcop =
      ∑ r : Fin n, lineFormClass (Units.mk0 (f.derivative.eval (α r) / g.eval (α r))
        (eval_derivative_div_eval_ne_zero_of_split a_n hα hf_split hcop r)) := by
  rw [bezoutA1Degree_eq_sum_mul_of_split hf_deg hg_deg hcop a_n hα hf_split]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let uf : Kˣ := Units.mk0 (f.derivative.eval (α r))
    (hf_split ▸ eval_derivative_C_mul_prod_X_sub_C_ne_zero a_n hα r)
  let ug : Kˣ := Units.mk0 (g.eval (α r))
    ((isCoprime_C_mul_prod_X_sub_C_iff a_n α g).mp (hf_split ▸ hcop) r)
  have hmul : Units.mk0 (f.derivative.eval (α r) * g.eval (α r))
      (eval_derivative_mul_eval_ne_zero_of_split a_n hα hf_split hcop r) = uf * ug := by ext; rfl
  have hdiv : Units.mk0 (f.derivative.eval (α r) / g.eval (α r))
      (eval_derivative_div_eval_ne_zero_of_split a_n hα hf_split hcop r) = uf / ug := by
    ext; simp [uf, ug, div_eq_mul_inv]
  rw [hmul, hdiv, lineFormClass_div]

/-- Combined local derivative theorem identifying $\deg^{\mathbb{A}^1}(f / g)$ simultaneously with
$\sum_r \langle f'(\alpha_r) g(\alpha_r) \rangle$ and $\sum_r \langle f'(\alpha_r) / g(\alpha_r)
\rangle$ in $\mathrm{GW}(K)$. -/
theorem bezoutA1Degree_eq_sum_derivative {n : ℕ} {f g : K[X]}
    (hf_deg : f.degree = (n : WithBot ℕ)) (hg_deg : g.degree < (n : WithBot ℕ))
    (hcop : IsCoprime f g) (a_n : Kˣ) {α : Fin n → K} (hα : Function.Injective α)
    (hf_split : f = C (a_n : K) * ∏ r : Fin n, (X - C (α r))) :
    bezoutA1Degree f g hf_deg hg_deg hcop =
      (∑ r : Fin n, lineFormClass (Units.mk0 (f.derivative.eval (α r) * g.eval (α r))
        (eval_derivative_mul_eval_ne_zero_of_split a_n hα hf_split hcop r))) ∧
    bezoutA1Degree f g hf_deg hg_deg hcop =
      (∑ r : Fin n, lineFormClass (Units.mk0 (f.derivative.eval (α r) / g.eval (α r))
        (eval_derivative_div_eval_ne_zero_of_split a_n hα hf_split hcop r))) :=
  ⟨bezoutA1Degree_eq_sum_mul_of_split hf_deg hg_deg hcop a_n hα hf_split,
    bezoutA1Degree_eq_sum_div_of_split hf_deg hg_deg hcop a_n hα hf_split⟩

/-- **Degree-One Formula.** For $f(t) = a_1 t + a_0$ ($a_1 \in K^\times$) and $g(t) = c_0$
($c_0 \in K^\times$), $\deg^{\mathbb{A}^1}((a_1 X + a_0) / c_0) = \langle a_1 c_0 \rangle =
\langle a_1 / c_0 \rangle$ in $\mathrm{GW}(K)$. -/
theorem bezoutA1Degree_linear (a₁ c₀ : Kˣ) (a₀ : K)
    (hf_deg : (C (a₁ : K) * X + C a₀).degree = (1 : WithBot ℕ) := by
      rw [degree_add_eq_left_of_degree_lt (degree_C_le.trans_lt
        (by rw [degree_C_mul_X a₁.ne_zero]; decide)), degree_C_mul_X a₁.ne_zero])
    (hg_deg : (C (c₀ : K)).degree < (1 : WithBot ℕ) := degree_C_le.trans_lt (by decide))
    (hcop : IsCoprime (C (a₁ : K) * X + C a₀) (C (c₀ : K)) :=
      ⟨0, C (↑c₀⁻¹ : K), by simp [← C_mul]⟩) :
    bezoutA1Degree (n := 1) (C (a₁ : K) * X + C a₀) (C (c₀ : K)) hf_deg hg_deg hcop =
      lineFormClass (a₁ * c₀) ∧
    bezoutA1Degree (n := 1) (C (a₁ : K) * X + C a₀) (C (c₀ : K)) hf_deg hg_deg hcop =
      lineFormClass (a₁ / c₀) := by
  let α : Fin 1 → K := fun _ ↦ -((↑a₁⁻¹ : K) * a₀)
  have hα : Function.Injective α := Function.injective_of_subsingleton α
  have hf_split : C (a₁ : K) * X + C a₀ = C (a₁ : K) * ∏ r : Fin 1, (X - C (α r)) := by
    rw [Fin.prod_univ_one]
    have hconst : C (a₁ : K) * C (α 0) = -C a₀ := by
      rw [← C_mul, ← map_neg]; congr 1; dsimp only [α]
      rw [mul_neg, ← mul_assoc, Units.mul_inv, one_mul]
    linear_combination hconst
  have hmul := bezoutA1Degree_eq_sum_mul_of_split (n := 1) hf_deg hg_deg hcop a₁ hα hf_split
  rw [Fin.sum_univ_one] at hmul
  have hu : Units.mk0 ((C (a₁ : K) * X + C a₀).derivative.eval (α 0) * (C (c₀ : K)).eval (α 0))
      (eval_derivative_mul_eval_ne_zero_of_split a₁ hα hf_split hcop 0) = a₁ * c₀ := by
    ext; simp [derivative_add, derivative_mul]
  rw [hu] at hmul; exact ⟨hmul, hmul.trans (lineFormClass_div a₁ c₀).symm⟩

end QuadraticA1Degree

section RationalSeparationWitnesses

private lemma rat_X_sq_sub_one_split :
    (X ^ 2 - 1 : ℚ[X]) = C ((1 : ℚˣ) : ℚ) * ∏ r : Fin 2, (X - C (![(1 : ℚ), -1] r)) := by
  rw [Fin.prod_univ_two]; simp only [Units.val_one, map_one, one_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_neg]; ring

private lemma rat_X_sq_sub_two_X_split :
    (X ^ 2 - C 2 * X : ℚ[X]) = C ((1 : ℚˣ) : ℚ) * ∏ r : Fin 2, (X - C (![(0 : ℚ), 2] r)) := by
  rw [Fin.prod_univ_two]; simp only [Units.val_one, map_one, one_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_zero, sub_zero]; ring

/-- **Hyperbolic Degree-$2$ Witness over $\mathbb{Q}$.** For $\varphi_1(t) = (t^2 - 1) / 1$,
$\deg^{\mathbb{A}^1}((X^2 - 1) / 1) = \langle 2 \rangle + \langle -2 \rangle = [\mathbb{H}]$ in
$\mathrm{GW}(\mathbb{Q})$, with rank $2$, signature $0$, and Witt class $0 \in W(\mathbb{Q})$. -/
theorem bezoutA1Degree_rat_X_sq_sub_one
    (hf_deg : (X ^ 2 - 1 : ℚ[X]).degree = (2 : WithBot ℕ) := by
      rw [degree_sub_eq_left_of_degree_lt (by simp), degree_X_pow])
    (hg_deg : (1 : ℚ[X]).degree < (2 : WithBot ℕ) := by simp)
    (hcop : IsCoprime (X ^ 2 - 1 : ℚ[X]) (1 : ℚ[X]) := isCoprime_one_right) :
    let d := bezoutA1Degree (n := 2) (X ^ 2 - 1 : ℚ[X]) (1 : ℚ[X]) hf_deg hg_deg hcop
    d = toWittGrothendieck (hyperbolicClass ℚ) ∧ WittGrothendieckRing.rank d = 2 ∧
      WittGrothendieckRing.signature d = 0 ∧ WittRing.mk d = 0 := by
  dsimp only
  have hinj : Function.Injective ![(1 : ℚ), -1] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  have hdeg := bezoutA1Degree_eq_sum_mul_of_split (n := 2) hf_deg hg_deg hcop (1 : ℚˣ) hinj
    rat_X_sq_sub_one_split
  rw [Fin.sum_univ_two] at hdeg
  let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  have hhyp : bezoutA1Degree (n := 2) (X ^ 2 - 1 : ℚ[X]) (1 : ℚ[X]) hf_deg hg_deg hcop =
      toWittGrothendieck (hyperbolicClass ℚ) := by
    rw [hdeg, show Units.mk0 _ _ = u2 by ext; simp [u2]; norm_num,
      show Units.mk0 _ _ = -u2 by ext; simp [u2]; norm_num, lineFormClass_add_neg]
  exact ⟨hhyp, rank_bezoutA1Degree _ _ _ _ _,
    by rw [hhyp, WittGrothendieckRing.signature_toWittGrothendieck,
      RegularFormClass.signature_hyperbolicClass],
    by rw [hhyp, ← wittClass_apply, wittClass_hyperbolicClass]⟩

/-- **Anisotropic Degree-$2$ Witness over $\mathbb{Q}$ and Non-Tautology Separation.** For
$\varphi_2(t) = (t^2 - 2 t) / (t - 1)$, $\deg^{\mathbb{A}^1}((X^2 - 2 X) / (X - 1)) = \langle 2
\rangle + \langle 2 \rangle \in \mathrm{GW}(\mathbb{Q})$ has rank $2$, signature $2 \neq 0$,
nonzero Witt class in $W(\mathbb{Q})$, and strictly differs from
$\deg^{\mathbb{A}^1}((X^2 - 1) / 1)$. -/
theorem bezoutA1Degree_rat_hyperbolic_ne_anisotropic
    (hf1_deg : (X ^ 2 - 1 : ℚ[X]).degree = (2 : WithBot ℕ) := by
      rw [degree_sub_eq_left_of_degree_lt (by simp), degree_X_pow])
    (hg1_deg : (1 : ℚ[X]).degree < (2 : WithBot ℕ) := by simp)
    (hcop1 : IsCoprime (X ^ 2 - 1 : ℚ[X]) (1 : ℚ[X]) := isCoprime_one_right)
    (hf2_deg : (X ^ 2 - C 2 * X : ℚ[X]).degree = (2 : WithBot ℕ) := by
      rw [degree_sub_eq_left_of_degree_lt
        (by rw [degree_C_mul_X (by norm_num), degree_X_pow]; decide), degree_X_pow])
    (hg2_deg : (X - 1 : ℚ[X]).degree < (2 : WithBot ℕ) := by rw [← C_1, degree_X_sub_C]; decide)
    (hcop2 : IsCoprime (X ^ 2 - C 2 * X : ℚ[X]) (X - 1 : ℚ[X]) := by refine ⟨-1, X - 1, ?_⟩; ring) :
    let d₁ := bezoutA1Degree (n := 2) (X ^ 2 - 1 : ℚ[X]) (1 : ℚ[X]) hf1_deg hg1_deg hcop1
    let d₂ := bezoutA1Degree (n := 2) (X ^ 2 - C 2 * X : ℚ[X]) (X - 1 : ℚ[X]) hf2_deg hg2_deg hcop2
    WittGrothendieckRing.rank d₂ = 2 ∧ WittGrothendieckRing.signature d₂ = 2 ∧
      WittRing.mk d₂ ≠ 0 ∧ d₁ ≠ d₂ := by
  dsimp only
  have hinj : Function.Injective ![(0 : ℚ), 2] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  have hdeg := bezoutA1Degree_eq_sum_mul_of_split (n := 2) hf2_deg hg2_deg hcop2 (1 : ℚˣ) hinj
    rat_X_sq_sub_two_X_split
  rw [Fin.sum_univ_two] at hdeg
  let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  have hu : ∀ r : Fin 2, Units.mk0
      ((X ^ 2 - C 2 * X : ℚ[X]).derivative.eval (![(0 : ℚ), 2] r) * (X - 1 : ℚ[X]).eval _)
      (eval_derivative_mul_eval_ne_zero_of_split 1 hinj rat_X_sq_sub_two_X_split hcop2 r) = u2 := by
    intro r; ext
    fin_cases r <;>
      simp only [Fin.zero_eta, Fin.mk_one, Units.val_mk0, u2, Matrix.cons_val_zero,
        Matrix.cons_val_one, derivative_sub, derivative_X_pow, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one, derivative_mul, derivative_C, zero_mul, derivative_X,
        mul_one, zero_add, eval_sub, eval_mul, eval_X, eval_C, eval_one] <;>
      norm_num
  have hsig : WittGrothendieckRing.signature
      (bezoutA1Degree (n := 2) (X ^ 2 - C 2 * X : ℚ[X]) (X - 1 : ℚ[X]) hf2_deg hg2_deg hcop2) =
        2 := by rw [hdeg, hu 0, hu 1, map_add, signature_lineFormClass]; norm_num [u2]
  refine ⟨rank_bezoutA1Degree _ _ _ _ _, hsig, fun hz ↦ ?_, fun heq ↦ ?_⟩
  · have hwsig := congrArg WittRing.signature hz
    rw [WittRing.signature_mk, hsig, map_zero] at hwsig; norm_num at hwsig
  · have h1 := (bezoutA1Degree_rat_X_sq_sub_one hf1_deg hg1_deg hcop1).2.2.1
    rw [heq, hsig] at h1; norm_num at h1

end RationalSeparationWitnesses

end Polynomial
