module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Polynomial.Vieta

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Root Evolution, Bivariate Diagonal Divisibility, and Double-Root Cubic Identities

Time-dependent monic polynomial root evolution (Calogero identity and degree-`2` ODEs),
bivariate diagonal divisibility in `MvPolynomial (Fin 2) R`, and Vieta/ODE identities for
monic cubics with a double root under standard Lean axioms.

## Main declarations

- `Polynomial.hasDerivAt_eval_timeDependent`, `Polynomial.hasDerivAt_coeff_timeDependent`,
  `Polynomial.differentiableAt_coeff_timeDependent`, `Polynomial.sum_coeff_hasDerivAt_mul_pow_eq`,
  `Polynomial.sum_deriv_coeff_timeDependent`, `Polynomial.hasDerivAt_root_eq`,
  `Polynomial.hasDerivAt_root_eq_of_ne`, `Polynomial.hasDerivAt_root_eq_deriv`,
  `Polynomial.hasDerivAt_quadraticRoot_eq`, `Polynomial.hasDerivAt_of_quadraticRoot_ode`,
  `Polynomial.hasDerivAt_of_quadraticRoot_eq_zero`,
  `Polynomial.hasDerivAt_vieta_of_quadraticRoot_ode`.
- `Polynomial.X_sub_Y_dvd_iff_rename_eq_zero`, `Polynomial.X_sub_Y_dvd_of_diag_eq_zero`,
  `Polynomial.exists_poly_quotient_of_diag_rename_eq_zero`,
  `Polynomial.exists_poly_quotient_of_diag_eq_zero`,
  `Polynomial.exists_poly_quotient_of_diag_eq_zero_eval`.
- `Polynomial.doubleRootCubic_eq`, `Polynomial.doubleRootCubic_vieta_relations`,
  `Polynomial.doubleRootCubic_hasDerivAt_of_pairOneTwo`,
  `Polynomial.doubleRootCubic_hasDerivAt_of_pairOneTwo_converse`,
  `Polynomial.doubleRootCubic_hasDerivAt_of_pairOneThree`,
  `Polynomial.doubleRootCubic_hasDerivAt_of_pairOneThree_converse`,
  `Polynomial.doubleRootCubic_hasDerivAt_of_pairTwoThree`,
  `Polynomial.doubleRootCubic_hasDerivAt_of_pairTwoThree_converse`.
-/

public section

noncomputable section

open scoped Topology

namespace Polynomial

/-! ### Time-dependent monic polynomials and the Calogero root-evolution identity -/

section TimeDependent

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {𝔽 : Type*} [NormedCommRing 𝔽] [NormedAlgebra 𝕜 𝔽]

private lemma natDegree_prod_X_sub_C_le {N : ℕ} (r : Fin N → 𝔽) :
    (∏ n : Fin N, (X - C (r n))).natDegree ≤ N := by
  have hterm : ∀ n ∈ (Finset.univ : Finset (Fin N)), (X - C (r n)).natDegree ≤ 1 := fun n _ ↦ by
    refine (natDegree_sub_le X (C (r n))).trans (max_le natDegree_X_le ?_)
    rw [natDegree_C]; exact zero_le_one
  refine (natDegree_prod_le (Finset.univ : Finset (Fin N)) fun n ↦ X - C (r n)).trans ?_
  simpa using Finset.sum_le_sum hterm

private lemma coeff_prod_X_sub_C_le {N : ℕ} (r : Fin N → 𝔽) {m : ℕ} (hm : m ≤ N) :
    (∏ n : Fin N, (X - C (r n))).coeff m =
      (-1) ^ (N - m) * ∑ S ∈ Finset.univ.powersetCard (N - m), ∏ n ∈ S, r n := by
  have hsub : ∀ n : Fin N, (X - C (r n) : 𝔽[X]) = X + C (-r n) := fun n ↦ by
    rw [sub_eq_add_neg, map_neg]
  simp_rw [hsub]
  rw [Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin N)) (fun n ↦ -r n) (by simpa using hm)]
  simp only [Finset.card_univ, Fintype.card_fin]
  have hprod : ∀ S ∈ Finset.univ.powersetCard (N - m),
      ∏ n ∈ S, -r n = (-1) ^ (N - m) * ∏ n ∈ S, r n := fun S hS ↦ by
    rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum]

private lemma coeff_prod_X_sub_C_top {N : ℕ} (r : Fin N → 𝔽) :
    (∏ n : Fin N, (X - C (r n))).coeff N = 1 := by
  rw [coeff_prod_X_sub_C_le r le_rfl]; simp

private lemma coeff_prod_X_sub_C_gt {N : ℕ} (r : Fin N → 𝔽) {m : ℕ} (hm : N < m) :
    (∏ n : Fin N, (X - C (r n))).coeff m = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_prod_X_sub_C_le r) hm)

private lemma eval_prod_X_sub_C_eq_add_sum {N : ℕ} (r : Fin N → 𝔽) (z : 𝔽) :
    (∏ n : Fin N, (X - C (r n))).eval z =
      z ^ N + ∑ m ∈ Finset.range N, (∏ n : Fin N, (X - C (r n))).coeff m * z ^ m := by
  have hdeg : (∏ n : Fin N, (X - C (r n))).natDegree < N + 1 :=
    Nat.lt_succ_of_le (natDegree_prod_X_sub_C_le r)
  conv_lhs => rw [as_sum_range' (∏ n : Fin N, (X - C (r n))) (N + 1) hdeg]
  rw [Finset.sum_range_succ, eval_add, eval_finsetSum]
  simp_rw [eval_monomial, coeff_prod_X_sub_C_top, one_mul]
  rw [add_comm]

/-- Derivative of $t \mapsto p(t)(z)$ for $p(t) = \prod_{n : \mathrm{Fin}\, N} (X - C(x_n(t)))$. -/
theorem hasDerivAt_eval_timeDependent {N : ℕ} {x : Fin N → 𝕜 → 𝔽} {x' : Fin N → 𝔽} {t : 𝕜}
    (hx : ∀ n, HasDerivAt (x n) (x' n) t) (z : 𝔽) :
    HasDerivAt (fun s ↦ (∏ n : Fin N, (X - C (x n s))).eval z)
      (-∑ n : Fin N, x' n * ∏ l ∈ Finset.univ.erase n, (z - x l t)) t := by
  have heq : (fun s ↦ (∏ n : Fin N, (X - C (x n s))).eval z) =
      fun s ↦ ∏ n : Fin N, (z - x n s) := by ext s; simp [eval_prod]
  rw [heq]
  convert HasDerivAt.fun_finsetProd
    (fun n (_ : n ∈ Finset.univ) ↦ (hx n).const_sub z) using 1
  simp only [smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

/-- Derivative of the degree-$m$ coefficient ($m \le N$) of
$p(t) = \prod_{n : \mathrm{Fin}\, N} (X - C(x_n(t)))$ via Vieta's formula. -/
theorem hasDerivAt_coeff_timeDependent {N : ℕ} {x : Fin N → 𝕜 → 𝔽} {x' : Fin N → 𝔽} {t : 𝕜}
    (hx : ∀ n, HasDerivAt (x n) (x' n) t) {m : ℕ} (hm : m ≤ N) :
    HasDerivAt (fun s ↦ (∏ n : Fin N, (X - C (x n s))).coeff m)
      ((-1) ^ (N - m) * ∑ S ∈ Finset.univ.powersetCard (N - m),
        ∑ n ∈ S, x' n * ∏ l ∈ S.erase n, x l t) t := by
  have heq : (fun s ↦ (∏ n : Fin N, (X - C (x n s))).coeff m) =
      fun s ↦ (-1) ^ (N - m) * ∑ S ∈ Finset.univ.powersetCard (N - m), ∏ n ∈ S, x n s := by
    ext s; exact coeff_prod_X_sub_C_le (fun n ↦ x n s) hm
  rw [heq]
  have hS : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard (N - m),
      HasDerivAt (fun s ↦ ∏ n ∈ S, x n s) (∑ n ∈ S, x' n * ∏ l ∈ S.erase n, x l t) t := by
    intro S _
    convert HasDerivAt.fun_finsetProd (fun n _ ↦ hx n) using 1
    exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_eq_mul, mul_comm]
  exact (HasDerivAt.fun_sum hS).const_mul ((-1 : 𝔽) ^ (N - m))

/-- Differentiability of every coefficient of a time-dependent monic polynomial. -/
theorem differentiableAt_coeff_timeDependent {N : ℕ} {x : Fin N → 𝕜 → 𝔽} {t : 𝕜}
    (hx : ∀ n, DifferentiableAt 𝕜 (x n) t) (m : ℕ) :
    DifferentiableAt 𝕜 (fun s ↦ (∏ n : Fin N, (X - C (x n s))).coeff m) t := by
  by_cases hm : m ≤ N
  · exact (hasDerivAt_coeff_timeDependent (fun n ↦ (hx n).hasDerivAt) hm).differentiableAt
  · have heq : (fun s ↦ (∏ n : Fin N, (X - C (x n s))).coeff m) = fun _ ↦ 0 := by
      ext s; exact coeff_prod_X_sub_C_gt (fun n ↦ x n s) (Nat.lt_of_not_le hm)
    rw [heq]; exact differentiableAt_const 0

/-- Calogero polynomial derivative identity relating coefficient derivatives to root derivatives. -/
theorem sum_coeff_hasDerivAt_mul_pow_eq {N : ℕ} {x : Fin N → 𝕜 → 𝔽} {x' : Fin N → 𝔽}
    {y : ℕ → 𝕜 → 𝔽} {y' : ℕ → 𝔽} {t : 𝕜}
    (hx : ∀ n, HasDerivAt (x n) (x' n) t) (hy : ∀ m < N, HasDerivAt (y m) (y' m) t)
    (hcoeff : ∀ m < N, ∀ᶠ s in 𝓝 t, y m s = (∏ n : Fin N, (X - C (x n s))).coeff m)
    (z : 𝔽) :
    ∑ m ∈ Finset.range N, y' m * z ^ m =
      -∑ n : Fin N, x' n * ∏ l ∈ Finset.univ.erase n, (z - x l t) := by
  have hterm : ∀ m ∈ Finset.range N,
      HasDerivAt (fun s ↦ (∏ n : Fin N, (X - C (x n s))).coeff m * z ^ m) (y' m * z ^ m) t := by
    intro m hm; rw [Finset.mem_range] at hm
    exact ((hy m hm).congr_of_eventuallyEq
      (Filter.Eventually.mono (hcoeff m hm) fun _ hs ↦ hs.symm)).mul_const _
  have hsum : HasDerivAt
      (fun s ↦ z ^ N + ∑ m ∈ Finset.range N, (∏ n : Fin N, (X - C (x n s))).coeff m * z ^ m)
      (∑ m ∈ Finset.range N, y' m * z ^ m) t := by
    simpa using (hasDerivAt_const t (z ^ N)).fun_add (HasDerivAt.fun_sum hterm)
  have heval : (fun s ↦ (∏ n : Fin N, (X - C (x n s))).eval z) =
      fun s ↦ z ^ N + ∑ m ∈ Finset.range N, (∏ n : Fin N, (X - C (x n s))).coeff m * z ^ m := by
    ext s; exact eval_prod_X_sub_C_eq_add_sum (fun n ↦ x n s) z
  rw [← heval] at hsum; exact hsum.unique (hasDerivAt_eval_timeDependent hx z)

/-- Coefficient-derivative identity expressed directly via `deriv`. -/
theorem sum_deriv_coeff_timeDependent {N : ℕ} {x : Fin N → 𝕜 → 𝔽} {x' : Fin N → 𝔽} {t : 𝕜}
    (hx : ∀ n, HasDerivAt (x n) (x' n) t) (z : 𝔽) :
    ∑ m ∈ Finset.range N, deriv (fun s ↦ (∏ n : Fin N, (X - C (x n s))).coeff m) t * z ^ m =
      -∑ n : Fin N, x' n * ∏ l ∈ Finset.univ.erase n, (z - x l t) :=
  sum_coeff_hasDerivAt_mul_pow_eq hx
    (fun m _ ↦ (differentiableAt_coeff_timeDependent
      (fun n ↦ (hx n).differentiableAt) m).hasDerivAt)
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl) z

end TimeDependent

section SimpleRootEvolution

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {𝔽 : Type*} [NormedField 𝔽] [NormedAlgebra 𝕜 𝔽]

/-- Calogero root-evolution formula at a simple root $x_n(t)$ with nonvanishing gap product. -/
theorem hasDerivAt_root_eq {N : ℕ} {x : Fin N → 𝕜 → 𝔽} {x' : Fin N → 𝔽}
    {y : ℕ → 𝕜 → 𝔽} {y' : ℕ → 𝔽} {t : 𝕜}
    (hx : ∀ l, HasDerivAt (x l) (x' l) t) (hy : ∀ m < N, HasDerivAt (y m) (y' m) t)
    (hcoeff : ∀ m < N, ∀ᶠ s in 𝓝 t, y m s = (∏ l : Fin N, (X - C (x l s))).coeff m)
    {n : Fin N} (hprod : (∏ l ∈ Finset.univ.erase n, (x n t - x l t)) ≠ 0) :
    x' n = -(∏ l ∈ Finset.univ.erase n, (x n t - x l t))⁻¹ *
      ∑ m ∈ Finset.range N, y' m * x n t ^ m := by
  have hcal := sum_coeff_hasDerivAt_mul_pow_eq hx hy hcoeff (x n t)
  have hsingle :
      ∑ j : Fin N, x' j * ∏ l ∈ Finset.univ.erase j, (x n t - x l t) =
        x' n * ∏ l ∈ Finset.univ.erase n, (x n t - x l t) := by
    refine Finset.sum_eq_single n (fun j _ hjn ↦ ?_) (fun hn ↦ (hn (Finset.mem_univ n)).elim)
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjn.symm, Finset.mem_univ n⟩) (sub_self _),
      mul_zero]
  rw [hsingle] at hcal; rw [hcal]; field_simp [hprod]

/-- Calogero root-evolution formula when $x_n(t) \ne x_\ell(t)$ for all $\ell \ne n$. -/
theorem hasDerivAt_root_eq_of_ne {N : ℕ} {x : Fin N → 𝕜 → 𝔽} {x' : Fin N → 𝔽}
    {y : ℕ → 𝕜 → 𝔽} {y' : ℕ → 𝔽} {t : 𝕜}
    (hx : ∀ l, HasDerivAt (x l) (x' l) t) (hy : ∀ m < N, HasDerivAt (y m) (y' m) t)
    (hcoeff : ∀ m < N, ∀ᶠ s in 𝓝 t, y m s = (∏ l : Fin N, (X - C (x l s))).coeff m)
    {n : Fin N} (hne : ∀ l, l ≠ n → x n t ≠ x l t) :
    x' n = -(∏ l ∈ Finset.univ.erase n, (x n t - x l t))⁻¹ *
      ∑ m ∈ Finset.range N, y' m * x n t ^ m := by
  refine hasDerivAt_root_eq hx hy hcoeff ?_
  rw [Finset.prod_ne_zero_iff]
  exact fun l hl ↦ sub_ne_zero.mpr (hne l (Finset.mem_erase.mp hl).1)

/-- Calogero root-evolution formula using `deriv` of the polynomial coefficients. -/
theorem hasDerivAt_root_eq_deriv {N : ℕ} {x : Fin N → 𝕜 → 𝔽} {x' : Fin N → 𝔽} {t : 𝕜}
    (hx : ∀ l, HasDerivAt (x l) (x' l) t) {n : Fin N}
    (hne : ∀ l, l ≠ n → x n t ≠ x l t) :
    x' n = -(∏ l ∈ Finset.univ.erase n, (x n t - x l t))⁻¹ *
      ∑ m ∈ Finset.range N,
        deriv (fun s ↦ (∏ l : Fin N, (X - C (x l s))).coeff m) t * x n t ^ m :=
  hasDerivAt_root_eq_of_ne hx
    (fun m _ ↦ (differentiableAt_coeff_timeDependent
      (fun l ↦ (hx l).differentiableAt) m).hasDerivAt)
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl) hne

/-- Degree-$2$ root-evolution derivative equations for $y_1 = -(x_1 + x_2)$ and $y_2 = x_1 x_2$. -/
theorem hasDerivAt_quadraticRoot_eq {x₁ x₂ y₁ y₂ : 𝕜 → 𝔽} {x₁' x₂' y₁' y₂' : 𝔽} {t : 𝕜}
    (hx₁ : HasDerivAt x₁ x₁' t) (hx₂ : HasDerivAt x₂ x₂' t)
    (hy₁ : HasDerivAt y₁ y₁' t) (hy₂ : HasDerivAt y₂ y₂' t)
    (h₁ : ∀ᶠ s in 𝓝 t, y₁ s = -(x₁ s + x₂ s))
    (h₂ : ∀ᶠ s in 𝓝 t, y₂ s = x₁ s * x₂ s) (hne : x₁ t ≠ x₂ t) :
    x₁' = -(x₁ t * y₁' + y₂') / (x₁ t - x₂ t) ∧
      x₂' = (x₂ t * y₁' + y₂') / (x₁ t - x₂ t) := by
  have hy₁' : -(x₁' + x₂') = y₁' := ((hx₁.fun_add hx₂).fun_neg.congr_of_eventuallyEq h₁).unique hy₁
  have hy₂' : x₁' * x₂ t + x₁ t * x₂' = y₂' :=
    ((hx₁.fun_mul hx₂).congr_of_eventuallyEq h₂).unique hy₂
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hne
  exact ⟨by field_simp [hsub]; linear_combination -x₁ t * hy₁' - hy₂',
    by field_simp [hsub]; linear_combination x₂ t * hy₁' + hy₂'⟩

/-- Converse for $N = 2$: from differentiability of $x_1, x_2$ and $y_1, y_2$ near $t$ with
$y_1 = -(x_1 + x_2)$, $y_2 = x_1 x_2$, and $x_1(t) \ne x_2(t)$, deduce the root-evolution ODEs. -/
theorem hasDerivAt_of_quadraticRoot_ode {x₁ x₂ y₁ y₂ : 𝕜 → 𝔽} {y₁' y₂' : 𝔽} {t : 𝕜}
    (hy₁ : HasDerivAt y₁ y₁' t) (hy₂ : HasDerivAt y₂ y₂' t)
    (hx₁ : DifferentiableAt 𝕜 x₁ t) (hx₂ : DifferentiableAt 𝕜 x₂ t)
    (h₁ : ∀ᶠ s in 𝓝 t, y₁ s = -(x₁ s + x₂ s))
    (h₂ : ∀ᶠ s in 𝓝 t, y₂ s = x₁ s * x₂ s) (hne : x₁ t ≠ x₂ t) :
    HasDerivAt x₁ (-(x₁ t * y₁' + y₂') / (x₁ t - x₂ t)) t ∧
      HasDerivAt x₂ ((x₂ t * y₁' + y₂') / (x₁ t - x₂ t)) t := by
  obtain ⟨hdx₁, hdx₂⟩ := hasDerivAt_quadraticRoot_eq
    hx₁.hasDerivAt hx₂.hasDerivAt hy₁ hy₂ h₁ h₂ hne
  exact ⟨hdx₁ ▸ hx₁.hasDerivAt, hdx₂ ▸ hx₂.hasDerivAt⟩

/-- Root-reconstruction converse for $N = 2$: from $x_1^2 + y_1 x_1 + y_2 = 0$ and
$x_2 = -y_1 - x_1$ near $t$, recover $y_2 = x_1 x_2$ near $t$ and both derivative formulas. -/
theorem hasDerivAt_of_quadraticRoot_eq_zero {x₁ x₂ y₁ y₂ : 𝕜 → 𝔽} {y₁' y₂' : 𝔽} {t : 𝕜}
    (hy₁ : HasDerivAt y₁ y₁' t) (hy₂ : HasDerivAt y₂ y₂' t) (hx₁ : DifferentiableAt 𝕜 x₁ t)
    (hroot : ∀ᶠ s in 𝓝 t, x₁ s ^ 2 + y₁ s * x₁ s + y₂ s = 0)
    (hx₂ : ∀ᶠ s in 𝓝 t, x₂ s = -y₁ s - x₁ s) (hne : x₁ t ≠ x₂ t) :
    (∀ᶠ s in 𝓝 t, y₂ s = x₁ s * x₂ s) ∧
      HasDerivAt x₁ (-(x₁ t * y₁' + y₂') / (x₁ t - x₂ t)) t ∧
      HasDerivAt x₂ ((x₂ t * y₁' + y₂') / (x₁ t - x₂ t)) t := by
  have h₁ : ∀ᶠ s in 𝓝 t, y₁ s = -(x₁ s + x₂ s) := by
    filter_upwards [hx₂] with s hs; linear_combination hs
  have h₂ : ∀ᶠ s in 𝓝 t, y₂ s = x₁ s * x₂ s := by
    filter_upwards [hroot, hx₂] with s hs1 hs2; linear_combination hs1 - x₁ s * hs2
  have hx₂d : DifferentiableAt 𝕜 x₂ t :=
    (hy₁.differentiableAt.fun_neg.fun_sub hx₁).congr_of_eventuallyEq hx₂
  exact ⟨h₂, hasDerivAt_of_quadraticRoot_ode hy₁ hy₂ hx₁ hx₂d h₁ h₂ hne⟩

/-- ODE-to-Vieta converse for $N = 2$: if $x_1, x_2$ satisfy the quadratic root-evolution ODEs,
then $-(x_1 + x_2)$ and $x_1 x_2$ have derivatives $y_1'$ and $y_2'$. -/
theorem hasDerivAt_vieta_of_quadraticRoot_ode {x₁ x₂ : 𝕜 → 𝔽} {y₁' y₂' : 𝔽} {t : 𝕜}
    (hx₁ : HasDerivAt x₁ (-(x₁ t * y₁' + y₂') / (x₁ t - x₂ t)) t)
    (hx₂ : HasDerivAt x₂ ((x₂ t * y₁' + y₂') / (x₁ t - x₂ t)) t) (hne : x₁ t ≠ x₂ t) :
    HasDerivAt (fun s ↦ -(x₁ s + x₂ s)) y₁' t ∧ HasDerivAt (fun s ↦ x₁ s * x₂ s) y₂' t := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hne
  exact ⟨by convert (hx₁.fun_add hx₂).fun_neg using 1; field_simp [hsub]; ring,
    by convert hx₁.fun_mul hx₂ using 1; field_simp [hsub]; ring⟩

end SimpleRootEvolution

/-! ### Bivariate diagonal divisibility in `MvPolynomial (Fin 2) R` -/

section BivariateDivisibility

private lemma finSuccEquiv_eval_X_zero {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R) :
    (MvPolynomial.finSuccEquiv R 1 P).eval (MvPolynomial.X 0) =
      MvPolynomial.rename (fun _ : Fin 2 ↦ (0 : Fin 1)) P := by
  let lhs : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 1) R :=
    ((aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) R)).restrictScalars R).comp
      (MvPolynomial.finSuccEquiv R 1).toAlgHom
  let rhs : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 1) R :=
    MvPolynomial.rename (fun _ : Fin 2 ↦ (0 : Fin 1))
  rw [← coe_aeval_eq_eval]; change lhs P = rhs P; congr 1
  apply MvPolynomial.algHom_ext; rw [Fin.forall_fin_two]
  refine ⟨by simp [lhs, rhs, MvPolynomial.finSuccEquiv_X_zero], ?_⟩
  change Polynomial.aeval (MvPolynomial.X 0) (MvPolynomial.finSuccEquiv R 1
    (MvPolynomial.X (Fin.succ 0))) = MvPolynomial.rename (fun _ : Fin 2 ↦ (0 : Fin 1)) _
  rw [MvPolynomial.finSuccEquiv_X_succ]; simp

/-- In `MvPolynomial (Fin 2) R`, `X 0 - X 1 ∣ P` iff identifying both variables to `0` kills `P`. -/
theorem X_sub_Y_dvd_iff_rename_eq_zero {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.X 0 - MvPolynomial.X 1 ∣ P ↔
      MvPolynomial.rename (fun _ : Fin 2 ↦ (0 : Fin 1)) P = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩; simp
  · intro h
    have hroot : (MvPolynomial.finSuccEquiv R 1 P).IsRoot (MvPolynomial.X 0) := by
      rw [IsRoot, finSuccEquiv_eval_X_zero, h]
    obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hroot
    refine ⟨(MvPolynomial.finSuccEquiv R 1).symm Q, (MvPolynomial.finSuccEquiv R 1).injective ?_⟩
    have h1 : (1 : Fin 2) = Fin.succ 0 := rfl
    rw [map_mul, (MvPolynomial.finSuccEquiv R 1).apply_symm_apply, map_sub,
      MvPolynomial.finSuccEquiv_X_zero, h1, MvPolynomial.finSuccEquiv_X_succ, ← hQ]

/-- Bivariate diagonal divisibility over an infinite integral domain `R`: if
`eval (fun _ ↦ x) P = 0` for all `x : R`, then `X 0 - X 1 ∣ P` in `MvPolynomial (Fin 2) R`. -/
theorem X_sub_Y_dvd_of_diag_eq_zero {R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    (P : MvPolynomial (Fin 2) R) (h : ∀ x : R, MvPolynomial.eval (fun _ ↦ x) P = 0) :
    MvPolynomial.X 0 - MvPolynomial.X 1 ∣ P := by
  rw [X_sub_Y_dvd_iff_rename_eq_zero]
  let q : R[X] :=
    MvPolynomial.uniqueAlgEquiv R (Fin 1) (MvPolynomial.rename (fun _ : Fin 2 ↦ (0 : Fin 1)) P)
  have hq : q = 0 := by
    apply zero_of_eval_zero; intro x
    change (MvPolynomial.uniqueAlgEquiv R (Fin 1)
      (MvPolynomial.rename (fun _ : Fin 2 ↦ (0 : Fin 1)) P)).eval₂ (RingHom.id R) x = 0
    rw [MvPolynomial.eval₂_const_uniqueAlgEquiv]
    change MvPolynomial.eval (fun _ : Fin 1 ↦ x)
      (MvPolynomial.rename (fun _ : Fin 2 ↦ (0 : Fin 1)) P) = 0
    rw [MvPolynomial.eval_rename]; exact h x
  exact (MvPolynomial.uniqueAlgEquiv R (Fin 1)).injective (by simpa [q] using hq)

private noncomputable def vietaSubst {R : Type*} [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval
    ![-(MvPolynomial.X 0 + MvPolynomial.X 1), MvPolynomial.X 0 * MvPolynomial.X 1]

private lemma aeval_vietaSubst {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (x₁ x₂ : F) (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval ![x₁, x₂] (vietaSubst f) = MvPolynomial.aeval ![-(x₁ + x₂), x₁ * x₂] f := by
  change (MvPolynomial.aeval ![x₁, x₂]).comp vietaSubst f =
    MvPolynomial.aeval ![-(x₁ + x₂), x₁ * x₂] f
  congr 1; apply MvPolynomial.algHom_ext; rw [Fin.forall_fin_two]; simp [vietaSubst]

private lemma eval_diag_vietaSubst {R : Type*} [CommRing R] (x : R)
    (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.eval (fun _ : Fin 2 ↦ x) (vietaSubst f) =
      MvPolynomial.eval ![-2 * x, x ^ 2] f := by
  change (MvPolynomial.aeval (fun _ : Fin 2 ↦ x)).comp vietaSubst f =
    MvPolynomial.aeval ![-2 * x, x ^ 2] f
  congr 1; apply MvPolynomial.algHom_ext; rw [Fin.forall_fin_two]
  refine ⟨by simp [vietaSubst]; ring, by simp [vietaSubst]; ring⟩

private lemma rename_swap_vietaSubst {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (vietaSubst f) = vietaSubst f := by
  change (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).comp vietaSubst f = vietaSubst f
  congr 1; apply MvPolynomial.algHom_ext; rw [Fin.forall_fin_two]
  simp [vietaSubst, add_comm, mul_comm]

private lemma exists_poly_quotient_of_dvd {R : Type*} [CommRing R] {f₁ f₂ : MvPolynomial (Fin 2) R}
    (hdvd : MvPolynomial.X 0 - MvPolynomial.X 1 ∣
      MvPolynomial.X 0 * vietaSubst f₁ + vietaSubst f₂) :
    ∃ P : Fin 2 → MvPolynomial (Fin 2) R,
      ∀ {F : Type*} [Field F] [Algebra R F] {x₁ x₂ : F}, x₁ ≠ x₂ → ∀ n : Fin 2,
        (-1 : F) ^ ((n : ℕ) + 1) *
            (![x₁, x₂] n * MvPolynomial.aeval ![-(x₁ + x₂), x₁ * x₂] f₁ +
              MvPolynomial.aeval ![-(x₁ + x₂), x₁ * x₂] f₂) / (x₁ - x₂) =
          MvPolynomial.aeval ![x₁, x₂] (P n) := by
  rcases hdvd with ⟨Q, hQ⟩
  refine ⟨![-Q, -MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) Q], ?_⟩
  intro F _ _ x₁ x₂ hne
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · have heval := congrArg (MvPolynomial.aeval ![x₁, x₂]) hQ
    simp only [map_add, map_mul, map_sub, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, aeval_vietaSubst] at heval
    simp only [Fin.val_zero, zero_add, pow_one, Matrix.cons_val_zero, map_neg]
    rw [heval]; field_simp [hsub]
  · have hQ' := congrArg (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)) hQ
    simp only [map_add, map_mul, map_sub, MvPolynomial.rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_right, rename_swap_vietaSubst] at hQ'
    have heval := congrArg (MvPolynomial.aeval ![x₁, x₂]) hQ'
    simp only [map_add, map_mul, map_sub, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, aeval_vietaSubst] at heval
    simp only [Fin.val_one, Nat.reduceAdd, neg_one_sq, one_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_neg]
    rw [heval]; field_simp [hsub]; ring

/-- Polynomial quotient representation under the diagonal polynomial identity over any
`CommRing`. -/
theorem exists_poly_quotient_of_diag_rename_eq_zero {R : Type*} [CommRing R]
    (f₁ f₂ : MvPolynomial (Fin 2) R)
    (hdiag : MvPolynomial.rename (fun _ : Fin 2 ↦ (0 : Fin 1))
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) *
          MvPolynomial.aeval (![-(MvPolynomial.X 0 + MvPolynomial.X 1),
            MvPolynomial.X 0 * MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) R) f₁ +
        MvPolynomial.aeval (![-(MvPolynomial.X 0 + MvPolynomial.X 1),
          MvPolynomial.X 0 * MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) R) f₂) = 0) :
    ∃ P : Fin 2 → MvPolynomial (Fin 2) R,
      ∀ {F : Type*} [Field F] [Algebra R F] {x₁ x₂ : F}, x₁ ≠ x₂ → ∀ n : Fin 2,
        (-1 : F) ^ ((n : ℕ) + 1) *
            (![x₁, x₂] n * MvPolynomial.aeval ![-(x₁ + x₂), x₁ * x₂] f₁ +
              MvPolynomial.aeval ![-(x₁ + x₂), x₁ * x₂] f₂) / (x₁ - x₂) =
          MvPolynomial.aeval ![x₁, x₂] (P n) :=
  exists_poly_quotient_of_dvd ((X_sub_Y_dvd_iff_rename_eq_zero _).mpr hdiag)

/-- Polynomial quotient representation for quadratic root-evolution numerators over an infinite
integral domain `R`. -/
theorem exists_poly_quotient_of_diag_eq_zero {R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    (f₁ f₂ : MvPolynomial (Fin 2) R)
    (hdiag : ∀ x : R,
      x * MvPolynomial.eval ![-2 * x, x ^ 2] f₁ + MvPolynomial.eval ![-2 * x, x ^ 2] f₂ = 0) :
    ∃ P : Fin 2 → MvPolynomial (Fin 2) R,
      ∀ {F : Type*} [Field F] [Algebra R F] {x₁ x₂ : F}, x₁ ≠ x₂ → ∀ n : Fin 2,
        (-1 : F) ^ ((n : ℕ) + 1) *
            (![x₁, x₂] n * MvPolynomial.aeval ![-(x₁ + x₂), x₁ * x₂] f₁ +
              MvPolynomial.aeval ![-(x₁ + x₂), x₁ * x₂] f₂) / (x₁ - x₂) =
          MvPolynomial.aeval ![x₁, x₂] (P n) := by
  refine exists_poly_quotient_of_dvd (X_sub_Y_dvd_of_diag_eq_zero _ fun x ↦ ?_)
  simpa [eval_diag_vietaSubst] using hdiag x

/-- Specialization of `exists_poly_quotient_of_diag_eq_zero` to `F = R` using
`MvPolynomial.eval`. -/
theorem exists_poly_quotient_of_diag_eq_zero_eval {R : Type*} [Field R] [Infinite R]
    (f₁ f₂ : MvPolynomial (Fin 2) R)
    (hdiag : ∀ x : R,
      x * MvPolynomial.eval ![-2 * x, x ^ 2] f₁ + MvPolynomial.eval ![-2 * x, x ^ 2] f₂ = 0) :
    ∃ P : Fin 2 → MvPolynomial (Fin 2) R,
      ∀ {x₁ x₂ : R}, x₁ ≠ x₂ → ∀ n : Fin 2,
        (-1 : R) ^ ((n : ℕ) + 1) *
            (![x₁, x₂] n * MvPolynomial.eval ![-(x₁ + x₂), x₁ * x₂] f₁ +
              MvPolynomial.eval ![-(x₁ + x₂), x₁ * x₂] f₂) / (x₁ - x₂) =
          MvPolynomial.eval ![x₁, x₂] (P n) := by
  obtain ⟨P, hP⟩ := exists_poly_quotient_of_diag_eq_zero f₁ f₂ hdiag
  exact ⟨P, fun hne n ↦ by simpa [MvPolynomial.aeval_eq_eval] using hP hne n⟩

end BivariateDivisibility

/-! ### Double-root cubic polynomial relations and differential identities -/

section DoubleRootCubic

/-- Vieta expansion of a monic cubic with double root `x₁` and simple root `x₂`. -/
theorem doubleRootCubic_eq {R : Type*} [CommRing R] (x₁ x₂ : R) :
    (X - C x₁) ^ 2 * (X - C x₂) =
      X ^ 3 + C (-(2 * x₁ + x₂)) * X ^ 2 + C (x₁ * (x₁ + 2 * x₂)) * X + C (-x₁ ^ 2 * x₂) := by
  simp only [map_neg, map_add, map_mul, map_ofNat, map_pow]; ring

/-- Algebraic Vieta and double-root vanishing identities for `(X - C x₁)^2 * (X - C x₂)`. -/
theorem doubleRootCubic_vieta_relations {R : Type*} [CommRing R] {x₁ x₂ y₁ y₂ y₃ : R}
    (h₁ : y₁ = -(2 * x₁ + x₂)) (h₂ : y₂ = x₁ * (x₁ + 2 * x₂)) (h₃ : y₃ = -x₁ ^ 2 * x₂) :
    x₁ ^ 3 + y₁ * x₁ ^ 2 + y₂ * x₁ + y₃ = 0 ∧ 3 * x₁ ^ 2 + 2 * y₁ * x₁ + y₂ = 0 ∧
      2 * x₁ ^ 3 + y₁ * x₁ ^ 2 - y₃ = 0 ∧ x₁ ^ 3 - y₂ * x₁ - 2 * y₃ = 0 := by
  subst h₁ h₂ h₃; exact ⟨by ring, by ring, by ring, by ring⟩

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {𝔽 : Type*} [NormedField 𝔽] [NormedAlgebra 𝕜 𝔽]

private lemma deriv_neg_two_mul_add {x₁ x₂ y₁ : 𝕜 → 𝔽} {y₁' : 𝔽} {t : 𝕜}
    (hx₁ : DifferentiableAt 𝕜 x₁ t) (hx₂ : DifferentiableAt 𝕜 x₂ t)
    (hy₁ : HasDerivAt y₁ y₁' t) (h₁ : ∀ᶠ s in 𝓝 t, y₁ s = -(2 * x₁ s + x₂ s)) :
    -(2 * deriv x₁ t + deriv x₂ t) = y₁' :=
  (((hx₁.hasDerivAt.const_mul 2).fun_add hx₂.hasDerivAt).fun_neg.congr_of_eventuallyEq
    h₁).unique hy₁

private lemma deriv_mul_add_two_mul {x₁ x₂ y₂ : 𝕜 → 𝔽} {y₂' : 𝔽} {t : 𝕜}
    (hx₁ : DifferentiableAt 𝕜 x₁ t) (hx₂ : DifferentiableAt 𝕜 x₂ t)
    (hy₂ : HasDerivAt y₂ y₂' t) (h₂ : ∀ᶠ s in 𝓝 t, y₂ s = x₁ s * (x₁ s + 2 * x₂ s)) :
    deriv x₁ t * (x₁ t + 2 * x₂ t) + x₁ t * (deriv x₁ t + 2 * deriv x₂ t) = y₂' :=
  ((hx₁.hasDerivAt.fun_mul (hx₁.hasDerivAt.fun_add
    (hx₂.hasDerivAt.const_mul 2))).congr_of_eventuallyEq h₂).unique hy₂

private lemma deriv_neg_sq_mul {x₁ x₂ y₃ : 𝕜 → 𝔽} {y₃' : 𝔽} {t : 𝕜}
    (hx₁ : DifferentiableAt 𝕜 x₁ t) (hx₂ : DifferentiableAt 𝕜 x₂ t)
    (hy₃ : HasDerivAt y₃ y₃' t) (h₃ : ∀ᶠ s in 𝓝 t, y₃ s = -x₁ s ^ 2 * x₂ s) :
    -(2 * x₁ t ^ 1 * deriv x₁ t) * x₂ t + (-x₁ t ^ 2) * deriv x₂ t = y₃' :=
  ((((hx₁.hasDerivAt.fun_pow 2).fun_neg).fun_mul hx₂.hasDerivAt).congr_of_eventuallyEq
    h₃).unique hy₃

/-- Forward differential identity for pair $(y_1, y_2)$ of a double-root cubic. -/
theorem doubleRootCubic_hasDerivAt_of_pairOneTwo [NeZero (2 : 𝔽)]
    {x₁ x₂ y₁ y₂ : 𝕜 → 𝔽} {y₁' y₂' : 𝔽} {t : 𝕜}
    (hx₁ : DifferentiableAt 𝕜 x₁ t) (hx₂ : DifferentiableAt 𝕜 x₂ t)
    (hy₁ : HasDerivAt y₁ y₁' t) (hy₂ : HasDerivAt y₂ y₂' t)
    (h₁ : ∀ᶠ s in 𝓝 t, y₁ s = -(2 * x₁ s + x₂ s))
    (h₂ : ∀ᶠ s in 𝓝 t, y₂ s = x₁ s * (x₁ s + 2 * x₂ s)) (hne : x₁ t ≠ x₂ t) :
    HasDerivAt x₁ (-(2 * x₁ t * y₁' + y₂') / (2 * (x₁ t - x₂ t))) t ∧
      HasDerivAt x₂ (((x₁ t + x₂ t) * y₁' + y₂') / (x₁ t - x₂ t)) t := by
  have hy₁' := deriv_neg_two_mul_add hx₁ hx₂ hy₁ h₁
  have hy₂' := deriv_mul_add_two_mul hx₁ hx₂ hy₂ h₂
  have h2 : (2 : 𝔽) ≠ 0 := NeZero.ne 2
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨?_, ?_⟩
  · convert hx₁.hasDerivAt using 1
    field_simp [h2, hsub]
    rw [← hy₁', ← hy₂']; ring
  · convert hx₂.hasDerivAt using 1
    field_simp [hsub]
    rw [← hy₁', ← hy₂']; ring

/-- Converse for pair $(y_1, y_2)$ from $3 x_1^2 + 2 y_1 x_1 + y_2 = 0$ and $x_2 = -y_1 - 2 x_1$. -/
theorem doubleRootCubic_hasDerivAt_of_pairOneTwo_converse [NeZero (2 : 𝔽)]
    {x₁ x₂ y₁ y₂ : 𝕜 → 𝔽} {y₁' y₂' : 𝔽} {t : 𝕜}
    (hx₁ : DifferentiableAt 𝕜 x₁ t) (hy₁ : HasDerivAt y₁ y₁' t) (hy₂ : HasDerivAt y₂ y₂' t)
    (hroot : ∀ᶠ s in 𝓝 t, 3 * x₁ s ^ 2 + 2 * y₁ s * x₁ s + y₂ s = 0)
    (hx₂ : ∀ᶠ s in 𝓝 t, x₂ s = -y₁ s - 2 * x₁ s) (hne : x₁ t ≠ x₂ t) :
    (∀ᶠ s in 𝓝 t, y₂ s = x₁ s * (x₁ s + 2 * x₂ s)) ∧
      HasDerivAt x₁ (-(2 * x₁ t * y₁' + y₂') / (2 * (x₁ t - x₂ t))) t ∧
      HasDerivAt x₂ (((x₁ t + x₂ t) * y₁' + y₂') / (x₁ t - x₂ t)) t := by
  have h₁ : ∀ᶠ s in 𝓝 t, y₁ s = -(2 * x₁ s + x₂ s) := by
    filter_upwards [hx₂] with s hs; linear_combination hs
  have h₂ : ∀ᶠ s in 𝓝 t, y₂ s = x₁ s * (x₁ s + 2 * x₂ s) := by
    filter_upwards [hroot, hx₂] with s hs1 hs2; linear_combination hs1 - 2 * x₁ s * hs2
  have hx₂d : DifferentiableAt 𝕜 x₂ t :=
    (hy₁.differentiableAt.fun_neg.fun_sub (hx₁.const_mul 2)).congr_of_eventuallyEq hx₂
  exact ⟨h₂, doubleRootCubic_hasDerivAt_of_pairOneTwo hx₁ hx₂d hy₁ hy₂ h₁ h₂ hne⟩

/-- Forward differential identity for pair $(y_1, y_3)$ of a double-root cubic. -/
theorem doubleRootCubic_hasDerivAt_of_pairOneThree [NeZero (2 : 𝔽)]
    {x₁ x₂ y₁ y₃ : 𝕜 → 𝔽} {y₁' y₃' : 𝔽} {t : 𝕜}
    (hx₁ : DifferentiableAt 𝕜 x₁ t) (hx₂ : DifferentiableAt 𝕜 x₂ t)
    (hy₁ : HasDerivAt y₁ y₁' t) (hy₃ : HasDerivAt y₃ y₃' t)
    (h₁ : ∀ᶠ s in 𝓝 t, y₁ s = -(2 * x₁ s + x₂ s))
    (h₃ : ∀ᶠ s in 𝓝 t, y₃ s = -x₁ s ^ 2 * x₂ s) (hx₁0 : x₁ t ≠ 0) (hne : x₁ t ≠ x₂ t) :
    HasDerivAt x₁ (-(x₁ t ^ 2 * y₁' - y₃') / (2 * x₁ t * (x₁ t - x₂ t))) t ∧
      HasDerivAt x₂ ((x₁ t * x₂ t * y₁' - y₃') / (x₁ t * (x₁ t - x₂ t))) t := by
  have hy₁' := deriv_neg_two_mul_add hx₁ hx₂ hy₁ h₁
  have hy₃' := deriv_neg_sq_mul hx₁ hx₂ hy₃ h₃
  have h2 : (2 : 𝔽) ≠ 0 := NeZero.ne 2
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨?_, ?_⟩
  · convert hx₁.hasDerivAt using 1
    field_simp [h2, hx₁0, hsub]
    rw [← hy₁', ← hy₃']; ring
  · convert hx₂.hasDerivAt using 1
    field_simp [hx₁0, hsub]
    rw [← hy₁', ← hy₃']; ring

/-- Converse for pair $(y_1, y_3)$ from $2 x_1^3 + y_1 x_1^2 - y_3 = 0$ and $x_2 = -y_1 - 2 x_1$. -/
theorem doubleRootCubic_hasDerivAt_of_pairOneThree_converse [NeZero (2 : 𝔽)]
    {x₁ x₂ y₁ y₃ : 𝕜 → 𝔽} {y₁' y₃' : 𝔽} {t : 𝕜}
    (hx₁ : DifferentiableAt 𝕜 x₁ t) (hy₁ : HasDerivAt y₁ y₁' t) (hy₃ : HasDerivAt y₃ y₃' t)
    (hroot : ∀ᶠ s in 𝓝 t, 2 * x₁ s ^ 3 + y₁ s * x₁ s ^ 2 - y₃ s = 0)
    (hx₂ : ∀ᶠ s in 𝓝 t, x₂ s = -y₁ s - 2 * x₁ s) (hx₁0 : x₁ t ≠ 0) (hne : x₁ t ≠ x₂ t) :
    (∀ᶠ s in 𝓝 t, y₃ s = -x₁ s ^ 2 * x₂ s) ∧
      HasDerivAt x₁ (-(x₁ t ^ 2 * y₁' - y₃') / (2 * x₁ t * (x₁ t - x₂ t))) t ∧
      HasDerivAt x₂ ((x₁ t * x₂ t * y₁' - y₃') / (x₁ t * (x₁ t - x₂ t))) t := by
  have h₁ : ∀ᶠ s in 𝓝 t, y₁ s = -(2 * x₁ s + x₂ s) := by
    filter_upwards [hx₂] with s hs; linear_combination hs
  have h₃ : ∀ᶠ s in 𝓝 t, y₃ s = -x₁ s ^ 2 * x₂ s := by
    filter_upwards [hroot, hx₂] with s hs1 hs2; linear_combination -hs1 + x₁ s ^ 2 * hs2
  have hx₂d : DifferentiableAt 𝕜 x₂ t :=
    (hy₁.differentiableAt.fun_neg.fun_sub (hx₁.const_mul 2)).congr_of_eventuallyEq hx₂
  exact ⟨h₃, doubleRootCubic_hasDerivAt_of_pairOneThree hx₁ hx₂d hy₁ hy₃ h₁ h₃ hx₁0 hne⟩

/-- Forward differential identity for pair $(y_2, y_3)$ of a double-root cubic. -/
theorem doubleRootCubic_hasDerivAt_of_pairTwoThree [NeZero (2 : 𝔽)]
    {x₁ x₂ y₂ y₃ : 𝕜 → 𝔽} {y₂' y₃' : 𝔽} {t : 𝕜}
    (hx₁ : DifferentiableAt 𝕜 x₁ t) (hx₂ : DifferentiableAt 𝕜 x₂ t)
    (hy₂ : HasDerivAt y₂ y₂' t) (hy₃ : HasDerivAt y₃ y₃' t)
    (h₂ : ∀ᶠ s in 𝓝 t, y₂ s = x₁ s * (x₁ s + 2 * x₂ s))
    (h₃ : ∀ᶠ s in 𝓝 t, y₃ s = -x₁ s ^ 2 * x₂ s) (hx₁0 : x₁ t ≠ 0) (hne : x₁ t ≠ x₂ t) :
    HasDerivAt x₁ ((x₁ t * y₂' + 2 * y₃') / (2 * x₁ t * (x₁ t - x₂ t))) t ∧
      HasDerivAt x₂ (-(x₁ t * x₂ t * y₂' + (x₁ t + x₂ t) * y₃') /
        (x₁ t ^ 2 * (x₁ t - x₂ t))) t := by
  have hy₂' := deriv_mul_add_two_mul hx₁ hx₂ hy₂ h₂
  have hy₃' := deriv_neg_sq_mul hx₁ hx₂ hy₃ h₃
  have h2 : (2 : 𝔽) ≠ 0 := NeZero.ne 2
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨?_, ?_⟩
  · convert hx₁.hasDerivAt using 1
    field_simp [h2, hx₁0, hsub]
    rw [← hy₂', ← hy₃']; ring
  · convert hx₂.hasDerivAt using 1
    field_simp [hx₁0, hsub]
    rw [← hy₂', ← hy₃']; ring

/-- Converse for pair $(y_2, y_3)$ from $x_1^3 - y_2 x_1 - 2 y_3 = 0$ and $x_2 = -y_3 / x_1^2$. -/
theorem doubleRootCubic_hasDerivAt_of_pairTwoThree_converse [NeZero (2 : 𝔽)]
    {x₁ x₂ y₂ y₃ : 𝕜 → 𝔽} {y₂' y₃' : 𝔽} {t : 𝕜}
    (hx₁ : DifferentiableAt 𝕜 x₁ t) (hy₂ : HasDerivAt y₂ y₂' t) (hy₃ : HasDerivAt y₃ y₃' t)
    (hroot : ∀ᶠ s in 𝓝 t, x₁ s ^ 3 - y₂ s * x₁ s - 2 * y₃ s = 0)
    (hx₂ : ∀ᶠ s in 𝓝 t, x₂ s = -y₃ s / x₁ s ^ 2) (hx₁0 : x₁ t ≠ 0) (hne : x₁ t ≠ x₂ t) :
    (∀ᶠ s in 𝓝 t, y₂ s = x₁ s * (x₁ s + 2 * x₂ s) ∧ y₃ s = -x₁ s ^ 2 * x₂ s) ∧
      HasDerivAt x₁ ((x₁ t * y₂' + 2 * y₃') / (2 * x₁ t * (x₁ t - x₂ t))) t ∧
      HasDerivAt x₂ (-(x₁ t * x₂ t * y₂' + (x₁ t + x₂ t) * y₃') /
        (x₁ t ^ 2 * (x₁ t - x₂ t))) t := by
  have hx₁_ne : ∀ᶠ s in 𝓝 t, x₁ s ≠ 0 := hx₁.continuousAt.eventually_ne hx₁0
  have h₃ : ∀ᶠ s in 𝓝 t, y₃ s = -x₁ s ^ 2 * x₂ s := by
    filter_upwards [hx₁_ne, hx₂] with s hs0 hs2
    have hsq : x₁ s ^ 2 ≠ 0 := pow_ne_zero 2 hs0; rw [hs2]; field_simp [hsq]
  have h₂ : ∀ᶠ s in 𝓝 t, y₂ s = x₁ s * (x₁ s + 2 * x₂ s) := by
    filter_upwards [hx₁_ne, hroot, h₃] with s hs0 hs1 hs3
    exact mul_left_cancel₀ hs0 (by linear_combination -hs1 - 2 * hs3)
  have hmul : DifferentiableAt 𝕜 (fun s ↦ -y₃ s * (x₁ s ^ 2)⁻¹) t :=
    hy₃.differentiableAt.fun_neg.fun_mul ((hx₁.fun_pow 2).fun_inv (pow_ne_zero 2 hx₁0))
  have hx₂d : DifferentiableAt 𝕜 x₂ t :=
    hmul.congr_of_eventuallyEq (Filter.Eventually.mono hx₂ fun s hs ↦ by simp [hs, div_eq_mul_inv])
  have h23 : ∀ᶠ s in 𝓝 t, y₂ s = x₁ s * (x₁ s + 2 * x₂ s) ∧ y₃ s = -x₁ s ^ 2 * x₂ s := by
    filter_upwards [h₂, h₃] with s hs2 hs3; exact ⟨hs2, hs3⟩
  exact ⟨h23, doubleRootCubic_hasDerivAt_of_pairTwoThree hx₁ hx₂d hy₂ hy₃ h₂ h₃ hx₁0 hne⟩

end DoubleRootCubic

end Polynomial
