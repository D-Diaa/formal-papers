module

public import PaperLib.AlgebraicGeometry.Real.FewnomialCircuit.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Bihan--Sottile Gale Duality, Rolle Bounds, Bihan's Sharp Bound, and Circuit Necessity

This module develops Bihan--Sottile Gale duality, the logarithmic Jacobian determinant identity,
Rolle bounds on the Gale master function, Bihan's sharp bound $\le n + 1$ for $(n + 2)$-nomial
systems in $n$ variables, and affine circuit necessity on top of
`PaperLib.AlgebraicGeometry.Real.FewnomialCircuit.Basic`.

## Main declarations

* `Fewnomial.galeMaster`, `Fewnomial.galeDerivPoly`, `Fewnomial.galeNondegenerateSet`,
  `Fewnomial.galeSolInv`, `Fewnomial.galeSolEquiv`, `Fewnomial.galeNondegenerateSolEquiv`,
  `Fewnomial.det_logJacobianMatrix_diag_eq_eval_galeDerivPoly`: Gale master function, Gale
  derivative polynomial, logarithmic Jacobian determinant identity, and Bihan--Sottile bijections.
* `Fewnomial.finite_galeNondegenerateSet`, `Fewnomial.ncard_galeNondegenerateSet_le`,
  `Fewnomial.ncard_galeNondegenerateSet_le_of_exists_zero`,
  `Fewnomial.ncard_galeNondegenerateSet_le_of_sum_eq_zero`,
  `Fewnomial.galeDerivPoly_ne_zero_of_ncard_eq`,
  `Fewnomial.natDegree_galeDerivPoly_eq_of_ncard_eq`,
  `Fewnomial.exists_interleaved_roots_galeDerivPoly_of_ncard_eq`: Rolle bounds on Gale solutions
  and interleaved roots of the Gale derivative polynomial.
* `Fewnomial.finite_setOf_isNondegeneratePosSol`,
  `Fewnomial.ncard_setOf_isNondegeneratePosSol_le`,
  `Fewnomial.isAffineCircuit_of_ncard_isNondegeneratePosSol_eq`: Bihan's sharp $\le n + 1$ bound
  and affine circuit necessity.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Fewnomial

/-! ### Gale Master Function, Derivative Polynomial, and Gale Duality -/

section GaleDuality

variable {n : ℕ}

/-- The Gale master function
$\Phi_{a, b, \lambda, \lambda_{\mathrm{last}}}(y) = y^{\lambda_{\mathrm{last}}}
\prod_{i=1}^n (a_i + b_i y)^{\lambda_i}$. -/
noncomputable def galeMaster (a b lam : Fin n → ℝ) (lam_last y : ℝ) : ℝ :=
  y ^ lam_last * ∏ i : Fin n, (a i + b i * y) ^ lam i

lemma galeMaster_def (a b lam : Fin n → ℝ) (lam_last : ℝ) :
    galeMaster a b lam lam_last =
      fun y ↦ y ^ lam_last * ∏ i : Fin n, (a i + b i * y) ^ lam i :=
  rfl

@[simp, grind =]
lemma galeMaster_apply (a b lam : Fin n → ℝ) (lam_last y : ℝ) :
    galeMaster a b lam lam_last y =
      y ^ lam_last * ∏ i : Fin n, (a i + b i * y) ^ lam i := rfl

/-- On `posChamber a b`, the Gale master function is strictly positive. -/
theorem galeMaster_pos (a b lam : Fin n → ℝ) (lam_last : ℝ) {y : ℝ} (hy : y ∈ posChamber a b) :
    0 < galeMaster a b lam lam_last y :=
  mul_pos (Real.rpow_pos_of_pos hy.1 _)
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hy.2 i) _)

/-- Logarithm of the Gale master function on `posChamber a b`. -/
theorem log_galeMaster (a b lam : Fin n → ℝ) (lam_last : ℝ) {y : ℝ} (hy : y ∈ posChamber a b) :
    Real.log (galeMaster a b lam lam_last y) =
      lam_last * Real.log y + ∑ i : Fin n, lam i * Real.log (a i + b i * y) := by
  rw [galeMaster_apply,
    Real.log_mul (Real.rpow_pos_of_pos hy.1 _).ne'
      (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hy.2 i) _).ne',
    Real.log_rpow hy.1,
    Real.log_prod (fun i _ ↦ (Real.rpow_pos_of_pos (hy.2 i) _).ne')]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ Real.log_rpow (hy.2 i) (lam i))

/-- The Gale derivative polynomial
$P_{a, b, \lambda, \lambda_{\mathrm{last}}}(Y) = \lambda_{\mathrm{last}} \prod_j (a_j + b_j Y) +
Y \sum_i \lambda_i b_i \prod_{j \ne i} (a_j + b_j Y) \in \mathbb{R}[Y]$. -/
noncomputable def galeDerivPoly (a b lam : Fin n → ℝ) (lam_last : ℝ) : ℝ[X] :=
  Polynomial.C lam_last * (∏ j : Fin n, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)) +
    Polynomial.X * ∑ i : Fin n, Polynomial.C (lam i * b i) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)

lemma galeDerivPoly_def (a b lam : Fin n → ℝ) (lam_last : ℝ) :
    galeDerivPoly a b lam lam_last =
      Polynomial.C lam_last *
          (∏ j : Fin n, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)) +
        Polynomial.X * ∑ i : Fin n, Polynomial.C (lam i * b i) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X) :=
  rfl

/-- Evaluation of `galeDerivPoly` at $y \in \mathbb{R}$. -/
@[simp, grind =]
theorem eval_galeDerivPoly (a b lam : Fin n → ℝ) (lam_last y : ℝ) :
    (galeDerivPoly a b lam lam_last).eval y =
      lam_last * (∏ j : Fin n, (a j + b j * y)) +
        y * ∑ i : Fin n, lam i * b i * ∏ j ∈ Finset.univ.erase i, (a j + b j * y) := by
  simp only [galeDerivPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_prod]
  congr 2
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.eval_prod]

private lemma natDegree_prod_linear_le (a b : Fin n → ℝ) (s : Finset (Fin n)) :
    (∏ j ∈ s, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).natDegree ≤ s.card := by
  have hlin : ∀ j : Fin n,
      (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X).natDegree ≤ 1 := fun j ↦
    (Polynomial.natDegree_add_le _ _).trans <| max_le (by simp) <|
      (Polynomial.natDegree_mul_le).trans (by simp)
  calc (∏ j ∈ s, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).natDegree
      ≤ ∑ j ∈ s, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ s, 1 := Finset.sum_le_sum (f := fun j ↦
        (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X).natDegree) fun j _ ↦ hlin j
    _ = s.card := by simp

private lemma natDegree_prod_linear_le_sub_one (a b : Fin n → ℝ) {i₀ : Fin n} (hb0 : b i₀ = 0)
    (s : Finset (Fin n)) (hi₀ : i₀ ∈ s) :
    (∏ j ∈ s, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).natDegree ≤
      s.card - 1 := by
  rw [← Finset.mul_prod_erase s _ hi₀]
  have hdeg0 : (Polynomial.C (a i₀) + Polynomial.C (b i₀) * Polynomial.X).natDegree = 0 := by
    simp [hb0]
  calc ((Polynomial.C (a i₀) + Polynomial.C (b i₀) * Polynomial.X) *
          ∏ j ∈ s.erase i₀, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).natDegree
      ≤ (Polynomial.C (a i₀) + Polynomial.C (b i₀) * Polynomial.X).natDegree +
          (∏ j ∈ s.erase i₀,
            (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + (s.erase i₀).card := Nat.add_le_add hdeg0.le (natDegree_prod_linear_le a b _)
    _ = s.card - 1 := by rw [zero_add, Finset.card_erase_of_mem hi₀]

/-- The degree of `galeDerivPoly` is at most $n$. -/
theorem natDegree_galeDerivPoly_le (a b lam : Fin n → ℝ) (lam_last : ℝ) :
    (galeDerivPoly a b lam lam_last).natDegree ≤ n := by
  have hterm1 : (Polynomial.C lam_last *
      ∏ j : Fin n, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).natDegree ≤ n :=
    (Polynomial.natDegree_C_mul_le _ _).trans <| by
      simpa using natDegree_prod_linear_le a b Finset.univ
  have hterm2 : (Polynomial.X * ∑ i : Fin n, Polynomial.C (lam i * b i) *
      ∏ j ∈ Finset.univ.erase i,
        (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).natDegree ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_X]
      have hsum : (∑ i : Fin n, Polynomial.C (lam i * b i) *
          ∏ j ∈ Finset.univ.erase i,
            (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).natDegree ≤ n - 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun i _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans ?_⟩
        simpa [Finset.card_erase_of_mem (Finset.mem_univ i)] using
          natDegree_prod_linear_le a b (Finset.univ.erase i)
      omega
  exact (Polynomial.natDegree_add_le _ _).trans (max_le hterm1 hterm2)

private lemma natDegree_galeDerivPoly_le_sub_one_of_b_eq_zero (hn : 1 ≤ n)
    {a b lam : Fin n → ℝ} (lam_last : ℝ) {i₀ : Fin n} (hb0 : b i₀ = 0) :
    (galeDerivPoly a b lam lam_last).natDegree ≤ n - 1 := by
  have hterm1 : (Polynomial.C lam_last *
      ∏ j : Fin n, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).natDegree ≤
        n - 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans <| by
      simpa using natDegree_prod_linear_le_sub_one a b hb0 Finset.univ (Finset.mem_univ i₀)
  have hterm2 : (Polynomial.X * ∑ i : Fin n, Polynomial.C (lam i * b i) *
      ∏ j ∈ Finset.univ.erase i,
        (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).natDegree ≤ n - 1 := by
    by_cases hn1 : n = 1
    · subst hn1
      have hi₀_eq : i₀ = 0 := Subsingleton.elim _ _
      subst hi₀_eq
      have hzero : (∑ i : Fin 1, Polynomial.C (lam i * b i) *
          ∏ j ∈ Finset.univ.erase i,
            (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)) = 0 := by simp [hb0]
      rw [hzero]; simp
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_X]
      have hsum : (∑ i : Fin n, Polynomial.C (lam i * b i) *
          ∏ j ∈ Finset.univ.erase i,
            (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).natDegree ≤ n - 2 := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun i _ ↦ ?_⟩
        by_cases hii : i = i₀
        · subst hii; simp [hb0]
        · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          have hi₀_in : i₀ ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hii, Finset.mem_univ i₀⟩
          have hdeg := natDegree_prod_linear_le_sub_one a b hb0 (Finset.univ.erase i) hi₀_in
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at hdeg
          omega
      omega
  exact (Polynomial.natDegree_add_le _ _).trans (max_le hterm1 hterm2)

private lemma coeff_prod_linear_eq_prod (a b : Fin n → ℝ) (s : Finset (Fin n)) :
    (∏ j ∈ s, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).coeff s.card =
      ∏ j ∈ s, b j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.card_insert_of_notMem hk]
    have hdeg_s := natDegree_prod_linear_le a b s
    have hzero : (∏ j ∈ s, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).coeff
        (s.card + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, hzero, mul_zero, zero_add,
      mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih]

/-- The degree-$n$ coefficient of `galeDerivPoly` is
$(\lambda_{\mathrm{last}} + \sum_i \lambda_i) \prod_j b_j$. -/
theorem coeff_galeDerivPoly_top (a b lam : Fin n → ℝ) (lam_last : ℝ) :
    (galeDerivPoly a b lam lam_last).coeff n =
      (lam_last + ∑ i : Fin n, lam i) * ∏ j : Fin n, b j := by
  rw [galeDerivPoly_def, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  have h1 : (∏ j : Fin n, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).coeff n =
      ∏ j : Fin n, b j := by
    simpa using coeff_prod_linear_eq_prod a b Finset.univ
  rw [h1]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Polynomial.coeff_X_mul, ← Polynomial.lcoeff_apply, map_sum]
    have hterm : ∀ i : Fin (m + 1),
        Polynomial.lcoeff ℝ m (Polynomial.C (lam i * b i) * ∏ j ∈ Finset.univ.erase i,
          (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)) =
        lam i * ∏ j : Fin (m + 1), b j := fun i ↦ by
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
      have hcard : (Finset.univ.erase i).card = m := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      have hpr := coeff_prod_linear_eq_prod a b (Finset.univ.erase i)
      rw [hcard] at hpr
      rw [hpr, mul_assoc, Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)]
    simp_rw [hterm]
    rw [← Finset.sum_mul, add_mul]

/-- Explicit derivative of `galeMaster` at every point $y \in \Delta^+(a, b)$:
$\Phi'(y) = \Phi(y) \cdot P(y) / (y \prod_i (a_i + b_i y))$. -/
theorem hasDerivAt_galeMaster (a b lam : Fin n → ℝ) (lam_last : ℝ) {y : ℝ}
    (hy : y ∈ posChamber a b) :
    HasDerivAt (galeMaster a b lam lam_last)
      (galeMaster a b lam lam_last y * (galeDerivPoly a b lam lam_last).eval y /
        (y * ∏ i : Fin n, (a i + b i * y))) y := by
  have hpos_y : 0 < y := hy.1
  have hpos_lin : ∀ i : Fin n, 0 < a i + b i * y := hy.2
  have hprod_ne : (∏ i : Fin n, (a i + b i * y)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ hpos_lin i).ne'
  let g : ℝ → ℝ := fun t ↦ lam_last * Real.log t + ∑ i : Fin n, lam i * Real.log (a i + b i * t)
  have hg : HasDerivAt g
      (lam_last * y⁻¹ + ∑ i : Fin n, lam i * (b i / (a i + b i * y))) y := by
    have h1 : HasDerivAt (fun t ↦ lam_last * Real.log t) (lam_last * y⁻¹) y :=
      (Real.hasDerivAt_log hpos_y.ne').const_mul lam_last
    have h2 : HasDerivAt (fun t ↦ ∑ i : Fin n, lam i * Real.log (a i + b i * t))
        (∑ i : Fin n, lam i * (b i / (a i + b i * y))) y := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hlin : HasDerivAt (fun t ↦ a i + b i * t) (b i) y := by
        simpa using (hasDerivAt_id y |>.const_mul (b i)).const_add (a i)
      have hlog : HasDerivAt (fun t ↦ Real.log (a i + b i * t)) (b i / (a i + b i * y)) y := by
        have hcomp := (Real.hasDerivAt_log (hpos_lin i).ne').comp y hlin
        simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hcomp
      exact hlog.const_mul (lam i)
    exact h1.add h2
  have hexp : HasDerivAt (fun t ↦ Real.exp (g t))
      (Real.exp (g y) * (lam_last * y⁻¹ + ∑ i : Fin n, lam i * (b i / (a i + b i * y)))) y :=
    hg.exp
  have hev : (fun t ↦ Real.exp (g t)) =ᶠ[nhds y] galeMaster a b lam lam_last := by
    filter_upwards [(isOpen_posChamber a b).mem_nhds hy] with t ht
    change Real.exp (lam_last * Real.log t + ∑ i : Fin n, lam i * Real.log (a i + b i * t)) = _
    rw [← log_galeMaster a b lam lam_last ht, Real.exp_log (galeMaster_pos a b lam lam_last ht)]
  have hderiv := hexp.congr_of_eventuallyEq hev.symm
  have hgy : Real.exp (g y) = galeMaster a b lam lam_last y := by
    change Real.exp (lam_last * Real.log y + ∑ i : Fin n, lam i * Real.log (a i + b i * y)) = _
    rw [← log_galeMaster a b lam lam_last hy, Real.exp_log (galeMaster_pos a b lam lam_last hy)]
  have hfrac : lam_last * y⁻¹ + ∑ i : Fin n, lam i * (b i / (a i + b i * y)) =
      (galeDerivPoly a b lam lam_last).eval y / (y * ∏ i : Fin n, (a i + b i * y)) := by
    rw [eval_galeDerivPoly, add_div]
    congr 1
    · rw [mul_div_mul_right _ _ hprod_ne, div_eq_mul_inv]
    · rw [mul_div_mul_left _ _ hpos_y.ne', Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsplit : (∏ j : Fin n, (a j + b j * y)) =
          (a i + b i * y) * ∏ j ∈ Finset.univ.erase i, (a j + b j * y) :=
        (Finset.mul_prod_erase Finset.univ (fun j ↦ a j + b j * y) (Finset.mem_univ i)).symm
      have her_ne : (∏ j ∈ Finset.univ.erase i, (a j + b j * y)) ≠ 0 :=
        (Finset.prod_pos fun j _ ↦ hpos_lin j).ne'
      rw [hsplit, mul_div_mul_right _ _ her_ne, mul_div_assoc]
  rw [hgy, hfrac, ← mul_div_assoc] at hderiv
  exact hderiv

/-- On `posChamber a b`, the derivative of `galeMaster` vanishes if and only if `galeDerivPoly`
vanishes. -/
theorem deriv_galeMaster_eq_zero_iff (a b lam : Fin n → ℝ) (lam_last : ℝ) {y : ℝ}
    (hy : y ∈ posChamber a b) :
    deriv (galeMaster a b lam lam_last) y = 0 ↔ (galeDerivPoly a b lam lam_last).eval y = 0 := by
  rw [(hasDerivAt_galeMaster a b lam lam_last hy).deriv]
  have hpos_m : galeMaster a b lam lam_last y ≠ 0 := (galeMaster_pos a b lam lam_last hy).ne'
  have hpos_d : y * ∏ i : Fin n, (a i + b i * y) ≠ 0 :=
    mul_ne_zero hy.1.ne' (Finset.prod_pos fun i _ ↦ hy.2 i).ne'
  rw [div_eq_zero_iff, mul_eq_zero, or_iff_left hpos_d, or_iff_right hpos_m]

/-- Multiplicative cancellation along a linear relation
$\sum_i \lambda_i v_i + \lambda_{\mathrm{last}} v_{\mathrm{last}} = 0$: any positive solution of
the diagonal system satisfies $\Phi(z^{v_{\mathrm{last}}}) = 1$. -/
theorem galeMaster_realMonomial_eq_one_of_diag {v : Fin n → Fin n → ℝ} {v_last : Fin n → ℝ}
    {a b lam : Fin n → ℝ} {lam_last : ℝ}
    (hrel : ∑ i : Fin n, lam i • v i + lam_last • v_last = 0)
    {z : Fin n → ℝ} (hz : IsPositiveVec z)
    (hsol : ∀ i : Fin n, realMonomial (v i) z = a i + b i * realMonomial v_last z) :
    galeMaster a b lam lam_last (realMonomial v_last z) = 1 := by
  rw [galeMaster_apply]
  have hrew : (∏ i : Fin n, (a i + b i * realMonomial v_last z) ^ lam i) =
      ∏ i : Fin n, realMonomial (lam i • v i) z :=
    Finset.prod_congr rfl fun i _ ↦ by rw [← hsol i, realMonomial_smul _ _ hz]
  rw [hrew, ← realMonomial_smul lam_last v_last hz]
  have hprod : ∀ s : Finset (Fin n),
      (∏ i ∈ s, realMonomial (lam i • v i) z) = realMonomial (∑ i ∈ s, lam i • v i) z := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [realMonomial_zero]
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk, ih, realMonomial_add _ _ hz]
  rw [hprod Finset.univ, mul_comm, ← realMonomial_add _ _ hz, hrel, realMonomial_zero]

/-- Logarithmic Jacobian determinant identity for a diagonal circuit system:
$\det J_{\log} = \lambda_{\mathrm{last}}^{-1} (\det V) P(y)$ where $V = \mathrm{Matrix.of}\, v$
and $y = z^{v_{\mathrm{last}}}$. -/
theorem det_logJacobianMatrix_diag_eq_eval_galeDerivPoly
    {v : Fin n → Fin n → ℝ} {v_last : Fin n → ℝ}
    {a b lam : Fin n → ℝ} {lam_last : ℝ} (hlam_last : lam_last ≠ 0)
    (hrel : ∑ i : Fin n, lam i • v i + lam_last • v_last = 0)
    {z : Fin n → ℝ} (hz : IsPositiveVec z)
    (hsol : ∀ i : Fin n, realMonomial (v i) z = a i + b i * realMonomial v_last z) :
    (logJacobianMatrix (diagCoeff a b) (diagExponents v v_last) (logVec z)).det =
      lam_last⁻¹ * (Matrix.of v).det *
        (galeDerivPoly a b lam lam_last).eval (realMonomial v_last z) := by
  let y : ℝ := realMonomial v_last z
  let d : Fin n → ℝ := fun i ↦ a i + b i * y
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ by
    dsimp only [d, y]; rw [← hsol i]; exact realMonomial_pos (v i) hz
  have hv_last : ∀ j : Fin n, v_last j = -lam_last⁻¹ * ∑ k : Fin n, lam k * v k j := fun j ↦ by
    have h1j := congr_fun hrel j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1j
    have h2 : lam_last * v_last j = -∑ k : Fin n, lam k * v k j := by linarith
    calc v_last j = lam_last⁻¹ * (lam_last * v_last j) := (inv_mul_cancel_left₀ hlam_last _).symm
      _ = lam_last⁻¹ * (-∑ k : Fin n, lam k * v k j) := by rw [h2]
      _ = -lam_last⁻¹ * ∑ k : Fin n, lam k * v k j := by ring
  let u : Fin n → ℝ := fun i ↦ b i * y * lam_last⁻¹ / d i
  let R1 : Matrix (Fin n) (Fin n) ℝ :=
    1 + Matrix.replicateCol (Fin 1) u * Matrix.replicateRow (Fin 1) lam
  have hJ_eq : logJacobianMatrix (diagCoeff a b) (diagExponents v v_last) (logVec z) =
      Matrix.diagonal d * R1 * Matrix.of v := by
    ext i j
    rw [logJacobianMatrix_apply, expVec_logVec hz, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [diagCoeff_last, diagExponents_last, Pi.zero_apply, mul_zero, zero_mul, add_zero,
      diagCoeff_castSucc_last, diagExponents_castSucc_last, diagCoeff_castSucc_castSucc,
      diagExponents_castSucc_castSucc, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, hsol i]
    rw [hv_last j]
    have hrhs : (Matrix.diagonal d * R1 * Matrix.of v) i j =
        d i * v i j + b i * y * lam_last⁻¹ * ∑ k : Fin n, lam k * v k j := by
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin n, (Matrix.diagonal d * R1) i k * Matrix.of v k j =
          (if i = k then d i * v i j else 0) + b i * y * lam_last⁻¹ * (lam k * v k j) := fun k ↦ by
        rw [Matrix.diagonal_mul]
        simp only [R1, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
          Matrix.replicateCol_apply, Matrix.replicateRow_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, u]
        have hmul : d i * (b i * y * lam_last⁻¹ / d i * lam k) =
            b i * y * lam_last⁻¹ * lam k := by
          rw [← mul_assoc, mul_div_cancel₀ _ (hd_pos i).ne']
        rw [mul_add, hmul, add_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
        split_ifs with hik
        · subst hik; ring
        · ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq,
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ i)).elim, ← Finset.mul_sum]
    rw [hrhs]
    dsimp only [d, y]
    ring
  have hdet_R1 : R1.det = 1 + dotProduct lam u :=
    Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) u lam
  rw [hJ_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hdet_R1]
  have hprod_eq : (∏ i : Fin n, d i) * (1 + dotProduct lam u) =
      lam_last⁻¹ * (galeDerivPoly a b lam lam_last).eval y := by
    rw [eval_galeDerivPoly, mul_add, mul_one, dotProduct, Finset.mul_sum, mul_add]
    congr 1
    · dsimp only [d]; rw [← mul_assoc, inv_mul_cancel₀ hlam_last, one_mul]
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsplit : (∏ j : Fin n, d j) = d i * ∏ j ∈ Finset.univ.erase i, d j :=
        (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)).symm
      have hdi_ne : a i + b i * y ≠ 0 := (hd_pos i).ne'
      rw [hsplit]
      dsimp only [u, d]
      field_simp [hdi_ne, hlam_last]
  rw [hprod_eq]
  ring

/-- The set of non-degenerate Gale solutions in the open positive chamber:
$\mathcal{S}_{\mathrm{Gale}}(a, b, \lambda, \lambda_{\mathrm{last}}) =
\{y \in \Delta^+(a, b) \mid \Phi(y) = 1 \wedge \Phi'(y) \neq 0\}$. -/
def galeNondegenerateSet (a b lam : Fin n → ℝ) (lam_last : ℝ) : Set ℝ :=
  {y : ℝ | y ∈ posChamber a b ∧
    galeMaster a b lam lam_last y = 1 ∧
    deriv (galeMaster a b lam lam_last) y ≠ 0}

lemma galeNondegenerateSet_def (a b lam : Fin n → ℝ) (lam_last : ℝ) :
    galeNondegenerateSet a b lam lam_last =
      {y : ℝ | y ∈ posChamber a b ∧
        galeMaster a b lam lam_last y = 1 ∧
        deriv (galeMaster a b lam lam_last) y ≠ 0} := rfl

@[simp, grind =]
lemma mem_galeNondegenerateSet_iff {a b lam : Fin n → ℝ} {lam_last y : ℝ} :
    y ∈ galeNondegenerateSet a b lam lam_last ↔
      y ∈ posChamber a b ∧
        galeMaster a b lam lam_last y = 1 ∧
        deriv (galeMaster a b lam lam_last) y ≠ 0 := Iff.rfl

/-- Inverse Gale map reconstructing $z(y) = \exp(V^{-1}(\log(a_i + b_i y))_i) \in \mathbb{R}_{>0}^n$
from $y \in \Delta^+(a, b)$. -/
noncomputable def galeSolInv (v : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) (y : ℝ) : Fin n → ℝ :=
  expVec ((Matrix.of v)⁻¹ *ᵥ fun i ↦ Real.log (a i + b i * y))

lemma galeSolInv_def (v : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) :
    galeSolInv v a b = fun y ↦ expVec ((Matrix.of v)⁻¹ *ᵥ fun i ↦ Real.log (a i + b i * y)) := rfl

@[simp, grind =]
lemma galeSolInv_apply (v : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) (y : ℝ) :
    galeSolInv v a b y = expVec ((Matrix.of v)⁻¹ *ᵥ fun i ↦ Real.log (a i + b i * y)) := rfl

/-- The output of `galeSolInv` always lies in the positive orthant. -/
theorem isPositiveVec_galeSolInv (v : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) (y : ℝ) :
    IsPositiveVec (galeSolInv v a b y) :=
  isPositiveVec_expVec _

/-- For invertible $V = \mathrm{Matrix.of}\, v$ and $y \in \Delta^+(a, b)$,
$(z(y))^{v_i} = a_i + b_i y$ for every $i$. -/
theorem realMonomial_galeSolInv {v : Fin n → Fin n → ℝ} (hv : LinearIndependent ℝ v)
    (a b : Fin n → ℝ) {y : ℝ} (hy : y ∈ posChamber a b) (i : Fin n) :
    realMonomial (v i) (galeSolInv v a b y) = a i + b i * y := by
  have hu : IsUnit (Matrix.of v).det := isUnit_det_of_linearIndependent hv
  rw [galeSolInv_apply, realMonomial_expVec]
  have hmul : (Matrix.of v *ᵥ ((Matrix.of v)⁻¹ *ᵥ fun k ↦ Real.log (a k + b k * y))) i =
      Real.log (a i + b i * y) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hsum : ∑ j : Fin n, v i j * ((Matrix.of v)⁻¹ *ᵥ fun k ↦ Real.log (a k + b k * y)) j =
      Real.log (a i + b i * y) := by
    simpa [Matrix.mulVec, dotProduct] using hmul
  rw [hsum, Real.exp_log (hy.2 i)]

/-- On `{y ∈ posChamber a b | galeMaster a b lam lam_last y = 1}`, evaluating the distinguished
monomial $z^{v_{\mathrm{last}}}$ on `galeSolInv v a b y` recovers $y$. -/
theorem realMonomial_vlast_galeSolInv {v : Fin n → Fin n → ℝ} (hv : LinearIndependent ℝ v)
    {v_last : Fin n → ℝ} {a b lam : Fin n → ℝ} {lam_last : ℝ} (hlam_last : lam_last ≠ 0)
    (hrel : ∑ i : Fin n, lam i • v i + lam_last • v_last = 0)
    {y : ℝ} (hy : y ∈ posChamber a b) (hmaster : galeMaster a b lam lam_last y = 1) :
    realMonomial v_last (galeSolInv v a b y) = y := by
  have hpos_z : IsPositiveVec (galeSolInv v a b y) := isPositiveVec_galeSolInv v a b y
  have hlog : Real.log (realMonomial v_last (galeSolInv v a b y)) = Real.log y := by
    have hlog_m : lam_last * Real.log y + ∑ i : Fin n, lam i * Real.log (a i + b i * y) = 0 := by
      rw [← log_galeMaster a b lam lam_last hy, hmaster, Real.log_one]
    have hrel_log : ∑ i : Fin n, lam i * Real.log (realMonomial (v i) (galeSolInv v a b y)) +
        lam_last * Real.log (realMonomial v_last (galeSolInv v a b y)) = 0 := by
      simp_rw [log_realMonomial _ hpos_z, Finset.mul_sum]
      calc ∑ i : Fin n, ∑ j : Fin n, lam i * (v i j * Real.log (galeSolInv v a b y j)) +
              ∑ j : Fin n, lam_last * (v_last j * Real.log (galeSolInv v a b y j))
          = ∑ j : Fin n, (∑ i : Fin n, lam i * v i j + lam_last * v_last j) *
              Real.log (galeSolInv v a b y j) := by
            rw [Finset.sum_comm, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [add_mul, Finset.sum_mul]
            refine congrArg₂ (· + ·)
              (Finset.sum_congr rfl fun i _ ↦ by ring) (by ring)
        _ = 0 := Finset.sum_eq_zero fun j _ ↦ by
            have hj := congr_fun hrel j
            simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Pi.zero_apply] at hj
            rw [hj, zero_mul]
    simp_rw [realMonomial_galeSolInv hv a b hy] at hrel_log
    have hmul : lam_last * Real.log (realMonomial v_last (galeSolInv v a b y)) =
        lam_last * Real.log y := by linarith
    exact mul_left_cancel₀ hlam_last hmul
  exact Real.log_injOn_pos (realMonomial_pos v_last hpos_z) hy.1 hlog

/-- Applying `galeSolInv` to $y = z^{v_{\mathrm{last}}}$ recovers any positive solution $z$ of the
diagonal system. -/
theorem galeSolInv_realMonomial_vlast {v : Fin n → Fin n → ℝ} (hv : LinearIndependent ℝ v)
    {v_last : Fin n → ℝ} {a b : Fin n → ℝ} {z : Fin n → ℝ} (hz : IsPositiveVec z)
    (hsol : ∀ i : Fin n, realMonomial (v i) z = a i + b i * realMonomial v_last z) :
    galeSolInv v a b (realMonomial v_last z) = z := by
  have hu : IsUnit (Matrix.of v).det := isUnit_det_of_linearIndependent hv
  rw [galeSolInv_apply]
  have hvec : (fun i ↦ Real.log (a i + b i * realMonomial v_last z)) =
      Matrix.of v *ᵥ logVec z := by
    ext i
    rw [← hsol i, log_realMonomial (v i) hz]
    rfl
  rw [hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, expVec_logVec hz]

/-- Bihan--Sottile Gale duality bijection between all positive solutions of the diagonal system and
$\{y \in \Delta^+(a, b) \mid \Phi(y) = 1\}$. -/
noncomputable def galeSolEquiv {v : Fin n → Fin n → ℝ} (hv : LinearIndependent ℝ v)
    {v_last : Fin n → ℝ} {a b lam : Fin n → ℝ} {lam_last : ℝ} (hlam_last : lam_last ≠ 0)
    (hrel : ∑ i : Fin n, lam i • v i + lam_last • v_last = 0) :
    {z : Fin n → ℝ //
      IsPositiveVec z ∧ evalSystem (diagCoeff a b) (diagExponents v v_last) z = 0} ≃
    {y : ℝ // y ∈ posChamber a b ∧ galeMaster a b lam lam_last y = 1} where
  toFun z := ⟨realMonomial v_last z.1,
    ⟨realMonomial_pos v_last z.2.1, fun i ↦ by
      rw [← (evalSystem_diag_eq_zero_iff a b v v_last z.1).mp z.2.2 i]
      exact realMonomial_pos (v i) z.2.1⟩,
    galeMaster_realMonomial_eq_one_of_diag hrel z.2.1
      ((evalSystem_diag_eq_zero_iff a b v v_last z.1).mp z.2.2)⟩
  invFun y := ⟨galeSolInv v a b y.1, isPositiveVec_galeSolInv v a b y.1,
    (evalSystem_diag_eq_zero_iff a b v v_last _).mpr fun i ↦ by
      rw [realMonomial_galeSolInv hv a b y.2.1 i,
        realMonomial_vlast_galeSolInv hv hlam_last hrel y.2.1 y.2.2]⟩
  left_inv z := Subtype.ext <|
    galeSolInv_realMonomial_vlast hv z.2.1 ((evalSystem_diag_eq_zero_iff a b v v_last z.1).mp z.2.2)
  right_inv y := Subtype.ext <| realMonomial_vlast_galeSolInv hv hlam_last hrel y.2.1 y.2.2

lemma coe_galeSolEquiv_apply {v : Fin n → Fin n → ℝ} (hv : LinearIndependent ℝ v)
    {v_last : Fin n → ℝ} {a b lam : Fin n → ℝ} {lam_last : ℝ} (hlam_last : lam_last ≠ 0)
    (hrel : ∑ i : Fin n, lam i • v i + lam_last • v_last = 0)
    (z : {z : Fin n → ℝ //
      IsPositiveVec z ∧ evalSystem (diagCoeff a b) (diagExponents v v_last) z = 0}) :
    (galeSolEquiv hv hlam_last hrel z : ℝ) = realMonomial v_last z.1 := rfl

lemma coe_galeSolEquiv_symm_apply {v : Fin n → Fin n → ℝ} (hv : LinearIndependent ℝ v)
    {v_last : Fin n → ℝ} {a b lam : Fin n → ℝ} {lam_last : ℝ} (hlam_last : lam_last ≠ 0)
    (hrel : ∑ i : Fin n, lam i • v i + lam_last • v_last = 0)
    (y : {y : ℝ // y ∈ posChamber a b ∧ galeMaster a b lam lam_last y = 1}) :
    ((galeSolEquiv hv hlam_last hrel).symm y : Fin n → ℝ) = galeSolInv v a b y.1 := rfl

/-- Bihan--Sottile Gale duality bijection between non-degenerate positive solutions of the diagonal
system and `galeNondegenerateSet a b lam lam_last`. -/
noncomputable def galeNondegenerateSolEquiv {v : Fin n → Fin n → ℝ} (hv : LinearIndependent ℝ v)
    {v_last : Fin n → ℝ} {a b lam : Fin n → ℝ} {lam_last : ℝ} (hlam_last : lam_last ≠ 0)
    (hrel : ∑ i : Fin n, lam i • v i + lam_last • v_last = 0) :
    {z : Fin n → ℝ // IsNondegeneratePosSol (diagCoeff a b) (diagExponents v v_last) z} ≃
    {y : ℝ // y ∈ galeNondegenerateSet a b lam lam_last} where
  toFun z := by
    have hz := isNondegeneratePosSol_iff_logJacobianMatrix.mp z.2
    have hsol := (evalSystem_diag_eq_zero_iff a b v v_last z.1).mp hz.2.1
    have hy_ch : realMonomial v_last z.1 ∈ posChamber a b :=
      ⟨realMonomial_pos v_last hz.1, fun i ↦ by rw [← hsol i]; exact realMonomial_pos (v i) hz.1⟩
    have hy_one := galeMaster_realMonomial_eq_one_of_diag hrel hz.1 hsol
    have hdet := det_logJacobianMatrix_diag_eq_eval_galeDerivPoly hlam_last hrel hz.1 hsol
    have hP_ne : (galeDerivPoly a b lam lam_last).eval (realMonomial v_last z.1) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hdet
      exact hz.2.2 hdet
    exact ⟨realMonomial v_last z.1, hy_ch, hy_one,
      mt (deriv_galeMaster_eq_zero_iff a b lam lam_last hy_ch).mp hP_ne⟩
  invFun y := by
    have hy := mem_galeNondegenerateSet_iff.mp y.2
    have hz_pos : IsPositiveVec (galeSolInv v a b y.1) := isPositiveVec_galeSolInv v a b y.1
    have hvlast_eq : realMonomial v_last (galeSolInv v a b y.1) = y.1 :=
      realMonomial_vlast_galeSolInv hv hlam_last hrel hy.1 hy.2.1
    have hsol : ∀ i : Fin n, realMonomial (v i) (galeSolInv v a b y.1) =
        a i + b i * realMonomial v_last (galeSolInv v a b y.1) := fun i ↦ by
      rw [hvlast_eq, realMonomial_galeSolInv hv a b hy.1 i]
    have hP_ne : (galeDerivPoly a b lam lam_last).eval y.1 ≠ 0 :=
      mt (deriv_galeMaster_eq_zero_iff a b lam lam_last hy.1).mpr hy.2.2
    have hdet_ne :
        (logJacobianMatrix (diagCoeff a b) (diagExponents v v_last)
          (logVec (galeSolInv v a b y.1))).det ≠ 0 := by
      rw [det_logJacobianMatrix_diag_eq_eval_galeDerivPoly hlam_last hrel hz_pos hsol, hvlast_eq]
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero hlam_last)
        (isUnit_iff_ne_zero.mp (isUnit_det_of_linearIndependent hv))) hP_ne
    exact ⟨galeSolInv v a b y.1,
      isNondegeneratePosSol_iff_logJacobianMatrix.mpr
        ⟨hz_pos, (evalSystem_diag_eq_zero_iff a b v v_last _).mpr hsol, hdet_ne⟩⟩
  left_inv z := Subtype.ext <|
    galeSolInv_realMonomial_vlast hv (isNondegeneratePosSol_iff.mp z.2).1
      ((evalSystem_diag_eq_zero_iff a b v v_last z.1).mp (isNondegeneratePosSol_iff.mp z.2).2.1)
  right_inv y := Subtype.ext <|
    realMonomial_vlast_galeSolInv hv hlam_last hrel
      (mem_galeNondegenerateSet_iff.mp y.2).1 (mem_galeNondegenerateSet_iff.mp y.2).2.1

@[simp]
lemma coe_galeNondegenerateSolEquiv_apply {v : Fin n → Fin n → ℝ} (hv : LinearIndependent ℝ v)
    {v_last : Fin n → ℝ} {a b lam : Fin n → ℝ} {lam_last : ℝ} (hlam_last : lam_last ≠ 0)
    (hrel : ∑ i : Fin n, lam i • v i + lam_last • v_last = 0)
    (z : {z : Fin n → ℝ // IsNondegeneratePosSol (diagCoeff a b) (diagExponents v v_last) z}) :
    (galeNondegenerateSolEquiv hv hlam_last hrel z : ℝ) = realMonomial v_last z.1 := rfl

@[simp]
lemma coe_galeNondegenerateSolEquiv_symm_apply {v : Fin n → Fin n → ℝ}
    (hv : LinearIndependent ℝ v) {v_last : Fin n → ℝ} {a b lam : Fin n → ℝ} {lam_last : ℝ}
    (hlam_last : lam_last ≠ 0) (hrel : ∑ i : Fin n, lam i • v i + lam_last • v_last = 0)
    (y : {y : ℝ // y ∈ galeNondegenerateSet a b lam lam_last}) :
    ((galeNondegenerateSolEquiv hv hlam_last hrel).symm y : Fin n → ℝ) =
      galeSolInv v a b y.1 := rfl

end GaleDuality

/-! ### Rolle Bounds, Bihan's Sharp Bound, and Circuit Necessity -/

section RolleAndBihanBound

variable {n : ℕ}

private lemma galeDerivPoly_ne_zero_of_nonempty {a b lam : Fin n → ℝ} {lam_last : ℝ}
    {y : ℝ} (hy : y ∈ galeNondegenerateSet a b lam lam_last) :
    galeDerivPoly a b lam lam_last ≠ 0 := by
  intro h0
  exact (mem_galeNondegenerateSet_iff.mp hy).2.2 <|
    (deriv_galeMaster_eq_zero_iff a b lam lam_last (mem_galeNondegenerateSet_iff.mp hy).1).mpr <| by
      rw [h0, Polynomial.eval_zero]

private lemma exists_interleaved_crit_of_strictMono {a b lam : Fin n → ℝ} {lam_last : ℝ}
    {m : ℕ} {y : Fin (m + 1) → ℝ} (hmono : StrictMono y)
    (hmem : ∀ k : Fin (m + 1), y k ∈ galeNondegenerateSet a b lam lam_last) :
    ∃ c : Fin m → ℝ,
      StrictMono c ∧
      (∀ k : Fin m, y k.castSucc < c k ∧ c k < y k.succ) ∧
      (∀ k : Fin m, c k ∈ posChamber a b) ∧
      (∀ k : Fin m, (galeDerivPoly a b lam lam_last).IsRoot (c k) ∧
        deriv (galeMaster a b lam lam_last) (c k) = 0) := by
  have hex : ∀ k : Fin m, ∃ c : ℝ,
      y k.castSucc < c ∧ c < y k.succ ∧
      c ∈ posChamber a b ∧
      (galeDerivPoly a b lam lam_last).IsRoot c ∧
      deriv (galeMaster a b lam lam_last) c = 0 := fun k ↦ by
    have hlt : y k.castSucc < y k.succ := hmono Fin.castSucc_lt_succ
    have hsub : Set.Icc (y k.castSucc) (y k.succ) ⊆ posChamber a b :=
      (convex_posChamber a b).ordConnected.out
        (mem_galeNondegenerateSet_iff.mp (hmem k.castSucc)).1
        (mem_galeNondegenerateSet_iff.mp (hmem k.succ)).1
    have hcont : ContinuousOn (galeMaster a b lam lam_last) (Set.Icc (y k.castSucc) (y k.succ)) :=
      fun t ht ↦ (hasDerivAt_galeMaster a b lam lam_last (hsub ht)).continuousAt.continuousWithinAt
    have heq : galeMaster a b lam lam_last (y k.castSucc) =
        galeMaster a b lam lam_last (y k.succ) := by
      rw [(mem_galeNondegenerateSet_iff.mp (hmem k.castSucc)).2.1,
        (mem_galeNondegenerateSet_iff.mp (hmem k.succ)).2.1]
    obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero hlt hcont heq
    have hc_ch : c ∈ posChamber a b := hsub (Set.Ioo_subset_Icc_self hc_mem)
    exact ⟨c, hc_mem.1, hc_mem.2, hc_ch,
      (deriv_galeMaster_eq_zero_iff a b lam lam_last hc_ch).mp hc_deriv, hc_deriv⟩
  choose c hc1 hc2 hc_ch hc_root hc_deriv using hex
  have hc_mono : StrictMono c := fun i j hij ↦ by
    have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
    exact (hc2 i).trans ((hmono.monotone hle).trans_lt (hc1 j))
  exact ⟨c, hc_mono, fun k ↦ ⟨hc1 k, hc2 k⟩, hc_ch, fun k ↦ ⟨hc_root k, hc_deriv k⟩⟩

private lemma card_finset_subset_galeNondegenerateSet_le {a b lam : Fin n → ℝ} {lam_last : ℝ}
    (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ galeNondegenerateSet a b lam lam_last) :
    S.card ≤ (galeDerivPoly a b lam lam_last).natDegree + 1 := by
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · omega
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    let e := S.orderEmbOfFin hm
    have hmem : ∀ k : Fin (m + 1), e k ∈ galeNondegenerateSet a b lam lam_last := fun k ↦
      hS (Finset.orderEmbOfFin_mem S hm k)
    have hP_ne : galeDerivPoly a b lam lam_last ≠ 0 :=
      galeDerivPoly_ne_zero_of_nonempty (hmem 0)
    obtain ⟨c, hc_mono, _, _, hc_root⟩ := exists_interleaved_crit_of_strictMono e.strictMono hmem
    have hsub : (Finset.univ.image c).val ⊆ (galeDerivPoly a b lam lam_last).roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      rcases hx with ⟨k, _, rfl⟩
      exact (Polynomial.mem_roots hP_ne).mpr (hc_root k).1
    have hle_mset : (Finset.univ.image c).val ≤ (galeDerivPoly a b lam lam_last).roots :=
      (Multiset.le_iff_subset (Finset.univ.image c).nodup).mpr hsub
    have hcard_le : m ≤ (galeDerivPoly a b lam lam_last).natDegree := by
      calc m = (Finset.univ.image c).card := by
              rw [Finset.card_image_of_injective _ hc_mono.injective, Finset.card_fin]
        _ = (Finset.univ.image c).val.card := rfl
        _ ≤ (galeDerivPoly a b lam lam_last).roots.card := Multiset.card_le_card hle_mset
        _ ≤ (galeDerivPoly a b lam lam_last).natDegree := Polynomial.card_roots' _
    omega

/-- The non-degenerate Gale solution set `galeNondegenerateSet a b lam lam_last` is finite. -/
theorem finite_galeNondegenerateSet (a b lam : Fin n → ℝ) (lam_last : ℝ) :
    (galeNondegenerateSet a b lam lam_last).Finite := by
  by_contra hinf
  obtain ⟨S, hS_sub, hS_card⟩ :=
    Set.Infinite.exists_subset_card_eq hinf ((galeDerivPoly a b lam lam_last).natDegree + 2)
  have hle := card_finset_subset_galeNondegenerateSet_le S hS_sub
  omega

/-- Rolle's theorem bound: `galeNondegenerateSet a b lam lam_last` has cardinality at most
$n + 1$. -/
theorem ncard_galeNondegenerateSet_le (a b lam : Fin n → ℝ) (lam_last : ℝ) :
    (galeNondegenerateSet a b lam lam_last).ncard ≤ n + 1 := by
  have hfin := finite_galeNondegenerateSet a b lam lam_last
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hle := card_finset_subset_galeNondegenerateSet_le (a := a) (b := b) (lam := lam)
    (lam_last := lam_last) hfin.toFinset (by simp)
  exact hle.trans (Nat.add_le_add_right (natDegree_galeDerivPoly_le a b lam lam_last) 1)

/-- If $1 \le n$ and some $\lambda_i = 0$ or $b_i = 0$, then `galeNondegenerateSet` has at most $n$
elements. -/
theorem ncard_galeNondegenerateSet_le_of_exists_zero (hn : 1 ≤ n)
    {a b lam : Fin n → ℝ} {lam_last : ℝ} (hzero : ∃ i : Fin n, lam i = 0 ∨ b i = 0) :
    (galeNondegenerateSet a b lam lam_last).ncard ≤ n := by
  obtain ⟨i₀, hi₀⟩ := hzero
  have hfin := finite_galeNondegenerateSet a b lam lam_last
  rw [Set.ncard_eq_toFinset_card _ hfin]
  let S := hfin.toFinset
  have hS_sub : (S : Set ℝ) ⊆ galeNondegenerateSet a b lam lam_last := by simp [S]
  have hcase_b : b i₀ = 0 → S.card ≤ n := fun hb0 ↦ by
    have hdeg_le := natDegree_galeDerivPoly_le_sub_one_of_b_eq_zero hn (a := a) (lam := lam)
      lam_last hb0
    have hle := card_finset_subset_galeNondegenerateSet_le S hS_sub
    omega
  rcases hi₀ with hlam0 | hb0
  · by_cases hb0' : b i₀ = 0
    · exact hcase_b hb0'
    · rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · change S.card ≤ n; omega
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        let e := S.orderEmbOfFin hm
        have hmem : ∀ k : Fin (m + 1), e k ∈ galeNondegenerateSet a b lam lam_last := fun k ↦
          hS_sub (Finset.orderEmbOfFin_mem S hm k)
        have hP_ne : galeDerivPoly a b lam lam_last ≠ 0 :=
          galeDerivPoly_ne_zero_of_nonempty (hmem 0)
        obtain ⟨c, hc_mono, _, hc_ch, hc_root⟩ :=
          exists_interleaved_crit_of_strictMono e.strictMono hmem
        let r₀ : ℝ := -(a i₀) / b i₀
        have hr₀_not_ch : r₀ ∉ posChamber a b := fun hr ↦ by
          have hpos := (mem_posChamber_iff.mp hr).2 i₀
          have h0 : a i₀ + b i₀ * r₀ = 0 := by dsimp only [r₀]; field_simp [hb0']; ring
          linarith
        have hr₀_root : (galeDerivPoly a b lam lam_last).IsRoot r₀ := by
          rw [Polynomial.IsRoot, eval_galeDerivPoly]
          have hlin0 : a i₀ + b i₀ * r₀ = 0 := by dsimp only [r₀]; field_simp [hb0']; ring
          have hprod0 : ∏ j : Fin n, (a j + b j * r₀) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) hlin0
          have hsum0 : ∑ i : Fin n, lam i * b i *
              ∏ j ∈ Finset.univ.erase i, (a j + b j * r₀) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              by_cases hii : i = i₀
              · subst hii; simp [hlam0]
              · have hmem_er : i₀ ∈ Finset.univ.erase i :=
                  Finset.mem_erase.mpr ⟨Ne.symm hii, Finset.mem_univ i₀⟩
                rw [Finset.prod_eq_zero hmem_er hlin0, mul_zero]
          rw [hprod0, hsum0, mul_zero, mul_zero, add_zero]
        have hr₀_not_img : r₀ ∉ Finset.univ.image c := fun hmem_img ↦ by
          rcases Finset.mem_image.mp hmem_img with ⟨k, _, hk⟩
          exact hr₀_not_ch (hk ▸ hc_ch k)
        let R : Finset ℝ := insert r₀ (Finset.univ.image c)
        have hsub : R.val ⊆ (galeDerivPoly a b lam lam_last).roots := by
          intro x hx
          rw [Finset.mem_val, Finset.mem_insert] at hx
          rcases hx with rfl | hx_img
          · exact (Polynomial.mem_roots hP_ne).mpr hr₀_root
          · rcases Finset.mem_image.mp hx_img with ⟨k, _, rfl⟩
            exact (Polynomial.mem_roots hP_ne).mpr (hc_root k).1
        have hle_mset : R.val ≤ (galeDerivPoly a b lam lam_last).roots :=
          (Multiset.le_iff_subset R.nodup).mpr hsub
        have hcard_R : R.card = m + 1 := by
          rw [Finset.card_insert_of_notMem hr₀_not_img,
            Finset.card_image_of_injective _ hc_mono.injective, Finset.card_fin]
        have hcard_le : m + 1 ≤ n := by
          calc m + 1 = R.val.card := hcard_R.symm
            _ ≤ (galeDerivPoly a b lam lam_last).roots.card := Multiset.card_le_card hle_mset
            _ ≤ (galeDerivPoly a b lam lam_last).natDegree := Polynomial.card_roots' _
            _ ≤ n := natDegree_galeDerivPoly_le a b lam lam_last
        change S.card ≤ n; omega
  · exact hcase_b hb0

/-- If $1 \le n$ and $\lambda_{\mathrm{last}} + \sum_i \lambda_i = 0$, then `galeNondegenerateSet`
has at most $n$ elements. -/
theorem ncard_galeNondegenerateSet_le_of_sum_eq_zero (hn : 1 ≤ n)
    {a b lam : Fin n → ℝ} {lam_last : ℝ} (hsum : lam_last + ∑ i : Fin n, lam i = 0) :
    (galeNondegenerateSet a b lam lam_last).ncard ≤ n := by
  have hfin := finite_galeNondegenerateSet a b lam lam_last
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hle := card_finset_subset_galeNondegenerateSet_le (a := a) (b := b) (lam := lam)
    (lam_last := lam_last) hfin.toFinset (by simp)
  have hdeg_le := natDegree_galeDerivPoly_le a b lam lam_last
  have hcoeff0 : (galeDerivPoly a b lam lam_last).coeff n = 0 := by
    rw [coeff_galeDerivPoly_top, hsum, zero_mul]
  have hdeg_lt : (galeDerivPoly a b lam lam_last).natDegree < n := by
    rcases lt_or_eq_of_le hdeg_le with hlt | heq
    · exact hlt
    · exfalso
      by_cases hP0 : galeDerivPoly a b lam lam_last = 0
      · rw [hP0, Polynomial.natDegree_zero] at heq; omega
      · have hlc : (galeDerivPoly a b lam lam_last).leadingCoeff ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr hP0
        rw [Polynomial.leadingCoeff, heq] at hlc
        exact hlc hcoeff0
  omega

/-- If `galeNondegenerateSet a b lam lam_last` attains $n + 1$ elements, then `galeDerivPoly` is
nonzero. -/
theorem galeDerivPoly_ne_zero_of_ncard_eq {a b lam : Fin n → ℝ} {lam_last : ℝ}
    (hcard : (galeNondegenerateSet a b lam lam_last).ncard = n + 1) :
    galeDerivPoly a b lam lam_last ≠ 0 := by
  obtain ⟨y, hy⟩ : (galeNondegenerateSet a b lam lam_last).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  exact galeDerivPoly_ne_zero_of_nonempty hy

/-- If `galeNondegenerateSet a b lam lam_last` attains $n + 1$ elements, then `galeDerivPoly` has
exact degree $n$. -/
theorem natDegree_galeDerivPoly_eq_of_ncard_eq {a b lam : Fin n → ℝ} {lam_last : ℝ}
    (hcard : (galeNondegenerateSet a b lam lam_last).ncard = n + 1) :
    (galeDerivPoly a b lam lam_last).natDegree = n := by
  have hfin := finite_galeNondegenerateSet a b lam lam_last
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  have hle := card_finset_subset_galeNondegenerateSet_le (a := a) (b := b) (lam := lam)
    (lam_last := lam_last) hfin.toFinset (by simp)
  have hdeg_le := natDegree_galeDerivPoly_le a b lam lam_last
  omega

/-- If `galeNondegenerateSet a b lam lam_last` attains $n + 1$ elements, then its ordered elements
$y_0 < \dots < y_n$ strictly interleave $n$ roots $c_0 < \dots < c_{n-1}$ of `galeDerivPoly`
inside `posChamber a b`. -/
theorem exists_interleaved_roots_galeDerivPoly_of_ncard_eq {a b lam : Fin n → ℝ} {lam_last : ℝ}
    (hcard : (galeNondegenerateSet a b lam lam_last).ncard = n + 1) :
    ∃ (y_sol : Fin (n + 1) → ℝ) (c_crit : Fin n → ℝ),
      StrictMono y_sol ∧
      Set.range y_sol = galeNondegenerateSet a b lam lam_last ∧
      StrictMono c_crit ∧
      (∀ k : Fin n, y_sol k.castSucc < c_crit k ∧ c_crit k < y_sol k.succ) ∧
      (∀ k : Fin n, c_crit k ∈ posChamber a b) ∧
      (∀ k : Fin n, (galeDerivPoly a b lam lam_last).IsRoot (c_crit k) ∧
        deriv (galeMaster a b lam lam_last) (c_crit k) = 0) := by
  have hfin := finite_galeNondegenerateSet a b lam lam_last
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  let e := hfin.toFinset.orderEmbOfFin hcard
  have hrange : Set.range e = galeNondegenerateSet a b lam lam_last := by
    ext x
    simp [e, Finset.range_orderEmbOfFin]
  have hmem : ∀ k : Fin (n + 1), e k ∈ galeNondegenerateSet a b lam lam_last := fun k ↦
    hrange ▸ Set.mem_range_self k
  obtain ⟨c_crit, hc_mono, hinter, hc_ch, hc_root⟩ :=
    exists_interleaved_crit_of_strictMono e.strictMono hmem
  exact ⟨e, c_crit, e.strictMono, hrange, hc_mono, hinter, hc_ch, hc_root⟩

private lemma affineSpan_eq_top_of_isNondegeneratePosSol {ι : Type*} [Fintype ι] [Nonempty ι]
    {c : Fin n → ι → ℝ} {w : ι → Fin n → ℝ} {z₀ : Fin n → ℝ}
    (hz₀ : IsNondegeneratePosSol c w z₀) :
    affineSpan ℝ (Set.range w) = ⊤ := by
  obtain ⟨q⟩ := ‹Nonempty ι›
  have hshift : IsNondegeneratePosSol c (fun k ↦ w k + -w q) z₀ :=
    (isNondegeneratePosSol_add_const_iff c w (-w q) z₀).mpr hz₀
  have hlog := (isNondegeneratePosSol_iff_logJacobianMatrix.mp hshift).2.2
  have hlin : Submodule.span ℝ (Set.range fun k : ι ↦ w k - w q) = ⊤ := by
    have hrows_li : LinearIndependent ℝ
        (logJacobianMatrix c (fun k ↦ w k + -w q) (logVec z₀)) := by
      have hdet : IsUnit (logJacobianMatrix c (fun k ↦ w k + -w q) (logVec z₀)).det :=
        isUnit_iff_ne_zero.mpr hlog
      rw [← Matrix.det_transpose] at hdet
      have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)
      exact Matrix.mulVec_injective_iff.mp hinj
    have hrows_span : Submodule.span ℝ
        (Set.range (logJacobianMatrix c (fun k ↦ w k + -w q) (logVec z₀))) = ⊤ := by
      have hfin := finrank_span_eq_card hrows_li
      rw [Fintype.card_fin] at hfin
      exact Submodule.eq_top_of_finrank_eq (by simpa using hfin)
    refine top_unique ?_
    rw [← hrows_span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hrow_eq : logJacobianMatrix c (fun k ↦ w k + -w q) (logVec z₀) i =
        ∑ k : ι, (c i k * realMonomial (w k + -w q) (expVec (logVec z₀))) • (w k - w q) := by
      ext j
      simp only [logJacobianMatrix_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrow_eq]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hdir : (affineSpan ℝ (Set.range w)).direction = ⊤ := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_range_self q)]
    refine top_unique ?_
    rw [← hlin, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨w k, Set.mem_range_self k, rfl⟩
  exact (AffineSubspace.direction_eq_top_iff_of_nonempty
    ((affineSpan_nonempty ℝ (s := Set.range w)).mpr (Set.range_nonempty w))).mp hdir

private lemma exists_gale_equiv_of_nonempty_isNondegeneratePosSol
    {c : Fin n → Fin (n + 2) → ℝ} {w : Fin (n + 2) → Fin n → ℝ}
    {z₀ : Fin n → ℝ} (hz₀ : IsNondegeneratePosSol c w z₀)
    {μ : Fin (n + 2) → ℝ} (hμ_dep : IsAffineDependency w μ) {p : Fin (n + 2)} (hp : μ p ≠ 0) :
    ∃ (σ : Fin (n + 2) ≃ Fin (n + 2)) (a b : Fin n → ℝ),
      σ (Fin.castSucc (Fin.last n)) = p ∧
      Nonempty (({z : Fin n → ℝ | IsNondegeneratePosSol c w z} : Set (Fin n → ℝ)) ≃
        (galeNondegenerateSet a b
          (fun i : Fin n ↦ μ (σ i.castSucc.castSucc)) (μ p) : Set ℝ)) := by
  have hspan : affineSpan ℝ (Set.range w) = ⊤ := affineSpan_eq_top_of_isNondegeneratePosSol hz₀
  have hind := affineIndependent_compl_of_affineSpan_eq_top hspan hμ_dep hp
  have hcol := compl_col_span_eq_top_of_pos_sol hz₀.rank_eq (isNondegeneratePosSol_iff.mp hz₀).1
    (isNondegeneratePosSol_iff.mp hz₀).2.1 p
  obtain ⟨_, σ, a, b, hσ_p, _, hv_li, _, hnondeg_iff⟩ :=
    gaussian_elimination_of_compl_span_eq_top p hind hcol
  let lam : Fin n → ℝ := fun i ↦ μ (σ i.castSucc.castSucc)
  let v : Fin n → Fin n → ℝ := fun i ↦ w (σ i.castSucc.castSucc) - w (σ (Fin.last (n + 1)))
  let v_last : Fin n → ℝ := w (σ (Fin.castSucc (Fin.last n))) - w (σ (Fin.last (n + 1)))
  have hrel : ∑ i : Fin n, lam i • v i + μ p • v_last = 0 := by
    have hsum_all : ∑ k : Fin (n + 2), μ (σ k) • (w (σ k) - w (σ (Fin.last (n + 1)))) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [σ.sum_comp (fun k ↦ μ k • w k), σ.sum_comp μ, hμ_dep.1, hμ_dep.2, zero_smul, sub_zero]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum_all
    simpa [lam, v, v_last, hσ_p] using hsum_all
  let e₁ : ({z : Fin n → ℝ | IsNondegeneratePosSol c w z} : Set (Fin n → ℝ)) ≃
      {z : Fin n → ℝ // IsNondegeneratePosSol (diagCoeff a b) (diagExponents v v_last) z} :=
    Equiv.subtypeEquivRight hnondeg_iff
  let e₂ := galeNondegenerateSolEquiv (a := a) (b := b) hv_li hp hrel
  exact ⟨σ, a, b, hσ_p, ⟨e₁.trans e₂⟩⟩

/-- For any $(n + 2)$-nomial system $(c, w)$ in $n$ variables, the set of non-degenerate positive
solutions in $\mathbb{R}_{>0}^n$ is finite. -/
theorem finite_setOf_isNondegeneratePosSol (c : Fin n → Fin (n + 2) → ℝ)
    (w : Fin (n + 2) → Fin n → ℝ) :
    {z : Fin n → ℝ | IsNondegeneratePosSol c w z}.Finite := by
  by_cases hne : {z : Fin n → ℝ | IsNondegeneratePosSol c w z}.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    obtain ⟨μ, hμ_ne, hμ_dep⟩ := exists_ne_zero_isAffineDependency w
    obtain ⟨p, hp⟩ : ∃ p : Fin (n + 2), μ p ≠ 0 := by
      by_contra hall; push Not at hall; exact hμ_ne (funext hall)
    obtain ⟨σ, a, b, _, ⟨e⟩⟩ :=
      exists_gale_equiv_of_nonempty_isNondegeneratePosSol hz₀ hμ_dep hp
    exact finite_of_subtype_equiv e (finite_galeNondegenerateSet a b _ _)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- Bihan's sharp bound: an $(n + 2)$-nomial system $(c, w)$ in $n$ variables has at most $n + 1$
non-degenerate positive solutions in $\mathbb{R}_{>0}^n$. -/
theorem ncard_setOf_isNondegeneratePosSol_le (c : Fin n → Fin (n + 2) → ℝ)
    (w : Fin (n + 2) → Fin n → ℝ) :
    {z : Fin n → ℝ | IsNondegeneratePosSol c w z}.ncard ≤ n + 1 := by
  by_cases hne : {z : Fin n → ℝ | IsNondegeneratePosSol c w z}.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    obtain ⟨μ, hμ_ne, hμ_dep⟩ := exists_ne_zero_isAffineDependency w
    obtain ⟨p, hp⟩ : ∃ p : Fin (n + 2), μ p ≠ 0 := by
      by_contra hall; push Not at hall; exact hμ_ne (funext hall)
    obtain ⟨σ, a, b, _, ⟨e⟩⟩ :=
      exists_gale_equiv_of_nonempty_isNondegeneratePosSol hz₀ hμ_dep hp
    rw [ncard_eq_of_subtype_equiv e]
    exact ncard_galeNondegenerateSet_le a b _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    exact Nat.zero_le _

/-- Circuit necessity: if $1 \le n$ and $(c, w)$ attains Bihan's sharp bound of $n + 1$
non-degenerate positive solutions, then the exponent configuration $w$ is an affine circuit. -/
theorem isAffineCircuit_of_ncard_isNondegeneratePosSol_eq (hn : 1 ≤ n)
    {c : Fin n → Fin (n + 2) → ℝ} {w : Fin (n + 2) → Fin n → ℝ}
    (hcard : {z : Fin n → ℝ | IsNondegeneratePosSol c w z}.ncard = n + 1) :
    IsAffineCircuit w := by
  obtain ⟨z₀, hz₀⟩ : {z : Fin n → ℝ | IsNondegeneratePosSol c w z}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  have hspan : affineSpan ℝ (Set.range w) = ⊤ := affineSpan_eq_top_of_isNondegeneratePosSol hz₀
  obtain ⟨μ, hμ_ne, hμ_dep⟩ := exists_ne_zero_isAffineDependency w
  obtain ⟨p, hp⟩ : ∃ p : Fin (n + 2), μ p ≠ 0 := by
    by_contra hall; push Not at hall; exact hμ_ne (funext hall)
  obtain ⟨σ, a, b, hσ_p, ⟨e⟩⟩ :=
    exists_gale_equiv_of_nonempty_isNondegeneratePosSol hz₀ hμ_dep hp
  have hgale_card :
      (galeNondegenerateSet a b (fun i : Fin n ↦ μ (σ i.castSucc.castSucc)) (μ p)).ncard =
        n + 1 := by
    rw [← ncard_eq_of_subtype_equiv e, hcard]
  have hμ_all_ne : ∀ k : Fin (n + 2), μ k ≠ 0 := fun k ↦ by
    have hk_eq : k = σ (σ.symm k) := (σ.apply_symm_apply k).symm
    rw [hk_eq]
    refine Fin.lastCases ?_ (fun k₁ ↦ Fin.lastCases ?_ (fun i ↦ ?_) k₁) (σ.symm k)
    · intro hlast0
      have hsum0 : μ p + ∑ i : Fin n, μ (σ i.castSucc.castSucc) = 0 := by
        have htot : ∑ m : Fin (n + 2), μ (σ m) = 0 := (σ.sum_comp μ).trans hμ_dep.2
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hσ_p, hlast0, add_zero] at htot
        linarith
      have hle := ncard_galeNondegenerateSet_le_of_sum_eq_zero hn (a := a) (b := b) hsum0
      omega
    · rw [hσ_p]; exact hp
    · intro hi0
      have hle := ncard_galeNondegenerateSet_le_of_exists_zero hn (a := a) (b := b)
        (lam := fun j : Fin n ↦ μ (σ j.castSucc.castSucc)) (lam_last := μ p) ⟨i, Or.inl hi0⟩
      omega
  exact isAffineCircuit_of_affineSpan_eq_top_of_forall_ne_zero hspan hμ_dep hμ_all_ne

end RolleAndBihanBound

end Fewnomial
