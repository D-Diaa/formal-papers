module

public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredStencil
public import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Order Centered Finite-Difference Operators and Conservation Form

This module develops the general theory of arbitrary-order uniform centered finite-difference
operators $\Delta_h^{p, q}$ approximating $p$-th derivatives to order $2q$ via the center row of
the Fornberg differentiation matrix (`PaperLib.NumericalAnalysis.FiniteDifference.Stencil`),
building on `centeredHalfWidth` from
`PaperLib.NumericalAnalysis.FiniteDifference.CenteredStencil` and covering:

1. **Centered uniform stencils and field-polymorphic Fornberg weights**: `centeredDiffStencil`,
   `centeredFieldDiffWeights`, injectivity, parity reflection symmetry
   (`centeredFieldDiffWeights_rev`), zero row sum (`centeredFieldDiffWeights_sum_zero`),
   odd-parity moment cancellation (`centeredFieldDiffWeights_sum_pow_parity`), and exact
   monomial/polynomial moments up to degree $< p + 2q$ for both odd and even $p$.
2. **Function-valued centered difference operator and Taylor asymptotics**: `centeredFunDiffOp`,
   linearity and shift invariance, arbitrary-order polynomial exactness
   (`centeredFunDiffOp_poly_exact`), and the sharp $\mathcal{O}(h^{2q+2})$ Taylor expansion
   (`centeredFunDiffOp_taylor_isBigO`) with explicit leading error coefficient
   `centeredErrorCoeff`.
3. **Conservative flux-difference form for $p = 1$**: `centeredNumFlux`, telescoping flux-difference
   factorization (`centeredDiffStencil_one_eq_flux_diff`, `centeredFunDiffOp_one_eq_flux_diff`),
   and constant-state flux consistency (`centeredNumFlux_const`).
4. **Closed-form low-order formulas and sharpness witnesses**: `centeredFunDiffOp_one_one`,
   `centeredFunDiffOp_two_one`, `centeredNumFlux_one`, `centeredErrorCoeff_one_one`,
   `centeredErrorCoeff_two_one`, `centeredFunDiffOp_one_one_cubic_error`, and
   `centeredFunDiffOp_two_one_quartic_error`.

## Main declarations

* `NumericalAnalysis.centeredHalfWidth_zero`, `NumericalAnalysis.centeredHalfWidth_one`,
  `NumericalAnalysis.centeredHalfWidth_two`, `NumericalAnalysis.centeredDiffStencil`,
  `NumericalAnalysis.centeredDiffStencil_injective`, `NumericalAnalysis.centeredFieldDiffWeights`,
  `NumericalAnalysis.centeredFieldDiffWeights_rev`,
  `NumericalAnalysis.centeredFieldDiffWeights_sum_zero`,
  `NumericalAnalysis.centeredFieldDiffWeights_sum_pow_parity`.
* `NumericalAnalysis.centeredFunDiffOp`, `NumericalAnalysis.centeredFunDiffOp_add`,
  `NumericalAnalysis.centeredFunDiffOp_sub`, `NumericalAnalysis.centeredFunDiffOp_smul`,
  `NumericalAnalysis.centeredFunDiffOp_const`, `NumericalAnalysis.centeredFunDiffOp_shift`,
  `NumericalAnalysis.centeredErrorCoeff`, `NumericalAnalysis.centeredFunDiffOp_poly_exact`,
  `NumericalAnalysis.centeredFunDiffOp_taylor_isBigO`.
* `NumericalAnalysis.centeredNumFlux`, `NumericalAnalysis.centeredDiffStencil_one_eq_flux_diff`,
  `NumericalAnalysis.centeredFunDiffOp_one_eq_flux_diff`, `NumericalAnalysis.centeredNumFlux_const`.
* `NumericalAnalysis.centeredFunDiffOp_one_one`, `NumericalAnalysis.centeredFunDiffOp_two_one`,
  `NumericalAnalysis.centeredErrorCoeff_one_one`, `NumericalAnalysis.centeredErrorCoeff_two_one`,
  `NumericalAnalysis.centeredNumFlux_one`,
  `NumericalAnalysis.centeredFunDiffOp_one_one_cubic_error`,
  `NumericalAnalysis.centeredFunDiffOp_two_one_quartic_error`.
-/

@[expose] public section

open Filter Set
open scoped Asymptotics Matrix Polynomial Topology

namespace NumericalAnalysis

/-! ### 1. Centered Uniform Stencils and Fornberg Weights -/

section StencilAndWeights

@[grind =]
theorem centeredHalfWidth_zero (q : ℕ) : centeredHalfWidth 0 q = q := by
  rw [centeredHalfWidth_def]
  simp

@[grind =]
theorem centeredHalfWidth_one (q : ℕ) : centeredHalfWidth 1 q = q := by
  rw [centeredHalfWidth_def]
  simp

@[grind =]
theorem centeredHalfWidth_two (q : ℕ) : centeredHalfWidth 2 q = q := by
  rw [centeredHalfWidth_def]
  simp

private lemma two_mul_centeredHalfWidth_add_one_ge {p q : ℕ} (hp : 1 ≤ p) :
    p + 2 * q - 1 ≤ 2 * centeredHalfWidth p q + 1 := by
  rw [centeredHalfWidth_def]
  omega

/-- The symmetric `(2 * centeredHalfWidth p q + 1)`-node centered stencil
`{-r, ..., 0, ..., r}` in a ring `K`, where `r = centeredHalfWidth p q`. -/
def centeredDiffStencil (K : Type*) [Ring K] (p q : ℕ) :
    Fin (2 * centeredHalfWidth p q + 1) → K :=
  fun j ↦ (j.1 : K) - (centeredHalfWidth p q : K)

/-- Definitional characterization of `NumericalAnalysis.centeredDiffStencil`. -/
theorem centeredDiffStencil_def (K : Type*) [Ring K] (p q : ℕ) :
    centeredDiffStencil K p q = fun j ↦ (j.1 : K) - (centeredHalfWidth p q : K) :=
  rfl

@[simp, grind =]
theorem centeredDiffStencil_apply (K : Type*) [Ring K] (p q : ℕ)
    (j : Fin (2 * centeredHalfWidth p q + 1)) :
    centeredDiffStencil K p q j = (j.1 : K) - (centeredHalfWidth p q : K) :=
  rfl

/-- The center node of `centeredDiffStencil K p q` equals `0`. -/
@[grind =]
theorem centeredDiffStencil_center (K : Type*) [Ring K] (p q : ℕ) :
    centeredDiffStencil K p q ⟨centeredHalfWidth p q, by omega⟩ = 0 := by
  simp only [centeredDiffStencil_apply, sub_self]

/-- Reflection symmetry of the centered stencil under index reversal `Fin.rev`. -/
theorem centeredDiffStencil_rev (K : Type*) [Ring K] (p q : ℕ)
    (j : Fin (2 * centeredHalfWidth p q + 1)) :
    centeredDiffStencil K p q (Fin.rev j) = -centeredDiffStencil K p q j := by
  simp only [centeredDiffStencil_apply, Fin.val_rev]
  have hle : (j : ℕ) ≤ 2 * centeredHalfWidth p q := Nat.le_of_lt_succ j.isLt
  rw [show 2 * centeredHalfWidth p q + 1 - ((j : ℕ) + 1) = 2 * centeredHalfWidth p q - j by omega,
    Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
  rw [two_mul]
  abel

/-- Injectivity of `centeredDiffStencil K p q` over any characteristic-zero ring `K`. -/
theorem centeredDiffStencil_injective {K : Type*} [Ring K] [CharZero K] (p q : ℕ) :
    Function.Injective (centeredDiffStencil K p q) := by
  intro i j hij
  simp only [centeredDiffStencil_apply, sub_left_inj] at hij
  exact Fin.ext (Nat.cast_injective hij)

/-- The Fornberg finite-difference weights for the centered `(p, q)` stencil, given by the center
row `⟨centeredHalfWidth p q, _⟩` of `fornbergDiffMatrix (centeredDiffStencil K p q) p`. -/
noncomputable def centeredFieldDiffWeights (K : Type*) [Field K] (p q : ℕ) :
    Fin (2 * centeredHalfWidth p q + 1) → K :=
  fun j ↦ fornbergDiffMatrix (centeredDiffStencil K p q) p
    ⟨centeredHalfWidth p q, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (by omega))⟩ j

/-- Definitional characterization of `NumericalAnalysis.centeredFieldDiffWeights`. -/
theorem centeredFieldDiffWeights_def (K : Type*) [Field K] (p q : ℕ) :
    centeredFieldDiffWeights K p q =
      fun j ↦ fornbergDiffMatrix (centeredDiffStencil K p q) p
        ⟨centeredHalfWidth p q, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (by omega))⟩ j :=
  rfl

@[simp, grind =]
theorem centeredFieldDiffWeights_apply (K : Type*) [Field K] (p q : ℕ)
    (j : Fin (2 * centeredHalfWidth p q + 1)) :
    centeredFieldDiffWeights K p q j =
      fornbergDiffMatrix (centeredDiffStencil K p q) p
        ⟨centeredHalfWidth p q, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (by omega))⟩ j :=
  rfl

/-- Parity reflection symmetry of centered difference weights under index reversal:
`centeredFieldDiffWeights K p q (Fin.rev j) = (-1)^p * centeredFieldDiffWeights K p q j`. -/
theorem centeredFieldDiffWeights_rev {K : Type*} [Field K] [CharZero K] (p q : ℕ)
    (j : Fin (2 * centeredHalfWidth p q + 1)) :
    centeredFieldDiffWeights K p q (Fin.rev j) =
      (-1 : K) ^ p * centeredFieldDiffWeights K p q j := by
  let c : Fin (2 * centeredHalfWidth p q + 1) :=
    ⟨centeredHalfWidth p q, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (by omega))⟩
  have hrev_c : Fin.rev c = c := by
    ext
    simp [c]
    omega
  have hcomp : centeredDiffStencil K p q ∘ Fin.revPerm = (-1 : K) • centeredDiffStencil K p q := by
    ext i
    simp only [Function.comp_apply, Fin.revPerm_apply, centeredDiffStencil_rev, Pi.smul_apply,
      smul_eq_mul, neg_one_mul]
  have h1 := fornbergDiffMatrix_comp_equiv (centeredDiffStencil K p q) Fin.revPerm p c j
  rw [Fin.revPerm_apply, Fin.revPerm_apply, hrev_c, hcomp,
    fornbergDiffMatrix_smul (centeredDiffStencil_injective p q) (h := (-1 : K))
      (by norm_num) p] at h1
  simp only [centeredFieldDiffWeights_apply, c, Matrix.smul_apply, smul_eq_mul, inv_neg,
    inv_one] at h1 ⊢
  exact h1.symm

/-- For every `p ≥ 1`, the centered difference weights sum to zero. -/
theorem centeredFieldDiffWeights_sum_zero {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    ∑ j : Fin (2 * centeredHalfWidth p q + 1), centeredFieldDiffWeights K p q j = 0 := by
  simp only [centeredFieldDiffWeights_apply]
  exact fornbergDiffMatrix_row_sum_pos (centeredDiffStencil_injective (K := K) p q)
    (Nat.pos_of_ne_zero (by omega)) ⟨centeredHalfWidth p q, by omega⟩

/-- Parity cancellation of centered monomial moments: whenever `p + m` is odd, the `m`-th moment
of `centeredFieldDiffWeights K p q` vanishes identically. -/
theorem centeredFieldDiffWeights_sum_pow_parity {K : Type*} [Field K] [CharZero K]
    (p q m : ℕ) (hpm : Odd (p + m)) :
    ∑ j : Fin (2 * centeredHalfWidth p q + 1),
      centeredFieldDiffWeights K p q j * centeredDiffStencil K p q j ^ m = 0 := by
  let S : K :=
    ∑ j : Fin (2 * centeredHalfWidth p q + 1),
      centeredFieldDiffWeights K p q j * centeredDiffStencil K p q j ^ m
  have hneg : S = -S := by
    calc
      S = ∑ j : Fin (2 * centeredHalfWidth p q + 1),
            centeredFieldDiffWeights K p q (Fin.rev j) *
              centeredDiffStencil K p q (Fin.rev j) ^ m := by
          dsimp only [S]
          simp_rw [← Fin.revPerm_apply]
          exact (Equiv.sum_comp Fin.revPerm
            (fun j ↦ centeredFieldDiffWeights K p q j * centeredDiffStencil K p q j ^ m)).symm
      _ = ∑ j : Fin (2 * centeredHalfWidth p q + 1),
            ((-1 : K) ^ (p + m)) *
              (centeredFieldDiffWeights K p q j * centeredDiffStencil K p q j ^ m) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [centeredFieldDiffWeights_rev, centeredDiffStencil_rev, neg_eq_neg_one_mul, mul_pow,
            pow_add]
          ring
      _ = (-1 : K) ^ (p + m) * S := by rw [← Finset.mul_sum]
      _ = -S := by rw [Odd.neg_one_pow hpm, neg_one_mul]
  have htwo : (2 : K) * S = 0 := by
    calc
      (2 : K) * S = S + S := two_mul S
      _ = S + -S := by nth_rw 2 [hneg]
      _ = 0 := add_neg_cancel S
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

private theorem iterate_smul_poly {K : Type*} [CommSemiring K] (p : ℕ) (c : K) (q : K[X]) :
    Polynomial.derivative^[p] (c • q) = c • Polynomial.derivative^[p] q := by
  induction p with
  | zero => rfl
  | succ p ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_smul,
        Function.iterate_succ_apply']

private theorem derivative_iterate_X_pow_eval_zero {K : Type*} [CommSemiring K] (p m : ℕ) :
    (Polynomial.derivative^[p] (Polynomial.X ^ m : K[X])).eval 0 =
      if m = p then (p.factorial : K) else 0 := by
  induction p generalizing m with
  | zero =>
      cases m with
      | zero => simp
      | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
  | succ p ih =>
      cases m with
      | zero =>
          simp [Function.iterate_succ_apply]
      | succ m =>
          rw [Function.iterate_succ_apply, Polynomial.derivative_X_pow,
            Nat.add_sub_cancel, Polynomial.C_mul', iterate_smul_poly, Polynomial.eval_smul, ih m,
            smul_eq_mul]
          by_cases hmp : m = p
          · subst hmp
            simp [Nat.factorial_succ]
          · simp [hmp]

/-- Exact monomial moment identity for `centeredFieldDiffWeights`: for `1 ≤ p`, `1 ≤ q`, and
`m < p + 2 * q`, the `m`-th moment equals `p!` if `m = p` and `0` otherwise (covering both odd and
even `p`). -/
theorem centeredFieldDiffWeights_sum_pow_eq {K : Type*} [Field K] [CharZero K]
    {p q : ℕ} (hp : 1 ≤ p) (_hq : 1 ≤ q) {m : ℕ} (hm : m < p + 2 * q) :
    ∑ j : Fin (2 * centeredHalfWidth p q + 1),
      centeredFieldDiffWeights K p q j * centeredDiffStencil K p q j ^ m =
      if m = p then (p.factorial : K) else 0 := by
  by_cases hm_lt : m < 2 * centeredHalfWidth p q + 1
  · have hdeg : (Polynomial.X ^ m : K[X]).degree <
        Fintype.card (Fin (2 * centeredHalfWidth p q + 1)) := by
      rw [Polynomial.degree_X_pow, Fintype.card_fin]
      exact WithBot.coe_lt_coe.mpr hm_lt
    have heval := fornbergDiffMatrix_mulVec_eval (centeredDiffStencil_injective (K := K) p q) p
      (Polynomial.X ^ m) hdeg ⟨centeredHalfWidth p q, by omega⟩
    rw [Matrix.mulVec, dotProduct] at heval
    have hsum :
        (∑ j : Fin (2 * centeredHalfWidth p q + 1),
          centeredFieldDiffWeights K p q j * centeredDiffStencil K p q j ^ m) =
        (Polynomial.derivative^[p] (Polynomial.X ^ m : K[X])).eval
          (centeredDiffStencil K p q ⟨centeredHalfWidth p q, by omega⟩) := by
      simp_rw [centeredFieldDiffWeights_apply]
      simp_rw [Polynomial.eval_pow, Polynomial.eval_X] at heval
      exact heval
    rw [hsum, centeredDiffStencil_center, derivative_iterate_X_pow_eval_zero]
  · have hge := two_mul_centeredHalfWidth_add_one_ge (q := q) hp
    have hm_eq : m = p + 2 * q - 1 := by omega
    have hlen_eq : 2 * centeredHalfWidth p q + 1 = p + 2 * q - 1 := by omega
    have hpeven : p % 2 = 0 := by
      rw [centeredHalfWidth_def] at hlen_eq
      omega
    have hpm : Odd (p + m) := Nat.odd_iff.mpr (by omega)
    rw [centeredFieldDiffWeights_sum_pow_parity p q m hpm,
      ite_eq_right_iff.mpr (fun hmp ↦ absurd hmp (by omega))]

/-- Exact polynomial differentiation on the centered stencil: for `1 ≤ p`, `1 ≤ q`, and any
`P : K[X]` with `P.degree < p + 2 * q`, `centeredFieldDiffWeights K p q` computes `(∂^p P)(0)`. -/
theorem centeredFieldDiffWeights_sum_eval {K : Type*} [Field K] [CharZero K]
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (P : K[X]) (hP : P.degree < p + 2 * q) :
    ∑ j : Fin (2 * centeredHalfWidth p q + 1),
      centeredFieldDiffWeights K p q j * P.eval (centeredDiffStencil K p q j) =
      (Polynomial.derivative^[p] P).eval 0 := by
  have hpoly : ∀ t : K, P.eval t = ∑ m ∈ Finset.range (p + 2 * q), P.coeff m * t ^ m := by
    intro t
    by_cases hP0 : P = 0
    · subst hP0
      simp
    · have hnat : P.natDegree < p + 2 * q := by
        rw [Polynomial.degree_eq_natDegree hP0] at hP
        exact WithBot.coe_lt_coe.mp hP
      exact Polynomial.eval_eq_sum_range' hnat t
  simp_rw [hpoly, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ m ∈ Finset.range (p + 2 * q),
        ∑ j : Fin (2 * centeredHalfWidth p q + 1),
          centeredFieldDiffWeights K p q j * (P.coeff m * centeredDiffStencil K p q j ^ m)) =
      ∑ m ∈ Finset.range (p + 2 * q),
        P.coeff m * (if m = p then (p.factorial : K) else 0) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    calc
      ∑ j : Fin (2 * centeredHalfWidth p q + 1),
          centeredFieldDiffWeights K p q j * (P.coeff m * centeredDiffStencil K p q j ^ m)
          = P.coeff m * ∑ j : Fin (2 * centeredHalfWidth p q + 1),
              centeredFieldDiffWeights K p q j * centeredDiffStencil K p q j ^ m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = P.coeff m * (if m = p then (p.factorial : K) else 0) := by
            rw [centeredFieldDiffWeights_sum_pow_eq hp hq (Finset.mem_range.mp hm)]
  rw [hswap]
  have hp_mem : p ∈ Finset.range (p + 2 * q) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single p
    (fun m _ hmp ↦ by simp [hmp])
    (fun hnot ↦ absurd hp_mem hnot)]
  simp only [↓reduceIte]
  by_cases hP0 : P = 0
  · subst hP0
    have hzero : ∀ k : ℕ, Polynomial.derivative^[k] (0 : K[X]) = 0 := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, Polynomial.derivative_zero]
    simp [hzero]
  · have hnat : P.natDegree < p + 2 * q := by
      rw [Polynomial.degree_eq_natDegree hP0] at hP
      exact WithBot.coe_lt_coe.mp hP
    have hderiv_pow :
        (Polynomial.derivative^[p] P).eval 0 = P.coeff p * (p.factorial : K) := by
      have hlin : ∀ k : ℕ,
          Polynomial.derivative^[k] (∑ m ∈ Finset.range (p + 2 * q),
            Polynomial.C (P.coeff m) * Polynomial.X ^ m) =
          ∑ m ∈ Finset.range (p + 2 * q),
            P.coeff m • Polynomial.derivative^[k] (Polynomial.X ^ m : K[X]) := fun k ↦ by
        induction k with
        | zero => simp [Polynomial.C_mul']
        | succ k ihk =>
            rw [Function.iterate_succ_apply', ihk, map_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Polynomial.derivative_smul, Function.iterate_succ_apply']
      have hpoly_eq :
          P = ∑ m ∈ Finset.range (p + 2 * q), Polynomial.C (P.coeff m) * Polynomial.X ^ m := by
        simpa [Polynomial.C_mul_X_pow_eq_monomial] using P.as_sum_range' (p + 2 * q) hnat
      conv_lhs => rw [hpoly_eq, hlin p, Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single p
        (fun m _ hmp ↦ by
          rw [Polynomial.eval_smul, derivative_iterate_X_pow_eval_zero,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hmp), smul_zero])
        (fun hnot ↦ absurd hp_mem hnot),
        Polynomial.eval_smul, derivative_iterate_X_pow_eval_zero,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), smul_eq_mul]
    exact hderiv_pow.symm

end StencilAndWeights

/-! ### 2. Arbitrary-Order Centered Finite-Difference Operator -/

section CenteredOperatorAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The arbitrary-order centered finite-difference operator $\Delta_h^{p, q}$ approximating the
`p`-th derivative of `u : ℝ → E` at `a : ℝ` to formal order `2 * q` on uniform step `h : ℝ`. -/
noncomputable def centeredFunDiffOp (p q : ℕ) (h : ℝ) (u : ℝ → E) (a : ℝ) : E :=
  h ^ (-(p : ℤ)) • ∑ j : Fin (2 * centeredHalfWidth p q + 1),
    centeredFieldDiffWeights ℝ p q j • u (a + centeredDiffStencil ℝ p q j * h)

/-- Definitional characterization of `NumericalAnalysis.centeredFunDiffOp`. -/
theorem centeredFunDiffOp_def (p q : ℕ) (h : ℝ) (u : ℝ → E) (a : ℝ) :
    centeredFunDiffOp p q h u a =
      h ^ (-(p : ℤ)) • ∑ j : Fin (2 * centeredHalfWidth p q + 1),
        centeredFieldDiffWeights ℝ p q j • u (a + centeredDiffStencil ℝ p q j * h) :=
  rfl

/-- Additivity of `centeredFunDiffOp` in the function argument. -/
@[simp]
theorem centeredFunDiffOp_add (p q : ℕ) (h : ℝ) (u v : ℝ → E) (a : ℝ) :
    centeredFunDiffOp p q h (fun x ↦ u x + v x) a =
      centeredFunDiffOp p q h u a + centeredFunDiffOp p q h v a := by
  simp only [centeredFunDiffOp, smul_add, Finset.sum_add_distrib]

/-- Negation covariance of `centeredFunDiffOp` in the function argument. -/
@[simp]
theorem centeredFunDiffOp_neg (p q : ℕ) (h : ℝ) (u : ℝ → E) (a : ℝ) :
    centeredFunDiffOp p q h (fun x ↦ -u x) a = -centeredFunDiffOp p q h u a := by
  simp only [centeredFunDiffOp, smul_neg, Finset.sum_neg_distrib]

/-- Subtractivity of `centeredFunDiffOp` in the function argument. -/
@[simp]
theorem centeredFunDiffOp_sub (p q : ℕ) (h : ℝ) (u v : ℝ → E) (a : ℝ) :
    centeredFunDiffOp p q h (fun x ↦ u x - v x) a =
      centeredFunDiffOp p q h u a - centeredFunDiffOp p q h v a := by
  have hfun : (fun x ↦ u x - v x) = fun x ↦ u x + -v x := funext fun _ ↦ sub_eq_add_neg _ _
  rw [hfun, centeredFunDiffOp_add, centeredFunDiffOp_neg, sub_eq_add_neg]

/-- Real scalar homogeneity of `centeredFunDiffOp` in the function argument. -/
@[simp]
theorem centeredFunDiffOp_smul (p q : ℕ) (h c : ℝ) (u : ℝ → E) (a : ℝ) :
    centeredFunDiffOp p q h (fun x ↦ c • u x) a = c • centeredFunDiffOp p q h u a := by
  simp only [centeredFunDiffOp, smul_comm _ c, ← Finset.smul_sum]

/-- Constant functions are annihilated by `centeredFunDiffOp p q h` for every `p ≥ 1`. -/
theorem centeredFunDiffOp_const {p : ℕ} (hp : 1 ≤ p) (q : ℕ) (h : ℝ) (c : E) (a : ℝ) :
    centeredFunDiffOp p q h (fun _ ↦ c) a = 0 := by
  rw [centeredFunDiffOp, ← Finset.sum_smul, centeredFieldDiffWeights_sum_zero hp q, zero_smul,
    smul_zero]

/-- Translation commutation of `centeredFunDiffOp`: shifting `u` by `b` shifts the evaluation point
`a` by `b`. -/
theorem centeredFunDiffOp_shift (p q : ℕ) (h : ℝ) (u : ℝ → E) (b a : ℝ) :
    centeredFunDiffOp p q h (fun x ↦ u (x + b)) a = centeredFunDiffOp p q h u (a + b) := by
  simp only [centeredFunDiffOp, add_right_comm]

/-- Step-sign invariance of `centeredFunDiffOp`: negating the grid step `h` leaves
`centeredFunDiffOp p q h u a` unchanged. -/
theorem centeredFunDiffOp_neg_step (p q : ℕ) (h : ℝ) (u : ℝ → E) (a : ℝ) :
    centeredFunDiffOp p q (-h) u a = centeredFunDiffOp p q h u a := by
  have hzpow : (-h) ^ (-(p : ℤ)) = (-1 : ℝ) ^ p * h ^ (-(p : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, neg_eq_neg_one_mul, mul_pow, mul_inv,
      ← inv_pow, show (-1 : ℝ)⁻¹ = -1 by norm_num]
  have hsum :
      (∑ j : Fin (2 * centeredHalfWidth p q + 1),
        centeredFieldDiffWeights ℝ p q j • u (a + centeredDiffStencil ℝ p q j * (-h))) =
      (-1 : ℝ) ^ p • ∑ j : Fin (2 * centeredHalfWidth p q + 1),
        centeredFieldDiffWeights ℝ p q j • u (a + centeredDiffStencil ℝ p q j * h) := by
    calc
      (∑ j : Fin (2 * centeredHalfWidth p q + 1),
          centeredFieldDiffWeights ℝ p q j • u (a + centeredDiffStencil ℝ p q j * (-h)))
          = ∑ j : Fin (2 * centeredHalfWidth p q + 1),
              centeredFieldDiffWeights ℝ p q (Fin.rev j) •
                u (a + centeredDiffStencil ℝ p q (Fin.rev j) * (-h)) := by
            simp_rw [← Fin.revPerm_apply]
            exact (Equiv.sum_comp Fin.revPerm
              (fun j ↦ centeredFieldDiffWeights ℝ p q j •
                u (a + centeredDiffStencil ℝ p q j * (-h)))).symm
      _ = ∑ j : Fin (2 * centeredHalfWidth p q + 1),
            ((-1 : ℝ) ^ p * centeredFieldDiffWeights ℝ p q j) •
              u (a + centeredDiffStencil ℝ p q j * h) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [centeredFieldDiffWeights_rev, centeredDiffStencil_rev, neg_mul_neg]
      _ = (-1 : ℝ) ^ p • ∑ j : Fin (2 * centeredHalfWidth p q + 1),
            centeredFieldDiffWeights ℝ p q j • u (a + centeredDiffStencil ℝ p q j * h) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_smul]
  rw [centeredFunDiffOp, centeredFunDiffOp, hzpow, hsum, smul_smul]
  congr 1
  rw [mul_right_comm, ← pow_add, ← two_mul, pow_mul]
  norm_num

end CenteredOperatorAlgebra

/-! ### 3. Polynomial Exactness and Arbitrary-Order Taylor Expansion -/

section PolynomialExactnessAndTaylor

/-- Leading error coefficient $\alpha^{p, q}$ in the $\mathcal{O}(h^{2q})$ Taylor expansion of
$\Delta_h^{p, q}$:
`((p + 2 * q)! : ℝ)⁻¹ * ∑ j, centeredFieldDiffWeights ℝ p q j *`
`centeredDiffStencil ℝ p q j ^ (p + 2 * q)`. -/
noncomputable def centeredErrorCoeff (p q : ℕ) : ℝ :=
  (((p + 2 * q).factorial : ℝ))⁻¹ * ∑ j : Fin (2 * centeredHalfWidth p q + 1),
    centeredFieldDiffWeights ℝ p q j * centeredDiffStencil ℝ p q j ^ (p + 2 * q)

/-- Definitional characterization of `NumericalAnalysis.centeredErrorCoeff`. -/
theorem centeredErrorCoeff_def (p q : ℕ) :
    centeredErrorCoeff p q =
      (((p + 2 * q).factorial : ℝ))⁻¹ * ∑ j : Fin (2 * centeredHalfWidth p q + 1),
        centeredFieldDiffWeights ℝ p q j * centeredDiffStencil ℝ p q j ^ (p + 2 * q) :=
  rfl

/-- **Polynomial exactness of `centeredFunDiffOp`**: for `1 ≤ p`, `1 ≤ q`, `h ≠ 0`, and any
polynomial `P : Polynomial ℝ` with `P.degree < p + 2 * q`,
`centeredFunDiffOp p q h (fun x ↦ P.eval x) a` equals `(Polynomial.derivative^[p] P).eval a`
(covering both odd and even `p`). -/
theorem centeredFunDiffOp_poly_exact {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {h : ℝ} (hh : h ≠ 0)
    (P : Polynomial ℝ) (hP : P.degree < p + 2 * q) (a : ℝ) :
    centeredFunDiffOp p q h (fun x ↦ P.eval x) a = (Polynomial.derivative^[p] P).eval a := by
  rw [centeredFunDiffOp]
  have hshift :
      ∀ j : Fin (2 * centeredHalfWidth p q + 1),
        P.eval (a + centeredDiffStencil ℝ p q j * h) =
          ∑ k ∈ Finset.range (p + 2 * q),
            ((k.factorial : ℝ)⁻¹ * h ^ k * (Polynomial.derivative^[k] P).eval a) *
              centeredDiffStencil ℝ p q j ^ k := fun j ↦ by
    rw [polynomial_eval_add_eq_sum_derivative P hP a (centeredDiffStencil ℝ p q j * h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  have hsum :
      (∑ j : Fin (2 * centeredHalfWidth p q + 1),
        centeredFieldDiffWeights ℝ p q j • P.eval (a + centeredDiffStencil ℝ p q j * h)) =
      h ^ p * (Polynomial.derivative^[p] P).eval a := by
    simp_rw [smul_eq_mul, hshift, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm :
        (∑ k ∈ Finset.range (p + 2 * q),
          ∑ j : Fin (2 * centeredHalfWidth p q + 1),
            centeredFieldDiffWeights ℝ p q j *
              (((k.factorial : ℝ)⁻¹ * h ^ k * (Polynomial.derivative^[k] P).eval a) *
                centeredDiffStencil ℝ p q j ^ k)) =
        ∑ k ∈ Finset.range (p + 2 * q),
          ((k.factorial : ℝ)⁻¹ * h ^ k * (Polynomial.derivative^[k] P).eval a) *
            (if k = p then (p.factorial : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      calc
        ∑ j : Fin (2 * centeredHalfWidth p q + 1),
            centeredFieldDiffWeights ℝ p q j *
              (((k.factorial : ℝ)⁻¹ * h ^ k * (Polynomial.derivative^[k] P).eval a) *
                centeredDiffStencil ℝ p q j ^ k)
            = ((k.factorial : ℝ)⁻¹ * h ^ k * (Polynomial.derivative^[k] P).eval a) *
                ∑ j : Fin (2 * centeredHalfWidth p q + 1),
                  centeredFieldDiffWeights ℝ p q j * centeredDiffStencil ℝ p q j ^ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ((k.factorial : ℝ)⁻¹ * h ^ k * (Polynomial.derivative^[k] P).eval a) *
              (if k = p then (p.factorial : ℝ) else 0) := by
              rw [centeredFieldDiffWeights_sum_pow_eq hp hq (Finset.mem_range.mp hk)]
    rw [hterm]
    have hp_mem : p ∈ Finset.range (p + 2 * q) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single p
      (fun k _ hkp ↦ by simp [hkp])
      (fun hnot ↦ absurd hp_mem hnot)]
    simp only [↓reduceIte]
    have hfac_ne : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    field_simp [hfac_ne]
  rw [hsum, smul_eq_mul, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero p hh)]

private theorem isBigO_fun_sum_normed {ι α E : Type*} [NormedAddCommGroup E]
    {l : Filter α} {s : Finset ι} {f : ι → α → E} {g : α → ℝ} (h : ∀ i ∈ s, f i =O[l] g) :
    (fun x ↦ ∑ i ∈ s, f i x) =O[l] g :=
  (Asymptotics.IsBigO.sum h).congr_left fun x ↦ Finset.sum_apply x s f

private theorem eval_add_mul_taylor_isBigO_normed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {N : ℕ} (hu : ContDiff ℝ (N + 1) u) (a c : ℝ) :
    (fun h : ℝ ↦ u (a + c * h) - ∑ r ∈ Finset.range (N + 1),
      ((r.factorial : ℝ)⁻¹ * (c * h) ^ r) • iteratedDeriv r u a)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (N + 1)) := by
  have htay_O : (fun y : ℝ ↦ u y - taylorWithinEval u N univ a y) =O[𝓝 a]
      (fun y : ℝ ↦ (y - a) ^ (N + 1)) := by
    have hterm :
        (fun y : ℝ ↦ (((N + 1).factorial : ℝ)⁻¹ * (y - a) ^ (N + 1)) •
          iteratedDeriv (N + 1) u a) =O[𝓝 a] (fun y : ℝ ↦ (y - a) ^ (N + 1)) :=
      Asymptotics.IsBigO.of_bound
        ‖((N + 1).factorial : ℝ)⁻¹ • iteratedDeriv (N + 1) u a‖
        (Eventually.of_forall fun y ↦ by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          ring_nf
          exact le_rfl)
    refine ((taylor_isLittleO_univ hu).isBigO.add hterm).congr_left fun y ↦ ?_
    rw [taylorWithinEval_succ, iteratedDerivWithin_univ, Nat.factorial_succ]
    push_cast
    abel
  have htend : Tendsto (fun h : ℝ ↦ a + c * h) (𝓝 0) (𝓝 a) := by
    have hc : Continuous (fun h : ℝ ↦ a + c * h) :=
      continuous_const.add (continuous_const.mul continuous_id)
    simpa using hc.tendsto 0
  have hpow : (fun h : ℝ ↦ (a + c * h - a) ^ (N + 1)) =O[𝓝 0] (fun h : ℝ ↦ h ^ (N + 1)) := by
    rw [show (fun h : ℝ ↦ (a + c * h - a) ^ (N + 1)) = fun h ↦ c ^ (N + 1) * h ^ (N + 1) by
      ext h
      rw [add_sub_cancel_left, mul_pow]]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left _
  refine ((htay_O.comp_tendsto htend).trans hpow).congr_left fun h ↦ ?_
  simp only [Function.comp_apply, taylor_within_apply]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [iteratedDerivWithin_univ, add_sub_cancel_left]

/-- **Arbitrary-order Taylor expansion of `centeredFunDiffOp`**: for `1 ≤ p`, `1 ≤ q`, and
`u : ℝ → E` of class `ContDiff ℝ (p + 2 * q + 2) u` into a normed real vector space `E`,
`centeredFunDiffOp p q h u a = iteratedDeriv p u a +`
`(centeredErrorCoeff p q * h^(2*q)) • iteratedDeriv (p + 2*q) u a + O(h^(2*q + 2))`
as `h → 0` with `h ≠ 0`. -/
theorem centeredFunDiffOp_taylor_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {u : ℝ → E}
    (hu : ContDiff ℝ (p + 2 * q + 2) u) (a : ℝ) :
    (fun h : ℝ ↦ centeredFunDiffOp p q h u a -
      (iteratedDeriv p u a +
        (centeredErrorCoeff p q * h ^ (2 * q)) • iteratedDeriv (p + 2 * q) u a))
      =O[𝓝[≠] 0] (fun h ↦ h ^ (2 * q + 2)) := by
  have hu' : ContDiff ℝ ((p + 2 * q + 1 : ℕ) + 1 : ℕ∞) u := by
    have hdeg : (p + 2 * q + 2 : ℕ∞) = ((p + 2 * q + 1 : ℕ) : ℕ∞) + 1 := by norm_cast
    rwa [← hdeg]
  have hsum_O :
      (fun h : ℝ ↦
        (∑ j : Fin (2 * centeredHalfWidth p q + 1),
          centeredFieldDiffWeights ℝ p q j • u (a + centeredDiffStencil ℝ p q j * h)) -
        (h ^ p • iteratedDeriv p u a +
          (centeredErrorCoeff p q * h ^ (p + 2 * q)) • iteratedDeriv (p + 2 * q) u a))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (p + 2 * q + 2)) := by
    refine (isBigO_fun_sum_normed (s := Finset.univ) fun j _ ↦
      (eval_add_mul_taylor_isBigO_normed hu' a (centeredDiffStencil ℝ p q j)).const_smul_left
        (centeredFieldDiffWeights ℝ p q j)).congr_left fun h ↦ ?_
    simp only [Pi.smul_apply, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
    congr 1
    have hcomm :
        (∑ j : Fin (2 * centeredHalfWidth p q + 1),
          ∑ r ∈ Finset.range (p + 2 * q + 2),
            centeredFieldDiffWeights ℝ p q j •
              ((r.factorial : ℝ)⁻¹ * (centeredDiffStencil ℝ p q j * h) ^ r) •
                iteratedDeriv r u a) =
        ∑ r ∈ Finset.range (p + 2 * q + 2),
          ((r.factorial : ℝ)⁻¹ *
            (∑ j : Fin (2 * centeredHalfWidth p q + 1),
              centeredFieldDiffWeights ℝ p q j * centeredDiffStencil ℝ p q j ^ r) * h ^ r) •
            iteratedDeriv r u a := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, mul_pow]
      congr 1
      ring
    rw [show p + 2 * q + 1 + 1 = p + 2 * q + 2 by omega, hcomm,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hlast :
        (((p + 2 * q + 1).factorial : ℝ)⁻¹ *
          (∑ j : Fin (2 * centeredHalfWidth p q + 1),
            centeredFieldDiffWeights ℝ p q j *
              centeredDiffStencil ℝ p q j ^ (p + 2 * q + 1)) * h ^ (p + 2 * q + 1)) •
          iteratedDeriv (p + 2 * q + 1) u a = 0 := by
      have hodd : Odd (p + (p + 2 * q + 1)) := ⟨p + q, by omega⟩
      rw [centeredFieldDiffWeights_sum_pow_parity p q (p + 2 * q + 1) hodd]
      simp
    have hlow :
        (∑ r ∈ Finset.range (p + 2 * q),
          ((r.factorial : ℝ)⁻¹ *
            (∑ j : Fin (2 * centeredHalfWidth p q + 1),
              centeredFieldDiffWeights ℝ p q j * centeredDiffStencil ℝ p q j ^ r) * h ^ r) •
            iteratedDeriv r u a) =
        h ^ p • iteratedDeriv p u a := by
      have hp_mem : p ∈ Finset.range (p + 2 * q) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single p
        (fun r hr hrp ↦ by
          rw [centeredFieldDiffWeights_sum_pow_eq hp hq (Finset.mem_range.mp hr),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hrp)]
          simp)
        (fun hnot ↦ absurd hp_mem hnot),
        centeredFieldDiffWeights_sum_pow_eq hp hq (Finset.mem_range.mp hp_mem),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hfac_ne : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      rw [inv_mul_cancel₀ hfac_ne, one_mul]
    rw [hlow, hlast, add_zero, centeredErrorCoeff_def]
  refine ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ (-(p : ℤ))) (𝓝[≠] 0)).smul
    (hsum_O.mono nhdsWithin_le_nhds)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [centeredFunDiffOp, smul_sub, smul_add, smul_smul]
    congr 1
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero p hh), one_smul,
      show (h ^ p)⁻¹ * (centeredErrorCoeff p q * h ^ (p + 2 * q)) =
        centeredErrorCoeff p q * h ^ (2 * q) by
        rw [pow_add]
        field_simp [pow_ne_zero p hh]]
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [smul_eq_mul]
    rw [zpow_neg, zpow_natCast, show p + 2 * q + 2 = p + (2 * q + 2) by omega, pow_add,
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero p hh), one_mul]

end PolynomialExactnessAndTaylor

/-! ### 4. Conservative Flux-Difference Form for `p = 1` -/

section ConservationForm

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- First-order centered weights reindexed on `Fin (2 * q + 1)`. -/
noncomputable def centeredDiffWeightOne (q : ℕ) (r : Fin (2 * q + 1)) : ℝ :=
  centeredFieldDiffWeights ℝ 1 q (r.cast (by rw [centeredHalfWidth_one]))

/-- Definitional characterization of `NumericalAnalysis.centeredDiffWeightOne`. -/
theorem centeredDiffWeightOne_def (q : ℕ) (r : Fin (2 * q + 1)) :
    centeredDiffWeightOne q r =
      centeredFieldDiffWeights ℝ 1 q (r.cast (by rw [centeredHalfWidth_one])) :=
  rfl

/-- Numerical flux weight for the conservative flux-difference representation of the first-order
centered operator `p = 1` of order `2 * q`:
`γ_k = - ∑ r : Fin (2 * q + 1), if r.1 ≤ k.1 then centeredDiffWeightOne q r else 0`. -/
noncomputable def centeredNumFluxWeight (q : ℕ) (k : Fin (2 * q)) : ℝ :=
  -∑ r : Fin (2 * q + 1),
    if r.1 ≤ k.1 then centeredDiffWeightOne q r else 0

/-- Definitional characterization of `NumericalAnalysis.centeredNumFluxWeight`. -/
theorem centeredNumFluxWeight_def (q : ℕ) (k : Fin (2 * q)) :
    centeredNumFluxWeight q k =
      -∑ r : Fin (2 * q + 1), if r.1 ≤ k.1 then centeredDiffWeightOne q r else 0 :=
  rfl

/-- Conservative numerical flux $\hat{F}_{i + 1/2}$ associated with the `(1, q)` centered
first-derivative stencil on a discrete sequence `U : ℤ → E`. -/
noncomputable def centeredNumFlux (q : ℕ) (U : ℤ → E) (i : ℤ) : E :=
  ∑ k : Fin (2 * q), centeredNumFluxWeight q k • U (i + (k : ℤ) - (q : ℤ) + 1)

/-- Definitional characterization of `NumericalAnalysis.centeredNumFlux`. -/
theorem centeredNumFlux_def (q : ℕ) (U : ℤ → E) (i : ℤ) :
    centeredNumFlux q U i =
      ∑ k : Fin (2 * q), centeredNumFluxWeight q k • U (i + (k : ℤ) - (q : ℤ) + 1) :=
  rfl

private theorem centeredDiffWeightOne_sum_zero (q : ℕ) :
    ∑ r : Fin (2 * q + 1), centeredDiffWeightOne q r = 0 := by
  have h := centeredFieldDiffWeights_sum_zero (K := ℝ) (p := 1) le_rfl q
  rw [← h]
  exact Fintype.sum_equiv (finCongr (by rw [centeredHalfWidth_one]))
    (fun r ↦ centeredDiffWeightOne q r)
    (fun j ↦ centeredFieldDiffWeights ℝ 1 q j)
    fun _ ↦ rfl

/-- **Conservative flux-difference identity for `p = 1`**: on any integer-indexed sequence
`U : ℤ → E`, the `(1, q)` centered stencil sum equals the telescoping flux difference
`centeredNumFlux q U i - centeredNumFlux q U (i - 1)`. -/
theorem centeredDiffStencil_one_eq_flux_diff (q : ℕ) (U : ℤ → E) (i : ℤ) :
    ∑ j : Fin (2 * centeredHalfWidth 1 q + 1),
      centeredFieldDiffWeights ℝ 1 q j • U (i + ((j : ℤ) - (q : ℤ))) =
      centeredNumFlux q U i - centeredNumFlux q U (i - 1) := by
  have hsum_zero := centeredDiffWeightOne_sum_zero q
  have h1 :
      centeredNumFlux q U i =
        ∑ j : Fin (2 * q + 1),
          (-∑ r : Fin (2 * q + 1),
            if r.1 < j.1 then centeredDiffWeightOne q r else 0) •
            U (i + ((j : ℤ) - (q : ℤ))) := by
    rw [centeredNumFlux]
    have hsplit :
        (∑ j : Fin (2 * q + 1),
          (-∑ r : Fin (2 * q + 1),
            if r.1 < j.1 then centeredDiffWeightOne q r else 0) •
            U (i + ((j : ℤ) - (q : ℤ)))) =
        ∑ j : Fin (2 * q),
          (-∑ r : Fin (2 * q + 1),
            if r.1 < j.succ.1 then centeredDiffWeightOne q r else 0) •
            U (i + ((j.succ : ℤ) - (q : ℤ))) := by
      rw [Fin.sum_univ_succ]
      simp
    rw [hsplit]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    · simp only [centeredNumFluxWeight, Fin.val_succ, Nat.lt_succ_iff]
    · simp only [Fin.val_succ]
      push_cast
      ring
  have h2 :
      centeredNumFlux q U (i - 1) =
        ∑ j : Fin (2 * q + 1),
          (-∑ r : Fin (2 * q + 1),
            if r.1 ≤ j.1 then centeredDiffWeightOne q r else 0) •
            U (i + ((j : ℤ) - (q : ℤ))) := by
    rw [centeredNumFlux]
    have hsplit :
        (∑ j : Fin (2 * q + 1),
          (-∑ r : Fin (2 * q + 1),
            if r.1 ≤ j.1 then centeredDiffWeightOne q r else 0) •
            U (i + ((j : ℤ) - (q : ℤ)))) =
        ∑ j : Fin (2 * q),
          (-∑ r : Fin (2 * q + 1),
            if r.1 ≤ j.castSucc.1 then centeredDiffWeightOne q r else 0) •
            U (i + ((j.castSucc : ℤ) - (q : ℤ))) := by
      rw [Fin.sum_univ_castSucc]
      have hlast :
          (-∑ r : Fin (2 * q + 1),
            if r.1 ≤ (Fin.last (2 * q)).1 then centeredDiffWeightOne q r else 0) •
            U (i + (((Fin.last (2 * q) : Fin (2 * q + 1)) : ℤ) - (q : ℤ))) = 0 := by
        have hle : ∀ r : Fin (2 * q + 1), r.1 ≤ (Fin.last (2 * q)).1 := fun r ↦
          Nat.le_of_lt_succ r.isLt
        simp only [hle, ↓reduceIte, hsum_zero, neg_zero, zero_smul]
      rw [hlast, add_zero]
    rw [hsplit]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [centeredNumFluxWeight, Fin.val_castSucc]
    congr 2
    ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hdiff_sum :
      (∑ j : Fin (2 * q + 1),
        ((-∑ r : Fin (2 * q + 1), if r.1 < j.1 then centeredDiffWeightOne q r else 0) •
          U (i + ((j : ℤ) - (q : ℤ))) -
        (-∑ r : Fin (2 * q + 1), if r.1 ≤ j.1 then centeredDiffWeightOne q r else 0) •
          U (i + ((j : ℤ) - (q : ℤ))))) =
      ∑ j : Fin (2 * q + 1), centeredDiffWeightOne q j • U (i + ((j : ℤ) - (q : ℤ))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hw :
        (-∑ r : Fin (2 * q + 1), if r.1 < j.1 then centeredDiffWeightOne q r else 0) -
          (-∑ r : Fin (2 * q + 1), if r.1 ≤ j.1 then centeredDiffWeightOne q r else 0) =
        centeredDiffWeightOne q j := by
      rw [sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
      have hdiff :
          ∀ r : Fin (2 * q + 1),
            (if r.1 ≤ j.1 then centeredDiffWeightOne q r else 0) -
              (if r.1 < j.1 then centeredDiffWeightOne q r else 0) =
            if r = j then centeredDiffWeightOne q r else 0 := fun r ↦ by
        by_cases hrj : r = j
        · subst hrj
          simp
        · have hne : r.1 ≠ j.1 := Fin.val_ne_of_ne hrj
          by_cases hlt : r.1 < j.1
          · simp [hrj, hlt, le_of_lt hlt]
          · have hnotle : ¬ r.1 ≤ j.1 := fun h ↦ hlt (lt_of_le_of_ne h hne)
            simp [hrj, hlt, hnotle]
      simp_rw [hdiff]
      simp
    rw [← sub_smul, hw]
  rw [hdiff_sum]
  exact (Fintype.sum_equiv (finCongr (by rw [centeredHalfWidth_one]))
    (fun r ↦ centeredDiffWeightOne q r • U (i + ((r : ℤ) - (q : ℤ))))
    (fun j ↦ centeredFieldDiffWeights ℝ 1 q j • U (i + ((j : ℤ) - (q : ℤ))))
    fun _ ↦ rfl).symm

/-- Grid flux-difference form of `centeredFunDiffOp 1 q h u` at the grid node `a + i * h`. -/
theorem centeredFunDiffOp_one_eq_flux_diff (q : ℕ) (h : ℝ) (u : ℝ → E) (a : ℝ) (i : ℤ) :
    centeredFunDiffOp 1 q h u (a + (i : ℝ) * h) =
      h⁻¹ • (centeredNumFlux q (fun k ↦ u (a + (k : ℝ) * h)) i -
        centeredNumFlux q (fun k ↦ u (a + (k : ℝ) * h)) (i - 1)) := by
  rw [centeredFunDiffOp, ← centeredDiffStencil_one_eq_flux_diff q (fun k ↦ u (a + (k : ℝ) * h)) i]
  simp only [zpow_neg, Nat.cast_one, zpow_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  simp only [centeredDiffStencil_apply, centeredHalfWidth_one]
  push_cast
  ring

/-- **Consistency of `centeredNumFlux` on constant sequences**: for every `1 ≤ q` and `c : E`,
`centeredNumFlux q (fun _ ↦ c) i = c`. -/
theorem centeredNumFlux_const {q : ℕ} (hq : 1 ≤ q) (c : E) (i : ℤ) :
    centeredNumFlux q (fun _ ↦ c) i = c := by
  rw [centeredNumFlux, ← Finset.sum_smul]
  have hsum_w :
      ∑ k : Fin (2 * q), centeredNumFluxWeight q k = 1 := by
    simp_rw [centeredNumFluxWeight, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    have hinner :
        ∀ r : Fin (2 * q + 1),
          (∑ k : Fin (2 * q), if r.1 ≤ k.1 then centeredDiffWeightOne q r else 0) =
          ((2 * q - r.1 : ℕ) : ℝ) * centeredDiffWeightOne q r := fun r ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard :
          (Finset.univ.filter fun k : Fin (2 * q) ↦ r.1 ≤ k.1).card = 2 * q - r.1 := by
        have hbij :
            Finset.univ.filter (fun k : Fin (2 * q) ↦ r.1 ≤ k.1) =
              Finset.image
                (fun m : Fin (2 * q - r.1) ↦ ⟨r.1 + m.1, by omega⟩)
                Finset.univ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hk
            refine ⟨⟨k.1 - r.1, by omega⟩, ?_⟩
            ext
            simp
            omega
          · rintro ⟨m, rfl⟩
            simp
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          ext
          simpa using congrArg Fin.val hab
      rw [hcard]
    simp_rw [hinner]
    have hm1 :
        ∑ r : Fin (2 * q + 1),
          centeredDiffWeightOne q r * ((r.1 : ℝ) - (q : ℝ)) = 1 := by
      have h := centeredFieldDiffWeights_sum_pow_eq (K := ℝ) (p := 1) (q := q) le_rfl hq (m := 1)
        (by omega)
      simp only [Nat.factorial_one, Nat.cast_one, pow_one, ↓reduceIte] at h
      rw [← h]
      exact Fintype.sum_equiv (finCongr (by rw [centeredHalfWidth_one]))
        (fun r ↦ centeredDiffWeightOne q r * ((r.1 : ℝ) - (q : ℝ)))
        (fun j ↦ centeredFieldDiffWeights ℝ 1 q j * centeredDiffStencil ℝ 1 q j)
        fun r ↦ by
          simp only [centeredDiffWeightOne, centeredDiffStencil_apply, centeredHalfWidth_one,
            finCongr_apply, Fin.val_cast]
    have hm0 := centeredDiffWeightOne_sum_zero q
    have hrel :
        -(∑ r : Fin (2 * q + 1), ((2 * q - r.1 : ℕ) : ℝ) * centeredDiffWeightOne q r) =
          (∑ r : Fin (2 * q + 1), centeredDiffWeightOne q r * ((r.1 : ℝ) - (q : ℝ))) -
            (q : ℝ) * ∑ r : Fin (2 * q + 1), centeredDiffWeightOne q r := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hle : r.1 ≤ 2 * q := Nat.le_of_lt_succ r.isLt
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rw [hrel, hm1, hm0, mul_zero, sub_zero]
  rw [hsum_w, one_smul]

end ConservationForm

/-! ### 5. Closed-Form Low-Order Formulas and Sharpness Witnesses -/

section ClosedFormAndWitnesses

private noncomputable def uniform3Centered1Matrix (K : Type*) [Field K] :
    Matrix (Fin (2 * centeredHalfWidth 1 1 + 1)) (Fin (2 * centeredHalfWidth 1 1 + 1)) K :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 0 => -(3 : K) / 2 | 1 => 2 | _ => -(1 : K) / 2
    | 1 => match j.1 with | 0 => -(1 : K) / 2 | 1 => 0 | _ => (1 : K) / 2
    | _ => match j.1 with | 0 => (1 : K) / 2 | 1 => -2 | _ => (3 : K) / 2

private lemma uniform3Centered1Matrix_apply (K : Type*) [Field K]
    (i j : Fin (2 * centeredHalfWidth 1 1 + 1)) :
    uniform3Centered1Matrix K i j =
      match i.1 with
      | 0 => match j.1 with | 0 => -(3 : K) / 2 | 1 => 2 | _ => -(1 : K) / 2
      | 1 => match j.1 with | 0 => -(1 : K) / 2 | 1 => 0 | _ => (1 : K) / 2
      | _ => match j.1 with | 0 => (1 : K) / 2 | 1 => -2 | _ => (3 : K) / 2 := rfl

private noncomputable def uniform3Centered2Matrix (K : Type*) [Field K] :
    Matrix (Fin (2 * centeredHalfWidth 2 1 + 1)) (Fin (2 * centeredHalfWidth 2 1 + 1)) K :=
  Matrix.of fun _ j ↦ match j.1 with | 0 => (1 : K) | 1 => -2 | _ => 1

private lemma uniform3Centered2Matrix_apply (K : Type*) [Field K]
    (i j : Fin (2 * centeredHalfWidth 2 1 + 1)) :
    uniform3Centered2Matrix K i j = match j.1 with | 0 => (1 : K) | 1 => -2 | _ => 1 := rfl

private lemma sum_fin3_eq {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 3)
    (f : Fin n → M) :
    ∑ j : Fin n, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  subst hn
  exact Fin.sum_univ_three f

private theorem fornbergDiffMatrix_centered_one_one {K : Type*} [Field K] [CharZero K] :
    fornbergDiffMatrix (centeredDiffStencil K 1 1) 1 = uniform3Centered1Matrix K := by
  refine (eq_fornbergDiffMatrix_of_mulVec_pow
    (centeredDiffStencil_injective (K := K) 1 1) 1 ?_).symm
  intro m hm i
  rw [Fintype.card_fin] at hm
  have hm_lt : m < 3 := by simpa [centeredHalfWidth_one] using hm
  rw [Matrix.mulVec, dotProduct, sum_fin3_eq (by decide), Function.iterate_one,
    Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  interval_cases m <;> fin_cases i <;>
    · simp only [uniform3Centered1Matrix_apply, centeredDiffStencil_apply, centeredHalfWidth_one]
      simp
      ring

private theorem fornbergDiffMatrix_centered_two_one {K : Type*} [Field K] [CharZero K] :
    fornbergDiffMatrix (centeredDiffStencil K 2 1) 2 = uniform3Centered2Matrix K := by
  refine (eq_fornbergDiffMatrix_of_mulVec_pow
    (centeredDiffStencil_injective (K := K) 2 1) 2 ?_).symm
  intro m hm i
  rw [Fintype.card_fin] at hm
  have hm_lt : m < 3 := by simpa [centeredHalfWidth_two] using hm
  rw [Matrix.mulVec, dotProduct, sum_fin3_eq (by decide),
    show Polynomial.derivative^[2] (Polynomial.X ^ m : K[X]) =
      Polynomial.C ((m * (m - 1) : ℕ) : K) * Polynomial.X ^ (m - 2) by
      cases m with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp
        | succ m =>
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
            Polynomial.derivative_X_pow, Polynomial.derivative_mul, Polynomial.derivative_C,
            zero_mul, zero_add]
          rw [← mul_assoc, ← Polynomial.C_mul, ← Nat.cast_mul,
            show m + 1 + 1 - 1 - 1 = m + 1 + 1 - 2 by omega]]
  interval_cases m <;> fin_cases i <;>
    · simp only [uniform3Centered2Matrix_apply, centeredDiffStencil_apply, centeredHalfWidth_two]
      simp
      ring

/-- Exact weights `(-1/2, 0, 1/2)` for the three-point centered first derivative `(p, q) = (1, 1)`.
-/
theorem centeredFieldDiffWeights_one_one {K : Type*} [Field K] [CharZero K]
    (j : Fin (2 * centeredHalfWidth 1 1 + 1)) :
    centeredFieldDiffWeights K 1 1 j =
      match j with
      | 0 => -(1 : K) / 2
      | 1 => 0
      | 2 => (1 : K) / 2 := by
  rw [centeredFieldDiffWeights_apply, fornbergDiffMatrix_centered_one_one]
  fin_cases j <;> rfl

/-- Exact weights `(1, -2, 1)` for the three-point centered second derivative `(p, q) = (2, 1)`.
-/
theorem centeredFieldDiffWeights_two_one {K : Type*} [Field K] [CharZero K]
    (j : Fin (2 * centeredHalfWidth 2 1 + 1)) :
    centeredFieldDiffWeights K 2 1 j =
      match j with
      | 0 => 1
      | 1 => -2
      | 2 => 1 := by
  rw [centeredFieldDiffWeights_apply, fornbergDiffMatrix_centered_two_one]
  fin_cases j <;> rfl

/-- **Closed-form three-point centered first derivative**:
`centeredFunDiffOp 1 1 h u a = (2 * h)⁻¹ • (u (a + h) - u (a - h))`. -/
theorem centeredFunDiffOp_one_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (u : ℝ → E) (a : ℝ) :
    centeredFunDiffOp 1 1 h u a = (2 * h)⁻¹ • (u (a + h) - u (a - h)) := by
  rw [centeredFunDiffOp, sum_fin3_eq (by decide)]
  simp only [centeredFieldDiffWeights_one_one, centeredDiffStencil_apply, centeredHalfWidth_one,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_sub, sub_self, neg_one_mul, zero_mul,
    add_zero, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, zero_smul, zpow_neg, zpow_one,
    ← sub_eq_add_neg]
  rw [show (-(1 : ℝ) / 2) • u (a - h) + (1 / 2 : ℝ) • u (a + h) =
    (1 / 2 : ℝ) • (u (a + h) - u (a - h)) by
      rw [smul_sub, neg_div, neg_smul, add_comm, ← sub_eq_add_neg],
    smul_smul, show h⁻¹ * (1 / 2 : ℝ) = (2 * h)⁻¹ by
      by_cases hh : h = 0
      · subst hh; simp
      · field_simp [hh]]

/-- **Closed-form three-point centered second derivative**:
`centeredFunDiffOp 2 1 h u a = h ^ (-2 : ℤ) • (u (a + h) - (2 : ℝ) • u a + u (a - h))`. -/
theorem centeredFunDiffOp_two_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (u : ℝ → E) (a : ℝ) :
    centeredFunDiffOp 2 1 h u a =
      h ^ (-2 : ℤ) • (u (a + h) - (2 : ℝ) • u a + u (a - h)) := by
  rw [centeredFunDiffOp, sum_fin3_eq (by decide)]
  simp only [centeredFieldDiffWeights_two_one, centeredDiffStencil_apply, centeredHalfWidth_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_sub, sub_self, neg_one_mul, zero_mul,
    add_zero, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, one_smul, neg_smul]
  congr 1
  simp only [← sub_eq_add_neg]
  abel

/-- Exact leading error coefficient `centeredErrorCoeff 1 1 = 1 / 6`. -/
theorem centeredErrorCoeff_one_one : centeredErrorCoeff 1 1 = 1 / 6 := by
  rw [centeredErrorCoeff_def, sum_fin3_eq (by decide)]
  have hw0 : centeredFieldDiffWeights ℝ 1 1 ⟨0, by decide⟩ = -(1 : ℝ) / 2 :=
    centeredFieldDiffWeights_one_one ⟨0, by decide⟩
  have hw1 : centeredFieldDiffWeights ℝ 1 1 ⟨1, by decide⟩ = 0 :=
    centeredFieldDiffWeights_one_one ⟨1, by decide⟩
  have hw2 : centeredFieldDiffWeights ℝ 1 1 ⟨2, by decide⟩ = 1 / 2 :=
    centeredFieldDiffWeights_one_one ⟨2, by decide⟩
  rw [hw0, hw1, hw2]
  simp only [centeredDiffStencil_apply, centeredHalfWidth_one]
  simp [Nat.factorial]
  norm_num

/-- Exact leading error coefficient `centeredErrorCoeff 2 1 = 1 / 12`. -/
theorem centeredErrorCoeff_two_one : centeredErrorCoeff 2 1 = 1 / 12 := by
  rw [centeredErrorCoeff_def, sum_fin3_eq (by decide)]
  have hw0 : centeredFieldDiffWeights ℝ 2 1 ⟨0, by decide⟩ = 1 :=
    centeredFieldDiffWeights_two_one ⟨0, by decide⟩
  have hw1 : centeredFieldDiffWeights ℝ 2 1 ⟨1, by decide⟩ = -2 :=
    centeredFieldDiffWeights_two_one ⟨1, by decide⟩
  have hw2 : centeredFieldDiffWeights ℝ 2 1 ⟨2, by decide⟩ = 1 :=
    centeredFieldDiffWeights_two_one ⟨2, by decide⟩
  rw [hw0, hw1, hw2]
  simp only [centeredDiffStencil_apply, centeredHalfWidth_two]
  simp [Nat.factorial]
  norm_num

/-- Explicit second-order centered numerical flux:
`centeredNumFlux 1 U i = (1 / 2) • (U i + U (i + 1))`. -/
theorem centeredNumFlux_one {E : Type*} [AddCommGroup E] [Module ℝ E] (U : ℤ → E) (i : ℤ) :
    centeredNumFlux 1 U i = (1 / 2 : ℝ) • (U i + U (i + 1)) := by
  rw [centeredNumFlux, Fin.sum_univ_two]
  have hw0 : centeredNumFluxWeight 1 0 = 1 / 2 := by
    rw [centeredNumFluxWeight, Fin.sum_univ_three]
    have h0 : centeredDiffWeightOne 1 0 = -(1 : ℝ) / 2 :=
      centeredFieldDiffWeights_one_one (K := ℝ) ⟨0, by decide⟩
    simp [h0]
    norm_num
  have hw1 : centeredNumFluxWeight 1 1 = 1 / 2 := by
    rw [centeredNumFluxWeight, Fin.sum_univ_three]
    have h0 : centeredDiffWeightOne 1 0 = -(1 : ℝ) / 2 :=
      centeredFieldDiffWeights_one_one (K := ℝ) ⟨0, by decide⟩
    have h1 : centeredDiffWeightOne 1 1 = 0 :=
      centeredFieldDiffWeights_one_one (K := ℝ) ⟨1, by decide⟩
    simp [h0, h1]
    norm_num
  rw [hw0, hw1, ← smul_add]
  congr 1
  simp

/-- Sharpness and non-vacuity witness for `(p, q) = (1, 1)` on `u(x) = x ^ 3`: for every
`h ≠ 0` and `a : ℝ`, the discretization error equals `h ^ 2` identically (nonzero for `h ≠ 0`,
matching `centeredErrorCoeff 1 1 * u'''(a) * h ^ 2 = (1 / 6) * 6 * h ^ 2`). -/
theorem centeredFunDiffOp_one_one_cubic_error {h : ℝ} (hh : h ≠ 0) (a : ℝ) :
    centeredFunDiffOp 1 1 h (fun x : ℝ ↦ x ^ 3) a -
      iteratedDeriv 1 (fun x : ℝ ↦ x ^ 3) a = h ^ 2 := by
  rw [centeredFunDiffOp_one_one, iteratedDeriv_one]
  have hd : deriv (fun x : ℝ ↦ x ^ 3) a = 3 * a ^ 2 := by
    simp
  rw [hd, smul_eq_mul]
  field_simp [hh]
  ring

/-- Sharpness and non-vacuity witness for `(p, q) = (2, 1)` on `u(x) = x ^ 4`: for every
`h ≠ 0` and `a : ℝ`, the discretization error equals `2 * h ^ 2` identically (nonzero for
`h ≠ 0`, matching `centeredErrorCoeff 2 1 * u''''(a) * h ^ 2 = (1 / 12) * 24 * h ^ 2`). -/
theorem centeredFunDiffOp_two_one_quartic_error {h : ℝ} (hh : h ≠ 0) (a : ℝ) :
    centeredFunDiffOp 2 1 h (fun x : ℝ ↦ x ^ 4) a -
      iteratedDeriv 2 (fun x : ℝ ↦ x ^ 4) a = 2 * h ^ 2 := by
  rw [centeredFunDiffOp_two_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun x : ℝ ↦ x ^ 4) = fun x : ℝ ↦ 4 * x ^ 3 := by
    ext x
    simp
  have hd2 : deriv (fun x : ℝ ↦ 4 * x ^ 3) a = 12 * a ^ 2 := by
    simp
    ring
  rw [hd1, hd2, smul_eq_mul, zpow_neg, zpow_two]
  field_simp [hh]
  ring

end ClosedFormAndWitnesses

end NumericalAnalysis
