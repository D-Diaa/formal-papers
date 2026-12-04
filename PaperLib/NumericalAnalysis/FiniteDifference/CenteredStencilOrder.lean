module

public import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Centered Finite-Difference Stencils, Parity Superconvergence, and Banach-Space Accuracy Order

This module develops the algebraic and analytic accuracy theory of uniform `(2p + 1)`-point
centered finite-difference approximations to `k`-th order derivatives on real modules and Banach
spaces, following classical finite-difference theory (Fornberg 1988; Zorío, Baeza, and Mulet 2017;
Carrillo and Parés 2019).

## Main declarations

* `NumericalAnalysis.centeredCenter` and `NumericalAnalysis.centeredNodes`: central index and
  uniform symmetric nodes `x_j = j - p ∈ {-p, ..., p}`, with `NumericalAnalysis.centeredNodes_rev`
  and `NumericalAnalysis.centeredNodes_injective`.
* `NumericalAnalysis.centeredDiffWeight`: `k`-th order centered Fornberg weights at the stencil
  center, with `NumericalAnalysis.centeredDiffWeight_eq_zero_of_lt`,
  `NumericalAnalysis.centeredDiffWeight_rev`, `NumericalAnalysis.sum_centeredDiffWeight_mul_pow`,
  and superconvergence `NumericalAnalysis.sum_centeredDiffWeight_mul_pow_two_mul_add_one`.
* `NumericalAnalysis.centeredAccuracyOrder`: formal accuracy order
  `ω(p, k) = 2 * p - 2 * ((k - 1) / 2)`, with `NumericalAnalysis.add_centeredAccuracyOrder_eq`,
  `NumericalAnalysis.one_le_centeredAccuracyOrder`,
  `NumericalAnalysis.two_mul_add_two_sub_le_add_one_centeredAccuracyOrder`, and unified exactness
  `NumericalAnalysis.sum_centeredDiffWeight_mul_pow_of_lt`.
* `NumericalAnalysis.centeredStencilDeriv` and `NumericalAnalysis.centeredStencilDerivLinearMap`:
  step-scaled `k`-th order centered stencil operator on `Fin (2 * p + 1) → E`, with reflection
  invariance `NumericalAnalysis.centeredStencilDeriv_neg_step`, norm bound
  `NumericalAnalysis.norm_centeredStencilDeriv_le`, and vector polynomial exactness
  `NumericalAnalysis.centeredStencilDeriv_eq_iteratedDeriv_sum_pow_smul`.
* `NumericalAnalysis.centeredStencilDeriv_sub_iteratedDeriv_sub_leading_isLittleO`,
  `NumericalAnalysis.centeredStencilDeriv_sub_iteratedDeriv_isBigO`, and
  `NumericalAnalysis.centeredStencilDeriv_sub_iteratedDeriv_isBigO_of_div_le`: Peano expansion and
  `O(h ^ centeredAccuracyOrder p k)` accuracy on Banach spaces.
* `NumericalAnalysis.centeredStencilDeriv_one_one`,
  `NumericalAnalysis.centeredStencilDeriv_one_two`,
  `NumericalAnalysis.centeredStencilDeriv_one_one_cubic_sub_iteratedDeriv`, and
  `NumericalAnalysis.not_centeredStencilDeriv_one_one_cubic_isLittleO`: three-node closed forms and
  optimal `O(h ^ 2)` sharpness witnesses.
-/

@[expose] public section

open scoped Matrix Polynomial Topology

namespace NumericalAnalysis

/-! ### Centered Stencil Geometry -/

section CenteredGeometry

/-- The central index `p` of a `(2 * p + 1)`-point centered stencil `Fin (2 * p + 1)`. -/
def centeredCenter (p : ℕ) : Fin (2 * p + 1) := ⟨p, by omega⟩

/-- Definitional characterization of `NumericalAnalysis.centeredCenter`. -/
theorem centeredCenter_def (p : ℕ) : centeredCenter p = ⟨p, by omega⟩ := rfl

@[simp, grind =]
theorem val_centeredCenter (p : ℕ) : (centeredCenter p : ℕ) = p := rfl

/-- At half-width `0`, the central index of `Fin 1` is `0`. -/
theorem centeredCenter_zero : centeredCenter 0 = 0 := rfl

/-- At half-width `1`, the central index of `Fin 3` is `1`. -/
theorem centeredCenter_one : centeredCenter 1 = 1 := rfl

/-- The central index `centeredCenter p` is fixed under order-reversal `Fin.rev`. -/
@[simp, grind =]
theorem rev_centeredCenter (p : ℕ) : (centeredCenter p).rev = centeredCenter p := by
  ext; simp [Fin.val_rev]; omega

/-- The uniform integer-spaced centered stencil nodes `x_j = j - p ∈ {-p, ..., p}` indexed by
`j : Fin (2 * p + 1)`. -/
def centeredNodes (p : ℕ) (j : Fin (2 * p + 1)) : ℝ := (j : ℝ) - (p : ℝ)

/-- Definitional characterization of `NumericalAnalysis.centeredNodes`. -/
theorem centeredNodes_def (p : ℕ) :
    centeredNodes p = fun j : Fin (2 * p + 1) ↦ (j : ℝ) - (p : ℝ) := rfl

@[simp, grind =]
theorem centeredNodes_apply (p : ℕ) (j : Fin (2 * p + 1)) :
    centeredNodes p j = (j : ℝ) - (p : ℝ) := rfl

/-- The central node `centeredNodes p (centeredCenter p)` lies at the origin `0`. -/
@[grind =]
theorem centeredNodes_center (p : ℕ) : centeredNodes p (centeredCenter p) = 0 := by simp

/-- Reflection anti-symmetry of the centered stencil: reversing the index negates the node. -/
theorem centeredNodes_rev (p : ℕ) (j : Fin (2 * p + 1)) :
    centeredNodes p j.rev = -centeredNodes p j := by
  have hj : (j : ℕ) ≤ 2 * p := Nat.lt_succ_iff.mp j.isLt
  have hrev : (j.rev : ℕ) = 2 * p - (j : ℕ) := by rw [Fin.val_rev]; omega
  rw [centeredNodes_apply, centeredNodes_apply, hrev, Nat.cast_sub hj]
  push_cast; ring

/-- Precomposing `centeredNodes p` with `Fin.revPerm` scales the node vector by `-1`. -/
theorem centeredNodes_comp_revPerm (p : ℕ) :
    centeredNodes p ∘ ⇑Fin.revPerm = (-1 : ℝ) • centeredNodes p := by
  ext j
  simp only [Function.comp_apply, Fin.revPerm_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul]
  exact centeredNodes_rev p j

/-- The uniform centered stencil `centeredNodes p` is injective for every half-width `p`. -/
theorem centeredNodes_injective (p : ℕ) : Function.Injective (centeredNodes p) := by
  intro i j hij
  simp only [centeredNodes_apply, sub_left_inj, Nat.cast_inj] at hij
  exact Fin.ext hij

end CenteredGeometry

/-! ### Centered Finite-Difference Weights, Reflection Parity, and Superconvergence -/

section CenteredWeights

/-- The `k`-th order centered finite-difference weight at node `j : Fin (2 * p + 1)`, defined as
the central row entry `(centeredCenter p, j)` of `fornbergDiffMatrix (centeredNodes p) k`. -/
noncomputable def centeredDiffWeight (p k : ℕ) (j : Fin (2 * p + 1)) : ℝ :=
  fornbergDiffMatrix (centeredNodes p) k (centeredCenter p) j

/-- Definitional characterization of `NumericalAnalysis.centeredDiffWeight`. -/
theorem centeredDiffWeight_def (p k : ℕ) :
    centeredDiffWeight p k =
      fun j : Fin (2 * p + 1) ↦ fornbergDiffMatrix (centeredNodes p) k (centeredCenter p) j := rfl

theorem centeredDiffWeight_apply (p k : ℕ) (j : Fin (2 * p + 1)) :
    centeredDiffWeight p k j = fornbergDiffMatrix (centeredNodes p) k (centeredCenter p) j := rfl

/-- Centered finite-difference weights of derivative order `k > 2 * p` vanish identically. -/
theorem centeredDiffWeight_eq_zero_of_lt {p k : ℕ} (hk : 2 * p < k) (j : Fin (2 * p + 1)) :
    centeredDiffWeight p k j = 0 := by
  have hcard : Fintype.card (Fin (2 * p + 1)) ≤ k := by rw [Fintype.card_fin]; omega
  rw [centeredDiffWeight_apply,
    fornbergDiffMatrix_eq_zero_of_card_le (centeredNodes_injective p) hcard, Matrix.zero_apply]

/-- Reflection parity of centered finite-difference weights: reversing the stencil index multiplies
the `k`-th derivative weight by `(-1) ^ k`. -/
theorem centeredDiffWeight_rev (p k : ℕ) (j : Fin (2 * p + 1)) :
    centeredDiffWeight p k j.rev = (-1 : ℝ) ^ k * centeredDiffWeight p k j := by
  have hcomp := fornbergDiffMatrix_comp_equiv (centeredNodes p) Fin.revPerm k (centeredCenter p) j
  simp only [Fin.revPerm_apply, rev_centeredCenter] at hcomp
  rw [centeredNodes_comp_revPerm,
    fornbergDiffMatrix_smul (centeredNodes_injective p) (neg_ne_zero.mpr one_ne_zero) k,
    Matrix.smul_apply, smul_eq_mul, inv_neg, inv_one] at hcomp
  simpa only [centeredDiffWeight_apply] using hcomp.symm

/-- Zeroth-order centered weights sum to `1`. -/
theorem sum_centeredDiffWeight_zero (p : ℕ) :
    ∑ j : Fin (2 * p + 1), centeredDiffWeight p 0 j = 1 := by
  simpa only [centeredDiffWeight_apply] using
    fornbergDiffMatrix_row_sum_zero (centeredNodes_injective p) (centeredCenter p)

/-- Positive-order centered weights sum to `0`. -/
theorem sum_centeredDiffWeight_eq_zero_of_pos {p k : ℕ} (hk : 0 < k) :
    ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j = 0 := by
  simpa only [centeredDiffWeight_apply] using
    fornbergDiffMatrix_row_sum_pos (centeredNodes_injective p) hk (centeredCenter p)

private lemma iterate_derivative_X_pow_eval_zero :
    ∀ (k m : ℕ),
      (Polynomial.derivative^[k] (Polynomial.X ^ m : ℝ[X])).eval 0 =
        if m = k then (k.factorial : ℝ) else 0
  | 0, 0 => by simp
  | 0, m + 1 => by simp
  | k + 1, 0 => by
      have hzero : ∀ n : ℕ, Polynomial.derivative^[n] (0 : ℝ[X]) = 0 := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih, Polynomial.derivative_zero]
      rw [pow_zero, Function.iterate_succ_apply, Polynomial.derivative_one, hzero,
        Polynomial.eval_zero]
      simp
  | k + 1, m + 1 => by
      have hderiv :
          Polynomial.derivative (Polynomial.X ^ (m + 1) : ℝ[X]) =
            Polynomial.C ((m + 1 : ℕ) : ℝ) * Polynomial.X ^ m := by
        simp [Nat.cast_add, Nat.cast_one]
      have hsmul : ∀ (n : ℕ) (c : ℝ) (q : ℝ[X]),
          Polynomial.derivative^[n] (Polynomial.C c * q) =
            Polynomial.C c * Polynomial.derivative^[n] q := fun n c q ↦ by
        induction n generalizing q with
        | zero => rfl
        | succ n ih =>
            rw [Function.iterate_succ_apply, Polynomial.derivative_C_mul, ih,
              ← Function.iterate_succ_apply]
      rw [Function.iterate_succ_apply, hderiv, hsmul, Polynomial.eval_mul, Polynomial.eval_C,
        iterate_derivative_X_pow_eval_zero k m]
      by_cases hmk : m = k
      · subst hmk; simp [Nat.factorial_succ, mul_comm]
      · simp [hmk]

/-- **Monomial reproduction up to degree `2 * p`**: for every `m ≤ 2 * p`, contracting the `k`-th
centered weights with `(centeredNodes p j) ^ m` yields `k!` when `m = k` and `0` otherwise. -/
theorem sum_centeredDiffWeight_mul_pow {p k m : ℕ} (hm : m ≤ 2 * p) :
    ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j * (centeredNodes p j) ^ m =
      if m = k then (k.factorial : ℝ) else 0 := by
  have hdeg : (Polynomial.X ^ m : ℝ[X]).degree < Fintype.card (Fin (2 * p + 1)) := by
    rw [Polynomial.degree_X_pow, Fintype.card_fin]
    exact mod_cast (by omega : m < 2 * p + 1)
  have heval := fornbergDiffMatrix_mulVec_eval (centeredNodes_injective p) k (Polynomial.X ^ m)
    hdeg (centeredCenter p)
  simp only [Matrix.mulVec, dotProduct, Polynomial.eval_pow, Polynomial.eval_X,
    centeredNodes_center, iterate_derivative_X_pow_eval_zero] at heval
  simpa only [centeredDiffWeight_apply] using heval

/-- **Odd-moment annihilation for even-order derivatives**: when `k` is even and `m` is odd, the
`m`-th discrete moment of `centeredDiffWeight p k` vanishes for every half-width `p`. -/
theorem sum_centeredDiffWeight_mul_pow_eq_zero_of_even_of_odd {p k m : ℕ}
    (hk : Even k) (hm : Odd m) :
    ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j * (centeredNodes p j) ^ m = 0 := by
  set S : ℝ := ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j * (centeredNodes p j) ^ m
  have hrev :
      S = ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j.rev * (centeredNodes p j.rev) ^ m := by
    simpa [S] using (Equiv.sum_comp Fin.revPerm
      (fun j : Fin (2 * p + 1) ↦ centeredDiffWeight p k j * (centeredNodes p j) ^ m)).symm
  have hneg : S = -S := calc
    S = ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j.rev * (centeredNodes p j.rev) ^ m := hrev
    _ = ∑ j : Fin (2 * p + 1), -(centeredDiffWeight p k j * (centeredNodes p j) ^ m) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [centeredDiffWeight_rev, hk.neg_one_pow, one_mul, centeredNodes_rev, hm.neg_pow,
            mul_neg]
    _ = -S := by simp [S, Finset.sum_neg_distrib]
  linarith

/-- **Even-`k` parity superconvergence at `m = 2 * p + 1`**: when `k` is even, the `(2 * p + 1)`-th
monomial moment of `centeredDiffWeight p k` vanishes identically beyond degree `2 * p`. -/
theorem sum_centeredDiffWeight_mul_pow_two_mul_add_one {p k : ℕ} (hk : Even k) :
    ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j * (centeredNodes p j) ^ (2 * p + 1) = 0 :=
  sum_centeredDiffWeight_mul_pow_eq_zero_of_even_of_odd hk ⟨p, rfl⟩

end CenteredWeights

/-! ### Centered Accuracy Order and Unified Monomial Exactness -/

section AccuracyOrder

/-- The formal accuracy order `ω(p, k) = 2 * p - 2 * ((k - 1) / 2)` of the `(2 * p + 1)`-point
centered finite-difference stencil for the `k`-th derivative (`1 ≤ k ≤ 2 * p`). -/
def centeredAccuracyOrder (p k : ℕ) : ℕ := 2 * p - 2 * ((k - 1) / 2)

/-- Definitional characterization of `NumericalAnalysis.centeredAccuracyOrder`. -/
theorem centeredAccuracyOrder_def (p k : ℕ) :
    centeredAccuracyOrder p k = 2 * p - 2 * ((k - 1) / 2) := rfl

@[simp, grind =]
theorem centeredAccuracyOrder_apply (p k : ℕ) :
    centeredAccuracyOrder p k = 2 * p - 2 * ((k - 1) / 2) := rfl

private lemma le_two_mul_iff_add_one_div_two_le {k p : ℕ} : (k + 1) / 2 ≤ p ↔ k ≤ 2 * p := by
  omega

/-- The centered accuracy order `centeredAccuracyOrder p k` is always an even natural number. -/
theorem even_centeredAccuracyOrder (p k : ℕ) : Even (centeredAccuracyOrder p k) :=
  ⟨p - (k - 1) / 2, by simp; omega⟩

/-- **Parity formula for `k + centeredAccuracyOrder p k`**: for `1 ≤ k ≤ 2 * p`, the first
non-reproduced Taylor degree is `2 * p + 2` when `k` is even and `2 * p + 1` when `k` is odd. -/
theorem add_centeredAccuracyOrder_eq {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) :
    k + centeredAccuracyOrder p k = if Even k then 2 * p + 2 else 2 * p + 1 := by
  by_cases hk : Even k
  · rcases hk with ⟨m, rfl⟩
    simp only [Even.add_self, ↓reduceIte, centeredAccuracyOrder_apply]; omega
  · simp only [hk, ↓reduceIte, centeredAccuracyOrder_apply]
    rw [Nat.even_iff] at hk; omega

/-- Half-width formulation of `add_centeredAccuracyOrder_eq` under `(k + 1) / 2 ≤ p`. -/
theorem add_centeredAccuracyOrder_eq_of_div_le {p k : ℕ} (hk1 : 1 ≤ k) (hkp : (k + 1) / 2 ≤ p) :
    k + centeredAccuracyOrder p k = if Even k then 2 * p + 2 else 2 * p + 1 :=
  add_centeredAccuracyOrder_eq hk1 (le_two_mul_iff_add_one_div_two_le.mp hkp)

/-- Every centered stencil with `1 ≤ k ≤ 2 * p` achieves `2 ≤ centeredAccuracyOrder p k`. -/
theorem two_le_centeredAccuracyOrder {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) :
    2 ≤ centeredAccuracyOrder p k := by simp only [centeredAccuracyOrder_apply]; omega

/-- Positivity `1 ≤ centeredAccuracyOrder p k` for `1 ≤ k ≤ 2 * p`. -/
theorem one_le_centeredAccuracyOrder {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) :
    1 ≤ centeredAccuracyOrder p k :=
  Nat.one_le_of_lt (two_le_centeredAccuracyOrder hk1 hkp)

/-- Positivity `1 ≤ centeredAccuracyOrder p k` under `(k + 1) / 2 ≤ p`. -/
theorem one_le_centeredAccuracyOrder_of_div_le {p k : ℕ} (hk1 : 1 ≤ k) (hkp : (k + 1) / 2 ≤ p) :
    1 ≤ centeredAccuracyOrder p k :=
  one_le_centeredAccuracyOrder hk1 (le_two_mul_iff_add_one_div_two_le.mp hkp)

/-- Lower bound `2 * p + 1 ≤ k + centeredAccuracyOrder p k` for `1 ≤ k ≤ 2 * p`. -/
theorem two_mul_add_one_le_add_centeredAccuracyOrder {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) :
    2 * p + 1 ≤ k + centeredAccuracyOrder p k := by
  rw [add_centeredAccuracyOrder_eq hk1 hkp]; split_ifs <;> omega

/-- Subtracted lower bound `2 * p + 1 - k ≤ centeredAccuracyOrder p k` for `1 ≤ k ≤ 2 * p`. -/
theorem two_mul_add_one_sub_le_centeredAccuracyOrder {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) :
    2 * p + 1 - k ≤ centeredAccuracyOrder p k := by
  have h := two_mul_add_one_le_add_centeredAccuracyOrder hk1 hkp; omega

/-- Shifted regularity bound `2 * p + 2 ≤ (k + 1) + centeredAccuracyOrder p k` for
`1 ≤ k ≤ 2 * p`. -/
theorem two_mul_add_two_le_add_one_add_centeredAccuracyOrder {p k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) :
    2 * p + 2 ≤ (k + 1) + centeredAccuracyOrder p k := by
  have h := two_mul_add_one_le_add_centeredAccuracyOrder hk1 hkp; omega

/-- Subtracted shifted regularity bound `2 * p + 2 - k ≤ 1 + centeredAccuracyOrder p k` for
`1 ≤ k ≤ 2 * p`. -/
theorem two_mul_add_two_sub_le_add_one_centeredAccuracyOrder {p k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) :
    2 * p + 2 - k ≤ 1 + centeredAccuracyOrder p k := by
  have h := two_mul_add_two_le_add_one_add_centeredAccuracyOrder hk1 hkp; omega

/-- **Unified monomial exactness below `k + centeredAccuracyOrder p k`**: for `1 ≤ k ≤ 2 * p` and
`m < k + centeredAccuracyOrder p k`, the `m`-th monomial moment equals `k!` if `m = k` and `0`
otherwise. -/
theorem sum_centeredDiffWeight_mul_pow_of_lt {p k m : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p)
    (hm : m < k + centeredAccuracyOrder p k) :
    ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j * (centeredNodes p j) ^ m =
      if m = k then (k.factorial : ℝ) else 0 := by
  rcases le_or_gt m (2 * p) with hm_le | hm_gt
  · exact sum_centeredDiffWeight_mul_pow hm_le
  · rw [add_centeredAccuracyOrder_eq hk1 hkp] at hm
    by_cases hk : Even k
    · simp only [hk, ↓reduceIte] at hm
      have hm_eq : m = 2 * p + 1 := by omega
      subst hm_eq
      have hne : 2 * p + 1 ≠ k := by omega
      simp only [hne, ↓reduceIte]
      exact sum_centeredDiffWeight_mul_pow_two_mul_add_one hk
    · simp only [hk, ↓reduceIte] at hm; omega

end AccuracyOrder

/-! ### Scaled Centered Finite-Difference Operator on Real Modules -/

section AlgebraicOperator

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The step-scaled `k`-th order `(2 * p + 1)`-point centered finite-difference operator acting on
a vector of stencil values `v : Fin (2 * p + 1) → E` at grid spacing `h : ℝ`. -/
noncomputable def centeredStencilDeriv (p k : ℕ) (h : ℝ) (v : Fin (2 * p + 1) → E) : E :=
  (h ^ k)⁻¹ • ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j • v j

/-- Definitional characterization of `NumericalAnalysis.centeredStencilDeriv`. -/
theorem centeredStencilDeriv_def (p k : ℕ) (h : ℝ) (v : Fin (2 * p + 1) → E) :
    centeredStencilDeriv p k h v =
      (h ^ k)⁻¹ • ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j • v j := rfl

@[simp, grind =]
theorem centeredStencilDeriv_apply (p k : ℕ) (h : ℝ) (v : Fin (2 * p + 1) → E) :
    centeredStencilDeriv p k h v =
      (h ^ k)⁻¹ • ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j • v j := rfl

/-- Applying `centeredStencilDeriv` to the zero stencil vector returns `0`. -/
theorem centeredStencilDeriv_zero_vec (p k : ℕ) (h : ℝ) :
    centeredStencilDeriv p k h (0 : Fin (2 * p + 1) → E) = 0 := by simp

/-- At zero step `h = 0`, every positive-order centered stencil operator evaluates to `0`. -/
theorem centeredStencilDeriv_zero_step (p : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin (2 * p + 1) → E) : centeredStencilDeriv p k 0 v = 0 := by
  rw [centeredStencilDeriv_apply, zero_pow (Nat.ne_of_gt hk), inv_zero, zero_smul]

/-- Additivity of `centeredStencilDeriv` in the stencil vector. -/
theorem centeredStencilDeriv_add (p k : ℕ) (h : ℝ) (u v : Fin (2 * p + 1) → E) :
    centeredStencilDeriv p k h (u + v) =
      centeredStencilDeriv p k h u + centeredStencilDeriv p k h v := by
  simp [smul_add, Finset.sum_add_distrib]

/-- Negation invariance of `centeredStencilDeriv` in the stencil vector. -/
theorem centeredStencilDeriv_neg (p k : ℕ) (h : ℝ) (v : Fin (2 * p + 1) → E) :
    centeredStencilDeriv p k h (-v) = -centeredStencilDeriv p k h v := by
  simp [Finset.sum_neg_distrib]

/-- Subtraction linearity of `centeredStencilDeriv` in the stencil vector. -/
theorem centeredStencilDeriv_sub (p k : ℕ) (h : ℝ) (u v : Fin (2 * p + 1) → E) :
    centeredStencilDeriv p k h (u - v) =
      centeredStencilDeriv p k h u - centeredStencilDeriv p k h v := by
  rw [sub_eq_add_neg, centeredStencilDeriv_add, centeredStencilDeriv_neg, ← sub_eq_add_neg]

/-- Real scalar homogeneity of `centeredStencilDeriv` in the stencil vector. -/
theorem centeredStencilDeriv_smul (p k : ℕ) (h c : ℝ) (v : Fin (2 * p + 1) → E) :
    centeredStencilDeriv p k h (c • v) = c • centeredStencilDeriv p k h v := by
  simp only [centeredStencilDeriv_apply, Pi.smul_apply]
  have hsum :
      (∑ j : Fin (2 * p + 1), centeredDiffWeight p k j • (c • v j)) =
        c • ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j • v j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
  rw [hsum, smul_comm]

/-- Finite-sum linearity of `centeredStencilDeriv` over an arbitrary index finset. -/
theorem centeredStencilDeriv_sum {ι : Type*} (s : Finset ι) (p k : ℕ) (h : ℝ)
    (f : ι → Fin (2 * p + 1) → E) :
    centeredStencilDeriv p k h (fun j ↦ ∑ i ∈ s, f i j) =
      ∑ i ∈ s, centeredStencilDeriv p k h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfn : (fun j ↦ ∑ i ∈ insert a s, f i j) = f a + fun j ↦ ∑ i ∈ s, f i j :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [hfn, centeredStencilDeriv_add, ih, Finset.sum_insert ha]

/-- Evaluating `centeredStencilDeriv` on a scalar profile `u : Fin (2 * p + 1) → ℝ` tensored with a
fixed vector `e : E` contracts `u` with `centeredDiffWeight p k`. -/
theorem centeredStencilDeriv_smul_const (p k : ℕ) (h : ℝ) (u : Fin (2 * p + 1) → ℝ) (e : E) :
    centeredStencilDeriv p k h (fun j ↦ u j • e) =
      ((h ^ k)⁻¹ * ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j * u j) • e := by
  rw [centeredStencilDeriv_apply, mul_smul, Finset.sum_smul]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (mul_smul _ _ _).symm

/-- Bundled `ℝ`-linear map version of `NumericalAnalysis.centeredStencilDeriv`. -/
noncomputable def centeredStencilDerivLinearMap (p k : ℕ) (h : ℝ) :
    (Fin (2 * p + 1) → E) →ₗ[ℝ] E where
  toFun := centeredStencilDeriv p k h
  map_add' := centeredStencilDeriv_add p k h
  map_smul' c v := by rw [RingHom.id_apply]; exact centeredStencilDeriv_smul p k h c v

/-- Definitional characterization of `NumericalAnalysis.centeredStencilDerivLinearMap`. -/
theorem centeredStencilDerivLinearMap_def (p k : ℕ) (h : ℝ) :
    (centeredStencilDerivLinearMap p k h : (Fin (2 * p + 1) → E) →ₗ[ℝ] E) =
      { toFun := centeredStencilDeriv p k h
        map_add' := centeredStencilDeriv_add p k h
        map_smul' := fun c v ↦ by
          rw [RingHom.id_apply]; exact centeredStencilDeriv_smul p k h c v } := rfl

@[simp, grind =]
theorem centeredStencilDerivLinearMap_apply (p k : ℕ) (h : ℝ) (v : Fin (2 * p + 1) → E) :
    centeredStencilDerivLinearMap p k h v = centeredStencilDeriv p k h v := rfl

/-- Every `ℝ`-linear map `L : E →ₗ[ℝ] F` commutes with `centeredStencilDeriv`. -/
theorem linearMap_centeredStencilDeriv (L : E →ₗ[ℝ] F) (p k : ℕ) (h : ℝ)
    (v : Fin (2 * p + 1) → E) :
    L (centeredStencilDeriv p k h v) = centeredStencilDeriv p k h (fun j ↦ L (v j)) := by
  simp [centeredStencilDeriv_apply, map_sum]

/-- Every continuous `ℝ`-linear map `L : E →L[ℝ] F` commutes with `centeredStencilDeriv`. -/
theorem continuousLinearMap_centeredStencilDeriv [TopologicalSpace E] [TopologicalSpace F]
    (L : E →L[ℝ] F) (p k : ℕ) (h : ℝ) (v : Fin (2 * p + 1) → E) :
    L (centeredStencilDeriv p k h v) = centeredStencilDeriv p k h (fun j ↦ L (v j)) :=
  linearMap_centeredStencilDeriv L.toLinearMap p k h v

/-- High-order vanishing: for `2 * p < k`, `centeredStencilDeriv p k h` vanishes identically. -/
theorem centeredStencilDeriv_eq_zero_of_lt {p k : ℕ} (hk : 2 * p < k) (h : ℝ)
    (v : Fin (2 * p + 1) → E) : centeredStencilDeriv p k h v = 0 := by
  simp [centeredStencilDeriv_apply, centeredDiffWeight_eq_zero_of_lt hk]

/-- **Step-reflection invariance**: negating the grid step `h ↦ -h` while reversing the stencil
vector `j ↦ v j.rev` leaves `centeredStencilDeriv p k` unchanged for all `p, k : ℕ` and `h : ℝ`. -/
theorem centeredStencilDeriv_neg_step (p k : ℕ) (h : ℝ) (v : Fin (2 * p + 1) → E) :
    centeredStencilDeriv p k (-h) (fun j ↦ v j.rev) = centeredStencilDeriv p k h v := by
  rw [centeredStencilDeriv_apply, centeredStencilDeriv_apply]
  have hrev :
      (∑ j : Fin (2 * p + 1), centeredDiffWeight p k j • v j.rev) =
        (-1 : ℝ) ^ k • ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j • v j := calc
    (∑ j : Fin (2 * p + 1), centeredDiffWeight p k j • v j.rev)
        = ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j.rev • v j := by
          simpa using Equiv.sum_comp Fin.revPerm
            (fun j : Fin (2 * p + 1) ↦ centeredDiffWeight p k j.rev • v j)
    _ = ∑ j : Fin (2 * p + 1), ((-1 : ℝ) ^ k * centeredDiffWeight p k j) • v j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [centeredDiffWeight_rev]
    _ = (-1 : ℝ) ^ k • ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j • v j := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ mul_smul _ _ _
  have hpow : ((-h) ^ k)⁻¹ = (-1 : ℝ) ^ k * (h ^ k)⁻¹ := by
    rw [neg_eq_neg_one_mul, mul_pow, mul_inv, ← inv_pow, inv_neg, inv_one]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [hrev, hpow, smul_smul]
  congr 1
  calc
    (-1 : ℝ) ^ k * (h ^ k)⁻¹ * (-1 : ℝ) ^ k
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (h ^ k)⁻¹ := by ring
    _ = (h ^ k)⁻¹ := by rw [hsign, one_mul]

/-- **Algebraic polynomial exactness on `E`-valued polynomials**: for `1 ≤ k ≤ 2 * p`, `h ≠ 0`, and
`d < k + centeredAccuracyOrder p k`, `centeredStencilDeriv p k h` on
`y(t) = ∑ m ∈ Finset.range (d + 1), (t - t₀) ^ m • c m` yields `k! • c k` if `k ≤ d` else `0`. -/
theorem centeredStencilDeriv_sum_pow_smul {p k d : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p)
    (hd : d < k + centeredAccuracyOrder p k) {h : ℝ} (hh : h ≠ 0) (t₀ : ℝ) (c : ℕ → E) :
    centeredStencilDeriv p k h
        (fun j ↦ ∑ m ∈ Finset.range (d + 1),
          ((t₀ + centeredNodes p j * h) - t₀) ^ m • c m) =
      if k ≤ d then (k.factorial : ℝ) • c k else 0 := by
  rw [centeredStencilDeriv_sum]
  have hterm : ∀ m ∈ Finset.range (d + 1),
      centeredStencilDeriv p k h (fun j ↦ ((t₀ + centeredNodes p j * h) - t₀) ^ m • c m) =
        if m = k then (k.factorial : ℝ) • c k else 0 := by
    intro m hm
    have hm_lt : m < k + centeredAccuracyOrder p k :=
      lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hd
    have hsub : (fun j : Fin (2 * p + 1) ↦ ((t₀ + centeredNodes p j * h) - t₀) ^ m • c m) =
        fun j : Fin (2 * p + 1) ↦ (h ^ m * (centeredNodes p j) ^ m) • c m := by
      ext j; rw [add_sub_cancel_left, mul_pow, mul_comm]
    rw [hsub, centeredStencilDeriv_smul_const]
    have hpull :
        (∑ j : Fin (2 * p + 1), centeredDiffWeight p k j * (h ^ m * (centeredNodes p j) ^ m)) =
          h ^ m * ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j * (centeredNodes p j) ^ m := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull, sum_centeredDiffWeight_mul_pow_of_lt hk1 hkp hm_lt]
    by_cases hmk : m = k
    · subst hmk
      simp only [↓reduceIte, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hh), one_mul]
    · simp [hmk]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkd : k ≤ d
  · simp only [hkd, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk; simp [hmk]
    · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd)) hk
  · simp only [hkd, ↓reduceIte]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmk : m ≠ k := by have := Finset.mem_range.mp hm; omega
    simp [hmk]

end AlgebraicOperator

/-! ### Banach-Space Norm Bound, Analytic Polynomial Exactness, and Taylor Accuracy -/

section BanachAccuracy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Operator norm bound for `centeredStencilDeriv p k h` in terms of `|h|⁻¹ ^ k` and the
`|centeredDiffWeight p k j|`-weighted nodal norms. -/
theorem norm_centeredStencilDeriv_le (p k : ℕ) (h : ℝ) (v : Fin (2 * p + 1) → E) :
    ‖centeredStencilDeriv p k h v‖ ≤
      |h|⁻¹ ^ k * ∑ j : Fin (2 * p + 1), |centeredDiffWeight p k j| * ‖v j‖ := by
  rw [centeredStencilDeriv_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_pow, ← inv_pow]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le Finset.univ _).trans ?_)
    (pow_nonneg (inv_nonneg.mpr (abs_nonneg h)) k)
  exact Finset.sum_le_sum fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]

private lemma iteratedDeriv_sub_const_pow_smul (k m : ℕ) (t₀ : ℝ) (e : E) :
    iteratedDeriv k (fun t : ℝ ↦ (t - t₀) ^ m • e) t₀ =
      if m = k then (k.factorial : ℝ) • e else 0 := by
  have hcont : ContDiffAt ℝ k (fun t : ℝ ↦ (t - t₀) ^ m) t₀ := by fun_prop
  have hsmul : iteratedDeriv k (fun t : ℝ ↦ (t - t₀) ^ m • e) t₀ =
      iteratedDeriv k (fun t : ℝ ↦ (t - t₀) ^ m) t₀ • e := by
    simpa only [iteratedDerivWithin_univ] using
      iteratedDerivWithin_smul_const (Set.mem_univ t₀) uniqueDiffOn_univ hcont.contDiffWithinAt e
  have hpoly : (fun t : ℝ ↦ (t - t₀) ^ m) =
      fun t : ℝ ↦ ((Polynomial.X - Polynomial.C t₀) ^ m : ℝ[X]).eval t := by ext t; simp
  rw [hsmul, hpoly, iteratedDeriv_polynomial_eval]
  have hcomp : ∀ (r : ℕ) (q : ℝ[X]),
      Polynomial.derivative^[r] (q.comp (Polynomial.X - Polynomial.C t₀)) =
        (Polynomial.derivative^[r] q).comp (Polynomial.X - Polynomial.C t₀) := fun r q ↦ by
    induction r generalizing q with
    | zero => rfl
    | succ r ih =>
        rw [Function.iterate_succ_apply, Polynomial.derivative_comp, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, ih,
          ← Function.iterate_succ_apply]
  have hX : ((Polynomial.X - Polynomial.C t₀) ^ m : ℝ[X]) =
      (Polynomial.X ^ m : ℝ[X]).comp (Polynomial.X - Polynomial.C t₀) := by simp
  rw [hX, hcomp, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, iterate_derivative_X_pow_eval_zero]
  split_ifs <;> simp

/-- **Analytic polynomial exactness on `E`-valued polynomials**: for `1 ≤ k ≤ 2 * p`, `h ≠ 0`, and
every polynomial `y(t) = ∑ m ∈ Finset.range (d + 1), (t - t₀) ^ m • c m` of degree
`d < k + centeredAccuracyOrder p k`, `centeredStencilDeriv p k h` equals `iteratedDeriv k y t₀`. -/
theorem centeredStencilDeriv_eq_iteratedDeriv_sum_pow_smul {p k d : ℕ}
    (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) (hd : d < k + centeredAccuracyOrder p k)
    {h : ℝ} (hh : h ≠ 0) (t₀ : ℝ) (c : ℕ → E) :
    centeredStencilDeriv p k h
        (fun j ↦ ∑ m ∈ Finset.range (d + 1),
          ((t₀ + centeredNodes p j * h) - t₀) ^ m • c m) =
      iteratedDeriv k (fun t : ℝ ↦ ∑ m ∈ Finset.range (d + 1), (t - t₀) ^ m • c m) t₀ := by
  rw [centeredStencilDeriv_sum_pow_smul hk1 hkp hd hh t₀ c]
  have hsum :
      iteratedDeriv k (fun t : ℝ ↦ ∑ m ∈ Finset.range (d + 1), (t - t₀) ^ m • c m) t₀ =
        ∑ m ∈ Finset.range (d + 1), iteratedDeriv k (fun t ↦ (t - t₀) ^ m • c m) t₀ := by
    simpa only [iteratedDerivWithin_univ] using
      iteratedDerivWithin_fun_sum (Set.mem_univ t₀) uniqueDiffOn_univ
        (fun m _ ↦ (by fun_prop :
          ContDiffAt ℝ k (fun t : ℝ ↦ (t - t₀) ^ m • c m) t₀).contDiffWithinAt)
  rw [hsum]; simp_rw [iteratedDeriv_sub_const_pow_smul]
  by_cases hkd : k ≤ d
  · simp only [hkd, ↓reduceIte]
    symm
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk; simp [hmk]
    · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd)) hk
  · simp only [hkd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmk : m ≠ k := by have := Finset.mem_range.mp hm; omega
    simp [hmk]

/-- **Peano asymptotic truncation-error expansion for centered stencils on Banach spaces**
(Zorío, Baeza, and Mulet 2017; Carrillo and Parés 2019): if `y : ℝ → E` is
`C ^ (k + centeredAccuracyOrder p k)` at `t₀` with `1 ≤ k ≤ 2 * p`, subtracting
`iteratedDeriv k y t₀` and the leading `h ^ centeredAccuracyOrder p k` Taylor moment from
`centeredStencilDeriv p k h` leaves a `o(h ^ centeredAccuracyOrder p k)` remainder on `𝓝[≠] 0`. -/
theorem centeredStencilDeriv_sub_iteratedDeriv_sub_leading_isLittleO
    {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) {y : ℝ → E} {t₀ : ℝ}
    (hy : ContDiffAt ℝ (k + centeredAccuracyOrder p k : ℕ) y t₀) :
    (fun h : ℝ ↦
      centeredStencilDeriv p k h (fun j ↦ y (t₀ + centeredNodes p j * h)) -
        iteratedDeriv k y t₀ -
        h ^ centeredAccuracyOrder p k •
          ((((k + centeredAccuracyOrder p k).factorial : ℝ)⁻¹ *
              ∑ j : Fin (2 * p + 1),
                centeredDiffWeight p k j *
                  (centeredNodes p j) ^ (k + centeredAccuracyOrder p k)) •
            iteratedDeriv (k + centeredAccuracyOrder p k) y t₀))
      =o[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ centeredAccuracyOrder p k := by
  set ω := centeredAccuracyOrder p k
  set N := k + ω
  have hω1 : 1 ≤ ω := one_le_centeredAccuracyOrder hk1 hkp
  have hN1 : 1 ≤ N := by omega
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hy.eventually (by simp))
  set s : Set ℝ := Metric.ball t₀ r
  have hs_open : IsOpen s := Metric.isOpen_ball
  have ht₀ : t₀ ∈ s := Metric.mem_ball_self hr
  have hs_unique : UniqueDiffOn ℝ s := hs_open.uniqueDiffOn
  have hy_on : ContDiffOn ℝ N y s := fun x hx ↦ (hball x hx).contDiffWithinAt
  have htaylor_o := taylor_isLittleO (convex_ball t₀ r) ht₀ hy_on
  rw [nhdsWithin_eq_nhds.mpr (hs_open.mem_nhds ht₀)] at htaylor_o
  set R : ℝ → E := fun x ↦ y x - taylorWithinEval y N s t₀ x
  have hR_node : ∀ j : Fin (2 * p + 1),
      (fun h : ℝ ↦ centeredDiffWeight p k j • R (t₀ + centeredNodes p j * h))
        =o[𝓝 (0 : ℝ)] fun h : ℝ ↦ h ^ N := by
    intro j
    have hcont : Continuous (fun h : ℝ ↦ t₀ + centeredNodes p j * h) := by fun_prop
    have htend : Filter.Tendsto (fun h : ℝ ↦ t₀ + centeredNodes p j * h) (𝓝 0) (𝓝 t₀) := by
      simpa using hcont.tendsto 0
    have hcomp := htaylor_o.comp_tendsto htend
    have hbig : (fun h : ℝ ↦ ((t₀ + centeredNodes p j * h) - t₀) ^ N) =O[𝓝 (0 : ℝ)]
        fun h : ℝ ↦ h ^ N := by
      have hpow : (fun h : ℝ ↦ ((t₀ + centeredNodes p j * h) - t₀) ^ N) =
          fun h : ℝ ↦ (centeredNodes p j) ^ N * h ^ N := by
        ext h; rw [add_sub_cancel_left, mul_pow]
      rw [hpow]; exact (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ N) (𝓝 0)).const_mul_left _
    exact (hcomp.trans_isBigO hbig).const_smul_left (centeredDiffWeight p k j)
  have hR_sum :
      (fun h : ℝ ↦
        ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j • R (t₀ + centeredNodes p j * h))
        =o[𝓝 (0 : ℝ)] fun h : ℝ ↦ h ^ N :=
    (Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset (Fin (2 * p + 1))))
      fun j _ ↦ hR_node j).congr'
      (Filter.Eventually.of_forall fun h ↦ Finset.sum_apply h Finset.univ _)
      Filter.EventuallyEq.rfl
  have hR_scaled :
      (fun h : ℝ ↦ centeredStencilDeriv p k h (fun j ↦ R (t₀ + centeredNodes p j * h)))
        =o[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ ω := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [(Asymptotics.isLittleO_iff.mp hR_sum hc).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with h hh hh_ne
    have hhk_ne : ‖h ^ k‖ ≠ 0 := norm_ne_zero_iff.mpr (pow_ne_zero k hh_ne)
    rw [centeredStencilDeriv_apply, norm_smul, norm_inv]
    calc
      ‖h ^ k‖⁻¹ *
          ‖∑ j : Fin (2 * p + 1), centeredDiffWeight p k j • R (t₀ + centeredNodes p j * h)‖
          ≤ ‖h ^ k‖⁻¹ * (c * ‖h ^ N‖) :=
            mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (norm_nonneg _))
      _ = ‖h ^ k‖⁻¹ * (c * (‖h ^ k‖ * ‖h ^ ω‖)) := by
            rw [show N = k + ω from rfl, pow_add, norm_mul]
      _ = c * ‖h ^ ω‖ := by
            rw [← mul_assoc, mul_comm ‖h ^ k‖⁻¹ c, mul_assoc, inv_mul_cancel_left₀ hhk_ne]
  refine hR_scaled.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h hh_ne
  have hh_ne' : h ≠ 0 := hh_ne
  let PVec : Fin (2 * p + 1) → E := fun j ↦
    ∑ m ∈ Finset.range ((N - 1) + 1),
      ((t₀ + centeredNodes p j * h) - t₀) ^ m • ((m.factorial : ℝ)⁻¹ • iteratedDeriv m y t₀)
  let LVec : Fin (2 * p + 1) → E := fun j ↦
    ((N.factorial : ℝ)⁻¹ * (centeredNodes p j * h) ^ N) • iteratedDeriv N y t₀
  let RVec : Fin (2 * p + 1) → E := fun j ↦ R (t₀ + centeredNodes p j * h)
  have hfun : (fun j : Fin (2 * p + 1) ↦ y (t₀ + centeredNodes p j * h)) = PVec + LVec + RVec := by
    ext j
    have hsplit : taylorWithinEval y N s t₀ (t₀ + centeredNodes p j * h) = PVec j + LVec j := by
      dsimp only [PVec, LVec]
      rw [taylor_within_apply, Finset.sum_range_succ, Nat.sub_add_cancel hN1]
      congr 1
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_le : m ≤ N := le_of_lt (Finset.mem_range.mp hm)
        rw [iteratedDerivWithin_eq_iteratedDeriv hs_unique (hy.of_le (mod_cast hm_le)) ht₀,
          mul_comm ((m.factorial : ℝ)⁻¹), mul_smul]
      · rw [iteratedDerivWithin_eq_iteratedDeriv hs_unique hy ht₀, add_sub_cancel_left]
    simp only [Pi.add_apply, RVec, R]
    rw [hsplit]; abel
  have hpoly : centeredStencilDeriv p k h PVec = iteratedDeriv k y t₀ := by
    have hd : N - 1 < k + centeredAccuracyOrder p k := by omega
    have hkd : k ≤ N - 1 := by omega
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    dsimp only [PVec]
    rw [centeredStencilDeriv_sum_pow_smul hk1 hkp hd hh_ne' t₀]
    simp only [hkd, ↓reduceIte, smul_smul, mul_inv_cancel₀ hfac, one_smul]
  have hlead : centeredStencilDeriv p k h LVec =
      h ^ ω • (((N.factorial : ℝ)⁻¹ *
        ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j * (centeredNodes p j) ^ N) •
        iteratedDeriv N y t₀) := by
    dsimp only [LVec]
    rw [centeredStencilDeriv_smul_const, smul_smul]
    congr 1
    have hpull : (∑ j : Fin (2 * p + 1),
          centeredDiffWeight p k j * ((N.factorial : ℝ)⁻¹ * (centeredNodes p j * h) ^ N)) =
        h ^ N * ((N.factorial : ℝ)⁻¹ *
          ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j * (centeredNodes p j) ^ N) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
    rw [hpull, ← mul_assoc, show N = k + ω from rfl, pow_add,
      inv_mul_cancel_left₀ (pow_ne_zero k hh_ne')]
  change centeredStencilDeriv p k h RVec = _
  rw [hfun, centeredStencilDeriv_add, centeredStencilDeriv_add, hpoly, hlead]
  abel

/-- **Carrillo–Parés / Zorío–Baeza–Mulet Banach-space accuracy theorem**: for `1 ≤ k ≤ 2 * p` and
any Banach-space-valued function `y : ℝ → E` that is `C ^ (k + centeredAccuracyOrder p k)` at `t₀`,
the `(2 * p + 1)`-point centered finite-difference approximation to the `k`-th derivative achieves
order `O(h ^ centeredAccuracyOrder p k)` as `h → 0` (`h ≠ 0`). -/
theorem centeredStencilDeriv_sub_iteratedDeriv_isBigO
    {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) {y : ℝ → E} {t₀ : ℝ}
    (hy : ContDiffAt ℝ (k + centeredAccuracyOrder p k : ℕ) y t₀) :
    (fun h : ℝ ↦
      centeredStencilDeriv p k h (fun j ↦ y (t₀ + centeredNodes p j * h)) -
        iteratedDeriv k y t₀)
      =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ centeredAccuracyOrder p k := by
  let v₀ : E :=
    ((((k + centeredAccuracyOrder p k).factorial : ℝ)⁻¹ *
        ∑ j : Fin (2 * p + 1),
          centeredDiffWeight p k j *
            (centeredNodes p j) ^ (k + centeredAccuracyOrder p k)) •
      iteratedDeriv (k + centeredAccuracyOrder p k) y t₀)
  have ho := (centeredStencilDeriv_sub_iteratedDeriv_sub_leading_isLittleO hk1 hkp hy).isBigO
  have hlead :
      (fun h : ℝ ↦ h ^ centeredAccuracyOrder p k • v₀)
        =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ centeredAccuracyOrder p k :=
    Asymptotics.isBigO_iff.mpr ⟨‖v₀‖, Filter.Eventually.of_forall fun h ↦ by
      rw [norm_smul, mul_comm]⟩
  simpa only [v₀, sub_add_cancel] using ho.add hlead

/-- Half-width formulation of `centeredStencilDeriv_sub_iteratedDeriv_isBigO` under
`(k + 1) / 2 ≤ p`. -/
theorem centeredStencilDeriv_sub_iteratedDeriv_isBigO_of_div_le
    {p k : ℕ} (hk1 : 1 ≤ k) (hkp : (k + 1) / 2 ≤ p) {y : ℝ → E} {t₀ : ℝ}
    (hy : ContDiffAt ℝ (k + centeredAccuracyOrder p k : ℕ) y t₀) :
    (fun h : ℝ ↦
      centeredStencilDeriv p k h (fun j ↦ y (t₀ + centeredNodes p j * h)) -
        iteratedDeriv k y t₀)
      =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ centeredAccuracyOrder p k :=
  centeredStencilDeriv_sub_iteratedDeriv_isBigO hk1
    (le_two_mul_iff_add_one_div_two_le.mp hkp) hy

end BanachAccuracy

/-! ### Three-Node Closed Forms and Sharpness Witnesses -/

section ThreeNodeClosedFormsAndSharpness

private lemma three_node_moment_system (k : ℕ) :
    centeredDiffWeight 1 k 0 + centeredDiffWeight 1 k 1 + centeredDiffWeight 1 k 2 =
        (if 0 = k then (k.factorial : ℝ) else 0) ∧
      -centeredDiffWeight 1 k 0 + centeredDiffWeight 1 k 2 =
        (if 1 = k then (k.factorial : ℝ) else 0) ∧
      centeredDiffWeight 1 k 0 + centeredDiffWeight 1 k 2 =
        (if 2 = k then (k.factorial : ℝ) else 0) := by
  have hm0 := sum_centeredDiffWeight_mul_pow (p := 1) (k := k) (m := 0) (by omega)
  have hm1 := sum_centeredDiffWeight_mul_pow (p := 1) (k := k) (m := 1) (by omega)
  have hm2 := sum_centeredDiffWeight_mul_pow (p := 1) (k := k) (m := 2) (by omega)
  rw [Fin.sum_univ_three] at hm0 hm1 hm2
  simp only [centeredNodes_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat] at hm0 hm1 hm2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Explicit weight `centeredDiffWeight 1 1 0 = -1 / 2` on the three-node centered stencil. -/
theorem centeredDiffWeight_one_one_zero : centeredDiffWeight 1 1 0 = -1 / 2 := by
  obtain ⟨_, h1, h2⟩ := three_node_moment_system 1; norm_num at h1 h2; linarith

/-- Explicit weight `centeredDiffWeight 1 1 1 = 0` on the three-node centered stencil. -/
theorem centeredDiffWeight_one_one_one : centeredDiffWeight 1 1 1 = 0 := by
  obtain ⟨h0, h1, h2⟩ := three_node_moment_system 1; norm_num at h0 h1 h2; linarith

/-- Explicit weight `centeredDiffWeight 1 1 2 = 1 / 2` on the three-node centered stencil. -/
theorem centeredDiffWeight_one_one_two : centeredDiffWeight 1 1 2 = 1 / 2 := by
  obtain ⟨_, h1, h2⟩ := three_node_moment_system 1; norm_num at h1 h2; linarith

/-- Explicit weight `centeredDiffWeight 1 2 0 = 1` on the three-node centered stencil. -/
theorem centeredDiffWeight_one_two_zero : centeredDiffWeight 1 2 0 = 1 := by
  obtain ⟨_, h1, h2⟩ := three_node_moment_system 2; norm_num at h1 h2; linarith

/-- Explicit weight `centeredDiffWeight 1 2 1 = -2` on the three-node centered stencil. -/
theorem centeredDiffWeight_one_two_one : centeredDiffWeight 1 2 1 = -2 := by
  obtain ⟨h0, h1, h2⟩ := three_node_moment_system 2; norm_num at h0 h1 h2; linarith

/-- Explicit weight `centeredDiffWeight 1 2 2 = 1` on the three-node centered stencil. -/
theorem centeredDiffWeight_one_two_two : centeredDiffWeight 1 2 2 = 1 := by
  obtain ⟨_, h1, h2⟩ := three_node_moment_system 2; norm_num at h1 h2; linarith

/-- **Three-node first-derivative closed form**: for `p = 1, k = 1`, `centeredStencilDeriv 1 1 h v`
equals the classical central difference quotient `(2 * h)⁻¹ • (v 2 - v 0)`. -/
theorem centeredStencilDeriv_one_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (v : Fin 3 → E) :
    centeredStencilDeriv 1 1 h v = (2 * h)⁻¹ • (v 2 - v 0) := by
  rw [centeredStencilDeriv_apply, Fin.sum_univ_three, centeredDiffWeight_one_one_zero,
    centeredDiffWeight_one_one_one, centeredDiffWeight_one_one_two, pow_one, zero_smul, add_zero,
    mul_inv, smul_sub]
  module

/-- **Three-node second-derivative closed form**: for `p = 1, k = 2`,
`centeredStencilDeriv 1 2 h v` equals `(h ^ 2)⁻¹ • (v 2 - 2 • v 1 + v 0)`. -/
theorem centeredStencilDeriv_one_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (v : Fin 3 → E) :
    centeredStencilDeriv 1 2 h v = (h ^ 2)⁻¹ • (v 2 - (2 : ℝ) • v 1 + v 0) := by
  rw [centeredStencilDeriv_apply, Fin.sum_univ_three, centeredDiffWeight_one_two_zero,
    centeredDiffWeight_one_two_one, centeredDiffWeight_one_two_two]
  congr 1; module

/-- **Cubic sharpness witness for `p = 1, k = 1` (`centeredAccuracyOrder 1 1 = 2`)**: on
`y(t) = t ^ 3` at `t₀ = 0`, the truncation error equals `h ^ 2` for every `h : ℝ`. -/
theorem centeredStencilDeriv_one_one_cubic_sub_iteratedDeriv (h : ℝ) :
    centeredStencilDeriv 1 1 h (fun j ↦ (centeredNodes 1 j * h) ^ 3) -
      iteratedDeriv 1 (fun t : ℝ ↦ t ^ 3) 0 = h ^ 2 := by
  have hderiv : iteratedDeriv 1 (fun t : ℝ ↦ t ^ 3) 0 = 0 := by
    rw [iteratedDeriv_one, deriv_pow_field]; norm_num
  rw [hderiv, sub_zero, centeredStencilDeriv_one_one]
  simp only [centeredNodes_apply, Fin.val_zero, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, smul_eq_mul]
  rcases eq_or_ne h 0 with rfl | hh
  · norm_num
  · field_simp [hh]; ring

private lemma not_pow_isLittleO_self (n : ℕ) :
    ¬ ((fun h : ℝ ↦ h ^ n) =o[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ n) := by
  intro ho
  have hlt := (Asymptotics.isLittleO_iff.mp ho (by norm_num : (0 : ℝ) < 1 / 2)).and
    self_mem_nhdsWithin
  obtain ⟨h, hle, hh_ne⟩ := hlt.exists
  have hpos : 0 < ‖h ^ n‖ := norm_pos_iff.mpr (pow_ne_zero n hh_ne)
  linarith

/-- **Order sharpness for `p = 1, k = 1`**: on `y(t) = t ^ 3` at `t₀ = 0`, the truncation error is
not `o(h ^ 2)` on `𝓝[≠] 0`, proving that `centeredAccuracyOrder 1 1 = 2` is optimal. -/
theorem not_centeredStencilDeriv_one_one_cubic_isLittleO :
    ¬ ((fun h : ℝ ↦
        centeredStencilDeriv 1 1 h (fun j ↦ (centeredNodes 1 j * h) ^ 3) -
          iteratedDeriv 1 (fun t : ℝ ↦ t ^ 3) 0)
        =o[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ 2) := by
  simpa only [centeredStencilDeriv_one_one_cubic_sub_iteratedDeriv] using not_pow_isLittleO_self 2

/-- **Quartic sharpness witness for `p = 1, k = 2` (`centeredAccuracyOrder 1 2 = 2`)**: on
`y(t) = t ^ 4` at `t₀ = 0`, the truncation error equals `2 * h ^ 2` for every `h : ℝ`. -/
theorem centeredStencilDeriv_one_two_quartic_sub_iteratedDeriv (h : ℝ) :
    centeredStencilDeriv 1 2 h (fun j ↦ (centeredNodes 1 j * h) ^ 4) -
      iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4) 0 = 2 * h ^ 2 := by
  have hderiv : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4) 0 = 0 := by
    have hpoly : (fun t : ℝ ↦ t ^ 4) = fun t : ℝ ↦ (Polynomial.X ^ 4 : ℝ[X]).eval t := by
      ext t; simp
    rw [hpoly, iteratedDeriv_polynomial_eval, iterate_derivative_X_pow_eval_zero]; norm_num
  rw [hderiv, sub_zero, centeredStencilDeriv_one_two]
  simp only [centeredNodes_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, smul_eq_mul]
  rcases eq_or_ne h 0 with rfl | hh
  · norm_num
  · field_simp [hh]; ring

/-- **Order sharpness for `p = 1, k = 2`**: on `y(t) = t ^ 4` at `t₀ = 0`, the truncation error is
not `o(h ^ 2)` on `𝓝[≠] 0`, proving that `centeredAccuracyOrder 1 2 = 2` is optimal. -/
theorem not_centeredStencilDeriv_one_two_quartic_isLittleO :
    ¬ ((fun h : ℝ ↦
        centeredStencilDeriv 1 2 h (fun j ↦ (centeredNodes 1 j * h) ^ 4) -
          iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4) 0)
        =o[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ 2) := by
  intro ho
  simp only [centeredStencilDeriv_one_two_quartic_sub_iteratedDeriv] at ho
  have ho' : (fun h : ℝ ↦ h ^ 2) =o[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ 2 := by
    refine (ho.const_smul_left (2⁻¹ : ℝ)).congr' ?_ Filter.EventuallyEq.rfl
    exact Filter.Eventually.of_forall fun h ↦ by simp [Pi.smul_apply, smul_eq_mul]
  exact not_pow_isLittleO_self 2 ho'

end ThreeNodeClosedFormsAndSharpness

end NumericalAnalysis
