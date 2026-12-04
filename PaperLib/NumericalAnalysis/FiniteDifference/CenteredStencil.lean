module

public import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Order Centered Stencil Finite Differences and Uniform Taylor Remainders

This module develops arbitrary-order centered finite-difference operators $\Delta_h^{p, q}$ of
derivative order $p$ and accuracy order $2q$ on uniform one-dimensional grids
$G_{a, h}(u)_i = u(a + i h)$ taking values in an arbitrary real normed space $E$.

## Main declarations

* `NumericalAnalysis.gridSample`: uniform grid sampling operator $i \mapsto u(a + i h)$.
* `NumericalAnalysis.centeredHalfWidth`: centered stencil half-width
  $M(p, q) = \lfloor (p - 1) / 2 \rfloor + q$.
* `NumericalAnalysis.symmIntStencil`, `NumericalAnalysis.symmIntStencil_injective`, and
  `NumericalAnalysis.symmIntStencil_rev`: symmetric integer stencil $\{-M, \dots, 0, \dots, M\}$.
* `NumericalAnalysis.centeredDiffWeights`, `NumericalAnalysis.centeredDiffWeights_symm`, and
  `NumericalAnalysis.centeredDiffWeights_center_of_odd`: centered finite-difference weights
  extracted from the center row of `fornbergDiffMatrix`, parity symmetry under reversal, and
  vanishing center weight for odd derivative orders.
* `NumericalAnalysis.centeredDiffOp`, `NumericalAnalysis.centeredDiffOp_zero`,
  `NumericalAnalysis.centeredDiffOp_add`, `NumericalAnalysis.centeredDiffOp_sub`, and
  `NumericalAnalysis.centeredDiffOp_smul`: the centered finite-difference operator
  $\Delta_h^{p, q}$ on `ℤ → E` and its linearity laws.
* `NumericalAnalysis.centeredDiffErrorConst` and `NumericalAnalysis.centeredDiffErrorConst_nonneg`:
  explicit non-negative Taylor remainder constant.
* `NumericalAnalysis.centeredDiffWeights_one_one`, `NumericalAnalysis.centeredDiffWeights_two_one`,
  `NumericalAnalysis.centeredDiffOp_one_one`, and `NumericalAnalysis.centeredDiffOp_two_one`:
  closed-form three-point formulas at orders $(p, q) = (1, 1)$ and $(2, 1)$.
* `NumericalAnalysis.sum_centeredDiffWeights_mul_pow`,
  `NumericalAnalysis.centeredDiffOp_gridSample_taylorWithin`, and
  `NumericalAnalysis.centeredDiffOp_gridSample_taylor`: algebraic moment exactness up to degree
  $< p + 2q$ (including the superconvergence parity step at even $p$) and exactness on Taylor
  polynomials of degree $< p + 2q$.
* `NumericalAnalysis.norm_centeredDiffOp_gridSample_sub_le` and
  `NumericalAnalysis.centeredDiffOp_gridSample_sub_isBigO`: uniform quantitative
  $O(|h|^{2q})$ Taylor remainder bound on $C^{p + 2q}$ functions over arbitrary real normed spaces
  and local $\mathcal{O}(h^{2q})$ consistency under `ContDiffAt`.
* `NumericalAnalysis.centeredDiffOp_gridSample_polynomial`,
  `NumericalAnalysis.centeredDiffOp_gridSample_pow`,
  `NumericalAnalysis.centeredDiffOp_one_one_cubic_error`, and
  `NumericalAnalysis.centeredDiffOp_two_one_quartic_error`: polynomial exactness and sharp
  leading-error witnesses.
-/

@[expose] public section

open Filter Set
open scoped Asymptotics Polynomial Topology

namespace NumericalAnalysis

/-! ### 1. Uniform Grid Sampling, Symmetric Stencil, and Centered Weights -/

section Definitions

/-- Uniform grid sampling operator sending `u : ℝ → E` to `i ↦ u (a + (i : ℝ) * h)`. -/
def gridSample {E : Type*} (a h : ℝ) (u : ℝ → E) (i : ℤ) : E :=
  u (a + (i : ℝ) * h)

/-- Definitional characterization of `NumericalAnalysis.gridSample`. -/
theorem gridSample_def {E : Type*} (a h : ℝ) (u : ℝ → E) :
    gridSample a h u = fun (i : ℤ) ↦ u (a + (i : ℝ) * h) :=
  rfl

@[simp, grind =]
theorem gridSample_apply {E : Type*} (a h : ℝ) (u : ℝ → E) (i : ℤ) :
    gridSample a h u i = u (a + (i : ℝ) * h) :=
  rfl

/-- Centered stencil half-width `(p - 1) / 2 + q` for derivative order `p` and accuracy `2 * q`. -/
def centeredHalfWidth (p q : ℕ) : ℕ :=
  (p - 1) / 2 + q

/-- Definitional characterization of `NumericalAnalysis.centeredHalfWidth`. -/
theorem centeredHalfWidth_def (p q : ℕ) :
    centeredHalfWidth p q = (p - 1) / 2 + q :=
  rfl

@[simp, grind =]
theorem centeredHalfWidth_apply (p q : ℕ) :
    centeredHalfWidth p q = (p - 1) / 2 + q :=
  rfl

/-- Symmetric integer stencil `{-M, ..., 0, ..., M}` in `ℝ` indexed by `Fin (2 * M + 1)`. -/
def symmIntStencil (M : ℕ) : Fin (2 * M + 1) → ℝ :=
  fun i ↦ (i : ℝ) - (M : ℝ)

/-- Definitional characterization of `NumericalAnalysis.symmIntStencil`. -/
theorem symmIntStencil_def (M : ℕ) :
    symmIntStencil M = fun (i : Fin (2 * M + 1)) ↦ (i : ℝ) - (M : ℝ) :=
  rfl

@[simp, grind =]
theorem symmIntStencil_apply (M : ℕ) (i : Fin (2 * M + 1)) :
    symmIntStencil M i = (i : ℝ) - (M : ℝ) :=
  rfl

/-- Centered finite-difference weights for derivative order `p` and accuracy order `2 * q`,
extracted from the center row of `fornbergDiffMatrix` on `symmIntStencil (centeredHalfWidth p q)`.
-/
noncomputable def centeredDiffWeights (p q : ℕ) : Fin (2 * centeredHalfWidth p q + 1) → ℝ :=
  fun j ↦ fornbergDiffMatrix (symmIntStencil (centeredHalfWidth p q)) p
    ⟨centeredHalfWidth p q, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ two_pos)⟩ j

/-- Definitional characterization of `NumericalAnalysis.centeredDiffWeights`. -/
theorem centeredDiffWeights_def (p q : ℕ) :
    centeredDiffWeights p q =
      fun j ↦ fornbergDiffMatrix (symmIntStencil (centeredHalfWidth p q)) p
        ⟨centeredHalfWidth p q, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ two_pos)⟩ j :=
  rfl

@[simp, grind =]
theorem centeredDiffWeights_apply (p q : ℕ) (j : Fin (2 * centeredHalfWidth p q + 1)) :
    centeredDiffWeights p q j =
      fornbergDiffMatrix (symmIntStencil (centeredHalfWidth p q)) p
        ⟨centeredHalfWidth p q, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ two_pos)⟩ j :=
  rfl

/-- Arbitrary-order centered finite-difference operator `\Delta_h^{p, q}` of derivative order `p`
and accuracy order `2 * q` acting on a grid sequence `g : ℤ → E`. -/
noncomputable def centeredDiffOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p q : ℕ) (h : ℝ) (g : ℤ → E) : E :=
  h ^ (-(p : ℤ)) • ∑ j : Fin (2 * centeredHalfWidth p q + 1),
    centeredDiffWeights p q j • g ((j : ℤ) - (centeredHalfWidth p q : ℤ))

/-- Definitional characterization of `NumericalAnalysis.centeredDiffOp`. -/
theorem centeredDiffOp_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p q : ℕ) (h : ℝ) (g : ℤ → E) :
    centeredDiffOp p q h g =
      h ^ (-(p : ℤ)) • ∑ j : Fin (2 * centeredHalfWidth p q + 1),
        centeredDiffWeights p q j • g ((j : ℤ) - (centeredHalfWidth p q : ℤ)) :=
  rfl

@[simp, grind =]
theorem centeredDiffOp_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p q : ℕ) (h : ℝ) (g : ℤ → E) :
    centeredDiffOp p q h g =
      h ^ (-(p : ℤ)) • ∑ j : Fin (2 * centeredHalfWidth p q + 1),
        centeredDiffWeights p q j • g ((j : ℤ) - (centeredHalfWidth p q : ℤ)) :=
  rfl

/-- Explicit Taylor remainder constant for `centeredDiffOp p q` on `C^{p + 2 * q}` functions. -/
noncomputable def centeredDiffErrorConst (p q : ℕ) : ℝ :=
  ∑ j : Fin (2 * centeredHalfWidth p q + 1),
    |centeredDiffWeights p q j| *
      |((j : ℝ) - (centeredHalfWidth p q : ℝ))| ^ (p + 2 * q) /
        ((p + 2 * q - 1).factorial : ℝ)

/-- Definitional characterization of `NumericalAnalysis.centeredDiffErrorConst`. -/
theorem centeredDiffErrorConst_def (p q : ℕ) :
    centeredDiffErrorConst p q =
      ∑ j : Fin (2 * centeredHalfWidth p q + 1),
        |centeredDiffWeights p q j| *
          |((j : ℝ) - (centeredHalfWidth p q : ℝ))| ^ (p + 2 * q) /
            ((p + 2 * q - 1).factorial : ℝ) :=
  rfl

@[simp, grind =]
theorem centeredDiffErrorConst_apply (p q : ℕ) :
    centeredDiffErrorConst p q =
      ∑ j : Fin (2 * centeredHalfWidth p q + 1),
        |centeredDiffWeights p q j| *
          |((j : ℝ) - (centeredHalfWidth p q : ℝ))| ^ (p + 2 * q) /
            ((p + 2 * q - 1).factorial : ℝ) :=
  rfl

/-- Non-negativity of the centered finite-difference Taylor error constant. -/
theorem centeredDiffErrorConst_nonneg (p q : ℕ) : 0 ≤ centeredDiffErrorConst p q := by
  rw [centeredDiffErrorConst_def]
  exact Finset.sum_nonneg fun j _ ↦ by positivity

end Definitions

/-! ### 2. Linearity and Symmetry Laws -/

section StencilAndSymmetry

/-- The symmetric integer stencil `symmIntStencil M` is injective for every `M : ℕ`. -/
theorem symmIntStencil_injective (M : ℕ) : Function.Injective (symmIntStencil M) := by
  intro i j hij
  simp only [symmIntStencil_apply, sub_left_inj, Nat.cast_inj] at hij
  exact Fin.ext hij

/-- Reversing the index `i ↦ Fin.rev i` negates the symmetric integer stencil node. -/
theorem symmIntStencil_rev (M : ℕ) (i : Fin (2 * M + 1)) :
    symmIntStencil M (Fin.rev i) = -symmIntStencil M i := by
  simp only [symmIntStencil_apply, Fin.val_rev]
  have hi : (i : ℕ) ≤ 2 * M := Nat.lt_succ_iff.mp i.isLt
  have hsub : 2 * M + 1 - ((i : ℕ) + 1) = 2 * M - (i : ℕ) := by omega
  rw [hsub, Nat.cast_sub hi]
  push_cast
  ring

private theorem rev_center (M : ℕ) :
    Fin.rev (⟨M, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left M two_pos)⟩ : Fin (2 * M + 1)) =
      ⟨M, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left M two_pos)⟩ := by
  ext
  simp only [Fin.val_rev]
  omega

/-- Reflection parity of centered finite-difference weights: reversing indices multiplies
`centeredDiffWeights p q` by `(-1 : ℝ) ^ p`. -/
theorem centeredDiffWeights_symm (p q : ℕ) (j : Fin (2 * centeredHalfWidth p q + 1)) :
    centeredDiffWeights p q (Fin.rev j) = (-1 : ℝ) ^ p * centeredDiffWeights p q j := by
  let M : ℕ := centeredHalfWidth p q
  let c : Fin (2 * M + 1) := ⟨M, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left M two_pos)⟩
  have hcomp :
      symmIntStencil M ∘ Fin.revPerm = (-1 : ℝ) • symmIntStencil M := by
    ext i
    rw [Function.comp_apply, Fin.revPerm_apply, symmIntStencil_rev, Pi.smul_apply, smul_eq_mul,
      neg_one_mul]
  have hrev := fornbergDiffMatrix_comp_equiv (symmIntStencil M) Fin.revPerm p c j
  rw [hcomp, Fin.revPerm_apply, rev_center M] at hrev
  have hsmul := fornbergDiffMatrix_smul (symmIntStencil_injective M)
    (by norm_num : (-1 : ℝ) ≠ 0) p
  have hent := congrArg (fun A : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ ↦ A c j) hsmul
  simp only [Matrix.smul_apply, smul_eq_mul, inv_neg, inv_one] at hent
  simpa only [centeredDiffWeights_def, M, c, Fin.revPerm_apply] using hrev.symm.trans hent

/-- For every odd derivative order `p`, the center weight of `centeredDiffWeights p q` vanishes. -/
theorem centeredDiffWeights_center_of_odd {p : ℕ} (hp : Odd p) (q : ℕ) :
    centeredDiffWeights p q
      ⟨centeredHalfWidth p q, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ two_pos)⟩ = 0 := by
  let M : ℕ := centeredHalfWidth p q
  let c : Fin (2 * M + 1) := ⟨M, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left M two_pos)⟩
  have hsym := centeredDiffWeights_symm p q c
  rw [rev_center M, hp.neg_one_pow] at hsym
  linarith

section Linearity

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Vanishing of `centeredDiffOp p q h` on the zero grid sequence. -/
theorem centeredDiffOp_zero (p q : ℕ) (h : ℝ) :
    centeredDiffOp p q h (0 : ℤ → E) = 0 := by
  simp

/-- Additivity of `centeredDiffOp p q h` on grid sequences `ℤ → E`. -/
theorem centeredDiffOp_add (p q : ℕ) (h : ℝ) (g₁ g₂ : ℤ → E) :
    centeredDiffOp p q h (g₁ + g₂) = centeredDiffOp p q h g₁ + centeredDiffOp p q h g₂ := by
  simp only [centeredDiffOp_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Subtractivity of `centeredDiffOp p q h` on grid sequences `ℤ → E`. -/
theorem centeredDiffOp_sub (p q : ℕ) (h : ℝ) (g₁ g₂ : ℤ → E) :
    centeredDiffOp p q h (g₁ - g₂) = centeredDiffOp p q h g₁ - centeredDiffOp p q h g₂ := by
  simp only [centeredDiffOp_def, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `centeredDiffOp p q h` on grid sequences `ℤ → E`. -/
theorem centeredDiffOp_smul (p q : ℕ) (h c : ℝ) (g : ℤ → E) :
    centeredDiffOp p q h (c • g) = c • centeredDiffOp p q h g := by
  simp only [centeredDiffOp_def, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum]

end Linearity

end StencilAndSymmetry

/-! ### 3. Algebraic Moment Exactness and Taylor Polynomial Reproduction -/

section MomentAndPolynomialExactness

private theorem sum_centeredDiffWeights_mul_pow_of_odd_add {p q r : ℕ} (hodd : Odd (p + r)) :
    ∑ j : Fin (2 * centeredHalfWidth p q + 1),
      centeredDiffWeights p q j * ((j : ℝ) - (centeredHalfWidth p q : ℝ)) ^ r = 0 := by
  let M : ℕ := centeredHalfWidth p q
  let S : ℝ := ∑ j : Fin (2 * M + 1),
    centeredDiffWeights p q j * ((j : ℝ) - (M : ℝ)) ^ r
  have hS : S = -S := by
    have hreindex :
        S = ∑ j : Fin (2 * M + 1),
          centeredDiffWeights p q (Fin.rev j) *
            (symmIntStencil M (Fin.rev j)) ^ r := by
      have heq := (Equiv.sum_comp Fin.revPerm (fun j : Fin (2 * M + 1) ↦
        centeredDiffWeights p q j * (symmIntStencil M j) ^ r)).symm
      simpa only [S, symmIntStencil_apply, Fin.revPerm_apply] using heq
    calc
      S = ∑ j : Fin (2 * M + 1),
            centeredDiffWeights p q (Fin.rev j) *
              (symmIntStencil M (Fin.rev j)) ^ r := hreindex
      _ = ∑ j : Fin (2 * M + 1),
            ((-1 : ℝ) ^ p * centeredDiffWeights p q j) * (-symmIntStencil M j) ^ r := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [centeredDiffWeights_symm, symmIntStencil_rev]
      _ = ∑ j : Fin (2 * M + 1),
            -(centeredDiffWeights p q j * ((j : ℝ) - (M : ℝ)) ^ r) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [neg_pow (symmIntStencil M j) r]
            have hpow : (-1 : ℝ) ^ p * (-1 : ℝ) ^ r = -1 := by
              rw [← pow_add]
              exact hodd.neg_one_pow
            calc
              ((-1 : ℝ) ^ p * centeredDiffWeights p q j) *
                  ((-1 : ℝ) ^ r * (symmIntStencil M j) ^ r)
                  = ((-1 : ℝ) ^ p * (-1 : ℝ) ^ r) *
                      (centeredDiffWeights p q j * (symmIntStencil M j) ^ r) := by ring
              _ = -(centeredDiffWeights p q j * ((j : ℝ) - (M : ℝ)) ^ r) := by
                    rw [hpow, symmIntStencil_apply]
                    ring
      _ = -S := by rw [Finset.sum_neg_distrib]
  linarith

/-- **Moment exactness up to degree `< p + 2 * q`**: for `1 ≤ p`, `1 ≤ q`, and `r < p + 2 * q`,
the centered weights differentiate `(· - M)^r` at `0` to `p!` if `r = p` and `0` otherwise. -/
theorem sum_centeredDiffWeights_mul_pow {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hr : r < p + 2 * q) :
    ∑ j : Fin (2 * centeredHalfWidth p q + 1),
      centeredDiffWeights p q j * ((j : ℝ) - (centeredHalfWidth p q : ℝ)) ^ r =
        if r = p then (p.factorial : ℝ) else 0 := by
  let M : ℕ := centeredHalfWidth p q
  by_cases hrN : r < 2 * M + 1
  · have hdeg : (Polynomial.X ^ r : ℝ[X]).degree < Fintype.card (Fin (2 * M + 1)) := by
      rw [Polynomial.degree_X_pow, Fintype.card_fin]
      exact WithBot.coe_lt_coe.mpr hrN
    let c : Fin (2 * M + 1) := ⟨M, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left M two_pos)⟩
    have heval := fornbergDiffMatrix_mulVec_eval (symmIntStencil_injective M) p
      (Polynomial.X ^ r) hdeg c
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Matrix.mulVec, dotProduct,
      symmIntStencil_apply] at heval
    have hc_val : (c : ℝ) - (M : ℝ) = 0 := sub_self (M : ℝ)
    rw [hc_val] at heval
    have hlhs :
        (∑ j : Fin (2 * M + 1),
          fornbergDiffMatrix (symmIntStencil M) p c j * ((j : ℝ) - (M : ℝ)) ^ r) =
          ∑ j : Fin (2 * M + 1), centeredDiffWeights p q j * ((j : ℝ) - (M : ℝ)) ^ r := rfl
    have hrhs :
        (Polynomial.derivative^[p] (Polynomial.X ^ r : ℝ[X])).eval 0 =
          if r = p then (p.factorial : ℝ) else 0 := by
      have hbr := iteratedDeriv_polynomial_eval (Polynomial.X ^ r : ℝ[X]) p (0 : ℝ)
      simp only [Polynomial.eval_pow, Polynomial.eval_X] at hbr
      rw [← hbr, iteratedDeriv_fun_pow_zero]
      by_cases hpr : r = p
      · rw [hpr]; simp
      · simp [hpr, Ne.symm hpr]
    exact hlhs.symm.trans (heval.trans hrhs)
  · have heven : Even p := by
      by_contra hnot
      have hodd : Odd p := Nat.not_even_iff_odd.mp hnot
      obtain ⟨k, rfl⟩ := hodd
      have hM : 2 * M + 1 = 2 * k + 1 + 2 * q := by
        dsimp [M, centeredHalfWidth]
        omega
      omega
    have hodd_pr : Odd (p + r) := by
      obtain ⟨k, hk⟩ := heven
      have hM : 2 * M + 1 = 2 * k + 2 * q - 1 := by
        dsimp [M, centeredHalfWidth]
        omega
      have hr_eq : r = p + 2 * q - 1 := by omega
      refine ⟨2 * k + q - 1, ?_⟩
      omega
    have hne : r ≠ p := by
      intro h
      have h2r : p + p = 2 * p := by omega
      rw [h, h2r] at hodd_pr
      exact (Nat.not_odd_iff_even.mpr (even_two_mul p)) hodd_pr
    rw [ite_eq_right hne]
    exact sum_centeredDiffWeights_mul_pow_of_odd_add hodd_pr

/-- **Taylor polynomial reproduction on arbitrary sets**: for `1 ≤ p`, `1 ≤ q`, and `h ≠ 0`,
`centeredDiffOp p q h` reproduces `iteratedDerivWithin p u s a` when applied to the grid sample of
`taylorWithinEval u (p + 2 * q - 1) s a`. -/
theorem centeredDiffOp_gridSample_taylorWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℝ → E) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (s : Set ℝ) (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    centeredDiffOp p q h (gridSample a h (taylorWithinEval u (p + 2 * q - 1) s a)) =
      iteratedDerivWithin p u s a := by
  let M : ℕ := centeredHalfWidth p q
  have hsucc : p + 2 * q - 1 + 1 = p + 2 * q := by omega
  have hp_mem : p ∈ Finset.range (p + 2 * q) := Finset.mem_range.mpr (by omega)
  rw [centeredDiffOp_def]
  simp_rw [gridSample_apply, taylor_within_apply, hsucc, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ r ∈ Finset.range (p + 2 * q),
      ∑ j : Fin (2 * M + 1),
        h ^ (-(p : ℤ)) •
          centeredDiffWeights p q j •
            ((r.factorial : ℝ)⁻¹ * (a + (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) * h - a) ^ r) •
              iteratedDerivWithin r u s a =
        if r = p then iteratedDerivWithin p u s a else 0 := by
    intro r hr
    have hcoeff : ∀ j : Fin (2 * M + 1),
        h ^ (-(p : ℤ)) •
          centeredDiffWeights p q j •
            ((r.factorial : ℝ)⁻¹ * (a + (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) * h - a) ^ r) •
              iteratedDerivWithin r u s a =
          (h ^ (-(p : ℤ)) * ((r.factorial : ℝ)⁻¹ * h ^ r) *
            (centeredDiffWeights p q j * ((j : ℝ) - (M : ℝ)) ^ r)) •
              iteratedDerivWithin r u s a := by
      intro j
      rw [smul_smul, smul_smul, add_sub_cancel_left]
      congr 1
      have hjM : (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) = (j : ℝ) - (M : ℝ) := by push_cast; rfl
      rw [hjM, mul_pow]
      ring
    simp_rw [hcoeff, ← Finset.sum_smul, ← Finset.mul_sum]
    rw [sum_centeredDiffWeights_mul_pow hp hq (Finset.mem_range.mp hr)]
    split_ifs with hrp
    · rw [hrp]
      have hfac : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have hpow : h ^ (-(p : ℤ)) * h ^ p = 1 := by
        rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero p hh)]
      have hscalar :
          h ^ (-(p : ℤ)) * ((p.factorial : ℝ)⁻¹ * h ^ p) * (p.factorial : ℝ) = 1 := by
        calc
          h ^ (-(p : ℤ)) * ((p.factorial : ℝ)⁻¹ * h ^ p) * (p.factorial : ℝ)
              = (h ^ (-(p : ℤ)) * h ^ p) * ((p.factorial : ℝ)⁻¹ * (p.factorial : ℝ)) := by ring
          _ = 1 := by rw [hpow, inv_mul_cancel₀ hfac, mul_one]
      rw [hscalar, one_smul]
    · simp only [mul_zero, zero_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hp_mem]

/-- **Taylor polynomial exactness**: for `1 ≤ p`, `1 ≤ q`, and `h ≠ 0`, `centeredDiffOp p q h`
applied to the degree `< p + 2 * q` Taylor polynomial `taylorWithinEval u (p + 2 * q - 1) univ a`
recovers `iteratedDeriv p u a` identically. -/
theorem centeredDiffOp_gridSample_taylor {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℝ → E) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    centeredDiffOp p q h (gridSample a h (taylorWithinEval u (p + 2 * q - 1) Set.univ a)) =
      iteratedDeriv p u a := by
  simpa only [iteratedDerivWithin_univ] using
    centeredDiffOp_gridSample_taylorWithin u hp hq Set.univ a hh

end MomentAndPolynomialExactness

/-! ### 4. Low-Order Centered Stencil Formulas -/

section LowOrder

/-- Explicit centered first-derivative weights at `(p, q) = (1, 1)`: `(-1/2, 0, 1/2)`. -/
theorem centeredDiffWeights_one_one (j : Fin 3) :
    centeredDiffWeights 1 1 j = ![-(1 / 2 : ℝ), 0, 1 / 2] j := by
  have h0 := sum_centeredDiffWeights_mul_pow (p := 1) (q := 1) (r := 0) le_rfl le_rfl (by decide)
  have h1 := sum_centeredDiffWeights_mul_pow (p := 1) (q := 1) (r := 1) le_rfl le_rfl (by decide)
  have h2 := sum_centeredDiffWeights_mul_pow (p := 1) (q := 1) (r := 2) le_rfl le_rfl (by decide)
  change (∑ k : Fin 3, centeredDiffWeights 1 1 k * ((k : ℝ) - (1 : ℕ)) ^ 0) = _ at h0
  change (∑ k : Fin 3, centeredDiffWeights 1 1 k * ((k : ℝ) - (1 : ℕ)) ^ 1) = _ at h1
  change (∑ k : Fin 3, centeredDiffWeights 1 1 k * ((k : ℝ) - (1 : ℕ)) ^ 2) = _ at h2
  rw [Fin.sum_univ_three] at h0 h1 h2
  norm_num at h0 h1 h2
  have hw0 : centeredDiffWeights 1 1 (0 : Fin 3) = -(1 / 2 : ℝ) := by linarith
  have hw1 : centeredDiffWeights 1 1 (1 : Fin 3) = 0 := by linarith
  have hw2 : centeredDiffWeights 1 1 (2 : Fin 3) = 1 / 2 := by linarith
  fin_cases j
  · exact hw0
  · exact hw1
  · exact hw2

/-- Explicit centered second-derivative weights at `(p, q) = (2, 1)`: `(1, -2, 1)`. -/
theorem centeredDiffWeights_two_one (j : Fin 3) :
    centeredDiffWeights 2 1 j = ![(1 : ℝ), -2, 1] j := by
  have h0 :=
    sum_centeredDiffWeights_mul_pow (p := 2) (q := 1) (r := 0) (by decide) le_rfl (by decide)
  have h1 :=
    sum_centeredDiffWeights_mul_pow (p := 2) (q := 1) (r := 1) (by decide) le_rfl (by decide)
  have h2 :=
    sum_centeredDiffWeights_mul_pow (p := 2) (q := 1) (r := 2) (by decide) le_rfl (by decide)
  change (∑ k : Fin 3, centeredDiffWeights 2 1 k * ((k : ℝ) - (1 : ℕ)) ^ 0) = _ at h0
  change (∑ k : Fin 3, centeredDiffWeights 2 1 k * ((k : ℝ) - (1 : ℕ)) ^ 1) = _ at h1
  change (∑ k : Fin 3, centeredDiffWeights 2 1 k * ((k : ℝ) - (1 : ℕ)) ^ 2) = _ at h2
  rw [Fin.sum_univ_three] at h0 h1 h2
  norm_num at h0 h1 h2
  have hw0 : centeredDiffWeights 2 1 (0 : Fin 3) = 1 := by linarith
  have hw1 : centeredDiffWeights 2 1 (1 : Fin 3) = -2 := by linarith
  have hw2 : centeredDiffWeights 2 1 (2 : Fin 3) = 1 := by linarith
  fin_cases j
  · exact hw0
  · exact hw1
  · exact hw2

/-- Explicit second-order centered first-difference formula at `(p, q) = (1, 1)`. -/
theorem centeredDiffOp_one_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (g : ℤ → E) :
    centeredDiffOp 1 1 h g = (2 * h)⁻¹ • (g 1 - g (-1)) := by
  rw [centeredDiffOp_def]
  have hsum :
      (∑ j : Fin (2 * centeredHalfWidth 1 1 + 1),
          centeredDiffWeights 1 1 j • g ((j : ℤ) - (centeredHalfWidth 1 1 : ℤ))) =
        ∑ j : Fin 3, centeredDiffWeights 1 1 j • g ((j : ℤ) - 1) := rfl
  rw [hsum, Fin.sum_univ_three]
  have hw0 : centeredDiffWeights 1 1 (0 : Fin 3) = -(1 / 2 : ℝ) := centeredDiffWeights_one_one 0
  have hw1 : centeredDiffWeights 1 1 (1 : Fin 3) = 0 := centeredDiffWeights_one_one 1
  have hw2 : centeredDiffWeights 1 1 (2 : Fin 3) = 1 / 2 := centeredDiffWeights_one_one 2
  have hidx0 : ((0 : Fin 3) : ℤ) - 1 = -1 := rfl
  have hidx2 : ((2 : Fin 3) : ℤ) - 1 = 1 := rfl
  rw [hw0, hw1, hw2, hidx0, hidx2, zero_smul, add_zero, zpow_neg, zpow_natCast, pow_one]
  have h1 : (-(1 / 2 : ℝ)) • g (-1) + (1 / 2 : ℝ) • g 1 = (1 / 2 : ℝ) • (g 1 - g (-1)) := by
    rw [smul_sub, neg_smul, add_comm, sub_eq_add_neg]
  rw [h1, smul_smul, one_div, ← mul_inv, mul_comm]

/-- Explicit second-order centered second-difference formula at `(p, q) = (2, 1)`. -/
theorem centeredDiffOp_two_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (g : ℤ → E) :
    centeredDiffOp 2 1 h g = (h ^ 2)⁻¹ • (g 1 - (2 : ℝ) • g 0 + g (-1)) := by
  rw [centeredDiffOp_def]
  have hsum :
      (∑ j : Fin (2 * centeredHalfWidth 2 1 + 1),
          centeredDiffWeights 2 1 j • g ((j : ℤ) - (centeredHalfWidth 2 1 : ℤ))) =
        ∑ j : Fin 3, centeredDiffWeights 2 1 j • g ((j : ℤ) - 1) := rfl
  rw [hsum, Fin.sum_univ_three]
  have hw0 : centeredDiffWeights 2 1 (0 : Fin 3) = 1 := centeredDiffWeights_two_one 0
  have hw1 : centeredDiffWeights 2 1 (1 : Fin 3) = -2 := centeredDiffWeights_two_one 1
  have hw2 : centeredDiffWeights 2 1 (2 : Fin 3) = 1 := centeredDiffWeights_two_one 2
  have hidx0 : ((0 : Fin 3) : ℤ) - 1 = -1 := rfl
  have hidx1 : ((1 : Fin 3) : ℤ) - 1 = 0 := rfl
  have hidx2 : ((2 : Fin 3) : ℤ) - 1 = 1 := rfl
  rw [hw0, hw1, hw2, hidx0, hidx1, hidx2, one_smul, one_smul, zpow_neg, zpow_natCast]
  congr 1
  rw [neg_smul]
  abel

end LowOrder

/-! ### 5. Uniform Quantitative Taylor Remainder and Consistency -/

section TaylorRemainder

private theorem norm_sub_taylorWithinEval_Icc_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {l r a x C : ℝ} {n : ℕ}
    (hlr : l < r) (hf : ContDiffOn ℝ (n + 1) f (Set.Icc l r))
    (ha : a ∈ Set.Icc l r) (hx : x ∈ Set.Icc l r)
    (hC : ∀ y ∈ Set.Icc l r, ‖iteratedDerivWithin (n + 1) f (Set.Icc l r) y‖ ≤ C) :
    ‖f x - taylorWithinEval f n (Set.Icc l r) a x‖ ≤
      C * |x - a| ^ (n + 1) / (n.factorial : ℝ) := by
  have hf' : DifferentiableOn ℝ (iteratedDerivWithin n f (Set.Icc l r)) (Set.Icc l r) :=
    hf.differentiableOn_iteratedDerivWithin (mod_cast n.lt_succ_self) (uniqueDiffOn_Icc hlr)
  have hderiv : ∀ t ∈ Set.Icc l r,
      HasDerivWithinAt (fun y ↦ taylorWithinEval f n (Set.Icc l r) y x)
        (((n.factorial : ℝ)⁻¹ * (x - t) ^ n) •
          iteratedDerivWithin (n + 1) f (Set.Icc l r) t) (Set.Icc l r) t :=
    fun t ht ↦ hasDerivWithinAt_taylorWithinEval_at_Icc x hlr ht hf.of_succ hf'
  have hbound : ∀ t ∈ Set.Icc l r, |x - t| ≤ |x - a| →
      ‖((n.factorial : ℝ)⁻¹ * (x - t) ^ n) •
          iteratedDerivWithin (n + 1) f (Set.Icc l r) t‖ ≤
        (n.factorial : ℝ)⁻¹ * |x - a| ^ n * C := by
    intro t ht hxt
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_inv, Nat.abs_cast]
    gcongr
    exact hC t ht
  rcases le_total a x with hax | hxa
  · have hsub : Set.Icc a x ⊆ Set.Icc l r := Set.Icc_subset_Icc ha.1 hx.2
    have hA : ∀ t ∈ Set.Icc a x,
        HasDerivWithinAt (fun y ↦ taylorWithinEval f n (Set.Icc l r) y x)
          (((n.factorial : ℝ)⁻¹ * (x - t) ^ n) •
            iteratedDerivWithin (n + 1) f (Set.Icc l r) t) (Set.Icc a x) t :=
      fun t ht ↦ (hderiv t (hsub ht)).mono hsub
    have hb : ∀ t ∈ Set.Ico a x,
        ‖((n.factorial : ℝ)⁻¹ * (x - t) ^ n) •
            iteratedDerivWithin (n + 1) f (Set.Icc l r) t‖ ≤
          (n.factorial : ℝ)⁻¹ * |x - a| ^ n * C := by
      intro t ht
      refine hbound t (hsub (Set.Ico_subset_Icc_self ht)) ?_
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2.le), abs_of_nonneg (sub_nonneg.mpr hax)]
      linarith [ht.1]
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hA hb x (right_mem_Icc.mpr hax)
    simp only [taylorWithinEval_self] at hmv
    refine hmv.trans_eq ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hax)]
    ring
  · have hsub : Set.Icc x a ⊆ Set.Icc l r := Set.Icc_subset_Icc hx.1 ha.2
    have hA : ∀ t ∈ Set.Icc x a,
        HasDerivWithinAt (fun y ↦ taylorWithinEval f n (Set.Icc l r) y x)
          (((n.factorial : ℝ)⁻¹ * (x - t) ^ n) •
            iteratedDerivWithin (n + 1) f (Set.Icc l r) t) (Set.Icc x a) t :=
      fun t ht ↦ (hderiv t (hsub ht)).mono hsub
    have hb : ∀ t ∈ Set.Ico x a,
        ‖((n.factorial : ℝ)⁻¹ * (x - t) ^ n) •
            iteratedDerivWithin (n + 1) f (Set.Icc l r) t‖ ≤
          (n.factorial : ℝ)⁻¹ * |x - a| ^ n * C := by
      intro t ht
      refine hbound t (hsub (Set.Ico_subset_Icc_self ht)) ?_
      rw [abs_of_nonpos (sub_nonpos.mpr ht.1), abs_of_nonpos (sub_nonpos.mpr hxa)]
      linarith [ht.2]
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hA hb a (right_mem_Icc.mpr hxa)
    simp only [taylorWithinEval_self] at hmv
    rw [norm_sub_rev] at hmv
    refine hmv.trans_eq ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hxa)]
    ring

/-- **Uniform quantitative Taylor remainder bound**: on an arbitrary real normed space `E`, if
`1 ≤ p`, `1 ≤ q`, `0 < |h|`, `(centeredHalfWidth p q : ℝ) * |h| ≤ δ`, `u` is `C^{p + 2 * q}` on
`[a - δ, a + δ]`, and `‖iteratedDerivWithin (p + 2 * q) u [a - δ, a + δ] y‖ ≤ C` throughout
`[a - δ, a + δ]`, then
`‖centeredDiffOp p q h (gridSample a h u) - iteratedDerivWithin p u [a - δ, a + δ] a‖ ≤`
`centeredDiffErrorConst p q * C * |h| ^ (2 * q)`. -/
theorem norm_centeredDiffOp_gridSample_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {a h δ C : ℝ} (hh : 0 < |h|) (hδ : (centeredHalfWidth p q : ℝ) * |h| ≤ δ)
    (hu : ContDiffOn ℝ (p + 2 * q) u (Set.Icc (a - δ) (a + δ)))
    (hC : ∀ y ∈ Set.Icc (a - δ) (a + δ),
      ‖iteratedDerivWithin (p + 2 * q) u (Set.Icc (a - δ) (a + δ)) y‖ ≤ C) :
    ‖centeredDiffOp p q h (gridSample a h u) -
        iteratedDerivWithin p u (Set.Icc (a - δ) (a + δ)) a‖ ≤
      centeredDiffErrorConst p q * C * |h| ^ (2 * q) := by
  set M : ℕ := centeredHalfWidth p q
  let s : Set ℝ := Set.Icc (a - δ) (a + δ)
  let n : ℕ := p + 2 * q - 1
  have hM_pos : 0 < M := by dsimp [M, centeredHalfWidth]; omega
  have hδ_pos : 0 < δ := lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hM_pos) hh) hδ
  have hlr : a - δ < a + δ := by linarith
  have ha_mem : a ∈ s := ⟨by linarith, by linarith⟩
  have hh_ne : h ≠ 0 := abs_pos.mp hh
  have hn_succ : n + 1 = p + 2 * q := by dsimp [n]; omega
  have hu_n : ContDiffOn ℝ (n + 1) u s := by
    convert hu using 1
    exact_mod_cast hn_succ
  have hC_n : ∀ y ∈ s, ‖iteratedDerivWithin (n + 1) u s y‖ ≤ C := by
    simpa only [hn_succ] using hC
  let P : ℝ → E := taylorWithinEval u n s a
  have hP_exact :
      centeredDiffOp p q h (gridSample a h P) = iteratedDerivWithin p u s a :=
    centeredDiffOp_gridSample_taylorWithin u hp hq s a hh_ne
  have hdiff :
      centeredDiffOp p q h (gridSample a h u) - iteratedDerivWithin p u s a =
        centeredDiffOp p q h (gridSample a h (fun x ↦ u x - P x)) := by
    rw [← hP_exact, ← centeredDiffOp_sub]
    rfl
  rw [hdiff, centeredDiffOp_def, norm_smul, Real.norm_eq_abs, abs_zpow]
  simp only [gridSample_apply]
  have hnode_mem : ∀ j : Fin (2 * M + 1),
      a + (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) * h ∈ s := by
    intro j
    have hj_le : (j : ℕ) ≤ 2 * M := Nat.lt_succ_iff.mp j.isLt
    have hjM_abs : |(((j : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (M : ℝ) := by
      have hjM : (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) = (j : ℝ) - (M : ℝ) := by push_cast; rfl
      rw [hjM, abs_le]
      have hj_real : (j : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hj_le
      constructor <;> linarith
    have hmul_le : |(((j : ℤ) - (M : ℤ) : ℤ) : ℝ) * h| ≤ δ := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hjM_abs hh.le).trans hδ
    have hI := abs_le.mp hmul_le
    exact ⟨by linarith, by linarith⟩
  have hsum_le :
      ‖∑ j : Fin (2 * M + 1),
          centeredDiffWeights p q j •
            (u (a + (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) * h) -
              P (a + (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) * h))‖ ≤
        ∑ j : Fin (2 * M + 1),
          |centeredDiffWeights p q j| *
            (C * (|((j : ℝ) - (M : ℝ))| * |h|) ^ (p + 2 * q) /
              ((p + 2 * q - 1).factorial : ℝ)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hrem := norm_sub_taylorWithinEval_Icc_le hlr hu_n ha_mem (hnode_mem j) hC_n
    rw [hn_succ, add_sub_cancel_left, abs_mul] at hrem
    have hjM : (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) = (j : ℝ) - (M : ℝ) := by push_cast; rfl
    simpa only [P, n, hjM] using hrem
  have hcalc := mul_le_mul_of_nonneg_left hsum_le (zpow_nonneg (abs_nonneg h) (-(p : ℤ)))
  change |h| ^ (-(p : ℤ)) *
      ‖∑ j : Fin (2 * M + 1),
          centeredDiffWeights p q j •
            (u (a + (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) * h) -
              P (a + (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) * h))‖ ≤ _
  refine hcalc.trans_eq ?_
  have hterm_eq : ∀ j : Fin (2 * M + 1),
      |centeredDiffWeights p q j| *
          (C * (|((j : ℝ) - (M : ℝ))| * |h|) ^ (p + 2 * q) /
            ((p + 2 * q - 1).factorial : ℝ)) =
        (|centeredDiffWeights p q j| * |((j : ℝ) - (M : ℝ))| ^ (p + 2 * q) /
          ((p + 2 * q - 1).factorial : ℝ)) * (C * |h| ^ (p + 2 * q)) := by
    intro j
    rw [mul_pow]
    ring
  simp_rw [hterm_eq, ← Finset.sum_mul]
  have hpow : |h| ^ (-(p : ℤ)) * |h| ^ (p + 2 * q) = |h| ^ (2 * q) := by
    rw [zpow_neg, zpow_natCast, pow_add, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero p hh.ne'), one_mul]
  rw [centeredDiffErrorConst_def]
  calc
    |h| ^ (-(p : ℤ)) *
        ((∑ j : Fin (2 * M + 1),
            |centeredDiffWeights p q j| * |((j : ℝ) - (M : ℝ))| ^ (p + 2 * q) /
              ((p + 2 * q - 1).factorial : ℝ)) * (C * |h| ^ (p + 2 * q)))
        = (∑ j : Fin (2 * M + 1),
            |centeredDiffWeights p q j| * |((j : ℝ) - (M : ℝ))| ^ (p + 2 * q) /
              ((p + 2 * q - 1).factorial : ℝ)) * C *
            (|h| ^ (-(p : ℤ)) * |h| ^ (p + 2 * q)) := by ring
    _ = (∑ j : Fin (2 * M + 1),
            |centeredDiffWeights p q j| * |((j : ℝ) - (M : ℝ))| ^ (p + 2 * q) /
              ((p + 2 * q - 1).factorial : ℝ)) * C * |h| ^ (2 * q) := by rw [hpow]

/-- **Asymptotic consistency**: for `1 ≤ p`, `1 ≤ q`, and any function `u : ℝ → E` of class
`C^{p + 2 * q}` at `a`, `centeredDiffOp p q h (gridSample a h u) - iteratedDeriv p u a` is
`O(h ^ (2 * q))` along `𝓝[≠] 0`. -/
theorem centeredDiffOp_gridSample_sub_isBigO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {a : ℝ}
    (hu : ContDiffAt ℝ (p + 2 * q) u a) :
    (fun h : ℝ ↦ centeredDiffOp p q h (gridSample a h u) - iteratedDeriv p u a) =O[𝓝[≠] 0]
      (fun h : ℝ ↦ h ^ (2 * q)) := by
  have hu' : ContDiffAt ℝ ((p + 2 * q : ℕ) : WithTop ℕ∞) u a := by
    push_cast
    exact hu
  obtain ⟨U, hU_nhds, hU_cd⟩ := hu'.contDiffOn le_rfl
    (fun h ↦ absurd (WithTop.coe_inj.mp h) (ENat.natCast_ne_top _))
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  have hδ_lt : δ < ε := half_lt_self hε_pos
  have hsub : Set.Icc (a - δ) (a + δ) ⊆ U := by
    intro y hy
    refine hε_ball (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2, hδ_lt]
  have hu_Icc : ContDiffOn ℝ (p + 2 * q) u (Set.Icc (a - δ) (a + δ)) :=
    hU_cd.mono hsub
  have hlr : a - δ < a + δ := by linarith
  have ha_mem : a ∈ Set.Icc (a - δ) (a + δ) := ⟨by linarith, by linarith⟩
  have hcont_deriv :
      ContinuousOn (fun y ↦ ‖iteratedDerivWithin (p + 2 * q) u (Set.Icc (a - δ) (a + δ)) y‖)
        (Set.Icc (a - δ) (a + δ)) :=
    (hu_Icc.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hlr)).norm
  obtain ⟨y₀, _, hy₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hlr.le) hcont_deriv
  let C : ℝ := ‖iteratedDerivWithin (p + 2 * q) u (Set.Icc (a - δ) (a + δ)) y₀‖
  have hC : ∀ y ∈ Set.Icc (a - δ) (a + δ),
      ‖iteratedDerivWithin (p + 2 * q) u (Set.Icc (a - δ) (a + δ)) y‖ ≤ C :=
    fun y hy ↦ hy₀_max hy
  have hderiv_eq :
      iteratedDerivWithin p u (Set.Icc (a - δ) (a + δ)) a = iteratedDeriv p u a :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlr)
      (hu.of_le (by exact_mod_cast Nat.le_add_right p (2 * q))) ha_mem
  have hM_pos : (0 : ℝ) < (centeredHalfWidth p q : ℝ) := by
    exact_mod_cast show 0 < centeredHalfWidth p q by dsimp [centeredHalfWidth]; omega
  rw [Asymptotics.isBigO_iff]
  refine ⟨centeredDiffErrorConst p q * C, ?_⟩
  have hball_mem : Metric.ball (0 : ℝ) (δ / (centeredHalfWidth p q : ℝ)) ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (div_pos hδ_pos hM_pos))
  filter_upwards [self_mem_nhdsWithin, hball_mem] with h (hh_ne : h ≠ 0) hball
  have hh_pos : 0 < |h| := abs_pos.mpr hh_ne
  have hball_lt : |h| < δ / (centeredHalfWidth p q : ℝ) := by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hball
  have hδ_le : (centeredHalfWidth p q : ℝ) * |h| ≤ δ := by
    have := (lt_div_iff₀' hM_pos).mp hball_lt
    exact this.le
  have hle := norm_centeredDiffOp_gridSample_sub_le hp hq hh_pos hδ_le hu_Icc hC
  rw [hderiv_eq] at hle
  simpa only [Real.norm_eq_abs, norm_pow] using hle

end TaylorRemainder

/-! ### 6. Polynomial Exactness and Sharpness Witnesses -/

section Witnesses

/-- **Polynomial exactness**: for `1 ≤ p`, `1 ≤ q`, `h ≠ 0`, and any polynomial `P : ℝ[X]` of
degree strictly less than `p + 2 * q`, `centeredDiffOp p q h` recovers `(derivative^[p] P).eval a`
exactly at every basepoint `a : ℝ`. -/
theorem centeredDiffOp_gridSample_polynomial {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {P : ℝ[X]} (hP : P.degree < p + 2 * q) (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    centeredDiffOp p q h (gridSample a h (fun t ↦ P.eval t)) =
      (Polynomial.derivative^[p] P).eval a := by
  have htay_eq :
      taylorWithinEval (fun t ↦ P.eval t) (p + 2 * q - 1) Set.univ a = fun t ↦ P.eval t := by
    ext t
    have hshift := polynomial_eval_add_eq_sum_derivative P hP a (t - a)
    have hsucc : p + 2 * q - 1 + 1 = p + 2 * q := by omega
    rw [taylor_within_apply, hsucc, add_sub_cancel] at *
    rw [hshift]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDerivWithin_univ, iteratedDeriv_polynomial_eval, smul_eq_mul]
  have hres := centeredDiffOp_gridSample_taylor (fun t ↦ P.eval t) hp hq a hh
  rw [htay_eq, iteratedDeriv_polynomial_eval] at hres
  exact hres

/-- **Monomial exactness witness**: for `1 ≤ p`, `1 ≤ q`, `r < p + 2 * q`, and `h ≠ 0`,
`centeredDiffOp p q h` differentiates `t ↦ t ^ r` with zero truncation error at every `a : ℝ`. -/
theorem centeredDiffOp_gridSample_pow {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hr : r < p + 2 * q) (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    centeredDiffOp p q h (gridSample a h (fun t : ℝ ↦ t ^ r)) =
      iteratedDeriv p (fun t : ℝ ↦ t ^ r) a := by
  have hdeg : (Polynomial.X ^ r : ℝ[X]).degree < p + 2 * q := by
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hr
  have hpoly := centeredDiffOp_gridSample_polynomial hp hq hdeg a hh
  rw [← iteratedDeriv_polynomial_eval (Polynomial.X ^ r : ℝ[X]) p a] at hpoly
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using hpoly

/-- **Sharp leading-error witness at `(p, q) = (1, 1)`**: on `u(t) = t ^ 3`, for every `a : ℝ`
and `h ≠ 0`, the truncation error of `centeredDiffOp 1 1 h` equals `h ^ 2` identically. -/
theorem centeredDiffOp_one_one_cubic_error (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    centeredDiffOp 1 1 h (gridSample a h (fun t : ℝ ↦ t ^ 3)) -
        iteratedDeriv 1 (fun t : ℝ ↦ t ^ 3) a =
      h ^ 2 := by
  rw [centeredDiffOp_one_one h, iteratedDeriv_pow]
  simp only [gridSample_apply, Int.cast_one, one_mul, Int.cast_neg, neg_mul, smul_eq_mul,
    Nat.descFactorial_one, Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 by rfl]
  field_simp [hh]
  ring

/-- **Sharp leading-error witness at `(p, q) = (2, 1)`**: on `u(t) = t ^ 4`, for every `a : ℝ`
and `h ≠ 0`, the truncation error of `centeredDiffOp 2 1 h` equals `2 * h ^ 2` identically. -/
theorem centeredDiffOp_two_one_quartic_error (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    centeredDiffOp 2 1 h (gridSample a h (fun t : ℝ ↦ t ^ 4)) -
        iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4) a =
      2 * h ^ 2 := by
  rw [centeredDiffOp_two_one h, iteratedDeriv_pow]
  simp only [gridSample_apply, Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero,
    Int.cast_neg, neg_mul, smul_eq_mul, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.cast_mul, mul_one, show (4 : ℕ) - 2 = 2 by rfl]
  field_simp [hh]
  ring

end Witnesses

end NumericalAnalysis
