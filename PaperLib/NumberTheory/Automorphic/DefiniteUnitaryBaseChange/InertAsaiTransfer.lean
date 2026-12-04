/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.SplitHeckeTrace
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedOrbitalTransfer

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unramified Inert Quadratic Base Change, Asai $L$-Polynomials, and Pole Dichotomy

At a finite place $v$ of the totally real subfield $E^+$ remaining inert in a CM quadratic
extension $E / E^+$ (unique place $w \mid v$ of $E$, $q_w = q_v^2$), unramified base change from
$\mathrm{U}_n(E^+_v)$ to $\mathrm{GL}_n(E_w)$ interacts with the Asai representations
$\mathrm{As}^\pm$ of $(\mathrm{GL}_n(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})) \rtimes
\mathrm{Gal}(E_w / E^+_v)$ (Flicker 1988, 1991; Goldberg 1994; Labesse 2011, §4.4; Mok 2015, §2.2).
For Satake parameter $\alpha \in (\mathbb{C}^\times)^n$: over $E_w$ ($X = q_w^{-s}$),
$P_{\otimes^2, \alpha}(X) = P_{\mathrm{Sym}^2, \alpha}(X) P_{\wedge^2, \alpha}(X)$ has degree
$n^2 = n(n + 1)/2 + n(n - 1)/2$; over $E^+_v$ ($T = q_v^{-s}$, $T^2 = q_w^{-s}$), $\mathrm{Frob}_v
\mapsto (\mathrm{diag}(\alpha), I_n) \rtimes \sigma$ acts on $\mathrm{As}^\varepsilon$
($\sigma(x \otimes y) = \varepsilon(y \otimes x)$, $\varepsilon = \pm 1$) by $\varepsilon \alpha_i$
on $\mathbb{C}(e_i \otimes e_i)$ and $\bigl(\begin{smallmatrix} 0 & \varepsilon \alpha_i \\
\varepsilon \alpha_j & 0 \end{smallmatrix}\bigr)$ on $\mathbb{C}(e_i \otimes e_j) \oplus
\mathbb{C}(e_j \otimes e_i)$ ($i < j$), giving the degree-$n^2$ signed Asai inverse $L$-polynomial
$P_{\mathrm{As}^\varepsilon, \alpha}(T) = \bigl(\prod_i (1 - \varepsilon \alpha_i T)\bigr)
\bigl(\prod_{i < j} (1 - \alpha_i \alpha_j T^2)\bigr) = P_{\varepsilon \alpha}(T)
P_{\wedge^2, \alpha}(T^2)$, with $P_{\mathrm{As}^+, \alpha}(T) P_{\mathrm{As}^-, \alpha}(T) =
P_{\otimes^2, \alpha}(T^2)$.

This module establishes four unconditional pillars under standard Lean axioms:
1. **Quadratic folding and power-sum parity**: `inertBaseChangeInvPoly`, $P_\beta(X) P_{-\beta}(X)
   = P^{\mathrm{inert}}_\beta(X^2)$, coefficient parity, $p_m(\beta^2) = p_{2m}(\beta)$, odd
   cancellation, and non-vanishing at $N(v)^{-2s}$ on $\mathrm{Re}(s) > 0$.
2. **$\mathrm{GL}_n(E_w)$ square and Flicker–Goldberg–Mok inert Asai $L$-polynomials**:
   `tensorSquareInvPoly`, `exteriorSquareInvPoly`, `symmetricSquareInvPoly`, `signedAsaiInvPoly`,
   `asaiPlusInvPoly`, `asaiMinusInvPoly`, Rankin–Selberg factorizations, $\mathfrak{S}_n$
   invariance, scalar rescaling, exact degrees ($n^2$ for $\mathrm{As}^\pm$), and leading
   coefficients.
3. **Unramified Asai pole criterion and Mok dichotomy**: $T = 1$ vanishing, pole splitting
   $P_{\otimes^2}(z^2) = 0 \iff P_{\mathrm{As}^+}(z) = 0 \lor P_{\mathrm{As}^-}(z) = 0$, Mok (§2.2)
   dichotomy ($\exists i, \alpha_i = 1$ vs.\ $\alpha_i = -1$), paired-block divisibility
   $(1 - \eta^2 T^2)^{\lfloor n / 2 \rfloor} \mid P_{\mathrm{As}^\varepsilon}$, odd-rank jump
   $(1 - T)^{\lfloor n / 2 \rfloor + 1} \mid P_{\mathrm{As}^\eta}$ ($\eta^2 = 1$), and rank-$1$
   dichotomy.
4. **Low-rank formulas and sharpness witnesses**: rank-$1, 2, 3$ formulas, non-vanishing on
   $\alpha = 2$, rank-$1$ $\eta = \pm 1$, rank-$2$ $\alpha = (1, -1)$ ($1 - T^4$), odd rank-$3$
   $\eta = -1$ ($\alpha = (-2, -1, -1/2)$), $\eta^2 = 1$ sharpness, and degree drops.

## Main definitions

- `inertBaseChangeInvPoly`, `tensorSquareInvPoly`, `exteriorSquareInvPoly`,
  `symmetricSquareInvPoly`, `signedAsaiInvPoly`, `asaiPlusInvPoly`, `asaiMinusInvPoly` (all in
  `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange`).

## Main results

- `unramifiedSatakeInvPoly_mul_neg_eq_inertBaseChange_comp_sq`,
  `inertBaseChangeInvPoly_satakePowerSum_sq`,
  `inertBaseChangeInvPoly_heightOneSpectrum_eval_ne_zero_of_re_pos`.
- `tensorSquareInvPoly_eq_symmetricSquare_mul_exterior`,
  `signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq`,
  `asaiPlusInvPoly_mul_asaiMinusInvPoly`, `signedAsaiInvPoly_natDegree_of_ne_zero`,
  `signedAsaiInvPoly_leadingCoeff_of_ne_zero`.
- `tensorSquareInvPoly_eval_sq_eq_zero_iff_asai`,
  `signedAsaiInvPoly_dichotomy_of_exterior_eval_one_ne_zero`,
  `exteriorSquareInvPoly_pow_dvd_inertTwistedSatakeTuple`,
  `signedAsaiInvPoly_pow_succ_dvd_inertTwistedSatakeTuple_of_odd`,
  `signedAsaiInvPoly_dichotomy_inertTwistedSatakeTuple_one`.
- `asaiInvPoly_sharpness_rank_one_dichotomy`, `asaiInvPoly_sharpness_rank_two_one_neg_one`,
  `asaiInvPoly_sharpness_rank_three_symplectic`, `asaiInvPoly_sharpness_natDegree_lt`.

## References

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Ann. of Math. Stud. **120**, Princeton Univ. Press (1989), ISBN 978-0-691-08517-3.
- Y. Z. Flicker, *Twisted tensors and Euler products*, Bull. Soc. Math. France **116** (1988),
  no. 3, 295–313, `doi:10.24033/bsmf.2099`.
- Y. Z. Flicker, *On distinguished representations*, J. Reine Angew. Math. **418** (1991), 139–172,
  `doi:10.1515/crll.1991.418.139`.
- D. Goldberg, *Some results on reducibility for unitary groups and local Asai $L$-functions*,
  J. Reine Angew. Math. **448** (1994), 65–95, `doi:10.1515/crll.1994.448.65`.
- J.-P. Labesse, *Changement de base CM et séries discrètes*, in *On the Stabilization of the
  Trace Formula*, Vol. 1, International Press (2011), ISBN 978-1-57146-227-5, §4.4.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Univ. Press (1995),
  ISBN 978-0-19-853489-1, Ch. I, §2.
- C. P. Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, Mem.
  Amer. Math. Soc. **235** (2015), no. 1108, `doi:10.1090/memo/1108`, §2.2.

## Tags

Asai L-function, symmetric square, exterior square, Rankin-Selberg, quadratic base change, unitary
-/

public noncomputable section

open Complex IsDedekindDomain NumberField Polynomial
open scoped BigOperators NumberField

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Quadratic Base-Change Polynomial Folding and Power-Sum Parity at Inert Places -/

section InertQuadraticFolding

/-- Quadratic-folded inverse Satake polynomial
$P^{\mathrm{inert}}_\beta(X) = \prod_{j = 0}^{n - 1} (1 - \beta_j^2 X) \in \mathbb{C}[X]$. -/
@[expose] def inertBaseChangeInvPoly {n : ℕ} (β : Fin n → ℂ) : ℂ[X] :=
  ∏ j : Fin n, (1 - C (β j ^ 2) * X)

/-- `inertBaseChangeInvPoly β` equals `AutomorphicForm.unramifiedSatakeInvPoly` on $\beta^2$. -/
theorem inertBaseChangeInvPoly_eq_unramifiedSatakeInvPoly_sq {n : ℕ} (β : Fin n → ℂ) :
    inertBaseChangeInvPoly β = AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ β j ^ 2) := by
  rw [inertBaseChangeInvPoly, AutomorphicForm.unramifiedSatakeInvPoly_def]

/-- At $X = 0$, `inertBaseChangeInvPoly β` evaluates to $1$. -/
@[simp] theorem inertBaseChangeInvPoly_eval_zero {n : ℕ} (β : Fin n → ℂ) :
    (inertBaseChangeInvPoly β).eval 0 = 1 := by
  rw [inertBaseChangeInvPoly_eq_unramifiedSatakeInvPoly_sq,
    AutomorphicForm.eval_zero_unramifiedSatakeInvPoly]

/-- `inertBaseChangeInvPoly β` is unconditionally nonzero in $\mathbb{C}[X]$. -/
theorem inertBaseChangeInvPoly_ne_zero {n : ℕ} (β : Fin n → ℂ) : inertBaseChangeInvPoly β ≠ 0 :=
  fun h ↦ by have h0 := congrArg (eval 0) h; simp at h0

/-- Point evaluation formula `(inertBaseChangeInvPoly β).eval z = ∏ j, (1 - β j ^ 2 * z)`. -/
theorem inertBaseChangeInvPoly_eval {n : ℕ} (β : Fin n → ℂ) (z : ℂ) :
    (inertBaseChangeInvPoly β).eval z = ∏ j : Fin n, (1 - β j ^ 2 * z) := by
  rw [inertBaseChangeInvPoly_eq_unramifiedSatakeInvPoly_sq,
    localEulerFactor_eval_unramifiedSatakeInvPoly]

/-- Negating every coordinate of $\beta$ leaves `inertBaseChangeInvPoly` invariant. -/
@[simp] theorem inertBaseChangeInvPoly_neg {n : ℕ} (β : Fin n → ℂ) :
    inertBaseChangeInvPoly (fun j ↦ -β j) = inertBaseChangeInvPoly β := by
  simp only [inertBaseChangeInvPoly, neg_sq]

/-- Weyl-group $\mathfrak{S}_n$-permutation invariance of `inertBaseChangeInvPoly`. -/
theorem inertBaseChangeInvPoly_comp_perm {n : ℕ} (β : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    inertBaseChangeInvPoly (β ∘ σ) = inertBaseChangeInvPoly β :=
  Equiv.prod_comp σ fun j ↦ 1 - C (β j ^ 2) * X

/-- Equal split Satake multisets yield identical `inertBaseChangeInvPoly` polynomials. -/
theorem inertBaseChangeInvPoly_eq_of_splitSatakeMultiset_eq {n : ℕ} {β₁ β₂ : Fin n → ℂ}
    (hmul : splitSatakeMultiset β₁ = splitSatakeMultiset β₂) :
    inertBaseChangeInvPoly β₁ = inertBaseChangeInvPoly β₂ := by
  obtain ⟨σ, rfl⟩ := (splitSatakeMultiset_eq_iff_exists_perm β₁ β₂).mp hmul
  exact inertBaseChangeInvPoly_comp_perm β₂ σ

/-- Well-definedness of `inertBaseChangeInvPoly` from `AutomorphicForm.unramifiedSatakeInvPoly`. -/
theorem inertBaseChangeInvPoly_eq_of_unramifiedSatakeInvPoly_eq {n : ℕ} {β₁ β₂ : Fin n → ℂ}
    (hpoly : AutomorphicForm.unramifiedSatakeInvPoly β₁ =
      AutomorphicForm.unramifiedSatakeInvPoly β₂) :
    inertBaseChangeInvPoly β₁ = inertBaseChangeInvPoly β₂ :=
  inertBaseChangeInvPoly_eq_of_splitSatakeMultiset_eq
    ((splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq β₁ β₂).mpr hpoly)

/-- Scalar rescaling: scaling $\beta$ by $c$ composes `inertBaseChangeInvPoly β` with $c^2 X$. -/
theorem inertBaseChangeInvPoly_mul_left {n : ℕ} (c : ℂ) (β : Fin n → ℂ) :
    inertBaseChangeInvPoly (fun j ↦ c * β j) = (inertBaseChangeInvPoly β).comp (C (c ^ 2) * X) := by
  rw [inertBaseChangeInvPoly_eq_unramifiedSatakeInvPoly_sq,
    inertBaseChangeInvPoly_eq_unramifiedSatakeInvPoly_sq, ← unramifiedSatakeInvPoly_mul_left]
  exact congrArg AutomorphicForm.unramifiedSatakeInvPoly (funext fun _ ↦ by ring)

/-- When all entries $\beta_j \neq 0$, `inertBaseChangeInvPoly β` has degree $n$. -/
theorem inertBaseChangeInvPoly_natDegree_of_ne_zero {n : ℕ} {β : Fin n → ℂ}
    (hβ : ∀ j : Fin n, β j ≠ 0) : (inertBaseChangeInvPoly β).natDegree = n := by
  rw [inertBaseChangeInvPoly_eq_unramifiedSatakeInvPoly_sq]
  exact natDegree_unramifiedSatakeInvPoly_of_ne_zero fun j ↦ pow_ne_zero 2 (hβ j)

/-- **Quadratic Base-Change Polynomial Folding Identity**:
$\prod_j (1 - \beta_j X) \cdot \prod_j (1 + \beta_j X) = \prod_j (1 - \beta_j^2 X^2)$. -/
theorem unramifiedSatakeInvPoly_mul_neg_eq_inertBaseChange_comp_sq {n : ℕ} (β : Fin n → ℂ) :
    AutomorphicForm.unramifiedSatakeInvPoly β *
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ -β j) =
      (inertBaseChangeInvPoly β).comp (X ^ 2) := by
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def, AutomorphicForm.unramifiedSatakeInvPoly_def,
    inertBaseChangeInvPoly, ← Finset.prod_mul_distrib, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, map_neg, map_pow]; ring

/-- Pointwise quadratic evaluation folding: `P_inert(z^2) = P_β(z) * P_{-β}(z)`. -/
theorem inertBaseChangeInvPoly_eval_sq {n : ℕ} (β : Fin n → ℂ) (z : ℂ) :
    (inertBaseChangeInvPoly β).eval (z ^ 2) =
      (AutomorphicForm.unramifiedSatakeInvPoly β).eval z *
        (AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ -β j)).eval z := by
  have h := congrArg (eval z) (unramifiedSatakeInvPoly_mul_neg_eq_inertBaseChange_comp_sq β)
  rw [eval_mul, eval_comp, eval_pow, eval_X] at h; exact h.symm

private lemma coeff_comp_X_sq_even (P : ℂ[X]) (m : ℕ) :
    (P.comp (X ^ 2)).coeff (2 * m) = P.coeff m := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => rw [Polynomial.add_comp, coeff_add, coeff_add, ihp, ihq]
  | monomial k a =>
    rw [Polynomial.monomial_comp, ← pow_mul, coeff_C_mul, coeff_X_pow, coeff_monomial,
      Finsupp.single_apply]
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [show 2 * m ≠ 2 * k by omega, hkm]

private lemma coeff_comp_X_sq_odd (P : ℂ[X]) (m : ℕ) :
    (P.comp (X ^ 2)).coeff (2 * m + 1) = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => rw [Polynomial.add_comp, coeff_add, ihp, ihq, add_zero]
  | monomial k a =>
    rw [Polynomial.monomial_comp, ← pow_mul, coeff_C_mul, coeff_X_pow]
    simp [show 2 * m + 1 ≠ 2 * k by omega]

/-- Even-degree coefficient `[X^{2m}] (P_β(X) P_{-β}(X)) = [X^m] P_inert(X)`. -/
theorem inertBaseChangeInvPoly_even_coeff_mul_neg {n : ℕ} (β : Fin n → ℂ) (m : ℕ) :
    (AutomorphicForm.unramifiedSatakeInvPoly β *
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ -β j)).coeff (2 * m) =
      (inertBaseChangeInvPoly β).coeff m := by
  rw [unramifiedSatakeInvPoly_mul_neg_eq_inertBaseChange_comp_sq, coeff_comp_X_sq_even]

/-- Odd-degree coefficient `[X^{2m + 1}] (P_β(X) P_{-β}(X)) = 0`. -/
theorem inertBaseChangeInvPoly_odd_coeff_mul_neg_eq_zero {n : ℕ} (β : Fin n → ℂ) (m : ℕ) :
    (AutomorphicForm.unramifiedSatakeInvPoly β *
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ -β j)).coeff (2 * m + 1) = 0 := by
  rw [unramifiedSatakeInvPoly_mul_neg_eq_inertBaseChange_comp_sq, coeff_comp_X_sq_odd]

/-- **Satake Power-Sum Doubling**: $p_m(\beta^2) = p_{2m}(\beta)$. -/
theorem inertBaseChangeInvPoly_satakePowerSum_sq {n : ℕ} (β : Fin n → ℂ) (m : ℕ) :
    satakePowerSum (fun j ↦ β j ^ 2) m = satakePowerSum β (2 * m) := by
  rw [satakePowerSum_eq_trace_diagonal_pow, satakePowerSum_eq_trace_diagonal_pow,
    Matrix.diagonal_pow, Matrix.diagonal_pow, Matrix.trace_diagonal, Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun j _ ↦ (pow_mul (β j) 2 m).symm

/-- Even-exponent Satake power sums reinforce: $p_{2m}(\beta) + p_{2m}(-\beta) = 2 p_m(\beta^2)$. -/
theorem inertBaseChangeInvPoly_satakePowerSum_even_add_neg {n : ℕ} (β : Fin n → ℂ) (m : ℕ) :
    satakePowerSum β (2 * m) + satakePowerSum (fun j ↦ -β j) (2 * m) =
      2 * satakePowerSum (fun j ↦ β j ^ 2) m := by
  rw [show satakePowerSum (fun j ↦ -β j) (2 * m) = satakePowerSum β (2 * m) by
      simpa [neg_one_mul, pow_mul] using satakePowerSum_smul (-1) β (2 * m),
    ← inertBaseChangeInvPoly_satakePowerSum_sq, two_mul]

/-- **Alternating Odd Power-Sum Cancellation**: $p_{2m + 1}(\beta) + p_{2m + 1}(-\beta) = 0$. -/
theorem inertBaseChangeInvPoly_satakePowerSum_odd_add_neg {n : ℕ} (β : Fin n → ℂ) (m : ℕ) :
    satakePowerSum β (2 * m + 1) + satakePowerSum (fun j ↦ -β j) (2 * m + 1) = 0 := by
  rw [show satakePowerSum (fun j ↦ -β j) (2 * m + 1) = -satakePowerSum β (2 * m + 1) by
      simpa [neg_one_mul, pow_succ, pow_mul] using satakePowerSum_smul (-1) β (2 * m + 1),
    add_neg_cancel]

private lemma heightOneSpectrum_cpow_neg_two_mul {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    (Ideal.absNorm v.asIdeal : ℂ) ^ (-2 * s) = ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ 2 := by
  have h2 := two_le_absNorm_heightOneSpectrum v
  rw [sq, ← Complex.cpow_add (-s) (-s) (Nat.cast_ne_zero.mpr (by omega))]; congr 1; ring

/-- Inert-place local Euler factor folding at a height-one prime $v$ of $\mathcal{O}_F$:
$P^{\mathrm{inert}}_\beta(N(v)^{-2s}) = P_\beta(N(v)^{-s}) P_{-\beta}(N(v)^{-s})$. -/
theorem inertBaseChangeInvPoly_heightOneSpectrum_eval_cpow_neg_two_mul
    {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {n : ℕ} (β : Fin n → ℂ) (s : ℂ) :
    (inertBaseChangeInvPoly β).eval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-2 * s)) =
      (AutomorphicForm.unramifiedSatakeInvPoly β).eval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) *
        (AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ -β j)).eval
          ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  rw [heightOneSpectrum_cpow_neg_two_mul, inertBaseChangeInvPoly_eval_sq]

/-- Non-vanishing of `(inertBaseChangeInvPoly β).eval (N(v)^(-2s))` on $0 < \mathrm{Re}(s)$
whenever $\|\beta_j\| \le 1$ for all $j$. -/
theorem inertBaseChangeInvPoly_heightOneSpectrum_eval_ne_zero_of_re_pos
    {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {n : ℕ} {β : Fin n → ℂ} (hβ : ∀ j : Fin n, ‖β j‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    (inertBaseChangeInvPoly β).eval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-2 * s)) ≠ 0 := by
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast two_le_absNorm_heightOneSpectrum v
  have hnorm_z : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
    rw [show (Ideal.absNorm v.asIdeal : ℂ) = ((Ideal.absNorm v.asIdeal : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith) (-s), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_lt_zero.mpr hs)
  rw [inertBaseChangeInvPoly_heightOneSpectrum_eval_cpow_neg_two_mul]
  exact mul_ne_zero
    (localEulerFactor_eval_ne_zero_of_norm_mul_lt_one fun j ↦
      (mul_le_of_le_one_left (norm_nonneg _) (hβ j)).trans_lt hnorm_z)
    (localEulerFactor_eval_ne_zero_of_norm_mul_lt_one fun j ↦ by
      rw [norm_neg]; exact (mul_le_of_le_one_left (norm_nonneg _) (hβ j)).trans_lt hnorm_z)

end InertQuadraticFolding

/-! ### 2. $\mathrm{GL}_n(E_w)$ Square Polynomials and Flicker–Goldberg–Mok Inert Asai
$L$-Polynomials -/

section TensorSymmetricExteriorAsai

/-- Rankin–Selberg tensor-square local inverse $L$-polynomial over $E_w$:
$P_{\otimes^2, \alpha}(X) = \prod_{i, j} (1 - \alpha_i \alpha_j X) \in \mathbb{C}[X]$. -/
@[expose] def tensorSquareInvPoly {n : ℕ} (α : Fin n → ℂ) : ℂ[X] :=
  ∏ i : Fin n, ∏ j : Fin n, (1 - C (α i * α j) * X)

/-- Exterior-square ($\wedge^2$) local inverse $L$-polynomial over $E_w$:
$P_{\wedge^2, \alpha}(X) = \prod_{i < j} (1 - \alpha_i \alpha_j X) \in \mathbb{C}[X]$. -/
@[expose] def exteriorSquareInvPoly {n : ℕ} (α : Fin n → ℂ) : ℂ[X] :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - C (α i * α j) * X)

/-- Symmetric-square ($\mathrm{Sym}^2$) local inverse $L$-polynomial over $E_w$:
$P_{\mathrm{Sym}^2, \alpha}(X) = \bigl(\prod_i (1 - \alpha_i^2 X)\bigr)
P_{\wedge^2, \alpha}(X) \in \mathbb{C}[X]$. -/
@[expose] def symmetricSquareInvPoly {n : ℕ} (α : Fin n → ℂ) : ℂ[X] :=
  (∏ i : Fin n, (1 - C (α i ^ 2) * X)) * exteriorSquareInvPoly α

/-- Flicker–Goldberg–Mok signed Asai local inverse $L$-polynomial at an unramified inert place
$v$ (in $T = q_v^{-s}$): $P_{\mathrm{As}^\varepsilon, \alpha}(T) =
\bigl(\prod_i (1 - \varepsilon \alpha_i T)\bigr) \bigl(\prod_{i < j} (1 - \alpha_i \alpha_j
T^2)\bigr) \in \mathbb{C}[T]$. -/
@[expose] def signedAsaiInvPoly {n : ℕ} (ε : ℂ) (α : Fin n → ℂ) : ℂ[X] :=
  (∏ i : Fin n, (1 - C (ε * α i) * X)) *
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - C (α i * α j) * X ^ 2)

/-- Positive (conjugate-orthogonal) Asai local inverse $L$-polynomial:
$P_{\mathrm{As}^+, \alpha}(T) = P_{\mathrm{As}^{+1}, \alpha}(T)$. -/
@[expose] def asaiPlusInvPoly {n : ℕ} (α : Fin n → ℂ) : ℂ[X] := signedAsaiInvPoly 1 α

/-- Negative (conjugate-symplectic) Asai local inverse $L$-polynomial:
$P_{\mathrm{As}^-, \alpha}(T) = P_{\mathrm{As}^{-1}, \alpha}(T)$. -/
@[expose] def asaiMinusInvPoly {n : ℕ} (α : Fin n → ℂ) : ℂ[X] := signedAsaiInvPoly (-1) α

/-- Factorization of `symmetricSquareInvPoly α` into
`inertBaseChangeInvPoly α * exteriorSquareInvPoly α`. -/
theorem symmetricSquareInvPoly_eq_inertBaseChange_mul_exterior {n : ℕ} (α : Fin n → ℂ) :
    symmetricSquareInvPoly α = inertBaseChangeInvPoly α * exteriorSquareInvPoly α := rfl

/-- `exteriorSquareInvPoly α` divides `symmetricSquareInvPoly α`. -/
theorem exteriorSquareInvPoly_dvd_symmetricSquareInvPoly {n : ℕ} (α : Fin n → ℂ) :
    exteriorSquareInvPoly α ∣ symmetricSquareInvPoly α := ⟨inertBaseChangeInvPoly α, mul_comm _ _⟩

/-- **Exact Diagonal / Off-Diagonal Decomposition of `signedAsaiInvPoly`**:
$P_{\mathrm{As}^\varepsilon, \alpha}(T) = P_{\varepsilon \alpha}(T) \,
P_{\wedge^2, \alpha}(T^2)$. -/
theorem signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq {n : ℕ} (ε : ℂ)
    (α : Fin n → ℂ) :
    signedAsaiInvPoly ε α =
      AutomorphicForm.unramifiedSatakeInvPoly (fun i ↦ ε * α i) *
        (exteriorSquareInvPoly α).comp (X ^ 2) := by
  rw [signedAsaiInvPoly, AutomorphicForm.unramifiedSatakeInvPoly_def, exteriorSquareInvPoly,
    Polynomial.prod_comp]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [Polynomial.prod_comp]
  exact Finset.prod_congr rfl fun j _ ↦ by
    simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_comp]

/-- At sign $\varepsilon = 1$, `signedAsaiInvPoly 1 α = asaiPlusInvPoly α`. -/
@[simp] theorem signedAsaiInvPoly_one {n : ℕ} (α : Fin n → ℂ) :
    signedAsaiInvPoly 1 α = asaiPlusInvPoly α := rfl

/-- At sign $\varepsilon = -1$, `signedAsaiInvPoly (-1) α = asaiMinusInvPoly α`. -/
@[simp] theorem signedAsaiInvPoly_neg_one {n : ℕ} (α : Fin n → ℂ) :
    signedAsaiInvPoly (-1) α = asaiMinusInvPoly α := rfl

/-- At $\varepsilon = 0$, `signedAsaiInvPoly 0 α = (exteriorSquareInvPoly α).comp (X ^ 2)`. -/
@[simp] theorem signedAsaiInvPoly_zero {n : ℕ} (α : Fin n → ℂ) :
    signedAsaiInvPoly 0 α = (exteriorSquareInvPoly α).comp (X ^ 2) := by
  rw [signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq]
  simp [AutomorphicForm.unramifiedSatakeInvPoly_def]

/-- Sign negation substitutes $T \mapsto -T$:
$P_{\mathrm{As}^{-\varepsilon}, \alpha}(T) = P_{\mathrm{As}^\varepsilon, \alpha}(-T)$. -/
theorem signedAsaiInvPoly_neg_eps {n : ℕ} (ε : ℂ) (α : Fin n → ℂ) :
    signedAsaiInvPoly (-ε) α = (signedAsaiInvPoly ε α).comp (-X) := by
  rw [signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq,
    signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq, Polynomial.mul_comp,
    Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp, neg_sq]
  congr 1
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def, AutomorphicForm.unramifiedSatakeInvPoly_def,
    Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, neg_mul, map_neg]; ring

/-- `asaiMinusInvPoly α` equals `(asaiPlusInvPoly α).comp (-X)`. -/
theorem asaiMinusInvPoly_eq_asaiPlusInvPoly_comp_neg {n : ℕ} (α : Fin n → ℂ) :
    asaiMinusInvPoly α = (asaiPlusInvPoly α).comp (-X) := signedAsaiInvPoly_neg_eps 1 α

/-- Negating $\alpha \mapsto -\alpha$ flips the Asai sign $\varepsilon \mapsto -\varepsilon$. -/
theorem signedAsaiInvPoly_neg_tuple {n : ℕ} (ε : ℂ) (α : Fin n → ℂ) :
    signedAsaiInvPoly ε (fun i ↦ -α i) = signedAsaiInvPoly (-ε) α := by
  simp only [signedAsaiInvPoly, mul_neg, neg_mul, neg_neg]

/-- `(exteriorSquareInvPoly α).comp (X ^ 2)` divides `signedAsaiInvPoly ε α`. -/
theorem exteriorSquareInvPoly_comp_sq_dvd_signedAsaiInvPoly {n : ℕ} (ε : ℂ) (α : Fin n → ℂ) :
    (exteriorSquareInvPoly α).comp (X ^ 2) ∣ signedAsaiInvPoly ε α := by
  rw [signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq]; exact dvd_mul_left _ _

/-- `AutomorphicForm.unramifiedSatakeInvPoly (fun i ↦ ε * α i)` divides `signedAsaiInvPoly ε α`. -/
theorem unramifiedSatakeInvPoly_dvd_signedAsaiInvPoly {n : ℕ} (ε : ℂ) (α : Fin n → ℂ) :
    AutomorphicForm.unramifiedSatakeInvPoly (fun i ↦ ε * α i) ∣ signedAsaiInvPoly ε α := by
  rw [signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq]; exact dvd_mul_right _ _

/-- Constant term evaluation `(tensorSquareInvPoly α).eval 0 = 1`. -/
@[simp] theorem tensorSquareInvPoly_eval_zero {n : ℕ} (α : Fin n → ℂ) :
    (tensorSquareInvPoly α).eval 0 = 1 := by simp [tensorSquareInvPoly, eval_prod]

/-- Constant term evaluation `(exteriorSquareInvPoly α).eval 0 = 1`. -/
@[simp] theorem exteriorSquareInvPoly_eval_zero {n : ℕ} (α : Fin n → ℂ) :
    (exteriorSquareInvPoly α).eval 0 = 1 := by simp [exteriorSquareInvPoly, eval_prod]

/-- Constant term evaluation `(symmetricSquareInvPoly α).eval 0 = 1`. -/
@[simp] theorem symmetricSquareInvPoly_eval_zero {n : ℕ} (α : Fin n → ℂ) :
    (symmetricSquareInvPoly α).eval 0 = 1 := by
  rw [symmetricSquareInvPoly_eq_inertBaseChange_mul_exterior, eval_mul]; simp

/-- Constant term evaluation `(signedAsaiInvPoly ε α).eval 0 = 1`. -/
@[simp] theorem signedAsaiInvPoly_eval_zero {n : ℕ} (ε : ℂ) (α : Fin n → ℂ) :
    (signedAsaiInvPoly ε α).eval 0 = 1 := by
  rw [signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq, eval_mul, eval_comp]
  simp [AutomorphicForm.eval_zero_unramifiedSatakeInvPoly]

/-- Constant term evaluation `(asaiPlusInvPoly α).eval 0 = 1`. -/
@[simp] theorem asaiPlusInvPoly_eval_zero {n : ℕ} (α : Fin n → ℂ) :
    (asaiPlusInvPoly α).eval 0 = 1 := signedAsaiInvPoly_eval_zero 1 α

/-- Constant term evaluation `(asaiMinusInvPoly α).eval 0 = 1`. -/
@[simp] theorem asaiMinusInvPoly_eval_zero {n : ℕ} (α : Fin n → ℂ) :
    (asaiMinusInvPoly α).eval 0 = 1 := signedAsaiInvPoly_eval_zero (-1) α

/-- `tensorSquareInvPoly α` is unconditionally nonzero in $\mathbb{C}[X]$. -/
theorem tensorSquareInvPoly_ne_zero {n : ℕ} (α : Fin n → ℂ) : tensorSquareInvPoly α ≠ 0 :=
  fun h ↦ by have h0 := congrArg (eval 0) h; simp at h0

/-- `exteriorSquareInvPoly α` is unconditionally nonzero in $\mathbb{C}[X]$. -/
theorem exteriorSquareInvPoly_ne_zero {n : ℕ} (α : Fin n → ℂ) : exteriorSquareInvPoly α ≠ 0 :=
  fun h ↦ by have h0 := congrArg (eval 0) h; simp at h0

/-- `symmetricSquareInvPoly α` is unconditionally nonzero in $\mathbb{C}[X]$. -/
theorem symmetricSquareInvPoly_ne_zero {n : ℕ} (α : Fin n → ℂ) : symmetricSquareInvPoly α ≠ 0 :=
  fun h ↦ by have h0 := congrArg (eval 0) h; simp at h0

/-- `signedAsaiInvPoly ε α` is unconditionally nonzero in $\mathbb{C}[X]$. -/
theorem signedAsaiInvPoly_ne_zero {n : ℕ} (ε : ℂ) (α : Fin n → ℂ) : signedAsaiInvPoly ε α ≠ 0 :=
  fun h ↦ by have h0 := congrArg (eval 0) h; simp at h0

/-- `asaiPlusInvPoly α` is unconditionally nonzero in $\mathbb{C}[X]$. -/
theorem asaiPlusInvPoly_ne_zero {n : ℕ} (α : Fin n → ℂ) : asaiPlusInvPoly α ≠ 0 :=
  signedAsaiInvPoly_ne_zero 1 α

/-- `asaiMinusInvPoly α` is unconditionally nonzero in $\mathbb{C}[X]$. -/
theorem asaiMinusInvPoly_ne_zero {n : ℕ} (α : Fin n → ℂ) : asaiMinusInvPoly α ≠ 0 :=
  signedAsaiInvPoly_ne_zero (-1) α

private lemma prod_sigma_swap {n : ℕ} {M : Type*} [CommMonoid M] (g : Fin n → Fin n → M) :
    (∏ i : Fin n, ∏ j ∈ Finset.Iio i, g i j) = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, g j i := by
  rw [Finset.prod_sigma', Finset.prod_sigma']
  exact Finset.prod_bij (fun p _ ↦ (⟨p.2, p.1⟩ : Σ _ : Fin n, Fin n))
    (fun p hp ↦ by simpa only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
      true_and] using hp)
    (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
    (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio,
      Finset.mem_Ioi, true_and] using hq, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma univ_fin_partition_lt (n : ℕ) (i : Fin n) :
    (Finset.univ : Finset (Fin n)) = insert i (Finset.Ioi i ∪ Finset.Iio i) ∧
      i ∉ Finset.Ioi i ∪ Finset.Iio i ∧ Disjoint (Finset.Ioi i) (Finset.Iio i) := by
  refine ⟨?_, by simp, Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    simp only [Finset.mem_Ioi, Finset.mem_Iio] at hj1 hj2; exact lt_asymm hj1 hj2⟩
  ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioi,
    Finset.mem_Iio, true_iff]
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · exact Or.inr (Or.inr hlt)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hgt)

/-- **Exact $\mathrm{GL}_n(E_w)$ Tensor-Square Factorization**:
$P_{\otimes^2, \alpha}(X) = P_{\mathrm{Sym}^2, \alpha}(X) \cdot P_{\wedge^2, \alpha}(X)$. -/
theorem tensorSquareInvPoly_eq_symmetricSquare_mul_exterior {n : ℕ} (α : Fin n → ℂ) :
    tensorSquareInvPoly α = symmetricSquareInvPoly α * exteriorSquareInvPoly α := by
  let g : Fin n → Fin n → ℂ[X] := fun i j ↦ 1 - C (α i * α j) * X
  have hrow : ∀ i : Fin n, (∏ j : Fin n, g i j) =
      (1 - C (α i ^ 2) * X) * (∏ j ∈ Finset.Ioi i, g i j) * (∏ j ∈ Finset.Iio i, g i j) := by
    intro i; obtain ⟨huniv, hnotMem, hdisj⟩ := univ_fin_partition_lt n i
    rw [huniv, Finset.prod_insert hnotMem, Finset.prod_union hdisj, ← mul_assoc]
    congr 2; dsimp only [g]; rw [sq]
  change (∏ i : Fin n, ∏ j : Fin n, g i j) = _
  simp_rw [hrow, Finset.prod_mul_distrib]; rw [prod_sigma_swap g]
  have hsym : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, g j i) = exteriorSquareInvPoly α :=
    Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
      dsimp only [g]; rw [mul_comm (α j) (α i)]
  rw [hsym]; rfl

/-- Equivalent $\mathrm{GL}_n(E_w)$ decomposition `tensorSquareInvPoly α =
inertBaseChangeInvPoly α * exteriorSquareInvPoly α ^ 2`. -/
theorem tensorSquareInvPoly_eq_inertBaseChange_mul_exterior_sq {n : ℕ} (α : Fin n → ℂ) :
    tensorSquareInvPoly α = inertBaseChangeInvPoly α * exteriorSquareInvPoly α ^ 2 := by
  rw [tensorSquareInvPoly_eq_symmetricSquare_mul_exterior,
    symmetricSquareInvPoly_eq_inertBaseChange_mul_exterior, sq, mul_assoc]

/-- **General Opposite-Sign Asai Product Identity**:
$P_{\mathrm{As}^\varepsilon, \alpha}(T) P_{\mathrm{As}^{-\varepsilon}, \alpha}(T) =
P^{\mathrm{inert}}_{\varepsilon \alpha}(T^2) \, P_{\wedge^2, \alpha}(T^2)^2$. -/
theorem signedAsaiInvPoly_mul_neg {n : ℕ} (ε : ℂ) (α : Fin n → ℂ) :
    signedAsaiInvPoly ε α * signedAsaiInvPoly (-ε) α =
      (inertBaseChangeInvPoly (fun i ↦ ε * α i)).comp (X ^ 2) *
        (exteriorSquareInvPoly α ^ 2).comp (X ^ 2) := by
  rw [signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq,
    signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq, Polynomial.pow_comp]
  have hneg : (fun i : Fin n ↦ -ε * α i) = fun i ↦ -(ε * α i) := funext fun i ↦ neg_mul ε (α i)
  rw [hneg, mul_mul_mul_comm, unramifiedSatakeInvPoly_mul_neg_eq_inertBaseChange_comp_sq, ← sq]

/-- **Flicker–Mok Rankin–Selberg Asai Factorization ($\varepsilon^2 = 1$)**:
$P_{\mathrm{As}^\varepsilon, \alpha}(T) P_{\mathrm{As}^{-\varepsilon}, \alpha}(T) =
P_{\otimes^2, \alpha}(T^2)$ whenever $\varepsilon^2 = 1$ (Flicker 1988; Mok 2015, §2.2). -/
theorem signedAsaiInvPoly_mul_neg_of_sq_eq_one {n : ℕ} {ε : ℂ} (hε : ε ^ 2 = 1) (α : Fin n → ℂ) :
    signedAsaiInvPoly ε α * signedAsaiInvPoly (-ε) α = (tensorSquareInvPoly α).comp (X ^ 2) := by
  rw [signedAsaiInvPoly_mul_neg, tensorSquareInvPoly_eq_inertBaseChange_mul_exterior_sq,
    Polynomial.mul_comp]
  congr 2; rw [inertBaseChangeInvPoly_mul_left, hε, map_one, one_mul, Polynomial.comp_X]

/-- **Canonical Flicker–Mok Rankin–Selberg Factorization of $\mathrm{As}^+$ and $\mathrm{As}^-$**:
$P_{\mathrm{As}^+, \alpha}(T) P_{\mathrm{As}^-, \alpha}(T) = P_{\otimes^2, \alpha}(T^2)$. -/
theorem asaiPlusInvPoly_mul_asaiMinusInvPoly {n : ℕ} (α : Fin n → ℂ) :
    asaiPlusInvPoly α * asaiMinusInvPoly α = (tensorSquareInvPoly α).comp (X ^ 2) :=
  signedAsaiInvPoly_mul_neg_of_sq_eq_one (one_pow 2) α

/-- Inert-place Euler factor factorization at a height-one prime $v$ ($q_w = q_v^2$):
$P_{\mathrm{As}^+, \alpha}(N(v)^{-s}) P_{\mathrm{As}^-, \alpha}(N(v)^{-s}) =
P_{\otimes^2, \alpha}(N(v)^{-2s})$. -/
theorem asaiPlusInvPoly_mul_asaiMinusInvPoly_heightOneSpectrum
    {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {n : ℕ} (α : Fin n → ℂ) (s : ℂ) :
    (asaiPlusInvPoly α).eval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) *
        (asaiMinusInvPoly α).eval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) =
      (tensorSquareInvPoly α).eval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-2 * s)) := by
  have h := congrArg (eval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))
    (asaiPlusInvPoly_mul_asaiMinusInvPoly α)
  rw [eval_mul, eval_comp, eval_pow, eval_X, ← heightOneSpectrum_cpow_neg_two_mul] at h; exact h

/-- Weyl-group $\mathfrak{S}_n$-permutation invariance of `tensorSquareInvPoly`. -/
theorem tensorSquareInvPoly_comp_perm {n : ℕ} (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    tensorSquareInvPoly (α ∘ σ) = tensorSquareInvPoly α := by
  rw [tensorSquareInvPoly, tensorSquareInvPoly]; dsimp only [Function.comp_apply]
  rw [Equiv.prod_comp σ fun i ↦ ∏ j : Fin n, (1 - C (α i * α (σ j)) * X)]
  exact Finset.prod_congr rfl fun i _ ↦ Equiv.prod_comp σ fun j ↦ 1 - C (α i * α j) * X

/-- **Weyl-Group $\mathfrak{S}_n$-Invariance of `exteriorSquareInvPoly`**: permuting $\alpha$ by
any $\sigma \in \mathfrak{S}_n$ preserves $\prod_{i < j} (1 - \alpha_i \alpha_j X)$. -/
theorem exteriorSquareInvPoly_comp_perm {n : ℕ} (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    exteriorSquareInvPoly (α ∘ σ) = exteriorSquareInvPoly α := by
  have hts : inertBaseChangeInvPoly α * exteriorSquareInvPoly (α ∘ σ) ^ 2 =
      inertBaseChangeInvPoly α * exteriorSquareInvPoly α ^ 2 := by
    rw [← inertBaseChangeInvPoly_comp_perm α σ,
      ← tensorSquareInvPoly_eq_inertBaseChange_mul_exterior_sq (α ∘ σ),
      tensorSquareInvPoly_comp_perm, inertBaseChangeInvPoly_comp_perm,
      tensorSquareInvPoly_eq_inertBaseChange_mul_exterior_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ (inertBaseChangeInvPoly_ne_zero α) hts) with
    heq | hneg
  · exact heq
  · exfalso; have h0 := congrArg (eval 0) hneg
    rw [eval_neg, exteriorSquareInvPoly_eval_zero, exteriorSquareInvPoly_eval_zero] at h0
    norm_num at h0

/-- Weyl-group $\mathfrak{S}_n$-permutation invariance of `symmetricSquareInvPoly`. -/
theorem symmetricSquareInvPoly_comp_perm {n : ℕ} (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    symmetricSquareInvPoly (α ∘ σ) = symmetricSquareInvPoly α := by
  rw [symmetricSquareInvPoly_eq_inertBaseChange_mul_exterior,
    symmetricSquareInvPoly_eq_inertBaseChange_mul_exterior, inertBaseChangeInvPoly_comp_perm,
    exteriorSquareInvPoly_comp_perm]

/-- Weyl-group $\mathfrak{S}_n$-permutation invariance of `signedAsaiInvPoly`. -/
theorem signedAsaiInvPoly_comp_perm {n : ℕ} (ε : ℂ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    signedAsaiInvPoly ε (α ∘ σ) = signedAsaiInvPoly ε α := by
  rw [signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq,
    signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq, exteriorSquareInvPoly_comp_perm,
    AutomorphicForm.unramifiedSatakeInvPoly_def, AutomorphicForm.unramifiedSatakeInvPoly_def]
  congr 1; exact Equiv.prod_comp σ fun i ↦ 1 - C (ε * α i) * X

/-- Well-definedness of `exteriorSquareInvPoly` from `AutomorphicForm.unramifiedSatakeInvPoly`. -/
theorem exteriorSquareInvPoly_eq_of_unramifiedSatakeInvPoly_eq {n : ℕ} {α₁ α₂ : Fin n → ℂ}
    (hpoly : AutomorphicForm.unramifiedSatakeInvPoly α₁ =
      AutomorphicForm.unramifiedSatakeInvPoly α₂) :
    exteriorSquareInvPoly α₁ = exteriorSquareInvPoly α₂ := by
  obtain ⟨σ, rfl⟩ := (splitSatakeMultiset_eq_iff_exists_perm α₁ α₂).mp
    ((splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq α₁ α₂).mpr hpoly)
  exact exteriorSquareInvPoly_comp_perm α₂ σ

/-- Well-definedness of `symmetricSquareInvPoly` from `AutomorphicForm.unramifiedSatakeInvPoly`. -/
theorem symmetricSquareInvPoly_eq_of_unramifiedSatakeInvPoly_eq {n : ℕ} {α₁ α₂ : Fin n → ℂ}
    (hpoly : AutomorphicForm.unramifiedSatakeInvPoly α₁ =
      AutomorphicForm.unramifiedSatakeInvPoly α₂) :
    symmetricSquareInvPoly α₁ = symmetricSquareInvPoly α₂ := by
  rw [symmetricSquareInvPoly_eq_inertBaseChange_mul_exterior,
    symmetricSquareInvPoly_eq_inertBaseChange_mul_exterior,
    inertBaseChangeInvPoly_eq_of_unramifiedSatakeInvPoly_eq hpoly,
    exteriorSquareInvPoly_eq_of_unramifiedSatakeInvPoly_eq hpoly]

/-- Well-definedness of `tensorSquareInvPoly` from `AutomorphicForm.unramifiedSatakeInvPoly`. -/
theorem tensorSquareInvPoly_eq_of_unramifiedSatakeInvPoly_eq {n : ℕ} {α₁ α₂ : Fin n → ℂ}
    (hpoly : AutomorphicForm.unramifiedSatakeInvPoly α₁ =
      AutomorphicForm.unramifiedSatakeInvPoly α₂) :
    tensorSquareInvPoly α₁ = tensorSquareInvPoly α₂ := by
  rw [tensorSquareInvPoly_eq_symmetricSquare_mul_exterior,
    tensorSquareInvPoly_eq_symmetricSquare_mul_exterior,
    symmetricSquareInvPoly_eq_of_unramifiedSatakeInvPoly_eq hpoly,
    exteriorSquareInvPoly_eq_of_unramifiedSatakeInvPoly_eq hpoly]

/-- Well-definedness of `signedAsaiInvPoly` from `AutomorphicForm.unramifiedSatakeInvPoly`. -/
theorem signedAsaiInvPoly_eq_of_unramifiedSatakeInvPoly_eq {n : ℕ} (ε : ℂ) {α₁ α₂ : Fin n → ℂ}
    (hpoly : AutomorphicForm.unramifiedSatakeInvPoly α₁ =
      AutomorphicForm.unramifiedSatakeInvPoly α₂) :
    signedAsaiInvPoly ε α₁ = signedAsaiInvPoly ε α₂ := by
  obtain ⟨σ, rfl⟩ := (splitSatakeMultiset_eq_iff_exists_perm α₁ α₂).mp
    ((splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq α₁ α₂).mpr hpoly)
  exact signedAsaiInvPoly_comp_perm ε α₂ σ

/-- Scalar-twist rescaling law for `exteriorSquareInvPoly` ($X \mapsto c^2 X$). -/
theorem exteriorSquareInvPoly_mul_left {n : ℕ} (c : ℂ) (α : Fin n → ℂ) :
    exteriorSquareInvPoly (fun i ↦ c * α i) = (exteriorSquareInvPoly α).comp (C (c ^ 2) * X) := by
  rw [exteriorSquareInvPoly, exteriorSquareInvPoly, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, ← mul_assoc, ← C_mul]; congr 3; ring

/-- Scalar-twist rescaling law for `symmetricSquareInvPoly` ($X \mapsto c^2 X$). -/
theorem symmetricSquareInvPoly_mul_left {n : ℕ} (c : ℂ) (α : Fin n → ℂ) :
    symmetricSquareInvPoly (fun i ↦ c * α i) =
      (symmetricSquareInvPoly α).comp (C (c ^ 2) * X) := by
  rw [symmetricSquareInvPoly_eq_inertBaseChange_mul_exterior,
    symmetricSquareInvPoly_eq_inertBaseChange_mul_exterior, Polynomial.mul_comp,
    inertBaseChangeInvPoly_mul_left, exteriorSquareInvPoly_mul_left]

/-- Scalar-twist rescaling law for `tensorSquareInvPoly` ($X \mapsto c^2 X$). -/
theorem tensorSquareInvPoly_mul_left {n : ℕ} (c : ℂ) (α : Fin n → ℂ) :
    tensorSquareInvPoly (fun i ↦ c * α i) = (tensorSquareInvPoly α).comp (C (c ^ 2) * X) := by
  rw [tensorSquareInvPoly_eq_symmetricSquare_mul_exterior,
    tensorSquareInvPoly_eq_symmetricSquare_mul_exterior, Polynomial.mul_comp,
    symmetricSquareInvPoly_mul_left, exteriorSquareInvPoly_mul_left]

/-- **Linear Scalar-Twist Rescaling Law for `signedAsaiInvPoly`**: scaling $\alpha \mapsto c \alpha$
composes $P_{\mathrm{As}^\varepsilon, \alpha}(T)$ with $c T$. -/
theorem signedAsaiInvPoly_mul_left {n : ℕ} (ε c : ℂ) (α : Fin n → ℂ) :
    signedAsaiInvPoly ε (fun i ↦ c * α i) = (signedAsaiInvPoly ε α).comp (C c * X) := by
  rw [signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq,
    signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq, Polynomial.mul_comp,
    exteriorSquareInvPoly_mul_left, Polynomial.comp_assoc, Polynomial.comp_assoc]
  congr 1
  · rw [show (fun i : Fin n ↦ ε * (c * α i)) = fun i ↦ c * (ε * α i) from funext fun _ ↦ by ring,
      unramifiedSatakeInvPoly_mul_left]
  · congr 1; rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, Polynomial.pow_comp,
      Polynomial.X_comp, mul_pow, ← map_pow]

private lemma card_Ioi_add_Iio (n : ℕ) (i : Fin n) :
    (Finset.Ioi i).card + (Finset.Iio i).card = n - 1 := by
  obtain ⟨huniv, hnotMem, hdisj⟩ := univ_fin_partition_lt n i
  have hc := congrArg Finset.card huniv
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hnotMem,
    Finset.card_union_of_disjoint hdisj] at hc; omega

private lemma sum_card_Ioi_fin (n : ℕ) :
    (∑ i : Fin n, (Finset.Ioi i).card) = n * (n - 1) / 2 := by
  have hsum_eq : (∑ i : Fin n, (Finset.Iio i).card) = ∑ i : Fin n, (Finset.Ioi i).card := by
    simp_rw [Finset.card_eq_sum_ones]; rw [Finset.sum_sigma', Finset.sum_sigma']
    exact Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1⟩ : Σ _ : Fin n, Fin n))
      (fun p hp ↦ by simpa only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio,
        Finset.mem_Ioi, true_and] using hp)
      (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio,
        Finset.mem_Ioi, true_and] using hq, rfl⟩) (fun _ _ ↦ rfl)
  have hs : (∑ _i : Fin n, (n - 1)) = ∑ i : Fin n, ((Finset.Ioi i).card + (Finset.Iio i).card) :=
    Finset.sum_congr rfl fun i _ ↦ (card_Ioi_add_Iio n i).symm
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_add_distrib,
    hsum_eq] at hs; omega

private lemma prod_Ioi_mul_eq_prod_pow {n : ℕ} (α : Fin n → ℂ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α i * α j)) = (∏ i : Fin n, α i) ^ (n - 1) := by
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [← prod_sigma_swap (fun i _ ↦ α i)]
  simp_rw [Finset.prod_const]; rw [← Finset.prod_mul_distrib]
  calc (∏ i : Fin n, α i ^ (Finset.Ioi i).card * α i ^ (Finset.Iio i).card)
      = ∏ i : Fin n, α i ^ (n - 1) := Finset.prod_congr rfl fun i _ ↦ by
        rw [← pow_add, card_Ioi_add_Iio n i]
    _ = (∏ i : Fin n, α i) ^ (n - 1) := Finset.prod_pow _ _ _

private lemma two_mul_div_two_mul_pred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  cases n with | zero => simp | succ d =>
    rw [Nat.add_sub_cancel]
    exact Nat.mul_div_cancel' (by simpa using even_iff_two_dvd.mp (Nat.even_mul_pred_self (d + 1)))

private lemma add_mul_pred_div_two (n : ℕ) : n + n * (n - 1) / 2 = n * (n + 1) / 2 := by
  cases n with | zero => simp | succ d =>
    rw [Nat.add_sub_cancel]
    have hmul : (d + 1) * (d + 1 + 1) = (d + 1) * d + 2 * (d + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2), add_comm]

private lemma natDegree_leadingCoeff_prod_one_sub_C_mul_X {ι : Type*} (s : Finset ι) {f : ι → ℂ}
    (hf : ∀ x ∈ s, f x ≠ 0) :
    (∏ x ∈ s, (1 - C (f x) * X)).natDegree = s.card ∧
      (∏ x ∈ s, (1 - C (f x) * X)).leadingCoeff = (∏ x ∈ s, (-f x)) ∧
      (∏ x ∈ s, (1 - C (f x) * X)) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
    obtain ⟨hdeg_t, hlc_t, hne_t⟩ := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hlin_deg : (1 - C (f a) * X).natDegree = 1 :=
      natDegree_eq_of_le_of_coeff_ne_zero
        (natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ by
          rw [coeff_sub, coeff_one, coeff_C_mul, coeff_X]
          simp [show d ≠ 0 by omega, show 1 ≠ d by omega])
        (by rw [coeff_sub, coeff_one, coeff_C_mul, coeff_X]; simpa using hfa)
    have hlin_ne : (1 - C (f a) * X) ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hlin_deg; omega
    have hlin_lc : (1 - C (f a) * X).leadingCoeff = -f a := by
      rw [Polynomial.leadingCoeff, hlin_deg, coeff_sub, coeff_one, coeff_C_mul, coeff_X]; simp
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, Finset.prod_insert hat]
    exact ⟨by rw [natDegree_mul hlin_ne hne_t, hlin_deg, hdeg_t, add_comm],
      by rw [leadingCoeff_mul, hlin_lc, hlc_t], mul_ne_zero hlin_ne hne_t⟩

private lemma exteriorSquareInvPoly_natDegree_and_leadingCoeff {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, α i ≠ 0) :
    (exteriorSquareInvPoly α).natDegree = n * (n - 1) / 2 ∧
      (exteriorSquareInvPoly α).leadingCoeff =
        (-1 : ℂ) ^ (n * (n - 1) / 2) * (∏ i : Fin n, α i) ^ (n - 1) := by
  have hrow : ∀ i : Fin n,
      (∏ j ∈ Finset.Ioi i, (1 - C (α i * α j) * X)).natDegree = (Finset.Ioi i).card ∧
        (∏ j ∈ Finset.Ioi i, (1 - C (α i * α j) * X)).leadingCoeff =
          (∏ j ∈ Finset.Ioi i, -(α i * α j)) ∧
        (∏ j ∈ Finset.Ioi i, (1 - C (α i * α j) * X)) ≠ 0 := fun i ↦
    natDegree_leadingCoeff_prod_one_sub_C_mul_X (Finset.Ioi i) fun j _ ↦
      mul_ne_zero (hα i) (hα j)
  have hprod : ∀ s : Finset (Fin n),
      (∏ i ∈ s, ∏ j ∈ Finset.Ioi i, (1 - C (α i * α j) * X)).natDegree =
        ∑ i ∈ s, (Finset.Ioi i).card ∧
      (∏ i ∈ s, ∏ j ∈ Finset.Ioi i, (1 - C (α i * α j) * X)).leadingCoeff =
        (∏ i ∈ s, ∏ j ∈ Finset.Ioi i, -(α i * α j)) ∧
      (∏ i ∈ s, ∏ j ∈ Finset.Ioi i, (1 - C (α i * α j) * X)) ≠ 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.sum_insert hat, Finset.prod_insert hat]
      exact ⟨by rw [natDegree_mul (hrow a).2.2 ih.2.2, (hrow a).1, ih.1],
        by rw [leadingCoeff_mul, (hrow a).2.1, ih.2.1], mul_ne_zero (hrow a).2.2 ih.2.2⟩
  obtain ⟨hdeg, hlc, _⟩ := hprod Finset.univ
  refine ⟨by rw [exteriorSquareInvPoly, hdeg, sum_card_Ioi_fin], ?_⟩
  rw [exteriorSquareInvPoly, hlc]
  have hsign : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, -(α i * α j)) =
      (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (-1 : ℂ)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α i * α j)) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hsign, prod_Ioi_mul_eq_prod_pow]; congr 1
  simp_rw [Finset.prod_const]; rw [Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]

/-- **Exact Degree of `exteriorSquareInvPoly`**: $n(n - 1)/2$ when $\forall i, \alpha_i \neq 0$. -/
theorem exteriorSquareInvPoly_natDegree_of_ne_zero {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, α i ≠ 0) : (exteriorSquareInvPoly α).natDegree = n * (n - 1) / 2 :=
  (exteriorSquareInvPoly_natDegree_and_leadingCoeff hα).1

/-- **Exact Degree of `symmetricSquareInvPoly`**: $n(n + 1)/2$ when $\forall i, \alpha_i \neq 0$. -/
theorem symmetricSquareInvPoly_natDegree_of_ne_zero {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, α i ≠ 0) : (symmetricSquareInvPoly α).natDegree = n * (n + 1) / 2 := by
  rw [symmetricSquareInvPoly_eq_inertBaseChange_mul_exterior,
    natDegree_mul (inertBaseChangeInvPoly_ne_zero α) (exteriorSquareInvPoly_ne_zero α),
    inertBaseChangeInvPoly_natDegree_of_ne_zero hα, exteriorSquareInvPoly_natDegree_of_ne_zero hα,
    add_mul_pred_div_two]

/-- **Exact Degree of `tensorSquareInvPoly`**: $n^2$ when $\forall i, \alpha_i \neq 0$. -/
theorem tensorSquareInvPoly_natDegree_of_ne_zero {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, α i ≠ 0) : (tensorSquareInvPoly α).natDegree = n ^ 2 := by
  rw [tensorSquareInvPoly_eq_inertBaseChange_mul_exterior_sq,
    natDegree_mul (inertBaseChangeInvPoly_ne_zero α)
      (pow_ne_zero 2 (exteriorSquareInvPoly_ne_zero α)),
    natDegree_pow, inertBaseChangeInvPoly_natDegree_of_ne_zero hα,
    exteriorSquareInvPoly_natDegree_of_ne_zero hα, two_mul_div_two_mul_pred]
  cases n with | zero => simp | succ d => rw [Nat.add_sub_cancel]; ring

/-- **Degree of `signedAsaiInvPoly` at $\varepsilon = 0$**: $n(n - 1)$ if $\alpha_i \neq 0$. -/
theorem signedAsaiInvPoly_zero_natDegree_of_ne_zero {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, α i ≠ 0) : (signedAsaiInvPoly 0 α).natDegree = n * (n - 1) := by
  rw [signedAsaiInvPoly_zero, natDegree_comp, exteriorSquareInvPoly_natDegree_of_ne_zero hα,
    natDegree_X_pow, mul_comm, two_mul_div_two_mul_pred]

/-- **Exact Degree $n^2$ of `signedAsaiInvPoly`** when $\varepsilon \neq 0$ and $\alpha_i \neq 0$
(Flicker 1988; Mok 2015, §2.2). -/
theorem signedAsaiInvPoly_natDegree_of_ne_zero {n : ℕ} {ε : ℂ} (hε : ε ≠ 0) {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, α i ≠ 0) : (signedAsaiInvPoly ε α).natDegree = n ^ 2 := by
  obtain ⟨hdiag_deg, _, hdiag_ne⟩ :=
    natDegree_leadingCoeff_prod_one_sub_C_mul_X (Finset.univ : Finset (Fin n))
      fun i _ ↦ mul_ne_zero hε (hα i)
  have hoff_ne : (exteriorSquareInvPoly α).comp (X ^ 2) ≠ 0 := by
    rw [← signedAsaiInvPoly_zero]; exact signedAsaiInvPoly_ne_zero 0 α
  rw [signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq,
    AutomorphicForm.unramifiedSatakeInvPoly_def, natDegree_mul hdiag_ne hoff_ne, hdiag_deg,
    Finset.card_univ, Fintype.card_fin, ← signedAsaiInvPoly_zero,
    signedAsaiInvPoly_zero_natDegree_of_ne_zero hα]
  cases n with | zero => simp | succ d => rw [Nat.add_sub_cancel]; ring

/-- **Exact Degree $n^2$ of `asaiPlusInvPoly`** when $\forall i, \alpha_i \neq 0$. -/
theorem asaiPlusInvPoly_natDegree_of_ne_zero {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, α i ≠ 0) : (asaiPlusInvPoly α).natDegree = n ^ 2 :=
  signedAsaiInvPoly_natDegree_of_ne_zero one_ne_zero hα

/-- **Exact Degree $n^2$ of `asaiMinusInvPoly`** when $\forall i, \alpha_i \neq 0$. -/
theorem asaiMinusInvPoly_natDegree_of_ne_zero {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, α i ≠ 0) : (asaiMinusInvPoly α).natDegree = n ^ 2 :=
  signedAsaiInvPoly_natDegree_of_ne_zero (by norm_num) hα

/-- **Exact Leading Coefficient of `signedAsaiInvPoly`**:
$(-1)^{n(n + 1)/2} \varepsilon^n (\prod_i \alpha_i)^n$ when $\varepsilon \neq 0$,
$\alpha_i \neq 0$. -/
theorem signedAsaiInvPoly_leadingCoeff_of_ne_zero {n : ℕ} {ε : ℂ} (hε : ε ≠ 0) {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, α i ≠ 0) :
    (signedAsaiInvPoly ε α).leadingCoeff =
      (-1 : ℂ) ^ (n * (n + 1) / 2) * ε ^ n * (∏ i : Fin n, α i) ^ n := by
  obtain ⟨_, hdiag_lc, _⟩ :=
    natDegree_leadingCoeff_prod_one_sub_C_mul_X (Finset.univ : Finset (Fin n))
      fun i _ ↦ mul_ne_zero hε (hα i)
  have hoff_lc : ((exteriorSquareInvPoly α).comp (X ^ 2)).leadingCoeff =
      (-1 : ℂ) ^ (n * (n - 1) / 2) * (∏ i : Fin n, α i) ^ (n - 1) := by
    rw [leadingCoeff_comp (by rw [natDegree_X_pow]; omega), leadingCoeff_X_pow, one_pow, mul_one,
      (exteriorSquareInvPoly_natDegree_and_leadingCoeff hα).2]
  rw [signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq,
    AutomorphicForm.unramifiedSatakeInvPoly_def, leadingCoeff_mul, hdiag_lc, hoff_lc]
  have hdiag_prod : (∏ i : Fin n, -(ε * α i)) = (-1 : ℂ) ^ n * ε ^ n * ∏ i : Fin n, α i := by
    simp_rw [show ∀ x : ℂ, -(ε * x) = (-1 : ℂ) * ε * x from fun _ ↦ by ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hdiag_prod, ← add_mul_pred_div_two, pow_add]
  cases n with | zero => simp | succ d => rw [Nat.add_sub_cancel, pow_succ']; ring

/-- **Exact Leading Coefficient of `asaiMinusInvPoly`**:
$(-1)^{n(n - 1)/2} \bigl(\prod_i \alpha_i\bigr)^n$ when $\forall i, \alpha_i \neq 0$. -/
theorem asaiMinusInvPoly_leadingCoeff_of_ne_zero {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, α i ≠ 0) :
    (asaiMinusInvPoly α).leadingCoeff =
      (-1 : ℂ) ^ (n * (n - 1) / 2) * (∏ i : Fin n, α i) ^ n := by
  rw [asaiMinusInvPoly, signedAsaiInvPoly_leadingCoeff_of_ne_zero (by norm_num) hα,
    ← add_mul_pred_div_two, pow_add]
  congr 1
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n * (n - 1) / 2) * (-1 : ℂ) ^ n
      = (-1 : ℂ) ^ (n * (n - 1) / 2) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) := by ring
    _ = (-1 : ℂ) ^ (n * (n - 1) / 2) := by rw [hsq, mul_one]

end TensorSymmetricExteriorAsai

/-! ### 3. Flicker–Rallis–Goldberg–Mok Unramified Asai Pole Criterion and Dichotomy -/

section UnramifiedAsaiPoleCriterion

/-- Point evaluation formula for `tensorSquareInvPoly α`. -/
theorem tensorSquareInvPoly_eval {n : ℕ} (α : Fin n → ℂ) (z : ℂ) :
    (tensorSquareInvPoly α).eval z = ∏ i : Fin n, ∏ j : Fin n, (1 - α i * α j * z) := by
  simp [tensorSquareInvPoly, eval_prod]

/-- Point evaluation formula for `exteriorSquareInvPoly α`. -/
theorem exteriorSquareInvPoly_eval {n : ℕ} (α : Fin n → ℂ) (z : ℂ) :
    (exteriorSquareInvPoly α).eval z = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - α i * α j * z) := by
  simp [exteriorSquareInvPoly, eval_prod]

/-- Point evaluation formula for `symmetricSquareInvPoly α`. -/
theorem symmetricSquareInvPoly_eval {n : ℕ} (α : Fin n → ℂ) (z : ℂ) :
    (symmetricSquareInvPoly α).eval z =
      (∏ i : Fin n, (1 - α i ^ 2 * z)) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - α i * α j * z) := by
  rw [symmetricSquareInvPoly_eq_inertBaseChange_mul_exterior, eval_mul,
    inertBaseChangeInvPoly_eval, exteriorSquareInvPoly_eval]

/-- Point evaluation formula for `signedAsaiInvPoly ε α`. -/
theorem signedAsaiInvPoly_eval {n : ℕ} (ε : ℂ) (α : Fin n → ℂ) (z : ℂ) :
    (signedAsaiInvPoly ε α).eval z =
      (∏ i : Fin n, (1 - ε * α i * z)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - α i * α j * z ^ 2) := by
  rw [signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq, eval_mul, eval_comp, eval_pow,
    eval_X, localEulerFactor_eval_unramifiedSatakeInvPoly, exteriorSquareInvPoly_eval]

private lemma one_sub_X_dvd_iff_eval_one_eq_zero (P : ℂ[X]) : 1 - X ∣ P ↔ P.eval 1 = 0 := by
  rw [show (1 : ℂ[X]) - X = -(X - C 1) by simp, neg_dvd, dvd_iff_isRoot, IsRoot.def]

private lemma comp_dvd_comp {P Q R : ℂ[X]} (h : P ∣ Q) : P.comp R ∣ Q.comp R := by
  obtain ⟨S, rfl⟩ := h; exact ⟨S.comp R, Polynomial.mul_comp _ _ _⟩

/-- **Universal $\mathrm{GL}_n(E_w)$ Tensor-Square vs.\ Symmetric-Square Pole Equivalence**:
`tensorSquareInvPoly α` vanishes at $z$ iff `symmetricSquareInvPoly α` vanishes at $z$. -/
theorem tensorSquareInvPoly_eval_eq_zero_iff_symmetricSquare {n : ℕ} (α : Fin n → ℂ) (z : ℂ) :
    (tensorSquareInvPoly α).eval z = 0 ↔ (symmetricSquareInvPoly α).eval z = 0 := by
  rw [tensorSquareInvPoly_eq_symmetricSquare_mul_exterior, eval_mul, mul_eq_zero]
  refine ⟨?_, Or.inl⟩; rintro (hsym | hext)
  · exact hsym
  · rw [symmetricSquareInvPoly_eq_inertBaseChange_mul_exterior, eval_mul, hext, mul_zero]

/-- Divisibility form of `tensorSquareInvPoly_eval_eq_zero_iff_symmetricSquare` at $X = 1$. -/
theorem tensorSquareInvPoly_one_sub_X_dvd_iff_symmetricSquare {n : ℕ} (α : Fin n → ℂ) :
    1 - X ∣ tensorSquareInvPoly α ↔ 1 - X ∣ symmetricSquareInvPoly α := by
  rw [one_sub_X_dvd_iff_eval_one_eq_zero, one_sub_X_dvd_iff_eval_one_eq_zero,
    tensorSquareInvPoly_eval_eq_zero_iff_symmetricSquare]

/-- **Flicker–Mok Rankin–Selberg Pole Splitting**: $P_{\otimes^2, \alpha}(z^2) = 0$ if and only if
$P_{\mathrm{As}^+, \alpha}(z) = 0$ or $P_{\mathrm{As}^-, \alpha}(z) = 0$. -/
theorem tensorSquareInvPoly_eval_sq_eq_zero_iff_asai {n : ℕ} (α : Fin n → ℂ) (z : ℂ) :
    (tensorSquareInvPoly α).eval (z ^ 2) = 0 ↔
      (asaiPlusInvPoly α).eval z = 0 ∨ (asaiMinusInvPoly α).eval z = 0 := by
  have h := congrArg (eval z) (asaiPlusInvPoly_mul_asaiMinusInvPoly α)
  rw [eval_mul, eval_comp, eval_pow, eval_X] at h; rw [← h, mul_eq_zero]

/-- Divisibility form of Asai Rankin–Selberg pole splitting at $X = 1$. -/
theorem tensorSquareInvPoly_one_sub_X_dvd_iff_asai {n : ℕ} (α : Fin n → ℂ) :
    1 - X ∣ tensorSquareInvPoly α ↔ 1 - X ∣ asaiPlusInvPoly α ∨ 1 - X ∣ asaiMinusInvPoly α := by
  simp only [one_sub_X_dvd_iff_eval_one_eq_zero]
  simpa using tensorSquareInvPoly_eval_sq_eq_zero_iff_asai α 1

/-- Exact characterization of $X = 1$ vanishing for `exteriorSquareInvPoly α`:
`P_{∧², α}(1) = 0` iff $\alpha_i \alpha_j = 1$ for some $i < j$. -/
theorem exteriorSquareInvPoly_eval_one_eq_zero_iff {n : ℕ} (α : Fin n → ℂ) :
    (exteriorSquareInvPoly α).eval 1 = 0 ↔ ∃ i : Fin n, ∃ j ∈ Finset.Ioi i, α i * α j = 1 := by
  rw [exteriorSquareInvPoly_eval, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Finset.prod_eq_zero_iff, mul_one, sub_eq_zero]
  exact ⟨fun ⟨i, j, hj, h⟩ ↦ ⟨i, j, hj, h.symm⟩, fun ⟨i, j, hj, h⟩ ↦ ⟨i, j, hj, h.symm⟩⟩

/-- **Exact Mok (§2.2) Signed Asai Pole Criterion at $T = 1$**: `signedAsaiInvPoly ε α` vanishes at
$T = 1$ iff $\exists i, \varepsilon \alpha_i = 1$ or $\exists i < j, \alpha_i \alpha_j = 1$. -/
theorem signedAsaiInvPoly_eval_one_eq_zero_iff {n : ℕ} (ε : ℂ) (α : Fin n → ℂ) :
    (signedAsaiInvPoly ε α).eval 1 = 0 ↔
      (∃ i : Fin n, ε * α i = 1) ∨ (∃ i : Fin n, ∃ j ∈ Finset.Ioi i, α i * α j = 1) := by
  rw [signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq, eval_mul, eval_comp, eval_pow,
    eval_X, one_pow, mul_eq_zero, exteriorSquareInvPoly_eval_one_eq_zero_iff,
    localEulerFactor_eval_unramifiedSatakeInvPoly, Finset.prod_eq_zero_iff]
  refine or_congr ?_ Iff.rfl
  simp only [Finset.mem_univ, true_and, mul_one, sub_eq_zero]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨i, h.symm⟩, fun ⟨i, h⟩ ↦ ⟨i, h.symm⟩⟩

/-- **Mok (2015, §2.2) Signed Asai Pole Dichotomy Away from Exterior-Square Poles**:
when `(exteriorSquareInvPoly α).eval 1 ≠ 0` ($\forall i < j, \alpha_i \alpha_j \neq 1$),
`asaiPlusInvPoly α` vanishes at $T = 1$ iff $\exists i, \alpha_i = 1$, whereas `asaiMinusInvPoly α`
vanishes at $T = 1$ iff $\exists i, \alpha_i = -1$. -/
theorem signedAsaiInvPoly_dichotomy_of_exterior_eval_one_ne_zero {n : ℕ} {α : Fin n → ℂ}
    (hext : (exteriorSquareInvPoly α).eval 1 ≠ 0) :
    ((asaiPlusInvPoly α).eval 1 = 0 ↔ ∃ i : Fin n, α i = 1) ∧
    ((asaiMinusInvPoly α).eval 1 = 0 ↔ ∃ i : Fin n, α i = -1) := by
  have hno : ¬ ∃ i : Fin n, ∃ j ∈ Finset.Ioi i, α i * α j = 1 :=
    mt (exteriorSquareInvPoly_eval_one_eq_zero_iff α).mpr hext
  refine ⟨by rw [asaiPlusInvPoly, signedAsaiInvPoly_eval_one_eq_zero_iff]
             simp only [one_mul, hno, or_false], ?_⟩
  rw [asaiMinusInvPoly, signedAsaiInvPoly_eval_one_eq_zero_iff]; simp only [hno, or_false]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by linear_combination -hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, by linear_combination -hi⟩⟩

private def modelInertTuple {n : ℕ} (η : ℂ) (z : Fin (n / 2) → ℂˣ) (i : Fin n) : ℂ :=
  if h₁ : i.1 < n / 2 then η * (z ⟨i.1, h₁⟩ : ℂ)
  else if h₂ : n - 1 - i.1 < n / 2 then η * ((z ⟨n - 1 - i.1, h₂⟩ : ℂ))⁻¹
  else η

private lemma unramifiedSatakeInvPoly_modelInertTuple {n : ℕ} (η : ℂˣ) (z : Fin (n / 2) → ℂˣ) :
    AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦ (inertTwistedSatakeTuple (n := n) η z k : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (modelInertTuple (η : ℂ) z) := by
  rw [unramifiedSatakeInvPoly_inertTwistedSatakeTuple, AutomorphicForm.unramifiedSatakeInvPoly_def]
  let f : Fin n → ℂ[X] := fun i ↦ 1 - C (modelInertTuple (η : ℂ) z i) * X
  let S_lo := Finset.univ.filter fun i : Fin n ↦ i.1 < n / 2
  let S_hi := Finset.univ.filter fun i : Fin n ↦ n - 1 - i.1 < n / 2
  let S_mid := Finset.univ.filter fun i : Fin n ↦ ¬ (i.1 < n / 2) ∧ ¬ (n - 1 - i.1 < n / 2)
  have hdisj_lh : Disjoint S_lo S_hi := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [S_lo, S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hdisj_lhm : Disjoint (S_lo ∪ S_hi) S_mid := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [S_lo, S_hi, S_mid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2; tauto
  have huniv : S_lo ∪ S_hi ∪ S_mid = Finset.univ := by
    ext i; simp only [S_lo, S_hi, S_mid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; tauto
  change _ = ∏ i : Fin n, f i
  rw [← huniv, Finset.prod_union hdisj_lhm, Finset.prod_union hdisj_lh]
  have hlo : (∏ i ∈ S_lo, f i) = ∏ k : Fin (n / 2), (1 - C ((η * z k : ℂˣ) : ℂ) * X) :=
    Finset.prod_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (n / 2)))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := n / 2)) h))
      (fun k _ ↦ ⟨⟨k.1, by omega⟩, by simp [S_lo, k.2], by ext; rfl⟩)
      fun i hi ↦ by simp [f, modelInertTuple, (Finset.mem_filter.mp hi).2, Units.val_mul]
  have hhi : (∏ i ∈ S_hi, f i) = ∏ k : Fin (n / 2), (1 - C ((η * (z k)⁻¹ : ℂˣ) : ℂ) * X) :=
    Finset.prod_bij (fun i hi ↦ (⟨n - 1 - i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (n / 2)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ hi₁ _ hi₂ h ↦ by
        have _ := (Finset.mem_filter.mp hi₁).2; have _ := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg Fin.val h; dsimp only at hv; ext; omega)
      (fun k _ ↦ ⟨⟨n - 1 - k.1, by omega⟩,
        by simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        by ext; dsimp only; omega⟩)
      fun i hi ↦ by
        have hi' : n - 1 - i.1 < n / 2 := (Finset.mem_filter.mp hi).2
        simp [f, modelInertTuple, show ¬ (i.1 < n / 2) by omega, hi', Units.val_mul]
  have hmid : (∏ i ∈ S_mid, f i) = if Odd n then (1 - C (η : ℂ) * X) else 1 := by
    by_cases hodd : Odd n
    · simp only [hodd, ↓reduceIte]; obtain ⟨m, rfl⟩ := hodd
      let mid : Fin (2 * m + 1) := ⟨m, by omega⟩
      have hSm : S_mid = {mid} := by
        ext i; simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Fin.ext_iff, mid]; omega
      rw [hSm, Finset.prod_singleton]; dsimp only [f, modelInertTuple]
      rw [dite_eq_right (by simp [mid]; omega), dite_eq_right (by simp [mid]; omega)]
    · simp only [hodd, ↓reduceIte]
      have hSm : S_mid = ∅ := by
        ext i; simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; intro ⟨h1, h2⟩; obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hodd; omega
      rw [hSm, Finset.prod_empty]
  rw [hlo, hhi, hmid, ← Finset.prod_mul_distrib]

/-- **Multiplicity-$\lfloor n / 2 \rfloor$ Paired-Block Divisibility for `exteriorSquareInvPoly`**:
the $\lfloor n / 2 \rfloor$ reciprocal pairs $(\eta z_r, \eta z_r^{-1})$ contribute
$(1 - \eta^2 X)^{\lfloor n / 2 \rfloor} \mid P_{\wedge^2, \alpha_{\eta, z}}(X)$. -/
theorem exteriorSquareInvPoly_pow_dvd_inertTwistedSatakeTuple {n : ℕ}
    (η : ℂˣ) (z : Fin (n / 2) → ℂˣ) :
    (1 - C ((η : ℂ) ^ 2) * X) ^ (n / 2) ∣
      exteriorSquareInvPoly (fun k ↦ (inertTwistedSatakeTuple (n := n) η z k : ℂ)) := by
  rw [exteriorSquareInvPoly_eq_of_unramifiedSatakeInvPoly_eq
    (unramifiedSatakeInvPoly_modelInertTuple η z), exteriorSquareInvPoly]
  let S_lo : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < n / 2
  have hcard : S_lo.card = n / 2 := by
    have hbij : S_lo.card = (Finset.univ : Finset (Fin (n / 2))).card :=
      Finset.card_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (n / 2)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := n / 2)) h))
        (fun k _ ↦ ⟨⟨k.1, by omega⟩, by simp [S_lo, k.2], by ext; rfl⟩)
    simpa using hbij
  have hrow : ∀ i ∈ S_lo, 1 - C ((η : ℂ) ^ 2) * X ∣
      ∏ j ∈ Finset.Ioi i,
        (1 - C (modelInertTuple (η : ℂ) z i * modelInertTuple (η : ℂ) z j) * X) := by
    intro i hi; have hi_lt : i.1 < n / 2 := (Finset.mem_filter.mp hi).2
    let j₀ : Fin n := ⟨n - 1 - i.1, by omega⟩
    have hj_hi : n - 1 - j₀.1 < n / 2 := by simp only [j₀]; omega
    have hprod : modelInertTuple (η : ℂ) z i * modelInertTuple (η : ℂ) z j₀ = (η : ℂ) ^ 2 := by
      dsimp only [modelInertTuple]
      rw [dite_eq_left hi_lt, dite_eq_right (by simp only [j₀]; omega), dite_eq_left hj_hi,
        show (⟨n - 1 - j₀.1, hj_hi⟩ : Fin (n / 2)) = ⟨i.1, hi_lt⟩ by ext; simp only [j₀]; omega]
      calc (η : ℂ) * (z ⟨i.1, hi_lt⟩ : ℂ) * ((η : ℂ) * (z ⟨i.1, hi_lt⟩ : ℂ)⁻¹)
          = (η : ℂ) ^ 2 * ((z ⟨i.1, hi_lt⟩ : ℂ) * (z ⟨i.1, hi_lt⟩ : ℂ)⁻¹) := by ring
        _ = (η : ℂ) ^ 2 := by rw [mul_inv_cancel₀ (z _).ne_zero, mul_one]
    rw [← hprod]; exact Finset.dvd_prod_of_mem
      (fun j : Fin n ↦ 1 - C (modelInertTuple (η : ℂ) z i * modelInertTuple (η : ℂ) z j) * X)
      (by simp only [Finset.mem_Ioi, Fin.lt_def, j₀]; omega)
  have hprod_dvd := Finset.prod_dvd_prod_of_dvd _ _ hrow
  rw [Finset.prod_const, hcard] at hprod_dvd
  exact dvd_trans hprod_dvd
    (Finset.prod_dvd_prod_of_subset S_lo Finset.univ _ (Finset.subset_univ _))

/-- Universal paired-block divisibility for `exteriorSquareInvPoly` ($n \ge 2$):
$1 - \eta^2 X \mid P_{\wedge^2, \alpha_{\eta, z}}(X)$. -/
theorem exteriorSquareInvPoly_dvd_inertTwistedSatakeTuple_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (η : ℂˣ) (z : Fin (n / 2) → ℂˣ) :
    1 - C ((η : ℂ) ^ 2) * X ∣
      exteriorSquareInvPoly (fun k ↦ (inertTwistedSatakeTuple (n := n) η z k : ℂ)) :=
  dvd_trans (dvd_pow_self _ (by omega : n / 2 ≠ 0))
    (exteriorSquareInvPoly_pow_dvd_inertTwistedSatakeTuple η z)

/-- Unramified exterior-square pole at $X = 1$ for `inertSatakeTuple` ($n \ge 2$). -/
theorem exteriorSquareInvPoly_eval_one_inertSatakeTuple_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (z : Fin (n / 2) → ℂˣ) :
    1 - X ∣ exteriorSquareInvPoly (fun k ↦ (inertSatakeTuple (n := n) z k : ℂ)) ∧
      (exteriorSquareInvPoly (fun k ↦ (inertSatakeTuple (n := n) z k : ℂ))).eval 1 = 0 := by
  have hpoly : AutomorphicForm.unramifiedSatakeInvPoly
      (fun k ↦ (inertSatakeTuple (n := n) z k : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun k ↦ (inertTwistedSatakeTuple (n := n) 1 z k : ℂ)) := by
    rw [unramifiedSatakeInvPoly_inertSatakeTuple, unramifiedSatakeInvPoly_inertTwistedSatakeTuple]
    simp
  have hdvd : 1 - X ∣ exteriorSquareInvPoly (fun k ↦ (inertSatakeTuple (n := n) z k : ℂ)) := by
    rw [exteriorSquareInvPoly_eq_of_unramifiedSatakeInvPoly_eq hpoly]
    simpa using exteriorSquareInvPoly_dvd_inertTwistedSatakeTuple_of_two_le hn 1 z
  exact ⟨hdvd, (one_sub_X_dvd_iff_eval_one_eq_zero _).mp hdvd⟩

/-- **Paired-Block Divisibility in `signedAsaiInvPoly`**: each reciprocal pair $(\eta z_r,
\eta z_r^{-1})$ contributes $(1 - \eta^2 X^2)$, giving $(1 - \eta^2 X^2)^{\lfloor n / 2 \rfloor}
\mid P_{\mathrm{As}^\varepsilon, \alpha_{\eta, z}}(X)$ for every $\varepsilon \in \mathbb{C}$. -/
theorem signedAsaiInvPoly_pow_dvd_inertTwistedSatakeTuple {n : ℕ}
    (ε : ℂ) (η : ℂˣ) (z : Fin (n / 2) → ℂˣ) :
    (1 - C ((η : ℂ) ^ 2) * X ^ 2) ^ (n / 2) ∣
      signedAsaiInvPoly ε (fun k ↦ (inertTwistedSatakeTuple (n := n) η z k : ℂ)) := by
  have hcomp := comp_dvd_comp (R := X ^ 2)
    (exteriorSquareInvPoly_pow_dvd_inertTwistedSatakeTuple (n := n) η z)
  rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp] at hcomp
  exact dvd_trans hcomp (exteriorSquareInvPoly_comp_sq_dvd_signedAsaiInvPoly ε _)

/-- **Paired-Block Poles for Both Asai Signs ($n \ge 2$, $\eta^2 = 1$)**: whenever $n \ge 2$ and
$\eta^2 = 1$, $(1 - X^2)^{\lfloor n / 2 \rfloor}$ and $(1 - X)^{\lfloor n / 2 \rfloor}$ divide
`signedAsaiInvPoly ε` for every $\varepsilon$, so `∧²`, `As⁺`, `As⁻`, and `⊗²` all vanish at $1$. -/
theorem signedAsaiInvPoly_eval_one_inertTwistedSatakeTuple_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {η : ℂˣ} (hη : η ^ 2 = 1) (z : Fin (n / 2) → ℂˣ) (ε : ℂ) :
    let α : Fin n → ℂ := fun k ↦ (inertTwistedSatakeTuple (n := n) η z k : ℂ)
    (1 - X ^ 2) ^ (n / 2) ∣ signedAsaiInvPoly ε α ∧ (1 - X) ^ (n / 2) ∣ signedAsaiInvPoly ε α ∧
      (exteriorSquareInvPoly α).eval 1 = 0 ∧ (asaiPlusInvPoly α).eval 1 = 0 ∧
      (asaiMinusInvPoly α).eval 1 = 0 ∧ (tensorSquareInvPoly α).eval 1 = 0 := by
  have hηC : (η : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hη, Units.val_one]
  let α : Fin n → ℂ := fun k ↦ (inertTwistedSatakeTuple (n := n) η z k : ℂ)
  have hsq : ∀ δ : ℂ, (1 - X ^ 2) ^ (n / 2) ∣ signedAsaiInvPoly δ α := fun δ ↦ by
    simpa [hηC] using signedAsaiInvPoly_pow_dvd_inertTwistedSatakeTuple δ η z
  have hlin : ∀ δ : ℂ, (1 - X) ^ (n / 2) ∣ signedAsaiInvPoly δ α := fun δ ↦
    dvd_trans (pow_dvd_pow_of_dvd ⟨1 + X, by ring⟩ (n / 2)) (hsq δ)
  have hsig0 : ∀ δ : ℂ, (signedAsaiInvPoly δ α).eval 1 = 0 := fun δ ↦
    (one_sub_X_dvd_iff_eval_one_eq_zero _).mp
      (dvd_trans (dvd_pow_self _ (by omega : n / 2 ≠ 0)) (hlin δ))
  exact ⟨hsq ε, hlin ε,
    (one_sub_X_dvd_iff_eval_one_eq_zero _).mp
      (by simpa [hηC] using exteriorSquareInvPoly_dvd_inertTwistedSatakeTuple_of_two_le hn η z),
    hsig0 1, hsig0 (-1),
    by simpa using (tensorSquareInvPoly_eval_sq_eq_zero_iff_asai α 1).mpr (Or.inl (hsig0 1))⟩

private lemma unramifiedSatake_dvd_inertTwisted_of_odd {n : ℕ} (hodd : Odd n)
    (ε : ℂ) (η : ℂˣ) (z : Fin (n / 2) → ℂˣ) :
    1 - C (ε * (η : ℂ)) * X ∣
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun k ↦ ε * (inertTwistedSatakeTuple (n := n) η z k : ℂ)) := by
  have hdvd_sat : 1 - C (η : ℂ) * X ∣ AutomorphicForm.unramifiedSatakeInvPoly
      (fun k ↦ (inertTwistedSatakeTuple (n := n) η z k : ℂ)) := by
    rw [unramifiedSatakeInvPoly_inertTwistedSatakeTuple, ite_eq_left hodd]; exact dvd_mul_left _ _
  have hcomp := comp_dvd_comp (R := C ε * X) hdvd_sat
  rw [← unramifiedSatakeInvPoly_mul_left, Polynomial.sub_comp, Polynomial.one_comp,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← C_mul,
    mul_comm (η : ℂ) ε] at hcomp; exact hcomp

/-- **Odd-Rank Unpaired Eigenvalue Divisibility for `signedAsaiInvPoly`**: when $n$ is odd, the
central coordinate $\eta$ contributes $1 - \varepsilon \eta X \mid P_{\mathrm{As}^\varepsilon,
\alpha_{\eta, z}}(X)$ for every $\varepsilon \in \mathbb{C}$. -/
theorem signedAsaiInvPoly_dvd_inertTwistedSatakeTuple_of_odd {n : ℕ} (hodd : Odd n)
    (ε : ℂ) (η : ℂˣ) (z : Fin (n / 2) → ℂˣ) :
    1 - C (ε * (η : ℂ)) * X ∣
      signedAsaiInvPoly ε (fun k ↦ (inertTwistedSatakeTuple (n := n) η z k : ℂ)) :=
  dvd_trans (unramifiedSatake_dvd_inertTwisted_of_odd hodd ε η z)
    (unramifiedSatakeInvPoly_dvd_signedAsaiInvPoly ε _)

/-- **Mok Odd-Rank Enhanced Multiplicity for the Matching Sign ($\varepsilon = \eta$,
$\eta^2 = 1$)**: when $n$ is odd and $\eta^2 = 1$, the central coordinate $\eta$ supplies an extra
factor $(1 - X)$, giving $(1 - X)^{\lfloor n / 2 \rfloor + 1} \mid
P_{\mathrm{As}^\eta, \alpha_{\eta, z}}(X)$. -/
theorem signedAsaiInvPoly_pow_succ_dvd_inertTwistedSatakeTuple_of_odd {n : ℕ} (hodd : Odd n)
    {η : ℂˣ} (hη : η ^ 2 = 1) (z : Fin (n / 2) → ℂˣ) :
    (1 - X) ^ (n / 2 + 1) ∣
      signedAsaiInvPoly (η : ℂ) (fun k ↦ (inertTwistedSatakeTuple (n := n) η z k : ℂ)) := by
  have hηC : (η : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hη, Units.val_one]
  rw [signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq, pow_succ']
  refine mul_dvd_mul
    (by simpa [← sq, hηC] using unramifiedSatake_dvd_inertTwisted_of_odd hodd (η : ℂ) η z) ?_
  have hcomp := comp_dvd_comp (R := X ^ 2)
    (exteriorSquareInvPoly_pow_dvd_inertTwistedSatakeTuple (n := n) η z)
  rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp, hηC, map_one, one_mul] at hcomp
  exact dvd_trans (pow_dvd_pow_of_dvd ⟨1 + X, by ring⟩ (n / 2)) hcomp

/-- **Double Factor $(1 - X)^2$ in Odd Rank $n \ge 3$ for the Matching Sign ($\varepsilon = \eta$,
$\eta^2 = 1$)**: `(1 - X) ^ 2` divides `signedAsaiInvPoly (η : ℂ)` on
`inertTwistedSatakeTuple η z`. -/
theorem signedAsaiInvPoly_sq_dvd_inertTwistedSatakeTuple_of_odd_of_three_le {n : ℕ}
    (hodd : Odd n) (hn : 3 ≤ n) {η : ℂˣ} (hη : η ^ 2 = 1) (z : Fin (n / 2) → ℂˣ) :
    (1 - X) ^ 2 ∣
      signedAsaiInvPoly (η : ℂ) (fun k ↦ (inertTwistedSatakeTuple (n := n) η z k : ℂ)) :=
  dvd_trans (pow_dvd_pow (1 - X) (by omega : 2 ≤ n / 2 + 1))
    (signedAsaiInvPoly_pow_succ_dvd_inertTwistedSatakeTuple_of_odd hodd hη z)

/-- At rank $n = 1$, `exteriorSquareInvPoly` is identically $1$. -/
@[simp] theorem exteriorSquareInvPoly_fin_one (α : Fin 1 → ℂ) : exteriorSquareInvPoly α = 1 := by
  rw [exteriorSquareInvPoly, Fin.prod_univ_one,
    show Finset.Ioi (0 : Fin 1) = ∅ by ext j; simp, Finset.prod_empty]

/-- Explicit rank-$1$ formula: $P_{\mathrm{As}^\varepsilon, \alpha_{\eta, z}}(T) =
1 - \varepsilon \eta T$. -/
theorem signedAsaiInvPoly_inertTwistedSatakeTuple_one (ε : ℂ) (η : ℂˣ) (z : Fin (1 / 2) → ℂˣ) :
    signedAsaiInvPoly ε (fun k ↦ (inertTwistedSatakeTuple (n := 1) η z k : ℂ)) =
      1 - C (ε * (η : ℂ)) * X := by
  rw [signedAsaiInvPoly_eq_of_unramifiedSatakeInvPoly_eq ε
    (unramifiedSatakeInvPoly_modelInertTuple (n := 1) η z),
    signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq, exteriorSquareInvPoly_fin_one,
    Polynomial.one_comp, mul_one, AutomorphicForm.unramifiedSatakeInvPoly_def, Fin.prod_univ_one]
  simp [modelInertTuple]

/-- **Rank-$1$ Signed Asai Pole Equivalence**: vanishes at $T = 1$ iff $\varepsilon \eta = 1$. -/
theorem signedAsaiInvPoly_eval_one_inertTwistedSatakeTuple_one_iff (ε : ℂ) (η : ℂˣ)
    (z : Fin (1 / 2) → ℂˣ) :
    (signedAsaiInvPoly ε (fun k ↦ (inertTwistedSatakeTuple (n := 1) η z k : ℂ))).eval 1 = 0 ↔
      ε * (η : ℂ) = 1 := by
  rw [signedAsaiInvPoly_inertTwistedSatakeTuple_one]
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_one, sub_eq_zero]; exact eq_comm

/-- **Rank-$1$ $\mathrm{As}^+$ Pole Equivalence**: vanishes at $T = 1$ iff $\eta = 1$. -/
theorem asaiPlusInvPoly_eval_one_inertTwistedSatakeTuple_one_iff (η : ℂˣ) (z : Fin (1 / 2) → ℂˣ) :
    (asaiPlusInvPoly (fun k ↦ (inertTwistedSatakeTuple (n := 1) η z k : ℂ))).eval 1 = 0 ↔
      (η : ℂ) = 1 := by
  rw [asaiPlusInvPoly, signedAsaiInvPoly_eval_one_inertTwistedSatakeTuple_one_iff, one_mul]

/-- **Rank-$1$ $\mathrm{As}^-$ Pole Equivalence**: vanishes at $T = 1$ iff $\eta = -1$. -/
theorem asaiMinusInvPoly_eval_one_inertTwistedSatakeTuple_one_iff (η : ℂˣ) (z : Fin (1 / 2) → ℂˣ) :
    (asaiMinusInvPoly (fun k ↦ (inertTwistedSatakeTuple (n := 1) η z k : ℂ))).eval 1 = 0 ↔
      (η : ℂ) = -1 := by
  rw [asaiMinusInvPoly, signedAsaiInvPoly_eval_one_inertTwistedSatakeTuple_one_iff]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

/-- **Rank-$1$ Exact Mok Conjugate-Self-Dual Dichotomy ($\eta^2 = 1$)**: the matching Asai
polynomial vanishes at $1$ while the opposite Asai polynomial evaluates to $2 \neq 0$. -/
theorem signedAsaiInvPoly_dichotomy_inertTwistedSatakeTuple_one {η : ℂˣ} (hη : η ^ 2 = 1)
    (z : Fin (1 / 2) → ℂˣ) :
    let α : Fin 1 → ℂ := fun k ↦ (inertTwistedSatakeTuple (n := 1) η z k : ℂ)
    (signedAsaiInvPoly (η : ℂ) α).eval 1 = 0 ∧ (signedAsaiInvPoly (-(η : ℂ)) α).eval 1 = 2 := by
  have hηC : (η : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hη, Units.val_one]
  refine ⟨?_, ?_⟩ <;> rw [signedAsaiInvPoly_inertTwistedSatakeTuple_one]
  · simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_one]; rw [← sq, hηC, sub_self]
  · simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_one, neg_mul]
    rw [← sq, hηC]; norm_num

end UnramifiedAsaiPoleCriterion

/-! ### 4. Concrete Rank-1, Rank-2, and Rank-3 Formulas and Sharpness Counterexamples -/

section ConcreteRanksAndSharpness

/-- Explicit rank-$1$ formulas for `inertBaseChangeInvPoly`, `signedAsaiInvPoly`, and
`tensorSquareInvPoly`. -/
theorem signedAsaiInvPoly_fin_one (ε : ℂ) (α : Fin 1 → ℂ) :
    inertBaseChangeInvPoly α = 1 - C (α 0 ^ 2) * X ∧
      signedAsaiInvPoly ε α = 1 - C (ε * α 0) * X ∧
      tensorSquareInvPoly α = 1 - C (α 0 ^ 2) * X := by
  refine ⟨by rw [inertBaseChangeInvPoly, Fin.prod_univ_one], ?_,
    by rw [tensorSquareInvPoly, Fin.prod_univ_one, Fin.prod_univ_one, sq]⟩
  rw [signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq, exteriorSquareInvPoly_fin_one,
    Polynomial.one_comp, mul_one, AutomorphicForm.unramifiedSatakeInvPoly_def, Fin.prod_univ_one]

/-- Explicit rank-$2$ formula: $P_{\wedge^2, (\alpha_0, \alpha_1)}(X) = 1 - \alpha_0 \alpha_1 X$. -/
theorem exteriorSquareInvPoly_fin_two (α : Fin 2 → ℂ) :
    exteriorSquareInvPoly α = 1 - C (α 0 * α 1) * X := by
  rw [exteriorSquareInvPoly, Fin.prod_univ_two,
    show Finset.Ioi (0 : Fin 2) = {1} by ext j; fin_cases j <;> simp,
    show Finset.Ioi (1 : Fin 2) = ∅ by ext j; fin_cases j <;> simp,
    Finset.prod_singleton, Finset.prod_empty, mul_one]

/-- Explicit rank-$2$ formula for `signedAsaiInvPoly ε α` (degree $4$). -/
theorem signedAsaiInvPoly_fin_two (ε : ℂ) (α : Fin 2 → ℂ) :
    signedAsaiInvPoly ε α =
      (1 - C (ε * α 0) * X) * (1 - C (ε * α 1) * X) * (1 - C (α 0 * α 1) * X ^ 2) := by
  rw [signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq,
    AutomorphicForm.unramifiedSatakeInvPoly_def, Fin.prod_univ_two, exteriorSquareInvPoly_fin_two,
    Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp]

/-- Explicit rank-$3$ formula for `exteriorSquareInvPoly α`. -/
theorem exteriorSquareInvPoly_fin_three (α : Fin 3 → ℂ) :
    exteriorSquareInvPoly α =
      (1 - C (α 0 * α 1) * X) * (1 - C (α 0 * α 2) * X) * (1 - C (α 1 * α 2) * X) := by
  rw [exteriorSquareInvPoly, Fin.prod_univ_three,
    show Finset.Ioi (0 : Fin 3) = {1, 2} by ext j; fin_cases j <;> simp,
    show Finset.Ioi (1 : Fin 3) = {2} by ext j; fin_cases j <;> simp,
    show Finset.Ioi (2 : Fin 3) = ∅ by ext j; fin_cases j <;> simp,
    Finset.prod_pair (by omega : (1 : Fin 3) ≠ 2), Finset.prod_singleton, Finset.prod_empty,
    mul_one]

/-- Explicit rank-$3$ formula for `signedAsaiInvPoly ε α` (degree $9$). -/
theorem signedAsaiInvPoly_fin_three (ε : ℂ) (α : Fin 3 → ℂ) :
    signedAsaiInvPoly ε α =
      (1 - C (ε * α 0) * X) * (1 - C (ε * α 1) * X) * (1 - C (ε * α 2) * X) *
        ((1 - C (α 0 * α 1) * X ^ 2) * (1 - C (α 0 * α 2) * X ^ 2) *
          (1 - C (α 1 * α 2) * X ^ 2)) := by
  rw [signedAsaiInvPoly_eq_unramifiedSatake_mul_exterior_comp_sq,
    AutomorphicForm.unramifiedSatakeInvPoly_def, Fin.prod_univ_three,
    exteriorSquareInvPoly_fin_three]
  simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.C_comp,
    Polynomial.X_comp]

/-- **Non-Self-Dual Non-Vanishing Sharpness (`α = fun _ ↦ 2`)**: in every rank $n \in \mathbb{N}$,
$\alpha = (2, \dots, 2)$ has nonzero evaluations at $X = 1$ for `As⁺`, `As⁻`, `∧²`, `Sym²`, `⊗²`. -/
theorem asaiInvPoly_eval_one_const_two_ne_zero (n : ℕ) :
    (asaiPlusInvPoly (fun _ : Fin n ↦ (2 : ℂ))).eval 1 ≠ 0 ∧
      (asaiMinusInvPoly (fun _ : Fin n ↦ (2 : ℂ))).eval 1 ≠ 0 ∧
      (exteriorSquareInvPoly (fun _ : Fin n ↦ (2 : ℂ))).eval 1 ≠ 0 ∧
      (symmetricSquareInvPoly (fun _ : Fin n ↦ (2 : ℂ))).eval 1 ≠ 0 ∧
      (tensorSquareInvPoly (fun _ : Fin n ↦ (2 : ℂ))).eval 1 ≠ 0 := by
  have hext : (exteriorSquareInvPoly (fun _ : Fin n ↦ (2 : ℂ))).eval 1 ≠ 0 := by
    rw [exteriorSquareInvPoly_eval]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by norm_num
  have hpos : (asaiPlusInvPoly (fun _ : Fin n ↦ (2 : ℂ))).eval 1 ≠ 0 := by
    rw [asaiPlusInvPoly, signedAsaiInvPoly_eval]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by norm_num)
      (by simpa [exteriorSquareInvPoly_eval] using hext)
  have hneg : (asaiMinusInvPoly (fun _ : Fin n ↦ (2 : ℂ))).eval 1 ≠ 0 := by
    rw [asaiMinusInvPoly, signedAsaiInvPoly_eval]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by norm_num)
      (by simpa [exteriorSquareInvPoly_eval] using hext)
  have hten : (tensorSquareInvPoly (fun _ : Fin n ↦ (2 : ℂ))).eval 1 ≠ 0 := by
    rw [ne_eq, show (1 : ℂ) = 1 ^ 2 by norm_num, tensorSquareInvPoly_eval_sq_eq_zero_iff_asai]
    push Not; exact ⟨hpos, hneg⟩
  exact ⟨hpos, hneg, hext, mt (tensorSquareInvPoly_eval_eq_zero_iff_symmetricSquare _ 1).mpr hten,
    hten⟩

/-- **Rank-$1$ Conjugate-Orthogonal vs.\ Conjugate-Symplectic Dichotomy**: at $\eta = +1$,
`As⁺(1) = 0, As⁻(1) = 2`; at $\eta = -1$, `As⁻(1) = 0, As⁺(1) = 2`. -/
theorem asaiInvPoly_sharpness_rank_one_dichotomy :
    (asaiPlusInvPoly (![1] : Fin 1 → ℂ)).eval 1 = 0 ∧
      (asaiMinusInvPoly (![1] : Fin 1 → ℂ)).eval 1 = 2 ∧
      (asaiMinusInvPoly (![-1] : Fin 1 → ℂ)).eval 1 = 0 ∧
      (asaiPlusInvPoly (![-1] : Fin 1 → ℂ)).eval 1 = 2 := by
  refine ⟨by rw [asaiPlusInvPoly, (signedAsaiInvPoly_fin_one _ _).2.1]; simp, ?_, ?_, ?_⟩ <;>
    first
    | (rw [asaiMinusInvPoly, (signedAsaiInvPoly_fin_one _ _).2.1]
       simp only [Matrix.cons_val_zero, eval_sub, eval_one, eval_mul, eval_C, eval_X]; norm_num)
    | (rw [asaiPlusInvPoly, (signedAsaiInvPoly_fin_one _ _).2.1]
       simp only [Matrix.cons_val_zero, eval_sub, eval_one, eval_mul, eval_C, eval_X]; norm_num)

/-- **Rank-$2$ Reducible Witness (`α = ![1, -1]`, $1 \boxplus \chi_-$)**:
$P_{\mathrm{As}^+}(T) = P_{\mathrm{As}^-}(T) = 1 - T^4$, both vanish at $T = 1$, and
$P_{\mathrm{As}^+}(T) P_{\mathrm{As}^-}(T) = (1 - T^4)^2 = P_{\otimes^2}(T^2)$. -/
theorem asaiInvPoly_sharpness_rank_two_one_neg_one :
    let α : Fin 2 → ℂ := ![1, -1]
    asaiPlusInvPoly α = 1 - X ^ 4 ∧ asaiMinusInvPoly α = 1 - X ^ 4 ∧
      (asaiPlusInvPoly α).eval 1 = 0 ∧ (asaiMinusInvPoly α).eval 1 = 0 ∧
      asaiPlusInvPoly α * asaiMinusInvPoly α = (1 - X ^ 4) ^ 2 ∧
      (tensorSquareInvPoly α).comp (X ^ 2) = (1 - X ^ 4) ^ 2 := by
  let α : Fin 2 → ℂ := ![1, -1]
  have hp : asaiPlusInvPoly α = 1 - X ^ 4 := by
    rw [asaiPlusInvPoly, signedAsaiInvPoly_fin_two]; simp [α]; ring
  have hm : asaiMinusInvPoly α = 1 - X ^ 4 := by
    rw [asaiMinusInvPoly, signedAsaiInvPoly_fin_two]; simp [α]; ring
  have hmul : asaiPlusInvPoly α * asaiMinusInvPoly α = (1 - X ^ 4) ^ 2 := by rw [hp, hm, sq]
  exact ⟨hp, hm, by rw [hp]; norm_num, by rw [hm]; norm_num, hmul,
    by rw [← asaiPlusInvPoly_mul_asaiMinusInvPoly, hmul]⟩

/-- **Odd Rank-$3$ Conjugate-Symplectic Witness (`α = ![-2, -1, -1/2]`, $\eta = -1$)**:
$(1 - X)^2 \mid P_{\mathrm{As}^-}(X)$, whereas $P_{\mathrm{As}^+}(X)$ has only a simple zero at
$X = 1$. -/
theorem asaiInvPoly_sharpness_rank_three_symplectic :
    let α : Fin 3 → ℂ := ![-2, -1, -(1 / 2)]
    (1 - X) ^ 2 ∣ asaiMinusInvPoly α ∧
      (1 - X) ∣ asaiPlusInvPoly α ∧ ¬ (1 - X) ^ 2 ∣ asaiPlusInvPoly α := by
  let α : Fin 3 → ℂ := ![-2, -1, -(1 / 2)]
  have h01 : α 0 * α 1 = 2 := by simp [α]
  have h02 : α 0 * α 2 = 1 := by simp [α]
  have h12 : α 1 * α 2 = 1 / 2 := by simp [α]
  have hm : asaiMinusInvPoly α = (1 - X) ^ 2 *
      ((1 - C 2 * X) * (1 - C (1 / 2) * X) *
        (1 - C 2 * X ^ 2) * (1 + X) * (1 - C (1 / 2) * X ^ 2)) := by
    rw [asaiMinusInvPoly, signedAsaiInvPoly_fin_three, h01, h02, h12,
      show (-1 : ℂ) * α 0 = 2 by simp [α], show (-1 : ℂ) * α 1 = 1 by simp [α],
      show (-1 : ℂ) * α 2 = 1 / 2 by simp [α], map_one, one_mul]; ring
  let Q : ℂ[X] := (1 + C 2 * X) * (1 + X) * (1 + C (1 / 2) * X) *
    (1 - C 2 * X ^ 2) * (1 + X) * (1 - C (1 / 2) * X ^ 2)
  have hp : asaiPlusInvPoly α = (1 - X) * Q := by
    rw [asaiPlusInvPoly, signedAsaiInvPoly_fin_three, h01, h02, h12]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, one_mul, map_neg, map_one, Q]; ring
  refine ⟨⟨_, hm⟩, ⟨Q, hp⟩, fun hsq ↦ ?_⟩; rw [hp, sq] at hsq
  have h1X_ne : (1 : ℂ[X]) - X ≠ 0 := fun hz ↦ by have h0' := congrArg (eval 0) hz; simp at h0'
  have hQ0 : Q.eval 1 = 0 :=
    (one_sub_X_dvd_iff_eval_one_eq_zero Q).mp ((mul_dvd_mul_iff_left h1X_ne).mp hsq)
  simp only [Q, eval_mul, eval_add, eval_sub, eval_one, eval_C, eval_X, eval_pow] at hQ0
  norm_num at hQ0

/-- **Sharpness of $\eta^2 = 1$ for `inertTwistedSatakeTuple` Pole at $X = 1$**: at $\eta = 2$,
$n = 2$, $z = 1$, `P_{∧²}(1) = -3` and neither `As⁺` nor `As⁻` vanishes at $X = 1$. -/
theorem asaiInvPoly_sharpness_inertTwisted_eta_two :
    ∃ η : ℂˣ, η ^ 2 ≠ 1 ∧ ∀ z : Fin (2 / 2) → ℂˣ, z 0 = 1 →
      (exteriorSquareInvPoly
          (fun k ↦ (inertTwistedSatakeTuple (n := 2) η z k : ℂ))).eval 1 = -3 ∧
        (asaiPlusInvPoly
            (fun k ↦ (inertTwistedSatakeTuple (n := 2) η z k : ℂ))).eval 1 ≠ 0 ∧
        (asaiMinusInvPoly
            (fun k ↦ (inertTwistedSatakeTuple (n := 2) η z k : ℂ))).eval 1 ≠ 0 := by
  let η : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
  refine ⟨η, fun hsq ↦ by have hv := congrArg Units.val hsq; norm_num [η, sq] at hv,
    fun z hz ↦ ?_⟩
  have hm : modelInertTuple (n := 2) (η : ℂ) z = fun _ : Fin 2 ↦ (2 : ℂ) := by
    ext i; fin_cases i <;> simp [modelInertTuple, η, hz]
  have hpoly := unramifiedSatakeInvPoly_modelInertTuple (n := 2) η z; rw [hm] at hpoly
  rw [exteriorSquareInvPoly_eq_of_unramifiedSatakeInvPoly_eq hpoly,
    asaiPlusInvPoly, signedAsaiInvPoly_eq_of_unramifiedSatakeInvPoly_eq 1 hpoly,
    asaiMinusInvPoly, signedAsaiInvPoly_eq_of_unramifiedSatakeInvPoly_eq (-1) hpoly]
  obtain ⟨hp, hn, _, _, _⟩ := asaiInvPoly_eval_one_const_two_ne_zero 2
  exact ⟨by rw [exteriorSquareInvPoly_fin_two]; norm_num, hp, hn⟩

/-- **Sharpness of $\forall i, \alpha_i \neq 0$ and $\varepsilon \neq 0$ for Degree Formulas**:
on $\alpha = (1, 0)$ all five local $L$-polynomials drop below their generic degrees, and at
$\varepsilon = 0$ on $\alpha = (1, 1)$, `signedAsaiInvPoly 0` drops strictly below $2^2 = 4$. -/
theorem asaiInvPoly_sharpness_natDegree_lt :
    (exteriorSquareInvPoly (![1, 0] : Fin 2 → ℂ)).natDegree < 2 * (2 - 1) / 2 ∧
      (symmetricSquareInvPoly (![1, 0] : Fin 2 → ℂ)).natDegree < 2 * (2 + 1) / 2 ∧
      (tensorSquareInvPoly (![1, 0] : Fin 2 → ℂ)).natDegree < 2 ^ 2 ∧
      (asaiPlusInvPoly (![1, 0] : Fin 2 → ℂ)).natDegree < 2 ^ 2 ∧
      (asaiMinusInvPoly (![1, 0] : Fin 2 → ℂ)).natDegree < 2 ^ 2 ∧
      (signedAsaiInvPoly 0 (![1, 1] : Fin 2 → ℂ)).natDegree < 2 ^ 2 := by
  have hext : exteriorSquareInvPoly (![1, 0] : Fin 2 → ℂ) = 1 := by
    rw [exteriorSquareInvPoly_fin_two]; simp
  have hsym : symmetricSquareInvPoly (![1, 0] : Fin 2 → ℂ) = 1 - X := by
    rw [symmetricSquareInvPoly_eq_inertBaseChange_mul_exterior, hext, mul_one,
      inertBaseChangeInvPoly, Fin.prod_univ_two]; simp
  have hten : tensorSquareInvPoly (![1, 0] : Fin 2 → ℂ) = 1 - X := by
    rw [tensorSquareInvPoly_eq_symmetricSquare_mul_exterior, hsym, hext, mul_one]
  have hpos : asaiPlusInvPoly (![1, 0] : Fin 2 → ℂ) = 1 - X := by
    rw [asaiPlusInvPoly, signedAsaiInvPoly_fin_two]; simp
  have hneg : asaiMinusInvPoly (![1, 0] : Fin 2 → ℂ) = 1 + X := by
    rw [asaiMinusInvPoly, signedAsaiInvPoly_fin_two]; simp [sub_neg_eq_add]
  have hdeg_sub : (1 - X : ℂ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have hdeg_add : (1 + X : ℂ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  have hzero_deg : (signedAsaiInvPoly 0 (![1, 1] : Fin 2 → ℂ)).natDegree = 2 := by
    simpa using signedAsaiInvPoly_zero_natDegree_of_ne_zero
      (fun i : Fin 2 ↦ by fin_cases i <;> norm_num : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℂ) i ≠ 0)
  rw [hext, hsym, hten, hpos, hneg, natDegree_one, hzero_deg]; omega

end ConcreteRanksAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
