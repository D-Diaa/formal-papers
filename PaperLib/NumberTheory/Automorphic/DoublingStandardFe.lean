/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Twisted Standard Euler Polynomials, Pole-Clearing Algebra, and Functional-Equation Parity

Elementary algebraic and complex-analytic tools surrounding local twisted standard Euler factors
and candidate-pole clearing polynomials, proved unconditionally under standard Lean axioms:

* **Unramified degree-$2m$ twisted standard Euler polynomials and log-derivative series**:
  `hermEulerPoly`, `hermLocalEuler`, Weyl `Equiv.Perm` invariance, contragredient Satake
  inversion and parity-sign twist duality, open unit-disk polynomial bounds, Ramanujan half-plane
  nonvanishing and lower bounds, Satake power-sum trace coefficients `hermEulerTraceCoeff`,
  exact logarithmic-derivative identity `hermEulerPoly_logDeriv_eq`, and `HasSum`/`Summable`
  convergence of `hermLogDerivTerm`.
* **Half-integer candidate-pole clearing polynomials and simple-pole entire extensions**:
  half-integer points `yamanaUpperPole` and `yamanaLowerPole`, degree-$2m$ monic clearing
  polynomial `yamanaClearPoly`, reflection invariance under $s \mapsto 1 - s$, open critical-strip
  nonvanishing, functional-equation preservation under `yamanaClearedCompletedL`, and entire
  (`Differentiable ℂ`) extension of simple-pole principal-part models `yamanaPrincipalExpansion`.
* **Root-number monomials and central symmetry parity**:
  central sign dichotomy `selfDual_central_sign_and_vanishing` over characteristic-zero fields,
  root-number monomial `globalRootMonomial` with multiplicativity and critical-line unitarity,
  and polynomial central order-of-vanishing parity `poly_even_symm_deriv_half_zero` and
  `poly_odd_symm_central_order_parity`.

## References

* D. Bump, *Automorphic Forms and Representations*, Cambridge Univ. Press, 1997.
* E. M. Lapid and S. Rallis, *On the local factors of representations of classical groups*,
  Ohio State Univ. Math. Res. Inst. Publ. **11**, de Gruyter, 2005, pp. 309–359.
* I. Piatetski-Shapiro and S. Rallis, *L-functions for the classical groups*, Lecture Notes in
  Math. **1254**, Springer, 1987, pp. 1–52.
* S. Yamana, *L-functions and theta correspondence for classical groups*, Invent. Math. **196**
  (2014), 651–732.
-/

public section

open Finset Polynomial

namespace PaperLib.NumberTheory.Automorphic.DoublingStandardFe

/-! ### 1. Unramified Twisted Standard Euler Polynomials and Logarithmic-Derivative Series -/

/-- Degree-$2m$ local twisted Hermitian standard Euler denominator polynomial
$\prod_{j=0}^{m-1} (1 - \alpha_j \chi X)(1 - \eta \alpha_j^{-1} \chi X) \in \mathbb{C}[X]$. -/
noncomputable def hermEulerPoly (m : ℕ) (α : Fin m → ℂˣ) (χ η : ℂˣ) : Polynomial ℂ :=
  ∏ j : Fin m, (1 - C ((α j : ℂ) * (χ : ℂ)) * X) *
    (1 - C ((η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ)) * X)

/-- Definitional expansion of `hermEulerPoly`. -/
theorem hermEulerPoly_def (m : ℕ) (α : Fin m → ℂˣ) (χ η : ℂˣ) :
    hermEulerPoly m α χ η =
      ∏ j : Fin m, (1 - C ((α j : ℂ) * (χ : ℂ)) * X) *
        (1 - C ((η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ)) * X) := by
  unfold hermEulerPoly
  rfl

/-- Rank-zero specialization `hermEulerPoly 0 α χ η = 1`. -/
@[scoped simp] theorem hermEulerPoly_zero (α : Fin 0 → ℂˣ) (χ η : ℂˣ) :
    hermEulerPoly 0 α χ η = 1 := by
  simp [hermEulerPoly]

/-- Constant-term normalization `eval 0 (hermEulerPoly m α χ η) = 1`. -/
@[scoped simp] theorem hermEulerPoly_eval_zero (m : ℕ) (α : Fin m → ℂˣ) (χ η : ℂˣ) :
    eval 0 (hermEulerPoly m α χ η) = 1 := by
  unfold hermEulerPoly
  rw [eval_prod]
  exact prod_eq_one (fun _ _ ↦ by simp)

/-- Nonvanishing of `hermEulerPoly m α χ η` as a polynomial in `Polynomial ℂ`. -/
theorem hermEulerPoly_ne_zero (m : ℕ) (α : Fin m → ℂˣ) (χ η : ℂˣ) :
    hermEulerPoly m α χ η ≠ 0 := by
  intro hzero
  have hev := congrArg (eval 0) hzero
  rw [hermEulerPoly_eval_zero, eval_zero] at hev
  exact one_ne_zero hev

private theorem linear_one_sub_natDegree_eq_one (c : ℂ) (hc : c ≠ 0) :
    natDegree (1 - C c * X) = 1 ∧ (1 - C c * X : Polynomial ℂ) ≠ 0 := by
  have hlin : (1 : Polynomial ℂ) - C c * X = C (-c) * X + C 1 := by
    simp only [map_neg, map_one]
    ring
  rw [hlin]
  have hdeg : natDegree (C (-c) * X + C 1) = 1 := natDegree_linear (neg_ne_zero.mpr hc)
  refine ⟨hdeg, fun hzero ↦ ?_⟩
  rw [hzero] at hdeg
  exact Nat.zero_ne_one hdeg

/-- Exact natural degree `2 * m` of `hermEulerPoly m α χ η` for all `m : ℕ`. -/
theorem hermEulerPoly_natDegree (m : ℕ) (α : Fin m → ℂˣ) (χ η : ℂˣ) :
    natDegree (hermEulerPoly m α χ η) = 2 * m := by
  unfold hermEulerPoly
  have hfac : ∀ j ∈ (univ : Finset (Fin m)),
      natDegree ((1 - C ((α j : ℂ) * (χ : ℂ)) * X) *
        (1 - C ((η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ)) * X)) = 2 ∧
      ((1 - C ((α j : ℂ) * (χ : ℂ)) * X) *
        (1 - C ((η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ)) * X)) ≠ 0 := by
    intro j _
    obtain ⟨hd1, hne1⟩ := linear_one_sub_natDegree_eq_one _
      (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
    obtain ⟨hd2, hne2⟩ := linear_one_sub_natDegree_eq_one _
      (mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) (Units.ne_zero _))
    refine ⟨?_, mul_ne_zero hne1 hne2⟩
    rw [natDegree_mul hne1 hne2, hd1, hd2]
  rw [natDegree_prod _ _ (fun j hj ↦ (hfac j hj).2), sum_congr rfl (fun j hj ↦ (hfac j hj).1),
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Exact degree `2 * m` and positive `WithBot ℕ` degree of `hermEulerPoly` for `1 ≤ m`. -/
theorem hermEulerPoly_natDegree_and_deg (m : ℕ) (hm : 1 ≤ m) (α : Fin m → ℂˣ) (χ η : ℂˣ) :
    natDegree (hermEulerPoly m α χ η) = 2 * m ∧
      (0 : WithBot ℕ) < degree (hermEulerPoly m α χ η) := by
  have hnd := hermEulerPoly_natDegree m α χ η
  have hne := hermEulerPoly_ne_zero m α χ η
  have hm2 : 0 < 2 * m := by omega
  refine ⟨hnd, ?_⟩
  rw [degree_eq_natDegree hne, hnd]
  exact WithBot.coe_lt_coe.mpr hm2

/-- Weyl group `Equiv.Perm (Fin m)` permutation symmetry of `hermEulerPoly`. -/
theorem hermEulerPoly_weyl_perm (m : ℕ) (α : Fin m → ℂˣ) (χ η : ℂˣ) (σ : Equiv.Perm (Fin m)) :
    hermEulerPoly m (α ∘ σ) χ η = hermEulerPoly m α χ η :=
  Equiv.Perm.prod_comp σ univ
    (fun j ↦ (1 - C ((α j : ℂ) * (χ : ℂ)) * X) *
      (1 - C ((η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ)) * X))
    (fun _ _ ↦ mem_univ _)

/-- Contragredient Satake inversion and parity-sign twist symmetry of `hermEulerPoly`
when `η ∈ {1, -1}`. -/
theorem hermEulerPoly_contragredient (m : ℕ) (α : Fin m → ℂˣ) (χ η : ℂˣ)
    (hη : η = 1 ∨ η = -1) :
    hermEulerPoly m (fun j ↦ (α j)⁻¹) (η * χ) η = hermEulerPoly m α χ η := by
  have hsq : (η : ℂ) * (η : ℂ) = 1 := by
    rcases hη with rfl | rfl <;> simp
  unfold hermEulerPoly
  apply prod_congr rfl
  intro j _
  simp only [Units.val_mul, inv_inv]
  have h1 : (((α j)⁻¹ : ℂˣ) : ℂ) * ((η : ℂ) * (χ : ℂ)) =
      (η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) := by ring
  have h2 : (η : ℂ) * (α j : ℂ) * ((η : ℂ) * (χ : ℂ)) = (α j : ℂ) * (χ : ℂ) := by
    calc
      (η : ℂ) * (α j : ℂ) * ((η : ℂ) * (χ : ℂ))
        = ((η : ℂ) * (η : ℂ)) * ((α j : ℂ) * (χ : ℂ)) := by ring
      _ = (α j : ℂ) * (χ : ℂ) := by rw [hsq, one_mul]
  rw [h1, h2, mul_comm]

/-- Local unramified twisted standard Euler factor evaluation
$L_v(s; m, q, \alpha, \chi, \eta) = P_m(q^{-s}; \alpha, \chi, \eta)^{-1}$
(using totalized inversion in `ℂ` if the denominator vanishes). -/
noncomputable def hermLocalEuler (m q : ℕ) (α : Fin m → ℂˣ) (χ η : ℂˣ) (s : ℂ) : ℂ :=
  (eval ((q : ℂ) ^ (-s)) (hermEulerPoly m α χ η))⁻¹

/-- Definitional formula for `hermLocalEuler`. -/
theorem hermLocalEuler_def (m q : ℕ) (α : Fin m → ℂˣ) (χ η : ℂˣ) (s : ℂ) :
    hermLocalEuler m q α χ η s = (eval ((q : ℂ) ^ (-s)) (hermEulerPoly m α χ η))⁻¹ := by
  unfold hermLocalEuler
  rfl

/-- Explicit degree-$2m$ reciprocal product formula for `hermLocalEuler`. -/
theorem hermLocalEuler_eq_prod_inv (m q : ℕ) (α : Fin m → ℂˣ) (χ η : ℂˣ) (s : ℂ) :
    hermLocalEuler m q α χ η s =
      ∏ j : Fin m, ((1 - (α j : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-s)) *
        (1 - (η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-s)))⁻¹ := by
  unfold hermLocalEuler hermEulerPoly
  rw [eval_prod, ← prod_inv_distrib]
  exact prod_congr rfl (fun _ _ ↦ by simp)

/-- Simultaneous Weyl permutation symmetry and contragredient twist duality of `hermLocalEuler`. -/
theorem hermLocalEuler_weyl_and_dual (m q : ℕ) (α : Fin m → ℂˣ) (χ η : ℂˣ)
    (σ : Equiv.Perm (Fin m)) (hη : η = 1 ∨ η = -1) (s : ℂ) :
    hermLocalEuler m q (α ∘ σ) χ η s = hermLocalEuler m q α χ η s ∧
      hermLocalEuler m q (fun j ↦ (α j)⁻¹) (η * χ) η s = hermLocalEuler m q α χ η s := by
  unfold hermLocalEuler
  rw [hermEulerPoly_weyl_perm, hermEulerPoly_contragredient m α χ η hη]
  exact ⟨rfl, rfl⟩

private theorem norm_q_neg_cpow_eq_and_lt_one (q : ℕ) (hq : 2 ≤ q) (s : ℂ) (hs : 0 < s.re) :
    ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) ∧ (q : ℝ) ^ (-s.re) < 1 := by
  have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hnorm : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re]
  exact ⟨hnorm, Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_lt_zero.mpr hs)⟩

private theorem unit_eta_norm_eq_one (η : ℂˣ) (hη : η = 1 ∨ η = -1) : ‖(η : ℂ)‖ = 1 := by
  rcases hη with rfl | rfl <;> simp

private theorem unit_inv_norm_eq_one (u : ℂˣ) (hu : ‖(u : ℂ)‖ = 1) :
    ‖((u⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
  rw [Units.val_inv_eq_inv_val, norm_inv, hu, inv_one]

/-- Open unit-disk modulus bounds and nonvanishing of `eval z (hermEulerPoly m α χ η)`
for unit-circle Satake and twist parameters `‖α j‖ = 1`, `‖χ‖ = 1`, `η ∈ {1, -1}`, and
`‖z‖ < 1`. -/
theorem hermEulerPoly_eval_bounds_of_norm_lt_one (m : ℕ) (α : Fin m → ℂˣ)
    (hα : ∀ j, ‖(α j : ℂ)‖ = 1) (χ : ℂˣ) (hχ : ‖(χ : ℂ)‖ = 1) (η : ℂˣ)
    (hη : η = 1 ∨ η = -1) (z : ℂ) (hz : ‖z‖ < 1) :
    (1 - ‖z‖) ^ (2 * m) ≤ ‖eval z (hermEulerPoly m α χ η)‖ ∧
      ‖eval z (hermEulerPoly m α χ η)‖ ≤ (1 + ‖z‖) ^ (2 * m) ∧
      eval z (hermEulerPoly m α χ η) ≠ 0 := by
  have hη_norm : ‖(η : ℂ)‖ = 1 := unit_eta_norm_eq_one η hη
  have hfac_bounds : ∀ j ∈ (univ : Finset (Fin m)),
      (1 - ‖z‖) ^ 2 ≤ ‖(1 - (α j : ℂ) * (χ : ℂ) * z) *
        (1 - (η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * z)‖ ∧
      ‖(1 - (α j : ℂ) * (χ : ℂ) * z) *
        (1 - (η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * z)‖ ≤ (1 + ‖z‖) ^ 2 := by
    intro j _
    have hn1 : ‖(α j : ℂ) * (χ : ℂ) * z‖ = ‖z‖ := by
      rw [norm_mul, norm_mul, hα j, hχ, one_mul, one_mul]
    have hn2 : ‖(η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * z‖ = ‖z‖ := by
      rw [norm_mul, norm_mul, norm_mul, hη_norm, unit_inv_norm_eq_one (α j) (hα j), hχ]
      ring
    have hlow1 : 1 - ‖z‖ ≤ ‖1 - (α j : ℂ) * (χ : ℂ) * z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((α j : ℂ) * (χ : ℂ) * z)
      rwa [norm_one, hn1] at htri
    have hlow2 : 1 - ‖z‖ ≤ ‖1 - (η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * z)
      rwa [norm_one, hn2] at htri
    have hup1 : ‖1 - (α j : ℂ) * (χ : ℂ) * z‖ ≤ 1 + ‖z‖ := by
      have htri := norm_sub_le (1 : ℂ) ((α j : ℂ) * (χ : ℂ) * z)
      rwa [norm_one, hn1] at htri
    have hup2 : ‖1 - (η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * z‖ ≤ 1 + ‖z‖ := by
      have htri := norm_sub_le (1 : ℂ) ((η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * z)
      rwa [norm_one, hn2] at htri
    have hz_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
    rw [norm_mul]
    refine ⟨?_, ?_⟩
    · calc
        (1 - ‖z‖) ^ 2 = (1 - ‖z‖) * (1 - ‖z‖) := by ring
        _ ≤ ‖1 - (α j : ℂ) * (χ : ℂ) * z‖ *
              ‖1 - (η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * z‖ :=
            mul_le_mul hlow1 hlow2 (by linarith) (by linarith)
    · calc
        ‖1 - (α j : ℂ) * (χ : ℂ) * z‖ *
            ‖1 - (η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * z‖
          ≤ (1 + ‖z‖) * (1 + ‖z‖) := mul_le_mul hup1 hup2 (norm_nonneg _) (by linarith)
        _ = (1 + ‖z‖) ^ 2 := by ring
  have heval_eq : eval z (hermEulerPoly m α χ η) =
      ∏ j : Fin m, (1 - (α j : ℂ) * (χ : ℂ) * z) *
        (1 - (η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * z) := by
    unfold hermEulerPoly
    rw [eval_prod]
    exact prod_congr rfl (fun _ _ ↦ by simp)
  have hlow_prod : (1 - ‖z‖) ^ (2 * m) ≤ ‖eval z (hermEulerPoly m α χ η)‖ := by
    rw [heval_eq, norm_prod]
    calc
      (1 - ‖z‖) ^ (2 * m) = ((1 - ‖z‖) ^ 2) ^ m := by rw [← pow_mul]
      _ = ∏ _j : Fin m, (1 - ‖z‖) ^ 2 := by rw [prod_const, card_univ, Fintype.card_fin]
      _ ≤ ∏ j : Fin m, ‖(1 - (α j : ℂ) * (χ : ℂ) * z) *
            (1 - (η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * z)‖ := by
          gcongr with j hj
          exact (hfac_bounds j hj).1
  have hup_prod : ‖eval z (hermEulerPoly m α χ η)‖ ≤ (1 + ‖z‖) ^ (2 * m) := by
    rw [heval_eq, norm_prod]
    calc
      ∏ j : Fin m, ‖(1 - (α j : ℂ) * (χ : ℂ) * z) *
          (1 - (η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * z)‖
        ≤ ∏ _j : Fin m, (1 + ‖z‖) ^ 2 := by
          gcongr with j hj
          exact (hfac_bounds j hj).2
      _ = ((1 + ‖z‖) ^ 2) ^ m := by rw [prod_const, card_univ, Fintype.card_fin]
      _ = (1 + ‖z‖) ^ (2 * m) := by rw [← pow_mul]
  have hpos_low : 0 < (1 - ‖z‖) ^ (2 * m) := pow_pos (by linarith) (2 * m)
  refine ⟨hlow_prod, hup_prod, fun hzero ↦ ?_⟩
  rw [hzero, norm_zero] at hlow_prod
  linarith

/-- Nonvanishing of `eval ((q : ℂ) ^ (-s)) (hermEulerPoly m α χ η)` in the Ramanujan
half-plane `0 < s.re` for `2 ≤ q` and unit parameters. -/
theorem hermEulerPoly_eval_ramanujan_ne_zero (m q : ℕ) (hq : 2 ≤ q) (α : Fin m → ℂˣ)
    (hα : ∀ j, ‖(α j : ℂ)‖ = 1) (χ : ℂˣ) (hχ : ‖(χ : ℂ)‖ = 1) (η : ℂˣ)
    (hη : η = 1 ∨ η = -1) (s : ℂ) (hs : 0 < s.re) :
    eval ((q : ℂ) ^ (-s)) (hermEulerPoly m α χ η) ≠ 0 := by
  obtain ⟨hq_eq, hq_lt⟩ := norm_q_neg_cpow_eq_and_lt_one q hq s hs
  have hz : ‖(q : ℂ) ^ (-s)‖ < 1 := hq_eq.symm ▸ hq_lt
  exact (hermEulerPoly_eval_bounds_of_norm_lt_one m α hα χ hχ η hη ((q : ℂ) ^ (-s)) hz).2.2

/-- Exact cancellation `hermLocalEuler m q α χ η s * eval (q ^ (-s)) (hermEulerPoly m α χ η) = 1`
in the Ramanujan half-plane `0 < s.re`. -/
theorem hermLocalEuler_mul_eval_eq_one (m q : ℕ) (hq : 2 ≤ q) (α : Fin m → ℂˣ)
    (hα : ∀ j, ‖(α j : ℂ)‖ = 1) (χ : ℂˣ) (hχ : ‖(χ : ℂ)‖ = 1) (η : ℂˣ)
    (hη : η = 1 ∨ η = -1) (s : ℂ) (hs : 0 < s.re) :
    hermLocalEuler m q α χ η s * eval ((q : ℂ) ^ (-s)) (hermEulerPoly m α χ η) = 1 :=
  inv_mul_cancel₀ (hermEulerPoly_eval_ramanujan_ne_zero m q hq α hα χ hχ η hη s hs)

/-- Ramanujan half-plane strict norm lower bound and nonvanishing of `hermLocalEuler`
for `1 ≤ m`, `2 ≤ q`, `η ∈ {1, -1}`, tempered Satake parameters, and `0 < s.re`. -/
theorem hermLocalEuler_ramanujan_ne_zero (m : ℕ) (hm : 1 ≤ m) (q : ℕ) (hq : 2 ≤ q)
    (α : Fin m → ℂˣ) (hα : ∀ j, ‖(α j : ℂ)‖ = 1) (χ : ℂˣ) (hχ : ‖(χ : ℂ)‖ = 1)
    (η : ℂˣ) (hη : η = 1 ∨ η = -1) (s : ℂ) (hs : 0 < s.re) :
    ((2 : ℝ) ^ (2 * m))⁻¹ < ‖hermLocalEuler m q α χ η s‖ ∧
      hermLocalEuler m q α χ η s ≠ 0 := by
  obtain ⟨hq_eq, hq_lt⟩ := norm_q_neg_cpow_eq_and_lt_one q hq s hs
  have hz : ‖(q : ℂ) ^ (-s)‖ < 1 := hq_eq.symm ▸ hq_lt
  obtain ⟨hlow, hup, hne⟩ :=
    hermEulerPoly_eval_bounds_of_norm_lt_one m α hα χ hχ η hη ((q : ℂ) ^ (-s)) hz
  have hdenom_pos : 0 < ‖eval ((q : ℂ) ^ (-s)) (hermEulerPoly m α χ η)‖ :=
    norm_pos_iff.mpr hne
  have hz_nonneg : 0 ≤ ‖(q : ℂ) ^ (-s)‖ := norm_nonneg _
  have hdenom_lt : ‖eval ((q : ℂ) ^ (-s)) (hermEulerPoly m α χ η)‖ < (2 : ℝ) ^ (2 * m) :=
    lt_of_le_of_lt hup (pow_lt_pow_left₀ (by linarith) (by linarith) (by omega))
  have hinv_gt : ((2 : ℝ) ^ (2 * m))⁻¹ < ‖hermLocalEuler m q α χ η s‖ := by
    unfold hermLocalEuler
    rw [norm_inv]
    exact inv_strictAnti₀ hdenom_pos hdenom_lt
  refine ⟨hinv_gt, fun hzero ↦ ?_⟩
  rw [hzero, norm_zero] at hinv_gt
  have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ (2 * m))⁻¹ := by positivity
  linarith

/-- Local Satake power-sum trace coefficient at shell index `n + 1`:
$\sum_{j=0}^{m-1} \bigl((\alpha_j \chi)^{n+1} + (\eta \alpha_j^{-1} \chi)^{n+1}\bigr)$. -/
def hermEulerTraceCoeff (m : ℕ) (α : Fin m → ℂˣ) (χ η : ℂˣ) (n : ℕ) : ℂ :=
  ∑ j : Fin m, (((α j : ℂ) * (χ : ℂ)) ^ (n + 1) +
    ((η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ)) ^ (n + 1))

/-- Definitional formula for `hermEulerTraceCoeff`. -/
theorem hermEulerTraceCoeff_def (m : ℕ) (α : Fin m → ℂˣ) (χ η : ℂˣ) (n : ℕ) :
    hermEulerTraceCoeff m α χ η n =
      ∑ j : Fin m, (((α j : ℂ) * (χ : ℂ)) ^ (n + 1) +
        ((η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ)) ^ (n + 1)) := by
  unfold hermEulerTraceCoeff
  rfl

/-- Quantitative Ramanujan shell bound `‖hermEulerTraceCoeff m α χ η n‖ ≤ 2 * m`. -/
theorem hermEulerTraceCoeff_norm_le (m : ℕ) (α : Fin m → ℂˣ) (hα : ∀ j, ‖(α j : ℂ)‖ = 1)
    (χ : ℂˣ) (hχ : ‖(χ : ℂ)‖ = 1) (η : ℂˣ) (hη : η = 1 ∨ η = -1) (n : ℕ) :
    ‖hermEulerTraceCoeff m α χ η n‖ ≤ 2 * (m : ℝ) := by
  have hη_norm : ‖(η : ℂ)‖ = 1 := unit_eta_norm_eq_one η hη
  unfold hermEulerTraceCoeff
  calc
    ‖∑ j : Fin m, (((α j : ℂ) * (χ : ℂ)) ^ (n + 1) +
        ((η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ)) ^ (n + 1))‖
      ≤ ∑ j : Fin m, ‖((α j : ℂ) * (χ : ℂ)) ^ (n + 1) +
          ((η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ)) ^ (n + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin m, (2 : ℝ) := by
        apply sum_le_sum
        intro j _
        have h1 : ‖((α j : ℂ) * (χ : ℂ)) ^ (n + 1)‖ = 1 := by
          rw [norm_pow, norm_mul, hα j, hχ, one_mul, one_pow]
        have h2 : ‖((η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ)) ^ (n + 1)‖ = 1 := by
          rw [norm_pow, norm_mul, norm_mul, hη_norm, unit_inv_norm_eq_one (α j) (hα j), hχ]
          norm_num
        have htri := norm_add_le (((α j : ℂ) * (χ : ℂ)) ^ (n + 1))
          (((η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ)) ^ (n + 1))
        linarith
    _ = 2 * (m : ℝ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Shell `n` term of the local logarithmic-derivative Euler series:
`hermEulerTraceCoeff m α χ η n * (q ^ (-s)) ^ (n + 1)`. -/
noncomputable def hermLogDerivTerm (m q : ℕ) (α : Fin m → ℂˣ) (χ η : ℂˣ)
    (s : ℂ) (n : ℕ) : ℂ :=
  hermEulerTraceCoeff m α χ η n * ((q : ℂ) ^ (-s)) ^ (n + 1)

/-- Definitional formula for `hermLogDerivTerm`. -/
theorem hermLogDerivTerm_def (m q : ℕ) (α : Fin m → ℂˣ) (χ η : ℂˣ) (s : ℂ) (n : ℕ) :
    hermLogDerivTerm m q α χ η s n =
      hermEulerTraceCoeff m α χ η n * ((q : ℂ) ^ (-s)) ^ (n + 1) := by
  unfold hermLogDerivTerm
  rfl

private theorem eval_derivative_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℂ) (z : ℂ) (hf : ∀ i ∈ s, eval z (f i) ≠ 0) :
    eval z (derivative (∏ i ∈ s, f i)) =
      (∏ i ∈ s, eval z (f i)) * ∑ i ∈ s, eval z (derivative (f i)) * (eval z (f i))⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : eval z (f a) ≠ 0 := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, eval z (f i) ≠ 0 := fun i hi ↦ hf i (mem_insert_of_mem hi)
    rw [prod_insert ha, derivative_mul, eval_add, eval_mul, eval_mul, eval_prod,
      ih hfs, prod_insert ha, sum_insert ha]
    set P : ℂ := ∏ i ∈ s, eval z (f i)
    set S : ℂ := ∑ i ∈ s, eval z (derivative (f i)) * (eval z (f i))⁻¹
    have hinv : eval z (f a) * (eval z (f a))⁻¹ = 1 := mul_inv_cancel₀ hfa
    calc
      eval z (derivative (f a)) * P + eval z (f a) * (P * S)
        = (eval z (f a) * (eval z (f a))⁻¹) * eval z (derivative (f a)) * P +
            eval z (f a) * P * S := by rw [hinv]; ring
      _ = eval z (f a) * P * (eval z (derivative (f a)) * (eval z (f a))⁻¹ + S) := by ring

/-- Exact logarithmic-derivative identity connecting `-z * P_m'(z) / P_m(z)` with the rational
geometric sum over the $2m$ linear factors of `hermEulerPoly`. -/
theorem hermEulerPoly_logDeriv_eq (m : ℕ) (α : Fin m → ℂˣ) (χ η : ℂˣ) (z : ℂ)
    (hz : ∀ j : Fin m, 1 - (α j : ℂ) * (χ : ℂ) * z ≠ 0 ∧
      1 - (η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * z ≠ 0) :
    -z * eval z (derivative (hermEulerPoly m α χ η)) * (eval z (hermEulerPoly m α χ η))⁻¹ =
      ∑ j : Fin m, ((α j : ℂ) * (χ : ℂ) * z * (1 - (α j : ℂ) * (χ : ℂ) * z)⁻¹ +
        (η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * z *
          (1 - (η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * z)⁻¹) := by
  classical
  let f : Fin m → Polynomial ℂ := fun j ↦
    (1 - C ((α j : ℂ) * (χ : ℂ)) * X) *
      (1 - C ((η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ)) * X)
  have hf_ne : ∀ j ∈ (univ : Finset (Fin m)), eval z (f j) ≠ 0 := by
    intro j _
    simp only [f, eval_mul, eval_sub, eval_one, eval_C, eval_X]
    exact mul_ne_zero (hz j).1 (hz j).2
  have hev_prod : eval z (hermEulerPoly m α χ η) = ∏ j : Fin m, eval z (f j) := by
    unfold hermEulerPoly
    rw [eval_prod]
  have hprod_ne : (∏ j : Fin m, eval z (f j)) ≠ 0 := prod_ne_zero_iff.mpr hf_ne
  have hder : eval z (derivative (hermEulerPoly m α χ η)) =
      (∏ j : Fin m, eval z (f j)) * ∑ j : Fin m, eval z (derivative (f j)) * (eval z (f j))⁻¹ := by
    change eval z (derivative (∏ j : Fin m, f j)) = _
    exact eval_derivative_finset_prod univ f z hf_ne
  rw [hder, hev_prod]
  have hcancel :
      -z * ((∏ j : Fin m, eval z (f j)) *
          ∑ j : Fin m, eval z (derivative (f j)) * (eval z (f j))⁻¹) *
          (∏ j : Fin m, eval z (f j))⁻¹ =
        ∑ j : Fin m, -z * (eval z (derivative (f j)) * (eval z (f j))⁻¹) := by
    rw [mul_comm (∏ j : Fin m, eval z (f j)) _, ← mul_assoc (-z), mul_assoc,
      mul_inv_cancel₀ hprod_ne, mul_one, mul_sum]
  rw [hcancel]
  apply sum_congr rfl
  intro j _
  set a : ℂ := (α j : ℂ) * (χ : ℂ)
  set b : ℂ := (η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ)
  have ha1 : 1 - a * z ≠ 0 := (hz j).1
  have hb1 : 1 - b * z ≠ 0 := (hz j).2
  have hder_j : eval z (derivative (f j)) = -a * (1 - b * z) + (1 - a * z) * (-b) := by
    simp only [f, derivative_mul, derivative_sub, derivative_one, derivative_C,
      zero_mul, zero_add, derivative_X, mul_one, zero_sub, eval_add, eval_mul, eval_neg,
      eval_sub, eval_one, eval_C, eval_X, a, b]
  have hev_j : eval z (f j) = (1 - a * z) * (1 - b * z) := by
    simp [f, a, b]
  rw [hder_j, hev_j, mul_inv_rev]
  calc
    -z * ((-a * (1 - b * z) + (1 - a * z) * (-b)) * ((1 - b * z)⁻¹ * (1 - a * z)⁻¹))
      = a * z * ((1 - b * z) * (1 - b * z)⁻¹) * (1 - a * z)⁻¹ +
          b * z * ((1 - a * z) * (1 - a * z)⁻¹) * (1 - b * z)⁻¹ := by ring
    _ = a * z * (1 - a * z)⁻¹ + b * z * (1 - b * z)⁻¹ := by
          rw [mul_inv_cancel₀ hb1, mul_inv_cancel₀ ha1, mul_one, mul_one]

/-- Exact `HasSum` evaluation of the local logarithmic-derivative series `hermLogDerivTerm`
in the Ramanujan half-plane `0 < s.re`. -/
theorem hermLogDerivTerm_hasSum (m q : ℕ) (hq : 2 ≤ q) (α : Fin m → ℂˣ)
    (hα : ∀ j, ‖(α j : ℂ)‖ = 1) (χ : ℂˣ) (hχ : ‖(χ : ℂ)‖ = 1)
    (η : ℂˣ) (hη : η = 1 ∨ η = -1) (s : ℂ) (hs : 0 < s.re) :
    HasSum (hermLogDerivTerm m q α χ η s)
      (∑ j : Fin m, ((α j : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-s) *
          (1 - (α j : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-s))⁻¹ +
        (η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-s) *
          (1 - (η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-s))⁻¹)) := by
  obtain ⟨hq_eq, hq_lt⟩ := norm_q_neg_cpow_eq_and_lt_one q hq s hs
  have hη_norm : ‖(η : ℂ)‖ = 1 := unit_eta_norm_eq_one η hη
  have hfun : hermLogDerivTerm m q α χ η s = fun n ↦ ∑ j : Fin m,
      ((((α j : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-s)) * ((α j : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-s)) ^ n) +
        (((η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-s)) *
          ((η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-s)) ^ n)) := by
    ext n
    unfold hermLogDerivTerm hermEulerTraceCoeff
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    rw [add_mul, ← mul_pow, ← mul_pow, pow_succ', pow_succ']
  rw [hfun]
  apply hasSum_sum
  intro j _
  have hn1 : ‖(α j : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, norm_mul, hα j, hχ, hq_eq, one_mul, one_mul]
    exact hq_lt
  have hn2 : ‖(η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, norm_mul, norm_mul, hη_norm, unit_inv_norm_eq_one (α j) (hα j), hχ, hq_eq]
    simpa using hq_lt
  exact ((hasSum_geometric_of_norm_lt_one hn1).mul_left _).add
    ((hasSum_geometric_of_norm_lt_one hn2).mul_left _)

/-- Exact `HasSum` identification of `hermLogDerivTerm` with the logarithmic derivative
`-q ^ (-s) * P_m'(q ^ (-s)) * L_v(s)` of `hermEulerPoly` in `0 < s.re`. -/
theorem hermLogDerivTerm_hasSum_logDeriv (m q : ℕ) (hq : 2 ≤ q) (α : Fin m → ℂˣ)
    (hα : ∀ j, ‖(α j : ℂ)‖ = 1) (χ : ℂˣ) (hχ : ‖(χ : ℂ)‖ = 1)
    (η : ℂˣ) (hη : η = 1 ∨ η = -1) (s : ℂ) (hs : 0 < s.re) :
    HasSum (hermLogDerivTerm m q α χ η s)
      (-((q : ℂ) ^ (-s)) * eval ((q : ℂ) ^ (-s)) (derivative (hermEulerPoly m α χ η)) *
        hermLocalEuler m q α χ η s) := by
  obtain ⟨hq_eq, hq_lt⟩ := norm_q_neg_cpow_eq_and_lt_one q hq s hs
  have hη_norm : ‖(η : ℂ)‖ = 1 := unit_eta_norm_eq_one η hη
  have hlin_ne : ∀ j : Fin m,
      1 - (α j : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-s) ≠ 0 ∧
        1 - (η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-s) ≠ 0 := by
    intro j
    have hn1 : ‖(α j : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, norm_mul, hα j, hχ, hq_eq, one_mul, one_mul]
      exact hq_lt
    have hn2 : ‖(η : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, norm_mul, norm_mul, hη_norm, unit_inv_norm_eq_one (α j) (hα j), hχ, hq_eq]
      simpa using hq_lt
    refine ⟨sub_ne_zero.mpr (fun h ↦ ?_), sub_ne_zero.mpr (fun h ↦ ?_)⟩
    · have h1 := congrArg norm h
      rw [norm_one] at h1
      linarith
    · have h2 := congrArg norm h
      rw [norm_one] at h2
      linarith
  have hld := hermEulerPoly_logDeriv_eq m α χ η ((q : ℂ) ^ (-s)) hlin_ne
  unfold hermLocalEuler
  rw [hld]
  exact hermLogDerivTerm_hasSum m q hq α hα χ hχ η hη s hs

/-- Quantitative geometric shell bound and absolute `Summable` convergence of `hermLogDerivTerm`. -/
theorem hermLogDerivTerm_norm_summable (m q : ℕ) (hq : 2 ≤ q) (α : Fin m → ℂˣ)
    (hα : ∀ j, ‖(α j : ℂ)‖ = 1) (χ : ℂˣ) (hχ : ‖(χ : ℂ)‖ = 1)
    (η : ℂˣ) (hη : η = 1 ∨ η = -1) (s : ℂ) (hs : 0 < s.re) :
    (∀ n : ℕ, ‖hermLogDerivTerm m q α χ η s n‖ ≤
        2 * (m : ℝ) * ((q : ℝ) ^ (-s.re)) ^ (n + 1)) ∧
      Summable (fun n ↦ ‖hermLogDerivTerm m q α χ η s n‖) ∧
      Summable (hermLogDerivTerm m q α χ η s) := by
  obtain ⟨hq_eq, hq_lt⟩ := norm_q_neg_cpow_eq_and_lt_one q hq s hs
  have hr_nonneg : 0 ≤ (q : ℝ) ^ (-s.re) := by
    rw [← hq_eq]
    exact norm_nonneg _
  have hbd : ∀ n : ℕ, ‖hermLogDerivTerm m q α χ η s n‖ ≤
      2 * (m : ℝ) * ((q : ℝ) ^ (-s.re)) ^ (n + 1) := by
    intro n
    unfold hermLogDerivTerm
    rw [norm_mul, norm_pow, hq_eq]
    exact mul_le_mul_of_nonneg_right (hermEulerTraceCoeff_norm_le m α hα χ hχ η hη n)
      (pow_nonneg hr_nonneg (n + 1))
  have hgeom : Summable (fun n : ℕ ↦ 2 * (m : ℝ) * ((q : ℝ) ^ (-s.re)) ^ (n + 1)) := by
    have hshift : (fun n : ℕ ↦ 2 * (m : ℝ) * ((q : ℝ) ^ (-s.re)) ^ (n + 1)) =
        fun n : ℕ ↦ (2 * (m : ℝ) * (q : ℝ) ^ (-s.re)) * ((q : ℝ) ^ (-s.re)) ^ n := by
      ext n
      rw [pow_succ']
      ring
    rw [hshift]
    exact (summable_geometric_of_lt_one hr_nonneg hq_lt).mul_left _
  exact ⟨hbd, Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hgeom,
    (hermLogDerivTerm_hasSum m q hq α hα χ hχ η hη s hs).summable⟩

/-! ### 2. Half-Integer Candidate-Pole Clearing Polynomials and Simple-Pole Extensions -/

/-- Upper half-integer point $s_k^+ = \frac{m + 1 - k}{2}$ ($k \in \mathrm{Fin}\, m$)
associated with rank-$m$ Siegel–Weil pole envelopes. -/
noncomputable def yamanaUpperPole (m : ℕ) (k : Fin m) : ℂ := ((m : ℂ) + 1 - (k.val : ℂ)) / 2

/-- Definitional formula for `yamanaUpperPole`. -/
theorem yamanaUpperPole_def (m : ℕ) (k : Fin m) :
    yamanaUpperPole m k = ((m : ℂ) + 1 - (k.val : ℂ)) / 2 := by
  unfold yamanaUpperPole
  rfl

/-- Reflected lower half-integer point $s_k^- = \frac{k + 1 - m}{2}$
($k \in \mathrm{Fin}\, m$) under $s \mapsto 1 - s$. -/
noncomputable def yamanaLowerPole (m : ℕ) (k : Fin m) : ℂ := ((k.val : ℂ) + 1 - (m : ℂ)) / 2

/-- Definitional formula for `yamanaLowerPole`. -/
theorem yamanaLowerPole_def (m : ℕ) (k : Fin m) :
    yamanaLowerPole m k = ((k.val : ℂ) + 1 - (m : ℂ)) / 2 := by
  unfold yamanaLowerPole
  rfl

/-- Reflection symmetry $1 - s_k^+ = s_k^-$ and half-plane separation $\mathrm{Re}(s_k^+) \ge 1$,
$\mathrm{Re}(s_k^-) \le 0$ for all $k \in \mathrm{Fin}\, m$. -/
theorem yamanaPole_reflection_and_bounds (m : ℕ) (k : Fin m) :
    1 - yamanaUpperPole m k = yamanaLowerPole m k ∧
      1 - yamanaLowerPole m k = yamanaUpperPole m k ∧
      1 ≤ (yamanaUpperPole m k).re ∧ (yamanaLowerPole m k).re ≤ 0 := by
  have hk_le : (k.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.isLt
  have h1 : 1 - yamanaUpperPole m k = yamanaLowerPole m k := by
    unfold yamanaUpperPole yamanaLowerPole
    ring
  have h2 : 1 - yamanaLowerPole m k = yamanaUpperPole m k := by
    unfold yamanaUpperPole yamanaLowerPole
    ring
  have hre_up : (yamanaUpperPole m k).re = ((m : ℝ) + 1 - (k.val : ℝ)) / 2 := by
    unfold yamanaUpperPole
    simp
  have hre_low : (yamanaLowerPole m k).re = ((k.val : ℝ) + 1 - (m : ℝ)) / 2 := by
    unfold yamanaLowerPole
    simp
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [hre_up]
    linarith
  · rw [hre_low]
    linarith

/-- Degree-$2m$ monic half-integer candidate-pole clearing polynomial
$C_m(X) = \prod_{k \in \mathrm{Fin}\, m} (X - s_k^+)(X - s_k^-) \in \mathbb{C}[X]$. -/
noncomputable def yamanaClearPoly (m : ℕ) : Polynomial ℂ :=
  ∏ k : Fin m, (X - C (yamanaUpperPole m k)) * (X - C (yamanaLowerPole m k))

/-- Definitional formula for `yamanaClearPoly`. -/
theorem yamanaClearPoly_def (m : ℕ) :
    yamanaClearPoly m =
      ∏ k : Fin m, (X - C (yamanaUpperPole m k)) * (X - C (yamanaLowerPole m k)) := by
  unfold yamanaClearPoly
  rfl

/-- Rank-zero specialization `yamanaClearPoly 0 = 1`. -/
@[scoped simp] theorem yamanaClearPoly_zero : yamanaClearPoly 0 = 1 := by
  simp [yamanaClearPoly]

/-- `yamanaClearPoly m` is monic of exact `natDegree = 2 * m` and `degree = 2 * m`. -/
theorem yamanaClearPoly_monic_and_natDegree (m : ℕ) :
    Monic (yamanaClearPoly m) ∧ natDegree (yamanaClearPoly m) = 2 * m ∧
      degree (yamanaClearPoly m) = (2 * m : WithBot ℕ) := by
  unfold yamanaClearPoly
  have hmon_fac : ∀ k ∈ (univ : Finset (Fin m)),
      Monic ((X - C (yamanaUpperPole m k)) * (X - C (yamanaLowerPole m k))) :=
    fun _ _ ↦ (monic_X_sub_C _).mul (monic_X_sub_C _)
  have hmon := monic_prod_of_monic _ _ hmon_fac
  have hnd : natDegree (∏ k : Fin m,
      (X - C (yamanaUpperPole m k)) * (X - C (yamanaLowerPole m k))) = 2 * m := by
    rw [natDegree_prod_of_monic _ _ hmon_fac]
    have hdeg2 : ∀ k ∈ (univ : Finset (Fin m)),
        natDegree ((X - C (yamanaUpperPole m k)) * (X - C (yamanaLowerPole m k))) = 2 := by
      intro _ _
      rw [(monic_X_sub_C _).natDegree_mul (monic_X_sub_C _), natDegree_X_sub_C, natDegree_X_sub_C]
    rw [sum_congr rfl hdeg2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  refine ⟨hmon, hnd, ?_⟩
  rw [degree_eq_natDegree hmon.ne_zero, hnd]
  simp

/-- Exact reflection symmetry $C_m(1 - X) = C_m(X)$ and
$\mathrm{eval}_{1 - s}(C_m) = \mathrm{eval}_s(C_m)$. -/
theorem yamanaClearPoly_functional_symm (m : ℕ) (s : ℂ) :
    (yamanaClearPoly m).comp (1 - X) = yamanaClearPoly m ∧
      eval (1 - s) (yamanaClearPoly m) = eval s (yamanaClearPoly m) := by
  have hcomp : (yamanaClearPoly m).comp (1 - X) = yamanaClearPoly m := by
    unfold yamanaClearPoly
    rw [Polynomial.prod_comp]
    apply prod_congr rfl
    intro k _
    obtain ⟨h1, h2, _, _⟩ := yamanaPole_reflection_and_bounds m k
    rw [mul_comp, sub_comp, X_comp, C_comp, sub_comp, X_comp, C_comp]
    have ha : (1 : Polynomial ℂ) - X - C (yamanaUpperPole m k) =
        -(X - C (yamanaLowerPole m k)) := by
      rw [← h1, map_sub, map_one]
      ring
    have hb : (1 : Polynomial ℂ) - X - C (yamanaLowerPole m k) =
        -(X - C (yamanaUpperPole m k)) := by
      rw [← h2, map_sub, map_one]
      ring
    rw [ha, hb]
    ring
  exact ⟨hcomp, by simpa [eval_comp] using congrArg (eval s) hcomp⟩

/-- Nonvanishing of `yamanaClearPoly m` throughout the open critical strip `0 < s.re < 1`
and along the unitary critical line `s.re = 1 / 2`. -/
theorem yamanaClearPoly_critical_strip_ne_zero (m : ℕ) (s : ℂ) :
    (0 < s.re → s.re < 1 → eval s (yamanaClearPoly m) ≠ 0) ∧
      (s.re = 1 / 2 → eval s (yamanaClearPoly m) ≠ 0) := by
  have hstrip : 0 < s.re → s.re < 1 → eval s (yamanaClearPoly m) ≠ 0 := by
    intro hs0 hs1
    unfold yamanaClearPoly
    rw [eval_prod, prod_ne_zero_iff]
    intro k _
    obtain ⟨_, _, hup, hlow⟩ := yamanaPole_reflection_and_bounds m k
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    apply mul_ne_zero
    · intro hzero
      have hre_eq := congrArg Complex.re (sub_eq_zero.mp hzero)
      linarith
    · intro hzero
      have hre_eq := congrArg Complex.re (sub_eq_zero.mp hzero)
      linarith
  exact ⟨hstrip, fun hline ↦ hstrip (by linarith) (by linarith)⟩

/-- Polynomial-cleared function $H_m(s; L) = C_m(s)\,L(s)$. -/
noncomputable def yamanaClearedCompletedL (m : ℕ) (Lcomp : ℂ → ℂ) (s : ℂ) : ℂ :=
  eval s (yamanaClearPoly m) * Lcomp s

/-- Definitional formula for `yamanaClearedCompletedL`. -/
theorem yamanaClearedCompletedL_def (m : ℕ) (Lcomp : ℂ → ℂ) (s : ℂ) :
    yamanaClearedCompletedL m Lcomp s = eval s (yamanaClearPoly m) * Lcomp s := by
  unfold yamanaClearedCompletedL
  rfl

/-- Clearing by `yamanaClearPoly m` preserves any reflection functional equation
`Lcomp s = ε s * LcompDual (1 - s)`. -/
theorem yamanaClearedCompletedL_fe (m : ℕ) (Lcomp LcompDual ε : ℂ → ℂ) (s : ℂ)
    (hfe : Lcomp s = ε s * LcompDual (1 - s)) :
    yamanaClearedCompletedL m Lcomp s = ε s * yamanaClearedCompletedL m LcompDual (1 - s) := by
  unfold yamanaClearedCompletedL
  rw [hfe, ← (yamanaClearPoly_functional_symm m s).2]
  ring

/-- Model meromorphic expansion with entire background `Ehol` and simple-pole principal parts
at the candidate half-integer points `yamanaUpperPole` and `yamanaLowerPole`. -/
noncomputable def yamanaPrincipalExpansion (m : ℕ) (Ehol : ℂ → ℂ)
    (resPos resNeg : Fin m → ℂ) (s : ℂ) : ℂ :=
  Ehol s + ∑ k : Fin m,
    (resPos k * (s - yamanaUpperPole m k)⁻¹ + resNeg k * (s - yamanaLowerPole m k)⁻¹)

/-- Definitional formula for `yamanaPrincipalExpansion`. -/
theorem yamanaPrincipalExpansion_def (m : ℕ) (Ehol : ℂ → ℂ) (resPos resNeg : Fin m → ℂ)
    (s : ℂ) :
    yamanaPrincipalExpansion m Ehol resPos resNeg s =
      Ehol s + ∑ k : Fin m,
        (resPos k * (s - yamanaUpperPole m k)⁻¹ +
          resNeg k * (s - yamanaLowerPole m k)⁻¹) := by
  unfold yamanaPrincipalExpansion
  rfl

/-- Multiplying `yamanaPrincipalExpansion m Ehol resPos resNeg` by `yamanaClearPoly m` extends
across all candidate poles to an entire (`Differentiable ℂ`) function `H : ℂ → ℂ`. -/
theorem yamanaCleared_principal_entire (m : ℕ) (Ehol : ℂ → ℂ) (hE : Differentiable ℂ Ehol)
    (resPos resNeg : Fin m → ℂ) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
      ∀ s : ℂ, (∀ k : Fin m, s ≠ yamanaUpperPole m k ∧ s ≠ yamanaLowerPole m k) →
        yamanaClearedCompletedL m (yamanaPrincipalExpansion m Ehol resPos resNeg) s = H s := by
  classical
  set P_rest : Fin m → Polynomial ℂ := fun k ↦ ∏ j ∈ (univ : Finset (Fin m)).erase k,
    (X - C (yamanaUpperPole m j)) * (X - C (yamanaLowerPole m j))
  set clearPolySum : Polynomial ℂ := ∑ k : Fin m,
    (C (resPos k) * (X - C (yamanaLowerPole m k)) * P_rest k +
      C (resNeg k) * (X - C (yamanaUpperPole m k)) * P_rest k)
  set H : ℂ → ℂ := fun s ↦ eval s (yamanaClearPoly m) * Ehol s + eval s clearPolySum
  refine ⟨H, ((yamanaClearPoly m).differentiable.mul hE).add clearPolySum.differentiable, ?_⟩
  intro s hregular
  unfold yamanaClearedCompletedL yamanaPrincipalExpansion H
  rw [mul_add, mul_sum]
  congr 1
  have hev_sum : eval s clearPolySum = ∑ k : Fin m,
      eval s (C (resPos k) * (X - C (yamanaLowerPole m k)) * P_rest k +
        C (resNeg k) * (X - C (yamanaUpperPole m k)) * P_rest k) := by
    change (evalRingHom s) clearPolySum = _
    rw [map_sum]
    rfl
  rw [hev_sum]
  apply sum_congr rfl
  intro k _
  have hsplit : yamanaClearPoly m =
      (X - C (yamanaUpperPole m k)) * (X - C (yamanaLowerPole m k)) * P_rest k := by
    unfold yamanaClearPoly P_rest
    rw [← mul_prod_erase univ _ (mem_univ k)]
  have heval_split : eval s (yamanaClearPoly m) =
      (s - yamanaUpperPole m k) * (s - yamanaLowerPole m k) * eval s (P_rest k) := by
    rw [hsplit]
    simp
  have hsub_up : s - yamanaUpperPole m k ≠ 0 := sub_ne_zero.mpr (hregular k).1
  have hsub_low : s - yamanaLowerPole m k ≠ 0 := sub_ne_zero.mpr (hregular k).2
  rw [heval_split]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
  field_simp [hsub_up, hsub_low]

/-- Reduction of `yamanaPrincipalExpansion` to `Ehol` (hence entire) when all principal-part
residues vanish. -/
theorem yamanaPrincipalExpansion_zero_res_entire (m : ℕ) (Ehol : ℂ → ℂ)
    (hE : Differentiable ℂ Ehol) (resPos resNeg : Fin m → ℂ)
    (hpos : ∀ k : Fin m, resPos k = 0) (hneg : ∀ k : Fin m, resNeg k = 0) :
    yamanaPrincipalExpansion m Ehol resPos resNeg = Ehol ∧
      Differentiable ℂ (yamanaPrincipalExpansion m Ehol resPos resNeg) := by
  have heq : yamanaPrincipalExpansion m Ehol resPos resNeg = Ehol := by
    ext s
    unfold yamanaPrincipalExpansion
    have hsum : (∑ k : Fin m, (resPos k * (s - yamanaUpperPole m k)⁻¹ +
        resNeg k * (s - yamanaLowerPole m k)⁻¹)) = 0 := by
      apply sum_eq_zero
      intro k _
      rw [hpos k, hneg k, zero_mul, zero_mul, add_zero]
    rw [hsum, add_zero]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact hE

/-! ### 3. Root-Number Monomials and Central Symmetry Parity -/

/-- Central sign dichotomy $\varepsilon(1/2) \in \{1, -1\}$ and forced central vanishing
$L(1/2) = 0$ when $\varepsilon(1/2) = -1$ over any characteristic-zero field. -/
theorem selfDual_central_sign_and_vanishing {K : Type*} [Field K] [CharZero K]
    (Lval ε : K → K) (hinv : ∀ w : K, ε (1 - w) * ε w = 1)
    (hfe : ∀ w : K, Lval w = ε w * Lval (1 - w)) :
    (ε (1 / 2) = 1 ∨ ε (1 / 2) = -1) ∧ (ε (1 / 2) = -1 → Lval (1 / 2) = 0) := by
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  have hhalf : (1 : K) - 1 / 2 = 1 / 2 := by
    field_simp [htwo]
    ring
  have hsq : ε (1 / 2) * ε (1 / 2) = 1 := by
    have h0 := hinv (1 / 2)
    rwa [hhalf] at h0
  refine ⟨mul_self_eq_one_iff.mp hsq, fun hneg ↦ ?_⟩
  have hcenter := hfe (1 / 2)
  rw [hhalf, hneg] at hcenter
  have hsum : (2 : K) * Lval (1 / 2) = 0 := by
    calc
      (2 : K) * Lval (1 / 2) = Lval (1 / 2) + Lval (1 / 2) := by ring
      _ = -1 * Lval (1 / 2) + Lval (1 / 2) := by nth_rw 1 [hcenter]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hsum).resolve_left htwo

/-- Root-number monomial $\varepsilon_{\mathrm{mon}}(s; W, N) = W \cdot N^{1/2 - s}$
with unit factor $W \in \mathbb{C}^\times$ and real scale $N \in \mathbb{R}$. -/
noncomputable def globalRootMonomial (Wroot : ℂˣ) (Ncond : ℝ) (s : ℂ) : ℂ :=
  (Wroot : ℂ) * (Ncond : ℂ) ^ ((1 / 2 : ℂ) - s)

/-- Definitional formula for `globalRootMonomial`. -/
theorem globalRootMonomial_def (Wroot : ℂˣ) (Ncond : ℝ) (s : ℂ) :
    globalRootMonomial Wroot Ncond s = (Wroot : ℂ) * (Ncond : ℂ) ^ ((1 / 2 : ℂ) - s) := by
  unfold globalRootMonomial
  rfl

/-- Central evaluation `globalRootMonomial Wroot Ncond (1 / 2) = (Wroot : ℂ)`. -/
@[scoped simp] theorem globalRootMonomial_at_half (Wroot : ℂˣ) (Ncond : ℝ) :
    globalRootMonomial Wroot Ncond (1 / 2) = (Wroot : ℂ) := by
  unfold globalRootMonomial
  rw [sub_self, Complex.cpow_zero, mul_one]

/-- Multiplicativity of `globalRootMonomial` under unit and positive real-scale products. -/
theorem globalRootMonomial_mul_conductor (W₁ W₂ : ℂˣ) (N₁ N₂ : ℝ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (s : ℂ) :
    globalRootMonomial (W₁ * W₂) (N₁ * N₂) s =
      globalRootMonomial W₁ N₁ s * globalRootMonomial W₂ N₂ s := by
  unfold globalRootMonomial
  rw [Units.val_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hN₁.le hN₂.le ((1 / 2 : ℂ) - s)]
  ring

/-- Contragredient monomial product `globalRootMonomial Wdual Ncond (1 - s) *
globalRootMonomial Wprimal Ncond s = Wdual * Wprimal`, forcing `Wdual * Wprimal = 1` when the
product equals `1`. -/
theorem globalRootMonomial_dual_compatibility (Wprimal Wdual : ℂˣ) (Ncond : ℝ)
    (hN : 0 < Ncond) (s : ℂ) :
    globalRootMonomial Wdual Ncond (1 - s) * globalRootMonomial Wprimal Ncond s =
        ((Wdual * Wprimal : ℂˣ) : ℂ) ∧
      (globalRootMonomial Wdual Ncond (1 - s) * globalRootMonomial Wprimal Ncond s = 1 →
        Wdual * Wprimal = 1) := by
  have hN_ne : (Ncond : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have hexp_sum : ((1 / 2 : ℂ) - (1 - s)) + ((1 / 2 : ℂ) - s) = 0 := by ring
  have hprod_cpow : (Ncond : ℂ) ^ ((1 / 2 : ℂ) - (1 - s)) *
      (Ncond : ℂ) ^ ((1 / 2 : ℂ) - s) = 1 := by
    rw [← Complex.cpow_add _ _ hN_ne, hexp_sum, Complex.cpow_zero]
  have hval : globalRootMonomial Wdual Ncond (1 - s) * globalRootMonomial Wprimal Ncond s =
      ((Wdual * Wprimal : ℂˣ) : ℂ) := by
    unfold globalRootMonomial
    rw [Units.val_mul]
    calc
      (Wdual : ℂ) * (Ncond : ℂ) ^ ((1 / 2 : ℂ) - (1 - s)) *
          ((Wprimal : ℂ) * (Ncond : ℂ) ^ ((1 / 2 : ℂ) - s))
        = ((Wdual : ℂ) * (Wprimal : ℂ)) *
            ((Ncond : ℂ) ^ ((1 / 2 : ℂ) - (1 - s)) * (Ncond : ℂ) ^ ((1 / 2 : ℂ) - s)) := by ring
      _ = (Wdual : ℂ) * (Wprimal : ℂ) := by rw [hprod_cpow, mul_one]
  refine ⟨hval, fun hone ↦ ?_⟩
  rw [hval] at hone
  exact Units.ext hone

/-- Unitarity `‖globalRootMonomial Wroot Ncond s‖ = 1` on the critical line `s.re = 1 / 2`
whenever `‖(Wroot : ℂ)‖ = 1` and `0 < Ncond`. -/
theorem globalRootMonomial_critical_unit_norm (Wroot : ℂˣ) (hW : ‖(Wroot : ℂ)‖ = 1)
    (Ncond : ℝ) (hN : 0 < Ncond) (s : ℂ) (hs : s.re = 1 / 2) :
    ‖globalRootMonomial Wroot Ncond s‖ = 1 := by
  unfold globalRootMonomial
  rw [norm_mul, hW, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hN]
  have hre : ((1 / 2 : ℂ) - s).re = 0 := by simp [hs]
  rw [hre, Real.rpow_zero]

/-- Every even-symmetric polynomial `Q.comp (1 - X) = Q` over a characteristic-zero field has
vanishing derivative at `1 / 2`. -/
theorem poly_even_symm_deriv_half_zero {K : Type*} [Field K] [CharZero K]
    (Q : Polynomial K) (hQ : Q.comp (1 - X) = Q) :
    eval (1 / 2 : K) (derivative Q) = 0 := by
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  have hhalf : (1 : K) - 1 / 2 = 1 / 2 := by
    field_simp [htwo]
    ring
  have hderiv := congrArg derivative hQ
  rw [derivative_comp] at hderiv
  have hd1 : derivative (1 - X : Polynomial K) = -1 := by simp
  rw [hd1, neg_one_mul] at hderiv
  have hev := congrArg (eval (1 / 2 : K)) hderiv
  simp only [eval_neg, eval_comp, eval_sub, eval_one, eval_X] at hev
  rw [hhalf] at hev
  have hsum : (2 : K) * eval (1 / 2 : K) (derivative Q) = 0 := by linear_combination -hev
  exact (mul_eq_zero.mp hsum).resolve_left htwo

/-- **Central Order-of-Vanishing Parity**: over a characteristic-zero field `K`, if
`P.comp (1 - X) = -P`, then `P(1 / 2) = 0`, and if also `P'(1 / 2) = 0`, then
`(X - C (1 / 2)) ^ 3 ∣ P`. -/
theorem poly_odd_symm_central_order_parity {K : Type*} [Field K] [CharZero K]
    (P : Polynomial K) (hP : P.comp (1 - X) = -P) :
    eval (1 / 2 : K) P = 0 ∧
      (eval (1 / 2 : K) (derivative P) = 0 → (X - C (1 / 2 : K)) ^ 3 ∣ P) := by
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  have hhalf : (1 : K) - 1 / 2 = 1 / 2 := by
    field_simp [htwo]
    ring
  have hP0 : eval (1 / 2 : K) P = 0 := by
    have hev := congrArg (eval (1 / 2 : K)) hP
    simp only [eval_comp, eval_sub, eval_one, eval_X, eval_neg] at hev
    rw [hhalf] at hev
    have hsum : (2 : K) * eval (1 / 2 : K) P = 0 := by linear_combination hev
    exact (mul_eq_zero.mp hsum).resolve_left htwo
  refine ⟨hP0, fun hderiv0 ↦ ?_⟩
  obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.mpr hP0
  have hlin_ne : (X - C (1 / 2 : K)) ≠ 0 := (monic_X_sub_C (1 / 2 : K)).ne_zero
  have hlin_comp : (X - C (1 / 2 : K)).comp (1 - X) = -(X - C (1 / 2 : K)) := by
    rw [sub_comp, X_comp, C_comp]
    have hc : (1 : Polynomial K) - C (1 / 2 : K) = C (1 / 2 : K) := by
      rw [← map_one C, ← map_sub, hhalf]
    calc
      (1 : Polynomial K) - X - C (1 / 2 : K) = (1 - C (1 / 2 : K)) - X := by ring
      _ = C (1 / 2 : K) - X := by rw [hc]
      _ = -(X - C (1 / 2 : K)) := by ring
  have hQ_even : Q.comp (1 - X) = Q := by
    have hcompP : P.comp (1 - X) = -(X - C (1 / 2 : K)) * Q.comp (1 - X) := by
      rw [hPQ, mul_comp, hlin_comp]
    have hnegP : -P = -(X - C (1 / 2 : K)) * Q := by
      rw [hPQ]
      ring
    rw [hcompP, hnegP] at hP
    exact mul_left_cancel₀ (neg_ne_zero.mpr hlin_ne) hP
  have hQ0 : eval (1 / 2 : K) Q = 0 := by
    rw [hPQ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
      at hderiv0
    simpa using hderiv0
  obtain ⟨R, hQR⟩ := dvd_iff_isRoot.mpr hQ0
  have hR_odd : R.comp (1 - X) = -R := by
    have hcompQ : Q.comp (1 - X) = -(X - C (1 / 2 : K)) * R.comp (1 - X) := by
      rw [hQR, mul_comp, hlin_comp]
    rw [hcompQ, hQR] at hQ_even
    apply mul_left_cancel₀ hlin_ne
    linear_combination -hQ_even
  have hR0 : eval (1 / 2 : K) R = 0 := by
    have hev := congrArg (eval (1 / 2 : K)) hR_odd
    simp only [eval_comp, eval_sub, eval_one, eval_X, eval_neg] at hev
    rw [hhalf] at hev
    have hsum : (2 : K) * eval (1 / 2 : K) R = 0 := by linear_combination hev
    exact (mul_eq_zero.mp hsum).resolve_left htwo
  obtain ⟨S_poly, hRS⟩ := dvd_iff_isRoot.mpr hR0
  refine ⟨S_poly, ?_⟩
  rw [hPQ, hQR, hRS]
  ring

/-! ### 4. Non-Vacuity and Boundary Sanity Checks -/

example : hermLocalEuler 1 3 (fun _ ↦ 1) 1 (-1) 1 = 9 / 8 := by
  unfold hermLocalEuler hermEulerPoly
  rw [Fin.prod_univ_one]
  simp only [Units.val_one, Units.val_neg, inv_one, eval_mul, eval_sub, eval_one, eval_C, eval_X,
    Complex.cpow_neg_one]
  norm_num

example : hermLocalEuler 1 3 (fun _ ↦ 1) 1 (-1) 1 ≠ 0 :=
  (hermLocalEuler_ramanujan_ne_zero 1 le_rfl 3 (by decide) (fun _ ↦ 1)
    (fun _ ↦ by simp) 1 (by simp) (-1) (Or.inr rfl) 1 (by norm_num)).2

example : yamanaClearPoly 1 = (X - 1) * X := by
  unfold yamanaClearPoly yamanaUpperPole yamanaLowerPole
  rw [Fin.prod_univ_one]
  simp only [Fin.val_zero, Nat.cast_one, Nat.cast_zero]
  have h1 : ((1 : ℂ) + 1 - 0) / 2 = 1 := by norm_num
  have h2 : ((0 : ℂ) + 1 - 1) / 2 = 0 := by norm_num
  rw [h1, h2, map_one, map_zero, sub_zero]

example :
    let P : Polynomial ℚ := (2 * X - 1) ^ 3
    P.comp (1 - X) = -P ∧ eval (1 / 2 : ℚ) (derivative P) = 0 ∧
      (X - C (1 / 2 : ℚ)) ^ 3 ∣ P := by
  intro P
  have hcomp : P.comp (1 - X) = -P := by
    simp only [P, pow_comp, sub_comp, mul_comp, ofNat_comp, X_comp, one_comp]
    ring
  have hder : eval (1 / 2 : ℚ) (derivative P) = 0 := by
    simp [P, derivative_pow]
  exact ⟨hcomp, hder, (poly_odd_symm_central_order_parity P hcomp).2 hder⟩

example :
    let P : Polynomial ℚ := 2 * X - 1
    P.comp (1 - X) = -P ∧ eval (1 / 2 : ℚ) P = 0 ∧
      eval (1 / 2 : ℚ) (derivative P) ≠ 0 := by
  intro P
  have hcomp : P.comp (1 - X) = -P := by
    simp only [P, sub_comp, mul_comp, ofNat_comp, X_comp, one_comp]
    ring
  have hder : eval (1 / 2 : ℚ) (derivative P) ≠ 0 := by
    simp [P]
  exact ⟨hcomp, (poly_odd_symm_central_order_parity P hcomp).1, hder⟩

end PaperLib.NumberTheory.Automorphic.DoublingStandardFe

end
