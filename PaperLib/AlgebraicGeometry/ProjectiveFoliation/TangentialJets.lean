module

public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Tactic.Ring

/-!
# Tangential 1-Jets and Polynomial Tangential 2-Jets Along Affine Plane Curves

In Lean with standard axioms, algebraic tangential `1`-jets and polynomial tangential `2`-jets for
pairs of bivariate polynomials `F, G ∈ R[X, Y]` (`MvPolynomial (Fin 2) R` with coordinates
`X = X 0` and `Y = X 1`) over any commutative ring `R`:

1. **Tangential `1`-jets and `2`-jets (`MvPolynomial`)**: polynomial lifts `tangentialOneJetPoly`
   and `tangentialTwoJetPoly`, point evaluations `tangentialOneJet` and `tangentialTwoJet`,
   explicit partial-derivative formulas, skew-symmetry and constant/zero annihilation rules,
   linearity in the second argument, and base-change compatibility along arbitrary ring
   homomorphisms `φ : R →+* S`.
2. **Closed-form formulas for `G = L * C ^ 2` (`MvPolynomial`)**:
   - at zeroes `eval p C = 0`, vanishing of `pderiv i (L * C ^ 2)` and `tangentialOneJet`, together
     with the quadratic factorization
     `tangentialTwoJet F (L * C ^ 2) p = 2 * eval p (pderiv 1 F) * eval p L *
       tangentialOneJet F C p ^ 2`;
   - along slope-`-1` tangent lines (`pderiv 0 L = pderiv 1 L`,
     `pderiv 0 (pderiv 0 L) - 2 * pderiv 1 (pderiv 0 L) + pderiv 1 (pderiv 1 L) = 0`,
     `eval p L = 0`, `eval p (pderiv 0 F) = eval p (pderiv 1 F)`), vanishing of `tangentialOneJet`
     and the closed-form formula for `tangentialTwoJet F (L * C ^ 2) p`, accompanied by partial-
     derivative identities for parallel slope-`-1` line pairs `(X 0 + X 1) * (X 0 + X 1 + C b)`.
3. **Benchmark witnesses over `ℤ` (`MvPolynomial`)**: simple tangency (`tangentialOneJet = 0`,
   `tangentialTwoJet = 2` for `X 1 - X 0 ^ 2` and `tangentialTwoJet = -2` for `X 0 ^ 2 - X 1`)
   versus inflectional contact (`tangentialOneJet = 0`, `tangentialTwoJet = 0` for `X 1 - X 0 ^ 3`)
   with `G = X 1` at the origin `0 : Fin 2 → ℤ`.

## Main declarations

- `MvPolynomial.tangentialOneJetPoly`, `MvPolynomial.tangentialOneJetPoly_def`,
  `MvPolynomial.tangentialOneJet`, `MvPolynomial.tangentialOneJet_def`,
  `MvPolynomial.eval_tangentialOneJetPoly`, `MvPolynomial.tangentialOneJet_self`,
  `MvPolynomial.tangentialOneJet_swap`, `MvPolynomial.tangentialOneJet_C_right`,
  `MvPolynomial.tangentialOneJet_C_left`, `MvPolynomial.tangentialOneJet_zero_right`,
  `MvPolynomial.tangentialOneJet_zero_left`, `MvPolynomial.tangentialOneJet_add_right`,
  `MvPolynomial.tangentialOneJet_sub_right`, `MvPolynomial.tangentialOneJet_neg_right`,
  `MvPolynomial.tangentialOneJet_mul_right`, `MvPolynomial.tangentialOneJetPoly_map`,
  `MvPolynomial.tangentialOneJet_map`.
- `MvPolynomial.tangentialTwoJetPoly`, `MvPolynomial.tangentialTwoJetPoly_def`,
  `MvPolynomial.tangentialTwoJet`, `MvPolynomial.tangentialTwoJet_def`,
  `MvPolynomial.eval_tangentialTwoJetPoly`, `MvPolynomial.tangentialTwoJet_self`,
  `MvPolynomial.tangentialTwoJet_C_right`, `MvPolynomial.tangentialTwoJet_C_left`,
  `MvPolynomial.tangentialTwoJet_zero_right`, `MvPolynomial.tangentialTwoJet_zero_left`,
  `MvPolynomial.tangentialTwoJet_add_right`, `MvPolynomial.tangentialTwoJet_sub_right`,
  `MvPolynomial.tangentialTwoJet_neg_right`, `MvPolynomial.tangentialTwoJetPoly_map`,
  `MvPolynomial.tangentialTwoJet_map`.
- `MvPolynomial.eval_pderiv_mul_sq_of_eval_eq_zero`,
  `MvPolynomial.tangentialOneJet_mul_sq_of_eval_eq_zero`,
  `MvPolynomial.tangentialTwoJet_mul_sq_of_eval_eq_zero`,
  `MvPolynomial.tangentialOneJet_mul_sq_of_slopeNegOne`,
  `MvPolynomial.tangentialTwoJet_mul_sq_of_slopeNegOne`,
  `MvPolynomial.pderiv_zero_eq_pderiv_one_parallelSlopeNegOne`,
  `MvPolynomial.second_diff_parallelSlopeNegOne_eq_zero`.
- `MvPolynomial.tangentialJets_parabola_origin_int`,
  `MvPolynomial.tangentialJets_neg_parabola_origin_int`,
  `MvPolynomial.tangentialJets_cubic_origin_int`.
-/

@[expose] public section

namespace MvPolynomial

/-! ### Part 1: Tangential 1-Jets and Polynomial Tangential 2-Jets -/

section Jets

variable {R : Type*} [CommRing R]

/-- The polynomial tangential `1`-jet `G_X F_Y - G_Y F_X` of `G` along `{F = 0}` in
`MvPolynomial (Fin 2) R` (with coordinates `X = X 0` and `Y = X 1`). -/
noncomputable def tangentialOneJetPoly (F G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  pderiv 0 G * pderiv 1 F - pderiv 1 G * pderiv 0 F

/-- Explicit partial-derivative formula for `tangentialOneJetPoly F G`. -/
theorem tangentialOneJetPoly_def (F G : MvPolynomial (Fin 2) R) :
    tangentialOneJetPoly F G = pderiv 0 G * pderiv 1 F - pderiv 1 G * pderiv 0 F := by
  rfl

/-- The scalar tangential `1`-jet `(G_X F_Y - G_Y F_X)(p)` of `G` along `{F = 0}` at an affine
point `p : Fin 2 → R`. -/
noncomputable def tangentialOneJet (F G : MvPolynomial (Fin 2) R) (p : Fin 2 → R) : R :=
  eval p (tangentialOneJetPoly F G)

/-- Explicit evaluated partial-derivative formula for `tangentialOneJet F G p`. -/
theorem tangentialOneJet_def (F G : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    tangentialOneJet F G p =
      eval p (pderiv 0 G) * eval p (pderiv 1 F) - eval p (pderiv 1 G) * eval p (pderiv 0 F) := by
  simp [tangentialOneJet, tangentialOneJetPoly]

@[simp, grind =]
theorem eval_tangentialOneJetPoly (F G : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    eval p (tangentialOneJetPoly F G) = tangentialOneJet F G p := by
  rfl

@[simp, grind =]
theorem tangentialOneJet_self (F : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    tangentialOneJet F F p = 0 := by
  rw [tangentialOneJet_def]
  ring

/-- Skew-symmetry of `tangentialOneJet` under swapping `F` and `G`. -/
theorem tangentialOneJet_swap (F G : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    tangentialOneJet F G p = -tangentialOneJet G F p := by
  rw [tangentialOneJet_def, tangentialOneJet_def]
  ring

@[simp, grind =]
theorem tangentialOneJet_C_right (F : MvPolynomial (Fin 2) R) (c : R) (p : Fin 2 → R) :
    tangentialOneJet F (C c) p = 0 := by
  simp [tangentialOneJet_def]

@[simp, grind =]
theorem tangentialOneJet_C_left (c : R) (G : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    tangentialOneJet (C c) G p = 0 := by
  simp [tangentialOneJet_def]

@[simp, grind =]
theorem tangentialOneJet_zero_right (F : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    tangentialOneJet F 0 p = 0 := by
  simp [tangentialOneJet_def]

@[simp, grind =]
theorem tangentialOneJet_zero_left (G : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    tangentialOneJet 0 G p = 0 := by
  simp [tangentialOneJet_def]

/-- Additivity of `tangentialOneJet F · p` in its second polynomial argument. -/
theorem tangentialOneJet_add_right (F G₁ G₂ : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    tangentialOneJet F (G₁ + G₂) p = tangentialOneJet F G₁ p + tangentialOneJet F G₂ p := by
  simp only [tangentialOneJet_def, map_add]
  ring

/-- Subtraction compatibility of `tangentialOneJet F · p` in its second polynomial argument. -/
theorem tangentialOneJet_sub_right (F G₁ G₂ : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    tangentialOneJet F (G₁ - G₂) p = tangentialOneJet F G₁ p - tangentialOneJet F G₂ p := by
  simp only [tangentialOneJet_def, map_sub]
  ring

/-- Negation compatibility of `tangentialOneJet F · p` in its second polynomial argument. -/
theorem tangentialOneJet_neg_right (F G : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    tangentialOneJet F (-G) p = -tangentialOneJet F G p := by
  simp only [tangentialOneJet_def, map_neg]
  ring

/-- Leibniz product rule for `tangentialOneJet F · p` in its second polynomial argument. -/
theorem tangentialOneJet_mul_right (F G₁ G₂ : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    tangentialOneJet F (G₁ * G₂) p =
      eval p G₁ * tangentialOneJet F G₂ p + eval p G₂ * tangentialOneJet F G₁ p := by
  simp only [tangentialOneJet_def, pderiv_mul, map_add, map_mul]
  ring

/-- Base-change compatibility of `tangentialOneJetPoly` along a ring homomorphism `φ : R →+* S`. -/
theorem tangentialOneJetPoly_map {S : Type*} [CommRing S] (φ : R →+* S)
    (F G : MvPolynomial (Fin 2) R) :
    (tangentialOneJetPoly F G).map φ = tangentialOneJetPoly (F.map φ) (G.map φ) := by
  simp [tangentialOneJetPoly_def, pderiv_map]

/-- Base-change compatibility of `tangentialOneJet` along a ring homomorphism `φ : R →+* S`. -/
theorem tangentialOneJet_map {S : Type*} [CommRing S] (φ : R →+* S)
    (F G : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    φ (tangentialOneJet F G p) = tangentialOneJet (F.map φ) (G.map φ) (φ ∘ p) := by
  rw [← eval_tangentialOneJetPoly, map_eval, tangentialOneJetPoly_map, eval_tangentialOneJetPoly]

/-- The polynomial tangential `2`-jet
`F_Y (G_{XX} F_Y^2 - 2 G_{XY} F_X F_Y + G_{YY} F_X^2) -
  G_Y (F_{XX} F_Y^2 - 2 F_{XY} F_X F_Y + F_{YY} F_X^2)`
of `G` along `{F = 0}` in `MvPolynomial (Fin 2) R` (with coordinates `X = X 0` and `Y = X 1`). -/
noncomputable def tangentialTwoJetPoly (F G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  pderiv 1 F *
      (pderiv 0 (pderiv 0 G) * pderiv 1 F ^ 2 -
        2 * pderiv 1 (pderiv 0 G) * pderiv 0 F * pderiv 1 F +
        pderiv 1 (pderiv 1 G) * pderiv 0 F ^ 2) -
    pderiv 1 G *
      (pderiv 0 (pderiv 0 F) * pderiv 1 F ^ 2 -
        2 * pderiv 1 (pderiv 0 F) * pderiv 0 F * pderiv 1 F +
        pderiv 1 (pderiv 1 F) * pderiv 0 F ^ 2)

/-- Explicit partial-derivative formula for `tangentialTwoJetPoly F G`. -/
theorem tangentialTwoJetPoly_def (F G : MvPolynomial (Fin 2) R) :
    tangentialTwoJetPoly F G =
      pderiv 1 F *
          (pderiv 0 (pderiv 0 G) * pderiv 1 F ^ 2 -
            2 * pderiv 1 (pderiv 0 G) * pderiv 0 F * pderiv 1 F +
            pderiv 1 (pderiv 1 G) * pderiv 0 F ^ 2) -
        pderiv 1 G *
          (pderiv 0 (pderiv 0 F) * pderiv 1 F ^ 2 -
            2 * pderiv 1 (pderiv 0 F) * pderiv 0 F * pderiv 1 F +
            pderiv 1 (pderiv 1 F) * pderiv 0 F ^ 2) := by
  rfl

/-- The scalar polynomial tangential `2`-jet of `G` along `{F = 0}` at an affine point
`p : Fin 2 → R`. -/
noncomputable def tangentialTwoJet (F G : MvPolynomial (Fin 2) R) (p : Fin 2 → R) : R :=
  eval p (tangentialTwoJetPoly F G)

/-- Explicit evaluated partial-derivative formula for `tangentialTwoJet F G p`. -/
theorem tangentialTwoJet_def (F G : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    tangentialTwoJet F G p =
      eval p (pderiv 1 F) *
          (eval p (pderiv 0 (pderiv 0 G)) * eval p (pderiv 1 F) ^ 2 -
            2 * eval p (pderiv 1 (pderiv 0 G)) * eval p (pderiv 0 F) * eval p (pderiv 1 F) +
            eval p (pderiv 1 (pderiv 1 G)) * eval p (pderiv 0 F) ^ 2) -
        eval p (pderiv 1 G) *
          (eval p (pderiv 0 (pderiv 0 F)) * eval p (pderiv 1 F) ^ 2 -
            2 * eval p (pderiv 1 (pderiv 0 F)) * eval p (pderiv 0 F) * eval p (pderiv 1 F) +
            eval p (pderiv 1 (pderiv 1 F)) * eval p (pderiv 0 F) ^ 2) := by
  simp [tangentialTwoJet, tangentialTwoJetPoly]

@[simp, grind =]
theorem eval_tangentialTwoJetPoly (F G : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    eval p (tangentialTwoJetPoly F G) = tangentialTwoJet F G p := by
  rfl

@[simp, grind =]
theorem tangentialTwoJet_self (F : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    tangentialTwoJet F F p = 0 := by
  rw [tangentialTwoJet_def]
  ring

@[simp, grind =]
theorem tangentialTwoJet_C_right (F : MvPolynomial (Fin 2) R) (c : R) (p : Fin 2 → R) :
    tangentialTwoJet F (C c) p = 0 := by
  simp [tangentialTwoJet_def]

@[simp, grind =]
theorem tangentialTwoJet_C_left (c : R) (G : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    tangentialTwoJet (C c) G p = 0 := by
  simp [tangentialTwoJet_def]

@[simp, grind =]
theorem tangentialTwoJet_zero_right (F : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    tangentialTwoJet F 0 p = 0 := by
  simp [tangentialTwoJet_def]

@[simp, grind =]
theorem tangentialTwoJet_zero_left (G : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    tangentialTwoJet 0 G p = 0 := by
  simp [tangentialTwoJet_def]

/-- Additivity of `tangentialTwoJet F · p` in its second polynomial argument. -/
theorem tangentialTwoJet_add_right (F G₁ G₂ : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    tangentialTwoJet F (G₁ + G₂) p = tangentialTwoJet F G₁ p + tangentialTwoJet F G₂ p := by
  simp only [tangentialTwoJet_def, map_add]
  ring

/-- Subtraction compatibility of `tangentialTwoJet F · p` in its second polynomial argument. -/
theorem tangentialTwoJet_sub_right (F G₁ G₂ : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    tangentialTwoJet F (G₁ - G₂) p = tangentialTwoJet F G₁ p - tangentialTwoJet F G₂ p := by
  simp only [tangentialTwoJet_def, map_sub]
  ring

/-- Negation compatibility of `tangentialTwoJet F · p` in its second polynomial argument. -/
theorem tangentialTwoJet_neg_right (F G : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    tangentialTwoJet F (-G) p = -tangentialTwoJet F G p := by
  simp only [tangentialTwoJet_def, map_neg]
  ring

/-- Base-change compatibility of `tangentialTwoJetPoly` along a ring homomorphism `φ : R →+* S`. -/
theorem tangentialTwoJetPoly_map {S : Type*} [CommRing S] (φ : R →+* S)
    (F G : MvPolynomial (Fin 2) R) :
    (tangentialTwoJetPoly F G).map φ = tangentialTwoJetPoly (F.map φ) (G.map φ) := by
  simp [tangentialTwoJetPoly_def, pderiv_map]

/-- Base-change compatibility of `tangentialTwoJet` along a ring homomorphism `φ : R →+* S`. -/
theorem tangentialTwoJet_map {S : Type*} [CommRing S] (φ : R →+* S)
    (F G : MvPolynomial (Fin 2) R) (p : Fin 2 → R) :
    φ (tangentialTwoJet F G p) = tangentialTwoJet (F.map φ) (G.map φ) (φ ∘ p) := by
  rw [← eval_tangentialTwoJetPoly, map_eval, tangentialTwoJetPoly_map, eval_tangentialTwoJetPoly]

end Jets

/-! ### Part 2: Closed-Form Tangential 2-Jets for `G = L * C ^ 2` -/

section MulSqFormulas

variable {R : Type*} [CommRing R]

private lemma pderiv_mul_sq_eq (i : Fin 2) (L C : MvPolynomial (Fin 2) R) :
    pderiv i (L * C ^ 2) = pderiv i L * C ^ 2 + L * (pderiv i C * C + C * pderiv i C) := by
  rw [sq, pderiv_mul, pderiv_mul]

private lemma pderiv_pderiv_mul_sq_eq (i j : Fin 2) (L C : MvPolynomial (Fin 2) R) :
    pderiv j (pderiv i (L * C ^ 2)) =
      pderiv j (pderiv i L) * C ^ 2 +
        pderiv i L * (pderiv j C * C + C * pderiv j C) +
        pderiv j L * (pderiv i C * C + C * pderiv i C) +
        L * (pderiv j (pderiv i C) * C + pderiv i C * pderiv j C +
          pderiv j C * pderiv i C + C * pderiv j (pderiv i C)) := by
  rw [pderiv_mul_sq_eq, map_add, pderiv_mul, pderiv_mul, sq, pderiv_mul, map_add, pderiv_mul,
    pderiv_mul]
  ring

private lemma eval_pderiv_pderiv_mul_sq_of_eval_eq_zero (i j : Fin 2)
    {L C : MvPolynomial (Fin 2) R} {p : Fin 2 → R} (hC : eval p C = 0) :
    eval p (pderiv j (pderiv i (L * C ^ 2))) =
      2 * eval p L * eval p (pderiv i C) * eval p (pderiv j C) := by
  rw [pderiv_pderiv_mul_sq_eq]
  simp only [map_add, map_mul, map_pow, hC]
  ring

private lemma eval_pderiv_mul_sq_of_eval_left_eq_zero (i : Fin 2) {L : MvPolynomial (Fin 2) R}
    (C : MvPolynomial (Fin 2) R) {p : Fin 2 → R} (hLp : eval p L = 0) :
    eval p (pderiv i (L * C ^ 2)) = eval p (pderiv i L) * eval p C ^ 2 := by
  rw [pderiv_mul_sq_eq]
  simp [hLp]

private lemma eval_pderiv_pderiv_mul_sq_of_eval_left_eq_zero (i j : Fin 2)
    {L : MvPolynomial (Fin 2) R} (C : MvPolynomial (Fin 2) R) {p : Fin 2 → R}
    (hLp : eval p L = 0) :
    eval p (pderiv j (pderiv i (L * C ^ 2))) =
      eval p (pderiv j (pderiv i L)) * eval p C ^ 2 +
        2 * eval p C *
          (eval p (pderiv i L) * eval p (pderiv j C) +
            eval p (pderiv j L) * eval p (pderiv i C)) := by
  rw [pderiv_pderiv_mul_sq_eq]
  simp only [map_add, map_mul, map_pow, hLp]
  ring

/-- At any zero `eval p C = 0`, both first partial derivatives of `L * C ^ 2` vanish at `p`. -/
theorem eval_pderiv_mul_sq_of_eval_eq_zero (i : Fin 2) {L C : MvPolynomial (Fin 2) R}
    {p : Fin 2 → R} (hC : eval p C = 0) :
    eval p (pderiv i (L * C ^ 2)) = 0 := by
  rw [pderiv_mul_sq_eq]
  simp [hC]

/-- At any zero `eval p C = 0`, the tangential `1`-jet of `L * C ^ 2` along `{F = 0}` vanishes
at `p`. -/
theorem tangentialOneJet_mul_sq_of_eval_eq_zero (F : MvPolynomial (Fin 2) R)
    {L C : MvPolynomial (Fin 2) R} {p : Fin 2 → R} (hC : eval p C = 0) :
    tangentialOneJet F (L * C ^ 2) p = 0 := by
  rw [tangentialOneJet_def, eval_pderiv_mul_sq_of_eval_eq_zero 0 hC,
    eval_pderiv_mul_sq_of_eval_eq_zero 1 hC]
  ring

/-- Closed-form polynomial tangential `2`-jet of `L * C ^ 2` along `{F = 0}` at a zero
`eval p C = 0`:
`J_2(F, L C^2)(p) = 2 F_Y(p) L(p) J_1(F, C)(p)^2`. -/
theorem tangentialTwoJet_mul_sq_of_eval_eq_zero (F : MvPolynomial (Fin 2) R)
    {L C : MvPolynomial (Fin 2) R} {p : Fin 2 → R} (hC : eval p C = 0) :
    tangentialTwoJet F (L * C ^ 2) p =
      2 * eval p (pderiv 1 F) * eval p L * tangentialOneJet F C p ^ 2 := by
  rw [tangentialTwoJet_def, eval_pderiv_mul_sq_of_eval_eq_zero 1 hC,
    eval_pderiv_pderiv_mul_sq_of_eval_eq_zero 0 0 hC,
    eval_pderiv_pderiv_mul_sq_of_eval_eq_zero 0 1 hC,
    eval_pderiv_pderiv_mul_sq_of_eval_eq_zero 1 1 hC, tangentialOneJet_def]
  ring

/-- Along a slope-`-1` tangent point (`pderiv 0 L = pderiv 1 L`, `eval p L = 0`, and
`eval p (pderiv 0 F) = eval p (pderiv 1 F)`), the tangential `1`-jet of `L * C ^ 2` along
`{F = 0}` vanishes at `p`. -/
theorem tangentialOneJet_mul_sq_of_slopeNegOne {F L : MvPolynomial (Fin 2) R}
    (C : MvPolynomial (Fin 2) R) {p : Fin 2 → R} (hL₁ : pderiv 0 L = pderiv 1 L)
    (hLp : eval p L = 0) (hFp : eval p (pderiv 0 F) = eval p (pderiv 1 F)) :
    tangentialOneJet F (L * C ^ 2) p = 0 := by
  rw [tangentialOneJet_def, eval_pderiv_mul_sq_of_eval_left_eq_zero 0 C hLp,
    eval_pderiv_mul_sq_of_eval_left_eq_zero 1 C hLp, hL₁, hFp]
  ring

/-- Closed-form polynomial tangential `2`-jet of `L * C ^ 2` along `{F = 0}` at a slope-`-1`
tangency point (`pderiv 0 L = pderiv 1 L`, `L_{XX} - 2 L_{XY} + L_{YY} = 0`, `eval p L = 0`,
and `eval p (pderiv 0 F) = eval p (pderiv 1 F)`). -/
theorem tangentialTwoJet_mul_sq_of_slopeNegOne {F L : MvPolynomial (Fin 2) R}
    (C : MvPolynomial (Fin 2) R) {p : Fin 2 → R} (hL₁ : pderiv 0 L = pderiv 1 L)
    (hL₂ : pderiv 0 (pderiv 0 L) - 2 * pderiv 1 (pderiv 0 L) + pderiv 1 (pderiv 1 L) = 0)
    (hLp : eval p L = 0) (hFp : eval p (pderiv 0 F) = eval p (pderiv 1 F)) :
    tangentialTwoJet F (L * C ^ 2) p =
      -eval p (pderiv 1 L) * eval p C ^ 2 * eval p (pderiv 1 F) ^ 2 *
        eval p (pderiv 0 (pderiv 0 F) - 2 * pderiv 1 (pderiv 0 F) + pderiv 1 (pderiv 1 F)) := by
  have hL₂p :
      eval p (pderiv 0 (pderiv 0 L)) - 2 * eval p (pderiv 1 (pderiv 0 L)) +
          eval p (pderiv 1 (pderiv 1 L)) = 0 := by
    simpa [map_add, map_sub, map_mul] using congrArg (eval p) hL₂
  have hG₂ :
      eval p (pderiv 0 (pderiv 0 (L * C ^ 2))) - 2 * eval p (pderiv 1 (pderiv 0 (L * C ^ 2))) +
          eval p (pderiv 1 (pderiv 1 (L * C ^ 2))) = 0 := by
    rw [eval_pderiv_pderiv_mul_sq_of_eval_left_eq_zero 0 0 C hLp,
      eval_pderiv_pderiv_mul_sq_of_eval_left_eq_zero 0 1 C hLp,
      eval_pderiv_pderiv_mul_sq_of_eval_left_eq_zero 1 1 C hLp]
    calc
      _ = (eval p (pderiv 0 (pderiv 0 L)) - 2 * eval p (pderiv 1 (pderiv 0 L)) +
            eval p (pderiv 1 (pderiv 1 L))) * eval p C ^ 2 +
          4 * eval p C * (eval p (pderiv 0 L) - eval p (pderiv 1 L)) *
            (eval p (pderiv 0 C) - eval p (pderiv 1 C)) := by ring
      _ = 0 := by
          rw [hL₂p, hL₁]
          ring
  rw [tangentialTwoJet_def, eval_pderiv_mul_sq_of_eval_left_eq_zero 1 C hLp, hFp]
  simp only [map_add, map_sub, map_mul, map_ofNat]
  calc
    _ = eval p (pderiv 1 F) ^ 3 *
          (eval p (pderiv 0 (pderiv 0 (L * C ^ 2))) -
            2 * eval p (pderiv 1 (pderiv 0 (L * C ^ 2))) +
            eval p (pderiv 1 (pderiv 1 (L * C ^ 2)))) -
        eval p (pderiv 1 L) * eval p C ^ 2 * eval p (pderiv 1 F) ^ 2 *
          (eval p (pderiv 0 (pderiv 0 F)) - 2 * eval p (pderiv 1 (pderiv 0 F)) +
            eval p (pderiv 1 (pderiv 1 F))) := by ring
    _ = -eval p (pderiv 1 L) * eval p C ^ 2 * eval p (pderiv 1 F) ^ 2 *
          (eval p (pderiv 0 (pderiv 0 F)) - 2 * eval p (pderiv 1 (pderiv 0 F)) +
            eval p (pderiv 1 (pderiv 1 F))) := by
          rw [hG₂]
          ring

/-- For the parallel slope-`-1` line pair `L = (X 0 + X 1) * (X 0 + X 1 + C b)`, the two first
partial derivatives `pderiv 0 L` and `pderiv 1 L` coincide. -/
theorem pderiv_zero_eq_pderiv_one_parallelSlopeNegOne (b : R) :
    pderiv 0 ((X 0 + X 1) * (X 0 + X 1 + C b) : MvPolynomial (Fin 2) R) =
      pderiv 1 ((X 0 + X 1) * (X 0 + X 1 + C b) : MvPolynomial (Fin 2) R) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp [pderiv_X_of_ne h01, pderiv_X_of_ne h01.symm]

/-- For the parallel slope-`-1` line pair `L = (X 0 + X 1) * (X 0 + X 1 + C b)`, the directional
second derivative `L_{XX} - 2 L_{XY} + L_{YY}` vanishes identically. -/
theorem second_diff_parallelSlopeNegOne_eq_zero (b : R) :
    pderiv 0 (pderiv 0 ((X 0 + X 1) * (X 0 + X 1 + C b) : MvPolynomial (Fin 2) R)) -
        2 * pderiv 1 (pderiv 0 ((X 0 + X 1) * (X 0 + X 1 + C b) : MvPolynomial (Fin 2) R)) +
        pderiv 1 (pderiv 1 ((X 0 + X 1) * (X 0 + X 1 + C b) : MvPolynomial (Fin 2) R)) =
      0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp [pderiv_X_of_ne h01, pderiv_X_of_ne h01.symm]
  ring

end MulSqFormulas

/-! ### Part 3: Benchmark Sanity Checks Over `ℤ` -/

section Benchmarks

/-- Positive benchmark over `ℤ`: along the parabola `F = X 1 - X 0 ^ 2` at the origin
`0 : Fin 2 → ℤ`, the tangent line `G = X 1` has vanishing tangential `1`-jet and nonzero
tangential `2`-jet equal to `2`. -/
theorem tangentialJets_parabola_origin_int :
    tangentialOneJet (X 1 - X 0 ^ 2) (X 1) (0 : Fin 2 → ℤ) = 0 ∧
      tangentialTwoJet (X 1 - X 0 ^ 2) (X 1) (0 : Fin 2 → ℤ) = 2 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp [tangentialOneJet_def, tangentialTwoJet_def, sq,
    pderiv_X_of_ne h01, pderiv_X_of_ne h01.symm]

/-- Companion benchmark over `ℤ`: reversing the defining sign of the parabola to
`F = X 0 ^ 2 - X 1` at `0 : Fin 2 → ℤ` gives `tangentialOneJet = 0` and `tangentialTwoJet = -2`. -/
theorem tangentialJets_neg_parabola_origin_int :
    tangentialOneJet (X 0 ^ 2 - X 1) (X 1) (0 : Fin 2 → ℤ) = 0 ∧
      tangentialTwoJet (X 0 ^ 2 - X 1) (X 1) (0 : Fin 2 → ℤ) = -2 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp [tangentialOneJet_def, tangentialTwoJet_def, sq,
    pderiv_X_of_ne h01, pderiv_X_of_ne h01.symm]

/-- Negative benchmark over `ℤ`: along the inflectional cubic `F = X 1 - X 0 ^ 3` at the origin
`0 : Fin 2 → ℤ`, the inflection tangent line `G = X 1` has both `tangentialOneJet = 0` and
`tangentialTwoJet = 0`. -/
theorem tangentialJets_cubic_origin_int :
    tangentialOneJet (X 1 - X 0 ^ 3) (X 1) (0 : Fin 2 → ℤ) = 0 ∧
      tangentialTwoJet (X 1 - X 0 ^ 3) (X 1) (0 : Fin 2 → ℤ) = 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hpow3 : (X 0 : MvPolynomial (Fin 2) ℤ) ^ 3 = X 0 * (X 0 * X 0) := by ring
  simp [tangentialOneJet_def, tangentialTwoJet_def, hpow3, sq,
    pderiv_X_of_ne h01, pderiv_X_of_ne h01.symm]

end Benchmarks

end MvPolynomial
