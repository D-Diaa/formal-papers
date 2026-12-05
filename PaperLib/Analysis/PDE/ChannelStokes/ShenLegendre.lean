module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Shen Clamped Even Legendre Polynomials on `[-1, 1]`

Constructs the unnormalized Shen clamped even Legendre polynomial basis
$$\tilde{e}_k(X) = \frac{1}{4k+3}\left(P_{2k}(X) - \frac{2(4k+5)}{4k+7} P_{2k+2}(X)
  + \frac{4k+3}{4k+7} P_{2k+4}(X)\right) \in \mathbb{Q}[X],$$
satisfying $\tilde{e}_k(\pm 1) = \tilde{e}_k'(\pm 1) = 0$,
$\tilde{e}_k'(X) = P_{2k+3}(X) - P_{2k+1}(X)$, and $\tilde{e}_k''(X) = (4k+5) P_{2k+2}(X)$.

## Main declarations

* **Section 1**: `shenEvenPoly`, `shenEvenPoly_eq_sub_sub`, `shenEvenPoly_comp_neg`,
  `degree_shenEvenPoly`, `natDegree_shenEvenPoly`, `derivative_shenEvenPoly`,
  `derivative_derivative_shenEvenPoly`, boundary evaluations, and real functions `shenEvenFun`,
  `shenEvenDeriv`, `shenEvenDeriv2` with `HasDerivAt`, `ContDiff`, parity, and clamping.
* **Section 2**: Computable rational banded $L^2(-1, 1)$ Gram entries `shenBiharmQ`,
  `shenDirichletQ`, `shenMassQ`, `shenWeightedDirichletQ`, `shenWeightedMassQ`, `shenSkewQ`,
  their exact integral identities, symmetry/skew laws, and bandedness support theorems.
* **Section 3**: Spectral tail decay bounds `shenTailH1SqBound`, `shenTailL2SqBound`,
  `integral_norm_sq_deriv_le_of_even_clamped_orth`, `integral_norm_sq_le_of_even_clamped_orth`,
  `norm_integral_id_mul_deriv_mul_star_le_of_even_clamped_orth`, finite-expansion Parseval and tail
  bounds, and $L^2$/$H^2_{0,\mathrm{even}}$ completeness.
* **Section 4**: Concrete witnesses `shenEvenPoly_zero`, `shenBiharmQ_zero_zero`,
  `shenBiharmQ_zero_one`, `shenDirichletQ_zero_zero`, `shenDirichletQ_zero_one`, and
  `shenTail_twentyEight_bound`.
-/

@[expose] public section

open PaperLib.Polynomial

open MeasureTheory Polynomial Set
open scoped Nat Topology

namespace TauCeti.PDE.ChannelStokes

/-! ### 1. Unnormalized Shen Clamped Even Legendre Polynomials -/

section ShenEvenPolynomials

/-- The `k`-th unnormalized Shen clamped even Legendre polynomial in `ℚ[X]`:
`(1 / (4k + 3)) * (P_{2k} - (2(4k + 5) / (4k + 7)) P_{2k+2} + ((4k + 3) / (4k + 7)) P_{2k+4})`. -/
noncomputable def shenEvenPoly (k : ℕ) : ℚ[X] :=
  C (1 / (4 * (k : ℚ) + 3)) *
    (legendre (2 * k) -
      C (2 * (4 * (k : ℚ) + 5) / (4 * (k : ℚ) + 7)) * legendre (2 * k + 2) +
      C ((4 * (k : ℚ) + 3) / (4 * (k : ℚ) + 7)) * legendre (2 * k + 4))

theorem shenEvenPoly_def (k : ℕ) :
    shenEvenPoly k = C (1 / (4 * (k : ℚ) + 3)) *
      (legendre (2 * k) - C (2 * (4 * (k : ℚ) + 5) / (4 * (k : ℚ) + 7)) * legendre (2 * k + 2) +
        C ((4 * (k : ℚ) + 3) / (4 * (k : ℚ) + 7)) * legendre (2 * k + 4)) := rfl

/-- Telescoping difference form of `shenEvenPoly k`:
`(1 / (4k + 7)) * (P_{2k+4} - P_{2k+2}) - (1 / (4k + 3)) * (P_{2k+2} - P_{2k})`. -/
theorem shenEvenPoly_eq_sub_sub (k : ℕ) :
    shenEvenPoly k =
      C (1 / (4 * (k : ℚ) + 7)) * (legendre (2 * k + 4) - legendre (2 * k + 2)) -
        C (1 / (4 * (k : ℚ) + 3)) * (legendre (2 * k + 2) - legendre (2 * k)) := by
  have h3 : (4 * (k : ℚ) + 3) ≠ 0 := by positivity
  have h7 : (4 * (k : ℚ) + 7) ≠ 0 := by positivity
  have hc1 : C (1 / (4 * (k : ℚ) + 3)) * C ((4 * (k : ℚ) + 3) / (4 * (k : ℚ) + 7)) =
      C (1 / (4 * (k : ℚ) + 7)) := by rw [← C_mul]; congr 1; field_simp [h3, h7]
  have hc2 : C (1 / (4 * (k : ℚ) + 3)) * C (2 * (4 * (k : ℚ) + 5) / (4 * (k : ℚ) + 7)) =
      C (1 / (4 * (k : ℚ) + 7)) + C (1 / (4 * (k : ℚ) + 3)) := by
    rw [← C_mul, ← C_add]; congr 1; field_simp [h3, h7]; ring
  rw [shenEvenPoly_def]
  linear_combination legendre (2 * k + 4) * hc1 - legendre (2 * k + 2) * hc2

/-- Evenness of `shenEvenPoly k` as a polynomial identity: `ẽ_k(-X) = ẽ_k(X)`. -/
theorem shenEvenPoly_comp_neg (k : ℕ) : (shenEvenPoly k).comp (-X) = shenEvenPoly k := by
  rw [shenEvenPoly_eq_sub_sub]
  simp only [sub_comp, mul_comp, C_comp, legendre_comp_neg, Even.neg_one_pow (even_two_mul k),
    Even.neg_one_pow ((even_two_mul k).add (by decide : Even 2)),
    Even.neg_one_pow ((even_two_mul k).add (by decide : Even 4)), C_1, one_mul]

/-- Exact degree of `shenEvenPoly k` in `WithBot ℕ`: `deg ẽ_k = 2k + 4`. -/
@[simp]
theorem degree_shenEvenPoly (k : ℕ) : (shenEvenPoly k).degree = (2 * k + 4 : ℕ) := by
  have hsplit : shenEvenPoly k = C (1 / (4 * (k : ℚ) + 7)) * legendre (2 * k + 4) +
      (-(C (1 / (4 * (k : ℚ) + 7)) + C (1 / (4 * (k : ℚ) + 3))) * legendre (2 * k + 2) +
        C (1 / (4 * (k : ℚ) + 3)) * legendre (2 * k)) := by rw [shenEvenPoly_eq_sub_sub]; ring
  have hlead : (C (1 / (4 * (k : ℚ) + 7)) * legendre (2 * k + 4)).degree = (2 * k + 4 : ℕ) := by
    rw [degree_C_mul (by positivity), degree_legendre]
  have hlt1 : (-(C (1 / (4 * (k : ℚ) + 7)) + C (1 / (4 * (k : ℚ) + 3))) *
      legendre (2 * k + 2)).degree < (2 * k + 4 : ℕ) := by
    refine (degree_mul_le _ _).trans_lt ?_; rw [degree_legendre]
    have hc : (-(C (1 / (4 * (k : ℚ) + 7)) + C (1 / (4 * (k : ℚ) + 3)))).degree ≤ 0 := by
      rw [← C_add, ← C_neg]; exact degree_C_le
    exact (add_le_add_left hc _).trans_lt (by rw [zero_add]; exact Nat.cast_lt.mpr (by omega))
  have hlt2 : (C (1 / (4 * (k : ℚ) + 3)) * legendre (2 * k)).degree < (2 * k + 4 : ℕ) := by
    rw [degree_C_mul (by positivity), degree_legendre]; exact Nat.cast_lt.mpr (by omega)
  have hlt : (-(C (1 / (4 * (k : ℚ) + 7)) + C (1 / (4 * (k : ℚ) + 3))) * legendre (2 * k + 2) +
      C (1 / (4 * (k : ℚ) + 3)) * legendre (2 * k)).degree <
      (C (1 / (4 * (k : ℚ) + 7)) * legendre (2 * k + 4)).degree := by
    rw [hlead]; exact (degree_add_le _ _).trans_lt (max_lt hlt1 hlt2)
  rw [hsplit, degree_add_eq_left_of_degree_lt hlt, hlead]

@[simp] theorem natDegree_shenEvenPoly (k : ℕ) : (shenEvenPoly k).natDegree = 2 * k + 4 :=
  natDegree_eq_of_degree_eq_some (degree_shenEvenPoly k)

@[simp] theorem shenEvenPoly_ne_zero (k : ℕ) : shenEvenPoly k ≠ 0 := fun h0 ↦ by
  have h := degree_shenEvenPoly k; rw [h0, degree_zero] at h; exact WithBot.bot_ne_coe h

/-- First derivative of `shenEvenPoly k` in `ℚ[X]`: `ẽ_k'(X) = P_{2k+3}(X) - P_{2k+1}(X)`. -/
theorem derivative_shenEvenPoly (k : ℕ) :
    derivative (shenEvenPoly k) = legendre (2 * k + 3) - legendre (2 * k + 1) := by
  have h3 : (4 * (k : ℚ) + 3) ≠ 0 := by positivity
  have h7 : (4 * (k : ℚ) + 7) ≠ 0 := by positivity
  rw [shenEvenPoly_eq_sub_sub, derivative_sub, derivative_C_mul, derivative_C_mul,
    derivative_sub, derivative_sub]
  have hd1 := derivative_legendre_add_two_sub_derivative_legendre (2 * k + 2)
  have hd2 := derivative_legendre_add_two_sub_derivative_legendre (2 * k)
  rw [show 2 * k + 2 + 2 = 2 * k + 4 by omega, show 2 * k + 2 + 1 = 2 * k + 3 by omega,
    show (2 * ((2 * k + 2 : ℕ) : ℚ) + 3) = 4 * (k : ℚ) + 7 by push_cast; ring] at hd1
  rw [show (2 * ((2 * k : ℕ) : ℚ) + 3) = 4 * (k : ℚ) + 3 by push_cast; ring] at hd2
  rw [hd1, hd2, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul,
    show (1 / (4 * (k : ℚ) + 7)) * (4 * (k : ℚ) + 7) = 1 by field_simp [h7],
    show (1 / (4 * (k : ℚ) + 3)) * (4 * (k : ℚ) + 3) = 1 by field_simp [h3], C_1, one_mul, one_mul]

/-- Second derivative of `shenEvenPoly k` in `ℚ[X]`: `ẽ_k''(X) = (4k + 5) P_{2k+2}(X)`. -/
theorem derivative_derivative_shenEvenPoly (k : ℕ) :
    derivative (derivative (shenEvenPoly k)) = C (4 * (k : ℚ) + 5) * legendre (2 * k + 2) := by
  rw [derivative_shenEvenPoly, derivative_sub]
  have hd := derivative_legendre_add_two_sub_derivative_legendre (2 * k + 1)
  rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
    show (2 * ((2 * k + 1 : ℕ) : ℚ) + 3) = 4 * (k : ℚ) + 5 by push_cast; ring] at hd
  exact hd

@[simp] theorem eval_one_shenEvenPoly (k : ℕ) : (shenEvenPoly k).eval 1 = 0 := by
  rw [shenEvenPoly_eq_sub_sub]; simp

@[simp] theorem eval_neg_one_shenEvenPoly (k : ℕ) : (shenEvenPoly k).eval (-1) = 0 := by
  simpa [eval_comp] using congrArg (eval (1 : ℚ)) (shenEvenPoly_comp_neg k)

@[simp] theorem eval_one_derivative_shenEvenPoly (k : ℕ) :
    (derivative (shenEvenPoly k)).eval 1 = 0 := by rw [derivative_shenEvenPoly]; simp

@[simp] theorem eval_neg_one_derivative_shenEvenPoly (k : ℕ) :
    (derivative (shenEvenPoly k)).eval (-1) = 0 := by
  have hneg (m : ℕ) : (legendre m).eval (-1) = (-1 : ℚ) ^ m := by simp
  rw [derivative_shenEvenPoly, eval_sub, hneg, hneg,
    Odd.neg_one_pow (⟨k + 1, by omega⟩ : Odd (2 * k + 3)),
    Odd.neg_one_pow (⟨k, rfl⟩ : Odd (2 * k + 1)), sub_self]

/-- Real evaluation of the `k`-th Shen clamped even Legendre polynomial `ẽ_k(y)`. -/
noncomputable def shenEvenFun (k : ℕ) (y : ℝ) : ℝ := aeval y (shenEvenPoly k)

theorem shenEvenFun_def (k : ℕ) (y : ℝ) : shenEvenFun k y = aeval y (shenEvenPoly k) := rfl

/-- Real evaluation of the first derivative `ẽ_k'(y)`. -/
noncomputable def shenEvenDeriv (k : ℕ) (y : ℝ) : ℝ := aeval y (derivative (shenEvenPoly k))

theorem shenEvenDeriv_def (k : ℕ) (y : ℝ) :
    shenEvenDeriv k y = aeval y (derivative (shenEvenPoly k)) := rfl

theorem shenEvenDeriv_eq (k : ℕ) (y : ℝ) :
    shenEvenDeriv k y = aeval y (legendre (2 * k + 3)) - aeval y (legendre (2 * k + 1)) := by
  rw [shenEvenDeriv_def, derivative_shenEvenPoly, map_sub]

/-- Real evaluation of the second derivative `ẽ_k''(y)`. -/
noncomputable def shenEvenDeriv2 (k : ℕ) (y : ℝ) : ℝ :=
  aeval y (derivative (derivative (shenEvenPoly k)))

theorem shenEvenDeriv2_def (k : ℕ) (y : ℝ) :
    shenEvenDeriv2 k y = aeval y (derivative (derivative (shenEvenPoly k))) := rfl

theorem shenEvenDeriv2_eq (k : ℕ) (y : ℝ) :
    shenEvenDeriv2 k y = (4 * (k : ℝ) + 5) * aeval y (legendre (2 * k + 2)) := by
  rw [shenEvenDeriv2_def, derivative_derivative_shenEvenPoly, map_mul, aeval_C]; simp

private lemma hasDerivAt_aeval_rat (p : ℚ[X]) (y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ aeval x p) (aeval y (derivative p)) y := by
  rw [show (fun x : ℝ ↦ aeval x p) = fun x ↦ (p.map (algebraMap ℚ ℝ)).eval x by
      ext x; rw [aeval_def, eval_map],
    show aeval y (derivative p) = (p.map (algebraMap ℚ ℝ)).derivative.eval y by
      rw [aeval_def, ← eval_map, derivative_map]]
  exact (p.map (algebraMap ℚ ℝ)).hasDerivAt y

theorem hasDerivAt_shenEvenFun (k : ℕ) (y : ℝ) :
    HasDerivAt (shenEvenFun k) (shenEvenDeriv k y) y := hasDerivAt_aeval_rat _ y

theorem hasDerivAt_shenEvenDeriv (k : ℕ) (y : ℝ) :
    HasDerivAt (shenEvenDeriv k) (shenEvenDeriv2 k y) y := hasDerivAt_aeval_rat _ y

theorem deriv_shenEvenFun (k : ℕ) : deriv (shenEvenFun k) = shenEvenDeriv k :=
  funext fun y ↦ (hasDerivAt_shenEvenFun k y).deriv

theorem deriv_shenEvenDeriv (k : ℕ) : deriv (shenEvenDeriv k) = shenEvenDeriv2 k :=
  funext fun y ↦ (hasDerivAt_shenEvenDeriv k y).deriv

theorem contDiff_shenEvenFun (k : ℕ) : ContDiff ℝ ⊤ (shenEvenFun k) :=
  (shenEvenPoly k).contDiff_aeval ⊤

theorem contDiff_shenEvenDeriv (k : ℕ) : ContDiff ℝ ⊤ (shenEvenDeriv k) :=
  (derivative (shenEvenPoly k)).contDiff_aeval ⊤

theorem contDiff_shenEvenDeriv2 (k : ℕ) : ContDiff ℝ ⊤ (shenEvenDeriv2 k) :=
  (derivative (derivative (shenEvenPoly k))).contDiff_aeval ⊤

theorem shenEvenFun_neg (k : ℕ) (y : ℝ) : shenEvenFun k (-y) = shenEvenFun k y := by
  simpa [shenEvenFun_def, aeval_comp] using congrArg (aeval y) (shenEvenPoly_comp_neg k)

theorem shenEvenDeriv_neg (k : ℕ) (y : ℝ) : shenEvenDeriv k (-y) = -shenEvenDeriv k y := by
  rw [shenEvenDeriv_eq, shenEvenDeriv_eq, aeval_neg_legendre, aeval_neg_legendre,
    Odd.neg_one_pow (⟨k + 1, by omega⟩ : Odd (2 * k + 3)),
    Odd.neg_one_pow (⟨k, rfl⟩ : Odd (2 * k + 1))]; ring

theorem shenEvenDeriv2_neg (k : ℕ) (y : ℝ) : shenEvenDeriv2 k (-y) = shenEvenDeriv2 k y := by
  rw [shenEvenDeriv2_eq, shenEvenDeriv2_eq, aeval_neg_legendre,
    Even.neg_one_pow (⟨k + 1, by omega⟩ : Even (2 * k + 2)), one_mul]

@[simp] theorem shenEvenFun_one (k : ℕ) : shenEvenFun k 1 = 0 := by
  rw [shenEvenFun_def, ← map_one (algebraMap ℚ ℝ), aeval_algebraMap_apply_eq_algebraMap_eval,
    eval_one_shenEvenPoly, map_zero]

@[simp] theorem shenEvenFun_neg_one (k : ℕ) : shenEvenFun k (-1) = 0 := by
  rw [shenEvenFun_neg, shenEvenFun_one]

@[simp] theorem shenEvenDeriv_one (k : ℕ) : shenEvenDeriv k 1 = 0 := by
  rw [shenEvenDeriv_def, ← map_one (algebraMap ℚ ℝ), aeval_algebraMap_apply_eq_algebraMap_eval,
    eval_one_derivative_shenEvenPoly, map_zero]

@[simp] theorem shenEvenDeriv_neg_one (k : ℕ) : shenEvenDeriv k (-1) = 0 := by
  rw [shenEvenDeriv_neg, shenEvenDeriv_one, neg_zero]

end ShenEvenPolynomials

/-! ### 2. Exact Rational Banded `L²(-1, 1)` Inner-Product Formulas -/

section BandedInnerProducts

/-- Rational polynomial encoded by a finite list of `(coeff, degree)` Legendre terms. -/
noncomputable def legendreListPoly (l : List (ℚ × ℕ)) : ℚ[X] :=
  (l.map fun p ↦ C p.1 * legendre p.2).sum

/-- Exact computable rational `L²(-1, 1)` inner product of two Legendre-expanded lists. -/
def legendreListInner (l₁ l₂ : List (ℚ × ℕ)) : ℚ :=
  (l₁.map fun p ↦ (l₂.map fun q ↦
    if p.2 = q.2 then p.1 * q.1 * (2 / (2 * (p.2 : ℚ) + 1)) else 0).sum).sum

/-- Bonnet expansion of `c * X * P_n(X)` into a list of Legendre terms of degrees `n ± 1`. -/
def legendreMulXTerm (c : ℚ) : ℕ → List (ℚ × ℕ)
  | 0 => [(c, 1)]
  | n + 1 =>
    [(c * (((n : ℚ) + 2) / (2 * (n : ℚ) + 3)), n + 2),
     (c * (((n : ℚ) + 1) / (2 * (n : ℚ) + 3)), n)]

/-- Linear expansion of `X * ∑ c_i P_{n_i}(X)` in the Legendre basis. -/
def legendreMulXList (l : List (ℚ × ℕ)) : List (ℚ × ℕ) :=
  l.flatMap fun p ↦ legendreMulXTerm p.1 p.2

/-- Legendre expansion coefficients of `shenEvenPoly k`. -/
def shenEvenCoeffs (k : ℕ) : List (ℚ × ℕ) :=
  [(1 / (4 * (k : ℚ) + 3), 2 * k),
   (-(2 * (4 * (k : ℚ) + 5) / ((4 * (k : ℚ) + 3) * (4 * (k : ℚ) + 7))), 2 * k + 2),
   (1 / (4 * (k : ℚ) + 7), 2 * k + 4)]

/-- Legendre expansion coefficients of `derivative (shenEvenPoly k) = P_{2k+3} - P_{2k+1}`. -/
def shenEvenDerivCoeffs (k : ℕ) : List (ℚ × ℕ) := [(1, 2 * k + 3), (-1, 2 * k + 1)]

private lemma legendreListPoly_mulXTerm (c : ℚ) (n : ℕ) :
    legendreListPoly (legendreMulXTerm c n) = C c * (X * legendre n) := by
  cases n with
  | zero => simp [legendreMulXTerm, legendreListPoly, legendre_zero, legendre_one]
  | succ m =>
    simp only [legendreMulXTerm, legendreListPoly, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    have h23 : (2 * (m : ℚ) + 3) ≠ 0 := by positivity
    have hscale := congrArg (C ((2 * (m : ℚ) + 3)⁻¹) * ·) (legendre_mul_add_two m)
    have hX : X * legendre (m + 1) = C (((m : ℚ) + 2) / (2 * (m : ℚ) + 3)) * legendre (m + 2) +
        C (((m : ℚ) + 1) / (2 * (m : ℚ) + 3)) * legendre m := by
      linear_combination -hscale + legendre (m + 2) *
          (by rw [← C_mul]; congr 1; ring :
            C ((2 * (m : ℚ) + 3)⁻¹) * C ((m : ℚ) + 2) = C (((m : ℚ) + 2) / (2 * (m : ℚ) + 3))) -
        (X * legendre (m + 1)) *
          (by rw [← C_mul, inv_mul_cancel₀ h23, C_1] :
            C ((2 * (m : ℚ) + 3)⁻¹) * C (2 * (m : ℚ) + 3) = 1) +
        legendre m *
          (by rw [← C_mul]; congr 1; ring :
            C ((2 * (m : ℚ) + 3)⁻¹) * C ((m : ℚ) + 1) = C (((m : ℚ) + 1) / (2 * (m : ℚ) + 3)))
    rw [hX, mul_add, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul]

private lemma legendreListPoly_mulXList (l : List (ℚ × ℕ)) :
    legendreListPoly (legendreMulXList l) = X * legendreListPoly l := by
  induction l with
  | nil => simp [legendreMulXList, legendreListPoly]
  | cons p l ih =>
    simp only [legendreMulXList, List.flatMap_cons, legendreListPoly, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [show (List.map (fun p ↦ C p.1 * legendre p.2) (legendreMulXTerm p.1 p.2)).sum =
      C p.1 * (X * legendre p.2) from legendreListPoly_mulXTerm p.1 p.2, ih]; ring

private lemma legendreListPoly_shenEvenCoeffs (k : ℕ) :
    legendreListPoly (shenEvenCoeffs k) = shenEvenPoly k := by
  have h3 : (4 * (k : ℚ) + 3) ≠ 0 := by positivity
  have h7 : (4 * (k : ℚ) + 7) ≠ 0 := by positivity
  rw [shenEvenCoeffs, shenEvenPoly_eq_sub_sub, legendreListPoly]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [show C (-(2 * (4 * (k : ℚ) + 5) / ((4 * (k : ℚ) + 3) * (4 * (k : ℚ) + 7)))) =
    -(C (1 / (4 * (k : ℚ) + 7)) + C (1 / (4 * (k : ℚ) + 3))) by
    rw [← C_add, ← C_neg]; congr 1; field_simp [h3, h7]; ring]; ring

private lemma legendreListPoly_shenEvenDerivCoeffs (k : ℕ) :
    legendreListPoly (shenEvenDerivCoeffs k) = derivative (shenEvenPoly k) := by
  rw [shenEvenDerivCoeffs, derivative_shenEvenPoly, legendreListPoly]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, C_1, one_mul,
    C_neg, neg_mul]; ring

private lemma continuous_aeval_rat (p : ℚ[X]) : Continuous (fun x : ℝ ↦ aeval x p) :=
  (p.contDiff_aeval ⊤).continuous

private lemma intervalIntegrable_aeval_mul (p q : ℚ[X]) :
    IntervalIntegrable (fun y : ℝ ↦ aeval y p * aeval y q) volume (-1) 1 :=
  ((continuous_aeval_rat p).fun_mul (continuous_aeval_rat q)).intervalIntegrable _ _

private lemma legendre_map_eq_jacobiPoly_real (n : ℕ) :
    (legendre n).map (algebraMap ℚ ℝ) = jacobiPoly ℝ 0 0 n := by
  have hode_q := one_sub_X_sq_mul_iterate_derivative_legendre n
  rw [Function.iterate_succ_apply', Function.iterate_one] at hode_q
  have hode_map := congrArg (Polynomial.map (algebraMap ℚ ℝ)) hode_q
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_zero, Polynomial.map_X, Polynomial.map_C,
    ← derivative_map] at hode_map
  rw [map_ofNat (algebraMap ℚ ℝ) 2] at hode_map
  have hode : (1 - X ^ 2) * ((legendre n).map (algebraMap ℚ ℝ)).derivative.derivative +
      (C ((0 : ℝ) - 0) - C ((0 : ℝ) + 0 + 2) * X) *
        ((legendre n).map (algebraMap ℚ ℝ)).derivative +
      C ((n : ℝ) * ((n : ℝ) + 0 + 0 + 1)) * (legendre n).map (algebraMap ℚ ℝ) = 0 := by
    simpa only [sub_self, map_zero, zero_sub, zero_add, add_zero, neg_mul, ← sub_eq_add_neg,
      map_mul, map_add, map_natCast, map_one] using hode_map
  have hmul := eq_C_mul_jacobiPoly_of_ode (0 : ℝ) (0 : ℝ) n (fun _ _ ↦ by positivity)
    (natDegree_map_legendre (R := ℝ) n).le hode
  have hev := congrArg (eval (1 : ℝ)) hmul
  rw [eval_map, ← aeval_def, aeval_one_legendre, eval_mul, eval_C, eval_one_jacobiPoly, zero_add,
    Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one] at hev
  rw [hmul, ← hev, map_one, one_mul]

private lemma aeval_legendre_eq_eval_jacobiPoly_real (n : ℕ) (x : ℝ) :
    aeval x (legendre n) = (jacobiPoly ℝ 0 0 n).eval x := by
  rw [← legendre_map_eq_jacobiPoly_real n, eval_map, aeval_def]

private lemma integral_aeval_legendre_mul_real (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, aeval x (legendre m) * aeval x (legendre n) =
      if m = n then 2 / (2 * n + 1 : ℝ) else 0 := by
  simp_rw [aeval_legendre_eq_eval_jacobiPoly_real]
  split_ifs with hmn
  · subst hmn
    have hsq := integral_jacobiPoly_sq (α := 0) (β := 0) (by norm_num) (by norm_num) m
      (Or.inr (by norm_num))
    simp only [Real.rpow_zero, one_mul, add_zero, zero_add, Real.rpow_one, sq] at hsq
    rw [hsq, Real.Gamma_nat_eq_factorial]
    have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    field_simp [hfac]
  · simpa only [Real.rpow_zero, one_mul] using
      integral_jacobiPoly_mul_eq_zero (α := 0) (β := 0) (by norm_num) (by norm_num) hmn

private lemma integral_aeval_legendreListPoly_mul_single (p : ℚ × ℕ) (l₂ : List (ℚ × ℕ)) :
    ∫ y in (-1 : ℝ)..1, aeval y (C p.1 * legendre p.2) * aeval y (legendreListPoly l₂) =
      ((l₂.map fun q ↦
        if p.2 = q.2 then p.1 * q.1 * (2 / (2 * (p.2 : ℚ) + 1)) else 0).sum : ℝ) := by
  induction l₂ with
  | nil => simp [legendreListPoly]
  | cons q l ih =>
    rw [legendreListPoly, List.map_cons, List.sum_cons, ← legendreListPoly, List.map_cons,
      List.sum_cons, Rat.cast_add,
      show (fun y : ℝ ↦ aeval y (C p.1 * legendre p.2) *
        aeval y (C q.1 * legendre q.2 + legendreListPoly l)) =
        fun y ↦ aeval y (C p.1 * legendre p.2) * aeval y (C q.1 * legendre q.2) +
          aeval y (C p.1 * legendre p.2) * aeval y (legendreListPoly l) by
        ext y; rw [map_add, mul_add],
      intervalIntegral.integral_add (intervalIntegrable_aeval_mul _ _)
        (intervalIntegrable_aeval_mul _ _), ih]
    congr 1
    rw [show (fun y : ℝ ↦ aeval y (C p.1 * legendre p.2) * aeval y (C q.1 * legendre q.2)) =
      fun y ↦ ((p.1 : ℝ) * (q.1 : ℝ)) * (aeval y (legendre p.2) * aeval y (legendre q.2)) by
      ext y; simp only [map_mul, aeval_C, eq_ratCast]; ring,
      intervalIntegral.integral_const_mul, integral_aeval_legendre_mul_real]
    split_ifs with h
    · rw [h]; push_cast; ring
    · simp

/-- Exact `L²(-1, 1)` inner product of two Legendre-expanded polynomials equals the cast of
`legendreListInner`. -/
theorem integral_aeval_legendreListPoly_mul (l₁ l₂ : List (ℚ × ℕ)) :
    ∫ y in (-1 : ℝ)..1, aeval y (legendreListPoly l₁) * aeval y (legendreListPoly l₂) =
      (legendreListInner l₁ l₂ : ℝ) := by
  induction l₁ with
  | nil => simp [legendreListPoly, legendreListInner]
  | cons p l ih =>
    rw [legendreListPoly, List.map_cons, List.sum_cons, ← legendreListPoly, legendreListInner,
      List.map_cons, List.sum_cons, Rat.cast_add, ← legendreListInner,
      show (fun y : ℝ ↦ aeval y (C p.1 * legendre p.2 + legendreListPoly l) *
        aeval y (legendreListPoly l₂)) =
        fun y ↦ aeval y (C p.1 * legendre p.2) * aeval y (legendreListPoly l₂) +
          aeval y (legendreListPoly l) * aeval y (legendreListPoly l₂) by
        ext y; rw [map_add, add_mul],
      intervalIntegral.integral_add (intervalIntegrable_aeval_mul _ _)
        (intervalIntegrable_aeval_mul _ _), integral_aeval_legendreListPoly_mul_single, ih]

private lemma integral_one_sub_sq_mul_legendreListPoly (l₁ l₂ : List (ℚ × ℕ)) :
    ∫ y in (-1 : ℝ)..1,
        (1 - y ^ 2) * aeval y (legendreListPoly l₁) * aeval y (legendreListPoly l₂) =
      ((legendreListInner l₁ l₂ -
        legendreListInner (legendreMulXList l₁) (legendreMulXList l₂) : ℚ) : ℝ) := by
  rw [show (fun y : ℝ ↦ (1 - y ^ 2) * aeval y (legendreListPoly l₁) *
      aeval y (legendreListPoly l₂)) =
      fun y ↦ aeval y (legendreListPoly l₁) * aeval y (legendreListPoly l₂) -
        aeval y (legendreListPoly (legendreMulXList l₁)) *
          aeval y (legendreListPoly (legendreMulXList l₂)) by
      ext y; rw [legendreListPoly_mulXList, legendreListPoly_mulXList]
      simp only [map_mul, aeval_X]; ring,
    intervalIntegral.integral_sub (intervalIntegrable_aeval_mul _ _)
      (intervalIntegrable_aeval_mul _ _),
    integral_aeval_legendreListPoly_mul, integral_aeval_legendreListPoly_mul, Rat.cast_sub]

private lemma legendreListInner_comm (l₁ l₂ : List (ℚ × ℕ)) :
    legendreListInner l₁ l₂ = legendreListInner l₂ l₁ :=
  Rat.cast_injective (α := ℝ) <| by
    rw [← integral_aeval_legendreListPoly_mul, ← integral_aeval_legendreListPoly_mul]
    congr 1; ext y; ring

private lemma legendreListInner_eq_zero_of_disjoint {l₁ l₂ : List (ℚ × ℕ)}
    (h : ∀ p ∈ l₁, ∀ q ∈ l₂, p.2 ≠ q.2) : legendreListInner l₁ l₂ = 0 := by
  refine List.sum_eq_zero fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  refine List.sum_eq_zero fun y hy ↦ ?_
  rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩; simp [h p hp q hq]

private lemma mem_shenEvenCoeffs_bounds {k : ℕ} {p : ℚ × ℕ} (hp : p ∈ shenEvenCoeffs k) :
    2 * k ≤ p.2 ∧ p.2 ≤ 2 * k + 4 := by
  rw [shenEvenCoeffs] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> omega

private lemma mem_shenEvenDerivCoeffs_bounds {k : ℕ} {p : ℚ × ℕ} (hp : p ∈ shenEvenDerivCoeffs k) :
    2 * k + 1 ≤ p.2 ∧ p.2 ≤ 2 * k + 3 := by
  rw [shenEvenDerivCoeffs] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> omega

private lemma mem_legendreMulXList_bounds {l : List (ℚ × ℕ)} {q : ℚ × ℕ}
    (hq : q ∈ legendreMulXList l) :
    ∃ p ∈ l, (q.2 = p.2 + 1 ∨ (1 ≤ p.2 ∧ q.2 + 1 = p.2)) := by
  rcases List.mem_flatMap.mp hq with ⟨p, hp, hqp⟩
  refine ⟨p, hp, ?_⟩
  cases h : p.2 with
  | zero => rw [h, legendreMulXTerm, List.mem_singleton] at hqp; subst hqp; left; simp
  | succ m =>
    rw [h, legendreMulXTerm] at hqp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hqp
    rcases hqp with rfl | rfl <;> [left; right] <;> omega

/-- Exact rational biharmonic Gram entry `∫_{-1}^1 ẽ_j''(y) ẽ_k''(y) dy = 2 (4k + 5) δ_{jk}`. -/
def shenBiharmQ (j k : ℕ) : ℚ := if j = k then 2 * (4 * (k : ℚ) + 5) else 0

theorem shenBiharmQ_def (j k : ℕ) :
    shenBiharmQ j k = if j = k then 2 * (4 * (k : ℚ) + 5) else 0 := rfl

/-- Exact rational Dirichlet Gram entry `∫_{-1}^1 ẽ_j'(y) ẽ_k'(y) dy`. -/
def shenDirichletQ (j k : ℕ) : ℚ :=
  legendreListInner (shenEvenDerivCoeffs j) (shenEvenDerivCoeffs k)

theorem shenDirichletQ_def (j k : ℕ) :
    shenDirichletQ j k = legendreListInner (shenEvenDerivCoeffs j) (shenEvenDerivCoeffs k) := rfl

/-- Exact rational mass Gram entry `∫_{-1}^1 ẽ_j(y) ẽ_k(y) dy`. -/
def shenMassQ (j k : ℕ) : ℚ := legendreListInner (shenEvenCoeffs j) (shenEvenCoeffs k)

theorem shenMassQ_def (j k : ℕ) :
    shenMassQ j k = legendreListInner (shenEvenCoeffs j) (shenEvenCoeffs k) := rfl

/-- Exact rational `(1 - y^2)`-weighted Dirichlet Gram entry. -/
def shenWeightedDirichletQ (j k : ℕ) : ℚ :=
  shenDirichletQ j k - legendreListInner (legendreMulXList (shenEvenDerivCoeffs j))
    (legendreMulXList (shenEvenDerivCoeffs k))

theorem shenWeightedDirichletQ_def (j k : ℕ) :
    shenWeightedDirichletQ j k = shenDirichletQ j k -
      legendreListInner (legendreMulXList (shenEvenDerivCoeffs j))
        (legendreMulXList (shenEvenDerivCoeffs k)) := rfl

/-- Exact rational `(1 - y^2)`-weighted mass Gram entry. -/
def shenWeightedMassQ (j k : ℕ) : ℚ :=
  shenMassQ j k - legendreListInner (legendreMulXList (shenEvenCoeffs j))
    (legendreMulXList (shenEvenCoeffs k))

theorem shenWeightedMassQ_def (j k : ℕ) :
    shenWeightedMassQ j k = shenMassQ j k -
      legendreListInner (legendreMulXList (shenEvenCoeffs j))
        (legendreMulXList (shenEvenCoeffs k)) := rfl

/-- Exact rational skew advection Gram entry `∫_{-1}^1 y ẽ_j'(y) ẽ_k(y) dy`. -/
def shenSkewQ (j k : ℕ) : ℚ :=
  legendreListInner (legendreMulXList (shenEvenDerivCoeffs j)) (shenEvenCoeffs k)

theorem shenSkewQ_def (j k : ℕ) :
    shenSkewQ j k =
      legendreListInner (legendreMulXList (shenEvenDerivCoeffs j)) (shenEvenCoeffs k) := rfl

/-- Exact `L²(-1, 1)` biharmonic inner product. -/
theorem integral_shenEvenDeriv2_mul (j k : ℕ) :
    ∫ y in (-1 : ℝ)..1, shenEvenDeriv2 j y * shenEvenDeriv2 k y = (shenBiharmQ j k : ℝ) := by
  rw [show (fun y : ℝ ↦ shenEvenDeriv2 j y * shenEvenDeriv2 k y) =
      fun y ↦ ((4 * (j : ℝ) + 5) * (4 * (k : ℝ) + 5)) *
        (aeval y (legendre (2 * j + 2)) * aeval y (legendre (2 * k + 2))) by
      ext y; rw [shenEvenDeriv2_eq, shenEvenDeriv2_eq]; ring,
    intervalIntegral.integral_const_mul, integral_aeval_legendre_mul_real, shenBiharmQ_def]
  simp only [show (2 * j + 2 = 2 * k + 2) ↔ j = k by omega]
  split_ifs with hjk
  · subst hjk; have hne : (4 * (j : ℝ) + 5) ≠ 0 := by positivity
    push_cast; rw [show 2 * (2 * (j : ℝ) + 2) + 1 = 4 * (j : ℝ) + 5 by ring]; field_simp [hne]
  · simp

/-- Exact `L²(-1, 1)` Dirichlet inner product. -/
theorem integral_shenEvenDeriv_mul (j k : ℕ) :
    ∫ y in (-1 : ℝ)..1, shenEvenDeriv j y * shenEvenDeriv k y = (shenDirichletQ j k : ℝ) := by
  rw [shenDirichletQ_def, ← integral_aeval_legendreListPoly_mul]
  congr 1; ext y; simp [legendreListPoly_shenEvenDerivCoeffs, shenEvenDeriv_def]

/-- Exact `L²(-1, 1)` mass inner product. -/
theorem integral_shenEvenFun_mul (j k : ℕ) :
    ∫ y in (-1 : ℝ)..1, shenEvenFun j y * shenEvenFun k y = (shenMassQ j k : ℝ) := by
  rw [shenMassQ_def, ← integral_aeval_legendreListPoly_mul]
  congr 1; ext y; simp [legendreListPoly_shenEvenCoeffs, shenEvenFun_def]

/-- Exact `L²(-1, 1)` `(1 - y^2)`-weighted Dirichlet inner product. -/
theorem integral_one_sub_sq_mul_shenEvenDeriv_mul (j k : ℕ) :
    ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) * shenEvenDeriv j y * shenEvenDeriv k y =
      (shenWeightedDirichletQ j k : ℝ) := by
  rw [shenWeightedDirichletQ_def, shenDirichletQ_def, ← integral_one_sub_sq_mul_legendreListPoly]
  congr 1; ext y; simp [legendreListPoly_shenEvenDerivCoeffs, shenEvenDeriv_def]

/-- Exact `L²(-1, 1)` `(1 - y^2)`-weighted mass inner product. -/
theorem integral_one_sub_sq_mul_shenEvenFun_mul (j k : ℕ) :
    ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) * shenEvenFun j y * shenEvenFun k y =
      (shenWeightedMassQ j k : ℝ) := by
  rw [shenWeightedMassQ_def, shenMassQ_def, ← integral_one_sub_sq_mul_legendreListPoly]
  congr 1; ext y; simp [legendreListPoly_shenEvenCoeffs, shenEvenFun_def]

/-- Exact `L²(-1, 1)` skew advection inner product. -/
theorem integral_id_mul_shenEvenDeriv_mul_shenEvenFun (j k : ℕ) :
    ∫ y in (-1 : ℝ)..1, y * shenEvenDeriv j y * shenEvenFun k y = (shenSkewQ j k : ℝ) := by
  rw [shenSkewQ_def, ← integral_aeval_legendreListPoly_mul]; congr 1; ext y
  simp [legendreListPoly_mulXList, legendreListPoly_shenEvenDerivCoeffs,
    legendreListPoly_shenEvenCoeffs, shenEvenDeriv_def, shenEvenFun_def]

theorem shenBiharmQ_comm (j k : ℕ) : shenBiharmQ j k = shenBiharmQ k j := by
  by_cases h : j = k
  · subst h; rfl
  · simp [shenBiharmQ_def, h, Ne.symm h]

theorem shenDirichletQ_comm (j k : ℕ) : shenDirichletQ j k = shenDirichletQ k j :=
  legendreListInner_comm _ _

theorem shenMassQ_comm (j k : ℕ) : shenMassQ j k = shenMassQ k j := legendreListInner_comm _ _

theorem shenWeightedDirichletQ_comm (j k : ℕ) :
    shenWeightedDirichletQ j k = shenWeightedDirichletQ k j := by
  rw [shenWeightedDirichletQ_def, shenWeightedDirichletQ_def, shenDirichletQ_comm,
    legendreListInner_comm]

theorem shenWeightedMassQ_comm (j k : ℕ) : shenWeightedMassQ j k = shenWeightedMassQ k j := by
  rw [shenWeightedMassQ_def, shenWeightedMassQ_def, shenMassQ_comm, legendreListInner_comm]

/-- Integration-by-parts skew identity `shenSkewQ j k + shenSkewQ k j = -shenMassQ j k`. -/
theorem shenSkewQ_add_swap (j k : ℕ) : shenSkewQ j k + shenSkewQ k j = -shenMassQ j k := by
  have hM : IntervalIntegrable (fun y : ℝ ↦ shenEvenFun j y * shenEvenFun k y) volume (-1) 1 :=
    intervalIntegrable_aeval_mul _ _
  have hS : ∀ a b : ℕ, IntervalIntegrable
      (fun y : ℝ ↦ y * shenEvenDeriv a y * shenEvenFun b y) volume (-1) 1 := fun a b ↦
    ((continuous_id.fun_mul (contDiff_shenEvenDeriv a).continuous).fun_mul
      (contDiff_shenEvenFun b).continuous).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ (((hasDerivAt_id y).fun_mul (hasDerivAt_shenEvenFun j y)).fun_mul
      (hasDerivAt_shenEvenFun k y)).congr_deriv (by simp only [id_eq]; ring))
    ((hM.add (hS j k)).add (hS k j))
  simp only [shenEvenFun_one, shenEvenFun_neg_one, mul_zero, sub_self] at hftc
  rw [intervalIntegral.integral_add (hM.add (hS j k)) (hS k j),
    intervalIntegral.integral_add hM (hS j k), integral_shenEvenFun_mul,
    integral_id_mul_shenEvenDeriv_mul_shenEvenFun,
    integral_id_mul_shenEvenDeriv_mul_shenEvenFun] at hftc
  exact Rat.cast_injective (α := ℝ) (by push_cast; linarith)

theorem shenBiharmQ_eq_zero_of_ne {j k : ℕ} (h : j ≠ k) : shenBiharmQ j k = 0 := by
  simp [shenBiharmQ_def, h]

theorem shenDirichletQ_eq_zero_of_one_lt_natAbs_sub {j k : ℕ}
    (h : 1 < Int.natAbs ((j : ℤ) - k)) : shenDirichletQ j k = 0 :=
  legendreListInner_eq_zero_of_disjoint fun _ hp _ hq ↦ by
    have := mem_shenEvenDerivCoeffs_bounds hp; have := mem_shenEvenDerivCoeffs_bounds hq; omega

theorem shenMassQ_eq_zero_of_two_lt_natAbs_sub {j k : ℕ}
    (h : 2 < Int.natAbs ((j : ℤ) - k)) : shenMassQ j k = 0 :=
  legendreListInner_eq_zero_of_disjoint fun _ hp _ hq ↦ by
    have := mem_shenEvenCoeffs_bounds hp; have := mem_shenEvenCoeffs_bounds hq; omega

theorem shenWeightedDirichletQ_eq_zero_of_two_lt_natAbs_sub {j k : ℕ}
    (h : 2 < Int.natAbs ((j : ℤ) - k)) : shenWeightedDirichletQ j k = 0 := by
  rw [shenWeightedDirichletQ_def, shenDirichletQ_eq_zero_of_one_lt_natAbs_sub (by omega),
    zero_sub, neg_eq_zero]
  refine legendreListInner_eq_zero_of_disjoint fun _ hp _ hq ↦ ?_
  rcases mem_legendreMulXList_bounds hp with ⟨_, hp0, _⟩
  rcases mem_legendreMulXList_bounds hq with ⟨_, hq0, _⟩
  have := mem_shenEvenDerivCoeffs_bounds hp0; have := mem_shenEvenDerivCoeffs_bounds hq0; omega

theorem shenWeightedMassQ_eq_zero_of_three_lt_natAbs_sub {j k : ℕ}
    (h : 3 < Int.natAbs ((j : ℤ) - k)) : shenWeightedMassQ j k = 0 := by
  rw [shenWeightedMassQ_def, shenMassQ_eq_zero_of_two_lt_natAbs_sub (by omega),
    zero_sub, neg_eq_zero]
  refine legendreListInner_eq_zero_of_disjoint fun _ hp _ hq ↦ ?_
  rcases mem_legendreMulXList_bounds hp with ⟨_, hp0, _⟩
  rcases mem_legendreMulXList_bounds hq with ⟨_, hq0, _⟩
  have := mem_shenEvenCoeffs_bounds hp0; have := mem_shenEvenCoeffs_bounds hq0; omega

theorem shenSkewQ_eq_zero_of_two_lt_natAbs_sub {j k : ℕ}
    (h : 2 < Int.natAbs ((j : ℤ) - k)) : shenSkewQ j k = 0 :=
  legendreListInner_eq_zero_of_disjoint fun _ hp _ hq ↦ by
    rcases mem_legendreMulXList_bounds hp with ⟨_, hp0, _⟩
    have := mem_shenEvenDerivCoeffs_bounds hp0; have := mem_shenEvenCoeffs_bounds hq; omega

theorem shenSkewQ_eq_zero_of_three_lt_natAbs_sub {j k : ℕ}
    (h : 3 < Int.natAbs ((j : ℤ) - k)) : shenSkewQ j k = 0 :=
  shenSkewQ_eq_zero_of_two_lt_natAbs_sub (by omega)

end BandedInnerProducts

/-! ### 3. Spectral Tail Norm Decay Bounds and `H²_{0,even}` Completeness -/

section TailBoundsAndCompleteness

/-- Spectral tail `H¹`-to-`H²` squared norm decay bound `4 / ((4M + 3)(4M + 5))`. -/
noncomputable def shenTailH1SqBound (M : ℕ) : ℝ :=
  4 / ((4 * (M : ℝ) + 3) * (4 * (M : ℝ) + 5))

theorem shenTailH1SqBound_def (M : ℕ) :
    shenTailH1SqBound M = 4 / ((4 * (M : ℝ) + 3) * (4 * (M : ℝ) + 5)) := rfl

/-- Spectral tail `L²`-to-`H²` squared norm decay bound for modes `k ≥ M`. -/
noncomputable def shenTailL2SqBound (M : ℕ) : ℝ :=
  3 * (2 / ((4 * (M : ℝ) + 1) * (4 * (M : ℝ) + 3) ^ 2) +
    8 * (4 * (M : ℝ) + 5) / ((4 * (M : ℝ) + 3) ^ 2 * (4 * (M : ℝ) + 7) ^ 2) +
    2 / ((4 * (M : ℝ) + 9) * (4 * (M : ℝ) + 7) ^ 2)) / (2 * (4 * (M : ℝ) + 5))

theorem shenTailL2SqBound_def (M : ℕ) :
    shenTailL2SqBound M =
      3 * (2 / ((4 * (M : ℝ) + 1) * (4 * (M : ℝ) + 3) ^ 2) +
        8 * (4 * (M : ℝ) + 5) / ((4 * (M : ℝ) + 3) ^ 2 * (4 * (M : ℝ) + 7) ^ 2) +
        2 / ((4 * (M : ℝ) + 9) * (4 * (M : ℝ) + 7) ^ 2)) / (2 * (4 * (M : ℝ) + 5)) := rfl

theorem shenTailH1SqBound_pos (M : ℕ) : 0 < shenTailH1SqBound M := by
  rw [shenTailH1SqBound_def]; positivity

theorem shenTailL2SqBound_pos (M : ℕ) : 0 < shenTailL2SqBound M := by
  rw [shenTailL2SqBound_def]; positivity

private lemma shenTailL2SqBound_eq_sum (M : ℕ) :
    shenTailL2SqBound M =
      3 / ((4 * (M : ℝ) + 5) * (4 * (M : ℝ) + 1) * (4 * (M : ℝ) + 3) ^ 2) +
      12 / ((4 * (M : ℝ) + 3) ^ 2 * (4 * (M : ℝ) + 7) ^ 2) +
      3 / ((4 * (M : ℝ) + 5) * (4 * (M : ℝ) + 9) * (4 * (M : ℝ) + 7) ^ 2) := by
  rw [shenTailL2SqBound_def]
  have h1 : (4 * (M : ℝ) + 1) ≠ 0 := by positivity
  have h3 : (4 * (M : ℝ) + 3) ≠ 0 := by positivity
  have h5 : (4 * (M : ℝ) + 5) ≠ 0 := by positivity
  have h7 : (4 * (M : ℝ) + 7) ≠ 0 := by positivity
  have h9 : (4 * (M : ℝ) + 9) ≠ 0 := by positivity
  field_simp [h1, h3, h5, h7, h9]; ring

theorem shenTailH1SqBound_antitone : Antitone shenTailH1SqBound := fun _ _ hmn ↦ by
  have : (_ : ℝ) ≤ _ := Nat.cast_le.mpr hmn
  rw [shenTailH1SqBound_def, shenTailH1SqBound_def]; gcongr

theorem shenTailL2SqBound_antitone : Antitone shenTailL2SqBound := fun _ _ hmn ↦ by
  have : (_ : ℝ) ≤ _ := Nat.cast_le.mpr hmn
  rw [shenTailL2SqBound_eq_sum, shenTailL2SqBound_eq_sum]; gcongr

private noncomputable def legendreMoment (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ y in (-1 : ℝ)..1, f y * (aeval y (legendre n) : ℂ)

private lemma jacobiMeasure_zero_zero : jacobiMeasure 0 0 = volume.restrict (Ioc (-1 : ℝ) 1) := by
  rw [jacobiMeasure_def, show (fun x : ℝ ↦ ENNReal.ofReal (jacobiWeight 0 0 x)) = 1 by
    ext x; simp [jacobiWeight_def], withDensity_one]

private lemma jacobiNormSq_zero_zero (n : ℕ) : jacobiNormSq 0 0 n = 2 / (2 * (n : ℝ) + 1) := by
  rw [jacobiNormSq_def, show (fun x : ℝ ↦ jacobiWeight 0 0 x * (jacobiPoly ℝ 0 0 n).eval x ^ 2) =
    fun x ↦ aeval x (legendre n) * aeval x (legendre n) by
    ext x; rw [jacobiWeight_def, aeval_legendre_eq_eval_jacobiPoly_real]; simp [sq],
    integral_aeval_legendre_mul_real, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma memLp_two_Ioc_of_continuousOn {f : ℝ → ℂ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Ioc (-1 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
    (hf.aestronglyMeasurable measurableSet_Icc)).congr <|
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ by simp [Ioc_subset_Icc_self hx]) C
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hC x (Ioc_subset_Icc_self hx))

private lemma reCLM_inner_self_toLp {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc (-1 : ℝ) 1))) :
    Complex.reCLM (inner ℂ (hf.toLp f) (hf.toLp f)) = ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 := by
  rw [MeasureTheory.L2.inner_def, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact integral_congr_ae <| hf.coeFn_toLp.mono fun x hF ↦ by
    dsimp only; rw [Complex.reCLM_apply, hF, RCLike.inner_apply, mul_comm,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]

private lemma hasSum_legendreMoment_sq {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc (-1 : ℝ) 1))) :
    HasSum (fun n : ℕ ↦ ((2 * (n : ℝ) + 1) / 2) * ‖legendreMoment f n‖ ^ 2)
      (∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2) := by
  have hα : (-1 : ℝ) < 0 := by norm_num
  let b := jacobiHilbertBasis ℂ hα hα
  have hfJ : MemLp f 2 (jacobiMeasure 0 0) := by rwa [jacobiMeasure_zero_zero]
  let F : Lp ℂ 2 (jacobiMeasure 0 0) := hfJ.toLp f
  have hterm (n : ℕ) : Complex.reCLM (inner ℂ F (b n) * inner ℂ (b n) F) =
      ((2 * (n : ℝ) + 1) / 2) * ‖legendreMoment f n‖ ^ 2 := by
    have hinner : inner ℂ (b n) F =
        ((Real.sqrt (2 / (2 * (n : ℝ) + 1)))⁻¹ : ℂ) * legendreMoment f n := by
      have hcongr : ∫ x, inner ℂ (b n x) (F x) ∂(jacobiMeasure 0 0) =
          ∫ x, ((Real.sqrt (2 / (2 * (n : ℝ) + 1)))⁻¹ : ℂ) *
            (f x * (aeval x (legendre n) : ℂ)) ∂(jacobiMeasure 0 0) :=
        integral_congr_ae <| (coeFn_jacobiHilbertBasis ℂ hα hα n).mp <| hfJ.coeFn_toLp.mono
          fun x hF hbn ↦ by
            dsimp only; rw [hbn, hF, RCLike.inner_apply]; dsimp only
            rw [orthonormalJacobiPoly_def, eval_mul, eval_C, jacobiNormSq_zero_zero,
              ← aeval_legendre_eq_eval_jacobiPoly_real]
            simp only [Complex.coe_algebraMap, map_mul, map_inv₀, Complex.conj_ofReal]; ring
      rw [MeasureTheory.L2.inner_def, hcongr, integral_const_mul, jacobiMeasure_zero_zero,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; rfl
    rw [Complex.reCLM_apply, ← inner_conj_symm (𝕜 := ℂ) F (b n),
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, ← Complex.sq_norm, hinner, norm_mul,
      mul_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / (2 * (n : ℝ) + 1)), inv_div]
  have hrhs : Complex.reCLM (inner ℂ F F) = ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 := by
    have hcongr : ∫ x, Complex.reCLM (inner ℂ (F x) (F x)) ∂(jacobiMeasure 0 0) =
        ∫ x, ‖f x‖ ^ 2 ∂(jacobiMeasure 0 0) :=
      integral_congr_ae <| hfJ.coeFn_toLp.mono fun x hF ↦ by
        dsimp only; rw [Complex.reCLM_apply, hF, RCLike.inner_apply, mul_comm,
          ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
    rw [MeasureTheory.L2.inner_def, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner F F),
      hcongr, jacobiMeasure_zero_zero,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simpa only [hterm, hrhs] using Complex.reCLM.hasSum (b.hasSum_inner_mul_inner F F)

private lemma hasSum_comp_of_eq_zero {g : ℕ → ℝ} {a : ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hg : HasSum g a)
    (h0 : ∀ n, n ∉ Set.range ι → g n = 0) : HasSum (fun k ↦ g (ι k)) a :=
  (hι.hasSum_iff h0).mpr hg

private lemma intervalIntegral_eq_zero_of_odd_Ioo {g : ℝ → ℂ}
    (hodd : ∀ y ∈ Ioo (-1 : ℝ) 1, g (-y) = -g y) : ∫ y in (-1 : ℝ)..1, g y = 0 := by
  have hcomp : ∫ y in (-1 : ℝ)..1, g (-y) = ∫ y in (-1 : ℝ)..1, g y := by simp
  have hneg : ∫ y in (-1 : ℝ)..1, g (-y) = -∫ y in (-1 : ℝ)..1, g y := by
    rw [← intervalIntegral.integral_neg,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo hodd
  exact (mul_eq_zero.mp (show (2 : ℂ) * ∫ y in (-1 : ℝ)..1, g y = 0 by
    linear_combination hneg - hcomp)).resolve_left two_ne_zero

private lemma legendreMoment_odd_eq_zero_of_even {f : ℝ → ℂ}
    (heven : ∀ y ∈ Ioo (-1 : ℝ) 1, f (-y) = f y) (m : ℕ) :
    legendreMoment f (2 * m + 1) = 0 :=
  intervalIntegral_eq_zero_of_odd_Ioo fun y hy ↦ by
    rw [heven y hy, aeval_neg_legendre, Odd.neg_one_pow (⟨m, rfl⟩ : Odd (2 * m + 1))]
    push_cast; ring

private lemma legendreMoment_even_eq_zero_of_odd {f : ℝ → ℂ}
    (hodd : ∀ y ∈ Ioo (-1 : ℝ) 1, f (-y) = -f y) (m : ℕ) :
    legendreMoment f (2 * m) = 0 :=
  intervalIntegral_eq_zero_of_odd_Ioo fun y hy ↦ by
    rw [hodd y hy, aeval_neg_legendre, Even.neg_one_pow (even_two_mul m)]; push_cast; ring

private lemma deriv_parity_Ioo {u u' : ℝ → ℂ} {s : ℂ}
    (hu' : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt u (u' y) y)
    (hpar : ∀ y ∈ Ioo (-1 : ℝ) 1, u (-y) = s * u y) :
    ∀ y ∈ Ioo (-1 : ℝ) 1, u' (-y) = -s * u' y := fun y hy ↦ by
  have hcomp : HasDerivAt (fun x : ℝ ↦ u (-x)) (-u' (-y)) y := by
    have h := (hu' (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).scomp y (hasDerivAt_neg y)
    simpa only [Function.comp_def, neg_smul, one_smul] using h
  have heq : (fun x : ℝ ↦ u (-x)) =ᶠ[𝓝 y] fun x ↦ s * u x :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) hpar
  have hsame := (hcomp.congr_of_eventuallyEq heq.symm).unique ((hu' y hy).const_mul s)
  linear_combination -hsame

private lemma intervalIntegrable_mul_poly {f : ℝ → ℂ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (p : ℚ[X]) : IntervalIntegrable (fun y : ℝ ↦ f y * (aeval y p : ℂ)) volume (-1) 1 :=
  (hf.fun_mul (Complex.continuous_ofReal.comp
    (continuous_aeval_rat p)).continuousOn).intervalIntegrable_of_Icc (by norm_num)

private lemma legendreMoment_succ_ibp {f f' : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Icc (-1 : ℝ) 1)) (hf'_cont : ContinuousOn f' (Icc (-1 : ℝ) 1))
    (hf' : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' y) y) (n : ℕ) :
    legendreMoment f (n + 1) =
      (legendreMoment f' n - legendreMoment f' (n + 2)) / (2 * (n : ℂ) + 3) := by
  let p : ℚ[X] := legendre (n + 2) - legendre n
  let p' : ℚ[X] := C (2 * (n : ℚ) + 3) * legendre (n + 1)
  have hp' : derivative p = p' := by
    dsimp [p, p']; rw [derivative_sub, derivative_legendre_add_two_sub_derivative_legendre]
  have hp_c : ContinuousOn (fun y : ℝ ↦ (aeval y p : ℂ)) (Icc (-1 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp (continuous_aeval_rat p)).continuousOn
  have hint1 := intervalIntegrable_mul_poly hf'_cont p
  have hint2 := intervalIntegrable_mul_poly hf_cont p'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    (hf_cont.fun_mul hp_c)
    (fun y hy ↦ (hf' y hy).fun_mul
      (by simpa only [hp'] using (hasDerivAt_aeval_rat p y).ofReal_comp)) (hint1.add hint2)
  have hpm1 : (aeval (-1 : ℝ) p : ℂ) = 0 := by
    simp only [p, map_sub, aeval_neg_one_legendre, pow_add, pow_two, neg_mul, one_mul, neg_neg,
      mul_one, sub_self, Complex.ofReal_zero]
  rw [show (aeval (1 : ℝ) p : ℂ) = 0 by simp [p], hpm1, mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_add hint1 hint2,
    show ∫ y in (-1 : ℝ)..1, f' y * (aeval y p : ℂ) =
        legendreMoment f' (n + 2) - legendreMoment f' n by
      rw [show (fun y : ℝ ↦ f' y * (aeval y p : ℂ)) = fun y ↦
          f' y * (aeval y (legendre (n + 2)) : ℂ) - f' y * (aeval y (legendre n) : ℂ) by
        ext y; simp only [p, map_sub, Complex.ofReal_sub]; ring,
        intervalIntegral.integral_sub (intervalIntegrable_mul_poly hf'_cont _)
          (intervalIntegrable_mul_poly hf'_cont _)]; rfl,
    show ∫ y in (-1 : ℝ)..1, f y * (aeval y p' : ℂ) =
        (2 * (n : ℂ) + 3) * legendreMoment f (n + 1) by
      rw [show (fun y : ℝ ↦ f y * (aeval y p' : ℂ)) = fun y ↦
          (2 * (n : ℂ) + 3) * (f y * (aeval y (legendre (n + 1)) : ℂ)) by
        ext y; simp only [p', map_mul, aeval_C, eq_ratCast, Rat.cast_add, Rat.cast_mul,
          Rat.cast_ofNat, Rat.cast_natCast, Complex.ofReal_mul, Complex.ofReal_add,
          Complex.ofReal_ofNat, Complex.ofReal_natCast]; ring,
        intervalIntegral.integral_const_mul]; rfl] at hftc
  rw [eq_div_iff (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 3).ne')]
  linear_combination hftc

private lemma legendreMoment_zero_ibp {f f' : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Icc (-1 : ℝ) 1)) (hf'_cont : ContinuousOn f' (Icc (-1 : ℝ) 1))
    (hf' : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' y) y) (hf1 : f 1 = 0) (hfm1 : f (-1) = 0) :
    legendreMoment f 0 = -legendreMoment f' 1 := by
  have hint1 : IntervalIntegrable (fun y : ℝ ↦ f' y * (y : ℂ)) volume (-1) 1 := by
    simpa using intervalIntegrable_mul_poly hf'_cont X
  have hint2 : IntervalIntegrable f volume (-1) 1 := hf_cont.intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    (hf_cont.fun_mul Complex.continuous_ofReal.continuousOn)
    (fun y hy ↦ by simpa using (hf' y hy).fun_mul (hasDerivAt_id y).ofReal_comp) (hint1.add hint2)
  rw [hf1, hfm1, zero_mul, zero_mul, sub_self, intervalIntegral.integral_add hint1 hint2] at hftc
  rw [show legendreMoment f 0 = ∫ y in (-1 : ℝ)..1, f y by simp [legendreMoment],
    show legendreMoment f' 1 = ∫ y in (-1 : ℝ)..1, f' y * (y : ℂ) by simp [legendreMoment]]
  linear_combination hftc

private lemma even_clamped_deriv_props {u u' u'' : ℝ → ℂ}
    (hu'_cont : ContinuousOn u' (Icc (-1 : ℝ) 1)) (hu''_cont : ContinuousOn u'' (Icc (-1 : ℝ) 1))
    (hu' : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt u (u' y) y)
    (hu'' : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt u' (u'' y) y)
    (heven : ∀ y ∈ Icc (-1 : ℝ) 1, u (-y) = u y) (hu'1 : u' 1 = 0) (hu'm1 : u' (-1) = 0) :
    (∀ y ∈ Ioo (-1 : ℝ) 1, u' (-y) = -u' y) ∧ (∀ y ∈ Ioo (-1 : ℝ) 1, u'' (-y) = u'' y) ∧
    legendreMoment u'' 0 = 0 ∧
      HasSum (fun k : ℕ ↦ ((4 * (k : ℝ) + 5) / 2) * ‖legendreMoment u'' (2 * k + 2)‖ ^ 2)
        (∫ y in (-1 : ℝ)..1, ‖u'' y‖ ^ 2) := by
  have hu'_odd1 : ∀ y ∈ Ioo (-1 : ℝ) 1, u' (-y) = -1 * u' y :=
    deriv_parity_Ioo (s := 1) hu' fun y hy ↦ by simpa using heven y (Ioo_subset_Icc_self hy)
  have hu'_odd : ∀ y ∈ Ioo (-1 : ℝ) 1, u' (-y) = -u' y := fun y hy ↦ by simpa using hu'_odd1 y hy
  have hu''_even : ∀ y ∈ Ioo (-1 : ℝ) 1, u'' (-y) = u'' y := fun y hy ↦ by
    simpa using deriv_parity_Ioo (s := -1) hu'' hu'_odd1 y hy
  have hmom0 : legendreMoment u'' 0 = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
      hu'_cont hu'' (hu''_cont.intervalIntegrable_of_Icc (by norm_num))
    simpa [legendreMoment, hu'1, hu'm1] using hftc
  refine ⟨hu'_odd, hu''_even, hmom0, ?_⟩
  have h := hasSum_comp_of_eq_zero (ι := fun k ↦ 2 * k + 2)
    (fun _ _ h ↦ by dsimp only at h; omega)
    (hasSum_legendreMoment_sq (memLp_two_Ioc_of_continuousOn hu''_cont)) fun n hn ↦ by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · cases m with
        | zero => simp [hmom0]
        | succ k => exact absurd ⟨k, by dsimp only; omega⟩ hn
      · simp [legendreMoment_odd_eq_zero_of_even hu''_even m]
  rw [show (fun k : ℕ ↦ ((4 * (k : ℝ) + 5) / 2) * ‖legendreMoment u'' (2 * k + 2)‖ ^ 2) =
    fun k ↦ ((2 * ((2 * k + 2 : ℕ) : ℝ) + 1) / 2) * ‖legendreMoment u'' (2 * k + 2)‖ ^ 2 by
    ext k; push_cast; ring]
  exact h

private lemma sum_range_shift_le (d : ℕ) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (N : ℕ) :
    ∑ m ∈ Finset.range N, (if m < d then 0 else f (m - d)) ≤ ∑ k ∈ Finset.range N, f k := by
  induction d generalizing N with
  | zero => simp
  | succ d ih =>
    cases N with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.zero_lt_succ, ↓reduceIte, add_zero, Nat.succ_lt_succ_iff,
        Nat.succ_sub_succ_eq_sub]
      exact (ih n).trans (le_add_of_nonneg_right (hf n))

private lemma le_mul_of_hasSum_range_bound {a b : ℕ → ℝ} {I J C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ k, 0 ≤ b k) (ha_sum : HasSum a I) (hb_sum : HasSum b J)
    (hN : ∀ N : ℕ, ∑ m ∈ Finset.range N, a m ≤ ∑ k ∈ Finset.range N, C * b k) : I ≤ C * J :=
  le_of_tendsto ha_sum.tendsto_sum_nat <| Filter.Eventually.of_forall fun N ↦ calc
    ∑ m ∈ Finset.range N, a m ≤ ∑ k ∈ Finset.range N, C * b k := hN N
    _ = C * ∑ k ∈ Finset.range N, b k := (Finset.mul_sum ..).symm
    _ ≤ C * J := mul_le_mul_of_nonneg_left
      ((hb_sum.summable.sum_le_tsum (Finset.range N) fun k _ ↦ hb k).trans_eq hb_sum.tsum_eq) hC

private lemma norm_sq_add_three_le (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h1 : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
    (norm_add_le (x + y) z).trans (by gcongr; exact norm_add_le x y)
  have := norm_nonneg (x + y + z)
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖z‖ - ‖x‖)]

/-- **Spectral tail `H¹` norm decay bound for even clamped `C²([-1, 1]; ℂ)` functions**:
if `u` is even on `[-1, 1]` with `u(±1) = u'(±1) = 0` and `u''` is `L²`-orthogonal to
`P_2, P_4, ..., P_{2M}`, then
`∫_{-1}^1 ‖u'(y)‖² dy ≤ shenTailH1SqBound M * ∫_{-1}^1 ‖u''(y)‖² dy`. -/
theorem integral_norm_sq_deriv_le_of_even_clamped_orth (M : ℕ) {u u' u'' : ℝ → ℂ}
    (hu'_cont : ContinuousOn u' (Icc (-1 : ℝ) 1)) (hu''_cont : ContinuousOn u'' (Icc (-1 : ℝ) 1))
    (hu' : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt u (u' y) y)
    (hu'' : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt u' (u'' y) y)
    (heven : ∀ y ∈ Icc (-1 : ℝ) 1, u (-y) = u y) (hu'1 : u' 1 = 0) (hu'm1 : u' (-1) = 0)
    (horth : ∀ k < M, ∫ y in (-1 : ℝ)..1, u'' y * (aeval y (legendre (2 * k + 2)) : ℂ) = 0) :
    ∫ y in (-1 : ℝ)..1, ‖u' y‖ ^ 2 ≤
      shenTailH1SqBound M * ∫ y in (-1 : ℝ)..1, ‖u'' y‖ ^ 2 := by
  obtain ⟨hu'_odd, _, hmom0, hsum_u''⟩ :=
    even_clamped_deriv_props hu'_cont hu''_cont hu' hu'' heven hu'1 hu'm1
  have hsum_u' : HasSum (fun m : ℕ ↦ ((4 * (m : ℝ) + 3) / 2) * ‖legendreMoment u' (2 * m + 1)‖ ^ 2)
      (∫ y in (-1 : ℝ)..1, ‖u' y‖ ^ 2) := by
    have h := hasSum_comp_of_eq_zero (ι := fun m ↦ 2 * m + 1)
      (fun _ _ h ↦ by dsimp only at h; omega)
      (hasSum_legendreMoment_sq (memLp_two_Ioc_of_continuousOn hu'_cont)) fun n hn ↦ by
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · simp [legendreMoment_even_eq_zero_of_odd hu'_odd m]
        · exact absurd ⟨m, rfl⟩ hn
    rw [show (fun m : ℕ ↦ ((4 * (m : ℝ) + 3) / 2) * ‖legendreMoment u' (2 * m + 1)‖ ^ 2) =
      fun m ↦ ((2 * ((2 * m + 1 : ℕ) : ℝ) + 1) / 2) * ‖legendreMoment u' (2 * m + 1)‖ ^ 2 by
      ext m; push_cast; ring]
    exact h
  let b : ℕ → ℂ := fun k ↦ legendreMoment u'' (2 * k + 2)
  have hterm_le (m : ℕ) : ((4 * (m : ℝ) + 3) / 2) * ‖legendreMoment u' (2 * m + 1)‖ ^ 2 ≤
      (if m < 1 then 0 else ‖b (m - 1)‖ ^ 2 / (4 * ((m - 1 : ℕ) : ℝ) + 7)) +
        ‖b m‖ ^ 2 / (4 * (m : ℝ) + 3) := by
    have hden_pos : (0 : ℝ) < 4 * (m : ℝ) + 3 := by positivity
    rw [legendreMoment_succ_ibp hu'_cont hu''_cont hu'' (2 * m),
      show (2 * ((2 * m : ℕ) : ℂ) + 3) = ((4 * (m : ℝ) + 3 : ℝ) : ℂ) by push_cast; ring,
      norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le, div_pow,
      show ((4 * (m : ℝ) + 3) / 2) * (‖legendreMoment u'' (2 * m) -
        legendreMoment u'' (2 * m + 2)‖ ^ 2 / (4 * (m : ℝ) + 3) ^ 2) =
        ‖legendreMoment u'' (2 * m) - legendreMoment u'' (2 * m + 2)‖ ^ 2 /
          (2 * (4 * (m : ℝ) + 3)) by field_simp [hden_pos.ne']]
    cases m with
    | zero =>
      simp only [mul_zero, hmom0, zero_sub, norm_neg, Nat.zero_lt_one, ↓reduceIte, zero_add,
        Nat.cast_zero]; dsimp [b]; nlinarith [sq_nonneg ‖b 0‖]
    | succ k =>
      simp only [Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le k)), ↓reduceIte,
        Nat.add_sub_cancel]
      rw [show 2 * (k + 1) = 2 * k + 2 by omega,
        show 4 * ((k + 1 : ℕ) : ℝ) + 3 = 4 * (k : ℝ) + 7 by push_cast; ring]
      have hsub : ‖b k - b (k + 1)‖ ^ 2 ≤ 2 * ‖b k‖ ^ 2 + 2 * ‖b (k + 1)‖ ^ 2 := by
        have := norm_sub_le (b k) (b (k + 1)); have := norm_nonneg (b k - b (k + 1))
        nlinarith [sq_nonneg (‖b k‖ - ‖b (k + 1)‖)]
      have h7 : (4 * (k : ℝ) + 7) ≠ 0 := by positivity
      calc
        _ ≤ (2 * ‖b k‖ ^ 2 + 2 * ‖b (k + 1)‖ ^ 2) / (2 * (4 * (k : ℝ) + 7)) :=
              div_le_div_of_nonneg_right hsub (by positivity)
        _ = _ := by field_simp [h7]
  refine le_mul_of_hasSum_range_bound (shenTailH1SqBound_pos M).le (fun _ ↦ by positivity)
    hsum_u' hsum_u'' fun N ↦ ?_
  calc
    _ ≤ _ := Finset.sum_le_sum fun m _ ↦ hterm_le m
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (sum_range_shift_le 1 (fun k ↦ ‖b k‖ ^ 2 / (4 * (k : ℝ) + 7))
          (fun _ ↦ by positivity) N) le_rfl
    _ = ∑ k ∈ Finset.range N, (‖b k‖ ^ 2 / (4 * (k : ℝ) + 7) + ‖b k‖ ^ 2 / (4 * (k : ℝ) + 3)) :=
          Finset.sum_add_distrib.symm
    _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by
          by_cases hk : k < M
          · have hb0 : legendreMoment u'' (2 * k + 2) = 0 := horth k hk; simp [b, hb0]
          · have h3 : (4 * (k : ℝ) + 3) ≠ 0 := by positivity
            have h7 : (4 * (k : ℝ) + 7) ≠ 0 := by positivity
            rw [show ‖b k‖ ^ 2 / (4 * (k : ℝ) + 7) + ‖b k‖ ^ 2 / (4 * (k : ℝ) + 3) =
              (4 / ((4 * (k : ℝ) + 3) * (4 * (k : ℝ) + 7))) *
                (((4 * (k : ℝ) + 5) / 2) * ‖b k‖ ^ 2) by field_simp [h3, h7]; ring]
            exact mul_le_mul_of_nonneg_right ((by rw [shenTailH1SqBound_def]; gcongr; linarith :
              4 / ((4 * (k : ℝ) + 3) * (4 * (k : ℝ) + 7)) ≤ shenTailH1SqBound k).trans
                (shenTailH1SqBound_antitone (Nat.le_of_not_lt hk))) (by positivity)

/-- **Spectral tail `L²` norm decay bound for even clamped `C²([-1, 1]; ℂ)` functions**:
if `u` is even on `[-1, 1]` with `u(±1) = u'(±1) = 0` and `u''` is `L²`-orthogonal to
`P_2, P_4, ..., P_{2M}`, then
`∫_{-1}^1 ‖u(y)‖² dy ≤ shenTailL2SqBound M * ∫_{-1}^1 ‖u''(y)‖² dy`. -/
theorem integral_norm_sq_le_of_even_clamped_orth (M : ℕ) {u u' u'' : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Icc (-1 : ℝ) 1)) (hu'_cont : ContinuousOn u' (Icc (-1 : ℝ) 1))
    (hu''_cont : ContinuousOn u'' (Icc (-1 : ℝ) 1))
    (hu' : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt u (u' y) y)
    (hu'' : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt u' (u'' y) y)
    (heven : ∀ y ∈ Icc (-1 : ℝ) 1, u (-y) = u y)
    (hu1 : u 1 = 0) (hum1 : u (-1) = 0) (hu'1 : u' 1 = 0) (hu'm1 : u' (-1) = 0)
    (horth : ∀ k < M, ∫ y in (-1 : ℝ)..1, u'' y * (aeval y (legendre (2 * k + 2)) : ℂ) = 0) :
    ∫ y in (-1 : ℝ)..1, ‖u y‖ ^ 2 ≤
      shenTailL2SqBound M * ∫ y in (-1 : ℝ)..1, ‖u'' y‖ ^ 2 := by
  obtain ⟨_, _, hmom0, hsum_u''⟩ :=
    even_clamped_deriv_props hu'_cont hu''_cont hu' hu'' heven hu'1 hu'm1
  have hsum_u : HasSum (fun m : ℕ ↦ ((4 * (m : ℝ) + 1) / 2) * ‖legendreMoment u (2 * m)‖ ^ 2)
      (∫ y in (-1 : ℝ)..1, ‖u y‖ ^ 2) := by
    have h := hasSum_comp_of_eq_zero (ι := fun m ↦ 2 * m)
      (fun _ _ h ↦ by dsimp only at h; omega)
      (hasSum_legendreMoment_sq (memLp_two_Ioc_of_continuousOn hu_cont)) fun n hn ↦ by
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · exact absurd ⟨m, rfl⟩ hn
        · simp [legendreMoment_odd_eq_zero_of_even (fun y hy ↦ heven y (Ioo_subset_Icc_self hy)) m]
    rw [show (fun m : ℕ ↦ ((4 * (m : ℝ) + 1) / 2) * ‖legendreMoment u (2 * m)‖ ^ 2) =
      fun m ↦ ((2 * ((2 * m : ℕ) : ℝ) + 1) / 2) * ‖legendreMoment u (2 * m)‖ ^ 2 by
      ext m; push_cast; ring]
    exact h
  let b : ℕ → ℂ := fun k ↦ legendreMoment u'' (2 * k + 2)
  let f2 (k : ℕ) : ℝ := 3 / (2 * (4 * (k : ℝ) + 9) * (4 * (k : ℝ) + 7) ^ 2) * ‖b k‖ ^ 2
  let f1 (k : ℕ) : ℝ :=
    6 * (4 * (k : ℝ) + 5) / ((4 * (k : ℝ) + 3) ^ 2 * (4 * (k : ℝ) + 7) ^ 2) * ‖b k‖ ^ 2
  let f0 (k : ℕ) : ℝ := 3 / (2 * (4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3) ^ 2) * ‖b k‖ ^ 2
  have hterm_le (m : ℕ) : ((4 * (m : ℝ) + 1) / 2) * ‖legendreMoment u (2 * m)‖ ^ 2 ≤
      (if m < 2 then 0 else f2 (m - 2)) + (if m < 1 then 0 else f1 (m - 1)) + f0 m := by
    cases m with
    | zero =>
      have hu0 := legendreMoment_zero_ibp hu_cont hu'_cont hu' hu1 hum1
      have hu'1_ibp := legendreMoment_succ_ibp hu'_cont hu''_cont hu'' 0
      simp only [mul_zero, Nat.cast_zero, zero_add, hmom0, zero_sub] at hu'1_ibp
      rw [mul_zero, show legendreMoment u 0 = b 0 / 3 by rw [hu0, hu'1_ibp]; ring, norm_div]
      simp only [show (0 : ℕ) < 2 by omega, show (0 : ℕ) < 1 by omega, ↓reduceIte, zero_add,
        f0, Nat.cast_zero, Complex.norm_ofNat]
      nlinarith [sq_nonneg ‖b 0‖]
    | succ m' =>
      have h1p : (0 : ℝ) < 4 * (m' : ℝ) + 5 := by positivity
      have h3p : (0 : ℝ) < 4 * (m' : ℝ) + 3 := by positivity
      have h7p : (0 : ℝ) < 4 * (m' : ℝ) + 7 := by positivity
      let z0 : ℂ := if m' = 0 then 0 else b (m' - 1)
      have hz0 : legendreMoment u'' (2 * m') = z0 := by
        cases m' with
        | zero => simp [z0, hmom0]
        | succ k => simp [z0, show 2 * (k + 1) = 2 * k + 2 by omega, b]
      have hval : legendreMoment u (2 * (m' + 1)) = (z0 / (4 * (m' : ℂ) + 3) +
          (-(2 * (4 * (m' : ℂ) + 5) / ((4 * (m' : ℂ) + 3) * (4 * (m' : ℂ) + 7))) * b m') +
          b (m' + 1) / (4 * (m' : ℂ) + 7)) / (4 * (m' : ℂ) + 5) := by
        rw [show 2 * (m' + 1) = (2 * m' + 1) + 1 by omega,
          legendreMoment_succ_ibp hu_cont hu'_cont hu' (2 * m' + 1),
          show 2 * m' + 1 + 2 = (2 * m' + 2) + 1 by omega,
          legendreMoment_succ_ibp hu'_cont hu''_cont hu'' (2 * m'),
          legendreMoment_succ_ibp hu'_cont hu''_cont hu'' (2 * m' + 2),
          hz0, show 2 * m' + 2 + 2 = 2 * (m' + 1) + 2 by omega]
        change ((z0 - b m') / (2 * ((2 * m' : ℕ) : ℂ) + 3) -
            (b m' - b (m' + 1)) / (2 * ((2 * m' + 2 : ℕ) : ℂ) + 3)) /
            (2 * ((2 * m' + 1 : ℕ) : ℂ) + 3) = _
        rw [show 2 * ((2 * m' : ℕ) : ℂ) + 3 = 4 * (m' : ℂ) + 3 by push_cast; ring,
          show 2 * ((2 * m' + 2 : ℕ) : ℂ) + 3 = 4 * (m' : ℂ) + 7 by push_cast; ring,
          show 2 * ((2 * m' + 1 : ℕ) : ℂ) + 3 = 4 * (m' : ℂ) + 5 by push_cast; ring]
        have h1c : (4 * (m' : ℂ) + 5) ≠ 0 := by exact_mod_cast h1p.ne'
        have h3c : (4 * (m' : ℂ) + 3) ≠ 0 := by exact_mod_cast h3p.ne'
        have h7c : (4 * (m' : ℂ) + 7) ≠ 0 := by exact_mod_cast h7p.ne'
        field_simp [h1c, h3c, h7c]; ring
      have hcn (r : ℝ) (hr : 0 < r) : ‖(r : ℂ)‖ = r := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
      have hc1 : ‖(4 * (m' : ℂ) + 5)‖ = 4 * (m' : ℝ) + 5 := by simpa using hcn _ h1p
      have hc3 : ‖(4 * (m' : ℂ) + 3)‖ = 4 * (m' : ℝ) + 3 := by simpa using hcn _ h3p
      have hc7 : ‖(4 * (m' : ℂ) + 7)‖ = 4 * (m' : ℝ) + 7 := by simpa using hcn _ h7p
      have h3 := norm_sq_add_three_le (z0 / (4 * (m' : ℂ) + 3))
        (-(2 * (4 * (m' : ℂ) + 5) / ((4 * (m' : ℂ) + 3) * (4 * (m' : ℂ) + 7))) * b m')
        (b (m' + 1) / (4 * (m' : ℂ) + 7))
      simp only [norm_mul, norm_neg, norm_div, Complex.norm_ofNat, hc1, hc3, hc7,
        div_pow, mul_pow] at h3
      have hz0_term : 3 / (2 * (4 * (m' : ℝ) + 5) * (4 * (m' : ℝ) + 3) ^ 2) * ‖z0‖ ^ 2 =
          if m' + 1 < 2 then 0 else f2 (m' + 1 - 2) := by
        cases m' with
        | zero => simp [z0]
        | succ k =>
          simp only [z0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, show ¬(k + 1 + 1 < 2) by omega, f2]
          congr 1; push_cast; ring
      rw [hval, norm_div, hc1, div_pow,
        show 4 * ((m' + 1 : ℕ) : ℝ) + 1 = 4 * (m' : ℝ) + 5 by push_cast; ring, ← hz0_term,
        show (if m' + 1 < 1 then 0 else f1 (m' + 1 - 1)) = 6 * (4 * (m' : ℝ) + 5) /
          ((4 * (m' : ℝ) + 3) ^ 2 * (4 * (m' : ℝ) + 7) ^ 2) * ‖b m'‖ ^ 2 by simp [f1],
        show f0 (m' + 1) = 3 / (2 * (4 * (m' : ℝ) + 5) * (4 * (m' : ℝ) + 7) ^ 2) *
          ‖b (m' + 1)‖ ^ 2 by dsimp [f0]; congr 1; push_cast; ring]
      calc
        _ ≤ ((4 * (m' : ℝ) + 5) / 2) * ((3 * (‖z0‖ ^ 2 / (4 * (m' : ℝ) + 3) ^ 2 +
              2 ^ 2 * (4 * (m' : ℝ) + 5) ^ 2 / ((4 * (m' : ℝ) + 3) ^ 2 * (4 * (m' : ℝ) + 7) ^ 2) *
                ‖b m'‖ ^ 2 + ‖b (m' + 1)‖ ^ 2 / (4 * (m' : ℝ) + 7) ^ 2)) /
              (4 * (m' : ℝ) + 5) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (by positivity)) (by positivity)
        _ = _ := by field_simp [h1p.ne', h3p.ne', h7p.ne']; ring
  refine le_mul_of_hasSum_range_bound (shenTailL2SqBound_pos M).le (fun _ ↦ by positivity)
    hsum_u hsum_u'' fun N ↦ ?_
  calc
    _ ≤ _ := Finset.sum_le_sum fun m _ ↦ hterm_le m
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add (add_le_add (sum_range_shift_le 2 f2 (fun _ ↦ by positivity) N)
          (sum_range_shift_le 1 f1 (fun _ ↦ by positivity) N)) le_rfl
    _ = ∑ k ∈ Finset.range N, (f2 k + f1 k + f0 k) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by
          by_cases hk : k < M
          · have hb0 : legendreMoment u'' (2 * k + 2) = 0 := horth k hk; simp [f2, f1, f0, b, hb0]
          · have h1 : (4 * (k : ℝ) + 1) ≠ 0 := by positivity
            have h3 : (4 * (k : ℝ) + 3) ≠ 0 := by positivity
            have h5 : (4 * (k : ℝ) + 5) ≠ 0 := by positivity
            have h7 : (4 * (k : ℝ) + 7) ≠ 0 := by positivity
            have h9 : (4 * (k : ℝ) + 9) ≠ 0 := by positivity
            rw [show f2 k + f1 k + f0 k =
                shenTailL2SqBound k * (((4 * (k : ℝ) + 5) / 2) * ‖b k‖ ^ 2) by
              dsimp [f2, f1, f0]; rw [shenTailL2SqBound_eq_sum]
              field_simp [h1, h3, h5, h7, h9]; ring]
            exact mul_le_mul_of_nonneg_right (shenTailL2SqBound_antitone (Nat.le_of_not_lt hk))
              (by positivity)

/-- **Spectral tail skew-advection bound for even clamped `C²([-1, 1]; ℂ)` functions**. -/
theorem norm_integral_id_mul_deriv_mul_star_le_of_even_clamped_orth (M : ℕ) {u u' u'' : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Icc (-1 : ℝ) 1)) (hu'_cont : ContinuousOn u' (Icc (-1 : ℝ) 1))
    (hu''_cont : ContinuousOn u'' (Icc (-1 : ℝ) 1))
    (hu' : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt u (u' y) y)
    (hu'' : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt u' (u'' y) y)
    (heven : ∀ y ∈ Icc (-1 : ℝ) 1, u (-y) = u y)
    (hu1 : u 1 = 0) (hum1 : u (-1) = 0) (hu'1 : u' 1 = 0) (hu'm1 : u' (-1) = 0)
    (horth : ∀ k < M, ∫ y in (-1 : ℝ)..1, u'' y * (aeval y (legendre (2 * k + 2)) : ℂ) = 0) :
    ‖∫ y in (-1 : ℝ)..1, (y : ℂ) * u' y * star (u y)‖ ≤
      Real.sqrt (shenTailH1SqBound M) * Real.sqrt (shenTailL2SqBound M) *
        ∫ y in (-1 : ℝ)..1, ‖u'' y‖ ^ 2 := by
  have hH1 := integral_norm_sq_deriv_le_of_even_clamped_orth M hu'_cont hu''_cont
    hu' hu'' heven hu'1 hu'm1 horth
  have hL2 := integral_norm_sq_le_of_even_clamped_orth M hu_cont hu'_cont hu''_cont
    hu' hu'' heven hu1 hum1 hu'1 hu'm1 horth
  have hI'' : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖u'' y‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ sq_nonneg _
  have hU_mem := memLp_two_Ioc_of_continuousOn hu_cont
  have hV_mem := memLp_two_Ioc_of_continuousOn
    (Complex.continuous_ofReal.continuousOn.fun_mul hu'_cont)
  let U := hU_mem.toLp u
  let V := hV_mem.toLp (fun y : ℝ ↦ (y : ℂ) * u' y)
  have hinner : inner ℂ U V = ∫ y in (-1 : ℝ)..1, (y : ℂ) * u' y * star (u y) := by
    rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact integral_congr_ae <| hU_mem.coeFn_toLp.mp <| hV_mem.coeFn_toLp.mono fun y hVy hUy ↦ by
      dsimp only; rw [hUy, hVy, RCLike.inner_apply]; simp
  have hnorm (f : ℝ → ℂ) (hf : MemLp f 2 (volume.restrict (Ioc (-1 : ℝ) 1))) :
      ‖hf.toLp f‖ = Real.sqrt (∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2) := by
    rw [← reCLM_inner_self_toLp hf, Complex.reCLM_apply,
      show (inner ℂ (hf.toLp f) (hf.toLp f)).re = ‖hf.toLp f‖ ^ 2 from
        inner_self_eq_norm_sq (𝕜 := ℂ) _, Real.sqrt_sq (norm_nonneg _)]
  have hV_le : ∫ y in (-1 : ℝ)..1, ‖(y : ℂ) * u' y‖ ^ 2 ≤ ∫ y in (-1 : ℝ)..1, ‖u' y‖ ^ 2 :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((Complex.continuous_ofReal.continuousOn.fun_mul hu'_cont).norm.pow 2
        |>.intervalIntegrable_of_Icc (by norm_num))
      ((hu'_cont.norm.pow 2).intervalIntegrable_of_Icc (by norm_num)) fun y hy ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        have h1 : |y| ^ 2 ≤ 1 := by nlinarith [abs_nonneg y, abs_le.mpr hy]
        nlinarith [sq_nonneg ‖u' y‖]
  calc
    ‖∫ y in (-1 : ℝ)..1, (y : ℂ) * u' y * star (u y)‖ = ‖inner ℂ U V‖ := by rw [hinner]
    _ ≤ ‖U‖ * ‖V‖ := norm_inner_le_norm U V
    _ = Real.sqrt (∫ y in (-1 : ℝ)..1, ‖u y‖ ^ 2) *
          Real.sqrt (∫ y in (-1 : ℝ)..1, ‖(y : ℂ) * u' y‖ ^ 2) := by
          rw [hnorm _ hU_mem, hnorm _ hV_mem]
    _ ≤ Real.sqrt (shenTailL2SqBound M * ∫ y in (-1 : ℝ)..1, ‖u'' y‖ ^ 2) *
          Real.sqrt (shenTailH1SqBound M * ∫ y in (-1 : ℝ)..1, ‖u'' y‖ ^ 2) := by
          gcongr; exact hV_le.trans hH1
    _ = Real.sqrt (shenTailH1SqBound M) * Real.sqrt (shenTailL2SqBound M) *
          ∫ y in (-1 : ℝ)..1, ‖u'' y‖ ^ 2 := by
          rw [Real.sqrt_mul (shenTailL2SqBound_pos M).le,
            Real.sqrt_mul (shenTailH1SqBound_pos M).le, mul_mul_mul_comm, Real.mul_self_sqrt hI'',
            mul_comm (Real.sqrt (shenTailL2SqBound M))]

/-- Exact Parseval identity for the second derivative of a finite complex Shen expansion:
`∫_{-1}^1 ‖∑ k ∈ s, c k * ẽ_k''(y)‖² dy = ∑ k ∈ s, 2 (4k + 5) ‖c k‖²`. -/
theorem integral_norm_sq_sum_shenEvenDeriv2 (s : Finset ℕ) (c : ℕ → ℂ) :
    ∫ y in (-1 : ℝ)..1, ‖∑ k ∈ s, c k * (shenEvenDeriv2 k y : ℂ)‖ ^ 2 =
      ∑ k ∈ s, 2 * (4 * (k : ℝ) + 5) * ‖c k‖ ^ 2 := by
  have hexp : (fun y : ℝ ↦ ‖∑ k ∈ s, c k * (shenEvenDeriv2 k y : ℂ)‖ ^ 2) =
      fun y ↦ ∑ j ∈ s, ∑ k ∈ s,
        (star (c j) * c k).re * (shenEvenDeriv2 j y * shenEvenDeriv2 k y) := by
    ext y
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), Complex.normSq_eq_conj_mul_self,
      starRingEnd_apply, star_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul', show star (shenEvenDeriv2 j y : ℂ) = (shenEvenDeriv2 j y : ℂ) by
        rw [Complex.star_def, Complex.conj_ofReal],
      show star (c j) * (shenEvenDeriv2 j y : ℂ) * (c k * (shenEvenDeriv2 k y : ℂ)) =
        (star (c j) * c k) * ((shenEvenDeriv2 j y * shenEvenDeriv2 k y : ℝ) : ℂ) by
        simp only [Complex.ofReal_mul]; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hint (j k : ℕ) : IntervalIntegrable
      (fun y : ℝ ↦ (star (c j) * c k).re * (shenEvenDeriv2 j y * shenEvenDeriv2 k y))
      volume (-1) 1 := (intervalIntegrable_aeval_mul _ _).const_mul _
  have hint_outer (j : ℕ) : IntervalIntegrable
      (fun y : ℝ ↦ ∑ k ∈ s, (star (c j) * c k).re * (shenEvenDeriv2 j y * shenEvenDeriv2 k y))
      volume (-1) 1 :=
    (continuous_finsetSum s fun k _ ↦ continuous_const.fun_mul
      ((contDiff_shenEvenDeriv2 j).continuous.fun_mul
        (contDiff_shenEvenDeriv2 k).continuous)).intervalIntegrable _ _
  rw [hexp, intervalIntegral.integral_finsetSum fun j _ ↦ hint_outer j]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ hint j k, Finset.sum_eq_single j]
  · rw [intervalIntegral.integral_const_mul, integral_shenEvenDeriv2_mul, shenBiharmQ_def,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]; push_cast; ring
  · intro k _ hkj
    rw [intervalIntegral.integral_const_mul, integral_shenEvenDeriv2_mul,
      shenBiharmQ_eq_zero_of_ne (Ne.symm hkj), Rat.cast_zero, mul_zero]
  · exact fun hnj ↦ absurd hj hnj

private lemma sum_shenEven_tail_bounds {M : ℕ} {s : Finset ℕ}
    (hs : ∀ k ∈ s, M ≤ k) (c : ℕ → ℂ) :
    (∫ y in (-1 : ℝ)..1, ‖∑ k ∈ s, c k * (shenEvenDeriv k y : ℂ)‖ ^ 2 ≤
      shenTailH1SqBound M * ∫ y in (-1 : ℝ)..1, ‖∑ k ∈ s, c k * (shenEvenDeriv2 k y : ℂ)‖ ^ 2) ∧
    (∫ y in (-1 : ℝ)..1, ‖∑ k ∈ s, c k * (shenEvenFun k y : ℂ)‖ ^ 2 ≤
      shenTailL2SqBound M * ∫ y in (-1 : ℝ)..1, ‖∑ k ∈ s, c k * (shenEvenDeriv2 k y : ℂ)‖ ^ 2) ∧
    (‖∫ y in (-1 : ℝ)..1, (y : ℂ) * (∑ k ∈ s, c k * (shenEvenDeriv k y : ℂ)) *
        star (∑ k ∈ s, c k * (shenEvenFun k y : ℂ))‖ ≤
      Real.sqrt (shenTailH1SqBound M) * Real.sqrt (shenTailL2SqBound M) *
        ∫ y in (-1 : ℝ)..1, ‖∑ k ∈ s, c k * (shenEvenDeriv2 k y : ℂ)‖ ^ 2) := by
  have hcont (f : ℕ → ℝ → ℝ) (hf : ∀ k, Continuous (f k)) :
      ContinuousOn (fun y : ℝ ↦ ∑ k ∈ s, c k * (f k y : ℂ)) (Icc (-1 : ℝ) 1) :=
    (continuous_finsetSum s fun k _ ↦
      continuous_const.fun_mul (Complex.continuous_ofReal.comp (hf k))).continuousOn
  have hu_c := hcont shenEvenFun fun k ↦ (contDiff_shenEvenFun k).continuous
  have hu'_c := hcont shenEvenDeriv fun k ↦ (contDiff_shenEvenDeriv k).continuous
  have hu''_c := hcont shenEvenDeriv2 fun k ↦ (contDiff_shenEvenDeriv2 k).continuous
  have hdu (y : ℝ) (_ : y ∈ Ioo (-1 : ℝ) 1) :=
    HasDerivAt.fun_sum (u := s) fun k _ ↦ (hasDerivAt_shenEvenFun k y).ofReal_comp.const_mul (c k)
  have hdu' (y : ℝ) (_ : y ∈ Ioo (-1 : ℝ) 1) :=
    HasDerivAt.fun_sum (u := s) fun k _ ↦ (hasDerivAt_shenEvenDeriv k y).ofReal_comp.const_mul (c k)
  have hev (y : ℝ) (_ : y ∈ Icc (-1 : ℝ) 1) :
      (∑ k ∈ s, c k * (shenEvenFun k (-y) : ℂ)) = ∑ k ∈ s, c k * (shenEvenFun k y : ℂ) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [shenEvenFun_neg]
  have horth (j : ℕ) (hj : j < M) : ∫ y in (-1 : ℝ)..1,
      (∑ k ∈ s, c k * (shenEvenDeriv2 k y : ℂ)) * (aeval y (legendre (2 * j + 2)) : ℂ) = 0 := by
    have hint_k (k : ℕ) : IntervalIntegrable
        (fun y : ℝ ↦ c k * ((shenEvenDeriv2 k y * aeval y (legendre (2 * j + 2)) : ℝ) : ℂ))
        volume (-1) 1 :=
      (continuous_const.fun_mul (Complex.continuous_ofReal.comp
        ((contDiff_shenEvenDeriv2 k).continuous.fun_mul
          (continuous_aeval_rat _)))).intervalIntegrable _ _
    rw [show (fun y : ℝ ↦ (∑ k ∈ s, c k * (shenEvenDeriv2 k y : ℂ)) *
        (aeval y (legendre (2 * j + 2)) : ℂ)) =
        fun y ↦ ∑ k ∈ s, c k * ((shenEvenDeriv2 k y * aeval y (legendre (2 * j + 2)) : ℝ) : ℂ) by
        ext y; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [Complex.ofReal_mul]; ring,
      intervalIntegral.integral_finsetSum fun k _ ↦ hint_k k]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      show (fun y : ℝ ↦ shenEvenDeriv2 k y * aeval y (legendre (2 * j + 2))) =
        fun y ↦ (4 * (k : ℝ) + 5) *
          (aeval y (legendre (2 * k + 2)) * aeval y (legendre (2 * j + 2))) by
        ext y; rw [shenEvenDeriv2_eq]; ring,
      intervalIntegral.integral_const_mul, integral_aeval_legendre_mul_real]
    have hne : k ≠ j := by have := hs k hk; omega
    simp [hne]
  exact ⟨integral_norm_sq_deriv_le_of_even_clamped_orth M hu'_c hu''_c hdu hdu' hev
      (by simp) (by simp) horth,
    integral_norm_sq_le_of_even_clamped_orth M hu_c hu'_c hu''_c hdu hdu' hev
      (by simp) (by simp) (by simp) (by simp) horth,
    norm_integral_id_mul_deriv_mul_star_le_of_even_clamped_orth M hu_c hu'_c hu''_c hdu hdu' hev
      (by simp) (by simp) (by simp) (by simp) horth⟩

/-- **Spectral tail `H¹` norm decay bound for finite Shen expansions** on modes `k ≥ M`. -/
theorem integral_norm_sq_sum_shenEvenDeriv_le {M : ℕ} {s : Finset ℕ}
    (hs : ∀ k ∈ s, M ≤ k) (c : ℕ → ℂ) :
    ∫ y in (-1 : ℝ)..1, ‖∑ k ∈ s, c k * (shenEvenDeriv k y : ℂ)‖ ^ 2 ≤
      shenTailH1SqBound M *
        ∫ y in (-1 : ℝ)..1, ‖∑ k ∈ s, c k * (shenEvenDeriv2 k y : ℂ)‖ ^ 2 :=
  (sum_shenEven_tail_bounds hs c).1

/-- **Spectral tail `L²` norm decay bound for finite Shen expansions** on modes `k ≥ M`. -/
theorem integral_norm_sq_sum_shenEvenFun_le {M : ℕ} {s : Finset ℕ}
    (hs : ∀ k ∈ s, M ≤ k) (c : ℕ → ℂ) :
    ∫ y in (-1 : ℝ)..1, ‖∑ k ∈ s, c k * (shenEvenFun k y : ℂ)‖ ^ 2 ≤
      shenTailL2SqBound M *
        ∫ y in (-1 : ℝ)..1, ‖∑ k ∈ s, c k * (shenEvenDeriv2 k y : ℂ)‖ ^ 2 :=
  (sum_shenEven_tail_bounds hs c).2.1

/-- **Spectral tail skew-advection bound for finite Shen expansions** on modes `k ≥ M`. -/
theorem norm_integral_id_mul_sum_shenEvenDeriv_mul_star_le {M : ℕ} {s : Finset ℕ}
    (hs : ∀ k ∈ s, M ≤ k) (c : ℕ → ℂ) :
    ‖∫ y in (-1 : ℝ)..1,
        (y : ℂ) * (∑ k ∈ s, c k * (shenEvenDeriv k y : ℂ)) *
          star (∑ k ∈ s, c k * (shenEvenFun k y : ℂ))‖ ≤
      Real.sqrt (shenTailH1SqBound M) * Real.sqrt (shenTailL2SqBound M) *
        ∫ y in (-1 : ℝ)..1, ‖∑ k ∈ s, c k * (shenEvenDeriv2 k y : ℂ)‖ ^ 2 :=
  (sum_shenEven_tail_bounds hs c).2.2

/-- **Completeness of `{P_{2k+2} | k : ℕ}` among mean-zero even `L²(-1, 1; ℂ)` functions**:
if `g ∈ L²(-1, 1; ℂ)` is a.e. even on `(-1, 1)`, has zero integral `∫_{-1}^1 g = 0`, and is
`L²`-orthogonal to `P_{2k+2}` for all `k : ℕ`, then `g = 0` a.e. on `(-1, 1)`. -/
theorem ae_eq_zero_on_Ioo_of_even_integral_legendre_eq_zero {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Ioo (-1 : ℝ) 1)))
    (heven : ∀ᵐ y ∂(volume.restrict (Ioo (-1 : ℝ) 1)), g (-y) = g y)
    (h0 : ∫ y in (-1 : ℝ)..1, g y = 0)
    (horth : ∀ k : ℕ, ∫ y in (-1 : ℝ)..1, g y * (aeval y (legendre (2 * k + 2)) : ℂ) = 0) :
    g =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] 0 := by
  have hall (n : ℕ) : ∫ y in (-1 : ℝ)..1, g y * (aeval y (legendre n) : ℂ) = 0 := by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · cases m with
      | zero => simpa using h0
      | succ k => simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using horth k
    · have hcomp : ∫ y in (-1 : ℝ)..1, g (-y) * (aeval (-y) (legendre (2 * m + 1)) : ℂ) =
          ∫ y in (-1 : ℝ)..1, g y * (aeval y (legendre (2 * m + 1)) : ℂ) := by
        simpa using intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
          (fun y ↦ g y * (aeval y (legendre (2 * m + 1)) : ℂ))
      have hneg : ∫ y in (-1 : ℝ)..1, g (-y) * (aeval (-y) (legendre (2 * m + 1)) : ℂ) =
          -∫ y in (-1 : ℝ)..1, g y * (aeval y (legendre (2 * m + 1)) : ℂ) := by
        rw [← intervalIntegral.integral_neg,
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_ae measurableSet_Ioo <|
          ((ae_restrict_iff' measurableSet_Ioo).mp heven).mono fun y hy hyIoo ↦ by
            rw [hy hyIoo, aeval_neg_legendre, Odd.neg_one_pow (⟨m, rfl⟩ : Odd (2 * m + 1))]
            push_cast; ring
      exact (mul_eq_zero.mp (show (2 : ℂ) *
        ∫ y in (-1 : ℝ)..1, g y * (aeval y (legendre (2 * m + 1)) : ℂ) = 0 by
        linear_combination hneg - hcomp)).resolve_left two_ne_zero
  have hg_Ioc : MemLp g 2 (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have : IsFiniteMeasure (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hint_leg (n : ℕ) :
      IntervalIntegrable (fun y : ℝ ↦ g y * (aeval y (legendre n) : ℂ)) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (Complex.continuous_ofReal.comp (continuous_aeval_rat (legendre n))).continuousOn
    rw [show (fun y : ℝ ↦ g y * (aeval y (legendre n) : ℂ)) =
      fun y : ℝ ↦ (aeval y (legendre n) : ℂ) * g y by ext y; ring]
    exact (hg_Ioc.integrable one_le_two).bdd_mul (c := C)
      (Complex.continuous_ofReal.comp (continuous_aeval_rat (legendre n))).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ hC y (Ioc_subset_Icc_self hy))
  have hcomp_zero (L : ℂ →L[ℝ] ℝ) (hL : ∀ (z : ℂ) (r : ℝ), L (z * (r : ℂ)) = L z * r) :
      (L ∘ g) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] 0 := by
    refine ae_eq_zero_on_Ioo_of_forall_intervalIntegral_jacobiPoly_mul_eq_zero (α := 0) (β := 0)
      (by norm_num) (by norm_num)
      (by rw [jacobiMeasure_zero_zero]; exact L.comp_memLp' hg_Ioc) fun n ↦ ?_
    rw [show (fun y : ℝ ↦ (L ∘ g) y * (jacobiPoly ℝ 0 0 n).eval y * jacobiWeight 0 0 y) =
        fun y ↦ L (g y * (aeval y (legendre n) : ℂ)) by
      ext y; rw [jacobiWeight_def, ← aeval_legendre_eq_eval_jacobiPoly_real]; simp [hL],
      L.intervalIntegral_comp_comm (hint_leg n), hall n, map_zero]
  filter_upwards [hcomp_zero Complex.reCLM fun _ _ ↦ by simp [Complex.reCLM_apply, Complex.mul_re],
    hcomp_zero Complex.imCLM fun _ _ ↦ by simp [Complex.imCLM_apply, Complex.mul_im]]
    with y hry hiy
  exact Complex.ext hry hiy

/-- **Completeness of `{ẽ_k'' | k : ℕ}` among mean-zero even `L²(-1, 1; ℂ)` functions**. -/
theorem ae_eq_zero_on_Ioo_of_even_integral_shenEvenDeriv2_eq_zero {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Ioo (-1 : ℝ) 1)))
    (heven : ∀ᵐ y ∂(volume.restrict (Ioo (-1 : ℝ) 1)), g (-y) = g y)
    (h0 : ∫ y in (-1 : ℝ)..1, g y = 0)
    (horth : ∀ k : ℕ, ∫ y in (-1 : ℝ)..1, g y * (shenEvenDeriv2 k y : ℂ) = 0) :
    g =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] 0 := by
  refine ae_eq_zero_on_Ioo_of_even_integral_legendre_eq_zero hg heven h0 fun k ↦ ?_
  have hk := horth k
  rw [show (fun y : ℝ ↦ g y * (shenEvenDeriv2 k y : ℂ)) =
    fun y ↦ ((4 * (k : ℝ) + 5 : ℝ) : ℂ) * (g y * (aeval y (legendre (2 * k + 2)) : ℂ)) by
    ext y; rw [shenEvenDeriv2_eq, Complex.ofReal_mul]; ring,
    intervalIntegral.integral_const_mul] at hk
  exact (mul_eq_zero.mp hk).resolve_left
    (by exact_mod_cast (by positivity : (0 : ℝ) < 4 * (k : ℝ) + 5).ne')

private lemma eq_zero_on_Icc_of_deriv_eq_zero_Ioo {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hf' : ContinuousOn f' (Icc (-1 : ℝ) 1))
    (hd : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf1 : f 1 = 0) (hz : ∀ y ∈ Ioo (-1 : ℝ) 1, f' y = 0) :
    ∀ y ∈ Icc (-1 : ℝ) 1, f y = 0 := fun y hy ↦ by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.2
    (hf.mono (Icc_subset_Icc hy.1 le_rfl))
    (fun x hx ↦ hd x ⟨lt_of_le_of_lt hy.1 hx.1, hx.2⟩)
    ((hf'.mono (Icc_subset_Icc hy.1 le_rfl)).intervalIntegrable_of_Icc hy.2)
  have hint0 : ∫ x in y..1, f' x = 0 := by
    rw [intervalIntegral.integral_of_le hy.2, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hz x ⟨lt_of_le_of_lt hy.1 hx.1, hx.2⟩
  rw [hint0, hf1, zero_sub] at hftc; exact neg_eq_zero.mp hftc.symm

/-- **`H²_{0,even}` completeness of `{ẽ_k | k : ℕ}` for `C²([-1, 1]; ℂ)` functions**:
if `u` is even on `[-1, 1]` with `u(±1) = u'(±1) = 0` and `u''` is `L²`-orthogonal to every
`shenEvenDeriv2 k`, then `u = 0` identically on `[-1, 1]`. -/
theorem eq_zero_on_Icc_of_even_clamped_integral_shenEvenDeriv2_eq_zero {u u' u'' : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Icc (-1 : ℝ) 1)) (hu'_cont : ContinuousOn u' (Icc (-1 : ℝ) 1))
    (hu''_cont : ContinuousOn u'' (Icc (-1 : ℝ) 1))
    (hu' : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt u (u' y) y)
    (hu'' : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt u' (u'' y) y)
    (heven : ∀ y ∈ Icc (-1 : ℝ) 1, u (-y) = u y)
    (hu1 : u 1 = 0) (hu'1 : u' 1 = 0) (hu'm1 : u' (-1) = 0)
    (horth : ∀ k : ℕ, ∫ y in (-1 : ℝ)..1, u'' y * (shenEvenDeriv2 k y : ℂ) = 0) :
    ∀ y ∈ Icc (-1 : ℝ) 1, u y = 0 := by
  obtain ⟨_, hu''_even, hmom0, _⟩ :=
    even_clamped_deriv_props hu'_cont hu''_cont hu' hu'' heven hu'1 hu'm1
  have hu''_mem : MemLp u'' 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact memLp_two_Ioc_of_continuousOn hu''_cont
  have hu''_zero : ∀ y ∈ Ioo (-1 : ℝ) 1, u'' y = 0 :=
    Measure.eqOn_Ioo_of_ae_eq volume
      (ae_eq_zero_on_Ioo_of_even_integral_shenEvenDeriv2_eq_zero hu''_mem
        (ae_restrict_of_forall_mem measurableSet_Ioo hu''_even)
        (by simpa [legendreMoment] using hmom0) horth)
      (hu''_cont.mono Ioo_subset_Icc_self) continuousOn_const
  exact eq_zero_on_Icc_of_deriv_eq_zero_Ioo hu_cont hu'_cont hu' hu1 fun y hy ↦
    eq_zero_on_Icc_of_deriv_eq_zero_Ioo hu'_cont hu''_cont hu'' hu'1 hu''_zero y
      (Ioo_subset_Icc_self hy)

end TailBoundsAndCompleteness

/-! ### 4. Concrete Low-Mode and Spectral-Tail Witnesses -/

section ConcreteWitnesses

/-- Closed form of the lowest clamped even Shen polynomial: `ẽ_0(X) = (5 / 8) (1 - X^2)^2`. -/
theorem shenEvenPoly_zero : shenEvenPoly 0 = C (5 / 8 : ℚ) * (1 - X ^ 2) ^ 2 := by
  have hP4 : legendre 4 = C (35 / 8 : ℚ) * X ^ 4 - C (30 / 8 : ℚ) * X ^ 2 + C (3 / 8 : ℚ) := by
    have h4 := legendre_add_two 2; rw [legendre_three, legendre_two] at h4
    simp only [Nat.cast_ofNat] at h4
    linear_combination h4 +
      X ^ 4 * (by rw [← C_mul]; norm_num :
        C ((2 * (2 : ℚ) + 3) / (2 + 2)) * C (5 / 2 : ℚ) = C (35 / 8 : ℚ)) -
      X ^ 2 * (by rw [← C_mul, ← C_mul, ← C_add]; norm_num :
        C ((2 * (2 : ℚ) + 3) / (2 + 2)) * C (3 / 2 : ℚ) +
          C (((2 : ℚ) + 1) / (2 + 2)) * C (3 / 2 : ℚ) = C (30 / 8 : ℚ)) +
      (by rw [← C_mul]; norm_num :
        C (((2 : ℚ) + 1) / (2 + 2)) * C (1 / 2 : ℚ) = C (3 / 8 : ℚ))
  rw [shenEvenPoly_eq_sub_sub, Nat.cast_zero]
  simp only [mul_zero, zero_add, legendre_zero, legendre_two, hP4]
  linear_combination
    X ^ 4 * (by rw [← C_mul]; norm_num : C (1 / (7 : ℚ)) * C (35 / 8 : ℚ) = C (5 / 8 : ℚ)) -
    X ^ 2 * (by rw [← C_add, ← C_mul, ← C_mul, ← C_add]; norm_num :
      C (1 / (7 : ℚ)) * (C (30 / 8 : ℚ) + C (3 / 2 : ℚ)) +
        C (1 / (3 : ℚ)) * C (3 / 2 : ℚ) = C (5 / 4 : ℚ)) +
    (by rw [← C_add, ← C_mul, ← C_1, ← C_add, ← C_mul, ← C_add]; norm_num :
      C (1 / (7 : ℚ)) * (C (3 / 8 : ℚ) + C (1 / 2 : ℚ)) +
        C (1 / (3 : ℚ)) * (C (1 / 2 : ℚ) + 1) = C (5 / 8 : ℚ)) +
    X ^ 2 * (by rw [← C_ofNat, ← C_mul]; norm_num :
      (2 : ℚ[X]) * C (5 / 8 : ℚ) = C (5 / 4 : ℚ))

/-- Concrete biharmonic diagonal witness `shenBiharmQ 0 0 = 10`. -/
theorem shenBiharmQ_zero_zero : shenBiharmQ 0 0 = 10 := by norm_num [shenBiharmQ_def]

/-- Concrete biharmonic off-diagonal witness `shenBiharmQ 0 1 = 0`. -/
theorem shenBiharmQ_zero_one : shenBiharmQ 0 1 = 0 := by norm_num [shenBiharmQ_def]

/-- Concrete Dirichlet diagonal witness `shenDirichletQ 0 0 = 20 / 21`. -/
theorem shenDirichletQ_zero_zero : shenDirichletQ 0 0 = 20 / 21 := by
  norm_num [shenDirichletQ_def, legendreListInner, shenEvenDerivCoeffs]

/-- Concrete Dirichlet superdiagonal witness `shenDirichletQ 0 1 = -2 / 7`. -/
theorem shenDirichletQ_zero_one : shenDirichletQ 0 1 = -2 / 7 := by
  norm_num [shenDirichletQ_def, legendreListInner, shenEvenDerivCoeffs]

/-- Concrete Orr–Sommerfeld tail-headroom witness at cutoff `M = 28`:
`2 * 6500 * √(shenTailH1SqBound 28) * √(shenTailL2SqBound 28) < 1 / 4`. -/
theorem shenTail_twentyEight_bound :
    2 * 6500 * Real.sqrt (shenTailH1SqBound 28) * Real.sqrt (shenTailL2SqBound 28) < 1 / 4 := by
  have hsq : (2 * 6500 * Real.sqrt (shenTailH1SqBound 28) *
      Real.sqrt (shenTailL2SqBound 28)) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (shenTailH1SqBound_pos 28).le,
      Real.sq_sqrt (shenTailL2SqBound_pos 28).le, shenTailH1SqBound_def, shenTailL2SqBound_def]
    norm_num
  nlinarith [Real.sqrt_nonneg (shenTailH1SqBound 28), Real.sqrt_nonneg (shenTailL2SqBound 28)]

end ConcreteWitnesses

end TauCeti.PDE.ChannelStokes
