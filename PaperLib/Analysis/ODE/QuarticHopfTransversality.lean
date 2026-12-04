/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.LinearCombination

/-!
# Quartic Hopf Boundary Factorization and Transversality

This module complements `PaperLib.Analysis.ODE.QuarticRouthHurwitz` with the Hopf-boundary
factorization, left-half-plane localization of the remaining roots, exact crossing-speed derivative
formula, transversality equivalence, and local smooth eigenvalue branch construction for monic
real quartic polynomials `z ^ 4 + a₃ z ^ 3 + a₂ z ^ 2 + a₁ z + a₀` at the critical third Hurwitz
surface `H₃(a₃, a₂, a₁, a₀) = a₁ * a₂ * a₃ - a₁ ^ 2 - a₀ * a₃ ^ 2 = 0`:

1. **Hopf-boundary factorization (`Polynomial.quartic_factor_of_hopf`)**: when `a₃ ≠ 0`, `a₁ ≠ 0`,
   and `H₃ = 0`, the quartic splits over `ℂ` as
   `(z ^ 2 + a₁ / a₃) * (z ^ 2 + a₃ * z + a₀ * a₃ / a₁)`.
2. **Exact imaginary root and LHP localization
   (`Polynomial.imaginary_sqrt_is_quartic_hopf_root`, `Polynomial.re_neg_of_quartic_hopf_ne`)**:
   when `0 < a₃`, `0 < a₁`, `0 < a₀`, and `H₃ = 0`, `z₀ = i * √(a₁ / a₃)` is a root and every
   root with `z ^ 2 + a₁ / a₃ ≠ 0` lies strictly in the open left half-plane `z.re < 0`.
3. **Exact crossing-speed formula and transversality
   (`Polynomial.re_deriv_of_quartic_hopf`, `Polynomial.pos_re_deriv_of_quartic_hopf_iff`)**:
   along any differentiable root branch `lam p` passing through `lam p₀ = i * √(a₁ p₀ / a₃ p₀)`,
   `lam'.re = -(a₃ p₀ * H₃'(p₀)) / (2 * (a₁ p₀ * a₃ p₀ ^ 3 + (a₂ p₀ * a₃ p₀ - 2 * a₁ p₀) ^ 2))`,
   so `0 < lam'.re ↔ H₃'(p₀) < 0`.
4. **Local Hopf eigenvalue branch existence (`Polynomial.exists_hopf_eigenvalue_branch`)**:
   applying the strict inverse function theorem (`HasStrictFDerivAt.localInverse`) to
   `Φ (p, z) := (P(p, z), p)` yields a differentiable root branch `lam` near `p₀` satisfying the
   exact crossing-speed identity.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Topology

namespace Polynomial

section QuarticHopf

/-- **Quartic Hopf-boundary factorization**: when `a₃ ≠ 0`, `a₁ ≠ 0`, and
`a₁ * a₂ * a₃ - a₁ ^ 2 - a₀ * a₃ ^ 2 = 0`, the quartic factors cleanly into an oscillatory quadratic
factor `z ^ 2 + a₁ / a₃` and `z ^ 2 + a₃ * z + a₀ * a₃ / a₁`. -/
theorem quartic_factor_of_hopf {a₃ a₂ a₁ a₀ : ℝ} (ha₃ : a₃ ≠ 0) (ha₁ : a₁ ≠ 0)
    (hhopf : a₁ * a₂ * a₃ - a₁ ^ 2 - a₀ * a₃ ^ 2 = 0) (z : ℂ) :
    z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) =
      (z ^ 2 + ((a₁ / a₃ : ℝ) : ℂ)) *
        (z ^ 2 + (a₃ : ℂ) * z + ((a₀ * a₃ / a₁ : ℝ) : ℂ)) := by
  have hsum2 : ((a₁ / a₃ : ℝ) : ℂ) + ((a₀ * a₃ / a₁ : ℝ) : ℂ) = (a₂ : ℂ) := by
    exact_mod_cast show a₁ / a₃ + a₀ * a₃ / a₁ = a₂ by
      field_simp [ha₃, ha₁]; linear_combination -hhopf
  have hprod1 : (a₃ : ℂ) * ((a₁ / a₃ : ℝ) : ℂ) = (a₁ : ℂ) := by
    exact_mod_cast mul_div_cancel₀ a₁ ha₃
  have hprod0 : ((a₁ / a₃ : ℝ) : ℂ) * ((a₀ * a₃ / a₁ : ℝ) : ℂ) = (a₀ : ℂ) := by
    exact_mod_cast show (a₁ / a₃) * (a₀ * a₃ / a₁) = a₀ by field_simp [ha₃, ha₁]
  rw [← hsum2, ← hprod1, ← hprod0]; ring

private lemma imaginary_sqrt_sq {ω₀ : ℝ} (hω : 0 ≤ ω₀) :
    (⟨0, Real.sqrt ω₀⟩ : ℂ) ^ 2 = -((ω₀ : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [sq, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, mul_zero, zero_sub]
    rw [Real.mul_self_sqrt hω]
  · simp only [sq, Complex.mul_im, Complex.neg_im, Complex.ofReal_im, mul_zero, zero_mul,
      add_zero, neg_zero]

/-- **Explicit Hopf-boundary purely imaginary root**: when `0 < a₃`, `0 < a₁`, and
`a₁ * a₂ * a₃ - a₁ ^ 2 - a₀ * a₃ ^ 2 = 0`, the complex number `z = ⟨0, Real.sqrt (a₁ / a₃)⟩`
satisfies `z.re = 0`, `z.im = √(a₁ / a₃) > 0`, `z ^ 2 = -(a₁ / a₃)`, and is a root of the
quartic `z ^ 4 + a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀`. -/
theorem imaginary_sqrt_is_quartic_hopf_root {a₃ a₂ a₁ a₀ : ℝ}
    (ha₃ : 0 < a₃) (ha₁ : 0 < a₁)
    (hhopf : a₁ * a₂ * a₃ - a₁ ^ 2 - a₀ * a₃ ^ 2 = 0) :
    let z : ℂ := ⟨0, Real.sqrt (a₁ / a₃)⟩
    z.re = 0 ∧ z.im = Real.sqrt (a₁ / a₃) ∧ 0 < z.im ∧
      z ^ 2 = -((a₁ / a₃ : ℝ) : ℂ) ∧
      z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 := by
  intro z
  have hω_pos : 0 < a₁ / a₃ := div_pos ha₁ ha₃
  have hz_sq : z ^ 2 = -((a₁ / a₃ : ℝ) : ℂ) := imaginary_sqrt_sq hω_pos.le
  refine ⟨rfl, rfl, Real.sqrt_pos.mpr hω_pos, hz_sq, ?_⟩
  rw [quartic_factor_of_hopf ha₃.ne' ha₁.ne' hhopf z, hz_sq]
  ring

/-- **Left-half-plane localization of the remaining Hopf roots**: when `0 < a₃`, `0 < a₁`,
`0 < a₀`, and `a₁ * a₂ * a₃ - a₁ ^ 2 - a₀ * a₃ ^ 2 = 0`, every quartic root `z` with
`z ^ 2 + a₁ / a₃ ≠ 0` satisfies `z.re < 0`. -/
theorem re_neg_of_quartic_hopf_ne {a₃ a₂ a₁ a₀ : ℝ} (ha₃ : 0 < a₃) (ha₁ : 0 < a₁) (ha₀ : 0 < a₀)
    (hhopf : a₁ * a₂ * a₃ - a₁ ^ 2 - a₀ * a₃ ^ 2 = 0) {z : ℂ}
    (hz : z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0)
    (hne : z ^ 2 + ((a₁ / a₃ : ℝ) : ℂ) ≠ 0) : z.re < 0 := by
  rw [quartic_factor_of_hopf ha₃.ne' ha₁.ne' hhopf z, mul_eq_zero] at hz
  have hquad : z ^ 2 + (a₃ : ℂ) * z + ((a₀ * a₃ / a₁ : ℝ) : ℂ) = 0 := hz.resolve_left hne
  exact (ODE.forall_re_neg_of_quadratic_iff a₃ (a₀ * a₃ / a₁)).mpr
    ⟨ha₃, div_pos (mul_pos ha₀ ha₃) ha₁⟩ z hquad

private lemma hopf_pz_re {a₃ a₂ a₁ : ℝ} (ha₃ : a₃ ≠ 0) {z₀ : ℂ}
    (hz₀ : z₀ = ⟨0, Real.sqrt (a₁ / a₃)⟩) (hz_sq : z₀ ^ 2 = -((a₁ / a₃ : ℝ) : ℂ)) :
    (4 * z₀ ^ 3 + 3 * (a₃ : ℂ) * z₀ ^ 2 + 2 * (a₂ : ℂ) * z₀ + (a₁ : ℂ)).re = -2 * a₁ := by
  have hz_cube : z₀ ^ 3 = -((a₁ / a₃ : ℝ) : ℂ) * z₀ := by rw [pow_succ, hz_sq]
  rw [hz_cube, hz_sq, hz₀]
  simp; field_simp [ha₃]; ring

/-- **Quartic Hopf real-part derivative formula**: along any differentiable branch `lam p` of
roots through `lam p₀ = i * √(a₁ p₀ / a₃ p₀)` at a Hopf boundary `H₃(p₀) = 0` with `0 < a₃ p₀`
and `0 < a₁ p₀`, the crossing speed satisfies
`lam'.re = -(a₃ p₀ * H₃'(p₀)) / (2 * (a₁ p₀ * a₃ p₀ ^ 3 + (a₂ p₀ * a₃ p₀ - 2 * a₁ p₀) ^ 2))`. -/
theorem re_deriv_of_quartic_hopf
    {a₃ a₂ a₁ a₀ : ℝ → ℝ} {a₃' a₂' a₁' a₀' p₀ : ℝ} {lam : ℝ → ℂ} {lam' : ℂ}
    (ha₃d : HasDerivAt a₃ a₃' p₀) (ha₂d : HasDerivAt a₂ a₂' p₀)
    (ha₁d : HasDerivAt a₁ a₁' p₀) (ha₀d : HasDerivAt a₀ a₀' p₀)
    (hlamd : HasDerivAt lam lam' p₀)
    (hroot : ∀ᶠ p in 𝓝 p₀,
      lam p ^ 4 + (a₃ p : ℂ) * lam p ^ 3 + (a₂ p : ℂ) * lam p ^ 2 +
        (a₁ p : ℂ) * lam p + (a₀ p : ℂ) = 0)
    (ha₃ : 0 < a₃ p₀) (ha₁ : 0 < a₁ p₀)
    (hhopf : a₁ p₀ * a₂ p₀ * a₃ p₀ - a₁ p₀ ^ 2 - a₀ p₀ * a₃ p₀ ^ 2 = 0)
    (hlam₀ : lam p₀ = ⟨0, Real.sqrt (a₁ p₀ / a₃ p₀)⟩) :
    lam'.re =
      -(a₃ p₀ * (a₁' * a₂ p₀ * a₃ p₀ + a₁ p₀ * a₂' * a₃ p₀ + a₁ p₀ * a₂ p₀ * a₃' -
          2 * a₁ p₀ * a₁' - a₀' * a₃ p₀ ^ 2 - 2 * a₀ p₀ * a₃ p₀ * a₃')) /
        (2 * (a₁ p₀ * a₃ p₀ ^ 3 + (a₂ p₀ * a₃ p₀ - 2 * a₁ p₀) ^ 2)) := by
  let F : ℝ → ℂ := fun p ↦
    lam p ^ 4 + (a₃ p : ℂ) * lam p ^ 3 + (a₂ p : ℂ) * lam p ^ 2 +
      (a₁ p : ℂ) * lam p + (a₀ p : ℂ)
  have hF0 : HasDerivAt F (0 : ℂ) p₀ :=
    (hasDerivAt_const p₀ (0 : ℂ)).congr_of_eventuallyEq (hroot.mono fun p hp ↦ hp)
  have h4 : HasDerivAt (fun p ↦ lam p ^ 4) ((4 : ℂ) * lam p₀ ^ 3 * lam') p₀ := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one] using hlamd.fun_pow 4
  have h3 : HasDerivAt (fun p ↦ (a₃ p : ℂ) * lam p ^ 3)
      ((a₃' : ℂ) * lam p₀ ^ 3 + (a₃ p₀ : ℂ) * ((3 : ℂ) * lam p₀ ^ 2 * lam')) p₀ := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one] using
      ha₃d.ofReal_comp.fun_mul (hlamd.fun_pow 3)
  have h2 : HasDerivAt (fun p ↦ (a₂ p : ℂ) * lam p ^ 2)
      ((a₂' : ℂ) * lam p₀ ^ 2 + (a₂ p₀ : ℂ) * ((2 : ℂ) * lam p₀ * lam')) p₀ := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
      ha₂d.ofReal_comp.fun_mul (hlamd.fun_pow 2)
  have h1 : HasDerivAt (fun p ↦ (a₁ p : ℂ) * lam p)
      ((a₁' : ℂ) * lam p₀ + (a₁ p₀ : ℂ) * lam') p₀ :=
    ha₁d.ofReal_comp.fun_mul hlamd
  have h0 : HasDerivAt (fun p ↦ (a₀ p : ℂ)) (a₀' : ℂ) p₀ := ha₀d.ofReal_comp
  let pz : ℂ :=
    4 * lam p₀ ^ 3 + 3 * (a₃ p₀ : ℂ) * lam p₀ ^ 2 + 2 * (a₂ p₀ : ℂ) * lam p₀ + (a₁ p₀ : ℂ)
  let pp : ℂ :=
    (a₃' : ℂ) * lam p₀ ^ 3 + (a₂' : ℂ) * lam p₀ ^ 2 + (a₁' : ℂ) * lam p₀ + (a₀' : ℂ)
  have hF : HasDerivAt F (pz * lam' + pp) p₀ :=
    ((((h4.add h3).add h2).add h1).add h0).congr_deriv (by dsimp [pz, pp]; ring)
  have hdiff_eq : pz * lam' + pp = 0 := hF.unique hF0
  set ω : ℝ := Real.sqrt (a₁ p₀ / a₃ p₀)
  have hω_sq : ω ^ 2 = a₁ p₀ / a₃ p₀ := Real.sq_sqrt (div_pos ha₁ ha₃).le
  have hlam_sq : lam p₀ ^ 2 = -((a₁ p₀ / a₃ p₀ : ℝ) : ℂ) := by
    rw [hlam₀]; exact imaginary_sqrt_sq (div_pos ha₁ ha₃).le
  have hlam_cube : lam p₀ ^ 3 = -((a₁ p₀ / a₃ p₀ : ℝ) : ℂ) * lam p₀ := by rw [pow_succ, hlam_sq]
  have hpz_re : pz.re = -2 * a₁ p₀ := hopf_pz_re ha₃.ne' hlam₀ hlam_sq
  have hpz_im : pz.im = 2 * ω * (a₂ p₀ - 2 * (a₁ p₀ / a₃ p₀)) := by
    dsimp [pz]; rw [hlam_cube, hlam_sq, hlam₀]; simp; dsimp [ω]; ring
  have hpp_re : pp.re = a₀' - a₂' * (a₁ p₀ / a₃ p₀) := by
    dsimp [pp]; rw [hlam_cube, hlam_sq, hlam₀]; simp; ring
  have hpp_im : pp.im = ω * (a₁' - a₃' * (a₁ p₀ / a₃ p₀)) := by
    dsimp [pp]; rw [hlam_cube, hlam_sq, hlam₀]; simp; dsimp [ω]; ring
  have heq_re : pz.re * lam'.re - pz.im * lam'.im + pp.re = 0 := by
    simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re hdiff_eq
  have heq_im : pz.re * lam'.im + pz.im * lam'.re + pp.im = 0 := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hdiff_eq
  have hcomb : (pz.re ^ 2 + pz.im ^ 2) * lam'.re + (pz.re * pp.re + pz.im * pp.im) = 0 := by
    linear_combination pz.re * heq_re + pz.im * heq_im
  rw [hpz_re, hpz_im, hpp_re, hpp_im] at hcomb
  set D : ℝ := a₁ p₀ * a₃ p₀ ^ 3 + (a₂ p₀ * a₃ p₀ - 2 * a₁ p₀) ^ 2
  have hnorm_id :
      ((-2 * a₁ p₀) ^ 2 + (2 * ω * (a₂ p₀ - 2 * (a₁ p₀ / a₃ p₀))) ^ 2) * a₃ p₀ ^ 3 =
        4 * a₁ p₀ * D := by
    rw [show (2 * ω * (a₂ p₀ - 2 * (a₁ p₀ / a₃ p₀))) ^ 2 =
        4 * ω ^ 2 * (a₂ p₀ - 2 * (a₁ p₀ / a₃ p₀)) ^ 2 by ring, hω_sq]
    dsimp [D]; field_simp [ha₃.ne']; ring
  set H3d : ℝ :=
    a₁' * a₂ p₀ * a₃ p₀ + a₁ p₀ * a₂' * a₃ p₀ + a₁ p₀ * a₂ p₀ * a₃' -
      2 * a₁ p₀ * a₁' - a₀' * a₃ p₀ ^ 2 - 2 * a₀ p₀ * a₃ p₀ * a₃'
  have hnum_id :
      (-2 * a₁ p₀ * (a₀' - a₂' * (a₁ p₀ / a₃ p₀)) +
          2 * ω * (a₂ p₀ - 2 * (a₁ p₀ / a₃ p₀)) * (ω * (a₁' - a₃' * (a₁ p₀ / a₃ p₀)))) *
        a₃ p₀ ^ 3 = 2 * a₁ p₀ * a₃ p₀ * H3d := by
    rw [show 2 * ω * (a₂ p₀ - 2 * (a₁ p₀ / a₃ p₀)) * (ω * (a₁' - a₃' * (a₁ p₀ / a₃ p₀))) =
        2 * ω ^ 2 * (a₂ p₀ - 2 * (a₁ p₀ / a₃ p₀)) * (a₁' - a₃' * (a₁ p₀ / a₃ p₀)) by ring, hω_sq]
    dsimp [H3d]; field_simp [ha₃.ne']; linear_combination -(2 * a₃') * hhopf
  have hscaled : 4 * a₁ p₀ * D * lam'.re + 2 * a₁ p₀ * a₃ p₀ * H3d = 0 := by
    rw [← hnorm_id, ← hnum_id]; linear_combination a₃ p₀ ^ 3 * hcomb
  have hfinal : 2 * D * lam'.re = -(a₃ p₀ * H3d) := by
    have hmul : (2 * a₁ p₀) * (2 * D * lam'.re + a₃ p₀ * H3d) = 0 := by
      linear_combination hscaled
    linarith [(mul_eq_zero.mp hmul).resolve_left (by linarith : (2 * a₁ p₀) ≠ 0)]
  exact eq_div_of_mul_eq (by positivity) (by linear_combination hfinal)

/-- **Quartic Hopf transversality equivalence**: under the hypotheses of
`Polynomial.re_deriv_of_quartic_hopf`, the crossing speed satisfies `0 < lam'.re` if and only if
`H₃'(p₀) < 0`. -/
theorem pos_re_deriv_of_quartic_hopf_iff
    {a₃ a₂ a₁ a₀ : ℝ → ℝ} {a₃' a₂' a₁' a₀' p₀ : ℝ} {lam : ℝ → ℂ} {lam' : ℂ}
    (ha₃d : HasDerivAt a₃ a₃' p₀) (ha₂d : HasDerivAt a₂ a₂' p₀)
    (ha₁d : HasDerivAt a₁ a₁' p₀) (ha₀d : HasDerivAt a₀ a₀' p₀)
    (hlamd : HasDerivAt lam lam' p₀)
    (hroot : ∀ᶠ p in 𝓝 p₀,
      lam p ^ 4 + (a₃ p : ℂ) * lam p ^ 3 + (a₂ p : ℂ) * lam p ^ 2 +
        (a₁ p : ℂ) * lam p + (a₀ p : ℂ) = 0)
    (ha₃ : 0 < a₃ p₀) (ha₁ : 0 < a₁ p₀)
    (hhopf : a₁ p₀ * a₂ p₀ * a₃ p₀ - a₁ p₀ ^ 2 - a₀ p₀ * a₃ p₀ ^ 2 = 0)
    (hlam₀ : lam p₀ = ⟨0, Real.sqrt (a₁ p₀ / a₃ p₀)⟩) :
    0 < lam'.re ↔
      a₁' * a₂ p₀ * a₃ p₀ + a₁ p₀ * a₂' * a₃ p₀ + a₁ p₀ * a₂ p₀ * a₃' -
        2 * a₁ p₀ * a₁' - a₀' * a₃ p₀ ^ 2 - 2 * a₀ p₀ * a₃ p₀ * a₃' < 0 := by
  rw [re_deriv_of_quartic_hopf ha₃d ha₂d ha₁d ha₀d hlamd hroot ha₃ ha₁ hhopf hlam₀]
  have hden : 0 < 2 * (a₁ p₀ * a₃ p₀ ^ 3 + (a₂ p₀ * a₃ p₀ - 2 * a₁ p₀) ^ 2) := by positivity
  rw [lt_div_iff₀ hden, zero_mul, neg_pos]
  exact ⟨fun h ↦ neg_of_mul_neg_right h ha₃.le, fun h ↦ mul_neg_of_pos_of_neg ha₃ h⟩

/-- **Existence of a smooth quartic Hopf eigenvalue branch**: given strictly differentiable
coefficients `a₃, a₂, a₁, a₀ : ℝ → ℝ` at `p₀` satisfying `0 < a₃ p₀`, `0 < a₁ p₀`, and
`H₃(p₀) = 0`, applying the inverse function theorem (`HasStrictFDerivAt.localInverse`) to
`Φ (p, z) := (z ^ 4 + a₃ p * z ^ 3 + a₂ p * z ^ 2 + a₁ p * z + a₀ p, p) : ℝ × ℂ → ℂ × ℝ`
produces a differentiable root branch `lam : ℝ → ℂ` near `p₀` with
`lam p₀ = ⟨0, Real.sqrt (a₁ p₀ / a₃ p₀)⟩` and the exact transversality formula for `lam'.re`. -/
theorem exists_hopf_eigenvalue_branch
    {a₃ a₂ a₁ a₀ : ℝ → ℝ} {a₃' a₂' a₁' a₀' p₀ : ℝ}
    (ha₃d : HasStrictDerivAt a₃ a₃' p₀) (ha₂d : HasStrictDerivAt a₂ a₂' p₀)
    (ha₁d : HasStrictDerivAt a₁ a₁' p₀) (ha₀d : HasStrictDerivAt a₀ a₀' p₀)
    (ha₃ : 0 < a₃ p₀) (ha₁ : 0 < a₁ p₀)
    (hhopf : a₁ p₀ * a₂ p₀ * a₃ p₀ - a₁ p₀ ^ 2 - a₀ p₀ * a₃ p₀ ^ 2 = 0) :
    ∃ (lam : ℝ → ℂ) (lam' : ℂ),
      lam p₀ = ⟨0, Real.sqrt (a₁ p₀ / a₃ p₀)⟩ ∧
      HasDerivAt lam lam' p₀ ∧
      (∀ᶠ p in 𝓝 p₀,
        lam p ^ 4 + (a₃ p : ℂ) * lam p ^ 3 + (a₂ p : ℂ) * lam p ^ 2 +
          (a₁ p : ℂ) * lam p + (a₀ p : ℂ) = 0) ∧
      lam'.re =
        -(a₃ p₀ * (a₁' * a₂ p₀ * a₃ p₀ + a₁ p₀ * a₂' * a₃ p₀ + a₁ p₀ * a₂ p₀ * a₃' -
            2 * a₁ p₀ * a₁' - a₀' * a₃ p₀ ^ 2 - 2 * a₀ p₀ * a₃ p₀ * a₃')) /
          (2 * (a₁ p₀ * a₃ p₀ ^ 3 + (a₂ p₀ * a₃ p₀ - 2 * a₁ p₀) ^ 2)) := by
  let z₀ : ℂ := ⟨0, Real.sqrt (a₁ p₀ / a₃ p₀)⟩
  let P : ℝ × ℂ → ℂ := fun x ↦
    x.2 ^ 4 + (a₃ x.1 : ℂ) * x.2 ^ 3 + (a₂ x.1 : ℂ) * x.2 ^ 2 +
      (a₁ x.1 : ℂ) * x.2 + (a₀ x.1 : ℂ)
  let Φ : ℝ × ℂ → ℂ × ℝ := fun x ↦ (P x, x.1)
  have hP0 : P (p₀, z₀) = 0 :=
    (imaginary_sqrt_is_quartic_hopf_root ha₃ ha₁ hhopf).2.2.2.2
  have hΦ0 : Φ (p₀, z₀) = ((0 : ℂ), p₀) := by simp [Φ, hP0]
  have hfst : HasStrictFDerivAt (fun x : ℝ × ℂ ↦ x.1)
      (ContinuousLinearMap.fst ℝ ℝ ℂ) (p₀, z₀) := hasStrictFDerivAt_fst
  have hsnd : HasStrictFDerivAt (fun x : ℝ × ℂ ↦ x.2)
      (ContinuousLinearMap.snd ℝ ℝ ℂ) (p₀, z₀) := hasStrictFDerivAt_snd
  have hcof : ∀ {g : ℝ → ℝ} {g' : ℝ}, HasStrictDerivAt g g' p₀ →
      HasStrictFDerivAt (fun x : ℝ × ℂ ↦ (g x.1 : ℂ))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (g' : ℂ)) (p₀, z₀) := by
    intro g g' hg
    have hgC : HasStrictFDerivAt (fun p : ℝ ↦ (g p : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g')) p₀ :=
      Complex.ofRealCLM.hasStrictFDerivAt.comp p₀ hg.hasStrictFDerivAt
    refine (hgC.comp (p₀, z₀) hfst).congr_fderiv ?_
    ext v <;> simp
  have hz_pow : ∀ n : ℕ, HasStrictFDerivAt (fun x : ℝ × ℂ ↦ x.2 ^ n)
      (((n : ℂ) * z₀ ^ (n - 1)) • ContinuousLinearMap.snd ℝ ℝ ℂ) (p₀, z₀) := fun n ↦ by
    refine (hsnd.pow n).congr_fderiv ?_; ext v <;> simp [nsmul_eq_mul]
  let pz : ℂ :=
    4 * z₀ ^ 3 + 3 * (a₃ p₀ : ℂ) * z₀ ^ 2 + 2 * (a₂ p₀ : ℂ) * z₀ + (a₁ p₀ : ℂ)
  let pp : ℂ :=
    (a₃' : ℂ) * z₀ ^ 3 + (a₂' : ℂ) * z₀ ^ 2 + (a₁' : ℂ) * z₀ + (a₀' : ℂ)
  let DP : ℝ × ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight pp + pz • ContinuousLinearMap.snd ℝ ℝ ℂ
  have hP_strict : HasStrictFDerivAt P DP (p₀, z₀) := by
    have hterm3 := (hcof ha₃d).mul (by simpa using hz_pow 3)
    have hterm2 := (hcof ha₂d).mul (by simpa using hz_pow 2)
    have hterm1 := (hcof ha₁d).mul hsnd
    refine (((((by simpa using hz_pow 4 : HasStrictFDerivAt (fun x : ℝ × ℂ ↦ x.2 ^ 4)
        ((4 * z₀ ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℂ) (p₀, z₀)).add hterm3).add
      hterm2).add hterm1).add (hcof ha₀d)).congr_fderiv ?_
    ext v <;> simp [DP, pz, pp] <;> ring
  have hpz_ne : pz ≠ 0 := by
    have hpz_re : pz.re = -2 * a₁ p₀ :=
      hopf_pz_re ha₃.ne' rfl (imaginary_sqrt_sq (div_pos ha₁ ha₃).le)
    intro h0; rw [h0, Complex.zero_re] at hpz_re; linarith
  let DΦ_hom : ℝ × ℂ →L[ℝ] ℂ × ℝ := DP.prod (ContinuousLinearMap.fst ℝ ℝ ℂ)
  let invSnd : ℂ × ℝ →L[ℝ] ℂ :=
    pz⁻¹ • (ContinuousLinearMap.fst ℝ ℂ ℝ -
      (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight pp)
  let DΦ_inv_hom : ℂ × ℝ →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).prod invSnd
  let DΦ_equiv : (ℝ × ℂ) ≃L[ℝ] (ℂ × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse DΦ_hom DΦ_inv_hom
      (fun ⟨dp, dz⟩ ↦ by
        simp [DΦ_hom, DΦ_inv_hom, DP, invSnd, smul_eq_mul, Complex.real_smul, hpz_ne])
      (fun ⟨w, dp⟩ ↦ by
        simp [DΦ_hom, DΦ_inv_hom, DP, invSnd, smul_eq_mul, Complex.real_smul, hpz_ne])
  have hΦ_strict : HasStrictFDerivAt Φ (DΦ_equiv : ℝ × ℂ →L[ℝ] ℂ × ℝ) (p₀, z₀) := by
    rw [ContinuousLinearEquiv.toContinuousLinearMap_equivOfInverse]
    exact hP_strict.prodMk hfst
  let Ψ : ℂ × ℝ → ℝ × ℂ := hΦ_strict.localInverse Φ DΦ_equiv (p₀, z₀)
  let lam : ℝ → ℂ := fun p ↦ (Ψ (0, p)).2
  have hlam₀ : lam p₀ = z₀ := by
    have hloc := hΦ_strict.localInverse_apply_image
    rw [hΦ0] at hloc
    exact congrArg Prod.snd hloc
  have hΨ_strict : HasStrictFDerivAt Ψ (DΦ_equiv.symm : ℂ × ℝ →L[ℝ] ℝ × ℂ) (0, p₀) := by
    have hloc := hΦ_strict.to_localInverse
    rwa [hΦ0] at hloc
  have hinj : HasStrictFDerivAt (fun p : ℝ ↦ ((0 : ℂ), p))
      (ContinuousLinearMap.inr ℝ ℂ ℝ) p₀ :=
    (hasStrictFDerivAt_const (0 : ℂ) p₀).prodMk (hasStrictFDerivAt_id p₀)
  have hlam_strict : HasStrictFDerivAt lam
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp
        ((DΦ_equiv.symm : ℂ × ℝ →L[ℝ] ℝ × ℂ).comp (ContinuousLinearMap.inr ℝ ℂ ℝ))) p₀ :=
    (hΨ_strict.comp p₀ hinj).snd
  set lam' : ℂ := -(pp / pz)
  have hlamd : HasDerivAt lam lam' p₀ := by
    refine hlam_strict.hasFDerivAt.hasDerivAt.congr_deriv ?_
    simp [DΦ_equiv, ContinuousLinearEquiv.symm_equivOfInverse, DΦ_inv_hom, invSnd, lam']; ring
  have hroot : ∀ᶠ p in 𝓝 p₀,
      lam p ^ 4 + (a₃ p : ℂ) * lam p ^ 3 + (a₂ p : ℂ) * lam p ^ 2 +
        (a₁ p : ℂ) * lam p + (a₀ p : ℂ) = 0 := by
    have hright : ∀ᶠ y in 𝓝 ((0 : ℂ), p₀), Φ (Ψ y) = y := by
      simpa only [hΦ0] using hΦ_strict.eventually_right_inverse
    have hcont : ContinuousAt (fun p : ℝ ↦ ((0 : ℂ), p)) p₀ := by fun_prop
    filter_upwards [hcont.tendsto.eventually hright] with p hp
    have hPeq : P (Ψ (0, p)) = P (p, lam p) := by
      congr 1; exact Prod.ext (congrArg Prod.snd hp) rfl
    change P (p, lam p) = 0
    rw [← hPeq]; exact congrArg Prod.fst hp
  exact ⟨lam, lam', hlam₀, hlamd, hroot,
    re_deriv_of_quartic_hopf ha₃d.hasDerivAt ha₂d.hasDerivAt ha₁d.hasDerivAt ha₀d.hasDerivAt
      hlamd hroot ha₃ ha₁ hhopf hlam₀⟩

end QuarticHopf

end Polynomial
