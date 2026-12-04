/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.ElementaryIntegration.ClosedForm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Elementary Integration of Real Rational Functions

Constructive proof under standard Lean axioms that every real rational function `p(x) / q(x)`
(`p q : Polynomial ℝ`) admits an elementary `IsRatLogArctan` antiderivative (`ClosedFormExpr`
without `sqrt`, `sin`, or `cos`) away from the real poles of `q`, and in particular on any
pole-free open interval `Set.Ioo a b`, together with its definite-integral Fundamental Theorem of
Calculus corollary on `Set.uIcc a b`, concrete witnesses (`1 / (x ^ 2 + 1)` and
`1 / (x ^ 2 + 1) ^ 2`), and pole sharpness for `1 / x` on `(-1, 1)`.

## Main declarations

* `PaperLib.ElementaryIntegration.polyAntideriv`,
  `PaperLib.ElementaryIntegration.derivative_polyAntideriv`,
  `PaperLib.ElementaryIntegration.hasDerivAt_polyAntideriv`: explicit polynomial antiderivative.
* `PaperLib.ElementaryIntegration.linearRecipAntideriv`,
  `PaperLib.ElementaryIntegration.quadLinearAntideriv`,
  `PaperLib.ElementaryIntegration.quadConstUnitAntideriv`,
  `PaperLib.ElementaryIntegration.quadConstAntideriv`: explicit `IsRatLogArctan` antiderivatives
  for elementary partial-fraction atoms.
* `PaperLib.ElementaryIntegration.exists_isRatLogArctan_hasDerivAt_div_poly_ne_zero`: global
  rational antiderivative on `{x : ℝ | q.eval x ≠ 0}` for `q ≠ 0` by strong induction on
  `q.natDegree`.
* `PaperLib.ElementaryIntegration.exists_isRatLogArctan_hasDerivAt_div_poly`: elementary
  `IsRatLogArctan` antiderivative on any pole-free open interval `Set.Ioo a b`.
* `PaperLib.ElementaryIntegration.exists_isRatLogArctan_intervalIntegral_div_poly`:
  definite-integral FTC evaluation on `Set.uIcc a b` when `q` does not vanish on `Set.uIcc a b`.
* `PaperLib.ElementaryIntegration.not_exists_hasDerivAt_inv_Ioo`: pole sharpness for `1 / x` on
  `Set.Ioo (-1) 1`.

## References

* Daniel Lazard and Renaud Rioboo, "Integration of rational functions: Rational computation of the
  logarithmic part", *J. Symbolic Comput.* 9 (1990), 113–115,
  doi:10.1016/s0747-7171(08)80026-0.
* Robert H. Risch, "The problem of integration in finite terms", *Trans. Amer. Math. Soc.* 139
  (1969), 167–189, doi:10.1090/s0002-9947-1969-0237477-8.
* Serge Lang, *Algebra*, rev. 3rd ed., Springer, 2002.
-/

public section

namespace PaperLib.ElementaryIntegration

open Polynomial Set

section PolynomialAntideriv

/-- Explicit formal polynomial antiderivative `∑ i, (p.coeff i / (i + 1)) * X ^ (i + 1)`. -/
noncomputable def polyAntideriv (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (p.natDegree + 1),
    Polynomial.monomial (i + 1) (p.coeff i / ((i : ℝ) + 1))

/-- Definitional unfolding of `polyAntideriv`. -/
theorem polyAntideriv_def (p : Polynomial ℝ) :
    polyAntideriv p = ∑ i ∈ Finset.range (p.natDegree + 1),
      Polynomial.monomial (i + 1) (p.coeff i / ((i : ℝ) + 1)) := by rfl

/-- Differentiating `polyAntideriv p` recovers `p`. -/
@[simp]
theorem derivative_polyAntideriv (p : Polynomial ℝ) : (polyAntideriv p).derivative = p := by
  rw [polyAntideriv_def, map_sum]
  calc
    ∑ i ∈ Finset.range (p.natDegree + 1),
        (Polynomial.monomial (i + 1) (p.coeff i / ((i : ℝ) + 1))).derivative
      = ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial i (p.coeff i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.derivative_monomial]
        have hne : (i : ℝ) + 1 ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        congr 1
        field_simp [hne]
    _ = p := (Polynomial.as_sum_range' p (p.natDegree + 1) (Nat.lt_succ_self _)).symm

/-- `ClosedFormExpr.ofPoly (polyAntideriv p)` is an everywhere-valid `IsRatLogArctan`
antiderivative of `p.eval`. -/
theorem hasDerivAt_polyAntideriv (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t ↦ (ClosedFormExpr.ofPoly (polyAntideriv p)).eval₁ t) (p.eval x) x := by
  simpa only [derivative_polyAntideriv] using hasDerivAt_eval₁_ofPoly (polyAntideriv p) x

end PolynomialAntideriv

section PartialFractionAtoms

/-- Explicit `IsRatLogArctan` antiderivative of `c / (x - r) ^ (k + 1)` on `ℝ \ {r}`. -/
noncomputable def linearRecipAntideriv (c r : ℝ) : ℕ → ClosedFormExpr
  | 0 => .mul (.const c) (.log (.sub (.var 0) (.const r)))
  | k + 1 =>
    .div (.const (-(c / ((k : ℝ) + 1)))) ((ClosedFormExpr.sub (.var 0) (.const r)).powNat (k + 1))

/-- `linearRecipAntideriv c r k` belongs to the `IsRatLogArctan` fragment. -/
theorem isRatLogArctan_linearRecipAntideriv (c r : ℝ) (k : ℕ) :
    (linearRecipAntideriv c r k).IsRatLogArctan := by
  cases k with
  | zero => simp [linearRecipAntideriv]
  | succ k => simp [linearRecipAntideriv, ClosedFormExpr.isRatLogArctan_powNat]

/-- On `ℝ \ {r}`, `linearRecipAntideriv c r k` has derivative `c / (x - r) ^ (k + 1)`. -/
theorem hasDerivAt_linearRecipAntideriv (c r : ℝ) (k : ℕ) {x : ℝ} (hx : x ≠ r) :
    HasDerivAt (fun t ↦ (linearRecipAntideriv c r k).eval₁ t)
      (c / (x - r) ^ (k + 1)) x := by
  have hxr : x - r ≠ 0 := sub_ne_zero.mpr hx
  have hsub : HasDerivAt (fun t : ℝ ↦ t - r) 1 x := (hasDerivAt_id x).sub_const r
  cases k with
  | zero =>
    have hlog := (Real.hasDerivAt_log hxr).comp x hsub
    convert hlog.const_mul c using 1
    · ext t; simp [linearRecipAntideriv]
    · simp [div_eq_mul_inv]
  | succ k =>
    have hpow : HasDerivAt (fun t : ℝ ↦ (t - r) ^ (k + 1))
        (((k : ℝ) + 1) * (x - r) ^ k * 1) x := by
      convert hsub.pow (k + 1) using 1
      simp
    have hpow_ne : (x - r) ^ (k + 1) ≠ 0 := pow_ne_zero _ hxr
    have hinv := hpow.inv hpow_ne
    convert hinv.const_mul (-(c / ((k : ℝ) + 1))) using 1
    · ext t; simp [linearRecipAntideriv, div_eq_mul_inv, pow_succ]
    · have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1, hxr]
      ring

/-- Explicit `IsRatLogArctan` antiderivative of `c * (x - α) / ((x - α)^2 + β^2) ^ (k + 1)` on
all of `ℝ` whenever `β ≠ 0`. -/
noncomputable def quadLinearAntideriv (c α β : ℝ) : ℕ → ClosedFormExpr
  | 0 =>
    .mul (.const (c / 2))
      (.log (.add ((ClosedFormExpr.sub (.var 0) (.const α)).powNat 2) (.const (β ^ 2))))
  | k + 1 =>
    .div (.const (-(c / (2 * ((k : ℝ) + 1)))))
      ((ClosedFormExpr.add ((ClosedFormExpr.sub (.var 0) (.const α)).powNat 2)
        (.const (β ^ 2))).powNat (k + 1))

/-- `quadLinearAntideriv c α β k` belongs to the `IsRatLogArctan` fragment. -/
theorem isRatLogArctan_quadLinearAntideriv (c α β : ℝ) (k : ℕ) :
    (quadLinearAntideriv c α β k).IsRatLogArctan := by
  cases k with
  | zero => simp [quadLinearAntideriv]
  | succ k => simp [quadLinearAntideriv, ClosedFormExpr.isRatLogArctan_powNat]

private theorem quad_eval_pos (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    0 < (x - α) ^ 2 + β ^ 2 := by
  have h1 : 0 ≤ (x - α) ^ 2 := sq_nonneg _
  have h2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  linarith

private theorem hasDerivAt_quad_shift (α β x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t - α) ^ 2 + β ^ 2) (2 * (x - α)) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - α) 1 x := (hasDerivAt_id x).sub_const α
  have hsq : HasDerivAt (fun t : ℝ ↦ (t - α) ^ 2) (2 * (x - α) * 1) x := by
    convert hsub.pow 2 using 1
    simp
  simpa using hsq.add_const (β ^ 2)

/-- Whenever `β ≠ 0`, `quadLinearAntideriv c α β k` has derivative
`c * (x - α) / ((x - α) ^ 2 + β ^ 2) ^ (k + 1)` at every `x : ℝ`. -/
theorem hasDerivAt_quadLinearAntideriv (c α β : ℝ) (hβ : β ≠ 0) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ (quadLinearAntideriv c α β k).eval₁ t)
      (c * (x - α) / ((x - α) ^ 2 + β ^ 2) ^ (k + 1)) x := by
  have hqpos := quad_eval_pos α hβ x
  have hqne : (x - α) ^ 2 + β ^ 2 ≠ 0 := hqpos.ne'
  have hqderiv := hasDerivAt_quad_shift α β x
  cases k with
  | zero =>
    have hlog := (Real.hasDerivAt_log hqne).comp x hqderiv
    convert hlog.const_mul (c / 2) using 1
    · ext t; simp [quadLinearAntideriv, sq]
    · field_simp [hqne]; ring
  | succ k =>
    have hpow : HasDerivAt (fun t : ℝ ↦ ((t - α) ^ 2 + β ^ 2) ^ (k + 1))
        (((k : ℝ) + 1) * ((x - α) ^ 2 + β ^ 2) ^ k * (2 * (x - α))) x := by
      convert hqderiv.pow (k + 1) using 1
      simp
    have hpow_ne : ((x - α) ^ 2 + β ^ 2) ^ (k + 1) ≠ 0 := pow_ne_zero _ hqne
    have hinv := hpow.inv hpow_ne
    convert hinv.const_mul (-(c / (2 * ((k : ℝ) + 1)))) using 1
    · ext t; simp [quadLinearAntideriv, div_eq_mul_inv, pow_succ]
    · have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1, hqne]
      ring

/-- Normalized `IsRatLogArctan` antiderivative of `1 / (u ^ 2 + β ^ 2) ^ (k + 1)` on `ℝ`
for `β ≠ 0`, constructed recursively via integration by parts / derivative reduction. -/
noncomputable def quadConstUnitAntideriv (β : ℝ) : ℕ → ClosedFormExpr
  | 0 => .mul (.const β⁻¹) (.arctan (.div (.var 0) (.const β)))
  | k + 1 =>
    let qExpr : ClosedFormExpr := .add ((ClosedFormExpr.var 0).powNat 2) (.const (β ^ 2))
    let coeff₁ : ℝ := (2 * ((k : ℝ) + 1) * β ^ 2)⁻¹
    let coeff₂ : ℝ := (2 * (k : ℝ) + 1) * coeff₁
    .add (.mul (.const coeff₁) (.div (.var 0) (qExpr.powNat (k + 1))))
      (.mul (.const coeff₂) (quadConstUnitAntideriv β k))

/-- `quadConstUnitAntideriv β k` belongs to the `IsRatLogArctan` fragment. -/
theorem isRatLogArctan_quadConstUnitAntideriv (β : ℝ) (k : ℕ) :
    (quadConstUnitAntideriv β k).IsRatLogArctan := by
  induction k with
  | zero => simp [quadConstUnitAntideriv]
  | succ k ih =>
    simp [quadConstUnitAntideriv, ih, ClosedFormExpr.isRatLogArctan_powNat]

/-- Whenever `β ≠ 0`, `quadConstUnitAntideriv β k` has derivative `1 / (u ^ 2 + β ^ 2) ^ (k + 1)`
at every `u : ℝ`. -/
theorem hasDerivAt_quadConstUnitAntideriv (β : ℝ) (hβ : β ≠ 0) (k : ℕ) (u : ℝ) :
    HasDerivAt (fun t ↦ (quadConstUnitAntideriv β k).eval₁ t)
      (1 / (u ^ 2 + β ^ 2) ^ (k + 1)) u := by
  induction k with
  | zero =>
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / β) β⁻¹ u := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id u).mul_const β⁻¹
    have harctan := hdiv.arctan
    convert harctan.const_mul β⁻¹ using 1
    · ext t; simp [quadConstUnitAntideriv]
    · have hu2 : u ^ 2 + β ^ 2 ≠ 0 := by
        have hp := quad_eval_pos 0 hβ u
        simp only [sub_zero] at hp
        exact hp.ne'
      have h1u : 1 + (u / β) ^ 2 ≠ 0 := by positivity
      field_simp [hβ, hu2, h1u]
      ring
  | succ k ih =>
    have hqpos : 0 < u ^ 2 + β ^ 2 := by simpa using quad_eval_pos 0 hβ u
    have hqne : u ^ 2 + β ^ 2 ≠ 0 := hqpos.ne'
    have hqderiv : HasDerivAt (fun t : ℝ ↦ t ^ 2 + β ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const (β ^ 2)
    have hpow : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + β ^ 2) ^ (k + 1))
        (((k : ℝ) + 1) * (u ^ 2 + β ^ 2) ^ k * (2 * u)) u := by
      convert hqderiv.pow (k + 1) using 1
      simp
    have hpow_ne : (u ^ 2 + β ^ 2) ^ (k + 1) ≠ 0 := pow_ne_zero _ hqne
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
    have hquo := hid.div hpow hpow_ne
    let coeff₁ : ℝ := (2 * ((k : ℝ) + 1) * β ^ 2)⁻¹
    let coeff₂ : ℝ := (2 * (k : ℝ) + 1) * coeff₁
    have hterm₁ := hquo.const_mul coeff₁
    have hterm₂ := ih.const_mul coeff₂
    convert hterm₁.add hterm₂ using 1
    · ext t; simp [quadConstUnitAntideriv, coeff₁, coeff₂, pow_succ]
    · have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hc : 2 * ((k : ℝ) + 1) * β ^ 2 ≠ 0 := by positivity
      dsimp only [coeff₁, coeff₂]
      field_simp [hk1, hβ, hqne, hc]
      ring

/-- Explicit `IsRatLogArctan` antiderivative of `d / ((x - α) ^ 2 + β ^ 2) ^ (k + 1)` on `ℝ`
whenever `β ≠ 0`. -/
noncomputable def quadConstAntideriv (d α β : ℝ) (k : ℕ) : ClosedFormExpr :=
  .mul (.const d) ((quadConstUnitAntideriv β k).comp₁ (.sub (.var 0) (.const α)))

/-- `quadConstAntideriv d α β k` belongs to the `IsRatLogArctan` fragment. -/
theorem isRatLogArctan_quadConstAntideriv (d α β : ℝ) (k : ℕ) :
    (quadConstAntideriv d α β k).IsRatLogArctan := by
  simp [quadConstAntideriv, ClosedFormExpr.isRatLogArctan_comp₁,
    isRatLogArctan_quadConstUnitAntideriv]

/-- Whenever `β ≠ 0`, `quadConstAntideriv d α β k` has derivative
`d / ((x - α) ^ 2 + β ^ 2) ^ (k + 1)` at every `x : ℝ`. -/
theorem hasDerivAt_quadConstAntideriv (d α β : ℝ) (hβ : β ≠ 0) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ (quadConstAntideriv d α β k).eval₁ t)
      (d / ((x - α) ^ 2 + β ^ 2) ^ (k + 1)) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - α) 1 x := (hasDerivAt_id x).sub_const α
  have hcomp := (hasDerivAt_quadConstUnitAntideriv β hβ k (x - α)).comp x hsub
  convert hcomp.const_mul d using 1
  · ext t; simp [quadConstAntideriv]
  · ring

/-- Finite sum of `ClosedFormExpr` values indexed by `Fin k`. -/
noncomputable def sumFinExpr : (k : ℕ) → (Fin k → ClosedFormExpr) → ClosedFormExpr
  | 0, _ => .const 0
  | k + 1, f => .add (sumFinExpr k (fun i ↦ f i.castSucc)) (f (Fin.last k))

/-- Univariate evaluation of `sumFinExpr k f` equals the finite sum of `(f i).eval₁ x`. -/
theorem eval₁_sumFinExpr (k : ℕ) (f : Fin k → ClosedFormExpr) (x : ℝ) :
    (sumFinExpr k f).eval₁ x = ∑ i : Fin k, (f i).eval₁ x := by
  induction k with
  | zero => simp [sumFinExpr]
  | succ k ih =>
    rw [sumFinExpr, ClosedFormExpr.eval₁_add, ih, Fin.sum_univ_castSucc]

/-- `sumFinExpr k f` belongs to `IsRatLogArctan` whenever every summand `f i` does. -/
theorem isRatLogArctan_sumFinExpr (k : ℕ) (f : Fin k → ClosedFormExpr)
    (hf : ∀ i : Fin k, (f i).IsRatLogArctan) : (sumFinExpr k f).IsRatLogArctan := by
  induction k with
  | zero => simp [sumFinExpr]
  | succ k ih =>
    simp [sumFinExpr, ih _ (fun i ↦ hf i.castSucc), hf (Fin.last k)]

/-- Termwise differentiation for `sumFinExpr k f`. -/
theorem hasDerivAt_sumFinExpr (k : ℕ) (f : Fin k → ClosedFormExpr) (g : Fin k → ℝ) (x : ℝ)
    (h : ∀ i : Fin k, HasDerivAt (fun t ↦ (f i).eval₁ t) (g i) x) :
    HasDerivAt (fun t ↦ (sumFinExpr k f).eval₁ t) (∑ i : Fin k, g i) x := by
  induction k with
  | zero => simp [sumFinExpr, hasDerivAt_const]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' := ih (fun i ↦ f i.castSucc) (fun i ↦ g i.castSucc) (fun i ↦ h i.castSucc)
    convert ih'.add (h (Fin.last k)) using 1
    ext t
    simp [sumFinExpr]

end PartialFractionAtoms

section PrimaryFactors

private theorem quad_poly_expand (α β : ℝ) :
    ((X - C α) ^ 2 + C (β ^ 2) : Polynomial ℝ) =
      X ^ 2 + (-C (2 * α) * X + C (α ^ 2 + β ^ 2)) := by
  have h1 : C (2 * α) = (2 : Polynomial ℝ) * C α := by rw [map_mul, map_ofNat]
  have h2 : C (α ^ 2 + β ^ 2) = C α ^ 2 + C (β ^ 2) := by simp
  rw [h1, h2]
  ring

private theorem quad_poly_monic (α β : ℝ) :
    ((X - C α) ^ 2 + C (β ^ 2) : Polynomial ℝ).Monic :=
  ((Polynomial.monic_X_sub_C α).pow 2).add_of_left
    (Polynomial.degree_C_le.trans_lt (by
      rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C]; norm_num))

private theorem quad_poly_degree (α β : ℝ) :
    ((X - C α) ^ 2 + C (β ^ 2) : Polynomial ℝ).degree = 2 := by
  rw [quad_poly_expand]
  compute_degree!

private theorem quad_poly_natDegree (α β : ℝ) :
    ((X - C α) ^ 2 + C (β ^ 2) : Polynomial ℝ).natDegree = 2 := by
  rw [quad_poly_expand]
  compute_degree!

private theorem exists_isRatLogArctan_hasDerivAt_div_X_sub_pow
    (p : Polynomial ℝ) (r : ℝ) (k : ℕ) :
    ∃ E : ClosedFormExpr, E.IsRatLogArctan ∧
      ∀ x : ℝ, x ≠ r → HasDerivAt (fun t ↦ E.eval₁ t) (p.eval x / (x - r) ^ k) x := by
  obtain ⟨Q, R, hRdeg, hp⟩ :=
    Polynomial.eq_quo_mul_pow_add_sum_rem_mul_pow p (Polynomial.monic_X_sub_C r) k
  let term : Fin k → ClosedFormExpr := fun j ↦
    linearRecipAntideriv ((R j).coeff 0) r (k - j.1 - 1)
  refine ⟨.add (.ofPoly (polyAntideriv Q)) (sumFinExpr k term), ?_, fun x hx ↦ ?_⟩
  · simp [ClosedFormExpr.isRatLogArctan_ofPoly, isRatLogArctan_sumFinExpr, term,
      isRatLogArctan_linearRecipAntideriv]
  · have hQ := hasDerivAt_polyAntideriv Q x
    have hsum := hasDerivAt_sumFinExpr k term
      (fun j ↦ (R j).coeff 0 / (x - r) ^ (k - j.1 - 1 + 1)) x
      (fun j ↦ hasDerivAt_linearRecipAntideriv ((R j).coeff 0) r (k - j.1 - 1) hx)
    convert hQ.add hsum using 1
    · ext t; simp
    have hxr : x - r ≠ 0 := sub_ne_zero.mpr hx
    have hpow_ne : (x - r) ^ k ≠ 0 := pow_ne_zero _ hxr
    have hpeval : p.eval x = Q.eval x * (x - r) ^ k +
        ∑ j : Fin k, (R j).coeff 0 * (x - r) ^ j.1 := by
      have hp' := congrArg (Polynomial.eval x) hp
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum]
        at hp'
      refine hp'.trans ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hCj : R j = Polynomial.C ((R j).coeff 0) := by
        by_cases hRj : R j = 0
        · simp [hRj]
        · have hnat0 : (R j).natDegree = 0 := by
            have hd := hRdeg j
            rw [Polynomial.degree_eq_natDegree hRj, Polynomial.degree_X_sub_C] at hd
            exact Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp hd)
          exact Polynomial.eq_C_of_natDegree_eq_zero hnat0
      conv_lhs => rw [hCj, Polynomial.eval_C]
    rw [hpeval, add_div, mul_div_cancel_right₀ _ hpow_ne, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjlt : j.1 < k := j.isLt
    have hpow_eq : (x - r) ^ k = (x - r) ^ (k - j.1 - 1 + 1) * (x - r) ^ j.1 := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_eq]
    have hj_ne : (x - r) ^ j.1 ≠ 0 := pow_ne_zero _ hxr
    have hm_ne : (x - r) ^ (k - j.1 - 1 + 1) ≠ 0 := pow_ne_zero _ hxr
    field_simp [hj_ne, hm_ne]

private theorem eval_eq_linear_shift {R : Polynomial ℝ} (hdeg : R.degree < 2) (α x : ℝ) :
    R.eval x = R.coeff 1 * (x - α) + R.eval α := by
  have hnat : R.natDegree < 2 := by
    by_cases hR : R = 0
    · simp [hR]
    · rw [Polynomial.degree_eq_natDegree hR] at hdeg
      exact WithBot.coe_lt_coe.mp hdeg
  have hsum := Polynomial.eval_eq_sum_range' hnat
  simp only [hsum x, hsum α, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private theorem exists_isRatLogArctan_hasDerivAt_div_quad_pow
    (p : Polynomial ℝ) (α β : ℝ) (hβ : β ≠ 0) (k : ℕ) :
    ∃ E : ClosedFormExpr, E.IsRatLogArctan ∧
      ∀ x : ℝ, HasDerivAt (fun t ↦ E.eval₁ t)
        (p.eval x / ((x - α) ^ 2 + β ^ 2) ^ k) x := by
  let Q₀ : Polynomial ℝ := (X - C α) ^ 2 + C (β ^ 2)
  have hQ₀_monic : Q₀.Monic := quad_poly_monic α β
  have hQ₀_deg : Q₀.degree = 2 := quad_poly_degree α β
  obtain ⟨Q, R, hRdeg, hp⟩ := Polynomial.eq_quo_mul_pow_add_sum_rem_mul_pow p hQ₀_monic k
  let term : Fin k → ClosedFormExpr := fun j ↦
    .add (quadLinearAntideriv ((R j).coeff 1) α β (k - j.1 - 1))
      (quadConstAntideriv ((R j).eval α) α β (k - j.1 - 1))
  refine ⟨.add (.ofPoly (polyAntideriv Q)) (sumFinExpr k term), ?_, fun x ↦ ?_⟩
  · simp [ClosedFormExpr.isRatLogArctan_ofPoly, isRatLogArctan_sumFinExpr, term,
      isRatLogArctan_quadLinearAntideriv, isRatLogArctan_quadConstAntideriv]
  · have hQ := hasDerivAt_polyAntideriv Q x
    have hsum := hasDerivAt_sumFinExpr k term
      (fun j ↦ (R j).coeff 1 * (x - α) / ((x - α) ^ 2 + β ^ 2) ^ (k - j.1 - 1 + 1) +
        (R j).eval α / ((x - α) ^ 2 + β ^ 2) ^ (k - j.1 - 1 + 1)) x
      (fun j ↦ by
        convert (hasDerivAt_quadLinearAntideriv ((R j).coeff 1) α β hβ (k - j.1 - 1) x).add
          (hasDerivAt_quadConstAntideriv ((R j).eval α) α β hβ (k - j.1 - 1) x) using 1
        ext t; simp [term])
    convert hQ.add hsum using 1
    · ext t; simp
    have hqne : (x - α) ^ 2 + β ^ 2 ≠ 0 := (quad_eval_pos α hβ x).ne'
    have hpow_ne : ((x - α) ^ 2 + β ^ 2) ^ k ≠ 0 := pow_ne_zero _ hqne
    have hpeval : p.eval x = Q.eval x * ((x - α) ^ 2 + β ^ 2) ^ k +
        ∑ j : Fin k, ((R j).coeff 1 * (x - α) + (R j).eval α) *
          ((x - α) ^ 2 + β ^ 2) ^ j.1 := by
      have hp' := congrArg (Polynomial.eval x) hp
      simp only [Q₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum]
        at hp'
      refine hp'.trans ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (R j).degree < 2 := hQ₀_deg ▸ hRdeg j
      rw [eval_eq_linear_shift hj α x]
    rw [hpeval, add_div, mul_div_cancel_right₀ _ hpow_ne, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjlt : j.1 < k := j.isLt
    have hpow_eq : ((x - α) ^ 2 + β ^ 2) ^ k =
        ((x - α) ^ 2 + β ^ 2) ^ (k - j.1 - 1 + 1) * ((x - α) ^ 2 + β ^ 2) ^ j.1 := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_eq]
    have hj_ne : ((x - α) ^ 2 + β ^ 2) ^ j.1 ≠ 0 := pow_ne_zero _ hqne
    have hm_ne : ((x - α) ^ 2 + β ^ 2) ^ (k - j.1 - 1 + 1) ≠ 0 := pow_ne_zero _ hqne
    field_simp [hj_ne, hm_ne]

end PrimaryFactors

section MainTheorem

private theorem irreducible_quad_of_im_ne_zero (α : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    Irreducible ((X - C α) ^ 2 + C (β ^ 2) : Polynomial ℝ) := by
  let Q₀ : Polynomial ℝ := (X - C α) ^ 2 + C (β ^ 2)
  have hQ₀_monic : Q₀.Monic := quad_poly_monic α β
  have hQ₀_deg : Q₀.natDegree = 2 := quad_poly_natDegree α β
  refine (hQ₀_monic.irreducible_iff_natDegree).mpr ⟨fun h ↦ by
      have hn := congrArg Polynomial.natDegree h
      simp [hQ₀_deg] at hn, ?_⟩
  intro f g hf hg hmul
  by_contra! hdeg
  have hdeg_sum : f.natDegree + g.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hf.ne_zero hg.ne_zero, hmul, hQ₀_deg]
  have hf1 : f.natDegree = 1 := by omega
  have hfc1 : f.coeff 1 ≠ 0 := by
    rw [← hf1]; exact Polynomial.leadingCoeff_ne_zero.mpr hf.ne_zero
  have hf_eq : f = Polynomial.C (f.coeff 1) * X + Polynomial.C (f.coeff 0) := by
    conv_lhs => rw [Polynomial.as_sum_range' f 2 (by omega)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Polynomial.monomial_zero_left, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one, add_comm]
  let r : ℝ := -(f.coeff 0) / f.coeff 1
  have hfr : f.eval r = 0 := by
    rw [hf_eq]
    simp only [r, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hfc1]
    ring
  have hQ0r : Q₀.eval r = 0 := by rw [← hmul, Polynomial.eval_mul, hfr, zero_mul]
  have hpos : 0 < Q₀.eval r := by
    simpa [Q₀] using quad_eval_pos α hβ r
  linarith

private theorem exists_max_pow_dvd {Q₀ q : Polynomial ℝ} (hQ₀_deg : 0 < Q₀.natDegree)
    (hq : q ≠ 0) (hdvd : Q₀ ∣ q) :
    ∃ k : ℕ, 0 < k ∧ Q₀ ^ k ∣ q ∧ ¬ Q₀ ^ (k + 1) ∣ q := by
  have hex : ∃ m : ℕ, ¬ Q₀ ^ m ∣ q := by
    refine ⟨q.natDegree + 1, fun hm ↦ ?_⟩
    have hle := Polynomial.natDegree_le_of_dvd hm hq
    have hQ0_ne : Q₀ ≠ 0 := fun h ↦ by simp [h] at hQ₀_deg
    have hlc : Q₀.leadingCoeff ^ (q.natDegree + 1) ≠ 0 :=
      pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hQ0_ne)
    rw [Polynomial.natDegree_pow' hlc] at hle
    have hmul_le : q.natDegree + 1 ≤ (q.natDegree + 1) * Q₀.natDegree :=
      Nat.le_mul_of_pos_right _ hQ₀_deg
    omega
  classical
  let m := Nat.find hex
  have hm_not : ¬ Q₀ ^ m ∣ q := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0, pow_zero] at hm_not; exact hm_not (one_dvd q)
  have hm1 : m ≠ 1 := by
    intro h1; rw [h1, pow_one] at hm_not; exact hm_not hdvd
  have hm_ge : 2 ≤ m := by omega
  refine ⟨m - 1, by omega, ?_, ?_⟩
  · exact Nat.find_min hex (by omega) |> of_not_not
  · simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using hm_not

private theorem exists_isRatLogArctan_hasDerivAt_div_monic_aux :
    ∀ n : ℕ, ∀ p q : Polynomial ℝ, q.Monic → q.natDegree ≤ n →
      ∃ E : ClosedFormExpr, E.IsRatLogArctan ∧
        ∀ x : ℝ, q.eval x ≠ 0 → HasDerivAt (fun t ↦ E.eval₁ t) (p.eval x / q.eval x) x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p q hq_monic hq_deg
    by_cases hdeg0 : q.natDegree = 0
    · have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hdeg0
      refine ⟨.ofPoly (polyAntideriv p), ClosedFormExpr.isRatLogArctan_ofPoly _, fun x _ ↦ ?_⟩
      simpa [hq1] using hasDerivAt_polyAntideriv p x
    · by_cases hreal : ∃ r : ℝ, q.IsRoot r
      · obtain ⟨r, hr⟩ := hreal
        set k := q.rootMultiplicity r
        have hk_pos : 0 < k := (Polynomial.rootMultiplicity_pos hq_monic.ne_zero).mpr hr
        let q₁ := q /ₘ (X - C r) ^ k
        have hq_eq : (X - C r) ^ k * q₁ = q :=
          Polynomial.pow_mul_divByMonic_rootMultiplicity_eq q r
        have hg₁_monic : ((X - C r) ^ k).Monic := (Polynomial.monic_X_sub_C r).pow k
        have hq₁_monic : q₁.Monic := by
          rw [Polynomial.Monic, ← hq_monic.leadingCoeff, ← hq_eq, Polynomial.leadingCoeff_mul,
            hg₁_monic.leadingCoeff, one_mul]
        have hq₁_r : q₁.eval r ≠ 0 :=
          Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero r hq_monic.ne_zero
        have hcop₁ : IsCoprime (X - C r) q₁ := by
          have hdiv : Polynomial.C (q₁.eval r) + (X - C r) * (q₁ /ₘ (X - C r)) = q₁ := by
            rw [← Polynomial.modByMonic_X_sub_C_eq_C_eval q₁ r,
              Polynomial.modByMonic_add_div q₁ (X - C r)]
          refine ⟨-(q₁ /ₘ (X - C r)) * Polynomial.C (q₁.eval r)⁻¹,
            Polynomial.C (q₁.eval r)⁻¹, ?_⟩
          calc
            -(q₁ /ₘ (X - C r)) * C (q₁.eval r)⁻¹ * (X - C r) + C (q₁.eval r)⁻¹ * q₁
              = C (q₁.eval r)⁻¹ * (q₁ - (X - C r) * (q₁ /ₘ (X - C r))) := by ring
            _ = C (q₁.eval r)⁻¹ * C (q₁.eval r) := by
              congr 1; exact (eq_sub_of_add_eq hdiv).symm
            _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hq₁_r, map_one]
        have hcop : IsCoprime ((X - C r) ^ k) q₁ := hcop₁.pow_left
        obtain ⟨u, v, huv⟩ := hcop
        have hq₁_deg : q₁.natDegree < n := by
          have hsum : ((X - C r) ^ k).natDegree + q₁.natDegree = q.natDegree := by
            rw [← Polynomial.natDegree_mul hg₁_monic.ne_zero hq₁_monic.ne_zero, hq_eq]
          have hdeg_g₁ : ((X - C r) ^ k).natDegree = k := by simp
          omega
        obtain ⟨E₁, hE₁_rat, hE₁_deriv⟩ :=
          exists_isRatLogArctan_hasDerivAt_div_X_sub_pow (p * v) r k
        obtain ⟨E₂, hE₂_rat, hE₂_deriv⟩ :=
          ih q₁.natDegree hq₁_deg (p * u) q₁ hq₁_monic le_rfl
        refine ⟨.add E₁ E₂, by simp [hE₁_rat, hE₂_rat], fun x hqx ↦ ?_⟩
        have hq_eval : (x - r) ^ k * q₁.eval x = q.eval x := by
          have := congrArg (Polynomial.eval x) hq_eq
          simpa using this
        have hxr : x ≠ r := fun h ↦
          hqx (by rw [← hq_eval, h, sub_self, zero_pow hk_pos.ne', zero_mul])
        have hq₁x : q₁.eval x ≠ 0 := fun h ↦ hqx (by rw [← hq_eval, h, mul_zero])
        have hpow_ne : (x - r) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hxr)
        convert (hE₁_deriv x hxr).add (hE₂_deriv x hq₁x) using 1
        · ext t; simp
        have huvx : u.eval x * (x - r) ^ k + v.eval x * q₁.eval x = 1 := by
          have := congrArg (Polynomial.eval x) huv
          simpa using this
        rw [← hq_eval]
        simp only [Polynomial.eval_mul]
        field_simp [hpow_ne, hq₁x]
        conv_lhs => rw [← mul_one (p.eval x), ← huvx]
        ring
      · have hC_deg : 0 < (q.map (algebraMap ℝ ℂ)).degree := by
          rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
          exact Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg0)
        obtain ⟨z, hz⟩ := Complex.exists_root hC_deg
        have hzaeval : Polynomial.aeval z q = 0 := by
          simpa [Polynomial.aeval_def] using hz
        have hzim : z.im ≠ 0 := by
          intro him
          apply hreal
          refine ⟨z.re, ?_⟩
          have hzre : (z.re : ℂ) = z := Complex.ext rfl him.symm
          have h0 : ((q.eval z.re : ℝ) : ℂ) = 0 := by
            rw [← Complex.coe_algebraMap,
              ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
              Complex.coe_algebraMap, hzre, hzaeval]
          exact Complex.ofReal_eq_zero.mp h0
        let α : ℝ := z.re
        let β : ℝ := z.im
        let Q₀ : Polynomial ℝ := (X - C α) ^ 2 + C (β ^ 2)
        have hQ₀_eq : Q₀ = X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) := by
          have hnorm : α ^ 2 + β ^ 2 = ‖z‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp [α, β, sq]
          have h1 : C (2 * α) = (2 : Polynomial ℝ) * C α := by rw [map_mul, map_ofNat]
          have h2 : C (α ^ 2 + β ^ 2) = C α ^ 2 + C (β ^ 2) := by simp
          rw [← hnorm]
          change (X - C α) ^ 2 + C (β ^ 2) = X ^ 2 - C (2 * α) * X + C (α ^ 2 + β ^ 2)
          rw [h1, h2]
          ring
        have hdvd : Q₀ ∣ q := by
          rw [hQ₀_eq]
          exact Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero q hzaeval hzim
        have hQ₀_monic : Q₀.Monic := quad_poly_monic α β
        have hQ₀_deg : Q₀.natDegree = 2 := quad_poly_natDegree α β
        obtain ⟨k, hk_pos, hkdvd, hk_ndvd⟩ :=
          exists_max_pow_dvd (by omega : 0 < Q₀.natDegree) hq_monic.ne_zero hdvd
        let q₁ := q /ₘ (Q₀ ^ k)
        have hg₁_monic : (Q₀ ^ k).Monic := hQ₀_monic.pow k
        have hq_eq : Q₀ ^ k * q₁ = q := by
          have hmod := (Polynomial.modByMonic_eq_zero_iff_dvd hg₁_monic).mpr hkdvd
          have hadd := Polynomial.modByMonic_add_div q (Q₀ ^ k)
          rw [hmod, zero_add] at hadd
          exact hadd
        have hq₁_monic : q₁.Monic := by
          rw [Polynomial.Monic, ← hq_monic.leadingCoeff, ← hq_eq, Polynomial.leadingCoeff_mul,
            hg₁_monic.leadingCoeff, one_mul]
        have hndvd_q₁ : ¬ Q₀ ∣ q₁ := by
          intro h
          apply hk_ndvd
          rw [← hq_eq, pow_succ]
          exact mul_dvd_mul_left (Q₀ ^ k) h
        have hQ₀_irred : Irreducible Q₀ := irreducible_quad_of_im_ne_zero α hzim
        have hcop₁ : IsCoprime Q₀ q₁ :=
          (EuclideanDomain.dvd_or_coprime Q₀ q₁ hQ₀_irred).resolve_left hndvd_q₁
        have hcop : IsCoprime (Q₀ ^ k) q₁ := hcop₁.pow_left
        obtain ⟨u, v, huv⟩ := hcop
        have hq₁_deg : q₁.natDegree < n := by
          have hsum : (Q₀ ^ k).natDegree + q₁.natDegree = q.natDegree := by
            rw [← Polynomial.natDegree_mul hg₁_monic.ne_zero hq₁_monic.ne_zero, hq_eq]
          have hdeg_g₁ : (Q₀ ^ k).natDegree = 2 * k := by
            rw [hQ₀_monic.natDegree_pow, hQ₀_deg]; ring
          omega
        obtain ⟨E₁, hE₁_rat, hE₁_deriv⟩ :=
          exists_isRatLogArctan_hasDerivAt_div_quad_pow (p * v) α β hzim k
        obtain ⟨E₂, hE₂_rat, hE₂_deriv⟩ :=
          ih q₁.natDegree hq₁_deg (p * u) q₁ hq₁_monic le_rfl
        refine ⟨.add E₁ E₂, by simp [hE₁_rat, hE₂_rat], fun x hqx ↦ ?_⟩
        have hQ₀_eval : Q₀.eval x = (x - α) ^ 2 + β ^ 2 := by
          simp [Q₀]
        have hq_eval : ((x - α) ^ 2 + β ^ 2) ^ k * q₁.eval x = q.eval x := by
          have := congrArg (Polynomial.eval x) hq_eq
          simpa [hQ₀_eval] using this
        have hq₁x : q₁.eval x ≠ 0 := fun h ↦ hqx (by rw [← hq_eval, h, mul_zero])
        have hpow_ne : ((x - α) ^ 2 + β ^ 2) ^ k ≠ 0 :=
          pow_ne_zero _ (quad_eval_pos α hzim x).ne'
        convert (hE₁_deriv x).add (hE₂_deriv x hq₁x) using 1
        · ext t; simp
        have huvx : u.eval x * ((x - α) ^ 2 + β ^ 2) ^ k + v.eval x * q₁.eval x = 1 := by
          have := congrArg (Polynomial.eval x) huv
          simpa [hQ₀_eval] using this
        rw [← hq_eval]
        simp only [Polynomial.eval_mul]
        field_simp [hpow_ne, hq₁x]
        conv_lhs => rw [← mul_one (p.eval x), ← huvx]
        ring

/-- Every real rational function `p(x) / q(x)` with `q ≠ 0` admits a single `IsRatLogArctan`
antiderivative valid at every `x : ℝ` where `q.eval x ≠ 0`. -/
theorem exists_isRatLogArctan_hasDerivAt_div_poly_ne_zero
    {p q : Polynomial ℝ} (hq : q ≠ 0) :
    ∃ E : ClosedFormExpr, E.IsRatLogArctan ∧
      ∀ x : ℝ, q.eval x ≠ 0 → HasDerivAt (fun t ↦ E.eval₁ t) (p.eval x / q.eval x) x := by
  let lc := q.leadingCoeff
  have hlc : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  let q₁ := q * Polynomial.C lc⁻¹
  have hq₁_monic : q₁.Monic := Polynomial.monic_mul_leadingCoeff_inv hq
  obtain ⟨E, hE_rat, hE_deriv⟩ := exists_isRatLogArctan_hasDerivAt_div_monic_aux
    q₁.natDegree (Polynomial.C lc⁻¹ * p) q₁ hq₁_monic le_rfl
  refine ⟨E, hE_rat, fun x hqx ↦ ?_⟩
  have hq₁x : q₁.eval x ≠ 0 := by
    simp [q₁, hqx, hlc]
  convert hE_deriv x hq₁x using 1
  simp only [q₁, Polynomial.eval_mul, Polynomial.eval_C]
  field_simp [hlc, hqx]

/-- Every real rational function `p(x) / q(x)` on a pole-free open interval `Set.Ioo a b` admits
an elementary `IsRatLogArctan` antiderivative on `Set.Ioo a b`. -/
theorem exists_isRatLogArctan_hasDerivAt_div_poly
    {p q : Polynomial ℝ} {a b : ℝ} (hab : a < b) (hq : ∀ x ∈ Set.Ioo a b, q.eval x ≠ 0) :
    ∃ E : ClosedFormExpr, E.IsRatLogArctan ∧
      ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t ↦ E.eval₁ t) (p.eval x / q.eval x) x := by
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hq_ne : q ≠ 0 := fun h0 ↦ hq ((a + b) / 2) hmid (by simp [h0])
  obtain ⟨E, hE_rat, hE_deriv⟩ := exists_isRatLogArctan_hasDerivAt_div_poly_ne_zero (p := p) hq_ne
  exact ⟨E, hE_rat, fun x hx ↦ hE_deriv x (hq x hx)⟩

/-- Definite-integral Fundamental Theorem of Calculus corollary for real rational functions on
`Set.uIcc a b`: whenever `q` does not vanish on `Set.uIcc a b`, there exists an `IsRatLogArctan`
antiderivative `E` evaluating `∫ x in a..b, p.eval x / q.eval x = E.eval₁ b - E.eval₁ a`. -/
theorem exists_isRatLogArctan_intervalIntegral_div_poly
    {p q : Polynomial ℝ} {a b : ℝ} (hq : ∀ x ∈ Set.uIcc a b, q.eval x ≠ 0) :
    ∃ E : ClosedFormExpr, E.IsRatLogArctan ∧
      (∀ x ∈ Set.uIcc a b, HasDerivAt (fun t ↦ E.eval₁ t) (p.eval x / q.eval x) x) ∧
      ∫ x in a..b, p.eval x / q.eval x = E.eval₁ b - E.eval₁ a := by
  have hq_ne : q ≠ 0 := fun h0 ↦ hq a Set.left_mem_uIcc (by simp [h0])
  obtain ⟨E, hE_rat, hE_deriv⟩ := exists_isRatLogArctan_hasDerivAt_div_poly_ne_zero (p := p) hq_ne
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ E.eval₁ t) (p.eval x / q.eval x) x :=
    fun x hx ↦ hE_deriv x (hq x hx)
  have hcont : ContinuousOn (fun x ↦ p.eval x / q.eval x) (Set.uIcc a b) :=
    p.continuous.continuousOn.div q.continuous.continuousOn hq
  refine ⟨E, hE_rat, hderiv, ?_⟩
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

end MainTheorem

section Witnesses

-- Concrete `IsRatLogArctan` antiderivative and definite-integral witness for `1 / (x ^ 2 + 1)`.
example :
    let E : ClosedFormExpr := .arctan (.var 0)
    E.IsRatLogArctan ∧
    (∀ x : ℝ, HasDerivAt (fun t ↦ E.eval₁ t) (1 / (x ^ 2 + 1)) x) ∧
    ∫ x in (0 : ℝ)..1, 1 / (x ^ 2 + 1) = Real.pi / 4 := by
  refine ⟨by simp, fun x ↦ ?_, ?_⟩
  · simpa [add_comm] using Real.hasDerivAt_arctan x
  · have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ Real.arctan t) (1 / (x ^ 2 + 1)) x :=
      fun x _ ↦ by simpa [add_comm] using Real.hasDerivAt_arctan x
    have hcont : ContinuousOn (fun x : ℝ ↦ 1 / (x ^ 2 + 1)) (Set.uIcc 0 1) := by
      fun_prop (disch := intro x _; positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp

-- Concrete `IsRatLogArctan` antiderivative and definite-integral witness for
-- `1 / (x ^ 2 + 1) ^ 2`.
example :
    let E : ClosedFormExpr := quadConstUnitAntideriv 1 1
    E.IsRatLogArctan ∧
    (∀ x : ℝ, HasDerivAt (fun t ↦ E.eval₁ t) (1 / (x ^ 2 + 1) ^ 2) x) ∧
    ∫ x in (0 : ℝ)..1, 1 / (x ^ 2 + 1) ^ 2 = 1 / 4 + Real.pi / 8 := by
  refine ⟨isRatLogArctan_quadConstUnitAntideriv 1 1, fun x ↦ ?_, ?_⟩
  · simpa using hasDerivAt_quadConstUnitAntideriv 1 one_ne_zero 1 x
  · have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ (quadConstUnitAntideriv 1 1).eval₁ t)
          (1 / (x ^ 2 + 1) ^ 2) x :=
      fun x _ ↦ by simpa using hasDerivAt_quadConstUnitAntideriv 1 one_ne_zero 1 x
    have hcont : ContinuousOn (fun x : ℝ ↦ 1 / (x ^ 2 + 1) ^ 2) (Set.uIcc 0 1) := by
      fun_prop (disch := intro x _; positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp only [quadConstUnitAntideriv, ClosedFormExpr.eval₁_add, ClosedFormExpr.eval₁_mul,
      ClosedFormExpr.eval₁_const, ClosedFormExpr.eval₁_div, ClosedFormExpr.eval₁_var,
      ClosedFormExpr.eval₁_powNat, ClosedFormExpr.eval₁_arctan]
    norm_num [Real.arctan_one, Real.arctan_zero]
    ring

/-- Pole-sharpness witness: no real function `F : ℝ → ℝ` (hence no `ClosedFormExpr`) satisfies
`HasDerivAt F (1 / x) x` everywhere on `Set.Ioo (-1 : ℝ) 1`, showing that the pole-free hypothesis
in `exists_isRatLogArctan_hasDerivAt_div_poly` is sharp. -/
theorem not_exists_hasDerivAt_inv_Ioo :
    ¬ ∃ F : ℝ → ℝ, ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (1 / x) x := by
  rintro ⟨F, hF⟩
  have hF0 : ContinuousAt F 0 := (hF 0 ⟨by norm_num, by norm_num⟩).continuousAt
  have htend_rhs : Filter.Tendsto (fun ε ↦ F (1 / 2) - F ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (F (1 / 2) - F 0)) :=
    (tendsto_const_nhds.sub (hF0.tendsto.mono_left nhdsWithin_le_nhds))
  have heq : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Real.log (1 / 2) - Real.log ε = F (1 / 2) - F ε := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have hsub : Set.uIcc ε (1 / 2) ⊆ Set.Ioo (-1) 1 := by
      rw [Set.uIcc_of_le hε.2.le]
      intro t ht
      exact ⟨by linarith [ht.1, hε.1], by linarith [ht.2]⟩
    have hderiv : ∀ t ∈ Set.uIcc ε (1 / 2), HasDerivAt F (t⁻¹) t :=
      fun t ht ↦ by simpa [one_div] using hF t (hsub ht)
    have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.uIcc ε (1 / 2)) := by
      rw [Set.uIcc_of_le hε.2.le]
      exact continuousOn_inv₀.mono fun t ht ↦ ne_of_gt (by linarith [ht.1, hε.1])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [integral_inv_of_pos hε.1 (by norm_num)] at hftc
    rw [Real.log_div (by norm_num) hε.1.ne'] at hftc
    exact hftc
  have htend_lhs : Filter.Tendsto (fun ε ↦ Real.log (1 / 2) - Real.log ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (F (1 / 2) - F 0)) :=
    htend_rhs.congr' (heq.mono fun _ h ↦ h.symm)
  have htop : Filter.Tendsto (fun ε : ℝ ↦ Real.log (1 / 2) - Real.log ε)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hneg : Filter.Tendsto (fun ε : ℝ ↦ -Real.log ε)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [Filter.tendsto_atTop.mp hneg (B - Real.log (1 / 2))] with ε hε
    linarith
  exact not_tendsto_nhds_of_tendsto_atTop htop _ htend_lhs

end Witnesses

end PaperLib.ElementaryIntegration
