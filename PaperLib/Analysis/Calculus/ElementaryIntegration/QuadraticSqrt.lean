/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.ElementaryIntegration.ClosedForm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Calculus.ElementaryIntegration.RationalAntideriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Euler's Substitutions and Elementary Antiderivatives for Quadratic Radical Integrands

Constructive formalization under standard Lean axioms of Euler's substitutions reducing every
integrand `(p(x) / q(x)) * √(c * x ^ 2 + d * x + e)` (`p q : Polynomial ℝ`) on a pole-free,
strictly positive open interval `Set.Ioo a b` to a real rational function and hence to an
elementary `ClosedFormExpr` antiderivative, together with the `intervalIntegral` Fundamental
Theorem of Calculus corollary on `Set.uIcc a b`.

## Main declarations

* `PaperLib.ElementaryIntegration.homogSubst`,
  `PaperLib.ElementaryIntegration.eval_homogSubst`: polynomial homogenization for rational
  substitutions `x = N(t) / D(t)`.
* `PaperLib.ElementaryIntegration.exists_closedForm_hasDerivAt_div_poly_mul_sqrt_quadratic`:
  singularity-free 5-case Euler substitution theorem producing an elementary `ClosedFormExpr`
  antiderivative on `Set.Ioo a b`.
* `PaperLib.ElementaryIntegration.exists_closedForm_intervalIntegral_div_poly_mul_sqrt_quadratic`:
  definite-integral FTC corollary on `Set.uIcc a b`.
* `PaperLib.ElementaryIntegration.not_pos_quadratic_neg_disc_nonpos`: impossibility of strict
  positivity when `c < 0` and `d ^ 2 - 4 * c * e ≤ 0`.

## References

* Manuel Bronstein, *Symbolic Integration I: Transcendental Functions*, Springer, 1997,
  doi:10.1007/978-3-662-03386-9.
* Elena Anne Marchisotto and Gholam-Ali Zakeri, "An Invitation to Integration in Finite Terms",
  *College Math. J.* 25 (1994), 295–308, doi:10.1080/07468342.1994.11973625.
* Walter Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987.
-/

public section

namespace PaperLib.ElementaryIntegration

open Polynomial Set

section Homogenization

/-- Degree-`m` homogenized substitution numerator `∑ i ≤ m, f_i * num ^ i * den ^ (m - i)`. -/
noncomputable def homogSubst (f : Polynomial ℝ) (m : ℕ) (num den : Polynomial ℝ) :
    Polynomial ℝ :=
  ∑ i ∈ Finset.range (m + 1), Polynomial.C (f.coeff i) * num ^ i * den ^ (m - i)

/-- Definitional unfolding of `homogSubst`. -/
theorem homogSubst_def (f : Polynomial ℝ) (m : ℕ) (num den : Polynomial ℝ) :
    homogSubst f m num den =
      ∑ i ∈ Finset.range (m + 1), Polynomial.C (f.coeff i) * num ^ i * den ^ (m - i) := by rfl

/-- Evaluation of `homogSubst f m num den` at `t` with `den.eval t ≠ 0` equals
`(den.eval t) ^ m * f.eval (num.eval t / den.eval t)` whenever `f.natDegree ≤ m`. -/
theorem eval_homogSubst {f : Polynomial ℝ} {m : ℕ} (hf : f.natDegree ≤ m)
    (num den : Polynomial ℝ) {t : ℝ} (hden : den.eval t ≠ 0) :
    (homogSubst f m num den).eval t = (den.eval t) ^ m * f.eval (num.eval t / den.eval t) := by
  rw [homogSubst_def, Polynomial.eval_finsetSum]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hexp : m = (m - i) + i := by omega
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, div_pow]
  conv_rhs => rw [hexp, pow_add]
  field_simp [hden]

private theorem euler_subst_bridge {p q : Polynomial ℝ} {c d e a b : ℝ}
    (hab : a < b) (hq : ∀ x ∈ Set.Ioo a b, q.eval x ≠ 0)
    (T : ClosedFormExpr) (t' : ℝ → ℝ) (N_x D_x P_w Q_w : Polynomial ℝ)
    (hT : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun s ↦ T.eval₁ s) (t' x) x)
    (hDx : ∀ x ∈ Set.Ioo a b, D_x.eval (T.eval₁ x) ≠ 0)
    (hx_eq : ∀ x ∈ Set.Ioo a b, N_x.eval (T.eval₁ x) / D_x.eval (T.eval₁ x) = x)
    (hQw : ∀ x ∈ Set.Ioo a b, Q_w.eval (T.eval₁ x) ≠ 0)
    (hr_eq : ∀ x ∈ Set.Ioo a b,
      (P_w.eval (T.eval₁ x) / Q_w.eval (T.eval₁ x)) * t' x =
        Real.sqrt (c * x ^ 2 + d * x + e)) :
    ∃ E : ClosedFormExpr, ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun s ↦ E.eval₁ s)
        ((p.eval x / q.eval x) * Real.sqrt (c * x ^ 2 + d * x + e)) x := by
  let m := max p.natDegree q.natDegree
  let P_t := homogSubst p m N_x D_x * P_w
  let Q_t := homogSubst q m N_x D_x * Q_w
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hQt_ne : ∀ x ∈ Set.Ioo a b, Q_t.eval (T.eval₁ x) ≠ 0 := by
    intro x hx
    simp only [Q_t, Polynomial.eval_mul]
    rw [eval_homogSubst (le_max_right _ _) N_x D_x (hDx x hx), hx_eq x hx]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero m (hDx x hx)) (hq x hx)) (hQw x hx)
  have hQt0 : Q_t ≠ 0 := fun h0 ↦ hQt_ne ((a + b) / 2) hmid (by simp [h0])
  obtain ⟨F, _, hF_deriv⟩ := exists_isRatLogArctan_hasDerivAt_div_poly_ne_zero (p := P_t) hQt0
  refine ⟨F.comp₁ T, fun x hx ↦ ?_⟩
  have hF_x := hF_deriv (T.eval₁ x) (hQt_ne x hx)
  have hcomp := hF_x.comp x (hT x hx)
  convert hcomp using 1
  · ext s; simp
  · have hDx_ne : D_x.eval (T.eval₁ x) ≠ 0 := hDx x hx
    have hDm_ne : (D_x.eval (T.eval₁ x)) ^ m ≠ 0 := pow_ne_zero m hDx_ne
    have hqx : q.eval x ≠ 0 := hq x hx
    have hQwx : Q_w.eval (T.eval₁ x) ≠ 0 := hQw x hx
    simp only [P_t, Q_t, Polynomial.eval_mul]
    rw [eval_homogSubst (le_max_left _ _) N_x D_x hDx_ne,
      eval_homogSubst (le_max_right _ _) N_x D_x hDx_ne, hx_eq x hx]
    rw [← hr_eq x hx]
    have hdiv : ((D_x.eval (T.eval₁ x) ^ m * p.eval x) * P_w.eval (T.eval₁ x)) /
        ((D_x.eval (T.eval₁ x) ^ m * q.eval x) * Q_w.eval (T.eval₁ x)) =
        (p.eval x / q.eval x) * (P_w.eval (T.eval₁ x) / Q_w.eval (T.eval₁ x)) := by
      field_simp [hDm_ne, hqx, hQwx]
    rw [hdiv, mul_assoc]

end Homogenization

section EulerCases

private theorem case_c0_dne0 {p q : Polynomial ℝ} {d e a b : ℝ}
    (hab : a < b) (hq : ∀ x ∈ Set.Ioo a b, q.eval x ≠ 0)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < 0 * x ^ 2 + d * x + e) (hd : d ≠ 0) :
    ∃ E : ClosedFormExpr, ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun s ↦ E.eval₁ s)
        ((p.eval x / q.eval x) * Real.sqrt (0 * x ^ 2 + d * x + e)) x := by
  let T : ClosedFormExpr := .sqrt (.add (.mul (.const d) (.var 0)) (.const e))
  let t' : ℝ → ℝ := fun x ↦ d / (2 * Real.sqrt (d * x + e))
  let N_x : Polynomial ℝ := Polynomial.C d⁻¹ * (X ^ 2 - Polynomial.C e)
  let D_x : Polynomial ℝ := 1
  let P_w : Polynomial ℝ := Polynomial.C (2 * d⁻¹) * X ^ 2
  let Q_w : Polynomial ℝ := 1
  refine euler_subst_bridge hab hq T t' N_x D_x P_w Q_w ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hxpos : 0 < d * x + e := by simpa using hpos x hx
    have hlin : HasDerivAt (fun s : ℝ ↦ d * s + e) d x := by
      simpa using ((hasDerivAt_id x).const_mul d).add_const e
    convert hlin.sqrt hxpos.ne' using 1
    ext s; simp [T]
  · intro _ _; simp [D_x]
  · intro x hx
    have hxpos : 0 < d * x + e := by simpa using hpos x hx
    have hTval : T.eval₁ x = Real.sqrt (d * x + e) := by simp [T]
    simp only [N_x, D_x, Polynomial.eval_one, div_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hTval, Real.sq_sqrt hxpos.le]
    field_simp [hd]
    ring
  · intro _ _; simp [Q_w]
  · intro x hx
    have hxpos : 0 < d * x + e := by simpa using hpos x hx
    have hs_pos : 0 < Real.sqrt (d * x + e) := Real.sqrt_pos.mpr hxpos
    have hTval : T.eval₁ x = Real.sqrt (d * x + e) := by simp [T]
    simp only [P_w, Q_w, t', Polynomial.eval_one, div_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hTval, zero_mul, zero_add]
    field_simp [hd, hs_pos.ne']

private theorem case_cpos_disc_neg {p q : Polynomial ℝ} {c d e a b : ℝ}
    (hab : a < b) (hq : ∀ x ∈ Set.Ioo a b, q.eval x ≠ 0)
    (hc : 0 < c) (hΔ : d ^ 2 - 4 * c * e < 0) :
    ∃ E : ClosedFormExpr, ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun s ↦ E.eval₁ s)
        ((p.eval x / q.eval x) * Real.sqrt (c * x ^ 2 + d * x + e)) x := by
  let α : ℝ := -d / (2 * c)
  let μ : ℝ := -(d ^ 2 - 4 * c * e) / (4 * c)
  have hμ : 0 < μ := div_pos (neg_pos.mpr hΔ) (by positivity)
  have hsq_id : ∀ x : ℝ, c * x ^ 2 + d * x + e = c * (x - α) ^ 2 + μ := by
    intro x; simp only [α, μ]; field_simp [hc.ne']; ring
  let sc := Real.sqrt c
  have hsc : 0 < sc := Real.sqrt_pos.mpr hc
  let Rexpr : ClosedFormExpr :=
    .add (.add (.mul (.const c) ((ClosedFormExpr.var 0).powNat 2))
      (.mul (.const d) (.var 0))) (.const e)
  let T : ClosedFormExpr :=
    .add (.mul (.const sc) (.sub (.var 0) (.const α))) (.sqrt Rexpr)
  have hR_eval : ∀ s : ℝ, Rexpr.eval₁ s = c * s ^ 2 + d * s + e := by
    intro s; simp [Rexpr, sq]
  have hR_pos : ∀ s : ℝ, 0 < c * s ^ 2 + d * s + e := by
    intro s; rw [hsq_id]; positivity
  have hT_pos : ∀ s : ℝ, 0 < T.eval₁ s := by
    intro s
    have hlt : (sc * (s - α)) ^ 2 < (Real.sqrt (c * s ^ 2 + d * s + e)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt (hR_pos s).le, hsq_id]
      linarith
    have habs : |sc * (s - α)| < Real.sqrt (c * s ^ 2 + d * s + e) := by
      rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt' (Real.sqrt_pos.mpr (hR_pos s))]
      exact hlt
    have hneg : -(sc * (s - α)) < Real.sqrt (c * s ^ 2 + d * s + e) :=
      (neg_le_abs _).trans_lt habs
    have hT_eq : T.eval₁ s = sc * (s - α) + Real.sqrt (c * s ^ 2 + d * s + e) := by
      simp [T, hR_eval]
    linarith
  let t' : ℝ → ℝ := fun x ↦ sc + (2 * c * x + d) / (2 * Real.sqrt (c * x ^ 2 + d * x + e))
  let N_x : Polynomial ℝ := X ^ 2 + Polynomial.C (2 * sc * α) * X - Polynomial.C μ
  let D_x : Polynomial ℝ := Polynomial.C (2 * sc) * X
  let P_w : Polynomial ℝ := (X ^ 2 + Polynomial.C μ) ^ 2
  let Q_w : Polynomial ℝ := Polynomial.C (4 * sc) * X ^ 3
  refine euler_subst_bridge hab hq T t' N_x D_x P_w Q_w ?_ ?_ ?_ ?_ ?_
  · intro x _
    have h1 : HasDerivAt (fun s : ℝ ↦ sc * (s - α)) sc x := by
      simpa using ((hasDerivAt_id x).sub_const α).const_mul sc
    have hquad : HasDerivAt (fun s : ℝ ↦ c * s ^ 2 + d * s + e) (2 * c * x + d) x := by
      have hp : HasDerivAt (fun s : ℝ ↦ c * s ^ 2 + d * s) (c * (2 * x) + d * 1) x := by
        convert ((hasDerivAt_pow 2 x).const_mul c).add ((hasDerivAt_id x).const_mul d) using 1
        · ext s; simp
        · simp
      convert hp.add_const e using 1; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sqrt (c * s ^ 2 + d * s + e))
        ((2 * c * x + d) / (2 * Real.sqrt (c * x ^ 2 + d * x + e))) x :=
      hquad.sqrt (hR_pos x).ne'
    convert h1.add h2 using 1
    ext s
    simp [T, hR_eval]
  · intro x _
    simp only [D_x, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hsc.ne') (hT_pos x).ne'
  · intro x _
    set t := T.eval₁ x
    set r := Real.sqrt (c * x ^ 2 + d * x + e)
    set u := sc * (x - α)
    have ht_eq : t = u + r := by simp [t, T, hR_eval, u, r]
    have ht_ne : t ≠ 0 := (hT_pos x).ne'
    have hru : r ^ 2 - u ^ 2 = μ := by
      rw [Real.sq_sqrt (hR_pos x).le, hsq_id]
      simp only [u, mul_pow, Real.sq_sqrt hc.le, sc]
      ring
    have hprod : t ^ 2 - μ = 2 * sc * t * (x - α) := by
      have : t ^ 2 - μ = t ^ 2 - (r ^ 2 - u ^ 2) := by rw [hru]
      rw [this, ht_eq]
      have hu' : u = sc * (x - α) := rfl
      calc
        (u + r) ^ 2 - (r ^ 2 - u ^ 2) = 2 * u * (u + r) := by ring
        _ = 2 * sc * (u + r) * (x - α) := by rw [hu']; ring
    have hnum_eq : t ^ 2 + 2 * sc * α * t - μ = 2 * sc * t * x := by
      calc
        t ^ 2 + 2 * sc * α * t - μ = (t ^ 2 - μ) + 2 * sc * α * t := by ring
        _ = 2 * sc * t * (x - α) + 2 * sc * α * t := by rw [hprod]
        _ = 2 * sc * t * x := by ring
    simp only [N_x, D_x, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    change (t ^ 2 + 2 * sc * α * t - μ) / (2 * sc * t) = x
    have hden : 2 * sc * t ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hsc.ne') ht_ne
    rw [hnum_eq, mul_div_cancel_left₀ _ hden]
  · intro x _
    simp only [Q_w, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hsc.ne') (pow_ne_zero 3 (hT_pos x).ne')
  · intro x _
    set t := T.eval₁ x
    set r := Real.sqrt (c * x ^ 2 + d * x + e)
    set u := sc * (x - α)
    have ht_eq : t = u + r := by simp [t, T, hR_eval, u, r]
    have ht_ne : t ≠ 0 := (hT_pos x).ne'
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (hR_pos x)
    have hru : r ^ 2 - u ^ 2 = μ := by
      rw [Real.sq_sqrt (hR_pos x).le, hsq_id]
      simp only [u, mul_pow, Real.sq_sqrt hc.le, sc]
      ring
    have hsum_sq : t ^ 2 + μ = 2 * t * r := by
      rw [← hru, ht_eq]; ring
    have ht'_eq : t' x = sc * t / r := by
      have h2c : 2 * c * x + d = 2 * sc * u := by
        have hsc2 : sc ^ 2 = c := Real.sq_sqrt hc.le
        symm
        calc
          2 * sc * u = 2 * sc ^ 2 * (x - α) := by simp only [u]; ring
          _ = 2 * c * (x - α) := by rw [hsc2]
          _ = 2 * c * x + d := by simp only [α]; field_simp [hc.ne']; ring
      change sc + (2 * c * x + d) / (2 * r) = sc * t / r
      rw [h2c, ht_eq]
      field_simp [hr_pos.ne']
      ring
    simp only [P_w, Q_w, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_mul]
    change ((t ^ 2 + μ) ^ 2 / (4 * sc * t ^ 3)) * t' x = r
    rw [hsum_sq, ht'_eq]
    field_simp [hsc.ne', ht_ne, hr_pos.ne']
    ring

private theorem case_cneg_disc_pos {p q : Polynomial ℝ} {c d e a b : ℝ}
    (hab : a < b) (hq : ∀ x ∈ Set.Ioo a b, q.eval x ≠ 0)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < c * x ^ 2 + d * x + e)
    (hc : c < 0) (hΔ : 0 < d ^ 2 - 4 * c * e) :
    ∃ E : ClosedFormExpr, ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun s ↦ E.eval₁ s)
        ((p.eval x / q.eval x) * Real.sqrt (c * x ^ 2 + d * x + e)) x := by
  let sΔ := Real.sqrt (d ^ 2 - 4 * c * e)
  have hsΔ : 0 < sΔ := Real.sqrt_pos.mpr hΔ
  let r₁ : ℝ := (-d + sΔ) / (2 * c)
  let r₂ : ℝ := (-d - sΔ) / (2 * c)
  have hr₁₂ : r₁ < r₂ := by
    have h2c : 0 < -(2 * c) := by linarith
    have h1 : r₁ = (d - sΔ) / (-(2 * c)) := by
      simp only [r₁]; rw [← neg_div_neg_eq]; ring
    have h2 : r₂ = (d + sΔ) / (-(2 * c)) := by
      simp only [r₂]; rw [← neg_div_neg_eq]; ring
    rw [h1, h2]
    exact div_lt_div_of_pos_right (by linarith) h2c
  have hfact : ∀ x : ℝ, c * x ^ 2 + d * x + e = (-c) * (x - r₁) * (r₂ - x) := by
    intro x
    have hsq : sΔ ^ 2 = d ^ 2 - 4 * c * e := Real.sq_sqrt hΔ.le
    symm
    calc
      (-c) * (x - r₁) * (r₂ - x)
        = c * x ^ 2 + d * x + (d ^ 2 - sΔ ^ 2) / (4 * c) := by
          simp only [r₁, r₂]; field_simp [hc.ne]; ring
      _ = c * x ^ 2 + d * x + e := by rw [hsq]; field_simp [hc.ne]; ring
  have hinter : ∀ x ∈ Set.Ioo a b, r₁ < x ∧ x < r₂ := by
    intro x hx
    have hxpos : 0 < (-c) * (x - r₁) * (r₂ - x) := by
      rw [← hfact]; exact hpos x hx
    have hprod : 0 < (x - r₁) * (r₂ - x) := by nlinarith
    rcases mul_pos_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exfalso; linarith
  let T : ClosedFormExpr :=
    .sqrt (.div (.sub (.var 0) (.const r₁)) (.sub (.const r₂) (.var 0)))
  have hT_pos : ∀ x ∈ Set.Ioo a b, 0 < T.eval₁ x := by
    intro x hx
    have ⟨h1, h2⟩ := hinter x hx
    have hquo : 0 < (x - r₁) / (r₂ - x) := div_pos (by linarith) (by linarith)
    simpa [T] using Real.sqrt_pos.mpr hquo
  let t' : ℝ → ℝ := fun x ↦ ((r₂ - r₁) / (r₂ - x) ^ 2) / (2 * T.eval₁ x)
  let N_x : Polynomial ℝ := Polynomial.C r₁ + Polynomial.C r₂ * X ^ 2
  let D_x : Polynomial ℝ := 1 + X ^ 2
  let P_w : Polynomial ℝ := Polynomial.C (2 * Real.sqrt (-c) * (r₂ - r₁) ^ 2) * X ^ 2
  let Q_w : Polynomial ℝ := (1 + X ^ 2) ^ 3
  refine euler_subst_bridge hab hq T t' N_x D_x P_w Q_w ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have ⟨h1, h2⟩ := hinter x hx
    have hr₂x : r₂ - x ≠ 0 := by linarith
    have hquo_pos : (x - r₁) / (r₂ - x) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    have hnum : HasDerivAt (fun s : ℝ ↦ s - r₁) 1 x := (hasDerivAt_id x).sub_const r₁
    have hden : HasDerivAt (fun s : ℝ ↦ r₂ - s) (-1) x := by
      convert (hasDerivAt_const x r₂).sub (hasDerivAt_id x) using 1
      · ext s; simp
      · ring
    have hquo := hnum.div hden hr₂x
    convert hquo.sqrt hquo_pos using 1
    · ext s; simp [T]
    · have hTval : T.eval₁ x = Real.sqrt ((x - r₁) / (r₂ - x)) := by simp [T]
      have hq_val : ((fun s : ℝ ↦ s - r₁) / fun s : ℝ ↦ r₂ - s) x = (x - r₁) / (r₂ - x) := rfl
      dsimp only [t']
      rw [hq_val, hTval]
      have hs_pos : 0 < Real.sqrt ((x - r₁) / (r₂ - x)) :=
        Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
      field_simp [hr₂x, hs_pos.ne']
      ring
  · intro x _
    simp only [D_x, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X]
    positivity
  · intro x hx
    have ⟨h1, h2⟩ := hinter x hx
    have hquo : 0 ≤ (x - r₁) / (r₂ - x) := (div_pos (by linarith) (by linarith)).le
    have htsq : (T.eval₁ x) ^ 2 = (x - r₁) / (r₂ - x) := by
      simpa [T] using Real.sq_sqrt hquo
    simp only [N_x, D_x, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    rw [htsq]
    have hr₂x : r₂ - x ≠ 0 := by linarith
    have h1t : 1 + (x - r₁) / (r₂ - x) ≠ 0 := by positivity
    field_simp [hr₂x, h1t]
    ring
  · intro x _
    simp only [Q_w, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X]
    positivity
  · intro x hx
    have ⟨h1, h2⟩ := hinter x hx
    have hquo : 0 < (x - r₁) / (r₂ - x) := div_pos (by linarith) (by linarith)
    set t := T.eval₁ x
    have ht_pos : 0 < t := hT_pos x hx
    have htsq : t ^ 2 = (x - r₁) / (r₂ - x) := by simpa [t, T] using Real.sq_sqrt hquo.le
    have hr₂x : r₂ - x ≠ 0 := by linarith
    have h1t : 1 + t ^ 2 = (r₂ - r₁) / (r₂ - x) := by
      rw [htsq]; field_simp [hr₂x]; ring
    have hlhs_eq : (P_w.eval t / Q_w.eval t) * t' x = Real.sqrt (-c) * t * (r₂ - x) := by
      simp only [P_w, Q_w, t', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
      change (2 * Real.sqrt (-c) * (r₂ - r₁) ^ 2 * t ^ 2 / (1 + t ^ 2) ^ 3) *
        (((r₂ - r₁) / (r₂ - x) ^ 2) / (2 * t)) = Real.sqrt (-c) * t * (r₂ - x)
      rw [h1t]
      have hrr : r₂ - r₁ ≠ 0 := by linarith
      field_simp [hrr, hr₂x, ht_pos.ne']
    rw [hlhs_eq]
    have hnonneg : 0 ≤ Real.sqrt (-c) * t * (r₂ - x) := by
      have : 0 ≤ Real.sqrt (-c) := Real.sqrt_nonneg _
      have : 0 ≤ r₂ - x := by linarith
      positivity
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (hpos x hx).le hnonneg]
    calc
      c * x ^ 2 + d * x + e = (-c) * (x - r₁) * (r₂ - x) := hfact x
      _ = (-c) * ((x - r₁) / (r₂ - x)) * (r₂ - x) ^ 2 := by field_simp [hr₂x]
      _ = (Real.sqrt (-c)) ^ 2 * t ^ 2 * (r₂ - x) ^ 2 := by
        rw [Real.sq_sqrt (by linarith), htsq]
      _ = (Real.sqrt (-c) * t * (r₂ - x)) * (Real.sqrt (-c) * t * (r₂ - x)) := by ring

private theorem case_cpos_disc_pos_lt {p q : Polynomial ℝ} {c d e a b : ℝ}
    (hab : a < b) (hq : ∀ x ∈ Set.Ioo a b, q.eval x ≠ 0)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < c * x ^ 2 + d * x + e)
    (hc : 0 < c) (hΔ : 0 < d ^ 2 - 4 * c * e)
    (hleft : ∀ x ∈ Set.Ioo a b, x < (-d - Real.sqrt (d ^ 2 - 4 * c * e)) / (2 * c)) :
    ∃ E : ClosedFormExpr, ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun s ↦ E.eval₁ s)
        ((p.eval x / q.eval x) * Real.sqrt (c * x ^ 2 + d * x + e)) x := by
  let sΔ := Real.sqrt (d ^ 2 - 4 * c * e)
  have hsΔ : 0 < sΔ := Real.sqrt_pos.mpr hΔ
  let r₁ : ℝ := (-d - sΔ) / (2 * c)
  let r₂ : ℝ := (-d + sΔ) / (2 * c)
  have hr₁₂ : r₁ < r₂ := by
    have h2c : 0 < 2 * c := by linarith
    exact div_lt_div_of_pos_right (by linarith) h2c
  have hfact : ∀ x : ℝ, c * x ^ 2 + d * x + e = c * (r₁ - x) * (r₂ - x) := by
    intro x
    have hsq : sΔ ^ 2 = d ^ 2 - 4 * c * e := Real.sq_sqrt hΔ.le
    symm
    calc
      c * (r₁ - x) * (r₂ - x)
        = c * x ^ 2 + d * x + (d ^ 2 - sΔ ^ 2) / (4 * c) := by
          simp only [r₁, r₂]; field_simp [hc.ne']; ring
      _ = c * x ^ 2 + d * x + e := by rw [hsq]; field_simp [hc.ne']; ring
  have hinter : ∀ x ∈ Set.Ioo a b, x < r₁ ∧ r₁ < r₂ := fun x hx ↦ ⟨hleft x hx, hr₁₂⟩
  let T : ClosedFormExpr :=
    .sqrt (.div (.sub (.const r₂) (.var 0)) (.sub (.const r₁) (.var 0)))
  have hT_gt : ∀ x ∈ Set.Ioo a b, 1 < T.eval₁ x := by
    intro x hx
    have ⟨h1, h2⟩ := hinter x hx
    have hquo : 1 < (r₂ - x) / (r₁ - x) := (one_lt_div (by linarith)).mpr (by linarith)
    have hsqrt : 1 < Real.sqrt ((r₂ - x) / (r₁ - x)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hquo
    simpa [T] using hsqrt
  let t' : ℝ → ℝ := fun x ↦ ((r₂ - r₁) / (r₁ - x) ^ 2) / (2 * T.eval₁ x)
  let N_x : Polynomial ℝ := Polynomial.C r₁ * X ^ 2 - Polynomial.C r₂
  let D_x : Polynomial ℝ := X ^ 2 - 1
  let P_w : Polynomial ℝ := Polynomial.C (2 * Real.sqrt c * (r₂ - r₁) ^ 2) * X ^ 2
  let Q_w : Polynomial ℝ := (X ^ 2 - 1) ^ 3
  refine euler_subst_bridge hab hq T t' N_x D_x P_w Q_w ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have ⟨h1, h2⟩ := hinter x hx
    have hr₁x : r₁ - x ≠ 0 := by linarith
    have hquo_ne : (r₂ - x) / (r₁ - x) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    have hnum : HasDerivAt (fun s : ℝ ↦ r₂ - s) (-1) x := by
      convert (hasDerivAt_const x r₂).sub (hasDerivAt_id x) using 1
      · ext s; simp
      · ring
    have hden : HasDerivAt (fun s : ℝ ↦ r₁ - s) (-1) x := by
      convert (hasDerivAt_const x r₁).sub (hasDerivAt_id x) using 1
      · ext s; simp
      · ring
    have hquo := hnum.div hden hr₁x
    convert hquo.sqrt hquo_ne using 1
    · ext s; simp [T]
    · have hTval : T.eval₁ x = Real.sqrt ((r₂ - x) / (r₁ - x)) := by simp [T]
      have hq_val : ((fun s : ℝ ↦ r₂ - s) / fun s : ℝ ↦ r₁ - s) x = (r₂ - x) / (r₁ - x) := rfl
      dsimp only [t']
      rw [hq_val, hTval]
      have hs_pos : 0 < Real.sqrt ((r₂ - x) / (r₁ - x)) :=
        Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
      field_simp [hr₁x, hs_pos.ne']
      ring
  · intro x hx
    have ht1 : 1 < T.eval₁ x := hT_gt x hx
    simp only [D_x, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    nlinarith
  · intro x hx
    have ⟨h1, h2⟩ := hinter x hx
    have ht1 : 1 < T.eval₁ x := hT_gt x hx
    have hquo : 0 ≤ (r₂ - x) / (r₁ - x) := (div_pos (by linarith) (by linarith)).le
    have htsq : (T.eval₁ x) ^ 2 = (r₂ - x) / (r₁ - x) := by
      simpa [T] using Real.sq_sqrt hquo
    simp only [N_x, D_x, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [htsq]
    have hr₁x : r₁ - x ≠ 0 := by linarith
    have ht2 : (r₂ - x) / (r₁ - x) - 1 ≠ 0 := by
      rw [← htsq]; nlinarith
    have hrr : r₂ - r₁ ≠ 0 := by linarith
    field_simp [hr₁x, ht2, hrr]
    ring
  · intro x hx
    have ht1 : 1 < T.eval₁ x := hT_gt x hx
    simp only [Q_w, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one]
    exact pow_ne_zero 3 (by nlinarith)
  · intro x hx
    have ⟨h1, h2⟩ := hinter x hx
    have hquo : 0 < (r₂ - x) / (r₁ - x) := div_pos (by linarith) (by linarith)
    set t := T.eval₁ x
    have ht1 : 1 < t := hT_gt x hx
    have ht_pos : 0 < t := by linarith
    have htsq : t ^ 2 = (r₂ - x) / (r₁ - x) := by simpa [t, T] using Real.sq_sqrt hquo.le
    have hr₁x : r₁ - x ≠ 0 := by linarith
    have ht21 : t ^ 2 - 1 = (r₂ - r₁) / (r₁ - x) := by
      rw [htsq]; field_simp [hr₁x]; ring
    have hlhs_eq : (P_w.eval t / Q_w.eval t) * t' x = Real.sqrt c * t * (r₁ - x) := by
      simp only [P_w, Q_w, t', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
      change (2 * Real.sqrt c * (r₂ - r₁) ^ 2 * t ^ 2 / (t ^ 2 - 1) ^ 3) *
        (((r₂ - r₁) / (r₁ - x) ^ 2) / (2 * t)) = Real.sqrt c * t * (r₁ - x)
      rw [ht21]
      have hrr : r₂ - r₁ ≠ 0 := by linarith
      field_simp [hrr, hr₁x, ht_pos.ne']
    rw [hlhs_eq]
    have hnonneg : 0 ≤ Real.sqrt c * t * (r₁ - x) := by
      have : 0 ≤ Real.sqrt c := Real.sqrt_nonneg _
      have : 0 ≤ r₁ - x := by linarith
      positivity
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (hpos x hx).le hnonneg]
    calc
      c * x ^ 2 + d * x + e = c * (r₁ - x) * (r₂ - x) := hfact x
      _ = c * ((r₂ - x) / (r₁ - x)) * (r₁ - x) ^ 2 := by field_simp [hr₁x]
      _ = (Real.sqrt c) ^ 2 * t ^ 2 * (r₁ - x) ^ 2 := by
        rw [Real.sq_sqrt hc.le, htsq]
      _ = (Real.sqrt c * t * (r₁ - x)) * (Real.sqrt c * t * (r₁ - x)) := by ring

end EulerCases

section MainTheorem

/-- **Euler's substitution theorem**: for any real rational function `p(x) / q(x)` and quadratic
polynomial `c * x ^ 2 + d * x + e` such that `q` does not vanish and `0 < c * x ^ 2 + d * x + e`
on a nonempty open interval `Set.Ioo a b`, there exists an elementary `ClosedFormExpr` `E` whose
univariate evaluation `E.eval₁` has derivative `(p(x) / q(x)) * √(c * x ^ 2 + d * x + e)` at
every `x ∈ Set.Ioo a b`. -/
theorem exists_closedForm_hasDerivAt_div_poly_mul_sqrt_quadratic
    {p q : Polynomial ℝ} {c d e a b : ℝ} (hab : a < b)
    (hq : ∀ x ∈ Set.Ioo a b, q.eval x ≠ 0)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < c * x ^ 2 + d * x + e) :
    ∃ E : ClosedFormExpr,
      ∀ x ∈ Set.Ioo a b,
        HasDerivAt (fun t ↦ E.eval₁ t)
          ((p.eval x / q.eval x) * Real.sqrt (c * x ^ 2 + d * x + e)) x := by
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  by_cases hc0 : c = 0
  · subst hc0
    by_cases hd0 : d = 0
    · subst hd0
      have he : 0 < e := by simpa using hpos ((a + b) / 2) hmid
      obtain ⟨E, _, hE⟩ :=
        exists_isRatLogArctan_hasDerivAt_div_poly (p := Polynomial.C (Real.sqrt e) * p)
          (q := q) hab hq
      refine ⟨E, fun x hx ↦ ?_⟩
      simpa [mul_comm (Real.sqrt e), mul_div_right_comm] using hE x hx
    · exact case_c0_dne0 hab hq hpos hd0
  · have hpos_mid := hpos ((a + b) / 2) hmid
    by_cases hcneg : c < 0
    · have hΔ : 0 < d ^ 2 - 4 * c * e := by
        by_contra! hle
        have hsq : c * ((a + b) / 2 + d / (2 * c)) ^ 2 - (d ^ 2 - 4 * c * e) / (4 * c) =
            c * ((a + b) / 2) ^ 2 + d * ((a + b) / 2) + e := by
          rw [add_sq, div_pow]
          field_simp [hcneg.ne]
          ring
        have h1 : c * ((a + b) / 2 + d / (2 * c)) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hcneg.le (sq_nonneg _)
        have h2 : (d ^ 2 - 4 * c * e) / (4 * c) ≥ 0 :=
          div_nonneg_of_nonpos hle (by linarith)
        linarith
      exact case_cneg_disc_pos hab hq hpos hcneg hΔ
    · have hcpos : 0 < c := lt_of_le_of_ne (not_lt.mp hcneg) (Ne.symm hc0)
      let Δ := d ^ 2 - 4 * c * e
      rcases lt_trichotomy Δ 0 with hΔlt | hΔeq | hΔgt
      · exact case_cpos_disc_neg hab hq hcpos hΔlt
      · let α := -d / (2 * c)
        have hsq : ∀ x : ℝ, c * x ^ 2 + d * x + e = c * (x - α) ^ 2 := by
          intro x
          have h0 : c * (x - α) ^ 2 - (c * x ^ 2 + d * x + e) = Δ / (4 * c) := by
            simp only [α, Δ]; field_simp [hc0]; ring
          rw [hΔeq, zero_div] at h0
          linarith
        have hne_α : ∀ x ∈ Set.Ioo a b, x ≠ α := by
          intro x hx hxa
          have := hpos x hx
          rw [hsq x, hxa, sub_self] at this
          linarith
        have hmid_ne := hne_α ((a + b) / 2) hmid
        rcases lt_or_gt_of_ne hmid_ne with hlt | hgt
        · have h_all_lt : ∀ x ∈ Set.Ioo a b, x < α := by
            intro x hx
            by_contra! hle
            have hα_in : α ∈ Set.Ioo a b := ⟨by linarith [hmid.1], by linarith [hx.2]⟩
            exact hne_α α hα_in rfl
          let p' := p * (Polynomial.C (-(Real.sqrt c)) * (X - Polynomial.C α))
          obtain ⟨E, _, hE⟩ := exists_isRatLogArctan_hasDerivAt_div_poly (p := p') (q := q) hab hq
          refine ⟨E, fun x hx ↦ ?_⟩
          convert hE x hx using 1
          have hsqx : Real.sqrt (c * x ^ 2 + d * x + e) = -(Real.sqrt c * (x - α)) := by
            rw [hsq x, Real.sqrt_mul hcpos.le, Real.sqrt_sq_eq_abs,
              abs_of_neg (sub_neg.mpr (h_all_lt x hx))]
            ring
          rw [hsqx]
          simp only [p', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
            Polynomial.eval_X]
          ring
        · have h_all_gt : ∀ x ∈ Set.Ioo a b, α < x := by
            intro x hx
            by_contra! hle
            have hα_in : α ∈ Set.Ioo a b := ⟨by linarith [hx.1], by linarith [hmid.2]⟩
            exact hne_α α hα_in rfl
          let p' := p * (Polynomial.C (Real.sqrt c) * (X - Polynomial.C α))
          obtain ⟨E, _, hE⟩ := exists_isRatLogArctan_hasDerivAt_div_poly (p := p') (q := q) hab hq
          refine ⟨E, fun x hx ↦ ?_⟩
          convert hE x hx using 1
          have hsqx : Real.sqrt (c * x ^ 2 + d * x + e) = Real.sqrt c * (x - α) := by
            rw [hsq x, Real.sqrt_mul hcpos.le, Real.sqrt_sq_eq_abs,
              abs_of_pos (sub_pos.mpr (h_all_gt x hx))]
          rw [hsqx]
          simp only [p', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
            Polynomial.eval_X]
          ring
      · let sΔ := Real.sqrt Δ
        have hsΔ : 0 < sΔ := Real.sqrt_pos.mpr hΔgt
        let r₁ := (-d - sΔ) / (2 * c)
        let r₂ := (-d + sΔ) / (2 * c)
        have hr₁₂ : r₁ < r₂ := div_lt_div_of_pos_right (by linarith) (by linarith)
        have hfact : ∀ x : ℝ, c * x ^ 2 + d * x + e = c * (x - r₁) * (x - r₂) := by
          intro x
          have hsq : sΔ ^ 2 = Δ := Real.sq_sqrt hΔgt.le
          symm
          calc
            c * (x - r₁) * (x - r₂)
              = c * x ^ 2 + d * x + (d ^ 2 - sΔ ^ 2) / (4 * c) := by
                simp only [r₁, r₂]; field_simp [hc0]; ring
            _ = c * x ^ 2 + d * x + e := by rw [hsq]; simp only [Δ]; field_simp [hc0]; ring
        have houtside : ∀ x ∈ Set.Ioo a b, x < r₁ ∨ r₂ < x := by
          intro x hx
          have hxpos : 0 < c * (x - r₁) * (x - r₂) := by rw [← hfact]; exact hpos x hx
          have hprod : 0 < (x - r₁) * (x - r₂) := by nlinarith
          rcases mul_pos_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; linarith
          · left; linarith
        rcases houtside ((a + b) / 2) hmid with hleft_mid | hright_mid
        · have hleft : ∀ x ∈ Set.Ioo a b, x < r₁ := by
            intro x hx
            rcases houtside x hx with hxl | hxr
            · exact hxl
            · exfalso
              have hr₁_in : r₁ ∈ Set.Ioo a b := ⟨by linarith [hmid.1], by linarith [hx.2]⟩
              have hr₁_pos := hpos r₁ hr₁_in
              rw [hfact r₁] at hr₁_pos
              simp at hr₁_pos
          exact case_cpos_disc_pos_lt hab hq hpos hcpos hΔgt hleft
        · have hright : ∀ x ∈ Set.Ioo a b, r₂ < x := by
            intro x hx
            rcases houtside x hx with hxl | hxr
            · exfalso
              have hr₂_in : r₂ ∈ Set.Ioo a b := ⟨by linarith [hx.1], by linarith [hmid.2]⟩
              have hr₂_pos := hpos r₂ hr₂_in
              rw [hfact r₂] at hr₂_pos
              simp at hr₂_pos
            · exact hxr
          let p₁ : Polynomial ℝ := p.comp (-X)
          let q₁ : Polynomial ℝ := q.comp (-X)
          have hq₁ : ∀ y ∈ Set.Ioo (-b) (-a), q₁.eval y ≠ 0 := by
            intro y hy
            simpa [q₁] using hq (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
          have hpos₁ : ∀ y ∈ Set.Ioo (-b) (-a), 0 < c * y ^ 2 + (-d) * y + e := by
            intro y hy
            have hy' := hpos (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
            convert hy' using 1; ring
          have hΔ₁ : 0 < (-d) ^ 2 - 4 * c * e := by simpa [Δ] using hΔgt
          have hleft₁ : ∀ y ∈ Set.Ioo (-b) (-a),
              y < (-(-d) - Real.sqrt ((-d) ^ 2 - 4 * c * e)) / (2 * c) := by
            intro y hy
            have hygt := hright (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
            have hs_eq : Real.sqrt ((-d) ^ 2 - 4 * c * e) = sΔ := by
              congr 1; simp only [Δ]; ring
            rw [hs_eq]
            have hr₂_eq : -r₂ = (d - sΔ) / (2 * c) := by
              simp only [r₂]; field_simp [hc0]; ring
            have hneg_lt : y < -r₂ := by linarith
            simpa [hr₂_eq] using hneg_lt
          obtain ⟨E₁, hE₁⟩ := case_cpos_disc_pos_lt (p := p₁) (q := q₁)
            (by linarith : -b < -a) hq₁ hpos₁ hcpos hΔ₁ hleft₁
          refine ⟨.neg (E₁.comp₁ (.neg (.var 0))), fun x hx ↦ ?_⟩
          have hnx : -x ∈ Set.Ioo (-b) (-a) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
          have hderiv₁ := hE₁ (-x) hnx
          have hneg_deriv : HasDerivAt (fun s : ℝ ↦ -s) (-1) x := (hasDerivAt_id x).neg
          have hcomp := (hderiv₁.comp x hneg_deriv).neg
          convert hcomp using 1
          · ext s; simp
          · simp only [p₁, q₁, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
              neg_neg]
            have hsq_eq : Real.sqrt (c * (-x) ^ 2 + (-d) * (-x) + e) =
                Real.sqrt (c * x ^ 2 + d * x + e) := by
              congr 1; ring
            rw [hsq_eq]
            ring

/-- Definite-integral Fundamental Theorem of Calculus corollary for quadratic radical integrands
on `Set.uIcc a b`: if `q` does not vanish and `0 < c * x ^ 2 + d * x + e` throughout
`Set.uIcc a b`, then an elementary `ClosedFormExpr` antiderivative `E` exists on `Set.uIcc a b`
evaluating `∫ x in a..b, (p(x) / q(x)) * √(c * x ^ 2 + d * x + e) = E.eval₁ b - E.eval₁ a`. -/
theorem exists_closedForm_intervalIntegral_div_poly_mul_sqrt_quadratic
    {p q : Polynomial ℝ} {c d e a b : ℝ}
    (hq : ∀ x ∈ Set.uIcc a b, q.eval x ≠ 0)
    (hpos : ∀ x ∈ Set.uIcc a b, 0 < c * x ^ 2 + d * x + e) :
    ∃ E : ClosedFormExpr,
      (∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t ↦ E.eval₁ t)
          ((p.eval x / q.eval x) * Real.sqrt (c * x ^ 2 + d * x + e)) x) ∧
      ∫ x in a..b, (p.eval x / q.eval x) * Real.sqrt (c * x ^ 2 + d * x + e) =
        E.eval₁ b - E.eval₁ a := by
  let u := min a b
  let v := max a b
  have hu_mem : u ∈ Set.uIcc a b := ⟨le_refl u, inf_le_sup⟩
  have hv_mem : v ∈ Set.uIcc a b := ⟨inf_le_sup, le_refl v⟩
  have hcont_r : Continuous (fun x : ℝ ↦ c * x ^ 2 + d * x + e) := by fun_prop
  have hu_q : ∀ᶠ x in nhds u, q.eval x ≠ 0 :=
    q.continuous.continuousAt.eventually_ne (hq u hu_mem)
  have hv_q : ∀ᶠ x in nhds v, q.eval x ≠ 0 :=
    q.continuous.continuousAt.eventually_ne (hq v hv_mem)
  have hu_r : ∀ᶠ x in nhds u, 0 < c * x ^ 2 + d * x + e :=
    hcont_r.continuousAt.eventually (lt_mem_nhds (hpos u hu_mem))
  have hv_r : ∀ᶠ x in nhds v, 0 < c * x ^ 2 + d * x + e :=
    hcont_r.continuousAt.eventually (lt_mem_nhds (hpos v hv_mem))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (hu_q.and hu_r)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp (hv_q.and hv_r)
  let a' := u - δ₁
  let b' := v + δ₂
  have hab' : a' < b' := by
    have huv : u ≤ v := inf_le_sup
    linarith
  have hq' : ∀ x ∈ Set.Ioo a' b', q.eval x ≠ 0 := by
    intro x hx
    by_cases hxu : x < u
    · exact (hδ₁ (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxu)]; linarith [hx.1])).1
    · by_cases hxv : v < x
      · exact (hδ₂ (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxv)]; linarith [hx.2])).1
      · exact hq x ⟨not_lt.mp hxu, not_lt.mp hxv⟩
  have hpos' : ∀ x ∈ Set.Ioo a' b', 0 < c * x ^ 2 + d * x + e := by
    intro x hx
    by_cases hxu : x < u
    · exact (hδ₁ (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxu)]; linarith [hx.1])).2
    · by_cases hxv : v < x
      · exact (hδ₂ (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxv)]; linarith [hx.2])).2
      · exact hpos x ⟨not_lt.mp hxu, not_lt.mp hxv⟩
  obtain ⟨E, hE_deriv⟩ :=
    exists_closedForm_hasDerivAt_div_poly_mul_sqrt_quadratic (p := p) (q := q) hab' hq' hpos'
  have hsub : Set.uIcc a b ⊆ Set.Ioo a' b' := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t ↦ E.eval₁ t)
      ((p.eval x / q.eval x) * Real.sqrt (c * x ^ 2 + d * x + e)) x :=
    fun x hx ↦ hE_deriv x (hsub hx)
  have hcont : ContinuousOn
      (fun x ↦ (p.eval x / q.eval x) * Real.sqrt (c * x ^ 2 + d * x + e)) (Set.uIcc a b) :=
    (p.continuous.continuousOn.div q.continuous.continuousOn hq).mul
      (hcont_r.sqrt.continuousOn)
  exact ⟨E, hderiv, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable⟩

end MainTheorem

section Witnesses

/- Base-case witness: `√(1 - x ^ 2)` admits an elementary `ClosedFormExpr` antiderivative on
`Set.Ioo (-1 : ℝ) 1`, and the definite-integral FTC corollary evaluates
`∫ x in 0..(1/2), √(1 - x ^ 2) = E.eval₁ (1 / 2) - E.eval₁ 0`. -/
example :
    (∃ E : ClosedFormExpr, ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun t ↦ E.eval₁ t) (Real.sqrt (1 - x ^ 2)) x) ∧
    (∃ E : ClosedFormExpr,
      (∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun t ↦ E.eval₁ t) (Real.sqrt ((-1) * x ^ 2 + 0 * x + 1)) x) ∧
      ∫ x in (0 : ℝ)..(1 / 2), Real.sqrt ((-1) * x ^ 2 + 0 * x + 1) =
        E.eval₁ (1 / 2) - E.eval₁ 0) := by
  refine ⟨?_, ?_⟩
  · have hq : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, (1 : Polynomial ℝ).eval x ≠ 0 := fun _ _ ↦ by simp
    have hpos : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < (-1 : ℝ) * x ^ 2 + 0 * x + 1 := by
      intro x hx
      have h1 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
      linarith
    obtain ⟨E, hE⟩ := exists_closedForm_hasDerivAt_div_poly_mul_sqrt_quadratic
      (p := 1) (q := 1) (by norm_num : (-1 : ℝ) < 1) hq hpos
    refine ⟨E, fun x hx ↦ ?_⟩
    convert hE x hx using 1
    simp [sub_eq_add_neg, add_comm]
  · have hq : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2), (1 : Polynomial ℝ).eval x ≠ 0 :=
      fun _ _ ↦ by simp
    have hpos : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2), 0 < (-1 : ℝ) * x ^ 2 + 0 * x + 1 := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      nlinarith [hx.1, hx.2]
    obtain ⟨E, hE, hint⟩ := exists_closedForm_intervalIntegral_div_poly_mul_sqrt_quadratic
      (p := 1) (q := 1) hq hpos
    exact ⟨E, fun x hx ↦ by simpa using hE x hx, by simpa using hint⟩

/- Positive-definite quadratic witness: `√(x ^ 2 + 1)` admits an explicit `ClosedFormExpr`
antiderivative on all of `ℝ` (hence on any `Set.Ioo a b`) given by
`(1 / 2) * (x * √(x ^ 2 + 1) + log (x + √(x ^ 2 + 1)))`. -/
example :
    let rExpr : ClosedFormExpr := .sqrt (.add ((ClosedFormExpr.var 0).powNat 2) (.const 1))
    let E : ClosedFormExpr :=
      .mul (.const (1 / 2))
        (.add (.mul (.var 0) rExpr) (.log (.add (.var 0) rExpr)))
    ∀ x : ℝ, HasDerivAt (fun t ↦ E.eval₁ t) (Real.sqrt (x ^ 2 + 1)) x := by
  intro rExpr E x
  have hpos : 0 < x ^ 2 + 1 := by positivity
  have hr_pos : 0 < Real.sqrt (x ^ 2 + 1) := Real.sqrt_pos.mpr hpos
  have hsum_pos : 0 < x + Real.sqrt (x ^ 2 + 1) := by
    have hx_abs : |x| < Real.sqrt (x ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
    linarith [neg_le_abs x]
  have hr_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 1))
      ((2 * x) / (2 * Real.sqrt (x ^ 2 + 1))) x := by
    have hinner : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const 1
    exact hinner.sqrt hpos.ne'
  have hterm₁ : HasDerivAt (fun t : ℝ ↦ t * Real.sqrt (t ^ 2 + 1))
      (1 * Real.sqrt (x ^ 2 + 1) + x * ((2 * x) / (2 * Real.sqrt (x ^ 2 + 1)))) x :=
    (hasDerivAt_id x).mul hr_deriv
  have hterm₂ : HasDerivAt (fun t : ℝ ↦ Real.log (t + Real.sqrt (t ^ 2 + 1)))
      ((1 + (2 * x) / (2 * Real.sqrt (x ^ 2 + 1))) / (x + Real.sqrt (x ^ 2 + 1))) x := by
    have hsum := (hasDerivAt_id x).add hr_deriv
    have hlog := (Real.hasDerivAt_log hsum_pos.ne').comp x hsum
    convert hlog using 1
    · ext t; simp
    · rw [div_eq_inv_mul, mul_comm]
  have hcalc : (1 / 2 : ℝ) *
      ((1 * Real.sqrt (x ^ 2 + 1) + x * ((2 * x) / (2 * Real.sqrt (x ^ 2 + 1)))) +
       (1 + (2 * x) / (2 * Real.sqrt (x ^ 2 + 1))) / (x + Real.sqrt (x ^ 2 + 1))) =
      Real.sqrt (x ^ 2 + 1) := by
    set r := Real.sqrt (x ^ 2 + 1)
    have hsq : r ^ 2 = x ^ 2 + 1 := Real.sq_sqrt hpos.le
    have hstep1 : 1 + (2 * x) / (2 * r) = (x + r) / r := by field_simp [hr_pos.ne']; ring
    have hstep2 : (1 + (2 * x) / (2 * r)) / (x + r) = 1 / r := by
      rw [hstep1]; field_simp [hr_pos.ne', hsum_pos.ne']
    rw [hstep2]
    calc
      (1 / 2 : ℝ) * ((1 * r + x * ((2 * x) / (2 * r))) + 1 / r)
        = (r ^ 2 + x ^ 2 + 1) / (2 * r) := by field_simp [hr_pos.ne']
      _ = ((x ^ 2 + 1) + x ^ 2 + 1) / (2 * r) := by rw [hsq]
      _ = (2 * (x ^ 2 + 1)) / (2 * r) := by ring
      _ = (2 * r ^ 2) / (2 * r) := by rw [hsq]
      _ = r := by field_simp [hr_pos.ne']
  convert (hterm₁.add hterm₂).const_mul (1 / 2) using 1
  · ext t; simp [E, rExpr, sq]
  · exact hcalc.symm

/-- Domain-positivity sharpness witness: when `c < 0` and `d ^ 2 - 4 * c * e ≤ 0`, the quadratic
`c * x ^ 2 + d * x + e` is everywhere nonpositive on `ℝ`, so no nonempty interval can satisfy the
positivity hypothesis `hpos` of `exists_closedForm_hasDerivAt_div_poly_mul_sqrt_quadratic`. -/
theorem not_pos_quadratic_neg_disc_nonpos {c d e : ℝ}
    (hc : c < 0) (hΔ : d ^ 2 - 4 * c * e ≤ 0) (x : ℝ) :
    c * x ^ 2 + d * x + e ≤ 0 := by
  have hsq : c * x ^ 2 + d * x + e = c * (x + d / (2 * c)) ^ 2 - (d ^ 2 - 4 * c * e) / (4 * c) := by
    rw [add_sq, div_pow]
    field_simp [hc.ne]
    ring
  rw [hsq]
  have h1 : c * (x + d / (2 * c)) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg _)
  have h2 : 0 ≤ (d ^ 2 - 4 * c * e) / (4 * c) := div_nonneg_of_nonpos hΔ (by linarith)
  linarith

end Witnesses

end PaperLib.ElementaryIntegration
