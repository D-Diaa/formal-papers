module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumericalAnalysis.Approximation.Joukowsky
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Pole-Separated Rational Functions, Rational Bernstein Inequality, and Inverse Approximation

Develops the real rational approximation class $\mathcal{R}_n^\varrho$ of type $(n, n)$ whose
complex poles lie at distance at least $\varrho > 0$ from $[-1, 1]$, proves the
Borwein--Erdélyi--Zhang Bernstein-type derivative inequality on $(-1, 1)$ via the Joukowsky
map, Blaschke products, the maximum modulus principle, and Cauchy's derivative estimate, and
derives the classical fixed-pole inverse approximation theorem and cusp non-approximability.

## Main declarations

* `NumericalAnalysis.IsPoleSeparatedRat`: predicate for functions agreeing on $[-1, 1]$ with a real
  rational function $p / q$ of numerator and denominator degree at most $n$ whose complex poles all
  have distance at least $\varrho$ from $[-1, 1]$.
* `NumericalAnalysis.isPoleSeparatedRat_def`, `NumericalAnalysis.isPoleSeparatedRat_iff`,
  `NumericalAnalysis.IsPoleSeparatedRat.congr`, `NumericalAnalysis.IsPoleSeparatedRat.mono_deg`,
  `NumericalAnalysis.IsPoleSeparatedRat.mono_sep`, `NumericalAnalysis.isPoleSeparatedRat_const`,
  `NumericalAnalysis.IsPoleSeparatedRat.neg`, `NumericalAnalysis.IsPoleSeparatedRat.const_mul`,
  `NumericalAnalysis.IsPoleSeparatedRat.smul`, `NumericalAnalysis.IsPoleSeparatedRat.add`,
  `NumericalAnalysis.IsPoleSeparatedRat.sub`, `NumericalAnalysis.IsPoleSeparatedRat.mul`,
  `NumericalAnalysis.IsPoleSeparatedRat.continuousOn`,
  `NumericalAnalysis.IsPoleSeparatedRat.differentiableAt`:
  structural API, algebraic closure, and regularity of $\mathcal{R}_n^\varrho$.
* `NumericalAnalysis.isPoleSeparatedRat_inv_sq_add_four`,
  `NumericalAnalysis.not_isPoleSeparatedRat_inv_sub_half`: concrete positive and negative
  separation witnesses.
* `NumericalAnalysis.exists_deriv_bound_isPoleSeparatedRat`: the Borwein--Erdélyi--Zhang
  Bernstein-type derivative inequality
  $|r'(x)| \le C_\varrho \, n \, \|r\|_{L^\infty([-1, 1])} / \sqrt{1 - x^2}$ on $(-1, 1)$.
* `NumericalAnalysis.holderOn_of_isPoleSeparatedRat_approx`: fixed-pole inverse approximation
  theorem yielding local Hölder continuity on every compact subinterval $[a, b] \subset (-1, 1)$.
* `NumericalAnalysis.not_isPoleSeparatedRat_approx_cusp`: non-approximability of the cusp
  $|x - x_0|^\eta$ ($x_0 \in (-1, 1)$, $0 < \eta < 1$) at any algebraic rate $n^{-s}$ with
  $s > \eta$.
-/

public section

namespace NumericalAnalysis

open Polynomial

section PoleSeparatedRat

/-- A function `r : ℝ → ℝ` belongs to the pole-separated rational class $\mathcal{R}_n^\varrho$
if it agrees on `Set.Icc (-1 : ℝ) 1` with `p.eval x / q.eval x` for polynomials
`p q : Polynomial ℝ` of degree at most `n` with `q ≠ 0` such that every complex root `a` of
`q.map (algebraMap ℝ ℂ)` satisfies `ϱ ≤ ‖a - (x : ℂ)‖` for all `x ∈ Set.Icc (-1 : ℝ) 1`. -/
@[expose]
def IsPoleSeparatedRat (ϱ : ℝ) (n : ℕ) (r : ℝ → ℝ) : Prop :=
  ∃ p q : Polynomial ℝ,
    p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧
      (∀ a : ℂ, (q.map (algebraMap ℝ ℂ)).eval a = 0 →
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, ϱ ≤ ‖a - (x : ℂ)‖) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, r x = p.eval x / q.eval x

/-- Definitional unfolding lemma for `NumericalAnalysis.IsPoleSeparatedRat`. -/
theorem isPoleSeparatedRat_def (ϱ : ℝ) (n : ℕ) (r : ℝ → ℝ) :
    IsPoleSeparatedRat ϱ n r =
      (∃ p q : Polynomial ℝ,
        p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧
          (∀ a : ℂ, (q.map (algebraMap ℝ ℂ)).eval a = 0 →
            ∀ x ∈ Set.Icc (-1 : ℝ) 1, ϱ ≤ ‖a - (x : ℂ)‖) ∧
          ∀ x ∈ Set.Icc (-1 : ℝ) 1, r x = p.eval x / q.eval x) := rfl

/-- Characterization of `NumericalAnalysis.IsPoleSeparatedRat`. -/
theorem isPoleSeparatedRat_iff {ϱ : ℝ} {n : ℕ} {r : ℝ → ℝ} :
    IsPoleSeparatedRat ϱ n r ↔
      ∃ p q : Polynomial ℝ,
        p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧
          (∀ a : ℂ, (q.map (algebraMap ℝ ℂ)).eval a = 0 →
            ∀ x ∈ Set.Icc (-1 : ℝ) 1, ϱ ≤ ‖a - (x : ℂ)‖) ∧
          ∀ x ∈ Set.Icc (-1 : ℝ) 1, r x = p.eval x / q.eval x := Iff.rfl

/-- Membership in `IsPoleSeparatedRat` depends only on the restriction to `[-1, 1]`. -/
theorem IsPoleSeparatedRat.congr {ϱ : ℝ} {n : ℕ} {r₁ r₂ : ℝ → ℝ}
    (hr : IsPoleSeparatedRat ϱ n r₁) (heq : Set.EqOn r₁ r₂ (Set.Icc (-1 : ℝ) 1)) :
    IsPoleSeparatedRat ϱ n r₂ := by
  rcases hr with ⟨p, q, hp, hq, hq0, hsep, hval⟩
  exact ⟨p, q, hp, hq, hq0, hsep, fun x hx ↦ (heq hx).symm.trans (hval x hx)⟩

/-- `IsPoleSeparatedRat` is monotone in the degree bound `n`. -/
theorem IsPoleSeparatedRat.mono_deg {ϱ : ℝ} {n m : ℕ} {r : ℝ → ℝ}
    (hnm : n ≤ m) (hr : IsPoleSeparatedRat ϱ n r) : IsPoleSeparatedRat ϱ m r := by
  rcases hr with ⟨p, q, hp, hq, hq0, hsep, hval⟩
  exact ⟨p, q, hp.trans hnm, hq.trans hnm, hq0, hsep, hval⟩

/-- `IsPoleSeparatedRat` is antitone in the pole-separation radius `ϱ`. -/
theorem IsPoleSeparatedRat.mono_sep {ϱ₁ ϱ₂ : ℝ} {n : ℕ} {r : ℝ → ℝ}
    (hϱ : ϱ₁ ≤ ϱ₂) (hr : IsPoleSeparatedRat ϱ₂ n r) : IsPoleSeparatedRat ϱ₁ n r := by
  rcases hr with ⟨p, q, hp, hq, hq0, hsep, hval⟩
  exact ⟨p, q, hp, hq, hq0, fun a ha x hx ↦ hϱ.trans (hsep a ha x hx), hval⟩

/-- Constant functions belong to `IsPoleSeparatedRat ϱ n` for every `ϱ` and `n`. -/
theorem isPoleSeparatedRat_const (ϱ : ℝ) (n : ℕ) (c : ℝ) :
    IsPoleSeparatedRat ϱ n (fun _ ↦ c) := by
  refine ⟨C c, 1, by simp, by simp, one_ne_zero, fun a ha ↦ ?_, fun _ _ ↦ by simp⟩
  simp at ha

/-- `IsPoleSeparatedRat` is closed under negation. -/
theorem IsPoleSeparatedRat.neg {ϱ : ℝ} {n : ℕ} {r : ℝ → ℝ}
    (hr : IsPoleSeparatedRat ϱ n r) : IsPoleSeparatedRat ϱ n (-r) := by
  rcases hr with ⟨p, q, hp, hq, hq0, hsep, hval⟩
  refine ⟨-p, q, by simpa using hp, hq, hq0, hsep, fun x hx ↦ ?_⟩
  simp [hval x hx, neg_div]

/-- `IsPoleSeparatedRat` is closed under scalar multiplication by a real constant. -/
theorem IsPoleSeparatedRat.const_mul {ϱ : ℝ} {n : ℕ} {r : ℝ → ℝ} (c : ℝ)
    (hr : IsPoleSeparatedRat ϱ n r) : IsPoleSeparatedRat ϱ n (fun x ↦ c * r x) := by
  rcases hr with ⟨p, q, hp, hq, hq0, hsep, hval⟩
  refine ⟨C c * p, q, (natDegree_C_mul_le c p).trans hp, hq, hq0, hsep, fun x hx ↦ ?_⟩
  simp [hval x hx, mul_div_assoc']

/-- `IsPoleSeparatedRat` is closed under `•` scalar multiplication. -/
theorem IsPoleSeparatedRat.smul {ϱ : ℝ} {n : ℕ} {r : ℝ → ℝ} (c : ℝ)
    (hr : IsPoleSeparatedRat ϱ n r) : IsPoleSeparatedRat ϱ n (c • r) :=
  hr.const_mul c

private lemma eval_mul_ne_zero_sep {ϱ : ℝ} {q₁ q₂ : Polynomial ℝ}
    (hsep₁ : ∀ a : ℂ, (q₁.map (algebraMap ℝ ℂ)).eval a = 0 →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ϱ ≤ ‖a - (x : ℂ)‖)
    (hsep₂ : ∀ a : ℂ, (q₂.map (algebraMap ℝ ℂ)).eval a = 0 →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ϱ ≤ ‖a - (x : ℂ)‖) :
    ∀ a : ℂ, ((q₁ * q₂).map (algebraMap ℝ ℂ)).eval a = 0 →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ϱ ≤ ‖a - (x : ℂ)‖ := by
  intro a ha x hx
  rw [Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero] at ha
  rcases ha with ha | ha
  · exact hsep₁ a ha x hx
  · exact hsep₂ a ha x hx

private lemma eval_map_ofReal (p : Polynomial ℝ) (x : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
  push_cast
  simp [Complex.coe_algebraMap]

private lemma eval_denom_ne_zero_of_sep {ϱ : ℝ} (hϱ : 0 < ϱ) {q : Polynomial ℝ}
    (hsep : ∀ a : ℂ, (q.map (algebraMap ℝ ℂ)).eval a = 0 →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ϱ ≤ ‖a - (x : ℂ)‖)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : q.eval x ≠ 0 := by
  intro hqx
  have hcx : (q.map (algebraMap ℝ ℂ)).eval (x : ℂ) = 0 := by
    rw [eval_map_ofReal, hqx, Complex.ofReal_zero]
  have hle := hsep (x : ℂ) hcx x hx
  simp only [sub_self, norm_zero] at hle
  linarith

/-- If `r₁ ∈ IsPoleSeparatedRat ϱ n` and `r₂ ∈ IsPoleSeparatedRat ϱ m` with `ϱ > 0`, then
`r₁ + r₂ ∈ IsPoleSeparatedRat ϱ (n + m)`. -/
theorem IsPoleSeparatedRat.add {ϱ : ℝ} (hϱ : 0 < ϱ) {n m : ℕ} {r₁ r₂ : ℝ → ℝ}
    (hr₁ : IsPoleSeparatedRat ϱ n r₁) (hr₂ : IsPoleSeparatedRat ϱ m r₂) :
    IsPoleSeparatedRat ϱ (n + m) (r₁ + r₂) := by
  rcases hr₁ with ⟨p₁, q₁, hp₁, hq₁, hq₁0, hsep₁, hval₁⟩
  rcases hr₂ with ⟨p₂, q₂, hp₂, hq₂, hq₂0, hsep₂, hval₂⟩
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, ?_, ?_, mul_ne_zero hq₁0 hq₂0,
    eval_mul_ne_zero_sep hsep₁ hsep₂, fun x hx ↦ ?_⟩
  · refine natDegree_add_le_of_degree_le ?_ ?_
    · exact (natDegree_mul_le.trans (Nat.add_le_add hp₁ hq₂))
    · exact (natDegree_mul_le.trans (Nat.add_le_add hp₂ hq₁)).trans (by omega)
  · exact natDegree_mul_le.trans (Nat.add_le_add hq₁ hq₂)
  · have h1 : q₁.eval x ≠ 0 := eval_denom_ne_zero_of_sep hϱ hsep₁ hx
    have h2 : q₂.eval x ≠ 0 := eval_denom_ne_zero_of_sep hϱ hsep₂ hx
    simp only [Pi.add_apply, hval₁ x hx, hval₂ x hx, eval_add, eval_mul]
    field_simp

/-- If `r₁ ∈ IsPoleSeparatedRat ϱ n` and `r₂ ∈ IsPoleSeparatedRat ϱ m` with `ϱ > 0`, then
`r₁ - r₂ ∈ IsPoleSeparatedRat ϱ (n + m)`. -/
theorem IsPoleSeparatedRat.sub {ϱ : ℝ} (hϱ : 0 < ϱ) {n m : ℕ} {r₁ r₂ : ℝ → ℝ}
    (hr₁ : IsPoleSeparatedRat ϱ n r₁) (hr₂ : IsPoleSeparatedRat ϱ m r₂) :
    IsPoleSeparatedRat ϱ (n + m) (r₁ - r₂) := by
  rw [sub_eq_add_neg]
  exact hr₁.add hϱ hr₂.neg

/-- If `r₁ ∈ IsPoleSeparatedRat ϱ n` and `r₂ ∈ IsPoleSeparatedRat ϱ m`, then
`r₁ * r₂ ∈ IsPoleSeparatedRat ϱ (n + m)`. -/
theorem IsPoleSeparatedRat.mul {ϱ : ℝ} {n m : ℕ} {r₁ r₂ : ℝ → ℝ}
    (hr₁ : IsPoleSeparatedRat ϱ n r₁) (hr₂ : IsPoleSeparatedRat ϱ m r₂) :
    IsPoleSeparatedRat ϱ (n + m) (r₁ * r₂) := by
  rcases hr₁ with ⟨p₁, q₁, hp₁, hq₁, hq₁0, hsep₁, hval₁⟩
  rcases hr₂ with ⟨p₂, q₂, hp₂, hq₂, hq₂0, hsep₂, hval₂⟩
  refine ⟨p₁ * p₂, q₁ * q₂, natDegree_mul_le.trans (Nat.add_le_add hp₁ hp₂),
    natDegree_mul_le.trans (Nat.add_le_add hq₁ hq₂), mul_ne_zero hq₁0 hq₂0,
    eval_mul_ne_zero_sep hsep₁ hsep₂, fun x hx ↦ ?_⟩
  simp only [Pi.mul_apply, hval₁ x hx, hval₂ x hx, eval_mul]
  ring

/-- Every function in `IsPoleSeparatedRat ϱ n` with `ϱ > 0` is continuous on `[-1, 1]`. -/
theorem IsPoleSeparatedRat.continuousOn {ϱ : ℝ} (hϱ : 0 < ϱ) {n : ℕ} {r : ℝ → ℝ}
    (hr : IsPoleSeparatedRat ϱ n r) : ContinuousOn r (Set.Icc (-1 : ℝ) 1) := by
  rcases hr with ⟨p, q, _, _, _, hsep, hval⟩
  have hc : ContinuousOn (fun x : ℝ ↦ p.eval x / q.eval x) (Set.Icc (-1 : ℝ) 1) :=
    p.continuous.continuousOn.div q.continuous.continuousOn
      fun x hx ↦ eval_denom_ne_zero_of_sep hϱ hsep hx
  exact hc.congr fun x hx ↦ hval x hx

/-- Every function in `IsPoleSeparatedRat ϱ n` with `ϱ > 0` is differentiable at every point of
`(-1, 1)`. -/
theorem IsPoleSeparatedRat.differentiableAt {ϱ : ℝ} (hϱ : 0 < ϱ) {n : ℕ} {r : ℝ → ℝ}
    (hr : IsPoleSeparatedRat ϱ n r) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ r x := by
  rcases hr with ⟨p, q, _, _, _, hsep, hval⟩
  have hqx : q.eval x ≠ 0 := eval_denom_ne_zero_of_sep hϱ hsep (Set.Ioo_subset_Icc_self hx)
  have hd : DifferentiableAt ℝ (fun t : ℝ ↦ p.eval t / q.eval t) x :=
    p.differentiableAt.div q.differentiableAt hqx
  have hev : (fun t : ℝ ↦ p.eval t / q.eval t) =ᶠ[nhds x] r := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (hval t (Set.Ioo_subset_Icc_self ht)).symm
  exact hd.congr_of_eventuallyEq hev.symm

/-- Positive separation witness: `x ↦ 1 / (x ^ 2 + 4)` belongs to `IsPoleSeparatedRat 1 2`. -/
theorem isPoleSeparatedRat_inv_sq_add_four :
    IsPoleSeparatedRat 1 2 (fun x : ℝ ↦ 1 / (x ^ 2 + 4)) := by
  refine ⟨1, X ^ 2 + C 4, by simp, ?_, ?_, ?_, fun x _ ↦ by simp⟩
  · exact (natDegree_add_le _ _).trans (by simp)
  · intro h0
    have h4 : (X ^ 2 + C (4 : ℝ)).eval 0 = 0 := by rw [h0]; simp
    norm_num at h4
  · intro a ha x hx
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Complex.coe_algebraMap, eval_add, eval_pow, eval_X, eval_C] at ha
    have ha2 : a ^ 2 = (-4 : ℂ) := eq_neg_of_add_eq_zero_left ha
    have hnorm : ‖a‖ = 2 := by
      have hsq : ‖a‖ ^ 2 = (2 : ℝ) ^ 2 := by
        calc ‖a‖ ^ 2 = ‖a ^ 2‖ := (norm_pow a 2).symm
        _ = ‖(-4 : ℂ)‖ := by rw [ha2]
        _ = (2 : ℝ) ^ 2 := by norm_num
      nlinarith [norm_nonneg a]
    have htri : ‖a - (x : ℂ)‖ ≥ ‖a‖ - ‖(x : ℂ)‖ := by
      have := norm_sub_norm_le a (x : ℂ)
      linarith
    have hx_le : |x| ≤ 1 := abs_le.mpr hx
    have hcx : ‖(x : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using hx_le
    linarith

/-- Negative separation witness: `x ↦ 1 / (x - 1 / 2)` fails `IsPoleSeparatedRat ϱ n` for all
`ϱ > 0` and all `n : ℕ`. -/
theorem not_isPoleSeparatedRat_inv_sub_half {ϱ : ℝ} (hϱ : 0 < ϱ) (n : ℕ) :
    ¬ IsPoleSeparatedRat ϱ n (fun x : ℝ ↦ 1 / (x - 1 / 2)) := by
  rintro ⟨p, q, _, _, hq0, hsep, hval⟩
  have hpoly : p * (X - C (1 / 2)) = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.Ioo_infinite (show (1 / 2 : ℝ) < 1 by norm_num))
    intro x hx
    have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2.le⟩
    have hqx : q.eval x ≠ 0 := eval_denom_ne_zero_of_sep hϱ hsep hxIcc
    have hsub : x - 1 / 2 ≠ 0 := by linarith [hx.1]
    have h1 : 1 / (x - 1 / 2) = p.eval x / q.eval x := hval x hxIcc
    rw [div_eq_div_iff hsub hqx] at h1
    simp only [Set.mem_ofPred_eq, eval_mul, eval_sub, eval_X, eval_C]
    linarith
  have hqhalf : q.eval (1 / 2) = 0 := by
    rw [← hpoly]
    simp
  exact eval_denom_ne_zero_of_sep hϱ hsep ⟨by norm_num, by norm_num⟩ hqhalf

end PoleSeparatedRat

section BernsteinInequality

private lemma exists_joukowsky_eq_of_norm_ge_one (a : ℂ) :
    ∃ z : ℂ, 1 ≤ ‖z‖ ∧ Complex.joukowsky z = a := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (a ^ 2 - 1)
  have hmul : (a + s) * (a - s) = 1 := by
    calc (a + s) * (a - s) = a ^ 2 - s * s := by ring
    _ = a ^ 2 - (a ^ 2 - 1) := by rw [← hs]
    _ = 1 := by ring
  have hprod_norm : ‖a + s‖ * ‖a - s‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  rcases le_or_gt 1 ‖a + s‖ with h1 | h1
  · refine ⟨a + s, h1, ?_⟩
    have hinv : (a + s)⁻¹ = a - s := inv_eq_of_mul_eq_one_right hmul
    rw [Complex.joukowsky_def, hinv]
    ring
  · have hpos : 0 ≤ ‖a + s‖ := norm_nonneg _
    have h2 : 1 ≤ ‖a - s‖ := by nlinarith
    refine ⟨a - s, h2, ?_⟩
    have hinv : (a - s)⁻¹ = a + s := inv_eq_of_mul_eq_one_left hmul
    rw [Complex.joukowsky_def, hinv]
    ring

private lemma one_add_le_norm_of_joukowsky_eq {ϱ : ℝ} {a z : ℂ}
    (hsep : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ϱ ≤ ‖a - (x : ℂ)‖)
    (hz1 : 1 ≤ ‖z‖) (hJz : Complex.joukowsky z = a) : 1 + ϱ ≤ ‖z‖ := by
  set R : ℝ := ‖z‖
  have hR0 : 0 < R := zero_lt_one.trans_le hz1
  set u : ℂ := z / (R : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le, div_self hR0.ne']
  have hu_inv : u⁻¹ = starRingEnd ℂ u := by
    have hnsq : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu_norm, one_pow]
    rw [Complex.inv_def, hnsq]
    simp
  have hJu : Complex.joukowsky u = (u.re : ℂ) := by
    rw [Complex.joukowsky_def, hu_inv, Complex.add_conj]
    simp
  have hx_mem : u.re ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le, ← hu_norm]
    exact Complex.abs_re_le_norm u
  have hz_eq : z = (R : ℂ) * u :=
    (mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hR0.ne')).symm
  have hz_inv : z⁻¹ = (R : ℂ)⁻¹ * u⁻¹ := by
    rw [hz_eq, mul_inv, mul_comm]
  have hz_add : z + z⁻¹ = (R : ℂ) * u + (R : ℂ)⁻¹ * u⁻¹ := by
    rw [← hz_eq, ← hz_inv]
  have hdiff : a - (u.re : ℂ) =
      (((R - 1 : ℝ) : ℂ) * u + ((R⁻¹ - 1 : ℝ) : ℂ) * u⁻¹) / 2 := by
    rw [← hJz, ← hJu, Complex.joukowsky_def, Complex.joukowsky_def, hz_add]
    push_cast
    ring
  have hbound : ‖a - (u.re : ℂ)‖ ≤ (R - R⁻¹) / 2 := by
    rw [hdiff, norm_div, Complex.norm_ofNat]
    have htri := norm_add_le (((R - 1 : ℝ) : ℂ) * u) (((R⁻¹ - 1 : ℝ) : ℂ) * u⁻¹)
    have h1 : ‖((R - 1 : ℝ) : ℂ) * u‖ = R - 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hz1), hu_norm, mul_one]
    have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz1
    have h2 : ‖((R⁻¹ - 1 : ℝ) : ℂ) * u⁻¹‖ = 1 - R⁻¹ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hRinv),
        norm_inv, hu_norm, inv_one, mul_one, neg_sub]
    linarith
  have hle_R : (R - R⁻¹) / 2 ≤ R - 1 := by
    have hsq : 0 ≤ (R - 1) ^ 2 / (2 * R) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : (R - 1) - (R - R⁻¹) / 2 = (R - 1) ^ 2 / (2 * R) := by
      field_simp
      ring
    linarith
  have hϱ_le := hsep u.re hx_mem
  linarith

private lemma norm_sq_one_sub_conj_mul_sub_norm_sq_sub (a b : ℂ) :
    ‖1 - starRingEnd ℂ a * b‖ ^ 2 - ‖b - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma blaschke_ratio_norm_eq_one {a w : ℂ} (hw : ‖w‖ = 1) :
    ‖w - a‖ = ‖1 - starRingEnd ℂ a * w‖ := by
  have hdiff := norm_sq_one_sub_conj_mul_sub_norm_sq_sub a w
  rw [hw, one_pow, sub_self, mul_zero, sub_eq_zero] at hdiff
  have hsq : ‖w - a‖ ^ 2 = ‖1 - starRingEnd ℂ a * w‖ ^ 2 := hdiff.symm
  nlinarith [norm_nonneg (w - a), norm_nonneg (1 - starRingEnd ℂ a * w)]

private lemma blaschke_inv_ratio_le {ϱ δ : ℝ} (hϱ : 0 < ϱ) (hδ0 : 0 < δ) (hδ : δ ≤ ϱ / 2)
    {a w : ℂ} (ha : ‖a‖ ≤ (1 + ϱ)⁻¹) (hw1 : (1 + δ)⁻¹ ≤ ‖w‖) (hw2 : ‖w‖ ≤ 1) :
    ‖1 - starRingEnd ℂ a * w‖ / ‖w - a‖ ≤
      Real.exp (δ / (ϱ / ((2 + ϱ) * (1 + ϱ))) ^ 2) := by
  set κ : ℝ := ϱ / ((2 + ϱ) * (1 + ϱ))
  have hκ0 : 0 < κ := by positivity
  have hwa_lower : κ ≤ ‖w - a‖ := by
    have htri : ‖w‖ - ‖a‖ ≤ ‖w - a‖ := norm_sub_norm_le w a
    have hgap : κ ≤ (1 + δ)⁻¹ - (1 + ϱ)⁻¹ := by
      have h1 : 0 < 1 + δ := by linarith
      have h2 : 0 < 1 + ϱ := by linarith
      have h3 : 0 < 2 + ϱ := by linarith
      rw [inv_eq_one_div (1 + δ), inv_eq_one_div (1 + ϱ),
        div_sub_div _ _ h1.ne' h2.ne', one_mul, mul_one]
      have hnum : ϱ / 2 ≤ ϱ - δ := by linarith
      have hden : (1 + δ) * (1 + ϱ) ≤ (1 + ϱ / 2) * (1 + ϱ) :=
        mul_le_mul_of_nonneg_right (by linarith) h2.le
      calc κ = (ϱ / 2) / ((1 + ϱ / 2) * (1 + ϱ)) := by
            rw [show κ = ϱ / ((2 + ϱ) * (1 + ϱ)) from rfl]
            field_simp
      _ ≤ (ϱ - δ) / ((1 + ϱ / 2) * (1 + ϱ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (ϱ - δ) / ((1 + δ) * (1 + ϱ)) :=
            div_le_div_of_nonneg_left (by linarith) (mul_pos h1 h2) hden
      _ = (1 + ϱ - (1 + δ)) / ((1 + δ) * (1 + ϱ)) := by ring
    linarith
  have hwa_pos : 0 < ‖w - a‖ := hκ0.trans_le hwa_lower
  have hdiff := norm_sq_one_sub_conj_mul_sub_norm_sq_sub a w
  have ha_sq : 0 ≤ 1 - ‖a‖ ^ 2 := by
    have ha1 : ‖a‖ ≤ 1 := ha.trans (inv_le_one_of_one_le₀ (by linarith))
    nlinarith [norm_nonneg a]
  have hw_sq : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hw_le2δ : 1 - ‖w‖ ^ 2 ≤ 2 * δ := by
    have h1w : 1 - ‖w‖ ≤ δ := by
      have hinv : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp; ring
      have hdiv : δ / (1 + δ) ≤ δ := div_le_self hδ0.le (by linarith)
      linarith
    have h2w : 1 + ‖w‖ ≤ 2 := by linarith
    calc 1 - ‖w‖ ^ 2 = (1 - ‖w‖) * (1 + ‖w‖) := by ring
    _ ≤ δ * 2 := mul_le_mul h1w h2w (by positivity) hδ0.le
    _ = 2 * δ := by ring
  have hprod_le : (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) ≤ 2 * δ :=
    (mul_le_mul_of_nonneg_left hw_le2δ ha_sq).trans (by nlinarith)
  have hratio_sq : (‖1 - starRingEnd ℂ a * w‖ / ‖w - a‖) ^ 2 ≤ 1 + 2 * δ / κ ^ 2 := by
    rw [div_pow, show ‖1 - starRingEnd ℂ a * w‖ ^ 2 =
      ‖w - a‖ ^ 2 + (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) by linarith,
      add_div, div_self (pow_ne_zero 2 hwa_pos.ne')]
    refine add_le_add_right ?_ 1
    exact div_le_div₀ (by positivity) hprod_le (sq_pos_of_pos hκ0)
      (pow_le_pow_left₀ hκ0.le hwa_lower 2)
  have hexp_sq : 1 + 2 * δ / κ ^ 2 ≤ (Real.exp (δ / κ ^ 2)) ^ 2 := by
    calc 1 + 2 * δ / κ ^ 2 ≤ Real.exp (2 * δ / κ ^ 2) := by
          linarith [Real.add_one_le_exp (2 * δ / κ ^ 2)]
    _ = Real.exp (2 * (δ / κ ^ 2)) := by ring_nf
    _ = (Real.exp (δ / κ ^ 2)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hsq_le : (‖1 - starRingEnd ℂ a * w‖ / ‖w - a‖) ^ 2 ≤ (Real.exp (δ / κ ^ 2)) ^ 2 :=
    hratio_sq.trans hexp_sq
  have hnn : 0 ≤ ‖1 - starRingEnd ℂ a * w‖ / ‖w - a‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [Real.exp_pos (δ / κ ^ 2)]

private lemma joukowsky_sub_joukowsky {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0) :
    Complex.joukowsky w - Complex.joukowsky z = (w - z) * (w - z⁻¹) / (2 * w) := by
  rw [Complex.joukowsky_def, Complex.joukowsky_def]
  field_simp
  ring

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    {w : ℂ} (hF : ∀ i ∈ s, DifferentiableAt ℂ (F i) w) :
    DifferentiableAt ℂ (fun u ↦ ∏ i ∈ s, F i u) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hmul : (fun u ↦ ∏ i ∈ insert a s, F i u) = fun u ↦ F a u * ∏ i ∈ s, F i u := by
      ext u; exact Finset.prod_insert ha
    rw [hmul]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma deriv_bound_isPoleSeparatedRat_aux {ϱ : ℝ} (hϱ : 0 < ϱ) {n : ℕ} (hn : 1 ≤ n)
    {p q : Polynomial ℝ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) (hq0 : q ≠ 0)
    (hsep : ∀ a : ℂ, (q.map (algebraMap ℝ ℂ)).eval a = 0 →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ϱ ≤ ‖a - (x : ℂ)‖)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |p.eval t / q.eval t| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    |deriv (fun t : ℝ ↦ p.eval t / q.eval t) x| ≤
      Real.exp (ϱ / 2 + ϱ / (2 * (ϱ / ((2 + ϱ) * (1 + ϱ))) ^ 2)) *
        ((2 + ϱ) / ϱ) * (n : ℝ) * M / Real.sqrt (1 - x ^ 2) := by
  classical
  set P : Polynomial ℂ := p.map (algebraMap ℝ ℂ)
  set Q : Polynomial ℂ := q.map (algebraMap ℝ ℂ)
  have hQ0 : Q ≠ 0 := Polynomial.map_ne_zero hq0
  have hP_deg : P.natDegree ≤ n := (natDegree_map_le).trans hp
  have hQ_deg : Q.natDegree ≤ n := (natDegree_map_le).trans hq
  set m : ℕ := Q.natDegree
  have hmn : m ≤ n := hQ_deg
  set c : ℂ := Q.leadingCoeff
  have hc0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  have hcard : Q.roots.toList.length = m := by
    rw [Multiset.length_toList, ← hQ_splits.natDegree_eq_card_roots]
  let a : Fin m → ℂ := fun j ↦ Q.roots.toList.get (Fin.cast hcard.symm j)
  have ha_root : ∀ j : Fin m, Q.eval (a j) = 0 := by
    intro j
    have hmem : a j ∈ Q.roots := by
      rw [← Multiset.mem_toList]
      exact List.get_mem _ _
    exact (Polynomial.mem_roots hQ0).mp hmem
  have hQ_prod : ∀ w : ℂ, Q.eval w = c * ∏ j : Fin m, (w - a j) := by
    intro w
    conv_lhs => rw [hQ_splits.eq_prod_roots]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    have hmap : Q.roots.map (eval w ∘ fun r : ℂ ↦ X - C r) = Q.roots.map (fun r ↦ w - r) :=
      Multiset.map_congr rfl fun r _ ↦ by simp
    have hperm : (Q.roots.map (fun r : ℂ ↦ w - r)).toList.Perm
        (Q.roots.toList.map (fun r ↦ w - r)) := by
      rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.map_coe, Multiset.coe_toList]
    have hl_eq : Q.roots.toList.map (fun r ↦ w - r) = List.ofFn (fun j : Fin m ↦ w - a j) := by
      refine List.ext_getElem (by simp [hcard]) fun i hi1 hi2 ↦ ?_
      simp [a]
    rw [hmap, ← Multiset.prod_toList, hperm.prod_eq, hl_eq, List.prod_ofFn]
  have ha_sep : ∀ j : Fin m, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ϱ ≤ ‖a j - (t : ℂ)‖ :=
    fun j t ht ↦ hsep (a j) (ha_root j) t ht
  have hz_ex : ∀ j : Fin m, ∃ z : ℂ, 1 + ϱ ≤ ‖z‖ ∧ Complex.joukowsky z = a j := by
    intro j
    obtain ⟨z, hz1, hJz⟩ := exists_joukowsky_eq_of_norm_ge_one (a j)
    exact ⟨z, one_add_le_norm_of_joukowsky_eq (ha_sep j) hz1 hJz, hJz⟩
  choose z hz_norm hz_J using hz_ex
  let wroot : Fin m → ℂ := fun j ↦ (z j)⁻¹
  have hz0 : ∀ j : Fin m, z j ≠ 0 := fun j ↦
    norm_ne_zero_iff.mp (by linarith [hz_norm j])
  have hwroot_norm : ∀ j : Fin m, ‖wroot j‖ ≤ (1 + ϱ)⁻¹ := by
    intro j
    rw [norm_inv]
    exact inv_anti₀ (by linarith) (hz_norm j)
  let Ptilde : Polynomial ℂ :=
    ∑ k ∈ Finset.range (n + 1),
      C (P.coeff k) * X ^ (n - k) * ((X ^ 2 + 1) * C (2⁻¹ : ℂ)) ^ k
  have hPtilde_eval : ∀ w : ℂ, w ≠ 0 →
      Ptilde.eval w = w ^ n * P.eval (Complex.joukowsky w) := by
    intro w hw
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg), Finset.mul_sum]
    dsimp only [Ptilde]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hJ : (w ^ 2 + 1) * 2⁻¹ = w * Complex.joukowsky w := by
      rw [Complex.joukowsky_def]
      field_simp
    rw [hJ, mul_pow]
    calc P.coeff k * w ^ (n - k) * (w ^ k * Complex.joukowsky w ^ k)
        = (w ^ (n - k) * w ^ k) * (P.coeff k * Complex.joukowsky w ^ k) := by ring
    _ = w ^ n * (P.coeff k * Complex.joukowsky w ^ k) := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]
  let G : ℂ → ℂ := fun w ↦
    ((2 : ℂ) ^ m * Ptilde.eval w) /
      (c * (∏ j : Fin m, (w - z j)) * (∏ j : Fin m, (1 - starRingEnd ℂ (wroot j) * w)))
  have hG_diff : ∀ w ∈ Metric.ball (0 : ℂ) (1 + ϱ), DifferentiableAt ℂ G w := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hden1 : ∏ j : Fin m, (w - z j) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _ h0
      have hwz : w = z j := sub_eq_zero.mp h0
      linarith [hz_norm j, hwz ▸ hw]
    have hden2 : ∏ j : Fin m, (1 - starRingEnd ℂ (wroot j) * w) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _ h0
      have hmul1 : starRingEnd ℂ (wroot j) * w = 1 := (sub_eq_zero.mp h0).symm
      have hnorm1 : ‖wroot j‖ * ‖w‖ = 1 := by
        simpa [Complex.norm_mul, Complex.norm_conj] using congr_arg Norm.norm hmul1
      have hlt : ‖wroot j‖ * ‖w‖ < 1 := by
        have h1 : ‖wroot j‖ * ‖w‖ ≤ (1 + ϱ)⁻¹ * ‖w‖ :=
          mul_le_mul_of_nonneg_right (hwroot_norm j) (norm_nonneg w)
        have h2 : (1 + ϱ)⁻¹ * ‖w‖ < (1 + ϱ)⁻¹ * (1 + ϱ) :=
          mul_lt_mul_of_pos_left hw (inv_pos.mpr (by linarith))
        rw [inv_mul_cancel₀ (by linarith)] at h2
        exact h1.trans_lt h2
      linarith
    have hnum : DifferentiableAt ℂ (fun u ↦ (2 : ℂ) ^ m * Ptilde.eval u) w :=
      (Ptilde.differentiableAt).const_mul _
    have hden : DifferentiableAt ℂ (fun u ↦
        c * (∏ j : Fin m, (u - z j)) * (∏ j : Fin m, (1 - starRingEnd ℂ (wroot j) * u))) w := by
      refine ((differentiableAt_finset_prod Finset.univ (fun j u ↦ u - z j) fun j _ ↦
        differentiableAt_id.sub (differentiableAt_const _)).const_mul c).mul
        (differentiableAt_finset_prod Finset.univ (fun j u ↦ 1 - starRingEnd ℂ (wroot j) * u)
          fun j _ ↦ (differentiableAt_const _).sub
            ((differentiableAt_const _).mul differentiableAt_id))
    exact hnum.div hden (mul_ne_zero (mul_ne_zero hc0 hden1) hden2)
  let R : ℂ → ℂ := fun w ↦ P.eval (Complex.joukowsky w) / Q.eval (Complex.joukowsky w)
  have hGR_eq : ∀ w : ℂ, w ≠ 0 → (∀ j : Fin m, w ≠ z j) → (∀ j : Fin m, w ≠ wroot j) →
      (∀ j : Fin m, 1 - starRingEnd ℂ (wroot j) * w ≠ 0) → G w =
        w ^ (n - m) * (∏ j : Fin m, (w - wroot j) / (1 - starRingEnd ℂ (wroot j) * w)) * R w := by
    intro w hw hnz hnw hn1
    have hQ_eq : Q.eval (Complex.joukowsky w) =
        c / (2 * w) ^ m * (∏ j : Fin m, (w - z j)) * (∏ j : Fin m, (w - wroot j)) := by
      rw [hQ_prod]
      have hprod : ∏ j : Fin m, (Complex.joukowsky w - a j) =
          ∏ j : Fin m, ((w - z j) * (w - wroot j) / (2 * w)) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← hz_J j, joukowsky_sub_joukowsky hw (hz0 j)]
      rw [hprod, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_fin]
      ring
    have hQ_ne : Q.eval (Complex.joukowsky w) ≠ 0 := by
      rw [hQ_eq]
      refine mul_ne_zero (mul_ne_zero (div_ne_zero hc0 (pow_ne_zero m (by simp [hw]))) ?_) ?_
      · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hnz j)
      · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hnw j)
    have hden_ne : c * (∏ j : Fin m, (w - z j)) *
        (∏ j : Fin m, (1 - starRingEnd ℂ (wroot j) * w)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hc0 (Finset.prod_ne_zero_iff.mpr fun j _ ↦
        sub_ne_zero.mpr (hnz j))) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hn1 j)
    have hb_ne : ∏ j : Fin m, (1 - starRingEnd ℂ (wroot j) * w) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hn1 j
    simp only [G, R]
    rw [hPtilde_eval w hw, Finset.prod_div_distrib]
    have hpow : w ^ n = w ^ (n - m) * w ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmn]
    have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    have hwm : w ^ m ≠ 0 := pow_ne_zero m hw
    have h2wm : (2 : ℂ) ^ m * w ^ m ≠ 0 := mul_ne_zero h2m hwm
    have hQ_eq' : Q.eval (Complex.joukowsky w) =
        c * (∏ j : Fin m, (w - z j)) * (∏ j : Fin m, (w - wroot j)) /
          ((2 : ℂ) ^ m * w ^ m) := by
      rw [hQ_eq, mul_pow]
      ring
    rw [← mul_div_assoc (w ^ (n - m) * _), div_eq_div_iff hden_ne hQ_ne, hQ_eq', hpow]
    calc (2 : ℂ) ^ m * (w ^ (n - m) * w ^ m * P.eval (Complex.joukowsky w)) *
          (c * (∏ j : Fin m, (w - z j)) * (∏ j : Fin m, (w - wroot j)) /
            ((2 : ℂ) ^ m * w ^ m))
        = (w ^ (n - m) * P.eval (Complex.joukowsky w) * c *
            (∏ j : Fin m, (w - z j)) * (∏ j : Fin m, (w - wroot j))) *
            (((2 : ℂ) ^ m * w ^ m) / ((2 : ℂ) ^ m * w ^ m)) := by ring
    _ = (w ^ (n - m) * P.eval (Complex.joukowsky w) * c *
            (∏ j : Fin m, (w - z j)) * (∏ j : Fin m, (w - wroot j))) *
            ((∏ j : Fin m, (1 - starRingEnd ℂ (wroot j) * w)) /
              (∏ j : Fin m, (1 - starRingEnd ℂ (wroot j) * w))) := by
        rw [div_self h2wm, div_self hb_ne]
    _ = _ := by ring
  have hG_sphere : ∀ w ∈ Metric.sphere (0 : ℂ) 1, ‖G w‖ ≤ M := by
    intro w hw
    rw [Metric.mem_sphere, dist_zero_right] at hw
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
    have hnz : ∀ j : Fin m, w ≠ z j := fun j h ↦ by linarith [hz_norm j, h ▸ hw]
    have hnw : ∀ j : Fin m, w ≠ wroot j := fun j h ↦ by
      have h1 : (1 : ℝ) ≤ (1 + ϱ)⁻¹ := by
        have := hwroot_norm j
        rwa [← h, hw] at this
      have h2 : (1 + ϱ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hn1 : ∀ j : Fin m, 1 - starRingEnd ℂ (wroot j) * w ≠ 0 := fun j h ↦ by
      have h0 : ‖w - wroot j‖ = 0 := by
        rw [blaschke_ratio_norm_eq_one hw, h, norm_zero]
      exact hnw j (sub_eq_zero.mp (norm_eq_zero.mp h0))
    rw [hGR_eq w hw0 hnz hnw hn1, norm_mul, norm_mul, norm_pow, hw, one_pow, one_mul]
    have hprod_one : ‖∏ j : Fin m, (w - wroot j) / (1 - starRingEnd ℂ (wroot j) * w)‖ = 1 := by
      rw [norm_prod]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      rw [norm_div, blaschke_ratio_norm_eq_one hw, div_self]
      exact norm_ne_zero_iff.mpr (hn1 j)
    rw [hprod_one, one_mul]
    have hJw : Complex.joukowsky w = (w.re : ℂ) := by
      have hw_inv : w⁻¹ = starRingEnd ℂ w := by
        have hnsq : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
        rw [Complex.inv_def, hnsq]
        simp
      rw [Complex.joukowsky_def, hw_inv, Complex.add_conj]
      simp
    have hre_mem : w.re ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, ← abs_le, ← hw]
      exact Complex.abs_re_le_norm w
    have hR_real : R w = ((p.eval w.re / q.eval w.re : ℝ) : ℂ) := by
      simp only [R, hJw, P, Q, eval_map_ofReal, Complex.ofReal_div]
    rw [hR_real, Complex.norm_real, Real.norm_eq_abs]
    exact hbound w.re hre_mem
  have hG_closedBall : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ‖G w‖ ≤ M := by
    intro w hw
    have hdiff_on : DiffContOnCl ℂ G (Metric.ball (0 : ℂ) 1) := by
      have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) (1 + ϱ) := by
        intro u hu
        rw [Metric.mem_closedBall, dist_zero_right] at hu
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      exact DifferentiableOn.diffContOnCl fun u hu ↦
        (hG_diff u (hsub (Metric.closure_ball_subset_closedBall hu))).differentiableWithinAt
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff_on ?_ ?_
    · rw [frontier_ball (0 : ℂ) one_ne_zero]
      exact hG_sphere
    · simpa [closure_ball (0 : ℂ) one_ne_zero] using hw
  set δ : ℝ := ϱ / (2 * n)
  have hδ0 : 0 < δ := by positivity
  have hδ_le : δ ≤ ϱ / 2 := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have h2n : 2 ≤ 2 * (n : ℝ) := by linarith
    exact div_le_div_of_nonneg_left hϱ.le (by positivity) h2n
  set κ : ℝ := ϱ / ((2 + ϱ) * (1 + ϱ))
  have hκ0 : 0 < κ := by positivity
  set K : ℝ := Real.exp (ϱ / 2 + ϱ / (2 * κ ^ 2))
  have hK0 : 0 < K := Real.exp_pos _
  have hR_inner : ∀ w : ℂ, (1 + δ)⁻¹ ≤ ‖w‖ → ‖w‖ ≤ 1 → ‖R w‖ ≤ K * M := by
    intro w hw1 hw2
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le (inv_pos.mpr (by linarith)) hw1).ne'
    have hinv_lt : (1 + ϱ)⁻¹ < (1 + δ)⁻¹ :=
      inv_strictAnti₀ (by linarith) (by linarith)
    have hnz : ∀ j : Fin m, w ≠ z j := fun j h ↦ by linarith [hz_norm j, h ▸ hw2]
    have hnw : ∀ j : Fin m, w ≠ wroot j := fun j h ↦
      by linarith [hwroot_norm j, h ▸ hw1, hinv_lt]
    have hn1 : ∀ j : Fin m, 1 - starRingEnd ℂ (wroot j) * w ≠ 0 := fun j h ↦ by
      have hmul1 : starRingEnd ℂ (wroot j) * w = 1 := (sub_eq_zero.mp h).symm
      have hnorm1 : ‖wroot j‖ * ‖w‖ = 1 := by
        simpa [Complex.norm_mul, Complex.norm_conj] using congr_arg Norm.norm hmul1
      have hlt : ‖wroot j‖ * ‖w‖ < 1 := by
        have h1 : ‖wroot j‖ * ‖w‖ ≤ (1 + ϱ)⁻¹ * 1 :=
          mul_le_mul (hwroot_norm j) hw2 (norm_nonneg w) (inv_nonneg.mpr (by linarith))
        have h2 : (1 + ϱ)⁻¹ * 1 < 1 := by
          rw [mul_one]
          exact inv_lt_one_of_one_lt₀ (by linarith)
        exact h1.trans_lt h2
      linarith
    have hG_eq := hGR_eq w hw0 hnz hnw hn1
    have hden_prod : ∏ j : Fin m, (w - wroot j) / (1 - starRingEnd ℂ (wroot j) * w) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      exact div_ne_zero (sub_ne_zero.mpr (hnw j)) (hn1 j)
    have hR_eq : R w = G w * (w ^ (n - m))⁻¹ *
        ∏ j : Fin m, (1 - starRingEnd ℂ (wroot j) * w) / (w - wroot j) := by
      have hinv_prod : (∏ j : Fin m, (w - wroot j) / (1 - starRingEnd ℂ (wroot j) * w))⁻¹ =
          ∏ j : Fin m, (1 - starRingEnd ℂ (wroot j) * w) / (w - wroot j) := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ inv_div _ _
      have h1 : w ^ (n - m) * (w ^ (n - m))⁻¹ = 1 :=
        mul_inv_cancel₀ (pow_ne_zero (n - m) hw0)
      have h2 : (∏ j : Fin m, (w - wroot j) / (1 - starRingEnd ℂ (wroot j) * w)) *
          ∏ j : Fin m, (1 - starRingEnd ℂ (wroot j) * w) / (w - wroot j) = 1 := by
        rw [← hinv_prod, mul_inv_cancel₀ hden_prod]
      have h3 : R w = R w * (w ^ (n - m) * (w ^ (n - m))⁻¹) *
          ((∏ j : Fin m, (w - wroot j) / (1 - starRingEnd ℂ (wroot j) * w)) *
            ∏ j : Fin m, (1 - starRingEnd ℂ (wroot j) * w) / (w - wroot j)) := by
        rw [h1, h2, mul_one, mul_one]
      rw [h3, hG_eq]
      ring
    rw [hR_eq, norm_mul, norm_mul, norm_inv, norm_pow, norm_prod]
    have hG_le : ‖G w‖ ≤ M :=
      hG_closedBall w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw2)
    have hpow_le : (‖w‖ ^ (n - m))⁻¹ ≤ Real.exp (ϱ / 2) := by
      have hw_inv : ‖w‖⁻¹ ≤ 1 + δ :=
        (inv_le_comm₀ (by linarith) (norm_pos_iff.mpr hw0)).mp hw1
      have h1d : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
      calc (‖w‖ ^ (n - m))⁻¹ = (‖w‖⁻¹) ^ (n - m) := (inv_pow ‖w‖ (n - m)).symm
      _ ≤ (Real.exp δ) ^ (n - m) := pow_le_pow_left₀ (by positivity) (hw_inv.trans h1d) _
      _ ≤ (Real.exp δ) ^ n := by
          have hexp1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le
          exact pow_le_pow_right₀ hexp1 (Nat.sub_le n m)
      _ = Real.exp ((n : ℝ) * δ) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (ϱ / 2) := by
          congr 1
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [show δ = ϱ / (2 * n) from rfl]
          field_simp
    have hblaschke_le : ∏ j : Fin m, ‖(1 - starRingEnd ℂ (wroot j) * w) / (w - wroot j)‖ ≤
        Real.exp (ϱ / (2 * κ ^ 2)) := by
      calc ∏ j : Fin m, ‖(1 - starRingEnd ℂ (wroot j) * w) / (w - wroot j)‖
          ≤ ∏ _j : Fin m, Real.exp (δ / κ ^ 2) := by
            gcongr with j _
            rw [norm_div]
            exact blaschke_inv_ratio_le hϱ hδ0 hδ_le (hwroot_norm j) hw1 hw2
      _ = (Real.exp (δ / κ ^ 2)) ^ m := by rw [Finset.prod_const, Finset.card_fin]
      _ ≤ (Real.exp (δ / κ ^ 2)) ^ n :=
          pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hmn
      _ = Real.exp ((n : ℝ) * (δ / κ ^ 2)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (ϱ / (2 * κ ^ 2)) := by
          congr 1
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [show δ = ϱ / (2 * n) from rfl]
          field_simp
    calc ‖G w‖ * (‖w‖ ^ (n - m))⁻¹ *
          ∏ j : Fin m, ‖(1 - starRingEnd ℂ (wroot j) * w) / (w - wroot j)‖
        ≤ M * Real.exp (ϱ / 2) * Real.exp (ϱ / (2 * κ ^ 2)) := by
          refine mul_le_mul (mul_le_mul hG_le hpow_le (by positivity) hM) hblaschke_le
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    _ = K * M := by rw [mul_assoc, ← Real.exp_add]; ring
  have hR_annulus : ∀ z' : ℂ, (1 + δ)⁻¹ ≤ ‖z'‖ → ‖z'‖ ≤ 1 + δ → ‖R z'‖ ≤ K * M := by
    intro z' hz1 hz2
    rcases le_or_gt ‖z'‖ 1 with hle1 | hgt1
    · exact hR_inner z' hz1 hle1
    · have hR_inv : R z' = R z'⁻¹ := by simp [R, Complex.joukowsky_inv]
      rw [hR_inv]
      have hz'_pos : 0 < ‖z'‖ := by linarith
      refine hR_inner z'⁻¹ ?_ ?_
      · rw [norm_inv]
        exact inv_anti₀ hz'_pos hz2
      · rw [norm_inv]
        exact inv_le_one_of_one_le₀ hgt1.le
  have hR_diff : ∀ z' : ℂ, (1 + ϱ)⁻¹ < ‖z'‖ → ‖z'‖ < 1 + ϱ → DifferentiableAt ℂ R z' := by
    intro z' hz1 hz2
    have hz'0 : z' ≠ 0 := norm_ne_zero_iff.mp (lt_trans (inv_pos.mpr (by linarith)) hz1).ne'
    have hQ_ne : Q.eval (Complex.joukowsky z') ≠ 0 := by
      rw [hQ_prod]
      refine mul_ne_zero hc0 (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
      rw [← hz_J j, sub_ne_zero]
      intro hEq
      rcases (Complex.joukowsky_eq_joukowsky_iff hz'0 (hz0 j)).mp hEq with rfl | hmul
      · linarith [hz_norm j]
      · have hnorm1 : ‖z'‖ * ‖z j‖ = 1 := by simpa [norm_mul] using congr_arg Norm.norm hmul
        have hz'inv : ‖z'‖ = (‖z j‖)⁻¹ := eq_inv_of_mul_eq_one_left hnorm1
        have hle : (‖z j‖)⁻¹ ≤ (1 + ϱ)⁻¹ := inv_anti₀ (by linarith) (hz_norm j)
        linarith
    have hJ : DifferentiableAt ℂ Complex.joukowsky z' := Complex.differentiableAt_joukowsky hz'0
    exact ((P.differentiableAt).comp z' hJ).div ((Q.differentiableAt).comp z' hJ) hQ_ne
  set θ : ℝ := Real.arccos x
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hx.2
  have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr hx.1
  have hcosθ : Real.cos θ = x := Real.cos_arccos hx.1.le hx.2.le
  have hsinθ : Real.sin θ = Real.sqrt (1 - x ^ 2) := Real.sin_arccos x
  have hsinθ_pos : 0 < Real.sin θ := by
    rw [hsinθ]
    exact Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
  set z₀ : ℂ := Complex.exp (θ * Complex.I)
  have hz₀_norm : ‖z₀‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  set rc : ℝ := ϱ / ((2 + ϱ) * n)
  have hrc0 : 0 < rc := by positivity
  have hrc_le_δ : rc ≤ δ := by
    rw [show δ = ϱ / (2 * n) from rfl, show rc = ϱ / ((2 + ϱ) * n) from rfl]
    exact div_le_div_of_nonneg_left hϱ.le (by positivity) (by nlinarith)
  have hrc_le_inv : rc ≤ 1 - (1 + δ)⁻¹ := by
    have h1d : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp; ring
    rw [h1d, show rc = δ / (1 + ϱ / 2) from by
      rw [show δ = ϱ / (2 * n) from rfl, show rc = ϱ / ((2 + ϱ) * n) from rfl]
      field_simp]
    exact div_le_div_of_nonneg_left hδ0.le (by linarith) (by linarith)
  have hball_sub : Metric.closedBall z₀ rc ⊆ {z' : ℂ | (1 + δ)⁻¹ ≤ ‖z'‖ ∧ ‖z'‖ ≤ 1 + δ} := by
    intro z' hz'
    rw [Metric.mem_closedBall, dist_eq_norm] at hz'
    have hlow : ‖z₀‖ - ‖z' - z₀‖ ≤ ‖z'‖ := by
      have := norm_sub_norm_le z₀ z'
      rw [norm_sub_rev] at this
      linarith
    have hhigh : ‖z'‖ ≤ ‖z₀‖ + ‖z' - z₀‖ := by
      have := norm_add_le z₀ (z' - z₀)
      simpa using this
    exact ⟨by linarith, by linarith⟩
  have hball_open_sub : Metric.closedBall z₀ rc ⊆ {z' : ℂ | (1 + ϱ)⁻¹ < ‖z'‖ ∧ ‖z'‖ < 1 + ϱ} := by
    intro z' hz'
    obtain ⟨h1, h2⟩ := hball_sub hz'
    have hinv_lt : (1 + ϱ)⁻¹ < (1 + δ)⁻¹ := inv_strictAnti₀ (by linarith) (by linarith)
    exact ⟨hinv_lt.trans_le h1, h2.trans_lt (by linarith)⟩
  have hR_diff_on : DiffContOnCl ℂ R (Metric.ball z₀ rc) := by
    refine DifferentiableOn.diffContOnCl fun u hu ↦
      (hR_diff u ?_ ?_).differentiableWithinAt
    · exact (hball_open_sub (Metric.closure_ball_subset_closedBall hu)).1
    · exact (hball_open_sub (Metric.closure_ball_subset_closedBall hu)).2
  have hderivR_le : ‖deriv R z₀‖ ≤ K * M / rc := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hrc0 hR_diff_on fun u hu ↦ ?_
    obtain ⟨h1, h2⟩ := hball_sub (Metric.sphere_subset_closedBall hu)
    exact hR_annulus u h1 h2
  have hR_chain : deriv R z₀ * (z₀ * Complex.I) =
      ((deriv (fun t : ℝ ↦ p.eval t / q.eval t) x * (-Real.sin θ) : ℝ) : ℂ) := by
    have hφ : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) (z₀ * Complex.I) θ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) (1 * Complex.I) θ :=
        (Complex.ofRealCLM.hasDerivAt).mul_const Complex.I
      simpa [z₀, mul_comm] using h1.cexp
    have hz₀_diff : DifferentiableAt ℂ R z₀ :=
      hR_diff z₀ ((inv_lt_one_of_one_lt₀ (by linarith)).trans_eq hz₀_norm.symm)
        (hz₀_norm.symm ▸ by linarith)
    have hL : HasDerivAt (fun t : ℝ ↦ R (Complex.exp ((t : ℂ) * Complex.I)))
        (deriv R z₀ * (z₀ * Complex.I)) θ := by
      have hc := (hz₀_diff.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hφ
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using hc
    have hqx : q.eval x ≠ 0 := eval_denom_ne_zero_of_sep hϱ hsep (Set.Ioo_subset_Icc_self hx)
    have hf_rat : HasDerivAt (fun t : ℝ ↦ p.eval t / q.eval t)
        (deriv (fun t : ℝ ↦ p.eval t / q.eval t) x) (Real.cos θ) := by
      rw [hcosθ]
      exact (p.differentiableAt.div q.differentiableAt hqx).hasDerivAt
    have hR_real : HasDerivAt (fun t : ℝ ↦ ((p.eval (Real.cos t) / q.eval (Real.cos t) : ℝ) : ℂ))
        ((deriv (fun t : ℝ ↦ p.eval t / q.eval t) x * (-Real.sin θ) : ℝ) : ℂ) θ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ p.eval (Real.cos t) / q.eval (Real.cos t))
          (deriv (fun t : ℝ ↦ p.eval t / q.eval t) x * (-Real.sin θ)) θ :=
        hf_rat.comp θ (Real.hasDerivAt_cos θ)
      exact h1.ofReal_comp
    have heq : (fun t : ℝ ↦ R (Complex.exp ((t : ℂ) * Complex.I))) =
        (fun t : ℝ ↦ ((p.eval (Real.cos t) / q.eval (Real.cos t) : ℝ) : ℂ)) := by
      funext t
      simp only [R, Complex.joukowsky_exp_ofReal_mul_I, P, Q, eval_map_ofReal, Complex.ofReal_div]
    rw [heq] at hL
    exact hL.unique hR_real
  have hnorm_chain : ‖deriv R z₀‖ =
      |deriv (fun t : ℝ ↦ p.eval t / q.eval t) x| * Real.sqrt (1 - x ^ 2) := by
    have h1 := congr_arg Norm.norm hR_chain
    rw [norm_mul, norm_mul, hz₀_norm, Complex.norm_I, mul_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hsinθ_pos, hsinθ] at h1
    exact h1
  calc |deriv (fun t : ℝ ↦ p.eval t / q.eval t) x|
      = ‖deriv R z₀‖ / Real.sqrt (1 - x ^ 2) := by
        rw [hnorm_chain, mul_div_cancel_right₀ _ (hsinθ ▸ hsinθ_pos.ne')]
  _ ≤ (K * M / rc) / Real.sqrt (1 - x ^ 2) :=
        div_le_div_of_nonneg_right hderivR_le (Real.sqrt_nonneg _)
  _ = K * ((2 + ϱ) / ϱ) * (n : ℝ) * M / Real.sqrt (1 - x ^ 2) := by
        congr 1
        rw [show rc = ϱ / ((2 + ϱ) * n) from rfl]
        field_simp

/-- **Borwein--Erdélyi--Zhang rational Bernstein inequality**: for every pole-separation radius
`ϱ > 0`, there exists a constant `C > 0` depending only on `ϱ` such that every `r` in
`IsPoleSeparatedRat ϱ n` (`n ≥ 1`) bounded in magnitude by `M ≥ 0` on `[-1, 1]` satisfies
`|deriv r x| ≤ C * n * M / Real.sqrt (1 - x ^ 2)` for all `x ∈ (-1, 1)`. -/
theorem exists_deriv_bound_isPoleSeparatedRat {ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∃ C > 0, ∀ (n : ℕ), 1 ≤ n → ∀ (r : ℝ → ℝ), IsPoleSeparatedRat ϱ n r →
      ∀ (M : ℝ), 0 ≤ M → (∀ t ∈ Set.Icc (-1 : ℝ) 1, |r t| ≤ M) →
      ∀ x ∈ Set.Ioo (-1 : ℝ) 1, |deriv r x| ≤ C * (n : ℝ) * M / Real.sqrt (1 - x ^ 2) := by
  set κ : ℝ := ϱ / ((2 + ϱ) * (1 + ϱ))
  set C : ℝ := Real.exp (ϱ / 2 + ϱ / (2 * κ ^ 2)) * ((2 + ϱ) / ϱ)
  refine ⟨C, by positivity, fun n hn r hr M hM hbound x hx ↦ ?_⟩
  rcases hr with ⟨p, q, hp, hq, hq0, hsep, hval⟩
  have hev : r =ᶠ[nhds x] fun t : ℝ ↦ p.eval t / q.eval t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact hval t (Set.Ioo_subset_Icc_self ht)
  rw [hev.deriv_eq]
  have hbound' : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |p.eval t / q.eval t| ≤ M := fun t ht ↦ by
    simpa [hval t ht] using hbound t ht
  exact deriv_bound_isPoleSeparatedRat_aux hϱ hn hp hq hq0 hsep hM hbound' hx

end BernsteinInequality

section InverseApproximation

private lemma geom_sum_pow_le {q : ℝ} (hq : 1 < q) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), q ^ k ≤ (q / (q - 1)) * q ^ K := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [geom_sum_eq hq.ne', div_le_iff₀ hq1]
  have hpow : q ^ (K + 1) = q * q ^ K := by ring
  calc q ^ (K + 1) - 1 ≤ q ^ (K + 1) := sub_le_self _ zero_le_one
  _ = (q / (q - 1) * q ^ K) * (q - 1) := by rw [hpow]; field_simp

/-- **Fixed-pole inverse approximation theorem**: if `f` is continuous on `[-1, 1]` and can be
approximated uniformly on `[-1, 1]` by rational functions `r ∈ IsPoleSeparatedRat ϱ n` at rate
`C * n ^ (-s)` for some `0 < s < 1`, then for every `0 < s' ≤ s` and every compact subinterval
`[a, b] ⊂ (-1, 1)` (`-1 < a`, `b < 1`), `f` is `s'`-Hölder continuous on `[a, b]`. -/
theorem holderOn_of_isPoleSeparatedRat_approx {ϱ s C : ℝ} (hϱ : 0 < ϱ) (hs0 : 0 < s)
    (hs1 : s < 1) (hC : 0 ≤ C) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (happrox : ∀ n : ℕ, 1 ≤ n →
      ∃ r : ℝ → ℝ, IsPoleSeparatedRat ϱ n r ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x - r x| ≤ C * (n : ℝ) ^ (-s))
    {s' : ℝ} (hs'0 : 0 < s') (hs's : s' ≤ s) {a b : ℝ} (ha : -1 < a) (hb : b < 1) :
    ∃ L ≥ 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ L * |x - y| ^ s' := by
  by_cases hab : a ≤ b
  swap
  · refine ⟨0, le_rfl, fun x hx ↦ False.elim (hab (hx.1.trans hx.2))⟩
  obtain ⟨C_bez, hC_bez0, hbez⟩ := exists_deriv_bound_isPoleSeparatedRat hϱ
  have hsub_Icc : Set.Icc a b ⊆ Set.Icc (-1 : ℝ) 1 :=
    fun t ht ↦ ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩
  have hsub_Ioo : Set.Icc a b ⊆ Set.Ioo (-1 : ℝ) 1 :=
    fun t ht ↦ ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  obtain ⟨Mf, hMf_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hMf0 : 0 ≤ Mf := (norm_nonneg (f 0)).trans (hMf_bound 0 ⟨by norm_num, by norm_num⟩)
  choose r hr_rat hr_err using fun k : ℕ ↦ happrox (2 ^ k) Nat.one_le_two_pow
  have hr0_bound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |r 0 t| ≤ Mf + C := fun t ht ↦ by
    have hft : |f t| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf_bound t ht
    have herr : |f t - r 0 t| ≤ C := by
      simpa using hr_err 0 t ht
    calc |r 0 t| = |f t - (f t - r 0 t)| := by ring_nf
    _ ≤ |f t| + |f t - r 0 t| := abs_sub _ _
    _ ≤ Mf + C := add_le_add hft herr
  have huk_bound : ∀ k : ℕ, 1 ≤ k → ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |r k t - r (k - 1) t| ≤ C * (1 + (2 : ℝ) ^ s) * (2 : ℝ) ^ (-((k : ℝ) * s)) := by
    intro k hk t ht
    have h1 := hr_err k t ht
    have h2 := hr_err (k - 1) t ht
    have he1 : ((2 ^ k : ℕ) : ℝ) ^ (-s) = (2 : ℝ) ^ (-((k : ℝ) * s)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k,
        ← Real.rpow_mul (by norm_num)]
      ring_nf
    have he2 : ((2 ^ (k - 1) : ℕ) : ℝ) ^ (-s) = (2 : ℝ) ^ s * (2 : ℝ) ^ (-((k : ℝ) * s)) := by
      have hk_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk, Nat.cast_one]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (k - 1),
        ← Real.rpow_mul (by norm_num), hk_eq]
      rw [show (((k : ℝ) - 1) * (-s)) = s + -((k : ℝ) * s) by ring, Real.rpow_add (by norm_num)]
    rw [he1] at h1
    rw [he2] at h2
    calc |r k t - r (k - 1) t| = |(r k t - f t) + (f t - r (k - 1) t)| := by ring_nf
    _ ≤ |r k t - f t| + |f t - r (k - 1) t| := abs_add_le _ _
    _ = |f t - r k t| + |f t - r (k - 1) t| := by rw [abs_sub_comm (r k t) (f t)]
    _ ≤ C * (2 : ℝ) ^ (-((k : ℝ) * s)) + C * ((2 : ℝ) ^ s * (2 : ℝ) ^ (-((k : ℝ) * s))) :=
        add_le_add h1 h2
    _ = C * (1 + (2 : ℝ) ^ s) * (2 : ℝ) ^ (-((k : ℝ) * s)) := by ring
  set δab : ℝ := Real.sqrt ((1 - b) * (1 + a))
  have hδab0 : 0 < δab := Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hb) (by linarith))
  have hsqrt_ge : ∀ t ∈ Set.Icc a b, δab ≤ Real.sqrt (1 - t ^ 2) := fun t ht ↦ by
    refine Real.sqrt_le_sqrt ?_
    have h1t : 1 - b ≤ 1 - t := by linarith [ht.2]
    have h2t : 1 + a ≤ 1 + t := by linarith [ht.1]
    calc (1 - b) * (1 + a) ≤ (1 - t) * (1 + t) :=
          mul_le_mul h1t h2t (by linarith) (sub_nonneg.mpr (ht.2.trans hb.le))
    _ = 1 - t ^ 2 := by ring
  have hdiff_r0 : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |r 0 x - r 0 y| ≤ (C_bez * (Mf + C) / δab) * |x - y| := by
    intro x hx y hy
    have hderiv : ∀ t ∈ Set.Icc a b, |deriv (r 0) t| ≤ C_bez * (Mf + C) / δab := by
      intro t ht
      have hb0 := hbez 1 le_rfl (r 0) (hr_rat 0) (Mf + C) (by positivity) hr0_bound t (hsub_Ioo ht)
      have hden_pos : 0 < Real.sqrt (1 - t ^ 2) := hδab0.trans_le (hsqrt_ge t ht)
      calc |deriv (r 0) t| ≤ C_bez * ((1 : ℕ) : ℝ) * (Mf + C) / Real.sqrt (1 - t ^ 2) := hb0
      _ = C_bez * (Mf + C) / Real.sqrt (1 - t ^ 2) := by norm_num
      _ ≤ C_bez * (Mf + C) / δab :=
          div_le_div_of_nonneg_left (by positivity) hδab0 (hsqrt_ge t ht)
    simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hr_rat 0).differentiableAt hϱ (hsub_Ioo ht)) hderiv hy hx
  set C₁ : ℝ := (2 * C_bez * C * (1 + (2 : ℝ) ^ s)) / δab
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hdiff_uk : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |(r k x - r (k - 1) x) - (r k y - r (k - 1) y)| ≤
        C₁ * (2 : ℝ) ^ ((k : ℝ) * (1 - s)) * |x - y| := by
    intro k hk x hx y hy
    have huk_rat : IsPoleSeparatedRat ϱ (2 ^ (k + 1)) (r k - r (k - 1)) := by
      have hdeg : 2 ^ k + 2 ^ (k - 1) ≤ 2 ^ (k + 1) := by
        have hk_le : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k 1)
        calc 2 ^ k + 2 ^ (k - 1) ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left hk_le _
        _ = 2 ^ (k + 1) := by ring
      exact ((hr_rat k).sub hϱ (hr_rat (k - 1))).mono_deg hdeg
    have hderiv : ∀ t ∈ Set.Icc a b,
        |deriv (r k - r (k - 1)) t| ≤ C₁ * (2 : ℝ) ^ ((k : ℝ) * (1 - s)) := by
      intro t ht
      have hM_nn : 0 ≤ C * (1 + (2 : ℝ) ^ s) * (2 : ℝ) ^ (-((k : ℝ) * s)) := by positivity
      have hbd := hbez (2 ^ (k + 1)) Nat.one_le_two_pow (r k - r (k - 1)) huk_rat
        (C * (1 + (2 : ℝ) ^ s) * (2 : ℝ) ^ (-((k : ℝ) * s))) hM_nn (huk_bound k hk) t
        (hsub_Ioo ht)
      have hpow_eq : ((2 ^ (k + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * s)) =
          2 * (2 : ℝ) ^ ((k : ℝ) * (1 - s)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ', ← Real.rpow_natCast (2 : ℝ) k]
        rw [mul_assoc, ← Real.rpow_add (by norm_num)]
        congr 1
        ring_nf
      calc |deriv (r k - r (k - 1)) t|
          ≤ C_bez * ((2 ^ (k + 1) : ℕ) : ℝ) *
              (C * (1 + (2 : ℝ) ^ s) * (2 : ℝ) ^ (-((k : ℝ) * s))) / Real.sqrt (1 - t ^ 2) := hbd
      _ = C_bez * C * (1 + (2 : ℝ) ^ s) *
              (((2 ^ (k + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * s))) / Real.sqrt (1 - t ^ 2) := by
            ring
      _ = (2 * C_bez * C * (1 + (2 : ℝ) ^ s)) / Real.sqrt (1 - t ^ 2) *
              (2 : ℝ) ^ ((k : ℝ) * (1 - s)) := by
            rw [hpow_eq]; ring
      _ ≤ C₁ * (2 : ℝ) ^ ((k : ℝ) * (1 - s)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) hδab0 (hsqrt_ge t ht)
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
        (fun t ht ↦ huk_rat.differentiableAt hϱ (hsub_Ioo ht)) hderiv hy hx
  set q : ℝ := (2 : ℝ) ^ (1 - s)
  have hq_gt : 1 < q := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hs1)
  set C₀ : ℝ := C_bez * (Mf + C) / δab
  set L_s : ℝ := 2 * C + C₀ + C₁ * (q / (q - 1)) * (2 : ℝ) ^ (1 - s)
  have hL_s0 : 0 ≤ L_s := by positivity
  have hholder_s : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x - y| < 1 →
      |f x - f y| ≤ L_s * |x - y| ^ s := by
    intro x hx y hy hxy1
    rcases eq_or_ne x y with rfl | hne
    · simp [Real.zero_rpow hs0.ne']
    have hd_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨K, hK_pos, hK1, hK2⟩ : ∃ K : ℕ, 1 ≤ K ∧
        (2 : ℝ) ^ (-(K : ℝ)) < |x - y| ∧ |x - y| ≤ (2 : ℝ) ^ (-((K - 1 : ℕ) : ℝ)) := by
      have hinv_gt : 1 < |x - y|⁻¹ := one_lt_inv_iff₀.mpr ⟨hd_pos, hxy1⟩
      obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, (2 : ℝ) ^ m ≤ |x - y|⁻¹ ∧ |x - y|⁻¹ < (2 : ℝ) ^ (m + 1) := by
        obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt |x - y|⁻¹ (show (1 : ℝ) < 2 by norm_num)
        induction m with
        | zero => exfalso; linarith
        | succ k ih =>
          by_cases hk : (2 : ℝ) ^ k ≤ |x - y|⁻¹
          · exact ⟨k, hk, hm⟩
          · exact ih (not_le.mp hk)
      refine ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), ?_, ?_⟩
      · rw [← Real.rpow_natCast (2 : ℝ) (m + 1)] at hm2
        rw [Real.rpow_neg (by norm_num)]
        exact inv_lt_of_inv_lt₀ hd_pos hm2
      · simp only [Nat.add_sub_cancel]
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
        exact (le_inv_comm₀ hd_pos (pow_pos (by norm_num : (0 : ℝ) < 2) m)).mpr hm1
    have htele : f x - f y = (f x - r K x) - (f y - r K y) + (r 0 x - r 0 y) +
        ∑ k ∈ Finset.Icc 1 K, ((r k x - r (k - 1) x) - (r k y - r (k - 1) y)) := by
      have hsum_seq : ∀ (g : ℕ → ℝ) (N : ℕ), 1 ≤ N →
          ∑ k ∈ Finset.Icc 1 N, (g k - g (k - 1)) = g N - g 0 := by
        intro g N hN
        induction N with
        | zero => contradiction
        | succ m ih =>
          rcases eq_or_ne m 0 with rfl | hm0
          · simp
          · rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)),
              ih (Nat.one_le_iff_ne_zero.mpr hm0)]
            simp only [Nat.add_sub_cancel]
            ring
      rw [Finset.sum_sub_distrib, hsum_seq (fun k ↦ r k x) K hK_pos,
        hsum_seq (fun k ↦ r k y) K hK_pos]
      ring
    have herr_x : |f x - r K x| ≤ C * |x - y| ^ s := by
      have hK_err := hr_err K x (hsub_Icc hx)
      have hpow_le : ((2 ^ K : ℕ) : ℝ) ^ (-s) ≤ |x - y| ^ s := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) K,
          ← Real.rpow_mul (by norm_num)]
        have hlt : (2 : ℝ) ^ (-(K : ℝ)) ≤ |x - y| := hK1.le
        calc (2 : ℝ) ^ ((K : ℝ) * -s) = ((2 : ℝ) ^ (-(K : ℝ))) ^ s := by
              rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
        _ ≤ |x - y| ^ s := Real.rpow_le_rpow (by positivity) hlt hs0.le
      exact hK_err.trans (mul_le_mul_of_nonneg_left hpow_le hC)
    have herr_y : |f y - r K y| ≤ C * |x - y| ^ s := by
      have hK_err := hr_err K y (hsub_Icc hy)
      have hpow_le : ((2 ^ K : ℕ) : ℝ) ^ (-s) ≤ |x - y| ^ s := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) K,
          ← Real.rpow_mul (by norm_num)]
        have hlt : (2 : ℝ) ^ (-(K : ℝ)) ≤ |x - y| := hK1.le
        calc (2 : ℝ) ^ ((K : ℝ) * -s) = ((2 : ℝ) ^ (-(K : ℝ))) ^ s := by
              rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
        _ ≤ |x - y| ^ s := Real.rpow_le_rpow (by positivity) hlt hs0.le
      exact hK_err.trans (mul_le_mul_of_nonneg_left hpow_le hC)
    have hr0_xy : |r 0 x - r 0 y| ≤ C₀ * |x - y| ^ s := by
      have hd_le : |x - y| ≤ |x - y| ^ s := by
        calc |x - y| = |x - y| ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ |x - y| ^ s := Real.rpow_le_rpow_of_exponent_ge hd_pos hxy1.le hs1.le
      exact (hdiff_r0 x hx y hy).trans (mul_le_mul_of_nonneg_left hd_le (by positivity))
    have hsum_xy : |∑ k ∈ Finset.Icc 1 K, ((r k x - r (k - 1) x) - (r k y - r (k - 1) y))| ≤
        C₁ * (q / (q - 1)) * (2 : ℝ) ^ (1 - s) * |x - y| ^ s := by
      calc |∑ k ∈ Finset.Icc 1 K, ((r k x - r (k - 1) x) - (r k y - r (k - 1) y))|
          ≤ ∑ k ∈ Finset.Icc 1 K, |(r k x - r (k - 1) x) - (r k y - r (k - 1) y)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 K, C₁ * (2 : ℝ) ^ ((k : ℝ) * (1 - s)) * |x - y| := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            exact hdiff_uk k (Finset.mem_Icc.mp hk).1 x hx y hy
      _ = C₁ * |x - y| * ∑ k ∈ Finset.Icc 1 K, q ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [show q ^ k = (2 : ℝ) ^ ((k : ℝ) * (1 - s)) by
              rw [show q = (2 : ℝ) ^ (1 - s) from rfl, ← Real.rpow_natCast q k,
                ← Real.rpow_mul (by norm_num)]
              congr 1; ring]
            ring
      _ ≤ C₁ * |x - y| * ∑ k ∈ Finset.range (K + 1), q ^ k := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
            rw [Finset.mem_Icc] at hk
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2)
      _ ≤ C₁ * |x - y| * ((q / (q - 1)) * q ^ K) :=
            mul_le_mul_of_nonneg_left (geom_sum_pow_le hq_gt K) (by positivity)
      _ = C₁ * (q / (q - 1)) * (q ^ K * |x - y|) := by ring
      _ ≤ C₁ * (q / (q - 1)) * ((2 : ℝ) ^ (1 - s) * |x - y| ^ s) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hK_le : (2 : ℝ) ^ (K : ℝ) ≤ 2 * |x - y|⁻¹ := by
              have h2_le : (2 : ℝ) ^ ((K - 1 : ℕ) : ℝ) ≤ |x - y|⁻¹ := by
                have hK2' : |x - y| ≤ ((2 : ℝ) ^ ((K - 1 : ℕ) : ℝ))⁻¹ := by
                  simpa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] using hK2
                exact le_inv_of_le_inv₀ hd_pos hK2'
              have hk_eq : (K : ℝ) = 1 + ((K - 1 : ℕ) : ℝ) := by
                rw [Nat.cast_sub hK_pos, Nat.cast_one]; ring
              calc (2 : ℝ) ^ (K : ℝ) = (2 : ℝ) ^ (1 + ((K - 1 : ℕ) : ℝ)) := by rw [hk_eq]
              _ = 2 * (2 : ℝ) ^ ((K - 1 : ℕ) : ℝ) := by
                    rw [Real.rpow_add (by norm_num), Real.rpow_one]
              _ ≤ 2 * |x - y|⁻¹ := mul_le_mul_of_nonneg_left h2_le (by norm_num)
            have hqK : q ^ K ≤ (2 * |x - y|⁻¹) ^ (1 - s) := by
              rw [show q = (2 : ℝ) ^ (1 - s) from rfl, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num)]
              exact Real.rpow_le_rpow (by positivity) hK_le (sub_nonneg.mpr hs1.le)
            calc q ^ K * |x - y| ≤ (2 * |x - y|⁻¹) ^ (1 - s) * |x - y| :=
                  mul_le_mul_of_nonneg_right hqK hd_pos.le
            _ = (2 : ℝ) ^ (1 - s) * (|x - y| ^ (-(1 - s)) * |x - y|) := by
                  rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr hd_pos.le),
                    Real.inv_rpow hd_pos.le, Real.rpow_neg hd_pos.le]
                  ring
            _ = (2 : ℝ) ^ (1 - s) * |x - y| ^ s := by
                  congr 1
                  calc |x - y| ^ (-(1 - s)) * |x - y|
                      = |x - y| ^ (-(1 - s)) * |x - y| ^ (1 : ℝ) := by rw [Real.rpow_one]
                  _ = |x - y| ^ (-(1 - s) + 1) := (Real.rpow_add hd_pos _ _).symm
                  _ = |x - y| ^ s := by ring_nf
      _ = C₁ * (q / (q - 1)) * (2 : ℝ) ^ (1 - s) * |x - y| ^ s := by ring
    calc |f x - f y|
        ≤ |(f x - r K x) - (f y - r K y) + (r 0 x - r 0 y)| +
            |∑ k ∈ Finset.Icc 1 K, ((r k x - r (k - 1) x) - (r k y - r (k - 1) y))| := by
          rw [htele]; exact abs_add_le _ _
    _ ≤ (|f x - r K x| + |f y - r K y| + |r 0 x - r 0 y|) +
            |∑ k ∈ Finset.Icc 1 K, ((r k x - r (k - 1) x) - (r k y - r (k - 1) y))| := by
          gcongr
          calc |(f x - r K x) - (f y - r K y) + (r 0 x - r 0 y)|
              ≤ |(f x - r K x) - (f y - r K y)| + |r 0 x - r 0 y| := abs_add_le _ _
          _ ≤ (|f x - r K x| + |f y - r K y|) + |r 0 x - r 0 y| := by
              gcongr; exact abs_sub _ _
    _ ≤ (C * |x - y| ^ s + C * |x - y| ^ s + C₀ * |x - y| ^ s) +
            C₁ * (q / (q - 1)) * (2 : ℝ) ^ (1 - s) * |x - y| ^ s := by
          gcongr
    _ = L_s * |x - y| ^ s := by ring
  set L : ℝ := max L_s (2 * Mf)
  refine ⟨L, le_max_of_le_left hL_s0, fun x hx y hy ↦ ?_⟩
  rcases lt_or_ge |x - y| 1 with hlt | hge
  · have hs_le : |x - y| ^ s ≤ |x - y| ^ s' := by
      rcases eq_or_ne |x - y| 0 with h0 | hne
      · simp [h0, Real.zero_rpow hs0.ne', Real.zero_rpow hs'0.ne']
      · have hpos : 0 < |x - y| := lt_of_le_of_ne (abs_nonneg _) hne.symm
        exact Real.rpow_le_rpow_of_exponent_ge hpos hlt.le hs's
    calc |f x - f y| ≤ L_s * |x - y| ^ s := hholder_s x hx y hy hlt
    _ ≤ L * |x - y| ^ s' := mul_le_mul (le_max_left _ _) hs_le (by positivity) (by positivity)
  · have h1_le : 1 ≤ |x - y| ^ s' := Real.one_le_rpow hge hs'0.le
    have hfx : |f x| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf_bound x (hsub_Icc hx)
    have hfy : |f y| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf_bound y (hsub_Icc hy)
    calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
    _ ≤ 2 * Mf := by linarith
    _ ≤ L * 1 := by rw [mul_one]; exact le_max_right _ _
    _ ≤ L * |x - y| ^ s' := mul_le_mul_of_nonneg_left h1_le (le_max_of_le_left hL_s0)

/-- **Cusp non-approximability**: for `x₀ ∈ (-1, 1)` and `0 < η < s < 1`, the cusp function
`x ↦ |x - x₀| ^ η` cannot be approximated uniformly on `[-1, 1]` by pole-separated rational
functions in `IsPoleSeparatedRat ϱ n` at rate `O(n ^ (-s))`. -/
theorem not_isPoleSeparatedRat_approx_cusp {x₀ η s ϱ C : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1)
    (hη0 : 0 < η) (hηs : η < s) (hs1 : s < 1) (hϱ : 0 < ϱ) (hC : 0 ≤ C) :
    ¬ ∀ n : ℕ, 1 ≤ n →
      ∃ r : ℝ → ℝ, IsPoleSeparatedRat ϱ n r ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(|x - x₀| ^ η) - r x| ≤ C * (n : ℝ) ^ (-s) := by
  intro happrox
  have hcont : ContinuousOn (fun x : ℝ ↦ |x - x₀| ^ η) (Set.Icc (-1 : ℝ) 1) :=
    ((continuous_id.sub continuous_const).abs.rpow_const fun _ ↦ Or.inr hη0.le).continuousOn
  let b : ℝ := (x₀ + 1) / 2
  have hx₀b : x₀ < b := by dsimp [b]; linarith [hx₀.2]
  have hb1 : b < 1 := by dsimp [b]; linarith [hx₀.2]
  obtain ⟨L, hL0, hholder⟩ := holderOn_of_isPoleSeparatedRat_approx hϱ (hη0.trans hηs) hs1 hC
    hcont happrox (hη0.trans hηs) le_rfl hx₀.1 hb1
  set t : ℝ := min (b - x₀) ((2 * (L + 1)) ^ (-(s - η)⁻¹))
  have ht_pos : 0 < t := lt_min (sub_pos.mpr hx₀b) (Real.rpow_pos_of_pos (by positivity) _)
  have ht_le_b : t ≤ b - x₀ := min_le_left _ _
  have ht_le_pow : t ≤ (2 * (L + 1)) ^ (-(s - η)⁻¹) := min_le_right _ _
  have hmem_x : x₀ + t ∈ Set.Icc x₀ b := ⟨by linarith, by linarith⟩
  have hmem_y : x₀ ∈ Set.Icc x₀ b := ⟨le_rfl, hx₀b.le⟩
  have hbd := hholder (x₀ + t) hmem_x x₀ hmem_y
  have hbd' : t ^ η ≤ L * t ^ s := by
    have hlhs : |(|(x₀ + t) - x₀| ^ η) - |x₀ - x₀| ^ η| = t ^ η := by
      rw [add_sub_cancel_left, sub_self, abs_zero, Real.zero_rpow hη0.ne', sub_zero,
        abs_of_pos ht_pos, abs_of_nonneg (Real.rpow_nonneg ht_pos.le η)]
    have hrhs : |(x₀ + t) - x₀| ^ s = t ^ s := by
      rw [add_sub_cancel_left, abs_of_pos ht_pos]
    rwa [hlhs, hrhs] at hbd
  have h1 : t ^ (s - η) ≤ (2 * (L + 1))⁻¹ := by
    calc t ^ (s - η) ≤ ((2 * (L + 1)) ^ (-(s - η)⁻¹)) ^ (s - η) :=
          Real.rpow_le_rpow ht_pos.le ht_le_pow (sub_nonneg.mpr hηs.le)
    _ = (2 * (L + 1)) ^ (-(s - η)⁻¹ * (s - η)) := by
          rw [← Real.rpow_mul (by positivity)]
    _ = (2 * (L + 1)) ^ (-1 : ℝ) := by
          congr 1
          have hne : s - η ≠ 0 := (sub_pos.mpr hηs).ne'
          field_simp
    _ = (2 * (L + 1))⁻¹ := Real.rpow_neg_one _
  have h3 : 1 ≤ L * t ^ (s - η) := by
    have hη_pos : 0 < t ^ η := Real.rpow_pos_of_pos ht_pos η
    have hpow : t ^ s = t ^ η * t ^ (s - η) := by
      rw [← Real.rpow_add ht_pos]
      ring_nf
    rw [hpow, ← mul_assoc, mul_comm L (t ^ η), mul_assoc] at hbd'
    exact (le_mul_iff_one_le_right hη_pos).mp hbd'
  have h4 : L * t ^ (s - η) ≤ L * (2 * (L + 1))⁻¹ := mul_le_mul_of_nonneg_left h1 hL0
  have h5 : L * (2 * (L + 1))⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  linarith

end InverseApproximation

end NumericalAnalysis
