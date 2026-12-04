/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Farina's Liouville Theorem for Stable Lane--Emden Solutions and Linear Helmholtz Nonexistence

This file formalizes Farina's Joseph--Lundgren critical exponent
`PaperLib.PDE.farinaCriticalExponent`, the subcriticality predicate
`PaperLib.PDE.IsFarinaSubcritical`, the stability definition `PaperLib.PDE.IsStableLaneEmdenSol`
for positive classical entire solutions of the Lane--Emden equation `-Δ u = u ^ q` on
`EuclideanSpace ℝ (Fin m)`, and three nonexistence (Liouville) theorems under standard Lean axioms:

1. **One-dimensional nonexistence (`PaperLib.PDE.not_exists_pos_laneEmden_oneDim`)**: for every
   real exponent `q`, the equation `-Δ u = u ^ q` admits no positive `C²` entire solution on
   `EuclideanSpace ℝ (Fin 1)` (without any stability assumption).
2. **Linear Helmholtz nonexistence
   (`PaperLib.PDE.not_exists_pos_helmholtz_of_arbitrarily_large_balls`)**: on any open domain
   `Ω ⊆ EuclideanSpace ℝ (Fin n)` containing arbitrarily large open balls, there is no positive
   `C²` solution of `-Δ v = v` on `Ω`.
3. **Farina's Liouville theorem (`PaperLib.PDE.not_exists_isStableLaneEmdenSol`)**: for every
   dimension `m` and every exponent `q` satisfying `IsFarinaSubcritical (m + 1) q` (i.e., `1 ≤ q`
   with `q < farinaCriticalExponent (m + 1)` whenever `11 ≤ m`), there is no positive `C²` stable
   entire solution of `-Δ u = u ^ q` on `EuclideanSpace ℝ (Fin m)`.

## Main definitions

* `PaperLib.PDE.farinaCriticalExponent`: Farina's Joseph--Lundgren critical exponent `q_c(N)` for
  stable entire Lane--Emden solutions on `ℝ ^ (N - 1)`.
* `PaperLib.PDE.IsFarinaSubcritical`: the subcriticality range `1 ≤ q` with
  `q < farinaCriticalExponent N` when `12 ≤ N`.
* `PaperLib.PDE.IsStableLaneEmdenSol`: positive `C²` entire stable Lane--Emden solutions.

## Main results

* `PaperLib.PDE.farinaCriticalExponent_eq_one_add`: simplified algebraic form of `q_c(N)` for
  `12 ≤ N`.
* `PaperLib.PDE.isFarinaSubcritical_of_le_sobolev_subcritical`: Sobolev-subcritical exponents
  `1 ≤ q ≤ (N + 2) / (N - 2)` are Farina-subcritical.
* `PaperLib.PDE.exists_farina_gamma_of_isFarinaSubcritical`: existence of a Moser-test exponent
  `γ ≥ 1` with `((γ + 1) / 2) ^ 2 < q * γ` and `m < 2 * (q + γ) / (q - 1)`.
* `PaperLib.PDE.not_exists_pos_laneEmden_real` and `PaperLib.PDE.not_exists_pos_laneEmden_oneDim`:
  nonexistence of positive `C²` entire Lane--Emden solutions in dimension one.
* `PaperLib.PDE.not_exists_pos_helmholtz_of_arbitrarily_large_balls`: Quittner--Souplet
  nonexistence of positive solutions to `-Δ v = v` on domains with arbitrarily large balls.
* `PaperLib.PDE.not_exists_isStableLaneEmdenSol`: Farina's Liouville theorem for
  `IsFarinaSubcritical (m + 1) q`.

## Implementation notes

Following epigraph Liouville applications where an entire solution `u` on `ℝ ^ (N - 1)` arises as
the vertical limit of a solution on an epigraph in `ℝ ^ N`, `farinaCriticalExponent N` denotes
the Farina critical exponent `q_c(N)` for solutions on `ℝ ^ (N - 1)` (relevant for `12 ≤ N`, i.e.,
`11 ≤ m` with `m = N - 1`). Its `m`-dimensional form is `farinaCriticalExponent (m + 1)` (see
`farinaCriticalExponent_succ` and `isFarinaSubcritical_succ_iff`).

## References

* Alberto Farina, *On the classification of solutions of the Lane--Emden equation on unbounded
  domains of `ℝⁿ`*, J. Math. Pures Appl. **87** (2007), 537--561,
  DOI `10.1016/j.matpur.2007.03.001`, Theorem 1 and proof of Theorem 12.
* Pavol Quittner and Philippe Souplet, *Superlinear Parabolic Problems*, Birkhäuser, Basel,
  2007/2019, DOI `10.1007/978-3-030-18222-9`, Remark 8.11.
* Basilis Gidas, Wei-Ming Ni, and Louis Nirenberg, *Symmetry and related properties via the
  maximum principle*, Comm. Math. Phys. **68** (1979), 209--243, DOI `10.1007/bf01221125`.
* Haïm Brezis and Louis Nirenberg, *Positive solutions of nonlinear elliptic equations involving
  critical Sobolev exponents*, Comm. Pure Appl. Math. **36** (1983), 437--477,
  DOI `10.1002/cpa.3160360405`.
* David Gilbarg and Neil S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, Berlin, 2001, DOI `10.1007/978-3-642-61798-0`.
* Patrizia Pucci and James Serrin, *The Maximum Principle*, Birkhäuser, Basel, 2007,
  DOI `10.1007/978-3-7643-8145-5`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Gradient InnerProductSpace

/-! ### Farina's Joseph--Lundgren critical exponent -/

section CriticalExponent

/-- Farina's Joseph--Lundgren critical exponent for stable Lane--Emden solutions in epigraph
dimension `N` (corresponding to entire solutions on `ℝ ^ (N - 1)` when `N ≥ 12`). -/
@[expose] def farinaCriticalExponent (N : ℕ) : ℝ :=
  (((N : ℝ) - 3) ^ 2 - 4 * ((N : ℝ) - 1) + 8 * Real.sqrt ((N : ℝ) - 2)) /
    (((N : ℝ) - 3) * ((N : ℝ) - 11))

/-- Definitional unfolding of `farinaCriticalExponent`. -/
lemma farinaCriticalExponent_def (N : ℕ) :
    farinaCriticalExponent N =
      (((N : ℝ) - 3) ^ 2 - 4 * ((N : ℝ) - 1) + 8 * Real.sqrt ((N : ℝ) - 2)) /
        (((N : ℝ) - 3) * ((N : ℝ) - 11)) :=
  rfl

/-- Farina's critical exponent indexed directly by the ambient dimension `m` of `ℝ ^ m`
(matching `farinaCriticalExponent (m + 1)`). -/
lemma farinaCriticalExponent_succ (m : ℕ) :
    farinaCriticalExponent (m + 1) =
      (((m : ℝ) - 2) ^ 2 - 4 * (m : ℝ) + 8 * Real.sqrt ((m : ℝ) - 1)) /
        (((m : ℝ) - 2) * ((m : ℝ) - 10)) := by
  rw [farinaCriticalExponent_def]
  push_cast
  ring_nf

/-- An exponent `q` is **Farina-subcritical** in epigraph dimension `N` (ambient dimension `N - 1`)
if `1 ≤ q` and, whenever `12 ≤ N`, `q < farinaCriticalExponent N`. -/
@[expose] def IsFarinaSubcritical (N : ℕ) (q : ℝ) : Prop :=
  1 ≤ q ∧ (12 ≤ N → q < farinaCriticalExponent N)

/-- Definitional unfolding of `IsFarinaSubcritical`. -/
lemma isFarinaSubcritical_def (N : ℕ) (q : ℝ) :
    IsFarinaSubcritical N q = (1 ≤ q ∧ (12 ≤ N → q < farinaCriticalExponent N)) :=
  rfl

/-- Characterization of `IsFarinaSubcritical`. -/
lemma isFarinaSubcritical_iff (N : ℕ) (q : ℝ) :
    IsFarinaSubcritical N q ↔ 1 ≤ q ∧ (12 ≤ N → q < farinaCriticalExponent N) :=
  Iff.rfl

/-- Lower bound `1 ≤ q` from `IsFarinaSubcritical N q`. -/
lemma IsFarinaSubcritical.one_le {N : ℕ} {q : ℝ} (h : IsFarinaSubcritical N q) : 1 ≤ q :=
  h.1

/-- Strict critical-exponent bound from `IsFarinaSubcritical N q` when `12 ≤ N`. -/
lemma IsFarinaSubcritical.lt_farinaCriticalExponent {N : ℕ} {q : ℝ}
    (h : IsFarinaSubcritical N q) (hN : 12 ≤ N) : q < farinaCriticalExponent N :=
  h.2 hN

/-- Every exponent `1 ≤ q` is Farina-subcritical in epigraph dimension `N < 12`. -/
lemma isFarinaSubcritical_of_lt_twelve {N : ℕ} {q : ℝ} (hq : 1 ≤ q) (hN : N < 12) :
    IsFarinaSubcritical N q :=
  ⟨hq, fun h ↦ absurd h (by omega)⟩

/-- For epigraph dimension `N < 12`, Farina-subcriticality reduces to `1 ≤ q`. -/
lemma isFarinaSubcritical_iff_one_le_of_lt {N : ℕ} {q : ℝ} (hN : N < 12) :
    IsFarinaSubcritical N q ↔ 1 ≤ q :=
  ⟨fun h ↦ h.1, fun hq ↦ isFarinaSubcritical_of_lt_twelve hq hN⟩

/-- In epigraph dimension `0`, Farina-subcriticality simplifies to `1 ≤ q`. -/
@[simp]
lemma isFarinaSubcritical_zero_iff (q : ℝ) : IsFarinaSubcritical 0 q ↔ 1 ≤ q :=
  isFarinaSubcritical_iff_one_le_of_lt (by omega)

/-- Downward monotonicity of `IsFarinaSubcritical N` on `[1, ∞)`. -/
lemma IsFarinaSubcritical.mono {N : ℕ} {q₁ q₂ : ℝ} (hq₁ : 1 ≤ q₁) (hle : q₁ ≤ q₂)
    (h₂ : IsFarinaSubcritical N q₂) : IsFarinaSubcritical N q₁ :=
  ⟨hq₁, fun hN ↦ hle.trans_lt (h₂.lt_farinaCriticalExponent hN)⟩

/-- Characterization of `IsFarinaSubcritical (m + 1) q` in terms of ambient dimension `m`. -/
lemma isFarinaSubcritical_succ_iff (m : ℕ) (q : ℝ) :
    IsFarinaSubcritical (m + 1) q ↔ 1 ≤ q ∧ (11 ≤ m → q < farinaCriticalExponent (m + 1)) := by
  rw [isFarinaSubcritical_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, fun hm ↦ h2 (by omega)⟩

/-- Simplified algebraic form of `farinaCriticalExponent N` for `12 ≤ N`, cancelling the positive
factor `(√(N - 2) - 1) * (√(N - 2) + 3)` between numerator and denominator. -/
theorem farinaCriticalExponent_eq_one_add {N : ℕ} (hN : 12 ≤ N) :
    farinaCriticalExponent N =
      1 + 4 / ((Real.sqrt ((N : ℝ) - 2) + 1) * (Real.sqrt ((N : ℝ) - 2) - 3)) := by
  set t : ℝ := Real.sqrt ((N : ℝ) - 2)
  have hN12 : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ht_sq : t ^ 2 = (N : ℝ) - 2 := Real.sq_sqrt (by linarith)
  have ht_gt : 3 < t := Real.lt_sqrt_of_sq_lt (by linarith)
  have hN3 : (N : ℝ) - 3 = (t - 1) * (t + 1) := by linarith
  have hN1 : (N : ℝ) - 1 = t ^ 2 + 1 := by linarith
  have hN11 : (N : ℝ) - 11 = (t - 3) * (t + 3) := by linarith
  rw [farinaCriticalExponent_def, hN3, hN1, hN11]
  have h1 : t - 1 ≠ 0 := by linarith
  have h2 : t + 1 ≠ 0 := by linarith
  have h3 : t - 3 ≠ 0 := by linarith
  have h4 : t + 3 ≠ 0 := by linarith
  field_simp; ring

/-- Every exponent `q ≥ 1` at or below the Sobolev critical exponent `(N + 2) / (N - 2)` (for
`3 ≤ N`) is Farina-subcritical. -/
theorem isFarinaSubcritical_of_le_sobolev_subcritical {N : ℕ} {q : ℝ} (hq1 : 1 ≤ q)
    (hq : 3 ≤ N → q ≤ ((N : ℝ) + 2) / ((N : ℝ) - 2)) :
    IsFarinaSubcritical N q := by
  refine ⟨hq1, fun hN12 ↦ ?_⟩
  have hqle : q ≤ ((N : ℝ) + 2) / ((N : ℝ) - 2) := hq (by omega)
  set t : ℝ := Real.sqrt ((N : ℝ) - 2)
  have hN12' : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN12
  have ht_sq : t ^ 2 = (N : ℝ) - 2 := Real.sq_sqrt (by linarith)
  have ht_gt : 3 < t := Real.lt_sqrt_of_sq_lt (by linarith)
  have hsob : ((N : ℝ) + 2) / ((N : ℝ) - 2) = 1 + 4 / t ^ 2 := by
    rw [← ht_sq, show (N : ℝ) + 2 = t ^ 2 + 4 by linarith]; field_simp
  rw [farinaCriticalExponent_eq_one_add hN12]
  refine hqle.trans_lt ?_
  rw [hsob]
  have hden_pos : 0 < (t + 1) * (t - 3) := by nlinarith
  have hden_lt : (t + 1) * (t - 3) < t ^ 2 := by nlinarith
  have hdiv : 4 / t ^ 2 < 4 / ((t + 1) * (t - 3)) :=
    div_lt_div_of_pos_left (by norm_num) hden_pos hden_lt
  linarith

/-- Whenever `q > 1` and `IsFarinaSubcritical (m + 1) q`, there exists a Moser-test exponent
`γ ≥ 1` satisfying both the stability strict inequality `((γ + 1) / 2) ^ 2 < q * γ` and the
dimensional decay condition `m < 2 * (q + γ) / (q - 1)`. -/
theorem exists_farina_gamma_of_isFarinaSubcritical {m : ℕ} {q : ℝ} (hq : 1 < q)
    (hsub : IsFarinaSubcritical (m + 1) q) :
    ∃ γ : ℝ, 1 ≤ γ ∧ ((γ + 1) / 2) ^ 2 < q * γ ∧ (m : ℝ) < 2 * (q + γ) / (q - 1) := by
  have hq1 : 0 < q - 1 := by linarith
  set s : ℝ := Real.sqrt (q / (q - 1))
  have hs_sq : s ^ 2 = q / (q - 1) := Real.sq_sqrt (by positivity)
  have hs_gt : 1 < s := by
    have h1 : (1 : ℝ) ^ 2 < s ^ 2 := by rw [one_pow, hs_sq, one_lt_div hq1]; linarith
    nlinarith [Real.sqrt_nonneg (q / (q - 1))]
  set γ_plus : ℝ := 2 * q - 1 + 2 * Real.sqrt (q * (q - 1))
  have hsqrt_rel : Real.sqrt (q * (q - 1)) = (q - 1) * s := by
    have hmul : q * (q - 1) = (q - 1) ^ 2 * (q / (q - 1)) := by field_simp
    rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq hq1.le]
  have hγp_gt : 1 < γ_plus := by
    have : 0 ≤ Real.sqrt (q * (q - 1)) := Real.sqrt_nonneg _
    dsimp [γ_plus]; linarith
  have hM_eq : 2 * (q + γ_plus) / (q - 1) = (2 * s + 1) ^ 2 + 1 := by
    have hq_eq : q = s ^ 2 * (q - 1) := by rw [hs_sq]; field_simp
    dsimp [γ_plus]; rw [hsqrt_rel]
    have hnum : 2 * (q + (2 * q - 1 + 2 * ((q - 1) * s))) = ((2 * s + 1) ^ 2 + 1) * (q - 1) := by
      have : 3 * q - 1 = (2 * s ^ 2 + 1) * (q - 1) := by linarith
      linarith
    rw [hnum, mul_div_cancel_right₀ _ hq1.ne']
  have hm_lt : (m : ℝ) < 2 * (q + γ_plus) / (q - 1) := by
    rw [hM_eq]
    by_cases hm11 : m < 11
    · have hm10 : (m : ℝ) ≤ 10 := by exact_mod_cast Nat.le_of_lt_succ hm11
      nlinarith
    · have hm11' : 11 ≤ m := not_lt.mp hm11
      have hN12 : 12 ≤ m + 1 := by omega
      have hq_lt : q < farinaCriticalExponent (m + 1) := hsub.2 hN12
      rw [farinaCriticalExponent_eq_one_add hN12] at hq_lt
      have hm_cast : ((m + 1 : ℕ) : ℝ) - 2 = (m : ℝ) - 1 := by push_cast; ring
      rw [hm_cast] at hq_lt
      set t : ℝ := Real.sqrt ((m : ℝ) - 1)
      have hm11r : (11 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm11'
      have ht_sq : t ^ 2 = (m : ℝ) - 1 := Real.sq_sqrt (by linarith)
      have ht_gt : 3 < t := Real.lt_sqrt_of_sq_lt (by linarith)
      have hden_pos : 0 < (t + 1) * (t - 3) := by nlinarith
      have hprod : (q - 1) * ((t + 1) * (t - 3)) < 4 := (lt_div_iff₀ hden_pos).mp (by linarith)
      have hinv : (t + 1) * (t - 3) / 4 < 1 / (q - 1) := by
        rw [div_lt_div_iff₀ (by norm_num) hq1]; linarith
      have ht_s : ((t - 1) / 2) ^ 2 < s ^ 2 := by
        rw [hs_sq, show q / (q - 1) = 1 + 1 / (q - 1) by field_simp; ring]
        nlinarith
      have ht_lt_2s : t < 2 * s + 1 := by nlinarith
      nlinarith
  set lo : ℝ := max 1 ((m : ℝ) * (q - 1) / 2 - q)
  have hlo_lt : lo < γ_plus := max_lt hγp_gt (by
    have hmul : (m : ℝ) * (q - 1) < 2 * (q + γ_plus) := (lt_div_iff₀ hq1).mp hm_lt
    linarith)
  have h1_le : 1 ≤ lo := le_max_left _ _
  have hlo_ge : (m : ℝ) * (q - 1) / 2 - q ≤ lo := le_max_right _ _
  refine ⟨(lo + γ_plus) / 2, by linarith, ?_, by rw [lt_div_iff₀ hq1]; linarith⟩
  set γ_minus : ℝ := 2 * q - 1 - 2 * Real.sqrt (q * (q - 1))
  have hprod_roots : γ_minus * γ_plus = 1 := by
    dsimp [γ_minus, γ_plus]
    have hsq : Real.sqrt (q * (q - 1)) ^ 2 = q * (q - 1) := Real.sq_sqrt (by positivity)
    nlinarith
  have hγm_lt1 : γ_minus < 1 := by nlinarith
  have hquad : ((lo + γ_plus) / 2 - γ_minus) * ((lo + γ_plus) / 2 - γ_plus) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hsum_roots : γ_minus + γ_plus = 4 * q - 2 := by dsimp [γ_minus, γ_plus]; ring
  nlinarith [hquad, hsum_roots]

end CriticalExponent

/-! ### One-dimensional positive Lane--Emden nonexistence -/

section OneDim

/-- There is no positive `C²` entire solution of `-Δ u = u ^ q` on `ℝ` for any real exponent `q`. -/
theorem not_exists_pos_laneEmden_real (q : ℝ) :
    ¬ ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ (∀ x, 0 < u x) ∧ (∀ x, -Δ u x = (u x) ^ q) := by
  rintro ⟨u, hu_cd, hu_pos, hu_pde⟩
  have hu1 : ContDiff ℝ 1 u := hu_cd.of_le one_le_two
  have hderiv2_neg : ∀ x : ℝ, deriv (deriv u) x < 0 := fun x ↦ by
    have hΔ : Δ u x = deriv (deriv u) x := by
      rw [laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
    have hpos : 0 < (u x) ^ q := Real.rpow_pos_of_pos (hu_pos x) q
    linarith [hu_pde x]
  have hanti : StrictAnti (deriv u) := strictAnti_of_deriv_neg hderiv2_neg
  have hlt : deriv u 1 < deriv u 0 := hanti zero_lt_one
  by_cases hneg : deriv u 1 < 0
  · let x : ℝ := 1 + (u 1 + 1) / (-deriv u 1)
    have hx_gt : 1 < x :=
      lt_add_of_pos_right 1 (div_pos (by linarith [hu_pos 1]) (by linarith))
    obtain ⟨c, ⟨hc1, _⟩, hc_eq⟩ := exists_deriv_eq_slope u hx_gt hu1.continuous.continuousOn
      (fun t _ ↦ (hu1.differentiable one_ne_zero t).differentiableWithinAt)
    have hslope : deriv u c < deriv u 1 := hanti hc1
    have hux : u x - u 1 = deriv u c * (x - 1) := by rw [hc_eq, div_mul_cancel₀ _ (by linarith)]
    have hle : u x ≤ u 1 + deriv u 1 * (x - 1) := by nlinarith
    have heval : u 1 + deriv u 1 * (x - 1) = -1 := by
      have hne : deriv u 1 ≠ 0 := by linarith
      dsimp [x]; rw [add_sub_cancel_left, div_neg, mul_neg, mul_div_cancel₀ _ hne]; ring
    linarith [hu_pos x]
  · have hpos0 : 0 < deriv u 0 := by linarith
    let x : ℝ := -((u 0 + 1) / deriv u 0)
    have hx_lt : x < 0 := by
      have : 0 < (u 0 + 1) / deriv u 0 := div_pos (by linarith [hu_pos 0]) hpos0
      linarith
    obtain ⟨c, ⟨_, hc0⟩, hc_eq⟩ := exists_deriv_eq_slope u hx_lt hu1.continuous.continuousOn
      (fun t _ ↦ (hu1.differentiable one_ne_zero t).differentiableWithinAt)
    have hslope : deriv u 0 < deriv u c := hanti hc0
    have hux : u 0 - u x = deriv u c * (0 - x) := by rw [hc_eq, div_mul_cancel₀ _ (by linarith)]
    have hle : u x ≤ u 0 - deriv u 0 * (0 - x) := by nlinarith
    have heval : u 0 - deriv u 0 * (0 - x) = -1 := by
      dsimp [x]; rw [zero_sub, neg_neg, mul_div_cancel₀ _ hpos0.ne']; ring
    linarith [hu_pos x]

/-- There is no positive `C²` entire solution of `-Δ u = u ^ q` on `EuclideanSpace ℝ (Fin 1)` for
any real exponent `q`. -/
theorem not_exists_pos_laneEmden_oneDim (q : ℝ) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContDiff ℝ 2 u ∧ (∀ x, 0 < u x) ∧ (∀ x, -Δ u x = (u x) ^ q) := by
  rintro ⟨u, hu_cd, hu_pos, hu_pde⟩
  let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  refine not_exists_pos_laneEmden_real q ⟨u ∘ e, hu_cd.comp e.contDiff, fun t ↦ hu_pos (e t),
    fun t ↦ ?_⟩
  rw [TauCeti.laplacian_comp_linearIsometryEquiv_right e u]
  exact hu_pde (e t)

end OneDim

/-! ### Stability and Farina's Liouville theorem -/

section FarinaLiouville

/-- A function `u : EuclideanSpace ℝ (Fin m) → ℝ` is a **positive stable classical entire solution**
of the Lane--Emden equation `-Δ u = u ^ q` if `u` is `C²`, strictly positive everywhere, solves
`-Δ u = u ^ q` pointwise, and satisfies the linearized stability inequality
`q ∫ u ^ (q - 1) φ ^ 2 ≤ ∫ ‖∇ φ‖ ^ 2` for every compactly supported `C²` test function `φ`. -/
@[expose] def IsStableLaneEmdenSol {m : ℕ} (q : ℝ) (u : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ (∀ x, 0 < u x) ∧ (∀ x, -Δ u x = (u x) ^ q) ∧
    ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      q * ∫ x, (u x) ^ (q - 1) * (φ x) ^ 2 ≤ ∫ x, ‖gradient φ x‖ ^ 2

/-- Definitional unfolding of `IsStableLaneEmdenSol`. -/
lemma isStableLaneEmdenSol_def {m : ℕ} (q : ℝ) (u : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsStableLaneEmdenSol q u =
      (ContDiff ℝ 2 u ∧ (∀ x, 0 < u x) ∧ (∀ x, -Δ u x = (u x) ^ q) ∧
        ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
          q * ∫ x, (u x) ^ (q - 1) * (φ x) ^ 2 ≤ ∫ x, ‖gradient φ x‖ ^ 2) :=
  rfl

/-- Characterization of `IsStableLaneEmdenSol`. -/
lemma isStableLaneEmdenSol_iff {m : ℕ} (q : ℝ) (u : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsStableLaneEmdenSol q u ↔
      ContDiff ℝ 2 u ∧ (∀ x, 0 < u x) ∧ (∀ x, -Δ u x = (u x) ^ q) ∧
        ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
          q * ∫ x, (u x) ^ (q - 1) * (φ x) ^ 2 ≤ ∫ x, ‖gradient φ x‖ ^ 2 :=
  Iff.rfl

/-- `C²` regularity of a stable Lane--Emden solution. -/
@[fun_prop]
lemma IsStableLaneEmdenSol.contDiff {m : ℕ} {q : ℝ} {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (h : IsStableLaneEmdenSol q u) : ContDiff ℝ 2 u :=
  h.1

/-- Continuity of a stable Lane--Emden solution. -/
@[fun_prop]
lemma IsStableLaneEmdenSol.continuous {m : ℕ} {q : ℝ} {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (h : IsStableLaneEmdenSol q u) : Continuous u :=
  h.contDiff.continuous

/-- Pointwise strict positivity of a stable Lane--Emden solution. -/
lemma IsStableLaneEmdenSol.pos {m : ℕ} {q : ℝ} {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (h : IsStableLaneEmdenSol q u) (x : EuclideanSpace ℝ (Fin m)) : 0 < u x :=
  h.2.1 x

/-- Pointwise Lane--Emden PDE `-Δ u = u ^ q` for a stable Lane--Emden solution. -/
lemma IsStableLaneEmdenSol.pde {m : ℕ} {q : ℝ} {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (h : IsStableLaneEmdenSol q u) (x : EuclideanSpace ℝ (Fin m)) : -Δ u x = (u x) ^ q :=
  h.2.2.1 x

/-- Linearized stability inequality for a stable Lane--Emden solution against `C²_c` test
functions. -/
lemma IsStableLaneEmdenSol.stability {m : ℕ} {q : ℝ} {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (h : IsStableLaneEmdenSol q u) {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    q * ∫ x, (u x) ^ (q - 1) * (φ x) ^ 2 ≤ ∫ x, ‖gradient φ x‖ ^ 2 :=
  h.2.2.2 φ hφ hφc

private lemma contDiff_rpow_comp_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {n : ℕ} (hu : ContDiff ℝ n u) (hu_pos : ∀ x, 0 < u x) (p : ℝ) :
    ContDiff ℝ n (fun x ↦ (u x) ^ p) :=
  contDiff_iff_contDiffAt.mpr fun x ↦
    (Real.contDiffAt_rpow_const_of_ne (hu_pos x).ne').comp x hu.contDiffAt

private lemma gradient_rpow_comp_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x) (p : ℝ)
    (x : E) :
    ∇ (fun y ↦ (u y) ^ p) x = (p * (u x) ^ (p - 1)) • ∇ u x := by
  have hdu : HasFDerivAt u (fderiv ℝ u x) x := (hu.differentiable one_ne_zero x).hasFDerivAt
  have hfd : HasFDerivAt (fun y ↦ (u y) ^ p) ((p * (u x) ^ (p - 1)) • fderiv ℝ u x) x :=
    (Real.hasDerivAt_rpow_const (Or.inl (hu_pos x).ne')).comp_hasFDerivAt x hdu
  rw [gradient, hfd.fderiv, map_smul]; rfl

private lemma gradient_mul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y * g y) x = f x • ∇ g x + g x • ∇ f x := by
  have hfd : HasFDerivAt (fun y ↦ f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [gradient, hfd.fderiv, map_add, map_smul, map_smul]; rfl

private lemma gradient_pow_nat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (k : ℕ) :
    ∇ (fun y ↦ (f y) ^ k) x = ((k : ℝ) * (f x) ^ (k - 1)) • ∇ f x := by
  have h := (hf.hasFDerivAt.pow k).fderiv
  rw [gradient, h, map_smul, nsmul_eq_mul]; rfl

private lemma hasCompactSupport_pow {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : HasCompactSupport f) {k : ℕ} (hk : k ≠ 0) :
    HasCompactSupport (fun x ↦ (f x) ^ k) :=
  hf.comp_left (zero_pow hk)

private lemma integrable_norm_gradient_sq {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    Integrable (fun x ↦ ‖∇ f x‖ ^ 2) :=
  ((continuous_pow 2).comp
    (hf.continuous_gradient two_ne_zero).norm).integrable_of_hasCompactSupport
    (hfc.gradient.comp_left (g := fun v : EuclideanSpace ℝ (Fin m) ↦ ‖v‖ ^ 2) (by simp))

private lemma integrable_norm_gradient_rpow {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x ↦ ‖∇ f x‖ ^ r) :=
  ((hf.continuous_gradient two_ne_zero).norm.rpow_const fun _ ↦
    Or.inr hr.le).integrable_of_hasCompactSupport
    (hfc.gradient.comp_left (g := fun v : EuclideanSpace ℝ (Fin m) ↦ ‖v‖ ^ r)
      (by simp [Real.zero_rpow hr.ne']))

private lemma farina_quadratic_pointwise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : ℝ} (hA : 0 < A) (B : ℝ) (X Y : E) :
    -A * ‖X‖ ^ 2 + B * ⟪X, Y⟫_ℝ + ‖Y‖ ^ 2 ≤ (1 + B ^ 2 / (4 * A)) * ‖Y‖ ^ 2 := by
  have h0 : 0 ≤ ‖X - (B / (2 * A)) • Y‖ ^ 2 := sq_nonneg _
  have hexp : ‖X - (B / (2 * A)) • Y‖ ^ 2 =
      ‖X‖ ^ 2 - 2 * (B / (2 * A) * ⟪X, Y⟫_ℝ) + (B / (2 * A)) ^ 2 * ‖Y‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hid : -A * ‖X‖ ^ 2 + B * ⟪X, Y⟫_ℝ + ‖Y‖ ^ 2 =
      (1 + B ^ 2 / (4 * A)) * ‖Y‖ ^ 2 - A * ‖X - (B / (2 * A)) • Y‖ ^ 2 := by
    rw [hexp]; field_simp [hA.ne']; ring
  rw [hid]
  nlinarith [h0]

private lemma farina_caccioppoli_pointwise {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u η : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hu_pos : ∀ x, 0 < u x) (hη : ContDiff ℝ 2 η) {γ c A B : ℝ} (hA : 0 < A)
    (hA_eq : A = c * γ - (γ + 1) ^ 2 / 4) (hB_eq : B = γ + 1 - 2 * c) (x : E) :
    ‖∇ (fun y ↦ (u y) ^ ((γ + 1) / 2) * η y) x‖ ^ 2 -
        c * ⟪∇ u x, ∇ (fun y ↦ (u y) ^ γ * (η y) ^ 2) x⟫_ℝ ≤
      (1 + B ^ 2 / (4 * A)) * ((u x) ^ (γ + 1) * ‖∇ η x‖ ^ 2) := by
  have huα_cd : ContDiff ℝ 1 (fun y ↦ (u y) ^ ((γ + 1) / 2)) :=
    contDiff_rpow_comp_pos hu hu_pos ((γ + 1) / 2)
  have huγ_cd : ContDiff ℝ 1 (fun y ↦ (u y) ^ γ) := contDiff_rpow_comp_pos hu hu_pos γ
  let X : E := ((u x) ^ ((γ - 1) / 2) * η x) • ∇ u x
  let Y : E := ((u x) ^ ((γ + 1) / 2)) • ∇ η x
  have hgrad_φ : ∇ (fun y ↦ (u y) ^ ((γ + 1) / 2) * η y) x = ((γ + 1) / 2) • X + Y := by
    dsimp [X, Y]
    rw [gradient_mul_eq (huα_cd.differentiable one_ne_zero x)
      (hη.differentiable two_ne_zero x), gradient_rpow_comp_pos hu hu_pos ((γ + 1) / 2) x,
      add_comm]
    congr 1; rw [smul_smul, smul_smul]; congr 1
    rw [show (γ + 1) / 2 - 1 = (γ - 1) / 2 by ring]; ring
  have hgrad_g : ∇ (fun y ↦ (u y) ^ γ * (η y) ^ 2) x =
      (γ * (u x) ^ (γ - 1) * (η x) ^ 2) • ∇ u x + (2 * (u x) ^ γ * η x) • ∇ η x := by
    rw [gradient_mul_eq (huγ_cd.differentiable one_ne_zero x)
      ((hη.pow 2).differentiable two_ne_zero x), gradient_rpow_comp_pos hu hu_pos γ x,
      gradient_pow_nat (hη.differentiable two_ne_zero x) 2, add_comm]
    simp only [Nat.cast_ofNat, smul_smul]; congr 1 <;> congr 1 <;> ring
  have hXsq : ‖X‖ ^ 2 = (u x) ^ (γ - 1) * (η x) ^ 2 * ‖∇ u x‖ ^ 2 := by
    dsimp [X]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow,
      ← Real.rpow_natCast ((u x) ^ ((γ - 1) / 2)) 2, ← Real.rpow_mul (hu_pos x).le]
    rw [show (γ - 1) / 2 * (2 : ℕ) = γ - 1 by push_cast; ring]
  have hXY : ⟪X, Y⟫_ℝ = (u x) ^ γ * η x * ⟪∇ u x, ∇ η x⟫_ℝ := by
    dsimp [X, Y]
    rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]
    have hadd : (u x) ^ ((γ - 1) / 2) * (u x) ^ ((γ + 1) / 2) = (u x) ^ γ := by
      rw [← Real.rpow_add (hu_pos x)]; congr 1; ring
    calc (u x) ^ ((γ - 1) / 2) * η x * ((u x) ^ ((γ + 1) / 2) * ⟪∇ u x, ∇ η x⟫_ℝ)
        = ((u x) ^ ((γ - 1) / 2) * (u x) ^ ((γ + 1) / 2)) * η x * ⟪∇ u x, ∇ η x⟫_ℝ := by ring
      _ = (u x) ^ γ * η x * ⟪∇ u x, ∇ η x⟫_ℝ := by rw [hadd]
  have hYsq : ‖Y‖ ^ 2 = (u x) ^ (γ + 1) * ‖∇ η x‖ ^ 2 := by
    dsimp [Y]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← Real.rpow_natCast ((u x) ^ ((γ + 1) / 2)) 2, ← Real.rpow_mul (hu_pos x).le]
    rw [show (γ + 1) / 2 * (2 : ℕ) = γ + 1 by push_cast; ring]
  have hinner_ug : ⟪∇ u x, ∇ (fun y ↦ (u y) ^ γ * (η y) ^ 2) x⟫_ℝ = γ * ‖X‖ ^ 2 + 2 * ⟪X, Y⟫_ℝ := by
    rw [hgrad_g, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hXsq, hXY]; ring
  have hφ_sq : ‖∇ (fun y ↦ (u y) ^ ((γ + 1) / 2) * η y) x‖ ^ 2 =
      ((γ + 1) / 2) ^ 2 * ‖X‖ ^ 2 + (γ + 1) * ⟪X, Y⟫_ℝ + ‖Y‖ ^ 2 := by
    rw [hgrad_φ, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_left]
    simp only [conj_trivial]; ring
  have hdiff : ‖∇ (fun y ↦ (u y) ^ ((γ + 1) / 2) * η y) x‖ ^ 2 -
      c * ⟪∇ u x, ∇ (fun y ↦ (u y) ^ γ * (η y) ^ 2) x⟫_ℝ =
      -A * ‖X‖ ^ 2 + B * ⟪X, Y⟫_ℝ + ‖Y‖ ^ 2 := by
    rw [hφ_sq, hinner_ug, hA_eq, hB_eq]; ring
  rw [hdiff, ← hYsq]
  exact farina_quadratic_pointwise hA B X Y

private lemma farina_caccioppoli_ibp {m : ℕ} {q γ : ℝ}
    {u η : EuclideanSpace ℝ (Fin m) → ℝ} (hu_cd : ContDiff ℝ 2 u) (hu_pos : ∀ x, 0 < u x)
    (hu_pde : ∀ x, -Δ u x = (u x) ^ q) (hη_cd : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) :
    ∫ x, ⟪∇ u x, ∇ (fun y ↦ (u y) ^ γ * (η y) ^ 2) x⟫_ℝ =
      ∫ x, (u x) ^ (q + γ) * (η x) ^ 2 := by
  have hg_cd : ContDiff ℝ 1 (fun y ↦ (u y) ^ γ * (η y) ^ 2) :=
    ((contDiff_rpow_comp_pos hu_cd hu_pos γ).mul (hη_cd.pow 2)).of_le one_le_two
  have hgc : HasCompactSupport (fun y ↦ (u y) ^ γ * (η y) ^ 2) :=
    (hasCompactSupport_pow hηc two_ne_zero).mul_left
  rw [TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian hu_cd hg_cd hgc,
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hΔ : Δ u x = -(u x) ^ q := by linarith only [hu_pde x]
  calc -((u x) ^ γ * (η x) ^ 2 * Δ u x) = (u x) ^ γ * (u x) ^ q * (η x) ^ 2 := by rw [hΔ]; ring
    _ = (u x) ^ (q + γ) * (η x) ^ 2 := by rw [← Real.rpow_add (hu_pos x), add_comm γ q]

private lemma farina_integrable_ug {m : ℕ} {γ : ℝ}
    {u η : EuclideanSpace ℝ (Fin m) → ℝ} (hu_cd : ContDiff ℝ 2 u) (hu_pos : ∀ x, 0 < u x)
    (hη_cd : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) :
    Integrable (fun x ↦ ⟪∇ u x, ∇ (fun y ↦ (u y) ^ γ * (η y) ^ 2) x⟫_ℝ) := by
  have hg_cd : ContDiff ℝ 1 (fun y ↦ (u y) ^ γ * (η y) ^ 2) :=
    ((contDiff_rpow_comp_pos hu_cd hu_pos γ).mul (hη_cd.pow 2)).of_le one_le_two
  have hgc : HasCompactSupport (fun y ↦ (u y) ^ γ * (η y) ^ 2) :=
    (hasCompactSupport_pow hηc two_ne_zero).mul_left
  refine ((hu_cd.continuous_gradient two_ne_zero).inner
    (hg_cd.continuous_gradient one_ne_zero)).integrable_of_hasCompactSupport ?_
  refine hgc.mono' fun x hx ↦ Classical.byContradiction fun hnot ↦ ?_
  have h0 : ∇ (fun y ↦ (u y) ^ γ * (η y) ^ 2) x = 0 := TauCeti.gradient_of_notMem_tsupport hnot
  exact Function.mem_support.mp hx (by rw [h0, inner_zero_right])

private lemma farina_integrable_rhs {m : ℕ} {γ : ℝ}
    {u η : EuclideanSpace ℝ (Fin m) → ℝ} (hu_cd : ContDiff ℝ 2 u) (hu_pos : ∀ x, 0 < u x)
    (hη_cd : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) :
    Integrable (fun x ↦ (u x) ^ (γ + 1) * ‖∇ η x‖ ^ 2) := by
  have hcont : Continuous (fun x ↦ (u x) ^ (γ + 1) * ‖∇ η x‖ ^ 2) :=
    (contDiff_rpow_comp_pos hu_cd hu_pos (γ + 1)).continuous.mul
      ((hη_cd.continuous_gradient two_ne_zero).norm.pow 2)
  have hsupp : HasCompactSupport (fun x ↦ (u x) ^ (γ + 1) * ‖∇ η x‖ ^ 2) :=
    hηc.mono' fun x hx ↦ Classical.byContradiction fun hnot ↦ Function.mem_support.mp hx (by
      rw [TauCeti.gradient_of_notMem_tsupport hnot, norm_zero, zero_pow two_ne_zero, mul_zero])
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma farina_caccioppoli_aux {m : ℕ} {q γ c A B : ℝ}
    {u η : EuclideanSpace ℝ (Fin m) → ℝ} (hu_cd : ContDiff ℝ 2 u) (hu_pos : ∀ x, 0 < u x)
    (hu_pde : ∀ x, -Δ u x = (u x) ^ q)
    (hu_stab : ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ 2 φ → HasCompactSupport φ →
      q * ∫ x, (u x) ^ (q - 1) * (φ x) ^ 2 ≤ ∫ x, ‖∇ φ x‖ ^ 2)
    (hη_cd : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hqc_pos : 0 < q - c) (hA_pos : 0 < A)
    (hA_eq : A = c * γ - (γ + 1) ^ 2 / 4) (hB_eq : B = γ + 1 - 2 * c) :
    ∫ x, (u x) ^ (q + γ) * (η x) ^ 2 ≤
      ((1 + B ^ 2 / (4 * A)) / (q - c)) * ∫ x, (u x) ^ (γ + 1) * ‖∇ η x‖ ^ 2 := by
  have hφ_cd : ContDiff ℝ 2 (fun y ↦ (u y) ^ ((γ + 1) / 2) * η y) :=
    (contDiff_rpow_comp_pos hu_cd hu_pos ((γ + 1) / 2)).mul hη_cd
  have hφc : HasCompactSupport (fun y ↦ (u y) ^ ((γ + 1) / 2) * η y) := hηc.mul_left
  have hstab_ineq := hu_stab (fun y ↦ (u y) ^ ((γ + 1) / 2) * η y) hφ_cd hφc
  have hstab_lhs :
      ∫ x, (u x) ^ (q - 1) * ((u x) ^ ((γ + 1) / 2) * η x) ^ 2 =
        ∫ x, (u x) ^ (q + γ) * (η x) ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [mul_pow, ← Real.rpow_natCast ((u x) ^ ((γ + 1) / 2)) 2, ← Real.rpow_mul (hu_pos x).le]
    rw [show (γ + 1) / 2 * (2 : ℕ) = γ + 1 by push_cast; ring, ← mul_assoc,
      ← Real.rpow_add (hu_pos x)]
    congr 2; ring
  rw [hstab_lhs] at hstab_ineq
  have hibp := farina_caccioppoli_ibp (γ := γ) hu_cd hu_pos hu_pde hη_cd hηc
  have hpt := farina_caccioppoli_pointwise (hu_cd.of_le one_le_two) hu_pos hη_cd hA_pos hA_eq hB_eq
  have hint_φ := integrable_norm_gradient_sq hφ_cd hφc
  have hint_ug := farina_integrable_ug (γ := γ) hu_cd hu_pos hη_cd hηc
  have hint_rhs := farina_integrable_rhs (γ := γ) hu_cd hu_pos hη_cd hηc
  have hint_lhs : Integrable (fun x ↦ ‖∇ (fun y ↦ (u y) ^ ((γ + 1) / 2) * η y) x‖ ^ 2 -
      c * ⟪∇ u x, ∇ (fun y ↦ (u y) ^ γ * (η y) ^ 2) x⟫_ℝ) :=
    hint_φ.sub (hint_ug.const_mul c)
  have hint_rhs' : Integrable (fun x ↦ (1 + B ^ 2 / (4 * A)) * ((u x) ^ (γ + 1) * ‖∇ η x‖ ^ 2)) :=
    hint_rhs.const_mul (1 + B ^ 2 / (4 * A))
  have hint_le := integral_mono hint_lhs hint_rhs' hpt
  rw [integral_sub hint_φ (hint_ug.const_mul c), integral_const_mul, integral_const_mul,
    hibp] at hint_le
  have h1 := sub_le_sub_right hstab_ineq (c * ∫ x, (u x) ^ (q + γ) * (η x) ^ 2)
  rw [← sub_mul] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hqc_pos, mul_comm _ (q - c)]
  exact h1.trans hint_le

/-- **Pointwise Moser Caccioppoli estimate** for a positive stable `C²` entire solution of
`-Δ u = u ^ q`: whenever `γ ≥ 1` and `((γ + 1) / 2) ^ 2 < q * γ`, there exists `C₁ > 0` such that
`∫ u ^ (q + γ) * η ^ 2 ≤ C₁ * ∫ u ^ (γ + 1) * ‖∇ η‖ ^ 2` for every `η ∈ C²_c`. -/
private theorem farina_caccioppoli_estimate {m : ℕ} {q γ : ℝ}
    {u : EuclideanSpace ℝ (Fin m) → ℝ} (hsol : IsStableLaneEmdenSol q u)
    (hγ : 1 ≤ γ) (hstab : ((γ + 1) / 2) ^ 2 < q * γ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ η : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ 2 η → HasCompactSupport η →
      ∫ x, (u x) ^ (q + γ) * (η x) ^ 2 ≤ C₁ * ∫ x, (u x) ^ (γ + 1) * ‖∇ η x‖ ^ 2 := by
  obtain ⟨hu_cd, hu_pos, hu_pde, hu_stab⟩ := hsol
  have hγ_pos : 0 < γ := by linarith only [hγ]
  have hquad : 0 < 4 * γ * q - (γ + 1) ^ 2 := by nlinarith only [hstab]
  set c : ℝ := ((γ + 1) ^ 2 / (4 * γ) + q) / 2
  have hqc_pos : 0 < q - c := by
    have hlt : (γ + 1) ^ 2 / (4 * γ) < q := by
      rw [div_lt_iff₀ (by positivity)]; linarith only [hquad]
    dsimp [c]; linarith only [hlt]
  set A : ℝ := c * γ - (γ + 1) ^ 2 / 4
  have hA_pos : 0 < A := by
    have h1 : ((γ + 1) ^ 2 / (4 * γ) + q) / 2 * γ = (γ + 1) ^ 2 / 8 + q * γ / 2 := by
      field_simp [hγ_pos.ne']; ring
    dsimp [A, c]; linarith only [h1, hquad, hstab]
  set B : ℝ := γ + 1 - 2 * c
  have hC₁_pos : 0 < (1 + B ^ 2 / (4 * A)) / (q - c) :=
    div_pos (add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (sq_nonneg B) (mul_pos (by norm_num : (0 : ℝ) < 4) hA_pos).le)) hqc_pos
  exact ⟨(1 + B ^ 2 / (4 * A)) / (q - c), hC₁_pos, fun η hη_cd hηc ↦
    farina_caccioppoli_aux hu_cd hu_pos hu_pde hu_stab hη_cd hηc hqc_pos hA_pos rfl rfl⟩

private lemma farina_young_pointwise {C₁ q γ p p' δ K : ℝ} {k : ℕ}
    (hC₁ : 0 < C₁) (hp : 1 < p) (hp' : 0 < p') (hconj : p.HolderConjugate p')
    (hδ : δ = (1 / 2 : ℝ) ^ (1 / p)) (hK : K = C₁ * (k : ℝ) ^ 2 / δ)
    (hp_eq : p = (q + γ) / (γ + 1)) (hkp' : p' ≤ (k : ℝ)) (hγ : 0 < γ + 1)
    {u_val φ_val gn : ℝ} (hu : 0 < u_val) (hφ0 : 0 ≤ φ_val) (hφ1 : φ_val ≤ 1) (hgn : 0 ≤ gn) :
    C₁ * (u_val ^ (γ + 1) * ((k : ℝ) ^ 2 * φ_val ^ ((k - 1) * 2) * gn ^ 2)) ≤
      (1 / 2) * (u_val ^ (q + γ) * φ_val ^ (2 * k)) + (K ^ p' / p') * gn ^ (2 * p') := by
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h ↦ by
    rw [h, Nat.cast_zero] at hkp'; linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hδ_pos : 0 < δ := by rw [hδ]; positivity
  have hK_pos : 0 < K := by rw [hK]; positivity
  have hφ_pow_le : φ_val ^ ((k - 1) * 2) ≤ φ_val ^ ((2 * (k : ℝ)) / p) := by
    have hexp : (2 * (k : ℝ)) / p ≤ (((k - 1) * 2 : ℕ) : ℝ) := by
      have hinv : 1 / p = 1 - 1 / p' := by
        rw [one_div, one_div]; linarith [hconj.inv_add_inv_eq_one]
      have h1 : (2 * (k : ℝ)) / p = 2 * (k : ℝ) * (1 - 1 / p') := by
        rw [div_eq_mul_inv, ← one_div, hinv]
      have h2 : (((k - 1) * 2 : ℕ) : ℝ) = 2 * (k : ℝ) - 2 := by
        rw [Nat.cast_mul, Nat.cast_sub hk1]; push_cast; ring
      rw [h1, h2]
      have hdiv : 1 ≤ (k : ℝ) / p' := (one_le_div hp').mpr hkp'
      have : 2 * (k : ℝ) * (1 / p') = 2 * ((k : ℝ) / p') := by ring
      linarith
    rw [← Real.rpow_natCast φ_val ((k - 1) * 2)]
    exact Real.rpow_le_rpow_of_exponent_ge' hφ0 hφ1 (by positivity) hexp
  have hu_nn : 0 ≤ u_val ^ (γ + 1) := Real.rpow_nonneg hu.le _
  have hφr_nn : 0 ≤ φ_val ^ ((2 * (k : ℝ)) / p) := Real.rpow_nonneg hφ0 _
  have hstep1 : C₁ * (u_val ^ (γ + 1) * ((k : ℝ) ^ 2 * φ_val ^ ((k - 1) * 2) * gn ^ 2)) ≤
      (δ * (u_val ^ (γ + 1) * φ_val ^ ((2 * (k : ℝ)) / p))) * (K * gn ^ 2) := by
    have heq : (δ * (u_val ^ (γ + 1) * φ_val ^ ((2 * (k : ℝ)) / p))) * (K * gn ^ 2) =
        C₁ * (u_val ^ (γ + 1) * ((k : ℝ) ^ 2 * φ_val ^ ((2 * (k : ℝ)) / p) * gn ^ 2)) := by
      rw [hK]; field_simp [hδ_pos.ne']
    rw [heq]; gcongr
  have hyoung := Real.young_inequality_of_nonneg
    (a := δ * (u_val ^ (γ + 1) * φ_val ^ ((2 * (k : ℝ)) / p))) (b := K * gn ^ 2)
    (mul_nonneg hδ_pos.le (mul_nonneg hu_nn hφr_nn)) (mul_nonneg hK_pos.le (sq_nonneg _)) hconj
  have ha_pow : (δ * (u_val ^ (γ + 1) * φ_val ^ ((2 * (k : ℝ)) / p))) ^ p =
      (1 / 2) * (u_val ^ (q + γ) * φ_val ^ (2 * k)) := by
    rw [hδ, Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (mul_nonneg hu_nn hφr_nn),
      Real.mul_rpow hu_nn hφr_nn, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.rpow_mul hu.le, ← Real.rpow_mul hφ0]
    have h1 : 1 / p * p = 1 := by field_simp [hp_pos.ne']
    have h2 : (γ + 1) * p = q + γ := by rw [hp_eq]; field_simp [hγ.ne']
    have h3 : 2 * (k : ℝ) / p * p = ((2 * k : ℕ) : ℝ) := by push_cast; field_simp [hp_pos.ne']
    rw [h1, h2, h3, Real.rpow_one, Real.rpow_natCast]
  have hb_pow : (K * gn ^ 2) ^ p' = K ^ p' * gn ^ (2 * p') := by
    rw [Real.mul_rpow hK_pos.le (sq_nonneg _), ← Real.rpow_natCast gn 2, ← Real.rpow_mul hgn]
    simp [Nat.cast_ofNat]
  have hdiv_le : (1 / 2) * (u_val ^ (q + γ) * φ_val ^ (2 * k)) / p ≤
      (1 / 2) * (u_val ^ (q + γ) * φ_val ^ (2 * k)) :=
    div_le_self (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hu.le _)
      (pow_nonneg hφ0 _))) hp.le
  calc C₁ * (u_val ^ (γ + 1) * ((k : ℝ) ^ 2 * φ_val ^ ((k - 1) * 2) * gn ^ 2))
      ≤ (δ * (u_val ^ (γ + 1) * φ_val ^ ((2 * (k : ℝ)) / p))) * (K * gn ^ 2) := hstep1
    _ ≤ (δ * (u_val ^ (γ + 1) * φ_val ^ ((2 * (k : ℝ)) / p))) ^ p / p +
          (K * gn ^ 2) ^ p' / p' := hyoung
    _ = (1 / 2) * (u_val ^ (q + γ) * φ_val ^ (2 * k)) / p +
          (K ^ p' / p') * gn ^ (2 * p') := by rw [ha_pow, hb_pow]; ring
    _ ≤ (1 / 2) * (u_val ^ (q + γ) * φ_val ^ (2 * k)) + (K ^ p' / p') * gn ^ (2 * p') := by
        linarith

/-- **Power-absorbed Caccioppoli bound** via Young's inequality: for `q > 1`, `γ ≥ 1`, and
`((γ + 1) / 2) ^ 2 < q * γ`, there exist `k ≥ 2` and `C₂ > 0` such that
`∫ u ^ (q + γ) * φ ^ (2 * k) ≤ C₂ * ∫ ‖∇ φ‖ ^ (2 * ((q + γ) / (q - 1)))` for every
`φ ∈ C²_c` with `0 ≤ φ ≤ 1`. -/
private lemma farina_power_bound {m : ℕ} {q γ : ℝ} {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : IsStableLaneEmdenSol q u) (hq : 1 < q) (hγ1 : 1 ≤ γ)
    (hstab : ((γ + 1) / 2) ^ 2 < q * γ) :
    ∃ (k : ℕ) (C₂ : ℝ), 2 ≤ k ∧ 0 < C₂ ∧
      ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ,
        ContDiff ℝ 2 φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) →
        ∫ x, (u x) ^ (q + γ) * (φ x) ^ (2 * k) ≤
          C₂ * ∫ x, ‖∇ φ x‖ ^ (2 * ((q + γ) / (q - 1))) := by
  obtain ⟨C₁, hC₁, hcacc⟩ := farina_caccioppoli_estimate hu hγ1 hstab
  obtain ⟨hu_cd, hu_pos, -, -⟩ := hu
  have hq1 : 0 < q - 1 := by linarith
  have hγ_pos : 0 < γ + 1 := by linarith
  have hqγ_pos : 0 < q + γ := by linarith
  set p : ℝ := (q + γ) / (γ + 1)
  set p' : ℝ := (q + γ) / (q - 1)
  have hp_gt : 1 < p := by dsimp [p]; rw [one_lt_div hγ_pos]; linarith
  have hp'_gt : 1 < p' := by dsimp [p']; rw [one_lt_div hq1]; linarith
  have hp'_pos : 0 < p' := zero_lt_one.trans hp'_gt
  have hconj : p.HolderConjugate p' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt, ?_⟩
    dsimp [p, p']; field_simp [hqγ_pos.ne', hγ_pos.ne', hq1.ne']; ring
  set k : ℕ := max 2 ⌈p'⌉₊
  have hk2 : 2 ≤ k := le_max_left _ _
  have hkp' : p' ≤ (k : ℝ) := (Nat.le_ceil p').trans (Nat.cast_le.mpr (le_max_right _ _))
  set δ : ℝ := (1 / 2 : ℝ) ^ (1 / p)
  set K : ℝ := C₁ * (k : ℝ) ^ 2 / δ
  set C₂ : ℝ := 2 * (K ^ p' / p')
  refine ⟨k, C₂, hk2, by positivity, fun φ hφ_cd hφc hφ0 hφ1 ↦ ?_⟩
  have hη_cd : ContDiff ℝ 2 (fun x ↦ (φ x) ^ k) := hφ_cd.pow k
  have hηc : HasCompactSupport (fun x ↦ (φ x) ^ k) := hasCompactSupport_pow hφc (by omega)
  have hcacc_φ := hcacc (fun x ↦ (φ x) ^ k) hη_cd hηc
  have hlhs_eq : ∫ x, (u x) ^ (q + γ) * ((φ x) ^ k) ^ 2 =
      ∫ x, (u x) ^ (q + γ) * (φ x) ^ (2 * k) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      change (u x) ^ (q + γ) * ((φ x) ^ k) ^ 2 = (u x) ^ (q + γ) * (φ x) ^ (2 * k)
      rw [← pow_mul, mul_comm k 2])
  rw [hlhs_eq] at hcacc_φ
  have hpt : ∀ x, C₁ * ((u x) ^ (γ + 1) * ‖∇ (fun y ↦ (φ y) ^ k) x‖ ^ 2) ≤
      (1 / 2) * ((u x) ^ (q + γ) * (φ x) ^ (2 * k)) + (K ^ p' / p') * ‖∇ φ x‖ ^ (2 * p') :=
    fun x ↦ by
      rw [gradient_pow_nat (hφ_cd.differentiable two_ne_zero x) k, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, mul_pow, ← pow_mul]
      exact farina_young_pointwise hC₁ hp_gt hp'_pos hconj rfl rfl rfl hkp' hγ_pos
        (hu_pos x) (hφ0 x) (hφ1 x) (norm_nonneg _)
  have hint_lhs : Integrable (fun x ↦ (u x) ^ (q + γ) * (φ x) ^ (2 * k)) :=
    ((contDiff_rpow_comp_pos hu_cd hu_pos (q + γ)).continuous.mul
      (hφ_cd.continuous.pow (2 * k))).integrable_of_hasCompactSupport
      ((hasCompactSupport_pow hφc (by omega)).mul_left)
  have hint_mid : Integrable (fun x ↦ C₁ * ((u x) ^ (γ + 1) * ‖∇ (fun y ↦ (φ y) ^ k) x‖ ^ 2)) :=
    (((contDiff_rpow_comp_pos hu_cd hu_pos (γ + 1)).continuous.mul
      ((continuous_pow 2).comp (hη_cd.continuous_gradient two_ne_zero).norm))
      |>.integrable_of_hasCompactSupport
        ((hηc.gradient.comp_left (g := fun v : EuclideanSpace ℝ (Fin m) ↦ ‖v‖ ^ 2)
          (by simp)).mul_left)).const_mul C₁
  have hint_grad : Integrable (fun x ↦ ‖∇ φ x‖ ^ (2 * p')) :=
    integrable_norm_gradient_rpow hφ_cd hφc (by positivity)
  have hint_rhs : Integrable (fun x ↦ (1 / 2) * ((u x) ^ (q + γ) * (φ x) ^ (2 * k)) +
      (K ^ p' / p') * ‖∇ φ x‖ ^ (2 * p')) :=
    (hint_lhs.const_mul (1 / 2)).add (hint_grad.const_mul (K ^ p' / p'))
  have hint_step := integral_mono hint_mid hint_rhs hpt
  rw [integral_const_mul, integral_add (hint_lhs.const_mul _) (hint_grad.const_mul _),
    integral_const_mul, integral_const_mul] at hint_step
  dsimp [C₂]; linarith

end FarinaLiouville

/-! ### Linear Helmholtz nonexistence on domains with arbitrarily large balls -/

section HelmholtzLargeBall

private lemma laplacian_prod_cos {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, Real.cos (α * (y i - x₀ i))) x =
      -((n : ℝ) * α ^ 2) * ∏ i : Fin n, Real.cos (α * (x i - x₀ i)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i y ↦ Real.cos (α * (y i - x₀ i))
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∏ i : Fin n, f i y
  have hf_cd : ∀ i, ContDiff ℝ 2 (f i) := fun i ↦
    Real.contDiff_cos.comp (contDiff_const.mul
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.sub contDiff_const))
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_prod fun i _ ↦ hf_cd i
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hφ_cd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x)]
  have hcoord : ∀ j : Fin n,
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (b j)) x (b j) = -α ^ 2 * φ x := fun j ↦ by
    let c : ℝ := ∏ i ∈ Finset.univ.erase j, f i x
    have hslice : ∀ t : ℝ, φ (x + t • b j) = c * Real.cos (α * (x j + t - x₀ j)) := fun t ↦ by
      dsimp only [φ]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have herase : ∏ i ∈ Finset.univ.erase j, f i (x + t • b j) = c :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          dsimp only [f]; simp [b, EuclideanSpace.basisFun_apply, hij]
      rw [herase, mul_comm]; congr 1; dsimp only [f]; simp [b, EuclideanSpace.basisFun_apply]
    have h1 : ∀ y : EuclideanSpace ℝ (Fin n),
        fderiv ℝ φ y (b j) = deriv (fun t : ℝ ↦ φ (y + t • b j)) 0 := fun y ↦ by
      have hg : HasDerivAt (fun t : ℝ ↦ y + t • b j) (b j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b j)).const_add y
      have hfd := (hφ_cd.differentiable two_ne_zero y).hasFDerivAt
      have hcomp := (show HasFDerivAt φ (fderiv ℝ φ y) (y + (0 : ℝ) • b j) by
        simpa using hfd).comp_hasDerivAt (0 : ℝ) hg
      simpa [Function.comp_def] using hcomp.deriv.symm
    have hderiv1 : ∀ t : ℝ,
        fderiv ℝ φ (x + t • b j) (b j) = -c * α * Real.sin (α * (x j + t - x₀ j)) := fun t ↦ by
      rw [h1]
      have hshift : (fun s : ℝ ↦ φ ((x + t • b j) + s • b j)) =
          fun s : ℝ ↦ c * Real.cos (α * (x j + (t + s) - x₀ j)) :=
        funext fun s ↦ by rw [add_assoc, ← add_smul, hslice (t + s)]
      rw [hshift]
      have hlin : HasDerivAt (fun s : ℝ ↦ α * (x j + (t + s) - x₀ j)) α 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add t).const_add (x j)).sub_const (x₀ j)
          |>.const_mul α
      have hcos := ((Real.hasDerivAt_cos _).comp (0 : ℝ) hlin).const_mul c
      rw [show (fun s : ℝ ↦ c * Real.cos (α * (x j + (t + s) - x₀ j))) =
          fun s ↦ c * (Real.cos ∘ fun r ↦ α * (x j + (t + r) - x₀ j)) s from rfl,
        hcos.deriv, add_zero]; ring
    have h2 : fderiv ℝ (fun y ↦ fderiv ℝ φ y (b j)) x (b j) =
        deriv (fun t : ℝ ↦ fderiv ℝ φ (x + t • b j) (b j)) 0 := by
      have hcd1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ φ y (b j)) :=
        (hφ_cd.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
      have hg : HasDerivAt (fun t : ℝ ↦ x + t • b j) (b j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b j)).const_add x
      have hfd := (hcd1.differentiable one_ne_zero x).hasFDerivAt
      have hcomp := (show HasFDerivAt (fun y ↦ fderiv ℝ φ y (b j))
        (fderiv ℝ (fun y ↦ fderiv ℝ φ y (b j)) x) (x + (0 : ℝ) • b j) by
        simpa using hfd).comp_hasDerivAt (0 : ℝ) hg
      simpa [Function.comp_def] using hcomp.deriv.symm
    rw [h2, show (fun t : ℝ ↦ fderiv ℝ φ (x + t • b j) (b j)) =
      fun t ↦ -c * α * Real.sin (α * (x j + t - x₀ j)) from funext hderiv1]
    have hlin : HasDerivAt (fun t : ℝ ↦ α * (x j + t - x₀ j)) α 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x j)).sub_const (x₀ j) |>.const_mul α
    have hsin := ((Real.hasDerivAt_sin _).comp (0 : ℝ) hlin).const_mul (-c * α)
    rw [show (fun t : ℝ ↦ -c * α * Real.sin (α * (x j + t - x₀ j))) =
        fun t ↦ (-c * α) * (Real.sin ∘ fun s ↦ α * (x j + s - x₀ j)) t from rfl,
      hsin.deriv, add_zero, show φ x = c * Real.cos (α * (x j - x₀ j)) by simpa using hslice 0]
    ring
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Quittner--Souplet linear Helmholtz nonexistence**: on any open domain
`Ω ⊆ EuclideanSpace ℝ (Fin n)` containing arbitrarily large open balls, there is no positive `C²`
solution of `-Δ v = v` on `Ω`. -/
theorem not_exists_pos_helmholtz_of_arbitrarily_large_balls {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hΩ_balls : ∀ R : ℝ, 0 < R → ∃ x₀ : EuclideanSpace ℝ (Fin n), ball x₀ R ⊆ Ω) :
    ¬ ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 v Ω ∧ (∀ x ∈ Ω, 0 < v x) ∧ (∀ x ∈ Ω, -Δ v x = v x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rintro ⟨v, -, hv_pos, hv_pde⟩
    obtain ⟨x₀, hx₀⟩ := hΩ_balls 1 zero_lt_one
    have hx₀Ω : x₀ ∈ Ω := hx₀ (mem_ball_self zero_lt_one)
    have hΔ : Δ v x₀ = 0 := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis v (stdOrthonormalBasis ℝ _)]; simp
    linarith [hv_pos x₀ hx₀Ω, hv_pde x₀ hx₀Ω]
  · rintro ⟨v, hv_cd, hv_pos, hv_pde⟩
    have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    set L : ℝ := Real.pi * Real.sqrt (n : ℝ)
    have hL_pos : 0 < L := by positivity
    set R : ℝ := L * Real.sqrt (n : ℝ) + 1
    obtain ⟨x₀, hx₀_ball⟩ := hΩ_balls R (by positivity)
    let Q : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, |x i - x₀ i| ≤ L}
    let Q_open : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, |x i - x₀ i| < L}
    have hQ_ball : Q ⊆ ball x₀ R := fun x hx ↦ by
      rw [mem_ball, dist_eq_norm]
      have hsq : ‖x - x₀‖ ^ 2 ≤ (L * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin n, ‖(x - x₀) i‖ ^ 2
            = ∑ i : Fin n, |x i - x₀ i| ^ 2 := by simp [Real.norm_eq_abs]
          _ ≤ ∑ _i : Fin n, L ^ 2 := Finset.sum_le_sum fun i _ ↦ by gcongr; exact hx i
          _ = (n : ℝ) * L ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = (L * Real.sqrt (n : ℝ)) ^ 2 := by
              dsimp [L]; simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      have hnorm : ‖x - x₀‖ ≤ L * Real.sqrt (n : ℝ) := by
        have h1 : 0 ≤ ‖x - x₀‖ := norm_nonneg _
        have h2 : 0 ≤ L * Real.sqrt (n : ℝ) := by positivity
        nlinarith only [h1, h2, hsq]
      linarith
    have hQ_sub : Q ⊆ Ω := hQ_ball.trans hx₀_ball
    have hQ_cpt : IsCompact Q := by
      have hcl : IsClosed Q := by
        rw [show Q = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | |x i - x₀ i| ≤ L} by
          ext x; simp [Q]]
        exact isClosed_iInter fun i ↦ isClosed_le
          (((EuclideanSpace.proj i).continuous.sub continuous_const).abs) continuous_const
      exact (isCompact_closedBall x₀ R).of_isClosed_subset hcl
        (hQ_ball.trans ball_subset_closedBall)
    set α : ℝ := Real.pi / (2 * L)
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∏ i : Fin n, Real.cos (α * (x i - x₀ i))
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ x / v x
    have hφ_cd : ContDiff ℝ 2 φ := contDiff_prod fun i _ ↦
      Real.contDiff_cos.comp (contDiff_const.mul
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.sub contDiff_const))
    have hw_cont : ContinuousOn w Q :=
      hφ_cd.continuous.continuousOn.div (hv_cd.continuousOn.mono hQ_sub)
        fun x hx ↦ (hv_pos x (hQ_sub hx)).ne'
    have hx₀Q : x₀ ∈ Q := fun i ↦ by simp [hL_pos.le]
    obtain ⟨y, hyQ, hy_max⟩ := hQ_cpt.exists_isMaxOn ⟨x₀, hx₀Q⟩ hw_cont
    have hwy_pos : 0 < w y :=
      (div_pos (by simp [φ]) (hv_pos x₀ (hQ_sub hx₀Q))).trans_le (isMaxOn_iff.mp hy_max x₀ hx₀Q)
    have hφy_pos : 0 < φ y := by
      have : w y * v y = φ y := div_mul_cancel₀ _ (hv_pos y (hQ_sub hyQ)).ne'
      nlinarith [hv_pos y (hQ_sub hyQ)]
    have hy_open : y ∈ Q_open := fun i ↦ by
      rcases eq_or_lt_of_le (hyQ i) with heq | hlt
      · exfalso
        have hcos0 : Real.cos (α * (y i - x₀ i)) = 0 := by
          rcases eq_or_eq_neg_of_abs_eq heq with h | h
          · rw [h, show α * L = Real.pi / 2 by dsimp [α]; field_simp [hL_pos.ne']]
            exact Real.cos_pi_div_two
          · rw [h, show α * -L = -(Real.pi / 2) by dsimp [α]; field_simp [hL_pos.ne'],
              Real.cos_neg]
            exact Real.cos_pi_div_two
        have hprod0 : φ y = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (f := fun k : Fin n ↦ Real.cos (α * (y k - x₀ k)))
            hcos0
        linarith
      · exact hlt
    have hQ_open_open : IsOpen Q_open := by
      rw [show Q_open = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | |x i - x₀ i| < L} by
        ext x; simp [Q_open]]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt
        (((EuclideanSpace.proj i).continuous.sub continuous_const).abs) continuous_const
    have hloc : IsLocalMax w y :=
      Filter.eventually_of_mem (hQ_open_open.mem_nhds hy_open) fun z hz ↦
        isMaxOn_iff.mp hy_max z fun i ↦ (hz i).le
    have hv_at : ContDiffAt ℝ 2 v y := hv_cd.contDiffAt (hΩ_open.mem_nhds (hQ_sub hyQ))
    have hw_at : ContDiffAt ℝ 2 w y := hφ_cd.contDiffAt.div hv_at (hv_pos y (hQ_sub hyQ)).ne'
    have hgrad_w : ∇ w y = 0 := TauCeti.gradient_eq_zero_iff.mpr hloc.fderiv_eq_zero
    have hΔw : Δ w y ≤ 0 := TauCeti.laplacian_nonpos_of_isLocalMax hw_at hloc
    have hprod_eq : (fun z ↦ w z * v z) =ᶠ[𝓝 y] φ := by
      filter_upwards [hΩ_open.mem_nhds (hQ_sub hyQ)] with z hz
      exact div_mul_cancel₀ (φ z) (hv_pos z hz).ne'
    have hΔφ_mul : Δ φ y = w y * Δ v y + 2 * ⟪∇ w y, ∇ v y⟫_ℝ + v y * Δ w y := by
      rw [← (laplacian_congr_nhds hprod_eq).self_of_nhds]
      exact hw_at.laplacian_fun_mul hv_at
    have hΔφ_eig : Δ φ y = -((n : ℝ) * α ^ 2) * φ y := laplacian_prod_cos x₀ y
    have hmu : (n : ℝ) * α ^ 2 = 1 / 4 := by
      dsimp [α, L]
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
      have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      field_simp [Real.pi_ne_zero, hsn]; nlinarith
    have hΔvy : Δ v y = -v y := by linarith [hv_pde y (hQ_sub hyQ)]
    have hwy_vy : w y * v y = φ y := div_mul_cancel₀ _ (hv_pos y (hQ_sub hyQ)).ne'
    rw [hgrad_w, inner_zero_left, mul_zero, add_zero, hΔvy, hΔφ_eig, hmu] at hΔφ_mul
    nlinarith [hv_pos y (hQ_sub hyQ)]

end HelmholtzLargeBall

/-! ### Farina's Liouville theorem -/

section FarinaMain

private lemma farina_scaling_bound {m k : ℕ} {q γ C₂ M c₀ R : ℝ}
    {u : EuclideanSpace ℝ (Fin m) → ℝ} (hm : 0 < m) (hq_gt : 1 < q) (hγ1 : 1 ≤ γ)
    (hC₂ : 0 < C₂) (hu_cd : ContDiff ℝ 2 u) (hu_pos : ∀ x, 0 < u x)
    (bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin m))) (hbump_rIn : bump.rIn = 1)
    (hbump_rOut : bump.rOut = 2) (hM_nn : 0 ≤ M)
    (hM : ∀ x, ‖∇ (bump : EuclideanSpace ℝ (Fin m) → ℝ) x‖ ≤ M)
    (hmin_u : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, c₀ ≤ (u x) ^ (q + γ))
    (hbound : ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ 2 φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) →
      ∫ x, (u x) ^ (q + γ) * (φ x) ^ (2 * k) ≤
        C₂ * ∫ x, ‖∇ φ x‖ ^ (2 * ((q + γ) / (q - 1))))
    (hk : 1 ≤ k) (hR : 1 ≤ R) :
    c₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) ≤
      C₂ * M ^ (2 * ((q + γ) / (q - 1))) * (2 : ℝ) ^ m *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
        R ^ ((m : ℝ) - 2 * ((q + γ) / (q - 1))) := by
  set p' : ℝ := (q + γ) / (q - 1)
  have hR_pos : 0 < R := by linarith
  have hbump_cd : ContDiff ℝ 2 (bump : EuclideanSpace ℝ (Fin m) → ℝ) := bump.contDiff
  let φR : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ bump (R⁻¹ • x)
  have hφR_cd : ContDiff ℝ 2 φR :=
    hbump_cd.comp ((R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).contDiff)
  have hsupp_sub : Function.support φR ⊆ closedBall 0 (2 * R) := fun x hx ↦ by
    have hmem : R⁻¹ • x ∈ Function.support (bump : EuclideanSpace ℝ (Fin m) → ℝ) := hx
    rw [bump.support_eq, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hR_pos, hbump_rOut] at hmem
    rw [mem_closedBall, dist_zero_right]
    have hnorm_eq : ‖x‖ = R * (R⁻¹ * ‖x‖) := by field_simp [hR_pos.ne']
    have hnorm_le : R * (R⁻¹ * ‖x‖) ≤ R * 2 := mul_le_mul_of_nonneg_left hmem.le hR_pos.le
    linarith only [hnorm_eq, hnorm_le]
  have hφRc : HasCompactSupport φR :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) hsupp_sub
  have hφR_grad : ∀ x, ‖∇ φR x‖ ≤ R⁻¹ * M := fun x ↦ by
    have hfd : fderiv ℝ φR x =
        R⁻¹ • fderiv ℝ (bump : EuclideanSpace ℝ (Fin m) → ℝ) (R⁻¹ • x) := by
      have hsmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ R⁻¹ • y)
          (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) x :=
        (hasFDerivAt_id x).const_smul R⁻¹
      have hcomp := (hbump_cd.differentiable two_ne_zero (R⁻¹ • x) |>.hasFDerivAt.comp x
        hsmul).fderiv
      change fderiv ℝ φR x = _ at hcomp
      rw [hcomp]; ext v; simp
    rw [TauCeti.norm_gradient_eq_norm_fderiv, hfd, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hR_pos, ← TauCeti.norm_gradient_eq_norm_fderiv]
    exact mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.mpr hR_pos.le)
  have hlower : c₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) ≤
      ∫ x, (u x) ^ (q + γ) * (φR x) ^ (2 * k) := by
    have hint_lhs : Integrable (fun x ↦ (u x) ^ (q + γ) * (φR x) ^ (2 * k)) :=
      ((contDiff_rpow_comp_pos hu_cd hu_pos (q + γ)).continuous.mul
        (hφR_cd.continuous.pow (2 * k))).integrable_of_hasCompactSupport
        ((hasCompactSupport_pow hφRc (by omega)).mul_left)
    rw [show c₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) =
      ∫ _x in ball (0 : EuclideanSpace ℝ (Fin m)) 1, c₀ by
        rw [setIntegral_const, smul_eq_mul, mul_comm]]
    calc ∫ _x in ball (0 : EuclideanSpace ℝ (Fin m)) 1, c₀
        ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) 1,
            (u x) ^ (q + γ) * (φR x) ^ (2 * k) := by
          refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            hint_lhs.integrableOn measurableSet_ball fun x hx ↦ ?_
          have hx_cb : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := ball_subset_closedBall hx
          have hφ1 : φR x = 1 := bump.one_of_mem_closedBall (by
            rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos hR_pos, hbump_rIn]
            rw [mem_closedBall, dist_zero_right] at hx_cb
            calc R⁻¹ * ‖x‖ ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ hR) hx_cb
                  (norm_nonneg _) zero_le_one
              _ = 1 := mul_one 1)
          rw [hφ1, one_pow, mul_one]
          exact hmin_u x hx_cb
      _ ≤ ∫ x, (u x) ^ (q + γ) * (φR x) ^ (2 * k) :=
          setIntegral_le_integral hint_lhs (ae_of_all _ fun x ↦
            mul_nonneg (Real.rpow_nonneg (hu_pos x).le _) (pow_nonneg bump.nonneg _))
  have hupper := hbound φR hφR_cd hφRc (fun _ ↦ bump.nonneg) (fun _ ↦ bump.le_one)
  have hint_grad : Integrable (fun x ↦ ‖∇ φR x‖ ^ (2 * p')) :=
    integrable_norm_gradient_rpow hφR_cd hφRc (by positivity)
  have hgrad_le : ∫ x, ‖∇ φR x‖ ^ (2 * p') ≤
      (R⁻¹ * M) ^ (2 * p') * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) (2 * R)) := by
    have hball_eq : ∫ x, ‖∇ φR x‖ ^ (2 * p') =
        ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin m)) (2 * R), ‖∇ φR x‖ ^ (2 * p') := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      have h0 : ∇ φR x = 0 := TauCeti.gradient_of_notMem_tsupport fun hmem ↦
        hx (closure_minimal hsupp_sub isClosed_closedBall hmem)
      rw [h0, norm_zero, Real.zero_rpow (by positivity)]
    rw [hball_eq]
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
      ⟨⟨0, EuclideanSpace.single ⟨0, hm⟩ 1, fun h ↦ by
        have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z ⟨0, hm⟩) h
        simp at h0⟩⟩
    have hvol_eq : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m)) (2 * R)) =
        volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) (2 * R)) := by
      rw [Measure.real_def, Measure.real_def, Measure.addHaar_closedBall_eq_addHaar_ball]
    rw [show (R⁻¹ * M) ^ (2 * p') *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) (2 * R)) =
        ∫ _x in closedBall (0 : EuclideanSpace ℝ (Fin m)) (2 * R), (R⁻¹ * M) ^ (2 * p') by
          rw [setIntegral_const, smul_eq_mul, mul_comm, hvol_eq]]
    exact setIntegral_mono_on hint_grad.integrableOn
      (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall fun x _ ↦
      Real.rpow_le_rpow (norm_nonneg _) (hφR_grad x) (by positivity)
  have hvol_scale : volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) (2 * R)) =
      (2 * R) ^ m * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
    rw [Measure.real_def, Measure.real_def,
      Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin m))
        (by positivity : 0 < 2 * R),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
  have hcalc : C₂ * ((R⁻¹ * M) ^ (2 * p') *
      ((2 * R) ^ m * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1))) =
      C₂ * M ^ (2 * p') * (2 : ℝ) ^ m *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * R ^ ((m : ℝ) - 2 * p') := by
    rw [Real.mul_rpow (inv_nonneg.mpr hR_pos.le) hM_nn, Real.inv_rpow hR_pos.le,
      mul_pow, ← Real.rpow_natCast R m, Real.rpow_sub hR_pos]
    field_simp [(Real.rpow_pos_of_pos hR_pos _).ne']
  calc c₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1)
      ≤ ∫ x, (u x) ^ (q + γ) * (φR x) ^ (2 * k) := hlower
    _ ≤ C₂ * ∫ x, ‖∇ φR x‖ ^ (2 * p') := hupper
    _ ≤ C₂ * ((R⁻¹ * M) ^ (2 * p') *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) (2 * R))) :=
        mul_le_mul_of_nonneg_left hgrad_le hC₂.le
    _ = C₂ * M ^ (2 * p') * (2 : ℝ) ^ m *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * R ^ ((m : ℝ) - 2 * p') := by
        rw [hvol_scale, hcalc]

/-- **Farina's Liouville theorem**: for every dimension `m` and every exponent `q` satisfying
`IsFarinaSubcritical (m + 1) q`, there is no positive `C²` stable entire solution of
`-Δ u = u ^ q` on `EuclideanSpace ℝ (Fin m)`. -/
theorem not_exists_isStableLaneEmdenSol {m : ℕ} {q : ℝ}
    (hsub : IsFarinaSubcritical (m + 1) q) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin m) → ℝ, IsStableLaneEmdenSol q u := by
  -- Step 1: Handle degenerate dimension `m = 0` and linear case `q = 1`.
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rintro ⟨u, -, hu_pos, hu_pde, -⟩
    have hΔ : Δ u 0 = 0 := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (stdOrthonormalBasis ℝ _)]; simp
    have hpow : 0 < (u 0) ^ q := Real.rpow_pos_of_pos (hu_pos 0) q
    linarith [hu_pde 0]
  · rcases eq_or_lt_of_le hsub.1 with rfl | hq_gt
    · rintro ⟨u, hu_cd, hu_pos, hu_pde, -⟩
      exact not_exists_pos_helmholtz_of_arbitrarily_large_balls isOpen_univ
        (fun _ _ ↦ ⟨0, subset_univ _⟩)
        ⟨u, hu_cd.contDiffOn, fun x _ ↦ hu_pos x, fun x _ ↦ by simpa using hu_pde x⟩
    · -- Step 2: Choose Farina exponent `γ` and Caccioppoli--Moser power bound.
      rintro ⟨u, hu⟩
      obtain ⟨γ, hγ1, hstab, hm_lt⟩ := exists_farina_gamma_of_isFarinaSubcritical hq_gt hsub
      obtain ⟨k, C₂, hk2, hC₂, hbound⟩ := farina_power_bound hu hq_gt hγ1 hstab
      obtain ⟨hu_cd, hu_pos, -, -⟩ := hu
      set p' : ℝ := (q + γ) / (q - 1)
      let bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
      have hbump_cd : ContDiff ℝ 2 (bump : EuclideanSpace ℝ (Fin m) → ℝ) := bump.contDiff
      have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖∇ (bump : EuclideanSpace ℝ (Fin m) → ℝ) x‖ ≤ M := by
        have hcont : Continuous (fun x ↦ ‖∇ (bump : EuclideanSpace ℝ (Fin m) → ℝ) x‖) :=
          (hbump_cd.continuous_gradient two_ne_zero).norm
        have hcs : HasCompactSupport (fun x ↦ ‖∇ (bump : EuclideanSpace ℝ (Fin m) → ℝ) x‖) :=
          bump.hasCompactSupport.gradient.comp_left
            (g := fun v : EuclideanSpace ℝ (Fin m) ↦ ‖v‖) (by simp)
        obtain ⟨x₀, hx₀⟩ := hcont.exists_forall_ge_of_hasCompactSupport hcs
        exact ⟨‖∇ (bump : EuclideanSpace ℝ (Fin m) → ℝ) x₀‖, norm_nonneg _, hx₀⟩
      obtain ⟨M, hM_nn, hM⟩ := hM_ex
      have hmin_ex : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1,
          c₀ ≤ (u x) ^ (q + γ) := by
        obtain ⟨x₀, _, hmin⟩ :=
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).exists_isMinOn
            ⟨0, mem_closedBall_self zero_le_one⟩
            (contDiff_rpow_comp_pos hu_cd hu_pos (q + γ)).continuous.continuousOn
        exact ⟨(u x₀) ^ (q + γ), Real.rpow_pos_of_pos (hu_pos x₀) _,
          fun x hx ↦ isMinOn_iff.mp hmin x hx⟩
      obtain ⟨c₀, hc₀, hmin_u⟩ := hmin_ex
      have hvol1_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
        rw [Measure.real_def]
        exact ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
      -- Step 3: Derive uniform `R`-scaling contradiction as `R → ∞`.
      have hkey : ∀ R : ℝ, 1 ≤ R →
          c₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) ≤
            C₂ * M ^ (2 * p') * (2 : ℝ) ^ m *
              volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * R ^ ((m : ℝ) - 2 * p') :=
        fun R hR ↦ farina_scaling_bound hm hq_gt hγ1 hC₂ hu_cd hu_pos bump rfl rfl
          hM_nn hM hmin_u hbound (by omega) hR
      have htend : Tendsto (fun R : ℝ ↦
          C₂ * M ^ (2 * p') * (2 : ℝ) ^ m *
            volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * R ^ ((m : ℝ) - 2 * p'))
          atTop (𝓝 0) := by
        have h2p : 2 * p' = 2 * (q + γ) / (q - 1) := by dsimp [p']; ring
        have hneg : (m : ℝ) - 2 * p' < 0 := by linarith
        simpa using (tendsto_rpow_neg_atTop (neg_pos.mpr hneg)).const_mul
          (C₂ * M ^ (2 * p') * (2 : ℝ) ^ m *
            volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1))
      have hle0 : c₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) ≤ 0 :=
        ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hkey⟩)
      have hpos : 0 < c₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) :=
        mul_pos hc₀ hvol1_pos
      linarith

end FarinaMain

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive `[Nontrivial]` witness for `IsFarinaSubcritical`**: in supercritical dimension
`N = 12`, the exponent `q = 2` satisfies `IsFarinaSubcritical 12 2`. -/
private theorem isFarinaSubcritical_witness : IsFarinaSubcritical 12 2 := by
  refine ⟨by norm_num, fun _ ↦ ?_⟩
  rw [farinaCriticalExponent_eq_one_add (by norm_num)]
  set t : ℝ := Real.sqrt ((12 : ℕ) - 2)
  have ht_sq : t ^ 2 = 10 := by dsimp [t]; norm_num
  have ht_gt3 : 3 < t := by have : 0 ≤ t := Real.sqrt_nonneg _; nlinarith
  have hden_pos : 0 < (t + 1) * (t - 3) := by nlinarith
  have hlt : (t + 1) * (t - 3) < 4 := by nlinarith
  have hdiv : 1 < 4 / ((t + 1) * (t - 3)) := (one_lt_div hden_pos).mpr hlt
  linarith

/-- **Negative `[Nontrivial]` witness for `IsFarinaSubcritical`**: in dimension `N = 12`, the
exponent `q = 10` exceeds `farinaCriticalExponent 12` and hence is not Farina-subcritical. -/
private theorem not_isFarinaSubcritical_witness : ¬ IsFarinaSubcritical 12 10 := by
  intro ⟨_, h12⟩
  have hlt := h12 le_rfl
  rw [farinaCriticalExponent_eq_one_add (by norm_num)] at hlt
  set t : ℝ := Real.sqrt ((12 : ℕ) - 2)
  have ht_sq : t ^ 2 = 10 := by dsimp [t]; norm_num
  have ht_gt : (3.15 : ℝ) < t := by have : 0 ≤ t := Real.sqrt_nonneg _; nlinarith
  have hden_gt : (1 / 2 : ℝ) < (t + 1) * (t - 3) := by nlinarith
  have hdiv : 4 / ((t + 1) * (t - 3)) < 8 := by rw [div_lt_iff₀ (by linarith)]; linarith
  linarith

/-- **Sharpness and negative witness for `IsStableLaneEmdenSol`**: on `EuclideanSpace ℝ (Fin 3)`,
the Aubin--Talenti bubble `u(x) = (1 + ‖x‖ ^ 2 / 3) ^ (-1 / 2 : ℝ)` is a positive `C²` entire
solution of `-Δ u = u ^ 5` (`q = 5 = 2^* - 1`, which satisfies `IsFarinaSubcritical 4 5`), and
therefore cannot be stable (`¬ IsStableLaneEmdenSol 5 u`). -/
private theorem exists_pos_laneEmden_not_isStableLaneEmdenSol_witness :
    ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ 2 u ∧ (∀ x, 0 < u x) ∧ (∀ x, -Δ u x = (u x) ^ (5 : ℝ)) ∧
        IsFarinaSubcritical (3 + 1) 5 ∧ ¬ IsStableLaneEmdenSol 5 u := by
  let qfun : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 1 + ‖x‖ ^ 2 / 3
  let F : ℝ → ℝ := fun t ↦ t ^ (-(1 : ℝ) / 2)
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := F ∘ qfun
  have hq_pos : ∀ x : EuclideanSpace ℝ (Fin 3), 0 < qfun x := fun x ↦ by dsimp [qfun]; positivity
  have hsq_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) :=
    (contDiff_norm_sq ℝ).of_le le_top
  have hq_cd : ContDiff ℝ 2 qfun := contDiff_const.add (hsq_cd.div_const 3)
  have hu_cd : ContDiff ℝ 2 u := contDiff_rpow_comp_pos hq_cd hq_pos (-(1 : ℝ) / 2)
  have hu_pos : ∀ x, 0 < u x := fun x ↦ Real.rpow_pos_of_pos (hq_pos x) _
  have hu_pde : ∀ x : EuclideanSpace ℝ (Fin 3), -Δ u x = (u x) ^ (5 : ℝ) := fun x ↦ by
    have hF_at : ContDiffAt ℝ 2 F (qfun x) := Real.contDiffAt_rpow_const (Or.inl (hq_pos x).ne')
    rw [show u = F ∘ qfun from rfl, hF_at.laplacian_comp hq_cd.contDiffAt]
    have hF1 : HasDerivAt F (-(1 / 2 : ℝ) * (qfun x) ^ (-(3 : ℝ) / 2)) (qfun x) := by
      have h := Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl (hq_pos x).ne')
      rwa [show -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 by norm_num,
        show -(1 : ℝ) / 2 * qfun x ^ (-(3 : ℝ) / 2) = -(1 / 2 : ℝ) * qfun x ^ (-(3 : ℝ) / 2)
          by ring] at h
    have hF2 : HasDerivAt (deriv F) ((3 / 4 : ℝ) * (qfun x) ^ (-(5 : ℝ) / 2)) (qfun x) := by
      have hev : deriv F =ᶠ[𝓝 (qfun x)] fun t ↦ -(1 / 2 : ℝ) * t ^ (-(3 : ℝ) / 2) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (hq_pos x)) fun t ht ↦ by
          have h := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl ht.ne')).deriv
          dsimp [F]
          rw [h, show -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 by norm_num,
            show -(1 : ℝ) / 2 * t ^ (-(3 : ℝ) / 2) = -(1 / 2 : ℝ) * t ^ (-(3 : ℝ) / 2) by ring]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have h := (Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 2)
        (Or.inl (hq_pos x).ne')).const_mul (-(1 / 2 : ℝ))
      rwa [show -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 by norm_num,
        show -(1 / 2 : ℝ) * (-(3 : ℝ) / 2 * qfun x ^ (-(5 : ℝ) / 2)) =
          (3 / 4 : ℝ) * qfun x ^ (-(5 : ℝ) / 2) by ring] at h
    have hgrad_q : ∇ qfun x = (2 / 3 : ℝ) • x := by
      rw [show qfun = fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 / 3 : ℝ) / 2 * ‖y‖ ^ 2 + 1 by
          ext y; dsimp [qfun]; ring,
        TauCeti.gradient_mul_norm_sq_add (2 / 3 : ℝ) 1 x]
    have hnorm_q : ‖∇ qfun x‖ ^ 2 = (4 / 9 : ℝ) * ‖x‖ ^ 2 := by
      rw [hgrad_q, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; norm_num
    have hΔ_q : Δ qfun x = 2 := by
      have hq_eq : qfun = fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ) + (1 / 3 : ℝ) • ‖y‖ ^ 2 := by
        ext y; dsimp [qfun]; ring
      have hfd : fderiv ℝ qfun =
          fun y ↦ (1 / 3 : ℝ) • fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2) y := by
        ext y v
        have hd : HasFDerivAt qfun
            ((1 / 3 : ℝ) • fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2) y) y := by
          have h1 := (hsq_cd.differentiable two_ne_zero y).hasFDerivAt.const_smul (1 / 3 : ℝ)
          simpa [hq_eq] using h1.const_add (1 : ℝ)
        exact congrArg (fun L ↦ L v) hd.fderiv
      have hfd2 : fderiv ℝ (fderiv ℝ qfun) x =
          (1 / 3 : ℝ) • fderiv ℝ (fderiv ℝ fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2) x := by
        rw [hfd]
        have hdiff : DifferentiableAt ℝ (fderiv ℝ fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2) x :=
          (hsq_cd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
        exact (hdiff.hasFDerivAt.const_smul (1 / 3 : ℝ)).fderiv
      rw [TauCeti.laplacian_eq_traceL, hfd2, map_smul, ← TauCeti.laplacian_eq_traceL,
        TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
      norm_num
    have hrpow_rel : (qfun x) ^ (-(3 : ℝ) / 2) = qfun x * (qfun x) ^ (-(5 : ℝ) / 2) := by
      rw [← Real.rpow_one_add' (hq_pos x).le (by norm_num : (1 : ℝ) + -(5 : ℝ) / 2 ≠ 0)]; norm_num
    have hrpow5 : (u x) ^ (5 : ℝ) = (qfun x) ^ (-(5 : ℝ) / 2) := by
      dsimp [u, F]; rw [← Real.rpow_mul (hq_pos x).le]; norm_num
    rw [hF1.deriv, hF2.deriv, hnorm_q, hΔ_q, hrpow_rel, hrpow5]; dsimp [qfun]; ring
  have hsub : IsFarinaSubcritical (3 + 1) 5 := ⟨by norm_num, fun h ↦ by omega⟩
  exact ⟨u, hu_cd, hu_pos, hu_pde, hsub,
    fun hstab ↦ not_exists_isStableLaneEmdenSol hsub ⟨u, hstab⟩⟩

/-- **Sharpness witness for `not_exists_pos_helmholtz_of_arbitrarily_large_balls`**: on the
unbounded open strip `Ω = {x : EuclideanSpace ℝ (Fin 2) | |x 0| < Real.pi / 2}` (which contains
no ball of radius `Real.pi`), `v(x) = Real.cos (x 0)` is a positive `C²` solution of `-Δ v = v`. -/
private theorem exists_pos_helmholtz_strip_witness :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsOpen Ω ∧ Ω.Nonempty ∧ (¬ ∀ R : ℝ, 0 < R → ∃ x₀, ball x₀ R ⊆ Ω) ∧
        ContDiffOn ℝ 2 v Ω ∧ (∀ x ∈ Ω, 0 < v x) ∧ (∀ x ∈ Ω, -Δ v x = v x) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| < Real.pi / 2}
  let q : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let v : EuclideanSpace ℝ (Fin 2) → ℝ := Real.cos ∘ q
  have hΩ_open : IsOpen Ω := isOpen_lt (q.continuous.abs) continuous_const
  have hΩ_ne : Ω.Nonempty := ⟨0, by simp [Ω, Real.pi_pos]⟩
  have hno_balls : ¬ ∀ R : ℝ, 0 < R → ∃ x₀, ball x₀ R ⊆ Ω := by
    intro h
    obtain ⟨x₀, hx₀⟩ := h Real.pi Real.pi_pos
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let s : ℝ := if 0 ≤ x₀ 0 then Real.pi / 2 else -(Real.pi / 2)
    let y : EuclideanSpace ℝ (Fin 2) := x₀ + s • e₀
    have hy_ball : y ∈ ball x₀ Real.pi := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
      have hs : |s| = Real.pi / 2 := by
        dsimp [s]; split_ifs
        · exact abs_of_pos (half_pos Real.pi_pos)
        · rw [abs_neg, abs_of_pos (half_pos Real.pi_pos)]
      rw [he₀, mul_one, hs]; linarith [Real.pi_pos]
    have hyΩ : |y 0| < Real.pi / 2 := hx₀ hy_ball
    have hy0 : |y 0| = |x₀ 0| + Real.pi / 2 := by
      have hy_val : y 0 = x₀ 0 + s := by simp [y, e₀]
      rw [hy_val]; dsimp [s]
      split_ifs with h0
      · rw [abs_of_nonneg (add_nonneg h0 (half_pos Real.pi_pos).le), abs_of_nonneg h0]
      · have h0' : x₀ 0 < 0 := lt_of_not_ge h0
        rw [abs_of_neg (add_neg h0' (neg_lt_zero.mpr (half_pos Real.pi_pos))), abs_of_neg h0']; ring
    linarith [abs_nonneg (x₀ 0)]
  have hv_cd : ContDiff ℝ 2 v := Real.contDiff_cos.comp q.contDiff
  refine ⟨Ω, v, hΩ_open, hΩ_ne, hno_balls, hv_cd.contDiffOn,
    fun x hx ↦ Real.cos_pos_of_mem_Ioo (abs_lt.mp hx), fun x _ ↦ ?_⟩
  rw [show v = Real.cos ∘ q from rfl,
    Real.contDiff_cos.contDiffAt.laplacian_comp q.contDiff.contDiffAt]
  have hd1 : deriv Real.cos (q x) = -Real.sin (q x) := (Real.hasDerivAt_cos (q x)).deriv
  have hd2 : deriv (deriv Real.cos) (q x) = -Real.cos (q x) := by
    have heq : deriv Real.cos = fun t ↦ -Real.sin t := funext fun t ↦ (Real.hasDerivAt_cos t).deriv
    rw [heq]; exact (Real.hasDerivAt_sin (q x)).neg.deriv
  have hΔq : Δ (q : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL,
      show fderiv ℝ (fun y ↦ fderiv ℝ (q : EuclideanSpace ℝ (Fin 2) → ℝ) y) x = 0 from by
        simp [ContinuousLinearMap.fderiv]]
    simp
  have hgrad_q : ∇ (q : EuclideanSpace ℝ (Fin 2) → ℝ) x = EuclideanSpace.single 0 1 := by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_gradient_left, q.fderiv]; simp [q, EuclideanSpace.inner_single_left]
  have hnorm_q : ‖∇ (q : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ = 1 := by
    rw [hgrad_q]; simp [PiLp.norm_single]
  rw [hd1, hd2, hΔq, hnorm_q]; dsimp [v, q]; ring

end Witnesses

end PaperLib.PDE

end
