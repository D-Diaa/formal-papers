/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kato's `c`-Smoothed Siegel Units and `Γ₁(L)`-Level Invariance

This module constructs Kato's `c`-smoothed Siegel modular unit `${}_c g_{a/L, b/L}(\tau)$`
(K. Kato, *Astérisque* **295**, 2004, §1.2 and Prop. 1.3, see also D. Kubert and S. Lang,
*Modular Units*, 1981, Ch. 2) from any odd entire quasi-periodic Jacobi theta function
`θ₁ : ℂ → ℍ → ℂ` with lattice zero locus `ℤτ + ℤ`, and establishes:

1. Exact divisibility `12 ∣ c ^ 2 - 1` for smoothing integers `c` coprime to `6`.
2. Elliptic Liouville uniqueness identifying `θ₁(·, τ)` up to a nonzero `τ`-dependent constant with
   the canonical infinite `q`-product theta function, implying simplicity of the origin zero
   `deriv (fun w ↦ θ₁ w τ) 0 ≠ 0`.
3. Nonvanishing of `katoSiegelUnit` on `ℍ` whenever `¬ ((L : ℤ) ∣ a ∧ (L : ℤ) ∣ b)`.
4. Exact `(ℤL)²`-periodicity in `(a, b)`, right `SL(2, ℤ)`-equivariance via Liouville comparison of
   transformed elliptic multipliers against weight-`12` modularity of `CuspForm.discriminant`, and
   `Γ₁(L)`-invariance of `${}_c g_{0, 1/L}$`.
5. Exact `UpperHalfPlane.atImInfty` cusp limit of
   `${}_c g_{0, 1/L}(\tau) \exp(-2\pi i ((c^2 - 1)/12)\tau)$` to
   `((2 * sin(π / L)) ^ (c ^ 2)) / (2 * sin(π c / L))`.
-/

public section

noncomputable section

open Complex Filter Function Metric Set
open Matrix.SpecialLinearGroup
open _root_.UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Real Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SiegelUnitInvariance

/-! ### 1. Smoothing-Integer Divisibility and Lattice Linear Independence -/

/-- For any natural number `c` coprime to `6`, `12` divides `c ^ 2 - 1`. -/
theorem twelve_dvd_sq_sub_one {c : ℕ} (hcop : Nat.Coprime c 6) : 12 ∣ c ^ 2 - 1 := by
  have hc2 : Nat.Coprime c 2 := hcop.coprime_dvd_right (by norm_num : 2 ∣ 6)
  have hc3 : Nat.Coprime c 3 := hcop.coprime_dvd_right (by norm_num : 3 ∣ 6)
  have hmod2 : c % 2 = 1 := by
    by_contra hne
    have h0 : c % 2 = 0 := by omega
    have hdvd : 2 ∣ Nat.gcd c 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 2)
    rw [hc2.gcd_eq_one] at hdvd
    omega
  have hmod3 : c % 3 = 1 ∨ c % 3 = 2 := by
    by_contra hne
    have h0 : c % 3 = 0 := by omega
    have hdvd : 3 ∣ Nat.gcd c 3 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 3)
    rw [hc3.gcd_eq_one] at hdvd
    omega
  have hdvd4 : 4 ∣ c ^ 2 - 1 := by
    set k : ℕ := c / 2
    have hc_eq : c = 2 * k + 1 := by omega
    have hsq : c ^ 2 = 4 * (k * (k + 1)) + 1 := by
      rw [hc_eq]
      ring
    exact ⟨k * (k + 1), by rw [hsq, Nat.add_sub_cancel]⟩
  have hdvd3 : 3 ∣ c ^ 2 - 1 := by
    set q : ℕ := c / 3
    rcases hmod3 with h1 | h2
    · have hc_eq : c = 3 * q + 1 := by omega
      have hsq : c ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by
        rw [hc_eq]
        ring
      exact ⟨3 * q ^ 2 + 2 * q, by rw [hsq, Nat.add_sub_cancel]⟩
    · have hc_eq : c = 3 * q + 2 := by omega
      have hsq : c ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by
        rw [hc_eq]
        ring
      exact ⟨3 * q ^ 2 + 4 * q + 1, by rw [hsq, Nat.add_sub_cancel]⟩
  exact (by norm_num : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd hdvd4 hdvd3

private theorem int_dvd_of_coprime_dvd_mul {L c : ℕ} {x : ℤ}
    (hcop : Nat.Coprime c L) (hdvd : (L : ℤ) ∣ (c : ℤ) * x) :
    (L : ℤ) ∣ x := by
  have hbez : (1 : ℤ) = (c : ℤ) * Nat.gcdA c L + (L : ℤ) * Nat.gcdB c L := by
    have hg := Nat.gcd_eq_gcd_ab c L
    rw [hcop.gcd_eq_one, Nat.cast_one] at hg
    exact hg
  rcases hdvd with ⟨q, hq⟩
  refine ⟨q * Nat.gcdA c L + Nat.gcdB c L * x, ?_⟩
  calc
    x = ((c : ℤ) * Nat.gcdA c L + (L : ℤ) * Nat.gcdB c L) * x := by rw [← hbez, one_mul]
    _ = ((c : ℤ) * x) * Nat.gcdA c L + (L : ℤ) * (Nat.gcdB c L * x) := by ring
    _ = (L : ℤ) * (q * Nat.gcdA c L + Nat.gcdB c L * x) := by
          rw [hq]
          ring

private theorem one_le_of_coprime_six_mul {c L : ℕ} (hL : 2 ≤ L) (hc : Nat.Coprime c (6 * L)) :
    1 ≤ c := by
  by_contra hlt
  have hc0 : c = 0 := by omega
  rw [hc0, Nat.coprime_zero_left] at hc
  omega

private theorem odd_of_coprime_six {c : ℕ} (hc : Nat.Coprime c 6) : ∃ k : ℕ, c = 2 * k + 1 := by
  have hc2 : Nat.Coprime c 2 := hc.coprime_dvd_right (by norm_num : 2 ∣ 6)
  have hmod2 : c % 2 = 1 := by
    by_contra hne
    have h0 : c % 2 = 0 := by omega
    have hdvd : 2 ∣ Nat.gcd c 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 2)
    rw [hc2.gcd_eq_one] at hdvd
    omega
  exact ⟨c / 2, by omega⟩

private theorem neg_one_zpow_two_mul_add (x y : ℤ) :
    (-1 : ℂ) ^ (x + 2 * y) = (-1 : ℂ) ^ x := by
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
  norm_num

private theorem neg_one_zpow_pow_sq_of_odd {c : ℕ} (hc : ∃ k : ℕ, c = 2 * k + 1) (n : ℤ) :
    ((-1 : ℂ) ^ n) ^ (c ^ 2) = (-1 : ℂ) ^ n := by
  rcases hc with ⟨k, rfl⟩
  have hsq : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
  have heven : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
    rw [sq, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul]
    norm_num
  rw [hsq, pow_add, pow_one, pow_mul, heven, one_pow, one_mul]

private theorem neg_one_zpow_mul_odd {c : ℕ} (hc : ∃ k : ℕ, c = 2 * k + 1) (u v : ℤ) :
    (-1 : ℂ) ^ ((c : ℤ) * u + (c : ℤ) * v) = (-1 : ℂ) ^ (u + v) := by
  rcases hc with ⟨k, rfl⟩
  have hexp : ((2 * k + 1 : ℕ) : ℤ) * u + ((2 * k + 1 : ℕ) : ℤ) * v =
      (u + v) + 2 * ((k : ℤ) * (u + v)) := by
    push_cast
    ring
  rw [hexp, neg_one_zpow_two_mul_add]

private theorem sl2_sign_neg_prod {x y : ℤ} (hnot : ¬ (2 ∣ x ∧ 2 ∣ y)) :
    (-1 : ℂ) ^ (x + y) * Complex.exp (-Real.pi * Complex.I * ((-(x * y) : ℤ) : ℂ)) = -1 := by
  have hexp_int : Complex.exp (-Real.pi * Complex.I * ((-(x * y) : ℤ) : ℂ)) =
      (-1 : ℂ) ^ (-(x * y)) := by
    have h1 : -Real.pi * Complex.I * ((-(x * y) : ℤ) : ℂ) =
        ((-(x * y) : ℤ) : ℂ) * (-(Real.pi * Complex.I)) := by ring
    rw [h1, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hexp_int, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  have hprod_even : ∃ t : ℤ, (1 - x) * (1 - y) = 2 * t := by
    by_cases hx : 2 ∣ x
    · have hy : ¬ (2 ∣ y) := fun hy ↦ hnot ⟨hx, hy⟩
      have hy1 : 2 ∣ 1 - y := by omega
      rcases hy1 with ⟨t, ht⟩
      refine ⟨(1 - x) * t, ?_⟩
      rw [ht]
      ring
    · have hx1 : 2 ∣ 1 - x := by omega
      rcases hx1 with ⟨t, ht⟩
      refine ⟨t * (1 - y), ?_⟩
      rw [ht]
      ring
  rcases hprod_even with ⟨t, ht⟩
  have hexp : x + y + -(x * y) = 1 + 2 * (-t) := by linarith
  rw [hexp, neg_one_zpow_two_mul_add, zpow_one]

private theorem real_lattice_eq_zero_iff (τ : ℍ) (r s : ℝ) :
    (r : ℂ) * (τ : ℂ) + (s : ℂ) = 0 ↔ r = 0 ∧ s = 0 := by
  constructor
  · intro h
    have him := congr_arg Complex.im h
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im, coe_im] at him
    have hr : r = 0 := (mul_eq_zero.mp him).resolve_right τ.im_pos.ne'
    subst hr
    simp only [ofReal_zero, zero_mul, zero_add, ofReal_eq_zero] at h
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, rfl⟩
    simp

private theorem int_lattice_div_eq_iff {L : ℕ} (hL : 2 ≤ L) (τ : ℍ) (a b u v : ℤ) :
    (((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (L : ℂ) = (u : ℂ) * (τ : ℂ) + (v : ℂ)) ↔
      a = (L : ℤ) * u ∧ b = (L : ℤ) * v := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_iff hL0]
  constructor
  · intro h
    have hdiff : (((a - (L : ℤ) * u : ℤ) : ℝ) : ℂ) * (τ : ℂ) +
        (((b - (L : ℤ) * v : ℤ) : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination h
    obtain ⟨ha, hb⟩ := (real_lattice_eq_zero_iff τ _ _).mp hdiff
    have ha' : a - (L : ℤ) * u = 0 := Int.cast_eq_zero.mp ha
    have hb' : b - (L : ℤ) * v = 0 := Int.cast_eq_zero.mp hb
    exact ⟨by omega, by omega⟩
  · rintro ⟨rfl, rfl⟩
    push_cast
    ring

/-! ### 2. Canonical `q`-Product and Reference Odd Theta Function -/

private def qOf (τ : ℍ) : ℂ :=
  Periodic.qParam 1 (τ : ℂ)

private theorem norm_qOf_lt_one (τ : ℍ) : ‖qOf τ‖ < 1 := by
  simpa [qOf] using UpperHalfPlane.norm_qParam_lt_one 1 τ

private theorem qOf_ne_zero (τ : ℍ) : qOf τ ≠ 0 := by
  simpa [qOf] using Periodic.qParam_ne_zero (τ : ℂ)

private theorem qOf_eq_exp (τ : ℍ) :
    qOf τ = Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) := by
  simp [qOf, Periodic.qParam]

private def qProd (q u : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - q ^ (n + 1) * u)

private theorem summable_norm_pow_mul {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) :
    Summable (fun n : ℕ ↦ ‖-(q ^ (n + 1) * u)‖) := by
  have hgeom : Summable (fun n : ℕ ↦ ‖q‖ ^ (n + 1) * ‖u‖) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)).mul_right ‖u‖
  refine hgeom.congr (fun n ↦ ?_)
  rw [norm_neg, norm_mul, norm_pow]

private theorem multipliable_qProd {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) :
    Multipliable (fun n : ℕ ↦ 1 - q ^ (n + 1) * u) := by
  have hm := multipliable_one_add_of_summable (summable_norm_pow_mul hq u)
  simpa [sub_eq_add_neg] using hm

private theorem qProd_shift {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) :
    (1 - q * u) * qProd q (q * u) = qProd q u := by
  have hm : Multipliable (fun n : ℕ ↦ 1 - q ^ (n + 1 + 1) * u) := by
    refine (multipliable_qProd hq (q * u)).congr (fun n ↦ ?_)
    ring
  have h0 := tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (n + 1) * u) hm
  rw [qProd, qProd, h0]
  simp only [zero_add, pow_one]
  congr 1
  refine tprod_congr (fun n ↦ ?_)
  ring

private theorem qProd_eq_zero_iff {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) :
    qProd q u = 0 ↔ ∃ n : ℕ, q ^ (n + 1) * u = 1 := by
  constructor
  · intro hz
    by_contra hall
    rw [not_exists] at hall
    have hne : ∏' n : ℕ, (1 + -(q ^ (n + 1) * u)) ≠ 0 := by
      refine tprod_one_add_ne_zero_of_summable ?_ (summable_norm_pow_mul hq u)
      intro n
      rw [← sub_eq_add_neg, sub_ne_zero]
      exact fun h ↦ hall n h.symm
    apply hne
    simpa [qProd, sub_eq_add_neg] using hz
  · rintro ⟨n, hn⟩
    induction n generalizing u with
    | zero =>
      rw [← qProd_shift hq u]
      rw [zero_add, pow_one] at hn
      rw [hn, sub_self, zero_mul]
    | succ n ih =>
      rw [← qProd_shift hq u]
      have hn' : q ^ (n + 1) * (q * u) = 1 := by
        calc
          q ^ (n + 1) * (q * u) = q ^ (n + 2) * u := by ring
          _ = 1 := hn
      rw [ih (q * u) hn', mul_zero]

private theorem differentiable_qProd {q : ℂ} (hq : ‖q‖ < 1) :
    Differentiable ℂ (qProd q) := by
  have hloc : MultipliableLocallyUniformlyOn (fun n u ↦ 1 - q ^ (n + 1) * u) univ := by
    refine ⟨fun u ↦ ∏' n : ℕ, (1 - q ^ (n + 1) * u), ?_⟩
    simp_rw [sub_eq_add_neg]
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ (fun K _ hcK ↦ ?_)
    rcases K.eq_empty_or_nonempty with hN | hne
    · rw [hN, hasProdUniformlyOn_iff_tendstoUniformlyOn]
      exact tendstoUniformlyOn_empty
    · obtain ⟨u₀, _, _, hB⟩ := hcK.exists_sSup_image_eq_and_ge hne continuous_norm.continuousOn
      have hsum : Summable (fun n : ℕ ↦ ‖q‖ ^ (n + 1) * ‖u₀‖) :=
        ((summable_nat_add_iff 1).mpr
          (summable_geometric_of_lt_one (norm_nonneg _) hq)).mul_right ‖u₀‖
      refine hsum.hasProdUniformlyOn_nat_one_add hcK (.of_forall fun n u hu ↦ ?_)
        (fun _ ↦ by fun_prop)
      rw [norm_neg, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (hB u hu) (pow_nonneg (norm_nonneg q) (n + 1))
  rw [← differentiableOn_univ]
  exact hloc.hasProdLocallyUniformlyOn.differentiableOn
    (.of_forall fun _ ↦ by
      simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun _ _ ↦ by fun_prop))
    isOpen_univ

private theorem tendsto_qProd_atImInfty (u : ℂ) :
    Tendsto (fun τ : ℍ ↦ qProd (qOf τ) u) UpperHalfPlane.atImInfty (𝓝 1) := by
  have hzero : Tendsto (fun q : ℂ ↦ qProd q u) (𝓝 0) (𝓝 1) := by
    have hdom : Tendsto (fun q : ℂ ↦ ∏' k : ℕ, (1 + -(q ^ (k + 1) * u))) (𝓝 0)
        (𝓝 (∏' _ : ℕ, (1 + (0 : ℂ)))) := by
      refine tendsto_tprod_one_add_of_dominated_convergence
        (bound := fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * ‖u‖) ?_ ?_ ?_
      · exact ((summable_nat_add_iff 1).mpr
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))).mul_right ‖u‖
      · intro k
        have hp : Tendsto (fun q : ℂ ↦ q ^ (k + 1)) (𝓝 0) (𝓝 0) := by
          simpa [zero_pow (Nat.succ_ne_zero k)] using (continuous_pow (k + 1)).tendsto (0 : ℂ)
        simpa using (hp.mul_const u).neg
      · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq k
        rw [norm_neg, norm_mul, norm_pow]
        have hq_le : ‖q‖ ≤ 1 / 2 := (mem_ball_zero_iff.mp hq).le
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg q) hq_le (k + 1))
          (norm_nonneg u)
    simpa [qProd, sub_eq_add_neg] using hdom
  exact hzero.comp (UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one)

private def refTheta₁ (z : ℂ) (τ : ℍ) : ℂ :=
  Complex.sin (Real.pi * z) *
    (qProd (qOf τ) (Complex.exp (2 * Real.pi * Complex.I * z)) *
      qProd (qOf τ) (Complex.exp (-2 * Real.pi * Complex.I * z)))

private theorem differentiable_refTheta₁ (τ : ℍ) :
    Differentiable ℂ (fun z : ℂ ↦ refTheta₁ z τ) := by
  have hq := differentiable_qProd (norm_qOf_lt_one τ)
  exact Differentiable.mul (by fun_prop) ((hq.comp (by fun_prop)).mul (hq.comp (by fun_prop)))

private theorem refTheta₁_odd (z : ℂ) (τ : ℍ) :
    refTheta₁ (-z) τ = -refTheta₁ z τ := by
  unfold refTheta₁
  rw [mul_neg, Complex.sin_neg, neg_mul]
  congr 1
  have hp1 : 2 * (Real.pi : ℂ) * Complex.I * -z = -2 * (Real.pi : ℂ) * Complex.I * z := by ring
  have hp2 : -2 * (Real.pi : ℂ) * Complex.I * -z = 2 * (Real.pi : ℂ) * Complex.I * z := by ring
  rw [hp1, hp2]
  ring

private theorem refTheta₁_add_one (z : ℂ) (τ : ℍ) :
    refTheta₁ (z + 1) τ = -refTheta₁ z τ := by
  have hsin : Complex.sin (Real.pi * (z + 1)) = -Complex.sin (Real.pi * z) := by
    rw [mul_add, mul_one, Complex.sin_add_pi]
  have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (z + 1)) =
      Complex.exp (2 * Real.pi * Complex.I * z) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hexp2 : Complex.exp (-2 * Real.pi * Complex.I * (z + 1)) =
      Complex.exp (-2 * Real.pi * Complex.I * z) := by
    have hsub : -2 * Real.pi * Complex.I * (z + 1) =
        -2 * Real.pi * Complex.I * z - 2 * Real.pi * Complex.I := by ring
    rw [hsub, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  unfold refTheta₁
  rw [hsin, hexp1, hexp2, neg_mul]

private theorem sin_shift_factor (z w : ℂ) :
    Complex.sin (Real.pi * (z + w)) * (1 - Complex.exp (-2 * Real.pi * Complex.I * z)) =
      -Complex.exp (-Real.pi * Complex.I * (w + 2 * z)) * Complex.sin (Real.pi * z) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * w) *
          Complex.exp (2 * Real.pi * Complex.I * z)) := by
  rw [Complex.sin, Complex.sin]
  set ez := Complex.exp (Real.pi * Complex.I * z)
  set ew := Complex.exp (Real.pi * Complex.I * w)
  have he1 : Complex.exp (-(Real.pi * (z + w)) * Complex.I) = ez⁻¹ * ew⁻¹ := by
    simp only [ez, ew, ← Complex.exp_neg, ← Complex.exp_add]
    exact congr_arg Complex.exp (by ring)
  have he2 : Complex.exp (Real.pi * (z + w) * Complex.I) = ez * ew := by
    simp only [ez, ew, ← Complex.exp_add]
    exact congr_arg Complex.exp (by ring)
  have he3 : Complex.exp (-2 * Real.pi * Complex.I * z) = ez⁻¹ * ez⁻¹ := by
    simp only [ez, ← Complex.exp_neg, ← Complex.exp_add]
    exact congr_arg Complex.exp (by ring)
  have he4 : Complex.exp (-Real.pi * Complex.I * (w + 2 * z)) = ew⁻¹ * ez⁻¹ * ez⁻¹ := by
    simp only [ez, ew, ← Complex.exp_neg, ← Complex.exp_add]
    exact congr_arg Complex.exp (by ring)
  have he5 : Complex.exp (-(Real.pi * z) * Complex.I) = ez⁻¹ := by
    simp only [ez, ← Complex.exp_neg]
    exact congr_arg Complex.exp (by ring)
  have he6 : Complex.exp (Real.pi * z * Complex.I) = ez := congr_arg Complex.exp (by ring)
  have he7 : Complex.exp (2 * Real.pi * Complex.I * w) = ew * ew := by
    simp only [ew, ← Complex.exp_add]
    exact congr_arg Complex.exp (by ring)
  have he8 : Complex.exp (2 * Real.pi * Complex.I * z) = ez * ez := by
    simp only [ez, ← Complex.exp_add]
    exact congr_arg Complex.exp (by ring)
  rw [he1, he2, he3, he4, he5, he6, he7, he8]
  have hez0 : ez ≠ 0 := Complex.exp_ne_zero _
  have hew0 : ew ≠ 0 := Complex.exp_ne_zero _
  have hI0 : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [hez0, hew0, hI0]
  ring

private theorem refTheta₁_add_tau (z : ℂ) (τ : ℍ) :
    refTheta₁ (z + (τ : ℂ)) τ =
      -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * z)) * refTheta₁ z τ := by
  have hq : ‖qOf τ‖ < 1 := norm_qOf_lt_one τ
  have hq0 : qOf τ ≠ 0 := qOf_ne_zero τ
  set w := Complex.exp (2 * Real.pi * Complex.I * z)
  have hw_inv : Complex.exp (-2 * Real.pi * Complex.I * z) = w⁻¹ := by
    simp only [w, ← Complex.exp_neg]
    congr 1
    ring
  have hexp_pos : Complex.exp (2 * Real.pi * Complex.I * (z + (τ : ℂ))) = qOf τ * w := by
    rw [qOf_eq_exp, ← Complex.exp_add]
    congr 1
    ring
  have hexp_neg : Complex.exp (-2 * Real.pi * Complex.I * (z + (τ : ℂ))) =
      (qOf τ)⁻¹ * w⁻¹ := by
    simp only [w, qOf_eq_exp, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    ring
  have hshift1 : (1 - qOf τ * w) * qProd (qOf τ) (qOf τ * w) = qProd (qOf τ) w :=
    qProd_shift hq w
  have hshift2 : qProd (qOf τ) ((qOf τ)⁻¹ * w⁻¹) = (1 - w⁻¹) * qProd (qOf τ) w⁻¹ := by
    have hs := qProd_shift hq ((qOf τ)⁻¹ * w⁻¹)
    have hqw : qOf τ * ((qOf τ)⁻¹ * w⁻¹) = w⁻¹ := by
      rw [← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
    rw [hqw] at hs
    exact hs.symm
  have hsin := sin_shift_factor z (τ : ℂ)
  rw [← qOf_eq_exp, hw_inv] at hsin
  calc
    refTheta₁ (z + (τ : ℂ)) τ
      = Complex.sin (Real.pi * (z + (τ : ℂ))) *
          (qProd (qOf τ) (qOf τ * w) * ((1 - w⁻¹) * qProd (qOf τ) w⁻¹)) := by
          unfold refTheta₁
          rw [hexp_pos, hexp_neg, hshift2]
    _ = (Complex.sin (Real.pi * (z + (τ : ℂ))) * (1 - w⁻¹)) *
          qProd (qOf τ) (qOf τ * w) * qProd (qOf τ) w⁻¹ := by ring
    _ = -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * z)) * Complex.sin (Real.pi * z) *
          ((1 - qOf τ * w) * qProd (qOf τ) (qOf τ * w)) * qProd (qOf τ) w⁻¹ := by
          rw [hsin]
          ring
    _ = -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * z)) * refTheta₁ z τ := by
          rw [hshift1]
          unfold refTheta₁
          rw [hw_inv]
          ring

private theorem qProd_exp_eq_zero_imp {z : ℂ} {τ : ℍ} {s : ℤ}
    (hp : qProd (qOf τ) (Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I * z))) = 0) :
    ∃ n : ℕ, ∃ m : ℤ, ((n + 1 : ℕ) : ℂ) * (τ : ℂ) + (s : ℂ) * z = (m : ℂ) := by
  obtain ⟨n, hn⟩ := (qProd_eq_zero_iff (norm_qOf_lt_one τ) _).mp hp
  rw [qOf_eq_exp, ← Complex.exp_nat_mul, ← Complex.exp_add] at hn
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hn
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  refine ⟨n, m, mul_left_cancel₀ h2piI ?_⟩
  calc
    2 * Real.pi * Complex.I * (((n + 1 : ℕ) : ℂ) * (τ : ℂ) + (s : ℂ) * z)
      = ↑(n + 1) * (2 * Real.pi * Complex.I * (τ : ℂ)) +
          (s : ℂ) * (2 * Real.pi * Complex.I * z) := by ring
    _ = ↑m * (2 * Real.pi * Complex.I) := hm
    _ = 2 * Real.pi * Complex.I * (m : ℂ) := by ring

private theorem refTheta₁_eq_zero_imp_lattice {z : ℂ} {τ : ℍ} (hz : refTheta₁ z τ = 0) :
    ∃ u v : ℤ, z = (u : ℂ) * (τ : ℂ) + (v : ℂ) := by
  rcases mul_eq_zero.mp hz with hsin | hprod
  · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hzk : z = (k : ℂ) := mul_left_cancel₀ hpi (by linear_combination hk)
    exact ⟨0, k, by simp [hzk]⟩
  · rcases mul_eq_zero.mp hprod with hp1 | hp2
    · have hp1' : qProd (qOf τ) (Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I * z))) =
          0 := by simpa using hp1
      obtain ⟨n, m, hlin⟩ := qProd_exp_eq_zero_imp hp1'
      refine ⟨-((n + 1 : ℕ) : ℤ), m, ?_⟩
      rw [Int.cast_neg, Int.cast_natCast]
      rw [Int.cast_one, one_mul] at hlin
      linear_combination hlin
    · have hexp_neg : Complex.exp (-2 * Real.pi * Complex.I * z) =
          Complex.exp (((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I * z)) := by
        push_cast
        ring_nf
      rw [hexp_neg] at hp2
      obtain ⟨n, m, hlin⟩ := qProd_exp_eq_zero_imp hp2
      refine ⟨((n + 1 : ℕ) : ℤ), -m, ?_⟩
      rw [Int.cast_natCast, Int.cast_neg]
      rw [Int.cast_neg, Int.cast_one] at hlin
      linear_combination -hlin

private theorem deriv_refTheta₁_zero_eq (τ : ℍ) :
    deriv (fun z : ℂ ↦ refTheta₁ z τ) 0 =
      (Real.pi : ℂ) * (qProd (qOf τ) 1 * qProd (qOf τ) 1) := by
  have hlin : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z) ((Real.pi : ℂ) * 1) 0 :=
    (hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)
  have hsin : HasDerivAt (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z))
      (Complex.cos ((Real.pi : ℂ) * 0) * ((Real.pi : ℂ) * 1)) 0 :=
    (Complex.hasDerivAt_sin ((Real.pi : ℂ) * 0)).comp (0 : ℂ) hlin
  have hq := differentiable_qProd (norm_qOf_lt_one τ)
  have hP_diff : DifferentiableAt ℂ
      (fun z : ℂ ↦ qProd (qOf τ) (Complex.exp (2 * Real.pi * Complex.I * z)) *
        qProd (qOf τ) (Complex.exp (-2 * Real.pi * Complex.I * z))) 0 :=
    ((hq.comp (by fun_prop)).mul (hq.comp (by fun_prop))) 0
  have hd := (hsin.mul hP_diff.hasDerivAt).deriv
  change deriv (fun z : ℂ ↦ refTheta₁ z τ) 0 = _ at hd
  rw [hd]
  simp

private theorem qProd_one_ne_zero (τ : ℍ) : qProd (qOf τ) 1 ≠ 0 := by
  intro hz
  obtain ⟨n, hn⟩ := (qProd_eq_zero_iff (norm_qOf_lt_one τ) 1).mp hz
  rw [mul_one] at hn
  have hnorm : ‖qOf τ ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (norm_qOf_lt_one τ) (Nat.succ_ne_zero n)
  rw [hn, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private theorem deriv_refTheta₁_zero_ne_zero (τ : ℍ) :
    deriv (fun z : ℂ ↦ refTheta₁ z τ) 0 ≠ 0 := by
  rw [deriv_refTheta₁_zero_eq]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (mul_ne_zero (qProd_one_ne_zero τ) (qProd_one_ne_zero τ))

/-! ### 3. Elliptic Liouville Uniqueness on `ℂ / (ℤτ + ℤ)` -/

private theorem lattice_prop_of_shifts {P : ℂ → Prop} {τ : ℍ}
    (h0 : P 0)
    (h1 : ∀ z : ℂ, P z ↔ P (z + 1))
    (hτ : ∀ z : ℂ, P z ↔ P (z + (τ : ℂ)))
    (u v : ℤ) :
    P ((u : ℂ) * (τ : ℂ) + (v : ℂ)) := by
  have hint : ∀ (w : ℂ) (ω : ℂ), (∀ z : ℂ, P z ↔ P (z + ω)) → P w →
      ∀ m : ℤ, P (w + (m : ℂ) * ω) := by
    intro w ω hstep hw m
    induction m using Int.induction_on with
    | zero => simpa using hw
    | succ k ih =>
      set n : ℤ := (k : ℤ)
      have hk : w + ((n + 1 : ℤ) : ℂ) * ω = (w + (n : ℂ) * ω) + ω := by
        rw [Int.cast_add, Int.cast_one]
        ring
      rw [hk]
      exact (hstep _).mp ih
    | pred k ih =>
      set n : ℤ := -(k : ℤ)
      have hk : (w + ((n - 1 : ℤ) : ℂ) * ω) + ω = w + (n : ℂ) * ω := by
        rw [Int.cast_sub, Int.cast_one]
        ring
      exact (hstep _).mpr (by rwa [hk])
  have hu : P ((u : ℂ) * (τ : ℂ)) := by
    simpa using hint 0 (τ : ℂ) hτ h0 u
  simpa using hint ((u : ℂ) * (τ : ℂ)) 1 h1 hu v

private theorem zero_on_lattice_of_quasi_per {f : ℂ → ℂ} {τ : ℍ}
    (hodd : ∀ z : ℂ, f (-z) = -f z)
    (hper1 : ∀ z : ℂ, f (z + 1) = -f z)
    (hperτ : ∀ z : ℂ, f (z + (τ : ℂ)) =
      -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * z)) * f z)
    (u v : ℤ) :
    f ((u : ℂ) * (τ : ℂ) + (v : ℂ)) = 0 := by
  have hf0 : f 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    linear_combination h / 2
  refine lattice_prop_of_shifts (P := fun z ↦ f z = 0) hf0 ?_ ?_ u v
  · intro z
    rw [hper1, neg_eq_zero]
  · intro z
    rw [hperτ, mul_eq_zero, neg_eq_zero]
    exact ⟨Or.inr, fun h ↦ h.resolve_left (Complex.exp_ne_zero _)⟩

private theorem deriv_refTheta₁_lattice_ne_zero (τ : ℍ) (u v : ℤ) :
    deriv (fun z : ℂ ↦ refTheta₁ z τ) ((u : ℂ) * (τ : ℂ) + (v : ℂ)) ≠ 0 := by
  set g : ℂ → ℂ := fun z ↦ refTheta₁ z τ
  have hg_diff : Differentiable ℂ g := differentiable_refTheta₁ τ
  have hboth : g ((u : ℂ) * (τ : ℂ) + (v : ℂ)) = 0 ∧
      deriv g ((u : ℂ) * (τ : ℂ) + (v : ℂ)) ≠ 0 := by
    refine lattice_prop_of_shifts (P := fun z ↦ g z = 0 ∧ deriv g z ≠ 0)
      ⟨by simp [g, refTheta₁], deriv_refTheta₁_zero_ne_zero τ⟩ ?_ ?_ u v
    · intro z
      have hd1 : HasDerivAt (fun w : ℂ ↦ g (w + 1)) (deriv g (z + 1)) z :=
        (hg_diff (z + 1)).hasDerivAt.comp_add_const z 1
      have hd2 : HasDerivAt (fun w : ℂ ↦ -g w) (-deriv g z) z :=
        (hg_diff z).hasDerivAt.neg
      have heq : (fun w : ℂ ↦ g (w + 1)) = (fun w : ℂ ↦ -g w) :=
        funext (fun w ↦ refTheta₁_add_one w τ)
      rw [heq] at hd1
      have hgz : g (z + 1) = -g z := refTheta₁_add_one z τ
      rw [hgz, neg_eq_zero, hd1.unique hd2, neg_ne_zero]
    · intro z
      set μ : ℂ → ℂ := fun w ↦ -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * w))
      have hμ_diff : Differentiable ℂ μ := by fun_prop
      have hd1 : HasDerivAt (fun w : ℂ ↦ g (w + (τ : ℂ))) (deriv g (z + (τ : ℂ))) z :=
        (hg_diff (z + (τ : ℂ))).hasDerivAt.comp_add_const z (τ : ℂ)
      have hd2 : HasDerivAt (fun w : ℂ ↦ μ w * g w) (deriv μ z * g z + μ z * deriv g z) z :=
        (hμ_diff z).hasDerivAt.mul (hg_diff z).hasDerivAt
      have heq : (fun w : ℂ ↦ g (w + (τ : ℂ))) = (fun w : ℂ ↦ μ w * g w) :=
        funext (fun w ↦ refTheta₁_add_tau w τ)
      rw [heq] at hd1
      have hval := hd1.unique hd2
      have hμ0 : μ z ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
      have hgz_eq : g (z + (τ : ℂ)) = μ z * g z := refTheta₁_add_tau z τ
      constructor
      · rintro ⟨hgz, hdz⟩
        rw [hgz_eq, hval, hgz, mul_zero, mul_zero, zero_add]
        exact ⟨rfl, mul_ne_zero hμ0 hdz⟩
      · rintro ⟨hgzτ, hdzτ⟩
        have hgz : g z = 0 := (mul_eq_zero.mp (hgz_eq ▸ hgzτ)).resolve_left hμ0
        rw [hgz, mul_zero, zero_add] at hval
        exact ⟨hgz, right_ne_zero_of_mul (hval ▸ hdzτ)⟩
  exact hboth.2

private def meromQuot (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  if g z = 0 then deriv f z / deriv g z else f z / g z

private theorem differentiable_meromQuot {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hzero : ∀ z : ℂ, g z = 0 → f z = 0)
    (hsimple : ∀ z : ℂ, g z = 0 → deriv g z ≠ 0) :
    Differentiable ℂ (meromQuot f g) := by
  intro z₀
  by_cases hgz₀ : g z₀ = 0
  · have hfz₀ : f z₀ = 0 := hzero z₀ hgz₀
    have hdf : Differentiable ℂ (dslope f z₀) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope univ_mem).mpr hf.differentiableOn
    have hdg : Differentiable ℂ (dslope g z₀) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope univ_mem).mpr hg.differentiableOn
    have hds_ne : dslope g z₀ z₀ ≠ 0 := by
      rw [dslope_same]
      exact hsimple z₀ hgz₀
    have hnhds : {z : ℂ | dslope g z₀ z ≠ 0} ∈ 𝓝 z₀ :=
      (isOpen_ne.preimage hdg.continuous).mem_nhds hds_ne
    have hev : meromQuot f g =ᶠ[𝓝 z₀] (fun z : ℂ ↦ dslope f z₀ z / dslope g z₀ z) := by
      filter_upwards [hnhds] with z hz
      by_cases hzz : z = z₀
      · subst hzz
        simp [meromQuot, hgz₀, dslope_same]
      · have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hzz
        have hgf : (z - z₀) * dslope g z₀ z = g z := by
          simpa [hgz₀] using sub_smul_dslope g z₀ z
        have hff : (z - z₀) * dslope f z₀ z = f z := by
          simpa [hfz₀] using sub_smul_dslope f z₀ z
        have hgz_ne : g z ≠ 0 := by
          rw [← hgf]
          exact mul_ne_zero hsub hz
        have hmq : meromQuot f g z = f z / g z := by simp [meromQuot, hgz_ne]
        rw [hmq, ← hff, ← hgf]
        exact mul_div_mul_left _ _ hsub
    exact ((hdf z₀).div (hdg z₀) hds_ne).congr_of_eventuallyEq hev
  · have hnhds : {z : ℂ | g z ≠ 0} ∈ 𝓝 z₀ :=
      (isOpen_ne.preimage hg.continuous).mem_nhds hgz₀
    have hev : meromQuot f g =ᶠ[𝓝 z₀] (fun z : ℂ ↦ f z / g z) := by
      filter_upwards [hnhds] with z hz
      simp [meromQuot, hz]
    exact ((hf z₀).div (hg z₀) hgz₀).congr_of_eventuallyEq hev

private theorem eventually_ne_zero_punctured {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hsimple : ∀ z : ℂ, g z = 0 → deriv g z ≠ 0) (z₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] z₀, g z ≠ 0 := by
  by_cases hgz₀ : g z₀ = 0
  · have hdg : Differentiable ℂ (dslope g z₀) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope univ_mem).mpr hg.differentiableOn
    have hds_ne : dslope g z₀ z₀ ≠ 0 := by
      rw [dslope_same]
      exact hsimple z₀ hgz₀
    have hnhds : {z : ℂ | dslope g z₀ z ≠ 0} ∈ 𝓝 z₀ :=
      (isOpen_ne.preimage hdg.continuous).mem_nhds hds_ne
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hnhds] with z hz hne
    have hgf : (z - z₀) * dslope g z₀ z = g z := by
      simpa [hgz₀] using sub_smul_dslope g z₀ z
    rw [← hgf]
    exact mul_ne_zero (sub_ne_zero.mpr hne) hz
  · exact eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_ne.preimage hg.continuous).mem_nhds hgz₀)

private theorem meromQuot_shift_eq {f g : ℂ → ℂ} {ω : ℂ} {μ : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hzero : ∀ z : ℂ, g z = 0 → f z = 0)
    (hsimple : ∀ z : ℂ, g z = 0 → deriv g z ≠ 0)
    (hμ : ∀ z : ℂ, μ z ≠ 0)
    (hf_per : ∀ z : ℂ, f (z + ω) = μ z * f z)
    (hg_per : ∀ z : ℂ, g (z + ω) = μ z * g z) (z₀ : ℂ) :
    meromQuot f g (z₀ + ω) = meromQuot f g z₀ := by
  have hcont : Continuous (meromQuot f g) :=
    (differentiable_meromQuot hf hg hzero hsimple).continuous
  have hev : (fun z : ℂ ↦ meromQuot f g (z + ω)) =ᶠ[𝓝[≠] z₀] (fun z : ℂ ↦ meromQuot f g z) := by
    filter_upwards [eventually_ne_zero_punctured hg hsimple z₀] with z hgz
    have hgw : g (z + ω) ≠ 0 := by
      rw [hg_per]
      exact mul_ne_zero (hμ z) hgz
    have hmq1 : meromQuot f g (z + ω) = f (z + ω) / g (z + ω) := by simp [meromQuot, hgw]
    have hmq2 : meromQuot f g z = f z / g z := by simp [meromQuot, hgz]
    rw [hmq1, hmq2, hf_per, hg_per]
    exact mul_div_mul_left (f z) (g z) (hμ z)
  have ht1 :
      Tendsto (fun z : ℂ ↦ meromQuot f g (z + ω)) (𝓝[≠] z₀) (𝓝 (meromQuot f g (z₀ + ω))) :=
    ((hcont.comp (continuous_id.add continuous_const)).tendsto z₀).mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun z : ℂ ↦ meromQuot f g z) (𝓝[≠] z₀) (𝓝 (meromQuot f g z₀)) :=
    (hcont.tendsto z₀).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (ht1.congr' hev) ht2

private theorem apply_eq_of_doubly_periodic {h : ℂ → ℂ} {τ : ℍ}
    (hh : Differentiable ℂ h)
    (hper1 : ∀ z : ℂ, h (z + 1) = h z)
    (hperτ : ∀ z : ℂ, h (z + (τ : ℂ)) = h z) (z : ℂ) :
    h z = h 0 := by
  have hlat : ∀ (w : ℂ) (u v : ℤ), h (w + (u : ℂ) * (τ : ℂ) + (v : ℂ)) = h w := by
    intro w u v
    have hp := lattice_prop_of_shifts (P := fun d ↦ h (w + d) = h w) (τ := τ)
      (by simp)
      (fun d ↦ by rw [← add_assoc, hper1])
      (fun d ↦ by rw [← add_assoc, hperτ]) u v
    simpa [add_assoc] using hp
  set φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ)
  set K : Set ℂ := φ '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hbdd_K : Bornology.IsBounded (h '' K) := (hK.image hh.continuous).isBounded
  have hrange : range h ⊆ h '' K := by
    rintro _ ⟨w, rfl⟩
    set r : ℝ := w.im / τ.im
    set s : ℝ := w.re - r * (τ : ℂ).re
    set u : ℤ := ⌊r⌋
    set v : ℤ := ⌊s⌋
    set w₀ : ℂ := φ (r - u, s - v)
    have hw₀_mem : w₀ ∈ K :=
      ⟨(r - u, s - v), ⟨⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩,
        ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩⟩, rfl⟩
    have hw_eq : w = w₀ + (u : ℂ) * (τ : ℂ) + (v : ℂ) := by
      apply Complex.ext
      · simp only [w₀, φ, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
          intCast_re, intCast_im, s]
        ring
      · simp only [w₀, φ, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
          intCast_re, intCast_im, coe_im, r]
        have him_ne : τ.im ≠ 0 := τ.im_pos.ne'
        field_simp [him_ne]
        ring
    rw [hw_eq, hlat w₀ u v]
    exact mem_image_of_mem h hw₀_mem
  exact hh.apply_eq_apply_of_bounded (hbdd_K.subset hrange) z 0

private theorem eq_const_mul_refTheta₁ {f : ℂ → ℂ} {τ : ℍ}
    (hf : Differentiable ℂ f)
    (hodd : ∀ z : ℂ, f (-z) = -f z)
    (hper1 : ∀ z : ℂ, f (z + 1) = -f z)
    (hperτ : ∀ z : ℂ, f (z + (τ : ℂ)) =
      -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * z)) * f z) (z : ℂ) :
    f z = (deriv f 0 / deriv (fun w : ℂ ↦ refTheta₁ w τ) 0) * refTheta₁ z τ := by
  set g : ℂ → ℂ := fun w ↦ refTheta₁ w τ
  have hg : Differentiable ℂ g := differentiable_refTheta₁ τ
  have hzero : ∀ w : ℂ, g w = 0 → f w = 0 := by
    intro w hgw
    obtain ⟨u, v, rfl⟩ := refTheta₁_eq_zero_imp_lattice hgw
    exact zero_on_lattice_of_quasi_per hodd hper1 hperτ u v
  have hsimple : ∀ w : ℂ, g w = 0 → deriv g w ≠ 0 := by
    intro w hgw
    obtain ⟨u, v, rfl⟩ := refTheta₁_eq_zero_imp_lattice hgw
    exact deriv_refTheta₁_lattice_ne_zero τ u v
  have hQ_diff : Differentiable ℂ (meromQuot f g) :=
    differentiable_meromQuot hf hg hzero hsimple
  have hQ_per1 : ∀ w : ℂ, meromQuot f g (w + 1) = meromQuot f g w :=
    meromQuot_shift_eq hf hg hzero hsimple (μ := fun _ ↦ -1) (fun _ ↦ by norm_num)
      (fun w ↦ by simpa using hper1 w) (fun w ↦ by simpa [g] using refTheta₁_add_one w τ)
  have hQ_perτ : ∀ w : ℂ, meromQuot f g (w + (τ : ℂ)) = meromQuot f g w :=
    meromQuot_shift_eq hf hg hzero hsimple
      (μ := fun w ↦ -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * w)))
      (fun w ↦ neg_ne_zero.mpr (Complex.exp_ne_zero _)) hperτ (fun w ↦ refTheta₁_add_tau w τ)
  have hQ_const : meromQuot f g z = meromQuot f g 0 :=
    apply_eq_of_doubly_periodic hQ_diff hQ_per1 hQ_perτ z
  have hg0 : g 0 = 0 := by simp [g, refTheta₁]
  have hQ0 : meromQuot f g 0 = deriv f 0 / deriv g 0 := by simp [meromQuot, hg0]
  by_cases hgz : g z = 0
  · have hgz' : refTheta₁ z τ = 0 := hgz
    rw [hzero z hgz, hgz', mul_zero]
  · have hQz : meromQuot f g z = f z / g z := by simp [meromQuot, hgz]
    rw [hQz, hQ0] at hQ_const
    exact (div_eq_iff hgz).mp hQ_const

/-! ### 4. Definition of Kato's Siegel Unit and Nonvanishing -/

/-- Kato's `c`-smoothed Siegel modular unit `${}_c g_{a/L, b/L}(\tau)$` attached to an odd
elliptic theta function `θ₁`. -/
@[expose] def katoSiegelUnit (θ₁ : ℂ → ℍ → ℂ) (L c : ℕ) (a b : ℤ) (τ : ℍ) : ℂ :=
  (CuspForm.discriminant τ) ^ ((c ^ 2 - 1) / 12) *
    ((2 * Real.pi : ℂ) ^ (c ^ 2 - 1)) *
    (θ₁ (((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (L : ℂ)) τ ^ (c ^ 2) /
      (θ₁ ((c : ℂ) * (((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (L : ℂ))) τ *
        deriv (fun w : ℂ ↦ θ₁ w τ) 0 ^ (c ^ 2 - 1)))

private theorem theta_eq_scaled_refTheta₁ (θ₁ : ℂ → ℍ → ℂ)
    (hθ_holo : ∀ τ : ℍ, Differentiable ℂ (fun z : ℂ ↦ θ₁ z τ))
    (hθ_odd : ∀ (z : ℂ) (τ : ℍ), θ₁ (-z) τ = -θ₁ z τ)
    (hθ_per : ∀ (z : ℂ) (τ : ℍ) (u v : ℤ),
      θ₁ (z + (u : ℂ) * (τ : ℂ) + (v : ℂ)) τ =
        (-1 : ℂ) ^ (u + v) *
          Complex.exp (-Real.pi * Complex.I * ((u : ℂ) ^ 2 * (τ : ℂ) + 2 * (u : ℂ) * z)) *
          θ₁ z τ)
    (z : ℂ) (τ : ℍ) :
    θ₁ z τ =
      (deriv (fun w : ℂ ↦ θ₁ w τ) 0 / deriv (fun w : ℂ ↦ refTheta₁ w τ) 0) * refTheta₁ z τ :=
  eq_const_mul_refTheta₁ (hθ_holo τ) (fun w ↦ hθ_odd w τ)
    (fun w ↦ by simpa using hθ_per w τ 0 1)
    (fun w ↦ by simpa [one_pow] using hθ_per w τ 1 0) z

/-- For any odd entire quasi-periodic function `θ₁(·, τ)` whose zeros are `ℤτ + ℤ`, the derivative
at the origin `z = 0` is nonzero. -/
theorem deriv_theta_zero_ne_zero (θ₁ : ℂ → ℍ → ℂ)
    (hθ_holo : ∀ τ : ℍ, Differentiable ℂ (fun z : ℂ ↦ θ₁ z τ))
    (hθ_odd : ∀ (z : ℂ) (τ : ℍ), θ₁ (-z) τ = -θ₁ z τ)
    (hθ_per : ∀ (z : ℂ) (τ : ℍ) (u v : ℤ),
      θ₁ (z + (u : ℂ) * (τ : ℂ) + (v : ℂ)) τ =
        (-1 : ℂ) ^ (u + v) *
          Complex.exp (-Real.pi * Complex.I * ((u : ℂ) ^ 2 * (τ : ℂ) + 2 * (u : ℂ) * z)) *
          θ₁ z τ)
    (hθ_zero : ∀ (z : ℂ) (τ : ℍ), θ₁ z τ = 0 ↔ ∃ u v : ℤ, z = (u : ℂ) * (τ : ℂ) + (v : ℂ))
    (τ : ℍ) :
    deriv (fun w : ℂ ↦ θ₁ w τ) 0 ≠ 0 := by
  intro hd0
  have hid := theta_eq_scaled_refTheta₁ θ₁ hθ_holo hθ_odd hθ_per (1 / 2 : ℂ) τ
  rw [hd0, zero_div, zero_mul] at hid
  obtain ⟨u, v, huv⟩ := (hθ_zero (1 / 2 : ℂ) τ).mp hid
  have hdiff : ((u : ℝ) : ℂ) * (τ : ℂ) + ((v - 1 / 2 : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination -huv
  obtain ⟨_, hv⟩ := (real_lattice_eq_zero_iff τ u (v - 1 / 2)).mp hdiff
  have h2v_int : 2 * v = 1 := by exact_mod_cast (by linarith : (2 * v : ℝ) = 1)
  omega

private theorem theta_torsion_ne_zero (θ₁ : ℂ → ℍ → ℂ)
    (hθ_zero : ∀ (z : ℂ) (τ : ℍ), θ₁ z τ = 0 ↔ ∃ u v : ℤ, z = (u : ℂ) * (τ : ℂ) + (v : ℂ))
    {L : ℕ} {a b : ℤ} (hL : 2 ≤ L) (hab : ¬ ((L : ℤ) ∣ a ∧ (L : ℤ) ∣ b)) (τ : ℍ) :
    θ₁ (((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (L : ℂ)) τ ≠ 0 := by
  intro hz
  obtain ⟨u, v, huv⟩ := (hθ_zero _ τ).mp hz
  obtain ⟨ha, hb⟩ := (int_lattice_div_eq_iff hL τ a b u v).mp huv
  exact hab ⟨⟨u, ha⟩, ⟨v, hb⟩⟩

/-- Kato's `c`-smoothed Siegel unit `katoSiegelUnit θ₁ L c a b τ` vanishes nowhere on `ℍ` when
`2 ≤ L`, `Nat.Coprime c (6 * L)`, and `¬ ((L : ℤ) ∣ a ∧ (L : ℤ) ∣ b)`. -/
theorem katoSiegelUnit_ne_zero (θ₁ : ℂ → ℍ → ℂ)
    (hθ_holo : ∀ τ : ℍ, Differentiable ℂ (fun z : ℂ ↦ θ₁ z τ))
    (hθ_odd : ∀ (z : ℂ) (τ : ℍ), θ₁ (-z) τ = -θ₁ z τ)
    (hθ_per : ∀ (z : ℂ) (τ : ℍ) (u v : ℤ),
      θ₁ (z + (u : ℂ) * (τ : ℂ) + (v : ℂ)) τ =
        (-1 : ℂ) ^ (u + v) *
          Complex.exp (-Real.pi * Complex.I * ((u : ℂ) ^ 2 * (τ : ℂ) + 2 * (u : ℂ) * z)) *
          θ₁ z τ)
    (hθ_zero : ∀ (z : ℂ) (τ : ℍ), θ₁ z τ = 0 ↔ ∃ u v : ℤ, z = (u : ℂ) * (τ : ℂ) + (v : ℂ))
    (L c : ℕ) (a b : ℤ) (τ : ℍ)
    (hL : 2 ≤ L) (hc : Nat.Coprime c (6 * L)) (hab : ¬ ((L : ℤ) ∣ a ∧ (L : ℤ) ∣ b)) :
    katoSiegelUnit θ₁ L c a b τ ≠ 0 := by
  unfold katoSiegelUnit
  have hdisc : (CuspForm.discriminant τ) ^ ((c ^ 2 - 1) / 12) ≠ 0 :=
    pow_ne_zero _ (ModularForm.discriminant_ne_zero τ)
  have h2pi : ((2 * Real.pi : ℂ) ^ (c ^ 2 - 1)) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hnum : θ₁ (((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (L : ℂ)) τ ^ (c ^ 2) ≠ 0 :=
    pow_ne_zero _ (theta_torsion_ne_zero θ₁ hθ_zero hL hab τ)
  have hcz_eq : (c : ℂ) * (((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (L : ℂ)) =
      ((((c : ℤ) * a : ℤ) : ℂ) * (τ : ℂ) + (((c : ℤ) * b : ℤ) : ℂ)) / (L : ℂ) := by
    push_cast
    ring
  have hab_c : ¬ ((L : ℤ) ∣ (c : ℤ) * a ∧ (L : ℤ) ∣ (c : ℤ) * b) := by
    rintro ⟨hda, hdb⟩
    exact hab ⟨int_dvd_of_coprime_dvd_mul hc.coprime_mul_left_right hda,
      int_dvd_of_coprime_dvd_mul hc.coprime_mul_left_right hdb⟩
  have hden1 : θ₁ ((c : ℂ) * (((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (L : ℂ))) τ ≠ 0 := by
    rw [hcz_eq]
    exact theta_torsion_ne_zero θ₁ hθ_zero hL hab_c τ
  have hden2 : deriv (fun w : ℂ ↦ θ₁ w τ) 0 ^ (c ^ 2 - 1) ≠ 0 :=
    pow_ne_zero _ (deriv_theta_zero_ne_zero θ₁ hθ_holo hθ_odd hθ_per hθ_zero τ)
  exact mul_ne_zero (mul_ne_zero hdisc h2pi) (div_ne_zero hnum (mul_ne_zero hden1 hden2))

/-! ### 5. `(ℤL)²`-Periodicity, `SL(2, ℤ)`-Equivariance, and `Γ₁(L)`-Invariance -/

/-- `(ℤL)²`-periodicity of Kato's `c`-smoothed Siegel unit in the torsion parameters `(a, b)`. -/
theorem katoSiegelUnit_add_period (θ₁ : ℂ → ℍ → ℂ)
    (hθ_per : ∀ (z : ℂ) (τ : ℍ) (u v : ℤ),
      θ₁ (z + (u : ℂ) * (τ : ℂ) + (v : ℂ)) τ =
        (-1 : ℂ) ^ (u + v) *
          Complex.exp (-Real.pi * Complex.I * ((u : ℂ) ^ 2 * (τ : ℂ) + 2 * (u : ℂ) * z)) *
          θ₁ z τ)
    (L c : ℕ) (a b u v : ℤ) (τ : ℍ)
    (hL : 2 ≤ L) (hc : Nat.Coprime c (6 * L)) (_hab : ¬ ((L : ℤ) ∣ a ∧ (L : ℤ) ∣ b)) :
    katoSiegelUnit θ₁ L c (a + (L : ℤ) * u) (b + (L : ℤ) * v) τ =
      katoSiegelUnit θ₁ L c a b τ := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hodd : ∃ k : ℕ, c = 2 * k + 1 := odd_of_coprime_six hc.coprime_mul_right_right
  set z : ℂ := ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (L : ℂ)
  have hz_shift : (((a + (L : ℤ) * u : ℤ) : ℂ) * (τ : ℂ) + ((b + (L : ℤ) * v : ℤ) : ℂ)) /
      (L : ℂ) = z + (u : ℂ) * (τ : ℂ) + (v : ℂ) := by
    simp only [z]
    push_cast
    field_simp [hL0]
    ring
  have hcz_shift : (c : ℂ) * (z + (u : ℂ) * (τ : ℂ) + (v : ℂ)) =
      (c : ℂ) * z + (((c : ℤ) * u : ℤ) : ℂ) * (τ : ℂ) + (((c : ℤ) * v : ℤ) : ℂ) := by
    push_cast
    ring
  set μ : ℂ := (-1 : ℂ) ^ (u + v) *
    Complex.exp (-Real.pi * Complex.I * ((c : ℂ) ^ 2 * ((u : ℂ) ^ 2 * (τ : ℂ) + 2 * (u : ℂ) * z)))
  have hμ_ne : μ ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)
  have hnum_eq : θ₁ (z + (u : ℂ) * (τ : ℂ) + (v : ℂ)) τ ^ (c ^ 2) = μ * θ₁ z τ ^ (c ^ 2) := by
    rw [hθ_per z τ u v, mul_pow, mul_pow, neg_one_zpow_pow_sq_of_odd hodd, ← Complex.exp_nat_mul]
    exact congr_arg (fun e ↦ (-1 : ℂ) ^ (u + v) * Complex.exp e * θ₁ z τ ^ (c ^ 2))
      (by
      push_cast
      ring)
  have hden_eq :
      θ₁ ((c : ℂ) * z + (((c : ℤ) * u : ℤ) : ℂ) * (τ : ℂ) + (((c : ℤ) * v : ℤ) : ℂ)) τ =
      μ * θ₁ ((c : ℂ) * z) τ := by
    rw [hθ_per ((c : ℂ) * z) τ ((c : ℤ) * u) ((c : ℤ) * v), neg_one_zpow_mul_odd hodd]
    exact congr_arg (fun e ↦ (-1 : ℂ) ^ (u + v) * Complex.exp e * θ₁ ((c : ℂ) * z) τ)
      (by
      push_cast
      ring)
  dsimp only [katoSiegelUnit]
  change _ * _ * (θ₁ ((((a + (L : ℤ) * u : ℤ) : ℂ) * (τ : ℂ) +
      ((b + (L : ℤ) * v : ℤ) : ℂ)) / (L : ℂ)) τ ^ (c ^ 2) /
      (θ₁ ((c : ℂ) * ((((a + (L : ℤ) * u : ℤ) : ℂ) * (τ : ℂ) +
        ((b + (L : ℤ) * v : ℤ) : ℂ)) / (L : ℂ))) τ * _)) =
    _ * _ * (θ₁ z τ ^ (c ^ 2) / (θ₁ ((c : ℂ) * z) τ * _))
  rw [hz_shift, hcz_shift, hnum_eq, hden_eq, mul_assoc μ, mul_div_mul_left _ _ hμ_ne]

private theorem discriminant_smul_sl2 (γ : SL(2, ℤ)) (τ : ℍ) :
    CuspForm.discriminant (γ • τ) =
      (((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ^ 12) * CuspForm.discriminant τ := by
  have hmem : mapGL ℝ γ ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have hslash := SlashInvariantForm.slash_action_eqn' CuspForm.discriminant hmem τ
  have hsmul : γ • τ = (mapGL ℝ γ) • τ := rfl
  rw [hsmul, hslash]
  simp [mapGL]

private theorem not_both_even_of_det {x y p q : ℤ} (hdet : p * x + q * y = 1) :
    ¬ (2 ∣ x ∧ 2 ∣ y) := by
  rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
  have h1 : 2 * (p * u + q * v) = 1 := by linear_combination hdet
  omega

private theorem theta_sl2_transform (θ₁ : ℂ → ℍ → ℂ)
    (hθ_holo : ∀ τ : ℍ, Differentiable ℂ (fun z : ℂ ↦ θ₁ z τ))
    (hθ_odd : ∀ (z : ℂ) (τ : ℍ), θ₁ (-z) τ = -θ₁ z τ)
    (hθ_per : ∀ (z : ℂ) (τ : ℍ) (u v : ℤ), θ₁ (z + (u : ℂ) * (τ : ℂ) + (v : ℂ)) τ =
      (-1 : ℂ) ^ (u + v) * Complex.exp (-Real.pi * Complex.I * ((u : ℂ) ^ 2 * (τ : ℂ) +
        2 * (u : ℂ) * z)) * θ₁ z τ)
    (hθ_zero : ∀ (z : ℂ) (τ : ℍ), θ₁ z τ = 0 ↔ ∃ u v : ℤ, z = (u : ℂ) * (τ : ℂ) + (v : ℂ))
    (γ : SL(2, ℤ)) (τ : ℍ) :
    let j : ℂ := (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)
    let R : ℂ := deriv (fun u : ℂ ↦ θ₁ u (γ • τ)) 0 / (j * deriv (fun u : ℂ ↦ θ₁ u τ) 0)
    j ≠ 0 ∧ R ≠ 0 ∧ deriv (fun u : ℂ ↦ θ₁ u (γ • τ)) 0 = R * j * deriv (fun u : ℂ ↦ θ₁ u τ) 0 ∧
      ∀ w : ℂ, θ₁ (w / j) (γ • τ) =
        R * Complex.exp (Real.pi * Complex.I * (γ.1 1 0 : ℂ) * w ^ 2 / j) * θ₁ w τ := by
  let A : ℤ := γ.1 0 0
  let B : ℤ := γ.1 0 1
  let C : ℤ := γ.1 1 0
  let D : ℤ := γ.1 1 1
  have hdet : A * D - B * C = 1 := by
    have hd : Matrix.det γ.1 = 1 := γ.2
    rwa [Matrix.det_fin_two] at hd
  have hdetC : (A : ℂ) * (D : ℂ) - (B : ℂ) * (C : ℂ) = 1 := by exact_mod_cast hdet
  set j : ℂ := (C : ℂ) * (τ : ℂ) + (D : ℂ)
  have hj : j ≠ 0 := by
    intro hj0
    obtain ⟨hC0, hD0⟩ := (real_lattice_eq_zero_iff τ C D).mp (by simpa [j] using hj0)
    rw [Int.cast_eq_zero.mp hC0, Int.cast_eq_zero.mp hD0] at hdet
    norm_num at hdet
  set τ' : ℍ := γ • τ
  have hτ'_coe : (τ' : ℂ) = ((A : ℂ) * (τ : ℂ) + (B : ℂ)) / j := by
    simpa [τ', A, B, C, D, j] using UpperHalfPlane.coe_specialLinearGroup_apply γ τ
  set ψ : ℂ → ℂ := fun w ↦
    Complex.exp (-Real.pi * Complex.I * (C : ℂ) * w ^ 2 / j) * θ₁ (w / j) τ'
  have hψ_diff : Differentiable ℂ ψ :=
    Differentiable.mul (by fun_prop) ((hθ_holo τ').comp (differentiable_id.div_const j))
  have hψ_odd : ∀ w : ℂ, ψ (-w) = -ψ w := fun w ↦ by simp only [ψ, neg_sq, neg_div, hθ_odd, mul_neg]
  have hψ_per1 : ∀ w : ℂ, ψ (w + 1) = -ψ w := by
    intro w
    have harg : (w + 1) / j = w / j + ((-C : ℤ) : ℂ) * (τ' : ℂ) + (A : ℂ) := by
      rw [hτ'_coe]
      push_cast
      field_simp [hj]
      linear_combination (1 : ℂ) * hdetC.symm
    have hsign0 := sl2_sign_neg_prod (x := -C) (y := A)
      (not_both_even_of_det (p := B) (q := D) (by linear_combination hdet))
    rw [show (-((-C) * A) : ℤ) = C * A by ring] at hsign0
    have hquad1 : (C : ℂ) * (w + 1) ^ 2 / j +
        (((-C : ℤ) : ℂ) ^ 2 * (τ' : ℂ) + 2 * ((-C : ℤ) : ℂ) * (w / j)) =
        (((C * A : ℤ) : ℂ)) + (C : ℂ) * w ^ 2 / j := by
      rw [hτ'_coe]
      push_cast
      field_simp [hj]
      linear_combination (C : ℂ) * hdetC.symm
    have hexp_split :
        Complex.exp (-Real.pi * Complex.I * (C : ℂ) * (w + 1) ^ 2 / j) *
          Complex.exp (-Real.pi * Complex.I *
            (((-C : ℤ) : ℂ) ^ 2 * (τ' : ℂ) + 2 * ((-C : ℤ) : ℂ) * (w / j))) =
        Complex.exp (-Real.pi * Complex.I * (((C * A : ℤ) : ℂ))) *
          Complex.exp (-Real.pi * Complex.I * (C : ℂ) * w ^ 2 / j) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      exact congr_arg Complex.exp (by linear_combination -(Real.pi : ℂ) * Complex.I * hquad1)
    calc
      ψ (w + 1) = Complex.exp (-Real.pi * Complex.I * (C : ℂ) * (w + 1) ^ 2 / j) *
          θ₁ (w / j + ((-C : ℤ) : ℂ) * (τ' : ℂ) + (A : ℂ)) τ' := by simp only [ψ, harg]
      _ = (-1 : ℂ) ^ (-C + A) * (Complex.exp (-Real.pi * Complex.I * (C : ℂ) * (w + 1) ^ 2 / j) *
            Complex.exp (-Real.pi * Complex.I * (((-C : ℤ) : ℂ) ^ 2 * (τ' : ℂ) +
              2 * ((-C : ℤ) : ℂ) * (w / j)))) * θ₁ (w / j) τ' := by
            rw [hθ_per (w / j) τ' (-C) A]
            ring
      _ = ((-1 : ℂ) ^ (-C + A) * Complex.exp (-Real.pi * Complex.I * (((C * A : ℤ) : ℂ)))) *
            ψ w := by
            rw [hexp_split]
            simp only [ψ]
            ring
      _ = -ψ w := by rw [hsign0, neg_one_mul]
  have hψ_perτ : ∀ w : ℂ,
      ψ (w + (τ : ℂ)) = -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * w)) * ψ w := by
    intro w
    have harg : (w + (τ : ℂ)) / j = w / j + (D : ℂ) * (τ' : ℂ) + ((-B : ℤ) : ℂ) := by
      rw [hτ'_coe]
      push_cast
      field_simp [hj]
      linear_combination -(τ : ℂ) * hdetC
    have hsign0 := sl2_sign_neg_prod (x := D) (y := -B)
      (not_both_even_of_det (p := A) (q := C) (by linear_combination hdet))
    rw [show (-(D * (-B)) : ℤ) = D * B by ring] at hsign0
    have hquadτ : (C : ℂ) * (w + (τ : ℂ)) ^ 2 / j +
        ((D : ℂ) ^ 2 * (τ' : ℂ) + 2 * (D : ℂ) * (w / j)) =
        (((D * B : ℤ) : ℂ)) + ((τ : ℂ) + 2 * w) + (C : ℂ) * w ^ 2 / j := by
      rw [hτ'_coe]
      push_cast
      field_simp [hj]
      linear_combination (D : ℂ) * (τ : ℂ) * hdetC
    have hexp_split :
        Complex.exp (-Real.pi * Complex.I * (C : ℂ) * (w + (τ : ℂ)) ^ 2 / j) *
          Complex.exp (-Real.pi * Complex.I * ((D : ℂ) ^ 2 * (τ' : ℂ) + 2 * (D : ℂ) * (w / j))) =
        Complex.exp (-Real.pi * Complex.I * (((D * B : ℤ) : ℂ))) *
          Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * w)) *
          Complex.exp (-Real.pi * Complex.I * (C : ℂ) * w ^ 2 / j) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      exact congr_arg Complex.exp (by linear_combination -(Real.pi : ℂ) * Complex.I * hquadτ)
    have hθ_step := hθ_per (w / j) τ' D (-B)
    calc
      ψ (w + (τ : ℂ)) = Complex.exp (-Real.pi * Complex.I * (C : ℂ) * (w + (τ : ℂ)) ^ 2 / j) *
          θ₁ (w / j + (D : ℂ) * (τ' : ℂ) + ((-B : ℤ) : ℂ)) τ' := by simp only [ψ, harg]
      _ = Complex.exp (-Real.pi * Complex.I * (C : ℂ) * (w + (τ : ℂ)) ^ 2 / j) *
            ((-1 : ℂ) ^ (D + -B) * Complex.exp (-Real.pi * Complex.I *
              ((D : ℂ) ^ 2 * (τ' : ℂ) + 2 * (D : ℂ) * (w / j))) * θ₁ (w / j) τ') := by rw [hθ_step]
      _ = (-1 : ℂ) ^ (D + -B) * (Complex.exp (-Real.pi * Complex.I * (C : ℂ) *
            (w + (τ : ℂ)) ^ 2 / j) * Complex.exp (-Real.pi * Complex.I *
              ((D : ℂ) ^ 2 * (τ' : ℂ) + 2 * (D : ℂ) * (w / j)))) * θ₁ (w / j) τ' := by ring
      _ = ((-1 : ℂ) ^ (D + -B) * Complex.exp (-Real.pi * Complex.I * (((D * B : ℤ) : ℂ)))) *
            Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * w)) * ψ w := by
            rw [hexp_split]
            simp only [ψ]
            ring
      _ = -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * w)) * ψ w := by
            rw [hsign0]
            ring
  have hθ0_τ' : θ₁ 0 τ' = 0 := by
    have h0 := hθ_odd 0 τ'
    rw [neg_zero] at h0
    linear_combination h0 / 2
  have hψ_deriv0 : deriv ψ 0 = deriv (fun u : ℂ ↦ θ₁ u τ') 0 / j := by
    set e : ℂ → ℂ := fun w ↦ Complex.exp (-Real.pi * Complex.I * (C : ℂ) * w ^ 2 / j)
    have he_diff : DifferentiableAt ℂ e 0 := by
      unfold e
      fun_prop
    have he0 : e 0 = 1 := by simp [e]
    have hθ_comp : HasDerivAt (fun w : ℂ ↦ θ₁ (w / j) τ')
        (deriv (fun u : ℂ ↦ θ₁ u τ') 0 * (1 / j)) 0 := by
      have hd1 : HasDerivAt (fun u : ℂ ↦ θ₁ u τ') (deriv (fun u : ℂ ↦ θ₁ u τ') 0) (0 / j) := by
        rw [zero_div]
        exact (hθ_holo τ' 0).hasDerivAt
      exact hd1.comp 0 ((hasDerivAt_id (0 : ℂ)).div_const j)
    have hval : deriv ψ 0 = deriv e 0 * θ₁ (0 / j) τ' + e 0 *
        (deriv (fun u : ℂ ↦ θ₁ u τ') 0 * (1 / j)) := (he_diff.hasDerivAt.mul hθ_comp).deriv
    rw [zero_div, hθ0_τ', mul_zero, zero_add, he0, one_mul, mul_one_div] at hval
    exact hval
  have hd0_ne : deriv (fun u : ℂ ↦ θ₁ u τ) 0 ≠ 0 :=
    deriv_theta_zero_ne_zero θ₁ hθ_holo hθ_odd hθ_per hθ_zero τ
  have hd'_ne : deriv (fun u : ℂ ↦ θ₁ u τ') 0 ≠ 0 :=
    deriv_theta_zero_ne_zero θ₁ hθ_holo hθ_odd hθ_per hθ_zero τ'
  set R : ℂ := deriv (fun u : ℂ ↦ θ₁ u τ') 0 / (j * deriv (fun u : ℂ ↦ θ₁ u τ) 0)
  have hR_ne : R ≠ 0 := div_ne_zero hd'_ne (mul_ne_zero hj hd0_ne)
  have hR_deriv : deriv (fun u : ℂ ↦ θ₁ u τ') 0 = R * j * deriv (fun u : ℂ ↦ θ₁ u τ) 0 := by
    simp only [R]
    field_simp [hj, hd0_ne]
  refine ⟨hj, hR_ne, hR_deriv, fun w ↦ ?_⟩
  have hψ_ref := eq_const_mul_refTheta₁ hψ_diff hψ_odd hψ_per1 hψ_perτ w
  have hθ_ref := theta_eq_scaled_refTheta₁ θ₁ hθ_holo hθ_odd hθ_per w τ
  have hψ_eq_R : ψ w = R * θ₁ w τ := by
    rw [hψ_ref, hθ_ref, hψ_deriv0]
    simp only [R]
    field_simp [hj, hd0_ne]
  have hexp_cancel :
      Complex.exp (Real.pi * Complex.I * (C : ℂ) * w ^ 2 / j) * ψ w = θ₁ (w / j) τ' := by
    simp only [ψ, ← mul_assoc, ← Complex.exp_add]
    have hsum : Real.pi * Complex.I * (C : ℂ) * w ^ 2 / j +
        -Real.pi * Complex.I * (C : ℂ) * w ^ 2 / j = 0 := by ring
    rw [hsum, Complex.exp_zero, one_mul]
  rw [← hexp_cancel, hψ_eq_R]
  ring

/-- Right `SL(2, ℤ)`-equivariance of Kato's `c`-smoothed Siegel unit. -/
theorem katoSiegelUnit_smul_sl2 (θ₁ : ℂ → ℍ → ℂ)
    (hθ_holo : ∀ τ : ℍ, Differentiable ℂ (fun z : ℂ ↦ θ₁ z τ))
    (hθ_odd : ∀ (z : ℂ) (τ : ℍ), θ₁ (-z) τ = -θ₁ z τ)
    (hθ_per : ∀ (z : ℂ) (τ : ℍ) (u v : ℤ),
      θ₁ (z + (u : ℂ) * (τ : ℂ) + (v : ℂ)) τ =
        (-1 : ℂ) ^ (u + v) *
          Complex.exp (-Real.pi * Complex.I * ((u : ℂ) ^ 2 * (τ : ℂ) + 2 * (u : ℂ) * z)) *
          θ₁ z τ)
    (hθ_zero : ∀ (z : ℂ) (τ : ℍ), θ₁ z τ = 0 ↔ ∃ u v : ℤ, z = (u : ℂ) * (τ : ℂ) + (v : ℂ))
    (L c : ℕ) (a b : ℤ) (γ : SL(2, ℤ)) (τ : ℍ)
    (hL : 2 ≤ L) (hc : Nat.Coprime c (6 * L)) (_hab : ¬ ((L : ℤ) ∣ a ∧ (L : ℤ) ∣ b)) :
    katoSiegelUnit θ₁ L c a b (γ • τ) =
      katoSiegelUnit θ₁ L c (a * γ.1 0 0 + b * γ.1 1 0) (a * γ.1 0 1 + b * γ.1 1 1) τ := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc1 : 1 ≤ c := one_le_of_coprime_six_mul hL hc
  have hc2_ge : 1 ≤ c ^ 2 := by nlinarith
  have hm_eq : 12 * ((c ^ 2 - 1) / 12) = c ^ 2 - 1 :=
    Nat.mul_div_cancel' (twelve_dvd_sq_sub_one hc.coprime_mul_right_right)
  obtain ⟨hj, hR, hderiv_eq, hθ_tr⟩ :=
    theta_sl2_transform θ₁ hθ_holo hθ_odd hθ_per hθ_zero γ τ
  set j : ℂ := (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)
  set R : ℂ := deriv (fun u : ℂ ↦ θ₁ u (γ • τ)) 0 / (j * deriv (fun u : ℂ ↦ θ₁ u τ) 0)
  set a' : ℤ := a * γ.1 0 0 + b * γ.1 1 0
  set b' : ℤ := a * γ.1 0 1 + b * γ.1 1 1
  set z : ℂ := ((a' : ℂ) * (τ : ℂ) + (b' : ℂ)) / (L : ℂ)
  have hw_eq : (((a : ℂ) * ((γ • τ : ℍ) : ℂ) + (b : ℂ)) / (L : ℂ)) = z / j := by
    have hsmul : ((γ • τ : ℍ) : ℂ) = ((γ.1 0 0 : ℂ) * (τ : ℂ) + (γ.1 0 1 : ℂ)) / j := by
      simpa [j] using UpperHalfPlane.coe_specialLinearGroup_apply γ τ
    rw [hsmul]
    simp only [z, a', b']
    push_cast
    field_simp [hj, hL0]
    ring
  have hcw_eq : (c : ℂ) * (z / j) = ((c : ℂ) * z) / j := (mul_div_assoc (c : ℂ) z j).symm
  have hdisc_pow : (CuspForm.discriminant (γ • τ)) ^ ((c ^ 2 - 1) / 12) =
      j ^ (c ^ 2 - 1) * (CuspForm.discriminant τ) ^ ((c ^ 2 - 1) / 12) := by
    rw [discriminant_smul_sl2 γ τ, mul_pow, ← pow_mul, hm_eq]
  set E : ℂ := Complex.exp (Real.pi * Complex.I * (γ.1 1 0 : ℂ) * ((c : ℂ) * z) ^ 2 / j)
  have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
  have hnum_tr : θ₁ (z / j) (γ • τ) ^ (c ^ 2) = R ^ (c ^ 2) * E * θ₁ z τ ^ (c ^ 2) := by
    rw [hθ_tr z, mul_pow, mul_pow, ← Complex.exp_nat_mul]
    have hexp_eq : ↑(c ^ 2) * (Real.pi * Complex.I * (γ.1 1 0 : ℂ) * z ^ 2 / j) =
        Real.pi * Complex.I * (γ.1 1 0 : ℂ) * ((c : ℂ) * z) ^ 2 / j := by
      push_cast
      ring
    rw [hexp_eq]
  have hden_tr : θ₁ (((c : ℂ) * z) / j) (γ • τ) *
      deriv (fun w : ℂ ↦ θ₁ w (γ • τ)) 0 ^ (c ^ 2 - 1) =
      (R ^ (c ^ 2) * E * j ^ (c ^ 2 - 1)) *
        (θ₁ ((c : ℂ) * z) τ * deriv (fun w : ℂ ↦ θ₁ w τ) 0 ^ (c ^ 2 - 1)) := by
    rw [hθ_tr ((c : ℂ) * z), hderiv_eq]
    change (R * E * θ₁ ((c : ℂ) * z) τ) *
        ((R * j * deriv (fun w : ℂ ↦ θ₁ w τ) 0) ^ (c ^ 2 - 1)) = _
    rw [mul_pow, mul_pow]
    have hR_pow : R * R ^ (c ^ 2 - 1) = R ^ (c ^ 2) := by
      rw [← pow_succ', Nat.sub_add_cancel hc2_ge]
    calc
      (R * E * θ₁ ((c : ℂ) * z) τ) * (R ^ (c ^ 2 - 1) * j ^ (c ^ 2 - 1) *
          deriv (fun w : ℂ ↦ θ₁ w τ) 0 ^ (c ^ 2 - 1))
        = ((R * R ^ (c ^ 2 - 1)) * E * j ^ (c ^ 2 - 1)) *
            (θ₁ ((c : ℂ) * z) τ * deriv (fun w : ℂ ↦ θ₁ w τ) 0 ^ (c ^ 2 - 1)) := by ring
      _ = (R ^ (c ^ 2) * E * j ^ (c ^ 2 - 1)) *
            (θ₁ ((c : ℂ) * z) τ * deriv (fun w : ℂ ↦ θ₁ w τ) 0 ^ (c ^ 2 - 1)) := by
            rw [hR_pow]
  have hREj_ne : R ^ (c ^ 2) * E * j ^ (c ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hR) hE_ne) (pow_ne_zero _ hj)
  dsimp only [katoSiegelUnit]
  change (CuspForm.discriminant (γ • τ)) ^ ((c ^ 2 - 1) / 12) * _ *
      (θ₁ (((a : ℂ) * ((γ • τ : ℍ) : ℂ) + (b : ℂ)) / (L : ℂ)) (γ • τ) ^ (c ^ 2) /
        (θ₁ ((c : ℂ) * (((a : ℂ) * ((γ • τ : ℍ) : ℂ) + (b : ℂ)) / (L : ℂ))) (γ • τ) * _)) =
    _ * _ * (θ₁ z τ ^ (c ^ 2) / (θ₁ ((c : ℂ) * z) τ * _))
  rw [hw_eq, hcw_eq, hdisc_pow, hnum_tr, hden_tr]
  set A₀ : ℂ := (CuspForm.discriminant τ) ^ ((c ^ 2 - 1) / 12)
  set P₀ : ℂ := (2 * Real.pi : ℂ) ^ (c ^ 2 - 1)
  set N₀ : ℂ := θ₁ z τ ^ (c ^ 2)
  set M₀ : ℂ := θ₁ ((c : ℂ) * z) τ * deriv (fun w : ℂ ↦ θ₁ w τ) 0 ^ (c ^ 2 - 1)
  calc
    j ^ (c ^ 2 - 1) * A₀ * P₀ *
        (R ^ (c ^ 2) * E * N₀ / (R ^ (c ^ 2) * E * j ^ (c ^ 2 - 1) * M₀))
      = A₀ * P₀ *
          ((R ^ (c ^ 2) * E * j ^ (c ^ 2 - 1)) * N₀ /
            ((R ^ (c ^ 2) * E * j ^ (c ^ 2 - 1)) * M₀)) := by
          rw [← mul_div_assoc]
          ring
    _ = A₀ * P₀ * (N₀ / M₀) := by rw [mul_div_mul_left N₀ M₀ hREj_ne]

/-- `Γ₁(L)`-invariance of Kato's `c`-smoothed Siegel unit `${}_c g_{0, 1/L}$`. -/
theorem katoSiegelUnit_gamma1_invariant (θ₁ : ℂ → ℍ → ℂ)
    (hθ_holo : ∀ τ : ℍ, Differentiable ℂ (fun z : ℂ ↦ θ₁ z τ))
    (hθ_odd : ∀ (z : ℂ) (τ : ℍ), θ₁ (-z) τ = -θ₁ z τ)
    (hθ_per : ∀ (z : ℂ) (τ : ℍ) (u v : ℤ),
      θ₁ (z + (u : ℂ) * (τ : ℂ) + (v : ℂ)) τ =
        (-1 : ℂ) ^ (u + v) *
          Complex.exp (-Real.pi * Complex.I * ((u : ℂ) ^ 2 * (τ : ℂ) + 2 * (u : ℂ) * z)) *
          θ₁ z τ)
    (hθ_zero : ∀ (z : ℂ) (τ : ℍ), θ₁ z τ = 0 ↔ ∃ u v : ℤ, z = (u : ℂ) * (τ : ℂ) + (v : ℂ))
    (L c : ℕ) (γ : SL(2, ℤ)) (τ : ℍ)
    (hL : 2 ≤ L) (hc : Nat.Coprime c (6 * L))
    (hγ10 : (L : ℤ) ∣ γ.1 1 0) (hγ11 : (L : ℤ) ∣ (γ.1 1 1 - 1)) :
    katoSiegelUnit θ₁ L c 0 1 (γ • τ) = katoSiegelUnit θ₁ L c 0 1 τ := by
  have hab01 : ¬ ((L : ℤ) ∣ (0 : ℤ) ∧ (L : ℤ) ∣ (1 : ℤ)) := by
    rintro ⟨_, hd1⟩
    have hle : (L : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hd1
    omega
  rw [katoSiegelUnit_smul_sl2 θ₁ hθ_holo hθ_odd hθ_per hθ_zero L c 0 1 γ τ hL hc hab01]
  rcases hγ10 with ⟨u, hu⟩
  rcases hγ11 with ⟨v, hv⟩
  have ha_eq : (0 : ℤ) * γ.1 0 0 + 1 * γ.1 1 0 = 0 + (L : ℤ) * u := by omega
  have hb_eq : (0 : ℤ) * γ.1 0 1 + 1 * γ.1 1 1 = 1 + (L : ℤ) * v := by omega
  rw [ha_eq, hb_eq]
  exact katoSiegelUnit_add_period θ₁ hθ_per L c 0 1 u v τ hL hc hab01

/-! ### 6. Cusp Asymptotics at `UpperHalfPlane.atImInfty` and Main Level-Invariance Theorem -/

private theorem katoSiegelUnit_eq_refTheta₁ (θ₁ : ℂ → ℍ → ℂ)
    (hθ_holo : ∀ τ : ℍ, Differentiable ℂ (fun z : ℂ ↦ θ₁ z τ))
    (hθ_odd : ∀ (z : ℂ) (τ : ℍ), θ₁ (-z) τ = -θ₁ z τ)
    (hθ_per : ∀ (z : ℂ) (τ : ℍ) (u v : ℤ), θ₁ (z + (u : ℂ) * (τ : ℂ) + (v : ℂ)) τ =
      (-1 : ℂ) ^ (u + v) * Complex.exp (-Real.pi * Complex.I * ((u : ℂ) ^ 2 * (τ : ℂ) +
        2 * (u : ℂ) * z)) * θ₁ z τ)
    (hθ_zero : ∀ (z : ℂ) (τ : ℍ), θ₁ z τ = 0 ↔ ∃ u v : ℤ, z = (u : ℂ) * (τ : ℂ) + (v : ℂ))
    (L c : ℕ) (a b : ℤ) (τ : ℍ) (hL : 2 ≤ L) (hc : Nat.Coprime c (6 * L)) :
    katoSiegelUnit θ₁ L c a b τ = katoSiegelUnit refTheta₁ L c a b τ := by
  have hc1 : 1 ≤ c := one_le_of_coprime_six_mul hL hc
  have hc2_ge : 1 ≤ c ^ 2 := by nlinarith
  have hd0_ne := deriv_theta_zero_ne_zero θ₁ hθ_holo hθ_odd hθ_per hθ_zero τ
  have hdr_ne := deriv_refTheta₁_zero_ne_zero τ
  set K : ℂ := deriv (fun w : ℂ ↦ θ₁ w τ) 0 / deriv (fun w : ℂ ↦ refTheta₁ w τ) 0
  have hK_ne : K ≠ 0 := div_ne_zero hd0_ne hdr_ne
  have hK_deriv : deriv (fun w : ℂ ↦ θ₁ w τ) 0 = K * deriv (fun w : ℂ ↦ refTheta₁ w τ) 0 :=
    (div_mul_cancel₀ _ hdr_ne).symm
  set z : ℂ := ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (L : ℂ)
  have hz1 : θ₁ z τ = K * refTheta₁ z τ := theta_eq_scaled_refTheta₁ θ₁ hθ_holo hθ_odd hθ_per z τ
  have hz2 : θ₁ ((c : ℂ) * z) τ = K * refTheta₁ ((c : ℂ) * z) τ :=
    theta_eq_scaled_refTheta₁ θ₁ hθ_holo hθ_odd hθ_per ((c : ℂ) * z) τ
  have hK_pow : K * K ^ (c ^ 2 - 1) = K ^ (c ^ 2) := by
    rw [← pow_succ', Nat.sub_add_cancel hc2_ge]
  dsimp only [katoSiegelUnit]
  change _ * _ * (θ₁ z τ ^ (c ^ 2) / (θ₁ ((c : ℂ) * z) τ * _)) =
    _ * _ * (refTheta₁ z τ ^ (c ^ 2) / (refTheta₁ ((c : ℂ) * z) τ * _))
  rw [hz1, hz2, hK_deriv, mul_pow K (refTheta₁ z τ),
    mul_pow K (deriv (fun w : ℂ ↦ refTheta₁ w τ) 0)]
  have hden_reassoc : K * refTheta₁ ((c : ℂ) * z) τ *
      (K ^ (c ^ 2 - 1) * deriv (fun w : ℂ ↦ refTheta₁ w τ) 0 ^ (c ^ 2 - 1)) =
      K ^ (c ^ 2) * (refTheta₁ ((c : ℂ) * z) τ *
        deriv (fun w : ℂ ↦ refTheta₁ w τ) 0 ^ (c ^ 2 - 1)) := by
    rw [← hK_pow]
    ring
  rw [hden_reassoc, mul_div_mul_left _ _ (pow_ne_zero _ hK_ne)]

private theorem discriminant_div_exp_eq_qProd_pow (m : ℕ) (τ : ℍ) :
    (CuspForm.discriminant τ) ^ m / Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ)) =
      (qProd (qOf τ) 1 ^ 24) ^ m := by
  have hdisc : CuspForm.discriminant τ = qOf τ * (qProd (qOf τ) 1) ^ 24 := by
    rw [CuspForm.coe_discriminant, ModularForm.discriminant_eq_q_prod, qProd]
    congr 1
    rw [← (multipliable_qProd (norm_qOf_lt_one τ) 1).tprod_pow 24]
    exact tprod_congr (fun n ↦ by simp [ModularForm.eta_q, qOf])
  have hqpow : qOf τ ^ m = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ)) := by
    rw [qOf_eq_exp, ← Complex.exp_nat_mul]
    exact congr_arg Complex.exp (by ring)
  rw [hdisc, mul_pow, hqpow, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

private theorem tendsto_refTheta₁_const (z : ℂ) :
    Tendsto (fun τ : ℍ ↦ refTheta₁ z τ) UpperHalfPlane.atImInfty (𝓝 (Complex.sin (Real.pi * z))) :=
  by
  have h1 := tendsto_qProd_atImInfty (Complex.exp (2 * Real.pi * Complex.I * z))
  have h2 := tendsto_qProd_atImInfty (Complex.exp (-2 * Real.pi * Complex.I * z))
  have hconst : Tendsto (fun _ : ℍ ↦ Complex.sin (Real.pi * z)) UpperHalfPlane.atImInfty
      (𝓝 (Complex.sin (Real.pi * z))) := tendsto_const_nhds
  simpa [refTheta₁] using hconst.mul (h1.mul h2)

private theorem two_sin_pi_mul_div_ne_zero {L c : ℕ} (hL : 2 ≤ L) (hc : Nat.Coprime c (6 * L)) :
    (2 * Real.sin (Real.pi * (c : ℝ) / (L : ℝ)) : ℂ) ≠ 0 := by
  intro hz
  have hsin0 : (Real.sin (Real.pi * (c : ℝ) / (L : ℝ)) : ℂ) = 0 :=
    (mul_eq_zero.mp hz).resolve_left two_ne_zero
  have hcsin0 : Complex.sin ((Real.pi : ℂ) * (c : ℂ) / (L : ℂ)) = 0 := by
    have hcast : (((Real.pi * (c : ℝ) / (L : ℝ) : ℝ) : ℂ)) =
        (Real.pi : ℂ) * (c : ℂ) / (L : ℂ) := by
      push_cast
      ring
    rw [← hcast, ← Complex.ofReal_sin, hsin0]
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hcsin0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_eq : (c : ℂ) = (L : ℂ) * (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    have hmulL : (Real.pi : ℂ) * (c : ℂ) = (k : ℂ) * (Real.pi : ℂ) * (L : ℂ) :=
      (div_eq_iff hL0).mp hk
    linear_combination hmulL
  have hc_int : (c : ℤ) = (L : ℤ) * k := by exact_mod_cast hc_eq
  have hdvd : (L : ℤ) ∣ (c : ℤ) * 1 := ⟨k, by rw [mul_one, hc_int]⟩
  have hdvd1 : (L : ℤ) ∣ 1 := int_dvd_of_coprime_dvd_mul hc.coprime_mul_left_right hdvd
  have hle : (L : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd1
  omega

/-- Exact cusp limit at `UpperHalfPlane.atImInfty` of Kato's `c`-smoothed Siegel unit
`${}_c g_{0, 1/L}(\tau)$`. -/
theorem tendsto_katoSiegelUnit_atImInfty (θ₁ : ℂ → ℍ → ℂ)
    (hθ_holo : ∀ τ : ℍ, Differentiable ℂ (fun z : ℂ ↦ θ₁ z τ))
    (hθ_odd : ∀ (z : ℂ) (τ : ℍ), θ₁ (-z) τ = -θ₁ z τ)
    (hθ_per : ∀ (z : ℂ) (τ : ℍ) (u v : ℤ),
      θ₁ (z + (u : ℂ) * (τ : ℂ) + (v : ℂ)) τ =
        (-1 : ℂ) ^ (u + v) *
          Complex.exp (-Real.pi * Complex.I * ((u : ℂ) ^ 2 * (τ : ℂ) + 2 * (u : ℂ) * z)) *
          θ₁ z τ)
    (hθ_zero : ∀ (z : ℂ) (τ : ℍ), θ₁ z τ = 0 ↔ ∃ u v : ℤ, z = (u : ℂ) * (τ : ℂ) + (v : ℂ))
    (L c : ℕ) (hL : 2 ≤ L) (hc : Nat.Coprime c (6 * L)) :
    Tendsto
      (fun τ : ℍ ↦
        katoSiegelUnit θ₁ L c 0 1 τ /
          Complex.exp (2 * Real.pi * Complex.I * (((c ^ 2 - 1) / 12 : ℕ) : ℂ) * (τ : ℂ)))
      UpperHalfPlane.atImInfty
      (𝓝 (((2 * Real.sin (Real.pi / (L : ℝ)) : ℂ) ^ (c ^ 2)) /
        (2 * Real.sin (Real.pi * (c : ℝ) / (L : ℝ)) : ℂ))) := by
  have hc1 : 1 ≤ c := one_le_of_coprime_six_mul hL hc
  have hc2_ge : 1 ≤ c ^ 2 := by nlinarith
  set m : ℕ := (c ^ 2 - 1) / 12
  have hfun_eq :
      (fun τ : ℍ ↦
        katoSiegelUnit θ₁ L c 0 1 τ /
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ))) =
      (fun τ : ℍ ↦
        (qProd (qOf τ) 1 ^ 24) ^ m * ((2 * Real.pi : ℂ) ^ (c ^ 2 - 1)) *
          (refTheta₁ ((1 : ℂ) / (L : ℂ)) τ ^ (c ^ 2) /
            (refTheta₁ ((c : ℂ) * ((1 : ℂ) / (L : ℂ))) τ *
              ((Real.pi : ℂ) * (qProd (qOf τ) 1 * qProd (qOf τ) 1)) ^ (c ^ 2 - 1)))) := by
    ext τ
    rw [katoSiegelUnit_eq_refTheta₁ θ₁ hθ_holo hθ_odd hθ_per hθ_zero L c 0 1 τ hL hc]
    unfold katoSiegelUnit
    rw [deriv_refTheta₁_zero_eq τ]
    have hz01 : (((0 : ℤ) : ℂ) * (τ : ℂ) + ((1 : ℤ) : ℂ)) / (L : ℂ) = (1 : ℂ) / (L : ℂ) := by
      simp
    rw [hz01, ← discriminant_div_exp_eq_qProd_pow m τ]
    ring
  rw [hfun_eq]
  have ht_q1 : Tendsto (fun τ : ℍ ↦ (qProd (qOf τ) 1 ^ 24) ^ m) UpperHalfPlane.atImInfty (𝓝 1) := by
    simpa using ((tendsto_qProd_atImInfty 1).pow 24).pow m
  have ht_2pi : Tendsto (fun _ : ℍ ↦ ((2 * Real.pi : ℂ) ^ (c ^ 2 - 1))) UpperHalfPlane.atImInfty
      (𝓝 ((2 * Real.pi : ℂ) ^ (c ^ 2 - 1))) := tendsto_const_nhds
  have ht_num : Tendsto (fun τ : ℍ ↦ refTheta₁ ((1 : ℂ) / (L : ℂ)) τ ^ (c ^ 2))
      UpperHalfPlane.atImInfty (𝓝 ((Real.sin (Real.pi / (L : ℝ)) : ℂ) ^ (c ^ 2))) := by
    have hsin_eq : Complex.sin ((Real.pi : ℂ) * ((1 : ℂ) / (L : ℂ))) =
        (Real.sin (Real.pi / (L : ℝ)) : ℂ) := by
      rw [Complex.ofReal_sin]
      congr 1
      push_cast
      ring
    rw [← hsin_eq]
    exact (tendsto_refTheta₁_const ((1 : ℂ) / (L : ℂ))).pow (c ^ 2)
  have ht_den1 : Tendsto (fun τ : ℍ ↦ refTheta₁ ((c : ℂ) * ((1 : ℂ) / (L : ℂ))) τ)
      UpperHalfPlane.atImInfty (𝓝 (Real.sin (Real.pi * (c : ℝ) / (L : ℝ)) : ℂ)) := by
    have hsin_eq : Complex.sin ((Real.pi : ℂ) * ((c : ℂ) * ((1 : ℂ) / (L : ℂ)))) =
        (Real.sin (Real.pi * (c : ℝ) / (L : ℝ)) : ℂ) := by
      rw [Complex.ofReal_sin]
      congr 1
      push_cast
      ring
    rw [← hsin_eq]
    exact tendsto_refTheta₁_const ((c : ℂ) * ((1 : ℂ) / (L : ℂ)))
  have ht_den2 : Tendsto
      (fun τ : ℍ ↦ ((Real.pi : ℂ) * (qProd (qOf τ) 1 * qProd (qOf τ) 1)) ^ (c ^ 2 - 1))
      UpperHalfPlane.atImInfty (𝓝 ((Real.pi : ℂ) ^ (c ^ 2 - 1))) := by
    have hpi_const : Tendsto (fun _ : ℍ ↦ (Real.pi : ℂ)) UpperHalfPlane.atImInfty
        (𝓝 (Real.pi : ℂ)) := tendsto_const_nhds
    have hbase : Tendsto (fun τ : ℍ ↦ (Real.pi : ℂ) * (qProd (qOf τ) 1 * qProd (qOf τ) 1))
        UpperHalfPlane.atImInfty (𝓝 (Real.pi : ℂ)) := by
      simpa using hpi_const.mul ((tendsto_qProd_atImInfty 1).mul (tendsto_qProd_atImInfty 1))
    exact hbase.pow (c ^ 2 - 1)
  have hpi_ne : (Real.pi : ℂ) ^ (c ^ 2 - 1) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hsin_c_ne : (Real.sin (Real.pi * (c : ℝ) / (L : ℝ)) : ℂ) ≠ 0 :=
    right_ne_zero_of_mul (two_sin_pi_mul_div_ne_zero hL hc)
  have hden_lim_ne :
      (Real.sin (Real.pi * (c : ℝ) / (L : ℝ)) : ℂ) * (Real.pi : ℂ) ^ (c ^ 2 - 1) ≠ 0 :=
    mul_ne_zero hsin_c_ne hpi_ne
  have ht_all :=
    (ht_q1.mul ht_2pi).mul (ht_num.div (ht_den1.mul ht_den2) hden_lim_ne)
  have hlim_eq :
      (1 : ℂ) * ((2 * Real.pi : ℂ) ^ (c ^ 2 - 1)) *
        ((Real.sin (Real.pi / (L : ℝ)) : ℂ) ^ (c ^ 2) /
          ((Real.sin (Real.pi * (c : ℝ) / (L : ℝ)) : ℂ) * (Real.pi : ℂ) ^ (c ^ 2 - 1))) =
      (((2 * Real.sin (Real.pi / (L : ℝ)) : ℂ) ^ (c ^ 2)) /
        (2 * Real.sin (Real.pi * (c : ℝ) / (L : ℝ)) : ℂ)) := by
    have h2_pow : (2 : ℂ) ^ (c ^ 2) = (2 : ℂ) ^ (c ^ 2 - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hc2_ge]
    rw [mul_pow (2 : ℂ) (Real.pi : ℂ), mul_pow (2 : ℂ) (Real.sin (Real.pi / (L : ℝ)) : ℂ), h2_pow]
    field_simp [hsin_c_ne, hpi_ne]
  rwa [hlim_eq] at ht_all

/-- **SiegelUnitInvariance Main Theorem**: existence of Kato's `c`-smoothed Siegel unit
`${}_c g_{a/L, b/L}(\tau)$` satisfying the normalized Klein–Jacobi–Siegel elliptic theta formula,
nonvanishing on `ℍ`, `(ℤL)²`-periodicity, right `SL(2, ℤ)`-equivariance, `Γ₁(L)`-invariance of
`${}_c g_{0, 1/L}$`, and exact `UpperHalfPlane.atImInfty` cusp limit. -/
theorem exists_smoothed_siegelUnit_levelInvariant (θ₁ : ℂ → ℍ → ℂ)
    (hθ_holo : ∀ τ : ℍ, Differentiable ℂ (fun z : ℂ ↦ θ₁ z τ))
    (hθ_odd : ∀ (z : ℂ) (τ : ℍ), θ₁ (-z) τ = -θ₁ z τ)
    (hθ_per : ∀ (z : ℂ) (τ : ℍ) (u v : ℤ),
      θ₁ (z + (u : ℂ) * (τ : ℂ) + (v : ℂ)) τ =
        (-1 : ℂ) ^ (u + v) *
          Complex.exp (-Real.pi * Complex.I * ((u : ℂ) ^ 2 * (τ : ℂ) + 2 * (u : ℂ) * z)) *
          θ₁ z τ)
    (hθ_zero : ∀ (z : ℂ) (τ : ℍ), θ₁ z τ = 0 ↔ ∃ u v : ℤ, z = (u : ℂ) * (τ : ℂ) + (v : ℂ)) :
    ∃ siegelUnit : ℕ → ℕ → ℤ → ℤ → ℍ → ℂ,
      (∀ (L c : ℕ) (a b : ℤ) (τ : ℍ), 2 ≤ L → Nat.Coprime c (6 * L) →
        ¬ ((L : ℤ) ∣ a ∧ (L : ℤ) ∣ b) →
          siegelUnit L c a b τ =
            (CuspForm.discriminant τ) ^ ((c ^ 2 - 1) / 12) * ((2 * Real.pi : ℂ) ^ (c ^ 2 - 1)) *
              (θ₁ (((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (L : ℂ)) τ ^ (c ^ 2) /
                (θ₁ ((c : ℂ) * (((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (L : ℂ))) τ *
                  deriv (fun w : ℂ ↦ θ₁ w τ) 0 ^ (c ^ 2 - 1)))) ∧
      (∀ (L c : ℕ) (a b : ℤ) (τ : ℍ), 2 ≤ L → Nat.Coprime c (6 * L) →
        ¬ ((L : ℤ) ∣ a ∧ (L : ℤ) ∣ b) → siegelUnit L c a b τ ≠ 0) ∧
      (∀ (L c : ℕ) (a b u v : ℤ) (τ : ℍ), 2 ≤ L → Nat.Coprime c (6 * L) →
        ¬ ((L : ℤ) ∣ a ∧ (L : ℤ) ∣ b) →
          siegelUnit L c (a + (L : ℤ) * u) (b + (L : ℤ) * v) τ = siegelUnit L c a b τ) ∧
      (∀ (L c : ℕ) (a b : ℤ) (γ : SL(2, ℤ)) (τ : ℍ), 2 ≤ L → Nat.Coprime c (6 * L) →
        ¬ ((L : ℤ) ∣ a ∧ (L : ℤ) ∣ b) →
          siegelUnit L c a b (γ • τ) =
            siegelUnit L c (a * γ.1 0 0 + b * γ.1 1 0) (a * γ.1 0 1 + b * γ.1 1 1) τ) ∧
      (∀ (L c : ℕ) (γ : SL(2, ℤ)) (τ : ℍ), 2 ≤ L → Nat.Coprime c (6 * L) →
        (L : ℤ) ∣ γ.1 1 0 → (L : ℤ) ∣ (γ.1 1 1 - 1) →
          siegelUnit L c 0 1 (γ • τ) = siegelUnit L c 0 1 τ) ∧
      (∀ (L c : ℕ), 2 ≤ L → Nat.Coprime c (6 * L) →
        Filter.Tendsto
          (fun τ : ℍ ↦
            siegelUnit L c 0 1 τ /
              Complex.exp (2 * Real.pi * Complex.I * (((c ^ 2 - 1) / 12 : ℕ) : ℂ) * (τ : ℂ)))
          UpperHalfPlane.atImInfty
          (𝓝 (((2 * Real.sin (Real.pi / (L : ℝ)) : ℂ) ^ (c ^ 2)) /
            (2 * Real.sin (Real.pi * (c : ℝ) / (L : ℝ)) : ℂ)))) :=
  ⟨katoSiegelUnit θ₁,
    fun _ _ _ _ _ _ _ _ ↦ rfl,
    katoSiegelUnit_ne_zero θ₁ hθ_holo hθ_odd hθ_per hθ_zero,
    katoSiegelUnit_add_period θ₁ hθ_per,
    katoSiegelUnit_smul_sl2 θ₁ hθ_holo hθ_odd hθ_per hθ_zero,
    katoSiegelUnit_gamma1_invariant θ₁ hθ_holo hθ_odd hθ_per hθ_zero,
    tendsto_katoSiegelUnit_atImInfty θ₁ hθ_holo hθ_odd hθ_per hθ_zero⟩

end PaperLib.NumberTheory.EulerSystems.Kato.SiegelUnitInvariance
