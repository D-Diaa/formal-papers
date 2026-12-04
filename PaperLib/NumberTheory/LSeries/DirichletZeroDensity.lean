/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Analytic.LargeSieve.Inequality
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.ClassFieldHecke.DirichletZeroDetection
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroDetection
import PaperLib.NumberTheory.Sieve.ContinuousLargeSieve
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Varying-Modulus Zero-Density Count for Primitive Dirichlet $L$-Functions

This module establishes varying-modulus zero-density exceptional-set bounds for primitive
Dirichlet $L$-functions `DirichletCharacter.LFunction χ` across moduli `2 ≤ q ≤ Q`, proved
under standard Lean axioms:

- **Zero-free box predicate and exceptional family**: `PaperLib.DirichletCharacter.HasNoZeroInBox`
  asserts `χ.LFunction ρ ≠ 0` on the closed rectangle `[σ, 1] × [-H, H]`, and
  `PaperLib.DirichletCharacter.exceptionalPrimChars Q σ H` collects all primitive Dirichlet
  characters of modulus `2 ≤ q ≤ Q` admitting a zero in `[σ, 1] × [-H, H]`.
- **Dyadic large-values inequality**: combining Taylor real-part decoupling of `n^{-ρ}` on dyadic
  blocks `(M, 2M]` with Gallagher's one-dimensional Sobolev inequality and the continuous
  multiplicative large sieve yields the explicit large-values bound
  `PaperLib.DirichletCharacter.card_primChars_dyadic_large_values_le`.
- **Uniform and `O((H + 1)^{1 + ε} Q^ε)` exceptional-set bounds**: combining the Type-I
  Mellin–mollifier zero detector with dyadic decomposition gives the uniform power-saving
  estimate `PaperLib.DirichletCharacter.exists_card_exceptionalPrimChars_rpow_uniform_le` for all
  `Q ≥ 2`, `0 < η ≤ 1 / 8`, and `H ≥ 0`, the general-height bound
  `PaperLib.DirichletCharacter.exists_card_exceptionalPrimChars_le`, and the polylogarithmic-height
  bound `PaperLib.DirichletCharacter.exists_card_exceptionalPrimChars_polylog_height_le`.

## Main definitions

- `PaperLib.DirichletCharacter.HasNoZeroInBox`: zero-free rectangle `[σ, 1] × [-H, H]` for
  `χ.LFunction`.
- `PaperLib.DirichletCharacter.exceptionalPrimChars`: finset of primitive Dirichlet characters
  of modulus `2 ≤ q ≤ Q` failing `HasNoZeroInBox`.

## Main results

- `PaperLib.DirichletCharacter.hasNoZeroInBox_iff`,
  `PaperLib.DirichletCharacter.hasNoZeroInBox_one`,
  `PaperLib.DirichletCharacter.HasNoZeroInBox.mono`: basic API and boundary nonvanishing on
  `Re s = 1`.
- `PaperLib.DirichletCharacter.mem_exceptionalPrimChars`,
  `PaperLib.DirichletCharacter.mk_mem_exceptionalPrimChars`,
  `PaperLib.DirichletCharacter.exceptionalPrimChars_mono`,
  `PaperLib.DirichletCharacter.exceptionalPrimChars_of_le_one`,
  `PaperLib.DirichletCharacter.exceptionalPrimChars_re_one`: membership, monotonicity, and
  boundary vanishing of `exceptionalPrimChars`.
- `PaperLib.DirichletCharacter.card_primChars_dyadic_large_values_le`: explicit dyadic
  large-values bound for primitive Dirichlet polynomials.
- `PaperLib.DirichletCharacter.exists_card_exceptionalPrimChars_rpow_uniform_le`: uniform
  zero-density bound in `(Q, η, H)` for `Q ≥ 2`, `0 < η ≤ 1 / 8`, and `H ≥ 0`.
- `PaperLib.DirichletCharacter.exists_card_exceptionalPrimChars_le`: for every `ε > 0`, there
  exist `η ∈ (0, 1 / 8]` and `C > 0` such that for all `Q ≥ 2` and `H ≥ 0`,
  `#(exceptionalPrimChars Q (1 - η) H) ≤ C * (H + 1) ^ (1 + ε) * Q ^ ε`.
- `PaperLib.DirichletCharacter.exists_card_exceptionalPrimChars_polylog_height_le`: specialization
  to polynomial-in-`log Q` height bounds `0 ≤ H ≤ A * (1 + Real.log Q) ^ B`, giving
  `#(exceptionalPrimChars Q (1 - η) H) ≤ C * Q ^ ε`.

## References

- E. Bombieri, *On the large sieve*, Mathematika 12 (1965), 201–225,
  `doi:10.1112/s0025579300005313`.
- H. Davenport, *Multiplicative Number Theory*, 2nd ed., Graduate Texts in Mathematics 74,
  Springer-Verlag, New York, 1980, `doi:10.1007/978-1-4757-5927-3`.
- H. L. Montgomery, *Topics in Multiplicative Number Theory*, Lecture Notes in Mathematics 227,
  Springer-Verlag, Berlin, 1971, `doi:10.1007/bfb0060851`.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*, Cambridge
  Studies in Advanced Mathematics 97, Cambridge University Press, 2006,
  `doi:10.1017/cbo9780511618314`.
-/

public noncomputable section

open Complex Real Filter MeasureTheory Finset LargeSieve RiemannZeta
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius DirichletCharacter

namespace PaperLib.DirichletCharacter

open _root_.DirichletCharacter

/-! ### 1. Zero-Free Box Predicate and Exceptional Character Family -/

/-- A Dirichlet character `χ` has no zeros in the closed rectangle `[σ, 1] × [-H, H]`. -/
def HasNoZeroInBox {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ H : ℝ) : Prop :=
  ∀ ρ : ℂ, σ ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ H → χ.LFunction ρ ≠ 0

/-- Unfolding characterization of `PaperLib.DirichletCharacter.HasNoZeroInBox`. -/
theorem hasNoZeroInBox_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ H : ℝ) :
    HasNoZeroInBox χ σ H ↔
      ∀ ρ : ℂ, σ ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ H → χ.LFunction ρ ≠ 0 :=
  Iff.rfl

/-- Every nonprincipal Dirichlet character has no zeros on the closed boundary line `Re s = 1`. -/
theorem hasNoZeroInBox_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (H : ℝ) : HasNoZeroInBox χ 1 H := fun _ h1 _ _ ↦
  _root_.DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h1

/-- Monotonicity of `HasNoZeroInBox` under shrinking the rectangle. -/
theorem HasNoZeroInBox.mono {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {σ₁ σ₂ H₁ H₂ : ℝ}
    (h : HasNoZeroInBox χ σ₁ H₁) (hσ : σ₁ ≤ σ₂) (hH : H₂ ≤ H₁) :
    HasNoZeroInBox χ σ₂ H₂ := fun ρ hlo hhi him ↦
  h ρ (hσ.trans hlo) hhi (him.trans hH)

/-- The finite set of primitive Dirichlet characters `χ` of modulus `2 ≤ q ≤ Q` that admit a zero
in the rectangle `[σ, 1] × [-H, H]`. -/
def exceptionalPrimChars (Q : ℕ) (σ H : ℝ) : Finset (Σ q : ℕ, DirichletCharacter ℂ q) := by
  classical
  exact ((Finset.Icc 2 Q).sigma fun q ↦
    (Finset.univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive).filter
      fun p ↦ ∀ [NeZero p.1], ¬ HasNoZeroInBox p.2 σ H

/-- Membership characterization of `PaperLib.DirichletCharacter.exceptionalPrimChars`. -/
theorem mem_exceptionalPrimChars {Q : ℕ} {σ H : ℝ} {p : Σ q : ℕ, DirichletCharacter ℂ q} :
    p ∈ exceptionalPrimChars Q σ H ↔
      2 ≤ p.1 ∧ p.1 ≤ Q ∧ p.2.IsPrimitive ∧ ∀ [NeZero p.1], ¬ HasNoZeroInBox p.2 σ H := by
  classical
  simp [exceptionalPrimChars, and_assoc]

/-- Membership characterization of `PaperLib.DirichletCharacter.exceptionalPrimChars` for a sigma
pair `⟨q, χ⟩` with `[NeZero q]`. -/
theorem mk_mem_exceptionalPrimChars {Q q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {σ H : ℝ} :
    (⟨q, χ⟩ : Σ m : ℕ, DirichletCharacter ℂ m) ∈ exceptionalPrimChars Q σ H ↔
      2 ≤ q ∧ q ≤ Q ∧ χ.IsPrimitive ∧ ¬ HasNoZeroInBox χ σ H := by
  rw [mem_exceptionalPrimChars]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, @fun _ ↦ h4⟩⟩

/-- Monotonicity of `exceptionalPrimChars` under enlarging the modulus bound and rectangle. -/
theorem exceptionalPrimChars_mono {Q₁ Q₂ : ℕ} {σ₁ σ₂ H₁ H₂ : ℝ} (hQ : Q₁ ≤ Q₂)
    (hσ : σ₂ ≤ σ₁) (hH : H₁ ≤ H₂) :
    exceptionalPrimChars Q₁ σ₁ H₁ ⊆ exceptionalPrimChars Q₂ σ₂ H₂ := fun p hp ↦ by
  rw [mem_exceptionalPrimChars] at hp ⊢
  obtain ⟨h2, hle, hprim, hnot⟩ := hp
  exact ⟨h2, hle.trans hQ, hprim, @fun _ hbox ↦ hnot (hbox.mono hσ hH)⟩

/-- For `Q ≤ 1`, the exceptional set of primitive characters is empty. -/
@[simp]
theorem exceptionalPrimChars_of_le_one {Q : ℕ} (hQ : Q ≤ 1) (σ H : ℝ) :
    exceptionalPrimChars Q σ H = ∅ := by
  ext p; simp only [mem_exceptionalPrimChars, Finset.notMem_empty, iff_false]; omega

/-- No nonprincipal primitive character has a zero on `Re s = 1`, so
`exceptionalPrimChars Q 1 H = ∅`. -/
theorem exceptionalPrimChars_re_one (Q : ℕ) (H : ℝ) : exceptionalPrimChars Q 1 H = ∅ := by
  ext p
  simp only [mem_exceptionalPrimChars, Finset.notMem_empty, iff_false]
  rintro ⟨hp2, _, hp_prim, hnot⟩
  have : NeZero p.1 := ⟨by omega⟩
  have hne : p.2 ≠ 1 := fun h1 ↦ by
    have hc := (isPrimitive_def p.2).mp hp_prim; rw [h1, conductor_one] at hc; omega
  exact hnot (hasNoZeroInBox_one hne H)

example (H : ℝ) :
    ∃ χ : DirichletCharacter ℂ 3, χ ≠ 1 ∧ χ.IsPrimitive ∧ HasNoZeroInBox χ 1 H := by
  have hcard : Nat.card (DirichletCharacter ℂ 3) = 2 := by
    rw [_root_.DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]; decide
  have : Nontrivial (DirichletCharacter ℂ 3) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; omega)
  obtain ⟨χ, hχ⟩ := exists_ne (1 : DirichletCharacter ℂ 3)
  have hc_ne1 : χ.conductor ≠ 1 := fun h1 ↦ hχ (by
    have hfac := χ.factorsThrough_conductor; rw [h1] at hfac
    exact (factorsThrough_one_iff χ).mp hfac)
  have hc3 : χ.conductor = 3 :=
    (Nat.prime_three.eq_one_or_self_of_dvd _ χ.conductor_dvd_level).resolve_left hc_ne1
  exact ⟨χ, hχ, (isPrimitive_def χ).mpr hc3, hasNoZeroInBox_one hχ H⟩

/-! ### 2. Taylor Real-Part Decoupling and Dyadic Large-Values Bound -/

/-- Decoupling the real part of `n^{-ρ}` on a dyadic block `(M, 2M]` via the Taylor series of
`(n / M)^{-δ}` (`δ ∈ [0, 1]`). -/
private lemma norm_dyadic_sum_decouple_re {M : ℕ} (hM : 1 ≤ M) {σ δ τ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (c : ℕ → ℂ) :
    ‖∑ n ∈ Finset.Ioc M (2 * M),
        c n * (n : ℂ) ^ (-(((σ + δ : ℝ) : ℂ) + (τ : ℂ) * I))‖ ^ 2 ≤
      2 * ∑' m : ℕ, (2 : ℝ) ^ m *
        ‖dirichletPoly (Finset.Ioc M (2 * M))
          (fun n ↦ c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
            (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ)) τ‖ ^ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set b : ℕ → ℕ → ℂ := fun m n ↦
    c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
      (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ)
  set D : ℕ → ℂ := fun m ↦ dirichletPoly (Finset.Ioc M (2 * M)) (b m) τ
  have hD_eq : ∀ m : ℕ, D m =
      ∑ n ∈ Finset.Ioc M (2 * M), b m n * Complex.exp (-I * Real.log n * τ) := fun m ↦
    dirichletPoly_apply (fun n hn ↦ by rw [Finset.mem_Ioc] at hn; omega) (b m) τ
  have hexp_norm1 : ∀ n : ℕ, ‖Complex.exp (-I * (Real.log (n : ℝ) : ℂ) * (τ : ℂ))‖ = 1 :=
    fun n ↦ by
      rw [show -I * (Real.log (n : ℝ) : ℂ) * (τ : ℂ) =
        (((-(Real.log (n : ℝ) * τ)) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  have hlog_le : ∀ n ∈ Finset.Ioc M (2 * M), |-Real.log ((n : ℝ) / M)| ≤ 1 := fun n hn ↦ by
    rw [Finset.mem_Ioc] at hn
    have hge1 : (1 : ℝ) ≤ (n : ℝ) / M := by
      rw [le_div_iff₀ hM_pos, one_mul]; exact_mod_cast hn.1.le
    have hle2 : (n : ℝ) / M ≤ 2 := by rw [div_le_iff₀ hM_pos]; exact_mod_cast hn.2
    rw [abs_neg, abs_of_nonneg (Real.log_nonneg hge1)]
    exact (Real.log_le_log (by linarith) hle2).trans (by linarith [Real.log_two_lt_d9])
  have hterm : ∀ n ∈ Finset.Ioc M (2 * M),
      c n * (n : ℂ) ^ (-(((σ + δ : ℝ) : ℂ) + (τ : ℂ) * I)) =
        (((M : ℝ) ^ (-δ) : ℝ) : ℂ) *
          ∑' m : ℕ, ((δ ^ m : ℝ) : ℂ) * (b m n * Complex.exp (-I * Real.log n * τ)) := by
    intro n hn; rw [Finset.mem_Ioc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcpow : (n : ℂ) ^ (-(((σ + δ : ℝ) : ℂ) + (τ : ℂ) * I)) =
        (((M : ℝ) ^ (-δ) : ℝ) : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          (Real.exp (-δ * Real.log ((n : ℝ) / M)) : ℂ) * Complex.exp (-I * Real.log n * τ) := by
      rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
        ← Complex.ofReal_log hn_pos.le, Real.rpow_def_of_pos hM_pos, Real.rpow_def_of_pos hn_pos,
        Real.log_div hn_pos.ne' hM_pos.ne']
      simp only [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_ser : (Real.exp (-δ * Real.log ((n : ℝ) / M)) : ℂ) =
        ∑' m : ℕ, ((δ ^ m : ℝ) : ℂ) *
          (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, Complex.ofReal_tsum]
      refine tsum_congr fun m ↦ ?_
      rw [← Complex.ofReal_mul]; congr 1
      rw [show -δ * Real.log ((n : ℝ) / M) = δ * (-Real.log ((n : ℝ) / M)) by ring, mul_pow]
      ring
    rw [hcpow, hexp_ser]
    calc c n * ((((M : ℝ) ^ (-δ) : ℝ) : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
            (∑' m : ℕ, ((δ ^ m : ℝ) : ℂ) *
              (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ)) *
            Complex.exp (-I * Real.log n * τ))
        = (((M : ℝ) ^ (-δ) : ℝ) : ℂ) *
            ((c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (-I * Real.log n * τ)) *
              ∑' m : ℕ, ((δ ^ m : ℝ) : ℂ) *
                (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ)) := by ring
      _ = (((M : ℝ) ^ (-δ) : ℝ) : ℂ) *
            ∑' m : ℕ, ((δ ^ m : ℝ) : ℂ) * (b m n * Complex.exp (-I * Real.log n * τ)) := by
          rw [← tsum_mul_left]; congr 1; exact tsum_congr fun m ↦ by dsimp only [b]; ring
  set C₀ : ℝ := ∑ n ∈ Finset.Ioc M (2 * M), ‖c n‖ * (n : ℝ) ^ (-σ)
  have hD_le : ∀ m : ℕ, ‖D m‖ ≤ C₀ / (m.factorial : ℝ) := fun m ↦ by
    rw [hD_eq]; refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_div]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by rw [Finset.mem_Ioc] at hn; omega)
    have hpow_le : |(-Real.log ((n : ℝ) / M)) ^ m| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hlog_le n hn)
    rw [norm_mul, hexp_norm1 n, mul_one]
    simp only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast,
      abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
    calc ‖c n‖ * (n : ℝ) ^ (-σ) * (|(-Real.log ((n : ℝ) / M)) ^ m| / (m.factorial : ℝ))
        ≤ ‖c n‖ * (n : ℝ) ^ (-σ) * (1 / (m.factorial : ℝ)) := by gcongr
      _ = ‖c n‖ * (n : ℝ) ^ (-σ) / (m.factorial : ℝ) := by ring
  have hD_sum : Summable (fun m : ℕ ↦ ‖D m‖) :=
    ((Real.summable_pow_div_factorial 1).mul_left C₀).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun m ↦ by simpa [div_eq_mul_inv] using hD_le m)
  have hD_sq_sum : Summable (fun m : ℕ ↦ (2 : ℝ) ^ m * ‖D m‖ ^ 2) := by
    refine ((Real.summable_pow_div_factorial 2).mul_left (C₀ ^ 2)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ ?_
    have hfac1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hsq : ‖D m‖ ^ 2 ≤ C₀ ^ 2 / (m.factorial : ℝ) := by
      calc ‖D m‖ ^ 2 ≤ (C₀ / (m.factorial : ℝ)) ^ 2 := by gcongr; exact hD_le m
        _ = C₀ ^ 2 / ((m.factorial : ℝ) * (m.factorial : ℝ)) := by ring
        _ ≤ C₀ ^ 2 / (m.factorial : ℝ) := by gcongr; nlinarith
    calc (2 : ℝ) ^ m * ‖D m‖ ^ 2 ≤ (2 : ℝ) ^ m * (C₀ ^ 2 / (m.factorial : ℝ)) := by gcongr
      _ = C₀ ^ 2 * ((2 : ℝ) ^ m / (m.factorial : ℝ)) := by ring
  have hsum_eq : ∑ n ∈ Finset.Ioc M (2 * M),
      c n * (n : ℂ) ^ (-(((σ + δ : ℝ) : ℂ) + (τ : ℂ) * I)) =
      (((M : ℝ) ^ (-δ) : ℝ) : ℂ) * ∑' m : ℕ, ((δ ^ m : ℝ) : ℂ) * D m := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
    have hsumm : ∀ n ∈ Finset.Ioc M (2 * M),
        Summable (fun m : ℕ ↦
          ((δ ^ m : ℝ) : ℂ) * (b m n * Complex.exp (-I * Real.log n * τ))) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by rw [Finset.mem_Ioc] at hn; omega)
      refine ((Real.summable_pow_div_factorial 1).mul_left
        (‖c n‖ * (n : ℝ) ^ (-σ))).of_norm_bounded fun m ↦ ?_
      have hδm : δ ^ m ≤ 1 := pow_le_one₀ hδ0 hδ1
      have hpow_le : |(-Real.log ((n : ℝ) / M)) ^ m| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hlog_le n hn)
      simp only [b, norm_mul, hexp_norm1 n, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
        Nat.abs_cast, abs_of_nonneg (pow_nonneg hδ0 m), abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
      calc δ ^ m *
            (‖c n‖ * (n : ℝ) ^ (-σ) * (|(-Real.log ((n : ℝ) / M)) ^ m| / (m.factorial : ℝ)))
          ≤ 1 * (‖c n‖ * (n : ℝ) ^ (-σ) * (1 / (m.factorial : ℝ))) := by gcongr
        _ = ‖c n‖ * (n : ℝ) ^ (-σ) * (1 ^ m / (m.factorial : ℝ)) := by simp [div_eq_mul_inv]
    rw [← Summable.tsum_finsetSum hsumm]
    exact tsum_congr fun m ↦ by rw [hD_eq, Finset.mul_sum]
  have hnorm_le : ‖∑ n ∈ Finset.Ioc M (2 * M),
      c n * (n : ℂ) ^ (-(((σ + δ : ℝ) : ℂ) + (τ : ℂ) * I))‖ ≤ ∑' m : ℕ, ‖D m‖ := by
    rw [hsum_eq, norm_mul]
    have hMδ_le : ‖(((M : ℝ) ^ (-δ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hM_pos _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hM) (by linarith)
    have hterm_le : ∀ m : ℕ, ‖((δ ^ m : ℝ) : ℂ) * D m‖ ≤ ‖D m‖ := fun m ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hδ0 m)]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hδ0 hδ1) (norm_nonneg _)).trans_eq (one_mul _)
    have hsum_δD : Summable (fun m : ℕ ↦ ‖((δ ^ m : ℝ) : ℂ) * D m‖) :=
      hD_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    calc ‖(((M : ℝ) ^ (-δ) : ℝ) : ℂ)‖ * ‖∑' m : ℕ, ((δ ^ m : ℝ) : ℂ) * D m‖
        ≤ 1 * ∑' m : ℕ, ‖((δ ^ m : ℝ) : ℂ) * D m‖ := by
          gcongr; exact norm_tsum_le_tsum_norm hsum_δD
      _ ≤ ∑' m : ℕ, ‖D m‖ := by rw [one_mul]; exact hsum_δD.tsum_le_tsum hterm_le hD_sum
  have hcs_tsum : (∑' m : ℕ, ‖D m‖) ^ 2 ≤ 2 * ∑' m : ℕ, (2 : ℝ) ^ m * ‖D m‖ ^ 2 := by
    refine le_of_tendsto ((hD_sum.hasSum.tendsto_sum_nat).pow 2) (Eventually.of_forall fun N ↦ ?_)
    have hrew : ∑ m ∈ Finset.range N, ‖D m‖ = ∑ m ∈ Finset.range N,
        Real.sqrt ((1 / 2 : ℝ) ^ m) * Real.sqrt ((2 : ℝ) ^ m * ‖D m‖ ^ 2) :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [← Real.sqrt_mul (by positivity), ← mul_assoc, ← mul_pow,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, one_mul, Real.sqrt_sq (norm_nonneg _)]
    rw [hrew]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun m ↦ Real.sqrt ((1 / 2 : ℝ) ^ m)) (fun m ↦ Real.sqrt ((2 : ℝ) ^ m * ‖D m‖ ^ 2))
    simp_rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ _),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ _ * ‖D _‖ ^ 2)] at hcs
    have hgeom_le : ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m ≤ 2 :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
        (fun _ _ ↦ by positivity)).trans_eq (by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
    exact hcs.trans (mul_le_mul hgeom_le (hD_sq_sum.sum_le_tsum _ (fun _ _ ↦ by positivity))
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num))
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs_tsum

/-- Dyadic large-values bound for primitive Dirichlet characters of modulus `1 ≤ q ≤ Q`:
for `M ≥ 1`, `H ≥ 0`, `V > 0`, `σ : ℝ`, and `c : ℕ → ℂ`, any finset `S` of primitive characters
of modulus `1 ≤ q ≤ Q` admitting points `ρ ∈ [σ, σ + 1] × [-H, H]` where
`‖∑_{M < n ≤ 2M} c(n) χ(n) n^{-ρ}‖ ≥ V` satisfies
`#S ≤ 256 (H + 1) (Q² + 2πM) (1 + (log(2M))²) V⁻² ∑_{M < n ≤ 2M} ‖c(n)‖² n^{-2σ}`. -/
theorem card_primChars_dyadic_large_values_le {Q M : ℕ} (hQ : 1 ≤ Q) (hM : 1 ≤ M)
    {σ H V : ℝ} (hH : 0 ≤ H) (hV : 0 < V) (c : ℕ → ℂ)
    (S : Finset (Σ q : ℕ, DirichletCharacter ℂ q))
    (hS_sub : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ Q ∧ p.2.IsPrimitive)
    (hS_val : ∀ p ∈ S, ∃ ρ : ℂ, σ ≤ ρ.re ∧ ρ.re ≤ σ + 1 ∧ |ρ.im| ≤ H ∧
      V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), c n * p.2 n * (n : ℂ) ^ (-ρ)‖) :
    (S.card : ℝ) ≤
      256 * (H + 1) * ((Q : ℝ) ^ 2 + π * (2 * M : ℕ)) *
        (1 + (Real.log (2 * M : ℕ)) ^ 2) / V ^ 2 *
        ∑ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set L : ℕ := 2 * M
  set A : ℝ := -(H + 1)
  set B : ℝ := H + 1
  have hAB : A ≤ B := by dsimp [A, B]; linarith
  set a : ℕ → ℕ → ℂ := fun m n ↦
    if n ∈ Finset.Ioc M L then
      c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ)
    else 0
  set G₀ : ℝ := ∑ n ∈ Finset.Ioc M L, ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)
  set U : ℕ → (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ := fun m p ↦
    (3 / 2 : ℝ) *
      (∫ t in A..B, ‖dirichletPoly (Finset.Icc 1 L) (fun n ↦ a m n * p.2 n) t‖ ^ 2) +
    (1 / 2 : ℝ) *
      (∫ t in A..B, ‖dirichletPolyDeriv (Finset.Icc 1 L) (fun n ↦ a m n * p.2 n) t‖ ^ 2)
  have hU_nn : ∀ (m : ℕ) (p : Σ q : ℕ, DirichletCharacter ℂ q), 0 ≤ U m p := fun m p ↦
    add_nonneg
      (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hAB fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hAB fun _ _ ↦ sq_nonneg _))
  have ha_l2 : ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 L, ‖a m n‖ ^ 2 ≤ G₀ / (m.factorial : ℝ) ^ 2 :=
    fun m ↦ by
      have hsub : Finset.Ioc M L ⊆ Finset.Icc 1 L := fun n hn ↦ by
        rw [Finset.mem_Ioc] at hn; rw [Finset.mem_Icc]; omega
      rw [← Finset.sum_subset hsub (fun n _ hn ↦ by
        have ha0 : a m n = 0 := by
          dsimp only [a]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hn
        simp [ha0]), Finset.sum_div]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn_mem := Finset.mem_Ioc.mp hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_le : |-Real.log ((n : ℝ) / M)| ≤ 1 := by
        have hge1 : (1 : ℝ) ≤ (n : ℝ) / M := by
          rw [le_div_iff₀ hM_pos, one_mul]; exact_mod_cast hn_mem.1.le
        have hle2 : (n : ℝ) / M ≤ 2 := by rw [div_le_iff₀ hM_pos]; exact_mod_cast hn_mem.2
        rw [abs_neg, abs_of_nonneg (Real.log_nonneg hge1)]
        exact (Real.log_le_log (by linarith) hle2).trans (by linarith [Real.log_two_lt_d9])
      have hpow_le : |(-Real.log ((n : ℝ) / M)) ^ m| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hlog_le
      have hrpow_sq : ((n : ℝ) ^ (-σ)) ^ 2 = (n : ℝ) ^ (-2 * σ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      have ha_val : a m n = c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
        dsimp only [a]; exact ite_eq_left_iff.mpr fun h ↦ absurd hn h
      rw [ha_val]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast,
        abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
      calc (‖c n‖ * (n : ℝ) ^ (-σ) * (|(-Real.log ((n : ℝ) / M)) ^ m| / (m.factorial : ℝ))) ^ 2
          ≤ (‖c n‖ * (n : ℝ) ^ (-σ) * (1 / (m.factorial : ℝ))) ^ 2 := by gcongr
        _ = ‖c n‖ ^ 2 * ((n : ℝ) ^ (-σ)) ^ 2 / (m.factorial : ℝ) ^ 2 := by ring
        _ = ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) / (m.factorial : ℝ) ^ 2 := by rw [hrpow_sq]
  set K_ls : ℝ := (B - A) * ((Q : ℝ) ^ 2 + π * L) *
    ((3 / 2 : ℝ) + (1 / 2 : ℝ) * (Real.log L) ^ 2) * G₀
  have hS_m_le : ∀ m : ℕ, ∑ p ∈ S, U m p ≤ K_ls / (m.factorial : ℝ) ^ 2 := fun m ↦ by
    set AllPrim : Finset (Σ q : ℕ, DirichletCharacter ℂ q) :=
      (Finset.Icc 1 Q).sigma fun q ↦
        (Finset.univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive
    have hS_sub_all : S ⊆ AllPrim := fun p hp ↦ by
      obtain ⟨h1, h2, h3⟩ := hS_sub p hp; simp [AllPrim, h1, h2, h3]
    have hcomm : ∀ (F : ∀ q : ℕ, DirichletCharacter ℂ q → ℝ → ℝ),
        (∀ q χ, Continuous (F q χ)) →
        (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
            ∫ t in A..B, F q χ t) =
        ∫ t in A..B, ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
            F q χ t := by
      intro F hF
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
        exact fun χ _ ↦ (hF q χ).intervalIntegrable _ _
      · exact fun q _ ↦ (continuous_const.mul
          (continuous_finsetSum _ fun χ _ ↦ hF q χ)).intervalIntegrable _ _
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hS_sub_all fun p _ _ ↦ hU_nn m p
    have hqt_le : ∀ q ∈ Finset.Icc 1 Q, (1 : ℝ) ≤ (q : ℝ) / q.totient := fun q hq ↦ by
      rw [Finset.mem_Icc] at hq
      rw [one_le_div (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq.1))]
      exact_mod_cast Nat.totient_le q
    have h2 : ∑ p ∈ AllPrim, U m p ≤
        (3 / 2 : ℝ) * (∫ t in A..B, ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
            ‖dirichletPoly (Finset.Icc 1 L) (fun n ↦ a m n * χ n) t‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ t in A..B, ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
            ‖dirichletPolyDeriv (Finset.Icc 1 L) (fun n ↦ a m n * χ n) t‖ ^ 2) := by
      rw [← hcomm
            (fun q χ t ↦ ‖dirichletPoly (Finset.Icc 1 L) (fun n ↦ a m n * χ n) t‖ ^ 2)
            (fun _ _ ↦ (continuous_pow 2).comp (continuous_dirichletPoly _ _).norm),
        ← hcomm
            (fun q χ t ↦ ‖dirichletPolyDeriv (Finset.Icc 1 L) (fun n ↦ a m n * χ n) t‖ ^ 2)
            (fun _ _ ↦ (continuous_pow 2).comp (continuous_dirichletPolyDeriv _ _).norm)]
      dsimp only [AllPrim]; rw [Finset.sum_sigma]
      have hsplit_q : ∀ q : ℕ,
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive, U m ⟨q, χ⟩ =
          (3 / 2 : ℝ) * (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
              ∫ t in A..B, ‖dirichletPoly (Finset.Icc 1 L) (fun n ↦ a m n * χ n) t‖ ^ 2) +
          (1 / 2 : ℝ) * (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
              ∫ t in A..B, ‖dirichletPolyDeriv (Finset.Icc 1 L) (fun n ↦ a m n * χ n) t‖ ^ 2) :=
        fun q ↦ by dsimp only [U]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp_rw [hsplit_q, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hle_wt : ∀ (F : ∀ q : ℕ, DirichletCharacter ℂ q → ℝ), (∀ q χ, 0 ≤ F q χ) →
          ∑ q ∈ Finset.Icc 1 Q,
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive, F q χ ≤
          ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive, F q χ :=
        fun F hF ↦ Finset.sum_le_sum fun q hq ↦ by
          simpa [one_mul] using mul_le_mul_of_nonneg_right (hqt_le q hq)
            (Finset.sum_nonneg fun χ _ ↦ hF q χ)
      have hp1 := hle_wt (fun q χ ↦ ∫ t in A..B,
          ‖dirichletPoly (Finset.Icc 1 L) (fun n ↦ a m n * χ n) t‖ ^ 2)
        (fun _ _ ↦ intervalIntegral.integral_nonneg hAB fun _ _ ↦ sq_nonneg _)
      have hp2 := hle_wt (fun q χ ↦ ∫ t in A..B,
          ‖dirichletPolyDeriv (Finset.Icc 1 L) (fun n ↦ a m n * χ n) t‖ ^ 2)
        (fun _ _ ↦ intervalIntegral.integral_nonneg hAB fun _ _ ↦ sq_nonneg _)
      linarith
    have hls1 := (integral_largeSieve_dirichletPoly_Icc_gallagher_le hQ L (a m) hAB).trans
      (mul_le_mul_of_nonneg_left (ha_l2 m) (mul_nonneg (sub_nonneg.mpr hAB) (by positivity)))
    have hls2 := (integral_largeSieve_dirichletPolyDeriv_Icc_gallagher_le hQ L (a m) hAB).trans
      (mul_le_mul_of_nonneg_left (ha_l2 m) (by
        have : 0 ≤ B - A := sub_nonneg.mpr hAB; positivity))
    calc ∑ p ∈ S, U m p ≤ ∑ p ∈ AllPrim, U m p := h1
      _ ≤ (3 / 2 : ℝ) * ((B - A) * ((Q : ℝ) ^ 2 + π * L) * (G₀ / (m.factorial : ℝ) ^ 2)) +
          (1 / 2 : ℝ) * ((B - A) * ((Q : ℝ) ^ 2 + π * L) * (Real.log L) ^ 2 *
            (G₀ / (m.factorial : ℝ) ^ 2)) := h2.trans (by linarith)
      _ = K_ls / (m.factorial : ℝ) ^ 2 := by dsimp [K_ls]; ring
  have hK_ls_nn : 0 ≤ K_ls := by
    have hG0 : 0 ≤ G₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hBA : 0 ≤ B - A := sub_nonneg.mpr hAB
    dsimp [K_ls]; positivity
  have hU_m_le : ∀ m : ℕ, (2 : ℝ) ^ m * ∑ p ∈ S, U m p ≤ K_ls * ((2 : ℝ) ^ m / (m.factorial : ℝ)) :=
    fun m ↦ by
      have hfac1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hfac_sq : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by nlinarith
      calc (2 : ℝ) ^ m * ∑ p ∈ S, U m p ≤ (2 : ℝ) ^ m * (K_ls / (m.factorial : ℝ) ^ 2) := by
            gcongr; exact hS_m_le m
        _ = K_ls * ((2 : ℝ) ^ m / (m.factorial : ℝ) ^ 2) := by ring
        _ ≤ K_ls * ((2 : ℝ) ^ m / (m.factorial : ℝ)) := by gcongr
  have hU_sum_m : Summable fun m : ℕ ↦ (2 : ℝ) ^ m * ∑ p ∈ S, U m p :=
    ((Real.summable_pow_div_factorial 2).mul_left K_ls).of_nonneg_of_le
      (fun m ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ hU_nn m p)) hU_m_le
  have hU_sum_p : ∀ p ∈ S, Summable fun m : ℕ ↦ (2 : ℝ) ^ m * U m p := fun p hp ↦
    hU_sum_m.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity) (hU_nn m p))
      (fun m ↦ mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun p' ↦ U m p') (fun p' _ ↦ hU_nn m p') hp) (by positivity))
  have hchar_bd : ∀ p ∈ S, V ^ 2 ≤ 2 * ∑' m : ℕ, (2 : ℝ) ^ m * U m p := by
    intro p hp
    obtain ⟨ρ, hρ_lo, hρ_hi, hρ_im, hval⟩ := hS_val p hp
    set δ : ℝ := ρ.re - σ
    set τ : ℝ := ρ.im
    have hρ_eq : ρ = (((σ + δ : ℝ) : ℂ) + (τ : ℂ) * I) := by apply Complex.ext <;> simp [δ, τ]
    have hdec := norm_dyadic_sum_decouple_re hM (σ := σ) (δ := δ) (τ := τ)
      (by dsimp [δ]; linarith) (by dsimp [δ]; linarith) (fun n ↦ c n * p.2 n)
    rw [← hρ_eq] at hdec
    have ha_eq : ∀ m : ℕ, dirichletPoly (Finset.Ioc M (2 * M))
        (fun n ↦ c n * p.2 n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ)) τ =
        dirichletPoly (Finset.Icc 1 L) (fun n ↦ a m n * p.2 n) τ := fun m ↦ by
      rw [dirichletPoly_apply (fun n hn ↦ by rw [Finset.mem_Ioc] at hn; omega),
        dirichletPoly_apply (fun n hn ↦ (Finset.mem_Icc.mp hn).1)]
      have hsub : Finset.Ioc M L ⊆ Finset.Icc 1 L := fun n hn ↦ by
        rw [Finset.mem_Ioc] at hn; rw [Finset.mem_Icc]; omega
      change ∑ n ∈ Finset.Ioc M L, _ = _
      rw [← Finset.sum_subset hsub (fun n _ hn ↦ by
        have ha0 : a m n = 0 := by dsimp only [a]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hn
        simp [ha0])]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have ha_v : a m n = c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
        dsimp only [a]; exact ite_eq_left_iff.mpr fun h ↦ absurd hn h
      rw [ha_v]; ring
    have hsob : ∀ m : ℕ,
        ‖dirichletPoly (Finset.Icc 1 L) (fun n ↦ a m n * p.2 n) τ‖ ^ 2 ≤ U m p := fun m ↦ by
      have h1 := dirichletPoly_norm_sq_sobolev_zero_le (Finset.Icc 1 L)
        (fun n ↦ a m n * p.2 n) τ (δ := 1) (lam := 1) zero_lt_one zero_lt_one
      norm_num at h1
      have hsub_le : A ≤ τ - 1 / 2 ∧ τ + 1 / 2 ≤ B := by
        have habs := abs_le.mp hρ_im
        exact ⟨by dsimp [A, τ]; linarith, by dsimp [B, τ]; linarith⟩
      have hmono : ∀ (F : ℝ → ℝ), Continuous F → (∀ t, 0 ≤ F t) →
          ∫ t in (τ - 1 / 2)..(τ + 1 / 2), F t ≤ ∫ t in A..B, F t := fun F hF hFnn ↦ by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le hAB]
        exact MeasureTheory.setIntegral_mono_set
          (hF.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (Eventually.of_forall hFnn)
          (Eventually.of_forall fun t ht ↦ ⟨hsub_le.1.trans_lt ht.1, ht.2.trans hsub_le.2⟩)
      have hm1 := hmono _ ((continuous_pow 2).comp
        (continuous_dirichletPoly (Finset.Icc 1 L) (fun n ↦ a m n * p.2 n)).norm)
        (fun _ ↦ sq_nonneg _)
      have hm2 := hmono _ ((continuous_pow 2).comp
        (continuous_dirichletPolyDeriv (Finset.Icc 1 L) (fun n ↦ a m n * p.2 n)).norm)
        (fun _ ↦ sq_nonneg _)
      dsimp only [U]
      exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left hm1 (by norm_num))
        (mul_le_mul_of_nonneg_left hm2 (by norm_num)))
    have hsum_lhs : Summable fun m : ℕ ↦ (2 : ℝ) ^ m *
        ‖dirichletPoly (Finset.Icc 1 L) (fun n ↦ a m n * p.2 n) τ‖ ^ 2 :=
      (hU_sum_p p hp).of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by gcongr; exact hsob m)
    calc V ^ 2 ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), c n * p.2 n * (n : ℂ) ^ (-ρ)‖ ^ 2 := by gcongr
      _ ≤ 2 * ∑' m : ℕ, (2 : ℝ) ^ m *
            ‖dirichletPoly (Finset.Icc 1 L) (fun n ↦ a m n * p.2 n) τ‖ ^ 2 := by
          simpa only [ha_eq] using hdec
      _ ≤ 2 * ∑' m : ℕ, (2 : ℝ) ^ m * U m p :=
          mul_le_mul_of_nonneg_left
            (hsum_lhs.tsum_le_tsum (fun m ↦ by gcongr; exact hsob m) (hU_sum_p p hp))
            (by norm_num)
  have hexp2_le : ∑' m : ℕ, (2 : ℝ) ^ m / (m.factorial : ℝ) ≤ 8 := by
    rw [show (∑' m : ℕ, (2 : ℝ) ^ m / (m.factorial : ℝ)) = Real.exp 2 by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hcard_mul_V2 : (S.card : ℝ) * V ^ 2 ≤ 16 * K_ls := by
    calc (S.card : ℝ) * V ^ 2 = ∑ _p ∈ S, V ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, 2 * ∑' m : ℕ, (2 : ℝ) ^ m * U m p := Finset.sum_le_sum hchar_bd
      _ = 2 * ∑' m : ℕ, (2 : ℝ) ^ m * ∑ p ∈ S, U m p := by
          rw [← Finset.mul_sum, ← Summable.tsum_finsetSum hU_sum_p]
          congr 1; exact tsum_congr fun m ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑' m : ℕ, K_ls * ((2 : ℝ) ^ m / (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (hU_sum_m.tsum_le_tsum hU_m_le
            ((Real.summable_pow_div_factorial 2).mul_left K_ls)) (by norm_num)
      _ = 2 * (K_ls * ∑' m : ℕ, (2 : ℝ) ^ m / (m.factorial : ℝ)) := by rw [tsum_mul_left]
      _ ≤ 2 * (K_ls * 8) := by gcongr
      _ = 16 * K_ls := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hV)]
  refine hcard_mul_V2.trans ?_
  have hG0 : 0 ≤ G₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have h1 : (3 / 2 : ℝ) + (1 / 2 : ℝ) * (Real.log L) ^ 2 ≤ 8 * (1 + (Real.log L) ^ 2) := by
    nlinarith [sq_nonneg (Real.log L)]
  have h2 : 0 ≤ (H + 1) * ((Q : ℝ) ^ 2 + π * L) := by positivity
  dsimp [K_ls]; rw [show B - A = 2 * (H + 1) by dsimp [A, B]; ring]
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hG0) h2]

/-! ### 3. Varying-Modulus Zero-Density Theorems for General Height -/

/-- Polylogarithmic absorption: for every `a > 0` and `k : ℕ`, `(1 + log x)^k ≤ C * x^(a * k)`
for all `x ≥ 1` with `C = (1 + 1 / a)^k`. -/
private lemma one_add_log_pow_le_rpow {a : ℝ} (ha : 0 < a) (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (1 + Real.log x) ^ k ≤ (1 + 1 / a) ^ k * x ^ (a * k) := by
  have hx_pos : 0 < x := by linarith
  have hxa_ge1 : (1 : ℝ) ≤ x ^ a := Real.one_le_rpow hx ha.le
  have hlog_le : Real.log x ≤ x ^ a / a := by
    have h1 : a * Real.log x ≤ Real.exp (a * Real.log x) := by
      linarith [Real.add_one_le_exp (a * Real.log x)]
    rw [mul_comm, ← Real.rpow_def_of_pos hx_pos] at h1
    exact (le_div_iff₀ ha).mpr (by linarith)
  have h1_add : 1 + Real.log x ≤ (1 + 1 / a) * x ^ a := by
    have : (1 / a) * x ^ a = x ^ a / a := by ring
    linarith
  have hpow := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hx)) h1_add k
  rwa [mul_pow, ← Real.rpow_natCast (x ^ a), ← Real.rpow_mul hx_pos.le] at hpow

/-- Polylog absorption for `x ≥ 1` with arbitrary target exponent `δ > 0`. -/
private lemma exists_polylog_pow_le_rpow {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ C_log : ℝ, 1 ≤ C_log ∧ ∀ {x : ℝ}, 1 ≤ x →
      (1 + Real.log x) ^ k ≤ C_log * x ^ δ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, le_rfl, fun {x} hx ↦ ?_⟩
    simp [Real.one_le_rpow hx hδ.le]
  · set a : ℝ := δ / (k : ℝ)
    have ha : 0 < a := by positivity
    refine ⟨max 1 ((1 + 1 / a) ^ k), le_max_left _ _, fun {x} hx ↦ ?_⟩
    have hx_pos : 0 < x := by linarith
    have hbound := one_add_log_pow_le_rpow ha k hx
    rw [show a * (k : ℝ) = δ by dsimp [a]; field_simp] at hbound
    exact hbound.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _))

/-- Dyadic `L²` energy bound for the smoothed mollifier coefficients on `(M, 2M]`. -/
private lemma sum_mollifier_dyadic_l2_le {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη : η ≤ 1 / 8)
    {c : ℕ → ℂ} (hc : ∀ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ≤ (iterDivCount 2 n : ℝ)) :
    ∑ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 - η)) ≤
      2 * (M : ℝ) ^ (2 * η - 1) * (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 3 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hstep : ∀ n ∈ Finset.Ioc M (2 * M),
      ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 - η)) ≤
        (iterDivCount 4 n : ℝ) * (M : ℝ) ^ (2 * η - 2) := fun n hn ↦ by
    have hn_mem := Finset.mem_Ioc.mp hn
    have hsq_div : (iterDivCount 2 n : ℝ) ^ 2 ≤ (iterDivCount 4 n : ℝ) := by
      rw [sq]; exact_mod_cast iterDivCount_mul_iterDivCount_le 2 2 n
    have hrpow : (n : ℝ) ^ (-2 * (1 - η)) ≤ (M : ℝ) ^ (2 * η - 2) := by
      rw [show -2 * (1 - η) = 2 * η - 2 by ring]
      exact Real.rpow_le_rpow_of_nonpos hM_pos (by exact_mod_cast hn_mem.1.le) (by linarith)
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hc n hn) 2) hrpow
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hsq_div (Real.rpow_nonneg hM_pos.le _))
  have hsub_sum : ∑ n ∈ Finset.Ioc M (2 * M), (iterDivCount 4 n : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 (2 * M), (iterDivCount 4 n : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn ↦ by rw [Finset.mem_Ioc] at hn; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ ↦ by positivity)
  calc ∑ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 - η))
      ≤ (M : ℝ) ^ (2 * η - 2) * ∑ n ∈ Finset.Ioc M (2 * M), (iterDivCount 4 n : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun n hn ↦ (hstep n hn).trans_eq (mul_comm _ _)
    _ ≤ (M : ℝ) ^ (2 * η - 2) * ∑ n ∈ Finset.Icc 1 (2 * M), (iterDivCount 4 n : ℝ) :=
        mul_le_mul_of_nonneg_left hsub_sum (by positivity)
    _ ≤ (M : ℝ) ^ (2 * η - 2) * (((2 * M : ℕ) : ℝ) * (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left (sum_iterDivCount_le 4 (by omega) (2 * M) (by omega))
          (by positivity)
    _ = 2 * ((M : ℝ) ^ (2 * η - 2) * (M : ℝ)) * (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 3 := by
        push_cast; ring
    _ = 2 * (M : ℝ) ^ (2 * η - 1) * (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 3 := by
        congr 2; conv_lhs => rhs; rw [← Real.rpow_one (M : ℝ)]
        rw [← Real.rpow_add hM_pos]; congr 1; ring

/-- Pairwise-disjoint dyadic covering of `(X₀, X₀ * N]` by `K = Nat.clog 2 N` shells. -/
private lemma dyadic_cover_Ioc {X₀ N : ℕ} (hX₀ : 1 ≤ X₀) (hN : 2 ≤ N) :
    let K := Nat.clog 2 N
    1 ≤ K ∧ Finset.Ioc X₀ (X₀ * N) ⊆
      ((Finset.range K).biUnion fun k ↦ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k))) ∧
    Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
      (fun k ↦ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k))) := by
  set K : ℕ := Nat.clog 2 N
  refine ⟨Nat.clog_pos (by omega) (by omega), fun n hn ↦ ?_, fun k₁ _ k₂ _ hne ↦ ?_⟩
  · rw [Finset.mem_Ioc] at hn
    have hn_le : n ≤ X₀ * 2 ^ K :=
      hn.2.trans (Nat.mul_le_mul_left X₀ (Nat.le_pow_clog (by omega) _))
    set r : ℕ := (n - 1) / X₀
    have hr_pos : 1 ≤ r := (Nat.le_div_iff_mul_le hX₀).mpr (by omega)
    set k : ℕ := Nat.log 2 r
    have hk_lo : 2 ^ k ≤ r := Nat.pow_log_le_self 2 (by omega)
    have hk_hi : r < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) r
    have hk_lt_K : k < K := by
      by_contra hge; push Not at hge
      have h2 := (Nat.le_div_iff_mul_le hX₀).mp ((Nat.pow_le_pow_right (by omega) hge).trans hk_lo)
      rw [mul_comm] at h2; omega
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt_K, Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
    · have h1 := (Nat.le_div_iff_mul_le hX₀).mp hk_lo; rw [mul_comm] at h1; omega
    · have h1 := (Nat.div_lt_iff_lt_mul hX₀).mp hk_hi
      have h2 : 2 ^ (k + 1) * X₀ = 2 * (X₀ * 2 ^ k) := by rw [pow_succ']; ring
      omega
  · change Disjoint _ _; rw [Finset.disjoint_left]; intro n hn1 hn2
    rw [Finset.mem_Ioc] at hn1 hn2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Nat.mul_le_mul_left X₀
        (show 2 * 2 ^ k₁ ≤ 2 ^ k₂ by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hlt)
      have : X₀ * (2 * 2 ^ k₁) = 2 * (X₀ * 2 ^ k₁) := by ring
      omega
    · have h1 := Nat.mul_le_mul_left X₀
        (show 2 * 2 ^ k₂ ≤ 2 ^ k₁ by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hgt)
      have : X₀ * (2 * 2 ^ k₂) = 2 * (X₀ * 2 ^ k₂) := by ring
      omega

/-- Per-shell cardinality bound for a dyadic block `(M, 2M]` with `Q ^ 2 ≤ M ≤ Z ^ 8` and
`10 ≤ Z`, `1 ≤ H'`, and `K ≤ 16 * (1 + Real.log Z)`. -/
private lemma card_dyadic_shell_uniform_le {Q M K : ℕ} {Z η H' : ℝ}
    (hQ : 2 ≤ Q) (hM_lo : Q ^ 2 ≤ M) (hM_hi : (M : ℝ) ≤ Z ^ 8) (hZ : 10 ≤ Z)
    (hK_pos : 1 ≤ K) (hK_le : (K : ℝ) ≤ 16 * (1 + Real.log Z))
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 8) (hH' : 1 ≤ H') {c : ℕ → ℂ}
    (hc : ∀ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ≤ (iterDivCount 2 n : ℝ))
    (S : Finset (Σ q : ℕ, DirichletCharacter ℂ q))
    (hS_sub : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ Q ∧ p.2.IsPrimitive)
    (hS_val : ∀ p ∈ S, ∃ ρ : ℂ, 1 - η ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ H' ∧
      (1 / (4 * (K : ℝ))) ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), c n * p.2 n * (n : ℂ) ^ (-ρ)‖) :
    (S.card : ℝ) ≤ (2 ^ 41 : ℝ) * H' * (1 + Real.log Z) ^ 7 * Z ^ (16 * η) := by
  have hM_ge1 : 1 ≤ M := le_trans (by nlinarith) hM_lo
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
  have hZ_pos : 0 < Z := by linarith
  have hLS := card_primChars_dyadic_large_values_le (Q := Q) (M := M) (by omega) hM_ge1
    (σ := 1 - η) (H := H') (V := 1 / (4 * (K : ℝ))) (by linarith) (by positivity) c S hS_sub
    (fun p hp ↦ by obtain ⟨ρ, h1, h2, h3, h4⟩ := hS_val p hp; exact ⟨ρ, h1, by linarith, h3, h4⟩)
  have hG0 := sum_mollifier_dyadic_l2_le hM_ge1 hη_le hc
  have hlogZ_nn : 0 ≤ Real.log Z := Real.log_nonneg (by linarith)
  have hlog2M_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * M by omega))
  have hH1 : H' + 1 ≤ 2 * H' := by linarith
  have hQM : (Q : ℝ) ^ 2 + π * ((2 * M : ℕ) : ℝ) ≤ 9 * (M : ℝ) := by
    have hQ2M : (Q : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hM_lo
    push_cast; nlinarith [Real.pi_le_four]
  have hlog2M : 1 + Real.log ((2 * M : ℕ) : ℝ) ≤ 8 * (1 + Real.log Z) := by
    have h2M_pos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_le : Real.log ((2 * M : ℕ) : ℝ) ≤ Real.log 2 + 8 * Real.log Z := by
      calc Real.log ((2 * M : ℕ) : ℝ) ≤ Real.log (2 * Z ^ 8) := by
            refine Real.log_le_log h2M_pos ?_; push_cast; linarith
        _ = Real.log 2 + 8 * Real.log Z := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hlog2M_sq : 1 + (Real.log ((2 * M : ℕ) : ℝ)) ^ 2 ≤ (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 2 := by
    nlinarith
  have hM_mul : (M : ℝ) * (M : ℝ) ^ (2 * η - 1) = (M : ℝ) ^ (2 * η) := by
    conv_lhs => lhs; rw [← Real.rpow_one (M : ℝ)]
    rw [← Real.rpow_add hM_pos]; congr 1; ring
  have hM_2eta : (M : ℝ) ^ (2 * η) ≤ Z ^ (16 * η) := by
    calc (M : ℝ) ^ (2 * η) ≤ (Z ^ 8) ^ (2 * η) :=
          Real.rpow_le_rpow hM_pos.le hM_hi (by positivity)
      _ = Z ^ (16 * η) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hZ_pos.le]; congr 1; push_cast; ring
  have hV2 : 1 / (1 / (4 * (K : ℝ))) ^ 2 = 16 * (K : ℝ) ^ 2 := by
    have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
    field_simp [hK_ne]; ring
  have hK2 : 16 * (K : ℝ) ^ 2 ≤ 4096 * (1 + Real.log Z) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 2
    nlinarith [sq_nonneg (1 + Real.log Z)]
  have hG0_nn : 0 ≤ ∑ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 - η)) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hnum : (256 * 2 * 9 * 4096 * 2 * 8 ^ 5 : ℝ) ≤ 2 ^ 41 := by norm_num
  calc (S.card : ℝ)
      ≤ 256 * (H' + 1) * ((Q : ℝ) ^ 2 + π * (2 * M : ℕ)) *
          (1 + (Real.log (2 * M : ℕ)) ^ 2) * (16 * (K : ℝ) ^ 2) *
          (∑ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 - η))) := by
        rw [← hV2]; simpa [div_eq_mul_inv, mul_assoc] using hLS
    _ ≤ 256 * (2 * H') * (9 * (M : ℝ)) *
          (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 2 * (4096 * (1 + Real.log Z) ^ 2) *
          (2 * (M : ℝ) ^ (2 * η - 1) * (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 3) := by gcongr
    _ = (256 * 2 * 9 * 4096 * 2) * H' * (1 + Real.log Z) ^ 2 *
          (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 5 * ((M : ℝ) * (M : ℝ) ^ (2 * η - 1)) := by ring
    _ ≤ (256 * 2 * 9 * 4096 * 2) * H' * (1 + Real.log Z) ^ 2 *
          (8 * (1 + Real.log Z)) ^ 5 * Z ^ (16 * η) := by
        rw [hM_mul]
        have hpow5 := pow_le_pow_left₀ (by linarith) hlog2M 5
        gcongr
    _ = (256 * 2 * 9 * 4096 * 2 * 8 ^ 5) * H' * (1 + Real.log Z) ^ 7 * Z ^ (16 * η) := by ring
    _ ≤ (2 ^ 41 : ℝ) * H' * (1 + Real.log Z) ^ 7 * Z ^ (16 * η) := by gcongr

/-- **Uniform varying-modulus zero-density bound for primitive Dirichlet `L`-functions**:
there exists an absolute constant `C₀ > 0` such that for all `Q ≥ 2`, `0 < η ≤ 1 / 8`, and
`0 ≤ H`,
`#(exceptionalPrimChars Q (1 - η) H) ≤
C₀ * (H + 1) * (1 + log (Q * (H + 1)))^8 * (Q^2 * (H + 1))^{16η}`. -/
theorem exists_card_exceptionalPrimChars_rpow_uniform_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {Q : ℕ} {η H : ℝ},
      2 ≤ Q → 0 < η → η ≤ 1 / 8 → 0 ≤ H →
      ((exceptionalPrimChars Q (1 - η) H).card : ℝ) ≤
        C₀ * (H + 1) * (1 + Real.log ((Q : ℝ) * (H + 1))) ^ 8 *
          ((Q : ℝ) ^ 2 * (H + 1)) ^ (16 * η) := by
  classical
  obtain ⟨C_det, hC_det1, hdet⟩ := exists_typeI_mollifier_detector
  set C₀ : ℝ := (2 ^ 53 : ℝ) * (1 + Real.log (3 * C_det)) ^ 8 * (3 * C_det) ^ 2
  have hC₀_pos : 0 < C₀ := by
    have hlog_nn : 0 ≤ Real.log (3 * C_det) := Real.log_nonneg (by linarith)
    dsimp [C₀]; positivity
  refine ⟨C₀, hC₀_pos, fun {Q η H} hQ hη_pos hη_le hH_nn ↦ ?_⟩
  set H' : ℝ := max 1 H
  have hH'1 : 1 ≤ H' := le_max_left 1 H
  have hH_le_H' : H ≤ H' := le_max_right 1 H
  have hH'_le : H' ≤ H + 1 := max_le (by linarith) (by linarith)
  have hsub_H' : exceptionalPrimChars Q (1 - η) H ⊆ exceptionalPrimChars Q (1 - η) H' :=
    exceptionalPrimChars_mono le_rfl le_rfl hH_le_H'
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_ge2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by linarith
  set X₀ : ℕ := Q ^ 2
  have hX₀_pos : 0 < X₀ := by dsimp [X₀]; positivity
  have hX₀_ge1 : 1 ≤ X₀ := hX₀_pos
  have hX₀_ge4 : 4 ≤ X₀ := by dsimp [X₀]; nlinarith
  set Z : ℝ := max 10 (C_det * (Q : ℝ) ^ 2 * H')
  have hZ10 : 10 ≤ Z := le_max_left _ _
  have hZ_det : C_det * (Q : ℝ) ^ 2 * H' ≤ Z := le_max_right _ _
  have hZ_pos : 0 < Z := by linarith
  have hZ_ub : Z ≤ 3 * C_det * (Q : ℝ) ^ 2 * H' := by
    have h4 : 4 ≤ C_det * (Q : ℝ) ^ 2 * H' := by
      have : (4 : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
      nlinarith [show (1 : ℝ) ≤ C_det * H' by nlinarith]
    exact max_le (by linarith) (by nlinarith)
  set Y : ℝ := Z ^ 4
  have hY_ge : 6144 ≤ Y := by
    have h1 : (10 : ℝ) ^ 4 ≤ Z ^ 4 := pow_le_pow_left₀ (by norm_num) hZ10 4
    dsimp [Y]; linarith
  have hY_cond : C_det * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * H' ≤ Y ^ (1 / 4 : ℝ) := by
    have hsqrt : Real.sqrt (X₀ : ℝ) = (Q : ℝ) := by
      dsimp [X₀]; rw [Nat.cast_pow, Real.sqrt_sq hQ_pos.le]
    have hY14 : Y ^ (1 / 4 : ℝ) = Z := by
      dsimp [Y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hZ_pos.le]; norm_num
    rw [hsqrt, hY14]; linarith
  have hY2_eq : Y ^ 2 = Z ^ 8 := by dsimp [Y]; ring
  have h2X₀_le : 2 * X₀ ≤ ⌊Y ^ 2⌋₊ := by
    refine Nat.le_floor ?_
    have hX₀_le_Z : (X₀ : ℝ) ≤ Z := by
      calc (X₀ : ℝ) = 1 * (Q : ℝ) ^ 2 * 1 := by dsimp [X₀]; push_cast; ring
        _ ≤ C_det * (Q : ℝ) ^ 2 * H' := by gcongr
        _ ≤ Z := hZ_det
    have hZ_le_Z8 : Z ≤ Z ^ 8 := le_self_pow₀ (by linarith) (by omega)
    have h1 : (2 : ℝ) * X₀ ≤ 2 * Z := by linarith
    have hZ8_ge : 2 * Z ≤ Z ^ 8 := by nlinarith [pow_le_pow_left₀ (by norm_num) hZ10 7]
    push_cast; linarith [hY2_eq]
  set N : ℕ := ⌊Y ^ 2⌋₊ / X₀ + 1
  have hN_ge2 : 2 ≤ N := by
    have := Nat.div_le_div_right (c := X₀) h2X₀_le
    rw [Nat.mul_div_cancel 2 hX₀_pos] at this
    dsimp [N]; omega
  obtain ⟨hK_pos, hcover0, hdisj⟩ := dyadic_cover_Ioc hX₀_ge1 hN_ge2
  set K : ℕ := Nat.clog 2 N
  have hfloor_lt : ⌊Y ^ 2⌋₊ ≤ X₀ * N :=
    (Nat.lt_mul_div_succ ⌊Y ^ 2⌋₊ hX₀_pos).le
  have hcover : Finset.Ioc X₀ ⌊Y ^ 2⌋₊ ⊆
      (Finset.range K).biUnion fun k ↦ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k)) :=
    (Finset.Ioc_subset_Ioc_right hfloor_lt).trans hcover0
  have hN_le_Z8 : (N : ℝ) ≤ 2 * Z ^ 8 := by
    have hdiv : ((⌊Y ^ 2⌋₊ / X₀ : ℕ) : ℝ) ≤ Z ^ 8 := by
      calc ((⌊Y ^ 2⌋₊ / X₀ : ℕ) : ℝ) ≤ (⌊Y ^ 2⌋₊ : ℝ) := by
            exact_mod_cast Nat.div_le_self _ _
        _ ≤ Y ^ 2 := Nat.floor_le (by positivity)
        _ = Z ^ 8 := hY2_eq
    have h1 : (1 : ℝ) ≤ Z ^ 8 := one_le_pow₀ (by linarith)
    dsimp [N]; push_cast; linarith
  have hK_le : (K : ℝ) ≤ 16 * (1 + Real.log Z) := by
    have hlt : 2 ^ (K - 1) < N := (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega)
    have hlog_le : ((K - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log 2 + 8 * Real.log Z := by
      have h1 : (2 : ℝ) ^ (K - 1) ≤ (N : ℝ) := by exact_mod_cast hlt.le
      have h := Real.log_le_log (by positivity) (h1.trans hN_le_Z8)
      rwa [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        show ((8 : ℕ) : ℝ) = 8 by norm_num] at h
    rw [Nat.cast_sub hK_pos, Nat.cast_one] at hlog_le
    nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
      Real.log_nonneg (show (1 : ℝ) ≤ Z by linarith)]
  set c_mol : ℕ → ℂ := fun n ↦
    if n ≤ ⌊Y ^ 2⌋₊ then mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ) else 0
  have hc_mol_bd : ∀ n : ℕ, ‖c_mol n‖ ≤ (iterDivCount 2 n : ℝ) := fun n ↦ by
    dsimp only [c_mol]; split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul (norm_mollifierConv_le_iterDivCount X₀ n)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (by positivity))) (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
    · simp
  set E : ℕ → Finset (Σ q : ℕ, DirichletCharacter ℂ q) := fun k ↦
    (exceptionalPrimChars Q (1 - η) H').filter fun p ↦
      ∃ ρ : ℂ, 1 - η ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ H' ∧
        (1 / (4 * (K : ℝ))) ≤
          ‖∑ n ∈ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k)),
            c_mol n * p.2 n * (n : ℂ) ^ (-ρ)‖
  have hE_cover : exceptionalPrimChars Q (1 - η) H' ⊆ (Finset.range K).biUnion E := by
    intro p hp; have hp_mem := hp; rw [mem_exceptionalPrimChars] at hp
    obtain ⟨hp2, hpQ, hp_prim, hnot⟩ := hp
    have : NeZero p.1 := ⟨by omega⟩
    have hp_ne1 : p.2 ≠ 1 := fun h1 ↦ by
      have hc := (isPrimitive_def p.2).mp hp_prim; rw [h1, conductor_one] at hc; omega
    have hnot' := hnot
    rw [hasNoZeroInBox_iff] at hnot'; push Not at hnot'
    obtain ⟨ρ, hρ_lo, hρ_hi, hρ_im, hLρ⟩ := hnot'
    have hdet_p := hdet hp_ne1 hpQ hX₀_ge1 hH'1 hY_ge hY_cond (by linarith) hρ_im hLρ
    have hsum_split : ∑ n ∈ Finset.Ioc X₀ ⌊Y ^ 2⌋₊,
        mollifierConv X₀ n * p.2 n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ) =
      ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k)),
        c_mol n * p.2 n * (n : ℂ) ^ (-ρ) := by
      calc ∑ n ∈ Finset.Ioc X₀ ⌊Y ^ 2⌋₊,
              mollifierConv X₀ n * p.2 n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ)
          = ∑ n ∈ Finset.Ioc X₀ ⌊Y ^ 2⌋₊, c_mol n * p.2 n * (n : ℂ) ^ (-ρ) :=
            Finset.sum_congr rfl fun n hn ↦ by
              have hc : c_mol n = mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ) :=
                ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ioc.mp hn).2 h
              rw [hc]; ring
        _ = ∑ n ∈ (Finset.range K).biUnion (fun k ↦ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k))),
              c_mol n * p.2 n * (n : ℂ) ^ (-ρ) := by
            refine Finset.sum_subset hcover fun n hn hn_not ↦ ?_
            obtain ⟨k, _, hnk⟩ := Finset.mem_biUnion.mp hn
            rw [Finset.mem_Ioc] at hnk hn_not
            have hgt : ¬ n ≤ ⌊Y ^ 2⌋₊ := by
              have := lt_of_le_of_lt
                (Nat.le_mul_of_pos_right X₀ (Nat.one_le_pow _ _ (by omega))) hnk.1
              omega
            simp [c_mol, hgt]
        _ = ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k)),
              c_mol n * p.2 n * (n : ℂ) ^ (-ρ) := Finset.sum_biUnion hdisj
    rw [hsum_split] at hdet_p
    by_contra hnone; rw [Finset.mem_biUnion] at hnone; push Not at hnone
    have hsum_lt : ‖∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k)),
          c_mol n * p.2 n * (n : ℂ) ^ (-ρ)‖ < 1 / 4 := by
      have hterm : ∀ k ∈ Finset.range K, ‖∑ n ∈ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k)),
          c_mol n * p.2 n * (n : ℂ) ^ (-ρ)‖ < 1 / (4 * (K : ℝ)) := fun k hk ↦ by
        have hnotE := hnone k hk; simp only [E, Finset.mem_filter, hp_mem, true_and] at hnotE
        push Not at hnotE; exact hnotE ρ hρ_lo hρ_hi hρ_im
      have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hterm
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
      have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
      exact (norm_sum_le _ _).trans_lt (hlt.trans_eq (by field_simp [hK_ne]))
    linarith
  have hEk_bd : ∀ k ∈ Finset.range K,
      ((E k).card : ℝ) ≤ (2 ^ 41 : ℝ) * H' * (1 + Real.log Z) ^ 7 * Z ^ (16 * η) := by
    intro k hk; rw [Finset.mem_range] at hk
    have h2k_lt : 2 ^ k < N := (Nat.lt_clog_iff_pow_lt (by omega)).mp hk
    have h2k_le : 2 ^ k ≤ ⌊Y ^ 2⌋₊ / X₀ := by dsimp [N] at h2k_lt; omega
    have hM_hi : ((X₀ * 2 ^ k : ℕ) : ℝ) ≤ Z ^ 8 := by
      have h1 : X₀ * 2 ^ k ≤ ⌊Y ^ 2⌋₊ :=
        (Nat.mul_le_mul_left X₀ h2k_le).trans (Nat.mul_div_le ⌊Y ^ 2⌋₊ X₀)
      exact (show ((X₀ * 2 ^ k : ℕ) : ℝ) ≤ (⌊Y ^ 2⌋₊ : ℝ) by exact_mod_cast h1).trans
        ((Nat.floor_le (by positivity)).trans_eq hY2_eq)
    exact card_dyadic_shell_uniform_le hQ
      (Nat.le_mul_of_pos_right X₀ (Nat.one_le_pow _ _ (by omega)))
      hM_hi hZ10 hK_pos hK_le hη_pos hη_le hH'1 (fun n _ ↦ hc_mol_bd n) (E k)
      (fun p hp ↦ by
        have hp' := (Finset.mem_filter.mp hp).1
        rw [mem_exceptionalPrimChars] at hp'; exact ⟨by omega, hp'.2.1, hp'.2.2.1⟩)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have hcard_sum : ((exceptionalPrimChars Q (1 - η) H).card : ℝ) ≤
      ∑ k ∈ Finset.range K, ((E k).card : ℝ) := by
    have hc0 : (exceptionalPrimChars Q (1 - η) H).card ≤ (exceptionalPrimChars Q (1 - η) H').card :=
      Finset.card_le_card hsub_H'
    exact_mod_cast hc0.trans ((Finset.card_le_card hE_cover).trans Finset.card_biUnion_le)
  have hlogZ_bd : 1 + Real.log Z ≤
      2 * (1 + Real.log (3 * C_det)) * (1 + Real.log ((Q : ℝ) * (H + 1))) := by
    have hlog_QH_nn : 0 ≤ Real.log ((Q : ℝ) * (H + 1)) :=
      Real.log_nonneg (by nlinarith)
    have hlog_QH' : Real.log ((Q : ℝ) ^ 2 * H') ≤ 2 * Real.log ((Q : ℝ) * (H + 1)) := by
      have h1 : (Q : ℝ) ^ 2 * H' ≤ ((Q : ℝ) * (H + 1)) ^ 2 := by
        have : H' ≤ (H + 1) ^ 2 := hH'_le.trans (le_self_pow₀ (by linarith) (by omega))
        calc (Q : ℝ) ^ 2 * H' ≤ (Q : ℝ) ^ 2 * (H + 1) ^ 2 := by gcongr
          _ = ((Q : ℝ) * (H + 1)) ^ 2 := by ring
      calc Real.log ((Q : ℝ) ^ 2 * H') ≤ Real.log (((Q : ℝ) * (H + 1)) ^ 2) :=
            Real.log_le_log (by positivity) h1
        _ = 2 * Real.log ((Q : ℝ) * (H + 1)) := by rw [Real.log_pow]; norm_num
    have hZ_log : Real.log Z ≤ Real.log (3 * C_det) + Real.log ((Q : ℝ) ^ 2 * H') := by
      calc Real.log Z ≤ Real.log (3 * C_det * ((Q : ℝ) ^ 2 * H')) :=
            Real.log_le_log hZ_pos (by linarith)
        _ = Real.log (3 * C_det) + Real.log ((Q : ℝ) ^ 2 * H') :=
            Real.log_mul (by linarith) (by positivity)
    have hCdet_log : 0 ≤ Real.log (3 * C_det) := Real.log_nonneg (by linarith)
    nlinarith [mul_nonneg hCdet_log hlog_QH_nn]
  have hZ_rpow_bd : Z ^ (16 * η) ≤ (3 * C_det) ^ 2 * ((Q : ℝ) ^ 2 * (H + 1)) ^ (16 * η) := by
    have h1 : Z ^ (16 * η) ≤ (3 * C_det * ((Q : ℝ) ^ 2 * H')) ^ (16 * η) :=
      Real.rpow_le_rpow hZ_pos.le (by linarith) (by positivity)
    have h2 : (3 * C_det) ^ (16 * η) ≤ (3 * C_det) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h3 : ((Q : ℝ) ^ 2 * H') ^ (16 * η) ≤ ((Q : ℝ) ^ 2 * (H + 1)) ^ (16 * η) :=
      Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)
    calc Z ^ (16 * η) ≤ (3 * C_det * ((Q : ℝ) ^ 2 * H')) ^ (16 * η) := h1
      _ = (3 * C_det) ^ (16 * η) * ((Q : ℝ) ^ 2 * H') ^ (16 * η) :=
          Real.mul_rpow (by linarith) (by positivity)
      _ ≤ (3 * C_det) ^ (2 : ℝ) * ((Q : ℝ) ^ 2 * (H + 1)) ^ (16 * η) := by gcongr
      _ = (3 * C_det) ^ 2 * ((Q : ℝ) ^ 2 * (H + 1)) ^ (16 * η) := by norm_num
  have hlog_Z_nn : 0 ≤ 1 + Real.log Z := add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  calc ((exceptionalPrimChars Q (1 - η) H).card : ℝ)
      ≤ ∑ _k ∈ Finset.range K, (2 ^ 41 : ℝ) * H' * (1 + Real.log Z) ^ 7 * Z ^ (16 * η) :=
        hcard_sum.trans (Finset.sum_le_sum hEk_bd)
    _ = (K : ℝ) * ((2 ^ 41 : ℝ) * H' * (1 + Real.log Z) ^ 7 * Z ^ (16 * η)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (16 * (1 + Real.log Z)) *
          ((2 ^ 41 : ℝ) * H' * (1 + Real.log Z) ^ 7 * Z ^ (16 * η)) := by gcongr
    _ = (2 ^ 45 : ℝ) * H' * (1 + Real.log Z) ^ 8 * Z ^ (16 * η) := by ring
    _ ≤ (2 ^ 45 : ℝ) * (H + 1) *
          (2 * (1 + Real.log (3 * C_det)) * (1 + Real.log ((Q : ℝ) * (H + 1)))) ^ 8 *
          ((3 * C_det) ^ 2 * ((Q : ℝ) ^ 2 * (H + 1)) ^ (16 * η)) := by
        have hpow8 := pow_le_pow_left₀ hlog_Z_nn hlogZ_bd 8
        gcongr
    _ = C₀ * (H + 1) * (1 + Real.log ((Q : ℝ) * (H + 1))) ^ 8 *
          ((Q : ℝ) ^ 2 * (H + 1)) ^ (16 * η) := by
        dsimp [C₀]; ring

/-- **Varying-modulus zero-density bound for primitive Dirichlet `L`-functions at general height**:
for every `ε > 0`, there exist `η ∈ (0, 1 / 8]` and `C > 0` such that for all `Q ≥ 2` and all
`H ≥ 0`,
`((exceptionalPrimChars Q (1 - η) H).card : ℝ) ≤ C * (H + 1) ^ (1 + ε) * (Q : ℝ) ^ ε`. -/
theorem exists_card_exceptionalPrimChars_le {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 8 ∧ ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ) (H : ℝ), 2 ≤ Q → 0 ≤ H →
      ((exceptionalPrimChars Q (1 - η) H).card : ℝ) ≤
        C * (H + 1) ^ (1 + ε) * (Q : ℝ) ^ ε := by
  set η : ℝ := min (ε / 64) (1 / 8)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ 1 / 8 := min_le_right _ _
  have hη_eps : 32 * η ≤ ε / 2 := by have := min_le_left (ε / 64) (1 / 8); linarith
  have hη16_eps : 16 * η ≤ ε / 2 := by linarith
  obtain ⟨C₀, hC₀_pos, hunif⟩ := exists_card_exceptionalPrimChars_rpow_uniform_le
  obtain ⟨C_log, hC_log1, hpoly⟩ := exists_polylog_pow_le_rpow (show 0 < ε / 2 by positivity) 8
  refine ⟨η, hη_pos, hη_le, C₀ * C_log ^ 2, by positivity, fun Q H hQ hH ↦ ?_⟩
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have hH1_ge1 : 1 ≤ H + 1 := by linarith
  have hlog_prod : 1 + Real.log ((Q : ℝ) * (H + 1)) ≤
      (1 + Real.log (Q : ℝ)) * (1 + Real.log (H + 1)) := by
    rw [Real.log_mul hQ_pos.ne' (by linarith)]
    nlinarith [Real.log_nonneg hQ_ge1, Real.log_nonneg hH1_ge1]
  have hlog_nn : 0 ≤ 1 + Real.log ((Q : ℝ) * (H + 1)) :=
    add_nonneg zero_le_one (Real.log_nonneg (by nlinarith))
  have hpoly_prod : (1 + Real.log ((Q : ℝ) * (H + 1))) ^ 8 ≤
      C_log ^ 2 * (Q : ℝ) ^ (ε / 2) * (H + 1) ^ (ε / 2) := by
    have h1 := pow_le_pow_left₀ hlog_nn hlog_prod 8
    rw [mul_pow] at h1
    have h2 : (1 + Real.log (Q : ℝ)) ^ 8 ≤ C_log * (Q : ℝ) ^ (ε / 2) := hpoly hQ_ge1
    have h3 : (1 + Real.log (H + 1)) ^ 8 ≤ C_log * (H + 1) ^ (ε / 2) := hpoly hH1_ge1
    calc (1 + Real.log ((Q : ℝ) * (H + 1))) ^ 8
        ≤ (1 + Real.log (Q : ℝ)) ^ 8 * (1 + Real.log (H + 1)) ^ 8 := h1
      _ ≤ (C_log * (Q : ℝ) ^ (ε / 2)) * (C_log * (H + 1) ^ (ε / 2)) := by gcongr
      _ = C_log ^ 2 * (Q : ℝ) ^ (ε / 2) * (H + 1) ^ (ε / 2) := by ring
  have hrpow_prod : ((Q : ℝ) ^ 2 * (H + 1)) ^ (16 * η) ≤
      (Q : ℝ) ^ (ε / 2) * (H + 1) ^ (ε / 2) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (Q : ℝ) 2, ← Real.rpow_mul hQ_pos.le]
    have h1 : (Q : ℝ) ^ (((2 : ℕ) : ℝ) * (16 * η)) ≤ (Q : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num; linarith)
    have h2 : (H + 1) ^ (16 * η) ≤ (H + 1) ^ (ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hH1_ge1 hη16_eps
    gcongr
  have hQ_eps : (Q : ℝ) ^ (ε / 2) * (Q : ℝ) ^ (ε / 2) = (Q : ℝ) ^ ε := by
    rw [← Real.rpow_add hQ_pos]; congr 1; ring
  have hH_eps : (H + 1) * (H + 1) ^ (ε / 2) * (H + 1) ^ (ε / 2) = (H + 1) ^ (1 + ε) := by
    conv_lhs => lhs; lhs; rw [← Real.rpow_one (H + 1)]
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; congr 1; ring
  calc ((exceptionalPrimChars Q (1 - η) H).card : ℝ)
      ≤ C₀ * (H + 1) * (1 + Real.log ((Q : ℝ) * (H + 1))) ^ 8 *
          ((Q : ℝ) ^ 2 * (H + 1)) ^ (16 * η) := hunif hQ hη_pos hη_le hH
    _ ≤ C₀ * (H + 1) * (C_log ^ 2 * (Q : ℝ) ^ (ε / 2) * (H + 1) ^ (ε / 2)) *
          ((Q : ℝ) ^ (ε / 2) * (H + 1) ^ (ε / 2)) := by
        gcongr
    _ = (C₀ * C_log ^ 2) * ((H + 1) * (H + 1) ^ (ε / 2) * (H + 1) ^ (ε / 2)) *
          ((Q : ℝ) ^ (ε / 2) * (Q : ℝ) ^ (ε / 2)) := by ring
    _ = (C₀ * C_log ^ 2) * (H + 1) ^ (1 + ε) * (Q : ℝ) ^ ε := by rw [hH_eps, hQ_eps]

/-- **Polynomial-in-logarithm height specialization**: for every `ε > 0` and any `A, B ≥ 0`, there
exist `η ∈ (0, 1 / 8]` and `C > 0` such that for all `Q ≥ 2` and `0 ≤ H ≤ A * (1 + log Q)^B`,
`((exceptionalPrimChars Q (1 - η) H).card : ℝ) ≤ C * (Q : ℝ) ^ ε`. -/
theorem exists_card_exceptionalPrimChars_polylog_height_le {ε A B : ℝ}
    (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 8 ∧ ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ) (H : ℝ),
      2 ≤ Q → 0 ≤ H → H ≤ A * (1 + Real.log (Q : ℝ)) ^ B →
      ((exceptionalPrimChars Q (1 - η) H).card : ℝ) ≤ C * (Q : ℝ) ^ ε := by
  set ε₁ : ℝ := min (ε / 2) 1
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) zero_lt_one
  have hε₁_le_half : ε₁ ≤ ε / 2 := min_le_left _ _
  have hε₁_le_one : ε₁ ≤ 1 := min_le_right _ _
  obtain ⟨η, hη0, hη8, C₁, hC₁, hgen⟩ := exists_card_exceptionalPrimChars_le hε₁_pos
  set m : ℕ := 2 * Nat.ceil B
  obtain ⟨C_log, _, hpoly⟩ := exists_polylog_pow_le_rpow (show 0 < ε / 2 by positivity) m
  refine ⟨η, hη0, hη8, C₁ * (A + 1) ^ 2 * C_log, by positivity, fun Q H hQ hH hH_hi ↦ ?_⟩
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  set L : ℝ := 1 + Real.log (Q : ℝ)
  have hL_ge1 : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hQ_ge1]
  have hH1_le : H + 1 ≤ (A + 1) * L ^ B := by
    have hLB : 1 ≤ L ^ B := Real.one_le_rpow hL_ge1 hB
    nlinarith
  have hH1_pow : (H + 1) ^ (1 + ε₁) ≤ (A + 1) ^ 2 * C_log * (Q : ℝ) ^ (ε / 2) := by
    have h1 : (H + 1) ^ (1 + ε₁) ≤ (H + 1) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (H + 1) ^ (2 : ℝ) ≤ ((A + 1) * L ^ B) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by linarith) hH1_le 2
    have h3 : (L ^ B) ^ 2 ≤ C_log * (Q : ℝ) ^ (ε / 2) := by
      have hm_ge : 2 * B ≤ (m : ℝ) := by
        have := Nat.le_ceil B
        dsimp [m]; push_cast; linarith
      calc (L ^ B) ^ 2 = L ^ (B * 2) := by
            rw [← Real.rpow_natCast (L ^ B) 2, ← Real.rpow_mul (by linarith)]; norm_num
        _ ≤ L ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
        _ = L ^ m := Real.rpow_natCast L m
        _ ≤ C_log * (Q : ℝ) ^ (ε / 2) := hpoly hQ_ge1
    calc (H + 1) ^ (1 + ε₁) ≤ ((A + 1) * L ^ B) ^ 2 := h1.trans h2
      _ = (A + 1) ^ 2 * (L ^ B) ^ 2 := by ring
      _ ≤ (A + 1) ^ 2 * (C_log * (Q : ℝ) ^ (ε / 2)) := by gcongr
      _ = (A + 1) ^ 2 * C_log * (Q : ℝ) ^ (ε / 2) := by ring
  have hQ_rpow : (Q : ℝ) ^ ε₁ ≤ (Q : ℝ) ^ (ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le hQ_ge1 hε₁_le_half
  calc ((exceptionalPrimChars Q (1 - η) H).card : ℝ)
      ≤ C₁ * (H + 1) ^ (1 + ε₁) * (Q : ℝ) ^ ε₁ := hgen Q H hQ hH
    _ ≤ C₁ * ((A + 1) ^ 2 * C_log * (Q : ℝ) ^ (ε / 2)) * (Q : ℝ) ^ (ε / 2) := by gcongr
    _ = C₁ * (A + 1) ^ 2 * C_log * ((Q : ℝ) ^ (ε / 2) * (Q : ℝ) ^ (ε / 2)) := by ring
    _ = C₁ * (A + 1) ^ 2 * C_log * (Q : ℝ) ^ ε := by
        rw [← Real.rpow_add hQ_pos]; congr 2; ring

end PaperLib.DirichletCharacter
