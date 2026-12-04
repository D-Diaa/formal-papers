module

public import PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiTheta
public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Explicit Coefficients and Eichler–Zagier Monomial Map for Weak Jacobi Generators

Re-exports `WeakJacobiTheta` (`jacobiPhiNegTwo`, `jacobiPhiZero`), computes the exact
`q^0, q^1, q^2, q^3` Fourier coefficients of both generators (`jacobiPhiNegTwo_coeffs_le_three`,
`jacobiPhiZero_coeffs_le_three`), and constructs the `ℂ`-linear Eichler–Zagier monomial map
`TauCeti.eichlerZagierMap` from tuples of level-`1` modular forms into `weakJacobiSubmodule m`.

## Main declarations

- `TauCeti.jacobiPhiNegTwo_coeffs_le_three`, `TauCeti.jacobiPhiZero_coeffs_le_three`.
- `TauCeti.exists_hasJacobiSeries_modularForm_mul_generators`,
  `TauCeti.isWeakJacobiFormZero_modularForm_mul_generators`.
- `TauCeti.eichlerZagierMap`, `TauCeti.eichlerZagierMap_apply`,
  `TauCeti.exists_hasJacobiSeries_eichlerZagierMap`.
-/

public section

open Complex Filter Finset Topology
open UpperHalfPlane hiding I
open scoped BigOperators Manifold MatrixGroups ModularForm Real

local notation "𝕢" => Function.Periodic.qParam

namespace TauCeti

/-! ### 1. Explicit $q^0, q^1, q^2, q^3$ Fourier Coefficients -/

section ExplicitCoefficients

private lemma qParam_one_eq_exp' (τ : ℂ) : 𝕢 (1 : ℝ) τ = exp (2 * π * I * τ) := by
  simp [Function.Periodic.qParam]

private lemma norm_qParam_one_lt_one' (τ : ℍ) : ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1 := by
  rw [qParam_one_eq_exp']; exact UpperHalfPlane.norm_exp_two_pi_I_lt_one τ

private lemma norm_exp_pi_I_lt_one' {τ : ℂ} (hτ : 0 < τ.im) : ‖exp (π * I * τ)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have hre : (π * I * τ).re = -(π * τ.im) := by simp [Complex.mul_re]
  rw [hre]; nlinarith [Real.pi_pos]

private def cauchyMul (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

private def cauchySq (a : ℕ → ℂ) : ℕ → ℂ := cauchyMul a a

private def cauchyPow4 (a : ℕ → ℂ) : ℕ → ℂ := cauchySq (cauchySq a)

private lemma cauchyMul_le_three (a b : ℕ → ℂ) :
    cauchyMul a b 0 = a 0 * b 0 ∧
    cauchyMul a b 1 = a 0 * b 1 + a 1 * b 0 ∧
    cauchyMul a b 2 = a 0 * b 2 + a 1 * b 1 + a 2 * b 0 ∧
    cauchyMul a b 3 = a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [cauchyMul, Finset.sum_range_succ]

private lemma cauchyMul_four_to_six (a b : ℕ → ℂ) :
    cauchyMul a b 4 = a 0 * b 4 + a 1 * b 3 + a 2 * b 2 + a 3 * b 1 + a 4 * b 0 ∧
    cauchyMul a b 5 =
      a 0 * b 5 + a 1 * b 4 + a 2 * b 3 + a 3 * b 2 + a 4 * b 1 + a 5 * b 0 ∧
    cauchyMul a b 6 =
      a 0 * b 6 + a 1 * b 5 + a 2 * b 4 + a 3 * b 3 + a 4 * b 2 + a 5 * b 1 + a 6 * b 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [cauchyMul, Finset.sum_range_succ]

private lemma coeff_eq_of_hasSum_qParam {g : ℍ → ℂ} {a b : ℕ → ℂ}
    (ha : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) (g τ))
    (hb : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ b n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) (g τ)) : a = b := by
  have mk : ∀ u : ℕ → ℂ, (∀ τ : ℍ, HasSum (fun n ↦ u n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) (g τ)) →
      IsWeakJacobiExpansion (fun τ _ ↦ g τ) (fun n l ↦ if l = 0 then u n else 0) :=
    fun u hu ↦ (isWeakJacobiExpansion_iff _ _).mpr ⟨fun n _ ↦ u n, fun n z ↦ by
      have h := hasSum_single (0 : ℤ) (f := fun l : ℤ ↦ (if l = 0 then u n else 0) *
        exp (2 * π * I * (l : ℂ) * z)) (fun l hl ↦ by simp [hl])
      simpa using h, fun τ _ ↦ hu τ⟩
  funext n; simpa using congrFun (congrFun ((mk a ha).unique (mk b hb)) n) 0

private lemma coeff_eq_of_hasSum_disk {G : ℂ → ℂ} {a b : ℕ → ℂ}
    (ha : ∀ s : ℂ, ‖s‖ < 1 → HasSum (fun n : ℕ ↦ a n * s ^ n) (G s))
    (hb : ∀ s : ℂ, ‖s‖ < 1 → HasSum (fun n : ℕ ↦ b n * s ^ n) (G s)) : a = b :=
  coeff_eq_of_hasSum_qParam
    (fun τ ↦ ha _ (norm_qParam_one_lt_one' τ)) (fun τ ↦ hb _ (norm_qParam_one_lt_one' τ))

private lemma hasSum_disk_cauchyMul {F G : ℂ → ℂ} {a b : ℕ → ℂ}
    (ha : ∀ s : ℂ, ‖s‖ < 1 → HasSum (fun n : ℕ ↦ a n * s ^ n) (F s))
    (hb : ∀ s : ℂ, ‖s‖ < 1 → HasSum (fun n : ℕ ↦ b n * s ^ n) (G s))
    {s : ℂ} (hs : ‖s‖ < 1) :
    HasSum (fun n : ℕ ↦ cauchyMul a b n * s ^ n) (F s * G s) := by
  have hprod := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_diskSeries ha hs) (summable_norm_diskSeries hb hs)
  rw [(ha s hs).tsum_eq, (hb s hs).tsum_eq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [cauchyMul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show s ^ n = s ^ k * s ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' hk']]; ring

private lemma hasSum_disk_cauchyPow4 {F : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ s : ℂ, ‖s‖ < 1 → HasSum (fun n : ℕ ↦ a n * s ^ n) (F s))
    {s : ℂ} (hs : ‖s‖ < 1) :
    HasSum (fun n : ℕ ↦ cauchyPow4 a n * s ^ n) (F s ^ 4) := by
  have h2 := fun t (ht : ‖t‖ < 1) ↦ hasSum_disk_cauchyMul ha ha ht
  have h4 := hasSum_disk_cauchyMul h2 h2 hs
  simpa only [cauchyPow4, cauchySq, show F s * F s * (F s * F s) = F s ^ 4 by ring] using h4

private lemma hasSum_qParam_cauchyMul {F G : ℍ → ℂ} {a b : ℕ → ℂ}
    (ha : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) (F τ))
    (hb : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ b n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) (G τ)) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ cauchyMul a b n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) (F τ * G τ) := by
  have hnorm : ∀ (h : ℍ → ℂ) (u : ℕ → ℂ),
      (∀ ξ : ℍ, HasSum (fun n : ℕ ↦ u n * 𝕢 (1 : ℝ) (ξ : ℂ) ^ n) (h ξ)) →
      Summable fun n : ℕ ↦ ‖u n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n‖ := fun h u hu ↦ by
    let τ' : ℍ := ⟨(τ : ℂ) / 2, by simp [τ.im_pos]⟩
    have hqsq : 𝕢 (1 : ℝ) (τ : ℂ) = 𝕢 (1 : ℝ) (τ' : ℂ) ^ 2 := by
      simp only [qParam_one_eq_exp', τ', sq, ← Complex.exp_add]; congr 1; ring
    have ht := (hu τ').summable.tendsto_cofinite_zero.norm
    rw [norm_zero] at ht
    have hbd : ∀ᶠ n : ℕ in cofinite, ‖u n * 𝕢 (1 : ℝ) (τ' : ℂ) ^ n‖ ≤ 1 :=
      (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    refine Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ ^ n)
      (summable_geometric_of_lt_one (norm_nonneg _) (norm_qParam_one_lt_one' τ'))
      (hbd.mono fun n hn ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), hqsq, ← pow_mul, mul_comm 2 n, pow_mul, sq,
      ← mul_assoc, norm_mul, norm_pow]
    calc ‖u n * 𝕢 (1 : ℝ) (τ' : ℂ) ^ n‖ * ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ ^ n
        ≤ 1 * ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ ^ n := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ ^ n := one_mul _
  have hprod := hasSum_sum_range_mul_of_summable_norm (hnorm F a ha) (hnorm G b hb)
  rw [(ha τ).tsum_eq, (hb τ).tsum_eq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [cauchyMul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show 𝕢 (1 : ℝ) (τ : ℂ) ^ n = 𝕢 (1 : ℝ) (τ : ℂ) ^ k * 𝕢 (1 : ℝ) (τ : ℂ) ^ (n - k) by
    rw [← pow_add, Nat.add_sub_cancel' hk']]; ring

private def arithCoeff (a b : ℕ) (w : ℂ) (n : ℕ) : ℂ :=
  ∑ S ∈ (Finset.range n).powerset.filter (fun S ↦ ∑ k ∈ S, (a * k + b) = n), (-w) ^ S.card

private lemma arithCoeff_one (w : ℂ) :
    arithCoeff 1 1 w 0 = 1 ∧ arithCoeff 1 1 w 1 = -w ∧
    arithCoeff 1 1 w 2 = -w ∧ arithCoeff 1 1 w 3 = w ^ 2 - w := by
  have h0 : (Finset.range 0).powerset.filter (fun S ↦ ∑ k ∈ S, (1 * k + 1) = 0) = {∅} := by decide
  have h1 : (Finset.range 1).powerset.filter (fun S ↦ ∑ k ∈ S, (1 * k + 1) = 1) = {{0}} := by decide
  have h2 : (Finset.range 2).powerset.filter (fun S ↦ ∑ k ∈ S, (1 * k + 1) = 2) = {{1}} := by decide
  have h3 : (Finset.range 3).powerset.filter (fun S ↦ ∑ k ∈ S, (1 * k + 1) = 3) =
      {{2}, {0, 1}} := by decide
  refine ⟨by rw [arithCoeff, h0]; simp, by rw [arithCoeff, h1]; simp,
    by rw [arithCoeff, h2]; simp, ?_⟩
  rw [arithCoeff, h3, Finset.sum_pair (by decide : ({2} : Finset ℕ) ≠ {0, 1}),
    Finset.card_singleton, pow_one, show ({0, 1} : Finset ℕ).card = 2 by decide, neg_sq]; ring

private lemma arithCoeff_two (w : ℂ) :
    arithCoeff 2 1 w 0 = 1 ∧ arithCoeff 2 1 w 1 = -w ∧ arithCoeff 2 1 w 2 = 0 ∧
    arithCoeff 2 1 w 3 = -w ∧ arithCoeff 2 1 w 4 = w ^ 2 ∧
    arithCoeff 2 1 w 5 = -w ∧ arithCoeff 2 1 w 6 = w ^ 2 := by
  have h0 : (Finset.range 0).powerset.filter (fun S ↦ ∑ k ∈ S, (2 * k + 1) = 0) = {∅} := by decide
  have h1 : (Finset.range 1).powerset.filter (fun S ↦ ∑ k ∈ S, (2 * k + 1) = 1) = {{0}} := by decide
  have h2 : (Finset.range 2).powerset.filter (fun S ↦ ∑ k ∈ S, (2 * k + 1) = 2) = ∅ := by decide
  have h3 : (Finset.range 3).powerset.filter (fun S ↦ ∑ k ∈ S, (2 * k + 1) = 3) = {{1}} := by decide
  have h4 : (Finset.range 4).powerset.filter (fun S ↦ ∑ k ∈ S, (2 * k + 1) = 4) =
      {{0, 1}} := by decide
  have h5 : (Finset.range 5).powerset.filter (fun S ↦ ∑ k ∈ S, (2 * k + 1) = 5) = {{2}} := by decide
  have h6 : (Finset.range 6).powerset.filter (fun S ↦ ∑ k ∈ S, (2 * k + 1) = 6) =
      {{0, 2}} := by decide
  refine ⟨by rw [arithCoeff, h0]; simp, by rw [arithCoeff, h1]; simp,
    by rw [arithCoeff, h2]; simp, by rw [arithCoeff, h3]; simp,
    by rw [arithCoeff, h4]; simp [show ({0, 1} : Finset ℕ).card = 2 by decide],
    by rw [arithCoeff, h5]; simp,
    by rw [arithCoeff, h6]; simp [show ({0, 2} : Finset ℕ).card = 2 by decide]⟩

private lemma cauchySq_arithOne (w : ℂ) :
    cauchySq (arithCoeff 1 1 w) 0 = 1 ∧
    cauchySq (arithCoeff 1 1 w) 1 = -2 * w ∧
    cauchySq (arithCoeff 1 1 w) 2 = w ^ 2 - 2 * w ∧
    cauchySq (arithCoeff 1 1 w) 3 = 4 * w ^ 2 - 2 * w := by
  obtain ⟨h0, h1, h2, h3⟩ := arithCoeff_one w
  obtain ⟨c0, c1, c2, c3⟩ := cauchyMul_le_three (arithCoeff 1 1 w) (arithCoeff 1 1 w)
  refine ⟨by rw [cauchySq, c0, h0]; ring, by rw [cauchySq, c1, h0, h1]; ring,
    by rw [cauchySq, c2, h0, h1, h2]; ring, by rw [cauchySq, c3, h0, h1, h2, h3]; ring⟩

private lemma cauchyPow4_arithOne (w : ℂ) :
    cauchyPow4 (arithCoeff 1 1 w) 0 = 1 ∧
    cauchyPow4 (arithCoeff 1 1 w) 1 = -4 * w ∧
    cauchyPow4 (arithCoeff 1 1 w) 2 = 6 * w ^ 2 - 4 * w ∧
    cauchyPow4 (arithCoeff 1 1 w) 3 = -4 * w ^ 3 + 16 * w ^ 2 - 4 * w := by
  obtain ⟨s0, s1, s2, s3⟩ := cauchySq_arithOne w
  obtain ⟨c0, c1, c2, c3⟩ :=
    cauchyMul_le_three (cauchySq (arithCoeff 1 1 w)) (cauchySq (arithCoeff 1 1 w))
  refine ⟨by rw [cauchyPow4, cauchySq, c0, s0]; ring,
    by rw [cauchyPow4, cauchySq, c1, s0, s1]; ring,
    by rw [cauchyPow4, cauchySq, c2, s0, s1, s2]; ring,
    by rw [cauchyPow4, cauchySq, c3, s0, s1, s2, s3]; ring⟩

private lemma cauchySq_arithTwo (w : ℂ) :
    cauchySq (arithCoeff 2 1 w) 0 = 1 ∧
    cauchySq (arithCoeff 2 1 w) 1 = -2 * w ∧
    cauchySq (arithCoeff 2 1 w) 2 = w ^ 2 ∧
    cauchySq (arithCoeff 2 1 w) 3 = -2 * w ∧
    cauchySq (arithCoeff 2 1 w) 4 = 4 * w ^ 2 ∧
    cauchySq (arithCoeff 2 1 w) 5 = -2 * w ^ 3 - 2 * w ∧
    cauchySq (arithCoeff 2 1 w) 6 = 5 * w ^ 2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := arithCoeff_two w
  obtain ⟨c0, c1, c2, c3⟩ := cauchyMul_le_three (arithCoeff 2 1 w) (arithCoeff 2 1 w)
  obtain ⟨c4, c5, c6⟩ := cauchyMul_four_to_six (arithCoeff 2 1 w) (arithCoeff 2 1 w)
  refine ⟨by rw [cauchySq, c0, h0]; ring, by rw [cauchySq, c1, h0, h1]; ring,
    by rw [cauchySq, c2, h0, h1, h2]; ring, by rw [cauchySq, c3, h0, h1, h2, h3]; ring,
    by rw [cauchySq, c4, h0, h1, h2, h3, h4]; ring,
    by rw [cauchySq, c5, h0, h1, h2, h3, h4, h5]; ring,
    by rw [cauchySq, c6, h0, h1, h2, h3, h4, h5, h6]; ring⟩

private lemma cauchyPow4_arithTwo_one :
    cauchyPow4 (arithCoeff 2 1 1) 0 = 1 ∧
    cauchyPow4 (arithCoeff 2 1 1) 1 = -4 ∧
    cauchyPow4 (arithCoeff 2 1 1) 2 = 6 ∧
    cauchyPow4 (arithCoeff 2 1 1) 3 = -8 ∧
    cauchyPow4 (arithCoeff 2 1 1) 4 = 17 ∧
    cauchyPow4 (arithCoeff 2 1 1) 5 = -28 ∧
    cauchyPow4 (arithCoeff 2 1 1) 6 = 38 := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := cauchySq_arithTwo 1
  obtain ⟨c0, c1, c2, c3⟩ :=
    cauchyMul_le_three (cauchySq (arithCoeff 2 1 1)) (cauchySq (arithCoeff 2 1 1))
  obtain ⟨c4, c5, c6⟩ :=
    cauchyMul_four_to_six (cauchySq (arithCoeff 2 1 1)) (cauchySq (arithCoeff 2 1 1))
  refine ⟨by rw [cauchyPow4, cauchySq, c0, s0]; norm_num,
    by rw [cauchyPow4, cauchySq, c1, s0, s1]; norm_num,
    by rw [cauchyPow4, cauchySq, c2, s0, s1, s2]; norm_num,
    by rw [cauchyPow4, cauchySq, c3, s0, s1, s2, s3]; norm_num,
    by rw [cauchyPow4, cauchySq, c4, s0, s1, s2, s3, s4]; norm_num,
    by rw [cauchyPow4, cauchySq, c5, s0, s1, s2, s3, s4, s5]; norm_num,
    by rw [cauchyPow4, cauchySq, c6, s0, s1, s2, s3, s4, s5, s6]; norm_num⟩

private lemma laurent_sym3_extract {f : ℂ → ℂ} {c : ℤ → ℂ} {a₃ a₂ a₁ a₀ : ℂ}
    (hc : ∀ z, HasSum (fun l : ℤ ↦ c l * exp (2 * π * I * (l : ℂ) * z)) (f z))
    (heq : ∀ z, f z = a₃ * exp (2 * π * I * z) ^ 3 + a₂ * exp (2 * π * I * z) ^ 2 +
      a₁ * exp (2 * π * I * z) + a₀ + a₁ * exp (-2 * π * I * z) +
      a₂ * exp (-2 * π * I * z) ^ 2 + a₃ * exp (-2 * π * I * z) ^ 3) :
    ∀ l : ℤ, c l = if l = 3 ∨ l = -3 then a₃ else if l = 2 ∨ l = -2 then a₂ else
      if l = 1 ∨ l = -1 then a₁ else if l = 0 then a₀ else 0 := by
  let a : ℤ → ℂ := fun l ↦ if l = 3 ∨ l = -3 then a₃ else if l = 2 ∨ l = -2 then a₂ else
    if l = 1 ∨ l = -1 then a₁ else if l = 0 then a₀ else 0
  have hB : ∀ l : ℤ, 3 < l.natAbs → a l = 0 := fun l hl ↦ by
    simp only [a]; split_ifs <;> first | rfl | omega
  have hIcc3 : Finset.Icc (-3 : ℤ) 3 = {-3, -2, -1, 0, 1, 2, 3} := by decide
  have hexp : ∀ z : ℂ,
      exp (2 * π * I * (-3 : ℂ) * z) = exp (-2 * π * I * z) ^ 3 ∧
      exp (2 * π * I * (-2 : ℂ) * z) = exp (-2 * π * I * z) ^ 2 ∧
      exp (2 * π * I * (-1 : ℂ) * z) = exp (-2 * π * I * z) ∧
      exp (2 * π * I * (1 : ℂ) * z) = exp (2 * π * I * z) ∧
      exp (2 * π * I * (2 : ℂ) * z) = exp (2 * π * I * z) ^ 2 ∧
      exp (2 * π * I * (3 : ℂ) * z) = exp (2 * π * I * z) ^ 3 := fun z ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    · rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    · congr 1; ring
    · congr 1; ring
    · rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    · rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have he₁ : IsWeakJacobiExpansion (fun _ z ↦ f z) (fun n l ↦ if n = 0 then c l else 0) :=
    (isWeakJacobiExpansion_iff _ _).mpr ⟨fun n z ↦ if n = 0 then f z else 0,
      fun n z ↦ by by_cases hn : n = 0 <;> simp [hn, hc z, hasSum_zero],
      fun τ z ↦ by
        have h := hasSum_single (0 : ℕ)
          (f := fun n ↦ (if n = 0 then f z else 0) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)
          (fun n hn ↦ by simp [hn])
        simpa using h⟩
  have he₂ : IsWeakJacobiExpansion (fun _ z ↦ f z) (fun n l ↦ if n = 0 then a l else 0) :=
    (isWeakJacobiExpansion_iff _ _).mpr ⟨fun n z ↦ if n = 0 then f z else 0,
      fun n z ↦ by
        by_cases hn : n = 0
        · simp only [hn, ite_true]
          have hsum : HasSum (fun l : ℤ ↦ a l * exp (2 * π * I * (l : ℂ) * z))
              (∑ l ∈ Finset.Icc (-3 : ℤ) 3, a l * exp (2 * π * I * (l : ℂ) * z)) := by
            refine hasSum_sum_of_ne_finset_zero fun l hl ↦ ?_
            simp only [Finset.mem_Icc, not_and_or, not_le] at hl
            rw [hB l (by omega), zero_mul]
          have hfeq : ∑ l ∈ Finset.Icc (-3 : ℤ) 3, a l * exp (2 * π * I * (l : ℂ) * z) = f z := by
            obtain ⟨e1, e2, e3, _, e5, e6⟩ := hexp z
            rw [hIcc3]
            simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
              Finset.sum_singleton, OfNat.ofNat_ne_zero, Int.reduceNeg, Int.reduceEq, or_self,
              or_true, or_false, not_false_eq_true, a, ite_true, ite_false,
              Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, mul_zero, zero_mul,
              Complex.exp_zero, mul_one, e1, e2, e3, e5, e6, heq z]
            ring
          rwa [hfeq] at hsum
        · simp [hn, hasSum_zero],
      fun τ z ↦ by
        have h := hasSum_single (0 : ℕ)
          (f := fun n ↦ (if n = 0 then f z else 0) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)
          (fun n hn ↦ by simp [hn])
        simpa using h⟩
  intro l; simpa [a] using congrFun (congrFun (he₁.unique he₂) 0) l

/-- Explicit $q^0, q^1, q^2, q^3$ Fourier coefficients of $\varphi_{-2, 1}$. -/
theorem jacobiPhiNegTwo_coeffs_le_three {c : ℕ → ℤ → ℂ}
    (hc : IsWeakJacobiExpansion jacobiPhiNegTwo c) :
    (∀ l : ℤ, c 0 l = if l = 1 ∨ l = -1 then 1 else if l = 0 then -2 else 0) ∧
    (∀ l : ℤ, c 1 l = if l = 2 ∨ l = -2 then -2 else if l = 1 ∨ l = -1 then 8 else
      if l = 0 then -12 else 0) ∧
    (∀ l : ℤ, c 2 l = if l = 3 ∨ l = -3 then 1 else if l = 2 ∨ l = -2 then -12 else
      if l = 1 ∨ l = -1 then 39 else if l = 0 then -56 else 0) ∧
    (∀ l : ℤ, c 3 l = if l = 3 ∨ l = -3 then 8 else if l = 2 ∨ l = -2 then -56 else
      if l = 1 ∨ l = -1 then 152 else if l = 0 then -208 else 0) := by
  obtain ⟨f, hf, hq⟩ := (isWeakJacobiExpansion_iff _ _).mp hc
  have hf_vals : ∀ z : ℂ,
      let y := exp (2 * π * I * z); let yi := exp (-2 * π * I * z)
      f 0 z = y - 2 + yi ∧
      f 1 z = -2 * y ^ 2 + 8 * y - 12 + 8 * yi - 2 * yi ^ 2 ∧
      f 2 z = y ^ 3 - 12 * y ^ 2 + 39 * y - 56 + 39 * yi - 12 * yi ^ 2 + yi ^ 3 ∧
      f 3 z = 8 * y ^ 3 - 56 * y ^ 2 + 152 * y - 208 + 152 * yi - 56 * yi ^ 2 + 8 * yi ^ 3 := by
    intro z y yi
    have hyi : y * yi = 1 := by
      simp only [y, yi, ← Complex.exp_add, show 2 * π * I * z + -2 * π * I * z = 0 by ring,
        Complex.exp_zero]
    have hp : ∀ w q : ℂ, ‖q‖ < 1 →
        HasSum (fun n : ℕ ↦ arithCoeff 1 1 w n * q ^ n) (∏' k : ℕ, (1 - q ^ (k + 1) * w)) :=
      fun w q hq1 ↦ by
        simpa [arithCoeff, one_mul] using
          hasSum_tprod_one_sub_arith (a := 1) (b := 1) le_rfl le_rfl w q hq1
    have hRHS : ∀ τ : ℍ, HasSum (fun n : ℕ ↦
        ((y - 2 + yi) * cauchyMul (cauchySq (arithCoeff 1 1 y))
          (cauchySq (arithCoeff 1 1 yi)) n) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)
        ((∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1))) ^ 4 * jacobiPhiNegTwo τ z) := fun τ ↦ by
      have hq1 := norm_qParam_one_lt_one' τ
      have hE : (∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1))) ^ 4 ≠ 0 :=
        pow_ne_zero 4 (tprod_one_sub_pow_ne_zero hq1)
      have hmul : (∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1))) ^ 4 * jacobiPhiNegTwo τ z =
          (y - 2 + yi) * (((∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) * y)) *
              (∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) * y))) *
            ((∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) * yi)) *
              (∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) * yi)))) := by
        rw [jacobiPhiNegTwo_def, mul_div_cancel₀ _ hE, qTheta_eq_mul_tprod_mul_tprod hq1]
        have hinv : y⁻¹ = yi := by simp only [y, yi, ← Complex.exp_neg]; congr 1; ring
        have hpre : yi * (1 - y) ^ 2 = y - 2 + yi := by linear_combination (y - 2) * hyi
        change yi * ((1 - y) * ((∏' n : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1) * y)) *
            (∏' n : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1) * y⁻¹)))) ^ 2 = _
        rw [hinv, ← hpre]; ring
      rw [hmul]
      have hPM := (hasSum_disk_cauchyMul
        (fun s hs ↦ hasSum_disk_cauchyMul (hp y) (hp y) hs)
        (fun s hs ↦ hasSum_disk_cauchyMul (hp yi) (hp yi) hs) hq1).mul_left (y - 2 + yi)
      exact hPM.congr_fun fun n ↦ by simp only [cauchySq]; ring
    have hE4 : ∀ ξ : ℍ, HasSum (fun n : ℕ ↦ cauchyPow4 (arithCoeff 1 1 1) n *
        𝕢 (1 : ℝ) (ξ : ℂ) ^ n) ((∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (ξ : ℂ) ^ (k + 1))) ^ 4) := fun ξ ↦
      hasSum_disk_cauchyPow4 (F := fun q : ℂ ↦ ∏' k : ℕ, (1 - q ^ (k + 1)))
        (fun q hq1 ↦ by simpa only [mul_one] using hp 1 q hq1) (norm_qParam_one_lt_one' ξ)
    have hcoeff := coeff_eq_of_hasSum_qParam
      (fun τ ↦ hasSum_qParam_cauchyMul hE4 (fun ξ ↦ hq ξ z) τ) hRHS
    obtain ⟨e0, e1, e2, e3⟩ := cauchyPow4_arithOne 1
    obtain ⟨sy0, sy1, sy2, sy3⟩ := cauchySq_arithOne y
    obtain ⟨si0, si1, si2, si3⟩ := cauchySq_arithOne yi
    obtain ⟨l0, l1, l2, l3⟩ := cauchyMul_le_three (cauchyPow4 (arithCoeff 1 1 1)) (fun n ↦ f n z)
    obtain ⟨r0, r1, r2, r3⟩ :=
      cauchyMul_le_three (cauchySq (arithCoeff 1 1 y)) (cauchySq (arithCoeff 1 1 yi))
    have h0 := congrFun hcoeff 0; have h1 := congrFun hcoeff 1
    have h2 := congrFun hcoeff 2; have h3 := congrFun hcoeff 3
    rw [l0, r0, e0, sy0, si0] at h0
    rw [l1, r1, e0, e1, sy0, sy1, si0, si1] at h1
    rw [l2, r2, e0, e1, e2, sy0, sy1, sy2, si0, si1, si2] at h2
    rw [l3, r3, e0, e1, e2, e3, sy0, sy1, sy2, sy3, si0, si1, si2, si3] at h3
    have hf0 : f 0 z = y - 2 + yi := by linear_combination h0
    have hf1 : f 1 z = -2 * y ^ 2 + 8 * y - 12 + 8 * yi - 2 * yi ^ 2 := by
      linear_combination h1 + 4 * hf0 - 4 * hyi
    have hf2 : f 2 z = y ^ 3 - 12 * y ^ 2 + 39 * y - 56 + 39 * yi - 12 * yi ^ 2 + yi ^ 3 := by
      linear_combination h2 + 4 * hf1 - 2 * hf0 + (-12 + 5 * yi + 5 * y) * hyi
    have hf3 : f 3 z = 8 * y ^ 3 - 56 * y ^ 2 + 152 * y - 208 + 152 * yi - 56 * yi ^ 2 +
        8 * yi ^ 3 := by
      linear_combination h3 + 4 * hf2 - 2 * hf1 - 8 * hf0 +
        (-24 + 16 * yi - 2 * yi ^ 2 + 16 * y - 4 * y * yi - 2 * y ^ 2) * hyi
    exact ⟨hf0, hf1, hf2, hf3⟩
  refine ⟨fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_⟩
  · have h := laurent_sym3_extract (hf 0) (a₃ := 0) (a₂ := 0) (a₁ := 1) (a₀ := -2)
      (fun z ↦ by rw [(hf_vals z).1]; ring) l
    rw [h]; split_ifs <;> first | rfl | omega
  · have h := laurent_sym3_extract (hf 1) (a₃ := 0) (a₂ := -2) (a₁ := 8) (a₀ := -12)
      (fun z ↦ by rw [(hf_vals z).2.1]; ring) l
    rw [h]; split_ifs <;> first | rfl | omega
  · exact laurent_sym3_extract (hf 2) (a₃ := 1) (a₂ := -12) (a₁ := 39) (a₀ := -56)
      (fun z ↦ by rw [(hf_vals z).2.2.1]; ring) l
  · exact laurent_sym3_extract (hf 3) (a₃ := 8) (a₂ := -56) (a₁ := 152) (a₀ := -208)
      (fun z ↦ by rw [(hf_vals z).2.2.2]; ring) l

/-- Explicit $q^0, q^1, q^2, q^3$ Fourier coefficients of $\varphi_{0, 1}$. -/
theorem jacobiPhiZero_coeffs_le_three {c : ℕ → ℤ → ℂ}
    (hc : IsWeakJacobiExpansion jacobiPhiZero c) :
    (∀ l : ℤ, c 0 l = if l = 1 ∨ l = -1 then 1 else if l = 0 then 10 else 0) ∧
    (∀ l : ℤ, c 1 l = if l = 2 ∨ l = -2 then 10 else if l = 1 ∨ l = -1 then -64 else
      if l = 0 then 108 else 0) ∧
    (∀ l : ℤ, c 2 l = if l = 3 ∨ l = -3 then 1 else if l = 2 ∨ l = -2 then 108 else
      if l = 1 ∨ l = -1 then -513 else if l = 0 then 808 else 0) ∧
    (∀ l : ℤ, c 3 l = if l = 3 ∨ l = -3 then -64 else if l = 2 ∨ l = -2 then 808 else
      if l = 1 ∨ l = -1 then -2752 else if l = 0 then 4016 else 0) := by
  obtain ⟨f, hf, hq⟩ := (isWeakJacobiExpansion_iff _ _).mp hc
  have hf_vals : ∀ z : ℂ,
      let y := exp (2 * π * I * z); let yi := exp (-2 * π * I * z)
      f 0 z = y + 10 + yi ∧
      f 1 z = 10 * y ^ 2 - 64 * y + 108 - 64 * yi + 10 * yi ^ 2 ∧
      f 2 z = y ^ 3 + 108 * y ^ 2 - 513 * y + 808 - 513 * yi + 108 * yi ^ 2 + yi ^ 3 ∧
      f 3 z = -64 * y ^ 3 + 808 * y ^ 2 - 2752 * y + 4016 - 2752 * yi + 808 * yi ^ 2 -
        64 * yi ^ 3 := by
    intro z y yi
    have hyi : y * yi = 1 := by
      simp only [y, yi, ← Complex.exp_add, show 2 * π * I * z + -2 * π * I * z = 0 by ring,
        Complex.exp_zero]
    have hp1 : ∀ w q : ℂ, ‖q‖ < 1 →
        HasSum (fun n : ℕ ↦ arithCoeff 1 1 (-w) n * q ^ n) (∏' k : ℕ, (1 + q ^ (k + 1) * w)) :=
      fun w q hq1 ↦ by
        simpa [arithCoeff, one_mul, mul_neg, sub_neg_eq_add] using
          hasSum_tprod_one_sub_arith (a := 1) (b := 1) le_rfl le_rfl (-w) q hq1
    have hp2 : ∀ w s : ℂ, ‖s‖ < 1 →
        HasSum (fun m : ℕ ↦ arithCoeff 2 1 w m * s ^ m) (∏' k : ℕ, (1 - s ^ (2 * k + 1) * w)) :=
      fun w s hs ↦ hasSum_tprod_one_sub_arith (a := 2) (b := 1) (by omega) le_rfl w s hs
    -- Part A: `q^0..q^3` coefficients `c2` of the `q`-product term `G2 (𝕢 1 τ)`.
    let G2 : ℂ → ℂ := fun q ↦
      (y + 2 + yi) * (∏' k : ℕ, (1 + q ^ (k + 1) * y)) ^ 2 *
        (∏' k : ℕ, (1 + q ^ (k + 1) * yi)) ^ 2 * ((∏' k : ℕ, (1 + q ^ (k + 1))) ^ 4)⁻¹
    obtain ⟨c2, h2⟩ : ∃ a : ℕ → ℂ, ∀ τ : ℍ,
        HasSum (fun n : ℕ ↦ a n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) (G2 (𝕢 (1 : ℝ) (τ : ℂ))) := by
      have hG2_diff : DifferentiableOn ℂ G2 (Metric.ball 0 1) := by
        have hP : ∀ w : ℂ, DifferentiableOn ℂ (fun q : ℂ ↦ ∏' k : ℕ, (1 + q ^ (k + 1) * w))
            (Metric.ball 0 1) := fun w ↦ by
          have h := differentiableOn_tprod_one_sub_pow_mul Metric.isOpen_ball differentiableOn_id
            (fun q hq1 ↦ mem_ball_zero_iff.mp hq1) (differentiableOn_const (-w))
          simpa only [id_eq, mul_neg, sub_neg_eq_add] using h
        have hEp_diff : DifferentiableOn ℂ (fun q : ℂ ↦ ∏' k : ℕ, (1 + q ^ (k + 1)))
            (Metric.ball 0 1) := by simpa only [mul_one] using hP 1
        exact ((((differentiableOn_const _).mul ((hP y).pow 2)).mul ((hP yi).pow 2)).mul
          ((hEp_diff.pow 4).inv fun q hq1 ↦
            pow_ne_zero 4 (tprod_one_add_pow_ne_zero (mem_ball_zero_iff.mp hq1))))
      obtain ⟨a, _, ha⟩ := hasJacobiSeries_of_differentiableOn_ball hG2_diff
      obtain ⟨g, hg, hqg⟩ := (isWeakJacobiExpansion_iff _ _).mp ha.isWeakJacobiExpansion
      refine ⟨a, fun τ ↦ ?_⟩
      have hg_eq : ∀ n, g n 0 = a n := fun n ↦ by
        have h := hasSum_single (0 : ℤ) (f := fun l : ℤ ↦ (if l = 0 then a n else 0) *
          exp (2 * π * I * (l : ℂ) * 0)) (fun l hl ↦ by simp [hl])
        exact (hg n 0).unique (by simpa using h)
      simpa only [hg_eq] using hqg τ 0
    have hEp4 : ∀ ξ : ℍ, HasSum (fun n : ℕ ↦ cauchyPow4 (arithCoeff 1 1 (-1)) n *
        𝕢 (1 : ℝ) (ξ : ℂ) ^ n) ((∏' k : ℕ, (1 + 𝕢 (1 : ℝ) (ξ : ℂ) ^ (k + 1))) ^ 4) := fun ξ ↦
      hasSum_disk_cauchyPow4 (F := fun q : ℂ ↦ ∏' k : ℕ, (1 + q ^ (k + 1)))
        (fun q hq1 ↦ by simpa only [mul_one] using hp1 1 q hq1) (norm_qParam_one_lt_one' ξ)
    have hc2_rel := coeff_eq_of_hasSum_qParam
      (b := fun n : ℕ ↦ (y + 2 + yi) * cauchyMul (cauchySq (arithCoeff 1 1 (-y)))
        (cauchySq (arithCoeff 1 1 (-yi))) n)
      (fun τ ↦ hasSum_qParam_cauchyMul hEp4 h2 τ)
      (fun τ ↦ by
        have hq1 := norm_qParam_one_lt_one' τ
        have hEp : (∏' k : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1))) ^ 4 ≠ 0 :=
          pow_ne_zero 4 (tprod_one_add_pow_ne_zero hq1)
        have hmul : (∏' k : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1))) ^ 4 * G2 (𝕢 (1 : ℝ) (τ : ℂ)) =
            (y + 2 + yi) * (((∏' k : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) * y)) *
                (∏' k : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) * y))) *
              ((∏' k : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) * yi)) *
                (∏' k : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) * yi)))) := by
          simp only [G2]
          rw [mul_comm ((∏' k : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1))) ^ 4), mul_assoc,
            inv_mul_cancel₀ hEp, mul_one]; ring
        rw [hmul]
        have hPM := (hasSum_disk_cauchyMul
          (fun s hs ↦ hasSum_disk_cauchyMul (hp1 y) (hp1 y) hs)
          (fun s hs ↦ hasSum_disk_cauchyMul (hp1 yi) (hp1 yi) hs) hq1).mul_left (y + 2 + yi)
        exact hPM.congr_fun fun n ↦ by simp only [cauchySq]; ring)
    obtain ⟨ep0, ep1, ep2, ep3⟩ := cauchyPow4_arithOne (-1)
    obtain ⟨sy0, sy1, sy2, sy3⟩ := cauchySq_arithOne (-y)
    obtain ⟨si0, si1, si2, si3⟩ := cauchySq_arithOne (-yi)
    obtain ⟨l0, l1, l2, l3⟩ := cauchyMul_le_three (cauchyPow4 (arithCoeff 1 1 (-1))) c2
    obtain ⟨r0, r1, r2, r3⟩ :=
      cauchyMul_le_three (cauchySq (arithCoeff 1 1 (-y))) (cauchySq (arithCoeff 1 1 (-yi)))
    have hC0 := congrFun hc2_rel 0; have hC1 := congrFun hc2_rel 1
    have hC2 := congrFun hc2_rel 2; have hC3 := congrFun hc2_rel 3
    rw [l0, r0, ep0, sy0, si0] at hC0
    rw [l1, r1, ep0, ep1, sy0, sy1, si0, si1] at hC1
    rw [l2, r2, ep0, ep1, ep2, sy0, sy1, sy2, si0, si1, si2] at hC2
    rw [l3, r3, ep0, ep1, ep2, ep3, sy0, sy1, sy2, sy3, si0, si1, si2, si3] at hC3
    have hc2_0 : c2 0 = y + 2 + yi := by linear_combination hC0
    have hc2_1 : c2 1 = 2 * y ^ 2 - 4 + 2 * yi ^ 2 := by
      linear_combination hC1 - 4 * hc2_0 + 4 * hyi
    have hc2_2 : c2 2 = y ^ 3 - 4 * y ^ 2 - y + 8 - yi - 4 * yi ^ 2 + yi ^ 3 := by
      linear_combination hC2 - 4 * hc2_1 - 10 * hc2_0 + (12 + 5 * yi + 5 * y) * hyi
    have hc2_3 : c2 3 = 8 * y ^ 2 - 16 + 8 * yi ^ 2 := by
      linear_combination hC3 - 4 * hc2_2 - 10 * hc2_1 - 24 * hc2_0 +
        (24 + 16 * yi + 2 * yi ^ 2 + 16 * y + 4 * y * yi + 2 * y ^ 2) * hyi
    -- Part B: `s^0..s^6` coefficients `d` of `jacobiOddDiskProd s z`.
    obtain ⟨d, hd⟩ := exists_hasSum_jacobiOddDiskProd z
    have hd_rel := coeff_eq_of_hasSum_disk
      (fun s hs ↦ hasSum_disk_cauchyMul
        (fun t ht ↦ hasSum_disk_cauchyPow4 (fun u hu ↦ by simpa only [mul_one] using hp2 1 u hu) ht)
        hd hs)
      (fun s hs ↦ by
        have hne : (∏' k : ℕ, (1 - s ^ (2 * k + 1))) ^ 4 ≠ 0 :=
          pow_ne_zero 4 (tprod_one_sub_pow_odd_ne_zero hs)
        have hmul : (∏' k : ℕ, (1 - s ^ (2 * k + 1))) ^ 4 * jacobiOddDiskProd s z =
            ((∏' k : ℕ, (1 - s ^ (2 * k + 1) * y)) * (∏' k : ℕ, (1 - s ^ (2 * k + 1) * y))) *
              ((∏' k : ℕ, (1 - s ^ (2 * k + 1) * yi)) *
                (∏' k : ℕ, (1 - s ^ (2 * k + 1) * yi))) := by
          rw [jacobiOddDiskProd_eq_div hs, mul_div_cancel₀ _ hne]; simp only [y, yi]; ring
        rw [hmul]
        exact hasSum_disk_cauchyMul
          (fun t ht ↦ hasSum_disk_cauchyMul (hp2 y) (hp2 y) ht)
          (fun t ht ↦ hasSum_disk_cauchyMul (hp2 yi) (hp2 yi) ht) hs)
    obtain ⟨o0, o1, o2, o3, o4, o5, o6⟩ := cauchyPow4_arithTwo_one
    obtain ⟨ty0, ty1, ty2, ty3, ty4, ty5, ty6⟩ := cauchySq_arithTwo y
    obtain ⟨ti0, ti1, ti2, ti3, ti4, ti5, ti6⟩ := cauchySq_arithTwo yi
    obtain ⟨L0, L1, L2, L3⟩ := cauchyMul_le_three (cauchyPow4 (arithCoeff 2 1 1)) d
    obtain ⟨L4, L5, L6⟩ := cauchyMul_four_to_six (cauchyPow4 (arithCoeff 2 1 1)) d
    obtain ⟨R0, R1, R2, R3⟩ :=
      cauchyMul_le_three (cauchySq (arithCoeff 2 1 y)) (cauchySq (arithCoeff 2 1 yi))
    obtain ⟨R4, R5, R6⟩ :=
      cauchyMul_four_to_six (cauchySq (arithCoeff 2 1 y)) (cauchySq (arithCoeff 2 1 yi))
    have hD0 := congrFun hd_rel 0; have hD1 := congrFun hd_rel 1; have hD2 := congrFun hd_rel 2
    have hD3 := congrFun hd_rel 3; have hD4 := congrFun hd_rel 4; have hD5 := congrFun hd_rel 5
    have hD6 := congrFun hd_rel 6
    change _ = cauchyMul (cauchySq _) (cauchySq _) 0 at hD0
    change _ = cauchyMul (cauchySq _) (cauchySq _) 1 at hD1
    change _ = cauchyMul (cauchySq _) (cauchySq _) 2 at hD2
    change _ = cauchyMul (cauchySq _) (cauchySq _) 3 at hD3
    change _ = cauchyMul (cauchySq _) (cauchySq _) 4 at hD4
    change _ = cauchyMul (cauchySq _) (cauchySq _) 5 at hD5
    change _ = cauchyMul (cauchySq _) (cauchySq _) 6 at hD6
    rw [L0, R0, o0, ty0, ti0] at hD0
    rw [L1, R1, o0, o1, ty0, ty1, ti0, ti1] at hD1
    rw [L2, R2, o0, o1, o2, ty0, ty1, ty2, ti0, ti1, ti2] at hD2
    rw [L3, R3, o0, o1, o2, o3, ty0, ty1, ty2, ty3, ti0, ti1, ti2, ti3] at hD3
    rw [L4, R4, o0, o1, o2, o3, o4, ty0, ty1, ty2, ty3, ty4, ti0, ti1, ti2, ti3, ti4] at hD4
    rw [L5, R5, o0, o1, o2, o3, o4, o5, ty0, ty1, ty2, ty3, ty4, ty5, ti0, ti1, ti2, ti3,
      ti4, ti5] at hD5
    rw [L6, R6, o0, o1, o2, o3, o4, o5, o6, ty0, ty1, ty2, ty3, ty4, ty5, ty6, ti0, ti1, ti2,
      ti3, ti4, ti5, ti6] at hD6
    have hd0 : d 0 = 1 := by linear_combination hD0
    have hd1 : d 1 = -2 * y + 4 - 2 * yi := by linear_combination hD1 + 4 * hd0
    have hd2 : d 2 = y ^ 2 - 8 * y + 14 - 8 * yi + yi ^ 2 := by
      linear_combination hD2 + 4 * hd1 - 6 * hd0 + 4 * hyi
    have hd3 : d 3 = 4 * y ^ 2 - 24 * y + 40 - 24 * yi + 4 * yi ^ 2 := by
      linear_combination hD3 + 4 * hd2 - 6 * hd1 + 8 * hd0 + (-2 * yi - 2 * y) * hyi
    have hd4 : d 4 = 14 * y ^ 2 - 64 * y + 100 - 64 * yi + 14 * yi ^ 2 := by
      linear_combination hD4 + 4 * hd3 - 6 * hd2 + 8 * hd1 - 17 * hd0 + (9 + y * yi) * hyi
    have hd5 : d 5 = -2 * y ^ 3 + 40 * y ^ 2 - 154 * y + 232 - 154 * yi + 40 * yi ^ 2 -
        2 * yi ^ 3 := by
      linear_combination hD5 + 4 * hd4 - 6 * hd3 + 8 * hd2 - 17 * hd1 + 28 * hd0 +
        (-10 * yi - 10 * y) * hyi
    have hd6 : d 6 = -8 * y ^ 3 + 100 * y ^ 2 - 344 * y + 504 - 344 * yi + 100 * yi ^ 2 -
        8 * yi ^ 3 := by
      linear_combination hD6 + 4 * hd5 - 6 * hd4 + 8 * hd3 - 17 * hd2 + 28 * hd1 - 38 * hd0 +
        (20 + 4 * yi ^ 2 + 8 * y * yi + 4 * y ^ 2) * hyi
    -- Part C: Combine `G2 (𝕢 1 τ)` + `4 * (oddDiskProd s z + oddDiskProd (-s) z)`.
    have hsum_all : ∀ τ : ℍ,
        HasSum (fun n : ℕ ↦ (c2 n + 8 * d (2 * n)) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)
          (jacobiPhiZero τ z) := fun τ ↦ by
      set s : ℂ := exp (π * I * (τ : ℂ))
      have hs : ‖s‖ < 1 := norm_exp_pi_I_lt_one' τ.im_pos
      have hsq : s ^ 2 = 𝕢 (1 : ℝ) (τ : ℂ) := by
        simp only [s, qParam_one_eq_exp', sq, ← Complex.exp_add]; congr 1; ring
      have hadd := (hd s hs).add (hd (-s) (by rwa [norm_neg]))
      have heven : HasSum (fun n : ℕ ↦ (2 * d (2 * n)) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)
          (jacobiOddDiskProd s z + jacobiOddDiskProd (-s) z) := by
        have hsub := (Function.Injective.hasSum_iff (g := fun n : ℕ ↦ 2 * n)
          (fun a b h ↦ by dsimp only at h; omega) fun m hm ↦ by
            have hodd : Odd m := Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ hm ⟨k, by dsimp; omega⟩
            rw [hodd.neg_pow]; ring).mpr hadd
        refine hsub.congr_fun fun n ↦ ?_
        simp only [Function.comp_apply, pow_mul, neg_sq, hsq]; ring
      have h34 : HasSum (fun n : ℕ ↦ (8 * d (2 * n)) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)
          (4 * (jacobiOddDiskProd s z + jacobiOddDiskProd (-s) z)) :=
        (heven.mul_left 4).congr_fun fun n ↦ by ring
      convert (h2 τ).add h34 using 1
      · funext n; ring
      · rw [jacobiPhiZero_eq_prod_add_oddDiskProd]
    have hf_eq := coeff_eq_of_hasSum_qParam (fun τ ↦ hq τ z) hsum_all
    exact ⟨by rw [congrFun hf_eq 0, hc2_0, hd0]; ring,
      by rw [congrFun hf_eq 1, hc2_1, hd2]; ring,
      by rw [congrFun hf_eq 2, hc2_2, hd4]; ring,
      by rw [congrFun hf_eq 3, hc2_3, hd6]; ring⟩
  refine ⟨fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_⟩
  · have h := laurent_sym3_extract (hf 0) (a₃ := 0) (a₂ := 0) (a₁ := 1) (a₀ := 10)
      (fun z ↦ by rw [(hf_vals z).1]; ring) l
    rw [h]; split_ifs <;> first | rfl | omega
  · have h := laurent_sym3_extract (hf 1) (a₃ := 0) (a₂ := 10) (a₁ := -64) (a₀ := 108)
      (fun z ↦ by rw [(hf_vals z).2.1]; ring) l
    rw [h]; split_ifs <;> first | rfl | omega
  · exact laurent_sym3_extract (hf 2) (a₃ := 1) (a₂ := 108) (a₁ := -513) (a₀ := 808)
      (fun z ↦ by rw [(hf_vals z).2.2.1]; ring) l
  · exact laurent_sym3_extract (hf 3) (a₃ := -64) (a₂ := 808) (a₁ := -2752) (a₀ := 4016)
      (fun z ↦ by rw [(hf_vals z).2.2.2]; ring) l

end ExplicitCoefficients

/-! ### 2. The Eichler–Zagier Monomial Map -/

section EichlerZagierMap

private lemma denom_eq_entry' (γ : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.denom γ τ = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom]

private lemma sl_denom_ne_zero' (γ : SL(2, ℤ)) (τ : ℍ) :
    (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
  rw [← denom_eq_entry']; exact UpperHalfPlane.denom_ne_zero γ τ

private lemma exists_hasJacobiSeries_modularForm {k : ℤ}
    (f : ModularForm (CongruenceSubgroup.Gamma 1) k) :
    ∃ a : ℕ → ℂ, HasJacobiSeries (fun τ _ ↦ f τ) (fun n l ↦ if l = 0 then a n else 0) := by
  have h1mem :
      (1 : ℝ) ∈ (↑(CongruenceSubgroup.Gamma 1) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.Gamma_one_coe_eq_SL]; exact one_mem_strictPeriods_SL
  have hdiff : DifferentiableOn ℂ (UpperHalfPlane.cuspFunction 1 f) (Metric.ball 0 1) :=
    fun q hq ↦ (ModularFormClass.differentiableAt_cuspFunction f one_pos h1mem
      (mem_ball_zero_iff.mp hq)).differentiableWithinAt
  obtain ⟨a, _, ha⟩ := hasJacobiSeries_of_differentiableOn_ball hdiff
  have heq : (fun (τ : ℍ) (_ : ℂ) ↦ UpperHalfPlane.cuspFunction 1 f (𝕢 (1 : ℝ) (τ : ℂ))) =
      fun τ _ ↦ f τ := funext fun τ ↦ funext fun _ ↦
    SlashInvariantFormClass.eq_cuspFunction f τ h1mem one_ne_zero
  exact ⟨a, heq ▸ ha⟩

theorem exists_hasJacobiSeries_modularForm_mul_generators (m : ℕ) (j : Fin (m + 1))
    (f : ModularForm (CongruenceSubgroup.Gamma 1) (2 * (j : ℕ))) :
    ∃ c : ℕ → ℤ → ℂ,
      HasJacobiSeries
        (fun τ z ↦ f τ * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ)))
        c := by
  obtain ⟨_, hf⟩ := exists_hasJacobiSeries_modularForm f
  obtain ⟨_, hNeg⟩ := exists_hasJacobiSeries_jacobiPhiNegTwo
  obtain ⟨_, hZero⟩ := exists_hasJacobiSeries_jacobiPhiZero
  obtain ⟨_, hNegP⟩ := hNeg.pow (j : ℕ); obtain ⟨_, hZeroP⟩ := hZero.pow (m - (j : ℕ))
  obtain ⟨_, h1⟩ := hf.mul hNegP
  exact h1.mul hZeroP

theorem isWeakJacobiFormZero_modularForm_mul_generators (m : ℕ) (j : Fin (m + 1))
    (f : ModularForm (CongruenceSubgroup.Gamma 1) (2 * (j : ℕ))) :
    IsWeakJacobiFormZero m
      (fun τ z ↦ f τ * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ))) := by
  have hj_le : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.2
  have hf_diff : DifferentiableOn ℂ (fun τ : ℂ ↦ f (UpperHalfPlane.ofComplex τ))
      {τ : ℂ | 0 < τ.im} := UpperHalfPlane.mdifferentiable_iff.mp f.holo'
  obtain ⟨c, hc⟩ := exists_hasJacobiSeries_modularForm_mul_generators m j f
  rw [isWeakJacobiFormZero_iff]
  refine ⟨fun z ↦ (hf_diff.mul ((differentiableOn_jacobiPhiNegTwo_tau z).pow _)).mul
      ((differentiableOn_jacobiPhiZero_tau z).pow _),
    fun τ ↦ (((differentiable_const (f τ)).mul ((differentiable_jacobiPhiNegTwo_z τ).pow _)).mul
      ((differentiable_jacobiPhiZero_z τ).pow _)),
    fun γ τ z ↦ ?_, fun lam mu τ z ↦ ?_, ⟨c, hc.isWeakJacobiExpansion⟩⟩
  · have hf_mod : f (γ • τ) = ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (2 * (j : ℕ) : ℤ) * f τ := by
      have h := SlashInvariantForm.slash_action_eqn_SL'' f (CongruenceSubgroup.mem_Gamma_one γ) τ
      simpa [denom_eq_entry', mul_comm] using h
    have hden := sl_denom_ne_zero' γ τ
    rw [hf_mod, jacobiPhiNegTwo_mod, jacobiPhiZero_mod]
    simp only [zpow_zero, one_mul, mul_pow, ← Complex.exp_nat_mul]
    have hden_pow : (((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (-2 : ℤ)) ^ (j : ℕ) =
        ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ ((-2 : ℤ) * (j : ℕ)) := by
      rw [← zpow_natCast (((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (-2 : ℤ)), ← zpow_mul]
    have hden_cancel :
        ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (2 * (j : ℕ) : ℤ) *
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ ((-2 : ℤ) * (j : ℕ)) = 1 := by
      rw [← zpow_add₀ hden, show (2 * (j : ℕ) : ℤ) + (-2 : ℤ) * (j : ℕ) = 0 by ring, zpow_zero]
    have hsum : ((j : ℕ) : ℂ) + ((m - (j : ℕ) : ℕ) : ℂ) = (m : ℂ) := by
      exact_mod_cast Nat.add_sub_of_le hj_le
    have hexp_comb :
        exp (((j : ℕ) : ℂ) * (2 * π * I * (1 : ℕ) * (γ 1 0 : ℂ) * z ^ 2 /
            ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)))) *
          exp (((m - (j : ℕ) : ℕ) : ℂ) * (2 * π * I * (1 : ℕ) * (γ 1 0 : ℂ) * z ^ 2 /
            ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)))) =
          exp (2 * π * I * (m : ℂ) * (γ 1 0 : ℂ) * z ^ 2 /
            ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) := by
      rw [← Complex.exp_add]; congr 1
      calc _ = (((j : ℕ) : ℂ) + ((m - (j : ℕ) : ℕ) : ℂ)) *
              (2 * π * I * (γ 1 0 : ℂ) * z ^ 2 / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) := by
            push_cast; ring
        _ = _ := by rw [hsum]; ring
    rw [hden_pow]
    linear_combination
      (f τ * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ))) *
        (exp (2 * π * I * (m : ℂ) * (γ 1 0 : ℂ) * z ^ 2 /
            ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) * hden_cancel +
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (2 * (j : ℕ) : ℤ) *
            ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ ((-2 : ℤ) * (j : ℕ)) * hexp_comb)
  · rw [jacobiPhiNegTwo_elliptic, jacobiPhiZero_elliptic]
    simp only [mul_pow, ← Complex.exp_nat_mul]
    have hsum : ((j : ℕ) : ℂ) + ((m - (j : ℕ) : ℕ) : ℂ) = (m : ℂ) := by
      exact_mod_cast Nat.add_sub_of_le hj_le
    have hexp_comb :
        exp (((j : ℕ) : ℂ) *
            (-2 * π * I * (1 : ℕ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z))) *
          exp (((m - (j : ℕ) : ℕ) : ℂ) *
            (-2 * π * I * (1 : ℕ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z))) =
        exp (-2 * π * I * (m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) := by
      rw [← Complex.exp_add]; congr 1
      calc _ = (((j : ℕ) : ℂ) + ((m - (j : ℕ) : ℕ) : ℂ)) *
              (-2 * π * I * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) := by push_cast; ring
        _ = _ := by rw [hsum]; ring
    linear_combination
      (f τ * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ))) * hexp_comb

/-- The `ℂ`-linear Eichler–Zagier monomial map into `weakJacobiSubmodule m`. -/
noncomputable def eichlerZagierMap (m : ℕ) :
    (∀ j : Fin (m + 1), ModularForm (CongruenceSubgroup.Gamma 1) (2 * (j : ℕ))) →ₗ[ℂ]
      weakJacobiSubmodule m where
  toFun g :=
    ⟨fun τ z ↦ ∑ j : Fin (m + 1),
        g j τ * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ)), by
      have hterm : ∀ j : Fin (m + 1),
          (fun τ z ↦ g j τ * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ))) ∈
            weakJacobiSubmodule m :=
        fun j ↦ (mem_weakJacobiSubmodule_iff).mpr
          (isWeakJacobiFormZero_modularForm_mul_generators m j (g j))
      have hsum := Submodule.sum_mem (weakJacobiSubmodule m) (t := Finset.univ)
        (f := fun j : Fin (m + 1) ↦ fun τ z ↦
          g j τ * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ)))
        fun j _ ↦ hterm j
      have heq : (∑ j : Fin (m + 1), fun τ z ↦
            g j τ * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ))) =
          fun τ z ↦ ∑ j : Fin (m + 1),
            g j τ * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ)) := by
        ext τ z; simp
      rwa [heq] at hsum⟩
  map_add' g₁ g₂ := by ext τ z; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a g := by ext τ z; simp [Finset.mul_sum, mul_assoc]

@[simp, grind =] theorem eichlerZagierMap_apply (m : ℕ)
    (g : ∀ j : Fin (m + 1), ModularForm (CongruenceSubgroup.Gamma 1) (2 * (j : ℕ)))
    (τ : ℍ) (z : ℂ) :
    (eichlerZagierMap m g).1 τ z =
      ∑ j : Fin (m + 1),
        g j τ * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ)) := by rfl

/-- Every weak Jacobi form in the image of `eichlerZagierMap m` admits a `HasJacobiSeries`. -/
theorem exists_hasJacobiSeries_eichlerZagierMap (m : ℕ)
    (g : ∀ j : Fin (m + 1), ModularForm (CongruenceSubgroup.Gamma 1) (2 * (j : ℕ))) :
    ∃ c : ℕ → ℤ → ℂ, HasJacobiSeries (eichlerZagierMap m g).1 c := by
  classical
  have hfin : ∀ s : Finset (Fin (m + 1)),
      ∃ c : ℕ → ℤ → ℂ,
        HasJacobiSeries (fun τ z ↦ ∑ j ∈ s,
          g j τ * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ))) c := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have heq : (fun (_ : ℍ) (_ : ℂ) ↦ (0 : ℂ)) =
          fun τ z ↦ ∑ j ∈ (∅ : Finset (Fin (m + 1))),
            g j τ * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ)) := by
        funext τ z; simp
      exact ⟨_, heq ▸ HasJacobiSeries.const (0 : ℂ)⟩
    | insert j s hj ih =>
      obtain ⟨_, hc1⟩ := exists_hasJacobiSeries_modularForm_mul_generators m j (g j)
      obtain ⟨_, hcs⟩ := ih
      have heq : (fun (τ : ℍ) (z : ℂ) ↦
          g j τ * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ)) +
            ∑ k ∈ s, g k τ * jacobiPhiNegTwo τ z ^ (k : ℕ) * jacobiPhiZero τ z ^ (m - (k : ℕ))) =
          fun τ z ↦ ∑ k ∈ insert j s,
            g k τ * jacobiPhiNegTwo τ z ^ (k : ℕ) * jacobiPhiZero τ z ^ (m - (k : ℕ)) := by
        funext τ z; rw [Finset.sum_insert hj]
      exact ⟨_, heq ▸ hc1.add hcs⟩
  exact hfin Finset.univ

end EichlerZagierMap

end TauCeti
