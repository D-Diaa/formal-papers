module

public import PaperLib.Analysis.Complex.RationalMinimax.Defs
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Complex.FaberSeries
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Superexponential Convergence of Rational Minimax Approximation

This module defines superexponential decay for real sequences and establishes superexponential
convergence of minimax polynomial and type-$(n, n)$ rational approximation on compact planar sets
$K \subseteq \mathbb{C}$ across three regimes:

1. **Superexponential decay predicate and root-test characterization**: `Complex.IsSuperexpDecay`
   (`a n ≤ M * C ^ (-n)` for every `C > 1`), its basic algebraic closure properties, and its
   equivalence with `(a n) ^ (1 / n) → 0` for nonnegative sequences.
2. **Entire functions**: `Complex.polyBestError_isSuperexpDecay_of_differentiable` and
   `Complex.ratBestError_isSuperexpDecay_of_differentiable`, derived from the unconditional disk
   Faber–Taylor bound `Complex.exists_poly_norm_sub_le_of_differentiableOn_ball`.
3. **Meromorphic functions ("peeling off poles")**:
   `Complex.ratBestError_isSuperexpDecay_of_meromorphicOn`, proved by clearing the finite pole
   divisor inside a large disk using `MeromorphicOn.divisor_support_finite_of_subset` and
   `toMeromorphicNFOn`.
4. **Isolated essential singularities outside $K$**:
   `Complex.ratBestError_isSuperexpDecay_of_discrete_singularities`, proved by subtracting the
   Laurent principal parts `TauCeti.laurentNegPart` at all singularities inside a large disk and
   approximating both the holomorphic remainder and each entire inverted-coordinate principal part.
5. **Concrete positive and negative witnesses**:
   `Complex.ratBestError_exp_inv_sub_two_isSuperexpDecay`,
   `Complex.not_isSuperexpDecay_of_ge_one`, and `Complex.not_isSuperexpDecay_const_one`.

## Main declarations

* `Complex.IsSuperexpDecay`, `Complex.isSuperexpDecay_def`, `Complex.isSuperexpDecay_iff`,
  `Complex.isSuperexpDecay_zero`, `Complex.IsSuperexpDecay.mono`, `Complex.IsSuperexpDecay.add`,
  `Complex.IsSuperexpDecay.const_mul`, `Complex.IsSuperexpDecay.tendsto_rpow_inv_zero`,
  `Complex.isSuperexpDecay_of_tendsto_rpow_inv_zero`: superexponential decay predicate and
  root-test API.
* `Complex.polyBestError_isSuperexpDecay_of_differentiable`,
  `Complex.ratBestError_isSuperexpDecay_of_differentiable`: superexponential polynomial and
  rational approximation of entire functions on compact sets.
* `Complex.ratBestError_isSuperexpDecay_of_meromorphicOn`: superexponential rational
  approximation of functions analytic near $K$ and meromorphic on $K^c$.
* `Complex.ratBestError_isSuperexpDecay_of_discrete_singularities`: superexponential rational
  approximation of functions analytic near $K$ and off a discrete singular set $S$ disjoint from
  $K$.
* `Complex.ratBestError_exp_inv_sub_two_isSuperexpDecay`,
  `Complex.not_isSuperexpDecay_of_ge_one`, `Complex.not_isSuperexpDecay_const_one`: concrete
  positive and negative witnesses.
-/

@[expose] public section

open Filter Metric Polynomial Set Topology
open scoped ENNReal NNReal

namespace Complex

/-! ### 1. Superexponential Decay Predicate and Root-Test Characterization -/

section SuperexpDecay

/-- A real sequence `a : ℕ → ℝ` has *superexponential decay* if for every `C > 1` there exists
`M > 0` such that `a n ≤ M * C ^ (-(n : ℤ))` for all `n : ℕ`. -/
def IsSuperexpDecay (a : ℕ → ℝ) : Prop :=
  ∀ C > (1 : ℝ), ∃ M > (0 : ℝ), ∀ n : ℕ, a n ≤ M * C ^ (-(n : ℤ))

/-- Definitional formula for `Complex.IsSuperexpDecay`. -/
theorem isSuperexpDecay_def (a : ℕ → ℝ) :
    IsSuperexpDecay a = (∀ C > (1 : ℝ), ∃ M > (0 : ℝ), ∀ n : ℕ, a n ≤ M * C ^ (-(n : ℤ))) :=
  rfl

/-- Logical equivalence unfolding `Complex.IsSuperexpDecay`. -/
@[simp, grind =]
theorem isSuperexpDecay_iff {a : ℕ → ℝ} :
    IsSuperexpDecay a ↔ ∀ C > (1 : ℝ), ∃ M > (0 : ℝ), ∀ n : ℕ, a n ≤ M * C ^ (-(n : ℤ)) :=
  Iff.rfl

/-- The identically zero sequence has superexponential decay. -/
theorem isSuperexpDecay_zero : IsSuperexpDecay 0 := by
  intro C hC
  refine ⟨1, one_pos, fun n ↦ ?_⟩
  have hC0 : 0 ≤ C := (zero_lt_one.trans hC).le
  simpa using zpow_nonneg hC0 (-(n : ℤ))

/-- Monotonicity of `Complex.IsSuperexpDecay` under pointwise domination on nonnegative
sequences. -/
theorem IsSuperexpDecay.mono {a b : ℕ → ℝ} :
    (∀ n, 0 ≤ a n) → (∀ n, a n ≤ b n) → IsSuperexpDecay b → IsSuperexpDecay a := by
  intro _ hle hb C hC
  obtain ⟨M, hM, hbM⟩ := hb C hC
  exact ⟨M, hM, fun n ↦ (hle n).trans (hbM n)⟩

/-- Sum of two superexponentially decaying sequences is superexponentially decaying. -/
theorem IsSuperexpDecay.add {a b : ℕ → ℝ} (ha : IsSuperexpDecay a) (hb : IsSuperexpDecay b) :
    IsSuperexpDecay (fun n ↦ a n + b n) := by
  intro C hC
  obtain ⟨M₁, hM₁, haM⟩ := ha C hC
  obtain ⟨M₂, hM₂, hbM⟩ := hb C hC
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, fun n ↦ ?_⟩
  calc
    a n + b n ≤ M₁ * C ^ (-(n : ℤ)) + M₂ * C ^ (-(n : ℤ)) := add_le_add (haM n) (hbM n)
    _ = (M₁ + M₂) * C ^ (-(n : ℤ)) := by ring

/-- Nonnegative scalar multiple of a superexponentially decaying sequence is superexponentially
decaying. -/
theorem IsSuperexpDecay.const_mul {a : ℕ → ℝ} (ha : IsSuperexpDecay a) {c : ℝ} (hc : 0 ≤ c) :
    IsSuperexpDecay (fun n ↦ c * a n) := by
  intro C hC
  obtain ⟨M, hM, haM⟩ := ha C hC
  refine ⟨c * M + 1, by positivity, fun n ↦ ?_⟩
  have hpow : 0 ≤ C ^ (-(n : ℤ)) := zpow_nonneg (zero_lt_one.trans hC).le _
  calc
    c * a n ≤ c * (M * C ^ (-(n : ℤ))) := mul_le_mul_of_nonneg_left (haM n) hc
    _ = (c * M) * C ^ (-(n : ℤ)) := by ring
    _ ≤ (c * M + 1) * C ^ (-(n : ℤ)) := mul_le_mul_of_nonneg_right (by linarith) hpow

/-- Root-test necessity: if `a n ≥ 0` decays superexponentially, then `(a n) ^ (1 / n) → 0`. -/
theorem IsSuperexpDecay.tendsto_rpow_inv_zero {a : ℕ → ℝ} (ha : IsSuperexpDecay a)
    (ha0 : ∀ n, 0 ≤ a n) :
    Tendsto (fun n ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := max 2 (3 / ε)
  have hC1 : 1 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hC_pos : 0 < C := zero_lt_one.trans hC1
  obtain ⟨M, hM, haM⟩ := ha C hC1
  obtain ⟨N₀, hN₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ))
    (by norm_num)).eventually_ge_atTop M).exists_forall_of_atTop
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hM2 : M ≤ (2 : ℝ) ^ n := hN₀ n hn0
  have hC_inv : 0 ≤ 2 * C⁻¹ := by positivity
  have hC_zpow : C ^ (-(n : ℤ)) = (C⁻¹) ^ n := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have ha_le : a n ≤ (2 * C⁻¹) ^ (n : ℝ) := by
    rw [Real.rpow_natCast, mul_pow, ← hC_zpow]
    exact (haM n).trans (mul_le_mul_of_nonneg_right hM2 (zpow_nonneg hC_pos.le _))
  have hrpow : (a n) ^ ((n : ℝ)⁻¹) ≤ 2 * C⁻¹ := by
    calc
      (a n) ^ ((n : ℝ)⁻¹) ≤ ((2 * C⁻¹) ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (ha0 n) ha_le (inv_nonneg.mpr hn_pos.le)
      _ = 2 * C⁻¹ := by
        rw [← Real.rpow_mul hC_inv, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
  have hC3 : 3 / ε ≤ C := le_max_right _ _
  have hinv_le : C⁻¹ ≤ ε / 3 := by
    rw [inv_le_iff_one_le_mul₀ hC_pos]
    calc
      1 = (ε / 3) * (3 / ε) := by field_simp [hε.ne']
      _ ≤ (ε / 3) * C := mul_le_mul_of_nonneg_left hC3 (by positivity)
  have hnonneg : 0 ≤ (a n) ^ ((n : ℝ)⁻¹) := Real.rpow_nonneg (ha0 n) _
  rw [dist_zero_right, Real.norm_of_nonneg hnonneg]
  linarith

/-- Root-test sufficiency: if `a n ≥ 0` and `(a n) ^ (1 / n) → 0`, then `a` decays
superexponentially. -/
theorem isSuperexpDecay_of_tendsto_rpow_inv_zero {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (htend : Tendsto (fun n ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop (𝓝 0)) :
    IsSuperexpDecay a := by
  intro C hC
  have hC_pos : 0 < C := zero_lt_one.trans hC
  obtain ⟨N₀, hN₀⟩ :=
    (htend.eventually (Iio_mem_nhds (inv_pos.mpr hC_pos))).exists_forall_of_atTop
  let N : ℕ := max N₀ 1
  let M : ℝ := 1 + ∑ k ∈ Finset.range N, a k * C ^ (k : ℤ)
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range N, a k * C ^ (k : ℤ) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha0 k) (zpow_nonneg hC_pos.le _)
    linarith
  refine ⟨M, hM_pos, fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hlt : (a n) ^ ((n : ℝ)⁻¹) < C⁻¹ := hN₀ n hn0
    have hrpow_nn : 0 ≤ (a n) ^ ((n : ℝ)⁻¹) := Real.rpow_nonneg (ha0 n) _
    have hpow : a n ≤ C ^ (-(n : ℤ)) := by
      have h1 : ((a n) ^ ((n : ℝ)⁻¹)) ^ (n : ℝ) ≤ (C⁻¹) ^ (n : ℝ) :=
        Real.rpow_le_rpow hrpow_nn hlt.le hn_pos.le
      rw [← Real.rpow_mul (ha0 n), inv_mul_cancel₀ hn_pos.ne', Real.rpow_one,
        Real.rpow_natCast, inv_pow, ← zpow_natCast, ← zpow_neg] at h1
      exact h1
    have hM1 : 1 ≤ M := by
      have hsum : 0 ≤ ∑ k ∈ Finset.range N, a k * C ^ (k : ℤ) :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha0 k) (zpow_nonneg hC_pos.le _)
      linarith
    calc
      a n ≤ 1 * C ^ (-(n : ℤ)) := by simpa using hpow
      _ ≤ M * C ^ (-(n : ℤ)) := mul_le_mul_of_nonneg_right hM1 (zpow_nonneg hC_pos.le _)
  · have hn_lt : n ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hn)
    have hle_sum : a n * C ^ (n : ℤ) ≤ ∑ k ∈ Finset.range N, a k * C ^ (k : ℤ) :=
      Finset.single_le_sum (fun k _ ↦ mul_nonneg (ha0 k) (zpow_nonneg hC_pos.le _)) hn_lt
    have hle_M : a n * C ^ (n : ℤ) ≤ M := by dsimp [M]; linarith
    have hneg_pos : 0 < C ^ (-(n : ℤ)) := zpow_pos hC_pos _
    calc
      a n = (a n * C ^ (n : ℤ)) * C ^ (-(n : ℤ)) := by
        rw [mul_assoc, ← zpow_add₀ hC_pos.ne', add_neg_cancel, zpow_zero, mul_one]
      _ ≤ M * C ^ (-(n : ℤ)) := mul_le_mul_of_nonneg_right hle_M hneg_pos.le

end SuperexpDecay

/-! ### 2. Polynomial Approximation Helper and Entire Functions -/

section PolynomialHelper

private lemma exists_poly_approx_on_closedBall {g : ℂ → ℂ} {r C : ℝ} {k : ℕ}
    (hr : 0 < r) (hC : 1 < C) (hk : 0 < k)
    (hg : DifferentiableOn ℂ g (ball 0 (2 * C ^ k * r + 1))) :
    ∃ M > (0 : ℝ), ∀ d : ℕ, ∃ p : ℂ[X], p.natDegree ≤ d ∧
      ∀ z ∈ closedBall (0 : ℂ) r, ‖g z - p.eval z‖ ≤ M * (C⁻¹) ^ (k * (d + 1)) := by
  let s : ℝ := 2 * C ^ k * r
  let R : ℝ := s + 1
  have hCk : 1 < C ^ k := one_lt_pow₀ hC hk.ne'
  have hrs : r < s := by dsimp [s]; nlinarith
  have hsR : s < R := by dsimp [R]; linarith
  have hs_pos : 0 < s := hr.trans hrs
  have hsphere_sub : sphere (0 : ℂ) s ⊆ ball (0 : ℂ) R := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ball_zero_iff, hz]
    exact hsR
  have hg_cont : ContinuousOn g (sphere (0 : ℂ) s) := hg.continuousOn.mono hsphere_sub
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : ℂ) s).exists_bound_of_continuousOn hg_cont
  let M₁ : ℝ := max M₀ 1
  have hM₁ : ∀ z ∈ sphere (0 : ℂ) s, ‖g z‖ ≤ M₁ := fun z hz ↦ (hM₀ z hz).trans (le_max_left _ _)
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hrs_lt_one : r / s < 1 := (div_lt_one hs_pos).mpr hrs
  have hden_pos : 0 < 1 - r / s := sub_pos.mpr hrs_lt_one
  refine ⟨M₁ / (1 - r / s), div_pos hM₁_pos hden_pos, fun d ↦ ?_⟩
  obtain ⟨p, hp_deg, hp_bound⟩ :=
    exists_poly_norm_sub_le_of_differentiableOn_ball hr hrs hsR hg hM₁ d
  refine ⟨p, hp_deg, fun z hz ↦ ?_⟩
  have hrs_eq : r / s = (2 * C ^ k)⁻¹ := by
    dsimp [s]
    have hCk0 : C ^ k ≠ 0 := (zero_lt_one.trans hCk).ne'
    field_simp [hr.ne', hCk0]
  have hle_inv : (2 * C ^ k)⁻¹ ≤ (C⁻¹) ^ k := by
    rw [inv_pow]
    have hCk_pos : 0 < C ^ k := pow_pos (zero_lt_one.trans hC) k
    exact inv_anti₀ hCk_pos (by linarith)
  have hpow_le : (r / s) ^ (d + 1) ≤ (C⁻¹) ^ (k * (d + 1)) := by
    rw [hrs_eq, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hle_inv (d + 1)
  calc
    ‖g z - p.eval z‖ ≤ M₁ * (r / s) ^ (d + 1) / (1 - r / s) := hp_bound z hz
    _ = (M₁ / (1 - r / s)) * (r / s) ^ (d + 1) := by ring
    _ ≤ (M₁ / (1 - r / s)) * (C⁻¹) ^ (k * (d + 1)) :=
      mul_le_mul_of_nonneg_left hpow_le (div_nonneg hM₁_pos.le hden_pos.le)

private lemma inv_pow_le_zpow_neg {C : ℝ} {m n : ℕ} (hC : 1 < C) (hmn : n ≤ m) :
    (C⁻¹) ^ m ≤ C ^ (-(n : ℤ)) := by
  have hC_pos : 0 < C := zero_lt_one.trans hC
  have hC_inv_pos : 0 < C⁻¹ := inv_pos.mpr hC_pos
  have hC_inv_le_one : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC.le
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact pow_le_pow_of_le_one hC_inv_pos.le hC_inv_le_one hmn

end PolynomialHelper

section Entire

/-- Every entire function admits superexponentially decaying minimax polynomial approximation errors
on any compact set `K ⊆ ℂ`. -/
theorem polyBestError_isSuperexpDecay_of_differentiable {K : Set ℂ} {f : ℂ → ℂ}
    (hK : IsCompact K) (hf : Differentiable ℂ f) :
    IsSuperexpDecay (fun n ↦ polyBestError K n f) := by
  intro C hC
  obtain ⟨r, hr1, hKr⟩ := hK.isBounded.subset_closedBall_lt 1 0
  have hr : 0 < r := zero_lt_one.trans hr1
  obtain ⟨M, hM, happrox⟩ :=
    exists_poly_approx_on_closedBall hr hC Nat.one_pos hf.differentiableOn
  refine ⟨M, hM, fun n ↦ ?_⟩
  obtain ⟨p, hp_deg, hp_bound⟩ := happrox n
  have hpow : (C⁻¹) ^ (1 * (n + 1)) ≤ C ^ (-(n : ℤ)) :=
    inv_pow_le_zpow_neg hC (by omega)
  have hsup : supNormOn K (fun z ↦ f z - p.eval z) ≤ M * C ^ (-(n : ℤ)) := by
    refine supNormOn_le (fun z hz ↦ ?_) (mul_nonneg hM.le (zpow_nonneg (zero_lt_one.trans hC).le _))
    exact (hp_bound z (hKr hz)).trans (mul_le_mul_of_nonneg_left hpow hM.le)
  exact (polyBestError_le_of_poly p hp_deg).trans hsup

/-- Every entire function admits superexponentially decaying type-$(n, n)$ minimax rational
approximation errors on any compact set `K ⊆ ℂ`. -/
theorem ratBestError_isSuperexpDecay_of_differentiable {K : Set ℂ} {f : ℂ → ℂ}
    (hK : IsCompact K) (hf : Differentiable ℂ f) :
    IsSuperexpDecay (fun n ↦ ratBestError K n f) :=
  (polyBestError_isSuperexpDecay_of_differentiable hK hf).mono
    (fun n ↦ ratBestError_nonneg K n f) (fun n ↦ ratBestError_le_polyBestError K n f)

end Entire

/-! ### 3. Meromorphic Functions ("Peeling Off Poles") -/

section Meromorphic

private lemma exists_pos_le_norm_of_isCompact {K : Set ℂ} {q : ℂ → ℂ}
    (hK : IsCompact K) (hq_cont : ContinuousOn q K) (hq_ne : ∀ z ∈ K, q z ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ z ∈ K, δ ≤ ‖q z‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ hz ↦ hz.elim⟩
  · obtain ⟨z₀, hz₀K, hz₀min⟩ := hK.exists_isMinOn hKne hq_cont.norm
    exact ⟨‖q z₀‖, norm_pos_iff.mpr (hq_ne z₀ hz₀K), fun z hz ↦ hz₀min hz⟩

private lemma exists_poly_mul_analyticOnNhd_of_meromorphicOn
    {K U : Set ℂ} {f : ℂ → ℂ} (hKU : K ⊆ U)
    (hfU : AnalyticOnNhd ℂ f U) (hfKc : MeromorphicOn f Kᶜ)
    {R : ℝ} (hKR : K ⊆ closedBall (0 : ℂ) R) :
    ∃ (Q : ℂ[X]) (g : ℂ → ℂ), Q ≠ 0 ∧ (∀ z ∈ K, Q.eval z ≠ 0) ∧
      AnalyticOnNhd ℂ g (ball 0 R) ∧ ∀ z ∈ K, g z = Q.eval z * f z := by
  have hf_univ : MeromorphicOn f univ := fun z _ ↦ by
    by_cases hz : z ∈ K
    · exact (hfU z (hKU hz)).meromorphicAt
    · exact hfKc z hz
  have hf_cb : MeromorphicOn f (closedBall 0 R) := hf_univ.mono_set (subset_univ _)
  have hsupp_fin : (MeromorphicOn.divisor f (closedBall 0 R)).support.Finite :=
    hf_cb.divisor_support_finite_of_subset (isCompact_closedBall 0 R) Subset.rfl
  let D := MeromorphicOn.divisor f (closedBall 0 R)
  have hS_fin : { p ∈ closedBall (0 : ℂ) R | D p < 0 }.Finite := by
    refine hsupp_fin.subset fun p hp ↦ ?_
    rw [Function.mem_support]
    exact hp.2.ne
  let S_poles : Finset ℂ := hS_fin.toFinset
  have hmem_S_poles : ∀ p, p ∈ S_poles ↔ p ∈ closedBall (0 : ℂ) R ∧ D p < 0 := fun p ↦ by
    simp [S_poles]
  let Q : ℂ[X] := ∏ p ∈ S_poles, (X - Polynomial.C p) ^ (-D p).toNat
  have hQ0 : Q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero _ (X_sub_C_ne_zero p)
  have hQ_K : ∀ z ∈ K, Q.eval z ≠ 0 := by
    intro z hz
    dsimp [Q]
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    have hp_neg : D p < 0 := ((hmem_S_poles p).mp hp).2
    have hzp : z ≠ p := by
      rintro rfl
      have hzR : z ∈ closedBall (0 : ℂ) R := hKR hz
      have hz_nonneg : 0 ≤ D z := by
        rw [MeromorphicOn.divisor_apply hf_cb hzR, WithTop.untop₀_nonneg]
        exact (hfU z (hKU hz)).meromorphicOrderAt_nonneg
      exact not_lt_of_ge hz_nonneg hp_neg
    simp only [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr hzp)
  let h : ℂ → ℂ := fun z ↦ Q.eval z * f z
  let g : ℂ → ℂ := toMeromorphicNFOn h univ
  have hQ_an : AnalyticOnNhd ℂ (fun z ↦ Q.eval z) univ := AnalyticOnNhd.eval_polynomial Q
  have hh_mer : MeromorphicOn h univ := hQ_an.meromorphicOn.mul hf_univ
  have hg_nf : MeromorphicNFOn g (ball 0 R) := fun z _ ↦
    meromorphicNFOn_toMeromorphicNFOn h univ (mem_univ z)
  have hg_div_nonneg : 0 ≤ MeromorphicOn.divisor g (ball 0 R) := by
    intro z
    simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
    by_cases hz : z ∈ ball (0 : ℂ) R
    · rw [MeromorphicOn.divisor_apply hg_nf.meromorphicOn hz, WithTop.untop₀_nonneg]
      rw [meromorphicOrderAt_toMeromorphicNFOn hh_mer (mem_univ z)]
      change 0 ≤ meromorphicOrderAt ((fun w ↦ Q.eval w) * f) z
      rw [meromorphicOrderAt_mul (hQ_an z (mem_univ z)).meromorphicAt (hf_univ z (mem_univ z))]
      cases hfz : meromorphicOrderAt f z with
      | top => simp
      | coe m =>
        have hz_cb : z ∈ closedBall (0 : ℂ) R := ball_subset_closedBall hz
        have hDz : D z = m := by
          rw [MeromorphicOn.divisor_apply hf_cb hz_cb, hfz, WithTop.untop₀_coe]
        by_cases hm : 0 ≤ m
        · exact add_nonneg (hQ_an z (mem_univ z)).meromorphicOrderAt_nonneg
            (WithTop.coe_nonneg.mpr hm)
        · have hz_mem : z ∈ S_poles := (hmem_S_poles z).mpr ⟨hz_cb, hDz.symm ▸ (not_le.mp hm)⟩
          have hQ_eval_fn : (fun w ↦ Q.eval w) =
              fun w ↦ ∏ p ∈ S_poles, (w - p) ^ (-D p).toNat := by
            ext w
            simp [Q, eval_prod]
          have hQ_ord : ((-m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ Q.eval w) z := by
            rw [hQ_eval_fn, meromorphicOrderAt_fun_prod fun p _ ↦ by fun_prop]
            rw [← Finset.add_sum_erase _ _ hz_mem]
            have hterm_z : meromorphicOrderAt (fun w ↦ (w - z) ^ (-D z).toNat) z = (-m : ℤ) := by
              rw [show (fun w ↦ (w - z) ^ (-D z).toNat) = (· - z) ^ (-D z).toNat from rfl,
                meromorphicOrderAt_pow_id_sub_const, hDz]
              norm_cast
              omega
            have hrest : 0 ≤ ∑ p ∈ S_poles.erase z,
                meromorphicOrderAt (fun w ↦ (w - p) ^ (-D p).toNat) z :=
              Finset.sum_nonneg fun p _ ↦
                ((analyticAt_id.sub analyticAt_const).pow _).meromorphicOrderAt_nonneg
            calc
              ((-m : ℤ) : WithTop ℤ) = ((-m : ℤ) : WithTop ℤ) + 0 := (add_zero _).symm
              _ ≤ meromorphicOrderAt (fun w ↦ (w - z) ^ (-D z).toNat) z +
                  ∑ p ∈ S_poles.erase z,
                    meromorphicOrderAt (fun w ↦ (w - p) ^ (-D p).toNat) z :=
                add_le_add hterm_z.symm.le hrest
          calc
            0 = ((-m : ℤ) : WithTop ℤ) + (m : WithTop ℤ) := by norm_cast; ring
            _ ≤ meromorphicOrderAt (fun w ↦ Q.eval w) z + (m : WithTop ℤ) := by
              gcongr
    · simp [hz]
  have hg_an : AnalyticOnNhd ℂ g (ball 0 R) :=
    hg_nf.divisor_nonneg_iff_analyticOnNhd.mp hg_div_nonneg
  have hg_eq_K : ∀ z ∈ K, g z = Q.eval z * f z := by
    intro z hz
    have hh_an : AnalyticAt ℂ h z := (hQ_an z (mem_univ z)).mul (hfU z (hKU hz))
    change toMeromorphicNFOn h univ z = h z
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hh_mer (mem_univ z)]
    exact congrFun (toMeromorphicNFAt_eq_self.mpr hh_an.meromorphicNFAt) z
  exact ⟨Q, g, hQ0, hQ_K, hg_an, hg_eq_K⟩

/-- Any function analytic on an open neighborhood `U` of a compact set `K ⊆ ℂ` and meromorphic on
`Kᶜ` admits superexponentially decaying type-$(n, n)$ minimax rational approximation errors on `K`.
-/
theorem ratBestError_isSuperexpDecay_of_meromorphicOn
    {K U : Set ℂ} {f : ℂ → ℂ} (hK : IsCompact K) :
    IsOpen U → K ⊆ U → AnalyticOnNhd ℂ f U → MeromorphicOn f Kᶜ →
    IsSuperexpDecay (fun n ↦ ratBestError K n f) := by
  intro _ hKU hfU hfKc C hC
  obtain ⟨r, hr1, hKr⟩ := hK.isBounded.subset_closedBall_lt 1 0
  have hr : 0 < r := zero_lt_one.trans hr1
  let R : ℝ := 2 * C ^ 1 * r + 1
  have hrR : r ≤ R := by
    have h1 : r ≤ 2 * C ^ 1 * r := by nlinarith
    dsimp [R]; linarith
  obtain ⟨Q, g, hQ0, hQ_K, hg_an, hg_eq_K⟩ :=
    exists_poly_mul_analyticOnNhd_of_meromorphicOn hKU hfU hfKc
      (hKr.trans (closedBall_subset_closedBall hrR))
  obtain ⟨M₁, hM₁_pos, happrox⟩ :=
    exists_poly_approx_on_closedBall hr hC Nat.one_pos hg_an.differentiableOn
  have hQ_cont : ContinuousOn (fun z ↦ Q.eval z) K :=
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q).continuousOn.mono (subset_univ K)
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_norm_of_isCompact hK hQ_cont hQ_K
  let M₂ : ℝ := M₁ / δ
  have hM₂_pos : 0 < M₂ := div_pos hM₁_pos hδ_pos
  let M : ℝ := max M₂ ((supNormOn K f + 1) * C ^ (Q.natDegree : ℤ))
  have hM_pos : 0 < M := lt_of_lt_of_le hM₂_pos (le_max_left _ _)
  have hC_pos : 0 < C := zero_lt_one.trans hC
  refine ⟨M, hM_pos, fun n ↦ ?_⟩
  by_cases hn : Q.natDegree ≤ n
  · obtain ⟨P, hP_deg, hP_bound⟩ := happrox n
    have hpow : (C⁻¹) ^ (1 * (n + 1)) ≤ C ^ (-(n : ℤ)) := inv_pow_le_zpow_neg hC (by omega)
    have hrat_bound : supNormOn K (fun z ↦ f z - P.eval z / Q.eval z) ≤ M * C ^ (-(n : ℤ)) := by
      refine supNormOn_le (fun z hz ↦ ?_) (mul_nonneg hM_pos.le (zpow_nonneg hC_pos.le _))
      have hQz : Q.eval z ≠ 0 := hQ_K z hz
      have heq : f z - P.eval z / Q.eval z = (g z - P.eval z) / Q.eval z := by
        rw [hg_eq_K z hz]
        field_simp [hQz]
      rw [heq, norm_div]
      calc
        ‖g z - P.eval z‖ / ‖Q.eval z‖ ≤ (M₁ * (C⁻¹) ^ (1 * (n + 1))) / δ :=
          div_le_div₀ (by positivity) (hP_bound z (hKr hz)) hδ_pos (hδ z hz)
        _ = M₂ * (C⁻¹) ^ (1 * (n + 1)) := by dsimp [M₂]; ring
        _ ≤ M₂ * C ^ (-(n : ℤ)) := mul_le_mul_of_nonneg_left hpow hM₂_pos.le
        _ ≤ M * C ^ (-(n : ℤ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hC_pos.le _)
    exact (ratBestError_le_of_rat P Q hP_deg hn hQ0 hQ_K).trans hrat_bound
  · have hn_lt : (n : ℤ) ≤ (Q.natDegree : ℤ) := Int.ofNat_le.mpr (le_of_not_ge hn)
    have hC_pow : C ^ (n : ℤ) ≤ C ^ (Q.natDegree : ℤ) := zpow_le_zpow_right₀ hC.le hn_lt
    have hsup_nonneg : 0 ≤ supNormOn K f := supNormOn_nonneg K f
    calc
      ratBestError K n f ≤ supNormOn K f := ratBestError_le_supNormOn K n f
      _ ≤ supNormOn K f + 1 := by linarith
      _ = ((supNormOn K f + 1) * C ^ (n : ℤ)) * C ^ (-(n : ℤ)) := by
        rw [mul_assoc, ← zpow_add₀ hC_pos.ne', add_neg_cancel, zpow_zero, mul_one]
      _ ≤ ((supNormOn K f + 1) * C ^ (Q.natDegree : ℤ)) * C ^ (-(n : ℤ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_pow (by linarith))
          (zpow_nonneg hC_pos.le _)
      _ ≤ M * C ^ (-(n : ℤ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (zpow_nonneg hC_pos.le _)

end Meromorphic

/-! ### 4. Isolated Essential Singularities Outside $K$ -/

section DiscreteSingularities

private lemma exists_isolated_ball_of_discrete {S : Set ℂ}
    (hS : ∀ R : ℝ, (S ∩ closedBall (0 : ℂ) R).Finite) (a : ℂ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ball a ρ \ {a} ⊆ Sᶜ := by
  let T : Finset ℂ := (hS (‖a‖ + 1)).toFinset.erase a
  let U_fin : Finset ℂ := insert (a + 1) T
  have hU_ne : U_fin.Nonempty := Finset.insert_nonempty _ _
  let ρ : ℝ := U_fin.inf' hU_ne (fun b ↦ ‖b - a‖)
  have hρ_pos : 0 < ρ := by
    rw [Finset.lt_inf'_iff]
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hbT
    · simp
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hbT))
  have hρ_le_one : ρ ≤ 1 := by
    have hmem : a + 1 ∈ U_fin := Finset.mem_insert_self _ _
    exact (Finset.inf'_le (fun b ↦ ‖b - a‖) hmem).trans_eq (by simp)
  refine ⟨ρ, hρ_pos, fun z hz hzS ↦ ?_⟩
  have hza : z ≠ a := hz.2
  have hz_ball : ‖z - a‖ < ρ := mem_ball_iff_norm.mp hz.1
  have hz_cb : z ∈ closedBall (0 : ℂ) (‖a‖ + 1) := by
    rw [mem_closedBall_zero_iff]
    calc
      ‖z‖ = ‖a + (z - a)‖ := by ring_nf
      _ ≤ ‖a‖ + ‖z - a‖ := norm_add_le _ _
      _ ≤ ‖a‖ + 1 := by linarith
  have hzT : z ∈ T :=
    Finset.mem_erase.mpr ⟨hza, (Set.Finite.mem_toFinset _).mpr ⟨hzS, hz_cb⟩⟩
  have hle : ρ ≤ ‖z - a‖ := Finset.inf'_le (fun b ↦ ‖b - a‖) (Finset.mem_insert_of_mem hzT)
  exact not_lt_of_ge hle hz_ball

private noncomputable def negPowerSeries (d : ℤ → ℂ) : FormalMultilinearSeries ℂ ℂ ℂ
  | 0 => 0
  | k + 1 => ContinuousMultilinearMap.mkPiRing ℂ (Fin (k + 1)) (d (-((k : ℤ) + 1)))

private lemma negPowerSeries_apply_zero (d : ℤ → ℂ) (u : ℂ) :
    negPowerSeries d 0 (fun _ ↦ u) = 0 :=
  rfl

private lemma negPowerSeries_apply_succ (d : ℤ → ℂ) (k : ℕ) (u : ℂ) :
    negPowerSeries d (k + 1) (fun _ ↦ u) = u ^ (k + 1) * d (-((k : ℤ) + 1)) := by
  simp [negPowerSeries]

private lemma norm_negPowerSeries_succ (d : ℤ → ℂ) (k : ℕ) :
    ‖negPowerSeries d (k + 1)‖ = ‖d (-((k : ℤ) + 1))‖ :=
  ContinuousMultilinearMap.norm_mkPiRing (d (-((k : ℤ) + 1)))

private lemma negPowerSeries_radius_eq_top {f : ℂ → ℂ} {d : ℤ → ℂ} {a : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hser : TauCeti.HasLaurentSeriesOnAnnulus f d a 0 (ENNReal.ofReal ρ)) :
    (negPowerSeries d).radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun u ↦ ?_
  rw [← summable_nat_add_iff 1]
  let ρ₁ : ℝ := min (ρ / 2) ((u : ℝ) + 1)⁻¹
  have hρ₁_pos : 0 < ρ₁ := lt_min (half_pos hρ) (inv_pos.mpr (by positivity))
  have hρ₁_lt : ENNReal.ofReal ρ₁ < ENNReal.ofReal ρ :=
    (ENNReal.ofReal_lt_ofReal_iff hρ).mpr ((min_le_left _ _).trans_lt (half_lt_self hρ))
  have hsum := hser.summable_norm_mul_zpow_neg_add_one hρ₁_pos hρ₁_lt
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum
  rw [norm_negPowerSeries_succ]
  have hu_le : (u : ℝ) ≤ ρ₁⁻¹ := by
    have h1 : ρ₁ ≤ ((u : ℝ) + 1)⁻¹ := min_le_right _ _
    have h2 : (u : ℝ) + 1 ≤ ρ₁⁻¹ := (le_inv_comm₀ hρ₁_pos (by positivity)).mp h1
    linarith
  have hpow_le : (u : ℝ) ^ (k + 1) ≤ ρ₁ ^ (-((k : ℤ) + 1)) := by
    rw [← Int.negSucc_eq, zpow_negSucc, ← inv_pow]
    exact pow_le_pow_left₀ u.coe_nonneg hu_le (k + 1)
  exact mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)

private lemma differentiable_negPowerSeries_sum {f : ℂ → ℂ} {d : ℤ → ℂ} {a : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hser : TauCeti.HasLaurentSeriesOnAnnulus f d a 0 (ENNReal.ofReal ρ)) :
    Differentiable ℂ (negPowerSeries d).sum := by
  have hrad : (negPowerSeries d).radius = ⊤ := negPowerSeries_radius_eq_top hρ hser
  have hfps := (negPowerSeries d).hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  have han : AnalyticOnNhd ℂ (negPowerSeries d).sum univ := by
    simpa [hrad] using hfps.analyticOnNhd
  exact differentiableOn_univ.mp han.differentiableOn

private lemma negPowerSeries_sum_inv_sub_eq_laurentNegPart {f : ℂ → ℂ} {d : ℤ → ℂ} {a z : ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hser : TauCeti.HasLaurentSeriesOnAnnulus f d a 0 (ENNReal.ofReal ρ)) :
    (negPowerSeries d).sum (z - a)⁻¹ = TauCeti.laurentNegPart d a z := by
  have hrad : (negPowerSeries d).radius = ⊤ := negPowerSeries_radius_eq_top hρ hser
  have hmem : (z - a)⁻¹ ∈ eball (0 : ℂ) (negPowerSeries d).radius := by simp [hrad]
  have hsum := (negPowerSeries d).hasSum hmem
  rw [← hasSum_nat_add_iff' 1] at hsum
  simp only [Finset.sum_range_one, negPowerSeries_apply_zero, sub_zero,
    negPowerSeries_apply_succ] at hsum
  rw [TauCeti.laurentNegPart_def, ← hsum.tsum_eq]
  congr 1
  ext k
  rw [← Int.negSucc_eq, zpow_negSucc, ← inv_pow, smul_eq_mul]

private lemma analyticOnNhd_laurentSubtracted
    {S : Set ℂ} {f : ℂ → ℂ} {R : ℝ} {S_fin : Finset ℂ}
    (hS_cover : ∀ z ∈ ball (0 : ℂ) R, z ∈ S → z ∈ S_fin)
    (hfS : AnalyticOnNhd ℂ f Sᶜ)
    {ρ : ℂ → ℝ} (hρ_pos : ∀ a, 0 < ρ a) (hρ_ball : ∀ a, ball a (ρ a) \ {a} ⊆ Sᶜ) :
    let c : ℂ → ℤ → ℂ := fun a ↦ TauCeti.circleLaurentCoeff f a (ρ a / 2)
    let p : ℂ → ℂ → ℂ := fun a ↦ TauCeti.laurentNegPart (c a) a
    let h : ℂ → ℂ := fun z ↦
      if z ∈ S_fin then
        TauCeti.laurentPosPart (c z) z z - ∑ b ∈ S_fin.erase z, p b z
      else
        f z - ∑ b ∈ S_fin, p b z
    (∀ a : ℂ, TauCeti.HasLaurentSeriesOnAnnulus f (c a) a 0 (ENNReal.ofReal (ρ a))) ∧
      AnalyticOnNhd ℂ h (ball 0 R) := by
  intro c p h
  have hser : ∀ a : ℂ,
      TauCeti.HasLaurentSeriesOnAnnulus f (c a) a 0 (ENNReal.ofReal (ρ a)) := fun a ↦ by
    have hdiff : DifferentiableOn ℂ f (eball a (ENNReal.ofReal (ρ a)) \ closedBall a 0) := by
      refine hfS.differentiableOn.mono fun z hz ↦ hρ_ball a ⟨?_, ?_⟩
      · simpa [mem_eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff (hρ_pos a)] using hz.1
      · simpa [closedBall_zero] using hz.2
    exact hdiff.hasLaurentSeriesOnAnnulus le_rfl (half_pos (hρ_pos a))
      ((ENNReal.ofReal_lt_ofReal_iff (hρ_pos a)).mpr (half_lt_self (hρ_pos a)))
  have hp_an : ∀ a : ℂ, AnalyticOnNhd ℂ (p a) {a}ᶜ := fun a ↦ by
    simpa [closedBall_zero] using (hser a).analyticOnNhd_laurentNegPart
  refine ⟨hser, fun z₀ hz₀ ↦ ?_⟩
  by_cases hz₀S : z₀ ∈ S_fin
  · have hz₀_open : IsOpen (ball z₀ (ρ z₀) ∩ ((S_fin.erase z₀ : Finset ℂ) : Set ℂ)ᶜ) :=
      isOpen_ball.inter (Finset.finite_toSet _).isClosed.isOpen_compl
    have hz₀_mem : z₀ ∈ ball z₀ (ρ z₀) ∩ ((S_fin.erase z₀ : Finset ℂ) : Set ℂ)ᶜ :=
      ⟨mem_ball_self (hρ_pos z₀), fun hmem ↦ Finset.notMem_erase z₀ S_fin hmem⟩
    have hloc_an : AnalyticAt ℂ
        (fun z ↦ TauCeti.laurentPosPart (c z₀) z₀ z - ∑ b ∈ S_fin.erase z₀, p b z) z₀ := by
      refine ((hser z₀).analyticOnNhd_laurentPosPart z₀ (mem_eball_self ?_)).sub ?_
      · exact ENNReal.ofReal_pos.mpr (hρ_pos z₀)
      · refine Finset.analyticAt_fun_sum (S_fin.erase z₀) fun b hb ↦ ?_
        exact hp_an b z₀ (Finset.ne_of_mem_erase hb).symm
    refine hloc_an.congr ?_
    filter_upwards [hz₀_open.mem_nhds hz₀_mem] with z hz
    rcases eq_or_ne z z₀ with rfl | hzz₀
    · simp [h, hz₀S]
    · have hz_not_S : z ∉ S_fin := fun hmem ↦
        hz.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzz₀, hmem⟩))
      have hz_eb : z ∈ eball z₀ (ENNReal.ofReal (ρ z₀)) \ closedBall z₀ 0 := by
        refine ⟨?_, ?_⟩
        · simpa [mem_eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff (hρ_pos z₀)] using hz.1
        · simpa [closedBall_zero] using hzz₀
      have hf_split := (hser z₀).eq_laurentPosPart_add_laurentNegPart hz_eb
      have hsum_split : ∑ b ∈ S_fin, p b z = p z₀ z + ∑ b ∈ S_fin.erase z₀, p b z :=
        (Finset.add_sum_erase S_fin (fun b ↦ p b z) hz₀S).symm
      dsimp [h]
      simp only [hz_not_S, ↓reduceIte]
      rw [hsum_split, hf_split]
      change TauCeti.laurentPosPart (c z₀) z₀ z - ∑ b ∈ S_fin.erase z₀, p b z =
        TauCeti.laurentPosPart (c z₀) z₀ z + p z₀ z -
          (p z₀ z + ∑ b ∈ S_fin.erase z₀, p b z)
      ring
  · have hz₀_Sc : z₀ ∈ Sᶜ := fun hzS ↦ hz₀S (hS_cover z₀ hz₀ hzS)
    have hloc_open : IsOpen ((S_fin : Set ℂ)ᶜ) := S_fin.finite_toSet.isClosed.isOpen_compl
    have hloc_an : AnalyticAt ℂ (fun z ↦ f z - ∑ b ∈ S_fin, p b z) z₀ := by
      refine (hfS z₀ hz₀_Sc).sub (Finset.analyticAt_fun_sum S_fin fun b hb ↦ ?_)
      exact hp_an b z₀ (fun heq ↦ hz₀S (heq ▸ hb))
    refine hloc_an.congr ?_
    filter_upwards [hloc_open.mem_nhds (by simpa using hz₀S)] with z hz
    simp [h, show z ∉ S_fin from hz]

private lemma exists_poly_inv_sub_rep (P_a : ℂ[X]) (a : ℂ) {d₁ : ℕ} (hP : P_a.natDegree ≤ d₁) :
    ∃ N_a : ℂ[X], N_a.natDegree ≤ d₁ ∧
      ∀ z : ℂ, z ≠ a → N_a.eval z / ((X - Polynomial.C a) ^ d₁).eval z = P_a.eval (z - a)⁻¹ := by
  let N_a : ℂ[X] :=
    ∑ j ∈ Finset.range (d₁ + 1), Polynomial.C (P_a.coeff j) * (X - Polynomial.C a) ^ (d₁ - j)
  refine ⟨N_a, ?_, fun z hza ↦ ?_⟩
  · refine (natDegree_sum_le (Finset.range (d₁ + 1)) _).trans (Finset.sup_le fun j hj ↦ ?_)
    have hjd : j ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc
      (Polynomial.C (P_a.coeff j) * (X - Polynomial.C a) ^ (d₁ - j)).natDegree
          ≤ ((X - Polynomial.C a) ^ (d₁ - j)).natDegree := natDegree_C_mul_le _ _
      _ ≤ (d₁ - j) * (X - Polynomial.C a).natDegree := natDegree_pow_le
      _ = d₁ - j := by simp
      _ ≤ d₁ := Nat.sub_le d₁ j
  · have hza0 : z - a ≠ 0 := sub_ne_zero.mpr hza
    rw [eval_pow, eval_sub, eval_X, eval_C]
    have hN_eval : N_a.eval z =
        ∑ j ∈ Finset.range (d₁ + 1), P_a.coeff j * (z - a) ^ (d₁ - j) := by
      dsimp [N_a]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    rw [hN_eval, Finset.sum_div, P_a.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hP)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hadd : d₁ - j + j = d₁ := Nat.sub_add_cancel hjd
    rw [mul_div_assoc]
    congr 1
    calc
      (z - a) ^ (d₁ - j) / (z - a) ^ d₁
          = (z - a) ^ (d₁ - j) / ((z - a) ^ (d₁ - j) * (z - a) ^ j) := by rw [← pow_add, hadd]
      _ = ((z - a)⁻¹) ^ j := by
        rw [div_mul_eq_div_div, div_self (pow_ne_zero _ hza0), one_div, inv_pow]

private lemma rat_recombine_eval_and_degree (S_fin : Finset ℂ) (P₀ : ℂ[X]) (N : ℂ → ℂ[X])
    (d₀ d₁ : ℕ) (hP₀ : P₀.natDegree ≤ d₀) (hN : ∀ a ∈ S_fin, (N a).natDegree ≤ d₁) :
    let Q_a : ℂ → ℂ[X] := fun a ↦ (X - Polynomial.C a) ^ d₁
    let Q : ℂ[X] := ∏ a ∈ S_fin, Q_a a
    let P : ℂ[X] := P₀ * Q + ∑ a ∈ S_fin, N a * ∏ b ∈ S_fin.erase a, Q_a b
    Q ≠ 0 ∧ Q.natDegree ≤ S_fin.card * d₁ ∧ P.natDegree ≤ d₀ + S_fin.card * d₁ ∧
      (∀ z, z ∉ S_fin → Q.eval z ≠ 0 ∧
        P.eval z / Q.eval z = P₀.eval z + ∑ a ∈ S_fin, (N a).eval z / (Q_a a).eval z) := by
  intro Q_a Q P
  have hQ_a_ne : ∀ a : ℂ, Q_a a ≠ 0 := fun a ↦ pow_ne_zero _ (X_sub_C_ne_zero a)
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ hQ_a_ne a
  have hQ_a_deg : ∀ a : ℂ, (Q_a a).natDegree ≤ d₁ := fun a ↦
    natDegree_pow_le.trans (by simp)
  have hQ_deg : Q.natDegree ≤ S_fin.card * d₁ := by
    calc
      Q.natDegree ≤ ∑ a ∈ S_fin, (Q_a a).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _a ∈ S_fin, d₁ := Finset.sum_le_sum fun a _ ↦ hQ_a_deg a
      _ = S_fin.card * d₁ := by simp
  have hP_deg : P.natDegree ≤ d₀ + S_fin.card * d₁ := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (add_le_add hP₀ hQ_deg)
    · refine (natDegree_sum_le S_fin _).trans (Finset.sup_le fun a ha ↦ ?_)
      have hcard_pos : 0 < S_fin.card := Finset.card_pos.mpr ⟨a, ha⟩
      have hprod_deg : (∏ b ∈ S_fin.erase a, Q_a b).natDegree ≤ (S_fin.card - 1) * d₁ := by
        calc
          (∏ b ∈ S_fin.erase a, Q_a b).natDegree ≤ ∑ b ∈ S_fin.erase a, (Q_a b).natDegree :=
            natDegree_prod_le _ _
          _ ≤ ∑ _b ∈ S_fin.erase a, d₁ := Finset.sum_le_sum fun b _ ↦ hQ_a_deg b
          _ = (S_fin.card - 1) * d₁ := by simp [Finset.card_erase_of_mem ha]
      calc
        (N a * ∏ b ∈ S_fin.erase a, Q_a b).natDegree
            ≤ (N a).natDegree + (∏ b ∈ S_fin.erase a, Q_a b).natDegree := natDegree_mul_le
        _ ≤ d₁ + (S_fin.card - 1) * d₁ := add_le_add (hN a ha) hprod_deg
        _ = (1 + (S_fin.card - 1)) * d₁ := by ring
        _ = S_fin.card * d₁ := by congr 1; omega
        _ ≤ d₀ + S_fin.card * d₁ := Nat.le_add_left _ _
  refine ⟨hQ0, hQ_deg, hP_deg, fun z hzS ↦ ?_⟩
  have hQ_a_eval : ∀ a ∈ S_fin, (Q_a a).eval z ≠ 0 := fun a ha ↦ by
    have hza : z ≠ a := fun heq ↦ hzS (heq ▸ ha)
    simp [Q_a, sub_ne_zero.mpr hza]
  have hQz : Q.eval z ≠ 0 := by
    dsimp [Q]
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr hQ_a_eval
  refine ⟨hQz, ?_⟩
  have hP_eval : P.eval z = P₀.eval z * Q.eval z +
      ∑ a ∈ S_fin, (N a).eval z * ∏ b ∈ S_fin.erase a, (Q_a b).eval z := by
    dsimp [P]
    rw [eval_add, eval_mul, ← Polynomial.coe_evalRingHom, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [eval_mul, eval_prod]
  rw [hP_eval, add_div, mul_div_cancel_right₀ _ hQz, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hsplit : Q.eval z = (Q_a a).eval z * ∏ b ∈ S_fin.erase a, (Q_a b).eval z := by
    dsimp [Q]
    rw [eval_prod, ← Finset.mul_prod_erase S_fin (fun b ↦ (Q_a b).eval z) ha]
  have herase_ne : (∏ b ∈ S_fin.erase a, (Q_a b).eval z) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b hb ↦ hQ_a_eval b (Finset.erase_subset _ _ hb)
  rw [hsplit, mul_div_mul_right _ _ herase_ne]

/-- Any function analytic on an open neighborhood `U` of a compact set `K ⊆ ℂ` and analytic off a
discrete singular set `S` disjoint from `K` admits superexponentially decaying type-$(n, n)$ minimax
rational approximation errors on `K`. -/
theorem ratBestError_isSuperexpDecay_of_discrete_singularities
    {K U S : Set ℂ} {f : ℂ → ℂ} (hK : IsCompact K) :
    IsOpen U → K ⊆ U → (∀ R : ℝ, (S ∩ closedBall (0 : ℂ) R).Finite) → Disjoint S K →
    AnalyticOnNhd ℂ f U → AnalyticOnNhd ℂ f Sᶜ →
    IsSuperexpDecay (fun n ↦ ratBestError K n f) := by
  intro _ _ hS hSK _ hfS C hC
  have hC_pos : 0 < C := zero_lt_one.trans hC
  obtain ⟨r, hr1, hKr⟩ := hK.isBounded.subset_closedBall_lt 1 0
  have hr : 0 < r := zero_lt_one.trans hr1
  let R : ℝ := 2 * C ^ 2 * r + 1
  let S_fin : Finset ℂ := (hS R).toFinset
  have hmem_S_fin : ∀ a, a ∈ S_fin ↔ a ∈ S ∧ a ∈ closedBall (0 : ℂ) R := fun a ↦ by simp [S_fin]
  rcases S_fin.eq_empty_or_nonempty with hS_empty | hS_ne
  · have hball_sub : ball (0 : ℂ) R ⊆ Sᶜ := fun z hz hzS ↦ by
      have hz_mem : z ∈ S_fin := (hmem_S_fin z).mpr ⟨hzS, ball_subset_closedBall hz⟩
      rw [hS_empty] at hz_mem
      exact Finset.notMem_empty z hz_mem
    have hf_ball : DifferentiableOn ℂ f (ball 0 R) := (hfS.mono hball_sub).differentiableOn
    obtain ⟨M, hM, happrox⟩ :=
      exists_poly_approx_on_closedBall hr hC (by norm_num) hf_ball
    refine ⟨M, hM, fun n ↦ ?_⟩
    obtain ⟨p, hp_deg, hp_bound⟩ := happrox n
    have hpow : (C⁻¹) ^ (2 * (n + 1)) ≤ C ^ (-(n : ℤ)) := inv_pow_le_zpow_neg hC (by omega)
    have hsup : supNormOn K (fun z ↦ f z - p.eval z) ≤ M * C ^ (-(n : ℤ)) := by
      refine supNormOn_le (fun z hz ↦ ?_) (mul_nonneg hM.le (zpow_nonneg hC_pos.le _))
      exact (hp_bound z (hKr hz)).trans (mul_le_mul_of_nonneg_left hpow hM.le)
    exact (ratBestError_le_polyBestError K n f).trans
      ((polyBestError_le_of_poly p hp_deg).trans hsup)
  · choose ρ hρ_pos hρ_ball using fun a : ℂ ↦ exists_isolated_ball_of_discrete hS a
    have hS_cover : ∀ z ∈ ball (0 : ℂ) R, z ∈ S → z ∈ S_fin :=
      fun z hz hzS ↦ (hmem_S_fin z).mpr ⟨hzS, ball_subset_closedBall hz⟩
    obtain ⟨hser, hh_an⟩ := analyticOnNhd_laurentSubtracted hS_cover hfS hρ_pos hρ_ball
    let c : ℂ → ℤ → ℂ := fun a ↦ TauCeti.circleLaurentCoeff f a (ρ a / 2)
    let p : ℂ → ℂ → ℂ := fun a ↦ TauCeti.laurentNegPart (c a) a
    let g_a : ℂ → ℂ → ℂ := fun a ↦ (negPowerSeries (c a)).sum
    let h : ℂ → ℂ := fun z ↦
      if z ∈ S_fin then
        TauCeti.laurentPosPart (c z) z z - ∑ b ∈ S_fin.erase z, p b z
      else
        f z - ∑ b ∈ S_fin, p b z
    have hg_diff : ∀ a : ℂ, Differentiable ℂ (g_a a) :=
      fun a ↦ differentiable_negPowerSeries_sum (hρ_pos a) (hser a)
    have hp_eq_g : ∀ a z : ℂ, p a z = g_a a (z - a)⁻¹ :=
      fun a z ↦ (negPowerSeries_sum_inv_sub_eq_laurentNegPart (hρ_pos a) (hser a)).symm
    have hK_not_S_fin : ∀ z ∈ K, z ∉ S_fin := fun z hz hz_mem ↦
      disjoint_left.mp hSK ((hmem_S_fin z).mp hz_mem).1 hz
    have hf_eq_h_on_K : ∀ z ∈ K, f z = h z + ∑ a ∈ S_fin, p a z := fun z hz ↦ by
      dsimp [h]
      simp only [hK_not_S_fin z hz, ↓reduceIte]
      ring
    obtain ⟨M₀, hM₀_pos, happrox_h⟩ :=
      exists_poly_approx_on_closedBall hr hC (by norm_num) hh_an.differentiableOn
    let m : ℕ := S_fin.card
    have hm_pos : 0 < m := Finset.card_pos.mpr hS_ne
    let r_a : ℂ → ℝ := fun a ↦ supNormOn K (fun z ↦ (z - a)⁻¹) + 1
    have hr_a_pos : ∀ a : ℂ, 0 < r_a a := fun a ↦ by
      have := supNormOn_nonneg K (fun z ↦ (z - a)⁻¹)
      dsimp [r_a]; linarith
    have hinv_mem : ∀ a ∈ S_fin, ∀ z ∈ K, (z - a)⁻¹ ∈ closedBall (0 : ℂ) (r_a a) := by
      intro a ha z hzK
      have hcont : ContinuousOn (fun w : ℂ ↦ (w - a)⁻¹) K :=
        (continuous_sub_right a).continuousOn.inv₀ fun w hw hsub ↦
          hK_not_S_fin w hw (sub_eq_zero.mp hsub ▸ ha)
      rw [mem_closedBall_zero_iff]
      exact (norm_le_supNormOn hK hcont hzK).trans (by dsimp [r_a]; linarith)
    have happrox_a : ∀ a : ℂ, ∃ M_a > (0 : ℝ), ∀ d : ℕ, ∃ P_a : ℂ[X], P_a.natDegree ≤ d ∧
        ∀ u ∈ closedBall (0 : ℂ) (r_a a),
          ‖g_a a u - P_a.eval u‖ ≤ M_a * (C⁻¹) ^ (2 * m * (d + 1)) :=
      fun a ↦ exists_poly_approx_on_closedBall (hr_a_pos a) hC (by positivity)
        (hg_diff a).differentiableOn
    choose M_a hM_a_pos hP_a using happrox_a
    let M : ℝ := M₀ + ∑ a ∈ S_fin, M_a a
    have hM_pos : 0 < M :=
      add_pos_of_pos_of_nonneg hM₀_pos (Finset.sum_nonneg fun a _ ↦ (hM_a_pos a).le)
    refine ⟨M, hM_pos, fun n ↦ ?_⟩
    let d₀ : ℕ := n / 2
    let d₁ : ℕ := (n - d₀) / m
    have hdeg_le : d₀ + m * d₁ ≤ n := by
      have h1 : m * d₁ ≤ n - d₀ := Nat.mul_div_le (n - d₀) m
      have h2 : d₀ ≤ n := Nat.div_le_self n 2
      omega
    have hn_le_2d₀ : n ≤ 2 * (d₀ + 1) := by dsimp [d₀]; omega
    have hn_le_2md₁ : n ≤ 2 * m * (d₁ + 1) := by
      have hlt : n - d₀ < m * (d₁ + 1) := Nat.lt_mul_div_succ (n - d₀) hm_pos
      have h2 : n ≤ 2 * (n - d₀) := by dsimp [d₀]; omega
      calc
        n ≤ 2 * (n - d₀) := h2
        _ ≤ 2 * (m * (d₁ + 1)) := Nat.mul_le_mul_left 2 hlt.le
        _ = 2 * m * (d₁ + 1) := (Nat.mul_assoc 2 m (d₁ + 1)).symm
    obtain ⟨P₀, hP₀_deg, hP₀_bound⟩ := happrox_h d₀
    choose P_a hP_a_deg hP_a_bound using fun a : ℂ ↦ hP_a a d₁
    choose N_a hN_a_deg hN_a_eval using fun a : ℂ ↦ exists_poly_inv_sub_rep (P_a a) a (hP_a_deg a)
    let Q_a : ℂ → ℂ[X] := fun a ↦ (X - Polynomial.C a) ^ d₁
    let Q : ℂ[X] := ∏ a ∈ S_fin, Q_a a
    let P : ℂ[X] := P₀ * Q + ∑ a ∈ S_fin, N_a a * ∏ b ∈ S_fin.erase a, Q_a b
    have hrec := rat_recombine_eval_and_degree S_fin P₀ N_a d₀ d₁ hP₀_deg fun a _ ↦ hN_a_deg a
    rcases hrec with ⟨hQ0, hQ_deg, hP_deg, hQ_eval⟩
    have hP_n : P.natDegree ≤ n := hP_deg.trans hdeg_le
    have hQ_n : Q.natDegree ≤ n := hQ_deg.trans ((Nat.le_add_left _ d₀).trans hdeg_le)
    have hQ_K : ∀ z ∈ K, Q.eval z ≠ 0 := fun z hz ↦ (hQ_eval z (hK_not_S_fin z hz)).1
    have hrat_bound : supNormOn K (fun z ↦ f z - P.eval z / Q.eval z) ≤ M * C ^ (-(n : ℤ)) := by
      refine supNormOn_le (fun z hz ↦ ?_) (mul_nonneg hM_pos.le (zpow_nonneg hC_pos.le _))
      have hPQz := (hQ_eval z (hK_not_S_fin z hz)).2
      have hdiff : f z - P.eval z / Q.eval z =
          (h z - P₀.eval z) + ∑ a ∈ S_fin, (g_a a (z - a)⁻¹ - (P_a a).eval (z - a)⁻¹) := by
        rw [hf_eq_h_on_K z hz, hPQz]
        have hsum_eq : ∑ a ∈ S_fin, (N_a a).eval z / (Q_a a).eval z =
            ∑ a ∈ S_fin, (P_a a).eval (z - a)⁻¹ :=
          Finset.sum_congr rfl fun a ha ↦ hN_a_eval a z (fun heq ↦ hK_not_S_fin z hz (heq ▸ ha))
        have hsum_pg : ∑ a ∈ S_fin, p a z = ∑ a ∈ S_fin, g_a a (z - a)⁻¹ :=
          Finset.sum_congr rfl fun a _ ↦ hp_eq_g a z
        rw [hsum_eq, hsum_pg, Finset.sum_sub_distrib]
        ring
      have hpow0 : (C⁻¹) ^ (2 * (d₀ + 1)) ≤ C ^ (-(n : ℤ)) := inv_pow_le_zpow_neg hC hn_le_2d₀
      have hpow1 : (C⁻¹) ^ (2 * m * (d₁ + 1)) ≤ C ^ (-(n : ℤ)) := inv_pow_le_zpow_neg hC hn_le_2md₁
      have h0 : ‖h z - P₀.eval z‖ ≤ M₀ * C ^ (-(n : ℤ)) :=
        (hP₀_bound z (hKr hz)).trans (mul_le_mul_of_nonneg_left hpow0 hM₀_pos.le)
      have ha_sum : ‖∑ a ∈ S_fin, (g_a a (z - a)⁻¹ - (P_a a).eval (z - a)⁻¹)‖ ≤
          (∑ a ∈ S_fin, M_a a) * C ^ (-(n : ℤ)) := by
        calc
          ‖∑ a ∈ S_fin, (g_a a (z - a)⁻¹ - (P_a a).eval (z - a)⁻¹)‖
              ≤ ∑ a ∈ S_fin, ‖g_a a (z - a)⁻¹ - (P_a a).eval (z - a)⁻¹‖ := norm_sum_le _ _
          _ ≤ ∑ a ∈ S_fin, M_a a * C ^ (-(n : ℤ)) := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            exact (hP_a_bound a (z - a)⁻¹ (hinv_mem a ha z hz)).trans
              (mul_le_mul_of_nonneg_left hpow1 (hM_a_pos a).le)
          _ = (∑ a ∈ S_fin, M_a a) * C ^ (-(n : ℤ)) := (Finset.sum_mul _ _ _).symm
      calc
        ‖f z - P.eval z / Q.eval z‖
            = ‖(h z - P₀.eval z) + ∑ a ∈ S_fin, (g_a a (z - a)⁻¹ - (P_a a).eval (z - a)⁻¹)‖ := by
          rw [hdiff]
        _ ≤ ‖h z - P₀.eval z‖ + ‖∑ a ∈ S_fin, (g_a a (z - a)⁻¹ - (P_a a).eval (z - a)⁻¹)‖ :=
          norm_add_le _ _
        _ ≤ M₀ * C ^ (-(n : ℤ)) + (∑ a ∈ S_fin, M_a a) * C ^ (-(n : ℤ)) := add_le_add h0 ha_sum
        _ = M * C ^ (-(n : ℤ)) := by dsimp [M]; ring
    exact (ratBestError_le_of_rat P Q hP_n hQ_n hQ0 hQ_K).trans hrat_bound

end DiscreteSingularities

/-! ### 5. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Concrete positive witness with an isolated essential singularity outside `K`: the rational
minimax errors of `z ↦ Complex.exp ((z - 2)⁻¹)` on the closed unit disk decay
superexponentially. -/
theorem ratBestError_exp_inv_sub_two_isSuperexpDecay :
    IsSuperexpDecay
      (fun n ↦ ratBestError (closedBall 0 1) n (fun z ↦ Complex.exp ((z - 2)⁻¹))) := by
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (3 / 2) :=
    closedBall_subset_ball (by norm_num)
  have hS : ∀ R : ℝ, ({(2 : ℂ)} ∩ closedBall (0 : ℂ) R).Finite :=
    fun _ ↦ (Set.finite_singleton 2).inter_of_left _
  have hdisj : Disjoint ({(2 : ℂ)} : Set ℂ) (closedBall (0 : ℂ) 1) := by
    rw [disjoint_singleton_left, mem_closedBall_zero_iff]
    norm_num
  have hanU : AnalyticOnNhd ℂ (fun z ↦ Complex.exp ((z - 2)⁻¹)) (ball (0 : ℂ) (3 / 2)) := by
    intro z hz
    have hne : z - 2 ≠ 0 := by
      intro h0
      have hz2 : z = 2 := sub_eq_zero.mp h0
      rw [mem_ball_zero_iff, hz2] at hz
      norm_num at hz
    exact ((analyticAt_id.sub analyticAt_const).inv hne).cexp
  have hanS : AnalyticOnNhd ℂ (fun z ↦ Complex.exp ((z - 2)⁻¹)) ({(2 : ℂ)}ᶜ) := by
    intro z hz
    have hne : z - 2 ≠ 0 := sub_ne_zero.mpr (by simpa using hz)
    exact ((analyticAt_id.sub analyticAt_const).inv hne).cexp
  exact ratBestError_isSuperexpDecay_of_discrete_singularities (isCompact_closedBall 0 1)
    isOpen_ball hsub hS hdisj hanU hanS

/-- Any real sequence bounded below by `1` fails to decay superexponentially. -/
theorem not_isSuperexpDecay_of_ge_one {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ a n) :
    ¬ IsSuperexpDecay a := by
  intro h
  obtain ⟨M, _, hM⟩ := h 2 one_lt_two
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have h1 : 1 ≤ M * (2 : ℝ) ^ (-(n : ℤ)) := (ha n).trans (hM n)
  have hpow : (2 : ℝ) ^ n ≤ M := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    calc
      (2 : ℝ) ^ n = 1 * (2 : ℝ) ^ n := (one_mul _).symm
      _ ≤ (M * (2 : ℝ) ^ (-(n : ℤ))) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right h1 h2pos.le
      _ = M := by rw [mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ h2pos.ne', mul_one]
  have hlt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  linarith

/-- Concrete negative witness: the constant sequence `fun _ ↦ 1` does not decay
superexponentially. -/
theorem not_isSuperexpDecay_const_one : ¬ IsSuperexpDecay (fun _ ↦ 1) :=
  not_isSuperexpDecay_of_ge_one fun _ ↦ le_rfl

end Witnesses

end Complex
