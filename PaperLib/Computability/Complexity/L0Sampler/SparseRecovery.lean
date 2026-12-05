/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import CslibFrontier.Probability.PMF
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand

/-!
# Linear Sketching Schemes and Deterministic $s$-Sparse Recovery over $\mathbb{F}_p$

This module sets up the abstract interface for linear (mergeable) randomized sketching schemes over
$\mathbb{Z}^N$, defines the Cormode--Jowhari $\ell_0$-sampler parameters and Bertrand prime modulus,
proves the explicit $O(\log^2 N \cdot \log(2/\delta))$ bit-budget bounds, and proves deterministic
$s$-sparse recovery (via Vandermonde power sums over $\mathbb{F}_p$) together with the $2^{-m}$
binary linear fingerprint false-positive bound, all under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.l0Support`, `PaperLib.Computability.l0Norm`,
  `PaperLib.Computability.IsSignedUnitVec`: coordinate support, $\ell_0$-norm, and signed unit
  vectors in $\{-1, 0, 1\}^N$.
* `PaperLib.Computability.LinearSketchingScheme`: linear (mergeable) randomized sketching
  schemes over $\mathbb{Z}^N$ with finite additive sketch group $G$ satisfying $|G| \le 2^B$.
* `PaperLib.Computability.l0LevelCount`, `PaperLib.Computability.l0Sparsity`,
  `PaperLib.Computability.l0FingerprintBits`, `PaperLib.Computability.l0Modulus`,
  `PaperLib.Computability.l0BitBudget`: explicit sketch parameters and Bertrand prime modulus.
* `PaperLib.Computability.powerSumMap`, `PaperLib.Computability.binaryFingerprint`,
  `PaperLib.Computability.sparseDecode`: power-sum sketch over $\mathbb{F}_p$, binary linear
  fingerprint over $\mathbb{F}_2$, and deterministic $s$-sparse decoder.

## Main results

* `PaperLib.Computability.l0BitBudget_le`, `PaperLib.Computability.l0BitBudget_le_of_le_half`,
  `PaperLib.Computability.l0BitBudget_le_log`: explicit $O(\log^2 N \cdot \log(2/\delta))$
  bit-budget bounds.
* `PaperLib.Computability.powerSumMap_injOn`: injectivity of power sums over $\mathbb{F}_p$ on
  $s$-sparse signed unit vectors.
* `PaperLib.Computability.sparseDecode_self`,
  `PaperLib.Computability.toReal_toOuterMeasure_sparseDecode_ne_none_le`: decoder exactness for
  $\ell_0(Y) \le s$ and $2^{-m}$ false-positive bound for $\ell_0(Y) > s$.

## References

* Graham Cormode and Hossein Jowhari, *$\ell_p$ samplers and their applications: A survey*,
  ACM Computing Surveys **52** (2019), no. 1, Section 3.1.
* Hossein Jowhari, Mert Sağlam, and Gábor Tardos, *Tight bounds for $L_p$ samplers, finding
  duplicates in streams, and related problems*, Proceedings of PODS 2011, pp. 49--58.
* Michael Mitzenmacher and Eli Upfal, *Probability and Computing: Randomized Algorithms and
  Probabilistic Analysis*, Cambridge University Press, 2005.
-/

public section

namespace PaperLib.Computability

open scoped BigOperators ENNReal
open Cslib.Probability

section SupportAndNorm

/-- Coordinate support `supp(X) = {j ∈ Fin N | X j ≠ 0}` of an integer vector `X : Fin N → ℤ`. -/
@[expose]
def l0Support {N : ℕ} (X : Fin N → ℤ) : Finset (Fin N) :=
  Finset.univ.filter fun j ↦ X j ≠ 0

@[simp]
lemma mem_l0Support_iff {N : ℕ} {X : Fin N → ℤ} {j : Fin N} :
    j ∈ l0Support X ↔ X j ≠ 0 := by
  simp only [l0Support, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp]
lemma l0Support_zero (N : ℕ) : l0Support (0 : Fin N → ℤ) = ∅ := by
  ext j
  simp

/-- The $\ell_0$-norm `ℓ₀(X) = |supp(X)|` of an integer vector `X : Fin N → ℤ`. -/
@[expose]
def l0Norm {N : ℕ} (X : Fin N → ℤ) : ℕ :=
  (l0Support X).card

lemma l0Norm_eq_card_l0Support {N : ℕ} (X : Fin N → ℤ) :
    l0Norm X = (l0Support X).card :=
  rfl

@[simp]
lemma l0Norm_zero (N : ℕ) : l0Norm (0 : Fin N → ℤ) = 0 := by
  simp [l0Norm]

@[simp]
lemma l0Norm_eq_zero_iff {N : ℕ} {X : Fin N → ℤ} : l0Norm X = 0 ↔ X = 0 := by
  simp only [l0Norm, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, mem_l0Support_iff,
    not_not, funext_iff, Pi.zero_apply]

/-- Predicate characterizing signed unit vectors `X ∈ {-1, 0, 1}^N`. -/
@[expose]
def IsSignedUnitVec {N : ℕ} (X : Fin N → ℤ) : Prop :=
  ∀ j : Fin N, X j = -1 ∨ X j = 0 ∨ X j = 1

lemma isSignedUnitVec_iff_abs_le_one {N : ℕ} {X : Fin N → ℤ} :
    IsSignedUnitVec X ↔ ∀ j : Fin N, |X j| ≤ 1 := by
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · rcases h j with hneg | hzero | hpos
    · simp [hneg]
    · simp [hzero]
    · simp [hpos]
  · have hj := h j
    rw [abs_le] at hj
    omega

end SupportAndNorm

section Scheme

/-- A linear (mergeable) randomized sketching scheme of dimension `N` storing `B` bits:
a finite nonempty probability space `(Ω, μ)`, a finite additive abelian sketch group `G` of size
`|G| ≤ 2 ^ B`, an additive group homomorphism `sketch ω : (Fin N → ℤ) →+ G` for each `ω : Ω`,
and a deterministic query map `query : Ω → G → Option (Fin N)`. -/
structure LinearSketchingScheme.{u, v} (N B : ℕ) where
  /-- The finite nonempty sample space of shared randomness. -/
  Ω : Type u
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  /-- Probability mass function on `Ω`. -/
  μ : PMF Ω
  /-- The finite additive abelian sketch group. -/
  G : Type v
  [addCommGroupG : AddCommGroup G]
  [fintypeG : Fintype G]
  /-- Space bound `|G| ≤ 2 ^ B`. -/
  cardGLe : Fintype.card G ≤ 2 ^ B
  /-- Linear sketching map `S_ω : (Fin N → ℤ) →+ G`. -/
  sketch : Ω → (Fin N → ℤ) →+ G
  /-- Deterministic query recovery map. -/
  query : Ω → G → Option (Fin N)

attribute [instance] LinearSketchingScheme.fintypeΩ LinearSketchingScheme.nonemptyΩ
  LinearSketchingScheme.addCommGroupG LinearSketchingScheme.fintypeG

end Scheme

section Parameters

/-- Level parameter `L = ⌈log₂ N⌉ = Nat.clog 2 N`. -/
@[expose]
def l0LevelCount (N : ℕ) : ℕ :=
  Nat.clog 2 N

/-- Sparsity threshold `s = 12 * ⌈log₂(4 / δ)⌉₊`. -/
@[expose]
noncomputable def l0Sparsity (δ : ℝ) : ℕ :=
  12 * ⌈Real.logb 2 (4 / δ)⌉₊

lemma l0Sparsity_eq (δ : ℝ) :
    l0Sparsity δ = 12 * ⌈Real.logb 2 (4 / δ)⌉₊ :=
  rfl

/-- Fingerprint bit-length `m = ⌈log₂(2 * (L + 1) / δ)⌉₊`. -/
@[expose]
noncomputable def l0FingerprintBits (N : ℕ) (δ : ℝ) : ℕ :=
  ⌈Real.logb 2 (2 * ((l0LevelCount N : ℝ) + 1) / δ)⌉₊

private lemma exists_l0Modulus (N : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ max N 5 ≤ p ∧ p ≤ 2 * max N 5 - 2 := by
  have hpos : max N 5 - 1 ≠ 0 := by omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (max N 5 - 1) hpos
  exact ⟨p, hp, by omega, by omega⟩

/-- Prime modulus `p` chosen via Bertrand's postulate with `max N 5 ≤ p ≤ 2 * max N 5 - 2`. -/
noncomputable def l0Modulus (N : ℕ) : ℕ :=
  Classical.choose (exists_l0Modulus N)

lemma l0Modulus_prime (N : ℕ) : Nat.Prime (l0Modulus N) :=
  (Classical.choose_spec (exists_l0Modulus N)).1

lemma le_l0Modulus (N : ℕ) : N ≤ l0Modulus N :=
  (le_max_left N 5).trans (Classical.choose_spec (exists_l0Modulus N)).2.1

lemma five_le_l0Modulus (N : ℕ) : 5 ≤ l0Modulus N :=
  (le_max_right N 5).trans (Classical.choose_spec (exists_l0Modulus N)).2.1

lemma l0Modulus_le (N : ℕ) : l0Modulus N ≤ 2 * max N 5 - 2 :=
  (Classical.choose_spec (exists_l0Modulus N)).2.2

/-- Total sketch bit-budget `B = (L + 1) * (2 * s * ⌈log₂ p⌉ + m)`. -/
@[expose]
noncomputable def l0BitBudget (N : ℕ) (δ : ℝ) : ℕ :=
  (l0LevelCount N + 1) * (2 * l0Sparsity δ * Nat.clog 2 (l0Modulus N) + l0FingerprintBits N δ)

lemma one_le_l0LevelCount {N : ℕ} (hN : 2 ≤ N) : 1 ≤ l0LevelCount N :=
  Nat.clog_pos (by decide) hN

lemma le_two_pow_l0LevelCount (N : ℕ) : N ≤ 2 ^ l0LevelCount N :=
  Nat.le_pow_clog (by decide) N

lemma two_pow_l0LevelCount_lt_two_mul {N : ℕ} (hN : 2 ≤ N) :
    2 ^ l0LevelCount N < 2 * N := by
  have hpos : 1 ≤ l0LevelCount N := one_le_l0LevelCount hN
  have hlt : 2 ^ (l0LevelCount N).pred < N := Nat.pow_pred_clog_lt_self 2 hN
  have hpow : 2 ^ l0LevelCount N = 2 * 2 ^ (l0LevelCount N).pred := by
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos hpos, pow_succ']
  omega

lemma thirtysix_le_l0Sparsity {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    36 ≤ l0Sparsity δ := by
  have h4 : (4 : ℝ) < 4 / δ := (lt_div_iff₀ hδ0).mpr (by linarith)
  have hlog : (2 : ℝ) < Real.logb 2 (4 / δ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
    norm_num
    exact h4
  have hceil : 3 ≤ ⌈Real.logb 2 (4 / δ)⌉₊ := by
    by_contra hlt
    have hle : ⌈Real.logb 2 (4 / δ)⌉₊ ≤ 2 := by omega
    have hle' : Real.logb 2 (4 / δ) ≤ (2 : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hle)
    linarith
  unfold l0Sparsity
  omega

lemma three_le_l0FingerprintBits {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    3 ≤ l0FingerprintBits N δ := by
  have hL : 1 ≤ l0LevelCount N := one_le_l0LevelCount hN
  have hnum : (4 : ℝ) < 2 * ((l0LevelCount N : ℝ) + 1) / δ := by
    have hL' : (1 : ℝ) ≤ (l0LevelCount N : ℝ) := by exact_mod_cast hL
    have : (4 : ℝ) ≤ 2 * ((l0LevelCount N : ℝ) + 1) := by linarith
    exact (lt_div_iff₀ hδ0).mpr (by nlinarith)
  have hlog : (2 : ℝ) < Real.logb 2 (2 * ((l0LevelCount N : ℝ) + 1) / δ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
    norm_num
    exact hnum
  by_contra hlt
  have hle : l0FingerprintBits N δ ≤ 2 := by omega
  unfold l0FingerprintBits at hle
  have hle' : Real.logb 2 (2 * ((l0LevelCount N : ℝ) + 1) / δ) ≤ (2 : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hle)
  linarith

private lemma real_three_mul_le_two_rpow {x : ℝ} (hx : 1 ≤ x) : 3 * x ≤ (2 : ℝ) ^ (3 * x) := by
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : 2 * x ≤ 3 * x * Real.log 2 := by nlinarith
  have hu0 : 0 ≤ 3 * x * Real.log 2 := by positivity
  have hexp : 1 + (3 * x * Real.log 2) + (3 * x * Real.log 2) ^ 2 / 2 ≤
      Real.exp (3 * x * Real.log 2) := by
    have hsum := Real.sum_le_exp_of_nonneg hu0 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
      div_one] at hsum
    exact hsum
  have hrhs : (2 : ℝ) ^ (3 * x) = Real.exp (Real.log 2 * (3 * x)) :=
    Real.rpow_def_of_pos (by norm_num) (3 * x)
  rw [hrhs, mul_comm (Real.log 2) (3 * x)]
  nlinarith

/-- Explicit bit-budget bound `B ≤ 1095 * (log₂ N)² * log₂(2 / δ)` for all `N ≥ 2` and
`δ ∈ (0, 1)`. -/
theorem l0BitBudget_le {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (l0BitBudget N δ : ℝ) ≤ 1095 * (Real.logb 2 N) ^ 2 * Real.logb 2 (2 / δ) := by
  have hlogN_ge : 1 ≤ Real.logb 2 (N : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast hN
  have hlogδ_gt : 1 < Real.logb 2 (2 / δ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
    norm_num
    exact (lt_div_iff₀ hδ0).mpr (by linarith)
  have hL_lt : (l0LevelCount N : ℝ) < Real.logb 2 (N : ℝ) + 1 := by
    have hpos : 1 ≤ l0LevelCount N := one_le_l0LevelCount hN
    have hpow : 2 ^ (l0LevelCount N).pred < N := Nat.pow_pred_clog_lt_self 2 hN
    have hpowR : (2 : ℝ) ^ ((l0LevelCount N : ℝ) - 1) < (N : ℝ) := by
      have hpred : (l0LevelCount N : ℝ) - 1 = ((l0LevelCount N).pred : ℝ) := by
        rw [Nat.pred_eq_sub_one, Nat.cast_sub hpos, Nat.cast_one]
      rw [hpred, Real.rpow_natCast]
      exact_mod_cast hpow
    have hlt : (l0LevelCount N : ℝ) - 1 < Real.logb 2 (N : ℝ) :=
      (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mpr hpowR
    linarith
  have hL_succ_le : (l0LevelCount N : ℝ) + 1 ≤ 3 * Real.logb 2 (N : ℝ) := by linarith
  have hp_lt_pow : l0Modulus N < 2 ^ (l0LevelCount N + 3) := by
    have hp_le := l0Modulus_le N
    have hmax : 2 * max N 5 ≤ 5 * N := by omega
    have hNpow : N ≤ 2 ^ l0LevelCount N := le_two_pow_l0LevelCount N
    calc
      l0Modulus N ≤ 2 * max N 5 - 2 := hp_le
      _ < 8 * N := by omega
      _ ≤ 8 * 2 ^ l0LevelCount N := by omega
      _ = 2 ^ (l0LevelCount N + 3) := by ring
  have hclog_p : Nat.clog 2 (l0Modulus N) ≤ l0LevelCount N + 3 :=
    Nat.clog_le_of_le_pow hp_lt_pow.le
  have hclog_pR : (Nat.clog 2 (l0Modulus N) : ℝ) ≤ 5 * Real.logb 2 (N : ℝ) := by
    have h1 : (Nat.clog 2 (l0Modulus N) : ℝ) ≤ (l0LevelCount N : ℝ) + 3 := by exact_mod_cast hclog_p
    linarith
  have hs_le : (l0Sparsity δ : ℝ) ≤ 36 * Real.logb 2 (2 / δ) := by
    have h4eq : Real.logb 2 (4 / δ) = 1 + Real.logb 2 (2 / δ) := by
      have hdiv : (4 / δ : ℝ) = 2 * (2 / δ) := by ring
      rw [hdiv, Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
    have hceil_lt : (⌈Real.logb 2 (4 / δ)⌉₊ : ℝ) < Real.logb 2 (4 / δ) + 1 :=
      Nat.ceil_lt_add_one (by rw [h4eq]; linarith)
    have hceil_le : (⌈Real.logb 2 (4 / δ)⌉₊ : ℝ) ≤ 3 * Real.logb 2 (2 / δ) := by linarith
    have hs_eq : (l0Sparsity δ : ℝ) = 12 * (⌈Real.logb 2 (4 / δ)⌉₊ : ℝ) := by
      unfold l0Sparsity; push_cast; rfl
    linarith
  have hm_le : (l0FingerprintBits N δ : ℝ) ≤ 5 * Real.logb 2 (N : ℝ) * Real.logb 2 (2 / δ) := by
    have hm_eq : Real.logb 2 (2 * ((l0LevelCount N : ℝ) + 1) / δ) =
        Real.logb 2 ((l0LevelCount N : ℝ) + 1) + Real.logb 2 (2 / δ) := by
      have hmul : 2 * ((l0LevelCount N : ℝ) + 1) / δ = ((l0LevelCount N : ℝ) + 1) * (2 / δ) := by
        ring
      rw [hmul, Real.logb_mul (by positivity) (by positivity)]
    have hm_nonneg : 0 ≤ Real.logb 2 (2 * ((l0LevelCount N : ℝ) + 1) / δ) := by
      rw [hm_eq]
      have hL1 : 0 ≤ Real.logb 2 ((l0LevelCount N : ℝ) + 1) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      linarith
    have hceil_lt : (l0FingerprintBits N δ : ℝ) <
        Real.logb 2 (2 * ((l0LevelCount N : ℝ) + 1) / δ) + 1 :=
      Nat.ceil_lt_add_one hm_nonneg
    have hlog_L : Real.logb 2 ((l0LevelCount N : ℝ) + 1) ≤ 3 * Real.logb 2 (N : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
      exact hL_succ_le.trans (real_three_mul_le_two_rpow hlogN_ge)
    have hbound : (l0FingerprintBits N δ : ℝ) ≤ 4 * Real.logb 2 (N : ℝ) + Real.logb 2 (2 / δ) := by
      linarith
    have hprod : 4 * Real.logb 2 (N : ℝ) + Real.logb 2 (2 / δ) ≤
        5 * Real.logb 2 (N : ℝ) * Real.logb 2 (2 / δ) := by
      nlinarith
    exact hbound.trans hprod
  have hB_eq : (l0BitBudget N δ : ℝ) =
      ((l0LevelCount N : ℝ) + 1) *
        (2 * (l0Sparsity δ : ℝ) * (Nat.clog 2 (l0Modulus N) : ℝ) +
          (l0FingerprintBits N δ : ℝ)) := by
    unfold l0BitBudget
    push_cast
    rfl
  rw [hB_eq]
  have hinner : 2 * (l0Sparsity δ : ℝ) * (Nat.clog 2 (l0Modulus N) : ℝ) +
      (l0FingerprintBits N δ : ℝ) ≤
      365 * Real.logb 2 (N : ℝ) * Real.logb 2 (2 / δ) := by
    have h1 : 2 * (l0Sparsity δ : ℝ) * (Nat.clog 2 (l0Modulus N) : ℝ) ≤
        2 * (36 * Real.logb 2 (2 / δ)) * (5 * Real.logb 2 (N : ℝ)) := by
      gcongr
    linarith
  calc
    ((l0LevelCount N : ℝ) + 1) *
        (2 * (l0Sparsity δ : ℝ) * (Nat.clog 2 (l0Modulus N) : ℝ) +
          (l0FingerprintBits N δ : ℝ)) ≤
      (3 * Real.logb 2 (N : ℝ)) * (365 * Real.logb 2 (N : ℝ) * Real.logb 2 (2 / δ)) := by
        gcongr
    _ = 1095 * (Real.logb 2 (N : ℝ)) ^ 2 * Real.logb 2 (2 / δ) := by ring

/-- Bit-budget bound `B ≤ 2190 * (log₂ N)² * log₂(1 / δ)` whenever `N ≥ 2` and
`δ ∈ (0, 1 / 2]`. -/
theorem l0BitBudget_le_of_le_half {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ0 : 0 < δ)
    (hδhalf : δ ≤ 1 / 2) :
    (l0BitBudget N δ : ℝ) ≤ 2190 * (Real.logb 2 N) ^ 2 * Real.logb 2 (1 / δ) := by
  have hδ1 : δ < 1 := by linarith
  have h1 : (l0BitBudget N δ : ℝ) ≤ 1095 * (Real.logb 2 N) ^ 2 * Real.logb 2 (2 / δ) :=
    l0BitBudget_le hN hδ0 hδ1
  have hlogδ : 1 ≤ Real.logb 2 (1 / δ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have hpow : (2 : ℝ) ^ (1 : ℝ) = 2 := by norm_num
    rw [hpow, le_div_iff₀ hδ0]
    linarith
  have h2eq : Real.logb 2 (2 / δ) = 1 + Real.logb 2 (1 / δ) := by
    have hdiv : (2 / δ : ℝ) = 2 * (1 / δ) := by ring
    rw [hdiv, Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
  have h2le : Real.logb 2 (2 / δ) ≤ 2 * Real.logb 2 (1 / δ) := by linarith
  have hlogN_sq : 0 ≤ (Real.logb 2 (N : ℝ)) ^ 2 := sq_nonneg _
  nlinarith

/-- Natural-logarithm bit-budget bounds: `B ≤ 3700 * (ln N)² * ln(2 / δ)` for all `δ ∈ (0, 1)`,
and `B ≤ 7400 * (ln N)² * ln(1 / δ)` for all `δ ∈ (0, 1 / 2]`. -/
theorem l0BitBudget_le_log {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (l0BitBudget N δ : ℝ) ≤ 3700 * (Real.log N) ^ 2 * Real.log (2 / δ) ∧
      (δ ≤ 1 / 2 → (l0BitBudget N δ : ℝ) ≤ 7400 * (Real.log N) ^ 2 * Real.log (1 / δ)) := by
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hinv_lt : (Real.log 2)⁻¹ < 3 / 2 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  have hinv_pos : 0 < (Real.log 2)⁻¹ := inv_pos.mpr (by linarith)
  have hcube : (Real.log 2)⁻¹ ^ 3 < 27 / 8 := by
    calc
      (Real.log 2)⁻¹ ^ 3 < (3 / 2 : ℝ) ^ 3 := by gcongr
      _ = 27 / 8 := by norm_num
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlog2δ : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by
    rw [le_div_iff₀ hδ0]; linarith)
  refine ⟨?_, fun hhalf ↦ ?_⟩
  · have hbase := l0BitBudget_le hN hδ0 hδ1
    rw [Real.logb, Real.logb] at hbase
    have hrew : 1095 * (Real.log (N : ℝ) / Real.log 2) ^ 2 * (Real.log (2 / δ) / Real.log 2) =
        1095 * (Real.log 2)⁻¹ ^ 3 * ((Real.log (N : ℝ)) ^ 2 * Real.log (2 / δ)) := by
      ring
    rw [hrew] at hbase
    have hconst : 1095 * (Real.log 2)⁻¹ ^ 3 ≤ 3700 := by linarith
    have hnonneg : 0 ≤ (Real.log (N : ℝ)) ^ 2 * Real.log (2 / δ) := by positivity
    nlinarith
  · have hbase := l0BitBudget_le_of_le_half hN hδ0 hhalf
    rw [Real.logb, Real.logb] at hbase
    have hlog1δ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by
      rw [le_div_iff₀ hδ0]; linarith)
    have hrew : 2190 * (Real.log (N : ℝ) / Real.log 2) ^ 2 * (Real.log (1 / δ) / Real.log 2) =
        2190 * (Real.log 2)⁻¹ ^ 3 * ((Real.log (N : ℝ)) ^ 2 * Real.log (1 / δ)) := by
      ring
    rw [hrew] at hbase
    have hconst : 2190 * (Real.log 2)⁻¹ ^ 3 ≤ 7400 := by linarith
    have hnonneg : 0 ≤ (Real.log (N : ℝ)) ^ 2 * Real.log (1 / δ) := by positivity
    nlinarith

end Parameters

section SparseRecovery

/-- Power-sum map `M : (Fin N → ℤ) →+ (Fin (2 * s) → ZMod p)` defined by
`M_r(Y) = ∑ j, (Y j : ZMod p) * (j.val : ZMod p) ^ r.val`. -/
@[expose]
def powerSumMap (N s p : ℕ) : (Fin N → ℤ) →+ (Fin (2 * s) → ZMod p) where
  toFun Y r := ∑ j : Fin N, (Y j : ZMod p) * (j.val : ZMod p) ^ r.val
  map_zero' := by
    ext r
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  map_add' Y₁ Y₂ := by
    ext r
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

lemma powerSumMap_apply (N s p : ℕ) (Y : Fin N → ℤ) (r : Fin (2 * s)) :
    powerSumMap N s p Y r = ∑ j : Fin N, (Y j : ZMod p) * (j.val : ZMod p) ^ r.val :=
  rfl

/-- Binary linear fingerprint `Φ_w : (Fin N → ℤ) →+ (Fin m → ZMod 2)` defined by
`Φ_w(Y) i = ∑ j, (Y j : ZMod 2) * w j i`. -/
@[expose]
def binaryFingerprint {N m : ℕ} (w : Fin N → Fin m → ZMod 2) :
    (Fin N → ℤ) →+ (Fin m → ZMod 2) where
  toFun Y i := ∑ j : Fin N, (Y j : ZMod 2) * w j i
  map_zero' := by
    ext i
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  map_add' Y₁ Y₂ := by
    ext i
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

lemma binaryFingerprint_apply {N m : ℕ} (w : Fin N → Fin m → ZMod 2) (Y : Fin N → ℤ)
    (i : Fin m) :
    binaryFingerprint w Y i = ∑ j : Fin N, (Y j : ZMod 2) * w j i :=
  rfl

/-- Injectivity of the power-sum map `powerSumMap N s p` on `s`-sparse signed unit vectors
whenever `p` is prime, `N ≤ p`, and `5 ≤ p`. -/
theorem powerSumMap_injOn {N s p : ℕ} [Fact (Nat.Prime p)] (hNp : N ≤ p) (hp5 : 5 ≤ p)
    {Y Y' : Fin N → ℤ} (hY : IsSignedUnitVec Y) (hY' : IsSignedUnitVec Y')
    (hsY : l0Norm Y ≤ s) (hsY' : l0Norm Y' ≤ s)
    (hM : powerSumMap N s p Y = powerSumMap N s p Y') : Y = Y' := by
  classical
  let Z : Fin N → ℤ := Y - Y'
  let T : Finset (Fin N) := l0Support Z
  by_cases hT : T.Nonempty
  · exfalso
    have hT_sub : T ⊆ l0Support Y ∪ l0Support Y' := by
      intro j hj
      rw [mem_l0Support_iff] at hj
      rw [Finset.mem_union, mem_l0Support_iff, mem_l0Support_iff]
      by_contra hnot
      push Not at hnot
      have hZ0 : Z j = 0 := by simp [Z, hnot.1, hnot.2]
      exact hj hZ0
    have hT_card : T.card ≤ 2 * s := by
      calc
        T.card ≤ (l0Support Y ∪ l0Support Y').card := Finset.card_le_card hT_sub
        _ ≤ l0Norm Y + l0Norm Y' := Finset.card_union_le _ _
        _ ≤ 2 * s := by omega
    obtain ⟨u, hu⟩ := hT
    let P : Polynomial (ZMod p) :=
      ∏ v ∈ T.erase u, (Polynomial.X - Polynomial.C (v.val : ZMod p))
    have hdeg_le : P.natDegree ≤ (T.erase u).card := by
      calc
        P.natDegree ≤ ∑ v ∈ T.erase u, (Polynomial.X - Polynomial.C (v.val : ZMod p)).natDegree :=
          Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _v ∈ T.erase u, 1 := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [Polynomial.natDegree_X_sub_C]
        _ = (T.erase u).card := by simp
    have hcard_erase : (T.erase u).card = T.card - 1 := Finset.card_erase_of_mem hu
    have hT_pos : 0 < T.card := Finset.card_pos.mpr ⟨u, hu⟩
    have hdeg_lt : P.natDegree < 2 * s := by omega
    have heval_sum : ∀ v : Fin N,
        P.eval (v.val : ZMod p) =
          ∑ r : Fin (2 * s), P.coeff r.val * (v.val : ZMod p) ^ r.val := by
      intro v
      rw [Polynomial.eval_eq_sum_range' hdeg_lt,
        Fin.sum_univ_eq_sum_range (fun r ↦ P.coeff r * (v.val : ZMod p) ^ r)]
    have hMZ : ∀ r : Fin (2 * s),
        ∑ v ∈ T, (Z v : ZMod p) * (v.val : ZMod p) ^ r.val = 0 := by
      intro r
      have hdiff : powerSumMap N s p Y r - powerSumMap N s p Y' r = 0 := by
        rw [hM, sub_self]
      have hlin : powerSumMap N s p Y r - powerSumMap N s p Y' r =
          ∑ v : Fin N, (Z v : ZMod p) * (v.val : ZMod p) ^ r.val := by
        simp only [powerSumMap_apply, ← Finset.sum_sub_distrib, ← sub_mul, Z, Pi.sub_apply,
          Int.cast_sub]
      rw [hlin] at hdiff
      have hsub : ∑ v ∈ T, (Z v : ZMod p) * (v.val : ZMod p) ^ r.val =
          ∑ v : Fin N, (Z v : ZMod p) * (v.val : ZMod p) ^ r.val := by
        refine Finset.sum_subset (Finset.subset_univ T) fun v _ hvT ↦ ?_
        have hv0 : Z v = 0 := not_not.mp ((mem_l0Support_iff (X := Z)).not.mp hvT)
        simp [hv0]
      rw [hsub, hdiff]
    have hprod_eval : ∑ v ∈ T, (Z v : ZMod p) * P.eval (v.val : ZMod p) = 0 := by
      simp_rw [heval_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hfactor : ∑ v ∈ T, (Z v : ZMod p) * (P.coeff r.val * (v.val : ZMod p) ^ r.val) =
          P.coeff r.val * ∑ v ∈ T, (Z v : ZMod p) * (v.val : ZMod p) ^ r.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hfactor, hMZ r, mul_zero]
    have heval_zero : ∀ v ∈ T.erase u, P.eval (v.val : ZMod p) = 0 := by
      intro v hv
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact Finset.prod_eq_zero hv (sub_self _)
    have hsingle : ∑ v ∈ T, (Z v : ZMod p) * P.eval (v.val : ZMod p) =
        (Z u : ZMod p) * P.eval (u.val : ZMod p) := by
      rw [← Finset.add_sum_erase T (fun v ↦ (Z v : ZMod p) * P.eval (v.val : ZMod p)) hu]
      have hrest : ∑ v ∈ T.erase u, (Z v : ZMod p) * P.eval (v.val : ZMod p) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by rw [heval_zero v hv, mul_zero]
      rw [hrest, add_zero]
    have hZu_mul : (Z u : ZMod p) * P.eval (u.val : ZMod p) = 0 := by
      rw [← hsingle, hprod_eval]
    have heval_u_ne : P.eval (u.val : ZMod p) ≠ 0 := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Finset.prod_ne_zero_iff]
      intro v hv
      rw [sub_ne_zero]
      intro hcast
      have huv_ne : v ≠ u := (Finset.mem_erase.mp hv).1
      have hval : (u.val : ZMod p).val = (v.val : ZMod p).val := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (u.isLt.trans_le hNp),
        Nat.mod_eq_of_lt (v.isLt.trans_le hNp)] at hval
      exact huv_ne (Fin.ext hval.symm)
    have hZu_mod : (Z u : ZMod p) = 0 := (mul_eq_zero.mp hZu_mul).resolve_right heval_u_ne
    have hdiv : (p : ℤ) ∣ Z u := (ZMod.intCast_zmod_eq_zero_iff_dvd (Z u) p).mp hZu_mod
    have hYu : |Y u| ≤ 1 := isSignedUnitVec_iff_abs_le_one.mp hY u
    have hY'u : |Y' u| ≤ 1 := isSignedUnitVec_iff_abs_le_one.mp hY' u
    have hZ_abs : |Z u| ≤ 2 := by
      have h1 := abs_le.mp hYu
      have h2 := abs_le.mp hY'u
      rw [abs_le]
      dsimp only [Z, Pi.sub_apply]
      omega
    have hZu0 : Z u = 0 := by
      rcases hdiv with ⟨k, hk⟩
      have hZ_bound : -2 ≤ Z u ∧ Z u ≤ 2 := abs_le.mp hZ_abs
      have hp5' : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
      have hk0 : k = 0 := by nlinarith
      simp [hk, hk0]
    have hu_mem : Z u ≠ 0 := mem_l0Support_iff.mp hu
    exact hu_mem hZu0
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    ext j
    have hj : j ∉ T := by rw [hT]; simp
    have hj0 : Z j = 0 := not_not.mp ((mem_l0Support_iff (X := Z)).not.mp hj)
    dsimp only [Z, Pi.sub_apply] at hj0
    omega

/-- Deterministic `s`-sparse decoder over signed unit vectors: returns `some Y` when there exists
`Y ∈ {-1, 0, 1}^N` with `ℓ₀(Y) ≤ s`, `powerSumMap N s p Y = a`, and `binaryFingerprint w Y = b`,
and `none` otherwise. -/
noncomputable def sparseDecode (N s m p : ℕ) (w : Fin N → Fin m → ZMod 2)
    (ab : (Fin (2 * s) → ZMod p) × (Fin m → ZMod 2)) : Option (Fin N → ℤ) :=
  have : Decidable (∃ Y : Fin N → ℤ, IsSignedUnitVec Y ∧ l0Norm Y ≤ s ∧
      powerSumMap N s p Y = ab.fst ∧ binaryFingerprint w Y = ab.snd) :=
    Classical.propDecidable _
  if h : ∃ Y : Fin N → ℤ, IsSignedUnitVec Y ∧ l0Norm Y ≤ s ∧
      powerSumMap N s p Y = ab.fst ∧ binaryFingerprint w Y = ab.snd
  then some (Classical.choose h)
  else none

/-- Soundness of `sparseDecode`: if `Y ∈ {-1, 0, 1}^N` has `ℓ₀(Y) ≤ s`, then `sparseDecode`
recovers `Y` deterministically for every weight matrix `w`. -/
theorem sparseDecode_self {N s m p : ℕ} [Fact (Nat.Prime p)] (hNp : N ≤ p) (hp5 : 5 ≤ p)
    (w : Fin N → Fin m → ZMod 2) {Y : Fin N → ℤ} (hY : IsSignedUnitVec Y)
    (hsY : l0Norm Y ≤ s) :
    sparseDecode N s m p w (powerSumMap N s p Y, binaryFingerprint w Y) = some Y := by
  have hex : ∃ Y' : Fin N → ℤ, IsSignedUnitVec Y' ∧ l0Norm Y' ≤ s ∧
      powerSumMap N s p Y' = powerSumMap N s p Y ∧
      binaryFingerprint w Y' = binaryFingerprint w Y :=
    ⟨Y, hY, hsY, rfl, rfl⟩
  unfold sparseDecode
  split_ifs with h
  · congr 1
    have hspec := Classical.choose_spec h
    exact powerSumMap_injOn hNp hp5 hspec.1 hY hspec.2.1 hsY hspec.2.2.1
  · exact False.elim (h hex)

/-- False-positive probability bound: if `Y ∈ {-1, 0, 1}^N` satisfies `ℓ₀(Y) > s`, then under a
uniformly random weight matrix `w : Fin N → Fin m → ZMod 2`, `sparseDecode` returns `none` with
probability at least `1 - 2 ^ (-m)`. -/
theorem toReal_toOuterMeasure_sparseDecode_ne_none_le {N s m p : ℕ} [Fact (Nat.Prime p)]
    (hNp : N ≤ p) (hp5 : 5 ≤ p) {Y : Fin N → ℤ} (hY : IsSignedUnitVec Y)
    (hsY : s < l0Norm Y) :
    ((PMF.uniformOfFintype (Fin N → Fin m → ZMod 2)).toOuterMeasure
      {w | sparseDecode N s m p w (powerSumMap N s p Y, binaryFingerprint w Y) ≠ none}).toReal ≤
      (2 : ℝ) ^ (-(m : ℤ)) := by
  classical
  let C : Set (Fin N → ℤ) :=
    {Y' | IsSignedUnitVec Y' ∧ l0Norm Y' ≤ s ∧ powerSumMap N s p Y' = powerSumMap N s p Y}
  by_cases hC : C.Nonempty
  · obtain ⟨Y', hY'⟩ := hC
    obtain ⟨hY'vec, hY'norm, hY'M⟩ := hY'
    have hcard_lt : (l0Support Y').card < (l0Support Y).card := lt_of_le_of_lt hY'norm hsY
    have hnot_sub : ¬ l0Support Y ⊆ l0Support Y' := fun hsub ↦
      Nat.not_lt_of_ge (Finset.card_le_card hsub) hcard_lt
    obtain ⟨j₀, hj₀Y, hj₀Y'⟩ := Finset.not_subset.mp hnot_sub
    have hj₀Y_ne : Y j₀ ≠ 0 := mem_l0Support_iff.mp hj₀Y
    have hj₀Y'_eq : Y' j₀ = 0 := not_not.mp ((mem_l0Support_iff (X := Y')).not.mp hj₀Y')
    have hcoeff_j₀ : ((Y j₀ - Y' j₀ : ℤ) : ZMod 2) = 1 := by
      rcases hY j₀ with hneg | hzero | hpos
      · simp [hneg, hj₀Y'_eq]
      · exact absurd hzero hj₀Y_ne
      · simp [hpos, hj₀Y'_eq]
    let diffFp : (Fin N → Fin m → ZMod 2) → (Fin m → ZMod 2) :=
      fun w ↦ binaryFingerprint w Y - binaryFingerprint w Y'
    have hshift : ∀ c : Fin m → ZMod 2,
        ∃ e : Equiv.Perm (Fin N → Fin m → ZMod 2), ∀ w, diffFp (e w) = diffFp w + c := by
      intro c
      let δw : Fin N → Fin m → ZMod 2 := Function.update (0 : Fin N → Fin m → ZMod 2) j₀ c
      refine ⟨Equiv.addRight δw, fun w ↦ ?_⟩
      ext i
      simp only [Equiv.coe_addRight, diffFp, Pi.sub_apply, Pi.add_apply, binaryFingerprint_apply,
        mul_add, Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      have hterm : ∑ j : Fin N, ((Y j - Y' j : ℤ) : ZMod 2) * δw j i = c i := by
        rw [Finset.sum_eq_single j₀]
        · simp only [δw, Function.update_self, hcoeff_j₀, one_mul]
        · intro j _ hj
          simp only [δw, Function.update_of_ne hj, Pi.zero_apply, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j₀) hj
      have hcast : ∀ j : Fin N,
          ((Y j : ZMod 2) - (Y' j : ZMod 2)) = ((Y j - Y' j : ℤ) : ZMod 2) := fun j ↦ by
        rw [Int.cast_sub]
      have hlin1 : ∑ j : Fin N, ((Y j : ZMod 2) * w j i +
            (Y j : ZMod 2) * δw j i -
            ((Y' j : ZMod 2) * w j i + (Y' j : ZMod 2) * δw j i)) =
          ∑ j : Fin N, ((Y j : ZMod 2) - (Y' j : ZMod 2)) * w j i +
          ∑ j : Fin N, ((Y j - Y' j : ℤ) : ZMod 2) * δw j i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hcast j]
        ring
      have hlin2 : ∑ j : Fin N, (Y j : ZMod 2) * w j i - ∑ j : Fin N, (Y' j : ZMod 2) * w j i =
          ∑ j : Fin N, ((Y j : ZMod 2) - (Y' j : ZMod 2)) * w j i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [← hlin2] at hlin1
      have hsub_add :
          (∑ j : Fin N, (Y j : ZMod 2) * w j i + ∑ j : Fin N, (Y j : ZMod 2) * δw j i) -
          (∑ j : Fin N, (Y' j : ZMod 2) * w j i + ∑ j : Fin N, (Y' j : ZMod 2) * δw j i) =
          ∑ j : Fin N, ((Y j : ZMod 2) * w j i + (Y j : ZMod 2) * δw j i -
            ((Y' j : ZMod 2) * w j i + (Y' j : ZMod 2) * δw j i)) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      rw [hsub_add, hlin1, hterm, Finset.sum_sub_distrib]
    have hmap : (PMF.uniformOfFintype (Fin N → Fin m → ZMod 2)).map diffFp =
        PMF.uniformOfFintype (Fin m → ZMod 2) :=
      PMF.uniformOfFintype_map_of_shift hshift
    have hsub_event :
        {w | sparseDecode N s m p w (powerSumMap N s p Y, binaryFingerprint w Y) ≠ none} ⊆
          {w | diffFp w = 0} := by
      intro w hw
      simp only [Set.mem_ofPred_eq, sparseDecode, ne_eq, dite_eq_right_iff, not_forall] at hw
      obtain ⟨hex, _⟩ := hw
      let Y'' := Classical.choose hex
      have hY'' := Classical.choose_spec hex
      have heq : Y'' = Y' :=
        powerSumMap_injOn hNp hp5 hY''.1 hY'vec hY''.2.1 hY'norm (hY''.2.2.1.trans hY'M.symm)
      change diffFp w = 0
      dsimp only [diffFp]
      rw [sub_eq_zero, ← hY''.2.2.2]
      exact congrArg (binaryFingerprint w) heq
    have hle_map :
        (PMF.uniformOfFintype (Fin N → Fin m → ZMod 2)).toOuterMeasure {w | diffFp w = 0} ≤
          ((PMF.uniformOfFintype (Fin N → Fin m → ZMod 2)).map diffFp) 0 := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      refine le_of_eq (congrArg (PMF.uniformOfFintype (Fin N → Fin m → ZMod 2)).toOuterMeasure ?_)
      ext w
      simp [Set.mem_preimage, Set.mem_singleton_iff]
    have hmono := PMF.toOuterMeasure_mono (PMF.uniformOfFintype (Fin N → Fin m → ZMod 2))
      (Set.inter_subset_left.trans hsub_event)
    have hle_enn :
        (PMF.uniformOfFintype (Fin N → Fin m → ZMod 2)).toOuterMeasure
          {w | sparseDecode N s m p w (powerSumMap N s p Y, binaryFingerprint w Y) ≠ none} ≤
          ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
      calc
        _ ≤ (PMF.uniformOfFintype (Fin N → Fin m → ZMod 2)).toOuterMeasure {w | diffFp w = 0} :=
          hmono
        _ ≤ ((PMF.uniformOfFintype (Fin N → Fin m → ZMod 2)).map diffFp) 0 := hle_map
        _ = PMF.uniformOfFintype (Fin m → ZMod 2) 0 := by rw [hmap]
        _ = ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
          simp [PMF.uniformOfFintype_apply, ZMod.card]
    have hfin : ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := by
      simp [ENNReal.inv_eq_top]
    calc
      ((PMF.uniformOfFintype (Fin N → Fin m → ZMod 2)).toOuterMeasure
        {w | sparseDecode N s m p w (powerSumMap N s p Y, binaryFingerprint w Y) ≠ none}).toReal ≤
          (((2 ^ m : ℕ) : ℝ≥0∞)⁻¹).toReal := ENNReal.toReal_mono hfin hle_enn
      _ = (2 : ℝ) ^ (-(m : ℤ)) := by
        rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat,
          zpow_neg, zpow_natCast]
  · have hempty :
        {w | sparseDecode N s m p w (powerSumMap N s p Y, binaryFingerprint w Y) ≠ none} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, sparseDecode,
        dite_eq_right_iff]
      intro hex
      obtain ⟨Y', hY'1, hY'2, hY'3, _⟩ := hex
      exact False.elim (hC ⟨Y', hY'1, hY'2, hY'3⟩)
    rw [hempty]
    have h0 : (PMF.uniformOfFintype (Fin N → Fin m → ZMod 2)).toOuterMeasure ∅ = 0 := by simp
    rw [h0, ENNReal.toReal_zero]
    positivity

end SparseRecovery

end PaperLib.Computability
