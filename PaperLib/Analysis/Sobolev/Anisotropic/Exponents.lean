/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anisotropic Sobolev Exponents and Algebraic Calculus

This module defines the anisotropic harmonic mean `PaperLib.AnisotropicSobolev.anisoHarmonicMean`,
the anisotropic Sobolev conjugate `PaperLib.AnisotropicSobolev.anisoSobolevConj`, and the canonical
one-parameter family of scaled exponents `PaperLib.AnisotropicSobolev.anisoScaledExp` and scaled
conjugates `PaperLib.AnisotropicSobolev.anisoScaledConj` for exponent tuples `p : Fin N → ℝ`,
together with their reciprocal, sandwich, monotonicity, scaling, spread, and fixed-point identities.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.AnisotropicSobolev.anisoHarmonicMean`: harmonic mean `(N : ℝ) / ∑ j, (p j)⁻¹`.
* `PaperLib.AnisotropicSobolev.anisoSobolevConj`: Sobolev conjugate `N * p̄ / (N - p̄)`.
* `PaperLib.AnisotropicSobolev.anisoScaledExp`: scaled exponent
  `N * (p̄ - θ) / (p̄ * (N - θ)) * p j`.
* `PaperLib.AnisotropicSobolev.anisoScaledConj`: scaled conjugate `N * (p̄ - θ) / (N - p̄)`.

## Main results

* `PaperLib.AnisotropicSobolev.inv_anisoHarmonicMean`,
  `PaperLib.AnisotropicSobolev.inv_anisoSobolevConj`: reciprocal identities.
* `PaperLib.AnisotropicSobolev.anisoHarmonicMean_ge_of_forall_ge`,
  `PaperLib.AnisotropicSobolev.anisoHarmonicMean_le_of_forall_le`,
  `PaperLib.AnisotropicSobolev.lt_anisoHarmonicMean_of_forall_lt`,
  `PaperLib.AnisotropicSobolev.anisoHarmonicMean_lt_of_forall_lt`: sandwich bounds for `p̄`.
* `PaperLib.AnisotropicSobolev.anisoHarmonicMean_anisoScaledExp`,
  `PaperLib.AnisotropicSobolev.anisoSobolevConj_anisoScaledExp`: mean and conjugate of scaled
  exponents.
* `PaperLib.AnisotropicSobolev.anisoScaledExp_lt_self_iff`,
  `PaperLib.AnisotropicSobolev.anisoScaledExp_lt_anisoScaledExp_iff`,
  `PaperLib.AnisotropicSobolev.one_lt_anisoScaledExp_iff`,
  `PaperLib.AnisotropicSobolev.one_lt_and_sub_one_lt_of_spread`: order and spread bounds.
* `PaperLib.AnisotropicSobolev.anisoScaledExp_fixedPoint_eq`,
  `PaperLib.AnisotropicSobolev.anisoScaledExp_fixedPoint_lt`: fixed-point identity and comparison.

## References

* M. Troisi, *Teoremi di inclusione per spazi di Sobolev non isotropi*, Ricerche Mat. **18**
  (1969), 3–24.
* A. Di Castro, *Existence and regularity results for anisotropic elliptic problems*, Adv.
  Nonlinear Stud. **9** (2009), 367–393.
-/

public section

noncomputable section

namespace PaperLib.AnisotropicSobolev

/-- Harmonic mean `(N : ℝ) / ∑ j : Fin N, (p j)⁻¹` of an exponent tuple `p : Fin N → ℝ`. -/
@[expose] def anisoHarmonicMean {N : ℕ} (p : Fin N → ℝ) : ℝ :=
  (N : ℝ) / ∑ j : Fin N, (p j)⁻¹

/-- Definitional unfolding of `anisoHarmonicMean`. -/
theorem anisoHarmonicMean_def {N : ℕ} (p : Fin N → ℝ) :
    anisoHarmonicMean p = (N : ℝ) / ∑ j : Fin N, (p j)⁻¹ := rfl

/-- Anisotropic Sobolev conjugate `(N : ℝ) * p̄ / ((N : ℝ) - p̄)` where `p̄ = anisoHarmonicMean p`.
-/
@[expose] def anisoSobolevConj {N : ℕ} (p : Fin N → ℝ) : ℝ :=
  (N : ℝ) * anisoHarmonicMean p / ((N : ℝ) - anisoHarmonicMean p)

/-- Definitional unfolding of `anisoSobolevConj`. -/
theorem anisoSobolevConj_def {N : ℕ} (p : Fin N → ℝ) :
    anisoSobolevConj p = (N : ℝ) * anisoHarmonicMean p / ((N : ℝ) - anisoHarmonicMean p) := rfl

/-- Scaled anisotropic exponent `(N * (p̄ - θ) / (p̄ * (N - θ))) * p j`. -/
@[expose] def anisoScaledExp {N : ℕ} (p : Fin N → ℝ) (θ : ℝ) (j : Fin N) : ℝ :=
  (N : ℝ) * (anisoHarmonicMean p - θ) / (anisoHarmonicMean p * ((N : ℝ) - θ)) * p j

/-- Definitional unfolding of `anisoScaledExp`. -/
theorem anisoScaledExp_def {N : ℕ} (p : Fin N → ℝ) (θ : ℝ) (j : Fin N) :
    anisoScaledExp p θ j =
      (N : ℝ) * (anisoHarmonicMean p - θ) / (anisoHarmonicMean p * ((N : ℝ) - θ)) * p j := rfl

/-- Scaled anisotropic Sobolev conjugate `N * (p̄ - θ) / (N - p̄)`. -/
@[expose] def anisoScaledConj {N : ℕ} (p : Fin N → ℝ) (θ : ℝ) : ℝ :=
  (N : ℝ) * (anisoHarmonicMean p - θ) / ((N : ℝ) - anisoHarmonicMean p)

/-- Definitional unfolding of `anisoScaledConj`. -/
theorem anisoScaledConj_def {N : ℕ} (p : Fin N → ℝ) (θ : ℝ) :
    anisoScaledConj p θ =
      (N : ℝ) * (anisoHarmonicMean p - θ) / ((N : ℝ) - anisoHarmonicMean p) := rfl

/-- Harmonic mean in dimension zero vanishes. -/
@[simp]
theorem anisoHarmonicMean_finZero (p : Fin 0 → ℝ) : anisoHarmonicMean p = 0 := by
  simp [anisoHarmonicMean_def]

/-- Harmonic mean of the zero exponent tuple vanishes. -/
@[simp]
theorem anisoHarmonicMean_zero {N : ℕ} : anisoHarmonicMean (0 : Fin N → ℝ) = 0 := by
  simp [anisoHarmonicMean_def]

/-- Constant-exponent simplification for `anisoHarmonicMean` in positive dimension. -/
@[simp]
theorem anisoHarmonicMean_const_succ {n : ℕ} (p₀ : ℝ) :
    anisoHarmonicMean (fun _ : Fin (n + 1) ↦ p₀) = p₀ := by
  rw [anisoHarmonicMean_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), inv_inv]

/-- Constant-exponent simplification for `anisoHarmonicMean`. -/
theorem anisoHarmonicMean_const {N : ℕ} (hN : N ≠ 0) (p₀ : ℝ) :
    anisoHarmonicMean (fun _ : Fin N ↦ p₀) = p₀ := by
  rw [anisoHarmonicMean_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN), inv_inv]

/-- Anisotropic Sobolev conjugate of the zero tuple vanishes. -/
@[simp]
theorem anisoSobolevConj_zero {N : ℕ} : anisoSobolevConj (0 : Fin N → ℝ) = 0 := by
  simp [anisoSobolevConj_def]

/-- Scaled exponent of the zero tuple vanishes. -/
@[simp]
theorem anisoScaledExp_zero {N : ℕ} (θ : ℝ) (j : Fin N) :
    anisoScaledExp (0 : Fin N → ℝ) θ j = 0 := by
  simp [anisoScaledExp_def]

/-- Scaled conjugate at `(0 : Fin (n + 1) → ℝ)` simplifies to `-θ`. -/
@[simp]
theorem anisoScaledConj_zero {n : ℕ} (θ : ℝ) :
    anisoScaledConj (0 : Fin (n + 1) → ℝ) θ = -θ := by
  simp only [anisoScaledConj_def, anisoHarmonicMean_zero, zero_sub, sub_zero]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hn]

/-- Scaled conjugate at `θ = 0` equals `anisoSobolevConj`. -/
@[simp]
theorem anisoScaledConj_zero_right {N : ℕ} (p : Fin N → ℝ) :
    anisoScaledConj p 0 = anisoSobolevConj p := by
  simp [anisoScaledConj_def, anisoSobolevConj_def]

/-- Scaled exponent at `θ = 0` recovers `p j` when `N ≠ 0` and `anisoHarmonicMean p ≠ 0`. -/
theorem anisoScaledExp_zero_right {N : ℕ} {p : Fin N → ℝ} (hN : N ≠ 0)
    (hpbar : anisoHarmonicMean p ≠ 0) (j : Fin N) : anisoScaledExp p 0 j = p j := by
  have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [anisoScaledExp_def]
  simp only [sub_zero]
  field_simp [hNreal, hpbar]

/-- Constant-exponent simplification for `anisoScaledExp`. -/
theorem anisoScaledExp_const {N : ℕ} (hN : N ≠ 0) {p₀ : ℝ} (hp₀ : p₀ ≠ 0)
    (θ : ℝ) (j : Fin N) :
    anisoScaledExp (fun _ : Fin N ↦ p₀) θ j = (N : ℝ) * (p₀ - θ) / ((N : ℝ) - θ) := by
  rw [anisoScaledExp_def, anisoHarmonicMean_const hN p₀]
  field_simp [hp₀]

/-- Scaling of `anisoHarmonicMean` under nonzero scalar multiplication of exponents. -/
theorem anisoHarmonicMean_smul {N : ℕ} (p : Fin N → ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    anisoHarmonicMean (fun j ↦ lam * p j) = lam * anisoHarmonicMean p := by
  rw [anisoHarmonicMean_def, anisoHarmonicMean_def]
  simp_rw [mul_inv, ← Finset.mul_sum]
  field_simp [hlam]

/-- Reciprocal identity `(anisoHarmonicMean p)⁻¹ = (∑ j, (p j)⁻¹) / N`. -/
theorem inv_anisoHarmonicMean {N : ℕ} (p : Fin N → ℝ) :
    (anisoHarmonicMean p)⁻¹ = (∑ j : Fin N, (p j)⁻¹) / (N : ℝ) := by
  rw [anisoHarmonicMean_def, inv_div]

/-- Reciprocal identity `(anisoSobolevConj p)⁻¹ = (anisoHarmonicMean p)⁻¹ - N⁻¹` whenever
`anisoHarmonicMean p ≠ 0`. -/
theorem inv_anisoSobolevConj {N : ℕ} {p : Fin N → ℝ} (hp : anisoHarmonicMean p ≠ 0) :
    (anisoSobolevConj p)⁻¹ = (anisoHarmonicMean p)⁻¹ - (N : ℝ)⁻¹ := by
  have hN : (N : ℝ) ≠ 0 := fun h0 ↦ hp (by simp [anisoHarmonicMean_def, h0])
  rw [anisoSobolevConj_def, inv_div]
  field_simp [hN, hp]

/-- Positivity of `anisoHarmonicMean p` for positive dimension `N` and positive exponents. -/
theorem anisoHarmonicMean_pos {N : ℕ} {p : Fin N → ℝ} (hN : 0 < N) (hp : ∀ j, 0 < p j) :
    0 < anisoHarmonicMean p := by
  have hsum : 0 < ∑ j : Fin N, (p j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hp j)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  rw [anisoHarmonicMean_def]
  positivity

/-- Lower bound `a ≤ anisoHarmonicMean p` when `0 < N`, `0 < a`, and `∀ j, a ≤ p j`. -/
theorem anisoHarmonicMean_ge_of_forall_ge {N : ℕ} {p : Fin N → ℝ} {a : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hp : ∀ j, a ≤ p j) : a ≤ anisoHarmonicMean p := by
  have hsum_pos : 0 < ∑ j : Fin N, (p j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (ha.trans_le (hp j))) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hsum_le : ∑ j : Fin N, (p j)⁻¹ ≤ (N : ℝ) * a⁻¹ :=
    (Finset.sum_le_sum fun j _ ↦ inv_anti₀ ha (hp j)).trans_eq (by simp)
  rw [anisoHarmonicMean_def, le_div_iff₀ hsum_pos]
  calc
    a * ∑ j : Fin N, (p j)⁻¹ ≤ a * ((N : ℝ) * a⁻¹) :=
      mul_le_mul_of_nonneg_left hsum_le ha.le
    _ = (N : ℝ) := by field_simp [ha.ne']

/-- Upper bound `anisoHarmonicMean p ≤ b` when `0 < N`, `∀ j, 0 < p j`, and `∀ j, p j ≤ b`. -/
theorem anisoHarmonicMean_le_of_forall_le {N : ℕ} {p : Fin N → ℝ} {b : ℝ}
    (hN : 0 < N) (hp : ∀ j, 0 < p j) (hpb : ∀ j, p j ≤ b) : anisoHarmonicMean p ≤ b := by
  have hb : 0 < b := (hp ⟨0, hN⟩).trans_le (hpb ⟨0, hN⟩)
  have hsum_pos : 0 < ∑ j : Fin N, (p j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hp j)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hsum_ge : (N : ℝ) * b⁻¹ ≤ ∑ j : Fin N, (p j)⁻¹ :=
    (by simp : (N : ℝ) * b⁻¹ = ∑ _j : Fin N, b⁻¹).trans_le
      (Finset.sum_le_sum fun j _ ↦ inv_anti₀ (hp j) (hpb j))
  rw [anisoHarmonicMean_def, div_le_iff₀ hsum_pos]
  calc
    (N : ℝ) = b * ((N : ℝ) * b⁻¹) := by field_simp [hb.ne']
    _ ≤ b * ∑ j : Fin N, (p j)⁻¹ := mul_le_mul_of_nonneg_left hsum_ge hb.le

/-- Strict lower bound `a < anisoHarmonicMean p` when `0 < N`, `0 ≤ a`, and `∀ j, a < p j`. -/
theorem lt_anisoHarmonicMean_of_forall_lt {N : ℕ} {p : Fin N → ℝ} {a : ℝ}
    (hN : 0 < N) (ha : 0 ≤ a) (hp : ∀ j, a < p j) : a < anisoHarmonicMean p := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · exact anisoHarmonicMean_pos hN hp
  · have hp_pos : ∀ j, 0 < p j := fun j ↦ ha_pos.trans (hp j)
    have hsum_pos : 0 < ∑ j : Fin N, (p j)⁻¹ :=
      Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hp_pos j)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have hsum_lt : ∑ j : Fin N, (p j)⁻¹ < (N : ℝ) * a⁻¹ := by
      have hlt : ∑ j : Fin N, (p j)⁻¹ < ∑ _j : Fin N, a⁻¹ :=
        Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ inv_strictAnti₀ ha_pos (hp j)
      simpa using hlt
    rw [anisoHarmonicMean_def, lt_div_iff₀ hsum_pos]
    calc
      a * ∑ j : Fin N, (p j)⁻¹ < a * ((N : ℝ) * a⁻¹) :=
        mul_lt_mul_of_pos_left hsum_lt ha_pos
      _ = (N : ℝ) := by field_simp [ha_pos.ne']

/-- Strict upper bound `anisoHarmonicMean p < b` when `0 < N`, `∀ j, 0 < p j`, and
`∀ j, p j < b`. -/
theorem anisoHarmonicMean_lt_of_forall_lt {N : ℕ} {p : Fin N → ℝ} {b : ℝ}
    (hN : 0 < N) (hp : ∀ j, 0 < p j) (hpb : ∀ j, p j < b) : anisoHarmonicMean p < b := by
  have hb : 0 < b := (hp ⟨0, hN⟩).trans (hpb ⟨0, hN⟩)
  have hsum_pos : 0 < ∑ j : Fin N, (p j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hp j)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hsum_gt : (N : ℝ) * b⁻¹ < ∑ j : Fin N, (p j)⁻¹ := by
    have hlt : ∑ _j : Fin N, b⁻¹ < ∑ j : Fin N, (p j)⁻¹ :=
      Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ inv_strictAnti₀ (hp j) (hpb j)
    simpa using hlt
  rw [anisoHarmonicMean_def, div_lt_iff₀ hsum_pos]
  calc
    (N : ℝ) = b * ((N : ℝ) * b⁻¹) := by field_simp [hb.ne']
    _ < b * ∑ j : Fin N, (p j)⁻¹ := mul_lt_mul_of_pos_left hsum_gt hb

/-- Positivity of `anisoSobolevConj p` in the subcritical regime `anisoHarmonicMean p < N`. -/
theorem anisoSobolevConj_pos {N : ℕ} {p : Fin N → ℝ} (hN : 0 < N) (hp : ∀ j, 0 < p j)
    (hpN : anisoHarmonicMean p < N) : 0 < anisoSobolevConj p := by
  have hpbar := anisoHarmonicMean_pos hN hp
  have hsub := sub_pos.mpr hpN
  rw [anisoSobolevConj_def]
  positivity

/-- The anisotropic Sobolev conjugate dominates the harmonic mean: `p̄ ≤ p̄*` for `p̄ < N`. -/
theorem le_anisoSobolevConj {N : ℕ} {p : Fin N → ℝ} (hpN : anisoHarmonicMean p < N) :
    anisoHarmonicMean p ≤ anisoSobolevConj p := by
  rw [anisoSobolevConj_def, le_div_iff₀ (sub_pos.mpr hpN)]
  nlinarith [sq_nonneg (anisoHarmonicMean p)]

/-- Strictly above `p̄` in the subcritical positive regime: `p̄ < p̄*`. -/
theorem lt_anisoSobolevConj {N : ℕ} {p : Fin N → ℝ} (hN : 0 < N) (hp : ∀ j, 0 < p j)
    (hpN : anisoHarmonicMean p < N) : anisoHarmonicMean p < anisoSobolevConj p := by
  have hpbar := anisoHarmonicMean_pos hN hp
  rw [anisoSobolevConj_def, lt_div_iff₀ (sub_pos.mpr hpN)]
  nlinarith

/-- Scaling of `anisoSobolevConj` under nonzero scalar multiplication of exponents. -/
theorem anisoSobolevConj_smul {N : ℕ} {p : Fin N → ℝ} {lam : ℝ} (hlam : lam ≠ 0) :
    anisoSobolevConj (fun j ↦ lam * p j) =
      (N : ℝ) * (lam * anisoHarmonicMean p) / ((N : ℝ) - lam * anisoHarmonicMean p) := by
  rw [anisoSobolevConj_def, anisoHarmonicMean_smul p hlam]

/-- Harmonic mean of `anisoScaledExp p θ` when `anisoHarmonicMean p ≠ 0` and `θ ≠ N`. -/
theorem anisoHarmonicMean_anisoScaledExp {N : ℕ} {p : Fin N → ℝ} {θ : ℝ}
    (hpbar : anisoHarmonicMean p ≠ 0) (hθ : θ ≠ N) :
    anisoHarmonicMean (anisoScaledExp p θ) =
      (N : ℝ) * (anisoHarmonicMean p - θ) / ((N : ℝ) - θ) := by
  have hN : (N : ℝ) ≠ 0 := fun h0 ↦ hpbar (by simp [anisoHarmonicMean_def, h0])
  have hNθ : (N : ℝ) - θ ≠ 0 := sub_ne_zero.mpr hθ.symm
  by_cases hpθ : anisoHarmonicMean p - θ = 0
  · have hzero : anisoScaledExp p θ = 0 := by
      ext j
      simp [anisoScaledExp_def, hpθ]
    rw [hzero, anisoHarmonicMean_zero, hpθ, mul_zero, zero_div]
  · let lam : ℝ :=
      (N : ℝ) * (anisoHarmonicMean p - θ) / (anisoHarmonicMean p * ((N : ℝ) - θ))
    have hlam : lam ≠ 0 :=
      div_ne_zero (mul_ne_zero hN hpθ) (mul_ne_zero hpbar hNθ)
    have hexp : anisoScaledExp p θ = fun j ↦ lam * p j := rfl
    rw [hexp, anisoHarmonicMean_smul p hlam]
    dsimp only [lam]
    field_simp [hpbar, hNθ]

/-- The anisotropic Sobolev conjugate of `anisoScaledExp p θ` equals `anisoScaledConj p θ`. -/
theorem anisoSobolevConj_anisoScaledExp {N : ℕ} {p : Fin N → ℝ} {θ : ℝ}
    (hpbar : anisoHarmonicMean p ≠ 0) (hθ : θ ≠ N) :
    anisoSobolevConj (anisoScaledExp p θ) = anisoScaledConj p θ := by
  have hN : (N : ℝ) ≠ 0 := fun h0 ↦ hpbar (by simp [anisoHarmonicMean_def, h0])
  have hNθ : (N : ℝ) - θ ≠ 0 := sub_ne_zero.mpr hθ.symm
  rw [anisoSobolevConj_def, anisoHarmonicMean_anisoScaledExp hpbar hθ, anisoScaledConj_def]
  have hnum :
      (N : ℝ) * ((N : ℝ) * (anisoHarmonicMean p - θ) / ((N : ℝ) - θ)) =
        ((N : ℝ) / ((N : ℝ) - θ)) * ((N : ℝ) * (anisoHarmonicMean p - θ)) := by
    ring
  have hden :
      (N : ℝ) - (N : ℝ) * (anisoHarmonicMean p - θ) / ((N : ℝ) - θ) =
        ((N : ℝ) / ((N : ℝ) - θ)) * ((N : ℝ) - anisoHarmonicMean p) := by
    field_simp [hNθ]
    ring
  have hfac : (N : ℝ) / ((N : ℝ) - θ) ≠ 0 := div_ne_zero hN hNθ
  rw [hnum, hden, mul_div_mul_left _ _ hfac]

/-- Characterization `anisoScaledExp p θ j < p j ↔ 0 < θ` when `0 < p̄ < N`, `0 < p j`, and
`θ < N`. -/
theorem anisoScaledExp_lt_self_iff {N : ℕ} {p : Fin N → ℝ} {θ : ℝ}
    (hpbar : 0 < anisoHarmonicMean p) (hpN : anisoHarmonicMean p < N) {j : Fin N}
    (hpj : 0 < p j) (hθN : θ < N) : anisoScaledExp p θ j < p j ↔ 0 < θ := by
  have hden : 0 < anisoHarmonicMean p * ((N : ℝ) - θ) :=
    mul_pos hpbar (sub_pos.mpr hθN)
  have hsub :
      p j - anisoScaledExp p θ j =
        p j * (((N : ℝ) - anisoHarmonicMean p) / (anisoHarmonicMean p * ((N : ℝ) - θ))) * θ := by
    rw [anisoScaledExp_def]
    field_simp [hpbar.ne', (sub_pos.mpr hθN).ne']
    ring
  have hfac :
      0 < p j * (((N : ℝ) - anisoHarmonicMean p) / (anisoHarmonicMean p * ((N : ℝ) - θ))) :=
    mul_pos hpj (div_pos (sub_pos.mpr hpN) hden)
  rw [← sub_pos (a := p j), hsub, mul_pos_iff_of_pos_left hfac]

/-- Characterization `anisoScaledExp p θ j ≤ p j ↔ 0 ≤ θ` when `0 < p̄ < N`, `0 < p j`, and
`θ < N`. -/
theorem anisoScaledExp_le_self_iff {N : ℕ} {p : Fin N → ℝ} {θ : ℝ}
    (hpbar : 0 < anisoHarmonicMean p) (hpN : anisoHarmonicMean p < N) {j : Fin N}
    (hpj : 0 < p j) (hθN : θ < N) : anisoScaledExp p θ j ≤ p j ↔ 0 ≤ θ := by
  have hden : 0 < anisoHarmonicMean p * ((N : ℝ) - θ) :=
    mul_pos hpbar (sub_pos.mpr hθN)
  have hsub :
      p j - anisoScaledExp p θ j =
        p j * (((N : ℝ) - anisoHarmonicMean p) / (anisoHarmonicMean p * ((N : ℝ) - θ))) * θ := by
    rw [anisoScaledExp_def]
    field_simp [hpbar.ne', (sub_pos.mpr hθN).ne']
    ring
  have hfac :
      0 < p j * (((N : ℝ) - anisoHarmonicMean p) / (anisoHarmonicMean p * ((N : ℝ) - θ))) :=
    mul_pos hpj (div_pos (sub_pos.mpr hpN) hden)
  rw [← sub_nonneg (a := p j), hsub, mul_nonneg_iff_of_pos_left hfac]

/-- Antitonicity characterization `anisoScaledExp p θ₁ j < anisoScaledExp p θ₂ j ↔ θ₂ < θ₁`. -/
theorem anisoScaledExp_lt_anisoScaledExp_iff {N : ℕ} {p : Fin N → ℝ} {θ₁ θ₂ : ℝ}
    (hpbar : 0 < anisoHarmonicMean p) (hpN : anisoHarmonicMean p < N) {j : Fin N}
    (hpj : 0 < p j) (hθ₁ : θ₁ < N) (hθ₂ : θ₂ < N) :
    anisoScaledExp p θ₁ j < anisoScaledExp p θ₂ j ↔ θ₂ < θ₁ := by
  have hN0 : (0 : ℝ) < N := hpbar.trans hpN
  have hNθ₁ : 0 < (N : ℝ) - θ₁ := sub_pos.mpr hθ₁
  have hNθ₂ : 0 < (N : ℝ) - θ₂ := sub_pos.mpr hθ₂
  have hdiff :
      anisoScaledExp p θ₂ j - anisoScaledExp p θ₁ j =
        ((N : ℝ) * p j * ((N : ℝ) - anisoHarmonicMean p) /
          (anisoHarmonicMean p * ((N : ℝ) - θ₁) * ((N : ℝ) - θ₂))) * (θ₁ - θ₂) := by
    rw [anisoScaledExp_def, anisoScaledExp_def]
    field_simp [hpbar.ne', hNθ₁.ne', hNθ₂.ne']
    ring
  have hfac :
      0 < (N : ℝ) * p j * ((N : ℝ) - anisoHarmonicMean p) /
        (anisoHarmonicMean p * ((N : ℝ) - θ₁) * ((N : ℝ) - θ₂)) := by
    have hsubN : 0 < (N : ℝ) - anisoHarmonicMean p := sub_pos.mpr hpN
    positivity
  rw [← sub_pos (a := θ₁) (b := θ₂), ← sub_pos (b := anisoScaledExp p θ₁ j), hdiff,
    mul_pos_iff_of_pos_left hfac]

/-- Non-strict antitonicity characterization
`anisoScaledExp p θ₁ j ≤ anisoScaledExp p θ₂ j ↔ θ₂ ≤ θ₁`. -/
theorem anisoScaledExp_le_anisoScaledExp_iff {N : ℕ} {p : Fin N → ℝ} {θ₁ θ₂ : ℝ}
    (hpbar : 0 < anisoHarmonicMean p) (hpN : anisoHarmonicMean p < N) {j : Fin N}
    (hpj : 0 < p j) (hθ₁ : θ₁ < N) (hθ₂ : θ₂ < N) :
    anisoScaledExp p θ₁ j ≤ anisoScaledExp p θ₂ j ↔ θ₂ ≤ θ₁ := by
  have hN0 : (0 : ℝ) < N := hpbar.trans hpN
  have hNθ₁ : 0 < (N : ℝ) - θ₁ := sub_pos.mpr hθ₁
  have hNθ₂ : 0 < (N : ℝ) - θ₂ := sub_pos.mpr hθ₂
  have hdiff :
      anisoScaledExp p θ₂ j - anisoScaledExp p θ₁ j =
        ((N : ℝ) * p j * ((N : ℝ) - anisoHarmonicMean p) /
          (anisoHarmonicMean p * ((N : ℝ) - θ₁) * ((N : ℝ) - θ₂))) * (θ₁ - θ₂) := by
    rw [anisoScaledExp_def, anisoScaledExp_def]
    field_simp [hpbar.ne', hNθ₁.ne', hNθ₂.ne']
    ring
  have hfac :
      0 < (N : ℝ) * p j * ((N : ℝ) - anisoHarmonicMean p) /
        (anisoHarmonicMean p * ((N : ℝ) - θ₁) * ((N : ℝ) - θ₂)) := by
    have hsubN : 0 < (N : ℝ) - anisoHarmonicMean p := sub_pos.mpr hpN
    positivity
  rw [← sub_nonneg (a := θ₁) (b := θ₂), ← sub_nonneg (b := anisoScaledExp p θ₁ j), hdiff,
    mul_nonneg_iff_of_pos_left hfac]

/-- Characterization `1 < anisoScaledExp p θ j` in terms of `p j` when `0 < p̄`, `θ < p̄`, and
`θ < N`. -/
theorem one_lt_anisoScaledExp_iff {N : ℕ} {p : Fin N → ℝ} {θ : ℝ}
    (hpbar : 0 < anisoHarmonicMean p) (hθp : θ < anisoHarmonicMean p) (hθN : θ < N)
    (j : Fin N) :
    1 < anisoScaledExp p θ j ↔
      anisoHarmonicMean p * ((N : ℝ) - θ) / ((N : ℝ) * (anisoHarmonicMean p - θ)) < p j := by
  have hN0 : (0 : ℝ) < N := by
    have hNne : N ≠ 0 := fun h0 ↦ hpbar.ne' (by simp [anisoHarmonicMean_def, h0])
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNne)
  have hnum : 0 < (N : ℝ) * (anisoHarmonicMean p - θ) :=
    mul_pos hN0 (sub_pos.mpr hθp)
  have hden : 0 < anisoHarmonicMean p * ((N : ℝ) - θ) :=
    mul_pos hpbar (sub_pos.mpr hθN)
  rw [anisoScaledExp_def, div_mul_eq_mul_div, one_lt_div hden, div_lt_iff₀ hnum, mul_comm (p j)]

/-- Each scaled exponent satisfies `1 < anisoScaledExp p θ j` when `∀ i, 2 ≤ p i`, `p̄ < N`, and
`θ < 1`. -/
theorem one_lt_anisoScaledExp_of_two_le {N : ℕ} {p : Fin N → ℝ} {θ : ℝ} (hp : ∀ i, 2 ≤ p i)
    (hpN : anisoHarmonicMean p < N) (hθ1 : θ < 1) (j : Fin N) :
    1 < anisoScaledExp p θ j := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0
    simp at hpN
  have hpbar : 2 ≤ anisoHarmonicMean p :=
    anisoHarmonicMean_ge_of_forall_ge hNpos zero_lt_two hp
  have hden : 0 < anisoHarmonicMean p * ((N : ℝ) - θ) :=
    mul_pos (by linarith) (by linarith)
  have hsub_nn : 0 ≤ anisoHarmonicMean p - θ := by linarith
  have hmul := mul_le_mul_of_nonneg_left (hp j) (mul_nonneg (Nat.cast_nonneg N) hsub_nn)
  have hgap :
      0 < (2 * (N : ℝ) - anisoHarmonicMean p) * (1 - θ) +
        (N : ℝ) * (anisoHarmonicMean p - 2) + anisoHarmonicMean p := by
    have h1 : 0 < 2 * (N : ℝ) - anisoHarmonicMean p := by linarith
    have h2 : 0 < 1 - θ := sub_pos.mpr hθ1
    have h3 : 0 ≤ (N : ℝ) * (anisoHarmonicMean p - 2) :=
      mul_nonneg (Nat.cast_nonneg N) (by linarith)
    positivity
  rw [anisoScaledExp_def, div_mul_eq_mul_div, one_lt_div hden]
  linarith

/-- Strict inequality `p j - 1 < anisoScaledExp p θ j` for `0 ≤ θ ≤ 1`, `θ < N`, under the
subcritical upper bound `p j < p̄ * (N - 1) / (N - p̄)`. -/
theorem sub_one_lt_anisoScaledExp {N : ℕ} {p : Fin N → ℝ} {θ : ℝ}
    (hpbar : 0 < anisoHarmonicMean p) (hpN : anisoHarmonicMean p < N) (hθN : θ < N)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {j : Fin N}
    (hpj : p j < anisoHarmonicMean p * ((N : ℝ) - 1) / ((N : ℝ) - anisoHarmonicMean p)) :
    p j - 1 < anisoScaledExp p θ j := by
  have hden : 0 < anisoHarmonicMean p * ((N : ℝ) - θ) :=
    mul_pos hpbar (sub_pos.mpr hθN)
  have hdiff :
      p j - anisoScaledExp p θ j =
        θ * (p j * ((N : ℝ) - anisoHarmonicMean p)) / (anisoHarmonicMean p * ((N : ℝ) - θ)) := by
    rw [anisoScaledExp_def, div_mul_eq_mul_div, sub_div' hden.ne']
    ring
  rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', hdiff, div_lt_one hden]
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simpa using hden
  · have h1 := (lt_div_iff₀ (sub_pos.mpr hpN)).mp hpj
    have h2 := mul_lt_mul_of_pos_left h1 hθ_pos
    have hθN_mul : θ * (N : ℝ) ≤ (N : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg N) hθ1
    have h3 : θ * (anisoHarmonicMean p * ((N : ℝ) - 1)) ≤
        anisoHarmonicMean p * ((N : ℝ) - θ) := by
      have hmul := mul_le_mul_of_nonneg_left hθN_mul hpbar.le
      linarith
    exact h2.trans_le h3

/-- Di Castro spread bounds ensure `1 < anisoScaledExp p θ j ∧ p j - 1 < anisoScaledExp p θ j` for
all `θ ∈ [0, 1]` when `1 < p̄ < N`. -/
theorem one_lt_and_sub_one_lt_of_spread {N : ℕ} {p : Fin N → ℝ} {θ : ℝ}
    (hpbar : 1 < anisoHarmonicMean p) (hpN : anisoHarmonicMean p < N) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {j : Fin N}
    (hlo : anisoHarmonicMean p * ((N : ℝ) - 1) / ((N : ℝ) * (anisoHarmonicMean p - 1)) < p j)
    (hhi : p j < anisoHarmonicMean p * ((N : ℝ) - 1) / ((N : ℝ) - anisoHarmonicMean p)) :
    1 < anisoScaledExp p θ j ∧ p j - 1 < anisoScaledExp p θ j := by
  have hpbar_pos : 0 < anisoHarmonicMean p := zero_lt_one.trans hpbar
  have h1N : (1 : ℝ) < N := hpbar.trans hpN
  have hθN : θ < N := hθ1.trans_lt h1N
  have h1j : 1 < anisoScaledExp p 1 j :=
    (one_lt_anisoScaledExp_iff hpbar_pos hpbar h1N j).mpr hlo
  have hfrac_pos :
      0 < anisoHarmonicMean p * ((N : ℝ) - 1) / ((N : ℝ) * (anisoHarmonicMean p - 1)) :=
    div_pos (mul_pos hpbar_pos (sub_pos.mpr h1N))
      (mul_pos (zero_lt_one.trans h1N) (sub_pos.mpr hpbar))
  have hpj_pos : 0 < p j := hfrac_pos.trans hlo
  have hle : anisoScaledExp p 1 j ≤ anisoScaledExp p θ j :=
    (anisoScaledExp_le_anisoScaledExp_iff hpbar_pos hpN hpj_pos h1N hθN).mpr hθ1
  exact ⟨h1j.trans_le hle, sub_one_lt_anisoScaledExp hpbar_pos hpN hθN hθ0 hθ1 hhi⟩

/-- Any intermediate exponent `η ∈ [anisoScaledExp p θ₁ j, anisoScaledExp p θ₂ j)` with
`1 < anisoScaledExp p θ₁ j` and `0 ≤ θ₂ < N` satisfies `1 < η ∧ η < p j`. -/
theorem one_lt_and_lt_of_anisoScaledExp_le {N : ℕ} {p : Fin N → ℝ} {θ₁ θ₂ η : ℝ}
    (hpbar : 0 < anisoHarmonicMean p) (hpN : anisoHarmonicMean p < N) {j : Fin N}
    (hpj : 0 < p j) (hθ₂0 : 0 ≤ θ₂) (hθ₂N : θ₂ < N)
    (h1lo : 1 < anisoScaledExp p θ₁ j) (h1 : anisoScaledExp p θ₁ j ≤ η)
    (h2 : η < anisoScaledExp p θ₂ j) : 1 < η ∧ η < p j := by
  refine ⟨h1lo.trans_le h1, h2.trans_le ?_⟩
  exact (anisoScaledExp_le_self_iff hpbar hpN hpj hθ₂N).mpr hθ₂0

/-- Fixed-point exponent identity `θ * r_j / (p j - r_j) = anisoScaledConj p θ` where
`r_j = anisoScaledExp p θ j`. -/
theorem anisoScaledExp_fixedPoint_eq {N : ℕ} {p : Fin N → ℝ} {θ : ℝ}
    (hpbar : anisoHarmonicMean p ≠ 0) {j : Fin N} (hpj : p j ≠ 0) (hθ0 : θ ≠ 0)
    (hθN : θ ≠ N) :
    θ * anisoScaledExp p θ j / (p j - anisoScaledExp p θ j) = anisoScaledConj p θ := by
  have hNθ : (N : ℝ) - θ ≠ 0 := sub_ne_zero.mpr hθN.symm
  have hden : anisoHarmonicMean p * ((N : ℝ) - θ) ≠ 0 := mul_ne_zero hpbar hNθ
  have hsub :
      p j - anisoScaledExp p θ j =
        θ * ((N : ℝ) - anisoHarmonicMean p) * p j / (anisoHarmonicMean p * ((N : ℝ) - θ)) := by
    rw [anisoScaledExp_def, div_mul_eq_mul_div, sub_div' hden]
    ring
  have hnum :
      θ * anisoScaledExp p θ j =
        (θ * p j / (anisoHarmonicMean p * ((N : ℝ) - θ))) *
          ((N : ℝ) * (anisoHarmonicMean p - θ)) := by
    rw [anisoScaledExp_def]
    ring
  have hden2 :
      p j - anisoScaledExp p θ j =
        (θ * p j / (anisoHarmonicMean p * ((N : ℝ) - θ))) * ((N : ℝ) - anisoHarmonicMean p) := by
    rw [hsub]
    ring
  have hfac : θ * p j / (anisoHarmonicMean p * ((N : ℝ) - θ)) ≠ 0 :=
    div_ne_zero (mul_ne_zero hθ0 hpj) hden
  rw [hnum, hden2, mul_div_mul_left _ _ hfac, anisoScaledConj_def]

/-- Fixed-point exponent inequality
`(1 - lam) / (lam * p̄) < (N - lam * p̄) / (N * lam * p̄)` in the subcritical positive regime
`0 < p̄ < N` for any `lam ≠ 0`. -/
theorem anisoScaledExp_fixedPoint_lt {N : ℕ} {p : Fin N → ℝ} (hpbar : 0 < anisoHarmonicMean p)
    (hpN : anisoHarmonicMean p < N) {lam : ℝ} (hlam : lam ≠ 0) :
    (1 - lam) / (lam * anisoHarmonicMean p) <
      ((N : ℝ) - lam * anisoHarmonicMean p) / ((N : ℝ) * lam * anisoHarmonicMean p) := by
  have hNpos : (0 : ℝ) < N := hpbar.trans hpN
  have hsub : 0 < (N : ℝ) - anisoHarmonicMean p := sub_pos.mpr hpN
  have hdiff :
      ((N : ℝ) - lam * anisoHarmonicMean p) / ((N : ℝ) * lam * anisoHarmonicMean p) -
        (1 - lam) / (lam * anisoHarmonicMean p) =
      ((N : ℝ) - anisoHarmonicMean p) / ((N : ℝ) * anisoHarmonicMean p) := by
    field_simp [hNpos.ne', hlam, hpbar.ne']
    ring
  rw [← sub_pos, hdiff]
  positivity

example :
    ∃ (p : Fin 3 → ℝ) (θ₁ θ₂ η : ℝ) (j : Fin 3),
      1 < anisoHarmonicMean p ∧ anisoHarmonicMean p < 3 ∧
      0 ≤ θ₁ ∧ θ₁ ≤ 1 ∧ 0 ≤ θ₂ ∧ θ₂ < 3 ∧ 0 < p j ∧
      anisoHarmonicMean p * (3 - 1) / (3 * (anisoHarmonicMean p - 1)) < p j ∧
      p j < anisoHarmonicMean p * (3 - 1) / (3 - anisoHarmonicMean p) ∧
      1 < anisoScaledExp p θ₁ j ∧ anisoScaledExp p θ₁ j ≤ η ∧ η < anisoScaledExp p θ₂ j := by
  let p : Fin 3 → ℝ := fun j ↦ if j = 0 then 2 else if j = 1 then 2 else 3
  have hpbar : anisoHarmonicMean p = 9 / 4 := by
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [anisoHarmonicMean_def, huniv, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [p]
  have h1 : anisoScaledExp p (1 / 2) 0 = 28 / 15 := by
    rw [anisoScaledExp_def, hpbar]
    norm_num [p]
  have h2 : anisoScaledExp p (1 / 4) 0 = 64 / 33 := by
    rw [anisoScaledExp_def, hpbar]
    norm_num [p]
  refine ⟨p, 1 / 2, 1 / 4, 19 / 10, 0, ?_⟩
  rw [hpbar, h1, h2]
  norm_num [p]

end PaperLib.AnisotropicSobolev
