/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Anisotropic.Exponents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anisotropic Nonlinear PDE Testing and Flux Integrability Exponents

This module defines the anisotropic PDE testing exponent
`PaperLib.AnisotropicSobolev.anisoTestExp` and the directional flux integrability threshold
`PaperLib.AnisotropicSobolev.anisoFluxThreshold` for exponent tuples `p : Fin N → ℝ`, and proves
their specialization, threshold characterization, fixed-point, and isotropic reduction identities.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.AnisotropicSobolev.anisoTestExp`: PDE testing exponent
  `(N * p̄ * (1 - γ) + q * (N - γ * p̄)) / (N - γ * p̄)`.
* `PaperLib.AnisotropicSobolev.anisoFluxThreshold`: directional flux integrability threshold
  `s * p j / (q + (s + 1) * (p j - 1))`.

## Main results

* `PaperLib.AnisotropicSobolev.one_lt_anisoTestExp_iff`,
  `PaperLib.AnisotropicSobolev.one_lt_anisoTestExp`: characterization and subcritical sufficient
  conditions for `1 < anisoTestExp p q γ`.
* `PaperLib.AnisotropicSobolev.anisoTestExp_fixedPoint_eq`: fixed-point identity linking
  `anisoTestExp` to `anisoSobolevConj`.
* `PaperLib.AnisotropicSobolev.anisoFluxThreshold_lt_holderConj_iff`,
  `PaperLib.AnisotropicSobolev.anisoFluxThreshold_lt_holderConj`,
  `PaperLib.AnisotropicSobolev.one_lt_anisoFluxThreshold_iff`,
  `PaperLib.AnisotropicSobolev.anisoFluxThreshold_iso`: sub-Hölder comparisons, super-unit
  threshold characterization, and isotropic specialization `N / (N - 1)`.

## References

* M. Troisi, *Teoremi di inclusione per spazi di Sobolev non isotropi*, Ricerche Mat. **18**
  (1969), 3–24.
* A. Di Castro, *Existence and regularity results for anisotropic elliptic problems*, Adv.
  Nonlinear Stud. **9** (2009), 367–393.
* V. Maz'ya, *Sobolev Spaces*, 2nd ed., Grundlehren Math. Wiss. **342**, Springer, 2011.
* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., Grad. Stud. Math. **181**, AMS, 2017.
-/

public section

noncomputable section

namespace PaperLib.AnisotropicSobolev

/-- Anisotropic PDE testing exponent
`((N : ℝ) * p̄ * (1 - γ) + q * ((N : ℝ) - γ * p̄)) / ((N : ℝ) - γ * p̄)` where
`p̄ = anisoHarmonicMean p`. -/
@[expose] def anisoTestExp {N : ℕ} (p : Fin N → ℝ) (q γ : ℝ) : ℝ :=
  ((N : ℝ) * anisoHarmonicMean p * (1 - γ) + q * ((N : ℝ) - γ * anisoHarmonicMean p)) /
    ((N : ℝ) - γ * anisoHarmonicMean p)

/-- Definitional unfolding of `anisoTestExp`. -/
theorem anisoTestExp_def {N : ℕ} (p : Fin N → ℝ) (q γ : ℝ) :
    anisoTestExp p q γ =
      ((N : ℝ) * anisoHarmonicMean p * (1 - γ) + q * ((N : ℝ) - γ * anisoHarmonicMean p)) /
        ((N : ℝ) - γ * anisoHarmonicMean p) := rfl

/-- Specialization of `anisoTestExp` at `q = 0` and `γ = 0` in positive dimension. -/
@[simp]
theorem anisoTestExp_zero {n : ℕ} (p : Fin (n + 1) → ℝ) :
    anisoTestExp p 0 0 = anisoHarmonicMean p := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [anisoTestExp_def]
  field_simp [hn]
  ring

/-- Characterization `1 < anisoTestExp p q γ` when `0 < anisoHarmonicMean p`, `1 - N < q`, and
`γ * anisoHarmonicMean p < N`. -/
theorem one_lt_anisoTestExp_iff {N : ℕ} {p : Fin N → ℝ} {q γ : ℝ}
    (hpbar : 0 < anisoHarmonicMean p) (hq : 1 - (N : ℝ) < q)
    (hγN : γ * anisoHarmonicMean p < N) :
    1 < anisoTestExp p q γ ↔
      γ < (N : ℝ) * (anisoHarmonicMean p - 1 + q) /
        (anisoHarmonicMean p * ((N : ℝ) + q - 1)) := by
  have hden : 0 < (N : ℝ) - γ * anisoHarmonicMean p := sub_pos.mpr hγN
  have hNq : 0 < (N : ℝ) + q - 1 := by linarith
  have hA : 0 < anisoHarmonicMean p * ((N : ℝ) + q - 1) := mul_pos hpbar hNq
  have hid :
      (N : ℝ) * anisoHarmonicMean p * (1 - γ) + q * ((N : ℝ) - γ * anisoHarmonicMean p) -
          ((N : ℝ) - γ * anisoHarmonicMean p) =
        (N : ℝ) * (anisoHarmonicMean p - 1 + q) -
          γ * (anisoHarmonicMean p * ((N : ℝ) + q - 1)) := by
    ring
  rw [anisoTestExp_def, one_lt_div hden, ← sub_pos, hid, sub_pos, ← lt_div_iff₀ hA]

/-- Sufficient conditions ensuring `1 < anisoTestExp p q γ` in the subcritical regime
`0 < anisoHarmonicMean p < N`, assuming `1 - N < q`, `γ ≤ 1`, and
`γ < N * (anisoHarmonicMean p - 1 + q) / (anisoHarmonicMean p * (N + q - 1))`. -/
theorem one_lt_anisoTestExp {N : ℕ} {p : Fin N → ℝ} {q γ : ℝ}
    (hpbar : 0 < anisoHarmonicMean p) (hpN : anisoHarmonicMean p < N)
    (hq : 1 - (N : ℝ) < q) (hγ1 : γ ≤ 1)
    (hγsup : γ < (N : ℝ) * (anisoHarmonicMean p - 1 + q) /
      (anisoHarmonicMean p * ((N : ℝ) + q - 1))) :
    1 < anisoTestExp p q γ := by
  have hγN : γ * anisoHarmonicMean p < N :=
    (mul_le_of_le_one_left hpbar.le hγ1).trans_lt hpN
  exact (one_lt_anisoTestExp_iff hpbar hq hγN).mpr hγsup

/-- Fixed-point identity `(γ * p j) * (anisoTestExp p q γ - q) / (p j - γ * p j)` equals
`anisoSobolevConj (fun i ↦ γ * p i)` when `p j ≠ 0`, `γ ≠ 1`, and `γ * anisoHarmonicMean p ≠ N`.
-/
theorem anisoTestExp_fixedPoint_eq {N : ℕ} {p : Fin N → ℝ} {q γ : ℝ} {j : Fin N}
    (hpj : p j ≠ 0) (hγ1 : γ ≠ 1) (hγN : γ * anisoHarmonicMean p ≠ N) :
    (γ * p j) * (anisoTestExp p q γ - q) / (p j - γ * p j) =
      anisoSobolevConj (fun i ↦ γ * p i) := by
  by_cases hγ0 : γ = 0
  · subst hγ0
    have hzero : (fun i : Fin N ↦ (0 : ℝ) * p i) = 0 := by
      ext i
      exact zero_mul (p i)
    rw [hzero, anisoSobolevConj_zero]
    simp
  · have hNγ : (N : ℝ) - γ * anisoHarmonicMean p ≠ 0 := sub_ne_zero.mpr hγN.symm
    have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.symm
    have hpγ : p j - γ * p j ≠ 0 := by
      have hfac : p j - γ * p j = p j * (1 - γ) := by ring
      rw [hfac]
      exact mul_ne_zero hpj h1γ
    rw [anisoSobolevConj_smul hγ0, anisoTestExp_def]
    field_simp [hNγ, hpγ]
    ring

/-- Anisotropic directional flux integrability threshold `s * p j / (q + (s + 1) * (p j - 1))`.
-/
@[expose] def anisoFluxThreshold {N : ℕ} (p : Fin N → ℝ) (s q : ℝ) (j : Fin N) : ℝ :=
  s * p j / (q + (s + 1) * (p j - 1))

/-- Definitional unfolding of `anisoFluxThreshold`. -/
theorem anisoFluxThreshold_def {N : ℕ} (p : Fin N → ℝ) (s q : ℝ) (j : Fin N) :
    anisoFluxThreshold p s q j = s * p j / (q + (s + 1) * (p j - 1)) := rfl

/-- Vanishing of `anisoFluxThreshold` at `s = 0`. -/
@[simp]
theorem anisoFluxThreshold_zero_left {N : ℕ} (p : Fin N → ℝ) (q : ℝ) (j : Fin N) :
    anisoFluxThreshold p 0 q j = 0 := by
  rw [anisoFluxThreshold_def]
  simp

/-- Characterization `anisoFluxThreshold p s q j < p j / (p j - 1) ↔ 0 < q + p j - 1` when
`1 < p j` and `0 < q + (s + 1) * (p j - 1)`. -/
theorem anisoFluxThreshold_lt_holderConj_iff {N : ℕ} {p : Fin N → ℝ} {s q : ℝ} (j : Fin N)
    (hpj : 1 < p j) (hden : 0 < q + (s + 1) * (p j - 1)) :
    anisoFluxThreshold p s q j < p j / (p j - 1) ↔ 0 < q + p j - 1 := by
  have hpj_pos : 0 < p j := by linarith
  have hpj1_pos : 0 < p j - 1 := sub_pos.mpr hpj
  have hid :
      p j * (q + (s + 1) * (p j - 1)) - s * p j * (p j - 1) = p j * (q + p j - 1) := by
    ring
  rw [anisoFluxThreshold_def, div_lt_div_iff₀ hden hpj1_pos, ← sub_pos, hid,
    mul_pos_iff_of_pos_left hpj_pos]

/-- Sub-Hölder bound `anisoFluxThreshold p s q j < p j / (p j - 1)` under `1 < p j`, `0 ≤ s`,
and `0 < q + p j - 1`. -/
theorem anisoFluxThreshold_lt_holderConj {N : ℕ} {p : Fin N → ℝ} {s q : ℝ} (j : Fin N)
    (hpj : 1 < p j) (hs : 0 ≤ s) (hq : 0 < q + p j - 1) :
    anisoFluxThreshold p s q j < p j / (p j - 1) := by
  have hpj1_pos : 0 < p j - 1 := sub_pos.mpr hpj
  have hden : 0 < q + (s + 1) * (p j - 1) := by
    have hsplit : q + (s + 1) * (p j - 1) = (q + p j - 1) + s * (p j - 1) := by ring
    have hs_prod : 0 ≤ s * (p j - 1) := mul_nonneg hs hpj1_pos.le
    linarith
  exact (anisoFluxThreshold_lt_holderConj_iff j hpj hden).mpr hq

/-- Characterization `1 < anisoFluxThreshold p s q j ↔ q + p j - 1 < s` when
`0 < q + (s + 1) * (p j - 1)`. -/
theorem one_lt_anisoFluxThreshold_iff {N : ℕ} {p : Fin N → ℝ} {s q : ℝ} (j : Fin N)
    (hden : 0 < q + (s + 1) * (p j - 1)) :
    1 < anisoFluxThreshold p s q j ↔ q + p j - 1 < s := by
  have hid : s * p j - (q + (s + 1) * (p j - 1)) = s - (q + p j - 1) := by ring
  rw [anisoFluxThreshold_def, one_lt_div hden, ← sub_pos, hid, sub_pos]

/-- Isotropic specialization of `anisoFluxThreshold` at the critical parameter
`s = N * (p₀ - 1 + q) / (N - p₀)` gives `N / (N - 1)` when `p₀ ≠ 0`, `p₀ ≠ N`, and
`q + p₀ - 1 ≠ 0`. -/
theorem anisoFluxThreshold_iso {N : ℕ} {p₀ q : ℝ} (hp₀ : p₀ ≠ 0) (hpN : p₀ ≠ N)
    (hq : q + p₀ - 1 ≠ 0) (j : Fin N) :
    anisoFluxThreshold (fun _ : Fin N ↦ p₀) ((N : ℝ) * (p₀ - 1 + q) / ((N : ℝ) - p₀)) q j =
      (N : ℝ) / ((N : ℝ) - 1) := by
  have hNp₀ : (N : ℝ) - p₀ ≠ 0 := sub_ne_zero.mpr hpN.symm
  have hk : p₀ * (q + p₀ - 1) / ((N : ℝ) - p₀) ≠ 0 :=
    div_ne_zero (mul_ne_zero hp₀ hq) hNp₀
  have hnum :
      (N : ℝ) * (p₀ - 1 + q) / ((N : ℝ) - p₀) * p₀ =
        (p₀ * (q + p₀ - 1) / ((N : ℝ) - p₀)) * (N : ℝ) := by
    ring
  have hden :
      q + ((N : ℝ) * (p₀ - 1 + q) / ((N : ℝ) - p₀) + 1) * (p₀ - 1) =
        (p₀ * (q + p₀ - 1) / ((N : ℝ) - p₀)) * ((N : ℝ) - 1) := by
    field_simp [hNp₀]
    ring
  rw [anisoFluxThreshold_def, hnum, hden, mul_div_mul_left _ _ hk]

example :
    ∃ (p : Fin 3 → ℝ) (q γ s : ℝ) (j : Fin 3),
      0 < anisoHarmonicMean p ∧ anisoHarmonicMean p < 3 ∧
      1 - (3 : ℝ) < q ∧ γ ≤ 1 ∧ γ ≠ 1 ∧
      γ < (3 : ℝ) * (anisoHarmonicMean p - 1 + q) /
        (anisoHarmonicMean p * ((3 : ℝ) + q - 1)) ∧
      1 < anisoTestExp p q γ ∧
      1 < p j ∧ 0 ≤ s ∧ 0 < q + p j - 1 ∧ q + p j - 1 < s ∧
      1 < anisoFluxThreshold p s q j ∧ anisoFluxThreshold p s q j < p j / (p j - 1) := by
  let p : Fin 3 → ℝ := fun j ↦ if j = 0 then 2 else if j = 1 then 2 else 3
  have hpbar : anisoHarmonicMean p = 9 / 4 := by
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [anisoHarmonicMean_def, huniv, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [p]
  have hpbar_pos : 0 < anisoHarmonicMean p := by linarith
  have hpbar_lt : anisoHarmonicMean p < 3 := by linarith
  have hq : 1 - (3 : ℝ) < 1 / 2 := by norm_num
  have hγ1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hγsup :
      (1 / 2 : ℝ) < (3 : ℝ) * (anisoHarmonicMean p - 1 + 1 / 2) /
        (anisoHarmonicMean p * ((3 : ℝ) + 1 / 2 - 1)) := by
    rw [hpbar]
    norm_num
  have htest : 1 < anisoTestExp p (1 / 2) (1 / 2) :=
    one_lt_anisoTestExp hpbar_pos hpbar_lt hq hγ1 hγsup
  have hp0 : (1 : ℝ) < p 0 := by norm_num [p]
  have hs0 : (0 : ℝ) ≤ 2 := by norm_num
  have hq0 : 0 < (1 / 2 : ℝ) + p 0 - 1 := by norm_num [p]
  have hqs : (1 / 2 : ℝ) + p 0 - 1 < 2 := by norm_num [p]
  have hden : 0 < (1 / 2 : ℝ) + (2 + 1) * (p 0 - 1) := by norm_num [p]
  have hflux1 : 1 < anisoFluxThreshold p 2 (1 / 2) 0 :=
    (one_lt_anisoFluxThreshold_iff (p := p) (s := 2) (q := 1 / 2) 0 hden).mpr hqs
  have hflux2 : anisoFluxThreshold p 2 (1 / 2) 0 < p 0 / (p 0 - 1) :=
    anisoFluxThreshold_lt_holderConj (p := p) (s := 2) (q := 1 / 2) 0 hp0 hs0 hq0
  refine ⟨p, 1 / 2, 1 / 2, 2, 0, hpbar_pos, hpbar_lt, hq, hγ1, by norm_num, hγsup, htest,
    hp0, hs0, hq0, hqs, hflux1, hflux2⟩

end PaperLib.AnisotropicSobolev
