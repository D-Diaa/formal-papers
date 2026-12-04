/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.EuclideanTorusProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Anisotropic Multipliers and Sobolev Spaces on Mixed Euclidean-Torus Products

This module constructs the Japanese bracket `⟨ξ⟩ = √(1 + ‖ξ‖²)`, the anisotropic Fourier
multiplier `μ_{i₀}(ξ) = |ξ_{i₀}| / ‖ξ‖ + ‖ξ‖` (`μ_{i₀}(0) = 1`) along a distinguished coordinate
`i₀ : Fin d`, the low-high cutoff multiplier `ω_{i₀, r, s}(ξ)`, general Fourier-multiplier
submodules `MultiplierSubmodule γ w` of `SpectralClass γ`, standard Sobolev spaces
`HSubmodule γ s` / `RealHSpace γ s`, anisotropic spaces
`XSubmodule γ i₀ s` / `RealXSpace γ i₀ s` / `RealXSpaceZero γ i₀ s`, the global homogeneous
`Ḣ⁻¹(Γ)` seminorm `dotHMinusOneSeminorm`, and vector-valued ambient, restriction, and
boundary-vanishing Sobolev spaces `VectorHSpace`, `DomainHSpace`, and `DomainHZeroSpace` on
mixed Euclidean-torus products `Γ = PrimalDomain γ`.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `PaperLib.EuclideanTorusProduct.japaneseBracket`,
  `PaperLib.EuclideanTorusProduct.anisotropicMu`,
  `PaperLib.EuclideanTorusProduct.anisotropicOmega`,
  `PaperLib.EuclideanTorusProduct.sobolevWeight`,
  `PaperLib.EuclideanTorusProduct.anisotropicWeight`: frequency multipliers and weights on
  `EuclideanSpace ℝ (Fin d)`.
- `PaperLib.EuclideanTorusProduct.SpectralClass`,
  `PaperLib.EuclideanTorusProduct.MultiplierSubmodule`,
  `PaperLib.EuclideanTorusProduct.HSubmodule`, `PaperLib.EuclideanTorusProduct.XSubmodule`:
  spectral `L¹_loc ∩ L²_w` submodules on `DualDomain γ`, with inclusion and monotonicity theorems
  `hSubmodule_le_xSubmodule` and `xSubmodule_antitone`.
- `PaperLib.EuclideanTorusProduct.IsRealSymmetric`,
  `PaperLib.EuclideanTorusProduct.RealHSpace`, `PaperLib.EuclideanTorusProduct.RealXSpace`,
  `PaperLib.EuclideanTorusProduct.RealXSpaceZero`: real-valued Sobolev and anisotropic spaces
  (including the mean-zero toroidal subspace `X̊^s`).
- `PaperLib.EuclideanTorusProduct.dotHMinusOneSeminorm`,
  `PaperLib.EuclideanTorusProduct.MemDotHMinusOne`: global homogeneous `Ḣ⁻¹(Γ)` seminorm
  (`|ξ|⁻¹`-weighted `L²` norm on `Γ̂ \ {0}`, equal to `⊤` at nonzero zero-mode on pure tori).
- `PaperLib.EuclideanTorusProduct.VectorHSpace`,
  `PaperLib.EuclideanTorusProduct.DomainHSpace`,
  `PaperLib.EuclideanTorusProduct.DomainHZeroSpace`: vector-valued Sobolev spaces on `Γ`,
  restriction spaces on subsets `U ⊆ Γ` (identifying extensions agreeing on `U`), and subspaces
  admitting a continuous ambient `H^s` extension vanishing on `S₀ ⊆ Γ`.

## References

- A. de Bouard and J.-C. Saut, *Solitary waves of generalized Kadomtsev–Petviashvili equations*,
  Ann. Inst. H. Poincaré C Anal. Non Linéaire **14** (1997), no. 2, 211–236.
- F. Béthuel, P. Gravejat, and J.-C. Saut, *Travelling Waves for the Gross-Pitaevskii
  Equation II*, Comm. Math. Phys. **285** (2008), no. 2, 567–651.
- P. Gérard, *The Gross-Pitaevskii equation in the energy space*, Contemp. Math. **473** (2008),
  129–148.
- H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011.
- F. Linares and G. Ponce, *Introduction to Nonlinear Dispersive Equations*, Springer, 2014.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set
open _root_.EuclideanTorusProduct
open scoped ENNReal NNReal Real Topology

namespace PaperLib.EuclideanTorusProduct

/-! ### Part 1: Japanese Bracket, Anisotropic Multiplier `μ`, and Cutoff Weight `ω_s` -/

/-- Japanese bracket `⟨ξ⟩ = √(1 + ‖ξ‖²)` on `EuclideanSpace ℝ (Fin d)`. -/
def japaneseBracket {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (1 + ‖ξ‖ ^ 2)

theorem japaneseBracket_def {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    japaneseBracket ξ = Real.sqrt (1 + ‖ξ‖ ^ 2) := by rfl

@[simp]
theorem japaneseBracket_zero {d : ℕ} :
    japaneseBracket (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [japaneseBracket_def]

@[simp]
theorem japaneseBracket_neg {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    japaneseBracket (-ξ) = japaneseBracket ξ := by
  simp [japaneseBracket_def]

theorem one_le_japaneseBracket {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    1 ≤ japaneseBracket ξ := by
  rw [japaneseBracket_def, Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg ‖ξ‖]

theorem japaneseBracket_pos {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    0 < japaneseBracket ξ :=
  lt_of_lt_of_le one_pos (one_le_japaneseBracket ξ)

theorem norm_le_japaneseBracket {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖ξ‖ ≤ japaneseBracket ξ := by
  rw [japaneseBracket_def, Real.le_sqrt (norm_nonneg ξ) (by positivity)]
  linarith

theorem japaneseBracket_le_one_add_norm {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    japaneseBracket ξ ≤ 1 + ‖ξ‖ := by
  rw [japaneseBracket_def, Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [norm_nonneg ξ]⟩

theorem one_add_norm_le_sqrt_two_mul_japaneseBracket {d : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d)) :
    1 + ‖ξ‖ ≤ Real.sqrt 2 * japaneseBracket ξ := by
  have h1 : 0 ≤ 1 + ‖ξ‖ := by positivity
  rw [japaneseBracket_def, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.le_sqrt h1 (by positivity)]
  nlinarith [sq_nonneg (1 - ‖ξ‖)]

/-- Anisotropic directional Fourier multiplier `μ_{i₀}(ξ)` along a distinguished coordinate
`i₀ : Fin d`: equal to `1` at `ξ = 0`, and `|ξ_{i₀}| / ‖ξ‖ + ‖ξ‖` for `ξ ≠ 0`. -/
def anisotropicMu {d : ℕ} (i₀ : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ξ = 0 then 1 else |ξ.ofLp i₀| / ‖ξ‖ + ‖ξ‖

theorem anisotropicMu_def {d : ℕ} (i₀ : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicMu i₀ ξ =
      if ξ = 0 then 1 else |ξ.ofLp i₀| / ‖ξ‖ + ‖ξ‖ := by rfl

@[simp]
theorem anisotropicMu_zero {d : ℕ} (i₀ : Fin d) :
    anisotropicMu i₀ (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [anisotropicMu_def]

@[simp]
theorem anisotropicMu_neg {d : ℕ} (i₀ : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicMu i₀ (-ξ) = anisotropicMu i₀ ξ := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · have hneg : -ξ ≠ 0 := neg_ne_zero.mpr hξ
    simp [anisotropicMu_def, hξ, hneg]

theorem norm_le_anisotropicMu {d : ℕ} (i₀ : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖ξ‖ ≤ anisotropicMu i₀ ξ := by
  rw [anisotropicMu_def]
  split_ifs with hξ
  · simp [hξ]
  · have hpos : 0 ≤ |ξ.ofLp i₀| / ‖ξ‖ := div_nonneg (abs_nonneg _) (norm_nonneg _)
    linarith

theorem anisotropicMu_pos {d : ℕ} (i₀ : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 < anisotropicMu i₀ ξ := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · exact lt_of_lt_of_le (norm_pos_iff.mpr hξ) (norm_le_anisotropicMu i₀ ξ)

theorem coord_div_norm_le_anisotropicMu {d : ℕ} (i₀ : Fin d)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    |ξ.ofLp i₀| / ‖ξ‖ ≤ anisotropicMu i₀ ξ := by
  rw [anisotropicMu_def]
  simp only [hξ, ↓reduceIte]
  linarith [norm_nonneg ξ]

theorem anisotropicMu_le_one_add_norm {d : ℕ} (i₀ : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicMu i₀ ξ ≤ 1 + ‖ξ‖ := by
  rw [anisotropicMu_def]
  split_ifs with hξ
  · simp [hξ]
  · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hcoord : |ξ.ofLp i₀| ≤ ‖ξ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i₀
    have hdiv : |ξ.ofLp i₀| / ‖ξ‖ ≤ 1 := (div_le_one hnorm_pos).mpr hcoord
    linarith

theorem anisotropicMu_le_sqrt_two_mul_japaneseBracket {d : ℕ} (i₀ : Fin d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicMu i₀ ξ ≤ Real.sqrt 2 * japaneseBracket ξ :=
  (anisotropicMu_le_one_add_norm i₀ ξ).trans (one_add_norm_le_sqrt_two_mul_japaneseBracket ξ)

/-- When `ξ` is supported solely in the distinguished coordinate `i₀`,
`anisotropicMu i₀ ξ = 1 + ‖ξ‖`. -/
theorem anisotropicMu_eq_one_add_norm_of_support_coord {d : ℕ} (i₀ : Fin d)
    {ξ : EuclideanSpace ℝ (Fin d)} (hsupp : ∀ i : Fin d, i ≠ i₀ → ξ.ofLp i = 0) :
    anisotropicMu i₀ ξ = 1 + ‖ξ‖ := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · have hsq : ‖ξ‖ ^ 2 = |ξ.ofLp i₀| ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i₀]
      · simp [Real.norm_eq_abs]
      · intro i _ hi
        simp [hsupp i hi]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hnorm_eq : ‖ξ‖ = |ξ.ofLp i₀| := by
      nlinarith [norm_nonneg ξ, abs_nonneg (ξ.ofLp i₀)]
    have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    rw [anisotropicMu_def]
    simp only [hξ, ↓reduceIte, ← hnorm_eq, div_self hpos.ne']

/-- When `ξ` is supported solely in the distinguished coordinate `i₀`,
`japaneseBracket ξ ≤ anisotropicMu i₀ ξ`. -/
theorem japaneseBracket_le_anisotropicMu_of_support_coord {d : ℕ} (i₀ : Fin d)
    {ξ : EuclideanSpace ℝ (Fin d)} (hsupp : ∀ i : Fin d, i ≠ i₀ → ξ.ofLp i = 0) :
    japaneseBracket ξ ≤ anisotropicMu i₀ ξ := by
  rw [anisotropicMu_eq_one_add_norm_of_support_coord i₀ hsupp]
  exact japaneseBracket_le_one_add_norm ξ

/-- When `ξ ≠ 0` and `ξ_{i₀} = 0`, `anisotropicMu i₀ ξ = ‖ξ‖`. -/
theorem anisotropicMu_eq_norm_of_coord_eq_zero {d : ℕ} (i₀ : Fin d)
    {ξ : EuclideanSpace ℝ (Fin d)} (hcoord : ξ.ofLp i₀ = 0) (hξ : ξ ≠ 0) :
    anisotropicMu i₀ ξ = ‖ξ‖ := by
  rw [anisotropicMu_def]
  simp [hξ, hcoord]

/-- Coordinate-reordering covariance of `anisotropicMu`: pulling back `ξ` by `g : Perm (Fin d)`
shifts the distinguished coordinate from `i₀` to `g i₀`. -/
theorem anisotropicMu_reorder {d : ℕ} (g : Equiv.Perm (Fin d)) (i₀ : Fin d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicMu i₀ (WithLp.toLp 2 (ξ.ofLp ∘ g)) = anisotropicMu (g i₀) ξ := by
  have hnorm : ‖(WithLp.toLp 2 (ξ.ofLp ∘ g) : EuclideanSpace ℝ (Fin d))‖ = ‖ξ‖ := by
    rw [PiLp.norm_eq_of_nat 2 (by norm_num), PiLp.norm_eq_of_nat 2 (by norm_num)]
    congr 1
    exact Equiv.sum_comp g fun i ↦ ‖ξ.ofLp i‖ ^ 2
  have hzero : (WithLp.toLp 2 (ξ.ofLp ∘ g) : EuclideanSpace ℝ (Fin d)) = 0 ↔ ξ = 0 := by
    rw [← norm_eq_zero, hnorm, norm_eq_zero]
  by_cases hξ : ξ = 0
  · rw [hzero.mpr hξ, hξ, anisotropicMu_zero, anisotropicMu_zero]
  · have hξg : (WithLp.toLp 2 (ξ.ofLp ∘ g) : EuclideanSpace ℝ (Fin d)) ≠ 0 :=
      mt hzero.mp hξ
    rw [anisotropicMu_def, anisotropicMu_def]
    simp only [hξg, ↓reduceIte, hξ, hnorm, Function.comp_apply]

/-- Low-high cutoff Fourier weight `ω_{i₀, r, s}(ξ)` (`1` at `0`, `ξ_{i₀}² / ‖ξ‖² + ‖ξ‖²` on
`0 < ‖ξ‖ < r`, and `⟨ξ⟩^{2s}` on `‖ξ‖ ≥ r`). -/
def anisotropicOmega {d : ℕ} (i₀ : Fin d) (r s : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ξ = 0 then 1
  else if ‖ξ‖ < r then (ξ.ofLp i₀) ^ 2 / ‖ξ‖ ^ 2 + ‖ξ‖ ^ 2
  else (japaneseBracket ξ) ^ (2 * s)

theorem anisotropicOmega_def {d : ℕ} (i₀ : Fin d) (r s : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicOmega i₀ r s ξ =
      if ξ = 0 then 1
      else if ‖ξ‖ < r then (ξ.ofLp i₀) ^ 2 / ‖ξ‖ ^ 2 + ‖ξ‖ ^ 2
      else (japaneseBracket ξ) ^ (2 * s) := by rfl

@[simp]
theorem anisotropicOmega_zero {d : ℕ} (i₀ : Fin d) (r s : ℝ) :
    anisotropicOmega i₀ r s (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [anisotropicOmega_def]

theorem anisotropicOmega_pos {d : ℕ} (i₀ : Fin d) (r s : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    0 < anisotropicOmega i₀ r s ξ := by
  rw [anisotropicOmega_def]
  split_ifs with hξ hlt
  · exact one_pos
  · have hpos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
    have hnn : 0 ≤ (ξ.ofLp i₀) ^ 2 / ‖ξ‖ ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  · exact Real.rpow_pos_of_pos (japaneseBracket_pos ξ) (2 * s)

/-- Standard Sobolev Fourier weight `⟨ξ⟩^s`. -/
@[expose]
def sobolevWeight {d : ℕ} (s : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (japaneseBracket ξ) ^ s

/-- Anisotropic Sobolev Fourier weight `μ_{i₀}(ξ) ⟨ξ⟩^{s - 1}`. -/
@[expose]
def anisotropicWeight {d : ℕ} (i₀ : Fin d) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  anisotropicMu i₀ ξ * (japaneseBracket ξ) ^ (s - 1)

theorem sobolevWeight_pos {d : ℕ} (s : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 < sobolevWeight s ξ :=
  Real.rpow_pos_of_pos (japaneseBracket_pos ξ) s

theorem anisotropicWeight_pos {d : ℕ} (i₀ : Fin d) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 < anisotropicWeight i₀ s ξ :=
  mul_pos (anisotropicMu_pos i₀ ξ) (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) (s - 1))

/-- Upper bound `μ_{i₀}(ξ) ⟨ξ⟩^{s - 1} ≤ √2 ⟨ξ⟩^s` yielding `H^s(Γ) ↪ X^s(Γ)`. -/
theorem anisotropicWeight_le_sqrt_two_mul_sobolevWeight {d : ℕ} (i₀ : Fin d) (s : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicWeight i₀ s ξ ≤ Real.sqrt 2 * sobolevWeight s ξ := by
  dsimp [anisotropicWeight, sobolevWeight]
  have hpos : 0 < japaneseBracket ξ := japaneseBracket_pos ξ
  calc
    anisotropicMu i₀ ξ * (japaneseBracket ξ) ^ (s - 1)
      ≤ (Real.sqrt 2 * japaneseBracket ξ) * (japaneseBracket ξ) ^ (s - 1) :=
        mul_le_mul_of_nonneg_right
          (anisotropicMu_le_sqrt_two_mul_japaneseBracket i₀ ξ)
          (Real.rpow_nonneg hpos.le _)
    _ = Real.sqrt 2 * ((japaneseBracket ξ) ^ (1 : ℝ) * (japaneseBracket ξ) ^ (s - 1)) := by
        rw [Real.rpow_one]; ring
    _ = Real.sqrt 2 * (japaneseBracket ξ) ^ s := by
        rw [← Real.rpow_add hpos, add_sub_cancel]

/-- Monotonicity `anisotropicWeight i₀ s ξ ≤ anisotropicWeight i₀ t ξ` for `s ≤ t`. -/
theorem anisotropicWeight_mono {d : ℕ} (i₀ : Fin d) {s t : ℝ} (hst : s ≤ t)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicWeight i₀ s ξ ≤ anisotropicWeight i₀ t ξ := by
  dsimp [anisotropicWeight]
  refine mul_le_mul_of_nonneg_left ?_ (anisotropicMu_pos i₀ ξ).le
  exact Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) (sub_le_sub_right hst 1)

/-- Gradient multiplier bound `‖ξ‖ ⟨ξ⟩^{s - 1} ≤ anisotropicWeight i₀ s ξ`. -/
theorem norm_mul_sobolevWeight_sub_one_le_anisotropicWeight {d : ℕ} (i₀ : Fin d) (s : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖ξ‖ * sobolevWeight (s - 1) ξ ≤ anisotropicWeight i₀ s ξ :=
  mul_le_mul_of_nonneg_right (norm_le_anisotropicMu i₀ ξ) (sobolevWeight_pos (s - 1) ξ).le

/-- Directional `Ḣ⁻¹` multiplier bound `|ξ_{i₀}| / ‖ξ‖ ≤ anisotropicWeight i₀ s ξ` for
`1 ≤ s` and `ξ ≠ 0`. -/
theorem coord_div_norm_le_anisotropicWeight {d : ℕ} (i₀ : Fin d) {s : ℝ} (hs : 1 ≤ s)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    |ξ.ofLp i₀| / ‖ξ‖ ≤ anisotropicWeight i₀ s ξ := by
  have h1 : (1 : ℝ) ≤ (japaneseBracket ξ) ^ (s - 1) :=
    Real.one_le_rpow (one_le_japaneseBracket ξ) (sub_nonneg.mpr hs)
  calc
    |ξ.ofLp i₀| / ‖ξ‖ = (|ξ.ofLp i₀| / ‖ξ‖) * 1 := (mul_one _).symm
    _ ≤ anisotropicMu i₀ ξ * (japaneseBracket ξ) ^ (s - 1) :=
        mul_le_mul (coord_div_norm_le_anisotropicMu i₀ hξ) h1 zero_le_one
          (anisotropicMu_pos i₀ ξ).le

/-! ### Part 2: Multiplier Submodules, `H^s`, `X^s`, `Ḣ⁻¹`, and Domain Sobolev Spaces -/

/-- Ambient spectral equivalence-class space `DualDomain γ →ₘ[dualMeasure γ] ℂ`. -/
abbrev SpectralClass {d : ℕ} (γ : Fin d → FactorSpec) : Type :=
  DualDomain γ →ₘ[dualMeasure γ] ℂ

private theorem spectralClass_zero_ae {d : ℕ} (γ : Fin d → FactorSpec) :
    ((0 : SpectralClass γ) : DualDomain γ → ℂ) =ᵐ[dualMeasure γ] (0 : DualDomain γ → ℂ) :=
  AEEqFun.coeFn_zero

/-- Submodule of `SpectralClass γ` defined by a Fourier weight `w : EuclideanSpace ℝ (Fin d) → ℝ`,
requiring `L²` integrability of `w(ξ) F(ξ)` on `Γ̂` and `L¹` integrability of `F` on every bounded
frequency ball `{ξ | dualNorm γ ξ < R}`. -/
def MultiplierSubmodule {d : ℕ} (γ : Fin d → FactorSpec)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : Submodule ℂ (SpectralClass γ) where
  carrier :=
    { F : SpectralClass γ |
      MemLp (fun ξ ↦ (w (dualFreq γ ξ) : ℂ) * F ξ) 2 (dualMeasure γ) ∧
        ∀ R : ℝ, 0 < R →
          IntegrableOn (fun ξ ↦ (F : DualDomain γ → ℂ) ξ)
            {ξ | dualNorm γ ξ < R} (dualMeasure γ) }
  zero_mem' := by
    refine ⟨?_, fun R _ ↦ ?_⟩
    · have h0 : (fun ξ : DualDomain γ ↦
          (w (dualFreq γ ξ) : ℂ) * (0 : SpectralClass γ) ξ) =ᵐ[dualMeasure γ]
          (0 : DualDomain γ → ℂ) := by
        filter_upwards [spectralClass_zero_ae γ] with ξ hξ
        rw [hξ, Pi.zero_apply, mul_zero]
      exact MemLp.zero.ae_eq h0.symm
    · exact (integrable_zero _ _ _).mono_measure Measure.restrict_le_self |>.congr
        (ae_restrict_of_ae (spectralClass_zero_ae γ).symm)
  add_mem' {F G} hF hG := by
    refine ⟨?_, fun R hR ↦ ?_⟩
    · have hadd : (fun ξ ↦ (w (dualFreq γ ξ) : ℂ) * (F + G) ξ) =ᵐ[dualMeasure γ]
          fun ξ ↦ (w (dualFreq γ ξ) : ℂ) * F ξ + (w (dualFreq γ ξ) : ℂ) * G ξ := by
        filter_upwards [AEEqFun.coeFn_add F G] with ξ hξ
        simp [hξ, mul_add]
      exact (hF.1.add hG.1).ae_eq hadd.symm
    · have hadd :
          (fun ξ ↦ (F + G : SpectralClass γ) ξ) =ᵐ[(dualMeasure γ).restrict
            {ξ | dualNorm γ ξ < R}] fun ξ ↦ F ξ + G ξ :=
        ae_restrict_of_ae (AEEqFun.coeFn_add F G)
      exact (hF.2 R hR |>.add (hG.2 R hR)).congr hadd.symm
  smul_mem' c {F} hF := by
    refine ⟨?_, fun R hR ↦ ?_⟩
    · have hsmul : (fun ξ ↦ (w (dualFreq γ ξ) : ℂ) * (c • F) ξ) =ᵐ[dualMeasure γ]
          fun ξ ↦ c • ((w (dualFreq γ ξ) : ℂ) * F ξ) := by
        filter_upwards [AEEqFun.coeFn_smul c F] with ξ hξ
        simp [hξ, smul_eq_mul, mul_left_comm]
      exact (hF.1.const_smul c).ae_eq hsmul.symm
    · have hsmul :
          (fun ξ ↦ (c • F : SpectralClass γ) ξ) =ᵐ[(dualMeasure γ).restrict
            {ξ | dualNorm γ ξ < R}] fun ξ ↦ c • F ξ :=
        ae_restrict_of_ae (AEEqFun.coeFn_smul c F)
      exact ((hF.2 R hR).smul c).congr hsmul.symm

/-- Weighted `L²` norm `‖w(·) F(·)‖_{L²(Γ̂)}` on `SpectralClass γ`. -/
def multiplierNorm {d : ℕ} (γ : Fin d → FactorSpec)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (F : SpectralClass γ) : ℝ :=
  (eLpNorm (fun ξ ↦ (w (dualFreq γ ξ) : ℂ) * F ξ) 2 (dualMeasure γ)).toReal

theorem multiplierNorm_nonneg {d : ℕ} (γ : Fin d → FactorSpec)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (F : SpectralClass γ) :
    0 ≤ multiplierNorm γ w F :=
  ENNReal.toReal_nonneg

@[simp]
theorem multiplierNorm_zero {d : ℕ} (γ : Fin d → FactorSpec)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    multiplierNorm γ w 0 = 0 := by
  have h0 : (fun ξ : DualDomain γ ↦
      (w (dualFreq γ ξ) : ℂ) * (0 : SpectralClass γ) ξ) =ᵐ[dualMeasure γ]
      (0 : DualDomain γ → ℂ) := by
    filter_upwards [spectralClass_zero_ae γ] with ξ hξ
    rw [hξ, Pi.zero_apply, mul_zero]
  simp [multiplierNorm, eLpNorm_congr_ae h0]

/-- Standard complex Sobolev spectral submodule `H^s(Γ; ℂ)`. -/
def HSubmodule {d : ℕ} (γ : Fin d → FactorSpec) (s : ℝ) : Submodule ℂ (SpectralClass γ) :=
  MultiplierSubmodule γ (sobolevWeight s)

/-- Anisotropic complex Sobolev spectral submodule `X^s(Γ; ℂ)` along coordinate `i₀ : Fin d`. -/
def XSubmodule {d : ℕ} (γ : Fin d → FactorSpec) (i₀ : Fin d) (s : ℝ) :
    Submodule ℂ (SpectralClass γ) :=
  MultiplierSubmodule γ (anisotropicWeight i₀ s)

private theorem continuous_japaneseBracket {d : ℕ} :
    Continuous (@japaneseBracket d) := by
  unfold japaneseBracket
  fun_prop

private theorem measurable_anisotropicMu {d : ℕ} (i₀ : Fin d) :
    Measurable (@anisotropicMu d i₀) := by
  unfold anisotropicMu
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  refine Measurable.add ?_ continuous_norm.measurable
  have hproj : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp i₀ :=
    (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous
  exact ((continuous_abs.comp hproj).measurable).div continuous_norm.measurable

private theorem measurable_dualFactorFreq : (s : FactorSpec) → Measurable (dualFactorFreq s)
  | .real => measurable_id
  | .torus _ _ => measurable_of_countable _

private theorem measurable_dualFreq {d : ℕ} (γ : Fin d → FactorSpec) :
    Measurable (dualFreq γ) := by
  have heq : (dualFreq γ : DualDomain γ → EuclideanSpace ℝ (Fin d)) =
      (EuclideanSpace.equiv (Fin d) ℝ).symm ∘ fun ξ i ↦ dualFactorFreq (γ i) (ξ i) := by
    funext ξ; ext i; exact dualFreq_apply γ ξ i
  rw [heq]
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp ?_
  exact Measurable.of_eval fun i ↦ (measurable_dualFactorFreq (γ i)).comp (measurable_pi_apply i)

private theorem aestronglyMeasurable_weight_mul {d : ℕ} (γ : Fin d → FactorSpec)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : Measurable w) (F : SpectralClass γ) :
    AEStronglyMeasurable (fun ξ ↦ (w (dualFreq γ ξ) : ℂ) * F ξ) (dualMeasure γ) :=
  ((Complex.continuous_ofReal.measurable.comp
    (hw.comp (measurable_dualFreq γ))).aestronglyMeasurable).mul F.aestronglyMeasurable

private theorem memLp_of_weight_le {d : ℕ} (γ : Fin d → FactorSpec)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hw₁ : Measurable w₁)
    (hw₁_nn : ∀ x, 0 ≤ w₁ x) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ x, w₁ x ≤ C * w₂ x) {F : SpectralClass γ}
    (hF : MemLp (fun ξ ↦ (w₂ (dualFreq γ ξ) : ℂ) * F ξ) 2 (dualMeasure γ)) :
    MemLp (fun ξ ↦ (w₁ (dualFreq γ ξ) : ℂ) * F ξ) 2 (dualMeasure γ) := by
  have hm := aestronglyMeasurable_weight_mul γ hw₁ F
  have hdom : eLpNorm (fun ξ ↦ (w₁ (dualFreq γ ξ) : ℂ) * F ξ) 2 (dualMeasure γ) ≤
      eLpNorm ((C : ℂ) • fun ξ ↦ (w₂ (dualFreq γ ξ) : ℂ) * F ξ) 2 (dualMeasure γ) := by
    refine eLpNorm_mono hm fun ξ ↦ ?_
    simp only [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₁_nn _),
      Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg hC, ← mul_assoc]
    calc
      w₁ (dualFreq γ ξ) * ‖F ξ‖
        ≤ (C * w₂ (dualFreq γ ξ)) * ‖F ξ‖ :=
          mul_le_mul_of_nonneg_right (hle _) (norm_nonneg _)
      _ ≤ (C * ‖w₂ (dualFreq γ ξ)‖) * ‖F ξ‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (Real.norm_eq_abs _).symm.le) hC
  exact hdom.trans_lt (hF.const_smul (C : ℂ)).eLpNorm_lt_top

/-- Continuous inclusion `H^s(Γ; ℂ) ≤ X^s(Γ; ℂ)` at the submodule level. -/
theorem hSubmodule_le_xSubmodule {d : ℕ} (γ : Fin d → FactorSpec) (i₀ : Fin d) (s : ℝ) :
    HSubmodule γ s ≤ XSubmodule γ i₀ s := by
  intro F hF
  refine ⟨?_, hF.2⟩
  have hm_aniso : Measurable (@anisotropicWeight d i₀ s) :=
    (measurable_anisotropicMu i₀).mul (continuous_japaneseBracket.measurable.pow_const (s - 1))
  exact memLp_of_weight_le γ hm_aniso (fun x ↦ (anisotropicWeight_pos i₀ s x).le)
    (Real.sqrt_nonneg 2) (anisotropicWeight_le_sqrt_two_mul_sobolevWeight i₀ s) hF.1

/-- Norm bound `‖F‖_{X^s} ≤ √2 ‖F‖_{H^s}` for every `F ∈ HSubmodule γ s`. -/
theorem xNorm_le_sqrt_two_mul_hNorm {d : ℕ} (γ : Fin d → FactorSpec) (i₀ : Fin d) (s : ℝ)
    {F : SpectralClass γ} (hF : F ∈ HSubmodule γ s) :
    multiplierNorm γ (anisotropicWeight i₀ s) F ≤
      Real.sqrt 2 * multiplierNorm γ (sobolevWeight s) F := by
  dsimp [multiplierNorm]
  have hm_aniso : Measurable (@anisotropicWeight d i₀ s) :=
    (measurable_anisotropicMu i₀).mul (continuous_japaneseBracket.measurable.pow_const (s - 1))
  have hm := aestronglyMeasurable_weight_mul γ hm_aniso F
  have hele : eLpNorm (fun ξ ↦ (anisotropicWeight i₀ s (dualFreq γ ξ) : ℂ) * F ξ) 2
        (dualMeasure γ) ≤
      ENNReal.ofReal (Real.sqrt 2) *
        eLpNorm (fun ξ ↦ (sobolevWeight s (dualFreq γ ξ) : ℂ) * F ξ) 2 (dualMeasure γ) := by
    calc
      eLpNorm (fun ξ ↦ (anisotropicWeight i₀ s (dualFreq γ ξ) : ℂ) * F ξ) 2 (dualMeasure γ)
        ≤ eLpNorm ((Real.sqrt 2 : ℂ) • fun ξ ↦ (sobolevWeight s (dualFreq γ ξ) : ℂ) * F ξ) 2
            (dualMeasure γ) := by
            refine eLpNorm_mono hm fun ξ ↦ ?_
            simp only [Complex.norm_mul, Complex.norm_real, Pi.smul_apply, smul_eq_mul,
              Real.norm_of_nonneg (anisotropicWeight_pos i₀ s _).le,
              Real.norm_of_nonneg (sobolevWeight_pos s _).le,
              Real.norm_of_nonneg (Real.sqrt_nonneg 2), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (anisotropicWeight_le_sqrt_two_mul_sobolevWeight i₀ s _) (norm_nonneg _)
      _ = ENNReal.ofReal (Real.sqrt 2) *
            eLpNorm (fun ξ ↦ (sobolevWeight s (dualFreq γ ξ) : ℂ) * F ξ) 2 (dualMeasure γ) := by
            rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hfin : eLpNorm (fun ξ ↦ (sobolevWeight s (dualFreq γ ξ) : ℂ) * F ξ) 2
      (dualMeasure γ) ≠ ⊤ := hF.1.eLpNorm_lt_top.ne
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hele
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)] at this

/-- Antitonicity `XSubmodule γ i₀ t ≤ XSubmodule γ i₀ s` whenever `s ≤ t`. -/
theorem xSubmodule_antitone {d : ℕ} (γ : Fin d → FactorSpec) (i₀ : Fin d) {s t : ℝ}
    (hst : s ≤ t) :
    XSubmodule γ i₀ t ≤ XSubmodule γ i₀ s := by
  intro F hF
  refine ⟨?_, hF.2⟩
  have hm_aniso : Measurable (@anisotropicWeight d i₀ s) :=
    (measurable_anisotropicMu i₀).mul (continuous_japaneseBracket.measurable.pow_const (s - 1))
  exact memLp_of_weight_le γ hm_aniso (fun x ↦ (anisotropicWeight_pos i₀ s x).le) zero_le_one
    (fun x ↦ by simpa using anisotropicWeight_mono i₀ hst x) hF.1

/-- Norm monotonicity `‖F‖_{X^s} ≤ ‖F‖_{X^t}` for `s ≤ t` and `F ∈ XSubmodule γ i₀ t`. -/
theorem xNorm_mono {d : ℕ} (γ : Fin d → FactorSpec) (i₀ : Fin d) {s t : ℝ} (hst : s ≤ t)
    {F : SpectralClass γ} (hF : F ∈ XSubmodule γ i₀ t) :
    multiplierNorm γ (anisotropicWeight i₀ s) F ≤
      multiplierNorm γ (anisotropicWeight i₀ t) F := by
  dsimp [multiplierNorm]
  have hm_aniso : Measurable (@anisotropicWeight d i₀ s) :=
    (measurable_anisotropicMu i₀).mul (continuous_japaneseBracket.measurable.pow_const (s - 1))
  have hm := aestronglyMeasurable_weight_mul γ hm_aniso F
  refine ENNReal.toReal_mono hF.1.eLpNorm_lt_top.ne (eLpNorm_mono hm fun ξ ↦ ?_)
  simp only [Complex.norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (anisotropicWeight_pos i₀ s _).le,
    Real.norm_of_nonneg (anisotropicWeight_pos i₀ t _).le]
  exact mul_le_mul_of_nonneg_right (anisotropicWeight_mono i₀ hst _) (norm_nonneg _)

/-- Real-valued conjugate-symmetry condition `conj(F(ξ)) = F(-ξ)` a.e. on `DualDomain γ`. -/
@[expose]
def IsRealSymmetric {d : ℕ} (γ : Fin d → FactorSpec) (F : SpectralClass γ) : Prop :=
  ∀ᵐ ξ ∂dualMeasure γ, starRingEnd ℂ (F ξ) = F (-ξ)

theorem isRealSymmetric_iff {d : ℕ} (γ : Fin d → FactorSpec) (F : SpectralClass γ) :
    IsRealSymmetric γ F ↔ ∀ᵐ ξ ∂dualMeasure γ, starRingEnd ℂ (F ξ) = F (-ξ) := Iff.rfl

private theorem measurableNeg_dualFactor : ∀ s : FactorSpec, MeasurableNeg (DualFactor s)
  | .real => inferInstanceAs (MeasurableNeg ℝ)
  | .torus _ _ => inferInstanceAs (MeasurableNeg ℤ)

private theorem dualFactorMeasure_isNegInvariant :
    ∀ s : FactorSpec, (dualFactorMeasure s).IsNegInvariant
  | .real => by
      rw [dualFactorMeasure_real]
      infer_instance
  | .torus period hpos => by
      rw [dualFactorMeasure_torus period hpos]
      infer_instance

private theorem measurePreserving_neg_dualMeasure {d : ℕ} (γ : Fin d → FactorSpec) :
    MeasurePreserving (Neg.neg : DualDomain γ → DualDomain γ) (dualMeasure γ) (dualMeasure γ) := by
  let _inst : ∀ i : Fin d, MeasurableNeg (DualFactor (γ i)) :=
    fun i ↦ measurableNeg_dualFactor (γ i)
  refine ⟨measurable_neg, ?_⟩
  rw [dualMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply measurable_neg (MeasurableSet.univ_pi hs)]
  have hpre : (Neg.neg ⁻¹' Set.univ.pi s : Set (DualDomain γ)) =
      Set.univ.pi fun i ↦ Neg.neg ⁻¹' s i := by
    ext ξ; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have : (dualFactorMeasure (γ i)).IsNegInvariant := dualFactorMeasure_isNegInvariant (γ i)
  have hmp : MeasurePreserving (Neg.neg : DualFactor (γ i) → DualFactor (γ i))
      (dualFactorMeasure (γ i)) (dualFactorMeasure (γ i)) :=
    Measure.measurePreserving_neg (dualFactorMeasure (γ i))
  rw [← Measure.map_apply measurable_neg (hs i), hmp.map_eq]

theorem isRealSymmetric_zero {d : ℕ} (γ : Fin d → FactorSpec) :
    IsRealSymmetric γ 0 := by
  have h0 : ((0 : SpectralClass γ) : DualDomain γ → ℂ) =ᵐ[dualMeasure γ] 0 :=
    spectralClass_zero_ae γ
  have hneg : (fun ξ : DualDomain γ ↦ ((0 : SpectralClass γ) : DualDomain γ → ℂ) (-ξ)) =ᵐ[
      dualMeasure γ] 0 :=
    (measurePreserving_neg_dualMeasure γ).quasiMeasurePreserving.ae_eq_comp h0
  filter_upwards [h0, hneg] with ξ h1 h2
  rw [h1, h2, Pi.zero_apply, map_zero]

theorem isRealSymmetric_add {d : ℕ} {γ : Fin d → FactorSpec}
    {F G : SpectralClass γ} (hF : IsRealSymmetric γ F) (hG : IsRealSymmetric γ G) :
    IsRealSymmetric γ (F + G) := by
  have hadd := AEEqFun.coeFn_add F G
  have hadd_neg : (fun ξ ↦ (F + G : SpectralClass γ) (-ξ)) =ᵐ[dualMeasure γ]
      fun ξ ↦ F (-ξ) + G (-ξ) :=
    (measurePreserving_neg_dualMeasure γ).quasiMeasurePreserving.ae_eq_comp hadd
  filter_upwards [hF, hG, hadd, hadd_neg] with ξ hFξ hGξ h1 h2
  rw [h1, h2, Pi.add_apply, map_add, hFξ, hGξ]

theorem isRealSymmetric_neg {d : ℕ} {γ : Fin d → FactorSpec}
    {F : SpectralClass γ} (hF : IsRealSymmetric γ F) :
    IsRealSymmetric γ (-F) := by
  have hneg := AEEqFun.coeFn_neg F
  have hneg_neg : (fun ξ ↦ (-F : SpectralClass γ) (-ξ)) =ᵐ[dualMeasure γ]
      fun ξ ↦ -F (-ξ) :=
    (measurePreserving_neg_dualMeasure γ).quasiMeasurePreserving.ae_eq_comp hneg
  filter_upwards [hF, hneg, hneg_neg] with ξ hFξ h1 h2
  rw [h1, h2, Pi.neg_apply, map_neg, hFξ]

theorem isRealSymmetric_smul {d : ℕ} {γ : Fin d → FactorSpec} (c : ℝ)
    {F : SpectralClass γ} (hF : IsRealSymmetric γ F) :
    IsRealSymmetric γ ((c : ℂ) • F) := by
  have hsmul := AEEqFun.coeFn_smul (c : ℂ) F
  have hsmul_neg : (fun ξ ↦ ((c : ℂ) • F : SpectralClass γ) (-ξ)) =ᵐ[dualMeasure γ]
      fun ξ ↦ (c : ℂ) • F (-ξ) :=
    (measurePreserving_neg_dualMeasure γ).quasiMeasurePreserving.ae_eq_comp hsmul
  filter_upwards [hF, hsmul, hsmul_neg] with ξ hFξ h1 h2
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, hFξ]

/-- Real-valued standard Sobolev space `H^s(Γ; ℝ)` as a subtype of `SpectralClass γ`. -/
abbrev RealHSpace {d : ℕ} (γ : Fin d → FactorSpec) (s : ℝ) : Type :=
  { F : SpectralClass γ // F ∈ HSubmodule γ s ∧ IsRealSymmetric γ F }

/-- Real-valued anisotropic Sobolev space `X^s(Γ; ℝ)` as a subtype of `SpectralClass γ`. -/
abbrev RealXSpace {d : ℕ} (γ : Fin d → FactorSpec) (i₀ : Fin d) (s : ℝ) : Type :=
  { F : SpectralClass γ // F ∈ XSubmodule γ i₀ s ∧ IsRealSymmetric γ F }

/-- Mean-zero real anisotropic space `X̊^s(Γ; ℝ)` enforcing `F(0) = 0` when `R_Γ = ∅`. -/
abbrev RealXSpaceZero {d : ℕ} (γ : Fin d → FactorSpec) (i₀ : Fin d) (s : ℝ) : Type :=
  { F : SpectralClass γ //
    F ∈ XSubmodule γ i₀ s ∧ IsRealSymmetric γ F ∧ (realCoords γ = ∅ → F 0 = 0) }

private theorem dualFactorMeasure_singleton_zero_of_isReal_false (s : FactorSpec)
    (hs : s.isReal = false) :
    dualFactorMeasure s {0} = 1 := by
  cases s with
  | real => simp at hs
  | torus period hpos =>
      rw [dualFactorMeasure_torus period hpos]
      change (Measure.count : Measure ℤ) {(0 : ℤ)} = 1
      simp

/-- On a purely toroidal product (`realCoords γ = ∅`), the dual frequency origin `{0}` is an
atom of mass `1` for `dualMeasure γ`. -/
theorem dualMeasure_singleton_zero_of_realCoords_empty {d : ℕ} (γ : Fin d → FactorSpec)
    (hreal : realCoords γ = ∅) :
    dualMeasure γ {0} = 1 := by
  rw [dualMeasure_def, Measure.pi_singleton]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hi_false : (γ i).isReal = false := by
    by_contra hne
    have htrue : (γ i).isReal = true := Bool.eq_true_of_not_eq_false hne
    have hmem : i ∈ realCoords γ := by simp [realCoords_def, htrue]
    rw [hreal] at hmem
    exact Finset.notMem_empty i hmem
  exact dualFactorMeasure_singleton_zero_of_isReal_false (γ i) hi_false

/-- Global homogeneous `Ḣ⁻¹(Γ)` seminorm: equal to `⊤` if `R_Γ = ∅` and `F(0) ≠ 0`, and otherwise
the `L²` norm of `|ξ|⁻¹ F(ξ)` over `{ξ ∈ Γ̂ | dualFreq γ ξ ≠ 0}`. -/
@[expose]
def dotHMinusOneSeminorm {d : ℕ} (γ : Fin d → FactorSpec) (F : SpectralClass γ) : ℝ≥0∞ :=
  if realCoords γ = ∅ ∧ (F : DualDomain γ → ℂ) 0 ≠ 0 then ⊤
  else
    eLpNorm (fun ξ ↦ ((dualNorm γ ξ)⁻¹ : ℂ) * F ξ) 2
      ((dualMeasure γ).restrict {ξ | dualFreq γ ξ ≠ 0})

theorem dotHMinusOneSeminorm_def {d : ℕ} (γ : Fin d → FactorSpec) (F : SpectralClass γ) :
    dotHMinusOneSeminorm γ F =
      if realCoords γ = ∅ ∧ (F : DualDomain γ → ℂ) 0 ≠ 0 then ⊤
      else
        eLpNorm (fun ξ ↦ ((dualNorm γ ξ)⁻¹ : ℂ) * F ξ) 2
          ((dualMeasure γ).restrict {ξ | dualFreq γ ξ ≠ 0}) := by rfl

/-- Membership predicate `F ∈ Ḣ⁻¹(Γ)`: `dotHMinusOneSeminorm γ F < ⊤`. -/
@[expose]
def MemDotHMinusOne {d : ℕ} (γ : Fin d → FactorSpec) (F : SpectralClass γ) : Prop :=
  dotHMinusOneSeminorm γ F < ⊤

theorem memDotHMinusOne_iff {d : ℕ} (γ : Fin d → FactorSpec) (F : SpectralClass γ) :
    MemDotHMinusOne γ F ↔ dotHMinusOneSeminorm γ F < ⊤ := Iff.rfl

private theorem zero_apply_of_realCoords_empty {d : ℕ} (γ : Fin d → FactorSpec)
    (hreal : realCoords γ = ∅) :
    ((0 : SpectralClass γ) : DualDomain γ → ℂ) 0 = 0 := by
  by_contra hne
  have hzero : dualMeasure γ {0} = 1 := dualMeasure_singleton_zero_of_realCoords_empty γ hreal
  have hae : ∀ᵐ ξ ∂dualMeasure γ, ((0 : SpectralClass γ) : DualDomain γ → ℂ) ξ = 0 :=
    spectralClass_zero_ae γ
  rw [ae_iff] at hae
  have hsub : ({0} : Set (DualDomain γ)) ⊆
      {ξ | ¬ ((0 : SpectralClass γ) : DualDomain γ → ℂ) ξ = 0} := by
    intro ξ hξ
    rw [mem_singleton_iff.mp hξ]
    exact hne
  have hle : dualMeasure γ {0} ≤ 0 := by
    rw [← hae]
    exact measure_mono hsub
  rw [hzero] at hle
  exact one_ne_zero (le_antisymm hle zero_le)

@[simp]
theorem dotHMinusOneSeminorm_zero {d : ℕ} (γ : Fin d → FactorSpec) :
    dotHMinusOneSeminorm γ 0 = 0 := by
  rw [dotHMinusOneSeminorm_def]
  have hnot : ¬ (realCoords γ = ∅ ∧ ((0 : SpectralClass γ) : DualDomain γ → ℂ) 0 ≠ 0) := by
    rintro ⟨hreal, hne⟩
    exact hne (zero_apply_of_realCoords_empty γ hreal)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  have h0 :
      (fun ξ : DualDomain γ ↦ ((dualNorm γ ξ)⁻¹ : ℂ) * (0 : SpectralClass γ) ξ) =ᵐ[
        (dualMeasure γ).restrict {ξ | dualFreq γ ξ ≠ 0}]
        (0 : DualDomain γ → ℂ) := by
    filter_upwards [ae_restrict_of_ae (spectralClass_zero_ae γ)] with ξ hξ
    rw [hξ, Pi.zero_apply, mul_zero]
  simp [eLpNorm_congr_ae h0]

theorem memDotHMinusOne_zero {d : ℕ} (γ : Fin d → FactorSpec) :
    MemDotHMinusOne γ 0 := by
  rw [MemDotHMinusOne, dotHMinusOneSeminorm_zero γ]
  exact ENNReal.zero_lt_top

/-- On a pure torus (`realCoords γ = ∅`), any `F` with nonzero `0`-mode has infinite `Ḣ⁻¹`
seminorm. -/
theorem dotHMinusOneSeminorm_eq_top_of_realCoords_empty {d : ℕ} (γ : Fin d → FactorSpec)
    {F : SpectralClass γ} (hreal : realCoords γ = ∅)
    (h0 : (F : DualDomain γ → ℂ) 0 ≠ 0) :
    dotHMinusOneSeminorm γ F = ⊤ := by
  simp [dotHMinusOneSeminorm_def, hreal, h0]

/-- The low-frequency `L²` seminorm over `{ξ | dualFreq γ ξ ≠ 0 ∧ dualNorm γ ξ < lowFreqRadius γ}`
is bounded by `dotHMinusOneSeminorm γ F`. -/
theorem eLpNorm_lowFreq_le_dotHMinusOneSeminorm {d : ℕ} (γ : Fin d → FactorSpec)
    (F : SpectralClass γ) :
    eLpNorm (fun ξ ↦ ((dualNorm γ ξ)⁻¹ : ℂ) * F ξ) 2
        ((dualMeasure γ).restrict {ξ | dualFreq γ ξ ≠ 0 ∧ dualNorm γ ξ < lowFreqRadius γ}) ≤
      dotHMinusOneSeminorm γ F := by
  rw [dotHMinusOneSeminorm_def]
  split_ifs
  · exact le_top
  · have hsub :
        {ξ : DualDomain γ | dualFreq γ ξ ≠ 0 ∧ dualNorm γ ξ < lowFreqRadius γ} ⊆
          {ξ : DualDomain γ | dualFreq γ ξ ≠ 0} :=
      fun _ h ↦ h.1
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)

/-- For `F ∈ L²(Γ̂)`, membership in `Ḣ⁻¹(Γ)` reduces to vanishing of the zero mode on pure tori
and finiteness of the low-frequency `{0 < |ξ| < r_Γ}` weighted `L²` seminorm. -/
theorem memDotHMinusOne_iff_lowFreq_of_memLp {d : ℕ} (γ : Fin d → FactorSpec)
    {F : SpectralClass γ} (hF : MemLp (F : DualDomain γ → ℂ) 2 (dualMeasure γ)) :
    MemDotHMinusOne γ F ↔
      (realCoords γ = ∅ → (F : DualDomain γ → ℂ) 0 = 0) ∧
        eLpNorm (fun ξ ↦ ((dualNorm γ ξ)⁻¹ : ℂ) * F ξ) 2
          ((dualMeasure γ).restrict
            {ξ | dualFreq γ ξ ≠ 0 ∧ dualNorm γ ξ < lowFreqRadius γ}) < ⊤ := by
  constructor
  · intro hmem
    have hnot : ¬ (realCoords γ = ∅ ∧ (F : DualDomain γ → ℂ) 0 ≠ 0) := by
      intro hbad
      have htop : dotHMinusOneSeminorm γ F = ⊤ := by simp [dotHMinusOneSeminorm_def, hbad]
      rw [MemDotHMinusOne, htop] at hmem
      exact (lt_irrefl (⊤ : ℝ≥0∞)) hmem
    refine ⟨fun hreal ↦ by_contra fun h0 ↦ hnot ⟨hreal, h0⟩, ?_⟩
    exact lt_of_le_of_lt (eLpNorm_lowFreq_le_dotHMinusOneSeminorm γ F) hmem
  · rintro ⟨hz, hlow⟩
    have hnot : ¬ (realCoords γ = ∅ ∧ (F : DualDomain γ → ℂ) 0 ≠ 0) := by
      rintro ⟨hreal, h0⟩
      exact h0 (hz hreal)
    rw [MemDotHMinusOne, dotHMinusOneSeminorm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    set sLow : Set (DualDomain γ) := {ξ | dualNorm γ ξ < lowFreqRadius γ}
    set μ₁ : Measure (DualDomain γ) := (dualMeasure γ).restrict {ξ | dualFreq γ ξ ≠ 0}
    set g : DualDomain γ → ℂ := fun ξ ↦ ((dualNorm γ ξ)⁻¹ : ℂ) * F ξ
    have hmeas_norm : Measurable (dualNorm γ) :=
      continuous_norm.measurable.comp (measurable_dualFreq γ)
    have hmeas_s : MeasurableSet sLow := measurableSet_lt hmeas_norm measurable_const
    have hsplit : g = sLow.indicator g + sLowᶜ.indicator g := by
      funext ξ
      by_cases hξ : ξ ∈ sLow <;> simp [hξ]
    have hlow_ind : eLpNorm (sLow.indicator g) 2 μ₁ < ⊤ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hmeas_s.nullMeasurableSet]
      have hμeq : μ₁.restrict sLow =
          (dualMeasure γ).restrict {ξ | dualFreq γ ξ ≠ 0 ∧ dualNorm γ ξ < lowFreqRadius γ} := by
        rw [Measure.restrict_restrict hmeas_s]
        congr 1
        ext ξ
        simp [sLow, and_comm]
      rwa [hμeq]
    have hhigh_ind : eLpNorm (sLowᶜ.indicator g) 2 μ₁ < ⊤ := by
      have hsm_inv : AEStronglyMeasurable (fun ξ : DualDomain γ ↦ ((dualNorm γ ξ)⁻¹ : ℂ)) μ₁ :=
        ((Complex.continuous_ofReal.measurable.comp hmeas_norm).inv).aestronglyMeasurable
      have hsm_g : AEStronglyMeasurable g μ₁ :=
        hsm_inv.mul hF.aestronglyMeasurable.restrict
      have hsm : AEStronglyMeasurable (sLowᶜ.indicator g) μ₁ := hsm_g.indicator hmeas_s.compl
      have hle_dom : eLpNorm (sLowᶜ.indicator g) 2 μ₁ ≤
          eLpNorm (((lowFreqRadius γ)⁻¹ : ℂ) • (F : DualDomain γ → ℂ)) 2 (dualMeasure γ) := by
        refine le_trans ?_
          (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := {ξ | dualFreq γ ξ ≠ 0})))
        refine eLpNorm_mono hsm fun ξ ↦ ?_
        by_cases hξ : ξ ∈ sLowᶜ
        · have hge : lowFreqRadius γ ≤ dualNorm γ ξ := by
            simpa [sLow] using hξ
          have hr_pos : 0 < lowFreqRadius γ := lowFreqRadius_pos γ
          have hinv : (dualNorm γ ξ)⁻¹ ≤ (lowFreqRadius γ)⁻¹ :=
            inv_anti₀ hr_pos hge
          simp only [Set.indicator_of_mem hξ, g, Complex.norm_mul, norm_inv, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (dualNorm_nonneg γ ξ),
            Pi.smul_apply, smul_eq_mul, abs_of_pos hr_pos]
          exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
        · rw [Set.indicator_of_notMem hξ, norm_zero]
          exact norm_nonneg _
      exact hle_dom.trans_lt (hF.const_smul ((lowFreqRadius γ)⁻¹ : ℂ)).eLpNorm_lt_top
    have hsum := (eLpNorm_add_le (hp1 := (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      (f := sLow.indicator g) (g := sLowᶜ.indicator g) (μ := μ₁)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hlow_ind, hhigh_ind⟩)
    rwa [← hsplit] at hsum

/-! ### Part 3: Vector-Valued Sobolev Spaces and Domain Restriction Spaces -/

private theorem lintegral_pi_prod {d : ℕ} {α : Fin d → Type*}
    [(i : Fin d) → MeasurableSpace (α i)] (μ : (i : Fin d) → Measure (α i))
    [∀ i, SigmaFinite (μ i)] (f : (i : Fin d) → α i → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, (∏ i : Fin d, f i (x i)) ∂(Measure.pi μ) = ∏ i : Fin d, ∫⁻ y, f i y ∂(μ i) := by
  induction d with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const]
      have huniv : (Set.univ : Set ((i : Fin 0) → α i)) = Set.univ.pi (fun i ↦ Fin.elim0 i) := by
        ext x; simp
      rw [huniv, Measure.pi_pi]
      simp
  | succ n ih =>
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove μ 0
      set e := MeasurableEquiv.piFinSuccAbove α 0
      have hcomp := hmp.lintegral_comp
        (f := fun p : α 0 × ((j : Fin n) → α (Fin.succAbove 0 j)) ↦
          f 0 p.1 * ∏ j : Fin n, f (Fin.succAbove 0 j) (p.2 j))
        (((hf 0).comp measurable_fst).mul
          (Finset.measurable_prod _ fun j _ ↦ (hf (Fin.succAbove 0 j)).comp
            ((measurable_pi_apply j).comp measurable_snd)))
      have heq_lhs : (fun x : (i : Fin (n + 1)) → α i ↦ ∏ i : Fin (n + 1), f i (x i)) =
          fun x ↦ f 0 (e x).1 * ∏ j : Fin n, f (Fin.succAbove 0 j) ((e x).2 j) := by
        funext x
        rw [Fin.prod_univ_succ]
        rfl
      rw [heq_lhs, hcomp]
      have hmeas_prod : AEMeasurable
          (fun p : α 0 × ((j : Fin n) → α (Fin.succAbove 0 j)) ↦
            f 0 p.1 * ∏ j : Fin n, f (Fin.succAbove 0 j) (p.2 j))
          ((μ 0).prod (Measure.pi fun j ↦ μ (Fin.succAbove 0 j))) := by
        refine Measurable.aemeasurable ?_
        exact ((hf 0).comp measurable_fst).mul
          (Finset.measurable_prod _ fun j _ ↦ (hf (Fin.succAbove 0 j)).comp
            ((measurable_pi_apply j).comp measurable_snd))
      rw [MeasureTheory.lintegral_prod _ hmeas_prod]
      have hmeas_y : Measurable (fun y : (j : Fin n) → α (Fin.succAbove 0 j) ↦
          ∏ j : Fin n, f (Fin.succAbove 0 j) (y j)) :=
        Finset.measurable_prod _ fun j _ ↦ (hf (Fin.succAbove 0 j)).comp (measurable_pi_apply j)
      have hinner : ∀ x : α 0,
          ∫⁻ y : (j : Fin n) → α (Fin.succAbove 0 j),
              f 0 x * ∏ j : Fin n, f (Fin.succAbove 0 j) (y j)
              ∂(Measure.pi fun j ↦ μ (Fin.succAbove 0 j)) =
            f 0 x * ∏ j : Fin n, ∫⁻ y, f (Fin.succAbove 0 j) y ∂(μ (Fin.succAbove 0 j)) := by
        intro x
        rw [lintegral_const_mul (f 0 x) hmeas_y]
        congr 1
        exact ih (fun j ↦ μ (Fin.succAbove 0 j)) (fun j ↦ f (Fin.succAbove 0 j))
          (fun j ↦ hf (Fin.succAbove 0 j))
      simp_rw [hinner]
      rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]
      rfl

private theorem integrable_inv_one_add_sq_dualFactor :
    ∀ s : FactorSpec, Integrable (fun y : DualFactor s ↦ (1 + (dualFactorFreq s y) ^ 2)⁻¹)
      (dualFactorMeasure s)
  | .real => by
      simpa [dualFactorFreq, dualFactorMeasure_real] using integrable_inv_one_add_sq
  | .torus period hpos => by
      rw [dualFactorMeasure_torus period hpos]
      change Integrable (fun k : ℤ ↦ (1 + ((k : ℝ) / period) ^ 2)⁻¹) Measure.count
      rw [integrable_count_iff]
      have hsum : Summable (fun k : ℤ ↦ period ^ 2 * (1 / (k : ℝ) ^ 2)) :=
        (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left (period ^ 2)
      have hfin : Summable (fun k : ℤ ↦ if k = (0 : ℤ) then (1 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun k hk ↦ by
          simp [Finset.mem_singleton.not.mp hk]
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hsum.add hfin)
      have hpos_den : 0 < 1 + ((k : ℝ) / period) ^ 2 := by positivity
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos_den.le)]
      by_cases hk : k = 0
      · subst hk
        simp only [Int.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, inv_one, div_zero, mul_zero, ↓reduceIte, zero_add, le_refl]
      · have hk_real : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
        have hsq_pos : 0 < ((k : ℝ) / period) ^ 2 :=
          sq_pos_of_ne_zero (div_ne_zero hk_real hpos.ne')
        have hinv_le : (1 + ((k : ℝ) / period) ^ 2)⁻¹ ≤ (((k : ℝ) / period) ^ 2)⁻¹ :=
          inv_anti₀ hsq_pos (le_add_of_nonneg_left zero_le_one)
        have hrew : (((k : ℝ) / period) ^ 2)⁻¹ = period ^ 2 * (1 / (k : ℝ) ^ 2) := by
          field_simp [hk_real, hpos.ne']
        simp only [hk, ↓reduceIte, add_zero]
        linarith [hinv_le, hrew]

private theorem lintegral_inv_prod_lt_top {d : ℕ} (γ : Fin d → FactorSpec) :
    ∫⁻ ξ : DualDomain γ,
        ENNReal.ofReal (∏ i : Fin d, (1 + (dualFactorFreq (γ i) (ξ i)) ^ 2)⁻¹)
        ∂dualMeasure γ < ⊤ := by
  have heq : (fun ξ : DualDomain γ ↦
      ENNReal.ofReal (∏ i : Fin d, (1 + (dualFactorFreq (γ i) (ξ i)) ^ 2)⁻¹)) =
      fun ξ ↦ ∏ i : Fin d, ENNReal.ofReal ((1 + (dualFactorFreq (γ i) (ξ i)) ^ 2)⁻¹) := by
    funext ξ
    exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity
  rw [heq, dualMeasure_def]
  rw [lintegral_pi_prod (fun i ↦ dualFactorMeasure (γ i))
    (fun i y ↦ ENNReal.ofReal ((1 + (dualFactorFreq (γ i) y) ^ 2)⁻¹))
    (fun i ↦ ENNReal.measurable_ofReal.comp
      (((measurable_dualFactorFreq (γ i)).pow_const 2).const_add 1 |>.inv))]
  refine ENNReal.prod_lt_top fun i _ ↦ ?_
  have hint := (integrable_inv_one_add_sq_dualFactor (γ i)).hasFiniteIntegral
  simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ 1 + (dualFactorFreq (γ i) _) ^ 2))]
    using hint

private theorem inv_one_add_dualNorm_pow_le_prod {d : ℕ} (γ : Fin d → FactorSpec)
    (ξ : DualDomain γ) :
    ((1 + dualNorm γ ξ) ^ (2 * d))⁻¹ ≤
      ∏ i : Fin d, (1 + (dualFactorFreq (γ i) (ξ i)) ^ 2)⁻¹ := by
  have h1 : ∀ i : Fin d, 1 + (dualFactorFreq (γ i) (ξ i)) ^ 2 ≤ (1 + dualNorm γ ξ) ^ 2 := by
    intro i
    have hcoord : |dualFactorFreq (γ i) (ξ i)| ≤ dualNorm γ ξ := by
      simpa [dualNorm_def, dualFreq_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (dualFreq γ ξ) i
    have hsq : (dualFactorFreq (γ i) (ξ i)) ^ 2 ≤ (dualNorm γ ξ) ^ 2 := by
      nlinarith [abs_nonneg (dualFactorFreq (γ i) (ξ i)), sq_abs (dualFactorFreq (γ i) (ξ i))]
    nlinarith [dualNorm_nonneg γ ξ]
  have hprod : ∏ i : Fin d, (1 + (dualFactorFreq (γ i) (ξ i)) ^ 2) ≤
      (1 + dualNorm γ ξ) ^ (2 * d) := by
    calc
      ∏ i : Fin d, (1 + (dualFactorFreq (γ i) (ξ i)) ^ 2)
        ≤ ∏ _i : Fin d, (1 + dualNorm γ ξ) ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ h1 i
      _ = ((1 + dualNorm γ ξ) ^ 2) ^ d := by simp
      _ = (1 + dualNorm γ ξ) ^ (2 * d) := by rw [← pow_mul]
  have hpos_prod : 0 < ∏ i : Fin d, (1 + (dualFactorFreq (γ i) (ξ i)) ^ 2) :=
    Finset.prod_pos fun _ _ ↦ by positivity
  rw [Finset.prod_inv_distrib]
  exact inv_anti₀ hpos_prod hprod

local instance instBorelSpaceDualFactor (s : FactorSpec) : BorelSpace (DualFactor s) := by
  cases s <;> infer_instance

local instance instSecondCountableDualFactor (s : FactorSpec) :
    SecondCountableTopology (DualFactor s) := by
  cases s <;> infer_instance

private theorem measurable_dualDomain_of_continuous {d : ℕ} {γ : Fin d → FactorSpec}
    {f : DualDomain γ → ℂ} (hf : Continuous f) :
    Measurable f :=
  hf.measurable

/-- Every continuous `DualSchwartz γ` test function is integrable against `dualMeasure γ`. -/
theorem DualSchwartz.integrable_of_continuous {d : ℕ} (γ : Fin d → FactorSpec)
    (ψ : DualSchwartz γ) (hψ : Continuous ψ.toFun) :
    Integrable ψ.toFun (dualMeasure γ) := by
  obtain ⟨C, hC⟩ := ψ.decay' (2 * d)
  have hmeas_prod : Measurable
      (fun ξ : DualDomain γ ↦ ∏ i : Fin d, (1 + (dualFactorFreq (γ i) (ξ i)) ^ 2)⁻¹) :=
    Finset.measurable_prod _ fun i _ ↦
      (((measurable_dualFactorFreq (γ i)).comp (measurable_pi_apply i)).pow_const 2 |>.const_add 1
        |>.inv)
  have hint_prod : Integrable
      (fun ξ : DualDomain γ ↦ ∏ i : Fin d, (1 + (dualFactorFreq (γ i) (ξ i)) ^ 2)⁻¹)
      (dualMeasure γ) := by
    refine ⟨hmeas_prod.aestronglyMeasurable, ?_⟩
    have hnn : ∀ ξ : DualDomain γ,
        0 ≤ ∏ i : Fin d, (1 + (dualFactorFreq (γ i) (ξ i)) ^ 2)⁻¹ :=
      fun ξ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
    simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs]
    simp_rw [abs_of_nonneg (hnn _)]
    exact lintegral_inv_prod_lt_top γ
  refine (hint_prod.const_mul C).mono' (measurable_dualDomain_of_continuous hψ).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  have hpos_pow : 0 < (1 + dualNorm γ ξ) ^ (2 * d) :=
    pow_pos (by linarith [dualNorm_nonneg γ ξ]) _
  have hbd : ‖ψ.toFun ξ‖ ≤ C * ((1 + dualNorm γ ξ) ^ (2 * d))⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hpos_pow).mpr (by simpa [mul_comm] using hC ξ)
  have hC_nn : 0 ≤ C := by
    have h0 := hC 0
    have h1 : 0 ≤ (1 + dualNorm γ 0) ^ (2 * d) * ‖ψ.toFun 0‖ :=
      mul_nonneg (pow_nonneg (by linarith [dualNorm_nonneg γ 0]) _) (norm_nonneg _)
    exact h1.trans h0
  exact hbd.trans (mul_le_mul_of_nonneg_left (inv_one_add_dualNorm_pow_le_prod γ ξ) hC_nn)

/-- Pairing any spectral function `F ∈ HSubmodule γ s` against a continuous `DualSchwartz γ` test
function yields an integrable product on `DualDomain γ`. -/
theorem DualSchwartz.integrable_mul_of_memHSubmodule {d : ℕ} (γ : Fin d → FactorSpec) {s : ℝ}
    {F : SpectralClass γ} (hF : F ∈ HSubmodule γ s) (ψ : DualSchwartz γ)
    (hψ : Continuous ψ.toFun) :
    Integrable (fun ξ ↦ (F : DualDomain γ → ℂ) ξ * ψ.toFun ξ) (dualMeasure γ) := by
  set k : ℕ := Nat.ceil |s|
  obtain ⟨C, hC⟩ := ψ.decay' (k + d)
  have hC_nn : 0 ≤ C := by
    have h0 := hC 0
    have h1 : 0 ≤ (1 + dualNorm γ 0) ^ (k + d) * ‖ψ.toFun 0‖ :=
      mul_nonneg (pow_nonneg (by linarith [dualNorm_nonneg γ 0]) _) (norm_nonneg _)
    exact h1.trans h0
  set g : DualDomain γ → ℂ := fun ξ ↦ ((sobolevWeight s (dualFreq γ ξ) : ℂ)⁻¹) * ψ.toFun ξ
  have hg_meas : Measurable g := by
    have hjb : Measurable (fun ξ : DualDomain γ ↦ (sobolevWeight s (dualFreq γ ξ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((continuous_japaneseBracket.measurable.pow_const s).comp (measurable_dualFreq γ))
    exact hjb.inv.mul (measurable_dualDomain_of_continuous hψ)
  have hg_memLp : MemLp g 2 (dualMeasure γ) := by
    have hlt_int : ∫⁻ ξ : DualDomain γ, ‖g ξ‖ₑ ^ (2 : ℝ) ∂dualMeasure γ < ⊤ := by
      have hdom : ∀ ξ : DualDomain γ,
          ‖g ξ‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal (C ^ 2) *
              ENNReal.ofReal (∏ i : Fin d, (1 + (dualFactorFreq (γ i) (ξ i)) ^ 2)⁻¹) := by
        intro ξ
        have hnorm_g : ‖g ξ‖ ≤ C * ((1 + dualNorm γ ξ) ^ d)⁻¹ := by
          have hjb_neg : (japaneseBracket (dualFreq γ ξ)) ^ (-s) ≤
              (1 + dualNorm γ ξ) ^ k := by
            have h1_jb : 1 ≤ japaneseBracket (dualFreq γ ξ) := one_le_japaneseBracket _
            have hjb_le : japaneseBracket (dualFreq γ ξ) ≤ 1 + dualNorm γ ξ :=
              japaneseBracket_le_one_add_norm _
            have hneg_s_le : -s ≤ (k : ℝ) := (neg_le_abs s).trans (Nat.le_ceil |s|)
            calc
              (japaneseBracket (dualFreq γ ξ)) ^ (-s)
                ≤ (japaneseBracket (dualFreq γ ξ)) ^ (k : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le h1_jb hneg_s_le
              _ = (japaneseBracket (dualFreq γ ξ)) ^ k := Real.rpow_natCast _ k
              _ ≤ (1 + dualNorm γ ξ) ^ k := pow_le_pow_left₀ (by positivity) hjb_le k
          have hnorm_eq : ‖g ξ‖ = (japaneseBracket (dualFreq γ ξ)) ^ (-s) * ‖ψ.toFun ξ‖ := by
            simp only [g, Complex.norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
              sobolevWeight, abs_of_pos (Real.rpow_pos_of_pos (japaneseBracket_pos _) s),
              ← Real.rpow_neg (japaneseBracket_pos _).le]
          have hpos_kd : 0 < (1 + dualNorm γ ξ) ^ (k + d) :=
            pow_pos (by linarith [dualNorm_nonneg γ ξ]) _
          have hψ_bd : ‖ψ.toFun ξ‖ ≤ C / (1 + dualNorm γ ξ) ^ (k + d) :=
            (le_div_iff₀ hpos_kd).mpr (by simpa [mul_comm] using hC ξ)
          rw [hnorm_eq, ← div_eq_mul_inv]
          calc
            (japaneseBracket (dualFreq γ ξ)) ^ (-s) * ‖ψ.toFun ξ‖
              ≤ (1 + dualNorm γ ξ) ^ k * (C / (1 + dualNorm γ ξ) ^ (k + d)) :=
                mul_le_mul hjb_neg hψ_bd (norm_nonneg _)
                  (pow_nonneg (by linarith [dualNorm_nonneg γ ξ]) _)
            _ = C / (1 + dualNorm γ ξ) ^ d := by
                have hne : (1 + dualNorm γ ξ) ≠ 0 := by linarith [dualNorm_nonneg γ ξ]
                rw [pow_add]
                field_simp [hne]
        have hsq_bd : ‖g ξ‖ ^ 2 ≤
            C ^ 2 * ∏ i : Fin d, (1 + (dualFactorFreq (γ i) (ξ i)) ^ 2)⁻¹ := by
          calc
            ‖g ξ‖ ^ 2 ≤ (C * ((1 + dualNorm γ ξ) ^ d)⁻¹) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm_g 2
            _ = C ^ 2 * ((1 + dualNorm γ ξ) ^ (2 * d))⁻¹ := by
              rw [mul_pow, inv_pow, ← pow_mul, mul_comm d 2]
            _ ≤ C ^ 2 * ∏ i : Fin d, (1 + (dualFactorFreq (γ i) (ξ i)) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_one_add_dualNorm_pow_le_prod γ ξ) (sq_nonneg C)
        have hrpow2 : ‖g ξ‖ ^ (2 : ℝ) = ‖g ξ‖ ^ (2 : ℕ) := by norm_cast
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          ← ENNReal.ofReal_mul (sq_nonneg C)]
        exact ENNReal.ofReal_le_ofReal (by simpa [hrpow2] using hsq_bd)
      have hmeas_dom : Measurable (fun ξ : DualDomain γ ↦
          ENNReal.ofReal (∏ i : Fin d, (1 + (dualFactorFreq (γ i) (ξ i)) ^ 2)⁻¹)) :=
        ENNReal.measurable_ofReal.comp
          (Finset.measurable_prod _ fun i _ ↦
            (((measurable_dualFactorFreq (γ i)).comp (measurable_pi_apply i)).pow_const 2
              |>.const_add 1 |>.inv))
      refine lt_of_le_of_lt (lintegral_mono hdom) ?_
      rw [lintegral_const_mul (ENNReal.ofReal (C ^ 2)) hmeas_dom]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_inv_prod_lt_top γ)
    exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
      hg_meas.aestronglyMeasurable).mpr (by simpa using hlt_int)
  have hmul := hF.1.integrable_mul hg_memLp
  refine hmul.congr (ae_of_all _ fun ξ ↦ ?_)
  have hne : (sobolevWeight s (dualFreq γ ξ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s (dualFreq γ ξ)).ne'
  simp only [Pi.mul_apply, g]
  calc
    (sobolevWeight s (dualFreq γ ξ) : ℂ) * (F : DualDomain γ → ℂ) ξ *
        (((sobolevWeight s (dualFreq γ ξ) : ℂ)⁻¹) * ψ.toFun ξ)
      = ((sobolevWeight s (dualFreq γ ξ) : ℂ) * ((sobolevWeight s (dualFreq γ ξ) : ℂ)⁻¹)) *
          ((F : DualDomain γ → ℂ) ξ * ψ.toFun ξ) := by ring
    _ = (F : DualDomain γ → ℂ) ξ * ψ.toFun ξ := by
        rw [mul_inv_cancel₀ hne, one_mul]

/-- Vector-valued ambient `H^s(Γ; V)` space for a real normed space `V`, requiring strong
measurability of `toFun` on `PrimalDomain γ` and componentwise `H^s(Γ; ℝ)` spectral regularity
under every continuous linear functional `φ : V →L[ℝ] ℝ` via `L²` membership (`0 ≤ s`) and
distributional Parseval duality against continuous dual Schwartz test functions. -/
structure VectorHSpace.{u} {d : ℕ} (γ : Fin d → FactorSpec) (s : ℝ)
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type u where
  /-- Pointwise function representative on `PrimalDomain γ`. -/
  toFun : PrimalDomain γ → V
  /-- Strong measurability of `toFun` with respect to `primalMeasure γ`. -/
  aestronglyMeasurable' : AEStronglyMeasurable toFun (primalMeasure γ)
  /-- Componentwise `H^s(Γ; ℝ)` regularity under every continuous linear functional on `V`,
  tying `toFun` back to its spectral representative `F : RealHSpace γ s`. -/
  coordMem' : ∀ φ : V →L[ℝ] ℝ, ∃ F : RealHSpace γ s,
    (0 ≤ s → MemLp (fun x ↦ (φ (toFun x) : ℂ)) 2 (primalMeasure γ)) ∧
    ∀ ψ : DualSchwartz γ, Continuous ψ.toFun →
      Integrable (fun x ↦ (φ (toFun x) : ℂ) *
        ((fourierNormFactor γ : ℂ) * ∫ ξ, ψ.toFun ξ * productChar γ ξ x ∂dualMeasure γ))
        (primalMeasure γ) ∧
      ∫ x, (φ (toFun x) : ℂ) *
        ((fourierNormFactor γ : ℂ) * ∫ ξ, ψ.toFun ξ * productChar γ ξ x ∂dualMeasure γ)
        ∂primalMeasure γ =
        ∫ ξ, F.1 ξ * ψ.toFun ξ ∂dualMeasure γ

instance instZeroVectorHSpace {d : ℕ} (γ : Fin d → FactorSpec) (s : ℝ)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Zero (VectorHSpace γ s V) where
  zero :=
    { toFun := 0
      aestronglyMeasurable' := aestronglyMeasurable_zero
      coordMem' := fun _ ↦
        ⟨⟨0, (HSubmodule γ s).zero_mem, isRealSymmetric_zero γ⟩,
          fun _ ↦ by simp,
          fun ψ _ ↦ by
            have hrhs : ∫ ξ : DualDomain γ, ((0 : SpectralClass γ) : DualDomain γ → ℂ) ξ *
                ψ.toFun ξ ∂dualMeasure γ = 0 := by
              have h0 : (fun ξ : DualDomain γ ↦
                  ((0 : SpectralClass γ) : DualDomain γ → ℂ) ξ * ψ.toFun ξ) =ᵐ[dualMeasure γ]
                  0 := by
                filter_upwards [spectralClass_zero_ae γ] with ξ hξ
                rw [hξ, Pi.zero_apply, zero_mul]
              rw [integral_congr_ae h0]
              simp
            exact ⟨by simp, by simp [hrhs]⟩⟩ }

instance instAddVectorHSpace {d : ℕ} (γ : Fin d → FactorSpec) (s : ℝ)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Add (VectorHSpace γ s V) where
  add u v :=
    { toFun := u.toFun + v.toFun
      aestronglyMeasurable' := u.aestronglyMeasurable'.add v.aestronglyMeasurable'
      coordMem' := fun φ ↦ by
        obtain ⟨F₁, hF₁_lp, hF₁_duality⟩ := u.coordMem' φ
        obtain ⟨F₂, hF₂_lp, hF₂_duality⟩ := v.coordMem' φ
        refine ⟨⟨F₁.1 + F₂.1, (HSubmodule γ s).add_mem F₁.2.1 F₂.2.1,
          isRealSymmetric_add F₁.2.2 F₂.2.2⟩, ?_, fun ψ hψ ↦ ?_⟩
        · intro hs
          have heq : (fun x ↦ (φ ((u.toFun + v.toFun) x) : ℂ)) =
              (fun x ↦ (φ (u.toFun x) : ℂ)) + fun x ↦ (φ (v.toFun x) : ℂ) := by
            funext x; simp [Pi.add_apply, map_add]
          rw [heq]
          exact (hF₁_lp hs).add (hF₂_lp hs)
        · obtain ⟨hint₁, heq₁⟩ := hF₁_duality ψ hψ
          obtain ⟨hint₂, heq₂⟩ := hF₂_duality ψ hψ
          set K : PrimalDomain γ → ℂ := fun x ↦
            (fourierNormFactor γ : ℂ) * ∫ ξ, ψ.toFun ξ * productChar γ ξ x ∂dualMeasure γ
          have hlhs_eq : (fun x ↦ (φ ((u.toFun + v.toFun) x) : ℂ) * K x) =
              (fun x ↦ (φ (u.toFun x) : ℂ) * K x) + fun x ↦ (φ (v.toFun x) : ℂ) * K x := by
            funext x; simp [Pi.add_apply, map_add, add_mul]
          refine ⟨by rw [hlhs_eq]; exact hint₁.add hint₂, ?_⟩
          have hlhs_int : ∫ x, (φ ((u.toFun + v.toFun) x) : ℂ) * K x ∂primalMeasure γ =
              ∫ x, (φ (u.toFun x) : ℂ) * K x ∂primalMeasure γ +
                ∫ x, (φ (v.toFun x) : ℂ) * K x ∂primalMeasure γ := by
            rw [hlhs_eq]
            exact integral_add hint₁ hint₂
          rw [hlhs_int, heq₁, heq₂]
          have hintR₁ := DualSchwartz.integrable_mul_of_memHSubmodule γ F₁.2.1 ψ hψ
          have hintR₂ := DualSchwartz.integrable_mul_of_memHSubmodule γ F₂.2.1 ψ hψ
          have hrhs_ae : (fun ξ ↦ ((F₁.1 + F₂.1 : SpectralClass γ) : DualDomain γ → ℂ) ξ *
              ψ.toFun ξ) =ᵐ[dualMeasure γ]
              fun ξ ↦ F₁.1 ξ * ψ.toFun ξ + F₂.1 ξ * ψ.toFun ξ := by
            filter_upwards [AEEqFun.coeFn_add F₁.1 F₂.1] with ξ hξ
            simp [hξ, add_mul]
          change _ = ∫ ξ, ((F₁.1 + F₂.1 : SpectralClass γ) : DualDomain γ → ℂ) ξ *
              ψ.toFun ξ ∂dualMeasure γ
          rw [integral_congr_ae hrhs_ae, integral_add hintR₁ hintR₂] }

instance instNegVectorHSpace {d : ℕ} (γ : Fin d → FactorSpec) (s : ℝ)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Neg (VectorHSpace γ s V) where
  neg u :=
    { toFun := -u.toFun
      aestronglyMeasurable' := u.aestronglyMeasurable'.neg
      coordMem' := fun φ ↦ by
        obtain ⟨F, hF_lp, hF_duality⟩ := u.coordMem' φ
        refine ⟨⟨-F.1, (HSubmodule γ s).neg_mem F.2.1, isRealSymmetric_neg F.2.2⟩,
          fun hs ↦ ?_, fun ψ hψ ↦ ?_⟩
        · have heq : (fun x ↦ (φ ((-u.toFun) x) : ℂ)) = -fun x ↦ (φ (u.toFun x) : ℂ) := by
            funext x; simp [map_neg]
          rw [heq]
          exact (hF_lp hs).neg
        · obtain ⟨hint, heq⟩ := hF_duality ψ hψ
          set K : PrimalDomain γ → ℂ := fun x ↦
            (fourierNormFactor γ : ℂ) * ∫ ξ, ψ.toFun ξ * productChar γ ξ x ∂dualMeasure γ
          have hlhs_eq : (fun x ↦ (φ ((-u.toFun) x) : ℂ) * K x) =
              fun x ↦ -((φ (u.toFun x) : ℂ) * K x) := by
            funext x; simp [map_neg]
          refine ⟨by rw [hlhs_eq]; exact hint.neg, ?_⟩
          have hrhs_ae : (fun ξ ↦ ((-F.1 : SpectralClass γ) : DualDomain γ → ℂ) ξ * ψ.toFun ξ) =ᵐ[
              dualMeasure γ] fun ξ ↦ -(F.1 ξ * ψ.toFun ξ) := by
            filter_upwards [AEEqFun.coeFn_neg F.1] with ξ hξ
            simp [hξ]
          change ∫ x, (φ ((-u.toFun) x) : ℂ) * K x ∂primalMeasure γ =
            ∫ ξ, ((-F.1 : SpectralClass γ) : DualDomain γ → ℂ) ξ * ψ.toFun ξ ∂dualMeasure γ
          rw [hlhs_eq, integral_neg, heq, integral_congr_ae hrhs_ae, integral_neg] }

instance instSMulRealVectorHSpace {d : ℕ} (γ : Fin d → FactorSpec) (s : ℝ)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SMul ℝ (VectorHSpace γ s V) where
  smul c u :=
    { toFun := c • u.toFun
      aestronglyMeasurable' := u.aestronglyMeasurable'.const_smul c
      coordMem' := fun φ ↦ by
        obtain ⟨F, hF_lp, hF_duality⟩ := u.coordMem' φ
        refine ⟨⟨(c : ℂ) • F.1, (HSubmodule γ s).smul_mem (c : ℂ) F.2.1,
          isRealSymmetric_smul c F.2.2⟩,
          fun hs ↦ ?_, fun ψ hψ ↦ ?_⟩
        · have heq : (fun x ↦ (φ ((c • u.toFun) x) : ℂ)) =
              (c : ℂ) • fun x ↦ (φ (u.toFun x) : ℂ) := by
            funext x; simp [Pi.smul_apply, map_smul, smul_eq_mul]
          rw [heq]
          exact (hF_lp hs).const_smul (c : ℂ)
        · obtain ⟨hint, heq⟩ := hF_duality ψ hψ
          set K : PrimalDomain γ → ℂ := fun x ↦
            (fourierNormFactor γ : ℂ) * ∫ ξ, ψ.toFun ξ * productChar γ ξ x ∂dualMeasure γ
          have hlhs_eq : (fun x ↦ (φ ((c • u.toFun) x) : ℂ) * K x) =
              fun x ↦ (c : ℂ) * ((φ (u.toFun x) : ℂ) * K x) := by
            funext x; simp [Pi.smul_apply, map_smul, smul_eq_mul, mul_assoc]
          refine ⟨by rw [hlhs_eq]; exact hint.const_mul (c : ℂ), ?_⟩
          have hrhs_ae : (fun ξ ↦ (((c : ℂ) • F.1 : SpectralClass γ) : DualDomain γ → ℂ) ξ *
              ψ.toFun ξ) =ᵐ[dualMeasure γ] fun ξ ↦ (c : ℂ) * (F.1 ξ * ψ.toFun ξ) := by
            filter_upwards [AEEqFun.coeFn_smul (c : ℂ) F.1] with ξ hξ
            rw [hξ, Pi.smul_apply, smul_eq_mul, mul_assoc]
          change ∫ x, (φ ((c • u.toFun) x) : ℂ) * K x ∂primalMeasure γ =
            ∫ ξ, (((c : ℂ) • F.1 : SpectralClass γ) : DualDomain γ → ℂ) ξ * ψ.toFun ξ
              ∂dualMeasure γ
          rw [hlhs_eq, integral_const_mul, heq, integral_congr_ae hrhs_ae, integral_const_mul] }

@[simp] theorem VectorHSpace.zero_toFun {d : ℕ} {γ : Fin d → FactorSpec} {s : ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : PrimalDomain γ) :
    (0 : VectorHSpace γ s V).toFun x = 0 := rfl

@[simp] theorem VectorHSpace.add_toFun {d : ℕ} {γ : Fin d → FactorSpec} {s : ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u v : VectorHSpace γ s V) (x : PrimalDomain γ) :
    (u + v).toFun x = u.toFun x + v.toFun x := rfl

@[simp] theorem VectorHSpace.neg_toFun {d : ℕ} {γ : Fin d → FactorSpec} {s : ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : VectorHSpace γ s V) (x : PrimalDomain γ) :
    (-u).toFun x = -u.toFun x := rfl

@[simp] theorem VectorHSpace.smul_toFun {d : ℕ} {γ : Fin d → FactorSpec} {s : ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : ℝ) (u : VectorHSpace γ s V) (x : PrimalDomain γ) :
    (c • u).toFun x = c • u.toFun x := rfl

/-- Restriction Sobolev space `H^s(U; V)` on a subset `U ⊆ PrimalDomain γ`, consisting of maps
`u : U → V` (identifying ambient extensions agreeing pointwise on `U`) that extend globally to
`VectorHSpace γ s V`. -/
@[ext]
structure DomainHSpace.{u} {d : ℕ} (γ : Fin d → FactorSpec) (U : Set (PrimalDomain γ))
    (s : ℝ) (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type u where
  /-- Underlying function on `U`. -/
  toFun : U → V
  /-- Existence of an ambient `H^s(Γ; V)` extension agreeing with `toFun` on `U`. -/
  exists_ext' : ∃ W : VectorHSpace γ s V, ∀ x : U, W.toFun x = toFun x

instance instZeroDomainHSpace {d : ℕ} (γ : Fin d → FactorSpec) (U : Set (PrimalDomain γ))
    (s : ℝ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Zero (DomainHSpace γ U s V) where
  zero := ⟨0, ⟨0, fun _ ↦ rfl⟩⟩

instance instAddDomainHSpace {d : ℕ} (γ : Fin d → FactorSpec) (U : Set (PrimalDomain γ))
    (s : ℝ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Add (DomainHSpace γ U s V) where
  add u v :=
    ⟨u.toFun + v.toFun,
      let ⟨W₁, h₁⟩ := u.exists_ext'
      let ⟨W₂, h₂⟩ := v.exists_ext'
      ⟨W₁ + W₂, fun x ↦ by simp [h₁ x, h₂ x]⟩⟩

instance instNegDomainHSpace {d : ℕ} (γ : Fin d → FactorSpec) (U : Set (PrimalDomain γ))
    (s : ℝ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Neg (DomainHSpace γ U s V) where
  neg u :=
    ⟨-u.toFun,
      let ⟨W, h⟩ := u.exists_ext'
      ⟨-W, fun x ↦ by simp [h x]⟩⟩

instance instSMulRealDomainHSpace {d : ℕ} (γ : Fin d → FactorSpec) (U : Set (PrimalDomain γ))
    (s : ℝ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SMul ℝ (DomainHSpace γ U s V) where
  smul c u :=
    ⟨c • u.toFun,
      let ⟨W, h⟩ := u.exists_ext'
      ⟨c • W, fun x ↦ by simp [h x]⟩⟩

/-- Trace-zero Sobolev space `₀H^s(U; V)` on `U ⊆ PrimalDomain γ` consisting of maps `u : U → V`
admitting a continuous ambient `H^s(Γ; V)` extension vanishing on a prescribed boundary set `S₀`. -/
@[ext]
structure DomainHZeroSpace.{u} {d : ℕ} (γ : Fin d → FactorSpec)
    (U S₀ : Set (PrimalDomain γ)) (s : ℝ)
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type u where
  /-- Underlying function on `U`. -/
  toFun : U → V
  /-- Existence of a continuous ambient `H^s(Γ; V)` extension agreeing with `toFun` on `U`
  and vanishing on `S₀`. -/
  exists_zero_ext' : ∃ W : VectorHSpace γ s V,
    Continuous W.toFun ∧ (∀ x : U, W.toFun x = toFun x) ∧ ∀ x ∈ S₀, W.toFun x = 0

instance instZeroDomainHZeroSpace {d : ℕ} (γ : Fin d → FactorSpec)
    (U S₀ : Set (PrimalDomain γ)) (s : ℝ)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Zero (DomainHZeroSpace γ U S₀ s V) where
  zero := ⟨0, ⟨0, continuous_const, fun _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

instance instAddDomainHZeroSpace {d : ℕ} (γ : Fin d → FactorSpec)
    (U S₀ : Set (PrimalDomain γ)) (s : ℝ)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Add (DomainHZeroSpace γ U S₀ s V) where
  add u v :=
    ⟨u.toFun + v.toFun,
      let ⟨W₁, hc₁, hU₁, hS₁⟩ := u.exists_zero_ext'
      let ⟨W₂, hc₂, hU₂, hS₂⟩ := v.exists_zero_ext'
      ⟨W₁ + W₂, hc₁.add hc₂,
        fun x ↦ by simp [hU₁ x, hU₂ x],
        fun x hx ↦ by simp [hS₁ x hx, hS₂ x hx]⟩⟩

instance instNegDomainHZeroSpace {d : ℕ} (γ : Fin d → FactorSpec)
    (U S₀ : Set (PrimalDomain γ)) (s : ℝ)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Neg (DomainHZeroSpace γ U S₀ s V) where
  neg u :=
    ⟨-u.toFun,
      let ⟨W, hc, hU, hS⟩ := u.exists_zero_ext'
      ⟨-W, hc.neg,
        fun x ↦ by simp [hU x],
        fun x hx ↦ by simp [hS x hx]⟩⟩

instance instSMulRealDomainHZeroSpace {d : ℕ} (γ : Fin d → FactorSpec)
    (U S₀ : Set (PrimalDomain γ)) (s : ℝ)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SMul ℝ (DomainHZeroSpace γ U S₀ s V) where
  smul c u :=
    ⟨c • u.toFun,
      let ⟨W, hc, hU, hS⟩ := u.exists_zero_ext'
      ⟨c • W, hc.const_smul c,
        fun x ↦ by simp [hU x],
        fun x hx ↦ by simp [hS x hx]⟩⟩

/-- Canonical forgetful inclusion `₀H^s(U; V) → H^s(U; V)`. -/
def DomainHZeroSpace.toDomainHSpace {d : ℕ} {γ : Fin d → FactorSpec}
    {U S₀ : Set (PrimalDomain γ)} {s : ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : DomainHZeroSpace γ U S₀ s V) : DomainHSpace γ U s V where
  toFun := u.toFun
  exists_ext' :=
    let ⟨W, _, hU, _⟩ := u.exists_zero_ext'
    ⟨W, hU⟩

theorem DomainHZeroSpace.toDomainHSpace_injective {d : ℕ} {γ : Fin d → FactorSpec}
    {U S₀ : Set (PrimalDomain γ)} {s : ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Function.Injective (@DomainHZeroSpace.toDomainHSpace d γ U S₀ s V _ _) := by
  intro u v huv
  ext x
  exact congrFun (congrArg DomainHSpace.toFun huv) x

/-- Every `u ∈ DomainHZeroSpace γ U S₀ s V` tends to `0` along `U` at every boundary point
`x₀ ∈ S₀`. -/
theorem DomainHZeroSpace.tendsto_zero_of_mem_boundary {d : ℕ} {γ : Fin d → FactorSpec}
    {U S₀ : Set (PrimalDomain γ)} {s : ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : DomainHZeroSpace γ U S₀ s V) {x₀ : PrimalDomain γ} (hx₀ : x₀ ∈ S₀) :
    Tendsto u.toFun (comap (Subtype.val : U → PrimalDomain γ) (𝓝 x₀)) (𝓝 0) := by
  obtain ⟨W, hcont, hU, hS⟩ := u.exists_zero_ext'
  have hW : Tendsto (W.toFun ∘ (Subtype.val : U → PrimalDomain γ))
      (comap (Subtype.val : U → PrimalDomain γ) (𝓝 x₀)) (𝓝 (W.toFun x₀)) :=
    (hcont.tendsto x₀).comp tendsto_comap
  rw [hS x₀ hx₀] at hW
  refine hW.congr fun x ↦ hU x

/-- No function `f : U → V` tending to a nonzero limit at `x₀ ∈ S₀ ∩ closure U` can belong to
`DomainHZeroSpace γ U S₀ s V` (even if `S₀` has measure zero). -/
theorem DomainHZeroSpace.not_mem_of_tendsto_ne_zero {d : ℕ} {γ : Fin d → FactorSpec}
    {U S₀ : Set (PrimalDomain γ)} {s : ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : U → V} {x₀ : PrimalDomain γ} (hx₀ : x₀ ∈ S₀) (hclos : x₀ ∈ closure U)
    {y : V} (hy : y ≠ 0)
    (hf : Tendsto f (comap (Subtype.val : U → PrimalDomain γ) (𝓝 x₀)) (𝓝 y)) :
    ¬ ∃ u : DomainHZeroSpace γ U S₀ s V, u.toFun = f := by
  rintro ⟨u, rfl⟩
  have : NeBot (comap (Subtype.val : U → PrimalDomain γ) (𝓝 x₀)) := by
    rwa [← mem_closure_iff_comap_neBot]
  have h0 := u.tendsto_zero_of_mem_boundary hx₀
  exact hy (tendsto_nhds_unique hf h0)

/-- Non-collapse check: on the unit circle `AddCircle 1`, a nonzero mean-zero mode has
strictly positive finite `dotHMinusOneSeminorm`. -/
example :
    let γ : Fin 1 → FactorSpec := fun _ ↦ FactorSpec.torus 1 zero_lt_one
    ∃ F : SpectralClass γ, 0 < dotHMinusOneSeminorm γ F ∧ MemDotHMinusOne γ F := by
  intro γ
  let ξ₁ : DualDomain γ := fun _ ↦ (1 : ℤ)
  let f : DualDomain γ → ℂ := Set.indicator {ξ₁} fun _ ↦ (1 : ℂ)
  have hf_meas : AEStronglyMeasurable f (dualMeasure γ) :=
    (measurable_const.indicator (measurableSet_singleton ξ₁)).aestronglyMeasurable
  let F : SpectralClass γ := AEEqFun.mk f hf_meas
  have hsingle : ∀ ξ : DualDomain γ, dualMeasure γ {ξ} = 1 := by
    intro ξ
    have hsf : ∀ i : Fin 1, SigmaFinite (dualFactorMeasure (γ i)) := fun i ↦ by
      dsimp [γ, dualFactorMeasure]
      infer_instance
    rw [dualMeasure_def, @Measure.pi_singleton _ _ _ _ _ hsf]
    simp [γ, dualFactorMeasure_torus]
  have hF_eq : ∀ ξ : DualDomain γ, (F : DualDomain γ → ℂ) ξ = f ξ := by
    intro ξ
    by_contra hne
    have hae : ∀ᵐ y ∂dualMeasure γ, (F : DualDomain γ → ℂ) y = f y := AEEqFun.coeFn_mk f hf_meas
    rw [ae_iff] at hae
    have hle : dualMeasure γ {ξ} ≤ 0 := by
      rw [← hae]
      exact measure_mono fun y hy ↦ by rwa [mem_singleton_iff.mp hy]
    rw [hsingle ξ] at hle
    exact one_ne_zero (le_antisymm hle zero_le)
  have hξ₁_ne : ξ₁ ≠ 0 := fun h ↦ one_ne_zero (show (1 : ℤ) = 0 from congrFun h 0)
  have hF0 : (F : DualDomain γ → ℂ) 0 = 0 := by
    rw [hF_eq 0]
    simp [f, hξ₁_ne.symm]
  have hnorm_ξ₁ : dualNorm γ ξ₁ = 1 := by
    rw [dualNorm_def, PiLp.norm_eq_of_nat 2 (by norm_num)]
    simp [γ, ξ₁, dualFreq_apply, dualFactorFreq]
  have hfreq_ne : dualFreq γ ξ₁ ≠ 0 := by
    intro h0
    have : dualNorm γ ξ₁ = 0 := by simp [dualNorm_def, h0]
    linarith [hnorm_ξ₁]
  have hval : dotHMinusOneSeminorm γ F = 1 := by
    rw [dotHMinusOneSeminorm_def, ite_eq_right_iff.mpr (fun h ↦ absurd hF0 h.2)]
    set μ₁ := (dualMeasure γ).restrict {ξ | dualFreq γ ξ ≠ 0}
    set g : DualDomain γ → ℂ := fun ξ ↦ ((dualNorm γ ξ)⁻¹ : ℂ) * F ξ
    have hg_eq : g = Set.indicator {ξ₁} (fun _ ↦ (1 : ℂ)) := by
      funext ξ
      by_cases hξ : ξ = ξ₁
      · subst hξ
        simp [g, hF_eq, f, hnorm_ξ₁]
      · simp [g, hF_eq, f, hξ]
    rw [hg_eq, eLpNorm_indicator_const (measurableSet_singleton ξ₁).nullMeasurableSet
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
    have hμ₁ : μ₁ {ξ₁} = 1 := by
      rw [Measure.restrict_apply (measurableSet_singleton ξ₁),
        Set.singleton_inter_of_mem hfreq_ne, hsingle ξ₁]
    simp [hμ₁]
  exact ⟨F, by simp [hval], by simp [MemDotHMinusOne, hval]⟩

/-- Non-collapse check: on `ℝ`, the constant function `1` on `U = {x | x ≠ 0}` is excluded
from `DomainHZeroSpace γ U {0} s ℝ` despite `{0}` being disjoint from `U` and of measure zero. -/
example (s : ℝ) :
    let γ : Fin 1 → FactorSpec := fun _ ↦ FactorSpec.real
    let U : Set (PrimalDomain γ) := {x | x ≠ 0}
    ¬ ∃ u : DomainHZeroSpace γ U {0} s ℝ, u.toFun = fun _ ↦ 1 := by
  intro γ U
  have hclos : (0 : PrimalDomain γ) ∈ closure U := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let x : PrimalDomain γ := WithLp.toLp 2 (fun _ : Fin 1 ↦ (ε / 2 : ℝ))
    have hx_ne : x ≠ 0 := by
      intro hx0
      have h0 : (ε / 2 : ℝ) = 0 := congrFun (congrArg WithLp.ofLp hx0) 0
      linarith
    have hdist : dist (0 : PrimalDomain γ) x < ε := by
      rw [dist_zero_left, PiLp.norm_eq_of_nat 2 (by norm_num)]
      have hx0 : ‖x.ofLp 0‖ = ε / 2 := by
        change ‖ε / 2‖ = ε / 2
        rw [Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      rw [Fin.sum_univ_one, hx0, Nat.cast_ofNat, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (half_pos hε).le]
      exact half_lt_self hε
    exact ⟨x, hx_ne, hdist⟩
  exact DomainHZeroSpace.not_mem_of_tendsto_ne_zero (mem_singleton 0) hclos one_ne_zero
    tendsto_const_nhds

end PaperLib.EuclideanTorusProduct
