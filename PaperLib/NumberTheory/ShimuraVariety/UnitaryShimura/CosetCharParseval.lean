/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourier-Dirichlet Transforms and Invertible-Residue Character Parseval Identities

For a positive modulus `cond`, the finite abelian group `(ZMod cond)ˣ` carries a dual group
of complex Dirichlet characters `DirichletCharacter ℂ cond` of cardinality `φ(cond)`. Given a
real-valued weight `w : (ZMod cond)ˣ → ℝ`, its conjugate Fourier-Dirichlet character transform is
`unitCharTransform w χ = ∑ u, (w u : ℂ) * star (χ u)`.

This module develops character orthogonality on `(ZMod cond)ˣ`, the full-group Plancherel-Parseval
identity, the spectral variance identity separating the principal mode `χ = 1` from the
non-principal spectrum `nonPrincipalCharEnergy w`, the zero-mean projection `zeroMeanShift w`,
sharpness of the zero-mean hypothesis, and explicit dipole realizations `unitDipoleWeight`
at concrete moduli `3`, `4`, `5`, and `8`.

## Main declarations

* `unitCharTransform`: conjugate Fourier-Dirichlet transform of `w : (ZMod cond)ˣ → ℝ`.
* `nonPrincipalCharEnergy`: non-principal character spectral energy over `χ ≠ 1`.
* `zeroMeanShift`: orthogonal projection subtracting the uniform group mean of `w`.
* `unitDipoleWeight`: signed indicator `δ_{u₀} - δ_{u₁}` on `(ZMod cond)ˣ`.
* `sum_star_char_mul_char_eq`: character orthogonality `∑ χ, star (χ u) * χ v = φ(cond) δ_{u,v}`.
* `sum_unit_star_char_of_ne_one`: vanishing sum `∑ u, star (χ u) = 0` for `χ ≠ 1`.
* `unitCharTransform_one_right`, `unitCharTransform_zero_left`: scoped simp evaluations.
* `full_parseval_unitCharTransform`: full-group Parseval identity over all `χ`.
* `nonPrincipalCharEnergy_eq_sub_sq`: exact variance formula `φ(cond) ∑ w(u)² - (∑ w(u))²`.
* `nonPrincipal_char_parseval_of_zero_sum`: exact non-principal Parseval identity for zero-mean real
  weights.
* `zeroMeanShift_zero`, `zeroMeanShift_properties`: zero-mean projection invariance.
* `nonPrincipalCharEnergy_iff_sum_zero`, `strict_gap_const_one`: necessity and sharpness of
  the zero-mean condition.
* `unitDipoleWeight_self`, `nonPrincipalCharEnergy_dipole`, `concrete_moduli_dipole_parseval`:
  dipole Parseval energy and explicit evaluations at moduli `3`, `4`, `5`, and `8`.
-/

public section

open Finset Complex
open scoped BigOperators Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CosetCharParseval

/-! ### 1. Transform, Spectral Energy, Zero-Mean Projection, and Residue Dipoles -/

/-- Conjugate Fourier-Dirichlet character transform of a real weight `w : (ZMod cond)ˣ → ℝ` at a
complex Dirichlet character `χ` modulo `cond`. -/
@[expose] noncomputable def unitCharTransform {cond : ℕ} [NeZero cond] (w : (ZMod cond)ˣ → ℝ)
    (χ : DirichletCharacter ℂ cond) : ℂ :=
  ∑ u : (ZMod cond)ˣ, (w u : ℂ) * star (χ (u : ZMod cond))

/-- Total squared norm of `unitCharTransform w χ` summed over all non-principal complex Dirichlet
characters `χ ≠ 1` modulo `cond`. -/
@[expose] noncomputable def nonPrincipalCharEnergy {cond : ℕ} [NeZero cond]
    (w : (ZMod cond)ˣ → ℝ) : ℝ :=
  ∑ χ ∈ @Finset.filter (DirichletCharacter ℂ cond) (· ≠ 1) (Classical.decPred _) Finset.univ,
    ‖unitCharTransform w χ‖ ^ 2

/-- Zero-mean projection of `w : (ZMod cond)ˣ → ℝ` obtained by subtracting the arithmetic mean of
`w` over `(ZMod cond)ˣ`. -/
@[expose] noncomputable def zeroMeanShift {cond : ℕ} [NeZero cond]
    (w : (ZMod cond)ˣ → ℝ) (u : (ZMod cond)ˣ) : ℝ :=
  w u - (∑ v : (ZMod cond)ˣ, w v) / (Fintype.card (ZMod cond)ˣ : ℝ)

/-- Signed dipole weight taking `+1` at `u₀`, `-1` at `u₁` (when `u₀ ≠ u₁`), and `0`
elsewhere on `(ZMod cond)ˣ`. -/
@[expose] def unitDipoleWeight {cond : ℕ} (u₀ u₁ : (ZMod cond)ˣ) (u : (ZMod cond)ˣ) : ℝ :=
  (if u = u₀ then 1 else 0) - (if u = u₁ then 1 else 0)

/-! ### 2. Roots of Unity and Dual Orthogonality on `(ZMod cond)ˣ` -/

private theorem hasEnoughRootsOfUnity_exp {cond : ℕ} :
    HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod cond)ˣ) := by
  have hne : Monoid.exponent (ZMod cond)ˣ ≠ 0 := Monoid.exponent_ne_zero_of_finite
  exact ⟨⟨Complex.exp (2 * Real.pi * Complex.I / Monoid.exponent (ZMod cond)ˣ),
    Complex.isPrimitiveRoot_exp (Monoid.exponent (ZMod cond)ˣ) hne⟩,
    rootsOfUnity.isCyclic ℂ (Monoid.exponent (ZMod cond)ˣ)⟩

private theorem star_char_unit_mul_eq {cond : ℕ}
    (χ : DirichletCharacter ℂ cond) (u v : (ZMod cond)ˣ) :
    star (χ (u : ZMod cond)) * χ (v : ZMod cond) =
      χ (((u⁻¹ * v : (ZMod cond)ˣ) : ZMod cond)) := by
  have hmul : χ ((u⁻¹ : (ZMod cond)ˣ) : ZMod cond) * χ (u : ZMod cond) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hne : χ (u : ZMod cond) ≠ 0 := right_ne_zero_of_mul_eq_one hmul
  have hinv : (χ (u : ZMod cond))⁻¹ = χ ((u⁻¹ : (ZMod cond)ˣ) : ZMod cond) := by
    calc
      (χ (u : ZMod cond))⁻¹ = 1 * (χ (u : ZMod cond))⁻¹ := (one_mul _).symm
      _ = (χ ((u⁻¹ : (ZMod cond)ˣ) : ZMod cond) * χ (u : ZMod cond)) *
            (χ (u : ZMod cond))⁻¹ := by rw [hmul]
      _ = χ ((u⁻¹ : (ZMod cond)ˣ) : ZMod cond) *
            (χ (u : ZMod cond) * (χ (u : ZMod cond))⁻¹) := by rw [mul_assoc]
      _ = χ ((u⁻¹ : (ZMod cond)ˣ) : ZMod cond) := by rw [mul_inv_cancel₀ hne, mul_one]
  rw [MulChar.star_apply', MulChar.inv_apply_eq_inv', hinv, ← map_mul, ← Units.val_mul]

/-- Dual character orthogonality on `(ZMod cond)ˣ`: summing `star (χ u) * χ v` over all complex
Dirichlet characters modulo `cond` yields `|(ZMod cond)ˣ|` on the diagonal `u = v` and `0` off
the diagonal. -/
theorem sum_star_char_mul_char_eq {cond : ℕ} [NeZero cond] (u v : (ZMod cond)ˣ) :
    ∑ χ : DirichletCharacter ℂ cond, star (χ (u : ZMod cond)) * χ (v : ZMod cond) =
      if u = v then (Fintype.card (ZMod cond)ˣ : ℂ) else 0 := by
  have hroots : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod cond)ˣ) :=
    hasEnoughRootsOfUnity_exp
  have hcongr :
      ∑ χ : DirichletCharacter ℂ cond, star (χ (u : ZMod cond)) * χ (v : ZMod cond) =
        ∑ χ : DirichletCharacter ℂ cond, χ (((u⁻¹ * v : (ZMod cond)ˣ) : ZMod cond)) := by
    refine Finset.sum_congr rfl ?_
    intro χ _
    exact star_char_unit_mul_eq χ u v
  rw [hcongr, DirichletCharacter.sum_characters_eq ℂ (((u⁻¹ * v : (ZMod cond)ˣ) : ZMod cond))]
  have heq : (((u⁻¹ * v : (ZMod cond)ˣ) : ZMod cond) = 1) ↔ u = v := by
    calc
      (((u⁻¹ * v : (ZMod cond)ˣ) : ZMod cond) = 1) ↔
          ((u⁻¹ * v : (ZMod cond)ˣ) : ZMod cond) = ((1 : (ZMod cond)ˣ) : ZMod cond) := Iff.rfl
      _ ↔ u⁻¹ * v = 1 := Units.ext_iff.symm
      _ ↔ u = v := by rw [inv_mul_eq_one, eq_comm]
  have hcard : (cond.totient : ℂ) = (Fintype.card (ZMod cond)ˣ : ℂ) := by
    rw [ZMod.card_units_eq_totient]
  by_cases huv : u = v
  · rw [ite_eq_left (heq.mpr huv), ite_eq_left huv, hcard]
  · rw [ite_eq_right (mt heq.mp huv), ite_eq_right huv]

/-- For every non-principal complex Dirichlet character `χ ≠ 1` modulo `cond`, the sum of
`star (χ u)` over `u : (ZMod cond)ˣ` vanishes. -/
theorem sum_unit_star_char_of_ne_one {cond : ℕ} [NeZero cond]
    {χ : DirichletCharacter ℂ cond} (hχ : χ ≠ 1) :
    ∑ u : (ZMod cond)ˣ, star (χ (u : ZMod cond)) = 0 := by
  obtain ⟨u₀, hu₀⟩ := MulChar.ne_one_iff.mp hχ
  have hstar_ne : star (χ (u₀ : ZMod cond)) ≠ 1 := by
    intro hs
    apply hu₀
    have hss : star (star (χ (u₀ : ZMod cond))) = star (1 : ℂ) := congrArg star hs
    simpa only [star_star, star_one] using hss
  have hshift :
      star (χ (u₀ : ZMod cond)) * ∑ u : (ZMod cond)ˣ, star (χ (u : ZMod cond)) =
        ∑ u : (ZMod cond)ˣ, star (χ (u : ZMod cond)) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_bijective (fun u : (ZMod cond)ˣ ↦ u₀ * u)
      (Group.mulLeft_bijective u₀) _ _ ?_
    intro u
    rw [Units.val_mul, map_mul, star_mul']
  have hsub :
      (star (χ (u₀ : ZMod cond)) - 1) * ∑ u : (ZMod cond)ˣ, star (χ (u : ZMod cond)) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  rcases mul_eq_zero.mp hsub with hzero | hsum
  · exact absurd (sub_eq_zero.mp hzero) hstar_ne
  · exact hsum

/-- Evaluating `unitCharTransform w` at the principal character `1` recovers the complexified sum
of the weights over `(ZMod cond)ˣ`. -/
@[scoped simp]
theorem unitCharTransform_one_right {cond : ℕ} [NeZero cond] (w : (ZMod cond)ˣ → ℝ) :
    unitCharTransform w 1 = ∑ u : (ZMod cond)ˣ, (w u : ℂ) := by
  unfold unitCharTransform
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [MulChar.one_apply_coe, star_one, mul_one]

/-- The Fourier-Dirichlet transform of the identically zero weight vanishes at every character. -/
@[scoped simp]
theorem unitCharTransform_zero_left {cond : ℕ} [NeZero cond] (χ : DirichletCharacter ℂ cond) :
    unitCharTransform (0 : (ZMod cond)ˣ → ℝ) χ = 0 := by
  unfold unitCharTransform
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]

/-! ### 3. Full-Group Parseval Identity and Non-Principal Variance Formula -/

private theorem ofReal_norm_sq_eq_mul_star (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq]
  exact (Complex.mul_conj z).symm

private theorem star_unitCharTransform {cond : ℕ} [NeZero cond] (w : (ZMod cond)ˣ → ℝ)
    (χ : DirichletCharacter ℂ cond) :
    star (unitCharTransform w χ) = ∑ v : (ZMod cond)ˣ, (w v : ℂ) * χ (v : ZMod cond) := by
  unfold unitCharTransform
  rw [star_sum]
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [star_mul', star_star]
  have hreal : star ((w v : ℝ) : ℂ) = (w v : ℂ) := Complex.conj_ofReal (w v)
  rw [hreal, mul_comm]

private theorem norm_sq_unitCharTransform_one {cond : ℕ} [NeZero cond] (w : (ZMod cond)ˣ → ℝ) :
    ‖unitCharTransform w 1‖ ^ 2 = (∑ u : (ZMod cond)ˣ, w u) ^ 2 := by
  rw [unitCharTransform_one_right, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

private theorem sum_univ_eq_one_add_filter_ne_one {cond : ℕ}
    (f : DirichletCharacter ℂ cond → ℝ) :
    ∑ χ : DirichletCharacter ℂ cond, f χ =
      f 1 + ∑ χ ∈ @Finset.filter (DirichletCharacter ℂ cond) (· ≠ 1)
        (Classical.decPred _) Finset.univ, f χ := by
  have hsplit :
      (∑ χ ∈ @Finset.filter (DirichletCharacter ℂ cond) (· ≠ 1)
          (Classical.decPred _) Finset.univ, f χ) +
        (∑ χ ∈ @Finset.filter (DirichletCharacter ℂ cond) (fun χ ↦ ¬(χ ≠ 1))
          (Classical.decPred _) Finset.univ, f χ) =
        ∑ χ : DirichletCharacter ℂ cond, f χ :=
    @Finset.sum_filter_add_sum_filter_not (DirichletCharacter ℂ cond) ℝ _
      Finset.univ (· ≠ 1) (Classical.decPred _) (Classical.decPred _) f
  have hsing :
      @Finset.filter (DirichletCharacter ℂ cond) (fun χ ↦ ¬(χ ≠ 1))
        (Classical.decPred _) Finset.univ = {(1 : DirichletCharacter ℂ cond)} := by
    ext χ
    rw [@Finset.mem_filter _ (fun ψ ↦ ¬(ψ ≠ 1)) (Classical.decPred _), Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, not_not]
  rw [hsing, Finset.sum_singleton] at hsplit
  linarith

/-- Full-group Plancherel-Parseval identity on `(ZMod cond)ˣ`: summing `‖unitCharTransform w χ‖²`
over all complex Dirichlet characters `χ` modulo `cond` (including `χ = 1`) equals
`|(ZMod cond)ˣ| * ∑ u, w(u)²`. -/
theorem full_parseval_unitCharTransform {cond : ℕ} [NeZero cond] (w : (ZMod cond)ˣ → ℝ) :
    ∑ χ : DirichletCharacter ℂ cond, ‖unitCharTransform w χ‖ ^ 2 =
      (Fintype.card (ZMod cond)ˣ : ℝ) * ∑ u : (ZMod cond)ˣ, (w u) ^ 2 := by
  apply Complex.ofReal_injective
  have hexpand :
      ∑ χ : DirichletCharacter ℂ cond, ((‖unitCharTransform w χ‖ ^ 2 : ℝ) : ℂ) =
        ∑ χ : DirichletCharacter ℂ cond,
          ∑ u : (ZMod cond)ˣ, ∑ v : (ZMod cond)ˣ,
            (w u : ℂ) * (w v : ℂ) * (star (χ (u : ZMod cond)) * χ (v : ZMod cond)) := by
    refine Finset.sum_congr rfl ?_
    intro χ _
    rw [ofReal_norm_sq_eq_mul_star, star_unitCharTransform]
    unfold unitCharTransform
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro u _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro v _
    ring
  have hinner :
      ∑ x : (ZMod cond)ˣ, ∑ y : DirichletCharacter ℂ cond, ∑ v : (ZMod cond)ˣ,
          (w x : ℂ) * (w v : ℂ) * (star (y (x : ZMod cond)) * y (v : ZMod cond)) =
        ∑ u : (ZMod cond)ˣ, (Fintype.card (ZMod cond)ˣ : ℂ) * (w u : ℂ) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro u _
    rw [Finset.sum_comm]
    have hv :
        ∑ v : (ZMod cond)ˣ, ∑ χ : DirichletCharacter ℂ cond,
            (w u : ℂ) * (w v : ℂ) * (star (χ (u : ZMod cond)) * χ (v : ZMod cond)) =
          ∑ v : (ZMod cond)ˣ,
            if u = v then (w u : ℂ) * (w v : ℂ) * (Fintype.card (ZMod cond)ˣ : ℂ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro v _
      rw [← Finset.mul_sum, sum_star_char_mul_char_eq]
      by_cases huv : u = v
      · rw [ite_eq_left huv, ite_eq_left huv]
      · rw [ite_eq_right huv, ite_eq_right huv, mul_zero]
    rw [hv, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ u)]
    ring
  rw [Complex.ofReal_sum, hexpand, Finset.sum_comm, hinner, ← Finset.mul_sum]
  push_cast
  rfl

/-- Exact spectral variance decomposition: for any real weight `w : (ZMod cond)ˣ → ℝ`, the
non-principal character energy equals `|(ZMod cond)ˣ| * ∑ u, w(u)² - (∑ u, w(u))²`. -/
theorem nonPrincipalCharEnergy_eq_sub_sq {cond : ℕ} [NeZero cond] (w : (ZMod cond)ˣ → ℝ) :
    nonPrincipalCharEnergy w =
      (Fintype.card (ZMod cond)ˣ : ℝ) * ∑ u : (ZMod cond)ˣ, (w u) ^ 2 -
        (∑ u : (ZMod cond)ˣ, w u) ^ 2 := by
  have hfull := full_parseval_unitCharTransform w
  rw [sum_univ_eq_one_add_filter_ne_one] at hfull
  change ‖unitCharTransform w 1‖ ^ 2 + nonPrincipalCharEnergy w =
    (Fintype.card (ZMod cond)ˣ : ℝ) * ∑ u : (ZMod cond)ˣ, (w u) ^ 2 at hfull
  rw [norm_sq_unitCharTransform_one] at hfull
  linarith

/-- Non-principal character Parseval identity for zero-mean real weights on `(ZMod cond)ˣ`. -/
theorem nonPrincipal_char_parseval_of_zero_sum
    {cond : ℕ} [NeZero cond] (w : (ZMod cond)ˣ → ℝ) (hw_zero : ∑ u : (ZMod cond)ˣ, w u = 0) :
    ∑ χ ∈ @Finset.filter (DirichletCharacter ℂ cond) (· ≠ 1) (Classical.decPred _) Finset.univ,
        ‖∑ u : (ZMod cond)ˣ, (w u : ℂ) * star (χ (u : ZMod cond))‖ ^ 2 =
      (Fintype.card (ZMod cond)ˣ : ℝ) * ∑ u : (ZMod cond)ˣ, (w u) ^ 2 := by
  change nonPrincipalCharEnergy w =
    (Fintype.card (ZMod cond)ˣ : ℝ) * ∑ u : (ZMod cond)ˣ, (w u) ^ 2
  rw [nonPrincipalCharEnergy_eq_sub_sq, hw_zero]
  ring

/-! ### 4. Zero-Mean Projection Invariance and Sharpness of `hw_zero` -/

/-- The zero-mean shift of the identically zero weight vanishes at every element. -/
@[scoped simp]
theorem zeroMeanShift_zero {cond : ℕ} [NeZero cond] (u : (ZMod cond)ˣ) :
    zeroMeanShift (0 : (ZMod cond)ˣ → ℝ) u = 0 := by
  unfold zeroMeanShift
  simp only [Pi.zero_apply, Finset.sum_const_zero, zero_div, sub_zero]

private theorem unitCharTransform_zeroMeanShift_of_ne_one {cond : ℕ} [NeZero cond]
    (w : (ZMod cond)ˣ → ℝ) {χ : DirichletCharacter ℂ cond} (hχ : χ ≠ 1) :
    unitCharTransform (zeroMeanShift w) χ = unitCharTransform w χ := by
  unfold unitCharTransform zeroMeanShift
  have hsub :
      ∑ u : (ZMod cond)ˣ,
          (((w u - (∑ v : (ZMod cond)ˣ, w v) / (Fintype.card (ZMod cond)ˣ : ℝ) : ℝ) : ℂ) *
            star (χ (u : ZMod cond))) =
        (∑ u : (ZMod cond)ˣ, (w u : ℂ) * star (χ (u : ZMod cond))) -
          (((∑ v : (ZMod cond)ˣ, w v) / (Fintype.card (ZMod cond)ˣ : ℝ) : ℝ) : ℂ) *
            ∑ u : (ZMod cond)ˣ, star (χ (u : ZMod cond)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro u _
    push_cast
    ring
  rw [hsub, sum_unit_star_char_of_ne_one hχ, mul_zero, sub_zero]

/-- Subtracting the uniform mean via `zeroMeanShift` produces a zero-mean weight, annihilates the
principal character mode `χ = 1`, and preserves `nonPrincipalCharEnergy`. -/
theorem zeroMeanShift_properties {cond : ℕ} [NeZero cond] (w : (ZMod cond)ˣ → ℝ) :
    ∑ u : (ZMod cond)ˣ, zeroMeanShift w u = 0 ∧
      unitCharTransform (zeroMeanShift w) 1 = 0 ∧
      nonPrincipalCharEnergy (zeroMeanShift w) = nonPrincipalCharEnergy w := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (ZMod cond)ˣ : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card (ZMod cond)ˣ : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hsum_zero : ∑ u : (ZMod cond)ˣ, zeroMeanShift w u = 0 := by
    unfold zeroMeanShift
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard_ne, sub_self]
  refine ⟨hsum_zero, ?_, ?_⟩
  · rw [unitCharTransform_one_right, ← Complex.ofReal_sum, hsum_zero, Complex.ofReal_zero]
  · unfold nonPrincipalCharEnergy
    refine Finset.sum_congr rfl ?_
    intro χ hχ
    have hne : χ ≠ 1 :=
      (@Finset.mem_filter _ (· ≠ 1) (Classical.decPred _) Finset.univ χ).mp hχ |>.2
    rw [unitCharTransform_zeroMeanShift_of_ne_one w hne]

/-- Necessary and sufficient zero-mean characterization: `nonPrincipalCharEnergy w` equals
`|(ZMod cond)ˣ| * ∑ u, w(u)²` if and only if `∑ u, w(u) = 0`. -/
theorem nonPrincipalCharEnergy_iff_sum_zero {cond : ℕ} [NeZero cond] (w : (ZMod cond)ˣ → ℝ) :
    nonPrincipalCharEnergy w =
      (Fintype.card (ZMod cond)ˣ : ℝ) * ∑ u : (ZMod cond)ˣ, (w u) ^ 2 ↔
      ∑ u : (ZMod cond)ˣ, w u = 0 := by
  rw [nonPrincipalCharEnergy_eq_sub_sq]
  constructor
  · intro heq
    have hsq : (∑ u : (ZMod cond)ˣ, w u) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  · intro hz
    rw [hz]
    ring

/-- Sharpness witness on the constant weight `1`: all non-principal character transforms
vanish (`nonPrincipalCharEnergy 1 = 0`), strictly below the full Parseval right-hand side
`|(ZMod cond)ˣ| * ∑ u, 1² = |(ZMod cond)ˣ|² > 0`. -/
theorem strict_gap_const_one {cond : ℕ} [NeZero cond] :
    nonPrincipalCharEnergy (1 : (ZMod cond)ˣ → ℝ) = 0 ∧
      nonPrincipalCharEnergy (1 : (ZMod cond)ˣ → ℝ) <
        (Fintype.card (ZMod cond)ˣ : ℝ) *
          ∑ u : (ZMod cond)ˣ, ((1 : (ZMod cond)ˣ → ℝ) u) ^ 2 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (ZMod cond)ˣ : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have henergy : nonPrincipalCharEnergy (1 : (ZMod cond)ˣ → ℝ) = 0 := by
    rw [nonPrincipalCharEnergy_eq_sub_sq]
    simp only [Pi.one_apply, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  refine ⟨henergy, ?_⟩
  rw [henergy]
  simp only [Pi.one_apply, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact mul_pos hcard_pos hcard_pos

/-! ### 5. Residue Dipole Weights and Explicit Realizations at Moduli `3`, `4`, `5`, and `8` -/

/-- When both poles coincide, `unitDipoleWeight u₀ u₀` vanishes identically. -/
@[scoped simp]
theorem unitDipoleWeight_self {cond : ℕ} (u₀ u : (ZMod cond)ˣ) :
    unitDipoleWeight u₀ u₀ u = 0 := by
  unfold unitDipoleWeight
  exact sub_self _

/-- For any two distinct elements `u₀ ≠ u₁` in `(ZMod cond)ˣ`, the dipole weight
`unitDipoleWeight u₀ u₁` has zero sum and exact non-principal character Parseval energy
`2 * |(ZMod cond)ˣ|`. -/
theorem nonPrincipalCharEnergy_dipole {cond : ℕ} [NeZero cond]
    {u₀ u₁ : (ZMod cond)ˣ} (hne : u₀ ≠ u₁) :
    ∑ u : (ZMod cond)ˣ, unitDipoleWeight u₀ u₁ u = 0 ∧
      nonPrincipalCharEnergy (unitDipoleWeight u₀ u₁) =
        2 * (Fintype.card (ZMod cond)ˣ : ℝ) := by
  have hsum : ∑ u : (ZMod cond)ˣ, unitDipoleWeight u₀ u₁ u = 0 := by
    unfold unitDipoleWeight
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ u₀), ite_eq_left (Finset.mem_univ u₁), sub_self]
  have hsq_pt :
      ∀ u : (ZMod cond)ˣ,
        (unitDipoleWeight u₀ u₁ u) ^ 2 =
          (if u = u₀ then (1 : ℝ) else 0) + (if u = u₁ then (1 : ℝ) else 0) := by
    intro u
    unfold unitDipoleWeight
    by_cases hu0 : u = u₀
    · have hu1 : u ≠ u₁ := hu0 ▸ hne
      rw [ite_eq_left hu0, ite_eq_right hu1]
      ring
    · by_cases hu1 : u = u₁
      · rw [ite_eq_right hu0, ite_eq_left hu1]
        ring
      · rw [ite_eq_right hu0, ite_eq_right hu1]
        ring
  have hsq_sum : ∑ u : (ZMod cond)ˣ, (unitDipoleWeight u₀ u₁ u) ^ 2 = 2 := by
    have hcongr :
        ∑ u : (ZMod cond)ˣ, (unitDipoleWeight u₀ u₁ u) ^ 2 =
          ∑ u : (ZMod cond)ˣ,
            ((if u = u₀ then (1 : ℝ) else 0) + (if u = u₁ then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl ?_
      intro u _
      exact hsq_pt u
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ u₀), ite_eq_left (Finset.mem_univ u₁)]
    norm_num
  refine ⟨hsum, ?_⟩
  have hparseval := (nonPrincipalCharEnergy_iff_sum_zero (unitDipoleWeight u₀ u₁)).mpr hsum
  rw [hparseval, hsq_sum]
  ring

private theorem one_ne_neg_one_units {cond : ℕ} (hcond : 3 ≤ cond) :
    (1 : (ZMod cond)ˣ) ≠ (-1 : (ZMod cond)ˣ) := by
  intro heq
  have hval : (1 : ZMod cond) = (-1 : ZMod cond) := congrArg Units.val heq
  have htwo : ((2 : ℕ) : ZMod cond) = 0 := by
    have h1 : (1 : ZMod cond) + 1 = (-1 : ZMod cond) + 1 := congrArg (· + 1) hval
    rw [neg_add_cancel] at h1
    norm_num at h1
    exact h1
  have hdvd : cond ∣ 2 := (CharP.cast_eq_zero_iff (ZMod cond) cond 2).mp htwo
  have hle : cond ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  linarith

private theorem card_units_three : Fintype.card (ZMod 3)ˣ = 2 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime Nat.prime_three]

private theorem card_units_four : Fintype.card (ZMod 4)ˣ = 2 := by
  rw [ZMod.card_units_eq_totient]
  change Nat.totient (2 ^ 2) = 2
  rw [Nat.totient_prime_pow_succ Nat.prime_two 1]
  norm_num

private theorem card_units_five : Fintype.card (ZMod 5)ˣ = 4 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime Nat.prime_five]

private theorem card_units_eight : Fintype.card (ZMod 8)ˣ = 4 := by
  rw [ZMod.card_units_eq_totient]
  change Nat.totient (2 ^ 3) = 4
  rw [Nat.totient_prime_pow_succ Nat.prime_two 2]
  norm_num

/-- Explicit ground realizations of the non-principal character Parseval identity for the
canonical zero-mean dipole `δ₁ - δ_{-1}` at moduli `3`, `4`, `5`, and `8`. -/
theorem concrete_moduli_dipole_parseval :
    nonPrincipalCharEnergy (unitDipoleWeight (1 : (ZMod 3)ˣ) (-1)) = 4 ∧
      nonPrincipalCharEnergy (unitDipoleWeight (1 : (ZMod 4)ˣ) (-1)) = 4 ∧
      nonPrincipalCharEnergy (unitDipoleWeight (1 : (ZMod 5)ˣ) (-1)) = 8 ∧
      nonPrincipalCharEnergy (unitDipoleWeight (1 : (ZMod 8)ˣ) (-1)) = 8 := by
  have h3 := (nonPrincipalCharEnergy_dipole (one_ne_neg_one_units (cond := 3) (by norm_num))).2
  have h4 := (nonPrincipalCharEnergy_dipole (one_ne_neg_one_units (cond := 4) (by norm_num))).2
  have h5 := (nonPrincipalCharEnergy_dipole (one_ne_neg_one_units (cond := 5) (by norm_num))).2
  have h8 := (nonPrincipalCharEnergy_dipole (one_ne_neg_one_units (cond := 8) (by norm_num))).2
  rw [card_units_three] at h3
  rw [card_units_four] at h4
  rw [card_units_five] at h5
  rw [card_units_eight] at h8
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num at h3 ⊢
    exact h3
  · norm_num at h4 ⊢
    exact h4
  · norm_num at h5 ⊢
    exact h5
  · norm_num at h8 ⊢
    exact h8

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CosetCharParseval
