/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.Weyl
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symplectic Form, Bogoliubov Transformations, and Non-Autonomous Fock Propagators

Foundational theory of linear Bogoliubov transformations on a complex Hilbert space `H`, their
unitary implementations on symmetric bosonic Fock space `SymFock H`, and non-autonomous unitary
propagators solving quadratic-form Schrödinger evolution equations, proved under standard Lean
axioms:

* Canonical real symplectic form `symplecticForm f g = (⟪f, g⟫_ℂ).im`, symplectic maps
  `IsSymplecticMap`, and Bogoliubov transformations `IsBogoliubovTransform`, together with group
  closure, embedding of complex unitaries, decomposition into complex-linear and conjugate-linear
  parts (`bogoliubovLinearPart`, `bogoliubovAntilinearPart`), the canonical norm identity
  `‖U_T f‖² - ‖V_T f‖² = ‖f‖²`, injectivity of `U_T`, characterization of unitary Bogoliubov
  maps (`V_T = 0`), and the 1-mode bosonic squeezing transformation `squeezeTransform r`;
* Unitary Bogoliubov implementation `ImplementsBogoliubov T 𝒰` on `SymFock H`, group closure,
  automatic symplectic invariance from Weyl CCR implementation, second-quantized unitary
  implementation `implementsBogoliubov_secondQuantUnitary`, coherent-state transformation, and
  number-operator invariance;
* Two-parameter strongly continuous unitary propagators `IsUnitaryPropagator` and quadratic-form
  evolution `IsQuadraticFormPropagator`, realized on `SymFock H` both by autonomous Stone
  propagators (`stonePropagator`, `secondQuantPropagator`) and by non-autonomous time-dependent
  frequency propagators (`phaseShiftPropagator`, `secondQuantPhasePropagator`) with respect to
  the time-dependent number quadratic form `numberForm ω`;
* Non-degenerate positive and negative witnesses on `H = ℂ` and `SymFock ℂ`.

## Main declarations

* `SymmetricFock.symplecticForm`, `SymmetricFock.IsSymplecticMap`,
  `SymmetricFock.IsBogoliubovTransform`, `SymmetricFock.bogoliubovLinearPart`,
  `SymmetricFock.bogoliubovAntilinearPart`, `SymmetricFock.squeezeTransform`
* `SymmetricFock.ImplementsBogoliubov`,
  `SymmetricFock.implementsBogoliubov_secondQuantUnitary`,
  `SymmetricFock.ImplementsBogoliubov.isBogoliubovTransform`,
  `SymmetricFock.secondQuantUnitary_numberOp`
* `SymmetricFock.IsUnitaryPropagator`, `SymmetricFock.IsQuadraticFormPropagator`,
  `SymmetricFock.stonePropagator`, `SymmetricFock.secondQuantPropagator`,
  `SymmetricFock.phaseUnit`, `SymmetricFock.phaseShiftPropagator`,
  `SymmetricFock.secondQuantPhasePropagator`, `SymmetricFock.numberForm`
* `SymmetricFock.exists_nonUnitary_bogoliubovTransform`,
  `SymmetricFock.not_isSymplecticMap_two_smul_id`,
  `SymmetricFock.isQuadraticFormPropagator_secondQuantPhasePropagator_quad`,
  `SymmetricFock.secondQuantPhasePropagator_quad_nonAutonomous`,
  `SymmetricFock.not_isUnitaryPropagator_phaseUnit_sq`
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Submodule Topology TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

/-! ### 1. Symplectic Form and Bogoliubov Transformations -/

section SymplecticAndBogoliubov

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Canonical real symplectic form `symplecticForm f g = Im ⟪f, g⟫_ℂ`. -/
def symplecticForm (f g : H) : ℝ := (⟪f, g⟫_ℂ).im

theorem symplecticForm_def : symplecticForm (H := H) = fun f g ↦ (⟪f, g⟫_ℂ).im := by rfl

@[simp, grind =]
theorem symplecticForm_apply (f g : H) : symplecticForm f g = (⟪f, g⟫_ℂ).im := by rfl

theorem symplecticForm_self (f : H) : symplecticForm f f = 0 := by
  rw [symplecticForm_apply, inner_self_eq_norm_sq_to_K]; norm_cast

theorem symplecticForm_skew (f g : H) : symplecticForm g f = -symplecticForm f g := by
  rw [symplecticForm_apply, symplecticForm_apply]
  have h := congrArg Complex.im (inner_conj_symm f g)
  simp only [Complex.conj_im] at h
  linarith

theorem symplecticForm_zero_left (g : H) : symplecticForm (0 : H) g = 0 := by
  simp [symplecticForm_apply]

theorem symplecticForm_zero_right (f : H) : symplecticForm f (0 : H) = 0 := by
  simp [symplecticForm_apply]

theorem symplecticForm_add_left (f₁ f₂ g : H) :
    symplecticForm (f₁ + f₂) g = symplecticForm f₁ g + symplecticForm f₂ g := by
  simp [symplecticForm_apply]

theorem symplecticForm_add_right (f g₁ g₂ : H) :
    symplecticForm f (g₁ + g₂) = symplecticForm f g₁ + symplecticForm f g₂ := by
  simp [symplecticForm_apply]

theorem symplecticForm_neg_left (f g : H) : symplecticForm (-f) g = -symplecticForm f g := by
  simp [symplecticForm_apply]

theorem symplecticForm_neg_right (f g : H) : symplecticForm f (-g) = -symplecticForm f g := by
  simp [symplecticForm_apply]

theorem symplecticForm_smul_left (c : ℝ) (f g : H) :
    symplecticForm (c • f) g = c * symplecticForm f g := by
  rw [symplecticForm_apply, symplecticForm_apply, ← Complex.coe_smul, inner_smul_left]; simp

theorem symplecticForm_smul_right (c : ℝ) (f g : H) :
    symplecticForm f (c • g) = c * symplecticForm f g := by
  rw [symplecticForm_apply, symplecticForm_apply, ← Complex.coe_smul, inner_smul_right]; simp

theorem symplecticForm_I_smul_left (f g : H) :
    symplecticForm (Complex.I • f) g = -(⟪f, g⟫_ℂ).re := by
  rw [symplecticForm_apply, inner_smul_left]; simp

theorem symplecticForm_I_smul_right (f g : H) :
    symplecticForm f (Complex.I • g) = (⟪f, g⟫_ℂ).re := by
  rw [symplecticForm_apply, inner_smul_right]; simp

theorem symplecticForm_self_I_smul (f : H) :
    symplecticForm f (Complex.I • f) = ‖f‖ ^ 2 := by
  rw [symplecticForm_I_smul_right, inner_self_eq_norm_sq_to_K]; norm_cast

/-- Non-degeneracy of the canonical symplectic form on a complex inner product space. -/
theorem eq_zero_of_forall_symplecticForm_eq_zero {f : H}
    (hf : ∀ g : H, symplecticForm f g = 0) : f = 0 := by
  have h := hf (Complex.I • f)
  rw [symplecticForm_self_I_smul] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

/-- Complex linear isometries preserve the canonical symplectic form. -/
theorem symplecticForm_linearIsometry (U : H →ₗᵢ[ℂ] H) (f g : H) :
    symplecticForm (U f) (U g) = symplecticForm f g := by
  rw [symplecticForm_apply, symplecticForm_apply, U.inner_map_map]

/-- Complex unitaries preserve the canonical symplectic form. -/
theorem symplecticForm_linearIsometryEquiv (U : H ≃ₗᵢ[ℂ] H) (f g : H) :
    symplecticForm (U f) (U g) = symplecticForm f g := by
  rw [symplecticForm_apply, symplecticForm_apply, U.inner_map_map]

/-- A real-linear continuous map `T : H →L[ℝ] H` is symplectic if it preserves `symplecticForm`. -/
def IsSymplecticMap (T : H →L[ℝ] H) : Prop :=
  ∀ f g : H, symplecticForm (T f) (T g) = symplecticForm f g

theorem isSymplecticMap_def :
    IsSymplecticMap (H := H) =
      fun T ↦ ∀ f g : H, symplecticForm (T f) (T g) = symplecticForm f g := by rfl

@[simp, grind =]
theorem isSymplecticMap_iff (T : H →L[ℝ] H) :
    IsSymplecticMap T ↔ ∀ f g : H, symplecticForm (T f) (T g) = symplecticForm f g := Iff.rfl

theorem isSymplecticMap_id : IsSymplecticMap (ContinuousLinearMap.id ℝ H) := fun _ _ ↦ rfl

theorem IsSymplecticMap.comp {S T : H →L[ℝ] H}
    (hS : IsSymplecticMap S) (hT : IsSymplecticMap T) : IsSymplecticMap (S.comp T) :=
  fun f g ↦ by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hS, hT]

/-- A Bogoliubov transformation on `H` is a real-linear topological automorphism preserving
`symplecticForm`. -/
def IsBogoliubovTransform (T : H ≃L[ℝ] H) : Prop := IsSymplecticMap (T : H →L[ℝ] H)

theorem isBogoliubovTransform_def :
    IsBogoliubovTransform (H := H) = fun T : H ≃L[ℝ] H ↦ IsSymplecticMap (T : H →L[ℝ] H) := by rfl

@[simp, grind =]
theorem isBogoliubovTransform_iff (T : H ≃L[ℝ] H) :
    IsBogoliubovTransform T ↔ ∀ f g : H, symplecticForm (T f) (T g) = symplecticForm f g := Iff.rfl

theorem isBogoliubovTransform_refl : IsBogoliubovTransform (ContinuousLinearEquiv.refl ℝ H) :=
  fun _ _ ↦ rfl

/-- Composition closure of Bogoliubov transformations: `S ∘ T = T.trans S` is Bogoliubov. -/
theorem IsBogoliubovTransform.comp {S T : H ≃L[ℝ] H}
    (hS : IsBogoliubovTransform S) (hT : IsBogoliubovTransform T) :
    IsBogoliubovTransform (T.trans S) := fun f g ↦ by
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply]
  rw [(isBogoliubovTransform_iff S).mp hS, (isBogoliubovTransform_iff T).mp hT]

/-- Inverse closure of Bogoliubov transformations. -/
theorem IsBogoliubovTransform.symm {T : H ≃L[ℝ] H} (hT : IsBogoliubovTransform T) :
    IsBogoliubovTransform T.symm := fun f g ↦ by
  have h := (isBogoliubovTransform_iff T).mp hT (T.symm f) (T.symm g)
  simpa using h.symm

/-- Every complex unitary embeds as a Bogoliubov transformation upon restricting scalars to `ℝ`. -/
theorem isBogoliubovTransform_of_linearIsometryEquiv (U : H ≃ₗᵢ[ℂ] H) :
    IsBogoliubovTransform (U.toContinuousLinearEquiv.restrictScalars ℝ) := fun f g ↦
  symplecticForm_linearIsometryEquiv U f g

private theorem complex_smul_decomp (c : ℂ) (f : H) :
    c • f = c.re • f + c.im • (Complex.I • f) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

private theorem complex_I_smul_smul_decomp (c : ℂ) (f : H) :
    Complex.I • (c • f) = (-c.im) • f + c.re • (Complex.I • f) := by
  rw [smul_smul]
  have hIc : Complex.I * c = ((-c.im : ℝ) : ℂ) + (c.re : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hIc, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

/-- Complex-linear part `U_T f = (1 / 2) • (T f - I • T (I • f))` of `T : H →L[ℝ] H`. -/
def bogoliubovLinearPart (T : H →L[ℝ] H) : H →L[ℂ] H where
  toFun f := (1 / 2 : ℂ) • (T f - Complex.I • T (Complex.I • f))
  map_add' f g := by simp only [smul_add, map_add, smul_sub]; abel
  map_smul' c f := by
    rw [RingHom.id_apply, complex_I_smul_smul_decomp c f, complex_smul_decomp c f]
    simp only [map_add, T.map_smul]
    rw [← smul_assoc, smul_eq_mul, mul_comm c (1 / 2 : ℂ), ← smul_eq_mul, smul_assoc]
    congr 1
    simp only [← Complex.coe_smul, smul_add, smul_sub, smul_smul]
    have h1 : (c.re : ℂ) - Complex.I * ((-c.im : ℝ) : ℂ) = c := by apply Complex.ext <;> simp
    have h2 : (c.im : ℂ) - Complex.I * (c.re : ℂ) = -(c * Complex.I) := by
      apply Complex.ext <;> simp
    calc
      (c.re : ℂ) • T f + (c.im : ℂ) • T (Complex.I • f) -
          ((Complex.I * ((-c.im : ℝ) : ℂ)) • T f + (Complex.I * (c.re : ℂ)) • T (Complex.I • f))
        = ((c.re : ℂ) - Complex.I * ((-c.im : ℝ) : ℂ)) • T f +
            ((c.im : ℂ) - Complex.I * (c.re : ℂ)) • T (Complex.I • f) := by
          rw [sub_smul, sub_smul]; abel
      _ = c • T f - (c * Complex.I) • T (Complex.I • f) := by
          rw [h1, h2, neg_smul, ← sub_eq_add_neg]
  cont := continuous_const.smul (T.continuous.sub
    (continuous_const.smul (T.continuous.comp (continuous_const.smul continuous_id))))

theorem bogoliubovLinearPart_def (T : H →L[ℝ] H) :
    (bogoliubovLinearPart T : H → H) =
      fun f ↦ (1 / 2 : ℂ) • (T f - Complex.I • T (Complex.I • f)) := by rfl

@[simp, grind =]
theorem bogoliubovLinearPart_apply (T : H →L[ℝ] H) (f : H) :
    bogoliubovLinearPart T f = (1 / 2 : ℂ) • (T f - Complex.I • T (Complex.I • f)) := by rfl

/-- Conjugate-linear part `V_T f = (1 / 2) • (T f + I • T (I • f))` of `T : H →L[ℝ] H`. -/
def bogoliubovAntilinearPart (T : H →L[ℝ] H) : H →L⋆[ℂ] H where
  toFun f := (1 / 2 : ℂ) • (T f + Complex.I • T (Complex.I • f))
  map_add' f g := by simp only [smul_add, map_add]; abel
  map_smul' c f := by
    rw [complex_I_smul_smul_decomp c f, complex_smul_decomp c f]
    simp only [map_add, T.map_smul]
    rw [← smul_assoc, smul_eq_mul, mul_comm (conj c) (1 / 2 : ℂ), ← smul_eq_mul, smul_assoc]
    congr 1
    simp only [← Complex.coe_smul, smul_add, smul_smul]
    have h1 : (c.re : ℂ) + Complex.I * ((-c.im : ℝ) : ℂ) = conj c := by apply Complex.ext <;> simp
    have h2 : (c.im : ℂ) + Complex.I * (c.re : ℂ) = conj c * Complex.I := by
      apply Complex.ext <;> simp
    calc
      (c.re : ℂ) • T f + (c.im : ℂ) • T (Complex.I • f) +
          ((Complex.I * ((-c.im : ℝ) : ℂ)) • T f + (Complex.I * (c.re : ℂ)) • T (Complex.I • f))
        = ((c.re : ℂ) + Complex.I * ((-c.im : ℝ) : ℂ)) • T f +
            ((c.im : ℂ) + Complex.I * (c.re : ℂ)) • T (Complex.I • f) := by
          rw [add_smul, add_smul]; abel
      _ = conj c • T f + (conj c * Complex.I) • T (Complex.I • f) := by
          rw [h1, h2]
  cont := continuous_const.smul (T.continuous.add
    (continuous_const.smul (T.continuous.comp (continuous_const.smul continuous_id))))

theorem bogoliubovAntilinearPart_def (T : H →L[ℝ] H) :
    (bogoliubovAntilinearPart T : H → H) =
      fun f ↦ (1 / 2 : ℂ) • (T f + Complex.I • T (Complex.I • f)) := by rfl

@[simp, grind =]
theorem bogoliubovAntilinearPart_apply (T : H →L[ℝ] H) (f : H) :
    bogoliubovAntilinearPart T f = (1 / 2 : ℂ) • (T f + Complex.I • T (Complex.I • f)) := by rfl

/-- Canonical decomposition `T f = U_T f + V_T f` into complex-linear and conjugate-linear parts. -/
theorem bogoliubovLinearPart_add_antilinearPart (T : H →L[ℝ] H) (f : H) :
    bogoliubovLinearPart T f + bogoliubovAntilinearPart T f = T f := by
  rw [bogoliubovLinearPart_apply, bogoliubovAntilinearPart_apply, ← smul_add]
  have hsub : T f - Complex.I • T (Complex.I • f) + (T f + Complex.I • T (Complex.I • f)) =
      (2 : ℂ) • T f := by rw [two_smul]; abel
  rw [hsub, smul_smul]; norm_num

/-- Canonical Bogoliubov norm identity: `‖U_T f‖² - ‖V_T f‖² = ‖f‖²` for every symplectic `T`. -/
theorem IsSymplecticMap.norm_sq_linearPart_sub_antilinearPart {T : H →L[ℝ] H}
    (hT : IsSymplecticMap T) (f : H) :
    ‖bogoliubovLinearPart T f‖ ^ 2 - ‖bogoliubovAntilinearPart T f‖ ^ 2 = ‖f‖ ^ 2 := by
  set u := bogoliubovLinearPart T f
  set v := bogoliubovAntilinearPart T f
  have hTf : T f = u + v := (bogoliubovLinearPart_add_antilinearPart T f).symm
  have hTIf : T (Complex.I • f) = Complex.I • (u - v) := by
    have h := (bogoliubovLinearPart_add_antilinearPart T (Complex.I • f)).symm
    rw [(bogoliubovLinearPart T).map_smul, (bogoliubovAntilinearPart T).map_smulₛₗ,
      Complex.conj_I, neg_smul, ← sub_eq_add_neg, ← smul_sub] at h
    exact h
  have hsymp : symplecticForm (T f) (T (Complex.I • f)) = ‖f‖ ^ 2 := by
    rw [hT, symplecticForm_self_I_smul]
  rw [hTf, hTIf, symplecticForm_I_smul_right, inner_add_left, inner_sub_right, inner_sub_right]
    at hsymp
  have hre : (⟪v, u⟫_ℂ - ⟪u, v⟫_ℂ).re = 0 := by
    have h := congrArg Complex.re (inner_conj_symm u v)
    simp only [Complex.conj_re] at h
    rw [Complex.sub_re]; linarith
  have hself : ∀ w : H, (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := fun w ↦ by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hcalc : (⟪u, u⟫_ℂ - ⟪u, v⟫_ℂ + (⟪v, u⟫_ℂ - ⟪v, v⟫_ℂ)).re = ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
    have hre' : ⟪u, u⟫_ℂ - ⟪u, v⟫_ℂ + (⟪v, u⟫_ℂ - ⟪v, v⟫_ℂ) =
        (⟪u, u⟫_ℂ - ⟪v, v⟫_ℂ) + (⟪v, u⟫_ℂ - ⟪u, v⟫_ℂ) := by ring
    rw [hre', Complex.add_re, hre, add_zero, Complex.sub_re, hself u, hself v]
  linarith

/-- Lower bound `‖f‖ ≤ ‖U_T f‖` for the complex-linear part of a symplectic map. -/
theorem IsSymplecticMap.norm_le_norm_linearPart {T : H →L[ℝ] H}
    (hT : IsSymplecticMap T) (f : H) : ‖f‖ ≤ ‖bogoliubovLinearPart T f‖ := by
  have h := hT.norm_sq_linearPart_sub_antilinearPart f
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖bogoliubovAntilinearPart T f‖]) (norm_nonneg _)

/-- Strict dominance `‖V_T f‖ < ‖U_T f‖` on nonzero vectors for any symplectic map. -/
theorem IsSymplecticMap.norm_antilinearPart_lt_norm_linearPart {T : H →L[ℝ] H}
    (hT : IsSymplecticMap T) {f : H} (hf : f ≠ 0) :
    ‖bogoliubovAntilinearPart T f‖ < ‖bogoliubovLinearPart T f‖ := by
  have h := hT.norm_sq_linearPart_sub_antilinearPart f
  have hfpos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
  nlinarith [norm_nonneg (bogoliubovAntilinearPart T f), norm_nonneg (bogoliubovLinearPart T f)]

/-- The complex-linear part of any symplectic map is injective. -/
theorem IsSymplecticMap.injective_linearPart {T : H →L[ℝ] H} (hT : IsSymplecticMap T) :
    Function.Injective (bogoliubovLinearPart T) := fun f g hfg ↦ by
  have hsub : bogoliubovLinearPart T (f - g) = 0 := by rw [map_sub, hfg, sub_self]
  have hle := hT.norm_le_norm_linearPart (f - g)
  rw [hsub, norm_zero] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- A Bogoliubov transformation has vanishing antilinear part if and only if it is the real
restriction of a complex unitary operator. -/
theorem IsBogoliubovTransform.antilinearPart_eq_zero_iff {T : H ≃L[ℝ] H}
    (hT : IsBogoliubovTransform T) :
    bogoliubovAntilinearPart (T : H →L[ℝ] H) = 0 ↔
      ∃ U : H ≃ₗᵢ[ℂ] H, T = U.toContinuousLinearEquiv.restrictScalars ℝ := by
  constructor
  · intro hV
    have hTU : ∀ f : H, T f = bogoliubovLinearPart (T : H →L[ℝ] H) f := fun f ↦ by
      have h := bogoliubovLinearPart_add_antilinearPart (T : H →L[ℝ] H) f
      rw [hV, zero_apply, add_zero] at h; exact h.symm
    have hnorm : ∀ f : H, ‖T f‖ = ‖f‖ := fun f ↦ by
      have h := hT.norm_sq_linearPart_sub_antilinearPart f
      rw [hV, zero_apply, norm_zero, zero_pow two_ne_zero, sub_zero, ← hTU f] at h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
    let U : H ≃ₗᵢ[ℂ] H :=
      { toFun := T, invFun := T.symm, map_add' := fun x y ↦ map_add T x y,
        map_smul' := fun c x ↦ by rw [RingHom.id_apply, hTU (c • x), hTU x, map_smul],
        left_inv := T.left_inv, right_inv := T.right_inv, norm_map' := hnorm }
    exact ⟨U, by ext f; rfl⟩
  · rintro ⟨U, rfl⟩
    ext f
    simp only [bogoliubovAntilinearPart_apply, zero_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.restrictScalars_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      map_smul, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

/-- Concrete 1-mode bosonic squeezing transformation
`z ↦ cosh r * z + sinh r * conj z` on `ℂ`. -/
def squeezeTransform (r : ℝ) : ℂ ≃L[ℝ] ℂ where
  toFun z := (Real.cosh r : ℂ) * z + (Real.sinh r : ℂ) * conj z
  invFun z := (Real.cosh r : ℂ) * z - (Real.sinh r : ℂ) * conj z
  map_add' z w := by simp only [map_add]; ring
  map_smul' a z := by
    simp only [RingHom.id_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]; ring
  left_inv z := by
    have hcs : ((Real.cosh r : ℂ) ^ 2 - (Real.sinh r : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq r
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    calc
      (Real.cosh r : ℂ) * ((Real.cosh r : ℂ) * z + (Real.sinh r : ℂ) * conj z) -
          (Real.sinh r : ℂ) * ((Real.cosh r : ℂ) * conj z + (Real.sinh r : ℂ) * z)
        = ((Real.cosh r : ℂ) ^ 2 - (Real.sinh r : ℂ) ^ 2) * z := by ring
      _ = z := by rw [hcs, one_mul]
  right_inv z := by
    have hcs : ((Real.cosh r : ℂ) ^ 2 - (Real.sinh r : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq r
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    calc
      (Real.cosh r : ℂ) * ((Real.cosh r : ℂ) * z - (Real.sinh r : ℂ) * conj z) +
          (Real.sinh r : ℂ) * ((Real.cosh r : ℂ) * conj z - (Real.sinh r : ℂ) * z)
        = ((Real.cosh r : ℂ) ^ 2 - (Real.sinh r : ℂ) ^ 2) * z := by ring
      _ = z := by rw [hcs, one_mul]
  continuous_toFun :=
    (continuous_const.mul continuous_id).add (continuous_const.mul Complex.continuous_conj)
  continuous_invFun :=
    (continuous_const.mul continuous_id).sub (continuous_const.mul Complex.continuous_conj)

theorem squeezeTransform_def (r : ℝ) :
    (squeezeTransform r : ℂ → ℂ) =
      fun z ↦ (Real.cosh r : ℂ) * z + (Real.sinh r : ℂ) * conj z := by rfl

@[simp, grind =]
theorem squeezeTransform_apply (r : ℝ) (z : ℂ) :
    squeezeTransform r z = (Real.cosh r : ℂ) * z + (Real.sinh r : ℂ) * conj z := by rfl

theorem squeezeTransform_symm (r : ℝ) : (squeezeTransform r).symm = squeezeTransform (-r) := by
  ext z
  change (Real.cosh r : ℂ) * z - (Real.sinh r : ℂ) * conj z =
    (Real.cosh (-r) : ℂ) * z + (Real.sinh (-r) : ℂ) * conj z
  rw [Real.cosh_neg, Real.sinh_neg]; push_cast; ring

/-- The 1-mode bosonic squeezing transformation is a Bogoliubov transformation for all `r : ℝ`. -/
theorem isBogoliubovTransform_squeezeTransform (r : ℝ) :
    IsBogoliubovTransform (squeezeTransform r) := by
  intro z w
  simp only [ContinuousLinearEquiv.coe_coe, symplecticForm_apply, squeezeTransform_apply,
    RCLike.inner_apply, map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  have hcs := Real.cosh_sq_sub_sinh_sq r
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  linear_combination (w.im * z.re - w.re * z.im) * hcs

theorem bogoliubovLinearPart_squeezeTransform (r : ℝ) (z : ℂ) :
    bogoliubovLinearPart (squeezeTransform r : ℂ →L[ℝ] ℂ) z = (Real.cosh r : ℂ) * z := by
  rw [bogoliubovLinearPart_apply]
  simp only [ContinuousLinearEquiv.coe_coe, squeezeTransform_apply, smul_eq_mul, map_mul,
    Complex.conj_I]
  ring_nf; rw [Complex.I_sq]; ring

theorem bogoliubovAntilinearPart_squeezeTransform (r : ℝ) (z : ℂ) :
    bogoliubovAntilinearPart (squeezeTransform r : ℂ →L[ℝ] ℂ) z =
      (Real.sinh r : ℂ) * conj z := by
  rw [bogoliubovAntilinearPart_apply]
  simp only [ContinuousLinearEquiv.coe_coe, squeezeTransform_apply, smul_eq_mul, map_mul,
    Complex.conj_I]
  ring_nf; rw [Complex.I_sq]; ring

/-- Positive non-unitary witness: squeezing at `r = 1` is a Bogoliubov transformation with
nonvanishing antilinear part. -/
theorem exists_nonUnitary_bogoliubovTransform :
    ∃ T : ℂ ≃L[ℝ] ℂ,
      IsBogoliubovTransform T ∧ bogoliubovAntilinearPart (T : ℂ →L[ℝ] ℂ) ≠ 0 := by
  refine ⟨squeezeTransform 1, isBogoliubovTransform_squeezeTransform 1, fun h0 ↦ ?_⟩
  have h1 := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) h0
  rw [bogoliubovAntilinearPart_squeezeTransform, zero_apply, map_one, mul_one,
    Complex.ofReal_eq_zero, Real.sinh_eq] at h1
  have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- Negative witness: real dilation `z ↦ 2 • z` on `ℂ` is not symplectic. -/
theorem not_isSymplecticMap_two_smul_id :
    ¬ IsSymplecticMap ((2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) := by
  intro h
  have h1I := h (1 : ℂ) Complex.I
  rw [smul_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    symplecticForm_smul_left, symplecticForm_smul_right, symplecticForm_apply,
    RCLike.inner_apply] at h1I
  simp at h1I
  norm_num at h1I

end SymplecticAndBogoliubov

/-! ### 2. Unitary Bogoliubov Implementation on Symmetric Fock Space -/

section BogoliubovImplementation

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A Fock-space unitary `𝒰` implements a one-particle real automorphism `T` if
`𝒰 W(f) 𝒰⁻¹ = W(T f)` for all `f : H`. -/
def ImplementsBogoliubov (T : H ≃L[ℝ] H) (𝒰 : SymFock H ≃ₗᵢ[ℂ] SymFock H) : Prop :=
  ∀ (f : H) (Ψ : SymFock H), 𝒰 (weylOp f (𝒰.symm Ψ)) = weylOp (T f) Ψ

theorem implementsBogoliubov_def :
    ImplementsBogoliubov (H := H) =
      fun T 𝒰 ↦ ∀ (f : H) (Ψ : SymFock H), 𝒰 (weylOp f (𝒰.symm Ψ)) = weylOp (T f) Ψ := by rfl

@[simp, grind =]
theorem implementsBogoliubov_iff (T : H ≃L[ℝ] H) (𝒰 : SymFock H ≃ₗᵢ[ℂ] SymFock H) :
    ImplementsBogoliubov T 𝒰 ↔
      ∀ (f : H) (Ψ : SymFock H), 𝒰 (weylOp f (𝒰.symm Ψ)) = weylOp (T f) Ψ := Iff.rfl

/-- Equivalent intertwining form `𝒰 (W(f) Ψ) = W(T f) (𝒰 Ψ)` of Bogoliubov implementation. -/
theorem implementsBogoliubov_iff_intertwine (T : H ≃L[ℝ] H) (𝒰 : SymFock H ≃ₗᵢ[ℂ] SymFock H) :
    ImplementsBogoliubov T 𝒰 ↔
      ∀ (f : H) (Ψ : SymFock H), 𝒰 (weylOp f Ψ) = weylOp (T f) (𝒰 Ψ) :=
  ⟨fun h f Ψ ↦ by simpa using h f (𝒰 Ψ), fun h f Ψ ↦ by simpa using h f (𝒰.symm Ψ)⟩

theorem ImplementsBogoliubov.intertwine {T : H ≃L[ℝ] H} {𝒰 : SymFock H ≃ₗᵢ[ℂ] SymFock H}
    (h : ImplementsBogoliubov T 𝒰) (f : H) (Ψ : SymFock H) :
    𝒰 (weylOp f Ψ) = weylOp (T f) (𝒰 Ψ) :=
  (implementsBogoliubov_iff_intertwine T 𝒰).mp h f Ψ

theorem implementsBogoliubov_refl :
    ImplementsBogoliubov (ContinuousLinearEquiv.refl ℝ H)
      (LinearIsometryEquiv.refl ℂ (SymFock H)) := fun _ _ ↦ rfl

/-- Composition of implemented Bogoliubov transformations. -/
theorem ImplementsBogoliubov.comp {S T : H ≃L[ℝ] H} {𝒰 𝒱 : SymFock H ≃ₗᵢ[ℂ] SymFock H}
    (hS : ImplementsBogoliubov S 𝒰) (hT : ImplementsBogoliubov T 𝒱) :
    ImplementsBogoliubov (T.trans S) (𝒱.trans 𝒰) := by
  rw [implementsBogoliubov_iff_intertwine]
  intro f Ψ
  simp only [LinearIsometryEquiv.trans_apply, ContinuousLinearEquiv.trans_apply]
  rw [hT.intertwine, hS.intertwine]

/-- Inverse of an implemented Bogoliubov transformation. -/
theorem ImplementsBogoliubov.symm {T : H ≃L[ℝ] H} {𝒰 : SymFock H ≃ₗᵢ[ℂ] SymFock H}
    (h : ImplementsBogoliubov T 𝒰) : ImplementsBogoliubov T.symm 𝒰.symm := by
  rw [implementsBogoliubov_iff_intertwine]
  intro f Ψ
  apply 𝒰.injective
  rw [𝒰.apply_symm_apply, h.intertwine, T.apply_symm_apply, 𝒰.apply_symm_apply]

/-- Every one-particle unitary `U : H ≃ₗᵢ[ℂ] H` is unitarily implemented on `SymFock H` by
`secondQuantUnitary U`. -/
theorem implementsBogoliubov_secondQuantUnitary (U : H ≃ₗᵢ[ℂ] H) :
    ImplementsBogoliubov (U.toContinuousLinearEquiv.restrictScalars ℝ) (secondQuantUnitary U) := by
  rw [implementsBogoliubov_iff_intertwine]
  intro f Ψ
  let L₁ : SymFock H →L[ℂ] SymFock H :=
    (secondQuantUnitary U).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (weylOp f).toContinuousLinearEquiv.toContinuousLinearMap
  let L₂ : SymFock H →L[ℂ] SymFock H :=
    (weylOp (U f)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (secondQuantUnitary U).toContinuousLinearEquiv.toContinuousLinearMap
  have hEq : L₁ = L₂ := hom_ext_expVec fun g ↦ by
    change secondQuantUnitary U (weylOp f (expVec g)) =
      weylOp (U f) (secondQuantUnitary U (expVec g))
    rw [weylOp_expVec, map_smul, secondQuantUnitary_expVec, secondQuantUnitary_expVec,
      weylOp_expVec, U.norm_map, U.inner_map_map, map_add]
  exact DFunLike.congr_fun hEq Ψ

private theorem eq_of_forall_exp_neg_I_mul_eq {a b : ℝ}
    (h : ∀ t : ℝ, Complex.exp (-Complex.I * ((t * a : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((t * b : ℝ) : ℂ))) : a = b := by
  by_contra hne
  let t : ℝ := Real.pi / (a - b)
  have h1 : Complex.exp (-Complex.I * ((t * (a - b) : ℝ) : ℂ)) = 1 := by
    have hmul : Complex.exp (-Complex.I * ((t * (a - b) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((t * a : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((t * b : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hmul, h t, ← Complex.exp_add]
    have h0 : -Complex.I * ((t * b : ℝ) : ℂ) + Complex.I * ((t * b : ℝ) : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  rw [div_mul_cancel₀ Real.pi (sub_ne_zero.mpr hne)] at h1
  have hexp : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hexp] at h1; norm_num at h1

/-- Any real automorphism `T : H ≃L[ℝ] H` admitting a unitary Weyl implementation on `SymFock H`
is automatically a Bogoliubov transformation. -/
theorem ImplementsBogoliubov.isBogoliubovTransform {T : H ≃L[ℝ] H}
    {𝒰 : SymFock H ≃ₗᵢ[ℂ] SymFock H} (h : ImplementsBogoliubov T 𝒰) :
    IsBogoliubovTransform T := fun f g ↦ eq_of_forall_exp_neg_I_mul_eq fun t ↦ by
  have hstep1 : 𝒰 (weylOp (t • f) (weylOp g (𝒰.symm vacuum))) =
      Complex.exp (-Complex.I * ((t * symplecticForm f g : ℝ) : ℂ)) •
        weylOp (t • T f + T g) vacuum := by
    rw [weylOp_comp_apply, map_smul, h, map_add, map_smul, ← symplecticForm_apply,
      symplecticForm_smul_left]
  have hstep2 : 𝒰 (weylOp (t • f) (weylOp g (𝒰.symm vacuum))) =
      Complex.exp (-Complex.I * ((t * symplecticForm (T f) (T g) : ℝ) : ℂ)) •
        weylOp (t • T f + T g) vacuum := by
    rw [h.intertwine, h, map_smul, weylOp_comp_apply, ← symplecticForm_apply,
      symplecticForm_smul_left]
  have hvec : weylOp (t • T f + T g) (vacuum : SymFock H) ≠ 0 := fun hz ↦ by
    rw [weylOp_vacuum_eq_coherentState] at hz
    have hn := norm_coherentState (t • T f + T g); rw [hz, norm_zero] at hn; norm_num at hn
  exact smul_left_injective ℂ hvec (hstep2.symm.trans hstep1)

/-- Bogoliubov transformation of a coherent state under a unitary implementation. -/
theorem ImplementsBogoliubov.coherentState {T : H ≃L[ℝ] H}
    {𝒰 : SymFock H ≃ₗᵢ[ℂ] SymFock H} (h : ImplementsBogoliubov T 𝒰) (f : H) :
    𝒰 (coherentState f) = weylOp (T f) (𝒰 vacuum) := by
  rw [← weylOp_vacuum_eq_coherentState, h.intertwine]

/-- Action of a second-quantized unitary on coherent states. -/
@[simp, grind =]
theorem secondQuantUnitary_coherentState (U : H ≃ₗᵢ[ℂ] H) (f : H) :
    secondQuantUnitary U (coherentState f) = coherentState (U f) := by
  rw [(implementsBogoliubov_secondQuantUnitary U).coherentState, secondQuantUnitary_vacuum,
    weylOp_vacuum_eq_coherentState]; rfl

/-- Functoriality of `secondQuantUnitary` on the identity unitary. -/
@[simp]
theorem secondQuantUnitary_refl :
    secondQuantUnitary (LinearIsometryEquiv.refl ℂ H) =
      LinearIsometryEquiv.refl ℂ (SymFock H) := by
  refine LinearIsometryEquiv.ext fun Ψ ↦ ?_
  let U₀ := secondQuantUnitary (LinearIsometryEquiv.refl ℂ H)
  have hEq : U₀.toContinuousLinearEquiv.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (SymFock H) :=
    hom_ext_expVec fun f ↦ by
      change secondQuantUnitary (LinearIsometryEquiv.refl ℂ H) (expVec f) = expVec f
      rw [secondQuantUnitary_expVec]; rfl
  exact DFunLike.congr_fun hEq Ψ

/-- Functoriality of `secondQuantUnitary` under composition. -/
theorem secondQuantUnitary_comp (U V : H ≃ₗᵢ[ℂ] H) (Ψ : SymFock H) :
    secondQuantUnitary U (secondQuantUnitary V Ψ) = secondQuantUnitary (V.trans U) Ψ := by
  have hEq :
      (secondQuantUnitary U).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (secondQuantUnitary V).toContinuousLinearEquiv.toContinuousLinearMap =
        (secondQuantUnitary (V.trans U)).toContinuousLinearEquiv.toContinuousLinearMap :=
    hom_ext_expVec fun f ↦ by
      change secondQuantUnitary U (secondQuantUnitary V (expVec f)) =
        secondQuantUnitary (V.trans U) (expVec f)
      rw [secondQuantUnitary_expVec, secondQuantUnitary_expVec, secondQuantUnitary_expVec,
        LinearIsometryEquiv.trans_apply]
  exact DFunLike.congr_fun hEq Ψ

/-- Every second-quantized unitary preserves the domain of `numberOp`. -/
theorem secondQuantUnitary_mem_numberOp_domain (U : H ≃ₗᵢ[ℂ] H)
    {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    secondQuantUnitary U Ψ ∈ (numberOp (H := H)).domain := by
  rw [mem_numberOp_domain_iff] at hΨ ⊢
  simpa only [secondQuantUnitary_apply, LinearIsometryEquiv.norm_map] using hΨ

/-- Every second-quantized unitary preserves the domain of `numberOpSqrt`. -/
theorem secondQuantUnitary_mem_numberOpSqrt_domain (U : H ≃ₗᵢ[ℂ] H)
    {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) :
    secondQuantUnitary U Ψ ∈ (numberOpSqrt (H := H)).domain := by
  rw [mem_numberOpSqrt_domain_iff] at hΨ ⊢
  simpa only [secondQuantUnitary_apply, LinearIsometryEquiv.norm_map] using hΨ

/-- Every second-quantized unitary commutes with `numberOp`. -/
theorem secondQuantUnitary_numberOp (U : H ≃ₗᵢ[ℂ] H) (Ψ : (numberOp (H := H)).domain) :
    secondQuantUnitary U (numberOp Ψ) =
      numberOp ⟨secondQuantUnitary U Ψ, secondQuantUnitary_mem_numberOp_domain U Ψ.2⟩ := by
  refine lp.ext (funext fun n ↦ ?_)
  rw [secondQuantUnitary_apply, numberOp_apply, numberOp_apply, secondQuantUnitary_apply, map_smul]

/-- Invariance of the number-operator quadratic form under second-quantized unitaries. -/
theorem inner_secondQuantUnitary_numberOp (U : H ≃ₗᵢ[ℂ] H)
    (Φ Ψ : (numberOp (H := H)).domain) :
    ⟪secondQuantUnitary U Φ,
      numberOp ⟨secondQuantUnitary U Ψ, secondQuantUnitary_mem_numberOp_domain U Ψ.2⟩⟫_ℂ =
      ⟪(Φ : SymFock H), numberOp Ψ⟫_ℂ := by
  rw [← secondQuantUnitary_numberOp, (secondQuantUnitary U).inner_map_map]

end BogoliubovImplementation

/-! ### 3. Non-Autonomous Unitary Propagators and Quadratic-Form Evolution -/

section UnitaryPropagators

/-- A two-parameter family `U : ℝ → ℝ → E ≃ₗᵢ[ℂ] E` of unitaries is a strongly continuous
unitary propagator if `U t t = 1`, `U t r ∘ U r s = U t s`, and both time orbits are continuous. -/
structure IsUnitaryPropagator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : ℝ → ℝ → E ≃ₗᵢ[ℂ] E) : Prop where
  /-- Identity at equal times: `U t t = 1`. -/
  refl : ∀ t : ℝ, U t t = LinearIsometryEquiv.refl ℂ E
  /-- Two-parameter cocycle law: `U t r (U r s x) = U t s x`. -/
  cocycle : ∀ (t r s : ℝ) (x : E), U t r (U r s x) = U t s x
  /-- Strong continuity in the final time variable. -/
  continuous_left : ∀ (s : ℝ) (x : E), Continuous (fun t : ℝ ↦ U t s x)
  /-- Strong continuity in the initial time variable. -/
  continuous_right : ∀ (t : ℝ) (x : E), Continuous (fun s : ℝ ↦ U t s x)

/-- Time reversal of a unitary propagator: `(U t s)⁻¹ = U s t`. -/
theorem IsUnitaryPropagator.symm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : ℝ → ℝ → E ≃ₗᵢ[ℂ] E} (hU : IsUnitaryPropagator U) (t s : ℝ) :
    (U t s).symm = U s t := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  apply (U t s).injective
  rw [(U t s).apply_symm_apply, hU.cocycle, hU.refl]; rfl

/-- Norm preservation along a unitary propagator. -/
theorem IsUnitaryPropagator.norm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : ℝ → ℝ → E ≃ₗᵢ[ℂ] E} (_ : IsUnitaryPropagator U) (t s : ℝ) (x : E) :
    ‖U t s x‖ = ‖x‖ := (U t s).norm_map x

/-- Inner-product preservation along a unitary propagator. -/
theorem IsUnitaryPropagator.inner_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : ℝ → ℝ → E ≃ₗᵢ[ℂ] E} (_ : IsUnitaryPropagator U) (t s : ℝ) (x y : E) :
    ⟪U t s x, U t s y⟫_ℂ = ⟪x, y⟫_ℂ := (U t s).inner_map_map x y

/-- A unitary propagator `U` solves the non-autonomous quadratic-form Schrödinger equation on `D`
with time-dependent Hermitian form `q` if `U` preserves `D`, `q t` is Hermitian on `D`, and
`d/dt ⟪Φ, U t s Ψ⟫ = -i q(t; Φ, U t s Ψ)` for all `Φ, Ψ ∈ D`. -/
structure IsQuadraticFormPropagator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : ℝ → ℝ → E ≃ₗᵢ[ℂ] E) (D : Submodule ℂ E) (q : ℝ → E → E → ℂ) : Prop where
  /-- Underlying strongly continuous unitary propagator. -/
  isUnitaryPropagator : IsUnitaryPropagator U
  /-- Hermitian symmetry of the time-dependent form on `D`. -/
  hermitian : ∀ (t : ℝ) (x y : E), x ∈ D → y ∈ D → star (q t x y) = q t y x
  /-- Invariance of the form domain `D` under `U t s`. -/
  mapsTo : ∀ (t s : ℝ) (x : E), x ∈ D → U t s x ∈ D
  /-- Weak (quadratic-form) Schrödinger differential equation on `D`. -/
  hasDerivAt : ∀ (s t : ℝ) (Φ Ψ : E), Φ ∈ D → Ψ ∈ D →
    HasDerivAt (fun τ : ℝ ↦ ⟪Φ, U τ s Ψ⟫_ℂ) (-Complex.I * q t Φ (U t s Ψ)) t

end UnitaryPropagators

/-! ### 4. Autonomous Stone Propagators and Non-Autonomous Phase Propagators on Fock Space -/

section FockPropagators

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Autonomous one-particle Stone propagator `U(t, s) = exp(i (t - s) A)`. -/
def stonePropagator [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t s : ℝ) :
    H ≃ₗᵢ[ℂ] H := pvmUnitaryEquiv A hA (t - s)

theorem stonePropagator_def [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    stonePropagator A hA = fun t s ↦ pvmUnitaryEquiv A hA (t - s) := by rfl

@[simp, grind =]
theorem stonePropagator_apply [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (t s : ℝ) (x : H) :
    stonePropagator A hA t s x = pvmUnitaryEquiv A hA (t - s) x := by rfl

private theorem pvmUnitaryEquiv_apply_eq_group [CompleteSpace H]
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) (x : H) :
    pvmUnitaryEquiv A hA t x = pvmUnitaryGroup (A.spectralPVM hA) t x :=
  (pvmUnitaryGroup_apply (A.spectralPVM hA) t x).symm

/-- Autonomous second-quantized Stone propagator `Γ(exp(i (t - s) A))` on `SymFock H`. -/
def secondQuantPropagator [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t s : ℝ) :
    SymFock H ≃ₗᵢ[ℂ] SymFock H := secondQuantUnitary (stonePropagator A hA t s)

theorem secondQuantPropagator_def [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    secondQuantPropagator A hA = fun t s ↦ secondQuantUnitary (stonePropagator A hA t s) := by rfl

@[simp, grind =]
theorem secondQuantPropagator_apply [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (t s : ℝ) (Ψ : SymFock H) :
    secondQuantPropagator A hA t s Ψ = secondQuantUnitary (stonePropagator A hA t s) Ψ := by rfl

/-- The autonomous one-particle Stone family is a strongly continuous unitary propagator. -/
theorem isUnitaryPropagator_stonePropagator [CompleteSpace H]
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    IsUnitaryPropagator (stonePropagator A hA) where
  refl t := LinearIsometryEquiv.ext fun x ↦ by
    rw [stonePropagator_apply, sub_self, pvmUnitaryEquiv_apply_eq_group]
    exact DFunLike.congr_fun (pvmUnitaryGroup (A.spectralPVM hA)).map_zero' x
  cocycle t r s x := by
    rw [stonePropagator_apply, stonePropagator_apply, stonePropagator_apply,
      pvmUnitaryEquiv_apply_eq_group, pvmUnitaryEquiv_apply_eq_group,
      pvmUnitaryEquiv_apply_eq_group]
    have hadd := DFunLike.congr_fun
      ((pvmUnitaryGroup (A.spectralPVM hA)).map_add' (t - r) (r - s)) x
    rw [sub_add_sub_cancel] at hadd
    exact hadd.symm
  continuous_left s x := by
    have heq : (fun t : ℝ ↦ stonePropagator A hA t s x) =
        fun t : ℝ ↦ pvmUnitaryGroup (A.spectralPVM hA) (t - s) x :=
      funext fun t ↦ pvmUnitaryEquiv_apply_eq_group A hA (t - s) x
    rw [heq]
    exact ((pvmUnitaryGroup (A.spectralPVM hA)).continuous_orbit x).comp (continuous_sub_right s)
  continuous_right t x := by
    have heq : (fun s : ℝ ↦ stonePropagator A hA t s x) =
        fun s : ℝ ↦ pvmUnitaryGroup (A.spectralPVM hA) (t - s) x :=
      funext fun s ↦ pvmUnitaryEquiv_apply_eq_group A hA (t - s) x
    rw [heq]
    exact ((pvmUnitaryGroup (A.spectralPVM hA)).continuous_orbit x).comp (continuous_sub_left t)

/-- The autonomous second-quantized Stone family is a strongly continuous unitary propagator. -/
theorem isUnitaryPropagator_secondQuantPropagator [CompleteSpace H]
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    IsUnitaryPropagator (secondQuantPropagator A hA) where
  refl t := LinearIsometryEquiv.ext fun Ψ ↦ by
    have h0 : secondQuantPropagator A hA t t Ψ =
        pvmUnitaryGroup ((dGamma A hA).spectralPVM (isSelfAdjoint_dGamma A hA)) 0 Ψ := by
      rw [secondQuantPropagator_apply, stonePropagator_def]; dsimp only
      rw [sub_self, pvmUnitaryGroup_dGamma_eq_secondQuantUnitary]
    rw [h0]
    exact DFunLike.congr_fun
      (pvmUnitaryGroup ((dGamma A hA).spectralPVM (isSelfAdjoint_dGamma A hA))).map_zero' Ψ
  cocycle t r s Ψ := by
    have hrew : ∀ u v : ℝ, ∀ Φ : SymFock H, secondQuantPropagator A hA u v Φ =
        pvmUnitaryGroup ((dGamma A hA).spectralPVM (isSelfAdjoint_dGamma A hA)) (u - v) Φ :=
      fun u v Φ ↦ (pvmUnitaryGroup_dGamma_eq_secondQuantUnitary A hA (u - v) Φ).symm
    rw [hrew t r, hrew r s, hrew t s]
    have hadd := DFunLike.congr_fun
      ((pvmUnitaryGroup ((dGamma A hA).spectralPVM (isSelfAdjoint_dGamma A hA))).map_add'
        (t - r) (r - s)) Ψ
    rw [sub_add_sub_cancel] at hadd
    exact hadd.symm
  continuous_left s Ψ := by
    have heq : (fun t : ℝ ↦ secondQuantPropagator A hA t s Ψ) =
        fun t : ℝ ↦
          pvmUnitaryGroup ((dGamma A hA).spectralPVM (isSelfAdjoint_dGamma A hA)) (t - s) Ψ :=
      funext fun t ↦ (pvmUnitaryGroup_dGamma_eq_secondQuantUnitary A hA (t - s) Ψ).symm
    rw [heq]
    exact ((pvmUnitaryGroup ((dGamma A hA).spectralPVM
      (isSelfAdjoint_dGamma A hA))).continuous_orbit Ψ).comp (continuous_sub_right s)
  continuous_right t Ψ := by
    have heq : (fun s : ℝ ↦ secondQuantPropagator A hA t s Ψ) =
        fun s : ℝ ↦
          pvmUnitaryGroup ((dGamma A hA).spectralPVM (isSelfAdjoint_dGamma A hA)) (t - s) Ψ :=
      funext fun s ↦ (pvmUnitaryGroup_dGamma_eq_secondQuantUnitary A hA (t - s) Ψ).symm
    rw [heq]
    exact ((pvmUnitaryGroup ((dGamma A hA).spectralPVM
      (isSelfAdjoint_dGamma A hA))).continuous_orbit Ψ).comp (continuous_sub_left t)

/-- The second-quantized Stone propagator unitarily implements the one-particle Stone
propagator as a Bogoliubov transformation. -/
theorem implementsBogoliubov_secondQuantPropagator [CompleteSpace H]
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t s : ℝ) :
    ImplementsBogoliubov ((stonePropagator A hA t s).toContinuousLinearEquiv.restrictScalars ℝ)
      (secondQuantPropagator A hA t s) :=
  implementsBogoliubov_secondQuantUnitary (stonePropagator A hA t s)

/-- Scalar phase-rotation unitary `x ↦ exp(-i θ) • x` on `H`. -/
def phaseUnit (θ : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun x := Complex.exp (-Complex.I * (θ : ℂ)) • x
  invFun x := Complex.exp (Complex.I * (θ : ℂ)) • x
  map_add' x y := smul_add _ x y
  map_smul' c x := by rw [RingHom.id_apply, smul_smul, mul_comm, ← smul_smul]
  left_inv x := by
    dsimp only; rw [smul_smul, ← Complex.exp_add]
    rw [show Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 by ring, Complex.exp_zero, one_smul]
  right_inv x := by
    dsimp only; rw [smul_smul, ← Complex.exp_add]
    rw [show -Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = 0 by ring, Complex.exp_zero, one_smul]
  norm_map' x := by
    change ‖Complex.exp (-Complex.I * (θ : ℂ)) • x‖ = ‖x‖
    rw [norm_smul, show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]

theorem phaseUnit_def (θ : ℝ) :
    (phaseUnit (H := H) θ : H → H) = fun x ↦ Complex.exp (-Complex.I * (θ : ℂ)) • x := by rfl

@[simp, grind =]
theorem phaseUnit_apply (θ : ℝ) (x : H) :
    phaseUnit θ x = Complex.exp (-Complex.I * (θ : ℂ)) • x := by rfl

@[simp]
theorem phaseUnit_zero : phaseUnit (H := H) 0 = LinearIsometryEquiv.refl ℂ H := by
  ext x; simp [phaseUnit_apply]

theorem phaseUnit_trans (θ₁ θ₂ : ℝ) :
    (phaseUnit (H := H) θ₁).trans (phaseUnit θ₂) = phaseUnit (θ₁ + θ₂) := by
  ext x
  simp only [LinearIsometryEquiv.trans_apply, phaseUnit_apply, smul_smul, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Non-autonomous one-particle phase-shift propagator associated to `ω : ℝ → ℝ`:
`phaseShiftPropagator ω t s x = exp(-i ∫_s^t ω(τ) dτ) • x`. -/
def phaseShiftPropagator (ω : ℝ → ℝ) (t s : ℝ) : H ≃ₗᵢ[ℂ] H :=
  phaseUnit (∫ τ in s..t, ω τ)

theorem phaseShiftPropagator_def (ω : ℝ → ℝ) :
    phaseShiftPropagator (H := H) ω = fun t s ↦ phaseUnit (∫ τ in s..t, ω τ) := by rfl

@[simp, grind =]
theorem phaseShiftPropagator_apply (ω : ℝ → ℝ) (t s : ℝ) (x : H) :
    phaseShiftPropagator ω t s x =
      Complex.exp (-Complex.I * ((∫ τ in s..t, ω τ : ℝ) : ℂ)) • x := by rfl

/-- Non-autonomous second-quantized phase propagator `Γ(phaseShiftPropagator ω t s)`. -/
def secondQuantPhasePropagator (ω : ℝ → ℝ) (t s : ℝ) : SymFock H ≃ₗᵢ[ℂ] SymFock H :=
  secondQuantUnitary (phaseShiftPropagator ω t s)

theorem secondQuantPhasePropagator_def (ω : ℝ → ℝ) :
    secondQuantPhasePropagator (H := H) ω =
      fun t s ↦ secondQuantUnitary (phaseShiftPropagator ω t s) := by rfl

@[simp, grind =]
theorem secondQuantPhasePropagator_apply (ω : ℝ → ℝ) (t s : ℝ) (Ψ : SymFock H) :
    secondQuantPhasePropagator ω t s Ψ =
      secondQuantUnitary (phaseShiftPropagator ω t s) Ψ := by rfl

/-- Explicit sectorwise action of `secondQuantUnitary (phaseUnit θ)` on `SymFock H`. -/
theorem secondQuantUnitary_phaseUnit_apply (θ : ℝ) (Ψ : SymFock H) (n : ℕ) :
    secondQuantUnitary (phaseUnit θ) Ψ n =
      Complex.exp (-Complex.I * ((n : ℂ) * (θ : ℂ))) • (Ψ n) := by
  rw [secondQuantUnitary_apply]
  have hclm :
      (symEquiv n (phaseUnit (H := H) θ)).toContinuousLinearEquiv.toContinuousLinearMap =
        Complex.exp (-Complex.I * ((n : ℂ) * (θ : ℂ))) •
          ContinuousLinearMap.id ℂ (SymSector H n) := by
    refine ext_symSector_clm fun f ↦ ?_
    change symEquiv n (phaseUnit θ) (symPow n f) =
      Complex.exp (-Complex.I * ((n : ℂ) * (θ : ℂ))) • symPow n f
    rw [symEquiv_symPow, phaseUnit_apply, symPow_smul, ← Complex.exp_nat_mul]
    congr 2; ring
  exact DFunLike.congr_fun hclm (Ψ n)

/-- Explicit sectorwise action of `secondQuantPhasePropagator ω t s` on `SymFock H`. -/
theorem secondQuantPhasePropagator_sector_apply (ω : ℝ → ℝ) (t s : ℝ) (Ψ : SymFock H) (n : ℕ) :
    secondQuantPhasePropagator ω t s Ψ n =
      Complex.exp (-Complex.I * ((n : ℂ) * ((∫ τ in s..t, ω τ : ℝ) : ℂ))) • (Ψ n) :=
  secondQuantUnitary_phaseUnit_apply (∫ τ in s..t, ω τ) Ψ n

private theorem continuous_intervalIntegral_right {ω : ℝ → ℝ} (hω : Continuous ω) (s : ℝ) :
    Continuous (fun t : ℝ ↦ ∫ τ in s..t, ω τ) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hω.intervalIntegrable s t)
      (hω.stronglyMeasurableAtFilter volume _) hω.continuousAt).continuousAt

private theorem continuous_intervalIntegral_left {ω : ℝ → ℝ} (hω : Continuous ω) (t : ℝ) :
    Continuous (fun s : ℝ ↦ ∫ τ in s..t, ω τ) := by
  have heq : (fun s : ℝ ↦ ∫ τ in s..t, ω τ) = fun s : ℝ ↦ -(∫ τ in t..s, ω τ) :=
    funext fun s ↦ intervalIntegral.integral_symm t s
  rw [heq]
  exact (continuous_intervalIntegral_right hω t).neg

/-- For continuous `ω : ℝ → ℝ`, `phaseShiftPropagator ω` is a unitary propagator on `H`. -/
theorem isUnitaryPropagator_phaseShiftPropagator {ω : ℝ → ℝ} (hω : Continuous ω) :
    IsUnitaryPropagator (phaseShiftPropagator (H := H) ω) where
  refl t := by
    rw [phaseShiftPropagator_def]; dsimp only
    rw [intervalIntegral.integral_same, phaseUnit_zero]
  cocycle t r s x := by
    simp only [phaseShiftPropagator_apply, smul_smul, ← Complex.exp_add]
    congr 2
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hω.intervalIntegrable (μ := volume) s r) (hω.intervalIntegrable (μ := volume) r t)
    rw [← hadd]; push_cast; ring
  continuous_left s x :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_intervalIntegral_right hω s)))).smul continuous_const
  continuous_right t x :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_intervalIntegral_left hω t)))).smul continuous_const

private theorem continuous_secondQuantUnitary_phaseUnit_of_finiteParticle
    {Φ : SymFock H} (hΦ : Φ ∈ FiniteParticleSubmodule H) :
    Continuous (fun θ : ℝ ↦ secondQuantUnitary (phaseUnit θ) Φ) := by
  have hfin : {n : ℕ | Φ n ≠ 0}.Finite := (mem_finiteParticleSubmodule_iff (Ψ := Φ)).mp hΦ
  let S : Finset ℕ := hfin.toFinset
  have hdecomp : ∀ θ : ℝ, secondQuantUnitary (phaseUnit θ) Φ =
      ∑ n ∈ S, Complex.exp (-Complex.I * ((n : ℂ) * (θ : ℂ))) • sectorIncl n (Φ n) := fun θ ↦ by
    refine lp.ext (funext fun m ↦ ?_)
    rw [lp_sum_apply, secondQuantUnitary_phaseUnit_apply]
    by_cases hm : m ∈ S
    · rw [Finset.sum_eq_single m]
      · simp [sectorIncl_apply_same]
      · intro k _ hkm; simp [sectorIncl_apply_of_ne (Ne.symm hkm)]
      · intro hm'; exact absurd hm hm'
    · have hΦm : Φ m = 0 := by by_contra hne; exact hm (hfin.mem_toFinset.mpr hne)
      rw [hΦm, smul_zero]; symm
      exact Finset.sum_eq_zero fun k hk ↦ by
        simp [sectorIncl_apply_of_ne (show m ≠ k from fun h ↦ hm (h ▸ hk))]
  rw [show (fun θ : ℝ ↦ secondQuantUnitary (phaseUnit θ) Φ) =
      fun θ : ℝ ↦ ∑ n ∈ S, Complex.exp (-Complex.I * ((n : ℂ) * (θ : ℂ))) •
        sectorIncl n (Φ n) from funext hdecomp]
  refine Finset.induction_on S (by simpa using continuous_const) fun a s ha ih ↦ ?_
  have hterm : Continuous (fun θ : ℝ ↦
      Complex.exp (-Complex.I * ((a : ℂ) * (θ : ℂ))) • sectorIncl a (Φ a)) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))).smul continuous_const
  exact (Continuous.add hterm ih).congr fun θ ↦ by
    simp only [Pi.add_apply, Finset.sum_insert ha]

private theorem continuous_secondQuantUnitary_phaseUnit (Ψ : SymFock H) :
    Continuous (fun θ : ℝ ↦ secondQuantUnitary (phaseUnit θ) Ψ) := by
  rw [Metric.continuous_iff]
  intro θ₀ ε hε
  obtain ⟨Φ, hΦ_dist, hΦ_mem⟩ :=
    Metric.dense_iff.mp (dense_finiteParticleSubmodule (H := H)) Ψ (ε / 3) (by linarith)
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuous_iff.mp
    (continuous_secondQuantUnitary_phaseUnit_of_finiteParticle hΦ_mem) θ₀ (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun θ hθ ↦ ?_⟩
  have hΦ_norm : ‖Φ - Ψ‖ < ε / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hΦ_dist
  rw [dist_eq_norm]
  have h1 : ‖secondQuantUnitary (phaseUnit θ) Ψ - secondQuantUnitary (phaseUnit θ) Φ‖ =
      ‖Φ - Ψ‖ := by
    rw [← map_sub, (secondQuantUnitary (phaseUnit θ)).norm_map, norm_sub_rev]
  have h2 : ‖secondQuantUnitary (phaseUnit θ₀) Φ - secondQuantUnitary (phaseUnit θ₀) Ψ‖ =
      ‖Φ - Ψ‖ := by
    rw [← map_sub, (secondQuantUnitary (phaseUnit θ₀)).norm_map]
  have h3 : ‖secondQuantUnitary (phaseUnit θ) Φ - secondQuantUnitary (phaseUnit θ₀) Φ‖ <
      ε / 3 := by simpa [dist_eq_norm] using hδ_bound θ hθ
  have hsplit :
      secondQuantUnitary (phaseUnit θ) Ψ - secondQuantUnitary (phaseUnit θ₀) Ψ =
        (secondQuantUnitary (phaseUnit θ) Ψ - secondQuantUnitary (phaseUnit θ) Φ) +
          (secondQuantUnitary (phaseUnit θ) Φ - secondQuantUnitary (phaseUnit θ₀) Φ) +
          (secondQuantUnitary (phaseUnit θ₀) Φ - secondQuantUnitary (phaseUnit θ₀) Ψ) := by abel
  have htri1 := norm_add_le
    ((secondQuantUnitary (phaseUnit θ) Ψ - secondQuantUnitary (phaseUnit θ) Φ) +
      (secondQuantUnitary (phaseUnit θ) Φ - secondQuantUnitary (phaseUnit θ₀) Φ))
    (secondQuantUnitary (phaseUnit θ₀) Φ - secondQuantUnitary (phaseUnit θ₀) Ψ)
  have htri2 := norm_add_le
    (secondQuantUnitary (phaseUnit θ) Ψ - secondQuantUnitary (phaseUnit θ) Φ)
    (secondQuantUnitary (phaseUnit θ) Φ - secondQuantUnitary (phaseUnit θ₀) Φ)
  rw [hsplit]; linarith

/-- For continuous `ω : ℝ → ℝ`, `secondQuantPhasePropagator ω` is a unitary propagator. -/
theorem isUnitaryPropagator_secondQuantPhasePropagator {ω : ℝ → ℝ} (hω : Continuous ω) :
    IsUnitaryPropagator (secondQuantPhasePropagator (H := H) ω) where
  refl t := by
    rw [secondQuantPhasePropagator_def]; dsimp only
    rw [(isUnitaryPropagator_phaseShiftPropagator hω).refl t, secondQuantUnitary_refl]
  cocycle t r s Ψ := by
    rw [secondQuantPhasePropagator_apply, secondQuantPhasePropagator_apply,
      secondQuantUnitary_comp]
    have htr : (phaseShiftPropagator (H := H) ω r s).trans (phaseShiftPropagator ω t r) =
        phaseShiftPropagator ω t s :=
      LinearIsometryEquiv.ext fun x ↦
        (isUnitaryPropagator_phaseShiftPropagator hω).cocycle t r s x
    rw [htr, secondQuantPhasePropagator_apply]
  continuous_left s Ψ :=
    (continuous_secondQuantUnitary_phaseUnit Ψ).comp (continuous_intervalIntegral_right hω s)
  continuous_right t Ψ :=
    (continuous_secondQuantUnitary_phaseUnit Ψ).comp (continuous_intervalIntegral_left hω t)

/-- The non-autonomous second-quantized phase propagator implements the one-particle phase
propagator as a Bogoliubov transformation at every pair of times. -/
theorem implementsBogoliubov_secondQuantPhasePropagator (ω : ℝ → ℝ) (t s : ℝ) :
    ImplementsBogoliubov
      ((phaseShiftPropagator (H := H) ω t s).toContinuousLinearEquiv.restrictScalars ℝ)
      (secondQuantPhasePropagator ω t s) :=
  implementsBogoliubov_secondQuantUnitary (phaseShiftPropagator ω t s)

/-- Time-dependent number quadratic form `q(t; Φ, Ψ) = ω(t) ∑' n, n ⟪Φ n, Ψ n⟫_ℂ` on `SymFock H`,
equal to `ω(t) ⟪Φ, N Ψ⟫_ℂ` on `(numberOp).domain`. -/
def numberForm (ω : ℝ → ℝ) (t : ℝ) (Φ Ψ : SymFock H) : ℂ :=
  (ω t : ℂ) * ∑' n : ℕ, (n : ℂ) * ⟪Φ n, Ψ n⟫_ℂ

theorem numberForm_def (ω : ℝ → ℝ) (t : ℝ) :
    numberForm (H := H) ω t = fun Φ Ψ ↦ (ω t : ℂ) * ∑' n : ℕ, (n : ℂ) * ⟪Φ n, Ψ n⟫_ℂ := by rfl

@[simp, grind =]
theorem numberForm_apply_of_mem (ω : ℝ → ℝ) (t : ℝ) (Φ : SymFock H)
    {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    numberForm ω t Φ Ψ = (ω t : ℂ) * ⟪Φ, numberOp ⟨Ψ, hΨ⟩⟫_ℂ := by
  rw [numberForm_def]; dsimp only
  congr 1
  rw [← (lp.hasSum_inner Φ (numberOp ⟨Ψ, hΨ⟩)).tsum_eq]
  congr 1; funext n
  rw [numberOp_apply, inner_smul_right]

private theorem inner_numberOp_symm {Φ Ψ : SymFock H}
    (hΦ : Φ ∈ (numberOp (H := H)).domain) (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    ⟪numberOp ⟨Φ, hΦ⟩, Ψ⟫_ℂ = ⟪Φ, numberOp ⟨Ψ, hΨ⟩⟫_ℂ := by
  have hfa : (numberOp (H := H)).IsFormalAdjoint numberOp := by
    rw [numberOp_def]
    simpa [Function.comp_def] using
      fockWeightOp_isFormalAdjoint (H := H) (fun n : ℕ ↦ (n : ℂ))
  exact hfa ⟨Φ, hΦ⟩ ⟨Ψ, hΨ⟩

private theorem summable_norm_sq_fock (Φ : SymFock H) : Summable (fun n : ℕ ↦ ‖Φ n‖ ^ 2) := by
  have hmem : Memℓp (Φ : ∀ n : ℕ, SymSector H n) 2 := lp.memℓp Φ
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hmem
  simpa using hmem

private theorem hasDerivAt_sector_phase_term {ω : ℝ → ℝ} (hω : Continuous ω)
    (Φ Ψ : SymFock H) (s : ℝ) (n : ℕ) (τ : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        Complex.exp (-Complex.I * ((n : ℂ) * ((∫ v in s..u, ω v : ℝ) : ℂ))) * ⟪Φ n, Ψ n⟫_ℂ)
      ((-Complex.I * (ω τ : ℂ) * (n : ℂ) *
        Complex.exp (-Complex.I * ((n : ℂ) * ((∫ v in s..τ, ω v : ℝ) : ℂ)))) * ⟪Φ n, Ψ n⟫_ℂ)
      τ := by
  have hθ : HasDerivAt (fun u : ℝ ↦ ∫ v in s..u, ω v) (ω τ) τ :=
    intervalIntegral.integral_hasDerivAt_right (hω.intervalIntegrable s τ)
      (hω.stronglyMeasurableAtFilter volume _) hω.continuousAt
  have harg := (hθ.ofReal_comp).const_mul (-Complex.I * (n : ℂ))
  have hres := harg.cexp.mul_const (⟪Φ n, Ψ n⟫_ℂ)
  have hfun :
      (fun u : ℝ ↦
        Complex.exp (-Complex.I * ((n : ℂ) * ((∫ v in s..u, ω v : ℝ) : ℂ))) * ⟪Φ n, Ψ n⟫_ℂ) =
      (fun u : ℝ ↦
        Complex.exp ((-Complex.I * (n : ℂ)) * ((∫ v in s..u, ω v : ℝ) : ℂ)) * ⟪Φ n, Ψ n⟫_ℂ) := by
    funext u; rw [mul_assoc]
  rw [hfun]
  convert hres using 1
  rw [mul_assoc (-Complex.I) (n : ℂ)]
  ring

/-- For every continuous frequency `ω : ℝ → ℝ`, `secondQuantPhasePropagator ω` solves the
non-autonomous quadratic-form Schrödinger equation on `(numberOp).domain` with time-dependent
number form `numberForm ω`. -/
theorem isQuadraticFormPropagator_secondQuantPhasePropagator {ω : ℝ → ℝ} (hω : Continuous ω) :
    IsQuadraticFormPropagator (secondQuantPhasePropagator (H := H) ω)
      (numberOp (H := H)).domain (numberForm ω) where
  isUnitaryPropagator := isUnitaryPropagator_secondQuantPhasePropagator hω
  hermitian t Φ Ψ hΦ hΨ := by
    rw [numberForm_apply_of_mem ω t Φ hΨ, numberForm_apply_of_mem ω t Ψ hΦ]
    simp only [RCLike.star_def, map_mul, Complex.conj_ofReal, inner_conj_symm]
    rw [inner_numberOp_symm hΨ hΦ]
  mapsTo t s Ψ hΨ := secondQuantUnitary_mem_numberOp_domain _ hΨ
  hasDerivAt s t Φ Ψ hΦ hΨ := by
    obtain ⟨M, hM_bound⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn
        (hω.continuousOn (s := Set.Icc (t - 1) (t + 1)))
    have hM_nonneg : 0 ≤ M :=
      (norm_nonneg (ω t)).trans (hM_bound t ⟨by linarith, by linarith⟩)
    let g : ℕ → ℝ → ℂ := fun n u ↦
      Complex.exp (-Complex.I * ((n : ℂ) * ((∫ v in s..u, ω v : ℝ) : ℂ))) * ⟪Φ n, Ψ n⟫_ℂ
    let g' : ℕ → ℝ → ℂ := fun n u ↦
      (-Complex.I * (ω u : ℂ) * (n : ℂ) *
        Complex.exp (-Complex.I * ((n : ℂ) * ((∫ v in s..u, ω v : ℝ) : ℂ)))) * ⟪Φ n, Ψ n⟫_ℂ
    let bound : ℕ → ℝ := fun n ↦ M * ((n : ℝ) * ‖Φ n‖ * ‖Ψ n‖)
    have hbound_sum : Summable bound := by
      have hdom : Summable (fun n : ℕ ↦ M * (((n : ℝ) ^ 2 * ‖Ψ n‖ ^ 2 + ‖Φ n‖ ^ 2) / 2)) :=
        ((((mem_numberOp_domain_iff Ψ).mp hΨ).add (summable_norm_sq_fock Φ)).div_const 2).mul_left M
      refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hdom
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((n : ℝ) * ‖Ψ n‖ - ‖Φ n‖)]) hM_nonneg
    have hg'_le : ∀ n : ℕ, ∀ u ∈ Set.Ioo (t - 1) (t + 1), ‖g' n u‖ ≤ bound n := fun n u hu ↦ by
      have huM : ‖ω u‖ ≤ M := hM_bound u ⟨le_of_lt hu.1, le_of_lt hu.2⟩
      have hexp_norm :
          ‖Complex.exp (-Complex.I * ((n : ℂ) * ((∫ v in s..u, ω v : ℝ) : ℂ)))‖ = 1 := by
        rw [show -Complex.I * ((n : ℂ) * ((∫ v in s..u, ω v : ℝ) : ℂ)) =
            ((-(n : ℝ) * (∫ v in s..u, ω v) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hnorm_g' : ‖g' n u‖ = ‖ω u‖ * (n : ℝ) * ‖⟪Φ n, Ψ n⟫_ℂ‖ := by
        simp only [g', norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_natCast, hexp_norm, mul_one, Real.norm_eq_abs]
      rw [hnorm_g']
      have hcs : ‖⟪Φ n, Ψ n⟫_ℂ‖ ≤ ‖Φ n‖ * ‖Ψ n‖ := norm_inner_le_norm (Φ n) (Ψ n)
      calc ‖ω u‖ * (n : ℝ) * ‖⟪Φ n, Ψ n⟫_ℂ‖
        _ ≤ M * (n : ℝ) * (‖Φ n‖ * ‖Ψ n‖) := by gcongr
        _ = bound n := by simp only [bound]; ring
    have hinner_hasSum : ∀ u : ℝ, HasSum (fun n : ℕ ↦ g n u)
        ⟪Φ, secondQuantPhasePropagator ω u s Ψ⟫_ℂ := fun u ↦ by
      simpa only [g, secondQuantPhasePropagator_sector_apply, inner_smul_right] using
        lp.hasSum_inner (𝕜 := ℂ) Φ (secondQuantPhasePropagator ω u s Ψ)
    have ht_mem : t ∈ Set.Ioo (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
    have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hbound_sum isOpen_Ioo isPreconnected_Ioo
      (fun n u _ ↦ hasDerivAt_sector_phase_term hω Φ Ψ s n u) hg'_le ht_mem
      (hinner_hasSum t).summable ht_mem
    rw [show (fun u : ℝ ↦ ⟪Φ, secondQuantPhasePropagator ω u s Ψ⟫_ℂ) =
        fun u : ℝ ↦ ∑' n : ℕ, g n u from funext fun u ↦ (hinner_hasSum u).tsum_eq.symm]
    have hΨt : secondQuantPhasePropagator ω t s Ψ ∈ (numberOp (H := H)).domain :=
      secondQuantUnitary_mem_numberOp_domain _ hΨ
    have hderiv_eq : (∑' n : ℕ, g' n t) =
        -Complex.I * numberForm ω t Φ (secondQuantPhasePropagator ω t s Ψ) := by
      rw [numberForm_apply_of_mem ω t Φ hΨt,
        ← (lp.hasSum_inner Φ (numberOp ⟨secondQuantPhasePropagator ω t s Ψ, hΨt⟩)).tsum_eq,
        ← mul_assoc, ← tsum_mul_left]
      congr 1; funext n
      rw [numberOp_apply, secondQuantPhasePropagator_sector_apply, inner_smul_right,
        inner_smul_right]
      simp only [g']; ring
    rwa [← hderiv_eq]

end FockPropagators

/-! ### 5. Non-Degenerate Positive and Negative Propagator Witnesses -/

section PropagatorWitnesses

private theorem exp_neg_I_mul_two_ne_one : Complex.exp (-Complex.I * (2 : ℂ)) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hIm := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im] at hIm
  norm_num at hIm
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rcases le_or_gt 0 k with hk | hk
  · have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  · have hk1 : k ≤ -1 := by omega
    have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
    nlinarith

/-- Positive non-autonomous witness: `ω(t) = 1 + t²` yields a quadratic-form propagator on
`SymFock ℂ` with respect to `(numberOp).domain`. -/
theorem isQuadraticFormPropagator_secondQuantPhasePropagator_quad :
    IsQuadraticFormPropagator
      (secondQuantPhasePropagator (H := ℂ) (fun t : ℝ ↦ 1 + t ^ 2))
      (numberOp (H := ℂ)).domain
      (numberForm (H := ℂ) (fun t : ℝ ↦ 1 + t ^ 2)) :=
  isQuadraticFormPropagator_secondQuantPhasePropagator (continuous_const.add (continuous_pow 2))

/-- Non-autonomy witness: for `ω(t) = 1 + t²`, `U(1, 0) ≠ U(2, 1)` on `SymFock ℂ`. -/
theorem secondQuantPhasePropagator_quad_nonAutonomous :
    secondQuantPhasePropagator (H := ℂ) (fun t : ℝ ↦ 1 + t ^ 2) 1 0 ≠
      secondQuantPhasePropagator (H := ℂ) (fun t : ℝ ↦ 1 + t ^ 2) 2 1 := by
  intro h
  let Ψ₁ : SymFock ℂ := sectorIncl 1 (symPow 1 (1 : ℂ))
  have h1 := congrArg (fun U : SymFock ℂ ≃ₗᵢ[ℂ] SymFock ℂ ↦ U Ψ₁ 1) h
  rw [secondQuantPhasePropagator_sector_apply, secondQuantPhasePropagator_sector_apply] at h1
  simp only [Ψ₁, sectorIncl_apply_same, Nat.cast_one, one_mul] at h1
  have hne : symPow 1 (1 : ℂ) ≠ 0 := fun hz ↦ by
    have hn := norm_symPow 1 (1 : ℂ); rw [hz, norm_zero, norm_one, one_pow] at hn; norm_num at hn
  have hexp := smul_left_injective ℂ hne h1
  have hint1 : ∫ τ in (0 : ℝ)..1, (1 + τ ^ 2) = 4 / 3 := by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((continuous_pow 2).intervalIntegrable _ _), intervalIntegral.integral_const, integral_pow]
    norm_num
  have hint2 : ∫ τ in (1 : ℝ)..2, (1 + τ ^ 2) = 10 / 3 := by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((continuous_pow 2).intervalIntegrable _ _), intervalIntegral.integral_const, integral_pow]
    norm_num
  rw [hint1, hint2] at hexp
  have h2 : Complex.exp (-Complex.I * (2 : ℂ)) = 1 := by
    have hmul : Complex.exp (-Complex.I * (2 : ℂ)) =
        Complex.exp (-Complex.I * ((10 / 3 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((4 / 3 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hmul, ← hexp, ← Complex.exp_add]
    rw [show -Complex.I * ((4 / 3 : ℝ) : ℂ) + Complex.I * ((4 / 3 : ℝ) : ℂ) = 0 by ring,
      Complex.exp_zero]
  exact exp_neg_I_mul_two_ne_one h2

/-- Negative propagator witness: `(t, s) ↦ phaseUnit ((t - s)²)` on `ℂ` violates the cocycle law
and therefore fails `IsUnitaryPropagator`. -/
theorem not_isUnitaryPropagator_phaseUnit_sq :
    ¬ IsUnitaryPropagator (fun t s : ℝ ↦ phaseUnit (H := ℂ) ((t - s) ^ 2)) := by
  intro h
  have hcoc := h.cocycle 2 1 0 (1 : ℂ)
  simp only [phaseUnit_apply, smul_eq_mul, mul_one, ← Complex.exp_add] at hcoc
  have h2 : Complex.exp (-Complex.I * (2 : ℂ)) = 1 := by
    have hmul : Complex.exp (-Complex.I * (2 : ℂ)) =
        Complex.exp (-Complex.I * (((2 - 0) ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((((2 - 1) ^ 2 : ℝ) : ℂ) + (((1 - 0) ^ 2 : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hcoc' : Complex.exp (-Complex.I * (((2 - 0) ^ 2 : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((((2 - 1) ^ 2 : ℝ) : ℂ) + (((1 - 0) ^ 2 : ℝ) : ℂ))) := by
      rw [← hcoc]; congr 1; ring
    rw [hmul, hcoc', ← Complex.exp_add]
    rw [show -Complex.I * ((((2 - 1) ^ 2 : ℝ) : ℂ) + (((1 - 0) ^ 2 : ℝ) : ℂ)) +
        Complex.I * ((((2 - 1) ^ 2 : ℝ) : ℂ) + (((1 - 0) ^ 2 : ℝ) : ℂ)) = 0 by ring,
      Complex.exp_zero]
  exact exp_neg_I_mul_two_ne_one h2

end PropagatorWitnesses

end SymmetricFock

end
