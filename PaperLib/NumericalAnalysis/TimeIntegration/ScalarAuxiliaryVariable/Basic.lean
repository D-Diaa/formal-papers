/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Scalar Auxiliary Variable (SAV) Continuous Gradient-Flow Theory

Foundational real inner-product-space theory of Shen–Xu–Yang's Scalar Auxiliary Variable (SAV)
reformulation for dissipative gradient flows $\partial_t \phi = \mathcal{G}\mu$. Core operator
predicates (`IsSymmetricLinear`, `IsPosSemidefLinear`, `IsNegSemidefLinear`) are formulated on
general real linear maps `H →ₗ[ℝ] H` over any `[NormedAddCommGroup H] [InnerProductSpace ℝ H]`
without completeness or finite-dimensionality restrictions, so that both bounded Hilbert-space
operators and unbounded symmetric differential operators on smooth pre-Hilbert spaces (such as
$-\varepsilon^2 \Delta$ and $\Delta$ on smooth periodic functions) instantiate the same theorems.

## Main declarations

* `PaperLib.ScalarAuxiliaryVariable.IsSymmetricLinear`,
  `PaperLib.ScalarAuxiliaryVariable.IsPosSemidefLinear`,
  `PaperLib.ScalarAuxiliaryVariable.IsNegSemidefLinear`: symmetry, positive semidefiniteness, and
  dissipative negative semidefiniteness of `H →ₗ[ℝ] H`, with bridges to `LinearMap.IsSymmetric`,
  `LinearMap.IsPositive`, and `IsSelfAdjoint`, three-point and midpoint polarization identities,
  and Cauchy–Schwarz kernel characterization `IsNegSemidefLinear.eq_zero_of_inner_eq_zero`.
* `PaperLib.ScalarAuxiliaryVariable.freeEnergy`,
  `PaperLib.ScalarAuxiliaryVariable.savModifiedEnergy`,
  `PaperLib.ScalarAuxiliaryVariable.shiftEnergy`: original free energy
  $\frac{1}{2}\langle \phi, \mathcal{L}\phi \rangle + \mathcal{E}_1(\phi)$, quadratized SAV
  modified energy $\frac{1}{2}\langle \phi, \mathcal{L}\phi \rangle + r^2$, nonnegativity
  `savModifiedEnergy_nonneg`, exact square-root recovery `savModifiedEnergy_sqrt_eq_freeEnergy`,
  positivity shift `exists_shiftEnergy_ge_pos`, and variational-derivative gauge invariance
  `hasDerivAt_shiftEnergy_comp_iff` and `hasFDerivAt_shiftEnergy_iff`.
* `PaperLib.ScalarAuxiliaryVariable.savChemPotential`,
  `PaperLib.ScalarAuxiliaryVariable.savAuxRHS`,
  `PaperLib.ScalarAuxiliaryVariable.sav_consistency_of_continuousOn_hasDerivAt_Ioo`,
  `PaperLib.ScalarAuxiliaryVariable.sav_consistency_of_hasDerivWithinAt`: continuous SAV chemical
  potential and scalar auxiliary ODE right-hand side, together with the exact consistency theorem
  proving $r(t) = \sqrt{\mathcal{E}_1(\phi(t))}$, $\mu(t) = \mathcal{L}\phi(t) + U(\phi(t))$, and
  modified energy agreement across $[a, b]$ whenever $r(a) = \sqrt{\mathcal{E}_1(\phi(a))}$.
* `PaperLib.ScalarAuxiliaryVariable.sav_dissipation_pairing`,
  `PaperLib.ScalarAuxiliaryVariable.hasDerivAt_savModifiedEnergy`,
  `PaperLib.ScalarAuxiliaryVariable.hasDerivAt_savModifiedEnergy_clm`,
  `PaperLib.ScalarAuxiliaryVariable.antitoneOn_savModifiedEnergy`,
  `PaperLib.ScalarAuxiliaryVariable.antitoneOn_savModifiedEnergy_clm`: exact continuous SAV energy
  dissipation law $\frac{\mathrm{d}}{\mathrm{d}t}\bigl[\frac{1}{2}\langle \phi, \mathcal{L}\phi
  \rangle + r^2\bigr] = \langle \mu, \mathcal{G}\mu \rangle$ and energy monotonicity on $[a, b]$.
* `PaperLib.ScalarAuxiliaryVariable.exists_decaying_sav_trajectory`,
  `PaperLib.ScalarAuxiliaryVariable.sharpness_half_factor_savModifiedEnergy`,
  `PaperLib.ScalarAuxiliaryVariable.sharpness_negSemidef_savModifiedEnergy`: concrete
  multi-dimensional `EuclideanSpace ℝ (Fin 2)` decaying SAV trajectory and sharpness witnesses for
  the factor $\frac{1}{2}$ on $\langle \phi, \mathcal{L}\phi \rangle$ and for
  `IsNegSemidefLinear G`.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.ScalarAuxiliaryVariable

/-! ### 1. Symmetric, Positive Semidefinite, and Negative Semidefinite Linear Operators -/

section OperatorPredicates
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A real linear operator `L : H →ₗ[ℝ] H` on a real inner product space is symmetric if
`⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ` for all `x, y : H`. -/
@[expose] def IsSymmetricLinear (L : H →ₗ[ℝ] H) : Prop := ∀ x y : H, ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ

/-- Definitional unfolding of `PaperLib.ScalarAuxiliaryVariable.IsSymmetricLinear`. -/
theorem isSymmetricLinear_def (L : H →ₗ[ℝ] H) :
    IsSymmetricLinear L = ∀ x y : H, ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ := rfl

@[grind =] theorem isSymmetricLinear_iff {L : H →ₗ[ℝ] H} :
    IsSymmetricLinear L ↔ ∀ x y : H, ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ := Iff.rfl

/-- Equivalence between `IsSymmetricLinear` and Mathlib's `LinearMap.IsSymmetric`. -/
theorem isSymmetricLinear_iff_isSymmetric {L : H →ₗ[ℝ] H} :
    IsSymmetricLinear L ↔ L.IsSymmetric := Iff.rfl

/-- A real linear operator `L : H →ₗ[ℝ] H` is positive semidefinite if `0 ≤ ⟪x, L x⟫_ℝ` for all
`x : H` (without requiring symmetry). -/
@[expose] def IsPosSemidefLinear (L : H →ₗ[ℝ] H) : Prop := ∀ x : H, 0 ≤ ⟪x, L x⟫_ℝ

/-- Definitional unfolding of `PaperLib.ScalarAuxiliaryVariable.IsPosSemidefLinear`. -/
theorem isPosSemidefLinear_def (L : H →ₗ[ℝ] H) :
    IsPosSemidefLinear L = ∀ x : H, 0 ≤ ⟪x, L x⟫_ℝ := rfl

@[grind =] theorem isPosSemidefLinear_iff {L : H →ₗ[ℝ] H} :
    IsPosSemidefLinear L ↔ ∀ x : H, 0 ≤ ⟪x, L x⟫_ℝ := Iff.rfl

/-- A real linear operator `G : H →ₗ[ℝ] H` is negative semidefinite (dissipative) if
`⟪x, G x⟫_ℝ ≤ 0` for all `x : H` (without requiring symmetry). -/
@[expose] def IsNegSemidefLinear (G : H →ₗ[ℝ] H) : Prop := ∀ x : H, ⟪x, G x⟫_ℝ ≤ 0

/-- Definitional unfolding of `PaperLib.ScalarAuxiliaryVariable.IsNegSemidefLinear`. -/
theorem isNegSemidefLinear_def (G : H →ₗ[ℝ] H) :
    IsNegSemidefLinear G = ∀ x : H, ⟪x, G x⟫_ℝ ≤ 0 := rfl

@[grind =] theorem isNegSemidefLinear_iff {G : H →ₗ[ℝ] H} :
    IsNegSemidefLinear G ↔ ∀ x : H, ⟪x, G x⟫_ℝ ≤ 0 := Iff.rfl

/-- Symmetry identity `⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ` extracted from `IsSymmetricLinear`. -/
theorem IsSymmetricLinear.inner_eq {L : H →ₗ[ℝ] H} (hL : IsSymmetricLinear L) (x y : H) :
    ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ := hL x y

/-- The zero operator is symmetric. -/
theorem isSymmetricLinear_zero : IsSymmetricLinear (0 : H →ₗ[ℝ] H) := by
  simp [isSymmetricLinear_iff]

/-- The identity operator is symmetric. -/
theorem isSymmetricLinear_id : IsSymmetricLinear (LinearMap.id : H →ₗ[ℝ] H) := by
  simp [isSymmetricLinear_iff]

/-- Sum of two symmetric linear operators is symmetric. -/
theorem IsSymmetricLinear.add {L₁ L₂ : H →ₗ[ℝ] H}
    (h₁ : IsSymmetricLinear L₁) (h₂ : IsSymmetricLinear L₂) : IsSymmetricLinear (L₁ + L₂) :=
  fun x y ↦ by
    rw [LinearMap.add_apply, inner_add_left, h₁ x y, h₂ x y, ← inner_add_right, LinearMap.add_apply]

/-- Difference of two symmetric linear operators is symmetric. -/
theorem IsSymmetricLinear.sub {L₁ L₂ : H →ₗ[ℝ] H}
    (h₁ : IsSymmetricLinear L₁) (h₂ : IsSymmetricLinear L₂) : IsSymmetricLinear (L₁ - L₂) :=
  fun x y ↦ by
    rw [LinearMap.sub_apply, inner_sub_left, h₁ x y, h₂ x y, ← inner_sub_right, LinearMap.sub_apply]

/-- Negation of a symmetric linear operator is symmetric. -/
theorem IsSymmetricLinear.neg {L : H →ₗ[ℝ] H} (hL : IsSymmetricLinear L) :
    IsSymmetricLinear (-L) := fun x y ↦ by
  rw [LinearMap.neg_apply, inner_neg_left, hL x y, ← inner_neg_right, LinearMap.neg_apply]

/-- Real scalar multiple of a symmetric linear operator is symmetric. -/
theorem IsSymmetricLinear.smul {L : H →ₗ[ℝ] H} (hL : IsSymmetricLinear L) (c : ℝ) :
    IsSymmetricLinear (c • L) := fun x y ↦ by
  rw [LinearMap.smul_apply, real_inner_smul_left, hL x y, ← real_inner_smul_right,
    LinearMap.smul_apply]

/-- Square `M.comp M` of a symmetric linear operator `M` is symmetric. -/
theorem IsSymmetricLinear.comp_self {M : H →ₗ[ℝ] H} (hM : IsSymmetricLinear M) :
    IsSymmetricLinear (M.comp M) := fun x y ↦ by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hM (M x) y, hM x (M y)]

/-- Three-point BDF1 polarization identity for a symmetric linear operator `L`:
`⟪x - y, L x⟫_ℝ = (1 / 2) * (⟪x, L x⟫_ℝ - ⟪y, L y⟫_ℝ + ⟪x - y, L (x - y)⟫_ℝ)`. -/
theorem IsSymmetricLinear.inner_sub_left_eq {L : H →ₗ[ℝ] H} (hL : IsSymmetricLinear L) (x y : H) :
    ⟪x - y, L x⟫_ℝ = (1 / 2 : ℝ) * (⟪x, L x⟫_ℝ - ⟪y, L y⟫_ℝ + ⟪x - y, L (x - y)⟫_ℝ) := by
  have hsym : ⟪y, L x⟫_ℝ = ⟪x, L y⟫_ℝ := by rw [real_inner_comm, hL x y]
  rw [map_sub, inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right, hsym]; ring

/-- Midpoint Crank–Nicolson difference-of-squares identity for a symmetric linear operator `L`:
`⟪x - y, L (x + y)⟫_ℝ = ⟪x, L x⟫_ℝ - ⟪y, L y⟫_ℝ`. -/
theorem IsSymmetricLinear.inner_sub_add_eq {L : H →ₗ[ℝ] H} (hL : IsSymmetricLinear L) (x y : H) :
    ⟪x - y, L (x + y)⟫_ℝ = ⟪x, L x⟫_ℝ - ⟪y, L y⟫_ℝ := by
  have hsym : ⟪y, L x⟫_ℝ = ⟪x, L y⟫_ℝ := by rw [real_inner_comm, hL x y]
  rw [map_add, inner_sub_left, inner_add_right, inner_add_right, hsym]; ring

/-- Nonnegativity `0 ≤ ⟪x, L x⟫_ℝ` extracted from `IsPosSemidefLinear`. -/
theorem IsPosSemidefLinear.inner_nonneg {L : H →ₗ[ℝ] H} (hL : IsPosSemidefLinear L) (x : H) :
    0 ≤ ⟪x, L x⟫_ℝ := hL x

/-- Left-slot nonnegativity `0 ≤ ⟪L x, x⟫_ℝ` for `IsPosSemidefLinear L`. -/
theorem IsPosSemidefLinear.inner_nonneg_left {L : H →ₗ[ℝ] H} (hL : IsPosSemidefLinear L) (x : H) :
    0 ≤ ⟪L x, x⟫_ℝ := by rw [real_inner_comm]; exact hL x

/-- The zero operator is positive semidefinite. -/
theorem isPosSemidefLinear_zero : IsPosSemidefLinear (0 : H →ₗ[ℝ] H) := by
  simp [isPosSemidefLinear_iff]

/-- The identity operator is positive semidefinite. -/
theorem isPosSemidefLinear_id : IsPosSemidefLinear (LinearMap.id : H →ₗ[ℝ] H) := fun _ ↦ by simp

/-- Sum of positive semidefinite linear operators is positive semidefinite. -/
theorem IsPosSemidefLinear.add {L₁ L₂ : H →ₗ[ℝ] H}
    (h₁ : IsPosSemidefLinear L₁) (h₂ : IsPosSemidefLinear L₂) : IsPosSemidefLinear (L₁ + L₂) :=
  fun x ↦ by rw [LinearMap.add_apply, inner_add_right]; exact add_nonneg (h₁ x) (h₂ x)

/-- Nonnegative scalar multiple of a positive semidefinite operator is positive semidefinite. -/
theorem IsPosSemidefLinear.smul {L : H →ₗ[ℝ] H} {c : ℝ}
    (hL : IsPosSemidefLinear L) (hc : 0 ≤ c) : IsPosSemidefLinear (c • L) :=
  fun x ↦ by rw [LinearMap.smul_apply, real_inner_smul_right]; exact mul_nonneg hc (hL x)

/-- Square `M.comp M` of any symmetric operator `M` is positive semidefinite. -/
theorem IsSymmetricLinear.isPosSemidefLinear_comp_self {M : H →ₗ[ℝ] H} (hM : IsSymmetricLinear M) :
    IsPosSemidefLinear (M.comp M) := fun x ↦ by
  rw [LinearMap.comp_apply, ← hM x (M x)]; exact real_inner_self_nonneg

/-- Equivalence between Mathlib's `LinearMap.IsPositive` and `IsSymmetricLinear ∧
IsPosSemidefLinear` on a real inner product space. -/
theorem isPositive_iff_isSymmetricLinear_and_isPosSemidefLinear {L : H →ₗ[ℝ] H} :
    L.IsPositive ↔ IsSymmetricLinear L ∧ IsPosSemidefLinear L := by
  rw [LinearMap.isPositive_iff, isSymmetricLinear_iff_isSymmetric, isPosSemidefLinear_iff]
  refine and_congr_right fun hsym ↦ ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · rw [← hsym x x]; exact h x
  · rw [hsym x x]; exact h x

/-- Every positive continuous linear operator induces a positive semidefinite linear map. -/
theorem isPosSemidefLinear_of_isPositive_clm {A : H →L[ℝ] H} (hA : A.IsPositive) :
    IsPosSemidefLinear A.toLinearMap := fun x ↦ by
  rw [real_inner_comm]; exact hA.inner_nonneg_left x

/-- Nonpositivity `⟪x, G x⟫_ℝ ≤ 0` extracted from `IsNegSemidefLinear`. -/
theorem IsNegSemidefLinear.inner_nonpos {G : H →ₗ[ℝ] H} (hG : IsNegSemidefLinear G) (x : H) :
    ⟪x, G x⟫_ℝ ≤ 0 := hG x

/-- Left-slot nonpositivity `⟪G x, x⟫_ℝ ≤ 0` for `IsNegSemidefLinear G`. -/
theorem IsNegSemidefLinear.inner_nonpos_left {G : H →ₗ[ℝ] H} (hG : IsNegSemidefLinear G) (x : H) :
    ⟪G x, x⟫_ℝ ≤ 0 := by rw [real_inner_comm]; exact hG x

/-- `-G` is positive semidefinite if and only if `G` is negative semidefinite. -/
@[grind =] theorem isPosSemidefLinear_neg_iff {G : H →ₗ[ℝ] H} :
    IsPosSemidefLinear (-G) ↔ IsNegSemidefLinear G := by
  simp [isPosSemidefLinear_iff, isNegSemidefLinear_iff]

/-- `-L` is negative semidefinite if and only if `L` is positive semidefinite. -/
@[grind =] theorem isNegSemidefLinear_neg_iff {L : H →ₗ[ℝ] H} :
    IsNegSemidefLinear (-L) ↔ IsPosSemidefLinear L := by
  simp [isNegSemidefLinear_iff, isPosSemidefLinear_iff]

/-- The zero operator is negative semidefinite. -/
theorem isNegSemidefLinear_zero : IsNegSemidefLinear (0 : H →ₗ[ℝ] H) := by
  simp [isNegSemidefLinear_iff]

/-- `-LinearMap.id` is negative semidefinite (canonical $L^2$ gradient-flow mobility). -/
theorem isNegSemidefLinear_neg_id : IsNegSemidefLinear (-LinearMap.id : H →ₗ[ℝ] H) :=
  isNegSemidefLinear_neg_iff.mpr isPosSemidefLinear_id

/-- `(-c) • LinearMap.id` is negative semidefinite for any mobility constant `0 ≤ c`. -/
theorem isNegSemidefLinear_neg_smul_id {c : ℝ} (hc : 0 ≤ c) :
    IsNegSemidefLinear ((-c) • (LinearMap.id : H →ₗ[ℝ] H)) := fun _ ↦ by
  rw [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) real_inner_self_nonneg

/-- `-(M.comp M)` is negative semidefinite for any symmetric operator `M` (canonical $H^{-1}$
Cahn–Hilliard gradient-flow mobility $\mathcal{G} = -M^2$). -/
theorem IsSymmetricLinear.isNegSemidefLinear_neg_comp_self {M : H →ₗ[ℝ] H}
    (hM : IsSymmetricLinear M) : IsNegSemidefLinear (-(M.comp M)) :=
  isNegSemidefLinear_neg_iff.mpr hM.isPosSemidefLinear_comp_self

/-- Adding a skew-symmetric operator `J` (`∀ x, ⟪x, J x⟫_ℝ = 0`) preserves `IsNegSemidefLinear`. -/
theorem IsNegSemidefLinear.add_skew {G J : H →ₗ[ℝ] H}
    (hG : IsNegSemidefLinear G) (hJ : ∀ x : H, ⟪x, J x⟫_ℝ = 0) : IsNegSemidefLinear (G + J) :=
  fun x ↦ by rw [LinearMap.add_apply, inner_add_right, hJ x, add_zero]; exact hG x

/-- Cauchy–Schwarz vanishing criterion for symmetric negative semidefinite operators: if `G` is
symmetric and negative semidefinite, then `⟪v, G v⟫_ℝ = 0` implies `G v = 0`. -/
theorem IsNegSemidefLinear.eq_zero_of_inner_eq_zero {G : H →ₗ[ℝ] H} {v : H}
    (hG_sym : IsSymmetricLinear G) (hG_neg : IsNegSemidefLinear G) (hv : ⟪v, G v⟫_ℝ = 0) :
    G v = 0 := by
  set y : H := G v
  set s : ℝ := ‖y‖ ^ 2
  set c : ℝ := ⟪y, G y⟫_ℝ
  have hc : c ≤ 0 := hG_neg y
  have h1c_pos : 0 < 1 - c := by linarith
  set t : ℝ := s / (1 - c)
  have hquad : ⟪v + t • y, G (v + t • y)⟫_ℝ ≤ 0 := hG_neg (v + t • y)
  have hvy : ⟪v, G y⟫_ℝ = s := by rw [← hG_sym v y, real_inner_self_eq_norm_sq]
  have hyv : ⟪y, G v⟫_ℝ = s := real_inner_self_eq_norm_sq y
  have hexpand : ⟪v + t • y, G (v + t • y)⟫_ℝ = 2 * t * s + t ^ 2 * c := by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hv, hvy, hyv]; ring
  have hident : 2 * t * s + t ^ 2 * c = s ^ 2 * (2 - c) / (1 - c) ^ 2 := by
    dsimp only [t]; field_simp [h1c_pos.ne']; ring
  rw [hexpand, hident, div_nonpos_iff] at hquad
  have hden_pos : 0 < (1 - c) ^ 2 := sq_pos_of_pos h1c_pos
  have h2c_pos : 0 < 2 - c := by linarith
  have hs_sq_nonpos : s ^ 2 ≤ 0 := by
    rcases hquad with ⟨_, hden_le⟩ | ⟨hnum_le, _⟩
    · linarith
    · exact nonpos_of_mul_nonpos_left hnum_le h2c_pos
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (sq_eq_zero_iff.mp
    (le_antisymm hs_sq_nonpos (sq_nonneg s))))

/-- Cauchy–Schwarz vanishing criterion for symmetric positive semidefinite operators: if `L` is
symmetric and positive semidefinite, then `⟪v, L v⟫_ℝ = 0` implies `L v = 0`. -/
theorem IsPosSemidefLinear.eq_zero_of_inner_eq_zero {L : H →ₗ[ℝ] H} {v : H}
    (hL_sym : IsSymmetricLinear L) (hL_pos : IsPosSemidefLinear L) (hv : ⟪v, L v⟫_ℝ = 0) :
    L v = 0 := by
  have hneg : (-L) v = 0 :=
    (isNegSemidefLinear_neg_iff.mpr hL_pos).eq_zero_of_inner_eq_zero hL_sym.neg (by simp [hv])
  simpa using hneg

end OperatorPredicates

section SelfAdjointBridge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a complete real Hilbert space, a bounded linear operator `A : H →L[ℝ] H` induces a
symmetric linear map if and only if `A` is self-adjoint (`A† = A`). -/
theorem isSymmetricLinear_toLinearMap_iff_isSelfAdjoint {A : H →L[ℝ] H} :
    IsSymmetricLinear A.toLinearMap ↔ IsSelfAdjoint A := by
  rw [isSymmetricLinear_iff_isSymmetric, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]

/-- Every self-adjoint bounded operator `A : H →L[ℝ] H` induces a symmetric linear map. -/
theorem isSymmetricLinear_of_isSelfAdjoint {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) :
    IsSymmetricLinear A.toLinearMap := isSymmetricLinear_toLinearMap_iff_isSelfAdjoint.mpr hA

end SelfAdjointBridge

/-! ### 2. Free Energy, SAV Modified Energy, and Additive-Constant Gauge Invariance -/

section EnergiesAndGauge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The total free energy functional
$\mathcal{E}(\phi) = \frac{1}{2}\langle \phi, \mathcal{L}\phi \rangle + \mathcal{E}_1(\phi)$
splitting a quadratic linear part `L` and a nonlinear bulk energy `E₁`. -/
@[expose] noncomputable def freeEnergy (L : H →ₗ[ℝ] H) (E₁ : H → ℝ) (ϕ : H) : ℝ :=
  (1 / 2 : ℝ) * ⟪ϕ, L ϕ⟫_ℝ + E₁ ϕ

/-- Definitional unfolding of `PaperLib.ScalarAuxiliaryVariable.freeEnergy`. -/
theorem freeEnergy_def (L : H →ₗ[ℝ] H) (E₁ : H → ℝ) (ϕ : H) :
    freeEnergy L E₁ ϕ = (1 / 2 : ℝ) * ⟪ϕ, L ϕ⟫_ℝ + E₁ ϕ := rfl

@[simp, grind =] theorem freeEnergy_zero_left (E₁ : H → ℝ) (ϕ : H) :
    freeEnergy (0 : H →ₗ[ℝ] H) E₁ ϕ = E₁ ϕ := by simp [freeEnergy_def]

@[simp, grind =] theorem freeEnergy_zero_state (L : H →ₗ[ℝ] H) (E₁ : H → ℝ) :
    freeEnergy L E₁ 0 = E₁ 0 := by simp [freeEnergy_def]

/-- The quadratized SAV modified energy functional
$\widetilde{\mathcal{E}}(\phi, r) = \frac{1}{2}\langle \phi, \mathcal{L}\phi \rangle + r^2$. -/
@[expose] noncomputable def savModifiedEnergy (L : H →ₗ[ℝ] H) (ϕ : H) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ⟪ϕ, L ϕ⟫_ℝ + r ^ 2

/-- Definitional unfolding of `PaperLib.ScalarAuxiliaryVariable.savModifiedEnergy`. -/
theorem savModifiedEnergy_def (L : H →ₗ[ℝ] H) (ϕ : H) (r : ℝ) :
    savModifiedEnergy L ϕ r = (1 / 2 : ℝ) * ⟪ϕ, L ϕ⟫_ℝ + r ^ 2 := rfl

@[simp, grind =] theorem savModifiedEnergy_zero_left (ϕ : H) (r : ℝ) :
    savModifiedEnergy (0 : H →ₗ[ℝ] H) ϕ r = r ^ 2 := by simp [savModifiedEnergy_def]

@[simp, grind =] theorem savModifiedEnergy_zero_state_zero (L : H →ₗ[ℝ] H) :
    savModifiedEnergy L 0 0 = 0 := by simp [savModifiedEnergy_def]

@[simp, grind =] theorem savModifiedEnergy_neg_aux (L : H →ₗ[ℝ] H) (ϕ : H) (r : ℝ) :
    savModifiedEnergy L ϕ (-r) = savModifiedEnergy L ϕ r := by simp [savModifiedEnergy_def]

/-- When `L` is positive semidefinite, `savModifiedEnergy L ϕ r` dominates `r ^ 2`. -/
theorem sq_le_savModifiedEnergy {L : H →ₗ[ℝ] H} (hL : IsPosSemidefLinear L) (ϕ : H) (r : ℝ) :
    r ^ 2 ≤ savModifiedEnergy L ϕ r := by
  rw [savModifiedEnergy_def]
  linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (hL ϕ)]

/-- Nonnegativity of the SAV modified energy when `L` is positive semidefinite. -/
theorem savModifiedEnergy_nonneg {L : H →ₗ[ℝ] H} (hL : IsPosSemidefLinear L) (ϕ : H) (r : ℝ) :
    0 ≤ savModifiedEnergy L ϕ r := (sq_nonneg r).trans (sq_le_savModifiedEnergy hL ϕ r)

/-- A priori scalar auxiliary bound `|r| ≤ √(savModifiedEnergy L ϕ r)` when `L` is positive
semidefinite. -/
theorem abs_le_sqrt_savModifiedEnergy {L : H →ₗ[ℝ] H} (hL : IsPosSemidefLinear L) (ϕ : H) (r : ℝ) :
    |r| ≤ Real.sqrt (savModifiedEnergy L ϕ r) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_le_savModifiedEnergy hL ϕ r)

/-- Exact recovery of the original free energy when $r = \sqrt{\mathcal{E}_1(\phi)}$ and
$0 \le \mathcal{E}_1(\phi)$. -/
theorem savModifiedEnergy_sqrt_eq_freeEnergy {L : H →ₗ[ℝ] H} {E₁ : H → ℝ} {ϕ : H} (hE : 0 ≤ E₁ ϕ) :
    savModifiedEnergy L ϕ (Real.sqrt (E₁ ϕ)) = freeEnergy L E₁ ϕ := by
  rw [savModifiedEnergy_def, freeEnergy_def, Real.sq_sqrt hE]

end EnergiesAndGauge

section ShiftEnergy
variable {H : Type*}

/-- Additive-constant shift `shiftEnergy E₁ c ϕ = E₁ ϕ + c` of the bulk energy functional. -/
@[expose] def shiftEnergy (E₁ : H → ℝ) (c : ℝ) (ϕ : H) : ℝ := E₁ ϕ + c

/-- Definitional unfolding of `PaperLib.ScalarAuxiliaryVariable.shiftEnergy`. -/
theorem shiftEnergy_def (E₁ : H → ℝ) (c : ℝ) : shiftEnergy E₁ c = fun ϕ ↦ E₁ ϕ + c := rfl

@[simp, grind =] theorem shiftEnergy_apply (E₁ : H → ℝ) (c : ℝ) (ϕ : H) :
    shiftEnergy E₁ c ϕ = E₁ ϕ + c := rfl

@[simp] theorem shiftEnergy_zero (E₁ : H → ℝ) : shiftEnergy E₁ 0 = E₁ := by ext ϕ; simp

@[simp] theorem shiftEnergy_shiftEnergy (E₁ : H → ℝ) (c₁ c₂ : ℝ) :
    shiftEnergy (shiftEnergy E₁ c₁) c₂ = shiftEnergy E₁ (c₁ + c₂) := by ext ϕ; simp [add_assoc]

/-- Explicit lower-bound shift: if `B ≤ E₁ ϕ` for all `ϕ`, then `C₀ ≤ shiftEnergy E₁ (C₀ - B) ϕ`
for all `ϕ`. -/
theorem le_shiftEnergy_sub {E₁ : H → ℝ} {B C₀ : ℝ} (hB : ∀ ϕ : H, B ≤ E₁ ϕ) (ϕ : H) :
    C₀ ≤ shiftEnergy E₁ (C₀ - B) ϕ := by rw [shiftEnergy_apply]; linarith [hB ϕ]

/-- If `E₁` is bounded below by `B` and `0 < C₀`, then `E₁` admits an additive shift uniformly
bounded below by `C₀ > 0`. -/
theorem exists_shiftEnergy_ge_pos {E₁ : H → ℝ} {B C₀ : ℝ}
    (hB : ∀ ϕ : H, B ≤ E₁ ϕ) (hC₀ : 0 < C₀) :
    ∃ c : ℝ, (∀ ϕ : H, C₀ ≤ shiftEnergy E₁ c ϕ) ∧ (∀ ϕ : H, 0 < shiftEnergy E₁ c ϕ) :=
  ⟨C₀ - B, le_shiftEnergy_sub hB, fun ϕ ↦ hC₀.trans_le (le_shiftEnergy_sub hB ϕ)⟩

/-- Gateaux / chain-rule derivative invariance under `shiftEnergy E₁ c`: shifting `E₁` by a
constant `c` leaves time derivatives along any trajectory `ϕ : ℝ → H` unchanged. -/
@[simp, grind =] theorem hasDerivAt_shiftEnergy_comp_iff {E₁ : H → ℝ} {c : ℝ} {ϕ : ℝ → H}
    {d t : ℝ} : HasDerivAt (shiftEnergy E₁ c ∘ ϕ) d t ↔ HasDerivAt (E₁ ∘ ϕ) d t :=
  ⟨fun h ↦ by simpa [Function.comp_def, shiftEnergy_apply] using h.sub_const c,
   fun h ↦ by simpa [Function.comp_def, shiftEnergy_apply] using h.add_const c⟩

/-- Within-set Gateaux / chain-rule derivative invariance under `shiftEnergy E₁ c`. -/
@[simp, grind =] theorem hasDerivWithinAt_shiftEnergy_comp_iff {E₁ : H → ℝ} {c : ℝ} {ϕ : ℝ → H}
    {d : ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (shiftEnergy E₁ c ∘ ϕ) d s t ↔ HasDerivWithinAt (E₁ ∘ ϕ) d s t :=
  ⟨fun h ↦ by simpa [Function.comp_def, shiftEnergy_apply] using h.sub_const c,
   fun h ↦ by simpa [Function.comp_def, shiftEnergy_apply] using h.add_const c⟩

end ShiftEnergy

section ShiftEnergyInner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Shifting `E₁` by `c` shifts `freeEnergy L E₁` by the same additive constant `c`. -/
@[simp, grind =] theorem freeEnergy_shiftEnergy (L : H →ₗ[ℝ] H) (E₁ : H → ℝ) (c : ℝ) (ϕ : H) :
    freeEnergy L (shiftEnergy E₁ c) ϕ = freeEnergy L E₁ ϕ + c := by
  rw [freeEnergy_def, freeEnergy_def, shiftEnergy_apply, add_assoc]

/-- Fréchet variational-derivative invariance under `shiftEnergy E₁ c`: `E₁` and
`shiftEnergy E₁ c` share the exact same Riesz gradient `U ϕ` (`innerSL ℝ (U ϕ)`). -/
@[simp, grind =] theorem hasFDerivAt_shiftEnergy_iff {E₁ : H → ℝ} {c : ℝ} {f' : H →L[ℝ] ℝ} {ϕ : H} :
    HasFDerivAt (shiftEnergy E₁ c) f' ϕ ↔ HasFDerivAt E₁ f' ϕ :=
  ⟨fun h ↦ by simpa [shiftEnergy_def] using h.sub_const c,
   fun h ↦ by simpa [shiftEnergy_def] using h.add_const c⟩

/-- Chain rule bridging a Fréchet Riesz variational derivative `HasFDerivAt E₁ (innerSL ℝ (U _))`
along a differentiable curve `ϕ : ℝ → H` to `HasDerivAt (shiftEnergy E₁ c ∘ ϕ) ⟪U (ϕ t), ϕ'⟫_ℝ t`
for any additive gauge constant `c : ℝ` (including `c = 0` via `shiftEnergy_zero`). -/
theorem hasDerivAt_shiftEnergy_comp_of_hasFDerivAt_innerSL {E₁ : H → ℝ} {U : H → H} (c : ℝ)
    {ϕ : ℝ → H} {ϕ' : H} {t : ℝ}
    (hE : HasFDerivAt E₁ (innerSL ℝ (U (ϕ t))) (ϕ t)) (hϕ : HasDerivAt ϕ ϕ' t) :
    HasDerivAt (shiftEnergy E₁ c ∘ ϕ) ⟪U (ϕ t), ϕ'⟫_ℝ t := by
  rw [hasDerivAt_shiftEnergy_comp_iff]; simpa [innerSL_apply_apply] using hE.comp_hasDerivAt t hϕ

/-- Within-set chain rule bridging `HasFDerivAt E₁ (innerSL ℝ (U _))` to
`HasDerivWithinAt (shiftEnergy E₁ c ∘ ϕ) ⟪U (ϕ t), ϕ'⟫_ℝ s t` for any gauge constant `c : ℝ`. -/
theorem hasDerivWithinAt_shiftEnergy_comp_of_hasFDerivAt_innerSL {E₁ : H → ℝ} {U : H → H} (c : ℝ)
    {ϕ : ℝ → H} {ϕ' : H} {s : Set ℝ} {t : ℝ}
    (hE : HasFDerivAt E₁ (innerSL ℝ (U (ϕ t))) (ϕ t)) (hϕ : HasDerivWithinAt ϕ ϕ' s t) :
    HasDerivWithinAt (shiftEnergy E₁ c ∘ ϕ) ⟪U (ϕ t), ϕ'⟫_ℝ s t := by
  rw [hasDerivWithinAt_shiftEnergy_comp_iff]
  simpa [innerSL_apply_apply] using hE.comp_hasDerivWithinAt t hϕ

end ShiftEnergyInner

/-! ### 3. Continuous SAV PDE-ODE Trajectory and Exact Consistency -/

section ContinuousSAV
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The SAV chemical potential
$\mu(\phi, r) = \mathcal{L}\phi + \frac{r}{\sqrt{\mathcal{E}_1(\phi)}} U(\phi)$. -/
@[expose]
noncomputable def savChemPotential (L : H →ₗ[ℝ] H) (E₁ : H → ℝ) (U : H → H) (ϕ : H) (r : ℝ) : H :=
  L ϕ + (r / Real.sqrt (E₁ ϕ)) • U ϕ

/-- Definitional unfolding of `PaperLib.ScalarAuxiliaryVariable.savChemPotential`. -/
theorem savChemPotential_def (L : H →ₗ[ℝ] H) (E₁ : H → ℝ) (U : H → H) (ϕ : H) (r : ℝ) :
    savChemPotential L E₁ U ϕ r = L ϕ + (r / Real.sqrt (E₁ ϕ)) • U ϕ := rfl

@[simp, grind =] theorem savChemPotential_zero_aux (L : H →ₗ[ℝ] H) (E₁ : H → ℝ) (U : H → H)
    (ϕ : H) : savChemPotential L E₁ U ϕ 0 = L ϕ := by simp [savChemPotential_def]

/-- When `0 < E₁ ϕ` and `r = √(E₁ ϕ)`, the SAV chemical potential coincides exactly with the
original chemical potential `L ϕ + U ϕ`. -/
theorem savChemPotential_sqrt_eq {L : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H} {ϕ : H} (hE : 0 < E₁ ϕ) :
    savChemPotential L E₁ U ϕ (Real.sqrt (E₁ ϕ)) = L ϕ + U ϕ := by
  rw [savChemPotential_def, div_self (Real.sqrt_pos.mpr hE).ne', one_smul]

/-- Gauge invariance of the exact-branch SAV chemical potential under `shiftEnergy E₁ c` whenever
`0 < shiftEnergy E₁ c ϕ`. -/
theorem savChemPotential_shiftEnergy_sqrt_eq {L : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {c : ℝ} {ϕ : H} (hE : 0 < shiftEnergy E₁ c ϕ) :
    savChemPotential L (shiftEnergy E₁ c) U ϕ (Real.sqrt (shiftEnergy E₁ c ϕ)) = L ϕ + U ϕ :=
  savChemPotential_sqrt_eq hE

/-- The scalar auxiliary ODE right-hand side
$\frac{1}{2\sqrt{\mathcal{E}_1(\phi)}} \langle U(\phi), \phi' \rangle$. -/
@[expose] noncomputable def savAuxRHS (E₁ : H → ℝ) (U : H → H) (ϕ ϕ' : H) : ℝ :=
  (1 / (2 * Real.sqrt (E₁ ϕ))) * ⟪U ϕ, ϕ'⟫_ℝ

/-- Definitional unfolding of `PaperLib.ScalarAuxiliaryVariable.savAuxRHS`. -/
theorem savAuxRHS_def (E₁ : H → ℝ) (U : H → H) (ϕ ϕ' : H) :
    savAuxRHS E₁ U ϕ ϕ' = (1 / (2 * Real.sqrt (E₁ ϕ))) * ⟪U ϕ, ϕ'⟫_ℝ := rfl

@[simp, grind =] theorem savAuxRHS_zero_right (E₁ : H → ℝ) (U : H → H) (ϕ : H) :
    savAuxRHS E₁ U ϕ 0 = 0 := by simp [savAuxRHS_def]

@[simp, grind =] theorem savAuxRHS_zero_left (E₁ : H → ℝ) (ϕ ϕ' : H) :
    savAuxRHS E₁ (fun _ ↦ 0) ϕ ϕ' = 0 := by simp [savAuxRHS_def]

/-- Scaling identity `2 * r * savAuxRHS E₁ U ϕ ϕ' = (r / √(E₁ ϕ)) * ⟪U ϕ, ϕ'⟫_ℝ` when `0 < E₁ ϕ`. -/
theorem two_mul_savAuxRHS_eq {E₁ : H → ℝ} {U : H → H} {ϕ ϕ' : H} (r : ℝ) (hE : 0 < E₁ ϕ) :
    2 * r * savAuxRHS E₁ U ϕ ϕ' = (r / Real.sqrt (E₁ ϕ)) * ⟪U ϕ, ϕ'⟫_ℝ := by
  have hsqrt_ne : Real.sqrt (E₁ ϕ) ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
  rw [savAuxRHS_def]; field_simp [hsqrt_ne]

/-- Exact SAV consistency on `[a, b]` under continuity on `[a, b]` and differentiability on
`(a, b)`: if `0 < E₁ (ϕ t)` on `[a, b]`, `(E₁ ∘ ϕ)'(t) = ⟪U (ϕ t), ϕ' t⟫_ℝ` and
`r'(t) = savAuxRHS E₁ U (ϕ t) (ϕ' t)` on `(a, b)`, and `r a = √(E₁ (ϕ a))`, then across all of
`[a, b]` we have `r t = √(E₁ (ϕ t))`, `savChemPotential = L (ϕ t) + U (ϕ t)`, and
`savModifiedEnergy = freeEnergy`. -/
theorem sav_consistency_of_continuousOn_hasDerivAt_Ioo
    (L : H →ₗ[ℝ] H) {E₁ : H → ℝ} {U : H → H} {ϕ ϕ' : ℝ → H} {r : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hE_pos : ∀ t ∈ Set.Icc a b, 0 < E₁ (ϕ t))
    (hr_cont : ContinuousOn r (Set.Icc a b)) (hE_cont : ContinuousOn (E₁ ∘ ϕ) (Set.Icc a b))
    (hE_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt (E₁ ∘ ϕ) ⟪U (ϕ t), ϕ' t⟫_ℝ t)
    (hr_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt r (savAuxRHS E₁ U (ϕ t) (ϕ' t)) t)
    (hra : r a = Real.sqrt (E₁ (ϕ a))) :
    ∀ t ∈ Set.Icc a b,
      r t = Real.sqrt (E₁ (ϕ t)) ∧
      savChemPotential L E₁ U (ϕ t) (r t) = L (ϕ t) + U (ϕ t) ∧
      savModifiedEnergy L (ϕ t) (r t) = freeEnergy L E₁ (ϕ t) := by
  have hg_cont : ContinuousOn (fun t ↦ r t - Real.sqrt (E₁ (ϕ t))) (Set.Icc a b) :=
    hr_cont.sub (Real.continuous_sqrt.comp_continuousOn hE_cont)
  have hg_deriv : ∀ t ∈ interior (Set.Icc a b),
      HasDerivWithinAt (fun s ↦ r s - Real.sqrt (E₁ (ϕ s))) 0 (interior (Set.Icc a b)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hEt_ne : (E₁ ∘ ϕ) t ≠ 0 := (hE_pos t (Set.Ioo_subset_Icc_self ht)).ne'
    have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (E₁ (ϕ s)))
        (⟪U (ϕ t), ϕ' t⟫_ℝ / (2 * Real.sqrt (E₁ (ϕ t)))) t := (hE_deriv t ht).sqrt hEt_ne
    have hdiff := (hr_deriv t ht).sub hsqrt
    have hrhs : savAuxRHS E₁ U (ϕ t) (ϕ' t) -
        ⟪U (ϕ t), ϕ' t⟫_ℝ / (2 * Real.sqrt (E₁ (ϕ t))) = 0 := by
      rw [savAuxRHS_def, one_div_mul_eq_div, sub_self]
    rw [hrhs] at hdiff; exact hdiff.hasDerivWithinAt
  have hanti : AntitoneOn (fun t ↦ r t - Real.sqrt (E₁ (ϕ t))) (Set.Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hg_cont hg_deriv fun _ _ ↦ le_rfl
  have hmono : MonotoneOn (fun t ↦ r t - Real.sqrt (E₁ (ϕ t))) (Set.Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_cont hg_deriv fun _ _ ↦ le_rfl
  have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab
  intro t ht
  have hle₁ := hanti ha_mem ht ht.1
  have hle₂ := hmono ha_mem ht ht.1
  have hrt : r t = Real.sqrt (E₁ (ϕ t)) := by linarith [hra]
  exact ⟨hrt, hrt ▸ savChemPotential_sqrt_eq (hE_pos t ht),
    hrt ▸ savModifiedEnergy_sqrt_eq_freeEnergy (hE_pos t ht).le⟩

/-- Exact SAV consistency on `[a, b]` formulated directly in terms of `HasDerivWithinAt` on
`Set.Icc a b` (continuity on `[a, b]` is derived automatically from `HasDerivWithinAt`). -/
theorem sav_consistency_of_hasDerivWithinAt
    (L : H →ₗ[ℝ] H) {E₁ : H → ℝ} {U : H → H} {ϕ ϕ' : ℝ → H} {r : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hE_pos : ∀ t ∈ Set.Icc a b, 0 < E₁ (ϕ t))
    (hE_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt (E₁ ∘ ϕ) ⟪U (ϕ t), ϕ' t⟫_ℝ (Set.Icc a b) t)
    (hr_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt r (savAuxRHS E₁ U (ϕ t) (ϕ' t)) (Set.Icc a b) t)
    (hra : r a = Real.sqrt (E₁ (ϕ a))) :
    ∀ t ∈ Set.Icc a b,
      r t = Real.sqrt (E₁ (ϕ t)) ∧
      savChemPotential L E₁ U (ϕ t) (r t) = L (ϕ t) + U (ϕ t) ∧
      savModifiedEnergy L (ϕ t) (r t) = freeEnergy L E₁ (ϕ t) :=
  sav_consistency_of_continuousOn_hasDerivAt_Ioo L hab hE_pos
    (fun t ht ↦ (hr_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hE_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hE_deriv t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht ↦ (hr_deriv t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    hra

/-- Under the hypotheses of `sav_consistency_of_hasDerivWithinAt`, any SAV state trajectory
satisfying `ϕ' t = G (savChemPotential L E₁ U (ϕ t) (r t))` satisfies the exact original gradient
flow `ϕ' t = G (L (ϕ t) + U (ϕ t))` throughout `[a, b]`. -/
theorem sav_gradientFlow_eq_of_hasDerivWithinAt
    {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H} {ϕ ϕ' : ℝ → H} {r : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hE_pos : ∀ t ∈ Set.Icc a b, 0 < E₁ (ϕ t))
    (hE_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt (E₁ ∘ ϕ) ⟪U (ϕ t), ϕ' t⟫_ℝ (Set.Icc a b) t)
    (hr_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt r (savAuxRHS E₁ U (ϕ t) (ϕ' t)) (Set.Icc a b) t)
    (hra : r a = Real.sqrt (E₁ (ϕ a)))
    (hflow : ∀ t ∈ Set.Icc a b, ϕ' t = G (savChemPotential L E₁ U (ϕ t) (r t))) :
    ∀ t ∈ Set.Icc a b, ϕ' t = G (L (ϕ t) + U (ϕ t)) := fun t ht ↦ by
  rw [hflow t ht, (sav_consistency_of_hasDerivWithinAt L hab hE_pos hE_deriv hr_deriv hra t ht).2.1]

/-! ### 4. Continuous SAV Energy Dissipation Theorem -/

/-- Exact algebraic inner-product pairing identity of the SAV system: when `0 < E₁ ϕ`,
`⟪L ϕ, G μ⟫_ℝ + 2 * r * savAuxRHS E₁ U ϕ (G μ) = ⟪μ, G μ⟫_ℝ` for
`μ = savChemPotential L E₁ U ϕ r`. -/
theorem sav_dissipation_pairing (L G : H →ₗ[ℝ] H) {E₁ : H → ℝ} (U : H → H) {ϕ : H} (r : ℝ)
    (hE : 0 < E₁ ϕ) :
    ⟪L ϕ, G (savChemPotential L E₁ U ϕ r)⟫_ℝ +
        2 * r * savAuxRHS E₁ U ϕ (G (savChemPotential L E₁ U ϕ r)) =
      ⟪savChemPotential L E₁ U ϕ r, G (savChemPotential L E₁ U ϕ r)⟫_ℝ := by
  rw [two_mul_savAuxRHS_eq r hE, ← real_inner_smul_left, ← inner_add_left, ← savChemPotential_def]

/-- Continuous SAV energy dissipation theorem for general (possibly unbounded) linear operators
`L, G : H →ₗ[ℝ] H`: whenever `t ↦ ⟪ϕ t, L (ϕ t)⟫_ℝ` has derivative `2 * ⟪L (ϕ t), ϕ'⟫_ℝ`,
`r` satisfies the SAV auxiliary ODE, `ϕ' = G μ`, and `0 < E₁ (ϕ t)`, the SAV modified energy has
exact time derivative `⟪μ, G μ⟫_ℝ`. -/
theorem hasDerivAt_savModifiedEnergy {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {ϕ : ℝ → H} {ϕ' : H} {r : ℝ → ℝ} {t : ℝ} (hE : 0 < E₁ (ϕ t))
    (hLderiv : HasDerivAt (fun s ↦ ⟪ϕ s, L (ϕ s)⟫_ℝ) (2 * ⟪L (ϕ t), ϕ'⟫_ℝ) t)
    (hr : HasDerivAt r (savAuxRHS E₁ U (ϕ t) ϕ') t)
    (hϕ' : ϕ' = G (savChemPotential L E₁ U (ϕ t) (r t))) :
    HasDerivAt (fun s ↦ savModifiedEnergy L (ϕ s) (r s))
      ⟪savChemPotential L E₁ U (ϕ t) (r t), G (savChemPotential L E₁ U (ϕ t) (r t))⟫_ℝ t := by
  have hlin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪ϕ s, L (ϕ s)⟫_ℝ) ⟪L (ϕ t), ϕ'⟫_ℝ t := by
    simpa using hLderiv.const_mul (1 / 2 : ℝ)
  have hsq : HasDerivAt (fun s ↦ r s ^ 2) (2 * r t * savAuxRHS E₁ U (ϕ t) ϕ') t := by
    convert hr.mul hr using 2
    · simp [sq]
    · ring
  have hsum := hlin.add hsq
  rwa [hϕ', sav_dissipation_pairing L G U (r t) hE] at hsum

/-- Within-set version of `hasDerivAt_savModifiedEnergy` for general linear operators `L, G`. -/
theorem hasDerivWithinAt_savModifiedEnergy {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {ϕ : ℝ → H} {ϕ' : H} {r : ℝ → ℝ} {s : Set ℝ} {t : ℝ} (hE : 0 < E₁ (ϕ t))
    (hLderiv : HasDerivWithinAt (fun τ ↦ ⟪ϕ τ, L (ϕ τ)⟫_ℝ) (2 * ⟪L (ϕ t), ϕ'⟫_ℝ) s t)
    (hr : HasDerivWithinAt r (savAuxRHS E₁ U (ϕ t) ϕ') s t)
    (hϕ' : ϕ' = G (savChemPotential L E₁ U (ϕ t) (r t))) :
    HasDerivWithinAt (fun τ ↦ savModifiedEnergy L (ϕ τ) (r τ))
      ⟪savChemPotential L E₁ U (ϕ t) (r t), G (savChemPotential L E₁ U (ϕ t) (r t))⟫_ℝ s t := by
  have hlin : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * ⟪ϕ τ, L (ϕ τ)⟫_ℝ) ⟪L (ϕ t), ϕ'⟫_ℝ s t := by
    simpa using hLderiv.const_mul (1 / 2 : ℝ)
  have hsq : HasDerivWithinAt (fun τ ↦ r τ ^ 2) (2 * r t * savAuxRHS E₁ U (ϕ t) ϕ') s t := by
    convert hr.mul hr using 2
    · simp [sq]
    · ring
  have hsum := hlin.add hsq
  rwa [hϕ', sav_dissipation_pairing L G U (r t) hE] at hsum

/-- Automatic quadratic-form differentiation for a symmetric bounded operator `L : H →L[ℝ] H`
along a differentiable curve `ϕ : ℝ → H`:
`HasDerivAt (fun s ↦ ⟪ϕ s, L (ϕ s)⟫_ℝ) (2 * ⟪L (ϕ t), ϕ'⟫_ℝ) t`. -/
theorem hasDerivAt_inner_symmetric_clm {L : H →L[ℝ] H} {ϕ : ℝ → H} {ϕ' : H} {t : ℝ}
    (hL : IsSymmetricLinear L.toLinearMap) (hϕ : HasDerivAt ϕ ϕ' t) :
    HasDerivAt (fun s ↦ ⟪ϕ s, L (ϕ s)⟫_ℝ) (2 * ⟪L (ϕ t), ϕ'⟫_ℝ) t := by
  have hLϕ : HasDerivAt (fun s ↦ L (ϕ s)) (L ϕ') t := L.hasFDerivAt.comp_hasDerivAt t hϕ
  have hinner := hϕ.inner ℝ hLϕ
  have hsym₁ : ⟪ϕ t, L ϕ'⟫_ℝ = ⟪L (ϕ t), ϕ'⟫_ℝ := (hL (ϕ t) ϕ').symm
  have hsym₂ : ⟪ϕ', L (ϕ t)⟫_ℝ = ⟪L (ϕ t), ϕ'⟫_ℝ := real_inner_comm (L (ϕ t)) ϕ'
  rwa [hsym₁, hsym₂, ← two_mul] at hinner

/-- Bounded-operator specialization of the continuous SAV energy dissipation theorem: for a
symmetric continuous linear operator `L : H →L[ℝ] H`, `HasDerivAt ϕ ϕ' t` automatically yields the
exact energy dissipation rate `⟪μ, G μ⟫_ℝ`. -/
theorem hasDerivAt_savModifiedEnergy_clm {L : H →L[ℝ] H} {G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {ϕ : ℝ → H} {ϕ' : H} {r : ℝ → ℝ} {t : ℝ}
    (hL : IsSymmetricLinear L.toLinearMap) (hE : 0 < E₁ (ϕ t))
    (hϕ : HasDerivAt ϕ ϕ' t) (hr : HasDerivAt r (savAuxRHS E₁ U (ϕ t) ϕ') t)
    (hϕ' : ϕ' = G (savChemPotential L.toLinearMap E₁ U (ϕ t) (r t))) :
    HasDerivAt (fun s ↦ savModifiedEnergy L.toLinearMap (ϕ s) (r s))
      ⟪savChemPotential L.toLinearMap E₁ U (ϕ t) (r t),
        G (savChemPotential L.toLinearMap E₁ U (ϕ t) (r t))⟫_ℝ t :=
  hasDerivAt_savModifiedEnergy hE (hasDerivAt_inner_symmetric_clm hL hϕ) hr hϕ'

/-- Continuous SAV energy monotonicity (`AntitoneOn`) on `[a, b]` for general linear operators
`L, G : H →ₗ[ℝ] H` when `IsNegSemidefLinear G`. -/
theorem antitoneOn_savModifiedEnergy {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {ϕ ϕ' : ℝ → H} {r : ℝ → ℝ} {a b : ℝ} (hG : IsNegSemidefLinear G)
    (hcont : ContinuousOn (fun t ↦ savModifiedEnergy L (ϕ t) (r t)) (Set.Icc a b))
    (hE : ∀ t ∈ Set.Ioo a b, 0 < E₁ (ϕ t))
    (hLderiv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s ↦ ⟪ϕ s, L (ϕ s)⟫_ℝ) (2 * ⟪L (ϕ t), ϕ' t⟫_ℝ) t)
    (hr : ∀ t ∈ Set.Ioo a b, HasDerivAt r (savAuxRHS E₁ U (ϕ t) (ϕ' t)) t)
    (hflow : ∀ t ∈ Set.Ioo a b, ϕ' t = G (savChemPotential L E₁ U (ϕ t) (r t))) :
    AntitoneOn (fun t ↦ savModifiedEnergy L (ϕ t) (r t)) (Set.Icc a b) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun t ↦ ⟪savChemPotential L E₁ U (ϕ t) (r t), G (savChemPotential L E₁ U (ϕ t) (r t))⟫_ℝ)
    (convex_Icc a b) hcont (fun t ht ↦ ?_) (fun t _ ↦ hG (savChemPotential L E₁ U (ϕ t) (r t)))
  rw [interior_Icc] at ht
  exact (hasDerivAt_savModifiedEnergy (hE t ht) (hLderiv t ht) (hr t ht)
    (hflow t ht)).hasDerivWithinAt

/-- Continuous SAV energy monotonicity (`AntitoneOn`) on `[a, b]` for a symmetric bounded operator
`L : H →L[ℝ] H` and dissipative `G : H →ₗ[ℝ] H`. -/
theorem antitoneOn_savModifiedEnergy_clm {L : H →L[ℝ] H} {G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {ϕ ϕ' : ℝ → H} {r : ℝ → ℝ} {a b : ℝ}
    (hL : IsSymmetricLinear L.toLinearMap) (hG : IsNegSemidefLinear G)
    (hϕ_cont : ContinuousOn ϕ (Set.Icc a b)) (hr_cont : ContinuousOn r (Set.Icc a b))
    (hE : ∀ t ∈ Set.Ioo a b, 0 < E₁ (ϕ t))
    (hϕ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt ϕ (ϕ' t) t)
    (hr_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt r (savAuxRHS E₁ U (ϕ t) (ϕ' t)) t)
    (hflow : ∀ t ∈ Set.Ioo a b, ϕ' t = G (savChemPotential L.toLinearMap E₁ U (ϕ t) (r t))) :
    AntitoneOn (fun t ↦ savModifiedEnergy L.toLinearMap (ϕ t) (r t)) (Set.Icc a b) := by
  have henergy_cont : ContinuousOn (fun t ↦ savModifiedEnergy L.toLinearMap (ϕ t) (r t))
      (Set.Icc a b) :=
    (continuousOn_const.mul (hϕ_cont.inner (L.continuous.comp_continuousOn hϕ_cont))).add
      (hr_cont.pow 2)
  exact antitoneOn_savModifiedEnergy hG henergy_cont hE
    (fun t ht ↦ hasDerivAt_inner_symmetric_clm hL (hϕ_deriv t ht)) hr_deriv hflow

end ContinuousSAV

/-! ### 5. Multi-Dimensional Non-Vacuity Trajectory and Sharpness Witnesses -/

section SharpnessAndWitnesses

private noncomputable def planeBasis₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

private theorem inner_planeBasis₀_self : ⟪planeBasis₀, planeBasis₀⟫_ℝ = 1 := by simp [planeBasis₀]

private noncomputable def planeBulkE₁ (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2 + 1

private noncomputable def planeExpState (s t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.exp (s * t) • planeBasis₀

private noncomputable def planeExpVel (s t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (s * Real.exp (s * t)) • planeBasis₀

private noncomputable def planeExpAux (s t : ℝ) : ℝ :=
  Real.sqrt ((1 / 2 : ℝ) * Real.exp (2 * s * t) + 1)

private noncomputable def planeExpMobility (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := (s / 2) • LinearMap.id

private theorem sav_exp_trajectory_spec (s : ℝ) :
    let L := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    (∀ v, 1 ≤ planeBulkE₁ v) ∧
    planeExpAux s 0 = Real.sqrt (planeBulkE₁ (planeExpState s 0)) ∧
    (∀ t, HasDerivAt (planeExpState s) (planeExpVel s t) t) ∧
    (∀ t, HasDerivAt (planeBulkE₁ ∘ planeExpState s)
      ⟪id (planeExpState s t), planeExpVel s t⟫_ℝ t) ∧
    (∀ t, HasDerivAt (planeExpAux s)
      (savAuxRHS planeBulkE₁ id (planeExpState s t) (planeExpVel s t)) t) ∧
    (∀ t, planeExpVel s t =
      planeExpMobility s (savChemPotential L.toLinearMap planeBulkE₁ id
        (planeExpState s t) (planeExpAux s t))) ∧
    ⟪L (planeExpState s 0), planeExpVel s 0⟫_ℝ = s ∧
    (∀ t, savModifiedEnergy L.toLinearMap (planeExpState s t) (planeExpAux s t) =
      Real.exp (2 * s * t) + 1) := by
  intro L
  have hE_eq : ∀ t, planeBulkE₁ (planeExpState s t) = (1 / 2 : ℝ) * Real.exp (2 * s * t) + 1 := by
    intro t
    have hnorm : ‖planeExpState s t‖ ^ 2 = Real.exp (2 * s * t) := by
      rw [← real_inner_self_eq_norm_sq, planeExpState, real_inner_smul_left, real_inner_smul_right,
        inner_planeBasis₀_self, mul_one, ← Real.exp_add]; ring_nf
    rw [planeBulkE₁, hnorm]
  have hE_ge : ∀ v, 1 ≤ planeBulkE₁ v := fun v ↦ by
    rw [planeBulkE₁]; linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖v‖)]
  have hexp_deriv : ∀ t : ℝ, HasDerivAt (fun τ ↦ Real.exp (s * τ)) (s * Real.exp (s * t)) t :=
    fun t ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul s).exp
  have hexp2_deriv : ∀ t : ℝ,
      HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * Real.exp (2 * s * τ) + 1) (s * Real.exp (2 * s * t)) t := by
    intro t
    convert (((hasDerivAt_id' t).const_mul (2 * s)).exp.const_mul (1 / 2 : ℝ)).add_const 1 using 1
    ring
  have hinner_U : ∀ t : ℝ, ⟪id (planeExpState s t), planeExpVel s t⟫_ℝ =
      s * Real.exp (2 * s * t) := fun t ↦ by
    rw [id_eq, planeExpState, planeExpVel, real_inner_smul_left, real_inner_smul_right,
      inner_planeBasis₀_self, mul_one, mul_comm (Real.exp (s * t)), mul_assoc, ← Real.exp_add]
    ring_nf
  refine ⟨hE_ge, by rw [hE_eq 0, planeExpAux], fun t ↦ (hexp_deriv t).smul_const planeBasis₀,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t; rw [hinner_U t, show planeBulkE₁ ∘ planeExpState s = _ from funext hE_eq]
    exact hexp2_deriv t
  · intro t
    have hpos : (1 / 2 : ℝ) * Real.exp (2 * s * t) + 1 ≠ 0 := by positivity
    change HasDerivAt (fun y ↦ Real.sqrt ((1 / 2 : ℝ) * Real.exp (2 * s * y) + 1)) _ t
    convert (hexp2_deriv t).sqrt hpos using 1
    rw [savAuxRHS_def, hE_eq t, hinner_U t, one_div_mul_eq_div]
  · intro t
    have hr_eq : planeExpAux s t = Real.sqrt (planeBulkE₁ (planeExpState s t)) := by
      rw [hE_eq t, planeExpAux]
    rw [hr_eq, savChemPotential_sqrt_eq (zero_lt_one.trans_le (hE_ge _))]
    ext i; simp [L, planeExpMobility, planeExpState, planeExpVel]; ring
  · rw [ContinuousLinearMap.id_apply, planeExpState, planeExpVel, mul_zero, Real.exp_zero,
      one_smul, mul_one, real_inner_smul_right, inner_planeBasis₀_self, mul_one]
  · intro t
    have hr_eq : planeExpAux s t = Real.sqrt (planeBulkE₁ (planeExpState s t)) := by
      rw [hE_eq t, planeExpAux]
    rw [hr_eq, savModifiedEnergy_sqrt_eq_freeEnergy (zero_le_one.trans (hE_ge _)),
      freeEnergy_def, hE_eq t]
    dsimp only [L]
    rw [ContinuousLinearMap.coe_id, LinearMap.id_apply, planeExpState, real_inner_smul_left,
      real_inner_smul_right, inner_planeBasis₀_self, mul_one, ← Real.exp_add]
    ring_nf

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: a smooth decaying trajectory solving the
full coupled SAV PDE-ODE system with strictly decreasing SAV modified energy on `[0, 1]`. -/
theorem exists_decaying_sav_trajectory :
    ∃ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (G : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (E₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ϕ ϕ' : ℝ → EuclideanSpace ℝ (Fin 2)) (r : ℝ → ℝ),
      IsSymmetricLinear L.toLinearMap ∧ IsPosSemidefLinear L.toLinearMap ∧
      IsNegSemidefLinear G ∧ (∀ v, 1 ≤ E₁ v) ∧ r 0 = Real.sqrt (E₁ (ϕ 0)) ∧
      (∀ t, HasDerivAt ϕ (ϕ' t) t) ∧ (∀ t, HasDerivAt (E₁ ∘ ϕ) ⟪U (ϕ t), ϕ' t⟫_ℝ t) ∧
      (∀ t, HasDerivAt r (savAuxRHS E₁ U (ϕ t) (ϕ' t)) t) ∧
      (∀ t, ϕ' t = G (savChemPotential L.toLinearMap E₁ U (ϕ t) (r t))) ∧
      savModifiedEnergy L.toLinearMap (ϕ 1) (r 1) <
        savModifiedEnergy L.toLinearMap (ϕ 0) (r 0) := by
  obtain ⟨hE_ge, hr0, hϕ, hEd, hrd, hflow, _, henergy⟩ := sav_exp_trajectory_spec (-2)
  have hGn : IsNegSemidefLinear (planeExpMobility (-2)) := by
    rw [planeExpMobility, show ((-2 : ℝ) / 2) = -(1 : ℝ) by norm_num]
    exact isNegSemidefLinear_neg_smul_id zero_le_one
  refine ⟨ContinuousLinearMap.id ℝ _, planeExpMobility (-2), planeBulkE₁, id,
    planeExpState (-2), planeExpVel (-2), planeExpAux (-2),
    isSymmetricLinear_id, isPosSemidefLinear_id, hGn, hE_ge, hr0, hϕ, hEd, hrd, hflow, ?_⟩
  rw [henergy 1, henergy 0]
  linarith [Real.exp_lt_exp.mpr (by norm_num : 2 * (-2 : ℝ) * 1 < 2 * (-2 : ℝ) * 0)]

/-- Sharpness of the `1 / 2` coefficient on `⟪ϕ, L ϕ⟫_ℝ` in `savModifiedEnergy`: for every real
weight `α ≠ 1 / 2` (in particular `α = 1`), there exists a smooth SAV gradient-flow trajectory on
`EuclideanSpace ℝ (Fin 2)` with symmetric positive definite `L`, negative definite `G`, and
`E₁ ≥ 1` along which `t ↦ α * ⟪ϕ t, L (ϕ t)⟫_ℝ + r t ^ 2` does NOT have derivative `⟪μ, G μ⟫_ℝ`
at `t = 0`. -/
theorem sharpness_half_factor_savModifiedEnergy {α : ℝ} (hα : α ≠ 1 / 2) :
    ∃ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (G : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (E₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ϕ ϕ' : ℝ → EuclideanSpace ℝ (Fin 2)) (r : ℝ → ℝ),
      IsSymmetricLinear L.toLinearMap ∧ IsPosSemidefLinear L.toLinearMap ∧
      IsNegSemidefLinear G ∧ (∀ v, 1 ≤ E₁ v) ∧ r 0 = Real.sqrt (E₁ (ϕ 0)) ∧
      (∀ t, HasDerivAt ϕ (ϕ' t) t) ∧ (∀ t, HasDerivAt (E₁ ∘ ϕ) ⟪U (ϕ t), ϕ' t⟫_ℝ t) ∧
      (∀ t, HasDerivAt r (savAuxRHS E₁ U (ϕ t) (ϕ' t)) t) ∧
      (∀ t, ϕ' t = G (savChemPotential L.toLinearMap E₁ U (ϕ t) (r t))) ∧
      ¬ HasDerivAt (fun t ↦ α * ⟪ϕ t, L (ϕ t)⟫_ℝ + r t ^ 2)
          ⟪savChemPotential L.toLinearMap E₁ U (ϕ 0) (r 0),
            G (savChemPotential L.toLinearMap E₁ U (ϕ 0) (r 0))⟫_ℝ 0 := by
  let L := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  obtain ⟨hE_ge, hr0, hϕ, hEd, hrd, hflow, hinner0, _⟩ := sav_exp_trajectory_spec (-2)
  have hGn : IsNegSemidefLinear (planeExpMobility (-2)) := by
    rw [planeExpMobility, show ((-2 : ℝ) / 2) = -(1 : ℝ) by norm_num]
    exact isNegSemidefLinear_neg_smul_id zero_le_one
  refine ⟨L, planeExpMobility (-2), planeBulkE₁, id, planeExpState (-2), planeExpVel (-2),
    planeExpAux (-2), isSymmetricLinear_id, isPosSemidefLinear_id, hGn, hE_ge, hr0, hϕ, hEd, hrd,
    hflow, ?_⟩
  intro hbad
  have htrue := hasDerivAt_savModifiedEnergy_clm (L := L) isSymmetricLinear_id
    (zero_lt_one.trans_le (hE_ge _)) (hϕ 0) (hrd 0) (hflow 0)
  have hquad := hasDerivAt_inner_symmetric_clm (L := L) isSymmetricLinear_id (hϕ 0)
  have hsq : HasDerivAt (fun t ↦ planeExpAux (-2) t ^ 2)
      (2 * planeExpAux (-2) 0 *
        savAuxRHS planeBulkE₁ id (planeExpState (-2) 0) (planeExpVel (-2) 0)) 0 := by
    convert (hrd 0).mul (hrd 0) using 2
    · simp [sq]
    · ring
  have htrue_expand : HasDerivAt
      (fun t ↦ savModifiedEnergy L.toLinearMap (planeExpState (-2) t) (planeExpAux (-2) t))
      ((1 / 2 : ℝ) * (2 * ⟪L (planeExpState (-2) 0), planeExpVel (-2) 0⟫_ℝ) +
        2 * planeExpAux (-2) 0 *
          savAuxRHS planeBulkE₁ id (planeExpState (-2) 0) (planeExpVel (-2) 0)) 0 :=
    (hquad.const_mul (1 / 2 : ℝ)).add hsq
  have heq₁ := hbad.unique ((hquad.const_mul α).add hsq)
  have heq₂ := htrue.unique htrue_expand
  rw [hinner0] at heq₁ heq₂
  exact hα (by linarith)

/-- Sharpness of `IsNegSemidefLinear G` in `antitoneOn_savModifiedEnergy_clm`: when `G` is positive
definite (`G = LinearMap.id`) rather than negative semidefinite, there exists a smooth SAV
trajectory on `EuclideanSpace ℝ (Fin 2)` whose SAV modified energy is strictly increasing on
`[0, 1]`. -/
theorem sharpness_negSemidef_savModifiedEnergy :
    ∃ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (G : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (E₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ϕ ϕ' : ℝ → EuclideanSpace ℝ (Fin 2)) (r : ℝ → ℝ),
      IsSymmetricLinear L.toLinearMap ∧ IsPosSemidefLinear L.toLinearMap ∧
      ¬ IsNegSemidefLinear G ∧ (∀ v, 1 ≤ E₁ v) ∧ r 0 = Real.sqrt (E₁ (ϕ 0)) ∧
      (∀ t, HasDerivAt ϕ (ϕ' t) t) ∧ (∀ t, HasDerivAt (E₁ ∘ ϕ) ⟪U (ϕ t), ϕ' t⟫_ℝ t) ∧
      (∀ t, HasDerivAt r (savAuxRHS E₁ U (ϕ t) (ϕ' t)) t) ∧
      (∀ t, ϕ' t = G (savChemPotential L.toLinearMap E₁ U (ϕ t) (r t))) ∧
      ¬ AntitoneOn (fun t ↦ savModifiedEnergy L.toLinearMap (ϕ t) (r t)) (Set.Icc 0 1) := by
  obtain ⟨hE_ge, hr0, hϕ, hEd, hrd, hflow, _, henergy⟩ := sav_exp_trajectory_spec 2
  have hnot_neg : ¬ IsNegSemidefLinear (planeExpMobility 2) := by
    rw [isNegSemidefLinear_iff]; push Not; refine ⟨planeBasis₀, ?_⟩
    rw [planeExpMobility, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right,
      inner_planeBasis₀_self]; norm_num
  refine ⟨ContinuousLinearMap.id ℝ _, planeExpMobility 2, planeBulkE₁, id, planeExpState 2,
    planeExpVel 2, planeExpAux 2, isSymmetricLinear_id, isPosSemidefLinear_id, hnot_neg, hE_ge,
    hr0, hϕ, hEd, hrd, hflow, ?_⟩
  intro hanti
  have h01 := hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  dsimp only at h01
  rw [henergy 1, henergy 0] at h01
  linarith [Real.exp_lt_exp.mpr (by norm_num : 2 * (2 : ℝ) * 0 < 2 * (2 : ℝ) * 1)]

end SharpnessAndWitnesses

end PaperLib.ScalarAuxiliaryVariable
