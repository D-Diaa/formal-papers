module

public import PaperLib.AlgebraicGeometry.Divisor.MovingFixed
public import PaperLib.AlgebraicGeometry.Divisor.Numerical
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX

import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Limit

/-!
# Moving-Part Nefness, Height Leading Terms, and Sublevel Counting Bridges

This module connects divisor-theoretic moving-and-fixed decompositions and numerical equivalence
(`PaperLib.AlgebraicGeometry.Divisor.MovingFixed`,
`PaperLib.AlgebraicGeometry.Divisor.Numerical`) with Néron–Tate canonical heights and Northcott
sublevel finiteness (`TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic`,
`Mathlib.NumberTheory.Height.NumberField`), under standard Lean axioms.

## Main definitions

- `AlgebraicGeometry.EllipticDivisorInterop.realNumericalClass`: canonical real numerical class
  `(1 : ℝ) ⊗ₜ[ℤ] TauCeti.leftNumericalQuotientMk b D`.
- `AlgebraicGeometry.EllipticDivisorInterop.heightLeadingTerm`,
  `AlgebraicGeometry.EllipticDivisorInterop.descendHeightLeadingTerm`,
  `AlgebraicGeometry.EllipticDivisorInterop.descendHeightLeadingTermHom`: quadratic height leading
  term `lim_{n → ∞} h D (n • P) / n^2` and its descent to `TauCeti.LeftNumericalQuotient b`.
- `AlgebraicGeometry.EllipticDivisorInterop.degreePairing`,
  `AlgebraicGeometry.EllipticDivisorInterop.degreeDivisorHeight`: degree pairing on Weil divisors
  and degree-weighted naive height on an elliptic curve.

## Main results

- `AlgebraicGeometry.EllipticDivisorInterop.movingPart_isNef_numerical_bridge`: moving parts of
  linear systems lie in `TauCeti.nefCone b C` under numerical triviality of principal divisors and
  geometric avoidance positivity (with Mori-cone duality and complete linear system transfers).
- `AlgebraicGeometry.EllipticDivisorInterop.numericalEquiv_preserves_heightLeadingTerm`:
  height families additive up to `O(1)` in divisors and sub-quadratic on `TauCeti.leftRadical b`
  have numerically invariant leading terms, specializing to elliptic curves over number fields.
- `AlgebraicGeometry.EllipticDivisorInterop.fixedMoving_decomp_additive_bounds`,
  `AlgebraicGeometry.EllipticDivisorInterop.northcott_sublevel_ncard_le_of_le_add`,
  `AlgebraicGeometry.EllipticDivisorInterop.northcott_iff_of_abs_sub_le`: additive `O(1)`
  moving-fixed bounds, complete linear system height bounds, and monotone Northcott / `ncard`
  counting transfers.
- Concrete non-vacuity witnesses on `WeilDivisor.natSwapOrderSystem`, `TauCeti.fstIntPairing`,
  `TauCeti.CurveX3SubX.curve ℚ`, and `ℤ`-valued quadratic heights with `O(1)`/`O(n)` perturbations.
-/

public section

open scoped TensorProduct

namespace AlgebraicGeometry.EllipticDivisorInterop

open Filter Topology
open TauCeti.AlgebraicGeometry

/-! ## Section 1: Moving-part and nef-cone numerical bridge -/

section MovingNefBridge

section RealNumericalClassAPI

variable {L M : Type*} [AddCommGroup L] [AddCommGroup M] (b : L →ₗ[ℤ] M →ₗ[ℤ] ℤ)

/-- Canonical real numerical class `(1 : ℝ) ⊗ₜ[ℤ] TauCeti.leftNumericalQuotientMk b D`. -/
@[expose] noncomputable def realNumericalClass (D : L) :
    ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient b :=
  (1 : ℝ) ⊗ₜ[ℤ] TauCeti.leftNumericalQuotientMk b D

/-- Definitional unfolding of `realNumericalClass`. -/
theorem realNumericalClass_def (D : L) :
    realNumericalClass b D = (1 : ℝ) ⊗ₜ[ℤ] TauCeti.leftNumericalQuotientMk b D := rfl

/-- The real numerical class of `0` is `0`. -/
@[simp] theorem realNumericalClass_zero : realNumericalClass b (0 : L) = 0 := by
  simp [realNumericalClass_def]

/-- `realNumericalClass` preserves addition. -/
@[simp] theorem realNumericalClass_add (D₁ D₂ : L) :
    realNumericalClass b (D₁ + D₂) = realNumericalClass b D₁ + realNumericalClass b D₂ := by
  simp [realNumericalClass_def, TensorProduct.tmul_add]

/-- `realNumericalClass` preserves negation. -/
@[simp] theorem realNumericalClass_neg (D : L) :
    realNumericalClass b (-D) = -realNumericalClass b D := by
  simp [realNumericalClass_def, TensorProduct.tmul_neg]

/-- `realNumericalClass` preserves subtraction. -/
@[simp] theorem realNumericalClass_sub (D₁ D₂ : L) :
    realNumericalClass b (D₁ - D₂) = realNumericalClass b D₁ - realNumericalClass b D₂ := by
  simp [realNumericalClass_def, TensorProduct.tmul_sub]

/-- `realNumericalClass` preserves `ℤ`-scalar multiplication. -/
@[simp] theorem realNumericalClass_zsmul (n : ℤ) (D : L) :
    realNumericalClass b (n • D) = n • realNumericalClass b D := by
  simp only [realNumericalClass_def, map_zsmul, TensorProduct.tmul_smul]

/-- Pairing `realNumericalClass b D` via `TauCeti.realLeftNumericalPairing` yields `(b D y : ℝ)`. -/
@[simp] theorem realLeftNumericalPairing_realNumericalClass (D : L) (y : M) :
    TauCeti.realLeftNumericalPairing b (realNumericalClass b D) y = (b D y : ℝ) := by
  simp [realNumericalClass_def]

/-- Two elements have equal real numerical classes iff their difference lies in `leftRadical b`. -/
theorem realNumericalClass_eq_iff {D₁ D₂ : L} :
    realNumericalClass b D₁ = realNumericalClass b D₂ ↔ D₁ - D₂ ∈ TauCeti.leftRadical b := by
  rw [← TauCeti.leftNumericalQuotientMk_eq_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [realNumericalClass_def, h]⟩
  have hp := congrArg (TauCeti.realLeftNumericalPairing b) h
  rw [TauCeti.leftNumericalQuotientMk_eq_iff, TauCeti.mem_leftRadical_iff]
  intro y
  have hy := LinearMap.congr_fun hp y
  simp only [realLeftNumericalPairing_realNumericalClass] at hy
  simpa [sub_eq_zero] using (Int.cast_injective hy : b D₁ y = b D₂ y)

/-- The real numerical class vanishes iff the element lies in the left radical. -/
@[simp] theorem realNumericalClass_eq_zero_iff {D : L} :
    realNumericalClass b D = 0 ↔ D ∈ TauCeti.leftRadical b := by
  simpa using realNumericalClass_eq_iff b (D₁ := D) (D₂ := 0)

/-- Membership of `realNumericalClass b D` in `TauCeti.nefCone b C` is nonnegativity on `C`. -/
theorem mem_nefCone_realNumericalClass_iff {C : Set M} {D : L} :
    realNumericalClass b D ∈ TauCeti.nefCone b C ↔ ∀ y ∈ C, 0 ≤ b D y := by
  rw [TauCeti.mem_nefCone_iff]
  exact ⟨fun h y hy ↦ by exact_mod_cast by simpa using h y hy,
    fun h y hy ↦ by simp only [realLeftNumericalPairing_realNumericalClass]; exact_mod_cast h y hy⟩

end RealNumericalClassAPI

/-- Elements of `TauCeti.nefCone b C` pair nonnegatively with elements of `TauCeti.moriCone b C`
via `TauCeti.nefCone_eq_dual_moriCone`. -/
theorem baseChangePairing_nonneg_of_mem_nefCone_mem_moriCone
    {L M : Type*} [AddCommGroup L] [AddCommGroup M] (b : L →ₗ[ℤ] M →ₗ[ℤ] ℤ) {C : Set M}
    {z : ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient b} (hz : z ∈ TauCeti.nefCone b C)
    {γ : ℝ ⊗[ℤ] TauCeti.RightNumericalQuotient b} (hγ : γ ∈ TauCeti.moriCone b C) :
    0 ≤ (TauCeti.numericalPairing b).baseChangePairing ℝ z γ := by
  rw [TauCeti.nefCone_eq_dual_moriCone, PointedCone.mem_dual] at hz; simpa using hz hγ

section OrderSystemNef

variable {X G M : Type*} [AddCommGroup G] [AddCommGroup M]

/-- Linearly equivalent divisors have equal real numerical classes when principal divisors lie in
`TauCeti.leftRadical b`. -/
theorem realNumericalClass_eq_of_linearEquiv
    {b : WeilDivisor X →ₗ[ℤ] M →ₗ[ℤ] ℤ} {S : WeilDivisor.OrderSystem X G}
    (hlin : ∀ g : G, S.principalDivisor g ∈ TauCeti.leftRadical b)
    {D₁ D₂ : WeilDivisor X} (h : S.LinearlyEquivalent D₁ D₂) :
    realNumericalClass b D₁ = realNumericalClass b D₂ :=
  let ⟨g, hg⟩ := (S.linearlyEquivalent_iff_exists_principalDivisor).mp h
  (realNumericalClass_eq_iff b).mpr (hg ▸ hlin g)

/-- Recombination of moving and fixed parts in the real Néron–Severi space. -/
@[simp] theorem realNumericalClass_movingPart_add_fixedPart
    (b : WeilDivisor X →ₗ[ℤ] M →ₗ[ℤ] ℤ) (D : WeilDivisor X) (Λ : Set (WeilDivisor X)) :
    realNumericalClass b (WeilDivisor.movingPart D Λ) +
        realNumericalClass b (WeilDivisor.fixedPart Λ) = realNumericalClass b D := by
  rw [← realNumericalClass_add, WeilDivisor.movingPart_def, sub_add_cancel]

section NefConsequences

variable {b : WeilDivisor X →ₗ[ℤ] M →ₗ[ℤ] ℤ} {S : WeilDivisor.OrderSystem X G}
variable (hlin : ∀ g : G, S.principalDivisor g ∈ TauCeti.leftRadical b) {C : Set M}
variable (havoid : ∀ y ∈ C, ∃ x : X,
  ∀ E : WeilDivisor X, 0 ≤ E → WeilDivisor.coeff E x = 0 → 0 ≤ b E y)
include hlin havoid

/-- A divisor carrying a mobile linear system lies in `TauCeti.nefCone b C` under numerical
triviality of principal divisors and geometric avoidance positivity on `C`. -/
theorem mem_nefCone_of_isMobileSystem {D : WeilDivisor X} {Λ : Set (WeilDivisor X)}
    (hΛ : S.IsLinearSystem D Λ) (hmob : WeilDivisor.IsMobileSystem Λ) :
    realNumericalClass b D ∈ TauCeti.nefCone b C := by
  rw [mem_nefCone_realNumericalClass_iff]
  intro y hy
  obtain ⟨x, hx⟩ := havoid y hy
  obtain ⟨E, hE, hEx⟩ := (WeilDivisor.isMobileSystem_iff_forall_exists_coeff_eq_zero.mp hmob).2 x
  have hcls := congrArg (fun z ↦ TauCeti.realLeftNumericalPairing b z y)
    (realNumericalClass_eq_of_linearEquiv hlin
      (S.linearlyEquivalent_of_mem_completeLinearSystem (hΛ.2 hE)))
  simp only [realLeftNumericalPairing_realNumericalClass] at hcls
  rw [Int.cast_injective hcls]
  exact hx E (S.nonneg_of_mem_completeLinearSystem (hΛ.2 hE)) hEx

/-- **Moving-part / nef-cone numerical bridge.** Under numerical triviality of principal divisors
and geometric avoidance positivity on `C`, `WeilDivisor.movingPart D Λ` lies in
`TauCeti.nefCone b C` for every linear system `Λ` of `D`. -/
theorem movingPart_isNef_numerical_bridge {D : WeilDivisor X} {Λ : Set (WeilDivisor X)}
    (hΛ : S.IsLinearSystem D Λ) :
    (1 : ℝ) ⊗ₜ[ℤ] TauCeti.leftNumericalQuotientMk b (WeilDivisor.movingPart D Λ) ∈
      TauCeti.nefCone b C := by
  rw [← realNumericalClass_def]
  exact mem_nefCone_of_isMobileSystem hlin havoid
    (WeilDivisor.OrderSystem.isLinearSystem_movingSystem hΛ)
    (WeilDivisor.isMobileSystem_movingSystem hΛ.isEffectiveSystem)

/-- In any `S.IsMovingFixedDecomposition D Λ M_div Z`, `M_div` lies in `TauCeti.nefCone b C`. -/
theorem mem_nefCone_of_isMovingFixedDecomposition {D : WeilDivisor X} {Λ : Set (WeilDivisor X)}
    {M_div Z : WeilDivisor X} (hdec : S.IsMovingFixedDecomposition D Λ M_div Z) :
    realNumericalClass b M_div ∈ TauCeti.nefCone b C := by
  rw [hdec.moving_eq_movingPart, realNumericalClass_def]
  exact movingPart_isNef_numerical_bridge hlin havoid hdec.1

/-- If `realNumericalClass b (WeilDivisor.fixedPart Λ) ∈ TauCeti.nefCone b C`, then
`realNumericalClass b D ∈ TauCeti.nefCone b C`. -/
theorem mem_nefCone_of_fixedPart_mem_nefCone {D : WeilDivisor X} {Λ : Set (WeilDivisor X)}
    (hΛ : S.IsLinearSystem D Λ)
    (hfix : realNumericalClass b (WeilDivisor.fixedPart Λ) ∈ TauCeti.nefCone b C) :
    realNumericalClass b D ∈ TauCeti.nefCone b C := by
  rw [← realNumericalClass_movingPart_add_fixedPart b D Λ]
  refine (TauCeti.nefCone b C).add_mem ?_ hfix
  rw [realNumericalClass_def]; exact movingPart_isNef_numerical_bridge hlin havoid hΛ

/-- The real numerical class of `WeilDivisor.movingPart D Λ` pairs nonnegatively against every
`γ ∈ TauCeti.moriCone b C`. -/
theorem baseChangePairing_movingPart_nonneg_of_mem_moriCone
    {D : WeilDivisor X} {Λ : Set (WeilDivisor X)} (hΛ : S.IsLinearSystem D Λ)
    {γ : ℝ ⊗[ℤ] TauCeti.RightNumericalQuotient b} (hγ : γ ∈ TauCeti.moriCone b C) :
    0 ≤ (TauCeti.numericalPairing b).baseChangePairing ℝ
      (realNumericalClass b (WeilDivisor.movingPart D Λ)) γ :=
  baseChangePairing_nonneg_of_mem_nefCone_mem_moriCone b
    (by rw [realNumericalClass_def]; exact movingPart_isNef_numerical_bridge hlin havoid hΛ) hγ

end NefConsequences

end OrderSystemNef

section CompleteLinearSystemNumericalTransfer

variable {X G M : Type*} [AddCommGroup G] [AddCommGroup M]
variable {b : WeilDivisor X →ₗ[ℤ] M →ₗ[ℤ] ℤ} (S : WeilDivisor.OrderSystem X G)

/-- If every point divisor `ofPoint x` pairs nonnegatively with `y`, then every effective divisor
`E ≥ 0` pairs nonnegatively with `y`. -/
theorem pairing_nonneg_of_nonneg_of_point_nonneg {y : M}
    (hpt : ∀ x : X, 0 ≤ b (WeilDivisor.ofPoint x) y) {E : WeilDivisor X} (hE : 0 ≤ E) :
    0 ≤ b E y := by
  have hsum : E = E.sum fun x a ↦ a • WeilDivisor.ofPoint x := by
    conv_lhs => rw [← Finsupp.sum_single E]
    exact Finsupp.sum_congr fun x _ ↦ WeilDivisor.single_eq_zsmul_ofPoint x (E x)
  rw [hsum, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_nonneg (WeilDivisor.coeff_nonneg hE x) (hpt x)

/-- Numerical subadditivity of fixed parts of complete linear systems against `y` pairing
nonnegatively with effective divisors. -/
theorem pairing_fixedPart_completeLinearSystem_add_le {y : M}
    (hy : ∀ E : WeilDivisor X, 0 ≤ E → 0 ≤ b E y) {D₁ D₂ : WeilDivisor X}
    (h₁ : (S.completeLinearSystem D₁).Nonempty) (h₂ : (S.completeLinearSystem D₂).Nonempty) :
    b (WeilDivisor.fixedPart (S.completeLinearSystem (D₁ + D₂))) y ≤
      b (WeilDivisor.fixedPart (S.completeLinearSystem D₁)) y +
        b (WeilDivisor.fixedPart (S.completeLinearSystem D₂)) y := by
  have h0 := hy _ (sub_nonneg.mpr (S.fixedPart_completeLinearSystem_add_le h₁ h₂))
  rwa [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, sub_nonneg] at h0

/-- Numerical superadditivity of moving parts of complete linear systems against `y` pairing
nonnegatively with effective divisors. -/
theorem pairing_add_movingPart_completeLinearSystem_le {y : M}
    (hy : ∀ E : WeilDivisor X, 0 ≤ E → 0 ≤ b E y) {D₁ D₂ : WeilDivisor X}
    (h₁ : (S.completeLinearSystem D₁).Nonempty) (h₂ : (S.completeLinearSystem D₂).Nonempty) :
    b (WeilDivisor.movingPart D₁ (S.completeLinearSystem D₁)) y +
        b (WeilDivisor.movingPart D₂ (S.completeLinearSystem D₂)) y ≤
      b (WeilDivisor.movingPart (D₁ + D₂) (S.completeLinearSystem (D₁ + D₂))) y := by
  have h0 := hy _ (sub_nonneg.mpr (S.add_movingPart_completeLinearSystem_le h₁ h₂))
  rwa [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, sub_nonneg] at h0

/-- Mori-cone dual transfer of fixed-part subadditivity under effective-divisor positivity on
`C`. -/
theorem baseChangePairing_fixedPart_completeLinearSystem_add_le_of_mem_moriCone {C : Set M}
    (hC : ∀ y ∈ C, ∀ E : WeilDivisor X, 0 ≤ E → 0 ≤ b E y) {D₁ D₂ : WeilDivisor X}
    (h₁ : (S.completeLinearSystem D₁).Nonempty) (h₂ : (S.completeLinearSystem D₂).Nonempty)
    {γ : ℝ ⊗[ℤ] TauCeti.RightNumericalQuotient b} (hγ : γ ∈ TauCeti.moriCone b C) :
    (TauCeti.numericalPairing b).baseChangePairing ℝ
        (realNumericalClass b (WeilDivisor.fixedPart (S.completeLinearSystem (D₁ + D₂)))) γ ≤
      (TauCeti.numericalPairing b).baseChangePairing ℝ
        (realNumericalClass b (WeilDivisor.fixedPart (S.completeLinearSystem D₁)) +
          realNumericalClass b (WeilDivisor.fixedPart (S.completeLinearSystem D₂))) γ := by
  have hdiff : realNumericalClass b (WeilDivisor.fixedPart (S.completeLinearSystem D₁) +
      WeilDivisor.fixedPart (S.completeLinearSystem D₂) -
      WeilDivisor.fixedPart (S.completeLinearSystem (D₁ + D₂))) ∈ TauCeti.nefCone b C :=
    (mem_nefCone_realNumericalClass_iff b).mpr fun y hy ↦
      hC y hy _ (sub_nonneg.mpr (S.fixedPart_completeLinearSystem_add_le h₁ h₂))
  have hdual := baseChangePairing_nonneg_of_mem_nefCone_mem_moriCone b hdiff hγ
  rwa [realNumericalClass_sub, realNumericalClass_add, map_sub, LinearMap.sub_apply,
    sub_nonneg] at hdual

/-- Mori-cone dual transfer of moving-part superadditivity under effective-divisor positivity on
`C`. -/
theorem baseChangePairing_add_movingPart_completeLinearSystem_le_of_mem_moriCone {C : Set M}
    (hC : ∀ y ∈ C, ∀ E : WeilDivisor X, 0 ≤ E → 0 ≤ b E y) {D₁ D₂ : WeilDivisor X}
    (h₁ : (S.completeLinearSystem D₁).Nonempty) (h₂ : (S.completeLinearSystem D₂).Nonempty)
    {γ : ℝ ⊗[ℤ] TauCeti.RightNumericalQuotient b} (hγ : γ ∈ TauCeti.moriCone b C) :
    (TauCeti.numericalPairing b).baseChangePairing ℝ
        (realNumericalClass b (WeilDivisor.movingPart D₁ (S.completeLinearSystem D₁)) +
          realNumericalClass b (WeilDivisor.movingPart D₂ (S.completeLinearSystem D₂))) γ ≤
      (TauCeti.numericalPairing b).baseChangePairing ℝ
        (realNumericalClass b (WeilDivisor.movingPart (D₁ + D₂)
          (S.completeLinearSystem (D₁ + D₂)))) γ := by
  have hdiff : realNumericalClass b
      (WeilDivisor.movingPart (D₁ + D₂) (S.completeLinearSystem (D₁ + D₂)) -
        (WeilDivisor.movingPart D₁ (S.completeLinearSystem D₁) +
          WeilDivisor.movingPart D₂ (S.completeLinearSystem D₂))) ∈ TauCeti.nefCone b C :=
    (mem_nefCone_realNumericalClass_iff b).mpr fun y hy ↦
      hC y hy _ (sub_nonneg.mpr (S.add_movingPart_completeLinearSystem_le h₁ h₂))
  have hdual := baseChangePairing_nonneg_of_mem_nefCone_mem_moriCone b hdiff hγ
  rwa [realNumericalClass_sub, realNumericalClass_add, map_sub, LinearMap.sub_apply,
    sub_nonneg] at hdual

/-- Avoidance-point refinement: moving-part superadditivity holds against `y` when the fixed parts
of `|D₁|` and `|D₂|` vanish at an avoidance point `x`. -/
theorem pairing_add_movingPart_completeLinearSystem_le_of_avoidance {y : M} {x : X}
    (hx : ∀ E : WeilDivisor X, 0 ≤ E → WeilDivisor.coeff E x = 0 → 0 ≤ b E y)
    {D₁ D₂ : WeilDivisor X}
    (h₁ : (S.completeLinearSystem D₁).Nonempty) (h₂ : (S.completeLinearSystem D₂).Nonempty)
    (hx₁ : WeilDivisor.coeff (WeilDivisor.fixedPart (S.completeLinearSystem D₁)) x = 0)
    (hx₂ : WeilDivisor.coeff (WeilDivisor.fixedPart (S.completeLinearSystem D₂)) x = 0) :
    b (WeilDivisor.movingPart D₁ (S.completeLinearSystem D₁)) y +
        b (WeilDivisor.movingPart D₂ (S.completeLinearSystem D₂)) y ≤
      b (WeilDivisor.movingPart (D₁ + D₂) (S.completeLinearSystem (D₁ + D₂))) y := by
  let E := WeilDivisor.movingPart (D₁ + D₂) (S.completeLinearSystem (D₁ + D₂)) -
    (WeilDivisor.movingPart D₁ (S.completeLinearSystem D₁) +
      WeilDivisor.movingPart D₂ (S.completeLinearSystem D₂))
  obtain ⟨E₁, hE₁⟩ := h₁; obtain ⟨E₂, hE₂⟩ := h₂
  have hne₁₂ : (S.completeLinearSystem (D₁ + D₂)).Nonempty :=
    ⟨E₁ + E₂, S.mem_completeLinearSystem.mpr
      ⟨add_nonneg (S.nonneg_of_mem_completeLinearSystem hE₁)
        (S.nonneg_of_mem_completeLinearSystem hE₂),
      WeilDivisor.OrderSystem.LinearlyEquivalent.add S
        (S.linearlyEquivalent_of_mem_completeLinearSystem hE₁)
        (S.linearlyEquivalent_of_mem_completeLinearSystem hE₂)⟩⟩
  have hZ₁₂_eff := WeilDivisor.fixedPart_nonneg
    (S.isEffectiveSystem_of_subset_completeLinearSystem hne₁₂ Set.Subset.rfl)
  have hZ_le := S.fixedPart_completeLinearSystem_add_le ⟨E₁, hE₁⟩ ⟨E₂, hE₂⟩
  have hcoeffE : WeilDivisor.coeff E x = 0 := by
    have h0 := WeilDivisor.coeff_nonneg hZ₁₂_eff x
    have hle := WeilDivisor.coeff_le_coeff hZ_le x
    simp only [E, WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_movingPart] at *
    omega
  have hnonneg :=
    hx E (sub_nonneg.mpr (S.add_movingPart_completeLinearSystem_le ⟨E₁, hE₁⟩ ⟨E₂, hE₂⟩)) hcoeffE
  rwa [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, sub_nonneg] at hnonneg

end CompleteLinearSystemNumericalTransfer

end MovingNefBridge

/-! ## Section 2: Numerical equivalence and quadratic height leading terms -/

section NumericalHeightLeadingTerm

section AsymptoticGrowth

/-- A real sequence growing at most linearly (`|φ n| ≤ A * n + B`) satisfies `φ n / n^2 → 0`. -/
theorem tendsto_div_sq_zero_of_abs_le_linear (φ : ℕ → ℝ)
    (hlin : ∃ A B : ℝ, ∀ n : ℕ, |φ n| ≤ A * (n : ℝ) + B) :
    Filter.Tendsto (fun n : ℕ ↦ φ n / (n : ℝ) ^ 2) Filter.atTop (nhds 0) := by
  obtain ⟨A, B, hAB⟩ := hlin
  have hA := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := A)
  have hB := tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop) (a := B)
  refine squeeze_zero_norm' ?_ (by simpa using hA.add hB)
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hn_pos),
    div_le_iff₀ (sq_pos_of_pos hn_pos)]
  calc |φ n| ≤ A * (n : ℝ) + B := hAB n
    _ = (A / (n : ℝ) + B / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']

/-- A bounded real sequence (`|φ n| ≤ C`) satisfies `φ n / n^2 → 0`. -/
theorem tendsto_div_sq_zero_of_abs_le (φ : ℕ → ℝ) (hbdd : ∃ C : ℝ, ∀ n : ℕ, |φ n| ≤ C) :
    Filter.Tendsto (fun n : ℕ ↦ φ n / (n : ℝ) ^ 2) Filter.atTop (nhds 0) :=
  let ⟨C, hC⟩ := hbdd
  tendsto_div_sq_zero_of_abs_le_linear φ ⟨0, C, fun n ↦ by simpa using hC n⟩

/-- A function `f : P_ty → ℝ` additive up to `O(1)` grows at most linearly along `n • P`. -/
theorem abs_nsmul_le_linear_of_abs_add_sub_le {P_ty : Type*} [AddCommGroup P_ty]
    (f : P_ty → ℝ) (hadd : ∃ C : ℝ, ∀ P Q : P_ty, |f (P + Q) - (f P + f Q)| ≤ C) (P : P_ty) :
    ∃ A B : ℝ, ∀ n : ℕ, |f (n • P)| ≤ A * (n : ℝ) + B := by
  obtain ⟨C, hC⟩ := hadd
  have h0 : |f 0| ≤ C := by
    have hz := hC 0 0
    rwa [add_zero, show f 0 - (f 0 + f 0) = -f 0 by ring, abs_neg] at hz
  refine ⟨|f P| + C, C, fun n ↦ ?_⟩
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have hstep := hC (n • P) P
    rw [add_nsmul, one_nsmul]
    have htri := abs_add_le (f (n • P + P) - (f (n • P) + f P)) (f (n • P) + f P)
    rw [show f (n • P + P) - (f (n • P) + f P) + (f (n • P) + f P) = f (n • P + P) by ring]
      at htri
    have h2 := abs_add_le (f (n • P)) (f P); push_cast; linarith

/-- A function `f : P_ty → ℝ` additive up to `O(1)` satisfies `f (n • P) / n^2 → 0`. -/
theorem tendsto_nsmul_div_sq_zero_of_abs_add_sub_le {P_ty : Type*} [AddCommGroup P_ty]
    (f : P_ty → ℝ) (hadd : ∃ C : ℝ, ∀ P Q : P_ty, |f (P + Q) - (f P + f Q)| ≤ C) (P : P_ty) :
    Filter.Tendsto (fun n : ℕ ↦ f (n • P) / (n : ℝ) ^ 2) Filter.atTop (nhds 0) :=
  tendsto_div_sq_zero_of_abs_le_linear _ (abs_nsmul_le_linear_of_abs_add_sub_le f hadd P)

end AsymptoticGrowth

section LeadingTermPreservation

private theorem tendsto_div_sq_error_zero {C : ℝ} {u v : ℕ → ℝ} (hC : ∀ n : ℕ, |u n - v n| ≤ C) :
    Filter.Tendsto (fun n : ℕ ↦ u n / (n : ℝ) ^ 2 - v n / (n : ℝ) ^ 2) Filter.atTop (nhds 0) := by
  have hlimC := tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop) (a := C)
  refine squeeze_zero_norm' ?_ hlimC
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn)
  rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right (hC n) hn_pos.le

/-- Bounded `O(1)` height variation across numerically equivalent divisors when `h` is bounded
on `TauCeti.leftRadical b`. -/
theorem exists_abs_sub_le_of_numericalEquiv
    {P_ty L M : Type*} [AddCommGroup L] [AddCommGroup M]
    (b : L →ₗ[ℤ] M →ₗ[ℤ] ℤ) (h : L → P_ty → ℝ)
    (hadd : ∀ D₁ D₂ : L, ∃ C : ℝ, ∀ P : P_ty, |h (D₁ + D₂) P - (h D₁ P + h D₂ P)| ≤ C)
    (hbdd : ∀ D ∈ TauCeti.leftRadical b, ∃ C : ℝ, ∀ P : P_ty, |h D P| ≤ C) {D₁ D₂ : L}
    (hnum : TauCeti.leftNumericalQuotientMk b D₁ = TauCeti.leftNumericalQuotientMk b D₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : P_ty, |h D₁ P - h D₂ P| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := hadd D₂ (D₁ - D₂)
  obtain ⟨C₂, hC₂⟩ := hbdd (D₁ - D₂) ((TauCeti.leftNumericalQuotientMk_eq_iff b D₁ D₂).mp hnum)
  refine ⟨max (C₁ + C₂) 0, le_max_right _ _, fun P ↦ le_trans ?_ (le_max_left _ _)⟩
  have h1 := hC₁ P; rw [add_sub_cancel] at h1
  have h2 := hC₂ P
  rw [abs_le] at h1 h2 ⊢; constructor <;> linarith

/-- The quadratic height leading term `lim_{n → ∞} h D (n • P) / n^2`. -/
@[expose] noncomputable def heightLeadingTerm {P_ty L : Type*} [AddCommGroup P_ty]
    (h : L → P_ty → ℝ) (D : L) (P : P_ty) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ ↦ h D (n • P) / (n : ℝ) ^ 2

/-- Definitional unfolding of `heightLeadingTerm`. -/
theorem heightLeadingTerm_def {P_ty L : Type*} [AddCommGroup P_ty]
    (h : L → P_ty → ℝ) (D : L) (P : P_ty) :
    heightLeadingTerm h D P =
      Filter.limUnder Filter.atTop fun n : ℕ ↦ h D (n • P) / (n : ℝ) ^ 2 := rfl

/-- Whenever the normalized height sequence converges to `L₀`, `heightLeadingTerm h D P = L₀`. -/
theorem heightLeadingTerm_eq_of_tendsto {P_ty L : Type*} [AddCommGroup P_ty]
    {h : L → P_ty → ℝ} {D : L} {P : P_ty} {L₀ : ℝ}
    (htend : Filter.Tendsto (fun n : ℕ ↦ h D (n • P) / (n : ℝ) ^ 2) Filter.atTop (nhds L₀)) :
    heightLeadingTerm h D P = L₀ := htend.limUnder_eq

section LeadingTermWithParams

variable {P_ty L M : Type*} [AddCommGroup P_ty] [AddCommGroup L] [AddCommGroup M]
variable (b : L →ₗ[ℤ] M →ₗ[ℤ] ℤ) (h : L → P_ty → ℝ)
variable (hadd : ∀ D₁ D₂ : L, ∃ C : ℝ, ∀ P : P_ty, |h (D₁ + D₂) P - (h D₁ P + h D₂ P)| ≤ C)
include hadd

/-- **Numerical equivalence preserves quadratic height leading terms.** -/
theorem numericalEquiv_preserves_heightLeadingTerm
    (hsubquad : ∀ D ∈ TauCeti.leftRadical b, ∀ P : P_ty,
      Filter.Tendsto (fun n : ℕ ↦ h D (n • P) / (n : ℝ) ^ 2) Filter.atTop (nhds 0))
    {D₁ D₂ : L}
    (hnum : TauCeti.leftNumericalQuotientMk b D₁ = TauCeti.leftNumericalQuotientMk b D₂)
    {P : P_ty} {L₀ : ℝ}
    (htend : Filter.Tendsto (fun n : ℕ ↦ h D₁ (n • P) / (n : ℝ) ^ 2) Filter.atTop (nhds L₀)) :
    Filter.Tendsto (fun n : ℕ ↦ h D₂ (n • P) / (n : ℝ) ^ 2) Filter.atTop (nhds L₀) := by
  have hR : D₂ - D₁ ∈ TauCeti.leftRadical b := by
    simpa [neg_sub] using
      (TauCeti.leftRadical b).neg_mem ((TauCeti.leftNumericalQuotientMk_eq_iff b D₁ D₂).mp hnum)
  obtain ⟨C, hC⟩ := hadd D₁ (D₂ - D₁)
  have herr := tendsto_div_sq_error_zero (u := fun n ↦ h D₂ (n • P))
    (v := fun n ↦ h D₁ (n • P) + h (D₂ - D₁) (n • P))
    (fun n ↦ by simpa [add_sub_cancel] using hC (n • P))
  have hsum : Filter.Tendsto (fun n : ℕ ↦ (h D₁ (n • P) + h (D₂ - D₁) (n • P)) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (L₀ + 0)) := by simpa [add_div] using htend.add (hsubquad _ hR P)
  have hcomb := herr.add hsum; rw [zero_add, add_zero] at hcomb
  exact hcomb.congr (fun n ↦ by ring)

/-- Variant of `numericalEquiv_preserves_heightLeadingTerm` under `O(1)` boundedness on
`TauCeti.leftRadical b`. -/
theorem numericalEquiv_preserves_heightLeadingTerm_of_bdd
    (hbdd : ∀ D ∈ TauCeti.leftRadical b, ∃ C : ℝ, ∀ P : P_ty, |h D P| ≤ C) {D₁ D₂ : L}
    (hnum : TauCeti.leftNumericalQuotientMk b D₁ = TauCeti.leftNumericalQuotientMk b D₂)
    {P : P_ty} {L₀ : ℝ}
    (htend : Filter.Tendsto (fun n : ℕ ↦ h D₁ (n • P) / (n : ℝ) ^ 2) Filter.atTop (nhds L₀)) :
    Filter.Tendsto (fun n : ℕ ↦ h D₂ (n • P) / (n : ℝ) ^ 2) Filter.atTop (nhds L₀) :=
  numericalEquiv_preserves_heightLeadingTerm b h hadd
    (fun D hD P ↦ let ⟨C, hC⟩ := hbdd D hD
      tendsto_div_sq_zero_of_abs_le _ ⟨C, fun n ↦ hC (n • P)⟩) hnum htend

/-- Variant of `numericalEquiv_preserves_heightLeadingTerm` under `O(n)` linear growth on
`TauCeti.leftRadical b`. -/
theorem numericalEquiv_preserves_heightLeadingTerm_of_linear
    (hlin : ∀ D ∈ TauCeti.leftRadical b, ∀ P : P_ty,
      ∃ A B : ℝ, ∀ n : ℕ, |h D (n • P)| ≤ A * (n : ℝ) + B) {D₁ D₂ : L}
    (hnum : TauCeti.leftNumericalQuotientMk b D₁ = TauCeti.leftNumericalQuotientMk b D₂)
    {P : P_ty} {L₀ : ℝ}
    (htend : Filter.Tendsto (fun n : ℕ ↦ h D₁ (n • P) / (n : ℝ) ^ 2) Filter.atTop (nhds L₀)) :
    Filter.Tendsto (fun n : ℕ ↦ h D₂ (n • P) / (n : ℝ) ^ 2) Filter.atTop (nhds L₀) :=
  numericalEquiv_preserves_heightLeadingTerm b h hadd
    (fun D hD P ↦ tendsto_div_sq_zero_of_abs_le_linear _ (hlin D hD P)) hnum htend

omit b in
/-- Additivity of the quadratic height leading term limit for divisor sums. -/
theorem tendsto_heightLeadingTerm_add {D₁ D₂ : L} {P : P_ty} {L₁ L₂ : ℝ}
    (h₁ : Filter.Tendsto (fun n : ℕ ↦ h D₁ (n • P) / (n : ℝ) ^ 2) Filter.atTop (nhds L₁))
    (h₂ : Filter.Tendsto (fun n : ℕ ↦ h D₂ (n • P) / (n : ℝ) ^ 2) Filter.atTop (nhds L₂)) :
    Filter.Tendsto (fun n : ℕ ↦ h (D₁ + D₂) (n • P) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (L₁ + L₂)) := by
  obtain ⟨C, hC⟩ := hadd D₁ D₂
  have herr := tendsto_div_sq_error_zero (fun n ↦ hC (n • P))
  have hsum : Filter.Tendsto (fun n : ℕ ↦ (h D₁ (n • P) + h D₂ (n • P)) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (L₁ + L₂)) := by simpa [add_div] using h₁.add h₂
  have hcomb := herr.add hsum; rw [zero_add] at hcomb
  exact hcomb.congr (fun n ↦ by ring)

omit b in
/-- `heightLeadingTerm` vanishes at `0` when `h` is additive up to `O(1)`. -/
theorem heightLeadingTerm_zero (P : P_ty) : heightLeadingTerm h 0 P = 0 := by
  obtain ⟨C, hC⟩ := hadd 0 0
  refine heightLeadingTerm_eq_of_tendsto (tendsto_div_sq_zero_of_abs_le _ ⟨C, fun n ↦ ?_⟩)
  have hz := hC (n • P)
  rwa [zero_add, show h 0 (n • P) - (h 0 (n • P) + h 0 (n • P)) = -h 0 (n • P) by ring, abs_neg]
    at hz

omit b in
/-- Additivity of `heightLeadingTerm` under convergence of both summands. -/
theorem heightLeadingTerm_add {D₁ D₂ : L} {P : P_ty} {L₁ L₂ : ℝ}
    (h₁ : Filter.Tendsto (fun n : ℕ ↦ h D₁ (n • P) / (n : ℝ) ^ 2) Filter.atTop (nhds L₁))
    (h₂ : Filter.Tendsto (fun n : ℕ ↦ h D₂ (n • P) / (n : ℝ) ^ 2) Filter.atTop (nhds L₂)) :
    heightLeadingTerm h (D₁ + D₂) P = heightLeadingTerm h D₁ P + heightLeadingTerm h D₂ P := by
  rw [heightLeadingTerm_eq_of_tendsto h₁, heightLeadingTerm_eq_of_tendsto h₂]
  exact heightLeadingTerm_eq_of_tendsto (tendsto_heightLeadingTerm_add h hadd h₁ h₂)

section SubquadParams

variable (hsubquad : ∀ D ∈ TauCeti.leftRadical b, ∀ P : P_ty,
  Filter.Tendsto (fun n : ℕ ↦ h D (n • P) / (n : ℝ) ^ 2) Filter.atTop (nhds 0))
include hsubquad

/-- Equality of `heightLeadingTerm` across numerically equivalent divisors. -/
theorem heightLeadingTerm_eq_of_numericalEquiv {D₁ D₂ : L}
    (hnum : TauCeti.leftNumericalQuotientMk b D₁ = TauCeti.leftNumericalQuotientMk b D₂)
    {P : P_ty} {L₀ : ℝ}
    (htend : Filter.Tendsto (fun n : ℕ ↦ h D₁ (n • P) / (n : ℝ) ^ 2) Filter.atTop (nhds L₀)) :
    heightLeadingTerm h D₁ P = heightLeadingTerm h D₂ P := by
  have htend₂ := numericalEquiv_preserves_heightLeadingTerm b h hadd hsubquad hnum htend
  rw [heightLeadingTerm_eq_of_tendsto htend, heightLeadingTerm_eq_of_tendsto htend₂]

omit hadd hsubquad in
/-- Canonical descent of `heightLeadingTerm` to `TauCeti.LeftNumericalQuotient b`. -/
@[expose] noncomputable def descendHeightLeadingTerm
    (q : TauCeti.LeftNumericalQuotient b) (P : P_ty) : ℝ :=
  heightLeadingTerm h (Classical.choose (TauCeti.leftNumericalQuotientMk_surjective b q)) P

omit hadd hsubquad in
/-- Definitional unfolding of `descendHeightLeadingTerm`. -/
theorem descendHeightLeadingTerm_def (q : TauCeti.LeftNumericalQuotient b) (P : P_ty) :
    descendHeightLeadingTerm b h q P = heightLeadingTerm h
      (Classical.choose (TauCeti.leftNumericalQuotientMk_surjective b q)) P := rfl

/-- Evaluation of `descendHeightLeadingTerm` on `TauCeti.leftNumericalQuotientMk b D`. -/
theorem descendHeightLeadingTerm_mk {D : L} {P : P_ty} {L₀ : ℝ}
    (htend : Filter.Tendsto (fun n : ℕ ↦ h D (n • P) / (n : ℝ) ^ 2) Filter.atTop (nhds L₀)) :
    descendHeightLeadingTerm b h (TauCeti.leftNumericalQuotientMk b D) P =
      heightLeadingTerm h D P :=
  (heightLeadingTerm_eq_of_numericalEquiv b h hadd hsubquad (Classical.choose_spec
    (TauCeti.leftNumericalQuotientMk_surjective b
      (TauCeti.leftNumericalQuotientMk b D))).symm htend).symm

section DescendedHom

variable (P : P_ty) (hconv : ∀ D : L, ∃ L₀ : ℝ,
  Filter.Tendsto (fun n : ℕ ↦ h D (n • P) / (n : ℝ) ^ 2) Filter.atTop (nhds L₀))
include hconv

/-- Descended `ℤ`-linear leading-term functional `TauCeti.LeftNumericalQuotient b →ₗ[ℤ] ℝ`. -/
noncomputable def descendHeightLeadingTermHom : TauCeti.LeftNumericalQuotient b →ₗ[ℤ] ℝ :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun q ↦ descendHeightLeadingTerm b h q P
      map_zero' := by
        obtain ⟨L₀, hL₀⟩ := hconv 0
        rw [← map_zero (TauCeti.leftNumericalQuotientMk b),
          descendHeightLeadingTerm_mk b h hadd hsubquad hL₀]
        exact heightLeadingTerm_zero h hadd P
      map_add' := fun q₁ q₂ ↦ by
        obtain ⟨D₁, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective b q₁
        obtain ⟨D₂, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective b q₂
        obtain ⟨L₁, hL₁⟩ := hconv D₁; obtain ⟨L₂, hL₂⟩ := hconv D₂
        obtain ⟨L₁₂, hL₁₂⟩ := hconv (D₁ + D₂)
        rw [← map_add, descendHeightLeadingTerm_mk b h hadd hsubquad hL₁₂,
          descendHeightLeadingTerm_mk b h hadd hsubquad hL₁,
          descendHeightLeadingTerm_mk b h hadd hsubquad hL₂]
        exact heightLeadingTerm_add h hadd hL₁ hL₂ }

/-- Evaluation of `descendHeightLeadingTermHom` on a quotient class. -/
@[simp] theorem descendHeightLeadingTermHom_mk (D : L) :
    descendHeightLeadingTermHom b h hadd hsubquad P hconv (TauCeti.leftNumericalQuotientMk b D) =
      heightLeadingTerm h D P :=
  let ⟨_, hL₀⟩ := hconv D; descendHeightLeadingTerm_mk b h hadd hsubquad hL₀

/-- Uniqueness of `descendHeightLeadingTermHom`. -/
theorem descendHeightLeadingTermHom_unique (φ : TauCeti.LeftNumericalQuotient b →ₗ[ℤ] ℝ)
    (hφ : ∀ D : L, φ (TauCeti.leftNumericalQuotientMk b D) = heightLeadingTerm h D P) :
    φ = descendHeightLeadingTermHom b h hadd hsubquad P hconv := by
  apply LinearMap.ext; intro q
  obtain ⟨D, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective b q
  rw [hφ, descendHeightLeadingTermHom_mk]

end DescendedHom

end SubquadParams

end LeadingTermWithParams

end LeadingTermPreservation

section EllipticSpecialization

/-- Any `h' : W.toAffine.Point → ℝ` within `o(n^2)` of `naiveHeight` on an elliptic curve over
a number field has quadratic leading term `P.canonicalHeight`. -/
theorem tendsto_nsmul_div_sq_eq_canonicalHeight_of_sub_naiveHeight_isLittleO
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {W : WeierstrassCurve K} [W.IsElliptic] (h' : W.toAffine.Point → ℝ) (P : W.toAffine.Point)
    (ho : Filter.Tendsto
      (fun n : ℕ ↦ (h' (n • P) - (n • P).naiveHeight) / (n : ℝ) ^ 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ h' (n • P) / (n : ℝ) ^ 2)
      Filter.atTop (nhds P.canonicalHeight) := by
  have hsum := ho.add (WeierstrassCurve.Affine.Point.tendsto_naiveHeight_nsmul_div_sq P)
  rw [zero_add] at hsum; exact hsum.congr (fun n ↦ by ring)

/-- Any `h' : W.toAffine.Point → ℝ` within `O(1)` of `naiveHeight` has leading term
`P.canonicalHeight`. -/
theorem tendsto_nsmul_div_sq_eq_canonicalHeight_of_abs_sub_naiveHeight_le
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {W : WeierstrassCurve K} [W.IsElliptic] (h' : W.toAffine.Point → ℝ)
    (hbdd : ∃ C : ℝ, ∀ P : W.toAffine.Point, |h' P - P.naiveHeight| ≤ C)
    (P : W.toAffine.Point) :
    Filter.Tendsto (fun n : ℕ ↦ h' (n • P) / (n : ℝ) ^ 2)
      Filter.atTop (nhds P.canonicalHeight) :=
  let ⟨C, hC⟩ := hbdd
  tendsto_nsmul_div_sq_eq_canonicalHeight_of_sub_naiveHeight_isLittleO h' P
    (tendsto_div_sq_zero_of_abs_le (fun n ↦ h' (n • P) - (n • P).naiveHeight)
      ⟨C, fun n ↦ hC (n • P)⟩)

/-- The unweighted degree pairing `WeilDivisor X →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ`. -/
@[expose] noncomputable def degreePairing (X : Type*) : WeilDivisor X →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ :=
  (LinearMap.mul ℤ ℤ).comp WeilDivisor.degree.toIntLinearMap

/-- Definitional unfolding of `degreePairing`. -/
theorem degreePairing_def (X : Type*) :
    degreePairing X = (LinearMap.mul ℤ ℤ).comp WeilDivisor.degree.toIntLinearMap := rfl

/-- Evaluation of `degreePairing X`. -/
@[simp] theorem degreePairing_apply (X : Type*) (D : WeilDivisor X) (m : ℤ) :
    degreePairing X D m = WeilDivisor.degree D * m := rfl

/-- Membership in `TauCeti.leftRadical (degreePairing X)` is vanishing of `WeilDivisor.degree`. -/
theorem mem_leftRadical_degreePairing_iff (X : Type*) (D : WeilDivisor X) :
    D ∈ TauCeti.leftRadical (degreePairing X) ↔ WeilDivisor.degree D = 0 := by
  rw [TauCeti.mem_leftRadical_iff]
  exact ⟨fun h ↦ by simpa using h 1, fun h m ↦ by simp [h]⟩

/-- Numerical equivalence for `degreePairing X` is equality of `WeilDivisor.degree`. -/
theorem leftNumericalQuotientMk_degreePairing_eq_iff (X : Type*) {D₁ D₂ : WeilDivisor X} :
    TauCeti.leftNumericalQuotientMk (degreePairing X) D₁ =
        TauCeti.leftNumericalQuotientMk (degreePairing X) D₂ ↔
      WeilDivisor.degree D₁ = WeilDivisor.degree D₂ := by
  rw [TauCeti.leftNumericalQuotientMk_eq_iff, mem_leftRadical_degreePairing_iff,
    WeilDivisor.degree_sub, sub_eq_zero]

/-- Degree-weighted divisor naive height `(WeilDivisor.degree D : ℝ) * P.naiveHeight`. -/
@[expose] noncomputable def degreeDivisorHeight
    {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    (W : WeierstrassCurve K) (X : Type*) (D : WeilDivisor X) (P : W.toAffine.Point) : ℝ :=
  (WeilDivisor.degree D : ℝ) * P.naiveHeight

/-- Definitional unfolding of `degreeDivisorHeight`. -/
theorem degreeDivisorHeight_def {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    (W : WeierstrassCurve K) (X : Type*) (D : WeilDivisor X) (P : W.toAffine.Point) :
    degreeDivisorHeight W X D P = (WeilDivisor.degree D : ℝ) * P.naiveHeight := rfl

/-- `degreeDivisorHeight` is additive in `D`. -/
@[simp] theorem degreeDivisorHeight_add {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    (W : WeierstrassCurve K) (X : Type*) (D₁ D₂ : WeilDivisor X) (P : W.toAffine.Point) :
    degreeDivisorHeight W X (D₁ + D₂) P =
      degreeDivisorHeight W X D₁ P + degreeDivisorHeight W X D₂ P := by
  simp only [degreeDivisorHeight_def, WeilDivisor.degree_add, Int.cast_add, add_mul]

/-- Over a number field, `(WeilDivisor.degree D : ℝ) * P.naiveHeight` has quadratic leading term
`(WeilDivisor.degree D : ℝ) * P.canonicalHeight`. -/
theorem tendsto_degreeDivisorHeight_nsmul_div_sq
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {W : WeierstrassCurve K} [W.IsElliptic] (X : Type*)
    (D : WeilDivisor X) (P : W.toAffine.Point) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((WeilDivisor.degree D : ℝ) * (n • P).naiveHeight) / (n : ℝ) ^ 2)
      Filter.atTop (nhds ((WeilDivisor.degree D : ℝ) * P.canonicalHeight)) :=
  ((WeierstrassCurve.Affine.Point.tendsto_naiveHeight_nsmul_div_sq P).const_mul
    (WeilDivisor.degree D : ℝ)).congr (fun n ↦ by ring)

/-- Degree-weighted divisor heights have leading term invariant under numerical equivalence for
`degreePairing X`. -/
theorem degreeDivisorHeight_leadingTerm_invariant_of_numericalEquiv
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {W : WeierstrassCurve K} [W.IsElliptic] (X : Type*) {D₁ D₂ : WeilDivisor X}
    (hnum : TauCeti.leftNumericalQuotientMk (degreePairing X) D₁ =
      TauCeti.leftNumericalQuotientMk (degreePairing X) D₂)
    (P : W.toAffine.Point) :
    (WeilDivisor.degree D₁ : ℝ) * P.canonicalHeight =
        (WeilDivisor.degree D₂ : ℝ) * P.canonicalHeight ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ((WeilDivisor.degree D₂ : ℝ) * (n • P).naiveHeight) / (n : ℝ) ^ 2)
        Filter.atTop (nhds ((WeilDivisor.degree D₁ : ℝ) * P.canonicalHeight)) := by
  have hdeg := (leftNumericalQuotientMk_degreePairing_eq_iff X).mp hnum
  have htend₁ := tendsto_degreeDivisorHeight_nsmul_div_sq (W := W) X D₁ P
  have htend₂ := numericalEquiv_preserves_heightLeadingTerm (degreePairing X)
    (fun D (P' : W.toAffine.Point) ↦ (WeilDivisor.degree D : ℝ) * P'.naiveHeight)
    (fun A B ↦ ⟨0, fun Q ↦ by simp [WeilDivisor.degree_add, Int.cast_add, add_mul]⟩)
    (fun D hD Q ↦ by
      have hd0 : WeilDivisor.degree D = 0 := (mem_leftRadical_degreePairing_iff X D).mp hD
      simp [hd0])
    hnum htend₁
  exact ⟨by rw [hdeg], htend₂⟩

end EllipticSpecialization

end NumericalHeightLeadingTerm

/-! ## Section 3: Moving-fixed additive bounds and monotone sublevel counting transfer -/

section MovingFixedNorthcottTransfer

section DecompositionHeightBounds

variable {X G P_ty : Type*} [AddCommGroup G]
variable (h : WeilDivisor X → P_ty → ℝ)
variable (hadd : ∀ D₁ D₂ : WeilDivisor X, ∃ C : ℝ, ∀ P : P_ty,
  |h (D₁ + D₂) P - (h D₁ P + h D₂ P)| ≤ C)
include hadd

/-- **Two-sided additive `O(1)` moving-fixed decomposition bound.** -/
theorem fixedMoving_decomp_additive_bounds
    {S : WeilDivisor.OrderSystem X G} {D : WeilDivisor X} {Λ : Set (WeilDivisor X)}
    {M_div Z : WeilDivisor X} (hdec : S.IsMovingFixedDecomposition D Λ M_div Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : P_ty, |h D P - (h M_div P + h Z P)| ≤ C :=
  let ⟨C₀, hC₀⟩ := hadd M_div Z
  ⟨max C₀ 0, le_max_right _ _, fun P ↦ le_trans (hdec.2.1 ▸ hC₀ P) (le_max_left _ _)⟩

/-- One-sided lower-boundedness transfer: when `h Z` is bounded below on `U`,
`h M_div P ≤ h D P + C'` on `U`. -/
theorem fixedMoving_decomp_le_add_of_bddBelow
    {S : WeilDivisor.OrderSystem X G} {D : WeilDivisor X} {Λ : Set (WeilDivisor X)}
    {M_div Z : WeilDivisor X} (hdec : S.IsMovingFixedDecomposition D Λ M_div Z)
    {U : Set P_ty} (hbddZ : ∃ B : ℝ, ∀ P ∈ U, B ≤ h Z P) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ P ∈ U, h M_div P ≤ h D P + C' := by
  obtain ⟨C, _, hC⟩ := fixedMoving_decomp_additive_bounds h hadd hdec
  obtain ⟨B, hB⟩ := hbddZ
  exact ⟨max (C - B) 0, le_max_right _ _, fun P hP ↦ by
    linarith [(abs_le.mp (hC P)).1, hB P hP, le_max_left (C - B) 0]⟩

/-- Equivalence across all members `E ∈ Λ` when `h` is linearly invariant up to `O(1)`. -/
theorem movingFixed_mem_bounds_of_linearlyInvariant
    {S : WeilDivisor.OrderSystem X G} {D : WeilDivisor X} {Λ : Set (WeilDivisor X)}
    {M_div Z : WeilDivisor X} (hdec : S.IsMovingFixedDecomposition D Λ M_div Z)
    (hlin_inv : ∀ A B : WeilDivisor X, S.LinearlyEquivalent A B →
      ∃ C : ℝ, ∀ P : P_ty, |h A P - h B P| ≤ C)
    {E : WeilDivisor X} (hE : E ∈ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : P_ty, |h E P - (h M_div P + h Z P)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ :=
    hlin_inv E D (S.linearlyEquivalent_of_mem_completeLinearSystem (hdec.1.2 hE)).symm
  obtain ⟨C₂, _, hC₂⟩ := fixedMoving_decomp_additive_bounds h hadd hdec
  refine ⟨max (C₁ + C₂) 0, le_max_right _ _, fun P ↦ le_trans ?_ (le_max_left _ _)⟩
  have h1 := hC₁ P; have h2 := hC₂ P
  rw [abs_le] at h1 h2 ⊢; constructor <;> linarith

/-- Order monotonicity of heights up to `O(1)` when effective divisors have `O(1)`-nonnegative
heights on `U`. -/
theorem height_le_of_le_add_const {U : Set P_ty}
    (heff : ∀ E : WeilDivisor X, 0 ≤ E → ∃ C : ℝ, ∀ P ∈ U, -C ≤ h E P)
    {A B : WeilDivisor X} (hle : A ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ U, h A P ≤ h B P + C := by
  obtain ⟨C₁, hC₁⟩ := hadd A (B - A)
  obtain ⟨C₂, hC₂⟩ := heff (B - A) (sub_nonneg.mpr hle)
  refine ⟨max (C₁ + C₂) 0, le_max_right _ _, fun P hP ↦ ?_⟩
  have h1 := hC₁ P; rw [add_sub_cancel] at h1
  linarith [(abs_le.mp h1).1, hC₂ P hP, le_max_left (C₁ + C₂) 0]

/-- Fixed-part subadditivity height inequality for complete linear systems. -/
theorem height_fixedPart_completeLinearSystem_add_le (S : WeilDivisor.OrderSystem X G)
    {U : Set P_ty} (heff : ∀ E : WeilDivisor X, 0 ≤ E → ∃ C : ℝ, ∀ P ∈ U, -C ≤ h E P)
    {D₁ D₂ : WeilDivisor X} (h₁ : (S.completeLinearSystem D₁).Nonempty)
    (h₂ : (S.completeLinearSystem D₂).Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ U,
      h (WeilDivisor.fixedPart (S.completeLinearSystem (D₁ + D₂))) P ≤
        h (WeilDivisor.fixedPart (S.completeLinearSystem D₁)) P +
          h (WeilDivisor.fixedPart (S.completeLinearSystem D₂)) P + C := by
  obtain ⟨C₁, _, hC₁⟩ :=
    height_le_of_le_add_const h hadd heff (S.fixedPart_completeLinearSystem_add_le h₁ h₂)
  obtain ⟨C₂, hC₂⟩ := hadd (WeilDivisor.fixedPart (S.completeLinearSystem D₁))
    (WeilDivisor.fixedPart (S.completeLinearSystem D₂))
  exact ⟨max (C₁ + C₂) 0, le_max_right _ _, fun P hP ↦ by
    linarith [hC₁ P hP, (abs_le.mp (hC₂ P)).2, le_max_left (C₁ + C₂) 0]⟩

/-- Moving-part superadditivity height inequality for complete linear systems. -/
theorem height_add_movingPart_completeLinearSystem_le (S : WeilDivisor.OrderSystem X G)
    {U : Set P_ty} (heff : ∀ E : WeilDivisor X, 0 ≤ E → ∃ C : ℝ, ∀ P ∈ U, -C ≤ h E P)
    {D₁ D₂ : WeilDivisor X} (h₁ : (S.completeLinearSystem D₁).Nonempty)
    (h₂ : (S.completeLinearSystem D₂).Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ U,
      h (WeilDivisor.movingPart D₁ (S.completeLinearSystem D₁)) P +
          h (WeilDivisor.movingPart D₂ (S.completeLinearSystem D₂)) P ≤
        h (WeilDivisor.movingPart (D₁ + D₂) (S.completeLinearSystem (D₁ + D₂))) P + C := by
  obtain ⟨C₁, _, hC₁⟩ :=
    height_le_of_le_add_const h hadd heff (S.add_movingPart_completeLinearSystem_le h₁ h₂)
  obtain ⟨C₂, hC₂⟩ := hadd (WeilDivisor.movingPart D₁ (S.completeLinearSystem D₁))
    (WeilDivisor.movingPart D₂ (S.completeLinearSystem D₂))
  exact ⟨max (C₁ + C₂) 0, le_max_right _ _, fun P hP ↦ by
    linarith [hC₁ P hP, (abs_le.mp (hC₂ P)).1, le_max_left (C₁ + C₂) 0]⟩

end DecompositionHeightBounds

section NorthcottAndSublevelCounting

/-- **Monotone sublevel counting transfer.** If `h₁ x ≤ h₂ x + C` on `U` and
`{x ∈ U | h₁ x ≤ T + C}` is finite, then `{x ∈ U | h₂ x ≤ T}` is finite with
`{x ∈ U | h₂ x ≤ T}.ncard ≤ {x ∈ U | h₁ x ≤ T + C}.ncard`. -/
theorem northcott_sublevel_ncard_le_of_le_add {α : Type*} {U : Set α} {h₁ h₂ : α → ℝ}
    {C T : ℝ} (hle : ∀ x ∈ U, h₁ x ≤ h₂ x + C) (hfin : {x ∈ U | h₁ x ≤ T + C}.Finite) :
    {x ∈ U | h₂ x ≤ T}.Finite ∧ {x ∈ U | h₂ x ≤ T}.ncard ≤ {x ∈ U | h₁ x ≤ T + C}.ncard :=
  let hsub : {x ∈ U | h₂ x ≤ T} ⊆ {x ∈ U | h₁ x ≤ T + C} := fun x hx ↦
    ⟨hx.1, (hle x hx.1).trans (add_le_add hx.2 le_rfl)⟩
  ⟨hfin.subset hsub, Set.ncard_le_ncard hsub hfin⟩

/-- **Northcott invariance under bounded perturbation.** -/
theorem northcott_iff_of_abs_sub_le {α : Type*} {h₁ h₂ : α → ℝ} {C : ℝ}
    (h : ∀ x : α, |h₁ x - h₂ x| ≤ C) : Northcott h₁ ↔ Northcott h₂ :=
  ⟨fun H ↦ ⟨fun T ↦ (H.finite_le (T + C)).subset fun x hx ↦ by
      have h2 := (abs_le.mp (h x)).2; simp only [Set.mem_ofPred_eq] at hx ⊢; linarith⟩,
   fun H ↦ ⟨fun T ↦ (H.finite_le (T + C)).subset fun x hx ↦ by
      have h1 := (abs_le.mp (h x)).1; simp only [Set.mem_ofPred_eq] at hx ⊢; linarith⟩⟩

/-- Two-sided sublevel counting sandwich under `|h₁ x - h₂ x| ≤ C` and `[Northcott h₁]`. -/
theorem ncard_sublevel_sandwich_of_abs_sub_le {α : Type*} {h₁ h₂ : α → ℝ} [Northcott h₁]
    {C : ℝ} (h : ∀ x : α, |h₁ x - h₂ x| ≤ C) (T : ℝ) :
    {x : α | h₁ x ≤ T - C}.ncard ≤ {x : α | h₂ x ≤ T}.ncard ∧
      {x : α | h₂ x ≤ T}.ncard ≤ {x : α | h₁ x ≤ T + C}.ncard := by
  have hN₂ : Northcott h₂ := (northcott_iff_of_abs_sub_le h).mp inferInstance
  have hsub₁ : {x : α | h₁ x ≤ T - C} ⊆ {x : α | h₂ x ≤ T} := fun x hx ↦ by
    have h1 := (abs_le.mp (h x)).1; simp only [Set.mem_ofPred_eq] at hx ⊢; linarith
  have hsub₂ : {x : α | h₂ x ≤ T} ⊆ {x : α | h₁ x ≤ T + C} := fun x hx ↦ by
    have h2 := (abs_le.mp (h x)).2; simp only [Set.mem_ofPred_eq] at hx ⊢; linarith
  exact ⟨Set.ncard_le_ncard hsub₁ (hN₂.finite_le T),
    Set.ncard_le_ncard hsub₂ (Northcott.finite_le (T + C))⟩

/-- **Moving-fixed Northcott counting transfer on `U`.** -/
theorem movingFixed_northcott_counting_transfer
    {X G P_ty : Type*} [AddCommGroup G]
    {S : WeilDivisor.OrderSystem X G} {D : WeilDivisor X} {Λ : Set (WeilDivisor X)}
    {M_div Z : WeilDivisor X} (hdec : S.IsMovingFixedDecomposition D Λ M_div Z)
    (h : WeilDivisor X → P_ty → ℝ)
    (hadd : ∀ D₁ D₂ : WeilDivisor X, ∃ C : ℝ, ∀ P : P_ty,
      |h (D₁ + D₂) P - (h D₁ P + h D₂ P)| ≤ C)
    {U : Set P_ty} (hfinM : ∀ T : ℝ, {P ∈ U | h M_div P ≤ T}.Finite)
    (hbddZ : ∃ B : ℝ, ∀ P ∈ U, B ≤ h Z P) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ T : ℝ, {P ∈ U | h D P ≤ T}.Finite ∧
      {P ∈ U | h D P ≤ T}.ncard ≤ {P ∈ U | h M_div P ≤ T + C'}.ncard :=
  let ⟨C', hC'0, hC'⟩ := fixedMoving_decomp_le_add_of_bddBelow h hadd hdec hbddZ
  ⟨C', hC'0, fun T ↦ northcott_sublevel_ncard_le_of_le_add hC' (hfinM (T + C'))⟩

/-- Global moving-fixed Northcott transfer. -/
theorem northcott_of_isMovingFixedDecomposition
    {X G P_ty : Type*} [AddCommGroup G]
    {S : WeilDivisor.OrderSystem X G} {D : WeilDivisor X} {Λ : Set (WeilDivisor X)}
    {M_div Z : WeilDivisor X} (hdec : S.IsMovingFixedDecomposition D Λ M_div Z)
    (h : WeilDivisor X → P_ty → ℝ)
    (hadd : ∀ D₁ D₂ : WeilDivisor X, ∃ C : ℝ, ∀ P : P_ty,
      |h (D₁ + D₂) P - (h D₁ P + h D₂ P)| ≤ C)
    [Northcott (h M_div)] (hbddZ : ∃ B : ℝ, ∀ P : P_ty, B ≤ h Z P) :
    Northcott (h D) ∧ ∃ C' : ℝ, 0 ≤ C' ∧ ∀ T : ℝ,
      {P : P_ty | h D P ≤ T}.ncard ≤ {P : P_ty | h M_div P ≤ T + C'}.ncard := by
  obtain ⟨C', hC'0, hC'⟩ := fixedMoving_decomp_le_add_of_bddBelow h hadd hdec
    (U := Set.univ) (let ⟨B, hB⟩ := hbddZ; ⟨B, fun P _ ↦ hB P⟩)
  have hfin : ∀ T : ℝ, {P : P_ty | h D P ≤ T}.Finite ∧
      {P : P_ty | h D P ≤ T}.ncard ≤ {P : P_ty | h M_div P ≤ T + C'}.ncard := fun T ↦ by
    have htr := northcott_sublevel_ncard_le_of_le_add hC'
      ((Northcott.finite_le (h := h M_div) (T + C')).subset fun _ hx ↦ hx.2)
    simpa [Set.mem_univ, true_and] using htr
  exact ⟨⟨fun T ↦ (hfin T).1⟩, C', hC'0, fun T ↦ (hfin T).2⟩

/-- **Numerical-equivalence Northcott invariance** with explicit sublevel counting transfer. -/
theorem northcott_iff_of_numericalEquiv
    {P_ty L M : Type*} [AddCommGroup L] [AddCommGroup M]
    (b : L →ₗ[ℤ] M →ₗ[ℤ] ℤ) (h : L → P_ty → ℝ)
    (hadd : ∀ D₁ D₂ : L, ∃ C : ℝ, ∀ P : P_ty, |h (D₁ + D₂) P - (h D₁ P + h D₂ P)| ≤ C)
    (hbdd : ∀ D ∈ TauCeti.leftRadical b, ∃ C : ℝ, ∀ P : P_ty, |h D P| ≤ C) {D₁ D₂ : L}
    (hnum : TauCeti.leftNumericalQuotientMk b D₁ = TauCeti.leftNumericalQuotientMk b D₂) :
    ∃ C : ℝ, 0 ≤ C ∧ (Northcott (h D₁) ↔ Northcott (h D₂)) ∧
      (Northcott (h D₁) → ∀ T : ℝ,
        {P : P_ty | h D₁ P ≤ T - C}.ncard ≤ {P : P_ty | h D₂ P ≤ T}.ncard ∧
        {P : P_ty | h D₂ P ≤ T}.ncard ≤ {P : P_ty | h D₁ P ≤ T + C}.ncard) :=
  let ⟨C, hC0, hC⟩ := exists_abs_sub_le_of_numericalEquiv b h hadd hbdd hnum
  ⟨C, hC0, northcott_iff_of_abs_sub_le hC, fun H T ↦
    @ncard_sublevel_sandwich_of_abs_sub_le P_ty (h D₁) (h D₂) H C hC T⟩

end NorthcottAndSublevelCounting

end MovingFixedNorthcottTransfer

/-! ## Section 4: Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete numerical pairing `(D, m) ↦ (coeff D 0 + coeff D 1 - coeff D 2) * m`. -/
@[expose] def natSwapAvoidancePairing : WeilDivisor ℕ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ where
  toFun D := (WeilDivisor.coeff D 0 + WeilDivisor.coeff D 1 - WeilDivisor.coeff D 2) • LinearMap.id
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [WeilDivisor.coeff_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      LinearMap.add_apply]; ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [WeilDivisor.coeff_zsmul, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      RingHom.id_apply]; ring

/-- Evaluation of `natSwapAvoidancePairing`. -/
@[simp] theorem natSwapAvoidancePairing_apply (D : WeilDivisor ℕ) (m : ℤ) :
    natSwapAvoidancePairing D m =
      (WeilDivisor.coeff D 0 + WeilDivisor.coeff D 1 - WeilDivisor.coeff D 2) * m := rfl

/-- Principal divisors of `WeilDivisor.natSwapOrderSystem` lie in `leftRadical`. -/
theorem natSwapAvoidancePairing_principalDivisor_mem_leftRadical (n : ℤ) :
    WeilDivisor.natSwapOrderSystem.principalDivisor n ∈
      TauCeti.leftRadical natSwapAvoidancePairing := by
  rw [TauCeti.mem_leftRadical_iff]; intro m; simp

/-- Geometric avoidance positivity for `natSwapAvoidancePairing` on `{1} : Set ℤ`. -/
theorem natSwapAvoidancePairing_avoidance :
    ∀ y ∈ ({1} : Set ℤ), ∃ x : ℕ,
      ∀ E : WeilDivisor ℕ, 0 ≤ E → WeilDivisor.coeff E x = 0 →
        0 ≤ natSwapAvoidancePairing E y := by
  rintro y rfl; refine ⟨2, fun E hE hx2 ↦ ?_⟩
  simp only [natSwapAvoidancePairing_apply, hx2, sub_zero, mul_one]
  exact add_nonneg (WeilDivisor.coeff_nonneg hE 0) (WeilDivisor.coeff_nonneg hE 1)

/-- Concrete mixed-part witness on `natSwapOrderSystem` for `D = [0] + [2]`. -/
theorem natSwap_mixed_movingPart_mem_nefCone :
    let D := WeilDivisor.ofPoint (0 : ℕ) + WeilDivisor.ofPoint (2 : ℕ)
    let Λ := WeilDivisor.natSwapOrderSystem.completeLinearSystem D
    WeilDivisor.movingPart D Λ ≠ 0 ∧ WeilDivisor.fixedPart Λ ≠ 0 ∧
      realNumericalClass natSwapAvoidancePairing (WeilDivisor.movingPart D Λ) ∈
        TauCeti.nefCone natSwapAvoidancePairing ({1} : Set ℤ) ∧
      realNumericalClass natSwapAvoidancePairing (WeilDivisor.fixedPart Λ) ∉
        TauCeti.nefCone natSwapAvoidancePairing ({1} : Set ℤ) := by
  intro D Λ
  have hΛ := WeilDivisor.natSwapOrderSystem.isLinearSystem_completeLinearSystem_of_nonneg
    (add_nonneg (WeilDivisor.ofPoint_nonneg 0) (WeilDivisor.ofPoint_nonneg 2))
  have hM : WeilDivisor.movingPart D Λ = WeilDivisor.ofPoint (0 : ℕ) :=
    WeilDivisor.movingPart_completeLinearSystem_natSwap_mixed
  have hZ : WeilDivisor.fixedPart Λ = WeilDivisor.ofPoint (2 : ℕ) :=
    WeilDivisor.fixedPart_completeLinearSystem_natSwap_mixed
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hM]; exact fun h ↦ by simpa using congrArg (fun E : WeilDivisor ℕ ↦ E.coeff 0) h
  · rw [hZ]; exact fun h ↦ by simpa using congrArg (fun E : WeilDivisor ℕ ↦ E.coeff 2) h
  · rw [realNumericalClass_def]
    exact movingPart_isNef_numerical_bridge natSwapAvoidancePairing_principalDivisor_mem_leftRadical
      natSwapAvoidancePairing_avoidance hΛ
  · rw [hZ, mem_nefCone_realNumericalClass_iff]; intro h; have h1 := h 1 rfl; simp at h1

/-- Full moving-fixed separation witness on `natSwapOrderSystem` (`D = [0] + 2[2]`). -/
theorem exists_natSwap_movingFixed_nefCone_witness :
    ∃ (D : WeilDivisor ℕ) (Λ : Set (WeilDivisor ℕ)) (M Z : WeilDivisor ℕ),
      M ≠ 0 ∧ Z ≠ 0 ∧ WeilDivisor.natSwapOrderSystem.IsMovingFixedDecomposition D Λ M Z ∧
      realNumericalClass natSwapAvoidancePairing M ∈
        TauCeti.nefCone natSwapAvoidancePairing ({1} : Set ℤ) ∧
      realNumericalClass natSwapAvoidancePairing Z ∉
        TauCeti.nefCone natSwapAvoidancePairing ({1} : Set ℤ) ∧
      realNumericalClass natSwapAvoidancePairing D ∉
        TauCeti.nefCone natSwapAvoidancePairing ({1} : Set ℤ) := by
  let D : WeilDivisor ℕ := WeilDivisor.ofPoint 0 + 2 • WeilDivisor.ofPoint 2
  let Λ : Set (WeilDivisor ℕ) := WeilDivisor.natSwapOrderSystem.completeLinearSystem D
  have hΛ := WeilDivisor.natSwapOrderSystem.isLinearSystem_completeLinearSystem_of_nonneg
    (add_nonneg (WeilDivisor.ofPoint_nonneg 0) (nsmul_nonneg (WeilDivisor.ofPoint_nonneg 2) 2))
  have hcls : Λ = {WeilDivisor.ofPoint (0 : ℕ) + 2 • WeilDivisor.ofPoint (2 : ℕ),
      WeilDivisor.ofPoint (1 : ℕ) + 2 • WeilDivisor.ofPoint (2 : ℕ)} := by
    dsimp only [D, Λ]; ext E
    rw [WeilDivisor.OrderSystem.mem_completeLinearSystem_iff_exists_principalDivisor,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hE, n, hn⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [hn, WeilDivisor.principalDivisor_natSwapOrderSystem] at hE
      have h0 : 0 ≤ 1 + n := by simpa using WeilDivisor.coeff_nonneg hE 0
      have h1 : 0 ≤ -n := by simpa using WeilDivisor.coeff_nonneg hE 1
      rcases (by omega : n = 0 ∨ n = -1) with rfl | rfl
      · left; rw [hn, WeilDivisor.principalDivisor_natSwapOrderSystem]; simp
      · right; rw [hn, WeilDivisor.principalDivisor_natSwapOrderSystem]; abel
    · rcases h with rfl | rfl
      · exact ⟨add_nonneg (WeilDivisor.ofPoint_nonneg 0)
          (nsmul_nonneg (WeilDivisor.ofPoint_nonneg 2) 2), 0, by simp⟩
      · exact ⟨add_nonneg (WeilDivisor.ofPoint_nonneg 1)
          (nsmul_nonneg (WeilDivisor.ofPoint_nonneg 2) 2), -1,
          by rw [WeilDivisor.principalDivisor_natSwapOrderSystem]; abel⟩
  have hfix : WeilDivisor.fixedPart Λ = 2 • WeilDivisor.ofPoint (2 : ℕ) := by
    rw [hcls, WeilDivisor.fixedPart_pair]
    ext k; rw [WeilDivisor.coeff_inf, WeilDivisor.coeff_add, WeilDivisor.coeff_add]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · simp [hk0, WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg 1) k]
  have hmov : WeilDivisor.movingPart D Λ = WeilDivisor.ofPoint (0 : ℕ) := by
    rw [WeilDivisor.movingPart_def, hfix]; exact add_sub_cancel_right _ _
  have hdec : WeilDivisor.natSwapOrderSystem.IsMovingFixedDecomposition D Λ
      (WeilDivisor.ofPoint 0) (2 • WeilDivisor.ofPoint 2) := by
    have h0 := WeilDivisor.OrderSystem.isMovingFixedDecomposition_movingPart_fixedPart hΛ
    rwa [hmov, hfix] at h0
  refine ⟨D, Λ, WeilDivisor.ofPoint 0, 2 • WeilDivisor.ofPoint 2, ?_, ?_, hdec, ?_, ?_, ?_⟩
  · exact fun h ↦ by simpa using congrArg (fun E : WeilDivisor ℕ ↦ E.coeff 0) h
  · exact fun h ↦ by simpa using congrArg (fun E : WeilDivisor ℕ ↦ E.coeff 2) h
  · exact mem_nefCone_of_isMovingFixedDecomposition
      natSwapAvoidancePairing_principalDivisor_mem_leftRadical
      natSwapAvoidancePairing_avoidance hdec
  · rw [mem_nefCone_realNumericalClass_iff]; intro h; have h1 := h 1 rfl; simp at h1
  · rw [mem_nefCone_realNumericalClass_iff]; intro h; have h1 := h 1 rfl; simp [D] at h1

/-- Positive/negative nef-cone separation witness via `realNumericalClass` on
`TauCeti.fstIntPairing`. -/
theorem realNumericalClass_fstIntPairing_nef_separation :
    realNumericalClass TauCeti.fstIntPairing (1, 2) ∈
        TauCeti.nefCone TauCeti.fstIntPairing ({1} : Set ℤ) ∧
      realNumericalClass TauCeti.fstIntPairing (-1, 2) ∉
        TauCeti.nefCone TauCeti.fstIntPairing ({1} : Set ℤ) := by
  refine ⟨(mem_nefCone_realNumericalClass_iff _).mpr ?_, fun h ↦ ?_⟩
  · rintro y rfl; simp
  · have h1 := (mem_nefCone_realNumericalClass_iff _).mp h 1 rfl; simp at h1

/-- The 2-torsion point `(0, 0)` on `TauCeti.CurveX3SubX.curve ℚ` has canonical height `0`. -/
theorem curveX3SubX_pointZero_canonicalHeight :
    (TauCeti.CurveX3SubX.pointZero ℚ).canonicalHeight = 0 := by
  have hneg : -(TauCeti.CurveX3SubX.pointZero ℚ) = TauCeti.CurveX3SubX.pointZero ℚ :=
    (TauCeti.CurveX3SubX.neg_eq_self_iff (TauCeti.CurveX3SubX.pointZero ℚ)).mpr
      (Or.inr (Or.inl rfl))
  have htwo : 2 • TauCeti.CurveX3SubX.pointZero ℚ = 0 := by
    rw [two_nsmul]
    calc TauCeti.CurveX3SubX.pointZero ℚ + TauCeti.CurveX3SubX.pointZero ℚ
        = TauCeti.CurveX3SubX.pointZero ℚ + -(TauCeti.CurveX3SubX.pointZero ℚ) := by rw [hneg]
      _ = 0 := add_neg_cancel _
  exact WeierstrassCurve.Affine.Point.canonicalHeight_eq_zero_of_isOfFinAddOrder
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, htwo⟩)

/-- Concrete elliptic curve witness on `TauCeti.CurveX3SubX.curve ℚ`: `O(1)`-perturbed naive
height convergence and degree-weighted divisor numerical invariance. -/
theorem curveX3SubX_heightLeadingTerm_witness
    (P : (TauCeti.CurveX3SubX.curve ℚ).toAffine.Point) :
    let h' : (TauCeti.CurveX3SubX.curve ℚ).toAffine.Point → ℝ := fun Q ↦ Q.naiveHeight + 1
    let D₁ : WeilDivisor ℕ := WeilDivisor.ofPoint 0
    let D₂ : WeilDivisor ℕ := WeilDivisor.ofPoint 1
    Filter.Tendsto (fun n : ℕ ↦ h' (n • P) / (n : ℝ) ^ 2) Filter.atTop (nhds P.canonicalHeight) ∧
      Filter.Tendsto (fun n : ℕ ↦ h' (n • TauCeti.CurveX3SubX.pointZero ℚ) / (n : ℝ) ^ 2)
        Filter.atTop (nhds 0) ∧
      D₁ ≠ D₂ ∧
      TauCeti.leftNumericalQuotientMk (degreePairing ℕ) D₁ =
        TauCeti.leftNumericalQuotientMk (degreePairing ℕ) D₂ ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ((WeilDivisor.degree D₂ : ℝ) * (n • P).naiveHeight) / (n : ℝ) ^ 2)
        Filter.atTop (nhds P.canonicalHeight) := by
  intro h' D₁ D₂
  have htend := tendsto_nsmul_div_sq_eq_canonicalHeight_of_abs_sub_naiveHeight_le h'
    ⟨1, fun Q ↦ by simp [h']⟩
  have hne : D₁ ≠ D₂ := fun h ↦ by have := WeilDivisor.ofPoint_injective h; omega
  have hnum : TauCeti.leftNumericalQuotientMk (degreePairing ℕ) D₁ =
      TauCeti.leftNumericalQuotientMk (degreePairing ℕ) D₂ := by
    rw [leftNumericalQuotientMk_degreePairing_eq_iff]; simp [D₁, D₂]
  refine ⟨htend P, ?_, hne, hnum, ?_⟩
  · simpa [curveX3SubX_pointZero_canonicalHeight] using htend (TauCeti.CurveX3SubX.pointZero ℚ)
  · simpa [D₁] using (degreeDivisorHeight_leadingTerm_invariant_of_numericalEquiv
      (W := TauCeti.CurveX3SubX.curve ℚ) ℕ hnum P).2

/-- Quadratic + `O(n)`-linearly perturbed height on `(ℤ × ℤ) × ℤ`. -/
@[expose] def intQuadLinearPerturbHeight (D : ℤ × ℤ) (n : ℤ) : ℝ :=
  (D.1 : ℝ) * (n : ℝ) ^ 2 + (D.2 : ℝ) * (n : ℝ) + 1

/-- Evaluation of `intQuadLinearPerturbHeight`. -/
@[simp] theorem intQuadLinearPerturbHeight_apply (D : ℤ × ℤ) (n : ℤ) :
    intQuadLinearPerturbHeight D n = (D.1 : ℝ) * (n : ℝ) ^ 2 + (D.2 : ℝ) * (n : ℝ) + 1 := rfl

/-- Leading-term invariance witness on `ℤ` with `O(n)` linear perturbation under
`TauCeti.fstIntPairing`. -/
theorem intQuadLinearPerturb_leadingTerm_witness (P : ℤ) :
    TauCeti.leftNumericalQuotientMk TauCeti.fstIntPairing (1, 2) =
        TauCeti.leftNumericalQuotientMk TauCeti.fstIntPairing (1, 5) ∧
      Filter.Tendsto
        (fun k : ℕ ↦ intQuadLinearPerturbHeight (1, 2) (k • P) / (k : ℝ) ^ 2)
        Filter.atTop (nhds ((P : ℝ) ^ 2)) ∧
      Filter.Tendsto
        (fun k : ℕ ↦ intQuadLinearPerturbHeight (1, 5) (k • P) / (k : ℝ) ^ 2)
        Filter.atTop (nhds ((P : ℝ) ^ 2)) := by
  have hnum := TauCeti.leftNumericalQuotientMk_fstIntPairing_eq
  have hlin_bound : ∀ t n : ℤ, ∀ k : ℕ,
      |(t : ℝ) * ((k : ℝ) * (n : ℝ)) + 1| ≤ |(t : ℝ) * (n : ℝ)| * (k : ℝ) + 1 := fun t n k ↦ by
    have htri := abs_add_le ((t : ℝ) * ((k : ℝ) * (n : ℝ))) 1
    have hmul : |(t : ℝ) * ((k : ℝ) * (n : ℝ))| = |(t : ℝ) * (n : ℝ)| * (k : ℝ) := by
      rw [show (t : ℝ) * ((k : ℝ) * (n : ℝ)) = (t : ℝ) * (n : ℝ) * (k : ℝ) by ring, abs_mul,
        show |(k : ℝ)| = (k : ℝ) from abs_of_nonneg (Nat.cast_nonneg k)]
    linarith [htri, hmul, show |(1 : ℝ)| = 1 by norm_num]
  have hadd : ∀ D₁ D₂ : ℤ × ℤ, ∃ C : ℝ, ∀ n : ℤ,
      |intQuadLinearPerturbHeight (D₁ + D₂) n -
        (intQuadLinearPerturbHeight D₁ n + intQuadLinearPerturbHeight D₂ n)| ≤ C := fun D₁ D₂ ↦
    ⟨1, fun n ↦ by
      simp only [intQuadLinearPerturbHeight_apply, Prod.fst_add, Prod.snd_add, Int.cast_add]
      rw [show ((D₁.1 : ℝ) + (D₂.1 : ℝ)) * (n : ℝ) ^ 2 +
          ((D₁.2 : ℝ) + (D₂.2 : ℝ)) * (n : ℝ) + 1 -
          ((D₁.1 : ℝ) * (n : ℝ) ^ 2 + (D₁.2 : ℝ) * (n : ℝ) + 1 +
            ((D₂.1 : ℝ) * (n : ℝ) ^ 2 + (D₂.2 : ℝ) * (n : ℝ) + 1)) = -1 by ring]
      norm_num⟩
  have hlin : ∀ D ∈ TauCeti.leftRadical TauCeti.fstIntPairing, ∀ n : ℤ,
      ∃ A B : ℝ, ∀ k : ℕ, |intQuadLinearPerturbHeight D (k • n)| ≤ A * (k : ℝ) + B := by
    intro D hD n
    have hD1 : D.1 = 0 := by
      simpa using (TauCeti.mem_leftRadical_iff TauCeti.fstIntPairing D).mp hD 1
    refine ⟨|(D.2 : ℝ) * (n : ℝ)|, 1, fun k ↦ ?_⟩
    simp only [intQuadLinearPerturbHeight_apply, hD1, Int.cast_zero, zero_mul, zero_add,
      nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    exact hlin_bound D.2 n k
  have htend₁ : Filter.Tendsto
      (fun k : ℕ ↦ intQuadLinearPerturbHeight (1, 2) (k • P) / (k : ℝ) ^ 2)
      Filter.atTop (nhds ((P : ℝ) ^ 2)) := by
    have hrem := tendsto_div_sq_zero_of_abs_le_linear
      (fun k : ℕ ↦ (2 : ℝ) * ((k : ℝ) * (P : ℝ)) + 1) ⟨|(2 : ℝ) * (P : ℝ)|, 1, hlin_bound 2 P⟩
    have hlim := (tendsto_const_nhds (x := (P : ℝ) ^ 2)).add hrem
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    simp only [intQuadLinearPerturbHeight_apply, Int.cast_one, one_mul, nsmul_eq_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    field_simp [hk0]; ring
  exact ⟨hnum, htend₁, numericalEquiv_preserves_heightLeadingTerm_of_linear
    TauCeti.fstIntPairing intQuadLinearPerturbHeight hadd hlin hnum htend₁⟩

/-- `O(1)`-perturbed quadratic height on `(ℤ × ℤ) × ℤ` preserving Northcott finiteness. -/
@[expose] def intQuadBoundedPerturbHeight (D : ℤ × ℤ) (n : ℤ) : ℝ :=
  (D.1 : ℝ) * (n : ℝ) ^ 2 + if D.2 = 0 then 0 else 5

/-- Evaluation of `intQuadBoundedPerturbHeight`. -/
@[simp] theorem intQuadBoundedPerturbHeight_apply (D : ℤ × ℤ) (n : ℤ) :
    intQuadBoundedPerturbHeight D n =
      (D.1 : ℝ) * (n : ℝ) ^ 2 + if D.2 = 0 then 0 else 5 := rfl

/-- Northcott invariance and sublevel counting witness on `ℤ` under `TauCeti.fstIntPairing`. -/
theorem intQuadBoundedPerturb_northcott_witness :
    TauCeti.leftNumericalQuotientMk TauCeti.fstIntPairing (1, 0) =
        TauCeti.leftNumericalQuotientMk TauCeti.fstIntPairing (1, 5) ∧
      Northcott (intQuadBoundedPerturbHeight (1, 0)) ∧
      Northcott (intQuadBoundedPerturbHeight (1, 5)) ∧
      {n : ℤ | intQuadBoundedPerturbHeight (1, 5) n ≤ 4}.ncard ≤
        {n : ℤ | intQuadBoundedPerturbHeight (1, 0) n ≤ 4 + 5}.ncard := by
  have hnum : TauCeti.leftNumericalQuotientMk TauCeti.fstIntPairing (1, 0) =
      TauCeti.leftNumericalQuotientMk TauCeti.fstIntPairing (1, 5) := by
    rw [TauCeti.leftNumericalQuotientMk_eq_iff, TauCeti.mem_leftRadical_iff]; intro m; simp
  have hN₀ : Northcott (intQuadBoundedPerturbHeight (1, 0)) := by
    refine ⟨fun T ↦ ?_⟩
    let M : ℕ := Nat.ceil (max T 1) + 1
    refine ((Finset.Icc (-(M : ℤ)) (M : ℤ) : Finset ℤ).finite_toSet).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, intQuadBoundedPerturbHeight_apply, Int.cast_one, one_mul,
      ite_true, add_zero] at hn
    have hM1 : (1 : ℝ) < (M : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Nat.ceil (max T 1) : ℝ) := by
        exact_mod_cast Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right T 1))
      linarith [show (Nat.ceil (max T 1) : ℝ) < (M : ℝ) by exact_mod_cast Nat.lt_succ_self _]
    have hMT : T < (M : ℝ) := lt_of_le_of_lt (le_trans (le_max_left T 1) (Nat.le_ceil _))
      (by exact_mod_cast Nat.lt_succ_self _)
    have hle : (n : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
    have habs : |(n : ℝ)| ≤ (M : ℝ) := by
      nlinarith [sq_abs (n : ℝ), sq_nonneg (|(n : ℝ)| - (M : ℝ)), abs_nonneg (n : ℝ)]
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast habs)))
  have hdiff : ∀ n : ℤ,
      |intQuadBoundedPerturbHeight (1, 0) n - intQuadBoundedPerturbHeight (1, 5) n| ≤ 5 :=
    fun n ↦ by simp [intQuadBoundedPerturbHeight_apply]
  exact ⟨hnum, hN₀, (northcott_iff_of_abs_sub_le hdiff).mp hN₀,
    (@ncard_sublevel_sandwich_of_abs_sub_le ℤ _ _ hN₀ 5 hdiff 4).2⟩

end Witnesses

end AlgebraicGeometry.EllipticDivisorInterop
