module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.Polarization
public import PaperLib.LinearAlgebra.HodgeStructure.Level
public import TauCeti.Geometry.Hodge.WeightOne.Standard
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

import TauCeti.LinearAlgebra.BilinearForm.QuotientDual

/-!
# Realification, Isotropic Signature Reduction, and the Pure Hodge Index Theorem

This module develops real scalar extension along `ℚ → ℝ → ℂ` for rational Hodge structures on
integral-rational-complex base-change triples, establishes orthogonal additivity and isotropic
orthogonal reduction for the inertia signature pair `bilinSignature` and signed integer signature
`signedBilinSignature` of real bilinear forms, and proves Weil-twisted positive definiteness in
arbitrary weight together with the even-weight pure Hodge index theorem and odd-weight untwisted
vanishing for `TauCeti.Hodge.IsRatPolarization`.

## Main declarations

* `TauCeti.Hodge.RatRealification`, `TauCeti.Hodge.ratRealificationMap`,
  `TauCeti.Hodge.ratRealificationComplexEquiv`, `TauCeti.Hodge.ratRealToComplex`,
  `TauCeti.Hodge.ratRealificationEquivRealPoints`: realification `ℝ ⊗[ℚ] Vℚ` of a rational vector
  space and its canonical identification with the real locus `realPoints (latticeConj hℂ)`.
* `TauCeti.Hodge.bilinSignature`, `TauCeti.Hodge.signedBilinSignature`,
  `TauCeti.Hodge.bilinSignature_of_isCompl_orthogonal`,
  `TauCeti.Hodge.bilinSignature_of_isInternal`, `TauCeti.Hodge.bilinSignature_liftQ₂`,
  `TauCeti.Hodge.bilinSignature_of_isotropic`, `TauCeti.Hodge.signedBilinSignature_of_isotropic`:
  inertia signature pair `(sigPos, sigNeg)` and signed integer signature `sigPos - sigNeg` of a real
  bilinear form, with orthogonal additivity, radical quotient invariance, and isotropic reduction.
* `TauCeti.Hodge.HodgeStructureOn.realWeilOperator`, `TauCeti.Hodge.untwistedRealForm`,
  `TauCeti.Hodge.weilTwistedRealForm`, `TauCeti.Hodge.RatPolarization.hodgeForm_ratRealToComplex`:
  real Weil operator `C_ℝ`, untwisted real form `S_ℝ`, and Weil-twisted real form
  `(x, y) ↦ S_ℝ(C_ℝ x, y)` agreeing on real vectors with the Hermitian Hodge form.
* `TauCeti.Hodge.IsRatPolarization.posDef_weilTwistedRealForm`,
  `TauCeti.Hodge.IsRatPolarization.bilinSignature_weilTwistedRealForm`,
  `TauCeti.Hodge.IsRatPolarization.bilinSignature_untwistedRealForm_of_odd`,
  `TauCeti.Hodge.IsRatPolarization.bilinSignature_untwistedRealForm_of_even`,
  `TauCeti.Hodge.IsRatPolarization.bilinSignature_kaehlerRealForm_of_even`,
  `TauCeti.Hodge.IsRatPolarization.signedBilinSignature_kaehlerRealForm_of_even`,
  `TauCeti.Hodge.signedBilinSignature_tate_neg_one_ne`,
  `TauCeti.Hodge.signedBilinSignature_standardWeightOne`: Weil-twisted positive definiteness,
  odd-weight untwisted vanishing, even-weight pure Hodge index formulas, and concrete Tate and
  genus-one witnesses.
-/

public section

open scoped ComplexOrder DirectSum TensorProduct

namespace TauCeti.Hodge

open IsBaseChange QuadraticMap

universe u v w

/-! ### 1. Realification `ℝ ⊗[ℚ] Vℚ` and Real-Complex Base-Change Bridges -/

section Realification

local instance instIsScalarTowerRatRealComplex : IsScalarTower ℚ ℝ ℂ where
  smul_assoc q r z := by
    simp only [Algebra.smul_def, map_mul, mul_assoc]
    have hq : algebraMap ℝ ℂ (algebraMap ℚ ℝ q) = algebraMap ℚ ℂ q := by
      change ((q : ℝ) : ℂ) = (q : ℂ)
      exact Complex.ofReal_ratCast q
    rw [hq]

/-- The realification `ℝ ⊗[ℚ] Vℚ` of a rational vector space `Vℚ`. -/
abbrev RatRealification (Vℚ : Type v) [AddCommGroup Vℚ] [Module ℚ Vℚ] :=
  ℝ ⊗[ℚ] Vℚ

/-- Canonical `ℚ`-linear embedding `v ↦ 1 ⊗ₜ[ℚ] v` of `Vℚ` into `RatRealification Vℚ`. -/
noncomputable def ratRealificationMap (Vℚ : Type v) [AddCommGroup Vℚ] [Module ℚ Vℚ] :
    Vℚ →ₗ[ℚ] RatRealification Vℚ :=
  TensorProduct.mk ℚ ℝ Vℚ 1

@[simp, grind =]
theorem ratRealificationMap_apply {Vℚ : Type v} [AddCommGroup Vℚ] [Module ℚ Vℚ] (x : Vℚ) :
    ratRealificationMap Vℚ x = 1 ⊗ₜ[ℚ] x := by
  rfl

/-- `ratRealificationMap Vℚ` is injective since `ℚ` is a field (hence `Vℚ` is `ℚ`-flat). -/
theorem ratRealificationMap_injective (Vℚ : Type v) [AddCommGroup Vℚ] [Module ℚ Vℚ] :
    Function.Injective (ratRealificationMap Vℚ) := fun _ _ hxy ↦
  Module.Flat.tensorProduct_mk_injective ℚ Vℚ ℝ (by simpa using hxy)

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

/-- Canonical `ℂ`-linear equivalence `ℂ ⊗[ℝ] (ℝ ⊗[ℚ] Vℚ) ≃ₗ[ℂ] Vℂ` factoring complexification
through `ℝ`. -/
noncomputable def ratRealificationComplexEquiv (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) :
    ℂ ⊗[ℝ] RatRealification Vℚ ≃ₗ[ℂ] Vℂ :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ Vℚ).trans
    (rationalToComplexLinearEquiv hℚ hℂ)

theorem ratRealificationComplexEquiv_def (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) :
    ratRealificationComplexEquiv hℚ hℂ =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ Vℚ).trans
        (rationalToComplexLinearEquiv hℚ hℂ) := by
  rfl

@[simp, grind =]
theorem ratRealificationComplexEquiv_tmul_tmul (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (z : ℂ) (r : ℝ) (x : Vℚ) :
    ratRealificationComplexEquiv hℚ hℂ (z ⊗ₜ[ℝ] (r ⊗ₜ[ℚ] x)) =
      (z * r) • rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] x) := by
  have h : (z * r) ⊗ₜ[ℚ] x = (z * r) • ((1 : ℂ) ⊗ₜ[ℚ] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  simp [ratRealificationComplexEquiv, Algebra.smul_def, mul_comm, h]

/-- `ratRealificationComplexEquiv` intertwines `tmulConj` with `latticeConj hℂ`. -/
@[simp]
theorem ratRealificationComplexEquiv_conj (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (u : ℂ ⊗[ℝ] RatRealification Vℚ) :
    ratRealificationComplexEquiv hℚ hℂ (tmulConj (RatRealification Vℚ) u) =
      latticeConj hℂ (ratRealificationComplexEquiv hℚ hℂ u) := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z x =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul r v =>
      rw [tmulConj_tmul, ratRealificationComplexEquiv_tmul_tmul,
        ratRealificationComplexEquiv_tmul_tmul, map_smulₛₗ,
        latticeConj_rationalToComplexLinearEquiv_one_tmul]
      simp [map_mul]

@[simp]
theorem ratRealificationComplexEquiv_symm_conj (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (y : Vℂ) :
    (ratRealificationComplexEquiv hℚ hℂ).symm (latticeConj hℂ y) =
      tmulConj (RatRealification Vℚ) ((ratRealificationComplexEquiv hℚ hℂ).symm y) := by
  apply (ratRealificationComplexEquiv hℚ hℂ).injective
  rw [ratRealificationComplexEquiv_conj, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- Canonical `ℝ`-linear embedding `RatRealification Vℚ →ₗ[ℝ] Vℂ` sending `x ↦ 1 ⊗ₜ[ℝ] x` into
the abstract complexification `Vℂ`. -/
noncomputable def ratRealToComplex (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) :
    RatRealification Vℚ →ₗ[ℝ] Vℂ :=
  (ratRealificationComplexEquiv hℚ hℂ).toLinearMap.restrictScalars ℝ ∘ₗ
    TensorProduct.mk ℝ ℂ (RatRealification Vℚ) 1

theorem ratRealToComplex_def (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (x : RatRealification Vℚ) :
    ratRealToComplex hℚ hℂ x = ratRealificationComplexEquiv hℚ hℂ (1 ⊗ₜ[ℝ] x) := by
  rfl

theorem ratRealificationComplexEquiv_tmul (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (z : ℂ) (x : RatRealification Vℚ) :
    ratRealificationComplexEquiv hℚ hℂ (z ⊗ₜ[ℝ] x) = z • ratRealToComplex hℚ hℂ x := by
  have hz : z ⊗ₜ[ℝ] x = z • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hz, map_smul, ratRealToComplex_def]

@[simp, grind =]
theorem ratRealToComplex_tmul (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (r : ℝ) (x : Vℚ) :
    ratRealToComplex hℚ hℂ (r ⊗ₜ[ℚ] x) =
      (r : ℂ) • rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] x) := by
  rw [ratRealToComplex_def, ratRealificationComplexEquiv_tmul_tmul, one_mul]

theorem ratRealToComplex_ratRealificationMap (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (x : Vℚ) :
    ratRealToComplex hℚ hℂ (ratRealificationMap Vℚ x) =
      rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] x) := by
  rw [ratRealificationMap_apply, ratRealToComplex_tmul, Complex.ofReal_one, one_smul]

theorem ratRealToComplex_injective (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) :
    Function.Injective (ratRealToComplex hℚ hℂ) := by
  intro x y hxy
  have h1 : (1 : ℂ) ⊗ₜ[ℝ] x = (1 : ℂ) ⊗ₜ[ℝ] y :=
    (ratRealificationComplexEquiv hℚ hℂ).injective hxy
  simpa using congrArg (realPart (RatRealification Vℚ)) h1

@[simp]
theorem latticeConj_ratRealToComplex (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (x : RatRealification Vℚ) :
    latticeConj hℂ (ratRealToComplex hℚ hℂ x) = ratRealToComplex hℚ hℂ x := by
  rw [ratRealToComplex_def, ← ratRealificationComplexEquiv_conj, tmulConj_tmul, map_one]

/-- Every real point of `Vℂ` under `latticeConj hℂ` lies in the image of `ratRealToComplex`. -/
theorem exists_ratRealToComplex_eq_of_mem_realPoints (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {y : Vℂ} (hy : y ∈ realPoints (latticeConj hℂ)) :
    ∃ x : RatRealification Vℚ, ratRealToComplex hℚ hℂ x = y := by
  have hfix : tmulConj (RatRealification Vℚ) ((ratRealificationComplexEquiv hℚ hℂ).symm y) =
      (ratRealificationComplexEquiv hℚ hℂ).symm y := by
    rw [← ratRealificationComplexEquiv_symm_conj, mem_realPoints.mp hy]
  obtain ⟨x, hx⟩ := (tmulConj_eq_self_iff _ _).mp hfix
  exact ⟨x, by rw [ratRealToComplex_def, ← hx, LinearEquiv.apply_symm_apply]⟩

/-- Canonical `ℝ`-linear equivalence `RatRealification Vℚ ≃ₗ[ℝ] realPoints (latticeConj hℂ)`. -/
noncomputable def ratRealificationEquivRealPoints (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) :
    RatRealification Vℚ ≃ₗ[ℝ] realPoints (latticeConj hℂ) :=
  LinearEquiv.ofBijective
    ((ratRealToComplex hℚ hℂ).codRestrict (realPoints (latticeConj hℂ)) fun x ↦
      mem_realPoints.mpr (latticeConj_ratRealToComplex hℚ hℂ x))
    ⟨fun x y hxy ↦ ratRealToComplex_injective hℚ hℂ (congrArg Subtype.val hxy),
     fun ⟨y, hy⟩ ↦ by
       obtain ⟨x, rfl⟩ := exists_ratRealToComplex_eq_of_mem_realPoints hℚ hℂ hy
       exact ⟨x, rfl⟩⟩

@[simp, grind =]
theorem coe_ratRealificationEquivRealPoints_apply (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (x : RatRealification Vℚ) :
    (ratRealificationEquivRealPoints hℚ hℂ x : Vℂ) = ratRealToComplex hℚ hℂ x := by
  rfl

@[simp]
theorem ratRealToComplex_ratRealificationEquivRealPoints_symm (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (y : realPoints (latticeConj hℂ)) :
    ratRealToComplex hℚ hℂ ((ratRealificationEquivRealPoints hℚ hℂ).symm y) = (y : Vℂ) := by
  have h := (ratRealificationEquivRealPoints hℚ hℂ).apply_symm_apply y
  exact congrArg Subtype.val h

/-- Complexification of a rational linear map commutes with `ratRealToComplex` and `.baseChange ℝ`.
-/
theorem rationalMapToComplex_ratRealToComplex
    {V'ℤ : Type*} {V'ℚ : Type*} {V'ℂ : Type*}
    [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ] [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
    {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ}
    (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (h'ℚ : IsBaseChange ℚ ι'ℚ) (h'ℂ : IsBaseChange ℂ ι'ℂ)
    (f : Vℚ →ₗ[ℚ] V'ℚ) (x : RatRealification Vℚ) :
    rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f (ratRealToComplex hℚ hℂ x) =
      ratRealToComplex h'ℚ h'ℂ (f.baseChange ℝ x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul r v =>
    rw [LinearMap.baseChange_tmul, ratRealToComplex_tmul, ratRealToComplex_tmul,
      map_smul, rationalMapToComplex_rationalToComplexLinearEquiv_tmul]

/-- Evaluating `ratBilinFormToComplex hℚ hℂ S` on real vectors agrees with the real base change
`S.baseChange ℝ` cast to `ℂ`. -/
@[simp]
theorem ratBilinFormToComplex_ratRealToComplex (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (S : LinearMap.BilinForm ℚ Vℚ) (x y : RatRealification Vℚ) :
    ratBilinFormToComplex hℚ hℂ S (ratRealToComplex hℚ hℂ x) (ratRealToComplex hℚ hℂ y) =
      (S.baseChange ℝ x y : ℂ) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, Complex.ofReal_add,
      ha, hb]
  | tmul r₁ v₁ =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add, map_add, map_add, Complex.ofReal_add, ha, hb]
    | tmul r₂ v₂ =>
      rw [ratRealToComplex_tmul, ratRealToComplex_tmul, map_smul, map_smul,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ratBilinFormToComplex_apply_one_tmul,
        LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]
      change (r₂ : ℂ) * ((r₁ : ℂ) * (S v₁ v₂ : ℂ)) =
        (((algebraMap ℚ ℝ (S v₁ v₂)) * (r₁ * r₂) : ℝ) : ℂ)
      have hq : (algebraMap ℚ ℝ (S v₁ v₂) : ℂ) = (S v₁ v₂ : ℂ) := by
        change (((S v₁ v₂ : ℝ) : ℂ)) = (S v₁ v₂ : ℂ)
        exact Complex.ofReal_ratCast (S v₁ v₂)
      rw [Complex.ofReal_mul, Complex.ofReal_mul, hq]
      ring

end Realification

/-! ### 2. Inertia Signature Pair `bilinSignature` and Isotropic Orthogonal Reduction -/

section BilinSignature

/-- The **inertia signature pair** `(n₊, n₋)` of a real bilinear form `B`, defined as the positive
and negative inertia indices `(sigPos B.toQuadraticMap, sigNeg B.toQuadraticMap)` of its associated
quadratic form `x ↦ B x x`. -/
noncomputable def bilinSignature {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) : ℕ × ℕ :=
  (sigPos B.toQuadraticMap, sigNeg B.toQuadraticMap)

theorem bilinSignature_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) :
    bilinSignature B = (sigPos B.toQuadraticMap, sigNeg B.toQuadraticMap) := by
  rfl

@[simp, grind =]
theorem bilinSignature_fst {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) :
    (bilinSignature B).1 = sigPos B.toQuadraticMap := by
  rfl

@[simp, grind =]
theorem bilinSignature_snd {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) :
    (bilinSignature B).2 = sigNeg B.toQuadraticMap := by
  rfl

/-- Isometric real bilinear forms have the same `bilinSignature`. -/
theorem bilinSignature_congr {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] {B₁ : LinearMap.BilinForm ℝ V₁}
    {B₂ : LinearMap.BilinForm ℝ V₂} (e : V₁ ≃ₗ[ℝ] V₂)
    (he : ∀ x y, B₁ x y = B₂ (e x) (e y)) :
    bilinSignature B₁ = bilinSignature B₂ := by
  have hEqv : B₁.toQuadraticMap.Equivalent B₂.toQuadraticMap :=
    ⟨{ toLinearEquiv := e
       map_app' := fun x ↦ (he x x).symm }⟩
  exact Prod.ext hEqv.sigPos_eq hEqv.sigNeg_eq

@[simp]
theorem bilinSignature_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℝ V] [Subsingleton V]
    (B : LinearMap.BilinForm ℝ V) :
    bilinSignature B = (0, 0) := by
  have hp := sigPos_le_finrank B.toQuadraticMap
  have hn := sigPos_le_finrank (-B.toQuadraticMap)
  rw [Module.finrank_zero_of_subsingleton] at hp hn
  rw [sigPos_neg] at hn
  rw [bilinSignature_def]
  exact Prod.ext (Nat.eq_zero_of_le_zero hp) (Nat.eq_zero_of_le_zero hn)

@[simp]
theorem bilinSignature_smul_of_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) {c : ℝ} (hc : 0 < c) :
    bilinSignature (c • B) = bilinSignature B := by
  have hq : (c • B).toQuadraticMap = c • B.toQuadraticMap := by
    ext x; rfl
  rw [bilinSignature_def, bilinSignature_def, hq,
    QuadraticForm.sigPos_smul_of_pos _ hc, QuadraticForm.sigNeg_smul_of_pos _ hc]

@[simp]
theorem bilinSignature_smul_of_neg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) {c : ℝ} (hc : c < 0) :
    bilinSignature (c • B) = ((bilinSignature B).2, (bilinSignature B).1) := by
  have hq : (c • B).toQuadraticMap = c • B.toQuadraticMap := by
    ext x; rfl
  rw [bilinSignature_def, bilinSignature_fst, bilinSignature_snd, hq,
    QuadraticForm.sigPos_smul_of_neg _ hc, QuadraticForm.sigNeg_smul_of_neg _ hc]

@[simp]
theorem bilinSignature_neg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) :
    bilinSignature (-B) = ((bilinSignature B).2, (bilinSignature B).1) := by
  have h : -B = (-1 : ℝ) • B := (neg_one_smul ℝ B).symm
  rw [h, bilinSignature_smul_of_neg B (by norm_num)]

/-- Additivity of `bilinSignature` under an orthogonal complementary splitting `IsCompl A B`. -/
theorem bilinSignature_of_isCompl_orthogonal {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Φ : LinearMap.BilinForm ℝ V) (hSymm : Φ.IsSymm)
    {A B : Submodule ℝ V} (hAB : IsCompl A B) (horth : ∀ a ∈ A, ∀ b ∈ B, Φ a b = 0) :
    bilinSignature Φ =
      ((bilinSignature (Φ.restrict A)).1 + (bilinSignature (Φ.restrict B)).1,
       (bilinSignature (Φ.restrict A)).2 + (bilinSignature (Φ.restrict B)).2) := by
  have hEqv : ((Φ.restrict A).toQuadraticMap.prod (Φ.restrict B).toQuadraticMap).Equivalent
      Φ.toQuadraticMap := by
    refine ⟨{ toLinearEquiv := Submodule.prodEquivOfIsCompl A B hAB,
              map_app' := fun ⟨a, b⟩ ↦ ?_ }⟩
    change Φ (a.1 + b.1) (a.1 + b.1) = Φ a.1 a.1 + Φ b.1 b.1
    simp only [map_add, LinearMap.add_apply]
    rw [horth a.1 a.2 b.1 b.2, hSymm.eq b.1 a.1, horth a.1 a.2 b.1 b.2]
    ring
  rw [bilinSignature_def, bilinSignature_fst, bilinSignature_fst, bilinSignature_snd,
    bilinSignature_snd, ← hEqv.sigPos_eq, ← hEqv.sigNeg_eq,
    QuadraticForm.sigPos_prod, QuadraticForm.sigNeg_prod]

/-- Additivity of `bilinSignature` across a finite orthogonal direct sum of subspaces. -/
theorem bilinSignature_of_isInternal {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Φ : LinearMap.BilinForm ℝ V) (hSymm : Φ.IsSymm)
    {S : ι → Submodule ℝ V} (hInt : (by classical exact DirectSum.IsInternal S))
    (horth : ∀ {i j}, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j, Φ u v = 0)
    (s : Finset ι) (hs : ∀ i, i ∉ s → S i = ⊥) :
    bilinSignature Φ =
      (∑ i ∈ s, (bilinSignature (Φ.restrict (S i))).1,
       ∑ i ∈ s, (bilinSignature (Φ.restrict (S i))).2) := by
  classical
  have hSpan : (⨆ i ∈ s, S i) = ⊤ := by
    rw [← hInt.submodule_iSup_eq_top]
    refine le_antisymm (iSup₂_le fun i _ ↦ le_iSup S i) (iSup_le fun i ↦ ?_)
    by_cases hi : i ∈ s
    · exact le_iSup₂_of_le i hi le_rfl
    · rw [hs i hi]; exact bot_le
  suffices hSub : ∀ t : Finset ι,
      (bilinSignature (Φ.restrict (⨆ i ∈ t, S i))) =
        (∑ i ∈ t, (bilinSignature (Φ.restrict (S i))).1,
         ∑ i ∈ t, (bilinSignature (Φ.restrict (S i))).2) by
    have hTop : bilinSignature Φ = bilinSignature (Φ.restrict (⨆ i ∈ s, S i)) :=
      bilinSignature_congr ((LinearEquiv.ofTop _ hSpan).symm) fun _ _ ↦ rfl
    exact hTop.trans (hSub s)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), S i) = ⊥ := by simp
    rw [hbot, Finset.sum_empty, Finset.sum_empty]
    exact bilinSignature_of_subsingleton _
  | @insert a t hat ih =>
    let W := ⨆ i ∈ insert a t, S i
    let A : Submodule ℝ W := (S a).submoduleOf W
    let B : Submodule ℝ W := (⨆ i ∈ t, S i).submoduleOf W
    have hDisj : Disjoint (S a) (⨆ i ∈ t, S i) := by
      refine (hInt.submodule_iSupIndep a).mono_right (iSup₂_le fun i hi ↦ ?_)
      have hne : i ≠ a := fun hia ↦ hat (hia ▸ hi)
      exact le_iSup₂_of_le i hne le_rfl
    have hSup : S a ⊔ (⨆ i ∈ t, S i) = W := by
      simp [W, Finset.mem_insert, iSup_or, iSup_sup_eq]
    have hComplAB : IsCompl A B := by
      constructor
      · rw [Submodule.disjoint_def]
        intro ⟨x, hx⟩ hxA hxB
        exact Subtype.ext (Submodule.disjoint_def.mp hDisj x hxA hxB)
      · rw [codisjoint_iff]
        ext ⟨x, hx⟩
        simp only [Submodule.mem_top, iff_true]
        have hx' : x ∈ S a ⊔ (⨆ i ∈ t, S i) := hSup.symm ▸ hx
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx'
        have huW : u ∈ W := hSup ▸ Submodule.mem_sup_left hu
        have hvW : v ∈ W := hSup ▸ Submodule.mem_sup_right hv
        exact Submodule.add_mem_sup (s := (⟨u, huW⟩ : W)) (t := (⟨v, hvW⟩ : W)) hu hv
    have hOrthW : ∀ u ∈ A, ∀ v ∈ B, (Φ.restrict W) u v = 0 := by
      intro ⟨u, huW⟩ huA ⟨v, hvW⟩ hvB
      change Φ u v = 0
      refine Submodule.iSup_induction (motive := fun z ↦ Φ u z = 0)
        (fun i ↦ ⨆ (_ : i ∈ t), S i) hvB (fun i z hz ↦ ?_) (by simp)
        (fun z₁ z₂ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
      by_cases hi : i ∈ t
      · rw [iSup_pos hi] at hz
        have hne : a ≠ i := fun hai ↦ hat (hai ▸ hi)
        exact horth hne u huA z hz
      · rw [iSup_neg hi, Submodule.mem_bot] at hz
        simp [hz]
    have hSymmW : (Φ.restrict W).IsSymm := ⟨fun x y ↦ hSymm.eq x.1 y.1⟩
    rw [bilinSignature_of_isCompl_orthogonal (Φ.restrict W) hSymmW hComplAB hOrthW]
    have hEqA : bilinSignature ((Φ.restrict W).restrict A) = bilinSignature (Φ.restrict (S a)) :=
      bilinSignature_congr (Submodule.submoduleOfEquivOfLe (hSup ▸ le_sup_left)) fun _ _ ↦ rfl
    have hEqB : bilinSignature ((Φ.restrict W).restrict B) =
        bilinSignature (Φ.restrict (⨆ i ∈ t, S i)) :=
      bilinSignature_congr (Submodule.submoduleOfEquivOfLe (hSup ▸ le_sup_right)) fun _ _ ↦ rfl
    rw [hEqA, hEqB, ih, Finset.sum_insert hat, Finset.sum_insert hat]

private theorem finrank_add_finrank_orthogonal {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (U : Submodule K V) :
    Module.finrank K U + Module.finrank K (B.orthogonal U) = Module.finrank K V := by
  have hq := Submodule.finrank_quotient_add_finrank (B.orthogonal U)
  have hd := (B.quotientOrthogonalEquivDual hB U).finrank_eq.trans Subspace.dual_finrank_eq
  omega

private theorem orthogonal_orthogonal_eq {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (hRefl : B.IsRefl) (U : Submodule K V) :
    B.orthogonal (B.orthogonal U) = U := by
  have hle : U ≤ B.orthogonal (B.orthogonal U) := fun u hu w hw ↦ hRefl u w (hw u hu)
  have h1 := finrank_add_finrank_orthogonal B hB U
  have h2 := finrank_add_finrank_orthogonal B hB (B.orthogonal U)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Quotienting a symmetric real bilinear form restricted to `W` by a subspace `N ≤ W` lying in its
orthogonal radical preserves `bilinSignature`. -/
theorem bilinSignature_liftQ₂ {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Φ : LinearMap.BilinForm ℝ V) (hSymm : Φ.IsSymm) {N W : Submodule ℝ V}
    (hOrth : ∀ n ∈ N, ∀ w ∈ W, Φ n w = 0) :
    let N' : Submodule ℝ W := N.submoduleOf W
    bilinSignature (LinearMap.liftQ₂ N' N' (Φ.restrict W)
      (fun x hx ↦ LinearMap.ext fun y ↦ hOrth x.1 hx y.1 y.2)
      (fun y hy ↦ LinearMap.ext fun x ↦ hSymm.eq x.1 y.1 ▸ hOrth y.1 hy x.1 x.2)) =
      bilinSignature (Φ.restrict W) := by
  intro N'
  let Bq : LinearMap.BilinForm ℝ (W ⧸ N') := LinearMap.liftQ₂ N' N' (Φ.restrict W)
    (fun x hx ↦ LinearMap.ext fun y ↦ hOrth x.1 hx y.1 y.2)
    (fun y hy ↦ LinearMap.ext fun x ↦ hSymm.eq x.1 y.1 ▸ hOrth y.1 hy x.1 x.2)
  have hRad : N' ≤ (Φ.restrict W).toQuadraticMap.radical := by
    intro x hx
    rw [QuadraticMap.mem_radical_iff']
    refine ⟨hOrth x.1 hx x.1 x.2, fun y ↦ ?_⟩
    change Φ (x.1 + y.1) (x.1 + y.1) = Φ y.1 y.1
    simp only [map_add, LinearMap.add_apply]
    rw [hOrth x.1 hx y.1 y.2, hSymm.eq y.1 x.1, hOrth x.1 hx y.1 y.2, hOrth x.1 hx x.1 x.2]
    ring
  have hQeq : Bq.toQuadraticMap = (Φ.restrict W).toQuadraticMap.lift N' hRad := by
    ext q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rfl
  rw [bilinSignature_def, bilinSignature_def, hQeq,
    QuadraticForm.sigPos_lift, QuadraticForm.sigNeg_lift]

/-- **Isotropic orthogonal reduction of `bilinSignature`**: if `Φ` is a nondegenerate symmetric real
bilinear form on a finite-dimensional space `V` and `U ≤ Φ.orthogonal U` is an isotropic subspace,
then `bilinSignature Φ` equals `bilinSignature (Φ.restrict (Φ.orthogonal U))` shifted by
`(finrank ℝ U, finrank ℝ U)`. -/
theorem bilinSignature_of_isotropic {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Φ : LinearMap.BilinForm ℝ V) (hSymm : Φ.IsSymm)
    (hNondegen : Φ.Nondegenerate) {U : Submodule ℝ V} (hIso : U ≤ Φ.orthogonal U) :
    bilinSignature Φ =
      ((bilinSignature (Φ.restrict (Φ.orthogonal U))).1 + Module.finrank ℝ U,
       (bilinSignature (Φ.restrict (Φ.orthogonal U))).2 + Module.finrank ℝ U) := by
  let W := Φ.orthogonal U
  let U' : Submodule ℝ W := U.submoduleOf W
  obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl U'
  let C : Submodule ℝ V := C₀.map W.subtype
  have hCW : C ≤ W := Submodule.map_subtype_le W C₀
  have hDisjUC : Disjoint U C := by
    rw [Submodule.disjoint_def]
    rintro x hxU ⟨y, hyC₀, rfl⟩
    have hyU' : y ∈ U' := hxU
    have hy0 : y = 0 := Submodule.disjoint_def.mp hC₀.disjoint y hyU' hyC₀
    simp [hy0]
  have hSupUC : U ⊔ C = W := by
    refine le_antisymm (sup_le hIso hCW) fun w hw ↦ ?_
    have htop : (⟨w, hw⟩ : W) ∈ U' ⊔ C₀ := hC₀.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨u, hu, c, hc, huc⟩ := Submodule.mem_sup.mp htop
    have hw_eq : w = u.1 + c.1 := (congrArg Subtype.val huc).symm
    rw [hw_eq]
    exact Submodule.add_mem_sup hu ⟨c, hc, rfl⟩
  have hOrthUW : ∀ u ∈ U, ∀ w ∈ W, Φ u w = 0 := fun u hu w hw ↦ hw u hu
  have hRad : U' ≤ (Φ.restrict W).toQuadraticMap.radical := by
    intro x hx
    rw [QuadraticMap.mem_radical_iff']
    refine ⟨hOrthUW x.1 hx x.1 x.2, fun y ↦ ?_⟩
    change Φ (x.1 + y.1) (x.1 + y.1) = Φ y.1 y.1
    simp only [map_add, LinearMap.add_apply]
    rw [hOrthUW x.1 hx y.1 y.2, hSymm.eq y.1 x.1, hOrthUW x.1 hx y.1 y.2, hOrthUW x.1 hx x.1 x.2]
    ring
  have hSigCW : bilinSignature (Φ.restrict C) = bilinSignature (Φ.restrict W) := by
    let eC' : C₀ ≃ₗ[ℝ] C := C₀.equivMapOfInjective W.subtype W.injective_subtype
    let eQ : C₀ ≃ₗ[ℝ] (W ⧸ U') := (U'.quotientEquivOfIsCompl C₀ hC₀).symm
    have hEqv : (Φ.restrict C).toQuadraticMap.Equivalent
        ((Φ.restrict W).toQuadraticMap.lift U' hRad) := by
      refine ⟨{ toLinearEquiv := eC'.symm.trans eQ, map_app' := fun x ↦ ?_ }⟩
      obtain ⟨c, rfl⟩ := eC'.surjective x
      change ((Φ.restrict W).toQuadraticMap.lift U' hRad) (eQ (eC'.symm (eC' c))) =
        (Φ.restrict C).toQuadraticMap (eC' c)
      rw [eC'.symm_apply_apply]
      have hq : eQ c = Submodule.Quotient.mk c.1 := rfl
      rw [hq]
      rfl
    rw [bilinSignature_def, bilinSignature_def, hEqv.sigPos_eq, hEqv.sigNeg_eq,
      QuadraticForm.sigPos_lift, QuadraticForm.sigNeg_lift]
  have hDisjC : Disjoint C (Φ.orthogonal C) := by
    rw [Submodule.disjoint_def]
    intro x hxC hxOC
    have hxOW : x ∈ Φ.orthogonal W := by
      intro w hw
      rw [← hSupUC] at hw
      obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.mp hw
      rw [map_add, LinearMap.add_apply, hCW hxC u hu, hxOC c hc, add_zero]
    rw [orthogonal_orthogonal_eq Φ hNondegen hSymm.isRefl U] at hxOW
    exact Submodule.disjoint_def.mp hDisjUC x hxOW hxC
  have hComplC : IsCompl C (Φ.orthogonal C) :=
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hSymm.isRefl).2 hDisjC
  have hOrthCC : ∀ c ∈ C, ∀ d ∈ Φ.orthogonal C, Φ c d = 0 := fun c hc d hd ↦ hd c hc
  rw [bilinSignature_of_isCompl_orthogonal Φ hSymm hComplC hOrthCC, hSigCW]
  let Cperp := Φ.orthogonal C
  have hNondegenCperp : (Φ.restrict Cperp).toQuadraticMap.Nondegenerate := by
    have hndB : (Φ.restrict Cperp).Nondegenerate :=
      Φ.nondegenerate_restrict_of_disjoint_orthogonal hSymm.isRefl
        (by
          rw [orthogonal_orthogonal_eq Φ hNondegen hSymm.isRefl C]
          exact hComplC.disjoint.symm)
    have hflip : LinearMap.flip (Φ.restrict Cperp) = Φ.restrict Cperp := by
      ext x y; exact hSymm.eq y.1 x.1
    exact LinearMap.BilinForm.Nondegenerate.toQuadraticMap hndB hflip
  have hUCperp : U ≤ Cperp := fun u hu c hc ↦ hSymm.eq c u ▸ hCW hc u hu
  have hDimUC : Module.finrank ℝ U + Module.finrank ℝ C = Module.finrank ℝ W := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U C
    rw [hSupUC, hDisjUC.eq_bot, finrank_bot, add_zero] at h
    exact h.symm
  have hDimUW := finrank_add_finrank_orthogonal Φ hNondegen U
  have hDimCC := Submodule.finrank_add_eq_of_isCompl hComplC
  have hDimCperp : Module.finrank ℝ Cperp = 2 * Module.finrank ℝ U := by
    change Module.finrank ℝ (Φ.orthogonal C) = 2 * Module.finrank ℝ U
    change Module.finrank ℝ C + Module.finrank ℝ (Φ.orthogonal C) = Module.finrank ℝ V at hDimCC
    change Module.finrank ℝ U + Module.finrank ℝ (Φ.orthogonal U) = Module.finrank ℝ V at hDimUW
    change Module.finrank ℝ U + Module.finrank ℝ C = Module.finrank ℝ (Φ.orthogonal U) at hDimUC
    omega
  let UperpSub : Submodule ℝ Cperp := U.submoduleOf Cperp
  have hDimUperpSub : Module.finrank ℝ UperpSub = Module.finrank ℝ U :=
    (Submodule.submoduleOfEquivOfLe hUCperp).finrank_eq
  have hLePos : sigPos (Φ.restrict Cperp).toQuadraticMap + Module.finrank ℝ UperpSub ≤
      Module.finrank ℝ Cperp :=
    QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := (Φ.restrict Cperp).toQuadraticMap)
      (V := UperpSub) fun x hx ↦ by
        change Φ x.1 x.1 ≤ 0
        exact (hIso hx x.1 hx).le
  have hLeNeg : sigNeg (Φ.restrict Cperp).toQuadraticMap + Module.finrank ℝ UperpSub ≤
      Module.finrank ℝ Cperp := by
    rw [← sigPos_neg]
    exact QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -(Φ.restrict Cperp).toQuadraticMap)
      (V := UperpSub) fun x hx ↦ by
        change -(Φ x.1 x.1) ≤ 0
        have h0 : Φ x.1 x.1 = 0 := hIso hx x.1 hx
        rw [h0, neg_zero]
  have hSumCperp := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate
    (Φ.restrict Cperp).toQuadraticMap hNondegenCperp
  rw [bilinSignature_fst, bilinSignature_snd]
  have hPosC : (bilinSignature (Φ.restrict (Φ.orthogonal C))).1 = Module.finrank ℝ U := by
    rw [bilinSignature_fst]
    change sigPos (Φ.restrict Cperp).toQuadraticMap = Module.finrank ℝ U
    omega
  have hNegC : (bilinSignature (Φ.restrict (Φ.orthogonal C))).2 = Module.finrank ℝ U := by
    rw [bilinSignature_snd]
    change sigNeg (Φ.restrict Cperp).toQuadraticMap = Module.finrank ℝ U
    omega
  rw [hPosC, hNegC]

/-- The **signed integer signature** `n₊ - n₋ ∈ ℤ` of a real bilinear form `B`. -/
noncomputable def signedBilinSignature {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) : ℤ :=
  ((bilinSignature B).1 : ℤ) - ((bilinSignature B).2 : ℤ)

@[grind =]
theorem signedBilinSignature_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) :
    signedBilinSignature B = ((bilinSignature B).1 : ℤ) - ((bilinSignature B).2 : ℤ) := by
  rfl

/-- Isometric real bilinear forms have equal `signedBilinSignature`. -/
theorem signedBilinSignature_congr {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] {B₁ : LinearMap.BilinForm ℝ V₁}
    {B₂ : LinearMap.BilinForm ℝ V₂} (e : V₁ ≃ₗ[ℝ] V₂) (he : ∀ x y, B₁ x y = B₂ (e x) (e y)) :
    signedBilinSignature B₁ = signedBilinSignature B₂ := by
  rw [signedBilinSignature_def, signedBilinSignature_def, bilinSignature_congr e he]

@[simp]
theorem signedBilinSignature_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Subsingleton V] (B : LinearMap.BilinForm ℝ V) : signedBilinSignature B = 0 := by
  simp [signedBilinSignature_def]

@[simp]
theorem signedBilinSignature_smul_of_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) {c : ℝ} (hc : 0 < c) :
    signedBilinSignature (c • B) = signedBilinSignature B := by
  simp [signedBilinSignature_def, hc]

@[simp]
theorem signedBilinSignature_smul_of_neg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) {c : ℝ} (hc : c < 0) :
    signedBilinSignature (c • B) = -signedBilinSignature B := by
  rw [signedBilinSignature_def, signedBilinSignature_def, bilinSignature_smul_of_neg B hc]; ring

@[simp]
theorem signedBilinSignature_neg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) : signedBilinSignature (-B) = -signedBilinSignature B := by
  rw [signedBilinSignature_def, signedBilinSignature_def, bilinSignature_neg]; ring

/-- Scaling a real bilinear form by `k.negOnePow` multiplies `signedBilinSignature` by
`(k.negOnePow : ℤ)`. -/
theorem signedBilinSignature_smul_negOnePow {V : Type*} [AddCommGroup V] [Module ℝ V]
    (k : ℤ) (B : LinearMap.BilinForm ℝ V) :
    signedBilinSignature ((k.negOnePow : ℝ) • B) = (k.negOnePow : ℤ) * signedBilinSignature B := by
  rcases Int.even_or_odd k with hk | hk
  · rw [Int.negOnePow_even _ hk, Units.val_one, Int.cast_one, one_smul, one_mul]
  · rw [Int.negOnePow_odd _ hk, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_smul, signedBilinSignature_neg, neg_one_mul]

/-- Any real bilinear form vanishing on the diagonal has inertia signature `(0, 0)`. -/
theorem bilinSignature_eq_zero_of_diag_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (h : ∀ x, B x x = 0) : bilinSignature B = (0, 0) := by
  by_cases hfin : Module.Finite ℝ V
  ·exact Prod.ext
      ((QuadraticForm.forall_nonpos_iff_sigPos_eq_zero B.toQuadraticMap).mp fun x ↦ (h x).le)
      ((QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero B.toQuadraticMap).mp fun x ↦ (h x).ge)
  · exact Prod.ext (QuadraticForm.sigPos_eq_zero_of_not_finite _ hfin)
      (QuadraticForm.sigNeg_eq_zero_of_not_finite _ hfin)

/-- Any real bilinear form vanishing on the diagonal has `signedBilinSignature = 0`. -/
theorem signedBilinSignature_eq_zero_of_diag_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (h : ∀ x, B x x = 0) : signedBilinSignature B = 0 := by
  rw [signedBilinSignature_def, bilinSignature_eq_zero_of_diag_eq_zero h]; simp

/-- Additivity of `signedBilinSignature` across an orthogonal complementary splitting. -/
theorem signedBilinSignature_of_isCompl_orthogonal {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Φ : LinearMap.BilinForm ℝ V) (hSymm : Φ.IsSymm)
    {A B : Submodule ℝ V} (hAB : IsCompl A B) (horth : ∀ a ∈ A, ∀ b ∈ B, Φ a b = 0) :
    signedBilinSignature Φ =
      signedBilinSignature (Φ.restrict A) + signedBilinSignature (Φ.restrict B) := by
  rw [signedBilinSignature_def, bilinSignature_of_isCompl_orthogonal Φ hSymm hAB horth,
    signedBilinSignature_def, signedBilinSignature_def]
  push_cast; ring

/-- Additivity of `signedBilinSignature` across a finite orthogonal direct sum of subspaces. -/
theorem signedBilinSignature_of_isInternal {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Φ : LinearMap.BilinForm ℝ V) (hSymm : Φ.IsSymm)
    {S : ι → Submodule ℝ V} (hInt : (by classical exact DirectSum.IsInternal S))
    (horth : ∀ {i j}, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j, Φ u v = 0)
    (s : Finset ι) (hs : ∀ i, i ∉ s → S i = ⊥) :
    signedBilinSignature Φ = ∑ i ∈ s, signedBilinSignature (Φ.restrict (S i)) := by
  rw [signedBilinSignature_def, bilinSignature_of_isInternal Φ hSymm hInt horth s hs]
  simp_rw [signedBilinSignature_def]; push_cast; rw [Finset.sum_sub_distrib]

/-- Quotienting by a subspace in the radical preserves `signedBilinSignature`. -/
theorem signedBilinSignature_liftQ₂ {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Φ : LinearMap.BilinForm ℝ V) (hSymm : Φ.IsSymm)
    {N W : Submodule ℝ V} (hOrth : ∀ n ∈ N, ∀ w ∈ W, Φ n w = 0) :
    let N' : Submodule ℝ W := N.submoduleOf W
    signedBilinSignature (LinearMap.liftQ₂ N' N' (Φ.restrict W)
      (fun x hx ↦ LinearMap.ext fun y ↦ hOrth x.1 hx y.1 y.2)
      (fun y hy ↦ LinearMap.ext fun x ↦ hSymm.eq x.1 y.1 ▸ hOrth y.1 hy x.1 x.2)) =
      signedBilinSignature (Φ.restrict W) := by
  intro N'; rw [signedBilinSignature_def, bilinSignature_liftQ₂ Φ hSymm hOrth,
    signedBilinSignature_def]

/-- **Isotropic orthogonal reduction of `signedBilinSignature`**: the `(finrank ℝ U, finrank ℝ U)`
hyperbolic shift cancels, so `signedBilinSignature Φ = signedBilinSignature (Φ.restrict U⊥)`. -/
theorem signedBilinSignature_of_isotropic {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Φ : LinearMap.BilinForm ℝ V) (hSymm : Φ.IsSymm)
    (hNondegen : Φ.Nondegenerate) {U : Submodule ℝ V} (hIso : U ≤ Φ.orthogonal U) :
    signedBilinSignature Φ = signedBilinSignature (Φ.restrict (Φ.orthogonal U)) := by
  rw [signedBilinSignature_def, bilinSignature_of_isotropic Φ hSymm hNondegen hIso,
    signedBilinSignature_def]
  push_cast; ring

end BilinSignature

/-! ### 3. Real Weil Operator, Weil-Twisted Positivity, and the Pure Hodge Index Theorem -/

section PureHodgeIndex

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

/-- The **real Weil operator** `C_ℝ : RatRealification Vℚ →ₗ[ℝ] RatRealification Vℚ` descended from
`hs.weilOperator : Vℂ →ₗ[ℂ] Vℂ` along `ratRealificationEquivRealPoints`. -/
noncomputable def HodgeStructureOn.realWeilOperator (hℚ : IsBaseChange ℚ ιℚ)
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (hs : HodgeStructure hℂ n) :
    RatRealification Vℚ →ₗ[ℝ] RatRealification Vℚ :=
  (ratRealificationEquivRealPoints hℚ hℂ).symm.toLinearMap ∘ₗ
    ((hs.weilOperator.restrictScalars ℝ).restrict fun x hx ↦ by
      rw [mem_realPoints] at hx ⊢
      have hx' : (latticeConjugation hℂ).toEquiv x = x := by
        simpa only [latticeConjugation_toEquiv_apply] using hx
      have hconj := hs.conj_weilOperator x
      rw [hx'] at hconj
      simpa only [LinearMap.coe_restrictScalars, latticeConjugation_toEquiv_apply] using
        hconj) ∘ₗ
      (ratRealificationEquivRealPoints hℚ hℂ).toLinearMap

@[simp, grind =]
theorem HodgeStructureOn.ratRealToComplex_realWeilOperator (hℚ : IsBaseChange ℚ ιℚ)
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (hs : HodgeStructure hℂ n) (x : RatRealification Vℚ) :
    ratRealToComplex hℚ hℂ (hs.realWeilOperator hℚ x) =
      hs.weilOperator (ratRealToComplex hℚ hℂ x) := by
  rw [HodgeStructureOn.realWeilOperator, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    ratRealToComplex_ratRealificationEquivRealPoints_symm]
  rfl

/-- `ratRealificationComplexEquiv` intertwines `(hs.realWeilOperator hℚ).baseChange ℂ` with
`hs.weilOperator`. -/
theorem HodgeStructureOn.ratRealificationComplexEquiv_baseChange_realWeilOperator
    (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (hs : HodgeStructure hℂ n)
    (u : ℂ ⊗[ℝ] RatRealification Vℚ) :
    ratRealificationComplexEquiv hℚ hℂ ((hs.realWeilOperator hℚ).baseChange ℂ u) =
      hs.weilOperator (ratRealificationComplexEquiv hℚ hℂ u) := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul z x =>
    rw [LinearMap.baseChange_tmul, ratRealificationComplexEquiv_tmul,
      ratRealificationComplexEquiv_tmul, hs.ratRealToComplex_realWeilOperator, map_smul]

/-- `C_ℝ ^ 2 = (-1)^n • id` on `RatRealification Vℚ`. -/
@[simp]
theorem HodgeStructureOn.realWeilOperator_comp_self (hℚ : IsBaseChange ℚ ιℚ)
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (hs : HodgeStructure hℂ n) :
    hs.realWeilOperator hℚ ∘ₗ hs.realWeilOperator hℚ = (n.negOnePow : ℤ) • LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  apply ratRealToComplex_injective hℚ hℂ
  have hsq : hs.weilOperator (hs.weilOperator (ratRealToComplex hℚ hℂ x)) =
      ((-1 : ℂ) ^ n) • ratRealToComplex hℚ hℂ x := by
    simpa using DFunLike.congr_fun hs.weilOperator_comp_weilOperator (ratRealToComplex hℚ hℂ x)
  have hsign : ((-1 : ℂ) ^ n) = ((n.negOnePow : ℤ) : ℂ) := by
    rcases Int.even_or_odd n with hn | hn
    · rw [Int.negOnePow_even _ hn, hn.neg_one_zpow]; norm_num
    · rw [Int.negOnePow_odd _ hn, hn.neg_one_zpow]; norm_num
  change ratRealToComplex hℚ hℂ (hs.realWeilOperator hℚ (hs.realWeilOperator hℚ x)) =
    ratRealToComplex hℚ hℂ ((n.negOnePow : ℤ) • x)
  rw [hs.ratRealToComplex_realWeilOperator, hs.ratRealToComplex_realWeilOperator, hsq, hsign,
    map_zsmul]
  calc ((n.negOnePow : ℤ) : ℂ) • ratRealToComplex hℚ hℂ x
      = ((n.negOnePow : ℤ) • (1 : ℂ)) • ratRealToComplex hℚ hℂ x := by simp
    _ = (n.negOnePow : ℤ) • ratRealToComplex hℚ hℂ x := by rw [smul_assoc, one_smul]

/-- In even weight `Even n`, `C_ℝ` is an `ℝ`-linear involution (`C_ℝ ∘ₗ C_ℝ = id`). -/
theorem HodgeStructureOn.realWeilOperator_comp_self_of_even (hℚ : IsBaseChange ℚ ιℚ)
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (hs : HodgeStructure hℂ n) (hn : Even n) :
    hs.realWeilOperator hℚ ∘ₗ hs.realWeilOperator hℚ = LinearMap.id := by
  rw [hs.realWeilOperator_comp_self hℚ, Int.negOnePow_even _ hn, Units.val_one, one_smul]

/-- The **untwisted real bilinear form** `S_ℝ = S.baseChange ℝ` on `RatRealification Vℚ`. -/
noncomputable def untwistedRealForm (S : LinearMap.BilinForm ℚ Vℚ) :
    LinearMap.BilinForm ℝ (RatRealification Vℚ) :=
  S.baseChange ℝ

theorem untwistedRealForm_def (S : LinearMap.BilinForm ℚ Vℚ) :
    untwistedRealForm S = S.baseChange ℝ := by
  rfl

@[simp, grind =]
theorem untwistedRealForm_tmul (S : LinearMap.BilinForm ℚ Vℚ) (r₁ r₂ : ℝ) (x y : Vℚ) :
    untwistedRealForm S (r₁ ⊗ₜ[ℚ] x) (r₂ ⊗ₜ[ℚ] y) = r₁ * r₂ * (S x y : ℝ) := by
  rw [untwistedRealForm_def, LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]
  change (S x y : ℝ) * (r₁ * r₂) = r₁ * r₂ * (S x y : ℝ)
  ring

theorem untwistedRealForm_symm_weight {S : LinearMap.BilinForm ℚ Vℚ} {n : ℤ}
    (hS : ∀ x y, S y x = (n.negOnePow : ℚ) * S x y) (x y : RatRealification Vℚ) :
    untwistedRealForm S y x = (n.negOnePow : ℝ) * untwistedRealForm S x y := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, mul_add, ha, hb]
  | tmul r₁ v₁ =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, mul_add, ha, hb]
    | tmul r₂ v₂ =>
      rw [untwistedRealForm_tmul, untwistedRealForm_tmul, hS v₁ v₂, Rat.cast_mul,
        Rat.cast_intCast]
      ring

theorem isSymm_untwistedRealForm_of_even {S : LinearMap.BilinForm ℚ Vℚ} {n : ℤ}
    (hS : ∀ x y, S y x = (n.negOnePow : ℚ) * S x y) (hn : Even n) :
    (untwistedRealForm S).IsSymm where
  eq x y := by
    rw [untwistedRealForm_symm_weight hS y x, Int.negOnePow_even _ hn, Units.val_one,
      Int.cast_one, one_mul]

/-- The **Weil-twisted real bilinear form** `(x, y) ↦ S_ℝ(C_ℝ x, y)` on `RatRealification Vℚ`. -/
noncomputable def weilTwistedRealForm (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} (hs : HodgeStructure hℂ n) (S : LinearMap.BilinForm ℚ Vℚ) :
    LinearMap.BilinForm ℝ (RatRealification Vℚ) :=
  (untwistedRealForm S).comp (hs.realWeilOperator hℚ) LinearMap.id

theorem weilTwistedRealForm_def (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} (hs : HodgeStructure hℂ n) (S : LinearMap.BilinForm ℚ Vℚ) :
    weilTwistedRealForm hℚ hs S =
      (untwistedRealForm S).comp (hs.realWeilOperator hℚ) LinearMap.id := by
  rfl

@[simp, grind =]
theorem weilTwistedRealForm_apply (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} (hs : HodgeStructure hℂ n) (S : LinearMap.BilinForm ℚ Vℚ)
    (x y : RatRealification Vℚ) :
    weilTwistedRealForm hℚ hs S x y = untwistedRealForm S (hs.realWeilOperator hℚ x) y := by
  rfl

/-- Cast to `ℂ`, `weilTwistedRealForm hℚ hs S x y` equals the Hermitian Hodge form evaluated on
`ratRealToComplex hℚ hℂ x` and `ratRealToComplex hℚ hℂ y`. -/
theorem RatPolarization.hodgeForm_ratRealToComplex {hℚ : IsBaseChange ℚ ιℚ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {hs : HodgeStructure hℂ n}
    (P : RatPolarization hℚ hℂ hs) (x y : RatRealification Vℚ) :
    P.hodgeForm (ratRealToComplex hℚ hℂ x) (ratRealToComplex hℚ hℂ y) =
      (weilTwistedRealForm hℚ hs P.S x y : ℂ) := by
  rw [P.hodgeForm_apply, latticeConj_ratRealToComplex, ← hs.ratRealToComplex_realWeilOperator,
    ratBilinFormToComplex_ratRealToComplex, weilTwistedRealForm_apply, untwistedRealForm_def]

namespace IsRatPolarization

variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {n : ℤ} {hs : HodgeStructure hℂ n} {S : LinearMap.BilinForm ℚ Vℚ}

/-- For any rational polarization (even or odd weight), `untwistedRealForm S` is nondegenerate. -/
theorem nondegenerate_untwistedRealForm (hS : IsRatPolarization hℚ hℂ hs S) :
    (untwistedRealForm S).Nondegenerate :=
  hS.nondegenerate.baseChange ℝ

/-- `hs.realWeilOperator hℚ` is an isometry of `untwistedRealForm S`. -/
theorem isOrthogonal_realWeilOperator (hS : IsRatPolarization hℚ hℂ hs S)
    (x y : RatRealification Vℚ) :
    untwistedRealForm S (hs.realWeilOperator hℚ x) (hs.realWeilOperator hℚ y) =
      untwistedRealForm S x y := by
  apply Complex.ofReal_injective
  rw [untwistedRealForm_def, ← ratBilinFormToComplex_ratRealToComplex hℚ hℂ S,
    ← ratBilinFormToComplex_ratRealToComplex hℚ hℂ S,
    hs.ratRealToComplex_realWeilOperator, hs.ratRealToComplex_realWeilOperator]
  exact hS.isOrthogonal_weilOperator _ _

/-- **Symmetry of `weilTwistedRealForm`** in arbitrary weight `n : ℤ`. -/
theorem isSymm_weilTwistedRealForm (hS : IsRatPolarization hℚ hℂ hs S) :
    (weilTwistedRealForm hℚ hs S).IsSymm where
  eq x y := by
    let P : RatPolarization hℚ hℂ hs := ⟨S, hS⟩
    apply Complex.ofReal_injective
    have h1 := P.hodgeForm_ratRealToComplex x y
    have h2 := P.hodgeForm_ratRealToComplex y x
    have hsymm := P.isSymm_hodgeForm.eq (ratRealToComplex hℚ hℂ x) (ratRealToComplex hℚ hℂ y)
    rw [h1, h2, Complex.conj_ofReal] at hsymm
    exact hsymm

/-- **Positive definiteness of `weilTwistedRealForm`** in arbitrary weight `n : ℤ` (both even and
odd, without finite-dimensionality). -/
theorem posDef_weilTwistedRealForm (hS : IsRatPolarization hℚ hℂ hs S) :
    (weilTwistedRealForm hℚ hs S).toQuadraticMap.PosDef := by
  let P : RatPolarization hℚ hℂ hs := ⟨S, hS⟩
  intro x hx0
  have hu0 : ratRealToComplex hℚ hℂ x ≠ 0 := fun h0 ↦
    hx0 (ratRealToComplex_injective hℚ hℂ (h0.trans (map_zero _).symm))
  have hpos := P.hodgeForm_self_pos hu0
  rw [P.hodgeForm_ratRealToComplex x x] at hpos
  rw [Complex.lt_def] at hpos
  simpa using hpos.1

/-- On `[FiniteDimensional ℚ Vℚ]`, `weilTwistedRealForm hℚ hs S` has inertia signature
`(finrank ℚ Vℚ, 0)` for every weight `n : ℤ`. -/
theorem bilinSignature_weilTwistedRealForm [FiniteDimensional ℚ Vℚ]
    (hS : IsRatPolarization hℚ hℂ hs S) :
    bilinSignature (weilTwistedRealForm hℚ hs S) = (Module.finrank ℚ Vℚ, 0) := by
  have hPos := hS.posDef_weilTwistedRealForm
  have hNeg0 : sigNeg (weilTwistedRealForm hℚ hs S).toQuadraticMap = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hPos).1
  have hRad0 : (weilTwistedRealForm hℚ hs S).toQuadraticMap.radical = ⊥ :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hPos).2
  have hSum := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical
    (Q := (weilTwistedRealForm hℚ hs S).toQuadraticMap)
  rw [hNeg0, hRad0, finrank_bot, add_zero, add_zero, Module.finrank_baseChange] at hSum
  rw [bilinSignature_def, hSum, hNeg0]

end IsRatPolarization

private theorem baseChange_eigenspace_real {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : Module.End ℝ W) (μ : ℝ) :
    (Module.End.eigenspace f μ).baseChange ℂ =
      Module.End.eigenspace (f.baseChange ℂ) (μ : ℂ) := by
  apply le_antisymm
  · rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change (1 : ℂ) ⊗ₜ[ℝ] x ∈ Module.End.eigenspace (f.baseChange ℂ) (μ : ℂ)
    rw [Module.End.mem_eigenspace_iff, LinearMap.baseChange_tmul,
      Module.End.mem_eigenspace_iff.mp hx, TensorProduct.tmul_smul, Complex.coe_smul]
    rfl
  · intro u hu
    rw [Module.End.mem_eigenspace_iff] at hu
    obtain ⟨w₁, w₂, rfl⟩ := exists_one_tmul_add_I_tmul u
    have hcalc1 : f.baseChange ℂ (1 ⊗ₜ[ℝ] w₁ + Complex.I ⊗ₜ[ℝ] w₂) =
        1 ⊗ₜ[ℝ] f w₁ + Complex.I ⊗ₜ[ℝ] f w₂ := by simp
    have hcalc2 : (μ : ℂ) • (1 ⊗ₜ[ℝ] w₁ + Complex.I ⊗ₜ[ℝ] w₂) =
        1 ⊗ₜ[ℝ] (μ • w₁) + Complex.I ⊗ₜ[ℝ] (μ • w₂) := by
      have h1 : (μ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] w₁) = (1 : ℂ) ⊗ₜ[ℝ] (μ • w₁) := by
        calc (μ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] w₁)
            = (μ • (1 : ℂ)) ⊗ₜ[ℝ] w₁ := by
                rw [TensorProduct.smul_tmul', smul_eq_mul, Complex.real_smul]
          _ = (1 : ℂ) ⊗ₜ[ℝ] (μ • w₁) := by rw [TensorProduct.smul_tmul]
      have h2 : (μ : ℂ) • (Complex.I ⊗ₜ[ℝ] w₂) = Complex.I ⊗ₜ[ℝ] (μ • w₂) := by
        calc (μ : ℂ) • (Complex.I ⊗ₜ[ℝ] w₂)
            = (μ • Complex.I) ⊗ₜ[ℝ] w₂ := by
                rw [TensorProduct.smul_tmul', smul_eq_mul, Complex.real_smul]
          _ = Complex.I ⊗ₜ[ℝ] (μ • w₂) := by rw [TensorProduct.smul_tmul]
      rw [smul_add, h1, h2]
    rw [hcalc1, hcalc2, one_tmul_add_I_tmul_inj] at hu
    have hw₁ : (1 : ℂ) ⊗ₜ[ℝ] w₁ ∈ (Module.End.eigenspace f μ).baseChange ℂ :=
      Submodule.tmul_mem_baseChange_of_mem 1 (Module.End.mem_eigenspace_iff.mpr hu.1)
    have hw₂ : Complex.I ⊗ₜ[ℝ] w₂ ∈ (Module.End.eigenspace f μ).baseChange ℂ :=
      Submodule.tmul_mem_baseChange_of_mem Complex.I (Module.End.mem_eigenspace_iff.mpr hu.2)
    exact add_mem hw₁ hw₂

private theorem finrank_biSup_of_iSupIndep {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {f : ι → Submodule K V} (hf : iSupIndep f)
    (t : Finset ι) :
    Module.finrank K ↥(⨆ i ∈ t, f i : Submodule K V) = ∑ i ∈ t, Module.finrank K (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), f i) = ⊥ := by simp
    rw [hbot, finrank_bot, Finset.sum_empty]
  | @insert a t hat ih =>
    have hSup : (⨆ i ∈ insert a t, f i) = f a ⊔ (⨆ i ∈ t, f i) := by
      simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
    have hDisj : Disjoint (f a) (⨆ i ∈ t, f i) := by
      refine (hf a).mono_right (iSup₂_le fun i hi ↦ ?_)
      have hne : i ≠ a := fun hia ↦ hat (hia ▸ hi)
      exact le_iSup₂_of_le i hne le_rfl
    have hDim := Submodule.finrank_sup_add_finrank_inf_eq (f a) (⨆ i ∈ t, f i)
    rw [hDisj.eq_bot, finrank_bot, add_zero] at hDim
    rw [hSup, hDim, ih, Finset.sum_insert hat]

private theorem finrank_realWeilOperator_eigenspace [FiniteDimensional ℚ Vℚ]
    (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (hs : HodgeStructure hℂ n)
    (μ : ℝ) [DecidablePred fun p : ℤ ↦ Complex.I ^ (2 * p - n) = (μ : ℂ)] :
    Module.finrank ℝ (Module.End.eigenspace (hs.realWeilOperator hℚ) μ) =
      ∑ p ∈ hs.hodgeSupport with Complex.I ^ (2 * p - n) = (μ : ℂ), hs.hodgeNumber p := by
  have : FiniteDimensional ℂ Vℂ := Module.Finite.equiv (rationalToComplexLinearEquiv hℚ hℂ)
  let Eℝ := Module.End.eigenspace (hs.realWeilOperator hℚ) μ
  let e := ratRealificationComplexEquiv hℚ hℂ
  have hMap : (Module.End.eigenspace ((hs.realWeilOperator hℚ).baseChange ℂ) (μ : ℂ)).map
      e.toLinearMap = Module.End.eigenspace hs.weilOperator (μ : ℂ) := by
    apply le_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      change u ∈ Module.End.eigenspace ((hs.realWeilOperator hℚ).baseChange ℂ) (μ : ℂ) at hu
      rw [Module.End.mem_eigenspace_iff] at hu ⊢
      rw [LinearEquiv.coe_toLinearMap,
        ← hs.ratRealificationComplexEquiv_baseChange_realWeilOperator, hu, map_smul]
    · intro y hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change y ∈ Module.End.eigenspace hs.weilOperator (μ : ℂ) at hy
      change e.symm y ∈ Module.End.eigenspace ((hs.realWeilOperator hℚ).baseChange ℂ) (μ : ℂ)
      rw [Module.End.mem_eigenspace_iff] at hy ⊢
      apply e.injective
      rw [hs.ratRealificationComplexEquiv_baseChange_realWeilOperator, e.apply_symm_apply,
        map_smul, e.apply_symm_apply, hy]
  have hDim1 : Module.finrank ℝ Eℝ =
      Module.finrank ℂ (Module.End.eigenspace hs.weilOperator (μ : ℂ)) := by
    calc Module.finrank ℝ Eℝ
        = Module.finrank ℂ (ℂ ⊗[ℝ] Eℝ) := by rw [Module.finrank_baseChange]
      _ = Module.finrank ℂ (Eℝ.baseChange ℂ) :=
          (Submodule.toBaseChange.toLinearEquiv ℂ Eℝ).finrank_eq
      _ = Module.finrank ℂ
            (Module.End.eigenspace ((hs.realWeilOperator hℚ).baseChange ℂ) (μ : ℂ)) :=
          by rw [baseChange_eigenspace_real]
      _ = Module.finrank ℂ (Module.End.eigenspace hs.weilOperator (μ : ℂ)) := by
          rw [← hMap]
          exact (e.ofSubmodules _ _ rfl).finrank_eq
  let s : Finset ℤ := {p ∈ hs.hodgeSupport | Complex.I ^ (2 * p - n) = (μ : ℂ)}
  have hSupEq : (⨆ p, ⨆ (_ : Complex.I ^ (2 * p - n) = (μ : ℂ)), hs.piece p) =
      ⨆ p ∈ s, hs.piece p := by
    refine le_antisymm (iSup₂_le fun p hp ↦ ?_) (iSup₂_le fun p hp ↦ ?_)
    · by_cases hmem : p ∈ hs.hodgeSupport
      · exact le_iSup₂_of_le p (Finset.mem_filter.mpr ⟨hmem, hp⟩) le_rfl
      · rw [hs.notMem_hodgeSupport_iff.mp hmem]; exact bot_le
    · exact le_iSup₂_of_le p (Finset.mem_filter.mp hp).2 le_rfl
  rw [hDim1, hs.eigenspace_weilOperator (μ : ℂ), hSupEq,
    finrank_biSup_of_iSupIndep hs.piece_iSupIndep s]
  exact Finset.sum_congr (by ext p; simp [s]) fun p _ ↦ (hs.hodgeNumber_def p).symm

private theorem isCompl_eigenspace_of_comp_self_eq_id {W : Type*} [AddCommGroup W] [Module ℝ W]
    (C : Module.End ℝ W) (hC : C ∘ₗ C = LinearMap.id) :
    IsCompl (Module.End.eigenspace C 1) (Module.End.eigenspace C (-1)) := by
  have hsq : ∀ x, C (C x) = x := fun x ↦ DFunLike.congr_fun hC x
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx1 hx2
    rw [Module.End.mem_eigenspace_iff, one_smul] at hx1
    rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hx2
    have h2 : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      nth_rewrite 2 [← hx1]
      rw [hx2, add_neg_cancel]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let u : W := (2⁻¹ : ℝ) • (x + C x)
    let v : W := (2⁻¹ : ℝ) • (x - C x)
    have hu : u ∈ Module.End.eigenspace C 1 := by
      rw [Module.End.mem_eigenspace_iff, one_smul]
      simp only [u, map_smul, map_add, hsq, add_comm]
    have hv : v ∈ Module.End.eigenspace C (-1) := by
      rw [Module.End.mem_eigenspace_iff, neg_one_smul]
      simp only [v, map_smul, map_sub, hsq, ← smul_neg, neg_sub]
    have hsum : u + v = x := by
      simp only [u, v, ← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul]
      norm_num
    rw [← hsum]
    exact Submodule.add_mem_sup hu hv

private theorem I_zpow_two_mul_sub_of_even {n : ℤ} (hn : Even n) (p : ℤ) :
    Complex.I ^ (2 * p - n) = (-1 : ℂ) ^ (p - n / 2) := by
  obtain ⟨m, rfl⟩ := hn
  have hexp : 2 * p - (m + m) = 2 * (p - (m + m) / 2) := by omega
  rw [hexp, zpow_mul, show Complex.I ^ (2 : ℤ) = -1 by norm_num]

private theorem I_zpow_eq_one_iff_of_even {n : ℤ} (hn : Even n) (p : ℤ) :
    Complex.I ^ (2 * p - n) = (1 : ℂ) ↔ Even (p - n / 2) := by
  rw [I_zpow_two_mul_sub_of_even hn p]
  rcases Int.even_or_odd (p - n / 2) with h | h
  · simp [h, h.neg_one_zpow]
  · rw [h.neg_one_zpow]
    exact ⟨fun h1 ↦ False.elim (by norm_num at h1),
      fun hev ↦ False.elim ((Int.not_even_iff_odd.mpr h) hev)⟩

private theorem I_zpow_eq_neg_one_iff_of_even {n : ℤ} (hn : Even n) (p : ℤ) :
    Complex.I ^ (2 * p - n) = (-1 : ℂ) ↔ Odd (p - n / 2) := by
  rw [I_zpow_two_mul_sub_of_even hn p]
  rcases Int.even_or_odd (p - n / 2) with h | h
  · rw [h.neg_one_zpow]
    exact ⟨fun h1 ↦ False.elim (by norm_num at h1),
      fun hodd ↦ False.elim ((Int.not_odd_iff_even.mpr h) hodd)⟩
  · simp [h, h.neg_one_zpow]

namespace IsRatPolarization

variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {n : ℤ} {hs : HodgeStructure hℂ n} {S : LinearMap.BilinForm ℚ Vℚ}

/-- **Even-Weight Hodge Index Theorem (`bilinSignature` form)**: for any rational polarization `S`
of an even-weight (`Even n`) pure Hodge structure `hs` on `[FiniteDimensional ℚ Vℚ]`, the untwisted
real bilinear form `untwistedRealForm S = S.baseChange ℝ` has inertia signature
`(∑_{p : Even (p - n / 2)} h^{p, n-p}, ∑_{p : Odd (p - n / 2)} h^{p, n-p})`. -/
theorem bilinSignature_untwistedRealForm_of_even [FiniteDimensional ℚ Vℚ]
    (hS : IsRatPolarization hℚ hℂ hs S) (hn : Even n) :
    bilinSignature (untwistedRealForm S) =
      (∑ p ∈ hs.hodgeSupport with Even (p - n / 2), hs.hodgeNumber p,
       ∑ p ∈ hs.hodgeSupport with Odd (p - n / 2), hs.hodgeNumber p) := by
  classical
  let C := hs.realWeilOperator hℚ
  let Epos := Module.End.eigenspace C 1
  let Eneg := Module.End.eigenspace C (-1)
  have hCompl : IsCompl Epos Eneg :=
    isCompl_eigenspace_of_comp_self_eq_id C (hs.realWeilOperator_comp_self_of_even hℚ hn)
  have hPosE : ((untwistedRealForm S).toQuadraticMap.restrict Epos).PosDef := by
    intro ⟨x, hx⟩ hx0
    have hxC : C x = x := by simpa [Epos, Module.End.mem_eigenspace_iff] using hx
    have hpos := hS.posDef_weilTwistedRealForm (x := x) (by simpa using hx0)
    change 0 < weilTwistedRealForm hℚ hs S x x at hpos
    rw [weilTwistedRealForm_apply, show hs.realWeilOperator hℚ x = x from hxC] at hpos
    exact hpos
  have hNegE : ((-(untwistedRealForm S).toQuadraticMap).restrict Eneg).PosDef := by
    intro ⟨x, hx⟩ hx0
    have hxC : C x = -x := by
      have hm := Module.End.mem_eigenspace_iff.mp hx
      simpa using hm
    have hpos := hS.posDef_weilTwistedRealForm (x := x) (by simpa using hx0)
    change 0 < weilTwistedRealForm hℚ hs S x x at hpos
    rw [weilTwistedRealForm_apply, show hs.realWeilOperator hℚ x = -x from hxC, map_neg,
      LinearMap.neg_apply] at hpos
    simpa using hpos
  have hNonposEneg : ∀ x ∈ Eneg, (untwistedRealForm S).toQuadraticMap x ≤ 0 := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have hn0 := hNegE ⟨x, hx⟩ (by simpa using hx0)
      change 0 < -(untwistedRealForm S x x) at hn0
      change untwistedRealForm S x x ≤ 0
      linarith
  have hNonnegEpos : ∀ x ∈ Epos, 0 ≤ (untwistedRealForm S).toQuadraticMap x := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · exact (hPosE ⟨x, hx⟩ (by simpa using hx0)).le
  have hSigPos := QuadraticForm.sigPos_eq_finrank_of_isCompl_of_posDef
    (untwistedRealForm S).toQuadraticMap hCompl hPosE hNonposEneg
  have hSigNeg := QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef
    (untwistedRealForm S).toQuadraticMap hCompl.symm hNegE hNonnegEpos
  rw [bilinSignature_def, hSigPos, hSigNeg,
    finrank_realWeilOperator_eigenspace hℚ hs 1,
    finrank_realWeilOperator_eigenspace hℚ hs (-1)]
  have hFltPos : ({p ∈ hs.hodgeSupport | Complex.I ^ (2 * p - n) = ((1 : ℝ) : ℂ)} : Finset ℤ) =
      {p ∈ hs.hodgeSupport | Even (p - n / 2)} := by
    ext p
    simp [I_zpow_eq_one_iff_of_even hn p]
  have hFltNeg : ({p ∈ hs.hodgeSupport | Complex.I ^ (2 * p - n) = ((-1 : ℝ) : ℂ)} : Finset ℤ) =
      {p ∈ hs.hodgeSupport | Odd (p - n / 2)} := by
    ext p
    simp [I_zpow_eq_neg_one_iff_of_even hn p]
  rw [hFltPos, hFltNeg]

/-- Positive inertia index of `untwistedRealForm S` in even weight `Even n`. -/
theorem sigPos_untwistedRealForm_of_even [FiniteDimensional ℚ Vℚ]
    (hS : IsRatPolarization hℚ hℂ hs S) (hn : Even n) :
    sigPos (untwistedRealForm S).toQuadraticMap =
      ∑ p ∈ hs.hodgeSupport with Even (p - n / 2), hs.hodgeNumber p :=
  congrArg Prod.fst (hS.bilinSignature_untwistedRealForm_of_even hn)

/-- Negative inertia index of `untwistedRealForm S` in even weight `Even n`. -/
theorem sigNeg_untwistedRealForm_of_even [FiniteDimensional ℚ Vℚ]
    (hS : IsRatPolarization hℚ hℂ hs S) (hn : Even n) :
    sigNeg (untwistedRealForm S).toQuadraticMap =
      ∑ p ∈ hs.hodgeSupport with Odd (p - n / 2), hs.hodgeNumber p :=
  congrArg Prod.snd (hS.bilinSignature_untwistedRealForm_of_even hn)

/-- **Kähler-normalized Even-Weight Hodge Index Theorem**: multiplying `untwistedRealForm S` by
`(-1) ^ (n / 2)` (`= (-1) ^ (n * (n - 1) / 2)` for even `n`) yields inertia signature
`(∑_{p : Even p} h^{p, n-p}, ∑_{p : Odd p} h^{p, n-p})`. -/
theorem bilinSignature_kaehlerRealForm_of_even [FiniteDimensional ℚ Vℚ]
    (hS : IsRatPolarization hℚ hℂ hs S) (hn : Even n) :
    bilinSignature (((n / 2).negOnePow : ℝ) • untwistedRealForm S) =
      (∑ p ∈ hs.hodgeSupport with Even p, hs.hodgeNumber p,
       ∑ p ∈ hs.hodgeSupport with Odd p, hs.hodgeNumber p) := by
  classical
  rcases Int.even_or_odd (n / 2) with hm | hm
  · rw [Int.negOnePow_even _ hm, Units.val_one, Int.cast_one, one_smul,
      hS.bilinSignature_untwistedRealForm_of_even hn]
    have hE : ∀ p : ℤ, Even (p - n / 2) ↔ Even p := fun p ↦ by
      obtain ⟨k, hk⟩ := hm
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a + k, by omega⟩, fun ⟨a, ha⟩ ↦ ⟨a - k, by omega⟩⟩
    have hO : ∀ p : ℤ, Odd (p - n / 2) ↔ Odd p := fun p ↦ by
      rw [← Int.not_even_iff_odd, ← Int.not_even_iff_odd, hE p]
    simp only [hE, hO]
  · rw [Int.negOnePow_odd _ hm, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      bilinSignature_smul_of_neg _ (by norm_num), hS.bilinSignature_untwistedRealForm_of_even hn]
    have hOE : ∀ p : ℤ, Odd (p - n / 2) ↔ Even p := fun p ↦ by
      obtain ⟨k, hk⟩ := hm
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a + k + 1, by omega⟩, fun ⟨a, ha⟩ ↦ ⟨a - k - 1, by omega⟩⟩
    have hEO : ∀ p : ℤ, Even (p - n / 2) ↔ Odd p := fun p ↦ by
      rw [← Int.not_odd_iff_even, hOE p, Int.not_even_iff_odd]
    simp only [hOE, hEO]

/-- On `[FiniteDimensional ℚ Vℚ]`, `weilTwistedRealForm hℚ hs S` has signed signature
`finrank ℚ Vℚ` for every weight `n : ℤ`. -/
theorem signedBilinSignature_weilTwistedRealForm [FiniteDimensional ℚ Vℚ]
    (hS : IsRatPolarization hℚ hℂ hs S) :
    signedBilinSignature (weilTwistedRealForm hℚ hs S) = Module.finrank ℚ Vℚ := by
  rw [signedBilinSignature_def, hS.bilinSignature_weilTwistedRealForm]; simp

/-- **Odd-Weight Vanishing of `untwistedRealForm`**: when `Odd n`, `untwistedRealForm S` is
alternating (`x ↦ 0`), so `bilinSignature (untwistedRealForm S) = (0, 0)`. -/
theorem bilinSignature_untwistedRealForm_of_odd
    (hS : IsRatPolarization hℚ hℂ hs S) (hn : Odd n) :
    bilinSignature (untwistedRealForm S) = (0, 0) :=
  bilinSignature_eq_zero_of_diag_eq_zero fun x ↦ by
    have h := untwistedRealForm_symm_weight hS.symm_weight x x
    rw [Int.negOnePow_odd _ hn, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h
    linarith

/-- When `Odd n`, `signedBilinSignature (untwistedRealForm S) = 0`. -/
theorem signedBilinSignature_untwistedRealForm_of_odd
    (hS : IsRatPolarization hℚ hℂ hs S) (hn : Odd n) :
    signedBilinSignature (untwistedRealForm S) = 0 := by
  rw [signedBilinSignature_def, hS.bilinSignature_untwistedRealForm_of_odd hn]; simp

/-- **Signed Kähler-normalized Even-Weight Hodge Index Theorem**: for `Even n`,
`signedBilinSignature (((n / 2).negOnePow : ℝ) • untwistedRealForm S)` equals
`∑_{p ∈ hs.hodgeSupport} (-1)^{n - p} h^{p, n - p}`. -/
theorem signedBilinSignature_kaehlerRealForm_of_even [FiniteDimensional ℚ Vℚ]
    (hS : IsRatPolarization hℚ hℂ hs S) (hn : Even n) :
    signedBilinSignature (((n / 2).negOnePow : ℝ) • untwistedRealForm S) =
      ∑ p ∈ hs.hodgeSupport, ((n - p).negOnePow : ℤ) * (hs.hodgeNumber p : ℤ) := by
  classical
  rw [signedBilinSignature_def, hS.bilinSignature_kaehlerRealForm_of_even hn]
  push_cast
  have hEven : (∑ p ∈ hs.hodgeSupport with Even p, (hs.hodgeNumber p : ℤ)) =
      ∑ p ∈ hs.hodgeSupport with Even p, ((n - p).negOnePow : ℤ) * (hs.hodgeNumber p : ℤ) :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hnp : Even (n - p) := by
        obtain ⟨a, ha⟩ := hn
        obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hp).2
        exact ⟨a - b, by omega⟩
      rw [Int.negOnePow_even _ hnp, Units.val_one, one_mul]
  have hOdd : -(∑ p ∈ hs.hodgeSupport with Odd p, (hs.hodgeNumber p : ℤ)) =
      ∑ p ∈ hs.hodgeSupport with ¬Even p, ((n - p).negOnePow : ℤ) * (hs.hodgeNumber p : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr (by ext p; simp [Int.not_even_iff_odd]) fun p hp ↦ ?_
    have hnp : Odd (n - p) := by
      obtain ⟨a, ha⟩ := hn
      obtain ⟨b, hb⟩ := Int.not_even_iff_odd.mp (Finset.mem_filter.mp hp).2
      exact ⟨a - b - 1, by omega⟩
    rw [Int.negOnePow_odd _ hnp, Units.val_neg, Units.val_one, neg_one_mul]
  rw [sub_eq_add_neg, hEven, hOdd, Finset.sum_filter_add_sum_filter_not]

/-- Signed signature of `untwistedRealForm S` in even weight `Even n`. -/
theorem signedBilinSignature_untwistedRealForm_of_even [FiniteDimensional ℚ Vℚ]
    (hS : IsRatPolarization hℚ hℂ hs S) (hn : Even n) :
    signedBilinSignature (untwistedRealForm S) =
      ((n / 2).negOnePow : ℤ) *
        ∑ p ∈ hs.hodgeSupport, ((n - p).negOnePow : ℤ) * (hs.hodgeNumber p : ℤ) := by
  rw [← hS.signedBilinSignature_kaehlerRealForm_of_even hn, signedBilinSignature_smul_negOnePow,
    ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

end IsRatPolarization

/-- If `S` has odd-weight symmetry `S y x = -S x y`, then `untwistedRealForm S` is alternating. -/
theorem untwistedRealForm_self_eq_zero_of_odd {S : LinearMap.BilinForm ℚ Vℚ} {n : ℤ}
    (hS : ∀ x y, S y x = (n.negOnePow : ℚ) * S x y) (hn : Odd n) (x : RatRealification Vℚ) :
    untwistedRealForm S x x = 0 := by
  have h := untwistedRealForm_symm_weight hS x x
  rw [Int.negOnePow_odd _ hn, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h
  linarith

end PureHodgeIndex

section PureSignatureWitnesses

/-- Concrete even-weight Tate witness `ℚ(-1)` (`n = 2`, `(p, q) = (1, 1)` with odd `q = 1`) showing
that `weilTwistedRealForm` (`signedBilinSignature = +1`) and Kähler-normalized `untwistedRealForm`
(`signedBilinSignature = -1`) differ whenever an odd-`q` Hodge bidegree is nonzero. -/
theorem signedBilinSignature_tate_neg_one_ne :
    signedBilinSignature
        (weilTwistedRealForm (IsBaseChange.linearMap ℤ ℚ) (tate (-1)) (LinearMap.mul ℚ ℚ)) = 1 ∧
      signedBilinSignature
        ((((-2 * (-1 : ℤ)) / 2).negOnePow : ℝ) • untwistedRealForm (LinearMap.mul ℚ ℚ)) = -1 := by
  have hpol := isRatPolarization_tate (-1)
  have hw := hpol.signedBilinSignature_weilTwistedRealForm
  rw [Module.finrank_self] at hw
  refine ⟨hw, ?_⟩
  rw [hpol.signedBilinSignature_kaehlerRealForm_of_even ⟨1, by ring⟩]
  have hnum (p : ℤ) : (tate (-1)).hodgeNumber p = if p = 1 then 1 else 0 := by
    simp [tate_hodgeNumber]
  have hsupp : (tate (-1)).hodgeSupport = {1} := by
    ext p
    rw [HodgeStructureOn.mem_hodgeSupport_iff, tate_piece, neg_neg, Finset.mem_singleton]
    split_ifs with hp <;> simp [hp]
  rw [hsupp, Finset.sum_singleton, hnum 1]; norm_num

/-- Concrete odd-weight genus-one witness (`StandardWeightOne (Fin 1)`, weight `1`, rank `2`) where
`untwistedRealForm` has signature `(0, 0)` while `weilTwistedRealForm` has signed signature `2`. -/
theorem signedBilinSignature_standardWeightOne :
    let hℚ := StandardWeightOne.isBaseChange_latticeToRational (Fin 1)
    let P := StandardWeightOne.polarization (Fin 1)
    bilinSignature (untwistedRealForm (bilinForm hℚ P.Qint)) = (0, 0) ∧
      signedBilinSignature
        (weilTwistedRealForm hℚ (StandardWeightOne.hodgeStructure (Fin 1))
          (bilinForm hℚ P.Qint)) = 2 := by
  intro hℚ P
  have hpol : IsRatPolarization hℚ (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1))
      (StandardWeightOne.hodgeStructure (Fin 1)) (bilinForm hℚ P.Qint) :=
    P.isPolarization.isRatPolarization hℚ
  refine ⟨hpol.bilinSignature_untwistedRealForm_of_odd ⟨0, by ring⟩, ?_⟩
  rw [hpol.signedBilinSignature_weilTwistedRealForm, Module.finrank_pi]; decide

end PureSignatureWitnesses

end TauCeti.Hodge

