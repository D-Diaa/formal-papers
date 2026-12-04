module

public import PaperLib.LinearAlgebra.BilinearForm.Adjoint
public import PaperLib.LinearAlgebra.BilinearForm.AnisotropicCore
public import PaperLib.LinearAlgebra.FiniteBilinearModule.Adjoint
public import PaperLib.LinearAlgebra.FiniteBilinearModule.Hyperbolic
public import PaperLib.LinearAlgebra.FiniteBilinearModule.Witt.Anisotropic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.LinearAlgebra.BilinearForm.Metabolic
import PaperLib.LinearAlgebra.BilinearForm.Reflexive
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.GroupWithZero.Invertible
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.AddCircle
import TauCeti.Algebra.Module.CharacterModule
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.LinearAlgebra.FiniteBilinearModule.Basic
import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.Cyclic
import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.GaussSum
import TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum
import TauCeti.LinearAlgebra.FiniteBilinearModule.Metabolic
import TauCeti.LinearAlgebra.FiniteBilinearModule.OddCyclic.Basic
import TauCeti.LinearAlgebra.FiniteBilinearModule.OddCyclic.GaussSum
import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Complement
import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.GaussSum
import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Quotient
import TauCeti.LinearAlgebra.FiniteBilinearModule.Pi
import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic
import TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Basic
import TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Standard

/-!
# Finite Quadratic Gauss-Sum Bridge and Symmetric Bilinear Form Interoperability

This module bridges the finite bilinear/quadratic module stack (`TauCeti.FiniteBilinearModule`,
`TauCeti.FiniteQuadraticModule`) and the symmetric bilinear form stack (`LinearMap.BilinForm` over
`ZMod m` and finite prime fields `ZMod p`, including perfect-pairing adjoints and Milnor–Husemoller
anisotropic cores).

## Main declarations

* **Pontryagin duality, orthogonal complements, and Lagrangian bounds**:
  `finiteBilinear_nondeg_iff_bijective_pairing`, `finiteBilinear_card_dual_eq`,
  `finiteBilinear_nondeg_iff_card_dualIso`, `finiteBilinear_card_mul_card_orthogonalComplement`,
  `finiteBilinear_orthogonalComplement_involutive`, `isotropicSubgroup_card_sq_le_of_nondeg`,
  `isotropicSubgroup_card_le_sqrt_of_nondeg`, `lagrangian_card_sq_eq_module_card`,
  `finiteBilinear_isLagrangian_iff_isIsotropic_and_card_sq`, and
  `finiteQuadratic_isLagrangian_iff_isIsotropic_and_card_sq`.
* **Normalized Milgram Gauss sum**:
  `milgramGaussSum_finiteQuadraticModule` together with its `_def`, `_eq_sum`, `_eq_rpow`,
  isometry invariance, negation conjugation, orthogonal-product and indexed-product
  multiplicativity, vanishing-phase evaluation on Lagrangians and metabolic modules, unit norm,
  eighth-root-of-unity law, `expCircle` Gauss-sign formula, isotropic orthogonal-quotient
  invariance, and anisotropic-core invariance.
* **Cross-stack `LinearMap.BilinForm` bridge over `ZMod`**:
  `finiteBilinearOfSymmBilinFormZMod` and `finiteQuadraticOfSymmBilinFormZMod`, connecting
  nondegeneracy to `IsPerfPair`, orthogonal complements and Lagrangians,
  `FiniteBilinearModule.adjoint` to `LinearMap.BilinForm.leftAdjoint`, and Milgram Gauss sums of
  metabolic spaces and Milnor–Husemoller anisotropic cores (`AnisotropicCore.lean`).
* **Non-vacuity witnesses**:
  concrete witnesses on `zmodStandard 3`, `hyperbolic (ZMod 3)`,
  `(zmodStandard 2).prod (zmodStandard 2)`, `LinearMap.mul (ZMod 3) (ZMod 3)`, and
  `dyadicCyclic 1 1`.

All results are proved purely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace LinearAlgebra.DiscriminantWittInterop

open Complex ComplexConjugate
open scoped Real

universe u v

/-! ## Pontryagin duality, orthogonal complements, and Lagrangian cardinality bounds -/

section PontryaginAndLagrangians

/-- A finite bilinear module `D` is nondegenerate if and only if its adjoint pairing
`D.pairing : D →+ CharacterModule D` is bijective. -/
theorem finiteBilinear_nondeg_iff_bijective_pairing
    (D : TauCeti.FiniteBilinearModule.{u}) :
    D.IsNondegenerate ↔ Function.Bijective D.pairing :=
  ⟨fun h ↦ h.bijective, fun h ↦ D.isNondegenerate_of_injective h.1⟩

/-- The character module of any finite bilinear module `D` has the same cardinality as `D`. -/
theorem finiteBilinear_card_dual_eq
    (D : TauCeti.FiniteBilinearModule.{u}) :
    Nat.card (CharacterModule D) = Nat.card D :=
  TauCeti.natCard_characterModule D

/-- A finite bilinear module `D` is nondegenerate if and only if there exists an additive
isomorphism `D ≃+ CharacterModule D` realizing `D.pairing` together with
`Nat.card (CharacterModule D) = Nat.card D`. -/
theorem finiteBilinear_nondeg_iff_card_dualIso
    (D : TauCeti.FiniteBilinearModule.{u}) :
    D.IsNondegenerate ↔
      (∃ e : D ≃+ CharacterModule D, ∀ x : D, e x = D.pairing x) ∧
        Nat.card (CharacterModule D) = Nat.card D := by
  refine ⟨fun h ↦ ⟨⟨D.adjointEquiv h, D.adjointEquiv_apply h⟩, finiteBilinear_card_dual_eq D⟩,
    fun ⟨⟨e, he⟩, _⟩ ↦ D.isNondegenerate_of_injective fun x y hxy ↦ ?_⟩
  exact e.injective ((he x).trans (hxy.trans (he y).symm))

/-- In a nondegenerate finite bilinear module `D`, the orders of any subgroup `H` and its
orthogonal complement multiply to `Nat.card D`. -/
theorem finiteBilinear_card_mul_card_orthogonalComplement
    {D : TauCeti.FiniteBilinearModule.{u}} (hD : D.IsNondegenerate) (H : AddSubgroup D) :
    Nat.card H * Nat.card (D.orthogonalComplement H) = Nat.card D :=
  TauCeti.FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement D hD H

/-- Double orthogonal complementation is involutive on subgroups of a nondegenerate finite bilinear
module `D`. -/
theorem finiteBilinear_orthogonalComplement_involutive
    {D : TauCeti.FiniteBilinearModule.{u}} (hD : D.IsNondegenerate) (H : AddSubgroup D) :
    D.orthogonalComplement (D.orthogonalComplement H) = H :=
  TauCeti.FiniteBilinearModule.IsNondegenerate.orthogonalComplement_orthogonalComplement D hD H

/-- Any bilinearly isotropic subgroup `H` of a nondegenerate finite bilinear module `D` satisfies
`Nat.card H ^ 2 ≤ Nat.card D`. -/
theorem isotropicSubgroup_card_sq_le_of_nondeg
    {D : TauCeti.FiniteBilinearModule.{u}} (hD : D.IsNondegenerate)
    {H : AddSubgroup D} (hH : D.IsIsotropic H) :
    Nat.card H ^ 2 ≤ Nat.card D := by
  have hle : H ≤ D.orthogonalComplement H :=
    (D.isIsotropic_iff_le_orthogonalComplement H).mp hH
  have hcard : Nat.card H ≤ Nat.card (D.orthogonalComplement H) :=
    Nat.card_le_card_of_injective (AddSubgroup.inclusion hle) (AddSubgroup.inclusion_injective hle)
  calc
    Nat.card H ^ 2 = Nat.card H * Nat.card H := pow_two _
    _ ≤ Nat.card H * Nat.card (D.orthogonalComplement H) := Nat.mul_le_mul_left _ hcard
    _ = Nat.card D := finiteBilinear_card_mul_card_orthogonalComplement hD H

/-- Any bilinearly isotropic subgroup `H` of a nondegenerate finite bilinear module `D` satisfies
`(Nat.card H : ℝ) ≤ Real.sqrt (Nat.card D)`. -/
theorem isotropicSubgroup_card_le_sqrt_of_nondeg
    {D : TauCeti.FiniteBilinearModule.{u}} (hD : D.IsNondegenerate)
    {H : AddSubgroup D} (hH : D.IsIsotropic H) :
    (Nat.card H : ℝ) ≤ Real.sqrt (Nat.card D) := by
  refine Real.le_sqrt_of_sq_le ?_
  exact_mod_cast isotropicSubgroup_card_sq_le_of_nondeg hD hH

/-- A bilinear Lagrangian subgroup `H` of a nondegenerate finite bilinear module `D` satisfies
`Nat.card H ^ 2 = Nat.card D`. -/
theorem lagrangian_card_sq_eq_module_card
    {D : TauCeti.FiniteBilinearModule.{u}} (hD : D.IsNondegenerate)
    {H : AddSubgroup D} (hH : D.IsLagrangian H) :
    Nat.card H ^ 2 = Nat.card D :=
  TauCeti.FiniteBilinearModule.IsLagrangian.card_sq D hH hD

/-- In a nondegenerate finite bilinear module `D`, a subgroup `H` is bilinearly Lagrangian if and
only if it is bilinearly isotropic and `Nat.card H ^ 2 = Nat.card D`. -/
theorem finiteBilinear_isLagrangian_iff_isIsotropic_and_card_sq
    {D : TauCeti.FiniteBilinearModule.{u}} (hD : D.IsNondegenerate) (H : AddSubgroup D) :
    D.IsLagrangian H ↔ D.IsIsotropic H ∧ Nat.card H ^ 2 = Nat.card D :=
  ⟨fun hH ↦ ⟨hH.isIsotropic, lagrangian_card_sq_eq_module_card hD hH⟩,
    fun ⟨hH, hsq⟩ ↦ TauCeti.FiniteBilinearModule.IsIsotropic.isLagrangian_of_card_sq_eq D hH hD hsq⟩

/-- In a nondegenerate finite quadratic module `D`, a subgroup `H` is quadratically Lagrangian if
and only if it is quadratically isotropic and `Nat.card H ^ 2 = Nat.card D`. -/
theorem finiteQuadratic_isLagrangian_iff_isIsotropic_and_card_sq
    {D : TauCeti.FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate) (H : AddSubgroup D) :
    D.IsLagrangian H ↔ D.IsIsotropic H ∧ Nat.card H ^ 2 = Nat.card D :=
  ⟨fun hH ↦ ⟨hH.isIsotropic, lagrangian_card_sq_eq_module_card hD hH.toFiniteBilinearModule⟩,
    fun ⟨hH, hsq⟩ ↦
      TauCeti.FiniteQuadraticModule.IsIsotropic.isLagrangian_of_card_sq_eq D hH hD hsq⟩

end PontryaginAndLagrangians

/-! ## Normalized Milgram Gauss sum of a finite quadratic module -/

section MilgramGaussSum

/-- The normalized Milgram Gauss sum `|D|⁻¹/² * D.gaussSum` of a finite quadratic module `D`. -/
@[expose, nolint defsWithUnderscore] noncomputable def milgramGaussSum_finiteQuadraticModule
    (D : TauCeti.FiniteQuadraticModule.{u}) : ℂ :=
  ((Real.sqrt (Nat.card D) : ℝ)⁻¹ : ℂ) * D.gaussSum

/-- Definitional expansion of `milgramGaussSum_finiteQuadraticModule`. -/
theorem milgramGaussSum_finiteQuadraticModule_def
    (D : TauCeti.FiniteQuadraticModule.{u}) :
    milgramGaussSum_finiteQuadraticModule D =
      ((Real.sqrt (Nat.card D) : ℝ)⁻¹ : ℂ) * D.gaussSum := rfl

/-- Explicit finite-sum formula for `milgramGaussSum_finiteQuadraticModule`. -/
theorem milgramGaussSum_finiteQuadraticModule_eq_sum
    (D : TauCeti.FiniteQuadraticModule.{u}) [Fintype D] :
    milgramGaussSum_finiteQuadraticModule D =
      ((Real.sqrt (Nat.card D) : ℝ)⁻¹ : ℂ) * ∑ a : D, TauCeti.expCircle (D.quadratic a) := by
  rw [milgramGaussSum_finiteQuadraticModule_def, D.gaussSum_eq_sum]

/-- Real-power expression `((Nat.card D : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * D.gaussSum` for
`milgramGaussSum_finiteQuadraticModule`. -/
theorem milgramGaussSum_finiteQuadraticModule_eq_rpow
    (D : TauCeti.FiniteQuadraticModule.{u}) :
    milgramGaussSum_finiteQuadraticModule D =
      (((Nat.card D : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * D.gaussSum := by
  rw [milgramGaussSum_finiteQuadraticModule_def, Real.rpow_neg (Nat.cast_nonneg _),
    ← Real.sqrt_eq_rpow, Complex.ofReal_inv]

/-- Quadratic isometries preserve `milgramGaussSum_finiteQuadraticModule`. -/
theorem milgramGaussSum_eq_of_isometry
    {D₁ : TauCeti.FiniteQuadraticModule.{u}} {D₂ : TauCeti.FiniteQuadraticModule.{v}}
    (e : TauCeti.FiniteQuadraticModule.Isometry D₁ D₂) :
    milgramGaussSum_finiteQuadraticModule D₁ = milgramGaussSum_finiteQuadraticModule D₂ := by
  rw [milgramGaussSum_finiteQuadraticModule_def, milgramGaussSum_finiteQuadraticModule_def,
    e.gaussSum_eq, Nat.card_congr e.toLinearEquiv.toEquiv]

/-- Negating the quadratic form conjugates `milgramGaussSum_finiteQuadraticModule`. -/
theorem milgramGaussSum_neg_eq_conj
    (D : TauCeti.FiniteQuadraticModule.{u}) :
    milgramGaussSum_finiteQuadraticModule D.neg =
      conj (milgramGaussSum_finiteQuadraticModule D) := by
  rw [milgramGaussSum_finiteQuadraticModule_def, milgramGaussSum_finiteQuadraticModule_def,
    map_mul, map_inv₀, Complex.conj_ofReal, D.gaussSum_neg]
  rfl

/-- `milgramGaussSum_finiteQuadraticModule` is multiplicative under orthogonal direct products. -/
theorem milgramGaussSum_orthSum_mul
    (D₁ D₂ : TauCeti.FiniteQuadraticModule.{u}) :
    milgramGaussSum_finiteQuadraticModule (D₁.prod D₂) =
      milgramGaussSum_finiteQuadraticModule D₁ * milgramGaussSum_finiteQuadraticModule D₂ := by
  rw [milgramGaussSum_finiteQuadraticModule_def, milgramGaussSum_finiteQuadraticModule_def,
    milgramGaussSum_finiteQuadraticModule_def, D₁.gaussSum_prod D₂]
  have hcard : Nat.card (D₁.prod D₂) = Nat.card D₁ * Nat.card D₂ := Nat.card_prod D₁ D₂
  rw [hcard, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, mul_inv]
  ring

/-- `milgramGaussSum_finiteQuadraticModule` is multiplicative over finite indexed orthogonal sums
`TauCeti.FiniteQuadraticModule.pi`. -/
theorem milgramGaussSum_pi_prod {ι : Type v} [Fintype ι]
    (D : ι → TauCeti.FiniteQuadraticModule.{u}) :
    milgramGaussSum_finiteQuadraticModule (TauCeti.FiniteQuadraticModule.pi D) =
      ∏ i : ι, milgramGaussSum_finiteQuadraticModule (D i) := by
  simp_rw [milgramGaussSum_finiteQuadraticModule_def]
  rw [TauCeti.FiniteQuadraticModule.gaussSum_pi, Finset.prod_mul_distrib]
  have hcard : Nat.card (TauCeti.FiniteQuadraticModule.pi D) = ∏ i : ι, Nat.card (D i) :=
    Nat.card_pi
  rw [hcard, Nat.cast_prod, Real.sqrt_prod _ fun i _ ↦ Nat.cast_nonneg _,
    Complex.ofReal_prod, Finset.prod_inv_distrib]

/-- A nondegenerate finite quadratic module admitting a quadratic Lagrangian `H` has Milgram Gauss
sum equal to `1`. -/
theorem milgramGaussSum_eq_one_of_isLagrangian
    {D : TauCeti.FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {H : AddSubgroup D} (hH : D.IsLagrangian H) :
    milgramGaussSum_finiteQuadraticModule D = 1 := by
  rw [milgramGaussSum_finiteQuadraticModule_def,
    TauCeti.FiniteQuadraticModule.gaussSum_eq_natCard_of_isLagrangian hH,
    ← lagrangian_card_sq_eq_module_card hD hH.toFiniteBilinearModule,
    Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _), Complex.ofReal_natCast,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne')]

/-- Every nondegenerate metabolic finite quadratic module has Milgram Gauss sum equal to `1`. -/
theorem milgramGaussSum_metabolic_eq_one
    {D : TauCeti.FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate) (hM : D.IsMetabolic) :
    milgramGaussSum_finiteQuadraticModule D = 1 := by
  obtain ⟨H, hH⟩ := (D.isMetabolic_def).mp hM
  exact milgramGaussSum_eq_one_of_isLagrangian hD hH

/-- The Milgram Gauss sum of any nondegenerate finite quadratic module has complex norm `1`. -/
theorem norm_milgramGaussSum_eq_one_of_nondeg
    {D : TauCeti.FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate) :
    ‖milgramGaussSum_finiteQuadraticModule D‖ = 1 := by
  rw [milgramGaussSum_finiteQuadraticModule_def, norm_mul, norm_inv, Complex.norm_real,
    hD.norm_gaussSum, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Nat.card_pos))]

/-- The eighth power of the Milgram Gauss sum of any nondegenerate finite quadratic module equals
`1`. -/
theorem milgramGaussSum_pow_eight_eq_one_of_nondeg
    {D : TauCeti.FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate) :
    milgramGaussSum_finiteQuadraticModule D ^ 8 = 1 := by
  rw [milgramGaussSum_finiteQuadraticModule_def, mul_pow, hD.gaussSum_pow_eight,
    inv_pow, ← Complex.ofReal_pow, show (8 : ℕ) = 2 * 4 from rfl, pow_mul,
    Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_pow,
    Complex.ofReal_natCast, inv_mul_cancel₀ (pow_ne_zero 4 (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))]

/-- For a nondegenerate finite quadratic module `D`, `milgramGaussSum_finiteQuadraticModule D`
equals `TauCeti.expCircle (ZMod.toRatAddCircle 8 D.gaussSign)`. -/
theorem milgramGaussSum_eq_expCircle_gaussSign
    {D : TauCeti.FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate) :
    milgramGaussSum_finiteQuadraticModule D =
      TauCeti.expCircle (ZMod.toRatAddCircle 8 D.gaussSign) := by
  rw [milgramGaussSum_finiteQuadraticModule_def, hD.gaussSum_eq, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Nat.card_pos))),
    one_mul]

/-- Passing to the orthogonal quotient `H⊥ / H` along a quadratic-isotropic subgroup `H` preserves
the Milgram Gauss sum of a nondegenerate finite quadratic module. -/
theorem milgramGaussSum_orthogonalQuotient_eq_of_isIsotropic
    {D : TauCeti.FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {H : AddSubgroup D} (hH : D.IsIsotropic H) :
    milgramGaussSum_finiteQuadraticModule (D.orthogonalQuotient H hH) =
      milgramGaussSum_finiteQuadraticModule D := by
  have hQ :=
    TauCeti.FiniteQuadraticModule.IsNondegenerate.isNondegenerate_orthogonalQuotient D hD hH
  rw [milgramGaussSum_eq_expCircle_gaussSign hQ, milgramGaussSum_eq_expCircle_gaussSign hD,
    D.gaussSign_orthogonalQuotient hD hH]

/-- The Milgram Gauss sum of the anisotropic core `D.anisotropicCore` equals that of `D`. -/
theorem milgramGaussSum_anisotropicCore_eq
    {D : TauCeti.FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate) :
    milgramGaussSum_finiteQuadraticModule D.anisotropicCore =
      milgramGaussSum_finiteQuadraticModule D :=
  milgramGaussSum_orthogonalQuotient_eq_of_isIsotropic hD D.isIsotropic_maximalIsotropicSubgroup

end MilgramGaussSum

/-! ## Cross-stack bridge to symmetric `LinearMap.BilinForm` over `ZMod` -/

section BilinearFormZModBridge

/-- Finite bilinear module associated to a symmetric `ZMod m`-bilinear form `B` on a finite
`ZMod m`-module `V`, with pairing `(x, y) ↦ ZMod.toRatAddCircle m (B x y)`. -/
abbrev finiteBilinearOfSymmBilinFormZMod
    {m : ℕ} {V : Type u} [AddCommGroup V] [Finite V] [Module (ZMod m) V]
    (B : LinearMap.BilinForm (ZMod m) V) (hSymm : B.IsSymm) :
    TauCeti.FiniteBilinearModule.{u} where
  carrier := V
  pairing := LinearMap.toAddMonoidHom'.comp
    (LinearMap.mk₂' ℤ ℤ
      (fun x y ↦ ZMod.toRatAddCircle m (B x y))
      (fun x₁ x₂ y ↦ by rw [map_add, LinearMap.add_apply, map_add])
      (fun r x y ↦ by
        have hs : r • B x y = B (r • x) y := by
          rw [← Int.cast_smul_eq_zsmul (ZMod m) r x, LinearMap.map_smul, LinearMap.smul_apply,
            Int.cast_smul_eq_zsmul]
        rw [← map_zsmul, hs])
      (fun x y₁ y₂ ↦ by rw [map_add, map_add])
      (fun r x y ↦ by
        have hs : r • B x y = B x (r • y) := by
          rw [← Int.cast_smul_eq_zsmul (ZMod m) r y, LinearMap.map_smul, Int.cast_smul_eq_zsmul]
        rw [← map_zsmul, hs])).toAddMonoidHom
  pairing_comm x y := congrArg (ZMod.toRatAddCircle m) (hSymm.eq x y)

/-- Pointwise evaluation formula for `finiteBilinearOfSymmBilinFormZMod`. -/
@[simp] theorem finiteBilinearOfSymmBilinFormZMod_pairing
    {m : ℕ} {V : Type u} [AddCommGroup V] [Finite V] [Module (ZMod m) V]
    (B : LinearMap.BilinForm (ZMod m) V) (hSymm : B.IsSymm) (x y : V) :
    (finiteBilinearOfSymmBilinFormZMod B hSymm).pairing x y = ZMod.toRatAddCircle m (B x y) := rfl

private theorem finiteBilinearOfSymmBilinFormZMod_zmodForm
    {m : ℕ} [NeZero m] {V : Type u} [AddCommGroup V] [Finite V] [Module (ZMod m) V]
    (B : LinearMap.BilinForm (ZMod m) V) (hSymm : B.IsSymm) :
    (finiteBilinearOfSymmBilinFormZMod B hSymm).zmodForm m = B := by
  ext x y
  apply ZMod.toRatAddCircle_injective m
  rw [TauCeti.FiniteBilinearModule.toRatAddCircle_zmodForm,
    finiteBilinearOfSymmBilinFormZMod_pairing]

/-- `finiteBilinearOfSymmBilinFormZMod B hSymm` is nondegenerate if and only if `B` is
nondegenerate. -/
theorem finiteBilinearOfSymmBilinFormZMod_nondeg_iff_nondegenerate
    {m : ℕ} [NeZero m] {V : Type u} [AddCommGroup V] [Finite V] [Module (ZMod m) V]
    (B : LinearMap.BilinForm (ZMod m) V) (hSymm : B.IsSymm) :
    (finiteBilinearOfSymmBilinFormZMod B hSymm).IsNondegenerate ↔ B.Nondegenerate := by
  have hform := finiteBilinearOfSymmBilinFormZMod_zmodForm B hSymm
  rw [← TauCeti.FiniteBilinearModule.nondegenerate_zmodForm_iff _ m, hform]

/-- Over a prime field `ZMod p`, nondegeneracy of `finiteBilinearOfSymmBilinFormZMod B hSymm` is
equivalent to `B.IsPerfPair` (and hence to `B.Nondegenerate`). -/
theorem finiteBilinearOfSymmBilinFormZMod_nondeg_iff_isPerfPair
    {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Finite V] [Module (ZMod p) V]
    (B : LinearMap.BilinForm (ZMod p) V) (hSymm : B.IsSymm) :
    (finiteBilinearOfSymmBilinFormZMod B hSymm).IsNondegenerate ↔ B.IsPerfPair :=
  (finiteBilinearOfSymmBilinFormZMod_nondeg_iff_nondegenerate B hSymm).trans
    LinearMap.BilinForm.isPerfPair_iff_nondegenerate.symm

/-- Orthogonal complements in `finiteBilinearOfSymmBilinFormZMod B hSymm` match `B.orthogonal` on
submodules. -/
theorem finiteBilinearOfSymmBilinFormZMod_orthogonalComplement
    {m : ℕ} [NeZero m] {V : Type u} [AddCommGroup V] [Finite V] [Module (ZMod m) V]
    (B : LinearMap.BilinForm (ZMod m) V) (hSymm : B.IsSymm) (W : Submodule (ZMod m) V) :
    (finiteBilinearOfSymmBilinFormZMod B hSymm).orthogonalComplement W.toAddSubgroup =
      (B.orthogonal W).toAddSubgroup := by
  ext x
  rw [TauCeti.FiniteBilinearModule.mem_orthogonalComplement_iff, Submodule.mem_toAddSubgroup,
    LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun hx y hy ↦ ?_, fun hx y hy ↦ ?_⟩
  · have hxy := hx y hy
    rw [finiteBilinearOfSymmBilinFormZMod_pairing, ZMod.toRatAddCircle_eq_zero,
      hSymm.eq x y] at hxy
    exact hxy
  · rw [finiteBilinearOfSymmBilinFormZMod_pairing, ZMod.toRatAddCircle_eq_zero, hSymm.eq x y]
    exact hx y hy

/-- A `ZMod m`-submodule `W` is Lagrangian for `B` if and only if `W.toAddSubgroup` is bilinearly
Lagrangian for `finiteBilinearOfSymmBilinFormZMod B hSymm`. -/
theorem finiteBilinearOfSymmBilinFormZMod_isLagrangian_iff
    {m : ℕ} [NeZero m] {V : Type u} [AddCommGroup V] [Finite V] [Module (ZMod m) V]
    (B : LinearMap.BilinForm (ZMod m) V) (hSymm : B.IsSymm) (W : Submodule (ZMod m) V) :
    (finiteBilinearOfSymmBilinFormZMod B hSymm).IsLagrangian W.toAddSubgroup ↔
      PaperLib.LinearMap.BilinForm.IsLagrangian B W := by
  rw [(finiteBilinearOfSymmBilinFormZMod B hSymm).isLagrangian_def,
    finiteBilinearOfSymmBilinFormZMod_orthogonalComplement,
    PaperLib.LinearMap.BilinForm.isLagrangian_iff_orthogonal_eq, eq_comm]
  refine ⟨fun h ↦ Submodule.toAddSubgroup_injective h, fun h ↦ congrArg Submodule.toAddSubgroup h⟩

/-- Over a prime field `ZMod p`, the `TauCeti.FiniteBilinearModule.adjoint` of a `ZMod p`-linear
endomorphism `f` agrees with `LinearMap.BilinForm.leftAdjoint f`. -/
theorem finiteBilinear_adjoint_ofSymmBilinFormZMod
    {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Finite V] [Module (ZMod p) V]
    (B : LinearMap.BilinForm (ZMod p) V) (hSymm : B.IsSymm)
    (hD : (finiteBilinearOfSymmBilinFormZMod B hSymm).IsNondegenerate) [B.IsPerfPair]
    (f : Module.End (ZMod p) V) :
    TauCeti.FiniteBilinearModule.adjoint hD hD f.toAddMonoidHom =
      (B.leftAdjoint f).toAddMonoidHom := by
  symm
  refine (TauCeti.FiniteBilinearModule.eq_adjoint_iff hD hD f.toAddMonoidHom _).mpr fun x y ↦ ?_
  change (finiteBilinearOfSymmBilinFormZMod B hSymm).pairing (B.leftAdjoint f y) x =
    (finiteBilinearOfSymmBilinFormZMod B hSymm).pairing y (f x)
  rw [finiteBilinearOfSymmBilinFormZMod_pairing, finiteBilinearOfSymmBilinFormZMod_pairing,
    LinearMap.BilinForm.apply_leftAdjoint_left]

/-- Over an odd prime field `ZMod p`, a symmetric `ZMod p`-bilinear form `B` on a finite space `V`
refines to a `TauCeti.FiniteQuadraticModule` via `q(x) = ZMod.toRatAddCircle p (2⁻¹ * B x x)`. -/
noncomputable abbrev finiteQuadraticOfSymmBilinFormZMod
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {V : Type u} [AddCommGroup V] [Finite V]
    [Module (ZMod p) V] (B : LinearMap.BilinForm (ZMod p) V) (hSymm : B.IsSymm) :
    TauCeti.FiniteQuadraticModule.{u} where
  toFiniteBilinearModule := finiteBilinearOfSymmBilinFormZMod B hSymm
  quadratic := LinearMap.BilinMap.toQuadraticMap
    (LinearMap.mk₂' ℤ ℤ
      (fun x y ↦ ZMod.toRatAddCircle p ((2 : ZMod p)⁻¹ * B x y))
      (fun x₁ x₂ y ↦ by rw [map_add, LinearMap.add_apply, mul_add, map_add])
      (fun r x y ↦ by
        have hs : r • ((2 : ZMod p)⁻¹ * B x y) = (2 : ZMod p)⁻¹ * B (r • x) y := by
          rw [zsmul_eq_mul, ← Int.cast_smul_eq_zsmul (ZMod p) r, LinearMap.map_smul,
            LinearMap.smul_apply, smul_eq_mul]
          ring
        rw [← map_zsmul, hs])
      (fun x y₁ y₂ ↦ by rw [map_add, mul_add, map_add])
      (fun r x y ↦ by
        have hs : r • ((2 : ZMod p)⁻¹ * B x y) = (2 : ZMod p)⁻¹ * B x (r • y) := by
          rw [zsmul_eq_mul, ← Int.cast_smul_eq_zsmul (ZMod p) r, LinearMap.map_smul, smul_eq_mul]
          ring
        rw [← map_zsmul, hs]))
  polar_eq_pairing' := fun x y ↦ by
    rw [LinearMap.BilinMap.polar_toQuadraticMap]
    change ZMod.toRatAddCircle p ((2 : ZMod p)⁻¹ * B x y) +
        ZMod.toRatAddCircle p ((2 : ZMod p)⁻¹ * B y x) =
      ZMod.toRatAddCircle p (B x y)
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hp_eq : p = 2 := le_antisymm hle hp2
      subst hp_eq
      exact absurd hp (by decide)
    rw [← map_add, hSymm.eq y x, ← mul_add, ← two_mul, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- The polar bilinear module of `finiteQuadraticOfSymmBilinFormZMod hp B hSymm` is
`finiteBilinearOfSymmBilinFormZMod B hSymm`. -/
@[simp] theorem finiteQuadraticOfSymmBilinFormZMod_toFiniteBilinearModule
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {V : Type u} [AddCommGroup V] [Finite V]
    [Module (ZMod p) V] (B : LinearMap.BilinForm (ZMod p) V) (hSymm : B.IsSymm) :
    (finiteQuadraticOfSymmBilinFormZMod hp B hSymm).toFiniteBilinearModule =
      finiteBilinearOfSymmBilinFormZMod B hSymm := rfl

/-- Evaluation of the quadratic map on `finiteQuadraticOfSymmBilinFormZMod hp B hSymm`. -/
@[simp] theorem finiteQuadraticOfSymmBilinFormZMod_quadratic
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {V : Type u} [AddCommGroup V] [Finite V]
    [Module (ZMod p) V] (B : LinearMap.BilinForm (ZMod p) V) (hSymm : B.IsSymm) (x : V) :
    (finiteQuadraticOfSymmBilinFormZMod hp B hSymm).quadratic x =
      ZMod.toRatAddCircle p ((2 : ZMod p)⁻¹ * B x x) := rfl

/-- Variant of `finiteQuadraticOfSymmBilinFormZMod_quadratic` stated with `⅟(2 : ZMod p)`. -/
theorem finiteQuadraticOfSymmBilinFormZMod_quadratic_invOf
    {p : ℕ} [Fact p.Prime] (hp : Odd p) [Invertible (2 : ZMod p)] {V : Type u}
    [AddCommGroup V] [Finite V] [Module (ZMod p) V]
    (B : LinearMap.BilinForm (ZMod p) V) (hSymm : B.IsSymm) (x : V) :
    (finiteQuadraticOfSymmBilinFormZMod hp B hSymm).quadratic x =
      ZMod.toRatAddCircle p (⅟(2 : ZMod p) * B x x) := by
  rw [finiteQuadraticOfSymmBilinFormZMod_quadratic, invOf_eq_inv]

/-- `finiteQuadraticOfSymmBilinFormZMod hp B hSymm` is nondegenerate iff `B.IsPerfPair`. -/
theorem finiteQuadraticOfSymmBilinFormZMod_nondeg_iff_isPerfPair
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {V : Type u} [AddCommGroup V] [Finite V]
    [Module (ZMod p) V] (B : LinearMap.BilinForm (ZMod p) V) (hSymm : B.IsSymm) :
    (finiteQuadraticOfSymmBilinFormZMod hp B hSymm).IsNondegenerate ↔ B.IsPerfPair :=
  finiteBilinearOfSymmBilinFormZMod_nondeg_iff_isPerfPair B hSymm

/-- Isometric equivalences between symmetric bilinear forms over `ZMod p` induce equality of
Milgram Gauss sums. -/
theorem milgramGaussSum_ofSymmBilinFormZMod_eq_of_isometryEquiv
    {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {V₁ : Type u} [AddCommGroup V₁] [Finite V₁] [Module (ZMod p) V₁]
    {V₂ : Type v} [AddCommGroup V₂] [Finite V₂] [Module (ZMod p) V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hSymm₁ : B₁.IsSymm) (hSymm₂ : B₂.IsSymm) (e : B₁.IsometryEquiv B₂) :
    milgramGaussSum_finiteQuadraticModule (finiteQuadraticOfSymmBilinFormZMod hp B₁ hSymm₁) =
      milgramGaussSum_finiteQuadraticModule (finiteQuadraticOfSymmBilinFormZMod hp B₂ hSymm₂) := by
  refine milgramGaussSum_eq_of_isometry
    { toLinearEquiv := e.toLinearEquiv.toAddEquiv.toIntLinearEquiv
      map_app' := fun x ↦ ?_ }
  change (finiteQuadraticOfSymmBilinFormZMod hp B₂ hSymm₂).quadratic (e x) =
    (finiteQuadraticOfSymmBilinFormZMod hp B₁ hSymm₁).quadratic x
  rw [finiteQuadraticOfSymmBilinFormZMod_quadratic, finiteQuadraticOfSymmBilinFormZMod_quadratic,
    e.map_app x x]

/-- Multiplicativity of the Milgram Gauss sum under orthogonal direct sums `B₁.prod B₂` over
`ZMod p`. -/
theorem milgramGaussSum_ofSymmBilinFormZMod_prod
    {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {V₁ : Type u} [AddCommGroup V₁] [Finite V₁] [Module (ZMod p) V₁]
    {V₂ : Type u} [AddCommGroup V₂] [Finite V₂] [Module (ZMod p) V₂]
    (B₁ : LinearMap.BilinForm (ZMod p) V₁) (B₂ : LinearMap.BilinForm (ZMod p) V₂)
    (hSymm₁ : B₁.IsSymm) (hSymm₂ : B₂.IsSymm) :
    milgramGaussSum_finiteQuadraticModule
        (finiteQuadraticOfSymmBilinFormZMod hp (B₁.prod B₂)
          (LinearMap.BilinForm.isSymm_prod_iff.mpr ⟨hSymm₁, hSymm₂⟩)) =
      milgramGaussSum_finiteQuadraticModule (finiteQuadraticOfSymmBilinFormZMod hp B₁ hSymm₁) *
        milgramGaussSum_finiteQuadraticModule
          (finiteQuadraticOfSymmBilinFormZMod hp B₂ hSymm₂) := by
  have hiso : TauCeti.FiniteQuadraticModule.Isometry
      (finiteQuadraticOfSymmBilinFormZMod hp (B₁.prod B₂)
        (LinearMap.BilinForm.isSymm_prod_iff.mpr ⟨hSymm₁, hSymm₂⟩))
      ((finiteQuadraticOfSymmBilinFormZMod hp B₁ hSymm₁).prod
        (finiteQuadraticOfSymmBilinFormZMod hp B₂ hSymm₂)) :=
    { toLinearEquiv := LinearEquiv.refl ℤ (V₁ × V₂)
      map_app' := fun ⟨x₁, x₂⟩ ↦ by
        change ((finiteQuadraticOfSymmBilinFormZMod hp B₁ hSymm₁).prod
            (finiteQuadraticOfSymmBilinFormZMod hp B₂ hSymm₂)).quadratic (x₁, x₂) =
          (finiteQuadraticOfSymmBilinFormZMod hp (B₁.prod B₂) _).quadratic (x₁, x₂)
        rw [TauCeti.FiniteQuadraticModule.prod_quadratic,
          finiteQuadraticOfSymmBilinFormZMod_quadratic,
          finiteQuadraticOfSymmBilinFormZMod_quadratic,
          finiteQuadraticOfSymmBilinFormZMod_quadratic,
          LinearMap.BilinForm.prod_apply, mul_add, map_add] }
  rw [milgramGaussSum_eq_of_isometry hiso, milgramGaussSum_orthSum_mul]

/-- Over an odd prime field `ZMod p`, any metabolic symmetric bilinear form `B` (`B.IsMetabolic`)
induces a finite quadratic module with Milgram Gauss sum equal to `1`. -/
theorem milgramGaussSum_ofSymmBilinFormZMod_metabolic_eq_one
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {V : Type u} [AddCommGroup V] [Finite V]
    [Module (ZMod p) V] {B : LinearMap.BilinForm (ZMod p) V} (hMet : B.IsMetabolic) :
    milgramGaussSum_finiteQuadraticModule
        (finiteQuadraticOfSymmBilinFormZMod hp B hMet.isSymm) = 1 := by
  obtain ⟨L, hL⟩ := hMet.hasLagrangian
  have hD : (finiteQuadraticOfSymmBilinFormZMod hp B hMet.isSymm).IsNondegenerate :=
    (finiteBilinearOfSymmBilinFormZMod_nondeg_iff_nondegenerate B hMet.isSymm).mpr
      hMet.nondegenerate
  have hLagBil :
      (finiteQuadraticOfSymmBilinFormZMod hp B hMet.isSymm).toFiniteBilinearModule.IsLagrangian
        L.toAddSubgroup :=
    (finiteBilinearOfSymmBilinFormZMod_isLagrangian_iff B hMet.isSymm L).mpr hL
  have hIsoQuad :
      (finiteQuadraticOfSymmBilinFormZMod hp B hMet.isSymm).IsIsotropic L.toAddSubgroup := by
    rw [TauCeti.FiniteQuadraticModule.isIsotropic_def]
    intro x hx
    rw [finiteQuadraticOfSymmBilinFormZMod_quadratic, hL.apply_eq_zero hx hx, mul_zero, map_zero]
  have hLagQuad :
      (finiteQuadraticOfSymmBilinFormZMod hp B hMet.isSymm).IsLagrangian L.toAddSubgroup :=
    ((finiteQuadraticOfSymmBilinFormZMod hp B hMet.isSymm).isLagrangian_def
      L.toAddSubgroup).mpr ⟨hIsoQuad, hLagBil⟩
  exact milgramGaussSum_eq_one_of_isLagrangian hD hLagQuad

/-- **Milgram Gauss sum of the Milnor–Husemoller anisotropic core**: over an odd prime field
`ZMod p`, splitting off `hSymm.metabolicPartForm hnd` leaves the Milgram Gauss sum of
`finiteQuadraticOfSymmBilinFormZMod hp B hSymm` equal to that of
`hSymm.anisotropicCoreForm hnd`. -/
theorem milgramGaussSum_ofSymmBilinFormZMod_anisotropicCore_eq
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {V : Type u} [AddCommGroup V] [Finite V]
    [Module (ZMod p) V] {B : LinearMap.BilinForm (ZMod p) V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    milgramGaussSum_finiteQuadraticModule
        (finiteQuadraticOfSymmBilinFormZMod hp (hSymm.anisotropicCoreForm hnd)
          (hSymm.isSymm_anisotropicCoreForm hnd)) =
      milgramGaussSum_finiteQuadraticModule
        (finiteQuadraticOfSymmBilinFormZMod hp B hSymm) := by
  have hSymmCore : (hSymm.anisotropicCoreForm hnd).IsSymm := hSymm.isSymm_anisotropicCoreForm hnd
  have hMetPart : (hSymm.metabolicPartForm hnd).IsMetabolic :=
    hSymm.isMetabolic_metabolicPartForm hnd
  have hSymmProd :
      ((hSymm.anisotropicCoreForm hnd).prod (hSymm.metabolicPartForm hnd)).IsSymm :=
    LinearMap.BilinForm.isSymm_prod_iff.mpr ⟨hSymmCore, hMetPart.isSymm⟩
  have heqDec :
      milgramGaussSum_finiteQuadraticModule (finiteQuadraticOfSymmBilinFormZMod hp B hSymm) =
        milgramGaussSum_finiteQuadraticModule
          (finiteQuadraticOfSymmBilinFormZMod hp
            ((hSymm.anisotropicCoreForm hnd).prod (hSymm.metabolicPartForm hnd)) hSymmProd) :=
    milgramGaussSum_ofSymmBilinFormZMod_eq_of_isometryEquiv hp hSymm hSymmProd
      (hSymm.anisotropicCoreDecomposition hnd)
  rw [heqDec, milgramGaussSum_ofSymmBilinFormZMod_prod hp
    (hSymm.anisotropicCoreForm hnd) (hSymm.metabolicPartForm hnd) hSymmCore hMetPart.isSymm,
    milgramGaussSum_ofSymmBilinFormZMod_metabolic_eq_one hp hMetPart, mul_one]

end BilinearFormZModBridge

/-! ## Concrete non-vacuity and separating witnesses -/

section Witnesses

/-- Non-vacuity witness on `zmodStandard 3`: nontrivial and nondegenerate, admitting an additive
isomorphism `ZMod 3 ≃+ CharacterModule (ZMod 3)`, having cardinality `3`, and admitting no
bilinear Lagrangian (so `⊥` is its sole bilinearly isotropic subgroup). -/
theorem witness_zmodStandard_three_nondeg_no_lagrangian :
    Nontrivial (TauCeti.FiniteBilinearModule.zmodStandard 3) ∧
      (TauCeti.FiniteBilinearModule.zmodStandard 3).IsNondegenerate ∧
      Nat.card (TauCeti.FiniteBilinearModule.zmodStandard 3) = 3 ∧
      (∃ e : TauCeti.FiniteBilinearModule.zmodStandard 3 ≃+
          CharacterModule (TauCeti.FiniteBilinearModule.zmodStandard 3),
        ∀ x, e x = (TauCeti.FiniteBilinearModule.zmodStandard 3).pairing x) ∧
      (¬ ∃ H : AddSubgroup (TauCeti.FiniteBilinearModule.zmodStandard 3),
        (TauCeti.FiniteBilinearModule.zmodStandard 3).IsLagrangian H) ∧
      (∀ H : AddSubgroup (TauCeti.FiniteBilinearModule.zmodStandard 3),
        (TauCeti.FiniteBilinearModule.zmodStandard 3).IsIsotropic H → H = ⊥) := by
  have hnd : (TauCeti.FiniteBilinearModule.zmodStandard 3).IsNondegenerate :=
    TauCeti.FiniteBilinearModule.isNondegenerate_zmodStandard 3
  have hcard : Nat.card (TauCeti.FiniteBilinearModule.zmodStandard 3) = 3 := Nat.card_zmod 3
  refine ⟨inferInstanceAs (Nontrivial (ZMod 3)), hnd, hcard,
    ((finiteBilinear_nondeg_iff_card_dualIso _).mp hnd).1, ?_, ?_⟩
  · rintro ⟨H, hH⟩
    have hsq := lagrangian_card_sq_eq_module_card hnd hH
    rw [hcard] at hsq
    have hle : Nat.card H ≤ 1 := by nlinarith
    have hsq1 : Nat.card H ^ 2 ≤ 1 := by nlinarith
    omega
  · intro H hH
    have hsq := isotropicSubgroup_card_sq_le_of_nondeg hnd hH
    rw [hcard] at hsq
    have hpos : 0 < Nat.card H := Nat.card_pos
    have h1 : Nat.card H = 1 := by nlinarith
    have _ : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h1).1
    exact (AddSubgroup.eq_bot_iff_forall H).mpr fun x hx ↦
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 0)

/-- Non-vacuity witness on `hyperbolic (ZMod 3)`: nontrivial, nondegenerate, admitting the
nontrivial quadratic Lagrangian `⊤ × ⊥` of order `3` (squaring to `9`), with Milgram Gauss sum
`1`. -/
theorem witness_hyperbolic_zmod_three_lagrangian_milgramGaussSum :
    Nontrivial (TauCeti.FiniteQuadraticModule.hyperbolic (ZMod 3)) ∧
      (TauCeti.FiniteQuadraticModule.hyperbolic (ZMod 3)).IsNondegenerate ∧
      Nontrivial ((⊤ : AddSubgroup (ZMod 3)).prod
        (⊥ : AddSubgroup (CharacterModule (ZMod 3)))) ∧
      (TauCeti.FiniteQuadraticModule.hyperbolic (ZMod 3)).IsLagrangian
        ((⊤ : AddSubgroup (ZMod 3)).prod (⊥ : AddSubgroup (CharacterModule (ZMod 3)))) ∧
      Nat.card ((⊤ : AddSubgroup (ZMod 3)).prod
        (⊥ : AddSubgroup (CharacterModule (ZMod 3)))) ^ 2 =
        Nat.card (TauCeti.FiniteQuadraticModule.hyperbolic (ZMod 3)) ∧
      milgramGaussSum_finiteQuadraticModule
        (TauCeti.FiniteQuadraticModule.hyperbolic (ZMod 3)) = 1 := by
  have hnd : (TauCeti.FiniteQuadraticModule.hyperbolic (ZMod 3)).IsNondegenerate :=
    TauCeti.FiniteQuadraticModule.isNondegenerate_hyperbolic (ZMod 3)
  have hLag : (TauCeti.FiniteQuadraticModule.hyperbolic (ZMod 3)).IsLagrangian
      ((⊤ : AddSubgroup (ZMod 3)).prod (⊥ : AddSubgroup (CharacterModule (ZMod 3)))) :=
    TauCeti.FiniteQuadraticModule.isLagrangian_hyperbolic_top_prod_bot (ZMod 3)
  have hne : (((1 : ZMod 3), (0 : CharacterModule (ZMod 3))) :
      ZMod 3 × CharacterModule (ZMod 3)) ≠ (0, 0) := by
    intro h
    exact one_ne_zero (congrArg Prod.fst h)
  have hNontrivL : Nontrivial ((⊤ : AddSubgroup (ZMod 3)).prod
      (⊥ : AddSubgroup (CharacterModule (ZMod 3)))) :=
    ⟨⟨⟨((1 : ZMod 3), (0 : CharacterModule (ZMod 3))), ⟨trivial, rfl⟩⟩,
      ⟨(0, 0), ⟨trivial, rfl⟩⟩, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
  have hNontrivH : Nontrivial (TauCeti.FiniteQuadraticModule.hyperbolic (ZMod 3)) :=
    ⟨⟨((1 : ZMod 3), (0 : CharacterModule (ZMod 3))),
      ((0 : ZMod 3), (0 : CharacterModule (ZMod 3))), fun h ↦ one_ne_zero (congrArg Prod.fst h)⟩⟩
  refine ⟨hNontrivH, hnd, hNontrivL, hLag,
    lagrangian_card_sq_eq_module_card hnd hLag.toFiniteBilinearModule,
    milgramGaussSum_eq_one_of_isLagrangian hnd hLag⟩

/-- Separating witness on `(zmodStandard 2).prod (zmodStandard 2)`: the diagonal cyclic subgroup
generated by `(1, 1)` is a bilinear Lagrangian whose square order equals `4`, yet it is not
quadratically isotropic (hence not a quadratic Lagrangian), and its Milgram Gauss sum is
`Complex.I ≠ 1`. -/
theorem witness_zmodStandard_two_prod_bilinear_lagrangian_milgramGaussSum :
    let D := (TauCeti.FiniteQuadraticModule.zmodStandard 2 even_two).prod
      (TauCeti.FiniteQuadraticModule.zmodStandard 2 even_two)
    let H : AddSubgroup D := AddSubgroup.zmultiples ((1, 1) : ZMod 2 × ZMod 2)
    Nontrivial D ∧
      D.IsNondegenerate ∧
      D.toFiniteBilinearModule.IsLagrangian H ∧
      Nat.card H ^ 2 = Nat.card D ∧
      ¬ D.IsIsotropic H ∧
      ¬ D.IsLagrangian H ∧
      milgramGaussSum_finiteQuadraticModule D = Complex.I ∧
      milgramGaussSum_finiteQuadraticModule D ≠ 1 := by
  intro D H
  have hnd2 : (TauCeti.FiniteQuadraticModule.zmodStandard 2 even_two).IsNondegenerate :=
    TauCeti.FiniteQuadraticModule.isNondegenerate_zmodStandard 2 even_two
  have hnd : D.IsNondegenerate :=
    (TauCeti.FiniteQuadraticModule.isNondegenerate_prod _ _).mpr ⟨hnd2, hnd2⟩
  have hsep :=
    TauCeti.FiniteQuadraticModule.isLagrangian_zmultiples_and_not_isMetabolic_zmodStandard_two_prod
  have hLagBil : D.toFiniteBilinearModule.IsLagrangian H := hsep.1
  have hNotMet : ¬ D.IsMetabolic := hsep.2
  have hNotLag : ¬ D.IsLagrangian H := fun h ↦ hNotMet ((D.isMetabolic_def).mpr ⟨H, h⟩)
  have hNotIso : ¬ D.IsIsotropic H := fun h ↦
    hNotLag ((D.isLagrangian_def H).mpr ⟨h, hLagBil⟩)
  have hmil : milgramGaussSum_finiteQuadraticModule D = Complex.I := by
    rw [milgramGaussSum_finiteQuadraticModule_def,
      TauCeti.FiniteQuadraticModule.gaussSum_prod,
      TauCeti.FiniteQuadraticModule.gaussSum_zmodStandard_two]
    have hcard : (Nat.card D : ℝ) = 2 ^ 2 := by
      rw [show Nat.card D = 4 by simp [D]]
      norm_num
    rw [hcard, Real.sqrt_sq zero_le_two]
    push_cast
    ring_nf
    simp [Complex.I_sq]
  refine ⟨inferInstanceAs (Nontrivial (ZMod 2 × ZMod 2)), hnd, hLagBil,
    lagrangian_card_sq_eq_module_card hnd hLagBil, hNotIso, hNotLag, hmil, ?_⟩
  rw [hmil]
  intro h
  have him := congrArg Complex.im h
  simp at him

/-- Concrete `LinearMap.BilinForm (ZMod 3)` bridge witness: `LinearMap.mul (ZMod 3) (ZMod 3)` yields
a nondegenerate finite quadratic module isometric to `oddCyclic 3 (by decide) 1`, with Milgram
Gauss sum `-Complex.I`, matching `adjoint` with `leftAdjoint` on `LinearMap.id`. -/
theorem witness_ofSymmBilinFormZMod_mul_three :
    let B : LinearMap.BilinForm (ZMod 3) (ZMod 3) := LinearMap.mul (ZMod 3) (ZMod 3)
    let hSymm : B.IsSymm := ⟨mul_comm⟩
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let Q := finiteQuadraticOfSymmBilinFormZMod (by decide : Odd 3) B hSymm
    Nontrivial Q ∧
      Q.IsNondegenerate ∧
      B.IsPerfPair ∧
      Nonempty (TauCeti.FiniteQuadraticModule.Isometry Q
        (TauCeti.FiniteQuadraticModule.oddCyclic 3 (by decide) 1)) ∧
      milgramGaussSum_finiteQuadraticModule Q = -Complex.I ∧
      milgramGaussSum_finiteQuadraticModule Q ^ 8 = 1 ∧
      ∀ [B.IsPerfPair] (hD : (finiteBilinearOfSymmBilinFormZMod B hSymm).IsNondegenerate),
        TauCeti.FiniteBilinearModule.adjoint hD hD
            (LinearMap.id : Module.End (ZMod 3) (ZMod 3)).toAddMonoidHom =
          (B.leftAdjoint LinearMap.id).toAddMonoidHom := by
  intro B hSymm _ Q
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hndB : B.Nondegenerate :=
    ⟨fun x hx ↦ by simpa [B] using hx 1, fun x hx ↦ by simpa [B] using hx 1⟩
  have hPerf : B.IsPerfPair := LinearMap.BilinForm.Nondegenerate.isPerfPair hndB
  have hndQ : Q.IsNondegenerate :=
    (finiteQuadraticOfSymmBilinFormZMod_nondeg_iff_isPerfPair (by decide) B hSymm).mpr hPerf
  have hiso : TauCeti.FiniteQuadraticModule.Isometry Q
      (TauCeti.FiniteQuadraticModule.oddCyclic 3 (by decide) 1) :=
    { toLinearEquiv := LinearEquiv.refl ℤ (ZMod 3)
      map_app' := fun x ↦ by
        change (TauCeti.FiniteQuadraticModule.oddCyclic 3 (by decide) 1).quadratic x =
          Q.quadratic x
        rw [TauCeti.FiniteQuadraticModule.oddCyclic_quadratic,
          finiteQuadraticOfSymmBilinFormZMod_quadratic]
        have hx : (x * x : ZMod 3) = x ^ 2 := (pow_two x).symm
        have h2 :
            (((1 : ℤ) : ZMod 3) * (((3 + 1) / 2 : ℕ) : ZMod 3) : ZMod 3) = (2 : ZMod 3)⁻¹ :=
          eq_inv_of_mul_eq_one_left rfl
        change ZMod.toRatAddCircle 3
            (((1 : ℤ) : ZMod 3) * (((3 + 1) / 2 : ℕ) : ZMod 3) * x ^ 2) =
          ZMod.toRatAddCircle 3 ((2 : ZMod 3)⁻¹ * B x x)
        rw [h2, show B x x = x * x from rfl, ← hx] }
  have hodd :
      (TauCeti.FiniteQuadraticModule.oddCyclic 3 (by decide) 1).gaussSign =
        (TauCeti.FiniteQuadraticModule.oddCyclic (3 ^ 1) (by decide) 1).gaussSign := rfl
  have hsign : Q.gaussSign = 6 := by
    rw [hiso.gaussSign_eq, hodd,
      TauCeti.FiniteQuadraticModule.gaussSign_oddCyclic (p := 3) (by decide) 1
        (θ := 1) isCoprime_one_right]
    simp [legendreSym.at_one]
    rfl
  have hmil : milgramGaussSum_finiteQuadraticModule Q = -Complex.I := by
    rw [milgramGaussSum_eq_expCircle_gaussSign hndQ, hsign]
    have hrat : ZMod.toRatAddCircle 8 (6 : ZMod 8) = ((3 / 4 : ℚ) : AddCircle (1 : ℚ)) := by
      rw [show (6 : ZMod 8) = ((6 : ℕ) : ZMod 8) from rfl, ZMod.toRatAddCircle_natCast]
      congr 1
      norm_num
    rw [hrat, TauCeti.expCircle_coe]
    have hexp : 2 * (π : ℂ) * Complex.I * ((3 / 4 : ℚ) : ℂ) =
        -(π / 2 * Complex.I) + 2 * (π : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, inv_I]
  exact ⟨inferInstanceAs (Nontrivial (ZMod 3)), hndQ, hPerf, ⟨hiso⟩, hmil,
    milgramGaussSum_pow_eight_eq_one_of_nondeg hndQ, fun hD ↦
    finiteBilinear_adjoint_ofSymmBilinFormZMod B hSymm hD LinearMap.id⟩

/-- Non-vacuity witness on `dyadicCyclic 1 1`: nontrivial, nondegenerate, anisotropic, with
Milgram Gauss sum `(1 + Complex.I) / Real.sqrt 2` and norm `1`. -/
theorem witness_dyadicCyclic_one_anisotropic_milgramGaussSum :
    Nontrivial (TauCeti.FiniteQuadraticModule.dyadicCyclic 1 1) ∧
      (TauCeti.FiniteQuadraticModule.dyadicCyclic 1 1).IsNondegenerate ∧
      (TauCeti.FiniteQuadraticModule.dyadicCyclic 1 1).IsAnisotropic ∧
      milgramGaussSum_finiteQuadraticModule (TauCeti.FiniteQuadraticModule.dyadicCyclic 1 1) =
        (1 + Complex.I) / (Real.sqrt 2 : ℝ) ∧
      ‖milgramGaussSum_finiteQuadraticModule (TauCeti.FiniteQuadraticModule.dyadicCyclic 1 1)‖ =
        1 := by
  have hnd : (TauCeti.FiniteQuadraticModule.dyadicCyclic 1 1).IsNondegenerate :=
    (TauCeti.FiniteQuadraticModule.isNondegenerate_dyadicCyclic_iff 1 1).mpr odd_one
  have haniso : (TauCeti.FiniteQuadraticModule.dyadicCyclic 1 1).IsAnisotropic :=
    TauCeti.FiniteQuadraticModule.isAnisotropic_dyadicCyclic_one odd_one
  have hsign : (TauCeti.FiniteQuadraticModule.dyadicCyclic 1 1).gaussSign = 1 := by
    rw [TauCeti.FiniteQuadraticModule.gaussSign_dyadicCyclic 1 odd_one]
    decide
  have hmil :
      milgramGaussSum_finiteQuadraticModule (TauCeti.FiniteQuadraticModule.dyadicCyclic 1 1) =
        (1 + Complex.I) / (Real.sqrt 2 : ℝ) := by
    rw [milgramGaussSum_eq_expCircle_gaussSign hnd, hsign,
      ← TauCeti.FiniteQuadraticModule.gaussSign_zmodStandard_two,
      ← milgramGaussSum_eq_expCircle_gaussSign
        (TauCeti.FiniteQuadraticModule.isNondegenerate_zmodStandard 2 even_two),
      milgramGaussSum_finiteQuadraticModule_def,
      TauCeti.FiniteQuadraticModule.gaussSum_zmodStandard_two, Nat.card_zmod, Nat.cast_ofNat,
      div_eq_inv_mul]
  have _ : Fact (1 < 2 ^ 1) := ⟨by decide⟩
  exact ⟨inferInstanceAs (Nontrivial (ZMod (2 ^ 1))), hnd, haniso, hmil,
    norm_milgramGaussSum_eq_one_of_nondeg hnd⟩

end Witnesses

end LinearAlgebra.DiscriminantWittInterop
