/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.KummerExtension.PontryaginPairing.KummerGaloisBijection
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.KummerCharacter

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import TauCeti.FieldTheory.Galois.SquareRoot
import TauCeti.FieldTheory.GaloisCohomology.Coefficients
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Quadratic `μ₂` Kummer Characters and Pontryagin Kummer Pairings

This module bridges the quadratic Galois-cohomological `μ₂` Kummer character API
(`TauCeti.mu2EquivZMod2`, `TauCeti.kummerCoeffEquiv`, `TauCeti.rootSign`,
`TauCeti.kummerCharacter`, `TauCeti.galoisKummerCharacter`) with the `n = 2` specialization of
the general Pontryagin Kummer pairing (`PaperLib.FieldTheory.KummerKrullRadical.kummerUnitPairing`,
`PaperLib.FieldTheory.KummerKrullRadical.kummerPairing`,
`PaperLib.FieldTheory.KummerKrullRadical.kummerDualPairing`) over any field `K` in which `2` is
invertible.

## Main results

* `PaperLib.FieldTheory.MuTwoPontryaginKummerInterop.rootsOfUnityTwoEquivZMod2`: canonical
  multiplicative equivalence `rootsOfUnity 2 K ≃* Multiplicative (ZMod 2)` compatible with
  `PaperLib.Algebra.rootsOfUnityMapEquiv`, `TauCeti.mu2EquivZMod2`, and `TauCeti.kummerCoeffEquiv`.
* `PaperLib.FieldTheory.MuTwoPontryaginKummerInterop.rootSign_cocycle_multiplicative`:
  multiplicativity of `TauCeti.rootSign` in the radical argument, yielding functoriality of
  `TauCeti.kummerCharacter` and `TauCeti.galoisKummerCharacter`.
* `PaperLib.FieldTheory.MuTwoPontryaginKummerInterop.kummerCharacterHom`,
  `PaperLib.FieldTheory.MuTwoPontryaginKummerInterop.kummerCharacter_kernel_eq_squares`:
  root-independent homomorphism `Kˣ →* (AbsoluteGaloisGroup K →* Multiplicative (ZMod 2))` with
  exact kernel `Subgroup.square Kˣ`.
* `PaperLib.FieldTheory.MuTwoPontryaginKummerInterop.mu2EquivZMod2_kummerUnitPairing_compat`,
  `PaperLib.FieldTheory.MuTwoPontryaginKummerInterop.kummerCharacter_eq_kummerPairingTwo`,
  `PaperLib.FieldTheory.MuTwoPontryaginKummerInterop.galoisKummerCharacter_eq_kummerPairingTwo`:
  exact compatibility between quadratic Kummer characters and the `n = 2` Pontryagin Kummer pairing
  over both `K` and finite extensions `L / K` (plus factorization through finite Galois quotients).
* `ker_kummerCharacter_eq_galoisSubgroup_of_quadratic`,
  `PaperLib.FieldTheory.MuTwoPontryaginKummerInterop.galoisGroupMulEquivZMod2OfQuadratic`: normal
  quadratic splitting characterization identifying the kernel of `TauCeti.kummerCharacter` with
  `TauCeti.galoisSubgroup` and realizing `Gal(L/K) ≃* Multiplicative (ZMod 2)` via the Kummer
  pairing.
* `PaperLib.FieldTheory.MuTwoPontryaginKummerInterop.mu2_kummerCharacter_pontryagin_witness_rat`:
  concrete non-vacuity and sharpness witnesses over `ℚ` using `2 ∉ (ℚˣ)²` and `4 ∈ (ℚˣ)²`.

All results are proved under standard Lean axioms.

## References

* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren der
  mathematischen Wissenschaften 323, Springer-Verlag, Berlin, 2008,
  doi:10.1007/978-3-540-37889-1.
* [S. Lang, *Algebra*][serge_lang_algebra], 3rd ed., Graduate Texts in Mathematics 211, Springer,
  New York, 2002, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [N. Bourbaki, *Algebra. II. Chapters 4--7*][bourbaki1981], Elements of Mathematics,
  Springer-Verlag, Berlin, 1990, ISBN 3-540-19375-8, MR1080964.
-/

public section

namespace PaperLib.FieldTheory.MuTwoPontryaginKummerInterop

open _root_.IntermediateField _root_.Polynomial
open PaperLib.FieldTheory.KummerKrullRadical

universe u v

/-! ### 1. Quadratic Roots of Unity and `μ₂` Carrier Equivalences -/

section MuTwoCarrierEquiv

private theorem isPrimitiveRoot_neg_one_of_invertible_two {K : Type*} [Field K]
    [Invertible (2 : K)] : IsPrimitiveRoot (-1 : K) 2 :=
  IsPrimitiveRoot.neg_one_of_two_ne_zero (isUnit_of_invertible (2 : K)).ne_zero

/-- Any field in which `2` is invertible has enough square roots of unity. -/
theorem hasEnoughRootsOfUnity_two (K : Type*) [Field K] [Invertible (2 : K)] :
    HasEnoughRootsOfUnity K 2 :=
  primRoot_hasEnoughRootsOfUnity (isPrimitiveRoot_neg_one_of_invertible_two (K := K))

/-- Canonical multiplicative equivalence `rootsOfUnity 2 K ≃* Multiplicative (ZMod 2)` induced by
embedding `rootsOfUnity 2 K` into `SeparableClosure K` via `PaperLib.Algebra.rootsOfUnityMapEquiv`
and applying `TauCeti.mu2EquivZMod2`. -/
noncomputable def rootsOfUnityTwoEquivZMod2 (K : Type u) [Field K] [Invertible (2 : K)] :
    rootsOfUnity 2 K ≃* Multiplicative (ZMod 2) :=
  let _ : HasEnoughRootsOfUnity K 2 := hasEnoughRootsOfUnity_two K
  { toFun := fun ζ ↦
      Multiplicative.ofAdd
        (TauCeti.mu2EquivZMod2 K
          (Additive.ofMul (PaperLib.Algebra.rootsOfUnityMapEquiv K (SeparableClosure K) 2 ζ)))
    invFun := fun z ↦
      (PaperLib.Algebra.rootsOfUnityMapEquiv K (SeparableClosure K) 2).symm
        (Additive.toMul ((TauCeti.mu2EquivZMod2 K).symm (Multiplicative.toAdd z)))
    left_inv := fun ζ ↦ by simp
    right_inv := fun z ↦ by simp
    map_mul' := fun ζ₁ ζ₂ ↦ by
      simp only [map_mul, ofMul_mul, map_add, ofAdd_add] }

/-- Definitional characterization of `rootsOfUnityTwoEquivZMod2`. -/
theorem rootsOfUnityTwoEquivZMod2_def (K : Type u) [Field K] [Invertible (2 : K)] :
    (rootsOfUnityTwoEquivZMod2 K : rootsOfUnity 2 K → Multiplicative (ZMod 2)) =
      fun ζ ↦
        Multiplicative.ofAdd
          (TauCeti.mu2EquivZMod2 K
            (Additive.ofMul
              (@PaperLib.Algebra.rootsOfUnityMapEquiv K (SeparableClosure K) _ _ _ _ _ _ 2 _
                (hasEnoughRootsOfUnity_two K) ζ))) := by
  rfl

variable {K : Type u} [Field K]

/-- Evaluation formula for `rootsOfUnityTwoEquivZMod2`. -/
@[simp, grind =]
theorem rootsOfUnityTwoEquivZMod2_apply [Invertible (2 : K)] (ζ : rootsOfUnity 2 K) :
    rootsOfUnityTwoEquivZMod2 K ζ =
      Multiplicative.ofAdd
        (TauCeti.mu2EquivZMod2 K
          (Additive.ofMul
            (@PaperLib.Algebra.rootsOfUnityMapEquiv K (SeparableClosure K) _ _ _ _ _ _ 2 _
              (hasEnoughRootsOfUnity_two K) ζ))) := by
  rfl

/-- Additive evaluation of `rootsOfUnityTwoEquivZMod2`. -/
theorem toAdd_rootsOfUnityTwoEquivZMod2_apply [Invertible (2 : K)] (ζ : rootsOfUnity 2 K) :
    Multiplicative.toAdd (rootsOfUnityTwoEquivZMod2 K ζ) =
      TauCeti.mu2EquivZMod2 K
        (Additive.ofMul
          (@PaperLib.Algebra.rootsOfUnityMapEquiv K (SeparableClosure K) _ _ _ _ _ _ 2 _
            (hasEnoughRootsOfUnity_two K) ζ)) := by
  rfl

/-- Compatibility of `TauCeti.mu2EquivZMod2` with `PaperLib.Algebra.rootsOfUnityMapEquiv`. -/
theorem mu2EquivZMod2_rootsOfUnityMapEquiv [Invertible (2 : K)] (ζ : rootsOfUnity 2 K) :
    TauCeti.mu2EquivZMod2 K
        (Additive.ofMul
          (@PaperLib.Algebra.rootsOfUnityMapEquiv K (SeparableClosure K) _ _ _ _ _ _ 2 _
            (hasEnoughRootsOfUnity_two K) ζ)) =
      Multiplicative.toAdd (rootsOfUnityTwoEquivZMod2 K ζ) := by
  rfl

/-- Compatibility of `TauCeti.kummerCoeffEquiv` and `TauCeti.trivialF2Equiv` with
`PaperLib.Algebra.rootsOfUnityMapEquiv` and `rootsOfUnityTwoEquivZMod2`. -/
theorem trivialF2Equiv_kummerCoeffEquiv_rootsOfUnityMapEquiv [Invertible (2 : K)]
    (ζ : rootsOfUnity 2 K) :
    TauCeti.trivialF2Equiv (TauCeti.AbsoluteGaloisGroup K)
        (TauCeti.kummerCoeffEquiv K
          (Additive.ofMul
            (@PaperLib.Algebra.rootsOfUnityMapEquiv K (SeparableClosure K) _ _ _ _ _ _ 2 _
              (hasEnoughRootsOfUnity_two K) ζ))) =
      Multiplicative.toAdd (rootsOfUnityTwoEquivZMod2 K ζ) := by
  rw [TauCeti.kummerCoeffEquiv_apply, AddEquiv.apply_symm_apply,
    mu2EquivZMod2_rootsOfUnityMapEquiv]

/-- Compatibility of `(TauCeti.mu2EquivZMod2 K).symm` with `PaperLib.Algebra.rootsOfUnityMapEquiv`
and `(rootsOfUnityTwoEquivZMod2 K).symm`. -/
theorem mu2EquivZMod2_symm_eq_rootsOfUnityMapEquiv [Invertible (2 : K)] (z : ZMod 2) :
    (TauCeti.mu2EquivZMod2 K).symm z =
      Additive.ofMul
        (@PaperLib.Algebra.rootsOfUnityMapEquiv K (SeparableClosure K) _ _ _ _ _ _ 2 _
          (hasEnoughRootsOfUnity_two K)
          ((rootsOfUnityTwoEquivZMod2 K).symm (Multiplicative.ofAdd z))) := by
  apply (TauCeti.mu2EquivZMod2 K).injective
  rw [AddEquiv.apply_symm_apply, mu2EquivZMod2_rootsOfUnityMapEquiv,
    MulEquiv.apply_symm_apply, toAdd_ofAdd]

/-- `PaperLib.Algebra.rootsOfUnityMapEquiv` maps `-1 ∈ μ₂(K)` to `TauCeti.mu2NegOne`. -/
theorem rootsOfUnityMapEquiv_negOne [Invertible (2 : K)]
    (η : rootsOfUnity 2 K) (hη : (η : Kˣ) = -1) :
    Additive.ofMul
        (@PaperLib.Algebra.rootsOfUnityMapEquiv K (SeparableClosure K) _ _ _ _ _ _ 2 _
          (hasEnoughRootsOfUnity_two K) η) =
      TauCeti.mu2NegOne := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  rw [toMul_ofMul, TauCeti.toMul_mu2NegOne, PaperLib.Algebra.coe_rootsOfUnityMapEquiv_apply, hη]
  simp

/-- `rootsOfUnityTwoEquivZMod2` sends `-1 ∈ μ₂(K)` to `Multiplicative.ofAdd 1`. -/
theorem rootsOfUnityTwoEquivZMod2_negOne [Invertible (2 : K)]
    (η : rootsOfUnity 2 K) (hη : (η : Kˣ) = -1) :
    rootsOfUnityTwoEquivZMod2 K η = Multiplicative.ofAdd (1 : ZMod 2) := by
  rw [rootsOfUnityTwoEquivZMod2_apply, rootsOfUnityMapEquiv_negOne η hη,
    TauCeti.mu2EquivZMod2_apply_mu2NegOne]

/-- The inverse equivalence sends `0 ∈ ZMod 2` (multiplicatively `1`) to `1 ∈ μ₂(K)`. -/
theorem rootsOfUnityTwoEquivZMod2_symm_ofAdd_zero [Invertible (2 : K)] :
    (rootsOfUnityTwoEquivZMod2 K).symm (Multiplicative.ofAdd (0 : ZMod 2)) = 1 := by
  change (rootsOfUnityTwoEquivZMod2 K).symm 1 = 1
  exact map_one _

/-- The inverse equivalence sends `1 ∈ ZMod 2` to `-1 ∈ μ₂(K)` (checked in `Kˣ`). -/
@[simp]
theorem coe_rootsOfUnityTwoEquivZMod2_symm_ofAdd_one [Invertible (2 : K)] :
    (((rootsOfUnityTwoEquivZMod2 K).symm (Multiplicative.ofAdd (1 : ZMod 2)) : rootsOfUnity 2 K) :
      Kˣ) = -1 := by
  have hneg : rootsOfUnityTwoEquivZMod2 K (TauCeti.negOneRootsOfUnity (R := K)) =
      Multiplicative.ofAdd (1 : ZMod 2) :=
    rootsOfUnityTwoEquivZMod2_negOne _ TauCeti.coe_negOneRootsOfUnity
  rw [← hneg, MulEquiv.symm_apply_apply, TauCeti.coe_negOneRootsOfUnity]

/-- The inverse equivalence sends `1 ∈ ZMod 2` to the `-1` element of `rootsOfUnity 2 K`. -/
theorem rootsOfUnityTwoEquivZMod2_symm_ofAdd_one [Invertible (2 : K)] :
    (rootsOfUnityTwoEquivZMod2 K).symm (Multiplicative.ofAdd (1 : ZMod 2)) =
      ⟨(-1 : Kˣ), by simp [mem_rootsOfUnity]⟩ :=
  Subtype.ext coe_rootsOfUnityTwoEquivZMod2_symm_ofAdd_one

/-- `rootsOfUnityTwoEquivZMod2 K ζ = 1` if and only if `ζ = 1`. -/
theorem rootsOfUnityTwoEquivZMod2_eq_one_iff [Invertible (2 : K)] (ζ : rootsOfUnity 2 K) :
    rootsOfUnityTwoEquivZMod2 K ζ = 1 ↔ ζ = 1 :=
  map_eq_one_iff (rootsOfUnityTwoEquivZMod2 K) (rootsOfUnityTwoEquivZMod2 K).injective

/-- `rootsOfUnityTwoEquivZMod2 K ζ = Multiplicative.ofAdd 1` if and only if `(ζ : Kˣ) = -1`. -/
theorem rootsOfUnityTwoEquivZMod2_eq_ofAdd_one_iff [Invertible (2 : K)] (ζ : rootsOfUnity 2 K) :
    rootsOfUnityTwoEquivZMod2 K ζ = Multiplicative.ofAdd (1 : ZMod 2) ↔ (ζ : Kˣ) = -1 := by
  constructor
  · intro h
    have hζ : ζ = (rootsOfUnityTwoEquivZMod2 K).symm (Multiplicative.ofAdd (1 : ZMod 2)) := by
      rw [← h, MulEquiv.symm_apply_apply]
    rw [hζ, coe_rootsOfUnityTwoEquivZMod2_symm_ofAdd_one]
  · intro h
    exact rootsOfUnityTwoEquivZMod2_negOne ζ h

end MuTwoCarrierEquiv

/-! ### 2. Multiplicativity of `rootSign` and Functoriality of Kummer Characters -/

section RootSignMultiplicative

variable {K : Type u} [Field K]

/-- Negating a root does not change its Galois sign. -/
@[scoped simp]
theorem rootSign_neg (r : SeparableClosure K) (g : TauCeti.AbsoluteGaloisGroup K) :
    TauCeti.rootSign (-r) g = TauCeti.rootSign r g := by
  by_cases h : g r = r
  · rw [TauCeti.rootSign_of_apply_eq h, TauCeti.rootSign_of_apply_eq (by rw [map_neg, h])]
  · rw [TauCeti.rootSign_of_apply_ne h, TauCeti.rootSign_of_apply_ne]
    intro hneg
    rw [map_neg, neg_inj] at hneg
    exact h hneg

/-- Inverting a root does not change its Galois sign. -/
@[scoped simp]
theorem rootSign_inv (r : SeparableClosure K) (g : TauCeti.AbsoluteGaloisGroup K) :
    TauCeti.rootSign r⁻¹ g = TauCeti.rootSign r g := by
  by_cases h : g r = r
  · rw [TauCeti.rootSign_of_apply_eq h, TauCeti.rootSign_of_apply_eq (by rw [map_inv₀, h])]
  · rw [TauCeti.rootSign_of_apply_ne h, TauCeti.rootSign_of_apply_ne]
    intro hinv
    rw [map_inv₀, inv_inj] at hinv
    exact h hinv

/-- Two elements with the same square have the same Galois sign. -/
theorem rootSign_of_sq_eq_sq {r₁ r₂ : SeparableClosure K} (h : r₁ ^ 2 = r₂ ^ 2)
    (g : TauCeti.AbsoluteGaloisGroup K) :
    TauCeti.rootSign r₁ g = TauCeti.rootSign r₂ g := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl | rfl
  · rfl
  · exact rootSign_neg r₂ g

/-- **Cocycle multiplicativity of `rootSign`**: if `g` sends nonzero roots `r₁, r₂` to `±r₁` and
`±r₂` respectively, then `rootSign (r₁ * r₂) g = rootSign r₁ g + rootSign r₂ g` in `ZMod 2`. -/
theorem rootSign_cocycle_multiplicative {r₁ r₂ : SeparableClosure K}
    {g : TauCeti.AbsoluteGaloisGroup K} (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0)
    (hg₁ : g r₁ = r₁ ∨ g r₁ = -r₁) (hg₂ : g r₂ = r₂ ∨ g r₂ = -r₂) :
    TauCeti.rootSign (r₁ * r₂) g = TauCeti.rootSign r₁ g + TauCeti.rootSign r₂ g := by
  by_cases h₁ : g r₁ = r₁
  · rw [TauCeti.rootSign_of_apply_eq h₁, zero_add]
    by_cases h₂ : g r₂ = r₂
    · rw [TauCeti.rootSign_of_apply_eq h₂,
        TauCeti.rootSign_of_apply_eq (by rw [map_mul, h₁, h₂])]
    · have h₂n : g r₂ = -r₂ := hg₂.resolve_left h₂
      rw [TauCeti.rootSign_of_apply_ne h₂, TauCeti.rootSign_of_apply_ne]
      intro hmul
      rw [map_mul, h₁, h₂n] at hmul
      exact h₂ (h₂n.trans (mul_left_cancel₀ hr₁0 hmul))
  · have h₁n : g r₁ = -r₁ := hg₁.resolve_left h₁
    rw [TauCeti.rootSign_of_apply_ne h₁]
    by_cases h₂ : g r₂ = r₂
    · rw [TauCeti.rootSign_of_apply_eq h₂, add_zero, TauCeti.rootSign_of_apply_ne]
      intro hmul
      rw [map_mul, h₁n, h₂] at hmul
      exact h₁ (h₁n.trans (mul_right_cancel₀ hr₂0 hmul))
    · have h₂n : g r₂ = -r₂ := hg₂.resolve_left h₂
      rw [TauCeti.rootSign_of_apply_ne h₂, TauCeti.rootSign_of_apply_eq]
      · decide
      · rw [map_mul, h₁n, h₂n, neg_mul_neg]

private theorem sq_eq_algebraMap_ne_zero {b : Kˣ} {r : SeparableClosure K}
    (hr : r ^ 2 = algebraMap K (SeparableClosure K) (b : K)) : r ≠ 0 := by
  rintro rfl
  refine b.ne_zero ((algebraMap K (SeparableClosure K)).injective ?_)
  rw [map_zero, ← hr, zero_pow two_ne_zero]

/-- Root independence of `TauCeti.kummerCharacter`: any two square roots of `b` determine the same
character. -/
theorem kummerCharacter_congr (b : Kˣ) {r₁ r₂ : SeparableClosure K}
    (hr₁ : r₁ ^ 2 = algebraMap K (SeparableClosure K) (b : K))
    (hr₂ : r₂ ^ 2 = algebraMap K (SeparableClosure K) (b : K)) :
    TauCeti.kummerCharacter b r₁ hr₁ = TauCeti.kummerCharacter b r₂ hr₂ := by
  ext g
  simp only [TauCeti.toAdd_kummerCharacter]
  exact rootSign_of_sq_eq_sq (hr₁.trans hr₂.symm) g

/-- The Kummer character of `1 ∈ Kˣ` is trivial. -/
@[scoped simp]
theorem kummerCharacter_one (r : SeparableClosure K)
    (hr : r ^ 2 = algebraMap K (SeparableClosure K) ((1 : Kˣ) : K)) :
    TauCeti.kummerCharacter (1 : Kˣ) r hr = 1 := by
  have h1 : (1 : SeparableClosure K) ^ 2 = algebraMap K (SeparableClosure K) ((1 : Kˣ) : K) := by
    simp
  rw [kummerCharacter_congr (1 : Kˣ) hr h1]
  ext g
  simp only [TauCeti.toAdd_kummerCharacter, MonoidHom.one_apply, toAdd_one]
  exact TauCeti.rootSign_of_apply_eq (map_one g)

/-- Multiplicativity of `TauCeti.kummerCharacter` in the unit and root arguments. -/
@[scoped simp]
theorem kummerCharacter_mul {b₁ b₂ : Kˣ} {r₁ r₂ : SeparableClosure K}
    (hr₁ : r₁ ^ 2 = algebraMap K (SeparableClosure K) (b₁ : K))
    (hr₂ : r₂ ^ 2 = algebraMap K (SeparableClosure K) (b₂ : K))
    (hr₁₂ : (r₁ * r₂) ^ 2 = algebraMap K (SeparableClosure K) ((b₁ * b₂ : Kˣ) : K)) :
    TauCeti.kummerCharacter (b₁ * b₂) (r₁ * r₂) hr₁₂ =
      TauCeti.kummerCharacter b₁ r₁ hr₁ * TauCeti.kummerCharacter b₂ r₂ hr₂ := by
  ext g
  simp only [MonoidHom.mul_apply, toAdd_mul, TauCeti.toAdd_kummerCharacter]
  exact rootSign_cocycle_multiplicative
    (sq_eq_algebraMap_ne_zero hr₁) (sq_eq_algebraMap_ne_zero hr₂)
    (g.apply_eq_or_eq_neg_of_sq_eq hr₁) (g.apply_eq_or_eq_neg_of_sq_eq hr₂)

/-- General multiplicativity of `TauCeti.kummerCharacter` for an arbitrary square root of
`b₁ * b₂`. -/
theorem kummerCharacter_mul_of_sq_eq {b₁ b₂ : Kˣ} {r₁ r₂ r₁₂ : SeparableClosure K}
    (hr₁ : r₁ ^ 2 = algebraMap K (SeparableClosure K) (b₁ : K))
    (hr₂ : r₂ ^ 2 = algebraMap K (SeparableClosure K) (b₂ : K))
    (hr₁₂ : r₁₂ ^ 2 = algebraMap K (SeparableClosure K) ((b₁ * b₂ : Kˣ) : K)) :
    TauCeti.kummerCharacter (b₁ * b₂) r₁₂ hr₁₂ =
      TauCeti.kummerCharacter b₁ r₁ hr₁ * TauCeti.kummerCharacter b₂ r₂ hr₂ := by
  have hprod : (r₁ * r₂) ^ 2 = algebraMap K (SeparableClosure K) ((b₁ * b₂ : Kˣ) : K) := by
    rw [mul_pow, hr₁, hr₂, Units.val_mul, map_mul]
  rw [kummerCharacter_congr (b₁ * b₂) hr₁₂ hprod, kummerCharacter_mul hr₁ hr₂ hprod]

/-- Inversion compatibility of `TauCeti.kummerCharacter`. -/
@[scoped simp]
theorem kummerCharacter_inv {b : Kˣ} {r : SeparableClosure K}
    (hr : r ^ 2 = algebraMap K (SeparableClosure K) (b : K))
    (hr' : r⁻¹ ^ 2 = algebraMap K (SeparableClosure K) ((b⁻¹ : Kˣ) : K)) :
    TauCeti.kummerCharacter b⁻¹ r⁻¹ hr' = (TauCeti.kummerCharacter b r hr)⁻¹ := by
  ext g
  simp only [MonoidHom.inv_apply, toAdd_inv, TauCeti.toAdd_kummerCharacter, rootSign_inv]
  exact (CharTwo.neg_eq _).symm

section FiniteExtChar

variable {L : Type u} [Field L] [Algebra K L] [FiniteDimensional K L]

omit [FiniteDimensional K L] in
private theorem sq_eq_emb_ne_zero (σ : L →ₐ[K] SeparableClosure K) {a : Lˣ}
    {r : SeparableClosure K} (hr : r ^ 2 = σ (a : L)) : r ≠ 0 := by
  rintro rfl
  refine a.ne_zero (σ.injective ?_)
  change σ (a : L) = σ 0
  rw [map_zero, ← hr, zero_pow two_ne_zero]

/-- Root independence of `TauCeti.galoisKummerCharacter`. -/
theorem galoisKummerCharacter_congr (σ : L →ₐ[K] SeparableClosure K) (a : Lˣ)
    {r₁ r₂ : SeparableClosure K} (hr₁ : r₁ ^ 2 = σ (a : L)) (hr₂ : r₂ ^ 2 = σ (a : L)) :
    TauCeti.galoisKummerCharacter σ a r₁ hr₁ = TauCeti.galoisKummerCharacter σ a r₂ hr₂ := by
  ext γ
  simp only [TauCeti.toAdd_galoisKummerCharacter]
  exact rootSign_of_sq_eq_sq (hr₁.trans hr₂.symm) γ

/-- The Galois Kummer character of `1 ∈ Lˣ` is trivial. -/
@[scoped simp]
theorem galoisKummerCharacter_one (σ : L →ₐ[K] SeparableClosure K) (r : SeparableClosure K)
    (hr : r ^ 2 = σ ((1 : Lˣ) : L)) :
    TauCeti.galoisKummerCharacter σ (1 : Lˣ) r hr = 1 := by
  have h1 : (1 : SeparableClosure K) ^ 2 = σ ((1 : Lˣ) : L) := by simp
  rw [galoisKummerCharacter_congr σ (1 : Lˣ) hr h1]
  ext γ
  simp only [TauCeti.toAdd_galoisKummerCharacter, MonoidHom.one_apply, toAdd_one]
  exact TauCeti.rootSign_of_apply_eq (map_one (γ : TauCeti.AbsoluteGaloisGroup K))

/-- Multiplicativity of `TauCeti.galoisKummerCharacter` in the unit and root arguments. -/
@[scoped simp]
theorem galoisKummerCharacter_mul (σ : L →ₐ[K] SeparableClosure K) {a₁ a₂ : Lˣ}
    {r₁ r₂ : SeparableClosure K} (hr₁ : r₁ ^ 2 = σ (a₁ : L)) (hr₂ : r₂ ^ 2 = σ (a₂ : L))
    (hr₁₂ : (r₁ * r₂) ^ 2 = σ ((a₁ * a₂ : Lˣ) : L)) :
    TauCeti.galoisKummerCharacter σ (a₁ * a₂) (r₁ * r₂) hr₁₂ =
      TauCeti.galoisKummerCharacter σ a₁ r₁ hr₁ *
        TauCeti.galoisKummerCharacter σ a₂ r₂ hr₂ := by
  ext γ
  simp only [MonoidHom.mul_apply, toAdd_mul, TauCeti.toAdd_galoisKummerCharacter]
  exact rootSign_cocycle_multiplicative
    (sq_eq_emb_ne_zero σ hr₁) (sq_eq_emb_ne_zero σ hr₂)
    (TauCeti.apply_eq_or_eq_neg_of_sq_eq_galoisSubgroup σ hr₁ γ)
    (TauCeti.apply_eq_or_eq_neg_of_sq_eq_galoisSubgroup σ hr₂ γ)

/-- Inversion compatibility of `TauCeti.galoisKummerCharacter`. -/
@[scoped simp]
theorem galoisKummerCharacter_inv (σ : L →ₐ[K] SeparableClosure K) {a : Lˣ}
    {r : SeparableClosure K} (hr : r ^ 2 = σ (a : L))
    (hr' : r⁻¹ ^ 2 = σ ((a⁻¹ : Lˣ) : L)) :
    TauCeti.galoisKummerCharacter σ a⁻¹ r⁻¹ hr' =
      (TauCeti.galoisKummerCharacter σ a r hr)⁻¹ := by
  ext γ
  simp only [MonoidHom.inv_apply, toAdd_inv, TauCeti.toAdd_galoisKummerCharacter, rootSign_inv]
  exact (CharTwo.neg_eq _).symm

end FiniteExtChar

end RootSignMultiplicative

/-! ### 3. The Kummer Character Homomorphism and Its Kernel `Kˣ²` -/

section KummerCharacterHom

/-- Every unit `b ∈ Kˣ` admits a square root in `SeparableClosure K` when `2` is invertible in
`K`. -/
theorem exists_sq_eq_algebraMap_separableClosure {K : Type u} [Field K] [Invertible (2 : K)]
    (b : Kˣ) :
    ∃ r : SeparableClosure K, r ^ 2 = algebraMap K (SeparableClosure K) (b : K) := by
  obtain ⟨u, hu⟩ := TauCeti.unitsCoeffPow_surjective K 2 (isUnit_of_invertible (2 : K))
    (Additive.ofMul (Units.map (algebraMap K (SeparableClosure K)).toMonoidHom b))
  refine ⟨(u.toMul : SeparableClosure K), ?_⟩
  have hmul : u.toMul ^ 2 = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom b := by
    have := congrArg Additive.toMul hu
    simpa [TauCeti.toMul_unitsCoeffPow] using this
  simpa using congrArg Units.val hmul

/-- **The quadratic Kummer character homomorphism**
`Kˣ →* (AbsoluteGaloisGroup K →* Multiplicative (ZMod 2))` sending `b ∈ Kˣ` to its root-independent
Kummer character `g ↦ rootSign r g` for any `r ∈ SeparableClosure K` with `r² = b`. -/
noncomputable def kummerCharacterHom (K : Type u) [Field K] [Invertible (2 : K)] :
    Kˣ →* (TauCeti.AbsoluteGaloisGroup K →* Multiplicative (ZMod 2)) where
  toFun b :=
    TauCeti.kummerCharacter b
      (exists_sq_eq_algebraMap_separableClosure b).choose
      (exists_sq_eq_algebraMap_separableClosure b).choose_spec
  map_one' := kummerCharacter_one _ _
  map_mul' b₁ b₂ :=
    kummerCharacter_mul_of_sq_eq
      (exists_sq_eq_algebraMap_separableClosure b₁).choose_spec
      (exists_sq_eq_algebraMap_separableClosure b₂).choose_spec
      (exists_sq_eq_algebraMap_separableClosure (b₁ * b₂)).choose_spec

/-- Definitional characterization of `kummerCharacterHom`. -/
theorem kummerCharacterHom_def (K : Type u) [Field K] [Invertible (2 : K)] (b : Kˣ) :
    kummerCharacterHom K b =
      TauCeti.kummerCharacter b
        (exists_sq_eq_algebraMap_separableClosure b).choose
        (exists_sq_eq_algebraMap_separableClosure b).choose_spec := by
  rfl

variable {K : Type u} [Field K]

/-- Evaluation of `kummerCharacterHom` on any explicit square root `r` of `b`. -/
theorem kummerCharacterHom_eq_kummerCharacter [Invertible (2 : K)] (b : Kˣ)
    {r : SeparableClosure K} (hr : r ^ 2 = algebraMap K (SeparableClosure K) (b : K)) :
    kummerCharacterHom K b = TauCeti.kummerCharacter b r hr :=
  kummerCharacter_congr b (exists_sq_eq_algebraMap_separableClosure b).choose_spec hr

/-- Pointwise evaluation formula for `kummerCharacterHom`. -/
@[simp, grind =]
theorem kummerCharacterHom_apply [Invertible (2 : K)] (b : Kˣ)
    (g : TauCeti.AbsoluteGaloisGroup K) :
    kummerCharacterHom K b g =
      Multiplicative.ofAdd
        (TauCeti.rootSign (exists_sq_eq_algebraMap_separableClosure b).choose g) := by
  apply Multiplicative.toAdd.injective
  rw [kummerCharacterHom_def, TauCeti.toAdd_kummerCharacter, toAdd_ofAdd]

/-- Pointwise evaluation of `kummerCharacterHom` at any explicit square root `r` of `b`. -/
theorem kummerCharacterHom_apply_of_sq_eq [Invertible (2 : K)] (b : Kˣ)
    {r : SeparableClosure K} (hr : r ^ 2 = algebraMap K (SeparableClosure K) (b : K))
    (g : TauCeti.AbsoluteGaloisGroup K) :
    kummerCharacterHom K b g = Multiplicative.ofAdd (TauCeti.rootSign r g) := by
  apply Multiplicative.toAdd.injective
  rw [kummerCharacterHom_eq_kummerCharacter b hr, TauCeti.toAdd_kummerCharacter, toAdd_ofAdd]

/-- The Kummer character of `b ∈ Kˣ` is trivial if and only if `b` is a square in `Kˣ`. -/
@[scoped simp]
theorem kummerCharacter_eq_one_iff_mem_square (b : Kˣ) {r : SeparableClosure K}
    (hr : r ^ 2 = algebraMap K (SeparableClosure K) (b : K)) :
    TauCeti.kummerCharacter b r hr = 1 ↔ b ∈ Subgroup.square Kˣ := by
  constructor
  · intro htriv
    have hr0 : r ≠ 0 := sq_eq_algebraMap_ne_zero hr
    have hfix : ∀ g : TauCeti.AbsoluteGaloisGroup K, g r = r := fun g ↦ by
      have hg := DFunLike.congr_fun htriv g
      have hadd := congrArg Multiplicative.toAdd hg
      rw [TauCeti.toAdd_kummerCharacter, MonoidHom.one_apply, toAdd_one,
        TauCeti.rootSign_eq_zero_iff] at hadd
      exact hadd
    let u : TauCeti.UnitsCoeff K := Additive.ofMul (Units.mk0 r hr0)
    have huH0 : u ∈ TauCeti.ContCohomology.H0 (TauCeti.AbsoluteGaloisGroup K)
        (TauCeti.UnitsCoeff K) := by
      intro g
      apply Additive.toMul.injective
      apply Units.ext
      simpa [u] using hfix g
    obtain ⟨c, hc⟩ := (TauCeti.mem_H0_unitsCoeff_iff (K := K)).mp huH0
    have hcr : algebraMap K (SeparableClosure K) (c : K) = r := by
      simpa [u] using congrArg Units.val hc
    refine ⟨c, Units.ext <| (algebraMap K (SeparableClosure K)).injective ?_⟩
    rw [Units.val_mul, map_mul, hcr, ← sq, hr]
  · rintro ⟨c, rfl⟩
    have hc : (algebraMap K (SeparableClosure K) (c : K)) ^ 2 =
        algebraMap K (SeparableClosure K) ((c * c : Kˣ) : K) := by
      rw [Units.val_mul, map_mul, sq]
    rw [kummerCharacter_congr (c * c) hr hc]
    ext g
    simp only [TauCeti.toAdd_kummerCharacter, MonoidHom.one_apply, toAdd_one]
    exact TauCeti.rootSign_of_apply_eq (g.commutes (c : K))

/-- **Kernel of the quadratic Kummer character homomorphism**:
`ker (kummerCharacterHom K) = Subgroup.square Kˣ`. -/
theorem kummerCharacter_kernel_eq_squares [Invertible (2 : K)] :
    (kummerCharacterHom K).ker = Subgroup.square Kˣ := by
  ext b
  rw [MonoidHom.mem_ker, kummerCharacterHom_def, kummerCharacter_eq_one_iff_mem_square]

/-- Over a finite extension `L / K` embedded via `σ : L →ₐ[K] SeparableClosure K`, the Galois
Kummer character of `a ∈ Lˣ` is trivial if and only if `a` is a square in `Lˣ`. -/
@[scoped simp]
theorem galoisKummerCharacter_eq_one_iff_mem_square {L : Type u} [Field L] [Algebra K L]
    [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K) (a : Lˣ)
    {r : SeparableClosure K} (hr : r ^ 2 = σ (a : L)) :
    TauCeti.galoisKummerCharacter σ a r hr = 1 ↔ a ∈ Subgroup.square Lˣ := by
  let e := TauCeti.separableClosureRingEquiv K L σ
  have hr' : e.symm r ^ 2 = algebraMap L (SeparableClosure L) (a : L) := by
    rw [← map_pow, hr, TauCeti.separableClosureRingEquiv_symm_apply_eq_algebraMap]
  rw [← kummerCharacter_eq_one_iff_mem_square a hr']
  constructor
  · intro htriv
    ext g
    have hg := DFunLike.congr_fun htriv (TauCeti.galoisSubgroupEquiv K L σ g)
    have hadd := congrArg Multiplicative.toAdd hg
    rw [TauCeti.toAdd_galoisKummerCharacter, MonoidHom.one_apply, toAdd_one,
      TauCeti.rootSign_eq_zero_iff] at hadd
    simp only [TauCeti.toAdd_kummerCharacter, MonoidHom.one_apply, toAdd_one,
      TauCeti.rootSign_eq_zero_iff]
    apply e.injective
    have key := TauCeti.galoisSubgroupEquiv_apply_separableClosureRingEquiv K L σ g (e.symm r)
    rw [e.apply_symm_apply] at key
    rw [← key, hadd, e.apply_symm_apply]
  · intro htriv
    ext γ
    have hg := DFunLike.congr_fun htriv ((TauCeti.galoisSubgroupEquiv K L σ).symm γ)
    have hadd := congrArg Multiplicative.toAdd hg
    rw [TauCeti.toAdd_kummerCharacter, MonoidHom.one_apply, toAdd_one,
      TauCeti.rootSign_eq_zero_iff] at hadd
    simp only [TauCeti.toAdd_galoisKummerCharacter, MonoidHom.one_apply, toAdd_one,
      TauCeti.rootSign_eq_zero_iff]
    rw [TauCeti.galoisSubgroupEquiv_symm_apply] at hadd
    have := e.symm.injective hadd
    simpa [e] using this

end KummerCharacterHom

/-! ### 4. Compatibility with the `n = 2` Pontryagin Kummer Pairing -/

section PairingBridge

variable {K : Type u} [Field K]

/-- **Unit-pairing compatibility**: mapping `kummerUnitPairing` (at `n = 2`) from `rootsOfUnity 2 K`
into `SeparableClosure K` and decoding via `TauCeti.mu2EquivZMod2` agrees exactly with
`TauCeti.rootSign`. -/
theorem mu2EquivZMod2_kummerUnitPairing_compat [Invertible (2 : K)] {Δ : Subgroup Kˣ}
    (hroots : ∀ c ∈ Δ, ∃ x : SeparableClosure K, x ^ 2 = algebraMap K (SeparableClosure K) c)
    (a : Δ) {r : SeparableClosure K}
    (hr : r ^ 2 = algebraMap K (SeparableClosure K) ((a : Kˣ) : K))
    (g : TauCeti.AbsoluteGaloisGroup K) :
    TauCeti.mu2EquivZMod2 K
        (Additive.ofMul
          (@PaperLib.Algebra.rootsOfUnityMapEquiv K (SeparableClosure K) _ _ _ _ _ _ 2 _
            (hasEnoughRootsOfUnity_two K)
            (@kummerUnitPairing K (SeparableClosure K) _ _ _ 2 _
              (hasEnoughRootsOfUnity_two K) Δ hroots g a))) =
      TauCeti.rootSign r g := by
  have hratio :
      algebraMap K (SeparableClosure K)
        (((@kummerUnitPairing K (SeparableClosure K) _ _ _ 2 _
          (hasEnoughRootsOfUnity_two K) Δ hroots g a : Kˣ) : K)) = g r / r := by
    have h := @kummerPairing_apply_of_pow_eq K (SeparableClosure K) _ _ _ 2 _
      (hasEnoughRootsOfUnity_two K) Δ hroots g a r hr
    simpa [kummerPairing_mk_apply] using h
  have hr0 : r ≠ 0 := sq_eq_algebraMap_ne_zero hr
  by_cases hfix : g r = r
  · rw [TauCeti.rootSign_of_apply_eq hfix]
    have hone : @kummerUnitPairing K (SeparableClosure K) _ _ _ 2 _
        (hasEnoughRootsOfUnity_two K) Δ hroots g a = 1 := by
      have h := (@kummerPairing_eq_one_iff K (SeparableClosure K) _ _ _ 2 _
        (hasEnoughRootsOfUnity_two K) Δ hroots g a r hr).mpr hfix
      simpa [kummerPairing_mk_apply] using h
    rw [hone, map_one, ofMul_one, map_zero]
  · rw [TauCeti.rootSign_of_apply_ne hfix]
    have hneg : g r = -r := (g.apply_eq_or_eq_neg_of_sq_eq hr).resolve_left hfix
    have hunit : (@kummerUnitPairing K (SeparableClosure K) _ _ _ 2 _
        (hasEnoughRootsOfUnity_two K) Δ hroots g a : Kˣ) = -1 := by
      apply Units.ext
      apply (algebraMap K (SeparableClosure K)).injective
      rw [hratio, hneg, neg_div, div_self hr0, Units.val_neg, Units.val_one, map_neg, map_one]
    rw [rootsOfUnityMapEquiv_negOne _ hunit, TauCeti.mu2EquivZMod2_apply_mu2NegOne]

/-- **Kummer character equals `n = 2` Kummer pairing**: over `SeparableClosure K`,
`TauCeti.kummerCharacter` is obtained from `PaperLib.FieldTheory.KummerKrullRadical.kummerPairing`
by post-composing with `rootsOfUnityTwoEquivZMod2`. -/
theorem kummerCharacter_eq_kummerPairingTwo [Invertible (2 : K)] {Δ : Subgroup Kˣ}
    (hroots : ∀ c ∈ Δ, ∃ x : SeparableClosure K, x ^ 2 = algebraMap K (SeparableClosure K) c)
    (a : Δ) {r : SeparableClosure K}
    (hr : r ^ 2 = algebraMap K (SeparableClosure K) ((a : Kˣ) : K))
    (g : TauCeti.AbsoluteGaloisGroup K) :
    TauCeti.kummerCharacter (a : Kˣ) r hr g =
      rootsOfUnityTwoEquivZMod2 K
        (@kummerPairing K (SeparableClosure K) _ _ _ 2 _
          (hasEnoughRootsOfUnity_two K) Δ hroots g (QuotientGroup.mk a)) := by
  let _ : HasEnoughRootsOfUnity K 2 := hasEnoughRootsOfUnity_two K
  apply Multiplicative.toAdd.injective
  rw [TauCeti.toAdd_kummerCharacter, toAdd_rootsOfUnityTwoEquivZMod2_apply,
    kummerPairing_mk_apply, mu2EquivZMod2_kummerUnitPairing_compat hroots a hr g]

/-- Symmetric form: `rootsOfUnityTwoEquivZMod2` applied to `kummerPairing` equals
`TauCeti.kummerCharacter`. -/
theorem rootsOfUnityTwoEquivZMod2_kummerPairing_eq_kummerCharacter [Invertible (2 : K)]
    {Δ : Subgroup Kˣ}
    (hroots : ∀ c ∈ Δ, ∃ x : SeparableClosure K, x ^ 2 = algebraMap K (SeparableClosure K) c)
    (a : Δ) {r : SeparableClosure K}
    (hr : r ^ 2 = algebraMap K (SeparableClosure K) ((a : Kˣ) : K))
    (g : TauCeti.AbsoluteGaloisGroup K) :
    rootsOfUnityTwoEquivZMod2 K
        (@kummerPairing K (SeparableClosure K) _ _ _ 2 _
          (hasEnoughRootsOfUnity_two K) Δ hroots g (QuotientGroup.mk a)) =
      TauCeti.kummerCharacter (a : Kˣ) r hr g :=
  (kummerCharacter_eq_kummerPairingTwo hroots a hr g).symm

/-- Inverse form: recovering the `rootsOfUnity 2 K`-valued `kummerPairing` from
`TauCeti.kummerCharacter` via `(rootsOfUnityTwoEquivZMod2 K).symm`. -/
theorem kummerPairingTwo_eq_rootsOfUnityTwoEquivZMod2_symm_kummerCharacter [Invertible (2 : K)]
    {Δ : Subgroup Kˣ}
    (hroots : ∀ c ∈ Δ, ∃ x : SeparableClosure K, x ^ 2 = algebraMap K (SeparableClosure K) c)
    (a : Δ) {r : SeparableClosure K}
    (hr : r ^ 2 = algebraMap K (SeparableClosure K) ((a : Kˣ) : K))
    (g : TauCeti.AbsoluteGaloisGroup K) :
    @kummerPairing K (SeparableClosure K) _ _ _ 2 _
        (hasEnoughRootsOfUnity_two K) Δ hroots g (QuotientGroup.mk a) =
      (rootsOfUnityTwoEquivZMod2 K).symm (TauCeti.kummerCharacter (a : Kˣ) r hr g) := by
  rw [kummerCharacter_eq_kummerPairingTwo hroots a hr g, MulEquiv.symm_apply_apply]

/-- Primitive-root bridge: for any explicit primitive square root of unity `ζ : K`,
`TauCeti.kummerCharacter` agrees with `kummerPairing` built from
`primRoot_hasEnoughRootsOfUnity hζ`. -/
theorem kummerCharacter_eq_kummerPairing_of_primRoot {ζ : K} (hζ : IsPrimitiveRoot ζ 2)
    [Invertible (2 : K)] {Δ : Subgroup Kˣ}
    (hroots : ∀ c ∈ Δ, ∃ x : SeparableClosure K, x ^ 2 = algebraMap K (SeparableClosure K) c)
    (a : Δ) {r : SeparableClosure K}
    (hr : r ^ 2 = algebraMap K (SeparableClosure K) ((a : Kˣ) : K))
    (g : TauCeti.AbsoluteGaloisGroup K) :
    TauCeti.kummerCharacter (a : Kˣ) r hr g =
      rootsOfUnityTwoEquivZMod2 K
        (@kummerPairing K (SeparableClosure K) _ _ _ 2 _
          (primRoot_hasEnoughRootsOfUnity hζ) Δ hroots g (QuotientGroup.mk a)) :=
  kummerCharacter_eq_kummerPairingTwo hroots a hr g

/-- Dual-pairing compatibility: on `a ∈ Δ`, `kummerCharacterHom K a` is the composition of
`rootsOfUnityTwoEquivZMod2 K` with `kummerDualPairing hroots (QuotientGroup.mk a)`. -/
theorem kummerCharacterHom_eq_comp_kummerDualPairing [Invertible (2 : K)] {Δ : Subgroup Kˣ}
    (hroots : ∀ c ∈ Δ, ∃ x : SeparableClosure K, x ^ 2 = algebraMap K (SeparableClosure K) c)
    (a : Δ) :
    kummerCharacterHom K (a : Kˣ) =
      (rootsOfUnityTwoEquivZMod2 K).toMonoidHom.comp
        (@kummerDualPairing K (SeparableClosure K) _ _ _ 2 _
          (hasEnoughRootsOfUnity_two K) Δ hroots (QuotientGroup.mk a)) := by
  ext g
  let _ : HasEnoughRootsOfUnity K 2 := hasEnoughRootsOfUnity_two K
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, kummerDualPairing_apply,
    kummerCharacterHom_eq_kummerCharacter (a : Kˣ) (hroots a a.2).choose_spec,
    kummerCharacter_eq_kummerPairingTwo hroots a (hroots a a.2).choose_spec g]

end PairingBridge

/-! ### 5. Finite Extension Bridge and Finite Galois Factorization -/

section GaloisKummerBridge

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- **Bridge for `galoisKummerCharacter`**: for a finite extension `L / K` embedded via
`σ : L →ₐ[K] SeparableClosure K` with `2` invertible in `L`, `TauCeti.galoisKummerCharacter` on
`galoisSubgroup K L σ` agrees with the `n = 2` Pontryagin Kummer pairing over `L` transported
along `(TauCeti.galoisSubgroupEquiv K L σ).symm`. -/
theorem galoisKummerCharacter_eq_kummerPairingTwo [FiniteDimensional K L] [Invertible (2 : L)]
    (σ : L →ₐ[K] SeparableClosure K) {Δ : Subgroup Lˣ}
    (hroots : ∀ c ∈ Δ, ∃ x : SeparableClosure L, x ^ 2 = algebraMap L (SeparableClosure L) c)
    (a : Δ) {r : SeparableClosure K} (hr : r ^ 2 = σ ((a : Lˣ) : L))
    (γ : (TauCeti.galoisSubgroup K L σ).toSubgroup) :
    TauCeti.galoisKummerCharacter σ (a : Lˣ) r hr γ =
      rootsOfUnityTwoEquivZMod2 L
        (@kummerPairing L (SeparableClosure L) _ _ _ 2 _
          (hasEnoughRootsOfUnity_two L) Δ hroots
          ((TauCeti.galoisSubgroupEquiv K L σ).symm γ) (QuotientGroup.mk a)) := by
  let e := TauCeti.separableClosureRingEquiv K L σ
  have hr' : e.symm r ^ 2 = algebraMap L (SeparableClosure L) ((a : Lˣ) : L) := by
    rw [← map_pow, hr, TauCeti.separableClosureRingEquiv_symm_apply_eq_algebraMap]
  rw [← kummerCharacter_eq_kummerPairingTwo hroots a hr'
    ((TauCeti.galoisSubgroupEquiv K L σ).symm γ)]
  apply Multiplicative.toAdd.injective
  rw [TauCeti.toAdd_galoisKummerCharacter, TauCeti.toAdd_kummerCharacter]
  have key : ((TauCeti.galoisSubgroupEquiv K L σ).symm γ) (e.symm r) =
      e.symm ((γ : TauCeti.AbsoluteGaloisGroup K) r) := by
    simp [e, TauCeti.galoisSubgroupEquiv_symm_apply]
  by_cases hγ : (γ : TauCeti.AbsoluteGaloisGroup K) r = r
  · rw [TauCeti.rootSign_of_apply_eq hγ, TauCeti.rootSign_of_apply_eq (by rw [key, hγ])]
  · rw [TauCeti.rootSign_of_apply_ne hγ,
      TauCeti.rootSign_of_apply_ne (by rwa [key, e.symm.injective.ne_iff])]

/-- Bidirectional form of `galoisKummerCharacter_eq_kummerPairingTwo` evaluated on
`g : AbsoluteGaloisGroup L`. -/
theorem kummerPairingTwo_eq_galoisKummerCharacter [FiniteDimensional K L] [Invertible (2 : L)]
    (σ : L →ₐ[K] SeparableClosure K) {Δ : Subgroup Lˣ}
    (hroots : ∀ c ∈ Δ, ∃ x : SeparableClosure L, x ^ 2 = algebraMap L (SeparableClosure L) c)
    (a : Δ) {r : SeparableClosure K} (hr : r ^ 2 = σ ((a : Lˣ) : L))
    (g : TauCeti.AbsoluteGaloisGroup L) :
    rootsOfUnityTwoEquivZMod2 L
        (@kummerPairing L (SeparableClosure L) _ _ _ 2 _
          (hasEnoughRootsOfUnity_two L) Δ hroots g (QuotientGroup.mk a)) =
      TauCeti.galoisKummerCharacter σ (a : Lˣ) r hr (TauCeti.galoisSubgroupEquiv K L σ g) := by
  have h := galoisKummerCharacter_eq_kummerPairingTwo σ hroots a hr
    (TauCeti.galoisSubgroupEquiv K L σ g)
  simpa using h.symm

end GaloisKummerBridge

section NormalGaloisFactorization

variable {K : Type u} [Field K]

/-- **Factorization through a normal extension `L / K`**: if `a ∈ Δ` admits a square root `α ∈ L`
and `L / K` is normal with embedding `ι : L →ₐ[K] SeparableClosure K`, then
`TauCeti.kummerCharacter` factors through `ι.restrictNormalHom : AbsoluteGaloisGroup K →* Gal(L/K)`
and agrees with the finite-extension Kummer pairing on `Gal(L/K)`. -/
theorem kummerCharacter_eq_kummerPairingTwo_of_normal {L : Type v} [Field L] [Algebra K L]
    [Invertible (2 : K)] [Normal K L]
    (ι : L →ₐ[K] SeparableClosure K) {Δ : Subgroup Kˣ}
    (hroots : ∀ c ∈ Δ, ∃ x : L, x ^ 2 = algebraMap K L c)
    (a : Δ) {α : L} (hα : α ^ 2 = algebraMap K L ((a : Kˣ) : K))
    (g : TauCeti.AbsoluteGaloisGroup K) :
    TauCeti.kummerCharacter (a : Kˣ) (ι α) (by rw [← map_pow, hα, ι.commutes]) g =
      rootsOfUnityTwoEquivZMod2 K
        (@kummerPairing K L _ _ _ 2 _ (hasEnoughRootsOfUnity_two K) Δ hroots
          (ι.restrictNormalHom g) (QuotientGroup.mk a)) := by
  have hα0 : α ≠ 0 := by
    rintro rfl
    refine (a : Kˣ).ne_zero ((algebraMap K L).injective ?_)
    rw [map_zero, ← hα, zero_pow two_ne_zero]
  have hcomm : g (ι α) = ι (ι.restrictNormalHom g α) :=
    (AlgHom.restrictNormalHom_commutes ι g α).symm
  have hratio : algebraMap K L
      (((@kummerPairing K L _ _ _ 2 _ (hasEnoughRootsOfUnity_two K) Δ hroots
        (ι.restrictNormalHom g) (QuotientGroup.mk a) : Kˣ) : K)) =
      ι.restrictNormalHom g α / α :=
    @kummerPairing_apply_of_pow_eq K L _ _ _ 2 _ (hasEnoughRootsOfUnity_two K) Δ hroots
      (ι.restrictNormalHom g) a α hα
  apply Multiplicative.toAdd.injective
  rw [TauCeti.toAdd_kummerCharacter, toAdd_rootsOfUnityTwoEquivZMod2_apply]
  by_cases hfix : ι.restrictNormalHom g α = α
  · have hfix' : g (ι α) = ι α := by rw [hcomm, hfix]
    rw [TauCeti.rootSign_of_apply_eq hfix']
    have hone : @kummerPairing K L _ _ _ 2 _ (hasEnoughRootsOfUnity_two K) Δ hroots
        (ι.restrictNormalHom g) (QuotientGroup.mk a) = 1 :=
      (@kummerPairing_eq_one_iff K L _ _ _ 2 _ (hasEnoughRootsOfUnity_two K) Δ hroots
        (ι.restrictNormalHom g) a α hα).mpr hfix
    rw [hone, map_one, ofMul_one, map_zero]
  · have hfix' : g (ι α) ≠ ι α := by
      rw [hcomm]
      exact fun h ↦ hfix (ι.injective h)
    rw [TauCeti.rootSign_of_apply_ne hfix']
    have hneg : ι.restrictNormalHom g α = -α :=
      ((ι.restrictNormalHom g).apply_eq_or_eq_neg_of_sq_eq hα).resolve_left hfix
    have hunit : (@kummerPairing K L _ _ _ 2 _ (hasEnoughRootsOfUnity_two K) Δ hroots
        (ι.restrictNormalHom g) (QuotientGroup.mk a) : Kˣ) = -1 := by
      apply Units.ext
      apply (algebraMap K L).injective
      rw [hratio, hneg, neg_div, div_self hα0, Units.val_neg, Units.val_one, map_neg, map_one]
    rw [rootsOfUnityMapEquiv_negOne _ hunit, TauCeti.mu2EquivZMod2_apply_mu2NegOne]

end NormalGaloisFactorization

section GaloisKummerFactorization

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- **Factorization of `galoisKummerCharacter` through a normal extension `M / L`**: for a finite
extension `L / K` embedded via `σ : L →ₐ[K] SeparableClosure K` and a normal extension `M / L`
embedded via `ι : M →ₐ[L] SeparableClosure L`, `TauCeti.galoisKummerCharacter` on
`galoisSubgroup K L σ` factors through `ι.restrictNormalHom` to the `n = 2` Kummer pairing on
`Gal(M/L)`. -/
theorem galoisKummerCharacter_eq_kummerPairingTwo_of_normal {M : Type v} [Field M] [Algebra L M]
    [FiniteDimensional K L] [Invertible (2 : L)] [Normal L M]
    (σ : L →ₐ[K] SeparableClosure K) (ι : M →ₐ[L] SeparableClosure L) {Δ : Subgroup Lˣ}
    (hroots : ∀ c ∈ Δ, ∃ x : M, x ^ 2 = algebraMap L M c)
    (a : Δ) {α : M} (hα : α ^ 2 = algebraMap L M ((a : Lˣ) : L))
    (γ : (TauCeti.galoisSubgroup K L σ).toSubgroup) :
    TauCeti.galoisKummerCharacter σ (a : Lˣ) (TauCeti.separableClosureRingEquiv K L σ (ι α))
        (by
          rw [← map_pow (TauCeti.separableClosureRingEquiv K L σ), ← map_pow ι, hα, ι.commutes,
            TauCeti.separableClosureRingEquiv_algebraMap]) γ =
      rootsOfUnityTwoEquivZMod2 L
        (@kummerPairing L M _ _ _ 2 _ (hasEnoughRootsOfUnity_two L) Δ hroots
          (ι.restrictNormalHom ((TauCeti.galoisSubgroupEquiv K L σ).symm γ))
          (QuotientGroup.mk a)) := by
  have hrootsSep : ∀ c ∈ Δ, ∃ x : SeparableClosure L,
      x ^ 2 = algebraMap L (SeparableClosure L) c := fun c hc ↦ by
    obtain ⟨x, hx⟩ := hroots c hc
    exact ⟨ι x, by rw [← map_pow ι, hx, ι.commutes]⟩
  have hια : (ι α) ^ 2 = algebraMap L (SeparableClosure L) ((a : Lˣ) : L) := by
    rw [← map_pow ι, hα, ι.commutes]
  rw [galoisKummerCharacter_eq_kummerPairingTwo σ hrootsSep a _ γ,
    ← kummerCharacter_eq_kummerPairingTwo hrootsSep a hια]
  exact kummerCharacter_eq_kummerPairingTwo_of_normal ι hroots a hα
    ((TauCeti.galoisSubgroupEquiv K L σ).symm γ)

end GaloisKummerFactorization

/-! ### 6. Normal Quadratic Splitting Characterization -/

section NormalQuadraticSplitting

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

private theorem not_isSquare_val_of_not_isSquare {b : Kˣ} (hb : ¬ IsSquare b) :
    ¬ IsSquare (b : K) := by
  rintro ⟨c, hc⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact b.ne_zero hc
  exact hb ⟨Units.mk0 c hc0, Units.ext hc⟩

/-- A quadratic radical extension `L = K(α)` generated by a square root of a non-square unit has
degree `2`. -/
theorem finrank_eq_two_of_quadratic {b : Kˣ} (hb : ¬ IsSquare b) {α : L}
    (hα : α ^ 2 = algebraMap K L (b : K)) (hgen : IntermediateField.adjoin K {α} = ⊤) :
    Module.finrank K L = 2 := by
  have hdeg := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hα
    (not_isSquare_val_of_not_isSquare hb)
  have htop : Module.finrank K (⊤ : IntermediateField K L) = Module.finrank K L :=
    IntermediateField.topEquiv.toLinearEquiv.finrank_eq
  rw [hgen, htop] at hdeg
  exact hdeg

private theorem isSplittingField_of_quadratic {b : Kˣ} {α : L}
    (hα : α ^ 2 = algebraMap K L (b : K)) (hgen : IntermediateField.adjoin K {α} = ⊤) :
    Polynomial.IsSplittingField K L (X ^ 2 - C (b : K)) := by
  have hp0 : (X ^ 2 - C (b : K) : K[X]) ≠ 0 := by
    intro h
    have hcoeff := congrArg (fun q : K[X] ↦ q.coeff 2) h
    simp [Polynomial.coeff_X_pow] at hcoeff
  have hmap : Polynomial.map (algebraMap K L) (X ^ 2 - C (b : K)) =
      (X - C α) * (X - C (-α)) := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [← hα, map_pow, map_neg]
    ring
  have hsplits : Polynomial.Splits (Polynomial.map (algebraMap K L) (X ^ 2 - C (b : K))) := by
    rw [hmap]
    exact (Polynomial.Splits.X_sub_C α).mul (Polynomial.Splits.X_sub_C (-α))
  refine ⟨hsplits, ?_⟩
  have hroot : α ∈ (X ^ 2 - C (b : K)).rootSet L := by
    rw [Polynomial.mem_rootSet]
    refine ⟨hp0, ?_⟩
    simp [hα]
  have halg : IsAlgebraic K α := ⟨X ^ 2 - C (b : K), hp0, by simp [hα]⟩
  have hadj : Algebra.adjoin K {α} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg, hgen]
    rfl
  rw [eq_top_iff, ← hadj]
  exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hroot)

private theorem separable_X_sq_sub_C [Invertible (2 : K)] (b : Kˣ) :
    (X ^ 2 - C (b : K)).Separable := by
  rw [Polynomial.Separable]
  have hderiv : Polynomial.derivative (X ^ 2 - C (b : K)) = C (2 : K) * X := by
    simp [Polynomial.derivative_pow]
  rw [hderiv]
  have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
  have hb0 : (b : K) ≠ 0 := b.ne_zero
  refine ⟨-C ((b : K)⁻¹), C ((2 * (b : K))⁻¹) * X, ?_⟩
  have h1 : (2 * (b : K))⁻¹ * 2 - (b : K)⁻¹ = 0 := by
    field_simp [h2, hb0]
    ring
  have h0 : (b : K)⁻¹ * (b : K) = 1 := inv_mul_cancel₀ hb0
  calc (-C (b : K)⁻¹) * (X ^ 2 - C (b : K)) + (C (2 * (b : K))⁻¹ * X) * (C 2 * X)
      = (C ((2 * (b : K))⁻¹ * 2) - C (b : K)⁻¹) * X ^ 2 + C ((b : K)⁻¹ * (b : K)) := by
          simp only [map_mul]
          ring
    _ = C ((2 * (b : K))⁻¹ * 2 - (b : K)⁻¹) * X ^ 2 + C ((b : K)⁻¹ * (b : K)) := by
          rw [map_sub]
    _ = 1 := by rw [h1, h0, map_zero, zero_mul, zero_add, map_one]

private theorem isGalois_of_quadratic [Invertible (2 : K)] {b : Kˣ}
    {α : L} (hα : α ^ 2 = algebraMap K L (b : K))
    (hgen : IntermediateField.adjoin K {α} = ⊤) :
    Normal K L ∧ IsGalois K L := by
  have hsf : Polynomial.IsSplittingField K L (X ^ 2 - C (b : K)) :=
    isSplittingField_of_quadratic hα hgen
  have hnorm : Normal K L := Normal.of_isSplittingField (X ^ 2 - C (b : K))
  have hsep_α : IsSeparable K α :=
    (separable_X_sq_sub_C b).of_dvd (minpoly.dvd K α (by simp [hα]))
  have hsep_adj : Algebra.IsSeparable K (IntermediateField.adjoin K {α}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K L).mpr hsep_α
  let e : IntermediateField.adjoin K {α} ≃ₐ[K] L :=
    (IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv
  have hsep : Algebra.IsSeparable K L :=
    Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl K) e.toRingEquiv
      (by ext c; exact (e.commutes c).symm)
  exact ⟨hnorm, ⟨⟩⟩

/-- **Normal quadratic splitting characterization**: if `L = K(α)` with `α² = b` for a non-square
`b ∈ Kˣ` (and `2` invertible in `K`), then `L / K` is normal, Galois, a splitting field of
`X² - b`, and for any embedding `σ : L →ₐ[K] SeparableClosure K` the kernel of
`TauCeti.kummerCharacter b (σ α)` equals `TauCeti.galoisSubgroup K L σ`. -/
theorem ker_kummerCharacter_eq_galoisSubgroup_of_quadratic [Invertible (2 : K)]
    [FiniteDimensional K L] {b : Kˣ} (hb : ¬ IsSquare b) {α : L}
    (hα : α ^ 2 = algebraMap K L (b : K)) (hgen : IntermediateField.adjoin K {α} = ⊤)
    (σ : L →ₐ[K] SeparableClosure K) :
    Normal K L ∧ IsGalois K L ∧ Polynomial.IsSplittingField K L (X ^ 2 - C (b : K)) ∧
      (TauCeti.kummerCharacter b (σ α) (by rw [← map_pow, hα, σ.commutes])).ker =
        (TauCeti.galoisSubgroup K L σ).toSubgroup := by
  have hsf := isSplittingField_of_quadratic hα hgen
  obtain ⟨hnorm, hgal⟩ := isGalois_of_quadratic hα hgen
  have hdeg : Module.finrank K L = 2 := finrank_eq_two_of_quadratic hb hα hgen
  have hα_not_mem : α ∉ Set.range (algebraMap K L) := by
    rintro ⟨c, hc⟩
    apply not_isSquare_val_of_not_isSquare hb
    refine ⟨c, (algebraMap K L).injective ?_⟩
    rw [map_mul, hc, ← sq, hα]
  refine ⟨hnorm, hgal, hsf, ?_⟩
  ext g
  rw [MonoidHom.mem_ker]
  have hmem := TauCeti.mem_galoisSubgroup_iff_apply_eq_of_finrank_eq_two K L σ hdeg hα_not_mem
    (g := g)
  constructor
  · intro hg
    have hadd := congrArg Multiplicative.toAdd hg
    rw [TauCeti.toAdd_kummerCharacter, toAdd_one, TauCeti.rootSign_eq_zero_iff] at hadd
    exact hmem.mpr hadd
  · intro hg
    apply Multiplicative.toAdd.injective
    rw [TauCeti.toAdd_kummerCharacter, toAdd_one, TauCeti.rootSign_eq_zero_iff]
    exact hmem.mp hg

/-- For a quadratic extension `L = K(α)` with `α² = b`, `TauCeti.kummerCharacter b (σ α)` equals
the index-two character of `TauCeti.galoisSubgroup K L σ`. -/
theorem kummerCharacter_eq_indexTwoCharacter_of_quadratic
    [FiniteDimensional K L] {b : Kˣ} (hb : ¬ IsSquare b) {α : L}
    (hα : α ^ 2 = algebraMap K L (b : K)) (hgen : IntermediateField.adjoin K {α} = ⊤)
    (σ : L →ₐ[K] SeparableClosure K) :
    let hU : (TauCeti.galoisSubgroup K L σ).toSubgroup.index = 2 :=
      (TauCeti.galoisSubgroup_index K L σ).trans (finrank_eq_two_of_quadratic hb hα hgen)
    TauCeti.kummerCharacter b (σ α) (by rw [← map_pow, hα, σ.commutes]) =
      (TauCeti.galoisSubgroup K L σ).toSubgroup.indexTwoCharacter hU := by
  intro hU
  have hα_not_mem : α ∉ Set.range (algebraMap K L) := by
    rintro ⟨c, hc⟩
    apply not_isSquare_val_of_not_isSquare hb
    refine ⟨c, (algebraMap K L).injective ?_⟩
    rw [map_mul, hc, ← sq, hα]
  ext g
  rw [TauCeti.toAdd_kummerCharacter,
    TauCeti.toAdd_indexTwoCharacter_galoisSubgroup_eq_rootSign σ hU hα_not_mem g]

/-- Every element of `Subgroup.zpowers b` admits a square root in `L` whenever `α² = b` in `L`. -/
theorem exists_sq_mem_zpowers {b : Kˣ} {α : L} (hα : α ^ 2 = algebraMap K L (b : K)) :
    ∀ c ∈ Subgroup.zpowers b, ∃ x : L, x ^ 2 = algebraMap K L (c : K) := by
  intro c hc
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
  refine ⟨α ^ k, ?_⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hα, Units.val_zpow_eq_zpow_val,
    map_zpow₀]

/-- **Galois group isomorphism for a quadratic radical extension via the Kummer pairing**:
if `L = K(α)` with `α² = b` for a non-square `b ∈ Kˣ` (and `2` invertible in `K`), then
`Gal(L/K) ≃* Multiplicative (ZMod 2)` via `rootsOfUnityTwoEquivZMod2 K` composed with
`PaperLib.FieldTheory.KummerKrullRadical.kummerPairing`. -/
noncomputable def galoisGroupMulEquivZMod2OfQuadratic [Invertible (2 : K)] {b : Kˣ}
    (hb : ¬ IsSquare b) {α : L} (hα : α ^ 2 = algebraMap K L (b : K))
    (hgen : IntermediateField.adjoin K {α} = ⊤) :
    Gal(L/K) ≃* Multiplicative (ZMod 2) := by
  let _ : HasEnoughRootsOfUnity K 2 := hasEnoughRootsOfUnity_two K
  let hroots := exists_sq_mem_zpowers hα
  let φ : Gal(L/K) →* Multiplicative (ZMod 2) :=
    { toFun := fun τ ↦
        rootsOfUnityTwoEquivZMod2 K
          (kummerPairing hroots τ (QuotientGroup.mk ⟨b, Subgroup.mem_zpowers b⟩))
      map_one' := by
        rw [kummerPairing_one_left, map_one]
      map_mul' := fun τ₁ τ₂ ↦ by
        rw [kummerPairing_mul_left, map_mul] }
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro τ₁ τ₂ hEq
    have hker : φ (τ₁⁻¹ * τ₂) = 1 := by
      rw [map_mul, map_inv, hEq, inv_mul_cancel]
    have hpair : kummerPairing hroots (τ₁⁻¹ * τ₂) (QuotientGroup.mk ⟨b, Subgroup.mem_zpowers b⟩) =
        1 :=
      (rootsOfUnityTwoEquivZMod2_eq_one_iff _).mp hker
    have hfix : (τ₁⁻¹ * τ₂) α = α :=
      (kummerPairing_eq_one_iff hroots (τ₁⁻¹ * τ₂) hα).mp hpair
    have hpow : ∀ k : ℤ, ((τ₁⁻¹ * τ₂) ^ k) α = α := by
      intro k
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [zpow_add_one]
        change ((τ₁⁻¹ * τ₂) ^ (n : ℤ)) ((τ₁⁻¹ * τ₂) α) = α
        rw [hfix, ih]
      | pred n ih =>
        rw [zpow_sub_one]
        have hinv : (τ₁⁻¹ * τ₂)⁻¹ α = α := by
          calc (τ₁⁻¹ * τ₂)⁻¹ α = (τ₁⁻¹ * τ₂)⁻¹ ((τ₁⁻¹ * τ₂) α) := by rw [hfix]
            _ = α := by simp
        change ((τ₁⁻¹ * τ₂) ^ (-(n : ℤ))) ((τ₁⁻¹ * τ₂)⁻¹ α) = α
        rw [hinv, ih]
    have heq_one : τ₁⁻¹ * τ₂ = 1 := by
      ext x
      have hx : x ∈ IntermediateField.adjoin K {α} := by
        rw [hgen]
        trivial
      have hfix_sub : IntermediateField.adjoin K {α} ≤
          IntermediateField.fixedField (Subgroup.zpowers (τ₁⁻¹ * τ₂)) := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ rfl
        rintro ⟨g, hg⟩
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        exact hpow k
      exact hfix_sub hx ⟨τ₁⁻¹ * τ₂, Subgroup.mem_zpowers _⟩
    exact inv_mul_eq_one.mp heq_one
  · intro z
    have hZ : Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 1 := by
      have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact this (Multiplicative.toAdd z)
    rcases hZ with h0 | h1
    · refine ⟨1, ?_⟩
      apply Multiplicative.toAdd.injective
      rw [map_one, toAdd_one, h0]
    · have hdeg := finrank_eq_two_of_quadratic hb hα hgen
      obtain ⟨τ, hτ⟩ := TauCeti.exists_algEquiv_apply_eq_neg_of_sq_eq hdeg hgen hα
      refine ⟨τ, ?_⟩
      have hα0 : α ≠ 0 := by
        rintro rfl
        refine b.ne_zero ((algebraMap K L).injective ?_)
        rw [map_zero, ← hα, zero_pow two_ne_zero]
      have h2L : (2 : L) ≠ 0 := by
        have h2K : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
        simpa [map_ofNat] using (algebraMap K L).injective.ne h2K
      have hne : τ α ≠ α := by
        rw [hτ]
        intro hneg
        have : (2 : L) * α = 0 := by
          calc (2 : L) * α = α + α := two_mul α
            _ = -α + α := congrArg (· + α) hneg.symm
            _ = 0 := neg_add_cancel α
        exact (mul_eq_zero.mp this).elim h2L hα0
      have hpair_ne :
          kummerPairing hroots τ (QuotientGroup.mk ⟨b, Subgroup.mem_zpowers b⟩) ≠ 1 := by
        intro hpair1
        exact hne ((kummerPairing_eq_one_iff hroots τ hα).mp hpair1)
      have hφ_ne : φ τ ≠ 1 := fun h ↦ hpair_ne ((rootsOfUnityTwoEquivZMod2_eq_one_iff _).mp h)
      have hφ_add : Multiplicative.toAdd (φ τ) = 1 := by
        have hZ' : Multiplicative.toAdd (φ τ) = 0 ∨ Multiplicative.toAdd (φ τ) = 1 := by
          have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
          exact this (Multiplicative.toAdd (φ τ))
        exact hZ'.resolve_left fun h0' ↦ hφ_ne (Multiplicative.toAdd.injective (by simpa using h0'))
      exact Multiplicative.toAdd.injective (hφ_add.trans h1.symm)

/-- Explicit evaluation formula for `galoisGroupMulEquivZMod2OfQuadratic` in terms of
`kummerPairing`. -/
@[simp]
theorem galoisGroupMulEquivZMod2OfQuadratic_apply [Invertible (2 : K)] {b : Kˣ}
    (hb : ¬ IsSquare b) {α : L} (hα : α ^ 2 = algebraMap K L (b : K))
    (hgen : IntermediateField.adjoin K {α} = ⊤) (τ : Gal(L/K)) :
    galoisGroupMulEquivZMod2OfQuadratic hb hα hgen τ =
      rootsOfUnityTwoEquivZMod2 K
        (@kummerPairing K L _ _ _ 2 _ (hasEnoughRootsOfUnity_two K) (Subgroup.zpowers b)
          (exists_sq_mem_zpowers hα) τ (QuotientGroup.mk ⟨b, Subgroup.mem_zpowers b⟩)) := by
  rfl

end NormalQuadraticSplitting

/-! ### 7. Non-Vacuity and Sharpness Witnesses over `ℚ` -/

section RationalWitness

/-- **Non-vacuity and negative sharpness witnesses over `ℚ`**:
1. Positive witness: `u2 = 2 ∈ ℚˣ` is not a square, its quadratic Kummer character
   `kummerCharacterHom ℚ u2` is nontrivial and agrees with the `n = 2` Pontryagin Kummer pairing
   (evaluating to `Multiplicative.ofAdd 1` on some `g ∈ AbsoluteGaloisGroup ℚ`), and `ℚ(√2) / ℚ`
   is normal, Galois, a splitting field of `X² - 2`, with `Gal(ℚ(√2)/ℚ) ≃* Multiplicative (ZMod 2)`
   and `galoisKummerCharacter_eq_kummerPairingTwo` evaluating nontrivially.
2. Negative sharpness witness: `u4 = 4 ∈ ℚˣ` lies in `Subgroup.square ℚˣ` and therefore in
   `(kummerCharacterHom ℚ).ker` with trivial Kummer character. -/
theorem mu2_kummerCharacter_pontryagin_witness_rat :
    let u2 : ℚˣ := Units.mk0 2 (by norm_num)
    let u4 : ℚˣ := Units.mk0 4 (by norm_num)
    u2 ∉ Subgroup.square ℚˣ ∧
    kummerCharacterHom ℚ u2 ≠ 1 ∧
    (∃ (r2 : SeparableClosure ℚ) (hr2 : r2 ^ 2 = algebraMap ℚ (SeparableClosure ℚ) (u2 : ℚ))
      (g : TauCeti.AbsoluteGaloisGroup ℚ),
      let Δ : Subgroup ℚˣ := Subgroup.zpowers u2
      let hroots : ∀ c ∈ Δ, ∃ x : SeparableClosure ℚ,
          x ^ 2 = algebraMap ℚ (SeparableClosure ℚ) c := exists_sq_mem_zpowers hr2
      kummerCharacterHom ℚ u2 g = Multiplicative.ofAdd (1 : ZMod 2) ∧
      TauCeti.kummerCharacter u2 r2 hr2 g =
        rootsOfUnityTwoEquivZMod2 ℚ
          (@kummerPairing ℚ (SeparableClosure ℚ) _ _ _ 2 _ (hasEnoughRootsOfUnity_two ℚ) Δ hroots
            g (QuotientGroup.mk ⟨u2, Subgroup.mem_zpowers u2⟩)) ∧
      let σ : ℚ →ₐ[ℚ] SeparableClosure ℚ := Algebra.ofId ℚ (SeparableClosure ℚ)
      ∃ γ : (TauCeti.galoisSubgroup ℚ ℚ σ).toSubgroup,
        TauCeti.galoisKummerCharacter σ u2 r2 (by simpa [σ] using hr2) γ =
          rootsOfUnityTwoEquivZMod2 ℚ
            (@kummerPairing ℚ (SeparableClosure ℚ) _ _ _ 2 _ (hasEnoughRootsOfUnity_two ℚ) Δ hroots
              ((TauCeti.galoisSubgroupEquiv ℚ ℚ σ).symm γ)
              (QuotientGroup.mk ⟨u2, Subgroup.mem_zpowers u2⟩)) ∧
        TauCeti.galoisKummerCharacter σ u2 r2 (by simpa [σ] using hr2) γ =
          Multiplicative.ofAdd (1 : ZMod 2)) ∧
    (∃ (L : IntermediateField ℚ (SeparableClosure ℚ)),
      Normal ℚ L ∧ IsGalois ℚ L ∧
      Polynomial.IsSplittingField ℚ L (X ^ 2 - C (2 : ℚ)) ∧
      Nonempty (Gal(L/ℚ) ≃* Multiplicative (ZMod 2))) ∧
    u4 ∈ Subgroup.square ℚˣ ∧
    u4 ∈ (kummerCharacterHom ℚ).ker ∧
    kummerCharacterHom ℚ u4 = 1 := by
  intro u2 u4
  have hu2_not_sq_rat : ¬ IsSquare (2 : ℚ) := by norm_num
  have hu2_not_sq : ¬ IsSquare u2 := by
    rintro ⟨c, hc⟩
    exact hu2_not_sq_rat ⟨(c : ℚ), by simpa [u2] using congrArg Units.val hc⟩
  have hu2_not_mem : u2 ∉ Subgroup.square ℚˣ := by
    rintro ⟨c, hc⟩
    exact hu2_not_sq ⟨c, hc⟩
  have hker_ne : kummerCharacterHom ℚ u2 ≠ 1 := by
    intro h
    have : u2 ∈ (kummerCharacterHom ℚ).ker := MonoidHom.mem_ker.mpr h
    rw [kummerCharacter_kernel_eq_squares] at this
    exact hu2_not_mem this
  obtain ⟨r2, hr2⟩ := exists_sq_eq_algebraMap_separableClosure u2
  have hchar_ne : TauCeti.kummerCharacter u2 r2 hr2 ≠ 1 := by
    rwa [← kummerCharacterHom_eq_kummerCharacter u2 hr2]
  have hex_g : ∃ g : TauCeti.AbsoluteGaloisGroup ℚ,
      TauCeti.kummerCharacter u2 r2 hr2 g = Multiplicative.ofAdd (1 : ZMod 2) := by
    by_contra hall
    push Not at hall
    apply hchar_ne
    ext g
    have hZ : Multiplicative.toAdd (TauCeti.kummerCharacter u2 r2 hr2 g) = 0 ∨
        Multiplicative.toAdd (TauCeti.kummerCharacter u2 r2 hr2 g) = 1 := by
      have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact this _
    rcases hZ with h0 | h1
    · simpa using h0
    · exfalso
      exact hall g (Multiplicative.toAdd.injective (by simpa using h1))
  obtain ⟨g, hg⟩ := hex_g
  let L : IntermediateField ℚ (SeparableClosure ℚ) := IntermediateField.adjoin ℚ {r2}
  let α : L := ⟨r2, IntermediateField.subset_adjoin ℚ {r2} (Set.mem_singleton r2)⟩
  have hα : α ^ 2 = algebraMap ℚ L (u2 : ℚ) := Subtype.ext hr2
  have hgen : IntermediateField.adjoin ℚ {α} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : (x : SeparableClosure ℚ) ∈ IntermediateField.adjoin ℚ {r2} := x.2
    have hle : IntermediateField.adjoin ℚ {r2} ≤
        (IntermediateField.adjoin ℚ {α}).map L.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact ⟨α, IntermediateField.subset_adjoin ℚ {α} (Set.mem_singleton α), rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle hx
    have hxy : y = x := Subtype.ext hyx
    rwa [← hxy]
  have hsf := isSplittingField_of_quadratic hα hgen
  obtain ⟨hnorm, hgal⟩ := isGalois_of_quadratic hα hgen
  have hu4_mem : u4 ∈ Subgroup.square ℚˣ := by
    refine ⟨u2, Units.ext ?_⟩
    norm_num [u2, u4]
  have hu4_ker : u4 ∈ (kummerCharacterHom ℚ).ker := by
    rwa [kummerCharacter_kernel_eq_squares]
  refine ⟨hu2_not_mem, hker_ne, ?_, ?_, hu4_mem, hu4_ker, MonoidHom.mem_ker.mp hu4_ker⟩
  · refine ⟨r2, hr2, g, ?_, ?_, ?_⟩
    · rw [kummerCharacterHom_eq_kummerCharacter u2 hr2]
      exact hg
    · exact kummerCharacter_eq_kummerPairingTwo (exists_sq_mem_zpowers hr2)
        ⟨u2, Subgroup.mem_zpowers u2⟩ hr2 g
    · let σ : ℚ →ₐ[ℚ] SeparableClosure ℚ := Algebra.ofId ℚ (SeparableClosure ℚ)
      let γ : (TauCeti.galoisSubgroup ℚ ℚ σ).toSubgroup :=
        ⟨g, (TauCeti.mem_galoisSubgroup_iff ℚ ℚ σ).mpr fun q ↦ g.commutes q⟩
      have hr2' : r2 ^ 2 = σ (u2 : ℚ) := by simpa [σ] using hr2
      refine ⟨γ, ?_, ?_⟩
      · exact galoisKummerCharacter_eq_kummerPairingTwo σ (exists_sq_mem_zpowers hr2)
          ⟨u2, Subgroup.mem_zpowers u2⟩ hr2' γ
      · apply Multiplicative.toAdd.injective
        rw [TauCeti.toAdd_galoisKummerCharacter, toAdd_ofAdd]
        have hg' := congrArg Multiplicative.toAdd hg
        simpa [TauCeti.toAdd_kummerCharacter] using hg'
  · exact ⟨L, hnorm, hgal, hsf, ⟨galoisGroupMulEquivZMod2OfQuadratic hu2_not_sq hα hgen⟩⟩

end RationalWitness

end PaperLib.FieldTheory.MuTwoPontryaginKummerInterop
