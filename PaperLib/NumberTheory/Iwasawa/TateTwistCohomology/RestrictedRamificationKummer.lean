/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.KummerRamification
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Restricted $S$-Ramified Kummer Sequences and $p$-Class Group Duality

Building on `PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.KummerRamification`, this module
develops the cyclotomic roots-of-unity twists and Pontryagin–Tate duality on `p^n`-torsion
`S`-class groups over fields containing a primitive `p^n`-th root of unity, followed by explicit
computations over `(ℤ, ℚ)` and sharpness counterexamples in both the ramification locus `S` and
oddness of the prime `p`, following Coates–Lichtenbaum (1973, §§2–3), Neukirch–Schmidt–Wingberg
(*Cohomology of Number Fields*, 2nd ed., Ch. VIII, §3), and Washington (*Introduction to Cyclotomic
Fields*, 2nd ed., Ch. 13), proved unconditionally under standard Lean axioms.

## Main declarations

* `Iwasawa.RestrictedRamificationKummer.muTwist`,
  `Iwasawa.RestrictedRamificationKummer.muTwistMap`,
  `Iwasawa.RestrictedRamificationKummer.muTensorSq`,
  `Iwasawa.RestrictedRamificationKummer.muDual`,
  `Iwasawa.RestrictedRamificationKummer.muSqDual`,
  `Iwasawa.RestrictedRamificationKummer.muDualTwistToSqDual`,
  `Iwasawa.RestrictedRamificationKummer.muSqDoubleDualEval`: roots-of-unity twists `M(1)_{E, m}`,
  the biquadratic line `μ_m(E)^{⊗ 2}`, `μ_m`- and `μ_m^{⊗ 2}`-valued Pontryagin–Tate duals, and
  canonical generator-independent contraction and bidual evaluation maps.
* `Iwasawa.RestrictedRamificationKummer.natCast_ne_zero_of_isPrimitiveRoot`,
  `Iwasawa.RestrictedRamificationKummer.zmodLinearEquivRootsOfUnity`,
  `Iwasawa.RestrictedRamificationKummer.zmodLinearEquivMuTensorSq`,
  `Iwasawa.RestrictedRamificationKummer.muTwistCoordEquiv`,
  `Iwasawa.RestrictedRamificationKummer.twistedKummer_shortExact`,
  `Iwasawa.RestrictedRamificationKummer.twistedSelmerEquivUnramifiedKummerH1`: coordinate
  trivializations and the twisted Kummer short exact sequence over cyclotomic extensions.
* `Iwasawa.RestrictedRamificationKummer.muTwistSqDualEquivMuDual`,
  `Iwasawa.RestrictedRamificationKummer.muDualTwistEquivSqDual`,
  `Iwasawa.RestrictedRamificationKummer.sClassTorsionDualTwistEquivSqDual`,
  `Iwasawa.RestrictedRamificationKummer.dualRestrictedKummer_shortExact`,
  `Iwasawa.RestrictedRamificationKummer.sClassTorsionBidualEquiv`,
  `Iwasawa.RestrictedRamificationKummer.natCard_sClassTorsionSqDual`: generator-independent
  Tensor–Hom twist cancellation, dual-twist identification, exact Pontryagin–Tate dual Kummer
  sequence, and biduality on `Cl_{S_E}(𝓞 E)[m]`.
* `Iwasawa.RestrictedRamificationKummer.ratPrimeHeightOne`,
  `Iwasawa.RestrictedRamificationKummer.ratSelmerEquivSUnitPowerQuotient`,
  `Iwasawa.RestrictedRamificationKummer.ratIntegerAwayRingEquiv`,
  `Iwasawa.RestrictedRamificationKummer.ratSelmerPrimeEquivAwayPowerQuotient`,
  `Iwasawa.RestrictedRamificationKummer.ratSelmerEmpty_subsingleton_of_odd`,
  `Iwasawa.RestrictedRamificationKummer.ratSelmerAwayEquivZModPow`,
  `Iwasawa.RestrictedRamificationKummer.ratSelmer_sharpness_odd_primePow`,
  `Iwasawa.RestrictedRamificationKummer.ratSelmer_sharpness_two`: explicit rational computation
  `Sel_{p^n}(ℚ, {(p)}) ≃* ℤ[1/p]ˣ / (ℤ[1/p]ˣ)^{p^n} ≃* ZMod (p^n)` and sharpness counterexamples.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open PaperLib.Iwasawa.KummerRamification
open scoped TensorProduct nonZeroDivisors

namespace PaperLib.Iwasawa.RestrictedRamificationKummer

attribute [local instance]
  KummerRamification.moduleZModSClassGroupTorsion
  KummerRamification.moduleZModSUnitPowerQuotient
  KummerRamification.moduleZModSelmerGroup
  KummerRamification.moduleZModUnramifiedKummerH1Subgroup
  KummerRamification.finite_sClassGroup_numberField
  KummerRamification.finite_sClassGroupTorsion_numberField

/-! ### 1. Twisted Kummer Sequences & `p`-Class Group Duality on Cyclotomic Layers -/

section CyclotomicTwistAndDuality

/-- First roots-of-unity twist `M(1)_{E, m} := M ⊗[ZMod m] Additive (rootsOfUnity m E)` of a
`ZMod m`-module `M` over a field `E`. -/
abbrev muTwist (E : Type*) [Field E] (m : ℕ) (M : Type*) [AddCommGroup M] [Module (ZMod m) M] :
    Type _ :=
  M ⊗[ZMod m] Additive (rootsOfUnity m E)

/-- Functorial action of `muTwist E m` on a `ZMod m`-linear map `f : M →ₗ[ZMod m] N`. -/
@[expose] noncomputable def muTwistMap (E : Type*) [Field E] (m : ℕ) {M N : Type*} [AddCommGroup M]
    [Module (ZMod m) M] [AddCommGroup N] [Module (ZMod m) N] (f : M →ₗ[ZMod m] N) :
    muTwist E m M →ₗ[ZMod m] muTwist E m N :=
  LinearMap.rTensor (Additive (rootsOfUnity m E)) f

/-- Evaluation of `muTwistMap` on pure tensors `x ⊗ₜ ξ`. -/
@[simp]
theorem muTwistMap_tmul (E : Type*) [Field E] (m : ℕ) {M N : Type*} [AddCommGroup M]
    [Module (ZMod m) M] [AddCommGroup N] [Module (ZMod m) N] (f : M →ₗ[ZMod m] N) (x : M)
    (ξ : Additive (rootsOfUnity m E)) :
    muTwistMap E m f (x ⊗ₜ[ZMod m] ξ) = f x ⊗ₜ[ZMod m] ξ :=
  rfl

/-- Biquadratic roots-of-unity line `μ_m(E)^{⊗ 2} := μ_m(E) ⊗[ZMod m] μ_m(E)`. -/
abbrev muTensorSq (E : Type*) [Field E] (m : ℕ) : Type _ :=
  Additive (rootsOfUnity m E) ⊗[ZMod m] Additive (rootsOfUnity m E)

/-- The `μ_m(E)`-valued Kummer–Pontryagin dual `Hom_{ZMod m}(M, μ_m(E))`. -/
abbrev muDual (E : Type*) [Field E] (m : ℕ) (M : Type*) [AddCommGroup M] [Module (ZMod m) M] :
    Type _ :=
  M →ₗ[ZMod m] Additive (rootsOfUnity m E)

/-- The `μ_m(E)^{⊗ 2}`-valued Pontryagin–Tate dual `Hom_{ZMod m}(M, μ_m(E)^{⊗ 2})`. -/
abbrev muSqDual (E : Type*) [Field E] (m : ℕ) (M : Type*) [AddCommGroup M] [Module (ZMod m) M] :
    Type _ :=
  M →ₗ[ZMod m] muTensorSq E m

/-- Contravariant functoriality of `muSqDual E m` along `f : M →ₗ[ZMod m] N`. -/
@[expose] noncomputable def muSqDualMap (E : Type*) [Field E] (m : ℕ) {M N : Type*} [AddCommGroup M]
    [Module (ZMod m) M] [AddCommGroup N] [Module (ZMod m) N] (f : M →ₗ[ZMod m] N) :
    muSqDual E m N →ₗ[ZMod m] muSqDual E m M :=
  LinearMap.llcomp (ZMod m) M N (muTensorSq E m) |>.flip f

/-- Evaluation of `muSqDualMap` on `ψ : muSqDual E m N` and `x : M`. -/
@[simp]
theorem muSqDualMap_apply (E : Type*) [Field E] (m : ℕ) {M N : Type*} [AddCommGroup M]
    [Module (ZMod m) M] [AddCommGroup N] [Module (ZMod m) N] (f : M →ₗ[ZMod m] N)
    (ψ : muSqDual E m N) (x : M) :
    muSqDualMap E m f ψ x = ψ (f x) :=
  rfl

/-- Canonical generator-independent contraction homomorphism
`Hom(M, μ_m(E)) ⊗[ZMod m] μ_m(E) →ₗ[ZMod m] Hom(M, μ_m(E)^{⊗ 2})`, sending `φ ⊗ₜ ξ` to
`x ↦ φ(x) ⊗ₜ ξ`. -/
@[expose]
noncomputable def muDualTwistToSqDual (E : Type*) [Field E] (m : ℕ) (M : Type*) [AddCommGroup M]
    [Module (ZMod m) M] :
    muTwist E m (muDual E m M) →ₗ[ZMod m] muSqDual E m M :=
  TensorProduct.lift
    { toFun := fun φ ↦
        { toFun := fun ξ ↦ (TensorProduct.mk (ZMod m) (Additive (rootsOfUnity m E))
            (Additive (rootsOfUnity m E))).flip ξ |>.comp φ
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun _ _ ↦ by ext; simp }
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp [TensorProduct.smul_tmul'] }

/-- Evaluation of `muDualTwistToSqDual` on a pure tensor `φ ⊗ₜ ξ`. -/
@[simp]
theorem muDualTwistToSqDual_tmul_apply (E : Type*) [Field E] (m : ℕ) (M : Type*) [AddCommGroup M]
    [Module (ZMod m) M] (φ : muDual E m M) (ξ : Additive (rootsOfUnity m E)) (x : M) :
    muDualTwistToSqDual E m M (φ ⊗ₜ[ZMod m] ξ) x = φ x ⊗ₜ[ZMod m] ξ :=
  rfl

/-- Canonical generator-independent bidual evaluation homomorphism
`M →ₗ[ZMod m] Hom(Hom(M, μ_m(E)^{⊗ 2}), μ_m(E)^{⊗ 2})`, sending `x` to `ψ ↦ ψ(x)`. -/
@[expose]
noncomputable def muSqDoubleDualEval (E : Type*) [Field E] (m : ℕ) (M : Type*) [AddCommGroup M]
    [Module (ZMod m) M] :
    M →ₗ[ZMod m] muSqDual E m (muSqDual E m M) where
  toFun x :=
    { toFun := fun ψ ↦ ψ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_add' x y := by ext ψ; exact map_add ψ x y
  map_smul' c x := by ext ψ; exact map_smul ψ c x

/-- Evaluation of `muSqDoubleDualEval` on `x : M` and `ψ : muSqDual E m M`. -/
@[simp]
theorem muSqDoubleDualEval_apply (E : Type*) [Field E] (m : ℕ) (M : Type*) [AddCommGroup M]
    [Module (ZMod m) M] (x : M) (ψ : muSqDual E m M) :
    muSqDoubleDualEval E m M x ψ = ψ x :=
  rfl

/-- Canonical generator-independent `ZMod m`-linear map
`μ_m(E) →ₗ[ZMod m] Hom(μ_m(E), μ_m(E)^{⊗ 2})` sending `ξ` to `η ↦ ξ ⊗ₜ η`. -/
@[expose] noncomputable def muToHomMuTensorSq (E : Type*) [Field E] (m : ℕ) :
    Additive (rootsOfUnity m E) →ₗ[ZMod m]
      (Additive (rootsOfUnity m E) →ₗ[ZMod m] muTensorSq E m) :=
  TensorProduct.mk (ZMod m) (Additive (rootsOfUnity m E)) (Additive (rootsOfUnity m E))

section WithPrimitiveRoot

variable {E : Type*} [Field E] {m : ℕ} [NeZero m]

/-- If a field `E` contains a primitive `m`-th root of unity (`m ≥ 1`), then `(m : E) ≠ 0`, and
`G_E` acts trivially on `μ_m(E^sep)`. -/
theorem natCast_ne_zero_of_isPrimitiveRoot {ζ : E} (hζ : IsPrimitiveRoot ζ m) :
    (m : E) ≠ 0 ∧
      ∀ (g : TauCeti.AbsoluteGaloisGroup E) (ξ : TauCeti.KummerCoeff E m), g • ξ = ξ := by
  have : NeZero (m : E) := hζ.neZero'
  exact ⟨NeZero.ne (m : E), TauCeti.smul_kummerCoeff_eq_self hζ⟩

/-- Coordinate `ZMod m`-linear isomorphism `ZMod m ≃ₗ[ZMod m] Additive (rootsOfUnity m E)`
associated to a primitive `m`-th root of unity `ζ ∈ E`. -/
@[expose] noncomputable def zmodLinearEquivRootsOfUnity {ζ : E} (hζ : IsPrimitiveRoot ζ m) :
    ZMod m ≃ₗ[ZMod m] Additive (rootsOfUnity m E) :=
  let hζu : IsPrimitiveRoot (hζ.isUnit (NeZero.ne m)).unit m :=
    IsPrimitiveRoot.coe_units_iff.mp (by simpa using hζ)
  { hζu.zmodEquivRootsOfUnity with
    map_smul' := ZMod.map_smul hζu.zmodEquivRootsOfUnity }

/-- Coordinate `ZMod m`-linear isomorphism `ZMod m ≃ₗ[ZMod m] μ_m(E)^{⊗ 2}` sending `1` to
`ζ ⊗ₜ ζ`. -/
@[expose] noncomputable def zmodLinearEquivMuTensorSq {ζ : E} (hζ : IsPrimitiveRoot ζ m) :
    ZMod m ≃ₗ[ZMod m] muTensorSq E m :=
  (TensorProduct.lid (ZMod m) (ZMod m)).symm.trans
    (TensorProduct.congr (zmodLinearEquivRootsOfUnity hζ) (zmodLinearEquivRootsOfUnity hζ))

/-- Natural coordinate `ZMod m`-linear isomorphism `M ≃ₗ[ZMod m] M(1)_{E, m}` induced by a
primitive `m`-th root of unity `ζ ∈ E`. -/
@[expose] noncomputable def muTwistCoordEquiv {ζ : E} (hζ : IsPrimitiveRoot ζ m) (M : Type*)
    [AddCommGroup M] [Module (ZMod m) M] :
    M ≃ₗ[ZMod m] muTwist E m M :=
  (TensorProduct.rid (ZMod m) M).symm.trans
    (TensorProduct.congr (LinearEquiv.refl (ZMod m) M) (zmodLinearEquivRootsOfUnity hζ))

/-- Naturality of `muTwistCoordEquiv` with respect to any `ZMod m`-linear map `f : M →ₗ N`. -/
theorem muTwistMap_muTwistCoordEquiv {ζ : E} (hζ : IsPrimitiveRoot ζ m) {M N : Type*}
    [AddCommGroup M] [Module (ZMod m) M] [AddCommGroup N] [Module (ZMod m) N]
    (f : M →ₗ[ZMod m] N) (x : M) :
    muTwistMap E m f (muTwistCoordEquiv hζ M x) = muTwistCoordEquiv hζ N (f x) := by
  simp [muTwistCoordEquiv, muTwistMap]

/-- When `E` contains a primitive `m`-th root of unity, `muToHomMuTensorSq E m` is bijective. -/
theorem bijective_muToHomMuTensorSq {ζ : E} (hζ : IsPrimitiveRoot ζ m) :
    Function.Bijective (muToHomMuTensorSq E m) := by
  let e₁ := zmodLinearEquivRootsOfUnity hζ
  let eComp : Additive (rootsOfUnity m E) ≃ₗ[ZMod m]
      (Additive (rootsOfUnity m E) →ₗ[ZMod m] muTensorSq E m) :=
    (LinearMap.ringLmapEquivSelf (ZMod m) (ZMod m) (Additive (rootsOfUnity m E))).symm.trans
      ((LinearEquiv.arrowCongr e₁ (LinearEquiv.refl (ZMod m) _)).trans
        (LinearEquiv.congrRight (muTwistCoordEquiv hζ (Additive (rootsOfUnity m E)))))
  have heq : muToHomMuTensorSq E m = eComp.toLinearMap := by
    ext ξ η
    have hη : (e₁.symm η) • e₁ 1 = η := by
      rw [← map_smul, smul_eq_mul, mul_one, e₁.apply_symm_apply]
    change ξ ⊗ₜ[ZMod m] η = (e₁.symm η • ξ) ⊗ₜ[ZMod m] e₁ 1
    rw [TensorProduct.smul_tmul, hη]
  rw [heq]
  exact eComp.bijective

/-- Canonical generator-independent `ZMod m`-linear isomorphism
`μ_m(E) ≃ₗ[ZMod m] Hom(μ_m(E), μ_m(E)^{⊗ 2})`. -/
@[expose] noncomputable def muLinearEquivHomMuTensorSq {ζ : E} (hζ : IsPrimitiveRoot ζ m) :
    Additive (rootsOfUnity m E) ≃ₗ[ZMod m]
      (Additive (rootsOfUnity m E) →ₗ[ZMod m] muTensorSq E m) :=
  LinearEquiv.ofBijective (muToHomMuTensorSq E m) (bijective_muToHomMuTensorSq hζ)

/-- **Canonical Tensor–Hom twist cancellation** (`\Phi_{E, m, M}`): generator-independent
`ZMod m`-linear isomorphism `Hom(M(1)_{E, m}, μ_m(E)^{⊗ 2}) ≃ₗ[ZMod m] Hom(M, μ_m(E))`. -/
@[expose] noncomputable def muTwistSqDualEquivMuDual {ζ : E} (hζ : IsPrimitiveRoot ζ m) (M : Type*)
    [AddCommGroup M] [Module (ZMod m) M] :
    muSqDual E m (muTwist E m M) ≃ₗ[ZMod m] muDual E m M :=
  (TensorProduct.lift.equiv (RingHom.id (ZMod m)) M (Additive (rootsOfUnity m E))
    (muTensorSq E m)).symm.trans (LinearEquiv.congrRight (muLinearEquivHomMuTensorSq hζ).symm)

/-- Characterizing equation of `muTwistSqDualEquivMuDual`:
`(muTwistSqDualEquivMuDual hζ M f x) ⊗ₜ η = f (x ⊗ₜ η)` for all `x ∈ M` and `η ∈ μ_m(E)`. -/
theorem muTwistSqDualEquivMuDual_tmul {ζ : E} (hζ : IsPrimitiveRoot ζ m) (M : Type*)
    [AddCommGroup M] [Module (ZMod m) M] (f : muSqDual E m (muTwist E m M)) (x : M)
    (η : Additive (rootsOfUnity m E)) :
    (muTwistSqDualEquivMuDual hζ M f x) ⊗ₜ[ZMod m] η = f (x ⊗ₜ[ZMod m] η) := by
  let g := (TensorProduct.lift.equiv (RingHom.id (ZMod m)) M (Additive (rootsOfUnity m E))
    (muTensorSq E m)).symm f x
  have hg : muToHomMuTensorSq E m ((muLinearEquivHomMuTensorSq hζ).symm g) = g :=
    (muLinearEquivHomMuTensorSq hζ).apply_symm_apply g
  exact congr($hg η)

/-- When `E` contains a primitive `m`-th root of unity, `muDualTwistToSqDual E m M` is bijective
for every `ZMod m`-module `M`. -/
theorem bijective_muDualTwistToSqDual {ζ : E} (hζ : IsPrimitiveRoot ζ m) (M : Type*)
    [AddCommGroup M] [Module (ZMod m) M] :
    Function.Bijective (muDualTwistToSqDual E m M) := by
  let e₁ := zmodLinearEquivRootsOfUnity hζ
  let eComp : muTwist E m (muDual E m M) ≃ₗ[ZMod m] muSqDual E m M :=
    (muTwistCoordEquiv hζ (muDual E m M)).symm.trans
      (LinearEquiv.congrRight (muTwistCoordEquiv hζ (Additive (rootsOfUnity m E))))
  have heq : muDualTwistToSqDual E m M = eComp.toLinearMap := by
    apply TensorProduct.ext'
    intro φ η
    ext x
    have hη : (e₁.symm η) • e₁ 1 = η := by
      rw [← map_smul, smul_eq_mul, mul_one, e₁.apply_symm_apply]
    change φ x ⊗ₜ[ZMod m] η = (e₁.symm η • φ x) ⊗ₜ[ZMod m] e₁ 1
    rw [TensorProduct.smul_tmul, hη]
  rw [heq]
  exact eComp.bijective

/-- **Bijectivity of the contraction map `muDualTwistToSqDual`** (`\Psi_{E, m, M}`): for every
`ZMod m`-module `M`, `Hom(M, μ_m(E)) ⊗[ZMod m] μ_m(E) ≃ₗ[ZMod m] Hom(M, μ_m(E)^{⊗ 2})`. -/
@[expose] noncomputable def muDualTwistEquivSqDual {ζ : E} (hζ : IsPrimitiveRoot ζ m) (M : Type*)
    [AddCommGroup M] [Module (ZMod m) M] :
    muTwist E m (muDual E m M) ≃ₗ[ZMod m] muSqDual E m M :=
  LinearEquiv.ofBijective (muDualTwistToSqDual E m M) (bijective_muDualTwistToSqDual hζ M)

section OverDedekindDomain

variable (R_E : Type*) [CommRing R_E] [IsDedekindDomain R_E] [Algebra R_E E]
  [IsFractionRing R_E E]

/-- **Twisted Kummer short exact sequence** over a cyclotomic field `(R_E, E)` containing a
primitive `m`-th root of unity (`m ≥ 1`, e.g. `m = p ^ n`). -/
theorem twistedKummer_shortExact (S_E : Set (HeightOneSpectrum R_E)) {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) :
    Function.Injective (muTwistMap E m (sUnitToSelmerLinearMap R_E E S_E m)) ∧
      Function.Exact (muTwistMap E m (sUnitToSelmerLinearMap R_E E S_E m))
        (muTwistMap E m (selmerToSClassTorsionLinearMap R_E E S_E m)) ∧
      Function.Surjective (muTwistMap E m (selmerToSClassTorsionLinearMap R_E E S_E m)) := by
  let c₁ := muTwistCoordEquiv hζ (Additive (sUnitPowerQuotient R_E E S_E m))
  let c₂ := muTwistCoordEquiv hζ (Additive (SelmerGroup R_E E S_E m))
  let c₃ := muTwistCoordEquiv hζ (Additive (sClassGroupTorsion R_E S_E m))
  let f := sUnitToSelmerLinearMap R_E E S_E m
  let g := selmerToSClassTorsionLinearMap R_E E S_E m
  obtain ⟨hf_inj, hfg_ex, hg_surj⟩ := restrictedKummerLinear_shortExact R_E E S_E m
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    apply c₁.symm.injective
    apply hf_inj
    apply c₂.injective
    rw [← muTwistMap_muTwistCoordEquiv hζ f, ← muTwistMap_muTwistCoordEquiv hζ f,
      c₁.apply_symm_apply, c₁.apply_symm_apply, hxy]
  · intro y
    refine ⟨fun hy ↦ ?_, ?_⟩
    · have hy' : g (c₂.symm y) = 0 := c₃.injective <| by
        rw [map_zero, ← muTwistMap_muTwistCoordEquiv hζ g, c₂.apply_symm_apply, hy]
      obtain ⟨x, hx⟩ := (hfg_ex (c₂.symm y)).mp hy'
      exact ⟨c₁ x, by rw [muTwistMap_muTwistCoordEquiv hζ f, hx, c₂.apply_symm_apply]⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨x, rfl⟩ := c₁.surjective t
      rw [muTwistMap_muTwistCoordEquiv hζ f, muTwistMap_muTwistCoordEquiv hζ g,
        (hfg_ex (f x)).mpr ⟨x, rfl⟩, map_zero]
  · intro z
    obtain ⟨w, rfl⟩ := c₃.surjective z
    obtain ⟨y, rfl⟩ := hg_surj w
    exact ⟨c₂ y, muTwistMap_muTwistCoordEquiv hζ g y⟩

/-- Canonical `ZMod m`-linear twisted Kummer isomorphism
`Additive (Sel_m(E, S_E))(1) ≃ₗ[ZMod m] H^1_{ur, S_E}(G_E, μ_m)(1)` when `E` contains a primitive
`m`-th root of unity. -/
@[expose] noncomputable def twistedSelmerEquivUnramifiedKummerH1 (S_E : Set (HeightOneSpectrum R_E))
    {ζ : E} (hζ : IsPrimitiveRoot ζ m) :
    muTwist E m (Additive (SelmerGroup R_E E S_E m)) ≃ₗ[ZMod m]
      muTwist E m
        (unramifiedKummerH1Subgroup R_E E S_E m (natCast_ne_zero_of_isPrimitiveRoot hζ).1) :=
  TensorProduct.congr
    (selmerLinearEquivUnramifiedKummerH1 R_E E S_E m (natCast_ne_zero_of_isPrimitiveRoot hζ).1)
    (LinearEquiv.refl (ZMod m) (Additive (rootsOfUnity m E)))

/-- Canonical generator-independent identification of the `μ_m(E)^{⊗ 2}`-valued Tate dual of
`Cl_{S_E}(R_E)[m]` with the first twist of its `μ_m(E)`-valued Kummer–Pontryagin dual, matching
Coates–Lichtenbaum (1973, §§2–3). -/
@[expose]
noncomputable def sClassTorsionDualTwistEquivSqDual (S_E : Set (HeightOneSpectrum R_E)) {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) :
    muTwist E m (muDual E m (Additive (sClassGroupTorsion R_E S_E m))) ≃ₗ[ZMod m]
      muSqDual E m (Additive (sClassGroupTorsion R_E S_E m)) :=
  muDualTwistEquivSqDual hζ (Additive (sClassGroupTorsion R_E S_E m))

end OverDedekindDomain

section FinitePontryaginDuality

/-- Bridge equivalence between `ZMod m`-linear maps `M →ₗ[ZMod m] μ_m(E)^{⊗ 2}` and multiplicative
characters `Multiplicative M →* (Multiplicative (ZMod m))ˣ` induced by `ζ`. -/
@[expose] noncomputable def muSqDualEquivChar {ζ : E} (hζ : IsPrimitiveRoot ζ m) (M : Type*)
    [AddCommGroup M] [Module (ZMod m) M] :
    muSqDual E m M ≃ (Multiplicative M →* (Multiplicative (ZMod m))ˣ) :=
  let eSq := zmodLinearEquivMuTensorSq hζ
  let eHom : muSqDual E m M ≃+ (M →+ ZMod m) :=
    (LinearEquiv.congrRight eSq.symm).toAddEquiv.trans
      (AddMonoidHom.toZModLinearMapEquiv m).symm
  eHom.toEquiv.trans
    { toFun := fun f ↦ toUnits.toMonoidHom.comp f.toMultiplicative
      invFun := fun χ ↦ AddMonoidHom.toMultiplicative.symm (toUnits.symm.toMonoidHom.comp χ)
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }

/-- Pointwise formula for `muSqDualEquivChar` on `ψ : muSqDual E m M` and `x : Multiplicative M`. -/
@[simp]
theorem muSqDualEquivChar_apply {ζ : E} (hζ : IsPrimitiveRoot ζ m) (M : Type*) [AddCommGroup M]
    [Module (ZMod m) M] (ψ : muSqDual E m M) (x : Multiplicative M) :
    muSqDualEquivChar hζ M ψ x =
      toUnits (Multiplicative.ofAdd ((zmodLinearEquivMuTensorSq hζ).symm (ψ x.toAdd))) :=
  rfl

/-- Exactness of `Hom_{ZMod m}(-, μ_m(E)^{⊗ 2})` on any short exact sequence `0 → A → B → C → 0`
of `ZMod m`-modules with `B` finite over a field `E` containing a primitive `m`-th root of unity. -/
theorem exact_muSqDual_of_shortExact {ζ : E} (hζ : IsPrimitiveRoot ζ m)
    {A B C : Type*} [AddCommGroup A] [Module (ZMod m) A]
    [AddCommGroup B] [Module (ZMod m) B] [Finite B]
    [AddCommGroup C] [Module (ZMod m) C]
    {f : A →ₗ[ZMod m] B} {g : B →ₗ[ZMod m] C}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective (muSqDualMap E m g) ∧
      Function.Exact (muSqDualMap E m g) (muSqDualMap E m f) ∧
      Function.Surjective (muSqDualMap E m f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ψ₁ ψ₂ hψ
    ext c
    obtain ⟨b, rfl⟩ := hg c
    exact congr($hψ b)
  · intro ψ
    refine ⟨fun hψ ↦ ?_, ?_⟩
    · have hker : LinearMap.ker g ≤ LinearMap.ker ψ := by
        rw [hfg.linearMap_ker_eq]
        rintro _ ⟨a, rfl⟩
        exact congr($hψ a)
      let ψbar : (B ⧸ LinearMap.ker g) →ₗ[ZMod m] muTensorSq E m :=
        (LinearMap.ker g).liftQ ψ hker
      let eg : (B ⧸ LinearMap.ker g) ≃ₗ[ZMod m] C := g.quotKerEquivOfSurjective hg
      refine ⟨ψbar.comp eg.symm.toLinearMap, ?_⟩
      ext b
      have heq : eg.symm (g b) = Submodule.Quotient.mk b :=
        eg.injective (eg.apply_symm_apply (g b))
      change ψbar (eg.symm (g b)) = ψ b
      rw [heq]
      rfl
    · rintro ⟨θ, rfl⟩
      ext a
      change θ (g (f a)) = 0
      rw [(hfg (f a)).mpr ⟨a, rfl⟩, map_zero]
  · intro φ
    have hkillB : ∀ b : B, m • b = 0 := fun b ↦ by
      have hm : (m : ZMod m) • b = 0 := by simp
      rwa [Nat.cast_smul_eq_nsmul] at hm
    have : HasEnoughRootsOfUnity (Multiplicative (ZMod m))
        (Monoid.exponent (Multiplicative B)) :=
      TauCeti.hasEnoughRootsOfUnity_multiplicative_zmod_exponent hkillB
    let fMul : Multiplicative A →* Multiplicative B := f.toAddMonoidHom.toMultiplicative
    have hfMul : Function.Injective fMul := fun x y hxy ↦
      Multiplicative.toAdd.injective (hf (congrArg Multiplicative.toAdd hxy))
    let H : Subgroup (Multiplicative B) := fMul.range
    let eH : Multiplicative A ≃* H := MonoidHom.ofInjective hfMul
    let χA := muSqDualEquivChar hζ A φ
    let χH : H →* (Multiplicative (ZMod m))ˣ := χA.comp eH.symm.toMonoidHom
    obtain ⟨χB, hχB⟩ := MonoidHom.domRestrict_surjective (M := Multiplicative (ZMod m)) H χH
    refine ⟨(muSqDualEquivChar hζ B).symm χB, ?_⟩
    apply (muSqDualEquivChar hζ A).injective
    refine DFunLike.ext _ _ fun x ↦ ?_
    have hfx : muSqDualEquivChar hζ A (muSqDualMap E m f ((muSqDualEquivChar hζ B).symm χB)) x =
        muSqDualEquivChar hζ B ((muSqDualEquivChar hζ B).symm χB) (fMul x) := rfl
    rw [hfx, (muSqDualEquivChar hζ B).apply_symm_apply]
    have hxH : χB (fMul x) = χH ⟨fMul x, ⟨x, rfl⟩⟩ := congr($hχB ⟨fMul x, ⟨x, rfl⟩⟩)
    rw [hxH]
    exact congrArg χA (eH.symm_apply_apply x)

/-- Cardinality of `Hom_{ZMod m}(M, μ_m(E)^{⊗ 2})` equals `Nat.card M` for every finite
`ZMod m`-module `M` when `E` contains a primitive `m`-th root of unity. -/
theorem natCard_muSqDual {ζ : E} (hζ : IsPrimitiveRoot ζ m) (M : Type*) [AddCommGroup M]
    [Module (ZMod m) M] [Finite M] :
    Nat.card (muSqDual E m M) = Nat.card M := by
  have hkill : ∀ x : M, m • x = 0 := fun x ↦ by
    have hm : (m : ZMod m) • x = 0 := by simp
    rwa [Nat.cast_smul_eq_nsmul] at hm
  have : HasEnoughRootsOfUnity (Multiplicative (ZMod m))
      (Monoid.exponent (Multiplicative M)) :=
    TauCeti.hasEnoughRootsOfUnity_multiplicative_zmod_exponent hkill
  exact (Nat.card_congr (muSqDualEquivChar hζ M)).trans <|
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative M)
      (Multiplicative (ZMod m))).trans (Nat.card_congr Multiplicative.toAdd)

/-- Finite `ZMod m`-modules have finite `μ_m(E)^{⊗ 2}`-valued duals when `E` contains a primitive
`m`-th root of unity. -/
theorem finite_muSqDual {ζ : E} (hζ : IsPrimitiveRoot ζ m) (M : Type*) [AddCommGroup M]
    [Module (ZMod m) M] [Finite M] :
    Finite (muSqDual E m M) :=
  Nat.finite_of_card_ne_zero ((natCard_muSqDual hζ M).trans_ne Nat.card_pos.ne')

/-- Bijectivity of `muSqDoubleDualEval E m M` for finite `ZMod m`-modules `M`. -/
theorem bijective_muSqDoubleDualEval {ζ : E} (hζ : IsPrimitiveRoot ζ m) (M : Type*)
    [AddCommGroup M] [Module (ZMod m) M] [Finite M] :
    Function.Bijective (muSqDoubleDualEval E m M) := by
  have : Finite (muSqDual E m M) := finite_muSqDual hζ M
  have : Finite (muSqDual E m (muSqDual E m M)) := finite_muSqDual hζ (muSqDual E m M)
  have hkill : ∀ x : M, m • x = 0 := fun x ↦ by
    have hm : (m : ZMod m) • x = 0 := by simp
    rwa [Nat.cast_smul_eq_nsmul] at hm
  have : HasEnoughRootsOfUnity (Multiplicative (ZMod m))
      (Monoid.exponent (Multiplicative M)) :=
    TauCeti.hasEnoughRootsOfUnity_multiplicative_zmod_exponent hkill
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro x y hxy
    suffices Multiplicative.ofAdd x = Multiplicative.ofAdd y from
      Multiplicative.ofAdd.injective this
    rw [← CommGroup.forall_apply_eq_apply_iff (G := Multiplicative M)
      (M := Multiplicative (ZMod m))]
    intro χ
    let ψ := (muSqDualEquivChar hζ M).symm χ
    have hψ : ψ x = ψ y := congr($hxy ψ)
    have hχ : muSqDualEquivChar hζ M ψ = χ := (muSqDualEquivChar hζ M).apply_symm_apply χ
    rw [← hχ, muSqDualEquivChar_apply, muSqDualEquivChar_apply]
    exact congrArg
      (fun t ↦ toUnits (Multiplicative.ofAdd ((zmodLinearEquivMuTensorSq hζ).symm t))) hψ
  · rw [natCard_muSqDual hζ (muSqDual E m M), natCard_muSqDual hζ M]

/-- Canonical bidual evaluation `muSqDoubleDualEval E m M` is a `ZMod m`-linear isomorphism for
every finite `ZMod m`-module `M` when `E` contains a primitive `m`-th root of unity. -/
@[expose]
noncomputable def muSqBidualEquiv {ζ : E} (hζ : IsPrimitiveRoot ζ m) (M : Type*) [AddCommGroup M]
    [Module (ZMod m) M] [Finite M] :
    M ≃ₗ[ZMod m] muSqDual E m (muSqDual E m M) :=
  LinearEquiv.ofBijective (muSqDoubleDualEval E m M) (bijective_muSqDoubleDualEval hζ M)

/-- **Pontryagin–Tate dual restricted-ramification Kummer short exact sequence** over a number
field `E` containing a primitive `m`-th root of unity (`m ≥ 1`, e.g. `m = p ^ n`) and finite set
`S_E` of height-one primes. -/
theorem dualRestrictedKummer_shortExact [NumberField E] (S_E : Finset (HeightOneSpectrum (𝓞 E)))
    {ζ : E} (hζ : IsPrimitiveRoot ζ m) :
    Function.Injective
        (muSqDualMap E m (selmerToSClassTorsionLinearMap (𝓞 E) E
          (S_E : Set (HeightOneSpectrum (𝓞 E))) m)) ∧
      Function.Exact
        (muSqDualMap E m (selmerToSClassTorsionLinearMap (𝓞 E) E
          (S_E : Set (HeightOneSpectrum (𝓞 E))) m))
        (muSqDualMap E m (sUnitToSelmerLinearMap (𝓞 E) E
          (S_E : Set (HeightOneSpectrum (𝓞 E))) m)) ∧
      Function.Surjective
        (muSqDualMap E m (sUnitToSelmerLinearMap (𝓞 E) E
          (S_E : Set (HeightOneSpectrum (𝓞 E))) m)) := by
  have : Finite (SelmerGroup (𝓞 E) E (S_E : Set (HeightOneSpectrum (𝓞 E))) m) :=
    finite_selmerGroup_numberField S_E m
  have : Finite (Additive (SelmerGroup (𝓞 E) E (S_E : Set (HeightOneSpectrum (𝓞 E))) m)) :=
    Finite.of_equiv _ Additive.ofMul
  obtain ⟨hf, hfg, hg⟩ := restrictedKummerLinear_shortExact (𝓞 E) E
    (S_E : Set (HeightOneSpectrum (𝓞 E))) m
  exact exact_muSqDual_of_shortExact hζ hf hfg hg

/-- **Pontryagin–Tate biduality for `Cl_{S_E}(𝓞 E)[m]`** over a number field `E` containing a
primitive `m`-th root of unity. -/
@[expose] noncomputable def sClassTorsionBidualEquiv [NumberField E]
    (S_E : Set (HeightOneSpectrum (𝓞 E))) {ζ : E} (hζ : IsPrimitiveRoot ζ m) :
    Additive (sClassGroupTorsion (𝓞 E) S_E m) ≃ₗ[ZMod m]
      muSqDual E m (muSqDual E m (Additive (sClassGroupTorsion (𝓞 E) S_E m))) := by
  have : Finite (Additive (sClassGroupTorsion (𝓞 E) S_E m)) :=
    Finite.of_equiv _ Additive.ofMul
  exact muSqBidualEquiv hζ (Additive (sClassGroupTorsion (𝓞 E) S_E m))

/-- Equal cardinalities of `Hom_{ZMod m}(Cl_{S_E}(𝓞 E)[m], μ_m(E)^{⊗ 2})`,
`Cl_{S_E}(𝓞 E)[m](1)_{E, m}`, and `Cl_{S_E}(𝓞 E)[m]` over a number field `E` containing a primitive
`m`-th root of unity. -/
theorem natCard_sClassTorsionSqDual [NumberField E] (S_E : Set (HeightOneSpectrum (𝓞 E))) {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) :
    Nat.card (muSqDual E m (Additive (sClassGroupTorsion (𝓞 E) S_E m))) =
        Nat.card (sClassGroupTorsion (𝓞 E) S_E m) ∧
      Nat.card (muTwist E m (Additive (sClassGroupTorsion (𝓞 E) S_E m))) =
        Nat.card (sClassGroupTorsion (𝓞 E) S_E m) := by
  have : Finite (Additive (sClassGroupTorsion (𝓞 E) S_E m)) :=
    Finite.of_equiv _ Additive.ofMul
  have hadd : Nat.card (Additive (sClassGroupTorsion (𝓞 E) S_E m)) =
      Nat.card (sClassGroupTorsion (𝓞 E) S_E m) := Nat.card_congr Additive.toMul
  refine ⟨(natCard_muSqDual hζ _).trans hadd, ?_⟩
  exact (Nat.card_congr
    (muTwistCoordEquiv hζ (Additive (sClassGroupTorsion (𝓞 E) S_E m))).symm.toEquiv).trans hadd

end FinitePontryaginDuality

end WithPrimitiveRoot

end CyclotomicTwistAndDuality

/-! ### 2. Concrete Rational Instantiation (`R = ℤ`, `F = ℚ`) & Sharpness Counterexamples -/

section RationalInstantiationAndSharpness

/-- The height-one prime ideal `(p) ∈ Spec¹(ℤ)` associated to a prime number `p`. -/
@[expose] def ratPrimeHeightOne (p : ℕ) (hp : p.Prime) : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(p : ℤ)}
  isPrime := (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)
  ne_bot := Ideal.span_singleton_eq_bot.not.mpr (Int.natCast_ne_zero.mpr hp.ne_zero)

/-- Underlying ideal of `ratPrimeHeightOne p hp`. -/
@[simp]
theorem ratPrimeHeightOne_asIdeal (p : ℕ) (hp : p.Prime) :
    (ratPrimeHeightOne p hp).asIdeal = Ideal.span {(p : ℤ)} :=
  rfl

/-- Every `S`-class group `Cl_S(ℤ)` over the principal ideal domain `ℤ` is `Subsingleton`. -/
theorem subsingleton_sClassGroup_int (S : Set (HeightOneSpectrum ℤ)) :
    Subsingleton (sClassGroup ℤ S) := by
  have : Subsingleton (ClassGroup ℤ) :=
    TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mp inferInstance
  exact Function.Surjective.subsingleton (QuotientGroup.mk'_surjective (sPrimeClassSubgroup ℤ S))

attribute [local instance] subsingleton_sClassGroup_int

/-- Over `(ℤ, ℚ)`, every `S`-class group is trivial, so `Sel_m(ℚ, S) ≃* U_S(ℤ, ℚ) / U_S(ℤ, ℚ)^m`
for every `S` and `m`. -/
@[expose]
noncomputable def ratSelmerEquivSUnitPowerQuotient (S : Set (HeightOneSpectrum ℤ)) (m : ℕ) :
    SelmerGroup ℤ ℚ S m ≃* sUnitPowerQuotient ℤ ℚ S m := by
  have : Subsingleton (ClassGroup ℤ) :=
    TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mp inferInstance
  exact (sUnitToSelmerMulEquiv ℤ ℚ S m (Subsingleton.elim _ ⊤)).symm

/-- For a prime `p`, the rational unit `p ∈ ℚˣ` is a `{ratPrimeHeightOne p hp}`-unit: at every
height-one prime `q ≠ (p)` of `ℤ`, `v_q(p) = 1`. -/
theorem ratPrimeUnit_mem_unit (p : ℕ) (hp : p.Prime) :
    Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero) ∈
      ({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)).unit ℚ := by
  rw [Set.mem_unit_iff]
  intro q hq
  have hnotmem : (p : ℤ) ∉ q.asIdeal := by
    intro hpq
    apply hq
    rw [Set.mem_singleton_iff]
    apply HeightOneSpectrum.ext
    have hle : (ratPrimeHeightOne p hp).asIdeal ≤ q.asIdeal :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpq)
    exact ((ratPrimeHeightOne p hp).isMaximal.eq_of_le q.isPrime.ne_top hle).symm
  change q.valuation ℚ (algebraMap ℤ ℚ (p : ℤ)) = 1
  rw [q.valuation_of_algebraMap, intValuation_eq_one_iff.mpr hnotmem]

/-- Additively read `(p)`-adic valuation of the rational unit `p ∈ ℚˣ` equals `-1`. -/
theorem toAdd_valuationOfNeZero_ratPrime (p : ℕ) (hp : p.Prime) :
    Multiplicative.toAdd
      ((ratPrimeHeightOne p hp).valuationOfNeZero
        (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero))) = -1 := by
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hval : (ratPrimeHeightOne p hp).valuation ℚ (p : ℚ) = WithZero.exp (-1 : ℤ) := by
    change (ratPrimeHeightOne p hp).valuation ℚ (algebraMap ℤ ℚ (p : ℤ)) = WithZero.exp (-1 : ℤ)
    rw [(ratPrimeHeightOne p hp).valuation_of_algebraMap, intValuation_if_neg _ hpZ,
      ← ratPrimeHeightOne_asIdeal p hp,
      Associates.factors_self (ratPrimeHeightOne p hp).associates_irreducible,
      Associates.count_some (ratPrimeHeightOne p hp).associates_irreducible,
      Multiset.count_singleton_self]
    rfl
  have heq : (ratPrimeHeightOne p hp).valuationOfNeZero
      (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)) = Multiplicative.ofAdd (-1 : ℤ) :=
    (valuationOfNeZero_eq_iff _ _ _).mpr hval
  rw [heq, toAdd_ofAdd]

/-- The `{ratPrimeHeightOne p hp}`-integer subring of `ℚ` satisfies the universal property of the
localization `ℤ[1/p] = Localization.Away (p : ℤ)`. -/
theorem isLocalizationAway_ratPrimeInteger (p : ℕ) (hp : p.Prime) :
    IsLocalization.Away (p : ℤ)
      (({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)).integer ℚ) := by
  rw [IsLocalization.Away]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    have hp_unit : IsUnit
        (algebraMap ℤ (({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)).integer ℚ)
          (p : ℤ)) := by
      let uQ : ({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)).unit ℚ :=
        ⟨Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero), ratPrimeUnit_mem_unit p hp⟩
      refine ⟨Set.unitEquivUnitsInteger ({ratPrimeHeightOne p hp}) ℚ uQ, Subtype.ext ?_⟩
      change (p : ℚ) = (p : ℤ)
      simp
    simpa [map_pow] using hp_unit.pow k
  · intro z
    let q : ℚ := (z : ℚ)
    have hbdvd : ∀ r : ℕ, r.Prime → r ∣ q.den → r = p := by
      intro r hr hrb
      by_contra hrp
      let qr := ratPrimeHeightOne r hr
      have hqr_not : qr ∉ ({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)) := by
        rw [Set.mem_singleton_iff]
        intro h_eq
        have hmem : (r : ℤ) ∈ (ratPrimeHeightOne p hp).asIdeal := by
          rw [← h_eq, ratPrimeHeightOne_asIdeal]
          exact Ideal.mem_span_singleton_self (r : ℤ)
        rw [ratPrimeHeightOne_asIdeal, Ideal.mem_span_singleton, Int.natCast_dvd_natCast] at hmem
        exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp hmem).symm
      have hra_not : ¬((r : ℤ) ∣ q.num) := fun hra ↦
        hr.not_dvd_one (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hra) hrb)
      have hva : qr.valuation ℚ (q.num : ℚ) = 1 := by
        change qr.valuation ℚ (algebraMap ℤ ℚ q.num) = 1
        rw [qr.valuation_of_algebraMap, intValuation_eq_one_iff, ratPrimeHeightOne_asIdeal,
          Ideal.mem_span_singleton]
        exact hra_not
      have hvb_lt : qr.valuation ℚ (q.den : ℚ) < 1 := by
        change qr.valuation ℚ (algebraMap ℤ ℚ (q.den : ℤ)) < 1
        rw [qr.valuation_of_algebraMap, intValuation_lt_one_iff_dvd, ratPrimeHeightOne_asIdeal]
        obtain ⟨c, hc⟩ := Int.natCast_dvd_natCast.mpr hrb
        exact ⟨Ideal.span {c}, by rw [Ideal.span_singleton_mul_span_singleton, ← hc]⟩
      have hvb_pos : 0 < qr.valuation ℚ (q.den : ℚ) :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr q.den_pos.ne'))
      have hgt : 1 < qr.valuation ℚ q := by
        rw [(Rat.num_div_den q).symm, map_div₀, hva, one_div, one_lt_inv₀ hvb_pos]
        exact hvb_lt
      exact not_lt_of_ge (z.2 qr hqr_not) hgt
    have hex_pow : ∀ b : ℕ, 0 < b → (∀ r : ℕ, r.Prime → r ∣ b → r = p) → ∃ k : ℕ, b = p ^ k := by
      intro b
      induction b using Nat.strongRecOn with
      | ind b ih =>
        intro hb hdiv
        by_cases hb1 : b = 1
        · exact ⟨0, by rw [hb1, pow_zero]⟩
        · obtain ⟨r, hr, hrb⟩ := Nat.exists_prime_and_dvd hb1
          rw [hdiv r hr hrb] at hrb
          obtain ⟨d, rfl⟩ := hrb
          have hd_pos : 0 < d := Nat.pos_of_mul_pos_left hb
          have hd_lt : d < p * d := lt_mul_of_one_lt_left hd_pos hp.one_lt
          obtain ⟨k, rfl⟩ :=
            ih d hd_lt hd_pos fun s hs hsd ↦ hdiv s hs (dvd_mul_of_dvd_right hsd p)
          exact ⟨k + 1, by rw [pow_succ']⟩
    obtain ⟨k, hk⟩ := hex_pow q.den q.den_pos hbdvd
    refine ⟨⟨q.num, ⟨(p : ℤ) ^ k, ⟨k, rfl⟩⟩⟩, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul]
    have halg : ∀ m : ℤ,
        ((algebraMap ℤ (({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)).integer ℚ) m :
          (({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)).integer ℚ)) : ℚ) = (m : ℚ) :=
      fun m ↦ by simp
    rw [halg, halg]
    have hpk : (((p : ℤ) ^ k : ℤ) : ℚ) = (q.den : ℚ) := by
      rw [hk]
      push_cast
      rfl
    rw [hpk]
    exact Rat.mul_den_eq_num q
  · intro x y hxy
    have hQ : ((algebraMap ℤ (({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)).integer ℚ) x :
        (({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)).integer ℚ)) : ℚ) =
      ((algebraMap ℤ (({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)).integer ℚ) y :
        (({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)).integer ℚ)) : ℚ) :=
      congrArg Subtype.val hxy
    simp only [Algebra.algebraMap_eq_smul_one, zsmul_eq_mul, mul_one] at hQ
    exact ⟨1, by simpa using Int.cast_injective (α := ℚ) hQ⟩

/-- Canonical ring isomorphism identifying the `{ratPrimeHeightOne p hp}`-integers of `ℚ` with
`ℤ[1/p] = Localization.Away (p : ℤ)`. -/
@[expose] noncomputable def ratIntegerAwayRingEquiv (p : ℕ) (hp : p.Prime) :
    (({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)).integer ℚ) ≃+*
      Localization.Away (p : ℤ) :=
  have := isLocalizationAway_ratPrimeInteger p hp
  (IsLocalization.algEquiv (Submonoid.powers (p : ℤ))
    (({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)).integer ℚ)
    (Localization.Away (p : ℤ))).toRingEquiv

/-- Canonical group isomorphism `Sel_{p^n}(ℚ, {(p)}) ≃* ℤ[1/p]ˣ / (ℤ[1/p]ˣ)^(p^n)`. -/
@[expose] noncomputable def ratSelmerPrimeEquivAwayPowerQuotient (p : ℕ) (hp : p.Prime) (n : ℕ) :
    SelmerGroup ℤ ℚ ({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)) (p ^ n) ≃*
      TauCeti.powerClassQuotient (Localization.Away (p : ℤ))ˣ (p ^ n) := by
  let eUnit : ({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)).unit ℚ ≃*
      (Localization.Away (p : ℤ))ˣ :=
    (Set.unitEquivUnitsInteger ({ratPrimeHeightOne p hp}) ℚ).trans
      (Units.mapEquiv (ratIntegerAwayRingEquiv p hp).toMulEquiv)
  let fwd := TauCeti.powerClassMap (p ^ n) eUnit.toMonoidHom
  let bwd := TauCeti.powerClassMap (p ^ n) eUnit.symm.toMonoidHom
  have hePow : Function.Bijective fwd :=
    Function.bijective_iff_has_inverse.mpr ⟨bwd,
      fun x ↦ by
        induction x using QuotientGroup.induction_on with
        | H u => simp [fwd, bwd],
      fun y ↦ by
        induction y using QuotientGroup.induction_on with
        | H v => simp [fwd, bwd]⟩
  exact (ratSelmerEquivSUnitPowerQuotient ({ratPrimeHeightOne p hp}) (p ^ n)).trans <|
    (rangePowEquivPowerClassQuotient _ (p ^ n)).trans (MulEquiv.ofBijective fwd hePow)

/-- For any odd prime `p` and `n : ℕ`, the everywhere-unramified Selmer group `Sel_{p^n}(ℚ, ∅)` is
trivial (`Subsingleton`). -/
theorem ratSelmerEmpty_subsingleton_of_odd {p : ℕ} (hodd : Odd p) (n : ℕ) :
    Subsingleton (SelmerGroup ℤ ℚ (∅ : Set (HeightOneSpectrum ℤ)) (p ^ n)) := by
  have hodd_pow : Odd (p ^ n) := hodd.pow
  have hsub : Subsingleton (sUnitPowerQuotient ℤ ℚ (∅ : Set (HeightOneSpectrum ℤ)) (p ^ n)) := by
    refine ⟨fun x y ↦ ?_⟩
    suffices ∀ z : sUnitPowerQuotient ℤ ℚ (∅ : Set (HeightOneSpectrum ℤ)) (p ^ n), z = 1 by
      rw [this x, this y]
    intro z
    induction z using QuotientGroup.induction_on with
    | H u =>
      rw [QuotientGroup.eq_one_iff, MonoidHom.mem_range]
      rcases Int.units_eq_one_or (Set.unitEmptyEquivUnits ℚ u) with hu1 | hu_neg1
      · refine ⟨1, ?_⟩
        rw [powMonoidHom_apply, one_pow]
        exact (Set.unitEmptyEquivUnits ℚ).injective (hu1.trans (map_one _).symm).symm
      · refine ⟨(Set.unitEmptyEquivUnits ℚ).symm (-1), ?_⟩
        apply (Set.unitEmptyEquivUnits ℚ).injective
        rw [powMonoidHom_apply, map_pow, MulEquiv.apply_symm_apply, hu_neg1]
        ext
        push_cast
        exact hodd_pow.neg_one_pow
  exact (ratSelmerEquivSUnitPowerQuotient (∅ : Set (HeightOneSpectrum ℤ)) (p ^ n)).toEquiv
    |>.subsingleton_congr.mpr hsub

/-- For any odd prime `p` and `n : ℕ`, `H^1_{ur, ∅}(G_ℚ, μ_{p^n})` is `Subsingleton`. -/
theorem ratUnramifiedKummerH1Empty_subsingleton_of_odd {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (n : ℕ) :
    Subsingleton (unramifiedKummerH1Subgroup ℤ ℚ (∅ : Set (HeightOneSpectrum ℤ)) (p ^ n)
      (primePow_cast_ne_zero_numberField (K := ℚ) hp n)) := by
  have := ratSelmerEmpty_subsingleton_of_odd hodd n
  have : Subsingleton (Additive (SelmerGroup ℤ ℚ (∅ : Set (HeightOneSpectrum ℤ)) (p ^ n))) :=
    Additive.ofMul.subsingleton_congr.mp ‹_›
  exact (selmerAddEquivUnramifiedKummerH1 ℤ ℚ (∅ : Set (HeightOneSpectrum ℤ)) (p ^ n)
    (primePow_cast_ne_zero_numberField (K := ℚ) hp n)).symm.toEquiv.subsingleton

/-- Mod-`p^n` `(p)`-adic valuation map `Sel_{p^n}(ℚ, {(p)}) →* Multiplicative (ZMod (p^n))`. -/
@[expose] noncomputable def ratSelmerPrimeValHom (p : ℕ) (hp : p.Prime) (n : ℕ) :
    SelmerGroup ℤ ℚ ({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)) (p ^ n) →*
      Multiplicative (ZMod (p ^ n)) :=
  ((ratPrimeHeightOne p hp).valuationOfNeZeroMod (p ^ n)).comp
    (selmerSubgroup ℤ ℚ ({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)) (p ^ n)).subtype

/-- Evaluating `ratSelmerPrimeValHom` at `[p⁻¹]` gives `Multiplicative.ofAdd 1`. -/
theorem ratSelmerPrimeValHom_inv_prime (p : ℕ) (hp : p.Prime) (n : ℕ) :
    let u : ({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)).unit ℚ :=
      ⟨Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero), ratPrimeUnit_mem_unit p hp⟩⁻¹
    ratSelmerPrimeValHom p hp n
      (sUnitToSelmerHom ℤ ℚ ({ratPrimeHeightOne p hp}) (p ^ n) (QuotientGroup.mk u)) =
      Multiplicative.ofAdd (1 : ZMod (p ^ n)) := by
  intro u
  have hval_u : (ratPrimeHeightOne p hp).valuationOfNeZero (u : ℚˣ) =
      Multiplicative.ofAdd (1 : ℤ) := by
    apply Multiplicative.toAdd.injective
    rw [Subgroup.coe_inv, map_inv, toAdd_inv, toAdd_valuationOfNeZero_ratPrime p hp, neg_neg,
      toAdd_ofAdd]
  simp only [ratSelmerPrimeValHom, MonoidHom.comp_apply, Subgroup.coe_subtype,
    coe_sUnitToSelmerHom_mk]
  erw [valuationOfNeZeroMod, MonoidHom.comp_apply, ← QuotientGroup.coe_mk',
    QuotientGroup.map_mk' (G := ℚˣ) (N := MonoidHom.range (powMonoidHom (p ^ n))),
    hval_u]
  apply Multiplicative.toAdd.injective
  change Int.quotientZMultiplesNatEquivZMod (p ^ n) (QuotientAddGroup.mk (1 : ℤ)) = 1
  exact Int.cast_one

/-- **Explicit isomorphism `Sel_{p^n}(ℚ, {(p)}) ≃* Multiplicative (ZMod (p ^ n))`** for any odd
prime `p` and `n : ℕ`. -/
@[expose]
noncomputable def ratSelmerAwayEquivZModPow {p : ℕ} (hp : p.Prime) (hodd : Odd p) (n : ℕ) :
    SelmerGroup ℤ ℚ ({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)) (p ^ n) ≃*
      Multiplicative (ZMod (p ^ n)) :=
  MulEquiv.ofBijective (ratSelmerPrimeValHom p hp n) <| by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_one]
      intro x hx
      have hmem_empty :
          (x : ℚˣ ⧸ (powMonoidHom (p ^ n) : ℚˣ →* ℚˣ).range) ∈
            selmerSubgroup ℤ ℚ (∅ : Set (HeightOneSpectrum ℤ)) (p ^ n) := by
        intro q _
        by_cases hqp : q = ratPrimeHeightOne p hp
        · subst hqp
          exact hx
        · exact x.2 q (by simpa [Set.mem_singleton_iff] using hqp)
      have := ratSelmerEmpty_subsingleton_of_odd hodd n
      have hzero : (⟨(x : ℚˣ ⧸ (powMonoidHom (p ^ n) : ℚˣ →* ℚˣ).range), hmem_empty⟩ :
          SelmerGroup ℤ ℚ (∅ : Set (HeightOneSpectrum ℤ)) (p ^ n)) = 1 :=
        Subsingleton.elim _ _
      have hx1 : (x : ℚˣ ⧸ (powMonoidHom (p ^ n) : ℚˣ →* ℚˣ).range) = 1 :=
        congrArg Subtype.val hzero
      exact Subtype.ext hx1
    · intro y
      let k : ℕ := (Multiplicative.toAdd y).val
      let u : ({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)).unit ℚ :=
        ⟨Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero), ratPrimeUnit_mem_unit p hp⟩⁻¹
      let x₀ := sUnitToSelmerHom ℤ ℚ ({ratPrimeHeightOne p hp}) (p ^ n) (QuotientGroup.mk u)
      refine ⟨x₀ ^ k, ?_⟩
      have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
      rw [map_pow, ratSelmerPrimeValHom_inv_prime p hp n, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
        ZMod.natCast_zmod_val, ofAdd_toAdd]

/-- Exact cardinalities for odd prime `p` and `n : ℕ`:
`#Sel_{p^n}(ℚ, ∅) = 1` and `#Sel_{p^n}(ℚ, {(p)}) = p ^ n`. -/
theorem natCard_ratSelmerPrime_of_odd {p : ℕ} (hp : p.Prime) (hodd : Odd p) (n : ℕ) :
    Nat.card (SelmerGroup ℤ ℚ (∅ : Set (HeightOneSpectrum ℤ)) (p ^ n)) = 1 ∧
      Nat.card (SelmerGroup ℤ ℚ ({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)) (p ^ n)) =
        p ^ n ∧
      Nat.card (TauCeti.powerClassQuotient (Localization.Away (p : ℤ))ˣ (p ^ n)) = p ^ n := by
  have := ratSelmerEmpty_subsingleton_of_odd hodd n
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hcard_S :
      Nat.card (SelmerGroup ℤ ℚ ({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)) (p ^ n)) =
        p ^ n := by
    rw [Nat.card_congr (ratSelmerAwayEquivZModPow hp hodd n).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  refine ⟨Nat.card_unique, hcard_S, ?_⟩
  rw [← Nat.card_congr (ratSelmerPrimeEquivAwayPowerQuotient p hp n).toEquiv, hcard_S]

/-- Exact cohomological cardinality `#H^1_{ur, {(p)}}(G_ℚ, μ_{p^n}) = p ^ n` for odd prime `p`. -/
theorem natCard_ratUnramifiedKummerH1Prime_of_odd {p : ℕ} (hp : p.Prime) (hodd : Odd p) (n : ℕ) :
    Nat.card (unramifiedKummerH1Subgroup ℤ ℚ
        ({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)) (p ^ n)
        (primePow_cast_ne_zero_numberField (K := ℚ) hp n)) = p ^ n := by
  have hcongr := (Nat.card_congr
    (selmerAddEquivUnramifiedKummerH1 ℤ ℚ ({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ))
      (p ^ n) (primePow_cast_ne_zero_numberField (K := ℚ) hp n)).symm.toEquiv).trans
    (Nat.card_congr Additive.toMul)
  exact hcongr.trans (natCard_ratSelmerPrime_of_odd hp hodd n).2.1

/-- **Sharpness of the ramification locus `S`**: for every odd prime `p` and `n ≥ 1`, enlarging `S`
from `∅` to `{(p)}` strictly increases `Sel_{p^n}(ℚ, S)` from cardinality `1` to `p ^ n > 1`. -/
theorem ratSelmer_sharpness_odd_primePow {p : ℕ} (hp : p.Prime) (hodd : Odd p) {n : ℕ}
    (hn : 0 < n) :
    Nat.card (SelmerGroup ℤ ℚ (∅ : Set (HeightOneSpectrum ℤ)) (p ^ n)) = 1 ∧
      Nat.card (SelmerGroup ℤ ℚ ({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)) (p ^ n)) =
        p ^ n ∧
      1 < p ^ n ∧
      selmerSubgroup ℤ ℚ (∅ : Set (HeightOneSpectrum ℤ)) (p ^ n) <
        selmerSubgroup ℤ ℚ ({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)) (p ^ n) := by
  obtain ⟨h0, h1, _⟩ := natCard_ratSelmerPrime_of_odd hp hodd n
  have hgt : 1 < p ^ n := one_lt_pow₀ hp.one_lt hn.ne'
  refine ⟨h0, h1, hgt, lt_of_le_of_ne (selmerSubgroup_mono (Set.empty_subset _) (p ^ n)) ?_⟩
  intro heq
  have hcard_eq :
      Nat.card (SelmerGroup ℤ ℚ (∅ : Set (HeightOneSpectrum ℤ)) (p ^ n)) =
        Nat.card (SelmerGroup ℤ ℚ ({ratPrimeHeightOne p hp} : Set (HeightOneSpectrum ℤ)) (p ^ n)) :=
    congrArg (fun H : Subgroup (ℚˣ ⧸ (powMonoidHom (p ^ n) : ℚˣ →* ℚˣ).range) ↦ Nat.card H) heq
  rw [h0, h1] at hcard_eq
  exact hgt.ne hcard_eq

/-- **Sharpness of the odd-prime hypothesis**: at `p = 2`, `[-1] ≠ 1` in `Sel_2(ℚ, ∅)`, so
`#Sel_2(ℚ, ∅) = 2 > 1` and `#Sel_2(ℚ, {(2)}) = 4 > 2`. -/
theorem ratSelmer_sharpness_two :
    (IsDedekindDomain.selmerGroup.fromUnit (-1 : ℤˣ) :
        SelmerGroup ℤ ℚ (∅ : Set (HeightOneSpectrum ℤ)) 2) ≠ 1 ∧
      Nat.card (SelmerGroup ℤ ℚ (∅ : Set (HeightOneSpectrum ℤ)) 2) = 2 ∧
      Nat.card (SelmerGroup ℤ ℚ
        ({ratPrimeHeightOne 2 Nat.prime_two} : Set (HeightOneSpectrum ℤ)) 2) = 4 := by
  have hne : (IsDedekindDomain.selmerGroup.fromUnit (-1 : ℤˣ) :
      SelmerGroup ℤ ℚ (∅ : Set (HeightOneSpectrum ℤ)) 2) ≠ 1 := by
    intro h1
    have hq : (QuotientGroup.mk (-1 : ℚˣ) : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) = 1 :=
      congrArg Subtype.val h1
    rw [QuotientGroup.eq_one_iff, MonoidHom.mem_range] at hq
    obtain ⟨w, hw⟩ := hq
    have hw' : (w : ℚ) ^ 2 = -1 := by simpa using congrArg Units.val hw
    have hnonneg : (0 : ℚ) ≤ (w : ℚ) ^ 2 := sq_nonneg (w : ℚ)
    linarith
  have hcard_Zunits : Nat.card ℤˣ = 2 := by
    let eBool : Bool ≃ ℤˣ :=
      { toFun := fun b ↦ if b then -1 else 1
        invFun := fun u ↦ decide (u = -1)
        left_inv := fun b ↦ by
          cases b
          · rfl
          · rfl
        right_inv := fun u ↦ by
          rcases Int.units_eq_one_or u with rfl | rfl
          · decide
          · decide }
    exact (Nat.card_congr eBool.symm).trans (by simp)
  have hcard_empty : Nat.card (SelmerGroup ℤ ℚ (∅ : Set (HeightOneSpectrum ℤ)) 2) = 2 := by
    let eUnit := Set.unitEmptyEquivUnits (R := ℤ) ℚ
    have hpow_empty :
        (powMonoidHom 2 : ((∅ : Set (HeightOneSpectrum ℤ)).unit ℚ) →* _).range = ⊥ := by
      ext u
      rw [MonoidHom.mem_range, Subgroup.mem_bot]
      refine ⟨fun ⟨v, hv⟩ ↦ eUnit.injective ?_, fun hu ↦ ⟨1, by simp [hu]⟩⟩
      have hv' : eUnit v ^ 2 = eUnit u := by rw [← map_pow, ← powMonoidHom_apply, hv]
      rw [Int.units_sq] at hv'
      exact hv'.symm.trans (map_one eUnit).symm
    let eSel := (ratSelmerEquivSUnitPowerQuotient (∅ : Set (HeightOneSpectrum ℤ)) 2).trans <|
      ((QuotientGroup.quotientMulEquivOfEq hpow_empty).trans QuotientGroup.quotientBot).trans eUnit
    exact (Nat.card_congr eSel.toEquiv).trans hcard_Zunits
  have hcard_two : Nat.card (SelmerGroup ℤ ℚ
      ({ratPrimeHeightOne 2 Nat.prime_two} : Set (HeightOneSpectrum ℤ)) 2) = 4 := by
    let val2 := ratSelmerPrimeValHom 2 Nat.prime_two 1
    have hsurj : Function.Surjective val2 := by
      intro y
      let k : ℕ := (Multiplicative.toAdd y).val
      let u : ({ratPrimeHeightOne 2 Nat.prime_two} : Set (HeightOneSpectrum ℤ)).unit ℚ :=
        ⟨Units.mk0 ((2 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr Nat.prime_two.ne_zero),
          ratPrimeUnit_mem_unit 2 Nat.prime_two⟩⁻¹
      let x₀ := sUnitToSelmerHom ℤ ℚ ({ratPrimeHeightOne 2 Nat.prime_two}) (2 ^ 1)
        (QuotientGroup.mk u)
      refine ⟨x₀ ^ k, ?_⟩
      change ratSelmerPrimeValHom 2 Nat.prime_two 1 (x₀ ^ k) = y
      rw [map_pow, ratSelmerPrimeValHom_inv_prime 2 Nat.prime_two 1, ← ofAdd_nsmul, nsmul_eq_mul,
        mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    have hker_card : Nat.card val2.ker = 2 := by
      let eKer : val2.ker ≃ SelmerGroup ℤ ℚ (∅ : Set (HeightOneSpectrum ℤ)) 2 :=
        { toFun := fun x ↦ ⟨x.1.1, fun q _ ↦ by
            by_cases hq2 : q = ratPrimeHeightOne 2 Nat.prime_two
            · subst hq2; exact x.2
            · exact x.1.2 q (by simpa [Set.mem_singleton_iff] using hq2)⟩
          invFun := fun y ↦ ⟨⟨y.1, selmerSubgroup_mono (Set.empty_subset _) 2 y.2⟩,
            y.2 (ratPrimeHeightOne 2 Nat.prime_two) (Set.notMem_empty _)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact (Nat.card_congr eKer).trans hcard_empty
    have hrange_card : Nat.card val2.range = 2 := by
      rw [MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod]
      rfl
    have hmul := Subgroup.card_ker_mul_card_range val2
    rw [hker_card, hrange_card] at hmul
    exact hmul.symm
  exact ⟨hne, hcard_empty, hcard_two⟩

end RationalInstantiationAndSharpness

end PaperLib.Iwasawa.RestrictedRamificationKummer

end
