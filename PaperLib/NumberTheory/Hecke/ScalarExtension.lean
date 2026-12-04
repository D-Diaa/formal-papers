/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Degree
import TauCeti.NumberTheory.HeckeRing.GLn.Basic

/-!
# Coefficient Pushforward and Base Change for Hecke Coset Modules and Hecke Rings

This module develops functoriality of Hecke coset modules `HeckeCosetModule Δ H₁ H₂ R` and diagonal
Hecke rings `𝕋 Δ H R` under change of coefficient rings: zero-preserving coefficient pushforward
`PaperLib.HeckeCosetModule.mapRange`, support containment and preservation, additive monoid
homomorphisms `PaperLib.HeckeCosetModule.mapRangeAddMonoidHom`, base change of mixed-level
double-coset convolution, semiring homomorphisms `PaperLib.HeckeCosetModule.mapRangeRingHom`, ring
isomorphisms `PaperLib.HeckeCosetModule.mapRangeRingEquiv`, canonical integral base change
`PaperLib.HeckeCosetModule.intBaseChange`, and compatibility with `LeftCosetModule.deg`. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.HeckeCosetModule.instZeroOfZero`: scoped low-priority `Zero` instance on
  `HeckeCosetModule Δ H₁ H₂ R` when `R` carries only `Zero`.
* `PaperLib.HeckeCosetModule.mapRange`, `PaperLib.HeckeCosetModule.mapRangeAddMonoidHom`:
  coefficient pushforward along zero-preserving maps and additive monoid homomorphisms.
* `PaperLib.HeckeCosetModule.mapRangeRingHom`, `PaperLib.HeckeCosetModule.mapRangeRingEquiv`,
  `PaperLib.HeckeCosetModule.intBaseChange`: base change of diagonal Hecke rings along semiring
  homomorphisms, ring isomorphisms, and `ℤ →+* R`.

## Main results

* `PaperLib.HeckeCosetModule.mapRange_single`, `PaperLib.HeckeCosetModule.mapRange_id`,
  `PaperLib.HeckeCosetModule.mapRange_comp`, `PaperLib.HeckeCosetModule.support_mapRange_subset`,
  `PaperLib.HeckeCosetModule.support_mapRange_eq_of_map_eq_zero_imp`,
  `PaperLib.HeckeCosetModule.mapRange_injective`, `PaperLib.HeckeCosetModule.mapRange_surjective`:
  basic functoriality, support containment and preservation, and injectivity/surjectivity laws.
* `PaperLib.HeckeCosetModule.mapRange_structureConstants`,
  `PaperLib.HeckeCosetModule.mapRange_mul`: base change of Shimura structure constants and
  mixed-level convolution across composable Hecke triples.
* `PaperLib.HeckeCosetModule.intBaseChange_single`,
  `PaperLib.HeckeCosetModule.intBaseChange_single_one`: basis action of canonical integral base
  change.
* `PaperLib.LeftCosetModule.deg_mapRangeRingHom`,
  `PaperLib.LeftCosetModule.deg_comp_mapRangeRingHom`,
  `PaperLib.LeftCosetModule.deg_mapRangeRingEquiv`,
  `PaperLib.LeftCosetModule.deg_intBaseChange`,
  `PaperLib.LeftCosetModule.deg_comp_intBaseChange`: intertwining of base change with the degree
  homomorphism.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971]
  (1971), Publications of the Mathematical Society of Japan 11, Ch. 3, Sections 3.1--3.3, MR314766.
* [A. Krieg, *Hecke algebras*][krieg1990] (1990), Memoirs of the American Mathematical Society
  87(435), Ch. I, Sections 1--4, doi:10.1090/memo/0435, MR1027069.

## Tags

Hecke ring, Hecke coset module, base change, scalar extension, degree homomorphism, number theory
-/

public section

open HeckeCosetModule (of single single_apply single_zero mem_support_iff structureConstants
  structureConstants_apply mul mul_def mul_single_single one_def induction_linear)
open LeftCosetModule (deg deg_single)
open scoped HeckeCosetModule

namespace PaperLib

/-! ### Coefficient pushforward of Hecke coset modules -/

namespace HeckeCosetModule

section CoeffMapZero

variable {G : Type*} [Group G] {Δ : Submonoid G} {H₁ H₂ : Subgroup G}

/-- Low-priority `Zero` instance on `HeckeCosetModule Δ H₁ H₂ R` when `R` carries only `Zero`,
deferring to `HeckeCosetModule.instAddCommMonoid` whenever additive structure is present. -/
scoped instance (priority := low) instZeroOfZero {R : Type*} [Zero R] :
    Zero (HeckeCosetModule Δ H₁ H₂ R) :=
  inferInstanceAs (Zero (HeckeCoset Δ H₁ H₂ →₀ R))

/-- Coefficient pushforward of a Hecke coset module along a zero-preserving map `φ : R → S`. -/
noncomputable def mapRange {R S : Type*} [Zero R] [Zero S] (φ : R → S) (hφ : φ 0 = 0)
    (f : HeckeCosetModule Δ H₁ H₂ R) : HeckeCosetModule Δ H₁ H₂ S :=
  of ((of.symm f).mapRange φ hφ)

/-- Evaluating `PaperLib.HeckeCosetModule.mapRange φ hφ f` at a double coset `D` applies `φ` to
`f D`. -/
@[simp, grind =]
theorem mapRange_apply {R S : Type*} [Zero R] [Zero S] (φ : R → S) (hφ : φ 0 = 0)
    (f : HeckeCosetModule Δ H₁ H₂ R) (D : HeckeCoset Δ H₁ H₂) :
    mapRange φ hφ f D = φ (f D) :=
  (rfl)

open scoped PaperLib.HeckeCosetModule in
/-- Coefficient pushforward preserves the zero element for arbitrary zero-preserving maps.

Not `@[simp]`: both `0`s here bind `instZeroOfZero`, which is not reducibly equal to
`HeckeCosetModule.instAddCommMonoid`'s `Zero` instance; use `mapRange_zero` under
`[AddCommMonoid]`. -/
theorem mapRange_zero_of_zero {R S : Type*} [Zero R] [Zero S] (φ : R → S) (hφ : φ 0 = 0) :
    mapRange φ hφ (0 : HeckeCosetModule Δ H₁ H₂ R) = 0 := by
  ext _
  exact hφ

/-- Coefficient pushforward maps a single-coset basis element `b • [D]` to `φ(b) • [D]`. -/
@[simp]
theorem mapRange_single {R S : Type*} [Zero R] [Zero S] (φ : R → S) (hφ : φ 0 = 0)
    (D : HeckeCoset Δ H₁ H₂) (b : R) :
    mapRange φ hφ (single R D b) = single S D (φ b) := by
  classical
  ext A
  rw [mapRange_apply, single_apply, single_apply]
  split_ifs with hDA
  · rfl
  · exact hφ

/-- Coefficient pushforward along the identity map is the identity on a Hecke coset module. -/
@[simp]
theorem mapRange_id {R : Type*} [Zero R] (f : HeckeCosetModule Δ H₁ H₂ R) :
    mapRange (id : R → R) rfl f = f := by
  ext D
  rfl

/-- Coefficient pushforward is functorial under composition of zero-preserving maps. -/
theorem mapRange_comp {R S T : Type*} [Zero R] [Zero S] [Zero T]
    (ψ : S → T) (hψ : ψ 0 = 0) (φ : R → S) (hφ : φ 0 = 0) (hψφ : (ψ ∘ φ) 0 = 0)
    (f : HeckeCosetModule Δ H₁ H₂ R) :
    mapRange (ψ ∘ φ) hψφ f = mapRange ψ hψ (mapRange φ hφ f) := by
  ext D
  rfl

/-- The support of a pushed-forward Hecke coset module element is contained in the original
support. -/
theorem support_mapRange_subset {R S : Type*} [Zero R] [Zero S] (φ : R → S) (hφ : φ 0 = 0)
    (f : HeckeCosetModule Δ H₁ H₂ R) :
    (mapRange φ hφ f).support ⊆ f.support := by
  intro D hD
  rw [mem_support_iff, mapRange_apply] at hD
  rw [mem_support_iff]
  intro hf0
  exact hD (by rw [hf0, hφ])

/-- Coefficient pushforward preserves exact support whenever `φ r = 0` implies `r = 0`. -/
theorem support_mapRange_eq_of_map_eq_zero_imp {R S : Type*} [Zero R] [Zero S]
    (φ : R → S) (hφ : φ 0 = 0) (h0 : ∀ r : R, φ r = 0 → r = 0)
    (f : HeckeCosetModule Δ H₁ H₂ R) :
    (mapRange φ hφ f).support = f.support := by
  ext D
  simp only [mem_support_iff, mapRange_apply]
  exact ⟨fun h hfd ↦ h (by rw [hfd, hφ]), fun h hφd ↦ h (h0 (f D) hφd)⟩

/-- Coefficient pushforward along an injective zero-preserving map preserves exact support. -/
theorem support_mapRange_of_injective {R S : Type*} [Zero R] [Zero S]
    (φ : R → S) (hφ : φ 0 = 0) (hφ_inj : Function.Injective φ)
    (f : HeckeCosetModule Δ H₁ H₂ R) :
    (mapRange φ hφ f).support = f.support :=
  support_mapRange_eq_of_map_eq_zero_imp φ hφ (fun _ hr ↦ hφ_inj (hr.trans hφ.symm)) f

/-- Coefficient pushforward along an injective zero-preserving map is injective. -/
theorem mapRange_injective {R S : Type*} [Zero R] [Zero S]
    (φ : R → S) (hφ : φ 0 = 0) (hφ_inj : Function.Injective φ) :
    Function.Injective (mapRange (Δ := Δ) (H₁ := H₁) (H₂ := H₂) φ hφ) := by
  intro f g hfg
  ext D
  exact hφ_inj (by simpa only [mapRange_apply] using DFunLike.congr_fun hfg D)

/-- Coefficient pushforward along a surjective zero-preserving map is surjective. -/
theorem mapRange_surjective {R S : Type*} [Zero R] [Zero S]
    (φ : R → S) (hφ : φ 0 = 0) (hφ_surj : Function.Surjective φ) :
    Function.Surjective (mapRange (Δ := Δ) (H₁ := H₁) (H₂ := H₂) φ hφ) := by
  intro g
  obtain ⟨f₀, hf₀⟩ := Finsupp.mapRange_surjective φ hφ hφ_surj (of.symm g)
  refine ⟨of f₀, ?_⟩
  ext D
  have hD := DFunLike.congr_fun hf₀ D
  rw [Finsupp.mapRange_apply] at hD
  exact hD

end CoeffMapZero

section CoeffMapAdd

variable {G : Type*} [Group G] {Δ : Submonoid G} {H₁ H₂ : Subgroup G}

/-- Coefficient pushforward preserves the zero element of a Hecke coset module. -/
@[simp]
theorem mapRange_zero {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
    (φ : R → S) (hφ0 : φ 0 = 0) :
    mapRange φ hφ0 (0 : HeckeCosetModule Δ H₁ H₂ R) = 0 := by
  ext D
  rw [mapRange_apply, _root_.HeckeCosetModule.zero_apply, _root_.HeckeCosetModule.zero_apply, hφ0]

/-- Coefficient pushforward preserves addition when `φ` preserves zero and addition. -/
theorem mapRange_add {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
    (φ : R → S) (hφ0 : φ 0 = 0) (hφadd : ∀ a b : R, φ (a + b) = φ a + φ b)
    (f g : HeckeCosetModule Δ H₁ H₂ R) :
    mapRange φ hφ0 (f + g) = mapRange φ hφ0 f + mapRange φ hφ0 g := by
  ext D
  rw [mapRange_apply, _root_.HeckeCosetModule.add_apply, _root_.HeckeCosetModule.add_apply,
    mapRange_apply, mapRange_apply, hφadd]

/-- Bundled additive monoid homomorphism on Hecke coset modules induced by `φ : R →+ S`. -/
noncomputable def mapRangeAddMonoidHom {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
    (φ : R →+ S) :
    HeckeCosetModule Δ H₁ H₂ R →+ HeckeCosetModule Δ H₁ H₂ S where
  toFun := mapRange φ φ.map_zero
  map_zero' := mapRange_zero φ φ.map_zero
  map_add' := mapRange_add φ φ.map_zero φ.map_add

/-- Underlying function of `PaperLib.HeckeCosetModule.mapRangeAddMonoidHom`. -/
theorem coe_mapRangeAddMonoidHom {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
    (φ : R →+ S) :
    ⇑(mapRangeAddMonoidHom (Δ := Δ) (H₁ := H₁) (H₂ := H₂) φ) = mapRange φ φ.map_zero := by
  ext f D
  rfl

/-- Evaluating `PaperLib.HeckeCosetModule.mapRangeAddMonoidHom φ f` at a double coset `D` gives
`φ (f D)`. -/
@[simp, grind =]
theorem mapRangeAddMonoidHom_apply {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
    (φ : R →+ S) (f : HeckeCosetModule Δ H₁ H₂ R) (D : HeckeCoset Δ H₁ H₂) :
    mapRangeAddMonoidHom φ f D = φ (f D) :=
  (rfl)

/-- `PaperLib.HeckeCosetModule.mapRangeAddMonoidHom φ` sends the single-coset basis element
`single R D b` to `single S D (φ b)`. -/
@[simp]
theorem mapRangeAddMonoidHom_single {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
    (φ : R →+ S) (D : HeckeCoset Δ H₁ H₂) (b : R) :
    mapRangeAddMonoidHom φ (single R D b) = single S D (φ b) :=
  mapRange_single φ φ.map_zero D b

/-- `PaperLib.HeckeCosetModule.mapRangeAddMonoidHom` sends the identity additive monoid
homomorphism to the identity. -/
@[simp]
theorem mapRangeAddMonoidHom_id (R : Type*) [AddCommMonoid R] :
    mapRangeAddMonoidHom (AddMonoidHom.id R) =
      AddMonoidHom.id (HeckeCosetModule Δ H₁ H₂ R) := by
  ext f D
  rfl

/-- `PaperLib.HeckeCosetModule.mapRangeAddMonoidHom` is functorial under composition of additive
monoid homomorphisms. -/
theorem mapRangeAddMonoidHom_comp {R S T : Type*} [AddCommMonoid R] [AddCommMonoid S]
    [AddCommMonoid T] (ψ : S →+ T) (φ : R →+ S) :
    mapRangeAddMonoidHom (Δ := Δ) (H₁ := H₁) (H₂ := H₂) (ψ.comp φ) =
      (mapRangeAddMonoidHom ψ).comp (mapRangeAddMonoidHom φ) := by
  ext f D
  rfl

end CoeffMapAdd

/-! ### Base change of convolution, Hecke rings, and degree -/

section CoeffMapSemiring

variable {G : Type*} [Group G] {Δ : Submonoid G} {H H₁ H₂ H₃ : Subgroup G}

/-- Coefficient pushforward along a semiring homomorphism is semilinear with respect to scalar
multiplication. -/
theorem mapRange_smul {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (r : R) (f : HeckeCosetModule Δ H₁ H₂ R) :
    mapRange φ φ.map_zero (r • f) = φ r • mapRange φ φ.map_zero f := by
  ext D
  rw [mapRange_apply, _root_.HeckeCosetModule.smul_apply, _root_.HeckeCosetModule.smul_apply,
    mapRange_apply, map_mul]

/-- Coefficient pushforward along a unital semiring homomorphism maps the `R`-valued structure
constants of any `g₁, g₂ ∈ Δ` to the `S`-valued structure constants. -/
@[simp]
theorem mapRange_structureConstants {R S : Type*} [Semiring R] [Semiring S]
    [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃] (φ : R →+* S) (g₁ g₂ : Δ) :
    mapRange φ φ.map_zero (structureConstants R H₁ H₂ H₃ g₁ g₂) =
      structureConstants S H₁ H₂ H₃ g₁ g₂ := by
  ext D
  rw [mapRange_apply, structureConstants_apply, structureConstants_apply, map_natCast]

/-- Coefficient pushforward along a unital semiring homomorphism commutes with the mixed-level
convolution product across composable Hecke triples. -/
theorem mapRange_mul {R S : Type*} [Semiring R] [Semiring S]
    [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃] (φ : R →+* S)
    (f : HeckeCosetModule Δ H₁ H₂ R) (g : HeckeCosetModule Δ H₂ H₃ R) :
    mapRange φ φ.map_zero (mul R f g) =
      mul S (mapRange φ φ.map_zero f) (mapRange φ φ.map_zero g) := by
  induction f using induction_linear with
  | h0 =>
    rw [_root_.HeckeCosetModule.zero_mul, mapRange_zero, mapRange_zero,
      _root_.HeckeCosetModule.zero_mul]
  | hadd f₁ f₂ hf₁ hf₂ =>
    rw [_root_.HeckeCosetModule.add_mul, mapRange_add _ _ φ.map_add, hf₁, hf₂,
      mapRange_add _ _ φ.map_add, _root_.HeckeCosetModule.add_mul]
  | hsingle D₁ a =>
    induction g using induction_linear with
    | h0 =>
      rw [_root_.HeckeCosetModule.mul_zero, mapRange_zero, mapRange_zero,
        _root_.HeckeCosetModule.mul_zero]
    | hadd g₁ g₂ hg₁ hg₂ =>
      rw [_root_.HeckeCosetModule.mul_add, mapRange_add _ _ φ.map_add, hg₁, hg₂,
        mapRange_add _ _ φ.map_add, _root_.HeckeCosetModule.mul_add]
    | hsingle D₂ b =>
      rw [mul_single_single, mapRange_smul, mapRange_smul, mapRange_structureConstants,
        mapRange_single, mapRange_single, mul_single_single]

/-- Coefficient pushforward along a unital semiring homomorphism preserves the multiplicative
identity of the diagonal Hecke ring. -/
@[simp]
theorem mapRange_one {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    mapRange φ φ.map_zero (1 : 𝕋 Δ H R) = (1 : 𝕋 Δ H S) := by
  rw [one_def, one_def, mapRange_single, φ.map_one]

/-- Base-change semiring homomorphism `𝕋 Δ H R →+* 𝕋 Δ H S` induced by a semiring homomorphism
`φ : R →+* S`. -/
noncomputable def mapRangeRingHom {R S : Type*} [Semiring R] [Semiring S]
    [IsHeckeTriple Δ H H] (φ : R →+* S) : 𝕋 Δ H R →+* 𝕋 Δ H S where
  toFun := mapRange φ φ.map_zero
  map_one' := mapRange_one φ
  map_mul' f g := by rw [mul_def, mul_def, mapRange_mul]
  map_zero' := mapRange_zero φ φ.map_zero
  map_add' := mapRange_add φ φ.map_zero φ.map_add

/-- Underlying function of `PaperLib.HeckeCosetModule.mapRangeRingHom`. -/
theorem coe_mapRangeRingHom {R S : Type*} [Semiring R] [Semiring S] [IsHeckeTriple Δ H H]
    (φ : R →+* S) :
    ⇑(mapRangeRingHom (Δ := Δ) (H := H) φ) = mapRange φ φ.map_zero := by
  ext t D
  rfl

/-- Evaluating `PaperLib.HeckeCosetModule.mapRangeRingHom φ t` at a double coset `D` gives
`φ (t D)`. -/
@[simp, grind =]
theorem mapRangeRingHom_apply {R S : Type*} [Semiring R] [Semiring S] [IsHeckeTriple Δ H H]
    (φ : R →+* S) (t : 𝕋 Δ H R) (D : HeckeCoset Δ H H) :
    mapRangeRingHom φ t D = φ (t D) :=
  (rfl)

/-- `PaperLib.HeckeCosetModule.mapRangeRingHom φ` sends the single-coset basis element
`single R D b` to `single S D (φ b)`. -/
@[simp]
theorem mapRangeRingHom_single {R S : Type*} [Semiring R] [Semiring S] [IsHeckeTriple Δ H H]
    (φ : R →+* S) (D : HeckeCoset Δ H H) (b : R) :
    mapRangeRingHom φ (single R D b) = single S D (φ b) :=
  mapRange_single φ φ.map_zero D b

/-- `PaperLib.HeckeCosetModule.mapRangeRingHom` sends the identity semiring homomorphism to the
identity. -/
@[simp]
theorem mapRangeRingHom_id (R : Type*) [Semiring R] [IsHeckeTriple Δ H H] :
    mapRangeRingHom (RingHom.id R) = RingHom.id (𝕋 Δ H R) := by
  ext t D
  rfl

/-- `PaperLib.HeckeCosetModule.mapRangeRingHom` is functorial under composition of semiring
homomorphisms. -/
theorem mapRangeRingHom_comp {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
    [IsHeckeTriple Δ H H] (ψ : S →+* T) (φ : R →+* S) :
    mapRangeRingHom (Δ := Δ) (H := H) (ψ.comp φ) =
      (mapRangeRingHom ψ).comp (mapRangeRingHom φ) := by
  ext t D
  rfl

/-- Base-change ring isomorphism `𝕋 Δ H R ≃+* 𝕋 Δ H S` induced by a ring isomorphism
`e : R ≃+* S`. -/
noncomputable def mapRangeRingEquiv {R S : Type*} [Semiring R] [Semiring S]
    [IsHeckeTriple Δ H H] (e : R ≃+* S) : 𝕋 Δ H R ≃+* 𝕋 Δ H S :=
  RingEquiv.ofRingHom (mapRangeRingHom (e : R →+* S)) (mapRangeRingHom (e.symm : S →+* R))
    (by ext t D; exact e.apply_symm_apply (t D))
    (by ext t D; exact e.symm_apply_apply (t D))

/-- Underlying function of `PaperLib.HeckeCosetModule.mapRangeRingEquiv`. -/
theorem coe_mapRangeRingEquiv {R S : Type*} [Semiring R] [Semiring S] [IsHeckeTriple Δ H H]
    (e : R ≃+* S) :
    ⇑(mapRangeRingEquiv (Δ := Δ) (H := H) e) = mapRangeRingHom (e : R →+* S) := by
  ext t D
  rfl

/-- Evaluating `PaperLib.HeckeCosetModule.mapRangeRingEquiv e t` at a double coset `D` gives
`e (t D)`. -/
@[simp, grind =]
theorem mapRangeRingEquiv_apply {R S : Type*} [Semiring R] [Semiring S] [IsHeckeTriple Δ H H]
    (e : R ≃+* S) (t : 𝕋 Δ H R) (D : HeckeCoset Δ H H) :
    mapRangeRingEquiv e t D = e (t D) :=
  (rfl)

/-- `PaperLib.HeckeCosetModule.mapRangeRingEquiv e` sends the single-coset basis element
`single R D b` to `single S D (e b)`. -/
@[simp]
theorem mapRangeRingEquiv_single {R S : Type*} [Semiring R] [Semiring S] [IsHeckeTriple Δ H H]
    (e : R ≃+* S) (D : HeckeCoset Δ H H) (b : R) :
    mapRangeRingEquiv e (single R D b) = single S D (e b) :=
  mapRangeRingHom_single (e : R →+* S) D b

/-- The inverse of `PaperLib.HeckeCosetModule.mapRangeRingEquiv e` is
`PaperLib.HeckeCosetModule.mapRangeRingEquiv e.symm`. -/
@[simp]
theorem mapRangeRingEquiv_symm {R S : Type*} [Semiring R] [Semiring S] [IsHeckeTriple Δ H H]
    (e : R ≃+* S) :
    (mapRangeRingEquiv (Δ := Δ) (H := H) e).symm = mapRangeRingEquiv e.symm :=
  (rfl)

/-- `PaperLib.HeckeCosetModule.mapRangeRingEquiv` sends the identity ring isomorphism to the
identity. -/
@[simp]
theorem mapRangeRingEquiv_refl (R : Type*) [Semiring R] [IsHeckeTriple Δ H H] :
    mapRangeRingEquiv (RingEquiv.refl R) = RingEquiv.refl (𝕋 Δ H R) := by
  ext t D
  rfl

/-- `PaperLib.HeckeCosetModule.mapRangeRingEquiv` preserves composition of ring isomorphisms. -/
theorem mapRangeRingEquiv_trans {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
    [IsHeckeTriple Δ H H] (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    mapRangeRingEquiv (Δ := Δ) (H := H) (e₁.trans e₂) =
      (mapRangeRingEquiv e₁).trans (mapRangeRingEquiv e₂) := by
  ext t D
  rfl

/-- Canonical base-change ring homomorphism `𝕋 Δ H ℤ →+* 𝕋 Δ H R` from the integral Hecke ring to
the Hecke ring over any ring `R`. -/
noncomputable def intBaseChange (Δ : Submonoid G) (H : Subgroup G) (R : Type*)
    [Ring R] [IsHeckeTriple Δ H H] : 𝕋 Δ H ℤ →+* 𝕋 Δ H R :=
  mapRangeRingHom (Int.castRingHom R)

/-- Evaluating `PaperLib.HeckeCosetModule.intBaseChange Δ H R t` at a double coset `D` casts
`t D : ℤ` to `R`. -/
@[simp, grind =]
theorem intBaseChange_apply {R : Type*} [Ring R] [IsHeckeTriple Δ H H]
    (t : 𝕋 Δ H ℤ) (D : HeckeCoset Δ H H) :
    intBaseChange Δ H R t D = (t D : R) :=
  (rfl)

/-- Image of an integer-weighted basis element `n • [D]` under
`PaperLib.HeckeCosetModule.intBaseChange`. -/
theorem intBaseChange_single {R : Type*} [Ring R] [IsHeckeTriple Δ H H]
    (D : HeckeCoset Δ H H) (n : ℤ) :
    intBaseChange Δ H R (single ℤ D n) = single R D (n : R) :=
  mapRangeRingHom_single (Int.castRingHom R) D n

/-- Canonical integral base change sends the unit basis element `1 • [D]` over `ℤ` to `1 • [D]`
over `R`. -/
@[simp]
theorem intBaseChange_single_one {R : Type*} [Ring R] [IsHeckeTriple Δ H H]
    (D : HeckeCoset Δ H H) :
    intBaseChange Δ H R (single ℤ D 1) = single R D 1 := by
  rw [intBaseChange_single, Int.cast_one]

end CoeffMapSemiring

end HeckeCosetModule

namespace LeftCosetModule

section DegBaseChange

variable {G : Type*} [Group G] {Δ : Submonoid G} {H : Subgroup G} [IsHeckeTriple Δ H H]

/-- Base change of Hecke rings along `φ : R →+* S` intertwines the degree homomorphisms
`LeftCosetModule.deg`. -/
@[simp]
theorem deg_mapRangeRingHom {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (t : 𝕋 Δ H R) :
    deg Δ H S (PaperLib.HeckeCosetModule.mapRangeRingHom φ t) = φ (deg Δ H R t) := by
  induction t using induction_linear with
  | h0 =>
    change deg Δ H S (PaperLib.HeckeCosetModule.mapRangeRingHom φ (0 : 𝕋 Δ H R)) =
      φ (deg Δ H R (0 : 𝕋 Δ H R))
    simp only [map_zero]
  | hadd f g hf hg =>
    change deg Δ H S (PaperLib.HeckeCosetModule.mapRangeRingHom φ ((f : 𝕋 Δ H R) + g)) =
      φ (deg Δ H R ((f : 𝕋 Δ H R) + g))
    rw [map_add, map_add, map_add, map_add, hf, hg]
  | hsingle D a =>
    rw [PaperLib.HeckeCosetModule.mapRangeRingHom_single, deg_single, deg_single, map_nsmul]

/-- Bundled homomorphism form of degree intertwining under
`PaperLib.HeckeCosetModule.mapRangeRingHom`. -/
theorem deg_comp_mapRangeRingHom {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    (deg Δ H S).comp (PaperLib.HeckeCosetModule.mapRangeRingHom φ) = φ.comp (deg Δ H R) :=
  RingHom.ext (deg_mapRangeRingHom φ)

/-- Base change of Hecke rings along a ring isomorphism `e : R ≃+* S` intertwines the degree
homomorphisms `LeftCosetModule.deg`. -/
@[simp]
theorem deg_mapRangeRingEquiv {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (t : 𝕋 Δ H R) :
    deg Δ H S (PaperLib.HeckeCosetModule.mapRangeRingEquiv e t) = e (deg Δ H R t) :=
  deg_mapRangeRingHom (e : R →+* S) t

/-- Canonical integral base change intertwines the integral and `R`-valued degree homomorphisms. -/
@[simp]
theorem deg_intBaseChange (R : Type*) [Ring R] (t : 𝕋 Δ H ℤ) :
    deg Δ H R (PaperLib.HeckeCosetModule.intBaseChange Δ H R t) = (deg Δ H ℤ t : R) :=
  deg_mapRangeRingHom (Int.castRingHom R) t

/-- Bundled homomorphism form of degree intertwining under
`PaperLib.HeckeCosetModule.intBaseChange`. -/
theorem deg_comp_intBaseChange (R : Type*) [Ring R] :
    (deg Δ H R).comp (PaperLib.HeckeCosetModule.intBaseChange Δ H R) =
      (Int.castRingHom R).comp (deg Δ H ℤ) :=
  RingHom.ext (deg_intBaseChange R)

end DegBaseChange

end LeftCosetModule

end PaperLib

end

section ModTwoExample

open HeckeCosetModule (single single_apply single_zero one_def)
open scoped HeckeCosetModule
open PaperLib.HeckeCosetModule (intBaseChange intBaseChange_single)

/- Modulo-`2` reduction (`ℤ →+* ZMod 2`) on the level-one `SL₂(ℤ)` Hecke ring maps
`2 • 1 ≠ 0` to `0` while keeping `1 ≠ 0`. -/
example :
    (2 : ℤ) • (1 : 𝕋 (HeckeRing.GLn.posDetInt 2) (HeckeRing.GLn.SLnZ 2) ℤ) ≠ 0 ∧
      intBaseChange (HeckeRing.GLn.posDetInt 2) (HeckeRing.GLn.SLnZ 2) (ZMod 2)
          ((2 : ℤ) • (1 : 𝕋 (HeckeRing.GLn.posDetInt 2) (HeckeRing.GLn.SLnZ 2) ℤ)) =
        0 ∧
      intBaseChange (HeckeRing.GLn.posDetInt 2) (HeckeRing.GLn.SLnZ 2) (ZMod 2) 1 ≠ 0 := by
  classical
  set Δ₂ := HeckeRing.GLn.posDetInt 2
  set H₂ := HeckeRing.GLn.SLnZ 2
  have h21 : (2 : ℤ) • (1 : 𝕋 Δ₂ H₂ ℤ) = single ℤ (1 : HeckeCoset Δ₂ H₂ H₂) 2 := by
    ext D
    rw [two_zsmul, _root_.HeckeCosetModule.add_apply, one_def, single_apply, single_apply]
    split_ifs <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hval := DFunLike.congr_fun (h21.symm.trans h0) 1
    rw [single_apply, ite_eq_left rfl, _root_.HeckeCosetModule.zero_apply] at hval
    exact absurd hval (by decide)
  · rw [h21, intBaseChange_single]
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [h2, single_zero]
  · rw [map_one]
    intro h0
    have hval := DFunLike.congr_fun h0 1
    rw [one_def, single_apply, ite_eq_left rfl, _root_.HeckeCosetModule.zero_apply] at hval
    exact one_ne_zero hval

end ModTwoExample
